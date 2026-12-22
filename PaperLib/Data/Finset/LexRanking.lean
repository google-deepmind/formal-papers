/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.LexRanking

/-!
# Fast Iterative Binomial Evaluation, Symmetric-Difference Order, and Kernel Unranking

This module provides $O(k)$ iterative binomial evaluation (`PaperLib.Nat.fastChoose`), the
symmetric-difference criterion for sorted-list lexicographic order on equal-cardinality finite
subsets, and a fast kernel-reducible unranker (`PaperLib.Finset.fastLexUnrankList`,
`PaperLib.Finset.fastLexUnrankFinset`) proved equivalent to `PaperLib.Finset.lexUnrank` under
standard Lean axioms.

## Main definitions

* `PaperLib.Nat.fastChoose.go`, `PaperLib.Nat.fastChoose`: tail-recursive multiplicative evaluation
  of $\binom{n}{k}$ in $O(k)$ exact arithmetic operations.
* `PaperLib.Finset.fastLexUnrankList.go`, `PaperLib.Finset.fastLexUnrankList`,
  `PaperLib.Finset.fastLexUnrankFinset`: linear-scan kernel-reducible lexicographic unranker driven
  by `PaperLib.Nat.fastChoose`.

## Main results

* `PaperLib.Nat.fastChoose_eq_choose`, `PaperLib.Nat.fastChoose_zero_right`,
  `PaperLib.Nat.fastChoose_self`, `PaperLib.Nat.fastChoose_eq_zero_of_lt`,
  `PaperLib.Nat.fastChoose_succ_right_eq`, `PaperLib.Nat.fastChoose_48_24`: exact agreement of
  `PaperLib.Nat.fastChoose` with `Nat.choose`, boundary and step identities, and kernel `rfl`
  evaluation of $\binom{48}{24}$.
* `PaperLib.Finset.exists_sdiff_lt_iff_lexLt`,
  `PaperLib.Finset.exists_sdiff_lt_iff_min'_symmDiff_mem`,
  `PaperLib.Finset.sort_lex_iff_exists_sdiff_lt`, `PaperLib.Finset.sort_lex_iff_lexLt`,
  `PaperLib.Finset.sort_lex_iff_min'_symmDiff_mem`: equivalence on equal-cardinality finite subsets
  between sorted-list lexicographic order, set-difference dominance, and `PaperLib.Finset.lexLt`.
* `PaperLib.Finset.pairwise_lt_fastLexUnrankList`, `PaperLib.Finset.nodup_fastLexUnrankList`,
  `PaperLib.Finset.mem_fastLexUnrankList_lt`, `PaperLib.Finset.forall_mem_fastLexUnrankList_lt`,
  `PaperLib.Finset.fastLexUnrankList_eq_map_val_sort`, `PaperLib.Finset.length_fastLexUnrankList`,
  `PaperLib.Finset.fastLexUnrankFinset_eq_lexUnrank`, `PaperLib.Finset.card_fastLexUnrankFinset`,
  `PaperLib.Finset.lexRank_fastLexUnrankFinset`, `PaperLib.Finset.fastLexUnrankList_four_two`:
  strict monotonicity and upper-bound invariants, exact agreement with `PaperLib.Finset.lexUnrank`
  for $r < \binom{n}{k}$, round-trip inverse identity with `PaperLib.Finset.lexRank`, and the
  complete $n = 4, k = 2$ table.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, Ch. 5 (Intersecting Systems and
  Lexicographic Orderings), ISBN 0521330599.
* [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Section 1.2.6 (Binomial coefficients), ISBN 0-201-89683-4,
  Zbl 0895.68055.
* Ilias Kotsireas, Christoph Koutschan, *Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)*,
  arXiv:2101.03116 (2021) (source licensed under CC BY 4.0).

## Tags

binomial coefficient, lexicographic order, ranking, unranking, finset, symmetric difference
-/

public section

open scoped symmDiff

/-! ### Fast Multiplicative Binomial Evaluation -/

namespace PaperLib.Nat

/-- Tail-recursive multiplicative accumulator for `PaperLib.Nat.fastChoose`. -/
@[expose] def fastChoose.go (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, i, acc => fastChoose.go n rem (i + 1) ((acc * (n - i)) / (i + 1))

/-- Fast iterative binomial coefficient computing $\binom{n}{k}$ in $O(k)$ binary natural-number
multiplications and exact divisions: returns $0$ when $n < k$, and accumulates
$\lfloor \mathrm{acc} \cdot (n - i) / (i + 1) \rfloor$ for $i = 0, \dots, k - 1$ when $k \le n$. -/
@[expose] def fastChoose (n k : ℕ) : ℕ :=
  if n < k then 0 else fastChoose.go n k 0 1

private theorem fastChoose_go_eq_choose (n : ℕ) :
    ∀ (rem i : ℕ), fastChoose.go n rem i (n.choose i) = n.choose (i + rem)
  | 0, i => by simp [fastChoose.go]
  | rem + 1, i => by
    have hstep : (n.choose i * (n - i)) / (i + 1) = n.choose (i + 1) := by
      rw [← _root_.Nat.choose_succ_right_eq n i]
      exact _root_.Nat.mul_div_left (n.choose (i + 1)) (_root_.Nat.succ_pos i)
    rw [fastChoose.go, hstep, fastChoose_go_eq_choose n rem (i + 1)]
    exact congrArg n.choose (by omega)

/-- The iterative binomial value `PaperLib.Nat.fastChoose n k` agrees with `n.choose k` for all
$n, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  split_ifs with hlt
  · exact (_root_.Nat.choose_eq_zero_of_lt hlt).symm
  · simpa using fastChoose_go_eq_choose n k 0

/-- Boundary identity $C(n, 0) = 1$ for `PaperLib.Nat.fastChoose`. -/
@[grind =]
theorem fastChoose_zero_right (n : ℕ) : fastChoose n 0 = 1 := by
  rw [fastChoose_eq_choose, _root_.Nat.choose_zero_right]

/-- Diagonal boundary identity $C(n, n) = 1$ for `PaperLib.Nat.fastChoose`. -/
@[grind =]
theorem fastChoose_self (n : ℕ) : fastChoose n n = 1 := by
  rw [fastChoose_eq_choose, _root_.Nat.choose_self]

/-- Vanishing above the diagonal: `PaperLib.Nat.fastChoose n k = 0` whenever $n < k$. -/
@[grind <=]
theorem fastChoose_eq_zero_of_lt {n k : ℕ} (h : n < k) : fastChoose n k = 0 := by
  rw [fastChoose_eq_choose, _root_.Nat.choose_eq_zero_of_lt h]

/-- Multiplicative step identity $(k + 1) C(n, k + 1) = C(n, k) (n - k)$ for
`PaperLib.Nat.fastChoose`. -/
theorem fastChoose_succ_right_eq (n k : ℕ) :
    fastChoose n (k + 1) * (k + 1) = fastChoose n k * (n - k) := by
  simpa using _root_.Nat.choose_succ_right_eq n k

/-- Kernel-reduction witness evaluating $\binom{48}{24} = 32\,247\,603\,683\,100$ via `rfl`. -/
theorem fastChoose_48_24 : fastChoose 48 24 = 32247603683100 := rfl

end PaperLib.Nat

/-! ### Sorted-List Lexicographic Order and Symmetric-Difference Criterion -/

open _root_.Finset

namespace PaperLib.Finset

section SymmetricDifferenceLex

variable {α : Type*} [LinearOrder α]

private lemma list_lex_iff_exists_mem_notMem_lt :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.length = l₂.length →
      (List.Lex (· < ·) l₁ l₂ ↔ ∃ a ∈ l₁, a ∉ l₂ ∧ ∀ b ∈ l₂, b ∉ l₁ → a < b)
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, hl₁, hl₂, hlen => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl₁
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl₂
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · refine iff_of_true (List.Lex.rel hxy) ⟨x, List.mem_cons_self, ?_, ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact lt_irrefl x hxy
        · exact lt_asymm hxy (hy x hmem')
      · intro b hb _
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hxy
        · exact hxy.trans (hy b hb')
    · rw [List.lex_cons_iff, list_lex_iff_exists_mem_notMem_lt hxs hys hlen']
      have hx_not_xs : x ∉ xs := fun h ↦ lt_irrefl x (hx x h)
      have hx_not_ys : x ∉ ys := fun h ↦ lt_irrefl x (hy x h)
      have hmem {l₁' l₂' : List α} (hx₁ : x ∉ l₁') (u : α) :
          (u ∈ x :: l₁' ∧ u ∉ x :: l₂') ↔ (u ∈ l₁' ∧ u ∉ l₂') := by
        by_cases hux : u = x <;> simp [hux, hx₁]
      constructor
      · rintro ⟨a, ha, han, hab⟩
        obtain ⟨ha', han'⟩ := (hmem hx_not_xs a).mpr ⟨ha, han⟩
        refine ⟨a, ha', han', fun b hb hbn ↦ ?_⟩
        obtain ⟨hb', hbn'⟩ := (hmem hx_not_ys b).mp ⟨hb, hbn⟩
        exact hab b hb' hbn'
      · rintro ⟨a, ha, han, hab⟩
        obtain ⟨ha', han'⟩ := (hmem hx_not_xs a).mp ⟨ha, han⟩
        refine ⟨a, ha', han', fun b hb hbn ↦ ?_⟩
        obtain ⟨hb', hbn'⟩ := (hmem hx_not_ys b).mpr ⟨hb, hbn⟩
        exact hab b hb' hbn'
    · refine iff_of_false ?_ ?_
      · intro hlex
        cases hlex with
        | rel h => exact lt_asymm hyx h
        | cons _ => exact lt_irrefl x hyx
      · rintro ⟨a, ha, _, hab⟩
        have hy_not : y ∉ x :: xs := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact lt_irrefl y hyx
          · exact lt_asymm hyx (hx y hmem')
        have hay : a < y := hab y List.mem_cons_self hy_not
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact lt_asymm hyx hay
        · exact lt_asymm (hyx.trans (hx a ha')) hay

/-- For any two finite subsets $s, t$ of a linear order, there exists $a \in s \setminus t$ strictly
less than every element of $t \setminus s$ if and only if `PaperLib.Finset.lexLt s t` holds. -/
theorem exists_sdiff_lt_iff_lexLt {s t : Finset α} :
    (∃ a ∈ s \ t, ∀ b ∈ t \ s, a < b) ↔ lexLt s t := by
  rw [lexLt_iff]
  constructor
  · rintro ⟨a, ha, hab⟩
    have hne : (s ∆ t).Nonempty := ⟨a, symmDiff_subset_sdiff ha⟩
    refine ⟨hne, ?_⟩
    have hmem := min'_mem (s ∆ t) hne
    have hle : (s ∆ t).min' hne ≤ a := min'_le (s ∆ t) a (symmDiff_subset_sdiff ha)
    rcases mem_symmDiff.mp hmem with ⟨hms, _⟩ | ⟨hmt, hmns⟩
    · exact hms
    · exact absurd (hab _ (mem_sdiff.mpr ⟨hmt, hmns⟩)) (not_lt_of_ge hle)
  · rintro ⟨hne, hms⟩
    let m := (s ∆ t).min' hne
    have hmem : m ∈ s ∆ t := min'_mem (s ∆ t) hne
    have hm_sdiff : m ∈ s \ t := by
      rcases mem_symmDiff.mp hmem with ⟨hs', hnt'⟩ | ⟨_, hns'⟩
      · exact mem_sdiff.mpr ⟨hs', hnt'⟩
      · exact absurd hms hns'
    refine ⟨m, hm_sdiff, fun b hb ↦ ?_⟩
    have hle : m ≤ b := min'_le (s ∆ t) b (symmDiff_subset_sdiff' hb)
    have hne_mb : m ≠ b := fun h ↦ (mem_sdiff.mp hb).2 (h ▸ hms)
    exact hle.lt_of_ne hne_mb

/-- For any two finite subsets $s, t$ of a linear order, there exists $a \in s \setminus t$ strictly
less than every element of $t \setminus s$ if and only if the symmetric difference
$s \mathbin{\Delta} t$ is nonempty and its least element belongs to $s$. -/
theorem exists_sdiff_lt_iff_min'_symmDiff_mem {s t : Finset α} :
    (∃ a ∈ s \ t, ∀ b ∈ t \ s, a < b) ↔ ∃ h : (s ∆ t).Nonempty, (s ∆ t).min' h ∈ s :=
  exists_sdiff_lt_iff_lexLt.trans lexLt_iff

/-- On equal-cardinality finite subsets $s, t$ of a linear order, strict lexicographic inequality of
their sorted increasing lists holds if and only if some element of $s \setminus t$ strictly precedes
every element of $t \setminus s$. -/
theorem sort_lex_iff_exists_sdiff_lt {s t : Finset α} (hcard : s.card = t.card) :
    List.Lex (· < ·) (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) ↔
      ∃ a ∈ s \ t, ∀ b ∈ t \ s, a < b := by
  have hlen : (s.sort (· ≤ ·)).length = (t.sort (· ≤ ·)).length := by
    rw [length_sort, length_sort, hcard]
  rw [list_lex_iff_exists_mem_notMem_lt (sortedLT_sort s).pairwise (sortedLT_sort t).pairwise hlen]
  constructor
  · rintro ⟨a, ha, han, hab⟩
    rw [mem_sort] at ha han
    refine ⟨a, mem_sdiff.mpr ⟨ha, han⟩, fun b hb ↦ ?_⟩
    obtain ⟨hbt, hbns⟩ := mem_sdiff.mp hb
    exact hab b ((mem_sort (· ≤ ·)).mpr hbt) (mt (mem_sort (· ≤ ·)).mp hbns)
  · rintro ⟨a, ha, hab⟩
    obtain ⟨has, hant⟩ := mem_sdiff.mp ha
    refine ⟨a, (mem_sort (· ≤ ·)).mpr has, mt (mem_sort (· ≤ ·)).mp hant, fun b hb hbn ↦ ?_⟩
    exact hab b (mem_sdiff.mpr ⟨(mem_sort (· ≤ ·)).mp hb, mt (mem_sort (· ≤ ·)).mpr hbn⟩)

/-- Canonical bridge on equal-cardinality finite subsets $s, t$ of a linear order:
`s.sort (· ≤ ·)` strictly precedes `t.sort (· ≤ ·)` lexicographically if and only if
`PaperLib.Finset.lexLt s t` holds. -/
theorem sort_lex_iff_lexLt {s t : Finset α} (hcard : s.card = t.card) :
    List.Lex (· < ·) (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) ↔ lexLt s t :=
  (sort_lex_iff_exists_sdiff_lt hcard).trans exists_sdiff_lt_iff_lexLt

/-- Minimum-of-symmetric-difference criterion on equal-size finite subsets: when $|s| = |t|$,
`s.sort (· ≤ ·)` strictly precedes `t.sort (· ≤ ·)` lexicographically if and only if
$s \mathbin{\Delta} t$ is nonempty and $\min(s \mathbin{\Delta} t) \in s$. -/
theorem sort_lex_iff_min'_symmDiff_mem {s t : Finset α} (hcard : s.card = t.card) :
    List.Lex (· < ·) (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) ↔
      ∃ h : (s ∆ t).Nonempty, (s ∆ t).min' h ∈ s :=
  (sort_lex_iff_lexLt hcard).trans lexLt_iff

end SymmetricDifferenceLex

/-! ### Fast Kernel-Reducible Unranker -/

section FastLexUnrank

private lemma map_val_sort_map_succEmb {n : ℕ} (t : Finset (Fin n)) :
    ((t.map (Fin.succEmb n)).sort (· ≤ ·)).map Fin.val =
      ((t.sort (· ≤ ·)).map Fin.val).map (· + 1) := by
  have hmono : StrictMonoOn (Fin.succEmb n : Fin n ↪ Fin (n + 1)) t :=
    fun _ _ _ _ h ↦ Fin.succ_lt_succ_iff.mpr h
  have hsort : (t.map (Fin.succEmb n)).sort (· ≤ ·) =
      (t.sort (· ≤ ·)).map Fin.succ := hmono.map_finsetSort.symm
  rw [hsort, List.map_map, List.map_map]
  rfl

private lemma map_val_sort_insert_zero_map_succEmb {n : ℕ} (t : Finset (Fin n)) :
    ((insert 0 (t.map (Fin.succEmb n))).sort (· ≤ ·)).map Fin.val =
      0 :: ((t.sort (· ≤ ·)).map Fin.val).map (· + 1) := by
  have h0 : (0 : Fin (n + 1)) ∉ t.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
  rw [sort_insert (· ≤ ·) (fun _ _ ↦ Fin.zero_le _) h0,
    List.map_cons, Fin.val_zero, map_val_sort_map_succEmb]

private lemma map_add_one_map_offset (offset : ℕ) (l : List ℕ) :
    (l.map (· + 1)).map (offset + ·) = l.map (offset + 1 + ·) := by
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun x _ ↦ by omega

/-- Offset-tracking recursive worker for `PaperLib.Finset.fastLexUnrankList`. -/
@[expose] def fastLexUnrankList.go : ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, _, _ => []
  | 0, _ + 1, _, _ => []
  | m + 1, j + 1, offset, r =>
    let c := PaperLib.Nat.fastChoose m j
    if r < c then
      offset :: fastLexUnrankList.go m j (offset + 1) r
    else
      fastLexUnrankList.go m (j + 1) (offset + 1) (r - c)

/-- Fast kernel-reducible lexicographic unranker returning the strictly increasing list of $0$-based
indices in $\{0, \dots, n - 1\}$ of the $r$-th $k$-subset of `Fin n`, branching purely on
`PaperLib.Nat.fastChoose` so that ground queries reduce linearly in the Lean kernel. -/
@[expose] def fastLexUnrankList (n k r : ℕ) : List ℕ :=
  fastLexUnrankList.go n k 0 r

/-- Base case for cardinality $k = 0$: `PaperLib.Finset.fastLexUnrankList n 0 r = []`. -/
@[simp, grind =]
theorem fastLexUnrankList_zero_card (n r : ℕ) : fastLexUnrankList n 0 r = [] := by
  cases n <;> rfl

/-- Base case for empty ground set $n = 0$: `PaperLib.Finset.fastLexUnrankList 0 (k + 1) r = []`. -/
@[simp, grind =]
theorem fastLexUnrankList_zero_left (k r : ℕ) : fastLexUnrankList 0 (k + 1) r = [] := rfl

private lemma fastLexUnrankList_go_bounds_and_pairwise :
    ∀ (m j offset r : ℕ),
      (∀ x ∈ fastLexUnrankList.go m j offset r, offset ≤ x ∧ x < offset + m) ∧
        (fastLexUnrankList.go m j offset r).Pairwise (· < ·)
  | _, 0, _, _ => ⟨by simp [fastLexUnrankList.go], by simp [fastLexUnrankList.go]⟩
  | 0, _ + 1, _, _ => ⟨by simp [fastLexUnrankList.go], by simp [fastLexUnrankList.go]⟩
  | m + 1, j + 1, offset, r => by
    dsimp only [fastLexUnrankList.go]
    split_ifs with hrc
    · obtain ⟨hb, hp⟩ := fastLexUnrankList_go_bounds_and_pairwise m j (offset + 1) r
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hp⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · obtain ⟨h1, h2⟩ := hb x hx'
          omega
      · obtain ⟨h1, _⟩ := hb x hx
        omega
    · obtain ⟨hb, hp⟩ :=
        fastLexUnrankList_go_bounds_and_pairwise m (j + 1) (offset + 1)
          (r - PaperLib.Nat.fastChoose m j)
      refine ⟨fun x hx ↦ ?_, hp⟩
      obtain ⟨h1, h2⟩ := hb x hx
      omega

/-- For all $n, k, r \in \mathbb{N}$, `PaperLib.Finset.fastLexUnrankList n k r` is strictly
increasing. -/
theorem pairwise_lt_fastLexUnrankList (n k r : ℕ) :
    (fastLexUnrankList n k r).Pairwise (· < ·) :=
  (fastLexUnrankList_go_bounds_and_pairwise n k 0 r).2

/-- For all $n, k, r \in \mathbb{N}$, `PaperLib.Finset.fastLexUnrankList n k r` contains no
duplicate entries. -/
theorem nodup_fastLexUnrankList (n k r : ℕ) :
    (fastLexUnrankList n k r).Nodup :=
  (pairwise_lt_fastLexUnrankList n k r).imp ne_of_lt

/-- Every entry of `PaperLib.Finset.fastLexUnrankList n k r` is strictly less than $n$. -/
theorem mem_fastLexUnrankList_lt {n k r x : ℕ} (hx : x ∈ fastLexUnrankList n k r) : x < n := by
  simpa using ((fastLexUnrankList_go_bounds_and_pairwise n k 0 r).1 x hx).2

/-- Quantified upper-bound invariant `∀ x ∈ PaperLib.Finset.fastLexUnrankList n k r, x < n`. -/
theorem forall_mem_fastLexUnrankList_lt (n k r : ℕ) :
    ∀ x ∈ fastLexUnrankList n k r, x < n :=
  fun _ hx ↦ mem_fastLexUnrankList_lt hx

/-- Fast kernel-reducible unranking into `Finset (Fin n)`, built directly from the duplicate-free
bounded list `PaperLib.Finset.fastLexUnrankList n k r`. -/
@[expose] def fastLexUnrankFinset (n k r : ℕ) : Finset (Fin n) :=
  ⟨↑((fastLexUnrankList n k r).pmap Fin.mk fun _ hx ↦ mem_fastLexUnrankList_lt hx),
    (nodup_fastLexUnrankList n k r).pmap fun _ _ _ _ h ↦ congrArg Fin.val h⟩

/-- Membership characterization for `PaperLib.Finset.fastLexUnrankFinset`:
`i ∈ fastLexUnrankFinset n k r` holds if and only if `i.val ∈ fastLexUnrankList n k r`. -/
@[simp, grind =]
theorem mem_fastLexUnrankFinset_iff {n k r : ℕ} {i : Fin n} :
    i ∈ fastLexUnrankFinset n k r ↔ i.val ∈ fastLexUnrankList n k r := by
  rw [fastLexUnrankFinset, mem_def, Multiset.mem_coe, List.mem_pmap]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hi ↦ ⟨i.val, hi, Fin.eta i (mem_fastLexUnrankList_lt hi)⟩⟩

private lemma fastLexUnrankList_go_eq_map_offset :
    ∀ (m j offset r : ℕ), r < m.choose j →
      fastLexUnrankList.go m j offset r =
        (((lexUnrank m j r).sort (· ≤ ·)).map Fin.val).map (offset + ·)
  | _, 0, _, _, _ => by simp [fastLexUnrankList.go]
  | 0, _ + 1, _, _, hr => by simp at hr
  | m + 1, j + 1, offset, r, hr => by
    rw [fastLexUnrankList.go]
    simp only [PaperLib.Nat.fastChoose_eq_choose]
    split_ifs with hrc
    · rw [fastLexUnrankList_go_eq_map_offset m j (offset + 1) r hrc]
      have hsort : (((lexUnrank (m + 1) (j + 1) r).sort (· ≤ ·)).map Fin.val) =
          0 :: (((lexUnrank m j r).sort (· ≤ ·)).map Fin.val).map (· + 1) := by
        rw [lexUnrank_def, ite_eq_left hrc]
        exact map_val_sort_insert_zero_map_succEmb _
      rw [hsort, List.map_cons, map_add_one_map_offset]
      exact congrArg (· :: _) (_root_.Nat.add_zero offset).symm
    · have hr' : r - m.choose j < m.choose (j + 1) := by
        have hisLt : r < m.choose j + m.choose (j + 1) :=
          hr.trans_eq (_root_.Nat.choose_succ_succ' m j)
        omega
      rw [fastLexUnrankList_go_eq_map_offset m (j + 1) (offset + 1) (r - m.choose j) hr']
      have hsort : (((lexUnrank (m + 1) (j + 1) r).sort (· ≤ ·)).map Fin.val) =
          (((lexUnrank m (j + 1) (r - m.choose j)).sort (· ≤ ·)).map Fin.val).map (· + 1) := by
        rw [lexUnrank_def, ite_eq_right hrc]
        exact map_val_sort_map_succEmb _
      rw [hsort, map_add_one_map_offset]

/-- Exact agreement between `PaperLib.Finset.fastLexUnrankList` and `PaperLib.Finset.lexUnrank`:
for every $r < \binom{n}{k}$, `fastLexUnrankList n k r` equals the sorted increasing `Fin.val` list
of `lexUnrank n k r`. -/
theorem fastLexUnrankList_eq_map_val_sort {n k r : ℕ} (hr : r < n.choose k) :
    fastLexUnrankList n k r = ((lexUnrank n k r).sort (· ≤ ·)).map Fin.val := by
  have h := fastLexUnrankList_go_eq_map_offset n k 0 r hr
  simpa [fastLexUnrankList, Function.comp_def] using h

/-- For every valid rank $r < \binom{n}{k}$, `PaperLib.Finset.fastLexUnrankList n k r` has length
$k$. -/
@[simp, grind =]
theorem length_fastLexUnrankList {n k r : ℕ} (hr : r < n.choose k) :
    (fastLexUnrankList n k r).length = k := by
  rw [fastLexUnrankList_eq_map_val_sort hr, List.length_map, length_sort, card_lexUnrank hr]

/-- Exact set-level agreement: for every $r < \binom{n}{k}$,
`PaperLib.Finset.fastLexUnrankFinset n k r` equals `PaperLib.Finset.lexUnrank n k r`. -/
theorem fastLexUnrankFinset_eq_lexUnrank {n k r : ℕ} (hr : r < n.choose k) :
    fastLexUnrankFinset n k r = lexUnrank n k r := by
  ext i
  rw [mem_fastLexUnrankFinset_iff, fastLexUnrankList_eq_map_val_sort hr, List.mem_map]
  constructor
  · rintro ⟨j, hj, hval⟩
    obtain rfl : j = i := Fin.ext hval
    exact (mem_sort (· ≤ ·)).mp hj
  · intro hi
    exact ⟨i, (mem_sort (· ≤ ·)).mpr hi, rfl⟩

/-- For every valid rank $r < \binom{n}{k}$, `PaperLib.Finset.fastLexUnrankFinset n k r` has
cardinality $k$. -/
@[simp, grind =]
theorem card_fastLexUnrankFinset {n k r : ℕ} (hr : r < n.choose k) :
    (fastLexUnrankFinset n k r).card = k := by
  rw [fastLexUnrankFinset_eq_lexUnrank hr, card_lexUnrank hr]

/-- Ranking `PaperLib.Finset.fastLexUnrankFinset n k r` via `PaperLib.Finset.lexRank` for any
$r < \binom{n}{k}$ recovers $r$. -/
@[simp, grind =]
theorem lexRank_fastLexUnrankFinset {n k r : ℕ} (hr : r < n.choose k) :
    lexRank (fastLexUnrankFinset n k r) = r := by
  rw [fastLexUnrankFinset_eq_lexUnrank hr, lexRank_lexUnrank hr]

/-- Complete unranking table for $\binom{[4]}{2}$: ranks $0, \dots, 5$ unrank to
`[0, 1]`, `[0, 2]`, `[0, 3]`, `[1, 2]`, `[1, 3]`, and `[2, 3]`. -/
theorem fastLexUnrankList_four_two :
    (List.range 6).map (fastLexUnrankList 4 2) =
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] := rfl

end FastLexUnrank

end PaperLib.Finset
