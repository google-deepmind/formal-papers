module

public import PaperLib.NumberTheory.Farey.Neighbors

/-!
# Recursive Farey Mediant Insertion and Equivalence with Classical Farey Sequences

This module formalizes the recursive mediant-insertion construction of the classical Farey
sequences $\mathcal{F}(n)$ on $[0, 1]$ directly on `List ℚ` and `ℕ`:

- **Order-$m$ Farey mediant-insertion step (`PaperLib.Rat.fareyInsertStep`)**: inserts
  `Rat.mediant a b` between each adjacent pair `(a, b)` of a list `l : List ℚ` whenever
  `a.den + b.den ≤ m`, preserving `head?`, `getLast?`, nonemptiness, and strict monotonicity
  `List.SortedLT`, with exact elementwise characterization `PaperLib.Rat.mem_fareyInsertStep_iff`;
- **Recursive Farey lists (`PaperLib.Rat.fareyRecList`)**: starts from
  `PaperLib.Rat.fareyRecList 1 = [0, 1]` and iterates
  `PaperLib.Rat.fareyRecList (n + 1) = PaperLib.Rat.fareyInsertStep (n + 1) ...`
  (explicitly `PaperLib.Rat.fareyInsertStep (n + 1) (PaperLib.Rat.fareyRecList n)`)
  for `n ≥ 1` (with `PaperLib.Rat.fareyRecList 0 = []`);
- **Identification with `Rat.fareyList` and concrete evaluations**: proves strict sorting
  (`PaperLib.Rat.sortedLT_fareyRecList`), underlying-set equality with `Rat.fareyFinset n`
  (`PaperLib.Rat.mem_fareyRecList_iff`) via Cauchy--Haros denominator minimality, list identity
  `PaperLib.Rat.fareyRecList n = Rat.fareyList n` (`PaperLib.Rat.fareyRecList_eq_fareyList`) for
  all `n ≥ 1`, adjacent-pair correspondence with `Rat.IsConsecutiveFarey`, and concrete evaluations
  up to order $4$.

## Main definitions

- `PaperLib.Rat.fareyInsertStep`: order-$m$ Farey mediant-insertion operator on `List ℚ`.
- `PaperLib.Rat.fareyRecList`: recursive Farey mediant-insertion sequence indexed by `ℕ`.

## Main results

- `PaperLib.Rat.fareyInsertStep_def`, `PaperLib.Rat.fareyInsertStep_nil`,
  `PaperLib.Rat.fareyInsertStep_singleton`, `PaperLib.Rat.fareyInsertStep_cons_cons`,
  `PaperLib.Rat.fareyInsertStep_cons_cons_of_le`, `PaperLib.Rat.fareyInsertStep_cons_cons_of_gt`
- `PaperLib.Rat.head?_fareyInsertStep`, `PaperLib.Rat.fareyInsertStep_eq_nil_iff`,
  `PaperLib.Rat.fareyInsertStep_ne_nil`, `PaperLib.Rat.getLast?_fareyInsertStep`,
  `PaperLib.Rat.mem_fareyInsertStep_iff`, `PaperLib.Rat.sortedLT_fareyInsertStep`
- `PaperLib.Rat.fareyRecList_def`, `PaperLib.Rat.fareyRecList_zero`,
  `PaperLib.Rat.fareyRecList_one`, `PaperLib.Rat.fareyRecList_succ_succ`,
  `PaperLib.Rat.fareyRecList_succ`, `PaperLib.Rat.sortedLT_fareyRecList`,
  `PaperLib.Rat.mem_fareyRecList_iff`, `PaperLib.Rat.fareyRecList_eq_fareyList`
- `PaperLib.Rat.length_fareyRecList`, `PaperLib.Rat.head?_fareyRecList`,
  `PaperLib.Rat.getLast?_fareyRecList`, `PaperLib.Rat.isConsecutiveFarey_fareyRecList_getElem`,
  `PaperLib.Rat.isConsecutiveFarey_iff_exists_fareyRecList_getElem`
- `PaperLib.Rat.fareyRecList_two`, `PaperLib.Rat.fareyRecList_three`,
  `PaperLib.Rat.fareyRecList_four`, `PaperLib.Rat.fareyList_one`, `PaperLib.Rat.fareyList_two`,
  `PaperLib.Rat.fareyList_three`, `PaperLib.Rat.fareyList_four`

## References

- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer, 1990,
  DOI `10.1007/978-1-4612-0999-7`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Springer, 1990,
  DOI `10.1007/978-1-4757-2103-4`.
- M. Kesseböhmer and B. O. Stratmann, *A multifractal analysis for Stern-Brocot intervals,
  continued fractions and diophantine growth rates*, J. Reine Angew. Math. (2007),
  DOI `10.1515/crelle.2007.029`.
- B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European J. Combin. (2010), DOI `10.1016/j.ejc.2010.04.002`.
- S. Northshield, *Stern's Diatomic Sequence 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...*,
  Amer. Math. Monthly (2010), DOI `10.4169/000298910x496714`.
* Charles Alba, Nathan Hill, *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*,
  arXiv:2011.06318 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Rat

open _root_.Rat

/-! ### Order-$m$ Farey Mediant-Insertion Operator -/

/-- One-step order-$m$ Farey mediant-insertion operator $\Psi_m$ on `List ℚ`: between every
consecutive pair `(a, b)` of a list `l : List ℚ`, inserts `Rat.mediant a b` whenever
`a.den + b.den ≤ m`. -/
@[expose] def fareyInsertStep (m : ℕ) : List ℚ → List ℚ
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    if a.den + b.den ≤ m then
      a :: mediant a b :: fareyInsertStep m (b :: t)
    else
      a :: fareyInsertStep m (b :: t)

/-- Evaluation of `PaperLib.Rat.fareyInsertStep` on the empty list. -/
@[simp, grind =]
lemma fareyInsertStep_nil (m : ℕ) : fareyInsertStep m [] = [] := rfl

/-- Evaluation of `PaperLib.Rat.fareyInsertStep` on a singleton list. -/
@[simp, grind =]
lemma fareyInsertStep_singleton (m : ℕ) (a : ℚ) : fareyInsertStep m [a] = [a] := rfl

/-- Recursive evaluation of `PaperLib.Rat.fareyInsertStep` on a list with at least two
elements. -/
@[simp, grind =]
lemma fareyInsertStep_cons_cons (m : ℕ) (a b : ℚ) (t : List ℚ) :
    fareyInsertStep m (a :: b :: t) =
      if a.den + b.den ≤ m then
        a :: mediant a b :: fareyInsertStep m (b :: t)
      else
        a :: fareyInsertStep m (b :: t) := rfl

/-- Definitional characterization of `PaperLib.Rat.fareyInsertStep` across all list shapes. -/
lemma fareyInsertStep_def (m : ℕ) :
    fareyInsertStep m [] = [] ∧
      (∀ a : ℚ, fareyInsertStep m [a] = [a]) ∧
      (∀ (a b : ℚ) (t : List ℚ), fareyInsertStep m (a :: b :: t) =
        if a.den + b.den ≤ m then
          a :: mediant a b :: fareyInsertStep m (b :: t)
        else
          a :: fareyInsertStep m (b :: t)) :=
  ⟨fareyInsertStep_nil m, fareyInsertStep_singleton m, fareyInsertStep_cons_cons m⟩

/-- When `a.den + b.den ≤ m`, `PaperLib.Rat.fareyInsertStep m (a :: b :: t)` inserts
`mediant a b` between `a` and `b`. -/
lemma fareyInsertStep_cons_cons_of_le {m : ℕ} {a b : ℚ} (t : List ℚ)
    (h : a.den + b.den ≤ m) :
    fareyInsertStep m (a :: b :: t) = a :: mediant a b :: fareyInsertStep m (b :: t) := by
  simp [h]

/-- When `m < a.den + b.den`, `PaperLib.Rat.fareyInsertStep m (a :: b :: t)` leaves the gap
between `a` and `b` unchanged. -/
lemma fareyInsertStep_cons_cons_of_gt {m : ℕ} {a b : ℚ} (t : List ℚ)
    (h : m < a.den + b.den) :
    fareyInsertStep m (a :: b :: t) = a :: fareyInsertStep m (b :: t) := by
  simp [Nat.not_le_of_gt h]

/-- `PaperLib.Rat.fareyInsertStep` preserves `List.head?`. -/
@[simp, grind =]
lemma head?_fareyInsertStep (m : ℕ) (l : List ℚ) : (fareyInsertStep m l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [fareyInsertStep_cons_cons]
      split_ifs <;> rfl

/-- `PaperLib.Rat.fareyInsertStep m l` is empty if and only if `l` is empty. -/
@[simp, grind =]
lemma fareyInsertStep_eq_nil_iff {m : ℕ} {l : List ℚ} : fareyInsertStep m l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [fareyInsertStep_cons_cons]
      split_ifs <;> simp

/-- `PaperLib.Rat.fareyInsertStep` preserves nonemptiness of lists. -/
lemma fareyInsertStep_ne_nil {m : ℕ} {l : List ℚ} (hl : l ≠ []) :
    fareyInsertStep m l ≠ [] := by
  simpa using hl

/-- `PaperLib.Rat.fareyInsertStep` preserves `List.getLast?`. -/
@[simp, grind =]
lemma getLast?_fareyInsertStep (m : ℕ) (l : List ℚ) :
    (fareyInsertStep m l).getLast? = l.getLast? := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    have ih := getLast?_fareyInsertStep m (b :: t)
    have hne : fareyInsertStep m (b :: t) ≠ [] :=
      fareyInsertStep_ne_nil (List.cons_ne_nil b t)
    rw [fareyInsertStep_cons_cons]
    split_ifs
    · change ([a, mediant a b] ++ fareyInsertStep m (b :: t)).getLast? =
        ([a] ++ (b :: t)).getLast?
      rw [List.getLast?_append_of_ne_nil _ hne,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b t), ih]
    · change ([a] ++ fareyInsertStep m (b :: t)).getLast? = ([a] ++ (b :: t)).getLast?
      rw [List.getLast?_append_of_ne_nil _ hne,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b t), ih]

/-- Exact membership characterization for `PaperLib.Rat.fareyInsertStep m l`: an element belongs
to `fareyInsertStep m l` if and only if it belongs to `l` or is the mediant of an adjacent pair
`(l[i], l[i + 1])` with `l[i].den + l[i + 1].den ≤ m`. -/
theorem mem_fareyInsertStep_iff {m : ℕ} {l : List ℚ} {x : ℚ} :
    x ∈ fareyInsertStep m l ↔
      x ∈ l ∨
        ∃ (i : ℕ) (hi : i + 1 < l.length),
          l[i].den + l[i + 1].den ≤ m ∧ x = mediant l[i] l[i + 1] := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    have ih := mem_fareyInsertStep_iff (m := m) (l := b :: t) (x := x)
    have hstep :
        x ∈ fareyInsertStep m (a :: b :: t) ↔
          x = a ∨ (a.den + b.den ≤ m ∧ x = mediant a b) ∨ x ∈ fareyInsertStep m (b :: t) := by
      rw [fareyInsertStep_cons_cons]
      split_ifs with hden
      · simp only [List.mem_cons]
        tauto
      · simp only [List.mem_cons]
        exact ⟨by rintro (rfl | hx); exacts [Or.inl rfl, Or.inr (Or.inr hx)],
          by rintro (rfl | ⟨h, _⟩ | hx); exacts [Or.inl rfl, absurd h hden, Or.inr hx]⟩
    have hadj :
        (∃ (i : ℕ) (hi : i + 1 < (a :: b :: t).length),
            (a :: b :: t)[i].den + (a :: b :: t)[i + 1].den ≤ m ∧
              x = mediant (a :: b :: t)[i] (a :: b :: t)[i + 1]) ↔
          (a.den + b.den ≤ m ∧ x = mediant a b) ∨
            ∃ (j : ℕ) (hj : j + 1 < (b :: t).length),
              (b :: t)[j].den + (b :: t)[j + 1].den ≤ m ∧
                x = mediant (b :: t)[j] (b :: t)[j + 1] := by
      constructor
      · rintro ⟨i, hi, hden, hmed⟩
        cases i with
        | zero => exact Or.inl ⟨hden, hmed⟩
        | succ j =>
          have hj : j + 1 < (b :: t).length := by simpa using hi
          exact Or.inr ⟨j, hj, hden, hmed⟩
      · rintro (⟨hden, hmed⟩ | ⟨j, hj, hden, hmed⟩)
        · exact ⟨0, by simp, hden, hmed⟩
        · exact ⟨j + 1, by simpa using hj, hden, hmed⟩
    rw [hstep, ih, hadj]
    constructor
    · rintro (rfl | h | h | h)
      · exact Or.inl List.mem_cons_self
      · exact Or.inr (Or.inl h)
      · exact Or.inl (List.mem_cons_of_mem a h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · rcases List.mem_cons.mp h with rfl | hbt
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hbt))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))

/-- `PaperLib.Rat.fareyInsertStep m` preserves strict increasing order `List.SortedLT`. -/
theorem sortedLT_fareyInsertStep {m : ℕ} {l : List ℚ} (hl : l.SortedLT) :
    (fareyInsertStep m l).SortedLT := by
  match l with
  | [] => simpa using hl
  | [a] => simpa using hl
  | a :: b :: t =>
    rw [List.sortedLT_cons] at hl
    rcases hl with ⟨ha, hbt⟩
    have hab : a < b := ha b List.mem_cons_self
    have hrec : (fareyInsertStep m (b :: t)).SortedLT := sortedLT_fareyInsertStep hbt
    have hb_le : ∀ z ∈ fareyInsertStep m (b :: t), b ≤ z := by
      intro z hz
      rw [mem_fareyInsertStep_iff] at hz
      rcases hz with hz_mem | ⟨i, hi, _, rfl⟩
      · rcases List.mem_cons.mp hz_mem with rfl | hzt
        · exact le_rfl
        · exact ((List.sortedLT_cons.mp hbt).1 z hzt).le
      · have hbi : b ≤ (b :: t)[i] := by
          cases i with
          | zero => exact le_rfl
          | succ j =>
            exact ((List.sortedLT_cons.mp hbt).1 _
              (List.getElem_mem (by simpa using Nat.lt_of_succ_lt hi))).le
        have hilt : (b :: t)[i] < (b :: t)[i + 1] :=
          hbt.getElem_lt_getElem_of_lt (Nat.lt_succ_self i)
        exact (hbi.trans_lt (lt_mediant hilt)).le
    rw [fareyInsertStep_cons_cons]
    split_ifs
    · rw [List.sortedLT_cons, List.sortedLT_cons]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ (mediant_lt hab).trans_le (hb_le z hz), hrec⟩
      rcases List.mem_cons.mp hz with rfl | hz_rec
      · exact lt_mediant hab
      · exact hab.trans_le (hb_le z hz_rec)
    · rw [List.sortedLT_cons]
      exact ⟨fun z hz ↦ hab.trans_le (hb_le z hz), hrec⟩

/-! ### Recursive Farey Mediant-Insertion Lists and Equivalence with `Rat.fareyList` -/

/-- Recursive Farey mediant-insertion sequence $F_n^{\mathrm{rec}}$: `[]` at $n = 0$, `[0, 1]` at
$n = 1$, and `fareyInsertStep (n + 2) (fareyRecList (n + 1))` at $n + 2$. -/
@[expose] def fareyRecList : ℕ → List ℚ
  | 0 => []
  | 1 => [0, 1]
  | n + 2 => fareyInsertStep (n + 2) (fareyRecList (n + 1))

/-- Base value of `PaperLib.Rat.fareyRecList` at $n = 0$. -/
@[simp, grind =]
lemma fareyRecList_zero : fareyRecList 0 = [] := rfl

/-- Base value of `PaperLib.Rat.fareyRecList` at $n = 1$. -/
@[simp, grind =]
lemma fareyRecList_one : fareyRecList 1 = [0, 1] := rfl

/-- Recursive step of `PaperLib.Rat.fareyRecList` at $n + 2$. -/
@[simp, grind =]
lemma fareyRecList_succ_succ (n : ℕ) :
    fareyRecList (n + 2) = fareyInsertStep (n + 2) (fareyRecList (n + 1)) := rfl

/-- Definitional characterization of `PaperLib.Rat.fareyRecList`. -/
lemma fareyRecList_def :
    fareyRecList 0 = [] ∧
      fareyRecList 1 = [0, 1] ∧
      ∀ n : ℕ, fareyRecList (n + 2) = fareyInsertStep (n + 2) (fareyRecList (n + 1)) :=
  ⟨fareyRecList_zero, fareyRecList_one, fareyRecList_succ_succ⟩

/-- Recursive step of `PaperLib.Rat.fareyRecList` at `n + 1` for every `n ≥ 1`. -/
lemma fareyRecList_succ {n : ℕ} (hn : 1 ≤ n) :
    fareyRecList (n + 1) = fareyInsertStep (n + 1) (fareyRecList n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- For every $n \in \mathbb{N}$, `PaperLib.Rat.fareyRecList n` is strictly increasing
(`List.SortedLT`). -/
theorem sortedLT_fareyRecList (n : ℕ) : (fareyRecList n).SortedLT := by
  match n with
  | 0 => exact List.sortedLT_nil
  | 1 =>
    rw [fareyRecList_one, List.sortedLT_cons, List.sortedLT_cons]
    exact ⟨fun b hb ↦ by simp only [List.mem_singleton] at hb; subst hb; norm_num,
      fun _ h ↦ by simp at h, List.sortedLT_nil⟩
  | k + 2 =>
    rw [fareyRecList_succ_succ]
    exact sortedLT_fareyInsertStep (sortedLT_fareyRecList (k + 1))

/-- For every $n \ge 1$, the elements of `PaperLib.Rat.fareyRecList n` are precisely those of
`Rat.fareyFinset n`. -/
theorem mem_fareyRecList_iff {n : ℕ} (hn : 1 ≤ n) {r : ℚ} :
    r ∈ fareyRecList n ↔ r ∈ fareyFinset n := by
  induction n, hn using Nat.le_induction generalizing r with
  | base =>
    simp [fareyRecList_one, fareyFinset_one]
  | succ k hk ih =>
    have hrec_eq : fareyRecList k = fareyList k :=
      (sortedLT_fareyRecList k).eq_of_mem_iff (sortedLT_fareyList k) fun s ↦
        (ih (r := s)).trans mem_fareyList.symm
    rw [fareyRecList_succ hk, hrec_eq, mem_fareyInsertStep_iff]
    constructor
    · rintro (hr | ⟨i, hi, hden, rfl⟩)
      · exact fareyFinset_mono (Nat.le_succ k) (mem_fareyList.mp hr)
      · have hcons : IsConsecutiveFarey k (fareyList k)[i] (fareyList k)[i + 1] :=
          isConsecutiveFarey_fareyList_getElem hi
        have hleft := mem_fareyFinset.mp hcons.left_mem
        have hright := mem_fareyFinset.mp hcons.right_mem
        have hlt_med : (fareyList k)[i] < mediant (fareyList k)[i] (fareyList k)[i + 1] :=
          lt_mediant hcons.lt
        have hmed_lt : mediant (fareyList k)[i] (fareyList k)[i + 1] < (fareyList k)[i + 1] :=
          mediant_lt hcons.lt
        rw [mem_fareyFinset]
        exact ⟨⟨hleft.1.1.trans hlt_med.le, hmed_lt.le.trans hright.1.2⟩,
          hcons.mediant_den.symm ▸ hden⟩
    · intro hr
      rcases mem_fareyFinset.mp hr with ⟨⟨hr0, hr1⟩, hr_den⟩
      rcases le_or_gt r.den k with hle | hgt
      · exact Or.inl (mem_fareyList.mpr (mem_fareyFinset.mpr ⟨⟨hr0, hr1⟩, hle⟩))
      · have hr_den_eq : r.den = k + 1 := by omega
        have hr_gt0 : 0 < r := by
          rcases eq_or_lt_of_le hr0 with h0 | hpos
          · rw [← h0] at hr_den_eq
            norm_num at hr_den_eq
            omega
          · exact hpos
        have hr_lt1 : r < 1 := by
          rcases eq_or_lt_of_le hr1 with h1 | hlt
          · rw [h1] at hr_den_eq
            norm_num at hr_den_eq
            omega
          · exact hlt
        let J : Finset ℕ := (Finset.Iic (fareyCard k)).filter fun j ↦ fareyElem k j < r
        have hJ_ne : J.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _),
            by rw [fareyElem_zero]; exact hr_gt0⟩⟩
        let i := J.max' hJ_ne
        have hi_mem := Finset.mem_filter.mp (J.max'_mem hJ_ne)
        have hi_le : i ≤ fareyCard k := Finset.mem_Iic.mp hi_mem.1
        have hi_lt_r : fareyElem k i < r := hi_mem.2
        have hi_lt_card : i < fareyCard k := by
          rcases eq_or_lt_of_le hi_le with hcard | hlt
          · exfalso
            rw [hcard, fareyElem_fareyCard hk] at hi_lt_r
            exact lt_asymm hi_lt_r hr_lt1
          · exact hlt
        have hi1_not_J : i + 1 ∉ J := fun h ↦ by
          have := J.le_max' (i + 1) h
          omega
        have hr_le_i1 : r ≤ fareyElem k (i + 1) := by
          by_contra hlt
          exact hi1_not_J (Finset.mem_filter.mpr
            ⟨Finset.mem_Iic.mpr hi_lt_card, not_le.mp hlt⟩)
        have hr_lt_i1 : r < fareyElem k (i + 1) := by
          rcases eq_or_lt_of_le hr_le_i1 with h_eq | hlt
          · exfalso
            have hmem := fareyElem_mem_fareyFinset hk hi_lt_card
            have hden := (mem_fareyFinset.mp hmem).2
            rw [← h_eq] at hden
            omega
          · exact hlt
        have hcons : IsConsecutiveFarey k (fareyElem k i) (fareyElem k (i + 1)) :=
          isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨i, hi_lt_card, rfl, rfl⟩
        have hneigh : AreFareyNeighbors (fareyElem k i) (fareyElem k (i + 1)) :=
          hcons.areFareyNeighbors
        have hadd_le : (fareyElem k i).den + (fareyElem k (i + 1)).den ≤ r.den :=
          hneigh.add_den_le_of_between hi_lt_r hr_lt_i1
        have hlt_add : k < (fareyElem k i).den + (fareyElem k (i + 1)).den :=
          hcons.lt_add_den
        have hden_eq : r.den = (fareyElem k i).den + (fareyElem k (i + 1)).den := by omega
        have hr_eq : r = mediant (fareyElem k i) (fareyElem k (i + 1)) :=
          (hneigh.den_eq_add_den_iff_eq_mediant hi_lt_r hr_lt_i1).mp hden_eq
        have hi1_len : i + 1 < (fareyList k).length := by
          rw [length_fareyList_eq_add_one hk]
          omega
        have hget0 : (fareyList k)[i] = fareyElem k i := by
          have h := getElem?_fareyList_eq_some_fareyElem (Nat.lt_of_succ_lt hi1_len)
          rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi1_len)] at h
          exact Option.some.inj h
        have hget1 : (fareyList k)[i + 1] = fareyElem k (i + 1) := by
          have h := getElem?_fareyList_eq_some_fareyElem hi1_len
          rw [List.getElem?_eq_getElem hi1_len] at h
          exact Option.some.inj h
        refine Or.inr ⟨i, hi1_len, ?_, ?_⟩
        · rw [hget0, hget1]
          omega
        · rw [hget0, hget1]
          exact hr_eq

/-- For every $n \ge 1$, the recursive mediant-insertion list `PaperLib.Rat.fareyRecList n`
coincides identically with the sorted order-$n$ Farey sequence `Rat.fareyList n`. -/
theorem fareyRecList_eq_fareyList {n : ℕ} (hn : 1 ≤ n) : fareyRecList n = fareyList n :=
  (sortedLT_fareyRecList n).eq_of_mem_iff (sortedLT_fareyList n) fun _ ↦
    (mem_fareyRecList_iff hn).trans mem_fareyList.symm

/-- For every $n \ge 1$, the length of `PaperLib.Rat.fareyRecList n` equals
`Rat.fareyCard n + 1`. -/
lemma length_fareyRecList {n : ℕ} (hn : 1 ≤ n) :
    (fareyRecList n).length = fareyCard n + 1 := by
  rw [fareyRecList_eq_fareyList hn, length_fareyList_eq_add_one hn]

/-- For every $n \ge 1$, the initial entry of `PaperLib.Rat.fareyRecList n` is `0`. -/
lemma head?_fareyRecList {n : ℕ} (hn : 1 ≤ n) : (fareyRecList n).head? = some 0 := by
  rw [fareyRecList_eq_fareyList hn, List.head?_eq_getElem?, fareyList_getElem?_zero hn]

/-- For every $n \ge 1$, the final entry of `PaperLib.Rat.fareyRecList n` is `1`. -/
lemma getLast?_fareyRecList {n : ℕ} (hn : 1 ≤ n) : (fareyRecList n).getLast? = some 1 := by
  rw [fareyRecList_eq_fareyList hn, fareyList_getLast? hn]

/-- Adjacent entries `(fareyRecList n)[i]` and `(fareyRecList n)[i + 1]` for $n \ge 1$ form a
consecutive Farey pair of order $n$. -/
theorem isConsecutiveFarey_fareyRecList_getElem {n i : ℕ} (hn : 1 ≤ n)
    (hi : i + 1 < (fareyRecList n).length) :
    IsConsecutiveFarey n (fareyRecList n)[i] (fareyRecList n)[i + 1] := by
  have hi' : i + 1 < (fareyList n).length := by rwa [← fareyRecList_eq_fareyList hn]
  simpa [fareyRecList_eq_fareyList hn] using isConsecutiveFarey_fareyList_getElem hi'

/-- Exact characterization of consecutive Farey pairs of order $n \ge 1$ as adjacent pairs of
`PaperLib.Rat.fareyRecList n`. -/
theorem isConsecutiveFarey_iff_exists_fareyRecList_getElem {n : ℕ} (hn : 1 ≤ n) {r r' : ℚ} :
    IsConsecutiveFarey n r r' ↔
      ∃ (i : ℕ) (hi : i + 1 < (fareyRecList n).length),
        r = (fareyRecList n)[i] ∧ r' = (fareyRecList n)[i + 1] := by
  have heq := fareyRecList_eq_fareyList hn
  constructor
  · intro h
    rcases isConsecutiveFarey_iff_exists_fareyElem.mp h with ⟨i, hi, rfl, rfl⟩
    have hi_len : i + 1 < (fareyRecList n).length := by
      rw [length_fareyRecList hn]
      omega
    have hi_len' : i + 1 < (fareyList n).length := by rwa [← heq]
    have h0 : fareyElem n i = (fareyRecList n)[i] := by
      have hget := getElem?_fareyList_eq_some_fareyElem (Nat.lt_of_succ_lt hi_len')
      rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi_len')] at hget
      exact (Option.some.inj hget).symm.trans (by simp [heq])
    have h1 : fareyElem n (i + 1) = (fareyRecList n)[i + 1] := by
      have hget := getElem?_fareyList_eq_some_fareyElem hi_len'
      rw [List.getElem?_eq_getElem hi_len'] at hget
      exact (Option.some.inj hget).symm.trans (by simp [heq])
    exact ⟨i, hi_len, h0, h1⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact isConsecutiveFarey_fareyRecList_getElem hn hi

/-! ### Concrete Evaluations -/

/-- Concrete evaluation at order $n = 2$: `fareyRecList 2 = [0, 1 / 2, 1]`. -/
theorem fareyRecList_two : fareyRecList 2 = [0, 1 / 2, 1] := by
  rw [fareyRecList_succ_succ 0, fareyRecList_one, fareyInsertStep_cons_cons]
  simp [mediant_zero_one]

/-- Concrete evaluation at order $n = 3$: `fareyRecList 3 = [0, 1 / 3, 1 / 2, 2 / 3, 1]`. -/
theorem fareyRecList_three : fareyRecList 3 = [0, 1 / 3, 1 / 2, 2 / 3, 1] := by
  rw [fareyRecList_succ_succ 1, fareyRecList_two]
  simp only [fareyInsertStep_cons_cons, fareyInsertStep_singleton, mediant_def]
  norm_num

/-- Concrete evaluation at order $n = 4$:
`fareyRecList 4 = [0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1]`. -/
theorem fareyRecList_four : fareyRecList 4 = [0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1] := by
  rw [fareyRecList_succ_succ 2, fareyRecList_three]
  simp only [fareyInsertStep_cons_cons, fareyInsertStep_singleton, mediant_def]
  norm_num

/-- Concrete evaluation of `Rat.fareyList 1 = [0, 1]`. -/
theorem fareyList_one : fareyList 1 = [0, 1] := by
  rw [← fareyRecList_eq_fareyList (by decide), fareyRecList_one]

/-- Concrete evaluation of `Rat.fareyList 2 = [0, 1 / 2, 1]`. -/
theorem fareyList_two : fareyList 2 = [0, 1 / 2, 1] := by
  rw [← fareyRecList_eq_fareyList (by decide), fareyRecList_two]

/-- Concrete evaluation of `Rat.fareyList 3 = [0, 1 / 3, 1 / 2, 2 / 3, 1]`. -/
theorem fareyList_three : fareyList 3 = [0, 1 / 3, 1 / 2, 2 / 3, 1] := by
  rw [← fareyRecList_eq_fareyList (by decide), fareyRecList_three]

/-- Concrete evaluation of `Rat.fareyList 4 = [0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1]`. -/
theorem fareyList_four : fareyList 4 = [0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1] := by
  rw [← fareyRecList_eq_fareyList (by decide), fareyRecList_four]

end PaperLib.Rat
