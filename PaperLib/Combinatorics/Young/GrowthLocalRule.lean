module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.LongestSubsequence
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Schensted's Decreasing Subsequence Theorem and Growth Diagram Local Rules

This module proves Schensted's longest strictly decreasing subsequence theorem for words over an
arbitrary linear order and develops Fomin–Krattenthaler growth diagram local forward and backward
rules on Young diagrams, together with their step-cover specialization to Fomin's local rules.

## Main declarations

* `List.rowLen_tableauShape`, `List.rowLen_zero_tableauShape`, `List.colLen_zero_tableauShape`.
* `List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst'`,
  `List.exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst`.
* `YoungDiagram.growthCarry`, `YoungDiagram.growthForward`, `YoungDiagram.growthBackCarry`,
  `YoungDiagram.growthBackward`, `YoungDiagram.growthLocalEquiv`.
* Step-cover specializations of `YoungDiagram.growthForward` and `YoungDiagram.growthBackward`.

## References

* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace List

section TableauShape

/-- The `i`-th row length of `List.tableauShape` equals the length of the `i`-th row. -/
theorem rowLen_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) (i : ℕ) :
    (tableauShape rows hrows).rowLen i = (rows.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_tableauShape]
  induction rows generalizing i with
  | nil => simp
  | cons row rest ih => cases i with | zero => simp | succ i => simpa using ih hrows.tail i

/-- The first-row length of `List.tableauShape` equals the length of the head row. -/
theorem rowLen_zero_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).rowLen 0 = (rows.headD []).length := by
  rw [rowLen_tableauShape]; cases rows <;> rfl

/-- The first-column height of `List.tableauShape` equals the number of rows. -/
theorem colLen_zero_tableauShape {α : Type*} [Preorder α] (rows : List (List α))
    (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).colLen 0 = rows.length := by
  have hcard := congrArg Multiset.card (YoungDiagram.coe_rowLens (tableauShape rows hrows))
  simpa [rowLens_tableauShape] using hcard.symm

end TableauShape

section SchenstedDecreasing

variable {α : Type*} [LinearOrder α]

private def rowZeroStep (w : List α) : List α × List α :=
  w.foldl (fun acc x ↦ ((TauCeti.rowBump x acc.1).1, acc.2 ++ (TauCeti.rowBump x acc.1).2.toList))
    ([], [])

private lemma rowZeroStep_nil : rowZeroStep ([] : List α) = ([], []) := rfl

private lemma rowZeroStep_append_singleton (w : List α) (x : α) :
    rowZeroStep (w ++ [x]) = ((TauCeti.rowBump x (rowZeroStep w).1).1,
      (rowZeroStep w).2 ++ (TauCeti.rowBump x (rowZeroStep w).1).2.toList) := by simp [rowZeroStep]

private lemma sortedLE_rowZeroStep_fst (w : List α) : (rowZeroStep w).1.SortedLE := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil, sortedLE_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; exact TauCeti.sortedLE_rowBump x ih

private lemma length_rowZeroStep (w : List α) :
    (rowZeroStep w).1.length + (rowZeroStep w).2.length = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; simp only [length_append, length_singleton]
    have := TauCeti.length_rowBump x (rowZeroStep w).1; omega

private lemma rowZeroStep_fst_eq_nil_iff (w : List α) : (rowZeroStep w).1 = [] ↔ w = [] := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x _ =>
    rw [rowZeroStep_append_singleton]
    simp only [append_eq_nil_iff, cons_ne_nil, and_false, iff_false]
    intro (hnil : (TauCeti.rowBump x (rowZeroStep w).1).1 = [])
    have hbump := TauCeti.length_rowBump x (rowZeroStep w).1
    have hopt : (TauCeti.rowBump x (rowZeroStep w).1).2.toList.length ≤ 1 := by
      cases (TauCeti.rowBump x (rowZeroStep w).1).2 <;> simp
    have hlen : (TauCeti.rowBump x (rowZeroStep w).1).1.length = 0 := by rw [hnil, length_nil]
    have hcontra : (rowZeroStep w).1.length = 0 ∧
        (TauCeti.rowBump x (rowZeroStep w).1).2.toList.length = 1 := by omega
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none => simp [hb] at hcontra
    | some y =>
      have hlen_y := congrArg List.length
        ((TauCeti.rowBump_eq_some_iff x y (rowZeroStep w).1
          (TauCeti.rowBump x (rowZeroStep w).1).1).mp (Prod.ext rfl hb)).choose_spec.choose_spec.1
      rw [hcontra.1] at hlen_y
      simp at hlen_y

private lemma length_rowZeroStep_snd_lt {w : List α} (hw : w ≠ []) :
    (rowZeroStep w).2.length < w.length := by
  have hpos := length_pos_iff.mpr (mt (rowZeroStep_fst_eq_nil_iff w).mp hw)
  have hsum := length_rowZeroStep w; omega

private lemma robinsonSchensted_fst_eq_cons_rowZeroStep {w : List α} (hw : w ≠ []) :
    (TauCeti.robinsonSchensted w).1 =
      (rowZeroStep w).1 :: (TauCeti.robinsonSchensted (rowZeroStep w).2).1 := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w x ih =>
    rw [TauCeti.robinsonSchensted_append_singleton, rowZeroStep_append_singleton]
    by_cases hw0 : w = []
    · subst hw0; simp [rowZeroStep_nil, TauCeti.robinsonSchensted_nil, TauCeti.rowInsert_nil,
        TauCeti.rowBump_nil]
    · rw [ih hw0]; cases h : (TauCeti.rowBump x (rowZeroStep w).1).2 with
      | none => simp [TauCeti.rowInsert_cons_of_eq_none _ h]
      | some _ =>
        simp [TauCeti.rowInsert_cons_of_eq_some _ h, TauCeti.robinsonSchensted_append_singleton]

private lemma exists_lt_mem_rowZeroStep_fst (w : List α) :
    ∀ u ∈ (rowZeroStep w).2, ∃ z ∈ (rowZeroStep w).1, z < u := by
  induction w using List.reverseRecOn with
  | nil => simp [rowZeroStep_nil]
  | append_singleton w x ih =>
    rw [rowZeroStep_append_singleton]; dsimp only
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none =>
      have hnone := (TauCeti.rowBump_snd_eq_none_iff x (rowZeroStep w).1).mp hb
      rw [TauCeti.rowBump_of_forall_le x _ hnone]
      intro u hu; simp only [Option.toList_none, append_nil] at hu
      obtain ⟨z, hz, hzu⟩ := ih u hu; exact ⟨z, mem_append_left _ hz, hzu⟩
    | some y =>
      obtain ⟨before, after, hrow, hres, _, hxy⟩ :=
        (TauCeti.rowBump_eq_some_iff x y _ _).mp (Prod.ext rfl hb)
      intro u hu; simp_rw [hres]
      rw [Option.toList_some, mem_append, mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨z, hz, hzu⟩ := ih u hu
        rw [hrow, mem_append, mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact ⟨z, mem_append_left _ hz, hzu⟩
        · exact ⟨x, mem_append_right _ (mem_cons_self ..), hxy.trans hzu⟩
        · exact ⟨z, mem_append_right _ (mem_cons_of_mem x hz), hzu⟩
      · exact ⟨x, mem_append_right _ (mem_cons_self ..), hxy⟩

private def hasBoundedDecSublist (w : List α) (n : ℕ) (a : Option α) : Prop :=
  ∃ s, s <+ w ∧ s.SortedGT ∧ s.length = n ∧ ∀ y ∈ s, a.elim True (· < y)

private lemma hasBoundedDecSublist_zero (w : List α) (a : Option α) :
    hasBoundedDecSublist w 0 a := ⟨[], nil_sublist w, sortedGT_nil, rfl, by simp⟩

private lemma hasBoundedDecSublist_mono {w : List α} {n : ℕ} {a b : Option α}
    (hab : ∀ y, b.elim True (· < y) → a.elim True (· < y))
    (h : hasBoundedDecSublist w n b) : hasBoundedDecSublist w n a :=
  let ⟨s, hs, hsort, hlen, hbound⟩ := h
  ⟨s, hs, hsort, hlen, fun y hy ↦ hab y (hbound y hy)⟩

private lemma hasBoundedDecSublist_append_singleton_iff (w : List α) (x : α) (k : ℕ)
    (a : Option α) :
    hasBoundedDecSublist (w ++ [x]) (k + 1) a ↔
      hasBoundedDecSublist w (k + 1) a ∨
        (a.elim True (· < x) ∧ hasBoundedDecSublist w k (some x)) := by
  constructor
  · rintro ⟨s, hs, hsort, hlen, hbound⟩
    obtain ⟨s₀, u, rfl, hs₀, hu⟩ := sublist_append_iff.mp hs
    rcases sublist_singleton.mp hu with rfl | rfl
    · exact Or.inl ⟨s₀, hs₀, by simpa using hsort, by simpa using hlen, by simpa using hbound⟩
    · have hp := pairwise_append.mp hsort.pairwise
      exact Or.inr ⟨hbound x (mem_append_right _ (mem_singleton_self x)),
        s₀, hs₀, hp.1.sortedGT, by simpa using hlen,
        fun y hy ↦ hp.2.2 y hy x (mem_singleton_self x)⟩
  · rintro (⟨s, hs, hsort, hlen, hbound⟩ | ⟨hax, s₀, hs₀, hsort₀, hlen₀, hgt⟩)
    · exact ⟨s, sublist_append_of_sublist_left hs, hsort, hlen, hbound⟩
    · refine ⟨s₀ ++ [x], hs₀.append_right [x], ?_, by simp [hlen₀], fun y hy ↦ ?_⟩
      · refine (pairwise_append.mpr ⟨hsort₀.pairwise, pairwise_singleton _ _, ?_⟩).sortedGT
        exact fun y hy _ hz ↦ (mem_singleton.mp hz) ▸ hgt y hy
      · rcases mem_append.mp hy with hy | hy
        · cases a with | none => trivial | some c => exact hax.trans (hgt y hy)
        · exact (mem_singleton.mp hy) ▸ hax

private lemma hasBoundedDecSublist_iff_rowZeroStep (w : List α) :
    ∀ (k : ℕ) (a : Option α),
      hasBoundedDecSublist w (k + 1) a ↔
        hasBoundedDecSublist (rowZeroStep w).2 (k + 1) a ∨
          ∃ z ∈ (rowZeroStep w).1, a.elim True (· < z) ∧
            hasBoundedDecSublist (rowZeroStep w).2 k (some z) := by
  induction w using List.reverseRecOn with
  | nil => intro k a; simp [hasBoundedDecSublist, rowZeroStep_nil]
  | append_singleton w x ih =>
    intro k a
    have hsorted : (rowZeroStep w).1.SortedLE := sortedLE_rowZeroStep_fst w
    rw [hasBoundedDecSublist_append_singleton_iff, rowZeroStep_append_singleton]
    cases hb : (TauCeti.rowBump x (rowZeroStep w).1).2 with
    | none =>
      have hle := (TauCeti.rowBump_snd_eq_none_iff x (rowZeroStep w).1).mp hb
      rw [TauCeti.rowBump_of_forall_le x _ hle]; simp only [Option.toList_none, append_nil]
      rw [ih k a]
      have hx_iff : hasBoundedDecSublist w k (some x) ↔
          hasBoundedDecSublist (rowZeroStep w).2 k (some x) := by
        cases k with
        | zero => simp [hasBoundedDecSublist_zero]
        | succ m =>
          rw [ih m (some x)]
          simp only [Option.elim_some, or_iff_left_iff_imp, forall_exists_index, and_imp]
          exact fun z hz hxz _ ↦ False.elim ((not_lt_of_ge (hle z hz)) hxz)
      rw [hx_iff]
      simp only [mem_append, mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
    | some y =>
      obtain ⟨before, after, hrow, hres, hbefore, hxy⟩ :=
        (TauCeti.rowBump_eq_some_iff x y _ _).mp (Prod.ext rfl hb)
      have hafter : ∀ z ∈ after, y ≤ z := by
        rw [hrow] at hsorted
        exact fun z hz ↦ (pairwise_cons.mp (pairwise_append.mp hsorted.pairwise).2.1).1 z hz
      simp only [Option.toList_some, hres]
      rw [ih k a, hrow, hasBoundedDecSublist_append_singleton_iff]
      cases k with
      | zero =>
        simp only [hasBoundedDecSublist_zero, and_true, mem_append, mem_cons, or_and_right,
          exists_or, exists_eq_left]
        grind
      | succ m =>
        rw [ih m (some x), hrow]
        have hx_collapse :
            (hasBoundedDecSublist (rowZeroStep w).2 (m + 1) (some x) ∨
              ∃ z ∈ before ++ y :: after, (some x).elim True (· < z) ∧
                hasBoundedDecSublist (rowZeroStep w).2 m (some z)) ↔
              hasBoundedDecSublist (rowZeroStep w).2 (m + 1) (some x) ∨
                hasBoundedDecSublist (rowZeroStep w).2 m (some y) := by
          refine or_congr_right ⟨?_, fun hy ↦ ⟨y, mem_append_right _ (mem_cons_self ..), hxy, hy⟩⟩
          rintro ⟨z, hz, hxz, hzw⟩
          rcases mem_append.mp hz with hz | hz
          · exact False.elim ((not_lt_of_ge (hbefore z hz)) hxz)
          · rcases mem_cons.mp hz with rfl | hz
            · exact hzw
            · exact hasBoundedDecSublist_mono (a := some y) (b := some z)
                (fun _ hu ↦ (hafter z hz).trans_lt hu) hzw
        rw [hx_collapse]
        simp only [hasBoundedDecSublist_append_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ((hw' | ⟨z, hz, haz, hzw⟩) | ⟨hax, hxw | hyw⟩)
          · exact Or.inl (Or.inl hw')
          · rcases mem_append.mp hz with hz | hz
            · exact Or.inr ⟨z, mem_append_left _ hz, haz, Or.inl hzw⟩
            · rcases mem_cons.mp hz with rfl | hz
              · exact Or.inl (Or.inr ⟨haz, hzw⟩)
              · exact Or.inr ⟨z, mem_append_right _ (mem_cons_of_mem x hz), haz, Or.inl hzw⟩
          · exact Or.inr ⟨x, mem_append_right _ (mem_cons_self ..), hax, Or.inl hxw⟩
          · exact Or.inr ⟨x, mem_append_right _ (mem_cons_self ..), hax, Or.inr ⟨hxy, hyw⟩⟩
        · rintro ((hw' | ⟨hay, hyw⟩) | ⟨z, hz, haz, hzw⟩)
          · exact Or.inl (Or.inl hw')
          · exact Or.inl (Or.inr ⟨y, mem_append_right _ (mem_cons_self ..), hay, hyw⟩)
          · rcases mem_append.mp hz with hz | hz
            · rcases hzw with hzw | ⟨_, hyw⟩
              · exact Or.inl (Or.inr ⟨z, mem_append_left _ hz, haz, hzw⟩)
              · have hax : a.elim True (· < x) := by
                  cases a with
                  | none => trivial
                  | some _ => exact lt_of_lt_of_le haz (hbefore z hz)
                exact Or.inr ⟨hax, Or.inr hyw⟩
            · rcases mem_cons.mp hz with rfl | hz
              · exact hzw.elim (fun hxw ↦ Or.inr ⟨haz, Or.inl hxw⟩)
                  (fun ⟨_, hyw⟩ ↦ Or.inr ⟨haz, Or.inr hyw⟩)
              · exact hzw.elim (fun hzw ↦
                    Or.inl (Or.inr ⟨z, mem_append_right _ (mem_cons_of_mem y hz), haz, hzw⟩))
                  (fun ⟨hzy, _⟩ ↦ False.elim ((not_lt_of_ge (hafter z hz)) hzy))

private lemma exists_sortedGT_sublist_succ_iff_rowZeroStep (w : List α) (k : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = k + 1) ↔
      w ≠ [] ∧ ∃ s', s' <+ (rowZeroStep w).2 ∧ s'.SortedGT ∧ s'.length = k := by
  have hiff := hasBoundedDecSublist_iff_rowZeroStep w k none
  have hbase : ∀ (u : List α) (n : ℕ),
      hasBoundedDecSublist u n none ↔ ∃ s, s <+ u ∧ s.SortedGT ∧ s.length = n := by
    intro u n; simp [hasBoundedDecSublist]
  rw [← hbase w (k + 1), hiff]
  constructor
  · rintro (⟨s', hs', hsort', hlen', _⟩ | ⟨z, hz, _, hzw⟩)
    · have hs'ne : s' ≠ [] := fun hnil ↦ by simp [hnil] at hlen'
      obtain ⟨u, hu⟩ := exists_mem_of_ne_nil s' hs'ne
      obtain ⟨z, hz, _⟩ := exists_lt_mem_rowZeroStep_fst w u (hs'.subset hu)
      have hw : w ≠ [] := fun hwnil ↦ by simp [hwnil, rowZeroStep_nil] at hz
      refine ⟨hw, s'.tail, (tail_sublist s').trans hs', ?_, by simp [hlen']⟩
      cases s' with
      | nil => contradiction
      | cons _ _ => exact (pairwise_cons.mp hsort'.pairwise).2.sortedGT
    · have hw : w ≠ [] := fun hwnil ↦ by simp [hwnil, rowZeroStep_nil] at hz
      exact ⟨hw, (hbase _ k).mp (hasBoundedDecSublist_mono (a := none) (b := some z)
        (fun _ _ ↦ trivial) hzw)⟩
  · rintro ⟨hw, s', hs', hsort', hlen'⟩
    right
    cases s' with
    | nil =>
      subst hlen'
      obtain ⟨z, hz⟩ := exists_mem_of_ne_nil _ (mt (rowZeroStep_fst_eq_nil_iff w).mp hw)
      exact ⟨z, hz, trivial, hasBoundedDecSublist_zero _ (some z)⟩
    | cons b t =>
      let u := (b :: t).getLast (cons_ne_nil b t)
      obtain ⟨z, hz, hzu⟩ := exists_lt_mem_rowZeroStep_fst w u
        (hs'.subset (getLast_mem (cons_ne_nil b t)))
      refine ⟨z, hz, trivial, b :: t, hs', hsort', hlen', fun y hy ↦ ?_⟩
      have happ := dropLast_append_getLast (cons_ne_nil b t)
      have hle : (b :: t).SortedGE := hsort'.sortedGE
      rw [← happ] at hle hy
      rcases mem_append.mp hy with hy_drop | hy_last
      · exact hzu.trans_le ((pairwise_append.mp hle.pairwise).2.2 y hy_drop u
          (mem_singleton_self u))
      · exact (mem_singleton.mp hy_last) ▸ hzu

/-- Schensted's theorem for decreasing subsequences of words: there exists a strictly decreasing
subsequence of length `n` if and only if `n` is at most the number of rows (first-column height)
of the Robinson–Schensted insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst'
    (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = n) ↔ n ≤ (TauCeti.robinsonSchensted w).1.length := by
  suffices hmain : ∀ m : ℕ, ∀ u : List α, u.length ≤ m → ∀ k : ℕ,
      (∃ s, s <+ u ∧ s.SortedGT ∧ s.length = k) ↔
        k ≤ (TauCeti.robinsonSchensted u).1.length from hmain w.length w le_rfl n
  intro m; induction m with
  | zero =>
    intro u hu k
    obtain rfl : u = [] := length_eq_zero_iff.mp (Nat.le_zero.mp hu)
    cases k <;> simp [sortedGT_nil, TauCeti.robinsonSchensted_nil]
  | succ m ih =>
    intro u hu k; cases k with
    | zero => exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨[], nil_sublist u, sortedGT_nil, rfl⟩⟩
    | succ k =>
      by_cases hu0 : u = []
      · subst hu0; simp [TauCeti.robinsonSchensted_nil]
      · rw [exists_sortedGT_sublist_succ_iff_rowZeroStep,
          robinsonSchensted_fst_eq_cons_rowZeroStep hu0]
        have := length_rowZeroStep_snd_lt hu0
        rw [ih (rowZeroStep u).2 (by omega) k]; simp [hu0]

/-- For words without repeated letters, there exists a weakly decreasing subsequence of length `n`
if and only if `n` is at most the number of rows of the Robinson–Schensted insertion tableau. -/
theorem exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst
    (w : List α) (hw : w.Nodup) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGE ∧ s.length = n) ↔ n ≤ (TauCeti.robinsonSchensted w).1.length := by
  rw [← exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst']
  exact ⟨fun ⟨s, hs, hsort, hlen⟩ ↦ ⟨s, hs, hsort.sortedGT_of_nodup (hw.sublist hs), hlen⟩,
    fun ⟨s, hs, hsort, hlen⟩ ↦ ⟨s, hs, hsort.sortedGE, hlen⟩⟩

end SchenstedDecreasing

end List

namespace YoungDiagram

section LocalForwardRule

/-- Forward row-carry sequence for Fomin–Krattenthaler growth diagrams. -/
def growthCarry (ρ μ υ : YoungDiagram) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) - ρ.rowLen i

/-- Base value of the forward carry sequence at row `0`. -/
@[simp]
theorem growthCarry_zero (ρ μ υ : YoungDiagram) (m : ℕ) : growthCarry ρ μ υ m 0 = m := by rfl

/-- Recursive step of the forward carry sequence at row `i + 1`. -/
@[simp]
theorem growthCarry_succ (ρ μ υ : YoungDiagram) (m i : ℕ) :
    growthCarry ρ μ υ m (i + 1) =
      min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) - ρ.rowLen i := by rfl

/-- Under `υ.IsVerticalStrip ρ` and `m ≤ 1`, every forward carry is at most `1`. -/
theorem growthCarry_le_one {ρ μ υ : YoungDiagram} {m : ℕ}
    (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) (i : ℕ) : growthCarry ρ μ υ m i ≤ 1 := by
  cases i with
  | zero => exact hm
  | succ i => have := hυ.rowLen_le_succ i; rw [growthCarry_succ]; omega

/-- Under `μ.InterlacedBy ρ` and `υ.IsVerticalStrip ρ`, `ρ.rowLen i` never exceeds
`min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i)`. -/
theorem rowLen_le_min_growthCarry {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (i : ℕ) :
    ρ.rowLen i ≤ min (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  have := hμ.rowLen_le i; have := hυ.rowLen_le i; omega

/-- The forward carry vanishes at row `i + 1` whenever `υ.colLen 0 ≤ i`. -/
theorem growthCarry_eq_zero_of_colLen_le (ρ μ υ : YoungDiagram) (m : ℕ) {i : ℕ}
    (hi : υ.colLen 0 ≤ i) : growthCarry ρ μ υ m (i + 1) = 0 := by
  rw [growthCarry_succ, rowLen_eq_zero_iff.mpr hi]; omega

/-- Under `μ.InterlacedBy ρ`, the forward row-length sequence is antitone. -/
theorem antitone_max_growthCarry {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) :
    Antitone fun i ↦ max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have ⟨hsucc, hle⟩ := interlacedBy_iff.mp hμ i
  have hυanti : υ.rowLen (i + 1) ≤ υ.rowLen i := υ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rw [growthCarry_succ]; omega

/-- Local forward growth transition sending `(ρ, μ, υ, m)` (with `μ.InterlacedBy ρ`) to the Young
diagram with row lengths `max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i)`. -/
noncomputable def growthForward (ρ μ υ : YoungDiagram) (m : ℕ) : YoungDiagram := by
  classical
  exact if hμ : μ.InterlacedBy ρ then
    ofRowLensFin
      (fun i : Fin (max (μ.colLen 0) (υ.colLen 0) + 1) ↦
        max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i))
      (fun i j hij ↦ antitone_max_growthCarry υ m hμ hij)
  else ⊥

/-- Row lengths of `YoungDiagram.growthForward` under `μ.InterlacedBy ρ`. -/
theorem rowLen_growthForward {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (i : ℕ) :
    (growthForward ρ μ υ m).rowLen i =
      max (μ.rowLen i + growthCarry ρ μ υ m i) (υ.rowLen i) := by
  rw [growthForward]; split_ifs
  by_cases hi : i < max (μ.colLen 0) (υ.colLen 0) + 1
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · push Not at hi
    refine (rowLen_ofRowLensFin_eq_zero_of_le _ _ hi).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [growthCarry_eq_zero_of_colLen_le ρ μ υ m (by omega),
      rowLen_eq_zero_iff.mpr (by omega), rowLen_eq_zero_iff.mpr (by omega)]
    simp

/-- First-row length of `YoungDiagram.growthForward` under `μ.InterlacedBy ρ`. -/
theorem rowLen_zero_growthForward {ρ μ : YoungDiagram} (υ : YoungDiagram) (m : ℕ)
    (hμ : μ.InterlacedBy ρ) :
    (growthForward ρ μ υ m).rowLen 0 = max (μ.rowLen 0 + m) (υ.rowLen 0) := by
  rw [rowLen_growthForward υ m hμ 0, growthCarry_zero]

/-- Under `μ.InterlacedBy ρ` and `υ.IsVerticalStrip ρ`, `growthForward ρ μ υ m` is interlaced by
`υ`. -/
theorem interlacedBy_growthForward {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) :
    (growthForward ρ μ υ m).InterlacedBy υ := by
  rw [interlacedBy_iff]; intro i
  rw [rowLen_growthForward υ m hμ (i + 1), rowLen_growthForward υ m hμ i, growthCarry_succ]
  have := hμ.rowLen_succ_le i; have := hυ.rowLen_le i
  have : υ.rowLen (i + 1) ≤ υ.rowLen i := υ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Under `μ.InterlacedBy ρ`, `υ.IsVerticalStrip ρ`, and `m ≤ 1`, `growthForward ρ μ υ m` is a
vertical strip over `μ`. -/
theorem isVerticalStrip_growthForward {ρ μ υ : YoungDiagram} {m : ℕ}
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) :
    (growthForward ρ μ υ m).IsVerticalStrip μ := by
  rw [isVerticalStrip_iff]; intro i
  rw [rowLen_growthForward υ m hμ i]
  have := growthCarry_le_one (μ := μ) hυ hm i
  have := hμ.rowLen_le i; have := hυ.rowLen_le_succ i; omega

/-- Telescoping cell-count conservation
`(growthForward ρ μ υ m).card + ρ.card = μ.card + υ.card + m` under `μ.InterlacedBy ρ` and
`υ.IsVerticalStrip ρ`. -/
theorem card_growthForward {ρ μ υ : YoungDiagram} (m : ℕ)
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) :
    (growthForward ρ μ υ m).card + ρ.card = μ.card + υ.card + m := by
  let N := max (μ.colLen 0) (υ.colLen 0) + 1
  have hcol_lam : (growthForward ρ μ υ m).colLen 0 ≤ N := by
    rw [growthForward]; split_ifs; exact colLen_zero_ofRowLensFin_le _ _
  have hcol_μ : μ.colLen 0 ≤ N := by omega
  have hcol_ρ : ρ.colLen 0 ≤ N := (colLen_le_of_le hμ.le 0).trans hcol_μ
  rw [card_eq_sum_range_rowLen _ hcol_lam, card_eq_sum_range_rowLen _ hcol_ρ,
    card_eq_sum_range_rowLen _ hcol_μ, card_eq_sum_range_rowLen _ (by omega : υ.colLen 0 ≤ N)]
  have htel : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, (growthForward ρ μ υ m).rowLen i) +
        (∑ i ∈ Finset.range k, ρ.rowLen i) + growthCarry ρ μ υ m k =
        (∑ i ∈ Finset.range k, μ.rowLen i) + (∑ i ∈ Finset.range k, υ.rowLen i) + m := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      rw [rowLen_growthForward υ m hμ k, growthCarry_succ]
      have := rowLen_le_min_growthCarry m hμ hυ k; omega
  have hN := htel N
  rw [growthCarry_eq_zero_of_colLen_le ρ μ υ m (le_max_right _ _), add_zero] at hN
  exact hN

end LocalForwardRule

section LocalBackwardRule

/-- Backward carry sequence for growth diagrams, defined descending from `lam.colLen 0` to `0`. -/
def growthBackCarry (μ υ lam : YoungDiagram) (i : ℕ) : ℕ :=
  if lam.colLen 0 ≤ i then 0
  else lam.rowLen i - max (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1))
termination_by lam.colLen 0 - i

/-- The backward carry vanishes for all indices `i ≥ lam.colLen 0`. -/
theorem growthBackCarry_eq_zero_of_le (μ υ lam : YoungDiagram) {i : ℕ}
    (hi : lam.colLen 0 ≤ i) : growthBackCarry μ υ lam i = 0 := by
  rw [growthBackCarry]; split_ifs; rfl

/-- Uniform backward carry recurrence valid for all row indices `i : ℕ`. -/
theorem growthBackCarry_eq (μ υ lam : YoungDiagram) (i : ℕ) :
    growthBackCarry μ υ lam i =
      lam.rowLen i - max (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  rw [growthBackCarry]; split_ifs with hi
  · rw [rowLen_eq_zero_iff.mpr hi]; omega
  · rfl

/-- Under `lam.IsVerticalStrip μ`, every backward carry is at most `1`. -/
theorem growthBackCarry_le_one {μ lam : YoungDiagram} (υ : YoungDiagram)
    (hμ : lam.IsVerticalStrip μ) (i : ℕ) : growthBackCarry μ υ lam i ≤ 1 := by
  rw [growthBackCarry_eq]; have := hμ.rowLen_le_succ i; omega

/-- Under `lam.InterlacedBy υ`, the backward carry from row `i + 1` never exceeds `υ.rowLen i`. -/
theorem growthBackCarry_succ_le_rowLen (μ : YoungDiagram) {υ lam : YoungDiagram}
    (hυ : lam.InterlacedBy υ) (i : ℕ) : growthBackCarry μ υ lam (i + 1) ≤ υ.rowLen i := by
  rw [growthBackCarry_eq]; have := hυ.rowLen_succ_le i; omega

private lemma antitone_min_growthBackCarry {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    Antitone fun i ↦ min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [growthBackCarry_eq μ υ lam (i + 1)]
  have := hμ.rowLen_le (i + 1); have := hυ.rowLen_succ_le i
  have : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Local backward growth rule reconstructing `(ρ, m)` from `(μ, υ, lam)`. -/
noncomputable def growthBackward (μ υ lam : YoungDiagram) : YoungDiagram × ℕ := by
  classical
  exact (if h : lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ then
      ofRowLensFin
        (fun i : Fin (μ.colLen 0) ↦
          min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)))
        (fun i j hij ↦ antitone_min_growthBackCarry h.1 h.2 hij)
    else ⊥, growthBackCarry μ υ lam 0)

/-- The recovered cell entry of `YoungDiagram.growthBackward` is the row-`0` backward carry. -/
@[simp]
theorem snd_growthBackward (μ υ lam : YoungDiagram) :
    (growthBackward μ υ lam).2 = growthBackCarry μ υ lam 0 := by rfl

/-- Row lengths of `(growthBackward μ υ lam).1` under `lam.IsVerticalStrip μ` and
`lam.InterlacedBy υ`. -/
theorem rowLen_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) (i : ℕ) :
    (growthBackward μ υ lam).1.rowLen i =
      min (μ.rowLen i) (υ.rowLen i - growthBackCarry μ υ lam (i + 1)) := by
  have hcond : lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ := ⟨hμ, hυ⟩
  rw [growthBackward]; dsimp only; split_ifs
  by_cases hi : i < μ.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · push Not at hi
    refine (rowLen_ofRowLensFin_eq_zero_of_le _ _ hi).trans ?_
    rw [rowLen_eq_zero_iff.mpr hi]; omega

/-- Under `lam.IsVerticalStrip μ` and `lam.InterlacedBy υ`, `μ` is interlaced by
`(growthBackward μ υ lam).1`. -/
theorem interlacedBy_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    μ.InterlacedBy (growthBackward μ υ lam).1 := by
  rw [interlacedBy_iff]; intro i
  rw [rowLen_fst_growthBackward hμ hυ i, growthBackCarry_eq μ υ lam (i + 1)]
  have := hμ.rowLen_le (i + 1); have := hυ.rowLen_succ_le i
  have : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Under `lam.IsVerticalStrip μ` and `lam.InterlacedBy υ`, `υ` is a vertical strip over
`(growthBackward μ υ lam).1`. -/
theorem isVerticalStrip_fst_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    υ.IsVerticalStrip (growthBackward μ υ lam).1 := by
  rw [isVerticalStrip_iff]; intro i
  rw [rowLen_fst_growthBackward hμ hυ i]
  have := growthBackCarry_le_one υ hμ (i + 1)
  have := hυ.rowLen_le i; have := hμ.rowLen_le_succ i; omega

/-- Under `lam.IsVerticalStrip μ`, `(growthBackward μ υ lam).2 ≤ 1`. -/
theorem snd_growthBackward_le_one {μ lam : YoungDiagram} (υ : YoungDiagram)
    (hμ : lam.IsVerticalStrip μ) : (growthBackward μ υ lam).2 ≤ 1 :=
  growthBackCarry_le_one υ hμ 0

/-- Left-inverse law: `growthBackward` recovers `(ρ, m)` from `growthForward ρ μ υ m`. -/
theorem growthBackward_growthForward {ρ μ υ : YoungDiagram} {m : ℕ}
    (hμ : μ.InterlacedBy ρ) (hυ : υ.IsVerticalStrip ρ) (hm : m ≤ 1) :
    growthBackward μ υ (growthForward ρ μ υ m) = (ρ, m) := by
  let lam := growthForward ρ μ υ m
  have hlam_vs := isVerticalStrip_growthForward hμ hυ hm
  have hlam_int := interlacedBy_growthForward m hμ hυ
  let N := max (lam.colLen 0) (υ.colLen 0) + 1
  have hcarry_eq : ∀ i : ℕ, growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := by
    have hge : ∀ i : ℕ, N ≤ i → growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [growthBackCarry_eq_zero_of_le μ υ lam (by omega),
        growthCarry_eq_zero_of_colLen_le ρ μ υ m (by omega)]
    have hdown : ∀ k i : ℕ, N - i ≤ k → growthBackCarry μ υ lam i = growthCarry ρ μ υ m i := by
      intro k; induction k with
      | zero => exact fun i hi ↦ hge i (by omega)
      | succ k ih =>
        intro i hi
        by_cases hNi : N ≤ i
        · exact hge i hNi
        · rw [growthBackCarry_eq, ih (i + 1) (by omega), rowLen_growthForward υ m hμ i,
            growthCarry_succ]
          have := hμ.rowLen_le i; have ⟨_, _⟩ := isVerticalStrip_iff.mp hυ i
          have := growthCarry_le_one (μ := μ) hυ hm i; omega
    exact fun i ↦ hdown (N - i) i le_rfl
  have hfst : (growthBackward μ υ lam).1 = ρ := by
    apply rowLen_injective; ext i
    rw [rowLen_fst_growthBackward hlam_vs hlam_int i, hcarry_eq (i + 1), growthCarry_succ]
    have := hμ.rowLen_le i; have ⟨_, _⟩ := isVerticalStrip_iff.mp hυ i
    have := growthCarry_le_one (μ := μ) hυ hm i; omega
  exact Prod.ext hfst (by rw [snd_growthBackward, hcarry_eq 0, growthCarry_zero])

/-- Right-inverse law: `growthForward` applied to `growthBackward μ υ lam` recovers `lam`. -/
theorem growthForward_growthBackward {μ υ lam : YoungDiagram}
    (hμ : lam.IsVerticalStrip μ) (hυ : lam.InterlacedBy υ) :
    growthForward (growthBackward μ υ lam).1 μ υ (growthBackward μ υ lam).2 = lam := by
  let ρ := (growthBackward μ υ lam).1
  let m := (growthBackward μ υ lam).2
  have hρ_int := interlacedBy_fst_growthBackward hμ hυ
  have hcarry_eq : ∀ i : ℕ, growthCarry ρ μ υ m i = growthBackCarry μ υ lam i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [growthCarry_succ, ih]
      change min (μ.rowLen i + growthBackCarry μ υ lam i) (υ.rowLen i) -
          (growthBackward μ υ lam).1.rowLen i = growthBackCarry μ υ lam (i + 1)
      rw [rowLen_fst_growthBackward hμ hυ i, growthBackCarry_eq μ υ lam i]
      have ⟨_, _⟩ := isVerticalStrip_iff.mp hμ i; have := hυ.rowLen_le i
      have := growthBackCarry_le_one υ hμ (i + 1)
      have := growthBackCarry_succ_le_rowLen μ hυ i; omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward υ m hρ_int i, hcarry_eq i, growthBackCarry_eq μ υ lam i]
  have ⟨_, _⟩ := isVerticalStrip_iff.mp hμ i; have := hυ.rowLen_le i
  have := growthBackCarry_le_one υ hμ (i + 1)
  have := growthBackCarry_succ_le_rowLen μ hυ i; omega

/-- Krattenthaler's local growth bijection between valid south-west data `(ρ, m)` and valid
north-east corners `lam` for fixed `(μ, υ)`. -/
noncomputable def growthLocalEquiv (μ υ : YoungDiagram) :
    {p : YoungDiagram × ℕ // μ.InterlacedBy p.1 ∧ υ.IsVerticalStrip p.1 ∧ p.2 ≤ 1} ≃
      {lam : YoungDiagram // lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ} where
  toFun p := ⟨growthForward p.val.1 μ υ p.val.2,
    isVerticalStrip_growthForward p.property.1 p.property.2.1 p.property.2.2,
    interlacedBy_growthForward p.val.2 p.property.1 p.property.2.1⟩
  invFun lam := ⟨growthBackward μ υ lam.val,
    interlacedBy_fst_growthBackward lam.property.1 lam.property.2,
    isVerticalStrip_fst_growthBackward lam.property.1 lam.property.2,
    snd_growthBackward_le_one υ lam.property.1⟩
  left_inv p :=
    Subtype.ext (growthBackward_growthForward p.property.1 p.property.2.1 p.property.2.2)
  right_inv lam := Subtype.ext (growthForward_growthBackward lam.property.1 lam.property.2)

/-- Underlying diagram of `YoungDiagram.growthLocalEquiv`. -/
@[simp]
theorem growthLocalEquiv_apply_coe (μ υ : YoungDiagram)
    (p : {p : YoungDiagram × ℕ // μ.InterlacedBy p.1 ∧ υ.IsVerticalStrip p.1 ∧ p.2 ≤ 1}) :
    (growthLocalEquiv μ υ p : YoungDiagram) = growthForward p.val.1 μ υ p.val.2 := by rfl

/-- Underlying `(ρ, m)` pair of `(YoungDiagram.growthLocalEquiv μ υ).symm`. -/
@[simp]
theorem growthLocalEquiv_symm_apply_coe (μ υ : YoungDiagram)
    (lam : {lam : YoungDiagram // lam.IsVerticalStrip μ ∧ lam.InterlacedBy υ}) :
    ((growthLocalEquiv μ υ).symm lam : YoungDiagram × ℕ) = growthBackward μ υ lam.val := by rfl

end LocalBackwardRule

section StepCoverSpecialization

private lemma interlacedBy_self (ρ : YoungDiagram) : ρ.InterlacedBy ρ :=
  interlacedBy_iff.mpr fun i ↦ ⟨ρ.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

private lemma rowLen_sup_eq (μ ν : YoungDiagram) (i : ℕ) :
    (μ ⊔ ν).rowLen i = max (μ.rowLen i) (ν.rowLen i) := by
  apply le_antisymm
  · by_contra h
    have hlt : max (μ.rowLen i) (ν.rowLen i) < (μ ⊔ ν).rowLen i := lt_of_not_ge h
    have hmem := mem_iff_lt_rowLen.mpr hlt
    rw [mem_sup, mem_iff_lt_rowLen, mem_iff_lt_rowLen] at hmem
    omega
  · exact max_le (rowLen_le_of_le le_sup_left i) (rowLen_le_of_le le_sup_right i)

/-- Covered-pair factorization on `YoungDiagram`: if `μ < ν` and `ν.card ≤ μ.card + 1`, then `ν`
is obtained from `μ` by adding a unique addable cell `c`. -/
theorem exists_isAddable_of_le_card_le {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card ≤ μ.card + 1) (hne : μ ≠ ν) :
    ∃ c : ℕ × ℕ, μ.IsAddable c ∧ ν = μ.addCell c := by
  have hsub : μ.cells ⊂ ν.cells := cells_ssubset_iff.mpr (lt_of_le_of_ne hle hne)
  have hlt : μ.cells.card < ν.cells.card := Finset.card_lt_card hsub
  have hsdiff : (ν.cells \ μ.cells).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub.subset
    have hc : ν.cells.card ≤ μ.cells.card + 1 := hcard
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff
  have hc_mem : c ∈ ν.cells \ μ.cells := hc ▸ Finset.mem_singleton_self c
  have hc_not : c ∉ μ := (Finset.mem_sdiff.mp hc_mem).2
  have hcells_eq : insert c μ.cells = ν.cells := by
    rw [← Finset.singleton_union, ← hc, Finset.sdiff_union_of_subset hsub.subset]
  have hadd : μ.IsAddable c := by
    rw [isAddable_iff_isLowerSet]
    refine ⟨hc_not, ?_⟩
    rw [show insert c (μ.cells : Set (ℕ × ℕ)) = (ν.cells : Set (ℕ × ℕ)) by
      ext x; simp [← hcells_eq]]
    exact ν.isLowerSet
  exact ⟨c, hadd, YoungDiagram.ext (by rw [hadd.cells_addCell_eq_insert, hcells_eq])⟩

/-- A step-cover `ρ ≤ μ` with `μ.card ≤ ρ.card + 1` is a horizontal interlacing
`μ.InterlacedBy ρ`. -/
theorem interlacedBy_of_le_card_le {ρ μ : YoungDiagram} (hle : ρ ≤ μ)
    (hcard : μ.card ≤ ρ.card + 1) : μ.InterlacedBy ρ := by
  by_cases hne : ρ = μ
  · subst hne; exact interlacedBy_self ρ
  · obtain ⟨c, hc, rfl⟩ := exists_isAddable_of_le_card_le hle hcard hne
    rw [interlacedBy_iff]
    intro i
    rw [hc.rowLen_addCell, hc.rowLen_addCell]
    have hanti := ρ.rowLen_anti i (i + 1) (Nat.le_succ i)
    by_cases h1 : c.1 = i <;> by_cases h2 : c.1 = i + 1
    · omega
    · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · have hlt := (isAddable_iff_rowLen.mp hc).2 i (by omega)
      have hsnd := (isAddable_iff_rowLen.mp hc).1
      rw [h2] at hsnd; simp only [h2, ↓reduceIte]; split_ifs <;> omega
    · simp only [h1, h2, ↓reduceIte]; exact ⟨hanti, le_rfl⟩

/-- A step-cover `ρ ≤ μ` with `μ.card ≤ ρ.card + 1` is a vertical strip `μ.IsVerticalStrip ρ`. -/
theorem isVerticalStrip_of_le_card_le {ρ μ : YoungDiagram} (hle : ρ ≤ μ)
    (hcard : μ.card ≤ ρ.card + 1) : μ.IsVerticalStrip ρ := by
  by_cases hne : ρ = μ
  · subst hne; exact isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
  · obtain ⟨c, hc, rfl⟩ := exists_isAddable_of_le_card_le hle hcard hne
    rw [isVerticalStrip_iff]
    intro i
    rw [hc.rowLen_addCell]
    split_ifs <;> omega

/-- When `m = 1` and all three south-west corners coincide, `growthForward` adds a cell at `0`. -/
theorem growthForward_self_one (ρ : YoungDiagram) :
    growthForward ρ ρ ρ 1 = ρ.addCell (0, ρ.rowLen 0) := by
  have hadd : ρ.IsAddable (0, ρ.rowLen 0) :=
    isAddable_iff_rowLen.mpr ⟨rfl, fun _ h ↦ by omega⟩
  have hcarry : ∀ i : ℕ, growthCarry ρ ρ ρ 1 (i + 1) = 0 := by
    intro i; induction i with
    | zero => simp [growthCarry]
    | succ i _ => simp [growthCarry]
  apply rowLen_injective; ext i
  rw [rowLen_growthForward ρ 1 (interlacedBy_self ρ) i, hadd.rowLen_addCell]
  cases i with
  | zero => simp [growthCarry_zero]
  | succ i => rw [hcarry i]; simp

/-- When `ρ = μ` and `ρ ≤ υ`, `growthForward ρ μ υ 0` returns `υ`. -/
theorem growthForward_eq_right_of_eq_left {ρ μ υ : YoungDiagram} (hρμ : ρ = μ)
    (hρυ : ρ ≤ υ) : growthForward ρ μ υ 0 = υ := by
  subst hρμ
  have hcarry : ∀ i : ℕ, growthCarry ρ ρ υ 0 i = 0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [growthCarry_succ, ih, Nat.add_zero]
      have hle : ρ.rowLen i ≤ υ.rowLen i := rowLen_le_of_le hρυ i
      omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward υ 0 (interlacedBy_self ρ) i, hcarry i, Nat.add_zero]
  exact max_eq_right (rowLen_le_of_le hρυ i)

/-- When `μ.InterlacedBy ρ` and `ρ = υ`, `growthForward ρ μ υ 0` returns `μ`. -/
theorem growthForward_eq_left_of_eq_right {ρ μ υ : YoungDiagram} (hμ : μ.InterlacedBy ρ)
    (hρυ : ρ = υ) : growthForward ρ μ υ 0 = μ := by
  subst hρυ
  have hcarry : ∀ i : ℕ, growthCarry ρ μ ρ 0 i = 0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [growthCarry_succ, ih, Nat.add_zero]
      have hle : ρ.rowLen i ≤ μ.rowLen i := hμ.rowLen_le i
      omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward ρ 0 hμ i, hcarry i, Nat.add_zero]
  exact max_eq_left (hμ.rowLen_le i)

/-- When `μ` and `υ` are distinct step-covers of `ρ`, `growthForward ρ μ υ 0 = μ ⊔ υ`. -/
theorem growthForward_eq_sup_of_le_card_le {ρ μ υ : YoungDiagram}
    (hμ : ρ ≤ μ) (hμc : μ.card ≤ ρ.card + 1)
    (hυ : ρ ≤ υ) (hυc : υ.card ≤ ρ.card + 1) (hne : μ ≠ υ) :
    growthForward ρ μ υ 0 = μ ⊔ υ := by
  by_cases hρμ : ρ = μ
  · rw [growthForward_eq_right_of_eq_left hρμ hυ, ← hρμ, sup_of_le_right hυ]
  · by_cases hρυ : ρ = υ
    · rw [growthForward_eq_left_of_eq_right (interlacedBy_of_le_card_le hμ hμc) hρυ,
        ← hρυ, sup_of_le_left hμ]
    · obtain ⟨c₁, hc₁, rfl⟩ := exists_isAddable_of_le_card_le hμ hμc hρμ
      obtain ⟨c₂, hc₂, rfl⟩ := exists_isAddable_of_le_card_le hυ hυc hρυ
      have hc_ne : c₁.1 ≠ c₂.1 := fun h ↦
        hne (by rw [hc₁.eq_of_fst_eq hc₂ h])
      have hcarry : ∀ i : ℕ, growthCarry ρ (ρ.addCell c₁) (ρ.addCell c₂) 0 i = 0 := by
        intro i; induction i with
        | zero => rfl
        | succ i ih =>
          rw [growthCarry_succ, ih, Nat.add_zero, hc₁.rowLen_addCell, hc₂.rowLen_addCell]
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hc_ne
          · simp
          · simp
          · simp
      apply rowLen_injective; ext i
      rw [rowLen_growthForward (ρ.addCell c₂) 0 (interlacedBy_of_le_card_le hμ hμc) i,
        hcarry i, Nat.add_zero, rowLen_sup_eq]

/-- When `μ = υ = ρ.addCell c` for an addable cell `c`, `growthForward ρ μ υ 0` adds a cell in
row `c.1 + 1`. -/
theorem growthForward_addCell_self {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : ρ.IsAddable c) :
    growthForward ρ (ρ.addCell c) (ρ.addCell c) 0 =
      (ρ.addCell c).addCell (c.1 + 1, (ρ.addCell c).rowLen (c.1 + 1)) := by
  have hμ : (ρ.addCell c).InterlacedBy ρ :=
    interlacedBy_of_le_card_le (le_addCell ρ c) (by rw [hc.card_addCell])
  have hadd' : (ρ.addCell c).IsAddable (c.1 + 1, (ρ.addCell c).rowLen (c.1 + 1)) := by
    refine isAddable_iff_rowLen.mpr ⟨rfl, fun i' hi' ↦ ?_⟩
    obtain rfl : i' = c.1 := by omega
    rw [hc.rowLen_addCell, hc.rowLen_addCell]
    have hanti := ρ.rowLen_anti c.1 (c.1 + 1) (Nat.le_succ _)
    simp only [↓reduceIte, show c.1 ≠ c.1 + 1 by omega]; omega
  have hcarry : ∀ i : ℕ,
      growthCarry ρ (ρ.addCell c) (ρ.addCell c) 0 i = if i = c.1 + 1 then 1 else 0 := by
    intro i; induction i with
    | zero => simp [growthCarry_zero]
    | succ i ih =>
      rw [growthCarry_succ, ih, hc.rowLen_addCell]
      have hanti := ρ.rowLen_anti c.1 (c.1 + 1) (Nat.le_succ _)
      split_ifs <;> omega
  apply rowLen_injective; ext i
  rw [rowLen_growthForward (ρ.addCell c) 0 hμ i, hcarry i, hadd'.rowLen_addCell, hc.rowLen_addCell]
  split_ifs <;> omega

/-- Symmetry of `growthForward` on step-cover squares. -/
theorem growthForward_stepCover_symm {ρ μ υ : YoungDiagram} {b : Bool}
    (hμ : ρ ≤ μ) (hμc : μ.card ≤ ρ.card + 1)
    (hυ : ρ ≤ υ) (hυc : υ.card ≤ ρ.card + 1) (hb : b = true → ρ = μ ∧ ρ = υ) :
    growthForward ρ μ υ (if b then 1 else 0) = growthForward ρ υ μ (if b then 1 else 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hne : μ = υ
    · subst hne; rfl
    · rw [growthForward_eq_sup_of_le_card_le hμ hμc hυ hυc hne,
        growthForward_eq_sup_of_le_card_le hυ hυc hμ hμc (Ne.symm hne), sup_comm]
  · obtain ⟨rfl, rfl⟩ := hb rfl; rfl

/-- Left step-cover output bound for `growthForward`. -/
theorem card_growthForward_stepCover_le_left {ρ μ υ : YoungDiagram} {b : Bool}
    (hμ : ρ ≤ μ) (hμc : μ.card ≤ ρ.card + 1)
    (hυ : ρ ≤ υ) (hυc : υ.card ≤ ρ.card + 1) (hb : b = true → ρ = μ ∧ ρ = υ) :
    (growthForward ρ μ υ (if b then 1 else 0)).card ≤ μ.card + 1 := by
  have hcard := card_growthForward (if b then 1 else 0)
    (interlacedBy_of_le_card_le hμ hμc) (isVerticalStrip_of_le_card_le hυ hυc)
  cases b
  · have hle : ρ.card ≤ υ.card := Finset.card_le_card hυ
    change ρ.cells.card ≤ υ.cells.card at hle
    have hυc' : υ.cells.card ≤ ρ.cells.card + 1 := hυc
    change (growthForward ρ μ υ 0).cells.card + ρ.cells.card =
      μ.cells.card + υ.cells.card + 0 at hcard
    change (growthForward ρ μ υ 0).cells.card ≤ μ.cells.card + 1
    omega
  · obtain ⟨rfl, rfl⟩ := hb rfl
    change (growthForward ρ ρ ρ 1).cells.card + ρ.cells.card =
      ρ.cells.card + ρ.cells.card + 1 at hcard
    change (growthForward ρ ρ ρ 1).cells.card ≤ ρ.cells.card + 1
    omega

/-- Right step-cover output bound for `growthForward`. -/
theorem card_growthForward_stepCover_le_right {ρ μ υ : YoungDiagram} {b : Bool}
    (hμ : ρ ≤ μ) (hμc : μ.card ≤ ρ.card + 1)
    (hυ : ρ ≤ υ) (hυc : υ.card ≤ ρ.card + 1) (hb : b = true → ρ = μ ∧ ρ = υ) :
    (growthForward ρ μ υ (if b then 1 else 0)).card ≤ υ.card + 1 := by
  rw [growthForward_stepCover_symm hμ hμc hυ hυc hb]
  exact card_growthForward_stepCover_le_left hυ hυc hμ hμc fun h ↦ (hb h).symm

/-- When all three corners are equal, `growthBackward` returns `(lam, 0)`. -/
theorem growthBackward_self (lam : YoungDiagram) : growthBackward lam lam lam = (lam, 0) := by
  have h := growthBackward_growthForward (interlacedBy_self lam)
    (isVerticalStrip_of_le_card_le le_rfl (Nat.le_succ _)) (m := 0) (Nat.zero_le _)
  rwa [growthForward_eq_right_of_eq_left rfl le_rfl] at h

/-- When `μ = lam` and `υ` is a step-cover under `lam`, `growthBackward lam υ lam = (υ, 0)`. -/
theorem growthBackward_eq_right_of_eq_left {υ lam : YoungDiagram}
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1) :
    growthBackward lam υ lam = (υ, 0) := by
  have h := growthBackward_growthForward (interlacedBy_of_le_card_le hυ hυc)
    (isVerticalStrip_of_le_card_le le_rfl (Nat.le_succ _)) (m := 0) (Nat.zero_le _)
  rwa [growthForward_eq_left_of_eq_right (interlacedBy_of_le_card_le hυ hυc) rfl] at h

/-- When `υ = lam` and `μ` is a step-cover under `lam`, `growthBackward μ lam lam = (μ, 0)`. -/
theorem growthBackward_eq_left_of_eq_right {μ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1) :
    growthBackward μ lam lam = (μ, 0) := by
  have h := growthBackward_growthForward (interlacedBy_self μ)
    (isVerticalStrip_of_le_card_le hμ hμc) (m := 0) (Nat.zero_le _)
  rwa [growthForward_eq_right_of_eq_left rfl hμ] at h

/-- When `μ` and `υ` are distinct step-covers under `lam`, `growthBackward μ υ lam = (μ ⊓ υ, 0)`. -/
theorem growthBackward_eq_of_ne {μ υ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1)
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1) (hne : μ ≠ υ) :
    growthBackward μ υ lam = (μ ⊓ υ, 0) := by
  by_cases hne1 : μ = lam
  · subst hne1
    rw [growthBackward_eq_right_of_eq_left hυ hυc, inf_of_le_right hυ]
  · by_cases hne2 : υ = lam
    · subst hne2
      rw [growthBackward_eq_left_of_eq_right hμ hμc, inf_of_le_left hμ]
    · obtain ⟨c₁, hc₁, rfl⟩ := exists_isAddable_of_le_card_le hμ hμc hne1
      obtain ⟨c₂, hc₂, heq⟩ := exists_isAddable_of_le_card_le hυ hυc hne2
      have hc_ne : c₁ ≠ c₂ := fun h ↦ by
        apply hne
        have h1 : (μ.addCell c₁).cells = (υ.addCell c₂).cells := congrArg YoungDiagram.cells heq
        rw [hc₁.cells_addCell_eq_insert, hc₂.cells_addCell_eq_insert, h] at h1
        have hmem : ∀ x, x ∈ μ ↔ x ∈ υ := fun x ↦ by
          have hx : x ∈ insert c₂ μ.cells ↔ x ∈ insert c₂ υ.cells := by rw [h1]
          simp only [Finset.mem_insert, mem_cells] at hx
          constructor
          · intro hxμ
            have hxne : x ≠ c₂ := fun he ↦ hc₁.notMem (h ▸ he ▸ hxμ)
            exact (hx.mp (Or.inr hxμ)).resolve_left hxne
          · intro hxυ
            have hxne : x ≠ c₂ := fun he ↦ hc₂.notMem (he ▸ hxυ)
            exact (hx.mpr (Or.inr hxυ)).resolve_left hxne
        exact YoungDiagram.ext (Finset.ext hmem)
      have hc₁_mem : c₁ ∈ υ := by
        have : c₁ ∈ μ.addCell c₁ := mem_addCell_self μ c₁
        rw [heq, hc₂.mem_addCell_iff] at this
        exact this.resolve_right hc_ne
      have hc₂_mem : c₂ ∈ μ := by
        have : c₂ ∈ υ.addCell c₂ := mem_addCell_self υ c₂
        rw [← heq, hc₁.mem_addCell_iff] at this
        exact this.resolve_right hc_ne.symm
      have hc₂_cor : μ.IsCorner c₂ := by
        rw [isCorner_def]
        refine ⟨hc₂_mem, fun hmem ↦ hc₂.notMem ?_, fun hmem ↦ hc₂.notMem ?_⟩
        · have h1 : (c₂.1, c₂.2 + 1) ∈ μ.addCell c₁ := le_addCell μ c₁ hmem
          rw [heq] at h1
          exact υ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩)
            ((hc₂.mem_addCell_iff.mp h1).resolve_right (by
              intro he; have := congrArg Prod.snd he; omega))
        · have h1 : (c₂.1 + 1, c₂.2) ∈ μ.addCell c₁ := le_addCell μ c₁ hmem
          rw [heq] at h1
          exact υ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩)
            ((hc₂.mem_addCell_iff.mp h1).resolve_right (by
              intro he; have := congrArg Prod.fst he; omega))
      have hc₁_cor : υ.IsCorner c₁ := by
        rw [isCorner_def]
        refine ⟨hc₁_mem, fun hmem ↦ hc₁.notMem ?_, fun hmem ↦ hc₁.notMem ?_⟩
        · have h1 : (c₁.1, c₁.2 + 1) ∈ υ.addCell c₂ := le_addCell υ c₂ hmem
          rw [← heq] at h1
          exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩)
            ((hc₁.mem_addCell_iff.mp h1).resolve_right (by
              intro he; have := congrArg Prod.snd he; omega))
        · have h1 : (c₁.1 + 1, c₁.2) ∈ υ.addCell c₂ := le_addCell υ c₂ hmem
          rw [← heq] at h1
          exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩)
            ((hc₁.mem_addCell_iff.mp h1).resolve_right (by
              intro he; have := congrArg Prod.fst he; omega))
      have hinf_eq : μ ⊓ υ = μ.erase c₂ := by
        apply YoungDiagram.ext; ext x
        simp only [mem_cells, mem_inf, hc₂_cor.mem_erase_iff]
        constructor
        · rintro ⟨hxμ, hxυ⟩
          exact ⟨hxμ, fun h ↦ hc₂.notMem (h ▸ hxυ)⟩
        · rintro ⟨hxμ, hxne⟩
          refine ⟨hxμ, ?_⟩
          have hx1 : x ∈ μ.addCell c₁ := le_addCell μ c₁ hxμ
          rw [heq, hc₂.mem_addCell_iff] at hx1
          exact hx1.resolve_right hxne
      have hinf_eq' : μ ⊓ υ = υ.erase c₁ := by
        apply YoungDiagram.ext; ext x
        simp only [mem_cells, mem_inf, hc₁_cor.mem_erase_iff]
        constructor
        · rintro ⟨hxμ, hxυ⟩
          exact ⟨hxυ, fun h ↦ hc₁.notMem (h ▸ hxμ)⟩
        · rintro ⟨hxυ, hxne⟩
          have hx2 : x ∈ υ.addCell c₂ := le_addCell υ c₂ hxυ
          rw [← heq, hc₁.mem_addCell_iff] at hx2
          exact ⟨hx2.resolve_right hxne, hxυ⟩
      have hρμ : μ ⊓ υ ≤ μ := inf_le_left
      have hρυ : μ ⊓ υ ≤ υ := inf_le_right
      have hρμc : μ.card ≤ (μ ⊓ υ).card + 1 := by rw [hinf_eq, ← hc₂_cor.card_erase]
      have hρυc : υ.card ≤ (μ ⊓ υ).card + 1 := by rw [hinf_eq', ← hc₁_cor.card_erase]
      have hfwd : growthForward (μ ⊓ υ) μ υ 0 = μ.addCell c₁ := by
        rw [growthForward_eq_sup_of_le_card_le hρμ hρμc hρυ hρυc hne]
        have hle1 : μ ≤ μ.addCell c₁ := le_addCell μ c₁
        have hle2 : υ ≤ μ.addCell c₁ := heq ▸ le_addCell υ c₂
        have hsup_le : μ ⊔ υ ≤ μ.addCell c₁ := sup_le hle1 hle2
        have hlt : μ < μ ⊔ υ := lt_of_le_of_ne le_sup_left fun h ↦ by
          have : υ ≤ μ := h ▸ le_sup_right
          have hc1 : (μ.addCell c₁).card = μ.card + 1 := hc₁.card_addCell
          have hc2 : (υ.addCell c₂).card = υ.card + 1 := hc₂.card_addCell
          have hceq : (μ.addCell c₁).cells.card = (υ.addCell c₂).cells.card :=
            congrArg (Finset.card ∘ YoungDiagram.cells) heq
          have hcm : μ.cells.card = υ.cells.card := by
            change (μ.addCell c₁).cells.card = μ.cells.card + 1 at hc1
            change (υ.addCell c₂).cells.card = υ.cells.card + 1 at hc2
            omega
          exact hne (YoungDiagram.ext (Finset.eq_of_subset_of_card_le this hcm.le)).symm
        have hclt := Finset.card_lt_card (cells_ssubset_iff.mpr hlt)
        have hca : (μ.addCell c₁).card = μ.card + 1 := hc₁.card_addCell
        change μ.cells.card < (μ ⊔ υ).cells.card at hclt
        change (μ.addCell c₁).cells.card = μ.cells.card + 1 at hca
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsup_le (by omega))
      rw [← hfwd]
      exact growthBackward_growthForward (interlacedBy_of_le_card_le hρμ hρμc)
        (isVerticalStrip_of_le_card_le hρυ hρυc) (Nat.zero_le _)

/-- When `lam` adds a cell in row `0` over `μ = υ`, `growthBackward μ μ lam = (μ, 1)`. -/
theorem growthBackward_addCell_zero (μ : YoungDiagram) :
    growthBackward μ μ (μ.addCell (0, μ.rowLen 0)) = (μ, 1) := by
  have h := growthBackward_growthForward (interlacedBy_self μ)
    (isVerticalStrip_of_le_card_le le_rfl (Nat.le_succ _)) (m := 1) le_rfl
  rwa [growthForward_self_one] at h

/-- When `lam = μ.addCell c` with `0 < c.1` and `μ = υ`, `growthBackward μ μ lam` erases the corner
at the end of row `c.1 - 1`. -/
theorem growthBackward_addCell_succ {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : μ.IsAddable c) (hc0 : 0 < c.1) :
    growthBackward μ μ (μ.addCell c) = (μ.erase (c.1 - 1, μ.rowLen (c.1 - 1) - 1), 0) := by
  have hlt : μ.rowLen c.1 < μ.rowLen (c.1 - 1) := by
    have := (isAddable_iff_rowLen.mp hc).2 (c.1 - 1) (by omega)
    rw [(isAddable_iff_rowLen.mp hc).1] at this; exact this
  have hpos : 0 < μ.rowLen (c.1 - 1) := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hcor : μ.IsCorner (c.1 - 1, μ.rowLen (c.1 - 1) - 1) := by
    rw [isCorner_def]
    refine ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
    · rw [Nat.sub_add_cancel hpos, mem_iff_lt_rowLen]; exact lt_irrefl _
    · rw [Nat.sub_add_cancel hc0, mem_iff_lt_rowLen]; omega
  have hadd_er := hcor.isAddable_erase
  have hμ_eq : (μ.erase (c.1 - 1, μ.rowLen (c.1 - 1) - 1)).addCell
      (c.1 - 1, μ.rowLen (c.1 - 1) - 1) = μ := hcor.addCell_erase
  have hfwd : growthForward (μ.erase (c.1 - 1, μ.rowLen (c.1 - 1) - 1)) μ μ 0 = μ.addCell c := by
    have hc_eq : c = ((c.1 - 1) + 1, μ.rowLen ((c.1 - 1) + 1)) := by
      ext
      · omega
      · rw [Nat.sub_add_cancel hc0, (isAddable_iff_rowLen.mp hc).1]
    have h := growthForward_addCell_self hadd_er
    rw [hμ_eq] at h
    have h1 : c.1 - 1 + 1 = c.1 := Nat.sub_add_cancel hc0
    rw [h1, ← (isAddable_iff_rowLen.mp hc).1, ← Prod.eta c] at h
    exact h
  have h := growthBackward_growthForward
    (interlacedBy_of_le_card_le (erase_le μ _) (by rw [← hcor.card_erase]))
    (isVerticalStrip_of_le_card_le (erase_le μ _) (by rw [← hcor.card_erase]))
    (m := 0) (Nat.zero_le _)
  rwa [hfwd] at h

/-- Symmetry of `growthBackward` on step-cover squares. -/
theorem growthBackward_stepCover_symm {μ υ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1)
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1) :
    growthBackward μ υ lam = growthBackward υ μ lam := by
  by_cases hne : μ = υ
  · subst hne; rfl
  · rw [growthBackward_eq_of_ne hμ hμc hυ hυc hne,
      growthBackward_eq_of_ne hυ hυc hμ hμc (Ne.symm hne), inf_comm]

/-- Left step-cover cardinality bound for `(growthBackward μ υ lam).1`. -/
theorem card_le_fst_growthBackward_stepCover_left {μ υ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1)
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1) :
    μ.card ≤ (growthBackward μ υ lam).1.card + 1 := by
  have hfwd := growthForward_growthBackward
    (isVerticalStrip_of_le_card_le hμ hμc) (interlacedBy_of_le_card_le hυ hυc)
  have hcard := card_growthForward (growthBackward μ υ lam).2
    (interlacedBy_fst_growthBackward
      (isVerticalStrip_of_le_card_le hμ hμc) (interlacedBy_of_le_card_le hυ hυc))
    (isVerticalStrip_fst_growthBackward
      (isVerticalStrip_of_le_card_le hμ hμc) (interlacedBy_of_le_card_le hυ hυc))
  rw [hfwd] at hcard
  have hle : lam.card ≤ υ.card + 1 := hυc
  change lam.cells.card ≤ υ.cells.card + 1 at hle
  change lam.cells.card + (growthBackward μ υ lam).1.cells.card =
    μ.cells.card + υ.cells.card + (growthBackward μ υ lam).2 at hcard
  change μ.cells.card ≤ (growthBackward μ υ lam).1.cells.card + 1
  omega

/-- Right step-cover cardinality bound for `(growthBackward μ υ lam).1`. -/
theorem card_le_fst_growthBackward_stepCover_right {μ υ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1)
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1) :
    υ.card ≤ (growthBackward μ υ lam).1.card + 1 := by
  rw [growthBackward_stepCover_symm hμ hμc hυ hυc]
  exact card_le_fst_growthBackward_stepCover_left hυ hυc hμ hμc

/-- When `(growthBackward μ υ lam).2 = 1` on a step-cover square, `(growthBackward μ υ lam).1`
equals both `μ` and `υ`. -/
theorem fst_growthBackward_stepCover_eq_of_snd_eq_one {μ υ lam : YoungDiagram}
    (hμ : μ ≤ lam) (hμc : lam.card ≤ μ.card + 1)
    (hυ : υ ≤ lam) (hυc : lam.card ≤ υ.card + 1)
    (hm : (growthBackward μ υ lam).2 = 1) :
    (growthBackward μ υ lam).1 = μ ∧ (growthBackward μ υ lam).1 = υ := by
  have hvs := isVerticalStrip_of_le_card_le hμ hμc
  have hint := interlacedBy_of_le_card_le hυ hυc
  have hfwd := growthForward_growthBackward hvs hint
  have hcard := card_growthForward (growthBackward μ υ lam).2
    (interlacedBy_fst_growthBackward hvs hint) (isVerticalStrip_fst_growthBackward hvs hint)
  rw [hfwd, hm] at hcard
  have hle1 : (growthBackward μ υ lam).1 ≤ μ := (interlacedBy_fst_growthBackward hvs hint).le
  have hle2 : (growthBackward μ υ lam).1 ≤ υ := (isVerticalStrip_fst_growthBackward hvs hint).le
  have hc1 : (growthBackward μ υ lam).1.cells.card ≤ μ.cells.card := Finset.card_le_card hle1
  have hc2 : (growthBackward μ υ lam).1.cells.card ≤ υ.cells.card := Finset.card_le_card hle2
  have hμc' : lam.cells.card ≤ μ.cells.card + 1 := hμc
  have hυc' : lam.cells.card ≤ υ.cells.card + 1 := hυc
  change lam.cells.card + (growthBackward μ υ lam).1.cells.card =
    μ.cells.card + υ.cells.card + 1 at hcard
  exact ⟨YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle1 (by omega)),
    YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle2 (by omega))⟩

end StepCoverSpecialization

end YoungDiagram
