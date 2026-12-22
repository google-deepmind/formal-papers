module

public import PaperLib.Combinatorics.Words.DeletionBall
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Run-Index Sequences, Residue-Class Arrays, Burst-Deletion Balls, and Levenshtein 2-Burst Codes

Paper-independent coding-theory infrastructure for contiguous run-index sequences, run syndromes,
modulo-$m$ residue-class array representations $A_m(x)$, $k$-burst deletion balls, and
Levenshtein's (1970) binary 2-burst-deletion codes under standard Lean axioms.

## Main declarations

* `InformationTheory.Coding.runIndexList`, `InformationTheory.Coding.runSyndromeList`,
  `InformationTheory.Coding.runSyndrome`, `InformationTheory.Coding.prependZero`: $0$-indexed
  run-index sequences, run syndromes, and zero-prepended binary words.
* `InformationTheory.Coding.arrayRow`, `InformationTheory.Coding.sum_arrayRow_length`,
  `InformationTheory.Coding.arrayRow_length_pos`, `InformationTheory.Coding.arrayRow_runCount_eq`,
  `InformationTheory.Coding.arrayRow_runCount_sub_one_eq`: modulo-$m$ residue rows $A_m(x)$.
* `InformationTheory.Coding.burstDeleteAt`, `InformationTheory.Coding.burstDeletionBall`,
  `InformationTheory.Coding.card_burstDeletionBall`,
  `InformationTheory.Coding.card_burstDeletionBall_one`: $k$-burst deletions and ball sizes.
* `InformationTheory.Coding.levenshteinTwoBurstCode`,
  `InformationTheory.Coding.levenshteinTwoBurstCode_corrects_twoBurst`,
  `InformationTheory.Coding.levenshteinTwoBurstCode_corrects_singleDeletion`: Levenshtein's binary
  2-burst-deletion code $L_a(n)$ and its 2-burst and single-deletion correction theorems.
* `InformationTheory.Coding.runIndexList_example_witness`,
  `InformationTheory.Coding.card_burstDeletionBall_example_witness`,
  `InformationTheory.Coding.levenshteinTwoBurstCode_separation_witness`: concrete witnesses.

## References

* Ziyang Lu, Yiwei Zhang, *t-Deletion-s-Insertion-Burst Correcting Codes*, arXiv:2201.10259
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory.Coding

section RunIndexAndSyndrome

/-- The $0$-indexed contiguous run-index sequence of a finite word `x : List α`. Position `0` has
index `0`, and each adjacent transition increments all subsequent run indices by `1`. -/
def runIndexList {α : Type*} [DecidableEq α] : List α → List ℕ
  | [] => []
  | [_] => [0]
  | a :: b :: xs => 0 :: (runIndexList (b :: xs)).map (· + if a = b then 0 else 1)

theorem runIndexList_def {α : Type*} [DecidableEq α] (x : List α) :
    runIndexList x = match x with
      | [] => []
      | [_] => [0]
      | a :: b :: xs => 0 :: (runIndexList (b :: xs)).map (· + if a = b then 0 else 1) := by
  cases x with | nil => rfl | cons _ tl => cases tl <;> rfl

@[simp, grind =]
theorem runIndexList_nil {α : Type*} [DecidableEq α] : runIndexList ([] : List α) = [] := by rfl

@[simp, grind =]
theorem runIndexList_singleton {α : Type*} [DecidableEq α] (a : α) :
    runIndexList [a] = [0] := by rfl

@[simp, grind =]
theorem runIndexList_cons_cons {α : Type*} [DecidableEq α] (a b : α) (xs : List α) :
    runIndexList (a :: b :: xs) =
      0 :: (runIndexList (b :: xs)).map (· + if a = b then 0 else 1) := by rfl

@[simp, grind =]
theorem runIndexList_length {α : Type*} [DecidableEq α] (x : List α) :
    (runIndexList x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b xs => simp only [runIndexList_cons_cons, List.length_cons, List.length_map, ih]

@[simp]
theorem runIndexList_eq_nil_iff {α : Type*} [DecidableEq α] {x : List α} :
    runIndexList x = [] ↔ x = [] := by
  rw [← List.length_eq_zero_iff, runIndexList_length, List.length_eq_zero_iff]

/-- The initial entry of `runIndexList x` is `0` whenever `x` is nonempty. -/
theorem runIndexList_getElem_zero {α : Type*} [DecidableEq α] (x : List α) (hx : 0 < x.length) :
    (runIndexList x)[0]'(by rw [runIndexList_length]; exact hx) = 0 := by
  cases x with
  | nil => simp at hx
  | cons a tl => cases tl <;> rfl

/-- Adjacent entries of `runIndexList x` increase by `1` at a symbol transition and stay equal
otherwise. -/
theorem runIndexList_getElem_succ {α : Type*} [DecidableEq α] (x : List α) (i : ℕ)
    (hi : i + 1 < x.length) :
    (runIndexList x)[i + 1]'(by rw [runIndexList_length]; exact hi) =
      (runIndexList x)[i]'(by rw [runIndexList_length]; omega) +
        if x[i] = x[i + 1] then 0 else 1 := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases tl with
    | nil => simp at hi
    | cons b xs =>
      cases i with
      | zero =>
        simp only [runIndexList_cons_cons, List.getElem_cons_succ, List.getElem_map,
          List.getElem_cons_zero]
        rw [runIndexList_getElem_zero (b :: xs) (by simp), Nat.zero_add]
      | succ k =>
        have hik : k + 1 < (b :: xs).length := by simp only [List.length_cons] at hi ⊢; omega
        have ihk := ih k hik
        have hstep :
            (runIndexList (a :: b :: xs))[k + 1 + 1]'(by rw [runIndexList_length]; exact hi) =
              (runIndexList (b :: xs))[k + 1]'(by rw [runIndexList_length]; exact hik) +
                if a = b then 0 else 1 := by
          simp only [runIndexList_cons_cons, List.getElem_cons_succ, List.getElem_map]
        have hprev :
            (runIndexList (a :: b :: xs))[k + 1]'(by rw [runIndexList_length]; omega) =
              (runIndexList (b :: xs))[k]'(by rw [runIndexList_length]; omega) +
                if a = b then 0 else 1 := by
          simp only [runIndexList_cons_cons, List.getElem_cons_succ, List.getElem_map]
        have hif : (if (a :: b :: xs)[k + 1] = (a :: b :: xs)[k + 1 + 1] then (0 : ℕ) else 1) =
            if (b :: xs)[k] = (b :: xs)[k + 1] then 0 else 1 := rfl
        rw [hstep, hprev, ihk, hif]
        omega

/-- `runIndexList x` is monotone nondecreasing in the coordinate index. -/
theorem runIndexList_monotone {α : Type*} [DecidableEq α] (x : List α) {i j : ℕ}
    (hj : j < x.length) (hij : i ≤ j) :
    (runIndexList x)[i]'(by rw [runIndexList_length]; omega) ≤
      (runIndexList x)[j]'(by rw [runIndexList_length]; exact hj) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := runIndexList_getElem_succ x (i + d) hj
    have hprev := ih (by omega) (Nat.le_add_right i d)
    have h1 : (runIndexList x)[i + (d + 1)]'(by rw [runIndexList_length]; exact hj) =
        (runIndexList x)[i + d + 1]'(by rw [runIndexList_length]; exact hj) := rfl
    rw [h1, hstep]
    omega

/-- Every entry of `runIndexList x` at position `i` is bounded above by `i`. -/
theorem runIndexList_getElem_le {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < x.length) :
    (runIndexList x)[i]'(by rw [runIndexList_length]; exact hi) ≤ i := by
  induction i with
  | zero => rw [runIndexList_getElem_zero x hi]
  | succ i ih =>
    rw [runIndexList_getElem_succ x i hi]
    have hprev := ih (Nat.lt_of_succ_lt hi)
    split_ifs <;> omega

/-- Differences of `runIndexList x` are bounded by the index difference `j - i`. -/
theorem runIndexList_getElem_sub_le {α : Type*} [DecidableEq α] (x : List α) {i j : ℕ}
    (hj : j < x.length) (hij : i ≤ j) :
    (runIndexList x)[j]'(by rw [runIndexList_length]; exact hj) ≤
      (runIndexList x)[i]'(by rw [runIndexList_length]; omega) + (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := runIndexList_getElem_succ x (i + d) hj
    have ihd := ih (by omega) (Nat.le_add_right i d)
    have h1 : (runIndexList x)[i + (d + 1)]'(by rw [runIndexList_length]; exact hj) =
        (runIndexList x)[i + d + 1]'(by rw [runIndexList_length]; exact hj) := rfl
    rw [h1, hstep]
    simp only [Nat.add_sub_cancel_left] at ihd ⊢
    split_ifs <;> omega

/-- If two positions `i ≤ j` have the same run index in `runIndexList x`, then all positions in
the closed interval `[i, j]` carry the same symbol `x[i]`. -/
theorem eq_of_runIndexList_getElem_eq {α : Type*} [DecidableEq α] (x : List α) {i j k : ℕ}
    (hj : j < x.length) (hi : i ≤ k) (hk : k ≤ j)
    (heq : (runIndexList x)[i]'(by rw [runIndexList_length]; omega) =
      (runIndexList x)[j]'(by rw [runIndexList_length]; exact hj)) :
    x[k]'(by omega) = x[i]'(by omega) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => rfl
  | succ d ih =>
    have hprev := ih (by omega) (by omega) heq
    have hm1 := runIndexList_monotone x (i := i) (j := i + d) (by omega) (Nat.le_add_right i d)
    have hm2 := runIndexList_monotone x hj hk
    have h1 : (runIndexList x)[i + (d + 1)]'(by rw [runIndexList_length]; omega) =
        (runIndexList x)[i + d + 1]'(by rw [runIndexList_length]; omega) := rfl
    rw [h1] at hm2
    have hstep := runIndexList_getElem_succ x (i + d) (by omega)
    have hadj : x[i + d] = x[i + d + 1] := by
      split_ifs at hstep with he
      · exact he
      · omega
    exact hadj.symm.trans hprev

/-- For every nonempty word `x`, adding `1` to the final entry of `runIndexList x` equals the
contiguous run count `x.runCount`. -/
theorem runIndexList_getLast_add_one {α : Type*} [DecidableEq α] (x : List α) (hx : x ≠ []) :
    (runIndexList x).getLast (mt runIndexList_eq_nil_iff.mp hx) + 1 = x.runCount := by
  induction x with
  | nil => exact absurd rfl hx
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b xs =>
      have hne : runIndexList (b :: xs) ≠ [] :=
        mt runIndexList_eq_nil_iff.mp (List.cons_ne_nil b xs)
      have hmap_ne : (runIndexList (b :: xs)).map (· + if a = b then 0 else 1) ≠ [] := by
        simp [hne]
      simp only [runIndexList_cons_cons, List.getLast_cons hmap_ne, List.getLast_map hmap_ne,
        List.runCount_cons_cons]
      have ihb := ih (List.cons_ne_nil b xs)
      omega

/-- Every entry of `runIndexList x` is strictly smaller than `x.runCount`. -/
theorem runIndexList_lt_runCount {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < x.length) :
    (runIndexList x)[i]'(by rw [runIndexList_length]; exact hi) < x.runCount := by
  have hx : x ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne : runIndexList x ≠ [] := mt runIndexList_eq_nil_iff.mp hx
  have hmono := runIndexList_monotone x (i := i) (j := x.length - 1)
    (Nat.sub_lt (by omega) Nat.one_pos) (Nat.le_pred_of_lt hi)
  have hgetLast :
      (runIndexList x)[x.length - 1]'(by rw [runIndexList_length]; omega) =
        (runIndexList x).getLast hne := by
    rw [List.getLast_eq_getElem]
    congr 1
    simp [runIndexList_length]
  rw [hgetLast] at hmono
  have hadd := runIndexList_getLast_add_one x hx
  omega

/-- The run syndrome of a finite word `x : List α`, defined as the sum of `runIndexList x`. -/
def runSyndromeList {α : Type*} [DecidableEq α] (x : List α) : ℕ :=
  (runIndexList x).sum

theorem runSyndromeList_def {α : Type*} [DecidableEq α] (x : List α) :
    runSyndromeList x = (runIndexList x).sum := by rfl

/-- The run syndrome of a fixed-length word `x : Fin n → α`. -/
def runSyndrome {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) : ℕ :=
  runSyndromeList (List.ofFn x)

theorem runSyndrome_def {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    runSyndrome x = runSyndromeList (List.ofFn x) := by rfl

/-- Summation formula for `runSyndrome x` over `Fin n`. -/
theorem runSyndrome_eq_sum {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    runSyndrome x = ∑ k : Fin n,
      (runIndexList (List.ofFn x))[k.val]'(by
        rw [runIndexList_length, List.length_ofFn]; exact k.isLt) := by
  rw [runSyndrome_def, runSyndromeList_def]
  have hlen : (runIndexList (List.ofFn x)).length = n := by
    rw [runIndexList_length, List.length_ofFn]
  have hof : runIndexList (List.ofFn x) =
      List.ofFn fun k : Fin n ↦ (runIndexList (List.ofFn x))[k.val]'(by omega) :=
    List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp
  conv_lhs => rw [hof]
  rw [List.sum_ofFn]

/-- Prepend a leading `0` to a binary word `x : Fin n → ZMod 2`. -/
def prependZero {n : ℕ} (x : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Fin.cons 0 x

theorem prependZero_def {n : ℕ} (x : Fin n → ZMod 2) :
    prependZero x = Fin.cons (α := fun _ ↦ ZMod 2) 0 x := by rfl

@[simp, grind =]
theorem prependZero_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin (n + 1)) :
    prependZero x i = Fin.cons (α := fun _ ↦ ZMod 2) 0 x i := by rfl

theorem prependZero_zero {n : ℕ} (x : Fin n → ZMod 2) : prependZero x 0 = 0 := by
  rw [prependZero_apply, Fin.cons_zero]

theorem prependZero_succ {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    prependZero x i.succ = x i := by
  rw [prependZero_apply, Fin.cons_succ]

end RunIndexAndSyndrome

section ArrayRepresentation

private lemma eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b bs =>
      have ha_lt := (List.pairwise_cons.mp h₁).1
      have hb_lt := (List.pairwise_cons.mp h₂).1
      have ha_mem : a = b ∨ a ∈ bs := List.mem_cons.mp ((hmem a).mp List.mem_cons_self)
      have hb_mem : b = a ∨ b ∈ as := List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)
      have hab : a = b := by
        rcases ha_mem with h | ha_bs
        · exact h
        · rcases hb_mem with h | hb_as
          · exact h.symm
          · exact absurd ((ha_lt b hb_as).trans (hb_lt a ha_bs)) (lt_irrefl a)
      subst hab
      refine congrArg (List.cons a)
        (ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x ↦ ?_)
      have hx := hmem x
      simp only [List.mem_cons] at hx
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (ha_lt x h).ne',
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (hb_lt x h).ne'⟩

/-- Index bound ensuring `r.1 + t.1 * m < n` for entries of `arrayRow x m r`. -/
theorem arrayRow_idx_lt {n m : ℕ} (r : Fin m)
    (t : Fin ((n - r.val + m - 1) / m)) : r.val + t.val * m < n := by
  have hm : 0 < m := r.pos
  have ht := t.isLt
  by_cases hn : n ≤ r.val
  · have h0 : (n - r.val + m - 1) / m = 0 := by
      rw [Nat.sub_eq_zero_of_le hn, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    omega
  · have hmul : (t.val + 1) * m ≤ n - r.val + m - 1 :=
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)).trans (Nat.div_mul_le_self _ m)
    have h1 : t.val * m + m ≤ n - r.val + m - 1 := by simpa [Nat.succ_mul] using hmul
    omega

/-- The `r`-th mod-`m` residue row of `x : Fin n → α`, listing `x j` for all `j : Fin n` with
`j.1 % m = r.1` in increasing order of `j`. -/
def arrayRow {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (r : Fin m) : List α :=
  ((List.finRange n).filter fun j ↦ j.val % m = r.val).map x

theorem arrayRow_def {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (r : Fin m) :
    arrayRow x m r = ((List.finRange n).filter fun j ↦ j.val % m = r.val).map x := by rfl

private lemma finRange_filter_mod_eq {n m : ℕ} (r : Fin m) :
    ((List.finRange n).filter fun j ↦ j.val % m = r.val) =
      List.ofFn fun t : Fin ((n - r.val + m - 1) / m) ↦
        ⟨r.val + t.val * m, arrayRow_idx_lt r t⟩ := by
  have hm : 0 < m := r.pos
  have h1 : ((List.finRange n).filter fun j ↦ j.val % m = r.val).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by
      simpa [Fin.lt_def] using hij)
  have h2 : (List.ofFn fun t : Fin ((n - r.val + m - 1) / m) ↦
      (⟨r.val + t.val * m, arrayRow_idx_lt r t⟩ : Fin n)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ hab ↦
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hab) hm) r.val
  refine eq_of_pairwise_lt_of_mem_iff h1 h2 fun a ↦ ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro ha
    have hdiv := (Nat.div_add_mod a.val m).symm
    rw [ha, Nat.mul_comm] at hdiv
    have := a.isLt
    have hq_mul : (a.val / m + 1) * m ≤ n - r.val + m - 1 := by rw [Nat.succ_mul]; omega
    exact ⟨⟨a.val / m, Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).mpr hq_mul)⟩,
      Fin.ext (by dsimp; omega)⟩
  · rintro ⟨t, rfl⟩
    dsimp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Explicit `List.ofFn` representation of `arrayRow x m r`. -/
theorem arrayRow_eq_ofFn {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (r : Fin m) :
    arrayRow x m r = List.ofFn fun t : Fin ((n - r.val + m - 1) / m) ↦
      x ⟨r.val + t.val * m, arrayRow_idx_lt r t⟩ := by
  rw [arrayRow_def, finRange_filter_mod_eq, List.map_ofFn]
  rfl

@[simp, grind =]
theorem length_arrayRow {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (r : Fin m) :
    (arrayRow x m r).length = (n - r.val + m - 1) / m := by
  rw [arrayRow_eq_ofFn, List.length_ofFn]

/-- Indexing into `arrayRow x m r` at step `t` reads `x ⟨r.1 + t * m, _⟩`. -/
theorem getElem_arrayRow {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (r : Fin m)
    {t : ℕ} (ht : t < (arrayRow x m r).length) :
    (arrayRow x m r)[t]'ht =
      x ⟨r.val + t * m, arrayRow_idx_lt r ⟨t, (length_arrayRow x m r) ▸ ht⟩⟩ := by
  have ht' : t < (n - r.val + m - 1) / m := (length_arrayRow x m r) ▸ ht
  have h1 : (arrayRow x m r)[t]'ht =
      (List.ofFn fun s : Fin ((n - r.val + m - 1) / m) ↦
        x ⟨r.val + s.val * m, arrayRow_idx_lt r s⟩)[t]'(by simp [ht']) := by
    congr 1
    exact arrayRow_eq_ofFn x m r
  rw [h1, List.getElem_ofFn]

/-- The lengths of the `m` residue rows `arrayRow x m r` (`r : Fin m`) sum to `n`. -/
theorem sum_arrayRow_length {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : 0 < m) :
    ∑ r : Fin m, (arrayRow x m r).length = n := by
  have hlen : ∀ r : Fin m, (arrayRow x m r).length =
      (Finset.univ.filter fun j : Fin n ↦ j.val % m = r.val).card := fun r ↦ by
    rw [arrayRow_def, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext j; simp
  simp_rw [hlen]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin m)))
    (f := fun j : Fin n ↦ (⟨j.val % m, Nat.mod_lt j.val hm⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  refine Eq.trans ?_ hfib.symm
  refine Finset.sum_congr rfl fun r _ ↦ Finset.card_bij (fun j _ ↦ j)
    (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, Fin.ext (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun j hj ↦ ⟨j, Finset.mem_filter.2
      ⟨Finset.mem_univ j, congrArg Fin.val (Finset.mem_filter.1 hj).2⟩, rfl⟩)

/-- Every residue row `arrayRow x m r` is nonempty when `m ≤ n`. -/
theorem arrayRow_length_pos {n : ℕ} {α : Type*} (x : Fin n → α) {m : ℕ} (hm : m ≤ n)
    (r : Fin m) : 0 < (arrayRow x m r).length := by
  rw [length_arrayRow]
  exact Nat.div_pos (by have := r.isLt; omega) r.pos

private lemma card_adj_ne_eq_runCount_sub_one {α : Type*} [DecidableEq α] (l : List α) :
    (Finset.univ.filter fun t : Fin (l.length - 1) ↦
      l[t.val]'(by omega) ≠ l[t.val + 1]'(by omega)).card = l.runCount - 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b xs =>
      have hpos : 0 < (b :: xs).runCount := List.runCount_pos_iff.mpr (List.cons_ne_nil b xs)
      rw [Finset.card_filter] at ih ⊢
      change (∑ i : Fin (xs.length + 1),
          if (a :: b :: xs)[i.val]'(by simp only [List.length_cons]; omega) ≠
            (a :: b :: xs)[i.val + 1]'(by simp only [List.length_cons]; omega) then 1 else 0) =
        (a :: b :: xs).runCount - 1
      change (∑ i : Fin xs.length,
          if (b :: xs)[i.val]'(by simp only [List.length_cons]; omega) ≠
            (b :: xs)[i.val + 1]'(by simp only [List.length_cons]; omega) then 1 else 0) =
        (b :: xs).runCount - 1 at ih
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin xs.length,
          if (a :: b :: xs)[i.succ.val]'(by simp only [List.length_cons, Fin.val_succ]; omega) ≠
            (a :: b :: xs)[i.succ.val + 1]'(by
              simp only [List.length_cons, Fin.val_succ]; omega) then 1 else 0) =
          (b :: xs).runCount - 1 := ih
      rw [htail, List.runCount_cons_cons]
      simp only [Fin.val_zero, List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte, ne_eq, not_false_eq_true]; omega

private lemma card_adj_eq_eq_length_sub_runCount {α : Type*} [DecidableEq α] (l : List α) :
    (Finset.univ.filter fun t : Fin (l.length - 1) ↦
      l[t.val]'(by omega) = l[t.val + 1]'(by omega)).card = l.length - l.runCount := by
  cases l with
  | nil => simp
  | cons a tl =>
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin ((a :: tl).length - 1))))
      (p := fun t ↦ (a :: tl)[t.val]'(by omega) = (a :: tl)[t.val + 1]'(by omega))
    have hne : (Finset.univ.filter fun t : Fin ((a :: tl).length - 1) ↦
        ¬((a :: tl)[t.val]'(by omega) = (a :: tl)[t.val + 1]'(by omega))).card =
        (a :: tl).runCount - 1 := card_adj_ne_eq_runCount_sub_one (a :: tl)
    have hle := List.runCount_le_length (a :: tl)
    have hpos : 0 < (a :: tl).runCount := List.runCount_pos_iff.mpr (List.cons_ne_nil a tl)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega

private lemma arrayRow_adj_idx_lt {n m : ℕ} {α : Type*} {x : Fin n → α} {r : Fin m}
    (t : Fin ((arrayRow x m r).length - 1)) : r.val + t.val * m < n - m := by
  have hm : 0 < m := r.pos
  have hlen := length_arrayRow x m r
  have ht : t.val + 1 < (n - r.val + m - 1) / m := by have := t.isLt; omega
  have hmul : (t.val + 2) * m ≤ n - r.val + m - 1 :=
    (Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)).trans (Nat.div_mul_le_self _ m)
  have h1 : t.val * m + 2 * m ≤ n - r.val + m - 1 := by simpa [Nat.add_mul] using hmul
  omega

private lemma arrayRow_adj_div_lt {n m : ℕ} {α : Type*} {x : Fin n → α} {r : Fin m}
    (j : Fin (n - m)) (hmod : j.val % m = r.val) :
    j.val / m < (arrayRow x m r).length - 1 := by
  have hm : 0 < m := r.pos
  rw [length_arrayRow]
  have hj_lt : j.val + m < n := by have := j.isLt; omega
  have hdiv := (Nat.div_add_mod j.val m).symm
  rw [hmod, Nat.mul_comm] at hdiv
  have hmul : (j.val / m + 2) * m ≤ n - r.val + m - 1 := by rw [Nat.add_mul]; omega
  have hle : j.val / m + 2 ≤ (n - r.val + m - 1) / m := (Nat.le_div_iff_mul_le hm).mpr hmul
  omega

private lemma card_arrayRow_adj_pred {n m : ℕ} {α : Type*} (x : Fin n → α) (r : Fin m)
    (P : α → α → Prop) [DecidableRel P] :
    (Finset.univ.filter fun j : Fin (n - m) ↦
      j.val % m = r.val ∧ P (x ⟨j.val, by omega⟩) (x ⟨j.val + m, by omega⟩)).card =
      (Finset.univ.filter fun t : Fin ((arrayRow x m r).length - 1) ↦
        P ((arrayRow x m r)[t.val]'(by omega))
          ((arrayRow x m r)[t.val + 1]'(by omega))).card := by
  symm
  refine Finset.card_bij
    (fun t _ ↦ (⟨r.val + t.val * m, arrayRow_adj_idx_lt t⟩ : Fin (n - m)))
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt], ?_⟩
    rw [getElem_arrayRow x m r (t := t.val) (by omega),
      getElem_arrayRow x m r (t := t.val + 1) (by omega)] at ht
    have hlt : r.val + t.val * m + m < n := by have := arrayRow_adj_idx_lt t; omega
    have hsnd : (⟨r.val + t.val * m + m, hlt⟩ : Fin n) =
        ⟨r.val + (t.val + 1) * m, arrayRow_idx_lt r ⟨t.val + 1, by
          rw [← length_arrayRow x m r]; omega⟩⟩ :=
      Fin.ext (by dsimp; ring)
    rw [hsnd]
    exact ht
  · exact Fin.ext (Nat.eq_of_mul_eq_mul_right r.pos (Nat.add_left_cancel (congrArg Fin.val h)))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hdiv : r.val + (j.val / m) * m = j.val := by
      have := (Nat.div_add_mod j.val m).symm
      rw [hj.1, Nat.mul_comm, Nat.add_comm] at this
      exact this.symm
    have hm : 0 < m := r.pos
    have hlt_j : j.val + m < n := by have := j.isLt; omega
    have hdiv_lt : j.val / m + 1 < (n - r.val + m - 1) / m := by
      have h := arrayRow_adj_div_lt (x := x) j hj.1
      rw [length_arrayRow] at h
      exact Nat.add_lt_of_lt_sub h
    have h1 : (⟨r.val + (j.val / m) * m,
        arrayRow_idx_lt r ⟨j.val / m, Nat.lt_of_succ_lt hdiv_lt⟩⟩ : Fin n) =
        ⟨j.val, by omega⟩ := Fin.ext (by dsimp; exact hdiv)
    have h2 : (⟨r.val + (j.val / m + 1) * m,
        arrayRow_idx_lt r ⟨j.val / m + 1, hdiv_lt⟩⟩ : Fin n) = ⟨j.val + m, hlt_j⟩ :=
      Fin.ext (by dsimp; rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨⟨j.val / m, arrayRow_adj_div_lt (x := x) j hj.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; exact hdiv)⟩
    rw [getElem_arrayRow x m r (t := j.val / m)
        ((length_arrayRow x m r).symm ▸ Nat.lt_of_succ_lt hdiv_lt),
      getElem_arrayRow x m r (t := j.val / m + 1)
        ((length_arrayRow x m r).symm ▸ hdiv_lt), h1, h2]
    exact hj.2

/-- The number of indices `j < n - m` with `j % m = r` and `x j = x (j + m)` equals
`(arrayRow x m r).length - (arrayRow x m r).runCount`. -/
theorem arrayRow_runCount_eq {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (m : ℕ) (r : Fin m) :
    (Finset.univ.filter fun j : Fin (n - m) ↦
      j.val % m = r.val ∧ x ⟨j.val, by omega⟩ = x ⟨j.val + m, by omega⟩).card =
      (arrayRow x m r).length - (arrayRow x m r).runCount := by
  rw [card_arrayRow_adj_pred x r (· = ·), card_adj_eq_eq_length_sub_runCount]

/-- The number of indices `j < n - m` with `j % m = r` and `x j ≠ x (j + m)` equals
`(arrayRow x m r).runCount - 1`. -/
theorem arrayRow_runCount_sub_one_eq {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (m : ℕ) (r : Fin m) :
    (Finset.univ.filter fun j : Fin (n - m) ↦
      j.val % m = r.val ∧ x ⟨j.val, by omega⟩ ≠ x ⟨j.val + m, by omega⟩).card =
      (arrayRow x m r).runCount - 1 := by
  rw [card_arrayRow_adj_pred x r (· ≠ ·), card_adj_ne_eq_runCount_sub_one]

end ArrayRepresentation

section BurstDeletionAndBallCardinality

/-- Delete a contiguous burst of `k` coordinates `[i, i + k)` from `x : Fin n → α` when
`i + k ≤ n` (defaulting to the prefix `j ↦ x ⟨j.1, _⟩` if `i + k > n`). -/
def burstDeleteAt {n : ℕ} {α : Type*} (x : Fin n → α) (k i : ℕ) : Fin (n - k) → α :=
  fun j ↦ if _ : i + k ≤ n then
    if j.val < i then x ⟨j.val, by omega⟩ else x ⟨j.val + k, by omega⟩
  else x ⟨j.val, by omega⟩

theorem burstDeleteAt_def {n : ℕ} {α : Type*} (x : Fin n → α) (k i : ℕ) :
    burstDeleteAt x k i = fun j ↦ if _ : i + k ≤ n then
      if j.val < i then x ⟨j.val, by omega⟩ else x ⟨j.val + k, by omega⟩
    else x ⟨j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem burstDeleteAt_apply {n : ℕ} {α : Type*} (x : Fin n → α) (k i : ℕ)
    (j : Fin (n - k)) :
    burstDeleteAt x k i j = if _ : i + k ≤ n then
      if j.val < i then x ⟨j.val, by omega⟩ else x ⟨j.val + k, by omega⟩
    else x ⟨j.val, by omega⟩ := by rfl

theorem burstDeleteAt_apply_of_lt {n : ℕ} {α : Type*} (x : Fin n → α) {k i : ℕ}
    (hi : i + k ≤ n) {j : Fin (n - k)} (hj : j.val < i) :
    burstDeleteAt x k i j = x ⟨j.val, by omega⟩ := by
  simp [hi, hj]

theorem burstDeleteAt_apply_of_ge {n : ℕ} {α : Type*} (x : Fin n → α) {k i : ℕ}
    (hi : i + k ≤ n) {j : Fin (n - k)} (hj : i ≤ j.val) :
    burstDeleteAt x k i j = x ⟨j.val + k, by omega⟩ := by
  simp [hi, Nat.not_lt.mpr hj]

/-- Deleting a burst of length `1` at `d : Fin n` coincides with `TauCeti.deleteAt x d`. -/
theorem burstDeleteAt_one_eq_deleteAt {n : ℕ} {α : Type*} (x : Fin n → α) (d : Fin n) :
    burstDeleteAt x 1 d.val = TauCeti.deleteAt x d := by
  ext j
  rw [TauCeti.deleteAt_apply]
  rcases lt_or_ge j.val d.val with hj | hj
  · rw [burstDeleteAt_apply_of_lt x d.isLt hj]
    exact congrArg x (Fin.ext (Fin.deleteIdx_of_lt hj).symm)
  · rw [burstDeleteAt_apply_of_ge x d.isLt hj]
    exact congrArg x (Fin.ext (Fin.deleteIdx_of_ge hj).symm)

/-- The `k`-burst-deletion ball of `x : Fin n → α`: all words obtained by deleting a contiguous
burst of `k` symbols starting at an index `i` with `i + k ≤ n`. -/
def burstDeletionBall {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (k : ℕ) : Finset (Fin (n - k) → α) :=
  ((Finset.range (n + 1)).filter fun i ↦ i + k ≤ n).image (burstDeleteAt x k)

theorem burstDeletionBall_def {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (k : ℕ) :
    burstDeletionBall x k =
      ((Finset.range (n + 1)).filter fun i ↦ i + k ≤ n).image (burstDeleteAt x k) := by rfl

@[simp, grind =]
theorem mem_burstDeletionBall {n k : ℕ} {α : Type*} [DecidableEq α]
    {x : Fin n → α} {y : Fin (n - k) → α} :
    y ∈ burstDeletionBall x k ↔ ∃ i, i + k ≤ n ∧ burstDeleteAt x k i = y := by
  rw [burstDeletionBall_def, Finset.mem_image]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩, h⟩⟩

private lemma burstDeleteAt_adj_eq {n k : ℕ} {α : Type*} (x : Fin n → α) {m : ℕ}
    (hm : m + 1 + k ≤ n) (hx : x ⟨m, by omega⟩ = x ⟨m + k, by omega⟩) :
    burstDeleteAt x k m = burstDeleteAt x k (m + 1) := by
  ext j
  rcases lt_trichotomy j.val m with hj | hjeq | hj
  · rw [burstDeleteAt_apply_of_lt x (by omega) hj,
      burstDeleteAt_apply_of_lt x hm (by omega)]
  · rw [burstDeleteAt_apply_of_ge x (by omega) (by omega),
      burstDeleteAt_apply_of_lt x hm (by omega)]
    have hj_lt : j.val < n - k := j.isLt
    have h1 : (⟨j.val + k, by omega⟩ : Fin n) = ⟨m + k, by omega⟩ :=
      Fin.ext (by dsimp; exact congrArg (· + k) hjeq)
    have h2 : (⟨j.val, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp; exact hjeq)
    rw [h1, h2, hx]
  · rw [burstDeleteAt_apply_of_ge x (by omega) (by omega),
      burstDeleteAt_apply_of_ge x hm (by omega)]

/-- **Levenshtein's $k$-burst-deletion ball cardinality formula**: for `1 ≤ k ≤ n`,
`(burstDeletionBall x k).card = 1 + ∑ r : Fin k, ((arrayRow x k r).runCount - 1)`. -/
theorem card_burstDeletionBall {n k : ℕ} {α : Type*} [DecidableEq α]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → α) :
    (burstDeletionBall x k).card = 1 + ∑ r : Fin k, ((arrayRow x k r).runCount - 1) := by
  let F := (Finset.univ : Finset (Fin (n - k))).filter
    (fun m ↦ x ⟨m.val, by omega⟩ ≠ x ⟨m.val + k, by omega⟩)
  let S : Finset ℕ := insert 0 (F.image fun m : Fin (n - k) ↦ m.val + 1)
  have hball_eq : burstDeletionBall x k = S.image (burstDeleteAt x k) := by
    ext y
    rw [mem_burstDeletionBall, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      induction i with
      | zero => exact ⟨0, Finset.mem_insert_self _ _, rfl⟩
      | succ m ih =>
        by_cases hne : x ⟨m, by omega⟩ = x ⟨m + k, by omega⟩
        · rw [← burstDeleteAt_adj_eq x hi hne]; exact ih (by omega)
        · exact ⟨m + 1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp hi with rfl | hi_im
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi_im
        exact ⟨m.val + 1, by have := m.isLt; omega, rfl⟩
  have hS_valid : ∀ a ∈ S, a + k ≤ n := fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha_im
    · omega
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha_im; have := m.isLt; omega
  have hinj : ∀ a ∈ S, ∀ b ∈ S, burstDeleteAt x k a = burstDeleteAt x k b → a = b := by
    have hlt_absurd : ∀ a ∈ S, ∀ b ∈ S, a < b → burstDeleteAt x k a ≠ burstDeleteAt x k b := by
      intro a ha b hb hlt heq
      rcases Finset.mem_insert.mp hb with rfl | hb_im
      · exact absurd hlt (Nat.not_lt_zero _)
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb_im
        have hj := congrFun heq m
        rw [burstDeleteAt_apply_of_ge x (hS_valid a ha) (by omega),
          burstDeleteAt_apply_of_lt x (hS_valid (m.val + 1) hb) (Nat.lt_succ_self m.val)] at hj
        exact (Finset.mem_filter.mp hm).2 hj.symm
    intro a ha b hb heq
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt_absurd a ha b hb h heq
    · exact hlt_absurd b hb a ha h heq.symm
  rw [hball_eq, Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by omega))]
  have hsum_rows : (∑ r : Fin k, ((arrayRow x k r).runCount - 1)) = F.card := by
    simp_rw [← arrayRow_runCount_sub_one_eq x k]
    rw [Finset.card_eq_sum_card_fiberwise (s := F) (t := (Finset.univ : Finset (Fin k)))
      (f := fun j : Fin (n - k) ↦ (⟨j.val % k, Nat.mod_lt j.val hk1⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ext j; simp [F, Fin.ext_iff, and_comm]
  omega

/-- Specializing `card_burstDeletionBall` to `k = 1` recovers Levenshtein's single-deletion ball
cardinality `(burstDeletionBall x 1).card = (List.ofFn x).runCount` for `1 ≤ n`. -/
theorem card_burstDeletionBall_one {n : ℕ} {α : Type*} [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    (burstDeletionBall x 1).card = (List.ofFn x).runCount := by
  rw [card_burstDeletionBall le_rfl hn x, Fin.sum_univ_one]
  have hrow : arrayRow x 1 0 = List.ofFn x := by
    rw [arrayRow_def, List.filter_eq_self.mpr (fun j _ ↦ by simp [Nat.mod_one])]
    exact List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  rw [hrow]
  have hpos : 0 < (List.ofFn x).runCount := by
    rw [List.runCount_pos_iff, ← List.length_pos_iff_ne_nil, List.length_ofFn]; omega
  omega

end BurstDeletionAndBallCardinality

section LevenshteinTwoBurstCode

/-- Levenshtein's binary 2-burst-deletion code $L_a(n)$ of block length `n` and residue
`a : ZMod (2 * n)`, defined by requiring the run syndrome of `prependZero x` to be congruent to
`a` modulo `2 * n`. -/
def levenshteinTwoBurstCode (n : ℕ) (a : ZMod (2 * n)) : Set (Fin n → ZMod 2) :=
  {x | (runSyndrome (prependZero x) : ZMod (2 * n)) = a}

theorem levenshteinTwoBurstCode_def (n : ℕ) (a : ZMod (2 * n)) :
    levenshteinTwoBurstCode n a = {x | (runSyndrome (prependZero x) : ZMod (2 * n)) = a} := by rfl

@[simp, grind =]
theorem mem_levenshteinTwoBurstCode_iff {n : ℕ} {a : ZMod (2 * n)} {x : Fin n → ZMod 2} :
    x ∈ levenshteinTwoBurstCode n a ↔
      (runSyndrome (prependZero x) : ZMod (2 * n)) = a := by rfl

private def pbit {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  if k = 0 then 0 else if hk : k - 1 < n then x ⟨k - 1, hk⟩ else 0

private def ridx {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  if hk : k < n + 1 then (runIndexList (List.ofFn (prependZero x)))[k]'(by simp [hk]) else 0

private lemma pbit_succ {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    pbit x (k + 1) = x ⟨k, hk⟩ := by
  simp [pbit, hk]

private lemma pbit_eq_ofFn {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n + 1) :
    (List.ofFn (prependZero x))[k]'(by simp [hk]) = pbit x k := by
  cases k with
  | zero => rw [List.getElem_ofFn]; exact prependZero_zero x
  | succ k =>
    rw [List.getElem_ofFn, pbit_succ x (by omega)]
    exact prependZero_succ x ⟨k, by omega⟩

private lemma ridx_zero {n : ℕ} (x : Fin n → ZMod 2) : ridx x 0 = 0 := by
  simp only [ridx, Nat.zero_lt_succ, ↓reduceDIte]
  exact runIndexList_getElem_zero _ (by simp)

private lemma ridx_succ {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    ridx x (k + 1) = ridx x k + if pbit x k = pbit x (k + 1) then 0 else 1 := by
  simp only [ridx, show k + 1 < n + 1 by omega, show k < n + 1 by omega, ↓reduceDIte]
  rw [runIndexList_getElem_succ _ k (by simp [hk]), pbit_eq_ofFn x (by omega),
    pbit_eq_ofFn x (by omega)]

private lemma ridx_mono {n : ℕ} (x : Fin n → ZMod 2) {i j : ℕ} (hj : j ≤ n) (hij : i ≤ j) :
    ridx x i ≤ ridx x j := by
  simp only [ridx, show i < n + 1 by omega, show j < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_monotone _ (by simp; omega) hij

private lemma ridx_le {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k ≤ n) : ridx x k ≤ k := by
  simp only [ridx, show k < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_getElem_le _ (by simp; omega)

private lemma ridx_sub_le {n : ℕ} (x : Fin n → ZMod 2) {i j : ℕ} (hj : j ≤ n) (hij : i ≤ j) :
    ridx x j ≤ ridx x i + (j - i) := by
  simp only [ridx, show i < n + 1 by omega, show j < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_getElem_sub_le _ (by simp; omega) hij

private lemma pbit_eq_of_ridx_eq {n : ℕ} (x : Fin n → ZMod 2) {i j k : ℕ} (hj : j ≤ n)
    (hi : i ≤ k) (hk : k ≤ j) (heq : ridx x i = ridx x j) : pbit x k = pbit x i := by
  simp only [ridx, show i < n + 1 by omega, show j < n + 1 by omega, ↓reduceDIte] at heq
  rw [← pbit_eq_ofFn x (by omega), ← pbit_eq_ofFn x (by omega)]
  exact eq_of_runIndexList_getElem_eq _ (by simp; omega) hi hk heq

private lemma runSyndrome_prependZero_eq_sum {n : ℕ} (x : Fin n → ZMod 2) :
    runSyndrome (prependZero x) = ∑ k ∈ Finset.range (n + 1), ridx x k := by
  rw [runSyndrome_eq_sum]
  have hcongr : (∑ k : Fin (n + 1), (runIndexList (List.ofFn (prependZero x)))[k.val]'(by
      rw [runIndexList_length, List.length_ofFn]; exact k.isLt)) =
      ∑ k : Fin (n + 1), ridx x k.val :=
    Finset.sum_congr rfl fun k _ ↦ by simp [ridx, k.isLt]
  rw [hcongr, Fin.sum_univ_eq_sum_range]

private lemma pbit_burst_le {n d : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + d ≤ n)
    {k : ℕ} (hk : k ≤ i) : pbit (burstDeleteAt x d i) k = pbit x k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [pbit_succ _ (by omega), pbit_succ _ (by omega),
      burstDeleteAt_apply_of_lt x hi (by dsimp; omega)]

private lemma pbit_burst_gt {n d : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + d ≤ n)
    {k : ℕ} (hk1 : i + 1 ≤ k) (hk2 : k ≤ n - d) :
    pbit (burstDeleteAt x d i) k = pbit x (k + d) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pbit_succ _ (by omega), show m + 1 + d = m + d + 1 by omega, pbit_succ _ (by omega),
    burstDeleteAt_apply_of_ge x hi (by dsimp; omega)]

private lemma ridx_burst_prefix {n d : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + d ≤ n)
    {t : ℕ} (ht : t ≤ i) : ridx (burstDeleteAt x d i) t = ridx x t := by
  induction t with
  | zero => rw [ridx_zero, ridx_zero]
  | succ t ih =>
    rw [ridx_succ _ (by omega), ridx_succ _ (by omega), ih (by omega),
      pbit_burst_le x hi (by omega), pbit_burst_le x hi ht]

private lemma ridx_burst_suffix {n d : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + d < n)
    {t : ℕ} (ht1 : i + 1 ≤ t) (ht2 : t ≤ n - d)
    (hstep : ridx (burstDeleteAt x d i) (i + 1) ≤ ridx x (i + d + 1)) :
    ridx x (t + d) - ridx (burstDeleteAt x d i) t =
      ridx x (i + d + 1) - ridx (burstDeleteAt x d i) (i + 1) ∧
    ridx (burstDeleteAt x d i) t ≤ ridx x (t + d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
  induction m with
  | zero => rw [Nat.add_zero, Nat.add_right_comm i 1 d]; exact ⟨rfl, hstep⟩
  | succ m ih =>
    have ihm := ih (by omega)
    rw [show i + 1 + (m + 1) + d = (i + 1 + m + d) + 1 by omega,
      show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega,
      ridx_succ x (by omega), ridx_succ (burstDeleteAt x d i) (by omega),
      pbit_burst_gt x hi.le (by omega) (by omega),
      pbit_burst_gt x hi.le (by omega) (by omega),
      show i + 1 + m + 1 + d = i + 1 + m + d + 1 by omega]
    omega

private lemma runSyndrome_sub_burst {n d : ℕ} (hd : d ≤ n) (x : Fin n → ZMod 2)
    {i : ℕ} (hi : i + d ≤ n)
    (hδ_le : i + d < n → ridx (burstDeleteAt x d i) (i + 1) ≤ ridx x (i + d + 1)) :
    let δ := if i + d < n then ridx x (i + d + 1) - ridx (burstDeleteAt x d i) (i + 1) else 0
    runSyndrome (prependZero (burstDeleteAt x d i)) ≤ runSyndrome (prependZero x) ∧
      runSyndrome (prependZero x) - runSyndrome (prependZero (burstDeleteAt x d i)) =
        (∑ m ∈ Finset.range d, ridx x (i + 1 + m)) + (n - d - i) * δ := by
  intro δ
  rw [runSyndrome_prependZero_eq_sum, runSyndrome_prependZero_eq_sum]
  have hpref : ∑ k ∈ Finset.range (i + 1), ridx x k =
      ∑ k ∈ Finset.range (i + 1), ridx (burstDeleteAt x d i) k :=
    Finset.sum_congr rfl fun k hk ↦
      (ridx_burst_prefix x hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  have hmid : ∑ k ∈ Finset.Ico (i + 1) (i + 1 + d), ridx x k =
      ∑ m ∈ Finset.range d, ridx x (i + 1 + m) :=
    Finset.sum_bij (fun k _ ↦ k - (i + 1))
      (fun k hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hk; omega))
      (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun m hm ↦ ⟨i + 1 + m, Finset.mem_Ico.mpr
        (by rw [Finset.mem_range] at hm; omega), by omega⟩)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; congr 1; omega)
  have hsplit_x : ∑ k ∈ Finset.range (n + 1), ridx x k =
      ∑ k ∈ Finset.range (i + 1), ridx x k +
        ∑ k ∈ Finset.Ico (i + 1) (i + 1 + d), ridx x k +
        ∑ k ∈ Finset.Ico (i + 1 + d) (n + 1), ridx x k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ n + 1),
      ← Finset.sum_Ico_consecutive _ (by omega : i + 1 ≤ i + 1 + d) (by omega : i + 1 + d ≤ n + 1),
      ← add_assoc]
  have hsplit_z : ∑ k ∈ Finset.range (n - d + 1), ridx (burstDeleteAt x d i) k =
      ∑ k ∈ Finset.range (i + 1), ridx (burstDeleteAt x d i) k +
        ∑ k ∈ Finset.Ico (i + 1) (n - d + 1), ridx (burstDeleteAt x d i) k :=
    (Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ n - d + 1)).symm
  rcases eq_or_lt_of_le hi with heq | hlt
  · have hIco_x : Finset.Ico (i + 1 + d) (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have hIco_z : Finset.Ico (i + 1) (n - d + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hsplit_x, hsplit_z, hpref, hmid, hIco_x, hIco_z, Finset.sum_empty, Finset.sum_empty,
      add_zero, add_zero, show n - d - i = 0 by omega, Nat.zero_mul, add_zero]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · have hshift : ∑ k ∈ Finset.Ico (i + 1 + d) (n + 1), ridx x k =
        ∑ k ∈ Finset.Ico (i + 1) (n - d + 1), ridx x (k + d) :=
      Finset.sum_bij (fun k _ ↦ k - d)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
        (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun k hk ↦ ⟨k + d, Finset.mem_Ico.mpr
          (by simp only [Finset.mem_Ico] at hk; omega), by omega⟩)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; congr 1; omega)
    have hsuf_eq : ∑ k ∈ Finset.Ico (i + 1) (n - d + 1), ridx x (k + d) =
        ∑ k ∈ Finset.Ico (i + 1) (n - d + 1), ridx (burstDeleteAt x d i) k + (n - d - i) * δ := by
      have hterm : ∀ k ∈ Finset.Ico (i + 1) (n - d + 1),
          ridx x (k + d) = ridx (burstDeleteAt x d i) k + δ := fun k hk ↦ by
        simp only [Finset.mem_Ico] at hk
        have hsuf := ridx_burst_suffix x hlt hk.1 (by omega) (hδ_le hlt)
        simp only [δ, hlt, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        smul_eq_mul, show n - d + 1 - (i + 1) = n - d - i by omega]
    rw [hsplit_x, hsplit_z, hpref, hmid, hshift, hsuf_eq]
    exact ⟨by omega, by omega⟩

private lemma twoBurst_step_binary :
    ∀ a b c d : ZMod 2,
      (if a = b then 0 else 1) + (if b = c then 0 else 1) + (if c = d then 0 else 1) =
        (if a = d then 0 else 1) ∨
      (if a = b then 0 else 1) + (if b = c then 0 else 1) + (if c = d then 0 else 1) =
        (if a = d then 0 else 1) + 2 := by decide

private lemma twoBurst_step_lower :
    ∀ a b c d : ZMod 2,
      (if a = b then 0 else 1) + (if b = c then 0 else 1) + (if c = d then 0 else 1) =
        (if a = d then 0 else 1) + 2 →
      2 * (if a = d then 0 else 1) + 1 ≤
        2 * (if a = b then 0 else 1) + (if b = c then 0 else 1) := by decide

private lemma twoBurst_step_eq_min :
    ∀ a b c d : ZMod 2,
      (if a = b then 0 else 1) + (if b = c then 0 else 1) + (if c = d then 0 else 1) =
        (if a = d then 0 else 1) + 2 →
      2 * (if a = d then 0 else 1) + 1 =
        2 * (if a = b then 0 else 1) + (if b = c then 0 else 1) →
      b = d ∧ c = d + 1 := by decide

private lemma twoBurst_same_index_end :
    ∀ a x1 x2 y1 y2 : ZMod 2,
      2 * (if a = x1 then 0 else 1) + (if x1 = x2 then 0 else 1) =
        2 * (if a = y1 then 0 else 1) + (if y1 = y2 then 0 else 1) →
      x1 = y1 ∧ x2 = y2 := by decide

private lemma twoBurst_same_index_mid :
    ∀ a b x1 x2 y1 y2 : ZMod 2,
      (if a = x1 then 0 else 1) + (if x1 = x2 then 0 else 1) +
        (if x2 = b then 0 else 1) - (if a = b then 0 else 1) =
      (if a = y1 then 0 else 1) + (if y1 = y2 then 0 else 1) +
        (if y2 = b then 0 else 1) - (if a = b then 0 else 1) →
      2 * (if a = x1 then 0 else 1) + (if x1 = x2 then 0 else 1) =
        2 * (if a = y1 then 0 else 1) + (if y1 = y2 then 0 else 1) →
      x1 = y1 ∧ x2 = y2 := by decide

private lemma twoBurst_same_index_mid_neq :
    ∀ a b x1 x2 y1 y2 : ZMod 2,
      (if a = x1 then 0 else 1) + (if x1 = x2 then 0 else 1) +
        (if x2 = b then 0 else 1) = (if a = b then 0 else 1) →
      (if a = y1 then 0 else 1) + (if y1 = y2 then 0 else 1) +
        (if y2 = b then 0 else 1) = (if a = b then 0 else 1) + 2 →
      2 * (if a = x1 then 0 else 1) + (if x1 = x2 then 0 else 1) <
        2 * (if a = y1 then 0 else 1) + (if y1 = y2 then 0 else 1) + 2 := by decide

private lemma oneDel_step_binary :
    ∀ a b c : ZMod 2,
      (if a = b then 0 else 1) + (if b = c then 0 else 1) = (if a = c then 0 else 1) ∨
      (if a = b then 0 else 1) + (if b = c then 0 else 1) = (if a = c then 0 else 1) + 2 := by
  decide

private lemma oneDel_step_eq_two :
    ∀ a b c : ZMod 2,
      (if a = b then 0 else 1) + (if b = c then 0 else 1) = (if a = c then 0 else 1) + 2 →
      b = a + 1 ∧ (if a = b then 0 else 1) = 1 := by decide

private lemma zmod2_flip : ∀ {u v : ZMod 2}, u ≠ v → v = u + 1 := by decide

private lemma eq_of_modEq_of_sub_lt {n : ℕ} {a : ZMod (2 * n)}
    {x y : Fin n → ZMod 2} {sz : ℕ}
    (hx : x ∈ levenshteinTwoBurstCode n a) (hy : y ∈ levenshteinTwoBurstCode n a)
    (hx_ge : sz ≤ runSyndrome (prependZero x)) (hy_ge : sz ≤ runSyndrome (prependZero y))
    (hx_lt : runSyndrome (prependZero x) - sz < 2 * n)
    (hy_lt : runSyndrome (prependZero y) - sz < 2 * n) :
    runSyndrome (prependZero x) = runSyndrome (prependZero y) := by
  have hmod : (runSyndrome (prependZero x) : ZMod (2 * n)) =
      (runSyndrome (prependZero y) : ZMod (2 * n)) :=
    (mem_levenshteinTwoBurstCode_iff.mp hx).trans (mem_levenshteinTwoBurstCode_iff.mp hy).symm
  have hdvd : ((2 * n : ℕ) : ℤ) ∣
      (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m = 0 := by
    by_contra hne
    have hlt_abs : |(runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ)| <
        (2 * n : ℤ) := by
      rw [abs_lt]; omega
    have hmul : (2 * n : ℤ) * 1 ≤ (2 * n : ℤ) * |m| :=
      Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hne) (by omega)
    have hnat : ((2 * n : ℕ) : ℤ) = (2 * n : ℤ) := by push_cast; rfl
    rw [hm, hnat, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (2 * n : ℤ))] at hlt_abs
    omega
  rw [hm0, mul_zero] at hm
  omega

private lemma twoBurst_delta_cases {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 2 < n) :
    let δ := ridx x (i + 3) - ridx (burstDeleteAt x 2 i) (i + 1)
    ridx (burstDeleteAt x 2 i) (i + 1) ≤ ridx x (i + 3) ∧ (δ = 0 ∨ δ = 2) := by
  have hrk := ridx_burst_prefix x hi.le le_rfl
  have h1 := ridx_succ x (k := i) (by omega)
  have h2 := ridx_succ x (k := i + 1) (by omega)
  have h3 := ridx_succ x (k := i + 2) (by omega)
  rw [show i + 1 + 1 = i + 2 by omega] at h2
  rw [show i + 2 + 1 = i + 3 by omega] at h3
  have hz := ridx_succ (burstDeleteAt x 2 i) (k := i) (by omega)
  rw [pbit_burst_le x hi.le le_rfl, pbit_burst_gt x hi.le le_rfl (by omega),
    show i + 1 + 2 = i + 3 by omega] at hz
  have hbin := twoBurst_step_binary (pbit x i) (pbit x (i + 1)) (pbit x (i + 2)) (pbit x (i + 3))
  omega

private lemma oneDel_delta_cases {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 1 < n) :
    let δ := ridx x (i + 2) - ridx (burstDeleteAt x 1 i) (i + 1)
    ridx (burstDeleteAt x 1 i) (i + 1) ≤ ridx x (i + 2) ∧ (δ = 0 ∨ δ = 2) := by
  have hrk := ridx_burst_prefix x hi.le le_rfl
  have h1 := ridx_succ x (k := i) (by omega)
  have h2 := ridx_succ x (k := i + 1) (by omega)
  rw [show i + 1 + 1 = i + 2 by omega] at h2
  have hz := ridx_succ (burstDeleteAt x 1 i) (k := i) (by omega)
  rw [pbit_burst_le x hi.le le_rfl, pbit_burst_gt x hi.le le_rfl (by omega),
    show i + 1 + 1 = i + 2 by omega] at hz
  have hbin := oneDel_step_binary (pbit x i) (pbit x (i + 1)) (pbit x (i + 2))
  omega

private lemma runSyndrome_twoBurst_spec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 2)
    {i : ℕ} (hi : i + 2 ≤ n) :
    let δ := if i + 2 < n then ridx x (i + 3) - ridx (burstDeleteAt x 2 i) (i + 1) else 0
    runSyndrome (prependZero (burstDeleteAt x 2 i)) ≤ runSyndrome (prependZero x) ∧
      runSyndrome (prependZero x) - runSyndrome (prependZero (burstDeleteAt x 2 i)) =
        ridx x (i + 1) + ridx x (i + 2) + (n - 2 - i) * δ ∧
      (δ = 0 ∨ δ = 2) ∧
      ridx x (i + 1) + ridx x (i + 2) + (n - 2 - i) * δ < 2 * n := by
  have hsub := runSyndrome_sub_burst hn x hi (fun hlt ↦ (twoBurst_delta_cases x hlt).1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsub
  have hr1 := ridx_le x (k := i + 1) (by omega)
  have hr2 := ridx_le x (k := i + 2) (by omega)
  have hδ : (if i + 2 < n then ridx x (i + 3) - ridx (burstDeleteAt x 2 i) (i + 1) else 0) = 0 ∨
      (if i + 2 < n then ridx x (i + 3) - ridx (burstDeleteAt x 2 i) (i + 1) else 0) = 2 := by
    by_cases hlt : i + 2 < n <;> [simpa [hlt] using (twoBurst_delta_cases x hlt).2; simp [hlt]]
  refine ⟨hsub.1, hsub.2, hδ, ?_⟩
  rcases hδ with h0 | h2 <;> [rw [h0]; rw [h2]] <;> omega

private lemma runSyndrome_oneDel_spec {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2)
    {i : ℕ} (hi : i + 1 ≤ n) :
    let δ := if i + 1 < n then ridx x (i + 2) - ridx (burstDeleteAt x 1 i) (i + 1) else 0
    runSyndrome (prependZero (burstDeleteAt x 1 i)) ≤ runSyndrome (prependZero x) ∧
      runSyndrome (prependZero x) - runSyndrome (prependZero (burstDeleteAt x 1 i)) =
        ridx x (i + 1) + (n - 1 - i) * δ ∧
      (δ = 0 ∨ δ = 2) ∧
      ridx x (i + 1) + (n - 1 - i) * δ < 2 * n := by
  have hsub := runSyndrome_sub_burst hn x hi (fun hlt ↦ (oneDel_delta_cases x hlt).1)
  rw [Finset.sum_range_one] at hsub
  have hr1 := ridx_le x (k := i + 1) (by omega)
  have hδ : (if i + 1 < n then ridx x (i + 2) - ridx (burstDeleteAt x 1 i) (i + 1) else 0) = 0 ∨
      (if i + 1 < n then ridx x (i + 2) - ridx (burstDeleteAt x 1 i) (i + 1) else 0) = 2 := by
    by_cases hlt : i + 1 < n <;> [simpa [hlt] using (oneDel_delta_cases x hlt).2; simp [hlt]]
  refine ⟨hsub.1, hsub.2, hδ, ?_⟩
  rcases hδ with h0 | h2 <;> [rw [h0]; rw [h2]] <;> omega

private lemma ext_pbit_succ {n : ℕ} {x y : Fin n → ZMod 2}
    (h : ∀ k < n, pbit x (k + 1) = pbit y (k + 1)) : x = y := by
  ext k
  simpa [pbit_succ x k.isLt, pbit_succ y k.isLt] using h k.val k.isLt

private lemma twoBurst_eq_of_le {n : ℕ} (hn : 2 ≤ n)
    {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ levenshteinTwoBurstCode n a) (hy : y ∈ levenshteinTwoBurstCode n a)
    {i j : ℕ} (hij : i ≤ j) (hi : i + 2 ≤ n) (hj : j + 2 ≤ n)
    (hdel : burstDeleteAt x 2 i = burstDeleteAt y 2 j) : x = y := by
  set z := burstDeleteAt y 2 j
  have hdel' : burstDeleteAt x 2 i = z := hdel
  have hdel_y : burstDeleteAt y 2 j = z := rfl
  have hxs := runSyndrome_twoBurst_spec hn x hi
  have hys := runSyndrome_twoBurst_spec hn y hj
  rw [hdel'] at hxs
  rw [hdel_y] at hys
  have heq := eq_of_modEq_of_sub_lt hx hy hxs.1 hys.1 (by omega) (by omega)
  have hdeq : ridx x (i + 1) + ridx x (i + 2) + (n - 2 - i) *
      (if i + 2 < n then ridx x (i + 3) - ridx z (i + 1) else 0) =
      ridx y (j + 1) + ridx y (j + 2) + (n - 2 - j) *
      (if j + 2 < n then ridx y (j + 3) - ridx z (j + 1) else 0) := by omega
  have hpx : ridx x i = ridx z i := hdel' ▸ (ridx_burst_prefix x hi le_rfl).symm
  have hpy : ridx y j = ridx z j := (ridx_burst_prefix y hj le_rfl).symm
  have hp_x : ∀ t ≤ i, pbit x t = pbit z t := fun t ht ↦ hdel' ▸ (pbit_burst_le x hi ht).symm
  have hp_y : ∀ t ≤ j, pbit y t = pbit z t := fun t ht ↦ (pbit_burst_le y hj ht).symm
  have hs_x : ∀ t, i + 1 ≤ t → t ≤ n - 2 → pbit x (t + 2) = pbit z t := fun t ht1 ht2 ↦
    hdel' ▸ (pbit_burst_gt x hi ht1 ht2).symm
  have hs_y : ∀ t, j + 1 ≤ t → t ≤ n - 2 → pbit y (t + 2) = pbit z t := fun t ht1 ht2 ↦
    (pbit_burst_gt y hj ht1 ht2).symm
  rcases eq_or_lt_of_le hij with rfl | hlt_ij
  · have hx1 := ridx_succ x (k := i) (by omega)
    have hx2 := ridx_succ x (k := i + 1) (by omega)
    have hy1 := ridx_succ y (k := i) (by omega)
    have hy2 := ridx_succ y (k := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at hx2 hy2
    rw [hp_x i le_rfl] at hx1; rw [hp_y i le_rfl] at hy1
    have hmid : pbit x (i + 1) = pbit y (i + 1) ∧ pbit x (i + 2) = pbit y (i + 2) := by
      rcases eq_or_lt_of_le hi with heq_end | hlt_end
      · have hnot : ¬(i + 2 < n) := by omega
        simp only [hnot, ↓reduceIte] at hdeq
        exact twoBurst_same_index_end (pbit z i) _ _ _ _ (by omega)
      · have hx3 := ridx_succ x (k := i + 2) (by omega)
        have hy3 := ridx_succ y (k := i + 2) (by omega)
        have hz1 := ridx_succ z (k := i) (by omega)
        rw [show i + 2 + 1 = i + 3 by omega] at hx3 hy3
        rw [hs_x (i + 1) le_rfl (by omega)] at hx3
        rw [hs_y (i + 1) le_rfl (by omega)] at hy3
        have hdx := hxs.2.2.1; have hdy := hys.2.2.1
        have hdx_le := (twoBurst_delta_cases x hlt_end).1
        have hdy_le := (twoBurst_delta_cases y hlt_end).1
        rw [hdel'] at hdx_le; rw [hdel_y] at hdy_le
        simp only [hlt_end, ↓reduceIte] at hdeq hdx hdy
        rcases hdx with h0x | h2x <;> rcases hdy with h0y | h2y
        · rw [h0x, h0y, Nat.mul_zero, add_zero] at hdeq
          exact twoBurst_same_index_mid (pbit z i) (pbit z (i + 1)) _ _ _ _
            (by omega) (by omega)
        · rw [h0x, h2y, Nat.mul_zero, add_zero] at hdeq
          have hlt := twoBurst_same_index_mid_neq (pbit z i) (pbit z (i + 1))
            (pbit x (i + 1)) (pbit x (i + 2)) (pbit y (i + 1)) (pbit y (i + 2))
            (by omega) (by omega)
          have hmul : 2 ≤ (n - 2 - i) * 2 := by omega
          omega
        · rw [h2x, h0y, Nat.mul_zero, add_zero] at hdeq
          have hlt := twoBurst_same_index_mid_neq (pbit z i) (pbit z (i + 1))
            (pbit y (i + 1)) (pbit y (i + 2)) (pbit x (i + 1)) (pbit x (i + 2))
            (by omega) (by omega)
          have hmul : 2 ≤ (n - 2 - i) * 2 := by omega
          omega
        · rw [h2x, h2y] at hdeq
          exact twoBurst_same_index_mid (pbit z i) (pbit z (i + 1)) _ _ _ _
            (by omega) (by omega)
    refine ext_pbit_succ fun k hk ↦ ?_
    rcases lt_trichotomy k i with hki | rfl | hki
    · exact (hp_x (k + 1) (by omega)).trans (hp_y (k + 1) (by omega)).symm
    · exact hmid.1
    · rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with hki1 | hki2
      · rw [← hki1]; exact hmid.2
      · rw [show k + 1 = (k - 1) + 2 by omega, hs_x (k - 1) (by omega) (by omega),
          hs_y (k - 1) (by omega) (by omega)]
  · have hlt_i2 : i + 2 < n := by omega
    have hx_m1 := ridx_mono x (j := i + 2) (by omega) (by omega : i + 1 ≤ i + 2)
    have hx_m2 := ridx_mono x (j := i + 3) (by omega) (by omega : i + 2 ≤ i + 3)
    have hz_m := ridx_mono z (j := j) (by omega) (by omega : i + 1 ≤ j)
    have hy_m1 := ridx_mono y (j := j + 1) (by omega) (by omega : j ≤ j + 1)
    have hy_m2 := ridx_mono y (j := j + 2) (by omega) (by omega : j + 1 ≤ j + 2)
    have hδx := hxs.2.2.1; have hδy := hys.2.2.1
    simp only [hlt_i2, ↓reduceIte] at hdeq hδx
    rcases hδx with hδx0 | hδx2
    · rw [hδx0, Nat.mul_zero, Nat.add_zero] at hdeq
      have hch : ridx x (i + 1) = ridx x (i + 3) ∧ ridx z (i + 1) = ridx z j ∧
          ridx y j = ridx y (j + 2) := by omega
      have hzc : ∀ t, i + 1 ≤ t → t ≤ j → pbit z t = pbit z (i + 1) := fun t ht1 ht2 ↦
        pbit_eq_of_ridx_eq z (by omega) ht1 ht2 hch.2.1
      refine ext_pbit_succ fun k hk ↦ ?_
      rcases lt_or_ge k i with hki | hki
      · exact (hp_x (k + 1) (by omega)).trans (hp_y (k + 1) (by omega)).symm
      · rcases le_or_gt (k + 1) (j + 2) with hmid | hsuf
        · have hx_v : pbit x (k + 1) = pbit z (i + 1) := by
            rcases le_or_gt (k + 1) (i + 3) with ha | hb
            · rw [pbit_eq_of_ridx_eq x (by omega) (by omega) ha hch.1,
                ← pbit_eq_of_ridx_eq x (by omega) (by omega) le_rfl hch.1,
                hs_x (i + 1) le_rfl (by omega)]
            · rw [show k + 1 = (k - 1) + 2 by omega, hs_x (k - 1) (by omega) (by omega),
                hzc (k - 1) (by omega) (by omega)]
          have hy_v : pbit y (k + 1) = pbit z (i + 1) := by
            rcases le_or_gt (k + 1) j with ha | hb
            · rw [hp_y (k + 1) ha, hzc (k + 1) (by omega) ha]
            · rw [pbit_eq_of_ridx_eq y (by omega) (by omega) hmid hch.2.2, hp_y j le_rfl,
                hzc j (by omega) le_rfl]
          exact hx_v.trans hy_v.symm
        · rw [show k + 1 = (k - 1) + 2 by omega, hs_x (k - 1) (by omega) (by omega),
            hs_y (k - 1) (by omega) (by omega)]
    · rw [hδx2] at hdeq
      have hx1 := ridx_succ x (k := i) (by omega)
      have hx2 := ridx_succ x (k := i + 1) (by omega)
      have hx3 := ridx_succ x (k := i + 2) (by omega)
      have hz1 := ridx_succ z (k := i) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at hx2
      rw [show i + 2 + 1 = i + 3 by omega] at hx3
      rw [hp_x i le_rfl] at hx1; rw [hs_x (i + 1) le_rfl (by omega)] at hx3
      have hδx_le := (twoBurst_delta_cases x hlt_i2).1
      rw [hdel'] at hδx_le
      have hstep_eq :
          (if pbit z i = pbit x (i + 1) then 0 else 1) +
            (if pbit x (i + 1) = pbit x (i + 2) then 0 else 1) +
            (if pbit x (i + 2) = pbit z (i + 1) then 0 else 1) =
            (if pbit z i = pbit z (i + 1) then 0 else 1) + 2 := by omega
      have hlow := twoBurst_step_lower (pbit z i) (pbit x (i + 1)) (pbit x (i + 2))
        (pbit z (i + 1)) hstep_eq
      have hz_sub := ridx_sub_le z (i := i + 1) (j := j) (by omega) (by omega)
      have hy_s1 := ridx_succ y (k := j) (by omega)
      have hy_s2 := ridx_succ y (k := j + 1) (by omega)
      rw [show j + 1 + 1 = j + 2 by omega] at hy_s2
      have hy_le1 : ridx y (j + 1) ≤ ridx z j + 1 := by rw [hy_s1, hpy]; split_ifs <;> omega
      have hy_le2 : ridx y (j + 2) ≤ ridx z j + 2 := by rw [hy_s2, hy_s1, hpy]; split_ifs <;> omega
      have htight : ridx x (i + 1) + ridx x (i + 2) = 2 * ridx z (i + 1) + 1 ∧
          ridx z j = ridx z (i + 1) + (j - (i + 1)) ∧
          ridx y (j + 1) = ridx z j + 1 ∧ ridx y (j + 2) = ridx z j + 2 := by
        rcases hδy with h0y | h2y <;> [rw [h0y, Nat.mul_zero, Nat.add_zero] at hdeq;
          rw [h2y] at hdeq] <;> omega
      have hx_bits := twoBurst_step_eq_min (pbit z i) (pbit x (i + 1)) (pbit x (i + 2))
        (pbit z (i + 1)) hstep_eq (by omega)
      have hz_alt_d : ∀ d, i + 1 + d ≤ j →
          pbit z (i + 1 + d) = pbit z (i + 1) + (d : ZMod 2) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hzs := ridx_succ z (k := i + 1 + d) (by omega)
          have hsub1 := ridx_sub_le z (i := i + 1) (j := i + 1 + d) (by omega) (by omega)
          have hsub2 := ridx_sub_le z (i := i + 1 + d + 1) (j := j) (by omega) (by omega)
          have hne : pbit z (i + 1 + d) ≠ pbit z (i + 1 + d + 1) := fun h ↦ by
            simp only [h, ↓reduceIte, Nat.add_zero] at hzs; omega
          rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, zmod2_flip hne, ih (by omega)]
          push_cast; ring
      have hz_alt : ∀ t, i + 1 ≤ t → t ≤ j →
          pbit z t = pbit z (i + 1) + ((t - (i + 1) : ℕ) : ZMod 2) := fun t ht1 ht2 ↦ by
        simpa [Nat.add_sub_of_le ht1] using hz_alt_d (t - (i + 1)) (by omega)
      have hy_b1 : pbit y (j + 1) = pbit z (i + 1) + ((j + 1 - (i + 1) : ℕ) : ZMod 2) := by
        have hne : pbit y j ≠ pbit y (j + 1) := fun h ↦ by
          simp only [h, ↓reduceIte, Nat.add_zero] at hy_s1; omega
        rw [zmod2_flip hne, hp_y j le_rfl, hz_alt j (by omega) le_rfl,
          show j + 1 - (i + 1) = (j - (i + 1)) + 1 by omega]
        push_cast; ring
      have hy_b2 : pbit y (j + 2) = pbit z (i + 1) + ((j + 2 - (i + 1) : ℕ) : ZMod 2) := by
        have hne : pbit y (j + 1) ≠ pbit y (j + 2) := fun h ↦ by
          simp only [h, ↓reduceIte, Nat.add_zero] at hy_s2; omega
        rw [zmod2_flip hne, hy_b1, show j + 2 - (i + 1) = (j + 1 - (i + 1)) + 1 by omega]
        push_cast; ring
      have hadd2 : ∀ m : ℕ, ((m + 2 : ℕ) : ZMod 2) = (m : ZMod 2) := fun m ↦ by
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, add_zero]
      refine ext_pbit_succ fun k hk ↦ ?_
      rcases lt_or_ge k i with hki | hki
      · exact (hp_x (k + 1) (by omega)).trans (hp_y (k + 1) (by omega)).symm
      · rcases le_or_gt (k + 1) (j + 2) with hmid | hsuf
        · have hx_v : pbit x (k + 1) = pbit z (i + 1) + ((k + 1 - (i + 1) : ℕ) : ZMod 2) := by
            rcases eq_or_lt_of_le (show i + 1 ≤ k + 1 by omega) with ha | hb
            · rw [← ha, hx_bits.1]; simp
            · rcases eq_or_lt_of_le (show i + 2 ≤ k + 1 by omega) with ha2 | hb2
              · rw [← ha2, hx_bits.2, show i + 2 - (i + 1) = 1 by omega, Nat.cast_one]
              · rw [show k + 1 = (k - 1) + 2 by omega, hs_x (k - 1) (by omega) (by omega),
                  hz_alt (k - 1) (by omega) (by omega),
                  show k - 1 + 2 - (i + 1) = (k - 1 - (i + 1)) + 2 by omega, hadd2]
          have hy_v : pbit y (k + 1) = pbit z (i + 1) + ((k + 1 - (i + 1) : ℕ) : ZMod 2) := by
            rcases le_or_gt (k + 1) j with ha | hb
            · rw [hp_y (k + 1) ha, hz_alt (k + 1) (by omega) ha]
            · rcases eq_or_lt_of_le (show j + 1 ≤ k + 1 by omega) with ha1 | hb1
              · rw [← ha1, hy_b1]
              · rw [show k + 1 = j + 2 by omega, hy_b2]
          exact hx_v.trans hy_v.symm
        · rw [show k + 1 = (k - 1) + 2 by omega, hs_x (k - 1) (by omega) (by omega),
            hs_y (k - 1) (by omega) (by omega)]

/-- **Levenshtein's (1970) 2-burst-deletion correction theorem**: for `2 ≤ n`, any two codewords
in `levenshteinTwoBurstCode n a` sharing a common 2-burst deletion are equal. -/
theorem levenshteinTwoBurstCode_corrects_twoBurst {n : ℕ} (hn : 2 ≤ n)
    {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ levenshteinTwoBurstCode n a) (hy : y ∈ levenshteinTwoBurstCode n a)
    {i j : ℕ} (hi : i + 2 ≤ n) (hj : j + 2 ≤ n)
    (hdel : burstDeleteAt x 2 i = burstDeleteAt y 2 j) : x = y := by
  rcases le_total i j with hij | hij
  · exact twoBurst_eq_of_le hn hx hy hij hi hj hdel
  · exact (twoBurst_eq_of_le hn hy hx hij hj hi hdel.symm).symm

private lemma exists_max_oneDel {n : ℕ} (x : Fin n → ZMod 2) :
    ∀ k i : ℕ, n - i ≤ k → i + 1 ≤ n →
      ∃ i', i' + 1 ≤ n ∧ burstDeleteAt x 1 i' = burstDeleteAt x 1 i ∧
        (i' + 1 < n → pbit x (i' + 1) ≠ pbit x (i' + 2))
  | 0, i, hk, hi => by omega
  | k + 1, i, hk, hi => by
    by_cases hix : i + 1 < n
    · by_cases hne : pbit x (i + 1) = pbit x (i + 2)
      · have hx : x ⟨i, by omega⟩ = x ⟨i + 1, hix⟩ := by
          simpa [pbit_succ x (by omega : i < n), pbit_succ x hix] using hne
        have hstep := burstDeleteAt_adj_eq x (k := 1) (m := i) hix hx
        obtain ⟨i', hi', hdel', hmax'⟩ := exists_max_oneDel x k (i + 1) (by omega) hix
        exact ⟨i', hi', hdel'.trans hstep.symm, hmax'⟩
      · exact ⟨i, hi, rfl, fun _ ↦ hne⟩
    · exact ⟨i, hi, rfl, fun h ↦ absurd h hix⟩

private lemma oneDel_branch {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 1 ≤ n)
    (hmax : i + 1 < n → pbit x (i + 1) ≠ pbit x (i + 2))
    (z : Fin (n - 1) → ZMod 2) (hdel : burstDeleteAt x 1 i = z) :
    let δ := if i + 1 < n then ridx x (i + 2) - ridx z (i + 1) else 0
    (ridx x (i + 1) + (n - 1 - i) * δ ≤ ridx z (n - 1) ∧
      pbit x (i + 1) = pbit z i ∧ ridx x (i + 1) = ridx z i ∧ δ = 0) ∨
    (ridx z (n - 1) + 1 ≤ ridx x (i + 1) + (n - 1 - i) * δ ∧
      ridx x (i + 1) + (n - 1 - i) * δ = ridx z i + 1 + 2 * (n - 1 - i) ∧
      pbit x (i + 1) = pbit z i + 1) := by
  intro δ
  have hpx : ridx x i = ridx z i := hdel ▸ (ridx_burst_prefix x hi le_rfl).symm
  have hsx := ridx_succ x (k := i) (by omega)
  have h1 : pbit x i = pbit z i := hdel ▸ (pbit_burst_le x hi le_rfl).symm
  have hz_last := ridx_mono z (j := n - 1) (by omega) (by omega : i ≤ n - 1)
  by_cases hix : i + 1 < n
  · have hδ_le := (oneDel_delta_cases x hix).1
    have hδ := (oneDel_delta_cases x hix).2
    rw [hdel] at hδ_le hδ
    have hxs2 := ridx_succ x (k := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at hxs2
    have hzs := ridx_succ z (k := i) (by omega)
    have h2 : pbit x (i + 2) = pbit z (i + 1) :=
      hdel ▸ (pbit_burst_gt x hi le_rfl (by omega)).symm
    have hz_sub := ridx_sub_le z (i := i) (j := n - 1) (by omega) (by omega)
    have hne_next := hmax hix
    rcases hδ with h0 | h2d
    · left
      have h00 : (if pbit x i = pbit x (i + 1) then 0 else 1) = 0 := by
        have := oneDel_step_binary (pbit x i) (pbit x (i + 1)) (pbit x (i + 2))
        rw [← h1, ← h2] at hzs
        split_ifs at this hzs hsx hxs2 ⊢ <;> omega
      have hbit : pbit x (i + 1) = pbit z i := by
        rw [← h1]; by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at h00; omega
      simp only [δ, hix, ↓reduceIte, h0, Nat.mul_zero, Nat.add_zero]
      exact ⟨by omega, hbit, by omega, trivial⟩
    · right
      have hbit_raw := oneDel_step_eq_two (pbit x i) (pbit x (i + 1)) (pbit x (i + 2))
        (by rw [← h1, ← h2] at hzs; omega)
      rw [hbit_raw.2] at hsx
      simp only [δ, hix, ↓reduceIte, h2d]
      exact ⟨by omega, by omega, by rw [← h1]; exact hbit_raw.1⟩
  · have hieq : i = n - 1 := by omega
    simp only [δ, hix, ↓reduceIte]
    by_cases heq : pbit x i = pbit x (i + 1)
    · left
      simp only [heq, ↓reduceIte, Nat.add_zero] at hsx
      exact ⟨by rw [hsx, hpx, hieq]; omega, by rw [← h1, heq], by omega, trivial⟩
    · right
      simp only [heq, ↓reduceIte] at hsx
      exact ⟨by rw [hsx, hpx, hieq]; omega, by rw [hsx, hpx, hieq]; omega,
        by rw [← h1]; exact zmod2_flip heq⟩

private lemma oneDel_eq_of_le {n : ℕ} (hn : 1 ≤ n)
    {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ levenshteinTwoBurstCode n a) (hy : y ∈ levenshteinTwoBurstCode n a)
    {i j : ℕ} (hij : i ≤ j) (hi : i + 1 ≤ n) (hj : j + 1 ≤ n)
    (hmax_x : i + 1 < n → pbit x (i + 1) ≠ pbit x (i + 2))
    (hmax_y : j + 1 < n → pbit y (j + 1) ≠ pbit y (j + 2))
    (hdel : burstDeleteAt x 1 i = burstDeleteAt y 1 j) : x = y := by
  set z := burstDeleteAt y 1 j
  have hdel' : burstDeleteAt x 1 i = z := hdel
  have hdel_y : burstDeleteAt y 1 j = z := rfl
  have hxs := runSyndrome_oneDel_spec hn x hi
  have hys := runSyndrome_oneDel_spec hn y hj
  rw [hdel'] at hxs
  rw [hdel_y] at hys
  have heq := eq_of_modEq_of_sub_lt hx hy hxs.1 hys.1 (by omega) (by omega)
  have hdeq : ridx x (i + 1) + (n - 1 - i) *
      (if i + 1 < n then ridx x (i + 2) - ridx z (i + 1) else 0) =
      ridx y (j + 1) + (n - 1 - j) *
      (if j + 1 < n then ridx y (j + 2) - ridx z (j + 1) else 0) := by omega
  have hp_x : ∀ t ≤ i, pbit x t = pbit z t := fun t ht ↦ hdel' ▸ (pbit_burst_le x hi ht).symm
  have hp_y : ∀ t ≤ j, pbit y t = pbit z t := fun t ht ↦ (pbit_burst_le y hj ht).symm
  have hs_x : ∀ t, i + 1 ≤ t → t ≤ n - 1 → pbit x (t + 1) = pbit z t := fun t ht1 ht2 ↦
    hdel' ▸ (pbit_burst_gt x hi ht1 ht2).symm
  have hs_y : ∀ t, j + 1 ≤ t → t ≤ n - 1 → pbit y (t + 1) = pbit z t := fun t ht1 ht2 ↦
    (pbit_burst_gt y hj ht1 ht2).symm
  rcases oneDel_branch x hi hmax_x z hdel' with ⟨hx1, hxbit, hxs_eq, hδx0⟩ | ⟨hx1, hxeq, hxbit⟩ <;>
    rcases oneDel_branch y hj hmax_y z rfl with ⟨hy1, hybit, hys_eq, hδy0⟩ | ⟨hy1, hyeq, hybit⟩
  · have hsi_eq : ridx z i = ridx z j := by
      rw [hδx0, Nat.mul_zero, Nat.add_zero, hxs_eq] at hdeq
      rw [hδy0, Nat.mul_zero, Nat.add_zero, hys_eq] at hdeq
      exact hdeq
    have hzc : ∀ t, i ≤ t → t ≤ j → pbit z t = pbit z i := fun t ht1 ht2 ↦
      pbit_eq_of_ridx_eq z (by omega) ht1 ht2 hsi_eq
    refine ext_pbit_succ fun k hk ↦ ?_
    rcases lt_or_ge k i with hki | hki
    · exact (hp_x (k + 1) (by omega)).trans (hp_y (k + 1) (by omega)).symm
    · rcases le_or_gt (k + 1) (j + 1) with hmid | hsuf
      · have hx_v : pbit x (k + 1) = pbit z i := by
          rcases eq_or_lt_of_le (show i + 1 ≤ k + 1 by omega) with ha | hb
          · rw [← ha, hxbit]
          · rw [hs_x k (by omega) (by omega), hzc k (by omega) (by omega)]
        have hy_v : pbit y (k + 1) = pbit z i := by
          rcases le_or_gt (k + 1) j with ha | hb
          · rw [hp_y (k + 1) ha, hzc (k + 1) (by omega) ha]
          · rw [show k + 1 = j + 1 by omega, hybit, hzc j hij le_rfl]
        exact hx_v.trans hy_v.symm
      · rw [hs_x k (by omega) (by omega), hs_y k (by omega) (by omega)]
  · omega
  · omega
  · have hz_sub := ridx_sub_le z (i := i) (j := j) (by omega) hij
    obtain rfl : i = j := by omega
    refine ext_pbit_succ fun k hk ↦ ?_
    rcases lt_trichotomy k i with hki | rfl | hki
    · exact (hp_x (k + 1) (by omega)).trans (hp_y (k + 1) (by omega)).symm
    · exact hxbit.trans hybit.symm
    · rw [hs_x k (by omega) (by omega), hs_y k (by omega) (by omega)]

/-- For `1 ≤ n`, `levenshteinTwoBurstCode n a` also corrects a single deletion. -/
theorem levenshteinTwoBurstCode_corrects_singleDeletion {n : ℕ} (hn : 1 ≤ n)
    {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ levenshteinTwoBurstCode n a) (hy : y ∈ levenshteinTwoBurstCode n a)
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) : x = y := by
  rw [← burstDeleteAt_one_eq_deleteAt x d₁, ← burstDeleteAt_one_eq_deleteAt y d₂] at hdel
  obtain ⟨i, hi, hxi, hmax_x⟩ := exists_max_oneDel x n d₁.val (by omega) d₁.isLt
  obtain ⟨j, hj, hyj, hmax_y⟩ := exists_max_oneDel y n d₂.val (by omega) d₂.isLt
  have hdel' : burstDeleteAt x 1 i = burstDeleteAt y 1 j := hxi.trans (hdel.trans hyj.symm)
  rcases le_total i j with hij | hij
  · exact oneDel_eq_of_le hn hx hy hij hi hj hmax_x hmax_y hdel'
  · exact (oneDel_eq_of_le hn hy hx hij hj hi hmax_y hmax_x hdel'.symm).symm

end LevenshteinTwoBurstCode

section ConcreteWitnesses

/-- Concrete evaluation of `runIndexList` and `runSyndromeList` on `[1, 1, 0, 1, 1, 1, 0, 0, 0, 0]`:
returns `[0, 0, 1, 2, 2, 2, 3, 3, 3, 3]` with run syndrome `19`. -/
theorem runIndexList_example_witness :
    runIndexList ([1, 1, 0, 1, 1, 1, 0, 0, 0, 0] : List (ZMod 2)) =
      [0, 0, 1, 2, 2, 2, 3, 3, 3, 3] ∧
    runSyndromeList ([1, 1, 0, 1, 1, 1, 0, 0, 0, 0] : List (ZMod 2)) = 19 := by
  refine ⟨by decide, ?_⟩
  simp only [runSyndromeList_def]
  decide

/-- Concrete burst-deletion ball witness: the binary word `![0, 0, 1, 0, 0]` has $2$-burst
deletion ball of cardinality `3`, matching `1 + ((3 - 1) + (1 - 1)) = 3`. -/
theorem card_burstDeletionBall_example_witness :
    let x : Fin 5 → ZMod 2 := ![0, 0, 1, 0, 0]
    (burstDeletionBall x 2).card = 3 ∧
      1 + ∑ r : Fin 2, ((arrayRow x 2 r).runCount - 1) = 3 := by
  intro x
  have hcard : (burstDeletionBall x 2).card =
      1 + ∑ r : Fin 2, ((arrayRow x 2 r).runCount - 1) :=
    card_burstDeletionBall (by omega) (by omega) x
  have hsum : 1 + ∑ r : Fin 2, ((arrayRow x 2 r).runCount - 1) = 3 := by
    rw [Fin.sum_univ_two]
    decide
  exact ⟨hcard.trans hsum, hsum⟩

/-- Concrete separation witness in `levenshteinTwoBurstCode 4 0`: `![0, 0, 0, 0]` and
`![1, 0, 0, 1]` are distinct codewords sharing no common 2-burst deletion. -/
theorem levenshteinTwoBurstCode_separation_witness :
    let x : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
    let y : Fin 4 → ZMod 2 := ![1, 0, 0, 1]
    x ∈ levenshteinTwoBurstCode 4 0 ∧
      y ∈ levenshteinTwoBurstCode 4 0 ∧
      x ≠ y ∧
      ∀ i j : ℕ, i + 2 ≤ 4 → j + 2 ≤ 4 → burstDeleteAt x 2 i ≠ burstDeleteAt y 2 j := by
  intro x y
  have hx : x ∈ levenshteinTwoBurstCode 4 0 := by
    rw [mem_levenshteinTwoBurstCode_iff, runSyndrome_def, runSyndromeList_def]; decide
  have hy : y ∈ levenshteinTwoBurstCode 4 0 := by
    rw [mem_levenshteinTwoBurstCode_iff, runSyndrome_def, runSyndromeList_def]; decide
  have hne : x ≠ y := fun h ↦ by
    have h0 : x 0 = y 0 := congrFun h 0; revert h0; decide
  exact ⟨hx, hy, hne, fun i j hi hj hdel ↦
    hne (levenshteinTwoBurstCode_corrects_twoBurst (by omega) hx hy hi hj hdel)⟩

end ConcreteWitnesses

end InformationTheory.Coding
