/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.TotallyMonotone
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Max

/-!
# The SMAWK Algorithm for Totally Monotone Matrices

This module implements and verifies the linear-time SMAWK row-minima algorithm
(Aggarwal–Klawe–Moran–Shor–Wilber, 1987) for totally monotone matrices `M : Matrix ι κ α` over
linearly ordered index and value types:

1. **Even-row subsequence**: `evenSublist`, sublist/length bounds (`evenSublist_sublist`,
   `two_mul_evenSublist_length_le`, `evenSublist_length_lt`), and order preservation
   (`evenSublist_pairwise`).
2. **Column reduction (`smawkReduce`)**: stack-based pruning of candidate columns to at most
   `rows.length` surviving columns while preserving the leftmost row minimum of every row in
   `rows` (`smawkReduce_spec`) using at most `4 * cols.length` matrix-entry reads.
3. **Odd-row interpolation (`smawkInterpolate`) & linear scan (`scanRowMin`)**: bracketed search
   between consecutive even-row leftmost minima (`colsBetween`), proved correct via
   `IsTotallyMonotoneMin.leftmost_rowMin_mono` with telescoping query bound
   (`smawkInterpolate_correct`).
4. **Full SMAWK correctness & linear query bound**: `smawk`, `smawkRowMinima`, `smawkQueries`,
   proving `smawkRowMinima_length`, `smawkRowMinima_isLeftmostRowMin`, and
   `smawkQueries_le` (`smawkQueries M rows cols ≤ 4 * cols.length + 20 * rows.length`).
5. **1D quadrangle dynamic programming bridge**: `quadrangle_dp_step_eq_smawk`, showing that
   calling `smawk` on `dpMatrix dp w kMin` recovers exact row minima over `Finset.Icc kMin j`.

## Main definitions

* `Optimization.evenSublist`, `Optimization.scanRowMin`, `Optimization.colsBetween`
* `Optimization.smawkReduceAux`, `Optimization.smawkReduce`
* `Optimization.smawkInterpolate`, `Optimization.smawk`
* `Optimization.smawkRowMinima`, `Optimization.smawkQueries`, `Optimization.natRangeList`

## Main results

* `Optimization.evenSublist_length_lt`, `Optimization.smawkReduce_spec`
* `Optimization.smawkRowMinima_length`, `Optimization.smawkRowMinima_isLeftmostRowMin`
* `Optimization.smawkQueries_le`, `Optimization.quadrangle_dp_step_eq_smawk`

## References

* A. Aggarwal, M. M. Klawe, S. Moran, P. Shor, and R. Wilber, "Geometric applications of a
  matrix-searching algorithm," *Algorithmica* **2** (1987), no. 2, 195–208.
* F. F. Yao, "Efficient dynamic programming using quadrangle inequalities," in *Proceedings of the
  12th Annual ACM Symposium on Theory of Computing (STOC)*, 1980, pp. 429–435.
* Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, Shay Vargaftik, *Optimal and
  Near-Optimal Adaptive Vector Quantization*, arXiv:2402.03158 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

section EvenSublist

variable {ι : Type*}

/-- Even-indexed elements of a list (0-based indices `0, 2, 4, ...`). -/
@[expose] def evenSublist : List ι → List ι
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenSublist xs

@[simp]
theorem evenSublist_nil : evenSublist ([] : List ι) = [] := rfl

@[simp]
theorem evenSublist_singleton (x : ι) : evenSublist [x] = [x] := rfl

@[simp]
theorem evenSublist_cons_cons (x y : ι) (xs : List ι) :
    evenSublist (x :: y :: xs) = x :: evenSublist xs := rfl

/-- The even-indexed sublist of `l` is a sublist of `l`. -/
theorem evenSublist_sublist : ∀ l : List ι, List.Sublist (evenSublist l) l
  | [] => List.Sublist.refl []
  | [x] => List.Sublist.refl [x]
  | x :: y :: xs =>
    List.Sublist.cons_cons x (List.Sublist.cons y (evenSublist_sublist xs))

/-- The even-indexed sublist of a nonempty list is nonempty. -/
theorem evenSublist_ne_nil {l : List ι} (hl : l ≠ []) : evenSublist l ≠ [] := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => cases xs <;> simp

/-- Length of `evenSublist l` is at most `l.length`. -/
theorem evenSublist_length_le (l : List ι) : (evenSublist l).length ≤ l.length :=
  (evenSublist_sublist l).length_le

/-- Double the length of `evenSublist l` is at most `l.length + 1`. -/
theorem two_mul_evenSublist_length_le (l : List ι) :
    2 * (evenSublist l).length ≤ l.length + 1 := by
  match l with
  | [] => simp
  | [_] => simp
  | x :: y :: xs =>
    have ih := two_mul_evenSublist_length_le xs
    simp only [evenSublist_cons_cons, List.length_cons]
    omega

/-- For any list of length at least `2`, `evenSublist` strictly shrinks its length. -/
theorem evenSublist_length_lt {x y : ι} (xs : List ι) :
    (evenSublist (x :: y :: xs)).length < (x :: y :: xs).length := by
  have h := two_mul_evenSublist_length_le xs
  simp only [evenSublist_cons_cons, List.length_cons]
  omega

/-- Taking even-indexed elements preserves any `List.Pairwise` relation. -/
theorem evenSublist_pairwise {r : ι → ι → Prop} {l : List ι} (hl : l.Pairwise r) :
    (evenSublist l).Pairwise r :=
  hl.sublist (evenSublist_sublist l)

/-- Exact length formula `(evenSublist l).length = (l.length + 1) / 2`. -/
theorem evenSublist_length_eq : ∀ l : List ι,
    (evenSublist l).length = (l.length + 1) / 2
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: xs => by
    have ih := evenSublist_length_eq xs
    simp only [evenSublist_cons_cons, List.length_cons]
    omega

/-- The head of `evenSublist (x :: xs)` is `x`. -/
theorem evenSublist_head_eq (x : ι) (xs : List ι) :
    (evenSublist (x :: xs))[0]'(List.length_pos_iff_ne_nil.mpr
      (evenSublist_ne_nil (List.cons_ne_nil x xs))) = x := by
  cases xs <;> rfl

end EvenSublist

section ScanAndFilter

variable {ι κ α : Type*}

/-- Linear scan for the leftmost row minimum of row `r` across `best :: cs`, counting `2` matrix
reads per comparison step. -/
@[expose] def scanRowMin [LE α] [DecidableLE α] (M : Matrix ι κ α) (r : ι) :
    List κ → κ → ℕ → κ × ℕ
  | [], best, q => (best, q)
  | c :: cs, best, q =>
    if M r best ≤ M r c then
      scanRowMin M r cs best (q + 2)
    else
      scanRowMin M r cs c (q + 2)

@[simp]
theorem scanRowMin_nil [LE α] [DecidableLE α] (M : Matrix ι κ α) (r : ι) (best : κ) (q : ℕ) :
    scanRowMin M r [] best q = (best, q) := rfl

/-- Exact read counter produced by `scanRowMin`. -/
theorem scanRowMin_snd [LE α] [DecidableLE α] (M : Matrix ι κ α) (r : ι) :
    ∀ (cs : List κ) (best : κ) (q : ℕ),
      (scanRowMin M r cs best q).2 = q + 2 * cs.length
  | [], _, _ => by simp
  | c :: cs, best, q => by
    unfold scanRowMin
    split_ifs <;> rw [scanRowMin_snd] <;> simp only [List.length_cons] <;> omega

/-- The column returned by `scanRowMin M r cs best q` belongs to `best :: cs`. -/
theorem scanRowMin_mem [LE α] [DecidableLE α] (M : Matrix ι κ α) (r : ι) :
    ∀ (cs : List κ) (best : κ) (q : ℕ),
      (scanRowMin M r cs best q).1 ∈ best :: cs
  | [], best, _ => by simp
  | c :: cs, best, q => by
    unfold scanRowMin
    split_ifs
    · have hm := scanRowMin_mem M r cs best (q + 2)
      rcases List.mem_cons.mp hm with h_eq | h
      · rw [h_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c h)
    · exact List.mem_cons_of_mem best (scanRowMin_mem M r cs c (q + 2))

/-- The column returned by `scanRowMin` improves on or equals `best`, strictly so if different. -/
theorem scanRowMin_le_best [LinearOrder α] (M : Matrix ι κ α) (r : ι) :
    ∀ (cs : List κ) (best : κ) (q : ℕ),
      let res := (scanRowMin M r cs best q).1
      M r res ≤ M r best ∧ (res ≠ best → M r res < M r best)
  | [], best, _ => ⟨le_rfl, fun h ↦ False.elim (h rfl)⟩
  | c :: cs, best, q => by
    unfold scanRowMin
    split_ifs with hbc
    · exact scanRowMin_le_best M r cs best (q + 2)
    · have hcb : M r c < M r best := lt_of_not_ge hbc
      obtain ⟨h1, _⟩ := scanRowMin_le_best M r cs c (q + 2)
      exact ⟨h1.trans hcb.le, fun _ ↦ h1.trans_lt hcb⟩

/-- Correctness of `scanRowMin`: when `best :: cs` is strictly increasing, `scanRowMin` returns its
leftmost row minimum in row `r`. -/
theorem scanRowMin_isLeftmostRowMin [LinearOrder κ] [LinearOrder α]
    (M : Matrix ι κ α) (r : ι) :
    ∀ (cs : List κ) (best : κ) (q : ℕ),
      (best :: cs).Pairwise (· < ·) →
      IsLeftmostRowMin M r (best :: cs) (scanRowMin M r cs best q).1
  | [], best, _, _ => ⟨List.mem_cons_self, by simp, by simp⟩
  | c :: cs, best, q, hpw => by
    have hbc_lt : best < c := (List.pairwise_cons.mp hpw).1 c List.mem_cons_self
    have hpw_rest : (c :: cs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hpw_best : (best :: cs).Pairwise (· < ·) :=
      List.pairwise_cons.mpr
        ⟨fun x hx ↦ (List.pairwise_cons.mp hpw).1 x (List.mem_cons_of_mem c hx),
          (List.pairwise_cons.mp hpw_rest).2⟩
    unfold scanRowMin
    split_ifs with hM
    · have ih := scanRowMin_isLeftmostRowMin M r cs best (q + 2) hpw_best
      obtain ⟨hres_le, hres_lt⟩ := scanRowMin_le_best M r cs best (q + 2)
      refine ⟨?_, ?_, ?_⟩
      · rcases List.mem_cons.mp ih.1 with h_eq | h
        · rw [h_eq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c h)
      · intro c' hc'
        rcases List.mem_cons.mp hc' with h_eq | hc'
        · rw [h_eq]; exact ih.2.1 best List.mem_cons_self
        · rcases List.mem_cons.mp hc' with h_eq | hc'
          · rw [h_eq]; exact hres_le.trans hM
          · exact ih.2.1 c' (List.mem_cons_of_mem best hc')
      · intro c' hc' hc'_lt
        rcases List.mem_cons.mp hc' with h_eq | hc'
        · rw [h_eq] at hc'_lt ⊢
          exact ih.2.2 best List.mem_cons_self hc'_lt
        · rcases List.mem_cons.mp hc' with h_eq | hc'
          · rw [h_eq] at hc'_lt ⊢
            have hne : (scanRowMin M r cs best (q + 2)).1 ≠ best := (hbc_lt.trans hc'_lt).ne'
            exact (hres_lt hne).trans_le hM
          · exact ih.2.2 c' (List.mem_cons_of_mem best hc') hc'_lt
    · have hMlt : M r c < M r best := lt_of_not_ge hM
      have ih := scanRowMin_isLeftmostRowMin M r cs c (q + 2) hpw_rest
      obtain ⟨hres_le, _⟩ := scanRowMin_le_best M r cs c (q + 2)
      refine ⟨List.mem_cons_of_mem best ih.1, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hres_le.trans hMlt.le
        · exact ih.2.1 c' hc'
      · intro c' hc' hc'_lt
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hres_le.trans_lt hMlt
        · exact ih.2.2 c' hc' hc'_lt

/-- Bracketed column range `[lo, hi]` from a column list `cols`. -/
@[expose] def colsBetween [LE κ] [DecidableLE κ] (lo hi : κ) (cols : List κ) : List κ :=
  cols.filter fun c ↦ decide (lo ≤ c ∧ c ≤ hi)

@[simp]
theorem mem_colsBetween_iff [LE κ] [DecidableLE κ] {lo hi c : κ} {cols : List κ} :
    c ∈ colsBetween lo hi cols ↔ c ∈ cols ∧ lo ≤ c ∧ c ≤ hi := by
  simp [colsBetween]

/-- Filtering columns to `[lo, hi]` preserves any `List.Pairwise` relation. -/
theorem colsBetween_pairwise [LE κ] [DecidableLE κ] {r : κ → κ → Prop} {lo hi : κ}
    {cols : List κ} (hcols : cols.Pairwise r) : (colsBetween lo hi cols).Pairwise r :=
  hcols.filter _

/-- Every column in `colsBetween lo hi cols` belongs to `cols`. -/
theorem colsBetween_subset [LE κ] [DecidableLE κ] (lo hi : κ) (cols : List κ) :
    colsBetween lo hi cols ⊆ cols :=
  fun _ hc ↦ (mem_colsBetween_iff.mp hc).1

/-- Counting bound used to prove linear interpolation cost in SMAWK. -/
theorem colsBetween_length_pred_add_ge_le [LinearOrder κ] :
    ∀ (cols : List κ) {lo hi : κ}, cols.Pairwise (· < ·) → lo ≤ hi → hi ∈ cols →
      (colsBetween lo hi cols).length - 1 +
        (cols.filter fun c ↦ decide (hi ≤ c)).length ≤
      (cols.filter fun c ↦ decide (lo ≤ c)).length
  | [], _, _, _, _, hmem => by simp at hmem
  | x :: xs, lo, hi, hpw, hlh, hmem => by
    have hpw_xs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hx_not_mem : x ∉ xs := fun hx ↦ (List.pairwise_cons.mp hpw).1 x hx |>.ne rfl
    rcases List.mem_cons.mp hmem with h_eq | hmem_xs
    · have hx_eq : x = hi := h_eq.symm
      subst hx_eq
      have hx_lt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
      have hbet : colsBetween lo x (x :: xs) = [x] := by
        simp only [colsBetween, List.filter_cons, decide_eq_true_eq]
        have hxs_emp : xs.filter (fun c ↦ decide (lo ≤ c ∧ c ≤ x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp [(hx_lt y hy).not_ge]
        rw [hxs_emp]
        simp [hlh]
      have hhi : (x :: xs).filter (fun c ↦ decide (x ≤ c)) =
          x :: xs.filter (fun c ↦ decide (x ≤ c)) := by
        simp
      have hlo : (x :: xs).filter (fun c ↦ decide (lo ≤ c)) =
          x :: xs.filter (fun c ↦ decide (lo ≤ c)) := by
        simp [hlh]
      have hsub_len : ∀ zs : List κ, (zs.filter (fun c ↦ decide (x ≤ c))).length ≤
          (zs.filter (fun c ↦ decide (lo ≤ c))).length := by
        intro zs
        induction zs with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.filter_cons]
          split_ifs with h1 h2
          · simp only [List.length_cons]
            exact Nat.succ_le_succ ihy
          · exact False.elim (h2 (decide_eq_true (hlh.trans (decide_eq_true_eq.mp h1))))
          · simp only [List.length_cons]
            exact Nat.le_trans ihy (Nat.le_succ _)
          · exact ihy
      have hsub_xs := hsub_len xs
      rw [hbet, hhi, hlo]
      simp only [List.length_cons, List.length_nil]
      omega
    · have ih := colsBetween_length_pred_add_ge_le xs hpw_xs hlh hmem_xs
      simp only [colsBetween, List.filter_cons, decide_eq_true_eq] at ih ⊢
      by_cases hxlo : lo ≤ x <;> by_cases hxhi : x ≤ hi <;> by_cases hhi_x : hi ≤ x
      · have heq : x = hi := le_antisymm hxhi hhi_x
        exact False.elim (hx_not_mem (heq ▸ hmem_xs))
      · simp only [hxlo, hxhi, hhi_x, and_self, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · simp only [hxlo, hxhi, hhi_x, and_false, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · simp only [hxlo, hxhi, hhi_x, and_false, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · exact False.elim (hxlo (hlh.trans hhi_x))
      · simp only [hxlo, hxhi, hhi_x, false_and, ↓reduceIte] at ih ⊢
        exact ih
      · exact False.elim (hxlo (hlh.trans hhi_x))
      · simp only [hxlo, hxhi, hhi_x, false_and, ↓reduceIte] at ih ⊢
        exact ih

end ScanAndFilter

section SmawkReduceProof

variable {ι κ α : Type*}

/-- Single-step SMAWK stack pruning loop. -/
@[expose] def smawkReduceAux [LE α] [DecidableLE α] (M : Matrix ι κ α) (rows : List ι) :
    List κ → List κ → ℕ → List κ × ℕ
  | stack, [], q => (stack.reverse, q)
  | [], c :: cs, q =>
    if 0 < rows.length then
      smawkReduceAux M rows [c] cs q
    else
      ([], q)
  | s :: ss, c :: cs, q =>
    let k := (s :: ss).length
    if hk : k - 1 < rows.length then
      let r := rows[k - 1]
      if M r s ≤ M r c then
        if k < rows.length then
          smawkReduceAux M rows (c :: s :: ss) cs (q + 2)
        else
          smawkReduceAux M rows (s :: ss) cs (q + 2)
      else
        smawkReduceAux M rows ss (c :: cs) (q + 2)
    else
      ((s :: ss).reverse, q)
termination_by stack rem _ => (rem.length, stack.length)

/-- SMAWK column reduction: prunes a list `cols` of columns to a sublist of length at most
`rows.length` preserving all leftmost row minima of `rows` when `M` is totally monotone and
`rows`, `cols` are strictly increasing. Returns `(cols', queries)`. -/
@[expose] def smawkReduce [LE α] [DecidableLE α] (M : Matrix ι κ α) (rows : List ι)
    (cols : List κ) : List κ × ℕ :=
  smawkReduceAux M rows [] cols 0

theorem smawkReduce_def [LE α] [DecidableLE α] (M : Matrix ι κ α) (rows : List ι)
    (cols : List κ) :
    smawkReduce M rows cols = smawkReduceAux M rows [] cols 0 :=
  rfl

private def StackValid [LT κ] [LE α] (M : Matrix ι κ α) (rows : List ι) (stack : List κ) :
    Prop :=
  stack.length ≤ rows.length ∧
    stack.reverse.Pairwise (· < ·) ∧
    ∀ (j : ℕ) (hj1 : j + 1 < stack.length) (hj : j < rows.length),
      M rows[j] (stack.reverse[j]'(by rw [List.length_reverse]; omega)) ≤
        M rows[j] (stack.reverse[j + 1]'(by rw [List.length_reverse]; omega))

private lemma stackValid_nil [LT κ] [LE α] (M : Matrix ι κ α) (rows : List ι) :
    StackValid M rows [] :=
  ⟨Nat.zero_le _, List.Pairwise.nil, fun _ h _ ↦ False.elim (Nat.not_lt_zero _ h)⟩

private lemma stackValid_singleton [LT κ] [LE α] (M : Matrix ι κ α) {rows : List ι}
    (hrows : 0 < rows.length) (c : κ) : StackValid M rows [c] :=
  ⟨hrows, List.pairwise_singleton _ _, fun _ h _ ↦ False.elim (by simp at h)⟩

private lemma stackValid_pop [LT κ] [LE α] {M : Matrix ι κ α} {rows : List ι}
    {s : κ} {ss : List κ} (hval : StackValid M rows (s :: ss)) :
    StackValid M rows ss := by
  have hlen : ss.length ≤ rows.length := (Nat.le_succ _).trans hval.1
  have hpw_app : (ss.reverse ++ [s]).Pairwise (· < ·) := by simpa [List.reverse_cons] using hval.2.1
  have hpw : ss.reverse.Pairwise (· < ·) := (List.pairwise_append.mp hpw_app).1
  refine ⟨hlen, hpw, fun j hj1 hj ↦ ?_⟩
  have hj1' : j + 1 < (s :: ss).length := by simp only [List.length_cons]; omega
  have h0 := hval.2.2 j hj1' hj
  have hget0 : ∀ (p1 : j < (s :: ss).reverse.length) (p2 : j < ss.reverse.length),
      (s :: ss).reverse[j]'p1 = ss.reverse[j]'p2 := fun _ p2 ↦ by
    simp only [List.reverse_cons]
    exact List.getElem_append_left p2
  have hget1 : ∀ (p1 : j + 1 < (s :: ss).reverse.length) (p2 : j + 1 < ss.reverse.length),
      (s :: ss).reverse[j + 1]'p1 = ss.reverse[j + 1]'p2 := fun _ p2 ↦ by
    simp only [List.reverse_cons]
    exact List.getElem_append_left p2
  rw [← hget0 (by rw [List.length_reverse]; simp only [List.length_cons]; omega) _,
      ← hget1 (by rw [List.length_reverse]; simp only [List.length_cons]; omega) _]
  exact h0

private lemma getElem_reverse_cons_left {α : Type*} (x : α) (xs : List α) {j : ℕ}
    (hj : j < xs.reverse.length) (p : j < (x :: xs).reverse.length) :
    ((x :: xs).reverse)[j]'p = xs.reverse[j]'hj := by
  generalize hrev : (x :: xs).reverse = l at p ⊢
  have h : l = xs.reverse ++ [x] := hrev.symm.trans List.reverse_cons
  subst h
  exact List.getElem_append_left hj

private lemma stackValid_push [LinearOrder κ] [LE α] {M : Matrix ι κ α}
    {rows : List ι} {s : κ} {ss : List κ} {c : κ}
    (hval : StackValid M rows (s :: ss))
    (hk : (s :: ss).length < rows.length)
    (hsc : s < c)
    (hM : M rows[(s :: ss).length - 1] s ≤ M rows[(s :: ss).length - 1] c) :
    StackValid M rows (c :: s :: ss) := by
  have hlen : (c :: s :: ss).length ≤ rows.length := by simp only [List.length_cons] at hk ⊢; omega
  have hpw : (c :: s :: ss).reverse.Pairwise (· < ·) := by
    rw [List.reverse_cons, List.pairwise_append]
    refine ⟨hval.2.1, List.pairwise_singleton _ _, fun x hx _ hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hpw_ss : (ss.reverse ++ [s]).Pairwise (· < ·) := by simpa using hval.2.1
      have hxs : x < s := (List.pairwise_append.mp hpw_ss).2.2 x hx s List.mem_cons_self
      exact hxs.trans hsc
    · exact hsc
  refine ⟨hlen, hpw, fun j hj1 hj ↦ ?_⟩
  by_cases hjlast : j + 1 = ss.length + 1
  · have hj_eq : j = ss.length := by omega
    subst hj_eq
    have hidx0 : ∀ (p : ss.length < (c :: s :: ss).reverse.length),
        ((c :: s :: ss).reverse)[ss.length]'p = s := fun _ ↦ by
      simp [List.reverse_cons]
    have hidx1 : ∀ (p : ss.length + 1 < (c :: s :: ss).reverse.length),
        ((c :: s :: ss).reverse)[ss.length + 1]'p = c := fun _ ↦ by
      simp [List.reverse_cons]
    rw [hidx0 _, hidx1 _]
    simpa [List.length_cons] using hM
  · have hj1'' : j + 1 < (s :: ss).length := by simp only [List.length_cons] at hj1 ⊢; omega
    have hj_lt : j < (s :: ss).reverse.length := by rw [List.length_reverse]; omega
    have hj1_lt : j + 1 < (s :: ss).reverse.length := by rw [List.length_reverse]; omega
    rw [getElem_reverse_cons_left c (s :: ss) hj_lt _,
        getElem_reverse_cons_left c (s :: ss) hj1_lt _]
    exact hval.2.2 j hj1'' hj

private lemma stackValid_prev_le [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {rows : List ι}
    (hrows : rows.Pairwise (· < ·)) {s s' : κ} {ss' : List κ}
    (hval : StackValid M rows (s :: s' :: ss')) :
    s' < s ∧ ∀ (i : ℕ) (hi : i < rows.length),
      i ≤ (s :: s' :: ss').length - 2 → M rows[i] s' ≤ M rows[i] s := by
  have hlen := hval.1
  have hs'_lt_s : s' < s := by
    have hpw := hval.2.1
    rw [List.reverse_cons, List.reverse_cons, List.pairwise_append] at hpw
    exact hpw.2.2 s' (by simp) s (by simp)
  refine ⟨hs'_lt_s, fun i hi hi_le ↦ ?_⟩
  have hlen' : ss'.length < rows.length := by simp only [List.length_cons] at hlen; omega
  have h_adj := hval.2.2 ss'.length (by simp) hlen'
  have hidx0 : ∀ (p : ss'.length < (s :: s' :: ss').reverse.length),
      ((s :: s' :: ss').reverse)[ss'.length]'p = s' := fun _ ↦ by
    simp [List.reverse_cons, List.getElem_append_right]
  have hidx1 : ∀ (p : ss'.length + 1 < (s :: s' :: ss').reverse.length),
      ((s :: s' :: ss').reverse)[ss'.length + 1]'p = s := fun _ ↦ by
    simp [List.reverse_cons, List.getElem_append_right]
  rw [hidx0 _, hidx1 _] at h_adj
  have hi_le' : i ≤ ss'.length := by simp only [List.length_cons] at hi_le; omega
  rcases Nat.eq_or_lt_of_le hi_le' with rfl | hilt
  · exact h_adj
  · have hrow_lt : rows[i] < rows[ss'.length] :=
      (List.pairwise_iff_getElem.mp hrows) i ss'.length hi hlen' hilt
    exact hM hrow_lt hs'_lt_s h_adj

private lemma pairwise_cons_tail_drop {l₁ l₂ : List κ} {x : κ} [LT κ]
    (h : (l₁ ++ x :: l₂).Pairwise (· < ·)) :
    (l₁ ++ l₂).Pairwise (· < ·) := by
  have hsub : List.Sublist (l₁ ++ l₂) (l₁ ++ x :: l₂) :=
    List.Sublist.append (List.Sublist.refl l₁) (List.Sublist.cons x (List.Sublist.refl l₂))
  exact h.sublist hsub

private lemma pairwise_rev_drop_top {s : κ} {ss rem : List κ} [LT κ]
    (h : ((s :: ss).reverse ++ rem).Pairwise (· < ·)) :
    (ss.reverse ++ rem).Pairwise (· < ·) := by
  rw [List.reverse_cons, List.append_assoc] at h
  exact pairwise_cons_tail_drop (l₁ := ss.reverse) (l₂ := rem) (x := s) h

private lemma pairwise_rev_cons_head_lt [LT κ] {s c : κ} {ss cs : List κ}
    (h : ((s :: ss).reverse ++ c :: cs).Pairwise (· < ·)) : s < c := by
  rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
  have hpw := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
  exact hpw c List.mem_cons_self

private lemma smawkReduceAux_spec [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M)
    {rows : List ι} (hrows : rows.Pairwise (· < ·)) (hrows_ne : 0 < rows.length)
    (origCols : List κ) (horig_ne : origCols ≠ []) :
    ∀ (rem stack : List κ) (q : ℕ),
      StackValid M rows stack →
      (stack.reverse ++ rem).Pairwise (· < ·) →
      (stack.reverse ++ rem) ⊆ origCols →
      (∀ r ∈ rows, ∀ c, IsLeftmostRowMin M r origCols c → c ∈ stack.reverse ++ rem) →
      let (out, q') := smawkReduceAux M rows stack rem q
      out ≠ [] ∧
      out.length ≤ rows.length ∧
      out.Pairwise (· < ·) ∧
      out ⊆ origCols ∧
      (∀ r ∈ rows, ∀ c, IsLeftmostRowMin M r origCols c → c ∈ out) ∧
      q' ≤ q + 2 * (2 * rem.length + stack.length)
  | [], stack, q, hval, hpw, hsub, hpres => by
    simp only [smawkReduceAux, List.append_nil] at hpw hsub hpres ⊢
    have hne : stack.reverse ≠ [] := by
      intro hnil
      have hr0 : rows[0] ∈ rows := List.getElem_mem hrows_ne
      obtain ⟨c, hc⟩ := exists_isLeftmostRowMin M rows[0] horig_ne
      have hmem := hpres rows[0] hr0 c hc
      rw [hnil] at hmem
      simp at hmem
    refine ⟨hne, by simpa using hval.1, hpw, hsub, hpres, Nat.le_add_right _ _⟩
  | c :: cs, [], q, _, hpw, hsub, hpres => by
    have hrew : ([c].reverse ++ cs) = [].reverse ++ c :: cs := by simp
    simp only [smawkReduceAux, hrows_ne, ↓reduceIte]
    have ih := smawkReduceAux_spec hM hrows hrows_ne origCols horig_ne cs [c] q
      (stackValid_singleton M hrows_ne c) (hrew ▸ hpw) (hrew ▸ hsub) (hrew ▸ hpres)
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    simp only [List.length_cons, List.length_nil] at h6 ⊢
    omega
  | c :: cs, s :: ss, q, hval, hpw, hsub, hpres => by
    have hk_le : (s :: ss).length ≤ rows.length := hval.1
    have hk_pred : (s :: ss).length - 1 < rows.length := by simp only [List.length_cons] at *; omega
    have hsc : s < c := pairwise_rev_cons_head_lt hpw
    have hs_orig : s ∈ origCols := hsub (by simp [List.reverse_cons])
    have hc_orig : c ∈ origCols := hsub (by simp)
    unfold smawkReduceAux
    simp only [hk_pred, ↓reduceDIte]
    split_ifs with hM_le hk_lt
    · -- Push `c` onto stack
      have hval' := stackValid_push hval hk_lt hsc hM_le
      have hrew : (c :: s :: ss).reverse ++ cs = (s :: ss).reverse ++ c :: cs := by
        simp [List.reverse_cons, List.append_assoc]
      have ih := smawkReduceAux_spec hM hrows hrows_ne origCols horig_ne cs (c :: s :: ss) (q + 2)
        hval' (hrew ▸ hpw) (hrew ▸ hsub) (hrew ▸ hpres)
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      simp only [List.length_cons] at h6 ⊢
      omega
    · -- Discard `c` (`stack.length = rows.length`)
      have hk_eq : (s :: ss).length = rows.length := Nat.le_antisymm hk_le (not_lt.mp hk_lt)
      have hpw' : ((s :: ss).reverse ++ cs).Pairwise (· < ·) := by
        have hpw_app : ((s :: ss).reverse ++ c :: cs).Pairwise (· < ·) := hpw
        exact pairwise_cons_tail_drop (l₁ := (s :: ss).reverse) (l₂ := cs) (x := c) hpw_app
      have hsub' : ((s :: ss).reverse ++ cs) ⊆ origCols :=
        fun x hx ↦ hsub (by
          simp only [List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (List.mem_cons_of_mem c hx))
      have hpres' : ∀ r ∈ rows, ∀ c', IsLeftmostRowMin M r origCols c' →
          c' ∈ (s :: ss).reverse ++ cs := by
        intro r hr c' hc'
        have hmem := hpres r hr c' hc'
        simp only [List.mem_append, List.mem_cons] at hmem ⊢
        rcases hmem with hmem | hmem
        · exact Or.inl hmem
        · rcases hmem with rfl | hmem
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
            have hlast_lt : rows.length - 1 < rows.length := by omega
            have hlast_le : M rows[rows.length - 1] s ≤ M rows[rows.length - 1] c' := by
              simpa [hk_eq] using hM_le
            have hM_le_i : M rows[i] s ≤ M rows[i] c' := by
              rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hilt
              · simpa [heq] using hlast_le
              · have hrow_lt : rows[i] < rows[rows.length - 1] :=
                  (List.pairwise_iff_getElem.mp hrows) i (rows.length - 1) hi hlast_lt hilt
                exact hM hrow_lt hsc hlast_le
            have hc'_lt : M rows[i] c' < M rows[i] s := hc'.2.2 s hs_orig hsc
            exact False.elim (hc'_lt.not_ge hM_le_i)
          · exact Or.inr hmem
      have ih := smawkReduceAux_spec hM hrows hrows_ne origCols horig_ne cs (s :: ss) (q + 2)
        hval hpw' hsub' hpres'
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      simp only [List.length_cons] at h6 ⊢
      omega
    · -- Pop `s` from stack
      have hc_lt_s : M rows[(s :: ss).length - 1] c < M rows[(s :: ss).length - 1] s :=
        lt_of_not_ge hM_le
      have hval' := stackValid_pop hval
      have hpw' := pairwise_rev_drop_top hpw
      have hsub' : (ss.reverse ++ c :: cs) ⊆ origCols :=
        fun x hx ↦ hsub (by
          simp only [List.mem_append, List.reverse_cons] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr hx)
      have hpres' : ∀ r ∈ rows, ∀ c', IsLeftmostRowMin M r origCols c' →
          c' ∈ ss.reverse ++ c :: cs := by
        intro r hr c' hc'
        have hmem := hpres r hr c' hc'
        simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hmem ⊢
        rcases hmem with (hmem | hEq) | hmem
        · exact Or.inl hmem
        · rw [hEq] at hc'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
          by_cases hi_ge : (s :: ss).length - 1 ≤ i
          · have hlt_row : M rows[i] c < M rows[i] s := by
              rcases Nat.eq_or_lt_of_le hi_ge with heq | hilt
              · have hrow_eq : rows[i] = rows[(s :: ss).length - 1] := by
                  congr 1
                  exact heq.symm
                rw [hrow_eq]
                exact hc_lt_s
              · have hrow_lt : rows[(s :: ss).length - 1] < rows[i] :=
                  (List.pairwise_iff_getElem.mp hrows) ((s :: ss).length - 1) i hk_pred hi hilt
                exact hM.lt_of_lt hrow_lt hsc hc_lt_s
            exact False.elim (hlt_row.not_ge (hc'.2.1 c hc_orig))
          · have hi_lt : i < (s :: ss).length - 1 := lt_of_not_ge hi_ge
            cases hss : ss with
            | nil =>
              rw [hss] at hi_lt
              simp at hi_lt
            | cons s' ss' =>
              rw [hss] at hval hsub
              obtain ⟨hs'_lt, hprev⟩ := stackValid_prev_le hM hrows hval
              have hi_le' : i ≤ (s :: s' :: ss').length - 2 := by
                rw [hss] at hi_lt
                simp only [List.length_cons] at hi_lt ⊢
                omega
              have hM_le' := hprev i hi hi_le'
              have hs'_orig : s' ∈ origCols := hsub (by simp [List.reverse_cons])
              have hlt' : M rows[i] s < M rows[i] s' := hc'.2.2 s' hs'_orig hs'_lt
              exact False.elim (hlt'.not_ge hM_le')
        · exact Or.inr hmem
      have ih := smawkReduceAux_spec hM hrows hrows_ne origCols horig_ne (c :: cs) ss (q + 2)
        hval' hpw' hsub' hpres'
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      simp only [List.length_cons] at h6 ⊢
      omega
termination_by rem stack _ => (rem.length, stack.length)

/-- **Correctness and size bound for `smawkReduce`**: for a totally monotone matrix `M` and
strictly increasing nonempty lists `rows`, `cols`, the reduced list `out` is nonempty, strictly
increasing, a subset of `cols` of length at most `rows.length`, preserves every leftmost row
minimum of `rows`, and uses at most `4 * cols.length` matrix-entry reads. -/
theorem smawkReduce_spec [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {rows : List ι} {cols : List κ}
    (hrows : rows.Pairwise (· < ·)) (hrows_ne : rows ≠ [])
    (hcols : cols.Pairwise (· < ·)) (hcols_ne : cols ≠ []) :
    let (out, q) := smawkReduce M rows cols
    out ≠ [] ∧
    out.length ≤ rows.length ∧
    out.Pairwise (· < ·) ∧
    out ⊆ cols ∧
    (∀ r ∈ rows, ∀ c, IsLeftmostRowMin M r cols c → c ∈ out) ∧
    q ≤ 4 * cols.length := by
  have hlen : 0 < rows.length := List.length_pos_iff_ne_nil.mpr hrows_ne
  have hspec := smawkReduceAux_spec hM hrows hlen cols hcols_ne cols [] 0 (stackValid_nil M rows)
    (by simpa using hcols) (by simp) (fun _ _ _ hc ↦ hc.1)
  rcases hspec with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  simp only [List.length_nil, add_zero] at h6
  omega

end SmawkReduceProof

section SmawkMain

variable {ι κ α : Type*}

/-- Odd-row interpolation step given even-row solutions `evenMins` for `evenSublist rows`. -/
@[expose] def smawkInterpolate [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (cols : List κ) :
    List ι → List κ → ℕ → List κ × ℕ
  | [], _, q => ([], q)
  | [_], m0 :: _, q => ([m0], q)
  | _ :: r1 :: [], m0 :: _, q =>
    match cols with
    | [] => ([m0], q)
    | c0 :: cs =>
      let sub := colsBetween m0 ((c0 :: cs).getLast (List.cons_ne_nil c0 cs)) (c0 :: cs)
      match sub with
      | [] => ([m0, m0], q)
      | s0 :: ss =>
        let (m1, q') := scanRowMin M r1 ss s0 q
        ([m0, m1], q')
  | _ :: r1 :: r2 :: rs, m0 :: m1 :: ms, q =>
    let sub := colsBetween m0 m1 cols
    let (res1, q1) :=
      match sub with
      | [] => (m0, q)
      | s0 :: ss => scanRowMin M r1 ss s0 q
    let (tail, q2) := smawkInterpolate M cols (r2 :: rs) (m1 :: ms) q1
    (m0 :: res1 :: tail, q2)
  | _ :: _ :: _ :: _, [m0], q => ([m0], q)
  | _, [], q => ([], q)

/-- Full **SMAWK algorithm** returning `(minCols, queries)` for row list `rows` and column list
`cols` of a matrix `M`. -/
@[expose] def smawk [LE κ] [DecidableLE κ] [LE α] [DecidableLE α] (M : Matrix ι κ α) :
    List ι → List κ → List κ × ℕ
  | [], _ => ([], 0)
  | _, [] => ([], 0)
  | [r], c0 :: cs =>
    let (m, q) := scanRowMin M r cs c0 0
    ([m], q)
  | r0 :: r1 :: rs, cols =>
    let rows := r0 :: r1 :: rs
    let (redCols, q1) := smawkReduce M rows cols
    let (evenMins, q2) := smawk M (evenSublist rows) redCols
    let (allMins, q3) := smawkInterpolate M redCols rows evenMins (q1 + q2)
    (allMins, q3)
termination_by rows _ => rows.length
decreasing_by
  exact evenSublist_length_lt rs

/-- Row-minima list returned by `smawk`. -/
@[expose] def smawkRowMinima [LE κ] [DecidableLE κ] [LE α] [DecidableLE α] (M : Matrix ι κ α)
    (rows : List ι) (cols : List κ) : List κ :=
  (smawk M rows cols).1

theorem smawkRowMinima_def [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (rows : List ι) (cols : List κ) :
    smawkRowMinima M rows cols = (smawk M rows cols).1 :=
  rfl

/-- Matrix-entry read count reported by `smawk`. -/
@[expose] def smawkQueries [LE κ] [DecidableLE κ] [LE α] [DecidableLE α] (M : Matrix ι κ α)
    (rows : List ι) (cols : List κ) : ℕ :=
  (smawk M rows cols).2

theorem smawkQueries_def [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (rows : List ι) (cols : List κ) :
    smawkQueries M rows cols = (smawk M rows cols).2 :=
  rfl

private lemma pairwise_le_getLast [LinearOrder κ] :
    ∀ (l : List κ) (hne : l ≠ []) (c : κ), l.Pairwise (· < ·) → c ∈ l → c ≤ l.getLast hne
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, c, _, hc => by simp only [List.mem_singleton] at hc; subst hc; simp
  | x :: y :: xs, hne, c, hpw, hc => by
    have hpw_rest : (y :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hlast_eq : (x :: y :: xs).getLast hne =
        (y :: xs).getLast (List.cons_ne_nil y xs) := rfl
    rw [hlast_eq]
    rcases List.mem_cons.mp hc with rfl | hc_rest
    · have hmem_last : (y :: xs).getLast (List.cons_ne_nil y xs) ∈ y :: xs :=
        List.getLast_mem (List.cons_ne_nil y xs)
      exact ((List.pairwise_cons.mp hpw).1 _ hmem_last).le
    · exact pairwise_le_getLast (y :: xs) (List.cons_ne_nil y xs) c hpw_rest hc_rest

private lemma smawkInterpolate_correct [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M)
    {cols : List κ} (hcols : cols.Pairwise (· < ·)) (hcols_ne : cols ≠ []) :
    ∀ (rows : List ι) (evenMins : List κ) (q : ℕ),
      rows.Pairwise (· < ·) →
      (hlen : evenMins.length = (evenSublist rows).length) →
      (∀ (k : ℕ) (hk : k < (evenSublist rows).length),
        IsLeftmostRowMin M ((evenSublist rows)[k]) cols (evenMins[k]'(hlen ▸ hk))) →
      (smawkInterpolate M cols rows evenMins q).1.length = rows.length ∧
      (∀ (i : ℕ) (hi : i < rows.length),
        ∃ hio : i < (smawkInterpolate M cols rows evenMins q).1.length,
          IsLeftmostRowMin M rows[i] cols ((smawkInterpolate M cols rows evenMins q).1[i]'hio)) ∧
      (evenMins = [] → (smawkInterpolate M cols rows evenMins q).2 ≤ q) ∧
      (∀ m0 ms, evenMins = m0 :: ms →
        (smawkInterpolate M cols rows evenMins q).2 ≤
          q + 2 * (cols.filter fun c ↦ decide (m0 ≤ c)).length)
  | [], evenMins, q, _, _, _ => by
    simp only [smawkInterpolate, List.length_nil]
    exact ⟨trivial, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), fun _ ↦ le_rfl,
      fun _ _ _ ↦ Nat.le_add_right _ _⟩
  | [r0], evenMins, q, _, hlen, heven => by
    cases evenMins with
    | nil => simp at hlen
    | cons m0 ms =>
      have hm0 := heven 0 (by simp)
      cases ms with
      | nil =>
        simp only [smawkInterpolate, List.length_singleton]
        refine ⟨trivial, fun i hi ↦ ?_, fun h ↦ by simp at h, fun m0' _ hm ↦ ?_⟩
        · have hi0 : i = 0 := by omega
          subst hi0
          exact ⟨by simp, hm0⟩
        · rcases List.cons.inj hm with ⟨rfl, _⟩
          exact Nat.le_add_right _ _
      | cons _ _ => simp at hlen
  | r0 :: r1 :: [], evenMins, q, hrows, hlen, heven => by
    cases evenMins with
    | nil => simp at hlen
    | cons m0 ms =>
      cases ms with
      | nil =>
        have hm0 : IsLeftmostRowMin M r0 cols m0 := heven 0 (by simp)
        have hr01 : r0 < r1 := (List.pairwise_cons.mp hrows).1 r1 List.mem_cons_self
        obtain ⟨c1, hc1⟩ := exists_isLeftmostRowMin M r1 hcols_ne
        have hm0_le_c1 : m0 ≤ c1 := hM.leftmost_rowMin_mono hr01 hm0 hc1
        cases hcols_eq : cols with
        | nil => exact False.elim (hcols_ne hcols_eq)
        | cons c0 cs =>
          have hpw' : (c0 :: cs).Pairwise (· < ·) := hcols_eq ▸ hcols
          let last := (c0 :: cs).getLast (List.cons_ne_nil c0 cs)
          have hc1_le_last : c1 ≤ last :=
            pairwise_le_getLast (c0 :: cs) (List.cons_ne_nil c0 cs) c1 hpw' (hcols_eq ▸ hc1.1)
          have hm0_le_last : m0 ≤ last := hm0_le_c1.trans hc1_le_last
          let sub := colsBetween m0 last (c0 :: cs)
          have hc1_sub : c1 ∈ sub := mem_colsBetween_iff.mpr
            ⟨hcols_eq ▸ hc1.1, hm0_le_c1, hc1_le_last⟩
          have hm0_sub : m0 ∈ sub := mem_colsBetween_iff.mpr
            ⟨hcols_eq ▸ hm0.1, le_rfl, hm0_le_last⟩
          cases hsub_eq : sub with
          | nil =>
            rw [hsub_eq] at hm0_sub
            simp at hm0_sub
          | cons s0 ss =>
            have hsub_pw : (s0 :: ss).Pairwise (· < ·) := by
              rw [← hsub_eq]
              exact colsBetween_pairwise hpw'
            have hscan := scanRowMin_isLeftmostRowMin M r1 ss s0 q hsub_pw
            have hc1_sub' : IsLeftmostRowMin M r1 (s0 :: ss) c1 :=
              hc1.of_sublist (fun x hx ↦ by
                have hx' : x ∈ sub := by rw [hsub_eq]; exact hx
                exact hcols_eq ▸ colsBetween_subset m0 last (c0 :: cs) hx')
                (by rw [← hsub_eq]; exact hc1_sub)
            have hm1_eq : (scanRowMin M r1 ss s0 q).1 = c1 := hscan.eq hc1_sub'
            have hlen_sub : ss.length ≤ ((c0 :: cs).filter fun c ↦ decide (m0 ≤ c)).length := by
              have hlen_bet : sub.length ≤ ((c0 :: cs).filter fun c ↦ decide (m0 ≤ c)).length := by
                refine List.Nodup.length_le_of_subset (hsub_eq ▸ hsub_pw).nodup (fun x hx ↦ ?_)
                simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨(mem_colsBetween_iff.mp hx).1, (mem_colsBetween_iff.mp hx).2.1⟩
              rw [hsub_eq, List.length_cons] at hlen_bet
              omega
            have hsnd := scanRowMin_snd M r1 ss s0 q
            have hstep : smawkInterpolate M (c0 :: cs) [r0, r1] [m0] q =
                ([m0, (scanRowMin M r1 ss s0 q).1], (scanRowMin M r1 ss s0 q).2) := by
              conv_lhs => unfold smawkInterpolate
              dsimp only
              change (match sub with
                | [] => ([m0, m0], q)
                | s0 :: ss =>
                  let (m1, q') := scanRowMin M r1 ss s0 q
                  ([m0, m1], q')) = _
              rw [hsub_eq]
            rw [hstep]
            refine ⟨by simp, fun i hi ↦ ?_, fun h ↦ by simp at h, fun m0' _ hm ↦ ?_⟩
            · rcases i with _ | _ | _
              · exact ⟨by simp, hcols_eq ▸ hm0⟩
              · exact ⟨by simp, by simpa [hm1_eq, hcols_eq] using hc1⟩
              · exfalso
                simp only [List.length_cons, List.length_nil] at hi
                omega
            · rcases List.cons.inj hm with ⟨rfl, _⟩
              simp only [hsnd]
              omega
      | cons _ _ => simp at hlen
  | r0 :: r1 :: r2 :: rs, evenMins, q, hrows, hlen, heven => by
    cases evenMins with
    | nil => simp at hlen
    | cons m0 ms =>
      cases ms with
      | nil =>
        exfalso
        simp only [evenSublist_cons_cons, List.length_cons, List.length_nil] at hlen
        have : 0 < (evenSublist (r2 :: rs)).length :=
          List.length_pos_iff_ne_nil.mpr (evenSublist_ne_nil (List.cons_ne_nil r2 rs))
        omega
      | cons m1 ms =>
        have hpw_tail : (r2 :: rs).Pairwise (· < ·) :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hrows).2).2
        have hlen_tail : (m1 :: ms).length = (evenSublist (r2 :: rs)).length := by
          simpa using hlen
        have heven_tail : ∀ (k : ℕ) (hk : k < (evenSublist (r2 :: rs)).length),
            IsLeftmostRowMin M ((evenSublist (r2 :: rs))[k]) cols
              ((m1 :: ms)[k]'(hlen_tail ▸ hk)) := by
          intro k hk
          simpa using heven (k + 1) (by simpa using Nat.succ_lt_succ hk)
        have hr01 : r0 < r1 := (List.pairwise_cons.mp hrows).1 r1 List.mem_cons_self
        have hr12 : r1 < r2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hrows).2).1 r2
          List.mem_cons_self
        have hm0 : IsLeftmostRowMin M r0 cols m0 := heven 0 (by simp)
        have hm1 : IsLeftmostRowMin M r2 cols m1 := by
          have h0 := heven_tail 0 (List.length_pos_iff_ne_nil.mpr
            (evenSublist_ne_nil (List.cons_ne_nil r2 rs)))
          rw [evenSublist_head_eq] at h0
          exact h0
        obtain ⟨c1, hc1⟩ := exists_isLeftmostRowMin M r1 hcols_ne
        have hm0_le_c1 : m0 ≤ c1 := hM.leftmost_rowMin_mono hr01 hm0 hc1
        have hc1_le_m1 : c1 ≤ m1 := hM.leftmost_rowMin_mono hr12 hc1 hm1
        have hm0_le_m1 : m0 ≤ m1 := hm0_le_c1.trans hc1_le_m1
        let sub := colsBetween m0 m1 cols
        have hc1_sub : c1 ∈ sub := mem_colsBetween_iff.mpr ⟨hc1.1, hm0_le_c1, hc1_le_m1⟩
        have hm0_sub : m0 ∈ sub := mem_colsBetween_iff.mpr ⟨hm0.1, le_rfl, hm0_le_m1⟩
        cases hsub_eq : sub with
        | nil =>
          rw [hsub_eq] at hm0_sub
          simp at hm0_sub
        | cons s0 ss =>
          have hsub_pw : (s0 :: ss).Pairwise (· < ·) := by
            rw [← hsub_eq]
            exact colsBetween_pairwise hcols
          have hscan := scanRowMin_isLeftmostRowMin M r1 ss s0 q hsub_pw
          have hc1_sub' : IsLeftmostRowMin M r1 (s0 :: ss) c1 :=
            hc1.of_sublist (fun x hx ↦ by
              have hx' : x ∈ sub := by rw [hsub_eq]; exact hx
              exact colsBetween_subset m0 m1 cols hx')
              (by rw [← hsub_eq]; exact hc1_sub)
          have hres1_eq : (scanRowMin M r1 ss s0 q).1 = c1 := hscan.eq hc1_sub'
          have hq1_eq : (scanRowMin M r1 ss s0 q).2 = q + 2 * ss.length :=
            scanRowMin_snd M r1 ss s0 q
          have ih := smawkInterpolate_correct hM hcols hcols_ne (r2 :: rs) (m1 :: ms)
            (scanRowMin M r1 ss s0 q).2 hpw_tail hlen_tail heven_tail
          rcases ih with ⟨ih_len, ih_min, _, ih_q⟩
          have ih_q' := ih_q m1 ms rfl
          have hcnt := colsBetween_length_pred_add_ge_le cols hcols hm0_le_m1 hm1.1
          have hss_eq : ss.length = (colsBetween m0 m1 cols).length - 1 := by
            change ss.length = sub.length - 1
            rw [hsub_eq]
            simp
          have hstep : smawkInterpolate M cols (r0 :: r1 :: r2 :: rs) (m0 :: m1 :: ms) q =
              (m0 :: (scanRowMin M r1 ss s0 q).1 ::
                (smawkInterpolate M cols (r2 :: rs) (m1 :: ms) (scanRowMin M r1 ss s0 q).2).1,
               (smawkInterpolate M cols (r2 :: rs) (m1 :: ms) (scanRowMin M r1 ss s0 q).2).2) := by
            conv_lhs => unfold smawkInterpolate
            dsimp only
            change (let sub_1 := sub;
              let (res1, q1) := match sub_1 with
                | [] => (m0, q)
                | s0 :: ss => scanRowMin M r1 ss s0 q;
              let (tail, q2) := smawkInterpolate M cols (r2 :: rs) (m1 :: ms) q1;
              (m0 :: res1 :: tail, q2)) = _
            rw [hsub_eq]
          rw [hstep]
          refine ⟨by simp [ih_len], fun i hi ↦ ?_, fun h ↦ by simp at h, fun m0' _ hm ↦ ?_⟩
          · rcases i with _ | _ | j
            · exact ⟨by simp, hm0⟩
            · exact ⟨by simp, by simpa [hres1_eq] using hc1⟩
            · have hj_lt : j < (r2 :: rs).length := by
                simp only [List.length_cons] at hi ⊢
                omega
              obtain ⟨hjo, hjm⟩ := ih_min j hj_lt
              refine ⟨Nat.succ_lt_succ (Nat.succ_lt_succ hjo), ?_⟩
              simpa using hjm
          · rcases List.cons.inj hm with ⟨rfl, _⟩
            rw [hq1_eq] at ih_q' ⊢
            omega

private lemma smawk_correct_aux [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) :
    ∀ (rows : List ι) (cols : List κ),
      rows.Pairwise (· < ·) →
      cols.Pairwise (· < ·) →
      cols ≠ [] →
      (smawk M rows cols).1.length = rows.length ∧
      (∀ (i : ℕ) (hi : i < rows.length), ∃ hio : i < (smawk M rows cols).1.length,
        IsLeftmostRowMin M rows[i] cols ((smawk M rows cols).1[i]'hio)) ∧
      (smawk M rows cols).2 ≤ 4 * cols.length + 20 * rows.length
  | [], _, _, _, _ => by simp [smawk]
  | [r], [], _, _, hcols_ne => False.elim (hcols_ne rfl)
  | [r], c0 :: cs, _, hcols, _ => by
    have hscan := scanRowMin_isLeftmostRowMin M r cs c0 0 hcols
    have hsnd := scanRowMin_snd M r cs c0 0
    simp only [smawk, List.length_singleton]
    refine ⟨trivial, fun i hi ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨by simp, hscan⟩
    · simp only [hsnd, List.length_cons]
      omega
  | r0 :: r1 :: rs, [], _, _, hcols_ne => False.elim (hcols_ne rfl)
  | r0 :: r1 :: rs, c0 :: cs, hrows, hcols, _ => by
    let rows := r0 :: r1 :: rs
    let cols := c0 :: cs
    have hred := smawkReduce_spec hM hrows (List.cons_ne_nil r0 _) hcols (List.cons_ne_nil c0 _)
    rcases hred with ⟨hred_ne, hred_len, hred_pw, hred_sub, hred_pres, hred_q⟩
    let redRes := smawkReduce M rows cols
    let redCols := redRes.1
    let q1 := redRes.2
    have hred_ne' : redCols ≠ [] := hred_ne
    have hred_len' : redCols.length ≤ rows.length := hred_len
    have hred_pw' : redCols.Pairwise (· < ·) := hred_pw
    have hred_sub' : redCols ⊆ cols := hred_sub
    have hred_pres' : ∀ r ∈ rows, ∀ c, IsLeftmostRowMin M r cols c → c ∈ redCols := hred_pres
    have hred_q' : q1 ≤ 4 * cols.length := hred_q
    have heven_rows_pw : (evenSublist rows).Pairwise (· < ·) := evenSublist_pairwise hrows
    have ih := smawk_correct_aux hM (evenSublist rows) redCols heven_rows_pw hred_pw' hred_ne'
    rcases ih with ⟨ih_len, ih_min, ih_q⟩
    let evRes := smawk M (evenSublist rows) redCols
    let evenMins := evRes.1
    let q2 := evRes.2
    have ih_len' : evenMins.length = (evenSublist rows).length := ih_len
    have ih_q' : q2 ≤ 4 * redCols.length + 20 * (evenSublist rows).length := ih_q
    have hev_min : ∀ (k : ℕ) (hk : k < (evenSublist rows).length),
        IsLeftmostRowMin M ((evenSublist rows)[k]) redCols (evenMins[k]'(ih_len' ▸ hk)) := by
      intro k hk
      obtain ⟨_, hmk⟩ := ih_min k hk
      exact hmk
    have hinterp := smawkInterpolate_correct hM hred_pw' hred_ne' rows evenMins (q1 + q2)
      hrows ih_len' hev_min
    rcases hinterp with ⟨hi_len, hi_min, _, hi_q⟩
    let interpRes := smawkInterpolate M redCols rows evenMins (q1 + q2)
    have hinterp_orig : ∀ (i : ℕ) (hi : i < rows.length), ∃ hio : i < interpRes.1.length,
        IsLeftmostRowMin M rows[i] cols (interpRes.1[i]'hio) := by
      intro i hi
      obtain ⟨hio, hmin_red⟩ := hi_min i hi
      have hr_mem : rows[i] ∈ rows := List.getElem_mem hi
      obtain ⟨c_opt, hc_opt⟩ := exists_isLeftmostRowMin M rows[i] (List.cons_ne_nil c0 cs)
      have hc_opt_red : IsLeftmostRowMin M rows[i] redCols c_opt :=
        hc_opt.of_sublist hred_sub' (hred_pres' _ hr_mem _ hc_opt)
      have h_eq : interpRes.1[i]'hio = c_opt := hmin_red.eq hc_opt_red
      refine ⟨hio, ?_⟩
      rw [h_eq]
      exact hc_opt
    have hq_bound : interpRes.2 ≤ 4 * cols.length + 20 * rows.length := by
      have heven_len := evenSublist_length_eq rows
      have hrows_ge : 2 ≤ rows.length := by simp [rows]
      have hfilt_le : ∀ m0 : κ,
          (redCols.filter fun c ↦ decide (m0 ≤ c)).length ≤ redCols.length :=
        fun _ ↦ List.length_filter_le _ _
      cases h_ev : evenMins with
      | nil =>
        exfalso
        have h_ev_len : evenMins.length = 0 := by rw [h_ev]; simp
        have h_pos : 0 < (evenSublist rows).length :=
          List.length_pos_iff_ne_nil.mpr (evenSublist_ne_nil (List.cons_ne_nil r0 _))
        omega
      | cons m0 ms =>
        have hi_q' : interpRes.2 ≤ q1 + q2 + 2 * (redCols.filter fun c ↦ decide (m0 ≤ c)).length :=
          hi_q m0 ms h_ev
        have hf : (redCols.filter fun c ↦ decide (m0 ≤ c)).length ≤ rows.length :=
          (hfilt_le m0).trans hred_len'
        have h_cases : rows.length = 2 ∨ rows.length = 3 ∨ 4 ≤ rows.length := by omega
        rcases h_cases with h2 | h3 | h4
        · have hev1 : (evenSublist rows).length = 1 := by omega
          calc
            interpRes.2 ≤ q1 + q2 + 2 * (redCols.filter fun c ↦ decide (m0 ≤ c)).length := hi_q'
            _ ≤ 4 * cols.length + (4 * redCols.length + 20 * (evenSublist rows).length) +
                2 * rows.length := by omega
            _ ≤ 4 * cols.length + (4 * rows.length + 20 * 1) + 2 * rows.length := by
              rw [hev1]
              omega
            _ ≤ 4 * cols.length + 20 * rows.length := by omega
        · have hev2 : (evenSublist rows).length = 2 := by omega
          calc
            interpRes.2 ≤ q1 + q2 + 2 * (redCols.filter fun c ↦ decide (m0 ≤ c)).length := hi_q'
            _ ≤ 4 * cols.length + (4 * redCols.length + 20 * (evenSublist rows).length) +
                2 * rows.length := by omega
            _ ≤ 4 * cols.length + (4 * rows.length + 20 * 2) + 2 * rows.length := by
              rw [hev2]
              omega
            _ ≤ 4 * cols.length + 20 * rows.length := by omega
        · calc
            interpRes.2 ≤ q1 + q2 + 2 * (redCols.filter fun c ↦ decide (m0 ≤ c)).length := hi_q'
            _ ≤ 4 * cols.length + (4 * redCols.length + 20 * (evenSublist rows).length) +
                2 * rows.length := by omega
            _ ≤ 4 * cols.length + (4 * rows.length + 10 * (rows.length + 1)) +
                2 * rows.length := by omega
            _ ≤ 4 * cols.length + 20 * rows.length := by omega
    have hsm : smawk M (r0 :: r1 :: rs) (c0 :: cs) = interpRes := by
      unfold smawk
      rfl
    rw [hsm]
    exact ⟨hi_len, hinterp_orig, hq_bound⟩
termination_by rows _ => rows.length
decreasing_by
  exact evenSublist_length_lt rs

/-- Exact output length of `smawkRowMinima` when `cols ≠ []`. -/
theorem smawkRowMinima_length [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {rows : List ι} {cols : List κ}
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.Pairwise (· < ·)) (hcols_ne : cols ≠ []) :
    (smawkRowMinima M rows cols).length = rows.length :=
  (smawk_correct_aux hM rows cols hrows hcols hcols_ne).1

/-- **Correctness of SMAWK**: for any totally monotone matrix `M` and strictly increasing row
and nonempty column lists `rows`, `cols`, every entry `(smawkRowMinima M rows cols)[i]` is the
unique leftmost row minimum of `M` in row `rows[i]` over `cols`. -/
theorem smawkRowMinima_isLeftmostRowMin [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {rows : List ι}
    {cols : List κ} (hrows : rows.Pairwise (· < ·)) (hcols : cols.Pairwise (· < ·))
    (hcols_ne : cols ≠ []) (i : ℕ) (hi : i < rows.length) :
    have hio : i < (smawkRowMinima M rows cols).length := by
      rw [smawkRowMinima_length hM hrows hcols hcols_ne]; exact hi
    IsLeftmostRowMin M rows[i] cols (smawkRowMinima M rows cols)[i] := by
  obtain ⟨_, hmin⟩ := (smawk_correct_aux hM rows cols hrows hcols hcols_ne).2.1 i hi
  exact hmin

/-- **Linear query complexity of SMAWK**: on any `m × n` totally monotone matrix (given as
strictly increasing lists `rows` of length `m` and `cols` of length `n`), `smawk` performs at
most `4 * n + 20 * m` matrix-entry reads. -/
theorem smawkQueries_le [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {rows : List ι} {cols : List κ}
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.Pairwise (· < ·)) (hcols_ne : cols ≠ []) :
    smawkQueries M rows cols ≤ 4 * cols.length + 20 * rows.length :=
  (smawk_correct_aux hM rows cols hrows hcols hcols_ne).2.2

end SmawkMain

section QuadrangleDPBridge

variable {α : Type*}

/-- Canonical index range `[lo, ..., hi]` as a strictly increasing `List ℕ`. -/
@[expose] def natRangeList (lo hi : ℕ) : List ℕ :=
  List.range' lo (hi + 1 - lo)

/-- The range list `natRangeList lo hi` is strictly increasing. -/
theorem natRangeList_pairwise (lo hi : ℕ) : (natRangeList lo hi).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi_lt hj_lt hij
  simp only [natRangeList, List.getElem_range'_1]
  omega

@[simp]
theorem mem_natRangeList_iff {lo hi x : ℕ} :
    x ∈ natRangeList lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [natRangeList, List.mem_range'_1]
  omega

/-- Whenever `lo ≤ hi`, `natRangeList lo hi` is nonempty. -/
theorem natRangeList_ne_nil {lo hi : ℕ} (h : lo ≤ hi) : natRangeList lo hi ≠ [] := by
  intro hemp
  have hx : lo ∈ natRangeList lo hi := mem_natRangeList_iff.mpr ⟨le_rfl, h⟩
  rw [hemp] at hx
  simp at hx

/-- Exact length of `natRangeList lo hi`. -/
theorem natRangeList_length (lo hi : ℕ) :
    (natRangeList lo hi).length = hi + 1 - lo := by
  simp [natRangeList]

/-- Indexing formula for `natRangeList lo hi`. -/
theorem natRangeList_getElem {lo hi i : ℕ} (_ : i < (natRangeList lo hi).length) :
    (natRangeList lo hi)[i] = lo + i := by
  simp [natRangeList]

/-- **1D Quadrangle Dynamic Programming via SMAWK**: for any cost `w : ℕ → ℕ → α` satisfying the
quadrangle inequality, previous row values `dp : ℕ → α`, and bounds `kMin ≤ d`, running `smawk`
once on `dpMatrix dp w kMin` over rows `natRangeList kMin d` and columns `natRangeList kMin d`
yields for every `j ∈ [kMin, d]` an index `kStar` satisfying `kMin ≤ kStar ≤ j` that minimizes
`dp k + w k j` over all `k ∈ Finset.Icc kMin j`. -/
theorem quadrangle_dp_step_eq_smawk [LinearOrder α] [AddCommMonoid α]
    [IsOrderedCancelAddMonoid α] {w : ℕ → ℕ → α} (hw : IsQuadrangle w)
    (dp : ℕ → α) {kMin d : ℕ} (hkd : kMin ≤ d) :
    let rows := natRangeList kMin d
    let M := dpMatrix dp w kMin
    let mins := smawkRowMinima M rows rows
    ∀ (j : ℕ) (hj1 : kMin ≤ j) (hj2 : j ≤ d),
      have hidx : j - kMin < mins.length := by
        rw [smawkRowMinima_length (hw.isTotallyMonotoneMin_dpMatrix dp kMin)
          (natRangeList_pairwise kMin d) (natRangeList_pairwise kMin d)
          (natRangeList_ne_nil hkd), natRangeList_length]
        omega
      let kStar := mins[j - kMin]
      (kMin ≤ kStar ∧ kStar ≤ j) ∧
      (∀ k ∈ Finset.Icc kMin j, dp kStar + w kStar j ≤ dp k + w k j) ∧
      dp kStar + w kStar j = (Finset.Icc kMin j).inf'
        ⟨kMin, Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩⟩ (fun k ↦ dp k + w k j) := by
  intro rows M mins j hj1 hj2 hidx kStar
  have hTM : IsTotallyMonotoneMin M := hw.isTotallyMonotoneMin_dpMatrix dp kMin
  have hpw : rows.Pairwise (· < ·) := natRangeList_pairwise kMin d
  have hne : rows ≠ [] := natRangeList_ne_nil hkd
  have hj_lt : j - kMin < rows.length := by rw [natRangeList_length]; omega
  have hrow_eq : rows[j - kMin] = j := by rw [natRangeList_getElem hj_lt]; omega
  have hmin := smawkRowMinima_isLeftmostRowMin hTM hpw hpw hne (j - kMin) hj_lt
  rw [hrow_eq] at hmin
  change IsLeftmostRowMin M j rows kStar at hmin
  have hkStar_mem : kStar ∈ rows := hmin.1
  have hkStar_ge : kMin ≤ kStar := (mem_natRangeList_iff.mp hkStar_mem).1
  have hkMin_mem : kMin ∈ rows := mem_natRangeList_iff.mpr ⟨le_rfl, hkd⟩
  have hle_kMin : M j kStar ≤ M j kMin := hmin.2.1 kMin hkMin_mem
  have hM_kMin : M j kMin = WithTop.some (dp kMin + w kMin j) :=
    dpMatrix_apply_of_le dp w le_rfl hj1
  have hkStar_le_j : kStar ≤ j := by
    by_contra hnot
    have hM_kStar : M j kStar = ⊤ := dpMatrix_apply_of_not dp w (fun h ↦ hnot h.2)
    rw [hM_kStar, hM_kMin] at hle_kMin
    simp at hle_kMin
  have hopt : ∀ k ∈ Finset.Icc kMin j, dp kStar + w kStar j ≤ dp k + w k j := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_rows : k ∈ rows := mem_natRangeList_iff.mpr ⟨hk.1, hk.2.trans hj2⟩
    have hle : dpMatrix dp w kMin j kStar ≤ dpMatrix dp w kMin j k := hmin.2.1 k hk_rows
    rw [dpMatrix_apply_of_le dp w hkStar_ge hkStar_le_j,
      dpMatrix_apply_of_le dp w hk.1 hk.2] at hle
    exact WithTop.coe_le_coe.mp hle
  refine ⟨⟨hkStar_ge, hkStar_le_j⟩, hopt, ?_⟩
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun k hk ↦ hopt k hk
  · exact Finset.inf'_le (fun k ↦ dp k + w k j) (Finset.mem_Icc.mpr ⟨hkStar_ge, hkStar_le_j⟩)

end QuadrangleDPBridge

end Optimization
