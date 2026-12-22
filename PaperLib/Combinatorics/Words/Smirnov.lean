module

public import PaperLib.Combinatorics.Enumerative.WeakComposition

import PaperLib.Combinatorics.Enumerative.Composition
import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic

/-!
# Smirnov Words, Run-Length Collapsing, and Multivariate Binomial Inversion

This module develops consecutive-run collapsing on finite lists, positive run-length fibers,
colored words and Smirnov words (words with no equal adjacent letters), multivariate binomial
inversion on integer-box functions, and the Lettington–Schmidt enumeration formula for Smirnov
words:

1. **Consecutive-run collapsing and run-length expansion (`List.collapse`, `List.runLengths`,
   `List.expandRuns`)**:
   collapsing adjacent equal elements produces a minimal `IsChain (· ≠ ·)` representative,
   preserving `head?`, `getLast?`, membership, and injective maps; `List.runLengths` records the
   positive run lengths, and `List.expandRuns` inverts collapsing on each `IsChain (· ≠ ·)` fiber,
   giving the explicit equivalences `List.collapseFiberEquiv` and `List.runPosCompositionsEquiv`.
2. **Positive composition length enumeration (`Combinatorics.card_posCompositionsOfLength`)** and
   **collapsing fiber cardinality (`List.card_collapseFiber`)**:
   counting length-$k$ positive compositions of $m$ via
   `Combinatorics.compositionEquivPosCompositions` and `Composition.card_filter_length_eq` yields
   the product-binomial formula for the number of words with prescribed Parikh vector $n$ collapsing
   to a given Smirnov word $c$.
3. **Colored words, Smirnov words, and boundary-preserving collapsing
   (`List.coloredWords`, `List.smirnovWords`,
   `List.card_filter_coloredWords_eq_sum_smirnovWords`)**:
   bridging `List.coloredWords n` to `PaperLib.OrderedTuplePartition` establishes
   `#(coloredWords n) = Nat.multinomial Finset.univ n`, and stratifying colored words by
   `List.collapse` preserves `head?` and `getLast?` across every Smirnov fiber.
4. **Multivariate binomial inversion and the Lettington–Schmidt formula**:
   proving `Combinatorics.mv_binomial_inversion` and its shifted form
   `Combinatorics.mv_binomial_inversion_one_le` over any commutative ring `R`, we deduce the
   alternating-sign Lettington–Schmidt formula `List.card_smirnovWords_eq` and its `Fin m`
   specialization `List.card_smirnovWords_eq_fin`, together with concrete witnesses.

## Main declarations

- `List.collapse`, `List.runLengths`, `List.expandRuns`, `List.collapseFiberEquiv`,
  `List.runPosCompositionsEquiv`: run-length collapsing, expansion, and fiber bijections.
- `Combinatorics.card_posCompositionsOfLength`,
  `Combinatorics.card_posCompositionsOfLength_of_one_le`, `List.card_collapseFiber`:
  positive-composition and collapsing-fiber cardinalities.
- `List.coloredWords`, `List.card_coloredWords`, `List.smirnovWords`, `Combinatorics.piIcc`,
  `List.card_filter_coloredWords_eq_sum_smirnovWords`,
  `List.card_coloredWords_eq_sum_smirnovWords`:
  colored words, Smirnov words, and boundary-preserving collapsing identity.
- `Combinatorics.mv_binomial_inversion`, `Combinatorics.mv_binomial_inversion_one_le`,
  `List.card_smirnovWords_eq`, `List.card_smirnovWords_eq_fin`:
  multivariate binomial inversion and the Lettington–Schmidt Smirnov word enumeration formula.
- `List.collapse_runLengths_witness`, `List.card_smirnovWords_witness_one_two_one`,
  `List.card_smirnovWords_witness_two_two`, `List.card_smirnovWords_witness_one_three`:
  concrete non-vacuity and enumeration witnesses.

## References

* Harry Hylock, Karl Michael Schmidt, Matthew C. Lettington, *Counts of Hamiltonian Paths and
  Cycles for Complete Multipartite Graphs*, arXiv:2610.06644 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset Nat

namespace List

section CollapseAndRuns

variable {α : Type*} [DecidableEq α]

/-- Collapse consecutive equal elements of a list `l : List α` to single representatives,
retaining the last element of each maximal constant run. -/
def collapse : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then collapse (b :: l) else a :: collapse (b :: l)

/-- Definitional unfolding of `List.collapse`. -/
theorem collapse_def (l : List α) :
    l.collapse = match l with
      | [] => []
      | [a] => [a]
      | a :: b :: t => if a = b then (b :: t).collapse else a :: (b :: t).collapse := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl

@[simp, grind =]
theorem collapse_nil : ([] : List α).collapse = [] := rfl

@[simp, grind =]
theorem collapse_singleton (a : α) : ([a] : List α).collapse = [a] := rfl

@[simp, grind =]
theorem collapse_cons_cons (a b : α) (l : List α) :
    (a :: b :: l).collapse = if a = b then (b :: l).collapse else a :: (b :: l).collapse := rfl

@[simp, grind =]
theorem collapse_eq_nil_iff (l : List α) : l.collapse = [] ↔ l = [] := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rw [collapse_cons_cons]
    split_ifs <;> simp [hbt]

@[simp, grind =]
theorem collapse_head? (l : List α) : l.collapse.head? = l.head? := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rw [collapse_cons_cons]
    split_ifs with h
    · simpa [h] using hbt
    · rfl

@[simp, grind =]
theorem collapse_getLast? (l : List α) : l.collapse.getLast? = l.getLast? := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rw [collapse_cons_cons]
    have hne : (b :: t).collapse ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne with ⟨c₀, cs, hcs⟩
    split_ifs with h
    · rw [hbt, getLast?_cons_cons]
    · rw [hcs] at hbt ⊢
      simpa [getLast?_cons_cons] using hbt

@[simp, grind =]
theorem mem_collapse_iff (a : α) (l : List α) : a ∈ l.collapse ↔ a ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => simp
  | cons_cons x y t _ ih =>
    have hyt := ih y
    rw [collapse_cons_cons]
    split_ifs with hxy
    · subst hxy
      simpa [mem_cons] using hyt
    · simp only [mem_cons, hyt]

/-- Collapsing consecutive duplicates always produces a chain under `(· ≠ ·)`. -/
@[simp]
theorem isChain_ne_collapse (l : List α) : l.collapse.IsChain (· ≠ ·) := by
  induction l using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rw [collapse_cons_cons]
    split_ifs with hab
    · exact hbt
    · refine hbt.cons fun x hx ↦ ?_
      rw [collapse_head?, head?_cons, Option.mem_some_iff] at hx
      exact hx ▸ hab

@[simp]
theorem collapse_eq_self_iff (l : List α) : l.collapse = l ↔ l.IsChain (· ≠ ·) := by
  refine ⟨fun h ↦ h ▸ isChain_ne_collapse l, fun h ↦ ?_⟩
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    rcases isChain_cons_cons.mp h with ⟨hab, hbt⟩
    simp [hab, ih b hbt]

@[simp, grind =]
theorem collapse_collapse (l : List α) : l.collapse.collapse = l.collapse :=
  (collapse_eq_self_iff l.collapse).mpr (isChain_ne_collapse l)

/-- Collapsing consecutive equal elements never increases list length. -/
theorem length_collapse_le (l : List α) : l.collapse.length ≤ l.length := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rw [collapse_cons_cons]
    split_ifs <;> simp only [length_cons] at hbt ⊢ <;> omega

/-- Collapsing consecutive equal elements never increases the multiplicity of any letter. -/
theorem count_collapse_le (a : α) (l : List α) : l.collapse.count a ≤ l.count a := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => simp
  | cons_cons x y t _ ih =>
    have hyt := ih y
    rw [collapse_cons_cons]
    split_ifs <;> simp only [count_cons] at hyt ⊢ <;> omega

/-- A letter occurs positively in `l.collapse` if and only if it occurs positively in `l`. -/
theorem count_collapse_pos_iff (a : α) (l : List α) :
    0 < l.collapse.count a ↔ 0 < l.count a := by
  simp only [count_pos_iff, mem_collapse_iff]

/-- Collapsing a nonempty constant prefix followed by `l` reduces to collapsing `a :: l`. -/
@[simp, grind =]
theorem collapse_replicate_succ_append (n : ℕ) (a : α) (l : List α) :
    (replicate (n + 1) a ++ l).collapse = (a :: l).collapse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, cons_append, replicate_succ, cons_append, collapse_cons_cons,
      ite_eq_left rfl, ← cons_append, ← replicate_succ, ih]

/-- Collapsing a nonempty constant word `replicate (n + 1) a` yields `[a]`. -/
@[simp, grind =]
theorem collapse_replicate_succ (n : ℕ) (a : α) :
    (replicate (n + 1) a).collapse = [a] := by
  simpa using collapse_replicate_succ_append n a []

/-- An injective letterwise map commutes with `List.collapse`. -/
theorem collapse_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) :
    (l.map f).collapse = l.collapse.map f := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    simp only [map_cons, collapse_cons_cons, hf.eq_iff] at hbt ⊢
    split_ifs <;> simp [hbt]

private theorem collapse_cons_of_head?_ne {a : α} {l : List α} (h : l.head? ≠ some a) :
    (a :: l).collapse = a :: l.collapse := by
  cases l with
  | nil => rfl
  | cons b t =>
    simp only [head?_cons, ne_eq, Option.some.injEq] at h
    rw [collapse_cons_cons, ite_eq_right (Ne.symm h)]

/-- Record the positive lengths of the maximal consecutive constant runs of `l : List α`, aligned
with `l.collapse`. -/
def runLengths : List α → List ℕ
  | [] => []
  | [_] => [1]
  | a :: b :: l =>
    if a = b then
      match runLengths (b :: l) with
      | [] => [1]
      | k :: ks => (k + 1) :: ks
    else
      1 :: runLengths (b :: l)

/-- Definitional unfolding of `List.runLengths`. -/
theorem runLengths_def (l : List α) :
    l.runLengths = match l with
      | [] => []
      | [_] => [1]
      | a :: b :: t =>
        if a = b then
          match (b :: t).runLengths with
          | [] => [1]
          | k :: ks => (k + 1) :: ks
        else
          1 :: (b :: t).runLengths := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl

@[simp, grind =]
theorem runLengths_nil : ([] : List α).runLengths = [] := rfl

@[simp, grind =]
theorem runLengths_singleton (a : α) : ([a] : List α).runLengths = [1] := rfl

/-- Two-element step unfolding of `List.runLengths`. -/
theorem runLengths_cons_cons (a b : α) (l : List α) :
    (a :: b :: l).runLengths =
      if a = b then
        match (b :: l).runLengths with
        | [] => [1]
        | k :: ks => (k + 1) :: ks
      else
        1 :: (b :: l).runLengths := rfl

@[simp, grind =]
theorem runLengths_eq_nil_iff (l : List α) : l.runLengths = [] ↔ l = [] := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · rw [runLengths_cons_cons]
    split_ifs
    · cases (b :: t).runLengths <;> simp
    · simp

@[simp, grind =]
theorem runLengths_length (l : List α) : l.runLengths.length = l.collapse.length := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    have hne : (b :: t).runLengths ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne with ⟨k, ks, hks⟩
    rw [runLengths_cons_cons, collapse_cons_cons]
    split_ifs with hab
    · rw [hks]
      simpa [hks] using hbt
    · simp [hbt]

/-- Every run length recorded in `l.runLengths` is at least `1`. -/
theorem one_le_of_mem_runLengths (l : List α) {k : ℕ} (hk : k ∈ l.runLengths) : 1 ≤ k := by
  induction l using List.twoStepInduction generalizing k with
  | nil => simp at hk
  | singleton a =>
    simp only [runLengths_singleton, mem_singleton] at hk
    omega
  | cons_cons a b t _ ih =>
    have hne : (b :: t).runLengths ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne with ⟨r, rs, hrs⟩
    rw [runLengths_cons_cons] at hk
    split_ifs at hk with hab
    · rw [hrs] at hk
      rcases mem_cons.mp hk with rfl | hmem
      · omega
      · exact ih b (by rw [hrs]; exact mem_cons_of_mem r hmem)
    · rcases mem_cons.mp hk with rfl | hmem
      · omega
      · exact ih b hmem

@[simp, grind =]
theorem sum_runLengths (l : List α) : l.runLengths.sum = l.length := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    have hne : (b :: t).runLengths ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne with ⟨k, ks, hks⟩
    rw [runLengths_cons_cons]
    split_ifs with hab
    · rw [hks]
      have ih' : k + ks.sum = t.length + 1 := by simpa [hks] using hbt
      dsimp only
      simp only [sum_cons, length_cons]
      omega
    · simp [hbt]
      omega

private theorem runLengths_replicate_succ_append (n : ℕ) (a : α) (l : List α)
    (hl : l.head? ≠ some a) :
    (replicate (n + 1) a ++ l).runLengths = (n + 1) :: l.runLengths := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons b t =>
      simp only [head?_cons, ne_eq, Option.some.injEq] at hl
      rw [replicate_one, singleton_append, runLengths_cons_cons, ite_eq_right (Ne.symm hl)]
  | succ n ih =>
    rw [replicate_succ, cons_append, replicate_succ, cons_append, runLengths_cons_cons,
      ite_eq_left rfl, ← cons_append, ← replicate_succ, ih]

end CollapseAndRuns

section ExpandRuns

variable {α : Type*}

/-- Expand a skeleton word `c : List α` by repeating its `t`-th letter `ρ t` times. -/
def expandRuns (c : List α) (ρ : Fin c.length → ℕ) : List α :=
  (finRange c.length).flatMap fun t ↦ replicate (ρ t) c[t]

/-- Definitional unfolding of `List.expandRuns`. -/
theorem expandRuns_def (c : List α) (ρ : Fin c.length → ℕ) :
    expandRuns c ρ = (finRange c.length).flatMap fun t ↦ replicate (ρ t) c[t] :=
  rfl

@[simp, grind =]
theorem expandRuns_nil (ρ : Fin ([] : List α).length → ℕ) :
    expandRuns ([] : List α) ρ = [] := by
  simp [expandRuns]

@[simp, grind =]
theorem expandRuns_cons (a : α) (c : List α) (ρ : Fin (a :: c).length → ℕ) :
    expandRuns (a :: c) ρ = replicate (ρ 0) a ++ expandRuns c (fun t ↦ ρ t.succ) := by
  simp [expandRuns, finRange_succ, flatMap_cons, flatMap_map]

private theorem expandRuns_congr {c₁ c₂ : List α} (h : c₁ = c₂)
    {ρ₁ : Fin c₁.length → ℕ} {ρ₂ : Fin c₂.length → ℕ}
    (hρ : ∀ t : Fin c₁.length, ρ₁ t = ρ₂ (t.cast (congrArg length h))) :
    expandRuns c₁ ρ₁ = expandRuns c₂ ρ₂ := by
  subst h
  have hfun : ρ₁ = ρ₂ := funext hρ
  rw [hfun]

private theorem head?_expandRuns_cons {a : α} {c : List α} {ρ : Fin (a :: c).length → ℕ}
    (hρ : 1 ≤ ρ 0) :
    (expandRuns (a :: c) ρ).head? = some a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hρ
  rw [expandRuns_cons, hk, replicate_succ, cons_append, head?_cons]

@[simp, grind =]
theorem count_expandRuns [DecidableEq α] (c : List α) (ρ : Fin c.length → ℕ) (a : α) :
    (expandRuns c ρ).count a = ∑ t : Fin c.length with c[t] = a, ρ t := by
  induction c with
  | nil => simp
  | cons b c ih =>
    rw [expandRuns_cons, count_append, count_replicate, ih]
    have hsum :
        (∑ t : Fin (b :: c).length with (b :: c)[t] = a, ρ t) =
          (if b = a then ρ 0 else 0) + ∑ t : Fin c.length with c[t] = a, ρ t.succ := by
      rw [Finset.sum_filter, Finset.sum_filter]
      change (∑ t : Fin (c.length + 1), if (b :: c)[t.val] = a then ρ t else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum]
    simp only [beq_iff_eq]

/-- Expanding a Smirnov skeleton word `c` by positive run lengths `ρ` collapses back to `c`. -/
theorem collapse_expandRuns [DecidableEq α] {c : List α} (hc : c.IsChain (· ≠ ·))
    {ρ : Fin c.length → ℕ} (hρ : ∀ t, 1 ≤ ρ t) :
    (expandRuns c ρ).collapse = c := by
  induction c with
  | nil => simp
  | cons a c ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hρ 0)
    rw [expandRuns_cons, hk, collapse_replicate_succ_append]
    cases c with
    | nil => simp
    | cons b t =>
      rcases isChain_cons_cons.mp hc with ⟨hab, hbt⟩
      have hhead : (expandRuns (b :: t) (fun u ↦ ρ u.succ)).head? ≠ some a := by
        rw [head?_expandRuns_cons (hρ ⟨1, by simp⟩)]
        simp [Ne.symm hab]
      rw [collapse_cons_of_head?_ne hhead, ih hbt (fun u ↦ hρ u.succ)]

private theorem getElem_eq_of_eq {β : Type*} {l₁ l₂ : List β} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

@[simp, grind =]
theorem expandRuns_runLengths [DecidableEq α] (l : List α) :
    expandRuns l.collapse (fun t ↦ l.runLengths[t.val]'(by rw [runLengths_length]; exact t.isLt)) =
      l := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    have hbt := ih b
    have hne_rl : (b :: t).runLengths ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne_rl with ⟨k, ks, hks⟩
    have hne_col : (b :: t).collapse ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne_col with ⟨c₀, cs, hcs⟩
    have hc₀ : c₀ = b := by
      have hhead := collapse_head? (b :: t)
      rw [hcs, head?_cons, head?_cons, Option.some.injEq] at hhead
      exact hhead
    subst c₀
    have hlen_cs : ks.length = cs.length := by
      have hlen := runLengths_length (b :: t)
      rw [hks, hcs, length_cons, length_cons, Nat.succ.injEq] at hlen
      exact hlen
    have ih' : replicate k b ++ expandRuns cs (fun u ↦ ks[u.val]'(by rw [hlen_cs]; exact u.isLt)) =
        b :: t := by
      have hsub := expandRuns_congr hcs
        (ρ₁ := fun u ↦ (b :: t).runLengths[u.val]'(by rw [runLengths_length]; exact u.isLt))
        (ρ₂ := fun u : Fin (b :: cs).length ↦ (k :: ks)[u.val]'(by
          have := u.isLt; simp only [length_cons] at this ⊢; omega))
        (fun u ↦ getElem_eq_of_eq hks _ _)
      rw [expandRuns_cons] at hsub
      simpa [hsub] using hbt
    by_cases hab : a = b
    · subst hab
      have hcol : (a :: a :: t).collapse = a :: cs := by
        rw [collapse_cons_cons, ite_eq_left rfl, hcs]
      have hrl : (a :: a :: t).runLengths = (k + 1) :: ks := by
        rw [runLengths_cons_cons, ite_eq_left rfl, hks]
      have hstep := expandRuns_congr hcol
        (ρ₁ := fun u ↦ (a :: a :: t).runLengths[u.val]'(by rw [runLengths_length]; exact u.isLt))
        (ρ₂ := fun u : Fin (a :: cs).length ↦
          ((k + 1) :: ks)[u.val]'(by have := u.isLt; simp only [length_cons] at this ⊢; omega))
        (fun u ↦ getElem_eq_of_eq hrl _ _)
      rw [hstep, expandRuns_cons]
      simp only [getElem_cons_zero, Fin.val_zero, getElem_cons_succ, Fin.val_succ,
        replicate_succ, cons_append]
      exact congrArg (a :: ·) ih'
    · have hcol : (a :: b :: t).collapse = a :: b :: cs := by
        rw [collapse_cons_cons, ite_eq_right hab, hcs]
      have hrl : (a :: b :: t).runLengths = 1 :: k :: ks := by
        rw [runLengths_cons_cons, ite_eq_right hab, hks]
      have hstep := expandRuns_congr hcol
        (ρ₁ := fun u ↦ (a :: b :: t).runLengths[u.val]'(by rw [runLengths_length]; exact u.isLt))
        (ρ₂ := fun u : Fin (a :: b :: cs).length ↦
          (1 :: k :: ks)[u.val]'(by have := u.isLt; simp only [length_cons] at this ⊢; omega))
        (fun u ↦ getElem_eq_of_eq hrl _ _)
      rw [hstep, expandRuns_cons, expandRuns_cons]
      simp only [getElem_cons_zero, Fin.val_zero, getElem_cons_succ, Fin.val_succ,
        replicate_one, singleton_append]
      exact congrArg (a :: ·) ih'

/-- Expanding a Smirnov skeleton word `c` by positive run lengths `ρ` has run lengths
`List.ofFn ρ`. -/
theorem runLengths_expandRuns [DecidableEq α] {c : List α} (hc : c.IsChain (· ≠ ·))
    {ρ : Fin c.length → ℕ} (hρ : ∀ t, 1 ≤ ρ t) :
    (expandRuns c ρ).runLengths = ofFn ρ := by
  induction c with
  | nil => simp
  | cons a c ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hρ 0)
    have hhead : (expandRuns c (fun t ↦ ρ t.succ)).head? ≠ some a := by
      cases c with
      | nil => simp
      | cons b t =>
        rcases isChain_cons_cons.mp hc with ⟨hab, _⟩
        rw [head?_expandRuns_cons (hρ ⟨1, by simp⟩)]
        simp [Ne.symm hab]
    rw [expandRuns_cons, hk, runLengths_replicate_succ_append k a _ hhead, ← hk,
      ih hc.tail (fun t ↦ hρ t.succ), ofFn_succ]

end ExpandRuns

section FiberBijection

/-- Explicit bijection between words with Parikh vector `n` collapsing to a Smirnov word `c` and
positive run-length functions `ρ : Fin c.length → ℕ` summing to `n` on each color fiber. -/
def collapseFiberEquiv {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (c : List ι)
    (hc : c.IsChain (· ≠ ·)) :
    {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c} ≃
      {ρ : Fin c.length → ℕ //
        (∀ t, 1 ≤ ρ t) ∧ ∀ i, (∑ t : Fin c.length with c[t] = i, ρ t) = n i} where
  toFun l :=
    let ρ : Fin c.length → ℕ := fun t ↦
      l.val.runLengths[t.val]'(by rw [runLengths_length, l.property.2]; exact t.isLt)
    ⟨ρ, fun t ↦ one_le_of_mem_runLengths l.val (getElem_mem _), fun i ↦ by
      have hexp : expandRuns c ρ = l.val := by
        calc
          expandRuns c ρ = expandRuns l.val.collapse
              (fun t ↦ l.val.runLengths[t.val]'(by rw [runLengths_length]; exact t.isLt)) :=
            expandRuns_congr l.property.2.symm fun _ ↦ rfl
          _ = l.val := expandRuns_runLengths l.val
      rw [← count_expandRuns, hexp, l.property.1 i]⟩
  invFun ρ :=
    ⟨expandRuns c ρ.val, fun i ↦ by rw [count_expandRuns, ρ.property.2 i],
      collapse_expandRuns hc ρ.property.1⟩
  left_inv l := by
    apply Subtype.ext
    calc
      expandRuns c
          (fun t ↦ l.val.runLengths[t.val]'(by rw [runLengths_length, l.property.2]; exact t.isLt))
          = expandRuns l.val.collapse
              (fun t ↦ l.val.runLengths[t.val]'(by rw [runLengths_length]; exact t.isLt)) :=
            expandRuns_congr l.property.2.symm fun _ ↦ rfl
      _ = l.val := expandRuns_runLengths l.val
  right_inv ρ := by
    apply Subtype.ext
    funext t
    have hrl := runLengths_expandRuns hc ρ.property.1
    simp [hrl]

@[simp, grind =]
theorem collapseFiberEquiv_apply_val {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (c : List ι)
    (hc : c.IsChain (· ≠ ·)) (l : {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c})
    (t : Fin c.length) :
    (collapseFiberEquiv n c hc l).val t =
      l.val.runLengths[t.val]'(by rw [runLengths_length, l.property.2]; exact t.isLt) :=
  rfl

@[simp, grind =]
theorem collapseFiberEquiv_symm_apply_val {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (c : List ι)
    (hc : c.IsChain (· ≠ ·))
    (ρ : {ρ : Fin c.length → ℕ //
      (∀ t, 1 ≤ ρ t) ∧ ∀ i, (∑ t : Fin c.length with c[t] = i, ρ t) = n i}) :
    ((collapseFiberEquiv n c hc).symm ρ).val = expandRuns c ρ.val :=
  rfl

private theorem getElem_congr_idx {β : Type*} {l : List β} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Explicit bijection decomposing positive run-length functions `ρ : Fin c.length → ℕ` with fiber
sums `n i` into a family of positive compositions of `n i` of length `c.count i` for each
color `i : ι`. -/
def runPosCompositionsEquiv {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (c : List ι) :
    {ρ : Fin c.length → ℕ //
        (∀ t, 1 ≤ ρ t) ∧ ∀ i, (∑ t : Fin c.length with c[t] = i, ρ t) = n i} ≃
      Π i : ι, {r : List ℕ // r ∈ Combinatorics.posCompositionsOfLength (c.count i) (n i)} :=
  let card_filter_eq : ∀ i : ι,
      (Finset.univ.filter fun t : Fin c.length ↦ c[t] = i).card = c.count i := by
    intro i
    induction c with
    | nil => simp
    | cons a c ih =>
      rw [Finset.card_filter, count_cons]
      have hsum : (∑ t : Fin (a :: c).length, if (a :: c)[t] = i then 1 else 0) =
          (if a = i then 1 else 0) + ∑ t : Fin c.length, if c[t] = i then 1 else 0 := by
        change (∑ t : Fin (c.length + 1), if (a :: c)[t.val] = i then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum, ← Finset.card_filter, ih]
      by_cases ha : a = i <;> simp [ha, Nat.add_comm]
  let S (i : ι) : Finset (Fin c.length) := Finset.univ.filter fun t : Fin c.length ↦ c[t] = i
  let e (i : ι) : Fin (c.count i) ≃o S i := (S i).orderIsoOfFin (card_filter_eq i)
  { toFun := fun ρ i ↦
      ⟨ofFn (fun j : Fin (c.count i) ↦ ρ.val (e i j).val), by
        rw [Combinatorics.mem_posCompositionsOfLength_iff]
        refine ⟨length_ofFn, fun k hk ↦ ?_, ?_⟩
        · rcases mem_ofFn.mp hk with ⟨j, rfl⟩
          exact ρ.property.1 (e i j).val
        · rw [sum_ofFn]
          calc
            ∑ j : Fin (c.count i), ρ.val (e i j).val
                = ∑ t : S i, ρ.val t.val := Fintype.sum_equiv (e i).toEquiv _ _ fun _ ↦ rfl
            _ = ∑ t ∈ S i, ρ.val t := Finset.sum_coe_sort (S i) ρ.val
            _ = n i := ρ.property.2 i⟩
    invFun := fun f ↦
      ⟨fun t ↦
        let i := c[t]
        let j : Fin (c.count i) := (e i).symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        (f i).val[j.val]'(by
          have hlen := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i).property).1
          omega),
        fun t ↦ by
          dsimp only
          exact (Combinatorics.mem_posCompositionsOfLength_iff.mp (f c[t]).property).2.1 _
            (getElem_mem _),
        fun i ↦ by
          have hsum_f : (f i).val.sum = n i :=
            (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i).property).2.2
          have hlen_f : (f i).val.length = c.count i :=
            (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i).property).1
          have hcong : ∀ (t : Fin c.length) (i₁ i₂ : ι) (h12 : i₁ = i₂)
              (ht₁ : t ∈ S i₁) (ht₂ : t ∈ S i₂),
              (f i₁).val[((e i₁).symm ⟨t, ht₁⟩).val]'(by
                have := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i₁).property).1
                omega) =
              (f i₂).val[((e i₂).symm ⟨t, ht₂⟩).val]'(by
                have := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i₂).property).1
                omega) := by
            intro t i₁ i₂ h12 ht₁ ht₂
            subst h12
            rfl
          calc
            ∑ t ∈ S i,
                (f c[t]).val[((e c[t]).symm
                    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val]'
                  (by
                    have := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f c[t]).property).1
                    omega)
              = ∑ t : S i,
                  (f c[t.val]).val[((e c[t.val]).symm
                      ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val]'
                    (by
                      have :=
                        (Combinatorics.mem_posCompositionsOfLength_iff.mp (f c[t.val]).property).1
                      omega) := (Finset.sum_coe_sort (S i) _).symm
            _ = ∑ j : Fin (c.count i), (f i).val[j.val]'(by omega) := by
              refine (Fintype.sum_equiv (e i).toEquiv _ _ fun j ↦ ?_).symm
              have hmem : (e i j).val ∈ S i := (e i j).property
              have hcol : c[(e i j).val] = i := (Finset.mem_filter.mp hmem).2
              dsimp only [RelIso.coe_fn_toEquiv]
              have hsymm : j = (e i).symm ⟨(e i j).val, hmem⟩ := ((e i).symm_apply_apply j).symm
              have hstep := hcong (e i j).val i c[(e i j).val] hcol.symm hmem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              exact (getElem_congr_idx (congrArg Fin.val hsymm) _ _).trans hstep
            _ = (f i).val.sum := by
              rw [← sum_ofFn (f := fun j : Fin (c.count i) ↦ (f i).val[j.val]'(by omega))]
              congr 1
              refine ext_getElem (by simp [hlen_f]) fun k hk₁ hk₂ ↦ by simp
            _ = n i := hsum_f⟩
    left_inv := fun ρ ↦ by
      apply Subtype.ext
      funext t
      dsimp only
      simp
    right_inv := fun f ↦ by
      funext i
      apply Subtype.ext
      have hlen : (f i).val.length = c.count i :=
        (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i).property).1
      have hcong : ∀ (t : Fin c.length) (i₁ i₂ : ι) (h12 : i₁ = i₂)
          (ht₁ : t ∈ S i₁) (ht₂ : t ∈ S i₂),
          (f i₁).val[((e i₁).symm ⟨t, ht₁⟩).val]'(by
            have := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i₁).property).1
            omega) =
          (f i₂).val[((e i₂).symm ⟨t, ht₂⟩).val]'(by
            have := (Combinatorics.mem_posCompositionsOfLength_iff.mp (f i₂).property).1
            omega) := by
        intro t i₁ i₂ h12 ht₁ ht₂
        subst h12
        rfl
      have hfn :
          (fun j : Fin (c.count i) ↦
            (f c[(e i j).val]).val[((e c[(e i j).val]).symm
              ⟨(e i j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val]'(by
                have := (Combinatorics.mem_posCompositionsOfLength_iff.mp
                  (f c[(e i j).val]).property).1
                omega)) =
          fun j : Fin (c.count i) ↦ (f i).val[j.val]'(by omega) := by
        funext j
        have hmem : (e i j).val ∈ S i := (e i j).property
        have hcol : c[(e i j).val] = i := (Finset.mem_filter.mp hmem).2
        rw [hcong (e i j).val c[(e i j).val] i hcol
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hmem]
        simp
      dsimp only
      rw [hfn]
      refine ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ by simp }

end FiberBijection

end List

namespace Combinatorics

/-- Exact count of positive compositions of `m` having length `k`: `1` when `k = m = 0`, `0` when
exactly one of `k, m` is `0`, and `(m - 1).choose (k - 1)` when `1 ≤ k` and `1 ≤ m`. -/
theorem card_posCompositionsOfLength (k m : ℕ) :
    #(posCompositionsOfLength k m) =
      if m = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else (m - 1).choose (k - 1) := by
  rw [← Composition.card_filter_length_eq m k]
  refine Finset.card_bij
    (fun K hK ↦ (compositionEquivPosCompositions m).symm
      ⟨K, (posCompositions m).mem_of_mem_filter K hK⟩)
    (fun K hK ↦ ?_)
    (fun K₁ h₁ K₂ h₂ h ↦ ?_)
    (fun c hc ↦ ?_)
  · rw [mem_posCompositionsOfLength_iff] at hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (((compositionEquivPosCompositions m).symm ⟨K, _⟩).blocks).length = k
    simpa [compositionEquivPosCompositions_symm_apply_blocks] using hK.1
  · have := congrArg Composition.blocks h
    simpa [compositionEquivPosCompositions_symm_apply_blocks] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨c.blocks, mem_posCompositionsOfLength_iff.mpr ⟨by simpa using hc,
      fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩, ?_⟩
    exact Composition.ext rfl

/-- Specialization of `Combinatorics.card_posCompositionsOfLength` when `1 ≤ k` and `1 ≤ m`. -/
theorem card_posCompositionsOfLength_of_one_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    #(posCompositionsOfLength k m) = (m - 1).choose (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  simp [card_posCompositionsOfLength, hk0, hm0]

end Combinatorics

namespace List

section ColoredAndSmirnovWords

private theorem count_ofFn_eq {ι : Type*} [DecidableEq ι] {m : ℕ} (μ : Fin m → ι) (i : ι) :
    (ofFn μ).count i = #{j : Fin m | μ j = i} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ofFn_succ, count_cons, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h0 : μ 0 = i <;> simp [h0, Nat.add_comm]

private theorem length_eq_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    l.length = ∑ i : ι, l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [length_cons, ih]
    simp only [count_cons, Finset.sum_add_distrib, beq_iff_eq]
    have hsum : ∑ i : ι, (if a = i then 1 else 0) = 1 := by
      rw [Finset.sum_boole]
      have hfilt : Finset.univ.filter (fun i : ι ↦ a = i) = {a} := by
        ext i; simp [eq_comm]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    omega

/-- The finite set of all words over `ι` in which each letter `i : ι` occurs exactly `n i` times,
constructed as images under `List.ofFn` of color assignments `Fin (∑ i, n i) → ι`. -/
def coloredWords {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : Finset (List ι) :=
  ((Finset.univ : Finset (Fin (∑ i, n i) → ι)).filter
    fun μ ↦ ∀ i, #{j | μ j = i} = n i).image ofFn

/-- Definitional unfolding of `List.coloredWords`. -/
theorem coloredWords_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    coloredWords n =
      ((Finset.univ : Finset (Fin (∑ i, n i) → ι)).filter
        fun μ ↦ ∀ i, #{j | μ j = i} = n i).image ofFn :=
  rfl

@[simp, grind =]
theorem mem_coloredWords_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (l : List ι) :
    l ∈ coloredWords n ↔ ∀ i, l.count i = n i := by
  simp only [coloredWords, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨μ, hμ, rfl⟩ i
    rw [count_ofFn_eq, hμ i]
  · intro hl
    have hlen : l.length = ∑ i, n i := by
      rw [length_eq_sum_count]
      exact Finset.sum_congr rfl fun i _ ↦ hl i
    let μ : Fin (∑ i, n i) → ι := fun j ↦ l[j.val]'(by omega)
    have hofFn : ofFn μ = l := ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ by simp [μ]
    refine ⟨μ, fun i ↦ ?_, hofFn⟩
    rw [← count_ofFn_eq, hofFn, hl i]

/-- Enumeration of `List.coloredWords n` by the multinomial coefficient
`Nat.multinomial Finset.univ n`. -/
theorem card_coloredWords {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    #(coloredWords n) = Nat.multinomial Finset.univ n := by
  let N := Fintype.card ι
  let L := ∑ i : ι, n i
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let w : Fin N → ℕ := fun k ↦ n (e.symm k)
  have hsum_w : ∑ k : Fin N, w k = L :=
    Fintype.sum_equiv e.symm w n (fun _ ↦ rfl)
  let S : Finset (Fin L → ι) :=
    (Finset.univ : Finset (Fin L → ι)).filter fun μ ↦ ∀ i, #{j | μ j = i} = n i
  have hcard_cw : #(coloredWords n) = #S := by
    rw [coloredWords, Finset.card_image_of_injective _ ofFn_injective]
  let equivPartition :
      S ≃ {ν : Fin L → Fin N // ∀ k : Fin N, #{j | ν j = k} = w k} :=
    { toFun := fun μ ↦ ⟨e ∘ μ.val, fun k ↦ by
        have hμ := (Finset.mem_filter.mp μ.property).2 (e.symm k)
        convert hμ using 2
        ext j
        simp [e.eq_symm_apply, eq_comm]⟩
      invFun := fun ν ↦ ⟨e.symm ∘ ν.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
        have hν := ν.property (e i)
        convert hν using 2
        · ext j
          simp [e.symm_apply_eq]
        · simp⟩⟩
      left_inv := fun μ ↦ Subtype.ext (funext fun j ↦ e.symm_apply_apply (μ.val j))
      right_inv := fun ν ↦ Subtype.ext (funext fun j ↦ e.apply_symm_apply (ν.val j)) }
  have hmult : Nat.multinomial Finset.univ w = Nat.multinomial Finset.univ n := by
    simp only [Nat.multinomial]
    congr 1
    · rw [hsum_w]
    · exact Fintype.prod_equiv e.symm (fun k ↦ (w k)!) (fun i ↦ (n i)!) (fun _ ↦ rfl)
  calc
    #(coloredWords n) = #S := hcard_cw
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ = Fintype.card {ν : Fin L → Fin N // ∀ k : Fin N, #{j | ν j = k} = w k} :=
      Fintype.card_congr equivPartition
    _ = Fintype.card (PaperLib.OrderedTuplePartition L N w) :=
      Fintype.card_congr (PaperLib.OrderedTuplePartition.equivColorWord L N w).symm
    _ = Nat.multinomial Finset.univ w :=
      PaperLib.OrderedTuplePartition.card_orderedTuplePartition hsum_w
    _ = Nat.multinomial Finset.univ n := hmult

/-- Fintype instance on the collapse fiber `{l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c}`
inherited from `(coloredWords n).filter (·.collapse = c)`. -/
instance instFintypeCollapseFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (c : List ι) :
    Fintype {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c} :=
  Fintype.subtype ((coloredWords n).filter fun l ↦ l.collapse = c) fun l ↦ by
    simp [and_comm]

/-- Exact cardinality of the collapse fiber over a Smirnov word `c` with prescribed Parikh
vector `n`. -/
theorem card_collapseFiber {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (c : List ι)
    (hc : c.IsChain (· ≠ ·)) :
    Fintype.card {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c} =
      ∏ i : ι,
        if n i = 0 then (if c.count i = 0 then 1 else 0)
        else if c.count i = 0 then 0 else (n i - 1).choose (c.count i - 1) := by
  calc
    Fintype.card {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c}
        = Fintype.card (Π i : ι,
            {r : List ℕ // r ∈ Combinatorics.posCompositionsOfLength (c.count i) (n i)}) :=
          Fintype.card_congr ((collapseFiberEquiv n c hc).trans (runPosCompositionsEquiv n c))
    _ = ∏ i : ι, #(Combinatorics.posCompositionsOfLength (c.count i) (n i)) := by
          rw [Fintype.card_pi]
          exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe _
    _ = ∏ i : ι,
          if n i = 0 then (if c.count i = 0 then 1 else 0)
          else if c.count i = 0 then 0 else (n i - 1).choose (c.count i - 1) :=
          Finset.prod_congr rfl fun i _ ↦
            Combinatorics.card_posCompositionsOfLength (c.count i) (n i)

/-- The finite set of Smirnov words with Parikh vector `n`: words in `List.coloredWords n` having
no equal adjacent elements (`IsChain (· ≠ ·)`). -/
def smirnovWords {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : Finset (List ι) :=
  (coloredWords n).filter (·.IsChain (· ≠ ·))

/-- Definitional unfolding of `List.smirnovWords`. -/
theorem smirnovWords_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    smirnovWords n = (coloredWords n).filter (·.IsChain (· ≠ ·)) :=
  rfl

@[simp, grind =]
theorem mem_smirnovWords_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (c : List ι) :
    c ∈ smirnovWords n ↔ (∀ i, c.count i = n i) ∧ c.IsChain (· ≠ ·) := by
  simp [smirnovWords]

end ColoredAndSmirnovWords

end List

namespace Combinatorics

/-- The coordinatewise closed interval box `[a, b]` in `ι → ℕ`. -/
def piIcc {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (a i) (b i)

/-- Definitional unfolding of `Combinatorics.piIcc`. -/
theorem piIcc_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) :
    piIcc a b = Fintype.piFinset fun i ↦ Finset.Icc (a i) (b i) :=
  rfl

@[simp, grind =]
theorem mem_piIcc {ι : Type*} [Fintype ι] [DecidableEq ι] {a b f : ι → ℕ} :
    f ∈ piIcc a b ↔ ∀ i, a i ≤ f i ∧ f i ≤ b i := by
  simp [piIcc]

end Combinatorics

namespace List

section SmirnovCollapsing

/-- General boundary-preserving collapsing formula: for any positive Parikh vector `n` and any
decidable boundary predicate `P : Option ι → Option ι → Prop`, enumerating `P l.head? l.getLast?`
over `coloredWords n` stratifies over `smirnovWords k` for `k ∈ Combinatorics.piIcc (fun _ ↦ 1) n`
weighted by `∏ i, (n i - 1).choose (k i - 1)`. -/
theorem card_filter_coloredWords_eq_sum_smirnovWords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) (P : Option ι → Option ι → Prop) [DecidableRel P] :
    #{l ∈ coloredWords n | P l.head? l.getLast?} =
      ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
        (∏ i : ι, (n i - 1).choose (k i - 1)) *
          #{c ∈ smirnovWords k | P c.head? c.getLast?} := by
  let L : Finset (List ι) := (coloredWords n).filter fun l ↦ P l.head? l.getLast?
  let S : Finset (List ι) :=
    (Combinatorics.piIcc (fun _ ↦ 1) n).biUnion fun k ↦
      (smirnovWords k).filter fun c ↦ P c.head? c.getLast?
  have hmaps : ∀ l ∈ L, l.collapse ∈ S := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hl_cw, hl_P⟩
    rw [mem_coloredWords_iff] at hl_cw
    refine Finset.mem_biUnion.mpr ⟨fun i ↦ l.collapse.count i, ?_, ?_⟩
    · rw [Combinatorics.mem_piIcc]
      intro i
      refine ⟨?_, ?_⟩
      · have hpos : 0 < l.count i := by rw [hl_cw i]; exact hn i
        exact (count_collapse_pos_iff i l).mpr hpos
      · exact (count_collapse_le i l).trans_eq (hl_cw i)
    · rw [Finset.mem_filter, mem_smirnovWords_iff]
      refine ⟨⟨fun _ ↦ rfl, isChain_ne_collapse l⟩, ?_⟩
      rwa [collapse_head?, collapse_getLast?]
  have hdisj :
      Set.PairwiseDisjoint (Combinatorics.piIcc (fun _ ↦ 1) n : Set (ι → ℕ))
        (fun k ↦ (smirnovWords k).filter fun c ↦ P c.head? c.getLast?) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h₁ := (mem_smirnovWords_iff k₁ c).mp (Finset.mem_filter.mp hc₁).1
    have h₂ := (mem_smirnovWords_iff k₂ c).mp (Finset.mem_filter.mp hc₂).1
    exact hne (funext fun i ↦ (h₁.1 i).symm.trans (h₂.1 i))
  have hfiber : ∀ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
      ∀ c ∈ (smirnovWords k).filter (fun c ↦ P c.head? c.getLast?),
        #{l ∈ L | l.collapse = c} = ∏ i : ι, (n i - 1).choose (k i - 1) := by
    intro k hk c hc
    rw [Combinatorics.mem_piIcc] at hk
    rcases Finset.mem_filter.mp hc with ⟨hc_sm, hc_P⟩
    rcases (mem_smirnovWords_iff k c).mp hc_sm with ⟨hc_count, hc_chain⟩
    have hfilt_eq : L.filter (fun l ↦ l.collapse = c) =
        (coloredWords n).filter (fun l ↦ l.collapse = c) := by
      ext l
      simp only [L, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hl_cw, _⟩, rfl⟩
        exact ⟨hl_cw, rfl⟩
      · rintro ⟨hl_cw, rfl⟩
        refine ⟨⟨hl_cw, ?_⟩, rfl⟩
        simpa [collapse_head?, collapse_getLast?] using hc_P
    rw [hfilt_eq]
    have hcard_eq : #((coloredWords n).filter fun l ↦ l.collapse = c) =
        Fintype.card {l : List ι // (∀ i, l.count i = n i) ∧ l.collapse = c} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun l ↦ ⟨l.val, by simpa [and_comm] using Finset.mem_filter.mp l.property⟩
          invFun := fun l ↦ ⟨l.val, Finset.mem_filter.mpr
            ⟨(mem_coloredWords_iff n l.val).mpr l.property.1, l.property.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq, card_collapseFiber n c hc_chain]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hni : n i ≠ 0 := by have := hn i; omega
    have hci : c.count i = k i := hc_count i
    have hki : k i ≠ 0 := by have := (hk i).1; omega
    simp [hni, hci, hki]
  calc
    #L = ∑ c ∈ S, #{l ∈ L | l.collapse = c} := Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
          ∑ c ∈ (smirnovWords k).filter (fun c ↦ P c.head? c.getLast?),
            #{l ∈ L | l.collapse = c} := Finset.sum_biUnion hdisj
    _ = ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
          ∑ _c ∈ (smirnovWords k).filter (fun c ↦ P c.head? c.getLast?),
            ∏ i : ι, (n i - 1).choose (k i - 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun c hc ↦ hfiber k hk c hc
    _ = ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
          (∏ i : ι, (n i - 1).choose (k i - 1)) * #{c ∈ smirnovWords k | P c.head? c.getLast?} := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Collapsing relation between multinomial coefficients and Smirnov word counts for positive
Parikh vectors `n`. -/
theorem card_coloredWords_eq_sum_smirnovWords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    Nat.multinomial Finset.univ n =
      ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 1) n,
        (∏ i : ι, (n i - 1).choose (k i - 1)) * #(smirnovWords k) := by
  have h := card_filter_coloredWords_eq_sum_smirnovWords hn (fun _ _ ↦ True)
  simpa [card_coloredWords] using h

end SmirnovCollapsing

end List

namespace Combinatorics

section BinomialInversion

private theorem choose_mul_choose_sub {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n - k) :
    n.choose k * (n - k).choose j = n.choose j * (n - j).choose k := by
  have hkj : k ≤ n - j := by omega
  calc
    n.choose k * (n - k).choose j
        = n.choose (n - k) * (n - k).choose j := by rw [Nat.choose_symm hk]
    _ = n.choose j * (n - j).choose (n - k - j) :=
          Nat.choose_mul hj
    _ = n.choose j * (n - j).choose ((n - j) - k) := by rw [Nat.sub_right_comm]
    _ = n.choose j * (n - j).choose k := by rw [Nat.choose_symm hkj]

private theorem alternating_sum_Icc_choose {R : Type*} [CommRing R] (m : ℕ) :
    (∑ c ∈ Finset.Icc 0 m, (-1 : R) ^ c * (m.choose c : R)) = if m = 0 then 1 else 0 := by
  have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext x
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]
    omega
  rw [hIcc]
  have hpow := add_pow (-1 : R) (1 : R) m
  cases m with
  | zero => simp
  | succ m =>
    rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at hpow
    simpa using hpow.symm

/-- Multivariate binomial inversion over any commutative ring `R`: if
`G m = ∑ k ∈ piIcc 0 m, (∏ i, (m i).choose (k i)) * F k` for all `m`, then
`F n = ∑ k ∈ piIcc 0 n, (-1) ^ (∑ i, k i) * (∏ i, (n i).choose (k i)) * G (fun i ↦ n i - k i)`. -/
theorem mv_binomial_inversion {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (F G : (ι → ℕ) → R)
    (hFG : ∀ m, G m = ∑ k ∈ piIcc (fun _ ↦ 0) m, (∏ i, ((m i).choose (k i) : R)) * F k)
    (n : ι → ℕ) :
    F n = ∑ k ∈ piIcc (fun _ ↦ 0) n,
      (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) * G (fun i ↦ n i - k i) := by
  have h1 :
      ∑ k ∈ piIcc (fun _ ↦ 0) n,
          (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) * G (fun i ↦ n i - k i) =
        ∑ k ∈ piIcc (fun _ ↦ 0) n, ∑ j ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - k i),
          (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
            ((∏ i, ((n i - k i).choose (j i) : R)) * F j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hFG (fun i ↦ n i - k i), Finset.mul_sum]
  have hswap :
      (∑ k ∈ piIcc (fun _ ↦ 0) n, ∑ j ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - k i),
          (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
            ((∏ i, ((n i - k i).choose (j i) : R)) * F j)) =
        ∑ j ∈ piIcc (fun _ ↦ 0) n, ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - j i),
          (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
            ((∏ i, ((n i - k i).choose (j i) : R)) * F j) := by
    have hL :
        (∑ k ∈ piIcc (fun _ ↦ 0) n, ∑ j ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - k i),
            (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
              ((∏ i, ((n i - k i).choose (j i) : R)) * F j)) =
          ∑ k ∈ piIcc (fun _ ↦ 0) n, ∑ j ∈ piIcc (fun _ ↦ 0) n,
            if ∀ i, j i ≤ n i - k i then
              (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
                ((∏ i, ((n i - k i).choose (j i) : R)) * F j)
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, mem_piIcc]
      constructor
      · intro hj
        exact ⟨fun i ↦ ⟨Nat.zero_le _, by have := (hj i).2; omega⟩, fun i ↦ (hj i).2⟩
      · rintro ⟨_, hjk⟩ i
        exact ⟨Nat.zero_le _, hjk i⟩
    have hR :
        (∑ j ∈ piIcc (fun _ ↦ 0) n, ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - j i),
            (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
              ((∏ i, ((n i - k i).choose (j i) : R)) * F j)) =
          ∑ j ∈ piIcc (fun _ ↦ 0) n, ∑ k ∈ piIcc (fun _ ↦ 0) n,
            if ∀ i, j i ≤ n i - k i then
              (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
                ((∏ i, ((n i - k i).choose (j i) : R)) * F j)
            else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mem_piIcc] at hj
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, mem_piIcc]
      constructor
      · intro hk
        have hj_le := fun i ↦ (hj i).2
        exact ⟨fun i ↦ ⟨Nat.zero_le _, by have := (hk i).2; have := hj_le i; omega⟩,
          fun i ↦ by have := (hk i).2; have := hj_le i; omega⟩
      · rintro ⟨hk_box, hjk⟩ i
        have hki := (hk_box i).2
        have hj_le := (hj i).2
        exact ⟨Nat.zero_le _, by have h1 := hjk i; omega⟩
    rw [hL, hR, Finset.sum_comm]
  have hfactor : ∀ j ∈ piIcc (fun _ ↦ 0) n,
      (∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - j i),
          (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
            ((∏ i, ((n i - k i).choose (j i) : R)) * F j)) =
        (∏ i, ((n i).choose (j i) : R)) * F j *
          (∏ i : ι, if n i - j i = 0 then (1 : R) else 0) := by
    intro j hj
    rw [mem_piIcc] at hj
    have hterm : ∀ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - j i),
        (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
            ((∏ i, ((n i - k i).choose (j i) : R)) * F j) =
          (∏ i, ((n i).choose (j i) : R)) * F j *
            ∏ i, (-1 : R) ^ k i * (((n i - j i).choose (k i) : R)) := by
      intro k hk
      rw [mem_piIcc] at hk
      have hpow : (-1 : R) ^ (∑ i, k i) = ∏ i, (-1 : R) ^ k i :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      have hchoose : ∀ i : ι,
          ((n i).choose (k i) : R) * ((n i - k i).choose (j i) : R) =
            ((n i).choose (j i) : R) * ((n i - j i).choose (k i) : R) := fun i ↦ by
        have hji : j i ≤ n i := (hj i).2
        have hki : k i ≤ n i - j i := (hk i).2
        have hk_le : k i ≤ n i := by omega
        have hj_le : j i ≤ n i - k i := by omega
        have hnat := choose_mul_choose_sub hk_le hj_le
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hnat
      calc
        (-1) ^ (∑ i, k i) * (∏ i, ((n i).choose (k i) : R)) *
              ((∏ i, ((n i - k i).choose (j i) : R)) * F j)
            = F j * ((∏ i, (-1 : R) ^ k i) *
                (∏ i, ((n i).choose (k i) : R) * ((n i - k i).choose (j i) : R))) := by
              rw [hpow, Finset.prod_mul_distrib]
              ring
        _ = F j * (∏ i, (-1 : R) ^ k i *
                (((n i).choose (j i) : R) * ((n i - j i).choose (k i) : R))) := by
              congr 1
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [hchoose i]
        _ = F j * ((∏ i, ((n i).choose (j i) : R)) *
                ∏ i, (-1 : R) ^ k i * ((n i - j i).choose (k i) : R)) := by
              congr 1
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (∏ i, ((n i).choose (j i) : R)) * F j *
              ∏ i, (-1 : R) ^ k i * ((n i - j i).choose (k i) : R) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [piIcc_def, ← Finset.prod_univ_sum (fun i ↦ Finset.Icc 0 (n i - j i))
      (fun i c ↦ (-1 : R) ^ c * ((n i - j i).choose c : R))]
    exact Finset.prod_congr rfl fun i _ ↦ alternating_sum_Icc_choose (n i - j i)
  rw [h1, hswap, Finset.sum_congr rfl hfactor]
  symm
  trans (∏ i, ((n i).choose (n i) : R)) * F n * (∏ i : ι, if n i - n i = 0 then (1 : R) else 0)
  · refine Finset.sum_eq_single n ?_ ?_
    · intro j hj hne
      rw [mem_piIcc] at hj
      have hex : ∃ i, j i ≠ n i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hzero : (∏ i : ι, if n i - j i = 0 then (1 : R) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hsub : n i₀ - j i₀ ≠ 0 := by have := (hj i₀).2; omega
        simp [hsub]
      rw [hzero, mul_zero]
    · intro hn
      exact absurd (mem_piIcc.mpr fun _ ↦ ⟨Nat.zero_le _, le_rfl⟩) hn
  · simp

/-- Shifted (`1 ≤`) multivariate binomial inversion over any commutative ring `R`. -/
theorem mv_binomial_inversion_one_le {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (F G : (ι → ℕ) → R)
    (hFG : ∀ m, (∀ i, 1 ≤ m i) →
      G m = ∑ k ∈ piIcc (fun _ ↦ 1) m, (∏ i, ((m i - 1).choose (k i - 1) : R)) * F k)
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    F n = ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
      (-1) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : R)) * G (fun i ↦ n i - k i) := by
  let F' : (ι → ℕ) → R := fun x ↦ F (fun i ↦ x i + 1)
  let G' : (ι → ℕ) → R := fun x ↦ G (fun i ↦ x i + 1)
  have hFG' : ∀ m, G' m = ∑ k ∈ piIcc (fun _ ↦ 0) m, (∏ i, ((m i).choose (k i) : R)) * F' k := by
    intro m
    dsimp only [G', F']
    rw [hFG (fun i ↦ m i + 1) (fun i ↦ by omega)]
    refine Finset.sum_bij' (fun k _ i ↦ k i - 1) (fun j _ i ↦ j i + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_piIcc] at hk ⊢
      exact fun i ↦ ⟨Nat.zero_le _, by have := (hk i).2; omega⟩
    · intro j hj
      rw [mem_piIcc] at hj ⊢
      exact fun i ↦ ⟨by omega, by have := (hj i).2; omega⟩
    · intro k hk
      rw [mem_piIcc] at hk
      ext i
      dsimp only
      have := (hk i).1
      omega
    · intro j _
      ext i
      dsimp only
      omega
    · intro k hk
      rw [mem_piIcc] at hk
      have hk_eq : (fun i ↦ k i - 1 + 1) = k := funext fun i ↦ by have := (hk i).1; omega
      simp [hk_eq]
  have hinv := mv_binomial_inversion F' G' hFG' (fun i ↦ n i - 1)
  have hn_eq : (fun i ↦ n i - 1 + 1) = n := funext fun i ↦ by have := hn i; omega
  have hF : F' (fun i ↦ n i - 1) = F n := by dsimp only [F']; rw [hn_eq]
  rw [hF] at hinv
  rw [hinv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_piIcc] at hk
  have hsub : (fun i ↦ n i - 1 - k i + 1) = fun i ↦ n i - k i :=
    funext fun i ↦ by have := hn i; have := (hk i).2; omega
  dsimp only [G']
  rw [hsub]

end BinomialInversion

end Combinatorics

namespace List

section LettingtonSchmidt

/-- Lettington–Schmidt enumeration formula for Smirnov words with positive Parikh vector `n`. -/
theorem card_smirnovWords_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (#(smirnovWords n) : ℤ) =
      ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
        (-1) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
          (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℤ) := by
  refine Combinatorics.mv_binomial_inversion_one_le
    (fun k ↦ (#(smirnovWords k) : ℤ))
    (fun m ↦ (Nat.multinomial Finset.univ m : ℤ))
    (fun m hm ↦ ?_) hn
  have h := congrArg (Nat.cast (R := ℤ)) (card_coloredWords_eq_sum_smirnovWords hm)
  simpa using h

/-- Specialization of `List.card_smirnovWords_eq` to a finite alphabet `Fin m`. -/
theorem card_smirnovWords_eq_fin {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (#(smirnovWords n) : ℤ) =
      ∑ k ∈ Combinatorics.piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
        (-1) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
          (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℤ) :=
  card_smirnovWords_eq hn

end LettingtonSchmidt

section Witnesses

/-- Concrete witness for consecutive-run collapsing, run-length extraction, and expansion on
`[0, 0, 1, 1, 1, 0]`. -/
theorem collapse_runLengths_witness :
    ([0, 0, 1, 1, 1, 0] : List ℕ).collapse = [0, 1, 0] ∧
      ([0, 0, 1, 1, 1, 0] : List ℕ).runLengths = [2, 3, 1] ∧
      expandRuns ([0, 1, 0] : List ℕ) ![2, 3, 1] = [0, 0, 1, 1, 1, 0] := by
  decide

/-- Concrete Smirnov enumeration witness on a three-letter alphabet:
`#(smirnovWords ![1, 2, 1]) = 6`. -/
theorem card_smirnovWords_witness_one_two_one :
    #(smirnovWords (![1, 2, 1] : Fin 3 → ℕ)) = 6 := by
  have hn : ∀ i : Fin 3, 1 ≤ (![1, 2, 1] : Fin 3 → ℕ) i := by decide
  have hform := card_smirnovWords_eq_fin hn
  have hpi :
      Combinatorics.piIcc (fun _ ↦ 0) (fun i ↦ (![1, 2, 1] : Fin 3 → ℕ) i - 1) =
        {![0, 0, 0], ![0, 1, 0]} := by
    ext k
    simp only [Combinatorics.mem_piIcc, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, funext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  rw [hpi, Finset.sum_pair (by decide)] at hform
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hform
  have hm1 :
      Nat.multinomial Finset.univ (fun i ↦ (![1, 2, 1] : Fin 3 → ℕ) i - ![0, 0, 0] i) = 12 := by
    have hfun : (fun i ↦ (![1, 2, 1] : Fin 3 → ℕ) i - ![0, 0, 0] i) = ![1, 2, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_three]
    decide
  have hm2 :
      Nat.multinomial Finset.univ (fun i ↦ (![1, 2, 1] : Fin 3 → ℕ) i - ![0, 1, 0] i) = 6 := by
    have hfun : (fun i ↦ (![1, 2, 1] : Fin 3 → ℕ) i - ![0, 1, 0] i) = ![1, 1, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_three]
    decide
  rw [hm1, hm2] at hform
  norm_num at hform
  exact Nat.cast_injective (by simpa using hform)

/-- Concrete Smirnov enumeration witness on a two-letter alphabet: `#(smirnovWords ![2, 2]) = 2`. -/
theorem card_smirnovWords_witness_two_two :
    #(smirnovWords (![2, 2] : Fin 2 → ℕ)) = 2 := by
  have hn : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := by decide
  have hform := card_smirnovWords_eq_fin hn
  have hpi :
      Combinatorics.piIcc (fun _ ↦ 0) (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - 1) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext k
    simp only [Combinatorics.mem_piIcc, Fin.forall_fin_two, funext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  rw [hpi, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hform
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hform
  have hm00 : Nat.multinomial Finset.univ (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![0, 0] i) = 6 := by
    have hfun : (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![0, 0] i) = ![2, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  have hm01 : Nat.multinomial Finset.univ (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![0, 1] i) = 3 := by
    have hfun : (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![0, 1] i) = ![2, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  have hm10 : Nat.multinomial Finset.univ (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![1, 0] i) = 3 := by
    have hfun : (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![1, 0] i) = ![1, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  have hm11 : Nat.multinomial Finset.univ (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![1, 1] i) = 2 := by
    have hfun : (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - ![1, 1] i) = ![1, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  rw [hm00, hm01, hm10, hm11] at hform
  norm_num at hform
  exact Nat.cast_injective (by simpa using hform)

/-- Concrete vanishing witness for Smirnov words: `#(smirnovWords ![1, 3]) = 0`. -/
theorem card_smirnovWords_witness_one_three :
    #(smirnovWords (![1, 3] : Fin 2 → ℕ)) = 0 := by
  have hn : ∀ i : Fin 2, 1 ≤ (![1, 3] : Fin 2 → ℕ) i := by decide
  have hform := card_smirnovWords_eq_fin hn
  have hpi :
      Combinatorics.piIcc (fun _ ↦ 0) (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - 1) =
        {![0, 0], ![0, 1], ![0, 2]} := by
    ext k
    simp only [Combinatorics.mem_piIcc, Fin.forall_fin_two, funext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  rw [hpi, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hform
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hform
  have hm00 : Nat.multinomial Finset.univ (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 0] i) = 4 := by
    have hfun : (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 0] i) = ![1, 3] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  have hm01 : Nat.multinomial Finset.univ (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 1] i) = 3 := by
    have hfun : (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 1] i) = ![1, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  have hm02 : Nat.multinomial Finset.univ (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 2] i) = 2 := by
    have hfun : (fun i ↦ (![1, 3] : Fin 2 → ℕ) i - ![0, 2] i) = ![1, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two]; decide
  rw [hm00, hm01, hm02] at hform
  norm_num at hform
  rw [hform, Finset.card_empty]

end Witnesses

end List
