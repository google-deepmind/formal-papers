module

public import PaperLib.Combinatorics.Words.Smirnov
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Pi

import Mathlib.Algebra.BigOperators.Fin

/-!
# Sticky Insertion-Deletion Channels and Asymmetric Error Balls

This module develops the combinatorial and operational theory of sticky insertion-deletion
(duplication-deduplication) channels on finite words, run-skeleton decompositions, asymmetric
run-length error balls, and the exact recurrence for maximum sticky error-ball size, proved in
standard Lean axioms:

1. **Run-skeleton and run-length decomposition (`List.numRuns`, `List.WordsWithRuns`,
   `List.SmirnovWordsOfLength`, `Combinatorics.PosRunTuple`, `List.runSkeletonEquiv`)**:
   counting maximal constant runs via `List.collapse` and decomposing words with `r` runs
   bijectively into a Smirnov skeleton word of length `r` and a positive `r`-tuple of run
   lengths, equipped with coordinate shift, removal, and insertion operations.
2. **Sticky insertion/deletion steps and error balls (`List.SingleStickyInsStep`,
   `List.SingleStickyDelStep`, `List.HasStickyInsSeq`, `List.HasStickyDelSeq`,
   `List.IsStickyInsdelReachable`, `Combinatorics.asymBall`, `List.stickyInsdelBall`)**:
   defining single-character duplication and deduplication steps, multi-step sticky insertion
   and deletion sequences, `(t, s)` operational reachability, and `(t, s)` asymmetric run-length
   and word error balls, and proving their exact operational equivalence via the coordinatewise
   maximum midpoint run-length tuple together with exact ball and ball-intersection cardinality
   formulas.
3. **Shift monotonicity and maximum ball size recurrence (`Combinatorics.asymBallMaxSize`,
   `Combinatorics.card_asymBall_le_shift`, `Combinatorics.card_asymBall_eq_of_ge`,
   `Combinatorics.card_asymBall_le`, `List.card_stickyInsdelBall_le`)**:
   establishing monotonicity of asymmetric ball cardinality under uniform run-length shifts,
   proving exact equality `#(asymBall t s u) = asymBallMaxSize t s r` whenever `u i ≥ s + 1` for
   all `i`, deducing the universal upper bound `#(stickyInsdelBall t s x) ≤ asymBallMaxSize t s r`,
   and providing concrete positive, negative, and boundary witnesses over `Bool` and `Fin 3`.

## Main declarations

- `List.numRuns`, `List.WordsWithRuns`, `List.SmirnovWordsOfLength`,
  `Combinatorics.PosRunTuple`, `Combinatorics.PosRunTuple.shift`,
  `Combinatorics.PosRunTuple.removeIdx`, `Combinatorics.PosRunTuple.insertIdx`,
  `List.runTupleOfWord`, `List.runSkeletonEquiv`:
  run-count, positive run-length tuples, and the Smirnov skeleton bijection.
- `List.SingleStickyInsStep`, `List.SingleStickyDelStep`, `List.HasStickyInsSeq`,
  `List.HasStickyDelSeq`, `List.IsStickyInsdelReachable`:
  operational sticky insertion/deletion steps, sequences, and `(t, s)` reachability.
- `Combinatorics.asymBall`, `Combinatorics.mem_asymBall_iff`,
  `Combinatorics.mem_asymBall_iff_int`, `List.stickyInsdelBall`,
  `List.mem_stickyInsdelBall_iff_isStickyInsdelReachable`, `List.card_stickyInsdelBall_eq`,
  `List.card_stickyInsdelBall_inter_eq`:
  asymmetric run-length balls, sticky word balls, operational characterization, and exact
  ball/intersection cardinalities.
- `Combinatorics.asymBallMaxSize`, `Combinatorics.asymBallMaxSize_one`,
  `Combinatorics.asymBallMaxSize_comm`, `Combinatorics.asymBallMaxSize_mono_left`,
  `Combinatorics.asymBallMaxSize_mono_right`, `Combinatorics.card_asymBall_le_shift`,
  `Combinatorics.card_asymBall_eq_of_ge`, `Combinatorics.card_asymBall_le`,
  `List.card_stickyInsdelBall_le`:
  recurrence, symmetry, monotonicity, shift inequality, and sharp maximum ball size bound.
- `List.stickyInsdel_reachable_witness_bool`,
  `List.not_stickyInsdel_reachable_skeleton_witness_fin3`,
  `List.not_stickyInsdel_reachable_budget_witness_bool`,
  `List.card_stickyInsdelBall_strict_witness_bool`,
  `List.card_stickyInsdelBall_sharp_witness_bool`:
  concrete positive, negative, and sharpness witnesses over `Bool` and `Fin 3`.

## References

* Van Long Phuoc Pham, Yeow Meng Chee, Kui Cai, Van Khu Vu, *Sequence Reconstruction for Sticky
  Insertion/Deletion Channels*, arXiv:2504.19363 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Nat

private theorem list_getElem_of_eq {β : Type*} {l₁ l₂ : List β} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h
  rfl

namespace List

section RunCountAndSkeletonTypes

variable {α : Type*} [DecidableEq α]

/-- The number of maximal consecutive constant runs of a list `x : List α`, defined as the
length of its Smirnov collapse `x.collapse`. -/
def numRuns (x : List α) : ℕ :=
  x.collapse.length

/-- Definitional unfolding of `List.numRuns`. -/
theorem numRuns_def (x : List α) : x.numRuns = x.collapse.length :=
  rfl

@[simp, grind =]
theorem numRuns_nil : ([] : List α).numRuns = 0 :=
  rfl

@[simp, grind =]
theorem numRuns_singleton (a : α) : ([a] : List α).numRuns = 1 :=
  rfl

/-- The number of runs of a list never exceeds its length. -/
theorem numRuns_le_length (x : List α) : x.numRuns ≤ x.length :=
  length_collapse_le x

/-- A list has zero runs if and only if it is empty. -/
theorem numRuns_eq_zero_iff (x : List α) : x.numRuns = 0 ↔ x = [] := by
  simp [numRuns]

/-- Expanding a Smirnov word `c` by positive run lengths `ρ` produces a word with `c.length`
runs. -/
@[simp, grind =]
theorem numRuns_expandRuns {c : List α} (hc : c.IsChain (· ≠ ·)) {ρ : Fin c.length → ℕ}
    (hρ : ∀ t, 1 ≤ ρ t) : (expandRuns c ρ).numRuns = c.length := by
  simp [numRuns, collapse_expandRuns hc hρ]

end RunCountAndSkeletonTypes

/-- The subtype of words over `α` having exactly `r` maximal constant runs. -/
abbrev WordsWithRuns (α : Type*) [DecidableEq α] (r : ℕ) : Type _ :=
  {x : List α // x.collapse.length = r}

/-- The subtype of Smirnov words (adjacent-distinct chains) over `α` of length `r`. -/
abbrev SmirnovWordsOfLength (α : Type*) (r : ℕ) : Type _ :=
  {c : List α // c.length = r ∧ c.IsChain (· ≠ ·)}

end List

namespace Combinatorics

/-- A tuple of `r` positive run lengths `u : Fin r → ℕ` satisfying `1 ≤ u i` for all `i`. -/
abbrev PosRunTuple (r : ℕ) : Type :=
  {u : Fin r → ℕ // ∀ i : Fin r, 1 ≤ u i}

namespace PosRunTuple

/-- Extensionality for `PosRunTuple`: two positive run-length tuples are equal if all their
entries agree. -/
@[ext]
theorem ext {r : ℕ} {u v : PosRunTuple r} (h : ∀ i : Fin r, u.val i = v.val i) : u = v :=
  Subtype.ext (funext h)

/-- Reindex a `PosRunTuple` along a propositional equality of lengths. -/
def cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (u : PosRunTuple r₁) : PosRunTuple r₂ :=
  ⟨fun i ↦ u.val (i.cast h.symm), fun _ ↦ u.property _⟩

@[simp]
theorem cast_rfl {r : ℕ} (u : PosRunTuple r) : u.cast rfl = u := by
  ext
  rfl

@[simp, grind =]
theorem cast_apply {r₁ r₂ : ℕ} (h : r₁ = r₂) (u : PosRunTuple r₁) (i : Fin r₂) :
    (u.cast h).val i = u.val (i.cast h.symm) :=
  rfl

/-- Uniformly add `s` to every entry of a positive run-length tuple. -/
def shift {r : ℕ} (u : PosRunTuple r) (s : ℕ) : PosRunTuple r :=
  ⟨fun i ↦ u.val i + s, fun i ↦ Nat.le_add_right_of_le (u.property i)⟩

@[simp, grind =]
theorem shift_apply {r : ℕ} (u : PosRunTuple r) (s : ℕ) (i : Fin r) :
    (u.shift s).val i = u.val i + s :=
  rfl

/-- Shifting by `s` is injective on `PosRunTuple r`. -/
theorem shift_injective {r : ℕ} (s : ℕ) :
    Function.Injective (fun u : PosRunTuple r ↦ u.shift s) := by
  intro u v h
  ext i
  exact Nat.add_right_cancel (congrArg (fun w : PosRunTuple r ↦ w.val i) h)

@[simp]
theorem shift_zero {r : ℕ} (u : PosRunTuple r) : u.shift 0 = u := by
  ext i
  exact Nat.add_zero (u.val i)

/-- Delete the `i`-th entry from a positive run-length tuple of length `r + 1`. -/
def removeIdx {r : ℕ} (u : PosRunTuple (r + 1)) (i : Fin (r + 1)) : PosRunTuple r :=
  ⟨Fin.removeNth i u.val, fun j ↦ u.property (i.succAbove j)⟩

/-- Insert a positive entry `a` (`1 ≤ a`) at position `i` of a positive run-length tuple of
length `r`. -/
def insertIdx {r : ℕ} (u : PosRunTuple r) (i : Fin (r + 1)) (a : ℕ) (ha : 1 ≤ a) :
    PosRunTuple (r + 1) :=
  ⟨Fin.insertNth i a u.val, fun j ↦ by
    refine Fin.succAboveCases i ?_ ?_ j
    · simpa using ha
    · intro k
      simpa using u.property k⟩

@[simp, grind =]
theorem removeIdx_apply {r : ℕ} (u : PosRunTuple (r + 1)) (i : Fin (r + 1)) (j : Fin r) :
    (u.removeIdx i).val j = u.val (i.succAbove j) :=
  rfl

@[simp, grind =]
theorem insertIdx_apply_same {r : ℕ} (u : PosRunTuple r) (i : Fin (r + 1)) (a : ℕ) (ha : 1 ≤ a) :
    (u.insertIdx i a ha).val i = a :=
  @Fin.insertNth_apply_same r (fun _ ↦ ℕ) i a u.val

@[simp, grind =]
theorem insertIdx_apply_succAbove {r : ℕ} (u : PosRunTuple r) (i : Fin (r + 1)) (a : ℕ)
    (ha : 1 ≤ a) (j : Fin r) :
    (u.insertIdx i a ha).val (i.succAbove j) = u.val j :=
  @Fin.insertNth_apply_succAbove r (fun _ ↦ ℕ) i a u.val j

@[simp]
theorem removeIdx_insertIdx {r : ℕ} (u : PosRunTuple r) (i : Fin (r + 1)) (a : ℕ) (ha : 1 ≤ a) :
    (u.insertIdx i a ha).removeIdx i = u := by
  ext j
  simp

@[simp]
theorem insertIdx_removeIdx {r : ℕ} (u : PosRunTuple (r + 1)) (i : Fin (r + 1)) :
    (u.removeIdx i).insertIdx i (u.val i) (u.property i) = u := by
  ext j
  refine Fin.succAboveCases i ?_ ?_ j <;> simp

@[simp]
theorem insertIdx_inj {r : ℕ} {u v : PosRunTuple r} {i : Fin (r + 1)} {a b : ℕ} {ha : 1 ≤ a}
    {hb : 1 ≤ b} :
    u.insertIdx i a ha = v.insertIdx i b hb ↔ u = v ∧ a = b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hrem := congrArg (fun w : PosRunTuple (r + 1) ↦ w.removeIdx i) h
      simpa using hrem
    · have hat := congrArg (fun w : PosRunTuple (r + 1) ↦ w.val i) h
      simpa using hat
  · rintro ⟨rfl, rfl⟩
    rfl

end PosRunTuple

end Combinatorics

namespace List

section RunSkeletonBijection

variable {α : Type*} [DecidableEq α]

/-- Extract the positive run-length tuple of a word `x : List α`, indexed by its Smirnov
skeleton `x.collapse`. -/
def runTupleOfWord (x : List α) : Combinatorics.PosRunTuple x.collapse.length :=
  ⟨fun i ↦ x.runLengths[i.val]'(by rw [runLengths_length]; exact i.isLt),
    fun i ↦ one_le_of_mem_runLengths x (getElem_mem _)⟩

/-- Entrywise evaluation of `List.runTupleOfWord`. -/
theorem runTupleOfWord_apply (x : List α) (i : Fin x.collapse.length) :
    (runTupleOfWord x).val i = x.runLengths[i.val]'(by rw [runLengths_length]; exact i.isLt) :=
  rfl

@[simp]
theorem expandRuns_runTupleOfWord (x : List α) :
    expandRuns x.collapse (runTupleOfWord x).val = x :=
  expandRuns_runLengths x

/-- Evaluating `runTupleOfWord` on `expandRuns c u.1` recovers `u` up to index cast. -/
theorem runTupleOfWord_expandRuns_apply {c : List α} (hc : c.IsChain (· ≠ ·))
    (u : Combinatorics.PosRunTuple c.length) (i : Fin (expandRuns c u.val).collapse.length) :
    (runTupleOfWord (expandRuns c u.val)).val i =
      u.val (i.cast (congrArg length (collapse_expandRuns hc u.property))) := by
  have hrl : (expandRuns c u.val).runLengths = ofFn u.val := runLengths_expandRuns hc u.property
  have hget := list_getElem_of_eq hrl (i := i.val) (by rw [runLengths_length]; exact i.isLt)
    (by rw [length_ofFn]; exact (i.cast (congrArg length (collapse_expandRuns hc u.property))).isLt)
  rw [runTupleOfWord_apply, hget]
  simp
  rfl

end RunSkeletonBijection

/-- Canonical bijection decomposing words with `r` runs into a Smirnov skeleton word of length
`r` and a positive `r`-tuple of run lengths. -/
def runSkeletonEquiv (α : Type*) [DecidableEq α] (r : ℕ) :
    WordsWithRuns α r ≃ SmirnovWordsOfLength α r × Combinatorics.PosRunTuple r where
  toFun x :=
    (⟨x.val.collapse, x.property, isChain_ne_collapse x.val⟩,
      ⟨fun i ↦ x.val.runLengths[i.val]'(by rw [runLengths_length, x.property]; exact i.isLt),
        fun i ↦ one_le_of_mem_runLengths x.val (getElem_mem _)⟩)
  invFun p :=
    ⟨expandRuns p.1.val (fun i ↦ p.2.val (i.cast p.1.property.1)), by
      rw [collapse_expandRuns p.1.property.2 (fun i ↦ p.2.property _), p.1.property.1]⟩
  left_inv x := Subtype.ext (expandRuns_runLengths x.val)
  right_inv p := by
    rcases p with ⟨c, u⟩
    refine Prod.ext (Subtype.ext ?_) (Combinatorics.PosRunTuple.ext fun i ↦ ?_)
    · exact collapse_expandRuns c.property.2 (fun j ↦ u.property _)
    · have hrl : (expandRuns c.val (fun j ↦ u.val (j.cast c.property.1))).runLengths =
          ofFn (fun j ↦ u.val (j.cast c.property.1)) :=
        runLengths_expandRuns c.property.2 (fun j ↦ u.property _)
      have hget := list_getElem_of_eq hrl (i := i.val)
        (by
          rw [runLengths_length, collapse_expandRuns c.property.2 (fun j ↦ u.property _),
            c.property.1]
          exact i.isLt)
        (by simp [c.property.1, i.isLt])
      simpa using hget

@[simp]
theorem runSkeletonEquiv_apply_fst_val {α : Type*} [DecidableEq α] (r : ℕ)
    (x : WordsWithRuns α r) : ((runSkeletonEquiv α r x).1).val = x.val.collapse :=
  rfl

@[simp]
theorem runSkeletonEquiv_apply_snd_apply {α : Type*} [DecidableEq α] (r : ℕ)
    (x : WordsWithRuns α r) (i : Fin r) :
    ((runSkeletonEquiv α r x).2).val i =
      x.val.runLengths[i.val]'(by rw [runLengths_length, x.property]; exact i.isLt) :=
  rfl

@[simp]
theorem runSkeletonEquiv_symm_apply_val {α : Type*} [DecidableEq α] (r : ℕ)
    (c : SmirnovWordsOfLength α r) (u : Combinatorics.PosRunTuple r) :
    ((runSkeletonEquiv α r).symm (c, u)).val =
      expandRuns c.val (fun i ↦ u.val (i.cast c.property.1)) :=
  rfl

section StickyOperations

variable {α : Type*}

/-- A single sticky insertion (duplication) step duplicating one existing character in place. -/
inductive SingleStickyInsStep : List α → List α → Prop
  /-- Duplicate the head character `a` of `a :: w`. -/
  | here (a : α) (w : List α) : SingleStickyInsStep (a :: w) (a :: a :: w)
  /-- Perform a sticky insertion step inside the tail of `b :: u`. -/
  | cons (b : α) {u v : List α} (h : SingleStickyInsStep u v) :
      SingleStickyInsStep (b :: u) (b :: v)

/-- The source list of a single sticky insertion step is nonempty. -/
theorem SingleStickyInsStep.ne_nil {u v : List α} (h : SingleStickyInsStep u v) :
    u ≠ [] := by
  cases h <;> simp

/-- A single sticky insertion step preserves `head?`. -/
theorem SingleStickyInsStep.head?_eq {u v : List α} (h : SingleStickyInsStep u v) :
    v.head? = u.head? := by
  cases h <;> rfl

/-- A single sticky insertion step preserves `List.collapse`. -/
theorem SingleStickyInsStep.collapse_eq [DecidableEq α] {u v : List α}
    (h : SingleStickyInsStep u v) : v.collapse = u.collapse := by
  induction h with
  | here a w => simp
  | @cons b u' v' h' ih =>
    have hhead : v'.head? = u'.head? := h'.head?_eq
    cases u' with
    | nil =>
      have hv : v' = [] := head?_eq_none_iff.mp hhead
      rw [hv]
    | cons c t =>
      rw [head?_cons] at hhead
      cases v' with
      | nil => simp at hhead
      | cons d t' =>
        rw [head?_cons, Option.some.injEq] at hhead
        subst d
        simp only [collapse_cons_cons, ih]

/-- Prepending a prefix `p` preserves a single sticky insertion step. -/
theorem SingleStickyInsStep.append_left (p : List α) {u v : List α}
    (h : SingleStickyInsStep u v) : SingleStickyInsStep (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons x p ih => exact .cons x ih

/-- Appending a suffix `q` preserves a single sticky insertion step. -/
theorem SingleStickyInsStep.append_right {u v : List α} (h : SingleStickyInsStep u v)
    (q : List α) : SingleStickyInsStep (u ++ q) (v ++ q) := by
  induction h with
  | here a w => exact .here a (w ++ q)
  | cons b _ ih => exact .cons b ih

/-- A single sticky deletion (deduplication) step removing one duplicate of an adjacent equal
pair, defined as the converse of `List.SingleStickyInsStep`. -/
def SingleStickyDelStep (u v : List α) : Prop :=
  SingleStickyInsStep v u

/-- Definitional unfolding of `List.SingleStickyDelStep`. -/
theorem singleStickyDelStep_def (u v : List α) :
    SingleStickyDelStep u v ↔ SingleStickyInsStep v u :=
  Iff.rfl

/-- A single sticky deletion step preserves `head?`. -/
theorem SingleStickyDelStep.head?_eq {u v : List α} (h : SingleStickyDelStep u v) :
    v.head? = u.head? :=
  (SingleStickyInsStep.head?_eq h).symm

/-- A single sticky deletion step preserves `List.collapse`. -/
theorem SingleStickyDelStep.collapse_eq [DecidableEq α] {u v : List α}
    (h : SingleStickyDelStep u v) : v.collapse = u.collapse :=
  (SingleStickyInsStep.collapse_eq h).symm

/-- Predicate asserting that word `u` transforms into word `v` via `k` sticky insertion
steps. -/
inductive HasStickyInsSeq : List α → List α → ℕ → Prop
  /-- Zero sticky insertions transform any word `u` into itself. -/
  | refl (u : List α) : HasStickyInsSeq u u 0
  /-- One sticky insertion from `u` to `v` followed by `k` sticky insertions from `v` to `w`. -/
  | step {u v w : List α} {k : ℕ} (hstep : SingleStickyInsStep u v)
      (hrest : HasStickyInsSeq v w k) : HasStickyInsSeq u w (k + 1)

@[simp, grind =]
theorem hasStickyInsSeq_zero_iff {u v : List α} : HasStickyInsSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasStickyInsSeq.refl u⟩

@[grind =]
theorem hasStickyInsSeq_succ_iff {u w : List α} {k : ℕ} :
    HasStickyInsSeq u w (k + 1) ↔ ∃ v : List α, SingleStickyInsStep u v ∧ HasStickyInsSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasStickyInsSeq.step hs hr⟩

/-- Prepending a common head symbol `a` preserves any `k`-step sticky insertion sequence. -/
theorem HasStickyInsSeq.cons (a : α) {u v : List α} {k : ℕ} (h : HasStickyInsSeq u v k) :
    HasStickyInsSeq (a :: u) (a :: v) k := by
  induction h with
  | refl u => exact .refl _
  | step hstep _ ih => exact .step (.cons a hstep) ih

/-- Appending a single sticky insertion step at the end of a `k`-step sticky insertion
sequence. -/
theorem HasStickyInsSeq.snoc {u v w : List α} {k : ℕ} (h : HasStickyInsSeq u v k)
    (hstep : SingleStickyInsStep v w) : HasStickyInsSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hfirst _ ih => exact .step hfirst (ih hstep)

/-- Concatenating two sticky insertion sequences adds their step counts. -/
theorem HasStickyInsSeq.trans {u v w : List α} {k₁ k₂ : ℕ} (h₁ : HasStickyInsSeq u v k₁)
    (h₂ : HasStickyInsSeq v w k₂) : HasStickyInsSeq u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih =>
    rw [Nat.succ_add]
    exact .step hstep (ih h₂)

/-- Prepending a prefix `p` preserves any `k`-step sticky insertion sequence. -/
theorem HasStickyInsSeq.append_left (p : List α) {u v : List α} {k : ℕ}
    (h : HasStickyInsSeq u v k) : HasStickyInsSeq (p ++ u) (p ++ v) k := by
  induction p with
  | nil => exact h
  | cons a p ih => exact ih.cons a

/-- Appending a suffix `q` preserves any `k`-step sticky insertion sequence. -/
theorem HasStickyInsSeq.append_right {u v : List α} {k : ℕ} (h : HasStickyInsSeq u v k)
    (q : List α) : HasStickyInsSeq (u ++ q) (v ++ q) k := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (hstep.append_right q) ih

/-- Any sticky insertion sequence preserves `List.collapse`. -/
theorem HasStickyInsSeq.collapse_eq [DecidableEq α] {u v : List α} {k : ℕ}
    (h : HasStickyInsSeq u v k) : v.collapse = u.collapse := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih => exact ih.trans hstep.collapse_eq

/-- Predicate asserting that word `u` transforms into word `v` via `k` sticky deletion
steps. -/
inductive HasStickyDelSeq : List α → List α → ℕ → Prop
  /-- Zero sticky deletions transform any word `u` into itself. -/
  | refl (u : List α) : HasStickyDelSeq u u 0
  /-- One sticky deletion from `u` to `v` followed by `k` sticky deletions from `v` to `w`. -/
  | step {u v w : List α} {k : ℕ} (hstep : SingleStickyDelStep u v)
      (hrest : HasStickyDelSeq v w k) : HasStickyDelSeq u w (k + 1)

@[simp, grind =]
theorem hasStickyDelSeq_zero_iff {u v : List α} : HasStickyDelSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasStickyDelSeq.refl u⟩

@[grind =]
theorem hasStickyDelSeq_succ_iff {u w : List α} {k : ℕ} :
    HasStickyDelSeq u w (k + 1) ↔ ∃ v : List α, SingleStickyDelStep u v ∧ HasStickyDelSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasStickyDelSeq.step hs hr⟩

/-- Appending a single sticky deletion step at the end of a `k`-step sticky deletion
sequence. -/
theorem HasStickyDelSeq.snoc {u v w : List α} {k : ℕ} (h : HasStickyDelSeq u v k)
    (hstep : SingleStickyDelStep v w) : HasStickyDelSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hfirst _ ih => exact .step hfirst (ih hstep)

/-- A `k`-step sticky deletion sequence from `u` to `v` is equivalent to a `k`-step sticky
insertion sequence from `v` to `u`. -/
theorem hasStickyDelSeq_iff_hasStickyInsSeq_symm {u v : List α} {k : ℕ} :
    HasStickyDelSeq u v k ↔ HasStickyInsSeq v u k := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hstep _ ih => exact ih.snoc hstep
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hstep _ ih => exact ih.snoc hstep

/-- Prepending a common head symbol `a` preserves any `k`-step sticky deletion sequence. -/
theorem HasStickyDelSeq.cons (a : α) {u v : List α} {k : ℕ} (h : HasStickyDelSeq u v k) :
    HasStickyDelSeq (a :: u) (a :: v) k :=
  hasStickyDelSeq_iff_hasStickyInsSeq_symm.mpr
    ((hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp h).cons a)

/-- Concatenating two sticky deletion sequences adds their step counts. -/
theorem HasStickyDelSeq.trans {u v w : List α} {k₁ k₂ : ℕ} (h₁ : HasStickyDelSeq u v k₁)
    (h₂ : HasStickyDelSeq v w k₂) : HasStickyDelSeq u w (k₁ + k₂) :=
  Nat.add_comm k₂ k₁ ▸ hasStickyDelSeq_iff_hasStickyInsSeq_symm.mpr
    ((hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp h₂).trans
      (hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp h₁))

/-- Any sticky deletion sequence preserves `List.collapse`. -/
theorem HasStickyDelSeq.collapse_eq [DecidableEq α] {u v : List α} {k : ℕ}
    (h : HasStickyDelSeq u v k) : v.collapse = u.collapse :=
  (hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp h).collapse_eq.symm

/-- Operational reachability in the `(t, s)` sticky insertion-deletion channel: `y` is reachable
from `x` using at most `t` sticky insertions followed by at most `s` sticky deletions. -/
def IsStickyInsdelReachable (t s : ℕ) (x y : List α) : Prop :=
  ∃ (t' s' : ℕ) (z : List α), t' ≤ t ∧ s' ≤ s ∧ HasStickyInsSeq x z t' ∧ HasStickyDelSeq z y s'

/-- Definitional unfolding of `List.IsStickyInsdelReachable`. -/
theorem isStickyInsdelReachable_def (t s : ℕ) (x y : List α) :
    IsStickyInsdelReachable t s x y ↔
      ∃ (t' s' : ℕ) (z : List α),
        t' ≤ t ∧ s' ≤ s ∧ HasStickyInsSeq x z t' ∧ HasStickyDelSeq z y s' :=
  Iff.rfl

@[simp]
theorem isStickyInsdelReachable_self (t s : ℕ) (x : List α) :
    IsStickyInsdelReachable t s x x :=
  ⟨0, 0, x, Nat.zero_le _, Nat.zero_le _, .refl x, .refl x⟩

/-- Sticky insertion-deletion reachability preserves `List.collapse`. -/
theorem IsStickyInsdelReachable.collapse_eq [DecidableEq α] {t s : ℕ} {x y : List α}
    (h : IsStickyInsdelReachable t s x y) : y.collapse = x.collapse := by
  rcases h with ⟨_, _, z, _, _, hxz, hzy⟩
  exact hzy.collapse_eq.trans hxz.collapse_eq

/-- Monotonicity of `List.IsStickyInsdelReachable` in the insertion and deletion budgets. -/
theorem IsStickyInsdelReachable.mono {t₁ t₂ s₁ s₂ : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂)
    {x y : List α} (h : IsStickyInsdelReachable t₁ s₁ x y) :
    IsStickyInsdelReachable t₂ s₂ x y := by
  rcases h with ⟨t', s', z, ht', hs', hxz, hzy⟩
  exact ⟨t', s', z, ht'.trans ht, hs'.trans hs, hxz, hzy⟩

/-- Reversing `(t, s)` sticky reachability swaps the insertion and deletion budgets. -/
theorem IsStickyInsdelReachable.symm {t s : ℕ} {x y : List α}
    (h : IsStickyInsdelReachable t s x y) : IsStickyInsdelReachable s t y x := by
  rcases h with ⟨t', s', z, ht', hs', hxz, hzy⟩
  exact ⟨s', t', z, hs', ht', hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp hzy,
    hasStickyDelSeq_iff_hasStickyInsSeq_symm.mpr hxz⟩

end StickyOperations

end List

namespace Combinatorics

section AsymmetricBalls

/-- The `(t, s)` asymmetric run-length error ball around `u : PosRunTuple r`, consisting of all
positive run-length tuples `v` obtained from `u` by at most `s` total run-length decrements
and at most `t` total run-length increments. -/
def asymBall (t s : ℕ) {r : ℕ} (u : PosRunTuple r) : Finset (PosRunTuple r) :=
  ((Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (u.val i + t)).attach.map
    (⟨fun f ↦ ⟨f.val, fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp f.property i)).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun w : PosRunTuple r ↦ w.val) h)⟩ :
        {f : Fin r → ℕ // f ∈ Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (u.val i + t)} ↪
          PosRunTuple r)).filter
    fun v ↦ (∑ i : Fin r, (u.val i - v.val i)) ≤ s ∧ (∑ i : Fin r, (v.val i - u.val i)) ≤ t

/-- Definitional unfolding of `Combinatorics.asymBall`. -/
theorem asymBall_def (t s : ℕ) {r : ℕ} (u : PosRunTuple r) :
    asymBall t s u =
      ((Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (u.val i + t)).attach.map
        (⟨fun f ↦ ⟨f.val, fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp f.property i)).1⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun w : PosRunTuple r ↦ w.val) h)⟩ :
            {f : Fin r → ℕ // f ∈ Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (u.val i + t)} ↪
              PosRunTuple r)).filter
        fun v ↦ (∑ i : Fin r, (u.val i - v.val i)) ≤ s ∧ (∑ i : Fin r, (v.val i - u.val i)) ≤ t :=
  rfl

@[simp, grind =]
theorem mem_asymBall_iff (t s : ℕ) {r : ℕ} (u v : PosRunTuple r) :
    v ∈ asymBall t s u ↔
      (∑ i : Fin r, (u.val i - v.val i)) ≤ s ∧ (∑ i : Fin r, (v.val i - u.val i)) ≤ t := by
  rw [asymBall, Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_attach, true_and, Subtype.exists, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _, rfl⟩, h⟩
    exact h
  · rintro ⟨hs, ht⟩
    refine ⟨⟨v.val, fun i ↦ ⟨v.property i, ?_⟩, rfl⟩, hs, ht⟩
    have hle : v.val i - u.val i ≤ ∑ j : Fin r, (v.val j - u.val j) :=
      Finset.single_le_sum (f := fun j ↦ v.val j - u.val j) (fun j _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega

/-- Integer positive-part characterization of membership in `Combinatorics.asymBall`. -/
theorem mem_asymBall_iff_int (t s : ℕ) {r : ℕ} (u v : PosRunTuple r) :
    v ∈ asymBall t s u ↔
      (∑ i : Fin r, max (0 : ℤ) ((u.val i : ℤ) - (v.val i : ℤ))) ≤ (s : ℤ) ∧
        (∑ i : Fin r, max (0 : ℤ) ((v.val i : ℤ) - (u.val i : ℤ))) ≤ (t : ℤ) := by
  rw [mem_asymBall_iff]
  have hsum1 :
      ((∑ i : Fin r, (u.val i - v.val i) : ℕ) : ℤ) =
        ∑ i : Fin r, max (0 : ℤ) ((u.val i : ℤ) - (v.val i : ℤ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  have hsum2 :
      ((∑ i : Fin r, (v.val i - u.val i) : ℕ) : ℤ) =
        ∑ i : Fin r, max (0 : ℤ) ((v.val i : ℤ) - (u.val i : ℤ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  rw [← Nat.cast_le (α := ℤ), ← Nat.cast_le (α := ℤ), hsum1, hsum2]

/-- Every positive run-length tuple belongs to its own `(t, s)` asymmetric error ball. -/
theorem self_mem_asymBall (t s : ℕ) {r : ℕ} (u : PosRunTuple r) :
    u ∈ asymBall t s u := by
  simp [mem_asymBall_iff]

/-- Monotonicity of `Combinatorics.asymBall` in the insertion and deletion budgets. -/
theorem asymBall_mono {t₁ t₂ s₁ s₂ : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) {r : ℕ}
    (u : PosRunTuple r) : asymBall t₁ s₁ u ⊆ asymBall t₂ s₂ u := by
  intro v hv
  rw [mem_asymBall_iff] at hv ⊢
  exact ⟨hv.1.trans hs, hv.2.trans ht⟩

/-- Symmetry of membership in `Combinatorics.asymBall` under swapping `t` and `s`. -/
theorem mem_asymBall_symm (t s : ℕ) {r : ℕ} (u v : PosRunTuple r) :
    v ∈ asymBall t s u ↔ u ∈ asymBall s t v := by
  simp [mem_asymBall_iff, and_comm]

/-- Reindexing both center and point along a length equality preserves `asymBall` membership. -/
theorem mem_asymBall_cast_iff {t s r₁ r₂ : ℕ} (h : r₁ = r₂) (u v : PosRunTuple r₁) :
    v.cast h ∈ asymBall t s (u.cast h) ↔ v ∈ asymBall t s u := by
  subst h
  simp

/-- Reindexing the center along a length equality preserves the cardinality of `asymBall`. -/
theorem card_asymBall_cast {t s r₁ r₂ : ℕ} (h : r₁ = r₂) (u : PosRunTuple r₁) :
    #(asymBall t s (u.cast h)) = #(asymBall t s u) := by
  subst h
  simp

end AsymmetricBalls

end Combinatorics

namespace List

section StickyBallCharacterization

variable {α : Type*} [DecidableEq α]

/-- The `(t, s)` sticky insertion-deletion error ball centered at `x : List α`, defined as the
image of `Combinatorics.asymBall t s (runTupleOfWord x)` under run expansion along
`x.collapse`. -/
def stickyInsdelBall (t s : ℕ) (x : List α) : Finset (List α) :=
  (Combinatorics.asymBall t s (runTupleOfWord x)).image fun v ↦ expandRuns x.collapse v.val

/-- Definitional unfolding of `List.stickyInsdelBall`. -/
theorem stickyInsdelBall_def (t s : ℕ) (x : List α) :
    stickyInsdelBall t s x =
      (Combinatorics.asymBall t s (runTupleOfWord x)).image fun v ↦ expandRuns x.collapse v.val :=
  rfl

@[simp]
theorem mem_stickyInsdelBall_iff (t s : ℕ) (x y : List α) :
    y ∈ stickyInsdelBall t s x ↔
      ∃ v ∈ Combinatorics.asymBall t s (runTupleOfWord x), expandRuns x.collapse v.val = y := by
  simp [stickyInsdelBall]

/-- Every word `x` belongs to its own `(t, s)` sticky insertion-deletion error ball. -/
theorem self_mem_stickyInsdelBall (t s : ℕ) (x : List α) :
    x ∈ stickyInsdelBall t s x := by
  rw [mem_stickyInsdelBall_iff]
  exact ⟨runTupleOfWord x, Combinatorics.self_mem_asymBall t s _, expandRuns_runTupleOfWord x⟩

/-- Monotonicity of `List.stickyInsdelBall` in the insertion and deletion budgets. -/
theorem stickyInsdelBall_mono {t₁ t₂ s₁ s₂ : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) (x : List α) :
    stickyInsdelBall t₁ s₁ x ⊆ stickyInsdelBall t₂ s₂ x := by
  intro y hy
  rw [mem_stickyInsdelBall_iff] at hy ⊢
  rcases hy with ⟨v, hv, rfl⟩
  exact ⟨v, Combinatorics.asymBall_mono ht hs _ hv, rfl⟩

private theorem expandRuns_collapse_injective (x : List α) :
    Function.Injective (fun v : Combinatorics.PosRunTuple x.collapse.length ↦
      expandRuns x.collapse v.val) := by
  intro v₁ v₂ h
  have hrl₁ := runLengths_expandRuns (isChain_ne_collapse x) v₁.property
  have hrl₂ := runLengths_expandRuns (isChain_ne_collapse x) v₂.property
  have hrl_eq : (expandRuns x.collapse v₁.val).runLengths =
      (expandRuns x.collapse v₂.val).runLengths := congrArg runLengths h
  rw [hrl₁, hrl₂] at hrl_eq
  ext i
  have hget := list_getElem_of_eq hrl_eq (i := i.val) (by simp) (by simp)
  simpa using hget

/-- Every word in `stickyInsdelBall t s x` has the same Smirnov collapse as `x`. -/
theorem collapse_eq_of_mem_stickyInsdelBall {t s : ℕ} {x y : List α}
    (hy : y ∈ stickyInsdelBall t s x) : y.collapse = x.collapse := by
  rw [mem_stickyInsdelBall_iff] at hy
  rcases hy with ⟨v, _, rfl⟩
  exact collapse_expandRuns (isChain_ne_collapse x) v.property

omit [DecidableEq α] in
private theorem hasStickyInsSeq_replicate_add (k d : ℕ) (a : α) :
    HasStickyInsSeq (replicate (k + 1) a) (replicate (k + 1 + d) a) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : SingleStickyInsStep (replicate (k + 1 + d) a) (replicate (k + 1 + d + 1) a) := by
      have heq1 : replicate (k + 1 + d) a = a :: replicate (k + d) a := by
        rw [show k + 1 + d = (k + d) + 1 by omega, replicate_succ]
      have heq2 : replicate (k + 1 + d + 1) a = a :: a :: replicate (k + d) a := by
        rw [show k + 1 + d + 1 = (k + d) + 2 by omega, replicate_succ, replicate_succ]
      rw [heq1, heq2]
      exact .here a (replicate (k + d) a)
    exact ih.snoc hstep

omit [DecidableEq α] in
private theorem hasStickyInsSeq_expandRuns_of_le (c : List α) {ρ₁ ρ₂ : Fin c.length → ℕ}
    (hpos : ∀ i, 1 ≤ ρ₁ i) (hle : ∀ i, ρ₁ i ≤ ρ₂ i) :
    HasStickyInsSeq (expandRuns c ρ₁) (expandRuns c ρ₂) (∑ i : Fin c.length, (ρ₂ i - ρ₁ i)) := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [expandRuns_cons, expandRuns_cons]
    simp only [length_cons]
    rw [Fin.sum_univ_succ]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hpos 0)
    have h0_le : ρ₁ 0 ≤ ρ₂ 0 := hle 0
    have hd : ρ₁ 0 + (ρ₂ 0 - ρ₁ 0) = ρ₂ 0 := by omega
    have hrep : HasStickyInsSeq (replicate (ρ₁ 0) a) (replicate (ρ₂ 0) a) (ρ₂ 0 - ρ₁ 0) := by
      have hraw := hasStickyInsSeq_replicate_add k (ρ₂ 0 - ρ₁ 0) a
      have hk' : k + 1 = ρ₁ 0 := by omega
      rw [hk', hd] at hraw
      exact hraw
    exact (hrep.append_right _).trans
      ((ih (fun i ↦ hpos i.succ) (fun i ↦ hle i.succ)).append_left _)

private inductive ListAddOneAt : List ℕ → List ℕ → Prop
  | here (k : ℕ) (ks : List ℕ) : ListAddOneAt (k :: ks) ((k + 1) :: ks)
  | cons (k : ℕ) {ks₁ ks₂ : List ℕ} (h : ListAddOneAt ks₁ ks₂) : ListAddOneAt (k :: ks₁) (k :: ks₂)

private theorem ListAddOneAt.length_eq {l₁ l₂ : List ℕ} (h : ListAddOneAt l₁ l₂) :
    l₂.length = l₁.length := by
  induction h with
  | here _ _ => rfl
  | cons _ _ ih => simp [ih]

private theorem ListAddOneAt.exists_index {l₁ l₂ : List ℕ} (h : ListAddOneAt l₁ l₂) :
    ∃ idx : Fin l₁.length, ∀ j : Fin l₁.length,
      l₁[j.val] ≤ l₂[j.val]'(by rw [h.length_eq]; exact j.isLt) ∧
        l₂[j.val]'(by rw [h.length_eq]; exact j.isLt) - l₁[j.val] = if j = idx then 1 else 0 := by
  induction h with
  | here k ks =>
    refine ⟨⟨0, by simp⟩, fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ m =>
      have hne : m.succ ≠ (0 : Fin (ks.length + 1)) := Fin.succ_ne_zero m
      simp [hne]
  | cons k h' ih =>
    rcases ih with ⟨idx', hidx'⟩
    refine ⟨idx'.succ, fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero =>
      have hne : (0 : Fin (_ + 1)) ≠ idx'.succ := (Fin.succ_ne_zero idx').symm
      simp [hne]
    | succ m =>
      have hm := hidx' m
      simpa [Fin.succ_inj] using hm

private theorem SingleStickyInsStep.runLengths_add_one {u v : List α}
    (h : SingleStickyInsStep u v) : ListAddOneAt u.runLengths v.runLengths := by
  induction h with
  | here a w =>
    have hne : (a :: w).runLengths ≠ [] := by simp
    rcases exists_cons_of_ne_nil hne with ⟨k, ks, hks⟩
    rw [runLengths_cons_cons, ite_eq_left rfl, hks]
    exact .here k ks
  | @cons b u' v' h' ih =>
    rcases exists_cons_of_ne_nil h'.ne_nil with ⟨a, w, hu_eq⟩
    have hv_head : v'.head? = some a := by
      have hh := h'.head?_eq
      rw [hu_eq, head?_cons] at hh
      exact hh
    cases v' with
    | nil => simp at hv_head
    | cons a' w' =>
      rw [head?_cons, Option.some.injEq] at hv_head
      subst a'
      rw [hu_eq] at ih ⊢
      by_cases hba : b = a
      · subst hba
        have hne_u : (b :: w).runLengths ≠ [] := by simp
        rcases exists_cons_of_ne_nil hne_u with ⟨k, ks, hks⟩
        have hne_v : (b :: w').runLengths ≠ [] := by simp
        rcases exists_cons_of_ne_nil hne_v with ⟨k', ks', hks'⟩
        rw [runLengths_cons_cons, ite_eq_left rfl, hks,
          runLengths_cons_cons, ite_eq_left rfl, hks']
        rw [hks, hks'] at ih
        cases ih with
        | here _ _ => exact .here (k + 1) ks
        | cons _ htail => exact .cons (k + 1) htail
      · rw [runLengths_cons_cons, ite_eq_right hba,
          runLengths_cons_cons, ite_eq_right hba]
        exact .cons 1 ih

private theorem hasStickyInsSeq_runTuple_bound {x z : List α} {t' : ℕ}
    (h : HasStickyInsSeq x z t') :
    ∃ hcol : z.collapse = x.collapse,
      (∀ i : Fin x.collapse.length,
        (runTupleOfWord x).val i ≤ (runTupleOfWord z).val (i.cast (congrArg length hcol.symm))) ∧
      (∑ i : Fin x.collapse.length,
        ((runTupleOfWord z).val (i.cast (congrArg length hcol.symm)) -
          (runTupleOfWord x).val i)) = t' := by
  induction h with
  | refl u =>
    refine ⟨rfl, fun _ ↦ le_rfl, ?_⟩
    simp
  | @step u v w k huv hvw ih =>
    rcases ih with ⟨hcol_vw, hle_vw, hsum_vw⟩
    have hcol_uv : v.collapse = u.collapse := huv.collapse_eq
    have hcol_uw : w.collapse = u.collapse := hcol_vw.trans hcol_uv
    rcases huv.runLengths_add_one.exists_index with ⟨idx_rl, hidx_rl⟩
    let idx : Fin u.collapse.length := idx_rl.cast (runLengths_length u)
    have hle_uv : ∀ i : Fin u.collapse.length,
        (runTupleOfWord u).val i ≤ (runTupleOfWord v).val (i.cast (congrArg length hcol_uv.symm)) :=
      fun i ↦ (hidx_rl (i.cast (runLengths_length u).symm)).1
    have hsum_uv :
        (∑ i : Fin u.collapse.length,
          ((runTupleOfWord v).val (i.cast (congrArg length hcol_uv.symm)) -
            (runTupleOfWord u).val i)) = 1 := by
      rw [Finset.sum_eq_single idx]
      · have h1 := (hidx_rl idx_rl).2
        simp only [ite_true] at h1
        exact h1
      · intro j _ hj
        have hj' : j.cast (runLengths_length u).symm ≠ idx_rl := by
          intro heq
          apply hj
          ext
          have hval : j.val = idx_rl.val := congrArg Fin.val heq
          exact hval
        have h0 := (hidx_rl (j.cast (runLengths_length u).symm)).2
        simp only [ite_eq_right hj'] at h0
        exact h0
      · intro hmem
        exact absurd (Finset.mem_univ idx) hmem
    have hle_uw : ∀ i : Fin u.collapse.length,
        (runTupleOfWord u).val i ≤
          (runTupleOfWord w).val (i.cast (congrArg length hcol_uw.symm)) := by
      intro i
      have h1 := hle_uv i
      have h2 := hle_vw (i.cast (congrArg length hcol_uv.symm))
      have hcast :
          (i.cast (congrArg length hcol_uv.symm)).cast (congrArg length hcol_vw.symm) =
            i.cast (congrArg length hcol_uw.symm) := rfl
      rw [hcast] at h2
      exact h1.trans h2
    have hsum_uw :
        (∑ i : Fin u.collapse.length,
          ((runTupleOfWord w).val (i.cast (congrArg length hcol_uw.symm)) -
            (runTupleOfWord u).val i)) = k + 1 := by
      have hsplit :
          (∑ i : Fin u.collapse.length,
            ((runTupleOfWord w).val (i.cast (congrArg length hcol_uw.symm)) -
              (runTupleOfWord u).val i)) =
          (∑ i : Fin u.collapse.length,
            ((runTupleOfWord v).val (i.cast (congrArg length hcol_uv.symm)) -
              (runTupleOfWord u).val i)) +
          (∑ i : Fin u.collapse.length,
            ((runTupleOfWord w).val (i.cast (congrArg length hcol_uw.symm)) -
              (runTupleOfWord v).val (i.cast (congrArg length hcol_uv.symm)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := hle_uv i
        have h2 := hle_vw (i.cast (congrArg length hcol_uv.symm))
        have hcast :
            (i.cast (congrArg length hcol_uv.symm)).cast (congrArg length hcol_vw.symm) =
              i.cast (congrArg length hcol_uw.symm) := rfl
        rw [hcast] at h2
        omega
      have hreindex :
          (∑ i : Fin u.collapse.length,
            ((runTupleOfWord w).val (i.cast (congrArg length hcol_uw.symm)) -
              (runTupleOfWord v).val (i.cast (congrArg length hcol_uv.symm)))) =
          ∑ j : Fin v.collapse.length,
            ((runTupleOfWord w).val (j.cast (congrArg length hcol_vw.symm)) -
              (runTupleOfWord v).val j) := by
        refine Fintype.sum_equiv (finCongr (congrArg length hcol_uv.symm)) _ _ fun i ↦ ?_
        rfl
      rw [hsplit, hsum_uv, hreindex, hsum_vw, Nat.add_comm]
    exact ⟨hcol_uw, hle_uw, hsum_uw⟩

omit [DecidableEq α] in
private theorem expandRuns_cast {c₁ c₂ : List α} (h : c₁ = c₂)
    (u : Combinatorics.PosRunTuple c₁.length) :
    expandRuns c₂ (u.cast (congrArg length h)).val = expandRuns c₁ u.val := by
  subst h
  simp

/-- Operational characterization of `List.stickyInsdelBall`: a word `y` lies in
`stickyInsdelBall t s x` if and only if `y` is reachable from `x` by at most `t` sticky
insertions followed by at most `s` sticky deletions. -/
theorem mem_stickyInsdelBall_iff_isStickyInsdelReachable (t s : ℕ) (x y : List α) :
    y ∈ stickyInsdelBall t s x ↔ IsStickyInsdelReachable t s x y := by
  constructor
  · intro hy
    rw [mem_stickyInsdelBall_iff] at hy
    rcases hy with ⟨v, hv, rfl⟩
    rw [Combinatorics.mem_asymBall_iff] at hv
    rcases hv with ⟨hs_sum, ht_sum⟩
    let u := runTupleOfWord x
    let w : Combinatorics.PosRunTuple x.collapse.length :=
      ⟨fun i ↦ max (u.val i) (v.val i), fun i ↦ (u.property i).trans (Nat.le_max_left _ _)⟩
    let z := expandRuns x.collapse w.val
    let t' := ∑ i : Fin x.collapse.length, (w.val i - u.val i)
    let s' := ∑ i : Fin x.collapse.length, (w.val i - v.val i)
    have ht'_le : t' ≤ t := by
      have heq : t' = ∑ i : Fin x.collapse.length, (v.val i - u.val i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; omega
      rw [heq]; exact ht_sum
    have hs'_le : s' ≤ s := by
      have heq : s' = ∑ i : Fin x.collapse.length, (u.val i - v.val i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; omega
      rw [heq]; exact hs_sum
    have hxz : HasStickyInsSeq x z t' := by
      have hraw := hasStickyInsSeq_expandRuns_of_le x.collapse u.property
        (fun i ↦ Nat.le_max_left (u.val i) (v.val i))
      simpa only [u, expandRuns_runTupleOfWord] using hraw
    have hyz : HasStickyInsSeq (expandRuns x.collapse v.val) z s' :=
      hasStickyInsSeq_expandRuns_of_le x.collapse v.property
        (fun i ↦ Nat.le_max_right (u.val i) (v.val i))
    exact ⟨t', s', z, ht'_le, hs'_le, hxz,
      hasStickyDelSeq_iff_hasStickyInsSeq_symm.mpr hyz⟩
  · rintro ⟨t', s', z, ht', hs', hxz, hzy⟩
    rcases hasStickyInsSeq_runTuple_bound hxz with ⟨hcol_xz, hle_xz, hsum_xz⟩
    rcases hasStickyInsSeq_runTuple_bound (hasStickyDelSeq_iff_hasStickyInsSeq_symm.mp hzy)
      with ⟨hcol_yz, hle_yz, hsum_yz⟩
    have hcol_yx : y.collapse = x.collapse := hcol_yz.symm.trans hcol_xz
    let v : Combinatorics.PosRunTuple x.collapse.length :=
      (runTupleOfWord y).cast (congrArg length hcol_yx)
    rw [mem_stickyInsdelBall_iff]
    refine ⟨v, ?_,
      (expandRuns_cast hcol_yx (runTupleOfWord y)).trans (expandRuns_runTupleOfWord y)⟩
    rw [Combinatorics.mem_asymBall_iff]
    refine ⟨?_, ?_⟩
    · have hle_term : ∀ i : Fin x.collapse.length,
          (runTupleOfWord x).val i - v.val i ≤
            (runTupleOfWord z).val (i.cast (congrArg length hcol_xz.symm)) -
              (runTupleOfWord y).val (i.cast (congrArg length hcol_yx.symm)) := by
        intro i
        have h1 := hle_xz i
        have h2 := hle_yz (i.cast (congrArg length hcol_yx.symm))
        have hcast :
            (i.cast (congrArg length hcol_yx.symm)).cast (congrArg length hcol_yz.symm) =
              i.cast (congrArg length hcol_xz.symm) := rfl
        rw [hcast] at h2
        dsimp only [v, Combinatorics.PosRunTuple.cast_apply]
        omega
      have hreindex :
          (∑ i : Fin x.collapse.length,
            ((runTupleOfWord z).val (i.cast (congrArg length hcol_xz.symm)) -
              (runTupleOfWord y).val (i.cast (congrArg length hcol_yx.symm)))) =
          ∑ j : Fin y.collapse.length,
            ((runTupleOfWord z).val (j.cast (congrArg length hcol_yz.symm)) -
              (runTupleOfWord y).val j) := by
        refine Fintype.sum_equiv (finCongr (congrArg length hcol_yx.symm)) _ _ fun i ↦ ?_
        rfl
      exact (Finset.sum_le_sum fun i _ ↦ hle_term i).trans
        ((hreindex.trans hsum_yz).trans_le hs')
    · have hle_term : ∀ i : Fin x.collapse.length,
          v.val i - (runTupleOfWord x).val i ≤
            (runTupleOfWord z).val (i.cast (congrArg length hcol_xz.symm)) -
              (runTupleOfWord x).val i := by
        intro i
        have h1 := hle_xz i
        have h2 := hle_yz (i.cast (congrArg length hcol_yx.symm))
        have hcast :
            (i.cast (congrArg length hcol_yx.symm)).cast (congrArg length hcol_yz.symm) =
              i.cast (congrArg length hcol_xz.symm) := rfl
        rw [hcast] at h2
        dsimp only [v, Combinatorics.PosRunTuple.cast_apply]
        omega
      exact (Finset.sum_le_sum fun i _ ↦ hle_term i).trans (hsum_xz.trans_le ht')

/-- The cardinality of `stickyInsdelBall t s x` equals the cardinality of the asymmetric
run-length ball around `runTupleOfWord x`. -/
theorem card_stickyInsdelBall_eq (t s : ℕ) (x : List α) :
    #(stickyInsdelBall t s x) = #(Combinatorics.asymBall t s (runTupleOfWord x)) :=
  Finset.card_image_of_injective _ (expandRuns_collapse_injective x)

/-- Exact intersection cardinality of two sticky insertion-deletion balls: `0` when the centers
have distinct Smirnov collapses, and the intersection cardinality of the corresponding
asymmetric run-length balls when `x.collapse = y.collapse`. -/
theorem card_stickyInsdelBall_inter_eq (t₁ s₁ t₂ s₂ : ℕ) (x y : List α) :
    #(stickyInsdelBall t₁ s₁ x ∩ stickyInsdelBall t₂ s₂ y) =
      if h : x.collapse = y.collapse then
        #(Combinatorics.asymBall t₁ s₁ (runTupleOfWord x) ∩
          Combinatorics.asymBall t₂ s₂ ((runTupleOfWord y).cast (congrArg length h.symm)))
      else 0 := by
  split_ifs with h
  · have hinter :
        stickyInsdelBall t₁ s₁ x ∩ stickyInsdelBall t₂ s₂ y =
          (Combinatorics.asymBall t₁ s₁ (runTupleOfWord x) ∩
            Combinatorics.asymBall t₂ s₂ ((runTupleOfWord y).cast (congrArg length h.symm))).image
            fun w ↦ expandRuns x.collapse w.val := by
      ext z
      simp only [Finset.mem_inter, mem_stickyInsdelBall_iff, Finset.mem_image]
      constructor
      · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw₂_eq⟩⟩
        let w₂' : Combinatorics.PosRunTuple x.collapse.length :=
          w₂.cast (congrArg length h.symm)
        have hw₂'_eq : expandRuns x.collapse w₂'.val = expandRuns y.collapse w₂.val :=
          expandRuns_cast h.symm w₂
        have hw_eq : w₁ = w₂' :=
          expandRuns_collapse_injective x (hw₂'_eq.trans hw₂_eq).symm
        refine ⟨w₁, ⟨hw₁, ?_⟩, rfl⟩
        rw [hw_eq, Combinatorics.mem_asymBall_cast_iff]
        exact hw₂
      · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
        refine ⟨⟨w, hw₁, rfl⟩, ⟨w.cast (congrArg length h), ?_, expandRuns_cast h w⟩⟩
        have hw₂' := (Combinatorics.mem_asymBall_cast_iff (congrArg length h)
          ((runTupleOfWord y).cast (congrArg length h.symm)) w).mpr hw₂
        have hcast_id :
            ((runTupleOfWord y).cast (congrArg length h.symm)).cast (congrArg length h) =
              runTupleOfWord y := by ext i; rfl
        rwa [hcast_id] at hw₂'
    rw [hinter, Finset.card_image_of_injective _ (expandRuns_collapse_injective x)]
  · have hemp : stickyInsdelBall t₁ s₁ x ∩ stickyInsdelBall t₂ s₂ y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter] at hz
      exact h ((collapse_eq_of_mem_stickyInsdelBall hz.1).symm.trans
        (collapse_eq_of_mem_stickyInsdelBall hz.2))
    rw [hemp, Finset.card_empty]

end StickyBallCharacterization

end List

namespace Combinatorics

section MaxBallSize

/-- Maximum cardinality `N(t, s, r)` of a `(t, s)` asymmetric run-length error ball over
`r`-run tuples, defined recursively by `N(t, s, 0) = 1` and
`N(t, s, r + 1) = ∑_{i=1}^t N(t - i, s, r) + ∑_{i=1}^s N(t, s - i, r) + N(t, s, r)`. -/
def asymBallMaxSize (t s : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    (∑ i ∈ Finset.Icc 1 t, asymBallMaxSize (t - i) s r) +
      (∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t (s - i) r) +
      asymBallMaxSize t s r

@[simp, grind =]
theorem asymBallMaxSize_zero (t s : ℕ) : asymBallMaxSize t s 0 = 1 :=
  rfl

/-- One-step recurrence unfolding of `Combinatorics.asymBallMaxSize`. -/
theorem asymBallMaxSize_succ (t s r : ℕ) :
    asymBallMaxSize t s (r + 1) =
      (∑ i ∈ Finset.Icc 1 t, asymBallMaxSize (t - i) s r) +
        (∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t (s - i) r) +
        asymBallMaxSize t s r :=
  rfl

/-- Evaluation of `Combinatorics.asymBallMaxSize` at `r = 1`: `N(t, s, 1) = t + s + 1`. -/
@[simp, grind =]
theorem asymBallMaxSize_one (t s : ℕ) : asymBallMaxSize t s 1 = t + s + 1 := by
  rw [asymBallMaxSize_succ]
  simp only [asymBallMaxSize_zero, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

/-- Every value of `Combinatorics.asymBallMaxSize` is at least `1`. -/
theorem asymBallMaxSize_pos (t s r : ℕ) : 1 ≤ asymBallMaxSize t s r := by
  induction r with
  | zero => simp
  | succ r ih => rw [asymBallMaxSize_succ]; omega

/-- Symmetry of `Combinatorics.asymBallMaxSize` in the insertion and deletion budgets `t` and
`s`. -/
theorem asymBallMaxSize_comm (t s r : ℕ) : asymBallMaxSize t s r = asymBallMaxSize s t r := by
  induction r generalizing t s with
  | zero => simp
  | succ r ih =>
    rw [asymBallMaxSize_succ, asymBallMaxSize_succ]
    have h1 : (∑ i ∈ Finset.Icc 1 t, asymBallMaxSize (t - i) s r) =
        ∑ i ∈ Finset.Icc 1 t, asymBallMaxSize s (t - i) r :=
      Finset.sum_congr rfl fun i _ ↦ ih (t - i) s
    have h2 : (∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t (s - i) r) =
        ∑ i ∈ Finset.Icc 1 s, asymBallMaxSize (s - i) t r :=
      Finset.sum_congr rfl fun i _ ↦ ih t (s - i)
    rw [h1, h2, ih t s]
    omega

/-- Monotonicity of `Combinatorics.asymBallMaxSize` in the insertion budget `t`. -/
theorem asymBallMaxSize_mono_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (s r : ℕ) :
    asymBallMaxSize t₁ s r ≤ asymBallMaxSize t₂ s r := by
  induction r generalizing t₁ t₂ s with
  | zero => simp
  | succ r ih =>
    rw [asymBallMaxSize_succ, asymBallMaxSize_succ]
    have h1 :
        (∑ i ∈ Finset.Icc 1 t₁, asymBallMaxSize (t₁ - i) s r) ≤
          ∑ i ∈ Finset.Icc 1 t₂, asymBallMaxSize (t₂ - i) s r :=
      (Finset.sum_le_sum fun i _ ↦ ih (Nat.sub_le_sub_right ht i) s).trans
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right ht))
    have h2 :
        (∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t₁ (s - i) r) ≤
          ∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t₂ (s - i) r :=
      Finset.sum_le_sum fun i _ ↦ ih ht (s - i)
    have h3 : asymBallMaxSize t₁ s r ≤ asymBallMaxSize t₂ s r := ih ht s
    omega

/-- Monotonicity of `Combinatorics.asymBallMaxSize` in the deletion budget `s`. -/
theorem asymBallMaxSize_mono_right (t : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (r : ℕ) :
    asymBallMaxSize t s₁ r ≤ asymBallMaxSize t s₂ r := by
  rw [asymBallMaxSize_comm t s₁ r, asymBallMaxSize_comm t s₂ r]
  exact asymBallMaxSize_mono_left hs t r

/-- Shifting a run-length tuple upward by `s` never decreases the cardinality of its `(t, s)`
asymmetric error ball. -/
theorem card_asymBall_le_shift (t s : ℕ) {r : ℕ} (u : PosRunTuple r) :
    #(asymBall t s u) ≤ #(asymBall t s (u.shift s)) := by
  have himg :
      (asymBall t s u).image (fun v ↦ v.shift s) ⊆ asymBall t s (u.shift s) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [mem_asymBall_iff] at hv ⊢
    have hsub1 : (∑ i : Fin r, ((u.shift s).val i - (v.shift s).val i)) =
        ∑ i : Fin r, (u.val i - v.val i) :=
      Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_add_right (u.val i) s (v.val i)
    have hsub2 : (∑ i : Fin r, ((v.shift s).val i - (u.shift s).val i)) =
        ∑ i : Fin r, (v.val i - u.val i) :=
      Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_add_right (v.val i) s (u.val i)
    rw [hsub1, hsub2]
    exact hv
  calc
    #(asymBall t s u) = #((asymBall t s u).image (fun v ↦ v.shift s)) :=
      (Finset.card_image_of_injective _ (PosRunTuple.shift_injective s)).symm
    _ ≤ #(asymBall t s (u.shift s)) := Finset.card_le_card himg

private theorem mem_asymBall_insertIdx_zero (t s : ℕ) {r : ℕ} (u : PosRunTuple (r + 1))
    (w : PosRunTuple r) (a : ℕ) (ha : 1 ≤ a) :
    w.insertIdx 0 a ha ∈ asymBall t s u ↔
      (u.val 0 - a) + (∑ j : Fin r, ((u.removeIdx 0).val j - w.val j)) ≤ s ∧
        (a - u.val 0) + (∑ j : Fin r, (w.val j - (u.removeIdx 0).val j)) ≤ t := by
  rw [mem_asymBall_iff, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 :
      (∑ j : Fin r, (u.val j.succ - (w.insertIdx 0 a ha).val j.succ)) =
        ∑ j : Fin r, ((u.removeIdx 0).val j - w.val j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.succ = (0 : Fin (r + 1)).succAbove j := (congrFun Fin.succAbove_zero j).symm
    rw [PosRunTuple.removeIdx_apply, ← hsucc, hsucc, PosRunTuple.insertIdx_apply_succAbove]
  have h2 :
      (∑ j : Fin r, ((w.insertIdx 0 a ha).val j.succ - u.val j.succ)) =
        ∑ j : Fin r, (w.val j - (u.removeIdx 0).val j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.succ = (0 : Fin (r + 1)).succAbove j := (congrFun Fin.succAbove_zero j).symm
    rw [PosRunTuple.removeIdx_apply, ← hsucc, hsucc, PosRunTuple.insertIdx_apply_succAbove]
  rw [PosRunTuple.insertIdx_apply_same, h1, h2]

private theorem PosRunTuple.insertIdx_removeIdx_of_eq {r : ℕ} (v : PosRunTuple (r + 1))
    (i : Fin (r + 1)) (a : ℕ) (ha : 1 ≤ a) (heq : v.val i = a) :
    (v.removeIdx i).insertIdx i a ha = v := by
  subst a
  exact PosRunTuple.insertIdx_removeIdx v i

private theorem PosRunTuple.insertIdx_zero_val_eq {r : ℕ} {w₁ w₂ : PosRunTuple r} {a₁ a₂ : ℕ}
    {ha₁ : 1 ≤ a₁} {ha₂ : 1 ≤ a₂}
    (heq : w₁.insertIdx 0 a₁ ha₁ = w₂.insertIdx 0 a₂ ha₂) : a₁ = a₂ := by
  simpa using congrArg (fun z : PosRunTuple (r + 1) ↦ z.val 0) heq

private theorem disjoint_image_insertIdx_zero {r a₁ a₂ : ℕ} {ha₁ : 1 ≤ a₁} {ha₂ : 1 ≤ a₂}
    (hne : a₁ ≠ a₂) (S₁ S₂ : Finset (PosRunTuple r)) :
    Disjoint (S₁.image fun w ↦ w.insertIdx 0 a₁ ha₁)
      (S₂.image fun w ↦ w.insertIdx 0 a₂ ha₂) := by
  rw [Finset.disjoint_left]
  intro _ h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩
  exact hne (PosRunTuple.insertIdx_zero_val_eq heq).symm

/-- Exact ball cardinality formula: whenever every run length of `u` is at least `s + 1`, the
`(t, s)` asymmetric error ball around `u` attains the maximum size `asymBallMaxSize t s r`. -/
theorem card_asymBall_eq_of_ge (t s : ℕ) {r : ℕ} (u : PosRunTuple r)
    (hu : ∀ i : Fin r, s + 1 ≤ u.val i) :
    #(asymBall t s u) = asymBallMaxSize t s r := by
  induction r generalizing t s with
  | zero =>
    have huniq : asymBall t s u = {u} := by
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ by ext i; exact Fin.elim0 i, fun h ↦ h ▸ self_mem_asymBall t s u⟩
    rw [huniq, Finset.card_singleton, asymBallMaxSize_zero]
  | succ r ih =>
    let u₀ : ℕ := u.val 0
    let u' : PosRunTuple r := u.removeIdx 0
    have hu₀ : s + 1 ≤ u₀ := hu 0
    have hu' : ∀ j : Fin r, s + 1 ≤ u'.val j := fun j ↦ hu j.succ
    let S_ins : Finset (PosRunTuple (r + 1)) :=
      (Finset.Icc 1 t).attach.biUnion fun i ↦
        (asymBall (t - i.val) s u').image fun w ↦ w.insertIdx 0 (u₀ + i.val) (by omega)
    let S_del : Finset (PosRunTuple (r + 1)) :=
      (Finset.Icc 1 s).attach.biUnion fun i ↦
        (asymBall t (s - i.val) u').image fun w ↦
          w.insertIdx 0 (u₀ - i.val) (by have hi := Finset.mem_Icc.mp i.property; omega)
    let S_eq : Finset (PosRunTuple (r + 1)) :=
      (asymBall t s u').image fun w ↦ w.insertIdx 0 u₀ (u.property 0)
    have hdecomp : asymBall t s u = S_ins ∪ S_del ∪ S_eq := by
      ext v
      simp only [S_ins, S_del, S_eq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
        Finset.mem_image, true_and]
      constructor
      · intro hv
        have hv_ins :=
          (mem_asymBall_insertIdx_zero t s u (v.removeIdx 0) (v.val 0) (v.property 0)).mp
            (by simpa [PosRunTuple.insertIdx_removeIdx] using hv)
        rcases lt_trichotomy (v.val 0) u₀ with hlt | heq | hgt
        · left; right
          refine ⟨⟨u₀ - v.val 0, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [u₀] at hlt ⊢; omega⟩⟩,
            v.removeIdx 0, ?_,
            PosRunTuple.insertIdx_removeIdx_of_eq v 0 (u₀ - (u₀ - v.val 0)) _ (by omega)⟩
          rw [mem_asymBall_iff]; dsimp only [u', u₀] at hlt ⊢; omega
        · right
          refine ⟨v.removeIdx 0, ?_, PosRunTuple.insertIdx_removeIdx_of_eq v 0 u₀ _ heq⟩
          rw [mem_asymBall_iff]; dsimp only [u', u₀] at heq ⊢; omega
        · left; left
          refine ⟨⟨v.val 0 - u₀, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [u₀] at hgt ⊢; omega⟩⟩,
            v.removeIdx 0, ?_,
            PosRunTuple.insertIdx_removeIdx_of_eq v 0 (u₀ + (v.val 0 - u₀)) _ (by omega)⟩
          rw [mem_asymBall_iff]; dsimp only [u', u₀] at hgt ⊢; omega
      · rintro ((⟨⟨i, hi⟩, w, hw, rfl⟩ | ⟨⟨i, hi⟩, w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
        · rw [Finset.mem_Icc] at hi
          rw [mem_asymBall_insertIdx_zero]; rw [mem_asymBall_iff] at hw
          dsimp only [u', u₀] at hw ⊢; omega
        · rw [Finset.mem_Icc] at hi
          rw [mem_asymBall_insertIdx_zero]; rw [mem_asymBall_iff] at hw
          dsimp only [u', u₀] at hw ⊢; omega
        · rw [mem_asymBall_insertIdx_zero]; rw [mem_asymBall_iff] at hw
          dsimp only [u', u₀] at hw ⊢; omega
    have hdisj_id : Disjoint S_ins S_del := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact disjoint_image_insertIdx_zero
        (by
          have hi := (Finset.mem_Icc.mp i.property).1
          have hj := (Finset.mem_Icc.mp j.property).1
          omega)
        _ _
    have hdisj_eq : Disjoint (S_ins ∪ S_del) S_eq := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_biUnion_left]
        intro i _
        exact disjoint_image_insertIdx_zero
          (by have hi := (Finset.mem_Icc.mp i.property).1; omega) _ _
      · rw [Finset.disjoint_biUnion_left]
        intro j _
        exact disjoint_image_insertIdx_zero
          (by have hj := (Finset.mem_Icc.mp j.property).1; omega) _ _
    have hcard_ins : #S_ins = ∑ i ∈ Finset.Icc 1 t, asymBallMaxSize (t - i) s r := by
      rw [Finset.card_biUnion]
      · have hterm :
            ∀ i ∈ (Finset.Icc 1 t).attach,
              #((asymBall (t - i.val) s u').image
                fun w ↦ w.insertIdx 0 (u₀ + i.val) (by omega)) =
                asymBallMaxSize (t - i.val) s r := by
          intro i _
          rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦
            (PosRunTuple.insertIdx_inj.mp h).1)]
          exact ih (t - i.val) s u' hu'
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_attach (Finset.Icc 1 t) fun i ↦ asymBallMaxSize (t - i) s r
      · exact fun i₁ _ i₂ _ hne ↦
          disjoint_image_insertIdx_zero (fun h0 ↦ hne (Subtype.ext (by omega))) _ _
    have hcard_del : #S_del = ∑ i ∈ Finset.Icc 1 s, asymBallMaxSize t (s - i) r := by
      rw [Finset.card_biUnion]
      · have hterm :
            ∀ i ∈ (Finset.Icc 1 s).attach,
              #((asymBall t (s - i.val) u').image fun w ↦ w.insertIdx 0 (u₀ - i.val)
                (by have hi := Finset.mem_Icc.mp i.property; omega)) =
                asymBallMaxSize t (s - i.val) r := by
          intro i _
          rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦
            (PosRunTuple.insertIdx_inj.mp h).1)]
          exact ih t (s - i.val) u' fun j ↦ by have hj := hu' j; omega
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_attach (Finset.Icc 1 s) fun i ↦ asymBallMaxSize t (s - i) r
      · exact fun i₁ _ i₂ _ hne ↦
          disjoint_image_insertIdx_zero (fun h0 ↦ hne (Subtype.ext (by
            have hi₁ := (Finset.mem_Icc.mp i₁.property).2
            have hi₂ := (Finset.mem_Icc.mp i₂.property).2
            omega))) _ _
    have hcard_eq : #S_eq = asymBallMaxSize t s r := by
      rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ (PosRunTuple.insertIdx_inj.mp h).1)]
      exact ih t s u' hu'
    rw [hdecomp, Finset.card_union_of_disjoint hdisj_eq,
      Finset.card_union_of_disjoint hdisj_id, hcard_ins, hcard_del, hcard_eq,
      asymBallMaxSize_succ]

/-- Universal upper bound on the cardinality of any `(t, s)` asymmetric run-length error ball
with `r` runs. -/
theorem card_asymBall_le (t s : ℕ) {r : ℕ} (u : PosRunTuple r) :
    #(asymBall t s u) ≤ asymBallMaxSize t s r := by
  calc
    #(asymBall t s u) ≤ #(asymBall t s (u.shift s)) := card_asymBall_le_shift t s u
    _ = asymBallMaxSize t s r :=
      card_asymBall_eq_of_ge t s (u.shift s) fun i ↦ by
        have hi : 1 ≤ u.val i := u.property i
        rw [PosRunTuple.shift_apply]
        omega

end MaxBallSize

end Combinatorics

namespace List

section StickyBallBoundsAndWitnesses

variable {α : Type*} [DecidableEq α]

/-- Universal upper bound on the cardinality of a `(t, s)` sticky insertion-deletion error ball
in terms of the number of runs `x.numRuns` of the center word `x`. -/
theorem card_stickyInsdelBall_le (t s : ℕ) (x : List α) :
    #(stickyInsdelBall t s x) ≤ Combinatorics.asymBallMaxSize t s x.numRuns := by
  rw [card_stickyInsdelBall_eq]
  exact Combinatorics.card_asymBall_le t s (runTupleOfWord x)

/-- Exact sticky ball cardinality when every run of `x` has length at least `s + 1`. -/
theorem card_stickyInsdelBall_eq_of_ge (t s : ℕ) (x : List α)
    (hx : ∀ i : Fin x.collapse.length, s + 1 ≤ (runTupleOfWord x).val i) :
    #(stickyInsdelBall t s x) = Combinatorics.asymBallMaxSize t s x.numRuns := by
  rw [card_stickyInsdelBall_eq]
  exact Combinatorics.card_asymBall_eq_of_ge t s (runTupleOfWord x) hx

/-- For pure sticky insertions (`s = 0`), every word `x` attains the maximum ball size
`asymBallMaxSize t 0 x.numRuns`. -/
theorem card_stickyInsdelBall_zero_right (t : ℕ) (x : List α) :
    #(stickyInsdelBall t 0 x) = Combinatorics.asymBallMaxSize t 0 x.numRuns :=
  card_stickyInsdelBall_eq_of_ge t 0 x fun i ↦ (runTupleOfWord x).property i

/-- Concrete positive witness over `Bool`: `[false, true, true, false]` is reachable from
`[false, false, true, false]` via one sticky insertion and one sticky deletion. -/
theorem stickyInsdel_reachable_witness_bool :
    IsStickyInsdelReachable 1 1 [false, false, true, false] [false, true, true, false] ∧
      [false, true, true, false] ∈ stickyInsdelBall 1 1 [false, false, true, false] := by
  have hreach : IsStickyInsdelReachable 1 1
      [false, false, true, false] [false, true, true, false] := by
    refine ⟨1, 1, [false, false, true, true, false], le_rfl, le_rfl, ?_, ?_⟩
    · exact .step (.cons false (.cons false (.here true [false]))) (.refl _)
    · exact .step (.here false [true, true, false]) (.refl _)
  exact ⟨hreach, (mem_stickyInsdelBall_iff_isStickyInsdelReachable 1 1 _ _).mpr hreach⟩

/-- Concrete negative witness over `Fin 3`: words with distinct Smirnov skeletons are
unreachable for any sticky insertion-deletion budget. -/
theorem not_stickyInsdel_reachable_skeleton_witness_fin3 :
    ¬ IsStickyInsdelReachable 1 1 ([0, 1, 2] : List (Fin 3)) ([0, 2, 1] : List (Fin 3)) ∧
      ([0, 2, 1] : List (Fin 3)) ∉ stickyInsdelBall 1 1 ([0, 1, 2] : List (Fin 3)) := by
  have hnot :
      ¬ IsStickyInsdelReachable 1 1 ([0, 1, 2] : List (Fin 3)) ([0, 2, 1] : List (Fin 3)) := by
    intro h
    have hcol : ([0, 2, 1] : List (Fin 3)).collapse = ([0, 1, 2] : List (Fin 3)).collapse :=
      h.collapse_eq
    simp at hcol
  exact ⟨hnot, fun hm ↦
    hnot ((mem_stickyInsdelBall_iff_isStickyInsdelReachable 1 1 _ _).mp hm)⟩

/-- Concrete negative budget witness over `Bool`: duplicating `true` twice from
`[false, false, true]` to `[false, true, true, true]` requires at least two sticky insertions
and is impossible with budget `(1, 1)`. -/
theorem not_stickyInsdel_reachable_budget_witness_bool :
    ¬ IsStickyInsdelReachable 1 1 [false, false, true] [false, true, true, true] := by
  intro h
  have hmem := (mem_stickyInsdelBall_iff_isStickyInsdelReachable 1 1 _ _).mpr h
  rw [mem_stickyInsdelBall_iff] at hmem
  rcases hmem with ⟨v, hv, hexp⟩
  have hrl : ofFn v.val = [1, 3] := by
    rw [← runLengths_expandRuns (isChain_ne_collapse _) v.property, hexp]
    decide
  let idx : Fin [false, false, true].collapse.length := ⟨1, by decide⟩
  have hv1 : v.val idx = 3 := by
    have hget := congrArg (fun l : List ℕ ↦ l[1]?) hrl
    simpa [idx] using hget
  rw [Combinatorics.mem_asymBall_iff] at hv
  have hsum : ∑ i : Fin [false, false, true].collapse.length,
      (v.val i - (runTupleOfWord [false, false, true]).val i) ≤ 1 := hv.2
  have hle : v.val idx - (runTupleOfWord [false, false, true]).val idx ≤
      ∑ i : Fin [false, false, true].collapse.length,
        (v.val i - (runTupleOfWord [false, false, true]).val i) :=
    Finset.single_le_sum (f := fun i ↦ v.val i - (runTupleOfWord [false, false, true]).val i)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
  have hu1 : (runTupleOfWord [false, false, true]).val idx = 1 := by decide
  omega

/-- Concrete strict-inequality witness over `Bool`: for `x = [false, true]` (`numRuns = 2`,
run lengths `< s + 1 = 2`), `#(stickyInsdelBall 1 1 [false, true]) = 3 < 7`. -/
theorem card_stickyInsdelBall_strict_witness_bool :
    #(stickyInsdelBall 1 1 [false, true]) = 3 ∧
      Combinatorics.asymBallMaxSize 1 1 [false, true].numRuns = 7 := by
  let u : Combinatorics.PosRunTuple 2 := (runTupleOfWord [false, true]).cast rfl
  rw [card_stickyInsdelBall_eq,
    ← Combinatorics.card_asymBall_cast rfl (runTupleOfWord [false, true])]
  change #(Combinatorics.asymBall 1 1 u) = 3 ∧
    Combinatorics.asymBallMaxSize 1 1 [false, true].numRuns = 7
  let v00 : Combinatorics.PosRunTuple 2 := ⟨![1, 1], by decide⟩
  let v10 : Combinatorics.PosRunTuple 2 := ⟨![2, 1], by decide⟩
  let v01 : Combinatorics.PosRunTuple 2 := ⟨![1, 2], by decide⟩
  have hball : Combinatorics.asymBall 1 1 u = {v00, v10, v01} := by
    ext v
    rw [Combinatorics.mem_asymBall_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hv0 : 1 ≤ v.val 0 := v.property 0
    have hv1 : 1 ≤ v.val 1 := v.property 1
    have hu0 : u.val 0 = 1 := by decide
    have hu1 : u.val 1 = 1 := by decide
    have heq_iff : ∀ w : Combinatorics.PosRunTuple 2,
        v = w ↔ v.val 0 = w.val 0 ∧ v.val 1 = w.val 1 :=
      fun w ↦ ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
        fun ⟨h0, h1⟩ ↦ Combinatorics.PosRunTuple.ext fun i ↦ by fin_cases i <;> assumption⟩
    rw [heq_iff v00, heq_iff v10, heq_iff v01]
    dsimp only [v00, v10, v01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  have hne1 : v00 ∉ ({v10, v01} : Finset (Combinatorics.PosRunTuple 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact absurd (congrArg (fun w : Combinatorics.PosRunTuple 2 ↦ w.val 0) h) (by decide)
    · exact absurd (congrArg (fun w : Combinatorics.PosRunTuple 2 ↦ w.val 1) h) (by decide)
  have hne2 : v10 ∉ ({v01} : Finset (Combinatorics.PosRunTuple 2)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact absurd (congrArg (fun w : Combinatorics.PosRunTuple 2 ↦ w.val 0) h) (by decide)
  have hcard : #({v00, v10, v01} : Finset (Combinatorics.PosRunTuple 2)) = 3 := by
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_singleton]
  exact ⟨by rw [hball]; exact hcard, by decide⟩

/-- Concrete sharpness witness over `Bool`: for `x = [false, false, true, true]` (`numRuns = 2`,
run lengths `2 = s + 1`), `#(stickyInsdelBall 1 1 x) = 7 = asymBallMaxSize 1 1 x.numRuns`. -/
theorem card_stickyInsdelBall_sharp_witness_bool :
    #(stickyInsdelBall 1 1 [false, false, true, true]) = 7 ∧
      #(stickyInsdelBall 1 1 [false, false, true, true]) =
        Combinatorics.asymBallMaxSize 1 1 [false, false, true, true].numRuns := by
  have heq : #(stickyInsdelBall 1 1 [false, false, true, true]) =
      Combinatorics.asymBallMaxSize 1 1 [false, false, true, true].numRuns :=
    card_stickyInsdelBall_eq_of_ge 1 1 [false, false, true, true] (by decide)
  have hval : Combinatorics.asymBallMaxSize 1 1 [false, false, true, true].numRuns = 7 := by
    decide
  exact ⟨heq.trans hval, heq⟩

end StickyBallBoundsAndWitnesses

end List
