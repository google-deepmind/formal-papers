module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# String Edit Distance and Longest Common Subsequences

This module formalizes single-character edit steps, $k$-step edit sequences, and the Levenshtein
string edit distance on `List` over an arbitrary alphabet, establishes its operational
characterization as the minimum length of an edit sequence together with the metric space axioms on
`WithEditDist`, and proves the combinatorial `List.Sublist` characterization of longest common
subsequence length along with the edit-LCS length bound.

## Main declarations

- `List.SingleEditStep`, `List.HasEditSeq`, `List.editDist`, `List.editDistReal`,
  `List.isLeast_hasEditSeq`: single-character edit steps, $k$-step edit sequences, Levenshtein
  edit distance, and operational characterization as minimum edit sequence length.
- `List.lcsLength`, `List.lcs`, `List.exists_sublist_length_eq_lcsLength`,
  `List.length_le_lcsLength_of_sublist`, `List.isGreatest_common_sublist_length_lcsLength`,
  `List.editDist_add_lcsLength_le_length_add_length`: longest common subsequence length,
  constructive witness, `List.Sublist` greatest-length characterization, and edit-LCS bound.
- `WithEditDist`, `WithEditDist.instMetricSpace`: finite words over $\alpha$ equipped with the
  Levenshtein `MetricSpace` structure.

## References

* Van Long Phuoc Pham, Keshav Goyal, Han Mao Kiah, *Sequence reconstruction problem for deletion
  channels: A complete asymptotic solution*, arXiv:2111.04255 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

section EditOperations

namespace List

variable {α : Type*}

/-- A single-character edit operation (deletion, insertion, substitution, or tail congruence)
transforming one finite word over $\alpha$ into another. -/
inductive SingleEditStep : List α → List α → Prop
  /-- Delete the head character $a$ from $a :: u$. -/
  | delete (a : α) (u : List α) : SingleEditStep (a :: u) u
  /-- Insert a character $a$ at the head of $u$. -/
  | insert (a : α) (u : List α) : SingleEditStep u (a :: u)
  /-- Substitute the head character $a$ with $b$ in $a :: u$. -/
  | substitute (a b : α) (u : List α) : SingleEditStep (a :: u) (b :: u)
  /-- Perform a single edit step inside the tail of $a :: u$. -/
  | cons (a : α) {u v : List α} (h : SingleEditStep u v) : SingleEditStep (a :: u) (a :: v)

/-- Every single-character edit step from $u$ to $v$ increases word length by at most $1$:
$|v| \le |u| + 1$. -/
theorem SingleEditStep.length_le_succ {u v : List α} (h : SingleEditStep u v) :
    v.length ≤ u.length + 1 := by
  induction h with
  | delete a u => simp only [List.length_cons]; omega
  | insert a u => simp
  | substitute a b u => simp
  | cons a _ ih => simpa using Nat.succ_le_succ ih

/-- The empty word $[]$ admits no single-character edit step to any word $v$ of length $2$. -/
theorem not_singleEditStep_nil_of_length_eq_two {v : List α} (hv : v.length = 2) :
    ¬ SingleEditStep ([] : List α) v := fun h ↦ by
  have hlen := h.length_le_succ
  simp only [List.length_nil, hv] at hlen
  omega

/-- Predicate asserting that word $u$ can be transformed into word $v$ by a sequence of $k$
single-character deletions, insertions, and substitutions. -/
inductive HasEditSeq : List α → List α → ℕ → Prop
  /-- Zero edit steps transform any word $u$ into itself. -/
  | refl (u : List α) : HasEditSeq u u 0
  /-- One edit step from $u$ to $v$ followed by $k$ steps from $v$ to $w$ gives $k + 1$ steps. -/
  | step {u v w : List α} {k : ℕ} (hstep : SingleEditStep u v) (hrest : HasEditSeq v w k) :
      HasEditSeq u w (k + 1)

/-- Zero single-character edit steps transform $u$ into $v$ if and only if $u = v$. -/
@[simp, grind =] lemma hasEditSeq_zero_iff {u v : List α} : HasEditSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasEditSeq.refl u⟩

/-- Word $u$ transforms into $w$ in $k + 1$ edit steps if and only if there is an intermediate
word $v$ reached from $u$ in one edit step that transforms into $w$ in $k$ edit steps. -/
@[grind =] lemma hasEditSeq_succ_iff {u w : List α} {k : ℕ} :
    HasEditSeq u w (k + 1) ↔ ∃ v : List α, SingleEditStep u v ∧ HasEditSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasEditSeq.step hs hr⟩

/-- Prepending a common head symbol $a$ to both words preserves any $k$-step edit sequence. -/
theorem HasEditSeq.cons (a : α) {u v : List α} {k : ℕ} (h : HasEditSeq u v k) :
    HasEditSeq (a :: u) (a :: v) k := by
  induction h with
  | refl u => exact .refl (a :: u)
  | step hstep _ ih => exact .step (.cons a hstep) ih

/-- Appending a single-character edit step from $v$ to $w$ at the end of a $k$-step edit sequence
from $u$ to $v$ yields a $(k + 1)$-step edit sequence from $u$ to $w$. -/
theorem HasEditSeq.snoc {u v w : List α} {k : ℕ} (h : HasEditSeq u v k)
    (hstep : SingleEditStep v w) : HasEditSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hfirst _ ih => exact .step hfirst (ih hstep)

/-- Any $k$-step edit sequence from $u$ to $v$ increases word length by at most $k$. -/
theorem HasEditSeq.length_le_add {u v : List α} {k : ℕ} (h : HasEditSeq u v k) :
    v.length ≤ u.length + k := by
  induction h with
  | refl _ => simp
  | step hstep _ ih =>
    have h1 := hstep.length_le_succ
    omega

end List

end EditOperations

section EditOperationWitnesses

namespace List

/-- Positive non-vacuity witness over $\mathbb{N}$: $[0]$ transforms into the distinct word $[1]$
in a single head substitution step. -/
theorem singleEditStep_singleton_nat : SingleEditStep [0] [1] :=
  SingleEditStep.substitute 0 1 []

/-- Negative non-tautology witness over $\mathbb{N}$: the empty word $[]$ cannot be transformed
into the length-$2$ word $[0, 1]$ in a single edit step. -/
theorem not_singleEditStep_nil_two : ¬ SingleEditStep ([] : List ℕ) [0, 1] :=
  not_singleEditStep_nil_of_length_eq_two rfl

/-- Positive non-vacuity witness over $\mathbb{N}$: the empty word $[]$ transforms into $[0, 1]$
in $2$ single-character insertions. -/
theorem hasEditSeq_two_nat : HasEditSeq ([] : List ℕ) [0, 1] 2 :=
  hasEditSeq_succ_iff.mpr ⟨[1], .insert 1 [],
    hasEditSeq_succ_iff.mpr ⟨[0, 1], .insert 0 [1], hasEditSeq_zero_iff.mpr rfl⟩⟩

/-- Negative non-tautology witness over $\mathbb{N}$: the empty word $[]$ cannot be transformed
into $[0, 1]$ in $1$ edit step. -/
theorem not_hasEditSeq_one_nil_two : ¬ HasEditSeq ([] : List ℕ) [0, 1] 1 := by
  rw [hasEditSeq_succ_iff]
  rintro ⟨v, hstep, hv⟩
  rw [hasEditSeq_zero_iff] at hv
  subst hv
  exact not_singleEditStep_nil_two hstep

end List

end EditOperationWitnesses

section EditDistance

namespace List

variable {α : Type*} [DecidableEq α]

/-- The Levenshtein edit distance $\mathrm{ED}(u, v) \in \mathbb{N}$ between two finite words
$u, v \in \alpha^*$, defined recursively as the minimum cost of transforming $u$ into $v$ by
single-character deletions, insertions, and substitutions. -/
def editDist : List α → List α → ℕ
  | [], v => v.length
  | a :: u, [] => (a :: u).length
  | a :: u, b :: v =>
    min (min (editDist u (b :: v) + 1) (editDist (a :: u) v + 1))
      (editDist u v + if a = b then 0 else 1)

@[simp, grind =] lemma editDist_nil_left (v : List α) : editDist [] v = v.length := by
  unfold editDist; rfl

@[simp, grind =] lemma editDist_nil_right (u : List α) : editDist u [] = u.length := by
  cases u <;> (unfold editDist; rfl)

@[simp, grind =] lemma editDist_cons_cons (a b : α) (u v : List α) :
    editDist (a :: u) (b :: v) =
      min (min (editDist u (b :: v) + 1) (editDist (a :: u) v + 1))
        (editDist u v + if a = b then 0 else 1) := by
  conv_lhs => unfold editDist

private lemma editDist_cons_cons_cases (a b : α) (u v : List α) :
    editDist (a :: u) (b :: v) = editDist u (b :: v) + 1 ∨
      editDist (a :: u) (b :: v) = editDist (a :: u) v + 1 ∨
      editDist (a :: u) (b :: v) = editDist u v + if a = b then 0 else 1 := by
  rw [editDist_cons_cons]; omega

lemma editDist_cons_left_le (a : α) (u v : List α) : editDist (a :: u) v ≤ editDist u v + 1 := by
  cases v with
  | nil => simp
  | cons b v => rw [editDist_cons_cons]; omega

lemma editDist_cons_right_le (u : List α) (b : α) (v : List α) :
    editDist u (b :: v) ≤ editDist u v + 1 := by
  cases u with
  | nil => simp
  | cons a u => rw [editDist_cons_cons]; omega

lemma editDist_cons_cons_le (a b : α) (u v : List α) :
    editDist (a :: u) (b :: v) ≤ editDist u v + if a = b then 0 else 1 := by
  rw [editDist_cons_cons]; omega

lemma editDist_cons_same_le (a : α) (u v : List α) : editDist (a :: u) (a :: v) ≤ editDist u v := by
  simp [editDist_cons_cons]

/-- The edit distance from any word to itself is $0$. -/
@[simp, grind =] lemma editDist_self (u : List α) : editDist u u = 0 := by
  induction u with
  | nil => simp
  | cons a u ih => simp [editDist_cons_cons, ih]

/-- Edit distance is symmetric: $\mathrm{ED}(u, v) = \mathrm{ED}(v, u)$. -/
lemma editDist_comm (u v : List α) : editDist u v = editDist v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      have h3 : (if a = b then 0 else 1) = (if b = a then 0 else 1) := by
        by_cases h : a = b <;> simp [h, eq_comm]
      rw [editDist_cons_cons, editDist_cons_cons]; omega

/-- The edit distance between $u$ and $v$ is $0$ if and only if $u = v$. -/
@[simp, grind =] lemma editDist_eq_zero {u v : List α} : editDist u v = 0 ↔ u = v := by
  refine ⟨?_, fun h ↦ h ▸ editDist_self u⟩
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [editDist_cons_cons]
      intro h
      have hab : a = b := by by_contra hne; simp [hne] at h
      have huv : editDist u v = 0 := by simp only [hab, ↓reduceIte, add_zero] at h; omega
      rw [hab, ih huv]

/-- The edit distance between $u$ and $v$ is strictly positive if and only if $u \ne v$. -/
lemma editDist_pos {u v : List α} : 0 < editDist u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (not_congr editDist_eq_zero)

/-- Any two distinct words have edit distance at least $1$. -/
lemma one_le_editDist_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ editDist u v := editDist_pos.mpr h

/-- Edit distance satisfies the triangle inequality: $\mathrm{ED}(u, w) \le \mathrm{ED}(u, v) +
\mathrm{ED}(v, w)$. -/
lemma editDist_triangle (u v w : List α) :
    editDist u w ≤ editDist u v + editDist v w := by
  induction u generalizing v w with
  | nil =>
    induction v generalizing w with
    | nil => simp
    | cons b v ih_v =>
      induction w with
      | nil => simp
      | cons c w ih_w =>
        have h1 := ih_v (c :: w)
        have h2 := ih_v w
        have h_bc := editDist_cons_cons_cases b c v w
        simp only [editDist_nil_left, List.length_cons] at h1 h2 ih_w ⊢
        omega
  | cons a u ih_u =>
    induction v generalizing w with
    | nil =>
      induction w with
      | nil => simp
      | cons c w ih_w =>
        have h := editDist_cons_right_le (a :: u) c w
        simp only [editDist_nil_right, editDist_nil_left, List.length_cons] at ih_w ⊢
        omega
    | cons b v ih_v =>
      induction w with
      | nil =>
        have h1 := ih_u (b :: v) []
        have h2 := ih_u v []
        have hv := ih_v []
        have h_ab := editDist_cons_cons_cases a b u v
        simp only [editDist_nil_right, List.length_cons] at h1 h2 hv ⊢
        omega
      | cons c w ih_w =>
        have hu1 := ih_u (b :: v) (c :: w)
        have hu2 := ih_u v (c :: w)
        have hu3 := ih_u v w
        have hv1 := ih_v (c :: w)
        have hv2 := ih_v w
        have h_left := editDist_cons_left_le a u (c :: w)
        have h_right := editDist_cons_right_le (a :: u) c w
        have h_diag := editDist_cons_cons_le a c u w
        have h_ite : (if a = c then 0 else 1) ≤
            (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
          by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all
        rcases editDist_cons_cons_cases a b u v with h_ab | h_ab | h_ab <;>
          rcases editDist_cons_cons_cases b c v w with h_bc | h_bc | h_bc <;>
          omega

/-- The edit distance between two words $u$ and $v$ is at most $\max(|u|, |v|)$. -/
lemma editDist_le_max_length (u v : List α) :
    editDist u v ≤ max u.length v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      have h1 := editDist_cons_cons_le a b u v
      have h2 := ih v
      have h3 : (if a = b then 0 else 1) ≤ 1 := by split_ifs <;> omega
      simp only [List.length_cons]
      omega

/-- Subadditivity of edit distance under word concatenation: $\mathrm{ED}(u_1 ++ u_2, v_1 ++
v_2) \le \mathrm{ED}(u_1, v_1) + \mathrm{ED}(u_2, v_2)$. -/
lemma editDist_append_le (u₁ u₂ v₁ v₂ : List α) :
    editDist (u₁ ++ u₂) (v₁ ++ v₂) ≤ editDist u₁ v₁ + editDist u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    induction v₁ with
    | nil => simp
    | cons b v₁ ih_v =>
      have h := editDist_cons_right_le u₂ b (v₁ ++ v₂)
      simp only [List.nil_append, List.cons_append, editDist_nil_left,
        List.length_cons] at ih_v ⊢
      omega
  | cons a u₁ ih_u =>
    induction v₁ with
    | nil =>
      have h1 := editDist_cons_left_le a (u₁ ++ u₂) v₂
      have h2 := ih_u []
      simp only [List.nil_append, List.cons_append, editDist_nil_right,
        List.length_cons] at h1 h2 ⊢
      omega
    | cons b v₁ ih_v =>
      have h1 := ih_u (b :: v₁)
      have h2 := ih_u v₁
      have h_left := editDist_cons_left_le a (u₁ ++ u₂) (b :: v₁ ++ v₂)
      have h_right := editDist_cons_right_le (a :: u₁ ++ u₂) b (v₁ ++ v₂)
      have h_diag := editDist_cons_cons_le a b (u₁ ++ u₂) (v₁ ++ v₂)
      simp only [List.cons_append] at h1 h2 ih_v h_left h_right h_diag ⊢
      rw [editDist_cons_cons a b u₁ v₁]
      omega

lemma editDist_append_left_le (w u v : List α) :
    editDist (w ++ u) (w ++ v) ≤ editDist u v := by
  simpa using editDist_append_le w u w v

lemma editDist_append_right_le (u v w : List α) :
    editDist (u ++ w) (v ++ w) ≤ editDist u v := by
  simpa using editDist_append_le u w v w

/-- Prepending a common prefix $w_1$ and appending a common suffix $w_2$ does not increase edit
distance: $\mathrm{ED}(w_1 ++ u ++ w_2, w_1 ++ v ++ w_2) \le \mathrm{ED}(u, v)$. -/
theorem editDist_append_left_append_right_le (w₁ u v w₂ : List α) :
    editDist (w₁ ++ u ++ w₂) (w₁ ++ v ++ w₂) ≤ editDist u v :=
  (editDist_append_right_le (w₁ ++ u) (w₁ ++ v) w₂).trans (editDist_append_left_le w₁ u v)

/-- Lower bound on edit distance by character set difference: the number of distinct characters
occurring in $u$ but not in $v$ is at most $\mathrm{ED}(u, v)$. -/
lemma card_toFinset_sdiff_le_editDist (u v : List α) :
    (u.toFinset \ v.toFinset).card ≤ editDist u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simpa using List.toFinset_card_le (a :: u)
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      have hcard1 : ((a :: u).toFinset \ (b :: v).toFinset).card ≤
          (u.toFinset \ (b :: v).toFinset).card + 1 := by
        refine (Finset.card_le_card (s := (a :: u).toFinset \ (b :: v).toFinset)
          (t := insert a (u.toFinset \ (b :: v).toFinset)) ?_).trans (Finset.card_insert_le _ _)
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
        exact hx.1.imp_right fun hxu ↦ ⟨hxu, hx.2⟩
      have hcard2 : ((a :: u).toFinset \ (b :: v).toFinset).card ≤
          ((a :: u).toFinset \ v.toFinset).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
      have hcard3 : ((a :: u).toFinset \ (b :: v).toFinset).card ≤
          (u.toFinset \ v.toFinset).card + if a = b then 0 else 1 := by
        by_cases hab : a = b
        · subst hab
          suffices (a :: u).toFinset \ (a :: v).toFinset ⊆ u.toFinset \ v.toFinset by
            simpa using Finset.card_le_card this
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
          exact ⟨hx.1.resolve_left hx.2.1, hx.2.2⟩
        · suffices (a :: u).toFinset \ (b :: v).toFinset ⊆ insert a (u.toFinset \ v.toFinset) by
            simpa [hab] using (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
          exact hx.1.imp_right fun hxu ↦ ⟨hxu, hx.2.2⟩
      rw [editDist_cons_cons]
      omega

lemma SingleEditStep.editDist_le_one {u v : List α} (h : SingleEditStep u v) :
    editDist u v ≤ 1 := by
  induction h with
  | delete a u => simpa using editDist_cons_left_le a u u
  | insert a u => simpa using editDist_cons_right_le u a u
  | substitute a b u =>
    have hle := editDist_cons_cons_le a b u u
    rw [editDist_self] at hle
    split_ifs at hle <;> omega
  | cons a _ ih => exact (editDist_cons_same_le a _ _).trans ih

lemma HasEditSeq.editDist_le {u v : List α} {k : ℕ} (h : HasEditSeq u v k) :
    editDist u v ≤ k := by
  induction h with
  | refl _ => simp
  | @step u v w k hstep _ ih =>
    have htri := editDist_triangle u v w
    have hone := hstep.editDist_le_one
    omega

/-- For any words $u, v \in \alpha^*$, there exists an edit sequence of length $\mathrm{ED}(u, v)$
transforming $u$ into $v$. -/
lemma hasEditSeq_editDist (u v : List α) : HasEditSeq u v (editDist u v) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp
    | cons b v ih_v => simpa using HasEditSeq.step (.insert b []) (ih_v.cons b)
  | cons a u ih_u =>
    induction v with
    | nil => simpa using HasEditSeq.step (.delete a u) (ih_u [])
    | cons b v ih_v =>
      rcases editDist_cons_cons_cases a b u v with h | h | h
      · rw [h]
        exact .step (.delete a u) (ih_u (b :: v))
      · rw [h]
        exact ih_v.snoc (.insert b v)
      · rw [h]
        by_cases hab : a = b
        · subst hab
          simpa using (ih_u v).cons a
        · simpa [hab] using HasEditSeq.step (.substitute a b u) ((ih_u v).cons b)

/-- For any words $u$ and $v$, `List.editDist` is the minimum number of single-character
deletions, insertions, and substitutions (`List.HasEditSeq`) required to transform $u$ into $v$. -/
theorem isLeast_hasEditSeq (u v : List α) :
    IsLeast {k : ℕ | HasEditSeq u v k} (editDist u v) :=
  ⟨hasEditSeq_editDist u v, fun _ hk ↦ hk.editDist_le⟩

/-- The real-valued Levenshtein edit distance $\mathrm{ED}_{\mathbb{R}}(u, v) \in \mathbb{R}$. -/
def editDistReal (u v : List α) : ℝ := (editDist u v : ℝ)

/-- Definitional unfolding of `List.editDistReal` as the real cast of `List.editDist`. -/
@[grind =] lemma editDistReal_def (u v : List α) : editDistReal u v = (editDist u v : ℝ) := rfl

/-- The real-valued edit distance is nonnegative. -/
lemma editDistReal_nonneg (u v : List α) : 0 ≤ editDistReal u v := Nat.cast_nonneg (editDist u v)

/-- The real-valued edit distance from a word to itself is $0$. -/
@[simp, grind =] lemma editDistReal_self (u : List α) : editDistReal u u = 0 := by
  rw [editDistReal_def, editDist_self, Nat.cast_zero]

/-- The real-valued edit distance vanishes if and only if the two words are equal. -/
@[simp, grind =] lemma editDistReal_eq_zero {u v : List α} : editDistReal u v = 0 ↔ u = v :=
  Nat.cast_eq_zero.trans editDist_eq_zero

/-- The real-valued edit distance is strictly positive if and only if the two words are distinct. -/
lemma editDistReal_pos {u v : List α} : 0 < editDistReal u v ↔ u ≠ v :=
  Nat.cast_pos.trans editDist_pos

/-- Any two distinct words have real-valued edit distance at least $1$. -/
lemma one_le_editDistReal_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ editDistReal u v :=
  Nat.one_le_cast.mpr (one_le_editDist_of_ne h)

/-- The real-valued edit distance is symmetric. -/
lemma editDistReal_comm (u v : List α) : editDistReal u v = editDistReal v u :=
  congrArg Nat.cast (editDist_comm u v)

/-- The real-valued edit distance satisfies the triangle inequality. -/
lemma editDistReal_triangle (u v w : List α) :
    editDistReal u w ≤ editDistReal u v + editDistReal v w := by
  rw [editDistReal_def, editDistReal_def, editDistReal_def]
  exact_mod_cast editDist_triangle u v w

end List

end EditDistance

section LongestCommonSubsequence

open scoped List

namespace List

variable {α : Type*} [DecidableEq α]

/-- The length $\mathrm{LCS}(u, v) \in \mathbb{N}$ of a longest common subsequence of two words
$u, v \in \alpha^*$, defined recursively. -/
def lcsLength : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: u, b :: v =>
    if a = b then lcsLength u v + 1 else max (lcsLength u (b :: v)) (lcsLength (a :: u) v)

@[simp, grind =] lemma lcsLength_nil_left (v : List α) : lcsLength [] v = 0 := by
  unfold lcsLength; rfl

@[simp, grind =] lemma lcsLength_nil_right (u : List α) : lcsLength u [] = 0 := by
  cases u <;> (unfold lcsLength; rfl)

@[simp, grind =] lemma lcsLength_cons_cons (a b : α) (u v : List α) :
    lcsLength (a :: u) (b :: v) =
      if a = b then lcsLength u v + 1 else max (lcsLength u (b :: v)) (lcsLength (a :: u) v) := by
  conv_lhs => unfold lcsLength

/-- Canonical longest common subsequence witness $L(u, v) \in \alpha^*$ of two words $u, v \in
\alpha^*$, constructed recursively along the `List.lcsLength` table. -/
def lcs : List α → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | a :: u, b :: v =>
    if a = b then a :: lcs u v
    else if lcsLength u (b :: v) ≤ lcsLength (a :: u) v then lcs (a :: u) v
    else lcs u (b :: v)

@[simp, grind =] lemma lcs_nil_left (v : List α) : lcs [] v = [] := by
  unfold lcs; rfl

@[simp, grind =] lemma lcs_nil_right (u : List α) : lcs u [] = [] := by
  cases u <;> (unfold lcs; rfl)

@[simp, grind =] lemma lcs_cons_cons (a b : α) (u v : List α) :
    lcs (a :: u) (b :: v) =
      if a = b then a :: lcs u v
      else if lcsLength u (b :: v) ≤ lcsLength (a :: u) v then lcs (a :: u) v
      else lcs u (b :: v) := by
  conv_lhs => unfold lcs

/-- For all words $u$ and $v$, `List.lcs u v` is a subsequence (`List.Sublist`) of $u$. -/
lemma lcs_sublist_left (u v : List α) : lcs u v <+ u := by
  induction u generalizing v with
  | nil => simp only [lcs_nil_left, List.nil_sublist]
  | cons a u ih_u =>
    induction v with
    | nil => simp only [lcs_nil_right, List.nil_sublist]
    | cons b v ih_v =>
      rw [lcs_cons_cons]
      split_ifs with hab hle
      · exact (ih_u v).cons_cons a
      · exact ih_v
      · exact (ih_u (b :: v)).cons a

/-- For all words $u$ and $v$, `List.lcs u v` is a subsequence (`List.Sublist`) of $v$. -/
lemma lcs_sublist_right (u v : List α) : lcs u v <+ v := by
  induction u generalizing v with
  | nil => simp only [lcs_nil_left, List.nil_sublist]
  | cons a u ih_u =>
    induction v with
    | nil => simp only [lcs_nil_right, List.nil_sublist]
    | cons b v ih_v =>
      rw [lcs_cons_cons]
      split_ifs with hab hle
      · subst hab
        exact (ih_u v).cons_cons a
      · exact ih_v.cons b
      · exact ih_u (b :: v)

/-- The length of `List.lcs` equals `List.lcsLength`. -/
@[simp, grind =]
lemma length_lcs (u v : List α) : (lcs u v).length = lcsLength u v := by
  induction u generalizing v with
  | nil => simp only [lcs_nil_left, List.length_nil, lcsLength_nil_left]
  | cons a u ih_u =>
    induction v with
    | nil => simp only [lcs_nil_right, List.length_nil, lcsLength_nil_right]
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      rw [lcs_cons_cons, lcsLength_cons_cons]
      split_ifs with hab hle
      · simp [h2]
      · simp [ih_v, hle]
      · rw [h1, max_eq_left (Nat.le_of_not_le hle)]

/-- For any two words $u$ and $v$, there exists a common subsequence (`List.Sublist`) of $u$ and
$v$ whose length equals `List.lcsLength`. -/
theorem exists_sublist_length_eq_lcsLength (u v : List α) :
    ∃ w : List α, w <+ u ∧ w <+ v ∧ w.length = lcsLength u v :=
  ⟨lcs u v, lcs_sublist_left u v, lcs_sublist_right u v, length_lcs u v⟩

/-- Every common subsequence (`List.Sublist`) $w$ of two words $u$ and $v$ has length at most
`List.lcsLength` of $u$ and $v$. -/
theorem length_le_lcsLength_of_sublist {w u v : List α} (hwu : w <+ u) (hwv : w <+ v) :
    w.length ≤ lcsLength u v := by
  induction u generalizing v w with
  | nil =>
    cases List.sublist_nil.mp hwu
    simp
  | cons a u ih_u =>
    induction v generalizing w with
    | nil =>
      cases List.sublist_nil.mp hwv
      simp
    | cons b v ih_v =>
      rw [lcsLength_cons_cons]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rcases List.sublist_cons_iff.mp hwu with hwu' | ⟨r, rfl, hru⟩
        · rcases List.sublist_cons_iff.mp hwv with hwv' | ⟨r, rfl, hrv⟩
          · exact Nat.le_succ_of_le (ih_u hwu' hwv')
          · have hru : r <+ u := (List.sublist_cons_self a r).trans hwu'
            simpa using Nat.succ_le_succ (ih_u hru hrv)
        · have hrv : r <+ v := List.cons_sublist_cons.mp hwv
          simpa using Nat.succ_le_succ (ih_u hru hrv)
      · simp only [hab, ↓reduceIte]
        rcases List.sublist_cons_iff.mp hwu with hwu' | ⟨r₁, rfl, _⟩
        · exact le_max_of_le_left (ih_u hwu' hwv)
        · rcases List.sublist_cons_iff.mp hwv with hwv' | ⟨r₂, hcons, _⟩
          · exact le_max_of_le_right (ih_v hwu hwv')
          · exact absurd (List.cons.inj hcons).1 hab

/-- Combinatorial characterization of `List.lcsLength`: for all words $u$ and $v$,
`List.lcsLength` is the greatest length of a common subsequence (`List.Sublist`) of $u$ and $v$. -/
theorem isGreatest_common_sublist_length_lcsLength (u v : List α) :
    IsGreatest {k : ℕ | ∃ w : List α, w <+ u ∧ w <+ v ∧ w.length = k} (lcsLength u v) :=
  ⟨exists_sublist_length_eq_lcsLength u v,
    fun _ ⟨_, hwu, hwv, hlen⟩ ↦ hlen ▸ length_le_lcsLength_of_sublist hwu hwv⟩

/-- The LCS length of any word with itself is its length. -/
@[simp, grind =]
theorem lcsLength_self (u : List α) : lcsLength u u = u.length := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- The LCS length is symmetric: $\mathrm{LCS}(u, v) = \mathrm{LCS}(v, u)$. -/
theorem lcsLength_comm (u v : List α) : lcsLength u v = lcsLength v u :=
  (isGreatest_common_sublist_length_lcsLength u v).unique <| by
    convert isGreatest_common_sublist_length_lcsLength v u using 1
    ext k
    exact exists_congr fun w ↦ ⟨fun ⟨hu, hv, hk⟩ ↦ ⟨hv, hu, hk⟩, fun ⟨hv, hu, hk⟩ ↦ ⟨hu, hv, hk⟩⟩

/-- The LCS length of $u$ and $v$ is at most the length of $u$. -/
theorem lcsLength_le_length_left (u v : List α) : lcsLength u v ≤ u.length := by
  rw [← length_lcs]
  exact (lcs_sublist_left u v).length_le

/-- The LCS length of $u$ and $v$ is at most the length of $v$. -/
theorem lcsLength_le_length_right (u v : List α) : lcsLength u v ≤ v.length := by
  rw [← length_lcs]
  exact (lcs_sublist_right u v).length_le

/-- The sum of the Levenshtein edit distance $\mathrm{ED}(u, v)$ and the longest common
subsequence length $\mathrm{LCS}(u, v)$ is at most $|u| + |v|$. -/
theorem editDist_add_lcsLength_le_length_add_length (u v : List α) :
    editDist u v + lcsLength u v ≤ u.length + v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      simp only [List.length_cons] at h1 ih_v ⊢
      rw [editDist_cons_cons, lcsLength_cons_cons]
      split_ifs with hab <;> omega

/-- For every common subsequence $w$ of $u$ and $v$, $\mathrm{ED}(u, v) + |w| \le |u| + |v|$. -/
theorem editDist_add_length_le_length_add_length_of_sublist {w u v : List α}
    (hwu : w <+ u) (hwv : w <+ v) :
    editDist u v + w.length ≤ u.length + v.length :=
  (Nat.add_le_add_left (length_le_lcsLength_of_sublist hwu hwv) _).trans
    (editDist_add_lcsLength_le_length_add_length u v)

end List

end LongestCommonSubsequence

section WithEditDistCarrier

/-- Type synonym around `List` equipping finite words over $\alpha$ with the Levenshtein
real-valued edit distance metric (`MetricSpace`). -/
def WithEditDist (α : Type*) : Type _ := List α

namespace WithEditDist

variable {α : Type*}

/-- The empty word inhabits `WithEditDist`. -/
instance instInhabited : Inhabited (WithEditDist α) := ⟨([] : List α)⟩

/-- Over any nonempty alphabet $\alpha$, `WithEditDist` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (WithEditDist α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨([] : List α), ([a] : List α), (List.cons_ne_nil a []).symm⟩

/-- Equivalence wrapping a word `List` into `WithEditDist`. -/
@[match_pattern] def toWithEditDist : List α ≃ WithEditDist α := Equiv.refl _

/-- Equivalence unwrapping a `WithEditDist` word back to `List`. -/
@[match_pattern] def ofWithEditDist : WithEditDist α ≃ List α := Equiv.refl _

/-- Inverse of `WithEditDist.toWithEditDist`. -/
@[simp, grind =] theorem toWithEditDist_symm_eq : (@toWithEditDist α).symm = ofWithEditDist := rfl

/-- Inverse of `WithEditDist.ofWithEditDist`. -/
@[simp, grind =] theorem ofWithEditDist_symm_eq : (@ofWithEditDist α).symm = toWithEditDist := rfl

/-- Wrapping after unwrapping on `WithEditDist` is the identity. -/
@[simp, grind =] theorem toWithEditDist_ofWithEditDist (x : WithEditDist α) :
    toWithEditDist (ofWithEditDist x) = x := rfl

/-- Unwrapping after wrapping on `WithEditDist` is the identity. -/
@[simp, grind =] theorem ofWithEditDist_toWithEditDist (x : List α) :
    ofWithEditDist (toWithEditDist x) = x := rfl

/-- Injectivity equivalence for `WithEditDist.toWithEditDist`. -/
theorem toWithEditDist_inj {x y : List α} : toWithEditDist x = toWithEditDist y ↔ x = y := Iff.rfl

/-- Injectivity equivalence for `WithEditDist.ofWithEditDist`. -/
theorem ofWithEditDist_inj {x y : WithEditDist α} : ofWithEditDist x = ofWithEditDist y ↔ x = y :=
  Iff.rfl

end WithEditDist

end WithEditDistCarrier

section WithEditDistMetricSpace

namespace WithEditDist

variable {α : Type*} [DecidableEq α]

/-- Decidable equality on `WithEditDist` inherited from `List`. -/
instance instDecidableEq : DecidableEq (WithEditDist α) :=
  fun x y ↦ decidable_of_iff (ofWithEditDist x = ofWithEditDist y) ofWithEditDist_inj

/-- Distance on `WithEditDist` given by `List.editDistReal` on underlying words. -/
instance instDist : Dist (WithEditDist α) where
  dist x y := List.editDistReal (ofWithEditDist x) (ofWithEditDist y)

/-- Distance on `WithEditDist` unfolds to `List.editDistReal` on the underlying `List` words. -/
@[simp, grind =] lemma dist_eq (x y : WithEditDist α) :
    dist x y = List.editDistReal (ofWithEditDist x) (ofWithEditDist y) := rfl

/-- Pseudo-metric space structure on `WithEditDist`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (WithEditDist α) where
  dist_self x := List.editDistReal_self (ofWithEditDist x)
  dist_comm x y := List.editDistReal_comm (ofWithEditDist x) (ofWithEditDist y)
  dist_triangle x y z :=
    List.editDistReal_triangle (ofWithEditDist x) (ofWithEditDist y) (ofWithEditDist z)

/-- Metric space structure on `WithEditDist`. -/
instance instMetricSpace : MetricSpace (WithEditDist α) where
  eq_of_dist_eq_zero h := ofWithEditDist_inj.mp (List.editDistReal_eq_zero.mp h)

end WithEditDist

end WithEditDistMetricSpace
