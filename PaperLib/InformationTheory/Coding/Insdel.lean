module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Finset.Sort

/-!
# Insertion-Deletion Distance, Codes, LCS Characterization, and the Half-Singleton Bound

This module develops pure insertion-deletion (insdel) distance on finite words over an arbitrary
alphabet, its operational equivalence with minimal insertion-deletion edit sequences, the metric
space carrier `PaperLib.WithInsdelDist`, comparison bounds with Levenshtein edit distance and
Hamming distance, longest-common-subsequence characterization of $t$-insdel-correcting codes, the
Cheng–Guruswami–Haeupler–Li half-Singleton bound for linear insdel-correcting codes,
permutation-insdel robustness with its subsequence characterization, translation invariance of
Reed–Solomon evaluation codes, and concrete witnesses over $\mathbb{N}$ and $\mathbb{F}_5$. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.List.SingleInsdelStep`, `PaperLib.List.HasInsdelSeq`: pure insertion/deletion steps
  and $k$-step insdel sequences without substitution.
* `PaperLib.List.insdelDist`, `PaperLib.List.insdelDistReal`: natural-number and real-valued pure
  insertion-deletion distance $|u| + |v| - 2\,\mathrm{LCS}(u, v)$.
* `PaperLib.WithInsdelDist`: type synonym around `List α` carrying the `MetricSpace` structure for
  `PaperLib.List.insdelDistReal`.
* `PaperLib.Set.IsInsdelCorrecting`: $t$-insdel-correcting block codes $C \subseteq \alpha^n$.
* `PaperLib.Set.IsPermInsdelRobust`: $t$-permutation-insdel robust block codes.

## Main results

* `PaperLib.List.insdelDist_add_two_mul_lcsLength`, `PaperLib.List.isLeast_hasInsdelSeq`,
  `PaperLib.List.hasInsdelSeq_insdelDist`, `PaperLib.List.HasInsdelSeq.insdelDist_le`,
  `PaperLib.List.insdelDist_triangle`, `PaperLib.List.editDist_le_insdelDist`,
  `PaperLib.List.insdelDist_le_two_mul_editDist`, `PaperLib.List.insdelDist_append_le`,
  `PaperLib.List.insdelDist_append_left`: operational equivalence, metric laws, Levenshtein
  comparison, and concatenation properties.
* `PaperLib.List.exists_hasInsdelSeq_le_iff_lcsLength`,
  `PaperLib.List.exists_hasInsdelSeq_same_iff_lcsLength`,
  `PaperLib.List.exists_hasInsdelSeq_same_iff_le`, `PaperLib.List.exists_hasInsdelSeq_same_tfae`:
  equal-length common-descendant LCS criteria.
* `PaperLib.List.ofFn_comp_sublist`, `PaperLib.List.insdelDist_ofFn`,
  `PaperLib.List.even_insdelDist_ofFn`, `PaperLib.List.two_le_insdelDist_ofFn_of_ne`,
  `PaperLib.List.le_lcsLength_ofFn_of_strictMono`,
  `PaperLib.List.sub_hammingDist_le_lcsLength_ofFn`,
  `PaperLib.List.insdelDist_ofFn_le_two_mul_hammingDist`: fixed-length tuple parity, order
  embeddings, and Hamming comparison bounds.
* `PaperLib.Set.isInsdelCorrecting_iff_le`, `PaperLib.Set.isInsdelCorrecting_iff_lcsLength`,
  `PaperLib.Set.isPermInsdelRobust_iff_le`, `PaperLib.Set.isPermInsdelRobust_iff_subseq_ne`:
  LCS and injective $(n - t)$-subsequence characterizations.
* `PaperLib.Coding.LinearCode.half_singleton_bound`,
  `PaperLib.Coding.LinearCode.half_singleton_bound_sub`: Cheng–Guruswami–Haeupler–Li
  half-Singleton bound $t + 2 k \le n + 1$.
* `PaperLib.Coding.reedSolomonCode_one_eq_repetitionCode`,
  `PaperLib.Coding.isPermInsdelRobust_repetitionCode_iff`,
  `PaperLib.Coding.reedSolomonCode_add_const`,
  `PaperLib.Coding.exists_nonzero_eval_of_isPermInsdelRobust_reedSolomonCode`: repetition-code
  robustness and Reed–Solomon shift invariance.
* Concrete positive, negative, and sharpness witnesses over $\mathbb{N}$ and `ZMod 5`.

## References

* K. Cheng, V. Guruswami, B. Haeupler, and X. Li, *Efficient Linear and Affine Codes for Correcting
  Insertions/Deletions*, SIAM J. Discrete Math. (2023), doi:10.1137/21m142798x.
* V. Guruswami and R. Li, *Polynomial Time Decodable Codes for the Binary Deletion Channel*,
  IEEE Trans. Inform. Theory (2018), doi:10.1109/tit.2018.2876861.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* V. I. Levenshtein, *Efficient Reconstruction of Sequences from Their Subsequences or
  Supersequences*, J. Combin. Theory Ser. A (2001), doi:10.1006/jcta.2000.3081.
* M. Mitzenmacher, *A survey of results for deletion channels and related synchronization
  channels*, Probab. Surv. (2009), doi:10.1214/08-ps141.
* Roni Con, *Anonymous Shamir's Secret Sharing via Reed-Solomon Codes Against Permutations,
  Insertions, and Deletions*, arXiv:2412.17003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped List

/-! ### Pure insertion-deletion sequences and LCS distance identity -/

section InsdelOperations

namespace List

variable {α : Type*}

/-- A single-character pure insertion or deletion step (without substitution) transforming one
finite word over $\alpha$ into another. -/
inductive SingleInsdelStep : _root_.List α → _root_.List α → Prop
  /-- Delete the head character $a$ from $a :: u$. -/
  | delete (a : α) (u : _root_.List α) : SingleInsdelStep (a :: u) u
  /-- Insert a character $a$ at the head of $u$. -/
  | insert (a : α) (u : _root_.List α) : SingleInsdelStep u (a :: u)
  /-- Perform a single insertion or deletion step inside the tail of $a :: u$. -/
  | cons (a : α) {u v : _root_.List α} (h : SingleInsdelStep u v) :
      SingleInsdelStep (a :: u) (a :: v)

/-- Reversing a single insertion or deletion step yields a single deletion or insertion step. -/
theorem SingleInsdelStep.symm {u v : _root_.List α} (h : SingleInsdelStep u v) :
    SingleInsdelStep v u := by
  induction h with
  | delete a u => exact .insert a u
  | insert a u => exact .delete a u
  | cons a _ ih => exact .cons a ih

/-- Every single insertion or deletion step satisfies $|v| \le |u| + 1$. -/
theorem SingleInsdelStep.length_le_succ {u v : _root_.List α} (h : SingleInsdelStep u v) :
    v.length ≤ u.length + 1 := by
  induction h with
  | delete _ _ => simp only [_root_.List.length_cons]; omega
  | insert _ _ => simp
  | cons _ _ ih => simpa using Nat.succ_le_succ ih

/-- Every single insertion or deletion step changes word length by at most $1$:
$|u| \le |v| + 1$ and $|v| \le |u| + 1$. -/
theorem SingleInsdelStep.length_sub_le {u v : _root_.List α} (h : SingleInsdelStep u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 :=
  ⟨h.symm.length_le_succ, h.length_le_succ⟩

/-- Every single-character insertion-deletion step changes word length by exactly $1$. -/
theorem SingleInsdelStep.length_eq_or_eq {u v : _root_.List α} (h : SingleInsdelStep u v) :
    u.length = v.length + 1 ∨ v.length = u.length + 1 := by
  induction h with
  | delete _ _ => exact Or.inl (by simp)
  | insert _ _ => exact Or.inr (by simp)
  | cons _ _ ih => rcases ih with hlen | hlen <;> simp [hlen]

/-- No single-character insertion-deletion step transforms a word into itself. -/
theorem SingleInsdelStep.ne {u v : _root_.List α} (h : SingleInsdelStep u v) : u ≠ v := by
  intro heq
  have hlen := h.length_eq_or_eq
  rw [heq] at hlen
  omega

/-- Two words of equal length cannot be connected by a single insertion-deletion step. -/
theorem not_singleInsdelStep_of_length_eq {u v : _root_.List α} (h : u.length = v.length) :
    ¬ SingleInsdelStep u v := by
  intro hs
  have hlen := hs.length_eq_or_eq
  omega

/-- Every single pure insertion/deletion step is in particular a single edit step. -/
theorem SingleInsdelStep.to_singleEditStep {u v : _root_.List α} (h : SingleInsdelStep u v) :
    _root_.List.SingleEditStep u v := by
  induction h with
  | delete a u => exact .delete a u
  | insert a u => exact .insert a u
  | cons a _ ih => exact .cons a ih

/-- Predicate asserting that word $u$ transforms into word $v$ via a sequence of $k$
single-character pure insertions and deletions. -/
inductive HasInsdelSeq : _root_.List α → _root_.List α → ℕ → Prop
  /-- Zero insdel steps transform any word $u$ into itself. -/
  | refl (u : _root_.List α) : HasInsdelSeq u u 0
  /-- One insdel step from $u$ to $v$ followed by $k$ steps from $v$ to $w$ gives $k + 1$ steps. -/
  | step {u v w : _root_.List α} {k : ℕ} (hstep : SingleInsdelStep u v)
      (hrest : HasInsdelSeq v w k) : HasInsdelSeq u w (k + 1)

/-- Zero insdel steps transform $u$ into $v$ if and only if $u = v$. -/
@[simp, grind =]
theorem hasInsdelSeq_zero_iff {u v : _root_.List α} : HasInsdelSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasInsdelSeq.refl u⟩

/-- Word $u$ transforms into $w$ in $k + 1$ insdel steps if and only if there is an intermediate
word $v$ reached in one insdel step from $u$ that transforms into $w$ in $k$ steps. -/
@[grind =]
theorem hasInsdelSeq_succ_iff {u w : _root_.List α} {k : ℕ} :
    HasInsdelSeq u w (k + 1) ↔ ∃ v : _root_.List α, SingleInsdelStep u v ∧ HasInsdelSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasInsdelSeq.step hs hr⟩

/-- Prepending a common head symbol $a$ to both words preserves any $k$-step insdel sequence. -/
theorem HasInsdelSeq.cons (a : α) {u v : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    HasInsdelSeq (a :: u) (a :: v) k := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (.cons a hstep) ih

/-- Appending a single insdel step at the end of a $k$-step insdel sequence increases the step
count by $1$. -/
theorem HasInsdelSeq.snoc {u v w : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k)
    (hstep : SingleInsdelStep v w) : HasInsdelSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hfirst _ ih => exact .step hfirst (ih hstep)

/-- Concatenating a $k_1$-step insdel sequence from $u$ to $v$ with a $k_2$-step insdel sequence
from $v$ to $w$ yields a $(k_1 + k_2)$-step insdel sequence from $u$ to $w$. -/
theorem HasInsdelSeq.trans {u v w : _root_.List α} {k₁ k₂ : ℕ} (h₁ : HasInsdelSeq u v k₁)
    (h₂ : HasInsdelSeq v w k₂) : HasInsdelSeq u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih => rw [Nat.succ_add]; exact .step hstep (ih h₂)

/-- Reversing every deletion and insertion in a $k$-step insdel sequence from $u$ to $v$ yields a
$k$-step insdel sequence from $v$ to $u$. -/
theorem HasInsdelSeq.symm {u v : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    HasInsdelSeq v u k := by
  induction h with | refl u => exact .refl u | step hstep _ ih => exact ih.snoc hstep.symm

/-- Every subsequence $w \le u$ (`w <+ u`) is obtained from $u$ by $|u| - |w|$ deletions. -/
theorem HasInsdelSeq.of_sublist {w u : _root_.List α} (h : w <+ u) :
    HasInsdelSeq u w (u.length - w.length) := by
  induction h with
  | slnil => exact .refl []
  | @cons w' u' a h' ih =>
    have hlen : w'.length ≤ u'.length := h'.length_le
    rw [show (a :: u').length - w'.length = (u'.length - w'.length) + 1 by simp; omega]
    exact .step (.delete a u') ih
  | @cons_cons w' u' a _ ih =>
    simpa only [_root_.List.length_cons, Nat.succ_sub_succ_eq_sub] using ih.cons a

/-- Inserting $r$ copies of a symbol $a$ at the front of $u$ takes $r$ insdel steps. -/
theorem HasInsdelSeq.replicate_append (r : ℕ) (a : α) (u : _root_.List α) :
    HasInsdelSeq u (_root_.List.replicate r a ++ u) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [_root_.List.replicate_succ, _root_.List.cons_append]; exact ih.snoc (.insert a _)

/-- Any $k$-step insdel sequence from $u$ to $v$ changes length by at most $k$:
$|u| \le |v| + k$ and $|v| \le |u| + k$. -/
theorem HasInsdelSeq.length_sub_le {u v : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    u.length ≤ v.length + k ∧ v.length ≤ u.length + k := by
  induction h with | refl _ => simp | step hstep _ ih => have hs := hstep.length_sub_le; omega

/-- Any $k$-step insdel sequence from $u$ to $v$ yields a $k$-step edit sequence from $u$ to $v$. -/
theorem HasInsdelSeq.to_hasEditSeq {u v : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    _root_.List.HasEditSeq u v k := by
  induction h with
  | refl u => exact .refl u
  | step hstep _ ih => exact .step hstep.to_singleEditStep ih

private lemma SingleInsdelStep.cases_sublist {u v : _root_.List α} (h : SingleInsdelStep u v) :
    (v <+ u ∧ u.length = v.length + 1) ∨ (u <+ v ∧ v.length = u.length + 1) := by
  induction h with
  | delete a u => exact Or.inl ⟨_root_.List.sublist_cons_self a u, by simp⟩
  | insert a u => exact Or.inr ⟨_root_.List.sublist_cons_self a u, by simp⟩
  | cons a _ ih =>
    rcases ih with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;>
      [exact Or.inl ⟨hs.cons_cons a, by simp [hl]⟩; exact Or.inr ⟨hs.cons_cons a, by simp [hl]⟩]

private lemma SingleInsdelStep.exists_sublist_of_sublist {u v s : _root_.List α}
    (hstep : SingleInsdelStep u v) (hs : s <+ v) :
    ∃ s' : _root_.List α, s' <+ u ∧ s' <+ s ∧ s.length ≤ s'.length + 1 := by
  induction hstep generalizing s with
  | delete a u =>
    exact ⟨s, hs.trans (_root_.List.sublist_cons_self a u), _root_.List.Sublist.refl s, by omega⟩
  | insert a u =>
    rcases _root_.List.sublist_cons_iff.mp hs with hsu | ⟨r, rfl, hru⟩
    · exact ⟨s, hsu, _root_.List.Sublist.refl s, by omega⟩
    · exact ⟨r, hru, _root_.List.sublist_cons_self a r, by simp⟩
  | cons a _ ih =>
    rcases _root_.List.sublist_cons_iff.mp hs with hsv | ⟨r, rfl, hrv⟩
    · obtain ⟨s', hs'u, hs's, hlen⟩ := ih hsv
      exact ⟨s', hs'u.trans (_root_.List.sublist_cons_self a _), hs's, hlen⟩
    · obtain ⟨r', hr'u, hr'r, hlen⟩ := ih hrv
      refine ⟨a :: r', hr'u.cons_cons a, hr'r.cons_cons a, ?_⟩
      simpa using Nat.succ_le_succ hlen

end List

end InsdelOperations

namespace List

section InsdelDistance

variable {α : Type*} [DecidableEq α]

/-- Pure insertion-deletion distance $\mathrm{ID}(u, v) = |u| + |v| - 2\,\mathrm{LCS}(u, v)$
between two finite words over $\alpha$. -/
@[expose] def insdelDist (u v : _root_.List α) : ℕ :=
  u.length + v.length - 2 * _root_.List.lcsLength u v

/-- Definitional formula for `PaperLib.List.insdelDist`. -/
theorem insdelDist_def (u v : _root_.List α) :
    insdelDist u v = u.length + v.length - 2 * _root_.List.lcsLength u v := rfl

/-- The real-valued insertion-deletion distance $\mathrm{ID}_{\mathbb{R}}(u, v) \in \mathbb{R}$. -/
@[expose] def insdelDistReal (u v : _root_.List α) : ℝ := (insdelDist u v : ℝ)

/-- Definitional unfolding of `PaperLib.List.insdelDistReal`. -/
@[grind =] theorem insdelDistReal_def (u v : _root_.List α) :
    insdelDistReal u v = (insdelDist u v : ℝ) := rfl

/-- Exact LCS-insdel identity: $\mathrm{ID}(u, v) + 2\,\mathrm{LCS}(u, v) = |u| + |v|$. -/
theorem insdelDist_add_two_mul_lcsLength (u v : _root_.List α) :
    insdelDist u v + 2 * _root_.List.lcsLength u v = u.length + v.length := by
  have hl := _root_.List.lcsLength_le_length_left u v
  have hr := _root_.List.lcsLength_le_length_right u v
  rw [insdelDist_def]; omega

/-- The insdel distance from the empty word $[]$ to $v$ equals $|v|$. -/
@[simp, grind =]
theorem insdelDist_nil_left (v : _root_.List α) : insdelDist [] v = v.length := by
  simp [insdelDist_def]

/-- The insdel distance from $u$ to the empty word $[]$ equals $|u|$. -/
@[simp, grind =]
theorem insdelDist_nil_right (u : _root_.List α) : insdelDist u [] = u.length := by
  simp [insdelDist_def]

/-- The insdel distance from any word to itself is $0$. -/
@[simp, grind =]
theorem insdelDist_self (u : _root_.List α) : insdelDist u u = 0 := by
  rw [insdelDist_def, _root_.List.lcsLength_self]; omega

/-- Prepending the same character $a$ to both words preserves insertion-deletion distance. -/
@[simp, grind =]
theorem insdelDist_cons_same (a : α) (u v : _root_.List α) :
    insdelDist (a :: u) (a :: v) = insdelDist u v := by
  rw [insdelDist_def, insdelDist_def, _root_.List.lcsLength_cons_cons]
  simp only [↓reduceIte, _root_.List.length_cons]
  have h1 := _root_.List.lcsLength_le_length_left u v
  have h2 := _root_.List.lcsLength_le_length_right u v
  omega

/-- Pure insertion-deletion distance is symmetric: $\mathrm{ID}(u, v) = \mathrm{ID}(v, u)$. -/
theorem insdelDist_comm (u v : _root_.List α) : insdelDist u v = insdelDist v u := by
  rw [insdelDist_def, insdelDist_def, _root_.List.lcsLength_comm, Nat.add_comm u.length v.length]

/-- Monotonicity of `List.lcsLength` in the left argument under `List.Sublist`. -/
theorem lcsLength_le_lcsLength_of_sublist_left {u₁ u₂ : _root_.List α} (h : u₁ <+ u₂)
    (w : _root_.List α) :
    _root_.List.lcsLength u₁ w ≤ _root_.List.lcsLength u₂ w := by
  have hlen := _root_.List.length_le_lcsLength_of_sublist
    ((_root_.List.lcs_sublist_left u₁ w).trans h) (_root_.List.lcs_sublist_right u₁ w)
  simpa only [_root_.List.length_lcs] using hlen

/-- Prepending a character $a$ to $u$ does not decrease `List.lcsLength` with $w$. -/
theorem lcsLength_le_lcsLength_cons_left (a : α) (u w : _root_.List α) :
    _root_.List.lcsLength u w ≤ _root_.List.lcsLength (a :: u) w :=
  lcsLength_le_lcsLength_of_sublist_left (_root_.List.sublist_cons_self a u) w

/-- Prepending a character $a$ to $u$ increases `List.lcsLength` with $w$ by at most $1$. -/
theorem lcsLength_cons_left_le_succ (a : α) (u w : _root_.List α) :
    _root_.List.lcsLength (a :: u) w ≤ _root_.List.lcsLength u w + 1 := by
  rcases _root_.List.sublist_cons_iff.mp (_root_.List.lcs_sublist_left (a :: u) w) with
    h | ⟨r, hr_eq, hr_sub⟩
  · have hle :=
      _root_.List.length_le_lcsLength_of_sublist h (_root_.List.lcs_sublist_right (a :: u) w)
    rw [_root_.List.length_lcs] at hle; omega
  · have hrw : r <+ w :=
      (_root_.List.sublist_cons_self a r).trans (hr_eq ▸ _root_.List.lcs_sublist_right (a :: u) w)
    have hle := _root_.List.length_le_lcsLength_of_sublist hr_sub hrw
    have hlen : (_root_.List.lcs (a :: u) w).length = r.length + 1 := by simp [hr_eq]
    rw [_root_.List.length_lcs] at hlen; omega

/-- Every pair of words $(u, v)$ admits an insdel sequence of length
`PaperLib.List.insdelDist u v`. -/
theorem hasInsdelSeq_insdelDist (u v : _root_.List α) : HasInsdelSeq u v (insdelDist u v) := by
  obtain ⟨w, hwu, hwv, hlen⟩ := _root_.List.exists_sublist_length_eq_lcsLength u v
  have h12 := (HasInsdelSeq.of_sublist hwu).trans (HasInsdelSeq.of_sublist hwv).symm
  have hwu_le := hwu.length_le; have hwv_le := hwv.length_le
  rwa [show u.length - w.length + (v.length - w.length) = insdelDist u v by
    rw [insdelDist_def, ← hlen]; omega] at h12

/-- A single insertion-deletion step from $u$ to $v$ increases insertion-deletion distance to any
target word $w$ by at most $1$: $\mathrm{ID}(u, w) \le \mathrm{ID}(v, w) + 1$. -/
theorem SingleInsdelStep.insdelDist_le_succ {u v : _root_.List α} (hstep : SingleInsdelStep u v)
    (w : _root_.List α) : insdelDist u w ≤ insdelDist v w + 1 := by
  have hu := insdelDist_add_two_mul_lcsLength u w
  have hv := insdelDist_add_two_mul_lcsLength v w
  obtain ⟨s, hsv, hsw, hlen_s⟩ := _root_.List.exists_sublist_length_eq_lcsLength v w
  rcases hstep.cases_sublist with ⟨hvu, hlen⟩ | ⟨_huv, hlen⟩
  · have hlcs := hlen_s ▸ _root_.List.length_le_lcsLength_of_sublist (hsv.trans hvu) hsw; omega
  · obtain ⟨s', hs'u, hs's, hslen⟩ := hstep.exists_sublist_of_sublist hsv
    have hlcs := _root_.List.length_le_lcsLength_of_sublist hs'u (hs's.trans hsw); omega

/-- Every $k$-step insdel sequence from $u$ to $v$ satisfies $\mathrm{ID}(u, v) \le k$. -/
theorem HasInsdelSeq.insdelDist_le {u v : _root_.List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    insdelDist u v ≤ k := by
  induction h with
  | refl u => simp
  | @step _ _ w _ hstep _ ih => have h1 := hstep.insdelDist_le_succ w; omega

/-- Operational characterization of pure insertion-deletion distance: `PaperLib.List.insdelDist u v`
is the minimum length of an insdel sequence transforming $u$ into $v$. -/
theorem isLeast_hasInsdelSeq (u v : _root_.List α) :
    IsLeast {k : ℕ | HasInsdelSeq u v k} (insdelDist u v) :=
  ⟨hasInsdelSeq_insdelDist u v, fun _ hk ↦ hk.insdelDist_le⟩

/-- Pure insertion-deletion distance vanishes if and only if the two words are equal. -/
@[simp, grind =]
theorem insdelDist_eq_zero {u v : _root_.List α} : insdelDist u v = 0 ↔ u = v :=
  ⟨fun h ↦ hasInsdelSeq_zero_iff.mp (h ▸ hasInsdelSeq_insdelDist u v),
    fun h ↦ h ▸ insdelDist_self u⟩

/-- Pure insertion-deletion distance is strictly positive iff the two words are distinct. -/
theorem insdelDist_pos {u v : _root_.List α} : 0 < insdelDist u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (not_congr insdelDist_eq_zero)

/-- Any two distinct words have insdel distance at least $1$. -/
theorem one_le_insdelDist_of_ne {u v : _root_.List α} (h : u ≠ v) : 1 ≤ insdelDist u v :=
  insdelDist_pos.mpr h

/-- Every single-character insertion-deletion step has insertion-deletion distance $1$. -/
theorem SingleInsdelStep.insdelDist_eq_one {u v : _root_.List α} (h : SingleInsdelStep u v) :
    insdelDist u v = 1 :=
  le_antisymm (by simpa using h.insdelDist_le_succ v) (one_le_insdelDist_of_ne h.ne)

/-- Pure insertion-deletion distance satisfies the triangle inequality. -/
theorem insdelDist_triangle (u v w : _root_.List α) :
    insdelDist u w ≤ insdelDist u v + insdelDist v w :=
  ((hasInsdelSeq_insdelDist u v).trans (hasInsdelSeq_insdelDist v w)).insdelDist_le

/-- The real-valued insertion-deletion distance is nonnegative. -/
theorem insdelDistReal_nonneg (u v : _root_.List α) : 0 ≤ insdelDistReal u v :=
  Nat.cast_nonneg (insdelDist u v)

/-- The real-valued insertion-deletion distance from a word to itself is $0$. -/
@[simp, grind =]
theorem insdelDistReal_self (u : _root_.List α) : insdelDistReal u u = 0 := by
  rw [insdelDistReal_def, insdelDist_self, Nat.cast_zero]

/-- The real-valued insertion-deletion distance vanishes if and only if the words are equal. -/
@[simp, grind =]
theorem insdelDistReal_eq_zero {u v : _root_.List α} :
    insdelDistReal u v = 0 ↔ u = v :=
  Nat.cast_eq_zero.trans insdelDist_eq_zero

/-- The real-valued insertion-deletion distance is strictly positive iff the words are distinct. -/
theorem insdelDistReal_pos {u v : _root_.List α} : 0 < insdelDistReal u v ↔ u ≠ v :=
  Nat.cast_pos.trans insdelDist_pos

/-- Any two distinct words have real-valued insertion-deletion distance at least $1$. -/
theorem one_le_insdelDistReal_of_ne {u v : _root_.List α} (h : u ≠ v) :
    1 ≤ insdelDistReal u v :=
  Nat.one_le_cast.mpr (one_le_insdelDist_of_ne h)

/-- The real-valued insertion-deletion distance is symmetric. -/
theorem insdelDistReal_comm (u v : _root_.List α) : insdelDistReal u v = insdelDistReal v u :=
  congrArg Nat.cast (insdelDist_comm u v)

/-- The real-valued insertion-deletion distance satisfies the triangle inequality. -/
theorem insdelDistReal_triangle (u v w : _root_.List α) :
    insdelDistReal u w ≤ insdelDistReal u v + insdelDistReal v w := by
  rw [insdelDistReal_def, insdelDistReal_def, insdelDistReal_def]
  exact_mod_cast insdelDist_triangle u v w

/-- Every single-character Levenshtein edit step has insertion-deletion distance at most $2$. -/
theorem insdelDist_le_two_of_singleEditStep {u v : _root_.List α}
    (h : _root_.List.SingleEditStep u v) : insdelDist u v ≤ 2 := by
  induction h with
  | delete a u => have h1 := (SingleInsdelStep.delete a u).insdelDist_eq_one; omega
  | insert a u => have h1 := (SingleInsdelStep.insert a u).insdelDist_eq_one; omega
  | substitute a b u =>
    have h1 := (SingleInsdelStep.delete a u).insdelDist_eq_one
    have h2 := (SingleInsdelStep.insert b u).insdelDist_eq_one
    have htri := insdelDist_triangle (a :: u) u (b :: u)
    omega
  | cons a _ ih => simpa [insdelDist_cons_same] using ih

/-- Any $k$-step Levenshtein edit sequence from $u$ to $v$ satisfies $\mathrm{ID}(u, v) \le 2k$. -/
theorem insdelDist_le_two_mul_of_hasEditSeq {u v : _root_.List α} {k : ℕ}
    (h : _root_.List.HasEditSeq u v k) : insdelDist u v ≤ 2 * k := by
  induction h with
  | refl _ => simp
  | @step u v w k hstep _ ih =>
    have htri := insdelDist_triangle u v w
    have h2 := insdelDist_le_two_of_singleEditStep hstep
    omega

/-- Levenshtein edit distance is bounded above by pure insertion-deletion distance. -/
theorem editDist_le_insdelDist (u v : _root_.List α) :
    _root_.List.editDist u v ≤ insdelDist u v :=
  (_root_.List.isLeast_hasEditSeq u v).2 (hasInsdelSeq_insdelDist u v).to_hasEditSeq

/-- Insertion-deletion distance is bounded above by twice the Levenshtein edit distance. -/
theorem insdelDist_le_two_mul_editDist (u v : _root_.List α) :
    insdelDist u v ≤ 2 * _root_.List.editDist u v :=
  insdelDist_le_two_mul_of_hasEditSeq (_root_.List.hasEditSeq_editDist u v)

/-- Longest common subsequence length is superadditive under concatenation. -/
theorem lcsLength_append_ge (u₁ u₂ v₁ v₂ : _root_.List α) :
    _root_.List.lcsLength u₁ v₁ + _root_.List.lcsLength u₂ v₂ ≤
      _root_.List.lcsLength (u₁ ++ u₂) (v₁ ++ v₂) := by
  have hu : _root_.List.lcs u₁ v₁ ++ _root_.List.lcs u₂ v₂ <+ u₁ ++ u₂ :=
    (_root_.List.lcs_sublist_left u₁ v₁).append (_root_.List.lcs_sublist_left u₂ v₂)
  have hv : _root_.List.lcs u₁ v₁ ++ _root_.List.lcs u₂ v₂ <+ v₁ ++ v₂ :=
    (_root_.List.lcs_sublist_right u₁ v₁).append (_root_.List.lcs_sublist_right u₂ v₂)
  have hle := _root_.List.length_le_lcsLength_of_sublist hu hv
  simpa only [_root_.List.length_append, _root_.List.length_lcs] using hle

/-- Insertion-deletion distance is subadditive under word concatenation. -/
theorem insdelDist_append_le (u₁ u₂ v₁ v₂ : _root_.List α) :
    insdelDist (u₁ ++ u₂) (v₁ ++ v₂) ≤ insdelDist u₁ v₁ + insdelDist u₂ v₂ := by
  rw [insdelDist_def, insdelDist_def, insdelDist_def,
    _root_.List.length_append, _root_.List.length_append]
  have h := lcsLength_append_ge u₁ u₂ v₁ v₂
  have hl1 := _root_.List.lcsLength_le_length_left u₁ v₁
  have hr1 := _root_.List.lcsLength_le_length_right u₁ v₁
  have hl2 := _root_.List.lcsLength_le_length_left u₂ v₂
  have hr2 := _root_.List.lcsLength_le_length_right u₂ v₂
  omega

/-- Prepending a common prefix $w$ leaves insertion-deletion distance unchanged. -/
theorem insdelDist_append_left (w u v : _root_.List α) :
    insdelDist (w ++ u) (w ++ v) = insdelDist u v := by
  induction w with
  | nil => simp
  | cons a w ih => simpa only [_root_.List.cons_append, insdelDist_cons_same] using ih

/-- Equal-length words $u, v$ of length $n$ admit a common word $y$ reachable in at most $t$ insdel
steps from each if and only if $n \le \mathrm{LCS}(u, v) + t$. -/
theorem exists_hasInsdelSeq_le_iff_lcsLength {u v : _root_.List α} {n t : ℕ}
    (hu : u.length = n) (hv : v.length = n) :
    (∃ y : _root_.List α, ∃ t₁ t₂ : ℕ,
        t₁ ≤ t ∧ t₂ ≤ t ∧ HasInsdelSeq u y t₁ ∧ HasInsdelSeq v y t₂) ↔
      n ≤ _root_.List.lcsLength u v + t := by
  constructor
  · rintro ⟨y, t₁, t₂, ht₁, ht₂, h₁, h₂⟩
    have hle := (h₁.trans h₂.symm).insdelDist_le
    have hid := insdelDist_add_two_mul_lcsLength u v
    omega
  · intro hle
    obtain ⟨w, hwu, hwv, hlen⟩ := _root_.List.exists_sublist_length_eq_lcsLength u v
    exact ⟨w, u.length - w.length, v.length - w.length, by omega, by omega,
      HasInsdelSeq.of_sublist hwu, HasInsdelSeq.of_sublist hwv⟩

/-- Equal-length words $u, v$ of length $n$ over a nonempty alphabet admit a common word $y$
reachable in exactly $t$ insdel steps from each if and only if $n \le \mathrm{LCS}(u, v) + t$. -/
theorem exists_hasInsdelSeq_same_iff_lcsLength [Nonempty α] {u v : _root_.List α} {n t : ℕ}
    (hu : u.length = n) (hv : v.length = n) :
    (∃ y : _root_.List α, HasInsdelSeq u y t ∧ HasInsdelSeq v y t) ↔
      n ≤ _root_.List.lcsLength u v + t := by
  refine ⟨fun ⟨y, h₁, h₂⟩ ↦
    (exists_hasInsdelSeq_le_iff_lcsLength hu hv).mp ⟨y, t, t, le_rfl, le_rfl, h₁, h₂⟩, fun hle ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨w, hwu, hwv, hlen⟩ := _root_.List.exists_sublist_length_eq_lcsLength u v
  let r : ℕ := t - (n - w.length)
  have h1 := (HasInsdelSeq.of_sublist hwu).trans (HasInsdelSeq.replicate_append r a w)
  have h2 := (HasInsdelSeq.of_sublist hwv).trans (HasInsdelSeq.replicate_append r a w)
  have hwl : w.length ≤ n := hlen ▸ hu ▸ _root_.List.lcsLength_le_length_left u v
  rw [show u.length - w.length + r = t by omega] at h1
  rw [show v.length - w.length + r = t by omega] at h2
  exact ⟨_root_.List.replicate r a ++ w, h1, h2⟩

/-- Three-way `List.TFAE` equivalence between common $t$-step insdel descendants, common
$(\le t)$-step insdel descendants, and $n \le \mathrm{LCS}(u, v) + t$ for equal-length words over
a nonempty alphabet. -/
theorem exists_hasInsdelSeq_same_tfae [Nonempty α] {u v : _root_.List α} {n t : ℕ}
    (hu : u.length = n) (hv : v.length = n) :
    [ ∃ y : _root_.List α, HasInsdelSeq u y t ∧ HasInsdelSeq v y t,
      ∃ y : _root_.List α, ∃ t₁ t₂ : ℕ,
        t₁ ≤ t ∧ t₂ ≤ t ∧ HasInsdelSeq u y t₁ ∧ HasInsdelSeq v y t₂,
      n ≤ _root_.List.lcsLength u v + t ].TFAE := by
  tfae_have 1 ↔ 3 := exists_hasInsdelSeq_same_iff_lcsLength hu hv
  tfae_have 2 ↔ 3 := exists_hasInsdelSeq_le_iff_lcsLength hu hv
  tfae_finish

end InsdelDistance

section InsdelSameLe

/-- Over a nonempty alphabet, equal-length words $u, v$ share a common $t$-step insdel descendant
if and only if they share a common $(\le t)$-step insdel descendant. -/
theorem exists_hasInsdelSeq_same_iff_le {α : Type*} [Nonempty α] {u v : _root_.List α} {n t : ℕ}
    (hu : u.length = n) (hv : v.length = n) :
    (∃ y : _root_.List α, HasInsdelSeq u y t ∧ HasInsdelSeq v y t) ↔
      ∃ y : _root_.List α, ∃ t₁ t₂ : ℕ,
        t₁ ≤ t ∧ t₂ ≤ t ∧ HasInsdelSeq u y t₁ ∧ HasInsdelSeq v y t₂ := by
  classical
  exact (exists_hasInsdelSeq_same_iff_lcsLength hu hv).trans
    (exists_hasInsdelSeq_le_iff_lcsLength hu hv).symm

end InsdelSameLe

end List

/-! ### Metric space carrier `WithInsdelDist` -/

section WithInsdelDistCarrier

/-- Type synonym around `List` equipping finite words over $\alpha$ with the real-valued
insertion-deletion metric (`MetricSpace`). -/
@[expose] def WithInsdelDist (α : Type*) : Type _ := _root_.List α

namespace WithInsdelDist

variable {α : Type*}

/-- The empty word inhabits `PaperLib.WithInsdelDist`. -/
instance instInhabited : Inhabited (WithInsdelDist α) := ⟨([] : _root_.List α)⟩

/-- Over any nonempty alphabet $\alpha$, `PaperLib.WithInsdelDist` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (WithInsdelDist α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨([] : _root_.List α), ([a] : _root_.List α), (_root_.List.cons_ne_nil a []).symm⟩

/-- Equivalence wrapping a word `List` into `PaperLib.WithInsdelDist`. -/
@[expose, match_pattern] def toWithInsdelDist : _root_.List α ≃ WithInsdelDist α := Equiv.refl _

/-- Equivalence unwrapping a `PaperLib.WithInsdelDist` word back to `List`. -/
@[expose, match_pattern] def ofWithInsdelDist : WithInsdelDist α ≃ _root_.List α := Equiv.refl _

/-- Inverse of `PaperLib.WithInsdelDist.toWithInsdelDist`. -/
@[simp, grind =] theorem toWithInsdelDist_symm_eq :
    (@toWithInsdelDist α).symm = ofWithInsdelDist := rfl

/-- Inverse of `PaperLib.WithInsdelDist.ofWithInsdelDist`. -/
@[simp, grind =] theorem ofWithInsdelDist_symm_eq :
    (@ofWithInsdelDist α).symm = toWithInsdelDist := rfl

/-- Wrapping after unwrapping on `PaperLib.WithInsdelDist` is the identity. -/
@[simp, grind =] theorem toWithInsdelDist_ofWithInsdelDist (x : WithInsdelDist α) :
    toWithInsdelDist (ofWithInsdelDist x) = x := rfl

/-- Unwrapping after wrapping on `PaperLib.WithInsdelDist` is the identity. -/
@[simp, grind =] theorem ofWithInsdelDist_toWithInsdelDist (x : _root_.List α) :
    ofWithInsdelDist (toWithInsdelDist x) = x := rfl

/-- Injectivity equivalence for `PaperLib.WithInsdelDist.toWithInsdelDist`. -/
theorem toWithInsdelDist_inj {x y : _root_.List α} :
    toWithInsdelDist x = toWithInsdelDist y ↔ x = y := Iff.rfl

/-- Injectivity equivalence for `PaperLib.WithInsdelDist.ofWithInsdelDist`. -/
theorem ofWithInsdelDist_inj {x y : WithInsdelDist α} :
    ofWithInsdelDist x = ofWithInsdelDist y ↔ x = y := Iff.rfl

end WithInsdelDist

end WithInsdelDistCarrier

section WithInsdelDistMetricSpace

namespace WithInsdelDist

variable {α : Type*} [DecidableEq α]

/-- Decidable equality on `PaperLib.WithInsdelDist` inherited from `List`. -/
instance instDecidableEq : DecidableEq (WithInsdelDist α) :=
  fun x y ↦ decidable_of_iff (ofWithInsdelDist x = ofWithInsdelDist y) ofWithInsdelDist_inj

/-- Distance on `PaperLib.WithInsdelDist` given by `insdelDistReal` on underlying words. -/
instance instDist : Dist (WithInsdelDist α) where
  dist x y := PaperLib.List.insdelDistReal (ofWithInsdelDist x) (ofWithInsdelDist y)

/-- Distance on `PaperLib.WithInsdelDist` unfolds to `insdelDistReal` on the underlying `List`
words. -/
@[simp, grind =] theorem dist_eq (x y : WithInsdelDist α) :
    dist x y = PaperLib.List.insdelDistReal (ofWithInsdelDist x) (ofWithInsdelDist y) := rfl

/-- Pseudo-metric space structure on `PaperLib.WithInsdelDist`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (WithInsdelDist α) where
  dist_self x := PaperLib.List.insdelDistReal_self (ofWithInsdelDist x)
  dist_comm x y := PaperLib.List.insdelDistReal_comm (ofWithInsdelDist x) (ofWithInsdelDist y)
  dist_triangle x y z := PaperLib.List.insdelDistReal_triangle
    (ofWithInsdelDist x) (ofWithInsdelDist y) (ofWithInsdelDist z)

/-- Metric space structure on `PaperLib.WithInsdelDist`. -/
instance instMetricSpace : MetricSpace (WithInsdelDist α) where
  eq_of_dist_eq_zero h :=
    ofWithInsdelDist_inj.mp (PaperLib.List.insdelDistReal_eq_zero.mp h)

end WithInsdelDist

end WithInsdelDistMetricSpace

/-! ### Fixed-length tuple bridges, Hamming bounds, and word separation witnesses -/

namespace List

section TupleAndHammingBridges

/-- Pulling back a tuple $a : \mathrm{Fin}\,n \to \alpha$ along a strictly monotone map
$f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ produces a subsequence (`List.Sublist`) of
`List.ofFn a`. -/
theorem ofFn_comp_sublist {α : Type*} {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (a : Fin n → α) : _root_.List.ofFn (a ∘ f) <+ _root_.List.ofFn a := by
  rw [_root_.List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let e : Fin (_root_.List.ofFn (a ∘ f)).length ↪o Fin (_root_.List.ofFn a).length :=
    (Fin.castOrderIso _root_.List.length_ofFn).toOrderEmbedding.trans
      ((OrderEmbedding.ofStrictMono f hf).trans
        (Fin.castOrderIso _root_.List.length_ofFn.symm).toOrderEmbedding)
  refine ⟨e, fun i ↦ ?_⟩
  rw [_root_.List.get_ofFn, _root_.List.get_ofFn]
  change a (f (Fin.cast _root_.List.length_ofFn i)) = a (Fin.cast _root_.List.length_ofFn (e i))
  simp [e]

variable {α : Type*} [DecidableEq α]

/-- For equal-length words $u$ and $v$, $\mathrm{ID}(u, v) = 2(|u| - \mathrm{LCS}(u, v))$. -/
theorem insdelDist_eq_two_mul_sub_lcsLength_of_length_eq {u v : _root_.List α}
    (hlen : u.length = v.length) :
    insdelDist u v = 2 * (u.length - _root_.List.lcsLength u v) := by
  rw [insdelDist_def]
  have hle := _root_.List.lcsLength_le_length_left u v
  omega

/-- The insertion-deletion distance between any two equal-length words is even. -/
theorem even_insdelDist_of_length_eq {u v : _root_.List α} (hlen : u.length = v.length) :
    Even (insdelDist u v) :=
  ⟨u.length - _root_.List.lcsLength u v, by
    rw [insdelDist_eq_two_mul_sub_lcsLength_of_length_eq hlen, two_mul]⟩

/-- For tuples $a, b : \mathrm{Fin}\,n \to \alpha$,
$\mathrm{ID}(\mathrm{ofFn}\,a, \mathrm{ofFn}\,b) = 2(n - \mathrm{LCS}(\mathrm{ofFn}\,a,
\mathrm{ofFn}\,b))$. -/
theorem insdelDist_ofFn {n : ℕ} (a b : Fin n → α) :
    insdelDist (_root_.List.ofFn a) (_root_.List.ofFn b) =
      2 * (n - _root_.List.lcsLength (_root_.List.ofFn a) (_root_.List.ofFn b)) := by
  rw [insdelDist_eq_two_mul_sub_lcsLength_of_length_eq (by simp), _root_.List.length_ofFn]

/-- The insertion-deletion distance between `List.ofFn a` and `List.ofFn b` for
$a, b : \mathrm{Fin}\,n \to \alpha$ is always even. -/
theorem even_insdelDist_ofFn {n : ℕ} (a b : Fin n → α) :
    Even (insdelDist (_root_.List.ofFn a) (_root_.List.ofFn b)) :=
  even_insdelDist_of_length_eq (by simp)

/-- Distinct tuples $a \ne b : \mathrm{Fin}\,n \to \alpha$ have insertion-deletion distance at
least $2$ between `List.ofFn a` and `List.ofFn b`. -/
theorem two_le_insdelDist_ofFn_of_ne {n : ℕ} {a b : Fin n → α} (h : a ≠ b) :
    2 ≤ insdelDist (_root_.List.ofFn a) (_root_.List.ofFn b) := by
  have hne : _root_.List.ofFn a ≠ _root_.List.ofFn b := _root_.List.ofFn_inj.not.mpr h
  have hpos : 0 < insdelDist (_root_.List.ofFn a) (_root_.List.ofFn b) := insdelDist_pos.mpr hne
  have heq := insdelDist_ofFn a b
  omega

/-- Two strictly monotone embeddings $f, g : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ on which
$a(f(i)) = b(g(i))$ for all $i$ witness $m \le \mathrm{LCS}(\mathrm{ofFn}\,a, \mathrm{ofFn}\,b)$. -/
theorem le_lcsLength_ofFn_of_strictMono {m n : ℕ} {a b : Fin n → α} (f g : Fin m → Fin n)
    (hf : StrictMono f) (hg : StrictMono g) (heq : ∀ i, a (f i) = b (g i)) :
    m ≤ _root_.List.lcsLength (_root_.List.ofFn a) (_root_.List.ofFn b) := by
  have hsub_a : _root_.List.ofFn (a ∘ f) <+ _root_.List.ofFn a := ofFn_comp_sublist f hf a
  have hsub_b : _root_.List.ofFn (a ∘ f) <+ _root_.List.ofFn b := by
    have hfun : a ∘ f = b ∘ g := funext heq
    rw [hfun]
    exact ofFn_comp_sublist g hg b
  have hlen := _root_.List.length_le_lcsLength_of_sublist hsub_a hsub_b
  simpa only [_root_.List.length_ofFn] using hlen

/-- The number of agreeing coordinates $n - d_H(a, b)$ is a lower bound for
$\mathrm{LCS}(\mathrm{ofFn}\,a, \mathrm{ofFn}\,b)$. -/
theorem sub_hammingDist_le_lcsLength_ofFn {n : ℕ} (a b : Fin n → α) :
    n - hammingDist a b ≤ _root_.List.lcsLength (_root_.List.ofFn a) (_root_.List.ofFn b) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i = b i
  have hcard_sum : S.card + hammingDist a b = n := by
    have hsplit : S.card + (Finset.univ.filter fun i : Fin n ↦ ¬ a i = b i).card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ a i = b i)
    have hham : (Finset.univ.filter fun i : Fin n ↦ ¬ a i = b i).card = hammingDist a b := by
      rw [hammingDist]
    simpa only [Finset.card_fin, hham] using hsplit
  have hS_eq : S.card = n - hammingDist a b := by omega
  let f : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have heq : ∀ i : Fin S.card, a (f i) = b (f i) := fun i ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2
  rw [← hS_eq]
  exact le_lcsLength_ofFn_of_strictMono f f f.strictMono f.strictMono heq

/-- For tuples $a, b : \mathrm{Fin}\,n \to \alpha$,
$\mathrm{ID}(\mathrm{ofFn}\,a, \mathrm{ofFn}\,b) \le 2\,d_H(a, b)$. -/
theorem insdelDist_ofFn_le_two_mul_hammingDist {n : ℕ} (a b : Fin n → α) :
    insdelDist (_root_.List.ofFn a) (_root_.List.ofFn b) ≤ 2 * hammingDist a b := by
  rw [insdelDist_ofFn]
  have hsub := sub_hammingDist_le_lcsLength_ofFn a b
  have hle : hammingDist a b ≤ n := by
    simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := a) (y := b)
  omega

end TupleAndHammingBridges

section WordWitnesses

/-- Negative non-tautology witness over $\mathbb{N}$: the length-$1$ words $[0]$ and $[1]$ are
not connected by a single insertion-deletion step. -/
theorem not_singleInsdelStep_singleton_zero_one :
    ¬ SingleInsdelStep ([0] : _root_.List ℕ) [1] :=
  not_singleInsdelStep_of_length_eq rfl

/-- Positive non-vacuity witness over $\mathbb{N}$: $[0]$ transforms into $[1]$ in $2$
insertion-deletion steps (one deletion and one insertion). -/
theorem hasInsdelSeq_singleton_zero_one : HasInsdelSeq ([0] : _root_.List ℕ) [1] 2 :=
  HasInsdelSeq.step (.delete 0 []) (HasInsdelSeq.step (.insert 1 []) (.refl [1]))

/-- Positive evaluation witness over $\mathbb{N}$: $\mathrm{ID}([0], [1]) = 2$. -/
theorem insdelDist_singleton_zero_one : insdelDist ([0] : _root_.List ℕ) [1] = 2 := by
  rw [insdelDist_def, _root_.List.lcsLength_cons_cons]
  simp

/-- Strict separation witness over $\mathbb{N}$: $\mathrm{ED}([0], [1]) < \mathrm{ID}([0], [1])$. -/
theorem editDist_lt_insdelDist_singleton_zero_one :
    _root_.List.editDist ([0] : _root_.List ℕ) [1] < insdelDist ([0] : _root_.List ℕ) [1] := by
  have hed : _root_.List.editDist ([0] : _root_.List ℕ) [1] ≤ 1 :=
    _root_.List.singleEditStep_singleton_nat.editDist_le_one
  have hid : insdelDist ([0] : _root_.List ℕ) [1] = 2 := insdelDist_singleton_zero_one
  omega

end WordWitnesses

end List

/-! ### Insdel-correcting codes and LCS characterization -/

section InsdelCorrectingCodes

namespace Set

variable {n : ℕ} {α : Type*}

/-- A code $C \subseteq \alpha^n$ is *$t$-insdel-correcting* if no word $y \in \alpha^*$ can be
obtained from two distinct codewords $c, c' \in C$ by $t$ insertions/deletions. -/
@[expose] def IsInsdelCorrecting (C : _root_.Set (Fin n → α)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∀ y : _root_.List α,
    PaperLib.List.HasInsdelSeq (_root_.List.ofFn c) y t →
      PaperLib.List.HasInsdelSeq (_root_.List.ofFn c') y t → c = c'

/-- Defining formula for `PaperLib.Set.IsInsdelCorrecting`. -/
theorem isInsdelCorrecting_def (C : _root_.Set (Fin n → α)) (t : ℕ) :
    IsInsdelCorrecting C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, ∀ y : _root_.List α,
        PaperLib.List.HasInsdelSeq (_root_.List.ofFn c) y t →
          PaperLib.List.HasInsdelSeq (_root_.List.ofFn c') y t → c = c' :=
  Iff.rfl

/-- A code $C \subseteq \alpha^n$ is $t$-insdel-correcting if and only if no word $y \in \alpha^*$
is reachable from two distinct codewords in at most $t$ insdel steps each. -/
theorem isInsdelCorrecting_iff_le {C : _root_.Set (Fin n → α)} {t : ℕ} :
    IsInsdelCorrecting C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, ∀ y : _root_.List α, ∀ t₁ t₂ : ℕ, t₁ ≤ t → t₂ ≤ t →
        PaperLib.List.HasInsdelSeq (_root_.List.ofFn c) y t₁ →
          PaperLib.List.HasInsdelSeq (_root_.List.ofFn c') y t₂ → c = c' := by
  constructor
  · intro hC c hc c' hc' y t₁ t₂ ht₁ ht₂ h₁ h₂
    cases isEmpty_or_nonempty α with
    | inl _ =>
      cases n with
      | zero => exact Subsingleton.elim c c'
      | succ _ => exact isEmptyElim (c 0)
    | inr _ =>
      classical
      obtain ⟨y', hy'₁, hy'₂⟩ := (PaperLib.List.exists_hasInsdelSeq_same_iff_le
        (_root_.List.length_ofFn (f := c)) (_root_.List.length_ofFn (f := c'))).mpr
        ⟨y, t₁, t₂, ht₁, ht₂, h₁, h₂⟩
      exact hC c hc c' hc' y' hy'₁ hy'₂
  · exact fun hC c hc c' hc' y h₁ h₂ ↦ hC c hc c' hc' y t t le_rfl le_rfl h₁ h₂

/-- Monotonicity of insdel correction in the error radius $t$: if $t_1 \le t_2$ and $C$ is
$t_2$-insdel-correcting, then $C$ is $t_1$-insdel-correcting. -/
theorem IsInsdelCorrecting.mono {C : _root_.Set (Fin n → α)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : IsInsdelCorrecting C t₂) : IsInsdelCorrecting C t₁ :=
  fun c hc c' hc' y h₁ h₂ ↦ isInsdelCorrecting_iff_le.mp h c hc c' hc' y t₁ t₁ ht ht h₁ h₂

/-- Subcodes of $t$-insdel-correcting codes remain $t$-insdel-correcting. -/
theorem IsInsdelCorrecting.subset {C₁ C₂ : _root_.Set (Fin n → α)} {t : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsInsdelCorrecting C₂ t) : IsInsdelCorrecting C₁ t :=
  fun c hc c' hc' y h₁ h₂ ↦ h c (hsub hc) c' (hsub hc') y h₁ h₂

/-- Every code is $0$-insdel-correcting. -/
@[simp]
theorem isInsdelCorrecting_zero (C : _root_.Set (Fin n → α)) : IsInsdelCorrecting C 0 := by
  intro c _ c' _ y h₁ h₂
  rw [PaperLib.List.hasInsdelSeq_zero_iff] at h₁ h₂
  exact _root_.List.ofFn_inj.mp (h₁.trans h₂.symm)

/-- **LCS characterization of insdel-correcting codes**: a code $C \subseteq \alpha^n$ is
$t$-insdel-correcting if and only if $\mathrm{LCS}(c, c') + t + 1 \le n$ for all distinct
codewords $c, c' \in C$. -/
theorem isInsdelCorrecting_iff_lcsLength [DecidableEq α] {C : _root_.Set (Fin n → α)} {t : ℕ} :
    IsInsdelCorrecting C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        _root_.List.lcsLength (_root_.List.ofFn c) (_root_.List.ofFn c') + t + 1 ≤ n := by
  cases isEmpty_or_nonempty α with
  | inl _ =>
    exact ⟨fun _ c _ c' _ hne ↦ by
        cases n <;> [exact absurd (Subsingleton.elim c c') hne; exact isEmptyElim (c 0)],
      fun _ c _ c' _ _ _ _ ↦ by
        cases n <;> [exact Subsingleton.elim c c'; exact isEmptyElim (c 0)]⟩
  | inr _ =>
    constructor
    · intro hC c hc c' hc' hne_cc'
      by_contra hlt
      obtain ⟨y, h₁, h₂⟩ := (PaperLib.List.exists_hasInsdelSeq_same_iff_lcsLength (t := t)
        (_root_.List.length_ofFn (f := c)) (_root_.List.length_ofFn (f := c'))).mpr (by omega)
      exact hne_cc' (hC c hc c' hc' y h₁ h₂)
    · intro hC c hc c' hc' y h₁ h₂
      by_contra hne_cc'
      have hle := (PaperLib.List.exists_hasInsdelSeq_same_iff_lcsLength
        (_root_.List.length_ofFn (f := c)) (_root_.List.length_ofFn (f := c'))).mp ⟨y, h₁, h₂⟩
      have hlt := hC c hc c' hc' hne_cc'
      omega

end Set

end InsdelCorrectingCodes

/-! ### Helper embeddings for `List.ofFn` sublists and the half-Singleton bound -/

section HalfSingletonBound

private lemma ofFn_comp_orderEmbedding_sublist {α : Type*} {m n : ℕ}
    (x : Fin n → α) (f : Fin m ↪o Fin n) :
    _root_.List.ofFn (x ∘ f) <+ _root_.List.ofFn x :=
  PaperLib.List.ofFn_comp_sublist f f.strictMono x

private lemma exists_orderEmbedding_of_sublist_ofFn {α : Type*} {m n : ℕ}
    {w : _root_.List α} {x : Fin n → α} (hw : w <+ _root_.List.ofFn x) (hm : m ≤ w.length) :
    ∃ I : Fin m ↪o Fin n, ∀ r : Fin m, x (I r) = w[r.val] := by
  obtain ⟨e, he⟩ := _root_.List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  let I : Fin m ↪o Fin n :=
    (Fin.castLEOrderEmb hm).trans
      (e.trans (Fin.castOrderIso _root_.List.length_ofFn).toOrderEmbedding)
  refine ⟨I, fun r ↦ ?_⟩
  have hget := he (Fin.castLE hm r)
  rw [_root_.List.get_eq_getElem, _root_.List.get_eq_getElem, _root_.List.getElem_ofFn] at hget
  have hidx : I r = ⟨(e (Fin.castLE hm r)).val,
      Nat.lt_of_lt_of_eq (e (Fin.castLE hm r)).isLt _root_.List.length_ofFn⟩ :=
    Fin.ext rfl
  rw [hidx]
  exact hget.symm

namespace Coding
namespace LinearCode

open TauCeti

/-- **Half-Singleton bound** (Cheng–Guruswami–Haeupler–Li): let $C \le F^n$ be a linear
$t$-insdel-correcting code of dimension $k = \dim_F C \ge 1$ over an arbitrary field $F$. If
$1 \le t$ or $2 k - 1 \le n$, then $t + 2 k \le n + 1$. -/
theorem half_singleton_bound {F : Type*} [Field F] {n t : ℕ} (C : LinearCode F (Fin n))
    (hk : 1 ≤ Module.finrank F C)
    (hC : PaperLib.Set.IsInsdelCorrecting (C : _root_.Set (Fin n → F)) t)
    (ht : 1 ≤ t ∨ 2 * Module.finrank F C - 1 ≤ n) :
    t + 2 * Module.finrank F C ≤ n + 1 := by
  classical
  let k := Module.finrank F C
  have hkn : k ≤ n := by
    simpa only [k, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le C
  have hn1 : 1 ≤ n := hk.trans hkn
  by_contra hgt
  have _hgt' : n + 1 < t + 2 * k := by omega
  have ht1 : 1 ≤ t := by rcases ht with ht1 | hk_le <;> [exact ht1; omega]
  by_cases hk1 : k = 1
  · have hC_ne : C ≠ ⊥ := fun hbot ↦ by have hz : k = 0 := by { simp [k, hbot] }; omega
    obtain ⟨c', hc'C, hc'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    have hlcs :=
      (PaperLib.Set.isInsdelCorrecting_iff_lcsLength.mp hC) 0 C.zero_mem c' hc'C hc'0.symm
    omega
  · have hk2 : 2 ≤ k := by omega
    let m : ℕ := min (2 * k - 2) (n - 1)
    have hm_succ_le : m + 1 ≤ n := by omega
    have hm_add_two_le : m + 2 ≤ 2 * k := by omega
    have hn_le_m_add_t : n ≤ m + t := by omega
    let φ : (C × C) →ₗ[F] (Fin m → F) :=
      { toFun := fun p r ↦ p.1.val (Fin.castLE hm_succ_le r.castSucc) -
          p.2.val (Fin.castLE hm_succ_le r.succ)
        map_add' := fun p q ↦ by ext r; simp; ring
        map_smul' := fun a p ↦ by ext r; simp; ring }
    let W : Submodule F (C × C) := LinearMap.ker φ
    have hrank_prod : Module.finrank F (C × C) = 2 * k := by rw [Module.finrank_prod]; omega
    have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
    have hrank_range : Module.finrank F (LinearMap.range φ) ≤ m := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range φ)
    have hW_dim : 2 ≤ Module.finrank F W := by
      change 2 ≤ Module.finrank F (LinearMap.ker φ); omega
    by_cases hdiff : ∃ p ∈ W, p.1 ≠ p.2
    · obtain ⟨⟨c, c'⟩, hpW, hne⟩ := hdiff
      have hmatch : ∀ r : Fin m,
          c.val (Fin.castLE hm_succ_le r.castSucc) = c'.val (Fin.castLE hm_succ_le r.succ) :=
        fun r ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hpW) r)
      let f₁ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun r : Fin m ↦ Fin.castLE hm_succ_le r.castSucc)
        fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)
      let f₂ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun r : Fin m ↦ Fin.castLE hm_succ_le r.succ)
        fun _ _ h ↦ Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp h))
      let w : _root_.List F := _root_.List.ofFn (c.val ∘ f₁)
      have hw2_eq : w = _root_.List.ofFn (c'.val ∘ f₂) :=
        _root_.List.ext_getElem (by simp [w]) fun i hi₁ _ ↦ by
          rw [_root_.List.getElem_ofFn, _root_.List.getElem_ofFn]
          exact hmatch ⟨i, by simpa [w] using hi₁⟩
      have hw2 : w <+ _root_.List.ofFn c'.val := hw2_eq ▸ ofFn_comp_orderEmbedding_sublist c'.val f₂
      have hm_le : m ≤
          _root_.List.lcsLength (_root_.List.ofFn c.val) (_root_.List.ofFn c'.val) := by
        simpa [w] using _root_.List.length_le_lcsLength_of_sublist
          (ofFn_comp_orderEmbedding_sublist c.val f₁) hw2
      have hlcs := (PaperLib.Set.isInsdelCorrecting_iff_lcsLength.mp hC) c.val c.property c'.val
          c'.property
        (fun h ↦ hne (Subtype.ext h))
      omega
    · push Not at hdiff
      let π : W →ₗ[F] (Fin n → F) := C.subtype.comp ((LinearMap.fst F C C).domRestrict W)
      have hπ_inj : Function.Injective π := fun p q hpq ↦ by
        have h1 : p.val.1 = q.val.1 := Subtype.ext hpq
        exact Subtype.ext (Prod.ext h1 ((hdiff p.val p.property).symm.trans (h1.trans
            (hdiff q.val q.property))))
      let U : Submodule F (Fin n → F) := LinearMap.range π
      have hU_dim : 2 ≤ Module.finrank F U := by
        rw [LinearMap.finrank_range_of_inj hπ_inj]; exact hW_dim
      let ev₀ : U →ₗ[F] (Fin 1 → F) :=
        { toFun := fun u _ ↦ u.val ⟨0, hn1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hev_rn := LinearMap.finrank_range_add_finrank_ker ev₀
      have hev_range : Module.finrank F (LinearMap.range ev₀) ≤ 1 := by
        simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
          Submodule.finrank_le (LinearMap.range ev₀)
      have hker_ne : LinearMap.ker ev₀ ≠ ⊥ := fun hbot ↦ by
        have h0 : Module.finrank F (LinearMap.ker ev₀) = 0 := by { rw [hbot, finrank_bot] }
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      obtain ⟨p, hp⟩ := LinearMap.mem_range.mp u.property
      let c : C := p.val.1
      have hc_eq : c.val = u.val := hp
      have hx0 : (c.val : Fin n → F) ≠ 0 := fun h ↦ hu_ne (Subtype.ext (hc_eq.symm.trans h))
      have hcc_ker : (c, c) ∈ W :=
        (Prod.ext rfl ((hdiff p.val p.property).symm) : p.val = (c, c)) ▸ p.property
      have hmatch : ∀ r : Fin m,
          c.val (Fin.castLE hm_succ_le r.castSucc) = c.val (Fin.castLE hm_succ_le r.succ) :=
        fun r ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hcc_ker) r)
      have hzero_prefix : ∀ j : ℕ, ∀ hj : j < m + 1,
          c.val ⟨j, Nat.lt_of_lt_of_le hj hm_succ_le⟩ = 0 := fun j ↦ by
        induction j with
        | zero => intro _; rw [hc_eq]; exact congrFun (LinearMap.mem_ker.mp hu_ker) 0
        | succ j ih =>
          intro hj
          simpa [Fin.castLE, Fin.castSucc, Fin.succ] using
            (hmatch ⟨j, by omega⟩).symm.trans (ih (by omega))
      let f_emb : Fin (m + 1) ↪o Fin n := Fin.castLEOrderEmb hm_succ_le
      let w : _root_.List F := _root_.List.replicate (m + 1) (0 : F)
      have hw_eq_x : w = _root_.List.ofFn (c.val ∘ f_emb) :=
        _root_.List.ext_getElem (by simp [w]) fun i hi₁ _ ↦ by
          rw [_root_.List.getElem_replicate, _root_.List.getElem_ofFn]
          exact (hzero_prefix i (by simpa [w] using hi₁)).symm
      have hw_eq_zero : w = _root_.List.ofFn ((0 : Fin n → F) ∘ f_emb) :=
        _root_.List.ext_getElem (by simp [w]) fun i _ _ ↦ by
          rw [_root_.List.getElem_replicate, _root_.List.getElem_ofFn]; rfl
      have hm1_le := _root_.List.length_le_lcsLength_of_sublist
        (hw_eq_zero ▸ ofFn_comp_orderEmbedding_sublist (0 : Fin n → F) f_emb)
        (hw_eq_x ▸ ofFn_comp_orderEmbedding_sublist c.val f_emb)
      simp only [w, _root_.List.length_replicate] at hm1_le
      have hlcs :=
        (PaperLib.Set.isInsdelCorrecting_iff_lcsLength.mp hC) 0 C.zero_mem c.val c.property hx0.symm
      omega

/-- Subtracted form of the half-Singleton bound: when $2 \dim_F C - 1 \le n$ and $\dim_F C \ge 1$,
every linear $t$-insdel-correcting code $C \le F^n$ satisfies $t \le n - 2 \dim_F C + 1$. -/
theorem half_singleton_bound_sub {F : Type*} [Field F] {n t : ℕ} (C : LinearCode F (Fin n))
    (hk : 1 ≤ Module.finrank F C)
    (hC : PaperLib.Set.IsInsdelCorrecting (C : _root_.Set (Fin n → F)) t)
    (hkn : 2 * Module.finrank F C - 1 ≤ n) :
    t ≤ n - 2 * Module.finrank F C + 1 := by
  have hbound := half_singleton_bound C hk hC (Or.inr hkn)
  omega

end LinearCode
end Coding

end HalfSingletonBound

/-! ### Permutation-insdel robustness and Reed–Solomon translation invariance -/

section PermInsdelRobust

namespace Set

variable {n : ℕ} {α : Type*}

/-- A code $C \subseteq \alpha^n$ is *$t$-perm-insdel robust* if even after arbitrary coordinate
permutations $\pi, \pi' \in S_n$ applied to codewords $c, c' \in C$, no word $y \in \alpha^*$ is
reachable from both $c \circ \pi$ and $c' \circ \pi'$ in $t$ insdel steps unless $c = c'$. -/
@[expose] def IsPermInsdelRobust (C : _root_.Set (Fin n → α)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∀ π π' : Equiv.Perm (Fin n), ∀ y : _root_.List α,
    PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c ∘ π)) y t →
      PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c' ∘ π')) y t → c = c'

/-- Defining formula for `PaperLib.Set.IsPermInsdelRobust`. -/
theorem isPermInsdelRobust_def (C : _root_.Set (Fin n → α)) (t : ℕ) :
    IsPermInsdelRobust C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, ∀ π π' : Equiv.Perm (Fin n), ∀ y : _root_.List α,
        PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c ∘ π)) y t →
          PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c' ∘ π')) y t → c = c' :=
  Iff.rfl

/-- A code $C \subseteq \alpha^n$ is $t$-perm-insdel robust if and only if no word $y \in \alpha^*$
is reachable in at most $t$ insdel steps from permutations of two distinct codewords. -/
theorem isPermInsdelRobust_iff_le {C : _root_.Set (Fin n → α)} {t : ℕ} :
    IsPermInsdelRobust C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, ∀ π π' : Equiv.Perm (Fin n), ∀ y : _root_.List α, ∀ t₁ t₂ : ℕ,
        t₁ ≤ t → t₂ ≤ t → PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c ∘ π)) y t₁ →
          PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c' ∘ π')) y t₂ → c = c' := by
  constructor
  · intro hC c hc c' hc' π π' y t₁ t₂ ht₁ ht₂ h₁ h₂
    cases isEmpty_or_nonempty α with
    | inl _ =>
      cases n with | zero => exact Subsingleton.elim c c' | succ _ => exact isEmptyElim (c 0)
    | inr _ =>
      classical
      obtain ⟨y', hy'₁, hy'₂⟩ := (PaperLib.List.exists_hasInsdelSeq_same_iff_le
        (_root_.List.length_ofFn (f := c ∘ π)) (_root_.List.length_ofFn (f := c' ∘ π'))).mpr
        ⟨y, t₁, t₂, ht₁, ht₂, h₁, h₂⟩
      exact hC c hc c' hc' π π' y' hy'₁ hy'₂
  · exact fun hC c hc c' hc' π π' y h₁ h₂ ↦ hC c hc c' hc' π π' y t t le_rfl le_rfl h₁ h₂

/-- Monotonicity of permutation-insdel robustness in the error radius $t$. -/
theorem IsPermInsdelRobust.mono {C : _root_.Set (Fin n → α)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : IsPermInsdelRobust C t₂) : IsPermInsdelRobust C t₁ :=
  fun c hc c' hc' π π' y h₁ h₂ ↦
    isPermInsdelRobust_iff_le.mp h c hc c' hc' π π' y t₁ t₁ ht ht h₁ h₂

/-- Subcodes of $t$-perm-insdel robust codes remain $t$-perm-insdel robust. -/
theorem IsPermInsdelRobust.subset {C₁ C₂ : _root_.Set (Fin n → α)} {t : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsPermInsdelRobust C₂ t) : IsPermInsdelRobust C₁ t :=
  fun c hc c' hc' π π' y h₁ h₂ ↦ h c (hsub hc) c' (hsub hc') π π' y h₁ h₂

/-- Every $t$-perm-insdel robust code is in particular $t$-insdel-correcting. -/
theorem IsPermInsdelRobust.isInsdelCorrecting {C : _root_.Set (Fin n → α)} {t : ℕ}
    (h : IsPermInsdelRobust C t) : IsInsdelCorrecting C t :=
  fun c hc c' hc' y h₁ h₂ ↦ h c hc c' hc' 1 1 y h₁ h₂

private lemma exists_perm_comp_castLE {m n : ℕ} (hmn : m ≤ n) {I : Fin m → Fin n}
    (hI : Function.Injective I) :
    ∃ π : Equiv.Perm (Fin n), ∀ r : Fin m, π (Fin.castLE hmn r) = I r := by
  classical
  let s : Finset (Fin n) := Finset.univ.image I
  have hs : s.card = m := (Finset.card_image_of_injective _ hI).trans (Finset.card_fin m)
  let e₁ : Fin m ≃ {x : Fin n // x ∈ s} := Equiv.ofBijective
    (fun r ↦ ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩)
    ⟨fun _ _ h ↦ hI (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hy; ⟨r, Subtype.ext hr⟩⟩
  have hsc : Fintype.card {x : Fin n // ¬ x ∈ s} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hs]
  let p₁ := (finCongr (Nat.add_sub_of_le hmn)).symm
  let p₂ := finSumFinEquiv (m := m) (n := n - m) |>.symm
  let p₃ := Equiv.sumCongr e₁ (Fintype.equivFinOfCardEq hsc).symm
  let p₄ := Equiv.sumCompl (fun x : Fin n ↦ x ∈ s)
  refine ⟨p₁.trans (p₂.trans (p₃.trans p₄)), fun r ↦ ?_⟩
  have hin : p₂ (p₁ (Fin.castLE hmn r)) = Sum.inl r := by
    apply p₂.symm.injective; simp only [p₂]; ext; simp [p₁, finSumFinEquiv_apply_left]
  simp only [Equiv.trans_apply, hin, p₃, Equiv.sumCongr_apply, Sum.map_inl, p₄,
    Equiv.sumCompl_apply_inl]; rfl

private lemma hasInsdelSeq_ofFn_comp {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    {x : Fin n → α} {I : Fin m → Fin n} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ r : Fin m, π (Fin.castLE hmn r) = I r) :
    PaperLib.List.HasInsdelSeq (_root_.List.ofFn (x ∘ π)) (_root_.List.ofFn (x ∘ I)) (n - m) := by
  let f : Fin m ↪o Fin n := Fin.castLEOrderEmb hmn
  have hy_eq : _root_.List.ofFn (x ∘ I) = _root_.List.ofFn ((x ∘ π) ∘ f) :=
    _root_.List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      rw [_root_.List.getElem_ofFn, _root_.List.getElem_ofFn]
      exact (congrArg x (hπ ⟨i, by simpa using hi₁⟩)).symm
  have h := PaperLib.List.HasInsdelSeq.of_sublist
    (hy_eq ▸ ofFn_comp_orderEmbedding_sublist (x ∘ π) f)
  rwa [_root_.List.length_ofFn, _root_.List.length_ofFn] at h

/-- **Subsequence characterization of permutation-insdel robustness**: a code $C \subseteq \alpha^n$
is $t$-perm-insdel robust if and only if no two distinct codewords $c \ne c'$ in $C$ agree along
injective $(n - t)$-coordinate selections $I, J : \mathrm{Fin}\,(n - t) \to \mathrm{Fin}\,n$. -/
theorem isPermInsdelRobust_iff_subseq_ne {C : _root_.Set (Fin n → α)} {t : ℕ} :
    IsPermInsdelRobust C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ I J : Fin (n - t) → Fin n,
        Function.Injective I → Function.Injective J → c ∘ I ≠ c' ∘ J := by
  constructor
  · intro hC c hc c' hc' hne I J hI hJ heq
    cases le_or_gt n t with
    | inl hnt =>
      cases isEmpty_or_nonempty α with
      | inl _ =>
        cases n with | zero => exact hne (Subsingleton.elim _ _) | succ _ => exact isEmptyElim (c 0)
      | inr _ =>
        classical
        obtain ⟨y, h₁, h₂⟩ := (PaperLib.List.exists_hasInsdelSeq_same_iff_lcsLength (t := t)
          (_root_.List.length_ofFn (f := c)) (_root_.List.length_ofFn (f := c'))).mpr (by omega)
        exact hne (hC c hc c' hc' 1 1 y (by simpa using h₁) (by simpa using h₂))
    | inr htn =>
      have hm_le : n - t ≤ n := Nat.sub_le n t
      obtain ⟨π, hπ⟩ := exists_perm_comp_castLE hm_le hI
      obtain ⟨π', hπ'⟩ := exists_perm_comp_castLE hm_le hJ
      have hseq1 : PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c ∘ π))
          (_root_.List.ofFn (c ∘ I)) t := by
        simpa [Nat.sub_sub_self htn.le] using hasInsdelSeq_ofFn_comp hm_le hπ
      have hseq2 : PaperLib.List.HasInsdelSeq (_root_.List.ofFn (c' ∘ π'))
          (_root_.List.ofFn (c ∘ I)) t := by
        rw [congrArg _root_.List.ofFn heq]
        simpa [Nat.sub_sub_self htn.le] using hasInsdelSeq_ofFn_comp hm_le hπ'
      exact hne (hC c hc c' hc' π π' (_root_.List.ofFn (c ∘ I)) hseq1 hseq2)
  · intro hsub c hc c' hc' π π' y h₁ h₂
    by_contra hne
    cases n with
    | zero => exact hne (Subsingleton.elim c c')
    | succ m =>
      have hne_α : Nonempty α := ⟨c 0⟩
      classical
      have hle := (PaperLib.List.exists_hasInsdelSeq_same_iff_lcsLength
        (_root_.List.length_ofFn (f := c ∘ π))
        (_root_.List.length_ofFn (f := c' ∘ π'))).mp ⟨y, h₁, h₂⟩
      obtain ⟨w, hw1, hw2, hlen⟩ := _root_.List.exists_sublist_length_eq_lcsLength
        (_root_.List.ofFn (c ∘ π)) (_root_.List.ofFn (c' ∘ π'))
      obtain ⟨I₀, hI₀⟩ := exists_orderEmbedding_of_sublist_ofFn hw1 (m := m + 1 - t) (by omega)
      obtain ⟨J₀, hJ₀⟩ := exists_orderEmbedding_of_sublist_ofFn hw2 (m := m + 1 - t) (by omega)
      refine hsub c hc c' hc' hne (π ∘ I₀) (π' ∘ J₀)
        (π.injective.comp I₀.injective) (π'.injective.comp J₀.injective) ?_
      ext r
      exact (hI₀ r).trans (hJ₀ r).symm

end Set

end PermInsdelRobust

/-! ### Repetition and Reed–Solomon translation invariance -/

section ReedSolomonTranslation

open Polynomial TauCeti

namespace Coding

/-- The degree-$< 1$ Reed–Solomon code `reedSolomonCode α 1` coincides with the repetition code
`repetitionCode F ι` for every evaluation map `α : ι → F`. -/
theorem reedSolomonCode_one_eq_repetitionCode {F ι : Type*} [Field F] (α : ι → F) :
    reedSolomonCode α 1 = repetitionCode F ι := by
  ext x
  rw [mem_reedSolomonCode, mem_repetitionCode]
  constructor
  · rintro ⟨f, hf, hfx⟩
    rw [Polynomial.mem_degreeLT] at hf
    by_cases hf0 : f = 0
    · exact ⟨0, funext fun i ↦ by simpa [hf0] using hfx i⟩
    · have hnat : f.natDegree < 1 := by
        simpa using (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
      have hdeg0 : f.natDegree = 0 := by omega
      refine ⟨f.coeff 0, funext fun i ↦ ?_⟩
      rw [← hfx i, Polynomial.eq_C_of_natDegree_eq_zero hdeg0]; simp
  · rintro ⟨a, rfl⟩
    exact ⟨Polynomial.C a, Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_C_le.trans_lt (by norm_num)), fun _ ↦ by simp⟩

/-- Every repetition code `repetitionCode F (Fin n)` of length $n \ge 1$ over a field $F$ is
$(n - 1)$-perm-insdel robust. -/
theorem isPermInsdelRobust_repetitionCode {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Set.IsPermInsdelRobust
      (repetitionCode F (Fin n) : _root_.Set (Fin n → F)) (n - 1) := by
  rw [PaperLib.Set.isPermInsdelRobust_iff_subseq_ne]
  intro c hc c' hc' hne I J _ _ heq
  obtain ⟨a, rfl⟩ := (mem_repetitionCode F (Fin n)).mp hc
  obtain ⟨b, rfl⟩ := (mem_repetitionCode F (Fin n)).mp hc'
  have hab : a = b := congrFun heq ⟨0, by omega⟩
  exact hne (hab ▸ rfl)

/-- Over a field $F$, the repetition code `repetitionCode F (Fin n)` ($n \ge 1$) is
$t$-perm-insdel robust if and only if $t < n$. -/
theorem isPermInsdelRobust_repetitionCode_iff {F : Type*} [Field F] {n t : ℕ} (hn : 1 ≤ n) :
    PaperLib.Set.IsPermInsdelRobust (repetitionCode F (Fin n) : _root_.Set (Fin n → F)) t ↔
      t < n := by
  refine ⟨fun h ↦ by_contra fun hge ↦ ?_,
    fun htn ↦ (isPermInsdelRobust_repetitionCode hn).mono (by omega)⟩
  have _hnt : n ≤ t := Nat.le_of_not_lt hge
  let I₀ : Fin (n - t) → Fin n := fun r ↦ absurd r.isLt (by omega)
  exact (PaperLib.Set.isPermInsdelRobust_iff_subseq_ne.mp h) (Function.const _ 0)
    ((mem_repetitionCode F (Fin n)).mpr ⟨0, rfl⟩) (Function.const _ 1)
    ((mem_repetitionCode F (Fin n)).mpr ⟨1, rfl⟩)
    (fun heq ↦ zero_ne_one (congrFun heq ⟨0, hn⟩)) I₀ I₀
    (fun r ↦ absurd r.isLt (by omega)) (fun r ↦ absurd r.isLt (by omega))
    (funext fun r ↦ absurd r.isLt (by omega))

private lemma reedSolomonCode_add_const_le {F ι : Type*} [Field F] (α : ι → F) (c : F) (k : ℕ) :
    reedSolomonCode (fun i ↦ α i + c) k ≤ reedSolomonCode α k := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_reedSolomonCode.mp hx
  refine mem_reedSolomonCode.mpr ⟨f.comp (Polynomial.X + Polynomial.C c), ?_, fun i ↦ by
    simpa [Polynomial.eval_comp] using hfx i⟩
  rw [Polynomial.mem_degreeLT] at hf ⊢
  by_cases hf0 : f = 0
  · simp [hf0] at hf ⊢
  · have hnat : (f.comp (Polynomial.X + Polynomial.C c)).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hne0 : f.comp (Polynomial.X + Polynomial.C c) ≠ 0 := fun hzero ↦ hf0 <| calc
      f = f.comp ((Polynomial.X + Polynomial.C c).comp (Polynomial.X - Polynomial.C c)) := by
            simp [Polynomial.add_comp]
      _ = (f.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X - Polynomial.C c) := by
            rw [Polynomial.comp_assoc]
      _ = 0 := by simp [hzero]
    rw [Polynomial.degree_eq_natDegree hne0, hnat]
    exact (Polynomial.degree_eq_natDegree hf0) ▸ hf

/-- **Translation invariance of Reed–Solomon codes**: shifting every evaluation point by a
constant $c \in F$ leaves the Reed–Solomon evaluation code unchanged. -/
theorem reedSolomonCode_add_const {F ι : Type*} [Field F] (α : ι → F) (c : F) (k : ℕ) :
    reedSolomonCode (fun i ↦ α i + c) k = reedSolomonCode α k := by
  refine le_antisymm (reedSolomonCode_add_const_le α c k) ?_
  have hback : (fun i ↦ (α i + c) + (-c)) = α := by ext i; ring
  simpa only [hback] using reedSolomonCode_add_const_le (fun i ↦ α i + c) (-c) k

/-- Shifting all evaluation points by a constant $c \in F$ preserves permutation-insdel robustness
of a Reed–Solomon code. -/
theorem isPermInsdelRobust_reedSolomonCode_add_const {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (c : F) (k t : ℕ) :
    PaperLib.Set.IsPermInsdelRobust
        (reedSolomonCode (fun i ↦ α i + c) k : _root_.Set (Fin n → F)) t ↔
      PaperLib.Set.IsPermInsdelRobust (reedSolomonCode α k : _root_.Set (Fin n → F)) t := by
  rw [reedSolomonCode_add_const α c k]

/-- Whenever $n < |F|$, any $t$-perm-insdel robust Reed–Solomon code on an injective evaluation
locus $\alpha : \mathrm{Fin}\,n \to F$ admits a shifted injective evaluation locus $\beta$ with all
coordinates nonzero defining the same code and preserving $t$-perm-insdel robustness. -/
theorem exists_nonzero_eval_of_isPermInsdelRobust_reedSolomonCode
    {F : Type*} [Field F] [Fintype F] {n k t : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hn : n < Fintype.card F)
    (hrob : PaperLib.Set.IsPermInsdelRobust (reedSolomonCode α k : _root_.Set (Fin n → F)) t) :
    ∃ β : Fin n → F, Function.Injective β ∧ (∀ i, β i ≠ 0) ∧
      reedSolomonCode β k = reedSolomonCode α k ∧
      PaperLib.Set.IsPermInsdelRobust (reedSolomonCode β k : _root_.Set (Fin n → F)) t := by
  classical
  let bad : Finset F := Finset.univ.image fun i ↦ -α i
  have hbad_card : bad.card < (Finset.univ : Finset F).card := by
    calc bad.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
      _ < Fintype.card F := hn
      _ = (Finset.univ : Finset F).card := (Finset.card_univ).symm
  obtain ⟨c, _, hc_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨fun i ↦ α i + c, fun _ _ h ↦ hα (add_right_cancel h), fun i h0 ↦ hc_not_bad
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (eq_neg_of_add_eq_zero_right h0).symm⟩),
    reedSolomonCode_add_const α c k,
    (isPermInsdelRobust_reedSolomonCode_add_const α c k t).mpr hrob⟩

end Coding

end ReedSolomonTranslation

/-! ### Concrete positive, negative, and sharpness witnesses over `ZMod 5` -/

section ConcreteWitnesses

open TauCeti

namespace Coding

local instance instFactPrimeFiveInsdel : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma injective_fin_zmodFive {n : ℕ} (hn : n ≤ 5) :
    Function.Injective (fun i : Fin n ↦ (i.val : ZMod 5)) := by
  intro i j hij; apply Fin.ext
  have hi := Nat.lt_of_lt_of_le i.isLt hn; have hj := Nat.lt_of_lt_of_le j.isLt hn
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val hij

/-- Positive witness: the $[3, 1]_5$ Reed–Solomon repetition code over $\mathbb{F}_5$ is
$2$-perm-insdel robust. -/
theorem isPermInsdelRobust_reedSolomonCode_zmod_five :
    PaperLib.Set.IsPermInsdelRobust
      (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1 : _root_.Set (Fin 3 → ZMod 5)) 2 := by
  rw [reedSolomonCode_one_eq_repetitionCode]; exact isPermInsdelRobust_repetitionCode (by omega)

/-- Positive witness: the $[3, 1]_5$ Reed–Solomon repetition code over $\mathbb{F}_5$ is
$2$-insdel-correcting. -/
theorem isInsdelCorrecting_reedSolomonCode_zmod_five :
    PaperLib.Set.IsInsdelCorrecting
      (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1 : _root_.Set (Fin 3 → ZMod 5)) 2 :=
  isPermInsdelRobust_reedSolomonCode_zmod_five.isInsdelCorrecting

/-- Sharpness of the half-Singleton bound: the $[3, 1]_5$ Reed–Solomon code attains exact
equality $t + 2 k = n + 1$ at $t = 2$, $k = 1$, $n = 3$. -/
theorem half_singleton_eq_reedSolomonCode_zmod_five :
    2 + 2 * Module.finrank (ZMod 5)
      (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1) = 3 + 1 := by
  rw [finrank_reedSolomonCode (injective_fin_zmodFive (n := 3) (by omega)) (by simp)]

/-- Positive witness for shifted nonzero evaluation points: $i \mapsto i \bmod 5$ on
$\mathrm{Fin}\,3$ admits a shifted injective locus over $\mathbb{F}_5$ with all coordinates
nonzero while preserving $2$-perm-insdel robustness. -/
theorem exists_nonzero_eval_reedSolomonCode_zmod_five :
    ∃ β : Fin 3 → ZMod 5, Function.Injective β ∧ (∀ i, β i ≠ 0) ∧
      reedSolomonCode β 1 = reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1 ∧
      PaperLib.Set.IsPermInsdelRobust (reedSolomonCode β 1 : _root_.Set (Fin 3 → ZMod 5)) 2 :=
  exists_nonzero_eval_of_isPermInsdelRobust_reedSolomonCode
    (injective_fin_zmodFive (n := 3) (by omega)) (by simp)
    isPermInsdelRobust_reedSolomonCode_zmod_five

/-- Negative witness: the $[3, 2]_5$ Reed–Solomon code over $\mathbb{F}_5$ cannot correct $1$
insertion/deletion, since $1 + 2 \cdot 2 > 3 + 1$ violates the half-Singleton bound. -/
theorem not_isInsdelCorrecting_reedSolomonCode_zmod_five :
    ¬ PaperLib.Set.IsInsdelCorrecting
        (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 2 :
          _root_.Set (Fin 3 → ZMod 5)) 1 := by
  intro hC
  have hdim := finrank_reedSolomonCode (F := ZMod 5) (α := fun i : Fin 3 ↦ (i.val : ZMod 5))
    (injective_fin_zmodFive (n := 3) (by omega)) (k := 2) (by simp)
  have hb := LinearCode.half_singleton_bound
    (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 2) (by omega) hC (Or.inl le_rfl)
  omega

/-- Negative witness: the $[3, 2]_5$ Reed–Solomon code over $\mathbb{F}_5$ is not
$1$-perm-insdel robust. -/
theorem not_isPermInsdelRobust_reedSolomonCode_zmod_five :
    ¬ PaperLib.Set.IsPermInsdelRobust
        (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 2 :
          _root_.Set (Fin 3 → ZMod 5)) 1 :=
  fun h ↦ not_isInsdelCorrecting_reedSolomonCode_zmod_five h.isInsdelCorrecting

/-- Negative witness: the $[3, 1]_5$ Reed–Solomon repetition code over $\mathbb{F}_5$ cannot
correct $3$ insertions/deletions. -/
theorem not_isInsdelCorrecting_repetition_zmod_five :
    ¬ PaperLib.Set.IsInsdelCorrecting
        (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1 :
          _root_.Set (Fin 3 → ZMod 5)) 3 := by
  intro hC
  have hdim := finrank_reedSolomonCode (F := ZMod 5) (α := fun i : Fin 3 ↦ (i.val : ZMod 5))
    (injective_fin_zmodFive (n := 3) (by omega)) (k := 1) (by simp)
  have hb := LinearCode.half_singleton_bound
    (reedSolomonCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1) (by omega) hC (Or.inl (by omega))
  omega

/-- Hypothesis-sharpness witness: the full $[2, 2]_5$ Reed–Solomon code is $0$-insdel-correcting
with $0 + 2 \cdot 2 > 2 + 1$, showing that the side condition $1 \le t \lor 2 k - 1 \le n$ in
`PaperLib.Coding.LinearCode.half_singleton_bound` cannot be dropped. -/
theorem isInsdelCorrecting_zero_reedSolomonCode_zmod_five_two :
    PaperLib.Set.IsInsdelCorrecting
        (reedSolomonCode (fun i : Fin 2 ↦ (i.val : ZMod 5)) 2 : _root_.Set (Fin 2 → ZMod 5)) 0 ∧
      2 + 1 < 0 + 2 * Module.finrank (ZMod 5)
        (reedSolomonCode (fun i : Fin 2 ↦ (i.val : ZMod 5)) 2) := by
  refine ⟨PaperLib.Set.isInsdelCorrecting_zero _, ?_⟩
  rw [finrank_reedSolomonCode (injective_fin_zmodFive (n := 2) (by omega)) (by simp)]
  omega

end Coding

end ConcreteWitnesses

end PaperLib
