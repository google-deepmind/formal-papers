module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.SubwordPoset
public import PaperLib.Computability.Automata.PiecewiseExcluding
public import Mathlib.Data.List.Count

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Coefficients of Words, $k$-Binomial Equivalence, and $k$-Binomial Complexity

This module develops the scattered-subword binomial coefficient $\binom{u}{v}$ of finite words
$u, v \in \alpha^*$, the $k$-binomial equivalence relation $u \sim_k v$ (bridging abelian
equivalence at $k = 1$ and word equality at $k = \infty$), the $k$-binomial complexity function
$b_{\mathbf{w}, k}(n)$ of a one-sided infinite word $\mathbf{w} : \mathbb{N} \to \alpha$, and the
fundamental identities of Rigo and Salimov (2015).

## Main declarations

- `List.wordBinom`: scattered-subword binomial coefficient $\binom{u}{v}$ defined recursively by
  $\binom{u}{\varepsilon} = 1$, $\binom{\varepsilon}{a v} = 0$, and
  $\binom{a u}{b v} = \binom{u}{b v} + \delta_{a,b} \binom{u}{v}$.
- `List.wordBinom_eq_card_subwordEmbedding`: equivalence with the cardinality of
  `SubwordEmbedding (toSubword v) (toSubword u)`, showing $\binom{u}{v}$ counts strictly increasing
  index embeddings matching $v$ inside $u$.
- `List.wordBinom_cons_cons`, `List.wordBinom_concat_concat`, `List.wordBinom_append`,
  `List.wordBinom_singleton`, `List.wordBinom_pair_self`, `List.wordBinom_pair_append`,
  `List.wordBinom_eq_zero_of_lt`: Pascal recurrences, Vandermonde concatenation convolution,
  single-letter count identity, and pair formulas.
- `List.BinomialEquiv`, `List.binomialEquivSetoid`: $k$-binomial equivalence $u \sim_k v$
  ($\binom{u}{x} = \binom{v}{x}$ for all $x$ with $|x| \le k$), equivalence relation, length
  preservation, abelian equivalence characterization at $k = 1$, monotonicity in $k$, and
  concatenation congruence / cancellation (`binomialEquiv_append_right_iff`,
  `binomialEquiv_append_left_iff`, `not_binomialEquiv_append_of_lt`).
- `List.parikhVector`: Parikh vector $\Psi(u) : \alpha \to \mathbb{N}$ given by letter counts
  (`List.countVec`), with `binomialEquiv_one_iff_parikhVector_eq`.
- `List.extendedParikhVector`: extended Parikh vector $\Psi_k(u)$ assigning $\binom{u}{x}$ to every
  word $x$ of length at most $k$, with `binomialEquiv_iff_extendedParikhVector_eq`.
- `InfiniteWord.binomialComplexity`: $k$-binomial complexity
  $b_{\mathbf{w}, k}(n) = \#(\mathcal{F}_{\mathbf{w}}(n) / {\sim_k}) = \#\{\Psi_k(u)\}$.

## References

* Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen, Wen Wu, *On the 2-binomial complexity of the generalized
  Thue-Morse words*, arXiv:2112.05347 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace List

section WordBinom

variable {α : Type*} [DecidableEq α]

/-- The scattered-subword binomial coefficient $\binom{u}{v}$ counting occurrences of $v$ as a
(not necessarily contiguous) subsequence of $u$. -/
def wordBinom : List α → List α → ℕ
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: u, b :: v => wordBinom u (b :: v) + if a = b then wordBinom u v else 0

/-- Definitional unfolding of `List.wordBinom`. -/
theorem wordBinom_def (u v : List α) :
    wordBinom u v = match u, v with
      | _, [] => 1
      | [], _ :: _ => 0
      | a :: u', b :: v' => wordBinom u' (b :: v') + if a = b then wordBinom u' v' else 0 := by
  cases u <;> cases v <;> rfl

@[simp, grind =]
theorem wordBinom_nil_right (u : List α) : wordBinom u [] = 1 := by
  cases u <;> rfl

@[simp, grind =]
theorem wordBinom_nil_cons (b : α) (v : List α) : wordBinom [] (b :: v) = 0 := by rfl

/-- Left Pascal recurrence for binomial coefficients of words:
$\binom{au}{bv} = \binom{u}{bv} + \delta_{a,b}\binom{u}{v}$. -/
@[simp, grind =]
theorem wordBinom_cons_cons (a b : α) (u v : List α) :
    wordBinom (a :: u) (b :: v) = wordBinom u (b :: v) + if a = b then wordBinom u v else 0 := by
  rfl

/-- If $|u| < |v|$, then $\binom{u}{v} = 0$. -/
theorem wordBinom_eq_zero_of_lt {u v : List α} (h : u.length < v.length) : wordBinom u v = 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp at h
    | cons b v' => rfl
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v' =>
      simp only [List.length_cons] at h
      have h1 : u.length < (b :: v').length := by simp only [List.length_cons]; omega
      have h2 : u.length < v'.length := by omega
      rw [wordBinom_cons_cons, ih h1, zero_add]
      split_ifs
      · exact ih h2
      · rfl

/-- Every word has $\binom{u}{u} = 1$. -/
@[simp, grind =]
theorem wordBinom_self (u : List α) : wordBinom u u = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [wordBinom_cons_cons, ite_eq_left rfl,
      wordBinom_eq_zero_of_lt (Nat.lt_succ_self _), zero_add, ih]

/-- For equal lengths $|u| = |v|$, $\binom{u}{v} = 1$ if $u = v$ and $0$ otherwise. -/
theorem wordBinom_eq_of_length_eq {u v : List α} (h : u.length = v.length) :
    wordBinom u v = if u = v then 1 else 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hlt : u.length < (b :: v).length := by simp only [List.length_cons]; omega
      rw [wordBinom_cons_cons, wordBinom_eq_zero_of_lt hlt, zero_add]
      split_ifs with hab heq heq
      · subst hab; rw [ih h, ite_eq_left (List.cons.inj heq).2]
      · subst hab; rw [ih h, ite_eq_right fun huv ↦ heq (congrArg (a :: ·) huv)]
      · exact absurd (List.cons.inj heq).1 hab
      · rfl

/-- Single-letter binomial coefficient equals letter multiplicity: $\binom{u}{[a]} = |u|_a$. -/
@[simp, grind =]
theorem wordBinom_singleton (u : List α) (a : α) : wordBinom u [a] = u.count a := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [wordBinom_cons_cons, wordBinom_nil_right, ih, List.count_cons]
    by_cases h : b = a
    · subst h; simp
    · simp [h]

/-- Vandermonde concatenation convolution for binomial coefficients of words:
$\binom{sw}{t} = \sum_{j = 0}^{|t|} \binom{s}{t_{< j}} \binom{w}{t_{\ge j}}$. -/
theorem wordBinom_append (s w t : List α) :
    wordBinom (s ++ w) t =
      ∑ j ∈ Finset.range (t.length + 1), wordBinom s (t.take j) * wordBinom w (t.drop j) := by
  induction s generalizing t with
  | nil =>
    simp only [List.nil_append]
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range t.length,
        wordBinom ([] : List α) (t.take (k + 1)) * wordBinom w (t.drop (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne : t.take (k + 1) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      cases htk : t.take (k + 1) with
      | nil => exact absurd htk hne
      | cons _ _ => simp
    rw [hrest, zero_add]
    simp
  | cons a s ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.cons_append, wordBinom_cons_cons, ih (b :: t'), ih t']
      have hsplit : ∑ j ∈ Finset.range ((b :: t').length + 1),
          wordBinom (a :: s) ((b :: t').take j) * wordBinom w ((b :: t').drop j) =
        wordBinom w (b :: t') +
        ∑ k ∈ Finset.range (t'.length + 1),
          wordBinom (a :: s) (b :: t'.take k) * wordBinom w (t'.drop k) := by
        rw [List.length_cons, Finset.sum_range_succ', add_comm]
        simp only [List.take_zero, wordBinom_nil_right, one_mul, List.drop_zero,
          List.take_succ_cons, List.drop_succ_cons]
      rw [hsplit]
      have h1 : ∑ j ∈ Finset.range ((b :: t').length + 1),
          wordBinom s ((b :: t').take j) * wordBinom w ((b :: t').drop j) =
        wordBinom w (b :: t') +
        ∑ k ∈ Finset.range (t'.length + 1),
          wordBinom s (b :: t'.take k) * wordBinom w (t'.drop k) := by
        rw [List.length_cons, Finset.sum_range_succ', add_comm]
        simp only [List.take_zero, wordBinom_nil_right, one_mul, List.drop_zero,
          List.take_succ_cons, List.drop_succ_cons]
      rw [h1]
      split_ifs with hab
      · rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [wordBinom_cons_cons, ite_eq_left hab, add_mul]
      · rw [add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [wordBinom_cons_cons, ite_eq_right hab, add_zero]

/-- Right Pascal recurrence for binomial coefficients of words:
$\binom{ua}{va'} = \binom{u}{va'} + \delta_{a,a'}\binom{u}{v}$. -/
theorem wordBinom_concat_concat (u v : List α) (a b : α) :
    wordBinom (u ++ [a]) (v ++ [b]) =
      wordBinom u (v ++ [b]) + if a = b then wordBinom u v else 0 := by
  rw [wordBinom_append]
  have hlen : (v ++ [b]).length = v.length + 1 := by simp
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range v.length,
      wordBinom u ((v ++ [b]).take j) * wordBinom [a] ((v ++ [b]).drop j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hlt : ([a] : List α).length < ((v ++ [b]).drop j).length := by
      simp only [List.length_singleton, List.length_drop, List.length_append]
      omega
    rw [wordBinom_eq_zero_of_lt hlt, mul_zero]
  rw [hzero, zero_add]
  have h1 : (v ++ [b]).take v.length = v := by simp
  have h2 : (v ++ [b]).drop v.length = [b] := by simp
  have h3 : (v ++ [b]).take (v.length + 1) = v ++ [b] := by
    rw [List.take_of_length_le]; simp
  have h4 : (v ++ [b]).drop (v.length + 1) = [] := by
    rw [List.drop_of_length_le]; simp
  rw [h1, h2, h3, h4, wordBinom_nil_right, mul_one, add_comm]
  congr 1
  rw [wordBinom_singleton, List.count_singleton]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, beq_false_of_ne hab]

/-- Length-$2$ binomial coefficient on a concatenation:
$\binom{sw}{[c, d]} = \binom{s}{[c, d]} + |s|_c |w|_d + \binom{w}{[c, d]}$. -/
theorem wordBinom_pair_append (s w : List α) (c d : α) :
    wordBinom (s ++ w) [c, d] =
      wordBinom s [c, d] + s.count c * w.count d + wordBinom w [c, d] := by
  rw [wordBinom_append]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, List.take_zero, List.drop_zero, wordBinom_nil_right, one_mul,
    List.take_succ_cons, List.drop_succ_cons, wordBinom_singleton, mul_one]
  ring

/-- Equal-letter length-$2$ binomial coefficient: $\binom{u}{[a, a]} = \binom{|u|_a}{2}$. -/
theorem wordBinom_pair_self (u : List α) (a : α) :
    wordBinom u [a, a] = (u.count a).choose 2 := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [wordBinom_cons_cons, ih, wordBinom_singleton, List.count_cons]
    by_cases h : b = a
    · subst h
      simp only [ite_true, beq_self_eq_true, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · simp [h]

/-- Sum of complementary length-$2$ binomial coefficients for distinct letters $c \ne d$:
$\binom{u}{[c, d]} + \binom{u}{[d, c]} = |u|_c |u|_d$. -/
theorem wordBinom_pair_add_swap (u : List α) {c d : α} (hcd : c ≠ d) :
    wordBinom u [c, d] + wordBinom u [d, c] = u.count c * u.count d := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [wordBinom_cons_cons, wordBinom_singleton, List.count_cons]
    by_cases hac : a = c
    · subst hac
      simp only [ite_true, add_zero, beq_self_eq_true, beq_iff_eq, hcd, ite_false]
      linarith
    · by_cases had : a = d
      · subst had
        simp only [ite_true, add_zero, beq_self_eq_true, beq_iff_eq, hac, ite_false]
        linarith
      · simp only [add_zero, beq_iff_eq, hac, had, ite_false]
        exact ih

private def extractList (u : List α) (S : Finset (Fin u.length)) : List α :=
  ((List.finRange u.length).filter (· ∈ S)).map fun j ↦ u[j]

omit [DecidableEq α] in
private theorem extractList_eq_ofSubword_extract (u : List α)
    (S : Finset (Fin (toSubword u).length)) :
    extractList u S = ((toSubword u).extract S).ofSubword := by
  rw [Subword.extract_eq_filter_finRange, Subword.ofSubword_toSubword]
  rfl

private theorem wordBinom_eq_card_extractList (u v : List α) :
    wordBinom u v =
      (Finset.univ.filter fun S : Finset (Fin u.length) ↦ extractList u S = v).card := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      rw [wordBinom_nil_right]
      have hfilt : (Finset.univ.filter fun S : Finset (Fin ([] : List α).length) ↦
          extractList [] S = []) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl; rfl
      rw [hfilt, Finset.card_singleton]
    | cons b v =>
      rw [wordBinom_nil_cons]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ heq
      have hnil : extractList ([] : List α) S = [] := rfl
      rw [hnil] at heq
      exact List.cons_ne_nil b v heq.symm
  | cons a u ih =>
    let emb : Fin u.length ↪ Fin (a :: u).length := Fin.succEmb u.length
    let z0 : Fin (a :: u).length := ⟨0, Nat.zero_lt_succ u.length⟩
    have hz0_not_mem : ∀ S : Finset (Fin u.length), z0 ∉ S.map emb := by
      intro S h
      rw [Finset.mem_map] at h
      obtain ⟨i, _, hi⟩ := h
      exact Fin.succ_ne_zero i hi
    have hextract_not_mem : ∀ S : Finset (Fin u.length),
        extractList (a :: u) (S.map emb) = extractList u S := by
      intro S
      simp only [extractList, List.length_cons, List.finRange_succ, List.filter_cons]
      have h0 : decide ((0 : Fin (u.length + 1)) ∈ S.map emb) = false :=
        decide_eq_false (hz0_not_mem S)
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
      have hfilt : (List.finRange u.length).filter
            (fun i : Fin u.length ↦ decide (emb i ∈ S.map emb)) =
          (List.finRange u.length).filter (fun i : Fin u.length ↦ decide (i ∈ S)) := by
        refine List.filter_congr fun i _ ↦ ?_
        simp only [Finset.mem_map']
      exact congrArg (List.map _) hfilt
    have hextract_mem : ∀ S : Finset (Fin u.length),
        extractList (a :: u) (insert z0 (S.map emb)) = a :: extractList u S := by
      intro S
      simp only [extractList, List.length_cons, List.finRange_succ, List.filter_cons]
      have h0 : decide ((0 : Fin (u.length + 1)) ∈ insert z0 (S.map emb)) = true :=
        decide_eq_true (Finset.mem_insert_self z0 _)
      rw [h0]
      simp only [↓reduceIte, List.map_cons, List.filter_map, List.map_map]
      congr 1
      have hfilt : (List.finRange u.length).filter
            (fun i : Fin u.length ↦ decide (emb i ∈ insert z0 (S.map emb))) =
          (List.finRange u.length).filter (fun i : Fin u.length ↦ decide (i ∈ S)) := by
        refine List.filter_congr fun i _ ↦ ?_
        have hne : emb i ≠ z0 := Fin.succ_ne_zero i
        simp only [Finset.mem_insert, hne, false_or, Finset.mem_map']
      exact congrArg (List.map _) hfilt
    set F := Finset.univ.filter fun T : Finset (Fin (a :: u).length) ↦ extractList (a :: u) T = v
    have hsplit : F.card = (F.filter (z0 ∉ ·)).card + (F.filter (z0 ∈ ·)).card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := F) (p := (z0 ∈ ·))).symm
    have hcard_not : (F.filter (z0 ∉ ·)).card =
        (Finset.univ.filter fun S : Finset (Fin u.length) ↦ extractList u S = v).card := by
      refine (Finset.card_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_).symm
      · intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (hextract_not_mem S).trans hS.2⟩, hz0_not_mem S⟩
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective emb h
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_filter] at hT
        let S : Finset (Fin u.length) := Finset.univ.filter fun i ↦ emb i ∈ T
        have hST : S.map emb = T := by
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact iff_of_false (hz0_not_mem S) hT.2
          · change emb i ∈ S.map emb ↔ emb i ∈ T
            rw [Finset.mem_map']
            simp [S]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hST⟩
        rw [← hextract_not_mem S, hST]
        exact hT.1.2
    have hcard_mem : (F.filter (z0 ∈ ·)).card =
        (Finset.univ.filter fun S : Finset (Fin u.length) ↦ a :: extractList u S = v).card := by
      refine (Finset.card_bij (fun S _ ↦ insert z0 (S.map emb)) ?_ ?_ ?_).symm
      · intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (hextract_mem S).trans hS.2⟩, Finset.mem_insert_self z0 _⟩
      · intro S₁ _ S₂ _ h
        apply Finset.map_injective emb
        ext j
        have hj := Finset.ext_iff.mp h j
        rw [Finset.mem_insert, Finset.mem_insert] at hj
        by_cases hj0 : j = z0
        · subst hj0; exact iff_of_false (hz0_not_mem S₁) (hz0_not_mem S₂)
        · simp only [hj0, false_or] at hj; exact hj
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_filter] at hT
        let S : Finset (Fin u.length) := Finset.univ.filter fun i ↦ emb i ∈ T
        have hST : insert z0 (S.map emb) = T := by
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact iff_of_true (Finset.mem_insert_self z0 _) hT.2
          · change emb i ∈ insert z0 (S.map emb) ↔ emb i ∈ T
            have hne : emb i ≠ z0 := Fin.succ_ne_zero i
            rw [Finset.mem_insert, Finset.mem_map']
            simp [hne, S]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hST⟩
        rw [← hextract_mem S, hST]
        exact hT.1.2
    rw [show (Finset.univ.filter fun T : Finset (Fin (a :: u).length) ↦
        extractList (a :: u) T = v).card = F.card from rfl,
      hsplit, hcard_not, hcard_mem]
    cases v with
    | nil =>
      rw [wordBinom_nil_right, ← ih []]
      have hzero : (Finset.univ.filter fun S : Finset (Fin u.length) ↦
          a :: extractList u S = []).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ h
        exact List.cons_ne_nil _ _ h
      rw [hzero, add_zero, wordBinom_nil_right]
    | cons b v =>
      rw [wordBinom_cons_cons, ih (b :: v)]
      congr 1
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, ih v]
        congr 1
        ext S
        simp
      · rw [ite_eq_right hab]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ h
        exact hab (List.cons.inj h).1

/-- Equivalence between `wordBinom u v` and the cardinality of
`SubwordEmbedding (toSubword v) (toSubword u)`, expressing $\binom{u}{v}$ via strictly increasing
index embeddings. -/
theorem wordBinom_eq_card_subwordEmbedding (u v : List α) :
    wordBinom u v = Fintype.card (SubwordEmbedding (toSubword v) (toSubword u)) := by
  rw [wordBinom_eq_card_extractList,
    Fintype.card_congr (SubwordEmbedding.equivFinsetSubtype (toSubword v) (toSubword u)),
    Fintype.card_subtype]
  let castF : Finset (Fin u.length) → Finset (Fin (toSubword u).length) := fun S ↦ S
  refine Finset.card_bij (fun S _ ↦ castF S) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subword.ofSubword_inj.mp
      ((extractList_eq_ofSubword_extract u (castF S)).symm.trans hS.2)⟩
  · intro _ _ _ _ h; exact h
  · intro S hS
    rw [Finset.mem_filter] at hS
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (extractList_eq_ofSubword_extract u S).trans (congrArg Subword.ofSubword hS.2)⟩, rfl⟩

end WordBinom

section ParikhAndEquiv

variable {α : Type*} [DecidableEq α]

/-- The Parikh vector $\Psi(u) : \alpha \to \mathbb{N}$ sending each letter $a$ to $|u|_a$,
defined via `List.countVec`. -/
def parikhVector (u : List α) : α → ℕ := List.countVec u

/-- Definitional unfolding of `List.parikhVector`. -/
theorem parikhVector_def (u : List α) : parikhVector u = fun a ↦ u.count a := by rfl

/-- `List.parikhVector` coincides with the canonical `List.countVec`. -/
theorem parikhVector_eq_countVec (u : List α) : parikhVector u = List.countVec u := by rfl

@[simp, grind =]
theorem parikhVector_apply (u : List α) (a : α) : parikhVector u a = u.count a :=
  List.countVec_apply u a

@[grind =]
theorem parikhVector_nil (a : α) : parikhVector ([] : List α) a = 0 := by
  simp [parikhVector_apply]

/-- Additivity of the Parikh vector under word concatenation. -/
theorem parikhVector_append (u v : List α) (a : α) :
    parikhVector (u ++ v) a = parikhVector u a + parikhVector v a := List.count_append

/-- The extended $k$-Parikh vector $\Psi_k(u)$, assigning $\binom{u}{x}$ to every word
$x \in \alpha^{\le k}$. -/
def extendedParikhVector (k : ℕ) (u : List α) : {x : List α // x.length ≤ k} → ℕ :=
  fun x ↦ wordBinom u x.val

/-- Definitional unfolding of `List.extendedParikhVector`. -/
theorem extendedParikhVector_def (k : ℕ) (u : List α) :
    extendedParikhVector k u = fun x ↦ wordBinom u x.val := by rfl

@[simp, grind =]
theorem extendedParikhVector_apply (k : ℕ) (u : List α) (x : {x : List α // x.length ≤ k}) :
    extendedParikhVector k u x = wordBinom u x.val := by rfl

/-- Two finite words $u, v \in \alpha^*$ are $k$-binomially equivalent ($u \sim_k v$) if
$\binom{u}{x} = \binom{v}{x}$ for all words $x \in \alpha^*$ with $|x| \le k$. -/
def BinomialEquiv (k : ℕ) (u v : List α) : Prop :=
  ∀ x : List α, x.length ≤ k → wordBinom u x = wordBinom v x

/-- Definitional unfolding of `List.BinomialEquiv`. -/
theorem binomialEquiv_def (k : ℕ) (u v : List α) :
    BinomialEquiv k u v = ∀ x : List α, x.length ≤ k → wordBinom u x = wordBinom v x := by rfl

@[simp, grind =]
theorem binomialEquiv_iff {k : ℕ} {u v : List α} :
    BinomialEquiv k u v ↔ ∀ x : List α, x.length ≤ k → wordBinom u x = wordBinom v x := by
  exact Iff.rfl

/-- Reflexivity of $k$-binomial equivalence. -/
@[refl]
theorem BinomialEquiv.refl (k : ℕ) (u : List α) : BinomialEquiv k u u := fun _ _ ↦ rfl

/-- Symmetry of $k$-binomial equivalence. -/
@[symm]
theorem BinomialEquiv.symm {k : ℕ} {u v : List α} (h : BinomialEquiv k u v) :
    BinomialEquiv k v u := fun x hx ↦ (h x hx).symm

/-- Transitivity of $k$-binomial equivalence. -/
@[trans]
theorem BinomialEquiv.trans {k : ℕ} {u v w : List α}
    (h1 : BinomialEquiv k u v) (h2 : BinomialEquiv k v w) : BinomialEquiv k u w :=
  fun x hx ↦ (h1 x hx).trans (h2 x hx)

/-- `BinomialEquiv k` is an equivalence relation on `List α`. -/
theorem equivalence_binomialEquiv (k : ℕ) : Equivalence (@BinomialEquiv α _ k) where
  refl := BinomialEquiv.refl k
  symm h := h.symm
  trans h1 h2 := h1.trans h2

end ParikhAndEquiv

/-- Setoid of $k$-binomial equivalence on `List α`. -/
@[expose] def binomialEquivSetoid (α : Type*) [DecidableEq α] (k : ℕ) : Setoid (List α) where
  r := BinomialEquiv k
  iseqv := equivalence_binomialEquiv k

section BinomialEquivProps

variable {α : Type*} [DecidableEq α]

/-- Monotonicity of $k$-binomial equivalence: if $u \sim_k v$ and $\ell \le k$, then
$u \sim_\ell v$. -/
theorem BinomialEquiv.of_le {k l : ℕ} {u v : List α} (hlk : l ≤ k) (h : BinomialEquiv k u v) :
    BinomialEquiv l u v := fun x hx ↦ h x (hx.trans hlk)

/-- $k$-binomial equivalence is equivalent to equality of extended $k$-Parikh vectors. -/
theorem binomialEquiv_iff_extendedParikhVector_eq {k : ℕ} {u v : List α} :
    BinomialEquiv k u v ↔ extendedParikhVector k u = extendedParikhVector k v := by
  constructor
  · intro h; ext x; exact h x.val x.property
  · intro h x hx; exact congrFun h ⟨x, hx⟩

/-- $1$-binomial equivalence is abelian equivalence: equal letter counts for all $a \in \alpha$. -/
theorem binomialEquiv_one_iff_count_eq {u v : List α} :
    BinomialEquiv 1 u v ↔ ∀ a : α, u.count a = v.count a := by
  constructor
  · intro h a
    simpa only [wordBinom_singleton] using h [a] (by simp)
  · intro h x hx
    cases x with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simpa only [wordBinom_singleton] using h a
      | cons _ _ => simp at hx

/-- $1$-binomial equivalence is equivalent to `List.Perm`. -/
theorem binomialEquiv_one_iff_perm {u v : List α} : BinomialEquiv 1 u v ↔ u.Perm v := by
  rw [binomialEquiv_one_iff_count_eq, List.perm_iff_count]

/-- $1$-binomial equivalence is equality of Parikh vectors. -/
theorem binomialEquiv_one_iff_parikhVector_eq {u v : List α} :
    BinomialEquiv 1 u v ↔ parikhVector u = parikhVector v :=
  binomialEquiv_one_iff_perm.trans List.perm_iff_countVec_eq

/-- $2$-binomial equivalence is characterized by equal letter counts and equal pair counts. -/
theorem binomialEquiv_two_iff {u v : List α} :
    BinomialEquiv 2 u v ↔
      (∀ a : α, u.count a = v.count a) ∧ ∀ c d : α, wordBinom u [c, d] = wordBinom v [c, d] := by
  constructor
  · intro h
    exact ⟨fun a ↦ by simpa only [wordBinom_singleton] using h [a] (by simp),
      fun c d ↦ h [c, d] (by simp)⟩
  · rintro ⟨h1, h2⟩ x hx
    cases x with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simpa only [wordBinom_singleton] using h1 a
      | cons b ys =>
        cases ys with
        | nil => exact h2 a b
        | cons _ _ => simp at hx

/-- $k$-binomially equivalent words ($k \ge 1$) have equal length. -/
theorem BinomialEquiv.length_eq {k : ℕ} {u v : List α} (hk : 1 ≤ k) (h : BinomialEquiv k u v) :
    u.length = v.length :=
  (binomialEquiv_one_iff_perm.mp (h.of_le hk)).length_eq

/-- For $k \ge 1$, $u \sim_k v$ implies equal letter counts for every letter $a$. -/
theorem BinomialEquiv.count_eq {k : ℕ} {u v : List α} (hk : 1 ≤ k) (h : BinomialEquiv k u v)
    (a : α) : u.count a = v.count a :=
  binomialEquiv_one_iff_count_eq.mp (h.of_le hk) a

/-- If $u \sim_k v$ and $w \sim_k z$, then $uw \sim_k vz$. -/
theorem BinomialEquiv.append {k : ℕ} {u v w z : List α}
    (h1 : BinomialEquiv k u v) (h2 : BinomialEquiv k w z) :
    BinomialEquiv k (u ++ w) (v ++ z) := by
  intro t ht
  rw [wordBinom_append, wordBinom_append]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1 (t.take j) (by rw [List.length_take]; omega),
    h2 (t.drop j) (by rw [List.length_drop]; omega)]

/-- Right cancellation for $k$-binomial equivalence: $vu \sim_k wu \iff v \sim_k w$. -/
theorem binomialEquiv_append_right_iff {k : ℕ} {u v w : List α} :
    BinomialEquiv k (v ++ u) (w ++ u) ↔ BinomialEquiv k v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.append (BinomialEquiv.refl k u)⟩
  have hstrong : ∀ m ≤ k, BinomialEquiv m v w := by
    intro m
    induction m with
    | zero =>
      intro _ x hx
      cases x with
      | nil => simp
      | cons _ _ => simp at hx
    | succ m ih =>
      intro hm x hx
      have hprev : BinomialEquiv m v w := ih (by omega)
      by_cases hxm : x.length ≤ m
      · exact hprev x hxm
      · have hxlen : x.length = m + 1 := by omega
        have heq := h x (hx.trans hm)
        rw [wordBinom_append, wordBinom_append, Finset.sum_range_succ, Finset.sum_range_succ] at heq
        have hsum : ∑ j ∈ Finset.range x.length,
              wordBinom v (x.take j) * wordBinom u (x.drop j) =
            ∑ j ∈ Finset.range x.length,
              wordBinom w (x.take j) * wordBinom u (x.drop j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hprev (x.take j) (by rw [List.length_take]; omega)]
        rw [hsum, List.take_length, List.drop_length, wordBinom_nil_right, mul_one, mul_one] at heq
        exact Nat.add_left_cancel heq
  exact hstrong k le_rfl

/-- Left cancellation for $k$-binomial equivalence: $uv \sim_k uw \iff v \sim_k w$. -/
theorem binomialEquiv_append_left_iff {k : ℕ} {u v w : List α} :
    BinomialEquiv k (u ++ v) (u ++ w) ↔ BinomialEquiv k v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ (BinomialEquiv.refl k u).append h⟩
  have hstrong : ∀ m ≤ k, BinomialEquiv m v w := by
    intro m
    induction m with
    | zero =>
      intro _ x hx
      cases x with
      | nil => simp
      | cons _ _ => simp at hx
    | succ m ih =>
      intro hm x hx
      have hprev : BinomialEquiv m v w := ih (by omega)
      by_cases hxm : x.length ≤ m
      · exact hprev x hxm
      · have hxlen : x.length = m + 1 := by omega
        have heq := h x (hx.trans hm)
        rw [wordBinom_append, wordBinom_append, Finset.sum_range_succ', Finset.sum_range_succ']
          at heq
        have hsum : ∑ j ∈ Finset.range x.length,
              wordBinom u (x.take (j + 1)) * wordBinom v (x.drop (j + 1)) =
            ∑ j ∈ Finset.range x.length,
              wordBinom u (x.take (j + 1)) * wordBinom w (x.drop (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hprev (x.drop (j + 1)) (by rw [List.length_drop]; omega)]
        rw [hsum, List.take_zero, List.drop_zero, wordBinom_nil_right, one_mul, one_mul] at heq
        exact Nat.add_left_cancel heq
  exact hstrong k le_rfl

/-- Non-equivalence propagation under concatenation: if $k \ge 2$, $u \sim_{k-1} u'$,
$u \not\sim_k u'$, and $v \sim_k v'$, then $uv \not\sim_k u'v'$. -/
theorem not_binomialEquiv_append_of_lt {k : ℕ} (hk : 2 ≤ k) {u v u' v' : List α}
    (hu_prev : BinomialEquiv (k - 1) u u') (hu_ne : ¬ BinomialEquiv k u u')
    (hv : BinomialEquiv k v v') : ¬ BinomialEquiv k (u ++ v) (u' ++ v') := by
  intro huv
  apply hu_ne
  intro x hx
  by_cases hlt : x.length ≤ k - 1
  · exact hu_prev x hlt
  · have hxlen : x.length = k := by omega
    have heq := huv x hx
    rw [wordBinom_append, wordBinom_append, Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hsum : ∑ j ∈ Finset.range x.length,
          wordBinom u (x.take j) * wordBinom v (x.drop j) =
        ∑ j ∈ Finset.range x.length,
          wordBinom u' (x.take j) * wordBinom v' (x.drop j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [hu_prev (x.take j) (by rw [List.length_take]; omega),
        hv (x.drop j) (by rw [List.length_drop]; omega)]
    rw [hsum, List.take_length, List.drop_length, wordBinom_nil_right, mul_one,
      wordBinom_nil_right, mul_one] at heq
    exact Nat.add_left_cancel heq

/-- If $u \sim_k v$ for all $k \in \mathbb{N}$, then $u = v$. -/
theorem eq_of_forall_binomialEquiv {u v : List α} (h : ∀ k : ℕ, BinomialEquiv k u v) : u = v := by
  have hlen : u.length = v.length := (h 1).length_eq le_rfl
  have hself : wordBinom u u = wordBinom v u := h u.length u le_rfl
  rw [wordBinom_self, wordBinom_eq_of_length_eq hlen.symm] at hself
  by_cases heq : v = u
  · exact heq.symm
  · rw [ite_eq_right heq] at hself; omega

end BinomialEquivProps

end List

namespace InfiniteWord

section BinomialComplexity

variable {α : Type*} [DecidableEq α]

/-- The $k$-binomial complexity $b_{\mathbf{w}, k}(n)$ of a one-sided infinite word
$\mathbf{w} : \mathbb{N} \to \alpha$, defined as the number of $k$-binomial equivalence classes
among factors of $\mathbf{w}$ of length $n$:
$b_{\mathbf{w}, k}(n) = \#(\mathcal{F}_{\mathbf{w}}(n) / {\sim_k})$. -/
noncomputable def binomialComplexity (w : ℕ → α) (k n : ℕ) : ℕ :=
  (Quotient.mk (List.binomialEquivSetoid α k) '' oneSidedLanguageOfLength w n).ncard

/-- Definitional unfolding of `InfiniteWord.binomialComplexity`. -/
theorem binomialComplexity_def (w : ℕ → α) (k n : ℕ) :
    binomialComplexity w k n =
      (Quotient.mk (List.binomialEquivSetoid α k) '' oneSidedLanguageOfLength w n).ncard := by
  rfl

/-- The $k$-binomial complexity equals the number of distinct extended $k$-Parikh vectors
$\Psi_k(u)$ over $u \in \mathcal{F}_{\mathbf{w}}(n)$. -/
theorem binomialComplexity_eq_ncard_image_extendedParikhVector (w : ℕ → α) (k n : ℕ) :
    binomialComplexity w k n =
      (List.extendedParikhVector k '' oneSidedLanguageOfLength w n).ncard := by
  rw [binomialComplexity_def]
  let q := Quotient.mk (List.binomialEquivSetoid α k)
  let f : Quotient (List.binomialEquivSetoid α k) → ({x : List α // x.length ≤ k} → ℕ) :=
    Quotient.lift (List.extendedParikhVector k) fun _ _ h ↦
      List.binomialEquiv_iff_extendedParikhVector_eq.mp h
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun u v huv ↦ ?_) hab
    exact Quotient.sound (List.binomialEquiv_iff_extendedParikhVector_eq.mpr huv)
  have himg : f '' (q '' oneSidedLanguageOfLength w n) =
      List.extendedParikhVector k '' oneSidedLanguageOfLength w n := by
    rw [← Set.image_comp]; rfl
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- The $1$-binomial complexity equals the abelian complexity, i.e., the number of distinct Parikh
vectors $\Psi(u)$ over $u \in \mathcal{F}_{\mathbf{w}}(n)$. -/
theorem binomialComplexity_one_eq_ncard_image_parikhVector (w : ℕ → α) (n : ℕ) :
    binomialComplexity w 1 n = (List.parikhVector '' oneSidedLanguageOfLength w n).ncard := by
  rw [binomialComplexity_def]
  let q := Quotient.mk (List.binomialEquivSetoid α 1)
  let f : Quotient (List.binomialEquivSetoid α 1) → (α → ℕ) :=
    Quotient.lift List.parikhVector fun _ _ h ↦
      List.binomialEquiv_one_iff_parikhVector_eq.mp h
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun u v huv ↦ ?_) hab
    exact Quotient.sound (List.binomialEquiv_one_iff_parikhVector_eq.mpr huv)
  have himg : f '' (q '' oneSidedLanguageOfLength w n) =
      List.parikhVector '' oneSidedLanguageOfLength w n := by
    rw [← Set.image_comp]; rfl
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- For $n = 0$, $b_{\mathbf{w}, k}(0) = 1$. -/
@[simp]
theorem binomialComplexity_zero (w : ℕ → α) (k : ℕ) : binomialComplexity w k 0 = 1 := by
  rw [binomialComplexity_def, oneSidedLanguageOfLength_zero, Set.image_singleton,
    Set.ncard_singleton]

/-- Over a finite alphabet, $b_{\mathbf{w}, k}(n) \le p_{\mathbf{w}}(n)$. -/
theorem binomialComplexity_le_oneSidedComplexity [Finite α] (w : ℕ → α) (k n : ℕ) :
    binomialComplexity w k n ≤ oneSidedComplexity w n :=
  Set.ncard_image_le (oneSidedLanguageOfLength_finite w n)

/-- Over a finite alphabet, $b_{\mathbf{w}, \ell}(n) \le b_{\mathbf{w}, k}(n)$ whenever
$\ell \le k$. -/
theorem binomialComplexity_mono_k [Finite α] (w : ℕ → α) {l k : ℕ} (hlk : l ≤ k) (n : ℕ) :
    binomialComplexity w l n ≤ binomialComplexity w k n := by
  rw [binomialComplexity_def, binomialComplexity_def]
  let g : Quotient (List.binomialEquivSetoid α k) → Quotient (List.binomialEquivSetoid α l) :=
    Quotient.lift (Quotient.mk (List.binomialEquivSetoid α l))
      fun _ _ h ↦ Quotient.sound (h.of_le hlk)
  have himg : g '' (Quotient.mk (List.binomialEquivSetoid α k) '' oneSidedLanguageOfLength w n) =
      Quotient.mk (List.binomialEquivSetoid α l) '' oneSidedLanguageOfLength w n := by
    rw [← Set.image_comp]; rfl
  rw [← himg]
  exact Set.ncard_image_le ((oneSidedLanguageOfLength_finite w n).image _)

/-- Concrete positive witness: $\binom{101000}{110} = 3$. -/
theorem wordBinom_example_101000_110 :
    List.wordBinom ([1, 0, 1, 0, 0, 0] : List (Fin 2)) [1, 1, 0] = 3 := by
  decide

/-- Concrete positive witness: $010001 \sim_2 001010$ over $\{0, 1\}$. -/
theorem binomialEquiv_two_example_010001_001010 :
    List.BinomialEquiv 2 ([0, 1, 0, 0, 0, 1] : List (Fin 2)) [0, 0, 1, 0, 1, 0] := by
  rw [List.binomialEquiv_two_iff]
  exact ⟨fun a ↦ by fin_cases a <;> decide, fun c d ↦ by fin_cases c <;> fin_cases d <;> decide⟩

/-- Concrete negative witness: $01 \sim_1 10$ but $01 \not\sim_2 10$. -/
theorem binomialEquiv_one_not_two_example :
    List.BinomialEquiv 1 ([0, 1] : List (Fin 2)) [1, 0] ∧
      ¬ List.BinomialEquiv 2 ([0, 1] : List (Fin 2)) [1, 0] := by
  refine ⟨List.binomialEquiv_one_iff_count_eq.mpr fun a ↦ by fin_cases a <;> decide, fun h ↦ ?_⟩
  have h01 := h [0, 1] (by decide)
  revert h01; decide

end BinomialComplexity

end InfiniteWord
