/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Tactic.FinCases

/-!
# Fibonacci-Synchronized Finite Automata and Zeckendorf Words

This module develops most-significant-digit (MSD) binary Zeckendorf numeration on `List Bool`
and incomplete deterministic finite automata (`Automata.PartialFinDFA`) with verifiable
Fibonacci-synchronized function computation over `Bool × Bool`:

1. **MSD binary Zeckendorf numeration**: `List.fibEval`, `List.IsZeckendorfWord`,
   `List.fibIndices` bridging to `List.IsZeckendorfRep` and `Nat.zeckendorf`,
   least-significant-digit `Nat.fibSuccShift` append laws, `Nat.zeckendorfDigits`, and
   `Nat.zeckendorfPairWord`.
2. **Incomplete finite automata (`Automata.PartialFinDFA`)**: partial evaluation, sink totalization
   `Automata.PartialFinDFA.toFinDFA` into `FinDFA` witnessing regularity, synchronized predicates
   (`Automata.PartialFinDFA.AcceptsZeckendorfPair`,
   `Automata.PartialFinDFA.ComputesZeckendorfFun`), `Automata.PartialFinDFA.forbidsDoubleOne`,
   subset-certificate existence
   (`Automata.PartialFinDFA.exists_acceptsZeckendorfPair_of_checkSubsetCert`),
   forward state-invariant soundness
   (`Automata.PartialFinDFA.acceptsZeckendorfPair_imp_of_invariant`),
   master verification (`Automata.PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant`), and
   `Automata.PartialFinDFA.fibShiftPartialDFA` for `Nat.fibSuccShift`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `List.fibEval`: MSD Fibonacci evaluation of a binary word.
* `List.IsZeckendorfWord`: binary Zeckendorf admissibility forbidding adjacent `true` digits.
* `List.fibIndices`: decreasing list of Fibonacci indices `≥ 2` selected by `true` digits.
* `Nat.zeckendorfDigits`: canonical MSD binary Zeckendorf word without leading `false` digits.
* `Nat.zeckendorfPairWord`: left-padded parallel MSD Zeckendorf pair word over `Bool × Bool`.
* `Automata.PartialFinDFA`, `Automata.PartialFinDFA.evalFrom`, `Automata.PartialFinDFA.eval`,
  `Automata.PartialFinDFA.evalBool`, `Automata.PartialFinDFA.accepts`,
  `Automata.PartialFinDFA.toFinDFA`: incomplete finite automata and sink totalization.
* `Automata.PartialFinDFA.AcceptsZeckendorfPair`, `Automata.PartialFinDFA.ComputesZeckendorfFun`,
  `Automata.PartialFinDFA.forbidsDoubleOne`, `Automata.PartialFinDFA.nextStates`,
  `Automata.PartialFinDFA.checkSubsetCert`, `Automata.PartialFinDFA.fibShiftPartialDFA`:
  Fibonacci-synchronized acceptance, certificates, and the `2`-state shift automaton.

## Main results

* `List.fibEval_append_singleton_of_isZeckendorfWord`,
  `List.two_notMem_zeckendorf_fibEval_of_append_true`: least-significant-digit `Nat.fibSuccShift`
  append laws for valid Zeckendorf words.
* `Nat.eq_replicate_false_append_zeckendorfDigits`,
  `Nat.exists_replicate_append_zeckendorfPairWord`: canonical leading-`false` decomposition and
  equal-length pair-word normalization.
* `Automata.PartialFinDFA.isRegular_accepts`: regularity of languages accepted by `PartialFinDFA`.
* `Automata.PartialFinDFA.exists_acceptsZeckendorfPair_of_checkSubsetCert`: subset-certificate
  existence of accepted Zeckendorf outputs.
* `Automata.PartialFinDFA.acceptsZeckendorfPair_imp_of_invariant`: forward state-invariant
  soundness.
* `Automata.PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant`: master verification theorem
  for Fibonacci-synchronized function computation.
* `Automata.PartialFinDFA.computesZeckendorfFun_fibShiftPartialDFA`: verification that
  `fibShiftPartialDFA` computes `Nat.fibSuccShift`.

## References

* J. O. Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press (2022),
  doi:10.1017/9781108775267.
* H. Mousavi, L. Schaeffer, and J. Shallit, *Decision Algorithms for Fibonacci-Automatic Words,
  with Applications to Pattern Avoidance*, arXiv:1406.0670 (2014),
  doi:10.48550/arxiv.1406.0670.
* A. Carpi and C. Maggi, *On synchronized sequences and their separators*, RAIRO - Theoretical
  Informatics and Applications (2001), doi:10.1051/ita:2001129, Zbl 1003.68064.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press (2003), doi:10.1017/cbo9780511546563, ISBN 978-0-521-82332-6.
* Jeffrey Shallit, *Proving properties of some greedily-defined integer recurrences via automata
  theory*, arXiv:2308.06544 (2023) (source licensed under CC BY 4.0).

## Tags

Zeckendorf representation, Fibonacci-automatic sequences, synchronized functions, finite automata
-/

public section

/-! ### Most-significant-digit binary Zeckendorf words -/

namespace List

/-- MSD Fibonacci evaluation of `w = [a₁, ..., aₜ]`, computing `∑_{1 ≤ i ≤ t} aᵢ F_{t + 2 - i}`. -/
@[expose] def fibEval : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then Nat.fib (w.length + 2) else 0) + fibEval w

/-- Explicit recursive characterization of `List.fibEval`. -/
theorem fibEval_def (w : List Bool) :
    w.fibEval = match w with
      | [] => 0
      | b :: u => (if b then Nat.fib (u.length + 2) else 0) + u.fibEval := by
  cases w <;> rfl

/-- Evaluating the empty word yields `0`. -/
@[simp, grind =] theorem fibEval_nil : ([] : List Bool).fibEval = 0 := rfl

/-- Recursive step for `List.fibEval` on a cons cell. -/
@[simp, grind =] theorem fibEval_cons (b : Bool) (w : List Bool) :
    (b :: w).fibEval = (if b then Nat.fib (w.length + 2) else 0) + w.fibEval := rfl

/-- Prepending `false` leaves `List.fibEval` unchanged. -/
@[grind =] theorem fibEval_false_cons (w : List Bool) : (false :: w).fibEval = w.fibEval := by
  simp

/-- Prepending `k` leading `false` digits leaves `List.fibEval` unchanged. -/
@[simp, grind =] theorem fibEval_replicate_false_append (k : ℕ) (w : List Bool) :
    (List.replicate k false ++ w).fibEval = w.fibEval := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

/-- Binary Zeckendorf admissibility predicate forbidding adjacent `true` digits. -/
@[expose] def IsZeckendorfWord (w : List Bool) : Prop :=
  w.IsChain (fun a b ↦ !(a && b) = true)

/-- Decidability of `List.IsZeckendorfWord`. -/
instance instDecidablePredIsZeckendorfWord : DecidablePred IsZeckendorfWord :=
  fun w ↦ inferInstanceAs (Decidable (w.IsChain (fun a b ↦ !(a && b) = true)))

/-- Definitional unfolding of `List.IsZeckendorfWord`. -/
theorem isZeckendorfWord_def (w : List Bool) :
    w.IsZeckendorfWord ↔ w.IsChain (fun a b ↦ !(a && b) = true) := Iff.rfl

/-- The empty word is a valid Zeckendorf binary word. -/
@[simp] theorem isZeckendorfWord_nil : ([] : List Bool).IsZeckendorfWord := List.IsChain.nil

/-- Every single-bit word is a valid Zeckendorf binary word. -/
@[simp] theorem isZeckendorfWord_singleton (b : Bool) : [b].IsZeckendorfWord :=
  List.isChain_singleton b

/-- Two-letter head recurrence for `List.IsZeckendorfWord`. -/
theorem isZeckendorfWord_cons_cons {a b : Bool} {w : List Bool} :
    (a :: b :: w).IsZeckendorfWord ↔ (!(a && b) = true) ∧ (b :: w).IsZeckendorfWord :=
  List.isChain_cons_cons

/-- Prepending `false` preserves and reflects `List.IsZeckendorfWord`. -/
@[simp, grind =] theorem isZeckendorfWord_false_cons {w : List Bool} :
    (false :: w).IsZeckendorfWord ↔ w.IsZeckendorfWord := by
  cases w <;> simp [isZeckendorfWord_def]

/-- Prepending `k` leading `false` digits preserves and reflects `List.IsZeckendorfWord`. -/
@[simp, grind =] theorem isZeckendorfWord_replicate_false_append (k : ℕ) {w : List Bool} :
    (List.replicate k false ++ w).IsZeckendorfWord ↔ w.IsZeckendorfWord := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

/-- Right-append characterization of `List.IsZeckendorfWord` on `w ++ [b]`. -/
theorem isZeckendorfWord_append_singleton_iff {w : List Bool} {b : Bool} :
    (w ++ [b]).IsZeckendorfWord ↔ w.IsZeckendorfWord ∧ ∀ a ∈ w.getLast?, !(a && b) = true := by
  rw [isZeckendorfWord_def, List.isChain_append, ← isZeckendorfWord_def]
  simp

/-- Decreasing list of Fibonacci indices `≥ 2` selected by `true` digits of `w`. -/
def fibIndices : List Bool → List ℕ
  | [] => []
  | b :: w => if b then (w.length + 2) :: fibIndices w else fibIndices w

/-- Explicit recursive characterization of `List.fibIndices`. -/
theorem fibIndices_def (w : List Bool) :
    w.fibIndices = match w with
      | [] => []
      | b :: u => if b then (u.length + 2) :: u.fibIndices else u.fibIndices := by
  cases w <;> rfl

/-- The empty word selects no Fibonacci indices. -/
@[simp, grind =] theorem fibIndices_nil : ([] : List Bool).fibIndices = [] := by rfl

/-- Recursive step for `List.fibIndices` on a cons cell. -/
@[simp, grind =] theorem fibIndices_cons (b : Bool) (w : List Bool) :
    (b :: w).fibIndices = if b then (w.length + 2) :: w.fibIndices else w.fibIndices := by rfl

/-- Summing `Nat.fib` across `w.fibIndices` recovers `w.fibEval`. -/
theorem sum_map_fib_fibIndices (w : List Bool) : (w.fibIndices.map Nat.fib).sum = w.fibEval := by
  induction w with
  | nil => rfl
  | cons b u ih => cases b <;> simp [ih]

private lemma fibIndices_replicate_false_append (k : ℕ) (w : List Bool) :
    (List.replicate k false ++ w).fibIndices = w.fibIndices := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

private lemma mem_fibIndices_le {w : List Bool} {k : ℕ} (hk : k ∈ w.fibIndices) :
    k ≤ w.length + 1 := by
  induction w with
  | nil => cases hk
  | cons b u ih =>
    cases b <;> simp only [fibIndices_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hk
    · exact (ih hk).trans (Nat.le_succ _)
    · exact hk.elim Eq.le fun h ↦ (ih h).trans (Nat.le_succ _)

private lemma length_add_two_mem_fibIndices_cons (b : Bool) (w : List Bool) :
    w.length + 2 ∈ (b :: w).fibIndices ↔ b = true := by
  have hnot : w.length + 2 ∉ w.fibIndices := fun h ↦ by
    have hle := mem_fibIndices_le h
    omega
  cases b <;> simp [hnot]

private lemma eq_of_length_eq_of_fibIndices_eq {u v : List Bool} (hlen : u.length = v.length)
    (hidx : u.fibIndices = v.fibIndices) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> cases hlen
    rfl
  | cons a u' ih =>
    cases v with
    | nil => cases hlen
    | cons b v' =>
      have hlen' : u'.length = v'.length := Nat.succ.inj hlen
      have hab : a = b := Bool.eq_iff_iff.mpr <| by
        rw [← length_add_two_mem_fibIndices_cons a u',
          ← length_add_two_mem_fibIndices_cons b v', hlen', hidx]
      subst hab
      refine congrArg (a :: ·) (ih hlen' ?_)
      cases a <;> simpa [hlen'] using hidx

private lemma fibIndices_append_singleton (w : List Bool) (b : Bool) :
    (w ++ [b]).fibIndices = w.fibIndices.map (· + 1) ++ (if b then [2] else []) := by
  induction w with
  | nil => cases b <;> rfl
  | cons c u ih => cases c <;> simp [ih]

private lemma two_mem_fibIndices_iff (w : List Bool) :
    2 ∈ w.fibIndices ↔ w.getLast? = some true := by
  induction w with
  | nil => simp
  | cons b u ih =>
    cases u with
    | nil => cases b <;> simp
    | cons c u' =>
      cases b
      · simpa using ih
      · simp only [fibIndices_cons, ↓reduceIte, List.length_cons, List.mem_cons,
          List.getLast?_cons_cons, ← ih]
        exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

/-- For every valid Zeckendorf binary word `w`, `w.fibIndices` is a valid `List.IsZeckendorfRep`. -/
theorem IsZeckendorfWord.isZeckendorfRep_fibIndices {w : List Bool} (hw : w.IsZeckendorfWord) :
    w.fibIndices.IsZeckendorfRep := by
  induction w with
  | nil => simp
  | cons a v ih =>
    cases a
    · simpa using ih (isZeckendorfWord_false_cons.mp hw)
    · cases v with
      | nil => simp
      | cons b u =>
        rcases isZeckendorfWord_cons_cons.mp hw with ⟨hab, hbu⟩
        obtain rfl : b = false := by cases b <;> simp_all
        simp only [fibIndices_cons, ↓reduceIte, List.length_cons, List.isZeckendorfRep_cons_iff]
        refine ⟨by omega, fun k hk ↦ ?_, by simpa using ih hbu⟩
        have hmem_le := mem_fibIndices_le (List.mem_of_mem_head? hk)
        omega

/-- For every valid Zeckendorf word `w`, `Nat.zeckendorf w.fibEval = w.fibIndices`. -/
theorem IsZeckendorfWord.zeckendorf_fibEval {w : List Bool} (hw : w.IsZeckendorfWord) :
    Nat.zeckendorf w.fibEval = w.fibIndices := by
  rw [← sum_map_fib_fibIndices w]
  exact Nat.zeckendorf_sum_fib hw.isZeckendorfRep_fibIndices

/-- **Least-significant-digit append law for Zeckendorf words.** -/
theorem fibEval_append_singleton_of_isZeckendorfWord {w : List Bool} {b : Bool}
    (hw : (w ++ [b]).IsZeckendorfWord) :
    (w ++ [b]).fibEval = Nat.fibSuccShift w.fibEval + b.toNat := by
  have hw_pre : w.IsZeckendorfWord := (isZeckendorfWord_append_singleton_iff.mp hw).1
  rw [← sum_map_fib_fibIndices (w ++ [b]), fibIndices_append_singleton, List.map_append,
    List.sum_append, List.map_map, Function.comp_def, ← hw_pre.zeckendorf_fibEval,
    ← Nat.fibSuccShift_def]
  cases b <;> rfl

/-- Appending `true` to form `(w ++ [true]).IsZeckendorfWord` implies `2 ∉ w.fibEval.zeckendorf`. -/
theorem two_notMem_zeckendorf_fibEval_of_append_true {w : List Bool}
    (hw : (w ++ [true]).IsZeckendorfWord) : 2 ∉ w.fibEval.zeckendorf := by
  rcases isZeckendorfWord_append_singleton_iff.mp hw with ⟨hw_pre, hlast⟩
  rw [hw_pre.zeckendorf_fibEval, two_mem_fibIndices_iff]
  intro hget
  simpa using hlast true hget

end List

namespace Nat

private def wordOfIndices (m : ℕ) (l : List ℕ) : List Bool :=
  (List.range m).reverse.map fun j ↦ decide ((j + 2) ∈ l)

private lemma wordOfIndices_succ (m : ℕ) (l : List ℕ) :
    wordOfIndices (m + 1) l = decide ((m + 2) ∈ l) :: wordOfIndices m l := by
  simp [wordOfIndices, List.range_succ]

private lemma length_wordOfIndices (m : ℕ) (l : List ℕ) : (wordOfIndices m l).length = m := by
  simp [wordOfIndices]

private lemma wordOfIndices_cons_of_gt (m a : ℕ) (l : List ℕ) (ha : m + 1 < a) :
    wordOfIndices m (a :: l) = wordOfIndices m l :=
  List.map_congr_left fun j hj ↦ by
    rw [List.mem_reverse, List.mem_range] at hj
    simp [show j + 2 ≠ a by omega]

private lemma wordOfIndices_props :
    ∀ (m : ℕ) {l : List ℕ}, l.IsZeckendorfRep → (∀ k ∈ l, k ≤ m + 1) →
      (wordOfIndices m l).IsZeckendorfWord ∧ (wordOfIndices m l).fibIndices = l
  | 0, [], _, _ => by simp [wordOfIndices]
  | 0, a :: _, hl, hle => by
    have h2 := hl.two_le_of_mem List.mem_cons_self
    have ha := hle a List.mem_cons_self
    omega
  | m + 1, l, hl, hle => by
    rw [wordOfIndices_succ]
    by_cases hm : (m + 2) ∈ l
    · cases l with
      | nil => cases hm
      | cons a l' =>
        obtain rfl : a = m + 2 := (List.mem_cons.mp hm).elim Eq.symm fun hmem' ↦ by
          have ha_le := hle a List.mem_cons_self
          have hgt := (List.pairwise_cons.mp hl.pairwise_gt).1 _ hmem'
          omega
        have hle' : ∀ k ∈ l', k ≤ m := fun k hk ↦ by
          have hgap := (List.pairwise_cons.mp hl.pairwise_add_two_le).1 k hk
          omega
        rcases wordOfIndices_props m hl.of_cons (fun k hk ↦ (hle' k hk).trans (Nat.le_succ m))
          with ⟨hzw', hidx'⟩
        simp only [hm, decide_true, wordOfIndices_cons_of_gt m (m + 2) l' (by omega)]
        refine ⟨?_, by simp [length_wordOfIndices, hidx']⟩
        cases m with
        | zero => simp [wordOfIndices]
        | succ m' =>
          have hnot : (m' + 2) ∉ l' := fun hk ↦ by
            have hk_le := hle' _ hk
            omega
          rw [wordOfIndices_succ] at hzw' ⊢
          simp only [hnot, decide_false] at hzw' ⊢
          exact List.isZeckendorfWord_cons_cons.mpr ⟨rfl, hzw'⟩
    · have hle_m : ∀ k ∈ l, k ≤ m + 1 := fun k hk ↦ by
        have hk_le := hle k hk
        have hne : k ≠ m + 2 := fun h ↦ hm (h ▸ hk)
        omega
      rcases wordOfIndices_props m hl hle_m with ⟨hzw, hidx⟩
      simp [hm, hzw, hidx]

/-- Canonical MSD binary Zeckendorf word of `n : ℕ` without leading `false` digits. -/
def zeckendorfDigits (n : ℕ) : List Bool :=
  if n = 0 then []
  else (List.range (n.greatestFib - 1)).reverse.map fun j ↦ decide ((j + 2) ∈ n.zeckendorf)

/-- Explicit definition of `Nat.zeckendorfDigits`. -/
theorem zeckendorfDigits_def (n : ℕ) :
    zeckendorfDigits n = if n = 0 then []
      else (List.range (n.greatestFib - 1)).reverse.map fun j ↦
        decide ((j + 2) ∈ n.zeckendorf) := by
  rfl

/-- The canonical Zeckendorf word of `0` is empty. -/
@[simp, grind =] theorem zeckendorfDigits_zero : zeckendorfDigits 0 = [] := by rfl

/-- The canonical Zeckendorf word of `1` is `[true]`. -/
@[simp, grind =] theorem zeckendorfDigits_one : zeckendorfDigits 1 = [true] := by
  have hgf : (1 : ℕ).greatestFib = 2 := greatestFib_fib (n := 2) (by decide)
  have hz : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) (by decide)
  rw [zeckendorfDigits_def, hgf, hz]
  rfl

private lemma zeckendorfDigits_props (n : ℕ) :
    (zeckendorfDigits n).IsZeckendorfWord ∧ (zeckendorfDigits n).fibIndices = n.zeckendorf := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · have h2le : 2 ≤ n.greatestFib := le_greatestFib.mpr hn
    have hle : ∀ k ∈ n.zeckendorf, k ≤ (n.greatestFib - 1) + 1 := fun k hk ↦ by
      rw [zeckendorf_of_pos hn] at hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · omega
      · have hp := (isZeckendorfRep_zeckendorf n).pairwise_gt
        rw [zeckendorf_of_pos hn, List.pairwise_cons] at hp
        have hlt := hp.1 k hk'
        omega
    simpa [zeckendorfDigits_def, hn.ne', wordOfIndices] using
      wordOfIndices_props (n.greatestFib - 1) (isZeckendorfRep_zeckendorf n) hle

/-- Every `Nat.zeckendorfDigits n` is a valid `List.IsZeckendorfWord`. -/
theorem isZeckendorfWord_zeckendorfDigits (n : ℕ) : (zeckendorfDigits n).IsZeckendorfWord :=
  (zeckendorfDigits_props n).1

/-- For `0 < n`, `Nat.zeckendorfDigits n` starts with `true`. -/
theorem zeckendorfDigits_headOption_of_pos {n : ℕ} (hn : 0 < n) :
    (zeckendorfDigits n).head? = some true := by
  have h2le : 2 ≤ n.greatestFib := le_greatestFib.mpr hn
  have hmem : n.greatestFib ∈ n.zeckendorf := by
    rw [zeckendorf_of_pos hn]
    exact List.mem_cons_self
  have heq : zeckendorfDigits n = wordOfIndices ((n.greatestFib - 2) + 1) n.zeckendorf := by
    simp only [zeckendorfDigits_def, hn.ne', ↓reduceIte, wordOfIndices]
    rw [show n.greatestFib - 1 = (n.greatestFib - 2) + 1 by omega]
  rw [heq, wordOfIndices_succ, show (n.greatestFib - 2) + 2 = n.greatestFib by omega]
  simp [hmem]

/-- Evaluating `Nat.zeckendorfDigits n` via `List.fibEval` recovers `n`. -/
@[simp, grind =] theorem fibEval_zeckendorfDigits (n : ℕ) : (zeckendorfDigits n).fibEval = n := by
  rw [← List.sum_map_fib_fibIndices, (zeckendorfDigits_props n).2, sum_zeckendorf_fib]

/-- **Canonical leading-`false` decomposition** of valid Zeckendorf binary words. -/
theorem eq_replicate_false_append_zeckendorfDigits {w : List Bool} (hw : w.IsZeckendorfWord) :
    ∃ k : ℕ, w = List.replicate k false ++ zeckendorfDigits w.fibEval := by
  set n := w.fibEval
  set z := zeckendorfDigits n
  have hz_le : z.length ≤ w.length := by
    rcases eq_zero_or_pos n with hn0 | hnpos
    · simp [z, hn0]
    · have hmem : n.greatestFib ∈ w.fibIndices := by
        rw [← hw.zeckendorf_fibEval, zeckendorf_of_pos hnpos]
        exact List.mem_cons_self
      have hmem_le := List.mem_fibIndices_le hmem
      have hz_len : z.length = n.greatestFib - 1 := by simp [z, zeckendorfDigits_def, hnpos.ne']
      omega
  refine ⟨w.length - z.length, List.eq_of_length_eq_of_fibIndices_eq (by simp [hz_le]) ?_⟩
  rw [List.fibIndices_replicate_false_append, (zeckendorfDigits_props n).2, hw.zeckendorf_fibEval]

/-- Parallel MSD Zeckendorf pair word over `Bool × Bool`, left-padding the shorter word. -/
def zeckendorfPairWord (n x : ℕ) : List (Bool × Bool) :=
  let un := zeckendorfDigits n
  let ux := zeckendorfDigits x
  let L := max un.length ux.length
  List.zip (List.replicate (L - un.length) false ++ un)
    (List.replicate (L - ux.length) false ++ ux)

/-- Explicit definition of `Nat.zeckendorfPairWord`. -/
theorem zeckendorfPairWord_def (n x : ℕ) :
    zeckendorfPairWord n x =
      let un := zeckendorfDigits n
      let ux := zeckendorfDigits x
      let L := max un.length ux.length
      List.zip (List.replicate (L - un.length) false ++ un)
        (List.replicate (L - ux.length) false ++ ux) := by
  rfl

/-- The Zeckendorf pair word of `(0, 0)` is empty. -/
@[simp, grind =] theorem zeckendorfPairWord_zero_zero : zeckendorfPairWord 0 0 = [] := by rfl

/-- First-coordinate Fibonacci evaluation of `Nat.zeckendorfPairWord n x` equals `n`. -/
@[simp, grind =] theorem fibEval_map_fst_zeckendorfPairWord (n x : ℕ) :
    ((zeckendorfPairWord n x).map Prod.fst).fibEval = n := by
  rw [zeckendorfPairWord_def, List.map_fst_zip (by simp)]
  simp

/-- Second-coordinate Fibonacci evaluation of `Nat.zeckendorfPairWord n x` equals `x`. -/
@[simp, grind =] theorem fibEval_map_snd_zeckendorfPairWord (n x : ℕ) :
    ((zeckendorfPairWord n x).map Prod.snd).fibEval = x := by
  rw [zeckendorfPairWord_def, List.map_snd_zip (by simp)]
  simp

/-- First projection of `Nat.zeckendorfPairWord n x` is a valid `List.IsZeckendorfWord`. -/
theorem isZeckendorfWord_map_fst_zeckendorfPairWord (n x : ℕ) :
    ((zeckendorfPairWord n x).map Prod.fst).IsZeckendorfWord := by
  rw [zeckendorfPairWord_def, List.map_fst_zip (by simp)]
  exact (List.isZeckendorfWord_replicate_false_append _).mpr (isZeckendorfWord_zeckendorfDigits n)

/-- Second projection of `Nat.zeckendorfPairWord n x` is a valid `List.IsZeckendorfWord`. -/
theorem isZeckendorfWord_map_snd_zeckendorfPairWord (n x : ℕ) :
    ((zeckendorfPairWord n x).map Prod.snd).IsZeckendorfWord := by
  rw [zeckendorfPairWord_def, List.map_snd_zip (by simp)]
  exact (List.isZeckendorfWord_replicate_false_append _).mpr (isZeckendorfWord_zeckendorfDigits x)

/-- **Equal-length pair-word normalization** into `replicate k (false, false)` plus pair word. -/
theorem exists_replicate_append_zeckendorfPairWord {u v : List Bool} (hlen : u.length = v.length)
    (hu : u.IsZeckendorfWord) (hv : v.IsZeckendorfWord) :
    ∃ k : ℕ, List.zip u v =
      List.replicate k (false, false) ++ zeckendorfPairWord u.fibEval v.fibEval := by
  obtain ⟨ku, hu_eq⟩ := eq_replicate_false_append_zeckendorfDigits hu
  obtain ⟨kv, hv_eq⟩ := eq_replicate_false_append_zeckendorfDigits hv
  set un := zeckendorfDigits u.fibEval
  set ux := zeckendorfDigits v.fibEval
  set L := max un.length ux.length
  have hlen_u : u.length = ku + un.length := by rw [hu_eq]; simp
  have hlen_v : v.length = kv + ux.length := by rw [hv_eq]; simp
  have hun_le : un.length ≤ L := le_max_left _ _
  have hux_le : ux.length ≤ L := le_max_right _ _
  have hku : ku = (u.length - L) + (L - un.length) := by omega
  have hkv : kv = (u.length - L) + (L - ux.length) := by omega
  have hzip : ∀ m : ℕ, List.zip (List.replicate m false) (List.replicate m false) =
      List.replicate m (false, false) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  refine ⟨u.length - L, ?_⟩
  nth_rw 1 [hu_eq, hv_eq]
  rw [hku, hkv, List.replicate_add, List.replicate_add, List.append_assoc, List.append_assoc,
    List.zip_append (by simp), hzip, zeckendorfPairWord_def]

end Nat

/-! ### Incomplete deterministic finite automata and synchronized verification -/

namespace Automata

/-- Incomplete deterministic finite automaton over `α` with `Fin stateCount` states. -/
structure PartialFinDFA (α : Type*) where
  /-- Number of live states of the automaton. -/
  stateCount : ℕ
  /-- Partial transition function returning `none` on undefined transitions. -/
  step : Fin stateCount → α → Option (Fin stateCount)
  /-- Initial state (witnessing `0 < stateCount`). -/
  start : Fin stateCount
  /-- Decidable acceptance predicate on live states. -/
  accept : Fin stateCount → Bool

namespace PartialFinDFA

section GeneralAlphabet

variable {α : Type*}

/-- Partial extended transition function of `M` starting from state `q` on word `w`. -/
@[expose] def evalFrom (M : PartialFinDFA α) (q : Fin M.stateCount) :
    List α → Option (Fin M.stateCount)
  | [] => some q
  | a :: w => match M.step q a with | some q' => M.evalFrom q' w | none => none

/-- Explicit recursive characterization of `PartialFinDFA.evalFrom`. -/
theorem evalFrom_def (M : PartialFinDFA α) (q : Fin M.stateCount) (w : List α) :
    M.evalFrom q w = match w with
      | [] => some q
      | a :: u => match M.step q a with | some q' => M.evalFrom q' u | none => none := by
  cases w <;> rfl

/-- Evaluating `PartialFinDFA.evalFrom` on the empty word returns `some q`. -/
@[simp, grind =] theorem evalFrom_nil (M : PartialFinDFA α) (q : Fin M.stateCount) :
    M.evalFrom q [] = some q := rfl

/-- Recursive step for `PartialFinDFA.evalFrom` on a cons cell. -/
@[simp, grind =] theorem evalFrom_cons (M : PartialFinDFA α) (q : Fin M.stateCount) (a : α)
    (w : List α) : M.evalFrom q (a :: w) =
      match M.step q a with | some q' => M.evalFrom q' w | none => none := rfl

/-- Word concatenation identity for `PartialFinDFA.evalFrom` via `Option.bind`. -/
theorem evalFrom_append (M : PartialFinDFA α) (q : Fin M.stateCount) (u v : List α) :
    M.evalFrom q (u ++ v) = (M.evalFrom q u).bind (fun q' ↦ M.evalFrom q' v) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u' ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases M.step q a with
    | none => rfl
    | some q₁ => exact ih q₁

/-- Single-symbol suffix transition identity for `PartialFinDFA.evalFrom`. -/
theorem evalFrom_append_singleton (M : PartialFinDFA α) (q : Fin M.stateCount)
    (w : List α) (a : α) :
    M.evalFrom q (w ++ [a]) = (M.evalFrom q w).bind (fun q' ↦ M.step q' a) := by
  rw [evalFrom_append]
  cases M.evalFrom q w with
  | none => rfl
  | some q₁ =>
    dsimp
    cases M.step q₁ a <;> rfl

/-- Evaluates `M : PartialFinDFA α` on word `w` starting from `M.start`. -/
@[expose] def eval (M : PartialFinDFA α) (w : List α) : Option (Fin M.stateCount) :=
  M.evalFrom M.start w

/-- Definitional unfolding of `PartialFinDFA.eval`. -/
theorem eval_def (M : PartialFinDFA α) (w : List α) : M.eval w = M.evalFrom M.start w := rfl

/-- Evaluating `M : PartialFinDFA α` on the empty word returns `some M.start`. -/
@[simp, grind =] theorem eval_nil (M : PartialFinDFA α) : M.eval [] = some M.start := rfl

/-- Computable Boolean acceptance test for `M : PartialFinDFA α` on word `w`. -/
@[expose] def evalBool (M : PartialFinDFA α) (w : List α) : Bool :=
  match M.eval w with | some q => M.accept q | none => false

/-- Definitional unfolding of `PartialFinDFA.evalBool`. -/
theorem evalBool_def (M : PartialFinDFA α) (w : List α) :
    M.evalBool w = match M.eval w with | some q => M.accept q | none => false := rfl

/-- Boolean acceptance of the empty word reduces to `M.accept M.start`. -/
@[simp, grind =] theorem evalBool_nil (M : PartialFinDFA α) :
    M.evalBool [] = M.accept M.start := rfl

/-- Formal language accepted by `M : PartialFinDFA α`. -/
def accepts (M : PartialFinDFA α) : Language α := {w | M.evalBool w = true}

/-- Membership in `M.accepts` is equivalent to `M.evalBool w = true`. -/
@[simp, grind =] theorem mem_accepts_iff (M : PartialFinDFA α) (w : List α) :
    w ∈ M.accepts ↔ M.evalBool w = true := Iff.rfl

/-- Leading-idempotent invariance of `PartialFinDFA.eval` under a start self-loop. -/
theorem eval_replicate_append_of_step_start {M : PartialFinDFA α} {a₀ : α}
    (h0 : M.step M.start a₀ = some M.start) (k : ℕ) (w : List α) :
    M.eval (List.replicate k a₀ ++ w) = M.eval w := by
  rw [eval_def, eval_def]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, h0, ih]

/-- Leading-idempotent invariance of `PartialFinDFA.evalBool` under a start self-loop. -/
theorem evalBool_replicate_append_of_step_start {M : PartialFinDFA α} {a₀ : α}
    (h0 : M.step M.start a₀ = some M.start) (k : ℕ) (w : List α) :
    M.evalBool (List.replicate k a₀ ++ w) = M.evalBool w := by
  rw [evalBool_def, eval_replicate_append_of_step_start h0, ← evalBool_def]

/-- Totalization of `M` into a `FinDFA α` with `M.stateCount + 1` states via sink `Fin.last`. -/
@[expose] def toFinDFA (M : PartialFinDFA α) : FinDFA α where
  stateCount := M.stateCount + 1
  step q a := Fin.lastCases (Fin.last M.stateCount)
    (fun q₀ ↦ match M.step q₀ a with | some q' => q'.castSucc | none => Fin.last M.stateCount) q
  start := M.start.castSucc
  accept := Fin.lastCases false M.accept

private def embedOpt (M : PartialFinDFA α) : Option (Fin M.stateCount) → Fin M.toFinDFA.stateCount
  | some q => q.castSucc
  | none => Fin.last M.stateCount

private lemma toFinDFA_evalFrom_none (M : PartialFinDFA α) (w : List α) :
    M.toFinDFA.evalFrom (embedOpt M none) w = embedOpt M none := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hs : M.toFinDFA.step (embedOpt M none) a = embedOpt M none := by simp [toFinDFA, embedOpt]
    exact (congrArg (fun s ↦ M.toFinDFA.evalFrom s u) hs).trans ih

private lemma toFinDFA_evalFrom_some (M : PartialFinDFA α) (q : Fin M.stateCount) (w : List α) :
    M.toFinDFA.evalFrom (embedOpt M (some q)) w = embedOpt M (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a u ih =>
    have hs : M.toFinDFA.step (embedOpt M (some q)) a = embedOpt M (M.step q a) := by
      dsimp [toFinDFA, embedOpt]
      rw [Fin.lastCases_castSucc]
    rw [evalFrom_cons]
    refine (congrArg (fun s ↦ M.toFinDFA.evalFrom s u) hs).trans ?_
    cases M.step q a with
    | some q' => exact ih q'
    | none => exact toFinDFA_evalFrom_none M u

/-- Sink totalization preserves `evalBool` on every word `w`. -/
@[simp, grind =] theorem toFinDFA_evalBool (M : PartialFinDFA α) (w : List α) :
    M.toFinDFA.evalBool w = M.evalBool w := by
  rw [FinDFA.evalBool_def, FinDFA.eval_def, evalBool_def, eval_def]
  change M.toFinDFA.accept (M.toFinDFA.evalFrom (embedOpt M (some M.start)) w) = _
  rw [toFinDFA_evalFrom_some]
  cases M.evalFrom M.start w <;> simp [toFinDFA, embedOpt]

/-- Sink totalization preserves the accepted formal language. -/
@[simp, grind =] theorem toFinDFA_accepts (M : PartialFinDFA α) :
    M.toFinDFA.accepts = M.accepts := by
  ext w
  rw [FinDFA.mem_accepts_iff, mem_accepts_iff, toFinDFA_evalBool]

/-- Every `PartialFinDFA` accepts a regular language. -/
theorem isRegular_accepts (M : PartialFinDFA α) : M.accepts.IsRegular := by
  rw [← M.toFinDFA_accepts]
  exact M.toFinDFA.isRegular_accepts

end GeneralAlphabet

section SynchronizedZeckendorf

/-- Synchronized Zeckendorf pair acceptance: `M` accepts `Nat.zeckendorfPairWord n x`. -/
def AcceptsZeckendorfPair (M : PartialFinDFA (Bool × Bool)) (n x : ℕ) : Prop :=
  M.evalBool (Nat.zeckendorfPairWord n x) = true

/-- Decidability of `PartialFinDFA.AcceptsZeckendorfPair`. -/
instance instDecidableAcceptsZeckendorfPair (M : PartialFinDFA (Bool × Bool)) (n x : ℕ) :
    Decidable (M.AcceptsZeckendorfPair n x) :=
  inferInstanceAs (Decidable (M.evalBool (Nat.zeckendorfPairWord n x) = true))

/-- Characterization of `PartialFinDFA.AcceptsZeckendorfPair`. -/
@[simp, grind =] theorem acceptsZeckendorfPair_iff (M : PartialFinDFA (Bool × Bool)) (n x : ℕ) :
    M.AcceptsZeckendorfPair n x ↔ M.evalBool (Nat.zeckendorfPairWord n x) = true := Iff.rfl

/-- `M` computes `g : ℕ → ℕ` in synchronized Zeckendorf numeration if it accepts `(n, x)` iff
`x = g n`. -/
def ComputesZeckendorfFun (M : PartialFinDFA (Bool × Bool)) (g : ℕ → ℕ) : Prop :=
  ∀ n x : ℕ, M.AcceptsZeckendorfPair n x ↔ x = g n

/-- Equivalence unfolding `M.ComputesZeckendorfFun g` at pair `(n, x)`. -/
theorem ComputesZeckendorfFun.acceptsZeckendorfPair_iff {M : PartialFinDFA (Bool × Bool)}
    {g : ℕ → ℕ} (h : M.ComputesZeckendorfFun g) (n x : ℕ) :
    M.AcceptsZeckendorfPair n x ↔ x = g n := h n x

/-- If `M.ComputesZeckendorfFun g`, then `M` accepts `(n, g n)` for every `n`. -/
theorem ComputesZeckendorfFun.acceptsZeckendorfPair_self {M : PartialFinDFA (Bool × Bool)}
    {g : ℕ → ℕ} (h : M.ComputesZeckendorfFun g) (n : ℕ) :
    M.AcceptsZeckendorfPair n (g n) := (h n (g n)).mpr rfl

/-- If `M.ComputesZeckendorfFun g`, then every `n` admits an accepted output `x`. -/
theorem ComputesZeckendorfFun.exists_acceptsZeckendorfPair {M : PartialFinDFA (Bool × Bool)}
    {g : ℕ → ℕ} (h : M.ComputesZeckendorfFun g) (n : ℕ) :
    ∃ x : ℕ, M.AcceptsZeckendorfPair n x := ⟨g n, h.acceptsZeckendorfPair_self n⟩

/-- If `M.ComputesZeckendorfFun g`, then the accepted output for each `n` is unique. -/
theorem ComputesZeckendorfFun.unique_acceptsZeckendorfPair {M : PartialFinDFA (Bool × Bool)}
    {g : ℕ → ℕ} (h : M.ComputesZeckendorfFun g) {n x₁ x₂ : ℕ}
    (h₁ : M.AcceptsZeckendorfPair n x₁) (h₂ : M.AcceptsZeckendorfPair n x₂) : x₁ = x₂ :=
  ((h n x₁).mp h₁).trans ((h n x₂).mp h₂).symm

/-- Computable check that no two consecutive defined transitions carry `true` on the same track. -/
@[expose] def forbidsDoubleOne (M : PartialFinDFA (Bool × Bool)) : Bool :=
  (List.finRange M.stateCount).all fun q ↦
    [false, true].all fun a₁ ↦ [false, true].all fun b₁ ↦
      [false, true].all fun a₂ ↦ [false, true].all fun b₂ ↦
        match M.step q (a₁, b₁) with
        | some q₁ => if (M.step q₁ (a₂, b₂)).isSome then !(a₁ && a₂) && !(b₁ && b₂) else true
        | none => true

private lemma forbidsDoubleOne_step {M : PartialFinDFA (Bool × Bool)}
    (hforb : M.forbidsDoubleOne = true) {q q₁ : Fin M.stateCount} {a₁ b₁ a₂ b₂ : Bool}
    (h1 : M.step q (a₁, b₁) = some q₁) (h2 : (M.step q₁ (a₂, b₂)).isSome = true) :
    !(a₁ && a₂) = true ∧ !(b₁ && b₂) = true := by
  unfold forbidsDoubleOne at hforb
  simp only [List.all_eq_true] at hforb
  have hm : ∀ b : Bool, b ∈ [false, true] := fun b ↦ by cases b <;> simp
  simpa [h1, h2] using hforb q (List.mem_finRange q) a₁ (hm a₁) b₁ (hm b₁) a₂ (hm a₂) b₂ (hm b₂)

/-- If `M.forbidsDoubleOne = true`, every live path `(M.evalFrom q w).isSome` projects to valid
`List.IsZeckendorfWord` components on both coordinates. -/
theorem isZeckendorfWord_of_forbidsDoubleOne {M : PartialFinDFA (Bool × Bool)}
    (hforb : M.forbidsDoubleOne = true) {q : Fin M.stateCount} {w : List (Bool × Bool)}
    (hw : (M.evalFrom q w).isSome = true) :
    (w.map Prod.fst).IsZeckendorfWord ∧ (w.map Prod.snd).IsZeckendorfWord := by
  induction w generalizing q with
  | nil => simp
  | cons p₁ u ih =>
    cases u with
    | nil => simp
    | cons p₂ u' =>
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      rw [evalFrom_cons] at hw
      cases h1 : M.step q (a₁, b₁) with
      | none => simp [h1] at hw
      | some q₁ =>
        simp only [h1] at hw
        have h2 : (M.step q₁ (a₂, b₂)).isSome = true := by
          cases hstep2 : M.step q₁ (a₂, b₂) <;> simp_all
        rcases forbidsDoubleOne_step hforb h1 h2 with ⟨ha, hb⟩
        rcases ih hw with ⟨ih1, ih2⟩
        exact ⟨List.isZeckendorfWord_cons_cons.mpr ⟨ha, ih1⟩,
          List.isZeckendorfWord_cons_cons.mpr ⟨hb, ih2⟩⟩

/-- Reachable states from `qs` on input digit `a : Bool` paired with output `false` or `true`. -/
@[expose] def nextStates (M : PartialFinDFA (Bool × Bool)) (qs : List (Fin M.stateCount))
    (a : Bool) : List (Fin M.stateCount) :=
  (List.finRange M.stateCount).filter fun q' ↦
    qs.any fun q ↦ (M.step q (a, false) == some q') || (M.step q (a, true) == some q')

private lemma mem_nextStates_iff (M : PartialFinDFA (Bool × Bool))
    (qs : List (Fin M.stateCount)) (a : Bool) (q' : Fin M.stateCount) :
    q' ∈ M.nextStates qs a ↔ ∃ q ∈ qs, ∃ b : Bool, M.step q (a, b) = some q' := by
  simp only [nextStates, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun ⟨q, hq, h⟩ ↦ h.elim (⟨q, hq, false, ·⟩) (⟨q, hq, true, ·⟩),
    fun ⟨q, hq, b, hb⟩ ↦ ⟨q, hq, by cases b <;> simp [hb]⟩⟩

/-- Computable subset-certificate checker verifying `(false, false)` start invariance,
`forbidsDoubleOne`, and accepting reachability closure under valid Zeckendorf input transitions. -/
@[expose] def checkSubsetCert (M : PartialFinDFA (Bool × Bool))
    (cert : List (Bool × List (Fin M.stateCount))) : Bool :=
  (M.step M.start (false, false) == some M.start) && M.forbidsDoubleOne &&
    decide ((false, M.nextStates [M.start] false) ∈ cert) &&
    cert.all fun (pa, qs) ↦ qs.any M.accept &&
      decide ((false, M.nextStates qs false) ∈ cert) &&
      (pa || decide ((true, M.nextStates qs true) ∈ cert))

private def runSubset (M : PartialFinDFA (Bool × Bool)) (qs : List (Fin M.stateCount)) :
    List Bool → List (Fin M.stateCount)
  | [] => qs
  | a :: u => runSubset M (M.nextStates qs a) u

private lemma runSubset_mem_cert {M : PartialFinDFA (Bool × Bool)}
    {cert : List (Bool × List (Fin M.stateCount))}
    (hall : ∀ pa qs, (pa, qs) ∈ cert → (false, M.nextStates qs false) ∈ cert ∧
      (pa = false → (true, M.nextStates qs true) ∈ cert)) :
    ∀ (u : List Bool) {pa : Bool} {qs : List (Fin M.stateCount)},
      (pa, qs) ∈ cert → (pa :: u).IsZeckendorfWord → ∃ pa', (pa', runSubset M qs u) ∈ cert
  | [], pa, _, hmem, _ => ⟨pa, hmem⟩
  | a :: u', pa, qs, hmem, hzw => by
    rcases List.isZeckendorfWord_cons_cons.mp hzw with ⟨hpa, hu'⟩
    rcases hall pa qs hmem with ⟨hfalse, htrue⟩
    refine runSubset_mem_cert hall u' ?_ hu'
    cases a
    · exact hfalse
    · exact htrue (by cases pa <;> simp_all)

private lemma exists_evalFrom_of_mem_runSubset (M : PartialFinDFA (Bool × Bool)) :
    ∀ (u : List Bool) {qs : List (Fin M.stateCount)} {q' : Fin M.stateCount},
      q' ∈ runSubset M qs u →
        ∃ q ∈ qs, ∃ v : List Bool, v.length = u.length ∧ M.evalFrom q (List.zip u v) = some q'
  | [], _, q', hq' => ⟨q', hq', [], rfl, rfl⟩
  | a :: u', qs, q', hq' => by
    obtain ⟨q₁, hq₁, v', hlen', heval'⟩ := exists_evalFrom_of_mem_runSubset M u' hq'
    obtain ⟨q₀, hq₀, b, hstep⟩ := (M.mem_nextStates_iff qs a q₁).mp hq₁
    exact ⟨q₀, hq₀, b :: v', by simp [hlen'], by simp [hstep, heval']⟩

/-- **Subset-certificate existence theorem.** If `M.checkSubsetCert cert = true`, then for every
`n : ℕ` there exists `x : ℕ` such that `M.AcceptsZeckendorfPair n x`. -/
theorem exists_acceptsZeckendorfPair_of_checkSubsetCert {M : PartialFinDFA (Bool × Bool)}
    {cert : List (Bool × List (Fin M.stateCount))} (hcert : M.checkSubsetCert cert = true)
    (n : ℕ) : ∃ x : ℕ, M.AcceptsZeckendorfPair n x := by
  -- Step 1: Extract closure invariants from `checkSubsetCert` and advance along `false :: u₀`.
  unfold checkSubsetCert at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Prod.forall]
    at hcert
  rcases hcert with ⟨⟨⟨h00, hforb⟩, hinit⟩, hall_raw⟩
  have hall_step : ∀ pa qs, (pa, qs) ∈ cert → (false, M.nextStates qs false) ∈ cert ∧
      (pa = false → (true, M.nextStates qs true) ∈ cert) := fun pa qs hmem ↦ by
    rcases hall_raw pa qs hmem with ⟨⟨_, hf⟩, ht⟩
    exact ⟨hf, fun _ ↦ by cases pa <;> simp_all⟩
  set u₀ := Nat.zeckendorfDigits n
  have hu₀ : (false :: u₀).IsZeckendorfWord :=
    List.isZeckendorfWord_false_cons.mpr (Nat.isZeckendorfWord_zeckendorfDigits n)
  obtain ⟨pa', hmem_end⟩ := runSubset_mem_cert hall_step u₀ hinit hu₀
  -- Step 2: Reconstruct an accepting live path `List.zip (false :: u₀) v` from `[M.start]`.
  obtain ⟨q_acc, hq_acc_mem, hq_acc⟩ :
      ∃ q' ∈ runSubset M [M.start] (false :: u₀), M.accept q' = true := by
    simpa [runSubset] using List.any_eq_true.mp (hall_raw pa' _ hmem_end).1.1
  obtain ⟨q_start, hq_start, v, hlen, heval⟩ :=
    exists_evalFrom_of_mem_runSubset M (false :: u₀) hq_acc_mem
  rw [List.mem_singleton] at hq_start
  subst hq_start
  -- Step 3: Verify admissibility of `v` and normalize to `zeckendorfPairWord n v.fibEval`.
  have hsome : (M.evalFrom M.start (List.zip (false :: u₀) v)).isSome = true := by simp [heval]
  have hv_zw : v.IsZeckendorfWord := by
    have h2 := (isZeckendorfWord_of_forbidsDoubleOne hforb hsome).2
    rwa [List.map_snd_zip (by omega)] at h2
  obtain ⟨k, hzip_eq⟩ := Nat.exists_replicate_append_zeckendorfPairWord hlen.symm hu₀ hv_zw
  rw [List.fibEval_false_cons, Nat.fibEval_zeckendorfDigits] at hzip_eq
  refine ⟨v.fibEval, ?_⟩
  rw [acceptsZeckendorfPair_iff, ← M.evalBool_replicate_append_of_step_start h00 k, ← hzip_eq]
  simpa [evalBool_def, eval_def, heval] using hq_acc

private lemma inv_of_evalFrom_start_zeckendorf {M : PartialFinDFA (Bool × Bool)}
    (Inv : Fin M.stateCount → ℕ → ℕ → Prop) (hstart : Inv M.start 0 0)
    (hstep : ∀ q a b q' n x, Inv q n x → M.step q (a, b) = some q' →
      (a = true → 2 ∉ n.zeckendorf) → (b = true → 2 ∉ x.zeckendorf) →
      Inv q' (Nat.fibSuccShift n + a.toNat) (Nat.fibSuccShift x + b.toNat)) :
    ∀ (w : List (Bool × Bool)) {q : Fin M.stateCount},
      (w.map Prod.fst).IsZeckendorfWord → (w.map Prod.snd).IsZeckendorfWord →
      M.eval w = some q → Inv q (w.map Prod.fst).fibEval (w.map Prod.snd).fibEval := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro q _ _ heval
    rw [eval_nil, Option.some.injEq] at heval
    subst heval
    exact hstart
  | append_singleton w' p ih =>
    rcases p with ⟨a, b⟩
    intro q hu hv heval
    simp only [List.map_append, List.map_singleton] at hu hv ⊢
    rw [eval_def, evalFrom_append_singleton, ← eval_def, Option.bind_eq_some_iff] at heval
    rcases heval with ⟨q₀, heval₀, hstep₀⟩
    have hinv₀ := ih (List.isZeckendorfWord_append_singleton_iff.mp hu).1
      (List.isZeckendorfWord_append_singleton_iff.mp hv).1 heval₀
    rw [List.fibEval_append_singleton_of_isZeckendorfWord hu,
      List.fibEval_append_singleton_of_isZeckendorfWord hv]
    exact hstep q₀ a b q _ _ hinv₀ hstep₀
      (by rintro rfl; exact List.two_notMem_zeckendorf_fibEval_of_append_true hu)
      (by rintro rfl; exact List.two_notMem_zeckendorf_fibEval_of_append_true hv)

/-- **Forward state-invariant soundness theorem.** Any state invariant `Inv` containing
`(M.start, 0, 0)` and preserved along valid Zeckendorf transitions transfers to accepted pairs. -/
theorem acceptsZeckendorfPair_imp_of_invariant {M : PartialFinDFA (Bool × Bool)}
    {P : ℕ → ℕ → Prop} (Inv : Fin M.stateCount → ℕ → ℕ → Prop) (hstart : Inv M.start 0 0)
    (hstep : ∀ (q : Fin M.stateCount) (a b : Bool) (q' : Fin M.stateCount) (n x : ℕ),
      Inv q n x → M.step q (a, b) = some q' →
      (a = true → 2 ∉ n.zeckendorf) → (b = true → 2 ∉ x.zeckendorf) →
      Inv q' (Nat.fibSuccShift n + a.toNat) (Nat.fibSuccShift x + b.toNat))
    (hacc : ∀ (q : Fin M.stateCount) (n x : ℕ), M.accept q = true → Inv q n x → P n x)
    {n x : ℕ} (h : M.AcceptsZeckendorfPair n x) : P n x := by
  rw [acceptsZeckendorfPair_iff, evalBool_def] at h
  cases heval : M.eval (Nat.zeckendorfPairWord n x) with
  | none => simp [heval] at h
  | some q =>
    simp only [heval] at h
    have hinv := inv_of_evalFrom_start_zeckendorf Inv hstart hstep (Nat.zeckendorfPairWord n x)
      (Nat.isZeckendorfWord_map_fst_zeckendorfPairWord n x)
      (Nat.isZeckendorfWord_map_snd_zeckendorfPairWord n x) heval
    rw [Nat.fibEval_map_fst_zeckendorfPairWord, Nat.fibEval_map_snd_zeckendorfPairWord] at hinv
    exact hacc q n x h hinv

/-- **Master verification theorem for Fibonacci-synchronized function automata.** -/
theorem computesZeckendorfFun_of_cert_of_invariant {M : PartialFinDFA (Bool × Bool)} {g : ℕ → ℕ}
    {cert : List (Bool × List (Fin M.stateCount))} (hcert : M.checkSubsetCert cert = true)
    (Inv : Fin M.stateCount → ℕ → ℕ → Prop) (hstart : Inv M.start 0 0)
    (hstep : ∀ q a b q' n x, Inv q n x → M.step q (a, b) = some q' →
      (a = true → 2 ∉ n.zeckendorf) → (b = true → 2 ∉ x.zeckendorf) →
      Inv q' (Nat.fibSuccShift n + a.toNat) (Nat.fibSuccShift x + b.toNat))
    (hacc : ∀ q n x, M.accept q = true → Inv q n x → x = g n) :
    M.ComputesZeckendorfFun g := fun n x ↦
  ⟨acceptsZeckendorfPair_imp_of_invariant Inv hstart hstep hacc, fun h ↦ by
    subst h
    obtain ⟨x₀, hx₀⟩ := exists_acceptsZeckendorfPair_of_checkSubsetCert hcert n
    rwa [← acceptsZeckendorfPair_imp_of_invariant Inv hstart hstep hacc hx₀]⟩

/-- Concrete `2`-state `PartialFinDFA (Bool × Bool)` computing `Nat.fibSuccShift`. -/
@[expose] def fibShiftPartialDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 2
  step q p := match q.val, p with
    | 0, (false, false) => some 0
    | 0, (false, true) => some 1
    | 1, (true, false) => some 0
    | _, _ => none
  start := 0
  accept q := q.val == 0

/-- `fibShiftPartialDFA` computes `Nat.fibSuccShift` in synchronized Zeckendorf numeration. -/
theorem computesZeckendorfFun_fibShiftPartialDFA :
    fibShiftPartialDFA.ComputesZeckendorfFun Nat.fibSuccShift := by
  refine computesZeckendorfFun_of_cert_of_invariant
    (cert := [(false, [⟨0, by decide⟩, ⟨1, by decide⟩]), (true, [⟨0, by decide⟩])]) (by decide)
    (fun q n x ↦ if q.val = 0 then x = Nat.fibSuccShift n else x = Nat.fibSuccShift n + 1)
    Nat.fibSuccShift_zero.symm ?_ ?_
  · intro q a b q' n x hinv hstep _ _
    fin_cases q <;> fin_cases q' <;> cases a <;> cases b <;> simp_all [fibShiftPartialDFA]
  · intro q n x hacc hinv
    fin_cases q <;> simp_all [fibShiftPartialDFA]

end SynchronizedZeckendorf

end PartialFinDFA

end Automata
