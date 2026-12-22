/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AutomaticStructure
public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.Computability.AutomaticSequence.BuchiArithmetic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Effective Büchi–Bruyère Automaton Compilation and Closed-Sentence Decision

This module constructs an executable finite-automaton compiler and closed-sentence decision
algorithm for `FO(ℕ, +, 0, 1, s)` over `k`-automatic sequences, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the canonical
`FinDFA` representation from `PaperLib.Computability.Automata.Recognisable`:

1. **Coordinate-`0` existential projection (`FinDFA.projZero`)**: computable existential projection
   of coordinate `0` on `FinDFA (Fin (m + 1) → Fin k)` via bitmask subsets
   `Fin (2 ^ M.stateCount)` and bounded `M.stateCount`-step backward reachability along
   zero-padded digits (`FinDFA.mem_toDFA_projZero`).
2. **Effective first-order syntax and compiler (`EffectiveBuchiFormula`)**: an inductive syntax
   with `toBuchiFormula` embedding into `BuchiFormula`, compiled computably via `compileFinDFA`
   using `FinDFA.compl`, `FinDFA.prodInter`, `FinDFA.comap`, and `FinDFA.projZero` relative to
   any LSD-first `TauCeti.DFAO (Fin k) (Fin n_s) Δ` for `s`, with full soundness and completeness
   (`compileFinDFA_accepts_iff`).
3. **Closed-sentence decision procedure (`decideSentence`)**: for formulas with `0` free variables,
   `decideSentence` computably outputs `true` or `false` via `FinDFA.evalBool`
   (`decideSentence_eq_true_iff`).

## Main definitions

* `PaperLib.Computability.AutomaticSequence.FinDFA.projZero`: computable coordinate-`0`
  existential projection on `FinDFA`.
* `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula`,
  `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula.toBuchiFormula`,
  `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula.compileFinDFA`,
  `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula.decideSentence`: effective
  first-order syntax over `(ℕ, +, 0, 1, s)`, recursive automaton compiler, and closed-sentence
  decision algorithm.

## Main results

* `PaperLib.Computability.AutomaticSequence.FinDFA.mem_toDFA_projZero`: correctness of computable
  coordinate-`0` existential projection on `FinDFA`.
* `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula.compileFinDFA_accepts_iff`,
  `PaperLib.Computability.AutomaticSequence.EffectiveBuchiFormula.decideSentence_eq_true_iff`:
  soundness and completeness of the automaton compiler and closed-sentence decision procedure.
* `PaperLib.Computability.AutomaticSequence.decideSentence_exists_even_zero`,
  `PaperLib.Computability.AutomaticSequence.decideSentence_not_exists_odd_zero`: executable
  positive and negative closed-sentence witnesses in base `2`.

## References

* V. Bruyère, G. Hansel, C. Michaux, and R. Villemaire, *Logic and $p$-recognizable sets of
  integers*, Bull. Belg. Math. Soc. Simon Stevin **1** (1994), 191–238,
  `doi:10.36045/bbms/1103408547`.
* É. Charlier, N. Rampersad, and J. Shallit, *Enumeration and decidable properties of automatic
  sequences*, Internat. J. Found. Comput. Sci. **23** (2012), 1035–1066,
  `doi:10.1142/s0129054112400448`.
* J. Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press, 2022,
  `isbn:978-1-108-74524-6`, `doi:10.1017/9781108775267`.
* Shuo Li, *A note on the Lie complexity and beyond*, arXiv:2207.05859 (2022) (source licensed
  under CC BY 4.0).

## Tags

automatic sequence, Büchi arithmetic, finite automaton, decision procedure
-/

public section

universe u

namespace PaperLib.Computability.AutomaticSequence

/-! ### 1. Coordinate-`0` Existential Projection on `FinDFA` -/

private def encodePred : {N : ℕ} → (Fin N → Bool) → Fin (2 ^ N)
  | 0, _ => ⟨0, by simp⟩
  | N + 1, P =>
    let rest := encodePred fun i : Fin N ↦ P i.succ
    ⟨(if P 0 then 1 else 0) + 2 * rest.val, by
      have hlt := rest.isLt
      have : 2 ^ (N + 1) = 2 * 2 ^ N := pow_succ' 2 N
      cases P 0 <;> simp <;> omega⟩

private def decodePred : {N : ℕ} → Fin (2 ^ N) → Fin N → Bool
  | 0, _, i => Fin.elim0 i
  | N + 1, s, i =>
    Fin.cases (decide (s.val % 2 = 1))
      (fun j ↦ decodePred ⟨s.val / 2, by
        have hlt := s.isLt
        have : 2 ^ (N + 1) = 2 * 2 ^ N := pow_succ' 2 N
        omega⟩ j) i

private lemma decodePred_encodePred :
    ∀ {N : ℕ} (P : Fin N → Bool) (i : Fin N), decodePred (encodePred P) i = P i
  | 0, _, i => Fin.elim0 i
  | N + 1, P, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [decodePred, encodePred, Fin.cases_zero]
      by_cases hP : P 0 = true
      · simp [hP]
      · have hPf : P 0 = false := Bool.eq_false_iff.mpr hP
        simp [hPf]
    · dsimp only [decodePred, encodePred]
      have hdiv : ((if P 0 then 1 else 0) + 2 * (encodePred fun r : Fin N ↦ P r.succ).val) / 2 =
          (encodePred fun r : Fin N ↦ P r.succ).val := by
        by_cases hP : P 0 = true
        · simp only [hP, ↓reduceIte]; omega
        · have hPf : P 0 = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [Fin.cases_succ]
      convert decodePred_encodePred (fun r : Fin N ↦ P r.succ) j using 2
      exact Fin.ext hdiv

private lemma bool_iter_mono {Q : Type*} (F : (Q → Bool) → (Q → Bool))
    (hmono : ∀ (P : Q → Bool) (q : Q), P q = true → F P q = true)
    (P : Q → Bool) {a b : ℕ} (hab : a ≤ b) {q : Q} (hq : F^[a] P q = true) :
    F^[b] P q = true := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => simpa using hq
  | succ t ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact hmono _ _ (ih (Nat.le_add_right a t))

private def zeroTailVec (k m : ℕ) [NeZero k] (d : Fin k) : Fin (m + 1) → Fin k :=
  Fin.cons d (fun _ ↦ 0)

private def zeroStepBack {k m : ℕ} [NeZero k] (M : _root_.FinDFA (Fin (m + 1) → Fin k))
    (P : Fin M.stateCount → Bool) : Fin M.stateCount → Bool :=
  fun q ↦ P q || (List.finRange k).any fun d ↦ P (M.step q (zeroTailVec k m d))

private lemma zeroStepBack_mono {k m : ℕ} [NeZero k] (M : _root_.FinDFA (Fin (m + 1) → Fin k))
    (P : Fin M.stateCount → Bool) (q : Fin M.stateCount) (h : P q = true) :
    zeroStepBack M P q = true := by
  simp [zeroStepBack, h]

private lemma zeroStepBack_iter_sound {k m : ℕ} [NeZero k]
    (M : _root_.FinDFA (Fin (m + 1) → Fin k)) :
    ∀ (t : ℕ) (q : Fin M.stateCount),
      (zeroStepBack M)^[t] M.accept q = true →
        ∃ u : List (Fin k),
          M.toDFA.evalFrom q (u.map (zeroTailVec k m)) ∈ M.toDFA.accept
  | 0, q, hq => ⟨[], hq⟩
  | t + 1, q, hq => by
    rw [Function.iterate_succ_apply'] at hq
    simp only [zeroStepBack, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and] at hq
    rcases hq with hstay | ⟨d, hd⟩
    · exact zeroStepBack_iter_sound M t q hstay
    · obtain ⟨u, hu⟩ := zeroStepBack_iter_sound M t (M.step q (zeroTailVec k m d)) hd
      exact ⟨d :: u, by simpa [_root_.FinDFA.toDFA, DFA.evalFrom_cons] using hu⟩

private lemma zeroStepBack_iter_of_word {k m : ℕ} [NeZero k]
    (M : _root_.FinDFA (Fin (m + 1) → Fin k)) :
    ∀ (u : List (Fin k)) (q : Fin M.stateCount),
      M.toDFA.evalFrom q (u.map (zeroTailVec k m)) ∈ M.toDFA.accept →
        (zeroStepBack M)^[u.length] M.accept q = true
  | [], _, hq => hq
  | d :: u, q, hq => by
    rw [List.length_cons, Function.iterate_succ_apply']
    have ih := zeroStepBack_iter_of_word M u (M.step q (zeroTailVec k m d))
      (by simpa [_root_.FinDFA.toDFA, DFA.evalFrom_cons] using hq)
    simp only [zeroStepBack, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨d, List.mem_finRange d, ih⟩

private lemma zeroStepBack_closure_iff {k m : ℕ} [NeZero k]
    (M : _root_.FinDFA (Fin (m + 1) → Fin k)) (q : Fin M.stateCount) :
    (zeroStepBack M)^[M.stateCount] M.accept q = true ↔
      ∃ u : List (Fin k), M.toDFA.evalFrom q (u.map (zeroTailVec k m)) ∈ M.toDFA.accept := by
  refine ⟨zeroStepBack_iter_sound M M.stateCount q, fun hex ↦ ?_⟩
  classical
  let P : ℕ → Prop := fun len ↦
    ∃ u : List (Fin k), u.length = len ∧
      M.toDFA.evalFrom q (u.map (zeroTailVec k m)) ∈ M.toDFA.accept
  have hexP : ∃ len, P len := by obtain ⟨u, hu⟩ := hex; exact ⟨u.length, u, rfl, hu⟩
  let L := Nat.find hexP
  obtain ⟨u, hu_len, hu_acc⟩ := Nat.find_spec hexP
  have hL_le : L ≤ M.stateCount := by
    by_contra hgt
    let st : Fin (M.stateCount + 1) → Fin M.stateCount := fun i ↦
      M.toDFA.evalFrom q ((u.take i.val).map (zeroTailVec k m))
    obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt st (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hst.symm (by have := Fin.val_ne_of_ne hij; omega)
    let u' : List (Fin k) := u.take i.val ++ u.drop j.val
    have hu'_len : u'.length < L := by
      simp only [u', List.length_append, List.length_take, List.length_drop, hu_len]
      omega
    have hu'_acc : M.toDFA.evalFrom q (u'.map (zeroTailVec k m)) ∈ M.toDFA.accept := by
      simp only [u', List.map_append, DFA.evalFrom_of_append]
      change M.toDFA.evalFrom (st i) ((u.drop j.val).map (zeroTailVec k m)) ∈ M.toDFA.accept
      rw [hst]
      change M.toDFA.evalFrom (M.toDFA.evalFrom q ((u.take j.val).map (zeroTailVec k m)))
        ((u.drop j.val).map (zeroTailVec k m)) ∈ M.toDFA.accept
      rw [← DFA.evalFrom_of_append, ← List.map_append, List.take_append_drop]
      exact hu_acc
    exact Nat.find_min hexP hu'_len ⟨u', rfl, hu'_acc⟩
  have hu_step : (zeroStepBack M)^[L] M.accept q = true := by
    have h1 := zeroStepBack_iter_of_word M u q hu_acc
    rwa [hu_len] at h1
  exact bool_iter_mono (zeroStepBack M) (zeroStepBack_mono M) M.accept hL_le hu_step

private def projZeroStep {k m : ℕ} (M : _root_.FinDFA (Fin (m + 1) → Fin k))
    (s : Fin (2 ^ M.stateCount)) (a : Fin m → Fin k) : Fin (2 ^ M.stateCount) :=
  encodePred fun q' ↦
    (List.finRange M.stateCount).any fun q ↦
      decodePred s q && (List.finRange k).any fun d ↦ decide (M.step q (Fin.cons d a) = q')

/-- Computable existential projection of coordinate `0` on a `FinDFA` via powerset bitmasks
`Fin (2 ^ M.stateCount)` and bounded `M.stateCount`-step trailing-zero reachability. -/
def FinDFA.projZero {k m : ℕ} [NeZero k] (M : _root_.FinDFA (Fin (m + 1) → Fin k)) :
    _root_.FinDFA (Fin m → Fin k) where
  stateCount := 2 ^ M.stateCount
  step := projZeroStep M
  start := encodePred fun q ↦ decide (q = M.start)
  accept s :=
    (List.finRange M.stateCount).any fun q ↦
      decodePred s q && (zeroStepBack M)^[M.stateCount] M.accept q

private lemma decodePred_projZero_evalFrom {k m : ℕ}
    (M : _root_.FinDFA (Fin (m + 1) → Fin k)) (S₀ : Fin M.stateCount → Bool)
    (w : List (Fin m → Fin k)) (q : Fin M.stateCount) :
    decodePred (w.foldl (projZeroStep M) (encodePred S₀)) q = true ↔
      ∃ (q₀ : Fin M.stateCount) (v : List (Fin k)),
        S₀ q₀ = true ∧ v.length = w.length ∧
          M.toDFA.evalFrom q₀ (List.zipWith Fin.cons v w) = q := by
  induction w generalizing S₀ with
  | nil =>
    rw [List.foldl_nil, decodePred_encodePred]
    simp only [List.length_nil, List.length_eq_zero_iff, List.zipWith_nil_right]
    exact ⟨fun h ↦ ⟨q, [], h, rfl, rfl⟩, fun ⟨_, _, hS, rfl, hq⟩ ↦ hq ▸ hS⟩
  | cons a w ih =>
    rw [List.foldl_cons]
    dsimp only [projZeroStep]
    rw [ih]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decodePred_encodePred, decide_eq_true_eq]
    constructor
    · rintro ⟨q₁, v', ⟨q₀, hS₀, d, rfl⟩, hv', hq⟩
      exact ⟨q₀, d :: v', hS₀, by simp [hv'],
        by simpa [_root_.FinDFA.toDFA, DFA.evalFrom_cons] using hq⟩
    · rintro ⟨q₀, v, hS₀, hv, hq⟩
      rcases v with _ | ⟨d, v'⟩
      · simp at hv
      · exact ⟨M.step q₀ (Fin.cons d a), v', ⟨q₀, hS₀, d, rfl⟩, by simpa using hv,
          by simpa [_root_.FinDFA.toDFA, DFA.evalFrom_cons] using hq⟩

private lemma map_zipWith_cons_local {k m : ℕ} (v : List (Fin k)) (w : List (Fin m → Fin k))
    (hv : v.length = w.length) :
    ((List.zipWith Fin.cons v w).map fun a : Fin (m + 1) → Fin k ↦ (a 0).val) =
        v.map Fin.val ∧
      ∀ i : Fin m,
        ((List.zipWith Fin.cons v w).map fun a : Fin (m + 1) → Fin k ↦ (a i.succ).val) =
          w.map fun a ↦ (a i).val := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons _ _ => simp at hv
  | cons d v ih =>
    cases w with
    | nil => simp at hv
    | cons a w =>
      obtain ⟨h0, hs⟩ := ih w (by simpa using hv)
      exact ⟨by simp [h0], fun i ↦ by simp [hs i]⟩

private lemma tupleOfDigits_zipWith_cons_append_local {k m : ℕ} [NeZero k]
    (v u : List (Fin k)) (w : List (Fin m → Fin k)) (hv : v.length = w.length) :
    tupleOfDigits k (List.zipWith Fin.cons v w ++ u.map (zeroTailVec k m)) =
      Fin.cons (Nat.ofDigits k ((v ++ u).map Fin.val)) (tupleOfDigits k w) := by
  obtain ⟨h0, hs⟩ := map_zipWith_cons_local v w hv
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [zeroTailVec, tupleOfDigits_def, List.map_append, List.map_map, Function.comp_def, h0]
  · intro i
    have hzero :
        ((u.map (zeroTailVec k m)).map fun a : Fin (m + 1) → Fin k ↦ (a i.succ).val) =
          List.replicate u.length 0 := by
      induction u with
      | nil => rfl
      | cons d u ih => simp [zeroTailVec, ih, List.replicate_succ]
    simp [tupleOfDigits_def, List.map_append, hs i, hzero, Nat.ofDigits_append_replicate_zero]

/-- Correctness of `FinDFA.projZero`: for `2 ≤ k`, if `M` recognizes `R` on `tupleOfDigits k`, then
`FinDFA.projZero M` recognizes `x ↦ ∃ y, R (Fin.cons y x)`. -/
theorem FinDFA.mem_toDFA_projZero {k m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (M : _root_.FinDFA (Fin (m + 1) → Fin k)) {R : (Fin (m + 1) → ℕ) → Prop}
    (hM : ∀ w : List (Fin (m + 1) → Fin k), w ∈ M.toDFA.accepts ↔ R (tupleOfDigits k w))
    (w : List (Fin m → Fin k)) :
    w ∈ (FinDFA.projZero M).toDFA.accepts ↔ ∃ y : ℕ, R (Fin.cons y (tupleOfDigits k w)) := by
  rw [DFA.mem_accepts, DFA.eval]
  let S_init : Fin M.stateCount → Bool := fun q ↦ decide (q = M.start)
  change ((List.finRange M.stateCount).any fun q ↦
      decodePred (w.foldl (projZeroStep M) (encodePred S_init)) q &&
        (zeroStepBack M)^[M.stateCount] M.accept q) = true ↔ _
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hdec, hzero⟩
    obtain ⟨q₀, v, hq₀, hv, rfl⟩ := (decodePred_projZero_evalFrom M S_init w q).mp hdec
    have hq₀_eq : q₀ = M.start := of_decide_eq_true hq₀
    subst hq₀_eq
    obtain ⟨u, hu⟩ := (zeroStepBack_closure_iff M _).mp hzero
    refine ⟨Nat.ofDigits k ((v ++ u).map Fin.val), ?_⟩
    rw [← tupleOfDigits_zipWith_cons_append_local v u w hv, ← hM, DFA.mem_accepts, DFA.eval,
      DFA.evalFrom_of_append]
    exact hu
  · rintro ⟨y, hy⟩
    let dy : List (Fin k) := (Nat.digits k y).map (Fin.ofNat k)
    let dyPad : List (Fin k) := dy ++ List.replicate (w.length - dy.length) 0
    let v : List (Fin k) := dyPad.take w.length
    let u : List (Fin k) := dyPad.drop w.length
    have hle : w.length ≤ dyPad.length := by
      simp only [dyPad, List.length_append, List.length_replicate]
      omega
    have hv : v.length = w.length := by simp [v, List.length_take, hle]
    have hvu : v ++ u = dyPad := List.take_append_drop w.length dyPad
    have hval : Nat.ofDigits k ((v ++ u).map Fin.val) = y := by
      rw [hvu]
      simp [dyPad, dy, List.map_append, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]
    have hacc : M.toDFA.eval
        (List.zipWith Fin.cons v w ++ u.map (zeroTailVec k m)) ∈ M.toDFA.accept := by
      rw [← DFA.mem_accepts, hM, tupleOfDigits_zipWith_cons_append_local v u w hv, hval]
      exact hy
    refine ⟨M.toDFA.evalFrom M.start (List.zipWith Fin.cons v w),
      (decodePred_projZero_evalFrom M S_init w _).mpr ⟨M.start, v, decide_eq_true rfl, hv, rfl⟩,
      (zeroStepBack_closure_iff M _).mpr ⟨u, ?_⟩⟩
    rw [DFA.eval, DFA.evalFrom_of_append] at hacc
    exact hacc

/-! ### 2. Effective Büchi Formulas, Automaton Compiler, and Closed-Sentence Decision -/

private def eqStep (k : ℕ) (q : Fin 2) (a : Fin 2 → Fin k) : Fin 2 :=
  if q.val = 1 ∧ (a 0).val = (a 1).val then 1 else 0

private def eqFinDFA (k : ℕ) : _root_.FinDFA (Fin 2 → Fin k) where
  stateCount := 2
  step := eqStep k
  start := 1
  accept q := decide (q.val = 1)

private lemma mem_eqFinDFA {k : ℕ} [NeZero k] (w : List (Fin 2 → Fin k)) :
    w ∈ (eqFinDFA k).toDFA.accepts ↔ tupleOfDigits k w 0 = tupleOfDigits k w 1 := by
  have hkpos : 0 < k := NeZero.pos k
  have hsink : ∀ u : List (Fin 2 → Fin k), u.foldl (eqStep k) 0 = 0 := fun u ↦ by
    induction u with
    | nil => rfl
    | cons a u ih => simpa [eqStep] using ih
  suffices h : ∀ u : List (Fin 2 → Fin k),
      (u.foldl (eqStep k) 1).val = 1 ↔ tupleOfDigits k u 0 = tupleOfDigits k u 1 by
    simpa [_root_.FinDFA.toDFA, eqFinDFA, DFA.mem_accepts, DFA.eval, DFA.evalFrom] using h w
  intro u
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.foldl_cons, tupleOfDigits_cons]
    dsimp only
    by_cases heq : (a 0).val = (a 1).val
    · have hst : eqStep k 1 a = 1 := by simp [eqStep, heq]
      rw [hst, ih, heq]
      exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.mul_left_cancel hkpos (Nat.add_left_cancel h)⟩
    · have hst : eqStep k 1 a = 0 := by simp [eqStep, heq]
      rw [hst, hsink]
      simp only [Fin.val_zero, Nat.zero_ne_one, false_iff]
      intro hval
      have hmod := congrArg (· % k) hval
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 0).isLt,
        Nat.mod_eq_of_lt (a 1).isLt] at hmod
      exact heq hmod

private def addStep (k : ℕ) (q : Fin 3) (a : Fin 3 → Fin k) : Fin 3 :=
  if q.val < 2 then
    let s := (a 0).val + (a 1).val + q.val
    if s = (a 2).val then 0
    else if s = (a 2).val + k then 1
    else 2
  else 2

private def addFinDFA (k : ℕ) : _root_.FinDFA (Fin 3 → Fin k) where
  stateCount := 3
  step := addStep k
  start := 0
  accept q := decide (q.val = 0)

private lemma mem_addFinDFA {k : ℕ} [NeZero k] (w : List (Fin 3 → Fin k)) :
    w ∈ (addFinDFA k).toDFA.accepts ↔
      tupleOfDigits k w 0 + tupleOfDigits k w 1 = tupleOfDigits k w 2 := by
  have hkpos : 0 < k := NeZero.pos k
  have hsink : ∀ u : List (Fin 3 → Fin k), u.foldl (addStep k) 2 = 2 := fun u ↦ by
    induction u with
    | nil => rfl
    | cons a u ih => simpa [addStep] using ih
  suffices h : ∀ (u : List (Fin 3 → Fin k)) (c : Bool),
      (u.foldl (addStep k) (if c then 1 else 0)).val = 0 ↔
        tupleOfDigits k u 0 + tupleOfDigits k u 1 + c.toNat = tupleOfDigits k u 2 by
    simpa [_root_.FinDFA.toDFA, addFinDFA, DFA.mem_accepts, DFA.eval, DFA.evalFrom] using h w false
  intro u
  induction u with
  | nil =>
    intro c
    cases c <;> simp
  | cons a u ih =>
    intro c
    rw [List.foldl_cons, tupleOfDigits_cons]
    dsimp only
    have hc_val : (if c then (1 : Fin 3) else 0).val = c.toNat := by cases c <;> rfl
    have hc_lt : (if c then (1 : Fin 3) else 0).val < 2 := by cases c <;> decide
    have hstep0 :
        (a 0).val + k * tupleOfDigits k u 0 + ((a 1).val + k * tupleOfDigits k u 1) + c.toNat =
          (a 0).val + (a 1).val + c.toNat + k * (tupleOfDigits k u 0 + tupleOfDigits k u 1) := by
      ring
    rw [hstep0]
    by_cases h0 : (a 0).val + (a 1).val + c.toNat = (a 2).val
    · have hst : addStep k (if c then 1 else 0) a = (if false then 1 else 0) := by
        dsimp only [addStep]
        rw [ite_eq_left hc_lt, hc_val, ite_eq_left h0]
        rfl
      rw [hst, ih false, Bool.toNat_false, add_zero, h0]
      exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.mul_left_cancel hkpos (Nat.add_left_cancel h)⟩
    · by_cases h1 : (a 0).val + (a 1).val + c.toNat = (a 2).val + k
      · have hst : addStep k (if c then 1 else 0) a = (if true then 1 else 0) := by
          dsimp only [addStep]
          rw [ite_eq_left hc_lt, hc_val, ite_eq_right h0, ite_eq_left h1]
          rfl
        rw [hst, ih true, Bool.toNat_true, h1]
        refine ⟨fun h ↦ by rw [← h]; ring, fun h ↦ ?_⟩
        have hlin : k * (tupleOfDigits k u 0 + tupleOfDigits k u 1 + 1) =
            k * tupleOfDigits k u 2 := by
          calc k * (tupleOfDigits k u 0 + tupleOfDigits k u 1 + 1)
              = (a 2).val + k + k * (tupleOfDigits k u 0 + tupleOfDigits k u 1) - (a 2).val := by
                rw [mul_add, mul_one]; omega
            _ = (a 2).val + k * tupleOfDigits k u 2 - (a 2).val := by rw [h]
            _ = k * tupleOfDigits k u 2 := Nat.add_sub_cancel_left _ _
        exact Nat.mul_left_cancel hkpos hlin
      · have hst : addStep k (if c then 1 else 0) a = 2 := by
          dsimp only [addStep]
          rw [ite_eq_left hc_lt, hc_val, ite_eq_right h0, ite_eq_right h1]
        rw [hst, hsink]
        simp only [Fin.val_two, OfNat.ofNat_ne_zero, false_iff]
        intro heq
        have hmod := congrArg (· % k) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 2).isLt] at hmod
        have hsum_lt : (a 0).val + (a 1).val + c.toNat < k * 2 := by
          have := (a 0).isLt
          have := (a 1).isLt
          cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
        have hdiv : ((a 0).val + (a 1).val + c.toNat) / k < 2 :=
          (Nat.div_lt_iff_lt_mul hkpos).mpr (by simpa [mul_comm] using hsum_lt)
        have hq01 : ((a 0).val + (a 1).val + c.toNat) / k = 0 ∨
            ((a 0).val + (a 1).val + c.toNat) / k = 1 :=
          (Nat.lt_succ_iff_lt_or_eq.mp hdiv).imp Nat.lt_one_iff.mp id
        have hdm := Nat.div_add_mod ((a 0).val + (a 1).val + c.toNat) k
        rw [hmod] at hdm
        rcases hq01 with hq0 | hq1
        · rw [hq0, mul_zero, zero_add] at hdm; exact h0 hdm.symm
        · rw [hq1, mul_one] at hdm; exact h1 (by omega)

private def constFinDFA (k c : ℕ) : _root_.FinDFA (Fin 1 → Fin k) where
  stateCount := c + 2
  step q a :=
    if q.val ≤ c ∧ (a 0).val = q.val % k then
      ⟨q.val / k, by have := Nat.div_le_self q.val k; omega⟩
    else
      ⟨c + 1, by omega⟩
  start := ⟨c, by omega⟩
  accept q := decide (q.val = 0)

private lemma mem_constFinDFA {k : ℕ} [NeZero k] (c : ℕ) (w : List (Fin 1 → Fin k)) :
    w ∈ (constFinDFA k c).toDFA.accepts ↔ tupleOfDigits k w 0 = c := by
  have hkpos : 0 < k := NeZero.pos k
  have hsink : ∀ u : List (Fin 1 → Fin k),
      (constFinDFA k c).toDFA.evalFrom ⟨c + 1, by dsimp only [constFinDFA]; omega⟩ u =
        ⟨c + 1, by dsimp only [constFinDFA]; omega⟩ := fun u ↦ by
    induction u with
    | nil => rfl
    | cons a u ih => simpa [constFinDFA, _root_.FinDFA.toDFA] using ih
  suffices h : ∀ (u : List (Fin 1 → Fin k)) (r : ℕ) (hr : r ≤ c),
      ((constFinDFA k c).toDFA.evalFrom ⟨r, by dsimp only [constFinDFA]; omega⟩ u).val = 0 ↔
        tupleOfDigits k u 0 = r by
    simpa [_root_.FinDFA.toDFA, constFinDFA, DFA.mem_accepts, DFA.eval] using h w c le_rfl
  intro u
  induction u with
  | nil => intro r _; simp [eq_comm]
  | cons a u ih =>
    intro r hr
    rw [DFA.evalFrom_cons, tupleOfDigits_cons]
    dsimp only
    by_cases hmod : (a 0).val = r % k
    · have hst : (constFinDFA k c).toDFA.step ⟨r, by dsimp only [constFinDFA]; omega⟩ a =
          ⟨r / k, by dsimp only [constFinDFA]; have := Nat.div_le_self r k; omega⟩ := by
        simp [constFinDFA, _root_.FinDFA.toDFA, hr, hmod]
      rw [hst, ih (r / k) ((Nat.div_le_self r k).trans hr)]
      have hdm := Nat.div_add_mod r k
      constructor
      · intro hu
        rw [hu, hmod]; omega
      · intro hval
        rw [hmod] at hval
        exact Nat.mul_left_cancel hkpos (by omega)
    · have hst : (constFinDFA k c).toDFA.step ⟨r, by dsimp only [constFinDFA]; omega⟩ a =
          ⟨c + 1, by dsimp only [constFinDFA]; omega⟩ := by
        simp [constFinDFA, _root_.FinDFA.toDFA, hr, hmod]
      rw [hst, hsink]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
      intro hval
      have hm := congrArg (· % k) hval
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 0).isLt] at hm
      exact hmod hm

private def seqEqFinDFA {k n_s : ℕ} {Δ : Type u} [DecidableEq Δ]
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (i : Fin m) (d : Δ) :
    _root_.FinDFA (Fin m → Fin k) where
  stateCount := n_s
  step q a := M_s.step q (a i)
  start := M_s.start
  accept q := decide (M_s.output q = d)

private lemma seqEqFinDFA_evalFrom {k n_s : ℕ} {Δ : Type u}
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (i : Fin m)
    (q : Fin n_s) (w : List (Fin m → Fin k)) :
    w.foldl (fun (q : Fin n_s) (a : Fin m → Fin k) ↦ M_s.step q (a i)) q =
      M_s.evalFrom q (w.map fun a ↦ a i) := by
  induction w generalizing q with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons a w ih =>
    rw [List.foldl_cons, List.map_cons, TauCeti.DFAO.evalFrom_cons]
    exact ih (M_s.step q (a i))

private def seqRelStep {k n_s : ℕ} {Δ : Type u}
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (i j : Fin m)
    (q : Fin (n_s * n_s)) (a : Fin m → Fin k) : Fin (n_s * n_s) :=
  let p := finProdFinEquiv.symm q
  finProdFinEquiv (M_s.step p.1 (a i), M_s.step p.2 (a j))

private def seqRelFinDFA {k n_s : ℕ} {Δ : Type u}
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (i j : Fin m) (P : Δ → Δ → Bool) :
    _root_.FinDFA (Fin m → Fin k) where
  stateCount := n_s * n_s
  step := seqRelStep M_s i j
  start := finProdFinEquiv (M_s.start, M_s.start)
  accept q :=
    let p := finProdFinEquiv.symm q
    P (M_s.output p.1) (M_s.output p.2)

private lemma seqRelFinDFA_evalFrom {k n_s : ℕ} {Δ : Type u}
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (i j : Fin m)
    (p : Fin n_s × Fin n_s) (w : List (Fin m → Fin k)) :
    w.foldl (seqRelStep M_s i j) (finProdFinEquiv p) =
      finProdFinEquiv (M_s.evalFrom p.1 (w.map fun a ↦ a i),
        M_s.evalFrom p.2 (w.map fun a ↦ a j)) := by
  induction w generalizing p with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons a w ih =>
    rw [List.foldl_cons, List.map_cons, List.map_cons]
    dsimp only [seqRelStep]
    rw [Equiv.symm_apply_apply, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons]
    exact ih (M_s.step p.1 (a i), M_s.step p.2 (a j))

private lemma mem_toDFA_comap {α β : Type*} (g : α → β) (M : _root_.FinDFA β) (w : List α) :
    w ∈ (M.comap g).toDFA.accepts ↔ w.map g ∈ M.toDFA.accepts := by
  rw [← _root_.FinDFA.accepts_eq_toDFA_accepts, _root_.FinDFA.mem_accepts_iff,
    _root_.FinDFA.evalBool_comap, ← _root_.FinDFA.mem_accepts_iff,
    _root_.FinDFA.accepts_eq_toDFA_accepts]

/-- Effective first-order formula syntax over `(ℕ, +, 0, 1, s)` carrying Boolean sequence
predicates so that automaton compilation and closed-sentence evaluation are computable. -/
inductive EffectiveBuchiFormula (Δ : Type u) : ℕ → Type u where
  /-- Coordinate equality `x i = x j`. -/
  | eq {m : ℕ} (i j : Fin m) : EffectiveBuchiFormula Δ m
  /-- Addition `x i + x j = x l`. -/
  | add {m : ℕ} (i j l : Fin m) : EffectiveBuchiFormula Δ m
  /-- Equality to a natural-number constant `x i = c`. -/
  | eqConst {m : ℕ} (i : Fin m) (c : ℕ) : EffectiveBuchiFormula Δ m
  /-- Sequence value equality `s (x i) = d`. -/
  | seqEq {m : ℕ} (i : Fin m) (d : Δ) : EffectiveBuchiFormula Δ m
  /-- Computable binary relation `P (s (x i)) (s (x j)) = true` on sequence values. -/
  | seqRel {m : ℕ} (i j : Fin m) (P : Δ → Δ → Bool) : EffectiveBuchiFormula Δ m
  /-- Logical negation `¬ φ`. -/
  | not {m : ℕ} (φ : EffectiveBuchiFormula Δ m) : EffectiveBuchiFormula Δ m
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and {m : ℕ} (φ ψ : EffectiveBuchiFormula Δ m) : EffectiveBuchiFormula Δ m
  /-- Existential quantification `∃ y, φ (Fin.cons y x)`. -/
  | ex {m : ℕ} (φ : EffectiveBuchiFormula Δ (m + 1)) : EffectiveBuchiFormula Δ m

namespace EffectiveBuchiFormula

/-- Embed an `EffectiveBuchiFormula` into `BuchiFormula` with identical semantics. -/
@[expose] def toBuchiFormula {Δ : Type u} :
    {m : ℕ} → EffectiveBuchiFormula Δ m → BuchiFormula Δ m
  | _, .eq i j => .eq i j
  | _, .add i j l => .add i j l
  | _, .eqConst i c => .eqConst i c
  | _, .seqEq i d => .seqEq i d
  | _, .seqRel i j P => .seqRel i j fun a b ↦ P a b = true
  | _, .not φ => .not φ.toBuchiFormula
  | _, .and φ ψ => .and φ.toBuchiFormula ψ.toBuchiFormula
  | _, .ex φ => .ex φ.toBuchiFormula

/-- Computably compile `φ : EffectiveBuchiFormula Δ m` relative to an LSD-first `TauCeti.DFAO`
`M_s` into an explicit finite-state `FinDFA (Fin m → Fin k)`. -/
def compileFinDFA {Δ : Type u} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) :
    {m : ℕ} → EffectiveBuchiFormula Δ m → _root_.FinDFA (Fin m → Fin k)
  | _, .eq i j => (eqFinDFA k).comap fun a r ↦ if r.val = 0 then a i else a j
  | _, .add i j l =>
      (addFinDFA k).comap fun a r ↦ if r.val = 0 then a i else if r.val = 1 then a j else a l
  | _, .eqConst i c => (constFinDFA k c).comap fun a _ ↦ a i
  | _, .seqEq i d => seqEqFinDFA M_s i d
  | _, .seqRel i j P => seqRelFinDFA M_s i j P
  | _, .not φ => (φ.compileFinDFA M_s).compl
  | _, .and φ ψ => (φ.compileFinDFA M_s).prodInter (ψ.compileFinDFA M_s)
  | _, .ex φ => FinDFA.projZero (φ.compileFinDFA M_s)

/-- **Charlier–Rampersad–Shallit automaton compilation theorem**: for `2 ≤ k` and a trailing-zero
invariant LSD-first `TauCeti.DFAO` `M_s` computing `s : ℕ → Δ`, `φ.compileFinDFA M_s` accepts `w`
if and only if `φ.toBuchiFormula.eval s (tupleOfDigits k w)` holds. -/
theorem compileFinDFA_accepts_iff {Δ : Type u} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (hk : 2 ≤ k) {M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ} {s : ℕ → Δ}
    (hM_s : ∀ d : List (Fin k), M_s.output (M_s.eval d) = s (Nat.ofDigits k (d.map Fin.val))) :
    ∀ {m : ℕ} (φ : EffectiveBuchiFormula Δ m) (w : List (Fin m → Fin k)),
      w ∈ (φ.compileFinDFA M_s).toDFA.accepts ↔ φ.toBuchiFormula.eval s (tupleOfDigits k w)
  | _, .eq i j, w => by
    rw [compileFinDFA, mem_toDFA_comap, mem_eqFinDFA, toBuchiFormula, BuchiFormula.eval_eq]
    simp [tupleOfDigits_def, List.map_map, Function.comp_def]
  | _, .add i j l, w => by
    rw [compileFinDFA, mem_toDFA_comap, mem_addFinDFA, toBuchiFormula,
      BuchiFormula.eval_add]
    simp [tupleOfDigits_def, List.map_map, Function.comp_def]
  | _, .eqConst i c, w => by
    rw [compileFinDFA, mem_toDFA_comap, mem_constFinDFA]
    simp [toBuchiFormula, tupleOfDigits_def, List.map_map, Function.comp_def]
  | m, .seqEq i d, w => by
    simp only [compileFinDFA, toBuchiFormula, BuchiFormula.eval_seqEq, DFA.mem_accepts, DFA.eval]
    change decide (M_s.output
      (w.foldl (fun (q : Fin n_s) (a : Fin m → Fin k) ↦ M_s.step q (a i)) M_s.start) = d) =
      true ↔ _
    rw [seqEqFinDFA_evalFrom, ← TauCeti.DFAO.eval_eq_evalFrom, hM_s]
    simp [tupleOfDigits_def, List.map_map, Function.comp_def]
  | _, .seqRel i j P, w => by
    simp only [compileFinDFA, toBuchiFormula, BuchiFormula.eval_seqRel, DFA.mem_accepts, DFA.eval]
    change P (M_s.output (finProdFinEquiv.symm
        (w.foldl (seqRelStep M_s i j) (finProdFinEquiv (M_s.start, M_s.start)))).1)
      (M_s.output (finProdFinEquiv.symm
        (w.foldl (seqRelStep M_s i j) (finProdFinEquiv (M_s.start, M_s.start)))).2) = true ↔ _
    rw [seqRelFinDFA_evalFrom]
    simp only [Equiv.symm_apply_apply, ← TauCeti.DFAO.eval_eq_evalFrom, hM_s,
      tupleOfDigits_def, List.map_map, Function.comp_def]
  | _, .not φ, w => by
    rw [compileFinDFA, toBuchiFormula, BuchiFormula.eval_not,
      ← _root_.FinDFA.accepts_eq_toDFA_accepts, _root_.FinDFA.accepts_compl,
      ← compileFinDFA_accepts_iff hk hM_s φ w, _root_.FinDFA.accepts_eq_toDFA_accepts]
    rfl
  | _, .and φ ψ, w => by
    rw [compileFinDFA, toBuchiFormula, BuchiFormula.eval_and,
      ← _root_.FinDFA.accepts_eq_toDFA_accepts, _root_.FinDFA.accepts_prodInter,
      Language.mem_inf, _root_.FinDFA.accepts_eq_toDFA_accepts,
      _root_.FinDFA.accepts_eq_toDFA_accepts,
      compileFinDFA_accepts_iff hk hM_s φ w, compileFinDFA_accepts_iff hk hM_s ψ w]
  | _, .ex φ, w => by
    rw [compileFinDFA, toBuchiFormula, BuchiFormula.eval_ex]
    exact FinDFA.mem_toDFA_projZero hk (φ.compileFinDFA M_s)
      (compileFinDFA_accepts_iff hk hM_s φ) w

/-- **Computable decision procedure for closed sentences (`m = 0`)**: compiles `φ` to a `FinDFA`
and evaluates acceptance at its start state on the empty word. -/
def decideSentence {Δ : Type u} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ) (φ : EffectiveBuchiFormula Δ 0) : Bool :=
  (φ.compileFinDFA M_s).evalBool []

/-- **Soundness and completeness of `decideSentence`**: for `2 ≤ k`, `φ.decideSentence M_s = true`
if and only if the closed sentence `φ` holds in `(ℕ, +, 0, 1, s)`. -/
theorem decideSentence_eq_true_iff {Δ : Type u} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (hk : 2 ≤ k) {M_s : TauCeti.DFAO (Fin k) (Fin n_s) Δ} {s : ℕ → Δ}
    (hM_s : ∀ d : List (Fin k), M_s.output (M_s.eval d) = s (Nat.ofDigits k (d.map Fin.val)))
    (φ : EffectiveBuchiFormula Δ 0) :
    φ.decideSentence M_s = true ↔ φ.toBuchiFormula.eval s Fin.elim0 := by
  rw [decideSentence, ← _root_.FinDFA.mem_accepts_iff, _root_.FinDFA.accepts_eq_toDFA_accepts,
    compileFinDFA_accepts_iff hk hM_s φ []]
  have hemp : tupleOfDigits k ([] : List (Fin 0 → Fin k)) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  rw [hemp]

end EffectiveBuchiFormula

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Executable positive witness: `decideSentence` evaluates `∃ x, ∃ y, x = 0 ∧ y + y = x` over the
1-state constant `TauCeti.DFAO` in base `2` to `true`. -/
theorem decideSentence_exists_even_zero :
    let M₀ : TauCeti.DFAO (Fin 2) (Fin 1) Unit :=
      { step := fun _ _ ↦ 0, start := 0, output := fun _ ↦ () }
    let φ : EffectiveBuchiFormula Unit 0 :=
      .ex (.ex (.and (.eqConst 1 0) (.add 0 0 1)))
    φ.decideSentence M₀ = true := by
  intro M₀ φ
  have hM₀ : ∀ d : List (Fin 2), M₀.output (M₀.eval d) =
      (fun _ : ℕ ↦ ()) (Nat.ofDigits 2 (d.map Fin.val)) := fun _ ↦ rfl
  rw [EffectiveBuchiFormula.decideSentence_eq_true_iff (k := 2) (s := fun _ : ℕ ↦ ()) le_rfl hM₀]
  exact ⟨0, 0, rfl, rfl⟩

/-- Executable negative witness: `decideSentence` evaluates `∃ y, ∃ z, z = 1 ∧ (y + y) + z = 0`
to `false`. -/
theorem decideSentence_not_exists_odd_zero :
    let M₀ : TauCeti.DFAO (Fin 2) (Fin 1) Unit :=
      { step := fun _ _ ↦ 0, start := 0, output := fun _ ↦ () }
    let φ : EffectiveBuchiFormula Unit 0 :=
      .ex (.ex (.ex (.ex (.and (.eqConst 0 1)
        (.and (.eqConst 1 0) (.and (.add 3 3 2) (.add 2 0 1)))))))
    φ.decideSentence M₀ = false := by
  intro M₀ φ
  have hM₀ : ∀ d : List (Fin 2), M₀.output (M₀.eval d) =
      (fun _ : ℕ ↦ ()) (Nat.ofDigits 2 (d.map Fin.val)) := fun _ ↦ rfl
  rw [Bool.eq_false_iff, ne_eq,
    EffectiveBuchiFormula.decideSentence_eq_true_iff (k := 2) (s := fun _ : ℕ ↦ ()) le_rfl hM₀]
  rintro ⟨y, s, z, one, h0, h1, h2, h3⟩
  change one = 1 at h0
  change z = 0 at h1
  change y + y = s at h2
  change s + one = z at h3
  omega

end Witnesses

end PaperLib.Computability.AutomaticSequence
