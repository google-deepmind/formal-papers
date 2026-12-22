/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Logic.Godel.GodelBetaFunction
public import PaperLib.Logic.Arithmetic.RobinsonQ

import Mathlib.Tactic.Linarith

/-!
# `Σ₁`-Definability of Universal Partial Recursive Evaluation

This module constructs `Δ₀` formulas defining Cantor pairing (`Nat.pair`) and Gödel's `β`-function
(`Nat.beta`), and builds an explicit Kleene normal-form `Δ₀` trace matrix (`codeEvalDelta0`) and
`Σ₁` formula (`codeEvalFormula`) defining the graph `y ∈ c.eval x` of `Nat.Partrec.Code.eval` in
the standard model `ℕ`.

## Main definitions

- `PaperLib.Logic.Arithmetic.pairEqFormula`, `PaperLib.Logic.Arithmetic.betaEqFormula`,
  `PaperLib.Logic.Arithmetic.betaTripleFormula`: `Δ₀` formulas defining `Nat.pair` and `Nat.beta`.
- `PaperLib.Logic.Arithmetic.codeEvalDelta0`, `PaperLib.Logic.Arithmetic.codeEvalFormula`:
  Kleene normal-form `Δ₀` trace matrix and `Σ₁` evaluation formula for `Nat.Partrec.Code.eval`.

## Main results

- `PaperLib.Logic.Arithmetic.holds_pairEqFormula`,
  `PaperLib.Logic.Arithmetic.holds_betaEqFormula`,
  `PaperLib.Logic.Arithmetic.holds_betaTripleFormula`: standard-model characterizations of pairing
  and `β`-decoding formulas.
- `PaperLib.Logic.Arithmetic.isDelta0_codeEvalDelta0`,
  `PaperLib.Logic.Arithmetic.isSigma1_codeEvalFormula`: syntactic hierarchy classification.
- `PaperLib.Logic.Arithmetic.holds_exists_codeEvalDelta0`,
  `PaperLib.Logic.Arithmetic.holds_codeEvalFormula`: exact equivalence between `codeEvalFormula`
  satisfaction in `ℕ` and `y ∈ c.eval x`.

## References

- S. C. Kleene, "General recursive functions of natural numbers," *Mathematische Annalen* **112**
  (1936), 727–742, doi:10.1007/BF01565439.
- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
* W. Ackermann (1937), Die Widerspruchsfreiheit der allgemeinen Mengenlehre, Math. Ann. 114,
  305-315 — Ackermann bit-coding of hereditarily finite sets missing from
  AckermannUniformEncoding.lean.
* P. Elias (1975), Universal codeword sets and representations of the integers, IEEE Trans.
  Inform. Theory 21(2), 194-203 — Elias gamma and delta prefix codes missing from
  AckermannUniformEncoding.lean.
* K. Gödel (1931), Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I, Monatsh. Math. Phys. 38, 173-198.
* Related mechanization: Coq: R. O'Connor (2005), Essential Incompleteness of Arithmetic
  Verified by Coq, TPHOLs 2005 (related formalization of representability and Gödel's first
  incompleteness theorem)
* Related mechanization: Isabelle/HOL: L. C. Paulson (2015), A Mechanised Proof of Gödel's
  Incompleteness Theorems Using Nominal Isabelle, J. Autom. Reasoning 55 / AFP
  HereditarilyFinite & Incompleteness.
* Angshul Majumdar, *Universal NP-Hardness of Clustering under General Utilities*,
  arXiv:2603.00210 (2026) (source licensed under CC BY 4.0).

## Tags

Kleene normal form, Gödel beta function, partial recursive evaluation, Sigma_1 definability
-/

public section

namespace PaperLib.Logic.Arithmetic

/-! ### 1. `Δ₀`-Definability of `Nat.pair` and `Nat.beta` -/

/-- `Δ₀` formula expressing `Nat.pair ta tb = tz`. -/
@[expose]
def pairEqFormula {n : ℕ} (ta tb tz : ArithTerm n) : ArithFormula n :=
  ((ArithFormula.lt ta tb).conj (.eq (.add (.mul tb tb) ta) tz)).disj
    ((ArithFormula.le tb ta).conj (.eq (.add (.add (.mul ta ta) ta) tb) tz))

/-- Explicit disjunction expansion of `pairEqFormula`. -/
theorem pairEqFormula_eq_disj {n : ℕ} (ta tb tz : ArithTerm n) :
    pairEqFormula ta tb tz =
      ((ArithFormula.lt ta tb).conj (.eq (.add (.mul tb tb) ta) tz)).disj
        ((ArithFormula.le tb ta).conj (.eq (.add (.add (.mul ta ta) ta) tb) tz)) := rfl

/-- Simultaneous substitution commutes with `pairEqFormula`. -/
@[simp]
theorem subst_pairEqFormula {m n : ℕ} (σ : Fin m → ArithTerm n) (ta tb tz : ArithTerm m) :
    (pairEqFormula ta tb tz).subst σ =
      pairEqFormula (ta.subst σ) (tb.subst σ) (tz.subst σ) := by
  simp [pairEqFormula]

/-- `pairEqFormula` is `Δ₀`. -/
theorem isDelta0_pairEqFormula {n : ℕ} (ta tb tz : ArithTerm n) :
    IsDelta0 (pairEqFormula ta tb tz) :=
  ((IsDelta0.lt ta tb).conj (.eq _ tz)).disj ((IsDelta0.le tb ta).conj (.eq _ tz))

/-- Standard-model semantics of `pairEqFormula`. -/
theorem holds_pairEqFormula {n : ℕ} (env : Fin n → ℕ) (ta tb tz : ArithTerm n) :
    (pairEqFormula ta tb tz).Holds env ↔
      Nat.pair (ta.eval env) (tb.eval env) = tz.eval env := by
  simp only [pairEqFormula, ArithFormula.holds_disj, ArithFormula.holds_conj,
    ArithFormula.holds_lt, ArithFormula.holds_le, ArithFormula.holds_eq,
    ArithTerm.eval_add, ArithTerm.eval_mul, Nat.pair]
  split_ifs with h <;> omega

/-- `Δ₀` formula expressing `Nat.beta ts ti = ty`. -/
def betaEqFormula {n : ℕ} (ts ti ty : ArithTerm n) : ArithFormula n :=
  .bEx ts (.bEx ts.weaken (.bEx ts.weaken.weaken (
    let tu : ArithTerm (n + 3) := .var (Fin.succ (Fin.succ 0))
    let tv : ArithTerm (n + 3) := .var (Fin.succ 0)
    let tq : ArithTerm (n + 3) := .var 0
    let ts' : ArithTerm (n + 3) := ts.weaken.weaken.weaken
    let ti' : ArithTerm (n + 3) := ti.weaken.weaken.weaken
    let ty' : ArithTerm (n + 3) := ty.weaken.weaken.weaken
    let tm : ArithTerm (n + 3) := .succ (.mul (.succ ti') tv)
    (pairEqFormula tu tv ts').conj
      ((ArithFormula.eq tu (.add (.mul tq tm) ty')).conj (.lt ty' tm)))))

/-- `betaEqFormula` is `Δ₀`. -/
theorem isDelta0_betaEqFormula {n : ℕ} (ts ti ty : ArithTerm n) :
    IsDelta0 (betaEqFormula ts ti ty) :=
  .bEx ts (.bEx _ (.bEx _ ((isDelta0_pairEqFormula _ _ _).conj
    ((IsDelta0.eq _ _).conj (.lt _ _)))))

/-- Standard-model semantics of `betaEqFormula`. -/
theorem holds_betaEqFormula {n : ℕ} (env : Fin n → ℕ) (ts ti ty : ArithTerm n) :
    (betaEqFormula ts ti ty).Holds env ↔
      Nat.beta (ts.eval env) (ti.eval env) = ty.eval env := by
  simp only [betaEqFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    holds_pairEqFormula, ArithFormula.holds_lt, ArithFormula.holds_eq,
    ArithTerm.eval_var, ArithTerm.eval_succ, ArithTerm.eval_add, ArithTerm.eval_mul,
    ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ, Nat.beta]
  set s := ts.eval env
  set i := ti.eval env
  set y := ty.eval env
  constructor
  · rintro ⟨u, _, v, _, q, _, hpair, hdiv, hlt⟩
    have hunp : s.unpair = (u, v) := by rw [← hpair, Nat.unpair_pair]
    rw [hunp]
    dsimp only
    rw [hdiv, Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · intro hbeta
    let u := s.unpair.1
    let v := s.unpair.2
    let m := (i + 1) * v + 1
    refine ⟨u, Nat.unpair_left_le s, v, Nat.unpair_right_le s,
      u / m, le_trans (Nat.div_le_self u m) (Nat.unpair_left_le s),
      Nat.pair_unpair s, ?_, ?_⟩
    · rw [← hbeta, Nat.mul_comm (u / m) m]
      exact (Nat.div_add_mod u m).symm
    · rw [← hbeta]
      exact Nat.mod_lt u (Nat.succ_pos _)

/-- `Δ₀` formula expressing `Nat.beta ts tj = Nat.pair tec (Nat.pair tx ty)`. -/
def betaTripleFormula {n : ℕ} (ts tj tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx ts (.bEx ts.weaken (
    let te : ArithTerm (n + 2) := .var (Fin.succ 0)
    let tpxy : ArithTerm (n + 2) := .var 0
    (betaEqFormula ts.weaken.weaken tj.weaken.weaken te).conj
      ((pairEqFormula tx.weaken.weaken ty.weaken.weaken tpxy).conj
        (pairEqFormula tec.weaken.weaken tpxy te))))

/-- `betaTripleFormula` is `Δ₀`. -/
theorem isDelta0_betaTripleFormula {n : ℕ} (ts tj tec tx ty : ArithTerm n) :
    IsDelta0 (betaTripleFormula ts tj tec tx ty) :=
  .bEx ts (.bEx _ ((isDelta0_betaEqFormula _ _ _).conj
    ((isDelta0_pairEqFormula _ _ _).conj (isDelta0_pairEqFormula _ _ _))))

private lemma beta_le_self (s j : ℕ) : Nat.beta s j ≤ s :=
  le_trans (Nat.mod_le _ _) (Nat.unpair_left_le s)

/-- Standard-model semantics of `betaTripleFormula`. -/
theorem holds_betaTripleFormula {n : ℕ} (env : Fin n → ℕ)
    (ts tj tec tx ty : ArithTerm n) :
    (betaTripleFormula ts tj tec tx ty).Holds env ↔
      Nat.beta (ts.eval env) (tj.eval env) =
        Nat.pair (tec.eval env) (Nat.pair (tx.eval env) (ty.eval env)) := by
  simp only [betaTripleFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    holds_betaEqFormula, holds_pairEqFormula, ArithTerm.eval_var, ArithTerm.eval_weaken,
    Fin.cases_zero, Fin.cases_succ]
  constructor
  · rintro ⟨e, _, pxy, _, h1, h2, h3⟩
    rw [h1, ← h3, ← h2]
  · intro h
    refine ⟨Nat.beta (ts.eval env) (tj.eval env), beta_le_self _ _,
      Nat.pair (tx.eval env) (ty.eval env), ?_, rfl, rfl, h.symm⟩
    exact le_trans (Nat.right_le_pair _ _) (h ▸ beta_le_self _ _)

/-! ### 2. `Σ₁`-Definability of `Nat.Partrec.Code.eval` -/

private def callBeforeFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx ti ((ArithFormula.lt (.var 0) ti.weaken).conj
    (betaTripleFormula ts.weaken (.var 0) tec.weaken tx.weaken ty.weaken))

private lemma isDelta0_callBeforeFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) :
    IsDelta0 (callBeforeFormula ts ti tec tx ty) :=
  .bEx ti ((IsDelta0.lt _ _).conj (isDelta0_betaTripleFormula _ _ _ _ _))

private lemma holds_callBeforeFormula {n : ℕ} (env : Fin n → ℕ)
    (ts ti tec tx ty : ArithTerm n) :
    (callBeforeFormula ts ti tec tx ty).Holds env ↔
      ∃ j < ti.eval env, Nat.beta (ts.eval env) j =
        Nat.pair (tec.eval env) (Nat.pair (tx.eval env) (ty.eval env)) := by
  simp only [callBeforeFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    ArithFormula.holds_lt, holds_betaTripleFormula, ArithTerm.eval_var, ArithTerm.eval_weaken,
    Fin.cases_zero]
  exact ⟨fun ⟨j, _, hlt, hb⟩ ↦ ⟨j, hlt, hb⟩, fun ⟨j, hlt, hb⟩ ↦ ⟨j, le_of_lt hlt, hlt, hb⟩⟩

private def callBeforePair2Formula {n : ℕ} (ts ti tec ta tb ty : ArithTerm n) : ArithFormula n :=
  .bEx ts ((pairEqFormula ta.weaken tb.weaken (.var 0)).conj
    (callBeforeFormula ts.weaken ti.weaken tec.weaken (.var 0) ty.weaken))

private lemma isDelta0_callBeforePair2Formula {n : ℕ} (ts ti tec ta tb ty : ArithTerm n) :
    IsDelta0 (callBeforePair2Formula ts ti tec ta tb ty) :=
  .bEx ts ((isDelta0_pairEqFormula _ _ _).conj (isDelta0_callBeforeFormula _ _ _ _ _))

private lemma holds_callBeforePair2Formula {n : ℕ} (env : Fin n → ℕ)
    (ts ti tec ta tb ty : ArithTerm n) :
    (callBeforePair2Formula ts ti tec ta tb ty).Holds env ↔
      ∃ j < ti.eval env, Nat.beta (ts.eval env) j =
        Nat.pair (tec.eval env) (Nat.pair (Nat.pair (ta.eval env) (tb.eval env)) (ty.eval env))
          := by
  simp only [callBeforePair2Formula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    holds_pairEqFormula, holds_callBeforeFormula, ArithTerm.eval_var, ArithTerm.eval_weaken,
    Fin.cases_zero]
  constructor
  · rintro ⟨p, _, rfl, j, hj, hb⟩
    exact ⟨j, hj, hb⟩
  · rintro ⟨j, hj, hb⟩
    refine ⟨Nat.pair (ta.eval env) (tb.eval env), ?_, rfl, j, hj, hb⟩
    have h1 : Nat.pair (ta.eval env) (tb.eval env) ≤
        Nat.pair (Nat.pair (ta.eval env) (tb.eval env)) (ty.eval env) := Nat.left_le_pair _ _
    have h2 : Nat.pair (Nat.pair (ta.eval env) (tb.eval env)) (ty.eval env) ≤
        Nat.pair (tec.eval env)
          (Nat.pair (Nat.pair (ta.eval env) (tb.eval env)) (ty.eval env)) := Nat.right_le_pair _ _
    exact le_trans h1 (le_trans h2 (hb ▸ beta_le_self _ _))

private def callBeforePair3Formula {n : ℕ}
    (ts ti tec ta tk tz ty : ArithTerm n) : ArithFormula n :=
  .bEx ts ((pairEqFormula tk.weaken tz.weaken (.var 0)).conj
    (callBeforePair2Formula ts.weaken ti.weaken tec.weaken ta.weaken (.var 0) ty.weaken))

private lemma isDelta0_callBeforePair3Formula {n : ℕ}
    (ts ti tec ta tk tz ty : ArithTerm n) :
    IsDelta0 (callBeforePair3Formula ts ti tec ta tk tz ty) :=
  .bEx ts ((isDelta0_pairEqFormula _ _ _).conj (isDelta0_callBeforePair2Formula _ _ _ _ _ _))

private lemma holds_callBeforePair3Formula {n : ℕ} (env : Fin n → ℕ)
    (ts ti tec ta tk tz ty : ArithTerm n) :
    (callBeforePair3Formula ts ti tec ta tk tz ty).Holds env ↔
      ∃ j < ti.eval env, Nat.beta (ts.eval env) j =
        Nat.pair (tec.eval env)
          (Nat.pair (Nat.pair (ta.eval env) (Nat.pair (tk.eval env) (tz.eval env)))
            (ty.eval env)) := by
  simp only [callBeforePair3Formula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    holds_pairEqFormula, holds_callBeforePair2Formula, ArithTerm.eval_var, ArithTerm.eval_weaken,
    Fin.cases_zero]
  constructor
  · rintro ⟨pkz, _, rfl, j, hj, hb⟩
    exact ⟨j, hj, hb⟩
  · rintro ⟨j, hj, hb⟩
    let pkz := Nat.pair (tk.eval env) (tz.eval env)
    refine ⟨pkz, ?_, rfl, j, hj, hb⟩
    have h1 : pkz ≤ Nat.pair (ta.eval env) pkz := Nat.right_le_pair _ _
    have h2 : Nat.pair (ta.eval env) pkz ≤ Nat.pair (Nat.pair (ta.eval env) pkz) (ty.eval env) :=
      Nat.left_le_pair _ _
    have h3 : Nat.pair (Nat.pair (ta.eval env) pkz) (ty.eval env) ≤
        Nat.pair (tec.eval env) (Nat.pair (Nat.pair (ta.eval env) pkz) (ty.eval env)) :=
      Nat.right_le_pair _ _
    exact le_trans h1 (le_trans h2 (le_trans h3 (hb ▸ beta_le_self _ _)))

private def isCodeTag2Formula {n : ℕ} (offset : ℕ) (tec tef teg : ArithTerm n) : ArithFormula n :=
  .bEx tec ((pairEqFormula tef.weaken teg.weaken (.var 0)).conj
    (.eq tec.weaken (.add (.mul (.numeral 4) (.var 0)) (.numeral offset))))

private lemma isDelta0_isCodeTag2Formula {n : ℕ} (offset : ℕ) (tec tef teg : ArithTerm n) :
    IsDelta0 (isCodeTag2Formula offset tec tef teg) :=
  .bEx tec ((isDelta0_pairEqFormula _ _ _).conj (.eq _ _))

private lemma holds_isCodeTag2Formula {n : ℕ} (env : Fin n → ℕ) (offset : ℕ)
    (tec tef teg : ArithTerm n) :
    (isCodeTag2Formula offset tec tef teg).Holds env ↔
      tec.eval env = 4 * Nat.pair (tef.eval env) (teg.eval env) + offset := by
  simp only [isCodeTag2Formula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
    holds_pairEqFormula, ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_add,
    ArithTerm.eval_mul, ArithTerm.eval_weaken, ArithTerm.eval_numeral, Fin.cases_zero]
  exact ⟨fun ⟨_, _, hpair, heq⟩ ↦ hpair ▸ heq, fun heq ↦ ⟨Nat.pair (tef.eval env) (teg.eval env),
    by omega, rfl, heq⟩⟩

private def stepPairFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx tec (.bEx tec.weaken (.bEx ty.weaken.weaken (.bEx ty.weaken.weaken.weaken (
    let tef : ArithTerm (n + 4) := .var (Fin.succ (Fin.succ (Fin.succ 0)))
    let teg : ArithTerm (n + 4) := .var (Fin.succ (Fin.succ 0))
    let ty₁ : ArithTerm (n + 4) := .var (Fin.succ 0)
    let ty₂ : ArithTerm (n + 4) := .var 0
    let ts' := ts.weaken.weaken.weaken.weaken
    let ti' := ti.weaken.weaken.weaken.weaken
    let tec' := tec.weaken.weaken.weaken.weaken
    let tx' := tx.weaken.weaken.weaken.weaken
    let ty' := ty.weaken.weaken.weaken.weaken
    (isCodeTag2Formula 4 tec' tef teg).conj
      ((callBeforeFormula ts' ti' tef tx' ty₁).conj
        ((callBeforeFormula ts' ti' teg tx' ty₂).conj (pairEqFormula ty₁ ty₂ ty')))))))

private def stepCompFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx tec (.bEx tec.weaken (.bEx ts.weaken.weaken (
    let tef : ArithTerm (n + 3) := .var (Fin.succ (Fin.succ 0))
    let teg : ArithTerm (n + 3) := .var (Fin.succ 0)
    let tz : ArithTerm (n + 3) := .var 0
    let ts' := ts.weaken.weaken.weaken
    let ti' := ti.weaken.weaken.weaken
    let tec' := tec.weaken.weaken.weaken
    let tx' := tx.weaken.weaken.weaken
    let ty' := ty.weaken.weaken.weaken
    (isCodeTag2Formula 6 tec' tef teg).conj
      ((callBeforeFormula ts' ti' teg tx' tz).conj (callBeforeFormula ts' ti' tef tz ty')))))

private def stepPrecFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx tec (.bEx tec.weaken (
    let tef : ArithTerm (n + 2) := .var (Fin.succ 0)
    let teg : ArithTerm (n + 2) := .var 0
    let ts' := ts.weaken.weaken
    let ti' := ti.weaken.weaken
    let tec' := tec.weaken.weaken
    let tx' := tx.weaken.weaken
    let ty' := ty.weaken.weaken
    let baseBranch : ArithFormula (n + 2) :=
      .bEx tx' ((pairEqFormula (.var 0) (.numeral 0) tx'.weaken).conj
        (callBeforeFormula ts'.weaken ti'.weaken tef.weaken (.var 0) ty'.weaken))
    let succBranch : ArithFormula (n + 2) :=
      .bEx tx' (.bEx tx'.weaken (.bEx ts'.weaken.weaken (
        let ta : ArithTerm (n + 5) := .var (Fin.succ (Fin.succ 0))
        let tk : ArithTerm (n + 5) := .var (Fin.succ 0)
        let tz : ArithTerm (n + 5) := .var 0
        (pairEqFormula ta (.succ tk) tx'.weaken.weaken.weaken).conj
          ((callBeforePair2Formula ts'.weaken.weaken.weaken ti'.weaken.weaken.weaken
              tec'.weaken.weaken.weaken ta tk tz).conj
            (callBeforePair3Formula ts'.weaken.weaken.weaken ti'.weaken.weaken.weaken
              teg.weaken.weaken.weaken ta tk tz ty'.weaken.weaken.weaken)))))
    (isCodeTag2Formula 5 tec' tef teg).conj (baseBranch.disj succBranch)))

private def stepRfindFormula {n : ℕ} (ts ti tec tx ty : ArithTerm n) : ArithFormula n :=
  .bEx tec (.bEx tx.weaken (.bEx tx.weaken.weaken (
    let tef : ArithTerm (n + 3) := .var (Fin.succ (Fin.succ 0))
    let ta : ArithTerm (n + 3) := .var (Fin.succ 0)
    let tk : ArithTerm (n + 3) := .var 0
    let ts' := ts.weaken.weaken.weaken
    let ti' := ti.weaken.weaken.weaken
    let tec' := tec.weaken.weaken.weaken
    let tx' := tx.weaken.weaken.weaken
    let ty' := ty.weaken.weaken.weaken
    let zeroBranch : ArithFormula (n + 3) :=
      (callBeforeFormula ts' ti' tef tx' (.numeral 0)).conj (.eq ty' tk)
    let stepBranch : ArithFormula (n + 3) :=
      .bEx ts' ((ArithFormula.le (.numeral 1) (.var 0)).conj
        ((callBeforeFormula ts'.weaken ti'.weaken tef.weaken tx'.weaken (.var 0)).conj
          (callBeforePair2Formula ts'.weaken ti'.weaken tec'.weaken
            ta.weaken (.succ tk.weaken) ty'.weaken)))
    (ArithFormula.eq tec' (.add (.mul (.numeral 4) tef) (.numeral 7))).conj
      ((pairEqFormula ta tk tx').conj (zeroBranch.disj stepBranch)))))

private def stepValidFormula : ArithFormula 2 :=
  let ts : ArithTerm 2 := .var (Fin.succ 0)
  .bEx ts (.bEx ts.weaken (.bEx ts.weaken.weaken (
    let ts' : ArithTerm 5 := .var (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))
    let ti' : ArithTerm 5 := .var (Fin.succ (Fin.succ (Fin.succ 0)))
    let tec : ArithTerm 5 := .var (Fin.succ (Fin.succ 0))
    let tx : ArithTerm 5 := .var (Fin.succ 0)
    let ty : ArithTerm 5 := .var 0
    let c0 : ArithFormula 5 := (ArithFormula.eq tec (.numeral 0)).conj (.eq ty (.numeral 0))
    let c1 : ArithFormula 5 := (ArithFormula.eq tec (.numeral 1)).conj (.eq ty (.succ tx))
    let c2 : ArithFormula 5 :=
      (ArithFormula.eq tec (.numeral 2)).conj (.bEx tx (pairEqFormula ty.weaken (.var 0) tx.weaken))
    let c3 : ArithFormula 5 :=
      (ArithFormula.eq tec (.numeral 3)).conj (.bEx tx (pairEqFormula (.var 0) ty.weaken tx.weaken))
    let c4 := stepPairFormula ts' ti' tec tx ty
    let c5 := stepCompFormula ts' ti' tec tx ty
    let c6 := stepPrecFormula ts' ti' tec tx ty
    let c7 := stepRfindFormula ts' ti' tec tx ty
    (betaTripleFormula ts' ti' tec tx ty).conj
      (c0.disj (c1.disj (c2.disj (c3.disj (c4.disj (c5.disj (c6.disj c7))))))))))

private lemma isDelta0_stepValidFormula : IsDelta0 stepValidFormula := by
  refine .bEx _ (.bEx _ (.bEx _ ((isDelta0_betaTripleFormula _ _ _ _ _).conj ?_)))
  refine IsDelta0.disj ((IsDelta0.eq _ _).conj (.eq _ _)) ?_
  refine IsDelta0.disj ((IsDelta0.eq _ _).conj (.eq _ _)) ?_
  refine IsDelta0.disj ((IsDelta0.eq _ _).conj (.bEx _ (isDelta0_pairEqFormula _ _ _))) ?_
  refine IsDelta0.disj ((IsDelta0.eq _ _).conj (.bEx _ (isDelta0_pairEqFormula _ _ _))) ?_
  refine IsDelta0.disj (.bEx _ (.bEx _ (.bEx _ (.bEx _
    ((isDelta0_isCodeTag2Formula 4 _ _ _).conj ((isDelta0_callBeforeFormula _ _ _ _ _).conj
      ((isDelta0_callBeforeFormula _ _ _ _ _).conj (isDelta0_pairEqFormula _ _ _)))))))) ?_
  refine IsDelta0.disj (.bEx _ (.bEx _ (.bEx _
    ((isDelta0_isCodeTag2Formula 6 _ _ _).conj ((isDelta0_callBeforeFormula _ _ _ _ _).conj
      (isDelta0_callBeforeFormula _ _ _ _ _)))))) ?_
  refine IsDelta0.disj (.bEx _ (.bEx _ ((isDelta0_isCodeTag2Formula 5 _ _ _).conj
    (IsDelta0.disj
      (.bEx _ ((isDelta0_pairEqFormula _ _ _).conj (isDelta0_callBeforeFormula _ _ _ _ _)))
      (.bEx _ (.bEx _ (.bEx _ ((isDelta0_pairEqFormula _ _ _).conj
        ((isDelta0_callBeforePair2Formula _ _ _ _ _ _).conj
          (isDelta0_callBeforePair3Formula _ _ _ _ _ _ _)))))))))) ?_
  exact .bEx _ (.bEx _ (.bEx _ ((IsDelta0.eq _ _).conj
    ((isDelta0_pairEqFormula _ _ _).conj
      (IsDelta0.disj ((isDelta0_callBeforeFormula _ _ _ _ _).conj (.eq _ _))
        (.bEx _ ((IsDelta0.le _ _).conj
          ((isDelta0_callBeforeFormula _ _ _ _ _).conj
            (isDelta0_callBeforePair2Formula _ _ _ _ _ _)))))))))

private def StepValid (s i : ℕ) : Prop :=
  stepValidFormula.Holds (Fin.cases i (fun _ ↦ s))

/-- Kleene normal-form `Δ₀` matrix `codeEvalDelta0(ec, x, y, w)` (`ArithFormula 4` with
`env 3 = ec`, `env 2 = x`, `env 1 = y`, `env 0 = w`). -/
def codeEvalDelta0 : ArithFormula 4 :=
  let tec : ArithTerm 4 := .var (Fin.succ (Fin.succ (Fin.succ 0)))
  let tx : ArithTerm 4 := .var (Fin.succ (Fin.succ 0))
  let ty : ArithTerm 4 := .var (Fin.succ 0)
  let tw : ArithTerm 4 := .var 0
  .bEx tw (.bEx tw.weaken (
    let tec' : ArithTerm 6 := tec.weaken.weaken
    let tx' : ArithTerm 6 := tx.weaken.weaken
    let ty' : ArithTerm 6 := ty.weaken.weaken
    let tw' : ArithTerm 6 := tw.weaken.weaken
    let tL : ArithTerm 6 := .var (Fin.succ 0)
    let ts : ArithTerm 6 := .var 0
    let allSteps : ArithFormula 6 :=
      .bAll tL ((ArithFormula.lt (.var 0) tL.weaken).imp
        (stepValidFormula.subst (Fin.cases (.var 0) (fun _ ↦ ts.weaken))))
    let finalHit : ArithFormula 6 :=
      .bEx tL ((ArithFormula.lt (.var 0) tL.weaken).conj
        (betaTripleFormula ts.weaken (.var 0) tec'.weaken tx'.weaken ty'.weaken))
    (pairEqFormula tL ts tw').conj (allSteps.conj finalHit)))

/-- `codeEvalDelta0` is `Δ₀`. -/
theorem isDelta0_codeEvalDelta0 : IsDelta0 codeEvalDelta0 := by
  refine .bEx _ (.bEx _ ((isDelta0_pairEqFormula _ _ _).conj (IsDelta0.conj ?_ ?_)))
  · exact .bAll _ ((IsDelta0.lt _ _).imp (isDelta0_stepValidFormula.subst _))
  · exact .bEx _ ((IsDelta0.lt _ _).conj (isDelta0_betaTripleFormula _ _ _ _ _))

/-- `Σ₁` formula `codeEvalFormula(ec, x, y)` (`ArithFormula 3` with `env 2 = ec`, `env 1 = x`,
`env 0 = y`) expressing `y ∈ (Nat.Partrec.Code.ofNatCode ec).eval x`. -/
def codeEvalFormula : ArithFormula 3 :=
  codeEvalDelta0.ex

/-- `codeEvalFormula` is `Σ₁`. -/
theorem isSigma1_codeEvalFormula : IsSigma1 codeEvalFormula :=
  .ex (.of_delta0 isDelta0_codeEvalDelta0)

private lemma ofNatCode_of_encodeCode_eq {c : Nat.Partrec.Code} {k : ℕ}
    (h : c.encodeCode = k) : Nat.Partrec.Code.ofNatCode k = c := by
  have henc : Encodable.encode c = k := h
  simpa only [← Nat.Partrec.Code.ofNatCode_eq] using
    (congrArg (Denumerable.ofNat Nat.Partrec.Code) henc).symm.trans (Denumerable.ofNat_encode c)

private lemma encodeCode_ofNatCode (e : ℕ) :
    (Nat.Partrec.Code.ofNatCode e).encodeCode = e := by
  rw [← Nat.Partrec.Code.ofNatCode_eq]
  exact Denumerable.encode_ofNat (α := Nat.Partrec.Code) e

private lemma ofNatCode_pair_code (ef eg : ℕ) :
    Nat.Partrec.Code.ofNatCode (4 * Nat.pair ef eg + 4) =
      .pair (Nat.Partrec.Code.ofNatCode ef) (Nat.Partrec.Code.ofNatCode eg) :=
  ofNatCode_of_encodeCode_eq <| by
    simp only [Nat.Partrec.Code.encodeCode, encodeCode_ofNatCode]; omega

private lemma ofNatCode_comp_code (ef eg : ℕ) :
    Nat.Partrec.Code.ofNatCode (4 * Nat.pair ef eg + 6) =
      .comp (Nat.Partrec.Code.ofNatCode ef) (Nat.Partrec.Code.ofNatCode eg) :=
  ofNatCode_of_encodeCode_eq <| by
    simp only [Nat.Partrec.Code.encodeCode, encodeCode_ofNatCode]; omega

private lemma ofNatCode_prec_code (ef eg : ℕ) :
    Nat.Partrec.Code.ofNatCode (4 * Nat.pair ef eg + 5) =
      .prec (Nat.Partrec.Code.ofNatCode ef) (Nat.Partrec.Code.ofNatCode eg) :=
  ofNatCode_of_encodeCode_eq <| by
    simp only [Nat.Partrec.Code.encodeCode, encodeCode_ofNatCode]; omega

private lemma ofNatCode_rfind_code (ef : ℕ) :
    Nat.Partrec.Code.ofNatCode (4 * ef + 7) =
      .rfind' (Nat.Partrec.Code.ofNatCode ef) :=
  ofNatCode_of_encodeCode_eq <| by
    simp only [Nat.Partrec.Code.encodeCode, encodeCode_ofNatCode]; omega

private lemma stepValid_sound {L s : ℕ} (hall : ∀ i < L, StepValid s i) :
    ∀ i < L, ∀ ec x y, Nat.beta s i = Nat.pair ec (Nat.pair x y) →
      y ∈ (Nat.Partrec.Code.ofNatCode ec).eval x := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hiL ec x y hbeta
    have hstep := hall i hiL
    unfold StepValid stepValidFormula at hstep
    rw [ArithFormula.holds_bEx] at hstep
    obtain ⟨ec₀, _, hstep⟩ := hstep
    rw [ArithFormula.holds_bEx] at hstep
    obtain ⟨x₀, _, hstep⟩ := hstep
    rw [ArithFormula.holds_bEx] at hstep
    obtain ⟨y₀, _, hstep⟩ := hstep
    rw [ArithFormula.holds_conj, holds_betaTripleFormula] at hstep
    obtain ⟨hb₀, hbranches⟩ := hstep
    simp only [ArithTerm.eval_var, Fin.cases_zero, Fin.cases_succ] at hb₀
    have hinj : ec₀ = ec ∧ x₀ = x ∧ y₀ = y := by
      rw [hbeta] at hb₀
      have h1 := congrArg Nat.unpair hb₀
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
      have h2 := congrArg Nat.unpair h1.2
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
      exact ⟨h1.1.symm, h2.1.symm, h2.2.symm⟩
    rcases hinj with ⟨rfl, rfl, rfl⟩
    simp only [ArithFormula.holds_disj] at hbranches
    rcases hbranches with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · simp only [ArithFormula.holds_conj, ArithFormula.holds_eq, ArithTerm.eval_var,
        ArithTerm.eval_numeral, Fin.cases_zero, Fin.cases_succ] at h0
      rcases h0 with ⟨rfl, rfl⟩
      simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval, pure, PFun.pure]
    · simp only [ArithFormula.holds_conj, ArithFormula.holds_eq, ArithTerm.eval_var,
        ArithTerm.eval_succ, ArithTerm.eval_numeral, Fin.cases_zero, Fin.cases_succ] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval]
    · simp only [ArithFormula.holds_conj, ArithFormula.holds_bEx, holds_pairEqFormula,
        ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
        Fin.cases_zero, Fin.cases_succ] at h2
      rcases h2 with ⟨rfl, b, _, hpair⟩
      rw [← hpair]
      simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval]
    · simp only [ArithFormula.holds_conj, ArithFormula.holds_bEx, holds_pairEqFormula,
        ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
        Fin.cases_zero, Fin.cases_succ] at h3
      rcases h3 with ⟨rfl, a, _, hpair⟩
      rw [← hpair]
      simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval]
    · simp only [stepPairFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
        holds_isCodeTag2Formula, holds_callBeforeFormula, holds_pairEqFormula,
        ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ] at h4
      obtain ⟨ef, _, eg, _, y₁, _, y₂, _, hec, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, hy⟩ := h4
      rw [hec, ofNatCode_pair_code, ← hy]
      have hy₁ := ih j₁ hj₁ (lt_trans hj₁ hiL) ef x₀ y₁ hb₁
      have hy₂ := ih j₂ hj₂ (lt_trans hj₂ hiL) eg x₀ y₂ hb₂
      simp only [Nat.Partrec.Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map,
        Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    · simp only [stepCompFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
        holds_isCodeTag2Formula, holds_callBeforeFormula,
        ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ] at h5
      obtain ⟨ef, _, eg, _, z, _, hec, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩ := h5
      rw [hec, ofNatCode_comp_code]
      have hz := ih j₁ hj₁ (lt_trans hj₁ hiL) eg x₀ z hb₁
      have hy := ih j₂ hj₂ (lt_trans hj₂ hiL) ef z y₀ hb₂
      exact Part.mem_bind hz hy
    · simp only [stepPrecFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
        ArithFormula.holds_disj, holds_isCodeTag2Formula, holds_pairEqFormula,
        holds_callBeforeFormula, holds_callBeforePair2Formula, holds_callBeforePair3Formula,
        ArithTerm.eval_var, ArithTerm.eval_succ, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
        Fin.cases_zero, Fin.cases_succ] at h6
      obtain ⟨ef, _, eg, _, hec, hcases⟩ := h6
      rcases hcases with ⟨a, _, hx0, j₁, hj₁, hb₁⟩ |
          ⟨a, _, k, _, z, _, hxk, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
      · rw [hec, ofNatCode_prec_code, ← hx0, Nat.Partrec.Code.eval_prec_zero]
        exact ih j₁ hj₁ (lt_trans hj₁ hiL) ef a y₀ hb₁
      · have hz := ih j₁ hj₁ (lt_trans hj₁ hiL) ec₀ (Nat.pair a k) z hb₁
        have hy := ih j₂ hj₂ (lt_trans hj₂ hiL) eg (Nat.pair a (Nat.pair k z)) y₀ hb₂
        rw [hec, ofNatCode_prec_code] at hz ⊢
        rw [← hxk, Nat.Partrec.Code.eval_prec_succ]
        exact Part.mem_bind hz hy
    · simp only [stepRfindFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
        ArithFormula.holds_disj, holds_pairEqFormula, holds_callBeforeFormula,
        holds_callBeforePair2Formula, ArithFormula.holds_eq, ArithFormula.holds_le,
        ArithTerm.eval_var, ArithTerm.eval_succ, ArithTerm.eval_add, ArithTerm.eval_mul,
        ArithTerm.eval_weaken, ArithTerm.eval_numeral,
        Fin.cases_zero, Fin.cases_succ] at h7
      obtain ⟨ef, _, a, _, k, _, hec, hxk, hcases⟩ := h7
      let p : ℕ → ℕ →. Bool := fun m n ↦
        Part.map (fun v ↦ decide (v = 0))
          ((Nat.Partrec.Code.ofNatCode ef).eval (Nat.pair a (n + m)))
      rcases hcases with ⟨⟨j₁, hj₁, hb₁⟩, hyk⟩ | ⟨z, _, hz1, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
      · have h0 := ih j₁ hj₁ (lt_trans hj₁ hiL) ef (Nat.pair a k) 0 (hxk ▸ hb₁)
        rw [hec, ofNatCode_rfind_code, ← hxk, hyk]
        dsimp only [Nat.Partrec.Code.eval, Nat.unpaired]
        rw [Nat.unpair_pair]
        simp only [Part.map_eq_map]
        have hrf : 0 ∈ Nat.rfind (p k) :=
          (@Nat.mem_rfind (p k) 0).mpr
            ⟨by simpa only [p, Nat.zero_add, decide_true] using
                Part.mem_map (fun v ↦ decide (v = 0)) h0,
             fun {m} hm ↦ (Nat.not_lt_zero m hm).elim⟩
        have hmapped := Part.mem_map (· + k) hrf
        dsimp only [p] at hmapped
        rwa [Nat.zero_add] at hmapped
      · have hz := ih j₁ hj₁ (lt_trans hj₁ hiL) ef (Nat.pair a k) z (hxk ▸ hb₁)
        have hy := ih j₂ hj₂ (lt_trans hj₂ hiL) ec₀ (Nat.pair a (k + 1)) y₀ hb₂
        rw [hec, ofNatCode_rfind_code] at hy ⊢
        rw [← hxk]
        dsimp only [Nat.Partrec.Code.eval, Nat.unpaired] at hy ⊢
        rw [Nat.unpair_pair] at hy ⊢
        simp only [Part.map_eq_map] at hy ⊢
        obtain ⟨n₀, hn₀_mem, rfl⟩ := (Part.mem_map_iff (· + (k + 1))).mp hy
        obtain ⟨hn₀, hmin⟩ := (@Nat.mem_rfind (p (k + 1)) n₀).mp hn₀_mem
        have hrf : n₀ + 1 ∈ Nat.rfind (p k) := by
          refine (@Nat.mem_rfind (p k) (n₀ + 1)).mpr ⟨?_, fun {m} hm ↦ ?_⟩
          · simpa only [p, Nat.add_assoc, Nat.add_comm 1 k] using hn₀
          · rcases m with _ | m
            · have hm0 : decide (z = 0) = false := decide_eq_false (by omega)
              simpa only [p, Nat.zero_add, hm0] using
                Part.mem_map (fun v ↦ decide (v = 0)) hz
            · have hm' := hmin (Nat.lt_of_succ_lt_succ hm)
              simpa only [p, Nat.add_assoc, Nat.add_comm 1 k] using hm'
        have hmapped := Part.mem_map (· + k) hrf
        dsimp only [p] at hmapped
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hmapped

private def ListStepValid (l : List ℕ) (i : ℕ) (hi : i < l.length) : Prop :=
  let e := l[i]
  let ec := e.unpair.1
  let x := e.unpair.2.unpair.1
  let y := e.unpair.2.unpair.2
  e = Nat.pair ec (Nat.pair x y) ∧ (
    (ec = 0 ∧ y = 0) ∨
    (ec = 1 ∧ y = x + 1) ∨
    (ec = 2 ∧ ∃ b ≤ x, Nat.pair y b = x) ∨
    (ec = 3 ∧ ∃ a ≤ x, Nat.pair a y = x) ∨
    (∃ ef eg y₁ y₂, ec = 4 * Nat.pair ef eg + 4 ∧ Nat.pair y₁ y₂ = y ∧
      (∃ (j₁ : ℕ) (hj₁ : j₁ < i),
        l[j₁]'(lt_trans hj₁ hi) = Nat.pair ef (Nat.pair x y₁)) ∧
      (∃ (j₂ : ℕ) (hj₂ : j₂ < i),
        l[j₂]'(lt_trans hj₂ hi) = Nat.pair eg (Nat.pair x y₂))) ∨
    (∃ ef eg z, ec = 4 * Nat.pair ef eg + 6 ∧
      (∃ (j₁ : ℕ) (hj₁ : j₁ < i),
        l[j₁]'(lt_trans hj₁ hi) = Nat.pair eg (Nat.pair x z)) ∧
      (∃ (j₂ : ℕ) (hj₂ : j₂ < i),
        l[j₂]'(lt_trans hj₂ hi) = Nat.pair ef (Nat.pair z y))) ∨
    (∃ ef eg, ec = 4 * Nat.pair ef eg + 5 ∧
      ((∃ a ≤ x, Nat.pair a 0 = x ∧
          ∃ (j₁ : ℕ) (hj₁ : j₁ < i),
            l[j₁]'(lt_trans hj₁ hi) = Nat.pair ef (Nat.pair a y)) ∨
       (∃ a ≤ x, ∃ k ≤ x, ∃ z, Nat.pair a (k + 1) = x ∧
          (∃ (j₁ : ℕ) (hj₁ : j₁ < i),
            l[j₁]'(lt_trans hj₁ hi) = Nat.pair ec (Nat.pair (Nat.pair a k) z)) ∧
          (∃ (j₂ : ℕ) (hj₂ : j₂ < i),
            l[j₂]'(lt_trans hj₂ hi) =
              Nat.pair eg (Nat.pair (Nat.pair a (Nat.pair k z)) y))))) ∨
    (∃ ef, ec = 4 * ef + 7 ∧ ∃ a ≤ x, ∃ k ≤ x, Nat.pair a k = x ∧
      (((∃ (j₁ : ℕ) (hj₁ : j₁ < i),
          l[j₁]'(lt_trans hj₁ hi) = Nat.pair ef (Nat.pair x 0)) ∧ y = k) ∨
       (∃ z, 1 ≤ z ∧
          (∃ (j₁ : ℕ) (hj₁ : j₁ < i),
            l[j₁]'(lt_trans hj₁ hi) = Nat.pair ef (Nat.pair x z)) ∧
          (∃ (j₂ : ℕ) (hj₂ : j₂ < i),
            l[j₂]'(lt_trans hj₂ hi) =
              Nat.pair ec (Nat.pair (Nat.pair a (k + 1)) y))))))

private def ValidTraceList (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length), ListStepValid l i hi

private lemma validTraceList_stepValid (l : List ℕ) (hl : ValidTraceList l) :
    ∀ i < l.length, StepValid (Nat.unbeta l) i := by
  intro i hi
  let s := Nat.unbeta l
  have hbeta_eq : ∀ (j : ℕ) (hj : j < l.length), Nat.beta s j = l[j] :=
    fun j hj ↦ Nat.beta_unbeta_coe l ⟨j, hj⟩
  have hls := hl i hi
  dsimp only [ListStepValid] at hls
  obtain ⟨he_eq, hbr⟩ := hls
  set e := l[i]
  set ec := e.unpair.1
  set x := e.unpair.2.unpair.1
  set y := e.unpair.2.unpair.2
  have he_le : e ≤ s := by
    have hb := hbeta_eq i hi
    change l[i] ≤ s
    rw [← hb]
    exact beta_le_self s i
  have hec_le : ec ≤ s := le_trans (Nat.unpair_left_le e) he_le
  have hx_le : x ≤ s :=
    le_trans (Nat.unpair_left_le _) (le_trans (Nat.unpair_right_le e) he_le)
  have hy_le : y ≤ s :=
    le_trans (Nat.unpair_right_le _) (le_trans (Nat.unpair_right_le e) he_le)
  unfold StepValid stepValidFormula
  rw [ArithFormula.holds_bEx]
  refine ⟨ec, hec_le, ?_⟩
  rw [ArithFormula.holds_bEx]
  refine ⟨x, hx_le, ?_⟩
  rw [ArithFormula.holds_bEx]
  refine ⟨y, hy_le, ?_⟩
  rw [ArithFormula.holds_conj, holds_betaTripleFormula]
  refine ⟨by
    simp only [ArithTerm.eval_var, Fin.cases_zero, Fin.cases_succ]
    exact (hbeta_eq i hi).trans he_eq, ?_⟩
  simp only [ArithFormula.holds_disj]
  rcases hbr with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · refine Or.inl ?_
    simp only [ArithFormula.holds_conj, ArithFormula.holds_eq, ArithTerm.eval_var,
      ArithTerm.eval_numeral, Fin.cases_zero, Fin.cases_succ, h0.1, h0.2, and_self]
  · refine Or.inr (Or.inl ?_)
    simp only [ArithFormula.holds_conj, ArithFormula.holds_eq, ArithTerm.eval_var,
      ArithTerm.eval_succ, ArithTerm.eval_numeral, Fin.cases_zero, Fin.cases_succ, h1.1, h1.2,
      and_self]
  · refine Or.inr (Or.inr (Or.inl ?_))
    obtain ⟨hec, b, hb, hpair⟩ := h2
    simp only [ArithFormula.holds_conj, ArithFormula.holds_bEx, holds_pairEqFormula,
      ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
      Fin.cases_zero, Fin.cases_succ]
    exact ⟨hec, b, hb, hpair⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    obtain ⟨hec, a, ha, hpair⟩ := h3
    simp only [ArithFormula.holds_conj, ArithFormula.holds_bEx, holds_pairEqFormula,
      ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
      Fin.cases_zero, Fin.cases_succ]
    exact ⟨hec, a, ha, hpair⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    obtain ⟨ef, eg, y₁, y₂, hec, hy12, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩ := h4
    simp only [stepPairFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
      holds_isCodeTag2Formula, holds_callBeforeFormula, holds_pairEqFormula,
      ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ]
    have hef : ef ≤ ec := le_trans (Nat.left_le_pair ef eg) (by omega)
    have heg : eg ≤ ec := le_trans (Nat.right_le_pair ef eg) (by omega)
    exact ⟨ef, hef, eg, heg, y₁, hy12 ▸ Nat.left_le_pair y₁ y₂,
      y₂, hy12 ▸ Nat.right_le_pair y₁ y₂, hec,
      ⟨j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩,
      ⟨j₂, hj₂, (hbeta_eq j₂ (lt_trans hj₂ hi)).trans hb₂⟩, hy12⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    obtain ⟨ef, eg, z, hec, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩ := h5
    simp only [stepCompFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
      holds_isCodeTag2Formula, holds_callBeforeFormula,
      ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ]
    have hef : ef ≤ ec := le_trans (Nat.left_le_pair ef eg) (by omega)
    have heg : eg ≤ ec := le_trans (Nat.right_le_pair ef eg) (by omega)
    have hz_le : z ≤ s := by
      have hb := (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁
      exact le_trans (Nat.right_le_pair x z)
        (le_trans (Nat.right_le_pair eg _) (by rw [← hb]; exact beta_le_self s j₁))
    exact ⟨ef, hef, eg, heg, z, hz_le, hec,
      ⟨j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩,
      ⟨j₂, hj₂, (hbeta_eq j₂ (lt_trans hj₂ hi)).trans hb₂⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    obtain ⟨ef, eg, hec, hsub⟩ := h6
    simp only [stepPrecFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
      ArithFormula.holds_disj, holds_isCodeTag2Formula, holds_pairEqFormula,
      holds_callBeforeFormula, holds_callBeforePair2Formula, holds_callBeforePair3Formula,
      ArithTerm.eval_var, ArithTerm.eval_succ, ArithTerm.eval_weaken, ArithTerm.eval_numeral,
      Fin.cases_zero, Fin.cases_succ]
    have hef : ef ≤ ec := le_trans (Nat.left_le_pair ef eg) (by omega)
    have heg : eg ≤ ec := le_trans (Nat.right_le_pair ef eg) (by omega)
    refine ⟨ef, hef, eg, heg, hec, ?_⟩
    rcases hsub with ⟨a, ha, hx0, j₁, hj₁, hb₁⟩ |
        ⟨a, ha, k, hk, z, hxk, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
    · exact Or.inl ⟨a, ha, hx0, j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩
    · have hz_le : z ≤ s := by
        have hb := (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁
        exact le_trans (Nat.right_le_pair _ z)
          (le_trans (Nat.right_le_pair ec _) (by rw [← hb]; exact beta_le_self s j₁))
      exact Or.inr ⟨a, ha, k, hk, z, hz_le, hxk,
        ⟨j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩,
        ⟨j₂, hj₂, (hbeta_eq j₂ (lt_trans hj₂ hi)).trans hb₂⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    obtain ⟨ef, hec, a, ha, k, hk, hxk, hsub⟩ := h7
    simp only [stepRfindFormula, ArithFormula.holds_bEx, ArithFormula.holds_conj,
      ArithFormula.holds_disj, holds_pairEqFormula, holds_callBeforeFormula,
      holds_callBeforePair2Formula, ArithFormula.holds_eq, ArithFormula.holds_le,
      ArithTerm.eval_var, ArithTerm.eval_succ, ArithTerm.eval_add, ArithTerm.eval_mul,
      ArithTerm.eval_weaken, ArithTerm.eval_numeral,
      Fin.cases_zero, Fin.cases_succ]
    refine ⟨ef, by omega, a, ha, k, hk, hec, hxk, ?_⟩
    rcases hsub with ⟨⟨j₁, hj₁, hb₁⟩, hyk⟩ | ⟨z, hz1, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
    · exact Or.inl ⟨⟨j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩, hyk⟩
    · have hz_le : z ≤ s := by
        have hb := (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁
        exact le_trans (Nat.right_le_pair x z)
          (le_trans (Nat.right_le_pair ef _) (by rw [← hb]; exact beta_le_self s j₁))
      exact Or.inr ⟨z, hz_le, hz1,
        ⟨j₁, hj₁, (hbeta_eq j₁ (lt_trans hj₁ hi)).trans hb₁⟩,
        ⟨j₂, hj₂, (hbeta_eq j₂ (lt_trans hj₂ hi)).trans hb₂⟩⟩

private lemma listStepValid_prefix {l₁ l₂ : List ℕ} (hpre : l₁ <+: l₂)
    {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length)
    (hs : ListStepValid l₁ i hi₁) : ListStepValid l₂ i hi₂ := by
  obtain ⟨extra, rfl⟩ := hpre
  have hget : ∀ (j : ℕ) (hj : j < l₁.length),
      (l₁ ++ extra)[j]'(Nat.lt_of_lt_of_le hj (List.length_append ▸ Nat.le_add_right _ _)) =
        l₁[j] := fun j hj ↦ List.getElem_append_left hj
  dsimp only [ListStepValid] at hs ⊢
  simp only [hget i hi₁]
  refine ⟨hs.1, ?_⟩
  rcases hs.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    obtain ⟨ef, eg, y₁, y₂, hec, hy, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩ := h4
    exact ⟨ef, eg, y₁, y₂, hec, hy,
      ⟨j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩,
      ⟨j₂, hj₂, (hget j₂ (lt_trans hj₂ hi₁)).trans hb₂⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    obtain ⟨ef, eg, z, hec, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩ := h5
    exact ⟨ef, eg, z, hec,
      ⟨j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩,
      ⟨j₂, hj₂, (hget j₂ (lt_trans hj₂ hi₁)).trans hb₂⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    obtain ⟨ef, eg, hec, hsub⟩ := h6
    refine ⟨ef, eg, hec, ?_⟩
    rcases hsub with ⟨a, ha, hx0, j₁, hj₁, hb₁⟩ |
        ⟨a, ha, k, hk, z, hxk, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
    · exact Or.inl ⟨a, ha, hx0, j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩
    · exact Or.inr ⟨a, ha, k, hk, z, hxk,
        ⟨j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩,
        ⟨j₂, hj₂, (hget j₂ (lt_trans hj₂ hi₁)).trans hb₂⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    obtain ⟨ef, hec, a, ha, k, hk, hxk, hsub⟩ := h7
    refine ⟨ef, hec, a, ha, k, hk, hxk, ?_⟩
    rcases hsub with ⟨⟨j₁, hj₁, hb₁⟩, hyk⟩ | ⟨z, hz1, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩⟩
    · exact Or.inl ⟨⟨j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩, hyk⟩
    · exact Or.inr ⟨z, hz1,
        ⟨j₁, hj₁, (hget j₁ (lt_trans hj₁ hi₁)).trans hb₁⟩,
        ⟨j₂, hj₂, (hget j₂ (lt_trans hj₂ hi₁)).trans hb₂⟩⟩

private lemma evaln_exists_traceList :
    ∀ (fuel : ℕ) (c : Nat.Partrec.Code) (x y : ℕ) (acc : List ℕ),
      y ∈ Nat.Partrec.Code.evaln fuel c x → ValidTraceList acc →
      ∃ acc' : List ℕ, acc <+: acc' ∧ ValidTraceList acc' ∧
        ∃ (j : ℕ) (hj : j < acc'.length),
          acc'[j] = Nat.pair (Nat.Partrec.Code.encodeCode c) (Nat.pair x y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c x y _ h
    simp [Nat.Partrec.Code.evaln] at h
  | succ k ih =>
    intro c
    induction c with
    | zero =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.some.injEq, exists_const] at h
      rcases h with ⟨_, rfl⟩
      let e := Nat.pair 0 (Nat.pair x 0)
      refine ⟨acc ++ [e], List.prefix_append acc [e], ?_, acc.length, by simp,
        by simp [e, Nat.Partrec.Code.encodeCode]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append acc [e]) hlt hi (hacc i hlt)
      · dsimp only [ListStepValid]
        simp [e]
    | succ =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.some.injEq, exists_const] at h
      rcases h with ⟨_, rfl⟩
      let e := Nat.pair 1 (Nat.pair x (x + 1))
      refine ⟨acc ++ [e], List.prefix_append acc [e], ?_, acc.length, by simp,
        by simp [e, Nat.Partrec.Code.encodeCode]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append acc [e]) hlt hi (hacc i hlt)
      · dsimp only [ListStepValid]
        simp [e]
    | left =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.some.injEq, exists_const] at h
      rcases h with ⟨_, rfl⟩
      let e := Nat.pair 2 (Nat.pair x x.unpair.1)
      refine ⟨acc ++ [e], List.prefix_append acc [e], ?_, acc.length, by simp,
        by simp [e, Nat.Partrec.Code.encodeCode]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append acc [e]) hlt hi (hacc i hlt)
      · dsimp only [ListStepValid, e]
        simp only [List.getElem_append_right (le_refl acc.length), Nat.sub_self,
          List.getElem_cons_zero, Nat.unpair_pair, true_and]
        exact Or.inr (Or.inr (Or.inl ⟨x.unpair.2, Nat.unpair_right_le x, Nat.pair_unpair x⟩))
    | right =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', pure, Option.some.injEq, exists_const] at h
      rcases h with ⟨_, rfl⟩
      let e := Nat.pair 3 (Nat.pair x x.unpair.2)
      refine ⟨acc ++ [e], List.prefix_append acc [e], ?_, acc.length, by simp,
        by simp [e, Nat.Partrec.Code.encodeCode]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append acc [e]) hlt hi (hacc i hlt)
      · dsimp only [ListStepValid, e]
        simp only [List.getElem_append_right (le_refl acc.length), Nat.sub_self,
          List.getElem_cons_zero, Nat.unpair_pair, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨x.unpair.1, Nat.unpair_left_le x, Nat.pair_unpair x⟩)))
    | pair cf cg ihf ihg =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Seq.seq, Option.map_eq_map, Option.mem_def, bind,
        Option.bind_eq_some_iff, Option.guard_eq_some', Option.map_eq_some_iff,
        exists_exists_and_eq_and, exists_const] at h
      obtain ⟨_, y₁, hf, y₂, hg, rfl⟩ := h
      obtain ⟨acc₁, hpre₁, hval₁, j₁, hj₁, hb₁⟩ := ihf x y₁ acc hf hacc
      obtain ⟨acc₂, hpre₂, hval₂, j₂, hj₂, hb₂⟩ := ihg x y₂ acc₁ hg hval₁
      obtain ⟨ext₂, rfl⟩ := hpre₂
      set l₂ := acc₁ ++ ext₂ with hl₂_def
      have hj₁' : j₁ < l₂.length :=
        Nat.lt_of_lt_of_le hj₁ (by rw [hl₂_def, List.length_append]; exact Nat.le_add_right _ _)
      have hb₁' : l₂[j₁]'hj₁' =
          Nat.pair (Nat.Partrec.Code.encodeCode cf) (Nat.pair x y₁) := by
        simpa only [hl₂_def] using (List.getElem_append_left hj₁).trans hb₁
      let ec := Nat.Partrec.Code.encodeCode (cf.pair cg)
      let e := Nat.pair ec (Nat.pair x (Nat.pair y₁ y₂))
      refine ⟨l₂ ++ [e], hpre₁.trans ((List.prefix_append acc₁ ext₂).trans
        (List.prefix_append l₂ [e])), ?_,
        l₂.length, by simp, by simp [e, ec]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append l₂ [e]) hlt hi (hval₂ i hlt)
      · dsimp only [ListStepValid, e]
        simp only [List.getElem_append_right (le_refl l₂.length), Nat.sub_self,
          List.getElem_cons_zero, Nat.unpair_pair, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf.encodeCode, cg.encodeCode, y₁, y₂,
           by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
           rfl, ⟨j₁, hj₁', (List.getElem_append_left hj₁').trans hb₁'⟩,
           ⟨j₂, hj₂, (List.getElem_append_left hj₂).trans hb₂⟩⟩))))
    | comp cf cg ihf ihg =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_const] at h
      obtain ⟨_, z, hg, hf⟩ := h
      obtain ⟨acc₁, hpre₁, hval₁, j₁, hj₁, hb₁⟩ := ihg x z acc hg hacc
      obtain ⟨acc₂, hpre₂, hval₂, j₂, hj₂, hb₂⟩ := ihf z y acc₁ hf hval₁
      obtain ⟨ext₂, rfl⟩ := hpre₂
      set l₂ := acc₁ ++ ext₂ with hl₂_def
      have hj₁' : j₁ < l₂.length :=
        Nat.lt_of_lt_of_le hj₁ (by rw [hl₂_def, List.length_append]; exact Nat.le_add_right _ _)
      have hb₁' : l₂[j₁]'hj₁' =
          Nat.pair (Nat.Partrec.Code.encodeCode cg) (Nat.pair x z) := by
        simpa only [hl₂_def] using (List.getElem_append_left hj₁).trans hb₁
      let ec := Nat.Partrec.Code.encodeCode (cf.comp cg)
      let e := Nat.pair ec (Nat.pair x y)
      refine ⟨l₂ ++ [e], hpre₁.trans ((List.prefix_append acc₁ ext₂).trans
        (List.prefix_append l₂ [e])), ?_,
        l₂.length, by simp, by simp [e, ec]⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact listStepValid_prefix (List.prefix_append l₂ [e]) hlt hi (hval₂ i hlt)
      · dsimp only [ListStepValid, e]
        simp only [List.getElem_append_right (le_refl l₂.length), Nat.sub_self,
          List.getElem_cons_zero, Nat.unpair_pair, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf.encodeCode, cg.encodeCode, z, by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
           ⟨j₁, hj₁', (List.getElem_append_left hj₁').trans hb₁'⟩,
           ⟨j₂, hj₂, (List.getElem_append_left hj₂).trans hb₂⟩⟩)))))
    | prec cf cg ihf ihg =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', Nat.unpaired, exists_const] at h
      obtain ⟨_, hcases⟩ := h
      let ec := Nat.Partrec.Code.encodeCode (cf.prec cg)
      let e := Nat.pair ec (Nat.pair x y)
      rcases hm : x.unpair.2 with _ | m
      · rw [hm] at hcases
        obtain ⟨acc₁, hpre₁, hval₁, j₁, hj₁, hb₁⟩ := ihf x.unpair.1 y acc hcases hacc
        refine ⟨acc₁ ++ [e], hpre₁.trans (List.prefix_append acc₁ [e]), ?_,
          acc₁.length, by simp, by simp [e, ec]⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
        · exact listStepValid_prefix (List.prefix_append acc₁ [e]) hlt hi (hval₁ i hlt)
        · dsimp only [ListStepValid, e]
          simp only [List.getElem_append_right (le_refl acc₁.length), Nat.sub_self,
            List.getElem_cons_zero, Nat.unpair_pair, true_and]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨cf.encodeCode, cg.encodeCode, by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
             Or.inl ⟨x.unpair.1, Nat.unpair_left_le x, ?_,
               j₁, hj₁, (List.getElem_append_left hj₁).trans hb₁⟩⟩))))))
          have hp := Nat.pair_unpair x
          rwa [hm] at hp
      · rw [hm] at hcases
        simp only [Option.bind_eq_some_iff] at hcases
        obtain ⟨z, hrec, hg⟩ := hcases
        obtain ⟨acc₁, hpre₁, hval₁, j₁, hj₁, hb₁⟩ :=
          ih (cf.prec cg) (Nat.pair x.unpair.1 m) z acc hrec hacc
        obtain ⟨acc₂, hpre₂, hval₂, j₂, hj₂, hb₂⟩ :=
          ihg (Nat.pair x.unpair.1 (Nat.pair m z)) y acc₁ hg hval₁
        obtain ⟨ext₂, rfl⟩ := hpre₂
        set l₂ := acc₁ ++ ext₂ with hl₂_def
        have hj₁' : j₁ < l₂.length :=
          Nat.lt_of_lt_of_le hj₁ (by rw [hl₂_def, List.length_append]; exact Nat.le_add_right _ _)
        have hb₁' : l₂[j₁]'hj₁' =
            Nat.pair ec (Nat.pair (Nat.pair x.unpair.1 m) z) := by
          simpa only [hl₂_def] using (List.getElem_append_left hj₁).trans hb₁
        refine ⟨l₂ ++ [e], hpre₁.trans ((List.prefix_append acc₁ ext₂).trans
          (List.prefix_append l₂ [e])), ?_,
          l₂.length, by simp, by simp [e, ec]⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
        · exact listStepValid_prefix (List.prefix_append l₂ [e]) hlt hi (hval₂ i hlt)
        · dsimp only [ListStepValid, e]
          simp only [List.getElem_append_right (le_refl l₂.length), Nat.sub_self,
            List.getElem_cons_zero, Nat.unpair_pair, true_and]
          have hm_le : m ≤ x := by
            have := Nat.unpair_right_le x
            omega
          have hpair_x : Nat.pair x.unpair.1 (m + 1) = x := by
            have hp := Nat.pair_unpair x
            rwa [hm] at hp
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨cf.encodeCode, cg.encodeCode, by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
             Or.inr ⟨x.unpair.1, Nat.unpair_left_le x, m, hm_le, z, hpair_x,
               ⟨j₁, hj₁', (List.getElem_append_left hj₁').trans hb₁'⟩,
               ⟨j₂, hj₂, (List.getElem_append_left hj₂).trans hb₂⟩⟩⟩))))))
    | rfind' cf ihf =>
      intro x y acc h hacc
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', Nat.unpaired, Nat.pair_unpair, exists_const] at h
      obtain ⟨_, z, hf, hrest⟩ := h
      let ec := Nat.Partrec.Code.encodeCode cf.rfind'
      let e := Nat.pair ec (Nat.pair x y)
      obtain ⟨acc₁, hpre₁, hval₁, j₁, hj₁, hb₁⟩ := ihf x z acc hf hacc
      by_cases hz0 : z = 0
      · subst z
        simp only [↓reduceIte, pure, Option.some.injEq] at hrest
        subst hrest
        refine ⟨acc₁ ++ [e], hpre₁.trans (List.prefix_append acc₁ [e]), ?_,
          acc₁.length, by simp, by simp [e, ec]⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
        · exact listStepValid_prefix (List.prefix_append acc₁ [e]) hlt hi (hval₁ i hlt)
        · dsimp only [ListStepValid, e]
          simp only [List.getElem_append_right (le_refl acc₁.length), Nat.sub_self,
            List.getElem_cons_zero, Nat.unpair_pair, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨cf.encodeCode, by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
             x.unpair.1, Nat.unpair_left_le x, x.unpair.2, Nat.unpair_right_le x,
             Nat.pair_unpair x,
             Or.inl ⟨⟨j₁, hj₁, (List.getElem_append_left hj₁).trans hb₁⟩, rfl⟩⟩))))))
      · simp only [hz0, ↓reduceIte] at hrest
        obtain ⟨acc₂, hpre₂, hval₂, j₂, hj₂, hb₂⟩ :=
          ih cf.rfind' (Nat.pair x.unpair.1 (x.unpair.2 + 1)) y acc₁ hrest hval₁
        obtain ⟨ext₂, rfl⟩ := hpre₂
        set l₂ := acc₁ ++ ext₂ with hl₂_def
        have hj₁' : j₁ < l₂.length :=
          Nat.lt_of_lt_of_le hj₁ (by rw [hl₂_def, List.length_append]; exact Nat.le_add_right _ _)
        have hb₁' : l₂[j₁]'hj₁' =
            Nat.pair cf.encodeCode (Nat.pair x z) := by
          simpa only [hl₂_def] using (List.getElem_append_left hj₁).trans hb₁
        refine ⟨l₂ ++ [e], hpre₁.trans ((List.prefix_append acc₁ ext₂).trans
          (List.prefix_append l₂ [e])), ?_,
          l₂.length, by simp, by simp [e, ec]⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
        · exact listStepValid_prefix (List.prefix_append l₂ [e]) hlt hi (hval₂ i hlt)
        · dsimp only [ListStepValid, e]
          simp only [List.getElem_append_right (le_refl l₂.length), Nat.sub_self,
            List.getElem_cons_zero, Nat.unpair_pair, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨cf.encodeCode, by simp [ec, Nat.Partrec.Code.encodeCode]; omega,
             x.unpair.1, Nat.unpair_left_le x, x.unpair.2, Nat.unpair_right_le x,
             Nat.pair_unpair x,
             Or.inr ⟨z, Nat.pos_of_ne_zero hz0,
               ⟨j₁, hj₁', (List.getElem_append_left hj₁').trans hb₁'⟩,
               ⟨j₂, hj₂, (List.getElem_append_left hj₂).trans hb₂⟩⟩⟩))))))

/-- `codeEvalDelta0` characterizes `Nat.Partrec.Code.eval` traces in `ℕ`. -/
theorem holds_exists_codeEvalDelta0 (c : Nat.Partrec.Code) (x y : ℕ) :
    (∃ w : ℕ, codeEvalDelta0.Holds
      (Fin.cases w (Fin.cases y (Fin.cases x (fun _ ↦ c.encodeCode))))) ↔
      y ∈ c.eval x := by
  constructor
  · rintro ⟨w, hw⟩
    unfold codeEvalDelta0 at hw
    rw [ArithFormula.holds_bEx] at hw
    obtain ⟨L, _, hw⟩ := hw
    rw [ArithFormula.holds_bEx] at hw
    obtain ⟨s, _, hw⟩ := hw
    rw [ArithFormula.holds_conj, ArithFormula.holds_conj] at hw
    obtain ⟨_, hall_raw, hhit⟩ := hw
    rw [ArithFormula.holds_bAll] at hall_raw
    have hall : ∀ i < L, StepValid s i := by
      intro i hi
      have h1 := hall_raw i (le_of_lt hi)
      simp only [ArithFormula.holds_imp, ArithFormula.holds_lt, ArithFormula.holds_subst,
        ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ] at h1
      unfold StepValid
      convert h1 hi using 1
      funext j
      exact Fin.cases rfl (fun k ↦ Fin.cases rfl (fun r ↦ Fin.elim0 r) k) j
    rw [ArithFormula.holds_bEx] at hhit
    obtain ⟨i₀, _, hhit⟩ := hhit
    rw [ArithFormula.holds_conj, holds_betaTripleFormula, ArithFormula.holds_lt] at hhit
    simp only [ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ] at hhit
    have hmem := stepValid_sound hall i₀ hhit.1 c.encodeCode x y hhit.2
    rwa [ofNatCode_of_encodeCode_eq rfl] at hmem
  · intro hmem
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    have hnil : ValidTraceList [] := fun _ h ↦ (Nat.not_lt_zero _ h).elim
    obtain ⟨l, _, hval, j₀, hj₀, hb₀⟩ := evaln_exists_traceList fuel c x y [] hfuel hnil
    let L := l.length
    let s := Nat.unbeta l
    let w := Nat.pair L s
    refine ⟨w, ?_⟩
    unfold codeEvalDelta0
    rw [ArithFormula.holds_bEx]
    refine ⟨L, Nat.left_le_pair L s, ?_⟩
    rw [ArithFormula.holds_bEx]
    refine ⟨s, by simp only [ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero,
      w, Nat.right_le_pair], ?_⟩
    rw [ArithFormula.holds_conj, ArithFormula.holds_conj]
    refine ⟨by simp only [holds_pairEqFormula, ArithTerm.eval_var, ArithTerm.eval_weaken,
      Fin.cases_zero, Fin.cases_succ, w], ?_, ?_⟩
    · rw [ArithFormula.holds_bAll]
      intro i _
      simp only [ArithFormula.holds_imp, ArithFormula.holds_lt, ArithFormula.holds_subst,
        ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ]
      intro hiL
      have hst := validTraceList_stepValid l hval i hiL
      unfold StepValid at hst
      convert hst using 1
      funext r
      exact Fin.cases rfl (fun k ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) k) r
    · rw [ArithFormula.holds_bEx]
      refine ⟨j₀, le_of_lt hj₀, ?_⟩
      rw [ArithFormula.holds_conj, holds_betaTripleFormula, ArithFormula.holds_lt]
      simp only [ArithTerm.eval_var, ArithTerm.eval_weaken, Fin.cases_zero, Fin.cases_succ]
      exact ⟨hj₀, (Nat.beta_unbeta_coe l ⟨j₀, hj₀⟩).trans hb₀⟩

/-- `codeEvalFormula` defines the graph of `Nat.Partrec.Code.eval` in `ℕ`. -/
theorem holds_codeEvalFormula (c : Nat.Partrec.Code) (x y : ℕ) :
    codeEvalFormula.Holds (Fin.cases y (Fin.cases x (fun _ ↦ c.encodeCode))) ↔
      y ∈ c.eval x := by
  rw [codeEvalFormula, ArithFormula.holds_ex]
  exact holds_exists_codeEvalDelta0 c x y

end PaperLib.Logic.Arithmetic
