/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Probabilistic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Deterministic PFA Evaluation, Subprobability Summability, and Consistency

This module establishes partial-run evaluation identities for canonical deterministic probabilistic
finite automata (`Automata.PFA.ofDet`), subprobability summability for arbitrary probabilistic
finite automata (`Automata.PFA`), Vidal et al.'s consistency theorem proving that any probabilistic
finite automaton whose states are all useful defines a normalized probability distribution over
finite words (`∑' x : List α, A.wordProb x = 1`), and two-state deterministic witnesses showing that
useful-state coverage is both achievable and sharp.

## Main definitions

* `Automata.PFA.twoStateConsistent`: consistent two-state deterministic PFA over `Bool` and `Fin 2`.
* `Automata.PFA.twoStateInconsistent`: inconsistent two-state deterministic PFA over `Bool` and
  `Fin 2` with a non-useful absorbing loop state.

## Main results

* `Automata.PFA.wordProb_ofDet`, `Automata.PFA.isUseful_ofDet_of_evalOpt`: word-probability
  evaluation and useful-state criterion for canonical deterministic PFAs built via
  `Automata.PFA.ofDet`.
* `Automata.PFA.summable_wordProb`, `Automata.PFA.tsum_wordProb_le_one`,
  `Automata.PFA.isConsistent_of_forall_isUseful`: subprobability summability, total-mass bound
  `∑' x : List α, A.wordProb x ≤ 1`, and consistency when every state in `Q` is useful.
* `Automata.PFA.isDPFA_twoStateConsistent`, `Automata.PFA.forall_isUseful_twoStateConsistent`,
  `Automata.PFA.isConsistent_twoStateConsistent`: verification that `twoStateConsistent` is
  deterministic, has only useful states, and is consistent.
* `Automata.PFA.isDPFA_twoStateInconsistent`, `Automata.PFA.not_isUseful_twoStateInconsistent`,
  `Automata.PFA.not_isConsistent_twoStateInconsistent`: verification that
  `twoStateInconsistent` is deterministic, fails useful-state coverage at state `1`, and is not
  consistent (having total word mass `1 / 2`).

## References

* E. Vidal, F. Thollard, C. de la Higuera, F. Casacuberta, and R. C. Carrasco,
  *Probabilistic finite-state machines — Part I*, IEEE Trans. Pattern Anal. Mach. Intell. **27**
  (2005), no. 7, 1013–1025.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Math. Soc. Student Texts **88**, Cambridge University Press,
  doi:10.1017/9781316588246, ISBN 978-1-107-15235-9.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* MohammadJavad Vaez, Marjan Kaedi, Mahdi Kalbasi, *Random generation of group elements using
  combinatorial group theory and automata theory, along with a hardware example*,
  arXiv:2311.16347 (2023) (source licensed under CC BY 4.0).

## Tags

probabilistic finite automata, deterministic PFA, consistency, useful states, subprobability
-/

public section

namespace Automata

namespace PFA

section DetRunHelpers

variable {α Q : Type*}

private def detRunStates (step : Q → α → Option Q) : Q → (w : List α) → Fin (w.length + 1) → Q
  | q, [], _ => q
  | q, a :: w, i => Fin.cases q (fun j ↦ detRunStates step ((step q a).getD q) w j) i

private lemma detRunStates_zero (step : Q → α → Option Q) (q : Q) :
    ∀ w : List α, detRunStates step q w 0 = q
  | [] => rfl
  | _ :: _ => rfl

private lemma detRunStates_last_of_evalOpt {step : Q → α → Option Q} :
    ∀ {w : List α} {q r : Q}, evalOpt step q w = some r →
      detRunStates step q w (Fin.last w.length) = r
  | [], q, r, hw => by
    simp only [evalOpt_nil, Option.some.injEq] at hw
    exact hw
  | a :: w, q, r, hw => by
    cases hqa : step q a with
    | none => simp [hqa] at hw
    | some q₁ =>
      simp only [evalOpt_cons, hqa, Option.bind_some] at hw
      have hlast : Fin.last ((a :: w).length) = (Fin.last w.length).succ := rfl
      rw [hlast]
      simp only [detRunStates, Fin.cases_succ, hqa, Option.getD_some]
      exact detRunStates_last_of_evalOpt hw

private lemma detRunStates_append_length {step : Q → α → Option Q} :
    ∀ {u : List α} {q₀ q : Q} (v : List α), evalOpt step q₀ u = some q →
      detRunStates step q₀ (u ++ v) ⟨u.length, by simp⟩ = q
  | [], q₀, q, v, hu => by
    simp only [evalOpt_nil, Option.some.injEq] at hu
    subst hu
    exact detRunStates_zero step q₀ v
  | a :: u, q₀, q, v, hu => by
    cases hqa : step q₀ a with
    | none => simp [hqa] at hu
    | some q₁ =>
      simp only [evalOpt_cons, hqa, Option.bind_some] at hu
      have hidx : (⟨(a :: u).length, by simp⟩ : Fin (((a :: u) ++ v).length + 1)) =
          (⟨u.length, by simp⟩ : Fin ((u ++ v).length + 1)).succ := by ext; rfl
      change detRunStates step q₀ (a :: (u ++ v)) ⟨(a :: u).length, by simp⟩ = q
      rw [hidx]
      simp only [detRunStates, Fin.cases_succ, hqa, Option.getD_some]
      exact detRunStates_append_length v hu

end DetRunHelpers

section TailAndDetEval

variable {α Q : Type*} [Fintype α] [Fintype Q]

private def stateTailProb (A : PFA α Q) (x : List α) (s : Fin (x.length + 1) → Q) : ℝ :=
  (∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ)) *
    A.final (s (Fin.last x.length))

private lemma stateSeqProb_eq_init_mul_stateTailProb (A : PFA α Q) (x : List α)
    (s : Fin (x.length + 1) → Q) :
    A.stateSeqProb x s = A.init (s 0) * stateTailProb A x s := by
  rw [stateSeqProb_def, stateTailProb, mul_assoc]

private lemma stateTailProb_cons (A : PFA α Q) (a : α) (y : List α) (q : Q)
    (t : Fin (y.length + 1) → Q) :
    stateTailProb A (a :: y) (Fin.cons q t) = A.trans q a (t 0) * stateTailProb A y t := by
  let s : Fin (y.length + 2) → Q := Fin.cons q t
  dsimp only [stateTailProb]
  have hprod :
      (∏ j : Fin (a :: y).length, A.trans (s j.castSucc) ((a :: y)[j]) (s j.succ)) =
      A.trans q a (t 0) * ∏ i : Fin y.length, A.trans (t i.castSucc) (y[i]) (t i.succ) := by
    change (∏ j : Fin (y.length + 1), A.trans (s j.castSucc) ((a :: y)[j]) (s j.succ)) = _
    rw [Fin.prod_univ_succ]
    congr 1
  have hlast : s (Fin.last (a :: y).length) = t (Fin.last y.length) := rfl
  change (∏ j : Fin (a :: y).length, A.trans (s j.castSucc) ((a :: y)[j]) (s j.succ)) *
      A.final (s (Fin.last (a :: y).length)) = _
  rw [hprod, hlast, mul_assoc]

private def wordProbFrom (A : PFA α Q) : Q → List α → ℝ
  | q, [] => A.final q
  | q, a :: y => ∑ q' : Q, A.trans q a q' * wordProbFrom A q' y

private lemma sum_stateTailProb_cons_eq_wordProbFrom (A : PFA α Q) :
    ∀ (x : List α) (q : Q),
      (∑ u : Fin x.length → Q, stateTailProb A x (Fin.cons q u)) = wordProbFrom A q x
  | [], q => by
    have huniq : Unique (Fin 0 → Q) := inferInstance
    rw [Fintype.sum_unique]
    simp [stateTailProb, wordProbFrom]
  | a :: y, q => by
    simp_rw [stateTailProb_cons]
    change (∑ u : Fin (y.length + 1) → Q, A.trans q a (u 0) * stateTailProb A y u) =
      wordProbFrom A q (a :: y)
    rw [← (Fin.consEquiv (fun _ : Fin (y.length + 1) ↦ Q)).sum_comp]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_stateTailProb_cons_eq_wordProbFrom A y]
    rfl

private lemma wordProb_eq_sum_init_mul_wordProbFrom (A : PFA α Q) (x : List α) :
    A.wordProb x = ∑ q : Q, A.init q * wordProbFrom A q x := by
  rw [wordProb_def]
  simp_rw [stateSeqProb_eq_init_mul_stateTailProb]
  rw [← (Fin.consEquiv (fun _ : Fin (x.length + 1) ↦ Q)).sum_comp]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_stateTailProb_cons_eq_wordProbFrom]

private lemma wordProbFrom_ofDet {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg : ∀ q a, 0 ≤ transProb q a}
    {htrans_none : ∀ q a, step q a = none → transProb q a = 0}
    {hfinal_nonneg : ∀ q, 0 ≤ finalProb q}
    {hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1} :
    ∀ (x : List α) (q : Q),
      wordProbFrom (ofDet step start transProb finalProb
        htrans_nonneg htrans_none hfinal_nonneg hsum) q x =
        detWordWeight step transProb finalProb q x
  | [], q => by simp [wordProbFrom]
  | a :: y, q => by
    let A := ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum
    change (∑ q' : Q, A.trans q a q' * wordProbFrom A q' y) =
      detWordWeight step transProb finalProb q (a :: y)
    cases hqa : step q a with
    | none =>
      rw [detWordWeight_cons_none transProb finalProb hqa y]
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      rw [trans_ofDet_eq_none hqa, zero_mul]
    | some r =>
      rw [detWordWeight_cons_some transProb finalProb hqa y, Fintype.sum_eq_single r]
      · rw [trans_ofDet_eq_some hqa, wordProbFrom_ofDet y r]
      · intro q' hne
        have hnot : ¬ A.delta q a q' := by
          rw [delta_ofDet, hqa]
          exact fun h ↦ hne (Option.some.inj h).symm
        rw [A.trans_eq_zero_of_not_delta q a q' hnot, zero_mul]

/-- For a canonical deterministic PFA constructed via `PFA.ofDet`, the generated probability of any
word `x` equals the deterministic partial-run weight `detWordWeight`. -/
@[simp, grind =]
theorem wordProb_ofDet {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg : ∀ q a, 0 ≤ transProb q a}
    {htrans_none : ∀ q a, step q a = none → transProb q a = 0}
    {hfinal_nonneg : ∀ q, 0 ≤ finalProb q}
    {hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1} (x : List α) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).wordProb
      x = detWordWeight step transProb finalProb start x := by
  let A := ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum
  rw [wordProb_eq_sum_init_mul_wordProbFrom A x, Fintype.sum_eq_single start]
  · rw [init_ofDet_self, one_mul, wordProbFrom_ofDet x start]
  · intro q hne
    rw [init_ofDet_of_ne hne, zero_mul]

private lemma prod_trans_ofDet_detRunStates {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg : ∀ q a, 0 ≤ transProb q a}
    {htrans_none : ∀ q a, step q a = none → transProb q a = 0}
    {hfinal_nonneg : ∀ q, 0 ≤ finalProb q}
    {hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1} :
    ∀ {w : List α} {q r : Q}, evalOpt step q w = some r →
      (∏ j : Fin w.length,
        (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).trans
          (detRunStates step q w j.castSucc) (w[j]) (detRunStates step q w j.succ)) =
        detPrefixProd step transProb q w
  | [], q, _, _ => by simp
  | a :: w, q, r, hw => by
    cases hqa : step q a with
    | none => simp [hqa] at hw
    | some q₁ =>
      simp only [evalOpt_cons, hqa, Option.bind_some] at hw
      rw [detPrefixProd_cons_some transProb hqa w]
      change (∏ j : Fin (w.length + 1),
          (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).trans
            (detRunStates step q (a :: w) j.castSucc) ((a :: w)[j])
            (detRunStates step q (a :: w) j.succ)) =
        transProb q a * detPrefixProd step transProb q₁ w
      rw [Fin.prod_univ_succ]
      have h0 :
          (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).trans
            (detRunStates step q (a :: w) (0 : Fin (w.length + 1)).castSucc)
            ((a :: w)[(0 : Fin (w.length + 1))])
            (detRunStates step q (a :: w) (0 : Fin (w.length + 1)).succ) = transProb q a := by
        simp only [detRunStates, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hqa,
          Option.getD_some, detRunStates_zero]
        exact trans_ofDet_eq_some hqa
      have hrest :
          (∏ k : Fin w.length,
            (ofDet step start transProb finalProb
              htrans_nonneg htrans_none hfinal_nonneg hsum).trans
              (detRunStates step q (a :: w) k.succ.castSucc) ((a :: w)[k.succ])
              (detRunStates step q (a :: w) k.succ.succ)) =
          ∏ k : Fin w.length,
            (ofDet step start transProb finalProb
              htrans_nonneg htrans_none hfinal_nonneg hsum).trans
              (detRunStates step q₁ w k.castSucc) (w[k]) (detRunStates step q₁ w k.succ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hc : (k.succ).castSucc = (k.castSucc).succ := by ext; rfl
        simp only [detRunStates, hc, Fin.cases_succ, hqa, Option.getD_some]
        rfl
      rw [h0, hrest, prod_trans_ofDet_detRunStates hw]

/-- In a canonical deterministic PFA `PFA.ofDet`, if `u` drives `start` to `q` with positive
transition-weight product and `v` drives `q` to `r` with positive transition-weight product and
`0 < finalProb r`, then `q` is useful. -/
theorem isUseful_ofDet_of_evalOpt {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg : ∀ q a, 0 ≤ transProb q a}
    {htrans_none : ∀ q a, step q a = none → transProb q a = 0}
    {hfinal_nonneg : ∀ q, 0 ≤ finalProb q}
    {hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1}
    {u v : List α} {q r : Q}
    (hu : evalOpt step start u = some q)
    (hv : evalOpt step q v = some r)
    (hpu : 0 < detPrefixProd step transProb start u)
    (hpv : 0 < detPrefixProd step transProb q v)
    (hfr : 0 < finalProb r) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).IsUseful
      q := by
  let A := ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum
  have huv : evalOpt step start (u ++ v) = some r := by
    rw [evalOpt_append, hu, Option.bind_some, hv]
  have hpuv : 0 < detPrefixProd step transProb start (u ++ v) := by
    rw [detPrefixProd_append_of_evalOpt transProb hu v]
    exact mul_pos hpu hpv
  let s := detRunStates step start (u ++ v)
  rw [A.isUseful_iff]
  refine ⟨u ++ v, s, ?_, ⟨⟨u.length, by simp⟩, detRunStates_append_length v hu⟩⟩
  rw [A.positiveStateSeq_def, A.stateSeqProb_def]
  have hs0 : A.init (s 0) = 1 := by
    dsimp [s]
    rw [detRunStates_zero]
    exact init_ofDet_self
  have hprod : (∏ j : Fin (u ++ v).length, A.trans (s j.castSucc) ((u ++ v)[j]) (s j.succ)) =
      detPrefixProd step transProb start (u ++ v) :=
    prod_trans_ofDet_detRunStates huv
  have hlast : A.final (s (Fin.last (u ++ v).length)) = finalProb r := by
    dsimp [s, A]
    rw [detRunStates_last_of_evalOpt huv, final_ofDet]
  rw [hs0, hprod, hlast, one_mul]
  exact mul_pos hpuv hfr

end TailAndDetEval

section Consistency

variable {α Q : Type*} [Fintype α] [Fintype Q]

private def haltWeight (A : PFA α Q) : ℕ → Q → ℝ
  | 0, q => A.final q
  | n + 1, q => ∑ a : α, ∑ q' : Q, A.trans q a q' * haltWeight A n q'

private def survWeight (A : PFA α Q) : ℕ → Q → ℝ
  | 0, _ => 1
  | n + 1, q => ∑ a : α, ∑ q' : Q, A.trans q a q' * survWeight A n q'

private lemma haltWeight_nonneg (A : PFA α Q) : ∀ (n : ℕ) (q : Q), 0 ≤ haltWeight A n q
  | 0, q => A.final_nonneg q
  | n + 1, q =>
    Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun q' _ ↦ mul_nonneg (A.trans_nonneg q a q') (haltWeight_nonneg A n q')

private lemma survWeight_nonneg (A : PFA α Q) : ∀ (n : ℕ) (q : Q), 0 ≤ survWeight A n q
  | 0, _ => zero_le_one
  | n + 1, q =>
    Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun q' _ ↦ mul_nonneg (A.trans_nonneg q a q') (survWeight_nonneg A n q')

private lemma sum_haltWeight_add_survWeight (A : PFA α Q) :
    ∀ (N : ℕ) (q : Q), (∑ k ∈ Finset.range N, haltWeight A k q) + survWeight A N q = 1
  | 0, _ => by simp [survWeight]
  | N + 1, q => by
    rw [Finset.sum_range_succ']
    have hstep :
        (∑ k ∈ Finset.range N, haltWeight A (k + 1) q) + survWeight A (N + 1) q =
          ∑ a : α, ∑ q' : Q,
            A.trans q a q' * ((∑ k ∈ Finset.range N, haltWeight A k q') + survWeight A N q') := by
      simp only [haltWeight, survWeight]
      rw [Finset.sum_comm]
      have hswap :
          (∑ x : α, ∑ y ∈ Finset.range N, ∑ q' : Q, A.trans q x q' * haltWeight A y q') =
            ∑ x : α, ∑ q' : Q, ∑ y ∈ Finset.range N, A.trans q x q' * haltWeight A y q' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [← Finset.mul_sum, mul_add]
    calc
      (∑ k ∈ Finset.range N, haltWeight A (k + 1) q) + haltWeight A 0 q + survWeight A (N + 1) q
        = haltWeight A 0 q +
            ((∑ k ∈ Finset.range N, haltWeight A (k + 1) q) + survWeight A (N + 1) q) := by ring
      _ = A.final q +
            ∑ a : α, ∑ q' : Q,
              A.trans q a q' *
                ((∑ k ∈ Finset.range N, haltWeight A k q') + survWeight A N q') := by
          rw [hstep]; rfl
      _ = A.final q + ∑ a : α, ∑ q' : Q, A.trans q a q' := by
          simp_rw [sum_haltWeight_add_survWeight A N, mul_one]
      _ = 1 := A.sum_step q

private lemma sum_wordProbFrom_ofFn_eq_haltWeight (A : PFA α Q) :
    ∀ (k : ℕ) (q : Q),
      (∑ f : Fin k → α, wordProbFrom A q (List.ofFn f)) = haltWeight A k q
  | 0, q => by
    have huniq : Unique (Fin 0 → α) := inferInstance
    rw [Fintype.sum_unique]
    simp [wordProbFrom, haltWeight]
  | k + 1, q => by
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)).sum_comp]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, Fintype.sum_prod_type, wordProbFrom,
      haltWeight]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [← Finset.mul_sum, sum_wordProbFrom_ofFn_eq_haltWeight A k q']

variable (α) in
private def wordsOfLength (k : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin k → α)).map ⟨List.ofFn, List.ofFn_injective⟩

private lemma length_of_mem_wordsOfLength {k : ℕ} {x : List α} (hx : x ∈ wordsOfLength α k) :
    x.length = k := by
  rcases Finset.mem_map.mp hx with ⟨f, _, rfl⟩
  exact List.length_ofFn

private lemma mem_wordsOfLength_self (x : List α) : x ∈ wordsOfLength α x.length := by
  refine Finset.mem_map.mpr ⟨fun i : Fin x.length ↦ x[i], Finset.mem_univ _, ?_⟩
  exact List.ofFn_getElem

private lemma sum_wordProb_wordsOfLength (A : PFA α Q) (k : ℕ) :
    (∑ x ∈ wordsOfLength α k, A.wordProb x) = ∑ q : Q, A.init q * haltWeight A k q := by
  rw [wordsOfLength, Finset.sum_map]
  change (∑ f : Fin k → α, A.wordProb (List.ofFn f)) = ∑ q : Q, A.init q * haltWeight A k q
  simp_rw [wordProb_eq_sum_init_mul_wordProbFrom]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum, sum_wordProbFrom_ofFn_eq_haltWeight]

variable (α) in
private def wordsLtLength [DecidableEq α] (N : ℕ) : Finset (List α) :=
  (Finset.range N).biUnion (wordsOfLength α)

private lemma mem_wordsLtLength_of_lt [DecidableEq α] {N : ℕ} {x : List α} (hx : x.length < N) :
    x ∈ wordsLtLength α N :=
  Finset.mem_biUnion.mpr ⟨x.length, Finset.mem_range.mpr hx, mem_wordsOfLength_self x⟩

private lemma sum_wordProb_wordsLtLength_add_survWeight [DecidableEq α] (A : PFA α Q) (N : ℕ) :
    (∑ x ∈ wordsLtLength α N, A.wordProb x) + (∑ q : Q, A.init q * survWeight A N q) = 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (wordsOfLength α) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    rw [← length_of_mem_wordsOfLength hx1, length_of_mem_wordsOfLength hx2]
  dsimp only [wordsLtLength]
  rw [Finset.sum_biUnion hdisj]
  simp_rw [sum_wordProb_wordsOfLength]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  calc
    (∑ q : Q, ((∑ k ∈ Finset.range N, A.init q * haltWeight A k q) +
        A.init q * survWeight A N q))
      = ∑ q : Q, A.init q * ((∑ k ∈ Finset.range N, haltWeight A k q) + survWeight A N q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.mul_sum, mul_add]
    _ = ∑ q : Q, A.init q := by simp_rw [sum_haltWeight_add_survWeight, mul_one]
    _ = 1 := A.sum_init

private lemma sum_wordProb_le_one (A : PFA α Q) (u : Finset (List α)) :
    (∑ x ∈ u, A.wordProb x) ≤ 1 := by
  classical
  let N := u.sup List.length + 1
  have hsub : u ⊆ wordsLtLength α N := fun x hx ↦
    mem_wordsLtLength_of_lt (Nat.lt_succ_of_le (Finset.le_sup hx))
  have hle : (∑ x ∈ u, A.wordProb x) ≤ ∑ x ∈ wordsLtLength α N, A.wordProb x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ A.wordProb_nonneg x
  have hsurv : 0 ≤ ∑ q : Q, A.init q * survWeight A N q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (A.init_nonneg q) (survWeight_nonneg A N q)
  linarith [sum_wordProb_wordsLtLength_add_survWeight A N]

/-- For every probabilistic finite automaton `A`, the generated word probability function
`A.wordProb` is summable over `List α`. -/
theorem summable_wordProb (A : PFA α Q) : Summable A.wordProb :=
  summable_of_sum_le (fun x ↦ A.wordProb_nonneg x) (sum_wordProb_le_one A)

/-- For every probabilistic finite automaton `A`, the total probability mass generated over all
words in `List α` is at most `1`. -/
theorem tsum_wordProb_le_one (A : PFA α Q) : (∑' x : List α, A.wordProb x) ≤ 1 :=
  (summable_wordProb A).tsum_le_of_sum_le (sum_wordProb_le_one A)

private noncomputable def maxSurv (A : PFA α Q) (n : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr A.nonempty_state) (survWeight A n)

private lemma survWeight_le_maxSurv (A : PFA α Q) (n : ℕ) (q : Q) :
    survWeight A n q ≤ maxSurv A n :=
  Finset.le_sup' (survWeight A n) (Finset.mem_univ q)

private lemma maxSurv_nonneg (A : PFA α Q) (n : ℕ) : 0 ≤ maxSurv A n := by
  obtain ⟨q₀⟩ := A.nonempty_state
  exact le_trans (survWeight_nonneg A n q₀) (survWeight_le_maxSurv A n q₀)

private lemma survWeight_add_le (A : PFA α Q) :
    ∀ (m n : ℕ) (q : Q), survWeight A (m + n) q ≤ survWeight A m q * maxSurv A n
  | 0, n, q => by
    simp only [Nat.zero_add, survWeight, one_mul]
    exact survWeight_le_maxSurv A n q
  | m + 1, n, q => by
    rw [Nat.succ_add]
    simp only [survWeight]
    calc
      (∑ a : α, ∑ q' : Q, A.trans q a q' * survWeight A (m + n) q')
        ≤ ∑ a : α, ∑ q' : Q, A.trans q a q' * (survWeight A m q' * maxSurv A n) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun q' _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (survWeight_add_le A m n q') (A.trans_nonneg q a q')
      _ = (∑ a : α, ∑ q' : Q, A.trans q a q' * survWeight A m q') * maxSurv A n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q' _ ↦ (mul_assoc _ _ _).symm

private lemma survWeight_mul_le_pow (A : PFA α Q) (M : ℕ) :
    ∀ (k : ℕ) (q : Q), survWeight A (k * M) q ≤ (maxSurv A M) ^ k
  | 0, _ => by simp [survWeight]
  | k + 1, q => by
    rw [Nat.succ_mul, pow_succ]
    exact le_trans (survWeight_add_le A (k * M) M q)
      (mul_le_mul_of_nonneg_right (survWeight_mul_le_pow A M k q) (maxSurv_nonneg A M))

private lemma exists_haltWeight_pos_of_pos_steps (A : PFA α Q) :
    ∀ (x : List α) (s : Fin (x.length + 1) → Q),
      (∀ j : Fin x.length, 0 < A.trans (s j.castSucc) (x[j]) (s j.succ)) →
      0 < A.final (s (Fin.last x.length)) →
      ∀ i : Fin (x.length + 1), ∃ m : ℕ, 0 < haltWeight A m (s i)
  | [], s, _, hf, i => by
    have hi : i = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
    exact ⟨0, hi ▸ hf⟩
  | a :: y, s, hstep, hf, i => by
    let s' : Fin (y.length + 1) → Q := fun k ↦ s k.succ
    have hstep' : ∀ k : Fin y.length, 0 < A.trans (s' k.castSucc) (y[k]) (s' k.succ) := fun k ↦ by
      have hc : (k.castSucc).succ = (k.succ).castSucc := by ext; rfl
      have h := hstep k.succ
      dsimp [s']
      rw [hc]
      exact h
    have hf' : 0 < A.final (s' (Fin.last y.length)) := hf
    refine Fin.cases ?_ (fun k ↦ exists_haltWeight_pos_of_pos_steps A y s' hstep' hf' k) i
    obtain ⟨m, hm⟩ := exists_haltWeight_pos_of_pos_steps A y s' hstep' hf' 0
    refine ⟨m + 1, ?_⟩
    simp only [haltWeight]
    have h0 : 0 < A.trans (s 0) a (s' 0) * haltWeight A m (s' 0) :=
      mul_pos (hstep 0) hm
    have hle1 : A.trans (s 0) a (s' 0) * haltWeight A m (s' 0) ≤
        ∑ q' : Q, A.trans (s 0) a q' * haltWeight A m q' :=
      Finset.single_le_sum
        (fun q' _ ↦ mul_nonneg (A.trans_nonneg (s 0) a q') (haltWeight_nonneg A m q'))
        (Finset.mem_univ (s' 0))
    have hle2 : (∑ q' : Q, A.trans (s 0) a q' * haltWeight A m q') ≤
        ∑ b : α, ∑ q' : Q, A.trans (s 0) b q' * haltWeight A m q' :=
      Finset.single_le_sum
        (fun b _ ↦ Finset.sum_nonneg fun q' _ ↦
          mul_nonneg (A.trans_nonneg (s 0) b q') (haltWeight_nonneg A m q'))
        (Finset.mem_univ a)
    exact lt_of_lt_of_le h0 (le_trans hle1 hle2)

private lemma exists_haltWeight_pos_of_isUseful {A : PFA α Q} {q : Q} (hq : A.IsUseful q) :
    ∃ m : ℕ, 0 < haltWeight A m q := by
  obtain ⟨x, s, hs, ⟨i, rfl⟩⟩ := (A.isUseful_iff q).mp hq
  obtain ⟨_, hstep, hf⟩ := A.positiveStateSeq_iff.mp hs
  exact exists_haltWeight_pos_of_pos_steps A x s (fun j ↦ (hstep j).2) hf i

private lemma isConsistent_of_forall_exists_haltWeight_pos {A : PFA α Q}
    (hm : ∀ q : Q, ∃ m : ℕ, 0 < haltWeight A m q) : A.IsConsistent := by
  classical
  -- Step 1: extract a uniform horizon `M` at which every state has positive halting mass.
  let mOf : Q → ℕ := fun q ↦ Classical.choose (hm q)
  have hmOf : ∀ q : Q, 0 < haltWeight A (mOf q) q :=
    fun q ↦ Classical.choose_spec (hm q)
  let M : ℕ := Finset.univ.sup mOf + 1
  -- Step 2: deduce strict contraction `ρ = maxSurv A M < 1` from the conservation law.
  have hsurv_lt : ∀ q : Q, survWeight A M q < 1 := fun q ↦ by
    have hmem : mOf q ∈ Finset.range M :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q)))
    have hpos : 0 < ∑ k ∈ Finset.range M, haltWeight A k q :=
      lt_of_lt_of_le (hmOf q)
        (Finset.single_le_sum (fun k _ ↦ haltWeight_nonneg A k q) hmem)
    linarith [sum_haltWeight_add_survWeight A M q]
  let ρ : ℝ := maxSurv A M
  have hρ_nonneg : 0 ≤ ρ := maxSurv_nonneg A M
  have hρ_lt_one : ρ < 1 := by
    dsimp [ρ, maxSurv]
    rw [Finset.sup'_lt_iff]
    intro q _
    exact hsurv_lt q
  -- Step 3: lower-bound the total word probability by `1 - ρ ^ k` for all `k`.
  have hsum_A : Summable A.wordProb := summable_wordProb A
  have hlower : ∀ k : ℕ, 1 - ρ ^ k ≤ ∑' x : List α, A.wordProb x := fun k ↦ by
    have hsurv_bound : (∑ q : Q, A.init q * survWeight A (k * M) q) ≤ ρ ^ k := by
      calc
        (∑ q : Q, A.init q * survWeight A (k * M) q)
          ≤ ∑ q : Q, A.init q * ρ ^ k :=
            Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_left (survWeight_mul_le_pow A M k q) (A.init_nonneg q)
        _ = (∑ q : Q, A.init q) * ρ ^ k := (Finset.sum_mul _ _ _).symm
        _ = ρ ^ k := by rw [A.sum_init, one_mul]
    have hfin_le : (∑ x ∈ wordsLtLength α (k * M), A.wordProb x) ≤ ∑' x : List α, A.wordProb x :=
      hsum_A.sum_le_tsum (wordsLtLength α (k * M)) (fun x _ ↦ A.wordProb_nonneg x)
    linarith [sum_wordProb_wordsLtLength_add_survWeight A (k * M)]
  -- Step 4: pass to the limit `k → ∞` and combine with the subprobability upper bound.
  have htend : Filter.Tendsto (fun k : ℕ ↦ 1 - ρ ^ k) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one)
  have hge_one : 1 ≤ ∑' x : List α, A.wordProb x := by
    simpa using le_of_tendsto htend (Filter.Eventually.of_forall hlower)
  exact A.isConsistent_iff.mpr ⟨hsum_A, le_antisymm (tsum_wordProb_le_one A) hge_one⟩

/-- If every state of a probabilistic finite automaton `A` is useful, then `A` is consistent
(`∑' x : List α, A.wordProb x = 1`). -/
theorem isConsistent_of_forall_isUseful {A : PFA α Q} (huseful : ∀ q : Q, A.IsUseful q) :
    A.IsConsistent :=
  isConsistent_of_forall_exists_haltWeight_pos fun q ↦
    exists_haltWeight_pos_of_isUseful (huseful q)

end Consistency

section TwoStateWitnesses

private def twoStateConsStep (q : Fin 2) (a : Bool) : Option (Fin 2) :=
  if q = 0 ∧ a = true then some 1 else none

private noncomputable def twoStateConsTrans (q : Fin 2) (a : Bool) : ℝ :=
  if q = 0 ∧ a = true then 1 / 2 else 0

private noncomputable def twoStateConsFinal (q : Fin 2) : ℝ :=
  if q = 0 then 1 / 2 else 1

private lemma twoStateConsTrans_nonneg (q : Fin 2) (a : Bool) : 0 ≤ twoStateConsTrans q a := by
  dsimp [twoStateConsTrans]
  split_ifs <;> norm_num

private lemma twoStateConsTrans_none (q : Fin 2) (a : Bool)
    (h : twoStateConsStep q a = none) : twoStateConsTrans q a = 0 := by
  dsimp [twoStateConsStep, twoStateConsTrans] at h ⊢
  split_ifs at h ⊢
  rfl

private lemma twoStateConsFinal_nonneg (q : Fin 2) : 0 ≤ twoStateConsFinal q := by
  dsimp [twoStateConsFinal]
  split_ifs <;> norm_num

private lemma twoStateCons_sum (q : Fin 2) :
    twoStateConsFinal q + ∑ a : Bool, twoStateConsTrans q a = 1 := by
  fin_cases q
  · simp only [twoStateConsFinal, twoStateConsTrans, Fintype.sum_bool, Fin.isValue, ↓reduceIte,
      Bool.false_eq_true, and_false]
    norm_num
  · simp [twoStateConsFinal, twoStateConsTrans]

/-- Canonical two-state consistent DPFA over `Bool` and `Fin 2` with initial state `0`, a single
transition `(0, true) ↦ 1` of weight `1/2`, and halting weights `final 0 = 1/2`, `final 1 = 1`. -/
noncomputable def twoStateConsistent : PFA Bool (Fin 2) :=
  ofDet twoStateConsStep 0 twoStateConsTrans twoStateConsFinal
    twoStateConsTrans_nonneg twoStateConsTrans_none twoStateConsFinal_nonneg twoStateCons_sum

/-- `twoStateConsistent` is a deterministic probabilistic finite automaton (`IsDPFA`). -/
theorem isDPFA_twoStateConsistent : twoStateConsistent.IsDPFA :=
  isDPFA_ofDet twoStateConsStep 0 twoStateConsTrans twoStateConsFinal
    twoStateConsTrans_nonneg twoStateConsTrans_none twoStateConsFinal_nonneg twoStateCons_sum

/-- Both states `0` and `1` of `twoStateConsistent` are useful. -/
theorem forall_isUseful_twoStateConsistent : ∀ q : Fin 2, twoStateConsistent.IsUseful q := by
  intro q
  fin_cases q
  · exact isUseful_ofDet_of_evalOpt (u := []) (v := []) (q := 0) (r := 0)
      (evalOpt_nil _ _) (evalOpt_nil _ _)
      (by simp) (by simp)
      (by simp [twoStateConsFinal])
  · have hstep0 : twoStateConsStep 0 true = some 1 := rfl
    exact isUseful_ofDet_of_evalOpt (u := [true]) (v := []) (q := 1) (r := 1)
      (by simp [twoStateConsStep])
      (evalOpt_nil _ _)
      (by rw [detPrefixProd_cons_some twoStateConsTrans hstep0 []]; simp [twoStateConsTrans])
      (by simp)
      (by simp [twoStateConsFinal])

/-- `twoStateConsistent` is consistent (`∑' x, twoStateConsistent.wordProb x = 1`). -/
theorem isConsistent_twoStateConsistent : twoStateConsistent.IsConsistent :=
  isConsistent_of_forall_isUseful forall_isUseful_twoStateConsistent

private def twoStateInconsStep (_ : Fin 2) (a : Bool) : Option (Fin 2) :=
  if a = true then some 1 else none

private noncomputable def twoStateInconsTrans (q : Fin 2) (a : Bool) : ℝ :=
  if a = true then (if q = 0 then 1 / 2 else 1) else 0

private noncomputable def twoStateInconsFinal (q : Fin 2) : ℝ :=
  if q = 0 then 1 / 2 else 0

private lemma twoStateInconsTrans_nonneg (q : Fin 2) (a : Bool) :
    0 ≤ twoStateInconsTrans q a := by
  dsimp [twoStateInconsTrans]
  split_ifs <;> norm_num

private lemma twoStateInconsTrans_none (q : Fin 2) (a : Bool)
    (h : twoStateInconsStep q a = none) : twoStateInconsTrans q a = 0 := by
  dsimp [twoStateInconsStep, twoStateInconsTrans] at h ⊢
  split_ifs at h ⊢
  rfl

private lemma twoStateInconsFinal_nonneg (q : Fin 2) : 0 ≤ twoStateInconsFinal q := by
  dsimp [twoStateInconsFinal]
  split_ifs <;> norm_num

private lemma twoStateIncons_sum (q : Fin 2) :
    twoStateInconsFinal q + ∑ a : Bool, twoStateInconsTrans q a = 1 := by
  fin_cases q
  · simp only [twoStateInconsFinal, twoStateInconsTrans, Fintype.sum_bool, Fin.isValue, ↓reduceIte,
      Bool.false_eq_true]
    norm_num
  · simp [twoStateInconsFinal, twoStateInconsTrans]

/-- Two-state DPFA over `Bool` and `Fin 2` with initial state `0`, transition `(0, true) ↦ 1` of
weight `1/2`, absorbing loop `(1, true) ↦ 1` of weight `1`, and halting weights `final 0 = 1/2`,
`final 1 = 0`. -/
noncomputable def twoStateInconsistent : PFA Bool (Fin 2) :=
  ofDet twoStateInconsStep 0 twoStateInconsTrans twoStateInconsFinal
    twoStateInconsTrans_nonneg twoStateInconsTrans_none twoStateInconsFinal_nonneg
    twoStateIncons_sum

/-- `twoStateInconsistent` is a deterministic probabilistic finite automaton (`IsDPFA`). -/
theorem isDPFA_twoStateInconsistent : twoStateInconsistent.IsDPFA :=
  isDPFA_ofDet twoStateInconsStep 0 twoStateInconsTrans twoStateInconsFinal
    twoStateInconsTrans_nonneg twoStateInconsTrans_none twoStateInconsFinal_nonneg
    twoStateIncons_sum

/-- State `1` of `twoStateInconsistent` is not useful because every transition lands in state `1`
where the halting probability vanishes. -/
theorem not_isUseful_twoStateInconsistent : ¬ twoStateInconsistent.IsUseful 1 := by
  intro huse
  obtain ⟨x, s, hs, ⟨i, hi⟩⟩ := (twoStateInconsistent.isUseful_iff 1).mp huse
  obtain ⟨_, hstep, hf⟩ := twoStateInconsistent.positiveStateSeq_iff.mp hs
  have hlast : s (Fin.last x.length) = 1 := by
    cases x with
    | nil =>
      have hi0 : Fin.last 0 = i := by ext; omega
      exact hi0 ▸ hi
    | cons b y =>
      let j : Fin (b :: y).length := Fin.last y.length
      have hd := (hstep j).1
      dsimp [twoStateInconsistent] at hd
      rw [delta_ofDet] at hd
      dsimp [twoStateInconsStep] at hd
      split_ifs at hd
      have hsucc : j.succ = Fin.last (b :: y).length := rfl
      rw [← hsucc]
      exact (Option.some.inj hd).symm
  have hf1 : twoStateInconsistent.final 1 = 0 := by
    simp [twoStateInconsistent, twoStateInconsFinal]
  rw [hlast, hf1] at hf
  linarith

private lemma detWordWeight_twoStateIncons_one :
    ∀ y : List Bool,
      detWordWeight twoStateInconsStep twoStateInconsTrans twoStateInconsFinal 1 y = 0
  | [] => by simp [twoStateInconsFinal]
  | false :: y =>
    detWordWeight_cons_none twoStateInconsTrans twoStateInconsFinal rfl y
  | true :: y => by
    have hstep1 : twoStateInconsStep 1 true = some 1 := rfl
    rw [detWordWeight_cons_some twoStateInconsTrans twoStateInconsFinal hstep1 y,
      detWordWeight_twoStateIncons_one y, mul_zero]

/-- `twoStateInconsistent` is not consistent: its word probabilities sum to `1/2 ≠ 1`, witnessing
that useful-state coverage cannot be dropped in `isConsistent_of_forall_isUseful`. -/
theorem not_isConsistent_twoStateInconsistent : ¬ twoStateInconsistent.IsConsistent := by
  intro hcons
  have htsum : (∑' x : List Bool, twoStateInconsistent.wordProb x) = 1 / 2 := by
    rw [tsum_eq_single ([] : List Bool)]
    · simp [twoStateInconsistent, twoStateInconsFinal]
    · intro x hx
      cases x with
      | nil => exact False.elim (hx rfl)
      | cons b y =>
        rw [twoStateInconsistent, wordProb_ofDet]
        cases b
        · exact detWordWeight_cons_none twoStateInconsTrans twoStateInconsFinal rfl y
        · have hstep0 : twoStateInconsStep 0 true = some 1 := rfl
          rw [detWordWeight_cons_some twoStateInconsTrans twoStateInconsFinal hstep0 y,
            detWordWeight_twoStateIncons_one y, mul_zero]
  have h1 := (twoStateInconsistent.isConsistent_iff.mp hcons).2
  linarith

-- Non-vacuity and sharpness sanity check: `twoStateConsistent` assigns mass `1 / 2` to `[true]`
-- and total mass `1`, whereas `twoStateInconsistent` assigns mass `0` to `[true]` and mass ≤ 1.
example :
    twoStateConsistent.wordProb [true] = 1 / 2 ∧
      (∑' x : List Bool, twoStateConsistent.wordProb x) = 1 ∧
      twoStateInconsistent.wordProb [true] = 0 ∧
      (∑' x : List Bool, twoStateInconsistent.wordProb x) ≤ 1 := by
  refine ⟨?_, ?_, ?_, tsum_wordProb_le_one twoStateInconsistent⟩
  · have hstep0 : twoStateConsStep 0 true = some 1 := rfl
    rw [twoStateConsistent, wordProb_ofDet,
      detWordWeight_cons_some twoStateConsTrans twoStateConsFinal hstep0 [], detWordWeight_nil]
    simp [twoStateConsTrans, twoStateConsFinal]
  · exact (twoStateConsistent.isConsistent_iff.mp isConsistent_twoStateConsistent).2
  · have hstep0 : twoStateInconsStep 0 true = some 1 := rfl
    rw [twoStateInconsistent, wordProb_ofDet,
      detWordWeight_cons_some twoStateInconsTrans twoStateInconsFinal hstep0 [], detWordWeight_nil]
    simp [twoStateInconsTrans, twoStateInconsFinal]

end TwoStateWitnesses

end PFA

end Automata
