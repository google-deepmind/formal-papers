module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Complexity.ThreeSAT

/-!
# Exact $k$-SAT with Distinct Clause Variables

This module formalizes the exact $k$-satisfiability problem `ExactKSAT k` over binary-encoded CNF
formulas (`PaperLib.Computability.encCNF`), in which every clause consists of exactly `k` literals
on pairwise distinct variables (`CNF.IsExactDistinct k`), and proves its `NP`-membership for all
`k : ℕ` and its `NP`-completeness for all `k ≥ 3` under standard Lean axioms.

For `k = 3`, `ExactKSAT 3` coincides with `EUThreeSAT`. For `k = 3 + d`, the reduction
`toExactKSAT k` shifts all input variable indices upward by `d` and expands every 3-literal clause
`c` into the `2 ^ d` clauses `c' ∨ (ℓ₀ ∨ ⋯ ∨ ℓ_{d-1})` ranging over all sign combinations on the
`d` fresh padding variables `0, …, d - 1`, preserving exact distinctness and satisfiability in
polynomial time.

## Main definitions

- `PaperLib.Computability.ExactKSAT`: satisfiable CNF formulas in which every clause has `k`
  literals on pairwise distinct variables.
- `PaperLib.Computability.exactKSATSyntaxCheck`: polynomial-time Boolean syntax test for
  `CNF.IsExactDistinct k`.
- `PaperLib.Computability.padSignCombos`: all `2 ^ d` literal lists on variables `0, …, d - 1`.
- `PaperLib.Computability.toExactKSAT`: polynomial-time many-one reduction from `EUThreeSAT` to
  `ExactKSAT k` for `k ≥ 3`.

## Main results

- `PaperLib.Computability.exactKSAT_three_eq`: `ExactKSAT 3 = EUThreeSAT`.
- `PaperLib.Computability.exactKSAT_mem_NP`: `InNP encCNF (ExactKSAT k)` for every `k : ℕ`.
- `PaperLib.Computability.mem_exactKSAT_toExactKSAT_iff`: total soundness and completeness of
  `toExactKSAT k` for `k ≥ 3`.
- `PaperLib.Computability.computableInPolyTime_toExactKSAT`: `toExactKSAT k` runs in polynomial
  time under `encCNF`.
- `PaperLib.Computability.polyTimeReducible_EUThreeSAT_exactKSAT`,
  `PaperLib.Computability.exactKSAT_npHard`,
  `PaperLib.Computability.exactKSAT_npComplete`: `ExactKSAT k` is `NP`-complete for all `k ≥ 3`.

## References

- R. M. Karp, *Reducibility among combinatorial problems*, in *Complexity of Computer
  Computations*, Plenum, 1972, pp. 85–103, `doi:10.1007/978-1-4684-2001-2_9`.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, Problem LO2, ISBN 978-0-7167-1045-5.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### CNF formulas, exact-distinct predicate, and canonical binary token encoding -/

/-- A propositional literal over variable type `V`, pairing a variable with a Boolean polarity. -/
abbrev Literal (V : Type*) := V × Bool

/-- A propositional clause as a list of literals. -/
abbrev Clause (V : Type*) := List (Literal V)

/-- A CNF formula as a list of clauses. -/
abbrev CNF (V : Type*) := List (Clause V)

/-- Evaluate a literal under truth assignment `σ`. -/
@[expose] def Literal.eval {V : Type*} (σ : V → Bool) (l : Literal V) : Bool :=
  σ l.1 == l.2

/-- Evaluate a clause under truth assignment `σ`. -/
@[expose] def Clause.eval {V : Type*} (σ : V → Bool) (c : Clause V) : Bool :=
  c.any (Literal.eval σ)

private theorem Clause.eval_eq_true_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    Clause.eval σ c = true ↔ ∃ l ∈ c, σ l.1 = l.2 := by
  simp [Clause.eval, Literal.eval]

/-- Evaluate a CNF formula under truth assignment `σ`. -/
@[expose] def CNF.eval {V : Type*} (σ : V → Bool) (φ : CNF V) : Bool :=
  φ.all (Clause.eval σ)

private theorem CNF.eval_eq_true_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    CNF.eval σ φ = true ↔ ∀ c ∈ φ, Clause.eval σ c = true := by
  simp [CNF.eval]

private theorem CNF.eval_flatMap_eq_true_iff {α V : Type*} (σ : V → Bool) (l : List α)
    (f : α → CNF V) : CNF.eval σ (l.flatMap f) = true ↔ ∀ a ∈ l, CNF.eval σ (f a) = true := by
  simp [CNF.eval, List.all_eq_true]

/-- Satisfiability of a CNF formula. -/
@[expose] def CNF.Satisfiable {V : Type*} (φ : CNF V) : Prop :=
  ∃ σ : V → Bool, CNF.eval σ φ = true

/-- A clause is exact-`k`-distinct if it has length `k` and pairwise distinct variables. -/
@[expose] def Clause.IsExactDistinct {V : Type*} (k : ℕ) (c : Clause V) : Prop :=
  c.length = k ∧ (c.map Prod.fst).Nodup

/-- A CNF formula is exact-`k`-distinct if every clause is exact-`k`-distinct. -/
@[expose] def CNF.IsExactDistinct {V : Type*} (k : ℕ) (φ : CNF V) : Prop :=
  ∀ c ∈ φ, Clause.IsExactDistinct k c

/-- Positive natural-number token for a literal: `(v, false) ↦ 2 * v + 1`,
`(v, true) ↦ 2 * v + 2`. -/
@[expose] def litToken (l : Literal ℕ) : ℕ :=
  2 * l.1 + if l.2 then 2 else 1

/-- Token list of a clause: literal tokens terminated by `0`. -/
@[expose] def exactClauseTokens (c : Clause ℕ) : List ℕ :=
  c.map litToken ++ [0]

/-- Token list of a CNF formula: concatenation of `exactClauseTokens` for each clause. -/
@[expose] def cnfTokens (φ : CNF ℕ) : List ℕ :=
  φ.flatMap exactClauseTokens

private lemma litToken_ne_zero (l : Literal ℕ) : litToken l ≠ 0 := by
  unfold litToken; split_ifs <;> omega

private lemma litToken_injective : Function.Injective litToken := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  unfold litToken at h
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega

private lemma litToken_var (l : Literal ℕ) : (litToken l - 1) / 2 = l.1 := by
  unfold litToken; cases l.2
  · simp
  · simp; omega

private lemma litToken_pol (l : Literal ℕ) : decide (litToken l % 2 = 0) = l.2 := by
  unfold litToken; cases l.2 <;> simp

private lemma clauseTokens_append_inj :
    ∀ {c₁ c₂ : Clause ℕ} {r₁ r₂ : List ℕ},
      exactClauseTokens c₁ ++ r₁ = exactClauseTokens c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂
  | [], [], _, _, h => ⟨rfl, by simpa [exactClauseTokens] using h⟩
  | [], l₂ :: _, _, _, h => by
    simp only [exactClauseTokens, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1.symm (litToken_ne_zero l₂)
  | l₁ :: _, [], _, _, h => by
    simp only [exactClauseTokens, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (litToken_ne_zero l₁)
  | l₁ :: cs₁, l₂ :: cs₂, r₁, r₂, h => by
    simp only [exactClauseTokens, List.map_cons, List.cons_append, List.cons.injEq] at h
    have ⟨hcs, hr⟩ := clauseTokens_append_inj (c₁ := cs₁) (c₂ := cs₂) h.2
    exact ⟨congrArg₂ List.cons (litToken_injective h.1) hcs, hr⟩

/-- `cnfTokens` is injective on `CNF ℕ`. -/
theorem cnfTokens_injective : Function.Injective cnfTokens := by
  intro φ₁
  induction φ₁ with
  | nil =>
    intro φ₂ h
    cases φ₂ with
    | nil => rfl
    | cons c _ =>
      have hlen := congrArg List.length h
      simp [cnfTokens, exactClauseTokens] at hlen
  | cons c₁ ψ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp [cnfTokens, exactClauseTokens] at hlen
    | cons c₂ ψ₂ =>
      simp only [cnfTokens, List.flatMap_cons] at h
      have ⟨hc, hψ⟩ := clauseTokens_append_inj h
      exact congrArg₂ List.cons hc (ih hψ)

/-- Canonical injective binary encoding of `CNF ℕ` via `encodeBinaryNatList (cnfTokens φ)`. -/
@[expose] def encCNF : CNF ℕ ↪ List Bool :=
  ⟨fun φ ↦ encodeBinaryNatList (cnfTokens φ),
    encodeBinaryNatList_injective.comp cnfTokens_injective⟩

/-- Evaluating `encCNF` unfolds to `encodeBinaryNatList (cnfTokens φ)`. -/
theorem encCNF_apply (φ : CNF ℕ) : encCNF φ = encodeBinaryNatList (cnfTokens φ) := rfl

/-! ### Exact $k$-SAT language and syntax check -/

/-- The exact `k`-satisfiability language: satisfiable CNF formulas over `ℕ` in which every clause
has length `k` and pairwise distinct variable indices. -/
@[expose] def ExactKSAT (k : ℕ) : Set (CNF ℕ) :=
  {φ | CNF.IsExactDistinct k φ ∧ CNF.Satisfiable φ}

/-- Exact-3-distinct SAT (`ExactKSAT 3`). -/
@[expose] def EUThreeSAT : Set (CNF ℕ) := ExactKSAT 3

/-- Membership characterization for `ExactKSAT k`. -/
theorem mem_exactKSAT_iff {k : ℕ} {φ : CNF ℕ} :
    φ ∈ ExactKSAT k ↔ CNF.IsExactDistinct k φ ∧ CNF.Satisfiable φ :=
  Iff.rfl

/-- At `k = 3`, `ExactKSAT 3` coincides with `EUThreeSAT`. -/
theorem exactKSAT_three_eq : ExactKSAT 3 = EUThreeSAT := rfl

private def clauseExactDistinctCheck (k : ℕ) (c : Clause ℕ) : Bool :=
  let vs := c.map Prod.fst
  decide (c.length = k) && vs.zipIdx.all fun e ↦ decide (vs.idxOf e.1 = e.2)

private theorem nodup_iff_zipIdx_idxOf {α : Type*} [DecidableEq α] (l : List α) :
    (l.zipIdx.all fun e ↦ decide (l.idxOf e.1 = e.2)) = true ↔ l.Nodup := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_,
    fun hnd e he ↦ ?_⟩
  · simp only [List.get_eq_getElem] at hij
    have hi' : l.idxOf l[i] = i := h (l[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    have hj' : l.idxOf l[j] = j := h (l[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    exact Fin.ext ((hij ▸ hi').symm.trans hj')
  · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    rw [← heq]
    exact hnd.idxOf_getElem e.2 hlt

private theorem clauseExactDistinctCheck_iff (k : ℕ) (c : Clause ℕ) :
    clauseExactDistinctCheck k c = true ↔ Clause.IsExactDistinct k c := by
  simp only [clauseExactDistinctCheck, Bool.and_eq_true, decide_eq_true_eq,
    nodup_iff_zipIdx_idxOf, Clause.IsExactDistinct]

/-- Executable Boolean test deciding whether `φ : CNF ℕ` satisfies `CNF.IsExactDistinct k`. -/
def exactKSATSyntaxCheck (k : ℕ) (φ : CNF ℕ) : Bool :=
  φ.all (clauseExactDistinctCheck k)

/-- `exactKSATSyntaxCheck k φ` returns `true` if and only if `CNF.IsExactDistinct k φ`. -/
theorem exactKSATSyntaxCheck_iff (k : ℕ) (φ : CNF ℕ) :
    exactKSATSyntaxCheck k φ = true ↔ CNF.IsExactDistinct k φ := by
  simp only [exactKSATSyntaxCheck, List.all_eq_true, clauseExactDistinctCheck_iff,
    CNF.IsExactDistinct]

/-! ### Token-stream indexing lemmas -/

private def isClauseStart (ts : List ℕ) (i : ℕ) : Bool :=
  decide (i = 0) || decide (ts.getD (i - 1) 0 = 0)

private lemma clauseTokens_length (c : Clause ℕ) : (exactClauseTokens c).length = c.length + 1 := by
  simp [exactClauseTokens]

private lemma clauseTokens_getD_lt (c : Clause ℕ) {r : ℕ} (hr : r < c.length) :
    (exactClauseTokens c).getD r 0 = litToken (c[r]'hr) := by
  rw [exactClauseTokens, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hr]),
    List.getElem?_map, List.getElem?_eq_getElem hr]
  rfl

private lemma clauseTokens_getD_end (c : Clause ℕ) :
    (exactClauseTokens c).getD c.length 0 = 0 := by
  rw [exactClauseTokens, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma cnfTokens_getD_seg (p : CNF ℕ) (c : Clause ℕ) (q : CNF ℕ) {r : ℕ}
    (hr : r < (exactClauseTokens c).length) :
    (cnfTokens (p ++ c :: q)).getD ((cnfTokens p).length + r) 0 = (exactClauseTokens c).getD r 0 :=
      by
  simp only [cnfTokens, List.flatMap_append, List.flatMap_cons]
  rw [getD_append_right _ _ _ (by omega),
    show (p.flatMap exactClauseTokens).length + r - (p.flatMap exactClauseTokens).length = r by
      omega,
    getD_append_left _ _ _ hr]

private lemma cnfTokens_getD_decompose (φ : CNF ℕ) {i : ℕ} (hi : i < (cnfTokens φ).length) :
    ∃ p c q r, φ = p ++ c :: q ∧ r < (exactClauseTokens c).length ∧ i = (cnfTokens p).length + r :=
      by
  induction φ generalizing i with
  | nil => simp [cnfTokens] at hi
  | cons c ψ ih =>
    by_cases hlt : i < (exactClauseTokens c).length
    · exact ⟨[], c, ψ, i, rfl, hlt, by simp [cnfTokens]⟩
    · have hge : (exactClauseTokens c).length ≤ i := Nat.le_of_not_lt hlt
      have hi' : i - (exactClauseTokens c).length < (cnfTokens ψ).length := by
        simp only [cnfTokens, List.flatMap_cons, List.length_append] at hi ⊢; omega
      obtain ⟨p, c', q, r, rfl, hr, heq⟩ := ih hi'
      refine ⟨c :: p, c', q, r, rfl, hr, ?_⟩
      simp only [cnfTokens, List.flatMap_cons, List.length_append] at heq ⊢; omega

private lemma cnfTokens_clause_starts (φ : CNF ℕ) {i : ℕ} (hi : i < (cnfTokens φ).length) :
    isClauseStart (cnfTokens φ) i = true ↔
      ∃ p c q, φ = p ++ c :: q ∧ i = (cnfTokens p).length := by
  simp only [isClauseStart, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hst
    obtain ⟨p, c, q, r, rfl, hr, rfl⟩ := cnfTokens_getD_decompose φ hi
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨p, c, q, rfl, by omega⟩
    · exfalso
      rcases hst with h0 | hprev
      · omega
      · have hrlt : r - 1 < c.length := by rw [clauseTokens_length] at hr; omega
        rw [show (cnfTokens p).length + r - 1 = (cnfTokens p).length + (r - 1) by omega,
          cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hrlt] at hprev
        exact litToken_ne_zero _ hprev
  · rintro ⟨p, c, q, rfl, rfl⟩
    cases p using List.reverseRecOn with
    | nil => left; simp [cnfTokens]
    | append_singleton p' c₀ =>
      right
      have hlen : (cnfTokens (p' ++ [c₀])).length =
          (cnfTokens p').length + c₀.length + 1 := by
        simp [cnfTokens, List.flatMap_append, clauseTokens_length]; omega
      rw [hlen, show (cnfTokens p').length + c₀.length + 1 - 1 =
          (cnfTokens p').length + c₀.length by omega]
      have heq : (p' ++ [c₀]) ++ c :: q = p' ++ c₀ :: (c :: q) := by simp
      rw [heq, cnfTokens_getD_seg p' c₀ (c :: q) (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_end c₀]

private lemma flatMap_cnfTokens_clause_starts (F : List ℕ → ℕ → List ℕ) (G : Clause ℕ → List ℕ)
    (φ : CNF ℕ)
    (hmatch : ∀ p c q, φ = p ++ c :: q →
      F (cnfTokens (p ++ c :: q)) (cnfTokens p).length = G c) :
    ((List.range (cnfTokens φ).length).flatMap fun i ↦
      if isClauseStart (cnfTokens φ) i then F (cnfTokens φ) i else []) =
    φ.flatMap G := by
  have haux : ∀ (pre suf : CNF ℕ),
      (∀ p c q, suf = p ++ c :: q →
        F (cnfTokens ((pre ++ p) ++ c :: q)) (cnfTokens (pre ++ p)).length = G c) →
      ((List.range (cnfTokens suf).length).flatMap fun r ↦
        let s := cnfTokens (pre ++ suf)
        let i := (cnfTokens pre).length + r
        if isClauseStart s i then F s i else []) = suf.flatMap G := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _; simp [cnfTokens]
    | cons c ψ ih =>
      intro hm
      set L := (exactClauseTokens c).length
      have hL : 0 < L := by simp [L, clauseTokens_length]
      have hlen_split : (cnfTokens (c :: ψ)).length = L + (cnfTokens ψ).length := by
        simp [L, cnfTokens]
      rw [hlen_split, List.range_add, List.flatMap_append, List.flatMap_map]
      set s := cnfTokens (pre ++ c :: ψ)
      have hstart0 : isClauseStart s (cnfTokens pre).length = true :=
        (cnfTokens_clause_starts (pre ++ c :: ψ) (by
          simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
            clauseTokens_length]; omega)).mpr ⟨pre, c, ψ, rfl, rfl⟩
      have hstart_pos : ∀ r, 0 < r → r < L →
          isClauseStart s ((cnfTokens pre).length + r) = false := fun r hr1 hr2 ↦ by
        rw [Bool.eq_false_iff]
        intro h
        have hrlt : r - 1 < c.length := by simp [L, clauseTokens_length] at hr2; omega
        have hne0 : s.getD ((cnfTokens pre).length + r - 1) 0 ≠ 0 := by
          rw [show (cnfTokens pre).length + r - 1 = (cnfTokens pre).length + (r - 1) by omega,
            cnfTokens_getD_seg pre c ψ (by omega), clauseTokens_getD_lt c hrlt]
          exact litToken_ne_zero _
        simp only [isClauseStart, Bool.or_eq_true, decide_eq_true_eq] at h
        exact h.elim (by omega) hne0
      have hhead : ((List.range L).flatMap fun r ↦
          if isClauseStart s ((cnfTokens pre).length + r) then
            F s ((cnfTokens pre).length + r) else []) = G c := by
        rw [show L = 1 + (L - 1) by omega, List.range_add, List.flatMap_append, List.flatMap_map]
        have h0 : ((List.range 1).flatMap fun r ↦
            if isClauseStart s ((cnfTokens pre).length + r) then
              F s ((cnfTokens pre).length + r) else []) = G c := by
          simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Nat.add_zero, hstart0, ↓reduceIte]
          simpa using hm [] c ψ rfl
        have hrest : ((List.range (L - 1)).flatMap fun t ↦
            if isClauseStart s ((cnfTokens pre).length + (1 + t)) then
              F s ((cnfTokens pre).length + (1 + t)) else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro t ht
          have ht' := List.mem_range.mp ht
          simp [hstart_pos (1 + t) (by omega) (by omega)]
        rw [h0, hrest, List.append_nil]
      have htail := ih (pre ++ [c]) fun p c' q heq ↦ by
        have := hm (c :: p) c' q (by simp [heq])
        simpa [List.append_assoc] using this
      rw [hhead, List.flatMap_cons]
      congr 1
      have hpre_eq : (cnfTokens (pre ++ [c])).length = (cnfTokens pre).length + L := by
        simp [L, cnfTokens, List.flatMap_append]
      have hlist_eq : pre ++ [c] ++ ψ = pre ++ c :: ψ := by simp
      rw [← htail]
      refine List.flatMap_congr fun r _ ↦ ?_
      dsimp only [s, Function.comp_apply]
      rw [← hlist_eq, hpre_eq, Nat.add_assoc]
  have h0 := haux [] φ fun p c q heq ↦ by simpa using hmatch p c q heq
  simpa only [show (cnfTokens []).length = 0 from rfl, Nat.zero_add, List.nil_append] using h0

/-! ### Polynomial-time syntax check and `NP` membership -/

private def tokExactKSATCheck (k : ℕ) (ts : List ℕ) : Bool :=
  (List.range ts.length).all fun i ↦
    if isClauseStart ts i then
      decide (ts.getD (i + k) 0 = 0) &&
        (List.range k).all fun j ↦
          !decide (ts.getD (i + j) 0 = 0) &&
            (List.range j).all fun j' ↦
              !decide ((ts.getD (i + j') 0 - 1) / 2 = (ts.getD (i + j) 0 - 1) / 2)
    else true

private lemma tokExactKSATCheck_cnfTokens (k : ℕ) (φ : CNF ℕ) :
    tokExactKSATCheck k (cnfTokens φ) = exactKSATSyntaxCheck k φ := by
  apply Bool.eq_iff_iff.mpr
  rw [exactKSATSyntaxCheck_iff]
  simp only [tokExactKSATCheck, List.all_eq_true, List.mem_range, CNF.IsExactDistinct]
  constructor
  · intro hall c hc
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    set i := (cnfTokens p).length
    have hilt : i < (cnfTokens (p ++ c :: q)).length := by
      simp [i, cnfTokens, List.flatMap_append, clauseTokens_length]
    have hst : isClauseStart (cnfTokens (p ++ c :: q)) i = true :=
      (cnfTokens_clause_starts _ hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hi := hall i hilt
    simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range] at hi
    have hcl_len : c.length = k := by
      by_contra hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · have h2 := (hi.2 c.length hlt).1
        rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_end] at h2
        exact h2 rfl
      · have h1 := hi.1
        rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hgt] at h1
        exact litToken_ne_zero _ h1
    refine ⟨hcl_len, List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ ?_⟩
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at heq
    by_contra hne_ab
    have hne' : a ≠ b := fun h ↦ hne_ab (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hnd := (hi.2 b (by omega)).2 a hlt
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c ha, clauseTokens_getD_lt c hb, litToken_var, litToken_var] at hnd
      exact hnd heq
    · have hnd := (hi.2 a (by omega)).2 b hgt
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hb, clauseTokens_getD_lt c ha, litToken_var, litToken_var] at hnd
      exact hnd heq.symm
  · intro hall i hi
    by_cases hst : isClauseStart (cnfTokens φ) i = true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.all_eq_true, List.mem_range]
      obtain ⟨p, c, q, rfl, rfl⟩ := (cnfTokens_clause_starts φ hi).mp hst
      obtain ⟨hlen, hnd⟩ := hall c (by simp)
      refine ⟨by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega), ← hlen,
          clauseTokens_getD_end],
        fun j hj ↦ ⟨?_, fun j' hj' ↦ ?_⟩⟩
      · rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c (by omega)]
        exact litToken_ne_zero _
      · rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c (by omega), clauseTokens_getD_lt c (by omega),
          litToken_var, litToken_var]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin : (⟨j', by simp; omega⟩ : Fin (c.map Prod.fst).length) =
            ⟨j, by simp; omega⟩ := hinj (by simpa only [List.getElem_map] using heq)
        have : j' = j := congrArg Fin.val hfin
        omega
    · simp [hst]

private lemma computableInPolyTime_isClauseStart {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs : α → List ℕ} {fi : α → ℕ}
    (hfs : ComputableInPolyTime ea encodeBinaryNatList fs)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isClauseStart (fs x) (fi x)) := by
  have hi0 := polyTime_eq hfi (computableInPolyTime_const ea unaryUnit 0)
  have hprev := (((hfs.prodMk (polyTime_sub hfi (computableInPolyTime_const ea unaryUnit 1))).comp
    computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const ea encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  exact (hi0.or hprev).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_tokVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ft : α → ℕ} (hft : ComputableInPolyTime ea encodeBinaryNat ft) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (ft x - 1) / 2) :=
  ((hft.prodMk (computableInPolyTime_const ea encodeBinaryNat 1)).comp
    computableInPolyTime_sub_binNat).comp computableInPolyTime_div2_binNat

private theorem computableInPolyTime_tokExactKSATCheck (k : ℕ) :
    ComputableInPolyTime encodeBinaryNatList encodeBool (tokExactKSATCheck k) := by
  let encI := encodeProdList encodeBinaryNatList unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let encIJJ := encodeProdList encIJ unaryUnit
  have hs1 : ComputableInPolyTime encI encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hs2 := (computableInPolyTime_fst encI unaryUnit).comp hs1
  have hi2 := (computableInPolyTime_fst encI unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hs3 := (computableInPolyTime_fst encIJ unaryUnit).comp hs2
  have hi3 := (computableInPolyTime_fst encIJ unaryUnit).comp hi2
  have hj3 := (computableInPolyTime_fst encIJ unaryUnit).comp hj2
  have hj'3 : ComputableInPolyTime encIJJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hget2 := (hs2.prodMk (polyTime_add hi2 hj2)).comp computableInPolyTime_getD_binNatList
  have hne0 := ((hget2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
    computableInPolyTime_eq_binNat).not
  have hvarJ := computableInPolyTime_tokVar
    ((hs3.prodMk (polyTime_add hi3 hj3)).comp computableInPolyTime_getD_binNatList)
  have hvarJ' := computableInPolyTime_tokVar
    ((hs3.prodMk (polyTime_add hi3 hj'3)).comp computableInPolyTime_getD_binNatList)
  have hnd := hj2.forall_lt ((hvarJ'.prodMk hvarJ).comp computableInPolyTime_eq_binNat).not
  have hend := (((hs1.prodMk (polyTime_add hi1 (computableInPolyTime_const encI unaryUnit k))).comp
    computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const encI encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  have hbody := hend.and ((computableInPolyTime_const encI unaryUnit k).forall_lt (hne0.and hnd))
  exact (computableInPolyTime_length_binNatList.forall_lt
    (ComputableInPolyTime.ite (computableInPolyTime_isClauseStart hs1 hi1)
      hbody (computableInPolyTime_const encI encodeBool true))).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_cnfTokens :
    ComputableInPolyTime encCNF encodeBinaryNatList cnfTokens :=
  computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCNF) fun _ ↦ rfl

/-- `exactKSATSyntaxCheck k` is computable in polynomial time under `encCNF`. -/
theorem computableInPolyTime_exactKSATSyntaxCheck (k : ℕ) :
    ComputableInPolyTime encCNF encodeBool (exactKSATSyntaxCheck k) :=
  (computableInPolyTime_cnfTokens.comp (computableInPolyTime_tokExactKSATCheck k)).of_eq
    fun φ ↦ tokExactKSATCheck_cnfTokens k φ

private def tokSatVerifier (k : ℕ) (p : List ℕ × List Bool) : Bool :=
  let ts := p.1
  let w := p.2
  tokExactKSATCheck k ts &&
  ((List.range ts.length).all fun i ↦
    (List.range ts.length).all fun j ↦
      if !decide (ts.getD i 0 = 0) && !decide (ts.getD j 0 = 0) &&
          decide ((ts.getD i 0 - 1) / 2 = (ts.getD j 0 - 1) / 2) then
        w.getD i false == w.getD j false
      else true) &&
  ((List.range ts.length).all fun i ↦
    if isClauseStart ts i then
      (List.range k).any fun j ↦
        w.getD (i + j) false == decide (ts.getD (i + j) 0 % 2 = 0)
    else true)

private theorem computableInPolyTime_tokSatVerifier (k : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBool (tokSatVerifier k) := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hts0 : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hw0 : ComputableInPolyTime enc id Prod.snd := computableInPolyTime_snd _ _
  have hlen0 := hts0.comp computableInPolyTime_length_binNatList
  have hsyn := hts0.comp (computableInPolyTime_tokExactKSATCheck k)
  have hts1 := (computableInPolyTime_fst enc unaryUnit).comp hts0
  have hw1 := (computableInPolyTime_fst enc unaryUnit).comp hw0
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hlen1 := (computableInPolyTime_fst enc unaryUnit).comp hlen0
  have hts2 := (computableInPolyTime_fst encI unaryUnit).comp hts1
  have hw2 := (computableInPolyTime_fst encI unaryUnit).comp hw1
  have hi2 := (computableInPolyTime_fst encI unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hti2 := (hts2.prodMk hi2).comp computableInPolyTime_getD_binNatList
  have htj2 := (hts2.prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hcond := ((((hti2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not).and
    (((htj2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not)).and
    (((computableInPolyTime_tokVar hti2).prodMk (computableInPolyTime_tokVar htj2)).comp
      computableInPolyTime_eq_binNat)
  have hweq := (polyTime_list_getD hw2 hi2).beq_bool (polyTime_list_getD hw2 hj2)
  have hcons := hlen0.forall_lt (hlen1.forall_lt
    (ComputableInPolyTime.ite hcond hweq (computableInPolyTime_const encIJ encodeBool true)))
  have hij2 := polyTime_add hi2 hj2
  have hpol := ((hts2.prodMk hij2).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_mod2_eq_zero_binNat
  have hlitSat := (polyTime_list_getD hw2 hij2).beq_bool hpol
  have hsat := hlen0.forall_lt (ComputableInPolyTime.ite
    (computableInPolyTime_isClauseStart hts1 hi1)
    ((computableInPolyTime_const encI unaryUnit k).exists_lt hlitSat)
    (computableInPolyTime_const encI encodeBool true))
  exact ((hsyn.and hcons).and hsat).of_eq fun _ ↦ rfl

/-- `ExactKSAT k` belongs to `InNP encCNF` for every `k : ℕ`. -/
theorem exactKSAT_mem_NP (k : ℕ) : InNP encCNF (ExactKSAT k) := by
  let V : CNF ℕ × List Bool → Bool := fun p ↦ tokSatVerifier k (cnfTokens p.1, p.2)
  have hV : ComputableInPolyTime (encodeProdList encCNF id) encodeBool V :=
    (((computableInPolyTime_fst encCNF id).comp computableInPolyTime_cnfTokens).prodMk
      (computableInPolyTime_snd encCNF id)).comp (computableInPolyTime_tokSatVerifier k)
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun φ ↦ ?_⟩
  rw [mem_exactKSAT_iff]
  constructor
  · rintro ⟨hex, σ, hσ⟩
    set ts := cnfTokens φ
    refine ⟨ts.map fun t ↦ σ ((t - 1) / 2), ?_, ?_⟩
    · simp only [List.length_map, Polynomial.eval_X, encCNF_apply]
      exact length_le_length_encodeBinaryNatList ts
    · have hgetW : ∀ {i : ℕ}, i < ts.length →
          (ts.map fun t ↦ σ ((t - 1) / 2)).getD i false = σ ((ts.getD i 0 - 1) / 2) := by
        intro i hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [V, tokSatVerifier, tokExactKSATCheck_cnfTokens,
        (exactKSATSyntaxCheck_iff k φ).mpr hex, Bool.true_and, Bool.and_eq_true,
        List.all_eq_true, List.mem_range]
      refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
      · split_ifs with hcond
        · simp only [decide_eq_true_eq] at hcond
          rw [hgetW hi, hgetW hj, hcond.2, beq_self_eq_true]
        · rfl
      · by_cases hst : isClauseStart ts i = true
        · simp only [ts] at hst ⊢
          simp only [hst, ↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq]
          obtain ⟨p, c, q, rfl, rfl⟩ := (cnfTokens_clause_starts φ hi).mp hst
          have hcl_len := (hex c (by simp)).1
          have hcsat := (CNF.eval_eq_true_iff σ _).mp hσ c (by simp)
          obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ c).mp hcsat
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          have hjk : j < k := hcl_len ▸ hj
          have hilt : (cnfTokens p).length + j < (cnfTokens (p ++ c :: q)).length := by
            simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
              clauseTokens_length]; omega
          refine ⟨j, hjk, ?_⟩
          have hwj := hgetW hilt
          simp only [ts] at hwj
          rw [hwj, cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
            clauseTokens_getD_lt c hj, litToken_var, litToken_pol, hlσ]
        · simp [ts, hst]
  · rintro ⟨w, _, hacc⟩
    simp only [V, tokSatVerifier, tokExactKSATCheck_cnfTokens, Bool.and_eq_true,
      exactKSATSyntaxCheck_iff, List.all_eq_true, List.mem_range] at hacc
    obtain ⟨⟨hex, hcons⟩, hsat⟩ := hacc
    refine ⟨hex, ?_⟩
    let σ : ℕ → Bool := fun v ↦
      match (List.range (cnfTokens φ).length).find? fun i ↦
        !decide ((cnfTokens φ).getD i 0 = 0) && decide (((cnfTokens φ).getD i 0 - 1) / 2 = v) with
      | some i => w.getD i false
      | none => false
    have hσ_eq : ∀ {j : ℕ}, j < (cnfTokens φ).length → (cnfTokens φ).getD j 0 ≠ 0 →
        σ (((cnfTokens φ).getD j 0 - 1) / 2) = w.getD j false := by
      intro j hj hne
      dsimp only [σ]
      have hex_i : ∃ i ∈ List.range (cnfTokens φ).length,
          (!decide ((cnfTokens φ).getD i 0 = 0) &&
            decide (((cnfTokens φ).getD i 0 - 1) / 2 = ((cnfTokens φ).getD j 0 - 1) / 2)) = true :=
        ⟨j, List.mem_range.mpr hj, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]
          exact ⟨hne, trivial⟩⟩
      cases hfind : (List.range (cnfTokens φ).length).find? (fun i ↦
          !decide ((cnfTokens φ).getD i 0 = 0) &&
            decide (((cnfTokens φ).getD i 0 - 1) / 2 = ((cnfTokens φ).getD j 0 - 1) / 2)) with
      | none =>
        obtain ⟨i, hi, hp⟩ := hex_i
        exact absurd hp (List.find?_eq_none.mp hfind i hi)
      | some i =>
        have hi_mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hi_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hi_pred
        have hc := hcons i hi_mem j hj
        have hcond : (((!decide ((cnfTokens φ).getD i 0 = 0)) = true ∧
            (!decide ((cnfTokens φ).getD j 0 = 0)) = true) ∧
            decide (((cnfTokens φ).getD i 0 - 1) / 2 = ((cnfTokens φ).getD j 0 - 1) / 2) =
              true) := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          exact ⟨⟨hi_pred.1, hne⟩, hi_pred.2⟩
        simp only [hcond, and_self, ↓reduceIte, beq_iff_eq] at hc
        exact hc
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    set i := (cnfTokens p).length
    have hilt : i < (cnfTokens (p ++ c :: q)).length := by
      simp [i, cnfTokens, List.flatMap_append, clauseTokens_length]
    have hst : isClauseStart (cnfTokens (p ++ c :: q)) i = true :=
      (cnfTokens_clause_starts _ hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hci := hsat i hilt
    simp only [hst, ↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq] at hci
    obtain ⟨j, hjk, hjeq⟩ := hci
    have hcl_len := (hex c (by simp)).1
    have hjc : j < c.length := hcl_len.symm ▸ hjk
    have hij_lt : i + j < (cnfTokens (p ++ c :: q)).length := by
      simp only [i, cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
        clauseTokens_length]; omega
    have htok : (cnfTokens (p ++ c :: q)).getD (i + j) 0 = litToken (c[j]'hjc) := by
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hjc]
    refine (Clause.eval_eq_true_iff σ c).mpr ⟨c[j]'hjc, List.getElem_mem hjc, ?_⟩
    have hσj := hσ_eq hij_lt (htok ▸ litToken_ne_zero _)
    rw [htok, litToken_var] at hσj
    rw [hσj, hjeq, htok, litToken_pol]

/-! ### Padding reduction from `EUThreeSAT` to `ExactKSAT k` (`k ≥ 3`) -/

/-- All `2 ^ d` sign combinations on the `d` fresh padding variables `0, …, d - 1`: each clause in
`padSignCombos d` has length `d` and variables `[0, …, d - 1]`. -/
def padSignCombos : ℕ → List (Clause ℕ)
  | 0 => [[]]
  | d + 1 => (padSignCombos d).flatMap fun p ↦ [p ++ [(d, false)], p ++ [(d, true)]]

private theorem map_fst_of_mem_padSignCombos :
    ∀ {d : ℕ} {p : Clause ℕ}, p ∈ padSignCombos d → p.map Prod.fst = List.range d
  | 0, _, hp => by obtain rfl := List.mem_singleton.mp hp; rfl
  | d + 1, _, hp => by
    obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [List.map_append, map_fst_of_mem_padSignCombos hq, List.range_succ]

private theorem exists_falsified_padSignCombos (σ : ℕ → Bool) :
    ∀ d : ℕ, ∃ p ∈ padSignCombos d, Clause.eval σ p = false
  | 0 => ⟨[], List.mem_singleton.mpr rfl, rfl⟩
  | d + 1 => by
    obtain ⟨q, hq, hqev⟩ := exists_falsified_padSignCombos σ d
    refine ⟨q ++ [(d, !(σ d))], List.mem_flatMap.mpr ⟨q, hq, by cases σ d <;> simp⟩, ?_⟩
    rw [Bool.eq_false_iff]
    intro hev
    obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hev
    rcases List.mem_append.mp hl with hlq | hld
    · exact Bool.false_ne_true (hqev.symm.trans ((Clause.eval_eq_true_iff σ q).mpr ⟨l, hlq, hlσ⟩))
    · obtain rfl := List.mem_singleton.mp hld
      cases hsd : σ d <;> simp [hsd] at hlσ

private def expandClauseToK (d : ℕ) (c : Clause ℕ) : CNF ℕ :=
  let shifted := c.map fun l ↦ (l.1 + d, l.2)
  (padSignCombos d).map fun p ↦ shifted ++ p

private theorem isExactDistinct_expandClauseToK (d : ℕ) {c : Clause ℕ}
    (hc : Clause.IsExactDistinct 3 c) : CNF.IsExactDistinct (3 + d) (expandClauseToK d c) := by
  intro c' hc'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
  have hpv := map_fst_of_mem_padSignCombos hp
  have hplen : p.length = d := by simpa using congrArg List.length hpv
  refine ⟨by simp [hc.1, hplen], ?_⟩
  rw [List.map_append, hpv, List.map_map]
  have hsh : (Prod.fst ∘ fun l : Literal ℕ ↦ (l.1 + d, l.2)) = (· + d) ∘ Prod.fst := rfl
  rw [hsh, ← List.map_map]
  refine List.nodup_append.mpr ⟨hc.2.map (add_left_injective d), List.nodup_range, ?_⟩
  intro x hx y hy hxy
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
  have hylt : y < d := List.mem_range.mp hy
  omega

private theorem eval_pad_iff (σ : ℕ → Bool) (base : Clause ℕ) (d : ℕ) :
    CNF.eval σ ((padSignCombos d).map fun p ↦ base ++ p) = true ↔ Clause.eval σ base = true := by
  rw [CNF.eval, List.all_eq_true]
  constructor
  · intro hall
    obtain ⟨p, hp, hpf⟩ := exists_falsified_padSignCombos σ d
    obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp
      (hall _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    rcases List.mem_append.mp hl with hb | hp'
    · exact (Clause.eval_eq_true_iff σ base).mpr ⟨l, hb, hlσ⟩
    · exact absurd (hpf.symm.trans ((Clause.eval_eq_true_iff σ p).mpr ⟨l, hp', hlσ⟩))
        Bool.false_ne_true
  · intro hc c' hc'
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨l₀, hl₀, hl₀σ⟩ := (Clause.eval_eq_true_iff σ base).mp hc
    exact (Clause.eval_eq_true_iff σ _).mpr ⟨l₀, List.mem_append_left _ hl₀, hl₀σ⟩

private theorem eval_expandClauseToK_iff (d : ℕ) (σ : ℕ → Bool) (c : Clause ℕ) :
    CNF.eval σ (expandClauseToK d c) = true ↔ Clause.eval (fun v ↦ σ (v + d)) c = true := by
  rw [expandClauseToK, eval_pad_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact ⟨l₀, hl₀, hσ⟩
  · rintro ⟨l₀, hl₀, hσ⟩
    exact ⟨(l₀.1 + d, l₀.2), List.mem_map_of_mem hl₀, hσ⟩

/-- Total polynomial-time reduction from `EUThreeSAT` to `ExactKSAT k` (for `k ≥ 3`): checks
`exactKSATSyntaxCheck 3`, shifts variables by `k - 3`, and expands every 3-literal clause by all
`2 ^ (k - 3)` sign combinations on `{0, …, k - 4}`; rejects malformed inputs with `[[]]`. -/
def toExactKSAT (k : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  if exactKSATSyntaxCheck 3 φ then φ.flatMap (expandClauseToK (k - 3)) else [[]]

/-- Total correctness of `toExactKSAT k` for every `k ≥ 3`. -/
theorem mem_exactKSAT_toExactKSAT_iff {k : ℕ} (hk : 3 ≤ k) (φ : CNF ℕ) :
    toExactKSAT k φ ∈ ExactKSAT k ↔ φ ∈ EUThreeSAT := by
  set d := k - 3
  have hkd : 3 + d = k := by omega
  unfold toExactKSAT
  split_ifs with hs
  · have hφ : CNF.IsExactDistinct 3 φ := (exactKSATSyntaxCheck_iff 3 φ).mp hs
    have hex : CNF.IsExactDistinct k (φ.flatMap (expandClauseToK d)) := by
      rw [← hkd]
      intro c' hc'
      obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.mp hc'
      exact isExactDistinct_expandClauseToK d (hφ c hc) c' hc'
    refine ⟨fun ⟨_, σ, hσ⟩ ↦ ⟨hφ, fun v ↦ σ (v + d), ?_⟩, fun ⟨_, σ, hσ⟩ ↦ ⟨hex, ?_⟩⟩
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      exact (eval_expandClauseToK_iff d σ c).mp ((CNF.eval_flatMap_eq_true_iff σ _ _).mp hσ c hc)
    · refine ⟨fun u ↦ if d ≤ u then σ (u - d) else false, ?_⟩
      rw [CNF.eval_flatMap_eq_true_iff]
      intro c hc
      rw [eval_expandClauseToK_iff]
      have hshift : (fun v ↦ if d ≤ v + d then σ (v + d - d) else false) = σ :=
        funext fun v ↦ by simp
      rw [hshift]
      exact (CNF.eval_eq_true_iff σ φ).mp hσ c hc
  · have hns : ¬ CNF.IsExactDistinct 3 φ := fun h ↦ hs ((exactKSATSyntaxCheck_iff 3 φ).mpr h)
    refine iff_of_false (fun ⟨hex, _⟩ ↦ ?_) fun ⟨h, _⟩ ↦ hns h
    have h0 := (hex [] (List.mem_singleton.mpr rfl)).1
    simp only [List.length_nil] at h0
    omega

private lemma litToken_shift (d : ℕ) (l : Literal ℕ) :
    litToken (l.1 + d, l.2) = litToken l + 2 * d := by
  unfold litToken; cases l.2 <;> simp <;> omega

private def tokExpand3 (d : ℕ) (t₀ t₁ t₂ : ℕ) : List ℕ :=
  (padSignCombos d).flatMap fun p ↦ t₀ :: t₁ :: t₂ :: exactClauseTokens p

private lemma tokExpand3_eq (d : ℕ) (a b c : Literal ℕ) :
    tokExpand3 d (litToken a + 2 * d) (litToken b + 2 * d) (litToken c + 2 * d) =
      cnfTokens (expandClauseToK d [a, b, c]) := by
  simp only [tokExpand3, cnfTokens, expandClauseToK, List.flatMap_map, exactClauseTokens,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, litToken_shift]

private def tokToExactKSAT (k : ℕ) (ts : List ℕ) : List ℕ :=
  if tokExactKSATCheck 3 ts then
    (List.range ts.length).flatMap fun i ↦
      if isClauseStart ts i then
        tokExpand3 (k - 3) (ts.getD i 0 + 2 * (k - 3))
          (ts.getD (i + 1) 0 + 2 * (k - 3)) (ts.getD (i + 2) 0 + 2 * (k - 3))
      else []
  else [0]

private lemma tokToExactKSAT_cnfTokens (k : ℕ) (φ : CNF ℕ) :
    tokToExactKSAT k (cnfTokens φ) = cnfTokens (toExactKSAT k φ) := by
  unfold tokToExactKSAT toExactKSAT
  rw [tokExactKSATCheck_cnfTokens]
  split_ifs with hok
  · have h3 := (exactKSATSyntaxCheck_iff 3 φ).mp hok
    conv_rhs => rw [cnfTokens, List.flatMap_assoc]
    refine flatMap_cnfTokens_clause_starts
      (fun s i ↦ tokExpand3 (k - 3) (s.getD i 0 + 2 * (k - 3))
        (s.getD (i + 1) 0 + 2 * (k - 3)) (s.getD (i + 2) 0 + 2 * (k - 3)))
      (fun c ↦ (expandClauseToK (k - 3) c).flatMap exactClauseTokens) φ fun p c q heq ↦ ?_
    have hclen := (h3 c (by rw [heq]; simp)).1
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d₀, _ | _⟩⟩⟩
    · simp at hclen
    · simp at hclen
    · simp at hclen
    · have h0 := cnfTokens_getD_seg p [a, b, d₀] q (r := 0) (by simp [clauseTokens_length])
      have h1 := cnfTokens_getD_seg p [a, b, d₀] q (r := 1) (by simp [clauseTokens_length])
      have h2 := cnfTokens_getD_seg p [a, b, d₀] q (r := 2) (by simp [clauseTokens_length])
      rw [Nat.add_zero] at h0
      rw [h0, h1, h2, clauseTokens_getD_lt [a, b, d₀] (r := 0) (by simp),
        clauseTokens_getD_lt [a, b, d₀] (r := 1) (by simp),
        clauseTokens_getD_lt [a, b, d₀] (r := 2) (by simp)]
      exact tokExpand3_eq (k - 3) a b d₀
    · simp at hclen
  · rfl

private lemma computableInPolyTime_cons_list {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fg : α → ℕ} {fgs : α → List ℕ}
    (hg : ComputableInPolyTime ea encodeBinaryNat fg)
    (hgs : ComputableInPolyTime ea encodeBinaryNatList fgs) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ fg x :: fgs x) :=
  (hg.prodMk hgs).comp computableInPolyTime_cons_binNatList

private lemma computableInPolyTime_padList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List ℕ} (hf : ComputableInPolyTime ea encodeBinaryNatList f) (d : ℕ) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (padSignCombos d).flatMap fun p ↦ f x ++ exactClauseTokens p) := by
  have haux : ∀ ps : List (Clause ℕ), ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ ps.flatMap fun p ↦ f x ++ exactClauseTokens p) := by
    intro ps
    induction ps with
    | nil => exact computableInPolyTime_const ea encodeBinaryNatList []
    | cons p ps ih =>
      have hone := (hf.prodMk (computableInPolyTime_const ea encodeBinaryNatList
        (exactClauseTokens p))).comp computableInPolyTime_append_binNatList
      exact (hone.prodMk ih).comp computableInPolyTime_append_binNatList
  exact haux (padSignCombos d)

/-- `toExactKSAT k` is computable in polynomial time under `encCNF` for every fixed `k : ℕ`. -/
theorem computableInPolyTime_toExactKSAT (k : ℕ) :
    ComputableInPolyTime encCNF encCNF (toExactKSAT k) := by
  let encI := encodeProdList encodeBinaryNatList unaryUnit
  have hs : ComputableInPolyTime encI encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hsh (off : ℕ) := (((hs.prodMk (polyTime_add hi
      (computableInPolyTime_const encI unaryUnit off))).comp
      computableInPolyTime_getD_binNatList).prodMk
      (computableInPolyTime_const encI encodeBinaryNat (2 * (k - 3)))).comp
    computableInPolyTime_add_binNat
  have hpre := computableInPolyTime_cons_list (hsh 0) <|
    computableInPolyTime_cons_list (hsh 1) <|
    computableInPolyTime_cons_list (hsh 2) (computableInPolyTime_const encI encodeBinaryNatList [])
  have hexp : ComputableInPolyTime encI encodeBinaryNatList (fun q ↦
      tokExpand3 (k - 3) (q.1.getD q.2 0 + 2 * (k - 3))
        (q.1.getD (q.2 + 1) 0 + 2 * (k - 3)) (q.1.getD (q.2 + 2) 0 + 2 * (k - 3))) :=
    (computableInPolyTime_padList hpre (k - 3)).of_eq fun q ↦ by
      dsimp only [Function.comp_apply, id_eq]
      simp only [tokExpand3, Nat.add_zero, List.cons_append, List.nil_append]
  have hbuild := computableInPolyTime_build_flatMap_binNatList
    computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite (computableInPolyTime_isClauseStart hs hi) hexp
      (computableInPolyTime_const encI encodeBinaryNatList []))
  have htok : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList (tokToExactKSAT k) :=
    (ComputableInPolyTime.ite (computableInPolyTime_tokExactKSATCheck 3) hbuild
      (computableInPolyTime_const encodeBinaryNatList encodeBinaryNatList [0])).of_eq fun _ ↦ rfl
  exact computableInPolyTime_of_raw
    ((computableInPolyTime_cnfTokens.comp htok).comp computableInPolyTime_encodeBinaryNatList_raw)
    fun φ ↦ by simp [encCNF_apply, tokToExactKSAT_cnfTokens]

/-- `EUThreeSAT` polynomial-time many-one reduces to `ExactKSAT k` for all `k ≥ 3`. -/
theorem polyTimeReducible_EUThreeSAT_exactKSAT {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeManyOneReducible encCNF encCNF EUThreeSAT (ExactKSAT k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨toExactKSAT k, computableInPolyTime_toExactKSAT k,
      fun φ ↦ (mem_exactKSAT_toExactKSAT_iff hk φ).symm⟩

/-! ### Reduction from `threeSATLanguage` to `EUThreeSAT` and `NP`-completeness -/

private def padClause1 (l₀ : Literal ℕ) : CNF ℕ :=
  (padSignCombos 2).map fun p ↦ (l₀.1 + 3, l₀.2) :: p

private def padClause2 (l₀ l₁ : Literal ℕ) : CNF ℕ :=
  (padSignCombos 1).map fun p ↦ (l₀.1 + 3, l₀.2) :: (l₁.1 + 3, l₁.2) :: p

private def padThreeLits (l₀ l₁ l₂ : Literal ℕ) : CNF ℕ :=
  if l₀.1 = l₁.1 then
    if l₀.2 = l₁.2 then
      if l₀.1 = l₂.1 then (if l₀.2 = l₂.2 then padClause1 l₀ else []) else padClause2 l₀ l₂
    else []
  else if l₀.1 = l₂.1 then
    if l₀.2 = l₂.2 then padClause2 l₀ l₁ else []
  else if l₁.1 = l₂.1 then
    if l₁.2 = l₂.2 then padClause2 l₀ l₁ else []
  else [[(l₀.1 + 3, l₀.2), (l₁.1 + 3, l₁.2), (l₂.1 + 3, l₂.2)]]

private def threeSATToEUThree (Φ : ThreeSATInstance) : CNF ℕ :=
  Φ.clauses.flatMap fun c ↦ padThreeLits (c.1.1.val, c.1.2) (c.2.1.1.val, c.2.1.2)
    (c.2.2.1.val, c.2.2.2)

private lemma isExactThree_padThreeLits (l₀ l₁ l₂ : Literal ℕ) :
    CNF.IsExactDistinct 3 (padThreeLits l₀ l₁ l₂) := by
  have h1 (a : Literal ℕ) : CNF.IsExactDistinct 3 (padClause1 a) := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hv := map_fst_of_mem_padSignCombos hp
    have hl : p.length = 2 := by simpa using congrArg List.length hv
    refine ⟨by simp [hl], ?_⟩
    rw [List.map_cons, hv, List.nodup_cons]
    exact ⟨by intro hm; simp [List.mem_range] at hm, List.nodup_range⟩
  have h2 (a b : Literal ℕ) (hne : a.1 ≠ b.1) : CNF.IsExactDistinct 3 (padClause2 a b) := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hv := map_fst_of_mem_padSignCombos hp
    have hl : p.length = 1 := by simpa using congrArg List.length hv
    refine ⟨by simp [hl], ?_⟩
    rw [List.map_cons, List.map_cons, hv, List.nodup_cons, List.nodup_cons]
    refine ⟨by intro hm; simp only [List.mem_cons, List.mem_range] at hm; omega,
      by intro hm; simp only [List.mem_range] at hm; omega, List.nodup_range⟩
  unfold padThreeLits
  split_ifs with h01 hb01 h02 hb02 h02' hb02' h12 hb12
  · exact h1 l₀
  · intro _ h; cases h
  · exact h2 l₀ l₂ h02
  · intro _ h; cases h
  · exact h2 l₀ l₁ h01
  · intro _ h; cases h
  · exact h2 l₀ l₁ h01
  · intro _ h; cases h
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma eval_padThreeLits_iff (σ : ℕ → Bool) (l₀ l₁ l₂ : Literal ℕ) :
    CNF.eval σ (padThreeLits l₀ l₁ l₂) = true ↔
      σ (l₀.1 + 3) = l₀.2 ∨ σ (l₁.1 + 3) = l₁.2 ∨ σ (l₂.1 + 3) = l₂.2 := by
  have h1 (a : Literal ℕ) : CNF.eval σ (padClause1 a) = true ↔ σ (a.1 + 3) = a.2 := by
    simpa [padClause1, Clause.eval, Literal.eval] using eval_pad_iff σ [(a.1 + 3, a.2)] 2
  have h2 (a b : Literal ℕ) :
      CNF.eval σ (padClause2 a b) = true ↔ σ (a.1 + 3) = a.2 ∨ σ (b.1 + 3) = b.2 := by
    simpa [padClause2, Clause.eval, Literal.eval] using
      eval_pad_iff σ [(a.1 + 3, a.2), (b.1 + 3, b.2)] 1
  rcases l₀ with ⟨v₀, b₀⟩; rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
  unfold padThreeLits
  dsimp only
  by_cases h01 : v₀ = v₁
  · subst h01
    by_cases hb01 : b₀ = b₁
    · subst hb01
      by_cases h02 : v₀ = v₂
      · subst h02
        by_cases hb02 : b₀ = b₂
        · subst hb02; simp [h1]
        · simp only [↓reduceIte, hb02, CNF.eval, List.all_nil, true_iff]
          cases σ (v₀ + 3) <;> cases b₀ <;> cases b₂ <;> simp_all
      · simp only [↓reduceIte, h02, h2]; tauto
    · simp only [↓reduceIte, hb01, CNF.eval, List.all_nil, true_iff]
      cases σ (v₀ + 3) <;> cases b₀ <;> cases b₁ <;> simp_all
  · by_cases h02 : v₀ = v₂
    · subst h02
      by_cases hb02 : b₀ = b₂
      · subst hb02; simp only [↓reduceIte, h01, h2]; tauto
      · simp only [↓reduceIte, h01, hb02, CNF.eval, List.all_nil, true_iff]
        cases σ (v₀ + 3) <;> cases b₀ <;> cases b₂ <;> simp_all
    · by_cases h12 : v₁ = v₂
      · subst h12
        by_cases hb12 : b₁ = b₂
        · subst hb12; simp only [↓reduceIte, h01, h2]; tauto
        · simp only [↓reduceIte, h01, hb12, CNF.eval, List.all_nil, true_iff]
          cases σ (v₁ + 3) <;> cases b₁ <;> cases b₂ <;> simp_all
      · simp [h01, h02, h12, CNF.eval, Clause.eval, Literal.eval]

private lemma threeSATToEUThree_mem_iff (Φ : ThreeSATInstance) :
    threeSATToEUThree Φ ∈ EUThreeSAT ↔ Φ ∈ threeSATLanguage := by
  rw [EUThreeSAT, mem_exactKSAT_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  have hex : CNF.IsExactDistinct 3 (threeSATToEUThree Φ) := fun c' hc' ↦ by
    obtain ⟨c, _, hc'⟩ := List.mem_flatMap.mp hc'
    exact isExactThree_padThreeLits _ _ _ c' hc'
  rw [and_iff_right hex]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v ↦ σ (v.val + 3), fun c hc ↦ ?_⟩
    have := (CNF.eval_flatMap_eq_true_iff σ Φ.clauses _).mp hσ c hc
    exact (eval_padThreeLits_iff σ _ _ _).mp this
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ if h : 3 ≤ u ∧ u - 3 < Φ.numVars then τ ⟨u - 3, h.2⟩ else false, ?_⟩
    unfold threeSATToEUThree
    rw [CNF.eval_flatMap_eq_true_iff]
    intro c hc
    rw [eval_padThreeLits_iff]
    have hsat := ThreeSATClause.satisfies_iff.mp (hτ c hc)
    have hval (v : Fin Φ.numVars) :
        (if h : 3 ≤ v.val + 3 ∧ v.val + 3 - 3 < Φ.numVars then τ ⟨v.val + 3 - 3, h.2⟩ else false) =
          τ v := by
      have h1 : 3 ≤ v.val + 3 ∧ v.val + 3 - 3 < Φ.numVars := ⟨by omega, by simp⟩
      split_ifs
      exact congrArg τ (Fin.ext (Nat.add_sub_cancel v.val 3))
    simpa only [hval] using hsat

private lemma computableInPolyTime_threeSATToEUThree :
    ComputableInPolyTime encodeThreeSAT encCNF threeSATToEUThree := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hv1 := computableInPolyTime_clauseLit1Var
  have hb1 := computableInPolyTime_clauseLit1Pol
  have hv2 := computableInPolyTime_clauseLit2Var
  have hb2 := computableInPolyTime_clauseLit2Pol
  have hv3 := computableInPolyTime_clauseLit3Var
  have hb3 := computableInPolyTime_clauseLit3Pol
  have mkTok := fun {fv : ThreeSATInstance × ℕ → ℕ} {fb : ThreeSATInstance × ℕ → Bool}
      (hfv : ComputableInPolyTime enc unaryUnit fv)
      (hfb : ComputableInPolyTime enc encodeBool fb) ↦
    (polyTime_add (polyTime_mul (computableInPolyTime_const enc unaryUnit 2)
        (polyTime_add hfv (computableInPolyTime_const enc unaryUnit 3)))
      (ComputableInPolyTime.ite hfb
        (computableInPolyTime_const enc unaryUnit 2)
        (computableInPolyTime_const enc unaryUnit 1))).comp computableInPolyTime_unary_to_bin
  have ht1 := mkTok hv1 hb1
  have ht2 := mkTok hv2 hb2
  have ht3 := mkTok hv3 hb3
  have hnil := computableInPolyTime_const enc encodeBinaryNatList []
  have hp1 := computableInPolyTime_padList (computableInPolyTime_cons_list ht1 hnil) 2
  have hp12 := computableInPolyTime_padList
    (computableInPolyTime_cons_list ht1 (computableInPolyTime_cons_list ht2 hnil)) 1
  have hp13 := computableInPolyTime_padList
    (computableInPolyTime_cons_list ht1 (computableInPolyTime_cons_list ht3 hnil)) 1
  have h3 := computableInPolyTime_cons_list ht1 <| computableInPolyTime_cons_list ht2 <|
    computableInPolyTime_cons_list ht3 (computableInPolyTime_const enc encodeBinaryNatList [0])
  have hclause := ComputableInPolyTime.ite (polyTime_eq hv1 hv2)
    (ComputableInPolyTime.ite (hb1.beq_bool hb2)
      (ComputableInPolyTime.ite (polyTime_eq hv1 hv3)
        (ComputableInPolyTime.ite (hb1.beq_bool hb3) hp1 hnil) hp13) hnil)
    (ComputableInPolyTime.ite (polyTime_eq hv1 hv3)
      (ComputableInPolyTime.ite (hb1.beq_bool hb3) hp12 hnil)
      (ComputableInPolyTime.ite (polyTime_eq hv2 hv3)
        (ComputableInPolyTime.ite (hb2.beq_bool hb3) hp12 hnil) h3))
  have htok := computableInPolyTime_build_flatMap_binNatList
    computableInPolyTime_numClauses_threeSAT hclause
  refine computableInPolyTime_of_raw (htok.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun Φ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [encCNF_apply]
  congr 1
  rw [threeSATToEUThree, cnfTokens, List.flatMap_assoc]
  have hstep : ∀ (a b c : Literal ℕ),
      (if a.1 = b.1 then
        if a.2 = b.2 then
          if a.1 = c.1 then (if a.2 = c.2 then cnfTokens (padClause1 a) else [])
          else cnfTokens (padClause2 a c)
        else []
      else if a.1 = c.1 then
        if a.2 = c.2 then cnfTokens (padClause2 a b) else []
      else if b.1 = c.1 then
        if b.2 = c.2 then cnfTokens (padClause2 a b) else []
      else [litToken (a.1 + 3, a.2), litToken (b.1 + 3, b.2), litToken (c.1 + 3, c.2), 0]) =
      (padThreeLits a b c).flatMap exactClauseTokens := by
    intro a b c
    unfold padThreeLits
    split_ifs <;> simp [cnfTokens, exactClauseTokens]
  have hflat : (List.range Φ.clauses.length).flatMap (fun j ↦
      (padThreeLits ((Φ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0,
          (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false)
        ((Φ.clauses[j]?.map fun c ↦ c.2.1.1.val).getD 0,
          (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false)
        ((Φ.clauses[j]?.map fun c ↦ c.2.2.1.val).getD 0,
          (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false)).flatMap exactClauseTokens) =
      Φ.clauses.flatMap (fun c ↦ (padThreeLits (c.1.1.val, c.1.2) (c.2.1.1.val, c.2.1.2)
        (c.2.2.1.val, c.2.2.2)).flatMap exactClauseTokens) := by
    have hmap : Φ.clauses = (List.finRange Φ.clauses.length).map fun j ↦ Φ.clauses[j.val] :=
      List.ext_getElem (by simp) fun j hj _ ↦ by simp
    conv_rhs => rw [hmap, List.flatMap_map]
    have hfr : (List.finRange Φ.clauses.length).map Fin.val = List.range Φ.clauses.length :=
      List.ext_getElem (by simp) fun j _ _ ↦ by simp
    rw [← hfr, List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    simp
  rw [← hflat]
  refine List.flatMap_congr fun j hj ↦ ?_
  have hlt := List.mem_range.mp hj
  simp only [clauseLit1Var_of_lt hlt, clauseLit1Pol_of_lt hlt, clauseLit2Var_of_lt hlt,
    clauseLit2Pol_of_lt hlt, clauseLit3Var_of_lt hlt, clauseLit3Pol_of_lt hlt,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
    decide_eq_true_eq, beq_iff_eq]
  rw [← hstep]
  simp only [cnfTokens, padClause1, padClause2, List.flatMap_map, exactClauseTokens,
    List.map_cons, List.cons_append, List.nil_append, litToken]

/-- `ExactKSAT k` is unconditionally `NP`-hard for all `k ≥ 3`. -/
theorem exactKSAT_npHard {k : ℕ} (hk : 3 ≤ k) : IsNPHard encCNF (ExactKSAT k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToEUThree, computableInPolyTime_threeSATToEUThree,
        fun Φ ↦ (threeSATToEUThree_mem_iff Φ).symm⟩).trans
      (polyTimeReducible_EUThreeSAT_exactKSAT hk))

/-- **Exact $k$-SAT is `NP`-complete** for every fixed `k ≥ 3`. -/
theorem exactKSAT_npComplete {k : ℕ} (hk : 3 ≤ k) : IsNPComplete encCNF (ExactKSAT k) :=
  isNPComplete_iff.mpr ⟨exactKSAT_mem_NP k, exactKSAT_npHard hk⟩

/-! ### Internal non-vacuity check -/

private theorem exactKSAT_nonempty_and_nontrivial {k : ℕ} (hk : 1 ≤ k) :
    ([(List.range k).map fun i ↦ (i, true)] ∈ ExactKSAT k) ∧
      CNF.IsExactDistinct k (padSignCombos k) ∧ padSignCombos k ∉ ExactKSAT k := by
  refine ⟨⟨fun c hc ↦ ?_, fun _ ↦ true, ?_⟩, fun c hc ↦ ?_, fun ⟨_, σ, hσ⟩ ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hc
    refine ⟨by simp, ?_⟩
    simpa [List.map_map, Function.comp_def] using List.nodup_range
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact (Clause.eval_eq_true_iff _ _).mpr
      ⟨(0, true), List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩, rfl⟩
  · have hv := map_fst_of_mem_padSignCombos hc
    exact ⟨by simpa using congrArg List.length hv, hv ▸ List.nodup_range⟩
  · obtain ⟨p, hp, hpf⟩ := exists_falsified_padSignCombos σ k
    have hpt := (CNF.eval_eq_true_iff σ _).mp hσ p hp
    exact Bool.false_ne_true (hpf.symm.trans hpt)

end PaperLib.Computability
