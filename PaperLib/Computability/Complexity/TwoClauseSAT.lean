module

public import PaperLib.Computability.Complexity.ExactKSAT

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Bounded-Occurrence `(2/3, B2)`-SAT (`TwoClauseThreeSAT`) and `NP`-Completeness
Formalizes bounded-occurrence 3-SAT where every clause has `2` or `3` literals (or `≤ 3` literals)
on pairwise distinct variables and every occurring variable appears in `2` clauses positively and
`2` clauses negatively (`TwoClauseThreeSAT`, `AtMostThreeTwoClauseSAT`), proving `NP`-completeness
under `PaperLib.Computability.encCNF` using standard Lean axioms.
## Main definitions & results
- `litClauseCount`, `IsAtMostThreeTwoClause`, `IsTwoClauseThree`, `TwoClauseThreeSAT`,
  `AtMostThreeTwoClauseSAT`, `twoOccPaddingGadget`, `toTwoClauseThreeSAT`.
- `twoClauseThreeSAT_mem_NP`, `atMostThreeTwoClauseSAT_mem_NP`,
  `mem_twoClauseThreeSAT_toTwoClauseThreeSAT_iff`,
  `mem_atMostThreeTwoClauseSAT_toTwoClauseThreeSAT_iff`,
  `computableInPolyTime_toTwoClauseThreeSAT`, `twoClauseThreeSAT_npHard`,
  `twoClauseThreeSAT_npComplete`, `atMostThreeTwoClauseSAT_npHard`,
  `atMostThreeTwoClauseSAT_npComplete`.
## References
- C. A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete Appl. Math. 8 (1984),
  85–89, `doi:10.1016/0166-218X(84)90081-7`.
- P. Berman, M. Karpinski, and A. D. Scott, ECCC TR03-049, 2003.
- C. H. Papadimitriou, *Computational Complexity*, Addison-Wesley, 1994, Prop. 9.3.
-/
public section

namespace PaperLib.Computability
open _root_.Computability

/-! ### CNF variable lists, relabeling, and balanced `(2, 2)`-occurrence predicates -/

/-- Relabel variables in a clause along `f : U → V`. -/
@[expose] def Clause.relabel {U V : Type*} (f : U → V) (c : Clause U) : Clause V :=
  c.map fun l ↦ (f l.1, l.2)
/-- Relabel variables in a CNF formula along `f : U → V`. -/
@[expose] def CNF.relabel {U V : Type*} (f : U → V) (φ : CNF U) : CNF V := φ.map (Clause.relabel f)
/-- List of variable occurrences across all clauses of a CNF formula. -/
@[expose] def CNF.vars {V : Type*} (φ : CNF V) : List V := φ.flatMap (List.map Prod.fst)
private theorem CNF.vars_relabel {U V : Type*} (f : U → V) (φ : CNF U) :
    (φ.relabel f).vars = φ.vars.map f := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [CNF.vars, CNF.relabel, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; congr 1; simp [Clause.relabel, List.map_map, Function.comp_def]
private theorem CNF.eval_relabel {U V : Type*} (f : U → V) (σ : V → Bool) (φ : CNF U) :
    CNF.eval σ (φ.relabel f) = CNF.eval (σ ∘ f) φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [CNF.relabel, List.map_cons, CNF.eval, List.all_cons] at ih ⊢
    rw [ih]; congr 1; simp only [Clause.relabel, Clause.eval, List.any_map]; rfl
private theorem Clause.eval_eq_true_iff' {V : Type*} (σ : V → Bool) (c : Clause V) :
    Clause.eval σ c = true ↔ ∃ l ∈ c, σ l.1 = l.2 := by simp [Clause.eval, Literal.eval]
private theorem CNF.eval_eq_true_iff' {V : Type*} (σ : V → Bool) (φ : CNF V) :
    CNF.eval σ φ = true ↔ ∀ c ∈ φ, Clause.eval σ c = true := by simp [CNF.eval]
private theorem CNF.eval_append {V : Type*} (σ : V → Bool) (φ ψ : CNF V) :
    CNF.eval σ (φ ++ ψ) = (CNF.eval σ φ && CNF.eval σ ψ) := by simp [CNF.eval]
private theorem CNF.eval_flatMap_eq_true_iff' {α V : Type*} (σ : V → Bool) (l : List α)
    (f : α → CNF V) : CNF.eval σ (l.flatMap f) = true ↔ ∀ a ∈ l, CNF.eval σ (f a) = true := by
  simp [CNF.eval, List.all_eq_true]
/-- Number of clauses in `φ : CNF V` containing the signed literal `(v, b)`. -/
@[expose] def litClauseCount {V : Type*} [DecidableEq V] (φ : CNF V) (v : V) (b : Bool) : ℕ :=
  φ.countP fun c ↦ decide ((v, b) ∈ c)
/-- Invariance of `litClauseCount` under injective variable relabeling. -/
theorem litClauseCount_relabel {U V : Type*} [DecidableEq U] [DecidableEq V] {f : U → V}
    (hf : Function.Injective f) (φ : CNF U) (u : U) (b : Bool) :
    litClauseCount (φ.relabel f) (f u) b = litClauseCount φ u b := by
  simp only [litClauseCount, CNF.relabel, List.countP_map]; refine List.countP_congr fun c _ ↦ ?_
  simp only [Function.comp_apply, decide_eq_true_eq, Clause.relabel, List.mem_map]
  exact ⟨fun ⟨⟨u', b'⟩, hmem, heq⟩ ↦ by
    obtain ⟨hfu, hb⟩ := Prod.mk.inj heq; exact hb ▸ hf hfu ▸ hmem, fun hmem ↦ ⟨(u, b), hmem, rfl⟩⟩
/-- Width-`≤ 3` distinct-variable CNF formulas with `2` positive and `2` negative occurrences per
occurring variable. -/
def IsAtMostThreeTwoClause {V : Type*} [DecidableEq V] (φ : CNF V) : Prop :=
  (∀ c ∈ φ, c.length ≤ 3 ∧ (c.map Prod.fst).Nodup) ∧
    ∀ v ∈ φ.vars, ∀ b : Bool, litClauseCount φ v b = 2
/-- `(2/3, B2)`-SAT predicate: width-`2`/`3` distinct-variable clauses and `(2, 2)` occurrences. -/
@[expose] def IsTwoClauseThree {V : Type*} [DecidableEq V] (φ : CNF V) : Prop :=
  (∀ c ∈ φ, 2 ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup) ∧
    ∀ v ∈ φ.vars, ∀ b : Bool, litClauseCount φ v b = 2
/-- Every `IsTwoClauseThree` formula satisfies `IsAtMostThreeTwoClause`. -/
theorem IsTwoClauseThree.isAtMostThreeTwoClause {V : Type*} [DecidableEq V] {φ : CNF V}
    (h : IsTwoClauseThree φ) : IsAtMostThreeTwoClause φ :=
  ⟨fun c hc ↦ (h.1 c hc).2, h.2⟩
/-- Injectively relabeling variables preserves `IsTwoClauseThree`. -/
theorem IsTwoClauseThree.relabel {U V : Type*} [DecidableEq U] [DecidableEq V] {f : U → V}
    (hf : Function.Injective f) {φ : CNF U} (h : IsTwoClauseThree φ) :
    IsTwoClauseThree (φ.relabel f) := by
  refine ⟨fun c hc ↦ ?_, fun v hv b ↦ ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; obtain ⟨h2, h3, hnd⟩ := h.1 d hd
    have hmap : (d.relabel f).map Prod.fst = (d.map Prod.fst).map f := by
      simp [Clause.relabel, List.map_map, Function.comp_def]
    exact ⟨by simpa [Clause.relabel] using h2, by simpa [Clause.relabel] using h3,
      hmap ▸ hnd.map hf⟩
  · rw [CNF.vars_relabel] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; rw [litClauseCount_relabel hf]; exact h.2 u hu b
/-- The `(2/3, B2)`-SAT decision language over `CNF ℕ`. -/
@[expose] def TwoClauseThreeSAT : Set (CNF ℕ) := {φ | IsTwoClauseThree φ ∧ φ.Satisfiable}
/-- The width-`≤ 3` balanced `(2, 2)`-occurrence SAT decision language over `CNF ℕ`. -/
def AtMostThreeTwoClauseSAT : Set (CNF ℕ) := {φ | IsAtMostThreeTwoClause φ ∧ φ.Satisfiable}
/-- Every member of `TwoClauseThreeSAT` lies in `AtMostThreeTwoClauseSAT`. -/
theorem twoClauseThreeSAT_subset_atMostThreeTwoClauseSAT :
    TwoClauseThreeSAT ⊆ AtMostThreeTwoClauseSAT :=
  fun _ ⟨hs, hsat⟩ ↦ ⟨hs.isAtMostThreeTwoClause, hsat⟩

/-! ### Token-stream indexing helpers and `NP`-membership -/
private lemma litToken_ne_zero (l : Literal ℕ) : litToken l ≠ 0 := by
  unfold litToken; split_ifs <;> omega
private lemma litToken_var (l : Literal ℕ) : (litToken l - 1) / 2 = l.1 := by
  unfold litToken; cases l.2
  · simp
  · simp; omega
private lemma litToken_pol (l : Literal ℕ) : decide (litToken l % 2 = 0) = l.2 := by
  unfold litToken; cases l.2 <;> simp
private def isClauseStart (ts : List ℕ) (i : ℕ) : Bool :=
  decide (i = 0) || decide (ts.getD (i - 1) 0 = 0)
private lemma clauseTokens_length (c : Clause ℕ) : (exactClauseTokens c).length = c.length + 1 := by
  simp [exactClauseTokens]
private lemma clauseTokens_getD_lt (c : Clause ℕ) {r : ℕ} (hr : r < c.length) :
    (exactClauseTokens c).getD r 0 = litToken (c[r]'hr) := by
  rw [exactClauseTokens, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hr]),
    List.getElem?_map, List.getElem?_eq_getElem hr]; rfl
private lemma clauseTokens_getD_end (c : Clause ℕ) : (exactClauseTokens c).getD c.length 0 = 0 := by
  rw [exactClauseTokens, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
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
    · have hi' : i - (exactClauseTokens c).length < (cnfTokens ψ).length := by
        simp only [cnfTokens, List.flatMap_cons, List.length_append] at hi ⊢; omega
      obtain ⟨p, c', q, r, rfl, hr, heq⟩ := ih hi'
      exact ⟨c :: p, c', q, r, rfl, hr, by
        simp only [cnfTokens, List.flatMap_cons, List.length_append] at heq ⊢; omega⟩
private lemma cnfTokens_clause_starts (φ : CNF ℕ) {i : ℕ} (hi : i < (cnfTokens φ).length) :
    isClauseStart (cnfTokens φ) i = true ↔ ∃ p c q, φ = p ++ c :: q ∧ i = (cnfTokens p).length := by
  simp only [isClauseStart, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hst; obtain ⟨p, c, q, r, rfl, hr, rfl⟩ := cnfTokens_getD_decompose φ hi
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨p, c, q, rfl, by omega⟩
    · exfalso; rcases hst with h0 | hprev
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
      have hlen : (cnfTokens (p' ++ [c₀])).length = (cnfTokens p').length + c₀.length + 1 := by
        simp [cnfTokens, List.flatMap_append, clauseTokens_length]; omega
      rw [hlen, show (cnfTokens p').length + c₀.length + 1 - 1 =
          (cnfTokens p').length + c₀.length by omega]
      have heq : (p' ++ [c₀]) ++ c :: q = p' ++ c₀ :: (c :: q) := by simp
      rw [heq, cnfTokens_getD_seg p' c₀ (c :: q) (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_end c₀]
private lemma count_cnfTokens_clause_starts (P : List ℕ → ℕ → Bool) (Q : Clause ℕ → Bool)
    (φ : CNF ℕ)
    (hmatch : ∀ p c q, φ = p ++ c :: q → P (cnfTokens (p ++ c :: q)) (cnfTokens p).length = Q c) :
    ((List.range (cnfTokens φ).length).filter fun i ↦
      isClauseStart (cnfTokens φ) i && P (cnfTokens φ) i).length = φ.countP Q := by
  have haux : ∀ (pre suf : CNF ℕ), (∀ p c q, suf = p ++ c :: q →
        P (cnfTokens ((pre ++ p) ++ c :: q)) (cnfTokens (pre ++ p)).length = Q c) →
      ((List.range (cnfTokens suf).length).filter fun r ↦
        let s := cnfTokens (pre ++ suf); let i := (cnfTokens pre).length + r
        isClauseStart s i && P s i).length = suf.countP Q := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _; simp [cnfTokens]
    | cons c ψ ih =>
      intro hm; set L := (exactClauseTokens c).length; set s := cnfTokens (pre ++ c :: ψ)
      have hL : 0 < L := by simp [L, clauseTokens_length]
      have hlen_split : (cnfTokens (c :: ψ)).length = L + (cnfTokens ψ).length := by
        simp [L, cnfTokens]
      rw [hlen_split, List.range_add, List.filter_append, List.length_append, List.filter_map,
        List.length_map]
      have hst0 : isClauseStart s (cnfTokens pre).length = true :=
        (cnfTokens_clause_starts (pre ++ c :: ψ) (by
          simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
            clauseTokens_length]; omega)).mpr ⟨pre, c, ψ, rfl, rfl⟩
      have hst_pos : ∀ r, 0 < r → r < L →
          isClauseStart s ((cnfTokens pre).length + r) = false := fun r hr1 hr2 ↦ by
        rw [Bool.eq_false_iff]; intro h
        have hrlt : r - 1 < c.length := by simp [L, clauseTokens_length] at hr2; omega
        have hne0 : s.getD ((cnfTokens pre).length + r - 1) 0 ≠ 0 := by
          rw [show (cnfTokens pre).length + r - 1 = (cnfTokens pre).length + (r - 1) by omega,
            cnfTokens_getD_seg pre c ψ (by omega), clauseTokens_getD_lt c hrlt]
          exact litToken_ne_zero _
        simp only [isClauseStart, Bool.or_eq_true, decide_eq_true_eq] at h
        exact h.elim (by omega) hne0
      have hhead : ((List.range L).filter fun r ↦
          isClauseStart s ((cnfTokens pre).length + r) && P s ((cnfTokens pre).length + r)).length =
          if Q c then 1 else 0 := by
        rw [show L = 1 + (L - 1) by omega, List.range_add, List.filter_append, List.length_append,
          List.filter_map, List.length_map]
        have hrest : ((List.range (L - 1)).filter
            ((fun r ↦ isClauseStart s ((cnfTokens pre).length + r) &&
              P s ((cnfTokens pre).length + r)) ∘ (1 + ·))) = [] :=
          List.filter_eq_nil_iff.mpr fun t ht ↦ by
            have := List.mem_range.mp ht; simp [hst_pos (1 + t) (by omega) (by omega)]
        rw [hrest, List.length_nil, Nat.add_zero]
        have hq : P s (cnfTokens pre).length = Q c := by simpa using hm [] c ψ rfl
        simp only [List.range_one, List.filter_cons, List.filter_nil, Nat.add_zero, hst0,
          Bool.true_and, hq]
        cases Q c <;> rfl
      have htail := ih (pre ++ [c]) fun p c' q heq ↦ by
        simpa [List.append_assoc] using hm (c :: p) c' q (by simp [heq])
      have hpre_eq : (cnfTokens (pre ++ [c])).length = (cnfTokens pre).length + L := by
        simp [L, cnfTokens, List.flatMap_append]
      have hlist_eq : pre ++ [c] ++ ψ = pre ++ c :: ψ := by simp
      have htail' : ((List.range (cnfTokens ψ).length).filter (fun x ↦
          isClauseStart s ((cnfTokens pre).length + (L + x)) &&
            P s ((cnfTokens pre).length + (L + x)))).length = ψ.countP Q := by
        rw [← htail]; congr 1; refine List.filter_congr fun r _ ↦ ?_
        dsimp only [s]; rw [← hlist_eq, hpre_eq, Nat.add_assoc]
      rw [hhead, List.countP_cons]; change _ + _ = _; rw [← htail']
      have hcomp : (fun x ↦ isClauseStart s ((cnfTokens pre).length + (L + x)) &&
          P s ((cnfTokens pre).length + (L + x))) =
          ((fun r ↦ isClauseStart s ((cnfTokens pre).length + r) &&
            P s ((cnfTokens pre).length + r)) ∘ (L + ·)) := rfl
      rw [← hcomp]; omega
  simpa only [show (cnfTokens []).length = 0 from rfl, Nat.zero_add, List.nil_append] using
    haux [] φ fun p c q heq ↦ by simpa using hmatch p c q heq
private def tokClauseLen (ts : List ℕ) (i : ℕ) : ℕ :=
  if ts.getD i 0 = 0 then 0 else if ts.getD (i + 1) 0 = 0 then 1
  else if ts.getD (i + 2) 0 = 0 then 2 else if ts.getD (i + 3) 0 = 0 then 3 else 4
private lemma tokClauseLen_seg (p : CNF ℕ) (c : Clause ℕ) (q : CNF ℕ) :
    tokClauseLen (cnfTokens (p ++ c :: q)) (cnfTokens p).length = min c.length 4 := by
  have hlt (r : ℕ) (hr : r < c.length) :
      (cnfTokens (p ++ c :: q)).getD ((cnfTokens p).length + r) 0 ≠ 0 := by
    rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega), clauseTokens_getD_lt c hr]
    exact litToken_ne_zero _
  have hend : (cnfTokens (p ++ c :: q)).getD ((cnfTokens p).length + c.length) 0 = 0 := by
    rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega), clauseTokens_getD_end c]
  have h0 (hc : 0 < c.length) :
      (cnfTokens (p ++ c :: q)).getD (cnfTokens p).length 0 ≠ 0 := by simpa using hlt 0 hc
  unfold tokClauseLen; rcases c with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons, Nat.add_zero] at hend ⊢
  · simp only [hend, ↓reduceIte]; rfl
  · simp only [h0 (by simp), hend, ↓reduceIte]; rfl
  · simp only [h0 (by simp), hlt 1 (by simp), hend, ↓reduceIte]; rfl
  · simp only [h0 (by simp), hlt 1 (by simp), hlt 2 (by simp), hend, ↓reduceIte]; rfl
  · simp only [h0 (by simp), hlt 1 (by simp), hlt 2 (by simp), hlt 3 (by simp), ↓reduceIte]; omega
private def tokBalancedCheck (minLen : ℕ) (ts : List ℕ) : Bool :=
  ((List.range ts.length).all fun i ↦ if isClauseStart ts i then
      let len := tokClauseLen ts i
      decide (minLen ≤ len) && decide (len ≤ 3) &&
        (List.range len).all fun j ↦ (List.range j).all fun j' ↦
          !decide ((ts.getD (i + j') 0 - 1) / 2 = (ts.getD (i + j) 0 - 1) / 2)
    else true) &&
  ((List.range ts.length).all fun i ↦ if ts.getD i 0 = 0 then true else
      let v := (ts.getD i 0 - 1) / 2
      decide (((List.range ts.length).filter fun c ↦
        isClauseStart ts c && (List.range (tokClauseLen ts c)).any fun j ↦
          decide ((ts.getD (c + j) 0 - 1) / 2 = v) &&
          !decide (ts.getD (c + j) 0 % 2 = 0)).length = 2) &&
      decide (((List.range ts.length).filter fun c ↦
        isClauseStart ts c && (List.range (tokClauseLen ts c)).any fun j ↦
          decide ((ts.getD (c + j) 0 - 1) / 2 = v) &&
          decide (ts.getD (c + j) 0 % 2 = 0)).length = 2))
private lemma tokBalancedCheck_cnfTokens (minLen : ℕ) (φ : CNF ℕ) :
    tokBalancedCheck minLen (cnfTokens φ) = true ↔
      (∀ c ∈ φ, minLen ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup) ∧
        ∀ v ∈ φ.vars, ∀ b : Bool, litClauseCount φ v b = 2 := by
  have hpart1 : ((List.range (cnfTokens φ).length).all fun i ↦ if isClauseStart (cnfTokens φ) i then
          let len := tokClauseLen (cnfTokens φ) i
          decide (minLen ≤ len) && decide (len ≤ 3) &&
            (List.range len).all fun j ↦ (List.range j).all fun j' ↦
              !decide (((cnfTokens φ).getD (i + j') 0 - 1) / 2 =
                ((cnfTokens φ).getD (i + j) 0 - 1) / 2)
        else true) = true ↔
      ∀ c ∈ φ, minLen ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup := by
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro hall c hc; obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
      have hilt : (cnfTokens p).length < (cnfTokens (p ++ c :: q)).length := by
        simp [cnfTokens, List.flatMap_append, clauseTokens_length]
      have hst : isClauseStart (cnfTokens (p ++ c :: q)) (cnfTokens p).length = true :=
        (cnfTokens_clause_starts _ hilt).mpr ⟨p, c, q, rfl, rfl⟩
      have hi := hall (cnfTokens p).length hilt
      simp only [hst, ↓reduceIte, tokClauseLen_seg, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hi
      have hc3 : c.length ≤ 3 := by omega
      have hmin : min c.length 4 = c.length := by omega
      rw [hmin] at hi
      refine ⟨hi.1.1, hc3, List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ ?_⟩
      simp only [List.length_map] at ha hb; simp only [List.getElem_map] at heq
      by_contra hne
      have hget (r : ℕ) (hr : r < c.length) :
          ((cnfTokens (p ++ c :: q)).getD ((cnfTokens p).length + r) 0 - 1) / 2 = c[r].1 := by
        rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hr, litToken_var]
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · have hnd := hi.2 b hb a hlt; rw [hget a ha, hget b hb] at hnd; exact hnd heq
      · have hnd := hi.2 a ha b hgt; rw [hget b hb, hget a ha] at hnd; exact hnd heq.symm
    · intro hall i hi
      by_cases hst : isClauseStart (cnfTokens φ) i = true
      · obtain ⟨p, c, q, rfl, rfl⟩ := (cnfTokens_clause_starts φ hi).mp hst
        obtain ⟨hmin, h3, hnd⟩ := hall c (by simp)
        have hm4 : min c.length 4 = c.length := by omega
        simp only [hst, ↓reduceIte, tokClauseLen_seg, hm4, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨⟨hmin, h3⟩, fun j hj j' hj' heq ↦ ?_⟩
        rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c (by omega), clauseTokens_getD_lt c hj,
          litToken_var, litToken_var] at heq
        have hfin : (⟨j', by simp; omega⟩ : Fin (c.map Prod.fst).length) = ⟨j, by simp; omega⟩ :=
          List.nodup_iff_injective_getElem.mp hnd (by simpa only [List.getElem_map] using heq)
        have : j' = j := congrArg Fin.val hfin; omega
      · simp [hst]
  have hcount_eq (h3 : ∀ c ∈ φ, c.length ≤ 3) (v : ℕ) (pol : Bool) :
      ((List.range (cnfTokens φ).length).filter fun c ↦
        isClauseStart (cnfTokens φ) c && (List.range (tokClauseLen (cnfTokens φ) c)).any fun j ↦
          decide (((cnfTokens φ).getD (c + j) 0 - 1) / 2 = v) &&
          (decide ((cnfTokens φ).getD (c + j) 0 % 2 = 0) == pol)).length =
      litClauseCount φ v pol := by
    refine count_cnfTokens_clause_starts (fun ts c ↦ (List.range (tokClauseLen ts c)).any fun j ↦
        decide ((ts.getD (c + j) 0 - 1) / 2 = v) && (decide (ts.getD (c + j) 0 % 2 = 0) == pol))
      (fun c ↦ decide ((v, pol) ∈ c)) φ fun p c q heq ↦ ?_
    have hc3 : c.length ≤ 3 := h3 c (by rw [heq]; simp)
    have hm4 : min c.length 4 = c.length := by omega
    apply Bool.eq_iff_iff.mpr; rw [tokClauseLen_seg, hm4]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨j, hj, hv, hp⟩
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hj, litToken_var] at hv
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hj, litToken_pol] at hp
      exact (Prod.ext hv hp : c[j]'hj = (v, pol)) ▸ List.getElem_mem hj
    · intro hmem; obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      exact ⟨j, hj, by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hj, litToken_var, hj_eq],
        by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hj, litToken_pol, hj_eq]⟩
  have hmem_vars (v : ℕ) : v ∈ φ.vars ↔ ∃ i < (cnfTokens φ).length, (cnfTokens φ).getD i 0 ≠ 0 ∧
        ((cnfTokens φ).getD i 0 - 1) / 2 = v := by
    constructor
    · intro hv
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hvc
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hc; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      exact ⟨(cnfTokens p).length + r, by
          simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
            clauseTokens_length]; omega,
        by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hr]; exact litToken_ne_zero _,
        by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hr, litToken_var]⟩
    · rintro ⟨i, hi, hne, rfl⟩; obtain ⟨p, c, q, r, rfl, hr, rfl⟩ := cnfTokens_getD_decompose φ hi
      have hrl : r < c.length := by
        by_contra hge; have hrc : r = c.length := by rw [clauseTokens_length] at hr; omega
        subst hrc; rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_end] at hne; exact hne rfl
      rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hrl, litToken_var]
      exact List.mem_flatMap.mpr ⟨c, by simp, List.mem_map_of_mem (List.getElem_mem hrl)⟩
  simp only [tokBalancedCheck, Bool.and_eq_true, hpart1]; refine and_congr_right fun hcl ↦ ?_
  have h3 : ∀ c ∈ φ, c.length ≤ 3 := fun c hc ↦ (hcl c hc).2.1
  simp only [List.all_eq_true, List.mem_range]
  have hpolF (v : ℕ) : ((List.range (cnfTokens φ).length).filter fun c ↦
        isClauseStart (cnfTokens φ) c && (List.range (tokClauseLen (cnfTokens φ) c)).any fun j ↦
          decide (((cnfTokens φ).getD (c + j) 0 - 1) / 2 = v) &&
          !decide ((cnfTokens φ).getD (c + j) 0 % 2 = 0)).length = litClauseCount φ v false :=
    hcount_eq h3 v false
  have hpolT (v : ℕ) : ((List.range (cnfTokens φ).length).filter fun c ↦
        isClauseStart (cnfTokens φ) c && (List.range (tokClauseLen (cnfTokens φ) c)).any fun j ↦
          decide (((cnfTokens φ).getD (c + j) 0 - 1) / 2 = v) &&
          decide ((cnfTokens φ).getD (c + j) 0 % 2 = 0)).length = litClauseCount φ v true :=
    hcount_eq h3 v true
  constructor
  · intro hall v hv b; obtain ⟨i, hi, hne, rfl⟩ := (hmem_vars v).mp hv; have hi' := hall i hi
    simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hpolF, hpolT] at hi'
    cases b <;> [exact hi'.1; exact hi'.2]
  · intro hall i hi
    split_ifs with h0
    · rfl
    · have hv : ((cnfTokens φ).getD i 0 - 1) / 2 ∈ φ.vars := (hmem_vars _).mpr ⟨i, hi, h0, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, hpolF, hpolT]
      exact ⟨hall _ hv false, hall _ hv true⟩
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
private lemma computableInPolyTime_tokClauseLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs : α → List ℕ} {fi : α → ℕ}
    (hfs : ComputableInPolyTime ea encodeBinaryNatList fs)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tokClauseLen (fs x) (fi x)) := by
  have h0 (d : ℕ) := (((hfs.prodMk (polyTime_add hfi
      (computableInPolyTime_const ea unaryUnit d))).comp
      computableInPolyTime_getD_binNatList).prodMk
      (computableInPolyTime_const ea encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  have h00 := (((hfs.prodMk hfi).comp computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const ea encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  exact (ComputableInPolyTime.ite h00 (computableInPolyTime_const ea unaryUnit 0)
    (ComputableInPolyTime.ite (h0 1) (computableInPolyTime_const ea unaryUnit 1)
      (ComputableInPolyTime.ite (h0 2) (computableInPolyTime_const ea unaryUnit 2)
        (ComputableInPolyTime.ite (h0 3) (computableInPolyTime_const ea unaryUnit 3)
          (computableInPolyTime_const ea unaryUnit 4))))).of_eq fun x ↦ by
    simp [tokClauseLen]
private theorem computableInPolyTime_tokBalancedCheck (minLen : ℕ) :
    ComputableInPolyTime encodeBinaryNatList encodeBool (tokBalancedCheck minLen) := by
  let encI := encodeProdList encodeBinaryNatList unaryUnit
  let encIJ := encodeProdList encI unaryUnit; let encIJJ := encodeProdList encIJ unaryUnit
  have hs1 : ComputableInPolyTime encI encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hs2 := (computableInPolyTime_fst encI unaryUnit).comp hs1
  have hi2 := (computableInPolyTime_fst encI unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hs3 := (computableInPolyTime_fst encIJ unaryUnit).comp hs2
  have hi3 := (computableInPolyTime_fst encIJ unaryUnit).comp hi2
  have hj3 := (computableInPolyTime_fst encIJ unaryUnit).comp hj2
  have hj'3 : ComputableInPolyTime encIJJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hclen1 := computableInPolyTime_tokClauseLen hs1 hi1
  have hvarJ := computableInPolyTime_tokVar
    ((hs3.prodMk (polyTime_add hi3 hj3)).comp computableInPolyTime_getD_binNatList)
  have hvarJ' := computableInPolyTime_tokVar
    ((hs3.prodMk (polyTime_add hi3 hj'3)).comp computableInPolyTime_getD_binNatList)
  have hnd := hclen1.forall_lt
    (hj2.forall_lt ((hvarJ'.prodMk hvarJ).comp computableInPolyTime_eq_binNat).not)
  have hpart1 := computableInPolyTime_length_binNatList.forall_lt
    (ComputableInPolyTime.ite (computableInPolyTime_isClauseStart hs1 hi1)
      (((polyTime_le (computableInPolyTime_const encI unaryUnit minLen) hclen1).and
        (polyTime_le hclen1 (computableInPolyTime_const encI unaryUnit 3))).and hnd)
      (computableInPolyTime_const encI encodeBool true))
  have hclen2 := computableInPolyTime_tokClauseLen hs2 hj2; have hvi3 := computableInPolyTime_tokVar
    ((hs3.prodMk hi3).comp computableInPolyTime_getD_binNatList)
  have hcj3 := (hs3.prodMk (polyTime_add hj3 hj'3)).comp computableInPolyTime_getD_binNatList
  have hveq3 := ((computableInPolyTime_tokVar hcj3).prodMk hvi3).comp computableInPolyTime_eq_binNat
  have hpol3 := hcj3.comp computableInPolyTime_mod2_eq_zero_binNat
  have hcntF := polyTime_eq ((hs1.comp computableInPolyTime_length_binNatList).count_lt
    ((computableInPolyTime_isClauseStart hs2 hj2).and (hclen2.exists_lt (hveq3.and hpol3.not))))
    (computableInPolyTime_const encI unaryUnit 2)
  have hcntT := polyTime_eq ((hs1.comp computableInPolyTime_length_binNatList).count_lt
    ((computableInPolyTime_isClauseStart hs2 hj2).and (hclen2.exists_lt (hveq3.and hpol3))))
    (computableInPolyTime_const encI unaryUnit 2)
  have hti0 := (((hs1.prodMk hi1).comp computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const encI encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  have hpart2 := computableInPolyTime_length_binNatList.forall_lt
    (ComputableInPolyTime.ite hti0 (computableInPolyTime_const encI encodeBool true)
      (hcntF.and hcntT))
  exact (hpart1.and hpart2).of_eq fun ts ↦ by simp [tokBalancedCheck]
private def tokWidth3SatVerifier (minLen : ℕ) (p : List ℕ × List Bool) : Bool :=
  let ts := p.1; let w := p.2
  tokBalancedCheck minLen ts &&
  ((List.range ts.length).all fun i ↦ (List.range ts.length).all fun j ↦
    if !decide (ts.getD i 0 = 0) && !decide (ts.getD j 0 = 0) &&
        decide ((ts.getD i 0 - 1) / 2 = (ts.getD j 0 - 1) / 2) then
      w.getD i false == w.getD j false else true) &&
  ((List.range ts.length).all fun i ↦
    if isClauseStart ts i then (List.range (tokClauseLen ts i)).any fun j ↦
      w.getD (i + j) false == decide (ts.getD (i + j) 0 % 2 = 0) else true)
private theorem computableInPolyTime_tokWidth3SatVerifier (minLen : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBool (tokWidth3SatVerifier minLen) := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit; let encIJ := encodeProdList encI unaryUnit
  have hts0 : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hw0 : ComputableInPolyTime enc id Prod.snd := computableInPolyTime_snd _ _
  have hlen0 := hts0.comp computableInPolyTime_length_binNatList
  have hts1 := (computableInPolyTime_fst enc unaryUnit).comp hts0
  have hw1 := (computableInPolyTime_fst enc unaryUnit).comp hw0
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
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
  have hcons := hlen0.forall_lt (((computableInPolyTime_fst enc unaryUnit).comp hlen0).forall_lt
    (ComputableInPolyTime.ite hcond
      ((polyTime_list_getD hw2 hi2).beq_bool (polyTime_list_getD hw2 hj2))
      (computableInPolyTime_const encIJ encodeBool true)))
  have hij2 := polyTime_add hi2 hj2
  have hsat := hlen0.forall_lt (ComputableInPolyTime.ite
    (computableInPolyTime_isClauseStart hts1 hi1)
    ((computableInPolyTime_tokClauseLen hts1 hi1).exists_lt ((polyTime_list_getD hw2 hij2).beq_bool
        (((hts2.prodMk hij2).comp computableInPolyTime_getD_binNatList).comp
          computableInPolyTime_mod2_eq_zero_binNat)))
    (computableInPolyTime_const encI encodeBool true))
  exact (((hts0.comp (computableInPolyTime_tokBalancedCheck minLen)).and hcons).and hsat).of_eq
    fun _ ↦ rfl
private lemma computableInPolyTime_cnfTokens :
    ComputableInPolyTime encCNF encodeBinaryNatList cnfTokens :=
  computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCNF) fun _ ↦ rfl
private theorem balancedWidth3SAT_mem_NP (minLen : ℕ) : InNP encCNF {φ : CNF ℕ |
      ((∀ c ∈ φ, minLen ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup) ∧
        ∀ v ∈ φ.vars, ∀ b : Bool, litClauseCount φ v b = 2) ∧ φ.Satisfiable} := by
  let V : CNF ℕ × List Bool → Bool := fun p ↦ tokWidth3SatVerifier minLen (cnfTokens p.1, p.2)
  have hV : ComputableInPolyTime (encodeProdList encCNF id) encodeBool V :=
    (((computableInPolyTime_fst encCNF id).comp computableInPolyTime_cnfTokens).prodMk
      (computableInPolyTime_snd encCNF id)).comp (computableInPolyTime_tokWidth3SatVerifier minLen)
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun φ ↦ ?_⟩; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsyn, σ, hσ⟩
    refine ⟨(cnfTokens φ).map fun t ↦ σ ((t - 1) / 2),
      by simpa only [List.length_map, Polynomial.eval_X, encCNF_apply] using
        length_le_length_encodeBinaryNatList (cnfTokens φ), ?_⟩
    have hgetW : ∀ {i : ℕ}, i < (cnfTokens φ).length →
        ((cnfTokens φ).map fun t ↦ σ ((t - 1) / 2)).getD i false =
          σ (((cnfTokens φ).getD i 0 - 1) / 2) := fun {i} hi ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hsynB := (tokBalancedCheck_cnfTokens minLen φ).mpr hsyn
    simp only [V, tokWidth3SatVerifier, hsynB, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, List.mem_range]
    refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
    · split_ifs with hcond
      · simp only [decide_eq_true_eq] at hcond; rw [hgetW hi, hgetW hj, hcond.2, beq_self_eq_true]
      · rfl
    · by_cases hst : isClauseStart (cnfTokens φ) i = true
      · obtain ⟨p, c, q, rfl, rfl⟩ := (cnfTokens_clause_starts φ hi).mp hst
        have hm4 : min c.length 4 = c.length := by have := (hsyn.1 c (by simp)).2.1; omega
        simp only [hst, ↓reduceIte, tokClauseLen_seg, hm4, List.any_eq_true, List.mem_range,
          beq_iff_eq]
        obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff' σ c).mp
          ((CNF.eval_eq_true_iff' σ _).mp hσ c (by simp))
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        have hilt : (cnfTokens p).length + j < (cnfTokens (p ++ c :: q)).length := by
          simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
            clauseTokens_length]; omega
        refine ⟨j, hj, ?_⟩
        rw [hgetW hilt, cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
          clauseTokens_getD_lt c hj, litToken_var, litToken_pol, hlσ]
      · simp [hst]
  · rintro ⟨w, _, hacc⟩
    simp only [V, tokWidth3SatVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hacc
    obtain ⟨⟨hsynB, hcons⟩, hsat⟩ := hacc
    have hsyn := (tokBalancedCheck_cnfTokens minLen φ).mp hsynB; refine ⟨hsyn, ?_⟩
    let σ : ℕ → Bool := fun v ↦ match (List.range (cnfTokens φ).length).find? fun i ↦
        !decide ((cnfTokens φ).getD i 0 = 0) && decide (((cnfTokens φ).getD i 0 - 1) / 2 = v) with
      | some i => w.getD i false | none => false
    have hσ_eq : ∀ {j : ℕ}, j < (cnfTokens φ).length → (cnfTokens φ).getD j 0 ≠ 0 →
        σ (((cnfTokens φ).getD j 0 - 1) / 2) = w.getD j false := by
      intro j hj hne; dsimp only [σ]
      have hex_i : ∃ i ∈ List.range (cnfTokens φ).length, (!decide ((cnfTokens φ).getD i 0 = 0) &&
            decide (((cnfTokens φ).getD i 0 - 1) / 2 = ((cnfTokens φ).getD j 0 - 1) / 2)) = true :=
        ⟨j, List.mem_range.mpr hj, by simp only [hne, decide_false, Bool.not_false, Bool.true_and,
          decide_true]⟩
      cases hfind : (List.range (cnfTokens φ).length).find? (fun i ↦
          !decide ((cnfTokens φ).getD i 0 = 0) &&
            decide (((cnfTokens φ).getD i 0 - 1) / 2 = ((cnfTokens φ).getD j 0 - 1) / 2)) with
      | none => obtain ⟨i, hi, hp⟩ := hex_i; exact absurd hp (List.find?_eq_none.mp hfind i hi)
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
        simp only [hcond, and_self, ↓reduceIte, beq_iff_eq] at hc; exact hc
    refine ⟨σ, (CNF.eval_eq_true_iff' σ φ).mpr fun c hc ↦ ?_⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    have hilt : (cnfTokens p).length < (cnfTokens (p ++ c :: q)).length := by
      simp [cnfTokens, List.flatMap_append, clauseTokens_length]
    have hst : isClauseStart (cnfTokens (p ++ c :: q)) (cnfTokens p).length = true :=
      (cnfTokens_clause_starts _ hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hci := hsat (cnfTokens p).length hilt
    have hm4 : min c.length 4 = c.length := by have := (hsyn.1 c (by simp)).2.1; omega
    simp only [hst, ↓reduceIte, tokClauseLen_seg, hm4, List.any_eq_true, List.mem_range,
      beq_iff_eq] at hci
    obtain ⟨j, hjc, hjeq⟩ := hci
    have hij_lt : (cnfTokens p).length + j < (cnfTokens (p ++ c :: q)).length := by
      simp only [cnfTokens, List.flatMap_append, List.flatMap_cons, List.length_append,
        clauseTokens_length]; omega
    have htok : (cnfTokens (p ++ c :: q)).getD ((cnfTokens p).length + j) 0 = litToken (c[j]'hjc) :=
      by rw [cnfTokens_getD_seg p c q (by rw [clauseTokens_length]; omega),
        clauseTokens_getD_lt c hjc]
    refine (Clause.eval_eq_true_iff' σ c).mpr ⟨c[j]'hjc, List.getElem_mem hjc, ?_⟩
    have hσj := hσ_eq hij_lt (htok ▸ litToken_ne_zero _)
    rw [htok, litToken_var] at hσj; rw [hσj, hjeq, htok, litToken_pol]
/-- `AtMostThreeTwoClauseSAT` belongs to `InNP encCNF`. -/
theorem atMostThreeTwoClauseSAT_mem_NP : InNP encCNF AtMostThreeTwoClauseSAT := by
  have hset : AtMostThreeTwoClauseSAT = {φ : CNF ℕ |
      ((∀ c ∈ φ, 0 ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup) ∧
        ∀ v ∈ φ.vars, ∀ b : Bool, litClauseCount φ v b = 2) ∧ φ.Satisfiable} :=
    Set.ext fun φ ↦ by simp [AtMostThreeTwoClauseSAT, IsAtMostThreeTwoClause]
  rw [hset]; exact balancedWidth3SAT_mem_NP 0
/-- `TwoClauseThreeSAT` belongs to `InNP encCNF`. -/
theorem twoClauseThreeSAT_mem_NP : InNP encCNF TwoClauseThreeSAT := balancedWidth3SAT_mem_NP 2

/-! ### The 7-clause `(2, 2)`-occurrence padding gadget -/

/-- 7-clause ternary padding gadget on `(x, 0), …, (x, 5)` adding one `((x, 0), b)` occurrence
and balanced `(2, 2)` occurrences on `(x, 1), …, (x, 5)`. -/
def twoOccPaddingGadget {W : Type*} (x : W) (b : Bool) : CNF (W × ℕ) :=
  let x₀ := (x, 0); let y₁ := (x, 1); let y₂ := (x, 2)
  let y₃ := (x, 3); let y₄ := (x, 4); let y₅ := (x, 5)
  [ [(x₀, b), (y₁, true), (y₂, false)], [(y₁, true), (y₃, true), (y₄, false)],
    [(y₁, false), (y₃, true), (y₄, false)],
    [(y₁, false), (y₄, true), (y₅, false)],
    [(y₂, true), (y₄, true), (y₅, false)],
    [(y₂, true), (y₃, false), (y₅, true)],
    [(y₂, false), (y₃, false), (y₅, true)] ]
private def modelGadget (b : Bool) : CNF (Fin 6) :=
  [ [(0, b), (1, true), (2, false)], [(1, true), (3, true), (4, false)],
    [(1, false), (3, true), (4, false)], [(1, false), (4, true), (5, false)],
    [(2, true), (4, true), (5, false)], [(2, true), (3, false), (5, true)],
    [(2, false), (3, false), (5, true)] ]
private def natPaddingGadget (x : ℕ) (b : Bool) : CNF ℕ :=
  (twoOccPaddingGadget x b).relabel fun p ↦ 6 * p.1 + p.2
private theorem natPaddingGadget_eq_relabel (x : ℕ) (b : Bool) :
    natPaddingGadget x b = (modelGadget b).relabel fun i : Fin 6 ↦ 6 * x + i.val := rfl
private theorem modelGadget_clauses (b : Bool) :
    ∀ c ∈ modelGadget b, c.length = 3 ∧ (c.map Prod.fst).Nodup := by cases b <;> decide
private theorem modelGadget_count_zero (b pol : Bool) :
    litClauseCount (modelGadget b) 0 pol = if pol = b then 1 else 0 := by
  cases b <;> cases pol <;> decide
private theorem modelGadget_count_succ (b : Bool) (a : Fin 5) (pol : Bool) :
    litClauseCount (modelGadget b) a.succ pol = 2 := by
  cases b <;> fin_cases a <;> cases pol <;> decide
private theorem modelGadget_eval_true (b x₀ : Bool) :
    CNF.eval (fun i : Fin 6 ↦ if i = 0 then x₀ else true) (modelGadget b) = true := by
  cases b <;> cases x₀ <;> decide
private theorem natPaddingGadget_clauses (x : ℕ) (b : Bool) {c : Clause ℕ}
    (hc : c ∈ natPaddingGadget x b) : 2 ≤ c.length ∧ c.length ≤ 3 ∧ (c.map Prod.fst).Nodup := by
  rw [natPaddingGadget_eq_relabel] at hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hlen, hnd⟩ := modelGadget_clauses b d hd
  have hinj : Function.Injective (fun i : Fin 6 ↦ 6 * x + i.val) :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
  have hmap : (d.relabel fun i : Fin 6 ↦ 6 * x + i.val).map Prod.fst =
      (d.map Prod.fst).map fun i : Fin 6 ↦ 6 * x + i.val := by
    simp [Clause.relabel, List.map_map, Function.comp_def]
  exact ⟨by simp [Clause.relabel, hlen], by simp [Clause.relabel, hlen], hmap ▸ hnd.map hinj⟩
private theorem litClauseCount_natPaddingGadget (x u : ℕ) (b pol : Bool) :
    litClauseCount (natPaddingGadget x b) u pol =
      if u / 6 = x then if u % 6 = 0 then (if pol = b then 1 else 0) else 2 else 0 := by
  by_cases hx : u / 6 = x
  · subst hx; simp only [↓reduceIte]; have hmod : u % 6 < 6 := Nat.mod_lt u (by omega)
    have hinj : Function.Injective (fun i : Fin 6 ↦ 6 * (u / 6) + i.val) :=
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
    have hu : u = (fun i : Fin 6 ↦ 6 * (u / 6) + i.val) ⟨u % 6, hmod⟩ := by dsimp only; omega
    rw [natPaddingGadget_eq_relabel]
    conv_lhs => arg 2; rw [hu]
    rw [litClauseCount_relabel hinj]
    have hfi : ∀ fi : Fin 6, litClauseCount (modelGadget b) fi pol =
        if fi.val = 0 then (if pol = b then 1 else 0) else 2 := fun fi ↦ by
      cases fi using Fin.cases with
      | zero => simpa using modelGadget_count_zero b pol
      | succ a => simpa using modelGadget_count_succ b a pol
    exact hfi ⟨u % 6, hmod⟩
  · simp only [hx, ↓reduceIte, litClauseCount, List.countP_eq_zero, decide_eq_true_eq]
    intro c hc hl; rw [natPaddingGadget_eq_relabel] at hc; obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨i, _⟩, -, heq⟩ := List.mem_map.mp hl
    have h1 : 6 * x + i.val = u := (Prod.mk.inj heq).1; have := i.isLt; omega
private theorem eval_natPaddingGadget_of_aux_true (x : ℕ) (b : Bool) (τ : ℕ → Bool)
    (haux : ∀ k, 1 ≤ k → k < 6 → τ (6 * x + k) = true) :
    CNF.eval τ (natPaddingGadget x b) = true := by
  rw [natPaddingGadget_eq_relabel, CNF.eval_relabel]
  have hfun : (τ ∘ fun i : Fin 6 ↦ 6 * x + i.val) =
      fun i : Fin 6 ↦ if i = 0 then τ (6 * x) else true := by
    funext i; fin_cases i
    · simp
    all_goals exact haux _ (by decide) (by decide)
  rw [hfun]; exact modelGadget_eval_true b (τ (6 * x))

/-! ### Token-index cyclic occurrence splitting and polynomial-time reduction -/
private def firstIdx (N : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range N).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !P j).length
private lemma firstIdx_eq_of_min {N j₀ : ℕ} {P : ℕ → Bool} (hj₀ : j₀ < N) (hP : P j₀ = true)
    (hmin : ∀ j < j₀, P j = false) : firstIdx N P = j₀ := by
  unfold firstIdx
  have hfilt : ((List.range N).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !P j) =
      List.range j₀ := by
    rw [← Nat.add_sub_of_le (Nat.le_of_lt hj₀), List.range_add, List.filter_append]
    have h1 : ((List.range j₀).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !P j) =
        List.range j₀ := List.filter_eq_self.mpr fun k hk ↦ by
      have hk' := List.mem_range.mp hk
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact fun j hj ↦ hmin j (by omega)
    have h2 : (((List.range (N - j₀)).map (j₀ + ·)).filter fun k ↦
        (List.range (k + 1)).all fun j ↦ !P j) = [] :=
      List.filter_eq_nil_iff.mpr fun k hk ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hk
        simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', not_forall]
        exact ⟨j₀, by omega, by simp [hP]⟩
    rw [h1, h2, List.append_nil]
  rw [hfilt, List.length_range]
private lemma firstIdx_eq_of_none {N : ℕ} {P : ℕ → Bool} (hnone : ∀ j < N, P j = false) :
    firstIdx N P = N := by
  unfold firstIdx
  have hfilt : ((List.range N).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !P j) =
      List.range N := List.filter_eq_self.mpr fun k hk ↦ by
    have hk' := List.mem_range.mp hk
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
    exact fun j hj ↦ hnone j (by omega)
  rw [hfilt, List.length_range]
private def sameVarAt (ts : List ℕ) (i j : ℕ) : Bool :=
  !decide (ts.getD j 0 = 0) && decide ((ts.getD j 0 - 1) / 2 = (ts.getD i 0 - 1) / 2)
private def nextOcc (ts : List ℕ) (i : ℕ) : ℕ :=
  let nxt := firstIdx ts.length fun j ↦ decide (i < j) && sameVarAt ts i j
  if nxt < ts.length then nxt else firstIdx ts.length (sameVarAt ts i)
private lemma sameVarAt_refl {ts : List ℕ} {i : ℕ} (hi : ts.getD i 0 ≠ 0) :
    sameVarAt ts i i = true := by
  simp only [sameVarAt, hi, decide_false, Bool.not_false, decide_true, Bool.and_self]
private lemma sameVarAt_ne_zero {ts : List ℕ} {i j : ℕ} (h : sameVarAt ts i j = true) :
    ts.getD j 0 ≠ 0 := by
  simp only [sameVarAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h.1
private lemma sameVarAt_symm {ts : List ℕ} {i j : ℕ} (hi : ts.getD i 0 ≠ 0)
    (h : sameVarAt ts i j = true) : sameVarAt ts j i = true := by
  simp only [sameVarAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h ⊢
  exact ⟨hi, h.2.symm⟩
private lemma sameVarAt_trans {ts : List ℕ} {i j k : ℕ}
    (h1 : sameVarAt ts i j = true) (h2 : sameVarAt ts j k = true) : sameVarAt ts i k = true := by
  simp only [sameVarAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨h2.1, h2.2.trans h1.2⟩
private lemma sameVarAt_congr {ts : List ℕ} {i j k : ℕ} (h : sameVarAt ts i j = true) :
    sameVarAt ts j k = sameVarAt ts i k := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameVarAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h ⊢
  rw [h.2]
private lemma nextOcc_spec {ts : List ℕ} {i : ℕ} (hi : i < ts.length) (hne : ts.getD i 0 ≠ 0) :
    let j := nextOcc ts i
    j < ts.length ∧ sameVarAt ts i j = true ∧
      ((i < j ∧ ∀ k, i < k → k < j → sameVarAt ts i k = false) ∨
       ((∀ k, i < k → k < ts.length → sameVarAt ts i k = false) ∧
        ∀ k < j, sameVarAt ts i k = false)) := by
  classical
  dsimp only [nextOcc]
  by_cases hex : ∃ k < ts.length, i < k ∧ sameVarAt ts i k = true
  · let j := Nat.find hex; have hj_spec := Nat.find_spec hex
    have hj_min : ∀ k < j, ¬ (k < ts.length ∧ i < k ∧ sameVarAt ts i k = true) :=
      fun k hk ↦ Nat.find_min hex hk
    have hfirst : firstIdx ts.length (fun k ↦ decide (i < k) && sameVarAt ts i k) = j := by
      refine firstIdx_eq_of_min hj_spec.1 (by dsimp only [j]; simp only [hj_spec.2.1, hj_spec.2.2,
        decide_true, Bool.and_self]) fun k hk ↦ ?_
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hj_min k hk ⟨lt_trans hk hj_spec.1, h.1, h.2⟩
    rw [hfirst, ite_eq_left_iff.mpr fun h ↦ absurd hj_spec.1 h]
    refine ⟨hj_spec.1, hj_spec.2.2, Or.inl ⟨hj_spec.2.1, fun k hik hkj ↦ ?_⟩⟩
    rw [Bool.eq_false_iff]; intro hk; exact hj_min k hkj ⟨lt_trans hkj hj_spec.1, hik, hk⟩
  · have hnone : ∀ k < ts.length, (decide (i < k) && sameVarAt ts i k) = false := fun k hk ↦ by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hex ⟨k, hk, h.1, h.2⟩
    rw [firstIdx_eq_of_none hnone, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
    have hex0 : ∃ k < ts.length, sameVarAt ts i k = true := ⟨i, hi, sameVarAt_refl hne⟩
    let j := Nat.find hex0; have hj_spec := Nat.find_spec hex0
    have hj_min : ∀ k < j, ¬ (k < ts.length ∧ sameVarAt ts i k = true) :=
      fun k hk ↦ Nat.find_min hex0 hk
    have hfirst0 : firstIdx ts.length (sameVarAt ts i) = j := by
      refine firstIdx_eq_of_min hj_spec.1 hj_spec.2 fun k hk ↦ ?_
      rw [Bool.eq_false_iff]; intro h; exact hj_min k hk ⟨lt_trans hk hj_spec.1, h⟩
    rw [hfirst0]; refine ⟨hj_spec.1, hj_spec.2, Or.inr ⟨fun k hik hk ↦ ?_, fun k hkj ↦ ?_⟩⟩
    · rw [Bool.eq_false_iff]; intro hk'; exact hex ⟨k, hk, hik, hk'⟩
    · rw [Bool.eq_false_iff]; intro hk'; exact hj_min k hkj ⟨lt_trans hkj hj_spec.1, hk'⟩
private lemma nextOcc_ne_self {ts : List ℕ} {i j : ℕ} (hi : i < ts.length) (hne : ts.getD i 0 ≠ 0)
    (hj : j < ts.length) (hji : j ≠ i) (hsame : sameVarAt ts i j = true) :
    nextOcc ts i ≠ i := by
  obtain ⟨_, _, ⟨hlt, _⟩ | ⟨hmax, hmin⟩⟩ := nextOcc_spec hi hne
  · omega
  · intro heq; rw [heq] at hmin; rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact Bool.false_ne_true ((hmin j hlt).symm.trans hsame)
    · exact Bool.false_ne_true ((hmax j hgt hj).symm.trans hsame)
private lemma nextOcc_inj {ts : List ℕ} {i₁ i₂ : ℕ} (hi₁ : i₁ < ts.length) (hne₁ : ts.getD i₁ 0 ≠ 0)
    (hi₂ : i₂ < ts.length) (hne₂ : ts.getD i₂ 0 ≠ 0)
    (heq : nextOcc ts i₁ = nextOcc ts i₂) : i₁ = i₂ := by
  obtain ⟨_, hs₁, hcase₁⟩ := nextOcc_spec hi₁ hne₁; obtain ⟨_, hs₂, hcase₂⟩ := nextOcc_spec hi₂ hne₂
  have hs12 : sameVarAt ts i₁ i₂ = true := by
    rw [← heq] at hs₂; exact sameVarAt_trans hs₁ (sameVarAt_symm hne₂ hs₂)
  rcases hcase₁ with ⟨hlt₁, hbet₁⟩ | ⟨hmax₁, hmin₁⟩ <;>
    rcases hcase₂ with ⟨hlt₂, hbet₂⟩ | ⟨hmax₂, hmin₂⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Bool.false_ne_true ((hbet₁ i₂ hlt (heq ▸ hlt₂)).symm.trans hs12)
    · exact Bool.false_ne_true
        ((hbet₂ i₁ hgt (heq.symm ▸ hlt₁)).symm.trans (sameVarAt_symm hne₁ hs12))
  · exact absurd (hmin₂ i₁ (heq ▸ hlt₁)) (by rw [sameVarAt_symm hne₁ hs12]; simp)
  · exact absurd (hmin₁ i₂ (heq.symm ▸ hlt₂)) (by rw [hs12]; simp)
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Bool.false_ne_true ((hmax₁ i₂ hlt hi₂).symm.trans hs12)
    · exact Bool.false_ne_true ((hmax₂ i₁ hgt hi₁).symm.trans (sameVarAt_symm hne₁ hs12))
private lemma exists_unique_prevOcc {ts : List ℕ} {i : ℕ}
    (hi : i < ts.length) (hne : ts.getD i 0 ≠ 0) :
    ∃! j, j < ts.length ∧ ts.getD j 0 ≠ 0 ∧ nextOcc ts j = i := by
  let S : Finset ℕ := (Finset.range ts.length).filter fun k ↦ sameVarAt ts i k = true
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, sameVarAt_refl hne⟩
  have hmaps : Set.MapsTo (nextOcc ts) (S : Set ℕ) (S : Set ℕ) := fun k hk ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hj, hsk, _⟩ := nextOcc_spec hk.1 (sameVarAt_ne_zero hk.2)
    exact ⟨hj, sameVarAt_trans hk.2 hsk⟩
  have hinj : Set.InjOn (nextOcc ts) (S : Set ℕ) := fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
    exact nextOcc_inj ha.1 (sameVarAt_ne_zero ha.2) hb.1 (sameVarAt_ne_zero hb.2) hab
  have hsurj : Set.SurjOn (nextOcc ts) (S : Set ℕ) (S : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le (nextOcc ts) hmaps hinj le_rfl
  obtain ⟨j, hjS, hji⟩ := hsurj hiS
  simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hjS
  have hnej := sameVarAt_ne_zero hjS.2
  refine ⟨j, ⟨hjS.1, hnej, hji⟩, fun j' ⟨hj'lt, hj'ne, hj'eq⟩ ↦
    nextOcc_inj hj'lt hj'ne hjS.1 hnej (hj'eq.trans hji.symm)⟩
private lemma const_of_nextOcc_imp {ts : List ℕ} {i₀ : ℕ} (hi₀ : i₀ < ts.length)
    (hne₀ : ts.getD i₀ 0 ≠ 0) (τ : ℕ → Bool)
    (himp : ∀ i < ts.length, ts.getD i 0 ≠ 0 → τ i = true → τ (nextOcc ts i) = true) :
    ∀ j < ts.length, sameVarAt ts i₀ j = true → τ j = τ i₀ := by
  classical
  have hmin_ex : ∃ m < ts.length, sameVarAt ts i₀ m = true := ⟨i₀, hi₀, sameVarAt_refl hne₀⟩
  let m := Nat.find hmin_ex; have hm_spec := Nat.find_spec hmin_ex
  have hm_min : ∀ k < m, ¬ (k < ts.length ∧ sameVarAt ts i₀ k = true) :=
    fun k hk ↦ Nat.find_min hmin_ex hk
  let S := (Finset.range ts.length).filter fun k ↦ sameVarAt ts i₀ k = true
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_spec.1, hm_spec.2⟩⟩
  let M := S.max' hSne; have hMS : M ∈ S := Finset.max'_mem S hSne
  have hMlt : M < ts.length := Finset.mem_range.mp (Finset.mem_filter.mp hMS).1
  have hsM : sameVarAt ts i₀ M = true := (Finset.mem_filter.mp hMS).2
  have hneM : ts.getD M 0 ≠ 0 := sameVarAt_ne_zero hsM
  have hstep : ∀ j < ts.length, sameVarAt ts i₀ j = true → m < j →
      ∃ p < j, sameVarAt ts i₀ p = true ∧ nextOcc ts p = j := by
    intro j hj hsj hmj; let T := (Finset.range j).filter fun k ↦ sameVarAt ts i₀ k = true
    have hTne : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmj, hm_spec.2⟩⟩
    let p := T.max' hTne; have hpT : p ∈ T := Finset.max'_mem T hTne
    have hplt : p < j := Finset.mem_range.mp (Finset.mem_filter.mp hpT).1
    have hsp : sameVarAt ts i₀ p = true := (Finset.mem_filter.mp hpT).2; refine ⟨p, hplt, hsp, ?_⟩
    obtain ⟨hnx_lt, hnx_s, hcase⟩ := nextOcc_spec (lt_trans hplt hj) (sameVarAt_ne_zero hsp)
    have hsp_j : sameVarAt ts p j = true := by rw [sameVarAt_congr hsp]; exact hsj
    rcases hcase with ⟨hp_lt, hbet⟩ | ⟨hmax, _⟩
    · by_contra hne_pj; rcases lt_or_gt_of_ne hne_pj with hlt | hgt
      · exact absurd (Finset.le_max' T _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlt, sameVarAt_trans hsp hnx_s⟩)) (not_le.mpr hp_lt)
      · exact Bool.false_ne_true ((hbet j hplt hgt).symm.trans hsp_j)
    · exact absurd hsp_j (by rw [hmax j hplt hj]; simp)
  have hnextM : nextOcc ts M = m := by
    obtain ⟨hnx_lt, hnx_s, hcase⟩ := nextOcc_spec hMlt hneM
    rcases hcase with ⟨hM_lt, _⟩ | ⟨_, hmin'⟩
    · exact absurd (Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnx_lt, sameVarAt_trans hsM hnx_s⟩)) (not_le.mpr hM_lt)
    · by_contra hne_Mm; rcases lt_or_gt_of_ne hne_Mm with hlt | hgt
      · exact hm_min _ hlt ⟨hnx_lt, sameVarAt_trans hsM hnx_s⟩
      · have hsm : sameVarAt ts M m = true := by rw [sameVarAt_congr hsM]; exact hm_spec.2
        exact Bool.false_ne_true ((hmin' m hgt).symm.trans hsm)
  have hup : ∀ j < ts.length, sameVarAt ts i₀ j = true → τ m = true → τ j = true := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hsj hτm
      by_cases hjm : j = m
      · exact hjm ▸ hτm
      · have hmj : m < j := by by_contra hle; exact hm_min j (by omega) ⟨hj, hsj⟩
        obtain ⟨p, hplt, hsp, hnextp⟩ := hstep j hj hsj hmj; rw [← hnextp]
        exact himp p (lt_trans hplt hj) (sameVarAt_ne_zero hsp)
          (ih p hplt (lt_trans hplt hj) hsp hτm)
  have hreachM : ∀ d : ℕ, ∀ j < ts.length, M - j = d → sameVarAt ts i₀ j = true →
      τ j = true → τ M = true := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj hd hsj hτj
      by_cases hjM : j = M
      · exact hjM ▸ hτj
      · have hleM : j ≤ M := Finset.le_max' S j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hsj⟩)
        have hnej := sameVarAt_ne_zero hsj; obtain ⟨hnx_lt, hnx_s, hcase⟩ := nextOcc_spec hj hnej
        rcases hcase with ⟨hj_lt, _⟩ | ⟨hmax, _⟩
        · have hle2 : nextOcc ts j ≤ M := Finset.le_max' S _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnx_lt, sameVarAt_trans hsj hnx_s⟩)
          exact ih (M - nextOcc ts j) (by omega) (nextOcc ts j) hnx_lt rfl
            (sameVarAt_trans hsj hnx_s) (himp j hj hnej hτj)
        · have hsjM : sameVarAt ts j M = true := by rw [sameVarAt_congr hsj]; exact hsM
          exact absurd hsjM (by rw [hmax M (by omega) hMlt]; simp)
  have hall_eq_m : ∀ j < ts.length, sameVarAt ts i₀ j = true → τ j = τ m := by
    intro j hj hsj
    cases hτm : τ m
    · rw [Bool.eq_false_iff]; intro hτj
      exact Bool.false_ne_true (hτm.symm.trans (hnextM ▸ himp M hMlt hneM
        (hreachM (M - j) j hj rfl hsj hτj)))
    · exact hup j hj hsj hτm
  intro j hj hsj; rw [hall_eq_m j hj hsj, hall_eq_m i₀ hi₀ (sameVarAt_refl hne₀)]
private def occClauses (ts : List ℕ) : CNF ℕ := (List.range ts.length).flatMap fun i ↦
    if isClauseStart ts i then
      [[(6 * i, decide (ts.getD i 0 % 2 = 0)), (6 * (i + 1), decide (ts.getD (i + 1) 0 % 2 = 0)),
        (6 * (i + 2), decide (ts.getD (i + 2) 0 % 2 = 0))]]
    else []
private def cycClauses (ts : List ℕ) : CNF ℕ := (List.range ts.length).flatMap fun i ↦
    if ts.getD i 0 = 0 then [] else [[(6 * i, false), (6 * nextOcc ts i, true)]]
private def padClauses (ts : List ℕ) : CNF ℕ := (List.range ts.length).flatMap fun i ↦
    if ts.getD i 0 = 0 then [] else natPaddingGadget i (!decide (ts.getD i 0 % 2 = 0))
private def rawTwoClause (φ : CNF ℕ) : CNF ℕ :=
  let ts := cnfTokens (φ ++ φ); occClauses ts ++ cycClauses ts ++ padClauses ts
/-- Polynomial-time many-one reduction from `EUThreeSAT` to `TwoClauseThreeSAT`. -/
def toTwoClauseThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  if exactKSATSyntaxCheck 3 φ then rawTwoClause φ else [[]]
private lemma countP_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.countP_append, ih]
private lemma cnfTokens_length_of_exact3 {ψ : CNF ℕ} (hψ : CNF.IsExactDistinct 3 ψ) :
    (cnfTokens ψ).length = 4 * ψ.length := by
  induction ψ with
  | nil => simp [cnfTokens]
  | cons c cs ih =>
    have hc := (hψ c (by simp)).1
    have hcs : CNF.IsExactDistinct 3 cs := fun d hd ↦ hψ d (List.mem_cons_of_mem _ hd)
    have hih := ih hcs; simp only [cnfTokens, List.flatMap_cons, List.length_append,
      clauseTokens_length, hc, List.length_cons] at hih ⊢; omega
private lemma cnfTokens_exact3_getD {ψ : CNF ℕ} (hψ : CNF.IsExactDistinct 3 ψ)
    {idx : ℕ} (hidx : idx < ψ.length) {r : ℕ} (hr : r < 4) :
    (cnfTokens ψ).getD (4 * idx + r) 0 = if h : r < 3 then
        litToken ((ψ[idx]'hidx)[r]'(by rw [(hψ _ (List.getElem_mem hidx)).1]; exact h))
      else 0 := by
  have hdecomp : ψ = ψ.take idx ++ ψ[idx]'hidx :: ψ.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hpre : CNF.IsExactDistinct 3 (ψ.take idx) := fun c hc ↦ hψ c (List.mem_of_mem_take hc)
  have hpre_len : (cnfTokens (ψ.take idx)).length = 4 * idx := by
    rw [cnfTokens_length_of_exact3 hpre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx)]
  have hc_len : (ψ[idx]'hidx).length = 3 := (hψ _ (List.getElem_mem hidx)).1
  conv_lhs => rw [hdecomp]
  rw [← hpre_len, cnfTokens_getD_seg _ _ _ (by rw [clauseTokens_length, hc_len]; omega)]
  split_ifs with h
  · exact clauseTokens_getD_lt _ (by omega)
  · have : r = 3 := by omega
    subst this; simpa [hc_len] using clauseTokens_getD_end (ψ[idx]'hidx)
private lemma isClauseStart_exact3_iff {ψ : CNF ℕ} (hψ : CNF.IsExactDistinct 3 ψ)
    {i : ℕ} (hi : i < (cnfTokens ψ).length) : isClauseStart (cnfTokens ψ) i = true ↔ i % 4 = 0 := by
  rw [cnfTokens_clause_starts ψ hi]
  constructor
  · rintro ⟨p, c, q, rfl, rfl⟩; have hp : CNF.IsExactDistinct 3 p := fun d hd ↦ hψ d (by simp [hd])
    rw [cnfTokens_length_of_exact3 hp]; omega
  · intro hmod; have hlen := cnfTokens_length_of_exact3 hψ
    have hidx : i / 4 < ψ.length := by omega
    refine ⟨ψ.take (i / 4), ψ[i / 4]'hidx, ψ.drop (i / 4 + 1),
      by rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop], ?_⟩
    have hp : CNF.IsExactDistinct 3 (ψ.take (i / 4)) := fun d hd ↦ hψ d (List.mem_of_mem_take hd)
    rw [cnfTokens_length_of_exact3 hp, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx)]; omega
private lemma isTwoClauseThree_rawTwoClause {φ : CNF ℕ} (hφ : CNF.IsExactDistinct 3 φ) :
    IsTwoClauseThree (rawTwoClause φ) := by
  set ψ : CNF ℕ := φ ++ φ; set ts : List ℕ := cnfTokens ψ
  have hψ : CNF.IsExactDistinct 3 ψ := fun c hc ↦ (List.mem_append.mp hc).elim (hφ c) (hφ c)
  have hts_len : ts.length = 4 * ψ.length := cnfTokens_length_of_exact3 hψ
  have hts_dup : ts = cnfTokens φ ++ cnfTokens φ := by simp [ts, ψ, cnfTokens]
  have hdup_occ : ∀ i < ts.length, ts.getD i 0 ≠ 0 →
      ∃ j < ts.length, j ≠ i ∧ sameVarAt ts i j = true := by
    intro i hi hne
    have hlen_sum : ts.length = (cnfTokens φ).length + (cnfTokens φ).length := by
      rw [hts_dup, List.length_append]
    by_cases hlt : i < (cnfTokens φ).length
    · refine ⟨i + (cnfTokens φ).length, by omega, by omega, ?_⟩
      have heq : ts.getD (i + (cnfTokens φ).length) 0 = ts.getD i 0 := by
        rw [hts_dup, getD_append_right _ _ _ (by omega), Nat.add_sub_cancel_right,
          getD_append_left _ _ _ hlt]
      simp only [sameVarAt, heq, hne, decide_false, Bool.not_false, decide_true, Bool.and_self]
    · refine ⟨i - (cnfTokens φ).length, by omega, by omega, ?_⟩
      have heq : ts.getD (i - (cnfTokens φ).length) 0 = ts.getD i 0 := by
        rw [hts_dup, getD_append_left _ _ _ (by omega), getD_append_right _ _ _ (by omega)]
      simp only [sameVarAt, heq, hne, decide_false, Bool.not_false, decide_true, Bool.and_self]
  have hnonzero_iff : ∀ i < ts.length, ts.getD i 0 ≠ 0 ↔ i % 4 < 3 := by
    intro i hi; have hidx : i / 4 < ψ.length := by omega
    have hg := cnfTokens_exact3_getD hψ hidx (Nat.mod_lt i (by omega))
    rw [show 4 * (i / 4) + i % 4 = i by omega] at hg; change ts.getD i 0 = _ at hg; rw [hg]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ litToken_ne_zero _⟩
    · exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
  refine ⟨fun c hc ↦ ?_, fun u hu pol ↦ ?_⟩
  · rcases List.mem_append.mp hc with hc12 | hc3
    · rcases List.mem_append.mp hc12 with hc1 | hc2
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc1
        split_ifs at hci with hst
        · obtain rfl := List.mem_singleton.mp hci; refine ⟨by simp, by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · cases hci
      · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc2
        have hilt : i < ts.length := List.mem_range.mp hi
        split_ifs at hci with h0
        · cases hci
        · obtain rfl := List.mem_singleton.mp hci
          have h0' : ts.getD i 0 ≠ 0 := h0; obtain ⟨j, hj, hji, hsame⟩ := hdup_occ i hilt h0'
          have hne_nxt := nextOcc_ne_self hilt h0' hj hji hsame; refine ⟨by simp, by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.nodup_nil, and_true, List.not_mem_nil, not_false_eq_true]
          change ¬ 6 * i = 6 * nextOcc ts i; exact fun h ↦ hne_nxt (by omega)
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc3
      split_ifs at hci with h0
      · cases hci
      · exact natPaddingGadget_clauses i _ hci
  · have hu_valid : u / 6 < ts.length ∧ ts.getD (u / 6) 0 ≠ 0 := by
      obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp hu; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp huc
      rcases List.mem_append.mp hc with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc1
          have hilt : i < ts.length := List.mem_range.mp hi
          split_ifs at hci with hst
          · obtain rfl := List.mem_singleton.mp hci
            have himod := (isClauseStart_exact3_iff hψ hilt).mp hst
            have hi2_lt : i + 2 < ts.length := by omega
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · rw [show 6 * i / 6 = i by omega]; exact ⟨hilt, (hnonzero_iff i hilt).mpr (by omega)⟩
            · rw [show 6 * (i + 1) / 6 = i + 1 by omega]
              exact ⟨by omega, (hnonzero_iff (i + 1) (by omega)).mpr (by omega)⟩
            · rw [show 6 * (i + 2) / 6 = i + 2 by omega]
              exact ⟨hi2_lt, (hnonzero_iff (i + 2) hi2_lt).mpr (by omega)⟩
          · cases hci
        · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc2; have hilt := List.mem_range.mp hi
          split_ifs at hci with h0
          · cases hci
          · obtain rfl := List.mem_singleton.mp hci
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl
            · rw [show 6 * i / 6 = i by omega]; exact ⟨hilt, h0⟩
            · rw [show 6 * nextOcc ts i / 6 = nextOcc ts i by omega]
              obtain ⟨hnx, hsame, _⟩ := nextOcc_spec hilt h0; exact ⟨hnx, sameVarAt_ne_zero hsame⟩
      · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc3; have hilt := List.mem_range.mp hi
        split_ifs at hci with h0
        · cases hci
        · rw [natPaddingGadget_eq_relabel] at hci
          obtain ⟨d, -, rfl⟩ := List.mem_map.mp hci; obtain ⟨⟨k, _⟩, -, heq⟩ := List.mem_map.mp hl
          have h1 : 6 * i + k.val = l.1 := (Prod.mk.inj heq).1; have := k.isLt
          rw [show l.1 / 6 = i by omega]; exact ⟨hilt, h0⟩
    obtain ⟨hi_lt, hi_ne⟩ := hu_valid; set i := u / 6
    have hsplit : litClauseCount (rawTwoClause φ) u pol =
        litClauseCount (occClauses ts) u pol + litClauseCount (cycClauses ts) u pol +
          litClauseCount (padClauses ts) u pol := by
      dsimp only [rawTwoClause, ts, ψ]; simp [litClauseCount, List.countP_append, Nat.add_assoc]
    rw [hsplit]
    have hpad : litClauseCount (padClauses ts) u pol =
        if u % 6 = 0 then (if pol = !decide (ts.getD i 0 % 2 = 0) then 1 else 0) else 2 := by
      simp only [litClauseCount, padClauses, countP_flatMap_eq_sum]
      change ((List.range ts.length).map fun j ↦ litClauseCount (if ts.getD j 0 = 0 then [] else
          natPaddingGadget j (!decide (ts.getD j 0 % 2 = 0))) u pol).sum = _
      have hsum := List.sum_map_eq_nsmul_single i (l := List.range ts.length)
        (f := fun j ↦ litClauseCount (if ts.getD j 0 = 0 then [] else
          natPaddingGadget j (!decide (ts.getD j 0 % 2 = 0))) u pol)
        fun j hne _ ↦ by
          split_ifs with h0 <;> [rfl; simp [litClauseCount_natPaddingGadget, i, Ne.symm hne]]
      have hcnt1 : (List.range ts.length).count i = 1 :=
        Nat.le_antisymm ((List.nodup_iff_count_le_one.mp List.nodup_range) i)
          (List.count_pos_iff.mpr (List.mem_range.mpr hi_lt))
      rw [hsum, hcnt1, one_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne,
        litClauseCount_natPaddingGadget]
      simp [i]
    rw [hpad]
    by_cases hmod0 : u % 6 = 0
    · have hu6 : u = 6 * i := by omega
      simp only [hmod0, ↓reduceIte]
      have hocc : litClauseCount (occClauses ts) u pol =
          if pol = decide (ts.getD i 0 % 2 = 0) then 1 else 0 := by
        simp only [litClauseCount, occClauses, countP_flatMap_eq_sum]
        have hi_mod : i % 4 < 3 := (hnonzero_iff i hi_lt).mp hi_ne; set i0 := 4 * (i / 4)
        have hi0_lt : i0 < ts.length := by omega
        have hi0_st : isClauseStart ts i0 = true :=
          (isClauseStart_exact3_iff hψ hi0_lt).mpr (by omega)
        have hsum := List.sum_map_eq_nsmul_single i0 (l := List.range ts.length)
          (f := fun j ↦ (if isClauseStart ts j then
            [[(6 * j, decide (ts.getD j 0 % 2 = 0)),
              (6 * (j + 1), decide (ts.getD (j + 1) 0 % 2 = 0)),
              (6 * (j + 2), decide (ts.getD (j + 2) 0 % 2 = 0))]] else []).countP
            fun c ↦ decide ((u, pol) ∈ c))
          fun j hne hj ↦ by
            split_ifs with hst
            · have hjmod := (isClauseStart_exact3_iff hψ (List.mem_range.mp hj)).mp hst
              have hnot : (u, pol) ∉ [(6 * j, decide (ts.getD j 0 % 2 = 0)),
                   (6 * (j + 1), decide (ts.getD (j + 1) 0 % 2 = 0)),
                   (6 * (j + 2), decide (ts.getD (j + 2) 0 % 2 = 0))] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
                exact ⟨fun h ↦ hne (by omega), fun h ↦ hne (by omega), fun h ↦ hne (by omega)⟩
              simp only [List.countP_cons, List.countP_nil, Nat.zero_add, hnot, decide_false]; rfl
            · rfl
        have hcnt1 : (List.range ts.length).count i0 = 1 := Nat.le_antisymm
          ((List.nodup_iff_count_le_one.mp List.nodup_range) i0)
          (List.count_pos_iff.mpr (List.mem_range.mpr hi0_lt))
        rw [hsum, hcnt1, one_smul, ite_eq_left_iff.mpr fun h ↦ absurd hi0_st h]
        have hmem_iff : ((u, pol) ∈ [(6 * i0, decide (ts.getD i0 0 % 2 = 0)),
             (6 * (i0 + 1), decide (ts.getD (i0 + 1) 0 % 2 = 0)),
             (6 * (i0 + 2), decide (ts.getD (i0 + 2) 0 % 2 = 0))]) ↔
            pol = decide (ts.getD i 0 % 2 = 0) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rcases (show i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 by omega) with he | he | he <;>
            rw [he] at hu6 ⊢
          · exact ⟨fun h ↦ h.elim And.right fun h' ↦ h'.elim (by omega) (by omega),
              fun hp ↦ Or.inl ⟨hu6, hp⟩⟩
          · exact ⟨fun h ↦ h.elim (by omega) fun h' ↦ h'.elim And.right (by omega),
              fun hp ↦ Or.inr (Or.inl ⟨hu6, hp⟩)⟩
          · exact ⟨fun h ↦ h.elim (by omega) fun h' ↦ h'.elim (by omega) And.right,
              fun hp ↦ Or.inr (Or.inr ⟨hu6, hp⟩)⟩
        simp only [List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq, hmem_iff]
      have hcyc : litClauseCount (cycClauses ts) u pol = 1 := by
        simp only [litClauseCount, cycClauses, countP_flatMap_eq_sum]
        cases pol
        · have hsum := List.sum_map_eq_nsmul_single i (l := List.range ts.length)
            (f := fun j ↦ (if ts.getD j 0 = 0 then [] else
              [[(6 * j, false), (6 * nextOcc ts j, true)]]).countP
              fun c ↦ decide ((u, false) ∈ c))
            fun j hne _ ↦ by
              split_ifs with h0
              · rfl
              · have hnot : (u, false) ∉ [(6 * j, false), (6 * nextOcc ts j, true)] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
                  exact ⟨fun h ↦ hne (by omega), fun h ↦ Bool.false_ne_true h.2⟩
                simp [hnot]
          have hcnt1 : (List.range ts.length).count i = 1 := Nat.le_antisymm
            ((List.nodup_iff_count_le_one.mp List.nodup_range) i)
            (List.count_pos_iff.mpr (List.mem_range.mpr hi_lt))
          rw [hsum, hcnt1, one_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne]; simp [hu6]
        · obtain ⟨p, ⟨hp_lt, hp_ne, hp_eq⟩, hp_uniq⟩ := exists_unique_prevOcc hi_lt hi_ne
          have hsum := List.sum_map_eq_nsmul_single p (l := List.range ts.length)
            (f := fun j ↦ (if ts.getD j 0 = 0 then [] else
              [[(6 * j, false), (6 * nextOcc ts j, true)]]).countP
              fun c ↦ decide ((u, true) ∈ c))
            fun j hne hj ↦ by
              split_ifs with h0
              · rfl
              · have hnot : (u, true) ∉ [(6 * j, false), (6 * nextOcc ts j, true)] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
                  exact ⟨fun h ↦ Bool.false_ne_true h.2.symm,
                    fun h ↦ hne (hp_uniq j ⟨List.mem_range.mp hj, h0, by omega⟩)⟩
                simp [hnot]
          have hcnt1 : (List.range ts.length).count p = 1 := Nat.le_antisymm
            ((List.nodup_iff_count_le_one.mp List.nodup_range) p)
            (List.count_pos_iff.mpr (List.mem_range.mpr hp_lt))
          rw [hsum, hcnt1, one_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hp_ne]; simp [hu6, hp_eq]
      rw [hocc, hcyc]; cases pol <;> cases decide (ts.getD i 0 % 2 = 0) <;> simp
    · simp only [hmod0, ↓reduceIte]
      have hocc0 : litClauseCount (occClauses ts) u pol = 0 := by
        simp only [litClauseCount, List.countP_eq_zero, decide_eq_true_eq]
        intro c hc hl; obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hc
        split_ifs at hcj
        · obtain rfl := List.mem_singleton.mp hcj
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
          rcases hl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · cases hcj
      have hcyc0 : litClauseCount (cycClauses ts) u pol = 0 := by
        simp only [litClauseCount, List.countP_eq_zero, decide_eq_true_eq]
        intro c hc hl; obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hc
        split_ifs at hcj
        · cases hcj
        · obtain rfl := List.mem_singleton.mp hcj
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
          rcases hl with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hocc0, hcyc0]
private theorem satisfiable_rawTwoClause_iff {φ : CNF ℕ} (hφ : CNF.IsExactDistinct 3 φ) :
    (rawTwoClause φ).Satisfiable ↔ φ.Satisfiable := by
  set ψ : CNF ℕ := φ ++ φ; set ts : List ℕ := cnfTokens ψ
  have hψ : CNF.IsExactDistinct 3 ψ := fun c hc ↦ (List.mem_append.mp hc).elim (hφ c) (hφ c)
  have hts_len : ts.length = 4 * ψ.length := cnfTokens_length_of_exact3 hψ
  constructor
  · rintro ⟨τ, hτ⟩; simp only [rawTwoClause, CNF.eval_append, Bool.and_eq_true] at hτ
    obtain ⟨⟨hocc, hcyc⟩, _⟩ := hτ
    have himp : ∀ i < ts.length, ts.getD i 0 ≠ 0 →
        τ (6 * i) = true → τ (6 * nextOcc ts i) = true := by
      intro i hi hne hτi; have hcl : [(6 * i, false), (6 * nextOcc ts i, true)] ∈ cycClauses ts :=
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          by simp only [hne, ↓reduceIte, List.mem_singleton]⟩
      have hev := (CNF.eval_eq_true_iff' τ _).mp hcyc _ hcl
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        Bool.or_eq_true, beq_iff_eq] at hev
      exact hev.elim (fun h1 ↦ absurd (h1.symm.trans hτi) Bool.false_ne_true) id
    let σ : ℕ → Bool := fun v ↦ match (List.range ts.length).find? fun i ↦
        !decide (ts.getD i 0 = 0) && decide ((ts.getD i 0 - 1) / 2 = v) with
      | some i => τ (6 * i) | none => false
    have hσ_eq : ∀ {j : ℕ}, j < ts.length → ts.getD j 0 ≠ 0 →
        σ ((ts.getD j 0 - 1) / 2) = τ (6 * j) := by
      intro j hj hne; dsimp only [σ]
      have hex : ∃ i ∈ List.range ts.length, (!decide (ts.getD i 0 = 0) &&
            decide ((ts.getD i 0 - 1) / 2 = (ts.getD j 0 - 1) / 2)) = true :=
        ⟨j, List.mem_range.mpr hj, by simp only [hne, decide_false, Bool.not_false, decide_true,
          Bool.and_self]⟩
      cases hf : (List.range ts.length).find? (fun i ↦
          !decide (ts.getD i 0 = 0) && decide ((ts.getD i 0 - 1) / 2 = (ts.getD j 0 - 1) / 2)) with
      | none => obtain ⟨i, hi, hp⟩ := hex; exact absurd hp (List.find?_eq_none.mp hf i hi)
      | some i =>
        have hi_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hi_p := List.find?_some hf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hi_p
        have hsij : sameVarAt ts i j = true := by
          simp only [sameVarAt, hne, hi_p.2, decide_false, Bool.not_false, decide_true,
            Bool.and_self]
        exact (const_of_nextOcc_imp hi_lt hi_p.1 (fun k ↦ τ (6 * k)) himp j hj hsij).symm
    refine ⟨σ, (CNF.eval_eq_true_iff' σ φ).mpr fun c hc ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    have hidxψ : idx < ψ.length := by simp [ψ]; omega
    have hψ_eq : ψ[idx]'hidxψ = φ[idx]'hidx := List.getElem_append_left hidx
    have hi0_lt : 4 * idx < ts.length := by omega
    have hi0_st : isClauseStart ts (4 * idx) = true :=
      (isClauseStart_exact3_iff hψ hi0_lt).mpr (by omega)
    have hcl : [(6 * (4 * idx), decide (ts.getD (4 * idx) 0 % 2 = 0)),
        (6 * (4 * idx + 1), decide (ts.getD (4 * idx + 1) 0 % 2 = 0)),
        (6 * (4 * idx + 2), decide (ts.getD (4 * idx + 2) 0 % 2 = 0))] ∈ occClauses ts :=
      List.mem_flatMap.mpr ⟨4 * idx, List.mem_range.mpr hi0_lt,
        by simp only [hi0_st, ↓reduceIte, List.mem_singleton]⟩
    obtain ⟨l, hl, hlτ⟩ := (Clause.eval_eq_true_iff' τ _).mp
      ((CNF.eval_eq_true_iff' τ _).mp hocc _ hcl)
    have hr_sat : ∀ r < 3, τ (6 * (4 * idx + r)) = decide (ts.getD (4 * idx + r) 0 % 2 = 0) →
        Clause.eval σ (φ[idx]'hidx) = true := by
      intro r hr hτr
      have hrc : r < (φ[idx]'hidx).length := by have := (hφ _ (List.getElem_mem hidx)).1; omega
      have hgt := cnfTokens_exact3_getD hψ hidxψ (r := r) (by omega)
      simp only [hr, ↓reduceDIte, hψ_eq] at hgt
      change ts.getD (4 * idx + r) 0 = litToken ((φ[idx]'hidx)[r]'hrc) at hgt
      have hσr := hσ_eq (j := 4 * idx + r) (by omega) (hgt ▸ litToken_ne_zero _)
      rw [hgt, litToken_var] at hσr; rw [hgt, litToken_pol] at hτr
      exact (Clause.eval_eq_true_iff' σ _).mpr ⟨_, List.getElem_mem hrc, hσr.trans hτr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hr_sat 0 (by omega) hlτ
    · exact hr_sat 1 (by omega) hlτ
    · exact hr_sat 2 (by omega) hlτ
  · rintro ⟨σ, hσ⟩
    let τ : ℕ → Bool := fun u ↦ if u % 6 = 0 then σ ((ts.getD (u / 6) 0 - 1) / 2) else true
    refine ⟨τ, ?_⟩; simp only [rawTwoClause, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [CNF.eval_eq_true_iff']; intro c hc; obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc
      have hilt : i < ts.length := List.mem_range.mp hi
      split_ifs at hci with hst
      · obtain rfl := List.mem_singleton.mp hci
        have himod := (isClauseStart_exact3_iff hψ hilt).mp hst
        have hidxψ : i / 4 < ψ.length := by omega
        have hψ_sat : CNF.eval σ ψ = true := by simp [ψ, CNF.eval_append, hσ]
        obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff' σ _).mp
          ((CNF.eval_eq_true_iff' σ ψ).mp hψ_sat _ (List.getElem_mem hidxψ))
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        have hr3 : r < 3 := by have := (hψ _ (List.getElem_mem hidxψ)).1; omega
        have hgt := cnfTokens_exact3_getD hψ hidxψ (r := r) (by omega)
        simp only [hr3, ↓reduceDIte, show 4 * (i / 4) + r = i + r by omega] at hgt
        change ts.getD (i + r) 0 = litToken _ at hgt
        have hτr : τ (6 * (i + r)) = decide (ts.getD (i + r) 0 % 2 = 0) := by
          simp only [τ, Nat.mul_mod_right, ↓reduceIte,
            show 6 * (i + r) / 6 = i + r by omega, hgt, litToken_var, litToken_pol, hlσ]
        refine (Clause.eval_eq_true_iff' τ _).mpr
          ⟨(6 * (i + r), decide (ts.getD (i + r) 0 % 2 = 0)), ?_, hτr⟩
        change (6 * (i + r), decide (ts.getD (i + r) 0 % 2 = 0)) ∈
          [(6 * i, decide (ts.getD i 0 % 2 = 0)), (6 * (i + 1), decide (ts.getD (i + 1) 0 % 2 = 0)),
           (6 * (i + 2), decide (ts.getD (i + 2) 0 % 2 = 0))]
        have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp
      · cases hci
    · rw [CNF.eval_eq_true_iff']; intro c hc; obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc
      have hilt : i < ts.length := List.mem_range.mp hi
      split_ifs at hci with h0
      · cases hci
      · obtain rfl := List.mem_singleton.mp hci
        have h0' : ts.getD i 0 ≠ 0 := h0; obtain ⟨_, hsame, _⟩ := nextOcc_spec hilt h0'
        simp only [sameVarAt, Bool.and_eq_true, decide_eq_true_eq] at hsame
        have hτeq : τ (6 * nextOcc ts i) = τ (6 * i) := by
          simp only [τ, Nat.mul_mod_right, ↓reduceIte,
            show 6 * nextOcc ts i / 6 = nextOcc ts i by omega,
            show 6 * i / 6 = i by omega, hsame.2]
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
        change (τ (6 * i) == false || τ (6 * nextOcc ts i) == true) = true
        rw [hτeq]; cases τ (6 * i) <;> rfl
    · unfold padClauses; rw [CNF.eval_flatMap_eq_true_iff']; intro i _
      split_ifs with h0
      · rfl
      · exact eval_natPaddingGadget_of_aux_true i _ τ fun k hk1 hk6 ↦ by
          simp only [τ, show (6 * i + k) % 6 ≠ 0 by omega, ↓reduceIte]
/-- Total correctness of `toTwoClauseThreeSAT` into `TwoClauseThreeSAT`. -/
theorem mem_twoClauseThreeSAT_toTwoClauseThreeSAT_iff (φ : CNF ℕ) :
    toTwoClauseThreeSAT φ ∈ TwoClauseThreeSAT ↔ φ ∈ EUThreeSAT := by
  unfold toTwoClauseThreeSAT
  split_ifs with hs
  · have hφ := (exactKSATSyntaxCheck_iff 3 φ).mp hs
    exact ⟨fun ⟨_, hsat⟩ ↦ ⟨hφ, (satisfiable_rawTwoClause_iff hφ).mp hsat⟩,
      fun ⟨_, hsat⟩ ↦ ⟨isTwoClauseThree_rawTwoClause hφ,
        (satisfiable_rawTwoClause_iff hφ).mpr hsat⟩⟩
  · have hns : ¬ CNF.IsExactDistinct 3 φ := fun h ↦ hs ((exactKSATSyntaxCheck_iff 3 φ).mpr h)
    refine iff_of_false (fun ⟨_, σ, hσ⟩ ↦ ?_) fun ⟨h, _⟩ ↦ hns h; simp [CNF.eval, Clause.eval] at hσ
/-- Total correctness of `toTwoClauseThreeSAT` into `AtMostThreeTwoClauseSAT`. -/
theorem mem_atMostThreeTwoClauseSAT_toTwoClauseThreeSAT_iff (φ : CNF ℕ) :
    toTwoClauseThreeSAT φ ∈ AtMostThreeTwoClauseSAT ↔ φ ∈ EUThreeSAT := by
  refine ⟨fun h ↦ ?_, fun h ↦ twoClauseThreeSAT_subset_atMostThreeTwoClauseSAT
      ((mem_twoClauseThreeSAT_toTwoClauseThreeSAT_iff φ).mpr h)⟩
  unfold toTwoClauseThreeSAT at h
  split_ifs at h with hs
  · have hφ := (exactKSATSyntaxCheck_iff 3 φ).mp hs
    exact ⟨hφ, (satisfiable_rawTwoClause_iff hφ).mp h.2⟩
  · obtain ⟨_, σ, hσ⟩ := h; simp [CNF.eval, Clause.eval] at hσ

/-! ### Polynomial-time computability of `toTwoClauseThreeSAT` -/
private lemma computableInPolyTime_cons_list {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fg : α → ℕ} {fgs : α → List ℕ}
    (hg : ComputableInPolyTime ea encodeBinaryNat fg)
    (hgs : ComputableInPolyTime ea encodeBinaryNatList fgs) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ fg x :: fgs x) :=
  (hg.prodMk hgs).comp computableInPolyTime_cons_binNatList
private lemma computableInPolyTime_litTokUnary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fv : α → ℕ} {fb : α → Bool}
    (hfv : ComputableInPolyTime ea unaryUnit fv)
    (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ litToken (fv x, fb x)) :=
  ((polyTime_add (polyTime_mul (computableInPolyTime_const ea unaryUnit 2) hfv)
    (ComputableInPolyTime.ite hfb (computableInPolyTime_const ea unaryUnit 2)
      (computableInPolyTime_const ea unaryUnit 1))).comp computableInPolyTime_unary_to_bin).of_eq
    fun _ ↦ rfl
private lemma computableInPolyTime_firstIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN : α → ℕ} {P : α × ℕ → Bool}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstIdx (fN x) fun j ↦ P (x, j)) := by
  let encK := encodeProdList ea unaryUnit; let encKJ := encodeProdList encK unaryUnit
  have hk : ComputableInPolyTime encK unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hP' : ComputableInPolyTime encKJ encodeBool (fun q ↦ !P (q.1.1, q.2)) :=
    ((((computableInPolyTime_fst encK unaryUnit).comp
      (computableInPolyTime_fst ea unaryUnit)).prodMk
      (computableInPolyTime_snd encK unaryUnit)).comp hP).not
  exact (hN.count_lt ((polyTime_add hk (computableInPolyTime_const encK unaryUnit 1)).forall_lt
    hP')).of_eq fun _ ↦ rfl
private theorem computableInPolyTime_nextOcc :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p ↦ nextOcc p.1 p.2) := by
  let encI := encodeProdList encodeBinaryNatList unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hs1 : ComputableInPolyTime encI encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hlen1 := hs1.comp computableInPolyTime_length_binNatList
  have hs2 := (computableInPolyTime_fst encI unaryUnit).comp hs1
  have hi2 := (computableInPolyTime_fst encI unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hti2 := (hs2.prodMk hi2).comp computableInPolyTime_getD_binNatList
  have htj2 := (hs2.prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hsame : ComputableInPolyTime encIJ encodeBool (fun q ↦ sameVarAt q.1.1 q.1.2 q.2) :=
    ((((htj2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not).and
      (((computableInPolyTime_tokVar htj2).prodMk (computableInPolyTime_tokVar hti2)).comp
        computableInPolyTime_eq_binNat)).of_eq fun _ ↦ rfl
  have hnxt := computableInPolyTime_firstIdx hlen1 ((polyTime_lt hi2 hj2).and hsame)
  have hfirst := computableInPolyTime_firstIdx hlen1 hsame
  exact (ComputableInPolyTime.ite (polyTime_lt hnxt hlen1) hnxt hfirst).of_eq fun p ↦ by
    simp [nextOcc]
private theorem computableInPolyTime_tokRawTwoClause :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList (fun ts ↦
      cnfTokens (occClauses ts ++ cycClauses ts ++ padClauses ts)) := by
  let encI := encodeProdList encodeBinaryNatList unaryUnit
  have hs : ComputableInPolyTime encI encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hnil := computableInPolyTime_const encI encodeBinaryNatList []
  have hz := computableInPolyTime_const encI encodeBinaryNat 0
  have hvar (off k : ℕ) : ComputableInPolyTime encI unaryUnit (fun p ↦ 6 * (p.2 + off) + k) :=
    polyTime_add (polyTime_mul (computableInPolyTime_const encI unaryUnit 6)
      (polyTime_add hi (computableInPolyTime_const encI unaryUnit off)))
      (computableInPolyTime_const encI unaryUnit k)
  have hpol (off : ℕ) : ComputableInPolyTime encI encodeBool
      (fun p ↦ decide (p.1.getD (p.2 + off) 0 % 2 = 0)) :=
    ((hs.prodMk (polyTime_add hi (computableInPolyTime_const encI unaryUnit off))).comp
      computableInPolyTime_getD_binNatList).comp computableInPolyTime_mod2_eq_zero_binNat
  have hcl3 {fa fb fc : List ℕ × ℕ → ℕ} (ha : ComputableInPolyTime encI encodeBinaryNat fa)
      (hb : ComputableInPolyTime encI encodeBinaryNat fb)
      (hc : ComputableInPolyTime encI encodeBinaryNat fc) :
      ComputableInPolyTime encI encodeBinaryNatList (fun p ↦ [fa p, fb p, fc p, 0]) :=
    computableInPolyTime_cons_list ha <| computableInPolyTime_cons_list hb <|
      computableInPolyTime_cons_list hc (computableInPolyTime_cons_list hz hnil)
  have hocc := computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite (computableInPolyTime_isClauseStart hs hi)
      (hcl3 (computableInPolyTime_litTokUnary (hvar 0 0) (hpol 0))
        (computableInPolyTime_litTokUnary (hvar 1 0) (hpol 1))
        (computableInPolyTime_litTokUnary (hvar 2 0) (hpol 2)))
      hnil)
  have hti0 := (((hs.prodMk hi).comp computableInPolyTime_getD_binNatList).prodMk hz).comp
    computableInPolyTime_eq_binNat
  have hcyc := computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite hti0 hnil (computableInPolyTime_cons_list
        (computableInPolyTime_litTokUnary (hvar 0 0)
          (computableInPolyTime_const encI encodeBool false))
        (computableInPolyTime_cons_list (computableInPolyTime_litTokUnary
            (polyTime_mul (computableInPolyTime_const encI unaryUnit 6)
              computableInPolyTime_nextOcc)
            (computableInPolyTime_const encI encodeBool true))
          (computableInPolyTime_cons_list hz hnil))))
  have hl (k : ℕ) (b : Bool) :=
    computableInPolyTime_litTokUnary (hvar 0 k) (computableInPolyTime_const encI encodeBool b)
  have hl0 := computableInPolyTime_litTokUnary (hvar 0 0) (hpol 0).not
  have happ {f g : List ℕ × ℕ → List ℕ} (hf : ComputableInPolyTime encI encodeBinaryNatList f)
      (hg : ComputableInPolyTime encI encodeBinaryNatList g) :=
    (hf.prodMk hg).comp computableInPolyTime_append_binNatList
  have hpad := computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite hti0 hnil (happ (hcl3 hl0 (hl 1 true) (hl 2 false)) <|
       happ (hcl3 (hl 1 true) (hl 3 true) (hl 4 false)) <|
       happ (hcl3 (hl 1 false) (hl 3 true) (hl 4 false)) <|
       happ (hcl3 (hl 1 false) (hl 4 true) (hl 5 false)) <|
       happ (hcl3 (hl 2 true) (hl 4 true) (hl 5 false)) <|
       happ (hcl3 (hl 2 true) (hl 3 false) (hl 5 true))
         (hcl3 (hl 2 false) (hl 3 false) (hl 5 true))))
  exact ((((hocc.prodMk hcyc).comp computableInPolyTime_append_binNatList).prodMk hpad).comp
    computableInPolyTime_append_binNatList).of_eq fun ts ↦ by
      dsimp only [Function.comp_apply]
      simp only [cnfTokens, occClauses, cycClauses, padClauses, List.flatMap_append,
        List.flatMap_assoc]
      congr 1
      · congr 1
        · exact List.flatMap_congr fun i _ ↦ by split_ifs <;> simp [exactClauseTokens]
        · exact List.flatMap_congr fun i _ ↦ by
            simp only [decide_eq_true_eq]; split_ifs <;> simp [exactClauseTokens]
      · exact List.flatMap_congr fun i _ ↦ by
          simp only [decide_eq_true_eq]; split_ifs
          · simp
          · simp [natPaddingGadget, twoOccPaddingGadget, CNF.relabel, Clause.relabel,
            exactClauseTokens]
/-- `toTwoClauseThreeSAT` runs in polynomial time under `encCNF`. -/
theorem computableInPolyTime_toTwoClauseThreeSAT :
    ComputableInPolyTime encCNF encCNF toTwoClauseThreeSAT := by
  have hdup : ComputableInPolyTime encCNF encodeBinaryNatList (fun φ ↦ cnfTokens (φ ++ φ)) :=
    ((computableInPolyTime_cnfTokens.prodMk computableInPolyTime_cnfTokens).comp
      computableInPolyTime_append_binNatList).of_eq fun φ ↦ by simp [cnfTokens]
  have htok : ComputableInPolyTime encCNF encodeBinaryNatList
      (fun φ ↦ cnfTokens (toTwoClauseThreeSAT φ)) :=
    (ComputableInPolyTime.ite (computableInPolyTime_exactKSATSyntaxCheck 3)
      (hdup.comp computableInPolyTime_tokRawTwoClause)
      (computableInPolyTime_const encCNF encodeBinaryNatList [0])).of_eq fun φ ↦ by
        unfold toTwoClauseThreeSAT rawTwoClause; split_ifs <;> rfl
  exact computableInPolyTime_of_raw (htok.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun φ ↦ by simp [encCNF_apply]
/-- `EUThreeSAT` polynomial-time many-one reduces to `TwoClauseThreeSAT`. -/
theorem polyTimeReducible_EUThreeSAT_twoClauseThreeSAT :
    PolyTimeManyOneReducible encCNF encCNF EUThreeSAT TwoClauseThreeSAT :=
  polyTimeManyOneReducible_iff.mpr ⟨toTwoClauseThreeSAT, computableInPolyTime_toTwoClauseThreeSAT,
      fun φ ↦ (mem_twoClauseThreeSAT_toTwoClauseThreeSAT_iff φ).symm⟩
/-- `EUThreeSAT` polynomial-time many-one reduces to `AtMostThreeTwoClauseSAT`. -/
theorem polyTimeReducible_EUThreeSAT_atMostThreeTwoClauseSAT :
    PolyTimeManyOneReducible encCNF encCNF EUThreeSAT AtMostThreeTwoClauseSAT :=
  polyTimeManyOneReducible_iff.mpr ⟨toTwoClauseThreeSAT, computableInPolyTime_toTwoClauseThreeSAT,
      fun φ ↦ (mem_atMostThreeTwoClauseSAT_toTwoClauseThreeSAT_iff φ).symm⟩
/-- `TwoClauseThreeSAT` is unconditionally `NP`-hard. -/
theorem twoClauseThreeSAT_npHard : IsNPHard encCNF TwoClauseThreeSAT :=
  (exactKSAT_npHard (k := 3) le_rfl).of_manyOneReducible
    polyTimeReducible_EUThreeSAT_twoClauseThreeSAT
/-- **`TwoClauseThreeSAT` (`(2/3, B2)`-SAT) is `NP`-complete.** -/
theorem twoClauseThreeSAT_npComplete : IsNPComplete encCNF TwoClauseThreeSAT :=
  isNPComplete_iff.mpr ⟨twoClauseThreeSAT_mem_NP, twoClauseThreeSAT_npHard⟩
/-- `AtMostThreeTwoClauseSAT` is unconditionally `NP`-hard. -/
theorem atMostThreeTwoClauseSAT_npHard : IsNPHard encCNF AtMostThreeTwoClauseSAT :=
  (exactKSAT_npHard (k := 3) le_rfl).of_manyOneReducible
    polyTimeReducible_EUThreeSAT_atMostThreeTwoClauseSAT
/-- **`AtMostThreeTwoClauseSAT` is `NP`-complete.** -/
theorem atMostThreeTwoClauseSAT_npComplete : IsNPComplete encCNF AtMostThreeTwoClauseSAT :=
  isNPComplete_iff.mpr ⟨atMostThreeTwoClauseSAT_mem_NP, atMostThreeTwoClauseSAT_npHard⟩

/-! ### Internal non-vacuity check -/
private theorem twoClauseThreeSAT_nontrivial :
    let φSat : CNF ℕ := [ [(0, true), (1, true), (2, true)], [(0, true), (1, false), (2, false)],
        [(0, false), (1, true), (2, false)], [(0, false), (1, false), (2, true)] ]
    let φUnsat : CNF ℕ := [ [(0, true), (1, true)], [(0, true), (1, false)],
        [(0, false), (1, true)], [(0, false), (1, false)] ]
    φSat ∈ TwoClauseThreeSAT ∧ IsTwoClauseThree φUnsat ∧ φUnsat ∉ TwoClauseThreeSAT := by
  refine ⟨⟨(tokBalancedCheck_cnfTokens 2 _).mp (by decide), fun _ ↦ true, by decide⟩,
    (tokBalancedCheck_cnfTokens 2 _).mp (by decide), fun ⟨_, σ, hσ⟩ ↦ ?_⟩
  cases h0 : σ 0 <;> cases h1 : σ 1 <;>
    simp [CNF.eval, Clause.eval, Literal.eval, h0, h1] at hσ

end PaperLib.Computability
