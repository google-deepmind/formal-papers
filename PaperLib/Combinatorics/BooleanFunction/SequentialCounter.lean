module

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula

/-!
# Syntactic CNF Formulas and Sinz's Sequential Counter Exact-One Encoding

This module develops syntactic conjunctive normal form (CNF) formulas as finite lists of
disjunctive clauses over `BooleanFunction.Literal`, their Boolean evaluation and satisfiability
calculus, at-most-one and exact-one cardinality predicates on `Fin n → Bool`, the naive pairwise
exact-one CNF encoding, and Sinz's sequential counter exact-one $3$-CNF encoding using $n - 1$
auxiliary prefix-disjunction variables and $4n - 4$ clauses (for $n \ge 2$) in Lean with standard
axioms:

1. **Syntactic CNF formulas, evaluation, and satisfiability**: `BooleanFunction.CNF`,
   `BooleanFunction.evalCNF`, `BooleanFunction.CNF.IsSatisfiable`, list composition lemmas
   (`nil`, `cons`, `append`, `map`, `flatten`, `flatMap`), variable-locality congruence, and
   bridges to `BooleanFunction.boolConj` and `BooleanFunction.kCNFClass`.
2. **At-most-one and exact-one cardinality predicates**: `BooleanFunction.IsAtMostOne` and
   `BooleanFunction.IsExactOne` on `Fin n → Bool`, together with equivalences to support filter
   cardinality (`card ≤ 1`, `card = 1`) and indicator sums (`∑ i, (if x i then 1 else 0)`).
3. **Naive pairwise exact-one CNF encoding**: `BooleanFunction.atLeastOneClause`,
   `BooleanFunction.naiveAtMostOneClauses` ($\binom{n}{2}$ binary clauses), and
   `BooleanFunction.naiveExactOneClauses` ($1 + \binom{n}{2}$ clauses), with unconditional
   pointwise equivalence to `BooleanFunction.IsAtMostOne` and `BooleanFunction.IsExactOne`.
4. **Sinz's sequential counter encoding**: `BooleanFunction.sinzAtMostOneClauses` ($3n - 4$
   binary clauses for $n \ge 2$) and `BooleanFunction.sinzExactOneClauses` ($4n - 4$ clauses of
   width at most $3$ for $n \ge 2$), unconditional soundness (requiring no injectivity or
   disjointness on `vars` or `aux`), deterministic counter uniqueness, computable prefix-counter
   extension `BooleanFunction.sinzExtendAssignment`, parsimonious completeness and
   equisatisfiability under fresh injective auxiliary variables, and modular context-preserving
   equisatisfiability with `BooleanFunction.naiveExactOneClauses`.
5. **Concrete witnesses and hypothesis sharpness**: positive and negative witnesses on `Fin 5`
   ($n = 3$, $d = 5$, $8$ clauses) together with counterexamples on `Fin 4` and `Fin 3`
   demonstrating the necessity of auxiliary injectivity and auxiliary-primary disjointness for
   completeness.

## Main declarations

- `BooleanFunction.CNF`, `BooleanFunction.evalCNF`, `BooleanFunction.CNF.IsSatisfiable`: syntactic
  CNF formulas, evaluation, and satisfiability.
- `BooleanFunction.IsAtMostOne`, `BooleanFunction.IsExactOne`,
  `BooleanFunction.isExactOne_iff_card_filter_eq_one`,
  `BooleanFunction.isExactOne_iff_sum_ite_eq_one`: at-most-one and exact-one predicates and their
  finite cardinality and sum characterizations.
- `BooleanFunction.naiveAtMostOneClauses`, `BooleanFunction.naiveExactOneClauses`,
  `BooleanFunction.length_naiveExactOneClauses`,
  `BooleanFunction.evalCNF_naiveExactOneClauses_eq_true_iff`: naive pairwise exact-one CNF
  encoding.
- `BooleanFunction.sinzAtMostOneClauses`, `BooleanFunction.sinzExactOneClauses`,
  `BooleanFunction.length_sinzExactOneClauses`,
  `BooleanFunction.card_le_three_of_mem_sinzExactOneClauses`,
  `BooleanFunction.isExactOne_of_evalCNF_sinzExactOneClauses`: Sinz sequential counter exact-one
  $3$-CNF encoding, exact clause count $4n - 4$, width-$3$ bound, and unconditional soundness.
- `BooleanFunction.sinzCounterBit`, `BooleanFunction.sinzExtendAssignment`,
  `BooleanFunction.exists_agree_evalCNF_sinzExactOneClauses_of_isExactOne`,
  `BooleanFunction.existsUnique_agree_evalCNF_sinzExactOneClauses_of_isExactOne`,
  `BooleanFunction.exists_agree_evalCNF_sinzExactOneClauses_iff`,
  `BooleanFunction.isSatisfiable_append_sinzExactOneClauses_iff`: prefix-counter extension,
  parsimonious completeness, exact equisatisfiability, and modular equivalence with the naive
  encoding.

## References

* Curtis Bright, Amadou Keita, Brett Stevens, *Orthogonal Latin Squares of Order Ten with Two
  Relations: A SAT Investigation*, arXiv:2509.09633 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### 1. Syntactic CNF Formulas, Evaluation, and Satisfiability -/

section CNFFormulas

variable {d : ℕ}

/-- A conjunctive normal form (CNF) formula in $d$ Boolean variables, represented as a finite list
of disjunctive clauses over `BooleanFunction.Literal`. -/
abbrev CNF (d : ℕ) : Type := List (Finset (Literal d))

/-- Variable-locality congruence for `BooleanFunction.evalClause`: two Boolean assignments agreeing
on the variable of every literal in $C$ evaluate $C$ identically. -/
lemma evalClause_congr {C : Finset (Literal d)} {x y : Fin d → Bool}
    (h : ∀ l ∈ C, x l.var = y l.var) : evalClause C x = evalClause C y := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause_eq_true_iff, Literal.eval_eq_true_iff]
  exact ⟨fun ⟨l, hl, hx⟩ ↦ ⟨l, hl, (h l hl).symm.trans hx⟩,
    fun ⟨l, hl, hy⟩ ↦ ⟨l, hl, (h l hl).trans hy⟩⟩

/-- Evaluating a singleton clause `{l}` at $x$ returns `l.eval x`. -/
@[simp, grind =]
lemma evalClause_singleton (l : Literal d) (x : Fin d → Bool) :
    evalClause {l} x = l.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp

/-- Evaluating a binary clause `{l₁, l₂}` at $x$ returns `l₁.eval x || l₂.eval x`. -/
lemma evalClause_pair (l₁ l₂ : Literal d) (x : Fin d → Bool) :
    evalClause {l₁, l₂} x = (l₁.eval x || l₂.eval x) := by
  rw [evalClause_insert, evalClause_singleton]

/-- Evaluating a ternary clause `{l₁, l₂, l₃}` at $x$ returns
`l₁.eval x || l₂.eval x || l₃.eval x`. -/
lemma evalClause_triple (l₁ l₂ l₃ : Literal d) (x : Fin d → Bool) :
    evalClause {l₁, l₂, l₃} x = (l₁.eval x || l₂.eval x || l₃.eval x) := by
  rw [evalClause_insert, evalClause_pair, Bool.or_assoc]

/-- Binary implication clause characterization: `{¬u, v}` evaluates to `true` at $x$ iff
$x_u = \mathrm{true} \implies x_v = \mathrm{true}$. -/
lemma evalClause_imp (u v : Fin d) (x : Fin d → Bool) :
    evalClause {Literal.mk u false, Literal.mk v true} x = true ↔
      (x u = true → x v = true) := by
  rw [evalClause_pair, Literal.eval_mk_false, Literal.eval_mk_true]
  cases x u <;> cases x v <;> decide

/-- Binary mutual-exclusion clause characterization: `{¬u, ¬v}` evaluates to `true` at $x$ iff
not both $x_u = \mathrm{true}$ and $x_v = \mathrm{true}$. -/
lemma evalClause_nand (u v : Fin d) (x : Fin d → Bool) :
    evalClause {Literal.mk u false, Literal.mk v false} x = true ↔
      ¬ (x u = true ∧ x v = true) := by
  rw [evalClause_pair, Literal.eval_mk_false, Literal.eval_mk_false]
  cases x u <;> cases x v <;> decide

/-- Binary positive disjunction clause characterization: `{u, v}` evaluates to `true` at $x$ iff
$x_u = \mathrm{true}$ or $x_v = \mathrm{true}$. -/
lemma evalClause_or (u v : Fin d) (x : Fin d → Bool) :
    evalClause {Literal.mk u true, Literal.mk v true} x = true ↔
      (x u = true ∨ x v = true) := by
  rw [evalClause_pair, Literal.eval_mk_true, Literal.eval_mk_true]
  cases x u <;> cases x v <;> decide

/-- Ternary implication-disjunction clause characterization: `{¬u, v, w}` evaluates to `true` at
$x$ iff $x_u = \mathrm{true} \implies x_v = \mathrm{true} \vee x_w = \mathrm{true}$. -/
lemma evalClause_imp_or (u v w : Fin d) (x : Fin d → Bool) :
    evalClause {Literal.mk u false, Literal.mk v true, Literal.mk w true} x = true ↔
      (x u = true → x v = true ∨ x w = true) := by
  rw [evalClause_triple, Literal.eval_mk_false, Literal.eval_mk_true, Literal.eval_mk_true]
  cases x u <;> cases x v <;> cases x w <;> decide

/-- Every binary clause `{l₁, l₂}` has cardinality at most $2$. -/
lemma card_pair_le_two (l₁ l₂ : Literal d) : ({l₁, l₂} : Finset (Literal d)).card ≤ 2 :=
  (Finset.card_insert_le l₁ {l₂}).trans (by simp)

/-- Every ternary clause `{l₁, l₂, l₃}` has cardinality at most $3$. -/
lemma card_triple_le_three (l₁ l₂ l₃ : Literal d) :
    ({l₁, l₂, l₃} : Finset (Literal d)).card ≤ 3 :=
  (Finset.card_insert_le l₁ {l₂, l₃}).trans (Nat.add_le_add_right (card_pair_le_two l₂ l₃) 1)

/-- Evaluates a CNF formula $F : \mathrm{CNF}\,d$ at a Boolean assignment
$x : \mathrm{Fin}\,d \to \mathrm{Bool}$, returning `true` if and only if every clause $C \in F$
evaluates to `true` at $x$. -/
def evalCNF (F : CNF d) (x : Fin d → Bool) : Bool :=
  F.all (fun C ↦ evalClause C x)

/-- Definitional unfolding of `BooleanFunction.evalCNF`. -/
lemma evalCNF_def (F : CNF d) (x : Fin d → Bool) :
    evalCNF F x = F.all (fun C ↦ evalClause C x) :=
  rfl

/-- A CNF formula $F$ evaluates to `true` at $x$ iff every clause $C \in F$ evaluates to `true`
at $x$. -/
@[simp, grind =]
lemma evalCNF_eq_true_iff {F : CNF d} {x : Fin d → Bool} :
    evalCNF F x = true ↔ ∀ C ∈ F, evalClause C x = true :=
  List.all_eq_true

/-- A CNF formula $F$ evaluates to `false` at $x$ iff some clause $C \in F$ evaluates to `false`
at $x$. -/
@[simp, grind =]
lemma evalCNF_eq_false_iff {F : CNF d} {x : Fin d → Bool} :
    evalCNF F x = false ↔ ∃ C ∈ F, evalClause C x = false := by
  simp [evalCNF_def]

/-- The empty CNF formula `[]` evaluates to `true` at every assignment. -/
@[simp, grind =]
lemma evalCNF_nil (x : Fin d → Bool) : evalCNF ([] : CNF d) x = true :=
  rfl

/-- Evaluating a `cons` CNF formula `C :: F` conjunctively combines `evalClause C x` with
`evalCNF F x`. -/
@[simp, grind =]
lemma evalCNF_cons (C : Finset (Literal d)) (F : CNF d) (x : Fin d → Bool) :
    evalCNF (C :: F) x = (evalClause C x && evalCNF F x) :=
  List.all_cons

/-- Evaluating a single-clause CNF formula `[C]` reduces to `evalClause C x`. -/
lemma evalCNF_singleton (C : Finset (Literal d)) (x : Fin d → Bool) :
    evalCNF [C] x = evalClause C x := by
  simp

/-- Evaluating an appended CNF formula `F₁ ++ F₂` equals `evalCNF F₁ x && evalCNF F₂ x`. -/
@[simp, grind =]
lemma evalCNF_append (F₁ F₂ : CNF d) (x : Fin d → Bool) :
    evalCNF (F₁ ++ F₂) x = (evalCNF F₁ x && evalCNF F₂ x) :=
  List.all_append

/-- Evaluating a mapped clause list `l.map f` checks `evalClause (f a) x` across $a \in l$. -/
@[simp, grind =]
lemma evalCNF_map {α : Type*} (f : α → Finset (Literal d)) (l : List α) (x : Fin d → Bool) :
    evalCNF (l.map f) x = l.all (fun a ↦ evalClause (f a) x) := by
  rw [evalCNF_def, List.all_map]; rfl

/-- Evaluating a flattened list of CNF formulas `Fs.flatten` checks `evalCNF F x` across
$F \in \mathrm{Fs}$. -/
@[simp, grind =]
lemma evalCNF_flatten (Fs : List (CNF d)) (x : Fin d → Bool) :
    evalCNF Fs.flatten x = Fs.all (fun F ↦ evalCNF F x) := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => rw [List.flatten_cons, evalCNF_append, List.all_cons, ih]

/-- Evaluating a `flatMap` of CNF formulas `l.flatMap f` checks `evalCNF (f a) x` across
$a \in l$. -/
@[simp, grind =]
lemma evalCNF_flatMap {α : Type*} (l : List α) (f : α → CNF d) (x : Fin d → Bool) :
    evalCNF (l.flatMap f) x = l.all (fun a ↦ evalCNF (f a) x) := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.flatMap_cons, evalCNF_append, List.all_cons, ih]

/-- Evaluating `List.ofFn f` as a CNF formula returns `true` iff every indexed clause `f i`
evaluates to `true`. -/
lemma evalCNF_ofFn_eq_true_iff {m : ℕ} (f : Fin m → Finset (Literal d)) (x : Fin d → Bool) :
    evalCNF (List.ofFn f) x = true ↔ ∀ i : Fin m, evalClause (f i) x = true := by
  simp

/-- Variable-locality congruence for `BooleanFunction.evalCNF`: assignments agreeing on all
variables occurring in $F$ evaluate $F$ identically. -/
lemma evalCNF_congr {F : CNF d} {x y : Fin d → Bool}
    (h : ∀ C ∈ F, ∀ l ∈ C, x l.var = y l.var) : evalCNF F x = evalCNF F y := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCNF_eq_true_iff]
  exact ⟨fun hx C hC ↦ evalClause_congr (h C hC) ▸ hx C hC,
    fun hy C hC ↦ (evalClause_congr (h C hC)).symm ▸ hy C hC⟩

/-- Pointwise bridge from `BooleanFunction.evalCNF` to `BooleanFunction.boolConj` over the image
of `F.toFinset` under `BooleanFunction.evalClause`. -/
lemma evalCNF_eq_boolConj (F : CNF d) :
    evalCNF F = boolConj (F.toFinset.image evalClause) := by
  ext x
  apply Bool.eq_iff_iff.mpr
  simp

/-- If every clause in $F : \mathrm{CNF}\,d$ has cardinality at most $k$, then `evalCNF F` belongs
to `BooleanFunction.kCNFClass d k`. -/
lemma evalCNF_mem_kCNFClass {k : ℕ} {F : CNF d} (hF : ∀ C ∈ F, C.card ≤ k) :
    evalCNF F ∈ kCNFClass d k := by
  rw [kCNFClass_def, mem_cspClass_iff]
  refine ⟨F.toFinset.image evalClause, ?_, evalCNF_eq_boolConj F⟩
  intro f hf
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
  exact mem_atMostKClauseSet_iff.mpr ⟨C, hF C (List.mem_toFinset.mp hC), rfl⟩

namespace CNF

/-- A CNF formula $F : \mathrm{CNF}\,d$ is satisfiable if there exists a Boolean assignment
$x : \mathrm{Fin}\,d \to \mathrm{Bool}$ at which `BooleanFunction.evalCNF` evaluates to `true`. -/
def IsSatisfiable (F : CNF d) : Prop :=
  ∃ x : Fin d → Bool, evalCNF F x = true

/-- Definitional unfolding of `BooleanFunction.CNF.IsSatisfiable`. -/
lemma isSatisfiable_def (F : CNF d) :
    IsSatisfiable F = (∃ x : Fin d → Bool, evalCNF F x = true) :=
  rfl

/-- Characterization of `BooleanFunction.CNF.IsSatisfiable` via `BooleanFunction.evalCNF`. -/
@[simp, grind =]
lemma isSatisfiable_iff {F : CNF d} :
    IsSatisfiable F ↔ ∃ x : Fin d → Bool, evalCNF F x = true :=
  Iff.rfl

/-- Clause-wise characterization of `BooleanFunction.CNF.IsSatisfiable`. -/
lemma isSatisfiable_iff_forall {F : CNF d} :
    IsSatisfiable F ↔ ∃ x : Fin d → Bool, ∀ C ∈ F, evalClause C x = true := by
  simp

/-- Decidability of `BooleanFunction.CNF.IsSatisfiable` by finite search over `Fin d → Bool`. -/
instance instDecidableIsSatisfiable (F : CNF d) : Decidable (IsSatisfiable F) :=
  inferInstanceAs (Decidable (∃ x : Fin d → Bool, evalCNF F x = true))

/-- The empty CNF formula is satisfiable. -/
lemma isSatisfiable_nil : IsSatisfiable ([] : CNF d) :=
  ⟨fun _ ↦ false, rfl⟩

/-- Monotonicity of satisfiability under clause inclusion: if every clause of $F_1$ belongs to
$F_2$ and $F_2$ is satisfiable, then $F_1$ is satisfiable. -/
lemma IsSatisfiable.mono {F₁ F₂ : CNF d} (hsub : ∀ C ∈ F₁, C ∈ F₂) (h : IsSatisfiable F₂) :
    IsSatisfiable F₁ := by
  obtain ⟨x, hx⟩ := isSatisfiable_iff_forall.mp h
  exact isSatisfiable_iff_forall.mpr ⟨x, fun C hC ↦ hx C (hsub C hC)⟩

/-- Left projection of satisfiability across CNF list concatenation. -/
lemma isSatisfiable_append_left {F₁ F₂ : CNF d} (h : IsSatisfiable (F₁ ++ F₂)) :
    IsSatisfiable F₁ :=
  h.mono fun _ hC ↦ List.mem_append_left F₂ hC

/-- Right projection of satisfiability across CNF list concatenation. -/
lemma isSatisfiable_append_right {F₁ F₂ : CNF d} (h : IsSatisfiable (F₁ ++ F₂)) :
    IsSatisfiable F₂ :=
  h.mono fun _ hC ↦ List.mem_append_right F₁ hC

end CNF

end CNFFormulas

/-! ### 2. At-Most-One and Exact-One Cardinality Predicates -/

section CardinalityPredicates

variable {n : ℕ}

/-- A Boolean tuple $x : \mathrm{Fin}\,n \to \mathrm{Bool}$ satisfies the at-most-one constraint if
at most one index $i \in \mathrm{Fin}\,n$ has $x_i = \mathrm{true}$. -/
def IsAtMostOne (x : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, x i = true → x j = true → i = j

/-- Definitional unfolding of `BooleanFunction.IsAtMostOne`. -/
lemma isAtMostOne_def (x : Fin n → Bool) :
    IsAtMostOne x = (∀ i j : Fin n, x i = true → x j = true → i = j) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsAtMostOne`. -/
@[simp, grind =]
lemma isAtMostOne_iff {x : Fin n → Bool} :
    IsAtMostOne x ↔ ∀ i j : Fin n, x i = true → x j = true → i = j :=
  Iff.rfl

/-- Decidability of `BooleanFunction.IsAtMostOne`. -/
instance instDecidableIsAtMostOne (x : Fin n → Bool) : Decidable (IsAtMostOne x) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, x i = true → x j = true → i = j))

/-- A Boolean tuple $x : \mathrm{Fin}\,n \to \mathrm{Bool}$ satisfies the exact-one constraint if
there exists a unique index $i \in \mathrm{Fin}\,n$ with $x_i = \mathrm{true}$. -/
def IsExactOne (x : Fin n → Bool) : Prop :=
  ∃! i : Fin n, x i = true

/-- Definitional unfolding of `BooleanFunction.IsExactOne`. -/
lemma isExactOne_def (x : Fin n → Bool) :
    IsExactOne x = (∃! i : Fin n, x i = true) :=
  rfl

/-- Unique-existence characterization of `BooleanFunction.IsExactOne`. -/
@[simp, grind =]
lemma isExactOne_iff {x : Fin n → Bool} :
    IsExactOne x ↔ ∃! i : Fin n, x i = true :=
  Iff.rfl

/-- Every exact-one Boolean tuple satisfies `BooleanFunction.IsAtMostOne`. -/
lemma IsExactOne.isAtMostOne {x : Fin n → Bool} (h : IsExactOne x) : IsAtMostOne x := by
  obtain ⟨i₀, _, huniq⟩ := h
  exact fun i j hi hj ↦ (huniq i hi).trans (huniq j hj).symm

/-- `BooleanFunction.IsExactOne` holds iff $x$ has at least one `true` entry and satisfies
`BooleanFunction.IsAtMostOne`. -/
lemma isExactOne_iff_exists_and_isAtMostOne {x : Fin n → Bool} :
    IsExactOne x ↔ (∃ i : Fin n, x i = true) ∧ IsAtMostOne x := by
  refine ⟨fun h ↦ ⟨let ⟨i, hi, _⟩ := h; ⟨i, hi⟩, h.isAtMostOne⟩, ?_⟩
  rintro ⟨⟨i, hi⟩, hamo⟩
  exact ⟨i, hi, fun j hj ↦ hamo j i hj hi⟩

/-- The indicator sum $\sum_{i : \mathrm{Fin}\,n} (\text{if } x_i \text{ then } 1 \text{ else } 0)$
equals the cardinality of the filter `{i | x i = true}`. -/
lemma sum_ite_eq_card_filter (x : Fin n → Bool) :
    (∑ i : Fin n, if x i then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card :=
  (Finset.card_filter (fun i : Fin n ↦ x i = true) Finset.univ).symm

/-- `BooleanFunction.IsAtMostOne` holds iff the support filter `{i | x i = true}` has cardinality
at most $1$. -/
lemma isAtMostOne_iff_card_filter_le_one {x : Fin n → Bool} :
    IsAtMostOne x ↔ (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  simp [IsAtMostOne]

/-- `BooleanFunction.IsAtMostOne` holds iff $\sum_i (\text{if } x_i \text{ then } 1 \text{ else } 0)
\le 1$. -/
lemma isAtMostOne_iff_sum_ite_le_one {x : Fin n → Bool} :
    IsAtMostOne x ↔ (∑ i : Fin n, if x i then (1 : ℕ) else 0) ≤ 1 := by
  rw [sum_ite_eq_card_filter, isAtMostOne_iff_card_filter_le_one]

/-- `BooleanFunction.IsExactOne` holds iff the support filter `{i | x i = true}` has cardinality
equal to $1$. -/
lemma isExactOne_iff_card_filter_eq_one {x : Fin n → Bool} :
    IsExactOne x ↔ (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩
  · rintro ⟨i, hset⟩
    have hmem : ∀ j : Fin n, x j = true ↔ j = i := fun j ↦ by
      simpa using Finset.ext_iff.mp hset j
    exact ⟨i, (hmem i).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

/-- Decidability of `BooleanFunction.IsExactOne`. -/
instance instDecidableIsExactOne (x : Fin n → Bool) : Decidable (IsExactOne x) :=
  decidable_of_iff _ isExactOne_iff_card_filter_eq_one.symm

/-- `BooleanFunction.IsExactOne` holds iff $\sum_i (\text{if } x_i \text{ then } 1 \text{ else } 0)
= 1$. -/
lemma isExactOne_iff_sum_ite_eq_one {x : Fin n → Bool} :
    IsExactOne x ↔ (∑ i : Fin n, if x i then (1 : ℕ) else 0) = 1 := by
  rw [sum_ite_eq_card_filter, isExactOne_iff_card_filter_eq_one]

/-- No tuple on `Fin 0` satisfies `BooleanFunction.IsExactOne`. -/
lemma not_isExactOne_zero (x : Fin 0 → Bool) : ¬ IsExactOne x :=
  fun ⟨i, _⟩ ↦ Fin.elim0 i

/-- On `Fin 1`, `BooleanFunction.IsExactOne` holds iff the single entry `x 0` is `true`. -/
lemma isExactOne_fin_one_iff {x : Fin 1 → Bool} : IsExactOne x ↔ x 0 = true :=
  ⟨fun ⟨i, hi, _⟩ ↦ Subsingleton.elim i 0 ▸ hi,
    fun h0 ↦ ⟨0, h0, fun i _ ↦ Subsingleton.elim i 0⟩⟩

end CardinalityPredicates

/-! ### 3. Naive Pairwise At-Most-One and Exact-One Encodings -/

section NaiveExactOne

variable {d n : ℕ}

/-- The positive at-least-one clause $\bigvee_{i < n} x_{\mathrm{vars}(i)}$ over a variable tuple
`vars : Fin n → Fin d`. -/
def atLeastOneClause (vars : Fin n → Fin d) : Finset (Literal d) :=
  (Finset.univ : Finset (Fin n)).image (fun i ↦ Literal.mk (vars i) true)

/-- Definitional unfolding of `BooleanFunction.atLeastOneClause`. -/
lemma atLeastOneClause_def (vars : Fin n → Fin d) :
    atLeastOneClause vars =
      (Finset.univ : Finset (Fin n)).image (fun i ↦ Literal.mk (vars i) true) :=
  rfl

/-- Evaluating `BooleanFunction.atLeastOneClause` returns `true` at $a$ iff $a(\mathrm{vars}\,i) =
\mathrm{true}$ for some $i \in \mathrm{Fin}\,n$. -/
@[grind =]
lemma evalClause_atLeastOneClause_eq_true_iff {vars : Fin n → Fin d} {a : Fin d → Bool} :
    evalClause (atLeastOneClause vars) a = true ↔ ∃ i : Fin n, a (vars i) = true := by
  simp [atLeastOneClause_def]

/-- The naive pairwise at-most-one CNF encoding consisting of the $\binom{n}{2}$ binary exclusion
clauses $\{\neg x_{\mathrm{vars}(i)}, \neg x_{\mathrm{vars}(j)}\}$ for $0 \le i < j < n$. -/
def naiveAtMostOneClauses (vars : Fin n → Fin d) : CNF d :=
  (List.finRange n).flatMap fun j ↦
    (List.finRange j.val).map fun i ↦
      {Literal.mk (vars ⟨i.val, i.isLt.trans j.isLt⟩) false, Literal.mk (vars j) false}

/-- Definitional unfolding of `BooleanFunction.naiveAtMostOneClauses`. -/
lemma naiveAtMostOneClauses_def (vars : Fin n → Fin d) :
    naiveAtMostOneClauses vars =
      (List.finRange n).flatMap fun j ↦
        (List.finRange j.val).map fun i ↦
          {Literal.mk (vars ⟨i.val, i.isLt.trans j.isLt⟩) false, Literal.mk (vars j) false} :=
  rfl

/-- Membership characterization for `BooleanFunction.naiveAtMostOneClauses`. -/
lemma mem_naiveAtMostOneClauses_iff {vars : Fin n → Fin d} {C : Finset (Literal d)} :
    C ∈ naiveAtMostOneClauses vars ↔
      ∃ i j : Fin n, i < j ∧ C = {Literal.mk (vars i) false, Literal.mk (vars j) false} := by
  simp only [naiveAtMostOneClauses_def, List.mem_flatMap, List.mem_finRange, List.mem_map,
    true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨⟨i.val, i.isLt.trans j.isLt⟩, j, i.isLt, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨j, ⟨i.val, hij⟩, rfl⟩

private lemma sum_map_val_map_succ {m : ℕ} (l : List (Fin m)) :
    ((l.map Fin.succ).map Fin.val).sum = (l.map Fin.val).sum + l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Fin.val_succ, List.length_cons, ih]
    omega

private lemma sum_map_val_finRange (m : ℕ) :
    ((List.finRange m).map Fin.val).sum = m.choose 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.val_zero, zero_add,
      sum_map_val_map_succ, ih, List.length_finRange, Nat.choose_succ_succ m 1,
      Nat.choose_one_right]
    exact Nat.add_comm _ _

/-- The naive pairwise at-most-one CNF encoding contains $\binom{n}{2}$ clauses. -/
theorem length_naiveAtMostOneClauses (vars : Fin n → Fin d) :
    (naiveAtMostOneClauses vars).length = n.choose 2 := by
  rw [naiveAtMostOneClauses_def, List.length_flatMap]
  have hmap :
      List.map (fun j : Fin n ↦
        (List.map (fun i : Fin j.val ↦
          ({Literal.mk (vars ⟨i.val, i.isLt.trans j.isLt⟩) false,
            Literal.mk (vars j) false} : Finset (Literal d)))
          (List.finRange j.val)).length) (List.finRange n) =
        (List.finRange n).map Fin.val := by
    refine List.map_congr_left fun j _ ↦ ?_
    rw [List.length_map, List.length_finRange]
  rw [hmap, sum_map_val_finRange]

/-- `BooleanFunction.naiveAtMostOneClauses` evaluates to `true` at $a$ iff $i \mapsto
a(\mathrm{vars}\,i)$ satisfies `BooleanFunction.IsAtMostOne`. -/
@[grind =]
theorem evalCNF_naiveAtMostOneClauses_eq_true_iff {vars : Fin n → Fin d} {a : Fin d → Bool} :
    evalCNF (naiveAtMostOneClauses vars) a = true ↔ IsAtMostOne (fun i ↦ a (vars i)) := by
  rw [evalCNF_eq_true_iff]
  refine ⟨fun h i j hi hj ↦ ?_, fun hamo C hC ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hmem : ({Literal.mk (vars i) false, Literal.mk (vars j) false} : Finset (Literal d)) ∈
          naiveAtMostOneClauses vars :=
        mem_naiveAtMostOneClauses_iff.mpr ⟨i, j, hij, rfl⟩
      exact False.elim ((evalClause_nand (vars i) (vars j) a).mp (h _ hmem) ⟨hi, hj⟩)
    · rfl
    · have hmem : ({Literal.mk (vars j) false, Literal.mk (vars i) false} : Finset (Literal d)) ∈
          naiveAtMostOneClauses vars :=
        mem_naiveAtMostOneClauses_iff.mpr ⟨j, i, hji, rfl⟩
      exact False.elim ((evalClause_nand (vars j) (vars i) a).mp (h _ hmem) ⟨hj, hi⟩)
  · obtain ⟨i, j, hij, rfl⟩ := mem_naiveAtMostOneClauses_iff.mp hC
    exact (evalClause_nand (vars i) (vars j) a).mpr fun ⟨hi, hj⟩ ↦ hij.ne (hamo i j hi hj)

/-- The naive pairwise exact-one CNF encoding, consisting of `BooleanFunction.atLeastOneClause`
followed by the $\binom{n}{2}$ pairwise exclusion clauses of
`BooleanFunction.naiveAtMostOneClauses`. -/
def naiveExactOneClauses (vars : Fin n → Fin d) : CNF d :=
  atLeastOneClause vars :: naiveAtMostOneClauses vars

/-- Definitional unfolding of `BooleanFunction.naiveExactOneClauses`. -/
lemma naiveExactOneClauses_def (vars : Fin n → Fin d) :
    naiveExactOneClauses vars = atLeastOneClause vars :: naiveAtMostOneClauses vars :=
  rfl

/-- The naive pairwise exact-one CNF encoding contains $1 + \binom{n}{2}$ clauses. -/
theorem length_naiveExactOneClauses (vars : Fin n → Fin d) :
    (naiveExactOneClauses vars).length = 1 + n.choose 2 := by
  rw [naiveExactOneClauses_def, List.length_cons, length_naiveAtMostOneClauses, add_comm]

/-- `BooleanFunction.naiveExactOneClauses` evaluates to `true` at $a$ iff $i \mapsto
a(\mathrm{vars}\,i)$ satisfies `BooleanFunction.IsExactOne` (requiring no injectivity hypothesis on
`vars`). -/
@[grind =]
theorem evalCNF_naiveExactOneClauses_eq_true_iff {vars : Fin n → Fin d} {a : Fin d → Bool} :
    evalCNF (naiveExactOneClauses vars) a = true ↔ IsExactOne (fun i ↦ a (vars i)) := by
  rw [naiveExactOneClauses_def, evalCNF_cons, Bool.and_eq_true,
    evalClause_atLeastOneClause_eq_true_iff, evalCNF_naiveAtMostOneClauses_eq_true_iff,
    isExactOne_iff_exists_and_isAtMostOne]

end NaiveExactOne

/-! ### 4. Sinz Sequential Counter At-Most-One and Exact-One Encodings -/

section SinzSequentialCounter

variable {d n : ℕ}

/-- Forward implication clauses $x_j \to s_j$ ($\{\neg x_j, s_j\}$) for $0 \le j < n - 1$ in Sinz's
sequential counter encoding. -/
def sinzVarToAuxClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) : CNF d :=
  List.ofFn fun j : Fin (n - 1) ↦
    {Literal.mk (vars ⟨j.val, by omega⟩) false, Literal.mk (aux j) true}

/-- Monotonicity clauses $s_j \to s_{j+1}$ ($\{\neg s_j, s_{j+1}\}$) for $0 \le j < n - 2$ in
Sinz's sequential counter encoding. -/
def sinzAuxMonoClauses (aux : Fin (n - 1) → Fin d) : CNF d :=
  List.ofFn fun j : Fin (n - 2) ↦
    {Literal.mk (aux ⟨j.val, by omega⟩) false, Literal.mk (aux ⟨j.val + 1, by omega⟩) true}

/-- Mutual-exclusion clauses $\neg x_{j+1} \vee \neg s_j$ ($\{\neg x_{j+1}, \neg s_j\}$) for
$0 \le j < n - 1$ in Sinz's sequential counter encoding. -/
def sinzExclusionClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) : CNF d :=
  List.ofFn fun j : Fin (n - 1) ↦
    {Literal.mk (vars ⟨j.val + 1, by omega⟩) false, Literal.mk (aux j) false}

/-- Sinz's sequential counter at-most-one $2$-CNF encoding using $n - 1$ auxiliary counter
variables and $3n - 4$ binary clauses (for $n \ge 2$). -/
def sinzAtMostOneClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) : CNF d :=
  sinzVarToAuxClauses vars aux ++ sinzAuxMonoClauses aux ++ sinzExclusionClauses vars aux

/-- Definitional unfolding of `BooleanFunction.sinzAtMostOneClauses`. -/
lemma sinzAtMostOneClauses_def (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) :
    sinzAtMostOneClauses vars aux =
      sinzVarToAuxClauses vars aux ++ sinzAuxMonoClauses aux ++ sinzExclusionClauses vars aux :=
  rfl

/-- Reverse implication and final disjunction clauses for $n \ge 2$ in Sinz's exact-one encoding:
$s_0 \to x_0$ ($\{\neg s_0, x_0\}$), $s_{j+1} \to s_j \vee x_{j+1}$
($\{\neg s_{j+1}, s_j, x_{j+1}\}$ for $0 \le j < n - 2$), and $s_{n-2} \vee x_{n-1}$
($\{s_{n-2}, x_{n-1}\}$), totaling $n$ clauses. -/
def sinzReverseClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) (hn : 2 ≤ n) : CNF d :=
  [{Literal.mk (aux ⟨0, by omega⟩) false, Literal.mk (vars ⟨0, by omega⟩) true}] ++
    (List.ofFn fun j : Fin (n - 2) ↦
      {Literal.mk (aux ⟨j.val + 1, by omega⟩) false,
        Literal.mk (aux ⟨j.val, by omega⟩) true,
        Literal.mk (vars ⟨j.val + 1, by omega⟩) true}) ++
    [{Literal.mk (aux ⟨n - 2, by omega⟩) true, Literal.mk (vars ⟨n - 1, by omega⟩) true}]

/-- Sinz's sequential counter exact-one $3$-CNF encoding on primary variables
`vars : Fin n → Fin d` and auxiliary variables `aux : Fin (n - 1) → Fin d`:
- for $n \ge 2$, the $4n - 4$ clauses formed by `sinzAtMostOneClauses` and `sinzReverseClauses`
  (corresponding to fixing the terminal counter $s_n$ to `true` and omitting the two tautological
  implications into $s_n$);
- for $n = 1$, the single unit clause $\{x_0\}$;
- for $n = 0$, the single empty clause $[\emptyset]$. -/
def sinzExactOneClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) : CNF d :=
  if hn : 2 ≤ n then
    sinzAtMostOneClauses vars aux ++ sinzReverseClauses vars aux hn
  else if hn1 : n = 1 then
    [{Literal.mk (vars ⟨0, by omega⟩) true}]
  else
    [∅]

/-- Definitional unfolding of `BooleanFunction.sinzExactOneClauses`. -/
lemma sinzExactOneClauses_def (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d) :
    sinzExactOneClauses vars aux =
      if hn : 2 ≤ n then
        sinzAtMostOneClauses vars aux ++ sinzReverseClauses vars aux hn
      else if hn1 : n = 1 then
        [{Literal.mk (vars ⟨0, by omega⟩) true}]
      else
        [∅] :=
  rfl

/-- Unfolding of `BooleanFunction.sinzExactOneClauses` for $n \ge 2$. -/
lemma sinzExactOneClauses_of_two_le (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (hn : 2 ≤ n) :
    sinzExactOneClauses vars aux =
      sinzAtMostOneClauses vars aux ++ sinzReverseClauses vars aux hn := by
  rw [sinzExactOneClauses_def]; split_ifs; rfl

/-- Unfolding of `BooleanFunction.sinzExactOneClauses` at $n = 1$. -/
@[simp]
lemma sinzExactOneClauses_one (vars : Fin 1 → Fin d) (aux : Fin 0 → Fin d) :
    sinzExactOneClauses vars aux = [{Literal.mk (vars 0) true}] :=
  rfl

/-- Unfolding of `BooleanFunction.sinzExactOneClauses` at $n = 0$. -/
@[simp]
lemma sinzExactOneClauses_zero (vars : Fin 0 → Fin d) (aux : Fin 0 → Fin d) :
    sinzExactOneClauses vars aux = [∅] :=
  rfl

/-- For $n \ge 2$, `BooleanFunction.sinzAtMostOneClauses` has exact length $3n - 4$. -/
theorem length_sinzAtMostOneClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (hn : 2 ≤ n) :
    (sinzAtMostOneClauses vars aux).length = 3 * n - 4 := by
  simp only [sinzAtMostOneClauses_def, sinzVarToAuxClauses, sinzAuxMonoClauses,
    sinzExclusionClauses, List.length_append, List.length_ofFn]
  omega

/-- For $n \ge 2$, `BooleanFunction.sinzReverseClauses` has exact length $n$. -/
lemma length_sinzReverseClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (hn : 2 ≤ n) :
    (sinzReverseClauses vars aux hn).length = n := by
  simp only [sinzReverseClauses, List.length_append, List.length_singleton, List.length_ofFn]
  omega

/-- For $n \ge 2$, Sinz's sequential counter exact-one encoding `sinzExactOneClauses` contains
exactly $4n - 4$ clauses. -/
theorem length_sinzExactOneClauses (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (hn : 2 ≤ n) :
    (sinzExactOneClauses vars aux).length = 4 * n - 4 := by
  rw [sinzExactOneClauses_of_two_le vars aux hn, List.length_append,
    length_sinzAtMostOneClauses vars aux hn, length_sinzReverseClauses vars aux hn]
  omega

/-- Every clause in `BooleanFunction.sinzAtMostOneClauses` has cardinality at most $2$. -/
lemma card_le_two_of_mem_sinzAtMostOneClauses {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    {C : Finset (Literal d)} (hC : C ∈ sinzAtMostOneClauses vars aux) : C.card ≤ 2 := by
  simp only [sinzAtMostOneClauses_def, sinzVarToAuxClauses, sinzAuxMonoClauses,
    sinzExclusionClauses, List.mem_append, List.mem_ofFn] at hC
  rcases hC with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩ <;> exact card_pair_le_two _ _

/-- Every clause in `BooleanFunction.sinzExactOneClauses` has cardinality at most $3$ (so the
encoding is always a $3$-CNF). -/
theorem card_le_three_of_mem_sinzExactOneClauses {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} {C : Finset (Literal d)}
    (hC : C ∈ sinzExactOneClauses vars aux) : C.card ≤ 3 := by
  rw [sinzExactOneClauses_def] at hC
  split_ifs at hC with hn hn1
  · rw [List.mem_append] at hC
    rcases hC with hamo | hrev
    · exact (card_le_two_of_mem_sinzAtMostOneClauses hamo).trans (by omega)
    · simp only [sinzReverseClauses, List.mem_append, List.mem_singleton, List.mem_ofFn] at hrev
      rcases hrev with (rfl | ⟨j, rfl⟩) | rfl
      · exact (card_pair_le_two _ _).trans (by omega)
      · exact card_triple_le_three _ _ _
      · exact (card_pair_le_two _ _).trans (by omega)
  · rw [List.mem_singleton] at hC; subst hC; simp
  · rw [List.mem_singleton] at hC; subst hC; simp

/-- Evaluating `BooleanFunction.sinzExactOneClauses` always produces a Boolean function in
`BooleanFunction.kCNFClass d 3`. -/
theorem evalCNF_sinzExactOneClauses_mem_kCNFClass (vars : Fin n → Fin d)
    (aux : Fin (n - 1) → Fin d) :
    evalCNF (sinzExactOneClauses vars aux) ∈ kCNFClass d 3 :=
  evalCNF_mem_kCNFClass fun _ hC ↦ card_le_three_of_mem_sinzExactOneClauses hC

/-- Variable support bound: every literal occurring in `sinzExactOneClauses vars aux` references a
variable in `Set.range vars ∪ Set.range aux`. -/
lemma var_mem_of_mem_sinzExactOneClauses {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    {C : Finset (Literal d)} (hC : C ∈ sinzExactOneClauses vars aux) {l : Literal d}
    (hl : l ∈ C) : l.var ∈ Set.range vars ∪ Set.range aux := by
  rw [sinzExactOneClauses_def] at hC
  split_ifs at hC with hn hn1
  · simp only [sinzAtMostOneClauses_def, sinzVarToAuxClauses, sinzAuxMonoClauses,
      sinzExclusionClauses, sinzReverseClauses, List.mem_append, List.mem_ofFn,
      List.mem_singleton] at hC
    rcases hC with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ((rfl | ⟨j, rfl⟩) | rfl)
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inl ⟨_, rfl⟩
      · rw [Finset.mem_singleton.mp hl]; exact Or.inr ⟨_, rfl⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr ⟨_, rfl⟩
      · rw [Finset.mem_singleton.mp hl]; exact Or.inr ⟨_, rfl⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inl ⟨_, rfl⟩
      · rw [Finset.mem_singleton.mp hl]; exact Or.inr ⟨_, rfl⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr ⟨_, rfl⟩
      · rw [Finset.mem_singleton.mp hl]; exact Or.inl ⟨_, rfl⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr ⟨_, rfl⟩
      · rcases Finset.mem_insert.mp hl with rfl | hl
        · exact Or.inr ⟨_, rfl⟩
        · rw [Finset.mem_singleton.mp hl]; exact Or.inl ⟨_, rfl⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr ⟨_, rfl⟩
      · rw [Finset.mem_singleton.mp hl]; exact Or.inl ⟨_, rfl⟩
  · rw [List.mem_singleton] at hC; subst hC
    rw [Finset.mem_singleton.mp hl]; exact Or.inl ⟨_, rfl⟩
  · rw [List.mem_singleton] at hC; subst hC
    exact False.elim (Finset.notMem_empty l hl)

/-- Monotonicity of counter variables on any satisfying assignment of `sinzAuxMonoClauses`: if
$j \le k$, then $a(\mathrm{aux}\,j) = \mathrm{true} \implies a(\mathrm{aux}\,k) = \mathrm{true}$. -/
private lemma aux_mono_of_evalCNF_sinzAuxMonoClauses {aux : Fin (n - 1) → Fin d}
    {a : Fin d → Bool} (hmono : evalCNF (sinzAuxMonoClauses aux) a = true) :
    ∀ {j k : Fin (n - 1)}, j ≤ k → a (aux j) = true → a (aux k) = true := by
  have hstep : ∀ m : Fin (n - 2),
      a (aux ⟨m.val, by omega⟩) = true → a (aux ⟨m.val + 1, by omega⟩) = true := by
    intro m
    have hm := (evalCNF_ofFn_eq_true_iff _ a).mp hmono m
    exact (evalClause_imp _ _ a).mp hm
  intro j k hjk hj
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k.val = j.val + t := ⟨k.val - j.val, by omega⟩
  induction t generalizing k with
  | zero =>
    have heq : k = j := Fin.ext (by omega)
    exact heq ▸ hj
  | succ t ih =>
    have hk' : j.val + t < n - 1 := by omega
    have hprev : a (aux ⟨j.val + t, hk'⟩) = true :=
      ih (Fin.le_def.mpr (by dsimp; omega)) rfl
    have hstep' := hstep ⟨j.val + t, by omega⟩ hprev
    have heq : (⟨j.val + t + 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext (by dsimp; omega)
    exact heq ▸ hstep'

/-- Forward counter propagation: on any assignment satisfying `sinzVarToAuxClauses` and
`sinzAuxMonoClauses`, if $k \le j$ and $a(\mathrm{vars}\,k) = \mathrm{true}$, then
$a(\mathrm{aux}\,j) = \mathrm{true}$. -/
private lemma aux_eq_true_of_le_of_evalCNF {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    {a : Fin d → Bool} (hvar : evalCNF (sinzVarToAuxClauses vars aux) a = true)
    (hmono : evalCNF (sinzAuxMonoClauses aux) a = true) {k : Fin n} {j : Fin (n - 1)}
    (hkj : k.val ≤ j.val) (hk : a (vars k) = true) : a (aux j) = true := by
  let k' : Fin (n - 1) := ⟨k.val, by omega⟩
  have hk_eq : (⟨k'.val, by omega⟩ : Fin n) = k := Fin.ext rfl
  have h1 : a (aux k') = true :=
    (evalClause_imp _ _ a).mp ((evalCNF_ofFn_eq_true_iff _ a).mp hvar k') (hk_eq ▸ hk)
  exact aux_mono_of_evalCNF_sinzAuxMonoClauses hmono hkj h1

/-- **Unconditional Soundness of `sinzAtMostOneClauses`**: if `sinzAtMostOneClauses vars aux`
evaluates to `true` at $a$ (with no injectivity or disjointness assumptions on `vars` or `aux`),
then $i \mapsto a(\mathrm{vars}\,i)$ satisfies `BooleanFunction.IsAtMostOne`. -/
theorem isAtMostOne_of_evalCNF_sinzAtMostOneClauses {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} {a : Fin d → Bool}
    (h : evalCNF (sinzAtMostOneClauses vars aux) a = true) :
    IsAtMostOne (fun i ↦ a (vars i)) := by
  rw [sinzAtMostOneClauses_def, evalCNF_append, evalCNF_append, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨hvar, hmono⟩, hexcl⟩ := h
  have hex : ∀ i j : Fin n, i < j → ¬ (a (vars i) = true ∧ a (vars j) = true) := by
    intro i j hij ⟨hi, hj⟩
    let p : Fin (n - 1) := ⟨j.val - 1, by omega⟩
    have hip : i.val ≤ p.val := by dsimp [p]; omega
    have hsp : a (aux p) = true := aux_eq_true_of_le_of_evalCNF hvar hmono hip hi
    have hp_eq : (⟨p.val + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [p]; omega)
    have hnand := (evalClause_nand _ _ a).mp ((evalCNF_ofFn_eq_true_iff _ a).mp hexcl p)
    exact hnand ⟨hp_eq ▸ hj, hsp⟩
  intro i j hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (hex i j hij ⟨hi, hj⟩)
  · rfl
  · exact False.elim (hex j i hji ⟨hj, hi⟩)

/-- Backward counter invariant: on any assignment satisfying `sinzReverseClauses`, if
$a(\mathrm{aux}\,j) = \mathrm{true}$, then $a(\mathrm{vars}\,i) = \mathrm{true}$ for some
$i \in \mathrm{Fin}\,n$ with $i \le j$. -/
private lemma exists_le_vars_eq_true_of_evalCNF_sinzReverseClauses {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} {hn : 2 ≤ n} {a : Fin d → Bool}
    (hrev : evalCNF (sinzReverseClauses vars aux hn) a = true) :
    ∀ j : Fin (n - 1), a (aux j) = true → ∃ i : Fin n, i.val ≤ j.val ∧ a (vars i) = true := by
  rw [sinzReverseClauses, evalCNF_append, evalCNF_append, Bool.and_eq_true,
    Bool.and_eq_true, evalCNF_singleton, evalCNF_singleton] at hrev
  obtain ⟨⟨h0, hmid⟩, _⟩ := hrev
  have h0' : a (aux ⟨0, by omega⟩) = true → a (vars ⟨0, by omega⟩) = true :=
    (evalClause_imp _ _ a).mp h0
  have hmid' : ∀ m : Fin (n - 2), a (aux ⟨m.val + 1, by omega⟩) = true →
      a (aux ⟨m.val, by omega⟩) = true ∨ a (vars ⟨m.val + 1, by omega⟩) = true :=
    fun m ↦ (evalClause_imp_or _ _ _ a).mp ((evalCNF_ofFn_eq_true_iff _ a).mp hmid m)
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    intro hs0
    exact ⟨⟨0, by omega⟩, le_rfl, h0' hs0⟩
  | succ m ih =>
    intro hsm1
    rcases hmid' ⟨m, by omega⟩ hsm1 with hsm | hxm1
    · obtain ⟨i, him, hxi⟩ := ih (by omega) hsm
      exact ⟨i, by dsimp at him ⊢; omega, hxi⟩
    · exact ⟨⟨m + 1, by omega⟩, le_rfl, hxm1⟩

/-- **Unconditional Soundness of `sinzExactOneClauses`**: if `sinzExactOneClauses vars aux`
evaluates to `true` at $a$ (with no injectivity or disjointness assumptions on `vars` or `aux`),
then $i \mapsto a(\mathrm{vars}\,i)$ satisfies `BooleanFunction.IsExactOne`. -/
theorem isExactOne_of_evalCNF_sinzExactOneClauses {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} {a : Fin d → Bool}
    (h : evalCNF (sinzExactOneClauses vars aux) a = true) :
    IsExactOne (fun i ↦ a (vars i)) := by
  rw [sinzExactOneClauses_def] at h
  split_ifs at h with hn hn1
  · rw [evalCNF_append, Bool.and_eq_true] at h
    obtain ⟨hamo_cnf, hrev_cnf⟩ := h
    rw [isExactOne_iff_exists_and_isAtMostOne]
    refine ⟨?_, isAtMostOne_of_evalCNF_sinzAtMostOneClauses hamo_cnf⟩
    have hlast : a (aux ⟨n - 2, by omega⟩) = true ∨ a (vars ⟨n - 1, by omega⟩) = true := by
      have hrev' := hrev_cnf
      rw [sinzReverseClauses, evalCNF_append, Bool.and_eq_true, evalCNF_singleton] at hrev'
      exact (evalClause_or _ _ a).mp hrev'.2
    rcases hlast with hsn2 | hxn1
    · obtain ⟨i, _, hxi⟩ :=
        exists_le_vars_eq_true_of_evalCNF_sinzReverseClauses hrev_cnf ⟨n - 2, by omega⟩ hsn2
      exact ⟨i, hxi⟩
    · exact ⟨⟨n - 1, by omega⟩, hxn1⟩
  · subst hn1
    rw [evalCNF_singleton, evalClause_singleton, Literal.eval_mk_true] at h
    exact isExactOne_fin_one_iff.mpr h
  · rw [evalCNF_singleton, evalClause_empty] at h
    exact Bool.noConfusion h

/-- The $j$-th prefix-disjunction counter bit $s_j := \bigvee_{k \le j} x_k$ associated with a
primary Boolean tuple $x : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def sinzCounterBit (x : Fin n → Bool) (j : Fin (n - 1)) : Bool :=
  decide (∃ k : Fin n, k.val ≤ j.val ∧ x k = true)

/-- Definitional unfolding of `BooleanFunction.sinzCounterBit`. -/
lemma sinzCounterBit_def (x : Fin n → Bool) (j : Fin (n - 1)) :
    sinzCounterBit x j = decide (∃ k : Fin n, k.val ≤ j.val ∧ x k = true) :=
  rfl

/-- `BooleanFunction.sinzCounterBit` evaluates to `true` iff $x_k = \mathrm{true}$ for some
$k \le j$. -/
@[simp, grind =]
lemma sinzCounterBit_eq_true_iff {x : Fin n → Bool} {j : Fin (n - 1)} :
    sinzCounterBit x j = true ↔ ∃ k : Fin n, k.val ≤ j.val ∧ x k = true :=
  decide_eq_true_iff

/-- Deterministic counter characterization: on **every** assignment $a$ satisfying
`sinzExactOneClauses vars aux` (without any injectivity or disjointness hypotheses), each auxiliary
variable $a(\mathrm{aux}\,j)$ is uniquely forced to equal `sinzCounterBit (a ∘ vars) j`. -/
theorem evalCNF_sinzExactOneClauses_aux_eq {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    {a : Fin d → Bool} (h : evalCNF (sinzExactOneClauses vars aux) a = true)
    (j : Fin (n - 1)) :
    a (aux j) = sinzCounterBit (fun i ↦ a (vars i)) j := by
  have hj := j.isLt
  have hn : 2 ≤ n := by omega
  rw [sinzExactOneClauses_of_two_le vars aux hn, evalCNF_append, Bool.and_eq_true] at h
  obtain ⟨hamo, hrev⟩ := h
  rw [sinzAtMostOneClauses_def, evalCNF_append, evalCNF_append, Bool.and_eq_true,
    Bool.and_eq_true] at hamo
  obtain ⟨⟨hvar, hmono⟩, _⟩ := hamo
  apply Bool.eq_iff_iff.mpr
  rw [sinzCounterBit_eq_true_iff]
  exact ⟨exists_le_vars_eq_true_of_evalCNF_sinzReverseClauses hrev j,
    fun ⟨k, hkj, hk⟩ ↦ aux_eq_true_of_le_of_evalCNF hvar hmono hkj hk⟩

/-- Computable extension of an assignment $a : \mathrm{Fin}\,d \to \mathrm{Bool}$ setting each
auxiliary variable $v = \mathrm{aux}\,j$ to the prefix-disjunction bit
`sinzCounterBit (a ∘ vars) j` and preserving $a(v)$ for all $v \notin \mathrm{range}(\mathrm{aux})$.
-/
def sinzExtendAssignment (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (a : Fin d → Bool) (v : Fin d) : Bool :=
  if ∃ j : Fin (n - 1), aux j = v then
    decide (∃ j : Fin (n - 1), aux j = v ∧ sinzCounterBit (fun i ↦ a (vars i)) j = true)
  else
    a v

/-- Definitional unfolding of `BooleanFunction.sinzExtendAssignment`. -/
lemma sinzExtendAssignment_def (vars : Fin n → Fin d) (aux : Fin (n - 1) → Fin d)
    (a : Fin d → Bool) (v : Fin d) :
    sinzExtendAssignment vars aux a v =
      if ∃ j : Fin (n - 1), aux j = v then
        decide (∃ j : Fin (n - 1), aux j = v ∧ sinzCounterBit (fun i ↦ a (vars i)) j = true)
      else
        a v :=
  rfl

/-- Outside `Set.range aux`, `sinzExtendAssignment vars aux a` agrees identically with $a$. -/
lemma sinzExtendAssignment_of_notMem_range {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    {a : Fin d → Bool} {v : Fin d} (hv : v ∉ Set.range aux) :
    sinzExtendAssignment vars aux a v = a v := by
  rw [sinzExtendAssignment_def]
  split_ifs with h
  · exact False.elim (hv h)
  · rfl

/-- When `aux` is disjoint from `vars`, `sinzExtendAssignment` preserves all primary variables
`vars i`. -/
lemma sinzExtendAssignment_vars {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) (a : Fin d → Bool) (i : Fin n) :
    sinzExtendAssignment vars aux a (vars i) = a (vars i) :=
  sinzExtendAssignment_of_notMem_range fun ⟨j, hj⟩ ↦ hdisj j i hj

/-- When `aux` is injective, `sinzExtendAssignment` evaluates at `aux j` to
`sinzCounterBit (a ∘ vars) j`. -/
lemma sinzExtendAssignment_aux {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d}
    (haux : Function.Injective aux) (a : Fin d → Bool) (j : Fin (n - 1)) :
    sinzExtendAssignment vars aux a (aux j) = sinzCounterBit (fun i ↦ a (vars i)) j := by
  rw [sinzExtendAssignment_def]
  split_ifs with h
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, haux.eq_iff, exists_eq_left]
  · exact False.elim (h ⟨j, rfl⟩)

/-- **Completeness of `sinzAtMostOneClauses`**: if `aux` is injective and disjoint from `vars`,
and $i \mapsto a(\mathrm{vars}\,i)$ satisfies `IsAtMostOne`, then `sinzExtendAssignment vars aux a`
satisfies `sinzAtMostOneClauses vars aux`. -/
theorem evalCNF_sinzAtMostOneClauses_sinzExtendAssignment {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) {a : Fin d → Bool}
    (hamo : IsAtMostOne (fun i ↦ a (vars i))) :
    evalCNF (sinzAtMostOneClauses vars aux) (sinzExtendAssignment vars aux a) = true := by
  rw [sinzAtMostOneClauses_def, evalCNF_append, evalCNF_append, Bool.and_eq_true,
    Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [sinzVarToAuxClauses, evalCNF_ofFn_eq_true_iff]
    intro j
    rw [evalClause_imp, sinzExtendAssignment_vars hdisj, sinzExtendAssignment_aux haux,
      sinzCounterBit_eq_true_iff]
    exact fun hj ↦ ⟨⟨j.val, by omega⟩, le_rfl, hj⟩
  · rw [sinzAuxMonoClauses, evalCNF_ofFn_eq_true_iff]
    intro j
    rw [evalClause_imp, sinzExtendAssignment_aux haux, sinzExtendAssignment_aux haux,
      sinzCounterBit_eq_true_iff, sinzCounterBit_eq_true_iff]
    exact fun ⟨k, hkj, hk⟩ ↦ ⟨k, by dsimp at hkj ⊢; omega, hk⟩
  · rw [sinzExclusionClauses, evalCNF_ofFn_eq_true_iff]
    intro j
    rw [evalClause_nand, sinzExtendAssignment_vars hdisj, sinzExtendAssignment_aux haux,
      sinzCounterBit_eq_true_iff]
    rintro ⟨hxj1, k, hkj, hxk⟩
    have heq : (⟨j.val + 1, by omega⟩ : Fin n) = k := hamo _ _ hxj1 hxk
    have hval : j.val + 1 = k.val := congr_arg Fin.val heq
    omega

/-- **Completeness of `sinzExactOneClauses`**: if `aux` is injective and disjoint from `vars`, and
$i \mapsto a(\mathrm{vars}\,i)$ satisfies `IsExactOne`, then `sinzExtendAssignment vars aux a`
satisfies `sinzExactOneClauses vars aux`. -/
theorem evalCNF_sinzExactOneClauses_sinzExtendAssignment {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) {a : Fin d → Bool}
    (hexo : IsExactOne (fun i ↦ a (vars i))) :
    evalCNF (sinzExactOneClauses vars aux) (sinzExtendAssignment vars aux a) = true := by
  rw [sinzExactOneClauses_def]
  split_ifs with hn hn1
  · rw [evalCNF_append, Bool.and_eq_true]
    refine ⟨evalCNF_sinzAtMostOneClauses_sinzExtendAssignment haux hdisj hexo.isAtMostOne, ?_⟩
    rw [sinzReverseClauses, evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true,
      evalCNF_singleton, evalCNF_singleton]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [evalClause_imp, sinzExtendAssignment_aux haux, sinzExtendAssignment_vars hdisj,
        sinzCounterBit_eq_true_iff]
      rintro ⟨k, hk0, hxk⟩
      have hk_eq : k = ⟨0, by omega⟩ := Fin.ext (by dsimp at hk0 ⊢; omega)
      exact hk_eq ▸ hxk
    · rw [evalCNF_ofFn_eq_true_iff]
      intro j
      rw [evalClause_imp_or, sinzExtendAssignment_aux haux, sinzExtendAssignment_aux haux,
        sinzExtendAssignment_vars hdisj, sinzCounterBit_eq_true_iff, sinzCounterBit_eq_true_iff]
      rintro ⟨k, hkj1, hxk⟩
      by_cases hkj : k.val ≤ j.val
      · exact Or.inl ⟨k, hkj, hxk⟩
      · have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp at hkj1 ⊢; omega)
        exact Or.inr (hk_eq ▸ hxk)
    · rw [evalClause_or, sinzExtendAssignment_aux haux, sinzExtendAssignment_vars hdisj,
        sinzCounterBit_eq_true_iff]
      obtain ⟨i₀, hi₀, _⟩ := hexo
      by_cases hi₀_lt : i₀.val ≤ n - 2
      · exact Or.inl ⟨i₀, hi₀_lt, hi₀⟩
      · have hi₀_lt_n := i₀.isLt
        have hi₀_eq : i₀ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (hi₀_eq ▸ hi₀)
  · subst hn1
    rw [evalCNF_singleton, evalClause_singleton, Literal.eval_mk_true,
      sinzExtendAssignment_vars hdisj]
    exact isExactOne_fin_one_iff.mp hexo
  · have hn0 : n = 0 := by omega
    subst hn0
    exact False.elim (not_isExactOne_zero _ hexo)

/-- Existential completeness of `sinzExactOneClauses`: under fresh injective auxiliary variables
`aux`, every exact-one assignment $a$ admits an extension $a'$ agreeing with $a$ outside
`Set.range aux` (and hence on all `vars i`) that satisfies `sinzExactOneClauses vars aux`. -/
theorem exists_agree_evalCNF_sinzExactOneClauses_of_isExactOne {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) {a : Fin d → Bool}
    (hexo : IsExactOne (fun i ↦ a (vars i))) :
    ∃ a' : Fin d → Bool,
      (∀ v ∉ Set.range aux, a' v = a v) ∧
      (∀ i : Fin n, a' (vars i) = a (vars i)) ∧
      evalCNF (sinzExactOneClauses vars aux) a' = true :=
  ⟨sinzExtendAssignment vars aux a,
    fun _ hv ↦ sinzExtendAssignment_of_notMem_range hv,
    sinzExtendAssignment_vars hdisj a,
    evalCNF_sinzExactOneClauses_sinzExtendAssignment haux hdisj hexo⟩

/-- Parsimonious uniqueness of the satisfying extension: under fresh injective auxiliary variables
`aux`, every exact-one assignment $a$ admits a **unique** assignment $a'$ agreeing with $a$ outside
`Set.range aux` and satisfying `sinzExactOneClauses vars aux`. -/
theorem existsUnique_agree_evalCNF_sinzExactOneClauses_of_isExactOne {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) {a : Fin d → Bool}
    (hexo : IsExactOne (fun i ↦ a (vars i))) :
    ∃! a' : Fin d → Bool,
      (∀ v ∉ Set.range aux, a' v = a v) ∧ evalCNF (sinzExactOneClauses vars aux) a' = true := by
  refine ⟨sinzExtendAssignment vars aux a,
    ⟨fun _ hv ↦ sinzExtendAssignment_of_notMem_range hv,
      evalCNF_sinzExactOneClauses_sinzExtendAssignment haux hdisj hexo⟩, ?_⟩
  rintro a' ⟨hagree, heval⟩
  have hvars_eq : (fun i ↦ a' (vars i)) = (fun i ↦ a (vars i)) :=
    funext fun i ↦ hagree (vars i) fun ⟨j, hj⟩ ↦ hdisj j i hj
  ext v
  by_cases hv : v ∈ Set.range aux
  · obtain ⟨j, rfl⟩ := hv
    rw [evalCNF_sinzExactOneClauses_aux_eq heval j, sinzExtendAssignment_aux haux, hvars_eq]
  · rw [hagree v hv, sinzExtendAssignment_of_notMem_range hv]

/-- **Exact Equisatisfiability of Sinz's Sequential Counter Encoding**: when `aux` is injective and
disjoint from `vars`, an assignment $a : \mathrm{Fin}\,d \to \mathrm{Bool}$ extends (off
`Set.range aux`) to a satisfying assignment of `sinzExactOneClauses vars aux` if and only if
$i \mapsto a(\mathrm{vars}\,i)$ satisfies `BooleanFunction.IsExactOne`. -/
theorem exists_agree_evalCNF_sinzExactOneClauses_iff {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) (a : Fin d → Bool) :
    (∃ a' : Fin d → Bool,
      (∀ v ∉ Set.range aux, a' v = a v) ∧
      evalCNF (sinzExactOneClauses vars aux) a' = true) ↔
      IsExactOne (fun i ↦ a (vars i)) := by
  refine ⟨?_, fun hexo ↦ ?_⟩
  · rintro ⟨a', hagree, heval⟩
    have hvars : (fun i ↦ a' (vars i)) = (fun i ↦ a (vars i)) :=
      funext fun i ↦ hagree (vars i) fun ⟨j, hj⟩ ↦ hdisj j i hj
    exact hvars ▸ isExactOne_of_evalCNF_sinzExactOneClauses heval
  · obtain ⟨a', hagree, _, heval⟩ :=
      exists_agree_evalCNF_sinzExactOneClauses_of_isExactOne haux hdisj hexo
    exact ⟨a', hagree, heval⟩

/-- Primary-variable equisatisfiability characterization: when `aux` is injective and disjoint from
`vars`, there exists $a'$ agreeing with $a$ on every `vars i` and satisfying
`sinzExactOneClauses vars aux` if and only if $i \mapsto a(\mathrm{vars}\,i)$ satisfies
`BooleanFunction.IsExactOne`. -/
theorem exists_vars_agree_evalCNF_sinzExactOneClauses_iff {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) (a : Fin d → Bool) :
    (∃ a' : Fin d → Bool,
      (∀ i : Fin n, a' (vars i) = a (vars i)) ∧
      evalCNF (sinzExactOneClauses vars aux) a' = true) ↔
      IsExactOne (fun i ↦ a (vars i)) := by
  refine ⟨?_, fun hexo ↦ ?_⟩
  · rintro ⟨a', hvars, heval⟩
    have hfun : (fun i ↦ a' (vars i)) = (fun i ↦ a (vars i)) := funext hvars
    exact hfun ▸ isExactOne_of_evalCNF_sinzExactOneClauses heval
  · obtain ⟨a', _, hvars, heval⟩ :=
      exists_agree_evalCNF_sinzExactOneClauses_of_isExactOne haux hdisj hexo
    exact ⟨a', hvars, heval⟩

/-- Tuple-extension equisatisfiability: when both `vars` and `aux` are injective and have disjoint
images, a Boolean tuple $x : \mathrm{Fin}\,n \to \mathrm{Bool}$ extends to an assignment
$a' : \mathrm{Fin}\,d \to \mathrm{Bool}$ with $a'(\mathrm{vars}\,i) = x_i$ satisfying
`sinzExactOneClauses vars aux` if and only if `IsExactOne x`. -/
theorem exists_evalCNF_sinzExactOneClauses_iff_isExactOne {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (hvars : Function.Injective vars)
    (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) (x : Fin n → Bool) :
    (∃ a' : Fin d → Bool,
      (∀ i : Fin n, a' (vars i) = x i) ∧
      evalCNF (sinzExactOneClauses vars aux) a' = true) ↔
      IsExactOne x := by
  let a0 : Fin d → Bool := fun v ↦
    if ∃ i : Fin n, vars i = v then decide (∃ i : Fin n, vars i = v ∧ x i = true) else false
  have ha0 : ∀ i : Fin n, a0 (vars i) = x i := by
    intro i
    dsimp [a0]
    split_ifs with h
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_iff, hvars.eq_iff, exists_eq_left]
    · exact False.elim (h ⟨i, rfl⟩)
  have hfun : (fun i ↦ a0 (vars i)) = x := funext ha0
  simpa [ha0, hfun] using exists_vars_agree_evalCNF_sinzExactOneClauses_iff haux hdisj a0

/-- Equivalence between Sinz's sequential counter encoding and the naive pairwise exact-one
encoding: when `aux` is injective and disjoint from `vars`, $a$ extends (off `Set.range aux`) to
satisfy `sinzExactOneClauses vars aux` iff $a$ directly satisfies `naiveExactOneClauses vars`. -/
theorem exists_agree_evalCNF_sinzExactOneClauses_iff_evalCNF_naiveExactOneClauses
    {vars : Fin n → Fin d} {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) (a : Fin d → Bool) :
    (∃ a' : Fin d → Bool,
      (∀ v ∉ Set.range aux, a' v = a v) ∧
      evalCNF (sinzExactOneClauses vars aux) a' = true) ↔
      evalCNF (naiveExactOneClauses vars) a = true := by
  rw [exists_agree_evalCNF_sinzExactOneClauses_iff haux hdisj a,
    evalCNF_naiveExactOneClauses_eq_true_iff]

/-- Modular context-preserving equisatisfiability: for any CNF formula $F : \mathrm{CNF}\,d$ whose
clauses contain no auxiliary variable in `Set.range aux`, appending `sinzExactOneClauses vars aux`
is equisatisfiable with appending `naiveExactOneClauses vars`. -/
theorem isSatisfiable_append_sinzExactOneClauses_iff {F : CNF d} {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i)
    (hF : ∀ C ∈ F, ∀ l ∈ C, l.var ∉ Set.range aux) :
    CNF.IsSatisfiable (F ++ sinzExactOneClauses vars aux) ↔
      CNF.IsSatisfiable (F ++ naiveExactOneClauses vars) := by
  simp only [CNF.isSatisfiable_iff, evalCNF_append, Bool.and_eq_true,
    evalCNF_naiveExactOneClauses_eq_true_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a', hFa', hsinz⟩
    exact ⟨a', hFa', isExactOne_of_evalCNF_sinzExactOneClauses hsinz⟩
  · rintro ⟨a, hFa, hexo⟩
    refine ⟨sinzExtendAssignment vars aux a, ?_,
      evalCNF_sinzExactOneClauses_sinzExtendAssignment haux hdisj hexo⟩
    have hcongr : evalCNF F (sinzExtendAssignment vars aux a) = evalCNF F a :=
      evalCNF_congr fun C hC l hl ↦ sinzExtendAssignment_of_notMem_range (hF C hC l hl)
    rwa [hcongr]

/-- Standalone equisatisfiability between `sinzExactOneClauses vars aux` and
`naiveExactOneClauses vars` when `aux` is injective and disjoint from `vars`. -/
theorem isSatisfiable_sinzExactOneClauses_iff_naiveExactOneClauses {vars : Fin n → Fin d}
    {aux : Fin (n - 1) → Fin d} (haux : Function.Injective aux)
    (hdisj : ∀ (j : Fin (n - 1)) (i : Fin n), aux j ≠ vars i) :
    CNF.IsSatisfiable (sinzExactOneClauses vars aux) ↔
      CNF.IsSatisfiable (naiveExactOneClauses vars) := by
  simpa using
    isSatisfiable_append_sinzExactOneClauses_iff (F := []) haux hdisj (by simp)

end SinzSequentialCounter

/-! ### 5. Concrete Witnesses and Hypothesis Sharpness on `Fin 5`, `Fin 4`, and `Fin 3` -/

section WitnessesAndSharpness

/-- Canonical primary variable embedding `0, 1, 2` into `Fin 5` for the $3$-variable sequential
counter benchmark. -/
def sinzWitnessVars : Fin 3 → Fin 5 := ![0, 1, 2]

/-- Canonical fresh auxiliary variable embedding `3, 4` into `Fin 5` for the $3$-variable
sequential counter benchmark. -/
def sinzWitnessAux : Fin 2 → Fin 5 := ![3, 4]

private lemma injective_sinzWitnessVars : Function.Injective sinzWitnessVars := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [sinzWitnessVars] at hij ⊢

private lemma injective_sinzWitnessAux : Function.Injective sinzWitnessAux := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [sinzWitnessAux] at hij ⊢

private lemma disjoint_sinzWitness :
    ∀ (j : Fin 2) (i : Fin 3), sinzWitnessAux j ≠ sinzWitnessVars i := by
  intro j i; fin_cases j <;> fin_cases i <;> decide

/-- Positive witness on `Fin 5` ($n = 3$, $d = 5$): `sinzExactOneClauses` has $4 \cdot 3 - 4 = 8$
clauses, and the exact-one tuple `![false, true, false]` extends to a satisfying assignment on
`Fin 5`. -/
theorem exists_extension_sinzExactOneClauses_fin_five :
    (sinzExactOneClauses sinzWitnessVars sinzWitnessAux).length = 8 ∧
      ∃ a' : Fin 5 → Bool,
        (∀ i : Fin 3, a' (sinzWitnessVars i) = (![false, true, false] : Fin 3 → Bool) i) ∧
        evalCNF (sinzExactOneClauses sinzWitnessVars sinzWitnessAux) a' = true := by
  refine ⟨length_sinzExactOneClauses sinzWitnessVars sinzWitnessAux (by decide), ?_⟩
  rw [exists_evalCNF_sinzExactOneClauses_iff_isExactOne injective_sinzWitnessVars
    injective_sinzWitnessAux disjoint_sinzWitness]
  exact ⟨1, rfl, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩

/-- Negative witness on `Fin 5` ($n = 3$, $d = 5$): the weight-$2$ tuple `![true, true, false]`
admits no auxiliary variable assignment satisfying `sinzExactOneClauses`. -/
theorem not_exists_extension_two_true_sinzExactOneClauses_fin_five :
    ¬ ∃ a' : Fin 5 → Bool,
      (∀ i : Fin 3, a' (sinzWitnessVars i) = (![true, true, false] : Fin 3 → Bool) i) ∧
      evalCNF (sinzExactOneClauses sinzWitnessVars sinzWitnessAux) a' = true := by
  rintro ⟨a', hvars, heval⟩
  have hexo := isExactOne_of_evalCNF_sinzExactOneClauses heval
  have h0 : a' (sinzWitnessVars 0) = true := hvars 0
  have h1 : a' (sinzWitnessVars 1) = true := hvars 1
  have h01 : (0 : Fin 3) = 1 := hexo.isAtMostOne 0 1 h0 h1
  exact absurd h01 (by decide)

/-- Negative witness on `Fin 5` ($n = 3$, $d = 5$): the all-`false` tuple `![false, false, false]`
admits no auxiliary variable assignment satisfying `sinzExactOneClauses`. -/
theorem not_exists_extension_all_false_sinzExactOneClauses_fin_five :
    ¬ ∃ a' : Fin 5 → Bool,
      (∀ i : Fin 3, a' (sinzWitnessVars i) = (![false, false, false] : Fin 3 → Bool) i) ∧
      evalCNF (sinzExactOneClauses sinzWitnessVars sinzWitnessAux) a' = true := by
  rintro ⟨a', hvars, heval⟩
  obtain ⟨i, hi, _⟩ := isExactOne_of_evalCNF_sinzExactOneClauses heval
  dsimp only at hi
  rw [hvars i] at hi
  fin_cases i <;> exact Bool.noConfusion hi

/-- Hypothesis-sharpness witness on `Fin 4`: if `aux` is disjoint from `vars` (`![3, 3]` vs
`![0, 1, 2]`) but **not injective**, completeness fails for the exact-one tuple
`![false, true, false]`. -/
theorem exists_not_injective_aux_counterexample_fin_four :
    let vars : Fin 3 → Fin 4 := ![0, 1, 2]
    let aux : Fin 2 → Fin 4 := ![3, 3]
    let x : Fin 3 → Bool := ![false, true, false]
    (∀ (j : Fin 2) (i : Fin 3), aux j ≠ vars i) ∧
      IsExactOne x ∧
      ¬ ∃ a' : Fin 4 → Bool,
        (∀ i : Fin 3, a' (vars i) = x i) ∧
        evalCNF (sinzExactOneClauses vars aux) a' = true := by
  refine ⟨fun j i ↦ by fin_cases j <;> fin_cases i <;> decide,
    ⟨1, rfl, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩, ?_⟩
  rintro ⟨a', hvars, heval⟩
  have hs0 := evalCNF_sinzExactOneClauses_aux_eq heval 0
  have hs1 := evalCNF_sinzExactOneClauses_aux_eq heval 1
  have hfun : (fun i : Fin 3 ↦ a' ((![0, 1, 2] : Fin 3 → Fin 4) i)) = ![false, true, false] :=
    funext hvars
  rw [hfun] at hs0 hs1
  have hc0 : sinzCounterBit (![false, true, false] : Fin 3 → Bool) 0 = false := by decide
  have hc1 : sinzCounterBit (![false, true, false] : Fin 3 → Bool) 1 = true := by decide
  rw [hc0] at hs0
  rw [hc1] at hs1
  change a' 3 = false at hs0
  change a' 3 = true at hs1
  rw [hs0] at hs1
  exact Bool.noConfusion hs1

/-- Hypothesis-sharpness witness on `Fin 3`: if `aux` is injective (`![1, 2]`) but **not disjoint**
from `vars` (`![0, 1, 2]`), completeness fails for the exact-one tuple `![false, true, false]`. -/
theorem exists_not_disjoint_aux_counterexample_fin_three :
    let vars : Fin 3 → Fin 3 := ![0, 1, 2]
    let aux : Fin 2 → Fin 3 := ![1, 2]
    let x : Fin 3 → Bool := ![false, true, false]
    Function.Injective aux ∧
      IsExactOne x ∧
      ¬ ∃ a' : Fin 3 → Bool,
        (∀ i : Fin 3, a' (vars i) = x i) ∧
        evalCNF (sinzExactOneClauses vars aux) a' = true := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    ⟨1, rfl, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩, ?_⟩
  rintro ⟨a', hvars, heval⟩
  have hs0 := evalCNF_sinzExactOneClauses_aux_eq heval 0
  have hfun : (fun i : Fin 3 ↦ a' ((![0, 1, 2] : Fin 3 → Fin 3) i)) = ![false, true, false] :=
    funext hvars
  rw [hfun] at hs0
  have hc0 : sinzCounterBit (![false, true, false] : Fin 3 → Bool) 0 = false := by decide
  rw [hc0] at hs0
  have hx1 : a' 1 = true := hvars 1
  change a' 1 = false at hs0
  rw [hx1] at hs0
  exact Bool.noConfusion hs0

end WitnessesAndSharpness

end BooleanFunction
