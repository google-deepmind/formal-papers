/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Logic.Arithmetic.NaturalDeduction
public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring

/-!
# Robinson Arithmetic `Q`, `Δ₀`-Completeness, and `Σ₁`-Completeness

This module defines the finite axiom system of Robinson arithmetic `Q` (`robinsonQ`) over
first-order arithmetic `{0, S, +, *, ≤}`, proves its soundness and consistency in the standard
model `ℕ`, establishes ground term evaluation and numeral comparison derivations in arbitrary
extensions `T ⊇ robinsonQ`, defines syntactic `Δ₀` (`IsDelta0`) and `Σ₁` (`IsSigma1`) formula
hierarchies, and proves full `Δ₀`-completeness (both positive and negative) and `Σ₁`-completeness
for every theory extending `robinsonQ`.

## Main definitions

- `PaperLib.Logic.Arithmetic.qSuccNeZero` through `PaperLib.Logic.Arithmetic.qDichotomy`:
  the ten closed axioms of Robinson arithmetic `Q` with order.
- `PaperLib.Logic.Arithmetic.robinsonQList`, `PaperLib.Logic.Arithmetic.robinsonQ`:
  Robinson arithmetic `Q` as a finite list and as a theory `Set ArithSentence`.
- `PaperLib.Logic.Arithmetic.IsDelta0`, `PaperLib.Logic.Arithmetic.IsSigma1`:
  syntactic `Δ₀` (bounded-quantifier) and `Σ₁` formula classes.

## Main results

- `PaperLib.Logic.Arithmetic.robinsonQ_trueInNat`,
  `PaperLib.Logic.Arithmetic.consistent_robinsonQ`: standard-model soundness and consistency of
  Robinson arithmetic `Q`.
- `PaperLib.Logic.Arithmetic.derivable_eval_term`,
  `PaperLib.Logic.Arithmetic.derivable_numeral_ne`,
  `PaperLib.Logic.Arithmetic.derivable_numeral_le`,
  `PaperLib.Logic.Arithmetic.derivable_numeral_not_le`,
  `PaperLib.Logic.Arithmetic.derivable_bAll_numeral`: numeral evaluation and bounded universal
  introduction in `T ⊇ robinsonQ`.
- `PaperLib.Logic.Arithmetic.delta0_complete`: `Δ₀`-completeness (positive and negative) for every
  theory `T ⊇ robinsonQ`.
- `PaperLib.Logic.Arithmetic.sigma1_complete`: `Σ₁`-completeness for every theory `T ⊇ robinsonQ`.

## References

- R. M. Robinson, "An essentially undecidable axiom system," in *Proceedings of the International
  Congress of Mathematicians (Cambridge, MA, 1950)*, Vol. 1, American Mathematical Society, 1952,
  pp. 729–730.
- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-22156-3.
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

Robinson arithmetic, Delta_0 completeness, Sigma_1 completeness, first-order arithmetic
-/

public section

namespace PaperLib.Logic.Arithmetic

/-! ### 1. Axioms and Soundness of Robinson Arithmetic `Q` -/

/-- (Q1) `∀ x, S(x) ≠ 0`. -/
@[expose]
def qSuccNeZero : ArithSentence :=
  .all ((ArithFormula.eq (.succ (.var 0)) .zero).neg)

/-- (Q2) `∀ x ∀ y, S(x) = S(y) → x = y`. -/
@[expose]
def qSuccInj : ArithSentence :=
  .all (.all ((ArithFormula.eq (.succ (.var 1)) (.succ (.var 0))).imp (.eq (.var 1) (.var 0))))

/-- (Q3) `∀ x, x = 0 ∨ ∃ y, x = S(y)`. -/
@[expose]
def qPred : ArithSentence :=
  .all ((ArithFormula.eq (.var 0) .zero).disj (.ex (.eq (.var 1) (.succ (.var 0)))))

/-- (Q4) `∀ x, x + 0 = x`. -/
@[expose]
def qAddZero : ArithSentence :=
  .all (.eq (.add (.var 0) .zero) (.var 0))

/-- (Q5) `∀ x ∀ y, x + S(y) = S(x + y)`. -/
@[expose]
def qAddSucc : ArithSentence :=
  .all (.all (.eq (.add (.var 1) (.succ (.var 0))) (.succ (.add (.var 1) (.var 0)))))

/-- (Q6) `∀ x, x * 0 = 0`. -/
@[expose]
def qMulZero : ArithSentence :=
  .all (.eq (.mul (.var 0) .zero) .zero)

/-- (Q7) `∀ x ∀ y, x * S(y) = (x * y) + x`. -/
@[expose]
def qMulSucc : ArithSentence :=
  .all (.all (.eq (.mul (.var 1) (.succ (.var 0)))
    (.add (.mul (.var 1) (.var 0)) (.var 1))))

/-- (Q8) `∀ x, x ≤ 0 ↔ x = 0`. -/
@[expose]
def qLeZero : ArithSentence :=
  .all ((ArithFormula.le (.var 0) .zero).iff (.eq (.var 0) .zero))

/-- (Q9) `∀ x ∀ y, x ≤ S(y) ↔ (x ≤ y ∨ x = S(y))`. -/
@[expose]
def qLeSucc : ArithSentence :=
  .all (.all ((ArithFormula.le (.var 1) (.succ (.var 0))).iff
    ((ArithFormula.le (.var 1) (.var 0)).disj (.eq (.var 1) (.succ (.var 0))))))

/-- (Q10) `∀ x ∀ y, x ≤ y ∨ S(y) ≤ x`. -/
@[expose]
def qDichotomy : ArithSentence :=
  .all (.all ((ArithFormula.le (.var 1) (.var 0)).disj (.le (.succ (.var 0)) (.var 1))))

/-- Finite list of axioms of Robinson arithmetic `Q`. -/
@[expose]
def robinsonQList : List ArithSentence :=
  [qSuccNeZero, qSuccInj, qPred, qAddZero, qAddSucc, qMulZero, qMulSucc,
   qLeZero, qLeSucc, qDichotomy]

/-- Robinson arithmetic `Q` as a set of first-order arithmetic sentences. -/
@[expose]
def robinsonQ : Set ArithSentence :=
  {φ | φ ∈ robinsonQList}

/-- Membership in `robinsonQList` coincides with membership in `robinsonQ`. -/
theorem mem_robinsonQList_iff_mem_robinsonQ {χ : ArithSentence} :
    χ ∈ robinsonQList ↔ χ ∈ robinsonQ := Iff.rfl

@[simp]
theorem qSuccNeZero_mem_robinsonQ : qSuccNeZero ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qSuccInj_mem_robinsonQ : qSuccInj ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qPred_mem_robinsonQ : qPred ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qAddZero_mem_robinsonQ : qAddZero ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qAddSucc_mem_robinsonQ : qAddSucc ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qMulZero_mem_robinsonQ : qMulZero ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qMulSucc_mem_robinsonQ : qMulSucc ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qLeZero_mem_robinsonQ : qLeZero ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qLeSucc_mem_robinsonQ : qLeSucc ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

@[simp]
theorem qDichotomy_mem_robinsonQ : qDichotomy ∈ robinsonQ := by
  simp [robinsonQ, robinsonQList]

private lemma fin_snoc_default1 {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

/-- Every model of `FirstOrder.Arithmetic.paMinusTheory` models the compiled Robinson
arithmetic axioms `robinsonQ`. -/
theorem models_toFirstOrder_robinsonQ (M : Type*)
    [_root_.FirstOrder.Language.arithmetic.Structure M]
    [M ⊨ _root_.FirstOrder.Arithmetic.paMinusTheory] :
    ∀ χ ∈ robinsonQ, M ⊨ χ.toFirstOrder := by
  let _ := _root_.FirstOrder.Arithmetic.commSemiringOfPaMinus M
  let _ := _root_.FirstOrder.Arithmetic.linearOrderOfPaMinus M
  let _ := _root_.FirstOrder.Arithmetic.compatibleArithmeticOfPaMinus M
  have _ := _root_.FirstOrder.Arithmetic.isStrictOrderedRingOfPaMinus M
  have _ := _root_.FirstOrder.Arithmetic.canonicallyOrderedAddOfPaMinus M
  have _ := _root_.FirstOrder.Arithmetic.succAddOrderOfPaMinus M
  intro χ hχ
  dsimp only [robinsonQ] at hχ
  simp only [robinsonQList, List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [qSuccNeZero, qSuccInj, qPred, qAddZero, qAddSucc, qMulZero, qMulSucc, qLeZero,
      qLeSucc, qDichotomy, ArithFormula.toFirstOrder_all, ArithFormula.toFirstOrder_neg,
      ArithFormula.toFirstOrder_imp, ArithFormula.toFirstOrder_disj, ArithFormula.toFirstOrder_ex,
      ArithFormula.toFirstOrder_eq, ArithFormula.toFirstOrder_le, ArithFormula.iff,
      ArithFormula.toFirstOrder_conj, ArithTerm.toFirstOrder_var, ArithTerm.toFirstOrder_zero,
      ArithTerm.toFirstOrder_succ, ArithTerm.toFirstOrder_add, ArithTerm.toFirstOrder_mul,
      _root_.FirstOrder.Language.Sentence.Realize, _root_.FirstOrder.Language.Formula.Realize,
      _root_.FirstOrder.Language.BoundedFormula.realize_all,
      _root_.FirstOrder.Language.BoundedFormula.realize_not,
      _root_.FirstOrder.Language.BoundedFormula.realize_imp,
      _root_.FirstOrder.Language.BoundedFormula.realize_sup,
      _root_.FirstOrder.Language.BoundedFormula.realize_inf,
      _root_.FirstOrder.Language.BoundedFormula.realize_ex,
      _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual,
      _root_.FirstOrder.Language.Term.realize_le, _root_.FirstOrder.Language.Term.realize_var,
      _root_.FirstOrder.Arithmetic.realize_zero, _root_.FirstOrder.Arithmetic.realize_one,
      _root_.FirstOrder.Arithmetic.realize_add, _root_.FirstOrder.Arithmetic.realize_mul,
      fin_snoc_default1, fin_snoc_single, Fin.rev, Sum.elim_inr]
  · exact fun x ↦ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'
  · exact fun _ _ ↦ add_right_cancel
  · intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · obtain ⟨y, hy⟩ := exists_add_of_le (by
        simpa only [zero_add] using Order.add_one_le_iff.mpr
          (lt_of_le_of_ne (zero_le : (0 : M) ≤ x) (Ne.symm hx)))
      exact Or.inr ⟨y, hy.trans (add_comm 1 y)⟩
  · exact add_zero
  · exact fun _ _ ↦ (add_assoc _ _ _).symm
  · exact mul_zero
  · exact fun x y ↦ by rw [mul_add, mul_one]
  · exact fun x ↦ ⟨fun h ↦ le_antisymm h zero_le, fun h ↦ h ▸ le_rfl⟩
  · exact fun x y ↦ ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun h' ↦ Or.inr h')
        (fun h' ↦ Or.inl (Order.lt_add_one_iff.mp h')),
      fun h ↦ h.elim (fun h' ↦ le_trans h' (le_add_of_nonneg_right zero_le_one))
        (fun h' ↦ h' ▸ le_rfl)⟩
  · exact fun x y ↦ (le_total x y).elim Or.inl fun h ↦ (eq_or_lt_of_le h).elim
      (fun h' ↦ Or.inl h'.symm.le) (fun h' ↦ Or.inr (Order.add_one_le_iff.mpr h'))

/-- Every axiom of Robinson arithmetic `Q` holds in the standard model `ℕ`. -/
theorem robinsonQ_trueInNat : ∀ χ ∈ robinsonQ, χ.TrueInNat := fun χ hχ ↦
  (ArithSentence.realize_toFirstOrder_iff_trueInNat χ).mp
    (models_toFirstOrder_robinsonQ ℕ χ hχ)

/-- Robinson arithmetic `Q` is consistent. -/
theorem consistent_robinsonQ : Consistent robinsonQ :=
  consistent_of_trueInNat robinsonQ_trueInNat

/-! ### 2. Numeral Evaluation, `Δ₀`-Completeness, and `Σ₁`-Completeness in `T ⊇ Q` -/

@[simp]
private lemma fin2_cases_one {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.cases a f (1 : Fin 2) = f 0 := rfl

/-- Instantiate a universally quantified closed axiom `∀ x, χ(x) ∈ T` at any term `t`. -/
theorem derivable_inst_all1 {T : Set ArithSentence} {χ : ArithFormula 1}
    (h : ArithFormula.all χ ∈ T) {n : ℕ} (Γ : List (ArithFormula n)) (t : ArithTerm n) :
    Derivable T Γ (χ.subst (fun _ ↦ t)) := by
  have hn : Derivable T Γ (ArithFormula.ofSentence (.all χ)) :=
    Derivable.ofSentence_provable (.ax h) Γ
  rw [ArithFormula.ofSentence_eq_subst, ArithFormula.subst_all] at hn
  have heq : (χ.subst (ArithTerm.liftSubst Fin.elim0)).subst0 t = χ.subst (fun _ ↦ t) := by
    rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
    congr 1; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [← heq]
  exact .allElim _ t hn

/-- Instantiate a doubly universally quantified closed axiom `∀ x ∀ y, χ(x, y) ∈ T` at `t₁, t₂`. -/
theorem derivable_inst_all2 {T : Set ArithSentence} {χ : ArithFormula 2}
    (h : ArithFormula.all (.all χ) ∈ T) {n : ℕ} (Γ : List (ArithFormula n))
    (t₁ t₂ : ArithTerm n) :
    Derivable T Γ (χ.subst (Fin.cases t₂ (fun _ ↦ t₁))) := by
  have h1 : Derivable T Γ ((ArithFormula.all χ).subst (fun _ ↦ t₁)) :=
    derivable_inst_all1 h Γ t₁
  rw [ArithFormula.subst_all] at h1
  have heq :
      (χ.subst (ArithTerm.liftSubst (fun _ ↦ t₁))).subst0 t₂ =
        χ.subst (Fin.cases t₂ (fun _ ↦ t₁)) := by
    rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
    congr 1; funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    refine Fin.cases ?_ (fun k ↦ Fin.elim0 k) j
    rw [ArithTerm.liftSubst_succ]
    simp
  rw [← heq]
  exact .allElim _ t₂ h1

/-- Instantiated `(Q1)` successor non-zero axiom in any `T ⊇ robinsonQ`. -/
theorem derivable_qSuccNeZero {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (t : ArithTerm n) :
    Derivable T Γ ((ArithFormula.eq (.succ t) .zero).neg) := by
  simpa [qSuccNeZero] using derivable_inst_all1 (hQ qSuccNeZero_mem_robinsonQ) Γ t

/-- Instantiated `(Q2)` successor injectivity axiom in any `T ⊇ robinsonQ`. -/
theorem derivable_qSuccInj {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (t₁ t₂ : ArithTerm n) :
    Derivable T Γ ((ArithFormula.eq (.succ t₁) (.succ t₂)).imp (.eq t₁ t₂)) := by
  simpa [qSuccInj] using derivable_inst_all2 (hQ qSuccInj_mem_robinsonQ) Γ t₁ t₂

/-- Instantiated `(Q8)` zero-order characterization axiom in any `T ⊇ robinsonQ`. -/
theorem derivable_qLeZero {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (t : ArithTerm n) :
    Derivable T Γ ((ArithFormula.le t .zero).iff (.eq t .zero)) := by
  simpa [qLeZero] using derivable_inst_all1 (hQ qLeZero_mem_robinsonQ) Γ t

/-- Instantiated `(Q9)` successor-order characterization axiom in any `T ⊇ robinsonQ`. -/
theorem derivable_qLeSucc {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (t₁ t₂ : ArithTerm n) :
    Derivable T Γ ((ArithFormula.le t₁ (.succ t₂)).iff
      ((ArithFormula.le t₁ t₂).disj (.eq t₁ (.succ t₂)))) := by
  simpa [qLeSucc] using derivable_inst_all2 (hQ qLeSucc_mem_robinsonQ) Γ t₁ t₂

/-- Instantiated `(Q10)` total-order dichotomy axiom in any `T ⊇ robinsonQ`. -/
theorem derivable_qDichotomy {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (t₁ t₂ : ArithTerm n) :
    Derivable T Γ ((ArithFormula.le t₁ t₂).disj (.le (.succ t₂) t₁)) := by
  simpa [qDichotomy] using derivable_inst_all2 (hQ qDichotomy_mem_robinsonQ) Γ t₁ t₂

/-- In any theory extending `robinsonQ`, `.numeral a + .numeral b = .numeral (a + b)` is derivable.
-/
theorem derivable_numeral_add {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (a b : ℕ) :
    Derivable T Γ (.eq (.add (.numeral a) (.numeral b)) (.numeral (a + b))) := by
  induction b with
  | zero =>
    simpa [qAddZero, ArithTerm.numeral_zero] using
      derivable_inst_all1 (hQ qAddZero_mem_robinsonQ) Γ (.numeral a)
  | succ b ih =>
    have hstep :
        Derivable T Γ (.eq (.add (.numeral a) (.succ (.numeral b)))
          (.succ (.add (.numeral a) (.numeral b)))) := by
      simpa [qAddSucc] using
        derivable_inst_all2 (hQ qAddSucc_mem_robinsonQ) Γ (.numeral a) (.numeral b)
    exact Derivable.eqTrans hstep (Derivable.eqCongrSucc ih)

/-- In any theory extending `robinsonQ`, `.numeral a * .numeral b = .numeral (a * b)` is derivable.
-/
theorem derivable_numeral_mul {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (a b : ℕ) :
    Derivable T Γ (.eq (.mul (.numeral a) (.numeral b)) (.numeral (a * b))) := by
  induction b with
  | zero =>
    simpa [qMulZero, ArithTerm.numeral_zero] using
      derivable_inst_all1 (hQ qMulZero_mem_robinsonQ) Γ (.numeral a)
  | succ b ih =>
    have hstep1 :
        Derivable T Γ (.eq (.mul (.numeral a) (.succ (.numeral b)))
          (.add (.mul (.numeral a) (.numeral b)) (.numeral a))) := by
      simpa [qMulSucc] using
        derivable_inst_all2 (hQ qMulSucc_mem_robinsonQ) Γ (.numeral a) (.numeral b)
    have hstep2 :
        Derivable T Γ (.eq (.add (.mul (.numeral a) (.numeral b)) (.numeral a))
          (.add (.numeral (a * b)) (.numeral a))) :=
      Derivable.eqCongrAdd ih (.eqRefl Γ (.numeral a))
    have hstep3 :
        Derivable T Γ (.eq (.add (.numeral (a * b)) (.numeral a)) (.numeral (a * b + a))) :=
      derivable_numeral_add hQ Γ (a * b) a
    rw [Nat.mul_succ]
    exact Derivable.eqTrans hstep1 (Derivable.eqTrans hstep2 hstep3)

/-- Every closed ground term reduces provably in `T ⊇ robinsonQ` to the numeral of its value. -/
theorem derivable_eval_term {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {m : ℕ} (env : Fin m → ℕ) (t : ArithTerm m)
    {n : ℕ} (Γ : List (ArithFormula n)) :
    Derivable T Γ (.eq ((t.substNumeral env).subst Fin.elim0) (.numeral (t.eval env))) := by
  induction t with
  | var i =>
    simp only [ArithTerm.substNumeral_var, ArithTerm.subst_numeral, ArithTerm.eval_var]
    exact .eqRefl Γ _
  | zero =>
    simp only [ArithTerm.substNumeral_zero_term, ArithTerm.subst_zero, ArithTerm.eval_zero,
      ArithTerm.numeral_zero]
    exact .eqRefl Γ _
  | succ t ih =>
    simp only [ArithTerm.substNumeral_succ, ArithTerm.subst_succ, ArithTerm.eval_succ,
      ArithTerm.numeral_succ]
    exact Derivable.eqCongrSucc ih
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [ArithTerm.substNumeral_add, ArithTerm.subst_add, ArithTerm.eval_add]
    exact Derivable.eqTrans (Derivable.eqCongrAdd ih₁ ih₂)
      (derivable_numeral_add hQ Γ (t₁.eval env) (t₂.eval env))
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [ArithTerm.substNumeral_mul, ArithTerm.subst_mul, ArithTerm.eval_mul]
    exact Derivable.eqTrans (Derivable.eqCongrMul ih₁ ih₂)
      (derivable_numeral_mul hQ Γ (t₁.eval env) (t₂.eval env))

/-- Distinct numerals are provably unequal in any theory extending `robinsonQ`. -/
theorem derivable_numeral_ne {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {a b : ℕ} (hab : a ≠ b) {n : ℕ} (Γ : List (ArithFormula n)) :
    Derivable T Γ ((ArithFormula.eq (.numeral a) (.numeral b)).neg) := by
  induction a generalizing b Γ with
  | zero =>
    rcases b with _ | b
    · exact (hab rfl).elim
    · have hs : Derivable T Γ ((ArithFormula.eq (.succ (.numeral b)) .zero).neg) :=
        derivable_qSuccNeZero hQ Γ (.numeral b)
      refine .impIntro ?_
      have heq : Derivable T ((ArithFormula.eq .zero (.succ (.numeral b))) :: Γ)
          (.eq (.succ (.numeral b)) .zero) :=
        Derivable.eqSymm (.hyp List.mem_cons_self)
      exact .impElim (.weakenCtx hs (fun _ hm ↦ List.mem_cons_of_mem _ hm)) heq
  | succ a ih =>
    rcases b with _ | b
    · exact derivable_qSuccNeZero hQ Γ (.numeral a)
    · have hinj := derivable_qSuccInj hQ Γ (.numeral a) (.numeral b)
      have hne' : Derivable T Γ ((ArithFormula.eq (.numeral a) (.numeral b)).neg) :=
        ih (fun h ↦ hab (congrArg Nat.succ h)) Γ
      refine .impIntro ?_
      have hab_eq : Derivable T
          ((ArithFormula.eq (.succ (.numeral a)) (.succ (.numeral b))) :: Γ)
          (.eq (.numeral a) (.numeral b)) :=
        .impElim (.weakenCtx hinj (fun _ hm ↦ List.mem_cons_of_mem _ hm))
          (.hyp List.mem_cons_self)
      exact .impElim (.weakenCtx hne' (fun _ hm ↦ List.mem_cons_of_mem _ hm)) hab_eq

/-- True numeral inequalities `a ≤ b` are derivable in any theory extending `robinsonQ`. -/
theorem derivable_numeral_le {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {a b : ℕ} (hab : a ≤ b) {n : ℕ} (Γ : List (ArithFormula n)) :
    Derivable T Γ (.le (.numeral a) (.numeral b)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    have hiff := derivable_qLeZero hQ Γ .zero
    exact .impElim (Derivable.iffElimRight hiff) (.eqRefl Γ .zero)
  | succ b ih =>
    have hiff := derivable_qLeSucc hQ Γ (.numeral a) (.numeral b)
    rcases Nat.of_le_succ hab with hle | rfl
    · exact .impElim (Derivable.iffElimRight hiff) (Derivable.disjIntroLeft (ih hle))
    · exact .impElim (Derivable.iffElimRight hiff)
        (Derivable.disjIntroRight (.eqRefl Γ (.succ (.numeral b))))

/-- False numeral inequalities `¬(a ≤ b)` are refutable in any theory extending `robinsonQ`. -/
theorem derivable_numeral_not_le {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {a b : ℕ} (hab : ¬a ≤ b) {n : ℕ} (Γ : List (ArithFormula n)) :
    Derivable T Γ ((ArithFormula.le (.numeral a) (.numeral b)).neg) := by
  induction b generalizing Γ with
  | zero =>
    have ha_ne : a ≠ 0 := fun h ↦ hab (h ▸ Nat.zero_le 0)
    have hiff := derivable_qLeZero hQ Γ (.numeral a)
    have hne : Derivable T Γ ((ArithFormula.eq (.numeral a) (.numeral 0)).neg) :=
      derivable_numeral_ne hQ ha_ne Γ
    refine .impIntro ?_
    have heq : Derivable T ((ArithFormula.le (.numeral a) .zero) :: Γ)
        (.eq (.numeral a) .zero) :=
      .impElim (.weakenCtx (Derivable.iffElimLeft hiff) (fun _ hm ↦ List.mem_cons_of_mem _ hm))
        (.hyp List.mem_cons_self)
    exact .impElim (.weakenCtx hne (fun _ hm ↦ List.mem_cons_of_mem _ hm)) heq
  | succ b ih =>
    have hiff := derivable_qLeSucc hQ Γ (.numeral a) (.numeral b)
    have hn1 : Derivable T Γ ((ArithFormula.le (.numeral a) (.numeral b)).neg) :=
      ih (fun h ↦ hab (Nat.le_succ_of_le h)) Γ
    have hn2 : Derivable T Γ ((ArithFormula.eq (.numeral a) (.numeral (b + 1))).neg) :=
      derivable_numeral_ne hQ (by omega) Γ
    refine .impIntro ?_
    let Γ' := (ArithFormula.le (.numeral a) (.succ (.numeral b))) :: Γ
    have hdisj : Derivable T Γ'
        ((ArithFormula.le (.numeral a) (.numeral b)).disj
          (.eq (.numeral a) (.succ (.numeral b)))) :=
      .impElim (.weakenCtx (Derivable.iffElimLeft hiff) (fun _ hm ↦ List.mem_cons_of_mem _ hm))
        (.hyp List.mem_cons_self)
    refine Derivable.disjElim hdisj ?_ ?_
    · exact .impElim
        (.weakenCtx hn1 (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (.hyp List.mem_cons_self)
    · exact .impElim
        (.weakenCtx hn2 (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (.hyp List.mem_cons_self)

/-- Bounded universal introduction over a numeral bound `b` in any theory `T ⊇ robinsonQ`. -/
theorem derivable_bAll_numeral {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (b : ℕ) (φ : ArithFormula (n + 1))
    (hcases : ∀ i ≤ b, Derivable T Γ (φ.subst0 (.numeral i))) :
    Derivable T Γ (ArithFormula.bAll (.numeral b) φ) := by
  induction b with
  | zero =>
    refine .allIntro (.impIntro ?_)
    let Δ : List (ArithFormula (n + 1)) :=
      (ArithFormula.le (.var 0) ((ArithTerm.numeral 0 : ArithTerm n).weaken)) ::
        Γ.map ArithFormula.weaken
    have hiff := derivable_qLeZero hQ Δ (.var 0)
    have hle0 : Derivable T Δ (.le (.var 0) .zero) := .hyp List.mem_cons_self
    have heq0 : Derivable T Δ (.eq .zero (.var 0)) :=
      Derivable.eqSymm (.impElim (Derivable.iffElimLeft hiff) hle0)
    have hφ0_base : Derivable T (Γ.map ArithFormula.weaken) (φ.subst0 (.numeral 0)).weaken :=
      .weakenVar (hcases 0 le_rfl)
    have hφ0 : Derivable T Δ (φ.subst0 (.numeral 0)).weaken :=
      .weakenCtx hφ0_base (fun _ hm ↦ List.mem_cons_of_mem _ hm)
    have hrew : (φ.subst0 (.numeral 0)).weaken =
        (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 .zero := by
      rw [ArithFormula.subst0_eq_subst, ArithFormula.weaken_eq_subst, ArithFormula.subst_comp,
        ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hrew2 : (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.var 0) = φ := by
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      have hid :
          (fun i : Fin (n + 1) ↦
            (ArithTerm.liftSubst
              (fun j : Fin n ↦ (ArithTerm.var j.succ : ArithTerm (n + 1))) i).subst
              (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hid, ArithFormula.subst_id]
    rw [← hrew2]
    exact .eqSubst _ .zero (.var 0) heq0 (hrew ▸ hφ0)
  | succ b ih =>
    have hih : Derivable T Γ (ArithFormula.bAll (.numeral b) φ) :=
      ih fun i hi ↦ hcases i (Nat.le_succ_of_le hi)
    refine .allIntro (.impIntro ?_)
    let Δ : List (ArithFormula (n + 1)) :=
      (ArithFormula.le (.var 0) ((ArithTerm.numeral (b + 1) : ArithTerm n).weaken)) ::
        Γ.map ArithFormula.weaken
    have hiff := derivable_qLeSucc hQ Δ (.var 0) (.numeral b)
    have hle_succ : Derivable T Δ (.le (.var 0) (.succ (.numeral b))) := by
      simpa [ArithTerm.numeral_succ] using
        (Derivable.hyp List.mem_cons_self :
          Derivable T Δ (.le (.var 0) ((ArithTerm.numeral (b + 1) : ArithTerm n).weaken)))
    have hdisj := Derivable.impElim (Derivable.iffElimLeft hiff) hle_succ
    refine Derivable.disjElim hdisj ?_ ?_
    · have hih_w : Derivable T (Γ.map ArithFormula.weaken)
          (ArithFormula.bAll (.numeral b) φ).weaken := .weakenVar hih
      have hih_Δ : Derivable T ((ArithFormula.le (.var 0) (.numeral b)) :: Δ)
          (ArithFormula.bAll (.numeral b) φ).weaken :=
        .weakenCtx hih_w (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      rw [ArithFormula.weaken_eq_subst, ArithFormula.bAll_eq_all_imp, ArithFormula.subst_all]
        at hih_Δ
      have helim := Derivable.allElim _ (.var 0) hih_Δ
      have hrew_imp :
          (((ArithFormula.le (.var 0) ((ArithTerm.numeral b : ArithTerm n).weaken)).imp φ).subst
            (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.var 0) =
          (ArithFormula.le (.var 0) (.numeral b)).imp φ := by
        rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
        have hid :
            (fun i : Fin (n + 1) ↦
              (ArithTerm.liftSubst
                (fun j : Fin n ↦ (ArithTerm.var j.succ : ArithTerm (n + 1))) i).subst
                (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hid, ArithFormula.subst_id]
        simp
      rw [hrew_imp] at helim
      exact .impElim helim (.hyp List.mem_cons_self)
    · have heq_symm : Derivable T ((ArithFormula.eq (.var 0) (.succ (.numeral b))) :: Δ)
          (.eq (.numeral (b + 1)) (.var 0)) :=
        Derivable.eqSymm (.hyp List.mem_cons_self)
      have hφ_b1 : Derivable T ((ArithFormula.eq (.var 0) (.succ (.numeral b))) :: Δ)
          (φ.subst0 (.numeral (b + 1))).weaken :=
        .weakenCtx (.weakenVar (hcases (b + 1) le_rfl))
          (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hrew : (φ.subst0 (.numeral (b + 1))).weaken =
          (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.numeral (b + 1)) := by
        rw [ArithFormula.subst0_eq_subst, ArithFormula.weaken_eq_subst, ArithFormula.subst_comp,
          ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
        congr 1; funext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simp
      have hrew2 : (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.var 0) = φ := by
        rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
        have hid :
            (fun i : Fin (n + 1) ↦
              (ArithTerm.liftSubst
                (fun j : Fin n ↦ (ArithTerm.var j.succ : ArithTerm (n + 1))) i).subst
                (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hid, ArithFormula.subst_id]
      rw [← hrew2]
      exact .eqSubst _ (.numeral (b + 1)) (.var 0) heq_symm (hrew ▸ hφ_b1)

/-- Syntactic `Δ₀` (bounded-quantifier) arithmetic formulas. Because `neg`, `disj`, `conj`, `iff`,
`lt`, and `bEx` are defined via `imp`, `bot`, `le`, and `bAll`, `IsDelta0` is closed under all
Boolean connectives and bounded quantifiers. -/
inductive IsDelta0 : ∀ {n : ℕ}, ArithFormula n → Prop
  | eq {n : ℕ} (t₁ t₂ : ArithTerm n) : IsDelta0 (.eq t₁ t₂)
  | le {n : ℕ} (t₁ t₂ : ArithTerm n) : IsDelta0 (.le t₁ t₂)
  | bot {n : ℕ} : IsDelta0 (n := n) .bot
  | imp {n : ℕ} {φ ψ : ArithFormula n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.imp φ ψ)
  | bAll {n : ℕ} (bound : ArithTerm n) {φ : ArithFormula (n + 1)} :
      IsDelta0 φ → IsDelta0 (.bAll bound φ)

namespace IsDelta0

/-- `Δ₀` formulas are closed under negation. -/
theorem neg {n : ℕ} {φ : ArithFormula n} (h : IsDelta0 φ) : IsDelta0 φ.neg :=
  .imp h .bot

/-- `Δ₀` formulas are closed under disjunction. -/
theorem disj {n : ℕ} {φ ψ : ArithFormula n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ.disj ψ) :=
  .imp h₁.neg h₂

/-- `Δ₀` formulas are closed under conjunction. -/
theorem conj {n : ℕ} {φ ψ : ArithFormula n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ.conj ψ) :=
  (IsDelta0.imp h₁ h₂.neg).neg

/-- `Δ₀` formulas are closed under bi-implication. -/
theorem iff {n : ℕ} {φ ψ : ArithFormula n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ.iff ψ) :=
  (h₁.imp h₂).conj (h₂.imp h₁)

/-- Strict inequality `lt t₁ t₂` is `Δ₀`. -/
theorem lt {n : ℕ} (t₁ t₂ : ArithTerm n) : IsDelta0 (.lt t₁ t₂) :=
  .le (.succ t₁) t₂

/-- `Δ₀` formulas are closed under bounded existential quantification. -/
theorem bEx {n : ℕ} (bound : ArithTerm n) {φ : ArithFormula (n + 1)} (h : IsDelta0 φ) :
    IsDelta0 (.bEx bound φ) :=
  (IsDelta0.bAll bound h.neg).neg

/-- `Δ₀` formulas are closed under simultaneous term substitution. -/
theorem subst {m n : ℕ} (σ : Fin m → ArithTerm n) {φ : ArithFormula m} (h : IsDelta0 φ) :
    IsDelta0 (φ.subst σ) := by
  induction h generalizing n with
  | eq t₁ t₂ => exact .eq _ _
  | le t₁ t₂ => exact .le _ _
  | bot => exact .bot
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ σ) (ih₂ σ)
  | bAll bound _ ih =>
    rw [ArithFormula.subst_bAll]
    exact .bAll (bound.subst σ) (ih (ArithTerm.liftSubst σ))

/-- `Δ₀` formulas are closed under variable weakening. -/
theorem weaken {n : ℕ} {φ : ArithFormula n} (h : IsDelta0 φ) : IsDelta0 φ.weaken :=
  h.subst (fun i ↦ .var i.succ)

end IsDelta0

/-- Compiling a bounded universal formula `ArithFormula.bAll` yields
`FirstOrder.Language.BoundedFormula.bdAllLe`. -/
@[simp]
theorem ArithFormula.toFirstOrder_bAll {n : ℕ} (bound : ArithTerm n)
    (φ : ArithFormula (n + 1)) :
    (ArithFormula.bAll bound φ).toFirstOrder =
      _root_.FirstOrder.Language.BoundedFormula.bdAllLe bound.toFirstOrder φ.toFirstOrder := by
  rw [ArithFormula.bAll_eq_all_imp, ArithFormula.toFirstOrder_all, ArithFormula.toFirstOrder_imp,
    ArithFormula.toFirstOrder_le, ArithTerm.toFirstOrder_var, Fin.rev_zero,
    ArithTerm.toFirstOrder_weaken]
  rfl

/-- Compiling a syntactic `IsDelta0` formula produces a canonical `IsOrderDelta0` formula in
`FirstOrder.Language.arithmetic`. -/
theorem IsDelta0.toFirstOrder {n : ℕ} {φ : ArithFormula n} (h : IsDelta0 φ) :
    φ.toFirstOrder.IsOrderDelta0 := by
  induction h with
  | eq t₁ t₂ => exact (_root_.FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isOrderDelta0
  | le t₁ t₂ => exact (_root_.FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isOrderDelta0
  | bot => exact .falsum
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | bAll bound _ ih =>
    rw [ArithFormula.toFirstOrder_bAll]
    exact .bdAllLe _ ih

private lemma substNumeral_term_zero {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) :
    (t.substNumeral env).subst Fin.elim0 = t.substNumeral env := by
  have h : (Fin.elim0 : Fin 0 → ArithTerm 0) = ArithTerm.var := funext fun i ↦ Fin.elim0 i
  rw [h, ArithTerm.subst_id]

/-- **`Δ₀`-Completeness of Robinson Arithmetic `Q`**: for every theory `T ⊇ robinsonQ`, every `Δ₀`
formula `φ`, and every assignment `env`, `ℕ ⊨ φ[env]` implies `T ⊢ φ[env̄]`, and `ℕ ⊭ φ[env]`
implies `T ⊢ ¬φ[env̄]`. -/
theorem delta0_complete {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} {φ : ArithFormula n} (hφ : IsDelta0 φ) (env : Fin n → ℕ) :
    (φ.Holds env → Provable T (φ.substNumeral env)) ∧
      (¬φ.Holds env → Provable T (φ.substNumeral env).neg) := by
  induction hφ with
  | eq t₁ t₂ =>
    have he₁ : Derivable T [] (.eq (t₁.substNumeral env) (.numeral (t₁.eval env))) := by
      simpa only [substNumeral_term_zero] using
        derivable_eval_term hQ env t₁ ([] : List ArithSentence)
    have he₂ : Derivable T [] (.eq (t₂.substNumeral env) (.numeral (t₂.eval env))) := by
      simpa only [substNumeral_term_zero] using
        derivable_eval_term hQ env t₂ ([] : List ArithSentence)
    constructor
    · intro h
      rw [ArithFormula.holds_eq] at h
      rw [provable_iff_derivable, ArithFormula.substNumeral_eq_subst, ArithFormula.subst_eq,
        ← ArithTerm.substNumeral_eq_subst, ← ArithTerm.substNumeral_eq_subst]
      rw [h] at he₁
      exact Derivable.eqTrans he₁ (Derivable.eqSymm he₂)
    · intro h
      rw [ArithFormula.holds_eq] at h
      have hne := derivable_numeral_ne hQ h ([] : List ArithSentence)
      refine .impIntro ?_
      have heq_hyp : Derivable T [ArithFormula.eq (t₁.substNumeral env) (t₂.substNumeral env)]
          (.eq (t₁.substNumeral env) (t₂.substNumeral env)) := .hyp List.mem_cons_self
      have h12 : Derivable T [ArithFormula.eq (t₁.substNumeral env) (t₂.substNumeral env)]
          (.eq (.numeral (t₁.eval env)) (.numeral (t₂.eval env))) :=
        Derivable.eqTrans
          (Derivable.eqSymm (.weakenCtx he₁ (fun _ hm ↦ nomatch hm)))
          (Derivable.eqTrans heq_hyp (.weakenCtx he₂ (fun _ hm ↦ nomatch hm)))
      exact .impElim (.weakenCtx hne (fun _ hm ↦ nomatch hm)) h12
  | le t₁ t₂ =>
    have he₁ : Derivable T [] (.eq (t₁.substNumeral env) (.numeral (t₁.eval env))) := by
      simpa only [substNumeral_term_zero] using
        derivable_eval_term hQ env t₁ ([] : List ArithSentence)
    have he₂ : Derivable T [] (.eq (t₂.substNumeral env) (.numeral (t₂.eval env))) := by
      simpa only [substNumeral_term_zero] using
        derivable_eval_term hQ env t₂ ([] : List ArithSentence)
    constructor
    · intro h
      rw [ArithFormula.holds_le] at h
      rw [provable_iff_derivable, ArithFormula.substNumeral_eq_subst, ArithFormula.subst_le,
        ← ArithTerm.substNumeral_eq_subst, ← ArithTerm.substNumeral_eq_subst]
      exact Derivable.leCongr (Derivable.eqSymm he₁) (Derivable.eqSymm he₂)
        (derivable_numeral_le hQ h [])
    · intro h
      rw [ArithFormula.holds_le] at h
      have hnle := derivable_numeral_not_le hQ h ([] : List ArithSentence)
      refine .impIntro ?_
      have hle_num : Derivable T [ArithFormula.le (t₁.substNumeral env) (t₂.substNumeral env)]
          (.le (.numeral (t₁.eval env)) (.numeral (t₂.eval env))) :=
        Derivable.leCongr
          (.weakenCtx he₁ (fun _ hm ↦ nomatch hm))
          (.weakenCtx he₂ (fun _ hm ↦ nomatch hm))
          (.hyp List.mem_cons_self)
      exact .impElim (.weakenCtx hnle (fun _ hm ↦ nomatch hm)) hle_num
  | bot =>
    refine ⟨fun h ↦ False.elim h, fun _ ↦ .impIntro (.hyp List.mem_cons_self)⟩
  | @imp m φ₁ φ₂ _ _ ih₁ ih₂ =>
    constructor
    · intro himp
      by_cases h1 : φ₁.Holds env
      · have hp2 := (ih₂ env).1 (himp h1)
        exact .impIntro (.weakenCtx hp2 (fun _ hm ↦ nomatch hm))
      · have hn1 := (ih₁ env).2 h1
        exact .impIntro (.botElim (φ₂.substNumeral env) (.impElim
          (.weakenCtx hn1 (fun _ hm ↦ nomatch hm)) (.hyp List.mem_cons_self)))
    · intro hnimp
      simp only [ArithFormula.holds_imp, Classical.not_imp] at hnimp
      have hp1 := (ih₁ env).1 hnimp.1
      have hn2 := (ih₂ env).2 hnimp.2
      exact .impIntro (.impElim (.weakenCtx hn2 (fun _ hm ↦ nomatch hm))
        (.impElim (.hyp List.mem_cons_self) (.weakenCtx hp1 (fun _ hm ↦ nomatch hm))))
  | @bAll m bound ψ _ ih =>
    have heB : Derivable T [] (.eq (bound.substNumeral env) (.numeral (bound.eval env))) := by
      simpa only [substNumeral_term_zero] using
        derivable_eval_term hQ env bound ([] : List ArithSentence)
    let ψ' : ArithFormula 1 := ψ.subst (ArithTerm.liftSubst (fun i ↦ .numeral (env i)))
    have hrew_bAll :
        (ArithFormula.bAll bound ψ).substNumeral env =
          ArithFormula.bAll (bound.substNumeral env) ψ' := by
      rw [ArithFormula.substNumeral_eq_subst, ArithFormula.subst_bAll,
        ← ArithTerm.substNumeral_eq_subst]
    have hψ'_inst : ∀ i : ℕ, ψ'.subst0 (.numeral i) = ψ.substNumeral (Fin.cases i env) := by
      intro i
      dsimp only [ψ']
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp, ArithFormula.substNumeral_eq_subst]
      congr 1; funext j
      refine Fin.cases rfl (fun k ↦ ?_) j
      simp
    constructor
    · intro h
      rw [ArithFormula.holds_bAll] at h
      rw [provable_iff_derivable, hrew_bAll]
      have hnum : Derivable T [] (ArithFormula.bAll (.numeral (bound.eval env)) ψ') := by
        refine derivable_bAll_numeral hQ [] (bound.eval env) ψ' fun i hi ↦ ?_
        rw [hψ'_inst i]
        exact (ih (Fin.cases i env)).1 (h i hi)
      let χ : ArithFormula 1 :=
        ArithFormula.bAll (.var 0) (ψ'.subst (ArithTerm.liftSubst Fin.elim0))
      have hχ1 : χ.subst0 (.numeral (bound.eval env)) =
          ArithFormula.bAll (.numeral (bound.eval env)) ψ' := by
        simp only [χ, ArithFormula.subst0_eq_subst, ArithFormula.subst_bAll, ArithTerm.subst_var,
          Fin.cases_zero, ArithFormula.subst_comp]
        congr 1
        have hid :
            (fun i : Fin 1 ↦
              (ArithTerm.liftSubst (Fin.elim0 : Fin 0 → ArithTerm 1) i).subst
                (ArithTerm.liftSubst (Fin.cases (.numeral (bound.eval env)) ArithTerm.var))) =
            ArithTerm.var := by
          funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
        rw [hid, ArithFormula.subst_id]
      have hχ2 : χ.subst0 (bound.substNumeral env) =
          ArithFormula.bAll (bound.substNumeral env) ψ' := by
        simp only [χ, ArithFormula.subst0_eq_subst, ArithFormula.subst_bAll, ArithTerm.subst_var,
          Fin.cases_zero, ArithFormula.subst_comp]
        congr 1
        have hid :
            (fun i : Fin 1 ↦
              (ArithTerm.liftSubst (Fin.elim0 : Fin 0 → ArithTerm 1) i).subst
                (ArithTerm.liftSubst (Fin.cases (bound.substNumeral env) ArithTerm.var))) =
            ArithTerm.var := by
          funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
        rw [hid, ArithFormula.subst_id]
      rw [← hχ2]
      exact .eqSubst χ (.numeral (bound.eval env)) (bound.substNumeral env)
        (Derivable.eqSymm heB) (hχ1 ▸ hnum)
    · intro hnot
      rw [ArithFormula.holds_bAll, Classical.not_forall] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      rw [Classical.not_imp] at hi₀
      obtain ⟨hle₀, hnψ₀⟩ := hi₀
      have hn₀ : Provable T (ψ'.subst0 (.numeral i₀)).neg := by
        rw [hψ'_inst i₀]
        exact (ih (Fin.cases i₀ env)).2 hnψ₀
      have hle_t : Derivable T [] (.le (.numeral i₀) (bound.substNumeral env)) :=
        Derivable.leCongr (.eqRefl [] (.numeral i₀)) (Derivable.eqSymm heB)
          (derivable_numeral_le hQ hle₀ [])
      rw [provable_iff_derivable, hrew_bAll]
      refine .impIntro ?_
      have hall_hyp : Derivable T [ArithFormula.bAll (bound.substNumeral env) ψ']
          (ArithFormula.bAll (bound.substNumeral env) ψ') := .hyp List.mem_cons_self
      have helim := Derivable.allElim _ (.numeral i₀) hall_hyp
      have hrew_inst :
          ((ArithFormula.le (.var 0) (bound.substNumeral env).weaken).imp ψ').subst0
            (.numeral i₀) =
          (ArithFormula.le (.numeral i₀) (bound.substNumeral env)).imp
            (ψ'.subst0 (.numeral i₀)) := by
        simp [ArithFormula.subst0_eq_subst]
      rw [hrew_inst] at helim
      have hψ₀ := Derivable.impElim helim (.weakenCtx hle_t (fun _ hm ↦ nomatch hm))
      exact .impElim (.weakenCtx hn₀ (fun _ hm ↦ nomatch hm)) hψ₀

/-- Syntactic `Σ₁` arithmetic formulas (generated from `Δ₀` formulas by `∧`, `∨`, and `∃`). -/
inductive IsSigma1 : ∀ {n : ℕ}, ArithFormula n → Prop
  | of_delta0 {n : ℕ} {φ : ArithFormula n} : IsDelta0 φ → IsSigma1 φ
  | conj {n : ℕ} {φ ψ : ArithFormula n} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ.conj ψ)
  | disj {n : ℕ} {φ ψ : ArithFormula n} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ.disj ψ)
  | ex {n : ℕ} {φ : ArithFormula (n + 1)} : IsSigma1 φ → IsSigma1 φ.ex

namespace IsSigma1

/-- `Σ₁` formulas are closed under simultaneous term substitution. -/
theorem subst {m n : ℕ} (σ : Fin m → ArithTerm n) {φ : ArithFormula m} (h : IsSigma1 φ) :
    IsSigma1 (φ.subst σ) := by
  induction h generalizing n with
  | of_delta0 hd => exact .of_delta0 (hd.subst σ)
  | @conj k φ₁ φ₂ _ _ ih₁ ih₂ =>
    change IsSigma1 ((φ₁.subst σ).conj (φ₂.subst σ))
    exact .conj (ih₁ σ) (ih₂ σ)
  | @disj k φ₁ φ₂ _ _ ih₁ ih₂ =>
    change IsSigma1 ((φ₁.subst σ).disj (φ₂.subst σ))
    exact .disj (ih₁ σ) (ih₂ σ)
  | @ex k ψ _ ih =>
    change IsSigma1 (ψ.subst (ArithTerm.liftSubst σ)).ex
    exact .ex (ih (ArithTerm.liftSubst σ))

/-- `Σ₁` formulas are closed under variable weakening. -/
theorem weaken {n : ℕ} {φ : ArithFormula n} (h : IsSigma1 φ) : IsSigma1 φ.weaken :=
  h.subst (fun i ↦ .var i.succ)

end IsSigma1

/-- Compiling a syntactic `IsSigma1` formula produces a canonical `IsOrderSigma1` formula in
`FirstOrder.Language.arithmetic`. -/
theorem IsSigma1.toFirstOrder {n : ℕ} {φ : ArithFormula n} (h : IsSigma1 φ) :
    φ.toFirstOrder.IsOrderSigma1 := by
  induction h with
  | of_delta0 hd => exact .of_isOrderDelta0 hd.toFirstOrder
  | conj _ _ ih₁ ih₂ => rw [ArithFormula.toFirstOrder_conj]; exact .inf ih₁ ih₂
  | disj _ _ ih₁ ih₂ => rw [ArithFormula.toFirstOrder_disj]; exact .sup ih₁ ih₂
  | ex _ ih => rw [ArithFormula.toFirstOrder_ex]; exact .ex ih

/-- **`Σ₁`-Completeness of Robinson Arithmetic `Q`**: every true `Σ₁` formula is provable in every
theory `T ⊇ robinsonQ`. -/
theorem sigma1_complete {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} {φ : ArithFormula n} (hφ : IsSigma1 φ) (env : Fin n → ℕ)
    (h : φ.Holds env) : Provable T (φ.substNumeral env) := by
  induction hφ with
  | of_delta0 hd => exact (delta0_complete hQ hd env).1 h
  | conj _ _ ih₁ ih₂ =>
    rw [ArithFormula.holds_conj] at h
    exact Derivable.conjIntro (ih₁ env h.1) (ih₂ env h.2)
  | disj _ _ ih₁ ih₂ =>
    rw [ArithFormula.holds_disj] at h
    rcases h with h₁ | h₂
    · exact Derivable.disjIntroLeft (ih₁ env h₁)
    · exact Derivable.disjIntroRight (ih₂ env h₂)
  | @ex m ψ _ ih =>
    rw [ArithFormula.holds_ex] at h
    obtain ⟨w, hw⟩ := h
    have hprov : Provable T (ψ.substNumeral (Fin.cases w env)) := ih (Fin.cases w env) hw
    let ψ' : ArithFormula 1 := ψ.subst (ArithTerm.liftSubst (fun i ↦ .numeral (env i)))
    have hex_eq : ψ.ex.substNumeral env = ψ'.ex := by
      rw [ArithFormula.substNumeral_eq_subst, ArithFormula.subst_ex]
    have hinst_eq : ψ'.subst0 (.numeral w) = ψ.substNumeral (Fin.cases w env) := by
      dsimp only [ψ']
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp, ArithFormula.substNumeral_eq_subst]
      congr 1; funext j
      refine Fin.cases rfl (fun k ↦ ?_) j
      simp
    rw [provable_iff_derivable, hex_eq]
    exact Derivable.exIntro ψ' (.numeral w) (hinst_eq ▸ hprov)

end PaperLib.Logic.Arithmetic
