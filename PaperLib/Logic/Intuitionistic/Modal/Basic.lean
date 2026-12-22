module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Bits

/-!
# Intuitionistic Modal Syntax, Positivity, Substitution, and Binary Length Bounds

Foundational syntactic infrastructure for propositional intuitionistic modal logic over an
arbitrary universe-polymorphic propositional variable carrier `P : Type u`:
- Primitive inductive syntax `IntModalFormula P` (`var`, `bot`, `and`, `or`, `imp`, `dia`, `box`)
  with derived connectives (`top`, `neg`, `biimp`), decidable equality, and nontriviality.
- Positivity predicate `IntModalFormula.IsPositive` (absence of `bot` occurrences) with a
  computable decision procedure (`instDecidablePredIsPositive`), finite conjunctions and
  disjunctions (`conjList`, `disjList`), and iterated/bounded modal prefixes (`diaIter`, `boxIter`,
  `diaLe`, `boxLe`).
- Modal nesting depth (`modalDepth`), occurring variable lists, sets, and finsets (`varList`,
  `varSet`, `vars`), and the reflexive-transitive subformula relation (`ImmediateSubformula`,
  `IsSubformula`) with monotonicity of depth, variable sets, and positivity.
- Functorial variable renaming (`map`, `mapEquiv`), monadic simultaneous substitution (`bind`),
  single-variable substitution (`subst`), and positive falsum replacement (`substBot`).
- Structural AST size (`astSize`), binary-encoded variable symbol length (`symbolLength`), and
  substitution and falsum-replacement length bounds (`symbolLength_bind_le`,
  `symbolLength_substBot_le`).

## Main definitions

- `PaperLib.IntuitionisticModal.IntModalFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.top`,
  `PaperLib.IntuitionisticModal.IntModalFormula.neg`,
  `PaperLib.IntuitionisticModal.IntModalFormula.biimp`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsPositive`,
  `PaperLib.IntuitionisticModal.IntModalFormula.instDecidablePredIsPositive`.
- `PaperLib.IntuitionisticModal.IntModalFormula.conjList`,
  `PaperLib.IntuitionisticModal.IntModalFormula.disjList`,
  `PaperLib.IntuitionisticModal.IntModalFormula.diaIter`,
  `PaperLib.IntuitionisticModal.IntModalFormula.boxIter`,
  `PaperLib.IntuitionisticModal.IntModalFormula.diaLe`,
  `PaperLib.IntuitionisticModal.IntModalFormula.boxLe`.
- `PaperLib.IntuitionisticModal.IntModalFormula.modalDepth`,
  `PaperLib.IntuitionisticModal.IntModalFormula.varList`,
  `PaperLib.IntuitionisticModal.IntModalFormula.varSet`,
  `PaperLib.IntuitionisticModal.IntModalFormula.vars`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ImmediateSubformula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsSubformula`.
- `PaperLib.IntuitionisticModal.IntModalFormula.map`,
  `PaperLib.IntuitionisticModal.IntModalFormula.mapEquiv`,
  `PaperLib.IntuitionisticModal.IntModalFormula.bind`,
  `PaperLib.IntuitionisticModal.IntModalFormula.subst`,
  `PaperLib.IntuitionisticModal.IntModalFormula.substBot`.
- `PaperLib.IntuitionisticModal.IntModalFormula.astSize`,
  `PaperLib.IntuitionisticModal.IntModalFormula.symbolLength`.

## Main results

- `PaperLib.IntuitionisticModal.IntModalFormula.bot_ne_top`,
  `PaperLib.IntuitionisticModal.IntModalFormula.isPositive_conjList`,
  `PaperLib.IntuitionisticModal.IntModalFormula.isPositive_disjList`,
  `PaperLib.IntuitionisticModal.IntModalFormula.mem_varList_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.mem_vars_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsSubformula.isPositive`.
- `PaperLib.IntuitionisticModal.IntModalFormula.symbolLength_pos`,
  `PaperLib.IntuitionisticModal.IntModalFormula.two_le_symbolLength_var`,
  `PaperLib.IntuitionisticModal.IntModalFormula.symbolLength_bind_le`,
  `PaperLib.IntuitionisticModal.IntModalFormula.symbolLength_substBot_le`.
- Non-vacuity witnesses: `PaperLib.IntuitionisticModal.IntModalFormula.exists_isPositive`,
  `PaperLib.IntuitionisticModal.IntModalFormula.exists_not_isPositive`,
  `PaperLib.IntuitionisticModal.IntModalFormula.exists_isSubformula_ne`.

## References

- H. Ono, *On Some Intuitionistic Modal Logics*, Publ. RIMS **13** (1977), 687–722,
  `doi:10.2977/prims/1195189604`.
- J. M. Font, *Modality and possibility in some intuitionistic modal logics*, Notre Dame J. Formal
  Logic **27** (1986), 533–546, `doi:10.1305/ndjfl/1093636766`.
- D. Wijesekera, *Constructive modal logics I*, Ann. Pure Appl. Logic **50** (1990), 271–301,
  `doi:10.1016/0168-0072(90)90059-b`.
- F. Wolter and M. Zakharyaschev, *Intuitionistic Modal Logic*, in *Logic at Work*, Springer, 1999,
  pp. 227–238, `doi:10.1007/978-94-017-2109-7_17`.
* Gisèle Fischer Servi, *Semantics for a class of intuitionistic modal logics*, Studia Logica
  36, 141–152 (1977).
* Gordon Plotkin and Colin Stirling, *A framework for intuitionistic modal logics*, TARK 1986,
  399–406.
* Alex K. Simpson, *The Proof Theory and Semantics of Intuitionistic Modal Logic*, PhD thesis,
  University of Edinburgh (1994).
* Rajeev Goré and Ian Shillito, *Bi-intuitionistic logics: a new instance of an old problem*,
  Advances in Modal Logic 13, 269–288 (2020).
* Ian Shillito and Andrea Corradini, *Completeness and Correspondence for Intuitionistic Modal
  Logics in Rocq*, LICS 2025, doi:10.1109/LICS65433.2025.00059 (arXiv:2408.00262; prior Rocq
  mechanization: https://github.com/ianshil/CK).
* M. Rybakov, D. Shkatov, *On algorithmic expressivity of finite-variable fragments of
  intuitionistic modal logics*, arXiv:2306.15202 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.IntuitionisticModal

universe u v w

/-! ### Intuitionistic Modal Syntax, Derived Connectives, and Positivity -/

/-- Intuitionistic modal propositional formulas over `P : Type u` (`var`, `bot`, `and`, `or`,
`imp`, `dia`, `box`). -/
inductive IntModalFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : IntModalFormula P
  /-- Syntactic falsum constant `⊥`. -/
  | bot : IntModalFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Binary intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Unary modal possibility `◇φ`. -/
  | dia (φ : IntModalFormula P) : IntModalFormula P
  /-- Unary modal necessity `□φ`. -/
  | box (φ : IntModalFormula P) : IntModalFormula P
  deriving DecidableEq

namespace IntModalFormula
section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
@[expose] def top : IntModalFormula P := imp bot bot
@[grind =] lemma top_def : (top : IntModalFormula P) = imp bot bot := rfl
/-- Syntactic intuitionistic negation `¬ φ := φ → ⊥`. -/
@[expose] def neg (φ : IntModalFormula P) : IntModalFormula P := imp φ bot
@[grind =] lemma neg_def (φ : IntModalFormula P) : φ.neg = imp φ bot := rfl
@[simp, grind =] lemma neg_inj {φ ψ : IntModalFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
/-- Syntactic intuitionistic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def biimp (φ ψ : IntModalFormula P) : IntModalFormula P := and (imp φ ψ) (imp ψ φ)
@[grind =] lemma biimp_def (φ ψ : IntModalFormula P) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl
/-- `IntModalFormula P` is inhabited by falsum `IntModalFormula.bot`. -/
instance instInhabited : Inhabited (IntModalFormula P) := ⟨bot⟩
/-- Falsum `bot` and verum `top` are syntactically distinct formulas. -/
theorem bot_ne_top : (bot : IntModalFormula P) ≠ top := nofun
/-- Every formula carrier `IntModalFormula P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (IntModalFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Positivity predicate `IsPositive φ`: holds iff `φ` contains no occurrences of `bot`. -/
@[expose] def IsPositive : IntModalFormula P → Prop
  | var _ => True | bot => False
  | and φ ψ | or φ ψ | imp φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | dia φ | box φ => φ.IsPositive
lemma isPositive_def (φ : IntModalFormula P) :
    φ.IsPositive = match φ with
      | var _ => True | bot => False
      | and a b | or a b | imp a b => a.IsPositive ∧ b.IsPositive
      | dia a | box a => a.IsPositive := by cases φ <;> rfl
@[simp, grind =] lemma isPositive_var (p : P) : (var p).IsPositive ↔ True := Iff.rfl
@[simp, grind =] lemma isPositive_bot : (bot : IntModalFormula P).IsPositive ↔ False := Iff.rfl
/-- Syntactic falsum `bot` fails `IntModalFormula.IsPositive`. -/
theorem not_isPositive_bot : ¬ (bot : IntModalFormula P).IsPositive := id
@[simp, grind =] lemma isPositive_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl
@[simp, grind =] lemma isPositive_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl
@[simp, grind =] lemma isPositive_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl
@[simp, grind =] lemma isPositive_dia (φ : IntModalFormula P) :
    φ.dia.IsPositive ↔ φ.IsPositive := Iff.rfl
@[simp, grind =] lemma isPositive_box (φ : IntModalFormula P) :
    φ.box.IsPositive ↔ φ.IsPositive := Iff.rfl
@[simp, grind =] lemma isPositive_top : (top : IntModalFormula P).IsPositive ↔ False := by
  simp [top_def]
@[simp, grind =] lemma isPositive_neg (φ : IntModalFormula P) : φ.neg.IsPositive ↔ False := by
  simp [neg_def]
@[simp, grind =] lemma isPositive_biimp (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := by
  simp [biimp_def, and_comm]
/-- Computable decision procedure for `IntModalFormula.IsPositive`. -/
instance instDecidablePredIsPositive :
    DecidablePred (IsPositive : IntModalFormula P → Prop)
  | var _ => isTrue trivial
  | bot => isFalse id
  | and φ ψ | or φ ψ | imp φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsPositive φ) (instDecidablePredIsPositive ψ)
  | dia φ | box φ => instDecidablePredIsPositive φ
/-- When the variable carrier `P` is empty, no formula is positive. -/
theorem not_isPositive_of_isEmpty [IsEmpty P] (φ : IntModalFormula P) : ¬ φ.IsPositive := by
  induction φ with
  | var p => exact IsEmpty.elim ‹_› p
  | bot => exact not_isPositive_bot
  | and _ _ ih _ | or _ _ ih _ | imp _ _ ih _ => exact fun h ↦ ih h.1
  | dia _ ih | box _ ih => exact ih
/-- Non-vacuity witness: over any nonempty variable carrier, there exists a positive formula. -/
theorem exists_isPositive [Nonempty P] : ∃ φ : IntModalFormula P, φ.IsPositive :=
  Nonempty.elim ‹Nonempty P› fun p ↦ ⟨var p, trivial⟩
/-- Non-tautology witness: over every variable carrier, `bot` is not positive. -/
theorem exists_not_isPositive : ∃ φ : IntModalFormula P, ¬ φ.IsPositive := ⟨bot, not_isPositive_bot⟩

/-! ### Finite Conjunctions, Finite Disjunctions, and Bounded Modal Iterations -/

/-- Finite list conjunction `⋀ l`: defaults to `top` on `[]`, returns `φ` on `[φ]` (avoiding
spurious `bot` occurrences from `top := imp bot bot`), and folds `and` on longer lists. -/
@[expose] def conjList : List (IntModalFormula P) → IntModalFormula P
  | [] => top | [φ] => φ | φ :: ψ :: l => and φ (conjList (ψ :: l))
lemma conjList_def (l : List (IntModalFormula P)) :
    conjList l = match l with
      | [] => top | [φ] => φ | φ :: ψ :: tl => and φ (conjList (ψ :: tl)) := by
  cases l with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp, grind =] lemma conjList_nil : conjList ([] : List (IntModalFormula P)) = top := rfl
@[simp, grind =] lemma conjList_singleton (φ : IntModalFormula P) : conjList [φ] = φ := rfl
@[simp, grind =] lemma conjList_cons_cons (φ ψ : IntModalFormula P)
    (l : List (IntModalFormula P)) : conjList (φ :: ψ :: l) = and φ (conjList (ψ :: l)) := rfl
@[simp, grind =] lemma conjList_cons_of_ne_nil (φ : IntModalFormula P)
    {l : List (IntModalFormula P)} (hl : l ≠ []) : conjList (φ :: l) = and φ (conjList l) := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
@[grind =] theorem isPositive_conjList_iff {l : List (IntModalFormula P)} :
    (conjList l).IsPositive ↔ l ≠ [] ∧ ∀ φ ∈ l, φ.IsPositive := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest =>
      simp only [conjList_cons_cons, isPositive_and, ih, ne_eq, reduceCtorEq, not_false_eq_true,
        List.mem_cons, forall_eq_or_imp, true_and]
/-- Nonempty list conjunctions of positive formulas are positive. -/
theorem isPositive_conjList {l : List (IntModalFormula P)} (hl : l ≠ [])
    (hpos : ∀ φ ∈ l, φ.IsPositive) : (conjList l).IsPositive :=
  isPositive_conjList_iff.mpr ⟨hl, hpos⟩

/-- Finite list disjunction `⋁ l`: defaults to `bot` on `[]`, returns `φ` on `[φ]` (avoiding
spurious `bot` occurrences), and folds `or` on longer lists. -/
@[expose] def disjList : List (IntModalFormula P) → IntModalFormula P
  | [] => bot | [φ] => φ | φ :: ψ :: l => or φ (disjList (ψ :: l))
lemma disjList_def (l : List (IntModalFormula P)) :
    disjList l = match l with
      | [] => bot | [φ] => φ | φ :: ψ :: tl => or φ (disjList (ψ :: tl)) := by
  cases l with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp, grind =] lemma disjList_nil : disjList ([] : List (IntModalFormula P)) = bot := rfl
@[simp, grind =] lemma disjList_singleton (φ : IntModalFormula P) : disjList [φ] = φ := rfl
@[simp, grind =] lemma disjList_cons_cons (φ ψ : IntModalFormula P)
    (l : List (IntModalFormula P)) : disjList (φ :: ψ :: l) = or φ (disjList (ψ :: l)) := rfl
@[simp, grind =] lemma disjList_cons_of_ne_nil (φ : IntModalFormula P)
    {l : List (IntModalFormula P)} (hl : l ≠ []) : disjList (φ :: l) = or φ (disjList l) := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
@[grind =] theorem isPositive_disjList_iff {l : List (IntModalFormula P)} :
    (disjList l).IsPositive ↔ l ≠ [] ∧ ∀ φ ∈ l, φ.IsPositive := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest =>
      simp only [disjList_cons_cons, isPositive_or, ih, ne_eq, reduceCtorEq, not_false_eq_true,
        List.mem_cons, forall_eq_or_imp, true_and]
/-- Nonempty list disjunctions of positive formulas are positive. -/
theorem isPositive_disjList {l : List (IntModalFormula P)} (hl : l ≠ [])
    (hpos : ∀ φ ∈ l, φ.IsPositive) : (disjList l).IsPositive :=
  isPositive_disjList_iff.mpr ⟨hl, hpos⟩

/-- `n`-fold iterated possibility `◇^n φ`. -/
@[expose] def diaIter : ℕ → IntModalFormula P → IntModalFormula P
  | 0, φ => φ | n + 1, φ => dia (diaIter n φ)
lemma diaIter_def (n : ℕ) (φ : IntModalFormula P) :
    diaIter n φ = (dia : IntModalFormula P → IntModalFormula P)^[n] φ := by
  induction n <;> simp [diaIter, Function.iterate_succ_apply', *]
@[simp, grind =] lemma diaIter_zero (φ : IntModalFormula P) : diaIter 0 φ = φ := rfl
@[simp, grind =] lemma diaIter_succ (n : ℕ) (φ : IntModalFormula P) :
    diaIter (n + 1) φ = dia (diaIter n φ) := rfl
lemma diaIter_succ_apply (n : ℕ) (φ : IntModalFormula P) :
    diaIter (n + 1) φ = diaIter n φ.dia := by
  induction n with | zero => rfl | succ k ih => rw [diaIter_succ, ih]; rfl
/-- Iterated possibility composition law `◇^{m + n} φ = ◇^m (◇^n φ)`. -/
lemma diaIter_add (m n : ℕ) (φ : IntModalFormula P) :
    diaIter (m + n) φ = diaIter m (diaIter n φ) := by
  induction m with | zero => simp | succ k ih => rw [Nat.succ_add, diaIter_succ, ih, diaIter_succ]
@[simp, grind =] theorem isPositive_diaIter (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).IsPositive ↔ φ.IsPositive := by induction n <;> simp [*]

/-- `n`-fold iterated necessity `□^n φ`. -/
@[expose] def boxIter : ℕ → IntModalFormula P → IntModalFormula P
  | 0, φ => φ | n + 1, φ => box (boxIter n φ)
lemma boxIter_def (n : ℕ) (φ : IntModalFormula P) :
    boxIter n φ = (box : IntModalFormula P → IntModalFormula P)^[n] φ := by
  induction n <;> simp [boxIter, Function.iterate_succ_apply', *]
@[simp, grind =] lemma boxIter_zero (φ : IntModalFormula P) : boxIter 0 φ = φ := rfl
@[simp, grind =] lemma boxIter_succ (n : ℕ) (φ : IntModalFormula P) :
    boxIter (n + 1) φ = box (boxIter n φ) := rfl
lemma boxIter_succ_apply (n : ℕ) (φ : IntModalFormula P) :
    boxIter (n + 1) φ = boxIter n φ.box := by
  induction n with | zero => rfl | succ k ih => rw [boxIter_succ, ih]; rfl
/-- Iterated necessity composition law `□^{m + n} φ = □^m (□^n φ)`. -/
lemma boxIter_add (m n : ℕ) (φ : IntModalFormula P) :
    boxIter (m + n) φ = boxIter m (boxIter n φ) := by
  induction m with | zero => simp | succ k ih => rw [Nat.succ_add, boxIter_succ, ih, boxIter_succ]
@[simp, grind =] theorem isPositive_boxIter (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).IsPositive ↔ φ.IsPositive := by induction n <;> simp [*]

/-- Bounded possibility disjunction `◇^{≤ m} φ := ⋁_{k = 0}^m ◇^k φ`. -/
@[expose] def diaLe (m : ℕ) (φ : IntModalFormula P) : IntModalFormula P :=
  disjList ((List.range (m + 1)).map (fun k ↦ diaIter k φ))
lemma diaLe_def (m : ℕ) (φ : IntModalFormula P) :
    diaLe m φ = disjList ((List.range (m + 1)).map (fun k ↦ diaIter k φ)) := rfl
@[simp, grind =] lemma diaLe_zero (φ : IntModalFormula P) : diaLe 0 φ = φ := rfl
@[simp, grind =] lemma diaLe_succ (m : ℕ) (φ : IntModalFormula P) :
    diaLe (m + 1) φ = or φ (diaLe m φ.dia) := by
  rw [diaLe_def, diaLe_def, List.range_succ_eq_map, List.map_cons, diaIter_zero, List.map_map]
  have hne : ((List.range (m + 1)).map ((fun k ↦ diaIter k φ) ∘ Nat.succ)) ≠ [] := by simp
  rw [disjList_cons_of_ne_nil _ hne]
  congr 1; simp only [Function.comp_def, diaIter_succ_apply]
/-- Bounded possibility `diaLe m φ` is positive iff `φ` is positive. -/
@[simp, grind =] theorem isPositive_diaLe (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).IsPositive ↔ φ.IsPositive := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]

/-- Bounded necessity conjunction `□^{≤ m} φ := ⋀_{k = 0}^m □^k φ`. -/
@[expose] def boxLe (m : ℕ) (φ : IntModalFormula P) : IntModalFormula P :=
  conjList ((List.range (m + 1)).map (fun k ↦ boxIter k φ))
lemma boxLe_def (m : ℕ) (φ : IntModalFormula P) :
    boxLe m φ = conjList ((List.range (m + 1)).map (fun k ↦ boxIter k φ)) := rfl
@[simp, grind =] lemma boxLe_zero (φ : IntModalFormula P) : boxLe 0 φ = φ := rfl
@[simp, grind =] lemma boxLe_succ (m : ℕ) (φ : IntModalFormula P) :
    boxLe (m + 1) φ = and φ (boxLe m φ.box) := by
  rw [boxLe_def, boxLe_def, List.range_succ_eq_map, List.map_cons, boxIter_zero, List.map_map]
  have hne : ((List.range (m + 1)).map ((fun k ↦ boxIter k φ) ∘ Nat.succ)) ≠ [] := by simp
  rw [conjList_cons_of_ne_nil _ hne]
  congr 1; simp only [Function.comp_def, boxIter_succ_apply]
/-- Bounded necessity `boxLe m φ` is positive iff `φ` is positive. -/
@[simp, grind =] theorem isPositive_boxLe (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).IsPositive ↔ φ.IsPositive := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]

/-! ### Modal Depth, Occurring Variables, and Subformulas -/

/-- Modal operator nesting depth `md(φ) ∈ ℕ` (`0` on `var`/`bot`, `max` on binary connectives,
and `+ 1` on `dia`/`box`). -/
@[expose] def modalDepth : IntModalFormula P → ℕ
  | var _ | bot => 0
  | and φ ψ | or φ ψ | imp φ ψ => max φ.modalDepth ψ.modalDepth
  | dia φ | box φ => φ.modalDepth + 1
lemma modalDepth_def (φ : IntModalFormula P) :
    φ.modalDepth = match φ with
      | var _ | bot => 0
      | and a b | or a b | imp a b => max a.modalDepth b.modalDepth
      | dia a | box a => a.modalDepth + 1 := by cases φ <;> rfl
@[simp, grind =] lemma modalDepth_var (p : P) : (var p).modalDepth = 0 := rfl
@[simp, grind =] lemma modalDepth_bot : (bot : IntModalFormula P).modalDepth = 0 := rfl
@[simp, grind =] lemma modalDepth_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =] lemma modalDepth_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =] lemma modalDepth_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =] lemma modalDepth_dia (φ : IntModalFormula P) :
    φ.dia.modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] lemma modalDepth_box (φ : IntModalFormula P) :
    φ.box.modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] lemma modalDepth_top : (top : IntModalFormula P).modalDepth = 0 := rfl
@[simp, grind =] lemma modalDepth_neg (φ : IntModalFormula P) :
    φ.neg.modalDepth = φ.modalDepth := by simp [neg_def]
@[simp, grind =] lemma modalDepth_biimp (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by simp [biimp_def, max_comm]
@[simp, grind =] theorem modalDepth_diaIter (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).modalDepth = φ.modalDepth + n := by induction n <;> simp [Nat.add_assoc, *]
@[simp, grind =] theorem modalDepth_boxIter (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).modalDepth = φ.modalDepth + n := by induction n <;> simp [Nat.add_assoc, *]
@[simp, grind =] theorem modalDepth_diaLe (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).modalDepth = φ.modalDepth + m := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]; omega
@[simp, grind =] theorem modalDepth_boxLe (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).modalDepth = φ.modalDepth + m := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]; omega
/-- If every formula in `l` has modal depth at most `d`, so does `conjList l`. -/
theorem modalDepth_conjList_le {l : List (IntModalFormula P)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.modalDepth ≤ d) : (conjList l).modalDepth ≤ d := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => exact h φ List.mem_cons_self
    | cons ψ rest =>
      simp only [conjList_cons_cons, modalDepth_and, max_le_iff]
      exact ⟨h φ List.mem_cons_self, ih fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ)⟩
/-- If every formula in `l` has modal depth at most `d`, so does `disjList l`. -/
theorem modalDepth_disjList_le {l : List (IntModalFormula P)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.modalDepth ≤ d) : (disjList l).modalDepth ≤ d := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => exact h φ List.mem_cons_self
    | cons ψ rest =>
      simp only [disjList_cons_cons, modalDepth_or, max_le_iff]
      exact ⟨h φ List.mem_cons_self, ih fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ)⟩

/-- Ordered list of propositional variable occurrences in `φ : IntModalFormula P`. -/
@[expose] def varList : IntModalFormula P → List P
  | var p => [p] | bot => []
  | and φ ψ | or φ ψ | imp φ ψ => φ.varList ++ ψ.varList
  | dia φ | box φ => φ.varList
lemma varList_def (φ : IntModalFormula P) :
    φ.varList = match φ with
      | var p => [p] | bot => []
      | and a b | or a b | imp a b => a.varList ++ b.varList
      | dia a | box a => a.varList := by cases φ <;> rfl
@[simp, grind =] lemma varList_var (p : P) : (var p).varList = [p] := rfl
@[simp, grind =] lemma varList_bot : (bot : IntModalFormula P).varList = [] := rfl
@[simp, grind =] lemma varList_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := rfl
@[simp, grind =] lemma varList_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := rfl
@[simp, grind =] lemma varList_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).varList = φ.varList ++ ψ.varList := rfl
@[simp, grind =] lemma varList_dia (φ : IntModalFormula P) : φ.dia.varList = φ.varList := rfl
@[simp, grind =] lemma varList_box (φ : IntModalFormula P) : φ.box.varList = φ.varList := rfl
@[simp, grind =] lemma varList_top : (top : IntModalFormula P).varList = [] := rfl
@[simp, grind =] lemma varList_neg (φ : IntModalFormula P) : φ.neg.varList = φ.varList := by
  simp [neg_def]

/-- Set of propositional variables occurring in `φ : IntModalFormula P`. -/
@[expose] def varSet : IntModalFormula P → Set P
  | var p => {p} | bot => ∅
  | and φ ψ | or φ ψ | imp φ ψ => φ.varSet ∪ ψ.varSet
  | dia φ | box φ => φ.varSet
lemma varSet_def (φ : IntModalFormula P) :
    φ.varSet = match φ with
      | var p => {p} | bot => ∅
      | and a b | or a b | imp a b => a.varSet ∪ b.varSet
      | dia a | box a => a.varSet := by cases φ <;> rfl
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl
@[simp, grind =] lemma varSet_bot : (bot : IntModalFormula P).varSet = ∅ := rfl
@[simp, grind =] lemma varSet_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_dia (φ : IntModalFormula P) : φ.dia.varSet = φ.varSet := rfl
@[simp, grind =] lemma varSet_box (φ : IntModalFormula P) : φ.box.varSet = φ.varSet := rfl
@[simp, grind =] lemma varSet_top : (top : IntModalFormula P).varSet = ∅ := by simp [top_def]
@[simp, grind =] lemma varSet_neg (φ : IntModalFormula P) : φ.neg.varSet = φ.varSet := by
  simp [neg_def]
@[simp, grind =] lemma varSet_biimp (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [biimp_def, Set.union_comm]
@[simp, grind =] theorem varSet_diaIter (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).varSet = φ.varSet := by induction n <;> simp [*]
@[simp, grind =] theorem varSet_boxIter (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).varSet = φ.varSet := by induction n <;> simp [*]
@[simp, grind =] theorem varSet_diaLe (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).varSet = φ.varSet := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
@[simp, grind =] theorem varSet_boxLe (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).varSet = φ.varSet := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
@[simp, grind =] theorem varSet_conjList (l : List (IntModalFormula P)) :
    (conjList l).varSet = ⋃ φ ∈ l, φ.varSet := by
  induction l with
  | nil => ext p; simp
  | cons φ tl ih =>
    cases tl with
    | nil => ext p; simp
    | cons ψ rest => ext p; simp [ih]
@[simp, grind =] theorem varSet_disjList (l : List (IntModalFormula P)) :
    (disjList l).varSet = ⋃ φ ∈ l, φ.varSet := by
  induction l with
  | nil => ext p; simp
  | cons φ tl ih =>
    cases tl with
    | nil => ext p; simp
    | cons ψ rest => ext p; simp [ih]
/-- A variable `p` occurs in `φ.varList` if and only if `p ∈ φ.varSet`. -/
theorem mem_varList_iff {φ : IntModalFormula P} {p : P} : p ∈ φ.varList ↔ p ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Finite set `vars φ : Finset P` of propositional variables occurring in `φ`. -/
@[expose] def vars [DecidableEq P] : IntModalFormula P → Finset P
  | var p => {p} | bot => ∅
  | and φ ψ | or φ ψ | imp φ ψ => φ.vars ∪ ψ.vars
  | dia φ | box φ => φ.vars

section Vars
variable [DecidableEq P]
lemma vars_def (φ : IntModalFormula P) :
    φ.vars = match φ with
      | var p => {p} | bot => ∅
      | and a b | or a b | imp a b => a.vars ∪ b.vars
      | dia a | box a => a.vars := by cases φ <;> rfl
@[simp, grind =] lemma vars_var (p : P) : (var p).vars = {p} := rfl
@[simp, grind =] lemma vars_bot : (bot : IntModalFormula P).vars = ∅ := rfl
@[simp, grind =] lemma vars_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_dia (φ : IntModalFormula P) : φ.dia.vars = φ.vars := rfl
@[simp, grind =] lemma vars_box (φ : IntModalFormula P) : φ.box.vars = φ.vars := rfl
@[simp, grind =] lemma vars_top : (top : IntModalFormula P).vars = ∅ := by simp [top_def]
@[simp, grind =] lemma vars_neg (φ : IntModalFormula P) : φ.neg.vars = φ.vars := by simp [neg_def]
@[simp, grind =] lemma vars_biimp (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).vars = φ.vars ∪ ψ.vars := by simp [biimp_def, Finset.union_comm]
@[simp, grind =] theorem vars_diaIter (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).vars = φ.vars := by induction n <;> simp [*]
@[simp, grind =] theorem vars_boxIter (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).vars = φ.vars := by induction n <;> simp [*]
@[simp, grind =] theorem vars_diaLe (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).vars = φ.vars := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
@[simp, grind =] theorem vars_boxLe (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).vars = φ.vars := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
@[simp, norm_cast] theorem coe_vars (φ : IntModalFormula P) : (φ.vars : Set P) = φ.varSet := by
  induction φ <;> simp [*]
/-- A variable `p` belongs to `φ.vars` if and only if `p ∈ φ.varSet`. -/
theorem mem_vars_iff {φ : IntModalFormula P} {p : P} : p ∈ φ.vars ↔ p ∈ φ.varSet := by
  rw [← Finset.mem_coe, coe_vars]
/-- A variable `p` belongs to `φ.vars` if and only if `p ∈ φ.varList`. -/
theorem mem_vars_iff_mem_varList {φ : IntModalFormula P} {p : P} : p ∈ φ.vars ↔ p ∈ φ.varList :=
  mem_vars_iff.trans mem_varList_iff.symm
end Vars

/-- Immediate syntactic subformula relation `ImmediateSubformula χ φ`. -/
@[expose] def ImmediateSubformula (χ : IntModalFormula P) : IntModalFormula P → Prop
  | var _ | bot => False
  | and φ ψ | or φ ψ | imp φ ψ => χ = φ ∨ χ = ψ
  | dia φ | box φ => χ = φ
lemma immediateSubformula_def (χ φ : IntModalFormula P) :
    ImmediateSubformula χ φ = match φ with
      | var _ | bot => False
      | and a b | or a b | imp a b => χ = a ∨ χ = b
      | dia a | box a => χ = a := by cases φ <;> rfl
@[simp, grind =] lemma immediateSubformula_var (χ : IntModalFormula P) (p : P) :
    ImmediateSubformula χ (var p) ↔ False := Iff.rfl
@[simp, grind =] lemma immediateSubformula_bot (χ : IntModalFormula P) :
    ImmediateSubformula χ bot ↔ False := Iff.rfl
@[simp, grind =] lemma immediateSubformula_and (χ φ ψ : IntModalFormula P) :
    ImmediateSubformula χ (φ.and ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl
@[simp, grind =] lemma immediateSubformula_or (χ φ ψ : IntModalFormula P) :
    ImmediateSubformula χ (φ.or ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl
@[simp, grind =] lemma immediateSubformula_imp (χ φ ψ : IntModalFormula P) :
    ImmediateSubformula χ (φ.imp ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl
@[simp, grind =] lemma immediateSubformula_dia (χ φ : IntModalFormula P) :
    ImmediateSubformula χ φ.dia ↔ χ = φ := Iff.rfl
@[simp, grind =] lemma immediateSubformula_box (χ φ : IntModalFormula P) :
    ImmediateSubformula χ φ.box ↔ χ = φ := Iff.rfl
/-- Modal depth is monotone along `IntModalFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.modalDepth_le {χ φ : IntModalFormula P} (h : ImmediateSubformula χ φ) :
    χ.modalDepth ≤ φ.modalDepth := by
  cases φ with
  | var _ | bot => exact h.elim
  | and _ _ | or _ _ | imp _ _ =>
    rcases h with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  | dia _ | box _ => rcases h with rfl; exact Nat.le_succ _
/-- Variable sets are monotone along `IntModalFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.varSet_subset {χ φ : IntModalFormula P} (h : ImmediateSubformula χ φ) :
    χ.varSet ⊆ φ.varSet := by
  cases φ with
  | var _ | bot => exact h.elim
  | and _ _ | or _ _ | imp _ _ =>
    rcases h with rfl | rfl; exacts [Set.subset_union_left, Set.subset_union_right]
  | dia _ | box _ => rcases h with rfl; exact Set.Subset.rfl
/-- Variable finsets are monotone along `IntModalFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.vars_subset [DecidableEq P] {χ φ : IntModalFormula P}
    (h : ImmediateSubformula χ φ) : χ.vars ⊆ φ.vars := fun _ hp ↦
  mem_vars_iff.mpr (h.varSet_subset (mem_vars_iff.mp hp))
/-- Positivity passes downward along `IntModalFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.isPositive {χ φ : IntModalFormula P} (h : ImmediateSubformula χ φ)
    (hφ : φ.IsPositive) : χ.IsPositive := by
  cases φ with
  | var _ | bot => exact h.elim
  | and _ _ | or _ _ | imp _ _ => rcases h with rfl | rfl; exacts [hφ.1, hφ.2]
  | dia _ | box _ => rcases h with rfl; exact hφ

/-- Reflexive-transitive syntactic subformula relation `IsSubformula χ φ`, defined via
`Relation.ReflTransGen ImmediateSubformula`. -/
@[expose] def IsSubformula : IntModalFormula P → IntModalFormula P → Prop :=
  Relation.ReflTransGen ImmediateSubformula
lemma isSubformula_def (χ φ : IntModalFormula P) :
    IsSubformula χ φ = Relation.ReflTransGen ImmediateSubformula χ φ := rfl
@[grind =] theorem isSubformula_iff {χ φ : IntModalFormula P} :
    IsSubformula χ φ ↔ Relation.ReflTransGen ImmediateSubformula χ φ := Iff.rfl
/-- Every formula is a subformula of itself. -/
@[simp] theorem IsSubformula.refl (φ : IntModalFormula P) : IsSubformula φ φ :=
  Relation.ReflTransGen.refl
/-- Every immediate subformula is a subformula. -/
theorem IsSubformula.single {χ φ : IntModalFormula P} (h : ImmediateSubformula χ φ) :
    IsSubformula χ φ := Relation.ReflTransGen.single h
/-- Transitivity of `IntModalFormula.IsSubformula`. -/
theorem IsSubformula.trans {χ θ φ : IntModalFormula P} (h₁ : IsSubformula χ θ)
    (h₂ : IsSubformula θ φ) : IsSubformula χ φ := Relation.ReflTransGen.trans h₁ h₂
/-- Subformulas of `φ` are subformulas of `φ.and ψ`. -/
theorem IsSubformula.and_left {χ φ : IntModalFormula P} (ψ : IntModalFormula P)
    (h : IsSubformula χ φ) : IsSubformula χ (φ.and ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)
/-- Subformulas of `ψ` are subformulas of `φ.and ψ`. -/
theorem IsSubformula.and_right (φ : IntModalFormula P) {χ ψ : IntModalFormula P}
    (h : IsSubformula χ ψ) : IsSubformula χ (φ.and ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)
/-- Subformulas of `φ` are subformulas of `φ.or ψ`. -/
theorem IsSubformula.or_left {χ φ : IntModalFormula P} (ψ : IntModalFormula P)
    (h : IsSubformula χ φ) : IsSubformula χ (φ.or ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)
/-- Subformulas of `ψ` are subformulas of `φ.or ψ`. -/
theorem IsSubformula.or_right (φ : IntModalFormula P) {χ ψ : IntModalFormula P}
    (h : IsSubformula χ ψ) : IsSubformula χ (φ.or ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)
/-- Subformulas of `φ` are subformulas of `φ.imp ψ`. -/
theorem IsSubformula.imp_left {χ φ : IntModalFormula P} (ψ : IntModalFormula P)
    (h : IsSubformula χ φ) : IsSubformula χ (φ.imp ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)
/-- Subformulas of `ψ` are subformulas of `φ.imp ψ`. -/
theorem IsSubformula.imp_right (φ : IntModalFormula P) {χ ψ : IntModalFormula P}
    (h : IsSubformula χ ψ) : IsSubformula χ (φ.imp ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)
/-- Subformulas of `φ` are subformulas of `φ.dia`. -/
theorem IsSubformula.dia {χ φ : IntModalFormula P} (h : IsSubformula χ φ) :
    IsSubformula χ φ.dia := Relation.ReflTransGen.tail h rfl
/-- Subformulas of `φ` are subformulas of `φ.box`. -/
theorem IsSubformula.box {χ φ : IntModalFormula P} (h : IsSubformula χ φ) :
    IsSubformula χ φ.box := Relation.ReflTransGen.tail h rfl
/-- Modal depth is monotone along `IntModalFormula.IsSubformula`. -/
theorem IsSubformula.modalDepth_le {χ φ : IntModalFormula P} (h : IsSubformula χ φ) :
    χ.modalDepth ≤ φ.modalDepth := by
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact ih.trans hstep.modalDepth_le
/-- Variable sets are monotone along `IntModalFormula.IsSubformula`. -/
theorem IsSubformula.varSet_subset {χ φ : IntModalFormula P} (h : IsSubformula χ φ) :
    χ.varSet ⊆ φ.varSet := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact ih.trans hstep.varSet_subset
/-- Variable finsets are monotone along `IntModalFormula.IsSubformula`. -/
theorem IsSubformula.vars_subset [DecidableEq P] {χ φ : IntModalFormula P}
    (h : IsSubformula χ φ) : χ.vars ⊆ φ.vars := fun _ hp ↦
  mem_vars_iff.mpr (h.varSet_subset (mem_vars_iff.mp hp))
/-- Positivity is inherited by every subformula of a positive formula. -/
theorem IsSubformula.isPositive {χ φ : IntModalFormula P} (h : IsSubformula χ φ)
    (hφ : φ.IsPositive) : χ.IsPositive := by
  revert hφ
  induction h with
  | refl => exact fun h ↦ h
  | tail _ hstep ih => exact fun h₂ ↦ ih (hstep.isPositive h₂)
/-- Every formula in `l` is a subformula of `conjList l`. -/
theorem IsSubformula.of_mem_conjList {φ : IntModalFormula P} {l : List (IntModalFormula P)}
    (hmem : φ ∈ l) : IsSubformula φ (conjList l) := by
  induction l with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons a tl ih =>
    cases tl with
    | nil => rw [List.mem_singleton.mp hmem, conjList_singleton]; exact IsSubformula.refl _
    | cons b rest =>
      rw [conjList_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact (IsSubformula.refl φ).and_left _
      · exact (ih htl).and_right a
/-- Every formula in `l` is a subformula of `disjList l`. -/
theorem IsSubformula.of_mem_disjList {φ : IntModalFormula P} {l : List (IntModalFormula P)}
    (hmem : φ ∈ l) : IsSubformula φ (disjList l) := by
  induction l with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons a tl ih =>
    cases tl with
    | nil => rw [List.mem_singleton.mp hmem, disjList_singleton]; exact IsSubformula.refl _
    | cons b rest =>
      rw [disjList_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact (IsSubformula.refl φ).or_left _
      · exact (ih htl).or_right a
/-- For `k ≤ m`, `diaIter k φ` is a subformula of `diaLe m φ`. -/
theorem IsSubformula.diaIter_diaLe {k m : ℕ} (hk : k ≤ m) (φ : IntModalFormula P) :
    IsSubformula (diaIter k φ) (diaLe m φ) :=
  IsSubformula.of_mem_disjList
    (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
/-- For `k ≤ m`, `boxIter k φ` is a subformula of `boxLe m φ`. -/
theorem IsSubformula.boxIter_boxLe {k m : ℕ} (hk : k ≤ m) (φ : IntModalFormula P) :
    IsSubformula (boxIter k φ) (boxLe m φ) :=
  IsSubformula.of_mem_conjList
    (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
/-- Non-vacuity witness: `IntModalFormula.bot` is a proper subformula of `IntModalFormula.top`. -/
theorem exists_isSubformula_ne : ∃ χ φ : IntModalFormula P, IsSubformula χ φ ∧ χ ≠ φ :=
  ⟨bot, top, .single (Or.inl rfl), bot_ne_top⟩
/-- Non-tautology witness: `bot.dia` is not a subformula of `bot`. -/
theorem exists_not_isSubformula : ∃ χ φ : IntModalFormula P, ¬ IsSubformula χ φ :=
  ⟨bot.dia, bot, fun h ↦ by have hle := h.modalDepth_le; simp at hle⟩

/-! ### Variable Renaming, Simultaneous Substitution, and Falsum Replacement -/

/-- Functorial variable renaming `f_* : IntModalFormula P → IntModalFormula Q` along `f : P → Q`. -/
@[expose] def map (f : P → Q) : IntModalFormula P → IntModalFormula Q
  | var p => var (f p) | bot => bot
  | and φ ψ => and (φ.map f) (ψ.map f) | or φ ψ => or (φ.map f) (ψ.map f)
  | imp φ ψ => imp (φ.map f) (ψ.map f) | dia φ => dia (φ.map f) | box φ => box (φ.map f)
lemma map_def (f : P → Q) (φ : IntModalFormula P) :
    φ.map f = match φ with
      | var p => var (f p) | bot => bot
      | and a b => and (a.map f) (b.map f) | or a b => or (a.map f) (b.map f)
      | imp a b => imp (a.map f) (b.map f) | dia a => dia (a.map f)
      | box a => box (a.map f) := by cases φ <;> rfl
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : IntModalFormula P).map f = bot := rfl
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl
@[simp, grind =] lemma map_dia (f : P → Q) (φ : IntModalFormula P) :
    φ.dia.map f = (φ.map f).dia := rfl
@[simp, grind =] lemma map_box (f : P → Q) (φ : IntModalFormula P) :
    φ.box.map f = (φ.map f).box := rfl
@[simp, grind =] lemma map_top (f : P → Q) : (top : IntModalFormula P).map f = top := rfl
@[simp, grind =] lemma map_neg (f : P → Q) (φ : IntModalFormula P) :
    φ.neg.map f = (φ.map f).neg := rfl
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl
@[simp, grind =] lemma map_conjList (f : P → Q) (l : List (IntModalFormula P)) :
    (conjList l).map f = conjList (l.map (map f)) := by
  induction l with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
@[simp, grind =] lemma map_disjList (f : P → Q) (l : List (IntModalFormula P)) :
    (disjList l).map f = disjList (l.map (map f)) := by
  induction l with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
@[simp, grind =] lemma map_diaIter (f : P → Q) (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).map f = diaIter n (φ.map f) := by induction n <;> simp [*]
@[simp, grind =] lemma map_boxIter (f : P → Q) (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).map f = boxIter n (φ.map f) := by induction n <;> simp [*]
@[simp, grind =] lemma map_diaLe (f : P → Q) (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).map f = diaLe m (φ.map f) := by
  simp [diaLe_def, List.map_map, Function.comp_def]
@[simp, grind =] lemma map_boxLe (f : P → Q) (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).map f = boxLe m (φ.map f) := by
  simp [boxLe_def, List.map_map, Function.comp_def]
/-- Variable renaming along `id` fixes every formula. -/
@[simp, grind =] theorem map_id (φ : IntModalFormula P) : φ.map id = φ := by
  induction φ <;> simp [*]
/-- Variable renaming commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : IntModalFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]
/-- Variable renaming depends only on the values of `f` on `φ.varSet`. -/
theorem map_congr {f₁ f₂ : P → Q} {φ : IntModalFormula P} (h : ∀ p ∈ φ.varSet, f₁ p = f₂ p) :
    φ.map f₁ = φ.map f₂ := by
  induction φ with
  | var p => exact congrArg var (h p (Set.mem_singleton p))
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)]
  | dia _ ih | box _ ih => simp [ih h]
/-- Variable renaming preserves and reflects `IntModalFormula.IsPositive`. -/
@[simp, grind =] theorem isPositive_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).IsPositive ↔ φ.IsPositive := by induction φ <;> simp [*]
@[simp, grind =] theorem modalDepth_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).modalDepth = φ.modalDepth := by induction φ <;> simp [*]
@[simp, grind =] theorem varSet_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).varSet = f '' φ.varSet := by induction φ <;> simp [Set.image_union, *]
@[simp, grind =] theorem vars_map [DecidableEq P] [DecidableEq Q] (f : P → Q)
    (φ : IntModalFormula P) : (φ.map f).vars = φ.vars.image f := by
  induction φ <;> simp [Finset.image_union, *]

/-- Formula bijection `IntModalFormula P ≃ IntModalFormula Q` induced by `e : P ≃ Q`. -/
@[expose] def mapEquiv (e : P ≃ Q) : IntModalFormula P ≃ IntModalFormula Q where
  toFun := map e
  invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]
@[simp, grind =] lemma mapEquiv_apply (e : P ≃ Q) (φ : IntModalFormula P) :
    mapEquiv e φ = φ.map e := rfl
@[simp, grind =] lemma mapEquiv_symm_apply (e : P ≃ Q) (ψ : IntModalFormula Q) :
    (mapEquiv e).symm ψ = ψ.map e.symm := rfl
@[simp, grind =] theorem mapEquiv_refl :
    IntModalFormula.mapEquiv (Equiv.refl P) = Equiv.refl (IntModalFormula P) := Equiv.ext map_id
@[simp, grind =] theorem mapEquiv_symm (e : P ≃ Q) :
    (IntModalFormula.mapEquiv e).symm = IntModalFormula.mapEquiv e.symm := rfl
@[simp, grind =] theorem mapEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (IntModalFormula.mapEquiv e₁).trans (IntModalFormula.mapEquiv e₂) =
      IntModalFormula.mapEquiv (e₁.trans e₂) := Equiv.ext fun φ ↦ (map_comp e₂ e₁ φ).symm

/-- Simultaneous syntactic substitution `φ.bind σ` replacing each `p : P` by `σ p`. -/
@[expose] def bind (σ : P → IntModalFormula Q) : IntModalFormula P → IntModalFormula Q
  | var p => σ p | bot => bot
  | and φ ψ => and (φ.bind σ) (ψ.bind σ) | or φ ψ => or (φ.bind σ) (ψ.bind σ)
  | imp φ ψ => imp (φ.bind σ) (ψ.bind σ) | dia φ => dia (φ.bind σ) | box φ => box (φ.bind σ)
lemma bind_def (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    φ.bind σ = match φ with
      | var p => σ p | bot => bot
      | and a b => and (a.bind σ) (b.bind σ) | or a b => or (a.bind σ) (b.bind σ)
      | imp a b => imp (a.bind σ) (b.bind σ) | dia a => dia (a.bind σ)
      | box a => box (a.bind σ) := by cases φ <;> rfl
@[simp, grind =] lemma bind_var (σ : P → IntModalFormula Q) (p : P) : (var p).bind σ = σ p := rfl
@[simp, grind =] lemma bind_bot (σ : P → IntModalFormula Q) :
    (bot : IntModalFormula P).bind σ = bot := rfl
@[simp, grind =] lemma bind_and (σ : P → IntModalFormula Q) (φ ψ : IntModalFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_or (σ : P → IntModalFormula Q) (φ ψ : IntModalFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_imp (σ : P → IntModalFormula Q) (φ ψ : IntModalFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_dia (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    φ.dia.bind σ = (φ.bind σ).dia := rfl
@[simp, grind =] lemma bind_box (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    φ.box.bind σ = (φ.bind σ).box := rfl
@[simp, grind =] lemma bind_top (σ : P → IntModalFormula Q) :
    (top : IntModalFormula P).bind σ = top := rfl
@[simp, grind =] lemma bind_neg (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl
@[simp, grind =] lemma bind_biimp (σ : P → IntModalFormula Q) (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_conjList (σ : P → IntModalFormula Q) (l : List (IntModalFormula P)) :
    (conjList l).bind σ = conjList (l.map (bind σ)) := by
  induction l with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
@[simp, grind =] lemma bind_disjList (σ : P → IntModalFormula Q) (l : List (IntModalFormula P)) :
    (disjList l).bind σ = disjList (l.map (bind σ)) := by
  induction l with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
@[simp, grind =] lemma bind_diaIter (σ : P → IntModalFormula Q) (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).bind σ = diaIter n (φ.bind σ) := by induction n <;> simp [*]
@[simp, grind =] lemma bind_boxIter (σ : P → IntModalFormula Q) (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).bind σ = boxIter n (φ.bind σ) := by induction n <;> simp [*]
@[simp, grind =] lemma bind_diaLe (σ : P → IntModalFormula Q) (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).bind σ = diaLe m (φ.bind σ) := by
  simp [diaLe_def, List.map_map, Function.comp_def]
@[simp, grind =] lemma bind_boxLe (σ : P → IntModalFormula Q) (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).bind σ = boxLe m (φ.bind σ) := by
  simp [boxLe_def, List.map_map, Function.comp_def]
/-- Right monadic identity: substituting `var` fixes every formula. -/
@[simp, grind =] theorem bind_pure (φ : IntModalFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]
/-- Associativity of simultaneous substitution `IntModalFormula.bind`. -/
@[simp, grind =] theorem bind_bind (τ : Q → IntModalFormula R) (σ : P → IntModalFormula Q)
    (φ : IntModalFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]
/-- Variable renaming `φ.map f` agrees with simultaneous substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : IntModalFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]
/-- Simultaneous substitution depends only on the values of `σ` on `φ.varSet`. -/
theorem bind_congr {σ₁ σ₂ : P → IntModalFormula Q} {φ : IntModalFormula P}
    (h : ∀ p ∈ φ.varSet, σ₁ p = σ₂ p) : φ.bind σ₁ = φ.bind σ₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)]
  | dia _ ih | box _ ih => simp [ih h]
/-- `φ.bind σ` is positive iff `φ` is positive and `σ p` is positive for all `p ∈ φ.varSet`. -/
@[simp, grind =] theorem isPositive_bind (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    (φ.bind σ).IsPositive ↔ φ.IsPositive ∧ ∀ p ∈ φ.varSet, (σ p).IsPositive := by
  induction φ with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [bind_and, bind_or, bind_imp, isPositive_and, isPositive_or, isPositive_imp,
      varSet_and, varSet_or, varSet_imp, Set.mem_union, ih₁, ih₂]
    constructor
    · rintro ⟨⟨h₁, hs₁⟩, ⟨h₂, hs₂⟩⟩; exact ⟨⟨h₁, h₂⟩, fun p hp ↦ hp.elim (hs₁ p) (hs₂ p)⟩
    · rintro ⟨⟨h₁, h₂⟩, hs⟩
      exact ⟨⟨h₁, fun p hp ↦ hs p (Or.inl hp)⟩, ⟨h₂, fun p hp ↦ hs p (Or.inr hp)⟩⟩
  | dia _ ih | box _ ih => simp [ih]
/-- Direct positivity preservation under simultaneous substitution. -/
theorem IsPositive.bind {σ : P → IntModalFormula Q} {φ : IntModalFormula P} (hφ : φ.IsPositive)
    (hσ : ∀ p ∈ φ.varSet, (σ p).IsPositive) : (φ.bind σ).IsPositive :=
  (isPositive_bind σ φ).mpr ⟨hφ, hσ⟩
@[simp, grind =] theorem varSet_bind (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    (φ.bind σ).varSet = ⋃ p ∈ φ.varSet, (σ p).varSet := by
  induction φ with
  | var p => ext q; simp
  | bot => ext q; simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    ext q
    simp only [varSet_and, varSet_or, varSet_imp, bind_and, bind_or, bind_imp, Set.mem_union,
      Set.mem_iUnion, exists_prop, ih₁, ih₂]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hq⟩ ↦ ⟨p, Or.inl hp, hq⟩)
      (fun ⟨p, hp, hq⟩ ↦ ⟨p, Or.inr hp, hq⟩),
      fun ⟨p, hp, hq⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨p, h, hq⟩) (fun h ↦ Or.inr ⟨p, h, hq⟩)⟩
  | dia _ ih | box _ ih => simp [ih]
@[simp, grind =] theorem vars_bind [DecidableEq P] [DecidableEq Q] (σ : P → IntModalFormula Q)
    (φ : IntModalFormula P) : (φ.bind σ).vars = φ.vars.biUnion (fun p ↦ (σ p).vars) := by
  induction φ with
  | var _ | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, Finset.union_biUnion]
  | dia _ ih | box _ ih => simp [ih]
/-- Modal depth bound for simultaneous substitution. -/
theorem modalDepth_bind_le {σ : P → IntModalFormula Q} {φ : IntModalFormula P} {D : ℕ}
    (hσ : ∀ p ∈ φ.varSet, (σ p).modalDepth ≤ D) : (φ.bind σ).modalDepth ≤ φ.modalDepth + D := by
  induction φ with
  | var p => simpa using hσ p (Set.mem_singleton p)
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ fun p hp ↦ hσ p (Set.mem_union_left _ hp)
    have h₂ := ih₂ fun p hp ↦ hσ p (Set.mem_union_right _ hp)
    simp only [bind_and, bind_or, bind_imp, modalDepth_and, modalDepth_or, modalDepth_imp,
      max_le_iff]
    exact ⟨h₁.trans (by omega), h₂.trans (by omega)⟩
  | dia _ ih | box _ ih =>
    have h₁ := ih hσ
    simp only [bind_dia, bind_box, modalDepth_dia, modalDepth_box]; omega

/-- Single-variable substitution `φ.subst ψ p` (`[ψ / p] φ`). -/
@[expose] def subst [DecidableEq P] (φ ψ : IntModalFormula P) (p : P) : IntModalFormula P :=
  φ.bind (fun q ↦ if q = p then ψ else var q)
section Subst
variable [DecidableEq P]
lemma subst_def (φ ψ : IntModalFormula P) (p : P) :
    φ.subst ψ p = φ.bind (fun q ↦ if q = p then ψ else var q) := rfl
@[simp, grind =] lemma subst_var_self (ψ : IntModalFormula P) (p : P) :
    (var p).subst ψ p = ψ := by simp [subst_def]
@[simp] lemma subst_var_ne (ψ : IntModalFormula P) {p q : P} (h : q ≠ p) :
    (var q).subst ψ p = var q := by simp [subst_def, h]
@[simp, grind =] lemma subst_bot (ψ : IntModalFormula P) (p : P) :
    (bot : IntModalFormula P).subst ψ p = bot := rfl
@[simp, grind =] lemma subst_and (φ₁ φ₂ ψ : IntModalFormula P) (p : P) :
    (φ₁.and φ₂).subst ψ p = (φ₁.subst ψ p).and (φ₂.subst ψ p) := rfl
@[simp, grind =] lemma subst_or (φ₁ φ₂ ψ : IntModalFormula P) (p : P) :
    (φ₁.or φ₂).subst ψ p = (φ₁.subst ψ p).or (φ₂.subst ψ p) := rfl
@[simp, grind =] lemma subst_imp (φ₁ φ₂ ψ : IntModalFormula P) (p : P) :
    (φ₁.imp φ₂).subst ψ p = (φ₁.subst ψ p).imp (φ₂.subst ψ p) := rfl
@[simp, grind =] lemma subst_dia (φ ψ : IntModalFormula P) (p : P) :
    φ.dia.subst ψ p = (φ.subst ψ p).dia := rfl
@[simp, grind =] lemma subst_box (φ ψ : IntModalFormula P) (p : P) :
    φ.box.subst ψ p = (φ.subst ψ p).box := rfl
@[simp, grind =] lemma subst_top (ψ : IntModalFormula P) (p : P) :
    (top : IntModalFormula P).subst ψ p = top := rfl
@[simp, grind =] lemma subst_neg (φ ψ : IntModalFormula P) (p : P) :
    φ.neg.subst ψ p = (φ.subst ψ p).neg := rfl
@[simp, grind =] lemma subst_biimp (φ₁ φ₂ ψ : IntModalFormula P) (p : P) :
    (φ₁.biimp φ₂).subst ψ p = (φ₁.subst ψ p).biimp (φ₂.subst ψ p) := rfl
@[simp, grind =] lemma subst_conjList (l : List (IntModalFormula P)) (ψ : IntModalFormula P)
    (p : P) : (conjList l).subst ψ p = conjList (l.map (fun χ ↦ χ.subst ψ p)) :=
  bind_conjList _ l
@[simp, grind =] lemma subst_disjList (l : List (IntModalFormula P)) (ψ : IntModalFormula P)
    (p : P) : (disjList l).subst ψ p = disjList (l.map (fun χ ↦ χ.subst ψ p)) :=
  bind_disjList _ l
@[simp, grind =] lemma subst_diaIter (n : ℕ) (φ ψ : IntModalFormula P) (p : P) :
    (diaIter n φ).subst ψ p = diaIter n (φ.subst ψ p) := bind_diaIter _ n φ
@[simp, grind =] lemma subst_boxIter (n : ℕ) (φ ψ : IntModalFormula P) (p : P) :
    (boxIter n φ).subst ψ p = boxIter n (φ.subst ψ p) := bind_boxIter _ n φ
@[simp, grind =] lemma subst_diaLe (m : ℕ) (φ ψ : IntModalFormula P) (p : P) :
    (diaLe m φ).subst ψ p = diaLe m (φ.subst ψ p) := bind_diaLe _ m φ
@[simp, grind =] lemma subst_boxLe (m : ℕ) (φ ψ : IntModalFormula P) (p : P) :
    (boxLe m φ).subst ψ p = boxLe m (φ.subst ψ p) := bind_boxLe _ m φ
@[simp, grind =] theorem subst_self (φ : IntModalFormula P) (p : P) :
    φ.subst (var p) p = φ := by
  rw [subst_def]
  have h : (fun q ↦ if q = p then var p else var q) = var := by
    funext q; split_ifs with hqp <;> simp [hqp]
  rw [h, bind_pure]
/-- Substituting for a variable not occurring in `φ.varSet` leaves `φ` unchanged. -/
theorem subst_of_notMem_varSet {φ ψ : IntModalFormula P} {p : P} (h : p ∉ φ.varSet) :
    φ.subst ψ p = φ := by
  rw [subst_def]
  conv_rhs => rw [← bind_pure φ]
  refine bind_congr fun q hq ↦ ?_
  have hne : q ≠ p := fun heq ↦ h (heq ▸ hq)
  simp [hne]
/-- Positivity is preserved by substituting a positive formula into a positive formula. -/
theorem IsPositive.subst {φ ψ : IntModalFormula P} (p : P) (hφ : φ.IsPositive)
    (hψ : ψ.IsPositive) : (φ.subst ψ p).IsPositive := by
  rw [subst_def]; refine hφ.bind fun q _ ↦ ?_; split_ifs <;> simp [hψ]
end Subst

/-- Positive falsum replacement `φ.substBot f` (`[f / ⊥] φ`), replacing every `bot` by `var f`. -/
@[expose] def substBot (f : P) : IntModalFormula P → IntModalFormula P
  | var p => var p | bot => var f
  | and φ ψ => and (φ.substBot f) (ψ.substBot f) | or φ ψ => or (φ.substBot f) (ψ.substBot f)
  | imp φ ψ => imp (φ.substBot f) (ψ.substBot f) | dia φ => dia (φ.substBot f)
  | box φ => box (φ.substBot f)
lemma substBot_def (f : P) (φ : IntModalFormula P) :
    φ.substBot f = match φ with
      | var p => var p | bot => var f
      | and a b => and (a.substBot f) (b.substBot f)
      | or a b => or (a.substBot f) (b.substBot f)
      | imp a b => imp (a.substBot f) (b.substBot f)
      | dia a => dia (a.substBot f) | box a => box (a.substBot f) := by cases φ <;> rfl
@[simp, grind =] lemma substBot_var (f p : P) : (var p).substBot f = var p := rfl
@[simp, grind =] lemma substBot_bot (f : P) : (bot : IntModalFormula P).substBot f = var f := rfl
@[simp, grind =] lemma substBot_and (f : P) (φ ψ : IntModalFormula P) :
    (φ.and ψ).substBot f = (φ.substBot f).and (ψ.substBot f) := rfl
@[simp, grind =] lemma substBot_or (f : P) (φ ψ : IntModalFormula P) :
    (φ.or ψ).substBot f = (φ.substBot f).or (ψ.substBot f) := rfl
@[simp, grind =] lemma substBot_imp (f : P) (φ ψ : IntModalFormula P) :
    (φ.imp ψ).substBot f = (φ.substBot f).imp (ψ.substBot f) := rfl
@[simp, grind =] lemma substBot_dia (f : P) (φ : IntModalFormula P) :
    φ.dia.substBot f = (φ.substBot f).dia := rfl
@[simp, grind =] lemma substBot_box (f : P) (φ : IntModalFormula P) :
    φ.box.substBot f = (φ.substBot f).box := rfl
@[simp, grind =] lemma substBot_diaIter (f : P) (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).substBot f = diaIter n (φ.substBot f) := by induction n <;> simp [*]
@[simp, grind =] lemma substBot_boxIter (f : P) (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).substBot f = boxIter n (φ.substBot f) := by induction n <;> simp [*]
@[simp, grind =] lemma substBot_diaLe (f : P) (m : ℕ) (φ : IntModalFormula P) :
    (diaLe m φ).substBot f = diaLe m (φ.substBot f) := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
@[simp, grind =] lemma substBot_boxLe (f : P) (m : ℕ) (φ : IntModalFormula P) :
    (boxLe m φ).substBot f = boxLe m (φ.substBot f) := by
  induction m generalizing φ with | zero => simp | succ m ih => simp [ih]
/-- Falsum replacement leaves every positive formula unchanged. -/
theorem substBot_of_isPositive {f : P} {φ : IntModalFormula P} (h : φ.IsPositive) :
    φ.substBot f = φ := by
  induction φ with
  | var _ => rfl
  | bot => exact h.elim
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [substBot_and, substBot_or, substBot_imp, ih₁ h.1, ih₂ h.2]
  | dia _ ih | box _ ih => simp [ih h]
/-- Every falsum-replaced formula `φ.substBot f` is positive. -/
@[simp, grind =] theorem isPositive_substBot (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).IsPositive ↔ True := by induction φ <;> simp [*]
/-- Predicate form of `isPositive_substBot`. -/
theorem isPositive_substBot' (f : P) (φ : IntModalFormula P) : (φ.substBot f).IsPositive :=
  (isPositive_substBot f φ).mpr trivial
/-- Falsum replacement preserves `IntModalFormula.modalDepth`. -/
@[simp, grind =] theorem modalDepth_substBot (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).modalDepth = φ.modalDepth := by induction φ <;> simp [*]
/-- Variable set of `φ.substBot f`: `φ.varSet` if `φ` is positive, `insert f φ.varSet` else. -/
@[simp, grind =] theorem varSet_substBot (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).varSet = if φ.IsPositive then φ.varSet else insert f φ.varSet := by
  induction φ with
  | var _ | bot => simp
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [substBot_and, substBot_or, substBot_imp, varSet_and, varSet_or, varSet_imp,
      isPositive_and, isPositive_or, isPositive_imp, iha, ihb]
    by_cases ha : a.IsPositive <;> by_cases hb : b.IsPositive <;>
      simp [ha, hb, Set.insert_union, Set.union_insert]
  | dia _ ih | box _ ih => simp [ih]
/-- Variable set of `φ.substBot f` is contained in `insert f φ.varSet`. -/
theorem varSet_substBot_subset (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).varSet ⊆ insert f φ.varSet := by
  rw [varSet_substBot]; split_ifs <;> [exact Set.subset_insert f _; exact Set.Subset.rfl]
/-- Every variable occurring in `φ` still occurs in `φ.substBot f`. -/
theorem varSet_subset_varSet_substBot (f : P) (φ : IntModalFormula P) :
    φ.varSet ⊆ (φ.substBot f).varSet := by
  rw [varSet_substBot]; split_ifs <;> [exact Set.Subset.rfl; exact Set.subset_insert f _]
/-- Variable finset of `φ.substBot f`: `φ.vars` if `φ` is positive, `insert f φ.vars` else. -/
@[simp, grind =] theorem vars_substBot [DecidableEq P] (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).vars = if φ.IsPositive then φ.vars else insert f φ.vars := by
  induction φ with
  | var _ | bot => simp
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [substBot_and, substBot_or, substBot_imp, vars_and, vars_or, vars_imp,
      isPositive_and, isPositive_or, isPositive_imp, iha, ihb]
    by_cases ha : a.IsPositive <;> by_cases hb : b.IsPositive <;>
      simp [ha, hb, Finset.insert_union, Finset.union_insert]
  | dia _ ih | box _ ih => simp [ih]
/-- Variable finset of `φ.substBot f` is contained in `insert f φ.vars`. -/
theorem vars_substBot_subset [DecidableEq P] (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).vars ⊆ insert f φ.vars := by
  rw [vars_substBot]; split_ifs <;> [exact Finset.subset_insert f _; exact Finset.Subset.rfl]
/-- Every variable in `φ.vars` remains in `(φ.substBot f).vars`. -/
theorem vars_subset_vars_substBot [DecidableEq P] (f : P) (φ : IntModalFormula P) :
    φ.vars ⊆ (φ.substBot f).vars := by
  rw [vars_substBot]; split_ifs <;> [exact Finset.Subset.rfl; exact Finset.subset_insert f _]

/-! ### AST Size and Binary-Encoded Symbol Length Bounds -/

/-- Structural syntax-tree size `astSize φ` (`1` at leaves, `sum + 1` on binary connectives,
`+ 1` on modalities). -/
@[expose] def astSize : IntModalFormula P → ℕ
  | var _ | bot => 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.astSize + ψ.astSize + 1
  | dia φ | box φ => φ.astSize + 1
lemma astSize_def (φ : IntModalFormula P) :
    φ.astSize = match φ with
      | var _ | bot => 1
      | and a b | or a b | imp a b => a.astSize + b.astSize + 1
      | dia a | box a => a.astSize + 1 := by cases φ <;> rfl
@[simp, grind =] lemma astSize_var (p : P) : (var p).astSize = 1 := rfl
@[simp, grind =] lemma astSize_bot : (bot : IntModalFormula P).astSize = 1 := rfl
@[simp, grind =] lemma astSize_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).astSize = φ.astSize + ψ.astSize + 1 := rfl
@[simp, grind =] lemma astSize_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).astSize = φ.astSize + ψ.astSize + 1 := rfl
@[simp, grind =] lemma astSize_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).astSize = φ.astSize + ψ.astSize + 1 := rfl
@[simp, grind =] lemma astSize_dia (φ : IntModalFormula P) : φ.dia.astSize = φ.astSize + 1 := rfl
@[simp, grind =] lemma astSize_box (φ : IntModalFormula P) : φ.box.astSize = φ.astSize + 1 := rfl
@[simp, grind =] lemma astSize_top : (top : IntModalFormula P).astSize = 3 := rfl
@[simp, grind =] lemma astSize_neg (φ : IntModalFormula P) : φ.neg.astSize = φ.astSize + 2 := rfl
@[simp, grind =] theorem astSize_diaIter (n : ℕ) (φ : IntModalFormula P) :
    (diaIter n φ).astSize = φ.astSize + n := by induction n <;> simp [Nat.add_assoc, *]
@[simp, grind =] theorem astSize_boxIter (n : ℕ) (φ : IntModalFormula P) :
    (boxIter n φ).astSize = φ.astSize + n := by induction n <;> simp [Nat.add_assoc, *]
@[simp, grind =] theorem astSize_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).astSize = φ.astSize := by induction φ <;> simp [*]
@[simp, grind =] theorem astSize_substBot (f : P) (φ : IntModalFormula P) :
    (φ.substBot f).astSize = φ.astSize := by induction φ <;> simp [*]
/-- Every formula has strictly positive `astSize`. -/
theorem astSize_pos (φ : IntModalFormula P) : 0 < φ.astSize := by cases φ <;> simp
/-- Modal depth is strictly bounded by `astSize`. -/
theorem modalDepth_lt_astSize (φ : IntModalFormula P) : φ.modalDepth < φ.astSize := by
  induction φ with
  | var _ | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [modalDepth_and, modalDepth_or, modalDepth_imp, astSize_and, astSize_or, astSize_imp]
    omega
  | dia _ ih | box _ ih =>
    simp only [modalDepth_dia, modalDepth_box, astSize_dia, astSize_box]; omega
/-- The number of distinct variables in `φ.vars` is at most `φ.astSize`. -/
theorem vars_card_le_astSize [DecidableEq P] (φ : IntModalFormula P) :
    φ.vars.card ≤ φ.astSize := by
  induction φ with
  | var _ | bot => simp
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    have hcard := Finset.card_union_le a.vars b.vars
    simp only [vars_and, vars_or, vars_imp, astSize_and, astSize_or, astSize_imp]
    omega
  | dia _ ih | box _ ih => simp only [vars_dia, vars_box, astSize_dia, astSize_box]; omega
/-- `astSize` strictly decreases along `ImmediateSubformula`. -/
theorem ImmediateSubformula.astSize_lt {χ φ : IntModalFormula P} (h : ImmediateSubformula χ φ) :
    χ.astSize < φ.astSize := by
  cases φ with
  | var _ | bot => exact h.elim
  | and a b | or a b | imp a b =>
    rcases h with rfl | rfl
    · have := astSize_pos b; simp only [astSize_and, astSize_or, astSize_imp]; omega
    · have := astSize_pos a; simp only [astSize_and, astSize_or, astSize_imp]; omega
  | dia _ | box _ => rcases h with rfl; exact Nat.lt_succ_self _
/-- `astSize` is monotone along `IsSubformula`. -/
theorem IsSubformula.astSize_le {χ φ : IntModalFormula P} (h : IsSubformula χ φ) :
    χ.astSize ≤ φ.astSize := by
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact ih.trans hstep.astSize_lt.le
/-- `IsSubformula` is antisymmetric. -/
theorem IsSubformula.antisymm {χ φ : IntModalFormula P} (h₁ : IsSubformula χ φ)
    (h₂ : IsSubformula φ χ) : χ = φ := by
  cases Relation.ReflTransGen.cases_head h₁ with
  | inl heq => exact heq
  | inr hstep =>
    rcases hstep with ⟨θ, hχθ, hθφ⟩
    have h1 : χ.astSize < θ.astSize := hχθ.astSize_lt
    have h2 : θ.astSize ≤ φ.astSize := IsSubformula.astSize_le hθφ
    have h3 : φ.astSize ≤ χ.astSize := IsSubformula.astSize_le h₂
    omega

/-- Binary-encoded symbol length `symbolLength φ` on `IntModalFormula ℕ`. -/
@[expose] def symbolLength : IntModalFormula ℕ → ℕ
  | var p => 1 + (Nat.size p).max 1
  | bot => 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.symbolLength + ψ.symbolLength + 1
  | dia φ | box φ => φ.symbolLength + 1
lemma symbolLength_def (φ : IntModalFormula ℕ) :
    φ.symbolLength = match φ with
      | var p => 1 + (Nat.size p).max 1 | bot => 1
      | and a b | or a b | imp a b => a.symbolLength + b.symbolLength + 1
      | dia a | box a => a.symbolLength + 1 := by cases φ <;> rfl
@[simp, grind =] lemma symbolLength_var (p : ℕ) :
    (var p).symbolLength = 1 + (Nat.size p).max 1 := rfl
@[simp, grind =] lemma symbolLength_bot : (bot : IntModalFormula ℕ).symbolLength = 1 := rfl
@[simp, grind =] lemma symbolLength_and (φ ψ : IntModalFormula ℕ) :
    (φ.and ψ).symbolLength = φ.symbolLength + ψ.symbolLength + 1 := rfl
@[simp, grind =] lemma symbolLength_or (φ ψ : IntModalFormula ℕ) :
    (φ.or ψ).symbolLength = φ.symbolLength + ψ.symbolLength + 1 := rfl
@[simp, grind =] lemma symbolLength_imp (φ ψ : IntModalFormula ℕ) :
    (φ.imp ψ).symbolLength = φ.symbolLength + ψ.symbolLength + 1 := rfl
@[simp, grind =] lemma symbolLength_dia (φ : IntModalFormula ℕ) :
    φ.dia.symbolLength = φ.symbolLength + 1 := rfl
@[simp, grind =] lemma symbolLength_box (φ : IntModalFormula ℕ) :
    φ.box.symbolLength = φ.symbolLength + 1 := rfl
@[simp, grind =] lemma symbolLength_top : (top : IntModalFormula ℕ).symbolLength = 3 := rfl
@[simp, grind =] lemma symbolLength_neg (φ : IntModalFormula ℕ) :
    φ.neg.symbolLength = φ.symbolLength + 2 := rfl
@[simp, grind =] theorem symbolLength_diaIter (n : ℕ) (φ : IntModalFormula ℕ) :
    (diaIter n φ).symbolLength = φ.symbolLength + n := by induction n <;> simp [Nat.add_assoc, *]
@[simp, grind =] theorem symbolLength_boxIter (n : ℕ) (φ : IntModalFormula ℕ) :
    (boxIter n φ).symbolLength = φ.symbolLength + n := by induction n <;> simp [Nat.add_assoc, *]
/-- Every formula `φ : IntModalFormula ℕ` has strictly positive `symbolLength`. -/
theorem symbolLength_pos (φ : IntModalFormula ℕ) : 0 < φ.symbolLength := by
  cases φ <;> simp; omega
/-- Every atomic variable `var p` has symbol length at least `2`. -/
theorem two_le_symbolLength_var (p : ℕ) : 2 ≤ (var p).symbolLength := by
  simp only [symbolLength_var]; have h : 1 ≤ (Nat.size p).max 1 := Nat.le_max_right _ _; omega
/-- Structural AST size is bounded above by binary-encoded symbol length. -/
theorem astSize_le_symbolLength (φ : IntModalFormula ℕ) : φ.astSize ≤ φ.symbolLength := by
  induction φ with
  | var p => have := two_le_symbolLength_var p; simp only [astSize_var]; omega
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [astSize_and, astSize_or, astSize_imp, symbolLength_and, symbolLength_or,
      symbolLength_imp]
    omega
  | dia _ ih | box _ ih =>
    simp only [astSize_dia, astSize_box, symbolLength_dia, symbolLength_box]; omega
/-- Modal depth is strictly bounded by `symbolLength`. -/
theorem modalDepth_lt_symbolLength (φ : IntModalFormula ℕ) : φ.modalDepth < φ.symbolLength :=
  lt_of_lt_of_le φ.modalDepth_lt_astSize φ.astSize_le_symbolLength
/-- The number of distinct variables occurring in `φ` is at most `φ.symbolLength`. -/
theorem vars_card_le_symbolLength (φ : IntModalFormula ℕ) : φ.vars.card ≤ φ.symbolLength :=
  φ.vars_card_le_astSize.trans φ.astSize_le_symbolLength
/-- Exact symbol-length sum formula for nonempty list conjunctions. -/
theorem symbolLength_conjList_add_one {l : List (IntModalFormula ℕ)} (hl : l ≠ []) :
    (conjList l).symbolLength + 1 = (l.map (fun ψ ↦ ψ.symbolLength + 1)).sum := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest =>
      have hih := ih (List.cons_ne_nil ψ rest)
      simp only [conjList_cons_cons, symbolLength_and, List.map_cons, List.sum_cons] at hih ⊢
      omega
/-- Exact symbol-length sum formula for nonempty list disjunctions. -/
theorem symbolLength_disjList_add_one {l : List (IntModalFormula ℕ)} (hl : l ≠ []) :
    (disjList l).symbolLength + 1 = (l.map (fun ψ ↦ ψ.symbolLength + 1)).sum := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest =>
      have hih := ih (List.cons_ne_nil ψ rest)
      simp only [disjList_cons_cons, symbolLength_or, List.map_cons, List.sum_cons] at hih ⊢
      omega
/-- Polynomial symbol-length upper bound for bounded possibility `diaLe m φ`. -/
theorem symbolLength_diaLe_le (m : ℕ) (φ : IntModalFormula ℕ) :
    (diaLe m φ).symbolLength ≤ (m + 1) * (φ.symbolLength + m + 1) := by
  induction m generalizing φ with
  | zero => simp
  | succ m ih =>
    have hstep := ih φ.dia
    simp only [diaLe_succ, symbolLength_or, symbolLength_dia] at hstep ⊢
    have hmul : (m + 1) * (φ.symbolLength + 1 + m + 1) =
        (m + 1) * (φ.symbolLength + (m + 1) + 1) := by congr 2; omega
    rw [Nat.add_mul, Nat.one_mul, ← hmul]; omega
/-- Polynomial symbol-length upper bound for bounded necessity `boxLe m φ`. -/
theorem symbolLength_boxLe_le (m : ℕ) (φ : IntModalFormula ℕ) :
    (boxLe m φ).symbolLength ≤ (m + 1) * (φ.symbolLength + m + 1) := by
  induction m generalizing φ with
  | zero => simp
  | succ m ih =>
    have hstep := ih φ.box
    simp only [boxLe_succ, symbolLength_and, symbolLength_box] at hstep ⊢
    have hmul : (m + 1) * (φ.symbolLength + 1 + m + 1) =
        (m + 1) * (φ.symbolLength + (m + 1) + 1) := by congr 2; omega
    rw [Nat.add_mul, Nat.one_mul, ← hmul]; omega
/-- Substitution symbol-length bound in terms of `φ.astSize` and a uniform bound `B ≥ 1` on
`(σ p).symbolLength` for `p ∈ φ.varSet`. -/
theorem symbolLength_bind_le_astSize {φ : IntModalFormula P} {σ : P → IntModalFormula ℕ} {B : ℕ}
    (hB : 1 ≤ B) (hσ : ∀ p ∈ φ.varSet, (σ p).symbolLength ≤ B) :
    (φ.bind σ).symbolLength ≤ φ.astSize * B := by
  induction φ with
  | var p => simpa using hσ p (Set.mem_singleton p)
  | bot => simpa using hB
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ fun p hp ↦ hσ p (Set.mem_union_left _ hp)
    have h₂ := ih₂ fun p hp ↦ hσ p (Set.mem_union_right _ hp)
    simp only [bind_and, bind_or, bind_imp, symbolLength_and, symbolLength_or, symbolLength_imp,
      astSize_and, astSize_or, astSize_imp]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | dia _ ih | box _ ih =>
    have h₁ := ih hσ
    simp only [bind_dia, bind_box, symbolLength_dia, symbolLength_box, astSize_dia, astSize_box]
    rw [Nat.add_mul, Nat.one_mul]; omega
/-- Substitution symbol-length bound in terms of `φ.symbolLength` and `B ≥ 1`. -/
theorem symbolLength_bind_le {φ : IntModalFormula ℕ} {σ : ℕ → IntModalFormula ℕ} {B : ℕ}
    (hB : 1 ≤ B) (hσ : ∀ p ∈ φ.varSet, (σ p).symbolLength ≤ B) :
    (φ.bind σ).symbolLength ≤ φ.symbolLength * B :=
  (symbolLength_bind_le_astSize hB hσ).trans (Nat.mul_le_mul_right B φ.astSize_le_symbolLength)
/-- Additive symbol-length bound for falsum replacement `φ.substBot f`. -/
theorem symbolLength_substBot_le_add (f : ℕ) (φ : IntModalFormula ℕ) :
    (φ.substBot f).symbolLength ≤ φ.symbolLength + φ.astSize * (Nat.size f).max 1 := by
  induction φ with
  | var _ => simp
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [substBot_and, substBot_or, substBot_imp, symbolLength_and, symbolLength_or,
      symbolLength_imp, astSize_and, astSize_or, astSize_imp]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | dia _ ih | box _ ih =>
    simp only [substBot_dia, substBot_box, symbolLength_dia, symbolLength_box, astSize_dia,
      astSize_box]
    rw [Nat.add_mul, Nat.one_mul]; omega
/-- Multiplicative symbol-length bound for falsum replacement `φ.substBot f`. -/
theorem symbolLength_substBot_le (f : ℕ) (φ : IntModalFormula ℕ) :
    (φ.substBot f).symbolLength ≤ φ.symbolLength * (var f).symbolLength := by
  calc
    (φ.substBot f).symbolLength
      ≤ φ.symbolLength + φ.astSize * (Nat.size f).max 1 := symbolLength_substBot_le_add f φ
    _ ≤ φ.symbolLength + φ.symbolLength * (Nat.size f).max 1 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ φ.astSize_le_symbolLength) _
    _ = φ.symbolLength * (var f).symbolLength := by
        rw [symbolLength_var, Nat.mul_add, Nat.mul_one]

end Syntax
end IntModalFormula
end PaperLib.IntuitionisticModal
