module

public import PaperLib.ModelTheory.BackAndForth.GraphExpanded
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import Mathlib.Data.ZMod.Basic
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate

import TauCeti.ModelTheory.Syntax

/-!
# Unnested First-Order Formulas and Hodges's Unnesting Theorem

This module develops unnested atomic and unnested first-order bounded formulas over arbitrary
signatures, establishes the rank-preserving syntactic correspondence with `TauCeti`'s relational
graph language (`FirstOrder.Language.graphLanguage`), and proves Hodges's constructive unnesting
theorem:

1. **Unnested Atomic and First-Order Formulas**: the inductive predicates
   `FirstOrder.Language.BoundedFormula.IsUnnestedAtomic` and
   `FirstOrder.Language.BoundedFormula.IsUnnested`, together with Boolean, quantifier, relabelling,
   and relational-language closure laws, plus `[Nontrivial]` positive and negative witnesses over
   the finite unary-successor language `FirstOrder.Language.succLanguage`.
2. **Rank-Preserving Graph Translation and Hodges's Unnesting Theorem**: the two-way
   rank-preserving syntactic correspondence (`FirstOrder.Language.BoundedFormula.fromGraphFormula`,
   `FirstOrder.Language.BoundedFormula.toGraphFormula`,
   `FirstOrder.Language.BoundedFormula.unnestedFormulaEquiv`), Hodges's constructive unnesting
   operator (`FirstOrder.Language.BoundedFormula.unnest`).

## Main declarations

- `FirstOrder.Language.BoundedFormula.IsUnnestedAtomic`,
  `FirstOrder.Language.BoundedFormula.IsUnnested`
- `FirstOrder.Language.BoundedFormula.fromGraphFormula`,
  `FirstOrder.Language.BoundedFormula.toGraphFormula`,
  `FirstOrder.Language.BoundedFormula.unnestedFormulaEquiv`,
  `FirstOrder.Language.BoundedFormula.unnest`
- `FirstOrder.Language.succLanguage`, `FirstOrder.Language.SuccModFour`,
  `FirstOrder.Language.succFixedFormula`, `FirstOrder.Language.succTwiceEqFormula`
-/

public section

namespace FirstOrder.Language

/-! ### Unnested atomic and first-order bounded formulas -/

namespace BoundedFormula

section UnnestedSyntax

universe u v u' u''
variable {L : Language.{u, v}} {α : Type u'} {β : Type u''} {m n : ℕ}

/-- A bounded `L`-formula is *unnested atomic* if it is a variable equation `u = v`, a flat
function-graph equation `f(u₀, …, u_{k-1}) = v`, or a relational atom `R(u₀, …, u_{l-1})` applied
solely to variables. -/
inductive IsUnnestedAtomic {α : Type u'} {n : ℕ} : L.BoundedFormula α n → Prop
  /-- Variable equation `u = v`. -/
  | varEqual (u v : α ⊕ Fin n) : IsUnnestedAtomic ((Term.var u).bdEqual (Term.var v))
  /-- Flat function-graph equation `f(u₀, …, u_{k-1}) = v` with variable arguments and value. -/
  | funcEqual {k : ℕ} (f : L.Functions k) (us : Fin k → α ⊕ Fin n) (v : α ⊕ Fin n) :
      IsUnnestedAtomic ((Term.func f fun i ↦ Term.var (us i)).bdEqual (Term.var v))
  /-- Relational atom `R(u₀, …, u_{l-1})` with variable arguments. -/
  | rel {l : ℕ} (R : L.Relations l) (us : Fin l → α ⊕ Fin n) :
      IsUnnestedAtomic (R.boundedFormula fun i ↦ Term.var (us i))

/-- Characterizes `IsUnnestedAtomic` by its three syntactic variable-argument shapes. -/
theorem isUnnestedAtomic_iff {φ : L.BoundedFormula α n} :
    φ.IsUnnestedAtomic ↔
      (∃ u v : α ⊕ Fin n, φ = (Term.var u).bdEqual (Term.var v)) ∨
      (∃ (k : ℕ) (f : L.Functions k) (us : Fin k → α ⊕ Fin n) (v : α ⊕ Fin n),
        φ = (Term.func f fun i ↦ Term.var (us i)).bdEqual (Term.var v)) ∨
      (∃ (l : ℕ) (R : L.Relations l) (us : Fin l → α ⊕ Fin n),
        φ = R.boundedFormula fun i ↦ Term.var (us i)) := by
  constructor
  · rintro (⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩)
    · exact Or.inl ⟨u, v, rfl⟩
    · exact Or.inr (Or.inl ⟨_, f, us, v, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, R, us, rfl⟩)
  · rintro (⟨u, v, rfl⟩ | ⟨_, f, us, v, rfl⟩ | ⟨_, R, us, rfl⟩)
    · exact .varEqual u v
    · exact .funcEqual f us v
    · exact .rel R us

/-- Every unnested atomic formula is atomic. -/
theorem IsUnnestedAtomic.isAtomic {φ : L.BoundedFormula α n} (h : φ.IsUnnestedAtomic) :
    φ.IsAtomic := by
  cases h
  · exact IsAtomic.equal _ _
  · exact IsAtomic.equal _ _
  · exact IsAtomic.rel _ _

/-- Every unnested atomic formula is quantifier-free. -/
theorem IsUnnestedAtomic.isQF {φ : L.BoundedFormula α n} (h : φ.IsUnnestedAtomic) : φ.IsQF :=
  h.isAtomic.isQF

/-- Every unnested atomic formula has quantifier rank `0`. -/
theorem IsUnnestedAtomic.quantifierRank_eq_zero {φ : L.BoundedFormula α n}
    (h : φ.IsUnnestedAtomic) : φ.quantifierRank = 0 :=
  h.isAtomic.quantifierRank_eq_zero

/-- Casting bound-variable slots preserves `IsUnnestedAtomic`. -/
theorem IsUnnestedAtomic.castLE {h : m ≤ n} {φ : L.BoundedFormula α m}
    (hφ : φ.IsUnnestedAtomic) : (φ.castLE h).IsUnnestedAtomic := by
  rcases hφ with ⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩
  · exact .varEqual (Sum.map id (Fin.castLE h) u) (Sum.map id (Fin.castLE h) v)
  · exact .funcEqual f (fun i ↦ Sum.map id (Fin.castLE h) (us i)) (Sum.map id (Fin.castLE h) v)
  · exact .rel R (fun i ↦ Sum.map id (Fin.castLE h) (us i))

/-- Relabelling free variables preserves `IsUnnestedAtomic`. -/
theorem IsUnnestedAtomic.relabel {k : ℕ} {φ : L.BoundedFormula α k}
    (hφ : φ.IsUnnestedAtomic) (g : α → β ⊕ Fin n) : (φ.relabel g).IsUnnestedAtomic := by
  let ρ := BoundedFormula.relabelAux g k
  rcases hφ with ⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩
  · exact .varEqual (ρ u) (ρ v)
  · exact .funcEqual f (fun i ↦ ρ (us i)) (ρ v)
  · exact .rel R (fun i ↦ ρ (us i))

/-- Lifting bound variables preserves `IsUnnestedAtomic`. -/
theorem IsUnnestedAtomic.liftAt {k m' : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsUnnestedAtomic) : (φ.liftAt k m').IsUnnestedAtomic := by
  let ρ : α ⊕ Fin n → α ⊕ Fin (n + k) :=
    Sum.map id fun i ↦ if ↑i < m' then Fin.castAdd k i else Fin.addNat i k
  rcases hφ with ⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩
  · exact .varEqual (ρ u) (ρ v)
  · exact .funcEqual f (fun i ↦ ρ (us i)) (ρ v)
  · exact .rel R (fun i ↦ ρ (us i))

/-- Over a relational language, `IsUnnestedAtomic` coincides with `IsAtomic`. -/
theorem isUnnestedAtomic_iff_isAtomic [L.IsRelational] {φ : L.BoundedFormula α n} :
    φ.IsUnnestedAtomic ↔ φ.IsAtomic := by
  refine ⟨IsUnnestedAtomic.isAtomic, fun h ↦ ?_⟩
  rcases h with ⟨t₁, t₂⟩ | ⟨R, ts⟩
  · obtain ⟨u, rfl⟩ := Term.exists_eq_var_of_isRelational t₁
    obtain ⟨v, rfl⟩ := Term.exists_eq_var_of_isRelational t₂
    exact .varEqual u v
  · choose us hus using fun i ↦ Term.exists_eq_var_of_isRelational (ts i)
    rw [funext hus]
    exact .rel R us

/-- A bounded `L`-formula is *unnested* if it belongs to the smallest class containing `falsum`
and all unnested atomic formulas and closed under implication and universal quantification. -/
inductive IsUnnested {α : Type u'} : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- `falsum` is unnested. -/
  | falsum {n : ℕ} : IsUnnested (falsum : L.BoundedFormula α n)
  /-- Every unnested atomic formula is unnested. -/
  | of_isUnnestedAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUnnestedAtomic) :
      IsUnnested φ
  /-- Implication preserves unnestedness. -/
  | imp {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUnnested) (hψ : ψ.IsUnnested) :
      IsUnnested (φ.imp ψ)
  /-- Universal quantification preserves unnestedness. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : φ.IsUnnested) :
      IsUnnested φ.all

/-- Every unnested atomic formula is unnested. -/
theorem IsUnnestedAtomic.isUnnested {φ : L.BoundedFormula α n} (h : φ.IsUnnestedAtomic) :
    φ.IsUnnested := .of_isUnnestedAtomic h

/-- The primitive formula `falsum` is unnested. -/
@[simp] theorem isUnnested_falsum : (falsum : L.BoundedFormula α n).IsUnnested := .falsum

/-- The bottom formula `⊥` is unnested. -/
@[simp] theorem isUnnested_bot : (⊥ : L.BoundedFormula α n).IsUnnested := .falsum

/-- An implication `φ.imp ψ` is unnested if and only if both `φ` and `ψ` are unnested. -/
@[simp, grind =] theorem isUnnested_imp_iff {φ ψ : L.BoundedFormula α n} :
    (φ.imp ψ).IsUnnested ↔ φ.IsUnnested ∧ ψ.IsUnnested := by
  refine ⟨fun h ↦ ?_, fun ⟨hφ, hψ⟩ ↦ hφ.imp hψ⟩
  rcases h with _ | ha | ⟨hφ, hψ⟩
  · cases ha
  · exact ⟨hφ, hψ⟩

/-- A universal quantification `φ.all` is unnested if and only if `φ` is unnested. -/
@[simp, grind =] theorem isUnnested_all_iff {φ : L.BoundedFormula α (n + 1)} :
    φ.all.IsUnnested ↔ φ.IsUnnested := by
  refine ⟨fun h ↦ ?_, IsUnnested.all⟩
  rcases h with _ | ha | _ | hφ
  · cases ha
  · exact hφ

/-- Negation preserves unnestedness. -/
theorem IsUnnested.not {φ : L.BoundedFormula α n} (hφ : φ.IsUnnested) : φ.not.IsUnnested :=
  hφ.imp .falsum

/-- A negation `φ.not` is unnested if and only if `φ` is unnested. -/
@[simp, grind =] theorem isUnnested_not_iff {φ : L.BoundedFormula α n} :
    φ.not.IsUnnested ↔ φ.IsUnnested := by
  rw [BoundedFormula.not, isUnnested_imp_iff]
  exact and_iff_left isUnnested_bot

/-- The top formula `⊤` is unnested. -/
@[simp] theorem isUnnested_top : (⊤ : L.BoundedFormula α n).IsUnnested := isUnnested_bot.not

/-- Disjunction preserves unnestedness. -/
theorem IsUnnested.sup {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUnnested) (hψ : ψ.IsUnnested) :
    (φ ⊔ ψ).IsUnnested := hφ.not.imp hψ

/-- Conjunction preserves unnestedness. -/
theorem IsUnnested.inf {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUnnested) (hψ : ψ.IsUnnested) :
    (φ ⊓ ψ).IsUnnested := (hφ.imp hψ.not).not

/-- Biconditional preserves unnestedness. -/
theorem IsUnnested.iff {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUnnested) (hψ : ψ.IsUnnested) :
    (φ.iff ψ).IsUnnested := (hφ.imp hψ).inf (hψ.imp hφ)

/-- Existential quantification preserves unnestedness. -/
theorem IsUnnested.ex {φ : L.BoundedFormula α (n + 1)} (hφ : φ.IsUnnested) : φ.ex.IsUnnested :=
  hφ.not.all.not

/-- An existential quantification `φ.ex` is unnested if and only if `φ` is unnested. -/
@[simp, grind =] theorem isUnnested_ex_iff {φ : L.BoundedFormula α (n + 1)} :
    φ.ex.IsUnnested ↔ φ.IsUnnested := by
  rw [BoundedFormula.ex, isUnnested_not_iff, isUnnested_all_iff, isUnnested_not_iff]

/-- Iterated universal closure preserves unnestedness. -/
theorem IsUnnested.alls : ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUnnested → φ.alls.IsUnnested
  | 0, _, hφ => hφ
  | _ + 1, _, hφ => hφ.all.alls

/-- Iterated existential closure preserves unnestedness. -/
theorem IsUnnested.exs : ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUnnested → φ.exs.IsUnnested
  | 0, _, hφ => hφ
  | _ + 1, _, hφ => hφ.ex.exs

/-- Casting bound-variable slots preserves unnestedness. -/
theorem IsUnnested.castLE {h : m ≤ n} {φ : L.BoundedFormula α m} (hφ : φ.IsUnnested) :
    (φ.castLE h).IsUnnested := by
  induction hφ generalizing n with
  | falsum => exact .falsum
  | of_isUnnestedAtomic ha => exact (ha.castLE (h := h)).isUnnested
  | imp _ _ ih₁ ih₂ => exact (ih₁ (h := h)).imp (ih₂ (h := h))
  | all _ ih => exact (ih (h := Nat.succ_le_succ h)).all

/-- Relabelling free variables preserves unnestedness. -/
theorem IsUnnested.relabel {k : ℕ} {φ : L.BoundedFormula α k} (hφ : φ.IsUnnested)
    (g : α → β ⊕ Fin n) : (φ.relabel g).IsUnnested := by
  induction hφ with
  | falsum => exact .falsum
  | of_isUnnestedAtomic ha => exact (ha.relabel g).isUnnested
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all _ ih => exact (ih.castLE (h := le_rfl)).all

/-- Lifting bound variables preserves unnestedness. -/
theorem IsUnnested.liftAt {k m' : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsUnnested) :
    (φ.liftAt k m').IsUnnested := by
  induction hφ generalizing m' with
  | falsum => exact .falsum
  | of_isUnnestedAtomic ha => exact ha.liftAt.isUnnested
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all _ ih =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    exact (ih (m' := m')).castLE.all

/-- Over a relational language, every bounded formula is unnested. -/
theorem IsUnnested.of_isRelational [L.IsRelational] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.IsUnnested
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (isUnnestedAtomic_iff_isAtomic.mpr (IsAtomic.equal t₁ t₂)).isUnnested
  | _, .rel R ts => (isUnnestedAtomic_iff_isAtomic.mpr (IsAtomic.rel R ts)).isUnnested
  | _, .imp φ ψ => (IsUnnested.of_isRelational φ).imp (IsUnnested.of_isRelational ψ)
  | _, .all φ => (IsUnnested.of_isRelational φ).all

end UnnestedSyntax

/-! ### Rank-preserving graph translation and Hodges's unnesting theorem -/

section GraphTranslation

universe u v u' uβ w
variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

private def varOfGraphTerm {β : Type uβ} : L.graphLanguage.Term β → β
  | .var b => b
  | .func f _ => PEmpty.elim f

private theorem backTranslate_eq_var {β : Type uβ} (t : L.graphLanguage.Term β) :
    t.backTranslate = Term.var (varOfGraphTerm t) := by
  cases t with
  | var b => exact Term.backTranslate_var b
  | func f _ => exact PEmpty.elim f

private theorem graphTerm_eq_var {β : Type uβ} (t : L.graphLanguage.Term β) :
    t = Term.var (varOfGraphTerm t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact PEmpty.elim f

/-- Back-translate a finitary bounded formula of `L.graphLanguage` into an unnested bounded
formula of `L`, sending `G_f(x₀, …, x_{k-1}, y)` to `f(x₀, …, x_{k-1}) = y` and `R_base(xs)` to
`R(xs)`. -/
@[expose] def fromGraphFormula {α : Type u'} :
    ∀ {n : ℕ}, L.graphLanguage.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.backTranslate t₂.backTranslate
  | _, .rel (.base R) ts => .rel R fun i ↦ (ts i).backTranslate
  | _, .rel (.graph f) ts =>
    .equal (Term.func f fun i ↦ (ts i.castSucc).backTranslate)
      (ts (Fin.last _)).backTranslate
  | _, .imp φ ψ => φ.fromGraphFormula.imp ψ.fromGraphFormula
  | _, .all φ => φ.fromGraphFormula.all

/-- `fromGraphFormula` preserves `falsum`. -/
@[simp, grind =] theorem fromGraphFormula_falsum :
    (falsum : L.graphLanguage.BoundedFormula α n).fromGraphFormula = falsum := rfl

/-- `fromGraphFormula` back-translates both sides of an equality atom. -/
@[simp, grind =] theorem fromGraphFormula_equal (t₁ t₂ : L.graphLanguage.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.graphLanguage.BoundedFormula α n).fromGraphFormula =
      equal t₁.backTranslate t₂.backTranslate := rfl

/-- `fromGraphFormula` sends `GraphRelation.base R` back to `R`. -/
@[simp, grind =] theorem fromGraphFormula_rel_base {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.graphLanguage.Term (α ⊕ Fin n)) :
    (rel (GraphRelation.base R) ts : L.graphLanguage.BoundedFormula α n).fromGraphFormula =
      rel R fun i ↦ (ts i).backTranslate := rfl

/-- `fromGraphFormula` sends `GraphRelation.graph f` to the flat function-graph equation
`f(t₀, …, t_{k-1}) = t_k`. -/
@[simp, grind =] theorem fromGraphFormula_rel_graph {k : ℕ} (f : L.Functions k)
    (ts : Fin (k + 1) → L.graphLanguage.Term (α ⊕ Fin n)) :
    (rel (GraphRelation.graph f) ts : L.graphLanguage.BoundedFormula α n).fromGraphFormula =
      equal (Term.func f fun i ↦ (ts i.castSucc).backTranslate)
        (ts (Fin.last k)).backTranslate := rfl

/-- `fromGraphFormula` distributes over implication. -/
@[simp, grind =] theorem fromGraphFormula_imp (φ ψ : L.graphLanguage.BoundedFormula α n) :
    (φ.imp ψ).fromGraphFormula = φ.fromGraphFormula.imp ψ.fromGraphFormula := rfl

/-- `fromGraphFormula` commutes with universal quantification. -/
@[simp, grind =] theorem fromGraphFormula_all (φ : L.graphLanguage.BoundedFormula α (n + 1)) :
    φ.all.fromGraphFormula = φ.fromGraphFormula.all := rfl

/-- `fromGraphFormula` commutes with negation. -/
@[simp, grind =] theorem fromGraphFormula_not (φ : L.graphLanguage.BoundedFormula α n) :
    φ.not.fromGraphFormula = φ.fromGraphFormula.not := rfl

/-- `fromGraphFormula` preserves `⊥`. -/
@[simp, grind =] theorem fromGraphFormula_bot :
    (⊥ : L.graphLanguage.BoundedFormula α n).fromGraphFormula = ⊥ := rfl

/-- `fromGraphFormula` preserves `⊤`. -/
@[simp, grind =] theorem fromGraphFormula_top :
    (⊤ : L.graphLanguage.BoundedFormula α n).fromGraphFormula = ⊤ := rfl

/-- `fromGraphFormula` distributes over disjunction. -/
@[simp, grind =] theorem fromGraphFormula_sup (φ ψ : L.graphLanguage.BoundedFormula α n) :
    (φ ⊔ ψ).fromGraphFormula = φ.fromGraphFormula ⊔ ψ.fromGraphFormula := rfl

/-- `fromGraphFormula` distributes over conjunction. -/
@[simp, grind =] theorem fromGraphFormula_inf (φ ψ : L.graphLanguage.BoundedFormula α n) :
    (φ ⊓ ψ).fromGraphFormula = φ.fromGraphFormula ⊓ ψ.fromGraphFormula := rfl

/-- `fromGraphFormula` commutes with existential quantification. -/
@[simp, grind =] theorem fromGraphFormula_ex (φ : L.graphLanguage.BoundedFormula α (n + 1)) :
    φ.ex.fromGraphFormula = φ.fromGraphFormula.ex := rfl

/-- Every bounded formula of `L.graphLanguage` back-translates via `fromGraphFormula` to an
unnested bounded formula of `L`. -/
theorem fromGraphFormula_isUnnested :
    ∀ {n : ℕ} (ψ : L.graphLanguage.BoundedFormula α n), ψ.fromGraphFormula.IsUnnested
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => by
    rw [fromGraphFormula_equal, backTranslate_eq_var t₁, backTranslate_eq_var t₂]
    exact (IsUnnestedAtomic.varEqual _ _).isUnnested
  | _, .rel (.base R) ts => by
    rw [fromGraphFormula_rel_base]
    have hts : (fun i ↦ (ts i).backTranslate) = fun i ↦ Term.var (varOfGraphTerm (ts i)) :=
      funext fun i ↦ backTranslate_eq_var (ts i)
    rw [hts]
    exact (IsUnnestedAtomic.rel R _).isUnnested
  | _, .rel (@GraphRelation.graph _ k f) ts => by
    rw [fromGraphFormula_rel_graph, backTranslate_eq_var (ts (Fin.last k))]
    have hts : (fun i : Fin k ↦ (ts i.castSucc).backTranslate) =
        fun i : Fin k ↦ Term.var (varOfGraphTerm (ts i.castSucc)) :=
      funext fun i ↦ backTranslate_eq_var (ts i.castSucc)
    rw [hts]
    exact (IsUnnestedAtomic.funcEqual f _ _).isUnnested
  | _, .imp φ ψ => (fromGraphFormula_isUnnested φ).imp (fromGraphFormula_isUnnested ψ)
  | _, .all φ => (fromGraphFormula_isUnnested φ).all

/-- Back-translating from `L.graphLanguage` preserves finitary quantifier rank exactly. -/
@[simp, grind =] theorem quantifierRank_fromGraphFormula :
    ∀ {n : ℕ} (ψ : L.graphLanguage.BoundedFormula α n),
      ψ.fromGraphFormula.quantifierRank = ψ.quantifierRank
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel (.base _) _ => rfl
  | _, .rel (.graph _) _ => rfl
  | _, .imp φ ψ => by simp [quantifierRank_fromGraphFormula φ, quantifierRank_fromGraphFormula ψ]
  | _, .all φ => by simp [quantifierRank_fromGraphFormula φ]

/-- Over `L.GraphExpanded M`, a bounded formula `ψ` of `L.graphLanguage` has the exact same
realization as its unnested back-translation `ψ.fromGraphFormula` in `M`. -/
@[simp, grind =] theorem realize_fromGraphFormula {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (ψ : L.graphLanguage.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      ψ.fromGraphFormula.Realize v xs ↔
        ψ.Realize (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    rw [fromGraphFormula_equal, backTranslate_eq_var t₁, backTranslate_eq_var t₂]
    conv_rhs => rw [graphTerm_eq_var t₁, graphTerm_eq_var t₂]
    rfl
  | _, .rel (.base R) ts, v, xs => by
    rw [fromGraphFormula_rel_base]
    dsimp only [Realize]
    rw [relMap_graphExpanded_base]
    have hts :
        (L.ofGraphExpanded ∘ fun i ↦
          (ts i).realize (Sum.elim (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs))) =
          fun i ↦ (ts i).backTranslate.realize (Sum.elim v xs) := by
      funext i
      rw [backTranslate_eq_var (ts i)]
      dsimp only [Function.comp_apply]
      rw [graphTerm_eq_var (ts i)]
      rfl
    rw [hts]
  | _, .rel (@GraphRelation.graph _ k f) ts, v, xs => by
    rw [fromGraphFormula_rel_graph]
    dsimp only [Realize]
    rw [relMap_graphExpanded_graph, Term.realize_func]
    have hinit :
        Fin.init (L.ofGraphExpanded ∘ fun i ↦
          (ts i).realize (Sum.elim (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs))) =
          fun i : Fin k ↦ (ts i.castSucc).backTranslate.realize (Sum.elim v xs) := by
      funext i
      rw [backTranslate_eq_var (ts i.castSucc)]
      dsimp only [Fin.init_def, Function.comp_apply]
      rw [graphTerm_eq_var (ts i.castSucc)]
      rfl
    have hlast :
        L.ofGraphExpanded ((ts (Fin.last k)).realize
          (Sum.elim (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs))) =
          (ts (Fin.last k)).backTranslate.realize (Sum.elim v xs) := by
      rw [backTranslate_eq_var (ts (Fin.last k)), graphTerm_eq_var (ts (Fin.last k))]
      rfl
    rw [hinit, hlast]
  | _, .imp φ ψ, v, xs => by
    simp [realize_fromGraphFormula φ v xs, realize_fromGraphFormula ψ v xs]
  | _, .all φ, v, xs => by
    simp only [fromGraphFormula_all, realize_all]
    exact forall_congr' fun x ↦ realize_fromGraphFormula φ v (Fin.snoc xs x)

private def exsLast {L' : Language} {α : Type u'} :
    ∀ {n k : ℕ}, L'.BoundedFormula α (n + k) → L'.BoundedFormula α n
  | _, 0, φ => φ
  | _, _ + 1, φ => exsLast φ.ex

private theorem realize_exsLast {L' : Language} {M : Type w} [L'.Structure M] {α : Type u'}
    {n : ℕ} :
    ∀ {k : ℕ} (φ : L'.BoundedFormula α (n + k)) (v : α → M) (xs : Fin n → M),
      (exsLast φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, φ, v, xs => by
    have happ (ys : Fin 0 → M) : Fin.append xs ys = xs := funext fun i ↦ by
      dsimp [Fin.append, Fin.addCases]
      split_ifs with hi
      · rfl
      · exact (hi i.isLt).elim
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [happ]⟩, fun ⟨ys, h⟩ ↦ by rwa [happ] at h⟩
  | k + 1, φ, v, xs => by
    simp only [exsLast, realize_exsLast φ.ex v xs, realize_ex, ← Fin.append_snoc]
    exact ⟨fun ⟨ys, y, h⟩ ↦ ⟨Fin.snoc ys y, h⟩,
      fun ⟨zs, h⟩ ↦ ⟨Fin.init zs, zs (Fin.last k), by rwa [Fin.snoc_init_self]⟩⟩

private def finConj {L' : Language} {α : Type u'} {m k : ℕ}
    (P : Fin k → L'.BoundedFormula α m) : L'.BoundedFormula α m :=
  Fin.foldr k (fun i acc ↦ P i ⊓ acc) ⊤

private theorem realize_finConj {L' : Language} {M : Type w} [L'.Structure M] {α : Type u'}
    {m : ℕ} :
    ∀ {k : ℕ} (P : Fin k → L'.BoundedFormula α m) (v : α → M) (xs : Fin m → M),
      (finConj P).Realize v xs ↔ ∀ i : Fin k, (P i).Realize v xs
  | 0, _, _, _ => by simp [finConj]
  | k + 1, P, v, xs => by
    rw [finConj, Fin.foldr_succ, realize_inf]
    change ((P 0).Realize v xs ∧ (finConj (P ∘ Fin.succ)).Realize v xs) ↔ _
    rw [realize_finConj (P ∘ Fin.succ) v xs]
    exact (Fin.forall_fin_succ (P := fun i ↦ (P i).Realize v xs)).symm

private def finitaryTermGraph {β : Type uβ} :
    ∀ {n : ℕ}, L.Term β → (β → α ⊕ Fin n) → α ⊕ Fin n → L.graphLanguage.BoundedFormula α n
  | _, .var b, ρ, y => .equal (.var (ρ b)) (.var y)
  | n, .func (l := k) f ts, ρ, y =>
    exsLast
      (finConj (fun i ↦ finitaryTermGraph (ts i) (Sum.map id (Fin.castAdd k) ∘ ρ)
          (Sum.inr (Fin.natAdd n i))) ⊓
        .rel (GraphRelation.graph f)
          (Fin.snoc (fun i ↦ .var (Sum.inr (Fin.natAdd n i)))
            (.var (Sum.map id (Fin.castAdd k) y))))

private theorem sumElim_append_liftVar {M : Type w} {n k : ℕ} (v : α → M) (xs : Fin n → M)
    (ys : Fin k → M) (z : α ⊕ Fin n) :
    Sum.elim v (Fin.append xs ys) (Sum.map id (Fin.castAdd k) z) = Sum.elim v xs z := by
  rcases z with a | i <;> simp

private theorem sumElim_append_comp_liftVar {M : Type w} {n k : ℕ} (v : α → M) (xs : Fin n → M)
    (ys : Fin k → M) : Sum.elim v (Fin.append xs ys) ∘ Sum.map id (Fin.castAdd k) = Sum.elim v xs :=
  funext (sumElim_append_liftVar v xs ys)

private theorem realize_finitaryTermGraph {M : Type w} [L.Structure M] {β : Type uβ} :
    ∀ {n : ℕ} (t : L.Term β) (ρ : β → α ⊕ Fin n) (y : α ⊕ Fin n) (v : α → M) (xs : Fin n → M),
      (finitaryTermGraph t ρ y).Realize (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs) ↔
        t.realize (Sum.elim v xs ∘ ρ) = Sum.elim v xs y
  | _, .var b, ρ, y, v, xs => Iff.rfl
  | n, .func (l := k) f ts, ρ, y, v, xs => by
    simp only [finitaryTermGraph, realize_exsLast, realize_inf, realize_finConj]
    let snocTerms : Fin (k + 1) → L.graphLanguage.Term (α ⊕ Fin (n + k)) :=
      Fin.snoc (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd n j)))
        (Term.var (Sum.map id (Fin.castAdd k) y))
    constructor
    · rintro ⟨ys, hargs, hf⟩
      let ys' : Fin k → M := L.ofGraphExpanded ∘ ys
      have happ : Fin.append (L.toGraphExpanded ∘ xs) ys =
          L.toGraphExpanded ∘ Fin.append xs ys' := rfl
      have harg_eq : ∀ i : Fin k, (ts i).realize (Sum.elim v xs ∘ ρ) = ys' i := fun i ↦ by
        have hi := hargs i
        rw [happ, realize_finitaryTermGraph (ts i), ← Function.comp_assoc,
          sumElim_append_comp_liftVar] at hi
        simpa only [Sum.elim_inr, Fin.append_right] using hi
      dsimp only [Realize] at hf
      rw [relMap_graphExpanded_graph] at hf
      have hinit : Fin.init (L.ofGraphExpanded ∘ fun i : Fin (k + 1) ↦
          (snocTerms i).realize (Sum.elim (L.toGraphExpanded ∘ v)
            (Fin.append (L.toGraphExpanded ∘ xs) ys))) = ys' := by
        funext i; simp [snocTerms, happ, Fin.init_def]
      have hlast : L.ofGraphExpanded ((snocTerms (Fin.last k)).realize
          (Sum.elim (L.toGraphExpanded ∘ v) (Fin.append (L.toGraphExpanded ∘ xs) ys))) =
          Sum.elim v xs y := by
        rcases y with a | j <;> simp [snocTerms, happ]
      change Structure.funMap (L := L) f
        (Fin.init (L.ofGraphExpanded ∘ fun i ↦ (snocTerms i).realize _)) =
        L.ofGraphExpanded ((snocTerms (Fin.last k)).realize _) at hf
      rw [hinit, hlast] at hf
      rw [Term.realize_func, funext harg_eq]
      exact hf
    · intro hval
      let ws : Fin k → M := fun i ↦ (ts i).realize (Sum.elim v xs ∘ ρ)
      have happ : Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ws) =
          L.toGraphExpanded ∘ Fin.append xs ws := rfl
      refine ⟨L.toGraphExpanded ∘ ws, fun i ↦ ?_, ?_⟩
      · rw [happ, realize_finitaryTermGraph (ts i), ← Function.comp_assoc,
          sumElim_append_comp_liftVar]
        simp [ws]
      · dsimp only [Realize]
        rw [relMap_graphExpanded_graph]
        have hinit : Fin.init (L.ofGraphExpanded ∘ fun i : Fin (k + 1) ↦
            (snocTerms i).realize (Sum.elim (L.toGraphExpanded ∘ v)
              (Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ws)))) = ws := by
          funext i; simp [snocTerms, happ, Fin.init_def]
        have hlast : L.ofGraphExpanded ((snocTerms (Fin.last k)).realize
            (Sum.elim (L.toGraphExpanded ∘ v)
              (Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ws)))) =
            Sum.elim v xs y := by
          rcases y with a | j <;> simp [snocTerms, happ]
        change Structure.funMap (L := L) f
          (Fin.init (L.ofGraphExpanded ∘ fun i ↦ (snocTerms i).realize _)) =
          L.ofGraphExpanded ((snocTerms (Fin.last k)).realize _)
        rw [hinit, hlast]
        exact hval

private def finitaryRelationalize {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.graphLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    exsLast (k := 1)
      (finitaryTermGraph t₁ (Sum.map id (Fin.castAdd 1)) (Sum.inr (Fin.natAdd n 0)) ⊓
        finitaryTermGraph t₂ (Sum.map id (Fin.castAdd 1)) (Sum.inr (Fin.natAdd n 0)))
  | n, .rel (l := l) R ts =>
    exsLast
      (finConj (fun i ↦
          finitaryTermGraph (ts i) (Sum.map id (Fin.castAdd l)) (Sum.inr (Fin.natAdd n i))) ⊓
        .rel (GraphRelation.base R) fun i ↦ .var (Sum.inr (Fin.natAdd n i)))
  | _, .imp φ ψ => φ.finitaryRelationalize.imp ψ.finitaryRelationalize
  | _, .all φ => φ.finitaryRelationalize.all

private theorem realize_finitaryRelationalize {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      φ.finitaryRelationalize.Realize (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs) ↔
        φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | n, .equal t₁ t₂, v, xs => by
    simp only [finitaryRelationalize, realize_exsLast, realize_inf, Realize]
    constructor
    · rintro ⟨ys, h₁, h₂⟩
      let ys' : Fin 1 → M := L.ofGraphExpanded ∘ ys
      have happ : Fin.append (L.toGraphExpanded ∘ xs) ys =
          L.toGraphExpanded ∘ Fin.append xs ys' := rfl
      rw [happ, realize_finitaryTermGraph, sumElim_append_comp_liftVar] at h₁ h₂
      exact h₁.trans h₂.symm
    · intro h
      let ys : Fin 1 → M := fun _ ↦ t₂.realize (Sum.elim v xs)
      have happ : Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ys) =
          L.toGraphExpanded ∘ Fin.append xs ys := rfl
      refine ⟨L.toGraphExpanded ∘ ys, ?_, ?_⟩
      · rw [happ, realize_finitaryTermGraph, sumElim_append_comp_liftVar]
        simpa [ys] using h
      · rw [happ, realize_finitaryTermGraph, sumElim_append_comp_liftVar]
        simp [ys]
  | n, .rel (l := l) R ts, v, xs => by
    simp only [finitaryRelationalize, realize_exsLast, realize_inf, realize_finConj]
    dsimp only [Realize]
    simp only [relMap_graphExpanded_base]
    constructor
    · rintro ⟨ys, hargs, hR⟩
      let ys' : Fin l → M := L.ofGraphExpanded ∘ ys
      have happ : Fin.append (L.toGraphExpanded ∘ xs) ys =
          L.toGraphExpanded ∘ Fin.append xs ys' := rfl
      have harg_eq : ∀ i : Fin l, (ts i).realize (Sum.elim v xs) = ys' i := fun i ↦ by
        have hi := hargs i
        rw [happ, realize_finitaryTermGraph, sumElim_append_comp_liftVar] at hi
        simpa only [Sum.elim_inr, Fin.append_right] using hi
      have hts :
          (L.ofGraphExpanded ∘ fun i : Fin l ↦
            (Term.var (Sum.inr (Fin.natAdd n i)) :
              L.graphLanguage.Term (α ⊕ Fin (n + l))).realize
              (Sum.elim (L.toGraphExpanded ∘ v) (Fin.append (L.toGraphExpanded ∘ xs) ys))) =
            fun i ↦ (ts i).realize (Sum.elim v xs) := by
        funext i; simpa [happ, ys'] using (harg_eq i).symm
      rwa [hts] at hR
    · intro hR
      let ys : Fin l → M := fun i ↦ (ts i).realize (Sum.elim v xs)
      have happ : Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ys) =
          L.toGraphExpanded ∘ Fin.append xs ys := rfl
      refine ⟨L.toGraphExpanded ∘ ys, fun i ↦ ?_, ?_⟩
      · rw [happ, realize_finitaryTermGraph, sumElim_append_comp_liftVar]
        simp [ys]
      · have hts :
            (L.ofGraphExpanded ∘ fun i : Fin l ↦
              (Term.var (Sum.inr (Fin.natAdd n i)) :
                L.graphLanguage.Term (α ⊕ Fin (n + l))).realize
                (Sum.elim (L.toGraphExpanded ∘ v)
                  (Fin.append (L.toGraphExpanded ∘ xs) (L.toGraphExpanded ∘ ys)))) = ys := by
          funext i; simp [happ]
        rwa [hts]
  | _, .imp φ ψ, v, xs => by
    simp only [finitaryRelationalize, realize_imp,
      realize_finitaryRelationalize φ v xs, realize_finitaryRelationalize ψ v xs]
  | _, .all φ, v, xs => by
    simp only [finitaryRelationalize, realize_all]
    exact forall_congr' fun x ↦ realize_finitaryRelationalize φ v (Fin.snoc xs x)

private def collectVars {β : Type uβ} : ∀ {k : ℕ}, (Fin k → L.Term β) → Option (Fin k → β)
  | 0, _ => some Fin.elim0
  | k + 1, ts =>
    match collectVars (Fin.init ts), ts (Fin.last k) with
    | some us, .var u => some (Fin.snoc us u)
    | _, _ => none

private theorem collectVars_var {β : Type uβ} :
    ∀ {k : ℕ} (us : Fin k → β),
      collectVars (L := L) (fun i ↦ Term.var (us i)) = some us
  | 0, us => congrArg some (Subsingleton.elim Fin.elim0 us)
  | k + 1, us => by
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ (Term.var (us i) : L.Term β)) =
        fun i : Fin k ↦ Term.var (Fin.init us i) := rfl
    rw [collectVars, hinit, collectVars_var (Fin.init us)]
    dsimp only
    rw [Fin.snoc_init_self]

private theorem collectVars_eq_some_iff {β : Type uβ} :
    ∀ {k : ℕ} {ts : Fin k → L.Term β} {us : Fin k → β},
      collectVars ts = some us ↔ ts = fun i ↦ Term.var (us i)
  | 0, ts, us => by
    simp only [collectVars, Option.some.injEq]
    exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ Subsingleton.elim Fin.elim0 us⟩
  | k + 1, ts, us => by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ collectVars_var us⟩
    cases h₁ : collectVars (Fin.init ts) with
    | none => simp [collectVars, h₁] at h
    | some us₀ =>
      cases h₂ : ts (Fin.last k) with
      | func _ _ => simp [collectVars, h₁, h₂] at h
      | var u =>
        simp only [collectVars, h₁, h₂, Option.some.injEq] at h
        subst h
        have hinit := (collectVars_eq_some_iff (ts := Fin.init ts) (us := us₀)).mp h₁
        funext i
        refine Fin.lastCases (by simpa using h₂) (fun j ↦ ?_) i
        simpa [Fin.init_def] using congr_fun hinit j

/-- Translate a bounded `L`-formula `φ` to `L.graphLanguage`, sending unnested atomic formulas
directly to rank-`0` `L.graphLanguage`-atoms (so quantifier rank is preserved on all unnested
formulas) and nested atomic formulas to their finitary term-graph translations (so realization is
preserved unconditionally on all bounded formulas). -/
def toGraphFormula {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.graphLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal (.var u) (.var v) => .equal (.var u) (.var v)
  | _, .equal (.func f ts) (.var v) =>
    match collectVars ts with
    | some us => .rel (GraphRelation.graph f) (Fin.snoc (fun i ↦ .var (us i)) (.var v))
    | none => (equal (.func f ts) (.var v)).finitaryRelationalize
  | _, .equal t₁ t₂ => (equal t₁ t₂).finitaryRelationalize
  | _, .rel R ts =>
    match collectVars ts with
    | some us => .rel (GraphRelation.base R) fun i ↦ .var (us i)
    | none => (rel R ts).finitaryRelationalize
  | _, .imp φ ψ => φ.toGraphFormula.imp ψ.toGraphFormula
  | _, .all φ => φ.toGraphFormula.all

/-- `toGraphFormula` preserves `falsum`. -/
@[simp, grind =] theorem toGraphFormula_falsum :
    (falsum : L.BoundedFormula α n).toGraphFormula = falsum := by rfl

/-- `toGraphFormula` preserves variable equalities. -/
@[simp, grind =] theorem toGraphFormula_varEqual (u v : α ⊕ Fin n) :
    (equal (Term.var u : L.Term (α ⊕ Fin n)) (Term.var v)).toGraphFormula =
      equal (Term.var u) (Term.var v) := by rfl

/-- `toGraphFormula` preserves `Term.bdEqual` on variable arguments. -/
theorem toGraphFormula_bdEqual_var (u v : α ⊕ Fin n) :
    ((Term.var u : L.Term (α ⊕ Fin n)).bdEqual (Term.var v)).toGraphFormula =
      (Term.var u).bdEqual (Term.var v) := by rfl

/-- `toGraphFormula` sends `f(u₀, …, u_{k-1}) = v` to `GraphRelation.graph f`. -/
theorem toGraphFormula_funcEqual {k : ℕ} (f : L.Functions k) (us : Fin k → α ⊕ Fin n)
    (v : α ⊕ Fin n) :
    (equal (Term.func f fun i ↦ Term.var (us i)) (Term.var v)).toGraphFormula =
      rel (GraphRelation.graph f) (Fin.snoc (fun i ↦ Term.var (us i)) (Term.var v)) := by
  simp only [toGraphFormula, collectVars_var]

/-- `toGraphFormula` sends `R(u₀, …, u_{l-1})` to `GraphRelation.base R`. -/
theorem toGraphFormula_rel_var {l : ℕ} (R : L.Relations l) (us : Fin l → α ⊕ Fin n) :
    (rel R fun i ↦ Term.var (us i)).toGraphFormula =
      rel (GraphRelation.base R) fun i ↦ Term.var (us i) := by
  simp only [toGraphFormula, collectVars_var]

/-- `toGraphFormula` distributes over implication. -/
@[simp, grind =] theorem toGraphFormula_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).toGraphFormula = φ.toGraphFormula.imp ψ.toGraphFormula := by rfl

/-- `toGraphFormula` commutes with universal quantification. -/
@[simp, grind =] theorem toGraphFormula_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.toGraphFormula = φ.toGraphFormula.all := by rfl

/-- `toGraphFormula` commutes with negation. -/
@[simp, grind =] theorem toGraphFormula_not (φ : L.BoundedFormula α n) :
    φ.not.toGraphFormula = φ.toGraphFormula.not := by rfl

/-- `toGraphFormula` preserves `⊥`. -/
@[simp, grind =] theorem toGraphFormula_bot :
    (⊥ : L.BoundedFormula α n).toGraphFormula = ⊥ := by rfl

/-- `toGraphFormula` preserves `⊤`. -/
@[simp, grind =] theorem toGraphFormula_top :
    (⊤ : L.BoundedFormula α n).toGraphFormula = ⊤ := by rfl

/-- `toGraphFormula` distributes over disjunction. -/
@[simp, grind =] theorem toGraphFormula_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).toGraphFormula = φ.toGraphFormula ⊔ ψ.toGraphFormula := by rfl

/-- `toGraphFormula` distributes over conjunction. -/
@[simp, grind =] theorem toGraphFormula_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).toGraphFormula = φ.toGraphFormula ⊓ ψ.toGraphFormula := by rfl

/-- `toGraphFormula` commutes with existential quantification. -/
@[simp, grind =] theorem toGraphFormula_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.toGraphFormula = φ.toGraphFormula.ex := by rfl

/-- On unnested bounded `L`-formulas, `toGraphFormula` preserves finitary quantifier rank
exactly. -/
theorem IsUnnested.quantifierRank_toGraphFormula {φ : L.BoundedFormula α n}
    (hφ : φ.IsUnnested) : φ.toGraphFormula.quantifierRank = φ.quantifierRank := by
  induction hφ with
  | falsum => simp
  | of_isUnnestedAtomic ha =>
    rcases ha with ⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩
    · simp [Term.bdEqual]
    · simp [Term.bdEqual, toGraphFormula_funcEqual]
    · simp [Relations.boundedFormula, toGraphFormula_rel_var]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

/-- Over `L.GraphExpanded M`, `φ.toGraphFormula` has the exact same realization as `φ` in `M`
for every bounded `L`-formula `φ` (nested or unnested, including empty carriers). -/
@[simp, grind =] theorem realize_toGraphFormula {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      φ.toGraphFormula.Realize (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs) ↔
        φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal (.var u) (.var v'), _, _ => Iff.rfl
  | _, .equal (.func f ts) (.var v'), v, xs => by
    dsimp only [toGraphFormula]
    cases h : collectVars ts with
    | none => exact realize_finitaryRelationalize _ v xs
    | some us =>
      have hts := collectVars_eq_some_iff.mp h
      subst hts
      have hback :
          (rel (GraphRelation.graph f)
            (Fin.snoc (fun i ↦ Term.var (us i)) (Term.var v'))).fromGraphFormula =
            equal (Term.func f fun i ↦ Term.var (us i)) (Term.var v') := by
        simp only [fromGraphFormula_rel_graph, Fin.snoc_castSucc, Fin.snoc_last,
          Term.backTranslate_var]
      simpa only [hback] using
        (realize_fromGraphFormula
          (rel (GraphRelation.graph f)
            (Fin.snoc (fun i ↦ Term.var (us i)) (Term.var v'))) v xs).symm
  | _, .equal (.var u) (.func g ss), v, xs =>
    realize_finitaryRelationalize (equal (.var u) (.func g ss)) v xs
  | _, .equal (.func f ts) (.func g ss), v, xs =>
    realize_finitaryRelationalize (equal (.func f ts) (.func g ss)) v xs
  | _, .rel R ts, v, xs => by
    dsimp only [toGraphFormula]
    cases h : collectVars ts with
    | none => exact realize_finitaryRelationalize _ v xs
    | some us =>
      have hts := collectVars_eq_some_iff.mp h
      subst hts
      simpa only [fromGraphFormula_rel_base, Term.backTranslate_var] using
        (realize_fromGraphFormula
          (rel (GraphRelation.base R) fun i ↦ Term.var (us i)) v xs).symm
  | _, .imp φ ψ, v, xs => by
    simp [realize_toGraphFormula φ v xs, realize_toGraphFormula ψ v xs]
  | _, .all φ, v, xs => by
    simp only [toGraphFormula_all, realize_all]
    exact forall_congr' fun x ↦ realize_toGraphFormula φ v (Fin.snoc xs x)

/-- Back-translating from `L.graphLanguage` and re-translating via `toGraphFormula` is the exact
identity on `L.graphLanguage.BoundedFormula`. -/
@[simp, grind =] theorem toGraphFormula_fromGraphFormula :
    ∀ {n : ℕ} (ψ : L.graphLanguage.BoundedFormula α n),
      ψ.fromGraphFormula.toGraphFormula = ψ
  | _, .falsum => by simp
  | _, .equal t₁ t₂ => by
    rw [fromGraphFormula_equal, backTranslate_eq_var t₁, backTranslate_eq_var t₂,
      toGraphFormula_varEqual]
    conv_rhs => rw [graphTerm_eq_var t₁, graphTerm_eq_var t₂]
  | _, .rel (.base R) ts => by
    rw [fromGraphFormula_rel_base]
    have hts : (fun i ↦ (ts i).backTranslate) = fun i ↦ Term.var (varOfGraphTerm (ts i)) :=
      funext fun i ↦ backTranslate_eq_var (ts i)
    have hts_gr : ts = fun i ↦ Term.var (varOfGraphTerm (ts i)) :=
      funext fun i ↦ graphTerm_eq_var (ts i)
    rw [hts]
    conv_rhs => rw [hts_gr]
    exact toGraphFormula_rel_var R _
  | _, .rel (@GraphRelation.graph _ k f) ts => by
    rw [fromGraphFormula_rel_graph, backTranslate_eq_var (ts (Fin.last k))]
    have hts : (fun i : Fin k ↦ (ts i.castSucc).backTranslate) =
        fun i : Fin k ↦ Term.var (varOfGraphTerm (ts i.castSucc)) :=
      funext fun i ↦ backTranslate_eq_var (ts i.castSucc)
    rw [hts, toGraphFormula_funcEqual]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using (graphTerm_eq_var (ts (Fin.last k))).symm
    · simpa using (graphTerm_eq_var (ts j.castSucc)).symm
  | _, .imp φ ψ => by simp [toGraphFormula_fromGraphFormula φ, toGraphFormula_fromGraphFormula ψ]
  | _, .all φ => by simp [toGraphFormula_fromGraphFormula φ]

/-- On unnested bounded `L`-formulas, `fromGraphFormula ∘ toGraphFormula` is the exact syntactic
identity. -/
theorem IsUnnested.fromGraphFormula_toGraphFormula {φ : L.BoundedFormula α n}
    (hφ : φ.IsUnnested) : φ.toGraphFormula.fromGraphFormula = φ := by
  induction hφ with
  | falsum => simp
  | of_isUnnestedAtomic ha =>
    rcases ha with ⟨u, v⟩ | ⟨f, us, v⟩ | ⟨R, us⟩
    · simp [Term.bdEqual]
    · simp [Term.bdEqual, toGraphFormula_funcEqual]
    · simp [Relations.boundedFormula, toGraphFormula_rel_var]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

/-- Explicit rank-preserving syntactic bijection between unnested bounded `L`-formulas and bounded
`L.graphLanguage`-formulas. -/
def unnestedFormulaEquiv (L : Language.{u, v}) (α : Type u') (n : ℕ) :
    {φ : L.BoundedFormula α n // φ.IsUnnested} ≃ L.graphLanguage.BoundedFormula α n where
  toFun φ := φ.val.toGraphFormula
  invFun ψ := ⟨ψ.fromGraphFormula, ψ.fromGraphFormula_isUnnested⟩
  left_inv φ := Subtype.ext φ.property.fromGraphFormula_toGraphFormula
  right_inv ψ := toGraphFormula_fromGraphFormula ψ

/-- Applying `unnestedFormulaEquiv` translates an unnested formula via `toGraphFormula`. -/
@[simp, grind =] theorem unnestedFormulaEquiv_apply
    (φ : {φ : L.BoundedFormula α n // φ.IsUnnested}) :
    unnestedFormulaEquiv L α n φ = φ.val.toGraphFormula := by rfl

/-- Applying the inverse of `unnestedFormulaEquiv` back-translates via `fromGraphFormula`. -/
@[simp, grind =] theorem unnestedFormulaEquiv_symm_apply
    (ψ : L.graphLanguage.BoundedFormula α n) :
    ((unnestedFormulaEquiv L α n).symm ψ : L.BoundedFormula α n) = ψ.fromGraphFormula := by rfl

/-- **Hodges's Unnesting Operator**: constructively translates any bounded `L`-formula `φ` into an
unnested bounded `L`-formula `φ.unnest` semantically equivalent to `φ` across all `L`-structures
(empty carriers included). -/
def unnest (φ : L.BoundedFormula α n) : L.BoundedFormula α n :=
  φ.finitaryRelationalize.fromGraphFormula

/-- Every formula produced by `unnest` is unnested. -/
theorem unnest_isUnnested (φ : L.BoundedFormula α n) : φ.unnest.IsUnnested :=
  φ.finitaryRelationalize.fromGraphFormula_isUnnested

/-- **Hodges's Unnesting Theorem**: `φ.unnest` has the exact same realization as `φ` in every
`L`-structure (including empty structures) and under all variable valuations. -/
@[simp, grind =] theorem realize_unnest {M : Type w} [L.Structure M] (φ : L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    φ.unnest.Realize v xs ↔ φ.Realize v xs :=
  (realize_fromGraphFormula φ.finitaryRelationalize v xs).trans
    (realize_finitaryRelationalize φ v xs)

end GraphTranslation

end BoundedFormula

/-! ### Unary successor language and nontrivial unnested-formula witnesses -/

section SuccLanguageWitnesses

/-- Function-symbol family of the unary successor language `succLanguage`, containing a single
unary function symbol `succ`. -/
inductive SuccFunc : ℕ → Type
  /-- The single unary successor function symbol. -/
  | succ : SuccFunc 1

/-- Finite algebraic language `L_succ = {succ}` with one unary function symbol and no relation
symbols. -/
abbrev succLanguage : Language.{0, 0} where
  Functions := SuccFunc
  Relations _ := Empty

/-- Nontrivial `4`-cycle carrier `ℤ/4ℤ` equipped with `succ(x) = x + 1`. -/
@[expose] def SuccModFour : Type := ZMod 4

namespace SuccModFour

/-- Canonical bijection from `SuccModFour` onto `ZMod 4`. -/
@[expose] def toZMod : SuccModFour ≃ ZMod 4 := _root_.Equiv.refl (ZMod 4)

/-- Canonical bijection from `ZMod 4` onto `SuccModFour`. -/
@[expose] def ofZMod : ZMod 4 ≃ SuccModFour := _root_.Equiv.refl (ZMod 4)

/-- Base element `0` of `SuccModFour`. -/
@[expose] def zero : SuccModFour := ofZMod 0

/-- Decidable equality on `SuccModFour`. -/
instance instDecidableEq : DecidableEq SuccModFour := inferInstanceAs (DecidableEq (ZMod 4))

/-- `SuccModFour` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial SuccModFour := ⟨ofZMod 0, ofZMod 1, by decide⟩

/-- `SuccModFour` is finite. -/
instance instFinite : Finite SuccModFour := inferInstanceAs (Finite (ZMod 4))

/-- Canonical `succLanguage`-structure on `SuccModFour` interpreting `succ` as `x ↦ x + 1`. -/
instance instStructureSuccLanguage : succLanguage.Structure SuccModFour where
  funMap | .succ, xs => ofZMod (toZMod (xs 0) + 1)
  RelMap r := r.elim

/-- In `SuccModFour`, the successor function symbol `SuccFunc.succ` adds `1` modulo `4`. -/
@[simp, grind =] theorem funMap_succ (xs : Fin 1 → SuccModFour) :
    Structure.funMap (L := succLanguage) SuccFunc.succ xs = ofZMod (toZMod (xs 0) + 1) := rfl

end SuccModFour

/-- Unnested atomic `succLanguage`-formula `succ(x₀) = x₀` in `1` bound variable. -/
@[expose] def succFixedFormula : succLanguage.BoundedFormula Empty 1 :=
  (Term.func (L := succLanguage) SuccFunc.succ
    fun i : Fin 1 ↦ Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr 0))

/-- Nested quantifier-rank-`0` `succLanguage`-formula `succ(succ(x₀)) = x₀` in `1` bound
variable. -/
@[expose] def succTwiceEqFormula : succLanguage.BoundedFormula Empty 1 :=
  (Term.func (L := succLanguage) SuccFunc.succ fun j : Fin 1 ↦
    Term.func (L := succLanguage) SuccFunc.succ
      fun i : Fin 1 ↦ Term.var (Sum.inr (i + j))).bdEqual (Term.var (Sum.inr 0))

/-- `succFixedFormula` is unnested atomic. -/
theorem isUnnestedAtomic_succFixedFormula : succFixedFormula.IsUnnestedAtomic :=
  BoundedFormula.IsUnnestedAtomic.funcEqual (L := succLanguage) SuccFunc.succ
    (fun i : Fin 1 ↦ Sum.inr i) (Sum.inr 0)

/-- `succFixedFormula` is unnested. -/
theorem isUnnested_succFixedFormula : succFixedFormula.IsUnnested :=
  isUnnestedAtomic_succFixedFormula.isUnnested

/-- Definitional unfolding of `FirstOrder.Language.succFixedFormula`. -/
theorem succFixedFormula_def : succFixedFormula = (Term.func (L := succLanguage) SuccFunc.succ
    fun i : Fin 1 ↦ Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr 0)) := rfl

/-- Definitional unfolding of `FirstOrder.Language.succTwiceEqFormula`. -/
theorem succTwiceEqFormula_def : succTwiceEqFormula = (Term.func (L := succLanguage) SuccFunc.succ
    fun j : Fin 1 ↦ Term.func (L := succLanguage) SuccFunc.succ
      fun i : Fin 1 ↦ Term.var (Sum.inr (i + j))).bdEqual (Term.var (Sum.inr 0)) := rfl

/-- Realization of `succTwiceEqFormula` on a `1`-tuple tests `succ(succ(xs 0)) = xs 0`. -/
@[simp, grind =] theorem realize_succTwiceEqFormula {M : Type*} [succLanguage.Structure M]
    (xs : Fin 1 → M) :
    succTwiceEqFormula.Realize Empty.elim xs ↔
      Structure.funMap (L := succLanguage) SuccFunc.succ
        (fun j : Fin 1 ↦ Structure.funMap (L := succLanguage) SuccFunc.succ
          fun i : Fin 1 ↦ xs (i + j)) = xs 0 := by
  simp [succTwiceEqFormula, Term.bdEqual, BoundedFormula.Realize]

/-- `succTwiceEqFormula` has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_succTwiceEqFormula :
    succTwiceEqFormula.quantifierRank = 0 := rfl

/-- `succTwiceEqFormula` is not unnested atomic because its left-hand side nests `succ` twice. -/
theorem not_isUnnestedAtomic_succTwiceEqFormula : ¬ succTwiceEqFormula.IsUnnestedAtomic := by
  intro h
  rcases BoundedFormula.isUnnestedAtomic_iff.mp h with
    ⟨_, _, huv⟩ | ⟨_, f, _, _, hf⟩ | ⟨_, R, _, _⟩
  · simp [succTwiceEqFormula, Term.bdEqual] at huv
  · cases f
    injection hf with _ t₁_eq _
    injection t₁_eq with _ _ hargs
    have h0 := congr_fun hargs 0
    simp at h0
  · exact R.elim

/-- `succTwiceEqFormula` is not unnested. -/
theorem not_isUnnested_succTwiceEqFormula : ¬ succTwiceEqFormula.IsUnnested := by
  intro h
  rcases h with _ | ha
  exact not_isUnnestedAtomic_succTwiceEqFormula ha

/-- Positive and negative `[Nontrivial]` witnesses for `IsUnnestedAtomic` and `IsUnnested`. -/
theorem exists_nontrivial_isUnnested_witnesses :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ_pos φ_neg : L.BoundedFormula Empty 1),
      φ_pos.IsUnnestedAtomic ∧ φ_pos.IsUnnested ∧
      ¬ φ_neg.IsUnnestedAtomic ∧ ¬ φ_neg.IsUnnested :=
  ⟨succLanguage, SuccModFour, inferInstance, inferInstance, succFixedFormula, succTwiceEqFormula,
    isUnnestedAtomic_succFixedFormula, isUnnested_succFixedFormula,
    not_isUnnestedAtomic_succTwiceEqFormula, not_isUnnested_succTwiceEqFormula⟩

end SuccLanguageWitnesses

end FirstOrder.Language
