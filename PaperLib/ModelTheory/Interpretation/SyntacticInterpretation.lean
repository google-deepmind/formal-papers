module

public import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Syntactic Interpretations, Quotient Structures, and Formula Reduction

This module formalizes one-dimensional syntactic interpretations
(`FirstOrder.Language.SyntacticInterpretation`), interpreted domains and quotients
(`FirstOrder.Language.SyntacticInterpretation.InterpretedDomain`,
`FirstOrder.Language.SyntacticInterpretation.InterpretedQuotient`), semantic interpretation
(`FirstOrder.Language.SyntacticInterpretation.Interprets`) together with induced quotient
structures and first-order isomorphisms
(`FirstOrder.Language.SyntacticInterpretation.Interprets.quotientStructure`,
`FirstOrder.Language.SyntacticInterpretation.Interprets.quotientIso`), quantifier-free syntactic
interpretations (`FirstOrder.Language.SyntacticInterpretation.IsQF`), and recursive term-graph,
tuple, formula, and sentence pullbacks
(`FirstOrder.Language.SyntacticInterpretation.termFormulaEx`,
`FirstOrder.Language.SyntacticInterpretation.termFormulaAll`,
`FirstOrder.Language.SyntacticInterpretation.tupleFormulaEx`,
`FirstOrder.Language.SyntacticInterpretation.tupleFormulaAll`,
`FirstOrder.Language.SyntacticInterpretation.translateFormula`,
`FirstOrder.Language.SyntacticInterpretation.translateSentence`) with semantic reduction.

## Main declarations

- `FirstOrder.Language.SyntacticInterpretation`,
  `FirstOrder.Language.SyntacticInterpretation.InterpretedDomain`,
  `FirstOrder.Language.SyntacticInterpretation.InterpretedQuotient`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.quotientStructure`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.quotientIso`: one-dimensional syntactic
  interpretations, interpreted quotients, and induced first-order structures.
- `FirstOrder.Language.SyntacticInterpretation.id`,
  `FirstOrder.Language.SyntacticInterpretation.IsQF`,
  `FirstOrder.Language.SyntacticInterpretation.natCastRingTerm`,
  `FirstOrder.Language.SyntacticInterpretation.mulNatRingInterp`: identity and $k$-annihilator ring
  quotient quantifier-free syntactic interpretations.
- `FirstOrder.Language.SyntacticInterpretation.termFormulaEx`,
  `FirstOrder.Language.SyntacticInterpretation.termFormulaAll`,
  `FirstOrder.Language.SyntacticInterpretation.tupleFormulaEx`,
  `FirstOrder.Language.SyntacticInterpretation.tupleFormulaAll`,
  `FirstOrder.Language.SyntacticInterpretation.translateFormula`,
  `FirstOrder.Language.SyntacticInterpretation.translateSentence`,
  `FirstOrder.Language.SyntacticInterpretation.realize_translateFormula_iff`,
  `FirstOrder.Language.SyntacticInterpretation.realize_translateSentence_iff`: recursive term-graph
  unfolding, formula and sentence pullback, and fundamental semantic reduction.
-/
@[expose] public section

section SyntacticInterpretationsAndQuotient

/- Explicit universes `u`, `v`, `u'`, `v'`, `w`, and `w'` allow `L`, `L'`, `M`, and `N` to vary
in independent universe levels. -/
universe u v u' v' w w'

namespace FirstOrder.Language
open BoundedFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {M : Type w} {N : Type w'}
variable {α γ : Type*} {k m : ℕ}

/-- A $1$-dimensional *syntactic interpretation* (`SyntacticInterpretation L L'`) of a target
language $L'$ inside a source language $L$. -/
@[ext]
structure SyntacticInterpretation (L : Language.{u, v}) (L' : Language.{u', v'}) where
  /-- The domain formula $\psi_{\mathrm{dom}}(x)$ in one free variable `Fin 1`. -/
  domFormula : L.BoundedFormula (Fin 1) 0
  /-- The definable equality formula $\psi_=(x_0, x_1)$ in two free variables `Fin 2`. -/
  eqFormula : L.BoundedFormula (Fin 2) 0
  /-- The function-graph formula $\psi_f(\bar{z}, y)$ in free variables `Fin m ⊕ Fin 1`. -/
  funFormula : ∀ {m : ℕ}, L'.Functions m → L.BoundedFormula (Fin m ⊕ Fin 1) 0
  /-- The relation formula $\psi_R(\bar{z})$ in free variables `Fin m`. -/
  relFormula : ∀ {m : ℕ}, L'.Relations m → L.BoundedFormula (Fin m) 0

namespace SyntacticInterpretation

/-- The canonical identity syntactic interpretation of a language $L$ in itself. -/
def id (L : Language.{u, v}) : L.SyntacticInterpretation L where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula f :=
    Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i))) =' Term.var (Sum.inl (Sum.inr 0))
  relFormula R := Relations.boundedFormula R (fun i ↦ Term.var (Sum.inl i))

/-- Definitional unfolding of `SyntacticInterpretation.id`. -/
lemma id_def (L : Language.{u, v}) :
    SyntacticInterpretation.id L =
      { domFormula := ⊤
        eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
        funFormula := fun f ↦
          Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i))) =' Term.var (Sum.inl (Sum.inr 0))
        relFormula := fun R ↦ Relations.boundedFormula R (fun i ↦ Term.var (Sum.inl i)) } := rfl

/-- The domain formula of `SyntacticInterpretation.id L` is `⊤`. -/
@[simp, grind =] lemma id_domFormula : (SyntacticInterpretation.id L).domFormula = ⊤ := rfl

/-- The equality formula of `SyntacticInterpretation.id L` is syntactic equality of free variables
`0` and `1`. -/
@[simp, grind =] lemma id_eqFormula :
    (SyntacticInterpretation.id L).eqFormula =
      (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := rfl

/-- The function-graph formula of `SyntacticInterpretation.id L` for `f` equates `f` applied to the
input variables with the output variable. -/
@[simp, grind =] lemma id_funFormula {m : ℕ} (f : L.Functions m) :
    (SyntacticInterpretation.id L).funFormula f =
      (Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i))) ='
        Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- The relation formula of `SyntacticInterpretation.id L` for `R` is the atomic relation formula
applied to the free variables. -/
@[simp, grind =] lemma id_relFormula {m : ℕ} (R : L.Relations m) :
    (SyntacticInterpretation.id L).relFormula R =
      Relations.boundedFormula R (fun i ↦ Term.var (Sum.inl i)) := rfl

/-- Predicate `IsQF I` asserting that all defining formulas of `I` are quantifier-free. -/
def IsQF (I : L.SyntacticInterpretation L') : Prop :=
  I.domFormula.IsQF ∧ I.eqFormula.IsQF ∧
    (∀ {r : ℕ} (f : L'.Functions r), (I.funFormula f).IsQF) ∧
    (∀ {r : ℕ} (R : L'.Relations r), (I.relFormula R).IsQF)

/-- Unfolds `I.IsQF` into quantifier-freeness of each defining formula of `I`. -/
@[grind =] lemma isQF_iff (I : L.SyntacticInterpretation L') :
    I.IsQF ↔ I.domFormula.IsQF ∧ I.eqFormula.IsQF ∧
      (∀ {r : ℕ} (f : L'.Functions r), (I.funFormula f).IsQF) ∧
      (∀ {r : ℕ} (R : L'.Relations r), (I.relFormula R).IsQF) := Iff.rfl

/-- Under `I.IsQF`, the domain formula `I.domFormula` is quantifier-free. -/
lemma IsQF.dom_isQF {I : L.SyntacticInterpretation L'} (h : I.IsQF) : I.domFormula.IsQF := h.1

/-- Under `I.IsQF`, the equality formula `I.eqFormula` is quantifier-free. -/
lemma IsQF.eq_isQF {I : L.SyntacticInterpretation L'} (h : I.IsQF) : I.eqFormula.IsQF := h.2.1

/-- Under `I.IsQF`, every function-graph formula `I.funFormula f` is quantifier-free. -/
lemma IsQF.fun_isQF {I : L.SyntacticInterpretation L'} (h : I.IsQF) {r : ℕ} (f : L'.Functions r) :
    (I.funFormula f).IsQF := h.2.2.1 f

/-- Under `I.IsQF`, every relation formula `I.relFormula R` is quantifier-free. -/
lemma IsQF.rel_isQF {I : L.SyntacticInterpretation L'} (h : I.IsQF) {r : ℕ} (R : L'.Relations r) :
    (I.relFormula R).IsQF := h.2.2.2 R

/-- All defining formulas of the identity syntactic interpretation `SyntacticInterpretation.id L`
are quantifier-free (`SyntacticInterpretation.IsQF`). -/
lemma isQF_id : (SyntacticInterpretation.id L).IsQF :=
  ⟨BoundedFormula.IsQF.falsum.not,
   BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
   fun _ ↦ BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
   fun _ ↦ BoundedFormula.IsQF.of_isAtomic (IsAtomic.rel _ _)⟩

/-- Closed numeral term in `Language.ring` representing the natural number `n` via iterated
addition of `1`. -/
def natCastRingTerm {α : Type*} : ℕ → Language.ring.Term α
  | 0 => 0
  | n + 1 => natCastRingTerm n + 1

/-- The closed ring numeral term `natCastRingTerm 0` is `0`. -/
@[simp, grind =] lemma natCastRingTerm_zero {α : Type*} :
    (natCastRingTerm 0 : Language.ring.Term α) = 0 := rfl

/-- The closed ring numeral term `natCastRingTerm (n + 1)` unfolds to `natCastRingTerm n + 1`. -/
@[grind =] lemma natCastRingTerm_succ {α : Type*} (n : ℕ) :
    (natCastRingTerm (n + 1) : Language.ring.Term α) = natCastRingTerm n + 1 := rfl

/-- Realizing `natCastRingTerm n` in any compatible ring structure evaluates to `(n : R)`. -/
@[simp, grind =]
lemma realize_natCastRingTerm {R : Type*} [AddMonoidWithOne R] [Mul R] [Neg R]
    [_root_.FirstOrder.Ring.CompatibleRing R] {α : Type*} (n : ℕ) (v : α → R) :
    (natCastRingTerm n).realize v = (n : R) := by
  induction n with
  | zero => simp
  | succ n ih => rw [natCastRingTerm_succ]; simp [ih]

/-- Quantifier-free syntactic interpretation of `Language.ring` in itself identifying elements
whose products with the closed numeral `natCastRingTerm k` are equal (`k * x₀ = k * x₁`). -/
def mulNatRingInterp (k : ℕ) : Language.ring.SyntacticInterpretation Language.ring where
  domFormula := ⊤
  eqFormula :=
    (natCastRingTerm k * Term.var (Sum.inl 0)) =' (natCastRingTerm k * Term.var (Sum.inl 1))
  funFormula f :=
    (natCastRingTerm k * Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i)))) ='
      (natCastRingTerm k * Term.var (Sum.inl (Sum.inr 0)))
  relFormula R := R.elim

/-- Definitional unfolding of `mulNatRingInterp k`. -/
lemma mulNatRingInterp_def (k : ℕ) :
    mulNatRingInterp k =
      { domFormula := ⊤
        eqFormula :=
          (natCastRingTerm k * Term.var (Sum.inl 0)) ='
            (natCastRingTerm k * Term.var (Sum.inl 1))
        funFormula := fun f ↦
          (natCastRingTerm k * Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i)))) ='
            (natCastRingTerm k * Term.var (Sum.inl (Sum.inr 0)))
        relFormula := fun R ↦ R.elim } := rfl

/-- The domain formula of `mulNatRingInterp k` is `⊤`. -/
@[simp, grind =] lemma mulNatRingInterp_domFormula (k : ℕ) :
    (mulNatRingInterp k).domFormula = ⊤ := rfl

/-- The equality formula of `mulNatRingInterp k` expresses `k * x₀ = k * x₁`. -/
@[simp, grind =] lemma mulNatRingInterp_eqFormula (k : ℕ) :
    (mulNatRingInterp k).eqFormula =
      ((natCastRingTerm k * Term.var (Sum.inl 0)) ='
        (natCastRingTerm k * Term.var (Sum.inl 1))) := rfl

/-- The function-graph formula of `mulNatRingInterp k` for `f` equates `k * f(x̄)` with `k * y`. -/
@[simp, grind =] lemma mulNatRingInterp_funFormula (k : ℕ) {m : ℕ} (f : Language.ring.Functions m) :
    (mulNatRingInterp k).funFormula f =
      ((natCastRingTerm k * Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inl i)))) ='
        (natCastRingTerm k * Term.var (Sum.inl (Sum.inr 0)))) := rfl

/-- The relation formula of `mulNatRingInterp k` eliminates the empty relation family of
`Language.ring`. -/
@[simp, grind =] lemma mulNatRingInterp_relFormula (k : ℕ) {m : ℕ} (R : Language.ring.Relations m) :
    (mulNatRingInterp k).relFormula R = R.elim := rfl

/-- All defining formulas of `mulNatRingInterp k` are quantifier-free. -/
lemma isQF_mulNatRingInterp (k : ℕ) : (mulNatRingInterp k).IsQF :=
  ⟨BoundedFormula.IsQF.falsum.not,
   BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
   fun _ ↦ BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
   fun R ↦ R.elim⟩

private lemma comp_termSub (v : γ → M) (y : M) (zs : Fin m → M) (i : Fin m) :
    (Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ y)) zs ∘
      Sum.elim (fun x : γ ↦ Sum.inl (Sum.inl x)) (fun _ : Fin 1 ↦ Sum.inr i)) =
    Sum.elim v (fun _ : Fin 1 ↦ zs i) := by ext u; rcases u with u | _ <;> rfl

private lemma comp_funSub (v : γ → M) (y : M) (zs : Fin m → M) :
    (Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ y)) zs ∘
      Sum.elim (fun i : Fin m ↦ Sum.inr i) (fun _ : Fin 1 ↦ Sum.inl (Sum.inr 0))) =
    Sum.elim zs (fun _ : Fin 1 ↦ y) := by ext u; rcases u with u | _ <;> rfl

private lemma comp_tupleSub {r : ℕ} (v : γ → M) (zs : Fin r → M) (i : Fin r) :
    (Sum.elim v zs ∘ Sum.elim (Sum.inl : γ → γ ⊕ Fin r) (fun _ : Fin 1 ↦ Sum.inr i)) =
    Sum.elim v (fun _ : Fin 1 ↦ zs i) := by ext u; rcases u with u | _ <;> rfl

section DomainAndCoordinateDefs

variable (I : L.SyntacticInterpretation L')

/-- The interpreted domain subset $D_I(M) = \{a \in M \mid M \models \psi_{\mathrm{dom}}[a]\}$
in $M$. -/
def domSet (M : Type w) [L.Structure M] : Set M :=
  {a : M | I.domFormula.Realize (fun _ ↦ a) default}

/-- Definitional unfolding of `I.domSet M`. -/
lemma domSet_def (M : Type w) [L.Structure M] :
    I.domSet M = {a : M | I.domFormula.Realize (fun _ ↦ a) default} := rfl

/-- The interpreted domain subtype $D_I(M)$ of an $L$-structure $M$. -/
abbrev InterpretedDomain (M : Type w) [L.Structure M] : Type w := I.domSet M

/-- The binary relation $E_I(M)$ defined on `I.InterpretedDomain M` by `I.eqFormula`. -/
def EquivRel (M : Type w) [L.Structure M] (x y : I.InterpretedDomain M) : Prop :=
  I.eqFormula.Realize (Fin.cases x.val (fun _ ↦ y.val)) default

/-- The `Setoid` on `I.InterpretedDomain M` induced by an equivalence proof for `I.EquivRel M`. -/
def interpretedSetoid (M : Type w) [L.Structure M] (heq : Equivalence (I.EquivRel M)) :
    Setoid (I.InterpretedDomain M) := ⟨I.EquivRel M, heq⟩

/-- Definitional unfolding of `I.interpretedSetoid M heq`. -/
lemma interpretedSetoid_def (M : Type w) [L.Structure M] (heq : Equivalence (I.EquivRel M)) :
    I.interpretedSetoid M heq = ⟨I.EquivRel M, heq⟩ := rfl

/-- The relation of `I.interpretedSetoid M heq` is `I.EquivRel M`. -/
@[simp] lemma interpretedSetoid_r (M : Type w) [L.Structure M] (heq : Equivalence (I.EquivRel M)) :
    (I.interpretedSetoid M heq).r = I.EquivRel M := rfl

/-- The interpreted quotient carrier $D_I(M) / E_I(M)$ associated to `heq`. -/
abbrev InterpretedQuotient (M : Type w) [L.Structure M] (heq : Equivalence (I.EquivRel M)) :
    Type w := Quotient (I.interpretedSetoid M heq)

/-- The canonical quotient projection $D_I(M) \to D_I(M) / E_I(M)$. -/
def quotientMk {M : Type w} [L.Structure M] (heq : Equivalence (I.EquivRel M))
    (x : I.InterpretedDomain M) : I.InterpretedQuotient M heq :=
  Quotient.mk (I.interpretedSetoid M heq) x

/-- Definitional unfolding of `I.quotientMk heq x`. -/
lemma quotientMk_def {M : Type w} [L.Structure M] (heq : Equivalence (I.EquivRel M))
    (x : I.InterpretedDomain M) :
    I.quotientMk heq x = Quotient.mk (I.interpretedSetoid M heq) x := rfl

/-- Two domain elements have equal images under `I.quotientMk heq` if and only if they satisfy
`I.EquivRel M`. -/
@[simp, grind =]
lemma quotientMk_eq_iff {M : Type w} [L.Structure M] (heq : Equivalence (I.EquivRel M))
    {x y : I.InterpretedDomain M} :
    I.quotientMk heq x = I.quotientMk heq y ↔ I.EquivRel M x y := Quotient.eq

/-- The $1$-dimensional coordinate interpretation associated to `I` and `π : M → N`. -/
def toCoordinateInterpretation (M : Type w) [L.Structure M] (π : M → N) :
    L.CoordinateInterpretation M N 1 :=
  ⟨{x : Fin 1 → M | x 0 ∈ I.domSet M}, fun x ↦ π (x 0)⟩

/-- Definitional unfolding of `I.toCoordinateInterpretation M π`. -/
lemma toCoordinateInterpretation_def (M : Type w) [L.Structure M] (π : M → N) :
    I.toCoordinateInterpretation M π =
      ⟨{x : Fin 1 → M | x 0 ∈ I.domSet M}, fun x ↦ π (x 0)⟩ := rfl

/-- The domain of `I.toCoordinateInterpretation M π` consists of `1`-tuples in `I.domSet M`. -/
@[simp, grind =] lemma toCoordinateInterpretation_domain (M : Type w) [L.Structure M] (π : M → N) :
    (I.toCoordinateInterpretation M π).domain = {x : Fin 1 → M | x 0 ∈ I.domSet M} := rfl

/-- `I.toCoordinateInterpretation M π` maps a `1`-tuple `x` to `π (x 0)`. -/
@[simp, grind =] lemma toCoordinateInterpretation_interpFun (M : Type w) [L.Structure M]
    (π : M → N) (x : Fin 1 → M) : (I.toCoordinateInterpretation M π).interpFun x = π (x 0) := rfl

/-- Semantic interpretation relation (`I.Interprets M N π`) asserting that the syntactic
interpretation `I : L.SyntacticInterpretation L'` interprets the $L'$-structure $N$ inside the
$L$-structure $M$ along the projection $\pi : M \to N$. -/
def Interprets (M : Type w) [L.Structure M] (N : Type w') [L'.Structure N]
    (π : M → N) : Prop :=
  (∀ b : N, ∃ a ∈ I.domSet M, π a = b) ∧
  (∀ {a₁ a₂ : M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
    (I.eqFormula.Realize (Fin.cases a₁ (fun _ ↦ a₂)) default ↔ π a₁ = π a₂)) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → M) (y : M),
    (∀ i, zs i ∈ I.domSet M) → y ∈ I.domSet M →
      ((I.funFormula f).Realize (Sum.elim zs (fun _ ↦ y)) default ↔
        Structure.funMap f (π ∘ zs) = π y)) ∧
  (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → M),
    (∀ i, zs i ∈ I.domSet M) →
      ((I.relFormula R).Realize zs default ↔ Structure.RelMap R (π ∘ zs)))

end DomainAndCoordinateDefs

section InterpretationAndQuotient

variable [L.Structure M]
variable (I : L.SyntacticInterpretation L')

/-- Membership `a ∈ I.domSet M` holds iff `I.domFormula` holds at `a`. -/
@[simp, grind =] lemma mem_domSet_iff {a : M} :
    a ∈ I.domSet M ↔ I.domFormula.Realize (fun _ ↦ a) default := Iff.rfl

/-- `I.EquivRel M x y` holds iff `I.eqFormula` holds at `(x.1, y.1)`. -/
@[simp, grind =] lemma equivRel_iff (x y : I.InterpretedDomain M) :
    I.EquivRel M x y ↔ I.eqFormula.Realize (Fin.cases x.val (fun _ ↦ y.val)) default := Iff.rfl

variable [L'.Structure N]
/-- Unfolds `I.Interprets M N π` into surjectivity and definability of equality, functions, and
relations on `I.domSet M`. -/
@[grind =]
lemma interprets_iff {π : M → N} :
    I.Interprets M N π ↔
      (∀ b : N, ∃ a ∈ I.domSet M, π a = b) ∧
      (∀ {a₁ a₂ : M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
        (I.eqFormula.Realize (Fin.cases a₁ (fun _ ↦ a₂)) default ↔ π a₁ = π a₂)) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → M) (y : M),
        (∀ i, zs i ∈ I.domSet M) → y ∈ I.domSet M →
          ((I.funFormula f).Realize (Sum.elim zs (fun _ ↦ y)) default ↔
            Structure.funMap f (π ∘ zs) = π y)) ∧
      (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → M), (∀ i, zs i ∈ I.domSet M) →
        ((I.relFormula R).Realize zs default ↔ Structure.RelMap R (π ∘ zs))) := Iff.rfl

variable {I}

/-- Under `I.Interprets M N π`, `π` restricts surjectively from `I.domSet M` onto `N`. -/
lemma Interprets.surjOn_dom {π : M → N} (hI : I.Interprets M N π) (b : N) :
    ∃ a ∈ I.domSet M, π a = b := hI.1 b

/-- Under `I.Interprets M N π`, `I.eqFormula` defines the equality kernel of `π` on
`I.domSet M`. -/
lemma Interprets.eqFormula_iff {π : M → N} (hI : I.Interprets M N π) {a₁ a₂ : M}
    (ha₁ : a₁ ∈ I.domSet M) (ha₂ : a₂ ∈ I.domSet M) :
    I.eqFormula.Realize (Fin.cases a₁ (fun _ ↦ a₂)) default ↔ π a₁ = π a₂ := hI.2.1 ha₁ ha₂

/-- Under `I.Interprets M N π`, `I.funFormula f` defines the pullback graph of `f` on
`I.domSet M`. -/
lemma Interprets.funFormula_iff {π : M → N} (hI : I.Interprets M N π)
    {m : ℕ} (f : L'.Functions m) (zs : Fin m → M) (y : M)
    (hzs : ∀ i, zs i ∈ I.domSet M) (hy : y ∈ I.domSet M) :
    (I.funFormula f).Realize (Sum.elim zs (fun _ ↦ y)) default ↔
      Structure.funMap f (π ∘ zs) = π y := hI.2.2.1 f zs y hzs hy

/-- Under `I.Interprets M N π`, `I.relFormula R` defines the pullback of `R` on `I.domSet M`. -/
lemma Interprets.relFormula_iff {π : M → N} (hI : I.Interprets M N π)
    {m : ℕ} (R : L'.Relations m) (zs : Fin m → M) (hzs : ∀ i, zs i ∈ I.domSet M) :
    (I.relFormula R).Realize zs default ↔ Structure.RelMap R (π ∘ zs) := hI.2.2.2 R zs hzs

/-- Under `I.Interprets M N π`, `I.EquivRel M x y` holds iff `π x.1 = π y.1`. -/
lemma Interprets.equivRel_iff {π : M → N} (hI : I.Interprets M N π)
    (x y : I.InterpretedDomain M) :
    I.EquivRel M x y ↔ π x.val = π y.val := hI.eqFormula_iff x.property y.property

/-- Under `hI : I.Interprets M N π`, `I.EquivRel M` is an equivalence relation on
`I.InterpretedDomain M`. -/
theorem Interprets.equivalence_equivRel {π : M → N} (hI : I.Interprets M N π) :
    Equivalence (I.EquivRel M) where
  refl x := (hI.equivRel_iff x x).mpr rfl
  symm {x y} h := (hI.equivRel_iff y x).mpr ((hI.equivRel_iff x y).mp h).symm
  trans {x y z} hxy hyz :=
    (hI.equivRel_iff x z).mpr (((hI.equivRel_iff x y).mp hxy).trans ((hI.equivRel_iff y z).mp hyz))

/-- Under `hI : I.Interprets M N π`, quotient classes of `x` and `y` agree iff `π x.1 = π y.1`. -/
lemma Interprets.quotientMk_eq_iff {π : M → N} (hI : I.Interprets M N π)
    (x y : I.InterpretedDomain M) :
    I.quotientMk hI.equivalence_equivRel x = I.quotientMk hI.equivalence_equivRel y ↔
      π x.val = π y.val := Quotient.eq.trans (hI.equivRel_iff x y)

/-- The canonical bijection between `I.InterpretedQuotient M hI.equivalence_equivRel` and $N$. -/
noncomputable def Interprets.quotientEquiv {π : M → N} (hI : I.Interprets M N π) :
    I.InterpretedQuotient M hI.equivalence_equivRel ≃ N :=
  Equiv.ofBijective
    (Quotient.lift (fun x : I.InterpretedDomain M ↦ π x.val)
      (fun x y hxy ↦ (hI.equivRel_iff x y).mp hxy))
    ⟨Quotient.ind₂ fun x y hxy ↦ (hI.quotientMk_eq_iff x y).mpr hxy,
     fun b ↦ by
       obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom b
       exact ⟨I.quotientMk hI.equivalence_equivRel ⟨a, ha⟩, rfl⟩⟩

/-- `hI.quotientEquiv` maps the equivalence class of `x` to `π x.1`. -/
@[simp, grind =] lemma Interprets.quotientEquiv_mk {π : M → N} (hI : I.Interprets M N π)
    (x : I.InterpretedDomain M) :
    hI.quotientEquiv (I.quotientMk hI.equivalence_equivRel x) = π x.val := rfl

/-- The inverse of `hI.quotientEquiv` maps `π x.1` to the equivalence class of `x`. -/
@[simp] lemma Interprets.quotientEquiv_symm_apply {π : M → N} (hI : I.Interprets M N π)
    (x : I.InterpretedDomain M) :
    hI.quotientEquiv.symm (π x.val) = I.quotientMk hI.equivalence_equivRel x :=
  hI.quotientEquiv.symm_apply_eq.mpr rfl

/-- The induced $L'$-structure on `I.InterpretedQuotient M hI.equivalence_equivRel` transported
from $N$ along `hI.quotientEquiv`. -/
@[instance_reducible]
noncomputable def Interprets.quotientStructure {π : M → N} (hI : I.Interprets M N π) :
    L'.Structure (I.InterpretedQuotient M hI.equivalence_equivRel) where
  funMap f xs := hI.quotientEquiv.symm (Structure.funMap f (hI.quotientEquiv ∘ xs))
  RelMap R xs := Structure.RelMap R (hI.quotientEquiv ∘ xs)

/-- The canonical first-order $L'$-isomorphism between
`I.InterpretedQuotient M hI.equivalence_equivRel` and $N$. -/
noncomputable def Interprets.quotientIso {π : M → N} (hI : I.Interprets M N π) :
    @Language.Equiv L' (I.InterpretedQuotient M hI.equivalence_equivRel) N
      hI.quotientStructure ‹_› :=
  let : L'.Structure (I.InterpretedQuotient M hI.equivalence_equivRel) := hI.quotientStructure
  { toEquiv := hI.quotientEquiv
    map_fun' := fun _ _ ↦ hI.quotientEquiv.apply_symm_apply _
    map_rel' := fun _ _ ↦ Iff.rfl }

/-- `hI.quotientIso` maps the equivalence class of `x` to `π x.1`. -/
@[simp, grind =] lemma Interprets.quotientIso_apply {π : M → N} (hI : I.Interprets M N π)
    (x : I.InterpretedDomain M) :
    @Language.Equiv.toEquiv L' _ N hI.quotientStructure _ hI.quotientIso
      (I.quotientMk hI.equivalence_equivRel x) = π x.val := rfl

/-- The inverse of `hI.quotientIso` maps `π x.1` to the equivalence class of `x`. -/
@[simp] lemma Interprets.quotientIso_symm_apply {π : M → N} (hI : I.Interprets M N π)
    (x : I.InterpretedDomain M) :
    (@Language.Equiv.toEquiv L' _ N hI.quotientStructure _ hI.quotientIso).symm (π x.val) =
      I.quotientMk hI.equivalence_equivRel x := hI.quotientEquiv_symm_apply x

/-- If `hI : I.Interprets M N π`, then the associated coordinate interpretation
`I.toCoordinateInterpretation M π` is surjective on its domain. -/
lemma Interprets.isSurjectiveOnDomain {π : M → N} (hI : I.Interprets M N π) :
    (I.toCoordinateInterpretation M π).IsSurjectiveOnDomain := by
  intro b; obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom b; exact ⟨fun _ ↦ a, Set.mem_ofPred.mpr ha, rfl⟩

/-- Every element of $M$ belongs to the domain `domSet` of the identity syntactic interpretation
`SyntacticInterpretation.id L`. -/
lemma mem_domSet_id (a : M) : a ∈ (SyntacticInterpretation.id L).domSet M := by simp

end InterpretationAndQuotient

/-- The interpreted domain of `SyntacticInterpretation.id L` in `M` is `Set.univ`. -/
@[simp, grind =] lemma domSet_id (M : Type w) [L.Structure M] :
    (SyntacticInterpretation.id L).domSet M = Set.univ := Set.eq_univ_of_forall mem_domSet_id

/-- The identity syntactic interpretation `SyntacticInterpretation.id L` interprets any
$L$-structure $M$ in itself along `_root_.id : M → M`. -/
theorem interprets_id (M : Type w) [L.Structure M] :
    (SyntacticInterpretation.id L).Interprets M M _root_.id :=
  ⟨fun b ↦ ⟨b, mem_domSet_id b, rfl⟩,
   fun _ _ ↦ by
     simp only [id_eqFormula, realize_bdEqual, Term.realize_var, Sum.elim_inl, Fin.cases_zero,
       id_eq]; rfl,
   fun _ _ _ _ _ ↦ by simp [Term.realize],
   fun _ _ _ ↦ by simp⟩

/-- Existential term-graph formula $\theta^{\exists}_t(\bar{x}, y)$ (`termFormulaEx I t`) for an
$L'$-term `t : L'.Term γ`, constructed by structural recursion on `t`. -/
def termFormulaEx (I : L.SyntacticInterpretation L') :
    L'.Term γ → L.BoundedFormula (γ ⊕ Fin 1) 0
  | Term.var x =>
    relabelVars (Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inl (Sum.inr 0))) I.eqFormula
  | Term.func (l := m) f ts =>
    (listInf (List.ofFn fun i : Fin m ↦
        relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
          relabelVars (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
            (I.termFormulaEx (ts i))) ⊓
      relabelVars (Sum.elim (fun i ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
        (I.funFormula f)).exs

/-- Unfolds `I.termFormulaEx` on a variable term `Term.var x`. -/
@[simp, grind =] lemma termFormulaEx_var (I : L.SyntacticInterpretation L') (x : γ) :
    I.termFormulaEx (Term.var x) =
      relabelVars (Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inl (Sum.inr 0))) I.eqFormula :=
  rfl

/-- Unfolds `I.termFormulaEx` on a function application `Term.func f ts`. -/
@[simp, grind =] lemma termFormulaEx_func (I : L.SyntacticInterpretation L') {m : ℕ}
    (f : L'.Functions m) (ts : Fin m → L'.Term γ) :
    I.termFormulaEx (Term.func f ts) =
      (listInf (List.ofFn fun i : Fin m ↦
          relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
            relabelVars (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
              (I.termFormulaEx (ts i))) ⊓
        relabelVars (Sum.elim (fun i ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
          (I.funFormula f)).exs := rfl

/-- Universal term-graph formula $\theta^{\forall}_t(\bar{x}, y)$ (`termFormulaAll I t`) for an
$L'$-term `t : L'.Term γ`. -/
def termFormulaAll (I : L.SyntacticInterpretation L') :
    L'.Term γ → L.BoundedFormula (γ ⊕ Fin 1) 0
  | Term.var x =>
    relabelVars (Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inl (Sum.inr 0))) I.eqFormula
  | Term.func (l := m) f ts =>
    (listInf (List.ofFn fun i : Fin m ↦
        relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
          relabelVars (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
            (I.termFormulaEx (ts i))) ⟹
      relabelVars (Sum.elim (fun i ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
        (I.funFormula f)).alls

/-- Unfolds `I.termFormulaAll` on a variable term `Term.var x`. -/
@[simp, grind =] lemma termFormulaAll_var (I : L.SyntacticInterpretation L') (x : γ) :
    I.termFormulaAll (Term.var x) =
      relabelVars (Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inl (Sum.inr 0))) I.eqFormula :=
  rfl

/-- Unfolds `I.termFormulaAll` on a function application `Term.func f ts`. -/
@[simp, grind =] lemma termFormulaAll_func (I : L.SyntacticInterpretation L') {m : ℕ}
    (f : L'.Functions m) (ts : Fin m → L'.Term γ) :
    I.termFormulaAll (Term.func f ts) =
      (listInf (List.ofFn fun i : Fin m ↦
          relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
            relabelVars (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
              (I.termFormulaEx (ts i))) ⟹
        relabelVars (Sum.elim (fun i ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
          (I.funFormula f)).alls := rfl

section FormulaReduction

variable [L.Structure M] [L'.Structure N]

/-- A syntactic interpretation into a nonempty structure `N` whose domain formula is `⊥` cannot
interpret `N` inside `M` along any projection `π : M → N`. -/
theorem not_interprets_of_domFormula_bot [Nonempty N] {I : L.SyntacticInterpretation L'}
    (hbot : I.domFormula = ⊥) (π : M → N) : ¬ I.Interprets M N π := by
  obtain ⟨b⟩ := ‹Nonempty N›
  intro hI; obtain ⟨a, ha, _⟩ := hI.surjOn_dom b; rw [mem_domSet_iff, hbot] at ha; exact ha

/-- Soundness of `termFormulaEx`: on `I.domSet M`, `termFormulaEx I t` defines the graph
`t.realize (π ∘ v) = π y`. -/
theorem realize_termFormulaEx_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (t : L'.Term γ)
    {v : γ → M} (hv : ∀ x, v x ∈ I.domSet M) {y : M} (hy : y ∈ I.domSet M) :
    (I.termFormulaEx t).Realize (Sum.elim v (fun _ ↦ y)) default ↔ t.realize (π ∘ v) = π y := by
  induction t generalizing y with
  | var x =>
    rw [termFormulaEx_var, realize_relabelVars]
    have hcomp : (Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ y)) (default : Fin 0 → M) ∘
        Fin.cases (Sum.inl (Sum.inl x)) (fun _ : Fin 1 ↦ Sum.inl (Sum.inr 0))) =
        Fin.cases (v x) (fun _ : Fin 1 ↦ y) := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]; exact hI.eqFormula_iff (hv x) hy
  | @func m f ts ih =>
    rw [termFormulaEx_func, Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_exs]
    simp only [realize_inf, realize_listInf, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, realize_relabelVars]
    refine ⟨fun ⟨zs, hdom_ts, hfun⟩ ↦ ?_, fun hval ↦ ?_⟩
    · have hzs : ∀ i, zs i ∈ I.domSet M := fun i ↦ by simpa [Function.comp_def] using (hdom_ts i).1
      have hts : (fun i ↦ (ts i).realize (π ∘ v)) = π ∘ zs := funext fun i ↦ by
        have h2 := (hdom_ts i).2; rw [comp_termSub] at h2; exact (ih i (hzs i)).mp h2
      rw [comp_funSub] at hfun; rwa [Term.realize_func, hts, ← hI.funFormula_iff f zs y hzs hy]
    · choose zs hzs hπzs using fun i : Fin m ↦ hI.surjOn_dom ((ts i).realize (π ∘ v))
      refine ⟨zs, fun i ↦ ⟨by simpa [Function.comp_def] using hzs i, ?_⟩, ?_⟩
      · rw [comp_termSub, ih i (hzs i)]; exact (hπzs i).symm
      · have hcongr : π ∘ zs = fun i ↦ (ts i).realize (π ∘ v) := funext hπzs
        rwa [comp_funSub, hI.funFormula_iff f zs y hzs hy, hcongr]

/-- Soundness of `termFormulaAll`: on `I.domSet M`, `termFormulaAll I t` also defines the graph
`t.realize (π ∘ v) = π y`. -/
theorem realize_termFormulaAll_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (t : L'.Term γ)
    {v : γ → M} (hv : ∀ x, v x ∈ I.domSet M) {y : M} (hy : y ∈ I.domSet M) :
    (I.termFormulaAll t).Realize (Sum.elim v (fun _ ↦ y)) default ↔ t.realize (π ∘ v) = π y := by
  cases t with
  | var x => exact I.realize_termFormulaEx_iff hI (Term.var x) hv hy
  | @func m f ts =>
    rw [termFormulaAll_func, Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_alls]
    simp only [realize_imp, realize_listInf, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, realize_inf, realize_relabelVars]
    refine ⟨fun hall ↦ ?_, fun hval zs hdom_ts ↦ ?_⟩
    · choose zs hzs hπzs using fun i : Fin m ↦ hI.surjOn_dom ((ts i).realize (π ∘ v))
      have hprem : ∀ i : Fin m,
          I.domFormula.Realize (Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ y)) zs ∘
            fun _ : Fin 1 ↦ Sum.inr i) default ∧
          (I.termFormulaEx (ts i)).Realize (Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ y)) zs ∘
            Sum.elim (fun x : γ ↦ Sum.inl (Sum.inl x)) (fun _ : Fin 1 ↦ Sum.inr i)) default :=
        fun i ↦ ⟨by simpa [Function.comp_def] using hzs i, by
          rw [comp_termSub, I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)]; exact (hπzs i).symm⟩
      have hfun := hall zs hprem; rw [comp_funSub] at hfun
      have hcongr : (fun i ↦ (ts i).realize (π ∘ v)) = π ∘ zs := funext fun i ↦ (hπzs i).symm
      rw [Term.realize_func, hcongr, (hI.funFormula_iff f zs y hzs hy).mp hfun]
    · have hzs : ∀ i, zs i ∈ I.domSet M := fun i ↦ by simpa [Function.comp_def] using (hdom_ts i).1
      have hts : π ∘ zs = fun i ↦ (ts i).realize (π ∘ v) := funext fun i ↦ by
        have h2 := (hdom_ts i).2; rw [comp_termSub] at h2
        exact ((I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)).mp h2).symm
      rw [comp_funSub, hI.funFormula_iff f zs y hzs hy, hts]; exact hval

end FormulaReduction

/-- Existential atomic translation `tupleFormulaEx I ts θ` evaluating a tuple of $L'$-terms
`ts : Fin r → L'.Term γ` inside an $r$-ary $L$-formula `θ : L.BoundedFormula (Fin r) 0`. -/
def tupleFormulaEx (I : L.SyntacticInterpretation L') {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) : L.BoundedFormula γ 0 :=
  (listInf (List.ofFn fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))) ⊓
    relabelVars Sum.inr θ).exs

/-- Definitional unfolding of `I.tupleFormulaEx ts θ`. -/
lemma tupleFormulaEx_def (I : L.SyntacticInterpretation L') {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) :
    I.tupleFormulaEx ts θ =
      (listInf (List.ofFn fun i : Fin r ↦
          relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
            relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))) ⊓
        relabelVars Sum.inr θ).exs := rfl

/-- Universal atomic translation `tupleFormulaAll I ts θ` evaluating a tuple of $L'$-terms
`ts : Fin r → L'.Term γ` inside an $r$-ary $L$-formula `θ : L.BoundedFormula (Fin r) 0`. -/
def tupleFormulaAll (I : L.SyntacticInterpretation L') {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) : L.BoundedFormula γ 0 :=
  (listInf (List.ofFn fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))) ⟹
    relabelVars Sum.inr θ).alls

/-- Definitional unfolding of `I.tupleFormulaAll ts θ`. -/
lemma tupleFormulaAll_def (I : L.SyntacticInterpretation L') {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) :
    I.tupleFormulaAll ts θ =
      (listInf (List.ofFn fun i : Fin r ↦
          relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
            relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i))) ⟹
        relabelVars Sum.inr θ).alls := rfl

section TupleAndFormulaReduction

variable [L.Structure M] [L'.Structure N]

/-- Under `hI : I.Interprets M N π`, if `θ : L.BoundedFormula (Fin r) 0` defines `P ∘ (π ∘ ·)` on
`I.domSet M`, then `I.tupleFormulaEx ts θ` defines `P (fun i ↦ (ts i).realize (π ∘ v))` on
`I.domSet M`. -/
lemma realize_tupleFormulaEx_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) (P : (Fin r → N) → Prop)
    (hθ : ∀ zs : Fin r → M, (∀ i, zs i ∈ I.domSet M) → (θ.Realize zs default ↔ P (π ∘ zs)))
    {v : γ → M} (hv : ∀ x, v x ∈ I.domSet M) :
    (I.tupleFormulaEx ts θ).Realize v default ↔ P (fun i ↦ (ts i).realize (π ∘ v)) := by
  rw [tupleFormulaEx_def, Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_exs]
  simp only [realize_inf, realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, realize_relabelVars]
  have hrel_sub (zs : Fin r → M) : (Sum.elim v zs ∘ (Sum.inr : Fin r → γ ⊕ Fin r)) = zs := rfl
  refine ⟨fun ⟨zs, hdom_ts, hrel⟩ ↦ ?_, fun hP ↦ ?_⟩
  · have hzs : ∀ i, zs i ∈ I.domSet M := fun i ↦ by simpa [Function.comp_def] using (hdom_ts i).1
    have hts : (fun i ↦ (ts i).realize (π ∘ v)) = π ∘ zs := funext fun i ↦ by
      have h2 := (hdom_ts i).2; rw [comp_tupleSub] at h2
      exact (I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)).mp h2
    rw [hrel_sub zs, hθ zs hzs] at hrel; rwa [hts]
  · choose zs hzs hπzs using fun i : Fin r ↦ hI.surjOn_dom ((ts i).realize (π ∘ v))
    refine ⟨zs, fun i ↦ ⟨by simpa [Function.comp_def] using hzs i, ?_⟩, ?_⟩
    · rw [comp_tupleSub, I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)]; exact (hπzs i).symm
    · have hcongr : π ∘ zs = fun i ↦ (ts i).realize (π ∘ v) := funext hπzs
      rwa [hrel_sub zs, hθ zs hzs, hcongr]

/-- Under `hI : I.Interprets M N π`, if `θ : L.BoundedFormula (Fin r) 0` defines `P ∘ (π ∘ ·)` on
`I.domSet M`, then `I.tupleFormulaAll ts θ` defines `P (fun i ↦ (ts i).realize (π ∘ v))` on
`I.domSet M`. -/
lemma realize_tupleFormulaAll_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) (P : (Fin r → N) → Prop)
    (hθ : ∀ zs : Fin r → M, (∀ i, zs i ∈ I.domSet M) → (θ.Realize zs default ↔ P (π ∘ zs)))
    {v : γ → M} (hv : ∀ x, v x ∈ I.domSet M) :
    (I.tupleFormulaAll ts θ).Realize v default ↔ P (fun i ↦ (ts i).realize (π ∘ v)) := by
  rw [tupleFormulaAll_def, Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_alls]
  simp only [realize_imp, realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, realize_inf, realize_relabelVars]
  have hrel_sub (zs : Fin r → M) : (Sum.elim v zs ∘ (Sum.inr : Fin r → γ ⊕ Fin r)) = zs := rfl
  refine ⟨fun hall ↦ ?_, fun hP zs hdom_ts ↦ ?_⟩
  · choose zs hzs hπzs using fun i : Fin r ↦ hI.surjOn_dom ((ts i).realize (π ∘ v))
    have hprem : ∀ i : Fin r,
        I.domFormula.Realize (Sum.elim v zs ∘ fun _ : Fin 1 ↦ Sum.inr i) default ∧
        (I.termFormulaEx (ts i)).Realize (Sum.elim v zs ∘
          Sum.elim (Sum.inl : γ → γ ⊕ Fin r) (fun _ : Fin 1 ↦ Sum.inr i)) default := fun i ↦
      ⟨by simpa [Function.comp_def] using hzs i, by
        rw [comp_tupleSub, I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)]; exact (hπzs i).symm⟩
    have hrel := hall zs hprem
    rw [hrel_sub zs, hθ zs hzs] at hrel; rwa [funext fun i ↦ (hπzs i).symm]
  · have hzs : ∀ i, zs i ∈ I.domSet M := fun i ↦ by simpa [Function.comp_def] using (hdom_ts i).1
    have hts : π ∘ zs = fun i ↦ (ts i).realize (π ∘ v) := funext fun i ↦ by
      have h2 := (hdom_ts i).2; rw [comp_tupleSub] at h2
      exact ((I.realize_termFormulaEx_iff hI (ts i) hv (hzs i)).mp h2).symm
    rwa [hrel_sub zs, hθ zs hzs, hts]

end TupleAndFormulaReduction

/-- Syntactic translation `translateFormula I b φ : L.BoundedFormula α k` of an $L'$-bounded
formula `φ : L'.BoundedFormula α k` along `I : L.SyntacticInterpretation L'`. -/
def translateFormula (I : L.SyntacticInterpretation L') :
    Bool → ∀ {k : ℕ}, L'.BoundedFormula α k → L.BoundedFormula α k
  | _, _, falsum => ⊥
  | false, _, equal t₁ t₂ =>
    relabelVars _root_.id (I.tupleFormulaEx (Fin.cases t₁ (fun _ ↦ t₂)) I.eqFormula)
  | true, _, equal t₁ t₂ =>
    relabelVars _root_.id (I.tupleFormulaAll (Fin.cases t₁ (fun _ ↦ t₂)) I.eqFormula)
  | false, _, rel R ts => relabelVars _root_.id (I.tupleFormulaEx ts (I.relFormula R))
  | true, _, rel R ts => relabelVars _root_.id (I.tupleFormulaAll ts (I.relFormula R))
  | b, _, imp f₁ f₂ => I.translateFormula (!b) f₁ ⟹ I.translateFormula b f₂
  | b, k, all f =>
    (relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula ⟹ I.translateFormula b f).all

/-- Translating `falsum` along `I` yields `⊥` at both polarities. -/
@[simp, grind =] lemma translateFormula_falsum (I : L.SyntacticInterpretation L') (b : Bool) :
    I.translateFormula b (falsum : L'.BoundedFormula α k) = ⊥ := by cases b <;> rfl

/-- Translating an equality atom at polarity `false` uses `I.tupleFormulaEx`. -/
@[simp, grind =] lemma translateFormula_equal_false (I : L.SyntacticInterpretation L')
    (t₁ t₂ : L'.Term (α ⊕ Fin k)) :
    I.translateFormula false (BoundedFormula.equal t₁ t₂) =
      relabelVars _root_.id (I.tupleFormulaEx (Fin.cases t₁ (fun _ ↦ t₂)) I.eqFormula) := rfl

/-- Translating an equality atom at polarity `true` uses `I.tupleFormulaAll`. -/
@[simp, grind =] lemma translateFormula_equal_true (I : L.SyntacticInterpretation L')
    (t₁ t₂ : L'.Term (α ⊕ Fin k)) :
    I.translateFormula true (BoundedFormula.equal t₁ t₂) =
      relabelVars _root_.id (I.tupleFormulaAll (Fin.cases t₁ (fun _ ↦ t₂)) I.eqFormula) := rfl

/-- Translating a relation atom at polarity `false` uses `I.tupleFormulaEx`. -/
@[simp, grind =] lemma translateFormula_rel_false (I : L.SyntacticInterpretation L') {r : ℕ}
    (R : L'.Relations r) (ts : Fin r → L'.Term (α ⊕ Fin k)) :
    I.translateFormula false (BoundedFormula.rel R ts) =
      relabelVars _root_.id (I.tupleFormulaEx ts (I.relFormula R)) := rfl

/-- Translating a relation atom at polarity `true` uses `I.tupleFormulaAll`. -/
@[simp, grind =] lemma translateFormula_rel_true (I : L.SyntacticInterpretation L') {r : ℕ}
    (R : L'.Relations r) (ts : Fin r → L'.Term (α ⊕ Fin k)) :
    I.translateFormula true (BoundedFormula.rel R ts) =
      relabelVars _root_.id (I.tupleFormulaAll ts (I.relFormula R)) := rfl

/-- Translating an implication flips polarity on the antecedent and preserves it on the
consequent. -/
@[simp, grind =] lemma translateFormula_imp (I : L.SyntacticInterpretation L') (b : Bool)
    (f₁ f₂ : L'.BoundedFormula α k) :
    I.translateFormula b (f₁ ⟹ f₂) =
      (I.translateFormula (!b) f₁ ⟹ I.translateFormula b f₂) := rfl

/-- Translating a universal formula relativizes the bound variable to `I.domFormula`. -/
@[simp, grind =] lemma translateFormula_all (I : L.SyntacticInterpretation L') (b : Bool)
    (f : L'.BoundedFormula α (k + 1)) :
    I.translateFormula b f.all =
      (relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula ⟹
        I.translateFormula b f).all := rfl

/-- Syntactic pullback translation `translateSentence I σ` of an $L'$-sentence `σ : L'.Sentence`
into an $L$-sentence `L.Sentence`. -/
def translateSentence (I : L.SyntacticInterpretation L') (σ : L'.Sentence) : L.Sentence :=
  I.translateFormula false σ

/-- Definitional unfolding of `I.translateSentence σ`. -/
lemma translateSentence_def (I : L.SyntacticInterpretation L') (σ : L'.Sentence) :
    I.translateSentence σ = I.translateFormula false σ := rfl

/-- Translating the falsum sentence `⊥` along `I` yields `⊥`. -/
@[simp, grind =] lemma translateSentence_bot (I : L.SyntacticInterpretation L') :
    I.translateSentence ⊥ = ⊥ := rfl

/-- Any syntactic interpretation whose domain formula has an outer universal quantifier is not
syntactically quantifier-free. -/
theorem not_isQF_of_domFormula_all {I : L.SyntacticInterpretation L'}
    {θ : L.BoundedFormula (Fin 1) 1} (hdom : I.domFormula = θ.all) : ¬ I.IsQF := by
  intro h
  have hqf := h.dom_isQF
  rw [hdom] at hqf
  rcases hqf with _ | ⟨_ | _⟩ | ⟨_, _⟩

section SentenceAndFormulaSoundness

variable [L.Structure M] [L'.Structure N]

/-- Appending an element of `I.domSet M` via `Fin.snoc` preserves membership in `I.domSet M`. -/
lemma snoc_mem_domSet {I : L.SyntacticInterpretation L'} {xs : Fin k → M} {a : M}
    (hxs : ∀ i, xs i ∈ I.domSet M) (ha : a ∈ I.domSet M) (i : Fin (k + 1)) :
    (Fin.snoc xs a : Fin (k + 1) → M) i ∈ I.domSet M :=
  Fin.lastCases (by simpa using ha) (fun j ↦ by simpa using hxs j) i

/-- Relabeling `I.domFormula` to the last bound variable evaluates membership of `c` in `I.domSet M`
under `Fin.snoc xs c`. -/
lemma realize_domFormula_snoc_iff (I : L.SyntacticInterpretation L') (v : α → M)
    (xs : Fin k → M) (c : M) :
    (relabelVars (fun _ : Fin 1 ↦ Sum.inr (Fin.last k)) I.domFormula).Realize
      v (Fin.snoc xs c) ↔ c ∈ I.domSet M := by
  rw [realize_relabelVars, Function.comp_def]; simp [← mem_domSet_iff]

/-- Soundness of `translateFormula`: for `hI : I.Interprets M N π`, `b : Bool`, and `v, xs` in
`I.domSet M`, `I.translateFormula b φ` realizes `(v, xs)` in $M$ iff `φ` realizes
`(π ∘ v, π ∘ xs)` in $N$. -/
theorem realize_translateFormula_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) {k : ℕ} (φ : L'.BoundedFormula α k) :
    ∀ (b : Bool) {v : α → M}, (∀ x, v x ∈ I.domSet M) →
      ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        ((I.translateFormula b φ).Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) := by
  induction φ with
  | falsum => intro b _ _ _ _; cases b <;> rfl
  | @equal k t₁ t₂ =>
    intro b v hv xs hxs
    have hvxs : ∀ u : α ⊕ Fin k, Sum.elim v xs u ∈ I.domSet M := Sum.rec hv hxs
    have heqP : ∀ zs : Fin 2 → M, (∀ i, zs i ∈ I.domSet M) →
        (I.eqFormula.Realize zs default ↔ (π ∘ zs) 0 = (π ∘ zs) 1) := fun zs hzs ↦ by
      have hzs_eq : zs = Fin.cases (zs 0) (fun _ ↦ zs 1) := by
        ext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl
      rw [hzs_eq]; exact hI.eqFormula_iff (hzs 0) (hzs 1)
    have hsum : Sum.elim (π ∘ v) (π ∘ xs) = π ∘ Sum.elim v xs := by
      ext u; rcases u with u | i <;> rfl
    have hcases1 : (Fin.cases t₁ (fun _ ↦ t₂) (1 : Fin 2)) = t₂ := rfl
    cases b
    · rw [translateFormula_equal_false, realize_relabelVars, Function.comp_id,
        I.realize_tupleFormulaEx_iff hI (r := 2) (Fin.cases t₁ (fun _ ↦ t₂))
          I.eqFormula (fun w : Fin 2 → N ↦ w 0 = w 1) heqP hvxs]
      simp [Realize, hsum, hcases1]
    · rw [translateFormula_equal_true, realize_relabelVars, Function.comp_id,
        I.realize_tupleFormulaAll_iff hI (r := 2) (Fin.cases t₁ (fun _ ↦ t₂))
          I.eqFormula (fun w : Fin 2 → N ↦ w 0 = w 1) heqP hvxs]
      simp [Realize, hsum, hcases1]
  | @rel k r R ts =>
    intro b v hv xs hxs
    have hvxs : ∀ u : α ⊕ Fin k, Sum.elim v xs u ∈ I.domSet M := Sum.rec hv hxs
    have hsum : Sum.elim (π ∘ v) (π ∘ xs) = π ∘ Sum.elim v xs := by
      ext u; rcases u with u | i <;> rfl
    cases b
    · rw [translateFormula_rel_false, realize_relabelVars, Function.comp_id,
        I.realize_tupleFormulaEx_iff hI ts (I.relFormula R) (Structure.RelMap R)
          (hI.relFormula_iff R) hvxs]
      simp [Realize, hsum]
    · rw [translateFormula_rel_true, realize_relabelVars, Function.comp_id,
        I.realize_tupleFormulaAll_iff hI ts (I.relFormula R) (Structure.RelMap R)
          (hI.relFormula_iff R) hvxs]
      simp [Realize, hsum]
  | imp f₁ f₂ ih₁ ih₂ =>
    intro b v hv xs hxs
    simp [ih₁ (!b) hv hxs, ih₂ b hv hxs]
  | @all k f ih =>
    intro b v hv xs hxs
    simp only [translateFormula_all, realize_all, realize_imp, I.realize_domFormula_snoc_iff v xs]
    refine ⟨fun hall y ↦ ?_, fun hall a ha ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom y
      rw [← Fin.comp_snoc, ← ih b hv (snoc_mem_domSet hxs ha)]; exact hall a ha
    · rw [ih b hv (snoc_mem_domSet hxs ha), Fin.comp_snoc]; exact hall (π a)

/-- Semantic reduction theorem in the interpreted quotient carrier
`I.InterpretedQuotient M hI.equivalence_equivRel` equipped with `hI.quotientStructure`. -/
theorem realize_translateFormula_quotient_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (b : Bool) {k : ℕ} (φ : L'.BoundedFormula α k)
    (v : α → I.InterpretedDomain M) (xs : Fin k → I.InterpretedDomain M) :
    (I.translateFormula b φ).Realize (fun a ↦ (v a).val) (fun j ↦ (xs j).val) ↔
      @BoundedFormula.Realize L' (I.InterpretedQuotient M hI.equivalence_equivRel)
        hI.quotientStructure α k φ (fun a ↦ I.quotientMk hI.equivalence_equivRel (v a))
        (fun j ↦ I.quotientMk hI.equivalence_equivRel (xs j)) := by
  let : L'.Structure (I.InterpretedQuotient M hI.equivalence_equivRel) := hI.quotientStructure
  rw [I.realize_translateFormula_iff hI φ b (fun a ↦ (v a).property) (fun j ↦ (xs j).property)]
  exact StrongHomClass.realize_boundedFormula hI.quotientIso φ
    (v := fun a ↦ I.quotientMk hI.equivalence_equivRel (v a))
    (xs := fun j ↦ I.quotientMk hI.equivalence_equivRel (xs j))

/-- Fundamental semantic reduction theorem for sentences: under `hI : I.Interprets M N π`,
$M \models \mathrm{translateSentence}(I, \sigma)$ if and only if $N \models \sigma$. -/
theorem realize_translateSentence_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (σ : L'.Sentence) :
    (I.translateSentence σ).Realize M ↔ σ.Realize N := by
  rw [Sentence.Realize, Formula.Realize, translateSentence_def]
  have h := I.realize_translateFormula_iff hI σ false
    (v := (default : Empty → M)) (fun a ↦ a.elim) (xs := (default : Fin 0 → M)) (fun j ↦ j.elim0)
  rwa [Subsingleton.elim (π ∘ (default : Empty → M)) default,
    Subsingleton.elim (π ∘ (default : Fin 0 → M)) default] at h

/-- Sentence reduction theorem in `I.InterpretedQuotient M hI.equivalence_equivRel`. -/
theorem realize_translateSentence_quotient_iff (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (σ : L'.Sentence) :
    (I.translateSentence σ).Realize M ↔
      @Sentence.Realize L' (I.InterpretedQuotient M hI.equivalence_equivRel)
        hI.quotientStructure σ := by
  let : L'.Structure (I.InterpretedQuotient M hI.equivalence_equivRel) := hI.quotientStructure
  exact (I.realize_translateSentence_iff hI σ).trans
    (StrongHomClass.realize_sentence hI.quotientIso σ).symm

end SentenceAndFormulaSoundness

end SyntacticInterpretation

end FirstOrder.Language

end SyntacticInterpretationsAndQuotient

section RingWitnesses

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.SyntacticInterpretation

attribute [local instance] _root_.FirstOrder.Ring.compatibleRingOfRing

/-- Positive non-vacuity witness for `SyntacticInterpretation.EquivRel` on distinct elements of a
nontrivial ring. -/
theorem exists_nontrivial_equivRel :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring)
      (x y : I.InterpretedDomain M) (_ : x ≠ y), I.EquivRel M x y := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have hdom₀ : (0 : ZMod 9) ∈ (mulNatRingInterp 3).domSet (ZMod 9) := by simp
  have hdom₃ : (3 : ZMod 9) ∈ (mulNatRingInterp 3).domSet (ZMod 9) := by simp
  refine ⟨ZMod 9, inferInstance, inferInstance, mulNatRingInterp 3, ⟨0, hdom₀⟩, ⟨3, hdom₃⟩,
    ne_of_apply_ne Subtype.val (by decide : (0 : ZMod 9) ≠ 3), ?_⟩
  simp only [equivRel_iff, mulNatRingInterp_eqFormula, realize_bdEqual,
    _root_.FirstOrder.Ring.realize_mul, realize_natCastRingTerm, Term.realize_var, Sum.elim_inl,
    Fin.cases_zero]
  have h1 : @Fin.cases 1 (fun _ ↦ ZMod 9) 0 (fun _ ↦ 3) 1 = 3 := rfl
  rw [h1]; decide

/-- Negative non-tautology witness for `SyntacticInterpretation.EquivRel` on distinct elements of
a nontrivial ring. -/
theorem exists_nontrivial_not_equivRel :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring)
      (x y : I.InterpretedDomain M) (_ : x ≠ y), ¬ I.EquivRel M x y := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have hdom₀ : (0 : ZMod 9) ∈ (mulNatRingInterp 3).domSet (ZMod 9) := by simp
  have hdom₁ : (1 : ZMod 9) ∈ (mulNatRingInterp 3).domSet (ZMod 9) := by simp
  refine ⟨ZMod 9, inferInstance, inferInstance, mulNatRingInterp 3, ⟨0, hdom₀⟩, ⟨1, hdom₁⟩,
    ne_of_apply_ne Subtype.val (by decide : (0 : ZMod 9) ≠ 1), ?_⟩
  simp only [equivRel_iff, mulNatRingInterp_eqFormula, realize_bdEqual,
    _root_.FirstOrder.Ring.realize_mul, realize_natCastRingTerm, Term.realize_var, Sum.elim_inl,
    Fin.cases_zero]
  have h1 : @Fin.cases 1 (fun _ ↦ ZMod 9) 0 (fun _ ↦ 1) 1 = 1 := rfl
  rw [h1]; decide

/-- The canonical ring reduction homomorphism `ZMod 9 →+* ZMod 3` is not injective. -/
theorem not_injective_castHom_zmod_nine_three :
    ¬ Function.Injective (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)) :=
  fun hinj ↦ by have h03 : (0 : ZMod 9) = 3 := hinj (by decide); revert h03; decide

/-- In `Language.ring`, the $3$-annihilator quotient syntactic interpretation `mulNatRingInterp 3`
interprets `ZMod 3` inside `ZMod 9` along `ZMod.castHom _ (ZMod 3)`. -/
theorem interprets_mulNatRingInterp_zmod_nine_three :
    (mulNatRingInterp 3).Interprets (ZMod 9) (ZMod 3)
      (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)) := by
  let φ : ZMod 9 →+* ZMod 3 := ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)
  have hker (a b : ZMod 9) : (3 : ZMod 9) * a = 3 * b ↔ φ a = φ b := by revert a b; decide
  have hfc (a b : ZMod 9) : @Fin.cases 1 (fun _ ↦ ZMod 9) a (fun _ ↦ b) 1 = b := rfl
  have hfun {r : ℕ} (f : Language.ring.Functions r) (zs : Fin r → ZMod 9) :
      φ (Structure.funMap f zs) = Structure.funMap f (φ ∘ zs) := by cases f <;> simp [φ]
  exact ⟨fun b ↦ let ⟨a, ha⟩ := ZMod.castHom_surjective _ b; ⟨a, by simp, ha⟩,
    fun _ _ ↦ by simp [-ZMod.castHom_apply, hker, hfc, φ],
    fun f zs y _ _ ↦ by simp [-ZMod.castHom_apply, hker, ← hfun f zs, φ],
    fun R ↦ R.elim⟩

/-- Positive non-vacuity witness for `SyntacticInterpretation.Interprets` of `mulNatRingInterp 3`
along a non-injective projection between nontrivial rings. -/
theorem exists_nontrivial_interprets_mulNatRingInterp :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (π : M → N) (_ : ¬ Function.Injective π),
      (mulNatRingInterp 3).Interprets M N π := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have : Fact (1 < 3) := ⟨by decide⟩
  exact ⟨ZMod 9, ZMod 3, inferInstance, inferInstance, inferInstance, inferInstance,
    ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3), not_injective_castHom_zmod_nine_three,
    interprets_mulNatRingInterp_zmod_nine_three⟩

/-- Positive non-vacuity witness for `SyntacticInterpretation.Interprets` between nontrivial rings
with a non-injective projection. -/
theorem exists_nontrivial_interprets :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (I : Language.ring.SyntacticInterpretation Language.ring) (π : M → N)
      (_ : ¬ Function.Injective π), I.Interprets M N π := by
  obtain ⟨M, N, hM, hN, sM, sN, π, hπ, hvalid⟩ := exists_nontrivial_interprets_mulNatRingInterp
  exact ⟨M, N, hM, hN, sM, sN, mulNatRingInterp 3, π, hπ, hvalid⟩

/-- Negative non-tautology witness for `SyntacticInterpretation.Interprets` on a nontrivial ring. -/
theorem exists_nontrivial_not_interprets :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring) (π : M → M),
      ¬ I.Interprets M M π :=
  ⟨ℤ, inferInstance, inferInstance, ⟨⊥, ⊥, fun _ ↦ ⊥, fun R ↦ R.elim⟩, _root_.id,
    not_interprets_of_domFormula_bot rfl _root_.id⟩

/-- Positive non-vacuity witness for `SyntacticInterpretation.IsQF` on a non-injective ring
quotient interpretation. -/
theorem exists_nontrivial_isQF :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (I : Language.ring.SyntacticInterpretation Language.ring) (π : M → N)
      (_ : ¬ Function.Injective π) (_ : I.Interprets M N π), I.IsQF := by
  obtain ⟨M, N, hM, hN, sM, sN, π, hπ, hvalid⟩ := exists_nontrivial_interprets_mulNatRingInterp
  exact ⟨M, N, hM, hN, sM, sN, mulNatRingInterp 3, π, hπ, hvalid, isQF_mulNatRingInterp 3⟩

/-- Negative non-tautology witness for `SyntacticInterpretation.IsQF` on a nontrivial ring. -/
theorem exists_nontrivial_not_isQF :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring), ¬ I.IsQF :=
  ⟨ℤ, inferInstance, inferInstance, ⟨BoundedFormula.all ⊤, ⊤, fun _ ↦ ⊤, fun R ↦ R.elim⟩,
    not_isQF_of_domFormula_all rfl⟩

end FirstOrder.Language.SyntacticInterpretation

end RingWitnesses
