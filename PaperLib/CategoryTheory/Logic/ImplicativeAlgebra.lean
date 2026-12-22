module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Relation
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Implicative Algebras, Lambda Encoding, and Classicality

This module develops Miquel's theory of implicative algebras (`CategoryTheory.ImplicativeAlgebra`),
unifying complete Heyting algebras (frames) and power-set algebras over total combinatory algebras
(van Oosten, 2008; Miquel, 2020) as abstract realizability structures supporting untyped
$\lambda$-calculus evaluation, derived type-theoretic connectives, and classicality via Peirce's
law or double-negation elimination.

## Main declarations

- `CategoryTheory.ImplicativeAlgebra`: complete lattice equipped with an antitone-monotone
  implication preserving arbitrary infima in the codomain and an upward/modus-ponens closed
  separator containing `kComb` and `sComb`.
- `CategoryTheory.ImplicativeAlgebra.app`, `CategoryTheory.ImplicativeAlgebra.app_le_iff`,
  `CategoryTheory.ImplicativeAlgebra.app_mem_separator`,
  `CategoryTheory.ImplicativeAlgebra.kComb`, `CategoryTheory.ImplicativeAlgebra.sComb`,
  `CategoryTheory.ImplicativeAlgebra.iComb`: applicative adjunction, separator closure, and
  combinator reduction inequalities.
- `CategoryTheory.LTerm`, `CategoryTheory.LTerm.shift`, `CategoryTheory.LTerm.subst`,
  `CategoryTheory.LTerm.subst0`, `CategoryTheory.LTerm.eval`, `CategoryTheory.LTerm.BetaStep`,
  `CategoryTheory.LTerm.BetaRed`, `CategoryTheory.LTerm.BetaRed.eval_le`,
  `CategoryTheory.LTerm.eval_mem_separator`: de Bruijn $\lambda$-terms with constant parameters,
  evaluation, substitution, $\beta$-reduction monotonicity, bracket-abstraction separator
  soundness, standard combinators (`kLam`, `sLam`, `kbarLam`, `pLam`, `p1Lam`, `p2Lam`, `j1Lam`,
  `j2Lam`, `eLam`, `turingY`), and `kLam_eval`, `sLam_eval`.
- `CategoryTheory.ImplicativeAlgebra.prod`, `CategoryTheory.ImplicativeAlgebra.sum`,
  `CategoryTheory.ImplicativeAlgebra.iForall`, `CategoryTheory.ImplicativeAlgebra.iExists`,
  `CategoryTheory.ImplicativeAlgebra.entails`, `CategoryTheory.ImplicativeAlgebra.equiv`:
  derived product, sum, universal, and existential connectives, sound implicative typing rules,
  and uniform entailment/equivalence preorder.
- `CategoryTheory.ImplicativeAlgebra.ofFrame`,
  `CategoryTheory.ImplicativeAlgebra.ofCombinatoryAlgebra`,
  `CategoryTheory.ImplicativeAlgebra.IsClassical`,
  `CategoryTheory.ImplicativeAlgebra.isClassical_iff_dne`: frame and combinatory realizations,
  classicality equivalence between Peirce's law and double-negation elimination, and separation
  witnesses on `Bool`, `Fin 3`, and Engeler's graph model.

## References

- A. Miquel (2020), *Implicative algebras: a new foundation for realizability and forcing*,
  Mathematical Structures in Computer Science 30(5), 458–510.
- J. van Oosten (2008), *Realizability: An Introduction to its Categorical Side*, Studies in
  Logic and the Foundations of Mathematics, Vol. 152, Elsevier.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe u

section ImplicativeAlgebraCore

/-- An implicative algebra in the sense of Miquel (2020): a complete lattice equipped with an
implication `imp` that is antitone in the first argument, monotone in the second, distributes over
arbitrary infima in the second argument, and an upward- and modus-ponens-closed separator containing
the `K` and `S` combinators. -/
structure ImplicativeAlgebra : Type (u + 1) where
  /-- Underlying complete lattice carrier. -/
  carrier : Type u
  /-- Complete lattice structure on `carrier`. -/
  [completeLattice : CompleteLattice carrier]
  /-- Internal implication arrow on `carrier`. -/
  imp : carrier → carrier → carrier
  /-- Implication is antitone in its left (antecedent) argument. -/
  imp_antitone_left : ∀ {a₁ a₂ b : carrier}, a₁ ≤ a₂ → imp a₂ b ≤ imp a₁ b
  /-- Implication is monotone in its right (consequent) argument. -/
  imp_monotone_right : ∀ {a b₁ b₂ : carrier}, b₁ ≤ b₂ → imp a b₁ ≤ imp a b₂
  /-- Implication preserves arbitrary infima in its right argument. -/
  imp_sInf : ∀ (a : carrier) (S : Set carrier), imp a (sInf S) = sInf (imp a '' S)
  /-- Distinguished separator (set of designated realizable truth values). -/
  separator : Set carrier
  /-- The separator is upward closed in the lattice order. -/
  separator_upper : ∀ {a b : carrier}, a ∈ separator → a ≤ b → b ∈ separator
  /-- The separator is closed under modus ponens with respect to `imp`. -/
  separator_mp : ∀ {a b : carrier}, a ∈ separator → imp a b ∈ separator → b ∈ separator
  /-- The `K` combinator lies in the separator. -/
  kComb_mem : (⨅ a : carrier, ⨅ b : carrier, imp a (imp b a)) ∈ separator
  /-- The `S` combinator lies in the separator. -/
  sComb_mem :
    (⨅ a : carrier, ⨅ b : carrier, ⨅ c : carrier,
      imp (imp a (imp b c)) (imp (imp a b) (imp a c))) ∈ separator

instance : CoeSort ImplicativeAlgebra.{u} (Type u) where
  coe A := A.carrier

attribute [instance] ImplicativeAlgebra.completeLattice

namespace ImplicativeAlgebra

section Basic

variable (A : ImplicativeAlgebra.{u})

/-- Implication preserves arbitrary indexed infima in its second argument. -/
theorem imp_iInf (a : A) {ι : Sort*} (b : ι → A) :
    A.imp a (⨅ i, b i) = ⨅ i, A.imp a (b i) := by
  rw [iInf, A.imp_sInf a (Set.range b), ← Set.range_comp, iInf]
  rfl

/-- Implication with top consequent equals top: `a → ⊤ = ⊤`. -/
@[simp, grind =]
theorem imp_top (a : A) : A.imp a ⊤ = ⊤ := by
  have h := A.imp_sInf a ∅
  simpa using h

/-- The top element `⊤` always belongs to the separator. -/
@[simp]
theorem top_mem_separator : (⊤ : A) ∈ A.separator :=
  A.separator_upper A.kComb_mem le_top

end Basic

section ApplicationAndCombinators

variable {A : ImplicativeAlgebra.{u}}

/-- Applicative product `a · b := ⋀ {x | a ≤ b → x}` induced as the left adjoint to `A.imp b`. -/
def app (A : ImplicativeAlgebra.{u}) (a b : A) : A :=
  sInf {x : A | a ≤ A.imp b x}

/-- Definitional expansion of `ImplicativeAlgebra.app`. -/
lemma app_def (a b : A) : A.app a b = sInf {x : A | a ≤ A.imp b x} := rfl

/-- Fundamental adjunction relating applicative product and implication:
`A.app a b ≤ c ↔ a ≤ A.imp b c`. -/
@[simp, grind =]
theorem app_le_iff (a b c : A) : A.app a b ≤ c ↔ a ≤ A.imp b c := by
  constructor
  · intro h
    have hinf : a ≤ A.imp b (A.app a b) := by
      rw [app_def, A.imp_sInf]
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    exact hinf.trans (A.imp_monotone_right h)
  · intro h
    exact sInf_le h

/-- Application is monotone in its left (function) argument. -/
theorem app_mono_left {a₁ a₂ b : A} (h : a₁ ≤ a₂) : A.app a₁ b ≤ A.app a₂ b :=
  (app_le_iff a₁ b (A.app a₂ b)).mpr (h.trans ((app_le_iff a₂ b (A.app a₂ b)).mp le_rfl))

/-- Application is monotone in its right (argument) slot. -/
theorem app_mono_right {a b₁ b₂ : A} (h : b₁ ≤ b₂) : A.app a b₁ ≤ A.app a b₂ :=
  (app_le_iff a b₁ (A.app a b₂)).mpr
    (((app_le_iff a b₂ (A.app a b₂)).mp le_rfl).trans (A.imp_antitone_left h))

/-- Modus ponens evaluation inequality `A.app (A.imp a b) a ≤ b`. -/
theorem app_imp_self_le (a b : A) : A.app (A.imp a b) a ≤ b :=
  (app_le_iff (A.imp a b) a b).mpr le_rfl

/-- Unit of the application-implication adjunction: `a ≤ A.imp b (A.app a b)`. -/
theorem le_imp_app (a b : A) : a ≤ A.imp b (A.app a b) :=
  (app_le_iff a b (A.app a b)).mp le_rfl

/-- The separator is closed under application. -/
theorem app_mem_separator {a b : A} (ha : a ∈ A.separator) (hb : b ∈ A.separator) :
    A.app a b ∈ A.separator :=
  A.separator_mp hb (A.separator_upper ha (le_imp_app a b))

/-- The canonical `K` combinator `⨅ a b, a → b → a` inside an implicative algebra. -/
def kComb (A : ImplicativeAlgebra.{u}) : A :=
  ⨅ a : A, ⨅ b : A, A.imp a (A.imp b a)

/-- Definitional expansion of `ImplicativeAlgebra.kComb`. -/
lemma kComb_def (A : ImplicativeAlgebra.{u}) :
    A.kComb = ⨅ a : A, ⨅ b : A, A.imp a (A.imp b a) := rfl

/-- The canonical `S` combinator `⨅ a b c, (a → b → c) → (a → b) → a → c`. -/
def sComb (A : ImplicativeAlgebra.{u}) : A :=
  ⨅ a : A, ⨅ b : A, ⨅ c : A,
    A.imp (A.imp a (A.imp b c)) (A.imp (A.imp a b) (A.imp a c))

/-- Definitional expansion of `ImplicativeAlgebra.sComb`. -/
lemma sComb_def (A : ImplicativeAlgebra.{u}) :
    A.sComb = ⨅ a : A, ⨅ b : A, ⨅ c : A,
      A.imp (A.imp a (A.imp b c)) (A.imp (A.imp a b) (A.imp a c)) := rfl

/-- The derived identity combinator `I := (S · K) · K`. -/
def iComb (A : ImplicativeAlgebra.{u}) : A :=
  A.app (A.app A.sComb A.kComb) A.kComb

/-- Definitional expansion of `ImplicativeAlgebra.iComb`. -/
lemma iComb_def (A : ImplicativeAlgebra.{u}) :
    A.iComb = A.app (A.app A.sComb A.kComb) A.kComb := rfl

/-- `A.kComb` belongs to `A.separator`. -/
@[simp]
theorem kComb_mem_separator (A : ImplicativeAlgebra.{u}) : A.kComb ∈ A.separator :=
  A.kComb_mem

/-- `A.sComb` belongs to `A.separator`. -/
@[simp]
theorem sComb_mem_separator (A : ImplicativeAlgebra.{u}) : A.sComb ∈ A.separator :=
  A.sComb_mem

/-- Combinator reduction inequality `(K · a) · b ≤ a`. -/
theorem kComb_app_app_le (a b : A) : A.app (A.app A.kComb a) b ≤ a := by
  rw [app_le_iff, app_le_iff]
  exact (iInf_le _ a).trans (iInf_le _ b)

/-- Combinator reduction inequality `((S · a) · b) · c ≤ (a · c) · (b · c)`. -/
theorem sComb_app_app_app_le (a b c : A) :
    A.app (A.app (A.app A.sComb a) b) c ≤ A.app (A.app a c) (A.app b c) := by
  rw [app_le_iff, app_le_iff, app_le_iff]
  have hs : A.sComb ≤
      A.imp (A.imp c (A.imp (A.app b c) (A.app (A.app a c) (A.app b c))))
        (A.imp (A.imp c (A.app b c)) (A.imp c (A.app (A.app a c) (A.app b c)))) :=
    (iInf_le _ c).trans ((iInf_le _ (A.app b c)).trans (iInf_le _ (A.app (A.app a c) (A.app b c))))
  have ha : a ≤ A.imp c (A.imp (A.app b c) (A.app (A.app a c) (A.app b c))) :=
    (le_imp_app a c).trans (A.imp_monotone_right (le_imp_app (A.app a c) (A.app b c)))
  have hb : b ≤ A.imp c (A.app b c) := le_imp_app b c
  exact hs.trans ((A.imp_antitone_left ha).trans (A.imp_monotone_right (A.imp_antitone_left hb)))

/-- `A.iComb` belongs to `A.separator`. -/
@[simp]
theorem iComb_mem_separator (A : ImplicativeAlgebra.{u}) : A.iComb ∈ A.separator :=
  app_mem_separator (app_mem_separator A.sComb_mem A.kComb_mem) A.kComb_mem

/-- Combinator reduction inequality `I · a ≤ a`. -/
theorem iComb_app_le (a : A) : A.app A.iComb a ≤ a :=
  (sComb_app_app_app_le A.kComb A.kComb a).trans (kComb_app_app_le a (A.app A.kComb a))

end ApplicationAndCombinators

end ImplicativeAlgebra

end ImplicativeAlgebraCore

section LambdaCalculus

/-- De Bruijn $\lambda$-terms with constant parameters in `α`. -/
inductive LTerm (α : Type u) : Type u
  /-- Bound de Bruijn variable `n`. -/
  | var : ℕ → LTerm α
  /-- Embedded constant parameter from `α`. -/
  | const : α → LTerm α
  /-- Applicative combination `t · s`. -/
  | app : LTerm α → LTerm α → LTerm α
  /-- Lambda abstraction `λ. t`. -/
  | lam : LTerm α → LTerm α

namespace LTerm

/-- Upshifts free de Bruijn indices `≥ c` by `1`. -/
def shift {α : Type u} (c : ℕ) : LTerm α → LTerm α
  | .var n => .var (if n < c then n else n + 1)
  | .const a => .const a
  | .app t s => .app (t.shift c) (s.shift c)
  | .lam t => .lam (t.shift (c + 1))

/-- Shifted variable evaluation rule. -/
@[simp, grind =]
lemma shift_var {α : Type u} (c n : ℕ) :
    (LTerm.var n : LTerm α).shift c = .var (if n < c then n else n + 1) := rfl

/-- Shifting leaves constants unchanged. -/
@[simp, grind =]
lemma shift_const {α : Type u} (c : ℕ) (a : α) :
    (LTerm.const a).shift c = .const a := rfl

/-- Shifting distributes over application. -/
@[simp, grind =]
lemma shift_app {α : Type u} (c : ℕ) (t s : LTerm α) :
    (LTerm.app t s).shift c = .app (t.shift c) (s.shift c) := rfl

/-- Shifting under `lam` increments the cutoff. -/
@[simp, grind =]
lemma shift_lam {α : Type u} (c : ℕ) (t : LTerm α) :
    (LTerm.lam t).shift c = .lam (t.shift (c + 1)) := rfl

/-- Substitutes `s` for de Bruijn index `k` and decrements free indices `> k`. -/
def subst {α : Type u} : LTerm α → ℕ → LTerm α → LTerm α
  | .var n, k, s =>
    if n < k then .var n
    else if n = k then s
    else .var (n - 1)
  | .const a, _, _ => .const a
  | .app t₁ t₂, k, s => .app (t₁.subst k s) (t₂.subst k s)
  | .lam t, k, s => .lam (t.subst (k + 1) (s.shift 0))

/-- Substitution rule on a bound variable. -/
@[simp, grind =]
lemma subst_var {α : Type u} (k n : ℕ) (s : LTerm α) :
    (LTerm.var n).subst k s =
      if n < k then .var n else if n = k then s else .var (n - 1) := rfl

/-- Substitution leaves constants unchanged. -/
@[simp, grind =]
lemma subst_const {α : Type u} (k : ℕ) (s : LTerm α) (a : α) :
    (LTerm.const a).subst k s = .const a := rfl

/-- Substitution distributes over application. -/
@[simp, grind =]
lemma subst_app {α : Type u} (k : ℕ) (s t₁ t₂ : LTerm α) :
    (LTerm.app t₁ t₂).subst k s = .app (t₁.subst k s) (t₂.subst k s) := rfl

/-- Substitution under `lam` shifts `s` and increments the target index. -/
@[simp, grind =]
lemma subst_lam {α : Type u} (k : ℕ) (s t : LTerm α) :
    (LTerm.lam t).subst k s = .lam (t.subst (k + 1) (s.shift 0)) := rfl

/-- Top-level capture-avoiding $\beta$-substitution `t[s/0]`. -/
def subst0 {α : Type u} (t s : LTerm α) : LTerm α :=
  t.subst 0 s

/-- Definitional expansion of `LTerm.subst0`. -/
lemma subst0_def {α : Type u} (t s : LTerm α) : t.subst0 s = t.subst 0 s := rfl

/-- Prepends `a` at index `0` of an infinite valuation `env : ℕ → A`. -/
private def consEnv {A : Type u} (a : A) (env : ℕ → A) : ℕ → A
  | 0 => a
  | n + 1 => env n

/-- Inserts `x` at index `k` of a valuation `env : ℕ → A`. -/
private def insertEnv {A : Type u} (k : ℕ) (x : A) (env : ℕ → A) (n : ℕ) : A :=
  if n < k then env n else if n = k then x else env (n - 1)

private lemma insertEnv_zero {A : Type u} (x : A) (env : ℕ → A) :
    insertEnv 0 x env = consEnv x env := by
  funext n
  cases n with
  | zero => rfl
  | succ m => simp [insertEnv, consEnv]

private lemma consEnv_insertEnv {A : Type u} (k : ℕ) (a x : A) (env : ℕ → A) :
    consEnv a (insertEnv k x env) = insertEnv (k + 1) x (consEnv a env) := by
  funext n
  cases n with
  | zero => simp [consEnv, insertEnv]
  | succ m =>
    cases m with
    | zero =>
      simp only [consEnv, insertEnv]
      split_ifs <;> first | rfl | omega
    | succ m' =>
      simp only [consEnv, insertEnv, Nat.add_sub_cancel]
      split_ifs <;> first | rfl | omega

/-- Interprets a de Bruijn $\lambda$-term `LTerm A` inside an implicative algebra `A` relative to
an environment `env : ℕ → A`. -/
def eval (A : ImplicativeAlgebra.{u}) (env : ℕ → A) : LTerm A → A
  | .var n => env n
  | .const c => c
  | .app t s => A.app (t.eval A env) (s.eval A env)
  | .lam t => ⨅ a : A, A.imp a (t.eval A (fun n ↦ Nat.casesOn n a env))

/-- Evaluation of a variable `var n`. -/
@[simp, grind =]
lemma eval_var (A : ImplicativeAlgebra.{u}) (env : ℕ → A) (n : ℕ) :
    (LTerm.var n).eval A env = env n := rfl

/-- Evaluation of a constant `const c`. -/
@[simp, grind =]
lemma eval_const (A : ImplicativeAlgebra.{u}) (env : ℕ → A) (c : A) :
    (LTerm.const c).eval A env = c := rfl

/-- Evaluation of an application `app t s`. -/
@[simp, grind =]
lemma eval_app (A : ImplicativeAlgebra.{u}) (env : ℕ → A) (t s : LTerm A) :
    (LTerm.app t s).eval A env = A.app (t.eval A env) (s.eval A env) := rfl

/-- Evaluation of a $\lambda$-abstraction `lam t`. -/
@[simp, grind =]
lemma eval_lam (A : ImplicativeAlgebra.{u}) (env : ℕ → A) (t : LTerm A) :
    (LTerm.lam t).eval A env =
      ⨅ a : A, A.imp a (t.eval A (fun n ↦ Nat.casesOn n a env)) := rfl

private lemma consEnv_eq_casesOn {A : Type u} (a : A) (env : ℕ → A) :
    (fun n ↦ Nat.casesOn n a env) = consEnv a env := by
  funext n
  cases n <;> rfl

private theorem eval_shift_insert {A : ImplicativeAlgebra.{u}} (t : LTerm A) (c : ℕ) (x : A)
    (env : ℕ → A) : (t.shift c).eval A (insertEnv c x env) = t.eval A env := by
  induction t generalizing c env with
  | var n =>
    simp only [shift_var, eval_var, insertEnv]
    split_ifs with h1 h2 h3 <;> try omega
    · rfl
    · simp only [Nat.add_sub_cancel]
  | const _ => rfl
  | app t₁ t₂ ih₁ ih₂ => simp only [shift_app, eval_app, ih₁, ih₂]
  | lam t ih =>
    simp only [shift_lam, eval_lam]
    congr 1
    funext a
    congr 1
    rw [consEnv_eq_casesOn, consEnv_eq_casesOn, consEnv_insertEnv]
    exact ih (c + 1) (consEnv a env)

/-- Weakening invariance of evaluation under de Bruijn shifting at index `0`. -/
theorem eval_shift {A : ImplicativeAlgebra.{u}} (t : LTerm A) (a : A) (env : ℕ → A) :
    (t.shift 0).eval A (fun n ↦ Nat.casesOn n a env) = t.eval A env := by
  rw [consEnv_eq_casesOn, ← insertEnv_zero]
  exact eval_shift_insert t 0 a env

private theorem eval_subst_insert {A : ImplicativeAlgebra.{u}} (t s : LTerm A) (k : ℕ)
    (env : ℕ → A) :
    (t.subst k s).eval A env = t.eval A (insertEnv k (s.eval A env) env) := by
  induction t generalizing k s env with
  | var n =>
    simp only [subst_var, eval_var, insertEnv]
    split_ifs <;> rfl
  | const _ => rfl
  | app t₁ t₂ ih₁ ih₂ => simp only [subst_app, eval_app, ih₁, ih₂]
  | lam t ih =>
    simp only [subst_lam, eval_lam]
    congr 1
    funext a
    congr 1
    rw [consEnv_eq_casesOn, consEnv_eq_casesOn, ih (s.shift 0) (k + 1) (consEnv a env),
      ← consEnv_eq_casesOn, eval_shift, consEnv_eq_casesOn, consEnv_insertEnv]

/-- Substitution lemma for de Bruijn evaluation: `(t.subst0 s).eval A env` equals evaluating `t`
with `s.eval A env` prepended at index `0`. -/
theorem eval_subst0 {A : ImplicativeAlgebra.{u}} (t s : LTerm A) (env : ℕ → A) :
    (t.subst0 s).eval A env = t.eval A (fun n ↦ Nat.casesOn n (s.eval A env) env) := by
  rw [subst0_def, consEnv_eq_casesOn, ← insertEnv_zero]
  exact eval_subst_insert t s 0 env

/-- Single-step call-by-name/full $\beta$-reduction on `LTerm α`. -/
inductive BetaStep {α : Type u} : LTerm α → LTerm α → Prop
  /-- Contract a $\beta$-redex `(λ. t) s ↦ t[s/0]`. -/
  | beta (t s : LTerm α) : BetaStep (.app (.lam t) s) (t.subst0 s)
  /-- Congruent reduction in the left (operator) subterm. -/
  | appL {t t' : LTerm α} (s : LTerm α) : BetaStep t t' → BetaStep (.app t s) (.app t' s)
  /-- Congruent reduction in the right (argument) subterm. -/
  | appR (t : LTerm α) {s s' : LTerm α} : BetaStep s s' → BetaStep (.app t s) (.app t s')
  /-- Congruent reduction under a $\lambda$-binder. -/
  | lam {t t' : LTerm α} : BetaStep t t' → BetaStep (.lam t) (.lam t')

/-- Reflexive-transitive closure of single-step $\beta$-reduction on `LTerm α`. -/
abbrev BetaRed {α : Type u} : LTerm α → LTerm α → Prop :=
  Relation.ReflTransGen BetaStep

/-- Monotonicity of evaluation under single-step $\beta$-reduction. -/
theorem BetaStep.eval_le {A : ImplicativeAlgebra.{u}} {t s : LTerm A} (h : BetaStep t s)
    (env : ℕ → A) : t.eval A env ≤ s.eval A env := by
  induction h generalizing env with
  | beta t s =>
    simp only [eval_app, eval_lam, eval_subst0, ImplicativeAlgebra.app_le_iff]
    exact iInf_le _ (s.eval A env)
  | appL _ _ ih => exact ImplicativeAlgebra.app_mono_left (ih env)
  | appR _ _ ih => exact ImplicativeAlgebra.app_mono_right (ih env)
  | lam _ ih =>
    simp only [eval_lam]
    exact iInf_mono fun a ↦ A.imp_monotone_right (ih (fun n ↦ Nat.casesOn n a env))

/-- Monotonicity of evaluation under multi-step $\beta$-reduction: `t ↠_β s → t.eval ≤ s.eval`. -/
theorem BetaRed.eval_le {A : ImplicativeAlgebra.{u}} {t s : LTerm A} (h : BetaRed t s)
    (env : ℕ → A) : t.eval A env ≤ s.eval A env := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (hstep.eval_le env)

/-- Predicate stating that an `LTerm α` contains no constant parameters. -/
def IsPure {α : Type u} : LTerm α → Prop
  | .var _ => True
  | .const _ => False
  | .app t s => t.IsPure ∧ s.IsPure
  | .lam t => t.IsPure

/-- Pure `var` unfolding. -/
@[simp, grind =] lemma isPure_var {α : Type u} (n : ℕ) : (LTerm.var n : LTerm α).IsPure ↔ True :=
  Iff.rfl

/-- Pure `const` unfolding. -/
@[simp, grind =] lemma isPure_const {α : Type u} (a : α) :
    (LTerm.const a : LTerm α).IsPure ↔ False := Iff.rfl

/-- Pure `app` unfolding. -/
@[simp, grind =] lemma isPure_app {α : Type u} (t s : LTerm α) :
    (LTerm.app t s).IsPure ↔ t.IsPure ∧ s.IsPure := Iff.rfl

/-- Pure `lam` unfolding. -/
@[simp, grind =] lemma isPure_lam {α : Type u} (t : LTerm α) :
    (LTerm.lam t).IsPure ↔ t.IsPure := Iff.rfl

/-- Predicate stating that every constant parameter occurring in `t : LTerm α` belongs to `S`. -/
def ParamsIn {α : Type u} (S : Set α) : LTerm α → Prop
  | .var _ => True
  | .const a => a ∈ S
  | .app t s => t.ParamsIn S ∧ s.ParamsIn S
  | .lam t => t.ParamsIn S

/-- `ParamsIn` unfolding on variables. -/
@[simp, grind =] lemma paramsIn_var {α : Type u} (S : Set α) (n : ℕ) :
    (LTerm.var n).ParamsIn S ↔ True := Iff.rfl

/-- `ParamsIn` unfolding on constants. -/
@[simp, grind =] lemma paramsIn_const {α : Type u} (S : Set α) (a : α) :
    (LTerm.const a).ParamsIn S ↔ a ∈ S := Iff.rfl

/-- `ParamsIn` unfolding on applications. -/
@[simp, grind =] lemma paramsIn_app {α : Type u} (S : Set α) (t s : LTerm α) :
    (LTerm.app t s).ParamsIn S ↔ t.ParamsIn S ∧ s.ParamsIn S := Iff.rfl

/-- `ParamsIn` unfolding on abstractions. -/
@[simp, grind =] lemma paramsIn_lam {α : Type u} (S : Set α) (t : LTerm α) :
    (LTerm.lam t).ParamsIn S ↔ t.ParamsIn S := Iff.rfl

/-- Every pure term trivially satisfies `ParamsIn S` for every set `S`. -/
theorem IsPure.paramsIn {α : Type u} {t : LTerm α} (ht : t.IsPure) (S : Set α) :
    t.ParamsIn S := by
  induction t with
  | var _ => trivial
  | const _ => exact False.elim ht
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | lam _ ih => exact ih ht

/-- Shifting preserves `ParamsIn S`. -/
theorem ParamsIn.shift {α : Type u} {S : Set α} {t : LTerm α} (ht : t.ParamsIn S) (c : ℕ) :
    (t.shift c).ParamsIn S := by
  induction t generalizing c with
  | var _ => trivial
  | const _ => exact ht
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1 c, ih₂ ht.2 c⟩
  | lam _ ih => exact ih ht (c + 1)

private inductive CombTerm (α : Type u) : Type u
  | var : ℕ → CombTerm α
  | const : α → CombTerm α
  | k : CombTerm α
  | s : CombTerm α
  | app : CombTerm α → CombTerm α → CombTerm α

private def CombTerm.eval (A : ImplicativeAlgebra.{u}) (env : ℕ → A) : CombTerm A → A
  | .var n => env n
  | .const c => c
  | .k => A.kComb
  | .s => A.sComb
  | .app u v => A.app (u.eval A env) (v.eval A env)

private def CombTerm.ParamsIn {α : Type u} (S : Set α) : CombTerm α → Prop
  | .var _ => True
  | .const c => c ∈ S
  | .k => True
  | .s => True
  | .app u v => u.ParamsIn S ∧ v.ParamsIn S

private def CombTerm.abstract {α : Type u} : CombTerm α → CombTerm α
  | .var 0 => .app (.app .s .k) .k
  | .var (n + 1) => .app .k (.var n)
  | .const c => .app .k (.const c)
  | .k => .app .k .k
  | .s => .app .k .s
  | .app u v => .app (.app .s u.abstract) v.abstract

private theorem CombTerm.abstract_paramsIn {α : Type u} {S : Set α} {u : CombTerm α}
    (hu : u.ParamsIn S) : u.abstract.ParamsIn S := by
  induction u with
  | var n => cases n <;> simp [CombTerm.abstract, CombTerm.ParamsIn]
  | const _ => exact ⟨trivial, hu⟩
  | k => exact ⟨trivial, trivial⟩
  | s => exact ⟨trivial, trivial⟩
  | app _ _ ih₁ ih₂ => exact ⟨⟨trivial, ih₁ hu.1⟩, ih₂ hu.2⟩

private theorem CombTerm.app_abstract_eval_le {A : ImplicativeAlgebra.{u}} (u : CombTerm A)
    (env : ℕ → A) (a : A) :
    A.app (u.abstract.eval A env) a ≤ u.eval A (consEnv a env) := by
  induction u with
  | var n =>
    cases n with
    | zero => exact ImplicativeAlgebra.iComb_app_le a
    | succ m => exact ImplicativeAlgebra.kComb_app_app_le (env m) a
  | const c => exact ImplicativeAlgebra.kComb_app_app_le c a
  | k => exact ImplicativeAlgebra.kComb_app_app_le A.kComb a
  | s => exact ImplicativeAlgebra.kComb_app_app_le A.sComb a
  | app u₁ u₂ ih₁ ih₂ =>
    refine (ImplicativeAlgebra.sComb_app_app_app_le _ _ a).trans ?_
    exact (ImplicativeAlgebra.app_mono_left ih₁).trans (ImplicativeAlgebra.app_mono_right ih₂)

private theorem CombTerm.eval_mem_separator {A : ImplicativeAlgebra.{u}} {u : CombTerm A}
    {env : ℕ → A} (hu : u.ParamsIn A.separator) (henv : ∀ i, env i ∈ A.separator) :
    u.eval A env ∈ A.separator := by
  induction u with
  | var n => exact henv n
  | const _ => exact hu
  | k => exact A.kComb_mem
  | s => exact A.sComb_mem
  | app _ _ ih₁ ih₂ => exact ImplicativeAlgebra.app_mem_separator (ih₁ hu.1) (ih₂ hu.2)

private def toComb {α : Type u} : LTerm α → CombTerm α
  | .var n => .var n
  | .const c => .const c
  | .app t s => .app (toComb t) (toComb s)
  | .lam t => (toComb t).abstract

private theorem toComb_paramsIn {α : Type u} {S : Set α} {t : LTerm α} (ht : t.ParamsIn S) :
    (toComb t).ParamsIn S := by
  induction t with
  | var _ => trivial
  | const _ => exact ht
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | lam _ ih => exact CombTerm.abstract_paramsIn (ih ht)

private theorem toComb_eval_le {A : ImplicativeAlgebra.{u}} (t : LTerm A) (env : ℕ → A) :
    (toComb t).eval A env ≤ t.eval A env := by
  induction t generalizing env with
  | var _ => exact le_rfl
  | const _ => exact le_rfl
  | app _ _ ih₁ ih₂ =>
    exact (ImplicativeAlgebra.app_mono_left (ih₁ env)).trans
      (ImplicativeAlgebra.app_mono_right (ih₂ env))
  | lam t ih =>
    simp only [eval_lam, le_iInf_iff, ← ImplicativeAlgebra.app_le_iff]
    intro a
    rw [consEnv_eq_casesOn]
    exact (CombTerm.app_abstract_eval_le (toComb t) env a).trans (ih (consEnv a env))

/-- **Separator Soundness Theorem**: any `LTerm A` whose constants and free variables evaluate into
`A.separator` evaluates into `A.separator`. -/
theorem eval_mem_separator {A : ImplicativeAlgebra.{u}} {t : LTerm A} {env : ℕ → A}
    (ht : t.ParamsIn A.separator) (henv : ∀ i, env i ∈ A.separator) :
    t.eval A env ∈ A.separator :=
  A.separator_upper (CombTerm.eval_mem_separator (toComb_paramsIn ht) henv) (toComb_eval_le t env)

/-- Every pure `LTerm A` evaluates into `A.separator` under any separator-valued environment. -/
theorem IsPure.eval_mem_separator {A : ImplicativeAlgebra.{u}} {t : LTerm A} {env : ℕ → A}
    (ht : t.IsPure) (henv : ∀ i, env i ∈ A.separator) : t.eval A env ∈ A.separator :=
  LTerm.eval_mem_separator (ht.paramsIn A.separator) henv

/-- Standard de Bruijn `K` combinator `λ x y. x`. -/
def kLam {α : Type u} : LTerm α := .lam (.lam (.var 1))

/-- Standard de Bruijn `S` combinator `λ x y z. (x z) (y z)`. -/
def sLam {α : Type u} : LTerm α :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Standard de Bruijn false/second-projection combinator `λ x y. y`. -/
def kbarLam {α : Type u} : LTerm α := .lam (.lam (.var 0))

/-- Standard de Bruijn pairing combinator `λ x y f. f x y`. -/
def pLam {α : Type u} : LTerm α :=
  .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))

/-- Standard de Bruijn first-projection combinator `λ z. z kLam`. -/
def p1Lam {α : Type u} : LTerm α := .lam (.app (.var 0) kLam)

/-- Standard de Bruijn second-projection combinator `λ z. z kbarLam`. -/
def p2Lam {α : Type u} : LTerm α := .lam (.app (.var 0) kbarLam)

/-- Standard de Bruijn left-injection combinator `λ x f g. f x`. -/
def j1Lam {α : Type u} : LTerm α := .lam (.lam (.lam (.app (.var 1) (.var 2))))

/-- Standard de Bruijn right-injection combinator `λ y f g. g y`. -/
def j2Lam {α : Type u} : LTerm α := .lam (.lam (.lam (.app (.var 0) (.var 2))))

/-- Standard de Bruijn sum-elimination combinator `λ z f g. z f g`. -/
def eLam {α : Type u} : LTerm α :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))

/-- Turing's fixed-point combinator `Θ = u u` with `u = λ x y. y (x x y)`. -/
def turingY {α : Type u} : LTerm α :=
  let u : LTerm α := .lam (.lam (.app (.var 0) (.app (.app (.var 1) (.var 1)) (.var 0))))
  .app u u

/-- Every standard combinator (`kLam` through `turingY`) is pure (`IsPure`). -/
@[simp] theorem isPure_kLam {α : Type u} : (kLam : LTerm α).IsPure := trivial

@[simp] theorem isPure_sLam {α : Type u} : (sLam : LTerm α).IsPure := by simp [sLam]

@[simp] theorem isPure_kbarLam {α : Type u} : (kbarLam : LTerm α).IsPure := trivial

@[simp] theorem isPure_pLam {α : Type u} : (pLam : LTerm α).IsPure := by simp [pLam]

@[simp] theorem isPure_p1Lam {α : Type u} : (p1Lam : LTerm α).IsPure := by simp [p1Lam]

@[simp] theorem isPure_p2Lam {α : Type u} : (p2Lam : LTerm α).IsPure := by simp [p2Lam]

@[simp] theorem isPure_j1Lam {α : Type u} : (j1Lam : LTerm α).IsPure := by simp [j1Lam]

@[simp] theorem isPure_j2Lam {α : Type u} : (j2Lam : LTerm α).IsPure := by simp [j2Lam]

@[simp] theorem isPure_eLam {α : Type u} : (eLam : LTerm α).IsPure := by simp [eLam]

@[simp] theorem isPure_turingY {α : Type u} : (turingY : LTerm α).IsPure := by simp [turingY]

lemma kLam_def {α : Type u} : (kLam : LTerm α) = .lam (.lam (.var 1)) := rfl

lemma sLam_def {α : Type u} :
    (sLam : LTerm α) =
      .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) :=
  rfl

lemma kbarLam_def {α : Type u} : (kbarLam : LTerm α) = .lam (.lam (.var 0)) := rfl

lemma pLam_def {α : Type u} :
    (pLam : LTerm α) = .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1)))) := rfl

lemma p1Lam_def {α : Type u} : (p1Lam : LTerm α) = .lam (.app (.var 0) kLam) := rfl

lemma p2Lam_def {α : Type u} : (p2Lam : LTerm α) = .lam (.app (.var 0) kbarLam) := rfl

lemma j1Lam_def {α : Type u} :
    (j1Lam : LTerm α) = .lam (.lam (.lam (.app (.var 1) (.var 2)))) := rfl

lemma j2Lam_def {α : Type u} :
    (j2Lam : LTerm α) = .lam (.lam (.lam (.app (.var 0) (.var 2)))) := rfl

lemma eLam_def {α : Type u} :
    (eLam : LTerm α) = .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0)))) := rfl

@[simp] theorem paramsIn_kLam {α : Type u} (S : Set α) : (kLam : LTerm α).ParamsIn S :=
  isPure_kLam.paramsIn S

@[simp] theorem paramsIn_sLam {α : Type u} (S : Set α) : (sLam : LTerm α).ParamsIn S :=
  isPure_sLam.paramsIn S

@[simp] theorem paramsIn_kbarLam {α : Type u} (S : Set α) : (kbarLam : LTerm α).ParamsIn S :=
  isPure_kbarLam.paramsIn S

@[simp] theorem paramsIn_pLam {α : Type u} (S : Set α) : (pLam : LTerm α).ParamsIn S :=
  isPure_pLam.paramsIn S

@[simp] theorem paramsIn_p1Lam {α : Type u} (S : Set α) : (p1Lam : LTerm α).ParamsIn S :=
  isPure_p1Lam.paramsIn S

@[simp] theorem paramsIn_p2Lam {α : Type u} (S : Set α) : (p2Lam : LTerm α).ParamsIn S :=
  isPure_p2Lam.paramsIn S

@[simp] theorem paramsIn_j1Lam {α : Type u} (S : Set α) : (j1Lam : LTerm α).ParamsIn S :=
  isPure_j1Lam.paramsIn S

@[simp] theorem paramsIn_j2Lam {α : Type u} (S : Set α) : (j2Lam : LTerm α).ParamsIn S :=
  isPure_j2Lam.paramsIn S

@[simp] theorem paramsIn_eLam {α : Type u} (S : Set α) : (eLam : LTerm α).ParamsIn S :=
  isPure_eLam.paramsIn S

/-- Exact evaluation of `kLam` in any implicative algebra equals `A.kComb`. -/
@[simp]
theorem kLam_eval (A : ImplicativeAlgebra.{u}) (env : ℕ → A) :
    kLam.eval A env = A.kComb := by
  simp only [kLam, eval_lam, eval_var, ImplicativeAlgebra.kComb_def]
  congr 1
  funext a
  exact A.imp_iInf a fun b ↦ A.imp b a

/-- Exact evaluation of `sLam` in any implicative algebra equals `A.sComb`. -/
@[simp]
theorem sLam_eval (A : ImplicativeAlgebra.{u}) (env : ℕ → A) :
    sLam.eval A env = A.sComb := by
  have heval : sLam.eval A env =
      ⨅ a : A, ⨅ b : A, ⨅ c : A, A.imp a (A.imp b (A.imp c (A.app (A.app a c) (A.app b c)))) := by
    simp only [sLam, eval_lam, eval_app, eval_var]
    refine iInf_congr fun a ↦ ?_
    rw [A.imp_iInf a]
    refine iInf_congr fun b ↦ ?_
    rw [A.imp_iInf b, A.imp_iInf a]
    refine iInf_congr fun c ↦ ?_
    rfl
  rw [heval]
  refine le_antisymm ?_ ?_
  · simp only [ImplicativeAlgebra.sComb_def, le_iInf_iff]
    intro a b c
    refine (iInf_le _ (A.imp a (A.imp b c))).trans
      ((iInf_le _ (A.imp a b)).trans ((iInf_le _ a).trans ?_))
    refine A.imp_monotone_right (A.imp_monotone_right (A.imp_monotone_right ?_))
    have h₁ : A.app (A.app (A.imp a (A.imp b c)) a) (A.app (A.imp a b) a) ≤
        A.app (A.imp b c) (A.app (A.imp a b) a) :=
      ImplicativeAlgebra.app_mono_left (ImplicativeAlgebra.app_imp_self_le a (A.imp b c))
    have h₂ : A.app (A.imp b c) (A.app (A.imp a b) a) ≤ A.app (A.imp b c) b :=
      ImplicativeAlgebra.app_mono_right (ImplicativeAlgebra.app_imp_self_le a b)
    exact h₁.trans (h₂.trans (ImplicativeAlgebra.app_imp_self_le b c))
  · simp only [le_iInf_iff, ← ImplicativeAlgebra.app_le_iff]
    exact fun a b c ↦ ImplicativeAlgebra.sComb_app_app_app_le a b c

/-- Turing's fixed-point reduction `Θ f ↠_β f (Θ f)`. -/
theorem betaRed_turingY_app {α : Type u} (f : LTerm α) :
    BetaRed (.app turingY f) (.app f (.app turingY f)) := by
  let u : LTerm α := .lam (.lam (.app (.var 0) (.app (.app (.var 1) (.var 1)) (.var 0))))
  have h1 : BetaStep (.app turingY f)
      (.app (.lam (.app (.var 0) (.app turingY (.var 0)))) f) := by
    refine BetaStep.appL f ?_
    simpa [turingY, u, subst0, shift] using
      BetaStep.beta (.lam (.app (.var 0) (.app (.app (.var 1) (.var 1)) (.var 0)))) u
  have h2 : BetaStep (.app (.lam (.app (.var 0) (.app turingY (.var 0)))) f)
      (.app f (.app turingY f)) := by
    simpa [turingY, u, subst0, shift] using
      BetaStep.beta (.app (.var 0) (.app turingY (.var 0))) f
  exact (Relation.ReflTransGen.single h1).tail h2

end LTerm

end LambdaCalculus

section ConnectivesAndTyping

namespace ImplicativeAlgebra

variable (A : ImplicativeAlgebra.{u})

/-- Implicative product encoding `a × b := ⋀ x, ((a → b → x) → x)`. -/
def prod (a b : A) : A :=
  ⨅ x : A, A.imp (A.imp a (A.imp b x)) x

/-- Definitional expansion of `ImplicativeAlgebra.prod`. -/
lemma prod_def (a b : A) : A.prod a b = ⨅ x : A, A.imp (A.imp a (A.imp b x)) x := rfl

/-- Implicative sum encoding `a + b := ⋀ x, ((a → x) → (b → x) → x)`. -/
def sum (a b : A) : A :=
  ⨅ x : A, A.imp (A.imp a x) (A.imp (A.imp b x) x)

/-- Definitional expansion of `ImplicativeAlgebra.sum`. -/
lemma sum_def (a b : A) : A.sum a b = ⨅ x : A, A.imp (A.imp a x) (A.imp (A.imp b x) x) := rfl

/-- Implicative indexed universal quantification `∀ i, f i := ⋀ i, f i`. -/
def iForall {ι : Sort*} (f : ι → A) : A :=
  ⨅ i, f i

/-- Definitional expansion of `ImplicativeAlgebra.iForall`. -/
lemma iForall_def {ι : Sort*} (f : ι → A) : A.iForall f = ⨅ i, f i := rfl

/-- Implicative indexed existential encoding `∃ i, f i := ⋀ x, ((⋀ i, f i → x) → x)`. -/
def iExists {ι : Sort*} (f : ι → A) : A :=
  ⨅ x : A, A.imp (⨅ i, A.imp (f i) x) x

/-- Definitional expansion of `ImplicativeAlgebra.iExists`. -/
lemma iExists_def {ι : Sort*} (f : ι → A) :
    A.iExists f = ⨅ x : A, A.imp (⨅ i, A.imp (f i) x) x := rfl

variable {A}

/-- Soundness of the application typing rule. -/
theorem app_rule {t s : LTerm A} {env : ℕ → A} {a b : A}
    (ht : t.eval A env ≤ A.imp a b) (hs : s.eval A env ≤ a) :
    (LTerm.app t s).eval A env ≤ b :=
  (app_mono_left ht).trans ((app_mono_right hs).trans (app_imp_self_le a b))

/-- Soundness of the $\lambda$-abstraction typing rule. -/
theorem lam_rule {t : LTerm A} {env : ℕ → A} {a b : A}
    (ht : ∀ x : A, x ≤ a → t.eval A (fun n ↦ Nat.casesOn n x env) ≤ b) :
    (LTerm.lam t).eval A env ≤ A.imp a b :=
  (iInf_le _ a).trans (A.imp_monotone_right (ht a le_rfl))

private theorem kbarLam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.kbarLam.eval A env ≤ A.imp a (A.imp b b) :=
  lam_rule fun _ _ ↦ lam_rule fun _ hy ↦ hy

private theorem pLam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.pLam.eval A env ≤ A.imp a (A.imp b (A.prod a b)) := by
  refine lam_rule fun x hx ↦ lam_rule fun y hy ↦ ?_
  simp only [prod_def, LTerm.eval_lam, le_iInf_iff]
  intro c
  refine (iInf_le _ (A.imp a (A.imp b c))).trans (A.imp_monotone_right ?_)
  refine (app_mono_right hy).trans ?_
  refine (app_mono_left ((app_mono_right hx).trans (app_imp_self_le a (A.imp b c)))).trans ?_
  exact app_imp_self_le b c

private theorem p1Lam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.p1Lam.eval A env ≤ A.imp (A.prod a b) a := by
  refine lam_rule fun z hz ↦ ?_
  have hz' : z ≤ A.imp (A.imp a (A.imp b a)) a := hz.trans (iInf_le _ a)
  have hk : (LTerm.kLam : LTerm A).eval A (fun n ↦ Nat.casesOn n z env) ≤
      A.imp a (A.imp b a) := by
    rw [LTerm.kLam_eval]
    exact (iInf_le _ a).trans (iInf_le _ b)
  exact app_rule hz' hk

private theorem p2Lam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.p2Lam.eval A env ≤ A.imp (A.prod a b) b := by
  refine lam_rule fun z hz ↦ ?_
  have hz' : z ≤ A.imp (A.imp a (A.imp b b)) b := hz.trans (iInf_le _ b)
  exact app_rule hz' (kbarLam_eval_le _ a b)

private theorem j1Lam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.j1Lam.eval A env ≤ A.imp a (A.sum a b) := by
  refine lam_rule fun x hx ↦ ?_
  simp only [sum_def, LTerm.eval_lam, le_iInf_iff]
  intro c
  refine lam_rule fun f hf ↦ lam_rule fun _ _ ↦ ?_
  exact app_rule hf hx

private theorem j2Lam_eval_le (env : ℕ → A) (a b : A) :
    LTerm.j2Lam.eval A env ≤ A.imp b (A.sum a b) := by
  refine lam_rule fun y hy ↦ ?_
  simp only [sum_def, LTerm.eval_lam, le_iInf_iff]
  intro c
  refine lam_rule fun f _ ↦ lam_rule fun g hg ↦ ?_
  have hg' : (LTerm.var 0 : LTerm A).eval A
      (fun n ↦ Nat.casesOn n g (fun m ↦ Nat.casesOn m f (fun k ↦ Nat.casesOn k y env))) ≤
      A.imp b c := hg
  have hy' : (LTerm.var 2 : LTerm A).eval A
      (fun n ↦ Nat.casesOn n g (fun m ↦ Nat.casesOn m f (fun k ↦ Nat.casesOn k y env))) ≤ b :=
    hy
  exact @app_rule A (.var 0) (.var 2) _ b c hg' hy'

private theorem eLam_eval_le (env : ℕ → A) (a b c : A) :
    LTerm.eLam.eval A env ≤ A.imp (A.sum a b) (A.imp (A.imp a c) (A.imp (A.imp b c) c)) := by
  refine lam_rule fun z hz ↦ lam_rule fun f hf ↦ lam_rule fun g hg ↦ ?_
  have hz' : z ≤ A.imp (A.imp a c) (A.imp (A.imp b c) c) := hz.trans (iInf_le _ c)
  exact app_rule (app_rule hz' hf) hg

/-- Soundness of product introduction via `pLam`. -/
theorem pair_rule {t s : LTerm A} {env : ℕ → A} {a b : A}
    (ht : t.eval A env ≤ a) (hs : s.eval A env ≤ b) :
    (LTerm.app (LTerm.app LTerm.pLam t) s).eval A env ≤ A.prod a b :=
  app_rule (app_rule (pLam_eval_le env a b) ht) hs

/-- Soundness of first product projection via `p1Lam`. -/
theorem fst_rule {t : LTerm A} {env : ℕ → A} {a b : A} (ht : t.eval A env ≤ A.prod a b) :
    (LTerm.app LTerm.p1Lam t).eval A env ≤ a :=
  app_rule (p1Lam_eval_le env a b) ht

/-- Soundness of second product projection via `p2Lam`. -/
theorem snd_rule {t : LTerm A} {env : ℕ → A} {a b : A} (ht : t.eval A env ≤ A.prod a b) :
    (LTerm.app LTerm.p2Lam t).eval A env ≤ b :=
  app_rule (p2Lam_eval_le env a b) ht

/-- Soundness of left sum injection via `j1Lam`. -/
theorem inl_rule {t : LTerm A} {env : ℕ → A} {a b : A} (ht : t.eval A env ≤ a) :
    (LTerm.app LTerm.j1Lam t).eval A env ≤ A.sum a b :=
  app_rule (j1Lam_eval_le env a b) ht

/-- Soundness of right sum injection via `j2Lam`. -/
theorem inr_rule {t : LTerm A} {env : ℕ → A} {a b : A} (ht : t.eval A env ≤ b) :
    (LTerm.app LTerm.j2Lam t).eval A env ≤ A.sum a b :=
  app_rule (j2Lam_eval_le env a b) ht

/-- Soundness of sum elimination via `eLam`. -/
theorem sumElim_rule {t u v : LTerm A} {env : ℕ → A} {a b c : A}
    (ht : t.eval A env ≤ A.sum a b) (hu : u.eval A env ≤ A.imp a c)
    (hv : v.eval A env ≤ A.imp b c) :
    (LTerm.app (LTerm.app (LTerm.app LTerm.eLam t) u) v).eval A env ≤ c :=
  app_rule (app_rule (app_rule (eLam_eval_le env a b c) ht) hu) hv

/-- Soundness of universal introduction. -/
theorem forallIntro_rule {ι : Sort*} {t : LTerm A} {env : ℕ → A} {f : ι → A}
    (ht : ∀ i, t.eval A env ≤ f i) : t.eval A env ≤ A.iForall f :=
  le_iInf ht

/-- Soundness of universal elimination. -/
theorem forallElim_rule {ι : Sort*} {t : LTerm A} {env : ℕ → A} {f : ι → A}
    (ht : t.eval A env ≤ A.iForall f) (i : ι) : t.eval A env ≤ f i :=
  ht.trans (iInf_le f i)

/-- Soundness of existential introduction using the Church existential wrapper
`λ k. k t↑`. -/
theorem existsIntro_rule {ι : Sort*} {t : LTerm A} {env : ℕ → A} {f : ι → A} (i : ι)
    (ht : t.eval A env ≤ f i) :
    (LTerm.lam (.app (.var 0) (t.shift 0))).eval A env ≤ A.iExists f := by
  simp only [iExists_def, le_iInf_iff]
  intro c
  refine lam_rule fun k hk ↦ ?_
  have hk' : (LTerm.var 0 : LTerm A).eval A (fun n ↦ Nat.casesOn n k env) ≤ A.imp (f i) c :=
    hk.trans (iInf_le (fun j ↦ A.imp (f j) c) i)
  have ht' : (t.shift 0).eval A (fun n ↦ Nat.casesOn n k env) ≤ f i := by
    rw [LTerm.eval_shift]
    exact ht
  exact app_rule hk' ht'

/-- Soundness of existential elimination: given `t ≤ ∃ i, f i` and a uniform body `u` typed in
context `y ≤ f i` for every `i`, `t (λ y. u)` evaluates `≤ c`. -/
theorem existsElim_rule {ι : Sort*} {t u : LTerm A} {env : ℕ → A} {f : ι → A} {c : A}
    (ht : t.eval A env ≤ A.iExists f)
    (hu : ∀ i, ∀ y : A, y ≤ f i → u.eval A (fun n ↦ Nat.casesOn n y env) ≤ c) :
    (LTerm.app t (.lam u)).eval A env ≤ c := by
  have ht' : t.eval A env ≤ A.imp (⨅ i, A.imp (f i) c) c := ht.trans (iInf_le _ c)
  have hlam : (LTerm.lam u).eval A env ≤ ⨅ i, A.imp (f i) c :=
    le_iInf fun i ↦ lam_rule (hu i)
  exact app_rule ht' hlam

variable (A)

/-- Uniform implicative entailment between `A`-valued predicates on `X`:
`φ ⊢_Σ ψ` iff `⋀_{x ∈ X} (φ(x) → ψ(x)) ∈ A.separator`. -/
def entails {X : Type*} (φ ψ : X → A) : Prop :=
  (⨅ x : X, A.imp (φ x) (ψ x)) ∈ A.separator

/-- Definitional unfolding of `ImplicativeAlgebra.entails`. -/
lemma entails_def {X : Type*} (φ ψ : X → A) :
    A.entails φ ψ ↔ (⨅ x : X, A.imp (φ x) (ψ x)) ∈ A.separator := Iff.rfl

/-- Uniform implicative equivalence between `A`-valued predicates on `X`. -/
def equiv {X : Type*} (φ ψ : X → A) : Prop :=
  A.entails φ ψ ∧ A.entails ψ φ

/-- Definitional unfolding of `ImplicativeAlgebra.equiv`. -/
lemma equiv_def {X : Type*} (φ ψ : X → A) :
    A.equiv φ ψ ↔ A.entails φ ψ ∧ A.entails ψ φ := Iff.rfl

variable {A}

/-- Uniform entailment is reflexive. -/
theorem entails_refl {X : Type*} (φ : X → A) : A.entails φ φ := by
  refine A.separator_upper A.iComb_mem_separator (le_iInf fun x ↦ ?_)
  exact (app_le_iff A.iComb (φ x) (φ x)).mp (iComb_app_le (φ x))

/-- Pointwise order `≤` implies uniform entailment. -/
theorem entails_of_le {X : Type*} {φ ψ : X → A} (h : ∀ x, φ x ≤ ψ x) : A.entails φ ψ := by
  refine A.separator_upper A.iComb_mem_separator (le_iInf fun x ↦ ?_)
  exact ((app_le_iff A.iComb (φ x) (φ x)).mp (iComb_app_le (φ x))).trans
    (A.imp_monotone_right (h x))

/-- Uniform entailment is transitive. -/
theorem entails_trans {X : Type*} {φ ψ χ : X → A}
    (h₁ : A.entails φ ψ) (h₂ : A.entails ψ χ) : A.entails φ χ := by
  let b : LTerm A := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
  have hb : b.IsPure := by simp [b]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : (LTerm.app (LTerm.app b (.const (⨅ x, A.imp (ψ x) (χ x))))
      (.const (⨅ x, A.imp (φ x) (ψ x)))).eval A env ∈ A.separator :=
    LTerm.eval_mem_separator ⟨⟨hb.paramsIn A.separator, h₂⟩, h₁⟩ fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hr₂ : (LTerm.const (⨅ y, A.imp (ψ y) (χ y))).eval A env ≤ A.imp (ψ x) (χ x) := iInf_le _ x
  have hr₁ : (LTerm.const (⨅ y, A.imp (φ y) (ψ y))).eval A env ≤ A.imp (φ x) (ψ x) := iInf_le _ x
  have hle : b.eval A env ≤
      A.imp (A.imp (ψ x) (χ x)) (A.imp (A.imp (φ x) (ψ x)) (A.imp (φ x) (χ x))) := by
    refine lam_rule fun f hf ↦ lam_rule fun g hg ↦ lam_rule fun a ha ↦ ?_
    exact app_rule hf (app_rule hg ha)
  exact app_rule (app_rule hle hr₂) hr₁

/-- Reindexing along any function `f : Y → X` preserves uniform entailment. -/
theorem entails_comp {X Y : Type*} (f : Y → X) {φ ψ : X → A} (h : A.entails φ ψ) :
    A.entails (φ ∘ f) (ψ ∘ f) :=
  A.separator_upper h (le_iInf fun y ↦ iInf_le _ (f y))

/-- Uniform entailment is antitone in the antecedent and monotone in the consequent of `imp`. -/
theorem entails_imp_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (hφ : A.entails φ₂ φ₁) (hψ : A.entails ψ₁ ψ₂) :
    A.entails (fun x ↦ A.imp (φ₁ x) (ψ₁ x)) (fun x ↦ A.imp (φ₂ x) (ψ₂ x)) := by
  let c : LTerm A :=
    .lam (.lam (.lam (.lam (.app (.var 3) (.app (.var 1) (.app (.var 2) (.var 0)))))))
  have hc : c.IsPure := by simp [c]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : (LTerm.app (LTerm.app c (.const (⨅ x, A.imp (ψ₁ x) (ψ₂ x))))
      (.const (⨅ x, A.imp (φ₂ x) (φ₁ x)))).eval A env ∈ A.separator :=
    LTerm.eval_mem_separator ⟨⟨hc.paramsIn A.separator, hψ⟩, hφ⟩ fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hrψ : (LTerm.const (⨅ y, A.imp (ψ₁ y) (ψ₂ y))).eval A env ≤ A.imp (ψ₁ x) (ψ₂ x) :=
    iInf_le _ x
  have hrφ : (LTerm.const (⨅ y, A.imp (φ₂ y) (φ₁ y))).eval A env ≤ A.imp (φ₂ x) (φ₁ x) :=
    iInf_le _ x
  have hle : c.eval A env ≤
      A.imp (A.imp (ψ₁ x) (ψ₂ x)) (A.imp (A.imp (φ₂ x) (φ₁ x))
        (A.imp (A.imp (φ₁ x) (ψ₁ x)) (A.imp (φ₂ x) (ψ₂ x)))) := by
    refine lam_rule fun g hg ↦ lam_rule fun f hf ↦ lam_rule fun h hh ↦ lam_rule fun u hu ↦ ?_
    exact app_rule hg (app_rule hh (app_rule hf hu))
  exact app_rule (app_rule hle hrψ) hrφ

/-- Monotonicity of `prod` under uniform entailment. -/
theorem entails_prod_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (h₁ : A.entails φ₁ φ₂) (h₂ : A.entails ψ₁ ψ₂) :
    A.entails (fun x ↦ A.prod (φ₁ x) (ψ₁ x)) (fun x ↦ A.prod (φ₂ x) (ψ₂ x)) := by
  let c : LTerm A :=
    .lam (.lam (.lam (.lam (.app (.var 1)
      (.lam (.lam (.app (.app (.var 2) (.app (.var 5) (.var 1)))
        (.app (.var 4) (.var 0)))))))))
  have hc : c.IsPure := by simp [c]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : (LTerm.app (LTerm.app c (.const (⨅ x, A.imp (φ₁ x) (φ₂ x))))
      (.const (⨅ x, A.imp (ψ₁ x) (ψ₂ x)))).eval A env ∈ A.separator :=
    LTerm.eval_mem_separator ⟨⟨hc.paramsIn A.separator, h₁⟩, h₂⟩ fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hr₁ : (LTerm.const (⨅ y, A.imp (φ₁ y) (φ₂ y))).eval A env ≤ A.imp (φ₁ x) (φ₂ x) :=
    iInf_le _ x
  have hr₂ : (LTerm.const (⨅ y, A.imp (ψ₁ y) (ψ₂ y))).eval A env ≤ A.imp (ψ₁ x) (ψ₂ x) :=
    iInf_le _ x
  have hle : c.eval A env ≤
      A.imp (A.imp (φ₁ x) (φ₂ x)) (A.imp (A.imp (ψ₁ x) (ψ₂ x))
        (A.imp (A.prod (φ₁ x) (ψ₁ x)) (A.prod (φ₂ x) (ψ₂ x)))) := by
    refine lam_rule fun r₁ hr₁ ↦ lam_rule fun r₂ hr₂ ↦ lam_rule fun p hp ↦ ?_
    simp only [prod_def, LTerm.eval_lam, le_iInf_iff]
    intro d
    refine lam_rule fun f hf ↦ ?_
    have hp' : p ≤ A.imp (A.imp (φ₁ x) (A.imp (ψ₁ x) d)) d := hp.trans (iInf_le _ d)
    refine app_rule hp' (lam_rule fun a ha ↦ lam_rule fun b hb ↦ ?_)
    exact app_rule (app_rule hf (app_rule hr₁ ha)) (app_rule hr₂ hb)
  exact app_rule (app_rule hle hr₁) hr₂

/-- Monotonicity of `sum` under uniform entailment. -/
theorem entails_sum_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (h₁ : A.entails φ₁ φ₂) (h₂ : A.entails ψ₁ ψ₂) :
    A.entails (fun x ↦ A.sum (φ₁ x) (ψ₁ x)) (fun x ↦ A.sum (φ₂ x) (ψ₂ x)) := by
  let c : LTerm A :=
    .lam (.lam (.lam (.lam (.lam (.app (.app (.var 2)
      (.lam (.app (.var 2) (.app (.var 5) (.var 0)))))
      (.lam (.app (.var 1) (.app (.var 4) (.var 0)))))))))
  have hc : c.IsPure := by simp [c]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : (LTerm.app (LTerm.app c (.const (⨅ x, A.imp (φ₁ x) (φ₂ x))))
      (.const (⨅ x, A.imp (ψ₁ x) (ψ₂ x)))).eval A env ∈ A.separator :=
    LTerm.eval_mem_separator ⟨⟨hc.paramsIn A.separator, h₁⟩, h₂⟩ fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hr₁ : (LTerm.const (⨅ y, A.imp (φ₁ y) (φ₂ y))).eval A env ≤ A.imp (φ₁ x) (φ₂ x) :=
    iInf_le _ x
  have hr₂ : (LTerm.const (⨅ y, A.imp (ψ₁ y) (ψ₂ y))).eval A env ≤ A.imp (ψ₁ x) (ψ₂ x) :=
    iInf_le _ x
  have hle : c.eval A env ≤
      A.imp (A.imp (φ₁ x) (φ₂ x)) (A.imp (A.imp (ψ₁ x) (ψ₂ x))
        (A.imp (A.sum (φ₁ x) (ψ₁ x)) (A.sum (φ₂ x) (ψ₂ x)))) := by
    refine lam_rule fun r₁ hr₁ ↦ lam_rule fun r₂ hr₂ ↦ lam_rule fun s hs ↦ ?_
    simp only [sum_def, LTerm.eval_lam, le_iInf_iff]
    intro d
    refine lam_rule fun f hf ↦ lam_rule fun g hg ↦ ?_
    have hs' : s ≤ A.imp (A.imp (φ₁ x) d) (A.imp (A.imp (ψ₁ x) d) d) := hs.trans (iInf_le _ d)
    refine app_rule (app_rule hs' (lam_rule fun a ha ↦ ?_)) (lam_rule fun b hb ↦ ?_)
    · exact app_rule hf (app_rule hr₁ ha)
    · exact app_rule hg (app_rule hr₂ hb)
  exact app_rule (app_rule hle hr₁) hr₂

/-- Monotonicity of `iForall` under uniform indexed entailment. -/
theorem entails_iForall_congr {X : Type*} {ι : Sort*} {φ ψ : X → ι → A}
    (h : (⨅ x : X, ⨅ i : ι, A.imp (φ x i) (ψ x i)) ∈ A.separator) :
    A.entails (fun x ↦ A.iForall (φ x)) (fun x ↦ A.iForall (ψ x)) := by
  refine A.separator_upper h (le_iInf fun x ↦ ?_)
  simp only [iForall_def, A.imp_iInf, le_iInf_iff]
  intro i
  exact (iInf_le _ x).trans ((iInf_le _ i).trans (A.imp_antitone_left (iInf_le _ i)))

/-- Monotonicity of `iExists` under uniform indexed entailment. -/
theorem entails_iExists_congr {X : Type*} {ι : Sort*} {φ ψ : X → ι → A}
    (h : (⨅ x : X, ⨅ i : ι, A.imp (φ x i) (ψ x i)) ∈ A.separator) :
    A.entails (fun x ↦ A.iExists (φ x)) (fun x ↦ A.iExists (ψ x)) := by
  let c : LTerm A :=
    .lam (.lam (.lam (.app (.var 1) (.lam (.app (.var 1) (.app (.var 3) (.var 0)))))))
  have hc : c.IsPure := by simp [c]
  let env : ℕ → A := fun _ ↦ A.iComb
  have hmem : (LTerm.app c (.const (⨅ x : X, ⨅ i : ι, A.imp (φ x i) (ψ x i)))).eval A env ∈
      A.separator :=
    LTerm.eval_mem_separator ⟨hc.paramsIn A.separator, h⟩ fun _ ↦ A.iComb_mem_separator
  refine A.separator_upper hmem (le_iInf fun x ↦ ?_)
  have hr : (LTerm.const (⨅ y : X, ⨅ i : ι, A.imp (φ y i) (ψ y i))).eval A env ≤
      ⨅ i : ι, A.imp (φ x i) (ψ x i) := iInf_le _ x
  have hle : c.eval A env ≤
      A.imp (⨅ i : ι, A.imp (φ x i) (ψ x i)) (A.imp (A.iExists (φ x)) (A.iExists (ψ x))) := by
    refine lam_rule fun r hr ↦ lam_rule fun e he ↦ ?_
    simp only [iExists_def, LTerm.eval_lam, le_iInf_iff]
    intro d
    refine lam_rule fun k hk ↦ ?_
    have he' : e ≤ A.imp (⨅ i : ι, A.imp (φ x i) d) d := he.trans (iInf_le _ d)
    refine app_rule he' (le_iInf fun i ↦ lam_rule fun a ha ↦ ?_)
    exact app_rule (hk.trans (iInf_le _ i)) (app_rule (hr.trans (iInf_le _ i)) ha)
  exact app_rule hle hr

/-- Uniform implicative equivalence `A.equiv` is an equivalence relation on `X → A`. -/
theorem equiv_equivalence {X : Type*} : Equivalence (A.equiv (X := X)) where
  refl φ := ⟨entails_refl φ, entails_refl φ⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨entails_trans h₁.1 h₂.1, entails_trans h₂.2 h₁.2⟩

/-- Congruence of `imp` under uniform implicative equivalence. -/
theorem equiv_imp_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (hφ : A.equiv φ₁ φ₂) (hψ : A.equiv ψ₁ ψ₂) :
    A.equiv (fun x ↦ A.imp (φ₁ x) (ψ₁ x)) (fun x ↦ A.imp (φ₂ x) (ψ₂ x)) :=
  ⟨entails_imp_congr hφ.2 hψ.1, entails_imp_congr hφ.1 hψ.2⟩

/-- Congruence of `prod` under uniform implicative equivalence. -/
theorem equiv_prod_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (h₁ : A.equiv φ₁ φ₂) (h₂ : A.equiv ψ₁ ψ₂) :
    A.equiv (fun x ↦ A.prod (φ₁ x) (ψ₁ x)) (fun x ↦ A.prod (φ₂ x) (ψ₂ x)) :=
  ⟨entails_prod_congr h₁.1 h₂.1, entails_prod_congr h₁.2 h₂.2⟩

/-- Congruence of `sum` under uniform implicative equivalence. -/
theorem equiv_sum_congr {X : Type*} {φ₁ φ₂ ψ₁ ψ₂ : X → A}
    (h₁ : A.equiv φ₁ φ₂) (h₂ : A.equiv ψ₁ ψ₂) :
    A.equiv (fun x ↦ A.sum (φ₁ x) (ψ₁ x)) (fun x ↦ A.sum (φ₂ x) (ψ₂ x)) :=
  ⟨entails_sum_congr h₁.1 h₂.1, entails_sum_congr h₁.2 h₂.2⟩

end ImplicativeAlgebra

end ConnectivesAndTyping

section RealizationsAndClassicality

namespace ImplicativeAlgebra

/-- Every frame (complete Heyting algebra) `H` defines an implicative algebra with Heyting
implication `⇨` and trivial separator `{⊤}`. -/
def ofFrame (H : Type u) [Order.Frame H] : ImplicativeAlgebra.{u} where
  carrier := H
  imp a b := a ⇨ b
  imp_antitone_left h := himp_le_himp_right h
  imp_monotone_right h := himp_le_himp_left h
  imp_sInf a S := by
    rw [sInf_eq_iInf', sInf_image', himp_iInf_eq]
  separator := {⊤}
  separator_upper ha hab := by
    rw [Set.mem_singleton_iff] at ha ⊢
    exact top_unique (ha ▸ hab)
  separator_mp ha hab := by
    rw [Set.mem_singleton_iff] at ha hab ⊢
    rw [ha, top_himp] at hab
    exact hab
  kComb_mem := by
    rw [Set.mem_singleton_iff, iInf_eq_top]
    intro a
    rw [iInf_eq_top]
    intro b
    exact himp_eq_top_iff.mpr (le_himp_iff.mpr inf_le_left)
  sComb_mem := by
    rw [Set.mem_singleton_iff, iInf_eq_top]
    intro a
    rw [iInf_eq_top]
    intro b
    rw [iInf_eq_top]
    intro c
    rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
    calc
      (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a = ((a ⇨ (b ⇨ c)) ⊓ a) ⊓ ((a ⇨ b) ⊓ a) := by ac_rfl
      _ ≤ (b ⇨ c) ⊓ b := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ c := himp_inf_le

/-- Definitional expansion of the carrier of `ofFrame H`. -/
@[simp]
lemma ofFrame_carrier (H : Type u) [Order.Frame H] : (ofFrame H).carrier = H := rfl

/-- Definitional expansion of `imp` in `ofFrame H`. -/
@[simp, grind =]
lemma ofFrame_imp (H : Type u) [Order.Frame H] (a b : H) :
    (ofFrame H).imp a b = (a ⇨ b) := rfl

/-- Membership characterization for the separator of `ofFrame H`. -/
@[simp, grind =]
lemma mem_ofFrame_separator_iff (H : Type u) [Order.Frame H] (a : H) :
    a ∈ (ofFrame H).separator ↔ a = ⊤ := Iff.rfl

/-- Every total combinatory algebra `(R, ·)` defines an implicative algebra on the power set
`Set R` with realizability arrow `U ⇒ V := {r | ∀ a ∈ U, r * a ∈ V}` and separator
`{S | S.Nonempty}`. -/
def ofCombinatoryAlgebra (R : Type u) [CombinatoryAlgebra R] : ImplicativeAlgebra.{u} where
  carrier := Set R
  imp U V := {r : R | ∀ a ∈ U, r * a ∈ V}
  imp_antitone_left h _ hr a ha := hr a (h ha)
  imp_monotone_right h _ hr a ha := h (hr a ha)
  imp_sInf U S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.sInf_eq_sInter, Set.mem_sInter, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h T hT a ha ↦ h a ha T hT, fun h a ha T hT ↦ h T hT a ha⟩
  separator := {S : Set R | S.Nonempty}
  separator_upper ha h := ha.mono h
  separator_mp ha hab := by
    rcases ha with ⟨a, ha⟩
    rcases hab with ⟨f, hf⟩
    exact ⟨f * a, hf a ha⟩
  kComb_mem := by
    refine ⟨(CombinatoryAlgebra.kComb : R), ?_⟩
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro U
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro V
    exact fun _ ha _ _ ↦ CombinatoryAlgebra.kComb_mul_mul (A := R) _ _ ▸ ha
  sComb_mem := by
    refine ⟨(CombinatoryAlgebra.sComb : R), ?_⟩
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro U
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro V
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro W f hf g hg x hx
    rw [CombinatoryAlgebra.sComb_mul_mul_mul]
    exact hf x hx (g * x) (hg x hx)

/-- Definitional expansion of the carrier of `ofCombinatoryAlgebra R`. -/
@[simp]
lemma ofCombinatoryAlgebra_carrier (R : Type u) [CombinatoryAlgebra R] :
    (ofCombinatoryAlgebra R).carrier = Set R := rfl

/-- Membership characterization for `imp` in `ofCombinatoryAlgebra R`. -/
@[simp, grind =]
lemma mem_ofCombinatoryAlgebra_imp_iff (R : Type u) [CombinatoryAlgebra R]
    (U V : Set R) (r : R) :
    r ∈ (show Set R from (ofCombinatoryAlgebra R).imp U V) ↔ ∀ a ∈ U, r * a ∈ V :=
  Iff.rfl

/-- Membership characterization for the separator of `ofCombinatoryAlgebra R`. -/
@[simp, grind =]
lemma mem_ofCombinatoryAlgebra_separator_iff (R : Type u) [CombinatoryAlgebra R]
    (S : Set R) :
    S ∈ (ofCombinatoryAlgebra R).separator ↔ S.Nonempty := Iff.rfl

/-- An implicative algebra `A` is *classical* if Peirce's law
`⋀ a b, ((a → b) → a) → a` belongs to its separator. -/
def IsClassical (A : ImplicativeAlgebra.{u}) : Prop :=
  (⨅ a : A, ⨅ b : A, A.imp (A.imp (A.imp a b) a) a) ∈ A.separator

/-- Definitional unfolding of `ImplicativeAlgebra.IsClassical`. -/
lemma isClassical_def (A : ImplicativeAlgebra.{u}) :
    A.IsClassical ↔ (⨅ a : A, ⨅ b : A, A.imp (A.imp (A.imp a b) a) a) ∈ A.separator := Iff.rfl

/-- Characterization of classicality: an implicative algebra `A` satisfies Peirce's law in its
separator if and only if it satisfies double-negation elimination
`⋀ a, ((a → ⊥) → ⊥) → a ∈ A.separator`. -/
theorem isClassical_iff_dne (A : ImplicativeAlgebra.{u}) :
    A.IsClassical ↔ (⨅ a : A, A.imp (A.imp (A.imp a ⊥) ⊥) a) ∈ A.separator := by
  constructor
  · intro h
    refine A.separator_upper h (le_iInf fun a ↦ ?_)
    refine (iInf_le _ a).trans ((iInf_le _ (⊥ : A)).trans ?_)
    exact A.imp_antitone_left (A.imp_monotone_right bot_le)
  · intro h
    let t : LTerm A :=
      .lam (.app (.const (⨅ c : A, A.imp (A.imp (A.imp c ⊥) ⊥) c))
        (.lam (.app (.var 0) (.app (.var 1) (.lam (.app (.var 1) (.var 0)))))))
    have hparams : t.ParamsIn A.separator := by
      simp only [t, LTerm.paramsIn_lam, LTerm.paramsIn_app, LTerm.paramsIn_const,
        LTerm.paramsIn_var, and_true]
      exact h
    let env : ℕ → A := fun _ ↦ A.iComb
    have hmem : t.eval A env ∈ A.separator :=
      LTerm.eval_mem_separator hparams fun _ ↦ A.iComb_mem_separator
    refine A.separator_upper hmem (le_iInf fun a ↦ le_iInf fun b ↦ ?_)
    refine lam_rule fun f hf ↦ ?_
    have hdne : (⨅ c : A, A.imp (A.imp (A.imp c ⊥) ⊥) c) ≤ A.imp (A.imp (A.imp a ⊥) ⊥) a :=
      iInf_le _ a
    refine app_rule hdne (lam_rule fun k hk ↦ ?_)
    refine app_rule hk (app_rule hf (lam_rule fun x hx ↦ ?_))
    exact (app_rule hk hx).trans bot_le

/-- Every complete Boolean algebra induces a classical implicative algebra via `ofFrame`. -/
theorem isClassical_ofFrame_of_completeBooleanAlgebra (B : Type u) [CompleteBooleanAlgebra B] :
    (ofFrame B).IsClassical := by
  rw [isClassical_iff_dne]
  change (⨅ a : B, ((a ⇨ ⊥) ⇨ ⊥) ⇨ a) = ⊤
  rw [iInf_eq_top]
  intro a
  rw [himp_bot, himp_bot, compl_compl, himp_self]

/-- **Positive classicality witness**: `ofFrame Bool` is a classical implicative algebra. -/
theorem isClassical_ofFrame_bool : (ofFrame Bool).IsClassical :=
  isClassical_ofFrame_of_completeBooleanAlgebra Bool

/-- **Non-classical witness**: `ofFrame (Fin 3)` is a nontrivial implicative algebra that is *not*
classical. -/
theorem not_isClassical_ofFrame_fin3 : ¬ (ofFrame (Fin 3)).IsClassical := by
  rw [isClassical_iff_dne]
  change ¬ (⨅ a : Fin 3, ((a ⇨ ⊥) ⇨ ⊥) ⇨ a) = ⊤
  rw [iInf_eq_top]
  intro h
  have h1 := h (1 : Fin 3)
  rw [himp_eq_top_iff] at h1
  have himp : (1 : Fin 3) ⇨ (⊥ : Fin 3) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rcases le_or_gt ((1 : Fin 3) ⇨ ⊥) 0 with hle | hgt
    · exact hle
    · have h1le : (1 : Fin 3) ≤ (1 : Fin 3) ⇨ ⊥ := by omega
      have hbot : (1 : Fin 3) ≤ ⊥ := by
        calc
          (1 : Fin 3) = ((1 : Fin 3) ⇨ ⊥) ⊓ 1 := (inf_eq_left.mpr h1le).symm
          _ ≤ ⊥ := himp_inf_le
      exact absurd hbot (by decide)
  rw [himp, bot_himp] at h1
  exact absurd h1 (by decide)

/-- Whenever `R` is a nontrivial total combinatory algebra, the `K` and `S` combinators in
`ofCombinatoryAlgebra R` are distinct. -/
theorem ofCombinatoryAlgebra_kComb_ne_sComb (R : Type u) [CombinatoryAlgebra R] [Nontrivial R] :
    (ofCombinatoryAlgebra R).kComb ≠ (ofCombinatoryAlgebra R).sComb := by
  intro heq
  have hk_mem : (CombinatoryAlgebra.kComb : R) ∈
      (⨅ U : Set R, ⨅ V : Set R,
        {r : R | ∀ a ∈ U, r * a ∈ {s : R | ∀ b ∈ V, s * b ∈ U}}) := by
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro U
    rw [Set.iInf_eq_iInter, Set.mem_iInter]
    intro V
    exact fun _ ha _ _ ↦ CombinatoryAlgebra.kComb_mul_mul (A := R) _ _ ▸ ha
  change (CombinatoryAlgebra.kComb : R) ∈ (show Set R from (ofCombinatoryAlgebra R).kComb) at hk_mem
  rw [heq] at hk_mem
  change (CombinatoryAlgebra.kComb : R) ∈
      (⨅ U : Set R, ⨅ V : Set R, ⨅ W : Set R,
        {r : R | ∀ f ∈ {g : R | ∀ a ∈ U, g * a ∈ {h : R | ∀ b ∈ V, h * b ∈ W}},
          r * f ∈ {k : R | ∀ g ∈ {h : R | ∀ a ∈ U, h * a ∈ V},
            k * g ∈ {l : R | ∀ a ∈ U, l * a ∈ W}}}) at hk_mem
  rw [Set.iInf_eq_iInter] at hk_mem
  have hconst : ∀ y : R, (CombinatoryAlgebra.iComb : R) = y := fun y ↦ by
    have h1 := Set.mem_iInter.mp hk_mem {CombinatoryAlgebra.iComb}
    rw [Set.iInf_eq_iInter] at h1
    have h2 := Set.mem_iInter.mp h1 {(CombinatoryAlgebra.kComb * y) * CombinatoryAlgebra.iComb}
    rw [Set.iInf_eq_iInter] at h2
    have hspec := Set.mem_iInter.mp h2
      {CombinatoryAlgebra.iComb * CombinatoryAlgebra.iComb *
        ((CombinatoryAlgebra.kComb * y) * CombinatoryAlgebra.iComb)}
      CombinatoryAlgebra.iComb
      (fun _ ha _ hb ↦ by
        rw [Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact Set.mem_singleton _)
      (CombinatoryAlgebra.kComb * y)
      (fun _ ha ↦ by rw [Set.mem_singleton_iff] at ha; subst ha; exact Set.mem_singleton _)
      CombinatoryAlgebra.iComb
      (Set.mem_singleton _)
    rw [Set.mem_singleton_iff, CombinatoryAlgebra.kComb_mul_mul,
      CombinatoryAlgebra.iComb_mul, CombinatoryAlgebra.iComb_mul,
      CombinatoryAlgebra.kComb_mul_mul] at hspec
    exact hspec
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial R›.exists_pair_ne
  exact hxy ((hconst x).symm.trans (hconst y))

open scoped EngelerBasis in
/-- **Combinatory-algebra nontriviality witness**: over `Set (EngelerBasis PUnit)`, Engeler's
`kSet` and `sSet` are distinct, yielding a nontrivial implicative algebra
`ofCombinatoryAlgebra (Set (EngelerBasis PUnit))` in which `kComb ≠ sComb`. -/
theorem ofCombinatoryAlgebra_engeler_kComb_ne_sComb :
    (EngelerBasis.kSet : Set (EngelerBasis PUnit.{u + 1})) ≠ EngelerBasis.sSet ∧
      (ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{u + 1}))).kComb ≠
        (ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{u + 1}))).sComb := by
  have hk_ne_s : (EngelerBasis.kSet : Set (EngelerBasis PUnit.{u + 1})) ≠ EngelerBasis.sSet :=
    EngelerBasis.kSet_ne_sSet
  have hnontriv : Nontrivial (Set (EngelerBasis PUnit.{u + 1})) := ⟨⟨_, _, hk_ne_s⟩⟩
  exact ⟨hk_ne_s, ofCombinatoryAlgebra_kComb_ne_sComb (Set (EngelerBasis PUnit.{u + 1}))⟩

end ImplicativeAlgebra

end RealizationsAndClassicality

end CategoryTheory
