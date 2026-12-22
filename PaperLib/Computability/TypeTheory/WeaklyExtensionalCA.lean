module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Weakly Extensional Combinatory Algebras and $\lambda\beta$/$\lambda\beta c$ Term Models

This module formalizes weakly extensional combinatory algebras
(`CombinatoryAlgebra.IsWeaklyExtensional`), untyped $\lambda$-terms with constants in de Bruijn
representation (`CombinatoryAlgebra.LambdaTerm`), parallel renaming and substitution, one-step
$\beta$- and $\beta c$-reduction (`BetaStep`, `BetaCStep`), Takahashi's parallel reduction proof
of the Church–Rosser theorem (`isConfluent_betaCStep`, `isChurchRosser_betaCStep`), and the
canonical term-model weakly extensional combinatory algebras `LambdaQuot C` (and
`LambdaBeta := LambdaQuot PEmpty`) with absorbing constants `c · x = c`.

## Main declarations

- `CombinatoryAlgebra.IsWeaklyExtensional`, `CombinatoryAlgebra.isWeaklyExtensional_iff`,
  `CombinatoryAlgebra.IsWeaklyExtensional.ext_abstractLast`,
  `CombinatoryAlgebra.IsWeaklyExtensional.ext_bracketAbstract_termExpr`,
  `CombinatoryAlgebra.isWeaklyExtensional_of_subsingleton`,
  `CombinatoryAlgebra.instIsWeaklyExtensionalPUnit`,
  `CombinatoryAlgebra.instIsWeaklyExtensionalPi`,
  `CombinatoryAlgebra.instIsWeaklyExtensionalProd`: weak extensionality axiom for combinatory
  algebras, multivariable consequences, subsingleton/`PUnit` degeneracy, and product instances.
- `CombinatoryAlgebra.LambdaTerm`, `CombinatoryAlgebra.LambdaTerm.ren`,
  `CombinatoryAlgebra.LambdaTerm.shift1`, `CombinatoryAlgebra.LambdaTerm.substs`,
  `CombinatoryAlgebra.LambdaTerm.substZero`, `CombinatoryAlgebra.LambdaTerm.freeVarsBound`:
  de Bruijn $\lambda$-terms with constants, parallel renaming/substitution, and free-variable
  bounds.
- `CombinatoryAlgebra.BetaCStep`, `CombinatoryAlgebra.BetaStep`,
  `CombinatoryAlgebra.betaCStep_iff_betaStep`, `CombinatoryAlgebra.BetaCEqv`: one-step
  $\beta c$-reduction and pure $\beta$-reduction, coinciding over empty constant types, together
  with $\beta c$-conversion.
- `CombinatoryAlgebra.ParCStep`, `CombinatoryAlgebra.LambdaTerm.completeDev`,
  `CombinatoryAlgebra.isConfluent_betaCStep`, `CombinatoryAlgebra.isChurchRosser_betaCStep`,
  `CombinatoryAlgebra.isConfluent_betaStep`, `CombinatoryAlgebra.isChurchRosser_betaStep`:
  Takahashi parallel reduction, complete development, Church–Rosser theorem, and normal-form
  uniqueness.
- `CombinatoryAlgebra.LambdaQuot`, `CombinatoryAlgebra.LambdaBeta`,
  `CombinatoryAlgebra.LambdaQuot.mk`, `CombinatoryAlgebra.LambdaQuot.lamClass`,
  `CombinatoryAlgebra.LambdaQuot.constVal`, `CombinatoryAlgebra.LambdaQuot.kStarComb`,
  `CombinatoryAlgebra.LambdaQuot.instCombinatoryAlgebra`,
  `CombinatoryAlgebra.instNontrivialLambdaQuot`,
  `CombinatoryAlgebra.instIsWeaklyExtensionalLambdaQuot`,
  `CombinatoryAlgebra.LambdaQuot.not_forall_ext`: the $\lambda\beta c$ and $\lambda\beta$ quotient
  term models as nontrivial weakly extensional combinatory algebras failing full extensionality.

## References

* Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*,
  arXiv:2603.04014 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CombinatoryAlgebra

universe u

section WeaklyExtensionalClass

/-- A combinatory algebra $A$ is *weakly extensional* if any two single-variable applicative
polynomials $e_1, e_2$ over $A$ with equal evaluations on every $a \in A$ have equal bracket
abstractions $\lambda^* v.\, e_1(v) = \lambda^* v.\, e_2(v)$. -/
class IsWeaklyExtensional (A : Type*) [CombinatoryAlgebra A] : Prop where
  /-- Extensionality of single-variable bracket abstraction (the $\xi$-rule for combinatory
  algebras). -/
  ext_bracketAbstract :
    ∀ (e₁ e₂ : PolyExpr A), (∀ a : A, e₁.eval a = e₂.eval a) →
      e₁.bracketAbstract = e₂.bracketAbstract

/-- Unfolding equivalence for `IsWeaklyExtensional`. -/
lemma isWeaklyExtensional_iff (A : Type*) [CombinatoryAlgebra A] :
    IsWeaklyExtensional A ↔
      ∀ (e₁ e₂ : PolyExpr A), (∀ a : A, e₁.eval a = e₂.eval a) →
        e₁.bracketAbstract = e₂.bracketAbstract :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Specializes the first `n` variables of an `(n + 1)`-variable applicative polynomial to `v`,
leaving the last variable `Fin.last n` as the free variable of a `PolyExpr A`. -/
def TermExpr.toPolyExpr {A : Type*} {n : ℕ} (v : Fin n → A) : TermExpr A (n + 1) → PolyExpr A
  | .bvar j => if h : j = Fin.last n then .var else .const (v (j.castPred h))
  | .const c => .const c
  | .app t₁ t₂ => .app (t₁.toPolyExpr v) (t₂.toPolyExpr v)

/-- Evaluating `t.toPolyExpr v` at `a` equals evaluating `t` at `Fin.snoc v a`. -/
@[simp, grind =]
lemma TermExpr.eval_toPolyExpr {A : Type*} [Mul A] {n : ℕ} (v : Fin n → A)
    (t : TermExpr A (n + 1)) (a : A) :
    (t.toPolyExpr v).eval a = t.eval (Fin.snoc v a) := by
  induction t with
  | bvar j =>
    by_cases h : j = Fin.last n
    · subst h
      simp only [toPolyExpr, ↓reduceDIte, PolyExpr.eval_var, eval_bvar, Fin.snoc_last]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      simp only [toPolyExpr, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc,
        PolyExpr.eval_const, eval_bvar, Fin.snoc_castSucc]
  | const c => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [toPolyExpr, PolyExpr.eval_app, eval_app, ih₁, ih₂]

/-- Bracket abstraction of `t.toPolyExpr v` equals evaluating `t.abstractLast` at `v`. -/
@[simp, grind =]
lemma TermExpr.bracketAbstract_toPolyExpr {A : Type*} [CombinatoryAlgebra A] {n : ℕ}
    (v : Fin n → A) (t : TermExpr A (n + 1)) :
    (t.toPolyExpr v).bracketAbstract = t.abstractLast.eval v := by
  induction t with
  | bvar j =>
    by_cases h : j = Fin.last n
    · subst h
      simp only [toPolyExpr, ↓reduceDIte, PolyExpr.bracketAbstract_var, abstractLast_bvar_last,
        eval_const]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      simp only [toPolyExpr, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc,
        PolyExpr.bracketAbstract_const, abstractLast_bvar_castSucc, eval_app, eval_const,
        eval_bvar]
  | const c => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [toPolyExpr, PolyExpr.bracketAbstract_app, abstractLast_app, eval_app, eval_const,
      ih₁, ih₂]

/-- In a weakly extensional combinatory algebra, `TermExpr.abstractLast` respects pointwise
extensional equality in the last variable. -/
theorem IsWeaklyExtensional.ext_abstractLast {A : Type*} [CombinatoryAlgebra A]
    [IsWeaklyExtensional A] {n : ℕ} (t₁ t₂ : TermExpr A (n + 1)) (v : Fin n → A)
    (h : ∀ a : A, t₁.eval (Fin.snoc v a) = t₂.eval (Fin.snoc v a)) :
    t₁.abstractLast.eval v = t₂.abstractLast.eval v := by
  rw [← TermExpr.bracketAbstract_toPolyExpr, ← TermExpr.bracketAbstract_toPolyExpr]
  apply IsWeaklyExtensional.ext_bracketAbstract
  intro a
  rw [TermExpr.eval_toPolyExpr, TermExpr.eval_toPolyExpr]
  exact h a

/-- In a weakly extensional combinatory algebra, iterated multivariable bracket abstraction
`TermExpr.bracketAbstract` respects pointwise extensional equality of `n`-variable polynomials. -/
theorem IsWeaklyExtensional.ext_bracketAbstract_termExpr {A : Type*} [CombinatoryAlgebra A]
    [IsWeaklyExtensional A] :
    ∀ {n : ℕ} (t₁ t₂ : TermExpr A n), (∀ v : Fin n → A, t₁.eval v = t₂.eval v) →
      t₁.bracketAbstract = t₂.bracketAbstract
  | 0, t₁, t₂, h => by
      rw [TermExpr.bracketAbstract_zero, TermExpr.bracketAbstract_zero]
      exact h Fin.elim0
  | _ + 1, t₁, t₂, h =>
    IsWeaklyExtensional.ext_bracketAbstract_termExpr t₁.abstractLast t₂.abstractLast fun v ↦
      IsWeaklyExtensional.ext_abstractLast t₁ t₂ v fun a ↦ h (Fin.snoc v a)

/-- Every subsingleton combinatory algebra is weakly extensional. -/
theorem isWeaklyExtensional_of_subsingleton (A : Type*) [CombinatoryAlgebra A] [Subsingleton A] :
    IsWeaklyExtensional A :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The degenerate one-element combinatory algebra `PUnit` is weakly extensional. -/
instance instIsWeaklyExtensionalPUnit : IsWeaklyExtensional PUnit :=
  isWeaklyExtensional_of_subsingleton PUnit

/-- Applies a function `f : A → B` to the constants of a `PolyExpr A`. -/
def PolyExpr.map {A B : Type*} (f : A → B) : PolyExpr A → PolyExpr B
  | .var => .var
  | .const c => .const (f c)
  | .app e₁ e₂ => .app (e₁.map f) (e₂.map f)

private lemma polyExpr_eval_pi {ι : Type*} {P : ι → Type*} [∀ i, Mul (P i)]
    (e : PolyExpr (∀ i, P i)) (f : ∀ i, P i) (i : ι) :
    e.eval f i = (e.map fun g ↦ g i).eval (f i) := by
  induction e with
  | var | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [PolyExpr.eval_app, PolyExpr.map, Pi.mul_apply, ih₁, ih₂]

private lemma polyExpr_bracketAbstract_pi {ι : Type*} {P : ι → Type*}
    [∀ i, CombinatoryAlgebra (P i)] (e : PolyExpr (∀ i, P i)) (i : ι) :
    e.bracketAbstract i = (e.map fun g ↦ g i).bracketAbstract := by
  induction e with
  | var => simp only [PolyExpr.bracketAbstract_var, PolyExpr.map, iComb_def, Pi.mul_apply,
      sComb_apply, kComb_apply]
  | const _ => simp only [PolyExpr.bracketAbstract_const, PolyExpr.map, Pi.mul_apply, kComb_apply]
  | app _ _ ih₁ ih₂ =>
    simp only [PolyExpr.bracketAbstract_app, PolyExpr.map, Pi.mul_apply, sComb_apply, ih₁, ih₂]

/-- Any indexed product $\prod_{i : \iota} P_i$ of weakly extensional combinatory algebras is
weakly extensional. -/
instance instIsWeaklyExtensionalPi {ι : Type*} {P : ι → Type*} [∀ i, CombinatoryAlgebra (P i)]
    [∀ i, IsWeaklyExtensional (P i)] : IsWeaklyExtensional (∀ i, P i) where
  ext_bracketAbstract e₁ e₂ h := by
    classical
    funext i
    rw [polyExpr_bracketAbstract_pi, polyExpr_bracketAbstract_pi]
    apply IsWeaklyExtensional.ext_bracketAbstract
    intro a
    let fa : ∀ j, P j := fun j ↦ if hji : j = i then hji ▸ a else kComb
    have hfa : fa i = a := by simp only [fa, ↓reduceDIte]
    have hval := congrFun (h fa) i
    rwa [polyExpr_eval_pi, polyExpr_eval_pi, hfa] at hval

private lemma polyExpr_eval_fst {A B : Type*} [Mul A] [Mul B] (e : PolyExpr (A × B)) (p : A × B) :
    (e.eval p).1 = (e.map Prod.fst).eval p.1 := by
  induction e with
  | var | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [PolyExpr.eval_app, PolyExpr.map, Prod.fst_mul, ih₁, ih₂]

private lemma polyExpr_eval_snd {A B : Type*} [Mul A] [Mul B] (e : PolyExpr (A × B)) (p : A × B) :
    (e.eval p).2 = (e.map Prod.snd).eval p.2 := by
  induction e with
  | var | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [PolyExpr.eval_app, PolyExpr.map, Prod.snd_mul, ih₁, ih₂]

private lemma polyExpr_bracketAbstract_fst {A B : Type*} [CombinatoryAlgebra A]
    [CombinatoryAlgebra B] (e : PolyExpr (A × B)) :
    (e.bracketAbstract).1 = (e.map Prod.fst).bracketAbstract := by
  induction e with
  | var => simp only [PolyExpr.bracketAbstract_var, PolyExpr.map, iComb_def, Prod.fst_mul,
      fst_sComb, fst_kComb]
  | const _ => simp only [PolyExpr.bracketAbstract_const, PolyExpr.map, Prod.fst_mul, fst_kComb]
  | app _ _ ih₁ ih₂ =>
    simp only [PolyExpr.bracketAbstract_app, PolyExpr.map, Prod.fst_mul, fst_sComb, ih₁, ih₂]

private lemma polyExpr_bracketAbstract_snd {A B : Type*} [CombinatoryAlgebra A]
    [CombinatoryAlgebra B] (e : PolyExpr (A × B)) :
    (e.bracketAbstract).2 = (e.map Prod.snd).bracketAbstract := by
  induction e with
  | var => simp only [PolyExpr.bracketAbstract_var, PolyExpr.map, iComb_def, Prod.snd_mul,
      snd_sComb, snd_kComb]
  | const _ => simp only [PolyExpr.bracketAbstract_const, PolyExpr.map, Prod.snd_mul, snd_kComb]
  | app _ _ ih₁ ih₂ =>
    simp only [PolyExpr.bracketAbstract_app, PolyExpr.map, Prod.snd_mul, snd_sComb, ih₁, ih₂]

/-- Binary product $A \times B$ of weakly extensional combinatory algebras is weakly
extensional. -/
instance instIsWeaklyExtensionalProd {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B]
    [IsWeaklyExtensional A] [IsWeaklyExtensional B] : IsWeaklyExtensional (A × B) where
  ext_bracketAbstract e₁ e₂ h := by
    apply Prod.ext
    · rw [polyExpr_bracketAbstract_fst, polyExpr_bracketAbstract_fst]
      apply IsWeaklyExtensional.ext_bracketAbstract
      intro a
      have h1 := congrArg Prod.fst (h (a, kComb))
      rwa [polyExpr_eval_fst, polyExpr_eval_fst] at h1
    · rw [polyExpr_bracketAbstract_snd, polyExpr_bracketAbstract_snd]
      apply IsWeaklyExtensional.ext_bracketAbstract
      intro b
      have h2 := congrArg Prod.snd (h (kComb, b))
      rwa [polyExpr_eval_snd, polyExpr_eval_snd] at h2

end WeaklyExtensionalClass

section LambdaTerms

/-- Untyped $\lambda$-terms with constants from `C` using de Bruijn indices. -/
inductive LambdaTerm (C : Type u) : Type u
  /-- Bound or free variable with de Bruijn index `n`. -/
  | var : ℕ → LambdaTerm C
  /-- Constant symbol from `C`. -/
  | const : C → LambdaTerm C
  /-- Application `M N`. -/
  | app : LambdaTerm C → LambdaTerm C → LambdaTerm C
  /-- Lambda abstraction `λ. M` binding index `0`. -/
  | lam : LambdaTerm C → LambdaTerm C
  deriving Repr

namespace LambdaTerm

/-- Lifts a variable renaming `f : ℕ → ℕ` under a $\lambda$-binder: `0 ↦ 0` and
`n + 1 ↦ f n + 1`. -/
def liftRen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

@[simp, grind =] lemma liftRen_zero (f : ℕ → ℕ) : liftRen f 0 = 0 := rfl

@[simp, grind =] lemma liftRen_succ (f : ℕ → ℕ) (n : ℕ) : liftRen f (n + 1) = f n + 1 := rfl

@[simp, grind =] lemma liftRen_id : liftRen id = id := by funext n; cases n <;> rfl

lemma liftRen_comp (f g : ℕ → ℕ) : liftRen (f ∘ g) = liftRen f ∘ liftRen g := by
  funext n; cases n <;> rfl

/-- Parallel renaming of free de Bruijn indices in a `LambdaTerm C` by `f : ℕ → ℕ`. -/
def ren {C : Type u} (f : ℕ → ℕ) : LambdaTerm C → LambdaTerm C
  | .var n => .var (f n)
  | .const c => .const c
  | .app M N => .app (M.ren f) (N.ren f)
  | .lam M => .lam (M.ren (liftRen f))

@[simp, grind =] lemma ren_var {C : Type u} (f : ℕ → ℕ) (n : ℕ) :
    (var n : LambdaTerm C).ren f = var (f n) := rfl

@[simp, grind =] lemma ren_const {C : Type u} (f : ℕ → ℕ) (c : C) :
    (const c : LambdaTerm C).ren f = const c := rfl

@[simp, grind =] lemma ren_app {C : Type u} (f : ℕ → ℕ) (M N : LambdaTerm C) :
    (app M N).ren f = app (M.ren f) (N.ren f) := rfl

@[simp, grind =] lemma ren_lam {C : Type u} (f : ℕ → ℕ) (M : LambdaTerm C) :
    (lam M).ren f = lam (M.ren (liftRen f)) := rfl

@[simp, grind =]
lemma ren_id {C : Type u} (M : LambdaTerm C) : M.ren id = M := by
  induction M with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [ren_app, ih₁, ih₂]
  | lam _ ih => simp only [ren_lam, liftRen_id, ih]

/-- Composition law for parallel renaming. -/
lemma ren_comp {C : Type u} (f g : ℕ → ℕ) (M : LambdaTerm C) :
    (M.ren g).ren f = M.ren (f ∘ g) := by
  induction M generalizing f g with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [ren_app, ih₁, ih₂]
  | lam _ ih => simp only [ren_lam, ih, liftRen_comp]

/-- Shifts all free de Bruijn indices above cutoff `c` upward by `d`. -/
def shift {C : Type u} (d c : ℕ) (M : LambdaTerm C) : LambdaTerm C :=
  M.ren fun n ↦ if n < c then n else n + d

/-- Definitional expansion of `shift`. -/
lemma shift_def {C : Type u} (d c : ℕ) (M : LambdaTerm C) :
    M.shift d c = M.ren (fun n ↦ if n < c then n else n + d) := rfl

/-- Shifts all free de Bruijn indices upward by `1` (weakening under one binder). -/
def shift1 {C : Type u} (M : LambdaTerm C) : LambdaTerm C :=
  M.ren Nat.succ

/-- Definitional expansion of `shift1`. -/
lemma shift1_def {C : Type u} (M : LambdaTerm C) : M.shift1 = M.ren Nat.succ := rfl

/-- `shift1` agrees with `shift 1 0`. -/
lemma shift1_eq_shift {C : Type u} (M : LambdaTerm C) : M.shift1 = M.shift 1 0 := by
  simp only [shift1_def, shift_def, Nat.not_lt_zero, ↓reduceIte]

/-- Strict upper bound on all free de Bruijn indices occurring in a term `M`. -/
def freeVarsBound {C : Type u} : LambdaTerm C → ℕ
  | .var n => n + 1
  | .const _ => 0
  | .app M N => max M.freeVarsBound N.freeVarsBound
  | .lam M => M.freeVarsBound - 1

@[simp, grind =] lemma freeVarsBound_var {C : Type u} (n : ℕ) :
    (var n : LambdaTerm C).freeVarsBound = n + 1 := rfl

@[simp, grind =] lemma freeVarsBound_const {C : Type u} (c : C) :
    (const c : LambdaTerm C).freeVarsBound = 0 := rfl

@[simp, grind =] lemma freeVarsBound_app {C : Type u} (M N : LambdaTerm C) :
    (app M N).freeVarsBound = max M.freeVarsBound N.freeVarsBound := rfl

@[simp, grind =] lemma freeVarsBound_lam {C : Type u} (M : LambdaTerm C) :
    (lam M).freeVarsBound = M.freeVarsBound - 1 := rfl

/-- Two renamings that agree below `M.freeVarsBound` produce the same renamed term. -/
theorem ren_congr {C : Type u} {f g : ℕ → ℕ} {M : LambdaTerm C}
    (h : ∀ n < M.freeVarsBound, f n = g n) : M.ren f = M.ren g := by
  induction M generalizing f g with
  | var n => exact congrArg var (h n (Nat.lt_succ_self n))
  | const _ => rfl
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [ren_app, ih₁ (fun n hn ↦ h n (lt_of_lt_of_le hn (le_max_left _ _))),
      ih₂ (fun n hn ↦ h n (lt_of_lt_of_le hn (le_max_right _ _)))]
  | lam M ih =>
    simp only [ren_lam]
    congr 1
    exact ih fun n hn ↦ by
      cases n with
      | zero => rfl
      | succ k => exact congrArg (· + 1) (h k (by simp only [freeVarsBound_lam]; omega))

/-- Lifts a parallel substitution `σ : ℕ → LambdaTerm C` under a $\lambda$-binder: `0 ↦ var 0` and
`n + 1 ↦ (σ n).shift1`. -/
def liftSubst {C : Type u} (σ : ℕ → LambdaTerm C) : ℕ → LambdaTerm C
  | 0 => .var 0
  | n + 1 => (σ n).shift1

@[simp, grind =] lemma liftSubst_zero {C : Type u} (σ : ℕ → LambdaTerm C) :
    liftSubst σ 0 = .var 0 := rfl

@[simp, grind =] lemma liftSubst_succ {C : Type u} (σ : ℕ → LambdaTerm C) (n : ℕ) :
    liftSubst σ (n + 1) = (σ n).shift1 := rfl

@[simp, grind =] lemma liftSubst_var {C : Type u} : liftSubst (@var C) = var := by
  funext n; cases n <;> rfl

/-- Parallel substitution of `σ : ℕ → LambdaTerm C` for free de Bruijn indices in `M`. -/
def substs {C : Type u} (σ : ℕ → LambdaTerm C) : LambdaTerm C → LambdaTerm C
  | .var n => σ n
  | .const c => .const c
  | .app M N => .app (M.substs σ) (N.substs σ)
  | .lam M => .lam (M.substs (liftSubst σ))

@[simp, grind =] lemma substs_var_term {C : Type u} (σ : ℕ → LambdaTerm C) (n : ℕ) :
    (var n).substs σ = σ n := rfl

@[simp, grind =] lemma substs_const {C : Type u} (σ : ℕ → LambdaTerm C) (c : C) :
    (const c).substs σ = const c := rfl

@[simp, grind =] lemma substs_app {C : Type u} (σ : ℕ → LambdaTerm C) (M N : LambdaTerm C) :
    (app M N).substs σ = app (M.substs σ) (N.substs σ) := rfl

@[simp, grind =] lemma substs_lam {C : Type u} (σ : ℕ → LambdaTerm C) (M : LambdaTerm C) :
    (lam M).substs σ = lam (M.substs (liftSubst σ)) := rfl

@[simp, grind =]
lemma substs_var {C : Type u} (M : LambdaTerm C) : M.substs var = M := by
  induction M with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [substs_app, ih₁, ih₂]
  | lam _ ih => simp only [substs_lam, liftSubst_var, ih]

/-- Two parallel substitutions that agree below `M.freeVarsBound` produce the same term. -/
theorem substs_congr {C : Type u} {σ τ : ℕ → LambdaTerm C} {M : LambdaTerm C}
    (h : ∀ n < M.freeVarsBound, σ n = τ n) : M.substs σ = M.substs τ := by
  induction M generalizing σ τ with
  | var n => exact h n (Nat.lt_succ_self n)
  | const _ => rfl
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [substs_app, ih₁ (fun n hn ↦ h n (lt_of_lt_of_le hn (le_max_left _ _))),
      ih₂ (fun n hn ↦ h n (lt_of_lt_of_le hn (le_max_right _ _)))]
  | lam M ih =>
    simp only [substs_lam]
    congr 1
    exact ih fun n hn ↦ by
      cases n with
      | zero => rfl
      | succ k => exact congrArg shift1 (h k (by simp only [freeVarsBound_lam]; omega))

/-- Parallel substitution after parallel renaming fuses into `σ ∘ f`. -/
lemma substs_ren {C : Type u} (σ : ℕ → LambdaTerm C) (f : ℕ → ℕ) (M : LambdaTerm C) :
    (M.ren f).substs σ = M.substs (σ ∘ f) := by
  induction M generalizing σ f with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [ren_app, substs_app, ih₁, ih₂]
  | lam M ih =>
    simp only [ren_lam, substs_lam, ih]
    congr 2
    funext n; cases n <;> rfl

/-- Parallel renaming after parallel substitution pushes into the substitution environment. -/
lemma ren_substs {C : Type u} (f : ℕ → ℕ) (σ : ℕ → LambdaTerm C) (M : LambdaTerm C) :
    (M.substs σ).ren f = M.substs (fun n ↦ (σ n).ren f) := by
  induction M generalizing f σ with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [substs_app, ren_app, ih₁, ih₂]
  | lam M ih =>
    simp only [substs_lam, ren_lam, ih]
    congr 2
    funext n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst_succ, shift1_def, ren_comp]
      rfl

/-- Composition of two parallel substitutions. -/
lemma substs_substs {C : Type u} (τ σ : ℕ → LambdaTerm C) (M : LambdaTerm C) :
    (M.substs σ).substs τ = M.substs (fun n ↦ (σ n).substs τ) := by
  induction M generalizing τ σ with
  | var _ | const _ => rfl
  | app _ _ ih₁ ih₂ => simp only [substs_app, ih₁, ih₂]
  | lam M ih =>
    simp only [substs_lam, ih]
    congr 2
    funext n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst_succ, shift1_def, substs_ren, ren_substs]
      rfl

/-- Substitution environment replacing de Bruijn index `0` with `N` and shifting indices
`n + 1 ↦ n`. -/
def substZeroEnv {C : Type u} (N : LambdaTerm C) : ℕ → LambdaTerm C
  | 0 => N
  | n + 1 => .var n

@[simp, grind =] lemma substZeroEnv_zero {C : Type u} (N : LambdaTerm C) :
    substZeroEnv N 0 = N := rfl

@[simp, grind =] lemma substZeroEnv_succ {C : Type u} (N : LambdaTerm C) (n : ℕ) :
    substZeroEnv N (n + 1) = .var n := rfl

/-- Single-variable $\beta$-substitution `M[0 := N]`, replacing de Bruijn index `0` in `M` by `N`
and decrementing all higher free indices by `1`. -/
def substZero {C : Type u} (N M : LambdaTerm C) : LambdaTerm C :=
  M.substs (substZeroEnv N)

/-- Definitional expansion of `substZero`. -/
lemma substZero_def {C : Type u} (N M : LambdaTerm C) :
    substZero N M = M.substs (substZeroEnv N) := rfl

@[simp, grind =] lemma substZero_var_zero {C : Type u} (N : LambdaTerm C) :
    substZero N (.var 0) = N := rfl

@[simp, grind =] lemma substZero_var_succ {C : Type u} (N : LambdaTerm C) (n : ℕ) :
    substZero N (.var (n + 1)) = .var n := rfl

@[simp, grind =] lemma substZero_const {C : Type u} (N : LambdaTerm C) (c : C) :
    substZero N (.const c) = .const c := rfl

@[simp, grind =] lemma substZero_app {C : Type u} (N M₁ M₂ : LambdaTerm C) :
    substZero N (.app M₁ M₂) = .app (substZero N M₁) (substZero N M₂) := rfl

/-- Substituting any term for index `0` in a weakened term `M.shift1` recovers `M`. -/
@[simp, grind =]
lemma substZero_shift1 {C : Type u} (N M : LambdaTerm C) : substZero N M.shift1 = M := by
  simp only [substZero_def, shift1_def, substs_ren]
  exact substs_var M

/-- Parallel renaming commutes with `substZero`. -/
lemma ren_substZero {C : Type u} (f : ℕ → ℕ) (N M : LambdaTerm C) :
    (substZero N M).ren f = substZero (N.ren f) (M.ren (liftRen f)) := by
  simp only [substZero_def, ren_substs, substs_ren]
  congr 1
  funext n; cases n <;> rfl

/-- Parallel substitution commutes with `substZero`. -/
lemma substs_substZero {C : Type u} (σ : ℕ → LambdaTerm C) (N M : LambdaTerm C) :
    (substZero N M).substs σ = substZero (N.substs σ) (M.substs (liftSubst σ)) := by
  simp only [substZero_def, substs_substs]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [substZeroEnv_succ, substs_var_term, liftSubst_succ]
    exact (substZero_shift1 (N.substs σ) (σ k)).symm

/-- Substituting `var 0` for index `0` in a term shifted above index `0` recovers the term. -/
lemma substZero_var_zero_ren_liftSucc {C : Type u} (M : LambdaTerm C) :
    substZero (.var 0) (M.ren (liftRen Nat.succ)) = M := by
  simp only [substZero_def, substs_ren]
  have h : substZeroEnv (.var 0 : LambdaTerm C) ∘ liftRen Nat.succ = var := by
    funext n; cases n <;> rfl
  rw [h, substs_var]

end LambdaTerm

end LambdaTerms

section ReductionAndChurchRosser

open LambdaTerm

/-- One-step $\beta c$-reduction on `LambdaTerm C`: standard $\beta$-contraction together with
constant absorption `c N → c` and contextual congruence rules. -/
inductive BetaCStep {C : Type u} : LambdaTerm C → LambdaTerm C → Prop
  /-- $\beta$-contraction `(λ. M) N → M[0 := N]`. -/
  | beta (M N : LambdaTerm C) : BetaCStep (.app (.lam M) N) (substZero N M)
  /-- Constant absorption `c N → c`. -/
  | constApp (c : C) (N : LambdaTerm C) : BetaCStep (.app (.const c) N) (.const c)
  /-- Left application congruence. -/
  | appLeft {M M' : LambdaTerm C} (N : LambdaTerm C) :
      BetaCStep M M' → BetaCStep (.app M N) (.app M' N)
  /-- Right application congruence. -/
  | appRight (M : LambdaTerm C) {N N' : LambdaTerm C} :
      BetaCStep N N' → BetaCStep (.app M N) (.app M N')
  /-- Lambda-body congruence. -/
  | lam {M M' : LambdaTerm C} : BetaCStep M M' → BetaCStep (.lam M) (.lam M')

/-- Pure one-step $\beta$-reduction on `LambdaTerm C` (without constant absorption). -/
inductive BetaStep {C : Type u} : LambdaTerm C → LambdaTerm C → Prop
  /-- $\beta$-contraction `(λ. M) N → M[0 := N]`. -/
  | beta (M N : LambdaTerm C) : BetaStep (.app (.lam M) N) (substZero N M)
  /-- Left application congruence. -/
  | appLeft {M M' : LambdaTerm C} (N : LambdaTerm C) :
      BetaStep M M' → BetaStep (.app M N) (.app M' N)
  /-- Right application congruence. -/
  | appRight (M : LambdaTerm C) {N N' : LambdaTerm C} :
      BetaStep N N' → BetaStep (.app M N) (.app M N')
  /-- Lambda-body congruence. -/
  | lam {M M' : LambdaTerm C} : BetaStep M M' → BetaStep (.lam M) (.lam M')

/-- Every pure $\beta$-step is a $\beta c$-step. -/
theorem BetaStep.toBetaCStep {C : Type u} {M N : LambdaTerm C} (h : BetaStep M N) :
    BetaCStep M N := by
  induction h with
  | beta M N => exact .beta M N
  | appLeft N _ ih => exact .appLeft N ih
  | appRight M _ ih => exact .appRight M ih
  | lam _ ih => exact .lam ih

/-- Over an empty constant type `C`, one-step $\beta c$-reduction coincides with pure
$\beta$-reduction. -/
theorem betaCStep_iff_betaStep {C : Type u} [IsEmpty C] {M N : LambdaTerm C} :
    BetaCStep M N ↔ BetaStep M N := by
  refine ⟨fun h ↦ ?_, BetaStep.toBetaCStep⟩
  induction h with
  | beta M N => exact .beta M N
  | constApp c _ => exact IsEmpty.elim ‹IsEmpty C› c
  | appLeft N _ ih => exact .appLeft N ih
  | appRight M _ ih => exact .appRight M ih
  | lam _ ih => exact .lam ih

/-- Over an empty constant type `C`, `BetaCStep` equals `BetaStep` as binary relations. -/
theorem betaCStep_eq_betaStep {C : Type u} [IsEmpty C] :
    (@BetaCStep C) = (@BetaStep C) :=
  funext fun _ ↦ funext fun _ ↦ propext betaCStep_iff_betaStep

/-- Conversion equivalence relation generated by one-step $\beta c$-reduction. -/
def BetaCEqv {C : Type u} : LambdaTerm C → LambdaTerm C → Prop :=
  Relation.EqvGen (@BetaCStep C)

/-- Definitional expansion of `BetaCEqv`. -/
lemma betaCEqv_def {C : Type u} : (@BetaCEqv C) = Relation.EqvGen (@BetaCStep C) := rfl

/-- Characterization of `BetaCEqv` via `Relation.EqvGen BetaCStep`. -/
lemma betaCEqv_iff {C : Type u} {M N : LambdaTerm C} :
    BetaCEqv M N ↔ Relation.EqvGen BetaCStep M N := Iff.rfl

/-- One-step $\beta c$-reduction is preserved by parallel renaming. -/
theorem BetaCStep.ren {C : Type u} {M N : LambdaTerm C} (f : ℕ → ℕ) (h : BetaCStep M N) :
    BetaCStep (M.ren f) (N.ren f) := by
  induction h generalizing f with
  | beta M N =>
    rw [ren_substZero]
    exact .beta (M.ren (liftRen f)) (N.ren f)
  | constApp c N => exact .constApp c (N.ren f)
  | appLeft N _ ih => exact .appLeft (N.ren f) (ih f)
  | appRight M _ ih => exact .appRight (M.ren f) (ih f)
  | lam _ ih => exact .lam (ih (liftRen f))

/-- $\beta c$-conversion is preserved by parallel renaming. -/
theorem BetaCEqv.ren {C : Type u} {M N : LambdaTerm C} (f : ℕ → ℕ) (h : BetaCEqv M N) :
    BetaCEqv (M.ren f) (N.ren f) := by
  induction h with
  | rel _ _ hstep => exact .rel _ _ (hstep.ren f)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- $\beta c$-conversion is a congruence under $\lambda$-abstraction. -/
theorem BetaCEqv.lam {C : Type u} {M N : LambdaTerm C} (h : BetaCEqv M N) :
    BetaCEqv (.lam M) (.lam N) := by
  induction h with
  | rel _ _ hstep => exact .rel _ _ (.lam hstep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- $\beta c$-conversion is a left congruence for application. -/
theorem BetaCEqv.appLeft {C : Type u} {M M' : LambdaTerm C} (N : LambdaTerm C)
    (h : BetaCEqv M M') : BetaCEqv (.app M N) (.app M' N) := by
  induction h with
  | rel _ _ hstep => exact .rel _ _ (.appLeft N hstep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- $\beta c$-conversion is a right congruence for application. -/
theorem BetaCEqv.appRight {C : Type u} (M : LambdaTerm C) {N N' : LambdaTerm C}
    (h : BetaCEqv N N') : BetaCEqv (.app M N) (.app M N') := by
  induction h with
  | rel _ _ hstep => exact .rel _ _ (.appRight M hstep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- $\beta c$-conversion is a congruence in both arguments of application. -/
theorem BetaCEqv.app {C : Type u} {M M' N N' : LambdaTerm C}
    (hM : BetaCEqv M M') (hN : BetaCEqv N N') : BetaCEqv (.app M N) (.app M' N') :=
  .trans _ _ _ (hM.appLeft N) (hN.appRight M')

private lemma reflTransGen_betaCStep_appLeft {C : Type u} {M M' : LambdaTerm C}
    (N : LambdaTerm C) (h : Relation.ReflTransGen BetaCStep M M') :
    Relation.ReflTransGen BetaCStep (.app M N) (.app M' N) := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (.appLeft N hstep)

private lemma reflTransGen_betaCStep_appRight {C : Type u} (M : LambdaTerm C)
    {N N' : LambdaTerm C} (h : Relation.ReflTransGen BetaCStep N N') :
    Relation.ReflTransGen BetaCStep (.app M N) (.app M N') := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (.appRight M hstep)

private lemma reflTransGen_betaCStep_lam {C : Type u} {M M' : LambdaTerm C}
    (h : Relation.ReflTransGen BetaCStep M M') :
    Relation.ReflTransGen BetaCStep (.lam M) (.lam M') := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (.lam hstep)

/-- Takahashi's parallel $\beta c$-reduction on `LambdaTerm C`, contracting an arbitrary subset of
simultaneous $\beta$- and $c$-redexes in one step. -/
inductive ParCStep {C : Type u} : LambdaTerm C → LambdaTerm C → Prop
  /-- Reflexive variable step. -/
  | var (n : ℕ) : ParCStep (.var n) (.var n)
  /-- Reflexive constant step. -/
  | const (c : C) : ParCStep (.const c) (.const c)
  /-- Parallel reduction under a $\lambda$-binder. -/
  | lam {M M' : LambdaTerm C} : ParCStep M M' → ParCStep (.lam M) (.lam M')
  /-- Parallel reduction of both sides of an application. -/
  | app {M M' N N' : LambdaTerm C} :
      ParCStep M M' → ParCStep N N' → ParCStep (.app M N) (.app M' N')
  /-- Simultaneous $\beta$-contraction with parallel reduction in body and argument. -/
  | beta {M M' N N' : LambdaTerm C} :
      ParCStep M M' → ParCStep N N' → ParCStep (.app (.lam M) N) (substZero N' M')
  /-- Parallel constant absorption `c N ⇒ c`. -/
  | constApp (c : C) (N : LambdaTerm C) : ParCStep (.app (.const c) N) (.const c)

/-- Parallel $\beta c$-reduction is reflexive. -/
theorem ParCStep.refl {C : Type u} (M : LambdaTerm C) : ParCStep M M := by
  induction M with
  | var n => exact .var n
  | const c => exact .const c
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ ih => exact .lam ih

/-- Every one-step $\beta c$-reduction is a parallel $\beta c$-reduction step. -/
theorem BetaCStep.toParCStep {C : Type u} {M N : LambdaTerm C} (h : BetaCStep M N) :
    ParCStep M N := by
  induction h with
  | beta M N => exact .beta (.refl M) (.refl N)
  | constApp c N => exact .constApp c N
  | appLeft N _ ih => exact .app ih (.refl N)
  | appRight M _ ih => exact .app (.refl M) ih
  | lam _ ih => exact .lam ih

/-- Every parallel $\beta c$-reduction step decomposes into a multi-step `BetaCStep` reduction. -/
theorem ParCStep.toReflTransGen_betaCStep {C : Type u} {M N : LambdaTerm C} (h : ParCStep M N) :
    Relation.ReflTransGen BetaCStep M N := by
  induction h with
  | var _ | const _ => exact .refl
  | lam _ ih => exact reflTransGen_betaCStep_lam ih
  | app _ _ ihM ihN =>
    exact (reflTransGen_betaCStep_appLeft _ ihM).trans (reflTransGen_betaCStep_appRight _ ihN)
  | beta _ _ ihM ihN =>
    exact ((reflTransGen_betaCStep_appLeft _ (reflTransGen_betaCStep_lam ihM)).trans
      (reflTransGen_betaCStep_appRight _ ihN)).tail (.beta _ _)
  | constApp c N => exact .single (.constApp c N)

/-- Parallel $\beta c$-reduction is preserved by parallel renaming. -/
theorem ParCStep.ren {C : Type u} {M M' : LambdaTerm C} (f : ℕ → ℕ) (h : ParCStep M M') :
    ParCStep (M.ren f) (M'.ren f) := by
  induction h generalizing f with
  | var n => exact .var (f n)
  | const c => exact .const c
  | lam _ ih => exact .lam (ih (liftRen f))
  | app _ _ ihM ihN => exact .app (ihM f) (ihN f)
  | beta _ _ ihM ihN =>
    rw [ren_substZero]
    exact .beta (ihM (liftRen f)) (ihN f)
  | constApp c N => exact .constApp c (N.ren f)

private lemma liftSubst_parCStep {C : Type u} {σ σ' : ℕ → LambdaTerm C}
    (hσ : ∀ n, ParCStep (σ n) (σ' n)) : ∀ n, ParCStep (liftSubst σ n) (liftSubst σ' n)
  | 0 => .var 0
  | n + 1 => (hσ n).ren Nat.succ

/-- Parallel $\beta c$-reduction is compatible with parallel substitution. -/
theorem ParCStep.substs {C : Type u} {M M' : LambdaTerm C} {σ σ' : ℕ → LambdaTerm C}
    (hM : ParCStep M M') (hσ : ∀ n, ParCStep (σ n) (σ' n)) :
    ParCStep (M.substs σ) (M'.substs σ') := by
  induction hM generalizing σ σ' with
  | var n => exact hσ n
  | const c => exact .const c
  | lam _ ih => exact .lam (ih (liftSubst_parCStep hσ))
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | beta _ _ ihM ihN =>
    rw [substs_substZero]
    exact .beta (ihM (liftSubst_parCStep hσ)) (ihN hσ)
  | constApp c N => exact .constApp c (N.substs σ)

/-- Parallel $\beta c$-reduction is compatible with single-variable substitution `substZero`. -/
theorem ParCStep.substZero {C : Type u} {M M' N N' : LambdaTerm C}
    (hM : ParCStep M M') (hN : ParCStep N N') :
    ParCStep (LambdaTerm.substZero N M) (LambdaTerm.substZero N' M') :=
  hM.substs fun n ↦ by cases n with | zero => exact hN | succ k => exact .var k

/-- Takahashi complete development `M*` of a `LambdaTerm C`, simultaneously contracting every
$\beta$-redex and $c$-redex present in `M`. -/
def LambdaTerm.completeDev {C : Type u} : LambdaTerm C → LambdaTerm C
  | .var n => .var n
  | .const c => .const c
  | .lam M => .lam (completeDev M)
  | .app (.lam M) N => substZero (completeDev N) (completeDev M)
  | .app (.const c) _ => .const c
  | .app (.var n) N => .app (.var n) (completeDev N)
  | .app (.app M₁ M₂) N => .app (completeDev (.app M₁ M₂)) (completeDev N)

/-- Takahashi's triangle property: every parallel reduct `N` of `M` reduces in one parallel step to
the complete development `M.completeDev`. -/
theorem ParCStep.to_completeDev {C : Type u} {M N : LambdaTerm C} (h : ParCStep M N) :
    ParCStep N M.completeDev := by
  induction h with
  | var n => exact .var n
  | const c => exact .const c
  | lam _ ih => exact .lam ih
  | beta _ _ ihM ihN => exact ihM.substZero ihN
  | constApp c _ => exact .const c
  | app hM _ ihM ihN =>
    cases hM with
    | var _ => exact .app ihM ihN
    | const c => exact .constApp c _
    | lam _ =>
      cases ihM with
      | lam ihM₀ => exact .beta ihM₀ ihN
    | app _ _ => exact .app ihM ihN
    | beta _ _ => exact .app ihM ihN
    | constApp _ _ => exact .app ihM ihN

/-- Every term reduces in one parallel step to its complete development. -/
theorem ParCStep.self_to_completeDev {C : Type u} (M : LambdaTerm C) :
    ParCStep M M.completeDev :=
  (ParCStep.refl M).to_completeDev

/-- Diamond property for parallel $\beta c$-reduction `ParCStep`. -/
theorem parCStep_diamond {C : Type u} {M N₁ N₂ : LambdaTerm C}
    (h₁ : ParCStep M N₁) (h₂ : ParCStep M N₂) :
    ∃ P, ParCStep N₁ P ∧ ParCStep N₂ P :=
  ⟨M.completeDev, h₁.to_completeDev, h₂.to_completeDev⟩

private lemma isSemiConfluent_parCStep {C : Type u} : Relation.IsSemiConfluent (@ParCStep C) := by
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | head haa₁ _ ih =>
    rcases parCStep_diamond hab haa₁ with ⟨d, hbd, ha₁d⟩
    rcases ih d ha₁d with ⟨e, hde, hce⟩
    exact ⟨e, .head hbd hde, hce⟩

/-- Parallel $\beta c$-reduction is confluent. -/
theorem isConfluent_parCStep {C : Type u} : Relation.IsConfluent (@ParCStep C) :=
  Relation.strip_lemma isSemiConfluent_parCStep

/-- Multi-step $\beta c$-reduction coincides with multi-step parallel $\beta c$-reduction. -/
theorem reflTransGen_betaCStep_iff_parCStep {C : Type u} {M N : LambdaTerm C} :
    Relation.ReflTransGen BetaCStep M N ↔ Relation.ReflTransGen ParCStep M N := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep.toParCStep
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans hstep.toReflTransGen_betaCStep

/-- **Confluence of $\beta c$-reduction**: `BetaCStep` is confluent on `LambdaTerm C` for any
constant type `C`. -/
theorem isConfluent_betaCStep {C : Type u} : Relation.IsConfluent (@BetaCStep C) := by
  intro a b c hab hac
  rcases isConfluent_parCStep a b c (reflTransGen_betaCStep_iff_parCStep.mp hab)
    (reflTransGen_betaCStep_iff_parCStep.mp hac) with ⟨d, hbd, hcd⟩
  exact ⟨d, reflTransGen_betaCStep_iff_parCStep.mpr hbd,
    reflTransGen_betaCStep_iff_parCStep.mpr hcd⟩

/-- **Church–Rosser theorem for $\beta c$-reduction**: any two $\beta c$-convertible terms admit a
common multi-step `BetaCStep`-reduct. -/
theorem isChurchRosser_betaCStep {C : Type u} : Relation.IsChurchRosser (@BetaCStep C) :=
  isConfluent_betaCStep.isChurchRosser

/-- Confluence of pure $\beta$-reduction on `LambdaTerm C` whenever `C` is empty (in particular
for `C = PEmpty`). -/
theorem isConfluent_betaStep {C : Type u} [IsEmpty C] : Relation.IsConfluent (@BetaStep C) := by
  rw [← betaCStep_eq_betaStep]
  exact isConfluent_betaCStep

/-- Church–Rosser theorem for pure $\beta$-reduction on `LambdaTerm C` whenever `C` is empty (in
particular for `C = PEmpty`). -/
theorem isChurchRosser_betaStep {C : Type u} [IsEmpty C] :
    Relation.IsChurchRosser (@BetaStep C) :=
  isConfluent_betaStep.isChurchRosser

/-- Normal-form uniqueness for $\beta c$-conversion: any two $\beta c$-convertible
`BetaCStep`-normal forms are syntactically equal. -/
theorem eq_of_betaCEqv_of_isNormalForm {C : Type u} {M N : LambdaTerm C}
    (hM : Relation.IsNormalForm BetaCStep M) (hN : Relation.IsNormalForm BetaCStep N)
    (h : BetaCEqv M N) : M = N :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent isConfluent_betaCStep h hM hN

/-- Extracting `BetaCEqv M N` from equality of quotient classes in `Quot (@BetaCEqv C)`. -/
theorem betaCEqv_of_quot_mk_eq {C : Type u} {M N : LambdaTerm C}
    (h : Quot.mk (@BetaCEqv C) M = Quot.mk (@BetaCEqv C) N) : BetaCEqv M N := by
  have hM : Quot.lift (fun X ↦ BetaCEqv M X)
      (fun _ _ hxy ↦ propext ⟨fun hmx ↦ .trans _ _ _ hmx hxy,
        fun hmy ↦ .trans _ _ _ hmy (.symm _ _ hxy)⟩)
      (Quot.mk (@BetaCEqv C) M) := .refl M
  rw [h] at hM
  exact hM

/-- Normal-form uniqueness directly at the quotient level `Quot (@BetaCEqv C)`. -/
theorem eq_of_quot_mk_eq_of_isNormalForm {C : Type u} {M N : LambdaTerm C}
    (hM : Relation.IsNormalForm BetaCStep M) (hN : Relation.IsNormalForm BetaCStep N)
    (h : Quot.mk (@BetaCEqv C) M = Quot.mk (@BetaCEqv C) N) : M = N :=
  eq_of_betaCEqv_of_isNormalForm hM hN (betaCEqv_of_quot_mk_eq h)

end ReductionAndChurchRosser

section LambdaQuotModel

open LambdaTerm

/-- The quotient of untyped $\lambda$-terms with constants `C` modulo $\beta c$-conversion. -/
def LambdaQuot (C : Type u) : Type u := Quot (@BetaCEqv C)

/-- The pure $\lambda\beta$ term model `LambdaQuot PEmpty`. -/
abbrev LambdaBeta : Type := LambdaQuot PEmpty

namespace LambdaQuot

/-- Canonical quotient map sending a $\lambda$-term `M` to its $\beta c$-equivalence class in
`LambdaQuot C`. -/
def mk {C : Type u} (M : LambdaTerm C) : LambdaQuot C := Quot.mk (@BetaCEqv C) M

/-- Definitional expansion of `LambdaQuot.mk`. -/
lemma mk_def {C : Type u} (M : LambdaTerm C) : mk M = Quot.mk (@BetaCEqv C) M := rfl

/-- Equality of quotient classes in `LambdaQuot C` is equivalent to $\beta c$-conversion. -/
@[simp, grind =]
lemma mk_eq_iff {C : Type u} {M N : LambdaTerm C} : mk M = mk N ↔ BetaCEqv M N :=
  ⟨betaCEqv_of_quot_mk_eq, Quot.sound⟩

/-- Induction principle on `LambdaQuot C` via term representatives `mk M`. -/
protected theorem ind {C : Type u} {p : LambdaQuot C → Prop} (h : ∀ M : LambdaTerm C, p (mk M)) :
    ∀ q : LambdaQuot C, p q :=
  Quot.ind h

/-- Chosen representative term in `LambdaTerm C` of a quotient class `q : LambdaQuot C`. -/
noncomputable def rep {C : Type u} (q : LambdaQuot C) : LambdaTerm C := Quot.out q

/-- Definitional expansion of `LambdaQuot.rep`. -/
lemma rep_def {C : Type u} (q : LambdaQuot C) : q.rep = Quot.out q := rfl

/-- Projecting the chosen representative `q.rep` back to `LambdaQuot C` recovers `q`. -/
@[simp, grind =]
lemma mk_rep {C : Type u} (q : LambdaQuot C) : mk q.rep = q := Quot.out_eq q

/-- Application on `LambdaQuot C` induced by syntactic application on `LambdaTerm C`. -/
def mul {C : Type u} : LambdaQuot C → LambdaQuot C → LambdaQuot C :=
  Quot.lift₂ (fun M N ↦ mk (.app M N))
    (fun _ _ _ h ↦ Quot.sound (h.appRight _))
    (fun _ _ _ h ↦ Quot.sound (h.appLeft _))

/-- Binary application `*` on `LambdaQuot C`. -/
instance instMul {C : Type u} : Mul (LambdaQuot C) where
  mul := mul

/-- Application of quotient classes computes on term representatives. -/
@[simp, grind =]
lemma mk_mul_mk {C : Type u} (M N : LambdaTerm C) : mk M * mk N = mk (.app M N) := rfl

/-- The quotient class of a $\lambda$-abstraction `λ. M` in `LambdaQuot C`. -/
def lamClass {C : Type u} (M : LambdaTerm C) : LambdaQuot C := mk (.lam M)

/-- Definitional expansion of `LambdaQuot.lamClass`. -/
lemma lamClass_def {C : Type u} (M : LambdaTerm C) : lamClass M = mk (.lam M) := rfl

/-- $\beta$-reduction rule in `LambdaQuot C`: applying `lamClass M` to `mk N` equals
`mk (substZero N M)`. -/
@[simp, grind =]
theorem lamClass_mul_mk {C : Type u} (M N : LambdaTerm C) :
    lamClass M * mk N = mk (substZero N M) :=
  Quot.sound (.rel _ _ (.beta M N))

/-- The $K$-combinator term $\lambda x y.\, x$ in de Bruijn syntax. -/
def kTerm {C : Type u} : LambdaTerm C := .lam (.lam (.var 1))

/-- Definitional expansion of `kTerm`. -/
lemma kTerm_def {C : Type u} : (kTerm : LambdaTerm C) = .lam (.lam (.var 1)) := rfl

/-- The $S$-combinator term $\lambda x y z.\, (x\, z)\,(y\, z)$ in de Bruijn syntax. -/
def sTerm {C : Type u} : LambdaTerm C :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Definitional expansion of `sTerm`. -/
lemma sTerm_def {C : Type u} :
    (sTerm : LambdaTerm C) =
      .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) := rfl

/-- The second-projection combinator term $\mathbf{K}_* = \lambda x y.\, y$ in de Bruijn syntax. -/
def kStarTerm {C : Type u} : LambdaTerm C := .lam (.lam (.var 0))

/-- Definitional expansion of `kStarTerm`. -/
lemma kStarTerm_def {C : Type u} : (kStarTerm : LambdaTerm C) = .lam (.lam (.var 0)) := rfl

private lemma substZero_kTerm {C : Type u} (M : LambdaTerm C) :
    substZero M (.lam (.var 1)) = .lam M.shift1 := rfl

private lemma substZero_sTerm_step1 {C : Type u} (X : LambdaTerm C) :
    substZero X (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) =
      .lam (.lam (.app (.app X.shift1.shift1 (.var 0)) (.app (.var 1) (.var 0)))) := rfl

private lemma substZero_sTerm_step2 {C : Type u} (X Y : LambdaTerm C) :
    substZero Y (.lam (.app (.app X.shift1.shift1 (.var 0)) (.app (.var 1) (.var 0)))) =
      .lam (.app (.app X.shift1 (.var 0)) (.app Y.shift1 (.var 0))) := by
  simp only [substZero_def, substs_lam, substs_app, substs_var_term, liftSubst_zero,
    liftSubst_succ, substZeroEnv_zero]
  congr 3
  simp only [shift1_def, substs_ren]
  have h : (liftSubst (substZeroEnv Y) ∘ Nat.succ) ∘ Nat.succ = var ∘ Nat.succ := by
    funext n; rfl
  rw [h, ← substs_ren, substs_var]

private lemma substZero_sTerm_step3 {C : Type u} (X Y Z : LambdaTerm C) :
    substZero Z (.app (.app X.shift1 (.var 0)) (.app Y.shift1 (.var 0))) =
      .app (.app X Z) (.app Y Z) := by
  simp only [substZero_app, substZero_shift1, substZero_var_zero]

/-- `LambdaQuot C` forms a total combinatory algebra with $K = [\lambda x y.\, x]$ and
$S = [\lambda x y z.\, (x\, z)\,(y\, z)]$. -/
instance instCombinatoryAlgebra {C : Type u} : CombinatoryAlgebra (LambdaQuot C) where
  kComb := mk kTerm
  sComb := mk sTerm
  mul_kComb x y := by
    induction x using LambdaQuot.ind with | _ M =>
    induction y using LambdaQuot.ind with | _ N =>
    change lamClass (.lam (.var 1)) * mk M * mk N = mk M
    rw [lamClass_mul_mk, substZero_kTerm]
    change lamClass M.shift1 * mk N = mk M
    rw [lamClass_mul_mk, substZero_shift1]
  mul_sComb x y z := by
    induction x using LambdaQuot.ind with | _ X =>
    induction y using LambdaQuot.ind with | _ Y =>
    induction z using LambdaQuot.ind with | _ Z =>
    change lamClass (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
      mk X * mk Y * mk Z = mk X * mk Z * (mk Y * mk Z)
    rw [lamClass_mul_mk, substZero_sTerm_step1]
    change lamClass (.lam (.app (.app X.shift1.shift1 (.var 0)) (.app (.var 1) (.var 0)))) *
      mk Y * mk Z = mk (.app (.app X Z) (.app Y Z))
    rw [lamClass_mul_mk, substZero_sTerm_step2]
    change lamClass (.app (.app X.shift1 (.var 0)) (.app Y.shift1 (.var 0))) * mk Z =
      mk (.app (.app X Z) (.app Y Z))
    rw [lamClass_mul_mk, substZero_sTerm_step3]

/-- Definitional identification of `kComb` in `LambdaQuot C`. -/
lemma kComb_eq {C : Type u} : (kComb : LambdaQuot C) = mk kTerm := rfl

/-- Definitional identification of `sComb` in `LambdaQuot C`. -/
lemma sComb_eq {C : Type u} : (sComb : LambdaQuot C) = mk sTerm := rfl

/-- Constant element `[c]` in `LambdaQuot C` corresponding to `c : C`. -/
def constVal {C : Type u} (c : C) : LambdaQuot C := mk (.const c)

/-- Definitional expansion of `LambdaQuot.constVal`. -/
lemma constVal_def {C : Type u} (c : C) : constVal c = mk (.const c) := rfl

/-- Every constant element `constVal c` in `LambdaQuot C` is left-absorbing:
`constVal c * x = constVal c`. -/
@[simp, grind =]
theorem constVal_mul {C : Type u} (c : C) (x : LambdaQuot C) :
    constVal c * x = constVal c := by
  induction x using LambdaQuot.ind with | _ N =>
  exact Quot.sound (.rel _ _ (.constApp c N))

/-- The second-projection combinator $\mathbf{K}_* = [\lambda x y.\, y]$ in `LambdaQuot C`. -/
def kStarComb {C : Type u} : LambdaQuot C := mk kStarTerm

/-- Definitional expansion of `LambdaQuot.kStarComb`. -/
lemma kStarComb_def {C : Type u} : (kStarComb : LambdaQuot C) = mk kStarTerm := rfl

/-- Reduction law $(\mathbf{K}_* \cdot x) \cdot y = y$ in `LambdaQuot C`. -/
@[simp, grind =]
theorem kStarComb_mul_mul {C : Type u} (x y : LambdaQuot C) :
    (kStarComb : LambdaQuot C) * x * y = y := by
  induction x using LambdaQuot.ind with | _ M =>
  induction y using LambdaQuot.ind with | _ N =>
  change lamClass (.lam (.var 0)) * mk M * mk N = mk N
  rw [lamClass_mul_mk]
  change lamClass (.var 0) * mk N = mk N
  rw [lamClass_mul_mk, substZero_var_zero]

/-- `kTerm` is in `BetaCStep`-normal form. -/
theorem isNormalForm_kTerm {C : Type u} : Relation.IsNormalForm (@BetaCStep C) kTerm := by
  intro _ h; cases h with | lam h => cases h with | lam h => cases h

/-- `kStarTerm` is in `BetaCStep`-normal form. -/
theorem isNormalForm_kStarTerm {C : Type u} : Relation.IsNormalForm (@BetaCStep C) kStarTerm := by
  intro _ h; cases h with | lam h => cases h with | lam h => cases h

/-- Every bare constant term `.const c` is in `BetaCStep`-normal form. -/
theorem isNormalForm_const {C : Type u} (c : C) :
    Relation.IsNormalForm (@BetaCStep C) (.const c) := by
  intro _ h; cases h

/-- The constants `constVal : C → LambdaQuot C` embed injectively into `LambdaQuot C`. -/
theorem constVal_injective {C : Type u} : Function.Injective (@constVal C) := by
  intro c₁ c₂ h
  have heq := eq_of_quot_mk_eq_of_isNormalForm (isNormalForm_const c₁) (isNormalForm_const c₂) h
  injection heq

/-- In `LambdaQuot C`, the combinators `kComb` ($\mathbf{K}$) and `kStarComb` ($\mathbf{K}_*$) are
distinct by normal-form uniqueness. -/
theorem kComb_ne_kStarComb {C : Type u} : (kComb : LambdaQuot C) ≠ kStarComb := by
  intro h
  rw [kComb_eq, kStarComb_def, mk_def, mk_def] at h
  have heq := eq_of_quot_mk_eq_of_isNormalForm isNormalForm_kTerm isNormalForm_kStarTerm h
  cases heq

private noncomputable def polyToTerm {C : Type u} : PolyExpr (LambdaQuot C) → LambdaTerm C
  | .var => .var 0
  | .const q => q.rep.shift1
  | .app e₁ e₂ => .app (polyToTerm e₁) (polyToTerm e₂)

private noncomputable def polyConstBound {C : Type u} : PolyExpr (LambdaQuot C) → ℕ
  | .var => 0
  | .const q => q.rep.freeVarsBound
  | .app e₁ e₂ => max (polyConstBound e₁) (polyConstBound e₂)

private lemma kComb_mul_mk {C : Type u} (M : LambdaTerm C) :
    (kComb : LambdaQuot C) * mk M = lamClass M.shift1 := by
  rw [kComb_eq]
  change lamClass (.lam (.var 1)) * mk M = lamClass M.shift1
  rw [lamClass_mul_mk, substZero_kTerm, lamClass_def]

private lemma sComb_mul_lamClass_lamClass {C : Type u} (M N : LambdaTerm C) :
    (sComb : LambdaQuot C) * lamClass M * lamClass N = lamClass (.app M N) := by
  rw [sComb_eq]
  change lamClass (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
    mk (.lam M) * mk (.lam N) = mk (.lam (.app M N))
  rw [lamClass_mul_mk, substZero_sTerm_step1]
  change lamClass (.lam (.app (.app (LambdaTerm.lam M).shift1.shift1 (.var 0))
      (.app (.var 1) (.var 0)))) * mk (.lam N) = mk (.lam (.app M N))
  rw [lamClass_mul_mk, substZero_sTerm_step2]
  have hM : BetaCEqv (.app (LambdaTerm.lam M).shift1 (.var 0)) M := by
    have hstep : BetaCStep (.app (.lam (M.ren (liftRen Nat.succ))) (.var 0))
        (substZero (.var 0) (M.ren (liftRen Nat.succ))) := .beta _ _
    rw [substZero_var_zero_ren_liftSucc] at hstep
    exact .rel _ _ hstep
  have hN : BetaCEqv (.app (LambdaTerm.lam N).shift1 (.var 0)) N := by
    have hstep : BetaCStep (.app (.lam (N.ren (liftRen Nat.succ))) (.var 0))
        (substZero (.var 0) (N.ren (liftRen Nat.succ))) := .beta _ _
    rw [substZero_var_zero_ren_liftSucc] at hstep
    exact .rel _ _ hstep
  exact Quot.sound ((hM.app hN).lam)

private lemma iComb_eq_lamClass_var_zero {C : Type u} :
    (iComb : LambdaQuot C) = lamClass (.var 0) := by
  rw [iComb_def, kComb_eq, sComb_eq]
  change lamClass (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
    mk (kTerm : LambdaTerm C) * mk (kTerm : LambdaTerm C) = mk (.lam (.var 0))
  rw [lamClass_mul_mk, substZero_sTerm_step1]
  change lamClass (.lam (.app (.app (kTerm : LambdaTerm C).shift1.shift1 (.var 0))
      (.app (.var 1) (.var 0)))) * mk (kTerm : LambdaTerm C) = mk (.lam (.var 0))
  rw [lamClass_mul_mk, substZero_sTerm_step2]
  have h1 : BetaCStep
      (.app (.app (kTerm : LambdaTerm C).shift1 (.var 0))
        (.app (kTerm : LambdaTerm C).shift1 (.var 0)))
      (.app (.lam (.var 1)) (.app (kTerm : LambdaTerm C).shift1 (.var 0))) :=
    .appLeft _ (.beta (.lam (.var 1)) (.var 0))
  have h2 : BetaCStep
      (.app (.lam (.var 1)) (.app (kTerm : LambdaTerm C).shift1 (.var 0))) (.var 0) :=
    .beta (.var 1) _
  exact Quot.sound (BetaCEqv.lam (.trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)))

private lemma bracketAbstract_eq_lamClass_polyToTerm {C : Type u}
    (e : PolyExpr (LambdaQuot C)) :
    e.bracketAbstract = lamClass (polyToTerm e) := by
  induction e with
  | var => exact iComb_eq_lamClass_var_zero
  | const q =>
    simp only [PolyExpr.bracketAbstract_const, polyToTerm]
    calc
      (kComb : LambdaQuot C) * q = kComb * mk q.rep := by rw [mk_rep]
      _ = lamClass q.rep.shift1 := kComb_mul_mk q.rep
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [PolyExpr.bracketAbstract_app, polyToTerm, ih₁, ih₂]
    exact sComb_mul_lamClass_lamClass (polyToTerm e₁) (polyToTerm e₂)

private lemma eval_mk_eq_mk_substZero_polyToTerm {C : Type u}
    (e : PolyExpr (LambdaQuot C)) (M : LambdaTerm C) :
    e.eval (mk M) = mk (substZero M (polyToTerm e)) := by
  induction e with
  | var => rfl
  | const q =>
    simp only [PolyExpr.eval_const, polyToTerm, substZero_shift1, mk_rep]
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [PolyExpr.eval_app, polyToTerm, substZero_app, ih₁, ih₂, mk_mul_mk]

private def cycRen (k n : ℕ) : ℕ :=
  if n = k then 0 else if n < k then n + 1 else n

private lemma ren_cycRen_substZero_polyToTerm {C : Type u}
    (e : PolyExpr (LambdaQuot C)) {k : ℕ} (hk : polyConstBound e ≤ k) :
    (substZero (.var k) (polyToTerm e)).ren (cycRen k) = polyToTerm e := by
  induction e with
  | var =>
    simp only [polyToTerm, substZero_var_zero, ren_var, cycRen, ↓reduceIte]
  | const q =>
    rw [polyToTerm, substZero_shift1, shift1_def]
    apply ren_congr
    intro n hn
    have hnk : n < k := lt_of_lt_of_le hn hk
    simp only [cycRen, ne_of_lt hnk, ↓reduceIte, hnk]
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [polyToTerm, substZero_app, ren_app]
    rw [ih₁ (le_trans (le_max_left _ _) hk), ih₂ (le_trans (le_max_right _ _) hk)]

/-- `LambdaQuot C` is *not* fully extensional: the distinct elements `[var 0]` and
`[λ x. (var 1) x]` agree under application to every `a : LambdaQuot C`. -/
theorem not_forall_ext {C : Type u} :
    ∃ f g : LambdaQuot C, (∀ a : LambdaQuot C, f * a = g * a) ∧ f ≠ g := by
  refine ⟨mk (.var 0), lamClass (.app (.var 1) (.var 0)), fun a ↦ ?_, fun h ↦ ?_⟩
  · induction a using LambdaQuot.ind with | _ N =>
    rw [lamClass_mul_mk, mk_mul_mk]
    rfl
  · rw [lamClass_def, mk_def, mk_def] at h
    have hn1 : Relation.IsNormalForm (@BetaCStep C) (.var 0) := fun _ hs ↦ by cases hs
    have hn2 : Relation.IsNormalForm (@BetaCStep C) (.lam (.app (.var 1) (.var 0))) := by
      intro _ hs; cases hs with | lam hs => cases hs with
        | appLeft _ hs => cases hs
        | appRight _ hs => cases hs
    have heq := eq_of_quot_mk_eq_of_isNormalForm hn1 hn2 h
    cases heq

end LambdaQuot

/-- `LambdaQuot C` is nontrivial for every constant type `C`, witnessed by
`kComb ≠ LambdaQuot.kStarComb`. -/
instance instNontrivialLambdaQuot {C : Type u} : Nontrivial (LambdaQuot C) :=
  ⟨⟨kComb, LambdaQuot.kStarComb, LambdaQuot.kComb_ne_kStarComb⟩⟩

/-- The $\lambda\beta c$ quotient term model `LambdaQuot C` (and in particular `LambdaBeta`) is a
weakly extensional combinatory algebra. -/
instance instIsWeaklyExtensionalLambdaQuot {C : Type u} : IsWeaklyExtensional (LambdaQuot C) where
  ext_bracketAbstract e₁ e₂ h := by
    let k : ℕ := max (LambdaQuot.polyConstBound e₁) (LambdaQuot.polyConstBound e₂)
    have hval : e₁.eval (LambdaQuot.mk (.var k)) = e₂.eval (LambdaQuot.mk (.var k)) :=
      h (LambdaQuot.mk (.var k))
    rw [LambdaQuot.eval_mk_eq_mk_substZero_polyToTerm,
      LambdaQuot.eval_mk_eq_mk_substZero_polyToTerm, LambdaQuot.mk_eq_iff] at hval
    have hren : BetaCEqv
        ((substZero (.var k) (LambdaQuot.polyToTerm e₁)).ren (LambdaQuot.cycRen k))
        ((substZero (.var k) (LambdaQuot.polyToTerm e₂)).ren (LambdaQuot.cycRen k)) :=
      hval.ren (LambdaQuot.cycRen k)
    rw [LambdaQuot.ren_cycRen_substZero_polyToTerm e₁ (le_max_left _ _),
      LambdaQuot.ren_cycRen_substZero_polyToTerm e₂ (le_max_right _ _)] at hren
    rw [LambdaQuot.bracketAbstract_eq_lamClass_polyToTerm,
      LambdaQuot.bracketAbstract_eq_lamClass_polyToTerm, LambdaQuot.lamClass_def,
      LambdaQuot.lamClass_def, LambdaQuot.mk_eq_iff]
    exact hren.lam

end LambdaQuotModel

end CombinatoryAlgebra
