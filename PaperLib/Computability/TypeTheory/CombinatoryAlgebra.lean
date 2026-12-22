module

public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic

/-!
# Total Combinatory Algebras, Combinatory Completeness, and Engeler's Graph Model

This module develops total combinatory algebras directly on Mathlib's binary multiplication carrier
(`Mul A`), derived $I, B, C, W$ combinators, single-variable and multivariable applicative
polynomials with bracket abstraction, Curry's and Turing's fixed-point combinators, Schönfinkel's
combinatory completeness equivalence (`CombinatoryAlgebra.IsCombinatorilyComplete` iff existence of
$K$ and $S$ combinators), non-completeness of $(\mathbb{N}, \cdot)$, and Engeler's
universe-polymorphic power-set graph model on `Set (EngelerBasis α)`.

## Main declarations

- `CombinatoryAlgebra`, `CombinatoryAlgebra.instCombinatoryAlgebraPUnit`,
  `CombinatoryAlgebra.instCombinatoryAlgebraProd`, `CombinatoryAlgebra.instCombinatoryAlgebraPi`:
  total combinatory algebra typeclass and canonical unit, binary product, and indexed product
  instances.
- `CombinatoryAlgebra.iComb`, `CombinatoryAlgebra.bComb`, `CombinatoryAlgebra.cComb`,
  `CombinatoryAlgebra.wComb`, `CombinatoryAlgebra.subsingleton_iff_kComb_eq_sComb`,
  `CombinatoryAlgebra.kComb_ne_sComb`: derived combinators and degeneracy characterization $K = S$.
- `CombinatoryAlgebra.PolyExpr`, `CombinatoryAlgebra.PolyExpr.bracketAbstract`,
  `CombinatoryAlgebra.fixedPoint`, `CombinatoryAlgebra.mul_fixedPoint`: single-variable applicative
  polynomials, bracket abstraction, and Curry's fixed-point theorem.
- `CombinatoryAlgebra.TermExpr`, `CombinatoryAlgebra.TermExpr.bracketAbstract`,
  `CombinatoryAlgebra.turingComb`, `CombinatoryAlgebra.turingComb_mul`: multivariable applicative
  polynomials, iterated bracket abstraction, and Turing's uniform internal fixed-point combinator.
- `CombinatoryAlgebra.IsCombinatorilyComplete`,
  `CombinatoryAlgebra.isCombinatorilyComplete_iff_exists_combinators`,
  `CombinatoryAlgebra.not_isCombinatorilyComplete_nat`: Schönfinkel's combinatory completeness
  equivalence and negative witness on $(\mathbb{N}, \cdot)$.
- `EngelerBasis`, `EngelerBasis.appSet`, `EngelerBasis.kSet`, `EngelerBasis.sSet`,
  `EngelerBasis.instCombinatoryAlgebraSet`, `EngelerBasis.kSet_ne_sSet`: Engeler's power-set graph
  model of a nontrivial total combinatory algebra over any nonempty atom type `α`.

## References

* Marius Buliga, *Chemical concrete machine*, arXiv:1309.6914 (2013) (source licensed under CC
  BY 3.0).
-/

@[expose] public section

section CombinatoryAlgebraClass

/-- A total combinatory algebra on a carrier type $A$ equips $A$ with binary application (`*` via
`Mul A`) and distinguished constant and substitution combinators `kComb` ($K$) and `sComb` ($S$)
satisfying $(K \cdot x) \cdot y = x$ and
$((S \cdot x) \cdot y) \cdot z = (x \cdot z) \cdot (y \cdot z)$ for all $x, y, z \in A$. -/
class CombinatoryAlgebra (A : Type*) extends Mul A where
  /-- The constant combinator $K \in A$. -/
  kComb : A
  /-- The substitution (fusion) combinator $S \in A$. -/
  sComb : A
  /-- Reduction law $(K \cdot x) \cdot y = x$ for the constant combinator. -/
  mul_kComb : ∀ x y : A, kComb * x * y = x
  /-- Reduction law $((S \cdot x) \cdot y) \cdot z = (x \cdot z) \cdot (y \cdot z)$ for the
  substitution combinator. -/
  mul_sComb : ∀ x y z : A, sComb * x * y * z = x * z * (y * z)

namespace CombinatoryAlgebra

section BasicLaws

variable {A : Type*} [CombinatoryAlgebra A]

/-- Reduction law $(K \cdot x) \cdot y = x$ for the constant combinator in $A$. -/
@[simp, grind =]
lemma kComb_mul_mul (x y : A) : (kComb : A) * x * y = x :=
  mul_kComb x y

/-- Reduction law $((S \cdot x) \cdot y) \cdot z = (x \cdot z) \cdot (y \cdot z)$ for the
substitution combinator in $A$. -/
@[simp, grind =]
lemma sComb_mul_mul_mul (x y z : A) : (sComb : A) * x * y * z = x * z * (y * z) :=
  mul_sComb x y z

end BasicLaws

section ProductInstances

/-- The trivial one-element combinatory algebra structure on `PUnit`. -/
instance instCombinatoryAlgebraPUnit : CombinatoryAlgebra PUnit where
  mul _ _ := PUnit.unit
  kComb := PUnit.unit
  sComb := PUnit.unit
  mul_kComb x _ := by cases x; rfl
  mul_sComb _ _ _ := rfl

/-- Componentwise combinatory algebra structure on a binary product $A \times B$, extending
`Prod.instMul`. -/
instance instCombinatoryAlgebraProd {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B] :
    CombinatoryAlgebra (A × B) where
  kComb := (kComb, kComb)
  sComb := (sComb, sComb)
  mul_kComb x y := Prod.ext (mul_kComb x.1 y.1) (mul_kComb x.2 y.2)
  mul_sComb x y z := Prod.ext (mul_sComb x.1 y.1 z.1) (mul_sComb x.2 y.2 z.2)

/-- First projection of `kComb` in a product combinatory algebra $A \times B$. -/
@[simp, grind =]
lemma fst_kComb {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B] :
    (kComb : A × B).1 = kComb := rfl

/-- Second projection of `kComb` in a product combinatory algebra $A \times B$. -/
@[simp, grind =]
lemma snd_kComb {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B] :
    (kComb : A × B).2 = kComb := rfl

/-- First projection of `sComb` in a product combinatory algebra $A \times B$. -/
@[simp, grind =]
lemma fst_sComb {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B] :
    (sComb : A × B).1 = sComb := rfl

/-- Second projection of `sComb` in a product combinatory algebra $A \times B$. -/
@[simp, grind =]
lemma snd_sComb {A B : Type*} [CombinatoryAlgebra A] [CombinatoryAlgebra B] :
    (sComb : A × B).2 = sComb := rfl

/-- Pointwise combinatory algebra structure on an indexed product $\prod_{i : \iota} P_i$,
extending `Pi.instMul`. -/
instance instCombinatoryAlgebraPi {ι : Type*} {P : ι → Type*} [∀ i, CombinatoryAlgebra (P i)] :
    CombinatoryAlgebra (∀ i, P i) where
  kComb _ := kComb
  sComb _ := sComb
  mul_kComb x y := funext fun i ↦ mul_kComb (x i) (y i)
  mul_sComb x y z := funext fun i ↦ mul_sComb (x i) (y i) (z i)

/-- Coordinate evaluation of `kComb` in an indexed product combinatory algebra
$\prod_{i : \iota} P_i$. -/
@[simp]
lemma kComb_apply {ι : Type*} {P : ι → Type*} [∀ i, CombinatoryAlgebra (P i)] (i : ι) :
    (kComb : ∀ i, P i) i = kComb := rfl

/-- Coordinate evaluation of `sComb` in an indexed product combinatory algebra
$\prod_{i : \iota} P_i$. -/
@[simp]
lemma sComb_apply {ι : Type*} {P : ι → Type*} [∀ i, CombinatoryAlgebra (P i)] (i : ι) :
    (sComb : ∀ i, P i) i = sComb := rfl

end ProductInstances

section DerivedCombinators

variable {A : Type*} [CombinatoryAlgebra A]

/-- The derived identity combinator $I = (S \cdot K) \cdot K \in A$. -/
def iComb : A :=
  sComb * kComb * kComb

/-- Definitional expansion of `iComb`. -/
lemma iComb_def : (iComb : A) = sComb * kComb * kComb := rfl

/-- In any combinatory algebra $A$, $I \cdot x = x$ for every $x \in A$. -/
@[simp, grind =]
theorem iComb_mul (x : A) : (iComb : A) * x = x := by
  rw [iComb_def, sComb_mul_mul_mul, kComb_mul_mul]

/-- The derived composition combinator $B = (S \cdot (K \cdot S)) \cdot K \in A$. -/
def bComb : A :=
  sComb * (kComb * sComb) * kComb

/-- Definitional expansion of `bComb`. -/
lemma bComb_def : (bComb : A) = sComb * (kComb * sComb) * kComb := rfl

/-- For all $f, g, x \in A$, the composition combinator $B$ satisfies
$((B \cdot f) \cdot g) \cdot x = f \cdot (g \cdot x)$. -/
@[simp, grind =]
theorem bComb_mul (f g x : A) : (bComb : A) * f * g * x = f * (g * x) := by
  rw [bComb_def, sComb_mul_mul_mul, kComb_mul_mul, sComb_mul_mul_mul, kComb_mul_mul]

/-- The derived argument-flipping combinator
$C = (S \cdot ((B \cdot B) \cdot S)) \cdot (K \cdot K) \in A$. -/
def cComb : A :=
  sComb * (bComb * bComb * sComb) * (kComb * kComb)

/-- Definitional expansion of `cComb`. -/
lemma cComb_def : (cComb : A) = sComb * (bComb * bComb * sComb) * (kComb * kComb) := rfl

/-- For all $f, x, y \in A$, the argument-flipping combinator $C$ satisfies
$((C \cdot f) \cdot x) \cdot y = (f \cdot y) \cdot x$. -/
@[simp, grind =]
theorem cComb_mul (f x y : A) : (cComb : A) * f * x * y = f * y * x := by
  rw [cComb_def, sComb_mul_mul_mul, bComb_mul, bComb_mul, kComb_mul_mul, sComb_mul_mul_mul,
    kComb_mul_mul]

/-- The derived argument-duplicating combinator $W = (S \cdot S) \cdot (K \cdot I) \in A$. -/
def wComb : A :=
  sComb * sComb * (kComb * iComb)

/-- Definitional expansion of `wComb`. -/
lemma wComb_def : (wComb : A) = sComb * sComb * (kComb * iComb) := rfl

/-- For all $f, x \in A$, the argument-duplicating combinator $W$ satisfies
$(W \cdot f) \cdot x = (f \cdot x) \cdot x$. -/
@[simp, grind =]
theorem wComb_mul (f x : A) : (wComb : A) * f * x = f * x * x := by
  rw [wComb_def, sComb_mul_mul_mul, kComb_mul_mul, sComb_mul_mul_mul, iComb_mul]

/-- Degeneracy equivalence in a combinatory algebra $A$: $A$ has at most one element if and only if
the combinators $K$ and $S$ coincide. -/
theorem subsingleton_iff_kComb_eq_sComb : Subsingleton A ↔ (kComb : A) = sComb := by
  refine ⟨fun h ↦ h.elim kComb sComb, fun hKS ↦ ⟨fun x y ↦ ?_⟩⟩
  have hI : (iComb : A) = kComb := by
    rw [iComb_def, ← hKS, kComb_mul_mul]
  have hK : ∀ a : A, (kComb : A) * a = a := fun a ↦ by
    rw [← hI, iComb_mul]
  have hmul : ∀ a b : A, a * b = a := fun a b ↦ by
    calc
      a * b = (kComb : A) * a * b := by rw [hK a]
      _ = a := kComb_mul_mul a b
  have hS : ∀ a : A, a = (sComb : A) := fun a ↦ by
    have h := sComb_mul_mul_mul a a a
    rwa [hmul, hmul, hmul, hmul, hmul, eq_comm] at h
  exact (hS x).trans (hS y).symm

/-- In any nontrivial combinatory algebra $A$, the combinators $K$ and $S$ are distinct. -/
theorem kComb_ne_sComb [Nontrivial A] : (kComb : A) ≠ sComb := by
  intro hKS
  have : Subsingleton A := subsingleton_iff_kComb_eq_sComb.mpr hKS
  exact false_of_nontrivial_of_subsingleton A

end DerivedCombinators

end CombinatoryAlgebra

end CombinatoryAlgebraClass

section PolynomialsAndCompleteness

namespace CombinatoryAlgebra

/-- Syntax of single-variable applicative polynomial expressions $e(v)$ with constants in $A$ and
binary application. -/
inductive PolyExpr (A : Type*) : Type _
  /-- The unique bound variable $v$. -/
  | var : PolyExpr A
  /-- A constant term from the carrier $A$. -/
  | const : A → PolyExpr A
  /-- Formal binary application $e_1 \cdot e_2$. -/
  | app : PolyExpr A → PolyExpr A → PolyExpr A
  deriving Repr

namespace PolyExpr

/-- Evaluates a single-variable applicative polynomial $e(v)$ at $a \in A$ in any magma
`[Mul A]`. -/
def eval {A : Type*} [Mul A] : PolyExpr A → A → A
  | .var, a => a
  | .const c, _ => c
  | .app e₁ e₂, a => e₁.eval a * e₂.eval a

/-- Evaluation of the variable polynomial `var` at $a \in A$. -/
@[simp, grind =]
lemma eval_var {A : Type*} [Mul A] (a : A) : (PolyExpr.var : PolyExpr A).eval a = a := rfl

/-- Evaluation of a constant polynomial `const c` at $a \in A$. -/
@[simp, grind =]
lemma eval_const {A : Type*} [Mul A] (c a : A) : (PolyExpr.const c).eval a = c := rfl

/-- Evaluation of an application polynomial `app e₁ e₂` at $a \in A$. -/
@[simp, grind =]
lemma eval_app {A : Type*} [Mul A] (e₁ e₂ : PolyExpr A) (a : A) :
    (PolyExpr.app e₁ e₂).eval a = e₁.eval a * e₂.eval a := rfl

/-- Bracket abstraction $\lambda^* v.\; e(v) \in A$ of a single-variable applicative polynomial $e$
in a combinatory algebra $A$. -/
def bracketAbstract {A : Type*} [CombinatoryAlgebra A] : PolyExpr A → A
  | .var => iComb
  | .const c => kComb * c
  | .app e₁ e₂ => sComb * e₁.bracketAbstract * e₂.bracketAbstract

/-- Bracket abstraction of the variable polynomial `var` is `iComb`. -/
@[simp, grind =]
lemma bracketAbstract_var {A : Type*} [CombinatoryAlgebra A] :
    (PolyExpr.var : PolyExpr A).bracketAbstract = iComb := rfl

/-- Bracket abstraction of a constant polynomial `const c` is `kComb * c`. -/
@[simp, grind =]
lemma bracketAbstract_const {A : Type*} [CombinatoryAlgebra A] (c : A) :
    (PolyExpr.const c).bracketAbstract = kComb * c := rfl

/-- Bracket abstraction of an application polynomial `app e₁ e₂`. -/
@[simp, grind =]
lemma bracketAbstract_app {A : Type*} [CombinatoryAlgebra A] (e₁ e₂ : PolyExpr A) :
    (PolyExpr.app e₁ e₂).bracketAbstract = sComb * e₁.bracketAbstract * e₂.bracketAbstract := rfl

/-- Single-variable combinatory completeness: for every applicative polynomial $e(v)$ over $A$ and
every $a \in A$, $(\lambda^* v.\; e(v)) \cdot a = e(a)$. -/
@[simp, grind =]
theorem bracketAbstract_mul {A : Type*} [CombinatoryAlgebra A] (e : PolyExpr A) (a : A) :
    e.bracketAbstract * a = e.eval a := by
  induction e with
  | var => exact iComb_mul a
  | const c => exact kComb_mul_mul c a
  | app e₁ e₂ ih₁ ih₂ =>
    rw [bracketAbstract_app, eval_app, sComb_mul_mul_mul, ih₁, ih₂]

end PolyExpr

/-- Curry-style fixed-point witness $\mathrm{fixedPoint}(f) = \omega_f \cdot \omega_f$ where
$\omega_f = \lambda^* v.\; f \cdot (v \cdot v)$ in a combinatory algebra $A$. -/
def fixedPoint {A : Type*} [CombinatoryAlgebra A] (f : A) : A :=
  let ω := (PolyExpr.app (.const f) (.app .var .var)).bracketAbstract
  ω * ω

/-- Definitional expansion of `fixedPoint`. -/
lemma fixedPoint_def {A : Type*} [CombinatoryAlgebra A] (f : A) :
    fixedPoint f =
      (PolyExpr.app (.const f) (.app .var .var)).bracketAbstract *
        (PolyExpr.app (.const f) (.app .var .var)).bracketAbstract := rfl

/-- First recursion (fixed-point) theorem in a combinatory algebra: every element $f \in A$ admits
a fixed point $x = \mathrm{fixedPoint}(f)$ satisfying $f \cdot x = x$. -/
theorem mul_fixedPoint {A : Type*} [CombinatoryAlgebra A] (f : A) :
    f * fixedPoint f = fixedPoint f := by
  let e : PolyExpr A := .app (.const f) (.app .var .var)
  have h := e.bracketAbstract_mul e.bracketAbstract
  simp only [e, PolyExpr.eval_app, PolyExpr.eval_const, PolyExpr.eval_var] at h
  exact h.symm

/-- Syntax of $n$-variable applicative polynomial expressions over $A$, generated by bound
variables `Fin n`, constants in $A$, and binary application. -/
inductive TermExpr (A : Type*) : ℕ → Type _
  /-- Bound variable $x_i$ indexed by $i \in \mathrm{Fin}\, n$. -/
  | bvar {n : ℕ} : Fin n → TermExpr A n
  /-- Constant term from the carrier $A$. -/
  | const {n : ℕ} : A → TermExpr A n
  /-- Formal binary application $t_1 \cdot t_2$. -/
  | app {n : ℕ} : TermExpr A n → TermExpr A n → TermExpr A n
  deriving Repr

namespace TermExpr

/-- Evaluates an $n$-variable applicative polynomial `TermExpr A n` on an argument tuple
`v : Fin n → A` in any magma `[Mul A]`. -/
def eval {A : Type*} [Mul A] {n : ℕ} : TermExpr A n → (Fin n → A) → A
  | .bvar i, v => v i
  | .const c, _ => c
  | .app t₁ t₂, v => t₁.eval v * t₂.eval v

/-- Evaluation of a bound variable `bvar i` at `v : Fin n → A`. -/
@[simp, grind =]
lemma eval_bvar {A : Type*} [Mul A] {n : ℕ} (i : Fin n) (v : Fin n → A) :
    (TermExpr.bvar i : TermExpr A n).eval v = v i := rfl

/-- Evaluation of a constant term `const c` at `v : Fin n → A`. -/
@[simp, grind =]
lemma eval_const {A : Type*} [Mul A] {n : ℕ} (c : A) (v : Fin n → A) :
    (TermExpr.const c : TermExpr A n).eval v = c := rfl

/-- Evaluation of an application term `app t₁ t₂` at `v : Fin n → A`. -/
@[simp, grind =]
lemma eval_app {A : Type*} [Mul A] {n : ℕ} (t₁ t₂ : TermExpr A n) (v : Fin n → A) :
    (TermExpr.app t₁ t₂).eval v = t₁.eval v * t₂.eval v := rfl

/-- Single-step multivariable bracket abstraction eliminating the last variable `Fin.last n` from
an $(n + 1)$-variable applicative polynomial over a combinatory algebra $A$. -/
def abstractLast {A : Type*} [CombinatoryAlgebra A] {n : ℕ} :
    TermExpr A (n + 1) → TermExpr A n
  | .bvar j =>
    if h : j = Fin.last n then .const iComb else .app (.const kComb) (.bvar (j.castPred h))
  | .const c => .app (.const kComb) (.const c)
  | .app t₁ t₂ => .app (.app (.const sComb) t₁.abstractLast) t₂.abstractLast

/-- Single-step abstraction of the last bound variable `Fin.last n` yields `const iComb`. -/
@[simp, grind =]
lemma abstractLast_bvar_last {A : Type*} [CombinatoryAlgebra A] {n : ℕ} :
    (TermExpr.bvar (Fin.last n) : TermExpr A (n + 1)).abstractLast = .const iComb := by
  simp only [abstractLast, ↓reduceDIte]

/-- Single-step abstraction of an earlier bound variable `i.castSucc` yields `K · x_i`. -/
@[simp, grind =]
lemma abstractLast_bvar_castSucc {A : Type*} [CombinatoryAlgebra A] {n : ℕ} (i : Fin n) :
    (TermExpr.bvar i.castSucc : TermExpr A (n + 1)).abstractLast =
      .app (.const kComb) (.bvar i) := by
  simp only [abstractLast, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]

/-- Single-step abstraction of a constant `const c` yields `K · c`. -/
@[simp, grind =]
lemma abstractLast_const {A : Type*} [CombinatoryAlgebra A] {n : ℕ} (c : A) :
    (TermExpr.const c : TermExpr A (n + 1)).abstractLast = .app (.const kComb) (.const c) := rfl

/-- Single-step abstraction of an application `app t₁ t₂`. -/
@[simp, grind =]
lemma abstractLast_app {A : Type*} [CombinatoryAlgebra A] {n : ℕ} (t₁ t₂ : TermExpr A (n + 1)) :
    (TermExpr.app t₁ t₂).abstractLast =
      .app (.app (.const sComb) t₁.abstractLast) t₂.abstractLast := rfl

/-- Single-step multivariable bracket abstraction soundness: evaluating `t.abstractLast` on `v`
and right-applying `x` equals evaluating `t` on `Fin.snoc v x`. -/
@[simp, grind =]
theorem eval_abstractLast_mul {A : Type*} [CombinatoryAlgebra A] {n : ℕ}
    (t : TermExpr A (n + 1)) (v : Fin n → A) (x : A) :
    t.abstractLast.eval v * x = t.eval (Fin.snoc v x) := by
  induction t with
  | bvar j =>
    by_cases h : j = Fin.last n
    · subst h
      simp only [abstractLast_bvar_last, eval_const, iComb_mul, eval_bvar, Fin.snoc_last]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      simp only [abstractLast_bvar_castSucc, eval_app, eval_const, eval_bvar, kComb_mul_mul,
        Fin.snoc_castSucc]
  | const c =>
    simp only [abstractLast_const, eval_app, eval_const, kComb_mul_mul]
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [abstractLast_app, eval_app, eval_const, sComb_mul_mul_mul, ih₁, ih₂]

/-- Iterated multivariable bracket abstraction reducing any $n$-variable applicative polynomial
`TermExpr A n` to a closed combinator in $A$. -/
def bracketAbstract {A : Type*} [CombinatoryAlgebra A] : {n : ℕ} → TermExpr A n → A
  | 0, t => t.eval Fin.elim0
  | _ + 1, t => t.abstractLast.bracketAbstract

/-- Zero-variable bracket abstraction evaluates a closed term on `Fin.elim0`. -/
@[simp, grind =]
lemma bracketAbstract_zero {A : Type*} [CombinatoryAlgebra A] (t : TermExpr A 0) :
    t.bracketAbstract = t.eval Fin.elim0 := rfl

/-- Successor-step unfolding of iterated multivariable bracket abstraction. -/
@[simp, grind =]
lemma bracketAbstract_succ {A : Type*} [CombinatoryAlgebra A] {n : ℕ} (t : TermExpr A (n + 1)) :
    t.bracketAbstract = t.abstractLast.bracketAbstract := rfl

/-- Iterated combinatory completeness: applying `t.bracketAbstract` sequentially to
`v 0, ..., v (n - 1)` via `Fin.foldl` evaluates `t` at `v`. -/
@[simp]
theorem foldl_bracketAbstract_eq_eval {A : Type*} [CombinatoryAlgebra A] :
    ∀ {n : ℕ} (t : TermExpr A n) (v : Fin n → A),
      Fin.foldl n (fun acc i ↦ acc * v i) t.bracketAbstract = t.eval v
  | 0, t, v => by
    rw [Fin.foldl_zero, bracketAbstract_zero]
    congr 1
    exact Subsingleton.elim Fin.elim0 v
  | n + 1, t, v => by
    rw [Fin.foldl_succ_last, bracketAbstract_succ,
      foldl_bracketAbstract_eq_eval t.abstractLast (fun i ↦ v i.castSucc),
      eval_abstractLast_mul]
    congr 1
    exact Fin.snoc_init_self v

end TermExpr

/-- Turing's uniform internal fixed-point combinator $\Theta = u \cdot u \in A$, where
$u = \Lambda^*(x_1 \cdot ((x_0 \cdot x_0) \cdot x_1))$. -/
def turingComb {A : Type*} [CombinatoryAlgebra A] : A :=
  let u :=
    (TermExpr.app (.bvar 1) (.app (.app (.bvar 0) (.bvar 0)) (.bvar 1)) :
      TermExpr A 2).bracketAbstract
  u * u

/-- Definitional expansion of `turingComb`. -/
lemma turingComb_def {A : Type*} [CombinatoryAlgebra A] :
    (turingComb : A) =
      let u :=
        (TermExpr.app (.bvar 1) (.app (.app (.bvar 0) (.bvar 0)) (.bvar 1)) :
          TermExpr A 2).bracketAbstract
      u * u := rfl

/-- Turing's uniform fixed-point combinator equation: for every $f \in A$,
$\Theta \cdot f = f \cdot (\Theta \cdot f)$. -/
theorem turingComb_mul {A : Type*} [CombinatoryAlgebra A] (f : A) :
    (turingComb : A) * f = f * (turingComb * f) := by
  let t : TermExpr A 2 := .app (.bvar 1) (.app (.app (.bvar 0) (.bvar 0)) (.bvar 1))
  have h := t.foldl_bracketAbstract_eq_eval ![t.bracketAbstract, f]
  simpa [Fin.foldl_succ_last, turingComb_def, t] using h

/-- An applicative structure `[Mul A]` is combinatorily complete if every $n$-variable applicative
polynomial `t : TermExpr A n` is represented via sequential left application by some element
$f \in A$. -/
class IsCombinatorilyComplete (A : Type*) [Mul A] : Prop where
  /-- Existence of a representing element $f \in A$ for every $n$-variable applicative polynomial
  over $A$. -/
  exists_representing :
    ∀ (n : ℕ) (t : TermExpr A n), ∃ f : A,
      ∀ v : Fin n → A, Fin.foldl n (fun acc i ↦ acc * v i) f = t.eval v

/-- Unfolding equivalence for `IsCombinatorilyComplete`. -/
@[simp, grind =]
lemma isCombinatorilyComplete_iff (A : Type*) [Mul A] :
    IsCombinatorilyComplete A ↔
      ∀ (n : ℕ) (t : TermExpr A n), ∃ f : A,
        ∀ v : Fin n → A, Fin.foldl n (fun acc i ↦ acc * v i) f = t.eval v :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every total combinatory algebra is combinatorily complete via `TermExpr.bracketAbstract`. -/
instance instIsCombinatorilyComplete {A : Type*} [CombinatoryAlgebra A] :
    IsCombinatorilyComplete A where
  exists_representing _ t := ⟨t.bracketAbstract, t.foldl_bracketAbstract_eq_eval⟩

/-- Constructs a `CombinatoryAlgebra` structure on a combinatorily complete magma `[Mul A]` via
classical choice of $K$ and $S$ combinators representing $x_0$ and
$(x_0 \cdot x_2) \cdot (x_1 \cdot x_2)$. -/
@[instance_reducible]
noncomputable def IsCombinatorilyComplete.toCombinatoryAlgebra (A : Type*) [Mul A]
    [IsCombinatorilyComplete A] : CombinatoryAlgebra A where
  kComb := (IsCombinatorilyComplete.exists_representing 2 (.bvar 0 : TermExpr A 2)).choose
  sComb := (IsCombinatorilyComplete.exists_representing 3
    (.app (.app (.bvar 0) (.bvar 2)) (.app (.bvar 1) (.bvar 2)) : TermExpr A 3)).choose
  mul_kComb x y := by
    have hk := (IsCombinatorilyComplete.exists_representing 2
      (.bvar 0 : TermExpr A 2)).choose_spec ![x, y]
    simpa [Fin.foldl_succ_last] using hk
  mul_sComb x y z := by
    have hs := (IsCombinatorilyComplete.exists_representing 3
      (.app (.app (.bvar 0) (.bvar 2)) (.app (.bvar 1) (.bvar 2)) : TermExpr A 3)).choose_spec
      ![x, y, z]
    simpa [Fin.foldl_succ_last] using hs

/-- Schönfinkel's theorem: a binary applicative structure `[Mul A]` is combinatorily complete if
and only if it admits elements $K, S \in A$ satisfying $(K \cdot x) \cdot y = x$ and
$((S \cdot x) \cdot y) \cdot z = (x \cdot z) \cdot (y \cdot z)$ for all $x, y, z \in A$. -/
theorem isCombinatorilyComplete_iff_exists_combinators (A : Type*) [Mul A] :
    IsCombinatorilyComplete A ↔
      ∃ k s : A, (∀ x y : A, k * x * y = x) ∧
        (∀ x y z : A, s * x * y * z = x * z * (y * z)) := by
  constructor
  · intro _
    let inst := IsCombinatorilyComplete.toCombinatoryAlgebra A
    exact ⟨inst.kComb, inst.sComb, inst.mul_kComb, inst.mul_sComb⟩
  · rintro ⟨k, s, hk, hs⟩
    let inst : CombinatoryAlgebra A :=
      { kComb := k, sComb := s, mul_kComb := hk, mul_sComb := hs }
    exact @instIsCombinatorilyComplete A inst

/-- Ordinary multiplication on $\mathbb{N}$ is not combinatorily complete. -/
theorem not_isCombinatorilyComplete_nat : ¬ IsCombinatorilyComplete ℕ := by
  rw [isCombinatorilyComplete_iff_exists_combinators]
  rintro ⟨k, _, hk, _⟩
  have h := hk 1 0
  omega

end CombinatoryAlgebra

end PolynomialsAndCompleteness

section EngelerGraphModel

universe u

/-- Inductive tree basis for Engeler's power-set graph model of a total combinatory algebra over an
atom type $\alpha$, generated by ground atoms `EngelerBasis.atom` and finite-premise formal arrows
`EngelerBasis.arrow`. -/
inductive EngelerBasis (α : Type u) : Type u
  /-- Ground atom labeled by an element of $\alpha$. -/
  | atom : α → EngelerBasis α
  /-- Formal arrow $(u \mapsto b)$ from a finite list of premises $u$ to conclusion $b$. -/
  | arrow : List (EngelerBasis α) → EngelerBasis α → EngelerBasis α
  deriving Repr

namespace EngelerBasis

/-- Canonical default element `atom default` of `EngelerBasis α` when `α` is inhabited. -/
instance instInhabited {α : Type*} [Inhabited α] : Inhabited (EngelerBasis α) :=
  ⟨.atom default⟩

/-- Nonemptiness of `EngelerBasis α` whenever the atom type `α` is nonempty. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (EngelerBasis α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨.atom a⟩

/-- Nontriviality of `EngelerBasis α` whenever the atom type `α` is nonempty, witnessed by
`atom a ≠ arrow [] (atom a)`. -/
instance instNontrivial {α : Type*} [Nonempty α] : Nontrivial (EngelerBasis α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨.atom a, .arrow [] (.atom a), fun h ↦ by cases h⟩⟩

/-- Graph-model application $X \cdot Y$ of two subsets
$X, Y \subseteq \mathrm{EngelerBasis}\,\alpha$: $b \in X \cdot Y$ if and only if there exists a
finite list $u$ of elements of $Y$ such that $\mathrm{arrow}\;u\;b \in X$. -/
def appSet {α : Type*} (X Y : Set (EngelerBasis α)) : Set (EngelerBasis α) :=
  {b : EngelerBasis α | ∃ u : List (EngelerBasis α), (∀ a ∈ u, a ∈ Y) ∧ arrow u b ∈ X}

/-- Definitional expansion of `appSet`. -/
lemma appSet_def {α : Type*} (X Y : Set (EngelerBasis α)) :
    appSet X Y =
      {b : EngelerBasis α | ∃ u : List (EngelerBasis α), (∀ a ∈ u, a ∈ Y) ∧ arrow u b ∈ X} :=
  rfl

/-- Membership characterization for Engeler's graph application `appSet`. -/
@[simp, grind =]
lemma mem_appSet_iff {α : Type*} {X Y : Set (EngelerBasis α)} {b : EngelerBasis α} :
    b ∈ appSet X Y ↔ ∃ u : List (EngelerBasis α), (∀ a ∈ u, a ∈ Y) ∧ arrow u b ∈ X :=
  Iff.rfl

/-- Monotonicity of Engeler's graph application `appSet` in both set arguments. -/
theorem appSet_mono {α : Type*} {X₁ X₂ Y₁ Y₂ : Set (EngelerBasis α)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) : appSet X₁ Y₁ ⊆ appSet X₂ Y₂ :=
  fun _ ⟨u, hu, hb⟩ ↦ ⟨u, fun a ha ↦ hY (hu a ha), hX hb⟩

/-- The graph-model constant combinator $K \subseteq \mathrm{EngelerBasis}\,\alpha$, consisting of
all formal arrows $\mathrm{arrow}\;[a]\;(\mathrm{arrow}\;[]\;a)$. -/
def kSet {α : Type*} : Set (EngelerBasis α) :=
  {z : EngelerBasis α | ∃ a : EngelerBasis α, z = arrow [a] (arrow [] a)}

/-- Definitional expansion of `kSet`. -/
lemma kSet_def {α : Type*} :
    (kSet : Set (EngelerBasis α)) =
      {z : EngelerBasis α | ∃ a : EngelerBasis α, z = arrow [a] (arrow [] a)} :=
  rfl

/-- Membership characterization for `kSet`. -/
@[simp, grind =]
lemma mem_kSet_iff {α : Type*} {z : EngelerBasis α} :
    z ∈ (kSet : Set (EngelerBasis α)) ↔ ∃ a : EngelerBasis α, z = arrow [a] (arrow [] a) :=
  Iff.rfl

/-- The graph-model substitution combinator $S \subseteq \mathrm{EngelerBasis}\,\alpha$, encoding
$((S \cdot X) \cdot Y) \cdot Z = (X \cdot Z) \cdot (Y \cdot Z)$ on finite premise lists. -/
def sSet {α : Type*} : Set (EngelerBasis α) :=
  {z : EngelerBasis α |
    ∃ (u : List (EngelerBasis α))
      (L : List (List (EngelerBasis α) × EngelerBasis α))
      (c : EngelerBasis α),
      z = arrow [arrow u (arrow (L.map Prod.snd) c)]
        (arrow (L.map (fun p ↦ arrow p.1 p.2))
          (arrow (u ++ (L.map Prod.fst).flatten) c))}

/-- Definitional expansion of `sSet`. -/
lemma sSet_def {α : Type*} :
    (sSet : Set (EngelerBasis α)) =
      {z : EngelerBasis α |
        ∃ (u : List (EngelerBasis α))
          (L : List (List (EngelerBasis α) × EngelerBasis α))
          (c : EngelerBasis α),
          z = arrow [arrow u (arrow (L.map Prod.snd) c)]
            (arrow (L.map (fun p ↦ arrow p.1 p.2))
              (arrow (u ++ (L.map Prod.fst).flatten) c))} :=
  rfl

/-- Membership characterization for `sSet`. -/
@[simp, grind =]
lemma mem_sSet_iff {α : Type*} {z : EngelerBasis α} :
    z ∈ (sSet : Set (EngelerBasis α)) ↔
      ∃ (u : List (EngelerBasis α))
        (L : List (List (EngelerBasis α) × EngelerBasis α))
        (c : EngelerBasis α),
        z = arrow [arrow u (arrow (L.map Prod.snd) c)]
          (arrow (L.map (fun p ↦ arrow p.1 p.2))
            (arrow (u ++ (L.map Prod.fst).flatten) c)) :=
  Iff.rfl

/-- Finite-list Skolemization equivalence over `EngelerBasis α`: every $b \in v$ admits a
witnessing list $w$ satisfying $P\;w\;b$ if and only if $v = L.\mathrm{map}\;\mathrm{Prod.snd}$ for
a finite list of pairs $L$ all of whose entries satisfy $P$. -/
lemma exists_list_pairs {α : Type*} {P : List (EngelerBasis α) → EngelerBasis α → Prop} :
    ∀ v : List (EngelerBasis α), (∀ b ∈ v, ∃ w, P w b) ↔
      ∃ L : List (List (EngelerBasis α) × EngelerBasis α),
        v = L.map Prod.snd ∧ ∀ p ∈ L, P p.1 p.2
  | [] => ⟨fun _ ↦ ⟨[], rfl, fun _ hp ↦ nomatch hp⟩, fun _ _ hb ↦ nomatch hb⟩
  | b :: v => by
    rw [List.forall_mem_cons, exists_list_pairs v]
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨L, rfl, hL⟩⟩
      exact ⟨(w, b) :: L, rfl, List.forall_mem_cons.mpr ⟨hw, hL⟩⟩
    · rintro ⟨L, hcons, hL⟩
      cases L with
      | nil => cases hcons
      | cons p L' =>
        simp only [List.map_cons, List.cons.injEq] at hcons
        rcases hcons with ⟨rfl, rfl⟩
        rw [List.forall_mem_cons] at hL
        exact ⟨⟨p.1, hL.1⟩, ⟨L', rfl, hL.2⟩⟩

/-- Reduction law $(K \cdot X) \cdot Y = X$ for Engeler's graph application `appSet`. -/
@[simp, grind =]
theorem appSet_kSet {α : Type*} (X Y : Set (EngelerBasis α)) :
    appSet (appSet kSet X) Y = X := by
  ext b
  simp only [mem_appSet_iff, mem_kSet_iff, arrow.injEq]
  exact ⟨fun ⟨_, _, _, hu, _, ⟨rfl, rfl, rfl⟩⟩ ↦ hu b (List.mem_singleton_self b),
    fun hb ↦ ⟨[], (fun _ h ↦ nomatch h), [b], (fun _ hx ↦ List.mem_singleton.mp hx ▸ hb),
      b, rfl, rfl, rfl⟩⟩

/-- Reduction law $((S \cdot X) \cdot Y) \cdot Z = (X \cdot Z) \cdot (Y \cdot Z)$ for Engeler's
graph application `appSet`. -/
@[simp, grind =]
theorem appSet_sSet {α : Type*} (X Y Z : Set (EngelerBasis α)) :
    appSet (appSet (appSet sSet X) Y) Z = appSet (appSet X Z) (appSet Y Z) := by
  ext c
  simp only [mem_appSet_iff, mem_sSet_iff, arrow.injEq]
  constructor
  · rintro ⟨u₃, hu₃, u₂, hu₂, u₁, hu₁, u, L, c', ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    refine ⟨L.map Prod.snd, (exists_list_pairs _).mpr ⟨L, rfl, fun p hp ↦ ⟨fun z hz ↦ ?_,
      hu₂ (arrow p.1 p.2) (List.mem_map_of_mem hp)⟩⟩,
      u, fun z hz ↦ hu₃ z (List.mem_append_left _ hz), hu₁ _ (List.mem_singleton_self _)⟩
    exact hu₃ z (List.mem_append_right _ (List.mem_flatten.mpr ⟨p.1, List.mem_map_of_mem hp, hz⟩))
  · rintro ⟨v, hv, u, hu, hX⟩
    rcases (exists_list_pairs v).mp hv with ⟨L, rfl, hL⟩
    refine ⟨u ++ (L.map Prod.fst).flatten, ?_, L.map (fun p ↦ arrow p.1 p.2), ?_,
      [arrow u (arrow (L.map Prod.snd) c)], ?_, u, L, c, rfl, rfl, rfl, rfl⟩
    · intro z hz
      rw [List.mem_append, List.mem_flatten] at hz
      rcases hz with hzu | ⟨l, hl, hzl⟩
      · exact hu z hzu
      · rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
        exact (hL p hp).1 z hzl
    · intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact (hL p hp).2
    · intro x hx
      simp only [List.mem_singleton] at hx
      rwa [hx]

/-- Binary graph-model application on `Set (EngelerBasis α)` (scoped to `EngelerBasis`). -/
scoped instance instMulSet {α : Type*} : Mul (Set (EngelerBasis α)) where
  mul := appSet

/-- Definitional expansion of `*` on `Set (EngelerBasis α)` as `appSet`. -/
lemma mul_set_def {α : Type*} (X Y : Set (EngelerBasis α)) : X * Y = appSet X Y := rfl

/-- Engeler's power-set graph model equips `Set (EngelerBasis α)` with a total combinatory algebra
structure for any atom type `α` (scoped to `EngelerBasis`). -/
scoped instance instCombinatoryAlgebraSet {α : Type*} :
    CombinatoryAlgebra (Set (EngelerBasis α)) where
  kComb := kSet
  sComb := sSet
  mul_kComb := appSet_kSet
  mul_sComb := appSet_sSet

/-- Over any nonempty atom type `α`, the combinator subsets `kSet` and `sSet` in Engeler's graph
model are distinct. -/
theorem kSet_ne_sSet {α : Type*} [Nonempty α] : (kSet : Set (EngelerBasis α)) ≠ sSet :=
  CombinatoryAlgebra.kComb_ne_sComb (A := Set (EngelerBasis α))

end EngelerBasis

namespace CombinatoryAlgebra

open scoped EngelerBasis in
/-- Positive non-vacuity witness: there exists a nontrivial magma (`Set (EngelerBasis ℕ)`) that is
combinatorily complete. -/
theorem exists_isCombinatorilyComplete :
    ∃ (A : Type) (inst : Mul A), Nontrivial A ∧ @IsCombinatorilyComplete A inst :=
  ⟨Set (EngelerBasis ℕ), inferInstance, inferInstance, inferInstance⟩

/-- Negative non-tautology witness: there exists a nontrivial magma (`ℕ`) that is not combinatorily
complete. -/
theorem exists_not_isCombinatorilyComplete :
    ∃ (A : Type) (inst : Mul A), Nontrivial A ∧ ¬ @IsCombinatorilyComplete A inst :=
  ⟨ℕ, inferInstance, inferInstance, not_isCombinatorilyComplete_nat⟩

end CombinatoryAlgebra

end EngelerGraphModel
