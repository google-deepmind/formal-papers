/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Curry's $B, C, K, W$ Combinatory Algebras, Syntactic Reduction, and Completeness

This module develops Curry's $\{B, C, K, W\}$ basis for total combinatory logic on top of
`CombinatoryAlgebra` and `Relation`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **The `BCKWAlgebra` typeclass and derived $I, S$ combinators**:
   axiomatization of $B, C, K, W$ satisfying $B \cdot f \cdot g \cdot x = f \cdot (g \cdot x)$,
   $C \cdot f \cdot x \cdot y = f \cdot y \cdot x$, $K \cdot x \cdot y = x$, and
   $W \cdot f \cdot x = f \cdot x \cdot x$, explicit construction of $I = C \cdot K \cdot K$ and
   $S = B \cdot (B \cdot (B \cdot W) \cdot C) \cdot (B \cdot B)$, bidirectional bridges to
   `CombinatoryAlgebra`, and Curry's completeness equivalence
   `CombinatoryAlgebra.isCombinatorilyComplete_iff_exists_bckw`.
2. **Self-application variant (`BCKWAlgebra.ofSelfApp`)**:
   construction of $W = B \cdot (C \cdot B \cdot (C \cdot C)) \cdot (B \cdot W' \cdot (C \cdot I))$
   and a full `BCKWAlgebra` from $\{B, C, K, W'\}$ where $W' \cdot f \cdot x = f \cdot (x \cdot x)$.
3. **Syntactic $B, C, K, W$ terms and reduction (`BCKWTerm`, `BCKWTerm.Step`, `BCKWTerm.Reduces`)**:
   closed $B, C, K, W$ applicative terms, single-step and reflexive-transitive reduction,
   soundness under `BCKWTerm.eval`, normal-form checks, and Church boolean combinators.
4. **Nontriviality and sharpness**:
   witnesses showing `Set (EngelerBasis α)` carries a nontrivial `BCKWAlgebra` with $K \ne S$ for
   nonempty `α`, whereas $(\mathbb{N}, \cdot)$ under ordinary multiplication does not.

## Main definitions

- `BCKWAlgebra`: typeclass equipping a binary applicative carrier `[Mul A]` with combinators
  $B, C, K, W$.
- `BCKWAlgebra.iComb`, `BCKWAlgebra.sComb`: derived identity and substitution combinators.
- `BCKWAlgebra.toCombinatoryAlgebra`, `BCKWAlgebra.ofCombinatoryAlgebra`: explicit conversions
  between `BCKWAlgebra` and `CombinatoryAlgebra`.
- `BCKWAlgebra.selfAppToWComb`, `BCKWAlgebra.ofSelfApp`: construction of $W$ and `BCKWAlgebra`
  from $\{B, C, K, W'\}$ with $W' \cdot f \cdot x = f \cdot (x \cdot x)$.
- `BCKWTerm`, `BCKWTerm.eval`, `BCKWTerm.Step`, `BCKWTerm.Reduces`: closed $\{B, C, K, W\}$
  terms, denotational evaluation, weak one-step contraction, and reflexive-transitive reduction.
- `BCKWTerm.iTerm`, `BCKWTerm.trueTerm`, `BCKWTerm.falseTerm`, `BCKWTerm.ifThenElseTerm`:
  derived syntactic identity and Church boolean combinators.

## Main results

- `BCKWAlgebra.bComb_mul`, `BCKWAlgebra.cComb_mul`, `BCKWAlgebra.kComb_mul`,
  `BCKWAlgebra.wComb_mul`, `BCKWAlgebra.iComb_mul`, `BCKWAlgebra.sComb_mul`,
  `BCKWAlgebra.kComb_ne_sComb`: reduction laws for $B, C, K, W, I, S$ and nontrivial separation
  $K \ne S$.
- `BCKWAlgebra.ofSelfApp_wComb_mul`, `CombinatoryAlgebra.isCombinatorilyComplete_iff_exists_bckw`:
  self-application recovery of $W$ and Curry's combinatory completeness equivalence.
- `BCKWTerm.eval_eq_of_step`, `BCKWTerm.eval_eq_of_reduces`, `BCKWTerm.reduces_iTerm`,
  `BCKWTerm.reduces_true`, `BCKWTerm.reduces_false`, `BCKWTerm.reduces_ifThenElse_true`,
  `BCKWTerm.reduces_ifThenElse_false`, `BCKWTerm.isNormalForm_k`, `BCKWTerm.not_reduces_k_b`:
  semantic soundness, Church boolean reductions, and normal-form non-reducibility.
- `BCKWAlgebra.exists_nontrivial_bckwAlgebra`, `BCKWAlgebra.not_exists_bckw_nat`: positive
  witness via `EngelerBasis` and negative witness on $(\mathbb{N}, \cdot)$.

## References

- H. B. Curry and R. Feys, *Combinatory Logic, Vol. I*, Studies in Logic and the Foundations of
  Mathematics, North-Holland Publishing Co., Amsterdam, 1958, Ch. 5 (§§5A–5B).
- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics 103, North-Holland Publishing Co., Amsterdam, 1984,
  Ch. 7 (§7.1) and Ch. 18 (§18.1), ISBN 0-444-87508-5.
- J. R. Hindley and J. P. Seldin, *Lambda-Calculus and Combinators: An Introduction*, Cambridge
  University Press, Cambridge, 2008, Ch. 2 and Ch. 4, ISBN 978-0-521-89885-0.
- E. Engeler, *Algebras and combinators*, Algebra Universalis 13 (1981), 389–392.
* Marius Buliga, *Chemical concrete machine*, arXiv:1309.6914 (2013) (source licensed under CC
  BY 3.0).

## Tags

combinatory logic, BCKW algebra, combinatory completeness, weak reduction, Church booleans
-/

public section

section BCKWClass

/-- A Curry $\{B, C, K, W\}$ combinatory algebra on a carrier type $A$ equips $A$ with binary
application (`*` via `Mul A`) and primitive combinators $B, C, K, W \in A$ satisfying
$B \cdot f \cdot g \cdot x = f \cdot (g \cdot x)$, $C \cdot f \cdot x \cdot y = f \cdot y \cdot x$,
$K \cdot x \cdot y = x$, and $W \cdot f \cdot x = f \cdot x \cdot x$. -/
class BCKWAlgebra (A : Type*) extends Mul A where
  /-- The composition combinator $B \in A$. -/
  bComb : A
  /-- The argument-flipping combinator $C \in A$. -/
  cComb : A
  /-- The constant combinator $K \in A$. -/
  kComb : A
  /-- The argument-duplicating combinator $W \in A$. -/
  wComb : A
  /-- Reduction law $((B \cdot f) \cdot g) \cdot x = f \cdot (g \cdot x)$. -/
  mul_bComb : ∀ f g x : A, bComb * f * g * x = f * (g * x)
  /-- Reduction law $((C \cdot f) \cdot x) \cdot y = (f \cdot y) \cdot x$. -/
  mul_cComb : ∀ f x y : A, cComb * f * x * y = f * y * x
  /-- Reduction law $(K \cdot x) \cdot y = x$. -/
  mul_kComb : ∀ x y : A, kComb * x * y = x
  /-- Reduction law $(W \cdot f) \cdot x = (f \cdot x) \cdot x$. -/
  mul_wComb : ∀ f x : A, wComb * f * x = f * x * x

namespace BCKWAlgebra

section LawsAndDerived

variable {A : Type*} [BCKWAlgebra A]

/-- Reduction law $((B \cdot f) \cdot g) \cdot x = f \cdot (g \cdot x)$ in $A$. -/
@[simp, grind =]
lemma bComb_mul (f g x : A) : (bComb : A) * f * g * x = f * (g * x) :=
  mul_bComb f g x

/-- Reduction law $((C \cdot f) \cdot x) \cdot y = (f \cdot y) \cdot x$ in $A$. -/
@[simp, grind =]
lemma cComb_mul (f x y : A) : (cComb : A) * f * x * y = f * y * x :=
  mul_cComb f x y

/-- Reduction law $(K \cdot x) \cdot y = x$ in $A$. -/
@[simp, grind =]
lemma kComb_mul (x y : A) : (kComb : A) * x * y = x :=
  mul_kComb x y

/-- Reduction law $(W \cdot f) \cdot x = (f \cdot x) \cdot x$ in $A$. -/
@[simp, grind =]
lemma wComb_mul (f x : A) : (wComb : A) * f * x = f * x * x :=
  mul_wComb f x

/-- The derived identity combinator $I = (C \cdot K) \cdot K \in A$. -/
@[expose] def iComb : A :=
  cComb * kComb * kComb

/-- Definitional expansion of `BCKWAlgebra.iComb`. -/
lemma iComb_def : (iComb : A) = cComb * kComb * kComb := rfl

/-- In any `BCKWAlgebra`, $I \cdot x = x$ for every $x \in A$. -/
@[simp, grind =]
theorem iComb_mul (x : A) : (iComb : A) * x = x := by
  rw [iComb_def, cComb_mul, kComb_mul]

/-- The derived substitution combinator
$S = (B \cdot ((B \cdot (B \cdot W)) \cdot C)) \cdot (B \cdot B) \in A$. -/
@[expose] def sComb : A :=
  bComb * (bComb * (bComb * wComb) * cComb) * (bComb * bComb)

/-- Definitional expansion of `BCKWAlgebra.sComb`. -/
lemma sComb_def :
    (sComb : A) = bComb * (bComb * (bComb * wComb) * cComb) * (bComb * bComb) := rfl

/-- In any `BCKWAlgebra`, $((S \cdot x) \cdot y) \cdot z = (x \cdot z) \cdot (y \cdot z)$. -/
@[simp, grind =]
theorem sComb_mul (x y z : A) : (sComb : A) * x * y * z = x * z * (y * z) := by
  rw [sComb_def, bComb_mul, bComb_mul, bComb_mul, wComb_mul, cComb_mul, bComb_mul, bComb_mul]

/-- In any nontrivial `BCKWAlgebra`, `kComb` and `sComb` are distinct. -/
theorem kComb_ne_sComb [Nontrivial A] : (kComb : A) ≠ sComb := by
  let inst : CombinatoryAlgebra A :=
    { kComb := BCKWAlgebra.kComb
      sComb := BCKWAlgebra.sComb
      mul_kComb := BCKWAlgebra.kComb_mul
      mul_sComb := BCKWAlgebra.sComb_mul }
  exact @CombinatoryAlgebra.kComb_ne_sComb A inst ‹Nontrivial A›

end LawsAndDerived

/-- Every `BCKWAlgebra` induces a `CombinatoryAlgebra` structure on the same carrier and
multiplication. (Kept as a `def` rather than a global instance to avoid instance diamonds.) -/
@[expose, instance_reducible]
def toCombinatoryAlgebra (A : Type*) [BCKWAlgebra A] : CombinatoryAlgebra A where
  kComb := BCKWAlgebra.kComb
  sComb := BCKWAlgebra.sComb
  mul_kComb := BCKWAlgebra.kComb_mul
  mul_sComb := BCKWAlgebra.sComb_mul

/-- Every `CombinatoryAlgebra` induces a `BCKWAlgebra` structure on the same carrier and
multiplication via `CombinatoryAlgebra.bComb`, `cComb`, `kComb`, and `wComb`. -/
@[expose, instance_reducible]
def ofCombinatoryAlgebra (A : Type*) [CombinatoryAlgebra A] : BCKWAlgebra A where
  bComb := CombinatoryAlgebra.bComb
  cComb := CombinatoryAlgebra.cComb
  kComb := CombinatoryAlgebra.kComb
  wComb := CombinatoryAlgebra.wComb
  mul_bComb := CombinatoryAlgebra.bComb_mul
  mul_cComb := CombinatoryAlgebra.cComb_mul
  mul_kComb := CombinatoryAlgebra.kComb_mul_mul
  mul_wComb := CombinatoryAlgebra.wComb_mul

section SelfAppVariant

variable {A : Type*} [Mul A]

/-- Derived Curry duplicator $W = B \cdot (C \cdot B \cdot (C \cdot C)) \cdot
(B \cdot W' \cdot (C \cdot (C \cdot K \cdot K)))$ from $\{B, C, K, W'\}$ where
$W' \cdot f \cdot x = f \cdot (x \cdot x)$. -/
@[expose] def selfAppToWComb (b c k w' : A) : A :=
  b * (c * b * (c * c)) * (b * w' * (c * (c * k * k)))

/-- Definitional expansion of `BCKWAlgebra.selfAppToWComb`. -/
lemma selfAppToWComb_def (b c k w' : A) :
    selfAppToWComb b c k w' = b * (c * b * (c * c)) * (b * w' * (c * (c * k * k))) := rfl

/-- Reduction law for `selfAppToWComb`: if $B, C, K, W'$ satisfy the $B, C, K$ axioms and
$W' \cdot f \cdot x = f \cdot (x \cdot x)$, then `selfAppToWComb b c k w'` satisfies
$W \cdot f \cdot x = (f \cdot x) \cdot x$. -/
theorem ofSelfApp_wComb_mul {b c k w' : A}
    (hb : ∀ f g x : A, b * f * g * x = f * (g * x))
    (hc : ∀ f x y : A, c * f * x * y = f * y * x)
    (hk : ∀ x y : A, k * x * y = x)
    (hw' : ∀ f x : A, w' * f * x = f * (x * x))
    (f x : A) : selfAppToWComb b c k w' * f * x = f * x * x := by
  rw [selfAppToWComb_def, hb, hb, hc, hb, hw', hc, hc, hk, hc, hc, hc, hc]

/-- Constructs a full `BCKWAlgebra` from combinators $B, C, K$ and a self-application combinator
$W'$ satisfying $W' \cdot f \cdot x = f \cdot (x \cdot x)$. -/
@[expose, instance_reducible]
def ofSelfApp (b c k w' : A)
    (hb : ∀ f g x : A, b * f * g * x = f * (g * x))
    (hc : ∀ f x y : A, c * f * x * y = f * y * x)
    (hk : ∀ x y : A, k * x * y = x)
    (hw' : ∀ f x : A, w' * f * x = f * (x * x)) : BCKWAlgebra A where
  bComb := b
  cComb := c
  kComb := k
  wComb := selfAppToWComb b c k w'
  mul_bComb := hb
  mul_cComb := hc
  mul_kComb := hk
  mul_wComb := ofSelfApp_wComb_mul hb hc hk hw'

end SelfAppVariant

end BCKWAlgebra

namespace CombinatoryAlgebra

/-- Curry's combinatory completeness equivalence: a binary applicative structure `[Mul A]` is
combinatorily complete if and only if it admits combinators $B, C, K, W \in A$ satisfying the
$B, C, K, W$ reduction laws. -/
theorem isCombinatorilyComplete_iff_exists_bckw (A : Type*) [Mul A] :
    IsCombinatorilyComplete A ↔
      ∃ b c k w : A,
        (∀ f g x : A, b * f * g * x = f * (g * x)) ∧
        (∀ f x y : A, c * f * x * y = f * y * x) ∧
        (∀ x y : A, k * x * y = x) ∧
        (∀ f x : A, w * f * x = f * x * x) := by
  rw [isCombinatorilyComplete_iff_exists_combinators]
  constructor
  · rintro ⟨k, s, hk, hs⟩
    let binst : BCKWAlgebra A :=
      @BCKWAlgebra.ofCombinatoryAlgebra A ⟨k, s, hk, hs⟩
    exact ⟨binst.bComb, binst.cComb, binst.kComb, binst.wComb,
      binst.mul_bComb, binst.mul_cComb, binst.mul_kComb, binst.mul_wComb⟩
  · rintro ⟨b, c, k, w, hb, hc, hk, hw⟩
    let inst : CombinatoryAlgebra A :=
      @BCKWAlgebra.toCombinatoryAlgebra A ⟨b, c, k, w, hb, hc, hk, hw⟩
    exact ⟨inst.kComb, inst.sComb, inst.mul_kComb, inst.mul_sComb⟩

end CombinatoryAlgebra

end BCKWClass

section SyntacticBCKW

/-- Closed terms of Curry's $B, C, K, W$ combinatory logic, generated by primitive combinators
`b`, `c`, `k`, `w` and formal binary application `app`. -/
inductive BCKWTerm : Type
  /-- Primitive composition combinator $B$. -/
  | b : BCKWTerm
  /-- Primitive argument-flipping combinator $C$. -/
  | c : BCKWTerm
  /-- Primitive constant combinator $K$. -/
  | k : BCKWTerm
  /-- Primitive argument-duplicating combinator $W$. -/
  | w : BCKWTerm
  /-- Formal binary application $t_1\, t_2$. -/
  | app : BCKWTerm → BCKWTerm → BCKWTerm
  deriving DecidableEq, Repr

namespace BCKWTerm

/-- Denotational evaluation of a closed $B, C, K, W$ term into any `BCKWAlgebra A`. -/
@[expose] def eval {A : Type*} [BCKWAlgebra A] : BCKWTerm → A
  | .b => BCKWAlgebra.bComb
  | .c => BCKWAlgebra.cComb
  | .k => BCKWAlgebra.kComb
  | .w => BCKWAlgebra.wComb
  | .app t₁ t₂ => t₁.eval * t₂.eval

/-- Evaluation of `BCKWTerm.b` is `BCKWAlgebra.bComb`. -/
@[simp, grind =]
lemma eval_b {A : Type*} [BCKWAlgebra A] : (BCKWTerm.b).eval = (BCKWAlgebra.bComb : A) := rfl

/-- Evaluation of `BCKWTerm.c` is `BCKWAlgebra.cComb`. -/
@[simp, grind =]
lemma eval_c {A : Type*} [BCKWAlgebra A] : (BCKWTerm.c).eval = (BCKWAlgebra.cComb : A) := rfl

/-- Evaluation of `BCKWTerm.k` is `BCKWAlgebra.kComb`. -/
@[simp, grind =]
lemma eval_k {A : Type*} [BCKWAlgebra A] : (BCKWTerm.k).eval = (BCKWAlgebra.kComb : A) := rfl

/-- Evaluation of `BCKWTerm.w` is `BCKWAlgebra.wComb`. -/
@[simp, grind =]
lemma eval_w {A : Type*} [BCKWAlgebra A] : (BCKWTerm.w).eval = (BCKWAlgebra.wComb : A) := rfl

/-- Evaluation of `BCKWTerm.app t₁ t₂` is `t₁.eval * t₂.eval`. -/
@[simp, grind =]
lemma eval_app {A : Type*} [BCKWAlgebra A] (t₁ t₂ : BCKWTerm) :
    (BCKWTerm.app t₁ t₂).eval = (t₁.eval : A) * t₂.eval := rfl

/-- Derived identity term $I = (C \cdot K) \cdot K$. -/
@[expose] def iTerm : BCKWTerm :=
  .app (.app .c .k) .k

/-- Definitional expansion of `BCKWTerm.iTerm`. -/
lemma iTerm_def : iTerm = .app (.app .c .k) .k := rfl

/-- Evaluation of `iTerm` equals `BCKWAlgebra.iComb`. -/
@[simp, grind =]
lemma eval_iTerm {A : Type*} [BCKWAlgebra A] :
    iTerm.eval = (BCKWAlgebra.iComb : A) := rfl

/-- Derived Church boolean `trueTerm = K`. -/
@[expose] def trueTerm : BCKWTerm :=
  .k

/-- Definitional expansion of `BCKWTerm.trueTerm`. -/
lemma trueTerm_def : trueTerm = .k := rfl

/-- Derived Church boolean `falseTerm = K · I`. -/
@[expose] def falseTerm : BCKWTerm :=
  .app .k iTerm

/-- Definitional expansion of `BCKWTerm.falseTerm`. -/
lemma falseTerm_def : falseTerm = .app .k iTerm := rfl

/-- Derived Church conditional `ifThenElseTerm = I`. -/
@[expose] def ifThenElseTerm : BCKWTerm :=
  iTerm

/-- Definitional expansion of `BCKWTerm.ifThenElseTerm`. -/
lemma ifThenElseTerm_def : ifThenElseTerm = iTerm := rfl

/-- Single-step weak reduction relation on closed $B, C, K, W$ terms, closing the four primitive
combinator contractions under left and right application contexts. -/
inductive Step : BCKWTerm → BCKWTerm → Prop
  /-- Composition contraction $B\, f\, g\, x \to f\, (g\, x)$. -/
  | betaB (f g x : BCKWTerm) :
      Step (.app (.app (.app .b f) g) x) (.app f (.app g x))
  /-- Flip contraction $C\, f\, x\, y \to f\, y\, x$. -/
  | betaC (f x y : BCKWTerm) :
      Step (.app (.app (.app .c f) x) y) (.app (.app f y) x)
  /-- Constant contraction $K\, x\, y \to x$. -/
  | betaK (x y : BCKWTerm) :
      Step (.app (.app .k x) y) x
  /-- Duplication contraction $W\, f\, x \to f\, x\, x$. -/
  | betaW (f x : BCKWTerm) :
      Step (.app (.app .w f) x) (.app (.app f x) x)
  /-- Left application congruence. -/
  | appLeft {t₁ t₁' : BCKWTerm} (t₂ : BCKWTerm) (h : Step t₁ t₁') :
      Step (.app t₁ t₂) (.app t₁' t₂)
  /-- Right application congruence. -/
  | appRight (t₁ : BCKWTerm) {t₂ t₂' : BCKWTerm} (h : Step t₂ t₂') :
      Step (.app t₁ t₂) (.app t₁ t₂')

/-- Multi-step reduction relation `Relation.ReflTransGen BCKWTerm.Step` on `BCKWTerm`. -/
@[expose] def Reduces : BCKWTerm → BCKWTerm → Prop :=
  Relation.ReflTransGen Step

/-- Definitional expansion of `BCKWTerm.Reduces`. -/
lemma reduces_def : Reduces = Relation.ReflTransGen Step := rfl

/-- Characterization of `BCKWTerm.Reduces` via `Relation.ReflTransGen BCKWTerm.Step`. -/
@[simp, grind =]
lemma reduces_iff {t₁ t₂ : BCKWTerm} :
    Reduces t₁ t₂ ↔ Relation.ReflTransGen Step t₁ t₂ := Iff.rfl

/-- Reflexivity of `BCKWTerm.Reduces`. -/
theorem reduces_refl (t : BCKWTerm) : Reduces t t :=
  Relation.ReflTransGen.refl

/-- Transitivity of `BCKWTerm.Reduces`. -/
theorem reduces_trans {t₁ t₂ t₃ : BCKWTerm}
    (h₁ : Reduces t₁ t₂) (h₂ : Reduces t₂ t₃) : Reduces t₁ t₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Single-step inclusion into `BCKWTerm.Reduces`. -/
theorem reduces_of_step {t₁ t₂ : BCKWTerm} (h : Step t₁ t₂) : Reduces t₁ t₂ :=
  Relation.ReflTransGen.single h

/-- Left application congruence for multi-step `BCKWTerm.Reduces`. -/
theorem reduces_appLeft {t₁ t₁' : BCKWTerm} (t₂ : BCKWTerm) (h : Reduces t₁ t₁') :
    Reduces (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | refl => exact reduces_refl _
  | tail _ hstep ih => exact reduces_trans ih (reduces_of_step (Step.appLeft t₂ hstep))

/-- Right application congruence for multi-step `BCKWTerm.Reduces`. -/
theorem reduces_appRight (t₁ : BCKWTerm) {t₂ t₂' : BCKWTerm} (h : Reduces t₂ t₂') :
    Reduces (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | refl => exact reduces_refl _
  | tail _ hstep ih => exact reduces_trans ih (reduces_of_step (Step.appRight t₁ hstep))

/-- Soundness of single-step `BCKWTerm.Step` with respect to evaluation in any `BCKWAlgebra`. -/
theorem eval_eq_of_step {A : Type*} [BCKWAlgebra A] {t₁ t₂ : BCKWTerm}
    (h : Step t₁ t₂) : (t₁.eval : A) = t₂.eval := by
  induction h with
  | betaB f g x => exact BCKWAlgebra.bComb_mul _ _ _
  | betaC f x y => exact BCKWAlgebra.cComb_mul _ _ _
  | betaK x y => exact BCKWAlgebra.kComb_mul _ _
  | betaW f x => exact BCKWAlgebra.wComb_mul _ _
  | appLeft _ _ ih => simp only [eval_app, ih]
  | appRight _ _ ih => simp only [eval_app, ih]

/-- Soundness of multi-step `BCKWTerm.Reduces` with respect to evaluation in any `BCKWAlgebra`. -/
theorem eval_eq_of_reduces {A : Type*} [BCKWAlgebra A] {t₁ t₂ : BCKWTerm}
    (h : Reduces t₁ t₂) : (t₁.eval : A) = t₂.eval := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (eval_eq_of_step hstep)

/-- Contraction of the derived identity term: `iTerm x ↠ x`. -/
theorem reduces_iTerm (x : BCKWTerm) : Reduces (.app iTerm x) x :=
  reduces_trans (reduces_of_step (Step.betaC .k .k x)) (reduces_of_step (Step.betaK x .k))

/-- Church true selection: `trueTerm x y ↠ x`. -/
theorem reduces_true (x y : BCKWTerm) :
    Reduces (.app (.app trueTerm x) y) x :=
  reduces_of_step (Step.betaK x y)

/-- Church false selection: `falseTerm x y ↠ y`. -/
theorem reduces_false (x y : BCKWTerm) :
    Reduces (.app (.app falseTerm x) y) y :=
  reduces_trans (reduces_of_step (Step.appLeft y (Step.betaK iTerm x))) (reduces_iTerm y)

/-- Church conditional selection on `trueTerm`: `ifThenElseTerm trueTerm x y ↠ x`. -/
theorem reduces_ifThenElse_true (x y : BCKWTerm) :
    Reduces (.app (.app (.app ifThenElseTerm trueTerm) x) y) x :=
  reduces_trans (reduces_appLeft y (reduces_appLeft x (reduces_iTerm trueTerm)))
    (reduces_true x y)

/-- Church conditional selection on `falseTerm`: `ifThenElseTerm falseTerm x y ↠ y`. -/
theorem reduces_ifThenElse_false (x y : BCKWTerm) :
    Reduces (.app (.app (.app ifThenElseTerm falseTerm) x) y) y :=
  reduces_trans (reduces_appLeft y (reduces_appLeft x (reduces_iTerm falseTerm)))
    (reduces_false x y)

/-- The atomic combinator `BCKWTerm.k` is a normal form for `BCKWTerm.Step`. -/
theorem isNormalForm_k : Relation.IsNormalForm Step .k := by
  intro t h
  cases h

/-- The atomic combinator `BCKWTerm.k` cannot reduce to `BCKWTerm.b`. -/
theorem not_reduces_k_b : ¬ Reduces .k .b := by
  intro h
  have hEq := Relation.eq_of_isNormalForm_of_reflTransGen isNormalForm_k h
  cases hEq

end BCKWTerm

end SyntacticBCKW

section Witnesses

namespace BCKWAlgebra

open scoped EngelerBasis in
/-- Positive non-vacuity witness: there exists a nontrivial `BCKWAlgebra` (specifically
`Set (EngelerBasis ℕ)`), with `kComb ≠ sComb`. -/
theorem exists_nontrivial_bckwAlgebra :
    ∃ (A : Type) (inst : BCKWAlgebra A), Nontrivial A ∧ @kComb A inst ≠ @sComb A inst := by
  let binst : BCKWAlgebra (Set (EngelerBasis ℕ)) := ofCombinatoryAlgebra _
  exact ⟨Set (EngelerBasis ℕ), binst, inferInstance,
    @kComb_ne_sComb (Set (EngelerBasis ℕ)) binst inferInstance⟩

/-- Negative sharpness witness: $(\mathbb{N}, \cdot)$ under ordinary multiplication admits no
`BCKWAlgebra` structure. -/
theorem not_exists_bckw_nat :
    ¬ ∃ inst : BCKWAlgebra ℕ, inst.toMul = (inferInstance : Mul ℕ) := by
  rintro ⟨⟨_, _, k, _, _, _, hk, _⟩, rfl⟩
  have h : (k * 1) * 0 = 1 := hk 1 0
  rw [Nat.mul_zero] at h
  exact absurd h (by decide)

open scoped EngelerBasis in
example (x y : BCKWTerm) :
    @BCKWTerm.eval (Set (EngelerBasis ℕ)) (ofCombinatoryAlgebra _)
        (.app (.app (.app .ifThenElseTerm .trueTerm) x) y) =
      @BCKWTerm.eval (Set (EngelerBasis ℕ)) (ofCombinatoryAlgebra _) x :=
  @BCKWTerm.eval_eq_of_reduces (Set (EngelerBasis ℕ)) (ofCombinatoryAlgebra _) _ _
    (BCKWTerm.reduces_ifThenElse_true x y)

end BCKWAlgebra

end Witnesses

end
