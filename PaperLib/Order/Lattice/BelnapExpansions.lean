/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.BelnapBilattice

/-!
# Belnap–Dunn Four-Valued Bilattice Expansions

This module extends the Belnap–Dunn four-valued bilattice `BelnapFour` ($\mathcal{FOUR} =
\{\mathbf{t}, \mathbf{b}, \mathbf{n}, \mathbf{f}\}$) from
`PaperLib.Order.Lattice.BelnapBilattice` with four standard logical and bilattice expansions,
established unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Negative truth support (`BelnapFour.IsFalsified`)**:
   - The falsification predicate $p^- = \mathrm{true}$ ($x \in \{\mathbf{f}, \mathbf{b}\}$), dual to
     `BelnapFour.IsDesignated`, together with `BelnapFour.falsifiedSet`, decidability, De Morgan
     negation dualities (`BelnapFour.isFalsified_neg_iff`, `BelnapFour.isDesignated_neg_iff`), and
     truth- and knowledge-lattice meet/join characterizations.
2. **Classical Boolean negation (`BelnapFour.boolNeg`)**:
   - The De–Omori (2015) Boolean negation ${\sim}$ inverting both coordinates of
     `BelnapFour.toBoolPair` (swapping $\mathbf{t} \leftrightarrow \mathbf{f}$ and
     $\mathbf{b} \leftrightarrow \mathbf{n}$), commuting with `BelnapFour.neg`, reversing
     designation, falsification, truth order, and knowledge order, and satisfying De Morgan laws on
     both bilattice structures of $\mathcal{FOUR}$.
3. **Arieli–Avron / Avron implication (`BelnapFour.hbeImp`)**:
   - The $\mathbf{HBE}$ implication $x \to y$ defined by
     $\mathrm{if}\ x \in \mathcal{D}\ \mathrm{then}\ y\ \mathrm{else}\ \mathbf{t}$, together with
     its truth-table equations, designation/falsification characterizations, exportation law
     `PaperLib.BelnapFour.hbeImp_hbeImp`, and De Morgan negation law `BelnapFour.neg_hbeImp`.
4. **Fitting conflation (`BelnapFour.confl`) and support-pair characterization**:
   - The involution $*$ swapping $\mathbf{b} \leftrightarrow \mathbf{n}$ while fixing $\mathbf{t}$
     and $\mathbf{f}$, its Klein four-group relations with `BelnapFour.neg` and
     `BelnapFour.boolNeg`, its truth-order automorphism and knowledge-order De Morgan laws, and
     the support-pair extensionality theorem `BelnapFour.eq_iff_designated_falsified`.

## Main definitions

- `BelnapFour.IsFalsified`, `BelnapFour.falsifiedSet`: negative truth-support predicate and the
  finite falsified set $\{\mathbf{f}, \mathbf{b}\}$.
- `BelnapFour.boolNeg`: De–Omori classical Boolean negation ${\sim}$ on `BelnapFour`.
- `BelnapFour.hbeImp`: Avron / Arieli–Avron designated-value implication $\to$ on `BelnapFour`.
- `BelnapFour.confl`: Fitting knowledge-order conflation $*$ on `BelnapFour`.

## Main results

- `BelnapFour.isFalsified_iff`, `BelnapFour.mem_falsifiedSet_iff`,
  `BelnapFour.isFalsified_neg_iff`, `BelnapFour.isDesignated_neg_iff`,
  `BelnapFour.isFalsified_inf_iff`, `BelnapFour.isFalsified_sup_iff`,
  `PaperLib.BelnapFour.isFalsified_klInf_iff`, `PaperLib.BelnapFour.isFalsified_klSup_iff`:
  negative support characterizations, negation dualities, and lattice laws.
- `BelnapFour.boolNeg_boolNeg`, `BelnapFour.boolNeg_neg`, `BelnapFour.isDesignated_boolNeg_iff`,
  `BelnapFour.isFalsified_boolNeg_iff`, `BelnapFour.boolNeg_inf`, `BelnapFour.boolNeg_sup`,
  `PaperLib.BelnapFour.boolNeg_le_boolNeg_iff`, `PaperLib.BelnapFour.klLE_boolNeg_iff`,
  `PaperLib.BelnapFour.boolNeg_klInf`, `PaperLib.BelnapFour.boolNeg_klSup`: Boolean negation
  involutivity, order reversals, and De Morgan laws.
- `BelnapFour.hbeImp_eq_ite`, `BelnapFour.isDesignated_hbeImp_iff`,
  `BelnapFour.isFalsified_hbeImp_iff`, `BelnapFour.neg_hbeImp`,
  `BelnapFour.isDesignated_hbeImp_self`, `PaperLib.BelnapFour.hbeImp_hbeImp`: piecewise formula,
  designation/falsification laws, negation, and exportation for `BelnapFour.hbeImp`.
- `BelnapFour.confl_confl`, `BelnapFour.confl_neg`, `BelnapFour.confl_boolNeg`,
  `BelnapFour.isDesignated_confl_iff`, `BelnapFour.isFalsified_confl_iff`,
  `BelnapFour.confl_inf`, `BelnapFour.confl_sup`, `BelnapFour.klLE_confl_iff`,
  `PaperLib.BelnapFour.confl_le_confl_iff`, `PaperLib.BelnapFour.confl_klInf`,
  `PaperLib.BelnapFour.confl_klSup`, `BelnapFour.eq_iff_designated_falsified`: Klein four-group
  identities, bilattice distribution and order laws for conflation, and support-pair uniqueness.

## References

- A. R. Anderson and N. D. Belnap, *Entailment: The Logic of Relevance and Necessity, Vol. I*,
  Princeton University Press, 1975, `ISBN 0-691-07192-6`, `MR0406756`, `Zbl 0323.02030`.
- O. Arieli and A. Avron, *Reasoning with logical bilattices*, Journal of Logic, Language and
  Information (1996), `MR1387827`, `Zbl 0851.03017`.
- A. Avron, *Natural 3-valued logics—characterization and proof theory*, Journal of Symbolic Logic
  (1991), `doi:10.2307/2274919`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`, `MR1902334`.
- M. De and H. Omori, *Classical negation and expansions of Belnap-Dunn logic*, Studia Logica
  (2015), `Zbl 1373.03029`.
- M. Fitting, *Bilattices and the semantics of logic programming*, The Journal of Logic Programming
  (1991), `MR1133379`, `Zbl 0757.68028`.
* Yaroslav Petrukhin, *Essence and accident modalities meet Belnapian truth values*,
  arXiv:2610.08323 (2026) (source licensed under CC BY 4.0).

## Tags

Belnap-Dunn logic, bilattice, Boolean negation, Arieli-Avron implication, conflation
-/

public section

namespace BelnapFour

section IsFalsified

/-- The predicate of **falsified truth values** $\mathcal{F} = \{\mathbf{f}, \mathbf{b}\}$ in
Belnap–Dunn semantics, consisting of truth values with negative support $p^- = \mathrm{true}$ under
`BelnapFour.toBoolPair`, dual to `BelnapFour.IsDesignated`. -/
@[expose, simp]
def IsFalsified (x : BelnapFour) : Prop :=
  (toBoolPair x).2 = true

/- Safe global instance: decidability of the new predicate `BelnapFour.IsFalsified`. -/
/-- Decidability of `BelnapFour.IsFalsified`. -/
instance instDecidableIsFalsified : DecidablePred IsFalsified :=
  fun x ↦ inferInstanceAs (Decidable ((toBoolPair x).2 = true))

/-- Definitional unfolding of `BelnapFour.IsFalsified` in terms of `BelnapFour.toBoolPair`. -/
@[grind =]
theorem isFalsified_iff_toBoolPair_snd (x : BelnapFour) :
    IsFalsified x ↔ (toBoolPair x).2 = true :=
  Iff.rfl

/-- A Belnap–Dunn value $x$ is falsified if and only if $x = \mathbf{f}$ or $x = \mathbf{b}$. -/
@[grind =]
theorem isFalsified_iff (x : BelnapFour) :
    IsFalsified x ↔ x = .f ∨ x = .b := by
  cases x <;> decide

/-- The explicit finite set $\mathcal{F} = \{\mathbf{f}, \mathbf{b}\}$ of falsified values in
`BelnapFour`. -/
@[expose]
def falsifiedSet : Finset BelnapFour := {.f, .b}

/-- Definitional unfolding of `BelnapFour.falsifiedSet`. -/
lemma falsifiedSet_def : falsifiedSet = ({.f, .b} : Finset BelnapFour) := rfl

/-- Membership in `BelnapFour.falsifiedSet` is equivalent to `BelnapFour.IsFalsified`. -/
@[simp, grind =]
theorem mem_falsifiedSet_iff (x : BelnapFour) :
    x ∈ falsifiedSet ↔ IsFalsified x := by
  cases x <;> decide

/-- Satisfiability witness for `BelnapFour.IsFalsified`: `BelnapFour.f` is falsified. -/
theorem isFalsified_f : IsFalsified .f := rfl

/-- The truth glut `BelnapFour.b` is falsified. -/
theorem isFalsified_b : IsFalsified .b := rfl

/-- Non-tautology witness for `BelnapFour.IsFalsified`: `BelnapFour.n` is not falsified. -/
theorem not_isFalsified_n : ¬IsFalsified .n := by decide

/-- `BelnapFour.t` is not falsified. -/
theorem not_isFalsified_t : ¬IsFalsified .t := by decide

/-- De Morgan negation `BelnapFour.neg x` is falsified if and only if $x$ is designated. -/
@[grind =]
theorem isFalsified_neg_iff (x : BelnapFour) :
    IsFalsified (neg x) ↔ IsDesignated x := by
  cases x <;> decide

/-- De Morgan negation `BelnapFour.neg x` is designated if and only if $x$ is falsified. -/
@[grind =]
theorem isDesignated_neg_iff (x : BelnapFour) :
    IsDesignated (neg x) ↔ IsFalsified x := by
  cases x <;> decide

/-- A meet $x \sqcap y$ in $\mathcal{FOUR}$ is falsified if and only if $x$ is falsified or $y$
is falsified. -/
@[grind =]
theorem isFalsified_inf_iff (x y : BelnapFour) :
    IsFalsified (x ⊓ y) ↔ IsFalsified x ∨ IsFalsified y := by
  cases x <;> cases y <;> decide

/-- A join $x \sqcup y$ in $\mathcal{FOUR}$ is falsified if and only if both $x$ and $y$ are
falsified. -/
@[grind =]
theorem isFalsified_sup_iff (x y : BelnapFour) :
    IsFalsified (x ⊔ y) ↔ IsFalsified x ∧ IsFalsified y := by
  cases x <;> cases y <;> decide

/-- A negated meet $\neg(x \sqcap y)$ in $\mathcal{FOUR}$ is falsified if and only if both
$\neg x$ and $\neg y$ are falsified. -/
@[grind =]
theorem isFalsified_neg_inf_iff (x y : BelnapFour) :
    IsFalsified (neg (x ⊓ y)) ↔ IsFalsified (neg x) ∧ IsFalsified (neg y) := by
  cases x <;> cases y <;> decide

/-- A negated join $\neg(x \sqcup y)$ in $\mathcal{FOUR}$ is falsified if and only if $\neg x$ is
falsified or $\neg y$ is falsified. -/
@[grind =]
theorem isFalsified_neg_sup_iff (x y : BelnapFour) :
    IsFalsified (neg (x ⊔ y)) ↔ IsFalsified (neg x) ∨ IsFalsified (neg y) := by
  cases x <;> cases y <;> decide

end IsFalsified

section BoolNeg

/-- De–Omori (2015) **Boolean negation** ${\sim}$ on `BelnapFour` ($\mathcal{FOUR}$), inverting
both Boolean support coordinates: `ofBool (!(toBoolPair x).1) (!(toBoolPair x).2)`. -/
@[expose]
def boolNeg (x : BelnapFour) : BelnapFour :=
  ofBool (!(toBoolPair x).1) (!(toBoolPair x).2)

/-- Definitional unfolding of `BelnapFour.boolNeg`. -/
lemma boolNeg_def (x : BelnapFour) :
    boolNeg x = ofBool (!(toBoolPair x).1) (!(toBoolPair x).2) :=
  rfl

/-- Boolean negation on $\mathcal{FOUR}$ maps `BelnapFour.f` to `BelnapFour.t`. -/
@[simp, grind =] theorem boolNeg_f : boolNeg .f = .t := rfl

/-- Boolean negation on $\mathcal{FOUR}$ maps `BelnapFour.n` to `BelnapFour.b`. -/
@[simp, grind =] theorem boolNeg_n : boolNeg .n = .b := rfl

/-- Boolean negation on $\mathcal{FOUR}$ maps `BelnapFour.b` to `BelnapFour.n`. -/
@[simp, grind =] theorem boolNeg_b : boolNeg .b = .n := rfl

/-- Boolean negation on $\mathcal{FOUR}$ maps `BelnapFour.t` to `BelnapFour.f`. -/
@[simp, grind =] theorem boolNeg_t : boolNeg .t = .f := rfl

/-- Under `BelnapFour.toBoolPair`, Boolean negation `BelnapFour.boolNeg` complements both support
coordinates. -/
@[simp, grind =]
theorem toBoolPair_boolNeg (x : BelnapFour) :
    toBoolPair (boolNeg x) = (!(toBoolPair x).1, !(toBoolPair x).2) := by
  cases x <;> rfl

/-- Boolean negation `BelnapFour.boolNeg` is involutive: ${\sim}({\sim} x) = x$. -/
@[simp, grind =]
theorem boolNeg_boolNeg (x : BelnapFour) : boolNeg (boolNeg x) = x := by
  cases x <;> rfl

/-- Boolean negation `BelnapFour.boolNeg` commutes with De Morgan negation `BelnapFour.neg`. -/
theorem boolNeg_neg (x : BelnapFour) : boolNeg (neg x) = neg (boolNeg x) := by
  cases x <;> rfl

/-- `BelnapFour.boolNeg x` is designated if and only if $x$ is not designated. -/
@[grind =]
theorem isDesignated_boolNeg_iff (x : BelnapFour) :
    (boolNeg x).IsDesignated ↔ ¬x.IsDesignated := by
  cases x <;> decide

/-- `BelnapFour.boolNeg x` is falsified if and only if $x$ is not falsified. -/
@[grind =]
theorem isFalsified_boolNeg_iff (x : BelnapFour) :
    (boolNeg x).IsFalsified ↔ ¬x.IsFalsified := by
  cases x <;> decide

/-- De Morgan law for `BelnapFour.boolNeg` over truth-order meet:
${\sim}(x \sqcap y) = {\sim} x \sqcup {\sim} y$. -/
@[simp, grind =]
theorem boolNeg_inf (x y : BelnapFour) :
    boolNeg (x ⊓ y) = boolNeg x ⊔ boolNeg y := by
  cases x <;> cases y <;> rfl

/-- De Morgan law for `BelnapFour.boolNeg` over truth-order join:
${\sim}(x \sqcup y) = {\sim} x \sqcap {\sim} y$. -/
@[simp, grind =]
theorem boolNeg_sup (x y : BelnapFour) :
    boolNeg (x ⊔ y) = boolNeg x ⊓ boolNeg y := by
  cases x <;> cases y <;> rfl

end BoolNeg

section HbeImp

/-- Avron (1991) / Arieli–Avron (1996) **implication** $\to$ on `BelnapFour` ($\mathcal{FOUR}$),
defined on support pairs by $(!x^+ \lor y^+, x^+ \land y^-)$. -/
@[expose]
def hbeImp (x y : BelnapFour) : BelnapFour :=
  ofBool (!(toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).1 && (toBoolPair y).2)

/-- Definitional unfolding of `BelnapFour.hbeImp`. -/
lemma hbeImp_def (x y : BelnapFour) :
    hbeImp x y =
      ofBool (!(toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).1 && (toBoolPair y).2) :=
  rfl

/-- Conditional characterization of `BelnapFour.hbeImp`:
$x \to y = \mathrm{if}\ x \in \mathcal{D}\ \mathrm{then}\ y\ \mathrm{else}\ \mathbf{t}$. -/
theorem hbeImp_eq_ite (x y : BelnapFour) :
    hbeImp x y = if x.IsDesignated then y else .t := by
  cases x <;> cases y <;> rfl

/-- Evaluating `BelnapFour.hbeImp` with antecedent `BelnapFour.f` yields `BelnapFour.t`. -/
@[simp, grind =]
theorem hbeImp_f (y : BelnapFour) : hbeImp .f y = .t := rfl

/-- Evaluating `BelnapFour.hbeImp` with antecedent `BelnapFour.n` yields `BelnapFour.t`. -/
@[simp, grind =]
theorem hbeImp_n (y : BelnapFour) : hbeImp .n y = .t := rfl

/-- Evaluating `BelnapFour.hbeImp` with antecedent `BelnapFour.b` returns $y$. -/
@[simp, grind =]
theorem hbeImp_b (y : BelnapFour) : hbeImp .b y = y := by
  cases y <;> rfl

/-- Evaluating `BelnapFour.hbeImp` with antecedent `BelnapFour.t` returns $y$. -/
@[simp, grind =]
theorem hbeImp_t (y : BelnapFour) : hbeImp .t y = y := by
  cases y <;> rfl

/-- Evaluating `BelnapFour.hbeImp` with consequent `BelnapFour.t` yields `BelnapFour.t`. -/
@[simp, grind =]
theorem hbeImp_right_t (x : BelnapFour) : hbeImp x .t = .t := by
  cases x <;> rfl

/-- Support-pair coordinates of `BelnapFour.hbeImp x y`. -/
@[simp, grind =]
theorem toBoolPair_hbeImp (x y : BelnapFour) :
    toBoolPair (hbeImp x y) =
      (!(toBoolPair x).1 || (toBoolPair y).1, (toBoolPair x).1 && (toBoolPair y).2) := by
  cases x <;> cases y <;> rfl

/-- Deduction-style designation law for `BelnapFour.hbeImp`: $x \to y$ is designated if and only
if designation of $x$ implies designation of $y$. -/
@[grind =]
theorem isDesignated_hbeImp_iff (x y : BelnapFour) :
    (hbeImp x y).IsDesignated ↔ (x.IsDesignated → y.IsDesignated) := by
  cases x <;> cases y <;> decide

/-- Falsification law for `BelnapFour.hbeImp`: $x \to y$ is falsified if and only if $x$ is
designated and $y$ is falsified. -/
@[grind =]
theorem isFalsified_hbeImp_iff (x y : BelnapFour) :
    (hbeImp x y).IsFalsified ↔ x.IsDesignated ∧ y.IsFalsified := by
  cases x <;> cases y <;> decide

/-- De Morgan negation of `BelnapFour.hbeImp`: $\neg(x \to y)$ equals $\neg y$ when
$x \in \mathcal{D}$ and $\mathbf{f}$ otherwise. -/
theorem neg_hbeImp (x y : BelnapFour) :
    neg (hbeImp x y) = if x.IsDesignated then neg y else .f := by
  cases x <;> cases y <;> rfl

/-- Reflexivity of `BelnapFour.hbeImp` with respect to designation: $x \to x$ is always
designated. -/
theorem isDesignated_hbeImp_self (x : BelnapFour) : (hbeImp x x).IsDesignated := by
  cases x <;> decide

end HbeImp

section Confl

/-- Fitting **conflation** $*$ on `BelnapFour` ($\mathcal{FOUR}$), mapping
`ofBool (!(toBoolPair x).2) (!(toBoolPair x).1)` (fixing $\mathbf{t}$ and $\mathbf{f}$, and
swapping $\mathbf{b}$ and $\mathbf{n}$). -/
@[expose]
def confl (x : BelnapFour) : BelnapFour :=
  ofBool (!(toBoolPair x).2) (!(toBoolPair x).1)

/-- Definitional unfolding of `BelnapFour.confl`. -/
lemma confl_def (x : BelnapFour) :
    confl x = ofBool (!(toBoolPair x).2) (!(toBoolPair x).1) :=
  rfl

/-- Fitting conflation fixes `BelnapFour.f`. -/
@[simp, grind =] theorem confl_f : confl .f = .f := rfl

/-- Fitting conflation maps `BelnapFour.n` to `BelnapFour.b`. -/
@[simp, grind =] theorem confl_n : confl .n = .b := rfl

/-- Fitting conflation maps `BelnapFour.b` to `BelnapFour.n`. -/
@[simp, grind =] theorem confl_b : confl .b = .n := rfl

/-- Fitting conflation fixes `BelnapFour.t`. -/
@[simp, grind =] theorem confl_t : confl .t = .t := rfl

/-- Support-pair coordinates of `BelnapFour.confl x`. -/
@[simp, grind =]
theorem toBoolPair_confl (x : BelnapFour) :
    toBoolPair (confl x) = (!(toBoolPair x).2, !(toBoolPair x).1) := by
  cases x <;> rfl

/-- Fitting conflation `BelnapFour.confl` is involutive: $x^{**} = x$. -/
@[simp, grind =]
theorem confl_confl (x : BelnapFour) : confl (confl x) = x := by
  cases x <;> rfl

/-- Composing Fitting conflation with De Morgan negation yields Boolean negation:
$(\neg x)^* = {\sim} x$. -/
@[simp, grind =]
theorem confl_neg (x : BelnapFour) : confl (neg x) = boolNeg x := by
  cases x <;> rfl

/-- Composing De Morgan negation with Fitting conflation yields Boolean negation:
$\neg(x^*) = {\sim} x$. -/
@[simp, grind =]
theorem neg_confl (x : BelnapFour) : neg (confl x) = boolNeg x := by
  cases x <;> rfl

/-- Composing Fitting conflation with Boolean negation yields De Morgan negation:
$({\sim} x)^* = \neg x$. -/
@[simp, grind =]
theorem confl_boolNeg (x : BelnapFour) : confl (boolNeg x) = neg x := by
  cases x <;> rfl

/-- Composing Boolean negation with Fitting conflation yields De Morgan negation:
${\sim}(x^*) = \neg x$. -/
@[simp, grind =]
theorem boolNeg_confl (x : BelnapFour) : boolNeg (confl x) = neg x := by
  cases x <;> rfl

/-- Composing Boolean negation with De Morgan negation yields Fitting conflation:
${\sim}(\neg x) = x^*$. -/
@[simp, grind =]
theorem boolNeg_neg_eq_confl (x : BelnapFour) : boolNeg (neg x) = confl x := by
  cases x <;> rfl

/-- Composing De Morgan negation with Boolean negation yields Fitting conflation:
$\neg({\sim} x) = x^*$. -/
@[simp, grind =]
theorem neg_boolNeg_eq_confl (x : BelnapFour) : neg (boolNeg x) = confl x := by
  cases x <;> rfl

/-- `BelnapFour.confl x` is designated if and only if $x$ is not falsified. -/
@[grind =]
theorem isDesignated_confl_iff (x : BelnapFour) :
    (confl x).IsDesignated ↔ ¬x.IsFalsified := by
  cases x <;> decide

/-- `BelnapFour.confl x` is falsified if and only if $x$ is not designated. -/
@[grind =]
theorem isFalsified_confl_iff (x : BelnapFour) :
    (confl x).IsFalsified ↔ ¬x.IsDesignated := by
  cases x <;> decide

/-- Fitting conflation distributes over truth-order meet: $(x \sqcap y)^* = x^* \sqcap y^*$. -/
@[simp, grind =]
theorem confl_inf (x y : BelnapFour) : confl (x ⊓ y) = confl x ⊓ confl y := by
  cases x <;> cases y <;> rfl

/-- Fitting conflation distributes over truth-order join: $(x \sqcup y)^* = x^* \sqcup y^*$. -/
@[simp, grind =]
theorem confl_sup (x y : BelnapFour) : confl (x ⊔ y) = confl x ⊔ confl y := by
  cases x <;> cases y <;> rfl

/-- Fitting conflation reverses the knowledge order $\le_k$ on `BelnapFour`. -/
theorem klLE_confl_iff (x y : BelnapFour) :
    klLE (confl y) (confl x) ↔ klLE x y := by
  cases x <;> cases y <;> decide

/-- Exact characterization of equality in `BelnapFour`: two Belnap–Dunn truth values coincide if
and only if they agree on both designation and falsification. -/
theorem eq_iff_designated_falsified (x y : BelnapFour) :
    x = y ↔ (x.IsDesignated ↔ y.IsDesignated) ∧ (x.IsFalsified ↔ y.IsFalsified) := by
  cases x <;> cases y <;> decide

end Confl

end BelnapFour

section

open BelnapFour

namespace PaperLib.BelnapFour

/-- Consensus `BelnapFour.klInf x y` is falsified if and only if both `x` and `y` are
falsified. -/
@[grind =]
theorem isFalsified_klInf_iff (x y : BelnapFour) :
    (klInf x y).IsFalsified ↔ x.IsFalsified ∧ y.IsFalsified := by
  cases x <;> cases y <;> decide

/-- Gullibility `BelnapFour.klSup x y` is falsified if and only if `x` is falsified or `y` is
falsified. -/
@[grind =]
theorem isFalsified_klSup_iff (x y : BelnapFour) :
    (klSup x y).IsFalsified ↔ x.IsFalsified ∨ y.IsFalsified := by
  cases x <;> cases y <;> decide

/-- Boolean negation `BelnapFour.boolNeg` reverses the truth order `≤` on `BelnapFour`. -/
@[grind =]
theorem boolNeg_le_boolNeg_iff (x y : BelnapFour) :
    boolNeg y ≤ boolNeg x ↔ x ≤ y := by
  cases x <;> cases y <;> decide

/-- Boolean negation `BelnapFour.boolNeg` reverses the knowledge order `BelnapFour.klLE` on
`BelnapFour`. -/
@[grind =]
theorem klLE_boolNeg_iff (x y : BelnapFour) :
    klLE (boolNeg y) (boolNeg x) ↔ klLE x y := by
  cases x <;> cases y <;> decide

/-- De Morgan law for `BelnapFour.boolNeg` over consensus `BelnapFour.klInf`:
${\sim}(x \otimes y) = {\sim} x \oplus {\sim} y$. -/
@[simp, grind =]
theorem boolNeg_klInf (x y : BelnapFour) :
    boolNeg (klInf x y) = klSup (boolNeg x) (boolNeg y) := by
  cases x <;> cases y <;> rfl

/-- De Morgan law for `BelnapFour.boolNeg` over gullibility `BelnapFour.klSup`:
${\sim}(x \oplus y) = {\sim} x \otimes {\sim} y$. -/
@[simp, grind =]
theorem boolNeg_klSup (x y : BelnapFour) :
    boolNeg (klSup x y) = klInf (boolNeg x) (boolNeg y) := by
  cases x <;> cases y <;> rfl

/-- Exportation–importation law for `BelnapFour.hbeImp`:
$x \to (y \to z) = (x \sqcap y) \to z$. -/
theorem hbeImp_hbeImp (x y z : BelnapFour) :
    hbeImp x (hbeImp y z) = hbeImp (x ⊓ y) z := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Fitting conflation `BelnapFour.confl` preserves and reflects the truth order `≤` on
`BelnapFour`. -/
@[grind =]
theorem confl_le_confl_iff (x y : BelnapFour) :
    confl x ≤ confl y ↔ x ≤ y := by
  cases x <;> cases y <;> decide

/-- De Morgan law for `BelnapFour.confl` over consensus `BelnapFour.klInf`:
$(x \otimes y)^* = x^* \oplus y^*$. -/
@[simp, grind =]
theorem confl_klInf (x y : BelnapFour) :
    confl (klInf x y) = klSup (confl x) (confl y) := by
  cases x <;> cases y <;> rfl

/-- De Morgan law for `BelnapFour.confl` over gullibility `BelnapFour.klSup`:
$(x \oplus y)^* = x^* \otimes y^*$. -/
@[simp, grind =]
theorem confl_klSup (x y : BelnapFour) :
    confl (klSup x y) = klInf (confl x) (confl y) := by
  cases x <;> cases y <;> rfl

end PaperLib.BelnapFour

end
