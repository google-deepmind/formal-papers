/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Substructural.ResiduatedIdeal.Basic
public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic

import Mathlib.Tactic.FinCases

/-!
# $R_0$-Algebras and Their Residuated Lattice Structure

This module formalizes Wang's **$R_0$-algebras** (term-equivalent to nilpotent minimum algebras),
together with their derived multiplication $\odot$, derived addition $\oplus$, standard arithmetic
identities `(a1)`–`(a16)`, canonical bridges to `BoundedCommResiduatedLattice` and
`InvolutiveResiduatedLattice`, instances on Boolean algebras and `Bool`, and the canonical finite
$6$-element linearly ordered non-Boolean $R_0$-algebra `R0SixChain`. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `R0Algebra`: class extending `InvolutionLattice.DeMorganAlgebra` and `HImp` with Wang's axioms
  `(R1)`–`(R6)`.
* `R0Algebra.neg`, `R0Algebra.odot`, `R0Algebra.oplus`: involutive negation, residuated product
  $x \odot y = \neg(x \to \neg y)$, and residuated sum $x \oplus y = \neg x \to y$.
* `R0Algebra.toBoundedCommResiduatedLattice`, `R0Algebra.toInvolutiveResiduatedLattice`,
  `BooleanAlgebra.toR0Algebra`, `instR0AlgebraBool`: canonical bridges between $R_0$-algebras,
  residuated lattices, and Boolean algebras.
* `R0SixChain`, `R0SixChain.instR0Algebra`: canonical finite $6$-element linearly ordered
  non-Boolean $R_0$-algebra.

## Main results

* `R0Algebra.le_iff_himp_eq_top`, `R0Algebra.le_himp`, `R0Algebra.inv_eq_himp_bot`,
  `R0Algebra.himp_sup_himp_symm`, `R0Algebra.himp_anti_left`, `R0Algebra.himp_mono_right`,
  `R0Algebra.himp_himp_himp_eq`, `R0Algebra.sup_eq_himp_himp_inf`, `R0Algebra.odot_inv_self`,
  `R0Algebra.oplus_inv_self`, `R0Algebra.odot_le_inf`, `R0Algebra.odot_himp_le_inf`,
  `R0Algebra.odot_himp_eq`, `R0Algebra.le_himp_odot`, `R0Algebra.odot_le_iff_le_himp`,
  `R0Algebra.odot_mono_left`, `R0Algebra.himp_le_himp_himp`,
  `PaperLib.R0Algebra.himp_le_himp_himp_right`, `R0Algebra.odot_himp_le_himp`: fundamental
  identities `(a1)`–`(a16)` of $R_0$-algebras, together with monoid laws for `odot` and `oplus`.
* `R0SixChain.not_isCompl_a`: witness that `R0SixChain` is non-Boolean ($a$ has no lattice
  complement).

## References

* G. Wang, *On the logic foundation of fuzzy reasoning*, Information Sciences **117** (1999),
  47–88, `doi:10.1016/s0020-0255(98)10103-2`.
* F. Esteva and L. Godo, *Monoidal t-norm based logic: towards a logic for left-continuous
  t-norms*, Fuzzy Sets and Systems **124** (2001), 271–288,
  `doi:10.1016/s0165-0114(01)00098-7`.
* D. Pei, *On equivalent forms of fuzzy logic systems NM and IMTL*, Fuzzy Sets and Systems
  **138** (2003), 187–195, `doi:10.1016/s0165-0114(02)00382-2`.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier (2007),
  `doi:10.1016/s0049-237x(07)x8002-9`.
* H. Zhou and B. Zhao, *Stone-like representation theorems and three-valued filters in
  $R_0$-algebras (nilpotent minimum algebras)*, Fuzzy Sets and Systems **162** (2010), 1–26,
  `doi:10.1016/j.fss.2010.09.005`.
* Young Bae Jun, J. Kavikumar, Muhmmad Akram, *Characterizations of Fuzzy Fated Filters of
  $R_0$-algebras Based on Fuzzy Points*, arXiv:1507.01448 (2015) (source licensed under CC BY
  3.0).

## Tags

R0-algebra, nilpotent minimum algebra, fuzzy logic, residuated lattice, De Morgan algebra
-/

public section

section R0AlgebraClass

/-- An **$R_0$-algebra** (Wang 1999) is a bounded distributive lattice equipped with an
order-reversing involution `InvolutionLattice.inv` ($\neg$) and a binary implication `HImp.himp`
($\to$) satisfying Wang's axioms `(R1)`–`(R6)`. -/
class R0Algebra (L : Type*) extends InvolutionLattice.DeMorganAlgebra L, HImp L where
  /-- Axiom `(R1)`: contraposition $x \to y = \neg y \to \neg x$. -/
  himp_inv_inv : ∀ x y : L, x ⇨ y = InvolutionLattice.inv y ⇨ InvolutionLattice.inv x
  /-- Axiom `(R2)`: top left identity $1 \to x = x$. -/
  top_himp : ∀ x : L, (⊤ : L) ⇨ x = x
  /-- Axiom `(R3)`: prefixing order $(y \to z) \wedge ((x \to y) \to (x \to z)) = y \to z$. -/
  himp_inf_himp_himp : ∀ x y z : L, (y ⇨ z) ⊓ ((x ⇨ y) ⇨ (x ⇨ z)) = y ⇨ z
  /-- Axiom `(R4)`: exchange law $x \to (y \to z) = y \to (x \to z)$. -/
  himp_himp_comm : ∀ x y z : L, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)
  /-- Axiom `(R5)`: right join distribution $x \to (y \vee z) = (x \to y) \vee (x \to z)$. -/
  himp_sup : ∀ x y z : L, x ⇨ (y ⊔ z) = (x ⇨ y) ⊔ (x ⇨ z)
  /-- Axiom `(R6)`: $(x \to y) \vee ((x \to y) \to (\neg x \vee y)) = 1$. -/
  himp_sup_himp_inv_sup : ∀ x y : L,
    (x ⇨ y) ⊔ ((x ⇨ y) ⇨ (InvolutionLattice.inv x ⊔ y)) = ⊤

namespace R0Algebra

section DerivedOps

variable {L : Type*} [R0Algebra L]

/-- The involutive negation $\neg x$ in an $R_0$-algebra. -/
@[expose] def neg (x : L) : L :=
  InvolutionLattice.inv x

/-- Definitional unfolding of `R0Algebra.neg`. -/
@[grind =]
lemma neg_def (x : L) : neg x = InvolutionLattice.inv x :=
  rfl

/-- The derived conjunction $x \odot y := \neg(x \to \neg y)$ in an $R_0$-algebra. -/
@[expose] def odot (x y : L) : L :=
  InvolutionLattice.inv (x ⇨ InvolutionLattice.inv y)

/-- Definitional unfolding of `R0Algebra.odot`. -/
lemma odot_def (x y : L) : odot x y = InvolutionLattice.inv (x ⇨ InvolutionLattice.inv y) :=
  rfl

/-- The derived disjunction $x \oplus y := \neg x \to y$ in an $R_0$-algebra. -/
@[expose] def oplus (x y : L) : L :=
  InvolutionLattice.inv x ⇨ y

/-- Definitional unfolding of `R0Algebra.oplus`. -/
lemma oplus_def (x y : L) : oplus x y = InvolutionLattice.inv x ⇨ y :=
  rfl

end DerivedOps

section Calculus

variable {L : Type*} [R0Algebra L]

/-- Right monotonicity `(a6)` of implication: $y \le z \implies x \to y \le x \to z$. -/
lemma himp_mono_right (x : L) {y z : L} (hyz : y ≤ z) : x ⇨ y ≤ x ⇨ z := by
  have h : x ⇨ z = (x ⇨ y) ⊔ (x ⇨ z) := by
    rw [← himp_sup, sup_eq_right.mpr hyz]
  exact le_of_le_of_eq le_sup_left h.symm

/-- Left antitonicity `(a5)` of implication: $x \le y \implies y \to z \le x \to z$. -/
lemma himp_anti_left {x y : L} (hxy : x ≤ y) (z : L) : y ⇨ z ≤ x ⇨ z := by
  rw [himp_inv_inv y z, himp_inv_inv x z]
  exact himp_mono_right (InvolutionLattice.inv z) (InvolutionLattice.inv_antitone hxy)

/-- Prefixing inequality from `(R3)`: $y \to z \le (x \to y) \to (x \to z)$. -/
lemma himp_le_himp_himp (x y z : L) : y ⇨ z ≤ (x ⇨ y) ⇨ (x ⇨ z) :=
  inf_eq_left.mp (himp_inf_himp_himp x y z)

/-- Helper identity $y \vee (y \to y) = \top$ obtained by instantiating `(R6)` at $x = \top$. -/
private lemma sup_himp_self (y : L) : y ⊔ (y ⇨ y) = ⊤ := by
  have h := himp_sup_himp_inv_sup (⊤ : L) y
  simpa [top_himp, InvolutionLattice.inv_top] using h

/-- Bottom-to-bottom implication is top: $\bot \to \bot = \top$. -/
private lemma bot_himp_bot : (⊥ : L) ⇨ ⊥ = ⊤ := by
  simpa using sup_himp_self (⊥ : L)

/-- Bottom implies every element: $\bot \to x = \top$. -/
@[simp, grind =]
lemma bot_himp (x : L) : (⊥ : L) ⇨ x = ⊤ :=
  eq_top_iff.mpr (bot_himp_bot.symm.trans_le (himp_mono_right (⊥ : L) bot_le))

/-- Every element implies top: $x \to \top = \top$. -/
@[simp, grind =]
lemma himp_top (x : L) : x ⇨ (⊤ : L) = ⊤ := by
  rw [himp_inv_inv, InvolutionLattice.inv_top, bot_himp]

/-- Property `(a2)`: $x \le y \to x$. -/
lemma le_himp (x y : L) : x ≤ y ⇨ x := by
  have h := himp_le_himp_himp y (⊤ : L) x
  simpa [top_himp, himp_top] using h

/-- Identity law: $x \to x = \top$. -/
@[simp, grind =]
lemma himp_self (x : L) : x ⇨ x = ⊤ := by
  rw [← sup_himp_self x, sup_eq_right.mpr (le_himp x x)]

/-- Property `(a3)`: $\neg x = x \to \bot$. -/
lemma inv_eq_himp_bot (x : L) : InvolutionLattice.inv x = x ⇨ ⊥ := by
  rw [himp_inv_inv, InvolutionLattice.inv_bot, top_himp]

/-- Order characterization `(a1)`: $x \le y \iff x \to y = \top$. -/
lemma le_iff_himp_eq_top {x y : L} : x ≤ y ↔ x ⇨ y = ⊤ := by
  constructor
  · intro hxy
    exact eq_top_iff.mpr ((himp_self y).symm.trans_le (himp_anti_left hxy y))
  · intro hxy
    have h3 : InvolutionLattice.inv y ≤ (x ⇨ y) ⇨ InvolutionLattice.inv x := by
      simpa [← inv_eq_himp_bot] using himp_le_himp_himp x y (⊥ : L)
    rw [hxy, top_himp] at h3
    exact InvolutionLattice.inv_le_inv_iff.mp h3

/-- Alias for `le_iff_himp_eq_top.symm`. -/
@[simp, grind =]
lemma himp_eq_top_iff {x y : L} : x ⇨ y = ⊤ ↔ x ≤ y :=
  le_iff_himp_eq_top.symm

/-- Commutativity of $\odot$. -/
lemma odot_comm (x y : L) : odot x y = odot y x := by
  rw [odot_def, odot_def, himp_inv_inv x (InvolutionLattice.inv y), InvolutionLattice.inv_inv]

/-- Left identity for $\odot$: $\top \odot x = x$. -/
@[simp, grind =]
lemma top_odot (x : L) : odot (⊤ : L) x = x := by
  rw [odot_def, top_himp, InvolutionLattice.inv_inv]

/-- Right identity for $\odot$: $x \odot \top = x$. -/
@[simp, grind =]
lemma odot_top (x : L) : odot x (⊤ : L) = x := by
  rw [odot_comm, top_odot]

/-- Left zero for $\odot$: $\bot \odot x = \bot$. -/
@[simp, grind =]
lemma bot_odot (x : L) : odot (⊥ : L) x = ⊥ := by
  rw [odot_def, bot_himp, InvolutionLattice.inv_top]

/-- Right zero for $\odot$: $x \odot \bot = \bot$. -/
@[simp, grind =]
lemma odot_bot (x : L) : odot x (⊥ : L) = ⊥ := by
  rw [odot_comm, bot_odot]

/-- Property `(a13)` (residuation adjunction): $x \odot y \le z \iff x \le y \to z$. -/
lemma odot_le_iff_le_himp {x y z : L} : odot x y ≤ z ↔ x ≤ y ⇨ z := by
  rw [odot_def, InvolutionLattice.inv_le_iff_le_inv, le_iff_himp_eq_top, himp_himp_comm,
    ← himp_inv_inv, ← le_iff_himp_eq_top]

/-- Property `(a11)`: $(x \odot y) \to z = x \to (y \to z)$. -/
lemma odot_himp_eq (x y z : L) : odot x y ⇨ z = x ⇨ (y ⇨ z) := by
  rw [odot_def, himp_inv_inv _ z, InvolutionLattice.inv_inv, himp_himp_comm,
    ← himp_inv_inv y z]

/-- Associativity of $\odot$. -/
lemma odot_assoc (x y z : L) : odot (odot x y) z = odot x (odot y z) := by
  rw [odot_def (odot x y) z, odot_himp_eq, odot_def x (odot y z), odot_def y z,
    InvolutionLattice.inv_inv]

/-- Property `(a12)`: $x \le y \to (x \odot y)$. -/
lemma le_himp_odot (x y : L) : x ≤ y ⇨ odot x y :=
  odot_le_iff_le_himp.mp le_rfl

/-- Left monotonicity `(a14)` of $\odot$: $x \le y \implies x \odot z \le y \odot z$. -/
lemma odot_mono_left {x y : L} (hxy : x ≤ y) (z : L) : odot x z ≤ odot y z :=
  odot_le_iff_le_himp.mpr (hxy.trans (le_himp_odot y z))

/-- Right monotonicity of $\odot$: $y \le z \implies x \odot y \le x \odot z$. -/
lemma odot_mono_right (x : L) {y z : L} (hyz : y ≤ z) : odot x y ≤ odot x z := by
  rw [odot_comm x y, odot_comm x z]
  exact odot_mono_left hyz x

/-- Property `(a9)` (first part): $x \odot \neg x = \bot$. -/
@[simp, grind =]
lemma odot_inv_self (x : L) : odot x (InvolutionLattice.inv x) = ⊥ := by
  rw [odot_def, InvolutionLattice.inv_inv, himp_self, InvolutionLattice.inv_top]

/-- Property `(a9)` (second part): $x \oplus \neg x = \top$. -/
@[simp, grind =]
lemma oplus_inv_self (x : L) : oplus x (InvolutionLattice.inv x) = ⊤ := by
  rw [oplus_def, himp_self]

/-- De Morgan duality between $\oplus$ and $\odot$: $x \oplus y = \neg(\neg x \odot \neg y)$. -/
lemma oplus_eq_inv_odot_inv (x y : L) :
    oplus x y =
      InvolutionLattice.inv (odot (InvolutionLattice.inv x) (InvolutionLattice.inv y)) := by
  rw [oplus_def, odot_def, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv]

/-- Commutativity of $\oplus$. -/
lemma oplus_comm (x y : L) : oplus x y = oplus y x := by
  rw [oplus_eq_inv_odot_inv, odot_comm, ← oplus_eq_inv_odot_inv]

/-- Associativity of $\oplus$. -/
lemma oplus_assoc (x y z : L) : oplus (oplus x y) z = oplus x (oplus y z) := by
  simp only [oplus_eq_inv_odot_inv, InvolutionLattice.inv_inv, odot_assoc]

/-- Property `(a10)` (first part): $x \odot y \le x \wedge y$. -/
lemma odot_le_inf (x y : L) : odot x y ≤ x ⊓ y := by
  refine le_inf ?_ ?_
  · exact odot_le_iff_le_himp.mpr (le_himp x y)
  · rw [odot_comm]
    exact odot_le_iff_le_himp.mpr (le_himp y x)

/-- Modus ponens inequality: $x \odot (x \to y) \le y$. -/
lemma odot_himp_le (x y : L) : odot x (x ⇨ y) ≤ y := by
  rw [odot_comm]
  exact odot_le_iff_le_himp.mpr le_rfl

/-- Property `(a10)` (second part): $x \odot (x \to y) \le x \wedge y$. -/
lemma odot_himp_le_inf (x y : L) : odot x (x ⇨ y) ≤ x ⊓ y :=
  le_inf ((odot_le_inf x (x ⇨ y)).trans inf_le_left) (odot_himp_le x y)

/-- Property `(a16)`: $(x \to y) \odot (y \to z) \le x \to z$. -/
lemma odot_himp_le_himp (x y z : L) : odot (x ⇨ y) (y ⇨ z) ≤ x ⇨ z := by
  rw [odot_comm]
  exact odot_le_iff_le_himp.mpr (himp_le_himp_himp x y z)

/-- Sup-left distribution `(u ⊔ v) ⇨ w = (u ⇨ w) ⊓ (v ⇨ w)`. -/
private lemma sup_himp_eq_inf (u v w : L) : (u ⊔ v) ⇨ w = (u ⇨ w) ⊓ (v ⇨ w) := by
  refine le_antisymm ?_ ?_
  · exact le_inf (himp_anti_left le_sup_left w) (himp_anti_left le_sup_right w)
  · rw [himp_inv_inv (u ⊔ v) w, InvolutionLattice.inv_sup, ← odot_le_iff_le_himp]
    have hproj : ∀ {z : L}, ((u ⇨ w) ⊓ (v ⇨ w) ≤ z ⇨ w) →
        odot ((u ⇨ w) ⊓ (v ⇨ w)) (InvolutionLattice.inv w) ≤ InvolutionLattice.inv z := by
      intro z hz
      calc
        odot ((u ⇨ w) ⊓ (v ⇨ w)) (InvolutionLattice.inv w)
          ≤ odot (z ⇨ w) (InvolutionLattice.inv w) := odot_mono_left hz _
        _ = odot (InvolutionLattice.inv w) (InvolutionLattice.inv w ⇨ InvolutionLattice.inv z) := by
            rw [odot_comm, ← himp_inv_inv]
        _ ≤ InvolutionLattice.inv z := odot_himp_le _ _
    exact le_inf (hproj inf_le_left) (hproj inf_le_right)

/-- Prelinearity `(a4)`: $(x \to y) \vee (y \to x) = \top$. -/
lemma himp_sup_himp_symm (x y : L) : (x ⇨ y) ⊔ (y ⇨ x) = ⊤ := by
  have hx : (x ⊔ y) ⇨ y = x ⇨ y := by
    rw [sup_himp_eq_inf, himp_self, inf_top_eq]
  have hy : (x ⊔ y) ⇨ x = y ⇨ x := by
    rw [sup_himp_eq_inf, himp_self, top_inf_eq]
  rw [← hx, ← hy, ← himp_sup, sup_comm y x, himp_self]

/-- Double-implication involution `(a7)`: $((x \to y) \to y) \to y = x \to y$. -/
lemma himp_himp_himp_eq (x y : L) : ((x ⇨ y) ⇨ y) ⇨ y = x ⇨ y := by
  refine le_antisymm ?_ ?_
  · have h1 : x ≤ (x ⇨ y) ⇨ y := by
      rw [le_iff_himp_eq_top, himp_himp_comm, himp_self]
    exact himp_anti_left h1 y
  · rw [le_iff_himp_eq_top, himp_himp_comm, himp_self]

/-- Property `(a8)`: $x \vee y = ((x \to y) \to y) \wedge ((y \to x) \to x)$. -/
lemma sup_eq_himp_himp_inf (x y : L) :
    x ⊔ y = ((x ⇨ y) ⇨ y) ⊓ ((y ⇨ x) ⇨ x) := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · refine le_inf ?_ (le_himp x (y ⇨ x))
      rw [le_iff_himp_eq_top, himp_himp_comm, himp_self]
    · refine le_inf (le_himp y (x ⇨ y)) ?_
      rw [le_iff_himp_eq_top, himp_himp_comm, himp_self]
  · set u := ((x ⇨ y) ⇨ y) ⊓ ((y ⇨ x) ⇨ x)
    have hxy : x ⇨ y ≤ u ⇨ y := by
      calc
        x ⇨ y = ((x ⇨ y) ⇨ y) ⇨ y := (himp_himp_himp_eq x y).symm
        _ ≤ u ⇨ y := himp_anti_left inf_le_left y
    have hyx : y ⇨ x ≤ u ⇨ x := by
      calc
        y ⇨ x = ((y ⇨ x) ⇨ x) ⇨ x := (himp_himp_himp_eq y x).symm
        _ ≤ u ⇨ x := himp_anti_left inf_le_right x
    rw [le_iff_himp_eq_top, sup_comm x y, himp_sup]
    refine eq_top_iff.mpr ((himp_sup_himp_symm x y).symm.trans_le ?_)
    exact sup_le (hxy.trans le_sup_left) (hyx.trans le_sup_right)

end Calculus

section ResiduatedBridges

variable (L : Type*) [R0Algebra L]

/-- Every $R_0$-algebra induces a `BoundedCommResiduatedLattice` with multiplication
`R0Algebra.odot`, unit `⊤`, and residual `HImp.himp`. -/
@[expose, instance_reducible]
def toBoundedCommResiduatedLattice : PaperLib.BoundedCommResiduatedLattice L where
  mul := odot
  mul_assoc := odot_assoc
  one := ⊤
  one_mul := top_odot
  mul_one := odot_top
  mul_comm := odot_comm
  mul_le_iff_le_himp {a b c} := by
    change odot a b ≤ c ↔ b ≤ a ⇨ c
    rw [odot_comm]
    exact odot_le_iff_le_himp
  one_eq_top := rfl

/-- Every $R_0$-algebra induces an `InvolutiveResiduatedLattice` with multiplication
`R0Algebra.odot` and unit `⊤`. -/
@[expose, instance_reducible]
def toInvolutiveResiduatedLattice : PaperLib.InvolutiveResiduatedLattice L where
  toMonoid :=
    { mul := odot
      mul_assoc := odot_assoc
      one := ⊤
      one_mul := top_odot
      mul_one := odot_top }
  mul_le_iff_le_inv_mul a b c := by
    change odot a b ≤ c ↔ b ≤ InvolutionLattice.inv (odot (InvolutionLattice.inv c) a)
    rw [odot_comm a b, odot_le_iff_le_himp, himp_inv_inv a c, odot_def, InvolutionLattice.inv_inv]
  mul_le_iff_le_mul_inv a b c := by
    change odot a b ≤ c ↔ a ≤ InvolutionLattice.inv (odot b (InvolutionLattice.inv c))
    rw [odot_le_iff_le_himp, odot_def, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv]

end ResiduatedBridges

end R0Algebra

end R0AlgebraClass

section PaperLibCalculus

open R0Algebra

namespace PaperLib.R0Algebra

variable {L : Type*} [R0Algebra L]

/-- Left identity for $\oplus$: $\bot \oplus x = x$. -/
@[simp, grind =]
lemma bot_oplus (x : L) : oplus (⊥ : L) x = x := by
  rw [oplus_def, InvolutionLattice.inv_bot, R0Algebra.top_himp]

/-- Right identity for $\oplus$: $x \oplus \bot = x$. -/
@[simp, grind =]
lemma oplus_bot (x : L) : oplus x (⊥ : L) = x := by
  rw [oplus_comm, bot_oplus]

/-- Left absorbing element for $\oplus$: $\top \oplus x = \top$. -/
@[simp, grind =]
lemma top_oplus (x : L) : oplus (⊤ : L) x = ⊤ := by
  rw [oplus_def, InvolutionLattice.inv_top, R0Algebra.bot_himp]

/-- Right absorbing element for $\oplus$: $x \oplus \top = \top$. -/
@[simp, grind =]
lemma oplus_top (x : L) : oplus x (⊤ : L) = ⊤ := by
  rw [oplus_comm, top_oplus]

/-- Suffixing inequality `(a15)`: $x \to y \le (y \to z) \to (x \to z)$. -/
lemma himp_le_himp_himp_right (x y z : L) : x ⇨ y ≤ (y ⇨ z) ⇨ (x ⇨ z) :=
  odot_le_iff_le_himp.mp (odot_himp_le_himp x y z)

end PaperLib.R0Algebra

end PaperLibCalculus

section StandardModels

/-- Every `BooleanAlgebra B` induces an `R0Algebra B` with involution `compl` and implication
`himp` ($x \Rightarrow y = y \sqcup x^c$). -/
@[expose, instance_reducible]
def BooleanAlgebra.toR0Algebra (B : Type*) [BooleanAlgebra B] : R0Algebra B where
  inv := compl
  inv_antitone _ _ h := compl_le_compl h
  inv_inv := compl_compl
  himp_inv_inv x y := by
    simp only [himp_eq, compl_compl, sup_comm]
  top_himp x := by
    simp only [himp_eq, compl_top, sup_bot_eq]
  himp_inf_himp_himp x y z := by
    simp only [himp_eq, compl_sup, compl_compl]
    have h1 : (z ⊔ xᶜ) ⊔ (yᶜ ⊓ x) = (z ⊔ yᶜ) ⊔ xᶜ := by
      rw [sup_inf_left, sup_assoc z xᶜ x, compl_sup_eq_top, sup_top_eq, inf_top_eq]
      ac_rfl
    rw [h1]
    exact inf_sup_self
  himp_himp_comm x y z := by
    simp only [himp_eq]
    ac_rfl
  himp_sup x y z := by
    simp only [himp_eq]
    ac_rfl
  himp_sup_himp_inv_sup x y := by
    simp only [himp_eq, compl_sup, compl_compl]
    have h1 : (xᶜ ⊔ y) ⊔ (yᶜ ⊓ x) = ⊤ := by
      rw [sup_inf_left, sup_assoc xᶜ y yᶜ, sup_compl_eq_top, sup_top_eq, top_inf_eq,
        sup_right_comm, compl_sup_eq_top, top_sup_eq]
    rw [h1, sup_top_eq]

/-- Canonical `R0Algebra` instance on `Bool`. -/
instance instR0AlgebraBool : R0Algebra Bool :=
  BooleanAlgebra.toR0Algebra Bool

/-- The canonical $6$-element linearly ordered non-Boolean $R_0$-algebra
$0 < a < b < c < d < 1$ (Wang 1999; Pei 2003). -/
inductive R0SixChain : Type
  /-- Least element `0`. -/
  | zero : R0SixChain
  /-- Atom `a` with `0 < a < b`. -/
  | a : R0SixChain
  /-- Element `b` with `a < b < c`. -/
  | b : R0SixChain
  /-- Element `c = ¬b` with `b < c < d`. -/
  | c : R0SixChain
  /-- Coatom `d = ¬a` with `c < d < 1`. -/
  | d : R0SixChain
  /-- Greatest element `1`. -/
  | one : R0SixChain
  deriving DecidableEq, Repr

namespace R0SixChain

/-- Equivalence between `R0SixChain` and `Fin 6` preserving the chain order
$0 < a < b < c < d < 1$. -/
@[expose] def toFinEquiv : R0SixChain ≃ Fin 6 where
  toFun
    | .zero => 0
    | .a => 1
    | .b => 2
    | .c => 3
    | .d => 4
    | .one => 5
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
    | ⟨4, _⟩ => .d
    | ⟨5, _⟩ => .one
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance on `R0SixChain` transported from `Fin 6`. -/
instance instFintype : Fintype R0SixChain :=
  Fintype.ofEquiv (Fin 6) toFinEquiv.symm

/-- Linear order on `R0SixChain` ($0 < a < b < c < d < 1$). -/
instance instLinearOrder : LinearOrder R0SixChain :=
  LinearOrder.lift' toFinEquiv toFinEquiv.injective

/-- Bounded order on `R0SixChain` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder R0SixChain where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

/-- `R0SixChain` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial R0SixChain :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Order-reversing involution on `R0SixChain`: $\neg 0 = 1, \neg a = d, \neg b = c$. -/
@[expose] def invTable : R0SixChain → R0SixChain
  | .zero => .one
  | .a => .d
  | .b => .c
  | .c => .b
  | .d => .a
  | .one => .zero

/-- Implication operation $x \to y$ on `R0SixChain`. -/
@[expose] def impTable : R0SixChain → R0SixChain → R0SixChain
  | .zero, _ => .one
  | .a, .zero => .d
  | .a, _ => .one
  | .b, .zero => .c
  | .b, .a => .c
  | .b, _ => .one
  | .c, .zero => .b
  | .c, .a => .b
  | .c, .b => .b
  | .c, _ => .one
  | .d, .zero => .a
  | .d, .a => .a
  | .d, .b => .b
  | .d, .c => .c
  | .d, _ => .one
  | .one, y => y

/-- Heyting-type implication instance on `R0SixChain` given by `impTable`. -/
instance instHImp : HImp R0SixChain where
  himp := impTable

/-- Canonical `R0Algebra` instance on `R0SixChain`. -/
instance instR0Algebra : R0Algebra R0SixChain where
  inv := invTable
  inv_antitone x y := by fin_cases x <;> fin_cases y <;> decide
  inv_inv x := by fin_cases x <;> rfl
  himp_inv_inv x y := by fin_cases x <;> fin_cases y <;> rfl
  top_himp x := by fin_cases x <;> rfl
  himp_inf_himp_himp x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  himp_himp_comm x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  himp_sup x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  himp_sup_himp_inv_sup x y := by fin_cases x <;> fin_cases y <;> rfl

/-- `R0SixChain` is not a Boolean algebra: the element `a` is not complemented by `¬a = d`. -/
theorem not_isCompl_a : ¬ IsCompl a (InvolutionLattice.inv a) := by
  intro h
  have hbot : a ⊓ InvolutionLattice.inv a = ⊥ := h.inf_eq_bot
  exact absurd hbot (by decide)

end R0SixChain

end StandardModels
