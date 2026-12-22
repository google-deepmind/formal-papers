/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.PFilter

/-!
# Pseudocomplemented Lattices and Dense Elements

This module formalizes pseudocomplemented bounded lattices, their equational and order-theoretic
calculus (Balbes--Dwinger), the canonical filter of dense elements, bridges from `BooleanAlgebra`
and `HeytingAlgebra`, and separating finite witnesses.

Deliberately, the conversions `PaperLib.BooleanAlgebra.toPseudocomplementedLattice` and
`PaperLib.HeytingAlgebra.toPseudocomplementedLattice` are marked `@[instance_reducible] def` rather
than global instances so that pseudocomplemented lattice structures never create typeclass diamonds
with `BooleanAlgebra` or `HeytingAlgebra` on the same carrier.

## Main declarations

- `PaperLib.PseudocomplementedLattice`, `PaperLib.PseudocomplementedLattice.ext`: Typeclass of
  bounded lattices equipped with a unary pseudocomplement `pcompl` satisfying `(x ⊓ y)*` absorption
  and boundary conditions `⊥* = ⊤`, `⊤* = ⊥`, together with order-determined extensionality.
- Equational and order calculus: `PaperLib.PseudocomplementedLattice.inf_pcompl_self`,
  `PaperLib.PseudocomplementedLattice.pcompl_inf_self`,
  `PaperLib.PseudocomplementedLattice.le_pcompl_iff_inf_eq_bot`,
  `PaperLib.PseudocomplementedLattice.le_pcompl_comm`,
  `PaperLib.PseudocomplementedLattice.pcompl_antitone`,
  `PaperLib.PseudocomplementedLattice.le_pcompl_pcompl`,
  `PaperLib.PseudocomplementedLattice.pcompl_pcompl_pcompl`,
  `PaperLib.PseudocomplementedLattice.pcompl_sup` (`(x ⊔ y)* = x* ⊓ y*`, without distributivity),
  `PaperLib.PseudocomplementedLattice.pcompl_sup_pcompl`,
  `PaperLib.PseudocomplementedLattice.pcompl_eq_bot_of_le`, and
  `PaperLib.PseudocomplementedLattice.pcompl_inf_eq_bot`.
- Dense elements: `PaperLib.PseudocomplementedLattice.IsDense`,
  `PaperLib.PseudocomplementedLattice.denseSet`,
  `PaperLib.PseudocomplementedLattice.densePFilter`,
  `PaperLib.PseudocomplementedLattice.isDense_top`,
  `PaperLib.PseudocomplementedLattice.isDense_sup_pcompl`,
  `PaperLib.PseudocomplementedLattice.IsDense.mono`, and
  `PaperLib.PseudocomplementedLattice.IsDense.inf`.
- Canonical bridges and witnesses: `PaperLib.BooleanAlgebra.toPseudocomplementedLattice`,
  `PaperLib.HeytingAlgebra.toPseudocomplementedLattice`,
  `PaperLib.PseudocomplementedLattice.isDense_bool_iff`, and
  `PaperLib.PseudocomplementedLattice.exists_isDense_ne_top_finThree`.

## References

- Raymond Balbes and Philip Dwinger, *Distributive Lattices*, University of Missouri Press, 1974,
  ISBN 0-8262-0163-6.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.
- William H. Cornish, *Congruences on distributive pseudocomplemented lattices*, Bulletin of the
  Australian Mathematical Society, 1973, `doi:10.1017/s0004972700042404`.
* Juan Manuel Cornejo, Andrés Gallardo, Ignacio Viglizzo, *A Categorial Equivalence for
  semi-Nelson algebras*, arXiv:2007.14459 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Definition and order-determined extensionality -/

/-- A **pseudocomplemented lattice** is a bounded lattice equipped with a unary pseudocomplement
operation `pcompl` ($x^*$) satisfying $x \wedge (x \wedge y)^* = x \wedge y^*$, $\bot^* = \top$,
and $\top^* = \bot$. -/
class PseudocomplementedLattice (A : Type*) where
  /-- The underlying lattice structure. -/
  [toLattice : Lattice A]
  /-- The underlying bounded order structure. -/
  [toBoundedOrder : BoundedOrder A]
  /-- The unary pseudocomplement operation $x \mapsto x^*$. -/
  pcompl : A → A
  /-- Absorption axiom: $x \wedge (x \wedge y)^* = x \wedge y^*$. -/
  inf_inf_pcompl : ∀ x y : A, x ⊓ pcompl (x ⊓ y) = x ⊓ pcompl y
  /-- Boundary value at the bottom element: $\bot^* = \top$. -/
  pcompl_bot : pcompl ⊥ = ⊤
  /-- Boundary value at the top element: $\top^* = \bot$. -/
  pcompl_top : pcompl ⊤ = ⊥

attribute [instance_reducible, scoped instance] PseudocomplementedLattice.toLattice
  PseudocomplementedLattice.toBoundedOrder

namespace PseudocomplementedLattice

section Basic

variable {A : Type*} [PseudocomplementedLattice A]

/-- Meet of an element with its pseudocomplement is bottom: $x \wedge x^* = \bot$. -/
@[simp, grind =]
theorem inf_pcompl_self (x : A) : x ⊓ pcompl x = ⊥ := by
  have h := inf_inf_pcompl x ⊤
  rwa [inf_top_eq, pcompl_top, inf_bot_eq] at h

/-- Meet of a pseudocomplement with the element is bottom: $x^* \wedge x = \bot$. -/
@[simp, grind =]
theorem pcompl_inf_self (x : A) : pcompl x ⊓ x = ⊥ := by
  rw [inf_comm, inf_pcompl_self]

/-- Left-disjointness characterizes comparison with a pseudocomplement:
$x \le y^* \iff x \wedge y = \bot$. -/
theorem le_pcompl_iff_inf_eq_bot {x y : A} : x ≤ pcompl y ↔ x ⊓ y = ⊥ := by
  constructor
  · intro h
    rw [← le_bot_iff]
    exact le_trans (inf_le_inf_right y h) (pcompl_inf_self y).le
  · intro h
    have h1 := inf_inf_pcompl x y
    rw [h, pcompl_bot, inf_top_eq] at h1
    exact inf_eq_left.mp h1.symm

/-- Disjointness implication: $x \wedge y = \bot$ implies $x \le y^*$. -/
theorem le_pcompl_of_inf_eq_bot {x y : A} (h : x ⊓ y = ⊥) : x ≤ pcompl y :=
  le_pcompl_iff_inf_eq_bot.mpr h

/-- Symmetry of comparison with a pseudocomplement: $x \le y^* \iff y \le x^*$. -/
theorem le_pcompl_comm {x y : A} : x ≤ pcompl y ↔ y ≤ pcompl x := by
  rw [le_pcompl_iff_inf_eq_bot, inf_comm, le_pcompl_iff_inf_eq_bot]

/-- Antitonicity of the pseudocomplement operation: $a \le b$ implies $b^* \le a^*$. -/
theorem pcompl_anti {a b : A} (hab : a ≤ b) : pcompl b ≤ pcompl a := by
  apply le_pcompl_of_inf_eq_bot
  apply le_bot_iff.mp
  calc
    pcompl b ⊓ a ≤ pcompl b ⊓ b := inf_le_inf_left (pcompl b) hab
    _ = ⊥ := pcompl_inf_self b

/-- Antitonicity of `pcompl` as an `Antitone` predicate. -/
theorem pcompl_antitone : Antitone (@pcompl A _) :=
  fun _ _ h ↦ pcompl_anti h

/-- Every element lies below its double pseudocomplement: $x \le x^{**}$. -/
theorem le_pcompl_pcompl (x : A) : x ≤ pcompl (pcompl x) :=
  le_pcompl_of_inf_eq_bot (inf_pcompl_self x)

/-- Triple pseudocomplement simplifies to a single pseudocomplement: $x^{***} = x^*$. -/
@[simp, grind =]
theorem pcompl_pcompl_pcompl (x : A) : pcompl (pcompl (pcompl x)) = pcompl x :=
  le_antisymm (pcompl_anti (le_pcompl_pcompl x)) (le_pcompl_pcompl (pcompl x))

/-- Glivenko--Frink identity without distributivity: $(x \vee y)^* = x^* \wedge y^*$. -/
@[simp, grind =]
theorem pcompl_sup (x y : A) : pcompl (x ⊔ y) = pcompl x ⊓ pcompl y := by
  apply le_antisymm
  · exact le_inf (pcompl_anti le_sup_left) (pcompl_anti le_sup_right)
  · rw [le_pcompl_iff_inf_eq_bot, inf_comm, ← le_pcompl_iff_inf_eq_bot]
    refine sup_le ?_ ?_
    · rw [le_pcompl_comm]; exact inf_le_left
    · rw [le_pcompl_comm]; exact inf_le_right

/-- Pseudocomplement of $x \vee x^*$ vanishes unconditionally: $(x \vee x^*)^* = \bot$. -/
@[grind =]
theorem pcompl_sup_pcompl (x : A) : pcompl (x ⊔ pcompl x) = ⊥ := by
  rw [pcompl_sup, inf_pcompl_self]

/-- Dual pseudocomplement bound on meets: $x^* \vee y^* \le (x \wedge y)^*$. -/
theorem sup_pcompl_le_pcompl_inf (x y : A) : pcompl x ⊔ pcompl y ≤ pcompl (x ⊓ y) :=
  sup_le (pcompl_anti inf_le_left) (pcompl_anti inf_le_right)

/-- Upward closure of vanishing pseudocomplement: $x \le y$ and $x^* = \bot$ imply $y^* = \bot$. -/
theorem pcompl_eq_bot_of_le {x y : A} (hxy : x ≤ y) (hx : pcompl x = ⊥) : pcompl y = ⊥ :=
  le_bot_iff.mp (hx ▸ pcompl_anti hxy)

/-- Meet closure of vanishing pseudocomplement without distributivity:
$x^* = \bot$ and $y^* = \bot$ imply $(x \wedge y)^* = \bot$. -/
theorem pcompl_inf_eq_bot {x y : A} (hx : pcompl x = ⊥) (hy : pcompl y = ⊥) :
    pcompl (x ⊓ y) = ⊥ := by
  rw [← le_bot_iff, ← hx]
  apply le_pcompl_of_inf_eq_bot
  rw [← le_bot_iff, ← hy]
  apply le_pcompl_of_inf_eq_bot
  calc
    (pcompl (x ⊓ y) ⊓ x) ⊓ y = pcompl (x ⊓ y) ⊓ (x ⊓ y) := inf_assoc _ _ _
    _ = ⊥ := pcompl_inf_self (x ⊓ y)

end Basic

/-- Two `PseudocomplementedLattice` structures on the same carrier coincide whenever their
underlying order relations agree pointwise. -/
@[ext]
theorem ext {A : Type*} :
    ∀ {P₁ P₂ : PseudocomplementedLattice A},
      (∀ x y : A, @LE.le A P₁.toLattice.toLE x y ↔ @LE.le A P₂.toLattice.toLE x y) → P₁ = P₂
  | { toLattice := l₁, toBoundedOrder := b₁, pcompl := f₁,
      inf_inf_pcompl := h₁, pcompl_bot := hb₁, pcompl_top := ht₁ },
    { toLattice := l₂, toBoundedOrder := b₂, pcompl := f₂,
      inf_inf_pcompl := h₂, pcompl_bot := hb₂, pcompl_top := ht₂ }, hle => by
    have hl : l₁ = l₂ := Lattice.ext hle
    subst hl
    have hb : b₁ = b₂ := @Subsingleton.elim _ (@BoundedOrder.instSubsingleton A l₁.toPartialOrder)
      b₁ b₂
    subst hb
    let P₁ : PseudocomplementedLattice A := ⟨f₁, h₁, hb₁, ht₁⟩
    let P₂ : PseudocomplementedLattice A := ⟨f₂, h₂, hb₂, ht₂⟩
    have hf : f₁ = f₂ := by
      funext x
      apply @le_antisymm _ l₁.toPartialOrder
      · exact (@le_pcompl_of_inf_eq_bot A P₂ (f₁ x) x (@pcompl_inf_self A P₁ x))
      · exact (@le_pcompl_of_inf_eq_bot A P₁ (f₂ x) x (@pcompl_inf_self A P₂ x))
    subst hf
    rfl

/-! ### Dense elements and the dense filter -/

section Dense

variable {A : Type*} [PseudocomplementedLattice A]

/-- An element $a \in A$ of a pseudocomplemented lattice is **dense** if $a^* = \bot$. -/
@[expose]
def IsDense (a : A) : Prop :=
  pcompl a = ⊥

/-- Definitional unfolding of `PseudocomplementedLattice.IsDense`. -/
theorem isDense_def (a : A) : IsDense a = (pcompl a = ⊥) :=
  rfl

/-- Characterization of `PseudocomplementedLattice.IsDense`. -/
@[simp, grind =]
theorem isDense_iff {a : A} : IsDense a ↔ pcompl a = ⊥ :=
  Iff.rfl

variable (A) in
/-- The set $\mathcal{D}_s(A) = \{a \in A \mid a^* = \bot\}$ of all dense elements of `A`. -/
@[expose]
def denseSet : Set A :=
  {a : A | pcompl a = ⊥}

variable (A) in
/-- Definitional unfolding of `PseudocomplementedLattice.denseSet`. -/
theorem denseSet_def : denseSet A = {a : A | pcompl a = ⊥} :=
  rfl

/-- Membership characterization for `PseudocomplementedLattice.denseSet`. -/
@[simp, grind =]
theorem mem_denseSet_iff {a : A} : a ∈ denseSet A ↔ pcompl a = ⊥ :=
  Iff.rfl

/-- Membership in `denseSet A` in terms of `IsDense`. -/
theorem mem_denseSet_iff_isDense {a : A} : a ∈ denseSet A ↔ IsDense a :=
  Iff.rfl

/-- The greatest element $\top$ is dense. -/
theorem isDense_top : IsDense (⊤ : A) :=
  pcompl_top

/-- Every element of the form $x \vee x^*$ is dense. -/
theorem isDense_sup_pcompl (x : A) : IsDense (x ⊔ pcompl x) :=
  pcompl_sup_pcompl x

/-- Density is upward closed. -/
theorem IsDense.mono {x y : A} (hxy : x ≤ y) (hx : IsDense x) : IsDense y :=
  pcompl_eq_bot_of_le hxy hx

/-- Density is closed under binary meets. -/
theorem IsDense.inf {x y : A} (hx : IsDense x) (hy : IsDense y) : IsDense (x ⊓ y) :=
  pcompl_inf_eq_bot hx hy

variable (A) in
/-- The canonical order filter `Order.PFilter` of dense elements of a pseudocomplemented lattice
`A`. -/
@[expose]
def densePFilter : Order.PFilter A :=
  (Order.IsPFilter.of_def
    (F := denseSet A)
    ⟨⊤, isDense_top⟩
    (by
      intro x hx y hy
      exact ⟨x ⊓ y, IsDense.inf hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ IsDense.mono hxy hx)).toPFilter

/-- Membership characterization for `PseudocomplementedLattice.densePFilter`. -/
@[simp, grind =]
theorem mem_densePFilter_iff {a : A} : a ∈ densePFilter A ↔ pcompl a = ⊥ :=
  Iff.rfl

variable (A) in
/-- Underlying carrier set of `PseudocomplementedLattice.densePFilter`. -/
@[simp]
theorem coe_densePFilter :
    (densePFilter A : Set A) = denseSet A :=
  rfl

end Dense

end PseudocomplementedLattice

/-! ### Bridges from Boolean and Heyting algebras -/

namespace BooleanAlgebra

/-- Equip any `BooleanAlgebra` with its canonical `PseudocomplementedLattice` structure using
Boolean complementation $x^* = x^{\mathrm{c}}$. Defined as an `@[instance_reducible] def` rather
than a global instance to prevent diamonds with `HeytingAlgebra` on the same carrier. -/
@[expose, instance_reducible]
def toPseudocomplementedLattice (B : Type*) [BooleanAlgebra B] :
    PseudocomplementedLattice B where
  pcompl := compl
  inf_inf_pcompl x y := by
    rw [compl_inf]
    simp [inf_sup_left]
  pcompl_bot := compl_bot
  pcompl_top := compl_top

/-- Definitional formula for pseudocomplements in `BooleanAlgebra.toPseudocomplementedLattice`. -/
@[simp, grind =]
theorem pcompl_toPseudocomplementedLattice {B : Type*} [BooleanAlgebra B] (x : B) :
    @PseudocomplementedLattice.pcompl B (toPseudocomplementedLattice B) x = xᶜ :=
  rfl

end BooleanAlgebra

namespace HeytingAlgebra

/-- Equip any `HeytingAlgebra` with its canonical `PseudocomplementedLattice` structure using the
Heyting pseudocomplement $x^* = x^{\mathrm{c}}$. Defined as an `@[instance_reducible] def` rather
than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toPseudocomplementedLattice (H : Type*) [HeytingAlgebra H] :
    PseudocomplementedLattice H where
  pcompl := compl
  inf_inf_pcompl x y := by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      calc
        (x ⊓ (x ⊓ y)ᶜ) ⊓ y = (x ⊓ y) ⊓ (x ⊓ y)ᶜ := by rw [inf_right_comm]
        _ = ⊥ := inf_compl_eq_bot
    · exact inf_le_inf_left x (compl_le_compl inf_le_right)
  pcompl_bot := compl_bot
  pcompl_top := compl_top

/-- Definitional formula for pseudocomplements in `HeytingAlgebra.toPseudocomplementedLattice`. -/
@[simp, grind =]
theorem pcompl_toPseudocomplementedLattice {H : Type*} [HeytingAlgebra H] (x : H) :
    @PseudocomplementedLattice.pcompl H (toPseudocomplementedLattice H) x = xᶜ :=
  rfl

end HeytingAlgebra

/-! ### Finite separating witnesses -/

namespace PseudocomplementedLattice

/-- In a Boolean algebra viewed as a pseudocomplemented lattice, the only dense element is
$\top$. -/
theorem isDense_bool_iff (x : Bool) :
    @IsDense Bool (BooleanAlgebra.toPseudocomplementedLattice Bool) x ↔ x = true := by
  let _ := BooleanAlgebra.toPseudocomplementedLattice Bool
  cases x <;> simp [isDense_iff]

/-- Separating witness on the three-element Heyting chain `Fin 3`: unlike Boolean algebras, a
pseudocomplemented Heyting chain can admit a dense element strictly below $\top$. -/
theorem exists_isDense_ne_top_finThree :
    ∃ x : Fin 3,
      @IsDense (Fin 3) (HeytingAlgebra.toPseudocomplementedLattice (Fin 3)) x ∧ x ≠ ⊤ := by
  let _ := HeytingAlgebra.toPseudocomplementedLattice (Fin 3)
  refine ⟨1, ?_, by decide⟩
  rw [IsDense, HeytingAlgebra.pcompl_toPseudocomplementedLattice]
  decide

end PseudocomplementedLattice

end PaperLib
