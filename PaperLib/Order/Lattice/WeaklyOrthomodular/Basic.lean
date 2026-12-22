module

public import PaperLib.Order.Lattice.InvolutionKleeneLattice

/-!
# Weakly Orthomodular and Dually Weakly Orthomodular Lattices

This module develops the foundational theory of weakly orthomodular and dually weakly orthomodular
lattices (Chajda–Länger 2018), which relax orthomodular lattices by omitting both antitonicity
and involutivity of the unary operation while retaining the lattice identity
$(x \sqcap y) \sqcup (x \sqcap (x \sqcap y)') = x$ or its order dual
$(x \sqcup y) \sqcap (x \sqcup (x \sqcup y)') = x$.

## Main declarations

- `PaperLib.IsWeaklyOrthomodular`, `PaperLib.IsDuallyWeaklyOrthomodular`,
  `PaperLib.IsComplementation`: unbundled predicates on a unary operation $c : L \to L$ over a
  lattice `L`, together with order-implication equivalences
  (`PaperLib.isWeaklyOrthomodular_iff_le_imp`, `PaperLib.isDuallyWeaklyOrthomodular_iff_le_imp`)
  and order-duality transfer lemmas (`PaperLib.isWeaklyOrthomodular_toDual_iff`,
  `PaperLib.isDuallyWeaklyOrthomodular_toDual_iff`).
- `PaperLib.IsWeaklyOrthomodular.existsUnique_isGreatest`,
  `PaperLib.IsWeaklyOrthomodular.sup_compl_eq_top`, `PaperLib.IsWeaklyOrthomodular.compl_bot`,
  `PaperLib.IsDuallyWeaklyOrthomodular.existsUnique_isLeast`,
  `PaperLib.IsDuallyWeaklyOrthomodular.inf_compl_eq_bot`,
  `PaperLib.IsDuallyWeaklyOrthomodular.compl_top`: canonical extremal elements and complement
  identities on nonempty (dually) weakly orthomodular lattices.
- `PaperLib.IsWeaklyOrthomodularLattice`, `PaperLib.IsDuallyWeaklyOrthomodularLattice`: bundled
  `Prop` mixins over `[Lattice L] [Compl L]`, with constructors,
  `PaperLib.IsWeaklyOrthomodularLattice.topElem` /
  `PaperLib.IsDuallyWeaklyOrthomodularLattice.botElem`,
  `PaperLib.IsWeaklyOrthomodularLattice.toOrderTop` /
  `PaperLib.IsDuallyWeaklyOrthomodularLattice.toOrderBot`, and
  `PaperLib.IsWeaklyOrthomodularLattice.toBoundedOrder`.
- `PaperLib.BooleanAlgebra.toIsWeaklyOrthomodularLattice`,
  `PaperLib.BooleanAlgebra.toIsDuallyWeaklyOrthomodularLattice`,
  `PaperLib.OrthomodularLattice.isWeaklyOrthomodular_inv`,
  `PaperLib.OrthomodularLattice.isDuallyWeaklyOrthomodular_inv`: canonical bridges from Boolean
  algebras and orthomodular lattices.
- `PaperLib.IsWeaklyOrthomodularLattice.exists_nontrivial`,
  `PaperLib.exists_isWeaklyOrthomodular_not_isDuallyWeaklyOrthomodular`,
  `PaperLib.exists_isDuallyWeaklyOrthomodular_not_isWeaklyOrthomodular`,
  `PaperLib.exists_isComplementation_not_weakly_not_duallyWeakly`: concrete nontrivial
  non-vacuity and sharpness witnesses.

## References

- I. Chajda and H. Länger, *Weakly Orthomodular and Dually Weakly Orthomodular Lattices*,
  Order **35** (2018), 527–540, `doi:10.1007/s11083-017-9448-x`.
- L. Beran, *Orthomodular Lattices*, Mathematics and Its Applications **18**, D. Reidel
  Publishing Company, Dordrecht, 1985, `doi:10.1007/978-94-009-5215-7`.
* Ivan Chajda, Helmut Länger, *Implication in weakly and dually weakly orthomodular lattices*,
  arXiv:2208.03759 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section UnbundledPredicates

variable {L : Type*} [Lattice L]

/-- A unary operation $c : L \to L$ on a lattice `L` is *weakly orthomodular* if it satisfies the
identity $(x \sqcap y) \sqcup (x \sqcap c(x \sqcap y)) = x$ for all $x, y \in L$. -/
@[expose] def IsWeaklyOrthomodular (c : L → L) : Prop :=
  ∀ x y : L, (x ⊓ y) ⊔ (x ⊓ c (x ⊓ y)) = x

/-- Definitional expansion of `IsWeaklyOrthomodular`. -/
lemma isWeaklyOrthomodular_def (c : L → L) :
    IsWeaklyOrthomodular c = ∀ x y : L, (x ⊓ y) ⊔ (x ⊓ c (x ⊓ y)) = x :=
  rfl

/-- Logical equivalence unfolding `IsWeaklyOrthomodular`. -/
@[grind =]
lemma isWeaklyOrthomodular_iff {c : L → L} :
    IsWeaklyOrthomodular c ↔ ∀ x y : L, (x ⊓ y) ⊔ (x ⊓ c (x ⊓ y)) = x :=
  Iff.rfl

/-- A unary operation $c : L \to L$ on a lattice `L` is *dually weakly orthomodular* if it
satisfies the identity $(x \sqcup y) \sqcap (x \sqcup c(x \sqcup y)) = x$ for all $x, y \in L$. -/
@[expose] def IsDuallyWeaklyOrthomodular (c : L → L) : Prop :=
  ∀ x y : L, (x ⊔ y) ⊓ (x ⊔ c (x ⊔ y)) = x

/-- Definitional expansion of `IsDuallyWeaklyOrthomodular`. -/
lemma isDuallyWeaklyOrthomodular_def (c : L → L) :
    IsDuallyWeaklyOrthomodular c = ∀ x y : L, (x ⊔ y) ⊓ (x ⊔ c (x ⊔ y)) = x :=
  rfl

/-- Logical equivalence unfolding `IsDuallyWeaklyOrthomodular`. -/
@[grind =]
lemma isDuallyWeaklyOrthomodular_iff {c : L → L} :
    IsDuallyWeaklyOrthomodular c ↔ ∀ x y : L, (x ⊔ y) ⊓ (x ⊔ c (x ⊔ y)) = x :=
  Iff.rfl

/-- A unary operation $c : L \to L$ on a bounded lattice `L` is a *complementation* if every
element $x \in L$ satisfies $x \sqcup c(x) = \top$ and $x \sqcap c(x) = \bot$. -/
@[expose] def IsComplementation [BoundedOrder L] (c : L → L) : Prop :=
  (∀ x : L, x ⊔ c x = ⊤) ∧ (∀ x : L, x ⊓ c x = ⊥)

/-- Definitional expansion of `IsComplementation`. -/
lemma isComplementation_def [BoundedOrder L] (c : L → L) :
    IsComplementation c = ((∀ x : L, x ⊔ c x = ⊤) ∧ (∀ x : L, x ⊓ c x = ⊥)) :=
  rfl

/-- Logical equivalence unfolding `IsComplementation`. -/
@[grind =]
lemma isComplementation_iff [BoundedOrder L] {c : L → L} :
    IsComplementation c ↔ (∀ x : L, x ⊔ c x = ⊤) ∧ (∀ x : L, x ⊓ c x = ⊥) :=
  Iff.rfl

/-- Weak orthomodularity of $c$ is equivalent to the order implication
$x \le y \implies y = x \sqcup (y \sqcap c(x))$. -/
theorem isWeaklyOrthomodular_iff_le_imp {c : L → L} :
    IsWeaklyOrthomodular c ↔ ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ c x) := by
  refine ⟨fun hc x y hxy ↦ ?_, fun hc x y ↦ (hc inf_le_left).symm⟩
  have hid := hc y x
  rwa [inf_eq_right.mpr hxy, eq_comm] at hid

/-- Dual weak orthomodularity of $c$ is equivalent to the order implication
$x \le y \implies x = y \sqcap (x \sqcup c(y))$. -/
theorem isDuallyWeaklyOrthomodular_iff_le_imp {c : L → L} :
    IsDuallyWeaklyOrthomodular c ↔ ∀ ⦃x y : L⦄, x ≤ y → x = y ⊓ (x ⊔ c y) := by
  refine ⟨fun hc x y hxy ↦ ?_, fun hc x y ↦ (hc le_sup_left).symm⟩
  have hid := hc x y
  rwa [sup_eq_right.mpr hxy, eq_comm] at hid

end UnbundledPredicates

section OrderDualityAndBounds

variable {L : Type*} [Lattice L]

/-- Passing to the order dual turns dual weak orthomodularity into weak orthomodularity. -/
theorem isWeaklyOrthomodular_toDual_iff (c : L → L) :
    IsWeaklyOrthomodular (fun x : Lᵒᵈ ↦ OrderDual.toDual (c (OrderDual.ofDual x))) ↔
      IsDuallyWeaklyOrthomodular c := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact congrArg OrderDual.ofDual (h (OrderDual.toDual x) (OrderDual.toDual y))
  · exact congrArg OrderDual.toDual (h (OrderDual.ofDual x) (OrderDual.ofDual y))

/-- Passing to the order dual turns weak orthomodularity into dual weak orthomodularity. -/
theorem isDuallyWeaklyOrthomodular_toDual_iff (c : L → L) :
    IsDuallyWeaklyOrthomodular (fun x : Lᵒᵈ ↦ OrderDual.toDual (c (OrderDual.ofDual x))) ↔
      IsWeaklyOrthomodular c := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact congrArg OrderDual.ofDual (h (OrderDual.toDual x) (OrderDual.toDual y))
  · exact congrArg OrderDual.toDual (h (OrderDual.ofDual x) (OrderDual.ofDual y))

/-- If $c$ is weakly orthomodular on `L`, its order-dual conjugate is dually weakly orthomodular
on `Lᵒᵈ`. -/
theorem IsWeaklyOrthomodular.toDual {c : L → L} (hc : IsWeaklyOrthomodular c) :
    IsDuallyWeaklyOrthomodular (fun x : Lᵒᵈ ↦ OrderDual.toDual (c (OrderDual.ofDual x))) :=
  (isDuallyWeaklyOrthomodular_toDual_iff c).mpr hc

/-- If $c$ is dually weakly orthomodular on `L`, its order-dual conjugate is weakly orthomodular
on `Lᵒᵈ`. -/
theorem IsDuallyWeaklyOrthomodular.toDual {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    IsWeaklyOrthomodular (fun x : Lᵒᵈ ↦ OrderDual.toDual (c (OrderDual.ofDual x))) :=
  (isWeaklyOrthomodular_toDual_iff c).mpr hc

namespace IsWeaklyOrthomodular

/-- In a weakly orthomodular lattice $(L, \sqcup, \sqcap, c)$, every element $y \in L$ lies below
$x \sqcup c(x)$ for every $x \in L$. -/
theorem le_sup_self {c : L → L} (hc : IsWeaklyOrthomodular c) (x y : L) :
    y ≤ x ⊔ c x := by
  have hsup : x ⊔ y = x ⊔ ((x ⊔ y) ⊓ c x) :=
    (isWeaklyOrthomodular_iff_le_imp.mp hc) le_sup_left
  calc
    y ≤ x ⊔ y := le_sup_right
    _ = x ⊔ ((x ⊔ y) ⊓ c x) := hsup
    _ ≤ x ⊔ c x := sup_le_sup_left inf_le_right x

/-- In a weakly orthomodular lattice $(L, \sqcup, \sqcap, c)$, $x \sqcup c(x)$ is independent of
$x \in L$. -/
theorem sup_self_eq {c : L → L} (hc : IsWeaklyOrthomodular c) (x y : L) :
    x ⊔ c x = y ⊔ c y :=
  le_antisymm (hc.le_sup_self y (x ⊔ c x)) (hc.le_sup_self x (y ⊔ c y))

/-- Every nonempty weakly orthomodular lattice has a unique greatest element. -/
theorem existsUnique_isGreatest [Nonempty L] {c : L → L} (hc : IsWeaklyOrthomodular c) :
    ∃! t : L, ∀ y : L, y ≤ t := by
  obtain ⟨x₀⟩ := ‹Nonempty L›
  exact ⟨x₀ ⊔ c x₀, fun y ↦ hc.le_sup_self x₀ y, fun t ht ↦
    le_antisymm (hc.le_sup_self x₀ t) (ht (x₀ ⊔ c x₀))⟩

/-- In a weakly orthomodular lattice with a greatest element $\top$, $x \sqcup c(x) = \top$ for
every $x \in L$. -/
theorem sup_compl_eq_top [OrderTop L] {c : L → L} (hc : IsWeaklyOrthomodular c) (x : L) :
    x ⊔ c x = ⊤ :=
  top_unique (hc.le_sup_self x ⊤)

/-- In a bounded weakly orthomodular lattice, $c(\bot) = \top$. -/
theorem compl_bot [BoundedOrder L] {c : L → L} (hc : IsWeaklyOrthomodular c) :
    c ⊥ = ⊤ := by
  simpa only [bot_sup_eq] using hc.sup_compl_eq_top ⊥

end IsWeaklyOrthomodular

namespace IsDuallyWeaklyOrthomodular

/-- In a dually weakly orthomodular lattice $(L, \sqcup, \sqcap, c)$, $x \sqcap c(x)$ lies below
every element $y \in L$. -/
theorem inf_self_le {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) (x y : L) :
    x ⊓ c x ≤ y :=
  hc.toDual.le_sup_self (OrderDual.toDual x) (OrderDual.toDual y)

/-- In a dually weakly orthomodular lattice $(L, \sqcup, \sqcap, c)$, $x \sqcap c(x)$ is independent
of $x \in L$. -/
theorem inf_self_eq {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) (x y : L) :
    x ⊓ c x = y ⊓ c y :=
  le_antisymm (hc.inf_self_le x (y ⊓ c y)) (hc.inf_self_le y (x ⊓ c x))

/-- Every nonempty dually weakly orthomodular lattice has a unique smallest element. -/
theorem existsUnique_isLeast [Nonempty L] {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    ∃! b : L, ∀ y : L, b ≤ y := by
  obtain ⟨x₀⟩ := ‹Nonempty L›
  exact ⟨x₀ ⊓ c x₀, fun y ↦ hc.inf_self_le x₀ y, fun b hb ↦
    le_antisymm (hb (x₀ ⊓ c x₀)) (hc.inf_self_le x₀ b)⟩

/-- In a dually weakly orthomodular lattice with a smallest element $\bot$, $x \sqcap c(x) = \bot$
for every $x \in L$. -/
theorem inf_compl_eq_bot [OrderBot L] {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) (x : L) :
    x ⊓ c x = ⊥ :=
  bot_unique (hc.inf_self_le x ⊥)

/-- In a bounded dually weakly orthomodular lattice, $c(\top) = \bot$. -/
theorem compl_top [BoundedOrder L] {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    c ⊤ = ⊥ := by
  simpa only [top_inf_eq] using hc.inf_compl_eq_bot ⊤

end IsDuallyWeaklyOrthomodular

end OrderDualityAndBounds

section MixinClasses

/-- A lattice `L` with a unary operation `ᶜ` is *weakly orthomodular* if it satisfies
$(x \sqcap y) \sqcup (x \sqcap (x \sqcap y)^{\mathrm{c}}) = x$ for all $x, y \in L$. -/
class IsWeaklyOrthomodularLattice (L : Type*) [Lattice L] [Compl L] : Prop where
  /-- Weak orthomodularity identity:
  $(x \sqcap y) \sqcup (x \sqcap (x \sqcap y)^{\mathrm{c}}) = x$. -/
  sup_inf_compl : ∀ x y : L, (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ) = x

/-- A lattice `L` with a unary operation `ᶜ` is *dually weakly orthomodular* if it satisfies
$(x \sqcup y) \sqcap (x \sqcup (x \sqcup y)^{\mathrm{c}}) = x$ for all $x, y \in L$. -/
class IsDuallyWeaklyOrthomodularLattice (L : Type*) [Lattice L] [Compl L] : Prop where
  /-- Dual weak orthomodularity identity
  $(x \sqcup y) \sqcap (x \sqcup (x \sqcup y)^{\mathrm{c}}) = x$. -/
  inf_sup_compl : ∀ x y : L, (x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ) = x

namespace IsWeaklyOrthomodularLattice

/-- Construct `IsWeaklyOrthomodularLattice L` from the order implication
$x \le y \implies y = x \sqcup (y \sqcap x^{\mathrm{c}})$. -/
theorem ofLeImp {L : Type*} [Lattice L] [Compl L]
    (h : ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) : IsWeaklyOrthomodularLattice L where
  sup_inf_compl _ _ := (h inf_le_left).symm

/-- Construct `IsWeaklyOrthomodularLattice L` from `IsWeaklyOrthomodular Compl.compl`. -/
theorem ofIsWeaklyOrthomodular {L : Type*} [Lattice L] [Compl L]
    (h : IsWeaklyOrthomodular (Compl.compl : L → L)) : IsWeaklyOrthomodularLattice L where
  sup_inf_compl := h

section TopElemDefs

variable (L : Type*) [Lattice L] [Compl L] [Nonempty L]

/-- Canonical greatest element $1 = x_0 \sqcup x_0^{\mathrm{c}}$ of a nonempty weakly
orthomodular lattice. -/
@[expose] noncomputable def topElem : L :=
  let x₀ := Classical.arbitrary L
  x₀ ⊔ x₀ᶜ

/-- Definitional unfolding of `IsWeaklyOrthomodularLattice.topElem`. -/
lemma topElem_def :
    topElem L = Classical.arbitrary L ⊔ (Classical.arbitrary L)ᶜ :=
  rfl

end TopElemDefs

variable {L : Type*} [Lattice L] [Compl L] [IsWeaklyOrthomodularLattice L]

/-- Every `IsWeaklyOrthomodularLattice` satisfies `IsWeaklyOrthomodular Compl.compl`. -/
theorem isWeaklyOrthomodular : IsWeaklyOrthomodular (Compl.compl : L → L) :=
  sup_inf_compl

/-- Order-implication form of the weak orthomodular law:
$x \le y \implies y = x \sqcup (y \sqcap x^{\mathrm{c}})$. -/
theorem orthomodular {x y : L} (h : x ≤ y) : y = x ⊔ (y ⊓ xᶜ) :=
  isWeaklyOrthomodular_iff_le_imp.mp isWeaklyOrthomodular h

/-- Every element of a nonempty weakly orthomodular lattice lies below `topElem L`. -/
theorem le_topElem [Nonempty L] (x : L) : x ≤ topElem L :=
  isWeaklyOrthomodular.le_sup_self (Classical.arbitrary L) x

/-- In a nonempty weakly orthomodular lattice, $x \sqcup x^{\mathrm{c}} = \mathrm{topElem}\;L$
for every $x \in L$. -/
@[grind =]
theorem sup_compl_eq_topElem [Nonempty L] (x : L) : x ⊔ xᶜ = topElem L :=
  isWeaklyOrthomodular.sup_self_eq x (Classical.arbitrary L)

/-- When a nonempty weakly orthomodular lattice already carries `OrderTop L`, `topElem L` equals
`⊤`. -/
@[simp, grind =]
theorem topElem_eq_top [Nonempty L] [OrderTop L] : topElem L = (⊤ : L) :=
  top_unique (le_topElem ⊤)

/-- Canonical `OrderTop L` structure on any nonempty weakly orthomodular lattice. -/
@[expose, instance_reducible]
noncomputable def toOrderTop [Nonempty L] : OrderTop L where
  top := topElem L
  le_top := le_topElem

/-- In a weakly orthomodular lattice with `OrderTop L`, $x \sqcup x^{\mathrm{c}} = \top$ for all
$x \in L$. -/
@[simp, grind =]
theorem sup_compl_eq_top [OrderTop L] (x : L) : x ⊔ xᶜ = ⊤ :=
  isWeaklyOrthomodular.sup_compl_eq_top x

/-- In a bounded weakly orthomodular lattice, $\bot^{\mathrm{c}} = \top$. -/
@[simp, grind =]
theorem compl_bot [BoundedOrder L] : (⊥ : L)ᶜ = ⊤ :=
  isWeaklyOrthomodular.compl_bot

/-- In any weakly orthomodular lattice, $x \sqcup x^{\mathrm{c}} = y \sqcup y^{\mathrm{c}}$ for all
$x, y \in L$. -/
theorem sup_compl_eq (x y : L) : x ⊔ xᶜ = y ⊔ yᶜ :=
  isWeaklyOrthomodular.sup_self_eq x y

end IsWeaklyOrthomodularLattice

namespace IsDuallyWeaklyOrthomodularLattice

/-- Construct `IsDuallyWeaklyOrthomodularLattice L` from the order implication
$x \le y \implies x = y \sqcap (x \sqcup y^{\mathrm{c}})$. -/
theorem ofLeImp {L : Type*} [Lattice L] [Compl L]
    (h : ∀ ⦃x y : L⦄, x ≤ y → x = y ⊓ (x ⊔ yᶜ)) : IsDuallyWeaklyOrthomodularLattice L where
  inf_sup_compl _ _ := (h le_sup_left).symm

/-- Construct `IsDuallyWeaklyOrthomodularLattice L` from
`IsDuallyWeaklyOrthomodular Compl.compl`. -/
theorem ofIsDuallyWeaklyOrthomodular {L : Type*} [Lattice L] [Compl L]
    (h : IsDuallyWeaklyOrthomodular (Compl.compl : L → L)) :
    IsDuallyWeaklyOrthomodularLattice L where
  inf_sup_compl := h

section BotElemDefs

variable (L : Type*) [Lattice L] [Compl L] [Nonempty L]

/-- Canonical smallest element $0 = x_0 \sqcap x_0^{\mathrm{c}}$ of a nonempty dually weakly
orthomodular lattice. -/
@[expose] noncomputable def botElem : L :=
  let x₀ := Classical.arbitrary L
  x₀ ⊓ x₀ᶜ

/-- Definitional unfolding of `IsDuallyWeaklyOrthomodularLattice.botElem`. -/
lemma botElem_def :
    botElem L = Classical.arbitrary L ⊓ (Classical.arbitrary L)ᶜ :=
  rfl

end BotElemDefs

variable {L : Type*} [Lattice L] [Compl L] [IsDuallyWeaklyOrthomodularLattice L]

/-- Every `IsDuallyWeaklyOrthomodularLattice` satisfies `IsDuallyWeaklyOrthomodular Compl.compl`. -/
theorem isDuallyWeaklyOrthomodular : IsDuallyWeaklyOrthomodular (Compl.compl : L → L) :=
  inf_sup_compl

/-- Order-implication form of the dual weak orthomodular law:
$x \le y \implies x = y \sqcap (x \sqcup y^{\mathrm{c}})$. -/
theorem duallyOrthomodular {x y : L} (h : x ≤ y) : x = y ⊓ (x ⊔ yᶜ) :=
  isDuallyWeaklyOrthomodular_iff_le_imp.mp isDuallyWeaklyOrthomodular h

/-- `botElem L` lies below every element of a nonempty dually weakly orthomodular lattice. -/
theorem botElem_le [Nonempty L] (x : L) : botElem L ≤ x :=
  isDuallyWeaklyOrthomodular.inf_self_le (Classical.arbitrary L) x

/-- In a nonempty dually weakly orthomodular lattice,
$x \sqcap x^{\mathrm{c}} = \mathrm{botElem}\;L$ for every $x \in L$. -/
@[grind =]
theorem inf_compl_eq_botElem [Nonempty L] (x : L) : x ⊓ xᶜ = botElem L :=
  isDuallyWeaklyOrthomodular.inf_self_eq x (Classical.arbitrary L)

/-- When a nonempty dually weakly orthomodular lattice already carries `OrderBot L`, `botElem L`
equals `⊥`. -/
@[simp, grind =]
theorem botElem_eq_bot [Nonempty L] [OrderBot L] : botElem L = (⊥ : L) :=
  bot_unique (botElem_le ⊥)

/-- Canonical `OrderBot L` structure on any nonempty dually weakly orthomodular lattice. -/
@[expose, instance_reducible]
noncomputable def toOrderBot [Nonempty L] : OrderBot L where
  bot := botElem L
  bot_le := botElem_le

/-- In a dually weakly orthomodular lattice with `OrderBot L`, $x \sqcap x^{\mathrm{c}} = \bot$
for all $x \in L$. -/
@[simp, grind =]
theorem inf_compl_eq_bot [OrderBot L] (x : L) : x ⊓ xᶜ = ⊥ :=
  isDuallyWeaklyOrthomodular.inf_compl_eq_bot x

/-- In a bounded dually weakly orthomodular lattice, $\top^{\mathrm{c}} = \bot$. -/
@[simp, grind =]
theorem compl_top [BoundedOrder L] : (⊤ : L)ᶜ = ⊥ :=
  isDuallyWeaklyOrthomodular.compl_top

/-- In any dually weakly orthomodular lattice, $x \sqcap x^{\mathrm{c}} = y \sqcap y^{\mathrm{c}}$
for all $x, y \in L$. -/
theorem inf_compl_eq (x y : L) : x ⊓ xᶜ = y ⊓ yᶜ :=
  isDuallyWeaklyOrthomodular.inf_self_eq x y

end IsDuallyWeaklyOrthomodularLattice

namespace IsWeaklyOrthomodularLattice

/-- Every nonempty lattice that is both weakly and dually weakly orthomodular is bounded with
top `topElem L` and bottom `IsDuallyWeaklyOrthomodularLattice.botElem L`. -/
@[expose, instance_reducible]
noncomputable def toBoundedOrder {L : Type*} [Lattice L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L] [Nonempty L] :
    BoundedOrder L where
  __ := toOrderTop
  __ := IsDuallyWeaklyOrthomodularLattice.toOrderBot

/-- In a bounded lattice that is both weakly and dually weakly orthomodular, `Compl.compl` is a
complementation. -/
theorem isComplementation_compl {L : Type*} [Lattice L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L] [BoundedOrder L] :
    IsComplementation (Compl.compl : L → L) :=
  ⟨sup_compl_eq_top, IsDuallyWeaklyOrthomodularLattice.inf_compl_eq_bot⟩

end IsWeaklyOrthomodularLattice

end MixinClasses

section CanonicalBridges

namespace BooleanAlgebra

/-- Every Boolean algebra is canonically a weakly orthomodular lattice. -/
instance (priority := 100) toIsWeaklyOrthomodularLattice
    {L : Type*} [_root_.BooleanAlgebra L] :
    IsWeaklyOrthomodularLattice L :=
  IsWeaklyOrthomodularLattice.ofLeImp fun x y hxy ↦ by
    calc
      y = y ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (y ⊓ x) ⊔ (y ⊓ xᶜ) := inf_sup_left y x xᶜ
      _ = x ⊔ (y ⊓ xᶜ) := by rw [inf_eq_right.mpr hxy]

/-- Every Boolean algebra is canonically a dually weakly orthomodular lattice. -/
instance (priority := 100) toIsDuallyWeaklyOrthomodularLattice
    {L : Type*} [_root_.BooleanAlgebra L] :
    IsDuallyWeaklyOrthomodularLattice L :=
  IsDuallyWeaklyOrthomodularLattice.ofLeImp fun x y hxy ↦ by
    calc
      x = x ⊔ (y ⊓ yᶜ) := by rw [inf_compl_eq_bot, sup_bot_eq]
      _ = (x ⊔ y) ⊓ (x ⊔ yᶜ) := sup_inf_left x y yᶜ
      _ = y ⊓ (x ⊔ yᶜ) := by rw [sup_eq_right.mpr hxy]

end BooleanAlgebra

namespace OrthomodularLattice

/-- Every orthomodular lattice satisfies weak orthomodularity with respect to
`InvolutionLattice.inv`. -/
theorem isWeaklyOrthomodular_inv {L : Type*} [_root_.OrthomodularLattice L] :
    IsWeaklyOrthomodular (InvolutionLattice.inv : L → L) :=
  isWeaklyOrthomodular_iff_le_imp.mpr fun _ _ hxy ↦
    _root_.OrthomodularLattice.orthomodular hxy

/-- Every orthomodular lattice satisfies dual weak orthomodularity with respect to
`InvolutionLattice.inv`. -/
theorem isDuallyWeaklyOrthomodular_inv {L : Type*} [_root_.OrthomodularLattice L] :
    IsDuallyWeaklyOrthomodular (InvolutionLattice.inv : L → L) :=
  isDuallyWeaklyOrthomodular_iff_le_imp.mpr fun _ _ hxy ↦
    _root_.OrthomodularLattice.orthomodular_dual hxy

end OrthomodularLattice

end CanonicalBridges

section WitnessesAndSharpness

/-- Non-vacuity witness: `Bool × Bool` is a nontrivial weakly and dually weakly orthomodular
lattice. -/
theorem IsWeaklyOrthomodularLattice.exists_nontrivial :
    ∃ (L : Type) (_ : Lattice L) (_ : Compl L) (_ : Nontrivial L),
      IsWeaklyOrthomodularLattice L ∧ IsDuallyWeaklyOrthomodularLattice L :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Independence witness: on the nontrivial lattice `Bool × Bool`, there exists a unary operation
that is weakly orthomodular but not dually weakly orthomodular. -/
theorem exists_isWeaklyOrthomodular_not_isDuallyWeaklyOrthomodular :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (c : L → L),
      IsWeaklyOrthomodular c ∧ ¬ IsDuallyWeaklyOrthomodular c := by
  let c : Bool × Bool → Bool × Bool
    | (false, false) => (true, true)
    | (true, false) => (false, true)
    | (false, true) => (true, false)
    | (true, true) => (true, true)
  refine ⟨Bool × Bool, inferInstance, inferInstance, c, ?_, ?_⟩
  · intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
  · intro h
    have hfalse : ((true, true) : Bool × Bool) = (true, false) :=
      by simpa [c] using h (true, false) (true, true)
    exact Bool.noConfusion (congrArg Prod.snd hfalse)

/-- Independence witness: on the nontrivial lattice `Bool × Bool`, there exists a unary operation
that is dually weakly orthomodular but not weakly orthomodular. -/
theorem exists_isDuallyWeaklyOrthomodular_not_isWeaklyOrthomodular :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L) (c : L → L),
      IsDuallyWeaklyOrthomodular c ∧ ¬ IsWeaklyOrthomodular c := by
  let c : Bool × Bool → Bool × Bool
    | (false, false) => (false, false)
    | (true, false) => (false, true)
    | (false, true) => (true, false)
    | (true, true) => (false, false)
  refine ⟨Bool × Bool, inferInstance, inferInstance, c, ?_, ?_⟩
  · intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
  · intro h
    have hfalse : ((false, false) : Bool × Bool) = (true, false) :=
      by simpa [c] using h (true, false) (false, false)
    exact Bool.noConfusion (congrArg Prod.fst hfalse)

/-- Sharpness witness: the nontrivial bounded complemented six-element hexagon ortholattice
`HexagonOrtholattice` satisfies `IsComplementation HexagonOrtholattice.inv`, yet fails both
`IsWeaklyOrthomodular` and `IsDuallyWeaklyOrthomodular`. -/
theorem exists_isComplementation_not_weakly_not_duallyWeakly :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L) (c : L → L),
      IsComplementation c ∧ ¬ IsWeaklyOrthomodular c ∧ ¬ IsDuallyWeaklyOrthomodular c := by
  refine ⟨HexagonOrtholattice, inferInstance, inferInstance, inferInstance,
    HexagonOrtholattice.inv, ?_, ?_, ?_⟩
  · constructor <;> intro x <;> cases x <;> rfl
  · intro hw
    have hab : (HexagonOrtholattice.a : HexagonOrtholattice) ≤ .b := by decide
    have heq := (isWeaklyOrthomodular_iff_le_imp.mp hw) hab
    exact absurd heq (by decide)
  · intro hd
    have hab : (HexagonOrtholattice.a : HexagonOrtholattice) ≤ .b := by decide
    have heq := (isDuallyWeaklyOrthomodular_iff_le_imp.mp hd) hab
    exact absurd heq (by decide)

end WitnessesAndSharpness

end PaperLib
