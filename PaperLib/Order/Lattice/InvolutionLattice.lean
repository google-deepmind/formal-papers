module

public import PaperLib.Order.Lattice.FilterIdeal

/-!
# Involution Lattices, De Morgan and Kleene Algebras, and Paraorthomodular Lattices

This module formalizes involution lattices (i-lattices), bounded involution lattices (bi-lattices),
De Morgan algebras, Kleene regularity (condition $\textcircled{k}$), pseudo-Kleene algebras, Kleene
lattices, paraorthomodular lattices, and their canonical finite separating models:

1. **Involution lattices (`InvolutionLattice`) and bounded involution lattices
   (`BoundedInvolutionLattice`)**:
   - Order-reversing involutions $a \mapsto a'$, De Morgan laws $(a \vee b)' = a' \wedge b'$ and
     $(a \wedge b)' = a' \vee b'$, equivalence of antitonicity with the De Morgan meet identity
     (`InvolutionLattice.inv_antitone_iff_inv_inf`), and self-duality
     $L \simeq_o L^{\mathrm{op}}$ (`InvolutionLattice.selfDualOrderIso`).
   - Canonical order isomorphism $\mathrm{Filt}(L) \simeq_o \mathrm{Id}(L)$
     (`InvolutionLattice.pfilterOrderIsoIdeal`) and equinumerosity
     $|\mathrm{Filt}(L)| = |\mathrm{Id}(L)|$ (`InvolutionLattice.card_pfilter_eq_card_ideal`).
   - Bounded involution laws $0' = 1$, $1' = 0$, and characterizations of when $a'$ is a bounded
     lattice complement of $a$ (`InvolutionLattice.isCompl_inv_iff_inf_eq_bot`,
     `InvolutionLattice.isCompl_inv_iff_sup_eq_top`).
2. **De Morgan algebras (`InvolutionLattice.DeMorganAlgebra`), Kleene regularity
   (`InvolutionLattice.IsKleeneRegular`), pseudo-Kleene algebras (`PseudoKleeneAlgebra`), Kleene
   lattices (`KleeneLattice`), paraorthomodularity (`IsParaorthomodular`), and finite models**:
   - Proof that every De Morgan algebra is paraorthomodular
     (`InvolutionLattice.DeMorganAlgebra.isParaorthomodular`), together with the four-element
     De Morgan diamond `DeMorganDiamond` ($\mathcal{L}_2^2$), the three-element Kleene chain
     `KleeneThreeChain` ($\mathcal{L}_3$), and the six-element hexagon ortholattice
     `HexagonOrtholattice` ($O_6$).

## Main declarations

- `InvolutionLattice`, `InvolutionLattice.inv`, `InvolutionLattice.ofInvInf`,
  `InvolutionLattice.selfDualOrderIso`, `InvolutionLattice.pfilterOrderIsoIdeal`,
  `InvolutionLattice.card_pfilter_eq_card_ideal`: involution lattices, De Morgan meet constructor,
  self-duality, and filter–ideal order isomorphism.
- `BoundedInvolutionLattice`, `InvolutionLattice.DeMorganAlgebra`,
  `InvolutionLattice.IsKleeneRegular`, `PseudoKleeneAlgebra`, `KleeneLattice`,
  `IsParaorthomodular`, `InvolutionLattice.DeMorganAlgebra.isParaorthomodular`: bounded involution
  lattices, De Morgan and Kleene algebras, and paraorthomodularity.
- `DeMorganDiamond`, `KleeneThreeChain`, `HexagonOrtholattice`: canonical finite separating
  witness lattices ($\mathcal{L}_2^2$, $\mathcal{L}_3$, and $O_6$).

## References

* Ann-Kathrin Elm, Hendrik Heine, *Limit-closed Profiles*, arXiv:2309.06954 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section InvolutionLattices

/-- An **involution lattice** (or **i-lattice**) is a lattice $L$ equipped with an order-reversing
unary operation ($\cdot'$) that is an involution ($a'' = a$ for all $a \in L$). -/
class InvolutionLattice (L : Type*) extends Lattice L where
  /-- The unary involution operation $a \mapsto a'$ on an involution lattice. -/
  inv : L → L
  /-- The involution operation is order-reversing ($a \le b \implies b' \le a'$). -/
  inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a
  /-- The involution operation is involutive ($a'' = a$). -/
  inv_inv : ∀ a : L, inv (inv a) = a

attribute [simp, grind =] InvolutionLattice.inv_inv

namespace InvolutionLattice

variable {L : Type*} [InvolutionLattice L]

/-- The involution operation on an involution lattice is antitone. -/
lemma antitone_inv : Antitone (@inv L _) :=
  fun _ _ h ↦ inv_antitone h

/-- The involution operation on an involution lattice is an involution (`Function.Involutive`). -/
lemma inv_involutive : Function.Involutive (@inv L _) :=
  inv_inv

/-- The involution operation on an involution lattice is bijective. -/
lemma inv_bijective : Function.Bijective (@inv L _) :=
  inv_involutive.bijective

/-- The involution operation on an involution lattice is injective: $a' = b' \iff a = b$. -/
@[simp]
lemma inv_inj {a b : L} : inv a = inv b ↔ a = b :=
  inv_involutive.injective.eq_iff

/-- The involution reverses order: $a' \le b' \iff b \le a$. -/
@[simp]
lemma inv_le_inv_iff {a b : L} : inv a ≤ inv b ↔ b ≤ a :=
  ⟨fun h ↦ by simpa using inv_antitone h, fun h ↦ inv_antitone h⟩

/-- Galois-like equivalence for an involution lattice: $a' \le b \iff b' \le a$. -/
lemma inv_le_iff_le_inv {a b : L} : inv a ≤ b ↔ inv b ≤ a :=
  ⟨fun h ↦ by simpa using inv_antitone h, fun h ↦ by simpa using inv_antitone h⟩

/-- Dual Galois-like equivalence for an involution lattice: $a \le b' \iff b \le a'$. -/
lemma le_inv_iff_inv_le {a b : L} : a ≤ inv b ↔ b ≤ inv a :=
  ⟨fun h ↦ by simpa using inv_antitone h, fun h ↦ by simpa using inv_antitone h⟩

/-- De Morgan law for join in an involution lattice: $(a \vee b)' = a' \wedge b'$. -/
@[simp, grind =]
theorem inv_sup (a b : L) : inv (a ⊔ b) = inv a ⊓ inv b := by
  apply le_antisymm
  · exact le_inf (inv_antitone le_sup_left) (inv_antitone le_sup_right)
  · rw [le_inv_iff_inv_le]
    exact sup_le (le_inv_iff_inv_le.mpr inf_le_left) (le_inv_iff_inv_le.mpr inf_le_right)

/-- De Morgan law for meet in an involution lattice: $(a \wedge b)' = a' \vee b'$. -/
@[simp, grind =]
theorem inv_inf (a b : L) : inv (a ⊓ b) = inv a ⊔ inv b := by
  apply le_antisymm
  · rw [inv_le_iff_le_inv]
    exact le_inf (inv_le_iff_le_inv.mp le_sup_left) (inv_le_iff_le_inv.mp le_sup_right)
  · exact sup_le (inv_antitone inf_le_left) (inv_antitone inf_le_right)

end InvolutionLattice

end InvolutionLattices

section InvolutionLatticeConstructor

namespace InvolutionLattice

variable {L : Type*} [Lattice L]

/-- On any lattice $L$, an involutive unary operation $f : L \to L$ ($f(f(a)) = a$) is
order-reversing if and only if it satisfies the De Morgan meet law $f(a \wedge b) = f(a) \vee f(b)$
for all $a, b \in L$. -/
theorem inv_antitone_iff_inv_inf (f : L → L) (hf : ∀ a : L, f (f a) = a) :
    (∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) ↔ ∀ a b : L, f (a ⊓ b) = f a ⊔ f b := by
  constructor
  · intro hanti a b
    let inst : InvolutionLattice L := { inv := f, inv_antitone := hanti, inv_inv := hf }
    exact @inv_inf L inst a b
  · intro hinf a b hab
    have h : a ⊓ b = a := inf_eq_left.mpr hab
    have hsup : f a ⊔ f b = f a := by rw [← hinf, h]
    exact sup_eq_left.mp hsup

/-- Construct an `InvolutionLattice` from a lattice equipped with an involutive unary operation
satisfying the De Morgan meet identity $f(a \wedge b) = f(a) \vee f(b)$. -/
@[instance_reducible]
def ofInvInf (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) : InvolutionLattice L where
  inv := f
  inv_antitone := (inv_antitone_iff_inv_inf f hf).mpr hinf
  inv_inv := hf

/-- Definitional unfolding of `InvolutionLattice.ofInvInf`. -/
lemma ofInvInf_def (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) :
    ofInvInf f hf hinf =
      { inv := f, inv_antitone := (inv_antitone_iff_inv_inf f hf).mpr hinf, inv_inv := hf } :=
  rfl

/-- Evaluation of the involution constructed by `InvolutionLattice.ofInvInf`. -/
@[simp]
lemma inv_ofInvInf (f : L → L) (hf : ∀ a : L, f (f a) = a)
    (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) (a : L) :
    @inv L (ofInvInf f hf hinf) a = f a :=
  rfl

end InvolutionLattice

end InvolutionLatticeConstructor

section InvolutionLatticeDuality

open Cardinal

namespace InvolutionLattice

variable {L : Type*} [InvolutionLattice L]

variable (L) in
/-- The involution of an involution lattice $L$ defines a canonical dual lattice isomorphism
$L \simeq_o L^{\mathrm{op}}$, witnessing that every involution lattice is self-dual. -/
def selfDualOrderIso : L ≃o Lᵒᵈ where
  toFun a := OrderDual.toDual (inv a)
  invFun a := inv (OrderDual.ofDual a)
  left_inv a := inv_inv a
  right_inv a := congrArg OrderDual.toDual (inv_inv (OrderDual.ofDual a))
  map_rel_iff' := by
    intro a b
    exact inv_le_inv_iff

/-- Evaluation of `InvolutionLattice.selfDualOrderIso` on an element $a \in L$. -/
@[simp, grind =]
lemma selfDualOrderIso_apply (a : L) :
    selfDualOrderIso L a = OrderDual.toDual (inv a) :=
  rfl

/-- Evaluation of the inverse of `InvolutionLattice.selfDualOrderIso` on $a \in L^{\mathrm{op}}$. -/
@[simp, grind =]
lemma selfDualOrderIso_symm_apply (a : Lᵒᵈ) :
    (selfDualOrderIso L).symm a = inv (OrderDual.ofDual a) :=
  rfl

variable (L) in
/-- Canonical order isomorphism $\mathrm{Filt}(L) \simeq_o \mathrm{Id}(L)$ induced by the
self-duality of an involution lattice $L$. -/
def pfilterOrderIsoIdeal : Order.PFilter L ≃o Order.Ideal L :=
  (Order.PFilter.mapOrderIso (selfDualOrderIso L)).trans (Order.PFilter.dualIdealOrderIso L)

/-- Membership in the ideal associated with a filter under
`InvolutionLattice.pfilterOrderIsoIdeal`. -/
@[simp, grind =]
lemma mem_pfilterOrderIsoIdeal_iff (F : Order.PFilter L) (x : L) :
    x ∈ pfilterOrderIsoIdeal L F ↔ inv x ∈ F :=
  Iff.rfl

/-- Membership in the filter associated with an ideal under the inverse of
`InvolutionLattice.pfilterOrderIsoIdeal`. -/
@[simp, grind =]
lemma mem_pfilterOrderIsoIdeal_symm_iff (I : Order.Ideal L) (x : L) :
    x ∈ (pfilterOrderIsoIdeal L).symm I ↔ inv x ∈ I :=
  Iff.rfl

end InvolutionLattice

end InvolutionLatticeDuality

/-- Every involution lattice $L$ has the same cardinality of filters and ideals:
$|\mathrm{Filt}(L)| = |\mathrm{Id}(L)|$. -/
theorem InvolutionLattice.card_pfilter_eq_card_ideal (L : Type*) [InvolutionLattice L] :
    Cardinal.mk (Order.PFilter L) = Cardinal.mk (Order.Ideal L) :=
  Cardinal.mk_congr (InvolutionLattice.pfilterOrderIsoIdeal L).toEquiv

section BoundedInvolutionLattices

/-- A **bounded involution lattice** (or **bi-lattice**) is a bounded lattice equipped with an
order-reversing involution. -/
class BoundedInvolutionLattice (L : Type*) extends InvolutionLattice L, BoundedOrder L

namespace InvolutionLattice

variable {L : Type*} [BoundedInvolutionLattice L]

/-- In a bounded involution lattice, $0' = 1$. -/
@[simp, grind =]
theorem inv_bot : inv (⊥ : L) = ⊤ :=
  eq_top_iff.mpr (le_inv_iff_inv_le.mpr bot_le)

/-- In a bounded involution lattice, $1' = 0$. -/
@[simp, grind =]
theorem inv_top : inv (⊤ : L) = ⊥ :=
  eq_bot_iff.mpr (inv_le_iff_le_inv.mpr le_top)

/-- In a bounded involution lattice, $a' = 1 \iff a = 0$. -/
@[simp]
lemma inv_eq_top_iff {a : L} : inv a = ⊤ ↔ a = ⊥ := by
  rw [← inv_bot, inv_inj]

/-- In a bounded involution lattice, $a' = 0 \iff a = 1$. -/
@[simp]
lemma inv_eq_bot_iff {a : L} : inv a = ⊥ ↔ a = ⊤ := by
  rw [← inv_top, inv_inj]

/-- In a bounded involution lattice, $a \vee a' = 1$ if and only if $a \wedge a' = 0$. -/
theorem sup_inv_eq_top_iff_inf_inv_eq_bot {a : L} :
    a ⊔ inv a = ⊤ ↔ a ⊓ inv a = ⊥ := by
  rw [← inv_inj, inv_sup, inv_inv, inv_top, inf_comm]

/-- In a bounded involution lattice, $a'$ is a bounded lattice complement of $a$ if and only if
$a \wedge a' = 0$. -/
theorem isCompl_inv_iff_inf_eq_bot {a : L} :
    IsCompl a (inv a) ↔ a ⊓ inv a = ⊥ := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, sup_inv_eq_top_iff_inf_inv_eq_bot, and_self]

/-- In a bounded involution lattice, $a'$ is a bounded lattice complement of $a$ if and only if
$a \vee a' = 1$. -/
theorem isCompl_inv_iff_sup_eq_top {a : L} :
    IsCompl a (inv a) ↔ a ⊔ inv a = ⊤ := by
  rw [isCompl_inv_iff_inf_eq_bot, sup_inv_eq_top_iff_inf_inv_eq_bot]

end InvolutionLattice

end BoundedInvolutionLattices

section DeMorganRegularity

namespace InvolutionLattice

/-- A **De Morgan algebra** is a distributive bounded involution lattice. -/
class DeMorganAlgebra (L : Type*) extends BoundedInvolutionLattice L, DistribLattice L

/-- Construct an `InvolutionLattice.DeMorganAlgebra` from a bounded distributive lattice equipped
with an involutive unary operation satisfying the De Morgan meet identity
$f(a \wedge b) = f(a) \vee f(b)$. -/
@[instance_reducible]
def DeMorganAlgebra.ofInvInf {L : Type*} [DistribLattice L] [BoundedOrder L] (f : L → L)
    (hf : ∀ a : L, f (f a) = a) (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) :
    DeMorganAlgebra L where
  inv := f
  inv_antitone := (inv_antitone_iff_inv_inf f hf).mpr hinf
  inv_inv := hf

/-- Definitional unfolding of `InvolutionLattice.DeMorganAlgebra.ofInvInf`. -/
lemma DeMorganAlgebra.ofInvInf_def {L : Type*} [DistribLattice L] [BoundedOrder L] (f : L → L)
    (hf : ∀ a : L, f (f a) = a) (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) :
    DeMorganAlgebra.ofInvInf f hf hinf =
      { inv := f, inv_antitone := (inv_antitone_iff_inv_inf f hf).mpr hinf, inv_inv := hf } :=
  rfl

/-- Evaluation of the involution constructed by `InvolutionLattice.DeMorganAlgebra.ofInvInf`. -/
@[simp]
lemma DeMorganAlgebra.inv_ofInvInf {L : Type*} [DistribLattice L] [BoundedOrder L] (f : L → L)
    (hf : ∀ a : L, f (f a) = a) (hinf : ∀ a b : L, f (a ⊓ b) = f a ⊔ f b) (a : L) :
    @inv L (DeMorganAlgebra.ofInvInf f hf hinf).toInvolutionLattice a = f a :=
  rfl

/-- Condition $\textcircled{k}$ (**Kleene regularity**) on an involution lattice $L$: for all
$a, b \in L$, $a \wedge a' \le b \vee b'$. -/
def IsKleeneRegular (L : Type*) [InvolutionLattice L] : Prop :=
  ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b

/-- Definitional unfolding of `InvolutionLattice.IsKleeneRegular`. -/
@[simp, grind =]
lemma isKleeneRegular_iff (L : Type*) [InvolutionLattice L] :
    IsKleeneRegular L ↔ ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b :=
  Iff.rfl

end InvolutionLattice

export InvolutionLattice (DeMorganAlgebra IsKleeneRegular isKleeneRegular_iff)

/-- A **pseudo-Kleene algebra** is a bounded involution lattice satisfying condition
$\textcircled{k}$: for all $a, b \in L$, $a \wedge a' \le b \vee b'$. -/
class PseudoKleeneAlgebra (L : Type*) extends BoundedInvolutionLattice L where
  /-- Condition $\textcircled{k}$: for all $a, b \in L$, $a \wedge a' \le b \vee b'$. -/
  kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b

/-- Construct a `PseudoKleeneAlgebra` from a `BoundedInvolutionLattice` satisfying
`InvolutionLattice.IsKleeneRegular`. -/
@[instance_reducible]
def PseudoKleeneAlgebra.ofIsKleeneRegular {L : Type*} [BoundedInvolutionLattice L]
    (h : InvolutionLattice.IsKleeneRegular L) : PseudoKleeneAlgebra L where
  kleene_cond := h

end DeMorganRegularity

section KleeneParaorthomodular

namespace PseudoKleeneAlgebra

variable {L : Type*} [PseudoKleeneAlgebra L]

/-- Condition $\textcircled{k}$ in a pseudo-Kleene algebra: $a \wedge a' \le b \vee b'$. -/
lemma inf_inv_le_sup_inv (a b : L) :
    a ⊓ InvolutionLattice.inv a ≤ b ⊔ InvolutionLattice.inv b :=
  kleene_cond a b

variable (L) in
/-- Every pseudo-Kleene algebra satisfies Kleene regularity
(`InvolutionLattice.IsKleeneRegular`). -/
theorem isKleeneRegular : InvolutionLattice.IsKleeneRegular L :=
  kleene_cond

end PseudoKleeneAlgebra

/-- A **Kleene lattice** (or **Kleene algebra**) is a distributive pseudo-Kleene algebra. -/
class KleeneLattice (L : Type*) extends PseudoKleeneAlgebra L, DistribLattice L

namespace KleeneLattice

/- Safe global instance: `KleeneLattice` and `InvolutionLattice.DeMorganAlgebra` share the exact
same `BoundedInvolutionLattice` and `DistribLattice` ancestors. -/
/-- Every `KleeneLattice` is an `InvolutionLattice.DeMorganAlgebra`. -/
instance toDeMorganAlgebra {L : Type*} [KleeneLattice L] :
    InvolutionLattice.DeMorganAlgebra L where

end KleeneLattice

namespace BooleanAlgebra

/- Safe global instance: equipping any `BooleanAlgebra` with its canonical complement `compl` as the
Kleene complement makes it a `KleeneLattice`. -/
/-- Every `BooleanAlgebra` is canonically a `KleeneLattice` with $a' = a^c$. -/
instance toKleeneLattice {A : Type*} [BooleanAlgebra A] :
    KleeneLattice A where
  inv a := aᶜ
  inv_antitone _ _ h := compl_le_compl h
  inv_inv := compl_compl
  kleene_cond a b := by
    simp only [inf_compl_eq_bot, sup_compl_eq_top, bot_le]

/-- On a `BooleanAlgebra`, the involution induced by `BooleanAlgebra.toKleeneLattice` is Boolean
complementation. -/
@[simp, grind =]
lemma inv_eq_compl {A : Type*} [BooleanAlgebra A] (a : A) :
    InvolutionLattice.inv a = aᶜ :=
  rfl

end BooleanAlgebra

/-- A bounded involution lattice $L$ is **paraorthomodular** if for all $a, b \in L$,
$a \le b$ and $a' \wedge b = 0$ imply $a = b$. -/
def IsParaorthomodular (L : Type*) [BoundedInvolutionLattice L] : Prop :=
  ∀ a b : L, a ≤ b → InvolutionLattice.inv a ⊓ b = ⊥ → a = b

/-- Definitional unfolding of `IsParaorthomodular`. -/
@[simp, grind =]
lemma isParaorthomodular_iff (L : Type*) [BoundedInvolutionLattice L] :
    IsParaorthomodular L ↔ ∀ a b : L, a ≤ b → InvolutionLattice.inv a ⊓ b = ⊥ → a = b :=
  Iff.rfl

/-- Every distributive bounded involution lattice (`InvolutionLattice.DeMorganAlgebra`) is
paraorthomodular. -/
theorem InvolutionLattice.DeMorganAlgebra.isParaorthomodular {L : Type*}
    [InvolutionLattice.DeMorganAlgebra L] : IsParaorthomodular L := by
  intro a b hab hbot
  have h1 : a ⊓ inv a = ⊥ := by
    apply le_bot_iff.mp
    calc
      a ⊓ inv a ≤ b ⊓ inv a := inf_le_inf_right (inv a) hab
      _ = inv a ⊓ b := inf_comm b (inv a)
      _ = ⊥ := hbot
  have htop : a ⊔ inv a = ⊤ := sup_inv_eq_top_iff_inf_inv_eq_bot.mpr h1
  calc
    a = (b ⊓ a) ⊔ ⊥ := by rw [inf_eq_right.mpr hab, sup_bot_eq]
    _ = (b ⊓ a) ⊔ (b ⊓ inv a) := by rw [inf_comm b (inv a), hbot]
    _ = b ⊓ (a ⊔ inv a) := (inf_sup_left b a (inv a)).symm
    _ = b ⊓ ⊤ := by rw [htop]
    _ = b := inf_top_eq b

end KleeneParaorthomodular

section FiniteSeparatingModels

/-- The four-element De Morgan diamond $\mathcal{L}_2^2 = \mathrm{Bool} \times \mathrm{Bool}$
equipped with the non-Kleene involution $(x, y)' = (\neg y, \neg x)$ fixing the two incomparable
atoms $(\mathrm{true}, \mathrm{false})$ and $(\mathrm{false}, \mathrm{true})$. -/
@[ext]
structure DeMorganDiamond where
  /-- First Boolean coordinate. -/
  fst : Bool
  /-- Second Boolean coordinate. -/
  snd : Bool
  deriving DecidableEq

namespace DeMorganDiamond

/-- Componentwise distributive lattice structure on `DeMorganDiamond`. -/
instance instDistribLattice : DistribLattice DeMorganDiamond where
  le x y := x.fst ≤ y.fst ∧ x.snd ≤ y.snd
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  sup x y := ⟨x.fst || y.fst, x.snd || y.snd⟩
  le_sup_left := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  le_sup_right := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  sup_le := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃ <;> decide
  inf x y := ⟨x.fst && y.fst, x.snd && y.snd⟩
  inf_le_left := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  inf_le_right := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  le_inf := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃ <;> decide
  le_sup_inf := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃ <;> decide

/-- Decidable ordering on `DeMorganDiamond`. -/
instance instDecidableLE (x y : DeMorganDiamond) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x.fst ≤ y.fst ∧ x.snd ≤ y.snd))

/-- Bounded order structure on `DeMorganDiamond`. -/
instance instBoundedOrder : BoundedOrder DeMorganDiamond where
  top := ⟨true, true⟩
  bot := ⟨false, false⟩
  le_top x := ⟨Bool.le_true x.fst, Bool.le_true x.snd⟩
  bot_le x := ⟨Bool.false_le x.fst, Bool.false_le x.snd⟩

/-- `DeMorganDiamond` is a nontrivial carrier. -/
instance instNontrivial : Nontrivial DeMorganDiamond :=
  ⟨⟨⟨false, false⟩, ⟨true, true⟩, by decide⟩⟩

/-- De Morgan involution $(x, y)' = (\neg y, \neg x)$ on `DeMorganDiamond`. -/
def inv (x : DeMorganDiamond) : DeMorganDiamond :=
  ⟨!x.snd, !x.fst⟩

/-- Evaluation of `DeMorganDiamond.inv` on a pair `⟨x, y⟩`. -/
@[simp, grind =]
lemma inv_mk (x y : Bool) : inv ⟨x, y⟩ = ⟨!y, !x⟩ := rfl

/-- `DeMorganDiamond` is a distributive bounded involution lattice
(`InvolutionLattice.DeMorganAlgebra`). -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra DeMorganDiamond where
  inv := inv
  inv_antitone := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide
  inv_inv := by
    intro ⟨x, y⟩
    cases x <;> cases y <;> rfl

/-- `DeMorganDiamond` does not satisfy condition $\textcircled{k}$
(`InvolutionLattice.IsKleeneRegular`), since its incomparable atoms
$a = (\mathrm{true}, \mathrm{false})$ and $b = (\mathrm{false}, \mathrm{true})$
satisfy $a' = a$ and $b' = b$. -/
theorem not_isKleeneRegular : ¬ InvolutionLattice.IsKleeneRegular DeMorganDiamond := by
  rw [InvolutionLattice.isKleeneRegular_iff]
  intro h
  have hab := h ⟨true, false⟩ ⟨false, true⟩
  revert hab
  decide

end DeMorganDiamond

/-- Satisfiability witness for `InvolutionLattice.IsKleeneRegular` on a nontrivial carrier. -/
theorem InvolutionLattice.exists_isKleeneRegular :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BoundedInvolutionLattice L),
      InvolutionLattice.IsKleeneRegular L :=
  ⟨Bool, inferInstance, inferInstance, PseudoKleeneAlgebra.isKleeneRegular Bool⟩

/-- Non-tautology witness for `InvolutionLattice.IsKleeneRegular` on a nontrivial carrier. -/
theorem InvolutionLattice.exists_not_isKleeneRegular :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BoundedInvolutionLattice L),
      ¬ InvolutionLattice.IsKleeneRegular L :=
  ⟨DeMorganDiamond, inferInstance, inferInstance, DeMorganDiamond.not_isKleeneRegular⟩

/-- The three-element Kleene chain $\mathcal{L}_3 = \{0 < m < 1\}$ with $0' = 1$, $m' = m$, and
$1' = 0$. -/
inductive KleeneThreeChain : Type
  /-- Bottom element $0$ of the three-element Kleene chain. -/
  | bot : KleeneThreeChain
  /-- Middle fixed point $m = m'$ of the three-element Kleene chain. -/
  | mid : KleeneThreeChain
  /-- Top element $1$ of the three-element Kleene chain. -/
  | top : KleeneThreeChain
  deriving DecidableEq

namespace KleeneThreeChain

/-- Embedding of `KleeneThreeChain` into `ℕ` sending `KleeneThreeChain.bot`,
`KleeneThreeChain.mid`, and `KleeneThreeChain.top` to $0$, $1$, and $2$. -/
def toNat : KleeneThreeChain → ℕ
  | .bot => 0
  | .mid => 1
  | .top => 2

/-- The numerical encoding `KleeneThreeChain.toNat` is injective. -/
lemma toNat_injective : Function.Injective toNat := by
  intro x y
  cases x <;> cases y <;> decide

/-- Maximum operation on `KleeneThreeChain`. -/
def sup : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .mid, .mid => .mid

/-- Minimum operation on `KleeneThreeChain`. -/
def inf : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, .mid => .mid

/-- Kleene involution on `KleeneThreeChain` fixing `KleeneThreeChain.mid` and swapping
`KleeneThreeChain.bot` and `KleeneThreeChain.top`. -/
def inv : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .mid
  | .top => .bot

/-- Linear order on `KleeneThreeChain` induced by `KleeneThreeChain.bot` $<$
`KleeneThreeChain.mid` $<$ `KleeneThreeChain.top`. -/
instance instLinearOrder : LinearOrder KleeneThreeChain where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm x y h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max := sup
  min := inf
  max_def := by
    intro x y
    cases x <;> cases y <;> rfl
  min_def := by
    intro x y
    cases x <;> cases y <;> rfl

/-- Bounded order on `KleeneThreeChain` with bottom `KleeneThreeChain.bot` and top
`KleeneThreeChain.top`. -/
instance instBoundedOrder : BoundedOrder KleeneThreeChain where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- `KleeneThreeChain` is a nontrivial carrier. -/
instance instNontrivial : Nontrivial KleeneThreeChain :=
  ⟨⟨.bot, .top, by decide⟩⟩

/-- `KleeneThreeChain` is a `KleeneLattice`. -/
instance instKleeneLattice : KleeneLattice KleeneThreeChain where
  __ := (inferInstance : DistribLattice KleeneThreeChain)
  __ := (inferInstance : BoundedOrder KleeneThreeChain)
  inv := inv
  inv_antitone := by
    intro x y
    cases x <;> cases y <;> decide
  inv_inv := by
    intro x
    cases x <;> rfl
  kleene_cond := by
    intro x y
    cases x <;> cases y <;> decide

/- Safe global instance: `KleeneThreeChain` is inhabited by `KleeneThreeChain.bot`. -/
/-- Default element `KleeneThreeChain.bot` of `KleeneThreeChain`. -/
instance instInhabited : Inhabited KleeneThreeChain :=
  ⟨.bot⟩

/- Safe global instance: `KleeneThreeChain` is a finite 3-element inductive type. -/
/-- Finite enumeration of the three Kleene truth values. -/
instance instFintype : Fintype KleeneThreeChain where
  elems := {.bot, .mid, .top}
  complete x := by cases x <;> simp

/-- `KleeneThreeChain.toNat` sends `KleeneThreeChain.bot` to `0`. -/
@[simp, grind =] lemma toNat_bot : toNat .bot = 0 := rfl

/-- `KleeneThreeChain.toNat` sends `KleeneThreeChain.mid` to `1`. -/
@[simp, grind =] lemma toNat_mid : toNat .mid = 1 := rfl

/-- `KleeneThreeChain.toNat` sends `KleeneThreeChain.top` to `2`. -/
@[simp, grind =] lemma toNat_top : toNat .top = 2 := rfl

/-- The involution sends `KleeneThreeChain.bot` to `KleeneThreeChain.top`. -/
@[simp, grind =] lemma inv_bot : inv .bot = .top := rfl

/-- The involution fixes `KleeneThreeChain.mid`. -/
@[simp, grind =] lemma inv_mid : inv .mid = .mid := rfl

/-- The involution sends `KleeneThreeChain.top` to `KleeneThreeChain.bot`. -/
@[simp, grind =] lemma inv_top : inv .top = .bot := rfl

/-- Left absorption of `KleeneThreeChain.bot` for `KleeneThreeChain.inf`. -/
@[simp, grind =] lemma inf_bot_left (x : KleeneThreeChain) : inf .bot x = .bot := by
  cases x <;> rfl

/-- Right absorption of `KleeneThreeChain.bot` for `KleeneThreeChain.inf`. -/
@[simp, grind =] lemma inf_bot_right (x : KleeneThreeChain) : inf x .bot = .bot := by
  cases x <;> rfl

/-- Left identity of `KleeneThreeChain.top` for `KleeneThreeChain.inf`. -/
@[simp, grind =] lemma inf_top_left (x : KleeneThreeChain) : inf .top x = x := rfl

/-- Right identity of `KleeneThreeChain.top` for `KleeneThreeChain.inf`. -/
@[simp, grind =] lemma inf_top_right (x : KleeneThreeChain) : inf x .top = x := by
  cases x <;> rfl

/-- Idempotence of `KleeneThreeChain.inf` on `KleeneThreeChain.mid`. -/
@[simp, grind =] lemma inf_mid_mid : inf .mid .mid = .mid := rfl

/-- Left absorption of `KleeneThreeChain.top` for `KleeneThreeChain.sup`. -/
@[simp, grind =] lemma sup_top_left (x : KleeneThreeChain) : sup .top x = .top := by
  cases x <;> rfl

/-- Right absorption of `KleeneThreeChain.top` for `KleeneThreeChain.sup`. -/
@[simp, grind =] lemma sup_top_right (x : KleeneThreeChain) : sup x .top = .top := by
  cases x <;> rfl

/-- Left identity of `KleeneThreeChain.bot` for `KleeneThreeChain.sup`. -/
@[simp, grind =] lemma sup_bot_left (x : KleeneThreeChain) : sup .bot x = x := rfl

/-- Right identity of `KleeneThreeChain.bot` for `KleeneThreeChain.sup`. -/
@[simp, grind =] lemma sup_bot_right (x : KleeneThreeChain) : sup x .bot = x := by
  cases x <;> rfl

/-- Idempotence of `KleeneThreeChain.sup` on `KleeneThreeChain.mid`. -/
@[simp, grind =] lemma sup_mid_mid : sup .mid .mid = .mid := rfl

/-- The middle element `KleeneThreeChain.mid` has no bounded lattice complement in
`KleeneThreeChain`. -/
theorem not_isCompl_mid (y : KleeneThreeChain) : ¬ IsCompl .mid y := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  cases y <;> decide

/-- The three-element Kleene chain `KleeneThreeChain` is not a complemented lattice (and hence
cannot be a Boolean algebra). -/
theorem not_complementedLattice : ¬ ComplementedLattice KleeneThreeChain := by
  intro ⟨h⟩
  obtain ⟨y, hy⟩ := h .mid
  exact not_isCompl_mid y hy

/-- No Boolean algebra structure exists on the three-element type `KleeneThreeChain`. -/
theorem isEmpty_booleanAlgebra : IsEmpty (BooleanAlgebra KleeneThreeChain) := ⟨fun B ↦ by
  have hno : ∀ {α : Type} [BooleanAlgebra α] [Nontrivial α] (e : α ≃ KleeneThreeChain), False := by
    intro α _ _ e
    have hfix : ∀ x : α, xᶜ ≠ x := fun x hx ↦ bot_ne_top (α := α) <| by
      calc (⊥ : α) = x ⊓ xᶜ := inf_compl_eq_bot.symm
        _ = x := by rw [hx, inf_idem]
        _ = x ⊔ xᶜ := by rw [hx, sup_idem]
        _ = ⊤ := sup_compl_eq_top
    let f : KleeneThreeChain → KleeneThreeChain := fun y ↦ e (e.symm y)ᶜ
    have hinv : ∀ y, f (f y) = y := fun y ↦ by simp [f]
    have hfp : ∀ y, f y ≠ y := fun y hy ↦ hfix (e.symm y) (e.injective (by simpa [f] using hy))
    have hbi := hfp .bot; have hmi := hfp .mid; have hti := hfp .top
    have hbb := hinv .bot; have hmm := hinv .mid; have htt := hinv .top
    cases hb : f .bot <;> cases hm : f .mid <;> cases ht : f .top <;> simp_all
  exact @hno KleeneThreeChain B inferInstance (Equiv.refl KleeneThreeChain)⟩

end KleeneThreeChain

/-- The six-element hexagon ortholattice (benzene ring) $O_6 = \{0, a, b, b', a', 1\}$ with
$0 < a < b < 1$ and $0 < b' < a' < 1$, which is a pseudo-Kleene algebra that fails to be
paraorthomodular since $a < b$ and $a' \wedge b = 0$. -/
inductive HexagonOrtholattice : Type
  /-- Bottom element $0$ of the hexagon ortholattice $O_6$. -/
  | bot : HexagonOrtholattice
  /-- Lower left atom $a$ of the hexagon ortholattice $O_6$. -/
  | a : HexagonOrtholattice
  /-- Upper left coatom $b > a$ of the hexagon ortholattice $O_6$. -/
  | b : HexagonOrtholattice
  /-- Lower right atom $b'$ of the hexagon ortholattice $O_6$. -/
  | invB : HexagonOrtholattice
  /-- Upper right coatom $a' > b'$ of the hexagon ortholattice $O_6$. -/
  | invA : HexagonOrtholattice
  /-- Top element $1$ of the hexagon ortholattice $O_6$. -/
  | top : HexagonOrtholattice
  deriving DecidableEq

namespace HexagonOrtholattice

/-- Boolean comparison relation on `HexagonOrtholattice`. -/
def leBool : HexagonOrtholattice → HexagonOrtholattice → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .b => true
  | .b, .b => true
  | .invB, .invB => true
  | .invB, .invA => true
  | .invA, .invA => true
  | _, _ => false

/-- Join operation on `HexagonOrtholattice`. -/
def sup : HexagonOrtholattice → HexagonOrtholattice → HexagonOrtholattice
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .b => .b
  | .b, .a => .b
  | .b, .b => .b
  | .invB, .invB => .invB
  | .invB, .invA => .invA
  | .invA, .invB => .invA
  | .invA, .invA => .invA
  | _, _ => .top

/-- Meet operation on `HexagonOrtholattice`. -/
def inf : HexagonOrtholattice → HexagonOrtholattice → HexagonOrtholattice
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .a, .b => .a
  | .b, .a => .a
  | .b, .b => .b
  | .invB, .invB => .invB
  | .invB, .invA => .invB
  | .invA, .invB => .invB
  | .invA, .invA => .invA
  | _, _ => .bot

/-- Orthocomplementation on `HexagonOrtholattice`. -/
def inv : HexagonOrtholattice → HexagonOrtholattice
  | .bot => .top
  | .a => .invA
  | .b => .invB
  | .invB => .b
  | .invA => .a
  | .top => .bot

/-- Lattice structure on `HexagonOrtholattice`. -/
instance instLattice : Lattice HexagonOrtholattice where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable ordering on `HexagonOrtholattice`. -/
instance instDecidableLE (x y : HexagonOrtholattice) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `HexagonOrtholattice`. -/
instance instBoundedOrder : BoundedOrder HexagonOrtholattice where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- `HexagonOrtholattice` is a nontrivial carrier. -/
instance instNontrivial : Nontrivial HexagonOrtholattice :=
  ⟨⟨.bot, .top, by decide⟩⟩

/-- `HexagonOrtholattice` is a `PseudoKleeneAlgebra` (in fact an ortholattice). -/
instance instPseudoKleeneAlgebra : PseudoKleeneAlgebra HexagonOrtholattice where
  inv := inv
  inv_antitone x y := by cases x <;> cases y <;> decide
  inv_inv x := by cases x <;> rfl
  kleene_cond x y := by cases x <;> cases y <;> decide

/-- `HexagonOrtholattice` is not paraorthomodular because $a \le b$ and $a' \wedge b = 0$ while
$a \ne b$. -/
theorem not_isParaorthomodular : ¬ IsParaorthomodular HexagonOrtholattice := by
  rw [isParaorthomodular_iff]
  intro h
  have hab : (.a : HexagonOrtholattice) = .b := h .a .b (by decide) rfl
  revert hab
  decide

end HexagonOrtholattice

/-- Satisfiability witness for `IsParaorthomodular` on a nontrivial carrier (`Bool`). -/
theorem exists_isParaorthomodular :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BoundedInvolutionLattice L),
      IsParaorthomodular L :=
  ⟨Bool, inferInstance, inferInstance, InvolutionLattice.DeMorganAlgebra.isParaorthomodular⟩

/-- Non-tautology witness for `IsParaorthomodular` on `HexagonOrtholattice`. -/
theorem exists_not_isParaorthomodular :
    ∃ (L : Type) (_ : Nontrivial L) (_ : PseudoKleeneAlgebra L),
      ¬ IsParaorthomodular L :=
  ⟨HexagonOrtholattice, inferInstance, inferInstance,
    HexagonOrtholattice.not_isParaorthomodular⟩

end FiniteSeparatingModels
