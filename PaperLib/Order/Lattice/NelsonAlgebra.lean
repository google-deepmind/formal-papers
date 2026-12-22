/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.CompleteLattice.CompletePrime
public import PaperLib.Order.Lattice.Nelson.Basic
public import Mathlib.Order.Heyting.Basic

/-!
# Quasi-Nelson Algebras, Nelson Algebras, and Kleene Interpolation

This module develops quasi-Nelson algebras, bridges to the canonical Nelson algebra class
`PaperLib.NelsonAlgebra` (`WeakImpNelsonAlgebra`), complete De Morgan and complete Kleene
lattices, Monteiro's dual-irreducible involution $g$ on join-irreducible elements, the three-way
Kleene partition $J^- / J^0 / J^+$, and the Järvinen–Radeleczki characterization of Nelson
algebras via Kleene interpolation, together with concrete finite separating witnesses:

1. **Quasi-Nelson algebras (`QuasiNelsonAlgebra`) and bridges to `PaperLib.NelsonAlgebra`
   (`WeakImpNelsonAlgebra`)**:
   - Distributive Kleene lattices equipped with weak implication $b \Rightarrow c$ satisfying the
     residuation law $a \le b \Rightarrow c \iff a \wedge b \le b' \vee c$, together with the
     Nelson import-export axiom $(a \wedge b) \Rightarrow c = a \Rightarrow (b \Rightarrow c)$
     (`QuasiNelsonAlgebra.IsNelson`), equivalence and round-trip bridges with
     `PaperLib.NelsonAlgebra` (`PaperLib.NelsonAlgebra.toQuasiNelsonAlgebra`,
     `PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra`, `QuasiNelsonAlgebra.toNelsonAlgebra`,
     `WeakImpNelsonAlgebra.toNelsonAlgebra`), uniqueness of weak implication
     (`QuasiNelsonAlgebra.wimp_unique`), and constructors from Heyting implications
     (`QuasiNelsonAlgebra.ofHImp`, `QuasiNelsonAlgebra.ofHeytingAlgebra`).
2. **Complete De Morgan and Kleene lattices (`CompleteDeMorganAlgebra`, `CompleteKleeneLattice`)**:
   - Diamond-free extension of `CompleteLattice` with `InvolutionLattice.DeMorganAlgebra` and
     `KleeneLattice`, complete De Morgan laws for `sSup` and `sInf`, and `QuasiNelsonAlgebra`
     constructors from `Order.Frame.MinimalAxioms` and `CompletelyDistribLattice.MinimalAxioms`.
3. **Monteiro's $g$ map, Kleene partition, and Järvinen–Radeleczki interpolation**:
   - Monteiro's map $g(j) = \bigwedge \{x \mid x \not\le j'\}$ (`Order.deMorganDualIrred`),
     axioms (J1)–(J3), the disjoint partition into `Order.kleeneIrredNeg` ($J^-$),
     `Order.kleeneIrredZero` ($J^0$), and `Order.kleeneIrredPos` ($J^+$), the characterization
     $J^- = \{j \in J(L) \mid j \le j'\}$, `Order.HasKleeneInterpolation`, and the
     equivalences `QuasiNelsonAlgebra.isNelson_ofFrame_iff_hasKleeneInterpolation`,
     `QuasiNelsonAlgebra.isNelson_ofIsCompactlyGenerated_iff_hasKleeneInterpolation`, and
     `QuasiNelsonAlgebra.isNelson_ofCompletelyDistrib_iff_hasKleeneInterpolation`.
4. **Separating witnesses**:
   - `KleeneThreeChain` ($\mathcal{L}_3$) upgraded to a complete Kleene lattice and nontrivial
     `WeakImpNelsonAlgebra` factored onto `PaperLib.KleeneThreeChain.instNelsonAlgebra`
     (`QuasiNelsonAlgebra.exists_isNelson`), and Cignoli's $7$-element counterexample
     `LowerSet CignoliButterfly` which is a nontrivial `QuasiNelsonAlgebra` failing Kleene
     interpolation and the Nelson law (`QuasiNelsonAlgebra.exists_not_isNelson`).

## Main declarations

- `QuasiNelsonAlgebra`, `WeakImpNelsonAlgebra`, `QuasiNelsonAlgebra.IsNelson`,
  `QuasiNelsonAlgebra.toWeakImpNelsonAlgebra`,
  `QuasiNelsonAlgebra.IsNelson.of_weakImpNelsonAlgebra`,
  `QuasiNelsonAlgebra.toNelsonAlgebra`, `WeakImpNelsonAlgebra.toNelsonAlgebra`,
  `WeakImpNelsonAlgebra.equivNelsonAlgebra`, `PaperLib.NelsonAlgebra.toQuasiNelsonAlgebra`,
  `PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra`, `PaperLib.NelsonAlgebra.nImp_eq_wimp`,
  `QuasiNelsonAlgebra.isNelson_iff_exists_nelsonAlgebra`,
  `QuasiNelsonAlgebra.ofHImp`, `QuasiNelsonAlgebra.ofHeytingAlgebra`: quasi-Nelson algebras,
  bridges and canonical equivalence with `PaperLib.NelsonAlgebra`, and residuated weak implication
  API.
- `CompleteDeMorganAlgebra`, `CompleteKleeneLattice`, `CompleteKleeneLattice.ofCompleteLattice`,
  `CompleteKleeneLattice.wimp`, `QuasiNelsonAlgebra.ofFrameMinimalAxioms`,
  `QuasiNelsonAlgebra.ofCompletelyDistrib`: diamond-free complete Kleene hierarchy and frame-based
  quasi-Nelson constructors.
- `Order.deMorganDualIrred`, `Order.kleeneIrredNeg`, `Order.kleeneIrredZero`,
  `Order.kleeneIrredPos`, `Order.HasKleeneInterpolation`: Monteiro's map, the $J^- / J^0 / J^+$
  partition, and the Kleene interpolation property.
- `QuasiNelsonAlgebra.isNelson_ofFrame_iff_hasKleeneInterpolation`,
  `QuasiNelsonAlgebra.isNelson_ofIsCompactlyGenerated_iff_hasKleeneInterpolation`,
  `QuasiNelsonAlgebra.isNelson_ofCompletelyDistrib_iff_hasKleeneInterpolation`,
  `QuasiNelsonAlgebra.exists_nelsonAlgebra_ofFrame_iff_hasKleeneInterpolation`,
  `QuasiNelsonAlgebra.exists_nelsonAlgebra_ofIsCompactlyGenerated_iff_hasKleeneInterpolation`,
  `QuasiNelsonAlgebra.exists_nelsonAlgebra_ofCompletelyDistrib_iff_hasKleeneInterpolation`:
  Järvinen–Radeleczki characterization of Nelson algebras (`PaperLib.NelsonAlgebra`) among Kleene
  frames and algebraic Kleene lattices.
- `KleeneThreeChain.instCompleteLattice`, `KleeneThreeChain.instCompleteKleeneLattice`,
  `KleeneThreeChain.instWeakImpNelsonAlgebra`, `CignoliButterfly`,
  `not_hasKleeneInterpolation_lowerSet_cignoliButterfly`,
  `not_isNelson_lowerSet_cignoliButterfly`, `QuasiNelsonAlgebra.exists_isNelson`,
  `QuasiNelsonAlgebra.exists_not_isNelson`: separating witnesses.

## References

* Jouni Järvinen, Sándor Radeleczki, *The structure of rough sets defined by reflexive
  relations*, arXiv:2412.10863 (2024) (source licensed under CC BY 4.0).
-/

public section

section QuasiNelsonAndNelson

open InvolutionLattice

/-- A **quasi-Nelson algebra** is a Kleene lattice $L$ equipped with a weak implication operation
$b \Rightarrow c$ (`wimp b c`) satisfying the residuation equivalence
$a \le b \Rightarrow c \iff a \wedge b \le b' \vee c$ for all $a, b, c \in L$. -/
class QuasiNelsonAlgebra (L : Type*) extends KleeneLattice L where
  /-- Weak implication $b \Rightarrow c$ on a quasi-Nelson algebra. -/
  wimp : L → L → L
  /-- Residuation characterization of weak implication:
  $a \le b \Rightarrow c \iff a \wedge b \le b' \vee c$. -/
  le_wimp_iff : ∀ a b c : L, a ≤ wimp b c ↔ a ⊓ b ≤ InvolutionLattice.inv b ⊔ c

attribute [simp] QuasiNelsonAlgebra.le_wimp_iff

/-- A **Nelson algebra** is a quasi-Nelson algebra whose weak implication satisfies the Nelson
import-export identity $(a \wedge b) \Rightarrow c = a \Rightarrow (b \Rightarrow c)$ for all
$a, b, c \in L$. -/
class WeakImpNelsonAlgebra (L : Type*) extends QuasiNelsonAlgebra L where
  /-- Import-export identity $(a \wedge b) \Rightarrow c = a \Rightarrow (b \Rightarrow c)$. -/
  wimp_inf_eq : ∀ a b c : L, wimp (a ⊓ b) c = wimp a (wimp b c)

namespace QuasiNelsonAlgebra

section

variable {L : Type*} [QuasiNelsonAlgebra L]

/-- Weak implication is antitone in its first argument and monotone in its second argument. -/
@[gcongr]
theorem wimp_le_wimp {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : wimp b c ≤ wimp a d := by
  rw [le_wimp_iff]
  calc
    wimp b c ⊓ a ≤ wimp b c ⊓ b := inf_le_inf_left (wimp b c) hab
    _ ≤ inv b ⊔ c := (le_wimp_iff (wimp b c) b c).mp le_rfl
    _ ≤ inv a ⊔ d := sup_le_sup (inv_antitone hab) hcd

/-- Self-implication in a quasi-Nelson algebra equals top: $a \Rightarrow a = \top$. -/
@[simp, grind =]
theorem wimp_self (a : L) : wimp a a = ⊤ :=
  top_le_iff.mp <| (le_wimp_iff ⊤ a a).mpr (inf_le_right.trans le_sup_right)

/-- In a quasi-Nelson algebra, $a' \vee b \le a \Rightarrow b$. -/
theorem inv_sup_le_wimp (a b : L) : inv a ⊔ b ≤ wimp a b :=
  (le_wimp_iff (inv a ⊔ b) a b).mpr inf_le_left

/-- In a quasi-Nelson algebra, $a \wedge (a \Rightarrow b) = a \wedge (a' \vee b)$. -/
theorem inf_wimp_eq (a b : L) : a ⊓ wimp a b = a ⊓ (inv a ⊔ b) := by
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    rw [inf_comm]
    exact (le_wimp_iff (wimp a b) a b).mp le_rfl
  · exact inf_le_inf_left a (inv_sup_le_wimp a b)

/-- Weak implication distributes over binary meets in its second argument:
$a \Rightarrow (b \wedge c) = (a \Rightarrow b) \wedge (a \Rightarrow c)$. -/
theorem wimp_inf_right_eq (a b c : L) : wimp a (b ⊓ c) = wimp a b ⊓ wimp a c := by
  apply eq_of_forall_le_iff
  intro x
  rw [le_inf_iff, le_wimp_iff, le_wimp_iff, le_wimp_iff, sup_inf_left, le_inf_iff]

/-- Weak implication absorbs `inv a ⊔` in its consequent:
$a \Rightarrow b = a \Rightarrow (a' \vee b)$. -/
theorem wimp_eq_wimp_inv_sup (a b : L) : wimp a b = wimp a (inv a ⊔ b) := by
  apply eq_of_forall_le_iff
  intro x
  rw [le_wimp_iff, le_wimp_iff, ← sup_assoc, sup_idem]

/-- Simplification form of `wimp_eq_wimp_inv_sup`:
$a \Rightarrow (a' \vee b) = a \Rightarrow b$. -/
@[simp]
theorem wimp_inv_sup_eq (a b : L) : wimp a (inv a ⊔ b) = wimp a b :=
  (wimp_eq_wimp_inv_sup a b).symm

/-- Characterization of when weak implication equals top:
$a \Rightarrow b = \top \iff a \le a' \vee b$. -/
@[simp, grind =]
theorem wimp_eq_top_iff {a b : L} : wimp a b = ⊤ ↔ a ≤ inv a ⊔ b := by
  rw [← top_le_iff, le_wimp_iff, top_inf_eq]

/-- Weak implication with top consequent equals top: $a \Rightarrow \top = \top$. -/
@[simp, grind =]
theorem wimp_top (a : L) : wimp a ⊤ = ⊤ :=
  wimp_eq_top_iff.mpr (le_top.trans le_sup_right)

/-- Weak implication from bottom antecedent equals top: $\bot \Rightarrow b = \top$. -/
@[simp, grind =]
theorem bot_wimp (b : L) : wimp (⊥ : L) b = ⊤ :=
  wimp_eq_top_iff.mpr bot_le

/-- Weak implication from top antecedent is the identity: $\top \Rightarrow b = b$. -/
@[simp, grind =]
theorem top_wimp (b : L) : wimp (⊤ : L) b = b := by
  apply eq_of_forall_le_iff
  intro x
  rw [le_wimp_iff, inf_top_eq, inv_top, bot_sup_eq]

/-- In every quasi-Nelson algebra, $a \Rightarrow (b \Rightarrow c) \le (a \wedge b) \Rightarrow c$.
-/
theorem wimp_inf_le_wimp_wimp (a b c : L) : wimp a (wimp b c) ≤ wimp (a ⊓ b) c := by
  rw [le_wimp_iff, ← inf_assoc]
  have ha : wimp a (wimp b c) ⊓ a ≤ inv a ⊔ wimp b c :=
    (le_wimp_iff (wimp a (wimp b c)) a (wimp b c)).mp le_rfl
  have hb : wimp b c ⊓ b ≤ inv b ⊔ c := (le_wimp_iff (wimp b c) b c).mp le_rfl
  calc
    (wimp a (wimp b c) ⊓ a) ⊓ b ≤ (inv a ⊔ wimp b c) ⊓ b := inf_le_inf_right b ha
    _ = (inv a ⊓ b) ⊔ (wimp b c ⊓ b) := inf_sup_right (inv a) (wimp b c) b
    _ ≤ (inv (a ⊓ b) ⊔ c) ⊔ (inv (a ⊓ b) ⊔ c) := by
      refine sup_le_sup ?_ ?_
      · rw [InvolutionLattice.inv_inf]
        exact inf_le_left.trans (le_sup_left.trans le_sup_left)
      · exact hb.trans (sup_le_sup_right (by rw [InvolutionLattice.inv_inf]; exact le_sup_right) c)
    _ = inv (a ⊓ b) ⊔ c := sup_idem _

end

private lemma wimp_le_wimp_of_eq {L : Type*} (q₁ q₂ : QuasiNelsonAlgebra L)
    (h : q₁.toKleeneLattice = q₂.toKleeneLattice) (a b : L) :
    @LE.le L q₁.toKleeneLattice.toLE (@wimp L q₁ a b) (@wimp L q₂ a b) := by
  have h2 := q₂.le_wimp_iff (@wimp L q₁ a b) a b
  change @LE.le L q₂.toKleeneLattice.toLE (@wimp L q₁ a b) (@wimp L q₂ a b) ↔
      @LE.le L q₂.toKleeneLattice.toLE
        (@Min.min L q₂.toKleeneLattice.toMin (@wimp L q₁ a b) a)
        (@Max.max L q₂.toKleeneLattice.toMax (q₂.toKleeneLattice.inv a) b) at h2
  rw [← h] at h2
  have h1 := (q₁.le_wimp_iff (@wimp L q₁ a b) a b).mp
    (@le_refl L q₁.toKleeneLattice.toPreorder _)
  exact h2.mpr h1

/-- Any two `QuasiNelsonAlgebra` structures on `L` sharing the same underlying `KleeneLattice`
have identical weak implication operations. -/
theorem wimp_unique {L : Type*} (q₁ q₂ : QuasiNelsonAlgebra L)
    (h : q₁.toKleeneLattice = q₂.toKleeneLattice) (a b : L) :
    @wimp L q₁ a b = @wimp L q₂ a b := by
  let _ := q₁.toKleeneLattice
  refine @le_antisymm L q₁.toKleeneLattice.toPartialOrder _ _
    (wimp_le_wimp_of_eq q₁ q₂ h a b) ?_
  have h21 := wimp_le_wimp_of_eq q₂ q₁ h.symm a b
  rwa [← h] at h21

/-- Predicate asserting that a quasi-Nelson algebra satisfies the Nelson import-export law
$(a \wedge b) \Rightarrow c = a \Rightarrow (b \Rightarrow c)$ for all $a, b, c \in L$. -/
@[expose]
def IsNelson (L : Type*) [QuasiNelsonAlgebra L] : Prop :=
  ∀ a b c : L, wimp (a ⊓ b) c = wimp a (wimp b c)

/-- Definitional unfolding of `QuasiNelsonAlgebra.IsNelson`. -/
lemma isNelson_iff (L : Type*) [QuasiNelsonAlgebra L] :
    IsNelson L ↔ ∀ a b c : L, wimp (a ⊓ b) c = wimp a (wimp b c) :=
  Iff.rfl

/-- Every `WeakImpNelsonAlgebra` satisfies `QuasiNelsonAlgebra.IsNelson`. -/
theorem IsNelson.of_weakImpNelsonAlgebra {L : Type*} [WeakImpNelsonAlgebra L] : IsNelson L :=
  WeakImpNelsonAlgebra.wimp_inf_eq

/-- Upgrade a `QuasiNelsonAlgebra` satisfying `QuasiNelsonAlgebra.IsNelson` to the canonical
`PaperLib.NelsonAlgebra` structure with `nImp := wimp`, sharing the underlying `KleeneLattice`
definitionally. Marked `@[instance_reducible]` rather than a global instance to prevent
typeclass diamonds. -/
@[expose, instance_reducible]
def toNelsonAlgebra {L : Type*} [QuasiNelsonAlgebra L] (h : IsNelson L) :
    PaperLib.NelsonAlgebra L where
  __ := ‹QuasiNelsonAlgebra L›.toKleeneLattice
  nImp := wimp
  nImp_self := wimp_self
  nImp_nImp a b c := (h a b c).symm
  inf_nImp_self := inf_wimp_eq

/-- Evaluation of `PaperLib.NelsonAlgebra.nImp` in `QuasiNelsonAlgebra.toNelsonAlgebra`. -/
lemma nImp_toNelsonAlgebra {L : Type*} [QuasiNelsonAlgebra L] (h : IsNelson L) (a b : L) :
    @PaperLib.NelsonAlgebra.nImp L (toNelsonAlgebra h) a b = wimp a b :=
  rfl

end QuasiNelsonAlgebra

namespace PaperLib.NelsonAlgebra

/-- Equip any canonical `PaperLib.NelsonAlgebra` with its residuated `QuasiNelsonAlgebra`
structure taking `wimp := nImp` and sharing the underlying `KleeneLattice` definitionally.
Marked `@[instance_reducible]` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toQuasiNelsonAlgebra (A : Type*) [NelsonAlgebra A] : QuasiNelsonAlgebra A where
  __ := ‹NelsonAlgebra A›.toKleeneLattice
  wimp := nImp
  le_wimp_iff := le_nImp_iff

/-- Evaluation of `QuasiNelsonAlgebra.wimp` in `PaperLib.NelsonAlgebra.toQuasiNelsonAlgebra`. -/
lemma wimp_toQuasiNelsonAlgebra (A : Type*) [NelsonAlgebra A] (a b : A) :
    @QuasiNelsonAlgebra.wimp A (toQuasiNelsonAlgebra A) a b = nImp a b :=
  rfl

/-- Any `PaperLib.NelsonAlgebra` and `QuasiNelsonAlgebra` sharing the same underlying
`KleeneLattice` have identical implication operations. -/
theorem nImp_eq_wimp {L : Type*} (N : NelsonAlgebra L) (Q : QuasiNelsonAlgebra L)
    (h : N.toKleeneLattice = Q.toKleeneLattice) (a b : L) :
    @nImp L N a b = @QuasiNelsonAlgebra.wimp L Q a b :=
  QuasiNelsonAlgebra.wimp_unique (@toQuasiNelsonAlgebra L N) Q h a b

/-- Every `PaperLib.NelsonAlgebra` satisfies `QuasiNelsonAlgebra.IsNelson` on its induced
`QuasiNelsonAlgebra` structure. -/
theorem isNelson (A : Type*) [NelsonAlgebra A] :
    @QuasiNelsonAlgebra.IsNelson A (toQuasiNelsonAlgebra A) :=
  fun a b c ↦ (nImp_nImp a b c).symm

/-- Equip any canonical `PaperLib.NelsonAlgebra` with a `WeakImpNelsonAlgebra` structure taking
`wimp := nImp` and sharing the underlying `KleeneLattice` definitionally. Marked
`@[instance_reducible]` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toWeakImpNelsonAlgebra (A : Type*) [NelsonAlgebra A] : WeakImpNelsonAlgebra A where
  __ := toQuasiNelsonAlgebra A
  wimp_inf_eq := isNelson A

/-- Evaluation of `QuasiNelsonAlgebra.wimp` in
`PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra`. -/
lemma wimp_toWeakImpNelsonAlgebra (A : Type*) [NelsonAlgebra A] (a b : A) :
    @QuasiNelsonAlgebra.wimp A (toWeakImpNelsonAlgebra A).toQuasiNelsonAlgebra a b = nImp a b :=
  rfl

end PaperLib.NelsonAlgebra

namespace QuasiNelsonAlgebra

/-- Upgrade a `QuasiNelsonAlgebra` satisfying `QuasiNelsonAlgebra.IsNelson` to a
`WeakImpNelsonAlgebra`, factoring through the canonical `PaperLib.NelsonAlgebra`. -/
@[expose, instance_reducible]
def toWeakImpNelsonAlgebra {L : Type*} [QuasiNelsonAlgebra L] (h : IsNelson L) :
    WeakImpNelsonAlgebra L :=
  @PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra L (toNelsonAlgebra h)

/-- Definitional unfolding of `QuasiNelsonAlgebra.toWeakImpNelsonAlgebra`. -/
lemma toWeakImpNelsonAlgebra_def {L : Type*} [QuasiNelsonAlgebra L] (h : IsNelson L) :
    toWeakImpNelsonAlgebra h =
      { ‹QuasiNelsonAlgebra L› with wimp_inf_eq := (isNelson_iff L).mp h } :=
  rfl

/-- Characterization of `QuasiNelsonAlgebra.IsNelson` in terms of `PaperLib.NelsonAlgebra`:
a quasi-Nelson algebra satisfies `IsNelson L` if and only if its underlying `KleeneLattice`
expands to a `PaperLib.NelsonAlgebra` (whose `nImp` then agrees automatically with `wimp`). -/
theorem isNelson_iff_exists_nelsonAlgebra {L : Type*} [QuasiNelsonAlgebra L] :
    IsNelson L ↔ ∃ N : PaperLib.NelsonAlgebra L,
      N.toKleeneLattice = ‹QuasiNelsonAlgebra L›.toKleeneLattice := by
  refine ⟨fun h ↦ ⟨toNelsonAlgebra h, rfl⟩, ?_⟩
  rintro ⟨N, hK⟩ a b c
  have hImp : ∀ x y : L, @PaperLib.NelsonAlgebra.nImp L N x y = wimp x y :=
    PaperLib.NelsonAlgebra.nImp_eq_wimp N ‹QuasiNelsonAlgebra L› hK
  have hmin :
      @Min.min L N.toKleeneLattice.toMin =
        @Min.min L ‹QuasiNelsonAlgebra L›.toKleeneLattice.toMin :=
    congrArg (fun k : KleeneLattice L ↦ @Min.min L k.toMin) hK
  rw [← hImp (a ⊓ b) c, ← hImp b c, ← hImp a (@PaperLib.NelsonAlgebra.nImp L N b c), ← hmin]
  exact (@PaperLib.NelsonAlgebra.nImp_nImp L N a b c).symm

/-- Construct a `QuasiNelsonAlgebra` from a `KleeneLattice` equipped with a Heyting implication
`himp`. -/
@[expose, instance_reducible]
def ofHImp {L : Type*} [KleeneLattice L] (himp : L → L → L)
    (le_himp_iff : ∀ a b c : L, a ≤ himp b c ↔ a ⊓ b ≤ c) : QuasiNelsonAlgebra L where
  wimp a b := himp a (inv a ⊔ b)
  le_wimp_iff _ _ _ := le_himp_iff _ _ _

/-- Definitional unfolding of `QuasiNelsonAlgebra.ofHImp`. -/
lemma ofHImp_def {L : Type*} [KleeneLattice L] (himp : L → L → L)
    (le_himp_iff : ∀ a b c : L, a ≤ himp b c ↔ a ⊓ b ≤ c) :
    ofHImp himp le_himp_iff =
      { ‹KleeneLattice L› with
        wimp := fun a b ↦ himp a (inv a ⊔ b)
        le_wimp_iff := fun _ _ _ ↦ le_himp_iff _ _ _ } :=
  rfl

/-- Evaluation of weak implication constructed by `QuasiNelsonAlgebra.ofHImp`. -/
@[simp]
lemma wimp_ofHImp {L : Type*} [KleeneLattice L] (himp : L → L → L)
    (le_himp_iff : ∀ a b c : L, a ≤ himp b c ↔ a ⊓ b ≤ c) (a b : L) :
    @wimp L (ofHImp himp le_himp_iff) a b = himp a (inv a ⊔ b) :=
  rfl

/-- Construct a `QuasiNelsonAlgebra` on an existing `HeytingAlgebra` by equipping it with an
antitone Kleene-regular involution, reusing the `HeytingAlgebra`'s `DistribLattice` and
`BoundedOrder` instances without creating lattice diamonds. -/
@[expose, instance_reducible]
def ofHeytingAlgebra {L : Type*} [HeytingAlgebra L] (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) : QuasiNelsonAlgebra L where
  __ := (inferInstance : DistribLattice L)
  __ := (inferInstance : BoundedOrder L)
  inv := inv
  inv_antitone := inv_antitone
  inv_inv := inv_inv
  kleene_cond := kleene_cond
  wimp a b := a ⇨ (inv a ⊔ b)
  le_wimp_iff _ _ _ := le_himp_iff

/-- Definitional unfolding of `QuasiNelsonAlgebra.ofHeytingAlgebra`. -/
lemma ofHeytingAlgebra_def {L : Type*} [HeytingAlgebra L] (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) :
    ofHeytingAlgebra inv inv_antitone inv_inv kleene_cond =
      { (inferInstance : DistribLattice L), (inferInstance : BoundedOrder L) with
        inv := inv
        inv_antitone := inv_antitone
        inv_inv := inv_inv
        kleene_cond := kleene_cond
        wimp := fun a b ↦ a ⇨ (inv a ⊔ b)
        le_wimp_iff := fun _ _ _ ↦ le_himp_iff } :=
  rfl

/-- Evaluation of the involution constructed by `QuasiNelsonAlgebra.ofHeytingAlgebra`. -/
@[simp]
lemma inv_ofHeytingAlgebra {L : Type*} [HeytingAlgebra L] (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) (a : L) :
    @InvolutionLattice.inv L
      (ofHeytingAlgebra inv inv_antitone inv_inv kleene_cond).toInvolutionLattice a = inv a :=
  rfl

/-- Evaluation of weak implication constructed by `QuasiNelsonAlgebra.ofHeytingAlgebra`. -/
@[simp]
lemma wimp_ofHeytingAlgebra {L : Type*} [HeytingAlgebra L] (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) (a b : L) :
    @wimp L (ofHeytingAlgebra inv inv_antitone inv_inv kleene_cond) a b = a ⇨ (inv a ⊔ b) :=
  rfl

end QuasiNelsonAlgebra

namespace WeakImpNelsonAlgebra

/-- Convert any `WeakImpNelsonAlgebra` to the canonical `PaperLib.NelsonAlgebra` structure
with `nImp := QuasiNelsonAlgebra.wimp`, sharing the underlying `KleeneLattice` definitionally.
Marked `@[instance_reducible]` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toNelsonAlgebra (L : Type*) [WeakImpNelsonAlgebra L] : PaperLib.NelsonAlgebra L :=
  QuasiNelsonAlgebra.toNelsonAlgebra QuasiNelsonAlgebra.IsNelson.of_weakImpNelsonAlgebra

/-- Evaluation of `PaperLib.NelsonAlgebra.nImp` in `WeakImpNelsonAlgebra.toNelsonAlgebra`. -/
lemma nImp_toNelsonAlgebra (L : Type*) [WeakImpNelsonAlgebra L] (a b : L) :
    @PaperLib.NelsonAlgebra.nImp L (toNelsonAlgebra L) a b = QuasiNelsonAlgebra.wimp a b :=
  rfl

/-- Passing from `WeakImpNelsonAlgebra` to `PaperLib.NelsonAlgebra` and back via
`PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra` recovers the original `WeakImpNelsonAlgebra`. -/
theorem toWeakImpNelsonAlgebra_toNelsonAlgebra (L : Type*) [W : WeakImpNelsonAlgebra L] :
    @PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra L (toNelsonAlgebra L) = W := by
  cases W with
  | mk _ =>
    cases ‹QuasiNelsonAlgebra L›
    rfl

end WeakImpNelsonAlgebra

namespace PaperLib.NelsonAlgebra

/-- Passing from `PaperLib.NelsonAlgebra` to `WeakImpNelsonAlgebra` and back via
`WeakImpNelsonAlgebra.toNelsonAlgebra` recovers the original `PaperLib.NelsonAlgebra`. -/
theorem toNelsonAlgebra_toWeakImpNelsonAlgebra (A : Type*) [N : NelsonAlgebra A] :
    @WeakImpNelsonAlgebra.toNelsonAlgebra A (toWeakImpNelsonAlgebra A) = N := by
  cases N
  rfl

end PaperLib.NelsonAlgebra

namespace WeakImpNelsonAlgebra

/-- Canonical bijection between `WeakImpNelsonAlgebra L` and the canonical carrier
`PaperLib.NelsonAlgebra L`. -/
@[expose]
def equivNelsonAlgebra (L : Type*) :
    WeakImpNelsonAlgebra L ≃ PaperLib.NelsonAlgebra L where
  toFun W := @toNelsonAlgebra L W
  invFun N := @PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra L N
  left_inv W := @toWeakImpNelsonAlgebra_toNelsonAlgebra L W
  right_inv N := @PaperLib.NelsonAlgebra.toNelsonAlgebra_toWeakImpNelsonAlgebra L N

/-- Action of `WeakImpNelsonAlgebra.equivNelsonAlgebra`. -/
@[simp]
lemma equivNelsonAlgebra_apply (L : Type*) (W : WeakImpNelsonAlgebra L) :
    equivNelsonAlgebra L W = @toNelsonAlgebra L W :=
  rfl

/-- Inverse action of `WeakImpNelsonAlgebra.equivNelsonAlgebra`. -/
@[simp]
lemma equivNelsonAlgebra_symm_apply (L : Type*) (N : PaperLib.NelsonAlgebra L) :
    (equivNelsonAlgebra L).symm N = @PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra L N :=
  rfl

end WeakImpNelsonAlgebra

end QuasiNelsonAndNelson

section CompleteKleeneHierarchy

open InvolutionLattice

/-- A **complete De Morgan algebra** is a complete distributive lattice equipped with an
order-reversing involution, merging `CompleteLattice` and `InvolutionLattice.DeMorganAlgebra`
without lattice or bound diamonds. -/
class CompleteDeMorganAlgebra (L : Type*) extends
    CompleteLattice L, InvolutionLattice.DeMorganAlgebra L

/-- A **complete Kleene lattice** is a complete De Morgan algebra satisfying Kleene regularity,
merging `CompleteDeMorganAlgebra` and `KleeneLattice` without lattice or bound diamonds. -/
class CompleteKleeneLattice (L : Type*) extends CompleteDeMorganAlgebra L, KleeneLattice L

namespace CompleteDeMorganAlgebra

variable {L : Type*} [CompleteDeMorganAlgebra L]

/-- Complete De Morgan law for arbitrary suprema: $(\bigvee S)' = \bigwedge ((\cdot') '' S)$. -/
@[simp, grind =]
theorem inv_sSup (S : Set L) :
    InvolutionLattice.inv (sSup S) = sInf (InvolutionLattice.inv '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact inv_antitone (le_sSup hs)
  · exact le_inv_iff_inv_le.mpr <| sSup_le fun s hs ↦ le_inv_iff_inv_le.mpr (sInf_le ⟨s, hs, rfl⟩)

/-- Complete De Morgan law for arbitrary infima: $(\bigwedge S)' = \bigvee ((\cdot') '' S)$. -/
@[simp, grind =]
theorem inv_sInf (S : Set L) :
    InvolutionLattice.inv (sInf S) = sSup (InvolutionLattice.inv '' S) := by
  apply le_antisymm
  · exact inv_le_iff_le_inv.mpr <| le_sInf fun s hs ↦ inv_le_iff_le_inv.mpr (le_sSup ⟨s, hs, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact inv_antitone (sInf_le hs)

end CompleteDeMorganAlgebra

namespace CompleteKleeneLattice

/-- Construct a `CompleteKleeneLattice` from an existing `CompleteLattice`, a distributivity proof,
and an antitone Kleene-regular involution, preserving the given `CompleteLattice` without
diamonds. -/
@[expose, instance_reducible]
def ofCompleteLattice {L : Type*} [CompleteLattice L]
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) : CompleteKleeneLattice L where
  __ := ‹CompleteLattice L›
  le_sup_inf := h_distrib
  inv := inv
  inv_antitone := inv_antitone
  inv_inv := inv_inv
  kleene_cond := kleene_cond

/-- Definitional unfolding of `CompleteKleeneLattice.ofCompleteLattice`. -/
lemma ofCompleteLattice_def {L : Type*} [CompleteLattice L]
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) :
    ofCompleteLattice h_distrib inv inv_antitone inv_inv kleene_cond =
      { ‹CompleteLattice L› with
        le_sup_inf := h_distrib
        inv := inv
        inv_antitone := inv_antitone
        inv_inv := inv_inv
        kleene_cond := kleene_cond } :=
  rfl

/-- Evaluation of the involution constructed by `CompleteKleeneLattice.ofCompleteLattice`. -/
@[simp]
lemma inv_ofCompleteLattice {L : Type*} [CompleteLattice L]
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (inv : L → L)
    (inv_antitone : ∀ ⦃a b : L⦄, a ≤ b → inv b ≤ inv a) (inv_inv : ∀ a : L, inv (inv a) = a)
    (kleene_cond : ∀ a b : L, a ⊓ inv a ≤ b ⊔ inv b) (a : L) :
    @InvolutionLattice.inv L
      (ofCompleteLattice h_distrib inv inv_antitone inv_inv kleene_cond).toInvolutionLattice a =
      inv a :=
  rfl

/-- Canonical frame weak implication on a complete Kleene lattice:
$a \Rightarrow b = \bigvee \{x \in L \mid x \wedge a \le a' \vee b\}$. -/
@[expose]
noncomputable def wimp {L : Type*} [CompleteKleeneLattice L] (a b : L) : L :=
  sSup {x : L | x ⊓ a ≤ inv a ⊔ b}

/-- Definitional unfolding of `CompleteKleeneLattice.wimp`. -/
lemma wimp_def {L : Type*} [CompleteKleeneLattice L] (a b : L) :
    wimp a b = sSup {x : L | x ⊓ a ≤ inv a ⊔ b} :=
  rfl

end CompleteKleeneLattice

namespace QuasiNelsonAlgebra

/-- Equip a `CompleteKleeneLattice` satisfying `Order.Frame.MinimalAxioms` with its canonical
frame-residuated `QuasiNelsonAlgebra` structure. -/
@[expose, instance_reducible]
noncomputable def ofFrameMinimalAxioms {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) : QuasiNelsonAlgebra L where
  wimp := CompleteKleeneLattice.wimp
  le_wimp_iff a b c := by
    let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
    exact le_himp_iff (α := L) (a := a) (b := b) (c := InvolutionLattice.inv b ⊔ c)

/-- Definitional unfolding of `QuasiNelsonAlgebra.ofFrameMinimalAxioms`. -/
lemma ofFrameMinimalAxioms_def {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) :
    ofFrameMinimalAxioms hF =
      { ‹CompleteKleeneLattice L›.toKleeneLattice with
        wimp := CompleteKleeneLattice.wimp
        le_wimp_iff := (ofFrameMinimalAxioms hF).le_wimp_iff } :=
  rfl

/-- Evaluation of weak implication constructed by `QuasiNelsonAlgebra.ofFrameMinimalAxioms`. -/
@[simp]
lemma wimp_ofFrameMinimalAxioms {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) (a b : L) :
    @wimp L (ofFrameMinimalAxioms hF) a b = CompleteKleeneLattice.wimp a b :=
  rfl

/-- Equip a `CompleteKleeneLattice` satisfying `CompletelyDistribLattice.MinimalAxioms` with its
canonical `QuasiNelsonAlgebra` structure. -/
@[expose, instance_reducible]
noncomputable def ofCompletelyDistrib {L : Type*} [CompleteKleeneLattice L]
    (hCD : CompletelyDistribLattice.MinimalAxioms L) : QuasiNelsonAlgebra L :=
  ofFrameMinimalAxioms hCD.toCompleteDistribLattice.toFrame

/-- Definitional unfolding of `QuasiNelsonAlgebra.ofCompletelyDistrib`. -/
lemma ofCompletelyDistrib_def {L : Type*} [CompleteKleeneLattice L]
    (hCD : CompletelyDistribLattice.MinimalAxioms L) :
    ofCompletelyDistrib hCD = ofFrameMinimalAxioms hCD.toCompleteDistribLattice.toFrame :=
  rfl

/-- Evaluation of weak implication constructed by `QuasiNelsonAlgebra.ofCompletelyDistrib`. -/
@[simp]
lemma wimp_ofCompletelyDistrib {L : Type*} [CompleteKleeneLattice L]
    (hCD : CompletelyDistribLattice.MinimalAxioms L) (a b : L) :
    @wimp L (ofCompletelyDistrib hCD) a b = CompleteKleeneLattice.wimp a b :=
  rfl

end QuasiNelsonAlgebra

end CompleteKleeneHierarchy

section MonteiroGAndInterpolation

open InvolutionLattice

namespace Order

section CompleteDeMorgan

variable {L : Type*} [CompleteDeMorganAlgebra L]

/-- Monteiro's map $g(j) = \bigwedge \{x \in L \mid x \not\le j'\}$ on a complete De Morgan
algebra. -/
@[expose]
def deMorganDualIrred (j : L) : L :=
  sInf {x : L | ¬ x ≤ inv j}

/-- Definitional unfolding of `Order.deMorganDualIrred`. -/
lemma deMorganDualIrred_def (j : L) :
    deMorganDualIrred j = sInf {x : L | ¬ x ≤ inv j} :=
  rfl

/-- For any completely join-prime element $j$ in a complete De Morgan algebra,
$g(j) \not\le j'$. -/
theorem deMorganDualIrred_not_le_inv_of_completeSupPrime {j : L} (hj : CompleteSupPrime j) :
    ¬ deMorganDualIrred j ≤ inv j := by
  intro hle
  have hsup : j ≤ sSup (InvolutionLattice.inv '' {x : L | ¬ x ≤ inv j}) := by
    rw [← CompleteDeMorganAlgebra.inv_sInf, ← deMorganDualIrred_def]
    exact le_inv_iff_inv_le.mpr hle
  obtain ⟨_, ⟨x, hx, rfl⟩, hjx⟩ := hj _ hsup
  exact hx (le_inv_iff_inv_le.mp hjx)

/-- For any completely join-irreducible element $j$ in a complete De Morgan frame,
$g(j) \not\le j'$. -/
theorem deMorganDualIrred_not_le_inv (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) : ¬ deMorganDualIrred j ≤ inv j := by
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  exact deMorganDualIrred_not_le_inv_of_completeSupPrime (CompleteSupPrime.of_completeSupIrred hj)

/-- Characterization of the principal up-set of $g(j)$ for a completely join-prime element $j$:
$g(j) \le x \iff x \not\le j'$. -/
theorem deMorganDualIrred_le_iff_of_completeSupPrime {j : L} (hj : CompleteSupPrime j) (x : L) :
    deMorganDualIrred j ≤ x ↔ ¬ x ≤ inv j :=
  ⟨fun hgx hx ↦ deMorganDualIrred_not_le_inv_of_completeSupPrime hj (hgx.trans hx),
    fun hx ↦ sInf_le hx⟩

/-- Characterization of the principal up-set of $g(j)$ for a completely join-irreducible element
$j$ in a complete De Morgan frame: $g(j) \le x \iff x \not\le j'$. -/
theorem deMorganDualIrred_le_iff (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) (x : L) : deMorganDualIrred j ≤ x ↔ ¬ x ≤ inv j := by
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  exact deMorganDualIrred_le_iff_of_completeSupPrime (CompleteSupPrime.of_completeSupIrred hj) x

/-- If $j$ is completely join-prime in a complete De Morgan algebra, then so is $g(j)$. -/
theorem completeSupPrime_deMorganDualIrred_of_completeSupPrime {j : L}
    (hj : CompleteSupPrime j) : CompleteSupPrime (deMorganDualIrred j) := by
  intro S hS
  rw [deMorganDualIrred_le_iff_of_completeSupPrime hj, sSup_le_iff] at hS
  push Not at hS
  obtain ⟨s, hs, hns⟩ := hS
  exact ⟨s, hs, (deMorganDualIrred_le_iff_of_completeSupPrime hj s).mpr hns⟩

/-- In a complete De Morgan frame, $g(j)$ is completely join-prime whenever $j$ is completely
join-irreducible. -/
theorem completeSupPrime_deMorganDualIrred (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) : CompleteSupPrime (deMorganDualIrred j) := by
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  exact completeSupPrime_deMorganDualIrred_of_completeSupPrime
    (CompleteSupPrime.of_completeSupIrred hj)

/-- In a complete De Morgan frame, $g(j)$ is completely join-irreducible whenever $j$ is
completely join-irreducible. -/
theorem completeSupIrred_deMorganDualIrred (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) : CompleteSupIrred (deMorganDualIrred j) :=
  (completeSupPrime_deMorganDualIrred hF hj).completeSupIrred

/-- Axiom `(J1)`: Monteiro's map $g$ is antitone on any complete De Morgan algebra. -/
theorem deMorganDualIrred_anti : Antitone (deMorganDualIrred (L := L)) := by
  intro a b hab
  refine sInf_le_sInf fun x hx hxb ↦ hx (hxb.trans (inv_antitone hab))

/-- Axiom `(J2)` for completely join-prime elements: $g(g(j)) = j$. -/
@[simp, grind =]
theorem deMorganDualIrred_deMorganDualIrred_of_completeSupPrime {j : L}
    (hj : CompleteSupPrime j) : deMorganDualIrred (deMorganDualIrred j) = j := by
  have heq : {x : L | ¬ x ≤ inv (deMorganDualIrred j)} = {x : L | j ≤ x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [le_inv_iff_inv_le, deMorganDualIrred_le_iff_of_completeSupPrime hj, not_not,
      InvolutionLattice.inv_le_inv_iff]
  rw [deMorganDualIrred_def, heq]
  exact le_antisymm (sInf_le le_rfl) (le_sInf fun _ hx ↦ hx)

/-- Axiom `(J2)` in a complete De Morgan frame: $g(g(j)) = j$ for every completely
join-irreducible element $j$. -/
@[simp, grind =]
theorem deMorganDualIrred_deMorganDualIrred (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) : deMorganDualIrred (deMorganDualIrred j) = j := by
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  exact deMorganDualIrred_deMorganDualIrred_of_completeSupPrime
    (CompleteSupPrime.of_completeSupIrred hj)

end CompleteDeMorgan

section CompleteKleene

variable {L : Type*} [CompleteKleeneLattice L]

/-- Axiom `(J3)`: in any complete Kleene frame, every completely join-irreducible element $j$ is
comparable with $g(j)$, i.e., $j \le g(j) \lor g(j) \le j$. -/
theorem le_deMorganDualIrred_or_deMorganDualIrred_le (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) : j ≤ deMorganDualIrred j ∨ deMorganDualIrred j ≤ j := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2⟩
  have hj_le_inv : j ≤ inv j :=
    not_not.mp ((deMorganDualIrred_le_iff hF hj j).not.mp hn2)
  have hgj_irred : CompleteSupIrred (deMorganDualIrred j) :=
    completeSupIrred_deMorganDualIrred hF hj
  have hgj_not : ¬ deMorganDualIrred (deMorganDualIrred j) ≤ deMorganDualIrred j := by
    rwa [deMorganDualIrred_deMorganDualIrred hF hj]
  have hgj_le_inv : deMorganDualIrred j ≤ inv (deMorganDualIrred j) :=
    not_not.mp ((deMorganDualIrred_le_iff hF hgj_irred (deMorganDualIrred j)).not.mp hgj_not)
  have hk := PseudoKleeneAlgebra.inf_inv_le_sup_inv (deMorganDualIrred j) j
  rw [inf_eq_left.mpr hgj_le_inv, sup_eq_right.mpr hj_le_inv] at hk
  exact deMorganDualIrred_not_le_inv hF hj hk

variable (L) in
/-- Negative join-irreducibles $J^-(L) = \{j \in J(L) \mid j < g(j)\}$. -/
@[expose]
def kleeneIrredNeg : Set L :=
  {j : L | CompleteSupIrred j ∧ j < deMorganDualIrred j}

variable (L) in
/-- Self-dual join-irreducibles $J^0(L) = \{j \in J(L) \mid j = g(j)\}$. -/
@[expose]
def kleeneIrredZero : Set L :=
  {j : L | CompleteSupIrred j ∧ j = deMorganDualIrred j}

variable (L) in
/-- Positive join-irreducibles $J^+(L) = \{j \in J(L) \mid g(j) < j\}$. -/
@[expose]
def kleeneIrredPos : Set L :=
  {j : L | CompleteSupIrred j ∧ deMorganDualIrred j < j}

/-- Membership characterization for `Order.kleeneIrredNeg`. -/
@[simp, grind =]
lemma mem_kleeneIrredNeg_iff {j : L} :
    j ∈ kleeneIrredNeg L ↔ CompleteSupIrred j ∧ j < deMorganDualIrred j :=
  Iff.rfl

/-- Membership characterization for `Order.kleeneIrredZero`. -/
@[simp, grind =]
lemma mem_kleeneIrredZero_iff {j : L} :
    j ∈ kleeneIrredZero L ↔ CompleteSupIrred j ∧ j = deMorganDualIrred j :=
  Iff.rfl

/-- Membership characterization for `Order.kleeneIrredPos`. -/
@[simp, grind =]
lemma mem_kleeneIrredPos_iff {j : L} :
    j ∈ kleeneIrredPos L ↔ CompleteSupIrred j ∧ deMorganDualIrred j < j :=
  Iff.rfl

/-- Every completely join-irreducible element in a complete Kleene frame lies in $J^-$, $J^0$, or
$J^+$. -/
theorem mem_kleeneIrredNeg_or_zero_or_pos (hF : Order.Frame.MinimalAxioms L) {j : L}
    (hj : CompleteSupIrred j) :
    j ∈ kleeneIrredNeg L ∨ j ∈ kleeneIrredZero L ∨ j ∈ kleeneIrredPos L := by
  rcases le_deMorganDualIrred_or_deMorganDualIrred_le hF hj with h1 | h2
  · rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inl ⟨hj, hlt⟩
    · exact Or.inr (Or.inl ⟨hj, heq⟩)
  · rcases lt_or_eq_of_le h2 with hlt | heq
    · exact Or.inr (Or.inr ⟨hj, hlt⟩)
    · exact Or.inr (Or.inl ⟨hj, heq.symm⟩)

/-- $J^-(L)$ and $J^0(L)$ are disjoint. -/
theorem disjoint_kleeneIrredNeg_zero : Disjoint (kleeneIrredNeg L) (kleeneIrredZero L) := by
  rw [Set.disjoint_left]
  rintro j ⟨_, hlt⟩ ⟨_, heq⟩
  exact hlt.ne heq

/-- $J^-(L)$ and $J^+(L)$ are disjoint. -/
theorem disjoint_kleeneIrredNeg_pos : Disjoint (kleeneIrredNeg L) (kleeneIrredPos L) := by
  rw [Set.disjoint_left]
  rintro j ⟨_, hlt₁⟩ ⟨_, hlt₂⟩
  exact hlt₁.asymm hlt₂

/-- $J^0(L)$ and $J^+(L)$ are disjoint. -/
theorem disjoint_kleeneIrredZero_pos : Disjoint (kleeneIrredZero L) (kleeneIrredPos L) := by
  rw [Set.disjoint_left]
  rintro j ⟨_, heq⟩ ⟨_, hlt⟩
  exact hlt.ne' heq

/-- For any completely join-irreducible element $j$ in a complete Kleene frame,
$j \in J^-(L) \iff g(j) \in J^+(L)$. -/
theorem mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos (hF : Order.Frame.MinimalAxioms L)
    {j : L} (hj : CompleteSupIrred j) :
    j ∈ kleeneIrredNeg L ↔ deMorganDualIrred j ∈ kleeneIrredPos L := by
  simp only [mem_kleeneIrredNeg_iff, mem_kleeneIrredPos_iff,
    deMorganDualIrred_deMorganDualIrred hF hj]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨completeSupIrred_deMorganDualIrred hF hj, hlt⟩,
    fun ⟨_, hlt⟩ ↦ ⟨hj, hlt⟩⟩

/-- For any completely join-irreducible element $j$ in a complete Kleene frame,
$g(j) \in J^+(L) \iff j \in J^-(L)$. -/
theorem deMorganDualIrred_mem_kleeneIrredPos_iff (hF : Order.Frame.MinimalAxioms L)
    {j : L} (hj : CompleteSupIrred j) :
    deMorganDualIrred j ∈ kleeneIrredPos L ↔ j ∈ kleeneIrredNeg L :=
  (mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos hF hj).symm

/-- Characterization of $J^-(L)$ in any complete Kleene frame:
$J^-(L) = \{j \in J(L) \mid j \le j'\}$. -/
theorem kleeneIrredNeg_eq_setOf_le_inv (hF : Order.Frame.MinimalAxioms L) :
    kleeneIrredNeg L = {j : L | CompleteSupIrred j ∧ j ≤ inv j} := by
  ext j
  simp only [mem_kleeneIrredNeg_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hj, hlt⟩ ↦ ?_, fun ⟨hj, hle⟩ ↦ ?_⟩
  · refine ⟨hj, ?_⟩
    exact not_not.mp ((deMorganDualIrred_le_iff hF hj j).not.mp hlt.not_ge)
  · refine ⟨hj, ?_⟩
    have hnot : ¬ deMorganDualIrred j ≤ j :=
      (deMorganDualIrred_le_iff hF hj j).not.mpr (not_not.mpr hle)
    rcases le_deMorganDualIrred_or_deMorganDualIrred_le hF hj with hle' | hge
    · exact lt_of_le_not_ge hle' hnot
    · exact absurd hge hnot

variable (L) in
/-- **Kleene interpolation** on a complete Kleene lattice $L$: whenever completely join-irreducible
elements $p, q$ satisfy $p, q \le g(p)$ and $p, q \le g(q)$, there exists a completely
join-irreducible element $k$ with $p, q \le k \le g(p), g(q)$. -/
@[expose]
def HasKleeneInterpolation : Prop :=
  ∀ ⦃p q : L⦄, CompleteSupIrred p → CompleteSupIrred q →
    p ≤ deMorganDualIrred p → p ≤ deMorganDualIrred q →
    q ≤ deMorganDualIrred p → q ≤ deMorganDualIrred q →
    ∃ k : L, CompleteSupIrred k ∧ p ≤ k ∧ q ≤ k ∧
      k ≤ deMorganDualIrred p ∧ k ≤ deMorganDualIrred q

/-- Definitional equivalence for `Order.HasKleeneInterpolation`. -/
lemma hasKleeneInterpolation_iff :
    HasKleeneInterpolation L ↔
      ∀ ⦃p q : L⦄, CompleteSupIrred p → CompleteSupIrred q →
        p ≤ deMorganDualIrred p → p ≤ deMorganDualIrred q →
        q ≤ deMorganDualIrred p → q ≤ deMorganDualIrred q →
        ∃ k : L, CompleteSupIrred k ∧ p ≤ k ∧ q ≤ k ∧
          k ≤ deMorganDualIrred p ∧ k ≤ deMorganDualIrred q :=
  Iff.rfl

end CompleteKleene

end Order

namespace QuasiNelsonAlgebra

open InvolutionLattice Order

private lemma isNelson_of_hasKleeneInterpolation {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) [Order.IsSupSpatial L]
    (hInterp : Order.HasKleeneInterpolation L) :
    @IsNelson L (ofFrameMinimalAxioms hF) := by
  let _ : QuasiNelsonAlgebra L := ofFrameMinimalAxioms hF
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  intro a b c
  refine le_antisymm ?_ (wimp_inf_le_wimp_wimp a b c)
  rw [Order.IsSupSpatial.isSupDense_completeSupIrred.le_iff]
  intro p hp hpw
  rw [le_wimp_iff] at hpw ⊢
  rw [Order.IsSupSpatial.isSupDense_completeSupIrred.le_iff]
  intro q hq hqpa
  have hqp : q ≤ p := hqpa.trans inf_le_left
  have hqa : q ≤ a := hqpa.trans inf_le_right
  by_cases hqa' : q ≤ inv a
  · exact hqa'.trans le_sup_left
  · refine le_trans ?_ le_sup_right
    rw [le_wimp_iff, Order.IsSupSpatial.isSupDense_completeSupIrred.le_iff]
    intro r hr hrqb
    have hrq : r ≤ q := hrqb.trans inf_le_left
    have hrb : r ≤ b := hrqb.trans inf_le_right
    by_contra hnr
    have hnb : ¬ r ≤ inv b := fun h ↦ hnr (h.trans le_sup_left)
    have hgrb : deMorganDualIrred r ≤ b :=
      (deMorganDualIrred_le_iff hF hr b).mpr (fun h ↦ hnb (le_inv_iff_inv_le.mp h))
    have hsplit : ∀ {x : L}, x ≤ p → x ≤ a → x ≤ b → x ≤ inv a ⊔ (inv b ⊔ c) :=
      fun hxp hxa hxb ↦ by
        have h' := (le_inf hxp (le_inf hxa hxb)).trans hpw
        rwa [InvolutionLattice.inv_inf, sup_assoc] at h'
    have hprime_r := CompleteSupPrime.of_completeSupIrred hr
    have hria : r ≤ inv a :=
      (hprime_r.supPrime.le_sup.mp (hsplit (hrq.trans hqp) (hrq.trans hqa) hrb)).resolve_right hnr
    have hra : r ≤ a := hrq.trans hqa
    have hrinvr : r ≤ inv r := hra.trans (le_inv_iff_inv_le.mp hria)
    have hnot_gr : ¬ deMorganDualIrred r ≤ r :=
      (deMorganDualIrred_le_iff hF hr r).not.mpr (not_not.mpr hrinvr)
    have hrgr : r ≤ deMorganDualIrred r :=
      (le_deMorganDualIrred_or_deMorganDualIrred_le hF hr).resolve_right hnot_gr
    rcases le_deMorganDualIrred_or_deMorganDualIrred_le hF hq with hqgq | hgqq
    · have hqb : q ≤ b := hqgq.trans ((deMorganDualIrred_anti hrq).trans hgrb)
      have hprime_q := CompleteSupPrime.of_completeSupIrred hq
      rcases hprime_q.supPrime.le_sup.mp (hsplit hqp hqa hqb) with hqia | hqibc
      · exact hqa' hqia
      · exact hnr (hrq.trans hqibc)
    · have hgq_irred : CompleteSupIrred (deMorganDualIrred q) :=
        completeSupIrred_deMorganDualIrred hF hq
      have hggq : deMorganDualIrred (deMorganDualIrred q) = q :=
        deMorganDualIrred_deMorganDualIrred hF hq
      obtain ⟨k, hk, hgqk, hrk, hkq, hkgr⟩ := hInterp hgq_irred hr
        (by rw [hggq]; exact hgqq)
        (deMorganDualIrred_anti hrq)
        (by rw [hggq]; exact hrq)
        hrgr
      rw [hggq] at hkq
      have hprime_k := CompleteSupPrime.of_completeSupIrred hk
      rcases hprime_k.supPrime.le_sup.mp
          (hsplit (hkq.trans hqp) (hkq.trans hqa) (hkgr.trans hgrb)) with hkia | hkibc
      · have hgq_inv : deMorganDualIrred q ≤ inv q := by
          rw [← le_inv_iff_inv_le]
          exact hqa.trans (le_inv_iff_inv_le.mp (hgqk.trans hkia))
        exact deMorganDualIrred_not_le_inv hF hq hgq_inv
      · exact hnr (hrk.trans hkibc)

private lemma hasKleeneInterpolation_of_isNelson {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) [Order.IsSupSpatial L]
    (hN : @IsNelson L (ofFrameMinimalAxioms hF)) :
    Order.HasKleeneInterpolation L := by
  let _ : QuasiNelsonAlgebra L := ofFrameMinimalAxioms hF
  let _ : Order.Frame L := Order.Frame.ofMinimalAxioms hF
  intro p q hp hq hpp hpq hqp hqq
  by_contra hnone
  have hinf_le : deMorganDualIrred p ⊓ deMorganDualIrred q ≤
      inv (deMorganDualIrred p ⊓ deMorganDualIrred q) := by
    rw [Order.IsSupSpatial.isSupDense_completeSupIrred.le_iff]
    intro j hj hjle
    rw [InvolutionLattice.inv_inf]
    by_cases hpj : p ≤ j
    · by_cases hqj : q ≤ j
      · exact False.elim (hnone ⟨j, hj, hpj, hqj, hjle.trans inf_le_left, hjle.trans inf_le_right⟩)
      · have hgj : deMorganDualIrred q ≤ inv j :=
          (deMorganDualIrred_le_iff hF hq (inv j)).mpr
            fun h ↦ hqj (InvolutionLattice.inv_le_inv_iff.mp h)
        exact (le_inv_iff_inv_le.mpr hgj).trans le_sup_right
    · have hgp : deMorganDualIrred p ≤ inv j :=
        (deMorganDualIrred_le_iff hF hp (inv j)).mpr
          fun h ↦ hpj (InvolutionLattice.inv_le_inv_iff.mp h)
      exact (le_inv_iff_inv_le.mpr hgp).trans le_sup_left
  have htop1 : (⊤ : L) ≤ wimp (deMorganDualIrred p ⊓ deMorganDualIrred q) ⊥ := by
    rw [le_wimp_iff, top_inf_eq, sup_bot_eq]
    exact hinf_le
  have htop2 : (⊤ : L) ≤ wimp (deMorganDualIrred p) (wimp (deMorganDualIrred q) ⊥) := by
    rwa [← hN (deMorganDualIrred p) (deMorganDualIrred q) ⊥]
  rw [le_wimp_iff, top_inf_eq] at htop2
  have hprime_gp := completeSupPrime_deMorganDualIrred hF hp
  rcases hprime_gp.supPrime.le_sup.mp htop2 with hgp_inv | hgp_wimp
  · exact deMorganDualIrred_not_le_inv hF hp (le_inv_iff_inv_le.mp (hpp.trans hgp_inv))
  · rw [le_wimp_iff, sup_bot_eq] at hgp_wimp
    have hq_inv : q ≤ inv (deMorganDualIrred q) := (le_inf hqp hqq).trans hgp_wimp
    exact deMorganDualIrred_not_le_inv hF hq (le_inv_iff_inv_le.mp hq_inv)

/-- **Järvinen–Radeleczki interpolation theorem** (frame version): a spatial complete Kleene frame
is a Nelson algebra if and only if it satisfies `Order.HasKleeneInterpolation`. -/
theorem isNelson_ofFrame_iff_hasKleeneInterpolation {L : Type*} [CompleteKleeneLattice L]
    (hF : Order.Frame.MinimalAxioms L) [Order.IsSupSpatial L] :
    @IsNelson L (ofFrameMinimalAxioms hF) ↔ Order.HasKleeneInterpolation L :=
  ⟨hasKleeneInterpolation_of_isNelson hF, isNelson_of_hasKleeneInterpolation hF⟩

/-- **Järvinen–Radeleczki interpolation theorem** (algebraic lattice version): an algebraic
(`IsCompactlyGenerated`) complete Kleene lattice is a Nelson algebra if and only if it satisfies
`Order.HasKleeneInterpolation`. -/
theorem isNelson_ofIsCompactlyGenerated_iff_hasKleeneInterpolation {L : Type*}
    [CompleteKleeneLattice L] [IsCompactlyGenerated L] :
    @IsNelson L
      (ofFrameMinimalAxioms
        (Order.Frame.minimalAxioms_of_isCompactlyGenerated (fun _ _ _ ↦ inf_sup_left _ _ _))) ↔
      Order.HasKleeneInterpolation L := by
  let _ : Order.IsSupSpatial L :=
    Order.isSupSpatial_of_isCompactlyGenerated_orderDualIso (InvolutionLattice.selfDualOrderIso L)
  exact isNelson_ofFrame_iff_hasKleeneInterpolation _

/-- **Järvinen–Radeleczki interpolation theorem** (completely distributive version): a spatial
completely distributive Kleene lattice is a Nelson algebra if and only if it satisfies
`Order.HasKleeneInterpolation`. -/
theorem isNelson_ofCompletelyDistrib_iff_hasKleeneInterpolation {L : Type*}
    [CompleteKleeneLattice L] (hCD : CompletelyDistribLattice.MinimalAxioms L)
    [Order.IsSupSpatial L] :
    @IsNelson L (ofCompletelyDistrib hCD) ↔ Order.HasKleeneInterpolation L :=
  isNelson_ofFrame_iff_hasKleeneInterpolation hCD.toCompleteDistribLattice.toFrame

/-- **Järvinen–Radeleczki interpolation theorem** for `PaperLib.NelsonAlgebra` (frame version):
a spatial complete Kleene frame expands to a canonical `PaperLib.NelsonAlgebra` if and only if
it satisfies `Order.HasKleeneInterpolation`. -/
theorem exists_nelsonAlgebra_ofFrame_iff_hasKleeneInterpolation {L : Type*}
    [CompleteKleeneLattice L] (hF : Order.Frame.MinimalAxioms L) [Order.IsSupSpatial L] :
    (∃ N : PaperLib.NelsonAlgebra L,
      N.toKleeneLattice = ‹CompleteKleeneLattice L›.toKleeneLattice) ↔
      Order.HasKleeneInterpolation L := by
  let _ : QuasiNelsonAlgebra L := ofFrameMinimalAxioms hF
  exact (isNelson_iff_exists_nelsonAlgebra (L := L)).symm.trans
    (isNelson_ofFrame_iff_hasKleeneInterpolation hF)

/-- **Järvinen–Radeleczki interpolation theorem** for `PaperLib.NelsonAlgebra` (algebraic lattice
version): an algebraic (`IsCompactlyGenerated`) complete Kleene lattice expands to a canonical
`PaperLib.NelsonAlgebra` if and only if it satisfies `Order.HasKleeneInterpolation`. -/
theorem exists_nelsonAlgebra_ofIsCompactlyGenerated_iff_hasKleeneInterpolation {L : Type*}
    [CompleteKleeneLattice L] [IsCompactlyGenerated L] :
    (∃ N : PaperLib.NelsonAlgebra L,
      N.toKleeneLattice = ‹CompleteKleeneLattice L›.toKleeneLattice) ↔
      Order.HasKleeneInterpolation L := by
  let _ : QuasiNelsonAlgebra L := ofFrameMinimalAxioms
    (Order.Frame.minimalAxioms_of_isCompactlyGenerated (fun _ _ _ ↦ inf_sup_left _ _ _))
  exact (isNelson_iff_exists_nelsonAlgebra (L := L)).symm.trans
    isNelson_ofIsCompactlyGenerated_iff_hasKleeneInterpolation

/-- **Järvinen–Radeleczki interpolation theorem** for `PaperLib.NelsonAlgebra` (completely
distributive version): a spatial completely distributive Kleene lattice expands to a canonical
`PaperLib.NelsonAlgebra` if and only if it satisfies `Order.HasKleeneInterpolation`. -/
theorem exists_nelsonAlgebra_ofCompletelyDistrib_iff_hasKleeneInterpolation {L : Type*}
    [CompleteKleeneLattice L] (hCD : CompletelyDistribLattice.MinimalAxioms L)
    [Order.IsSupSpatial L] :
    (∃ N : PaperLib.NelsonAlgebra L,
      N.toKleeneLattice = ‹CompleteKleeneLattice L›.toKleeneLattice) ↔
      Order.HasKleeneInterpolation L :=
  exists_nelsonAlgebra_ofFrame_iff_hasKleeneInterpolation hCD.toCompleteDistribLattice.toFrame

end QuasiNelsonAlgebra

end MonteiroGAndInterpolation

section NelsonWitnesses

namespace KleeneThreeChain

/-- Complete lattice structure on `KleeneThreeChain` extending its linear and bounded order
without diamonds. -/
noncomputable instance instCompleteLattice : CompleteLattice KleeneThreeChain where
  __ := (inferInstance : Lattice KleeneThreeChain)
  __ := instBoundedOrder
  sSup S := by
    classical
    exact if .top ∈ S then .top else if .mid ∈ S then .mid else .bot
  sInf S := by
    classical
    exact if .bot ∈ S then .bot else if .mid ∈ S then .mid else .top
  isLUB_sSup S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with ht hm
      · exact le_top
      · cases x with
        | bot => exact bot_le
        | mid => exact le_rfl
        | top => exact absurd hx ht
      · cases x with
        | bot => exact le_rfl
        | mid => exact absurd hx hm
        | top => exact absurd hx ht
    · split_ifs with ht hm
      · exact hx ht
      · exact hx hm
      · exact bot_le
  isGLB_sInf S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with hb hm
      · exact bot_le
      · cases x with
        | bot => exact absurd hx hb
        | mid => exact le_rfl
        | top => exact le_top
      · cases x with
        | bot => exact absurd hx hb
        | mid => exact absurd hx hm
        | top => exact le_rfl
    · split_ifs with hb hm
      · exact hx hb
      · exact hx hm
      · exact le_top

/-- Complete Kleene lattice structure on `KleeneThreeChain` merging `instCompleteLattice` and
`instKleeneLattice` without diamonds. -/
noncomputable instance instCompleteKleeneLattice : CompleteKleeneLattice KleeneThreeChain where
  __ := instCompleteLattice
  __ := instKleeneLattice

/-- Weak implication on the three-element Kleene chain $\mathcal{L}_3$: $\top \Rightarrow b = b$
and $a \Rightarrow b = \top$ for $a \in \{\bot, m\}$, reusing
`PaperLib.KleeneThreeChain.nImp`. -/
@[expose]
def wimp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain :=
  PaperLib.KleeneThreeChain.nImp

/-- Agreement between `KleeneThreeChain.wimp` and `PaperLib.KleeneThreeChain.nImp`. -/
theorem wimp_eq_nImp (a b : KleeneThreeChain) :
    wimp a b = PaperLib.KleeneThreeChain.nImp a b :=
  rfl

/-- Evaluation of `KleeneThreeChain.wimp` at `KleeneThreeChain.bot`. -/
@[simp, grind =]
lemma wimp_bot_left (b : KleeneThreeChain) : wimp .bot b = .top := rfl

/-- Evaluation of `KleeneThreeChain.wimp` at `KleeneThreeChain.mid`. -/
@[simp, grind =]
lemma wimp_mid_left (b : KleeneThreeChain) : wimp .mid b = .top := rfl

/-- Evaluation of `KleeneThreeChain.wimp` at `KleeneThreeChain.top`. -/
@[simp, grind =]
lemma wimp_top_left (b : KleeneThreeChain) : wimp .top b = b := rfl

/-- `KleeneThreeChain` is a `WeakImpNelsonAlgebra`, factored directly onto
`PaperLib.KleeneThreeChain.instNelsonAlgebra`. -/
instance instWeakImpNelsonAlgebra : WeakImpNelsonAlgebra KleeneThreeChain :=
  PaperLib.NelsonAlgebra.toWeakImpNelsonAlgebra KleeneThreeChain

/-- `KleeneThreeChain` satisfies `QuasiNelsonAlgebra.IsNelson`. -/
theorem isNelson : QuasiNelsonAlgebra.IsNelson KleeneThreeChain :=
  QuasiNelsonAlgebra.IsNelson.of_weakImpNelsonAlgebra

end KleeneThreeChain

/-- Satisfiability witness for `QuasiNelsonAlgebra.IsNelson` on a nontrivial non-Boolean carrier
(`KleeneThreeChain`). -/
theorem QuasiNelsonAlgebra.exists_isNelson :
    ∃ (L : Type) (_ : Nontrivial L) (_ : QuasiNelsonAlgebra L), QuasiNelsonAlgebra.IsNelson L :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, KleeneThreeChain.isNelson⟩

/-- Four-element butterfly poset $B = \{a_1, a_2, b_1, b_2\}$ with $a_1, a_2 < b_1, b_2$, whose
lower-set lattice `LowerSet CignoliButterfly` is Cignoli's $7$-element counterexample separating
quasi-Nelson algebras from Nelson algebras. -/
inductive CignoliButterfly : Type
  /-- First minimal element $a_1$ of the butterfly poset. -/
  | a₁ : CignoliButterfly
  /-- Second minimal element $a_2$ of the butterfly poset. -/
  | a₂ : CignoliButterfly
  /-- First maximal element $b_1$ of the butterfly poset. -/
  | b₁ : CignoliButterfly
  /-- Second maximal element $b_2$ of the butterfly poset. -/
  | b₂ : CignoliButterfly
  deriving DecidableEq

namespace CignoliButterfly

/-- Boolean comparison relation for `CignoliButterfly` ($a_1, a_2 < b_1, b_2$). -/
@[expose]
def leBool : CignoliButterfly → CignoliButterfly → Bool
  | .a₁, .a₁ => true
  | .a₂, .a₂ => true
  | .b₁, .b₁ => true
  | .b₂, .b₂ => true
  | .a₁, .b₁ => true
  | .a₁, .b₂ => true
  | .a₂, .b₁ => true
  | .a₂, .b₂ => true
  | _, _ => false

/-- Partial order structure on `CignoliButterfly`. -/
instance instPartialOrder : PartialOrder CignoliButterfly where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable ordering on `CignoliButterfly`. -/
instance instDecidableLE (x y : CignoliButterfly) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (leBool x y = true))

/-- Finite enumeration of `CignoliButterfly`. -/
instance instFintype : Fintype CignoliButterfly where
  elems := {.a₁, .a₂, .b₁, .b₂}
  complete x := by cases x <;> simp

/-- Default element of `CignoliButterfly`. -/
instance instInhabited : Inhabited CignoliButterfly :=
  ⟨.a₁⟩

/-- Order-reversing involution on `CignoliButterfly` swapping $a_1 \leftrightarrow b_1$ and
$a_2 \leftrightarrow b_2$. -/
@[expose]
def swap : CignoliButterfly → CignoliButterfly
  | .a₁ => .b₁
  | .a₂ => .b₂
  | .b₁ => .a₁
  | .b₂ => .a₂

/-- `CignoliButterfly.swap` sends `a₁` to `b₁`. -/
@[simp, grind =] lemma swap_a₁ : swap .a₁ = .b₁ := rfl

/-- `CignoliButterfly.swap` sends `a₂` to `b₂`. -/
@[simp, grind =] lemma swap_a₂ : swap .a₂ = .b₂ := rfl

/-- `CignoliButterfly.swap` sends `b₁` to `a₁`. -/
@[simp, grind =] lemma swap_b₁ : swap .b₁ = .a₁ := rfl

/-- `CignoliButterfly.swap` sends `b₂` to `a₂`. -/
@[simp, grind =] lemma swap_b₂ : swap .b₂ = .a₂ := rfl

/-- `CignoliButterfly.swap` is an involution. -/
@[simp, grind =]
lemma swap_swap (x : CignoliButterfly) : swap (swap x) = x := by
  cases x <;> rfl

/-- `CignoliButterfly.swap` is antitone. -/
lemma swap_antitone : ∀ ⦃x y : CignoliButterfly⦄, x ≤ y → swap y ≤ swap x := by
  intro x y
  cases x <;> cases y <;> decide

/-- Kleene involution on `LowerSet CignoliButterfly` sending $I$ to $\{x \mid \mathrm{swap}(x)
\notin I\}$. -/
@[expose]
def lowerSetInv (I : LowerSet CignoliButterfly) : LowerSet CignoliButterfly where
  carrier := {x : CignoliButterfly | swap x ∉ I}
  lower' _ _ hxy hy hx := hy (I.lower (swap_antitone hxy) hx)

/-- Membership characterization for `CignoliButterfly.lowerSetInv`. -/
@[simp, grind =]
lemma mem_lowerSetInv_iff {I : LowerSet CignoliButterfly} {x : CignoliButterfly} :
    x ∈ lowerSetInv I ↔ swap x ∉ I :=
  Iff.rfl

/-- `LowerSet CignoliButterfly` is a `CompleteKleeneLattice`. -/
instance instCompleteKleeneLatticeLowerSet :
    CompleteKleeneLattice (LowerSet CignoliButterfly) :=
  @CompleteKleeneLattice.ofCompleteLattice (LowerSet CignoliButterfly)
    CompletelyDistribLattice.toCompleteLattice
    (fun _ _ _ ↦ le_sup_inf)
    lowerSetInv
    (fun _ _ h _ hx hxj ↦ hx (h hxj))
    (fun I ↦ by ext x; simp)
    (fun a b ↦ by
      let u : LowerSet CignoliButterfly :=
        { carrier := {.a₁, .a₂}
          lower' := fun x y hxy hy ↦ by
            rcases hy with rfl | rfl <;> cases y with
            | a₁ => exact Or.inl rfl
            | a₂ => exact Or.inr rfl
            | b₁ => exact absurd hxy (by decide)
            | b₂ => exact absurd hxy (by decide) }
      have hlow : a ⊓ lowerSetInv a ≤ u := by
        intro x ⟨hxa, hxinv⟩
        cases x with
        | a₁ => exact Or.inl rfl
        | a₂ => exact Or.inr rfl
        | b₁ => exact absurd (a.lower (by decide : CignoliButterfly.a₁ ≤ .b₁) hxa) hxinv
        | b₂ => exact absurd (a.lower (by decide : CignoliButterfly.a₂ ≤ .b₂) hxa) hxinv
      have hhigh : u ≤ b ⊔ lowerSetInv b := by
        intro x hxu
        by_cases hxb : x ∈ b
        · exact Or.inl hxb
        · refine Or.inr ?_
          change x ∈ lowerSetInv b
          rw [mem_lowerSetInv_iff]
          intro hsx
          rcases hxu with rfl | rfl
          · exact hxb (b.lower (by decide : CignoliButterfly.a₁ ≤ .b₁) hsx)
          · exact hxb (b.lower (by decide : CignoliButterfly.a₂ ≤ .b₂) hsx)
      exact le_trans hlow hhigh)

/-- `LowerSet CignoliButterfly` is canonically a `QuasiNelsonAlgebra`. -/
noncomputable instance instQuasiNelsonAlgebraLowerSet :
    QuasiNelsonAlgebra (LowerSet CignoliButterfly) :=
  QuasiNelsonAlgebra.ofCompletelyDistrib
    (CompletelyDistribLattice.MinimalAxioms.of (α := LowerSet CignoliButterfly))

/-- `LowerSet CignoliButterfly` is a nontrivial lattice. -/
instance instNontrivialLowerSet : Nontrivial (LowerSet CignoliButterfly) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : CignoliButterfly.a₁ ∈ (⊥ : LowerSet CignoliButterfly) := by
      rw [h]
      exact trivial
    exact hmem⟩⟩

private lemma deMorganDualIrred_Iic_a₁ :
    Order.deMorganDualIrred (LowerSet.Iic CignoliButterfly.a₁) = LowerSet.Iic .b₁ := by
  let hF : Order.Frame.MinimalAxioms (LowerSet CignoliButterfly) :=
    (CompletelyDistribLattice.MinimalAxioms.of
      (α := LowerSet CignoliButterfly)).toCompleteDistribLattice.toFrame
  apply le_antisymm
  · refine (Order.deMorganDualIrred_le_iff hF
      (LowerSet.completeSupIrred_Iic CignoliButterfly.a₁) _).mpr ?_
    intro hle
    have hb₁ : CignoliButterfly.b₁ ∈ InvolutionLattice.inv (LowerSet.Iic CignoliButterfly.a₁) :=
      hle (LowerSet.mem_Iic_iff.mpr le_rfl)
    change CignoliButterfly.b₁ ∈ lowerSetInv (LowerSet.Iic .a₁) at hb₁
    rw [mem_lowerSetInv_iff, swap_b₁, LowerSet.mem_Iic_iff] at hb₁
    exact hb₁ le_rfl
  · rw [Order.deMorganDualIrred_def]
    refine le_sInf fun x hx ↦ ?_
    by_contra hnot
    apply hx
    intro y hyx
    change y ∈ lowerSetInv (LowerSet.Iic .a₁)
    rw [mem_lowerSetInv_iff, LowerSet.mem_Iic_iff]
    intro hle
    cases y with
    | a₁ => exact absurd hle (by decide)
    | a₂ => exact absurd hle (by decide)
    | b₁ => exact hnot (fun z hz ↦ x.lower (LowerSet.mem_Iic_iff.mp hz) hyx)
    | b₂ => exact absurd hle (by decide)

private lemma deMorganDualIrred_Iic_a₂ :
    Order.deMorganDualIrred (LowerSet.Iic CignoliButterfly.a₂) = LowerSet.Iic .b₂ := by
  let hF : Order.Frame.MinimalAxioms (LowerSet CignoliButterfly) :=
    (CompletelyDistribLattice.MinimalAxioms.of
      (α := LowerSet CignoliButterfly)).toCompleteDistribLattice.toFrame
  apply le_antisymm
  · refine (Order.deMorganDualIrred_le_iff hF
      (LowerSet.completeSupIrred_Iic CignoliButterfly.a₂) _).mpr ?_
    intro hle
    have hb₂ : CignoliButterfly.b₂ ∈ InvolutionLattice.inv (LowerSet.Iic CignoliButterfly.a₂) :=
      hle (LowerSet.mem_Iic_iff.mpr le_rfl)
    change CignoliButterfly.b₂ ∈ lowerSetInv (LowerSet.Iic .a₂) at hb₂
    rw [mem_lowerSetInv_iff, swap_b₂, LowerSet.mem_Iic_iff] at hb₂
    exact hb₂ le_rfl
  · rw [Order.deMorganDualIrred_def]
    refine le_sInf fun x hx ↦ ?_
    by_contra hnot
    apply hx
    intro y hyx
    change y ∈ lowerSetInv (LowerSet.Iic .a₂)
    rw [mem_lowerSetInv_iff, LowerSet.mem_Iic_iff]
    intro hle
    cases y with
    | a₁ => exact absurd hle (by decide)
    | a₂ => exact absurd hle (by decide)
    | b₁ => exact absurd hle (by decide)
    | b₂ => exact hnot (fun z hz ↦ x.lower (LowerSet.mem_Iic_iff.mp hz) hyx)

end CignoliButterfly

/-- Cignoli's $7$-element complete Kleene lattice `LowerSet CignoliButterfly` fails
`Order.HasKleeneInterpolation` at the principal lower sets of $a_1$ and $a_2$. -/
theorem not_hasKleeneInterpolation_lowerSet_cignoliButterfly :
    ¬ Order.HasKleeneInterpolation (LowerSet CignoliButterfly) := by
  intro hInterp
  have ha₁ : CompleteSupIrred (LowerSet.Iic CignoliButterfly.a₁) :=
    LowerSet.completeSupIrred_Iic CignoliButterfly.a₁
  have ha₂ : CompleteSupIrred (LowerSet.Iic CignoliButterfly.a₂) :=
    LowerSet.completeSupIrred_Iic CignoliButterfly.a₂
  have hg₁ := CignoliButterfly.deMorganDualIrred_Iic_a₁
  have hg₂ := CignoliButterfly.deMorganDualIrred_Iic_a₂
  obtain ⟨k, hk, hk1, hk2, hkg1, hkg2⟩ := hInterp ha₁ ha₂
    (by rw [hg₁]; intro x hx; exact le_trans hx (by decide : CignoliButterfly.a₁ ≤ .b₁))
    (by rw [hg₂]; intro x hx; exact le_trans hx (by decide : CignoliButterfly.a₁ ≤ .b₂))
    (by rw [hg₁]; intro x hx; exact le_trans hx (by decide : CignoliButterfly.a₂ ≤ .b₁))
    (by rw [hg₂]; intro x hx; exact le_trans hx (by decide : CignoliButterfly.a₂ ≤ .b₂))
  rw [hg₁] at hkg1
  rw [hg₂] at hkg2
  have heq : k = LowerSet.Iic CignoliButterfly.a₁ ⊔ LowerSet.Iic CignoliButterfly.a₂ := by
    apply le_antisymm
    · intro z hz
      have hz1 : z ≤ .b₁ := hkg1 hz
      have hz2 : z ≤ .b₂ := hkg2 hz
      cases z with
      | a₁ => exact Or.inl (LowerSet.mem_Iic_iff.mpr le_rfl)
      | a₂ => exact Or.inr (LowerSet.mem_Iic_iff.mpr le_rfl)
      | b₁ => exact absurd hz2 (by decide)
      | b₂ => exact absurd hz1 (by decide)
    · exact sup_le hk1 hk2
  rcases hk.supIrred.2 heq.symm with rfl | rfl
  · have hmem : CignoliButterfly.a₂ ∈ LowerSet.Iic CignoliButterfly.a₁ :=
      hk2 (LowerSet.mem_Iic_iff.mpr le_rfl)
    exact absurd (LowerSet.mem_Iic_iff.mp hmem) (by decide)
  · have hmem : CignoliButterfly.a₁ ∈ LowerSet.Iic CignoliButterfly.a₂ :=
      hk1 (LowerSet.mem_Iic_iff.mpr le_rfl)
    exact absurd (LowerSet.mem_Iic_iff.mp hmem) (by decide)

/-- Cignoli's $7$-element algebra `LowerSet CignoliButterfly` is a quasi-Nelson algebra that is
not a Nelson algebra. -/
theorem not_isNelson_lowerSet_cignoliButterfly :
    ¬ QuasiNelsonAlgebra.IsNelson (LowerSet CignoliButterfly) :=
  (QuasiNelsonAlgebra.isNelson_ofCompletelyDistrib_iff_hasKleeneInterpolation
    (CompletelyDistribLattice.MinimalAxioms.of (α := LowerSet CignoliButterfly))).not.mpr
    not_hasKleeneInterpolation_lowerSet_cignoliButterfly

/-- Non-tautology witness for `QuasiNelsonAlgebra.IsNelson` on a nontrivial carrier
(`LowerSet CignoliButterfly`). -/
theorem QuasiNelsonAlgebra.exists_not_isNelson :
    ∃ (L : Type) (_ : Nontrivial L) (_ : QuasiNelsonAlgebra L),
      ¬ QuasiNelsonAlgebra.IsNelson L :=
  ⟨LowerSet CignoliButterfly, inferInstance, inferInstance,
    not_isNelson_lowerSet_cignoliButterfly⟩

end NelsonWitnesses
