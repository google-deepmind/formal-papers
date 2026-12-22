/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.Orthoframe
public import PaperLib.Order.Lattice.Orthoposet.Constructions

/-!
# Quantum Monadic Algebras, Monadic Ortholattices, and Monadic Orthoframes

This module develops Janowitz's and Harding's theory of monadic ortholattices, quantum monadic
algebras, and monadic orthoframes:

1. **Monadic ortholattices (`QuantumLogic.MonadicOrtholattice`)**: an ortholattice equipped with a
   quantifier operator `existsOp : L → L` satisfying `existsOp ⊥ = ⊥`, `x ≤ existsOp x`,
   `existsOp (x ⊔ y) = existsOp x ⊔ existsOp y`, `existsOp (existsOp x) = existsOp x`, and
   `existsOp (existsOp x)ᶜ = (existsOp x)ᶜ`, together with the dual universal quantifier
   `forallOp x = (existsOp xᶜ)ᶜ`, the Galois adjunction `existsOp a ≤ b ↔ a ≤ forallOp b`,
   arbitrary join/meet preservation when complete, and the closed subortholattice
   `QuantumLogic.MonadicOrtholattice.closedSubortholattice`.
2. **Quantum monadic algebras (`QuantumLogic.QuantumMonadicAlgebra`)** and **complete monadic
   ortholattices (`QuantumLogic.CompleteMonadicOrtholattice`)**: monadic ortholattices whose
   underlying lattice is a `ComplOrthomodularLattice` (respectively `CompleteOrtholattice`),
   along with bundled homomorphisms (`QuantumLogic.MonadicOrtholatticeHom`) and equivalences
   (`QuantumLogic.MonadicOrtholatticeEquiv`).
3. **Monadic orthoframes (`QuantumLogic.MonadicOrthoframe`)** and Harding's complete monadic
   ortholattice theorem (`QuantumLogic.MonadicOrthoframe.instCompleteMonadicOrtholattice`): an
   orthoframe `(X, ⊥)` equipped with a reflexive, transitive relation `rel` satisfying
   `R[R[{x}]^⊥] ⊆ R[{x}]^⊥` induces a complete monadic ortholattice structure on `B(X)` with
   `existsOp U = R[U]^{⊥⊥}`.
4. **Non-Boolean separation witness**: on the 6-element height-two orthomodular lattice
   `ModularM (Fin 2 ⊕ Fin 2)` (`MO_2`), a concrete quantum monadic algebra structure violating the
   Halmos Boolean monadic laws `∃ (x ⊓ ∃ y) = ∃ x ⊓ ∃ y` and `∀ (x ⊔ ∀ y) = ∀ x ⊔ ∀ y`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `QuantumLogic.MonadicOrtholattice`, `QuantumLogic.MonadicOrtholattice.forallOp`,
  `QuantumLogic.MonadicOrtholattice.closedSubortholattice`: monadic ortholattices, dual
  universal quantifier, and subortholattice of quantifier-closed elements.
* `QuantumLogic.QuantumMonadicAlgebra`, `QuantumLogic.CompleteMonadicOrtholattice`: quantum
  monadic algebras (orthomodular monadic ortholattices) and complete monadic ortholattices.
* `QuantumLogic.MonadicOrtholatticeHom`, `QuantumLogic.MonadicOrtholatticeEquiv`: bundled
  homomorphisms and isomorphisms preserving `⊔`, `⊓`, `⊤`, `⊥`, `ᶜ`, and `existsOp`.
* `PaperLib.QuantumLogic.MonadicOrthoframeRel`, `QuantumLogic.MonadicOrthoframe`,
  `QuantumLogic.MonadicOrthoframe.relImage`, `QuantumLogic.MonadicOrthoframe.existsRel`:
  monadic orthoframes, binary accessibility relation type, relational forward image, and
  biorthogonal existential quantifier on `F.toOrthoframe.BiorthogonalClosed`.
* `QuantumLogic.QuantumMonadicAlgebra.mo2ExistsOp`,
  `QuantumLogic.QuantumMonadicAlgebra.mo2ComplOrthomodularLattice`,
  `QuantumLogic.QuantumMonadicAlgebra.mo2QuantumMonadicAlgebra`: non-Boolean quantum monadic
  algebra structure on `MO_2`.

## Main results

* `QuantumLogic.MonadicOrtholattice.ext`, `QuantumLogic.QuantumMonadicAlgebra.ext`,
  `QuantumLogic.CompleteMonadicOrtholattice.ext`: extensionality for monadic ortholattice classes.
* `QuantumLogic.MonadicOrtholattice.existsOp_mono`,
  `QuantumLogic.MonadicOrtholattice.existsOp_eq_self_iff_compl`,
  `QuantumLogic.MonadicOrtholattice.gc_existsOp_forallOp`,
  `QuantumLogic.MonadicOrtholattice.existsOp_iSup`,
  `QuantumLogic.MonadicOrtholattice.forallOp_iInf`: quantifier calculus, Galois adjunction
  `existsOp ⊣ forallOp`, and preservation of arbitrary suprema and infima.
* `QuantumLogic.QuantumMonadicAlgebra.instComplOrthomodularLatticeClosedSubortholattice`:
  the closed subortholattice of a quantum monadic algebra is orthomodular.
* `QuantumLogic.MonadicOrthoframe.relImage_orthoSet_relImage_eq`,
  `QuantumLogic.MonadicOrthoframe.orthoSet_relImage_closure_eq`,
  `QuantumLogic.MonadicOrthoframe.instCompleteMonadicOrtholattice`: Harding's polar closure
  identities and complete monadic ortholattice structure on `F.toOrthoframe.BiorthogonalClosed`.
* `QuantumLogic.QuantumMonadicAlgebra.exists_not_existsOp_inf_existsOp_mo2`: concrete `MO_2`
  witness separating quantum monadic algebras from monadic Boolean algebras.

## References

* M. F. Janowitz, *Quantifiers and orthomodular lattices*, Pacific Journal of Mathematics 13
  (1963), 1241–1249, `doi:10.2140/pjm.1963.13.1241`.
* J. Harding, *Quantum monadic algebras*, Journal of Physics A: Mathematical and Theoretical 55
  (2022), 394001, `doi:10.1088/1751-8121/ac845b`.
* G. Kalmbach, *Orthomodular Lattices*, London Mathematical Society Monographs, Academic Press,
  London, 1983, ISBN 0-12-394580-1, MR0716496, Zbl 0528.06012.
* J. C. Abbott (1967), 'Semi-boolean algebra', Mat. Vesnik 4(19), 177-198 — missing classical
  citation in ImplicationBridge.lean.
* Joseph McDonald, *Orthogonality relations and operators on bounded quasi-implication
  algebras*, arXiv:2507.17724 (2025) (source licensed under CC BY 4.0).

## Tags

quantum monadic algebra, monadic ortholattice, monadic orthoframe, orthomodular lattice,
Galois connection, quantum logic
-/

public section

/-! ### Monadic ortholattices and quantifier calculus -/

namespace PaperLib.QuantumLogic

/-- Type of binary accessibility relations `X → X → Prop` on an orthoframe carrier `X`. -/
@[expose] def MonadicOrthoframeRel (X : Type*) : Type _ := X → X → Prop

/-- Extensionality for `MonadicOrthoframeRel`, matching function extensionality on
`X → X → Prop`. -/
@[ext]
theorem MonadicOrthoframeRel.ext {X : Type*} {r₁ r₂ : MonadicOrthoframeRel X}
    (h : ∀ x : X, r₁ x = r₂ x) : r₁ = r₂ :=
  funext h

end PaperLib.QuantumLogic

namespace QuantumLogic

open Ortholattice
open scoped Ortholattice

/-- A *monadic ortholattice* (Janowitz 1963 / Harding 2022) is an `Ortholattice` equipped with a
quantifier `existsOp : L → L` satisfying `existsOp ⊥ = ⊥`, `x ≤ existsOp x`,
`existsOp (x ⊔ y) = existsOp x ⊔ existsOp y`, `existsOp (existsOp x) = existsOp x`, and
`existsOp (existsOp x)ᶜ = (existsOp x)ᶜ`. -/
class MonadicOrtholattice (L : Type*) extends Ortholattice L where
  /-- Existential quantifier operator `∃ : L → L`. -/
  existsOp : L → L
  /-- Normalization at bottom: `existsOp ⊥ = ⊥`. -/
  existsOp_bot : existsOp ⊥ = ⊥
  /-- Extensiveness: `x ≤ existsOp x`. -/
  le_existsOp (x : L) : x ≤ existsOp x
  /-- Finite additivity: `existsOp (x ⊔ y) = existsOp x ⊔ existsOp y`. -/
  existsOp_sup (x y : L) : existsOp (x ⊔ y) = existsOp x ⊔ existsOp y
  /-- Idempotence: `existsOp (existsOp x) = existsOp x`. -/
  existsOp_idem (x : L) : existsOp (existsOp x) = existsOp x
  /-- Complement stability of images: `existsOp (existsOp x)ᶜ = (existsOp x)ᶜ`. -/
  existsOp_compl_existsOp (x : L) : existsOp (existsOp x)ᶜ = (existsOp x)ᶜ

/-- A *quantum monadic algebra* is an orthomodular lattice equipped with a monadic quantifier
(extending `ComplOrthomodularLattice` and `MonadicOrtholattice` without lattice diamonds). -/
class QuantumMonadicAlgebra (L : Type*) extends
    ComplOrthomodularLattice L, MonadicOrtholattice L

/-- A *complete monadic ortholattice* is a complete ortholattice equipped with a monadic
quantifier (extending `CompleteOrtholattice` and `MonadicOrtholattice`). -/
class CompleteMonadicOrtholattice (L : Type*) extends
    CompleteOrtholattice L, MonadicOrtholattice L

namespace MonadicOrtholattice

/-- Extensionality for `MonadicOrtholattice` structures sharing the same `Ortholattice L`. -/
@[ext]
theorem ext {L : Type*} {I J : MonadicOrtholattice L}
    (ho : I.toOrtholattice = J.toOrtholattice)
    (he : ∀ x : L, @existsOp L I x = @existsOp L J x) : I = J := by
  cases I; cases J
  dsimp at ho
  subst ho
  congr
  funext x
  exact he x

section Calculus

variable {L : Type*} [MonadicOrtholattice L]

attribute [simp, grind =] existsOp_bot existsOp_sup existsOp_idem existsOp_compl_existsOp

/-- `existsOp ⊤ = ⊤` in any monadic ortholattice. -/
@[simp, grind =]
theorem existsOp_top : existsOp (⊤ : L) = ⊤ :=
  top_unique (le_existsOp (⊤ : L))

/-- Monotonicity of `existsOp` in any monadic ortholattice. -/
theorem existsOp_mono : Monotone (existsOp : L → L) := fun x y hxy ↦ by
  have hsup : existsOp (x ⊔ y) = existsOp y := by rw [sup_eq_right.mpr hxy]
  rw [existsOp_sup] at hsup
  exact hsup ▸ le_sup_left

/-- An element `x` is fixed by `existsOp` iff `xᶜ` is fixed by `existsOp`. -/
theorem existsOp_eq_self_iff_compl {x : L} :
    existsOp x = x ↔ existsOp xᶜ = xᶜ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc existsOp xᶜ
      _ = existsOp (existsOp x)ᶜ := by rw [h]
      _ = (existsOp x)ᶜ := existsOp_compl_existsOp x
      _ = xᶜ := by rw [h]
  · calc existsOp x
      _ = existsOp xᶜᶜ := by rw [Ortholattice.compl_compl]
      _ = existsOp (existsOp xᶜ)ᶜ := by rw [h]
      _ = (existsOp xᶜ)ᶜ := existsOp_compl_existsOp xᶜ
      _ = xᶜᶜ := by rw [h]
      _ = x := Ortholattice.compl_compl x

/-- The dual universal quantifier `∀ x := (∃ xᶜ)ᶜ` in a monadic ortholattice. -/
@[expose] def forallOp (x : L) : L := (existsOp xᶜ)ᶜ

/-- Definitional formula for `MonadicOrtholattice.forallOp`. -/
theorem forallOp_def (x : L) : forallOp x = (existsOp xᶜ)ᶜ := rfl

/-- Intensiveness of `forallOp`: `forallOp x ≤ x`. -/
theorem forallOp_le (x : L) : forallOp x ≤ x :=
  Ortholattice.compl_le_iff_compl_le.mpr (le_existsOp xᶜ)

/-- `forallOp ⊤ = ⊤` in any monadic ortholattice. -/
@[simp, grind =]
theorem forallOp_top : forallOp (⊤ : L) = ⊤ := by
  rw [forallOp_def, Ortholattice.compl_top, existsOp_bot, Ortholattice.compl_bot]

/-- `forallOp ⊥ = ⊥` in any monadic ortholattice. -/
@[simp, grind =]
theorem forallOp_bot : forallOp (⊥ : L) = ⊥ :=
  le_bot_iff.mp (forallOp_le ⊥)

/-- Finite multiplicativity of `forallOp`: `forallOp (x ⊓ y) = forallOp x ⊓ forallOp y`. -/
@[simp, grind =]
theorem forallOp_inf (x y : L) : forallOp (x ⊓ y) = forallOp x ⊓ forallOp y := by
  rw [forallOp_def, forallOp_def, forallOp_def, Ortholattice.compl_inf, existsOp_sup,
    Ortholattice.compl_sup]

/-- Idempotence of `forallOp`: `forallOp (forallOp x) = forallOp x`. -/
@[simp, grind =]
theorem forallOp_idem (x : L) : forallOp (forallOp x) = forallOp x := by
  simp only [forallOp_def, Ortholattice.compl_compl, existsOp_idem]

/-- Monotonicity of `forallOp` in any monadic ortholattice. -/
theorem forallOp_mono : Monotone (forallOp : L → L) := fun _ _ hxy ↦
  Ortholattice.compl_anti (existsOp_mono (Ortholattice.compl_anti hxy))

/-- Complement stability for `forallOp`: `forallOp (forallOp x)ᶜ = (forallOp x)ᶜ`. -/
@[simp, grind =]
theorem forallOp_compl_forallOp (x : L) : forallOp (forallOp x)ᶜ = (forallOp x)ᶜ := by
  simp only [forallOp_def, Ortholattice.compl_compl, existsOp_compl_existsOp]

/-- Absorption of `existsOp` over `forallOp`: `existsOp (forallOp x) = forallOp x`. -/
@[simp, grind =]
theorem existsOp_forallOp (x : L) : existsOp (forallOp x) = forallOp x := by
  rw [forallOp_def, existsOp_compl_existsOp]

/-- Absorption of `forallOp` over `existsOp`: `forallOp (existsOp x) = existsOp x`. -/
@[simp, grind =]
theorem forallOp_existsOp (x : L) : forallOp (existsOp x) = existsOp x := by
  rw [forallOp_def, existsOp_compl_existsOp, Ortholattice.compl_compl]

/-- Galois adjunction between `existsOp` and `forallOp`: `existsOp a ≤ b ↔ a ≤ forallOp b`. -/
theorem existsOp_le_iff_le_forallOp (a b : L) : existsOp a ≤ b ↔ a ≤ forallOp b := by
  constructor
  · intro h
    calc a
      _ ≤ forallOp (existsOp a) := by rw [forallOp_existsOp]; exact le_existsOp a
      _ ≤ forallOp b := forallOp_mono h
  · intro h
    calc existsOp a
      _ ≤ existsOp (forallOp b) := existsOp_mono h
      _ = forallOp b := existsOp_forallOp b
      _ ≤ b := forallOp_le b

/-- Galois connection `(existsOp : L → L) ⊣ forallOp` in any monadic ortholattice. -/
theorem gc_existsOp_forallOp : GaloisConnection (existsOp : L → L) forallOp :=
  existsOp_le_iff_le_forallOp

/-- In a complete monadic ortholattice, `existsOp` preserves arbitrary indexed suprema. -/
theorem existsOp_iSup {M : Type*} [CompleteMonadicOrtholattice M] {ι : Sort*} (f : ι → M) :
    existsOp (⨆ i, f i) = ⨆ i, existsOp (f i) :=
  gc_existsOp_forallOp.l_iSup

/-- In a complete monadic ortholattice, `forallOp` preserves arbitrary indexed infima. -/
theorem forallOp_iInf {M : Type*} [CompleteMonadicOrtholattice M] {ι : Sort*} (f : ι → M) :
    forallOp (⨅ i, f i) = ⨅ i, forallOp (f i) :=
  gc_existsOp_forallOp.u_iInf

end Calculus

/-- The closed elements `{x : L | existsOp x = x}` of a monadic ortholattice form a
`Subortholattice L`. -/
@[expose] def closedSubortholattice (L : Type*) [MonadicOrtholattice L] : Subortholattice L where
  carrier := {x : L | existsOp x = x}
  supClosed' {a} ha {b} hb := by
    change existsOp (a ⊔ b) = a ⊔ b
    change existsOp a = a at ha
    change existsOp b = b at hb
    rw [existsOp_sup, ha, hb]
  infClosed' {a} ha {b} hb := by
    change existsOp (a ⊓ b) = a ⊓ b
    change existsOp a = a at ha
    change existsOp b = b at hb
    have hca : existsOp aᶜ = aᶜ := existsOp_eq_self_iff_compl.mp ha
    have hcb : existsOp bᶜ = bᶜ := existsOp_eq_self_iff_compl.mp hb
    rw [existsOp_eq_self_iff_compl, Ortholattice.compl_inf, existsOp_sup, hca, hcb]
  bot_mem' := existsOp_bot
  compl_mem' {_} ha := existsOp_eq_self_iff_compl.mp ha

/-- Membership in `MonadicOrtholattice.closedSubortholattice L` is `existsOp x = x`. -/
@[simp, grind =]
theorem mem_closedSubortholattice_iff {L : Type*} [MonadicOrtholattice L] {x : L} :
    x ∈ closedSubortholattice L ↔ existsOp x = x := Iff.rfl

end MonadicOrtholattice

namespace QuantumMonadicAlgebra

/-- Extensionality for `QuantumMonadicAlgebra` structures on the same carrier `L`. -/
@[ext]
theorem ext {L : Type*} {I J : QuantumMonadicAlgebra L}
    (hc : I.toComplOrthomodularLattice = J.toComplOrthomodularLattice)
    (he : ∀ x : L, @MonadicOrtholattice.existsOp L I.toMonadicOrtholattice x =
      @MonadicOrtholattice.existsOp L J.toMonadicOrtholattice x) : I = J := by
  cases I; cases J
  dsimp at hc he
  subst hc
  congr
  funext x
  exact he x

/-- The subortholattice of closed elements `{x : L | existsOp x = x}` of a quantum monadic
algebra inherits a `ComplOrthomodularLattice` structure. -/
instance instComplOrthomodularLatticeClosedSubortholattice
    (L : Type*) [QuantumMonadicAlgebra L] :
    ComplOrthomodularLattice (MonadicOrtholattice.closedSubortholattice L) where
  __ := Subortholattice.instOrtholattice (MonadicOrtholattice.closedSubortholattice L)
  orthomodular {_ _} hxy := Subtype.ext (ComplOrthomodularLattice.orthomodular hxy)

end QuantumMonadicAlgebra

namespace CompleteMonadicOrtholattice

/-- Extensionality for `CompleteMonadicOrtholattice` structures sharing `CompleteOrtholattice L`
and `existsOp`. -/
@[ext]
theorem ext {L : Type*} {I J : CompleteMonadicOrtholattice L}
    (hc : I.toCompleteOrtholattice = J.toCompleteOrtholattice)
    (he : ∀ x : L, @MonadicOrtholattice.existsOp L I.toMonadicOrtholattice x =
      @MonadicOrtholattice.existsOp L J.toMonadicOrtholattice x) : I = J := by
  cases I; cases J
  dsimp at hc he
  subst hc
  congr
  funext x
  exact he x

end CompleteMonadicOrtholattice

/-! ### Bundled homomorphisms and isomorphisms -/

/-- A homomorphism of monadic ortholattices is an ortholattice homomorphism commuting with
`existsOp`. -/
structure MonadicOrtholatticeHom (A B : Type*)
    [MonadicOrtholattice A] [MonadicOrtholattice B] extends A →ₒ B where
  /-- Every homomorphism commutes with `existsOp`. -/
  map_existsOp' : ∀ a : A, toFun (MonadicOrtholattice.existsOp a) =
    MonadicOrtholattice.existsOp (toFun a)

namespace MonadicOrtholatticeHom

section Basic

variable {A B C D : Type*}
  [MonadicOrtholattice A] [MonadicOrtholattice B]
  [MonadicOrtholattice C] [MonadicOrtholattice D]

/-- `FunLike` instance for `MonadicOrtholatticeHom`. -/
instance instFunLike : FunLike (MonadicOrtholatticeHom A B) A B where
  coe f := f.toOrtholatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance for `MonadicOrtholatticeHom`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (MonadicOrtholatticeHom A B) A B where
  map_sup f := map_sup f.toOrtholatticeHom
  map_inf f := map_inf f.toOrtholatticeHom
  map_top f := map_top f.toOrtholatticeHom
  map_bot f := map_bot f.toOrtholatticeHom

/-- Extensionality for `MonadicOrtholatticeHom`. -/
@[ext]
theorem ext {f g : MonadicOrtholatticeHom A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `f.toOrtholatticeHom` agrees with `f`. -/
@[simp, grind =]
theorem toOrtholatticeHom_apply (f : MonadicOrtholatticeHom A B) (a : A) :
    f.toOrtholatticeHom a = f a := rfl

/-- Every `MonadicOrtholatticeHom` commutes with `ᶜ`. -/
@[simp, grind =]
theorem map_compl (f : MonadicOrtholatticeHom A B) (a : A) : f aᶜ = (f a)ᶜ :=
  f.toOrtholatticeHom.map_compl a

/-- Every `MonadicOrtholatticeHom` commutes with `existsOp`. -/
@[simp, grind =]
theorem map_existsOp (f : MonadicOrtholatticeHom A B) (a : A) :
    f (MonadicOrtholattice.existsOp a) = MonadicOrtholattice.existsOp (f a) :=
  f.map_existsOp' a

/-- Every `MonadicOrtholatticeHom` commutes with `forallOp`. -/
@[simp, grind =]
theorem map_forallOp (f : MonadicOrtholatticeHom A B) (a : A) :
    f (MonadicOrtholattice.forallOp a) = MonadicOrtholattice.forallOp (f a) := by
  rw [MonadicOrtholattice.forallOp_def, MonadicOrtholattice.forallOp_def,
    map_compl, map_existsOp, map_compl]

variable (A) in
/-- Identity `MonadicOrtholatticeHom` on `A`. -/
@[expose] protected def id : MonadicOrtholatticeHom A A where
  toOrtholatticeHom := OrtholatticeHom.id A
  map_existsOp' _ := rfl

/-- Evaluation of `MonadicOrtholatticeHom.id`. -/
@[simp, grind =]
theorem id_apply (a : A) : MonadicOrtholatticeHom.id A a = a := rfl

/-- Composition of `MonadicOrtholatticeHom`s. -/
@[expose] def comp (g : MonadicOrtholatticeHom B C) (f : MonadicOrtholatticeHom A B) :
    MonadicOrtholatticeHom A C where
  toOrtholatticeHom := g.toOrtholatticeHom.comp f.toOrtholatticeHom
  map_existsOp' a := by
    change g (f (MonadicOrtholattice.existsOp a)) =
      MonadicOrtholattice.existsOp (g (f a))
    rw [f.map_existsOp, g.map_existsOp]

/-- Evaluation of `MonadicOrtholatticeHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : MonadicOrtholatticeHom B C) (f : MonadicOrtholatticeHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Associativity of composition for `MonadicOrtholatticeHom`. -/
theorem comp_assoc (h : MonadicOrtholatticeHom C D)
    (g : MonadicOrtholatticeHom B C) (f : MonadicOrtholatticeHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `MonadicOrtholatticeHom.comp`. -/
@[simp, grind =]
theorem comp_id (f : MonadicOrtholatticeHom A B) :
    f.comp (MonadicOrtholatticeHom.id A) = f := by
  ext a; rfl

/-- Left identity law for `MonadicOrtholatticeHom.comp`. -/
@[simp, grind =]
theorem id_comp (f : MonadicOrtholatticeHom A B) :
    (MonadicOrtholatticeHom.id B).comp f = f := by
  ext a; rfl

end Basic

end MonadicOrtholatticeHom

/-- An isomorphism of monadic ortholattices is an ortholattice isomorphism commuting with
`existsOp`. -/
structure MonadicOrtholatticeEquiv (A B : Type*)
    [MonadicOrtholattice A] [MonadicOrtholattice B] extends A ≃ₒ B where
  /-- Commutation with `existsOp`. -/
  map_existsOp' : ∀ a : A, toFun (MonadicOrtholattice.existsOp a) =
    MonadicOrtholattice.existsOp (toFun a)

namespace MonadicOrtholatticeEquiv

section Basic

variable {A B C : Type*}
  [MonadicOrtholattice A] [MonadicOrtholattice B] [MonadicOrtholattice C]

/-- `EquivLike` instance for `MonadicOrtholatticeEquiv`. -/
instance instEquivLike : EquivLike (MonadicOrtholatticeEquiv A B) A B where
  coe e := e.toOrtholatticeEquiv
  inv e := e.toOrtholatticeEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `OrderIsoClass` instance for `MonadicOrtholatticeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (MonadicOrtholatticeEquiv A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Extensionality for `MonadicOrtholatticeEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : MonadicOrtholatticeEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of `e.toOrtholatticeEquiv` agrees with `e`. -/
@[simp, grind =]
theorem toOrtholatticeEquiv_apply (e : MonadicOrtholatticeEquiv A B) (a : A) :
    e.toOrtholatticeEquiv a = e a := rfl

/-- Every `MonadicOrtholatticeEquiv` commutes with `ᶜ`. -/
@[simp, grind =]
theorem map_compl (e : MonadicOrtholatticeEquiv A B) (a : A) : e aᶜ = (e a)ᶜ :=
  e.toOrtholatticeEquiv.map_compl a

/-- Every `MonadicOrtholatticeEquiv` commutes with `existsOp`. -/
@[simp, grind =]
theorem map_existsOp (e : MonadicOrtholatticeEquiv A B) (a : A) :
    e (MonadicOrtholattice.existsOp a) = MonadicOrtholattice.existsOp (e a) :=
  e.map_existsOp' a

/-- View a `MonadicOrtholatticeEquiv` as a `MonadicOrtholatticeHom`. -/
@[expose] def toMonadicOrtholatticeHom (e : MonadicOrtholatticeEquiv A B) :
    MonadicOrtholatticeHom A B where
  toOrtholatticeHom := e.toOrtholatticeEquiv.toOrtholatticeHom
  map_existsOp' := e.map_existsOp

/-- Evaluation of `toMonadicOrtholatticeHom`. -/
@[simp, grind =]
theorem toMonadicOrtholatticeHom_apply (e : MonadicOrtholatticeEquiv A B) (a : A) :
    e.toMonadicOrtholatticeHom a = e a := rfl

variable (A) in
/-- Identity `MonadicOrtholatticeEquiv` on `A`. -/
@[expose] def refl : MonadicOrtholatticeEquiv A A where
  toOrtholatticeEquiv := OrtholatticeEquiv.refl A
  map_existsOp' _ := rfl

/-- Evaluation of `MonadicOrtholatticeEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (a : A) : refl A a = a := rfl

/-- Inverse of a `MonadicOrtholatticeEquiv`. -/
@[expose] def symm (e : MonadicOrtholatticeEquiv A B) : MonadicOrtholatticeEquiv B A where
  toOrtholatticeEquiv := e.toOrtholatticeEquiv.symm
  map_existsOp' b := e.toOrtholatticeEquiv.injective <| by
    have hb₁ : e (e.toOrtholatticeEquiv.symm (MonadicOrtholattice.existsOp b)) =
        MonadicOrtholattice.existsOp b := e.toOrtholatticeEquiv.apply_symm_apply _
    have hb₂ : e (e.toOrtholatticeEquiv.symm b) = b :=
      e.toOrtholatticeEquiv.apply_symm_apply b
    change e (e.toOrtholatticeEquiv.symm (MonadicOrtholattice.existsOp b)) =
      e (MonadicOrtholattice.existsOp (e.toOrtholatticeEquiv.symm b))
    rw [hb₁, e.map_existsOp, hb₂]

/-- Left inverse cancellation for `MonadicOrtholatticeEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : MonadicOrtholatticeEquiv A B) (a : A) :
    e.symm (e a) = a := e.left_inv a

/-- Right inverse cancellation for `MonadicOrtholatticeEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : MonadicOrtholatticeEquiv A B) (b : B) :
    e (e.symm b) = b := e.right_inv b

/-- Transitive composition of `MonadicOrtholatticeEquiv`s. -/
@[expose] def trans (e₁ : MonadicOrtholatticeEquiv A B) (e₂ : MonadicOrtholatticeEquiv B C) :
    MonadicOrtholatticeEquiv A C where
  toOrtholatticeEquiv := e₁.toOrtholatticeEquiv.trans e₂.toOrtholatticeEquiv
  map_existsOp' a := by
    change e₂ (e₁ (MonadicOrtholattice.existsOp a)) =
      MonadicOrtholattice.existsOp (e₂ (e₁ a))
    rw [e₁.map_existsOp, e₂.map_existsOp]

/-- Evaluation of `MonadicOrtholatticeEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : MonadicOrtholatticeEquiv A B)
    (e₂ : MonadicOrtholatticeEquiv B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

end Basic

end MonadicOrtholatticeEquiv

/-! ### Monadic orthoframes and Harding's representation theorem -/

/-- A *monadic orthoframe* (Harding 2022) is an orthoframe `⟨X, ⊥⟩` equipped with a reflexive,
transitive binary relation `rel` such that `R[R[{x}]^⊥] ⊆ R[{x}]^⊥` for every `x : X`. -/
@[ext]
structure MonadicOrthoframe (X : Type*) extends Orthoframe X where
  /-- Accessibility relation `R : X → X → Prop` (definitionally `X → X → Prop`). -/
  rel : PaperLib.QuantumLogic.MonadicOrthoframeRel X
  /-- Reflexivity of `rel`. -/
  rel_refl : ∀ x : X, rel x x
  /-- Transitivity of `rel`. -/
  rel_trans : ∀ ⦃x y z : X⦄, rel x y → rel y z → rel x z
  /-- Orthopolar saturation: `R[R[{x}]^⊥] ⊆ R[{x}]^⊥`. -/
  ortho_rel_closed : ∀ ⦃x y z : X⦄,
    y ∈ toOrthoframe.orthoSet {w : X | rel x w} → rel y z →
    z ∈ toOrthoframe.orthoSet {w : X | rel x w}

namespace MonadicOrthoframe

section CompleteMonadic

variable {X : Type*} (F : MonadicOrthoframe X)

/-- Relational forward image `R[U] = {y ∈ X | ∃ x ∈ U, R x y}` under `F.rel`. -/
@[expose] def relImage (U : Set X) : Set X := {y : X | ∃ x ∈ U, F.rel x y}

/-- Definitional formula for `MonadicOrthoframe.relImage`. -/
theorem relImage_def (U : Set X) :
    F.relImage U = {y : X | ∃ x ∈ U, F.rel x y} := rfl

/-- Membership characterization for `MonadicOrthoframe.relImage`. -/
@[simp, grind =]
theorem mem_relImage_iff {U : Set X} {y : X} :
    y ∈ F.relImage U ↔ ∃ x ∈ U, F.rel x y := Iff.rfl

/-- `F.relImage ∅ = ∅`. -/
@[simp, grind =]
theorem relImage_empty : F.relImage ∅ = ∅ := by
  ext y
  simp

/-- `U ⊆ F.relImage U` by reflexivity of `F.rel`. -/
theorem subset_relImage (U : Set X) : U ⊆ F.relImage U :=
  fun x hx ↦ ⟨x, hx, F.rel_refl x⟩

/-- Monotonicity of `F.relImage`. -/
theorem relImage_mono {U V : Set X} (h : U ⊆ V) : F.relImage U ⊆ F.relImage V :=
  fun _ ⟨x, hx, hrel⟩ ↦ ⟨x, h hx, hrel⟩

/-- Relational forward image of a union is the union of forward images. -/
@[simp, grind =]
theorem relImage_union (U V : Set X) :
    F.relImage (U ∪ V) = F.relImage U ∪ F.relImage V := by
  ext y
  simp only [mem_relImage_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hxy⟩) (fun h ↦ Or.inr ⟨x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inl hx, hxy⟩)
      (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inr hx, hxy⟩)⟩

/-- Idempotence of `F.relImage` by reflexivity and transitivity of `F.rel`. -/
@[simp, grind =]
theorem relImage_relImage (U : Set X) : F.relImage (F.relImage U) = F.relImage U := by
  refine Set.Subset.antisymm ?_ (F.subset_relImage _)
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  exact ⟨x, hx, F.rel_trans hxy hyz⟩

/-- Forward image of `R[{x}]^⊥` equals `R[{x}]^⊥`. -/
theorem relImage_orthoSet_singleton_eq (x : X) :
    F.relImage (F.toOrthoframe.orthoSet {w : X | F.rel x w}) =
      F.toOrthoframe.orthoSet {w : X | F.rel x w} := by
  refine Set.Subset.antisymm ?_ (F.subset_relImage _)
  rintro z ⟨y, hy, hyz⟩
  exact F.ortho_rel_closed hy hyz

/-- Key polar duality for monadic orthoframes: `x ∈ (R[{y}])^⊥ ↔ y ∈ (R[{x}])^⊥`. -/
private theorem mem_orthoSet_rel_comm {x y : X} :
    x ∈ F.toOrthoframe.orthoSet {w : X | F.rel y w} ↔
      y ∈ F.toOrthoframe.orthoSet {w : X | F.rel x w} := by
  have hdir : ∀ ⦃a b : X⦄,
      a ∈ F.toOrthoframe.orthoSet {w : X | F.rel b w} →
        b ∈ F.toOrthoframe.orthoSet {w : X | F.rel a w} := fun a b hab w haw ↦
    F.ortho_symm (F.ortho_rel_closed hab haw b (F.rel_refl b))
  exact ⟨fun h ↦ hdir h, fun h ↦ hdir h⟩

/-- Crucial closure identity: `R[U]^⊥` is closed under `R` for every subset `U ⊆ X`. -/
theorem relImage_orthoSet_relImage_eq (U : Set X) :
    F.relImage (F.toOrthoframe.orthoSet (F.relImage U)) =
      F.toOrthoframe.orthoSet (F.relImage U) := by
  refine Set.Subset.antisymm ?_ (F.subset_relImage _)
  rintro z ⟨y, hy, hyz⟩ w ⟨x, hx, hxw⟩
  have hyx : y ∈ F.toOrthoframe.orthoSet {u : X | F.rel x u} :=
    fun u hxu ↦ hy u ⟨x, hx, hxu⟩
  exact F.ortho_rel_closed hyx hyz w hxw

/-- Crucial polar closure identity: `R[U^{⊥⊥}]^⊥ = R[U]^⊥` for every subset `U ⊆ X`. -/
theorem orthoSet_relImage_closure_eq (U : Set X) :
    F.toOrthoframe.orthoSet (F.relImage (F.toOrthoframe.orthoSet (F.toOrthoframe.orthoSet U))) =
      F.toOrthoframe.orthoSet (F.relImage U) := by
  refine Set.Subset.antisymm
    (F.toOrthoframe.orthoSet_antitone (F.relImage_mono (F.toOrthoframe.subset_orthoSet_orthoSet U)))
    ?_
  intro x hx z ⟨w, hw, hwz⟩
  have hT : ∀ y ∈ U, y ∈ F.toOrthoframe.orthoSet {u : X | F.rel x u} := fun y hy ↦
    (F.mem_orthoSet_rel_comm).mp fun u hyu ↦ hx u ⟨y, hy, hyu⟩
  have hwT : w ∈ F.toOrthoframe.orthoSet {u : X | F.rel x u} := by
    rw [← F.toOrthoframe.orthoSet_orthoSet_orthoSet {u : X | F.rel x u}]
    exact F.toOrthoframe.orthoSet_antitone (F.toOrthoframe.orthoSet_antitone hT) hw
  have hzT : z ∈ F.toOrthoframe.orthoSet {u : X | F.rel x u} := F.ortho_rel_closed hwT hwz
  exact F.ortho_symm (hzT x (F.rel_refl x))

/-- The quantifier operator `∃_R U = R[U]^{⊥⊥}` on `F.toOrthoframe.BiorthogonalClosed`. -/
@[expose] def existsRel (U : F.toOrthoframe.BiorthogonalClosed) :
    F.toOrthoframe.BiorthogonalClosed :=
  Orthoframe.BiorthogonalClosed.closure F.toOrthoframe (F.relImage (U : Set X))

/-- Coercion of `MonadicOrthoframe.existsRel F U` is `R[U]^{⊥⊥}`. -/
@[simp, grind =]
theorem coe_existsRel (U : F.toOrthoframe.BiorthogonalClosed) :
    ((F.existsRel U : F.toOrthoframe.BiorthogonalClosed) : Set X) =
      F.toOrthoframe.orthoSet (F.toOrthoframe.orthoSet (F.relImage (U : Set X))) := rfl

/-- Harding's theorem (2022): for any monadic orthoframe `F`, `F.toOrthoframe.BiorthogonalClosed`
equipped with `existsRel F` is a `CompleteMonadicOrtholattice`. -/
instance instCompleteMonadicOrtholattice :
    CompleteMonadicOrtholattice F.toOrthoframe.BiorthogonalClosed where
  __ := (inferInstance : CompleteOrtholattice F.toOrthoframe.BiorthogonalClosed)
  existsOp := F.existsRel
  existsOp_bot := SetLike.coe_injective <| by
    rw [coe_existsRel, Orthoframe.BiorthogonalClosed.coe_bot, relImage_empty,
      Orthoframe.orthoSet_empty, Orthoframe.orthoSet_univ]
  le_existsOp U := by
    rw [Orthoframe.BiorthogonalClosed.le_iff, coe_existsRel]
    exact (F.subset_relImage _).trans (F.toOrthoframe.subset_orthoSet_orthoSet _)
  existsOp_sup U V := SetLike.coe_injective <| by
    have heq : F.toOrthoframe.orthoSet (F.relImage (U ⊔ V : F.toOrthoframe.BiorthogonalClosed)) =
        F.toOrthoframe.orthoSet ((F.existsRel U : Set X) ∪ (F.existsRel V : Set X)) := by
      rw [Orthoframe.BiorthogonalClosed.coe_sup, F.orthoSet_relImage_closure_eq,
        F.relImage_union, F.toOrthoframe.orthoSet_union,
        F.toOrthoframe.orthoSet_union, coe_existsRel, coe_existsRel,
        F.toOrthoframe.orthoSet_orthoSet_orthoSet, F.toOrthoframe.orthoSet_orthoSet_orthoSet]
    rw [coe_existsRel, heq, Orthoframe.BiorthogonalClosed.coe_sup]
  existsOp_idem U := SetLike.coe_injective <| by
    rw [coe_existsRel, coe_existsRel]
    have h := congrArg F.toOrthoframe.orthoSet
      (F.orthoSet_relImage_closure_eq (F.relImage (U : Set X)))
    simpa only [relImage_relImage] using h
  existsOp_compl_existsOp U := SetLike.coe_injective <| by
    rw [coe_existsRel, Orthoframe.BiorthogonalClosed.coe_compl, coe_existsRel,
      F.toOrthoframe.orthoSet_orthoSet_orthoSet, F.relImage_orthoSet_relImage_eq,
      F.toOrthoframe.orthoSet_orthoSet_orthoSet]

end CompleteMonadic

end MonadicOrthoframe

/-! ### Non-Boolean separation witness on MO_2 -/

namespace QuantumMonadicAlgebra

/-- Concrete non-Boolean quantum monadic algebra on `ModularM (Fin 2 ⊕ Fin 2)` (`MO_2`),
mapping `⊥ ↦ ⊥`, `inl 0 ↦ inl 0`, `inr 0 ↦ inr 0`, and `inl 1, inr 1, ⊤ ↦ ⊤`. -/
@[expose] def mo2ExistsOp : ModularM (Fin 2 ⊕ Fin 2) → ModularM (Fin 2 ⊕ Fin 2)
  | .bot => .bot
  | .atom (.inl 0) => .atom (.inl 0)
  | .atom (.inr 0) => .atom (.inr 0)
  | .atom (.inl 1) => .top
  | .atom (.inr 1) => .top
  | .top => .top

/-- Canonical `ComplOrthomodularLattice` structure on `ModularM (Fin 2 ⊕ Fin 2)` (`MO_2`),
using `PaperLib.ModularM.instComplOrthomodularLatticeSum`. -/
@[expose, instance_reducible]
noncomputable def mo2ComplOrthomodularLattice :
    ComplOrthomodularLattice (ModularM (Fin 2 ⊕ Fin 2)) :=
  PaperLib.ModularM.instComplOrthomodularLatticeSum

/-- Non-instance canonical `QuantumMonadicAlgebra` structure on `ModularM (Fin 2 ⊕ Fin 2)`
(`MO_2`) using `mo2ExistsOp`. -/
@[expose, instance_reducible]
noncomputable def mo2QuantumMonadicAlgebra :
    QuantumMonadicAlgebra (ModularM (Fin 2 ⊕ Fin 2)) where
  __ := PaperLib.ModularM.instComplOrthomodularLatticeSum
  existsOp := mo2ExistsOp
  existsOp_bot := rfl
  le_existsOp x := by
    have hbot_le (u : ModularM (Fin 2 ⊕ Fin 2)) :
        @LE.le _ PaperLib.ModularM.instComplOrthomodularLatticeSum.toLE .bot u := bot_le
    have hle_top (u : ModularM (Fin 2 ⊕ Fin 2)) :
        @LE.le _ PaperLib.ModularM.instComplOrthomodularLatticeSum.toLE u .top := le_top
    have hle_refl (u : ModularM (Fin 2 ⊕ Fin 2)) :
        @LE.le _ PaperLib.ModularM.instComplOrthomodularLatticeSum.toLE u u := le_rfl
    rcases x with _ | (i | i) | _
    · exact hbot_le _
    · fin_cases i <;> [exact hle_refl _; exact hle_top _]
    · fin_cases i <;> [exact hle_refl _; exact hle_top _]
    · exact hle_top _
  existsOp_sup x y := by
    have hsup (u v : ModularM (Fin 2 ⊕ Fin 2)) :
        u ⊔ v = match u, v with
          | .bot, w => w
          | w, .bot => w
          | .top, _ => .top
          | _, .top => .top
          | .atom a, .atom b => if a = b then .atom a else .top := by
      rcases u with _ | i | _ <;> rcases v with _ | j | _ <;>
        first
        | exact ModularM.bot_sup _
        | exact ModularM.sup_bot _
        | exact ModularM.sup_top _
        | exact ModularM.top_sup _
        | (by_cases hij : i = j
           · subst hij; simp
           · simp [ModularM.atom_sup_atom_of_ne hij, hij])
    change mo2ExistsOp (x ⊔ y) = mo2ExistsOp x ⊔ mo2ExistsOp y
    rw [hsup, hsup]
    rcases x with _ | (i | i) | _ <;> rcases y with _ | (j | j) | _ <;>
      first
      | rfl
      | (fin_cases i <;> rfl)
      | (fin_cases j <;> rfl)
      | (fin_cases i <;> fin_cases j <;> rfl)
  existsOp_idem x := by
    rcases x with _ | (i | i) | _ <;> first | rfl | (fin_cases i <;> rfl)
  existsOp_compl_existsOp x := by
    change mo2ExistsOp ((mo2ExistsOp x)ᶜ) = (mo2ExistsOp x)ᶜ
    rcases x with _ | (i | i) | _ <;> first | rfl | (fin_cases i <;> rfl)

/-- Negative separation witness: unlike monadic Boolean algebras, a `QuantumMonadicAlgebra` need
not satisfy `∃ (x ⊓ ∃ y) = ∃ x ⊓ ∃ y` nor `∀ (x ⊔ ∀ y) = ∀ x ⊔ ∀ y` (witnessed on `MO_2`). -/
theorem exists_not_existsOp_inf_existsOp_mo2 :
    ∃ (L : Type) (_ : QuantumMonadicAlgebra L) (a b : L),
      MonadicOrtholattice.existsOp (b ⊓ MonadicOrtholattice.existsOp a) ≠
        MonadicOrtholattice.existsOp b ⊓ MonadicOrtholattice.existsOp a ∧
      MonadicOrtholattice.forallOp (b ⊔ MonadicOrtholattice.forallOp a) ≠
        MonadicOrtholattice.forallOp b ⊔ MonadicOrtholattice.forallOp a := by
  let a : ModularM (Fin 2 ⊕ Fin 2) := .atom (.inl 0)
  let b : ModularM (Fin 2 ⊕ Fin 2) := .atom (.inl 1)
  have hea : @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a =
      a := rfl
  have heb : @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice b =
      .top := rfl
  have hfa : @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a =
      a := rfl
  have hfb : @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice b =
      .bot := rfl
  have hab_inf : (b ⊓ a : ModularM (Fin 2 ⊕ Fin 2)) = .bot :=
    ModularM.atom_inf_atom_of_ne (by decide)
  have hab_sup : (b ⊔ a : ModularM (Fin 2 ⊕ Fin 2)) = .top :=
    ModularM.atom_sup_atom_of_ne (by decide)
  refine ⟨ModularM (Fin 2 ⊕ Fin 2), mo2QuantumMonadicAlgebra, a, b, ?_, ?_⟩
  · change @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice
        (b ⊓ @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a) ≠
      @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice b ⊓
        @MonadicOrtholattice.existsOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a
    rw [hea, heb, hab_inf, ModularM.top_inf]
    have hbot : @MonadicOrtholattice.existsOp _
        mo2QuantumMonadicAlgebra.toMonadicOrtholattice (.bot : ModularM (Fin 2 ⊕ Fin 2)) = .bot :=
      rfl
    rw [hbot]
    exact fun h ↦ nomatch h
  · change @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice
        (b ⊔ @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a) ≠
      @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice b ⊔
        @MonadicOrtholattice.forallOp _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice a
    rw [hfa, hfb, hab_sup, ModularM.bot_sup]
    have htop : @MonadicOrtholattice.forallOp _
        mo2QuantumMonadicAlgebra.toMonadicOrtholattice (.top : ModularM (Fin 2 ⊕ Fin 2)) = .top :=
      @MonadicOrtholattice.forallOp_top _ mo2QuantumMonadicAlgebra.toMonadicOrtholattice
    rw [htop]
    exact fun h ↦ nomatch h

end QuantumMonadicAlgebra

end QuantumLogic
