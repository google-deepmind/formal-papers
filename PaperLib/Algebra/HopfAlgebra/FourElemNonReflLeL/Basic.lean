module

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# The Relation $\le_L$ and Implicative Involutive BE Algebras

This module develops the binary relation $\le_L$ on involutive BE algebras, constructs the
four-element counterexample `QuantumAlgebra.FourElemNonReflLeL` demonstrating that $\le_L$ need
not be reflexive in general involutive BE algebras, and formalizes implicative involutive BE
algebras together with their axiomatic characterizations and $\le_L$ partial-order properties.

## Main declarations

- `InvolutiveBEAlgebra.leL`, `InvolutiveBEAlgebra.leL_def`, `InvolutiveBEAlgebra.leL_iff`,
  `InvolutiveBEAlgebra.instDecidableLeL`, `InvolutiveBEAlgebra.leL_iff_bCompl_imp_eq`,
  `InvolutiveBEAlgebra.leL_iff_bCompl_eq`, `InvolutiveBEAlgebra.leL_iff_odot`,
  `InvolutiveBEAlgebra.le_of_leL`, `InvolutiveBEAlgebra.leL_antisymm`,
  `InvolutiveBEAlgebra.leL_trans`: the relation $x \le_L y \iff x = (x \to y^*)^*$ on involutive
  BE algebras, its equivalent characterizations, implication $x \le y$, antisymmetry, and
  transitivity.
- `QuantumAlgebra.FourElemNonReflLeL`, `QuantumAlgebra.FourElemNonReflLeL.not_leL_self`,
  `QuantumAlgebra.FourElemNonReflLeL.not_forall_leL_refl`: a 4-element involutive BE algebra in
  which $\le_L$ fails reflexivity.
- `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_imp_eq_self`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.ext`: implicative involutive BE algebras.
- `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.bCompl_imp_self`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_bCompl_self`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_imp_imp_self`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_imp_eq`: characteristic identities `(iG)`,
  `(Iabs-i)`, and `(Pimpl)`.
- `InvolutiveBEAlgebra.SatisfiesImpl`, `InvolutiveBEAlgebra.satisfiesImpl_iff`,
  `InvolutiveBEAlgebra.toImplicativeOfSatisfiesImpl`,
  `InvolutiveBEAlgebra.toImplicativeOfIGAndIAbs`,
  `InvolutiveBEAlgebra.toImplicativeOfPimplAndIAbs`,
  `InvolutiveBEAlgebra.implicative_iff_iG_and_iabs`,
  `InvolutiveBEAlgebra.implicative_iff_pimpl_and_iabs`,
  `InvolutiveBEAlgebra.implicative_tfae`, `InvolutiveBEAlgebra.bool_satisfiesImpl`,
  `InvolutiveBEAlgebra.not_satisfiesImpl_fourElemNonReflLeL`: TFAE axiomatic characterization of
  implicative involutive BE algebras with positive and sharpness witnesses.
- `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_refl`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leLPartialOrder`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_of_leQ`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_imp_right`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp`,
  `QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.oplus_leL`: partial-order and $\le_L$-arithmetic
  laws in implicative involutive BE algebras.

## References

* Lavinia Corina Ciungu, *Classification of states on certain orthomodular structures*,
  arXiv:2503.00006 (2025) (source licensed under CC0 1.0).
-/

public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

namespace InvolutiveBEAlgebra

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- The relation $x \le_L y \iff x = (x \to y^*)^*$ in an involutive BE algebra. -/
def leL (x y : X) : Prop :=
  x = bCompl (imp x (bCompl y))

/-- Definitional unfolding of `leL`. -/
lemma leL_def (x y : X) : leL x y = (x = bCompl (imp x (bCompl y))) := by
  rfl

/-- Characterization of `leL x y`. -/
@[grind =]
lemma leL_iff (x y : X) : leL x y ↔ x = bCompl (imp x (bCompl y)) := by
  exact Iff.rfl

/-- Decidability of `leL` when equality on `X` is decidable. -/
instance instDecidableLeL [DecidableEq X] (x y : X) : Decidable (leL x y) :=
  decidable_of_iff (x = bCompl (imp x (bCompl y))) (leL_iff x y).symm

/-- Equivalent form $x \le_L y \iff x^* = x \to y^*$. -/
lemma leL_iff_bCompl_imp_eq (x y : X) : leL x y ↔ bCompl x = imp x (bCompl y) := by
  rw [leL_iff]
  constructor
  · intro h
    conv_lhs => rw [h]
    rw [bCompl_bCompl]
  · intro h
    rw [← h, bCompl_bCompl]

/-- Equivalent form $x \le_L y \iff x^* = y \to x^*$. -/
lemma leL_iff_bCompl_eq (x y : X) : leL x y ↔ bCompl x = imp y (bCompl x) := by
  rw [leL_iff_bCompl_imp_eq, imp_bCompl_comm]

/-- Expressing $x \le_L y$ via $\odot$: $x \le_L y \iff x = x \odot y$. -/
lemma leL_iff_odot (x y : X) : leL x y ↔ x = odot x y := by
  rw [leL_iff, odot_def]

/-- The relation $x \le_L y$ implies $x \le y$ in every involutive BE algebra. -/
lemma le_of_leL {x y : X} (h : leL x y) : x ≤ y := by
  rw [le_iff_imp_eq_one, ← bCompl_imp_bCompl y x, (leL_iff_bCompl_imp_eq x y).1 h]
  exact imp_imp_self (bCompl y) x

/-- Antisymmetry of $\le_L$ in every involutive BE algebra. -/
lemma leL_antisymm {x y : X} (hxy : leL x y) (hyx : leL y x) : x = y := by
  rw [leL_iff] at hxy hyx
  rw [hxy, imp_bCompl_comm, ← hyx]

/-- Transitivity of $\le_L$ in every involutive BE algebra. -/
lemma leL_trans {x y z : X} (hxy : leL x y) (hyz : leL y z) : leL x z := by
  have himp : imp x (bCompl z) = imp x (bCompl y) := by
    conv_lhs => rw [(leL_iff x y).1 hxy]
    rw [bCompl_imp_imp, bCompl_bCompl, ← (leL_iff_bCompl_imp_eq y z).1 hyz,
      ← (leL_iff_bCompl_imp_eq x y).1 hxy]
  rw [leL_iff, himp, ← (leL_iff x y).1 hxy]

end InvolutiveBEAlgebra

namespace QuantumAlgebra

/-- A 4-element involutive BE algebra in which $\le_L$ fails reflexivity. -/
inductive FourElemNonReflLeL : Type
  /-- Bottom element $0$. -/ | zero
  /-- Atom $a$. -/ | a
  /-- Atom $b$. -/ | b
  /-- Top element $1$. -/ | one
  deriving DecidableEq, Repr

namespace FourElemNonReflLeL

/-- Finite enumeration of `FourElemNonReflLeL`. -/
instance instFintype : Fintype FourElemNonReflLeL where
  elems := {.zero, .a, .b, .one}
  complete x := by cases x <;> simp

/-- `FourElemNonReflLeL` is nontrivial. -/
instance instNontrivial : Nontrivial FourElemNonReflLeL :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Top element of `FourElemNonReflLeL`. -/
instance instOne : One FourElemNonReflLeL := ⟨.one⟩

/-- Bottom element of `FourElemNonReflLeL`. -/
instance instZero : Zero FourElemNonReflLeL := ⟨.zero⟩

/-- Implication table of `FourElemNonReflLeL`. -/
def impTable : FourElemNonReflLeL → FourElemNonReflLeL → FourElemNonReflLeL
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, _ => .one
  | .b, .zero => .a
  | .b, _ => .one
  | .one, y => y

/-- Order $x \le y \iff x \to y = 1$ on `FourElemNonReflLeL`. -/
instance instLE : LE FourElemNonReflLeL :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `FourElemNonReflLeL`. -/
instance instDecidableLE (x y : FourElemNonReflLeL) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- `FourElemNonReflLeL` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra FourElemNonReflLeL where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `FourElemNonReflLeL` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra FourElemNonReflLeL where
  zero_le x := by cases x <;> rfl

/-- `FourElemNonReflLeL` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra FourElemNonReflLeL where
  bCompl_bCompl x := by simp only [bCompl_def]; cases x <;> rfl

/-- Evaluation of `imp` on `FourElemNonReflLeL`. -/
@[simp]
lemma imp_eq (x y : FourElemNonReflLeL) : imp x y = impTable x y :=
  rfl

/-- Evaluation of `bCompl` on `FourElemNonReflLeL`. -/
@[simp]
lemma bCompl_eq (x : FourElemNonReflLeL) : bCompl x = impTable x .zero :=
  bCompl_def x

/-- In `FourElemNonReflLeL`, $\le_L$ fails reflexivity at `.a`. -/
lemma not_leL_self : ¬ leL FourElemNonReflLeL.a FourElemNonReflLeL.a := by
  rw [leL_iff, bCompl_eq, imp_eq, bCompl_eq]
  decide

/-- The relation $\le_L$ is not reflexive (hence not a partial order) on general involutive BE
algebras, witnessed by `FourElemNonReflLeL`. -/
theorem not_forall_leL_refl : ¬ ∀ x : FourElemNonReflLeL, leL x x := by
  intro hrefl
  exact not_leL_self (hrefl .a)

end FourElemNonReflLeL

/-- An *implicative involutive BE algebra* is an involutive BE algebra satisfying `(Impl)`:
$(x \to y) \to x = x$. -/
class ImplicativeInvolutiveBEAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Peirce / implicative axiom `(Impl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_self (x y : X) : imp (imp x y) x = x

namespace ImplicativeInvolutiveBEAlgebra

/-- Extensionality for `ImplicativeInvolutiveBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeInvolutiveBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Identity `(iG)` ($x^* \to x = x$) in an implicative involutive BE algebra. -/
@[simp, grind =]
lemma bCompl_imp_self (x : X) : imp (bCompl x) x = x := by
  rw [bCompl_def, imp_imp_eq_self]

/-- Dual form of `(iG)` ($x \to x^* = x^*$) in an implicative involutive BE algebra. -/
@[simp, grind =]
lemma imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x := by
  have h := bCompl_imp_self (bCompl x)
  rwa [bCompl_bCompl] at h

/-- Absorption-implication identity `(Iabs-i)`: $(x \to (x \to y)) \to x = x$. -/
@[grind =]
lemma imp_imp_imp_self (x y : X) : imp (imp x (imp x y)) x = x :=
  imp_imp_eq_self x (imp x y)

/-- Pseudo-contraction identity `(Pimpl)`: $x \to (x \to y) = x \to y$. -/
@[simp, grind =]
lemma imp_imp_eq (x y : X) : imp x (imp x y) = imp x y := by
  calc
    imp x (imp x y)
      = imp x (imp (imp (imp x y) x) y) := by rw [imp_imp_eq_self x y]
    _ = imp (imp (imp x y) x) (imp x y) := imp_left_comm _ _ _
    _ = imp x y := imp_imp_eq_self (imp x y) x

/-- Reflexivity of $\le_L$ in every implicative involutive BE algebra. -/
@[simp]
lemma leL_refl (x : X) : leL x x := by
  rw [leL_iff_bCompl_imp_eq, imp_bCompl_self]

/-- Canonical partial order induced by $\le_L$ on an implicative involutive BE algebra. -/
@[instance_reducible]
def leLPartialOrder : PartialOrder X where
  le := leL
  le_refl := leL_refl
  le_trans _ _ _ := leL_trans
  le_antisymm _ _ := leL_antisymm

/-- Contraposition equivalence $x \le_L y \iff y^* \le_L x^*$ in an implicative involutive BE
algebra. -/
lemma leL_iff_bCompl_leL_bCompl (x y : X) : leL x y ↔ leL (bCompl y) (bCompl x) := by
  rw [leL_iff_bCompl_eq, leL_iff_bCompl_eq, bCompl_bCompl]
  constructor
  · intro h
    conv_rhs => rw [h]
    exact (imp_imp_eq_self y (bCompl x)).symm
  · intro h
    conv_rhs => rw [h]
    exact (imp_imp_eq_self (bCompl x) y).symm

/-- Order comparison: $x \le_Q y$ implies $x \le_L y$ in an implicative involutive BE algebra. -/
lemma leL_of_leQ {x y : X} (h : leQ x y) : leL x y := by
  rw [leL_iff_bCompl_imp_eq]
  calc
    bCompl x = bCompl (cap x y) := by rw [← (leQ_iff x y).1 h]
    _ = imp (imp (bCompl x) (bCompl y)) (bCompl y) := by rw [cap_def, bCompl_bCompl]
    _ = imp (imp y x) (bCompl y) := by rw [bCompl_imp_bCompl]
    _ = imp (imp y x) (imp y (bCompl y)) := by rw [imp_bCompl_self]
    _ = imp (cap x y) (bCompl y) := by rw [← cap_imp]
    _ = imp x (bCompl y) := by rw [← (leQ_iff x y).1 h]

/-- Right implication monotonicity under $\le_L$: $x \le_L y \to x$ in an implicative involutive
BE algebra. -/
lemma leL_imp_right (x y : X) : leL x (imp y x) := by
  rw [leL_iff_bCompl_eq, ← bCompl_imp_bCompl x y]
  exact (imp_imp_eq_self (bCompl x) (bCompl y)).symm

/-- Dual implication monotonicity under $\le_L$: $x^* \le_L x \to y$ in an implicative involutive
BE algebra. -/
lemma bCompl_leL_imp (x y : X) : leL (bCompl x) (imp x y) := by
  rw [leL_iff_bCompl_eq, bCompl_bCompl]
  exact (imp_imp_eq_self x y).symm

/-- Join property of $\oplus$ under $\le_L$: $x \le_L z$ and $y \le_L z$ imply
$x \oplus y \le_L z$. -/
lemma oplus_leL {x y z : X} (hx : leL x z) (hy : leL y z) : leL (oplus x y) z := by
  have hxz : imp (bCompl x) z = z := by
    have hzx := (leL_iff_bCompl_leL_bCompl x z).1 hx
    rw [leL_iff_bCompl_eq] at hzx
    simp only [bCompl_bCompl] at hzx
    exact hzx.symm
  have hyz : imp (bCompl z) y = z := by
    have hzy := (leL_iff_bCompl_leL_bCompl y z).1 hy
    rw [leL_iff_bCompl_imp_eq] at hzy
    simp only [bCompl_bCompl] at hzy
    exact hzy.symm
  rw [leL_iff_bCompl_leL_bCompl, leL_iff_bCompl_imp_eq]
  simp only [bCompl_bCompl, oplus_def]
  conv_rhs => rw [imp_left_comm, hyz, hxz]

end ImplicativeInvolutiveBEAlgebra

end QuantumAlgebra

namespace InvolutiveBEAlgebra

open QuantumAlgebra

/-- The implicative condition `(Impl)`: $(x \to y) \to x = x$. -/
def SatisfiesImpl (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, imp (imp x y) x = x

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Definitional characterization of `SatisfiesImpl`. -/
lemma satisfiesImpl_iff : SatisfiesImpl X ↔ ∀ x y : X, imp (imp x y) x = x :=
  Iff.rfl

/-- Upgrade an `InvolutiveBEAlgebra` satisfying `(Impl)` to `ImplicativeInvolutiveBEAlgebra`. -/
@[expose, instance_reducible]
def toImplicativeOfSatisfiesImpl (h : SatisfiesImpl X) :
    ImplicativeInvolutiveBEAlgebra X where
  imp_imp_eq_self := satisfiesImpl_iff.1 h

/-- Construct an `ImplicativeInvolutiveBEAlgebra` from `(iG)` and `(Iabs-i)`. -/
@[expose, instance_reducible]
def toImplicativeOfIGAndIAbs (hiG : ∀ x : X, imp (bCompl x) x = x)
    (habs : ∀ x y : X, imp (imp x (imp x y)) x = x) :
    ImplicativeInvolutiveBEAlgebra X where
  imp_imp_eq_self x y := by
    have hpimpl : imp x (imp x y) = imp x y := by
      calc
        imp x (imp x y) = imp x (imp x (imp (bCompl y) y)) := by rw [hiG y]
        _ = imp x (imp (bCompl (imp x y)) y) := by rw [bCompl_imp_imp]
        _ = imp (bCompl (imp x y)) (imp x y) := imp_left_comm _ _ _
        _ = imp x y := hiG (imp x y)
    rw [← hpimpl, habs]

/-- Construct an `ImplicativeInvolutiveBEAlgebra` from `(Pimpl)` and `(Iabs-i)`. -/
@[expose, instance_reducible]
def toImplicativeOfPimplAndIAbs (hpimpl : ∀ x y : X, imp x (imp x y) = imp x y)
    (habs : ∀ x y : X, imp (imp x (imp x y)) x = x) :
    ImplicativeInvolutiveBEAlgebra X where
  imp_imp_eq_self x y := by
    rw [← hpimpl x y, habs]

/-- An involutive BE algebra is implicative if and only if `(iG)` and `(Iabs-i)` hold. -/
theorem implicative_iff_iG_and_iabs :
    SatisfiesImpl X ↔
      (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) := by
  constructor
  · intro h
    let A := toImplicativeOfSatisfiesImpl h
    exact ⟨@ImplicativeInvolutiveBEAlgebra.bCompl_imp_self X A,
      @ImplicativeInvolutiveBEAlgebra.imp_imp_imp_self X A⟩
  · rintro ⟨hiG, habs⟩
    exact @(toImplicativeOfIGAndIAbs hiG habs).imp_imp_eq_self

/-- An involutive BE algebra is implicative if and only if `(Pimpl)` and `(Iabs-i)` hold. -/
theorem implicative_iff_pimpl_and_iabs :
    SatisfiesImpl X ↔
      (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) := by
  constructor
  · intro h
    let A := toImplicativeOfSatisfiesImpl h
    exact ⟨@ImplicativeInvolutiveBEAlgebra.imp_imp_eq X A,
      @ImplicativeInvolutiveBEAlgebra.imp_imp_imp_self X A⟩
  · rintro ⟨hpimpl, habs⟩
    exact @(toImplicativeOfPimplAndIAbs hpimpl habs).imp_imp_eq_self

/-- TFAE characterization of implicative involutive BE algebras via `(Impl)`, `(iG)` and `(Iabs-i)`,
and `(Pimpl)` and `(Iabs-i)`. -/
theorem implicative_tfae :
    List.TFAE
      [ SatisfiesImpl X,
        (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x),
        (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) ] := by
  tfae_have 1 ↔ 2 := implicative_iff_iG_and_iabs
  tfae_have 1 ↔ 3 := implicative_iff_pimpl_and_iabs
  tfae_finish

/-- The two-element Boolean involutive BE algebra satisfies `(Impl)`. -/
theorem bool_satisfiesImpl : SatisfiesImpl Bool := by
  intro x y
  simp only [Bool.imp_eq]
  cases x <;> cases y <;> rfl

/-- `FourElemNonReflLeL` does not satisfy `(Impl)`, witnessing that implicativity is a strict
strengthening of being an involutive BE algebra. -/
theorem not_satisfiesImpl_fourElemNonReflLeL : ¬ SatisfiesImpl FourElemNonReflLeL := by
  intro h
  have hba := h .a .zero
  simp only [FourElemNonReflLeL.imp_eq] at hba
  exact absurd hba (by decide)

end InvolutiveBEAlgebra

end
