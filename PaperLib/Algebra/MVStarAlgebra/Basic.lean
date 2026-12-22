module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import Mathlib.Tactic.Abel

/-!
# MV*-Algebras, Orthogonal-Pair Bridge with MV-Algebras, and Symmetric Interval Models

This module formalizes Lewin–Sagastume–Mikenberg's MV*-algebras (`MVStarAlgebra`), axiomatizing
truncated arithmetic on $[-1, 1]$ with dedicated operation names (`msAdd`, `msNeg`, `msZero`,
`msOne`) to avoid typeclass diamonds on `Set.Icc`, `Prod`, `Pi`, and `ℝ`.

## Main declarations

- `MVStarAlgebra`, `MVStarAlgebra.ext_inst`, `MVStarAlgebra.ofInjective`, `MVStarAlgebra.posPart`,
  `MVStarAlgebra.negPart`, `MVStarAlgebra.msSup`, `MVStarAlgebra.msInf`, `MVStarAlgebra.msLe`.
- Core calculus: `MVStarAlgebra.posPart_add_negPart`, `MVStarAlgebra.msLe_refl`,
  `MVStarAlgebra.msLe_antisymm`, `MVStarAlgebra.msLe_trans`, `MVStarAlgebra.msLe_one`,
  `MVStarAlgebra.neg_one_msLe`, `MVStarAlgebra.msAdd_mono`, `MVStarAlgebra.msNeg_msLe_msNeg_iff`,
  `MVStarAlgebra.msLe_iff_zero_msLe_neg_add`, `MVStarAlgebra.zero_msLe_iff_posPart_eq`,
  `MVStarAlgebra.msLe_zero_iff_negPart_eq`, `MVStarAlgebra.zero_msLe_iff_negPart_eq_zero`,
  `MVStarAlgebra.posSet_eq_range_posPart`, `MVStarAlgebra.negSet_eq_range_negPart`,
  `MVStarAlgebra.posPart_add_of_pos`.
- Bridge with `MVAlgebra`: `MVStarPosCone`, `MVStarPosCone.instMVAlgebra`, `MVStarOrthogonalPair`,
  `MVStarOrthogonalPair.instMVStarAlgebra`, `MVHom.mapOrthogonalPair`,
  `MVHom.mapOrthogonalPair_injective`, `MVStarAlgebra.equivOrthogonalPairPosCone`.
- Morphisms, subalgebras, and products: `MVStarHom`, `MVStarEquiv`, `MVStarSubalgebra`,
  `Prod.instMVStarAlgebra`, `Pi.instMVStarAlgebra`, `ULift.instMVStarAlgebra`.
- Interval models & witnesses: `MVStarAlgebra.instMVStarAlgebraSymmIcc`,
  `MVStarOrthogonalPair.equivSymmInterval`, `StandardMVStar`, and `[Nontrivial]` witnesses.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MVAlgebra

/-! ### Section 1: Equational Definition, Derived Operations, and Core Calculus -/

/-- An *MV*-algebra* `(B, ⊕, -, 0, 1)` axiomatizing truncated arithmetic on `[-1, 1]` via the
twelve equational axioms `(MV*1)`–`(MV*12)` of Lewin–Sagastume–Mikenberg. Dedicated operation
names avoid typeclass diamonds on `Set.Icc`, `Prod`, `Pi`, and `ℝ`. -/
class MVStarAlgebra (B : Type*) where
  /-- Truncated MV*-addition `x ⊕ y`. -/
  msAdd : B → B → B
  /-- Involutive additive negation `-x`. -/
  msNeg : B → B
  /-- Additive identity element `0`. -/
  msZero : B
  /-- Top positive unit constant `1`. -/
  msOne : B
  /-- Axiom `(MV*1)`: commutativity `x ⊕ y = y ⊕ x`. -/
  msAdd_comm (x y : B) : msAdd x y = msAdd y x
  /-- Axiom `(MV*2)`: restricted associativity with outer `1 ⊕ ·` terms. -/
  msAdd_assoc_one (x y z : B) :
    msAdd (msAdd msOne x) (msAdd y (msAdd msOne z)) =
      msAdd (msAdd (msAdd msOne x) y) (msAdd msOne z)
  /-- Axiom `(MV*3)`: inverse cancellation `x ⊕ (-x) = 0`. -/
  msAdd_neg_self (x : B) : msAdd x (msNeg x) = msZero
  /-- Axiom `(MV*4)`: absorption `(x ⊕ 1) ⊕ 1 = 1`. -/
  msAdd_one_one (x : B) : msAdd (msAdd x msOne) msOne = msOne
  /-- Axiom `(MV*5)`: right additive identity `x ⊕ 0 = x`. -/
  msAdd_zero (x : B) : msAdd x msZero = x
  /-- Axiom `(MV*6)`: negation distributes over addition `-(x ⊕ y) = (-x) ⊕ (-y)`. -/
  msNeg_msAdd (x y : B) : msNeg (msAdd x y) = msAdd (msNeg x) (msNeg y)
  /-- Axiom `(MV*7)`: double negation involution `-(-x) = x`. -/
  msNeg_msNeg (x : B) : msNeg (msNeg x) = x
  /-- Axiom `(MV*8)`: positive/negative part decomposition of sums. -/
  msAdd_eq_pos_neg (x y : B) :
    let pos (a : B) := msAdd msOne (msAdd (msNeg msOne) a)
    let neg (a : B) := msAdd (msNeg msOne) (msAdd msOne a)
    msAdd x y = msAdd (msAdd (pos x) (pos y)) (msAdd (neg x) (neg y))
  /-- Axiom `(MV*9)`: positive part of `-x ⊕ (x ⊕ y)`. -/
  pos_neg_add_add (x y : B) :
    let pos (a : B) := msAdd msOne (msAdd (msNeg msOne) a)
    pos (msAdd (msNeg x) (msAdd x y)) = msAdd (msNeg (pos x)) (msAdd (pos x) (pos y))
  /-- Axiom `(MV*10)`: commutativity of the derived join `x ∨ y = y ∨ x`. -/
  msSup_comm' (x y : B) :
    let pos (a : B) := msAdd msOne (msAdd (msNeg msOne) a)
    let neg (a : B) := msAdd (msNeg msOne) (msAdd msOne a)
    let sup (a b : B) := msAdd (msAdd (pos a) (pos (msAdd (msNeg (pos a)) (pos b))))
      (msAdd (neg a) (pos (msAdd (msNeg (neg a)) (neg b))))
    sup x y = sup y x
  /-- Axiom `(MV*11)`: associativity of the derived join `x ∨ (y ∨ z) = (x ∨ y) ∨ z`. -/
  msSup_assoc' (x y z : B) :
    let pos (a : B) := msAdd msOne (msAdd (msNeg msOne) a)
    let neg (a : B) := msAdd (msNeg msOne) (msAdd msOne a)
    let sup (a b : B) := msAdd (msAdd (pos a) (pos (msAdd (msNeg (pos a)) (pos b))))
      (msAdd (neg a) (pos (msAdd (msNeg (neg a)) (neg b))))
    sup x (sup y z) = sup (sup x y) z
  /-- Axiom `(MV*12)`: distributivity `x ⊕ (y ∨ z) = (x ⊕ y) ∨ (x ⊕ z)`. -/
  msAdd_msSup' (x y z : B) :
    let pos (a : B) := msAdd msOne (msAdd (msNeg msOne) a)
    let neg (a : B) := msAdd (msNeg msOne) (msAdd msOne a)
    let sup (a b : B) := msAdd (msAdd (pos a) (pos (msAdd (msNeg (pos a)) (pos b))))
      (msAdd (neg a) (pos (msAdd (msNeg (neg a)) (neg b))))
    msAdd x (sup y z) = sup (msAdd x y) (msAdd x z)

attribute [simp, grind =] MVStarAlgebra.msAdd_neg_self MVStarAlgebra.msAdd_one_one
  MVStarAlgebra.msAdd_zero MVStarAlgebra.msNeg_msNeg

namespace MVStarAlgebra

/-- Extensionality for `MVStarAlgebra` instances on the same carrier `B`. -/
@[ext] theorem ext_inst {B : Type*} {M₁ M₂ : MVStarAlgebra B}
    (hAdd : ∀ x y : B, @msAdd B M₁ x y = @msAdd B M₂ x y)
    (hNeg : ∀ x : B, @msNeg B M₁ x = @msNeg B M₂ x)
    (hZero : @msZero B M₁ = @msZero B M₂) (hOne : @msOne B M₁ = @msOne B M₂) : M₁ = M₂ := by
  cases M₁ with | mk a₁ n₁ z₁ o₁ _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases M₂ with | mk a₂ n₂ z₂ o₂ _ _ _ _ _ _ _ _ _ _ _ _ =>
  have hA : a₁ = a₂ := funext fun x ↦ funext fun y ↦ hAdd x y
  have hN : n₁ = n₂ := funext hNeg; dsimp only at hZero hOne; subst hA hN hZero hOne; rfl

/-- Pull back an `MVStarAlgebra` structure along an injective map preserving `0`, `1`, `-`, `⊕`. -/
@[instance_reducible]
def ofInjective {α β : Type*} [MVStarAlgebra β] (f : α → β) (hf : Function.Injective f)
    (add : α → α → α) (neg : α → α) (zero one : α) (h0 : f zero = msZero) (h1 : f one = msOne)
    (hn : ∀ x, f (neg x) = msNeg (f x)) (ha : ∀ x y, f (add x y) = msAdd (f x) (f y)) :
    MVStarAlgebra α where
  msAdd := add; msNeg := neg; msZero := zero; msOne := one
  msAdd_comm _ _ := hf <| by rw [ha, ha, msAdd_comm]
  msAdd_assoc_one _ _ _ := hf <| by simp only [ha, h1]; exact msAdd_assoc_one _ _ _
  msAdd_neg_self _ := hf <| by rw [ha, hn, msAdd_neg_self, h0]
  msAdd_one_one _ := hf <| by simp only [ha, h1]; exact msAdd_one_one _
  msAdd_zero _ := hf <| by rw [ha, h0, msAdd_zero]
  msNeg_msAdd _ _ := hf <| by rw [hn, ha, ha, hn, hn, msNeg_msAdd]
  msNeg_msNeg _ := hf <| by rw [hn, hn, msNeg_msNeg]
  msAdd_eq_pos_neg _ _ := hf <| by dsimp only; simp only [ha, hn, h1]; exact msAdd_eq_pos_neg _ _
  pos_neg_add_add _ _ := hf <| by dsimp only; simp only [ha, hn, h1]; exact pos_neg_add_add _ _
  msSup_comm' _ _ := hf <| by dsimp only; simp only [ha, hn, h1]; exact msSup_comm' _ _
  msSup_assoc' _ _ _ := hf <| by dsimp only; simp only [ha, hn, h1]; exact msSup_assoc' _ _ _
  msAdd_msSup' _ _ _ := hf <| by dsimp only; simp only [ha, hn, h1]; exact msAdd_msSup' _ _ _

variable {B : Type*} [MVStarAlgebra B]

/-- Positive part `x⁺ := 1 ⊕ (-1 ⊕ x)` of an element in an MV*-algebra. -/
def posPart (x : B) : B := msAdd msOne (msAdd (msNeg msOne) x)

theorem posPart_def (x : B) : posPart x = msAdd msOne (msAdd (msNeg msOne) x) := rfl

/-- Negative part `x⁻ := -1 ⊕ (1 ⊕ x)` of an element in an MV*-algebra. -/
def negPart (x : B) : B := msAdd (msNeg msOne) (msAdd msOne x)

theorem negPart_def (x : B) : negPart x = msAdd (msNeg msOne) (msAdd msOne x) := rfl

/-- Derived lattice join `x ∨ y := (x⁺ ⊕ (-x⁺ ⊕ y⁺)⁺) ⊕ (x⁻ ⊕ (-x⁻ ⊕ y⁻)⁺)`. -/
def msSup (x y : B) : B :=
  msAdd (msAdd (posPart x) (posPart (msAdd (msNeg (posPart x)) (posPart y))))
    (msAdd (negPart x) (posPart (msAdd (msNeg (negPart x)) (negPart y))))

theorem msSup_def (x y : B) : msSup x y =
    msAdd (msAdd (posPart x) (posPart (msAdd (msNeg (posPart x)) (posPart y))))
      (msAdd (negPart x) (posPart (msAdd (msNeg (negPart x)) (negPart y)))) := rfl

/-- Derived lattice meet `x ∧ y := -((-x) ∨ (-y))`. -/
def msInf (x y : B) : B := msNeg (msSup (msNeg x) (msNeg y))

theorem msInf_def (x y : B) : msInf x y = msNeg (msSup (msNeg x) (msNeg y)) := rfl

/-- Natural MV*-algebra partial order `x ≤ y ↔ x ∨ y = y`. -/
def msLe (x y : B) : Prop := msSup x y = y

theorem msLe_def (x y : B) : msLe x y ↔ msSup x y = y := Iff.rfl

theorem msSup_comm (x y : B) : msSup x y = msSup y x := msSup_comm' x y

theorem msSup_assoc (x y z : B) : msSup x (msSup y z) = msSup (msSup x y) z := msSup_assoc' x y z

theorem msAdd_msSup (x y z : B) : msAdd x (msSup y z) = msSup (msAdd x y) (msAdd x z) :=
  msAdd_msSup' x y z

theorem msAdd_eq_posPart_add_negPart (x y : B) :
    msAdd x y = msAdd (msAdd (posPart x) (posPart y)) (msAdd (negPart x) (negPart y)) :=
  msAdd_eq_pos_neg x y

theorem posPart_neg_add_add (x y : B) :
    posPart (msAdd (msNeg x) (msAdd x y)) =
      msAdd (msNeg (posPart x)) (msAdd (posPart x) (posPart y)) := pos_neg_add_add x y

@[simp, grind =] theorem msZero_msAdd (x : B) : msAdd msZero x = x := by rw [msAdd_comm, msAdd_zero]

@[simp, grind =] theorem msNeg_msAdd_self (x : B) : msAdd (msNeg x) x = msZero := by
  rw [msAdd_comm, msAdd_neg_self]

@[simp, grind =] theorem msNeg_msZero : msNeg (msZero : B) = msZero := by
  have h := msAdd_neg_self (msZero : B); rwa [msZero_msAdd] at h

@[simp, grind =] theorem msOne_msAdd_msOne : msAdd (msOne : B) msOne = msOne := by
  have h := msAdd_one_one (msZero : B); rwa [msZero_msAdd] at h

@[simp, grind =] theorem msOne_msAdd_msOne_msAdd (x : B) : msAdd msOne (msAdd msOne x) = msOne := by
  rw [msAdd_comm msOne x, msAdd_comm msOne _, msAdd_one_one]

@[simp, grind =] theorem msNeg_posPart (x : B) : msNeg (posPart x) = negPart (msNeg x) := by
  rw [posPart_def, negPart_def, msNeg_msAdd, msNeg_msAdd, msNeg_msNeg]

@[simp, grind =] theorem msNeg_negPart (x : B) : msNeg (negPart x) = posPart (msNeg x) := by
  rw [posPart_def, negPart_def, msNeg_msAdd, msNeg_msAdd, msNeg_msNeg]

@[simp, grind =] theorem posPart_zero : posPart (msZero : B) = msZero := by
  rw [posPart_def, msAdd_zero, msAdd_neg_self]

@[simp, grind =] theorem negPart_zero : negPart (msZero : B) = msZero := by
  rw [negPart_def, msAdd_zero, msNeg_msAdd_self]

@[simp, grind =] theorem posPart_one : posPart (msOne : B) = msOne := by
  rw [posPart_def, msNeg_msAdd_self, msAdd_zero]

@[simp, grind =] theorem negPart_one : negPart (msOne : B) = msZero := by
  rw [negPart_def, msOne_msAdd_msOne, msNeg_msAdd_self]

@[simp, grind =] theorem posPart_neg_one : posPart (msNeg (msOne : B)) = msZero := by
  have h := congrArg msNeg (negPart_one (B := B)); rwa [msNeg_negPart, msNeg_msZero] at h

@[simp, grind =] theorem negPart_neg_one : negPart (msNeg (msOne : B)) = msNeg msOne := by
  have h := congrArg msNeg (posPart_one (B := B)); rwa [msNeg_posPart] at h

/-- Jordan decomposition `x⁺ ⊕ x⁻ = x` in every MV*-algebra. -/
@[simp, grind =] theorem posPart_add_negPart (x : B) : msAdd (posPart x) (negPart x) = x := by
  have h := msAdd_eq_posPart_add_negPart x msZero
  rw [msAdd_zero, posPart_zero, negPart_zero, msAdd_zero, msAdd_zero] at h; exact h.symm

@[simp, grind =] theorem negPart_msOne_msAdd (x : B) : negPart (msAdd msOne x) = msZero := by
  rw [negPart_def, msOne_msAdd_msOne_msAdd, msNeg_msAdd_self]

@[simp, grind =] theorem posPart_msOne_msAdd (x : B) : posPart (msAdd msOne x) = msAdd msOne x := by
  have h := posPart_add_negPart (msAdd msOne x); rwa [negPart_msOne_msAdd, msAdd_zero] at h

@[simp, grind =] theorem negPart_posPart (x : B) : negPart (posPart x) = msZero :=
  negPart_msOne_msAdd _

@[simp, grind =] theorem posPart_negPart (x : B) : posPart (negPart x) = msZero := by
  have h := congrArg msNeg (negPart_posPart (msNeg x))
  rwa [msNeg_negPart, msNeg_posPart, msNeg_msNeg, msNeg_msZero] at h

@[simp, grind =] theorem posPart_idem (x : B) : posPart (posPart x) = posPart x :=
  posPart_msOne_msAdd _

@[simp, grind =] theorem negPart_idem (x : B) : negPart (negPart x) = negPart x := by
  have h := congrArg msNeg (posPart_idem (msNeg x))
  rwa [msNeg_posPart, msNeg_posPart, msNeg_msNeg] at h

@[simp, grind =] theorem msOne_msAdd_posPart (x : B) : msAdd msOne (posPart x) = msOne :=
  msOne_msAdd_msOne_msAdd _

@[simp, grind =] theorem posPart_msAdd_msOne (x : B) : msAdd (posPart x) msOne = msOne := by
  rw [msAdd_comm, msOne_msAdd_posPart]

theorem msAdd_assoc_posPart (x y z : B) :
    msAdd (posPart x) (msAdd y (posPart z)) = msAdd (msAdd (posPart x) y) (posPart z) :=
  msAdd_assoc_one (msAdd (msNeg msOne) x) y (msAdd (msNeg msOne) z)

theorem msAdd_assoc_negPart (x y z : B) :
    msAdd (negPart x) (msAdd y (negPart z)) = msAdd (msAdd (negPart x) y) (negPart z) := by
  have h := congrArg msNeg (msAdd_assoc_posPart (msNeg x) (msNeg y) (msNeg z))
  rwa [msNeg_msAdd, msNeg_msAdd, msNeg_msAdd, msNeg_msAdd, msNeg_posPart, msNeg_posPart,
    msNeg_msNeg, msNeg_msNeg, msNeg_msNeg] at h

/-- Positive elements are closed under `msAdd`. -/
theorem posPart_add_of_pos {x y : B} (hx : posPart x = x) (hy : posPart y = y) :
    posPart (msAdd x y) = msAdd x y := by
  have h1 : msAdd msOne (msAdd x y) = msOne := by
    rw [← posPart_one, ← hy, msAdd_assoc_posPart, posPart_one, ← hx,
      msOne_msAdd_posPart, msOne_msAdd_posPart]
  have h := posPart_add_negPart (msAdd x y)
  rwa [negPart_def, h1, msNeg_msAdd_self, msAdd_zero] at h

theorem msInf_comm (x y : B) : msInf x y = msInf y x := by rw [msInf_def, msSup_comm, ← msInf_def]

theorem msInf_assoc (x y z : B) : msInf x (msInf y z) = msInf (msInf x y) z := by
  simp only [msInf_def, msNeg_msNeg, msSup_assoc]
end MVStarAlgebra

/-! ### Section 2: Chang Subdirect Reduction via `PseudoMVAlgebra.Ideal.Representable` -/

section ChangSubdirect
universe u

private lemma mvAlgebra_eq_of_total {A : Type u} [MVAlgebra A] {a b : A}
    (h : ∀ (Q : Type u) [MVAlgebra Q], (∀ x y : Q, mvLe x y ∨ mvLe y x) →
      ∀ π : MVHom A Q, π a = π b) : a = b := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have hinj := ((PseudoMVAlgebra.isRepresentablePseudoMV_tfae A).out 1 2).mp
    (MVAlgebra.isRepresentablePseudoMV A)
  apply hinj
  funext P
  have hcomm : ∀ x y : P.val.Quotient, x + y = y + x := fun x y ↦ by
    obtain ⟨x, rfl⟩ := P.val.quotientMkHom_surjective x
    obtain ⟨y, rfl⟩ := P.val.quotientMkHom_surjective y
    rw [← map_add, ← map_add]; exact congrArg _ (mvAdd_comm x y)
  let _ : MVAlgebra P.val.Quotient := PseudoMVAlgebra.toMVAlgebraOfAddComm P.val.Quotient hcomm
  have htot : ∀ x y : P.val.Quotient, mvLe x y ∨ mvLe y x := fun x y ↦ by
    rcases (PseudoMVAlgebra.isPseudoMVChain_primeNormalQuotient P).le_total x y with hle | hle
    · exact Or.inl ((PseudoMVAlgebra.le_iff_pNegL_add_eq_one x y).mp hle)
    · exact Or.inr ((PseudoMVAlgebra.le_iff_pNegL_add_eq_one y x).mp hle)
  exact h P.val.Quotient htot
    ⟨P.val.quotientMkHom, map_zero _, fun x ↦ map_pNegL _ x, fun x y ↦ map_add _ x y⟩

end ChangSubdirect

/-! ### Section 3: Orthogonal-Pair Construction `MVStarOrthogonalPair A` -/

/-- Orthogonal pairs `(a, b)` in an MV-algebra `A` satisfying `a ∧ b = 0`. -/
abbrev MVStarOrthogonalPair (A : Type*) [MVAlgebra A] : Type _ :=
  {p : A × A // mvInf p.1 p.2 = mvZero}

namespace MVStarOrthogonalPair
section Helpers
variable {A : Type*} [MVAlgebra A]

private lemma mvInf_eq_mvSub_mvSub (x y : A) : mvSub x (mvSub x y) = mvInf x y := by
  rw [mvSub_def, mvNeg_mvSub, mvInf_eq_mvMul_mvImp]

private lemma mvSub_eq_self_of_mvInf_eq_zero {x y : A} (h : mvInf x y = mvZero) :
    mvSub x y = x := by have hd := mvSub_mvAdd_mvInf x y; rwa [h, mvAdd_zero] at hd

private lemma mvSub_mvSub (x y z : A) : mvSub (mvSub x y) z = mvSub x (mvAdd y z) := by
  rw [mvSub_def, mvSub_def, mvSub_def, mvMul_assoc, ← mvNeg_mvAdd]

private lemma mvSup_assoc' (x y z : A) : mvSup x (mvSup y z) = mvSup (mvSup x y) z :=
  mvLe_antisymm
    (mvSup_le (mvLe_trans (mvLe_mvSup_left _ _) (mvLe_mvSup_left _ _))
      (mvSup_le (mvLe_trans (mvLe_mvSup_right _ _) (mvLe_mvSup_left _ _)) (mvLe_mvSup_right _ _)))
    (mvSup_le (mvSup_le (mvLe_mvSup_left _ _)
      (mvLe_trans (mvLe_mvSup_left _ _) (mvLe_mvSup_right _ _)))
      (mvLe_trans (mvLe_mvSup_right _ _) (mvLe_mvSup_right _ _)))

private lemma mvInf_assoc' (x y z : A) : mvInf x (mvInf y z) = mvInf (mvInf x y) z := by
  simp only [mvInf_def, mvNeg_neg, mvSup_assoc']

private lemma mvInf_sup_inf_eq_zero {a₁ b₁ a₂ b₂ : A} (h1 : mvInf a₁ b₁ = mvZero)
    (h2 : mvInf a₂ b₂ = mvZero) : mvInf (mvSup a₁ a₂) (mvInf b₁ b₂) = mvZero := by
  rw [mvInf_comm, mvInf_mvSup_left]
  have ha : mvInf (mvInf b₁ b₂) a₁ = mvZero := mvLe_zero_iff.mp <| by
    rw [← h1, mvInf_comm a₁ b₁]
    exact le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvInf_le_left _ _)) (mvInf_le_right _ _)
  have hb : mvInf (mvInf b₁ b₂) a₂ = mvZero := mvLe_zero_iff.mp <| by
    rw [← h2, mvInf_comm a₂ b₂]
    exact le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvInf_le_right _ _)) (mvInf_le_right _ _)
  rw [ha, hb, mvSup_self]

private lemma pairSup_coord {a₁ b₁ a₂ b₂ : A} (ha : mvInf a₁ b₁ = mvZero)
    (hb : mvInf a₂ b₂ = mvZero) :
    mvSub (mvAdd (mvAdd a₁ (mvSub a₂ a₁)) (mvSub (mvSub b₁ b₂) b₁)) (mvSub b₁ (mvSub b₁ b₂)) =
      mvSup a₁ a₂ ∧
    mvSub (mvSub b₁ (mvSub b₁ b₂)) (mvAdd (mvAdd a₁ (mvSub a₂ a₁)) (mvSub (mvSub b₁ b₂) b₁)) =
      mvInf b₁ b₂ := by
  rw [mvLe_iff_mvSub_eq_zero.mp (mvSub_le_self b₁ b₂), mvInf_eq_mvSub_mvSub, mvAdd_zero,
    ← mvSup_eq_mvAdd_mvSub]
  exact ⟨mvSub_eq_self_of_mvInf_eq_zero (mvInf_sup_inf_eq_zero ha hb),
    mvSub_eq_self_of_mvInf_eq_zero (by rw [mvInf_comm]; exact mvInf_sup_inf_eq_zero ha hb)⟩

private lemma mvSplit_total (htot : ∀ x y : A, mvLe x y ∨ mvLe y x) {a b : A}
    (h : mvInf a b = mvZero) : a = mvZero ∨ b = mvZero := by
  rcases htot a b with hle | hle
  · left; rwa [mvLe_antisymm (mvInf_le_left a b) (le_mvInf (mvLe_refl a) hle)] at h
  · right; rwa [mvLe_antisymm (mvInf_le_right a b) (le_mvInf hle (mvLe_refl b))] at h

private lemma pairAssocOne_total (htot : ∀ x y : A, mvLe x y ∨ mvLe y x)
    (x a b z : A) (hab : mvInf a b = mvZero) :
    mvSub (mvAdd x (mvSub (mvAdd a z) b)) (mvSub b (mvAdd a z)) =
      mvSub (mvAdd (mvSub (mvAdd x a) b) z) (mvSub b (mvAdd x a)) ∧
    mvSub (mvSub b (mvAdd a z)) (mvAdd x (mvSub (mvAdd a z) b)) =
      mvSub (mvSub b (mvAdd x a)) (mvAdd (mvSub (mvAdd x a) b) z) := by
  have hsnd (p q : A) : mvSub (mvSub b p) (mvAdd q (mvSub p b)) = mvSub b (mvAdd p q) := by
    have hd : mvSub (mvSub b p) (mvSub p b) = mvSub b p :=
      mvSub_eq_self_of_mvInf_eq_zero (by rw [mvInf_comm]; exact mvSub_mvInf_mvSub p b)
    rw [mvAdd_comm q (mvSub p b), ← mvSub_mvSub, hd, mvSub_mvSub]
  have hcomm_ge {c p q : A} (hp : mvLe c p) (hq : mvLe c q) :
      mvAdd p (mvSub q c) = mvAdd q (mvSub p c) := by
    calc mvAdd p (mvSub q c) = mvAdd (mvAdd (mvSub p c) c) (mvSub q c) := by
            rw [mvAdd_comm (mvSub p c), mvAdd_mvSub_of_mvLe hp]
      _ = mvAdd (mvSub p c) (mvAdd c (mvSub q c)) := mvAdd_assoc _ _ _
      _ = mvAdd q (mvSub p c) := by rw [mvAdd_mvSub_of_mvLe hq, mvAdd_comm]
  have hmixed {p q : A} (hp : mvLe b p) (hq : mvLe q b) :
      mvSub p (mvSub b q) = mvAdd (mvSub p b) q := by
    have hp_eq : p = mvAdd (mvSub b q) (mvAdd (mvSub p b) q) := by
      rw [mvAdd_comm (mvSub b q), mvAdd_assoc, mvAdd_mvSub_of_mvLe hq, mvAdd_comm,
        mvAdd_mvSub_of_mvLe hp]
    have hperp : IsPartialAddDefined (mvSub b q) (mvAdd (mvSub p b) q) := by
      apply IsPartialAddDefined.symm; rw [isPartialAddDefined_iff_mvLe_mvNeg, mvNeg_mvSub]
      have h1 : mvLe (mvSub p b) (mvNeg b) := by rw [mvSub_def]; exact mvMul_le_right p (mvNeg b)
      simpa [mvImp_def] using mvAdd_mono h1 (mvLe_refl q)
    conv_lhs => rw [hp_eq]
    exact hperp.mvSub_mvAdd_self
  refine ⟨?_, ?_⟩
  · rw [mvAdd_comm (mvSub (mvAdd x a) b) z]
    rcases mvSplit_total htot hab with rfl | rfl
    · simp only [zero_mvAdd, mvAdd_zero]
      have hsz {u v : A} (h : mvLe u v) : mvSub u v = mvZero := mvLe_iff_mvSub_eq_zero.mp h
      rcases htot b x with hbx | hxb <;> rcases htot b z with hbz | hzb
      · rw [hsz hbz, hsz hbx, mvSub_zero, mvSub_zero, hcomm_ge hbx hbz]
      · rw [hsz hzb, mvAdd_zero, hsz hbx, mvSub_zero, hmixed hbx hzb, mvAdd_comm]
      · rw [hsz hxb, mvAdd_zero, hsz hbz, mvSub_zero, mvAdd_comm, hmixed hbz hxb, mvAdd_comm]
      · rw [hsz hzb, hsz hxb, mvAdd_zero, mvAdd_zero]
        have hd := hcomm_ge (mvNeg_mvLe_mvNeg_iff.mpr hxb) (mvNeg_mvLe_mvNeg_iff.mpr hzb)
        rw [mvSub_mvNeg, mvSub_mvNeg] at hd
        simpa only [mvNeg_mvAdd, mvNeg_neg, ← mvSub_def] using congrArg mvNeg hd
    · simp only [mvSub_zero, zero_mvSub]; rw [mvAdd_comm z (mvAdd x a), mvAdd_assoc]
  · rw [mvAdd_comm (mvSub (mvAdd x a) b) z, hsnd, hsnd, mvAdd_comm (mvAdd a z) x, ← mvAdd_assoc]

private lemma pairMV9_total (htot : ∀ x y : A, mvLe x y ∨ mvLe y x)
    (a₁ b₁ a₂ b₂ : A) (h1 : mvInf a₁ b₁ = mvZero) (h2 : mvInf a₂ b₂ = mvZero) :
    mvSub (mvAdd b₁ (mvSub (mvAdd a₁ a₂) (mvAdd b₁ b₂)))
      (mvAdd a₁ (mvSub (mvAdd b₁ b₂) (mvAdd a₁ a₂))) = mvSub (mvAdd a₁ a₂) a₁ := by
  rcases mvSplit_total htot h1 with rfl | rfl <;> rcases mvSplit_total htot h2 with rfl | rfl
  · simp only [zero_mvAdd, mvAdd_zero, zero_mvSub, mvSub_zero, mvSub_self]
    exact mvLe_iff_mvSub_eq_zero.mp (mvLe_mvAdd_left b₁ b₂)
  · simp only [zero_mvAdd, mvAdd_zero, mvSub_zero]
    rcases htot b₁ a₂ with hle | hle
    · rw [mvLe_iff_mvSub_eq_zero.mp hle, mvSub_zero, mvAdd_mvSub_of_mvLe hle]
    · rw [mvLe_iff_mvSub_eq_zero.mp hle, mvAdd_zero, mvInf_eq_mvSub_mvSub,
        mvLe_antisymm (mvInf_le_right b₁ a₂) (le_mvInf hle (mvLe_refl a₂))]
  · simp only [mvAdd_zero, zero_mvAdd, mvSub_self]
    exact mvLe_iff_mvSub_eq_zero.mp (mvLe_trans (mvSub_le_self a₁ b₂) (mvLe_mvAdd_left a₁ _))
  · simp only [mvAdd_zero, zero_mvAdd, mvSub_zero, zero_mvSub]

private lemma pairMV12_total (htot : ∀ x y : A, mvLe x y ∨ mvLe y x)
    (a₁ b₁ a₂ b₂ a₃ b₃ : A) (h2 : mvInf a₂ b₂ = mvZero) (h3 : mvInf a₃ b₃ = mvZero) :
    mvSub (mvAdd a₁ (mvSup a₂ a₃)) (mvAdd b₁ (mvInf b₂ b₃)) =
      mvSup (mvSub (mvAdd a₁ a₂) (mvAdd b₁ b₂)) (mvSub (mvAdd a₁ a₃) (mvAdd b₁ b₃)) ∧
    mvSub (mvAdd b₁ (mvInf b₂ b₃)) (mvAdd a₁ (mvSup a₂ a₃)) =
      mvInf (mvSub (mvAdd b₁ b₂) (mvAdd a₁ a₂)) (mvSub (mvAdd b₁ b₃) (mvAdd a₁ a₃)) := by
  let P (p₂ q₂ p₃ q₃ : A) : Prop :=
    mvSub (mvAdd a₁ (mvSup p₂ p₃)) (mvAdd b₁ (mvInf q₂ q₃)) =
      mvSup (mvSub (mvAdd a₁ p₂) (mvAdd b₁ q₂)) (mvSub (mvAdd a₁ p₃) (mvAdd b₁ q₃)) ∧
    mvSub (mvAdd b₁ (mvInf q₂ q₃)) (mvAdd a₁ (mvSup p₂ p₃)) =
      mvInf (mvSub (mvAdd b₁ q₂) (mvAdd a₁ p₂)) (mvSub (mvAdd b₁ q₃) (mvAdd a₁ p₃))
  have hle_case {p₂ q₂ p₃ q₃ : A} (hA : mvLe p₂ p₃) (hB : mvLe q₃ q₂) : P p₂ q₂ p₃ q₃ := by
    have hm1 := mvSub_mono (mvAdd_mono (mvLe_refl a₁) hA) (mvAdd_mono (mvLe_refl b₁) hB)
    have hm2 := mvSub_mono (mvAdd_mono (mvLe_refl b₁) hB) (mvAdd_mono (mvLe_refl a₁) hA)
    have hq := mvLe_antisymm (mvInf_le_right q₂ q₃) (le_mvInf hB (mvLe_refl q₃))
    have hm := mvLe_antisymm (mvInf_le_right _ _) (le_mvInf hm2 (mvLe_refl _))
    exact ⟨by rw [mvSup_eq_right_of_mvLe hA, hq, mvSup_eq_right_of_mvLe hm1],
      by rw [mvSup_eq_right_of_mvLe hA, hq, hm]⟩
  have hswap {p₂ q₂ p₃ q₃ : A} (h : P p₃ q₃ p₂ q₂) : P p₂ q₂ p₃ q₃ := by
    dsimp only [P] at h ⊢
    rwa [mvSup_comm p₃ p₂, mvInf_comm q₃ q₂, mvSup_comm (mvSub (mvAdd a₁ p₃) _),
      mvInf_comm (mvSub (mvAdd b₁ q₃) _)] at h
  rcases mvSplit_total htot h2 with rfl | rfl <;> rcases mvSplit_total htot h3 with rfl | rfl
  · rcases htot b₂ b₃ with hle | hle
    · exact hswap (hle_case (mvLe_refl mvZero) hle)
    · exact hle_case (mvLe_refl mvZero) hle
  · exact hle_case (zero_mvLe a₃) (zero_mvLe b₂)
  · exact hswap (hle_case (zero_mvLe a₂) (zero_mvLe b₃))
  · rcases htot a₂ a₃ with hle | hle
    · exact hle_case hle (mvLe_refl mvZero)
    · exact hswap (hle_case hle (mvLe_refl mvZero))

private lemma map_mvInf_eq_zero {Q : Type*} [MVAlgebra Q] (π : MVHom A Q)
    (p : MVStarOrthogonalPair A) : mvInf (π p.val.1) (π p.val.2) = mvZero := by
  rw [← π.map_mvInf, p.property, π.map_mvZero]

end Helpers

/-- Canonical `MVStarAlgebra` structure on `MVStarOrthogonalPair A` for any `MVAlgebra A`. -/
instance instMVStarAlgebra {A : Type*} [MVAlgebra A] :
    MVStarAlgebra (MVStarOrthogonalPair A) where
  msAdd p q := ⟨(mvSub (mvAdd p.val.1 q.val.1) (mvAdd p.val.2 q.val.2),
    mvSub (mvAdd p.val.2 q.val.2) (mvAdd p.val.1 q.val.1)), mvSub_mvInf_mvSub _ _⟩
  msNeg p := ⟨(p.val.2, p.val.1), by rw [mvInf_comm, p.property]⟩
  msZero := ⟨(mvZero, mvZero), mvInf_self mvZero⟩
  msOne := ⟨(mvOne, mvZero), mvLe_zero_iff.mp (mvInf_le_right mvOne mvZero)⟩
  msAdd_comm _ _ := Subtype.ext (Prod.ext (by simp only [mvAdd_comm]) (by simp only [mvAdd_comm]))
  msAdd_assoc_one p q r := by
    apply Subtype.ext; apply Prod.ext <;>
    exact mvAlgebra_eq_of_total fun Q _ htot π ↦ by
      have h := pairAssocOne_total htot (mvNeg (π p.val.2)) (π q.val.1) (π q.val.2)
        (mvNeg (π r.val.2)) (map_mvInf_eq_zero π q)
      simp only [π.map_mvSub, π.map_mvAdd, π.map_mvNeg, zero_mvAdd, mvAdd_zero, mvOne_mvAdd,
        mvSub_one, one_mvSub]
      first | exact h.1 | exact h.2
  msAdd_neg_self p := by apply Subtype.ext; apply Prod.ext <;> simp [mvAdd_comm p.val.2 p.val.1]
  msAdd_one_one _ := by apply Subtype.ext; apply Prod.ext <;> simp
  msAdd_zero p := Subtype.ext (Prod.ext
    (by simpa using mvSub_eq_self_of_mvInf_eq_zero p.property)
    (by simpa using mvSub_eq_self_of_mvInf_eq_zero (by rw [mvInf_comm, p.property])))
  msNeg_msAdd _ _ := rfl
  msNeg_msNeg _ := rfl
  msAdd_eq_pos_neg _ _ := by apply Subtype.ext; apply Prod.ext <;> simp
  pos_neg_add_add p q := by
    apply Subtype.ext; apply Prod.ext
    · exact mvAlgebra_eq_of_total fun Q _ htot π ↦ by
        simpa only [π.map_mvSub, π.map_mvAdd, π.map_mvNeg, π.map_mvZero, π.map_mvOne, zero_mvAdd,
          mvAdd_zero, mvOne_mvAdd, mvSub_one, one_mvSub, zero_mvSub, mvSub_zero, mvNeg_neg] using
          pairMV9_total htot (π p.val.1) (π p.val.2) (π q.val.1) (π q.val.2)
            (map_mvInf_eq_zero π p) (map_mvInf_eq_zero π q)
    · simp only [zero_mvAdd, mvAdd_zero, mvSub_zero, zero_mvSub, mvOne_mvAdd, mvSub_one, one_mvSub,
        mvNeg_neg]
      exact (mvLe_iff_mvSub_eq_zero.mp (mvLe_mvAdd_left p.val.1 q.val.1)).symm
  msSup_comm' p q := by
    apply Subtype.ext; apply Prod.ext <;>
    · simp only [zero_mvAdd, mvAdd_zero, mvSub_zero, zero_mvSub, mvOne_mvAdd, mvSub_one, one_mvSub,
        mvNeg_neg]
      first
      | rw [(pairSup_coord p.property q.property).1,
          (pairSup_coord q.property p.property).1, mvSup_comm]
      | rw [(pairSup_coord p.property q.property).2,
          (pairSup_coord q.property p.property).2, mvInf_comm]
  msSup_assoc' p q r := by
    apply Subtype.ext; apply Prod.ext <;>
    · simp only [zero_mvAdd, mvAdd_zero, mvSub_zero, zero_mvSub, mvOne_mvAdd, mvSub_one, one_mvSub,
        mvNeg_neg]
      rw [(pairSup_coord q.property r.property).1, (pairSup_coord q.property r.property).2,
        (pairSup_coord p.property q.property).1, (pairSup_coord p.property q.property).2]
      first
      | rw [(pairSup_coord p.property (mvInf_sup_inf_eq_zero q.property r.property)).1,
          (pairSup_coord (mvInf_sup_inf_eq_zero p.property q.property) r.property).1, mvSup_assoc']
      | rw [(pairSup_coord p.property (mvInf_sup_inf_eq_zero q.property r.property)).2,
          (pairSup_coord (mvInf_sup_inf_eq_zero p.property q.property) r.property).2, mvInf_assoc']
  msAdd_msSup' p q r := by
    apply Subtype.ext; apply Prod.ext <;>
    · simp only [zero_mvAdd, mvAdd_zero, mvSub_zero, zero_mvSub, mvOne_mvAdd, mvSub_one, one_mvSub,
        mvNeg_neg]
      rw [(pairSup_coord q.property r.property).1, (pairSup_coord q.property r.property).2]
      first
      | rw [(pairSup_coord (mvSub_mvInf_mvSub _ _) (mvSub_mvInf_mvSub _ _)).1]
      | rw [(pairSup_coord (mvSub_mvInf_mvSub _ _) (mvSub_mvInf_mvSub _ _)).2]
      exact mvAlgebra_eq_of_total fun Q _ htot π ↦ by
        have h := pairMV12_total htot (π p.val.1) (π p.val.2) (π q.val.1) (π q.val.2)
          (π r.val.1) (π r.val.2) (map_mvInf_eq_zero π q) (map_mvInf_eq_zero π r)
        simp only [π.map_mvSub, π.map_mvAdd, π.map_mvSup, π.map_mvInf]
        first | exact h.1 | exact h.2

variable {A : Type*} [MVAlgebra A]
open MVStarAlgebra in
section
@[simp] theorem fst_msZero : ((msZero : MVStarOrthogonalPair A).val.1) = mvZero := rfl

@[simp] theorem snd_msZero : ((msZero : MVStarOrthogonalPair A).val.2) = mvZero := rfl

@[simp] theorem fst_msOne : ((msOne : MVStarOrthogonalPair A).val.1) = mvOne := rfl

@[simp] theorem snd_msOne : ((msOne : MVStarOrthogonalPair A).val.2) = mvZero := rfl

@[simp, grind =] theorem fst_msNeg (p : MVStarOrthogonalPair A) : (msNeg p).val.1 = p.val.2 := rfl

@[simp, grind =] theorem snd_msNeg (p : MVStarOrthogonalPair A) : (msNeg p).val.2 = p.val.1 := rfl

@[simp, grind =] theorem fst_msAdd (p q : MVStarOrthogonalPair A) :
    (msAdd p q).val.1 = mvSub (mvAdd p.val.1 q.val.1) (mvAdd p.val.2 q.val.2) := rfl

@[simp, grind =] theorem snd_msAdd (p q : MVStarOrthogonalPair A) :
    (msAdd p q).val.2 = mvSub (mvAdd p.val.2 q.val.2) (mvAdd p.val.1 q.val.1) := rfl

@[simp, grind =] theorem fst_posPart (p : MVStarOrthogonalPair A) :
    (MVStarAlgebra.posPart p).val.1 = p.val.1 := by simp [MVStarAlgebra.posPart_def]

@[simp, grind =] theorem snd_posPart (p : MVStarOrthogonalPair A) :
    (MVStarAlgebra.posPart p).val.2 = mvZero := by simp [MVStarAlgebra.posPart_def]

@[simp, grind =] theorem fst_negPart (p : MVStarOrthogonalPair A) :
    (MVStarAlgebra.negPart p).val.1 = mvZero := by simp [MVStarAlgebra.negPart_def]

@[simp, grind =] theorem snd_negPart (p : MVStarOrthogonalPair A) :
    (MVStarAlgebra.negPart p).val.2 = p.val.2 := by simp [MVStarAlgebra.negPart_def]

private lemma msSup_pair_eq (p q : MVStarOrthogonalPair A) :
    (msSup p q).val = (mvSup p.val.1 q.val.1, mvInf p.val.2 q.val.2) := by
  apply Prod.ext <;>
  · simp only [msSup_def, fst_msAdd, snd_msAdd, fst_posPart, snd_posPart, fst_negPart, snd_negPart,
      fst_msNeg, snd_msNeg, zero_mvAdd, mvAdd_zero, mvSub_zero, zero_mvSub]
    first | exact (pairSup_coord p.property q.property).1 | exact
        (pairSup_coord p.property q.property).2

@[simp, grind =] theorem fst_msSup (p q : MVStarOrthogonalPair A) :
    (msSup p q).val.1 = mvSup p.val.1 q.val.1 := congrArg Prod.fst (msSup_pair_eq p q)

@[simp, grind =] theorem snd_msSup (p q : MVStarOrthogonalPair A) :
    (msSup p q).val.2 = mvInf p.val.2 q.val.2 := congrArg Prod.snd (msSup_pair_eq p q)

@[simp, grind =] theorem fst_msInf (p q : MVStarOrthogonalPair A) :
    (msInf p q).val.1 = mvInf p.val.1 q.val.1 := by
  rw [msInf_def, fst_msNeg, snd_msSup, snd_msNeg, snd_msNeg]

@[simp, grind =] theorem snd_msInf (p q : MVStarOrthogonalPair A) :
    (msInf p q).val.2 = mvSup p.val.2 q.val.2 := by
  rw [msInf_def, snd_msNeg, fst_msSup, fst_msNeg, fst_msNeg]

/-- Order characterization on orthogonal pairs: `(a₁, b₁) ≤ (a₂, b₂) ↔ a₁ ≤ a₂ ∧ b₂ ≤ b₁`. -/
@[simp, grind =] theorem msLe_iff {p q : MVStarOrthogonalPair A} :
    msLe p q ↔ mvLe p.val.1 q.val.1 ∧ mvLe q.val.2 p.val.2 := by
  rw [msLe_def, Subtype.ext_iff, Prod.ext_iff, fst_msSup, snd_msSup]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ mvLe_mvSup_left _ _, h2 ▸ mvInf_le_left _ _⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mvSup_eq_right_of_mvLe h1,
      mvLe_antisymm (mvInf_le_right _ _) (le_mvInf h2 (mvLe_refl _))⟩⟩
end

end MVStarOrthogonalPair

/-! ### Section 4: Positive-Cone MV-Algebra `MVStarPosCone B` and Order Calculus -/

/-- The positive cone `{x : B // posPart x = x}` of an MV*-algebra `B`. -/
abbrev MVStarPosCone (B : Type*) [MVStarAlgebra B] : Type _ :=
  {x : B // MVStarAlgebra.posPart x = x}

namespace MVStarPosCone
open MVStarAlgebra hiding posPart posPart_def posPart_zero posPart_add_negPart
  negPart negPart_def negPart_zero
variable {B : Type*} [MVStarAlgebra B]

private lemma pos_sub_raw (a b : MVStarPosCone B) :
    msAdd msOne (msNeg (msAdd (msAdd msOne (msNeg a.val)) b.val)) =
      MVStarAlgebra.posPart (msAdd a.val (msNeg b.val)) := by
  rw [msNeg_msAdd, msNeg_msAdd, msNeg_msNeg]
  have hnb : MVStarAlgebra.negPart (msNeg b.val) = msNeg b.val := by
      rw [← msNeg_posPart, b.property]
  rw [← negPart_neg_one, ← hnb, ← msAdd_assoc_negPart, negPart_neg_one, hnb,
    ← MVStarAlgebra.posPart_def]

private lemma pos_sup_raw (a b : MVStarPosCone B) :
    msAdd b.val (MVStarAlgebra.posPart (msAdd (msNeg b.val) a.val)) = msSup b.val a.val := by
  have ha : MVStarAlgebra.negPart a.val = msZero := by rw [← a.property, negPart_posPart]
  have hb : MVStarAlgebra.negPart b.val = msZero := by rw [← b.property, negPart_posPart]
  rw [msSup_def, a.property, b.property, ha, hb, msNeg_msZero, msAdd_zero,
    MVStarAlgebra.posPart_zero, msAdd_zero, msAdd_zero]

/-- Canonical Chang `MVAlgebra` structure on `MVStarPosCone B` with `mvAdd := msAdd`,
`mvNeg x := 1 ⊕ (-x)`, and `mvZero := 0`. -/
instance instMVAlgebra : MVAlgebra (MVStarPosCone B) where
  mvAdd x y := ⟨msAdd x.val y.val, posPart_add_of_pos x.property y.property⟩
  mvNeg x := ⟨msAdd msOne (msNeg x.val), posPart_msOne_msAdd (msNeg x.val)⟩
  mvZero := ⟨msZero, MVStarAlgebra.posPart_zero⟩
  mvAdd_assoc x y z := Subtype.ext <| by
    change msAdd (msAdd x.val y.val) z.val = msAdd x.val (msAdd y.val z.val)
    rw [← x.property, ← z.property, msAdd_assoc_posPart]
  mvAdd_comm x y := Subtype.ext (msAdd_comm x.val y.val)
  mvAdd_zero x := Subtype.ext (msAdd_zero x.val)
  mvNeg_neg x := Subtype.ext <| by
    change msAdd msOne (msNeg (msAdd msOne (msNeg x.val))) = x.val
    rw [msNeg_msAdd, msNeg_msNeg, ← MVStarAlgebra.posPart_def, x.property]
  mvAdd_neg_zero x := Subtype.ext <| by
    change msAdd x.val (msAdd msOne (msNeg msZero)) = msAdd msOne (msNeg msZero)
    rw [msNeg_msZero, msAdd_zero, ← x.property, posPart_msAdd_msOne]
  lukasiewicz x y := Subtype.ext <| by
    change msAdd (msAdd msOne (msNeg (msAdd (msAdd msOne (msNeg x.val)) y.val))) y.val =
      msAdd (msAdd msOne (msNeg (msAdd (msAdd msOne (msNeg y.val)) x.val))) x.val
    rw [pos_sub_raw x y, pos_sub_raw y x, msAdd_comm x.val (msNeg y.val),
      msAdd_comm y.val (msNeg x.val), msAdd_comm (MVStarAlgebra.posPart _) y.val,
      msAdd_comm (MVStarAlgebra.posPart _) x.val, pos_sup_raw x y, pos_sup_raw y x, msSup_comm]

@[simp] theorem coe_mvZero : ((mvZero : MVStarPosCone B) : B) = msZero := rfl

@[simp] theorem coe_mvOne : ((mvOne : MVStarPosCone B) : B) = msOne := by
  change msAdd msOne (msNeg msZero) = _; rw [msNeg_msZero, msAdd_zero]

@[simp, grind =] theorem coe_mvAdd (x y : MVStarPosCone B) :
    ((mvAdd x y : MVStarPosCone B) : B) = msAdd x.val y.val := rfl

@[simp, grind =] theorem coe_mvNeg (x : MVStarPosCone B) :
    ((mvNeg x : MVStarPosCone B) : B) = msAdd msOne (msNeg x.val) := rfl

@[simp, grind =] theorem coe_mvSub (x y : MVStarPosCone B) :
    ((mvSub x y : MVStarPosCone B) : B) = MVStarAlgebra.posPart (msAdd x.val (msNeg y.val)) := by
  rw [mvSub_def, mvMul_def, mvNeg_neg, coe_mvNeg, coe_mvAdd, coe_mvNeg]; exact pos_sub_raw x y

@[simp, grind =] theorem coe_mvSup (x y : MVStarPosCone B) :
    ((mvSup x y : MVStarPosCone B) : B) = msSup x.val y.val := by
  rw [mvSup_eq_mvAdd_mvSub, coe_mvAdd, coe_mvSub, msAdd_comm y.val]; exact pos_sup_raw y x

/-- Positive part packaged into `MVStarPosCone B`. -/
def ofPos (x : B) : MVStarPosCone B := ⟨MVStarAlgebra.posPart x, posPart_idem x⟩

@[simp, grind =] theorem coe_ofPos (x : B) : (ofPos x : B) = MVStarAlgebra.posPart x := rfl

/-- Disjointness of `x⁺` and `(-x)⁺` in `MVStarPosCone B`. -/
@[simp, grind =] theorem mvInf_ofPos_neg (x : B) : mvInf (ofPos x) (ofPos (msNeg x)) = mvZero := by
  have hsub : mvSub (ofPos x) (ofPos (msNeg x)) = ofPos x := Subtype.ext <| by
    rw [coe_mvSub, coe_ofPos, coe_ofPos, msNeg_posPart, msNeg_msNeg,
      MVStarAlgebra.posPart_add_negPart]
  have hinf : mvSub (ofPos x) (mvSub (ofPos x) (ofPos (msNeg x))) =
      mvInf (ofPos x) (ofPos (msNeg x)) := by rw [mvSub_def, mvNeg_mvSub, mvInf_eq_mvMul_mvImp]
  rw [← hinf, hsub, mvSub_self]

end MVStarPosCone

namespace MVStarAlgebra
variable {B : Type*} [MVStarAlgebra B]

/-- Forward map of the canonical orthogonal-pair decomposition `x ↦ (x⁺, (-x)⁺)`. -/
def toOrthogonalPair (x : B) : MVStarOrthogonalPair (MVStarPosCone B) :=
  ⟨(MVStarPosCone.ofPos x, MVStarPosCone.ofPos (msNeg x)), MVStarPosCone.mvInf_ofPos_neg x⟩

theorem toOrthogonalPair_def (x : B) : toOrthogonalPair x =
    ⟨(MVStarPosCone.ofPos x, MVStarPosCone.ofPos (msNeg x)), MVStarPosCone.mvInf_ofPos_neg x⟩ := rfl

/-- Inverse map of the canonical orthogonal-pair decomposition `(a, b) ↦ a ⊕ (-b)`. -/
def ofOrthogonalPair (p : MVStarOrthogonalPair (MVStarPosCone B)) : B :=
  msAdd p.val.1.val (msNeg p.val.2.val)

theorem ofOrthogonalPair_def (p : MVStarOrthogonalPair (MVStarPosCone B)) :
    ofOrthogonalPair p = msAdd p.val.1.val (msNeg p.val.2.val) := rfl

@[simp, grind =] theorem ofOrthogonalPair_toOrthogonalPair (x : B) :
    ofOrthogonalPair (toOrthogonalPair x) = x := by
  change msAdd (posPart x) (msNeg (posPart (msNeg x))) = x
  rw [msNeg_posPart, msNeg_msNeg, posPart_add_negPart]

@[simp, grind =] theorem toOrthogonalPair_ofOrthogonalPair
    (p : MVStarOrthogonalPair (MVStarPosCone B)) : toOrthogonalPair (ofOrthogonalPair p) = p := by
  have h1 : mvSub p.val.1 p.val.2 = p.val.1 := by
    have hd := mvSub_mvAdd_mvInf p.val.1 p.val.2; rwa [p.property, mvAdd_zero] at hd
  have h2 : mvSub p.val.2 p.val.1 = p.val.2 := by
    have hd := mvSub_mvAdd_mvInf p.val.2 p.val.1; rwa [mvInf_comm, p.property, mvAdd_zero] at hd
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · change posPart (msAdd p.val.1.val (msNeg p.val.2.val)) =
      p.val.1.val; rw [← MVStarPosCone.coe_mvSub, h1]
  · change posPart (msNeg (msAdd p.val.1.val (msNeg p.val.2.val))) = p.val.2.val
    rw [msNeg_msAdd, msNeg_msNeg, msAdd_comm, ← MVStarPosCone.coe_mvSub, h2]

/-- Injectivity of `toOrthogonalPair`. -/
theorem toOrthogonalPair_injective : Function.Injective (toOrthogonalPair (B := B)) :=
  Function.LeftInverse.injective ofOrthogonalPair_toOrthogonalPair

@[simp] theorem toOrthogonalPair_msZero : toOrthogonalPair (msZero : B) = msZero := by
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [toOrthogonalPair_def]

@[simp] theorem toOrthogonalPair_msOne : toOrthogonalPair (msOne : B) = msOne := by
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [toOrthogonalPair_def]

@[simp, grind =] theorem toOrthogonalPair_msNeg (x : B) :
    toOrthogonalPair (msNeg x) = msNeg (toOrthogonalPair x) := by
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [toOrthogonalPair_def]

@[simp, grind =] theorem toOrthogonalPair_msAdd (x y : B) :
    toOrthogonalPair (msAdd x y) = msAdd (toOrthogonalPair x) (toOrthogonalPair y) := by
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · change posPart (msAdd x y) = ((mvSub (mvAdd _ _) (mvAdd _ _) : MVStarPosCone B) : B)
    simp only [toOrthogonalPair_def, MVStarPosCone.coe_mvSub, MVStarPosCone.coe_mvAdd,
      MVStarPosCone.coe_ofPos, msNeg_msAdd, msNeg_posPart, msNeg_msNeg,
      ← msAdd_eq_posPart_add_negPart]
  · change posPart (msNeg (msAdd x y)) = ((mvSub (mvAdd _ _) (mvAdd _ _) : MVStarPosCone B) : B)
    simp only [toOrthogonalPair_def, MVStarPosCone.coe_mvSub, MVStarPosCone.coe_mvAdd,
      MVStarPosCone.coe_ofPos, msNeg_msAdd, msNeg_posPart, ← msAdd_eq_posPart_add_negPart]

@[simp, grind =] theorem toOrthogonalPair_posPart (x : B) :
    toOrthogonalPair (posPart x) = posPart (toOrthogonalPair x) := by
  rw [posPart_def, toOrthogonalPair_msAdd, toOrthogonalPair_msAdd, toOrthogonalPair_msNeg,
    toOrthogonalPair_msOne, ← posPart_def]

@[simp, grind =] theorem toOrthogonalPair_negPart (x : B) :
    toOrthogonalPair (negPart x) = negPart (toOrthogonalPair x) := by
  rw [negPart_def, toOrthogonalPair_msAdd, toOrthogonalPair_msAdd, toOrthogonalPair_msNeg,
    toOrthogonalPair_msOne, ← negPart_def]

@[simp, grind =] theorem toOrthogonalPair_msSup (x y : B) :
    toOrthogonalPair (msSup x y) = msSup (toOrthogonalPair x) (toOrthogonalPair y) := by
  simp [msSup_def]

@[simp, grind =] theorem toOrthogonalPair_msInf (x y : B) :
    toOrthogonalPair (msInf x y) = msInf (toOrthogonalPair x) (toOrthogonalPair y) := by
  simp [msInf_def]

/-- Order comparison via `toOrthogonalPair`. -/
theorem msLe_iff_toOrthogonalPair {x y : B} :
    msLe x y ↔ msLe (toOrthogonalPair x) (toOrthogonalPair y) := by
  rw [msLe_def, msLe_def, ← toOrthogonalPair_msSup]
  exact ⟨congrArg toOrthogonalPair, fun h ↦ toOrthogonalPair_injective h⟩

/-- Reflexivity of `msLe`: `x ≤ x`. -/
theorem msLe_refl (x : B) : msLe x x := by
  rw [msLe_iff_toOrthogonalPair, MVStarOrthogonalPair.msLe_iff]; exact ⟨mvLe_refl _, mvLe_refl _⟩

@[simp, grind =] theorem msSup_self (x : B) : msSup x x = x := msLe_refl x

@[simp, grind =] theorem msInf_self (x : B) : msInf x x = x := by
  rw [msInf_def, msSup_self, msNeg_msNeg]

/-- Antisymmetry of `msLe`: `x ≤ y → y ≤ x → x = y`. -/
theorem msLe_antisymm {x y : B} (hxy : msLe x y) (hyx : msLe y x) : x = y := by
  rw [msLe_def] at hxy hyx; rw [← hyx, msSup_comm, hxy]

/-- Transitivity of `msLe`: `x ≤ y → y ≤ z → x ≤ z`. -/
theorem msLe_trans {x y z : B} (hxy : msLe x y) (hyz : msLe y z) : msLe x z := by
  rw [msLe_def] at hxy hyz ⊢; rw [← hyz, msSup_assoc, hxy]

/-- Top bound: `x ≤ 1`. -/
@[simp] theorem msLe_one (x : B) : msLe x msOne := by
  rw [msLe_iff_toOrthogonalPair, toOrthogonalPair_msOne, MVStarOrthogonalPair.msLe_iff]
  exact ⟨mvLe_one _, zero_mvLe _⟩

/-- Bottom bound: `-1 ≤ x`. -/
@[simp] theorem neg_one_msLe (x : B) : msLe (msNeg msOne) x := by
  rw [msLe_iff_toOrthogonalPair, toOrthogonalPair_msNeg, toOrthogonalPair_msOne,
    MVStarOrthogonalPair.msLe_iff]; exact ⟨zero_mvLe _, mvLe_one _⟩

/-- Monotonicity of `msAdd` in both arguments. -/
theorem msAdd_mono {w x y z : B} (hwx : msLe w x) (hyz : msLe y z) :
    msLe (msAdd w y) (msAdd x z) := by
  have h1 : msLe (msAdd w y) (msAdd x y) := by
    rw [msLe_def, msAdd_comm w y, msAdd_comm x y, ← msAdd_msSup, (msLe_def w x).mp hwx]
  exact msLe_trans h1 (by rw [msLe_def, ← msAdd_msSup, (msLe_def y z).mp hyz])

/-- Negation reverses the natural MV*-order: `-x ≤ -y ↔ y ≤ x`. -/
@[simp, grind =] theorem msNeg_msLe_msNeg_iff {x y : B} :
    msLe (msNeg x) (msNeg y) ↔ msLe y x := by
  rw [msLe_iff_toOrthogonalPair (x := msNeg x), msLe_iff_toOrthogonalPair (x := y),
    toOrthogonalPair_msNeg, toOrthogonalPair_msNeg, MVStarOrthogonalPair.msLe_iff,
    MVStarOrthogonalPair.msLe_iff]; exact and_comm

/-- Difference characterization of the order: `x ≤ y ↔ 0 ≤ (-x) ⊕ y`. -/
theorem msLe_iff_zero_msLe_neg_add {x y : B} : msLe x y ↔ msLe msZero (msAdd (msNeg x) y) := by
  rw [msLe_iff_toOrthogonalPair (x := x), msLe_iff_toOrthogonalPair (x := msZero),
    toOrthogonalPair_msZero, toOrthogonalPair_msAdd, toOrthogonalPair_msNeg,
    MVStarOrthogonalPair.msLe_iff, MVStarOrthogonalPair.msLe_iff]
  set p := toOrthogonalPair x; set q := toOrthogonalPair y
  simp only [MVStarOrthogonalPair.fst_msZero, MVStarOrthogonalPair.snd_msZero, zero_mvLe,
    true_and, MVStarOrthogonalPair.snd_msAdd, MVStarOrthogonalPair.fst_msNeg,
    MVStarOrthogonalPair.snd_msNeg, mvLe_zero_iff, ← mvLe_iff_mvSub_eq_zero]
  refine ⟨fun ⟨ha, hb⟩ ↦ by rw [mvAdd_comm p.val.2 q.val.1]; exact mvAdd_mono ha hb,
    fun h ↦ ⟨?_, ?_⟩⟩
  · have h2 : mvLe (mvSub p.val.1 q.val.1) p.val.2 := by
      rw [mvSub_le_iff, mvAdd_comm q.val.1 p.val.2]
      exact mvLe_trans (mvLe_mvAdd_left p.val.1 q.val.2) h
    have h3 := le_mvInf (mvSub_le_self p.val.1 q.val.1) h2
    rwa [p.property, mvLe_zero_iff, ← mvLe_iff_mvSub_eq_zero] at h3
  · have h2 : mvLe (mvSub q.val.2 p.val.2) q.val.1 :=
      mvSub_le_iff.mpr (mvLe_trans (mvLe_mvAdd_right p.val.1 q.val.2) h)
    have h3 := le_mvInf h2 (mvSub_le_self q.val.2 p.val.2)
    rwa [q.property, mvLe_zero_iff, ← mvLe_iff_mvSub_eq_zero] at h3

/-- Positivity via positive part: `0 ≤ x ↔ x⁺ = x`. -/
theorem zero_msLe_iff_posPart_eq {x : B} : msLe msZero x ↔ posPart x = x := by
  rw [msLe_iff_toOrthogonalPair, toOrthogonalPair_msZero, MVStarOrthogonalPair.msLe_iff]
  simp only [MVStarOrthogonalPair.fst_msZero, MVStarOrthogonalPair.snd_msZero, zero_mvLe,
    true_and, mvLe_zero_iff]
  refine ⟨fun h ↦ toOrthogonalPair_injective (Subtype.ext (Prod.ext (by simp) (by simp [h]))),
    fun h ↦ ?_⟩
  have h' := congrArg (fun p : MVStarOrthogonalPair (MVStarPosCone B) ↦ p.val.2)
    (congrArg toOrthogonalPair h)
  rw [toOrthogonalPair_posPart, MVStarOrthogonalPair.snd_posPart] at h'; exact h'.symm

/-- Negativity via negative part: `x ≤ 0 ↔ x⁻ = x`. -/
theorem msLe_zero_iff_negPart_eq {x : B} : msLe x msZero ↔ negPart x = x := by
  rw [← msNeg_msLe_msNeg_iff, msNeg_msZero, zero_msLe_iff_posPart_eq]
  exact ⟨fun h ↦ by have h' := congrArg msNeg h; rwa [msNeg_posPart, msNeg_msNeg] at h',
    fun h ↦ by have h' := congrArg msNeg h; rwa [msNeg_negPart] at h'⟩

/-- Positivity via vanishing negative part: `0 ≤ x ↔ x⁻ = 0`. -/
theorem zero_msLe_iff_negPart_eq_zero {x : B} : msLe msZero x ↔ negPart x = msZero := by
  rw [zero_msLe_iff_posPart_eq]
  exact ⟨fun h ↦ by rw [← h, negPart_posPart],
    fun h ↦ by have hd := posPart_add_negPart x; rwa [h, msAdd_zero] at hd⟩

/-- The positive cone `{x | 0 ≤ x}` coincides with `Set.range posPart` (`B_{\ge 0} = B^+`). -/
theorem posSet_eq_range_posPart : {x : B | msLe msZero x} = Set.range posPart := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, zero_msLe_iff_posPart_eq]
  exact ⟨fun h ↦ ⟨x, h⟩, fun ⟨_, hy⟩ ↦ by rw [← hy, posPart_idem]⟩

/-- The negative cone `{x | x ≤ 0}` coincides with `Set.range negPart` (`B_{\le 0} = B^-`). -/
theorem negSet_eq_range_negPart : {x : B | msLe x msZero} = Set.range negPart := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, msLe_zero_iff_negPart_eq]
  exact ⟨fun h ↦ ⟨x, h⟩, fun ⟨_, hy⟩ ↦ by rw [← hy, negPart_idem]⟩
end MVStarAlgebra

/-! ### Section 5: Morphisms, Isomorphisms, Subalgebras, and Products -/

/-- Bundled MV*-algebra homomorphism `f : B → C` preserving `0`, `1`, `-`, and `⊕`. -/
structure MVStarHom (B C : Type*) [MVStarAlgebra B] [MVStarAlgebra C] where
  /-- Underlying function of an MV*-homomorphism. -/
  toFun : B → C
  /-- Preservation of `msZero`. -/
  map_msZero' : toFun MVStarAlgebra.msZero = MVStarAlgebra.msZero
  /-- Preservation of `msOne`. -/
  map_msOne' : toFun MVStarAlgebra.msOne = MVStarAlgebra.msOne
  /-- Preservation of `msNeg`. -/
  map_msNeg' (x : B) : toFun (MVStarAlgebra.msNeg x) = MVStarAlgebra.msNeg (toFun x)
  /-- Preservation of `msAdd`. -/
  map_msAdd' (x y : B) :
    toFun (MVStarAlgebra.msAdd x y) = MVStarAlgebra.msAdd (toFun x) (toFun y)

namespace MVStarHom
open MVStarAlgebra hiding posPart posPart_def negPart negPart_def
variable {B C D E : Type*} [MVStarAlgebra B] [MVStarAlgebra C] [MVStarAlgebra D] [MVStarAlgebra E]

/-- Function coercion for bundled MV*-homomorphisms. -/
instance instFunLike : FunLike (MVStarHom B C) B C :=
  ⟨MVStarHom.toFun, fun | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl⟩

@[simp] theorem toFun_eq_coe (f : MVStarHom B C) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : B → C) (h0 h1 hn ha) : ⇑(⟨f, h0, h1, hn, ha⟩ : MVStarHom B C) = f := rfl

/-- Two MV*-homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : MVStarHom B C} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_msZero (f : MVStarHom B C) : f msZero = msZero := f.map_msZero'

@[simp, grind =] theorem map_msOne (f : MVStarHom B C) : f msOne = msOne := f.map_msOne'

@[simp, grind =] theorem map_msNeg (f : MVStarHom B C) (x : B) :
    f (msNeg x) = msNeg (f x) := f.map_msNeg' x

@[simp, grind =] theorem map_msAdd (f : MVStarHom B C) (x y : B) :
    f (msAdd x y) = msAdd (f x) (f y) := f.map_msAdd' x y

@[simp, grind =] theorem map_posPart (f : MVStarHom B C) (x : B) :
    f (MVStarAlgebra.posPart x) = MVStarAlgebra.posPart (f x) := by simp [MVStarAlgebra.posPart_def]

@[simp, grind =] theorem map_negPart (f : MVStarHom B C) (x : B) :
    f (MVStarAlgebra.negPart x) = MVStarAlgebra.negPart (f x) := by simp [MVStarAlgebra.negPart_def]

@[simp, grind =] theorem map_msSup (f : MVStarHom B C) (x y : B) :
    f (msSup x y) = msSup (f x) (f y) := by simp [msSup_def]

@[simp, grind =] theorem map_msInf (f : MVStarHom B C) (x y : B) :
    f (msInf x y) = msInf (f x) (f y) := by simp [msInf_def]

/-- Every MV*-homomorphism is monotone with respect to `MVStarAlgebra.msLe`. -/
theorem map_msLe (f : MVStarHom B C) {x y : B} (h : msLe x y) : msLe (f x) (f y) := by
  rw [msLe_def] at h ⊢; rw [← map_msSup, h]

variable (B) in
/-- Identity MV*-homomorphism on `B`. -/
protected def id : MVStarHom B B := ⟨_root_.id, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `MVStarHom B B` is inhabited by `MVStarHom.id B`. -/
instance instInhabited : Inhabited (MVStarHom B B) := ⟨MVStarHom.id B⟩

@[simp, grind =] theorem coe_id : ⇑(MVStarHom.id B) = _root_.id := rfl

@[simp, grind =] theorem id_apply (x : B) : MVStarHom.id B x = x := rfl

/-- Composition of MV*-homomorphisms. -/
def comp (g : MVStarHom C D) (f : MVStarHom B C) : MVStarHom B D :=
  ⟨fun x ↦ g (f x), by simp, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem coe_comp (g : MVStarHom C D) (f : MVStarHom B C) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : MVStarHom C D) (f : MVStarHom B C) (x : B) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_assoc (h : MVStarHom D E) (g : MVStarHom C D) (f : MVStarHom B C) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem comp_id (f : MVStarHom B C) : f.comp (MVStarHom.id B) = f := rfl

@[simp, grind =] theorem id_comp (f : MVStarHom B C) : (MVStarHom.id C).comp f = f := rfl
end MVStarHom

/-- Bundled MV*-algebra isomorphism `B ≃ C` preserving `0`, `1`, `-`, and `⊕`. -/
structure MVStarEquiv (B C : Type*) [MVStarAlgebra B] [MVStarAlgebra C] extends B ≃ C where
  /-- Preservation of `msZero`. -/
  map_msZero' : toFun MVStarAlgebra.msZero = MVStarAlgebra.msZero
  /-- Preservation of `msOne`. -/
  map_msOne' : toFun MVStarAlgebra.msOne = MVStarAlgebra.msOne
  /-- Preservation of `msNeg`. -/
  map_msNeg' (x : B) : toFun (MVStarAlgebra.msNeg x) = MVStarAlgebra.msNeg (toFun x)
  /-- Preservation of `msAdd`. -/
  map_msAdd' (x y : B) :
    toFun (MVStarAlgebra.msAdd x y) = MVStarAlgebra.msAdd (toFun x) (toFun y)

namespace MVStarEquiv
open MVStarAlgebra hiding posPart negPart
variable {B C D : Type*} [MVStarAlgebra B] [MVStarAlgebra C] [MVStarAlgebra D]

/-- `EquivLike` instance for bundled MV*-isomorphisms. -/
instance instEquivLike : EquivLike (MVStarEquiv B C) B C where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk _ _ _ _ _ => cases e₂ with | mk _ _ _ _ _ =>
    congr; exact Equiv.coe_fn_injective h₁

@[simp] theorem coe_toEquiv (e : MVStarEquiv B C) : ⇑e.toEquiv = e := rfl

/-- Two MV*-isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : MVStarEquiv B C} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `MVStarHom` of an `MVStarEquiv`. -/
def toMVStarHom (e : MVStarEquiv B C) : MVStarHom B C :=
  ⟨e.toFun, e.map_msZero', e.map_msOne', e.map_msNeg', e.map_msAdd'⟩

@[simp, grind =] theorem coe_toMVStarHom (e : MVStarEquiv B C) : ⇑e.toMVStarHom = e := rfl

@[simp, grind =] theorem map_msZero (e : MVStarEquiv B C) : e msZero = msZero := e.map_msZero'

@[simp, grind =] theorem map_msOne (e : MVStarEquiv B C) : e msOne = msOne := e.map_msOne'

@[simp, grind =] theorem map_msNeg (e : MVStarEquiv B C) (x : B) :
    e (msNeg x) = msNeg (e x) := e.map_msNeg' x

@[simp, grind =] theorem map_msAdd (e : MVStarEquiv B C) (x y : B) :
    e (msAdd x y) = msAdd (e x) (e y) := e.map_msAdd' x y

@[simp, grind =] theorem map_posPart (e : MVStarEquiv B C) (x : B) :
    e (MVStarAlgebra.posPart x) = MVStarAlgebra.posPart (e x) := e.toMVStarHom.map_posPart x

@[simp, grind =] theorem map_negPart (e : MVStarEquiv B C) (x : B) :
    e (MVStarAlgebra.negPart x) = MVStarAlgebra.negPart (e x) := e.toMVStarHom.map_negPart x

@[simp, grind =] theorem map_msSup (e : MVStarEquiv B C) (x y : B) :
    e (msSup x y) = msSup (e x) (e y) := e.toMVStarHom.map_msSup x y

@[simp, grind =] theorem map_msInf (e : MVStarEquiv B C) (x y : B) :
    e (msInf x y) = msInf (e x) (e y) := e.toMVStarHom.map_msInf x y

variable (B) in
/-- Reflexive MV*-isomorphism. -/
protected def refl : MVStarEquiv B B := ⟨Equiv.refl B, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : B) : MVStarEquiv.refl B x = x := rfl

/-- Inverse of an MV*-isomorphism. -/
def symm (e : MVStarEquiv B C) : MVStarEquiv C B where
  toEquiv := e.toEquiv.symm
  map_msZero' := e.toEquiv.injective ((e.right_inv _).trans e.map_msZero'.symm)
  map_msOne' := e.toEquiv.injective ((e.right_inv _).trans e.map_msOne'.symm)
  map_msNeg' y := e.toEquiv.injective <|
    ((e.right_inv _).trans (congrArg msNeg (e.right_inv y).symm)).trans (e.map_msNeg' _).symm
  map_msAdd' y₁ y₂ := e.toEquiv.injective <|
    ((e.right_inv _).trans (congrArg₂ msAdd (e.right_inv y₁).symm (e.right_inv y₂).symm)).trans
      (e.map_msAdd' _ _).symm

@[simp, grind =] theorem symm_symm (e : MVStarEquiv B C) : e.symm.symm = e := rfl

@[simp, grind =] theorem apply_symm_apply (e : MVStarEquiv B C) (y : C) :
    e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem symm_apply_apply (e : MVStarEquiv B C) (x : B) :
    e.symm (e x) = x := e.left_inv x

/-- Composition (transitivity) of MV*-isomorphisms. -/
def trans (e₁ : MVStarEquiv B C) (e₂ : MVStarEquiv C D) : MVStarEquiv B D where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_msZero' := by simp [e₁.map_msZero, e₂.map_msZero]
  map_msOne' := by simp [e₁.map_msOne, e₂.map_msOne]
  map_msNeg' x := by simp [e₁.map_msNeg, e₂.map_msNeg]
  map_msAdd' x y := by simp [e₁.map_msAdd, e₂.map_msAdd]

@[simp, grind =] theorem trans_apply (e₁ : MVStarEquiv B C) (e₂ : MVStarEquiv C D) (x : B) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct an `MVStarEquiv` from a bijective `MVStarHom`. -/
noncomputable def ofBijective (f : MVStarHom B C) (hf : Function.Bijective f) : MVStarEquiv B C :=
  ⟨Equiv.ofBijective f hf, f.map_msZero, f.map_msOne, f.map_msNeg, f.map_msAdd⟩

@[simp, grind =] theorem ofBijective_apply (f : MVStarHom B C) (hf : Function.Bijective f)
    (x : B) : ofBijective f hf x = f x := rfl
end MVStarEquiv

section MapOrthogonalPair
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]

/-- Functorial action of an `MVHom` on orthogonal pairs, yielding an `MVStarHom`. -/
def MVHom.mapOrthogonalPair (f : MVHom A B) :
    MVStarHom (MVStarOrthogonalPair A) (MVStarOrthogonalPair B) where
  toFun p := ⟨(f p.val.1, f p.val.2), by rw [← f.map_mvInf, p.property, f.map_mvZero]⟩
  map_msZero' := by ext <;> simp
  map_msOne' := by ext <;> simp
  map_msNeg' _ := by ext <;> rfl
  map_msAdd' _ _ := by ext <;> simp

@[simp, grind =] theorem MVHom.fst_mapOrthogonalPair (f : MVHom A B) (p : MVStarOrthogonalPair A) :
    (f.mapOrthogonalPair p).val.1 = f p.val.1 := rfl

@[simp, grind =] theorem MVHom.snd_mapOrthogonalPair (f : MVHom A B) (p : MVStarOrthogonalPair A) :
    (f.mapOrthogonalPair p).val.2 = f p.val.2 := rfl

theorem MVHom.mapOrthogonalPair_def (f : MVHom A B) (p : MVStarOrthogonalPair A) :
    f.mapOrthogonalPair p =
        ⟨(f p.val.1, f p.val.2), by rw [← f.map_mvInf, p.property, f.map_mvZero]⟩ := rfl

@[simp, grind =] theorem MVHom.mapOrthogonalPair_comp (g : MVHom B C) (f : MVHom A B) :
    (g.comp f).mapOrthogonalPair = g.mapOrthogonalPair.comp f.mapOrthogonalPair := by ext p <;> rfl

/-- `MVHom.mapOrthogonalPair` preserves injectivity. -/
theorem MVHom.mapOrthogonalPair_injective {f : MVHom A B} (hf : Function.Injective f) :
    Function.Injective f.mapOrthogonalPair :=
  fun _ _ h ↦ Subtype.ext (Prod.ext (hf (congrArg (fun r : MVStarOrthogonalPair B ↦ r.val.1) h))
    (hf (congrArg (fun r : MVStarOrthogonalPair B ↦ r.val.2) h)))
end MapOrthogonalPair

@[simp, grind =] theorem MVHom.mapOrthogonalPair_id (A : Type*) [MVAlgebra A] :
    (MVHom.id A).mapOrthogonalPair = MVStarHom.id (MVStarOrthogonalPair A) := by ext p <;> rfl

/-- Canonical isomorphism `B ≃* MVStarOrthogonalPair (MVStarPosCone B)` for any MV*-algebra `B`. -/
def MVStarAlgebra.equivOrthogonalPairPosCone (B : Type*) [MVStarAlgebra B] :
    MVStarEquiv B (MVStarOrthogonalPair (MVStarPosCone B)) :=
  ⟨⟨toOrthogonalPair, ofOrthogonalPair, ofOrthogonalPair_toOrthogonalPair,
      toOrthogonalPair_ofOrthogonalPair⟩,
    toOrthogonalPair_msZero, toOrthogonalPair_msOne, toOrthogonalPair_msNeg, toOrthogonalPair_msAdd⟩

@[simp, grind =] theorem MVStarAlgebra.equivOrthogonalPairPosCone_apply {B : Type*}
    [MVStarAlgebra B] (x : B) : equivOrthogonalPairPosCone B x = toOrthogonalPair x := rfl

@[simp, grind =] theorem MVStarAlgebra.equivOrthogonalPairPosCone_symm_apply {B : Type*}
    [MVStarAlgebra B] (p : MVStarOrthogonalPair (MVStarPosCone B)) :
    (equivOrthogonalPairPosCone B).symm p = ofOrthogonalPair p := rfl

/-- A subalgebra of an MV*-algebra `B`: a subset closed under `0`, `1`, `-`, and `⊕`. -/
structure MVStarSubalgebra (B : Type*) [MVStarAlgebra B] where
  /-- Underlying subset of `B`. -/
  carrier : Set B
  /-- Containment of `0`. -/
  msZero_mem' : MVStarAlgebra.msZero ∈ carrier
  /-- Containment of `1`. -/
  msOne_mem' : MVStarAlgebra.msOne ∈ carrier
  /-- Closure under `msNeg`. -/
  msNeg_mem' {x : B} : x ∈ carrier → MVStarAlgebra.msNeg x ∈ carrier
  /-- Closure under `msAdd`. -/
  msAdd_mem' {x y : B} : x ∈ carrier → y ∈ carrier → MVStarAlgebra.msAdd x y ∈ carrier

namespace MVStarSubalgebra
open MVStarAlgebra hiding posPart negPart
variable {B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C]

/-- `SetLike` instance for `MVStarSubalgebra B`. -/
instance instSetLike : SetLike (MVStarSubalgebra B) B where
  coe S := S.carrier; coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Two MV*-subalgebras are equal iff they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : MVStarSubalgebra B} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

theorem msZero_mem (S : MVStarSubalgebra B) : msZero ∈ S := S.msZero_mem'

theorem msOne_mem (S : MVStarSubalgebra B) : msOne ∈ S := S.msOne_mem'

theorem msNeg_mem (S : MVStarSubalgebra B) {x : B} (hx : x ∈ S) : msNeg x ∈ S := S.msNeg_mem' hx

theorem msAdd_mem (S : MVStarSubalgebra B) {x y : B} (hx : x ∈ S) (hy : y ∈ S) :
    msAdd x y ∈ S := S.msAdd_mem' hx hy

/-- Closure of an MV*-subalgebra under `posPart`. -/
theorem posPart_mem (S : MVStarSubalgebra B) {x : B} (hx : x ∈ S) : MVStarAlgebra.posPart x ∈ S :=
  S.msAdd_mem S.msOne_mem (S.msAdd_mem (S.msNeg_mem S.msOne_mem) hx)

/-- Closure of an MV*-subalgebra under `negPart`. -/
theorem negPart_mem (S : MVStarSubalgebra B) {x : B} (hx : x ∈ S) : MVStarAlgebra.negPart x ∈ S :=
  S.msAdd_mem (S.msNeg_mem S.msOne_mem) (S.msAdd_mem S.msOne_mem hx)

/-- Induced `MVStarAlgebra` instance on the subtype `S` of an `MVStarSubalgebra B`. -/
instance instMVStarAlgebraSubtype (S : MVStarSubalgebra B) : MVStarAlgebra S :=
  ofInjective Subtype.val Subtype.val_injective
    (fun x y ↦ ⟨msAdd x.val y.val, S.msAdd_mem x.property y.property⟩)
        (fun x ↦ ⟨msNeg x.val, S.msNeg_mem x.property⟩)
    ⟨msZero, S.msZero_mem⟩ ⟨msOne, S.msOne_mem⟩ rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical inclusion homomorphism `S → B` of an MV*-subalgebra. -/
def subtypeHom (S : MVStarSubalgebra B) : MVStarHom S B :=
  ⟨Subtype.val, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem coe_subtypeHom (S : MVStarSubalgebra B) :
    ⇑S.subtypeHom = Subtype.val := rfl

/-- Image subalgebra `range f` of an MV*-homomorphism `f : B → C`. -/
def range (f : MVStarHom B C) : MVStarSubalgebra C where
  carrier := Set.range f
  msZero_mem' := ⟨msZero, f.map_msZero⟩; msOne_mem' := ⟨msOne, f.map_msOne⟩
  msNeg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨msNeg x, f.map_msNeg x⟩
  msAdd_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨msAdd x y, f.map_msAdd x y⟩

@[simp, grind =] theorem mem_range (f : MVStarHom B C) (y : C) :
    y ∈ range f ↔ ∃ x : B, f x = y := Iff.rfl
end MVStarSubalgebra

section Products
open MVStarAlgebra

/-- Coordinatewise `MVStarAlgebra` instance on binary products `B × C`. -/
instance Prod.instMVStarAlgebra {B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C] :
    MVStarAlgebra (B × C) where
  msAdd p q := (msAdd p.1 q.1, msAdd p.2 q.2); msNeg p := (msNeg p.1, msNeg p.2)
  msZero := (msZero, msZero); msOne := (msOne, msOne)
  msAdd_comm _ _ := Prod.ext (msAdd_comm _ _) (msAdd_comm _ _)
  msAdd_assoc_one _ _ _ := Prod.ext (msAdd_assoc_one _ _ _) (msAdd_assoc_one _ _ _)
  msAdd_neg_self _ := Prod.ext (msAdd_neg_self _) (msAdd_neg_self _)
  msAdd_one_one _ := Prod.ext (msAdd_one_one _) (msAdd_one_one _)
  msAdd_zero _ := Prod.ext (msAdd_zero _) (msAdd_zero _)
  msNeg_msAdd _ _ := Prod.ext (msNeg_msAdd _ _) (msNeg_msAdd _ _)
  msNeg_msNeg _ := Prod.ext (msNeg_msNeg _) (msNeg_msNeg _)
  msAdd_eq_pos_neg _ _ := Prod.ext (msAdd_eq_pos_neg _ _) (msAdd_eq_pos_neg _ _)
  pos_neg_add_add _ _ := Prod.ext (pos_neg_add_add _ _) (pos_neg_add_add _ _)
  msSup_comm' _ _ := Prod.ext (msSup_comm' _ _) (msSup_comm' _ _)
  msSup_assoc' _ _ _ := Prod.ext (msSup_assoc' _ _ _) (msSup_assoc' _ _ _)
  msAdd_msSup' _ _ _ := Prod.ext (msAdd_msSup' _ _ _) (msAdd_msSup' _ _ _)

/-- Coordinatewise `MVStarAlgebra` instance on dependent products `∀ i, B i`. -/
instance Pi.instMVStarAlgebra {ι : Type*} {B : ι → Type*} [∀ i, MVStarAlgebra (B i)] :
    MVStarAlgebra (∀ i, B i) where
  msAdd f g i := msAdd (f i) (g i); msNeg f i := msNeg (f i)
  msZero _ := msZero; msOne _ := msOne
  msAdd_comm _ _ := funext fun _ ↦ msAdd_comm _ _
  msAdd_assoc_one _ _ _ := funext fun _ ↦ msAdd_assoc_one _ _ _
  msAdd_neg_self _ := funext fun _ ↦ msAdd_neg_self _
  msAdd_one_one _ := funext fun _ ↦ msAdd_one_one _
  msAdd_zero _ := funext fun _ ↦ msAdd_zero _
  msNeg_msAdd _ _ := funext fun _ ↦ msNeg_msAdd _ _
  msNeg_msNeg _ := funext fun _ ↦ msNeg_msNeg _
  msAdd_eq_pos_neg _ _ := funext fun _ ↦ msAdd_eq_pos_neg _ _
  pos_neg_add_add _ _ := funext fun _ ↦ pos_neg_add_add _ _
  msSup_comm' _ _ := funext fun _ ↦ msSup_comm' _ _
  msSup_assoc' _ _ _ := funext fun _ ↦ msSup_assoc' _ _ _
  msAdd_msSup' _ _ _ := funext fun _ ↦ msAdd_msSup' _ _ _

/-- Universe-lifted `MVStarAlgebra` instance on `ULift B`. -/
instance ULift.instMVStarAlgebra {B : Type*} [MVStarAlgebra B] : MVStarAlgebra (ULift B) :=
  ofInjective ULift.down ULift.down_injective
    (fun x y ↦ ULift.up (msAdd x.down y.down)) (fun x ↦ ULift.up (msNeg x.down))
    (ULift.up msZero) (ULift.up msOne) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)

end Products

/-! ### Section 6: Symmetric Interval Model `Set.Icc (-u) u` and `StandardMVStar` -/

section SymmetricInterval
variable {G : Type*} [AddCommGroup G] [Lattice G]

private lemma lgroup_inf_eq_zero_of_le {a b c : G} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hcb : c ≤ a) (hab : a ⊓ b = 0) : c ⊓ b = 0 :=
  le_antisymm ((inf_le_inf_right b hcb).trans_eq hab) (le_inf hc hb)
variable [IsOrderedAddMonoid G]
private lemma lgroup_pos_sub_neg (g : G) : (g ⊔ 0) - ((-g) ⊔ 0) = g := by
  rw [sub_eq_add_neg, neg_sup, neg_neg, neg_zero, add_comm, inf_add_sup, add_zero]

private lemma lgroup_pos_inf_neg (g : G) : (g ⊔ 0) ⊓ ((-g) ⊔ 0) = 0 := by
  have h : (g ⊔ 0) - ((g ⊔ 0) ⊓ ((-g) ⊔ 0)) = g ⊔ 0 := by
    rw [sub_inf, sub_self, lgroup_pos_sub_neg, sup_comm]
  simpa using congrArg ((g ⊔ 0) - ·) h

private lemma lgroup_inf_add_eq_zero {c x y : G} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcx : c ⊓ x = 0) (hcy : c ⊓ y = 0) : c ⊓ (x + y) = 0 := by
  refine le_antisymm ?_ (le_inf hc (add_nonneg hx hy))
  calc c ⊓ (x + y) = (x + y) ⊓ c := inf_comm _ _
    _ ≤ (x ⊓ c) + (y ⊓ c) := inf_add_le_add_inf hx hy hc
    _ = 0 := by rw [inf_comm x c, inf_comm y c, hcx, hcy, add_zero]

private lemma lgroup_symm_add_identity {u : G} [Fact (0 ≤ u)] {a₁ b₁ a₂ b₂ : G}
    (ha₁ : a₁ ∈ Set.Icc (0 : G) u) (hb₁ : b₁ ∈ Set.Icc (0 : G) u)
    (ha₂ : a₂ ∈ Set.Icc (0 : G) u) (hb₂ : b₂ ∈ Set.Icc (0 : G) u)
    (h1 : a₁ ⊓ b₁ = 0) (h2 : a₂ ⊓ b₂ = 0) :
    (-u) ⊔ (u ⊓ ((a₁ - b₁) + (a₂ - b₂))) = ((a₁ + a₂) ⊓ u) - ((b₁ + b₂) ⊓ u) := by
  let A := a₁ + a₂; let B := b₁ + b₂; let c := (A - u) ⊔ 0; let d := (B - u) ⊔ 0
  let r := (A ⊓ u) - (B ⊓ u); have hu : 0 ≤ u := Fact.out
  have hpart (x : G) : (x ⊓ u) + ((x - u) ⊔ 0) = x := by
    rw [show (x - u) ⊔ 0 = (x ⊔ u) - u by rw [sup_sub, sub_self], ← add_sub_assoc, inf_add_sup,
      add_sub_cancel_right]
  have hle_left {x y : G} (hx : 0 ≤ x) (hy : y ≤ u) : (x + y - u) ⊔ 0 ≤ x :=
    sup_le (sub_le_iff_le_add.mpr (add_le_add le_rfl hy)) hx
  have hle_right {x y : G} (hx : x ≤ u) (hy : 0 ≤ y) : (x + y - u) ⊔ 0 ≤ y := by
    rw [add_comm x y]; exact hle_left hy hx
  have hAu0 : 0 ≤ A ⊓ u := le_inf (add_nonneg ha₁.1 ha₂.1) hu
  have hBu0 : 0 ≤ B ⊓ u := le_inf (add_nonneg hb₁.1 hb₂.1) hu
  have hcB : c ⊓ B = 0 := lgroup_inf_add_eq_zero le_sup_right hb₁.1 hb₂.1
    (lgroup_inf_eq_zero_of_le le_sup_right hb₁.1 (hle_left ha₁.1 ha₂.2) h1)
    (lgroup_inf_eq_zero_of_le le_sup_right hb₂.1 (hle_right ha₁.2 ha₂.1) h2)
  have hdA : d ⊓ A = 0 := lgroup_inf_add_eq_zero le_sup_right ha₁.1 ha₂.1
    (lgroup_inf_eq_zero_of_le le_sup_right ha₁.1 (hle_left hb₁.1 hb₂.2) (by rw [inf_comm, h1]))
    (lgroup_inf_eq_zero_of_le le_sup_right ha₂.1 (hle_right hb₁.2 hb₂.1) (by rw [inf_comm, h2]))
  have hcd : c ⊓ d = 0 := by
    have h' := lgroup_inf_eq_zero_of_le le_sup_right le_sup_right
      ((hle_left hb₁.1 hb₂.2).trans (le_add_of_nonneg_right hb₂.1)) (by rw [inf_comm, hcB])
    rwa [inf_comm] at h'
  have hdisj {X Y : G} (hXY : ((X - u) ⊔ 0) ⊓ Y = 0) (hYu : 0 ≤ Y ⊓ u) :
      ((X - u) ⊔ 0) ⊓ ((u - (X ⊓ u)) + (Y ⊓ u)) = 0 := by
    refine lgroup_inf_add_eq_zero le_sup_right (sub_nonneg.mpr inf_le_right) hYu ?_ ?_
    · rw [sub_inf, sub_self, show u - X = -(X - u) by abel]; exact lgroup_pos_inf_neg (X - u)
    · have h' := lgroup_inf_eq_zero_of_le hYu le_sup_right inf_le_left (by rw [inf_comm, hXY])
      rwa [inf_comm] at h'
  have hcu_r : c ⊓ (u - r) = 0 := by
    rw [show u - r = (u - (A ⊓ u)) + (B ⊓ u) by dsimp only [r]; abel]; exact hdisj hcB hBu0
  have hdu_r : d ⊓ (u + r) = 0 := by
    rw [show u + r = (u - (B ⊓ u)) + (A ⊓ u) by dsimp only [r]; abel]; exact hdisj hdA hAu0
  have hcurd : c ⊓ ((u - r) + d) = 0 := lgroup_inf_add_eq_zero le_sup_right
    (sub_nonneg.mpr ((sub_le_self _ hBu0).trans inf_le_right)) le_sup_right hcu_r hcd
  have hAB : (a₁ - b₁) + (a₂ - b₂) = (r - d) + c := by
    have h1' : (a₁ - b₁) + (a₂ - b₂) = A - B := by dsimp only [A, B]; abel
    rw [h1', ← hpart A, ← hpart B]; dsimp only [r, c, d]; abel
  rw [hAB, show u ⊓ ((r - d) + c) = r - d by
    conv_lhs => rw [show u = (r - d) + ((u - r) + d) by abel]
    rw [← add_inf, inf_comm ((u - r) + d) c, hcurd, add_zero]]
  rw [show (-u) ⊔ (r - d) = r - (d ⊓ (u + r)) by rw [sub_inf, sup_comm]; congr 1; abel,
    hdu_r, sub_zero]

private lemma symmIcc_pair_inf {u : G} [Fact (0 ≤ u)]
    (p : MVStarOrthogonalPair (Set.Icc (0 : G) u)) : (p.val.1 : G) ⊓ (p.val.2 : G) = 0 := by
  have := congrArg Subtype.val p.property; rwa [coe_mvInf_icc, coe_mvZero_icc] at this

private lemma symmIcc_to_pair_inv {u : G} [Fact (0 ≤ u)]
    (p : MVStarOrthogonalPair (Set.Icc (0 : G) u)) :
    (((p.val.1 : G) - (p.val.2 : G)) ⊔ 0 = (p.val.1 : G)) ∧
      ((-((p.val.1 : G) - (p.val.2 : G))) ⊔ 0 = (p.val.2 : G)) := by
  have hp := symmIcc_pair_inf p
  have hsub (x y : G) (h : x ⊓ y = 0) : (x - y) ⊔ 0 = x := by
    have hx : x - (x ⊓ y) = (x - y) ⊔ 0 := by rw [sub_inf, sub_self, sup_comm]
    rw [← hx, h, sub_zero]
  exact ⟨hsub _ _ hp, by rw [neg_sub]; exact hsub _ _ (by rw [inf_comm, hp])⟩

private lemma symmIcc_add_compat {u : G} [Fact (0 ≤ u)]
    (p q : MVStarOrthogonalPair (Set.Icc (0 : G) u)) :
    ((MVStarAlgebra.msAdd p q).val.1 : G) - ((MVStarAlgebra.msAdd p q).val.2 : G) =
      (-u) ⊔ (u ⊓ (((p.val.1 : G) - (p.val.2 : G)) + ((q.val.1 : G) - (q.val.2 : G)))) := by
  have hsub (a b : Set.Icc (0 : G) u) :
      ((mvSub a b : Set.Icc (0 : G) u) : G) = ((a : G) - b) ⊔ 0 := by
    rw [mvSub_def, coe_mvMul_icc, coe_mvNeg_icc]; congr 1; abel
  rw [MVStarOrthogonalPair.fst_msAdd, MVStarOrthogonalPair.snd_msAdd, hsub, hsub,
    show ((mvAdd p.val.2 q.val.2 : Set.Icc (0 : G) u) : G) -
      ((mvAdd p.val.1 q.val.1 : Set.Icc (0 : G) u) : G) =
      -(((mvAdd p.val.1 q.val.1 : Set.Icc (0 : G) u) : G) -
        ((mvAdd p.val.2 q.val.2 : Set.Icc (0 : G) u) : G)) by abel,
    lgroup_pos_sub_neg, coe_mvAdd_icc, coe_mvAdd_icc,
    lgroup_symm_add_identity p.val.1.property p.val.2.property q.val.1.property q.val.2.property
      (symmIcc_pair_inf p) (symmIcc_pair_inf q)]

/-- Canonical `MVStarAlgebra` structure on `Set.Icc (-u) u` for any abelian $\ell$-group `G` with
`[Fact (0 ≤ u)]`. On `[LinearOrder G]`, `(-u) ⊔ (u ⊓ (x + y))` equals `max (-u) (min u (x + y))`. -/
instance MVStarAlgebra.instMVStarAlgebraSymmIcc (u : G) [Fact (0 ≤ u)] :
    MVStarAlgebra (Set.Icc (-u) u) :=
  let f : Set.Icc (-u) u → MVStarOrthogonalPair (Set.Icc (0 : G) u) := fun x ↦
    ⟨(⟨(x : G) ⊔ 0, le_sup_right, sup_le x.property.2 Fact.out⟩,
      ⟨(-(x : G)) ⊔ 0, le_sup_right, sup_le (neg_le.mp x.property.1) Fact.out⟩),
      Subtype.ext (by rw [coe_mvInf_icc, coe_mvZero_icc]; exact lgroup_pos_inf_neg x.val)⟩
  MVStarAlgebra.ofInjective f
    (fun x y h ↦ Subtype.ext <| by
      have h1 := congrArg (fun p : MVStarOrthogonalPair (Set.Icc (0 : G) u) ↦ (p.val.1 : G)) h
      have h2 := congrArg (fun p : MVStarOrthogonalPair (Set.Icc (0 : G) u) ↦ (p.val.2 : G)) h
      dsimp only [f] at h1 h2; rw [← lgroup_pos_sub_neg x.val, h1, h2, lgroup_pos_sub_neg])
    (fun x y ↦ ⟨(-u) ⊔ (u ⊓ (x.val + y.val)), le_sup_left,
      sup_le ((neg_nonpos.mpr Fact.out).trans Fact.out) inf_le_left⟩)
    (fun x ↦ ⟨-x.val, neg_le_neg x.property.2, neg_le.mp x.property.1⟩)
    ⟨0, neg_nonpos.mpr Fact.out, Fact.out⟩ ⟨u, (neg_nonpos.mpr Fact.out).trans Fact.out, le_rfl⟩
    (by apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [f])
    (by apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change u ⊔ 0 = ((mvOne : Set.Icc (0 : G) u) : G)
          rw [coe_mvOne_icc, sup_eq_left.mpr Fact.out]
        · exact sup_eq_right.mpr (neg_nonpos.mpr Fact.out))
    (fun x ↦ by apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [f])
    (fun x y ↦ by
      have hd : ((MVStarAlgebra.msAdd (f x) (f y)).val.1 : G) -
          (MVStarAlgebra.msAdd (f x) (f y)).val.2 = (-u) ⊔ (u ⊓ (x.val + y.val)) := by
        simpa [f, lgroup_pos_sub_neg] using symmIcc_add_compat (f x) (f y)
      have hi := symmIcc_to_pair_inv (MVStarAlgebra.msAdd (f x) (f y))
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp only [f]; rw [← hd]; exact hi.1))
        (Subtype.ext (by dsimp only [f]; rw [← hd]; exact hi.2))))

/-- Canonical isomorphism `MVStarOrthogonalPair (Set.Icc (0 : G) u) ≃* Set.Icc (-u) u` given by
`(a, b) ↦ a - b`. -/
def MVStarOrthogonalPair.equivSymmInterval (u : G) [Fact (0 ≤ u)] :
    MVStarEquiv (MVStarOrthogonalPair (Set.Icc (0 : G) u)) (Set.Icc (-u) u) where
  toFun p := ⟨(p.val.1 : G) - (p.val.2 : G),
    by simpa using sub_le_sub p.val.1.property.1 p.val.2.property.2,
    by simpa using sub_le_sub p.val.1.property.2 p.val.2.property.1⟩
  invFun x := ⟨(⟨(x : G) ⊔ 0, le_sup_right, sup_le x.property.2 Fact.out⟩,
    ⟨(-(x : G)) ⊔ 0, le_sup_right, sup_le (neg_le.mp x.property.1) Fact.out⟩),
    by exact Subtype.ext (by rw [coe_mvInf_icc, coe_mvZero_icc]; exact lgroup_pos_inf_neg x.val)⟩
  left_inv p := by exact Subtype.ext (Prod.ext (Subtype.ext (symmIcc_to_pair_inv p).1)
    (Subtype.ext (symmIcc_to_pair_inv p).2))
  right_inv x := by exact Subtype.ext (lgroup_pos_sub_neg x.val)
  map_msZero' := Subtype.ext (sub_self (0 : G))
  map_msOne' := Subtype.ext (by change ((mvOne : Set.Icc (0 : G) u) : G) - 0 = u; simp)
  map_msNeg' p := Subtype.ext (neg_sub (p.val.1 : G) (p.val.2 : G)).symm
  map_msAdd' p q := by exact Subtype.ext (symmIcc_add_compat p q)

section EquivSymmAPI
variable (u : G) [Fact (0 ≤ u)]
@[simp, grind =] theorem MVStarOrthogonalPair.coe_equivSymmInterval_apply
    (p : MVStarOrthogonalPair (Set.Icc (0 : G) u)) :
    ((equivSymmInterval u p : Set.Icc (-u) u) : G) = (p.val.1 : G) - p.val.2 := rfl

@[simp, grind =] theorem MVStarOrthogonalPair.fst_equivSymmInterval_symm_apply
    (x : Set.Icc (-u) u) : (((equivSymmInterval u).symm x).val.1 : G) = (x : G) ⊔ 0 := rfl

@[simp, grind =] theorem MVStarOrthogonalPair.snd_equivSymmInterval_symm_apply
    (x : Set.Icc (-u) u) : (((equivSymmInterval u).symm x).val.2 : G) = (-(x : G)) ⊔ 0 := rfl
end EquivSymmAPI

section SymmIccAPI
open MVStarOrthogonalPair
open MVStarAlgebra hiding posPart negPart
variable {u : G} [Fact (0 ≤ u)]

@[simp] theorem MVStarAlgebra.coe_msZero_symmIcc : ((msZero : Set.Icc (-u) u) : G) = 0 := rfl

@[simp] theorem MVStarAlgebra.coe_msOne_symmIcc : ((msOne : Set.Icc (-u) u) : G) = u := rfl

@[simp, grind =] theorem MVStarAlgebra.coe_msNeg_symmIcc (x : Set.Icc (-u) u) :
    ((msNeg x : Set.Icc (-u) u) : G) = -(x : G) := rfl

@[simp, grind =] theorem MVStarAlgebra.coe_msAdd_symmIcc (x y : Set.Icc (-u) u) :
    ((msAdd x y : Set.Icc (-u) u) : G) = (-u) ⊔ (u ⊓ ((x : G) + y)) := rfl

@[simp, grind =] theorem MVStarAlgebra.coe_posPart_symmIcc (x : Set.Icc (-u) u) :
    ((MVStarAlgebra.posPart x : Set.Icc (-u) u) : G) = (x : G) ⊔ 0 := by
  let e := equivSymmInterval u; have h := congrArg Subtype.val (e.map_posPart (e.symm x))
  rw [e.apply_symm_apply, coe_equivSymmInterval_apply, fst_posPart, snd_posPart,
    fst_equivSymmInterval_symm_apply, coe_mvZero_icc, sub_zero] at h; exact h.symm

@[simp, grind =] theorem MVStarAlgebra.coe_negPart_symmIcc (x : Set.Icc (-u) u) :
    ((MVStarAlgebra.negPart x : Set.Icc (-u) u) : G) = (x : G) ⊓ 0 := by
  let e := equivSymmInterval u; have h := congrArg Subtype.val (e.map_negPart (e.symm x))
  rw [e.apply_symm_apply, coe_equivSymmInterval_apply, fst_negPart, snd_negPart,
    snd_equivSymmInterval_symm_apply, coe_mvZero_icc, zero_sub, neg_sup, neg_neg, neg_zero] at h
  exact h.symm

@[simp, grind =] theorem MVStarAlgebra.coe_msSup_symmIcc (x y : Set.Icc (-u) u) :
    ((msSup x y : Set.Icc (-u) u) : G) = (x : G) ⊔ y := by
  let _ : DistribLattice G := AddGroup.toDistribLattice G; let e := equivSymmInterval u
  have h := congrArg Subtype.val (e.map_msSup (e.symm x) (e.symm y))
  rw [e.apply_symm_apply, e.apply_symm_apply, coe_equivSymmInterval_apply, fst_msSup, snd_msSup,
    coe_mvSup_icc, coe_mvInf_icc, fst_equivSymmInterval_symm_apply,
    fst_equivSymmInterval_symm_apply, snd_equivSymmInterval_symm_apply,
    snd_equivSymmInterval_symm_apply] at h
  rw [← h, show ((x : G) ⊔ 0) ⊔ ((y : G) ⊔ 0) = ((x : G) ⊔ y) ⊔ 0 by
      rw [sup_assoc, sup_comm 0 ((y : G) ⊔ 0), sup_assoc, sup_idem, sup_assoc],
    show ((-(x : G)) ⊔ 0) ⊓ ((-(y : G)) ⊔ 0) = (-((x : G) ⊔ y)) ⊔ 0 by
      rw [← sup_inf_right, neg_sup], lgroup_pos_sub_neg]

@[simp, grind =] theorem MVStarAlgebra.coe_msInf_symmIcc (x y : Set.Icc (-u) u) :
    ((msInf x y : Set.Icc (-u) u) : G) = (x : G) ⊓ y := by
  rw [msInf_def, coe_msNeg_symmIcc, coe_msSup_symmIcc, coe_msNeg_symmIcc, coe_msNeg_symmIcc,
    neg_sup, neg_neg, neg_neg]

@[simp, grind =] theorem MVStarAlgebra.msLe_symmIcc_iff {x y : Set.Icc (-u) u} :
    msLe x y ↔ x ≤ y := by
  rw [msLe_def, Subtype.ext_iff, coe_msSup_symmIcc, sup_eq_right, Subtype.mk_le_mk]

end SymmIccAPI
end SymmetricInterval

/-- Nonnegativity witness `0 ≤ (1 : ℝ)` equipping `StandardMVStar` with `MVStarAlgebra`. -/
instance MVStarAlgebra.instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- The standard real MV*-algebra `[-1, 1] ⊆ ℝ` with truncated addition
`x ⊕ y = max (-1) (min 1 (x + y))` and negation `-x`, modeled directly on `Set.Icc (-1 : ℝ) 1`. -/
abbrev StandardMVStar : Type := Set.Icc (-1 : ℝ) 1

section StandardMVStarAPI
open MVStarAlgebra hiding posPart negPart
/-- In `StandardMVStar`, `msAdd` evaluates to `max (-1) (min 1 (x + y))`. -/
theorem StandardMVStar.val_msAdd (x y : StandardMVStar) :
    ((msAdd x y : StandardMVStar) : ℝ) = max (-1) (min 1 ((x : ℝ) + y)) := rfl

/-- In `StandardMVStar`, `msNeg` evaluates to `-x`. -/
theorem StandardMVStar.val_msNeg (x : StandardMVStar) :
    ((msNeg x : StandardMVStar) : ℝ) = -(x : ℝ) := rfl

/-- In `StandardMVStar`, `msZero` is `0`. -/
theorem StandardMVStar.val_msZero : ((msZero : StandardMVStar) : ℝ) = 0 := rfl

/-- In `StandardMVStar`, `msOne` is `1`. -/
theorem StandardMVStar.val_msOne : ((msOne : StandardMVStar) : ℝ) = 1 := rfl

/-- In `StandardMVStar`, `posPart x` is `max x 0`. -/
theorem StandardMVStar.val_posPart (x : StandardMVStar) :
    ((MVStarAlgebra.posPart x : StandardMVStar) : ℝ) = max (x : ℝ) 0 := coe_posPart_symmIcc x

/-- In `StandardMVStar`, `negPart x` is `min x 0`. -/
theorem StandardMVStar.val_negPart (x : StandardMVStar) :
    ((MVStarAlgebra.negPart x : StandardMVStar) : ℝ) = min (x : ℝ) 0 := coe_negPart_symmIcc x

/-- In `StandardMVStar`, `msSup x y` is `max x y`. -/
theorem StandardMVStar.val_msSup (x y : StandardMVStar) :
    ((msSup x y : StandardMVStar) : ℝ) = max (x : ℝ) y := coe_msSup_symmIcc x y

/-- In `StandardMVStar`, `msLe x y` coincides with `x ≤ y`. -/
theorem StandardMVStar.msLe_iff (x y : StandardMVStar) : msLe x y ↔ (x : ℝ) ≤ y :=
  msLe_symmIcc_iff
end StandardMVStarAPI

/-! ### Section 7: Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses
open MVStarAlgebra

/-- `StandardMVStar` (`Set.Icc (-1 : ℝ) 1`) is nontrivial (`0 ≠ 1`). -/
instance StandardMVStar.instNontrivial : Nontrivial StandardMVStar :=
  ⟨msZero, msOne, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Positive witness: `1 ∈ StandardMVStar` satisfies `0 ≤ 1` (`posPart 1 = 1`) and `1 ≠ 0`. -/
theorem StandardMVStar.exists_positive_witness :
    ∃ x : StandardMVStar, msLe msZero x ∧ x ≠ msZero :=
  ⟨msOne, msLe_symmIcc_iff.mpr (show (0 : ℝ) ≤ 1 from zero_le_one),
    fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩

/-- Negative witness: `-1 ∈ StandardMVStar` is not positive (`¬ (0 ≤ -1)`). -/
theorem StandardMVStar.exists_not_positive_witness :
    ∃ x : StandardMVStar, ¬ msLe msZero x :=
  ⟨msNeg msOne, fun h ↦ not_le.mpr (neg_lt_zero.mpr (zero_lt_one' ℝ)) (msLe_symmIcc_iff.mp h)⟩

/-- Non-associativity witness: truncated MV*-addition is not associative on `StandardMVStar`,
since `(1 ⊕ 1) ⊕ (-1) = 0 ≠ 1 = 1 ⊕ (1 ⊕ (-1))`. -/
theorem StandardMVStar.not_msAdd_assoc :
    ∃ x y z : StandardMVStar, msAdd (msAdd x y) z ≠ msAdd x (msAdd y z) :=
  ⟨msOne, msOne, msNeg msOne, fun h ↦ by
    rw [msOne_msAdd_msOne, msAdd_neg_self, msAdd_zero] at h
    exact zero_ne_one (congrArg Subtype.val h)⟩

end Witnesses
