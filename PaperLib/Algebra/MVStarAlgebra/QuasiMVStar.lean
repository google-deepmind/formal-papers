module

public import PaperLib.Algebra.MVStarAlgebra.Basic

/-!
# Quasi-MV* Algebras, Regular Subalgebras, Congruences, and Canonical Decomposition

Formalizes Jiang–Chen's quasi-MV* algebras (`QuasiMVStarAlgebra`), the variety `QMV*` of algebras
`(A, ⊕, -, ⁺, ⁻, 0, 1)` of type `⟨2, 1, 1, 1, 0, 0⟩` obeying `(QMV*1)`–`(QMV*14)`, using dedicated
operation names (`qmvAdd`, `qmvNeg`, `qmvPos`, `qmvNegPart`, `qmvZero`, `qmvOne`) to avoid
typeclass diamonds on `Set.Icc`, `Prod`, `Pi`, `ULift`, and `ℝ`.

## Main declarations

- `QuasiMVStarAlgebra`, `ext_inst`, `ofInjective`, `ofFlat`.
- Derived ops & calculus: `qmvSup`, `qmvInf`, `qmvLe`, `IsRegular`, `regularSet`,
  `IsRegularAlgebra`, `IsFlat`, `qmvSup_self`, `qmvAdd_zero_right`, `qmvAdd_zero_left`,
  `qmvAdd_qmvZero_idem`, `qmvZero_qmvAdd`, `isRegular_qmvAdd`, `isRegular_qmvZero`,
  `isRegular_qmvOne`, `isRegular_neg_iff`, `qmvLe_refl`, `qmvLe_trans`, `qmvAdd_zero_eq_iff`,
  `isFlat_iff_qmvAdd_eq_zero`, `isFlat_iff_qmvAdd_zero_eq_zero`, `isFlat_iff_regular_eq_zero`.
- Regular subalgebra & `MVStarAlgebra` bridges: `MVStarAlgebra.toQuasiMVStarAlgebra`,
  `RegularSubalgebra`, `instMVStarAlgebraRegularSubalgebra`, `toMVStarAlgebraOfIsRegularAlgebra`,
  `regProjHom`, `regInclHom`.
- Morphisms, subalgebras, products, terms: `QuasiMVStarHom`, `QuasiMVStarEquiv`,
  `QuasiMVStarSubalgebra`, `Prod.instQuasiMVStarAlgebra`, `Pi.instQuasiMVStarAlgebra`,
  `ULift.instQuasiMVStarAlgebra`, `QuasiMVStarTerm`, `QuasiMVStarHom.map_eval`.
- Congruences, quotients, and `μ`/`τ` decomposition: `QuasiMVStarCon`, `Quotient`,
  `instQuasiMVStarAlgebraQuotient`, `mkHom`, `ker`, `liftHom`, `muCon`, `tauCon`,
  `muCon_iff_add_zero_eq`, `muCon_inf_tauCon`, `isRegularAlgebra_muQuotient`,
  `muQuotientMVStarAlgebra`, `muQuotientEquivRegular`, `muQuotientMVStarEquivRegular`,
  `isFlat_tauQuotient`, `subdirectEmbedHom`, `subdirectEmbedHom_injective`.
- Witnesses: `StandardMVStar`, `FlatStrongInt`, `FlatNonStrongInt`, diamond checks.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Equational Definition, Extensionality, and Constructors -/

/-- A *quasi-MV* algebra* `(A, ⊕, -, ⁺, ⁻, 0, 1)` of type `⟨2, 1, 1, 1, 0, 0⟩` obeying axioms
`(QMV*1)`–`(QMV*14)` of Jiang–Chen. Dedicated names avoid diamonds on `Set.Icc`, `Prod`, `Pi`. -/
class QuasiMVStarAlgebra (A : Type*) where
  /-- Truncated quasi-MV*-addition `x ⊕ y`. -/
  qmvAdd : A → A → A
  /-- Involutive negation `-x`. -/
  qmvNeg : A → A
  /-- Positive-part unary operation `x⁺`. -/
  qmvPos : A → A
  /-- Negative-part unary operation `x⁻`. -/
  qmvNegPart : A → A
  /-- Distinguished neutral-class element `0`. -/
  qmvZero : A
  /-- Top positive unit constant `1`. -/
  qmvOne : A
  /-- `(QMV*1)`: commutativity `x ⊕ y = y ⊕ x`. -/
  qmvAdd_comm (x y : A) : qmvAdd x y = qmvAdd y x
  /-- `(QMV*2)`: restricted associativity `(1 ⊕ x) ⊕ (y ⊕ (1 ⊕ z)) = ((1 ⊕ x) ⊕ y) ⊕ (1 ⊕ z)`. -/
  qmvAdd_assoc_one (x y z : A) :
    qmvAdd (qmvAdd qmvOne x) (qmvAdd y (qmvAdd qmvOne z)) =
      qmvAdd (qmvAdd (qmvAdd qmvOne x) y) (qmvAdd qmvOne z)
  /-- `(QMV*3)`: absorption `(x ⊕ 1) ⊕ 1 = 1`. -/
  qmvAdd_one_one (x : A) : qmvAdd (qmvAdd x qmvOne) qmvOne = qmvOne
  /-- `(QMV*4)`: regularity of sums `(x ⊕ y) ⊕ 0 = x ⊕ y`. -/
  qmvAdd_add_zero (x y : A) : qmvAdd (qmvAdd x y) qmvZero = qmvAdd x y
  /-- `(QMV*5)` positive part, first equality: `x⁺ ⊕ 0 = (x ⊕ 0)⁺`. -/
  qmvPos_add_zero (x : A) : qmvAdd (qmvPos x) qmvZero = qmvPos (qmvAdd x qmvZero)
  /-- `(QMV*5)` positive part, second equality: `(x ⊕ 0)⁺ = 1 ⊕ (-1 ⊕ x)`. -/
  qmvPos_add_zero_eq (x : A) : qmvPos (qmvAdd x qmvZero) = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) x)
  /-- `(QMV*5)` negative part, first equality: `x⁻ ⊕ 0 = (x ⊕ 0)⁻`. -/
  qmvNegPart_add_zero (x : A) : qmvAdd (qmvNegPart x) qmvZero = qmvNegPart (qmvAdd x qmvZero)
  /-- `(QMV*5)` negative part, second equality: `(x ⊕ 0)⁻ = -1 ⊕ (1 ⊕ x)`. -/
  qmvNegPart_add_zero_eq (x : A) :
    qmvNegPart (qmvAdd x qmvZero) = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne x)
  /-- `(QMV*6)`: decomposition `x ⊕ y = (x⁺ ⊕ y⁺) ⊕ (x⁻ ⊕ y⁻)`. -/
  qmvAdd_eq_pos_neg (x y : A) :
    qmvAdd x y = qmvAdd (qmvAdd (qmvPos x) (qmvPos y)) (qmvAdd (qmvNegPart x) (qmvNegPart y))
  /-- `(QMV*7)`: self-negation of zero `0 = -0`. -/
  qmvZero_eq_neg : qmvZero = qmvNeg qmvZero
  /-- `(QMV*8)`: inverse cancellation `x ⊕ (-x) = 0`. -/
  qmvAdd_neg_self (x : A) : qmvAdd x (qmvNeg x) = qmvZero
  /-- `(QMV*9)`: negation distributes over addition `-(x ⊕ y) = (-x) ⊕ (-y)`. -/
  qmvNeg_qmvAdd (x y : A) : qmvNeg (qmvAdd x y) = qmvAdd (qmvNeg x) (qmvNeg y)
  /-- `(QMV*10)`: double negation involution `-(-x) = x`. -/
  qmvNeg_qmvNeg (x : A) : qmvNeg (qmvNeg x) = x
  /-- `(QMV*11)`: `(-x ⊕ (x ⊕ y))⁺ = -x⁺ ⊕ (x⁺ ⊕ y⁺)`. -/
  qmvPos_neg_add_add (x y : A) :
    qmvPos (qmvAdd (qmvNeg x) (qmvAdd x y)) =
      qmvAdd (qmvNeg (qmvPos x)) (qmvAdd (qmvPos x) (qmvPos y))
  /-- `(QMV*12)`: commutativity of derived join `x ∨ y = y ∨ x`. -/
  qmvSup_comm' (x y : A) :
    let sup (a b : A) :=
      qmvAdd (qmvAdd (qmvPos a) (qmvPos (qmvAdd (qmvNeg (qmvPos a)) (qmvPos b))))
        (qmvAdd (qmvNegPart a) (qmvPos (qmvAdd (qmvNeg (qmvNegPart a)) (qmvNegPart b))))
    sup x y = sup y x
  /-- `(QMV*13)`: associativity of derived join `x ∨ (y ∨ z) = (x ∨ y) ∨ z`. -/
  qmvSup_assoc' (x y z : A) :
    let sup (a b : A) :=
      qmvAdd (qmvAdd (qmvPos a) (qmvPos (qmvAdd (qmvNeg (qmvPos a)) (qmvPos b))))
        (qmvAdd (qmvNegPart a) (qmvPos (qmvAdd (qmvNeg (qmvNegPart a)) (qmvNegPart b))))
    sup x (sup y z) = sup (sup x y) z
  /-- `(QMV*14)`: distributivity `x ⊕ (y ∨ z) = (x ⊕ y) ∨ (x ⊕ z)`. -/
  qmvAdd_qmvSup' (x y z : A) :
    let sup (a b : A) :=
      qmvAdd (qmvAdd (qmvPos a) (qmvPos (qmvAdd (qmvNeg (qmvPos a)) (qmvPos b))))
        (qmvAdd (qmvNegPart a) (qmvPos (qmvAdd (qmvNeg (qmvNegPart a)) (qmvNegPart b))))
    qmvAdd x (sup y z) = sup (qmvAdd x y) (qmvAdd x z)

attribute [simp, grind =] QuasiMVStarAlgebra.qmvAdd_one_one QuasiMVStarAlgebra.qmvAdd_add_zero
  QuasiMVStarAlgebra.qmvAdd_neg_self QuasiMVStarAlgebra.qmvNeg_qmvNeg

namespace QuasiMVStarAlgebra

/-- Extensionality for `QuasiMVStarAlgebra` instances on the same carrier `A`. -/
@[ext] theorem ext_inst {A : Type*} {Q₁ Q₂ : QuasiMVStarAlgebra A}
    (hAdd : ∀ x y : A, @qmvAdd A Q₁ x y = @qmvAdd A Q₂ x y)
    (hNeg : ∀ x : A, @qmvNeg A Q₁ x = @qmvNeg A Q₂ x)
    (hPos : ∀ x : A, @qmvPos A Q₁ x = @qmvPos A Q₂ x)
    (hNegPart : ∀ x : A, @qmvNegPart A Q₁ x = @qmvNegPart A Q₂ x)
    (hZero : @qmvZero A Q₁ = @qmvZero A Q₂) (hOne : @qmvOne A Q₁ = @qmvOne A Q₂) : Q₁ = Q₂ := by
  cases Q₁ with | mk a₁ n₁ p₁ np₁ z₁ o₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases Q₂ with | mk a₂ n₂ p₂ np₂ z₂ o₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  have hA : a₁ = a₂ := funext fun x ↦ funext fun y ↦ hAdd x y
  have hN : n₁ = n₂ := funext hNeg; have hP : p₁ = p₂ := funext hPos
  have hNP : np₁ = np₂ := funext hNegPart
  dsimp only at hZero hOne; subst hA hN hP hNP hZero hOne; rfl

/-- Pull back a `QuasiMVStarAlgebra` along an injective map preserving `(⊕, -, ⁺, ⁻, 0, 1)`. -/
@[instance_reducible]
def ofInjective {α β : Type*} [QuasiMVStarAlgebra β] (f : α → β) (hf : Function.Injective f)
    (add : α → α → α) (neg pos negPart : α → α) (zero one : α)
    (h0 : f zero = qmvZero) (h1 : f one = qmvOne) (hn : ∀ x, f (neg x) = qmvNeg (f x))
    (hp : ∀ x, f (pos x) = qmvPos (f x)) (hnp : ∀ x, f (negPart x) = qmvNegPart (f x))
    (ha : ∀ x y, f (add x y) = qmvAdd (f x) (f y)) : QuasiMVStarAlgebra α where
  qmvAdd := add; qmvNeg := neg; qmvPos := pos; qmvNegPart := negPart; qmvZero := zero; qmvOne := one
  qmvAdd_comm _ _ := hf <| by rw [ha, ha, qmvAdd_comm]
  qmvAdd_assoc_one _ _ _ := hf <| by simp only [ha, h1]; exact qmvAdd_assoc_one _ _ _
  qmvAdd_one_one _ := hf <| by simp only [ha, h1]; exact qmvAdd_one_one _
  qmvAdd_add_zero _ _ := hf <| by simp only [ha, h0]; exact qmvAdd_add_zero _ _
  qmvPos_add_zero _ := hf <| by simp only [ha, hp, h0]; exact qmvPos_add_zero _
  qmvPos_add_zero_eq _ := hf <| by simp only [ha, hp, hn, h0, h1]; exact qmvPos_add_zero_eq _
  qmvNegPart_add_zero _ := hf <| by simp only [ha, hnp, h0]; exact qmvNegPart_add_zero _
  qmvNegPart_add_zero_eq _ := hf <| by
    simp only [ha, hnp, hn, h0, h1]; exact qmvNegPart_add_zero_eq _
  qmvAdd_eq_pos_neg _ _ := hf <| by simp only [ha, hp, hnp]; exact qmvAdd_eq_pos_neg _ _
  qmvZero_eq_neg := hf <| by rw [hn, h0]; exact qmvZero_eq_neg
  qmvAdd_neg_self _ := hf <| by rw [ha, hn, h0, qmvAdd_neg_self]
  qmvNeg_qmvAdd _ _ := hf <| by rw [hn, ha, ha, hn, hn, qmvNeg_qmvAdd]
  qmvNeg_qmvNeg _ := hf <| by rw [hn, hn, qmvNeg_qmvNeg]
  qmvPos_neg_add_add _ _ := hf <| by simp only [ha, hn, hp]; exact qmvPos_neg_add_add _ _
  qmvSup_comm' _ _ := hf <| by dsimp only; simp only [ha, hn, hp, hnp]; exact qmvSup_comm' _ _
  qmvSup_assoc' _ _ _ := hf <| by
    dsimp only; simp only [ha, hn, hp, hnp]; exact qmvSup_assoc' _ _ _
  qmvAdd_qmvSup' _ _ _ := hf <| by
    dsimp only; simp only [ha, hn, hp, hnp]; exact qmvAdd_qmvSup' _ _ _

/-- General constructor for flat `QuasiMVStarAlgebra` structures (`qmvAdd _ _ = z`, `0 = 1 = z`)
from a basepoint `z`, involution `neg`, and unary maps `pos`, `negPart` fixing `z`. -/
@[instance_reducible]
def ofFlat {α : Type*} (z : α) (neg pos negPart : α → α) (hneg_z : neg z = z)
    (hneg_inv : ∀ x, neg (neg x) = x) (hpos_z : pos z = z) (hnegPart_z : negPart z = z) :
    QuasiMVStarAlgebra α where
  qmvAdd _ _ := z; qmvNeg := neg; qmvPos := pos; qmvNegPart := negPart; qmvZero := z; qmvOne := z
  qmvAdd_comm _ _ := rfl; qmvAdd_assoc_one _ _ _ := rfl; qmvAdd_one_one _ := rfl
  qmvAdd_add_zero _ _ := rfl; qmvPos_add_zero _ := hpos_z.symm; qmvPos_add_zero_eq _ := hpos_z
  qmvNegPart_add_zero _ := hnegPart_z.symm; qmvNegPart_add_zero_eq _ := hnegPart_z
  qmvAdd_eq_pos_neg _ _ := rfl; qmvZero_eq_neg := hneg_z.symm; qmvAdd_neg_self _ := rfl
  qmvNeg_qmvAdd _ _ := hneg_z; qmvNeg_qmvNeg := hneg_inv; qmvPos_neg_add_add _ _ := hpos_z
  qmvSup_comm' _ _ := rfl; qmvSup_assoc' _ _ _ := rfl; qmvAdd_qmvSup' _ _ _ := rfl

/-! ### Section 2: Derived Operations, Predicates, and Equational Calculus -/

section Calculus
variable {A : Type*} [QuasiMVStarAlgebra A]

/-- Derived join `x ∨ y := (x⁺ ⊕ (-x⁺ ⊕ y⁺)⁺) ⊕ (x⁻ ⊕ (-x⁻ ⊕ y⁻)⁺)`. -/
def qmvSup (x y : A) : A :=
  qmvAdd (qmvAdd (qmvPos x) (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))))
    (qmvAdd (qmvNegPart x) (qmvPos (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y))))
theorem qmvSup_def (x y : A) : qmvSup x y =
    qmvAdd (qmvAdd (qmvPos x) (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))))
      (qmvAdd (qmvNegPart x) (qmvPos (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y)))) := rfl
/-- Derived meet `x ∧ y := -((-x) ∨ (-y))`. -/
def qmvInf (x y : A) : A := qmvNeg (qmvSup (qmvNeg x) (qmvNeg y))
theorem qmvInf_def (x y : A) : qmvInf x y = qmvNeg (qmvSup (qmvNeg x) (qmvNeg y)) := rfl
/-- Natural quasi-ordering `x ≤ y ↔ x ∨ y = y ⊕ 0` on a quasi-MV* algebra. -/
def qmvLe (x y : A) : Prop := qmvSup x y = qmvAdd y qmvZero
theorem qmvLe_def (x y : A) : qmvLe x y ↔ qmvSup x y = qmvAdd y qmvZero := Iff.rfl
/-- An element `x` of a quasi-MV* algebra is *regular* if `x ⊕ 0 = x`. -/
def IsRegular (x : A) : Prop := qmvAdd x qmvZero = x
theorem isRegular_def (x : A) : IsRegular x ↔ qmvAdd x qmvZero = x := Iff.rfl
variable (A) in
/-- The set `R(A) = {x ∈ A | x ⊕ 0 = x}` of regular elements of `A`. -/
def regularSet : Set A := {x : A | IsRegular x}
theorem regularSet_def : regularSet A = {x : A | IsRegular x} := rfl
@[simp, grind =] theorem mem_regularSet_iff (x : A) : x ∈ regularSet A ↔ IsRegular x := Iff.rfl
variable (A) in
/-- A quasi-MV* algebra `A` is *regular* (an MV*-algebra) if every element satisfies `x ⊕ 0 = x`. -/
def IsRegularAlgebra : Prop := ∀ x : A, IsRegular x
theorem isRegularAlgebra_def : IsRegularAlgebra A ↔ ∀ x : A, IsRegular x := Iff.rfl
variable (A) in
/-- A quasi-MV* algebra `A` is *flat* if `0 = 1`. -/
def IsFlat : Prop := (qmvZero : A) = qmvOne
theorem isFlat_def : IsFlat A ↔ (qmvZero : A) = qmvOne := Iff.rfl

/-- Commutativity of the derived join `x ∨ y = y ∨ x`. -/
theorem qmvSup_comm (x y : A) : qmvSup x y = qmvSup y x := qmvSup_comm' x y
/-- Associativity of the derived join `x ∨ (y ∨ z) = (x ∨ y) ∨ z`. -/
theorem qmvSup_assoc (x y z : A) : qmvSup x (qmvSup y z) = qmvSup (qmvSup x y) z :=
  qmvSup_assoc' x y z
/-- Distributivity of `⊕` over the derived join: `x ⊕ (y ∨ z) = (x ⊕ y) ∨ (x ⊕ z)`. -/
theorem qmvAdd_qmvSup (x y z : A) : qmvAdd x (qmvSup y z) = qmvSup (qmvAdd x y) (qmvAdd x z) :=
  qmvAdd_qmvSup' x y z
theorem qmvInf_comm (x y : A) : qmvInf x y = qmvInf y x := by rw [qmvInf_def, qmvSup_comm]; rfl
theorem qmvInf_assoc (x y z : A) : qmvInf x (qmvInf y z) = qmvInf (qmvInf x y) z := by
  simp only [qmvInf_def, qmvNeg_qmvNeg, qmvSup_assoc]
@[simp, grind =] theorem qmvNeg_qmvZero : qmvNeg (qmvZero : A) = qmvZero := qmvZero_eq_neg.symm
@[simp, grind =] theorem qmvNeg_qmvAdd_self (x : A) : qmvAdd (qmvNeg x) x = qmvZero := by
  rw [qmvAdd_comm, qmvAdd_neg_self]
/-- Left addition by zero equals right addition by zero: `0 ⊕ x = x ⊕ 0`. -/
theorem qmvZero_qmvAdd (x : A) : qmvAdd qmvZero x = qmvAdd x qmvZero := qmvAdd_comm qmvZero x
/-- Idempotence of right addition by zero: `(x ⊕ 0) ⊕ 0 = x ⊕ 0`. -/
theorem qmvAdd_qmvZero_idem (x : A) : qmvAdd (qmvAdd x qmvZero) qmvZero = qmvAdd x qmvZero :=
  qmvAdd_add_zero x qmvZero
/-- Every sum `x ⊕ y` is regular. -/
theorem isRegular_qmvAdd (x y : A) : IsRegular (qmvAdd x y) := qmvAdd_add_zero x y
/-- The constant `0` is regular (`0 ⊕ 0 = 0`). -/
theorem isRegular_qmvZero : IsRegular (qmvZero : A) :=
  (congrArg (qmvAdd (qmvZero : A)) (qmvZero_eq_neg (A := A))).trans (qmvAdd_neg_self qmvZero)
@[simp, grind =] theorem qmvZero_qmvAdd_qmvZero : qmvAdd (qmvZero : A) qmvZero = qmvZero :=
  isRegular_qmvZero
/-- The constant `1` is regular (`1 ⊕ 0 = 1`). -/
theorem isRegular_qmvOne : IsRegular (qmvOne : A) := by
  have h : qmvAdd (qmvAdd (qmvZero : A) qmvOne) qmvOne = qmvOne := qmvAdd_one_one qmvZero
  exact (congrArg (fun t ↦ qmvAdd t qmvZero) h.symm).trans ((qmvAdd_add_zero _ _).trans h)
@[simp, grind =] theorem qmvOne_qmvAdd_qmvZero : qmvAdd (qmvOne : A) qmvZero = qmvOne :=
  isRegular_qmvOne
@[simp, grind =] theorem qmvZero_qmvAdd_qmvOne : qmvAdd (qmvZero : A) qmvOne = qmvOne := by
  rw [qmvAdd_comm, qmvOne_qmvAdd_qmvZero]
@[simp, grind =] theorem qmvOne_qmvAdd_qmvOne : qmvAdd (qmvOne : A) qmvOne = qmvOne := by
  have h : qmvAdd (qmvAdd (qmvZero : A) qmvOne) qmvOne = qmvOne := qmvAdd_one_one qmvZero
  rwa [qmvZero_qmvAdd_qmvOne] at h
/-- Negation commutes with right addition by zero: `(-x) ⊕ 0 = -(x ⊕ 0)`. -/
theorem qmvNeg_qmvAdd_qmvZero (x : A) : qmvAdd (qmvNeg x) qmvZero = qmvNeg (qmvAdd x qmvZero) := by
  rw [qmvNeg_qmvAdd, qmvNeg_qmvZero]
/-- Negation preserves regularity. -/
theorem isRegular_neg {x : A} (hx : IsRegular x) : IsRegular (qmvNeg x) := by
  rw [isRegular_def, qmvNeg_qmvAdd_qmvZero, hx]
@[simp, grind =] theorem isRegular_neg_iff {x : A} : IsRegular (qmvNeg x) ↔ IsRegular x :=
  ⟨fun h ↦ by simpa [qmvNeg_qmvNeg] using isRegular_neg h, isRegular_neg⟩
/-- An element is regular iff it arises as a sum `a ⊕ b`. -/
theorem isRegular_iff_exists_add {x : A} : IsRegular x ↔ ∃ a b : A, x = qmvAdd a b :=
  ⟨fun hx ↦ ⟨x, qmvZero, hx.symm⟩, fun ⟨_, _, h⟩ ↦ h ▸ isRegular_qmvAdd _ _⟩
/-- Every join `x ∨ y` is regular. -/
theorem isRegular_qmvSup (x y : A) : IsRegular (qmvSup x y) := isRegular_qmvAdd _ _

@[simp, grind =] theorem qmvPos_qmvZero : qmvPos (qmvZero : A) = qmvZero := by
  have h := qmvPos_add_zero_eq (qmvZero : A)
  rwa [qmvZero_qmvAdd_qmvZero, isRegular_neg isRegular_qmvOne, qmvAdd_neg_self] at h
@[simp, grind =] theorem qmvNegPart_qmvZero : qmvNegPart (qmvZero : A) = qmvZero := by
  have h := qmvNegPart_add_zero_eq (qmvZero : A)
  rwa [qmvZero_qmvAdd_qmvZero, qmvOne_qmvAdd_qmvZero, qmvNeg_qmvAdd_self] at h
@[simp, grind =] theorem qmvPos_qmvOne : qmvPos (qmvOne : A) = qmvOne := by
  have h := qmvPos_add_zero_eq (qmvOne : A)
  rwa [qmvOne_qmvAdd_qmvZero, qmvNeg_qmvAdd_self, qmvOne_qmvAdd_qmvZero] at h
@[simp, grind =] theorem qmvNegPart_qmvOne : qmvNegPart (qmvOne : A) = qmvZero := by
  have h := qmvNegPart_add_zero_eq (qmvOne : A)
  rwa [qmvOne_qmvAdd_qmvZero, qmvOne_qmvAdd_qmvOne, qmvNeg_qmvAdd_self] at h
/-- On regular elements, `x⁺` coincides with the MV* formula `1 ⊕ (-1 ⊕ x)`. -/
theorem qmvPos_of_isRegular {x : A} (hx : IsRegular x) :
    qmvPos x = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) x) := by rw [← hx, qmvPos_add_zero_eq, hx]
/-- On regular elements, `x⁻` coincides with the MV* formula `-1 ⊕ (1 ⊕ x)`. -/
theorem qmvNegPart_of_isRegular {x : A} (hx : IsRegular x) :
    qmvNegPart x = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne x) := by
  rw [← hx, qmvNegPart_add_zero_eq, hx]
/-- Regular elements are closed under `qmvPos`. -/
theorem isRegular_qmvPos_of_isRegular {x : A} (hx : IsRegular x) : IsRegular (qmvPos x) := by
  rw [qmvPos_of_isRegular hx]; exact isRegular_qmvAdd _ _
/-- Regular elements are closed under `qmvNegPart`. -/
theorem isRegular_qmvNegPart_of_isRegular {x : A} (hx : IsRegular x) :
    IsRegular (qmvNegPart x) := by
  rw [qmvNegPart_of_isRegular hx]; exact isRegular_qmvAdd _ _

@[simp, grind =] theorem qmvSup_self (x : A) : qmvSup x x = qmvAdd x qmvZero := by
  rw [qmvSup_def, qmvNeg_qmvAdd_self, qmvNeg_qmvAdd_self, qmvPos_qmvZero]
  conv_rhs => rw [qmvAdd_eq_pos_neg x qmvZero, qmvPos_qmvZero, qmvNegPart_qmvZero]
@[simp, grind =] theorem qmvAdd_zero_right (x y : A) :
    qmvAdd x (qmvAdd y qmvZero) = qmvAdd x y := by
  rw [← qmvSup_self y, qmvAdd_qmvSup, qmvSup_self, qmvAdd_add_zero]
@[simp, grind =] theorem qmvAdd_zero_left (x y : A) :
    qmvAdd (qmvAdd x qmvZero) y = qmvAdd x y := by rw [qmvAdd_comm, qmvAdd_zero_right, qmvAdd_comm]
/-- Regularization of both summands leaves `qmvAdd` unchanged: `(x ⊕ 0) ⊕ (y ⊕ 0) = x ⊕ y`. -/
theorem qmvAdd_zero_both (x y : A) :
    qmvAdd (qmvAdd x qmvZero) (qmvAdd y qmvZero) = qmvAdd x y := by
  rw [qmvAdd_zero_left, qmvAdd_zero_right]
/-- Join depends only on regularizations of its arguments: `x ∨ y = (x ⊕ 0) ∨ (y ⊕ 0)`. -/
theorem qmvSup_eq_qmvSup_zero (x y : A) :
    qmvSup x y = qmvSup (qmvAdd x qmvZero) (qmvAdd y qmvZero) := by
  simp only [qmvSup_def]
  have h1 : qmvAdd (qmvNeg (qmvPos x)) (qmvPos y) =
      qmvAdd (qmvNeg (qmvPos (qmvAdd x qmvZero))) (qmvPos (qmvAdd y qmvZero)) := by
    rw [← qmvAdd_zero_both (qmvNeg (qmvPos x)) (qmvPos y), qmvNeg_qmvAdd_qmvZero,
      qmvPos_add_zero, qmvPos_add_zero]
  have h2 : qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y) =
      qmvAdd (qmvNeg (qmvNegPart (qmvAdd x qmvZero))) (qmvNegPart (qmvAdd y qmvZero)) := by
    rw [← qmvAdd_zero_both (qmvNeg (qmvNegPart x)) (qmvNegPart y), qmvNeg_qmvAdd_qmvZero,
      qmvNegPart_add_zero, qmvNegPart_add_zero]
  rw [h1, h2]; congr 1
  · rw [← qmvAdd_zero_left (qmvPos x), qmvPos_add_zero]
  · rw [← qmvAdd_zero_left (qmvNegPart x), qmvNegPart_add_zero]
@[simp, grind =] theorem qmvSup_zero_left (x y : A) : qmvSup (qmvAdd x qmvZero) y = qmvSup x y := by
  rw [qmvSup_eq_qmvSup_zero (qmvAdd x qmvZero) y, qmvAdd_add_zero, ← qmvSup_eq_qmvSup_zero]
@[simp, grind =] theorem qmvSup_zero_right (x y : A) :
    qmvSup x (qmvAdd y qmvZero) = qmvSup x y := by
  rw [qmvSup_eq_qmvSup_zero x (qmvAdd y qmvZero), qmvAdd_add_zero, ← qmvSup_eq_qmvSup_zero]

/-- Reflexivity of the natural quasi-ordering `qmvLe`: `x ≤ x`. -/
theorem qmvLe_refl (x : A) : qmvLe x x := qmvSup_self x
/-- Transitivity of the natural quasi-ordering `qmvLe`: `x ≤ y → y ≤ z → x ≤ z`. -/
theorem qmvLe_trans {x y z : A} (hxy : qmvLe x y) (hyz : qmvLe y z) : qmvLe x z := by
  rw [qmvLe_def] at hxy hyz ⊢
  rw [← qmvSup_zero_right x z, ← hyz, qmvSup_assoc, hxy, qmvSup_zero_left, hyz]
/-- Antisymmetry modulo regularization: `x ≤ y ∧ y ≤ x ↔ x ⊕ 0 = y ⊕ 0`. -/
theorem qmvAdd_zero_eq_iff {x y : A} :
    (qmvLe x y ∧ qmvLe y x) ↔ qmvAdd x qmvZero = qmvAdd y qmvZero := by
  refine ⟨fun ⟨hxy, hyx⟩ ↦ by rw [qmvLe_def] at hxy hyx; rw [← hyx, qmvSup_comm, hxy],
    fun h ↦ ⟨?_, ?_⟩⟩ <;> rw [qmvLe_def, qmvSup_eq_qmvSup_zero]
  · rw [h, qmvSup_self, qmvAdd_add_zero]
  · rw [← h, qmvSup_self, qmvAdd_add_zero]
@[simp, grind =] theorem qmvLe_zero_left_iff {x y : A} :
    qmvLe (qmvAdd x qmvZero) y ↔ qmvLe x y := by rw [qmvLe_def, qmvLe_def, qmvSup_zero_left]
@[simp, grind =] theorem qmvLe_zero_right_iff {x y : A} :
    qmvLe x (qmvAdd y qmvZero) ↔ qmvLe x y := by
  rw [qmvLe_def, qmvLe_def, qmvSup_zero_right, qmvAdd_add_zero]

/-- In a flat quasi-MV* algebra, right addition by zero is identically zero: `x ⊕ 0 = 0`. -/
theorem qmvAdd_qmvZero_eq_zero_of_isFlat (hf : IsFlat A) (x : A) : qmvAdd x qmvZero = qmvZero := by
  have h := qmvAdd_one_one x; rwa [← hf, qmvAdd_add_zero] at h
/-- In a flat quasi-MV* algebra, addition is identically zero: `x ⊕ y = 0`. -/
theorem qmvAdd_eq_zero_of_isFlat (hf : IsFlat A) (x y : A) : qmvAdd x y = qmvZero := by
  rw [← qmvAdd_add_zero x y]; exact qmvAdd_qmvZero_eq_zero_of_isFlat hf (qmvAdd x y)
/-- Flatness holds iff addition is identically zero. -/
theorem isFlat_iff_qmvAdd_eq_zero : IsFlat A ↔ ∀ x y : A, qmvAdd x y = qmvZero :=
  ⟨qmvAdd_eq_zero_of_isFlat, fun h ↦ by
    rw [isFlat_def, ← qmvOne_qmvAdd_qmvZero]; exact (h qmvOne qmvZero).symm⟩
/-- Flatness holds iff `x ⊕ 0 = 0` for all `x`. -/
theorem isFlat_iff_qmvAdd_zero_eq_zero : IsFlat A ↔ ∀ x : A, qmvAdd x qmvZero = qmvZero :=
  ⟨qmvAdd_qmvZero_eq_zero_of_isFlat, fun h ↦ by
    rw [isFlat_def, ← qmvOne_qmvAdd_qmvZero]; exact (h qmvOne).symm⟩
/-- Flatness holds iff `0` is the unique regular element of `A`. -/
theorem isFlat_iff_regular_eq_zero : IsFlat A ↔ ∀ x : A, IsRegular x → x = qmvZero :=
  ⟨fun hf _ hx ↦ by rw [← hx, qmvAdd_qmvZero_eq_zero_of_isFlat hf],
    fun h ↦ by rw [isFlat_def]; exact (h qmvOne isRegular_qmvOne).symm⟩

end Calculus
end QuasiMVStarAlgebra

/-! ### Section 3: Regular Subalgebra `R(A)` and `MVStarAlgebra` Bridges -/

namespace MVStarAlgebra
/-- Every `MVStarAlgebra` is canonically a regular `QuasiMVStarAlgebra` via `qmvPos := posPart`
and `qmvNegPart := negPart`. -/
@[instance_reducible]
def toQuasiMVStarAlgebra (B : Type*) [MVStarAlgebra B] : QuasiMVStarAlgebra B where
  qmvAdd := msAdd; qmvNeg := msNeg; qmvPos := posPart; qmvNegPart := negPart
  qmvZero := msZero; qmvOne := msOne
  qmvAdd_comm := msAdd_comm; qmvAdd_assoc_one := msAdd_assoc_one; qmvAdd_one_one := msAdd_one_one
  qmvAdd_add_zero x y := msAdd_zero (msAdd x y); qmvPos_add_zero _ := by simp only [msAdd_zero]
  qmvPos_add_zero_eq _ := by rw [msAdd_zero, posPart_def]
  qmvNegPart_add_zero _ := by simp only [msAdd_zero]
  qmvNegPart_add_zero_eq _ := by rw [msAdd_zero, negPart_def]
  qmvAdd_eq_pos_neg := msAdd_eq_pos_neg; qmvZero_eq_neg := msNeg_msZero.symm
  qmvAdd_neg_self := msAdd_neg_self; qmvNeg_qmvAdd := msNeg_msAdd; qmvNeg_qmvNeg := msNeg_msNeg
  qmvPos_neg_add_add := pos_neg_add_add; qmvSup_comm' := msSup_comm'
  qmvSup_assoc' := msSup_assoc'; qmvAdd_qmvSup' := msAdd_msSup'
attribute [instance 100] toQuasiMVStarAlgebra
section Bridge
open QuasiMVStarAlgebra
variable {B : Type*} [MVStarAlgebra B]
@[simp, grind =] theorem qmvAdd_eq_msAdd (x y : B) : qmvAdd x y = msAdd x y := rfl
@[simp, grind =] theorem qmvNeg_eq_msNeg (x : B) : qmvNeg x = msNeg x := rfl
@[simp, grind =] theorem qmvPos_eq_posPart (x : B) : qmvPos x = posPart x := rfl
@[simp, grind =] theorem qmvNegPart_eq_negPart (x : B) : qmvNegPart x = negPart x := rfl
@[simp, grind =] theorem qmvZero_eq_msZero : (qmvZero : B) = msZero := rfl
@[simp, grind =] theorem qmvOne_eq_msOne : (qmvOne : B) = msOne := rfl
@[simp, grind =] theorem qmvSup_eq_msSup (x y : B) : qmvSup x y = msSup x y := rfl
@[simp, grind =] theorem qmvInf_eq_msInf (x y : B) : qmvInf x y = msInf x y := rfl
@[simp, grind =] theorem qmvLe_iff_msLe (x y : B) : qmvLe x y ↔ msLe x y := by
  rw [qmvLe_def, msLe_def, qmvSup_eq_msSup, qmvAdd_eq_msAdd, qmvZero_eq_msZero, msAdd_zero]
@[simp] theorem isRegular_of_mvStar (x : B) : IsRegular x := msAdd_zero x
/-- Every `MVStarAlgebra` is a regular `QuasiMVStarAlgebra`. -/
theorem isRegularAlgebra_of_mvStar : IsRegularAlgebra B := isRegular_of_mvStar
end Bridge
end MVStarAlgebra

namespace QuasiMVStarAlgebra

/-- The regular subalgebra `R(A) = {x : A // IsRegular x}` of a quasi-MV* algebra `A`. -/
abbrev RegularSubalgebra (A : Type*) [QuasiMVStarAlgebra A] : Type _ := {x : A // IsRegular x}

section RegularSubalgebraAPI
variable {A : Type*} [QuasiMVStarAlgebra A]

private lemma regular_sup_eq {a b : A} (ha : IsRegular a) (hb : IsRegular b) :
    let pos (x : A) := qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) x)
    let neg (x : A) := qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne x)
    qmvAdd (qmvAdd (pos a) (pos (qmvAdd (qmvNeg (pos a)) (pos b))))
      (qmvAdd (neg a) (pos (qmvAdd (qmvNeg (neg a)) (neg b)))) = qmvSup a b := by
  dsimp only
  rw [← qmvPos_of_isRegular ha, ← qmvPos_of_isRegular hb, ← qmvNegPart_of_isRegular ha,
    ← qmvNegPart_of_isRegular hb, ← qmvPos_of_isRegular (isRegular_qmvAdd _ _),
    ← qmvPos_of_isRegular (isRegular_qmvAdd _ _), qmvSup_def]

/-- Canonical `MVStarAlgebra` structure on the regular subalgebra `R(A)`. -/
instance instMVStarAlgebraRegularSubalgebra : MVStarAlgebra (RegularSubalgebra A) where
  msAdd x y := ⟨qmvAdd x.val y.val, isRegular_qmvAdd x.val y.val⟩
  msNeg x := ⟨qmvNeg x.val, isRegular_neg x.property⟩
  msZero := ⟨qmvZero, isRegular_qmvZero⟩; msOne := ⟨qmvOne, isRegular_qmvOne⟩
  msAdd_comm x y := Subtype.ext (qmvAdd_comm x.val y.val)
  msAdd_assoc_one x y z := Subtype.ext (qmvAdd_assoc_one x.val y.val z.val)
  msAdd_neg_self x := Subtype.ext (qmvAdd_neg_self x.val)
  msAdd_one_one x := Subtype.ext (qmvAdd_one_one x.val)
  msAdd_zero x := Subtype.ext x.property
  msNeg_msAdd x y := Subtype.ext (qmvNeg_qmvAdd x.val y.val)
  msNeg_msNeg x := Subtype.ext (qmvNeg_qmvNeg x.val)
  msAdd_eq_pos_neg x y := Subtype.ext <| by
    dsimp only; rw [← qmvPos_of_isRegular x.property, ← qmvPos_of_isRegular y.property,
      ← qmvNegPart_of_isRegular x.property, ← qmvNegPart_of_isRegular y.property]
    exact qmvAdd_eq_pos_neg x.val y.val
  pos_neg_add_add x y := Subtype.ext <| by
    dsimp only; rw [← qmvPos_of_isRegular (isRegular_qmvAdd (qmvNeg x.val) (qmvAdd x.val y.val)),
      qmvPos_neg_add_add x.val y.val, qmvPos_of_isRegular x.property,
      qmvPos_of_isRegular y.property]
  msSup_comm' x y := Subtype.ext <| by
    dsimp only
    rw [regular_sup_eq x.property y.property, regular_sup_eq y.property x.property, qmvSup_comm]
  msSup_assoc' x y z := Subtype.ext <| by
    dsimp only; rw [regular_sup_eq y.property z.property, regular_sup_eq x.property y.property,
      regular_sup_eq x.property (isRegular_qmvSup _ _),
      regular_sup_eq (isRegular_qmvSup _ _) z.property, qmvSup_assoc]
  msAdd_msSup' x y z := Subtype.ext <| by
    dsimp only; rw [regular_sup_eq y.property z.property,
      regular_sup_eq (isRegular_qmvAdd x.val y.val) (isRegular_qmvAdd x.val z.val),
      qmvAdd_qmvSup]

namespace RegularSubalgebra
open MVStarAlgebra
@[simp] theorem coe_msZero : (msZero : RegularSubalgebra A).val = qmvZero := rfl
@[simp] theorem coe_msOne : (msOne : RegularSubalgebra A).val = qmvOne := rfl
@[simp, grind =] theorem coe_msNeg (x : RegularSubalgebra A) :
    (msNeg x).val = qmvNeg x.val := rfl
@[simp, grind =] theorem coe_msAdd (x y : RegularSubalgebra A) :
    (msAdd x y).val = qmvAdd x.val y.val := rfl
@[simp, grind =] theorem coe_posPart (x : RegularSubalgebra A) :
    (posPart x).val = qmvPos x.val := (qmvPos_of_isRegular x.property).symm
@[simp, grind =] theorem coe_negPart (x : RegularSubalgebra A) :
    (negPart x).val = qmvNegPart x.val := (qmvNegPart_of_isRegular x.property).symm
@[simp, grind =] theorem coe_msSup (x y : RegularSubalgebra A) :
    (msSup x y).val = qmvSup x.val y.val := by
  simp only [msSup_def, coe_msAdd, coe_posPart, coe_negPart, coe_msNeg, qmvSup_def]
@[simp, grind =] theorem msLe_iff {x y : RegularSubalgebra A} : msLe x y ↔ qmvLe x.val y.val := by
  rw [msLe_def, Subtype.ext_iff, coe_msSup, qmvLe_def, y.property]
end RegularSubalgebra

/-- Equip a regular `QuasiMVStarAlgebra A` with its underlying `MVStarAlgebra` structure.
Kept as an explicit `def` to avoid typeclass cycles with `MVStarAlgebra.toQuasiMVStarAlgebra`. -/
@[instance_reducible]
def toMVStarAlgebraOfIsRegularAlgebra (h : IsRegularAlgebra A) : MVStarAlgebra A :=
  MVStarAlgebra.ofInjective (fun x : A ↦ (⟨x, h x⟩ : RegularSubalgebra A))
    (fun _ _ hxy ↦ congrArg Subtype.val hxy) qmvAdd qmvNeg qmvZero qmvOne
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Round-trip: converting a regular `QuasiMVStarAlgebra` to `MVStarAlgebra` and back yields the
original instance. -/
theorem toQuasiMVStarAlgebra_toMVStarAlgebraOfIsRegularAlgebra (h : IsRegularAlgebra A) :
    @MVStarAlgebra.toQuasiMVStarAlgebra A (toMVStarAlgebraOfIsRegularAlgebra h) = ‹_› :=
  ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ (qmvPos_of_isRegular (h x)).symm)
    (fun x ↦ (qmvNegPart_of_isRegular (h x)).symm) rfl rfl

end RegularSubalgebraAPI

/-- Round-trip: converting an `MVStarAlgebra` to `QuasiMVStarAlgebra` and back via regularity
yields the original `MVStarAlgebra` instance. -/
theorem toMVStarAlgebraOfIsRegularAlgebra_toQuasiMVStarAlgebra {B : Type*} [M : MVStarAlgebra B] :
    @toMVStarAlgebraOfIsRegularAlgebra B (MVStarAlgebra.toQuasiMVStarAlgebra B)
      MVStarAlgebra.isRegularAlgebra_of_mvStar = M :=
  MVStarAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

end QuasiMVStarAlgebra

/-! ### Section 4: Morphisms, Isomorphisms, Subalgebras, and Products -/

/-- Bundled quasi-MV* algebra homomorphism `f : A → B` preserving `0`, `1`, `-`, `⁺`, `⁻`, `⊕`. -/
structure QuasiMVStarHom (A B : Type*) [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B] where
  /-- Underlying function of a quasi-MV*-homomorphism. -/
  toFun : A → B
  /-- Preservation of `qmvZero`. -/
  map_qmvZero' : toFun QuasiMVStarAlgebra.qmvZero = QuasiMVStarAlgebra.qmvZero
  /-- Preservation of `qmvOne`. -/
  map_qmvOne' : toFun QuasiMVStarAlgebra.qmvOne = QuasiMVStarAlgebra.qmvOne
  /-- Preservation of `qmvNeg`. -/
  map_qmvNeg' (x : A) : toFun (QuasiMVStarAlgebra.qmvNeg x) = QuasiMVStarAlgebra.qmvNeg (toFun x)
  /-- Preservation of `qmvPos`. -/
  map_qmvPos' (x : A) : toFun (QuasiMVStarAlgebra.qmvPos x) = QuasiMVStarAlgebra.qmvPos (toFun x)
  /-- Preservation of `qmvNegPart`. -/
  map_qmvNegPart' (x : A) :
    toFun (QuasiMVStarAlgebra.qmvNegPart x) = QuasiMVStarAlgebra.qmvNegPart (toFun x)
  /-- Preservation of `qmvAdd`. -/
  map_qmvAdd' (x y : A) :
    toFun (QuasiMVStarAlgebra.qmvAdd x y) = QuasiMVStarAlgebra.qmvAdd (toFun x) (toFun y)

namespace QuasiMVStarHom
open QuasiMVStarAlgebra
variable {A B C D : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]
  [QuasiMVStarAlgebra C] [QuasiMVStarAlgebra D]

/-- Function coercion for bundled quasi-MV*-homomorphisms. -/
instance instFunLike : FunLike (QuasiMVStarHom A B) A B :=
  ⟨QuasiMVStarHom.toFun, fun | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl => rfl⟩
@[simp] theorem toFun_eq_coe (f : QuasiMVStarHom A B) : f.toFun = f := rfl
@[simp] theorem coe_mk (f : A → B) (h0 h1 hn hp hnp ha) :
    ⇑(⟨f, h0, h1, hn, hp, hnp, ha⟩ : QuasiMVStarHom A B) = f := rfl
/-- Two quasi-MV*-homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : QuasiMVStarHom A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
section MapAPI
variable (f : QuasiMVStarHom A B) (x y : A)
@[simp, grind =] theorem map_qmvZero : f qmvZero = qmvZero := f.map_qmvZero'
@[simp, grind =] theorem map_qmvOne : f qmvOne = qmvOne := f.map_qmvOne'
@[simp, grind =] theorem map_qmvNeg : f (qmvNeg x) = qmvNeg (f x) := f.map_qmvNeg' x
@[simp, grind =] theorem map_qmvPos : f (qmvPos x) = qmvPos (f x) := f.map_qmvPos' x
@[simp, grind =] theorem map_qmvNegPart : f (qmvNegPart x) = qmvNegPart (f x) := f.map_qmvNegPart' x
@[simp, grind =] theorem map_qmvAdd : f (qmvAdd x y) = qmvAdd (f x) (f y) := f.map_qmvAdd' x y
@[simp, grind =] theorem map_qmvSup : f (qmvSup x y) = qmvSup (f x) (f y) := by simp [qmvSup_def]
@[simp, grind =] theorem map_qmvInf : f (qmvInf x y) = qmvInf (f x) (f y) := by simp [qmvInf_def]
end MapAPI
/-- Every quasi-MV*-homomorphism is monotone with respect to `qmvLe`. -/
theorem map_qmvLe (f : QuasiMVStarHom A B) {x y : A} (h : qmvLe x y) : qmvLe (f x) (f y) := by
  rw [qmvLe_def] at h ⊢; rw [← f.map_qmvSup, h, f.map_qmvAdd, f.map_qmvZero]
/-- Every quasi-MV*-homomorphism preserves regular elements. -/
theorem map_isRegular (f : QuasiMVStarHom A B) {x : A} (hx : IsRegular x) : IsRegular (f x) := by
  rw [isRegular_def] at hx ⊢; rw [← f.map_qmvZero, ← f.map_qmvAdd, hx]
variable (A) in
/-- Identity quasi-MV*-homomorphism on `A`. -/
protected def id : QuasiMVStarHom A A :=
  ⟨_root_.id, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- `QuasiMVStarHom A A` is inhabited by `QuasiMVStarHom.id A`. -/
instance instInhabited : Inhabited (QuasiMVStarHom A A) := ⟨QuasiMVStarHom.id A⟩
@[simp, grind =] theorem coe_id : ⇑(QuasiMVStarHom.id A) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : A) : QuasiMVStarHom.id A x = x := rfl
/-- Composition of quasi-MV*-homomorphisms. -/
def comp (g : QuasiMVStarHom B C) (f : QuasiMVStarHom A B) : QuasiMVStarHom A C :=
  ⟨fun x ↦ g (f x), by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp⟩
@[simp, grind =] theorem coe_comp (g : QuasiMVStarHom B C) (f : QuasiMVStarHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] theorem comp_apply (g : QuasiMVStarHom B C) (f : QuasiMVStarHom A B) (x : A) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =] theorem comp_assoc (h : QuasiMVStarHom C D) (g : QuasiMVStarHom B C)
    (f : QuasiMVStarHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp, grind =] theorem comp_id (f : QuasiMVStarHom A B) : f.comp (QuasiMVStarHom.id A) = f := rfl
@[simp, grind =] theorem id_comp (f : QuasiMVStarHom A B) : (QuasiMVStarHom.id B).comp f = f := rfl
end QuasiMVStarHom

/-- View an `MVStarHom` as a `QuasiMVStarHom`. -/
def MVStarHom.toQuasiMVStarHom {B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C]
    (f : MVStarHom B C) : QuasiMVStarHom B C :=
  ⟨f, f.map_msZero, f.map_msOne, f.map_msNeg, f.map_posPart, f.map_negPart, f.map_msAdd⟩
@[simp, grind =] theorem MVStarHom.coe_toQuasiMVStarHom {B C : Type*} [MVStarAlgebra B]
    [MVStarAlgebra C] (f : MVStarHom B C) : ⇑f.toQuasiMVStarHom = f := rfl

namespace QuasiMVStarAlgebra
section RegularHom
variable (A : Type*) [QuasiMVStarAlgebra A]
/-- Canonical surjective projection homomorphism `x ↦ ⟨x ⊕ 0, ...⟩` onto `R(A)`. -/
def regProjHom : QuasiMVStarHom A (RegularSubalgebra A) where
  toFun x := ⟨qmvAdd x qmvZero, isRegular_qmvAdd x qmvZero⟩
  map_qmvZero' := Subtype.ext qmvZero_qmvAdd_qmvZero
  map_qmvOne' := Subtype.ext qmvOne_qmvAdd_qmvZero
  map_qmvNeg' x := Subtype.ext (qmvNeg_qmvAdd_qmvZero x)
  map_qmvPos' x := Subtype.ext <| by
    change qmvAdd (qmvPos x) qmvZero = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) (qmvAdd x qmvZero))
    rw [qmvAdd_zero_right, qmvPos_add_zero, qmvPos_add_zero_eq]
  map_qmvNegPart' x := Subtype.ext <| by
    change qmvAdd (qmvNegPart x) qmvZero = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne (qmvAdd x qmvZero))
    rw [qmvAdd_zero_right, qmvNegPart_add_zero, qmvNegPart_add_zero_eq]
  map_qmvAdd' x y := Subtype.ext <| by
    change qmvAdd (qmvAdd x y) qmvZero = qmvAdd (qmvAdd x qmvZero) (qmvAdd y qmvZero)
    rw [qmvAdd_add_zero, qmvAdd_zero_both]
/-- Canonical inclusion homomorphism `R(A) → A` of the regular subalgebra. -/
def regInclHom : QuasiMVStarHom (RegularSubalgebra A) A where
  toFun := Subtype.val; map_qmvZero' := rfl; map_qmvOne' := rfl; map_qmvNeg' _ := rfl
  map_qmvPos' x := (qmvPos_of_isRegular x.property).symm
  map_qmvNegPart' x := (qmvNegPart_of_isRegular x.property).symm; map_qmvAdd' _ _ := rfl
@[simp, grind =] theorem coe_regProjHom (x : A) :
    ((regProjHom A x : RegularSubalgebra A) : A) = qmvAdd x qmvZero := rfl
@[simp, grind =] theorem coe_regInclHom : ⇑(regInclHom A) = Subtype.val := rfl
@[simp, grind =] theorem regProjHom_comp_regInclHom :
    (regProjHom A).comp (regInclHom A) = QuasiMVStarHom.id (RegularSubalgebra A) := by
  ext x; exact x.property
/-- `regProjHom` is surjective onto `RegularSubalgebra A`. -/
theorem regProjHom_surjective : Function.Surjective (regProjHom A) := fun r ↦
  ⟨r.val, Subtype.ext r.property⟩
end RegularHom
end QuasiMVStarAlgebra

/-- Bundled quasi-MV* algebra isomorphism `A ≃ B` preserving `0`, `1`, `-`, `⁺`, `⁻`, and `⊕`. -/
structure QuasiMVStarEquiv (A B : Type*) [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]
    extends A ≃ B where
  /-- Preservation of `qmvZero`. -/
  map_qmvZero' : toFun QuasiMVStarAlgebra.qmvZero = QuasiMVStarAlgebra.qmvZero
  /-- Preservation of `qmvOne`. -/
  map_qmvOne' : toFun QuasiMVStarAlgebra.qmvOne = QuasiMVStarAlgebra.qmvOne
  /-- Preservation of `qmvNeg`. -/
  map_qmvNeg' (x : A) : toFun (QuasiMVStarAlgebra.qmvNeg x) = QuasiMVStarAlgebra.qmvNeg (toFun x)
  /-- Preservation of `qmvPos`. -/
  map_qmvPos' (x : A) : toFun (QuasiMVStarAlgebra.qmvPos x) = QuasiMVStarAlgebra.qmvPos (toFun x)
  /-- Preservation of `qmvNegPart`. -/
  map_qmvNegPart' (x : A) :
    toFun (QuasiMVStarAlgebra.qmvNegPart x) = QuasiMVStarAlgebra.qmvNegPart (toFun x)
  /-- Preservation of `qmvAdd`. -/
  map_qmvAdd' (x y : A) :
    toFun (QuasiMVStarAlgebra.qmvAdd x y) = QuasiMVStarAlgebra.qmvAdd (toFun x) (toFun y)

namespace QuasiMVStarEquiv
open QuasiMVStarAlgebra
variable {A B C : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B] [QuasiMVStarAlgebra C]

/-- `EquivLike` instance for bundled quasi-MV*-isomorphisms. -/
instance instEquivLike : EquivLike (QuasiMVStarEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk _ _ _ _ _ _ _ => cases e₂ with | mk _ _ _ _ _ _ _ =>
    congr; exact Equiv.coe_fn_injective h₁
@[simp] theorem coe_toEquiv (e : QuasiMVStarEquiv A B) : ⇑e.toEquiv = e := rfl
/-- Two quasi-MV*-isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : QuasiMVStarEquiv A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `QuasiMVStarHom` of a `QuasiMVStarEquiv`. -/
def toQuasiMVStarHom (e : QuasiMVStarEquiv A B) : QuasiMVStarHom A B :=
  ⟨e.toFun, e.map_qmvZero', e.map_qmvOne', e.map_qmvNeg', e.map_qmvPos', e.map_qmvNegPart',
    e.map_qmvAdd'⟩
section EquivAPI
variable (e : QuasiMVStarEquiv A B) (x y : A)
@[simp, grind =] theorem coe_toQuasiMVStarHom : ⇑e.toQuasiMVStarHom = e := rfl
@[simp, grind =] theorem map_qmvZero : e qmvZero = qmvZero := e.map_qmvZero'
@[simp, grind =] theorem map_qmvOne : e qmvOne = qmvOne := e.map_qmvOne'
@[simp, grind =] theorem map_qmvNeg : e (qmvNeg x) = qmvNeg (e x) := e.map_qmvNeg' x
@[simp, grind =] theorem map_qmvPos : e (qmvPos x) = qmvPos (e x) := e.map_qmvPos' x
@[simp, grind =] theorem map_qmvNegPart : e (qmvNegPart x) = qmvNegPart (e x) := e.map_qmvNegPart' x
@[simp, grind =] theorem map_qmvAdd : e (qmvAdd x y) = qmvAdd (e x) (e y) := e.map_qmvAdd' x y
@[simp, grind =] theorem map_qmvSup : e (qmvSup x y) = qmvSup (e x) (e y) :=
  e.toQuasiMVStarHom.map_qmvSup x y
@[simp, grind =] theorem map_qmvInf : e (qmvInf x y) = qmvInf (e x) (e y) :=
  e.toQuasiMVStarHom.map_qmvInf x y
end EquivAPI
variable (A) in
/-- Reflexive quasi-MV*-isomorphism. -/
protected def refl : QuasiMVStarEquiv A A :=
  ⟨Equiv.refl A, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (x : A) : QuasiMVStarEquiv.refl A x = x := rfl
/-- Inverse of a quasi-MV*-isomorphism. -/
def symm (e : QuasiMVStarEquiv A B) : QuasiMVStarEquiv B A :=
  let map₁ {f : A → A} {g : B → B} (h : ∀ x, e.toFun (f x) = g (e.toFun x)) (y : B) :
      e.invFun (g y) = f (e.invFun y) :=
    e.toEquiv.injective
      ((e.right_inv (g y)).trans ((congrArg g (e.right_inv y).symm).trans (h _).symm))
  { toEquiv := e.toEquiv.symm
    map_qmvZero' := e.toEquiv.injective ((e.right_inv _).trans e.map_qmvZero'.symm)
    map_qmvOne' := e.toEquiv.injective ((e.right_inv _).trans e.map_qmvOne'.symm)
    map_qmvNeg' := map₁ e.map_qmvNeg'
    map_qmvPos' := map₁ e.map_qmvPos'
    map_qmvNegPart' := map₁ e.map_qmvNegPart'
    map_qmvAdd' y₁ y₂ := e.toEquiv.injective <| by
      change e.toFun (e.invFun (qmvAdd y₁ y₂)) = e.toFun (qmvAdd (e.invFun y₁) (e.invFun y₂))
      rw [e.right_inv, e.map_qmvAdd', e.right_inv, e.right_inv] }
@[simp, grind =] theorem symm_symm (e : QuasiMVStarEquiv A B) : e.symm.symm = e := rfl
@[simp, grind =] theorem apply_symm_apply (e : QuasiMVStarEquiv A B) (y : B) :
    e (e.symm y) = y := e.right_inv y
@[simp, grind =] theorem symm_apply_apply (e : QuasiMVStarEquiv A B) (x : A) :
    e.symm (e x) = x := e.left_inv x
/-- Composition (transitivity) of quasi-MV*-isomorphisms. -/
def trans (e₁ : QuasiMVStarEquiv A B) (e₂ : QuasiMVStarEquiv B C) : QuasiMVStarEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_qmvZero' := by simp [e₁.map_qmvZero, e₂.map_qmvZero]
  map_qmvOne' := by simp [e₁.map_qmvOne, e₂.map_qmvOne]
  map_qmvNeg' x := by simp [e₁.map_qmvNeg, e₂.map_qmvNeg]
  map_qmvPos' x := by simp [e₁.map_qmvPos, e₂.map_qmvPos]
  map_qmvNegPart' x := by simp [e₁.map_qmvNegPart, e₂.map_qmvNegPart]
  map_qmvAdd' x y := by simp [e₁.map_qmvAdd, e₂.map_qmvAdd]
@[simp, grind =] theorem trans_apply (e₁ : QuasiMVStarEquiv A B) (e₂ : QuasiMVStarEquiv B C)
    (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl
/-- Construct a `QuasiMVStarEquiv` from a bijective `QuasiMVStarHom`. -/
noncomputable def ofBijective (f : QuasiMVStarHom A B) (hf : Function.Bijective f) :
    QuasiMVStarEquiv A B :=
  ⟨Equiv.ofBijective f hf, f.map_qmvZero, f.map_qmvOne, f.map_qmvNeg, f.map_qmvPos,
    f.map_qmvNegPart, f.map_qmvAdd⟩
@[simp, grind =] theorem ofBijective_apply (f : QuasiMVStarHom A B) (hf : Function.Bijective f)
    (x : A) : ofBijective f hf x = f x := rfl
/-- Isomorphisms preserve and reflect `IsRegularAlgebra`. -/
theorem isRegularAlgebra_iff (e : QuasiMVStarEquiv A B) : IsRegularAlgebra A ↔ IsRegularAlgebra B :=
  ⟨fun h y ↦ by simpa using e.toQuasiMVStarHom.map_isRegular (h (e.symm y)),
    fun h x ↦ by simpa using e.symm.toQuasiMVStarHom.map_isRegular (h (e x))⟩
/-- Isomorphisms preserve and reflect `IsFlat`. -/
theorem isFlat_iff (e : QuasiMVStarEquiv A B) : IsFlat A ↔ IsFlat B :=
  ⟨fun h ↦ by rw [isFlat_def, ← e.map_qmvZero, ← e.map_qmvOne, h],
    fun h ↦ by rw [isFlat_def, ← e.symm.map_qmvZero, ← e.symm.map_qmvOne, h]⟩
end QuasiMVStarEquiv

/-- View an `MVStarEquiv` as a `QuasiMVStarEquiv`. -/
def MVStarEquiv.toQuasiMVStarEquiv {B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C]
    (e : MVStarEquiv B C) : QuasiMVStarEquiv B C :=
  ⟨e.toEquiv, e.map_msZero, e.map_msOne, e.map_msNeg, e.map_posPart, e.map_negPart, e.map_msAdd⟩
@[simp, grind =] theorem MVStarEquiv.coe_toQuasiMVStarEquiv {B C : Type*} [MVStarAlgebra B]
    [MVStarAlgebra C] (e : MVStarEquiv B C) : ⇑e.toQuasiMVStarEquiv = e := rfl

/-- A subalgebra of a quasi-MV* algebra `A`: a subset closed under `0`, `1`, `-`, `⁺`, `⁻`, `⊕`. -/
structure QuasiMVStarSubalgebra (A : Type*) [QuasiMVStarAlgebra A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Containment of `0`. -/
  qmvZero_mem' : QuasiMVStarAlgebra.qmvZero ∈ carrier
  /-- Containment of `1`. -/
  qmvOne_mem' : QuasiMVStarAlgebra.qmvOne ∈ carrier
  /-- Closure under `qmvNeg`. -/
  qmvNeg_mem' {x : A} : x ∈ carrier → QuasiMVStarAlgebra.qmvNeg x ∈ carrier
  /-- Closure under `qmvPos`. -/
  qmvPos_mem' {x : A} : x ∈ carrier → QuasiMVStarAlgebra.qmvPos x ∈ carrier
  /-- Closure under `qmvNegPart`. -/
  qmvNegPart_mem' {x : A} : x ∈ carrier → QuasiMVStarAlgebra.qmvNegPart x ∈ carrier
  /-- Closure under `qmvAdd`. -/
  qmvAdd_mem' {x y : A} :
    x ∈ carrier → y ∈ carrier → QuasiMVStarAlgebra.qmvAdd x y ∈ carrier

namespace QuasiMVStarSubalgebra
open QuasiMVStarAlgebra
variable {A B : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]

/-- `SetLike` instance for `QuasiMVStarSubalgebra A`. -/
instance instSetLike : SetLike (QuasiMVStarSubalgebra A) A where
  coe S := S.carrier; coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr
/-- Two quasi-MV*-subalgebras are equal iff they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : QuasiMVStarSubalgebra A} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
section Mem
variable (S : QuasiMVStarSubalgebra A) {x y : A}
theorem qmvZero_mem : qmvZero ∈ S := S.qmvZero_mem'
theorem qmvOne_mem : qmvOne ∈ S := S.qmvOne_mem'
theorem qmvNeg_mem (hx : x ∈ S) : qmvNeg x ∈ S := S.qmvNeg_mem' hx
theorem qmvPos_mem (hx : x ∈ S) : qmvPos x ∈ S := S.qmvPos_mem' hx
theorem qmvNegPart_mem (hx : x ∈ S) : qmvNegPart x ∈ S := S.qmvNegPart_mem' hx
theorem qmvAdd_mem (hx : x ∈ S) (hy : y ∈ S) : qmvAdd x y ∈ S := S.qmvAdd_mem' hx hy
/-- Induced `QuasiMVStarAlgebra` instance on the subtype `S` of a `QuasiMVStarSubalgebra A`. -/
instance instQuasiMVStarAlgebraSubtype : QuasiMVStarAlgebra S :=
  ofInjective Subtype.val Subtype.val_injective
    (fun x y ↦ ⟨qmvAdd x.val y.val, S.qmvAdd_mem x.property y.property⟩)
    (fun x ↦ ⟨qmvNeg x.val, S.qmvNeg_mem x.property⟩)
    (fun x ↦ ⟨qmvPos x.val, S.qmvPos_mem x.property⟩)
    (fun x ↦ ⟨qmvNegPart x.val, S.qmvNegPart_mem x.property⟩)
    ⟨qmvZero, S.qmvZero_mem⟩ ⟨qmvOne, S.qmvOne_mem⟩
    rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Canonical inclusion homomorphism `S → A` of a quasi-MV*-subalgebra. -/
def subtypeHom : QuasiMVStarHom S A :=
  ⟨Subtype.val, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem coe_subtypeHom : ⇑S.subtypeHom = Subtype.val := rfl
end Mem
/-- Image subalgebra `range f` of a quasi-MV*-homomorphism `f : A → B`. -/
def range (f : QuasiMVStarHom A B) : QuasiMVStarSubalgebra B where
  carrier := Set.range f
  qmvZero_mem' := ⟨qmvZero, f.map_qmvZero⟩; qmvOne_mem' := ⟨qmvOne, f.map_qmvOne⟩
  qmvNeg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨qmvNeg x, f.map_qmvNeg x⟩
  qmvPos_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨qmvPos x, f.map_qmvPos x⟩
  qmvNegPart_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨qmvNegPart x, f.map_qmvNegPart x⟩
  qmvAdd_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨qmvAdd x y, f.map_qmvAdd x y⟩
@[simp, grind =] theorem mem_range (f : QuasiMVStarHom A B) (y : B) :
    y ∈ range f ↔ ∃ x : A, f x = y := Iff.rfl
variable (A) in
/-- The set `R(A)` of regular elements packaged as a `QuasiMVStarSubalgebra A`. -/
def regular : QuasiMVStarSubalgebra A where
  carrier := regularSet A; qmvZero_mem' := isRegular_qmvZero; qmvOne_mem' := isRegular_qmvOne
  qmvNeg_mem' := isRegular_neg; qmvPos_mem' := isRegular_qmvPos_of_isRegular
  qmvNegPart_mem' := isRegular_qmvNegPart_of_isRegular; qmvAdd_mem' _ _ := isRegular_qmvAdd _ _
@[simp, grind =] theorem mem_regular_iff (x : A) : x ∈ regular A ↔ IsRegular x := Iff.rfl
end QuasiMVStarSubalgebra

section Products
open QuasiMVStarAlgebra

/-- Coordinatewise `QuasiMVStarAlgebra` instance on binary products `A × B`. -/
instance Prod.instQuasiMVStarAlgebra {A B : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B] :
    QuasiMVStarAlgebra (A × B) where
  qmvAdd p q := (qmvAdd p.1 q.1, qmvAdd p.2 q.2); qmvNeg p := (qmvNeg p.1, qmvNeg p.2)
  qmvPos p := (qmvPos p.1, qmvPos p.2); qmvNegPart p := (qmvNegPart p.1, qmvNegPart p.2)
  qmvZero := (qmvZero, qmvZero); qmvOne := (qmvOne, qmvOne)
  qmvAdd_comm _ _ := Prod.ext (qmvAdd_comm _ _) (qmvAdd_comm _ _)
  qmvAdd_assoc_one _ _ _ := Prod.ext (qmvAdd_assoc_one _ _ _) (qmvAdd_assoc_one _ _ _)
  qmvAdd_one_one _ := Prod.ext (qmvAdd_one_one _) (qmvAdd_one_one _)
  qmvAdd_add_zero _ _ := Prod.ext (qmvAdd_add_zero _ _) (qmvAdd_add_zero _ _)
  qmvPos_add_zero _ := Prod.ext (qmvPos_add_zero _) (qmvPos_add_zero _)
  qmvPos_add_zero_eq _ := Prod.ext (qmvPos_add_zero_eq _) (qmvPos_add_zero_eq _)
  qmvNegPart_add_zero _ := Prod.ext (qmvNegPart_add_zero _) (qmvNegPart_add_zero _)
  qmvNegPart_add_zero_eq _ := Prod.ext (qmvNegPart_add_zero_eq _) (qmvNegPart_add_zero_eq _)
  qmvAdd_eq_pos_neg _ _ := Prod.ext (qmvAdd_eq_pos_neg _ _) (qmvAdd_eq_pos_neg _ _)
  qmvZero_eq_neg := Prod.ext qmvZero_eq_neg qmvZero_eq_neg
  qmvAdd_neg_self _ := Prod.ext (qmvAdd_neg_self _) (qmvAdd_neg_self _)
  qmvNeg_qmvAdd _ _ := Prod.ext (qmvNeg_qmvAdd _ _) (qmvNeg_qmvAdd _ _)
  qmvNeg_qmvNeg _ := Prod.ext (qmvNeg_qmvNeg _) (qmvNeg_qmvNeg _)
  qmvPos_neg_add_add _ _ := Prod.ext (qmvPos_neg_add_add _ _) (qmvPos_neg_add_add _ _)
  qmvSup_comm' _ _ := Prod.ext (qmvSup_comm' _ _) (qmvSup_comm' _ _)
  qmvSup_assoc' _ _ _ := Prod.ext (qmvSup_assoc' _ _ _) (qmvSup_assoc' _ _ _)
  qmvAdd_qmvSup' _ _ _ := Prod.ext (qmvAdd_qmvSup' _ _ _) (qmvAdd_qmvSup' _ _ _)

/-- Coordinatewise `QuasiMVStarAlgebra` instance on dependent products `∀ i, A i`. -/
instance Pi.instQuasiMVStarAlgebra {ι : Type*} {A : ι → Type*} [∀ i, QuasiMVStarAlgebra (A i)] :
    QuasiMVStarAlgebra (∀ i, A i) where
  qmvAdd f g i := qmvAdd (f i) (g i); qmvNeg f i := qmvNeg (f i)
  qmvPos f i := qmvPos (f i); qmvNegPart f i := qmvNegPart (f i)
  qmvZero _ := qmvZero; qmvOne _ := qmvOne
  qmvAdd_comm _ _ := funext fun _ ↦ qmvAdd_comm _ _
  qmvAdd_assoc_one _ _ _ := funext fun _ ↦ qmvAdd_assoc_one _ _ _
  qmvAdd_one_one _ := funext fun _ ↦ qmvAdd_one_one _
  qmvAdd_add_zero _ _ := funext fun _ ↦ qmvAdd_add_zero _ _
  qmvPos_add_zero _ := funext fun _ ↦ qmvPos_add_zero _
  qmvPos_add_zero_eq _ := funext fun _ ↦ qmvPos_add_zero_eq _
  qmvNegPart_add_zero _ := funext fun _ ↦ qmvNegPart_add_zero _
  qmvNegPart_add_zero_eq _ := funext fun _ ↦ qmvNegPart_add_zero_eq _
  qmvAdd_eq_pos_neg _ _ := funext fun _ ↦ qmvAdd_eq_pos_neg _ _
  qmvZero_eq_neg := funext fun _ ↦ qmvZero_eq_neg
  qmvAdd_neg_self _ := funext fun _ ↦ qmvAdd_neg_self _
  qmvNeg_qmvAdd _ _ := funext fun _ ↦ qmvNeg_qmvAdd _ _
  qmvNeg_qmvNeg _ := funext fun _ ↦ qmvNeg_qmvNeg _
  qmvPos_neg_add_add _ _ := funext fun _ ↦ qmvPos_neg_add_add _ _
  qmvSup_comm' _ _ := funext fun _ ↦ qmvSup_comm' _ _
  qmvSup_assoc' _ _ _ := funext fun _ ↦ qmvSup_assoc' _ _ _
  qmvAdd_qmvSup' _ _ _ := funext fun _ ↦ qmvAdd_qmvSup' _ _ _

/-- Universe-lifted `QuasiMVStarAlgebra` instance on `ULift A`. -/
instance ULift.instQuasiMVStarAlgebra {A : Type*} [QuasiMVStarAlgebra A] :
    QuasiMVStarAlgebra (ULift A) :=
  ofInjective ULift.down ULift.down_injective
    (fun x y ↦ ULift.up (qmvAdd x.down y.down)) (fun x ↦ ULift.up (qmvNeg x.down))
    (fun x ↦ ULift.up (qmvPos x.down)) (fun x ↦ ULift.up (qmvNegPart x.down))
    (ULift.up qmvZero) (ULift.up qmvOne)
    rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pairing of two quasi-MV*-homomorphisms `f : A → B` and `g : A → C` into `B × C`. -/
def QuasiMVStarHom.prod {A B C : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]
    [QuasiMVStarAlgebra C] (f : QuasiMVStarHom A B) (g : QuasiMVStarHom A C) :
    QuasiMVStarHom A (B × C) :=
  ⟨fun x ↦ (f x, g x), Prod.ext f.map_qmvZero g.map_qmvZero, Prod.ext f.map_qmvOne g.map_qmvOne,
    fun x ↦ Prod.ext (f.map_qmvNeg x) (g.map_qmvNeg x),
    fun x ↦ Prod.ext (f.map_qmvPos x) (g.map_qmvPos x),
    fun x ↦ Prod.ext (f.map_qmvNegPart x) (g.map_qmvNegPart x),
    fun x y ↦ Prod.ext (f.map_qmvAdd x y) (g.map_qmvAdd x y)⟩
@[simp, grind =] theorem QuasiMVStarHom.prod_apply {A B C : Type*} [QuasiMVStarAlgebra A]
    [QuasiMVStarAlgebra B] [QuasiMVStarAlgebra C] (f : QuasiMVStarHom A B)
    (g : QuasiMVStarHom A C) (x : A) : f.prod g x = (f x, g x) := rfl

end Products

/-! ### Section 5: Syntactic Terms `QuasiMVStarTerm` -/

/-- Free algebraic terms in the quasi-MV* signature `(⊕, -, ⁺, ⁻, 0, 1)` over variables `V`. -/
inductive QuasiMVStarTerm (V : Type*) : Type _ where
  /-- Variable `x ∈ V`. -/ | var (x : V) : QuasiMVStarTerm V
  /-- Constant `0`. -/ | zero : QuasiMVStarTerm V
  /-- Constant `1`. -/ | one : QuasiMVStarTerm V
  /-- Unary negation `-t`. -/ | neg (t : QuasiMVStarTerm V) : QuasiMVStarTerm V
  /-- Unary positive part `t⁺`. -/ | pos (t : QuasiMVStarTerm V) : QuasiMVStarTerm V
  /-- Unary negative part `t⁻`. -/ | negPart (t : QuasiMVStarTerm V) : QuasiMVStarTerm V
  /-- Binary addition `t₁ ⊕ t₂`. -/ | add (t₁ t₂ : QuasiMVStarTerm V) : QuasiMVStarTerm V
  deriving DecidableEq

namespace QuasiMVStarTerm
/-- Syntactic derived join `t₁ ∨ t₂`. -/
def sup {V : Type*} (p q : QuasiMVStarTerm V) : QuasiMVStarTerm V :=
  .add (.add p.pos (.pos (.add p.pos.neg q.pos)))
    (.add p.negPart (.pos (.add p.negPart.neg q.negPart)))
theorem sup_def {V : Type*} (p q : QuasiMVStarTerm V) :
    sup p q = .add (.add p.pos (.pos (.add p.pos.neg q.pos)))
      (.add p.negPart (.pos (.add p.negPart.neg q.negPart))) := rfl

section EvalOps
variable {V α : Type*} (a : α → α → α) (n p np : α → α) (z o : α) (v : V → α)
/-- Generic evaluation of a `QuasiMVStarTerm V` using raw operations `(a, n, p, np, z, o)`. -/
def evalOps : QuasiMVStarTerm V → α
  | .var x => v x | .zero => z | .one => o | .neg t => n (evalOps t)
  | .pos t => p (evalOps t) | .negPart t => np (evalOps t)
  | .add t₁ t₂ => a (evalOps t₁) (evalOps t₂)
section Simp
variable (t t₁ t₂ : QuasiMVStarTerm V)
@[simp, grind =] theorem evalOps_var (x : V) : evalOps a n p np z o v (.var x) = v x := rfl
@[simp, grind =] theorem evalOps_zero : evalOps a n p np z o v .zero = z := rfl
@[simp, grind =] theorem evalOps_one : evalOps a n p np z o v .one = o := rfl
@[simp, grind =] theorem evalOps_neg :
    evalOps a n p np z o v (.neg t) = n (evalOps a n p np z o v t) := rfl
@[simp, grind =] theorem evalOps_pos :
    evalOps a n p np z o v (.pos t) = p (evalOps a n p np z o v t) := rfl
@[simp, grind =] theorem evalOps_negPart :
    evalOps a n p np z o v (.negPart t) = np (evalOps a n p np z o v t) := rfl
@[simp, grind =] theorem evalOps_add :
    evalOps a n p np z o v (.add t₁ t₂) =
      a (evalOps a n p np z o v t₁) (evalOps a n p np z o v t₂) := rfl
end Simp
end EvalOps

section Eval
open QuasiMVStarAlgebra
variable {V A : Type*} [QuasiMVStarAlgebra A] (v : V → A)
/-- Evaluation of a `QuasiMVStarTerm V` in a `QuasiMVStarAlgebra A` under valuation `v`. -/
def eval (t : QuasiMVStarTerm V) : A := evalOps qmvAdd qmvNeg qmvPos qmvNegPart qmvZero qmvOne v t
theorem eval_def (t : QuasiMVStarTerm V) :
    eval v t = evalOps qmvAdd qmvNeg qmvPos qmvNegPart qmvZero qmvOne v t := rfl
section SimpEval
variable (p q : QuasiMVStarTerm V)
@[simp, grind =] theorem eval_var (x : V) : eval v (.var x) = v x := rfl
@[simp, grind =] theorem eval_zero : eval v .zero = qmvZero := rfl
@[simp, grind =] theorem eval_one : eval v .one = qmvOne := rfl
@[simp, grind =] theorem eval_neg : eval v (.neg p) = qmvNeg (eval v p) := rfl
@[simp, grind =] theorem eval_pos : eval v (.pos p) = qmvPos (eval v p) := rfl
@[simp, grind =] theorem eval_negPart : eval v (.negPart p) = qmvNegPart (eval v p) := rfl
@[simp, grind =] theorem eval_add : eval v (.add p q) = qmvAdd (eval v p) (eval v q) := rfl
@[simp, grind =] theorem eval_sup : eval v (p.sup q) = qmvSup (eval v p) (eval v q) := rfl
end SimpEval
end Eval

section BindMap
variable {V W U : Type*}
/-- Simultaneous substitution of terms `σ : V → QuasiMVStarTerm W` into a term. -/
def bind (σ : V → QuasiMVStarTerm W) : QuasiMVStarTerm V → QuasiMVStarTerm W
  | .var x => σ x | .zero => .zero | .one => .one | .neg p => .neg (bind σ p)
  | .pos p => .pos (bind σ p) | .negPart p => .negPart (bind σ p)
  | .add p q => .add (bind σ p) (bind σ q)
section BindSimp
variable (σ : V → QuasiMVStarTerm W) (p q : QuasiMVStarTerm V)
@[simp, grind =] theorem bind_var (x : V) : bind σ (.var x) = σ x := rfl
@[simp, grind =] theorem bind_zero : bind σ .zero = .zero := rfl
@[simp, grind =] theorem bind_one : bind σ .one = .one := rfl
@[simp, grind =] theorem bind_neg : bind σ (.neg p) = .neg (bind σ p) := rfl
@[simp, grind =] theorem bind_pos : bind σ (.pos p) = .pos (bind σ p) := rfl
@[simp, grind =] theorem bind_negPart : bind σ (.negPart p) = .negPart (bind σ p) := rfl
@[simp, grind =] theorem bind_add : bind σ (.add p q) = .add (bind σ p) (bind σ q) := rfl
@[simp, grind =] theorem bind_sup : bind σ (p.sup q) = (bind σ p).sup (bind σ q) := rfl
end BindSimp
@[simp, grind =] theorem bind_id (t : QuasiMVStarTerm V) : bind .var t = t := by
  induction t with | var _ | zero | one => rfl | neg _ ih | pos _ ih | negPart _ ih => simp [ih]
                   | add _ _ h1 h2 => simp [h1, h2]
/-- Associativity of simultaneous substitution. -/
theorem bind_bind (τ : W → QuasiMVStarTerm U) (σ : V → QuasiMVStarTerm W)
    (t : QuasiMVStarTerm V) : bind τ (bind σ t) = bind (fun x ↦ bind τ (σ x)) t := by
  induction t with | var _ | zero | one => rfl | neg _ ih | pos _ ih | negPart _ ih => simp [ih]
                   | add _ _ h1 h2 => simp [h1, h2]
/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) (t : QuasiMVStarTerm V) : QuasiMVStarTerm W := bind (fun x ↦ .var (f x)) t
theorem map_def (f : V → W) (t : QuasiMVStarTerm V) : map f t = bind (fun x ↦ .var (f x)) t := rfl
section MapSimp
variable (f : V → W) (p q : QuasiMVStarTerm V)
@[simp, grind =] theorem map_var (x : V) : map f (.var x) = .var (f x) := rfl
@[simp, grind =] theorem map_zero : map f .zero = .zero := rfl
@[simp, grind =] theorem map_one : map f .one = .one := rfl
@[simp, grind =] theorem map_neg : map f (.neg p) = .neg (map f p) := rfl
@[simp, grind =] theorem map_pos : map f (.pos p) = .pos (map f p) := rfl
@[simp, grind =] theorem map_negPart : map f (.negPart p) = .negPart (map f p) := rfl
@[simp, grind =] theorem map_add : map f (.add p q) = .add (map f p) (map f q) := rfl
end MapSimp
@[simp, grind =] theorem map_id (t : QuasiMVStarTerm V) : map _root_.id t = t := bind_id t
/-- Functoriality of variable renaming. -/
theorem map_comp (g : W → U) (f : V → W) (t : QuasiMVStarTerm V) :
    map (g ∘ f) t = map g (map f t) := by rw [map_def, map_def, map_def, bind_bind]; rfl
section EvalBind
variable {α : Type*} (a : α → α → α) (n p np : α → α) (z o : α) (v : W → α)
@[simp, grind =] theorem evalOps_bind (σ : V → QuasiMVStarTerm W) (t : QuasiMVStarTerm V) :
    evalOps a n p np z o v (bind σ t) =
      evalOps a n p np z o (fun x ↦ evalOps a n p np z o v (σ x)) t := by
  induction t with | var _ | zero | one => rfl | neg _ ih | pos _ ih | negPart _ ih => simp [ih]
                   | add _ _ h1 h2 => simp [h1, h2]
@[simp, grind =] theorem evalOps_map (f : V → W) (t : QuasiMVStarTerm V) :
    evalOps a n p np z o v (map f t) = evalOps a n p np z o (v ∘ f) t :=
  evalOps_bind a n p np z o v (fun x ↦ .var (f x)) t
end EvalBind
@[simp, grind =] theorem eval_bind {A : Type*} [QuasiMVStarAlgebra A] (v : W → A)
    (σ : V → QuasiMVStarTerm W) (t : QuasiMVStarTerm V) :
    eval v (bind σ t) = eval (fun x ↦ eval v (σ x)) t := evalOps_bind _ _ _ _ _ _ v σ t
@[simp, grind =] theorem eval_map {A : Type*} [QuasiMVStarAlgebra A] (v : W → A) (f : V → W)
    (t : QuasiMVStarTerm V) : eval v (map f t) = eval (v ∘ f) t := evalOps_map _ _ _ _ _ _ v f t
end BindMap
end QuasiMVStarTerm

/-- Quasi-MV* homomorphisms commute with term evaluation. -/
theorem QuasiMVStarHom.map_eval {V A B : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]
    (f : QuasiMVStarHom A B) (v : V → A) (t : QuasiMVStarTerm V) :
    f (QuasiMVStarTerm.eval v t) = QuasiMVStarTerm.eval (fun x ↦ f (v x)) t := by
  induction t with | var _ => rfl | zero => exact f.map_qmvZero | one => exact f.map_qmvOne
                   | neg _ ih | pos _ ih | negPart _ ih => simp [ih]
                   | add _ _ h1 h2 => simp [h1, h2]

/-! ### Section 6: Congruences, Quotients, and Canonical `μ`/`τ` Decomposition -/

/-- A congruence relation `θ` on a quasi-MV* algebra `A`: an equivalence relation compatible with
`qmvAdd`, `qmvNeg`, `qmvPos`, and `qmvNegPart`. -/
structure QuasiMVStarCon (A : Type*) [QuasiMVStarAlgebra A] extends Setoid A where
  /-- Compatibility with `qmvAdd`. -/
  add_compat' {x₁ y₁ x₂ y₂ : A} :
    r x₁ y₁ → r x₂ y₂ → r (QuasiMVStarAlgebra.qmvAdd x₁ x₂) (QuasiMVStarAlgebra.qmvAdd y₁ y₂)
  /-- Compatibility with `qmvNeg`. -/
  neg_compat' {x y : A} : r x y → r (QuasiMVStarAlgebra.qmvNeg x) (QuasiMVStarAlgebra.qmvNeg y)
  /-- Compatibility with `qmvPos`. -/
  pos_compat' {x y : A} : r x y → r (QuasiMVStarAlgebra.qmvPos x) (QuasiMVStarAlgebra.qmvPos y)
  /-- Compatibility with `qmvNegPart`. -/
  negPart_compat' {x y : A} :
    r x y → r (QuasiMVStarAlgebra.qmvNegPart x) (QuasiMVStarAlgebra.qmvNegPart y)

/-- Associated `Setoid A` of a congruence `θ`. -/
add_decl_doc QuasiMVStarCon.toSetoid

namespace QuasiMVStarCon
open QuasiMVStarAlgebra
open _root_.Quotient (inductionOn inductionOn₂ inductionOn₃)
variable {A B : Type*} [QuasiMVStarAlgebra A] [QuasiMVStarAlgebra B]

/-- Two congruences on `A` are equal iff they relate the same pairs. -/
@[ext] theorem ext {θ₁ θ₂ : QuasiMVStarCon A} (h : ∀ x y, θ₁.r x y ↔ θ₂.r x y) : θ₁ = θ₂ := by
  obtain ⟨s₁, _, _, _, _⟩ := θ₁
  obtain ⟨s₂, _, _, _, _⟩ := θ₂
  congr 1
  exact Setoid.ext h
section ConAPI
variable (θ : QuasiMVStarCon A)
theorem refl (x : A) : θ.r x x := θ.iseqv.refl x
theorem symm {x y : A} (h : θ.r x y) : θ.r y x := θ.iseqv.symm h
theorem trans {x y z : A} (h₁ : θ.r x y) (h₂ : θ.r y z) : θ.r x z := θ.iseqv.trans h₁ h₂
theorem add_compat {x₁ y₁ x₂ y₂ : A} (h₁ : θ.r x₁ y₁) (h₂ : θ.r x₂ y₂) :
    θ.r (qmvAdd x₁ x₂) (qmvAdd y₁ y₂) := θ.add_compat' h₁ h₂
theorem neg_compat {x y : A} (h : θ.r x y) : θ.r (qmvNeg x) (qmvNeg y) := θ.neg_compat' h
theorem pos_compat {x y : A} (h : θ.r x y) : θ.r (qmvPos x) (qmvPos y) := θ.pos_compat' h
theorem negPart_compat {x y : A} (h : θ.r x y) : θ.r (qmvNegPart x) (qmvNegPart y) :=
  θ.negPart_compat' h
/-- Underlying equivalence relation of a congruence. -/
theorem equivalence : Equivalence θ.r := θ.iseqv
/-- Equivalence class `x/θ = {y ∈ A | θ.r x y}` of `x` under `θ`. -/
def equivClass (x : A) : Set A := {y : A | θ.r x y}
theorem equivClass_def (x : A) : θ.equivClass x = {y : A | θ.r x y} := rfl
@[simp, grind =] theorem mem_equivClass_iff (x y : A) : y ∈ θ.equivClass x ↔ θ.r x y := Iff.rfl
theorem self_mem_equivClass (x : A) : x ∈ θ.equivClass x := θ.refl x
theorem equivClass_eq_iff {x y : A} : θ.equivClass x = θ.equivClass y ↔ θ.r x y :=
  ⟨fun h ↦ show y ∈ θ.equivClass x by rw [h]; exact θ.refl y,
    fun h ↦ Set.ext fun _ ↦ ⟨fun hz ↦ θ.trans (θ.symm h) hz, fun hz ↦ θ.trans h hz⟩⟩

/-- Quotient carrier `A / θ` of a quasi-MV* algebra `A` by a congruence `θ`. -/
def Quotient : Type _ := _root_.Quotient θ.toSetoid
/-- Canonical projection `x ↦ x/θ` into the quotient `θ.Quotient`. -/
def toQuot (x : A) : θ.Quotient := _root_.Quotient.mk θ.toSetoid x
theorem sound {x y : A} (h : θ.r x y) : θ.toQuot x = θ.toQuot y := _root_.Quotient.sound h
theorem exact {x y : A} (h : θ.toQuot x = θ.toQuot y) : θ.r x y := _root_.Quotient.exact h
@[simp, grind =] theorem toQuot_eq_iff {x y : A} : θ.toQuot x = θ.toQuot y ↔ θ.r x y :=
  ⟨θ.exact, θ.sound⟩
/-- Induction principle on `θ.Quotient`. -/
@[elab_as_elim] theorem ind {P : θ.Quotient → Prop} (h : ∀ x : A, P (θ.toQuot x))
    (q : θ.Quotient) : P q := _root_.Quotient.ind h q
/-- Lift a function respecting `θ` to `θ.Quotient`. -/
def lift {β : Type*} (f : A → β) (hf : ∀ x y, θ.r x y → f x = f y) : θ.Quotient → β :=
  _root_.Quotient.lift f hf
@[simp, grind =] theorem lift_toQuot {β : Type*} (f : A → β) (hf : ∀ x y, θ.r x y → f x = f y)
    (x : A) : θ.lift f hf (θ.toQuot x) = f x := rfl
/-- Lift a binary function respecting `θ` to `θ.Quotient`. -/
def lift₂ {β : Type*} (f : A → A → β)
    (hf : ∀ x₁ y₁ x₂ y₂, θ.r x₁ x₂ → θ.r y₁ y₂ → f x₁ y₁ = f x₂ y₂) :
    θ.Quotient → θ.Quotient → β := _root_.Quotient.lift₂ f hf
@[simp, grind =] theorem lift₂_toQuot {β : Type*} (f : A → A → β)
    (hf : ∀ x₁ y₁ x₂ y₂, θ.r x₁ x₂ → θ.r y₁ y₂ → f x₁ y₁ = f x₂ y₂) (x y : A) :
    θ.lift₂ f hf (θ.toQuot x) (θ.toQuot y) = f x y := rfl
theorem toQuot_surjective : Function.Surjective θ.toQuot := fun q ↦ inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Canonical `QuasiMVStarAlgebra` structure on the quotient `θ.Quotient`. -/
instance instQuasiMVStarAlgebraQuotient : QuasiMVStarAlgebra θ.Quotient where
  qmvAdd := θ.lift₂ (fun x y ↦ θ.toQuot (qmvAdd x y))
    (fun _ _ _ _ h₁ h₂ ↦ θ.sound (θ.add_compat h₁ h₂))
  qmvNeg := θ.lift (fun x ↦ θ.toQuot (qmvNeg x)) (fun _ _ h ↦ θ.sound (θ.neg_compat h))
  qmvPos := θ.lift (fun x ↦ θ.toQuot (qmvPos x)) (fun _ _ h ↦ θ.sound (θ.pos_compat h))
  qmvNegPart := θ.lift (fun x ↦ θ.toQuot (qmvNegPart x)) (fun _ _ h ↦ θ.sound (θ.negPart_compat h))
  qmvZero := θ.toQuot qmvZero; qmvOne := θ.toQuot qmvOne
  qmvAdd_comm x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvAdd_comm a b)
  qmvAdd_assoc_one x y z :=
    inductionOn₃ x y z fun a b c ↦ congrArg θ.toQuot (qmvAdd_assoc_one a b c)
  qmvAdd_one_one x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvAdd_one_one a)
  qmvAdd_add_zero x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvAdd_add_zero a b)
  qmvPos_add_zero x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvPos_add_zero a)
  qmvPos_add_zero_eq x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvPos_add_zero_eq a)
  qmvNegPart_add_zero x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvNegPart_add_zero a)
  qmvNegPart_add_zero_eq x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvNegPart_add_zero_eq a)
  qmvAdd_eq_pos_neg x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvAdd_eq_pos_neg a b)
  qmvZero_eq_neg := congrArg θ.toQuot qmvZero_eq_neg
  qmvAdd_neg_self x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvAdd_neg_self a)
  qmvNeg_qmvAdd x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvNeg_qmvAdd a b)
  qmvNeg_qmvNeg x := inductionOn x fun a ↦ congrArg θ.toQuot (qmvNeg_qmvNeg a)
  qmvPos_neg_add_add x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvPos_neg_add_add a b)
  qmvSup_comm' x y := inductionOn₂ x y fun a b ↦ congrArg θ.toQuot (qmvSup_comm' a b)
  qmvSup_assoc' x y z := inductionOn₃ x y z fun a b c ↦ congrArg θ.toQuot (qmvSup_assoc' a b c)
  qmvAdd_qmvSup' x y z := inductionOn₃ x y z fun a b c ↦ congrArg θ.toQuot (qmvAdd_qmvSup' a b c)

theorem qmvZero_eq_toQuot : (qmvZero : θ.Quotient) = θ.toQuot qmvZero := rfl
theorem qmvOne_eq_toQuot : (qmvOne : θ.Quotient) = θ.toQuot qmvOne := rfl
@[simp, grind =] theorem qmvAdd_toQuot (x y : A) :
    qmvAdd (θ.toQuot x) (θ.toQuot y) = θ.toQuot (qmvAdd x y) := rfl
@[simp, grind =] theorem qmvNeg_toQuot (x : A) : qmvNeg (θ.toQuot x) = θ.toQuot (qmvNeg x) := rfl
@[simp, grind =] theorem qmvPos_toQuot (x : A) : qmvPos (θ.toQuot x) = θ.toQuot (qmvPos x) := rfl
@[simp, grind =] theorem qmvNegPart_toQuot (x : A) :
    qmvNegPart (θ.toQuot x) = θ.toQuot (qmvNegPart x) := rfl
@[simp, grind =] theorem qmvSup_toQuot (x y : A) :
    qmvSup (θ.toQuot x) (θ.toQuot y) = θ.toQuot (qmvSup x y) := rfl
/-- Canonical quotient homomorphism `A → A/θ`. -/
def mkHom : QuasiMVStarHom A θ.Quotient :=
  ⟨θ.toQuot, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem mkHom_apply (x : A) : θ.mkHom x = θ.toQuot x := rfl
theorem mkHom_surjective : Function.Surjective θ.mkHom := θ.toQuot_surjective
/-- Universal property of the quotient: descend a homomorphism constant on `θ`-classes. -/
def liftHom (f : QuasiMVStarHom A B) (hf : ∀ x y, θ.r x y → f x = f y) :
    QuasiMVStarHom θ.Quotient B where
  toFun := θ.lift f hf; map_qmvZero' := f.map_qmvZero; map_qmvOne' := f.map_qmvOne
  map_qmvNeg' q := inductionOn q f.map_qmvNeg; map_qmvPos' q := inductionOn q f.map_qmvPos
  map_qmvNegPart' q := inductionOn q f.map_qmvNegPart
  map_qmvAdd' p q := inductionOn₂ p q f.map_qmvAdd
@[simp, grind =] theorem liftHom_toQuot (f : QuasiMVStarHom A B)
    (hf : ∀ x y, θ.r x y → f x = f y) (x : A) : θ.liftHom f hf (θ.toQuot x) = f x := rfl
end ConAPI

/-- Kernel congruence `ker f` of a quasi-MV*-homomorphism `f : A → B`. -/
def ker (f : QuasiMVStarHom A B) : QuasiMVStarCon A where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  add_compat' h₁ h₂ := by simp only [f.map_qmvAdd, h₁, h₂]
  neg_compat' h := by simp only [f.map_qmvNeg, h]
  pos_compat' h := by simp only [f.map_qmvPos, h]
  negPart_compat' h := by simp only [f.map_qmvNegPart, h]
@[simp] theorem ker_r_iff (f : QuasiMVStarHom A B) (x y : A) :
    (ker f).r x y ↔ f x = f y := Iff.rfl
end QuasiMVStarCon

namespace QuasiMVStarAlgebra
section CanonicalDecomposition
variable (A : Type*) [QuasiMVStarAlgebra A]

/-- Canonical congruence `μ` on `A`, defined verbatim by `⟨x, y⟩ ∈ μ ↔ x ≤ y ∧ y ≤ x`. -/
def muCon : QuasiMVStarCon A where
  r x y := qmvLe x y ∧ qmvLe y x
  iseqv :=
    ⟨fun x ↦ ⟨qmvLe_refl x, qmvLe_refl x⟩, fun h ↦ ⟨h.2, h.1⟩,
      fun h₁ h₂ ↦ ⟨qmvLe_trans h₁.1 h₂.1, qmvLe_trans h₂.2 h₁.2⟩⟩
  add_compat' h₁ h₂ := by
    rw [qmvAdd_zero_eq_iff] at h₁ h₂ ⊢
    rw [qmvAdd_add_zero, qmvAdd_add_zero, ← qmvAdd_zero_both, h₁, h₂, qmvAdd_zero_both]
  neg_compat' h := by
    rw [qmvAdd_zero_eq_iff] at h ⊢; rw [qmvNeg_qmvAdd_qmvZero, qmvNeg_qmvAdd_qmvZero, h]
  pos_compat' h := by rw [qmvAdd_zero_eq_iff] at h ⊢; rw [qmvPos_add_zero, qmvPos_add_zero, h]
  negPart_compat' h := by
    rw [qmvAdd_zero_eq_iff] at h ⊢; rw [qmvNegPart_add_zero, qmvNegPart_add_zero, h]

/-- Canonical congruence `τ` on `A`, defined verbatim by `⟨x, y⟩ ∈ τ ↔ x = y ∨ (x, y ∈ R(A))`. -/
def tauCon : QuasiMVStarCon A where
  r x y := x = y ∨ (IsRegular x ∧ IsRegular y)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
      fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩),
      fun h₁ h₂ ↦ h₁.elim (fun h ↦ h ▸ h₂) fun ⟨hx, hy⟩ ↦
        h₂.elim (fun h ↦ h ▸ Or.inr ⟨hx, hy⟩) (fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩)⟩
  add_compat' _ _ := Or.inr ⟨isRegular_qmvAdd _ _, isRegular_qmvAdd _ _⟩
  neg_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qmvNeg heq))
    (fun ⟨hx, hy⟩ ↦ Or.inr ⟨isRegular_neg hx, isRegular_neg hy⟩)
  pos_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qmvPos heq))
    (fun ⟨hx, hy⟩ ↦ Or.inr ⟨isRegular_qmvPos_of_isRegular hx, isRegular_qmvPos_of_isRegular hy⟩)
  negPart_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qmvNegPart heq))
    (fun ⟨hx, hy⟩ ↦
      Or.inr ⟨isRegular_qmvNegPart_of_isRegular hx, isRegular_qmvNegPart_of_isRegular hy⟩)

/-- The quotient `A / μ` is a regular quasi-MV* algebra. -/
theorem isRegularAlgebra_muQuotient : IsRegularAlgebra (muCon A).Quotient := fun q ↦
  _root_.Quotient.inductionOn q fun x ↦
    (muCon A).sound (qmvAdd_zero_eq_iff.mpr (qmvAdd_add_zero x qmvZero))

/-- Canonical `MVStarAlgebra` structure on `A / μ`. Kept as an explicit `@[instance_reducible]`
definition to prevent a diamond with `QuasiMVStarCon.instQuasiMVStarAlgebraQuotient`. -/
@[instance_reducible]
def muQuotientMVStarAlgebra : MVStarAlgebra (muCon A).Quotient :=
  toMVStarAlgebraOfIsRegularAlgebra (isRegularAlgebra_muQuotient A)

/-- Canonical isomorphism `A / μ ≃ R(A)` of quasi-MV* algebras. -/
def muQuotientEquivRegular : QuasiMVStarEquiv (muCon A).Quotient (RegularSubalgebra A) :=
  let h := (muCon A).liftHom (regProjHom A) (fun _ _ h ↦ Subtype.ext (qmvAdd_zero_eq_iff.mp h))
  ⟨⟨h, fun r ↦ (muCon A).toQuot r.val,
    fun q ↦ _root_.Quotient.inductionOn q fun x ↦
      (muCon A).sound (qmvAdd_zero_eq_iff.mpr (qmvAdd_add_zero x qmvZero)),
    fun r ↦ Subtype.ext r.property⟩,
    h.map_qmvZero, h.map_qmvOne, h.map_qmvNeg, h.map_qmvPos, h.map_qmvNegPart, h.map_qmvAdd⟩

/-- Canonical `MVStarEquiv` between `A / μ` (with `muQuotientMVStarAlgebra`) and `R(A)`. -/
def muQuotientMVStarEquivRegular :
    @MVStarEquiv (muCon A).Quotient (RegularSubalgebra A) (muQuotientMVStarAlgebra A) _ :=
  let _ : MVStarAlgebra (muCon A).Quotient := muQuotientMVStarAlgebra A
  let e := muQuotientEquivRegular A
  ⟨e.toEquiv, e.map_qmvZero', e.map_qmvOne', e.map_qmvNeg', e.map_qmvAdd'⟩

/-- The quotient `A / τ` is a flat quasi-MV* algebra. -/
theorem isFlat_tauQuotient : IsFlat (tauCon A).Quotient :=
  (tauCon A).sound (Or.inr ⟨isRegular_qmvZero, isRegular_qmvOne⟩)

/-- Canonical subdirect embedding `A → (A / μ) × (A / τ)`. -/
def subdirectEmbedHom : QuasiMVStarHom A ((muCon A).Quotient × (tauCon A).Quotient) :=
  (muCon A).mkHom.prod (tauCon A).mkHom

end CanonicalDecomposition

section CanonicalDecompositionAPI
variable {A : Type*} [QuasiMVStarAlgebra A]
theorem muCon_def (x y : A) : (muCon A).r x y ↔ qmvLe x y ∧ qmvLe y x := Iff.rfl
/-- Characterization of `μ`: `⟨x, y⟩ ∈ μ ↔ x ⊕ 0 = y ⊕ 0`. -/
theorem muCon_iff_add_zero_eq (x y : A) :
    (muCon A).r x y ↔ qmvAdd x qmvZero = qmvAdd y qmvZero := qmvAdd_zero_eq_iff
/-- `μ` coincides with the kernel congruence of `regProjHom A`. -/
theorem muCon_eq_ker_regProjHom : muCon A = QuasiMVStarCon.ker (regProjHom A) := by
  ext x y; simp only [muCon_iff_add_zero_eq, QuasiMVStarCon.ker_r_iff, Subtype.ext_iff,
    coe_regProjHom]
theorem tauCon_def (x y : A) : (tauCon A).r x y ↔ x = y ∨ (IsRegular x ∧ IsRegular y) := Iff.rfl
/-- Canonical congruence intersection `μ ∩ τ = Δ` (diagonal relation). -/
theorem muCon_inf_tauCon {x y : A} (hμ : (muCon A).r x y) (hτ : (tauCon A).r x y) : x = y := by
  rw [muCon_iff_add_zero_eq] at hμ
  rcases hτ with rfl | ⟨hx, hy⟩
  · rfl
  · rw [← hx, hμ, hy]
/-- Diagonal characterization of `μ ∩ τ`: `(⟨x, y⟩ ∈ μ ∧ ⟨x, y⟩ ∈ τ) ↔ x = y`. -/
theorem muCon_inf_tauCon_iff (x y : A) : ((muCon A).r x y ∧ (tauCon A).r x y) ↔ x = y :=
  ⟨fun ⟨hμ, hτ⟩ ↦ muCon_inf_tauCon hμ hτ, fun h ↦ h ▸ ⟨(muCon A).refl x, (tauCon A).refl x⟩⟩
@[simp, grind =] theorem muQuotientEquivRegular_toQuot (x : A) :
    muQuotientEquivRegular A ((muCon A).toQuot x) = regProjHom A x := rfl
@[simp, grind =] theorem muQuotientEquivRegular_symm_apply (r : RegularSubalgebra A) :
    (muQuotientEquivRegular A).symm r = (muCon A).toQuot r.val := rfl
@[simp, grind =] theorem subdirectEmbedHom_apply (x : A) :
    subdirectEmbedHom A x = ((muCon A).toQuot x, (tauCon A).toQuot x) := rfl
variable (A) in
/-- Injectivity of the subdirect embedding `A → (A / μ) × (A / τ)`. -/
theorem subdirectEmbedHom_injective : Function.Injective (subdirectEmbedHom A) := fun _ _ h ↦
  muCon_inf_tauCon ((muCon A).exact (congrArg Prod.fst h)) ((tauCon A).exact (congrArg Prod.snd h))
end CanonicalDecompositionAPI
end QuasiMVStarAlgebra

/-! ### Section 7: Flat Models and Positive / Negative `[Nontrivial]` Witnesses -/

section Witnesses
open QuasiMVStarAlgebra

/-- `StandardMVStar` is a regular quasi-MV* algebra. -/
theorem StandardMVStar.isRegularAlgebra : IsRegularAlgebra StandardMVStar :=
  MVStarAlgebra.isRegularAlgebra_of_mvStar
/-- `StandardMVStar` is not flat (`0 ≠ 1`). -/
theorem StandardMVStar.not_isFlat : ¬ IsFlat StandardMVStar :=
  fun h ↦ zero_ne_one (congrArg Subtype.val h)
/-- Separation witness on `StandardMVStar`: `τ` relates `0` and `1`, whereas `μ` does not. -/
theorem StandardMVStar.tauCon_ne_muCon :
    (tauCon StandardMVStar).r qmvZero qmvOne ∧ ¬ (muCon StandardMVStar).r qmvZero qmvOne :=
  ⟨Or.inr ⟨isRegular_qmvZero, isRegular_qmvOne⟩, fun h ↦ by
    have h' := (muCon_iff_add_zero_eq _ _).mp h
    rw [qmvZero_qmvAdd_qmvZero, qmvOne_qmvAdd_qmvZero] at h'
    exact zero_ne_one (congrArg Subtype.val h')⟩

/-- Flat strong quasi-MV* algebra on `ℤ` (`a ⊕ b = 0`, `-a = -a`, `a⁺ = 0`, `a⁻ = 0`). -/
def FlatStrongInt : Type := ℤ
/-- Nontriviality of `FlatStrongInt`. -/
instance FlatStrongInt.instNontrivial : Nontrivial FlatStrongInt := inferInstanceAs (Nontrivial ℤ)
/-- Flat strong `QuasiMVStarAlgebra` instance on `FlatStrongInt`. -/
instance FlatStrongInt.instQuasiMVStarAlgebra : QuasiMVStarAlgebra FlatStrongInt :=
  ofFlat (α := ℤ) 0 (-·) (fun _ ↦ 0) (fun _ ↦ 0) neg_zero neg_neg rfl rfl
/-- `FlatStrongInt` is flat (`0 = 1`). -/
theorem FlatStrongInt.isFlat : IsFlat FlatStrongInt := rfl
/-- `FlatStrongInt` is not regular (`1 ⊕ 0 = 0 ≠ 1`). -/
theorem FlatStrongInt.not_isRegularAlgebra : ¬ IsRegularAlgebra FlatStrongInt :=
  fun h ↦ (show (0 : ℤ) ≠ 1 by decide) (h (show FlatStrongInt from (1 : ℤ)))
/-- `FlatStrongInt` satisfies the strong axioms `x⁺ = x⁺ ⊕ 0` and `x⁻ = x⁻ ⊕ 0`. -/
theorem FlatStrongInt.isStrong (x : FlatStrongInt) :
    qmvPos x = qmvAdd (qmvPos x) qmvZero ∧ qmvNegPart x = qmvAdd (qmvNegPart x) qmvZero :=
  ⟨rfl, rfl⟩

/-- Flat non-strong quasi-MV* algebra on `ℤ` (`a ⊕ b = 0`, `-a = -a`, `a⁺ = a`, `a⁻ = a`). -/
def FlatNonStrongInt : Type := ℤ
/-- Nontriviality of `FlatNonStrongInt`. -/
instance FlatNonStrongInt.instNontrivial : Nontrivial FlatNonStrongInt :=
  inferInstanceAs (Nontrivial ℤ)
/-- Flat non-strong `QuasiMVStarAlgebra` instance on `FlatNonStrongInt`. -/
instance FlatNonStrongInt.instQuasiMVStarAlgebra : QuasiMVStarAlgebra FlatNonStrongInt :=
  ofFlat (α := ℤ) 0 (-·) _root_.id _root_.id neg_zero neg_neg rfl rfl
/-- `FlatNonStrongInt` is flat (`0 = 1`). -/
theorem FlatNonStrongInt.isFlat : IsFlat FlatNonStrongInt := rfl
/-- `FlatNonStrongInt` is not regular (`1 ⊕ 0 = 0 ≠ 1`). -/
theorem FlatNonStrongInt.not_isRegularAlgebra : ¬ IsRegularAlgebra FlatNonStrongInt :=
  fun h ↦ (show (0 : ℤ) ≠ 1 by decide) (h (show FlatNonStrongInt from (1 : ℤ)))
/-- Non-strongness witness: in `FlatNonStrongInt`, `1⁺ = 1 ≠ 0 = 1⁺ ⊕ 0` and `1⁻ = 1 ≠ 0`. -/
theorem FlatNonStrongInt.not_strong :
    ∃ x : FlatNonStrongInt,
      qmvPos x ≠ qmvAdd (qmvPos x) qmvZero ∧ qmvNegPart x ≠ qmvAdd (qmvNegPart x) qmvZero :=
  ⟨show FlatNonStrongInt from (1 : ℤ),
    fun h ↦ (show (1 : ℤ) ≠ 0 by decide) h, fun h ↦ (show (1 : ℤ) ≠ 0 by decide) h⟩
/-- Separation witness on `FlatNonStrongInt`: `μ` relates `0` and `1`, whereas `τ` does not. -/
theorem FlatNonStrongInt.muCon_ne_tauCon :
    (muCon FlatNonStrongInt).r (show FlatNonStrongInt from (0 : ℤ))
      (show FlatNonStrongInt from (1 : ℤ)) ∧
    ¬ (tauCon FlatNonStrongInt).r (show FlatNonStrongInt from (0 : ℤ))
      (show FlatNonStrongInt from (1 : ℤ)) :=
  ⟨(muCon_iff_add_zero_eq _ _).mpr rfl, fun h ↦ by
    rcases h with h1 | ⟨_, h2⟩
    · exact (show (0 : ℤ) ≠ 1 by decide) h1
    · exact (show (0 : ℤ) ≠ 1 by decide) h2⟩

/-- Diamond consistency on `B × C`: the two `QuasiMVStarAlgebra` paths agree definitionally. -/
theorem prod_toQuasiMVStarAlgebra_eq {B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C] :
    MVStarAlgebra.toQuasiMVStarAlgebra (B × C) = Prod.instQuasiMVStarAlgebra := rfl
/-- Diamond consistency on `∀ i, B i`: the two `QuasiMVStarAlgebra` paths agree definitionally. -/
theorem pi_toQuasiMVStarAlgebra_eq {ι : Type*} {B : ι → Type*} [∀ i, MVStarAlgebra (B i)] :
    MVStarAlgebra.toQuasiMVStarAlgebra (∀ i, B i) = Pi.instQuasiMVStarAlgebra := rfl
/-- Diamond consistency on `ULift B`: the two `QuasiMVStarAlgebra` paths agree definitionally. -/
theorem ulift_toQuasiMVStarAlgebra_eq {B : Type*} [MVStarAlgebra B] :
    MVStarAlgebra.toQuasiMVStarAlgebra (ULift B) = ULift.instQuasiMVStarAlgebra := rfl

end Witnesses
