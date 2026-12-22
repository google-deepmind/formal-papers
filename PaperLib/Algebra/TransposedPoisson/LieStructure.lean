module

public import PaperLib.Algebra.Lie.DeltaDerivation.SpecialLinear
public import PaperLib.Algebra.TransposedPoisson.Basic

import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Transposed Poisson Structures on Lie Algebras and Hom-Lie Structures

This module develops transposed Poisson structures viewed as commutative associative
multiplications compatible with a fixed Lie algebra `(L, ⁅·, ·⁆)` over a commutative ring `R`,
their equivalence with `LinearMap.IsTransposedPoissonBracket`, the $\frac{1}{2}$-derivation
rigidity criterion, Filippov's theorem connecting $\delta$-derivations to Hom-Lie structures,
and concrete witnesses on `TauCeti.heisenberg ℚ`, `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`, and
`ℚ`:

1. **Transposed Poisson structures on a fixed Lie algebra**:
   `LieAlgebra.IsTransposedPoissonMul`, `LieAlgebra.IsTransposedPoissonAlgebra`, the carrier
   bridge (`LieAlgebra.TransposedCarrier`, `LieAlgebra.nonUnitalCommRingOfMul`,
   `LieAlgebra.lieBracketLinearMap`,
   `LieAlgebra.isTransposedPoissonMul_iff_isTransposedPoissonBracket`), and
   `LieAlgebra.TransposedPoissonEquiv`.
2. **$\frac{1}{2}$-derivation bridge and rigidity**:
   `LieAlgebra.IsTransposedPoissonMul.isDeltaDerivation_mulLeft`,
   `LieAlgebra.IsTransposedPoissonMul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id`, and the
   non-abelian corollary
   `LieAlgebra.IsTransposedPoissonMul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id`.
3. **Hom-Lie structures and Filippov's theorem**:
   `LieAlgebra.IsHomLieStructure`, `LieAlgebra.IsNontrivialHomLieStructure`, the
   characteristic-free quadratic identity `LieAlgebra.IsDeltaDerivation.smul_homLie_jacobi_eq_zero`,
   and Filippov's theorem `LieAlgebra.IsDeltaDerivation.isHomLieStructure`.
4. **Nontrivial concrete witnesses and dimension sharpness**:
   positive and negative witnesses on `TauCeti.heisenberg ℚ` and
   `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`, together with a `1`-dimensional sharpness witness on `ℚ`
   showing `Module.rank K L ≠ 1` cannot be omitted when `⁅·, ·⁆ = 0`.

## Main declarations

- `LieAlgebra.IsTransposedPoissonMul`, `LieAlgebra.IsTransposedPoissonAlgebra`,
  `LieAlgebra.TransposedCarrier`, `LieAlgebra.nonUnitalCommRingOfMul`,
  `LieAlgebra.lieBracketLinearMap`,
  `LieAlgebra.isTransposedPoissonMul_iff_isTransposedPoissonBracket`,
  `LieAlgebra.TransposedPoissonEquiv`.
- `LieAlgebra.IsTransposedPoissonMul.isDeltaDerivation_mulLeft`,
  `LieAlgebra.IsTransposedPoissonMul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id`,
  `LieAlgebra.IsTransposedPoissonMul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id`.
- `LieAlgebra.IsHomLieStructure`, `LieAlgebra.IsNontrivialHomLieStructure`,
  `LieAlgebra.IsDeltaDerivation.smul_homLie_jacobi_eq_zero`,
  `LieAlgebra.IsDeltaDerivation.isHomLieStructure`,
  `LieAlgebra.IsDeltaDerivation.isNontrivialHomLieStructure`,
  `LieAlgebra.IsTransposedPoissonMul.isHomLieStructure_mulLeft`.
- `LieAlgebra.heisenbergWitnessMul`, `LieAlgebra.isTransposedPoissonAlgebra_heisenbergWitnessMul`,
  `LieAlgebra.isNontrivialHomLieStructure_heisenbergWitnessMul_left`,
  `LieAlgebra.heisenbergNonTPMul`, `LieAlgebra.not_isTransposedPoissonMul_heisenbergNonTPMul`,
  `LieAlgebra.eq_zero_of_isTransposedPoissonMul_slFinTwo`,
  `LieAlgebra.not_isTransposedPoissonAlgebra_slFinTwo`,
  `LieAlgebra.isNontrivialHomLieStructure_slFinTwoNegOneDeriv`,
  `LieAlgebra.slFinTwoProjE01`, `LieAlgebra.not_isHomLieStructure_slFinTwoProjE01`,
  `LieAlgebra.sharpness_one_dim_rat`.

## References

* Yang Yang, Xiaomin Tang, Abror Khudoyberdiyev, *Transposed Poisson structures on Schrodinger
  algebra in (n+1)-dimensional space-time*, arXiv:2303.08180 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Transposed Poisson structures on a fixed Lie algebra -/

section TransposedPoissonDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-bilinear map `mul : L →ₗ[R] L →ₗ[R] L` defines a *transposed Poisson structure* on
the Lie `R`-algebra `L` if `mul` is commutative, associative, and satisfies the transposed Leibniz
rule `(2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆`. -/
def IsTransposedPoissonMul (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧
    (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z : L, (2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆)

/-- Definitional unfolding of `LieAlgebra.IsTransposedPoissonMul`. -/
theorem isTransposedPoissonMul_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedPoissonMul mul =
      ((∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, (2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆)) :=
  rfl

/-- Characterization of `LieAlgebra.IsTransposedPoissonMul`. -/
@[simp, grind =]
theorem isTransposedPoissonMul_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, (2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) :=
  Iff.rfl

/-- Commutativity of a transposed Poisson multiplication. -/
theorem IsTransposedPoissonMul.mul_comm {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonMul mul) (x y : L) : mul x y = mul y x :=
  hmul.1 x y

/-- Associativity of a transposed Poisson multiplication. -/
theorem IsTransposedPoissonMul.mul_assoc {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonMul mul) (x y z : L) : mul (mul x y) z = mul x (mul y z) :=
  hmul.2.1 x y z

/-- Transposed Leibniz rule for a transposed Poisson multiplication. -/
theorem IsTransposedPoissonMul.transposedLeibniz {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonMul mul) (x y z : L) :
    (2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆ :=
  hmul.2.2 x y z

/-- The zero `R`-bilinear multiplication defines a transposed Poisson structure on any Lie
algebra. -/
theorem isTransposedPoissonMul_zero : IsTransposedPoissonMul (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Closure of `LieAlgebra.IsTransposedPoissonMul` under `R`-scalar multiplication. -/
theorem IsTransposedPoissonMul.smul {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonMul mul) (r : R) :
    IsTransposedPoissonMul (r • mul) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hmul.mul_comm x y]
  · simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_smul,
      hmul.mul_assoc x y z]
  · simp only [LinearMap.smul_apply, smul_lie, lie_smul, ← smul_add,
      smul_comm (2 : ℕ) r, hmul.transposedLeibniz x y z]

/-- Closure of `LieAlgebra.IsTransposedPoissonMul` under negation. -/
theorem IsTransposedPoissonMul.neg {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonMul mul) :
    IsTransposedPoissonMul (-mul) := by
  simpa using hmul.smul (-1 : R)

/-- A *nontrivial transposed Poisson algebra structure* on a Lie `R`-algebra `L` is a nonzero
`R`-bilinear multiplication `mul` on a non-abelian Lie algebra `(∃ x y : L, ⁅x, y⁆ ≠ 0)`
satisfying `LieAlgebra.IsTransposedPoissonMul`. -/
def IsTransposedPoissonAlgebra (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  mul ≠ 0 ∧ (∃ x y : L, ⁅x, y⁆ ≠ 0) ∧ IsTransposedPoissonMul mul

/-- Definitional unfolding of `LieAlgebra.IsTransposedPoissonAlgebra`. -/
theorem isTransposedPoissonAlgebra_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedPoissonAlgebra mul =
      (mul ≠ 0 ∧ (∃ x y : L, ⁅x, y⁆ ≠ 0) ∧ IsTransposedPoissonMul mul) :=
  rfl

/-- Characterization of `LieAlgebra.IsTransposedPoissonAlgebra`. -/
@[simp, grind =]
theorem isTransposedPoissonAlgebra_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonAlgebra mul ↔
      mul ≠ 0 ∧ (∃ x y : L, ⁅x, y⁆ ≠ 0) ∧ IsTransposedPoissonMul mul :=
  Iff.rfl

/-- Nonvanishing of the multiplication in `LieAlgebra.IsTransposedPoissonAlgebra`. -/
theorem IsTransposedPoissonAlgebra.mul_ne_zero {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonAlgebra mul) : mul ≠ 0 :=
  hmul.1

/-- Non-abelianity witness of `LieAlgebra.IsTransposedPoissonAlgebra`. -/
theorem IsTransposedPoissonAlgebra.exists_lie_ne_zero {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonAlgebra mul) : ∃ x y : L, ⁅x, y⁆ ≠ 0 :=
  hmul.2.1

/-- Underlying `LieAlgebra.IsTransposedPoissonMul` of `LieAlgebra.IsTransposedPoissonAlgebra`. -/
theorem IsTransposedPoissonAlgebra.isTransposedPoissonMul {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedPoissonAlgebra mul) : IsTransposedPoissonMul mul :=
  hmul.2.2

end TransposedPoissonDefs

section CarrierBridge

/-- Type wrapper around a Lie algebra `L` used to equip `L` with a `NonUnitalCommRing`
multiplication without creating typeclass diamonds with `Ring.instBracket` or `LieRing L`. -/
@[ext]
structure TransposedCarrier (L : Type*) where
  /-- Underlying element of the Lie algebra `L`. -/
  val : L

section CarrierModule

variable {R L : Type*} [AddCommGroup L]

/-- Zero element of `TransposedCarrier L`. -/
instance TransposedCarrier.instZero : Zero (TransposedCarrier L) := ⟨⟨0⟩⟩

/-- Default inhabitant of `TransposedCarrier L`. -/
instance TransposedCarrier.instInhabited : Inhabited (TransposedCarrier L) := ⟨0⟩

/-- Addition on `TransposedCarrier L`. -/
instance TransposedCarrier.instAdd : Add (TransposedCarrier L) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `TransposedCarrier L`. -/
instance TransposedCarrier.instNeg : Neg (TransposedCarrier L) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `TransposedCarrier L`. -/
instance TransposedCarrier.instSub : Sub (TransposedCarrier L) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural scalar multiplication on `TransposedCarrier L`. -/
instance TransposedCarrier.instSMulNat : SMul ℕ (TransposedCarrier L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on `TransposedCarrier L`. -/
instance TransposedCarrier.instSMulInt : SMul ℤ (TransposedCarrier L) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

@[simp, grind =] theorem TransposedCarrier.zero_val : (0 : TransposedCarrier L).val = 0 := rfl

@[simp, grind =] theorem TransposedCarrier.add_val (x y : TransposedCarrier L) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem TransposedCarrier.neg_val (x : TransposedCarrier L) :
    (-x).val = -x.val := rfl

@[simp, grind =] theorem TransposedCarrier.sub_val (x y : TransposedCarrier L) :
    (x - y).val = x.val - y.val := rfl

@[simp] theorem TransposedCarrier.nsmul_val (n : ℕ) (x : TransposedCarrier L) :
    (n • x).val = n • x.val := rfl

@[simp] theorem TransposedCarrier.zsmul_val (z : ℤ) (x : TransposedCarrier L) :
    (z • x).val = z • x.val := rfl

/-- `AddCommGroup` instance on `TransposedCarrier L`. -/
instance TransposedCarrier.instAddCommGroup : AddCommGroup (TransposedCarrier L) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

variable [CommRing R] [Module R L]

/-- Scalar multiplication by `R` on `TransposedCarrier L`. -/
instance TransposedCarrier.instSMul : SMul R (TransposedCarrier L) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp, grind =] theorem TransposedCarrier.smul_val (r : R) (x : TransposedCarrier L) :
    (r • x).val = r • x.val := rfl

/-- `Module R` instance on `TransposedCarrier L`. -/
instance TransposedCarrier.instModule : Module R (TransposedCarrier L) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

variable (R L) in
/-- Canonical `R`-linear equivalence `L ≃ₗ[R] TransposedCarrier L`. -/
def toTransposedCarrier : L ≃ₗ[R] TransposedCarrier L where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toTransposedCarrier_val (x : L) :
    (toTransposedCarrier R L x).val = x := rfl

@[simp, grind =] theorem toTransposedCarrier_symm_apply (x : TransposedCarrier L) :
    (toTransposedCarrier R L).symm x = x.val := rfl

/-- Equip `TransposedCarrier L` with the `NonUnitalCommRing` structure determined by a
commutative associative `R`-bilinear multiplication `mul : L →ₗ[R] L →ₗ[R] L`. -/
@[instance_reducible]
def nonUnitalCommRingOfMul (mul : L →ₗ[R] L →ₗ[R] L)
    (hcomm : ∀ x y : L, mul x y = mul y x)
    (hassoc : ∀ x y z : L, mul (mul x y) z = mul x (mul y z)) :
    NonUnitalCommRing (TransposedCarrier L) where
  __ := TransposedCarrier.instAddCommGroup
  mul x y := ⟨mul x.val y.val⟩
  left_distrib x y z := by
    apply TransposedCarrier.ext
    change mul x.val (y.val + z.val) = mul x.val y.val + mul x.val z.val
    rw [map_add]
  right_distrib x y z := by
    apply TransposedCarrier.ext
    change mul (x.val + y.val) z.val = mul x.val z.val + mul y.val z.val
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    apply TransposedCarrier.ext
    change mul 0 x.val = 0
    simp
  mul_zero x := by
    apply TransposedCarrier.ext
    change mul x.val 0 = 0
    simp
  mul_assoc x y z := by ext; exact hassoc x.val y.val z.val
  mul_comm x y := by ext; exact hcomm x.val y.val

/-- Multiplication in `TransposedCarrier L` under `nonUnitalCommRingOfMul` evaluates via `mul`. -/
theorem mul_val_of_nonUnitalCommRingOfMul (mul : L →ₗ[R] L →ₗ[R] L)
    (hcomm : ∀ x y : L, mul x y = mul y x)
    (hassoc : ∀ x y z : L, mul (mul x y) z = mul x (mul y z))
    (x y : TransposedCarrier L) :
    let _ := nonUnitalCommRingOfMul mul hcomm hassoc
    (x * y).val = mul x.val y.val :=
  rfl

end CarrierModule

section CarrierBracket

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie bracket of `L` viewed as an `R`-bilinear map on `TransposedCarrier L`. -/
def lieBracketLinearMap :
    TransposedCarrier L →ₗ[R] TransposedCarrier L →ₗ[R] TransposedCarrier L :=
  LinearMap.mk₂ R (fun x y ↦ ⟨⁅x.val, y.val⁆⟩)
    (fun _ _ _ ↦ by ext; simp [add_lie])
    (fun _ _ _ ↦ by ext; simp [smul_lie])
    (fun _ _ _ ↦ by ext; simp [lie_add])
    (fun _ _ _ ↦ by ext; simp [lie_smul])

/-- Definitional unfolding of `LieAlgebra.lieBracketLinearMap`. -/
theorem lieBracketLinearMap_def :
    lieBracketLinearMap R L = LinearMap.mk₂ R (fun x y ↦ ⟨⁅x.val, y.val⁆⟩)
      (fun _ _ _ ↦ by ext; simp [add_lie])
      (fun _ _ _ ↦ by ext; simp [smul_lie])
      (fun _ _ _ ↦ by ext; simp [lie_add])
      (fun _ _ _ ↦ by ext; simp [lie_smul]) :=
  rfl

/-- Underlying Lie bracket of `LieAlgebra.lieBracketLinearMap`. -/
@[simp, grind =]
theorem lieBracketLinearMap_val (x y : TransposedCarrier L) :
    (lieBracketLinearMap R L x y).val = ⁅x.val, y.val⁆ :=
  rfl

/-- `LieAlgebra.lieBracketLinearMap R L` always satisfies `LinearMap.IsLieBracket`. -/
theorem isLieBracket_lieBracketLinearMap :
    LinearMap.IsLieBracket (lieBracketLinearMap R L) := by
  refine ⟨fun u ↦ by ext; simp, fun u v w ↦ ?_⟩
  ext
  simp only [LinearMap.cyclicSum_apply, TransposedCarrier.add_val, lieBracketLinearMap_val,
    TransposedCarrier.zero_val]
  exact LieAlgebra.lieBracket_jacobi R L u.val v.val w.val

variable {R L}

/-- **Bridge to `LinearMap.IsTransposedPoissonBracket`**: for a commutative associative
`R`-bilinear multiplication `mul` on `L`, `IsTransposedPoissonMul mul` holds if and only if
`lieBracketLinearMap R L` is a `LinearMap.IsTransposedPoissonBracket` on `TransposedCarrier L`
equipped with `nonUnitalCommRingOfMul mul hcomm hassoc`. -/
theorem isTransposedPoissonMul_iff_isTransposedPoissonBracket
    {mul : L →ₗ[R] L →ₗ[R] L}
    (hcomm : ∀ x y : L, mul x y = mul y x)
    (hassoc : ∀ x y z : L, mul (mul x y) z = mul x (mul y z)) :
    IsTransposedPoissonMul mul ↔
      let _ := nonUnitalCommRingOfMul mul hcomm hassoc
      LinearMap.IsTransposedPoissonBracket (lieBracketLinearMap R L) := by
  let _ := nonUnitalCommRingOfMul mul hcomm hassoc
  rw [isTransposedPoissonMul_iff, LinearMap.isTransposedPoissonBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨fun ⟨_, _, htl⟩ ↦ ⟨isLieBracket_lieBracketLinearMap R L, fun x y z ↦ ?_⟩,
    fun ⟨_, htl⟩ ↦ ⟨hcomm, hassoc, fun x y z ↦ ?_⟩⟩
  · ext
    simpa [mul_val_of_nonUnitalCommRingOfMul] using htl x.val y.val z.val
  · have h := congrArg TransposedCarrier.val (htl ⟨x⟩ ⟨y⟩ ⟨z⟩)
    simpa [mul_val_of_nonUnitalCommRingOfMul] using h

/-- Package `hmul : IsTransposedPoissonMul mul` as `LinearMap.IsTransposedPoissonBracket` on
`TransposedCarrier L`. -/
theorem IsTransposedPoissonMul.isTransposedPoissonBracket
    {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsTransposedPoissonMul mul) :
    let _ := nonUnitalCommRingOfMul mul hmul.mul_comm hmul.mul_assoc
    LinearMap.IsTransposedPoissonBracket (lieBracketLinearMap R L) :=
  (isTransposedPoissonMul_iff_isTransposedPoissonBracket hmul.mul_comm hmul.mul_assoc).mp hmul

end CarrierBracket

end CarrierBridge

section Equivalence

/-- An isomorphism of transposed Poisson structures on Lie `R`-algebras `(L, mul₁)` and
`(L', mul₂)` is a Lie algebra equivalence `toLieEquiv : L ≃ₗ⁅R⁆ L'` preserving the associative
multiplication. -/
@[ext]
structure TransposedPoissonEquiv {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (mul₁ : L →ₗ[R] L →ₗ[R] L)
    (mul₂ : L' →ₗ[R] L' →ₗ[R] L') where
  /-- Underlying Lie algebra equivalence. -/
  toLieEquiv : L ≃ₗ⁅R⁆ L'
  /-- Preservation of the transposed Poisson multiplication. -/
  map_mul' : ∀ x y : L, toLieEquiv (mul₁ x y) = mul₂ (toLieEquiv x) (toLieEquiv y)

namespace TransposedPoissonEquiv

section Basic

variable {R L L' L'' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
  {mul : L →ₗ[R] L →ₗ[R] L} {mul₁ : L →ₗ[R] L →ₗ[R] L}
  {mul₂ : L' →ₗ[R] L' →ₗ[R] L'} {mul₃ : L'' →ₗ[R] L'' →ₗ[R] L''}

/-- `EquivLike` instance on `TransposedPoissonEquiv`. -/
instance instEquivLike : EquivLike (TransposedPoissonEquiv mul₁ mul₂) L L' where
  coe f := f.toLieEquiv
  inv f := f.toLieEquiv.symm
  left_inv f := f.toLieEquiv.left_inv
  right_inv f := f.toLieEquiv.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    exact LieEquiv.ext (congr_fun h)

/-- `FunLike` instance on `TransposedPoissonEquiv`. -/
instance instFunLike : FunLike (TransposedPoissonEquiv mul₁ mul₂) L L' where
  coe f := f.toLieEquiv
  coe_injective := DFunLike.coe_injective

@[simp, grind =]
theorem coe_toLieEquiv (e : TransposedPoissonEquiv mul₁ mul₂) :
    ⇑e.toLieEquiv = e :=
  rfl

@[simp]
theorem coe_mk (e : L ≃ₗ⁅R⁆ L') (h) :
    ⇑(⟨e, h⟩ : TransposedPoissonEquiv mul₁ mul₂) = e :=
  rfl

/-- Preservation of multiplication by a `TransposedPoissonEquiv`. -/
@[simp]
theorem map_mul (e : TransposedPoissonEquiv mul₁ mul₂) (x y : L) :
    e (mul₁ x y) = mul₂ (e x) (e y) :=
  e.map_mul' x y

/-- Preservation of the Lie bracket by a `TransposedPoissonEquiv`. -/
@[simp]
theorem map_lie (e : TransposedPoissonEquiv mul₁ mul₂) (x y : L) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.toLieEquiv.map_lie x y

/-- Preservation of addition by a `TransposedPoissonEquiv`. -/
@[simp]
theorem map_add (e : TransposedPoissonEquiv mul₁ mul₂) (x y : L) :
    e (x + y) = e x + e y :=
  e.toLieEquiv.map_add x y

/-- Preservation of scalar multiplication by a `TransposedPoissonEquiv`. -/
@[simp]
theorem map_smul (e : TransposedPoissonEquiv mul₁ mul₂) (r : R) (x : L) :
    e (r • x) = r • e x :=
  e.toLieEquiv.map_smul r x

/-- Preservation of zero by a `TransposedPoissonEquiv`. -/
@[simp]
theorem map_zero (e : TransposedPoissonEquiv mul₁ mul₂) : e 0 = 0 :=
  e.toLieEquiv.map_zero

variable (mul) in
/-- The identity isomorphism of `(L, mul)`. -/
@[refl]
def refl : TransposedPoissonEquiv mul mul where
  toLieEquiv := LieEquiv.refl
  map_mul' _ _ := rfl

/-- `TransposedPoissonEquiv mul mul` is inhabited by `TransposedPoissonEquiv.refl mul`. -/
instance instInhabited : Inhabited (TransposedPoissonEquiv mul mul) := ⟨refl mul⟩

@[simp]
theorem coe_refl : ⇑(refl mul) = id := rfl

@[grind =]
theorem refl_apply (x : L) : refl mul x = x := rfl

@[simp]
theorem toLieEquiv_refl : (refl mul).toLieEquiv = LieEquiv.refl := rfl

/-- The inverse of a `TransposedPoissonEquiv`. -/
@[symm]
def symm (e : TransposedPoissonEquiv mul₁ mul₂) : TransposedPoissonEquiv mul₂ mul₁ where
  toLieEquiv := e.toLieEquiv.symm
  map_mul' x y := e.toLieEquiv.injective <| by
    change e.toLieEquiv (e.toLieEquiv.symm (mul₂ x y)) =
      e.toLieEquiv (mul₁ (e.toLieEquiv.symm x) (e.toLieEquiv.symm y))
    rw [e.toLieEquiv.apply_symm_apply, e.map_mul', e.toLieEquiv.apply_symm_apply,
      e.toLieEquiv.apply_symm_apply]

@[simp, grind =]
theorem toLieEquiv_symm (e : TransposedPoissonEquiv mul₁ mul₂) :
    e.symm.toLieEquiv = e.toLieEquiv.symm :=
  rfl

@[simp, grind =]
theorem symm_symm (e : TransposedPoissonEquiv mul₁ mul₂) : e.symm.symm = e := rfl

@[simp, grind =]
theorem refl_symm : (refl mul).symm = refl mul := rfl

@[simp, grind =]
theorem apply_symm_apply (e : TransposedPoissonEquiv mul₁ mul₂) (y : L') :
    e (e.symm y) = y :=
  e.toLieEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : TransposedPoissonEquiv mul₁ mul₂) (x : L) :
    e.symm (e x) = x :=
  e.toLieEquiv.symm_apply_apply x

/-- Composition of two `TransposedPoissonEquiv`s. -/
@[trans]
def trans (e₁ : TransposedPoissonEquiv mul₁ mul₂) (e₂ : TransposedPoissonEquiv mul₂ mul₃) :
    TransposedPoissonEquiv mul₁ mul₃ where
  toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
  map_mul' x y := by
    change e₂ (e₁ (mul₁ x y)) = mul₃ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_mul, e₂.map_mul]

@[simp]
theorem coe_trans (e₁ : TransposedPoissonEquiv mul₁ mul₂) (e₂ : TransposedPoissonEquiv mul₂ mul₃) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ :=
  rfl

@[grind =]
theorem trans_apply (e₁ : TransposedPoissonEquiv mul₁ mul₂)
    (e₂ : TransposedPoissonEquiv mul₂ mul₃) (x : L) :
    e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

@[simp]
theorem toLieEquiv_trans (e₁ : TransposedPoissonEquiv mul₁ mul₂)
    (e₂ : TransposedPoissonEquiv mul₂ mul₃) :
    (e₁.trans e₂).toLieEquiv = e₁.toLieEquiv.trans e₂.toLieEquiv :=
  rfl

@[simp]
theorem refl_trans (e : TransposedPoissonEquiv mul₁ mul₂) : (refl mul₁).trans e = e := by
  ext; rfl

@[simp]
theorem trans_refl (e : TransposedPoissonEquiv mul₁ mul₂) : e.trans (refl mul₂) = e := by
  ext; rfl

/-- Inversion reverses composition of `TransposedPoissonEquiv`s. -/
@[simp]
theorem symm_trans (e₁ : TransposedPoissonEquiv mul₁ mul₂) (e₂ : TransposedPoissonEquiv mul₂ mul₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by
  ext; rfl

/-- Composition of `TransposedPoissonEquiv`s is associative. -/
theorem trans_assoc {L''' : Type*} [LieRing L'''] [LieAlgebra R L''']
    {mul₄ : L''' →ₗ[R] L''' →ₗ[R] L'''}
    (e₁ : TransposedPoissonEquiv mul₁ mul₂) (e₂ : TransposedPoissonEquiv mul₂ mul₃)
    (e₃ : TransposedPoissonEquiv mul₃ mul₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  ext; rfl

private lemma isTransposedPoissonMul_of_equiv
    {A B : Type*} [LieRing A] [LieAlgebra R A] [LieRing B] [LieAlgebra R B]
    {mA : A →ₗ[R] A →ₗ[R] A} {mB : B →ₗ[R] B →ₗ[R] B}
    (f : TransposedPoissonEquiv mA mB) (hmA : IsTransposedPoissonMul mA) :
    IsTransposedPoissonMul mB := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · calc mB x y = f (mA (f.symm x) (f.symm y)) := by
          rw [f.map_mul, f.apply_symm_apply, f.apply_symm_apply]
      _ = f (mA (f.symm y) (f.symm x)) := by rw [hmA.mul_comm]
      _ = mB y x := by rw [f.map_mul, f.apply_symm_apply, f.apply_symm_apply]
  · calc mB (mB x y) z = f (mA (mA (f.symm x) (f.symm y)) (f.symm z)) := by
          simp only [f.map_mul, f.apply_symm_apply]
      _ = f (mA (f.symm x) (mA (f.symm y) (f.symm z))) := by rw [hmA.mul_assoc]
      _ = mB x (mB y z) := by simp only [f.map_mul, f.apply_symm_apply]
  · have h := congrArg f (hmA.transposedLeibniz (f.symm x) (f.symm y) (f.symm z))
    rw [two_nsmul, f.map_add, ← two_nsmul, f.map_mul, f.map_lie, f.apply_symm_apply,
      f.apply_symm_apply, f.apply_symm_apply, f.map_add, f.map_lie, f.map_lie,
      f.map_mul, f.map_mul, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply] at h
    exact h

/-- `IsTransposedPoissonMul` transfers along a `TransposedPoissonEquiv`. -/
theorem isTransposedPoissonMul_iff (e : TransposedPoissonEquiv mul₁ mul₂) :
    IsTransposedPoissonMul mul₁ ↔ IsTransposedPoissonMul mul₂ :=
  ⟨isTransposedPoissonMul_of_equiv e, isTransposedPoissonMul_of_equiv e.symm⟩

/-- `IsTransposedPoissonAlgebra` transfers along a `TransposedPoissonEquiv`. -/
theorem isTransposedPoissonAlgebra_iff (e : TransposedPoissonEquiv mul₁ mul₂) :
    IsTransposedPoissonAlgebra mul₁ ↔ IsTransposedPoissonAlgebra mul₂ := by
  have hmul0 : mul₁ ≠ 0 ↔ mul₂ ≠ 0 := by
    constructor
    · intro hne h0
      apply hne
      ext x y
      apply e.toLieEquiv.injective
      change e (mul₁ x y) = e 0
      have hm := LinearMap.congr_fun (LinearMap.congr_fun h0 (e x)) (e y)
      rw [e.map_mul, hm, LinearMap.zero_apply, LinearMap.zero_apply, e.map_zero]
    · intro hne h0
      apply hne
      ext x y
      apply e.symm.toLieEquiv.injective
      change e.symm (mul₂ x y) = e.symm 0
      have hm := LinearMap.congr_fun (LinearMap.congr_fun h0 (e.symm x)) (e.symm y)
      rw [e.symm.map_mul, hm, LinearMap.zero_apply, LinearMap.zero_apply, e.symm.map_zero]
  have hbr : (∃ x y : L, ⁅x, y⁆ ≠ 0) ↔ (∃ x y : L', ⁅x, y⁆ ≠ 0) := by
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨e x, e y, fun h0 ↦ hxy (e.toLieEquiv.injective ?_)⟩
      change e ⁅x, y⁆ = e 0
      rw [e.map_lie, h0, e.map_zero]
    · rintro ⟨x, y, hxy⟩
      refine ⟨e.symm x, e.symm y, fun h0 ↦ hxy (e.symm.toLieEquiv.injective ?_)⟩
      change e.symm ⁅x, y⁆ = e.symm 0
      rw [e.symm.map_lie, h0, e.symm.map_zero]
  simp only [LieAlgebra.isTransposedPoissonAlgebra_iff, hmul0, hbr, e.isTransposedPoissonMul_iff]

end Basic

end TransposedPoissonEquiv

end Equivalence

/-! ### 2. Half-derivation bridge and rigidity -/

section HalfDerivationRigidity

/-- **Half-derivation bridge**: if `mul` is a transposed Poisson multiplication on `L` and
`(2 : R) * δ = 1`, then left multiplication `mul z` is a `δ`-derivation of `L` for every `z : L`. -/
theorem IsTransposedPoissonMul.isDeltaDerivation_mulLeft
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsTransposedPoissonMul mul)
    {δ : R} (hδ : (2 : R) * δ = 1) (z : L) :
    IsDeltaDerivation δ (mul z) := by
  intro x y
  have htl : (2 : R) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆ := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
    exact hmul.transposedLeibniz x y z
  rw [← htl, smul_smul, _root_.mul_comm δ (2 : R), hδ, one_smul]

/-- **Rigidity from absence of nontrivial `2⁻¹`-derivations**: over a field `K` with `(2 : K) ≠ 0`,
if `Module.rank K L ≠ 1` and every `(2 : K)⁻¹`-derivation of `L` is a scalar multiple of
`LinearMap.id`, then every `IsTransposedPoissonMul` on `L` is `0`. -/
theorem IsTransposedPoissonMul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : IsTransposedPoissonMul mul)
    (h2 : (2 : K) ≠ 0) (hrank : Module.rank K L ≠ 1)
    (hscal : ∀ φ : L →ₗ[K] L, IsDeltaDerivation ((2 : K)⁻¹) φ → ∃ c : K, φ = c • LinearMap.id) :
    mul = 0 := by
  rcases lt_trichotomy (Module.rank K L) 1 with hlt | heq | hdim
  · have hsub : Subsingleton L := by
      rw [← not_nontrivial_iff_subsingleton]
      intro hnt
      obtain ⟨x, hx⟩ := exists_ne (0 : L)
      have hli : LinearIndependent K (fun _ : Unit ↦ x) :=
        LinearIndependent.of_subsingleton (v := fun _ : Unit ↦ x) () hx
      have h1 : (1 : Cardinal) ≤ Module.rank K L := by
        simpa using hli.cardinal_lift_le_rank
      exact not_lt_of_ge h1 hlt
    ext x y
    exact Subsingleton.elim _ _
  · exact (hrank heq).elim
  · have hmul_left_zero : ∀ z : L, mul z = 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp
      · obtain ⟨c, hc⟩ := hscal (mul z) (hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ h2) z)
        obtain ⟨w, hzw⟩ := exists_linearIndependent_pair_of_one_lt_rank hdim hz
        obtain ⟨d, hd⟩ := hscal (mul w) (hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ h2) w)
        have hc_eq : mul z w = c • w := by
          simpa only [LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.congr_fun hc w
        have hd_eq : mul w z = d • z := by
          simpa only [LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.congr_fun hd z
        have hrel : d • z - c • w = 0 := by
          rw [← hd_eq, hmul.mul_comm w z, hc_eq, sub_self]
        have hlin : (-d) • z + c • w = 0 := by
          have : (-d) • z + c • w = -(d • z - c • w) := by
            rw [neg_smul, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
          rw [this, hrel, neg_zero]
        have hc0 : c = 0 := by
          have hcoef := (Fintype.linearIndependent_iff.mp hzw) (![-d, c])
            (by simpa [Fin.sum_univ_two] using hlin) 1
          exact hcoef
        rw [hc, hc0, zero_smul]
    ext z y
    simp [hmul_left_zero z]

/-- Non-abelian Lie algebras have rank strictly greater than `1`, hence `Module.rank K L ≠ 1`. -/
theorem one_lt_rank_of_exists_lie_ne_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hbr : ∃ x y : L, ⁅x, y⁆ ≠ 0) : (1 : Cardinal) < Module.rank K L := by
  obtain ⟨x, y, hxy⟩ := hbr
  have hli : LinearIndependent K ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      have hbr0 : ⁅g 0 • x + g 1 • y, y⁆ = 0 := by rw [hsum, zero_lie]
      rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_eq_zero] at hbr0
      exact hbr0.resolve_right hxy
    have hg1 : g 1 = 0 := by
      have hbr1 : ⁅x, g 0 • x + g 1 • y⁆ = 0 := by rw [hsum, lie_zero]
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add, smul_eq_zero] at hbr1
      exact hbr1.resolve_right hxy
    fin_cases i
    · exact hg0
    · exact hg1
  have h2le : (2 : Cardinal) ≤ Module.rank K L := by
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using hli.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) h2le

/-- **Non-abelian rigidity corollary**: over a field `K` with `(2 : K) ≠ 0`, if `L` is
non-abelian (`∃ x y : L, ⁅x, y⁆ ≠ 0`) and every `(2 : K)⁻¹`-derivation of `L` is a scalar
multiple of `LinearMap.id`, then every `IsTransposedPoissonMul` on `L` is `0`. -/
theorem IsTransposedPoissonMul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : IsTransposedPoissonMul mul)
    (h2 : (2 : K) ≠ 0) (hbr : ∃ x y : L, ⁅x, y⁆ ≠ 0)
    (hscal : ∀ φ : L →ₗ[K] L, IsDeltaDerivation ((2 : K)⁻¹) φ → ∃ c : K, φ = c • LinearMap.id) :
    mul = 0 :=
  hmul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id h2
    (ne_of_gt (one_lt_rank_of_exists_lie_ne_zero hbr)) hscal

/-- A non-abelian Lie algebra whose `(2 : K)⁻¹`-derivations are all scalar multiples of the
identity admits no `IsTransposedPoissonAlgebra` multiplication. -/
theorem not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h2 : (2 : K) ≠ 0)
    (hscal : ∀ φ : L →ₗ[K] L, IsDeltaDerivation ((2 : K)⁻¹) φ → ∃ c : K, φ = c • LinearMap.id)
    (mul : L →ₗ[K] L →ₗ[K] L) : ¬ IsTransposedPoissonAlgebra mul := by
  rintro ⟨hmul0, hbr, htp⟩
  exact hmul0 (htp.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id h2 hbr hscal)

end HalfDerivationRigidity

/-! ### 3. Hom-Lie structures and Filippov's theorem -/

section HomLieStructures

section Defs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-linear endomorphism `φ : L →ₗ[R] L` defines a *Hom-Lie structure* on the Lie
`R`-algebra `L` if `(L, ⁅·, ·⁆, φ)` satisfies the Hom-Jacobi identity
`⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0` for all `x, y, z : L`. -/
def IsHomLieStructure (φ : L →ₗ[R] L) : Prop :=
  ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0

/-- Definitional unfolding of `LieAlgebra.IsHomLieStructure`. -/
theorem isHomLieStructure_def (φ : L →ₗ[R] L) :
    IsHomLieStructure φ =
      ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0 :=
  rfl

/-- Characterization of `LieAlgebra.IsHomLieStructure`. -/
@[simp, grind =]
theorem isHomLieStructure_iff {φ : L →ₗ[R] L} :
    IsHomLieStructure φ ↔
      ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0 :=
  Iff.rfl

/-- Apply the Hom-Jacobi identity of `LieAlgebra.IsHomLieStructure`. -/
theorem IsHomLieStructure.jacobi {φ : L →ₗ[R] L} (hφ : IsHomLieStructure φ) (x y z : L) :
    ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0 :=
  hφ x y z

/-- The zero endomorphism is a Hom-Lie structure. -/
theorem isHomLieStructure_zero : IsHomLieStructure (0 : L →ₗ[R] L) :=
  fun _ _ _ ↦ by simp

/-- The identity endomorphism is a Hom-Lie structure (the ordinary Jacobi identity). -/
theorem isHomLieStructure_id : IsHomLieStructure (LinearMap.id : L →ₗ[R] L) :=
  fun x y z ↦ LieAlgebra.lieBracket_jacobi R L x y z

/-- Closure of `LieAlgebra.IsHomLieStructure` under addition. -/
theorem IsHomLieStructure.add {φ ψ : L →ₗ[R] L}
    (hφ : IsHomLieStructure φ) (hψ : IsHomLieStructure ψ) :
    IsHomLieStructure (φ + ψ) := fun x y z ↦ by
  simp only [LinearMap.add_apply, add_lie]
  calc (⁅φ x, ⁅y, z⁆⁆ + ⁅ψ x, ⁅y, z⁆⁆) +
        (⁅φ y, ⁅z, x⁆⁆ + ⁅ψ y, ⁅z, x⁆⁆) +
        (⁅φ z, ⁅x, y⁆⁆ + ⁅ψ z, ⁅x, y⁆⁆)
      = (⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆) +
          (⁅ψ x, ⁅y, z⁆⁆ + ⁅ψ y, ⁅z, x⁆⁆ + ⁅ψ z, ⁅x, y⁆⁆) := by abel
    _ = 0 := by rw [hφ x y z, hψ x y z, add_zero]

/-- Closure of `LieAlgebra.IsHomLieStructure` under negation. -/
theorem IsHomLieStructure.neg {φ : L →ₗ[R] L} (hφ : IsHomLieStructure φ) :
    IsHomLieStructure (-φ) := fun x y z ↦ by
  simp only [LinearMap.neg_apply, neg_lie]
  calc -⁅φ x, ⁅y, z⁆⁆ + -⁅φ y, ⁅z, x⁆⁆ + -⁅φ z, ⁅x, y⁆⁆
      = -(⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆) := by abel
    _ = 0 := by rw [hφ x y z, neg_zero]

/-- Closure of `LieAlgebra.IsHomLieStructure` under subtraction. -/
theorem IsHomLieStructure.sub {φ ψ : L →ₗ[R] L}
    (hφ : IsHomLieStructure φ) (hψ : IsHomLieStructure ψ) :
    IsHomLieStructure (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add hψ.neg

/-- Closure of `LieAlgebra.IsHomLieStructure` under `R`-scalar multiplication. -/
theorem IsHomLieStructure.smul (r : R) {φ : L →ₗ[R] L} (hφ : IsHomLieStructure φ) :
    IsHomLieStructure (r • φ) := fun x y z ↦ by
  simp only [LinearMap.smul_apply, smul_lie, ← smul_add, hφ x y z, smul_zero]

/-- Every scalar multiple `c • LinearMap.id` is a Hom-Lie structure. -/
theorem isHomLieStructure_smul_id (c : R) :
    IsHomLieStructure (c • (LinearMap.id : L →ₗ[R] L)) :=
  isHomLieStructure_id.smul c

variable (R L) in
/-- The `R`-submodule of all Hom-Lie twisting maps on a Lie `R`-algebra `L`. -/
def homLieSubmodule : Submodule R (Module.End R L) where
  carrier := {φ | IsHomLieStructure φ}
  zero_mem' := isHomLieStructure_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

variable (R L) in
/-- Carrier set definition of `LieAlgebra.homLieSubmodule`. -/
theorem homLieSubmodule_def :
    (homLieSubmodule R L : Set (Module.End R L)) = {φ | IsHomLieStructure φ} :=
  rfl

/-- Membership characterization for `LieAlgebra.homLieSubmodule`. -/
@[simp, grind =]
theorem mem_homLieSubmodule_iff {φ : Module.End R L} :
    φ ∈ homLieSubmodule R L ↔ IsHomLieStructure φ :=
  Iff.rfl

/-- A Hom-Lie structure `φ : L →ₗ[R] L` is *nontrivial* if it is not a scalar multiple of
`LinearMap.id`. -/
def IsNontrivialHomLieStructure (φ : L →ₗ[R] L) : Prop :=
  IsHomLieStructure φ ∧ ¬ ∃ c : R, φ = c • LinearMap.id

/-- Definitional unfolding of `LieAlgebra.IsNontrivialHomLieStructure`. -/
theorem isNontrivialHomLieStructure_def (φ : L →ₗ[R] L) :
    IsNontrivialHomLieStructure φ =
      (IsHomLieStructure φ ∧ ¬ ∃ c : R, φ = c • LinearMap.id) :=
  rfl

/-- Characterization of `LieAlgebra.IsNontrivialHomLieStructure`. -/
@[simp, grind =]
theorem isNontrivialHomLieStructure_iff {φ : L →ₗ[R] L} :
    IsNontrivialHomLieStructure φ ↔
      IsHomLieStructure φ ∧ ¬ ∃ c : R, φ = c • LinearMap.id :=
  Iff.rfl

/-- Underlying `IsHomLieStructure` of `IsNontrivialHomLieStructure`. -/
theorem IsNontrivialHomLieStructure.isHomLieStructure {φ : L →ₗ[R] L}
    (hφ : IsNontrivialHomLieStructure φ) : IsHomLieStructure φ :=
  hφ.1

/-- Non-scalar condition of `IsNontrivialHomLieStructure`. -/
theorem IsNontrivialHomLieStructure.not_exists_eq_smul_id {φ : L →ₗ[R] L}
    (hφ : IsNontrivialHomLieStructure φ) : ¬ ∃ c : R, φ = c • LinearMap.id :=
  hφ.2

/-- `0` is never a nontrivial Hom-Lie structure. -/
theorem not_isNontrivialHomLieStructure_zero :
    ¬ IsNontrivialHomLieStructure (0 : L →ₗ[R] L) := fun h ↦
  h.2 ⟨0, by simp⟩

/-- A scalar multiple `c • LinearMap.id` is never a nontrivial Hom-Lie structure. -/
theorem not_isNontrivialHomLieStructure_smul_id (c : R) :
    ¬ IsNontrivialHomLieStructure (c • (LinearMap.id : L →ₗ[R] L)) := fun h ↦
  h.2 ⟨c, rfl⟩

end Defs

section Transport

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Conjugating a Hom-Lie structure by a Lie algebra equivalence yields a Hom-Lie structure. -/
theorem IsHomLieStructure.conj (e : L ≃ₗ⁅R⁆ L') {φ : L →ₗ[R] L}
    (hφ : IsHomLieStructure φ) :
    IsHomLieStructure (e.toLinearEquiv.conj φ) := by
  intro x y z
  change ⁅e (φ (e.symm x)), ⁅y, z⁆⁆ + ⁅e (φ (e.symm y)), ⁅z, x⁆⁆ +
    ⁅e (φ (e.symm z)), ⁅x, y⁆⁆ = 0
  have h := congrArg e (hφ (e.symm x) (e.symm y) (e.symm z))
  simpa only [map_add, e.map_lie, e.apply_symm_apply, map_zero] using h

/-- Conjugation by a Lie algebra equivalence preserves and reflects Hom-Lie structures. -/
theorem isHomLieStructure_conj_iff (e : L ≃ₗ⁅R⁆ L') {φ : L →ₗ[R] L} :
    IsHomLieStructure (e.toLinearEquiv.conj φ) ↔ IsHomLieStructure φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have heq : e.symm.toLinearEquiv.conj (e.toLinearEquiv.conj φ) = φ := by
    ext x
    change e.symm (e (φ (e.symm (e x)))) = φ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rwa [heq] at h'

/-- Conjugation by a Lie algebra equivalence preserves and reflects nontrivial Hom-Lie
structures. -/
theorem isNontrivialHomLieStructure_conj_iff (e : L ≃ₗ⁅R⁆ L') {φ : L →ₗ[R] L} :
    IsNontrivialHomLieStructure (e.toLinearEquiv.conj φ) ↔ IsNontrivialHomLieStructure φ := by
  simp only [isNontrivialHomLieStructure_iff, isHomLieStructure_conj_iff]
  refine and_congr_right' (not_congr ?_)
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext x
    have hx := LinearMap.congr_fun hc (e x)
    change e (φ (e.symm (e x))) = c • e x at hx
    rw [e.symm_apply_apply, ← _root_.map_smul] at hx
    exact e.injective hx
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext x
    change e (c • e.symm x) = c • x
    rw [_root_.map_smul, e.apply_symm_apply]

end Transport

section Filippov

/-- **Filippov's quadratic Hom-Lie identity** (characteristic-free over any commutative ring `R`):
if `φ : L →ₗ[R] L` is a `δ`-derivation of `L`, then
`(δ * (1 - δ)) • (⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆) = 0` for all `x, y, z : L`. -/
theorem IsDeltaDerivation.smul_homLie_jacobi_eq_zero
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) (x y z : L) :
    (δ * (1 - δ)) • (⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆) = 0 := by
  set S : L := ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆
  have hjac : ∀ a b c : L, ⁅b, ⁅c, φ a⁆⁆ + ⁅c, ⁅φ a, b⁆⁆ = -⁅φ a, ⁅b, c⁆⁆ := fun a b c ↦ by
    have hj := LieAlgebra.lieBracket_jacobi R L (φ a) b c
    simp only [LieAlgebra.lieBracket_apply, add_assoc] at hj
    exact eq_neg_of_add_eq_zero_right hj
  have hzero : φ ⁅x, ⁅y, z⁆⁆ + φ ⁅y, ⁅z, x⁆⁆ + φ ⁅z, ⁅x, y⁆⁆ = 0 := by
    have hj := LieAlgebra.lieBracket_jacobi R L x y z
    simp only [LieAlgebra.lieBracket_apply] at hj
    rw [← map_add, ← map_add, hj, map_zero]
  have hexp : ∀ a b c : L,
      φ ⁅a, ⁅b, c⁆⁆ = δ • ⁅φ a, ⁅b, c⁆⁆ + (δ * δ) • (⁅a, ⁅φ b, c⁆⁆ + ⁅a, ⁅b, φ c⁆⁆) := by
    intro a b c
    rw [hφ.map_lie a ⁅b, c⁆, hφ.map_lie b c, lie_smul, lie_add, smul_add, smul_smul]
  have hsum : φ ⁅x, ⁅y, z⁆⁆ + φ ⁅y, ⁅z, x⁆⁆ + φ ⁅z, ⁅x, y⁆⁆ =
      δ • S + (δ * δ) • (-S) := by
    rw [hexp x y z, hexp y z x, hexp z x y]
    have hrearr1 :
        (δ • ⁅φ x, ⁅y, z⁆⁆ + (δ * δ) • (⁅x, ⁅φ y, z⁆⁆ + ⁅x, ⁅y, φ z⁆⁆)) +
          (δ • ⁅φ y, ⁅z, x⁆⁆ + (δ * δ) • (⁅y, ⁅φ z, x⁆⁆ + ⁅y, ⁅z, φ x⁆⁆)) +
          (δ • ⁅φ z, ⁅x, y⁆⁆ + (δ * δ) • (⁅z, ⁅φ x, y⁆⁆ + ⁅z, ⁅x, φ y⁆⁆)) =
        δ • S + (δ * δ) • ((⁅y, ⁅z, φ x⁆⁆ + ⁅z, ⁅φ x, y⁆⁆) +
          (⁅z, ⁅x, φ y⁆⁆ + ⁅x, ⁅φ y, z⁆⁆) + (⁅x, ⁅y, φ z⁆⁆ + ⁅y, ⁅φ z, x⁆⁆)) := by
      simp only [S, smul_add]
      abel
    rw [hrearr1, hjac x y z, hjac y z x, hjac z x y]
    have hnegS : -⁅φ x, ⁅y, z⁆⁆ + -⁅φ y, ⁅z, x⁆⁆ + -⁅φ z, ⁅x, y⁆⁆ = -S := by
      simp only [S]
      abel
    rw [hnegS]
  have hrel : (δ * (1 - δ)) • S = 0 := by
    calc (δ * (1 - δ)) • S = (δ - δ * δ) • S := by ring_nf
      _ = δ • S + (δ * δ) • (-S) := by rw [sub_smul, smul_neg, sub_eq_add_neg]
      _ = φ ⁅x, ⁅y, z⁆⁆ + φ ⁅y, ⁅z, x⁆⁆ + φ ⁅z, ⁅x, y⁆⁆ := hsum.symm
      _ = 0 := hzero
  exact hrel

/-- **Filippov's theorem**: over an integral domain `R` with torsion-free Lie algebra `L` (in
particular over any field), every `δ`-derivation with `δ ≠ 0` and `δ ≠ 1` induces a Hom-Lie
structure on `L`. -/
theorem IsDeltaDerivation.isHomLieStructure
    {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L]
    [Module.IsTorsionFree R L] {δ : R} {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    IsHomLieStructure φ := by
  intro x y z
  have hmul0 : δ * (1 - δ) ≠ 0 := mul_ne_zero hδ0 (sub_ne_zero.mpr hδ1.symm)
  exact (smul_eq_zero.mp (hφ.smul_homLie_jacobi_eq_zero x y z)).resolve_left hmul0

/-- **Filippov's nontriviality corollary**: over an integral domain `R` with torsion-free Lie
algebra `L`, any non-scalar `δ`-derivation with `δ ≠ 0` and `δ ≠ 1` gives a nontrivial Hom-Lie
structure on `L`. -/
theorem IsDeltaDerivation.isNontrivialHomLieStructure
    {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L]
    [Module.IsTorsionFree R L] {δ : R} {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (hns : ¬ ∃ c : R, φ = c • LinearMap.id) :
    IsNontrivialHomLieStructure φ :=
  ⟨hφ.isHomLieStructure hδ0 hδ1, hns⟩

/-- Left multiplication by any `z : L` in a transposed Poisson multiplication over a ring with
invertible `2` defines a Hom-Lie structure on `L` (via
`LinearMap.IsTransposedPoissonBracket.homLie_jacobi`). -/
theorem IsTransposedPoissonMul.isHomLieStructure_mulLeft
    {R L : Type*} [CommRing R] [Invertible (2 : R)] [LieRing L] [LieAlgebra R L]
    {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsTransposedPoissonMul mul) (z : L) :
    IsHomLieStructure (mul z) := by
  let _ := nonUnitalCommRingOfMul mul hmul.mul_comm hmul.mul_assoc
  have hB := hmul.isTransposedPoissonBracket
  intro x y w
  have hj := congrArg TransposedCarrier.val (hB.homLie_jacobi ⟨z⟩ ⟨x⟩ ⟨y⟩ ⟨w⟩)
  simpa [mul_val_of_nonUnitalCommRingOfMul] using hj

end Filippov

end HomLieStructures

/-! ### 4. Nontrivial concrete witnesses and dimension sharpness -/

section Witnesses

section HeisenbergWitnesses

/-- Nonzero commutative associative multiplication on `TauCeti.heisenberg ℚ` defined by
`mul A B = (A 0 1 * B 0 1) • z` (i.e. `x · x = z` on the basis `(x, y, z)`). -/
def heisenbergWitnessMul :
    TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ :=
  LinearMap.mk₂ ℚ
    (fun A B ↦
      ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 1 * (B : Matrix (Fin 3) (Fin 3) ℚ) 0 1) •
        TauCeti.heisenbergZ ℚ)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

@[simp, grind =]
theorem heisenbergWitnessMul_apply (A B : TauCeti.heisenberg ℚ) :
    heisenbergWitnessMul A B =
      ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 1 * (B : Matrix (Fin 3) (Fin 3) ℚ) 0 1) •
        TauCeti.heisenbergZ ℚ :=
  rfl

/-- Positive witness: `heisenbergWitnessMul` defines a nontrivial transposed Poisson algebra
structure (`IsTransposedPoissonAlgebra`) on `TauCeti.heisenberg ℚ`. -/
theorem isTransposedPoissonAlgebra_heisenbergWitnessMul :
    IsTransposedPoissonAlgebra heisenbergWitnessMul := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hz := LinearMap.congr_fun
      (LinearMap.congr_fun h0 (TauCeti.heisenbergX ℚ)) (TauCeti.heisenbergX ℚ)
    simp only [heisenbergWitnessMul_apply, TauCeti.coe_heisenbergX, Matrix.single_apply_same,
      mul_one, one_smul, LinearMap.zero_apply] at hz
    exact TauCeti.heisenbergZ_ne_zero hz
  · refine ⟨TauCeti.heisenbergX ℚ, TauCeti.heisenbergY ℚ, ?_⟩
    rw [TauCeti.lie_heisenbergX_heisenbergY]
    exact TauCeti.heisenbergZ_ne_zero
  · refine ⟨fun A B ↦ ?_, fun A B C ↦ ?_, fun A B C ↦ ?_⟩
    · simp only [heisenbergWitnessMul_apply, mul_comm]
    · simp only [heisenbergWitnessMul_apply, SetLike.val_smul, TauCeti.coe_heisenbergZ,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      norm_num
    · have hbr : ((⁅A, B⁆ : TauCeti.heisenberg ℚ) : Matrix (Fin 3) (Fin 3) ℚ) 0 1 = 0 := by
        rw [TauCeti.lie_eq_smul_heisenbergZ]
        simp
      simp only [heisenbergWitnessMul_apply, hbr, mul_zero, zero_smul, nsmul_zero,
        smul_lie, TauCeti.heisenbergZ_lie, lie_smul, TauCeti.lie_heisenbergZ]
      simp

/-- Positive Hom-Lie witness on `TauCeti.heisenberg ℚ`: left multiplication by `x` in
`heisenbergWitnessMul` is a nontrivial Hom-Lie structure arising from a `2⁻¹`-derivation. -/
theorem isNontrivialHomLieStructure_heisenbergWitnessMul_left :
    IsNontrivialHomLieStructure (heisenbergWitnessMul (TauCeti.heisenbergX ℚ)) := by
  have htp := isTransposedPoissonAlgebra_heisenbergWitnessMul.isTransposedPoissonMul
  have hdelta : IsDeltaDerivation ((2 : ℚ)⁻¹)
      (heisenbergWitnessMul (TauCeti.heisenbergX ℚ)) :=
    htp.isDeltaDerivation_mulLeft (by norm_num) (TauCeti.heisenbergX ℚ)
  refine hdelta.isNontrivialHomLieStructure (by norm_num) (by norm_num) ?_
  rintro ⟨c, hc⟩
  have hx := congrArg (fun M : TauCeti.heisenberg ℚ ↦ (M : Matrix (Fin 3) (Fin 3) ℚ) 0 2)
    (LinearMap.congr_fun hc (TauCeti.heisenbergX ℚ))
  simp only [heisenbergWitnessMul_apply, TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergZ,
    LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul, Matrix.smul_apply,
    smul_eq_mul] at hx
  norm_num [Matrix.single_apply] at hx

/-- Commutative associative multiplication `mul A B = (A 0 2 * B 0 2) • z` on
`TauCeti.heisenberg ℚ` (i.e. `z · z = z`). -/
def heisenbergNonTPMul :
    TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ :=
  LinearMap.mk₂ ℚ
    (fun A B ↦
      ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 * (B : Matrix (Fin 3) (Fin 3) ℚ) 0 2) •
        TauCeti.heisenbergZ ℚ)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

@[simp, grind =]
theorem heisenbergNonTPMul_apply (A B : TauCeti.heisenberg ℚ) :
    heisenbergNonTPMul A B =
      ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 * (B : Matrix (Fin 3) (Fin 3) ℚ) 0 2) •
        TauCeti.heisenbergZ ℚ :=
  rfl

/-- Negative witness on `TauCeti.heisenberg ℚ`: `heisenbergNonTPMul` is commutative and
associative, yet fails `IsTransposedPoissonMul` (the transposed Leibniz rule fails on
`(x, y, z)`). -/
theorem not_isTransposedPoissonMul_heisenbergNonTPMul :
    ¬ IsTransposedPoissonMul heisenbergNonTPMul := by
  intro htp
  have htl := htp.transposedLeibniz
    (TauCeti.heisenbergX ℚ) (TauCeti.heisenbergY ℚ) (TauCeti.heisenbergZ ℚ)
  rw [TauCeti.lie_heisenbergX_heisenbergY] at htl
  have h02 := congrArg (fun M : TauCeti.heisenberg ℚ ↦ (M : Matrix (Fin 3) (Fin 3) ℚ) 0 2) htl
  simp only [heisenbergNonTPMul_apply, TauCeti.coe_heisenbergZ, TauCeti.coe_heisenbergX,
    TauCeti.coe_heisenbergY] at h02
  simp [two_nsmul] at h02

end HeisenbergWitnesses

section Sl2Witnesses

/-- Negative transposed-Poisson witness (rigidity) on `sl (Fin 2) ℚ`: every
`IsTransposedPoissonMul` on `sl (Fin 2) ℚ` is `0`. -/
theorem eq_zero_of_isTransposedPoissonMul_slFinTwo
    (mul : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ]
      SpecialLinear.sl (Fin 2) ℚ)
    (hmul : IsTransposedPoissonMul mul) :
    mul = 0 := by
  refine hmul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id (by norm_num) ?_ ?_
  · refine ⟨SpecialLinear.single 0 1 (by decide) 1, SpecialLinear.single 1 0 (by decide) 1, ?_⟩
    rw [TauCeti.lie_single_single_eq_singleSubSingle]
    exact TauCeti.singleSubSingle_ne_zero (by decide) one_ne_zero
  · intro φ hφ
    exact SpecialLinear.exists_eq_smul_id_of_isDeltaDerivation_inv_two_of_ne_zero
      (by norm_num) (by norm_num) hφ

/-- `sl (Fin 2) ℚ` admits no nontrivial transposed Poisson algebra structure. -/
theorem not_isTransposedPoissonAlgebra_slFinTwo
    (mul : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ]
      SpecialLinear.sl (Fin 2) ℚ) :
    ¬ IsTransposedPoissonAlgebra mul := fun h ↦
  h.mul_ne_zero (eq_zero_of_isTransposedPoissonMul_slFinTwo mul h.isTransposedPoissonMul)

/-- Positive Hom-Lie witness on `sl (Fin 2) ℚ`: Filippov's `(-1)`-derivation
`SpecialLinear.slFinTwoNegOneDeriv ℚ` defines a nontrivial Hom-Lie structure on `sl (Fin 2) ℚ`. -/
theorem isNontrivialHomLieStructure_slFinTwoNegOneDeriv :
    IsNontrivialHomLieStructure (SpecialLinear.slFinTwoNegOneDeriv ℚ) := by
  refine (SpecialLinear.isDeltaDerivation_slFinTwoNegOneDeriv ℚ).isNontrivialHomLieStructure
    (by norm_num) (by norm_num) ?_
  rintro ⟨c, hc⟩
  have h10 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 1 0)
    (LinearMap.congr_fun hc (SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ)))
  simp only [SpecialLinear.slFinTwoNegOneDeriv_apply, SpecialLinear.val_single,
    Matrix.single_apply, LinearMap.smul_apply, LinearMap.id_apply,
    SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Fin.isValue] at h10
  have hc0 : c = 0 := by
    have h10' : (0 : ℚ) = c := by simpa using h10
    exact h10'.symm
  rw [hc0, zero_smul] at hc
  exact SpecialLinear.slFinTwoNegOneDeriv_ne_zero ℚ hc

/-- Projection onto the root vector `E₀₁` in `sl (Fin 2) ℚ`, used as a negative Hom-Lie witness. -/
def slFinTwoProjE01 : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ where
  toFun A := A.val 0 1 • SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  map_add' A B := by simp [add_smul]
  map_smul' r A := by simp [mul_smul]

@[simp, grind =]
theorem slFinTwoProjE01_apply (A : SpecialLinear.sl (Fin 2) ℚ) :
    slFinTwoProjE01 A = A.val 0 1 • SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ) :=
  rfl

/-- Negative Hom-Lie witness on `sl (Fin 2) ℚ`: `slFinTwoProjE01` fails `IsHomLieStructure`. -/
theorem not_isHomLieStructure_slFinTwoProjE01 :
    ¬ IsHomLieStructure slFinTwoProjE01 := by
  intro h
  let e : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.single 0 1 (by decide) (1 : ℚ)
  let h0 : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.singleSubSingle 0 1 (1 : ℚ)
  let f : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.single 1 0 (by decide) (1 : ℚ)
  have hj := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 0) (h e h0 f)
  have he : slFinTwoProjE01 e = e := by
    ext a b
    simp [e, slFinTwoProjE01_apply]
  have hh0 : slFinTwoProjE01 h0 = 0 := by
    ext a b
    simp [h0, slFinTwoProjE01_apply]
  have hf : slFinTwoProjE01 f = 0 := by
    ext a b
    simp [f, slFinTwoProjE01_apply]
  have hbr : ⁅h0, f⁆ = -((2 : ℚ) • f) := by
    simp [h0, f]
  have hef : ⁅e, f⁆ = h0 := by
    simp [e, f, h0]
  rw [he, hh0, hf, zero_lie, zero_lie, add_zero, add_zero, hbr, lie_neg, lie_smul, hef,
    NegMemClass.coe_neg, SetLike.val_smul, Matrix.neg_apply, Matrix.smul_apply,
    SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul] at hj
  simp at hj

end Sl2Witnesses

section RatSharpness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Dimension-`1` sharpness witness on `ℚ`**: viewing `ℚ` as a `1`-dimensional abelian Lie
algebra over `ℚ`, `(2 : ℚ) ≠ 0`, `Module.rank ℚ ℚ = 1`, every `(2 : ℚ)⁻¹`-derivation of `ℚ` is
a scalar multiple of `LinearMap.id`, and yet `LinearMap.mul ℚ ℚ` is a nonzero transposed Poisson
multiplication. Thus `Module.rank K L ≠ 1` cannot be dropped from
`IsTransposedPoissonMul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id`. -/
theorem sharpness_one_dim_rat :
    (2 : ℚ) ≠ 0 ∧
      Module.rank ℚ ℚ = 1 ∧
      (∀ φ : ℚ →ₗ[ℚ] ℚ, IsDeltaDerivation ((2 : ℚ)⁻¹) φ → ∃ c : ℚ, φ = c • LinearMap.id) ∧
      IsTransposedPoissonMul (LinearMap.mul ℚ ℚ) ∧
      (LinearMap.mul ℚ ℚ : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) ≠ 0 := by
  refine ⟨by norm_num, Module.rank_self ℚ, ?_, ?_, ?_⟩
  · intro φ _
    refine ⟨φ 1, LinearMap.ext fun x ↦ ?_⟩
    calc φ x = φ (x • (1 : ℚ)) := by simp
      _ = x • φ 1 := φ.map_smul x 1
      _ = (φ 1 • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x := by simp [_root_.mul_comm]
  · refine ⟨fun x y ↦ _root_.mul_comm x y, fun x y z ↦ _root_.mul_assoc x y z, fun x y z ↦ ?_⟩
    have hlie : ∀ a b : ℚ, ⁅a, b⁆ = 0 := fun a b ↦ by
      rw [LieRing.of_associative_ring_bracket, _root_.mul_comm, sub_self]
    simp [hlie]
  · intro h0
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 1) 1
    simp at h1

end RatSharpness

end Witnesses

end LieAlgebra
