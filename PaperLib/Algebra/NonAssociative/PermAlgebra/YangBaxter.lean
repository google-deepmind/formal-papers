module

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Bialgebra
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Finiteness.Prod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coboundary Perm Bialgebras, Perm Yang-Baxter Equation, and `O`-Operators

Theory of symmetric tensors, coboundary perm bialgebras, the classical perm Yang-Baxter equation
(`PYBE`), `O`-operators on perm algebras, and their semidirect-product correspondence over an
arbitrary commutative ring `R`.

## Main declarations

- `PermAlgebra.IsSymmTensor`, `PermAlgebra.coboundaryComul`.
- `PermAlgebra.leg13Mul12`, `PermAlgebra.leg13Mul23`, `PermAlgebra.leg23Mul12`,
  `PermAlgebra.leg12Mul23`, `PermAlgebra.leg23Mul13`, `PermAlgebra.leg12Mul13`,
  `PermAlgebra.leg13Mul32`, `PermAlgebra.leg32Mul12`, `PermAlgebra.leg12Mul32`.
- `PermAlgebra.permYBETensor`, `PermAlgebra.permQTens`, `PermAlgebra.permJTens`,
  `PermAlgebra.permTTens`, `PermAlgebra.permMTens`, `PermAlgebra.IsPermYBESolution`,
  `PermAlgebra.isBialgebra_coboundaryComul_iff`,
  `PermAlgebra.IsPermYBESolution.isBialgebra_coboundaryComul`.
- `PermAlgebra.tensorSharp`, `PermAlgebra.apply_tensorSharp`,
  `PermAlgebra.apply_tensorSharp_symm`, `PermAlgebra.IsOOperator`,
  `PermAlgebra.isPermYBESolution_iff_isOOperator`, `PermAlgebra.semidirectOOpTensor`,
  `PermAlgebra.semidirectOOpTensor_add_comm_isSymmTensor`,
  `PermAlgebra.isPermYBESolution_semidirect_iff_isOOperator`.
- `PermAlgebra.rightProj_coboundary_symm_witness`,
  `PermAlgebra.rightProj_coboundary_nonsymm_witness`,
  `PermAlgebra.rightProj_symm_not_isPermYBESolution`,
  `PermAlgebra.rightProj_oOperator_semidirect_witness`.

## References

* Tianshui Ma, Feiyan Song, *Admissible Yang-Baxter equation for Nijenhuis perm algebras*,
  arXiv:2410.07496 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PermAlgebra

open scoped TensorProduct

/-! ### 1. Coboundary Perm Bialgebras and the Perm Yang-Baxter Equation -/

section Coboundary
variable {R A B V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]

private lemma dualDistrib_comm (ξ η : Module.Dual R A) (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) ((TensorProduct.comm R A A).toLinearMap z) =
      TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ξ) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm]
  | add _ _ hu hv => simp only [map_add, hu, hv]

private def tripleDualEval (ξ η ζ : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (ξ ⊗ₜ[R] TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ζ))

private lemma tripleDualEval_tmul (ξ η ζ : Module.Dual R A) (a b c : A) :
    tripleDualEval ξ η ζ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = ξ a * η b * ζ c := by
  simp [tripleDualEval, mul_assoc]

/-- A tensor `r : A ⊗[R] A` is *symmetric* if `TensorProduct.comm R A A r = r`. -/
def IsSymmTensor (r : A ⊗[R] A) : Prop := TensorProduct.comm R A A r = r

theorem isSymmTensor_def (r : A ⊗[R] A) :
    IsSymmTensor r = (TensorProduct.comm R A A r = r) := by rfl

@[simp, grind =] theorem isSymmTensor_iff {r : A ⊗[R] A} :
    IsSymmTensor r ↔ TensorProduct.comm R A A r = r := by rfl

theorem isSymmTensor_zero : IsSymmTensor (0 : A ⊗[R] A) := by simp

theorem isSymmTensor_add_comm (r : A ⊗[R] A) :
    IsSymmTensor (r + TensorProduct.comm R A A r) := by
  rw [isSymmTensor_iff, map_add, TensorProduct.comm_comm, add_comm]

/-- Coboundary comultiplication induced by `r : A ⊗[R] A`:
`x ↦ (leftMul mul x).rTensor A r + (leftMul mul x).lTensor A r - (rightMul mul x).lTensor A r`. -/
def coboundaryComul (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A :=
  ((LinearMap.rTensorHom A).flip r + (LinearMap.lTensorHom A).flip r) ∘ₗ leftMul mul -
    (LinearMap.lTensorHom A).flip r ∘ₗ rightMul mul

theorem coboundaryComul_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    coboundaryComul mul r =
      ((LinearMap.rTensorHom A).flip r + (LinearMap.lTensorHom A).flip r) ∘ₗ leftMul mul -
        (LinearMap.lTensorHom A).flip r ∘ₗ rightMul mul := by rfl

theorem coboundaryComul_apply (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x : A) :
    coboundaryComul mul r x = (leftMul mul x).rTensor A r + (leftMul mul x).lTensor A r -
      (rightMul mul x).lTensor A r := by rfl

@[simp, grind =] theorem coboundaryComul_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b x : A) :
    coboundaryComul mul (a ⊗ₜ[R] b) x =
      (mul x a) ⊗ₜ[R] b + a ⊗ₜ[R] (mul x b) - a ⊗ₜ[R] (mul b x) := by
  simp only [coboundaryComul_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    leftMul_apply, rightMul_apply]

@[simp, grind =] theorem coboundaryComul_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    coboundaryComul mul (0 : A ⊗[R] A) = 0 := by ext x; simp [coboundaryComul_apply]

private def coboundaryHom (mul : A →ₗ[R] A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A where
  toFun := coboundaryComul mul
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coboundaryComul_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coboundaryComul_apply, LinearMap.smul_apply, map_smul, smul_add, smul_sub,
      RingHom.id_apply]

private lemma bilinear_diag_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (H : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] M)
    (hDiag : ∀ a b : A, H (a ⊗ₜ[R] b) (a ⊗ₜ[R] b) = 0)
    (hSkew : ∀ a b c d : A, H (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) + H (c ⊗ₜ[R] d) (a ⊗ₜ[R] b) = 0)
    (r : A ⊗[R] A) : H r r = 0 := by
  have hSkewAll : ∀ r₁ r₂ : A ⊗[R] A, H r₁ r₂ + H r₂ r₁ = 0 := fun r₁ r₂ ↦ by
    induction r₁ using TensorProduct.inductionOn with
    | tmul a b => induction r₂ using TensorProduct.inductionOn with
      | tmul c d => exact hSkew a b c d
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, hu, hv, zero_add]
    | add u v hu hv =>
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, hu, hv, zero_add]
  induction r using TensorProduct.inductionOn with
  | tmul a b => exact hDiag a b
  | add u v hu hv =>
    have hsplit : H (u + v) (u + v) = (H u u + H v v) + (H u v + H v u) := by
      simp only [map_add, LinearMap.add_apply]; abel
    rw [hsplit, hu, hv, hSkewAll u v, zero_add, add_zero]

private def curryTensor2 (f : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A)) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) where
  toFun u := f ∘ₗ TensorProduct.mk R (A ⊗[R] A) (A ⊗[R] A) u
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    dsimp only [LinearMap.comp_apply, TensorProduct.mk_apply, RingHom.id_apply,
      LinearMap.smul_apply]
    rw [← TensorProduct.smul_tmul', map_smul]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ (mul a c) ⊗ (d ⊗ b)` (`r₁₃ r'₁₂`). -/
def leg13Mul12 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  curryTensor2 <| TensorProduct.map (TensorProduct.uncurry (.id R) A A A mul)
    (TensorProduct.comm R A A).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap

@[simp, grind =] theorem leg13Mul12_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg13Mul12 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = mul a c ⊗ₜ[R] (d ⊗ₜ[R] b) := by
  simp [leg13Mul12, curryTensor2]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ a ⊗ (c ⊗ mul b d)` (`r₁₃ r'₂₃`). -/
def leg13Mul23 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  curryTensor2 <| (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.uncurry (.id R) A A A mul) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap

@[simp, grind =] theorem leg13Mul23_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg13Mul23 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] mul b d) := by
  simp [leg13Mul23, curryTensor2]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ c ⊗ (mul a d ⊗ b)` (`r₂₃ r'₁₂`). -/
def leg23Mul12 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  curryTensor2 <| (TensorProduct.map (TensorProduct.uncurry (.id R) A A A mul.flip)
      LinearMap.id ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap).lTensor A ∘ₗ
    (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
    (TensorProduct.comm R (A ⊗[R] A) (A ⊗[R] A)).toLinearMap

@[simp, grind =] theorem leg23Mul12_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg23Mul12 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (mul a d ⊗ₜ[R] b) := by
  simp [leg23Mul12, curryTensor2]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ a ⊗ (mul b c ⊗ d)` (`r₁₂ r'₂₃`). -/
def leg12Mul23 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  curryTensor2 <| ((TensorProduct.uncurry (.id R) A A A mul).rTensor A ∘ₗ
      (TensorProduct.assoc R A A A).symm.toLinearMap).lTensor A ∘ₗ
    (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap

@[simp, grind =] theorem leg12Mul23_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg12Mul23 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (mul b c ⊗ₜ[R] d) := by
  simp [leg12Mul23, curryTensor2]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ c ⊗ (a ⊗ mul b d)` (`r₂₃ r'₁₃`). -/
def leg23Mul13 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  curryTensor2 <| (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.comm R A A).toLinearMap
      (TensorProduct.uncurry (.id R) A A A mul) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap

@[simp, grind =] theorem leg23Mul13_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg23Mul13 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (a ⊗ₜ[R] mul b d) := by
  simp [leg23Mul13, curryTensor2]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ (mul a c) ⊗ (b ⊗ d)` (`r₁₂ r'₁₃`). -/
def leg12Mul13 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.llcomp R (A ⊗[R] A) _ _ ((TensorProduct.comm R A A).toLinearMap.lTensor A) ∘ₗ
    leg13Mul12 mul

@[simp, grind =] theorem leg12Mul13_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg12Mul13 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = mul a c ⊗ₜ[R] (b ⊗ₜ[R] d) := by simp [leg12Mul13]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ a ⊗ (d ⊗ mul b c)` (`r₁₃ r'₃₂`). -/
def leg13Mul32 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (leg13Mul23 mul).compl₂ (TensorProduct.comm R A A).toLinearMap

@[simp, grind =] theorem leg13Mul32_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg13Mul32 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (d ⊗ₜ[R] mul b c) := by simp [leg13Mul32]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ c ⊗ (mul b d ⊗ a)` (`r₃₂ r'₁₂`). -/
def leg32Mul12 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (leg23Mul12 mul).comp (TensorProduct.comm R A A).toLinearMap

@[simp, grind =] theorem leg32Mul12_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg32Mul12 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (mul b d ⊗ₜ[R] a) := by simp [leg32Mul12]

/-- Leg product `(a ⊗ b, c ⊗ d) ↦ a ⊗ (mul b d ⊗ c)` (`r₁₂ r'₃₂`). -/
def leg12Mul32 (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (leg12Mul23 mul).compl₂ (TensorProduct.comm R A A).toLinearMap

@[simp, grind =] theorem leg12Mul32_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg12Mul32 mul (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (mul b d ⊗ₜ[R] c) := by simp [leg12Mul32]

/-- Perm Yang-Baxter tensor `P(r) = r₁₃ r₁₂ - r₁₃ r₂₃ + r₂₃ r₁₂ - r₁₂ r₂₃`. -/
def permYBETensor (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg13Mul12 mul r r - leg13Mul23 mul r r + leg23Mul12 mul r r - leg12Mul23 mul r r

theorem permYBETensor_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : permYBETensor mul r =
    leg13Mul12 mul r r - leg13Mul23 mul r r + leg23Mul12 mul r r - leg12Mul23 mul r r := by rfl

/-- Coassociativity obstruction tensor `Q(r) = r₁₂ r₁₃ - r₁₂ r₂₃ - r₁₃ r₂₃ + r₂₃ r₁₃`. -/
def permQTens (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12Mul13 mul r r - leg12Mul23 mul r r - leg13Mul23 mul r r + leg23Mul13 mul r r

theorem permQTens_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : permQTens mul r =
    leg12Mul13 mul r r - leg12Mul23 mul r r - leg13Mul23 mul r r + leg23Mul13 mul r r := by rfl

/-- Right-cocommutativity leg-1 tensor
`J(r) = r₁₃ r₃₂ - r₁₂ r₂₃ + r₁₂ r₃₂ - r₃₂ r₁₂ - r₁₃ r₂₃ + r₂₃ r₁₃`. -/
def permJTens (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg13Mul32 mul r r - leg12Mul23 mul r r + leg12Mul32 mul r r - leg32Mul12 mul r r -
    leg13Mul23 mul r r + leg23Mul13 mul r r

theorem permJTens_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : permJTens mul r =
    leg13Mul32 mul r r - leg12Mul23 mul r r + leg12Mul32 mul r r - leg32Mul12 mul r r -
      leg13Mul23 mul r r + leg23Mul13 mul r r := by rfl

/-- Right-cocommutativity leg-2 tensor `T(r) = r₁₂ r₃₂ - r₁₂ r₂₃`. -/
def permTTens (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12Mul32 mul r r - leg12Mul23 mul r r

theorem permTTens_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    permTTens mul r = leg12Mul32 mul r r - leg12Mul23 mul r r := by rfl

/-- Right-cocommutativity leg-3 tensor `M(r) = r₁₃ r₃₂ - r₁₃ r₂₃`. -/
def permMTens (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg13Mul32 mul r r - leg13Mul23 mul r r

theorem permMTens_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    permMTens mul r = leg13Mul32 mul r r - leg13Mul23 mul r r := by rfl

/-- A tensor `r : A ⊗[R] A` solves the *perm Yang-Baxter equation* (`PYBE`) for `mul` if
`permYBETensor mul r = 0`. -/
def IsPermYBESolution (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : Prop :=
  permYBETensor mul r = 0

theorem isPermYBESolution_def (mul : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    IsPermYBESolution mul r = (permYBETensor mul r = 0) := by rfl

@[simp, grind =] theorem isPermYBESolution_iff {mul : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A} :
    IsPermYBESolution mul r ↔ permYBETensor mul r = 0 := by rfl

theorem isPermYBESolution_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    IsPermYBESolution mul (0 : A ⊗[R] A) := by simp [isPermYBESolution_iff, permYBETensor_def]

private lemma coboundary_coassoc_eq {mul : A →ₗ[R] A →ₗ[R] A} (hmul : LinearMap.IsPermMul mul)
    (r : A ⊗[R] A) (x : A) :
    (TensorProduct.assoc R A A A).toLinearMap
        ((coboundaryComul mul r).rTensor A (coboundaryComul mul r x)) -
      (coboundaryComul mul r).lTensor A (coboundaryComul mul r x) =
      (leftMul mul x).rTensor (A ⊗[R] A) (permQTens mul r) +
        ((leftMul mul x - rightMul mul x).lTensor A).lTensor A (permYBETensor mul r) := by
  let P2 := leg13Mul12 mul - leg13Mul23 mul + leg23Mul12 mul - leg12Mul23 mul
  let Q2 := leg12Mul13 mul - leg12Mul23 mul - leg13Mul23 mul + leg23Mul13 mul
  let H := (((LinearMap.llcomp R _ _ _ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        LinearMap.rTensorHom A ∘ₗ coboundaryHom mul).flip ∘ₗ (coboundaryHom mul).flip x).flip -
      ((LinearMap.lTensorHom A ∘ₗ coboundaryHom mul).flip ∘ₗ (coboundaryHom mul).flip x).flip) -
      (LinearMap.llcomp R (A ⊗[R] A) _ _ ((leftMul mul x).rTensor (A ⊗[R] A)) ∘ₗ Q2 +
        LinearMap.llcomp R (A ⊗[R] A) _ _
          (((leftMul mul x - rightMul mul x).lTensor A).lTensor A) ∘ₗ P2)
  refine sub_eq_zero.mp (bilinear_diag_eq_zero H (fun a b ↦ ?_) (fun a b c d ↦ ?_) r) <;>
  · simp only [H, P2, Q2, coboundaryHom, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.coe_rTensorHom, LinearMap.coe_lTensorHom, coboundaryComul_tmul,
      map_add, map_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, leg13Mul12_tmul, leg13Mul23_tmul,
      leg23Mul12_tmul, leg12Mul23_tmul, leg12Mul13_tmul, leg23Mul13_tmul, leftMul_apply,
      rightMul_apply, hmul.mul_assoc, hmul.mul_right_comm]; abel

private lemma coboundary_cocomm_right_eq {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : LinearMap.IsPermMul mul) (r : A ⊗[R] A) (x : A) :
    (TensorProduct.comm R A A).toLinearMap.lTensor A
        ((coboundaryComul mul r).lTensor A (coboundaryComul mul r x)) -
      (coboundaryComul mul r).lTensor A (coboundaryComul mul r x) =
      (leftMul mul x).rTensor (A ⊗[R] A) (permJTens mul r) +
        ((leftMul mul x - rightMul mul x).rTensor A).lTensor A (permTTens mul r) +
        ((leftMul mul x - rightMul mul x).lTensor A).lTensor A (permMTens mul r) := by
  let J2 := leg13Mul32 mul - leg12Mul23 mul + leg12Mul32 mul - leg32Mul12 mul - leg13Mul23 mul +
    leg23Mul13 mul
  let T2 := leg12Mul32 mul - leg12Mul23 mul; let M2 := leg13Mul32 mul - leg13Mul23 mul
  let lMap := LinearMap.lTensorHom A ∘ₗ coboundaryHom mul
  let H := (((LinearMap.llcomp R _ _ _ ((TensorProduct.comm R A A).toLinearMap.lTensor A) ∘ₗ
        lMap).flip ∘ₗ (coboundaryHom mul).flip x).flip -
      (lMap.flip ∘ₗ (coboundaryHom mul).flip x).flip) -
      ((LinearMap.llcomp R (A ⊗[R] A) _ _ ((leftMul mul x).rTensor (A ⊗[R] A)) ∘ₗ J2 +
          LinearMap.llcomp R (A ⊗[R] A) _ _
            (((leftMul mul x - rightMul mul x).rTensor A).lTensor A) ∘ₗ T2) +
        LinearMap.llcomp R (A ⊗[R] A) _ _
          (((leftMul mul x - rightMul mul x).lTensor A).lTensor A) ∘ₗ M2)
  refine sub_eq_zero.mp (bilinear_diag_eq_zero H (fun a b ↦ ?_) (fun a b c d ↦ ?_) r) <;>
  · simp only [H, J2, T2, M2, lMap, coboundaryHom, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.coe_lTensorHom, coboundaryComul_tmul, map_add, map_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, leg13Mul32_tmul, leg12Mul23_tmul, leg12Mul32_tmul, leg32Mul12_tmul,
      leg13Mul23_tmul, leg23Mul13_tmul, leftMul_apply, rightMul_apply, hmul.mul_assoc,
      hmul.mul_right_comm]; abel

private lemma coboundary_compat_eqs {mul : A →ₗ[R] A →ₗ[R] A} (hmul : LinearMap.IsPermMul mul)
    (r : A ⊗[R] A) (x y : A) :
    let Δ := coboundaryComul mul r; let τ := (TensorProduct.comm R A A).toLinearMap
    let anti := r - τ r
    ((Δ (mul x y) - τ (Δ (mul x y))) - (Δ (mul y x) - τ (Δ (mul y x))) =
      ((leftMul mul (mul x y - mul y x)).rTensor A +
        (leftMul mul (mul x y - mul y x)).lTensor A) anti) ∧
    (((rightMul mul y).rTensor A (Δ x) - τ ((rightMul mul y).lTensor A (Δ x)) +
        (rightMul mul x).lTensor A (Δ y) - τ ((rightMul mul x).rTensor A (Δ y))) -
      (Δ (mul x y) - τ (Δ (mul x y))) =
      ((leftMul mul (mul y x - mul x y)).lTensor A + TensorProduct.map
        (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x) +
        TensorProduct.map (leftMul mul y) (leftMul mul x)) anti) ∧
    (Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) + (rightMul mul y).lTensor A (Δ x) -
      (leftMul mul y).lTensor A (Δ x)) ∧
    (((leftMul mul x).rTensor A (Δ y) - τ ((leftMul mul x).lTensor A (Δ y)) +
        (rightMul mul y).lTensor A (Δ x)) - Δ (mul x y) =
      TensorProduct.map (leftMul mul x) (leftMul mul y) anti) ∧
    (((rightMul mul y).rTensor A (Δ x) + (rightMul mul x - leftMul mul x).lTensor A (Δ y) -
        τ ((rightMul mul x - leftMul mul x).rTensor A (Δ y))) - Δ (mul x y) =
      ((leftMul mul (mul y x - mul x y)).lTensor A + TensorProduct.map
        (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x)) anti) := by
  let τ := (TensorProduct.comm R A A).toLinearMap; let anti : (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
    LinearMap.id - τ
  let φx := (coboundaryHom mul).flip x; let φy := (coboundaryHom mul).flip y
  let φxy := (coboundaryHom mul).flip (mul x y); let φyx := (coboundaryHom mul).flip (mul y x)
  have h5 :
      (anti ∘ₗ φxy - anti ∘ₗ φyx = ((leftMul mul (mul x y - mul y x)).rTensor A +
        (leftMul mul (mul x y - mul y x)).lTensor A) ∘ₗ anti) ∧
      (((rightMul mul y).rTensor A ∘ₗ φx - τ ∘ₗ (rightMul mul y).lTensor A ∘ₗ φx +
        (rightMul mul x).lTensor A ∘ₗ φy - τ ∘ₗ (rightMul mul x).rTensor A ∘ₗ φy) -
        anti ∘ₗ φxy = ((leftMul mul (mul y x - mul x y)).lTensor A + TensorProduct.map
          (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x) +
          TensorProduct.map (leftMul mul y) (leftMul mul x)) ∘ₗ anti) ∧
      (φxy = (leftMul mul x).rTensor A ∘ₗ φy + (rightMul mul y).lTensor A ∘ₗ φx -
        (leftMul mul y).lTensor A ∘ₗ φx) ∧
      (((leftMul mul x).rTensor A ∘ₗ φy - τ ∘ₗ (leftMul mul x).lTensor A ∘ₗ φy +
        (rightMul mul y).lTensor A ∘ₗ φx) - φxy =
        TensorProduct.map (leftMul mul x) (leftMul mul y) ∘ₗ anti) ∧
      (((rightMul mul y).rTensor A ∘ₗ φx + (rightMul mul x - leftMul mul x).lTensor A ∘ₗ φy -
        τ ∘ₗ (rightMul mul x - leftMul mul x).rTensor A ∘ₗ φy) - φxy =
        ((leftMul mul (mul y x - mul x y)).lTensor A + TensorProduct.map
          (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x)) ∘ₗ anti) := by
    refine ⟨TensorProduct.ext' fun a b ↦ ?_, TensorProduct.ext' fun a b ↦ ?_,
      TensorProduct.ext' fun a b ↦ ?_, TensorProduct.ext' fun a b ↦ ?_,
      TensorProduct.ext' fun a b ↦ ?_⟩ <;>
    · simp only [anti, φx, φy, φxy, φyx, τ, coboundaryHom, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.flip_apply,
        LinearMap.coe_mk, AddHom.coe_mk, coboundaryComul_tmul, map_sub, map_add,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.map_tmul, leftMul_apply, rightMul_apply,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, hmul.mul_assoc, hmul.mul_right_comm]; abel
  exact ⟨LinearMap.congr_fun h5.1 r, LinearMap.congr_fun h5.2.1 r, LinearMap.congr_fun h5.2.2.1 r,
    LinearMap.congr_fun h5.2.2.2.1 r, LinearMap.congr_fun h5.2.2.2.2 r⟩

/-- **Coboundary perm bialgebra characterization**: for a perm multiplication `mul`,
`coboundaryComul mul r` makes `(A, mul)` a perm bialgebra iff the six coboundary
conditions hold. -/
theorem isBialgebra_coboundaryComul_iff {mul : A →ₗ[R] A →ₗ[R] A} (hmul : LinearMap.IsPermMul mul)
    (r : A ⊗[R] A) :
    IsBialgebra mul (coboundaryComul mul r) ↔
      (∀ x y : A, ((leftMul mul (mul x y - mul y x)).rTensor A +
          (leftMul mul (mul x y - mul y x)).lTensor A)
            (r - (TensorProduct.comm R A A).toLinearMap r) = 0) ∧
      (∀ x y : A, ((leftMul mul (mul y x - mul x y)).lTensor A + TensorProduct.map
          (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x) +
          TensorProduct.map (leftMul mul y) (leftMul mul x))
            (r - (TensorProduct.comm R A A).toLinearMap r) = 0) ∧
      (∀ x y : A, TensorProduct.map (leftMul mul x) (leftMul mul y)
          (r - (TensorProduct.comm R A A).toLinearMap r) = 0) ∧
      (∀ x y : A, ((leftMul mul (mul y x - mul x y)).lTensor A +
          TensorProduct.map (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x))
            (r - (TensorProduct.comm R A A).toLinearMap r) = 0) ∧
      (∀ x : A, (leftMul mul x).rTensor (A ⊗[R] A) (permQTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor A).lTensor A (permYBETensor mul r) = 0) ∧
      (∀ x : A, (leftMul mul x).rTensor (A ⊗[R] A) (permJTens mul r) +
          ((leftMul mul x - rightMul mul x).rTensor A).lTensor A (permTTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor A).lTensor A (permMTens mul r) = 0) := by
  rw [isBialgebra_iff, isCoalgebra_iff, isBialgebraCompat1_iff, isBialgebraCompat2_iff]
  refine ⟨fun ⟨_, ⟨hCo1, hCo2⟩, ⟨h1a, h1b⟩, ⟨_, h2b, h2c⟩⟩ ↦
      ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨hmul,
      ⟨LinearMap.ext fun x ↦ sub_eq_zero.mp ((coboundary_coassoc_eq hmul r x).trans (h5 x)),
       LinearMap.ext fun x ↦ sub_eq_zero.mp ((coboundary_cocomm_right_eq hmul r x).trans (h6 x))⟩,
      ⟨fun x y ↦ sub_eq_zero.mp ((coboundary_compat_eqs hmul r x y).1.trans (h1 x y)),
       fun x y ↦ (sub_eq_zero.mp ((coboundary_compat_eqs hmul r x y).2.1.trans (h2 x y))).symm⟩,
      ⟨fun x y ↦ (coboundary_compat_eqs hmul r x y).2.2.1,
       fun x y ↦ (sub_eq_zero.mp
         ((coboundary_compat_eqs hmul r x y).2.2.2.1.trans (h3 x y))).symm,
       fun x y ↦ (sub_eq_zero.mp
         ((coboundary_compat_eqs hmul r x y).2.2.2.2.trans (h4 x y))).symm⟩⟩⟩
  · rw [← (coboundary_compat_eqs hmul r x y).1, h1a x y, sub_self]
  · rw [← (coboundary_compat_eqs hmul r x y).2.1, ← h1b x y, sub_self]
  · rw [← (coboundary_compat_eqs hmul r x y).2.2.2.1, ← h2b x y, sub_self]
  · rw [← (coboundary_compat_eqs hmul r x y).2.2.2.2, ← h2c x y, sub_self]
  · have h := LinearMap.congr_fun hCo1 x
    simp only [LinearMap.comp_apply] at h; rw [← coboundary_coassoc_eq hmul r x, h, sub_self]
  · have h := LinearMap.congr_fun hCo2 x
    simp only [LinearMap.comp_apply] at h; rw [← coboundary_cocomm_right_eq hmul r x, h, sub_self]

private lemma comm_lTensor_leg_eqs (mul : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) :
    (TensorProduct.comm R A A).toLinearMap.lTensor A (leg13Mul12 mul r₁ r₂) =
      leg12Mul13 mul r₁ r₂ ∧
    (TensorProduct.comm R A A).toLinearMap.lTensor A (leg13Mul23 mul r₁ r₂) =
      leg12Mul23 mul r₁ ((TensorProduct.comm R A A).toLinearMap r₂) ∧
    (TensorProduct.comm R A A).toLinearMap.lTensor A (leg23Mul12 mul r₁ r₂) =
      leg23Mul13 mul ((TensorProduct.comm R A A).toLinearMap r₁) r₂ ∧
    (TensorProduct.comm R A A).toLinearMap.lTensor A (leg12Mul23 mul r₁ r₂) =
      leg13Mul23 mul r₁ ((TensorProduct.comm R A A).toLinearMap r₂) := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul a b => induction r₂ using TensorProduct.inductionOn with
    | tmul c d => refine ⟨by simp, by simp, by simp, by simp⟩
    | add u v hu hv =>
      rcases hu with ⟨h1, h2, h3, h4⟩; rcases hv with ⟨k1, k2, k3, k4⟩
      exact ⟨by simp [h1, k1], by simp [h2, k2], by simp [h3, k3], by simp [h4, k4]⟩
  | add u v hu hv =>
    rcases hu with ⟨h1, h2, h3, h4⟩; rcases hv with ⟨k1, k2, k3, k4⟩
    exact ⟨by simp [h1, k1], by simp [h2, k2], by simp [h3, k3], by simp [h4, k4]⟩

private lemma permQTens_of_isSymmTensor {mul : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A}
    (hSymm : IsSymmTensor r) :
    permQTens mul r = (TensorProduct.comm R A A).toLinearMap.lTensor A (permYBETensor mul r) := by
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  have hL := comm_lTensor_leg_eqs mul r r; rw [hS] at hL
  simp only [permQTens_def, permYBETensor_def, map_sub, map_add, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
  abel

private lemma permTTens_of_isSymmTensor {mul : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A}
    (hSymm : IsSymmTensor r) : permTTens mul r = 0 := by
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  rw [permTTens_def, leg12Mul32, LinearMap.compl₂_apply, hS, sub_self]

private lemma permMTens_of_isSymmTensor {mul : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A}
    (hSymm : IsSymmTensor r) : permMTens mul r = 0 := by
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  rw [permMTens_def, leg13Mul32, LinearMap.compl₂_apply, hS, sub_self]

private lemma rTensor_permJTens_of_isSymmTensor {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : LinearMap.IsPermMul mul) {r : A ⊗[R] A} (hSymm : IsSymmTensor r) (x : A) :
    (leftMul mul x).rTensor (A ⊗[R] A) (permJTens mul r) = (leftMul mul x).rTensor (A ⊗[R] A)
      ((TensorProduct.comm R A A).toLinearMap.lTensor A (permYBETensor mul r) -
        permYBETensor mul r) := by
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  have h12 : (leftMul mul x).rTensor (A ⊗[R] A) (leg12Mul13 mul r r - leg13Mul12 mul r r) = 0 :=
    bilinear_diag_eq_zero (LinearMap.llcomp R (A ⊗[R] A) _ _ ((leftMul mul x).rTensor
      (A ⊗[R] A)) ∘ₗ (leg12Mul13 mul - leg13Mul12 mul)) (fun a b ↦ by simp)
      (fun a b c d ↦ by simp [hmul.mul_right_comm]) r
  have hJ : permJTens mul r =
      permMTens mul r + permTTens mul r + (leg23Mul13 mul r r - leg32Mul12 mul r r) := by
    rw [permJTens_def, permMTens_def, permTTens_def]; abel
  have hL := comm_lTensor_leg_eqs mul r r; rw [hS] at hL
  have h32 : leg32Mul12 mul r r = leg23Mul12 mul r r := by rw [leg32Mul12, LinearMap.comp_apply, hS]
  rw [hJ, permMTens_of_isSymmTensor hSymm, permTTens_of_isSymmTensor hSymm, zero_add, zero_add,
    ← hL.2.2.1, h32]
  have hDiff : (TensorProduct.comm R A A).toLinearMap.lTensor A (permYBETensor mul r) -
      permYBETensor mul r = (leg12Mul13 mul r r - leg13Mul12 mul r r) +
        ((TensorProduct.comm R A A).toLinearMap.lTensor A (leg23Mul12 mul r r) -
          leg23Mul12 mul r r) := by
    rw [← permQTens_of_isSymmTensor hSymm, permQTens_def, permYBETensor_def, ← hL.2.2.1]; abel
  rw [hDiff, map_add, h12, zero_add]

/-- Any symmetric solution of the PYBE induces a coboundary perm bialgebra. -/
theorem IsPermYBESolution.isBialgebra_coboundaryComul {mul : A →ₗ[R] A →ₗ[R] A}
    {r : A ⊗[R] A} (hmul : LinearMap.IsPermMul mul) (hSymm : IsSymmTensor r)
    (hSol : IsPermYBESolution mul r) : IsBialgebra mul (coboundaryComul mul r) := by
  rw [isBialgebra_coboundaryComul_iff hmul r]
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  have hZero : r - (TensorProduct.comm R A A).toLinearMap r = 0 := sub_eq_zero.mpr hS.symm
  rw [isPermYBESolution_iff] at hSol
  refine ⟨fun _ _ ↦ by rw [hZero, map_zero], fun _ _ ↦ by rw [hZero, map_zero],
    fun _ _ ↦ by rw [hZero, map_zero], fun _ _ ↦ by rw [hZero, map_zero],
    fun x ↦ by simp [permQTens_of_isSymmTensor hSymm, hSol], fun x ↦ by
      simp [rTensor_permJTens_of_isSymmTensor hmul hSymm x, permTTens_of_isSymmTensor hSymm,
        permMTens_of_isSymmTensor hSymm, hSol]⟩

/-! ### 2. Tensor Sharp, `O`-Operators, and Semidirect PYBE Equivalence -/

/-- Linear map `Module.Dual R A →ₗ[R] B` associated to `r : A ⊗[R] B` by contracting the
first factor. -/
def tensorSharp (r : A ⊗[R] B) : Module.Dual R A →ₗ[R] B :=
  (TensorProduct.lid R B).toLinearMap ∘ₗ (LinearMap.rTensorHom B).flip r

theorem tensorSharp_def (r : A ⊗[R] B) :
    tensorSharp r = (TensorProduct.lid R B).toLinearMap ∘ₗ (LinearMap.rTensorHom B).flip r := by
  rfl

theorem tensorSharp_apply (r : A ⊗[R] B) (ξ : Module.Dual R A) :
    tensorSharp r ξ = TensorProduct.lid R B (ξ.rTensor B r) := by rfl

@[simp, grind =] theorem tensorSharp_tmul (a : A) (b : B) (ξ : Module.Dual R A) :
    tensorSharp (a ⊗ₜ[R] b) ξ = ξ a • b := by
  simp only [tensorSharp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

@[simp, grind =] theorem tensorSharp_zero : tensorSharp (0 : A ⊗[R] B) = 0 := by
  ext ξ; simp only [tensorSharp_apply, map_zero, LinearMap.zero_apply]

@[simp, grind =] theorem tensorSharp_add (r₁ r₂ : A ⊗[R] B) :
    tensorSharp (r₁ + r₂) = tensorSharp r₁ + tensorSharp r₂ := by
  ext ξ; simp only [tensorSharp_apply, map_add, LinearMap.add_apply]

@[simp, grind =] theorem tensorSharp_smul (c : R) (r : A ⊗[R] B) :
    tensorSharp (c • r) = c • tensorSharp r := by
  ext ξ; simp only [tensorSharp_apply, map_smul, LinearMap.smul_apply]

/-- Pairing identity relating `tensorSharp r` and `TensorProduct.dualDistrib`. -/
theorem apply_tensorSharp (r : A ⊗[R] B) (ξ : Module.Dual R A) (η : Module.Dual R B) :
    η (tensorSharp r ξ) = TensorProduct.dualDistrib R A B (ξ ⊗ₜ[R] η) r := by
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp only [tensorSharp_tmul, map_smul, smul_eq_mul, TensorProduct.dualDistrib_apply]
  | add u v hu hv => simp only [tensorSharp_add, LinearMap.add_apply, map_add, hu, hv]

/-- Symmetry of `tensorSharp r` under dual pairing when `r` is symmetric. -/
theorem apply_tensorSharp_symm {r : A ⊗[R] A} (hSymm : IsSymmTensor r)
    (ξ η : Module.Dual R A) : ξ (tensorSharp r η) = η (tensorSharp r ξ) := by
  have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
  rw [apply_tensorSharp, apply_tensorSharp, ← dualDistrib_comm, hS]

/-- An `R`-linear map `T : V →ₗ[R] A` is an *`O`-operator* associated to `(mul, l, r)` if
`mul (T u) (T v) = T (l (T u) v + r (T v) u)` for all `u, v : V`. -/
def IsOOperator (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) : Prop :=
  ∀ u v : V, mul (T u) (T v) = T (l (T u) v + r (T v) u)

theorem isOOperator_def (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) :
    IsOOperator mul l r T = (∀ u v : V, mul (T u) (T v) = T (l (T u) v + r (T v) u)) := by rfl

@[simp, grind =] theorem isOOperator_iff {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    {T : V →ₗ[R] A} :
    IsOOperator mul l r T ↔ ∀ u v : V, mul (T u) (T v) = T (l (T u) v + r (T v) u) := by rfl

theorem isOOperator_zero (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsOOperator mul l r (0 : V →ₗ[R] A) := fun _ _ ↦ by simp

private lemma tripleDualEval_leg_eqs (mul : A →ₗ[R] A →ₗ[R] A) (ξ η ζ : Module.Dual R A)
    (r₁ r₂ : A ⊗[R] A) :
    tripleDualEval ξ η ζ (leg13Mul12 mul r₁ r₂) =
      ξ (mul (tensorSharp ((TensorProduct.comm R A A).toLinearMap r₁) ζ)
        (tensorSharp ((TensorProduct.comm R A A).toLinearMap r₂) η)) ∧
    tripleDualEval ξ η ζ (leg13Mul23 mul r₁ r₂) =
      ζ (mul (tensorSharp r₁ ξ) (tensorSharp r₂ η)) ∧
    tripleDualEval ξ η ζ (leg23Mul12 mul r₁ r₂) =
      η (mul (tensorSharp ((TensorProduct.comm R A A).toLinearMap r₁) ζ)
        (tensorSharp r₂ ξ)) ∧
    tripleDualEval ξ η ζ (leg12Mul23 mul r₁ r₂) =
      η (mul (tensorSharp r₁ ξ)
        (tensorSharp ((TensorProduct.comm R A A).toLinearMap r₂) ζ)) := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul a b => induction r₂ using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
        tripleDualEval_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        tensorSharp_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨by ring, by ring, by ring, by ring⟩
    | add u v hu hv =>
      rcases hu with ⟨h1, h2, h3, h4⟩; rcases hv with ⟨k1, k2, k3, k4⟩
      simp only [map_add, LinearMap.add_apply, tensorSharp_add, h1, h2, h3, h4, k1, k2, k3, k4,
        and_self]
  | add u v hu hv =>
    rcases hu with ⟨h1, h2, h3, h4⟩; rcases hv with ⟨k1, k2, k3, k4⟩
    simp only [map_add, LinearMap.add_apply, tensorSharp_add, h1, h2, h3, h4, k1, k2, k3, k4,
      and_self]

/-- For a symmetric tensor `r` over a free module `A`, `r` solves the PYBE iff `tensorSharp r`
is an `O`-operator for `(dualAction (rightMul mul - leftMul mul), dualAction (rightMul mul))`. -/
theorem isPermYBESolution_iff_isOOperator [Module.Free R A] {mul : A →ₗ[R] A →ₗ[R] A}
    {r : A ⊗[R] A} (hSymm : IsSymmTensor r) :
    IsPermYBESolution mul r ↔
      IsOOperator mul (dualAction (rightMul mul - leftMul mul))
        (dualAction (rightMul mul)) (tensorSharp r) := by
  have hEval (ξ η ζ : Module.Dual R A) :
      tripleDualEval ζ η ξ (permYBETensor mul r) =
        ζ (mul (tensorSharp r ξ) (tensorSharp r η) -
          tensorSharp r (dualAction (rightMul mul - leftMul mul)
            (tensorSharp r ξ) η + dualAction (rightMul mul) (tensorSharp r η) ξ)) := by
    have hL := tripleDualEval_leg_eqs mul ζ η ξ r r
    have hS : (TensorProduct.comm R A A).toLinearMap r = r := hSymm
    rw [hS] at hL
    simp only [permYBETensor_def, map_sub, map_add, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
    rw [apply_tensorSharp_symm hSymm ζ, apply_tensorSharp_symm hSymm ζ]
    simp only [dualAction_apply, LinearMap.sub_apply, rightMul_apply, leftMul_apply, map_sub]
    abel
  rw [isPermYBESolution_iff, isOOperator_iff]
  refine ⟨fun hSol ξ η ↦ (Module.Free.chooseBasis R A).eval_injective (LinearMap.ext fun ζ ↦ ?_),
    fun hOp ↦ tensor3_eq_of_tripleDual_eq fun ζ η ξ ↦ ?_⟩
  · have h0 := hEval ξ η ζ; rw [hSol, map_zero, map_sub] at h0
    simpa only [Module.Dual.eval_apply] using (sub_eq_zero.mp h0.symm)
  · change tripleDualEval ζ η ξ (permYBETensor mul r) = tripleDualEval ζ η ξ 0
    rw [hEval ξ η ζ, ← hOp ξ η, sub_self, map_zero, map_zero]

/-- Canonical lift of `T : V →ₗ[R] A` into `(A × Module.Dual R V) ⊗[R] (A × Module.Dual R V)`
when `V` is finite and free over `R`. -/
noncomputable def semidirectOOpTensor [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    (A × Module.Dual R V) ⊗[R] (A × Module.Dual R V) :=
  TensorProduct.map (LinearMap.inr R A (Module.Dual R V)) (LinearMap.inl R A (Module.Dual R V))
    ((dualTensorHomEquiv R V A).symm T)

theorem semidirectOOpTensor_def [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    semidirectOOpTensor T = TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
      (LinearMap.inl R A (Module.Dual R V)) ((dualTensorHomEquiv R V A).symm T) := by rfl

/-- Symmetrization of `semidirectOOpTensor T` is symmetric. -/
theorem semidirectOOpTensor_add_comm_isSymmTensor [Module.Free R V] [Module.Finite R V]
    (T : V →ₗ[R] A) :
    IsSymmTensor (semidirectOOpTensor T +
      TensorProduct.comm R (A × Module.Dual R V) (A × Module.Dual R V)
        (semidirectOOpTensor T)) :=
  isSymmTensor_add_comm (semidirectOOpTensor T)

/-- **Semidirect PYBE ↔ `O`-operator equivalence**:
`semidirectOOpTensor T + τ(semidirectOOpTensor T)` solves the PYBE on the semidirect product iff
`T` is an `O`-operator. -/
theorem isPermYBESolution_semidirect_iff_isOOperator [Module.Free R V] [Module.Finite R V]
    {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} :
    IsPermYBESolution (semidirectMul mul (dualAction (r - l)) (dualAction r))
        (semidirectOOpTensor T +
          TensorProduct.comm R (A × Module.Dual R V) (A × Module.Dual R V)
            (semidirectOOpTensor T)) ↔ IsOOperator mul l r T := by
  let Dv := Module.Dual R V; let X := A × Dv
  let mD := semidirectMul mul (dualAction (r - l)) (dualAction r)
  let σ : (Dv ⊗[R] A) →ₗ[R] X ⊗[R] X :=
    (LinearMap.id + (TensorProduct.comm R X X).toLinearMap) ∘ₗ
      TensorProduct.map (LinearMap.inr R A Dv) (LinearMap.inl R A Dv)
  let f := LinearMap.fst R A Dv; let g := LinearMap.snd R A Dv
  let i := LinearMap.inl R A Dv; let j := LinearMap.inr R A Dv
  let proj12 : X ⊗[R] (X ⊗[R] X) →ₗ[R] Dv ⊗[R] (Dv ⊗[R] A) :=
    TensorProduct.map g (TensorProduct.map g f)
  let proj13 : X ⊗[R] (X ⊗[R] X) →ₗ[R] Dv ⊗[R] (A ⊗[R] Dv) :=
    TensorProduct.map g (TensorProduct.map f g)
  let proj23 : X ⊗[R] (X ⊗[R] X) →ₗ[R] A ⊗[R] (Dv ⊗[R] Dv) :=
    TensorProduct.map f (TensorProduct.map g g)
  let emb12 : Dv ⊗[R] (Dv ⊗[R] A) →ₗ[R] X ⊗[R] (X ⊗[R] X) :=
    TensorProduct.map j (TensorProduct.map j i)
  let emb13 : Dv ⊗[R] (A ⊗[R] Dv) →ₗ[R] X ⊗[R] (X ⊗[R] X) :=
    TensorProduct.map j (TensorProduct.map i j)
  let emb23 : A ⊗[R] (Dv ⊗[R] Dv) →ₗ[R] X ⊗[R] (X ⊗[R] X) :=
    TensorProduct.map i (TensorProduct.map j j)
  let e12 : Dv ⊗[R] (Dv ⊗[R] A) ≃ₗ[R] (V →ₗ[R] V →ₗ[R] A) :=
    TensorProduct.congr (LinearEquiv.refl R Dv) (dualTensorHomEquiv R V A) ≪≫ₗ
      dualTensorHomEquiv R V (V →ₗ[R] A)
  let e13 : Dv ⊗[R] (A ⊗[R] Dv) ≃ₗ[R] (V →ₗ[R] V →ₗ[R] A) :=
    TensorProduct.congr (LinearEquiv.refl R Dv) (TensorProduct.comm R A Dv) ≪≫ₗ e12
  let e23 : A ⊗[R] (Dv ⊗[R] Dv) ≃ₗ[R] (V →ₗ[R] V →ₗ[R] A) :=
    TensorProduct.comm R A (Dv ⊗[R] Dv) ≪≫ₗ TensorProduct.assoc R Dv Dv A ≪≫ₗ e12
  let P2 := leg13Mul12 mD - leg13Mul23 mD + leg23Mul12 mD - leg12Mul23 mD
  have hP : ∀ s₁ s₂ : Dv ⊗[R] A,
      (let z := P2 (σ s₁) (σ s₂)
       let T₁ := dualTensorHom R V A s₁; let T₂ := dualTensorHom R V A s₂
       z = emb12 (proj12 z) + emb13 (proj13 z) + emb23 (proj23 z) ∧
       (∀ u v : V, e12 (proj12 z) u v = T₁ (r (T₂ v) u) - mul (T₁ u) (T₂ v) +
         T₁ (r (T₂ u) v) + T₂ (l (T₁ u) v - r (T₁ u) v)) ∧
       (∀ u v : V, e13 (proj13 z) u v = mul (T₁ v) (T₂ u) - mul (T₁ u) (T₂ v) +
         T₂ (l (T₁ u) v - r (T₁ u) v) - T₂ (l (T₁ v) u - r (T₁ v) u)) ∧
       (∀ u v : V, e23 (proj23 z) u v = mul (T₁ v) (T₂ u) - T₁ (r (T₂ u) v) +
         T₂ (r (T₁ v) u - l (T₁ v) u) - T₁ (r (T₂ v) u))) := by
    intro s₁ s₂; induction s₁ using TensorProduct.inductionOn with
    | tmul φ₁ a₁ => induction s₂ using TensorProduct.inductionOn with
      | tmul φ₂ a₂ =>
        dsimp only []; have hz0 : ((0 : A), (0 : Dv)) = 0 := rfl
        refine ⟨?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
        · simp only [σ, P2, mD, f, g, i, j, Dv, X, proj12, proj13, proj23, emb12, emb13, emb23,
            LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
            TensorProduct.map_tmul, LinearMap.coe_inr, LinearMap.coe_inl,
            LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add, map_sub,
            leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
            semidirectMul_apply, map_zero, LinearMap.zero_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, add_zero, zero_add, sub_zero, hz0, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero]; abel
        all_goals
          simp only [σ, P2, mD, f, g, Dv, X, proj12, proj13, proj23, e12, e13, e23,
            LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
            TensorProduct.map_tmul, LinearMap.coe_inr, LinearMap.coe_inl,
            LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add, map_sub,
            leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
            semidirectMul_apply, map_zero, LinearMap.zero_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, add_zero, zero_add, sub_zero, hz0, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
            LinearEquiv.refl_apply, TensorProduct.assoc_tmul, dualTensorHomEquiv_tmul,
            LinearMap.smul_apply, dualTensorHom_apply, map_smul, dualAction_apply, smul_sub,
            sub_smul]
          simp only [← mul_smul, mul_comm (φ₂ _)]; abel
      | add x y hx hy =>
        have hsum : P2 (σ (φ₁ ⊗ₜ[R] a₁)) (σ (x + y)) =
            P2 (σ (φ₁ ⊗ₜ[R] a₁)) (σ x) + P2 (σ (φ₁ ⊗ₜ[R] a₁)) (σ y) := by simp only [map_add]
        refine ⟨by rw [hsum]; (conv_lhs => rw [hx.1, hy.1]); simp only [map_add]; abel,
          fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩ <;>
        · simp only [map_add, map_sub, LinearMap.add_apply] at hx hy ⊢
          first | rw [hx.2.1 u v, hy.2.1 u v] | rw [hx.2.2.1 u v, hy.2.2.1 u v] |
            rw [hx.2.2.2 u v, hy.2.2.2 u v]
          abel
    | add x y hx hy =>
      have hsum : P2 (σ (x + y)) (σ s₂) = P2 (σ x) (σ s₂) + P2 (σ y) (σ s₂) := by
        simp only [map_add, LinearMap.add_apply]
      refine ⟨by rw [hsum]; (conv_lhs => rw [hx.1, hy.1]); simp only [map_add]; abel,
        fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩ <;>
      · simp only [map_add, map_sub, LinearMap.add_apply] at hx hy ⊢
        first | rw [hx.2.1 u v, hy.2.1 u v] | rw [hx.2.2.1 u v, hy.2.2.1 u v] |
          rw [hx.2.2.2 u v, hy.2.2.2 u v]
        abel
  let s := (dualTensorHomEquiv R V A).symm T
  have hσ : σ s = semidirectOOpTensor T + TensorProduct.comm R X X (semidirectOOpTensor T) := rfl
  have hSpec := hP s s; rw [dualTensorHom_dualTensorHomEquiv_symm T] at hSpec
  have hPEq : permYBETensor mD (σ s) = P2 (σ s) (σ s) := rfl
  rw [isPermYBESolution_iff, isOOperator_iff, ← hσ, hPEq]
  refine ⟨fun hSol u v ↦ ?_, fun hOp ↦ ?_⟩
  · have hZ : proj12 (P2 (σ s) (σ s)) = 0 := by
      have hp := congrArg proj12 hSol
      have hgi : g ∘ₗ i = 0 := LinearMap.ext fun _ ↦ by simp [g, i]
      have hgj : g ∘ₗ j = LinearMap.id := LinearMap.ext fun _ ↦ by simp [g, j]
      have hfi : f ∘ₗ i = LinearMap.id := LinearMap.ext fun _ ↦ by simp [f, i]
      have hfj : f ∘ₗ j = 0 := LinearMap.ext fun _ ↦ by simp [f, j]
      have h12_id (w) : proj12 (emb12 w) = w := by
        simp only [proj12, emb12, TensorProduct.map_map, ← TensorProduct.map_comp, hgj, hfi,
          TensorProduct.map_id, LinearMap.id_apply]
      have h12_13 (w) : proj12 (emb13 w) = 0 := by
        simp only [proj12, emb13, TensorProduct.map_map, ← TensorProduct.map_comp, hfj,
          TensorProduct.map_zero_right, LinearMap.zero_apply]
      have h12_23 (w) : proj12 (emb23 w) = 0 := by
        simp only [proj12, emb23, TensorProduct.map_map, hgi, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
      rw [hSpec.1, map_add, map_add, h12_id, h12_13, h12_23, add_zero, add_zero] at hp
      simpa only [map_zero] using hp
    have he := hSpec.2.1 u v; rw [hZ, map_zero, LinearMap.zero_apply, LinearMap.zero_apply] at he
    have he' : T (r (T v) u) - mul (T u) (T v) + T (r (T u) v) +
        (T (l (T u) v) - T (r (T u) v)) = 0 := by simpa only [map_sub] using he.symm
    exact sub_eq_zero.mp (by rw [← neg_zero, ← he', map_add]; abel)
  · have h12 : proj12 (P2 (σ s) (σ s)) = 0 := e12.injective <| LinearMap.ext fun u ↦
      LinearMap.ext fun v ↦ by
        simp only [hSpec.2.1 u v, map_zero, LinearMap.zero_apply, map_sub]; rw [hOp u v, map_add]
        abel
    have h13 : proj13 (P2 (σ s) (σ s)) = 0 := e13.injective <| LinearMap.ext fun u ↦
      LinearMap.ext fun v ↦ by
        simp only [hSpec.2.2.1 u v, map_zero, LinearMap.zero_apply, map_sub]
        rw [hOp u v, hOp v u, map_add, map_add]; abel
    have h23 : proj23 (P2 (σ s) (σ s)) = 0 := e23.injective <| LinearMap.ext fun u ↦
      LinearMap.ext fun v ↦ by
        simp only [hSpec.2.2.2 u v, map_zero, LinearMap.zero_apply, map_sub]; rw [hOp v u, map_add]
        abel
    rw [hSpec.1, h12, h13, h23]; simp only [map_zero, add_zero]

end Coboundary

/-! ### 3. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-trivial symmetric PYBE solution and coboundary perm bialgebra on `rightProjPermMul R`. -/
theorem rightProj_coboundary_symm_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let m := rightProjPermMul R
    let r : (R × R) ⊗[R] (R × R) := ((0, 1) : R × R) ⊗ₜ[R] (0, 1)
    IsSymmTensor r ∧ IsPermYBESolution m r ∧ IsBialgebra m (coboundaryComul m r) ∧
      coboundaryComul m r ≠ 0 ∧
      IsOOperator m (dualAction (rightMul m - leftMul m))
        (dualAction (rightMul m)) (tensorSharp r) ∧ tensorSharp r ≠ 0 := by
  intro m r; have hz : ((0 : R), (0 : R)) = 0 := rfl
  have hSymm : IsSymmTensor r := by simp [isSymmTensor_iff, r]
  have hSol : IsPermYBESolution m r := by
    simp [isPermYBESolution_iff, permYBETensor_def, r, m, hz]
  have hCoNe : coboundaryComul m r ≠ 0 := fun h ↦ by
    have h0 := congrArg (TensorProduct.dualDistrib R (R × R) (R × R)
      (LinearMap.snd R R R ⊗ₜ[R] LinearMap.snd R R R)) (LinearMap.congr_fun h (1, 0))
    simp [r, m] at h0
  have hTNe : tensorSharp r ≠ 0 := fun h ↦ by
    have h0 := congrArg Prod.snd (LinearMap.congr_fun h (LinearMap.snd R R R))
    simp [r] at h0
  exact ⟨hSymm, hSol, hSol.isBialgebra_coboundaryComul (isPermMul_rightProjPermMul R) hSymm,
    hCoNe, (isPermYBESolution_iff_isOOperator hSymm).mp hSol, hTNe⟩

/-- Non-symmetric tensor inducing a nontrivial coboundary perm bialgebra on
`rightProjPermMul R`. -/
theorem rightProj_coboundary_nonsymm_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let m := rightProjPermMul R
    let r : (R × R) ⊗[R] (R × R) := ((1, 0) : R × R) ⊗ₜ[R] (0, 1)
    ¬ IsSymmTensor r ∧ coboundaryComul m r ≠ 0 ∧ IsBialgebra m (coboundaryComul m r) := by
  intro m r; let e₂ : R × R := (0, 1); have hz : ((0 : R), (0 : R)) = 0 := rfl
  have hNotSymm : ¬ IsSymmTensor r := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib R (R × R) (R × R)
      (LinearMap.fst R R R ⊗ₜ[R] LinearMap.snd R R R)) h
    simp [r] at h1
  have hm_e2 (z : R × R) : m z e₂ = 0 := by ext <;> simp [m, e₂]
  have he2_m (z : R × R) : m e₂ z = z.1 • e₂ := by ext <;> simp [m, e₂]
  have hΔ (x : R × R) : coboundaryComul m r x = x.2 • (e₂ ⊗ₜ[R] e₂) := by
    have hx : x = x.1 • (1, 0) + x.2 • e₂ := by ext <;> simp [e₂]
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, coboundaryComul_tmul, m, rightProjPermMul_apply, mul_one,
      mul_zero, r, e₂, hz, TensorProduct.tmul_zero, add_zero, sub_self, smul_zero, zero_add,
      sub_zero]
  have hCoNe : coboundaryComul m r ≠ 0 := fun h ↦ by
    have h0 := congrArg (TensorProduct.dualDistrib R (R × R) (R × R)
      (LinearMap.snd R R R ⊗ₜ[R] LinearMap.snd R R R)) (LinearMap.congr_fun h e₂)
    simp [hΔ, e₂] at h0
  refine ⟨hNotSymm, hCoNe, isBialgebra_iff.mpr ⟨isPermMul_rightProjPermMul R,
    isCoalgebra_iff.mpr
      ⟨LinearMap.ext fun _ ↦ by simp [hΔ, e₂], LinearMap.ext fun _ ↦ by simp [hΔ, e₂]⟩,
    isBialgebraCompat1_iff.mpr ⟨fun _ _ ↦ by simp [hΔ],
      fun _ _ ↦ by simp [hΔ, he2_m, m, ← TensorProduct.smul_tmul', smul_smul]⟩,
    isBialgebraCompat2_iff.mpr ⟨fun _ _ ↦ by simp [hΔ, hm_e2, he2_m, m, smul_smul],
      fun _ _ ↦ by simp [hΔ, hm_e2, he2_m, m, smul_smul],
      fun _ _ ↦ by simp [hΔ, hm_e2, he2_m, m, ← TensorProduct.smul_tmul', smul_smul]⟩⟩⟩

/-- Symmetric tensor on `rightProjPermMul R` failing both the PYBE and `IsOOperator`. -/
theorem rightProj_symm_not_isPermYBESolution (R : Type*) [CommRing R] [Nontrivial R] :
    let m := rightProjPermMul R
    let r : (R × R) ⊗[R] (R × R) := (1, 0) ⊗ₜ[R] (0, 1) + (0, 1) ⊗ₜ[R] (1, 0)
    IsSymmTensor r ∧ ¬ IsPermYBESolution m r ∧
      ¬ IsOOperator m (dualAction (rightMul m - leftMul m))
        (dualAction (rightMul m)) (tensorSharp r) := by
  intro m r; have hSymm : IsSymmTensor r := isSymmTensor_add_comm ((1, 0) ⊗ₜ[R] (0, 1))
  have hNotO : ¬ IsOOperator m (dualAction (rightMul m - leftMul m))
      (dualAction (rightMul m)) (tensorSharp r) := fun h ↦ by
    have hEq := congrArg Prod.fst (h (LinearMap.snd R R R) (LinearMap.snd R R R))
    have hT : tensorSharp r (LinearMap.snd R R R) = ((1, 0) : R × R) := by simp [r]
    have hArg : dualAction (rightMul m - leftMul m) ((1, 0) : R × R) (LinearMap.snd R R R) +
        dualAction (rightMul m) ((1, 0) : R × R) (LinearMap.snd R R R) =
        (2 : R) • LinearMap.snd R R R := LinearMap.ext fun y ↦ by simp [m, two_mul]
    rw [hT, hArg, map_smul, hT] at hEq
    simp only [m, rightProjPermMul_apply, mul_one, Prod.smul_fst, smul_eq_mul,
      ← one_add_one_eq_two] at hEq
    exact one_ne_zero (by simpa only [sub_self, add_sub_cancel_right] using
      (congrArg (fun t : R ↦ t - 1) hEq).symm)
  exact ⟨hSymm, fun hS ↦ hNotO ((isPermYBESolution_iff_isOOperator hSymm).mp hS), hNotO⟩

/-- Non-trivial `O`-operator on `rightProjPermMul R` and its induced semidirect-product PYBE
solution and coboundary perm bialgebra. -/
theorem rightProj_oOperator_semidirect_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let m := rightProjPermMul R
    let T : (R × R) →ₗ[R] (R × R) := LinearMap.inl R R R ∘ₗ LinearMap.snd R R R
    let s := semidirectOOpTensor T +
      TensorProduct.comm R ((R × R) × Module.Dual R (R × R)) ((R × R) × Module.Dual R (R × R))
        (semidirectOOpTensor T)
    let mD := semidirectMul m
      (dualAction (rightMul m - leftMul m)) (dualAction (rightMul m))
    T ≠ 0 ∧ IsOOperator m (leftMul m) (rightMul m) T ∧ IsSymmTensor s ∧ s ≠ 0 ∧
      IsPermYBESolution mD s ∧ IsBialgebra mD (coboundaryComul mD s) := by
  intro m T s mD
  have hTNe : T ≠ 0 := fun h ↦ by
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h (0, 1)); simp [T] at h0
  have hO : IsOOperator m (leftMul m) (rightMul m) T := fun u v ↦ by
    ext <;> simp [T, m, mul_comm u.2 v.2]
  have hSymm : IsSymmTensor s := semidirectOOpTensor_add_comm_isSymmTensor T
  have hsNe : s ≠ 0 := fun h ↦ hTNe <| by
    let π := TensorProduct.map (LinearMap.snd R (R × R) (Module.Dual R (R × R)))
      (LinearMap.fst R (R × R) (Module.Dual R (R × R)))
    have hp (w : Module.Dual R (R × R) ⊗[R] (R × R)) :
        π (TensorProduct.map (LinearMap.inr R (R × R) _) (LinearMap.inl R (R × R) _) w +
          TensorProduct.comm R _ _
            (TensorProduct.map (LinearMap.inr R (R × R) _) (LinearMap.inl R (R × R) _) w)) = w := by
      induction w using TensorProduct.inductionOn with
      | tmul φ a => simp [π]
      | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [add_add_add_comm, hu, hv]
    simpa only [s, semidirectOOpTensor_def, hp, map_zero, LinearMap.comp_apply,
      dualTensorHom_dualTensorHomEquiv_symm] using
      congrArg (dualTensorHom R (R × R) (R × R) ∘ₗ π) h
  have hSol : IsPermYBESolution mD s := isPermYBESolution_semidirect_iff_isOOperator.mpr hO
  have hmD : LinearMap.IsPermMul mD := by
    refine (isPermMul_semidirectMul_iff (isPermMul_rightProjPermMul R) _ _).mpr ?_
    rw [dualAction_sub]
    exact isRep_dual_of_isRep (isRep_adjoint (isPermMul_rightProjPermMul R))
  exact ⟨hTNe, hO, hSymm, hsNe, hSol, hSol.isBialgebra_coboundaryComul hmD hSymm⟩

end Witnesses

end PermAlgebra

end
