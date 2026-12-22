module

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Basic
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel

/-!
# Perm Coalgebras, Duality, Perm Bialgebras, and Matched Pairs

Foundational theory of perm coalgebras, dual perm algebra/coalgebra constructions, perm bialgebras,
and their equivalence with matched pairs over an arbitrary commutative ring `R`.

## Main declarations

- `PermAlgebra.IsCoalgebra`, `PermAlgebra.dualMul`, `PermAlgebra.dualComul`,
  `PermAlgebra.isPermMul_dualMul_of_isCoalgebra`, `PermAlgebra.tensor_eq_of_dualDistrib_eq`,
  `PermAlgebra.tensor3_eq_of_tripleDual_eq`, `PermAlgebra.isCoalgebra_iff_isPermMul_dualMul`,
  `PermAlgebra.dualMul_dualComul`, `PermAlgebra.dualComul_dualMul`,
  `PermAlgebra.isCoalgebra_dualComul_iff`, `PermAlgebra.dualMulOn`, `PermAlgebra.dualComulOn`,
  `PermAlgebra.isCoalgebra_iff_isPermMul_dualMulOn`, `PermAlgebra.isCoalgebra_dualComulOn_iff`.
- `PermAlgebra.IsBialgebraCompat1`, `PermAlgebra.IsBialgebraCompat2`, `PermAlgebra.IsBialgebra`,
  `PermAlgebra.isBialgebra_iff_isMatchedPair`,
  `PermAlgebra.isBialgebra_dualComulOn_iff_isMatchedPair`.
- `PermAlgebra.rightProjComul`, `PermAlgebra.rightProj_bialgebra_witness`,
  `PermAlgebra.not_isCoalgebra_flip_witness`.

## References

* Tianshui Ma, Feiyan Song, *Admissible Yang-Baxter equation for Nijenhuis perm algebras*,
  arXiv:2410.07496 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PermAlgebra

open scoped TensorProduct

/-! ### 1. Perm Coalgebras and Duality -/

section CoalgebraDefs
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- A comultiplication `Δ : A →ₗ[R] A ⊗[R] A` makes `A` a *perm coalgebra* if it is coassociative
and satisfies right-cocommutativity `(id ⊗ τ) ∘ (id ⊗ Δ) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
def IsCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) ∧
    ((TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ (Δ.lTensor A ∘ₗ Δ) = Δ.lTensor A ∘ₗ Δ)

theorem isCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) : IsCoalgebra Δ =
    (((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) ∧
      ((TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ (Δ.lTensor A ∘ₗ Δ) =
        Δ.lTensor A ∘ₗ Δ)) := by rfl

@[simp, grind =] theorem isCoalgebra_iff {Δ : A →ₗ[R] A ⊗[R] A} : IsCoalgebra Δ ↔
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) ∧
      ((TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ (Δ.lTensor A ∘ₗ Δ) =
        Δ.lTensor A ∘ₗ Δ) := by rfl

theorem IsCoalgebra.coassoc {Δ : A →ₗ[R] A ⊗[R] A} (h : IsCoalgebra Δ) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ := h.1

theorem IsCoalgebra.cocomm_right {Δ : A →ₗ[R] A ⊗[R] A} (h : IsCoalgebra Δ) :
    (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ (Δ.lTensor A ∘ₗ Δ) = Δ.lTensor A ∘ₗ Δ :=
  h.2

theorem isCoalgebra_zero : IsCoalgebra (0 : A →ₗ[R] A ⊗[R] A) := by
  rw [isCoalgebra_iff]; exact ⟨by ext; simp, by ext; simp⟩

/-- Dual multiplication on `Module.Dual R A` induced by `Δ : A →ₗ[R] A ⊗[R] A`. -/
def dualMul (Δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.llcomp R (Module.Dual R A) (Module.Dual R A ⊗[R] Module.Dual R A) (Module.Dual R A)
      (((LinearMap.llcomp R A (A ⊗[R] A) R).flip Δ) ∘ₗ TensorProduct.dualDistrib R A A) ∘ₗ
    TensorProduct.mk R (Module.Dual R A) (Module.Dual R A)

theorem dualMul_def (Δ : A →ₗ[R] A ⊗[R] A) : dualMul Δ =
    LinearMap.llcomp R (Module.Dual R A) (Module.Dual R A ⊗[R] Module.Dual R A)
        (Module.Dual R A)
        (((LinearMap.llcomp R A (A ⊗[R] A) R).flip Δ) ∘ₗ TensorProduct.dualDistrib R A A) ∘ₗ
      TensorProduct.mk R (Module.Dual R A) (Module.Dual R A) := by rfl

theorem dualMul_eq (Δ : A →ₗ[R] A ⊗[R] A) (ξ η : Module.Dual R A) :
    dualMul Δ ξ η = (TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η)).comp Δ := by rfl

@[simp, grind =] theorem dualMul_apply (Δ : A →ₗ[R] A ⊗[R] A) (ξ η : Module.Dual R A) (x : A) :
    dualMul Δ ξ η x = TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) (Δ x) := by rfl

@[simp, grind =] theorem dualMul_zero : dualMul (0 : A →ₗ[R] A ⊗[R] A) = 0 := by ext ξ η x; simp

private lemma dualDistrib_map {C D : Type*} [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] (f : A →ₗ[R] C) (g : B →ₗ[R] D)
    (ξ : Module.Dual R C) (η : Module.Dual R D) (z : A ⊗[R] B) :
    TensorProduct.dualDistrib R C D (ξ ⊗ₜ[R] η) (TensorProduct.map f g z) =
      TensorProduct.dualDistrib R A B (ξ.comp f ⊗ₜ[R] η.comp g) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

private def tripleDualEval (ξ η ζ : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (ξ ⊗ₜ[R] TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ζ))

private lemma tripleDualEval_tmul (ξ η ζ : Module.Dual R A) (a b c : A) :
    tripleDualEval ξ η ζ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = ξ a * η b * ζ c := by
  simp [tripleDualEval, mul_assoc]

private lemma tripleDualEval_assoc (ξ η ζ : Module.Dual R A) (u : (A ⊗[R] A) ⊗[R] A) :
    tripleDualEval ξ η ζ ((TensorProduct.assoc R A A A).toLinearMap u) =
      TensorProduct.dualDistrib R (A ⊗[R] A) A
        (TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) ⊗ₜ[R] ζ) u := by
  induction u using TensorProduct.inductionOn with
  | tmul ab _ =>
    induction ab using TensorProduct.inductionOn <;>
      simp_all [tripleDualEval_tmul, TensorProduct.add_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma tripleDualEval_comm_lTensor (ξ η ζ : Module.Dual R A) (u : A ⊗[R] (A ⊗[R] A)) :
    tripleDualEval ξ η ζ ((TensorProduct.comm R A A).toLinearMap.lTensor A u) =
      tripleDualEval ξ ζ η u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ bc =>
    induction bc using TensorProduct.inductionOn <;>
      simp_all [tripleDualEval_tmul, TensorProduct.tmul_add, mul_left_comm, mul_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma tripleDualEval_dualMul_left (Δ : A →ₗ[R] A ⊗[R] A)
    (ξ η ζ : Module.Dual R A) (x : A) :
    dualMul Δ (dualMul Δ ξ η) ζ x =
      tripleDualEval ξ η ζ ((TensorProduct.assoc R A A A).toLinearMap (Δ.rTensor A (Δ x))) := by
  rw [tripleDualEval_assoc, dualMul_apply]
  induction Δ x using TensorProduct.inductionOn <;> simp_all [dualMul_eq]

private lemma tripleDualEval_dualMul_right (Δ : A →ₗ[R] A ⊗[R] A)
    (ξ η ζ : Module.Dual R A) (x : A) :
    dualMul Δ ξ (dualMul Δ η ζ) x = tripleDualEval ξ η ζ (Δ.lTensor A (Δ x)) := by
  rw [dualMul_apply]
  induction Δ x using TensorProduct.inductionOn <;> simp_all [tripleDualEval, dualMul_eq]

/-- Dual of a perm coalgebra multiplication is a perm multiplication on `Module.Dual R A`. -/
theorem isPermMul_dualMul_of_isCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsCoalgebra Δ) :
    LinearMap.IsPermMul (dualMul Δ) := by
  rw [LinearMap.isPermMul_iff]
  refine ⟨fun ξ η ζ ↦ LinearMap.ext fun x ↦ ?_, fun ξ η ζ ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [tripleDualEval_dualMul_left, tripleDualEval_dualMul_right]
    exact congrArg (tripleDualEval ξ η ζ) (LinearMap.congr_fun h.coassoc x)
  · rw [tripleDualEval_dualMul_right, tripleDualEval_dualMul_right]
    conv_rhs => rw [← tripleDualEval_comm_lTensor]
    exact congrArg (tripleDualEval ξ η ζ) (LinearMap.congr_fun h.cocomm_right x).symm

private lemma basis_tensorProduct_repr_eq_dualDistrib {ι κ : Type*}
    (b : Module.Basis ι R A) (c : Module.Basis κ R B) (z : A ⊗[R] B) (i : ι) (j : κ) :
    (b.tensorProduct c).repr z (i, j) =
      TensorProduct.dualDistrib R A B (b.coord i ⊗ₜ[R] c.coord j) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp only [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    TensorProduct.dualDistrib_apply, Module.Basis.coord_apply, mul_comm]
  | add _ _ hu hv => simp only [map_add, add_apply, hu, hv]

/-- Coordinate functionals separate tensors in `A ⊗[R] B` when `A` and `B` are free. -/
theorem tensor_eq_of_dualDistrib_eq [Module.Free R A] [Module.Free R B] {u v : A ⊗[R] B}
    (h : ∀ (ξ : Module.Dual R A) (η : Module.Dual R B),
      TensorProduct.dualDistrib R A B (ξ ⊗ₜ[R] η) u =
        TensorProduct.dualDistrib R A B (ξ ⊗ₜ[R] η) v) : u = v := by
  let b := Module.Free.chooseBasis R A; let c := Module.Free.chooseBasis R B
  apply (b.tensorProduct c).repr.injective; ext ⟨i, j⟩
  simp only [basis_tensorProduct_repr_eq_dualDistrib]; exact h (b.coord i) (c.coord j)

/-- Triple dual functionals separate tensors in `A ⊗[R] (A ⊗[R] A)` when `A` is free. -/
theorem tensor3_eq_of_tripleDual_eq [Module.Free R A] {u v : A ⊗[R] (A ⊗[R] A)}
    (h : ∀ ξ η ζ : Module.Dual R A,
      TensorProduct.dualDistrib R A (A ⊗[R] A)
          (ξ ⊗ₜ[R] TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ζ)) u =
        TensorProduct.dualDistrib R A (A ⊗[R] A)
          (ξ ⊗ₜ[R] TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ζ)) v) : u = v := by
  let b := Module.Free.chooseBasis R A
  apply (b.tensorProduct (b.tensorProduct b)).repr.injective; ext ⟨i, ⟨j, k⟩⟩
  have hcoord (z : A ⊗[R] (A ⊗[R] A)) : (b.tensorProduct (b.tensorProduct b)).repr z (i, (j, k)) =
      tripleDualEval (b.coord i) (b.coord j) (b.coord k) z := by
    rw [basis_tensorProduct_repr_eq_dualDistrib]
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [TensorProduct.dualDistrib_apply, Module.Basis.coord_apply,
      tripleDualEval]; rw [basis_tensorProduct_repr_eq_dualDistrib]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [hcoord u, hcoord v]; exact h (b.coord i) (b.coord j) (b.coord k)

/-- Over any free `R`-module `A`, `Δ` is a perm coalgebra iff `dualMul Δ` is a perm
multiplication. -/
theorem isCoalgebra_iff_isPermMul_dualMul [Module.Free R A] {Δ : A →ₗ[R] A ⊗[R] A} :
    IsCoalgebra Δ ↔ LinearMap.IsPermMul (dualMul Δ) := by
  refine ⟨isPermMul_dualMul_of_isCoalgebra, fun h ↦ ⟨LinearMap.ext fun x ↦ ?_,
      LinearMap.ext fun x ↦ ?_⟩⟩
  · refine tensor3_eq_of_tripleDual_eq fun ξ η ζ ↦ ?_
    dsimp only [LinearMap.comp_apply]
    change tripleDualEval ξ η ζ _ = tripleDualEval ξ η ζ _
    rw [← tripleDualEval_dualMul_left, ← tripleDualEval_dualMul_right]
    exact LinearMap.congr_fun (h.mul_assoc ξ η ζ) x
  · refine tensor3_eq_of_tripleDual_eq fun ξ η ζ ↦ ?_
    dsimp only [LinearMap.comp_apply]
    change tripleDualEval ξ η ζ _ = tripleDualEval ξ η ζ _
    rw [tripleDualEval_comm_lTensor, ← tripleDualEval_dualMul_right,
      ← tripleDualEval_dualMul_right]
    exact (LinearMap.congr_fun (h.mul_right_comm ξ η ζ) x).symm

section DualComul
variable [Module.Free R A] [Module.Finite R A]

/-- Dual comultiplication on `Module.Dual R A` induced by `mul` on finite free `A`. -/
noncomputable def dualComul (mul : A →ₗ[R] A →ₗ[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A ⊗[R] Module.Dual R A :=
  (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ
    (TensorProduct.uncurry (.id R) A A A mul).dualMap

theorem dualComul_def (mul : A →ₗ[R] A →ₗ[R] A) : dualComul mul =
    (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ
      (TensorProduct.uncurry (.id R) A A A mul).dualMap := by rfl

@[simp, grind =]
theorem dualDistrib_dualComul (mul : A →ₗ[R] A →ₗ[R] A) (ξ : Module.Dual R A) (x y : A) :
    TensorProduct.dualDistrib R A A (dualComul mul ξ) (x ⊗ₜ[R] y) = ξ (mul x y) := by
  rw [dualComul_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]; rfl

private lemma dualDistrib_eval_tmul [Module.IsReflexive R B]
    (z : Module.Dual R A ⊗[R] Module.Dual R B) (x : A) (y : B) :
    TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R B)
        (Module.evalEquiv R A x ⊗ₜ[R] Module.evalEquiv R B y) z =
      TensorProduct.dualDistrib R A B z (x ⊗ₜ[R] y) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

private lemma dualDistrib_evalEquiv [Module.IsReflexive R B] (z : A ⊗[R] B)
    (ξ : Module.Dual R A) (η : Module.Dual R B) :
    TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R B)
        (TensorProduct.map (Module.evalEquiv R A).toLinearMap
          (Module.evalEquiv R B).toLinearMap z) (ξ ⊗ₜ[R] η) =
      TensorProduct.dualDistrib R A B (ξ ⊗ₜ[R] η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

/-- Applying `dualMul` to `dualComul mul` recovers `mul` on `A` via `Module.evalEquiv`. -/
theorem dualMul_dualComul (mul : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    dualMul (dualComul mul) (Module.evalEquiv R A x) (Module.evalEquiv R A y) =
      Module.evalEquiv R A (mul x y) := by
  ext ξ; rw [dualMul_apply, dualDistrib_eval_tmul, dualDistrib_dualComul]; rfl

/-- Applying `dualComul` to `dualMul Δ` recovers `Δ` via `Module.evalEquiv`. -/
theorem dualComul_dualMul (Δ : A →ₗ[R] A ⊗[R] A) (x : A) :
    dualComul (dualMul Δ) (Module.evalEquiv R A x) =
      TensorProduct.map (Module.evalEquiv R A).toLinearMap (Module.evalEquiv R A).toLinearMap
        (Δ x) := by
  apply (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)).injective
  refine TensorProduct.ext' fun ξ η ↦ ?_
  have h1 : TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)
      (dualComul (dualMul Δ) (Module.evalEquiv R A x)) (ξ ⊗ₜ[R] η) = dualMul Δ ξ η x := by
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv,
      dualDistrib_dualComul]; rfl
  have h2 : TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)
      (TensorProduct.map (Module.evalEquiv R A).toLinearMap (Module.evalEquiv R A).toLinearMap
        (Δ x)) (ξ ⊗ₜ[R] η) = dualMul Δ ξ η x := by
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv,
      dualDistrib_evalEquiv]; rfl
  exact h1.trans h2.symm

/-- `dualComul mul` is a perm coalgebra structure iff `mul` is a perm multiplication. -/
theorem isCoalgebra_dualComul_iff {mul : A →ₗ[R] A →ₗ[R] A} :
    IsCoalgebra (dualComul mul) ↔ LinearMap.IsPermMul mul := by
  rw [isCoalgebra_iff_isPermMul_dualMul, LinearMap.isPermMul_iff, LinearMap.isPermMul_iff]
  refine ⟨fun ⟨hAs, hRC⟩ ↦ ⟨fun x y z ↦ (Module.evalEquiv R A).injective ?_,
      fun x y z ↦ (Module.evalEquiv R A).injective ?_⟩, fun ⟨hAs, hRC⟩ ↦ ?_⟩
  · simpa only [dualMul_dualComul] using
      hAs (Module.evalEquiv R A x) (Module.evalEquiv R A y) (Module.evalEquiv R A z)
  · simpa only [dualMul_dualComul] using
      hRC (Module.evalEquiv R A x) (Module.evalEquiv R A y) (Module.evalEquiv R A z)
  · refine ⟨fun φ ψ χ ↦ ?_, fun φ ψ χ ↦ ?_⟩ <;>
    · obtain ⟨x, rfl⟩ := (Module.evalEquiv R A).surjective φ
      obtain ⟨y, rfl⟩ := (Module.evalEquiv R A).surjective ψ
      obtain ⟨z, rfl⟩ := (Module.evalEquiv R A).surjective χ
      simp only [dualMul_dualComul, hAs, hRC]

end DualComul

section TransferredDualComul
variable (e : B ≃ₗ[R] Module.Dual R A)

/-- Transfer `dualMul Δ` from `Module.Dual R A` to `B` along `e : B ≃ₗ[R] Module.Dual R A`. -/
def dualMulOn (Δ : A →ₗ[R] A ⊗[R] A) : B →ₗ[R] B →ₗ[R] B :=
  e.symm.conj.toLinearMap ∘ₗ dualMul Δ ∘ₗ e.toLinearMap

theorem dualMulOn_def (Δ : A →ₗ[R] A ⊗[R] A) :
    dualMulOn e Δ = e.symm.conj.toLinearMap ∘ₗ dualMul Δ ∘ₗ e.toLinearMap := by rfl

@[simp, grind =]
theorem apply_dualMulOn (Δ : A →ₗ[R] A ⊗[R] A) (b₁ b₂ : B) (x : A) :
    e (dualMulOn e Δ b₁ b₂) x = TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (Δ x) := by
  simp only [dualMulOn_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conj_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, dualMul_apply]

/-- Transferred multiplication `dualMulOn e Δ` is perm iff `dualMul Δ` is perm. -/
theorem isPermMul_dualMulOn_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    LinearMap.IsPermMul (dualMulOn e Δ) ↔ LinearMap.IsPermMul (dualMul Δ) := by
  have hmul (b₁ b₂ : B) : e (dualMulOn e Δ b₁ b₂) = dualMul Δ (e b₁) (e b₂) := by ext x; simp
  rw [LinearMap.isPermMul_iff, LinearMap.isPermMul_iff]
  refine ⟨fun ⟨hAs, hRC⟩ ↦ ⟨fun ξ η ζ ↦ ?_, fun ξ η ζ ↦ ?_⟩,
      fun ⟨hAs, hRC⟩ ↦ ⟨fun b₁ b₂ b₃ ↦ e.injective ?_, fun b₁ b₂ b₃ ↦ e.injective ?_⟩⟩
  · obtain ⟨b₁, rfl⟩ := e.surjective ξ; obtain ⟨b₂, rfl⟩ := e.surjective η
    obtain ⟨b₃, rfl⟩ := e.surjective ζ; simpa only [hmul] using congrArg e (hAs b₁ b₂ b₃)
  · obtain ⟨b₁, rfl⟩ := e.surjective ξ; obtain ⟨b₂, rfl⟩ := e.surjective η
    obtain ⟨b₃, rfl⟩ := e.surjective ζ; simpa only [hmul] using congrArg e (hRC b₁ b₂ b₃)
  · simpa only [hmul] using hAs (e b₁) (e b₂) (e b₃)
  · simpa only [hmul] using hRC (e b₁) (e b₂) (e b₃)

/-- Over free `A`, `Δ` is a perm coalgebra iff `dualMulOn e Δ` is a perm multiplication. -/
theorem isCoalgebra_iff_isPermMul_dualMulOn [Module.Free R A] (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra Δ ↔ LinearMap.IsPermMul (dualMulOn e Δ) :=
  isCoalgebra_iff_isPermMul_dualMul.trans (isPermMul_dualMulOn_iff e Δ).symm

/-- Transfer `dualComul mulB` from `Module.Dual R B` to `A` along `e`. -/
noncomputable def dualComulOn [Module.Free R A] [Module.Finite R A]
    (mulB : B →ₗ[R] B →ₗ[R] B) : A →ₗ[R] A ⊗[R] A :=
  have : Module.Free R B := Module.Free.of_equiv e.symm
  have : Module.Finite R B := Module.Finite.equiv e.symm
  TensorProduct.map (evalEquivOfDual e).symm.toLinearMap (evalEquivOfDual e).symm.toLinearMap ∘ₗ
    dualComul mulB ∘ₗ (evalEquivOfDual e).toLinearMap

theorem dualComulOn_def [Module.Free R A] [Module.Finite R A] (mulB : B →ₗ[R] B →ₗ[R] B) :
    dualComulOn e mulB =
      have : Module.Free R B := Module.Free.of_equiv e.symm
      have : Module.Finite R B := Module.Finite.equiv e.symm
      TensorProduct.map (evalEquivOfDual e).symm.toLinearMap
          (evalEquivOfDual e).symm.toLinearMap ∘ₗ
        dualComul mulB ∘ₗ (evalEquivOfDual e).toLinearMap := by rfl

@[simp, grind =]
theorem dualDistrib_dualComulOn [Module.Free R A] [Module.Finite R A]
    (mulB : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ : B) (x : A) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (dualComulOn e mulB x) =
      e (mulB b₁ b₂) x := by
  have : Module.Free R B := Module.Free.of_equiv e.symm
  have : Module.Finite R B := Module.Finite.equiv e.symm
  have hev (b : B) : (e b).comp (evalEquivOfDual e).symm.toLinearMap =
      Module.evalEquiv R B b := by
    ext φ
    have h := LinearMap.congr_fun ((evalEquivOfDual e).apply_symm_apply φ) b
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, evalEquivOfDual_apply,
      Module.evalEquiv_apply, Module.Dual.eval_apply] using h
  rw [dualComulOn_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualDistrib_map, hev b₁, hev b₂, dualDistrib_eval_tmul, dualDistrib_dualComul,
    evalEquivOfDual_apply]

@[simp, grind =] theorem dualMulOn_dualComulOn [Module.Free R A] [Module.Finite R A]
    (mulB : B →ₗ[R] B →ₗ[R] B) : dualMulOn e (dualComulOn e mulB) = mulB := by
  ext b₁ b₂; apply e.injective; ext x; simp only [apply_dualMulOn, dualDistrib_dualComulOn]

@[simp, grind =] theorem dualComulOn_dualMulOn [Module.Free R A] [Module.Finite R A]
    (Δ : A →ₗ[R] A ⊗[R] A) : dualComulOn e (dualMulOn e Δ) = Δ := by
  ext x; refine tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_
  obtain ⟨b₁, rfl⟩ := e.surjective ξ; obtain ⟨b₂, rfl⟩ := e.surjective η
  rw [dualDistrib_dualComulOn, apply_dualMulOn]

/-- Over finite free `A`, `dualComulOn e mulB` is a perm coalgebra iff `mulB` is perm. -/
theorem isCoalgebra_dualComulOn_iff [Module.Free R A] [Module.Finite R A]
    {mulB : B →ₗ[R] B →ₗ[R] B} : IsCoalgebra (dualComulOn e mulB) ↔ LinearMap.IsPermMul mulB := by
  rw [isCoalgebra_iff_isPermMul_dualMulOn e, dualMulOn_dualComulOn]

end TransferredDualComul

end CoalgebraDefs

/-! ### 2. Perm Bialgebras and Matched Pairs -/

section BialgebraDefs
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- First bialgebra compatibility condition between `mul` and `Δ`. -/
def IsBialgebraCompat1 (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
      Δ (mul y x) - (TensorProduct.comm R A A).toLinearMap (Δ (mul y x))) ∧
    (∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
      (rightMul mul y).rTensor A (Δ x) -
          (TensorProduct.comm R A A).toLinearMap ((rightMul mul y).lTensor A (Δ x)) +
        (rightMul mul x).lTensor A (Δ y) -
          (TensorProduct.comm R A A).toLinearMap ((rightMul mul x).rTensor A (Δ y)))

theorem isBialgebraCompat1_def (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat1 mul Δ =
      ((∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
          Δ (mul y x) - (TensorProduct.comm R A A).toLinearMap (Δ (mul y x))) ∧
        (∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
          (rightMul mul y).rTensor A (Δ x) -
            (TensorProduct.comm R A A).toLinearMap ((rightMul mul y).lTensor A (Δ x)) +
            (rightMul mul x).lTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap ((rightMul mul x).rTensor A (Δ y)))) := by rfl

@[simp, grind =]
theorem isBialgebraCompat1_iff {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} :
    IsBialgebraCompat1 mul Δ ↔
      (∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
          Δ (mul y x) - (TensorProduct.comm R A A).toLinearMap (Δ (mul y x))) ∧
        (∀ x y : A, Δ (mul x y) - (TensorProduct.comm R A A).toLinearMap (Δ (mul x y)) =
          (rightMul mul y).rTensor A (Δ x) -
            (TensorProduct.comm R A A).toLinearMap ((rightMul mul y).lTensor A (Δ x)) +
            (rightMul mul x).lTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap ((rightMul mul x).rTensor A (Δ y))) := by
  rfl

theorem isBialgebraCompat1_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    IsBialgebraCompat1 mul (0 : A →ₗ[R] A ⊗[R] A) := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Second bialgebra compatibility condition between `mul` and `Δ`. -/
def IsBialgebraCompat2 (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) + (rightMul mul y).lTensor A (Δ x) -
      (leftMul mul y).lTensor A (Δ x)) ∧
    (∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) -
        (TensorProduct.comm R A A).toLinearMap ((leftMul mul x).lTensor A (Δ y)) +
        (rightMul mul y).lTensor A (Δ x)) ∧
    (∀ x y : A, Δ (mul x y) = (rightMul mul y).rTensor A (Δ x) +
        (rightMul mul x - leftMul mul x).lTensor A (Δ y) -
        (TensorProduct.comm R A A).toLinearMap ((rightMul mul x - leftMul mul x).rTensor A (Δ y)))

theorem isBialgebraCompat2_def (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat2 mul Δ =
      ((∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) +
          (rightMul mul y).lTensor A (Δ x) - (leftMul mul y).lTensor A (Δ x)) ∧
        (∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap ((leftMul mul x).lTensor A (Δ y)) +
            (rightMul mul y).lTensor A (Δ x)) ∧
        (∀ x y : A, Δ (mul x y) = (rightMul mul y).rTensor A (Δ x) +
            (rightMul mul x - leftMul mul x).lTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap
              ((rightMul mul x - leftMul mul x).rTensor A (Δ y)))) := by rfl

@[simp, grind =]
theorem isBialgebraCompat2_iff {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} :
    IsBialgebraCompat2 mul Δ ↔
      (∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) +
          (rightMul mul y).lTensor A (Δ x) - (leftMul mul y).lTensor A (Δ x)) ∧
        (∀ x y : A, Δ (mul x y) = (leftMul mul x).rTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap ((leftMul mul x).lTensor A (Δ y)) +
            (rightMul mul y).lTensor A (Δ x)) ∧
        (∀ x y : A, Δ (mul x y) = (rightMul mul y).rTensor A (Δ x) +
            (rightMul mul x - leftMul mul x).lTensor A (Δ y) -
            (TensorProduct.comm R A A).toLinearMap
              ((rightMul mul x - leftMul mul x).rTensor A (Δ y))) := by rfl

theorem isBialgebraCompat2_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    IsBialgebraCompat2 mul (0 : A →ₗ[R] A ⊗[R] A) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- A *perm bialgebra* consists of a perm multiplication `mul` and a perm comultiplication `Δ`
satisfying `IsBialgebraCompat1` and `IsBialgebraCompat2`. -/
def IsBialgebra (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  LinearMap.IsPermMul mul ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 mul Δ ∧ IsBialgebraCompat2 mul Δ

theorem isBialgebra_def (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) : IsBialgebra mul Δ =
    (LinearMap.IsPermMul mul ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 mul Δ ∧
      IsBialgebraCompat2 mul Δ) := by rfl

@[simp, grind =] theorem isBialgebra_iff {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} :
    IsBialgebra mul Δ ↔ LinearMap.IsPermMul mul ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 mul Δ ∧
      IsBialgebraCompat2 mul Δ := by rfl

theorem IsBialgebra.isPermMul {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebra mul Δ) : LinearMap.IsPermMul mul := h.1

theorem IsBialgebra.isCoalgebra {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebra mul Δ) : IsCoalgebra Δ := h.2.1

theorem IsBialgebra.compat1 {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebra mul Δ) : IsBialgebraCompat1 mul Δ := h.2.2.1

theorem IsBialgebra.compat2 {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebra mul Δ) : IsBialgebraCompat2 mul Δ := h.2.2.2

theorem isBialgebra_zero {mul : A →ₗ[R] A →ₗ[R] A} (h : LinearMap.IsPermMul mul) :
    IsBialgebra mul (0 : A →ₗ[R] A ⊗[R] A) :=
  ⟨h, isCoalgebra_zero, isBialgebraCompat1_zero mul, isBialgebraCompat2_zero mul⟩

private lemma dualDistrib_comm (ξ η : Module.Dual R A) (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) ((TensorProduct.comm R A A).toLinearMap z) =
      TensorProduct.dualDistrib R A A (η ⊗ₜ[R] ξ) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm]
  | add _ _ hu hv => simp only [map_add, hu, hv]

private lemma dualDistrib_rTensor (ξ η : Module.Dual R A) (f : Module.End R A) (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) (f.rTensor A z) =
      TensorProduct.dualDistrib R A A (f.dualMap ξ ⊗ₜ[R] η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

private lemma dualDistrib_lTensor (ξ η : Module.Dual R A) (f : Module.End R A) (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) (f.lTensor A z) =
      TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] f.dualMap η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

private lemma dualDistrib_comm_sub_comm_rTensor (ξ η : Module.Dual R A) (f : Module.End R A)
    (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] f.dualMap η)
        (z - (TensorProduct.comm R A A).toLinearMap z) =
      TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η)
        (f.lTensor A z - (TensorProduct.comm R A A).toLinearMap (f.rTensor A z)) := by
  rw [map_sub, map_sub, ← dualDistrib_lTensor, dualDistrib_comm, dualDistrib_comm,
    dualDistrib_rTensor]

private lemma dualDistrib_tmul_sub_dualMap (ξ η : Module.Dual R A) (f g : Module.End R A)
    (z : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] (f - g).dualMap η) z =
      TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η) (f.lTensor A z - g.lTensor A z) := by
  have hsub : (f - g).dualMap η = f.dualMap η - g.dualMap η := by ext y; simp
  rw [hsub, TensorProduct.tmul_sub, map_sub, LinearMap.sub_apply, ← dualDistrib_lTensor,
    ← dualDistrib_lTensor, ← map_sub]

private lemma e_coadjointLeftOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (b : B) :
    e (coadjointLeftOn e mul x b) = (rightMul mul x - leftMul mul x).dualMap (e b) := by
  ext y; simp

private lemma e_coadjointRightOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (b : B) : e (coadjointRightOn e mul x b) = (rightMul mul x).dualMap (e b) := by
  ext y; simp

private lemma e_evalCoadjointLeftOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (Δ : A →ₗ[R] A ⊗[R] A) (b₁ b₂ : B) (x : A) :
    e b₁ (evalCoadjointLeftOn e (dualMulOn e Δ) b₂ x) =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂)
        (Δ x - (TensorProduct.comm R A A).toLinearMap (Δ x)) := by
  rw [apply_evalCoadjointLeftOn, apply_dualMulOn, apply_dualMulOn, map_sub, dualDistrib_comm]

private lemma eval_mul_evalLeft [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.End R A) (b₁ b₂ : B) (x : A) :
    e b₁ (f (evalCoadjointLeftOn e (dualMulOn e Δ) b₂ x)) =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂)
        (f.rTensor A (Δ x) - (TensorProduct.comm R A A).toLinearMap (f.lTensor A (Δ x))) := by
  obtain ⟨b, hb⟩ := e.surjective (f.dualMap (e b₁))
  have hx : e b₁ (f (evalCoadjointLeftOn e (dualMulOn e Δ) b₂ x)) =
      e b (evalCoadjointLeftOn e (dualMulOn e Δ) b₂ x) := by rw [hb]; simp
  have h2 : TensorProduct.dualDistrib R A A (f.dualMap (e b₁) ⊗ₜ[R] e b₂)
      ((TensorProduct.comm R A A).toLinearMap (Δ x)) =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂)
        ((TensorProduct.comm R A A).toLinearMap (f.lTensor A (Δ x))) := by
    rw [dualDistrib_comm, ← dualDistrib_lTensor, ← dualDistrib_comm]
  rw [hx, e_evalCoadjointLeftOn, hb, map_sub, ← dualDistrib_rTensor, h2, ← map_sub]

private lemma eval_mul_evalRight [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.End R A) (b₁ b₂ : B) (x : A) :
    e b₁ (f (evalCoadjointRightOn e (dualMulOn e Δ) b₂ x)) =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (f.rTensor A (Δ x)) := by
  obtain ⟨b, hb⟩ := e.surjective (f.dualMap (e b₁))
  have hx : e b₁ (f (evalCoadjointRightOn e (dualMulOn e Δ) b₂ x)) =
      e b (evalCoadjointRightOn e (dualMulOn e Δ) b₂ x) := by rw [hb]; simp
  rw [hx, apply_evalCoadjointRightOn, apply_dualMulOn, hb, ← dualDistrib_rTensor]

private lemma eq_of_e_dual_eq [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    {x y : A} (h : ∀ b : B, e b x = e b y) : x = y :=
  (Module.evalEquiv R A).injective <| LinearMap.ext fun ξ ↦ by
    obtain ⟨b, rfl⟩ := e.surjective ξ; exact h b

private lemma tensor_eq_of_e_dualDistrib_eq [Module.Free R A] (e : B ≃ₗ[R] Module.Dual R A)
    {u v : A ⊗[R] A} (h : ∀ b₁ b₂ : B, TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) u =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) v) : u = v :=
  tensor_eq_of_dualDistrib_eq fun ξ η ↦ by
    obtain ⟨b₁, rfl⟩ := e.surjective ξ; obtain ⟨b₂, rfl⟩ := e.surjective η; exact h b₁ b₂

private lemma matchedPair_family1_iff [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    (∀ (x₁ x₂ : A) (y : B), evalCoadjointLeftOn e (dualMulOn e Δ) y (mul x₁ x₂) =
        mul (evalCoadjointLeftOn e (dualMulOn e Δ) y x₁) x₂ +
          evalCoadjointLeftOn e (dualMulOn e Δ) (coadjointRightOn e mul x₁ y) x₂ ∧
      evalCoadjointLeftOn e (dualMulOn e Δ) y (mul x₁ x₂) =
        evalCoadjointLeftOn e (dualMulOn e Δ) y (mul x₂ x₁)) ↔ IsBialgebraCompat1 mul Δ := by
  let L := evalCoadjointLeftOn e (dualMulOn e Δ); let cR := coadjointRightOn e mul
  let τ := (TensorProduct.comm R A A).toLinearMap
  have hR (b y : B) (x₁ x₂ : A) : e b (mul (L y x₁) x₂ + L (cR x₁ y) x₂) =
      TensorProduct.dualDistrib R A A (e b ⊗ₜ[R] e y) ((rightMul mul x₂).rTensor A (Δ x₁) -
        τ ((rightMul mul x₂).lTensor A (Δ x₁)) + (rightMul mul x₁).lTensor A (Δ x₂) -
        τ ((rightMul mul x₁).rTensor A (Δ x₂))) := by
    rw [map_add, ← rightMul_apply mul x₂, eval_mul_evalLeft, e_evalCoadjointLeftOn,
      e_coadjointRightOn, dualDistrib_comm_sub_comm_rTensor, ← map_add]
    exact congrArg (TensorProduct.dualDistrib R A A (e b ⊗ₜ[R] e y)) (by abel)
  refine ⟨fun h ↦ ⟨fun x₁ x₂ ↦ tensor_eq_of_e_dualDistrib_eq e fun b y ↦ ?_,
      fun x₁ x₂ ↦ tensor_eq_of_e_dualDistrib_eq e fun b y ↦ ?_⟩,
    fun ⟨hS, hE⟩ x₁ x₂ y ↦
      ⟨eq_of_e_dual_eq e fun b ↦ by rw [e_evalCoadjointLeftOn, hR, hE x₁ x₂],
       eq_of_e_dual_eq e fun b ↦ by simp only [e_evalCoadjointLeftOn, hS x₁ x₂]⟩⟩
  · simpa only [e_evalCoadjointLeftOn] using congrArg (e b) (h x₁ x₂ y).2
  · have h0 := congrArg (e b) (h x₁ x₂ y).1; rwa [e_evalCoadjointLeftOn, hR] at h0

private lemma matchedPair_family2_iff [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    (∀ (x₁ x₂ : A) (y : B), evalCoadjointRightOn e (dualMulOn e Δ) y (mul x₁ x₂) =
        mul x₁ (evalCoadjointRightOn e (dualMulOn e Δ) y x₂) +
          evalCoadjointRightOn e (dualMulOn e Δ) (coadjointLeftOn e mul x₂ y) x₁ ∧
      mul x₁ (evalCoadjointRightOn e (dualMulOn e Δ) y x₂) +
          evalCoadjointRightOn e (dualMulOn e Δ) (coadjointLeftOn e mul x₂ y) x₁ =
        mul x₁ (evalCoadjointLeftOn e (dualMulOn e Δ) y x₂) +
          evalCoadjointRightOn e (dualMulOn e Δ) (coadjointRightOn e mul x₂ y) x₁ ∧
      mul (evalCoadjointRightOn e (dualMulOn e Δ) y x₁) x₂ +
          evalCoadjointLeftOn e (dualMulOn e Δ) (coadjointLeftOn e mul x₁ y) x₂ =
        mul x₁ (evalCoadjointLeftOn e (dualMulOn e Δ) y x₂) +
          evalCoadjointRightOn e (dualMulOn e Δ) (coadjointRightOn e mul x₂ y) x₁) ↔
      IsBialgebraCompat2 mul Δ := by
  let L := evalCoadjointLeftOn e (dualMulOn e Δ); let R' := evalCoadjointRightOn e (dualMulOn e Δ)
  let cL := coadjointLeftOn e mul; let cR := coadjointRightOn e mul
  let dd (b y : B) := TensorProduct.dualDistrib R A A (e b ⊗ₜ[R] e y)
  let τ := (TensorProduct.comm R A A).toLinearMap
  have hT1 (b y : B) (x₁ x₂ : A) : e b (mul x₁ (R' y x₂) + R' (cL x₂ y) x₁) =
      dd b y ((leftMul mul x₁).rTensor A (Δ x₂) + (rightMul mul x₂).lTensor A (Δ x₁) -
        (leftMul mul x₂).lTensor A (Δ x₁)) := by
    rw [map_add, ← leftMul_apply mul x₁, eval_mul_evalRight, apply_evalCoadjointRightOn,
      apply_dualMulOn, e_coadjointLeftOn, dualDistrib_tmul_sub_dualMap, ← map_add]
    exact congrArg (dd b y) (by abel)
  have hT2 (b y : B) (x₁ x₂ : A) : e b (mul x₁ (L y x₂) + R' (cR x₂ y) x₁) =
      dd b y ((leftMul mul x₁).rTensor A (Δ x₂) - τ ((leftMul mul x₁).lTensor A (Δ x₂)) +
        (rightMul mul x₂).lTensor A (Δ x₁)) := by
    rw [map_add, ← leftMul_apply mul x₁, eval_mul_evalLeft, apply_evalCoadjointRightOn,
      apply_dualMulOn, e_coadjointRightOn, ← dualDistrib_lTensor, ← map_add]
  have hT3 (b y : B) (x₁ x₂ : A) : e b (mul (R' y x₁) x₂ + L (cL x₁ y) x₂) =
      dd b y ((rightMul mul x₂).rTensor A (Δ x₁) + (rightMul mul x₁ - leftMul mul x₁).lTensor A
        (Δ x₂) - τ ((rightMul mul x₁ - leftMul mul x₁).rTensor A (Δ x₂))) := by
    rw [map_add, ← rightMul_apply mul x₂, eval_mul_evalRight, e_evalCoadjointLeftOn,
      e_coadjointLeftOn, dualDistrib_comm_sub_comm_rTensor, ← map_add]
    exact congrArg (dd b y) (by abel)
  refine ⟨fun h ↦ ⟨fun x₁ x₂ ↦ tensor_eq_of_e_dualDistrib_eq e fun b y ↦ ?_,
      fun x₁ x₂ ↦ tensor_eq_of_e_dualDistrib_eq e fun b y ↦ ?_,
      fun x₁ x₂ ↦ tensor_eq_of_e_dualDistrib_eq e fun b y ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ x₁ x₂ y ↦
      ⟨eq_of_e_dual_eq e fun b ↦ by rw [apply_evalCoadjointRightOn, apply_dualMulOn, hT1, h1],
       eq_of_e_dual_eq e fun b ↦ by rw [hT1, hT2, ← h1, ← h2],
       eq_of_e_dual_eq e fun b ↦ by rw [hT3, hT2, ← h3, ← h2]⟩⟩
  · have h0 := congrArg (e b) (h x₁ x₂ y).1; rwa [apply_evalCoadjointRightOn, apply_dualMulOn,
      hT1] at h0
  · have h0 := congrArg (e b) ((h x₁ x₂ y).1.trans (h x₁ x₂ y).2.1)
    rwa [apply_evalCoadjointRightOn, apply_dualMulOn, hT2] at h0
  · have h0 := congrArg (e b) (((h x₁ x₂ y).1.trans (h x₁ x₂ y).2.1).trans (h x₁ x₂ y).2.2.symm)
    rwa [apply_evalCoadjointRightOn, apply_dualMulOn, hT3] at h0

private lemma compat_implies_family34 [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (hc1 : IsBialgebraCompat1 mul Δ) (hc2 : IsBialgebraCompat2 mul Δ) :
    (∀ (x : A) (y₁ y₂ : B), coadjointLeftOn e mul x (dualMulOn e Δ y₁ y₂) =
        dualMulOn e Δ (coadjointLeftOn e mul x y₁) y₂ +
          coadjointLeftOn e mul (evalCoadjointRightOn e (dualMulOn e Δ) y₁ x) y₂ ∧
      coadjointLeftOn e mul x (dualMulOn e Δ y₁ y₂) =
        coadjointLeftOn e mul x (dualMulOn e Δ y₂ y₁)) ∧
    (∀ (x : A) (y₁ y₂ : B), coadjointRightOn e mul x (dualMulOn e Δ y₁ y₂) =
        dualMulOn e Δ y₁ (coadjointRightOn e mul x y₂) +
          coadjointRightOn e mul (evalCoadjointLeftOn e (dualMulOn e Δ) y₂ x) y₁ ∧
      dualMulOn e Δ y₁ (coadjointRightOn e mul x y₂) +
          coadjointRightOn e mul (evalCoadjointLeftOn e (dualMulOn e Δ) y₂ x) y₁ =
        dualMulOn e Δ y₁ (coadjointLeftOn e mul x y₂) +
          coadjointRightOn e mul (evalCoadjointRightOn e (dualMulOn e Δ) y₂ x) y₁ ∧
      dualMulOn e Δ (coadjointRightOn e mul x y₁) y₂ +
          coadjointLeftOn e mul (evalCoadjointLeftOn e (dualMulOn e Δ) y₁ x) y₂ =
        dualMulOn e Δ y₁ (coadjointLeftOn e mul x y₂) +
          coadjointRightOn e mul (evalCoadjointRightOn e (dualMulOn e Δ) y₂ x) y₁) := by
  let L := evalCoadjointLeftOn e (dualMulOn e Δ); let R' := evalCoadjointRightOn e (dualMulOn e Δ)
  let cL := coadjointLeftOn e mul; let cR := coadjointRightOn e mul; let mB := dualMulOn e Δ
  refine ⟨fun x y₁ y₂ ↦ ⟨e.injective (LinearMap.ext fun z ↦ ?_),
      e.injective (LinearMap.ext fun z ↦ ?_)⟩, fun x y₁ y₂ ↦ ?_⟩
  · have hdiff : Δ (mul z x) - Δ (mul x z) = (rightMul mul x - leftMul mul x).rTensor A (Δ z) -
        (TensorProduct.comm R A A).toLinearMap
          ((rightMul mul z - leftMul mul z).rTensor A (Δ x)) := by
      rw [hc2.2.2 z x, hc2.1 x z]
      simp only [LinearMap.rTensor_sub, LinearMap.lTensor_sub, LinearMap.sub_apply]; abel
    have hxz := congrArg (TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂)) hdiff
    have h2 := eval_mul_evalRight e Δ (rightMul mul z - leftMul mul z) y₂ y₁ x
    simp only [map_sub, dualDistrib_rTensor, dualDistrib_comm, LinearMap.sub_apply,
      rightMul_apply, leftMul_apply] at hxz h2
    simp only [map_add, LinearMap.add_apply, apply_coadjointLeftOn, apply_dualMulOn]
    rw [hxz, ← e_coadjointLeftOn e mul x y₁, ← h2]; abel
  · have h1 := congrArg (TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂)) (hc1.1 z x)
    simp only [map_sub, dualDistrib_comm] at h1
    simp only [apply_coadjointLeftOn, apply_dualMulOn]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h1]; abel)
  · have hLHS (z : A) : e (cR x (mB y₁ y₂)) z =
        TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂) (Δ (mul z x)) := by simp [cR, mB]
    have h4A (z : A) : e (cR x (mB y₁ y₂)) z = e (mB y₁ (cR x y₂) + cR (L y₂ x) y₁) z := by
      have h2b := congrArg (TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂)) (hc2.2.1 z x)
      have hL := eval_mul_evalLeft e Δ (leftMul mul z) y₁ y₂ x
      simp only [map_add, map_sub, dualDistrib_rTensor, dualDistrib_lTensor, dualDistrib_comm,
        leftMul_apply] at h2b hL
      rw [hLHS, h2b, map_add, LinearMap.add_apply, apply_dualMulOn,
        ← e_coadjointRightOn e mul x y₂, apply_coadjointRightOn, ← hL]; abel
    have h4B0 (z : A) : e (cR x (mB y₁ y₂)) z = e (mB y₁ (cL x y₂) + cR (R' y₂ x) y₁) z := by
      have h2a := congrArg (TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂)) (hc2.1 z x)
      have hR := eval_mul_evalRight e Δ (leftMul mul z) y₁ y₂ x
      simp only [map_add, map_sub, dualDistrib_rTensor, dualDistrib_lTensor,
        leftMul_apply] at h2a hR
      rw [hLHS, h2a, map_add, LinearMap.add_apply, apply_dualMulOn, apply_coadjointRightOn, ← hR,
        e_coadjointLeftOn, dualDistrib_tmul_sub_dualMap, map_sub, dualDistrib_lTensor,
        dualDistrib_lTensor]; abel
    have h4C0 (z : A) : e (cR x (mB y₁ y₂)) z = e (mB (cR x y₁) y₂ + cL (L y₁ x) y₂) z := by
      have h2c := congrArg (TensorProduct.dualDistrib R A A (e y₁ ⊗ₜ[R] e y₂)) (hc2.2.2 z x)
      have hL := eval_mul_evalLeft e Δ (rightMul mul z - leftMul mul z) y₂ y₁ x
      simp only [map_add, map_sub, dualDistrib_rTensor, dualDistrib_lTensor, dualDistrib_comm,
        LinearMap.sub_apply, rightMul_apply, leftMul_apply] at h2c hL
      have hsub := congrArg Neg.neg hL; simp only [neg_sub] at hsub
      rw [hLHS, h2c, map_add, LinearMap.add_apply, apply_dualMulOn, apply_coadjointLeftOn,
        ← e_coadjointRightOn e mul x y₁, hsub]; abel
    exact ⟨e.injective (LinearMap.ext h4A),
      e.injective (LinearMap.ext fun z ↦ (h4A z).symm.trans (h4B0 z)),
      e.injective (LinearMap.ext fun z ↦ (h4C0 z).symm.trans (h4B0 z))⟩

/-- **Perm bialgebra ↔ matched pair equivalence**: over a finite free module `A`, `(mul, Δ)` is a
perm bialgebra iff `(mul, dualMulOn e Δ)` with the coadjoint actions forms a matched pair. -/
theorem isBialgebra_iff_isMatchedPair [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebra mul Δ ↔
      IsMatchedPair mul (dualMulOn e Δ) (coadjointLeftOn e mul) (coadjointRightOn e mul)
        (evalCoadjointLeftOn e (dualMulOn e Δ)) (evalCoadjointRightOn e (dualMulOn e Δ)) := by
  rw [isBialgebra_iff, isMatchedPair_iff]
  refine ⟨fun ⟨hmul, hco, hc1, hc2⟩ ↦ ?_, fun ⟨hmul, hmulB, _, _, hF1, hF2, _, _⟩ ↦
      ⟨hmul, (isCoalgebra_iff_isPermMul_dualMulOn e Δ).mpr hmulB,
        (matchedPair_family1_iff e mul Δ).mp hF1, (matchedPair_family2_iff e mul Δ).mp hF2⟩⟩
  have hmulB := (isCoalgebra_iff_isPermMul_dualMulOn e Δ).mp hco
  have hF12 := compat_implies_family34 e hc1 hc2
  exact ⟨hmul, hmulB, isRep_coadjointOn e hmul, isRep_evalCoadjointOn e hmulB,
    (matchedPair_family1_iff e mul Δ).mpr hc1, (matchedPair_family2_iff e mul Δ).mpr hc2,
    hF12.1, hF12.2⟩

/-- Transferred bialgebra-matched-pair equivalence for `dualComulOn e mulB` on finite free `A`. -/
theorem isBialgebra_dualComulOn_iff_isMatchedPair [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) :
    IsBialgebra mulA (dualComulOn e mulB) ↔
      IsMatchedPair mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
        (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB) := by
  simpa only [dualMulOn_dualComulOn] using
    isBialgebra_iff_isMatchedPair e mulA (dualComulOn e mulB)

end BialgebraDefs

/-! ### 3. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Comultiplication `(x₁, x₂) ↦ x₁ • ((0, 1) ⊗ₜ (0, 1))` on `R × R`. -/
def rightProjComul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) ⊗[R] (R × R) :=
  LinearMap.toSpanSingleton R ((R × R) ⊗[R] (R × R)) (((0, 1) : R × R) ⊗ₜ[R] (0, 1)) ∘ₗ
    LinearMap.fst R R R

/-- Definitional unfolding of `rightProjComul`. -/
theorem rightProjComul_def (R : Type*) [CommRing R] :
    rightProjComul R =
      LinearMap.toSpanSingleton R ((R × R) ⊗[R] (R × R)) (((0, 1) : R × R) ⊗ₜ[R] (0, 1)) ∘ₗ
        LinearMap.fst R R R := by rfl

/-- Evaluation formula for `rightProjComul`. -/
@[simp, grind =]
theorem rightProjComul_apply (R : Type*) [CommRing R] (x : R × R) :
    rightProjComul R x = x.1 • (((0, 1) : R × R) ⊗ₜ[R] (0, 1)) := by rfl

/-- Nontrivial perm bialgebra and matched-pair witness on `(R × R, rightProjPermMul R)`. -/
theorem rightProj_bialgebra_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let m := rightProjPermMul R
    let Δ := rightProjComul R
    let e := LinearEquiv.refl R (Module.Dual R (R × R))
    Δ ≠ 0 ∧ dualMul Δ ≠ 0 ∧ IsBialgebra m Δ ∧
      IsMatchedPair m (dualMulOn e Δ) (coadjointLeftOn e m) (coadjointRightOn e m)
        (evalCoadjointLeftOn e (dualMulOn e Δ)) (evalCoadjointRightOn e (dualMulOn e Δ)) := by
  intro m Δ e
  have hΔ0 : Δ ≠ 0 := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib R (R × R) (R × R)
      (LinearMap.snd R R R ⊗ₜ[R] LinearMap.snd R R R)) (LinearMap.congr_fun h (1, 0))
    simp [Δ] at h1
  have hDual0 : dualMul Δ ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h
      (LinearMap.snd R R R)) (LinearMap.snd R R R)) (1, 0)
    simp [Δ] at h1
  have hmul_l (z : R × R) : leftMul m z ((0 : R), (1 : R)) = 0 := by ext <;> simp [m]
  have hmul_r (z : R × R) : rightMul m z ((0 : R), (1 : R)) = z.1 • ((0 : R), (1 : R)) := by
    ext <;> simp [m]
  have hBi : IsBialgebra m Δ := by
    refine ⟨isPermMul_rightProjPermMul R,
      ⟨LinearMap.ext fun x ↦ by simp [Δ], LinearMap.ext fun x ↦ by simp [Δ]⟩,
      ⟨fun x y ↦ by simp [Δ],
       fun x y ↦ by
         simp only [Δ, rightProjComul_apply, map_smul, LinearMap.rTensor_tmul,
           LinearMap.lTensor_tmul, hmul_r, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
           smul_smul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, m,
           rightProjPermMul_apply]
         rw [mul_comm y.1 x.1]; abel⟩,
      ⟨fun x y ↦ by
         simp only [Δ, rightProjComul_apply, map_smul, LinearMap.rTensor_tmul,
           LinearMap.lTensor_tmul, hmul_l, hmul_r, TensorProduct.zero_tmul,
           TensorProduct.tmul_zero, TensorProduct.tmul_smul, smul_smul, smul_zero, zero_add,
           sub_zero, m, rightProjPermMul_apply],
       fun x y ↦ by
         simp only [Δ, rightProjComul_apply, map_smul, LinearMap.rTensor_tmul,
           LinearMap.lTensor_tmul, hmul_l, hmul_r, TensorProduct.zero_tmul,
           TensorProduct.tmul_zero, TensorProduct.tmul_smul, smul_smul, smul_zero, map_zero,
           sub_zero, zero_add, m, rightProjPermMul_apply],
       fun x y ↦ by
         simp only [Δ, rightProjComul_apply, map_smul, LinearMap.rTensor_tmul,
           LinearMap.lTensor_tmul, LinearMap.sub_apply, hmul_l, hmul_r, sub_zero,
           TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
           LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, m, rightProjPermMul_apply]
         rw [mul_comm y.1 x.1]; abel⟩⟩
  exact ⟨hΔ0, hDual0, hBi, (isBialgebra_iff_isMatchedPair e m Δ).mp hBi⟩

/-- Non-coalgebra separation witness on `R × R`: `(x₁, x₂) ↦ x₁ • ((0, 1) ⊗ₜ (1, 0))` fails
right-cocommutativity over any nontrivial `R`. -/
theorem not_isCoalgebra_flip_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let Δ := LinearMap.toSpanSingleton R ((R × R) ⊗[R] (R × R)) (((0, 1) : R × R) ⊗ₜ[R] (1, 0)) ∘ₗ
      LinearMap.fst R R R
    ¬ IsCoalgebra Δ := by
  intro Δ hCo
  have h1 := congrArg (TensorProduct.dualDistrib R (R × R) ((R × R) ⊗[R] (R × R))
    (LinearMap.snd R R R ⊗ₜ[R] TensorProduct.dualDistrib R (R × R) (R × R)
      (LinearMap.snd R R R ⊗ₜ[R] LinearMap.fst R R R)))
    (LinearMap.congr_fun hCo.cocomm_right (1, 0))
  simp [Δ] at h1

end Witnesses

end PermAlgebra

end
