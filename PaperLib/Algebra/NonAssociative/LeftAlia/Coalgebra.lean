module

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Left-Alia Coalgebras, Bialgebras, and Linear Duality

This module defines left-Alia coalgebras and left-Alia bialgebras over an arbitrary commutative ring
`R`, develops the canonical dual pairings on two-fold and three-fold tensor products, establishes
the duality between left-Alia coalgebra structures on `A` and left-Alia algebra structures on the
dual module `Module.Dual R A` (including an exact equivalence when `A` is finitely generated and
free over `R`), and constructs nontrivial 3-dimensional positive and negative witnesses over `ℚ`.

## Main declarations

- `PaperLib.LeftAlia.tensorSwap`, `PaperLib.LeftAlia.tensorSwap_comp_tensorSwap`,
  `PaperLib.LeftAlia.tensorCycle`, `PaperLib.LeftAlia.tensorCycle_comp_tensorCycle_tmul`,
  `PaperLib.LeftAlia.tensorCycle_cube`.
- `PaperLib.LeftAlia.coalgebraOperator`, `PaperLib.LeftAlia.IsLeftAliaCoalgebra`,
  `PaperLib.LeftAlia.isLeftAliaCoalgebra_iff`, `PaperLib.LeftAlia.isLeftAliaCoalgebra_zero`.
- `PaperLib.LeftAlia.pairTensor2`, `PaperLib.LeftAlia.pairTensor2_tensorSwap`,
  `PaperLib.LeftAlia.pairTensor2_rTensor`, `PaperLib.LeftAlia.pairTensor2_lTensor`,
  `PaperLib.LeftAlia.pairTensor3`, `PaperLib.LeftAlia.pairTensor3_rTensor_swap`,
  `PaperLib.LeftAlia.pairTensor3_tensorCycle`, `PaperLib.LeftAlia.pairTensor3_tensorCycle_sq`.
- `PaperLib.LeftAlia.eq_zero_of_forall_pairTensor2_eq_zero`,
  `PaperLib.LeftAlia.eq_zero_of_forall_pairTensor3_eq_zero`.
- `PaperLib.LeftAlia.dualBracket`, `PaperLib.LeftAlia.dualComul`,
  `PaperLib.LeftAlia.pairTensor2_dualComul`, `PaperLib.LeftAlia.dualBracket_dualComul`,
  `PaperLib.LeftAlia.dualComul_dualBracket`.
- `PaperLib.LeftAlia.pairTensor3_coalgebraOperator`,
  `PaperLib.LeftAlia.IsLeftAliaCoalgebra.isLeftAlia_dualBracket`,
  `PaperLib.LeftAlia.isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket`,
  `PaperLib.LeftAlia.isLeftAliaCoalgebra_dualComul_iff`.
- `PaperLib.LeftAlia.bialgebraCompatExpr`, `PaperLib.LeftAlia.IsBialgebraCompat`,
  `PaperLib.LeftAlia.isBialgebraCompat_zero`, `PaperLib.LeftAlia.IsLeftAliaBialgebra`,
  `PaperLib.LeftAlia.IsLeftAlia.isLeftAliaBialgebra_zero`,
  `PaperLib.LeftAlia.pairTensor2_bialgebraCompatExpr`.
- `PaperLib.LeftAlia.witnessComulRat`, `PaperLib.LeftAlia.witnessComulRat_ne_zero`,
  `PaperLib.LeftAlia.isLeftAliaCoalgebra_witnessComulRat`,
  `PaperLib.LeftAlia.isBialgebraCompat_witnessRat`,
  `PaperLib.LeftAlia.isLeftAliaBialgebra_witnessRat`, `PaperLib.LeftAlia.nonLeftAliaComulRat`,
  `PaperLib.LeftAlia.not_isLeftAliaCoalgebra_nonLeftAliaComulRat`,
  `PaperLib.LeftAlia.not_isLeftAlia_dualBracket_nonLeftAliaComulRat`,
  `PaperLib.LeftAlia.incompatComulRat`, `PaperLib.LeftAlia.isLeftAliaCoalgebra_incompatComulRat`,
  `PaperLib.LeftAlia.not_isBialgebraCompat_incompatRat`,
  `PaperLib.LeftAlia.not_isLeftAliaBialgebra_incompatRat`.

## References

* Kang Chuangchuang, Liu Guilai, Wang Zhuo, Yu Shizhuo, *Manin triples and bialgebras of
  Left-Alia algebras associated to invariant theory*, arXiv:2403.05339 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.LeftAlia

/-! ### 1. Tensor permutations `τ` and `ξ` -/

section TensorPermutations

/-- The tensor-factor swap `τ : A ⊗[R] A →ₗ[R] A ⊗[R] A` sending `x ⊗ₜ y` to `y ⊗ₜ x`. -/
@[expose] def tensorSwap (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A A).toLinearMap

/-- Definitional unfolding of `PaperLib.LeftAlia.tensorSwap`. -/
theorem tensorSwap_def (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    tensorSwap R A = (TensorProduct.comm R A A).toLinearMap := rfl

@[simp, grind =] theorem tensorSwap_tmul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (x y : A) : tensorSwap R A (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

/-- The tensor-factor swap `tensorSwap R A` is an involution. -/
theorem tensorSwap_comp_tensorSwap (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    tensorSwap R A ∘ₗ tensorSwap R A = LinearMap.id :=
  TensorProduct.ext' fun x y ↦ by simp

/-- The cyclic tensor permutation `ξ : (A ⊗[R] A) ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] A` sending
`(x ⊗ₜ y) ⊗ₜ z` to `(y ⊗ₜ z) ⊗ₜ x`. -/
@[expose] def tensorCycle (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  (TensorProduct.comm R A (A ⊗[R] A)).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap

/-- Definitional unfolding of `PaperLib.LeftAlia.tensorCycle`. -/
theorem tensorCycle_def (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    tensorCycle R A =
      (TensorProduct.comm R A (A ⊗[R] A)).toLinearMap ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap := rfl

@[simp, grind =] theorem tensorCycle_tmul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (x y z : A) :
    tensorCycle R A ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (y ⊗ₜ[R] z) ⊗ₜ[R] x := rfl

/-- Applying `tensorCycle R A` twice sends `(x ⊗ₜ y) ⊗ₜ z` to `(z ⊗ₜ x) ⊗ₜ y`. -/
theorem tensorCycle_comp_tensorCycle_tmul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (x y z : A) :
    (tensorCycle R A ∘ₗ tensorCycle R A) ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (z ⊗ₜ[R] x) ⊗ₜ[R] y := by
  simp

/-- The cyclic permutation `tensorCycle R A` has order dividing `3`. -/
theorem tensorCycle_cube (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    tensorCycle R A ∘ₗ tensorCycle R A ∘ₗ tensorCycle R A = LinearMap.id :=
  TensorProduct.ext_threefold fun x y z ↦ by simp

end TensorPermutations

/-! ### 2. Left-Alia coalgebras -/

section Coalgebra

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The left-Alia coalgebra operator
`(id + ξ + ξ²) ∘ (τ ⊗ id - id) ∘ (δ ⊗ id) ∘ δ : A →ₗ[R] (A ⊗[R] A) ⊗[R] A`
associated to an `R`-linear comultiplication `δ : A →ₗ[R] A ⊗[R] A`. -/
@[expose] def coalgebraOperator (δ : A →ₗ[R] A ⊗[R] A) : A →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  (LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A) ∘ₗ
    ((tensorSwap R A).rTensor A - LinearMap.id) ∘ₗ δ.rTensor A ∘ₗ δ

/-- Definitional unfolding of `PaperLib.LeftAlia.coalgebraOperator`. -/
theorem coalgebraOperator_def (δ : A →ₗ[R] A ⊗[R] A) :
    coalgebraOperator δ =
      (LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A) ∘ₗ
        ((tensorSwap R A).rTensor A - LinearMap.id) ∘ₗ δ.rTensor A ∘ₗ δ := rfl

/-- An `R`-linear map `δ : A →ₗ[R] A ⊗[R] A` defines a *left-Alia coalgebra* over `R` if
`coalgebraOperator δ = 0`. -/
@[expose] def IsLeftAliaCoalgebra (δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  coalgebraOperator δ = 0

/-- Definitional unfolding of `PaperLib.LeftAlia.IsLeftAliaCoalgebra`. -/
theorem isLeftAliaCoalgebra_def (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaCoalgebra δ ↔ coalgebraOperator δ = 0 := Iff.rfl

@[simp, grind =] theorem isLeftAliaCoalgebra_iff (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaCoalgebra δ ↔ coalgebraOperator δ = 0 := Iff.rfl

/-- The zero `R`-linear map defines a left-Alia coalgebra on any `R`-module. -/
theorem isLeftAliaCoalgebra_zero : IsLeftAliaCoalgebra (0 : A →ₗ[R] A ⊗[R] A) := by
  simp [coalgebraOperator_def]

end Coalgebra

/-! ### 3. Tensor-dual pairings and coalgebra-algebra duality -/

section Duality

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The canonical pairing `pairTensor2 a b : (A ⊗[R] A) →ₗ[R] R` sending `x ⊗ₜ y` to
`a x * b y`, constructed via `TensorProduct.dualDistrib`. -/
@[expose] def pairTensor2 (a b : Module.Dual R A) : (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)

/-- Definitional unfolding of `PaperLib.LeftAlia.pairTensor2`. -/
theorem pairTensor2_def (a b : Module.Dual R A) :
    pairTensor2 a b = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) := rfl

@[simp, grind =] theorem pairTensor2_tmul (a b : Module.Dual R A) (x y : A) :
    pairTensor2 a b (x ⊗ₜ[R] y) = a x * b y := rfl

/-- Swapping tensor factors in `pairTensor2` swaps the dual functionals. -/
theorem pairTensor2_tensorSwap (a b : Module.Dual R A) (t : A ⊗[R] A) :
    pairTensor2 a b (tensorSwap R A t) = pairTensor2 b a t := by
  induction t with
  | tmul x y => simp [mul_comm]
  | add u v hu hv => simp [hu, hv]

/-- Pairing `f.rTensor A t` with `a, b` dualizes `f` onto the first functional `a`. -/
theorem pairTensor2_rTensor (f : A →ₗ[R] A) (a b : Module.Dual R A) (t : A ⊗[R] A) :
    pairTensor2 a b (f.rTensor A t) = pairTensor2 (f.dualMap a) b t := by
  induction t with
  | tmul x y => simp [LinearMap.dualMap_apply]
  | add u v hu hv => simp [hu, hv]

/-- Pairing `f.lTensor A t` with `a, b` dualizes `f` onto the second functional `b`. -/
theorem pairTensor2_lTensor (f : A →ₗ[R] A) (a b : Module.Dual R A) (t : A ⊗[R] A) :
    pairTensor2 a b (f.lTensor A t) = pairTensor2 a (f.dualMap b) t := by
  induction t with
  | tmul x y => simp [LinearMap.dualMap_apply]
  | add u v hu hv => simp [hu, hv]

/-- The canonical pairing `pairTensor3 a b c : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] R` sending
`(x ⊗ₜ y) ⊗ₜ z` to `a x * b y * c z`. -/
@[expose] def pairTensor3 (a b c : Module.Dual R A) : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R (A ⊗[R] A) A (pairTensor2 a b ⊗ₜ[R] c)

/-- Definitional unfolding of `PaperLib.LeftAlia.pairTensor3`. -/
theorem pairTensor3_def (a b c : Module.Dual R A) :
    pairTensor3 a b c = TensorProduct.dualDistrib R (A ⊗[R] A) A (pairTensor2 a b ⊗ₜ[R] c) := rfl

@[simp, grind =] theorem pairTensor3_tmul (a b c : Module.Dual R A) (x y z : A) :
    pairTensor3 a b c ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = a x * b y * c z := rfl

/-- Evaluation of `pairTensor3 a b c` on a pure tensor `t ⊗ₜ z` with `t : A ⊗[R] A`. -/
theorem pairTensor3_tmul_left (a b c : Module.Dual R A) (t : A ⊗[R] A) (z : A) :
    pairTensor3 a b c (t ⊗ₜ[R] z) = pairTensor2 a b t * c z := rfl

/-- Applying `τ ⊗ id` inside `pairTensor3` swaps the first two dual functionals. -/
theorem pairTensor3_rTensor_swap (a b c : Module.Dual R A) (t : (A ⊗[R] A) ⊗[R] A) :
    pairTensor3 a b c ((tensorSwap R A).rTensor A t) = pairTensor3 b a c t := by
  induction t with
  | tmul xy z =>
    simp [LinearMap.rTensor_tmul, pairTensor3_tmul_left, pairTensor2_tensorSwap]
  | add u v hu hv => simp [hu, hv]

/-- Applying `tensorCycle R A` inside `pairTensor3` cycles `(a, b, c)` to `(c, a, b)`. -/
theorem pairTensor3_tensorCycle (a b c : Module.Dual R A) (t : (A ⊗[R] A) ⊗[R] A) :
    pairTensor3 a b c (tensorCycle R A t) = pairTensor3 c a b t := by
  have h : pairTensor3 a b c ∘ₗ tensorCycle R A = pairTensor3 c a b :=
    TensorProduct.ext_threefold fun x y z ↦ by
      simp only [LinearMap.comp_apply, tensorCycle_tmul, pairTensor3_tmul]
      ring
  exact LinearMap.congr_fun h t

/-- Applying `tensorCycle R A` twice inside `pairTensor3` cycles `(a, b, c)` to `(b, c, a)`. -/
theorem pairTensor3_tensorCycle_sq (a b c : Module.Dual R A) (t : (A ⊗[R] A) ⊗[R] A) :
    pairTensor3 a b c ((tensorCycle R A ∘ₗ tensorCycle R A) t) = pairTensor3 b c a t := by
  rw [LinearMap.comp_apply, pairTensor3_tensorCycle, pairTensor3_tensorCycle]

/-- When `A` is finitely generated and free over `R`, the two-fold tensor pairings
`pairTensor2 a b` separate points of `A ⊗[R] A`. -/
theorem eq_zero_of_forall_pairTensor2_eq_zero [Module.Free R A] [Module.Finite R A]
    {t : A ⊗[R] A} (h : ∀ a b : Module.Dual R A, pairTensor2 a b t = 0) : t = 0 := by
  apply (Module.bijective_dual_eval R (A ⊗[R] A)).injective
  ext φ
  rw [map_zero, LinearMap.zero_apply, Module.Dual.eval_apply]
  let w := (TensorProduct.dualDistribEquiv R A A).symm φ
  have hφ : φ = TensorProduct.dualDistrib R A A w := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  rw [hφ]
  induction w with
  | tmul a b => exact h a b
  | add u v hu hv => simp [hu, hv]

/-- When `A` is finitely generated and free over `R`, the three-fold tensor pairings
`pairTensor3 a b c` separate points of `(A ⊗[R] A) ⊗[R] A`. -/
theorem eq_zero_of_forall_pairTensor3_eq_zero [Module.Free R A] [Module.Finite R A]
    {t : (A ⊗[R] A) ⊗[R] A} (h : ∀ a b c : Module.Dual R A, pairTensor3 a b c t = 0) : t = 0 := by
  apply (Module.bijective_dual_eval R ((A ⊗[R] A) ⊗[R] A)).injective
  ext Φ
  rw [map_zero, LinearMap.zero_apply, Module.Dual.eval_apply]
  let w := (TensorProduct.dualDistribEquiv R (A ⊗[R] A) A).symm Φ
  have hΦ : Φ = TensorProduct.dualDistrib R (A ⊗[R] A) A w := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  rw [hΦ]
  induction w with
  | tmul ψ c =>
    let u := (TensorProduct.dualDistribEquiv R A A).symm ψ
    have hψ : ψ = TensorProduct.dualDistrib R A A u := by
      rw [← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
    rw [hψ]
    induction u with
    | tmul a b => exact h a b c
    | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.add_tmul, hu₁, hu₂]
  | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]

/-- The linear dual bracket `Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A`
induced by an `R`-linear comultiplication `δ : A →ₗ[R] A ⊗[R] A`, characterized by
`dualBracket δ a b x = pairTensor2 a b (δ x)`. -/
@[expose] def dualBracket (δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  TensorProduct.curry (δ.dualMap ∘ₗ TensorProduct.dualDistrib R A A)

/-- Definitional unfolding of `PaperLib.LeftAlia.dualBracket`. -/
theorem dualBracket_def (δ : A →ₗ[R] A ⊗[R] A) :
    dualBracket δ =
      TensorProduct.curry (δ.dualMap ∘ₗ TensorProduct.dualDistrib R A A) := rfl

@[simp, grind =] theorem dualBracket_apply (δ : A →ₗ[R] A ⊗[R] A) (a b : Module.Dual R A)
    (x : A) : dualBracket δ a b x = pairTensor2 a b (δ x) := rfl

/-- The linear dual comultiplication `A →ₗ[R] A ⊗[R] A` of an `R`-bilinear bracket `μDual` on
`Module.Dual R A`, defined when `A` is finitely generated and free over `R`. -/
@[expose] noncomputable def dualComul [Module.Free R A] [Module.Finite R A]
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    A →ₗ[R] A ⊗[R] A :=
  (Module.evalEquiv R (A ⊗[R] A)).symm.toLinearMap ∘ₗ
    ((TensorProduct.dualDistribEquiv R A A).symm.toLinearMap).dualMap ∘ₗ
    (TensorProduct.lift μDual).flip

/-- Definitional unfolding of `PaperLib.LeftAlia.dualComul`. -/
theorem dualComul_def [Module.Free R A] [Module.Finite R A]
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    dualComul μDual =
      (Module.evalEquiv R (A ⊗[R] A)).symm.toLinearMap ∘ₗ
        ((TensorProduct.dualDistribEquiv R A A).symm.toLinearMap).dualMap ∘ₗ
        (TensorProduct.lift μDual).flip := rfl

@[simp, grind =] theorem pairTensor2_dualComul [Module.Free R A] [Module.Finite R A]
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (a b : Module.Dual R A) (x : A) :
    pairTensor2 a b (dualComul μDual x) = μDual a b x := by
  rw [pairTensor2_def, dualComul_def]
  simp only [LinearMap.comp_apply]
  rw [LinearEquiv.coe_toLinearMap, Module.apply_evalEquiv_symm_apply, LinearMap.dualMap_apply,
    LinearEquiv.coe_toLinearMap, ← TensorProduct.toLinearMap_dualDistribEquiv,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.flip_apply,
    TensorProduct.lift.tmul]

/-- Taking the linear dual bracket of `dualComul μDual` recovers `μDual`. -/
@[simp] theorem dualBracket_dualComul [Module.Free R A] [Module.Finite R A]
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    dualBracket (dualComul μDual) = μDual := by
  ext a b x
  simp

/-- Taking `dualComul` of `dualBracket δ` recovers `δ`. -/
@[simp] theorem dualComul_dualBracket [Module.Free R A] [Module.Finite R A]
    (δ : A →ₗ[R] A ⊗[R] A) :
    dualComul (dualBracket δ) = δ := by
  ext x
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_pairTensor2_eq_zero
  intro a b
  simp

/-- Helper: pairing `(δ.rTensor A) t` with `pairTensor3 a b c` contracts `a, b` via `dualBracket δ`.
-/
private lemma pairTensor3_rTensor_comul (δ : A →ₗ[R] A ⊗[R] A) (a b c : Module.Dual R A)
    (t : A ⊗[R] A) :
    pairTensor3 a b c (δ.rTensor A t) = pairTensor2 (dualBracket δ a b) c t := by
  induction t with
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, pairTensor3_tmul_left, pairTensor2_tmul, dualBracket_apply]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- Fundamental duality identity: pairing `pairTensor3 a b c` with `coalgebraOperator δ x` yields
the negative symmetric Jacobiator `-(symJacobi (dualBracket δ) a b c x)`. -/
theorem pairTensor3_coalgebraOperator (δ : A →ₗ[R] A ⊗[R] A)
    (a b c : Module.Dual R A) (x : A) :
    pairTensor3 a b c (coalgebraOperator δ x) = -(symJacobi (dualBracket δ) a b c x) := by
  let d : (A ⊗[R] A) ⊗[R] A :=
    (((tensorSwap R A).rTensor A - LinearMap.id) ∘ₗ δ.rTensor A ∘ₗ δ) x
  have hd : coalgebraOperator δ x =
      d + tensorCycle R A d + (tensorCycle R A ∘ₗ tensorCycle R A) d := rfl
  have hdiff : ∀ p q r : Module.Dual R A,
      pairTensor3 p q r d = -(dualBracket δ (dualBracket δ p q - dualBracket δ q p) r x) := by
    intro p q r
    simp only [d, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      pairTensor3_rTensor_swap, pairTensor3_rTensor_comul, ← dualBracket_apply, map_sub,
      LinearMap.sub_apply]
    abel
  rw [hd]
  simp only [map_add, pairTensor3_tensorCycle, pairTensor3_tensorCycle_sq, hdiff, symJacobi_apply,
    LinearMap.add_apply]
  abel

/-- If `(A, δ)` is a left-Alia coalgebra over `R`, then `(Module.Dual R A, dualBracket δ)` is a
left-Alia algebra over `R`. -/
theorem IsLeftAliaCoalgebra.isLeftAlia_dualBracket {δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLeftAliaCoalgebra δ) : IsLeftAlia (dualBracket δ) := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  intro a b c
  ext x
  have hco := LinearMap.congr_fun ((isLeftAliaCoalgebra_iff δ).mp h) x
  have hp := pairTensor3_coalgebraOperator δ a b c x
  rw [hco, LinearMap.zero_apply, map_zero] at hp
  rw [LinearMap.zero_apply]
  exact neg_eq_zero.mp hp.symm

/-- When `A` is finitely generated and free over `R`, `(A, δ)` is a left-Alia coalgebra if and
only if `(Module.Dual R A, dualBracket δ)` is a left-Alia algebra. -/
theorem isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket [Module.Free R A] [Module.Finite R A]
    (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaCoalgebra δ ↔ IsLeftAlia (dualBracket δ) := by
  refine ⟨IsLeftAliaCoalgebra.isLeftAlia_dualBracket, fun h ↦ ?_⟩
  rw [isLeftAliaCoalgebra_iff]
  ext x
  apply eq_zero_of_forall_pairTensor3_eq_zero
  intro a b c
  rw [pairTensor3_coalgebraOperator, (isLeftAlia_iff_symJacobi_eq_zero _).mp h a b c,
    LinearMap.zero_apply, neg_zero]

/-- When `A` is finitely generated and free over `R`, `dualComul μDual` defines a left-Alia
coalgebra on `A` if and only if `μDual` defines a left-Alia algebra on `Module.Dual R A`. -/
theorem isLeftAliaCoalgebra_dualComul_iff [Module.Free R A] [Module.Finite R A]
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    IsLeftAliaCoalgebra (dualComul μDual) ↔ IsLeftAlia μDual := by
  rw [isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket, dualBracket_dualComul]

end Duality

/-! ### 4. Left-Alia bialgebras -/

section Bialgebra

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The bialgebra compatibility expression
`(τ - id) (δ ([x, y] - [y, x]) + (R(x) ⊗ id) δ(y) - (R(y) ⊗ id) δ(x))`
for an `R`-bilinear bracket `μ` and an `R`-linear comultiplication `δ` on `A`. -/
@[expose] def bialgebraCompatExpr (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) (x y : A) :
    A ⊗[R] A :=
  (tensorSwap R A - (LinearMap.id : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A)))
    (δ (μ x y - μ y x) + (rightMul μ x).rTensor A (δ y) - (rightMul μ y).rTensor A (δ x))

/-- Definitional unfolding of `PaperLib.LeftAlia.bialgebraCompatExpr`. -/
theorem bialgebraCompatExpr_def (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) (x y : A) :
    bialgebraCompatExpr μ δ x y =
      (tensorSwap R A - (LinearMap.id : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A)))
        (δ (μ x y - μ y x) + (rightMul μ x).rTensor A (δ y) -
          (rightMul μ y).rTensor A (δ x)) := rfl

/-- Compatibility condition between a left-Alia bracket `μ` and a comultiplication `δ` on `A`. -/
@[expose] def IsBialgebraCompat (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A, bialgebraCompatExpr μ δ x y = 0

/-- Definitional unfolding of `PaperLib.LeftAlia.IsBialgebraCompat`. -/
theorem isBialgebraCompat_def (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat μ δ ↔ ∀ x y : A, bialgebraCompatExpr μ δ x y = 0 := Iff.rfl

@[grind =] theorem isBialgebraCompat_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat μ δ ↔ ∀ x y : A, bialgebraCompatExpr μ δ x y = 0 := Iff.rfl

/-- The zero comultiplication is compatible with any `R`-bilinear operation `μ`. -/
theorem isBialgebraCompat_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    IsBialgebraCompat μ (0 : A →ₗ[R] A ⊗[R] A) := by
  intro x y
  simp [bialgebraCompatExpr_def]

/-- A *left-Alia bialgebra* over `R` is a triple `(A, μ, δ)` such that `(A, μ)` is a left-Alia
algebra, `(A, δ)` is a left-Alia coalgebra, and `(μ, δ)` satisfies `IsBialgebraCompat μ δ`. -/
@[expose] def IsLeftAliaBialgebra (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsLeftAlia μ ∧ IsLeftAliaCoalgebra δ ∧ IsBialgebraCompat μ δ

/-- Definitional unfolding of `PaperLib.LeftAlia.IsLeftAliaBialgebra`. -/
theorem isLeftAliaBialgebra_def (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaBialgebra μ δ ↔
      IsLeftAlia μ ∧ IsLeftAliaCoalgebra δ ∧ IsBialgebraCompat μ δ := Iff.rfl

@[grind =] theorem isLeftAliaBialgebra_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaBialgebra μ δ ↔
      IsLeftAlia μ ∧ IsLeftAliaCoalgebra δ ∧ IsBialgebraCompat μ δ := Iff.rfl

/-- Extract the left-Alia algebra condition from `IsLeftAliaBialgebra`. -/
theorem IsLeftAliaBialgebra.isLeftAlia {μ : A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLeftAliaBialgebra μ δ) : IsLeftAlia μ := h.1

/-- Extract the left-Alia coalgebra condition from `IsLeftAliaBialgebra`. -/
theorem IsLeftAliaBialgebra.isLeftAliaCoalgebra {μ : A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLeftAliaBialgebra μ δ) : IsLeftAliaCoalgebra δ := h.2.1

/-- Extract the compatibility condition from `IsLeftAliaBialgebra`. -/
theorem IsLeftAliaBialgebra.isBialgebraCompat {μ : A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A}
    (h : IsLeftAliaBialgebra μ δ) : IsBialgebraCompat μ δ := h.2.2

/-- Every left-Alia algebra `(A, μ)` forms a left-Alia bialgebra with the zero comultiplication. -/
theorem IsLeftAlia.isLeftAliaBialgebra_zero {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsLeftAliaBialgebra μ (0 : A →ₗ[R] A ⊗[R] A) :=
  ⟨hμ, isLeftAliaCoalgebra_zero, isBialgebraCompat_zero μ⟩

/-- Pairing `pairTensor2 a b` against `bialgebraCompatExpr μ δ x y`. -/
theorem pairTensor2_bialgebraCompatExpr (μ : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (a b : Module.Dual R A) (x y : A) :
    pairTensor2 a b (bialgebraCompatExpr μ δ x y) =
      dualBracket δ b a (μ x y - μ y x) - dualBracket δ a b (μ x y - μ y x) +
        pairTensor2 ((rightMul μ x).dualMap b) a (δ y) -
        pairTensor2 ((rightMul μ x).dualMap a) b (δ y) -
        pairTensor2 ((rightMul μ y).dualMap b) a (δ x) +
        pairTensor2 ((rightMul μ y).dualMap a) b (δ x) := by
  simp only [bialgebraCompatExpr_def, LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_add,
    pairTensor2_tensorSwap, pairTensor2_rTensor, dualBracket_apply]
  abel

end Bialgebra

/-! ### 5. Positive and negative witnesses over `ℚ` -/

section Witnesses

private def e₀Rat : Fin 3 → ℚ := Pi.single (0 : Fin 3) (1 : ℚ)

private def e₁Rat : Fin 3 → ℚ := Pi.single (1 : Fin 3) (1 : ℚ)

private def e₂Rat : Fin 3 → ℚ := Pi.single (2 : Fin 3) (1 : ℚ)

/-- Nonzero left-Alia comultiplication on `Fin 3 → ℚ` sending `e₀ ↦ e₀ ⊗ₜ e₀` and
`e₁, e₂ ↦ 0`. -/
@[expose] def witnessComulRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  (LinearMap.proj (0 : Fin 3)).smulRight
    (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ))

/-- Definitional unfolding of `PaperLib.LeftAlia.witnessComulRat`. -/
theorem witnessComulRat_def :
    witnessComulRat =
      (LinearMap.proj (0 : Fin 3)).smulRight
        (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ)) := rfl

@[simp, grind =] theorem witnessComulRat_apply (x : Fin 3 → ℚ) :
    witnessComulRat x =
      x 0 • (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ)) := rfl

/-- `witnessComulRat` is nonzero. -/
theorem witnessComulRat_ne_zero : witnessComulRat ≠ 0 := by
  intro h
  have hp := congr_arg
    (pairTensor2 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3)))
    (LinearMap.congr_fun h e₀Rat)
  simp [e₀Rat] at hp

/-- `witnessComulRat` defines a left-Alia coalgebra on `Fin 3 → ℚ`. -/
theorem isLeftAliaCoalgebra_witnessComulRat : IsLeftAliaCoalgebra witnessComulRat := by
  have hr :
      ((tensorSwap ℚ (Fin 3 → ℚ)).rTensor (Fin 3 → ℚ) - LinearMap.id) ∘ₗ
          witnessComulRat.rTensor (Fin 3 → ℚ) ∘ₗ witnessComulRat = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp [LinearMap.rTensor_tmul]
  rw [isLeftAliaCoalgebra_iff, coalgebraOperator_def, hr, LinearMap.comp_zero]

/-- `(witnessBracketRat, witnessComulRat)` satisfies the left-Alia bialgebra compatibility
condition on `Fin 3 → ℚ`. -/
theorem isBialgebraCompat_witnessRat :
    IsBialgebraCompat witnessBracketRat witnessComulRat := by
  intro x y
  have hinner :
      witnessComulRat (witnessBracketRat x y - witnessBracketRat y x) +
          (rightMul witnessBracketRat x).rTensor (Fin 3 → ℚ) (witnessComulRat y) -
          (rightMul witnessBracketRat y).rTensor (Fin 3 → ℚ) (witnessComulRat x) = 0 := by
    have hcoeff :
        (witnessBracketRat x y 0 - witnessBracketRat y x 0) • e₀Rat +
            (y 0 • witnessBracketRat e₀Rat x - x 0 • witnessBracketRat e₀Rat y) = 0 := by
      ext k
      fin_cases k <;>
        simp [e₀Rat, witnessBracketRat_apply_zero, witnessBracketRat_apply_one,
          witnessBracketRat_apply_two] <;>
        ring
    calc
      witnessComulRat (witnessBracketRat x y - witnessBracketRat y x) +
            (rightMul witnessBracketRat x).rTensor (Fin 3 → ℚ) (witnessComulRat y) -
            (rightMul witnessBracketRat y).rTensor (Fin 3 → ℚ) (witnessComulRat x)
          = ((witnessBracketRat x y 0 - witnessBracketRat y x 0) • e₀Rat +
              (y 0 • witnessBracketRat e₀Rat x - x 0 • witnessBracketRat e₀Rat y)) ⊗ₜ[ℚ]
              e₀Rat := by
            simp [e₀Rat, LinearMap.rTensor_tmul, TensorProduct.smul_tmul,
              TensorProduct.add_tmul, TensorProduct.sub_tmul]
            abel
      _ = 0 := by rw [hcoeff, TensorProduct.zero_tmul]
  rw [bialgebraCompatExpr_def, hinner, map_zero]

/-- `(Fin 3 → ℚ, witnessBracketRat, witnessComulRat)` is a nontrivial 3-dimensional left-Alia
bialgebra over `ℚ`. -/
theorem isLeftAliaBialgebra_witnessRat :
    IsLeftAliaBialgebra witnessBracketRat witnessComulRat :=
  ⟨isLeftAlia_witnessBracketRat, isLeftAliaCoalgebra_witnessComulRat,
    isBialgebraCompat_witnessRat⟩

/-- A concrete 3-dimensional comultiplication on `Fin 3 → ℚ`, dual to `nonLeftAliaBracketRat`,
sending `e₀ ↦ e₀ ⊗ₜ e₁`, `e₁ ↦ e₀ ⊗ₜ e₂`, and `e₂ ↦ 0`. -/
@[expose] def nonLeftAliaComulRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  (LinearMap.proj (0 : Fin 3)).smulRight
    (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ)) +
  (LinearMap.proj (1 : Fin 3)).smulRight
    (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (2 : Fin 3) (1 : ℚ))

/-- Definitional unfolding of `PaperLib.LeftAlia.nonLeftAliaComulRat`. -/
theorem nonLeftAliaComulRat_def :
    nonLeftAliaComulRat =
      (LinearMap.proj (0 : Fin 3)).smulRight
        (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ)) +
      (LinearMap.proj (1 : Fin 3)).smulRight
        (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (2 : Fin 3) (1 : ℚ)) := rfl

@[simp, grind =] theorem nonLeftAliaComulRat_apply (x : Fin 3 → ℚ) :
    nonLeftAliaComulRat x =
      x 0 • (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ)) +
        x 1 • (Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (2 : Fin 3) (1 : ℚ)) := rfl

/-- `nonLeftAliaComulRat` fails `IsLeftAliaCoalgebra`. -/
theorem not_isLeftAliaCoalgebra_nonLeftAliaComulRat :
    ¬ IsLeftAliaCoalgebra nonLeftAliaComulRat := by
  intro h
  have hp := congr_arg
    (pairTensor3 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3))
      (LinearMap.proj (2 : Fin 3)))
    (LinearMap.congr_fun ((isLeftAliaCoalgebra_iff _).mp h) e₁Rat)
  simp only [coalgebraOperator_def, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.sub_apply, map_add, map_sub, pairTensor3_tensorCycle, pairTensor3_rTensor_swap,
    LinearMap.zero_apply, map_zero] at hp
  simp [e₁Rat, LinearMap.rTensor_tmul] at hp

/-- The dual bracket of `nonLeftAliaComulRat` fails `IsLeftAlia`. -/
theorem not_isLeftAlia_dualBracket_nonLeftAliaComulRat :
    ¬ IsLeftAlia (dualBracket nonLeftAliaComulRat) := by
  rw [← isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket]
  exact not_isLeftAliaCoalgebra_nonLeftAliaComulRat

/-- A concrete comultiplication on `Fin 3 → ℚ` sending `e₁ ↦ e₁ ⊗ₜ e₁` and `e₀, e₂ ↦ 0`,
which forms a left-Alia coalgebra but is incompatible with `witnessBracketRat`. -/
@[expose] def incompatComulRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  (LinearMap.proj (1 : Fin 3)).smulRight
    (Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ))

/-- Definitional unfolding of `PaperLib.LeftAlia.incompatComulRat`. -/
theorem incompatComulRat_def :
    incompatComulRat =
      (LinearMap.proj (1 : Fin 3)).smulRight
        (Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ)) := rfl

@[simp, grind =] theorem incompatComulRat_apply (x : Fin 3 → ℚ) :
    incompatComulRat x =
      x 1 • (Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ)) := rfl

/-- `incompatComulRat` defines a left-Alia coalgebra on `Fin 3 → ℚ`. -/
theorem isLeftAliaCoalgebra_incompatComulRat : IsLeftAliaCoalgebra incompatComulRat := by
  have hr :
      ((tensorSwap ℚ (Fin 3 → ℚ)).rTensor (Fin 3 → ℚ) - LinearMap.id) ∘ₗ
          incompatComulRat.rTensor (Fin 3 → ℚ) ∘ₗ incompatComulRat = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp [LinearMap.rTensor_tmul]
  rw [isLeftAliaCoalgebra_iff, coalgebraOperator_def, hr, LinearMap.comp_zero]

/-- `(witnessBracketRat, incompatComulRat)` fails `IsBialgebraCompat`, witnessing that the bialgebra
compatibility condition is independent of `IsLeftAlia` and `IsLeftAliaCoalgebra`. -/
theorem not_isBialgebraCompat_incompatRat :
    ¬ IsBialgebraCompat witnessBracketRat incompatComulRat := by
  intro h
  have hp := congr_arg
    (pairTensor2 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3)))
    (h e₁Rat e₂Rat)
  have hcomm : witnessBracketRat e₁Rat e₂Rat = witnessBracketRat e₂Rat e₁Rat := by
    ext k
    fin_cases k <;>
      simp [e₁Rat, e₂Rat, witnessBracketRat_apply_zero, witnessBracketRat_apply_one,
        witnessBracketRat_apply_two]
  have he₂ : incompatComulRat e₂Rat = 0 := by simp [e₂Rat]
  have he₁ : incompatComulRat e₁Rat = e₁Rat ⊗ₜ[ℚ] e₁Rat := by simp [e₁Rat]
  rw [bialgebraCompatExpr_def, hcomm, sub_self, map_zero, zero_add, he₂, map_zero, zero_sub,
    map_neg, he₁, LinearMap.rTensor_tmul, rightMul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_neg, map_sub, pairTensor2_tensorSwap, pairTensor2_tmul, pairTensor2_tmul] at hp
  norm_num [e₁Rat, e₂Rat, witnessBracketRat_apply_zero, witnessBracketRat_apply_one] at hp

/-- `(Fin 3 → ℚ, witnessBracketRat, incompatComulRat)` fails `IsLeftAliaBialgebra` despite
satisfying both `IsLeftAlia witnessBracketRat` and `IsLeftAliaCoalgebra incompatComulRat`. -/
theorem not_isLeftAliaBialgebra_incompatRat :
    ¬ IsLeftAliaBialgebra witnessBracketRat incompatComulRat :=
  fun h ↦ not_isBialgebraCompat_incompatRat h.isBialgebraCompat

end Witnesses

end PaperLib.LeftAlia
