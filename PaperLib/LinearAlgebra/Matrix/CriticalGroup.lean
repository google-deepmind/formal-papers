module

public import TauCeti.Algebra.Module.Torsion.Basic
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Pi
public import TauCeti.LinearAlgebra.Quotient.Prod

import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal

/-!
# Integral Cokernels, Critical Groups, and Unimodular Reductions

This module builds on the canonical `Matrix.intCokernel`, `Matrix.intCriticalGroup`,
`Matrix.finite_intCriticalGroup`, and nonsingular cardinality theorems from
`PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup` to develop `ℤ`-linear equivalence
(`≃ₗ[ℤ]`) machinery for integral cokernels and critical groups of square integer matrices:
`Submodule.torsion` transport and product equivalences, unimodular equivalence
(`Matrix.IntegrallyEquivalent`), diagonal and Smith normal form decompositions, leaf-extension and
general (not necessarily symmetric) unit-weight vertex shear reductions, wedge-sum block-diagonal
decompositions, and explicit `2 × 2` and `3 × 3` generalized Laplacian critical groups.

## Main declarations

* `LinearEquiv.mapTorsion`, `Submodule.torsionPiEquiv`,
  `Submodule.torsion_eq_top_of_finite_int`, `Submodule.torsionIntEquivSelfOfFinite`: transport,
  finite Pi equivalences, and finite-`ℤ`-module triviality for `Submodule.torsion` (reusing
  `LinearEquiv.map_torsion` and `TauCeti.Submodule.torsionProdEquiv` from
  `TauCeti.Algebra.Module.Torsion.Basic` and `Submodule.quotientProdEquiv` from
  `TauCeti.LinearAlgebra.Quotient.Prod`).
* `Matrix.IntegrallyEquivalent`, `Matrix.integrallyEquivalent_def`,
  `Matrix.integrallyEquivalent_iff`, `Matrix.equivalence_integrallyEquivalent`,
  `Matrix.linearEquivOfIsUnitDet`: unimodular equivalence relation and unit-determinant linear
  automorphisms.
* `Matrix.intCokerEquivOfIsUnitDet`, `Matrix.intCriticalGroupEquivOfIsUnitDet`,
  `Matrix.intCokerSubmatrixEquiv`, `Matrix.intCriticalGroupSubmatrixEquiv`,
  `Matrix.intCriticalGroupLinearEquivIntCokernel`: `ℤ`-linear unimodular and reindexing invariance
  and nonsingular identification with `Matrix.intCokernel`.
* `Matrix.intCokerDiagonalEquiv`, `Matrix.intCriticalGroupDiagonalEquiv`,
  `Matrix.intCriticalGroupDiagonalAddEquivZMod`, `Matrix.card_intCriticalGroup_diagonal`,
  `Matrix.exists_intCriticalGroup_addEquiv_pi_zmod`,
  `Matrix.exists_snf_intCriticalGroup_addEquiv_pi_zmod`: diagonal and Smith normal form
  decompositions of `Matrix.intCriticalGroup`.
* `Matrix.intCokerFromBlocksEquiv`, `Matrix.intCriticalGroupFromBlocksEquiv`,
  `Matrix.intCokerFromBlocksOneEquiv`, `Matrix.intCriticalGroupFromBlocksOneEquiv`,
  `Matrix.leafExt`, `Matrix.leafElimLeft`, `Matrix.leafElimRight`,
  `Matrix.leafElimLeft_mul_leafExt_mul_leafElimRight`, `Matrix.intCokerLeafExtEquiv`,
  `Matrix.intCriticalGroupLeafExtEquiv`: block-one and leaf-extension unimodular reductions.
* `Matrix.reducedAt`, `Matrix.shearAt`, `Matrix.dualShearAt`, `Matrix.det_shearAt`,
  `Matrix.det_dualShearAt`, `Matrix.dualShearAt_mul_mul_shearAt`,
  `Matrix.intCokerEquivProdReducedAt`, `Matrix.intCriticalGroupEquivReducedAt`,
  `Matrix.intCokerBlockDiagonal'Equiv`, `Matrix.intCriticalGroupBlockDiagonal'Equiv`,
  `Matrix.intCriticalGroupWedgeEquiv`: unit-weight vertex shear reduction and wedge-sum
  block-diagonal decomposition.
* `Matrix.twoByTwoLaplacian`, `Matrix.twoByTwoSmithLeft`, `Matrix.twoByTwoSmithRight`,
  `Matrix.twoByTwoSmithLeft_mul_twoByTwoLaplacian_mul_twoByTwoSmithRight`,
  `Matrix.intCriticalGroupTwoByTwoLaplacianAddEquivZMod`,
  `Matrix.card_intCriticalGroup_twoByTwoLaplacian`,
  `Matrix.subsingleton_intCriticalGroup_twoByTwoLaplacian_of_mul_eq_one`,
  `Matrix.c3Laplacian`, `Matrix.intCriticalGroupC3LaplacianAddEquivZMod`: explicit `2 × 2` and
  `C₃` generalized Laplacian critical groups.
* `Matrix.integrallyEquivalent_twoByTwoLaplacian_two_two`,
  `Matrix.card_intCriticalGroup_twoByTwoLaplacian_two_two`,
  `Matrix.not_integrallyEquivalent_diagonal_two_three`,
  `Matrix.subsingleton_intCriticalGroup_twoByTwoLaplacian_one_one`: non-vacuity and sharpness
  witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.
-/

public section

open scoped nonZeroDivisors Matrix

/-! ### Section 1: Torsion submodule transport and product equivalences -/

namespace LinearEquiv

section Torsion

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- Transport of `Submodule.torsion R M` along a linear equivalence `e : M ≃ₗ[R] N`. -/
def mapTorsion (e : M ≃ₗ[R] N) : Submodule.torsion R M ≃ₗ[R] Submodule.torsion R N where
  toFun x := ⟨e x.val, (e : M →ₗ[R] N).le_comap_torsion x.property⟩
  invFun y := ⟨e.symm y.val, (e.symm : N →ₗ[R] M).le_comap_torsion y.property⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

@[simp]
theorem mapTorsion_apply (e : M ≃ₗ[R] N) (x : Submodule.torsion R M) :
    (e.mapTorsion x : N) = e x.val := by
  rfl

@[simp]
theorem mapTorsion_symm_apply (e : M ≃ₗ[R] N) (y : Submodule.torsion R N) :
    (e.mapTorsion.symm y : M) = e.symm y.val := by
  rfl

@[simp]
theorem mapTorsion_refl :
    (LinearEquiv.refl R M).mapTorsion = LinearEquiv.refl R (Submodule.torsion R M) := by
  ext x; rfl

@[simp]
theorem mapTorsion_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (e₁.trans e₂).mapTorsion = e₁.mapTorsion.trans e₂.mapTorsion := by
  ext x; rfl

@[simp]
theorem mapTorsion_symm (e : M ≃ₗ[R] N) : e.symm.mapTorsion = e.mapTorsion.symm := by
  ext y; rfl

end Torsion

end LinearEquiv

namespace Submodule

section TorsionPi

variable {R : Type*} [CommSemiring R]

/-- The torsion submodule of a finite product of modules is canonically isomorphic to the product
of their torsion submodules. -/
def torsionPiEquiv {ι : Type*} [Fintype ι] {Ms : ι → Type*}
    [∀ i, AddCommMonoid (Ms i)] [∀ i, Module R (Ms i)] :
    Submodule.torsion R (∀ i, Ms i) ≃ₗ[R] ∀ i, Submodule.torsion R (Ms i) where
  toFun f i := ⟨f.val i, by rcases f.property with ⟨a, ha⟩; exact ⟨a, congrFun ha i⟩⟩
  invFun g := ⟨fun i ↦ (g i).val, by
    classical
    choose a ha using fun i ↦ (g i).property
    refine ⟨∏ j : ι, a j, funext fun i ↦ ?_⟩
    have hprod : (∏ j : ι, a j) = (∏ j ∈ Finset.univ.erase i, a j) * a i := by
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hai : (a i : R) • (g i).val = 0 := ha i
    change ((∏ j : ι, a j : R⁰) : R) • (g i).val = 0
    rw [hprod, Submonoid.coe_mul, mul_smul, hai, smul_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem torsionPiEquiv_apply {ι : Type*} [Fintype ι] {Ms : ι → Type*}
    [∀ i, AddCommMonoid (Ms i)] [∀ i, Module R (Ms i)]
    (f : Submodule.torsion R (∀ i, Ms i)) (i : ι) :
    (torsionPiEquiv f i : Ms i) = f.val i := by
  rfl

@[simp]
theorem torsionPiEquiv_symm_apply {ι : Type*} [Fintype ι] {Ms : ι → Type*}
    [∀ i, AddCommMonoid (Ms i)] [∀ i, Module R (Ms i)]
    (g : ∀ i, Submodule.torsion R (Ms i)) (i : ι) :
    (torsionPiEquiv.symm g : ∀ j, Ms j) i = (g i).val := by
  rfl

end TorsionPi

section TorsionFiniteInt

variable {M : Type*} [AddCommGroup M]

/-- Every finite `ℤ`-module coincides with its torsion submodule. -/
theorem torsion_eq_top_of_finite_int [Finite M] : Submodule.torsion ℤ M = ⊤ := by
  ext x
  simp only [Submodule.mem_torsion_iff, Submodule.mem_top, iff_true]
  have hpos : 0 < Nat.card M := Nat.card_pos
  have hne : ((Nat.card M : ℕ) : ℤ) ≠ 0 := by positivity
  refine ⟨⟨(Nat.card M : ℤ), mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
  change (Nat.card M : ℤ) • x = 0
  rw [natCast_zsmul]
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero (x := x)

/-- Every finite `ℤ`-module is canonically linearly equivalent to its own torsion submodule. -/
def torsionIntEquivSelfOfFinite [Finite M] : Submodule.torsion ℤ M ≃ₗ[ℤ] M where
  toFun x := x.val
  invFun x := ⟨x, by rw [torsion_eq_top_of_finite_int]; trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem torsionIntEquivSelfOfFinite_apply [Finite M] (x : Submodule.torsion ℤ M) :
    torsionIntEquivSelfOfFinite x = x.val := by
  rfl

@[simp]
theorem torsionIntEquivSelfOfFinite_symm_apply [Finite M] (x : M) :
    (torsionIntEquivSelfOfFinite.symm x : M) = x := by
  rfl

end TorsionFiniteInt

end Submodule

/-! ### Section 2: Integral cokernel, critical group, and unimodular equivalence -/

namespace Matrix

section BasicDefs

variable {ι : Type*} [Fintype ι]

/-- Two square integer matrices `A` and `B` are integrally (unimodularly) equivalent if there
exist integer matrices `U` and `V` of unit determinant such that `U * A * V = B`. -/
def IntegrallyEquivalent [DecidableEq ι] (A B : Matrix ι ι ℤ) : Prop :=
  ∃ (U V : Matrix ι ι ℤ), IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B

/-- Definitional equation for `Matrix.IntegrallyEquivalent`. -/
theorem integrallyEquivalent_def [DecidableEq ι] (A B : Matrix ι ι ℤ) :
    IntegrallyEquivalent A B ↔
      ∃ (U V : Matrix ι ι ℤ), IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B :=
  Iff.rfl

@[simp, grind =]
theorem integrallyEquivalent_iff [DecidableEq ι] (A B : Matrix ι ι ℤ) :
    IntegrallyEquivalent A B ↔
      ∃ (U V : Matrix ι ι ℤ), IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B :=
  Iff.rfl

/-- Every square integer matrix is integrally equivalent to itself. -/
theorem IntegrallyEquivalent.refl [DecidableEq ι] (A : Matrix ι ι ℤ) :
    IntegrallyEquivalent A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Integral equivalence of square integer matrices is symmetric. -/
theorem IntegrallyEquivalent.symm [DecidableEq ι] {A B : Matrix ι ι ℤ}
    (h : IntegrallyEquivalent A B) : IntegrallyEquivalent B A := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  refine ⟨U⁻¹, V⁻¹, isUnit_det_of_right_inverse (nonsing_inv_mul U hU),
    isUnit_det_of_right_inverse (nonsing_inv_mul V hV), ?_⟩
  calc U⁻¹ * (U * A * V) * V⁻¹
      = (U⁻¹ * U) * A * (V * V⁻¹) := by simp [Matrix.mul_assoc]
    _ = A := by rw [nonsing_inv_mul U hU, mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]

/-- Integral equivalence of square integer matrices is transitive. -/
theorem IntegrallyEquivalent.trans [DecidableEq ι] {A B C : Matrix ι ι ℤ}
    (h₁ : IntegrallyEquivalent A B) (h₂ : IntegrallyEquivalent B C) :
    IntegrallyEquivalent A C := by
  rcases h₁ with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
  rcases h₂ with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
  refine ⟨U₂ * U₁, V₁ * V₂, ?_, ?_, by simp [Matrix.mul_assoc]⟩
  · rw [det_mul]; exact hU₂.mul hU₁
  · rw [det_mul]; exact hV₁.mul hV₂

/-- Integral equivalence is an equivalence relation on `Matrix ι ι ℤ`. -/
theorem equivalence_integrallyEquivalent [DecidableEq ι] :
    Equivalence (IntegrallyEquivalent (ι := ι)) :=
  ⟨IntegrallyEquivalent.refl, IntegrallyEquivalent.symm, IntegrallyEquivalent.trans⟩

/-- Integrally equivalent square integer matrices have equal determinant magnitudes. -/
theorem IntegrallyEquivalent.abs_det_eq [DecidableEq ι] {A B : Matrix ι ι ℤ}
    (h : IntegrallyEquivalent A B) : |A.det| = |B.det| := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  rw [det_mul, det_mul, abs_mul, abs_mul]
  have hUabs : |U.det| = 1 := by rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]
  have hVabs : |V.det| = 1 := by rcases Int.isUnit_iff.mp hV with h1 | h1 <;> simp [h1]
  rw [hUabs, hVabs, one_mul, mul_one]

/-- The linear automorphism of `ι → R` induced by a square matrix `U` of unit determinant over a
commutative ring `R`. -/
noncomputable def linearEquivOfIsUnitDet {R : Type*} [CommRing R] [DecidableEq ι]
    {U : Matrix ι ι R} (hU : IsUnit U.det) : (ι → R) ≃ₗ[R] (ι → R) where
  toLinearMap := U.mulVecLin
  invFun := U⁻¹.mulVecLin
  left_inv x := by simp [Matrix.mulVec_mulVec, nonsing_inv_mul U hU]
  right_inv x := by simp [Matrix.mulVec_mulVec, mul_nonsing_inv U hU]

@[simp]
theorem linearEquivOfIsUnitDet_apply {R : Type*} [CommRing R] [DecidableEq ι]
    {U : Matrix ι ι R} (hU : IsUnit U.det) (x : ι → R) :
    linearEquivOfIsUnitDet hU x = U *ᵥ x := by
  rfl

@[simp]
theorem linearEquivOfIsUnitDet_symm_apply {R : Type*} [CommRing R] [DecidableEq ι]
    {U : Matrix ι ι R} (hU : IsUnit U.det) (x : ι → R) :
    (linearEquivOfIsUnitDet hU).symm x = U⁻¹ *ᵥ x := by
  rfl

/-- Linear equivalence of integral cokernels induced by an equality of matrices. -/
def intCokerEquivOfEq {A B : Matrix ι ι ℤ} (h : A = B) : A.intCokernel ≃ₗ[ℤ] B.intCokernel :=
  Submodule.quotEquivOfEq _ _ (congrArg (fun M : Matrix ι ι ℤ ↦ LinearMap.range M.mulVecLin) h)

/-- Linear equivalence of critical groups induced by an equality of matrices. -/
def intCriticalGroupEquivOfEq {A B : Matrix ι ι ℤ} (h : A = B) :
    A.intCriticalGroup ≃ₗ[ℤ] B.intCriticalGroup :=
  (intCokerEquivOfEq h).mapTorsion

/-- Two-sided unimodular multiplication `U * A * V = B` induces a linear equivalence between the
integral cokernels of `A` and `B`. -/
noncomputable def intCokerEquivOfIsUnitDet [DecidableEq ι] {A B U V : Matrix ι ι ℤ}
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hEq : U * A * V = B) :
    A.intCokernel ≃ₗ[ℤ] B.intCokernel :=
  Submodule.Quotient.equiv (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    (linearEquivOfIsUnitDet hU) <| by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      linearEquivOfIsUnitDet_apply, mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨V⁻¹ *ᵥ x, ?_⟩
      rw [← hEq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        mul_nonsing_inv V hV, Matrix.mul_one, Matrix.mulVec_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨A *ᵥ (V *ᵥ z), ⟨V *ᵥ z, rfl⟩, ?_⟩
      rw [← hEq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Two-sided unimodular multiplication `U * A * V = B` induces a linear equivalence between the
critical groups of `A` and `B`. -/
noncomputable def intCriticalGroupEquivOfIsUnitDet [DecidableEq ι] {A B U V : Matrix ι ι ℤ}
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hEq : U * A * V = B) :
    A.intCriticalGroup ≃ₗ[ℤ] B.intCriticalGroup :=
  (intCokerEquivOfIsUnitDet hU hV hEq).mapTorsion

/-- Integrally equivalent matrices have linearly equivalent integral cokernels. -/
theorem nonempty_intCoker_equiv_of_integrallyEquivalent [DecidableEq ι] {A B : Matrix ι ι ℤ}
    (h : IntegrallyEquivalent A B) : Nonempty (A.intCokernel ≃ₗ[ℤ] B.intCokernel) := by
  rcases h with ⟨U, V, hU, hV, hEq⟩; exact ⟨intCokerEquivOfIsUnitDet hU hV hEq⟩

/-- Integrally equivalent matrices have linearly equivalent critical groups. -/
theorem nonempty_intCriticalGroup_equiv_of_integrallyEquivalent [DecidableEq ι]
    {A B : Matrix ι ι ℤ} (h : IntegrallyEquivalent A B) :
    Nonempty (A.intCriticalGroup ≃ₗ[ℤ] B.intCriticalGroup) := by
  rcases h with ⟨U, V, hU, hV, hEq⟩; exact ⟨intCriticalGroupEquivOfIsUnitDet hU hV hEq⟩

/-- Reindexing rows and columns of a square integer matrix along an equivalence `e : κ ≃ ι`
induces a linear equivalence of integral cokernels. -/
def intCokerSubmatrixEquiv {κ : Type*} [Fintype κ] (M : Matrix ι ι ℤ) (e : κ ≃ ι) :
    (M.submatrix e e).intCokernel ≃ₗ[ℤ] M.intCokernel :=
  Submodule.Quotient.equiv (LinearMap.range (M.submatrix e e).mulVecLin)
    (LinearMap.range M.mulVecLin) (LinearEquiv.funCongrLeft ℤ ℤ e.symm) <| by
    have hmul : ∀ x : κ → ℤ, ((M.submatrix e e) *ᵥ x) ∘ e.symm = M *ᵥ (x ∘ e.symm) := fun x ↦ by
      ext i
      simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply, e.apply_symm_apply]
      exact (Fintype.sum_equiv e.symm _ _ fun j ↦ by simp).symm
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      LinearEquiv.funCongrLeft_apply, mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x ∘ e.symm, (hmul x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(M.submatrix e e) *ᵥ (z ∘ e), ⟨z ∘ e, rfl⟩, ?_⟩
      change ((M.submatrix e e) *ᵥ (z ∘ e)) ∘ e.symm = M *ᵥ z
      rw [hmul]
      congr 1; ext i; simp

/-- Reindexing rows and columns of a square integer matrix along an equivalence `e : κ ≃ ι`
induces a linear equivalence of critical groups. -/
def intCriticalGroupSubmatrixEquiv {κ : Type*} [Fintype κ] (M : Matrix ι ι ℤ) (e : κ ≃ ι) :
    (M.submatrix e e).intCriticalGroup ≃ₗ[ℤ] M.intCriticalGroup :=
  (intCokerSubmatrixEquiv M e).mapTorsion

/-- When `M.det ≠ 0`, the critical group of `M` is canonically `ℤ`-linearly equivalent to the
entire integral cokernel `M.intCokernel`. -/
def intCriticalGroupLinearEquivIntCokernel [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) : M.intCriticalGroup ≃ₗ[ℤ] M.intCokernel :=
  have : Finite M.intCokernel := finite_intCokernel_of_det_ne_zero hM
  Submodule.torsionIntEquivSelfOfFinite

end BasicDefs

/-! ### Section 3: Diagonal and Smith normal form decompositions -/

section DiagonalSNF

variable {ι : Type*} [Fintype ι]

private lemma range_mulVecLin_diagonal [DecidableEq ι] (d : ι → ℤ) :
    LinearMap.range (diagonal d).mulVecLin =
      Submodule.pi Set.univ (fun i ↦ Ideal.span ({d i} : Set ℤ)) := by
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_pi, Set.mem_univ,
    Ideal.mem_span_singleton, forall_true_left]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, by simp [mulVec_diagonal]⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext fun i ↦ by simp [mulVec_diagonal, (hx i).symm]⟩

/-- The integral cokernel of a diagonal integer matrix `diagonal d` splits as the coordinatewise
product `∀ i, ℤ ⧸ Ideal.span {d i}`. -/
def intCokerDiagonalEquiv [DecidableEq ι] (d : ι → ℤ) :
    (diagonal d).intCokernel ≃ₗ[ℤ] ∀ i, ℤ ⧸ Ideal.span ({d i} : Set ℤ) :=
  (Submodule.quotEquivOfEq _ _ (range_mulVecLin_diagonal d)).trans
    (Submodule.quotientPi (fun i ↦ Ideal.span ({d i} : Set ℤ)))

private lemma subsingleton_torsion_int : Subsingleton (Submodule.torsion ℤ ℤ) :=
  ⟨fun x y ↦ by
    have hx : x.val = 0 := by
      rcases x.property with ⟨a, ha⟩
      exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.property)
    have hy : y.val = 0 := by
      rcases y.property with ⟨a, ha⟩
      exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.property)
    exact Subtype.ext (hx.trans hy.symm)⟩

private lemma subsingleton_torsion_quotient_span_zero :
    Subsingleton (Submodule.torsion ℤ (ℤ ⧸ Ideal.span ({(0 : ℤ)} : Set ℤ))) := by
  have hbot : Ideal.span ({(0 : ℤ)} : Set ℤ) = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
  let e := ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).mapTorsion
  have := subsingleton_torsion_int
  exact e.toEquiv.subsingleton

private def torsionQuotientSpanEquivOfNeZero {a : ℤ} (ha : a ≠ 0) :
    Submodule.torsion ℤ (ℤ ⧸ Ideal.span ({a} : Set ℤ)) ≃ₗ[ℤ] ℤ ⧸ Ideal.span ({a} : Set ℤ) :=
  have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
  have : Finite (ℤ ⧸ Ideal.span ({a} : Set ℤ)) :=
    Finite.of_equiv (ZMod a.natAbs) (Int.quotientSpanEquivZMod a).symm.toEquiv
  Submodule.torsionIntEquivSelfOfFinite

/-- The critical group of a diagonal integer matrix `diagonal d` is linearly equivalent to the
product of cyclic quotients `ℤ ⧸ Ideal.span {d i}` over the nonzero diagonal positions. -/
def intCriticalGroupDiagonalEquiv [DecidableEq ι] (d : ι → ℤ) :
    (diagonal d).intCriticalGroup ≃ₗ[ℤ]
      ∀ i : {i : ι // d i ≠ 0}, ℤ ⧸ Ideal.span ({d i.val} : Set ℤ) :=
  let e₁ := (intCokerDiagonalEquiv d).mapTorsion.trans Submodule.torsionPiEquiv
  let e₂ : (∀ i, Submodule.torsion ℤ (ℤ ⧸ Ideal.span ({d i} : Set ℤ))) ≃ₗ[ℤ]
      ∀ i : {i : ι // d i ≠ 0}, ℤ ⧸ Ideal.span ({d i.val} : Set ℤ) :=
    { toFun := fun f i ↦ torsionQuotientSpanEquivOfNeZero i.property (f i.val)
      invFun := fun g i ↦
        if h : d i ≠ 0 then (torsionQuotientSpanEquivOfNeZero h).symm (g ⟨i, h⟩) else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r f ↦ funext fun i ↦
        (torsionQuotientSpanEquivOfNeZero i.property).map_smul r (f i.val)
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases h : d i ≠ 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hd0 : d i = 0 := not_not.mp h
          have : Subsingleton (Submodule.torsion ℤ (ℤ ⧸ Ideal.span ({d i} : Set ℤ))) := by
            rw [hd0]; exact subsingleton_torsion_quotient_span_zero
          exact Subsingleton.elim _ _
      right_inv := fun g ↦ funext fun i ↦ by
        dsimp only
        rw [dite_eq_left i.property]
        exact LinearEquiv.apply_symm_apply _ _ }
  e₁.trans e₂

/-- The critical group of a diagonal integer matrix `diagonal d` is additively isomorphic to the
product of `ZMod (d i).natAbs` over all nonzero diagonal positions `d i ≠ 0`. -/
def intCriticalGroupDiagonalAddEquivZMod [DecidableEq ι] (d : ι → ℤ) :
    (diagonal d).intCriticalGroup ≃+ ∀ i : {i : ι // d i ≠ 0}, ZMod (d i.val).natAbs :=
  (intCriticalGroupDiagonalEquiv d).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦ (Int.quotientSpanEquivZMod (d i.val)).toAddEquiv)

/-- The cardinality of the critical group of a diagonal integer matrix `diagonal d` equals the
product of `(d i).natAbs` over all nonzero diagonal entries. -/
theorem card_intCriticalGroup_diagonal [DecidableEq ι] (d : ι → ℤ) :
    Nat.card (diagonal d).intCriticalGroup =
      ∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), (d i).natAbs := by
  rw [Nat.card_congr (intCriticalGroupDiagonalAddEquivZMod d).toEquiv, Nat.card_pi]
  simp_rw [Nat.card_zmod]
  exact (Finset.prod_subtype (Finset.univ.filter (fun i ↦ d i ≠ 0))
    (fun i ↦ by simp) (fun i ↦ (d i).natAbs)).symm

/-- Every square integer matrix has critical group additively isomorphic to a finite product of
cyclic groups `ZMod (d i).natAbs` arising from a unimodular diagonalization. -/
theorem exists_intCriticalGroup_addEquiv_pi_zmod (M : Matrix ι ι ℤ) :
    ∃ d : ι → ℤ,
      Nonempty (M.intCriticalGroup ≃+ ∀ i : {i : ι // d i ≠ 0}, ZMod (d i.val).natAbs) := by
  classical
  obtain ⟨U, V, d, hU, hV, hEq⟩ := exists_mul_mul_eq_diagonal M
  exact ⟨d, ⟨(intCriticalGroupEquivOfIsUnitDet hU hV hEq).toAddEquiv.trans
    (intCriticalGroupDiagonalAddEquivZMod d)⟩⟩

/-- Full Smith normal form decomposition of the critical group of a square `n × n` integer matrix:
there exist `r ≤ n` and positive invariant factors `d : Fin r → ℤ` with `d i ∣ d j` for `i ≤ j`
such that `M.intCriticalGroup ≃+ ∀ i : Fin r, ZMod (d i).natAbs`. -/
theorem exists_snf_intCriticalGroup_addEquiv_pi_zmod {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ n) (d : Fin r → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
        Nonempty (M.intCriticalGroup ≃+ ∀ i : Fin r, ZMod (d i).natAbs) := by
  obtain ⟨r, hr, d, hd_pos, hd_dvd, _, hTor, _⟩ := exists_smith_intCokernel_and_criticalGroup M
  exact ⟨r, by simpa using hr, d, hd_pos, hd_dvd, hTor⟩

end DiagonalSNF

/-! ### Section 4: Block-diagonal, block-one, and leaf-extension reductions -/

section BlockDiag

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The integral cokernel of a `2 × 2` block-diagonal integer matrix `fromBlocks A 0 0 B` splits
as the product `A.intCokernel × B.intCokernel`. -/
def intCokerFromBlocksEquiv (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (fromBlocks A 0 0 B).intCokernel ≃ₗ[ℤ] A.intCokernel × B.intCokernel :=
  let eSum : (ι ⊕ κ → ℤ) ≃ₗ[ℤ] (ι → ℤ) × (κ → ℤ) := LinearEquiv.sumArrowLequivProdArrow ι κ ℤ ℤ
  have hmap :
      (LinearMap.range (fromBlocks A 0 0 B).mulVecLin).map eSum.toLinearMap =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      Submodule.mem_prod, mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hEq⟩
      have h1 : A *ᵥ (x ∘ Sum.inl) = u := by
        have h := congrArg Prod.fst hEq
        change (fromBlocks A 0 0 B *ᵥ x) ∘ Sum.inl = u at h
        simpa [fromBlocks_mulVec] using h
      have h2 : B *ᵥ (x ∘ Sum.inr) = v := by
        have h := congrArg Prod.snd hEq
        change (fromBlocks A 0 0 B *ᵥ x) ∘ Sum.inr = v at h
        simpa [fromBlocks_mulVec] using h
      exact ⟨⟨x ∘ Sum.inl, h1⟩, ⟨x ∘ Sum.inr, h2⟩⟩
    · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      refine ⟨fromBlocks A 0 0 B *ᵥ Sum.elim x y, ⟨Sum.elim x y, rfl⟩, ?_⟩
      ext i <;> simp [eSum, fromBlocks_mulVec]
  (Submodule.Quotient.equiv _ _ eSum hmap).trans
    (Submodule.quotientProdEquiv (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))

/-- The critical group of a `2 × 2` block-diagonal integer matrix `fromBlocks A 0 0 B` splits as
the product `A.intCriticalGroup × B.intCriticalGroup`. -/
def intCriticalGroupFromBlocksEquiv (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (fromBlocks A 0 0 B).intCriticalGroup ≃ₗ[ℤ] A.intCriticalGroup × B.intCriticalGroup :=
  (intCokerFromBlocksEquiv A B).mapTorsion.trans
    (TauCeti.Submodule.torsionProdEquiv ℤ A.intCokernel B.intCokernel)

private lemma subsingleton_intCoker_one [DecidableEq κ] :
    Subsingleton (1 : Matrix κ κ ℤ).intCokernel := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ x'
  induction y using Submodule.Quotient.induction_on with | _ y'
  rw [Submodule.Quotient.eq]
  exact ⟨x' - y', by simp⟩

/-- Appending a `1 × 1` identity block leaves the integral cokernel unchanged up to canonical
linear equivalence. -/
def intCokerFromBlocksOneEquiv (A : Matrix ι ι ℤ) :
    (fromBlocks A 0 0 (1 : Matrix Unit Unit ℤ)).intCokernel ≃ₗ[ℤ] A.intCokernel :=
  have : Subsingleton (1 : Matrix Unit Unit ℤ).intCokernel := subsingleton_intCoker_one
  (intCokerFromBlocksEquiv A (1 : Matrix Unit Unit ℤ)).trans
    { toFun := Prod.fst
      invFun := fun a ↦ (a, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
      right_inv := fun _ ↦ rfl }

/-- Appending a `1 × 1` identity block leaves the critical group unchanged up to canonical
linear equivalence. -/
def intCriticalGroupFromBlocksOneEquiv (A : Matrix ι ι ℤ) :
    (fromBlocks A 0 0 (1 : Matrix Unit Unit ℤ)).intCriticalGroup ≃ₗ[ℤ] A.intCriticalGroup :=
  (intCokerFromBlocksOneEquiv A).mapTorsion

end BlockDiag

section LeafExtDefs

variable {ι : Type*} [DecidableEq ι]

/-- The leaf-extension matrix of `A` at index `v`: adds `1` at `(v, v)`, borders by `-e_v` and
`-e_vᵀ`, and places `1` in the bottom-right corner. -/
def leafExt (A : Matrix ι ι ℤ) (v : ι) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
  fromBlocks (A + Matrix.single v v 1)
    (Matrix.of fun i _ ↦ if i = v then -1 else 0)
    (Matrix.of fun _ j ↦ if j = v then -1 else 0) 1

/-- Definitional equation for `Matrix.leafExt`. -/
theorem leafExt_def (A : Matrix ι ι ℤ) (v : ι) :
    leafExt A v =
      fromBlocks (A + Matrix.single v v 1)
        (Matrix.of fun i _ ↦ if i = v then -1 else 0)
        (Matrix.of fun _ j ↦ if j = v then -1 else 0) 1 := by
  rfl

/-- Left unimodular elimination matrix for `Matrix.leafExt`. -/
def leafElimLeft (v : ι) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
  fromBlocks 1 (Matrix.of fun i _ ↦ if i = v then 1 else 0) 0 1

/-- Definitional equation for `Matrix.leafElimLeft`. -/
theorem leafElimLeft_def (v : ι) :
    leafElimLeft v = fromBlocks 1 (Matrix.of fun i _ ↦ if i = v then 1 else 0) 0 1 := by
  rfl

/-- Right unimodular elimination matrix for `Matrix.leafExt`. -/
def leafElimRight (v : ι) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
  fromBlocks 1 0 (Matrix.of fun _ j ↦ if j = v then 1 else 0) 1

/-- Definitional equation for `Matrix.leafElimRight`. -/
theorem leafElimRight_def (v : ι) :
    leafElimRight v = fromBlocks 1 0 (Matrix.of fun _ j ↦ if j = v then 1 else 0) 1 := by
  rfl

end LeafExtDefs

section LeafExtThms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Matrix.leafElimLeft v` has determinant `1`. -/
@[simp]
theorem det_leafElimLeft (v : ι) : (leafElimLeft v).det = 1 := by
  rw [leafElimLeft_def, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

/-- `Matrix.leafElimRight v` has determinant `1`. -/
@[simp]
theorem det_leafElimRight (v : ι) : (leafElimRight v).det = 1 := by
  rw [leafElimRight_def, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]

/-- Unimodular elimination identity reducing `leafExt A v` to `fromBlocks A 0 0 1`. -/
theorem leafElimLeft_mul_leafExt_mul_leafElimRight (A : Matrix ι ι ℤ) (v : ι) :
    leafElimLeft v * leafExt A v * leafElimRight v = fromBlocks A 0 0 1 := by
  rw [leafElimLeft_def, leafExt_def, leafElimRight_def, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, of_apply,
      single_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    by_cases hi : i = v <;> by_cases hj : j = v
    · simp [hi, hj]
    · simp [hi, hj, Ne.symm hj]
    · simp [hi, hj, Ne.symm hi]
    · simp [hi, hj, Ne.symm hi]
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, of_apply, Matrix.zero_apply,
      Matrix.mul_zero]
    by_cases hi : i = v <;> simp [hi]
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, of_apply, Matrix.zero_apply,
      Matrix.zero_mul, zero_add]
    by_cases hj : j = v <;> simp [hj]
  · ext i j; simp

/-- `leafExt A v` is integrally equivalent to `fromBlocks A 0 0 1`. -/
theorem integrallyEquivalent_leafExt_fromBlocks_one (A : Matrix ι ι ℤ) (v : ι) :
    IntegrallyEquivalent (leafExt A v) (fromBlocks A 0 0 1) :=
  ⟨leafElimLeft v, leafElimRight v, by simp, by simp,
    leafElimLeft_mul_leafExt_mul_leafElimRight A v⟩

/-- Leaf extension preserves the integral cokernel up to linear equivalence. -/
noncomputable def intCokerLeafExtEquiv (A : Matrix ι ι ℤ) (v : ι) :
    (leafExt A v).intCokernel ≃ₗ[ℤ] A.intCokernel :=
  (intCokerEquivOfIsUnitDet (by simp : IsUnit (leafElimLeft v).det)
    (by simp : IsUnit (leafElimRight v).det)
    (leafElimLeft_mul_leafExt_mul_leafElimRight A v)).trans
    (intCokerFromBlocksOneEquiv A)

/-- Leaf extension preserves the critical group up to linear equivalence. -/
noncomputable def intCriticalGroupLeafExtEquiv (A : Matrix ι ι ℤ) (v : ι) :
    (leafExt A v).intCriticalGroup ≃ₗ[ℤ] A.intCriticalGroup :=
  (intCokerLeafExtEquiv A v).mapTorsion

end LeafExtThms

/-! ### Section 5: Unit-weight vertex shear reduction and wedge-sum decomposition -/

section ShearDefs

variable {ι : Type*}

/-- The principal submatrix of `M` obtained by deleting row and column `v₀`. -/
def reducedAt (M : Matrix ι ι ℤ) (v₀ : ι) :
    Matrix {i : ι // i ≠ v₀} {i : ι // i ≠ v₀} ℤ :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional equation for `Matrix.reducedAt`. -/
theorem reducedAt_def (M : Matrix ι ι ℤ) (v₀ : ι) :
    M.reducedAt v₀ = M.submatrix Subtype.val Subtype.val := by
  rfl

@[simp, grind =]
theorem reducedAt_apply (M : Matrix ι ι ℤ) (v₀ : ι) (i j : {i : ι // i ≠ v₀}) :
    M.reducedAt v₀ i j = M i.val j.val := by
  rfl

/-- Right unimodular shear matrix at index `v₀` with direction vector `r`: has `1` on the
diagonal, `r i` in off-diagonal entries of column `v₀`, and `0` elsewhere. -/
def shearAt [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = v₀ then r i else 0

/-- Definitional equation for `Matrix.shearAt`. -/
theorem shearAt_def [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) :
    shearAt v₀ r = Matrix.of fun i j ↦ if i = j then 1 else if j = v₀ then r i else 0 := by
  rfl

@[simp, grind =]
theorem shearAt_apply [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) (i j : ι) :
    shearAt v₀ r i j = if i = j then 1 else if j = v₀ then r i else 0 := by
  rfl

/-- Left unimodular shear matrix at index `v₀` with direction vector `r`, defined as the transpose
of `Matrix.shearAt v₀ r`. -/
def dualShearAt [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) : Matrix ι ι ℤ :=
  (shearAt v₀ r)ᵀ

/-- Definitional equation for `Matrix.dualShearAt`. -/
theorem dualShearAt_def [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) :
    dualShearAt v₀ r = (shearAt v₀ r)ᵀ := by
  rfl

@[simp, grind =]
theorem dualShearAt_apply [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) (i j : ι) :
    dualShearAt v₀ r i j = if j = i then 1 else if i = v₀ then r j else 0 := by
  rfl

end ShearDefs

section ShearAndWedge

variable {ι : Type*} [Fintype ι]

private def splitAtEquiv [DecidableEq ι] (v₀ : ι) : Unit ⊕ {i : ι // i ≠ v₀} ≃ ι where
  toFun := Sum.elim (fun _ ↦ v₀) Subtype.val
  invFun i := if h : i = v₀ then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr i => simp [i.property]
  right_inv i := by by_cases h : i = v₀ <;> simp [h]

/-- `Matrix.shearAt v₀ r` has determinant `1`. -/
@[simp]
theorem det_shearAt [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) : (shearAt v₀ r).det = 1 := by
  let e := splitAtEquiv v₀
  rw [← det_submatrix_equiv_self e (shearAt v₀ r)]
  have hsub : (shearAt v₀ r).submatrix e e =
      fromBlocks (1 : Matrix Unit Unit ℤ) 0 (Matrix.of fun i _ ↦ r i.val) 1 := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl w => cases w; simp [e, splitAtEquiv]
      | inr j => simp [e, splitAtEquiv, j.property, j.property.symm]
    | inr i =>
      cases y with
      | inl w => cases w; simp [e, splitAtEquiv, i.property]
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp [e, splitAtEquiv]
        · have hval : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
          simp [e, splitAtEquiv, hij, hval, j.property]
  rw [hsub, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]

/-- `Matrix.dualShearAt v₀ r` has determinant `1`. -/
@[simp]
theorem det_dualShearAt [DecidableEq ι] (v₀ : ι) (r : ι → ℤ) : (dualShearAt v₀ r).det = 1 := by
  rw [dualShearAt_def, det_transpose, det_shearAt]

/-- If `r` is a common left and right nullvector of `M` with `r v₀ = 1`, then two-sided shearing
zeroes out row `v₀` and column `v₀` while preserving all remaining entries of `M`. -/
theorem dualShearAt_mul_mul_shearAt [DecidableEq ι] (M : Matrix ι ι ℤ) (v₀ : ι) (r : ι → ℤ)
    (hMr : M *ᵥ r = 0) (hrM : r ᵥ* M = 0) (hr₀ : r v₀ = 1) (i j : ι) :
    (dualShearAt v₀ r * M * shearAt v₀ r) i j = if i = v₀ ∨ j = v₀ then 0 else M i j := by
  have hMS : ∀ a b : ι, (M * shearAt v₀ r) a b = if b = v₀ then 0 else M a b := fun a b ↦ by
    rw [Matrix.mul_apply]
    by_cases hb : b = v₀
    · rw [hb]
      simp only [↓reduceIte]
      have hterm : ∀ k : ι, M a k * shearAt v₀ r k v₀ = M a k * r k := fun k ↦ by
        simp only [shearAt_apply]
        by_cases hkv : k = v₀
        · rw [hkv, hr₀]; simp
        · simp [hkv]
      simp_rw [hterm]
      simpa [mulVec, dotProduct] using congrFun hMr a
    · simp only [hb, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [shearAt_apply, hkb, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hMS]
  by_cases hj : j = v₀
  · simp [hj]
  · simp only [hj, ↓reduceIte, or_false]
    by_cases hi : i = v₀
    · rw [hi]
      simp only [↓reduceIte]
      have hterm : ∀ k : ι, dualShearAt v₀ r v₀ k * M k j = r k * M k j := fun k ↦ by
        simp only [dualShearAt_apply]
        by_cases hkv : k = v₀
        · rw [hkv, hr₀]; simp
        · simp [hkv]
      simp_rw [hterm]
      simpa [vecMul, dotProduct] using congrFun hrM j
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [dualShearAt_apply, hki, hi]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private def intCokerZeroUnitEquivInt : (0 : Matrix Unit Unit ℤ).intCokernel ≃ₗ[ℤ] ℤ :=
  have hbot : LinearMap.range (0 : Matrix Unit Unit ℤ).mulVecLin = ⊥ := by
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply, Matrix.zero_mulVec, Submodule.mem_bot]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).trans
    (LinearEquiv.funUnique Unit ℤ ℤ)

/-- If `r` is a common left and right nullvector of `M` with `r v₀ = 1`, then the integral
cokernel of `M` splits as `ℤ × (M.reducedAt v₀).intCokernel`. -/
noncomputable def intCokerEquivProdReducedAt [DecidableEq ι] (M : Matrix ι ι ℤ) (v₀ : ι)
    (r : ι → ℤ) (hMr : M *ᵥ r = 0) (hrM : r ᵥ* M = 0) (hr₀ : r v₀ = 1) :
    M.intCokernel ≃ₗ[ℤ] ℤ × (M.reducedAt v₀).intCokernel :=
  let B := dualShearAt v₀ r * M * shearAt v₀ r
  let e : Unit ⊕ {i : ι // i ≠ v₀} ≃ ι := splitAtEquiv v₀
  have hsub : B.submatrix e e = fromBlocks (0 : Matrix Unit Unit ℤ) 0 0 (M.reducedAt v₀) := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl w => cases w; simp [B, e, splitAtEquiv, dualShearAt_mul_mul_shearAt M v₀ r hMr hrM hr₀]
      | inr j => simp [B, e, splitAtEquiv, dualShearAt_mul_mul_shearAt M v₀ r hMr hrM hr₀]
    | inr i =>
      cases y with
      | inl w => cases w; simp [B, e, splitAtEquiv, dualShearAt_mul_mul_shearAt M v₀ r hMr hrM hr₀]
      | inr j => simp [B, e, splitAtEquiv, dualShearAt_mul_mul_shearAt M v₀ r hMr hrM hr₀,
          i.property, j.property]
  (((intCokerEquivOfIsUnitDet (by simp : IsUnit (dualShearAt v₀ r).det)
      (by simp : IsUnit (shearAt v₀ r).det) (rfl : dualShearAt v₀ r * M * shearAt v₀ r = B)).trans
    (intCokerSubmatrixEquiv B e).symm).trans
    ((intCokerEquivOfEq hsub).trans
      (intCokerFromBlocksEquiv (0 : Matrix Unit Unit ℤ) (M.reducedAt v₀)))).trans
    (LinearEquiv.prodCongr intCokerZeroUnitEquivInt (LinearEquiv.refl ℤ _))

/-- If `r` is a common left and right nullvector of `M` with `r v₀ = 1`, then the critical group
of `M` is linearly equivalent to the critical group of the principal submatrix `M.reducedAt v₀`. -/
noncomputable def intCriticalGroupEquivReducedAt [DecidableEq ι] (M : Matrix ι ι ℤ) (v₀ : ι)
    (r : ι → ℤ) (hMr : M *ᵥ r = 0) (hrM : r ᵥ* M = 0) (hr₀ : r v₀ = 1) :
    M.intCriticalGroup ≃ₗ[ℤ] (M.reducedAt v₀).intCriticalGroup :=
  have := subsingleton_torsion_int
  ((intCokerEquivProdReducedAt M v₀ r hMr hrM hr₀).mapTorsion.trans
    (TauCeti.Submodule.torsionProdEquiv ℤ ℤ (M.reducedAt v₀).intCokernel)).trans
    { toFun := Prod.snd
      invFun := fun b ↦ (0, b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl
      right_inv := fun _ ↦ rfl }

/-- The integral cokernel of a `blockDiagonal'` family of square integer matrices is canonically
linearly equivalent to the product of the integral cokernels of its blocks. -/
def intCokerBlockDiagonal'Equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → Type*}
    [∀ k, Fintype (m k)] (B : ∀ k, Matrix (m k) (m k) ℤ) :
    (blockDiagonal' B).intCokernel ≃ₗ[ℤ] ∀ k, (B k).intCokernel :=
  let eCurry : ((Σ k, m k) → ℤ) ≃ₗ[ℤ] ∀ k, m k → ℤ :=
    LinearEquiv.piCurry ℤ (fun k (_ : m k) ↦ ℤ)
  have hmul : ∀ (x : (Σ k, m k) → ℤ) (k : κ) (i : m k),
      (blockDiagonal' B *ᵥ x) ⟨k, i⟩ = (B k *ᵥ fun j ↦ x ⟨k, j⟩) i := fun x k i ↦ by
    rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp only [mulVec, dotProduct, blockDiagonal'_apply_eq]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [blockDiagonal'_apply_ne B i j (Ne.symm hk'), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
  have hmap :
      (LinearMap.range (blockDiagonal' B).mulVecLin).map eCurry.toLinearMap =
        Submodule.pi Set.univ (fun k ↦ LinearMap.range (B k).mulVecLin) := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
        Submodule.mem_pi,
      Set.mem_univ, forall_true_left, mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ k
      exact ⟨fun j ↦ x ⟨k, j⟩, funext fun i ↦ (hmul x k i).symm⟩
    · intro hf
      choose x hx using hf
      refine ⟨blockDiagonal' B *ᵥ Sigma.uncurry x, ⟨Sigma.uncurry x, rfl⟩, ?_⟩
      ext k i
      change (blockDiagonal' B *ᵥ Sigma.uncurry x) ⟨k, i⟩ = f k i
      rw [hmul]
      exact congrFun (hx k) i
  (Submodule.Quotient.equiv _ _ eCurry hmap).trans
    (Submodule.quotientPi (fun k ↦ LinearMap.range (B k).mulVecLin))

/-- The critical group of a `blockDiagonal'` family of square integer matrices is canonically
linearly equivalent to the product of the critical groups of its blocks. -/
def intCriticalGroupBlockDiagonal'Equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → Type*}
    [∀ k, Fintype (m k)] (B : ∀ k, Matrix (m k) (m k) ℤ) :
    (blockDiagonal' B).intCriticalGroup ≃ₗ[ℤ] ∀ k, (B k).intCriticalGroup :=
  (intCokerBlockDiagonal'Equiv B).mapTorsion.trans Submodule.torsionPiEquiv

/-- Wedge-sum decomposition of critical groups: if `M` has a common left and right nullvector `r`
with `r v₀ = 1` and its principal submatrix `M.reducedAt v₀` reindexes to `blockDiagonal' B`,
then `M.intCriticalGroup` is linearly equivalent to `∀ k, (B k).intCriticalGroup`. -/
noncomputable def intCriticalGroupWedgeEquiv [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {m : κ → Type*} [∀ k, Fintype (m k)]
    (M : Matrix ι ι ℤ) (v₀ : ι) (r : ι → ℤ)
    (hMr : M *ᵥ r = 0) (hrM : r ᵥ* M = 0) (hr₀ : r v₀ = 1)
    (B : ∀ k, Matrix (m k) (m k) ℤ) (e : (Σ k, m k) ≃ {i : ι // i ≠ v₀})
    (hB : (M.reducedAt v₀).submatrix e e = blockDiagonal' B) :
    M.intCriticalGroup ≃ₗ[ℤ] ∀ k, (B k).intCriticalGroup :=
  (((intCriticalGroupEquivReducedAt M v₀ r hMr hrM hr₀).trans
    (intCriticalGroupSubmatrixEquiv (M.reducedAt v₀) e).symm).trans
    (intCriticalGroupEquivOfEq hB)).trans
    (intCriticalGroupBlockDiagonal'Equiv B)

end ShearAndWedge

/-! ### Section 6: Explicit `2 × 2` and `C₃` generalized Laplacian critical groups -/

section ExplicitLowDim

/-- The symmetric `2 × 2` generalized Laplacian matrix `[[a, -1], [-1, b]]`. -/
def twoByTwoLaplacian (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => b

/-- Definitional equation for `Matrix.twoByTwoLaplacian`. -/
theorem twoByTwoLaplacian_def (a b : ℤ) :
    twoByTwoLaplacian a b =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => b := by
  rfl

@[simp, grind =]
theorem twoByTwoLaplacian_apply (a b : ℤ) (i j : Fin 2) :
    twoByTwoLaplacian a b i j =
      match i, j with | 0, 0 => a | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => b := by
  rfl

/-- Determinant of `Matrix.twoByTwoLaplacian a b`. -/
@[simp]
theorem det_twoByTwoLaplacian (a b : ℤ) : (twoByTwoLaplacian a b).det = a * b - 1 := by
  rw [det_fin_two]; simp

/-- Left unimodular Smith-normal-form multiplier `[[0, -1], [1, a]]` for `twoByTwoLaplacian a b`. -/
def twoByTwoSmithLeft (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => a

/-- Definitional equation for `Matrix.twoByTwoSmithLeft`. -/
theorem twoByTwoSmithLeft_def (a : ℤ) :
    twoByTwoSmithLeft a =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => a := by
  rfl

/-- Right unimodular Smith-normal-form multiplier `[[1, b], [0, 1]]` for `twoByTwoLaplacian a b`. -/
def twoByTwoSmithRight (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1

/-- Definitional equation for `Matrix.twoByTwoSmithRight`. -/
theorem twoByTwoSmithRight_def (b : ℤ) :
    twoByTwoSmithRight b =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1 := by
  rfl

/-- `Matrix.twoByTwoSmithLeft a` has determinant `1`. -/
@[simp]
theorem det_twoByTwoSmithLeft (a : ℤ) : (twoByTwoSmithLeft a).det = 1 := by
  rw [det_fin_two]; simp [twoByTwoSmithLeft_def]

/-- `Matrix.twoByTwoSmithRight b` has determinant `1`. -/
@[simp]
theorem det_twoByTwoSmithRight (b : ℤ) : (twoByTwoSmithRight b).det = 1 := by
  rw [det_fin_two]; simp [twoByTwoSmithRight_def]

/-- Explicit unimodular Smith normal form reduction of `twoByTwoLaplacian a b` to
`diagonal ![1, a * b - 1]`. -/
theorem twoByTwoSmithLeft_mul_twoByTwoLaplacian_mul_twoByTwoSmithRight (a b : ℤ) :
    twoByTwoSmithLeft a * twoByTwoLaplacian a b * twoByTwoSmithRight b =
      diagonal ![1, a * b - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoSmithLeft_def, twoByTwoSmithRight_def,
      sub_eq_add_neg, add_comm]

/-- `twoByTwoLaplacian a b` is integrally equivalent to `diagonal ![1, a * b - 1]`. -/
theorem integrallyEquivalent_twoByTwoLaplacian_diagonal (a b : ℤ) :
    IntegrallyEquivalent (twoByTwoLaplacian a b) (diagonal ![1, a * b - 1]) :=
  ⟨twoByTwoSmithLeft a, twoByTwoSmithRight b, by simp, by simp,
    twoByTwoSmithLeft_mul_twoByTwoLaplacian_mul_twoByTwoSmithRight a b⟩

/-- Whenever `a * b ≠ 1`, the critical group of `twoByTwoLaplacian a b` is additively isomorphic
to `ZMod (a * b - 1).natAbs`. -/
noncomputable def intCriticalGroupTwoByTwoLaplacianAddEquivZMod {a b : ℤ} (hab : a * b ≠ 1) :
    (twoByTwoLaplacian a b).intCriticalGroup ≃+ ZMod (a * b - 1).natAbs :=
  let d : Fin 2 → ℤ := ![1, a * b - 1]
  have hd1 : d 1 ≠ 0 := sub_ne_zero.mpr hab
  let eProj : (∀ i : {i : Fin 2 // d i ≠ 0}, ZMod (d i.val).natAbs) ≃+
      ZMod (a * b - 1).natAbs :=
    { toFun := fun f ↦ f ⟨1, hd1⟩
      invFun := fun z i ↦ if h : i.val = 1 then h ▸ z else 0
      map_add' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun i ↦ by
        rcases i with ⟨i, hi⟩
        fin_cases i
        · dsimp only
          have : Subsingleton (ZMod (d ⟨0, by decide⟩).natAbs) := by
            change Subsingleton (ZMod 1); infer_instance
          exact Subsingleton.elim _ _
        · simp
      right_inv := fun z ↦ by simp }
  ((intCriticalGroupEquivOfIsUnitDet (by simp : IsUnit (twoByTwoSmithLeft a).det)
      (by simp : IsUnit (twoByTwoSmithRight b).det)
      (twoByTwoSmithLeft_mul_twoByTwoLaplacian_mul_twoByTwoSmithRight a b)).toAddEquiv.trans
    (intCriticalGroupDiagonalAddEquivZMod d)).trans eProj

/-- Whenever `a * b ≠ 1`, the critical group of `twoByTwoLaplacian a b` has cardinality
`(a * b - 1).natAbs`. -/
theorem card_intCriticalGroup_twoByTwoLaplacian {a b : ℤ} (hab : a * b ≠ 1) :
    Nat.card (twoByTwoLaplacian a b).intCriticalGroup = (a * b - 1).natAbs := by
  rw [Nat.card_congr (intCriticalGroupTwoByTwoLaplacianAddEquivZMod hab).toEquiv, Nat.card_zmod]

/-- When `a * b = 1`, `twoByTwoLaplacian a b` has trivial (`Subsingleton`) critical group. -/
theorem subsingleton_intCriticalGroup_twoByTwoLaplacian_of_mul_eq_one {a b : ℤ} (hab : a * b = 1) :
    Subsingleton (twoByTwoLaplacian a b).intCriticalGroup := by
  let d : Fin 2 → ℤ := ![1, a * b - 1]
  let e := (intCriticalGroupEquivOfIsUnitDet (by simp : IsUnit (twoByTwoSmithLeft a).det)
    (by simp : IsUnit (twoByTwoSmithRight b).det)
    (twoByTwoSmithLeft_mul_twoByTwoLaplacian_mul_twoByTwoSmithRight a b)).toAddEquiv.trans
    (intCriticalGroupDiagonalAddEquivZMod d)
  have hsub : Subsingleton (∀ i : {i : Fin 2 // d i ≠ 0}, ZMod (d i.val).natAbs) := by
    refine ⟨fun f g ↦ funext fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    fin_cases i
    · change f ⟨0, hi⟩ = g ⟨0, hi⟩
      have : Subsingleton (ZMod (d (0 : Fin 2)).natAbs) := by
        change Subsingleton (ZMod 1); infer_instance
      exact Subsingleton.elim _ _
    · exfalso; exact hi (by simp [d, hab])
  exact e.toEquiv.subsingleton

/-- The symmetric generalized Laplacian matrix of the `3`-cycle `C₃` with diagonal vector `d`. -/
def c3Laplacian (d : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = j then d i else -1

/-- Definitional equation for `Matrix.c3Laplacian`. -/
theorem c3Laplacian_def (d : Fin 3 → ℤ) :
    c3Laplacian d = Matrix.of fun i j ↦ if i = j then d i else -1 := by
  rfl

@[simp, grind =]
theorem c3Laplacian_apply (d : Fin 3 → ℤ) (i j : Fin 3) :
    c3Laplacian d i j = if i = j then d i else -1 := by
  rfl

/-- `Matrix.c3Laplacian d` is symmetric. -/
theorem c3Laplacian_isSymm (d : Fin 3 → ℤ) : (c3Laplacian d).IsSymm := by
  ext i j
  simp only [transpose_apply, c3Laplacian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- If `c3Laplacian d` has a nullvector `r` with `r v₀ = 1` and `j, k` are the two remaining
distinct vertices of `Fin 3` satisfying `d j * d k ≠ 1`, then the critical group of
`c3Laplacian d` is additively isomorphic to `ZMod (d j * d k - 1).natAbs`. -/
noncomputable def intCriticalGroupC3LaplacianAddEquivZMod (d r : Fin 3 → ℤ) (v₀ j k : Fin 3)
    (hMr : c3Laplacian d *ᵥ r = 0) (hr₀ : r v₀ = 1)
    (hj : j ≠ v₀) (hk : k ≠ v₀) (hjk : j ≠ k) (hdet : d j * d k ≠ 1) :
    (c3Laplacian d).intCriticalGroup ≃+ ZMod (d j * d k - 1).natAbs :=
  have hrM : r ᵥ* c3Laplacian d = 0 := by
    rw [← mulVec_transpose, (c3Laplacian_isSymm d).eq]; exact hMr
  let eIdx : Fin 2 ≃ {i : Fin 3 // i ≠ v₀} :=
    { toFun := fun a ↦ if a = 0 then ⟨j, hj⟩ else ⟨k, hk⟩
      invFun := fun i ↦ if i.val = j then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hjk.symm]
      right_inv := fun i ↦ by
        rcases i with ⟨i, hi⟩
        have hcases : i = j ∨ i = k := by omega
        rcases hcases with rfl | rfl <;> simp [hjk.symm] }
  have hsub : ((c3Laplacian d).reducedAt v₀).submatrix eIdx eIdx =
      twoByTwoLaplacian (d j) (d k) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [eIdx, hjk, hjk.symm]
  ((((intCriticalGroupEquivReducedAt (c3Laplacian d) v₀ r hMr hrM hr₀).trans
      (intCriticalGroupSubmatrixEquiv ((c3Laplacian d).reducedAt v₀) eIdx).symm).trans
    (intCriticalGroupEquivOfEq hsub)).toAddEquiv).trans
    (intCriticalGroupTwoByTwoLaplacianAddEquivZMod hdet)

end ExplicitLowDim

/-! ### Section 7: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Matrix (Fin 2) (Fin 2) ℤ`: `twoByTwoLaplacian 2 2` is integrally
equivalent to `diagonal ![1, 3]`. -/
theorem integrallyEquivalent_twoByTwoLaplacian_two_two :
    IntegrallyEquivalent (twoByTwoLaplacian 2 2) (diagonal ![1, 3]) := by
  simpa using integrallyEquivalent_twoByTwoLaplacian_diagonal 2 2

/-- Nontriviality witness: the critical group of `twoByTwoLaplacian 2 2` has cardinality `3`. -/
theorem card_intCriticalGroup_twoByTwoLaplacian_two_two :
    Nat.card (twoByTwoLaplacian 2 2).intCriticalGroup = 3 := by
  simpa using card_intCriticalGroup_twoByTwoLaplacian (a := 2) (b := 2) (by decide)

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℤ`: `diagonal ![1, 2]` and `diagonal ![1, 3]` are
not integrally equivalent. -/
theorem not_integrallyEquivalent_diagonal_two_three :
    ¬ IntegrallyEquivalent (diagonal ![1, 2]) (diagonal ![1, 3]) := by
  intro h
  have hdet := h.abs_det_eq
  simp [det_diagonal, Fin.prod_univ_two] at hdet

/-- Sharpness witness: at `a = 1, b = 1` (`a * b = 1`), `twoByTwoLaplacian 1 1` has trivial
(`Subsingleton`) critical group, showing that `a * b ≠ 1` is required for
`intCriticalGroupTwoByTwoLaplacianAddEquivZMod` (since `ZMod 0 = ℤ` is infinite). -/
theorem subsingleton_intCriticalGroup_twoByTwoLaplacian_one_one :
    Subsingleton (twoByTwoLaplacian 1 1).intCriticalGroup :=
  subsingleton_intCriticalGroup_twoByTwoLaplacian_of_mul_eq_one (by decide)

end Witnesses

end Matrix
