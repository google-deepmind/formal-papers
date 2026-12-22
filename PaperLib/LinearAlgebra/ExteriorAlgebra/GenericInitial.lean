module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.InitialSubmodule
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Generic Initial Submodules of Graded Free Exterior Modules

This module develops linear changes of coordinates on exterior algebras and shifted `ℤ`-graded free
exterior modules `ι → ExteriorAlgebra k V`, together with generic initial submodules
`ExteriorAlgebra.genericInitialSubmodule` with respect to an exterior free-module monomial order.

## Main declarations

- Functorial linear change of variables: `ExteriorAlgebra.linearSubst`,
  `ExteriorAlgebra.linearSubstEquiv`, `ExteriorAlgebra.freeLinearSubst`,
  `ExteriorAlgebra.freeLinearSubstEquiv`, `ExteriorAlgebra.freeLinearSubstSubmodule`,
  `ExteriorAlgebra.isHomogeneous_freeLinearSubstSubmodule`,
  `ExteriorAlgebra.finrank_submodule_piece_freeLinearSubstSubmodule`,
  `ExteriorAlgebra.finrank_quotientPiece_freeLinearSubstSubmodule`.
- Exterior minor formula and generic degree matrices: `ExteriorAlgebra.exteriorMinor`,
  `ExteriorAlgebra.repr_linearSubst_basis`, `ExteriorAlgebra.degreeMonomialIndices`,
  `ExteriorAlgebra.genericSubstMatrix`, `ExteriorAlgebra.genericDegreeMatrix`,
  `ExteriorAlgebra.greedyPivotCols`, `ExteriorAlgebra.genericPivotCols`,
  `ExteriorAlgebra.genericInitialSubmodule`,
  `ExteriorAlgebra.isMonomialSubmodule_genericInitialSubmodule`,
  `ExteriorAlgebra.isHomogeneous_genericInitialSubmodule`.
- Zariski-open constancy, uniqueness, and Hilbert-function invariance:
  `ExteriorAlgebra.exists_poly_initialSubmodule_freeLinearSubst_eq_genericInitialSubmodule`,
  `ExteriorAlgebra.exists_matrix_initialSubmodule_eq_genericInitialSubmodule`,
  `ExteriorAlgebra.genericInitialSubmodule_unique`,
  `ExteriorAlgebra.finrank_quotientPiece_genericInitialSubmodule_eq`,
  `ExteriorAlgebra.genericInitialSubmodule_witness_fin_two`.

## References

* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank I:
  Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*,
  arXiv:2609.23605 (2026) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped DirectSum Matrix

namespace ExteriorAlgebra

/-! ### 1. Linear Changes of Variables on Exterior Algebras and Free Modules -/

section LinearSubst

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype κ] [DecidableEq κ]

/-- Functorial linear change of variables on `ExteriorAlgebra R V` induced by a matrix `A` in a
basis `b : Module.Basis κ R V`. -/
@[expose] noncomputable def linearSubst (b : Module.Basis κ R V) (A : Matrix κ κ R) :
    ExteriorAlgebra R V →ₐ[R] ExteriorAlgebra R V :=
  ExteriorAlgebra.map (Matrix.toLin b b A)

/-- Definitional unfolding of `ExteriorAlgebra.linearSubst`. -/
theorem linearSubst_def (b : Module.Basis κ R V) (A : Matrix κ κ R) :
    linearSubst b A = ExteriorAlgebra.map (Matrix.toLin b b A) := rfl

@[simp, grind =] theorem linearSubst_ι (b : Module.Basis κ R V) (A : Matrix κ κ R) (v : V) :
    linearSubst b A (ι R v) = ι R (Matrix.toLin b b A v) :=
  ExteriorAlgebra.map_apply_ι (Matrix.toLin b b A) v

@[grind =] theorem linearSubst_ι_basis (b : Module.Basis κ R V) (A : Matrix κ κ R) (j : κ) :
    linearSubst b A (ι R (b j)) = ∑ r : κ, A r j • ι R (b r) := by
  rw [linearSubst_ι, Matrix.toLin_self, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ map_smul (ι R) (A r j) (b r)

@[simp, grind =] theorem linearSubst_one (b : Module.Basis κ R V) :
    linearSubst b (1 : Matrix κ κ R) = AlgHom.id R (ExteriorAlgebra R V) := by
  rw [linearSubst_def, Matrix.toLin_one, ExteriorAlgebra.map_id]

theorem linearSubst_mul (b : Module.Basis κ R V) (A B : Matrix κ κ R) :
    linearSubst b (A * B) = (linearSubst b A).comp (linearSubst b B) := by
  rw [linearSubst_def, Matrix.toLin_mul b b b A B, ← ExteriorAlgebra.map_comp_map]; rfl

theorem linearSubst_mul_apply (b : Module.Basis κ R V) (A B : Matrix κ κ R)
    (x : ExteriorAlgebra R V) :
    linearSubst b (A * B) x = linearSubst b A (linearSubst b B x) :=
  AlgHom.congr_fun (linearSubst_mul b A B) x

/-- `linearSubst b A` preserves every natural exterior power `⋀[R]^q V`. -/
theorem linearSubst_mem_exteriorPower (b : Module.Basis κ R V) (A : Matrix κ κ R) {q : ℕ}
    {x : ExteriorAlgebra R V} (hx : x ∈ ⋀[R]^q V) :
    linearSubst b A x ∈ ⋀[R]^q V := by
  have h := exteriorPower.coe_map (R := R) (n := q) (Matrix.toLin b b A) ⟨x, hx⟩
  rw [← linearSubst_def] at h
  exact h ▸ (exteriorPower.map q (Matrix.toLin b b A) ⟨x, hx⟩).property

/-- `linearSubst b A` preserves every `ℤ`-graded piece `TauCeti.ExteriorAlgebra.integerGrading`. -/
theorem linearSubst_mem_integerGrading (b : Module.Basis κ R V) (A : Matrix κ κ R) {j : ℤ}
    {x : ExteriorAlgebra R V} (hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading R V j) :
    linearSubst b A x ∈ TauCeti.ExteriorAlgebra.integerGrading R V j := by
  rcases lt_or_ge j 0 with hlt | hge
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hlt, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hge
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hx ⊢
    exact linearSubst_mem_exteriorPower b A hx

/-- Invertible linear change of variables on `ExteriorAlgebra R V` as an `R`-algebra
automorphism. -/
noncomputable def linearSubstEquiv (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) : ExteriorAlgebra R V ≃ₐ[R] ExteriorAlgebra R V :=
  AlgEquiv.ofAlgHom (linearSubst b A) (linearSubst b A⁻¹)
    (by rw [← linearSubst_mul, Matrix.mul_nonsing_inv A hA, linearSubst_one])
    (by rw [← linearSubst_mul, Matrix.nonsing_inv_mul A hA, linearSubst_one])

@[simp, grind =] theorem linearSubstEquiv_apply (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) (x : ExteriorAlgebra R V) :
    linearSubstEquiv b hA x = linearSubst b A x := by rfl

@[simp, grind =] theorem linearSubstEquiv_symm_apply (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) (x : ExteriorAlgebra R V) :
    (linearSubstEquiv b hA).symm x = linearSubst b A⁻¹ x := by rfl

/-- `linearSubstEquiv b hA` preserves the natural grading `⋀[R]^q V` bijectively. -/
theorem linearSubstEquiv_mem_exteriorPower_iff (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) {q : ℕ} {x : ExteriorAlgebra R V} :
    linearSubstEquiv b hA x ∈ ⋀[R]^q V ↔ x ∈ ⋀[R]^q V :=
  ⟨fun hx ↦ by
      have h := linearSubst_mem_exteriorPower b A⁻¹ hx
      rwa [← linearSubstEquiv_symm_apply b hA, AlgEquiv.symm_apply_apply] at h,
    fun hx ↦ linearSubst_mem_exteriorPower b A hx⟩

/-- `linearSubstEquiv b hA` preserves `TauCeti.ExteriorAlgebra.integerGrading R V j` bijectively. -/
theorem linearSubstEquiv_mem_integerGrading_iff (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) {j : ℤ} {x : ExteriorAlgebra R V} :
    linearSubstEquiv b hA x ∈ TauCeti.ExteriorAlgebra.integerGrading R V j ↔
      x ∈ TauCeti.ExteriorAlgebra.integerGrading R V j :=
  ⟨fun hx ↦ by
      have h := linearSubst_mem_integerGrading b A⁻¹ hx
      rwa [← linearSubstEquiv_symm_apply b hA, AlgEquiv.symm_apply_apply] at h,
    fun hx ↦ linearSubst_mem_integerGrading b A hx⟩

/-- Diagonal linear change of variables on the free exterior module `ι → ExteriorAlgebra R V`. -/
noncomputable def freeLinearSubst {ι : Type*} (b : Module.Basis κ R V) (A : Matrix κ κ R) :
    (ι → ExteriorAlgebra R V) →ₗ[R] (ι → ExteriorAlgebra R V) where
  toFun x i := linearSubst b A (x i)
  map_add' x y := funext fun i ↦ map_add (linearSubst b A) (x i) (y i)
  map_smul' r x := funext fun i ↦ map_smul (linearSubst b A) r (x i)

/-- Definitional unfolding of `ExteriorAlgebra.freeLinearSubst`. -/
theorem freeLinearSubst_def {ι : Type*} (b : Module.Basis κ R V) (A : Matrix κ κ R)
    (x : ι → ExteriorAlgebra R V) :
    freeLinearSubst b A x = fun i ↦ linearSubst b A (x i) := by rfl

@[simp, grind =] theorem freeLinearSubst_apply {ι : Type*} (b : Module.Basis κ R V)
    (A : Matrix κ κ R) (x : ι → ExteriorAlgebra R V) (i : ι) :
    freeLinearSubst b A x i = linearSubst b A (x i) := by rfl

@[simp, grind =] theorem freeLinearSubst_one {ι : Type*} (b : Module.Basis κ R V) :
    freeLinearSubst (ι := ι) b (1 : Matrix κ κ R) = LinearMap.id := by
  ext x i; simp

theorem freeLinearSubst_mul {ι : Type*} (b : Module.Basis κ R V) (A B : Matrix κ κ R) :
    freeLinearSubst (ι := ι) b (A * B) = (freeLinearSubst b A).comp (freeLinearSubst b B) := by
  ext x i; exact linearSubst_mul_apply b A B (x i)

theorem freeLinearSubst_smul_ext {ι : Type*} (b : Module.Basis κ R V) (A : Matrix κ κ R)
    (a : ExteriorAlgebra R V) (x : ι → ExteriorAlgebra R V) :
    freeLinearSubst b A (a • x) = linearSubst b A a • freeLinearSubst b A x := by
  ext i; exact map_mul (linearSubst b A) a (x i)

/-- Invertible diagonal linear change of variables on `ι → ExteriorAlgebra R V`. -/
noncomputable def freeLinearSubstEquiv {ι : Type*} (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (hA : IsUnit A.det) : (ι → ExteriorAlgebra R V) ≃ₗ[R] (ι → ExteriorAlgebra R V) :=
  LinearEquiv.ofLinearMap (freeLinearSubst b A) (freeLinearSubst b A⁻¹)
    (by rw [← freeLinearSubst_mul, Matrix.mul_nonsing_inv A hA, freeLinearSubst_one])
    (by rw [← freeLinearSubst_mul, Matrix.nonsing_inv_mul A hA, freeLinearSubst_one])

@[simp, grind =] theorem freeLinearSubstEquiv_apply {ι : Type*} (b : Module.Basis κ R V)
    {A : Matrix κ κ R} (hA : IsUnit A.det) (x : ι → ExteriorAlgebra R V) :
    freeLinearSubstEquiv b hA x = freeLinearSubst b A x := by rfl

@[simp, grind =] theorem freeLinearSubstEquiv_symm_apply {ι : Type*} (b : Module.Basis κ R V)
    {A : Matrix κ κ R} (hA : IsUnit A.det) (x : ι → ExteriorAlgebra R V) :
    (freeLinearSubstEquiv b hA).symm x = freeLinearSubst b A⁻¹ x := by rfl

/-- `freeLinearSubst b A` preserves every graded piece `(freeGrading R V d).piece j`. -/
theorem freeLinearSubst_mem_freeGrading {ι : Type*} [Finite ι] (b : Module.Basis κ R V)
    (A : Matrix κ κ R) (d : ι → ℤ) {j : ℤ} {x : ι → ExteriorAlgebra R V}
    (hx : x ∈ (freeGrading R V d).piece j) :
    freeLinearSubst b A x ∈ (freeGrading R V d).piece j := by
  rw [mem_freeGrading_piece_iff] at hx ⊢
  exact fun i ↦ linearSubst_mem_integerGrading b A (hx i)

/-- Image of an `ExteriorAlgebra R V`-submodule `M ≤ (ι → ExteriorAlgebra R V)` under an
invertible linear change of variables `A`. -/
noncomputable def freeLinearSubstSubmodule {ι : Type*} (b : Module.Basis κ R V) {A : Matrix κ κ R}
    (_hA : IsUnit A.det) (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V) where
  carrier := {x | freeLinearSubst b A⁻¹ x ∈ M}
  zero_mem' := by simp
  add_mem' hx hy := by
    change freeLinearSubst b A⁻¹ (_ + _) ∈ M
    rw [map_add]; exact M.add_mem hx hy
  smul_mem' a x hx := by
    change freeLinearSubst b A⁻¹ (a • x) ∈ M
    rw [freeLinearSubst_smul_ext]; exact M.smul_mem _ hx

/-- Membership characterization of `freeLinearSubstSubmodule` via preimage by `A⁻¹`. -/
theorem mem_freeLinearSubstSubmodule_iff_inv {ι : Type*} (b : Module.Basis κ R V)
    {A : Matrix κ κ R} (hA : IsUnit A.det)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V))
    (x : ι → ExteriorAlgebra R V) :
    x ∈ freeLinearSubstSubmodule b hA M ↔ freeLinearSubst b A⁻¹ x ∈ M := by rfl

/-- Membership characterization of `freeLinearSubstSubmodule` as the image under
`freeLinearSubst b A`. -/
@[simp, grind =] theorem mem_freeLinearSubstSubmodule_iff {ι : Type*} (b : Module.Basis κ R V)
    {A : Matrix κ κ R} (hA : IsUnit A.det)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V))
    (x : ι → ExteriorAlgebra R V) :
    x ∈ freeLinearSubstSubmodule b hA M ↔ ∃ y ∈ M, freeLinearSubst b A y = x := by
  refine ⟨fun hx ↦ ⟨freeLinearSubst b A⁻¹ x, hx, ?_⟩, ?_⟩
  · exact (freeLinearSubstEquiv b hA).apply_symm_apply x
  · rintro ⟨y, hy, rfl⟩
    change freeLinearSubst b A⁻¹ (freeLinearSubst b A y) ∈ M
    rwa [← freeLinearSubstEquiv_apply b hA, ← freeLinearSubstEquiv_symm_apply b hA,
      LinearEquiv.symm_apply_apply]

@[grind =] theorem freeLinearSubst_mem_freeLinearSubstSubmodule_iff {ι : Type*}
    (b : Module.Basis κ R V) {A : Matrix κ κ R} (hA : IsUnit A.det)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V))
    (y : ι → ExteriorAlgebra R V) :
    freeLinearSubst b A y ∈ freeLinearSubstSubmodule b hA M ↔ y ∈ M := by
  rw [mem_freeLinearSubstSubmodule_iff]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ (freeLinearSubstEquiv b hA).injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

@[simp] theorem freeLinearSubstSubmodule_one {ι : Type*} (b : Module.Basis κ R V)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    freeLinearSubstSubmodule b (show IsUnit (1 : Matrix κ κ R).det by simp) M = M := by
  ext x; simp [mem_freeLinearSubstSubmodule_iff]

/-- Invertible linear changes of variables preserve `ℤ`-homogeneity for `freeGrading R V d`. -/
theorem isHomogeneous_freeLinearSubstSubmodule {ι : Type*} [Finite ι] (b : Module.Basis κ R V)
    {A : Matrix κ κ R} (hA : IsUnit A.det) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading R V d).piece M) :
    DirectSum.SetLike.IsHomogeneous (freeGrading R V d).piece
      (freeLinearSubstSubmodule b hA M) := by
  classical
  let G := freeGrading R V d
  have hcomm : ∀ (B : Matrix κ κ R) (z : ι → ExteriorAlgebra R V) (j : ℤ),
      freeLinearSubst b B (DirectSum.decompose G.piece z j : ι → ExteriorAlgebra R V) =
        (DirectSum.decompose G.piece (freeLinearSubst b B z) j : ι → ExteriorAlgebra R V) := by
    intro B z j
    have hsum : freeLinearSubst b B z = ∑ p ∈ (DirectSum.decompose G.piece z).support,
        freeLinearSubst b B (DirectSum.decompose G.piece z p : ι → ExteriorAlgebra R V) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose G.piece z]; rw [map_sum]
    conv_rhs => rw [hsum]
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    by_cases hj : j ∈ (DirectSum.decompose G.piece z).support
    · rw [Finset.sum_eq_single j _ fun hnot ↦ (hnot hj).elim]
      · exact (DirectSum.decompose_of_mem_same G.piece
          (freeLinearSubst_mem_freeGrading b B d
            (DirectSum.decompose G.piece z j).property)).symm
      · intro p _ hpj
        exact DirectSum.decompose_of_mem_ne G.piece
          (freeLinearSubst_mem_freeGrading b B d
            (DirectSum.decompose G.piece z p).property) hpj
    · rw [DFinsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, map_zero, eq_comm]
      refine Finset.sum_eq_zero fun p hp ↦ DirectSum.decompose_of_mem_ne G.piece
        (freeLinearSubst_mem_freeGrading b B d (DirectSum.decompose G.piece z p).property)
        fun h ↦ hj (h ▸ hp)
  intro j x hx
  rw [mem_freeLinearSubstSubmodule_iff_inv] at hx ⊢
  rw [hcomm A⁻¹ x j]; exact hM j hx

end LinearSubst

section LinearSubstHilbert

variable {k V ι κ : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Finite ι] [Fintype κ] [DecidableEq κ]

/-- An invertible linear change of variables preserves the `k`-dimension of every degree-`j`
piece of a homogeneous submodule `M ≤ (ι → ExteriorAlgebra k V)`. -/
theorem finrank_submodule_piece_freeLinearSubstSubmodule (b : Module.Basis κ k V)
    {A : Matrix κ κ k} (hA : IsUnit A.det) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).submodule (freeLinearSubstSubmodule b hA M)
          (isHomogeneous_freeLinearSubstSubmodule b hA d hM)).piece j) =
      Module.finrank k (((freeGrading k V d).submodule M hM).piece j) := by
  let G := freeGrading k V d
  let e : (G.submodule M hM).piece j ≃ₗ[k]
      (G.submodule (freeLinearSubstSubmodule b hA M)
        (isHomogeneous_freeLinearSubstSubmodule b hA d hM)).piece j :=
    { toFun := fun ⟨⟨x, hxM⟩, hxG⟩ ↦
        ⟨⟨freeLinearSubst b A x,
            (freeLinearSubst_mem_freeLinearSubstSubmodule_iff b hA M x).mpr hxM⟩,
          (G.mem_submodule_piece _ _).mpr
            (freeLinearSubst_mem_freeGrading b A d ((G.mem_submodule_piece _ _).mp hxG))⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul _ _ _))
      invFun := fun ⟨⟨y, hyM⟩, hyG⟩ ↦
        ⟨⟨freeLinearSubst b A⁻¹ y, (mem_freeLinearSubstSubmodule_iff_inv b hA M y).mp hyM⟩,
          (G.mem_submodule_piece _ _).mpr
            (freeLinearSubst_mem_freeGrading b A⁻¹ d ((G.mem_submodule_piece _ _).mp hyG))⟩
      left_inv := fun ⟨⟨x, _⟩, _⟩ ↦
        Subtype.ext (Subtype.ext ((freeLinearSubstEquiv b hA).symm_apply_apply x))
      right_inv := fun ⟨⟨y, _⟩, _⟩ ↦
        Subtype.ext (Subtype.ext ((freeLinearSubstEquiv b hA).apply_symm_apply y)) }
  exact e.finrank_eq.symm

/-- An invertible linear change of variables preserves the Hilbert function of `(ι → ExteriorAlgebra
k V) ⧸ M` in every degree `j : ℤ`. -/
theorem finrank_quotientPiece_freeLinearSubstSubmodule (b : Module.Basis κ k V)
    {A : Matrix κ κ k} (hA : IsUnit A.det) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).quotient (freeLinearSubstSubmodule b hA M)
          (isHomogeneous_freeLinearSubstSubmodule b hA d hM)).piece j) =
      Module.finrank k (((freeGrading k V d).quotient M hM).piece j) := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have h1 := finrank_quotient_piece_add_finrank_submodule_piece d
    (freeLinearSubstSubmodule b hA M) (isHomogeneous_freeLinearSubstSubmodule b hA d hM) j
  have h2 := finrank_quotient_piece_add_finrank_submodule_piece d M hM j
  rw [finrank_submodule_piece_freeLinearSubstSubmodule b hA d M hM j] at h1; omega

end LinearSubstHilbert

/-! ### 2. Exterior Power Minor Formula for `linearSubst` -/

section ExteriorMinor

variable {κ : Type*} [LinearOrder κ]

/-- Explicit minor formula for the matrix of `linearSubst b A` in the exterior basis
`b.ExteriorAlgebra`: for `|τ| = |σ| = q`, the `(τ, σ)`-entry is the `q × q` minor of `A` on rows
`τ` and columns `σ` (in strictly increasing order). -/
def exteriorMinor {S : Type*} [CommRing S] (A : Matrix κ κ S) (τ σ : Finset κ) : S :=
  if h : τ.card = σ.card then
    (Matrix.of fun (r c : Fin σ.card) ↦
      A (τ.orderEmbOfFin h r) (σ.orderEmbOfFin rfl c)).det
  else 0

/-- Definitional unfolding of `ExteriorAlgebra.exteriorMinor`. -/
theorem exteriorMinor_def {S : Type*} [CommRing S] (A : Matrix κ κ S) (τ σ : Finset κ) :
    exteriorMinor A τ σ =
      if h : τ.card = σ.card then
        (Matrix.of fun (r c : Fin σ.card) ↦
          A (τ.orderEmbOfFin h r) (σ.orderEmbOfFin rfl c)).det
      else 0 := by rfl

theorem exteriorMinor_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix κ κ S) (τ σ : Finset κ) :
    exteriorMinor (A.map f) τ σ = f (exteriorMinor A τ σ) := by
  rw [exteriorMinor_def, exteriorMinor_def]
  split_ifs with h
  · rw [RingHom.map_det, RingHom.mapMatrix_apply]; rfl
  · rw [map_zero]

theorem exteriorMinor_eq_zero_of_card_ne {S : Type*} [CommRing S] (A : Matrix κ κ S)
    {τ σ : Finset κ} (h : τ.card ≠ σ.card) : exteriorMinor A τ σ = 0 := by
  simp [exteriorMinor_def, h]

/-- Representation of `linearSubst b A (b.ExteriorAlgebra σ)` in the basis `b.ExteriorAlgebra`
equals the `|τ| = |σ|` minor `exteriorMinor A τ σ`. -/
theorem repr_linearSubst_basis {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype κ] (b : Module.Basis κ R V) (A : Matrix κ κ R) (σ τ : Finset κ) :
    b.ExteriorAlgebra.repr (linearSubst b A (b.ExteriorAlgebra σ)) τ = exteriorMinor A τ σ := by
  let q := σ.card
  let σ' : Set.powersetCard κ q := Set.powersetCard.ofCard rfl
  have hmem : linearSubst b A (b.ExteriorAlgebra σ) ∈ ⋀[R]^q V :=
    linearSubst_mem_exteriorPower b A
      (by
        rw [ExteriorAlgebra.basis_apply_ofCard b (n := q) rfl]
        exact ExteriorAlgebra.ιMulti_range R q ⟨_, rfl⟩)
  have hdecomp : linearSubst b A (b.ExteriorAlgebra σ) =
      ∑ s ∈ ((b.exteriorPower q).repr ⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩).support,
        ((b.exteriorPower q).repr ⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩ s) •
          b.ExteriorAlgebra s.val := by
    have h0 := congrArg (⋀[R]^q V).subtype
      ((b.exteriorPower q).linearCombination_repr
        ⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h0
    refine h0.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [Submodule.coe_subtype, SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
  by_cases hcard : τ.card = σ.card
  · let τ' : Set.powersetCard κ q := Set.powersetCard.ofCard hcard
    have hcoeff : b.ExteriorAlgebra.repr (linearSubst b A (b.ExteriorAlgebra σ)) τ =
        (b.exteriorPower q).repr ⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩ τ' := by
      conv_lhs => rw [hdecomp]
      rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
      by_cases hτ' : τ' ∈
          ((b.exteriorPower q).repr ⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩).support
      · rw [Finset.sum_eq_single τ']
        · simp [FunLike.evalAddMonoidHom_apply, Module.Basis.repr_self, τ']
        · intro s _ hs
          have hne : τ ≠ s.val := fun heq ↦ hs (Subtype.ext heq.symm)
          rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hne, smul_zero]
        · intro hnot; exact (hnot hτ').elim
      · rw [Finsupp.notMem_support_iff.mp hτ']
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne : τ ≠ s.val := fun heq ↦ hτ' ((Subtype.ext heq.symm : s = τ') ▸ hs)
        rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne, smul_zero]
    rw [hcoeff, exteriorPower.basis_repr_apply]
    have hsub : (⟨linearSubst b A (b.ExteriorAlgebra σ), hmem⟩ : ⋀[R]^q V) =
        exteriorPower.ιMulti R q (fun i ↦ Matrix.toLin b b A (b (σ.orderEmbOfFin rfl i))) := by
      apply Subtype.ext; change linearSubst b A (b.ExteriorAlgebra σ) = _
      rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.basis_apply_ofCard b (n := q) rfl]
      change linearSubst b A
        (ExteriorAlgebra.ιMulti R q (b ∘ Set.powersetCard.ofFinEmbEquiv.symm σ')) = _
      rw [linearSubst_def, ExteriorAlgebra.map_apply_ιMulti]; rfl
    rw [hsub, exteriorPower.ιMultiDual_apply_ιMulti, exteriorMinor_def]
    rw [show (if h : τ.card = σ.card then
          (Matrix.of fun (r c : Fin σ.card) ↦
            A (τ.orderEmbOfFin h r) (σ.orderEmbOfFin rfl c)).det
        else 0) = (Matrix.of fun (r c : Fin σ.card) ↦
          A (τ.orderEmbOfFin hcard r) (σ.orderEmbOfFin rfl c)).det from by simp [hcard]]
    rw [← Matrix.det_transpose]
    congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Module.Basis.coord_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rw [Matrix.toLin_self, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    rw [Finset.sum_eq_single (τ.orderEmbOfFin hcard i)]
    · simp [FunLike.evalAddMonoidHom_apply, Module.Basis.repr_self, τ']
    · intro r _ hr
      have hr' : τ'.val.orderEmbOfFin τ'.prop i ≠ r := hr.symm
      rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hr', smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [exteriorMinor_eq_zero_of_card_ne A hcard]
    have hsum : linearSubst b A (b.ExteriorAlgebra σ) ∈
        Submodule.span R (b.ExteriorAlgebra '' Set.powersetCard κ q) := by
      rw [hdecomp]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.val, s.property, rfl⟩)
    by_contra hne
    exact hcard ((b.ExteriorAlgebra.mem_span_image.mp hsum) (Finsupp.mem_support_iff.mpr hne))

/-- Expansion of the `(i, τ)`-coordinate of `freeLinearSubst b A x` as a linear combination of the
exterior minors of `A`. -/
theorem freeBasis_repr_freeLinearSubst {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Finite ι] [Fintype κ] (b : Module.Basis κ R V) (A : Matrix κ κ R)
    (x : ι → ExteriorAlgebra R V) (i : ι) (τ : Finset κ) :
    (freeBasis b).repr (freeLinearSubst b A x) (i, τ) =
      ∑ σ : Finset κ, b.ExteriorAlgebra.repr (x i) σ * exteriorMinor A τ σ := by
  rw [freeBasis_repr_apply, freeLinearSubst_apply]
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (x i)]
  rw [map_sum, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, smul_eq_mul,
    repr_linearSubst_basis]

end ExteriorMinor

/-! ### 3. Greedy Descending Pivot Columns for Finite-Ordered Matrices -/

section GreedyPivots

variable {α β K : Type*} [Field K]

/-- Greedy descending pivot column set of a matrix `B : Matrix α β K` relative to a linear order
`ord` on `β`: column `c` is a pivot iff `B.col c` does not lie in the `K`-span of all strictly
`ord`-larger columns `{B.col c' | c < c'}`. -/
noncomputable def greedyPivotCols [Fintype β] (ord : LinearOrder β) (B : Matrix α β K) :
    Finset β :=
  @Finset.filter _
    (fun c : β ↦ B.col c ∉ Submodule.span K (B.col '' {c' : β | ord.lt c c'}))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `ExteriorAlgebra.greedyPivotCols`. -/
theorem greedyPivotCols_def [Fintype β] (ord : LinearOrder β) (B : Matrix α β K) :
    greedyPivotCols ord B =
      @Finset.filter _
        (fun c : β ↦ B.col c ∉ Submodule.span K (B.col '' {c' : β | ord.lt c c'}))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =] theorem mem_greedyPivotCols [Fintype β] (ord : LinearOrder β) (B : Matrix α β K)
    (c : β) :
    c ∈ greedyPivotCols ord B ↔
      B.col c ∉ Submodule.span K (B.col '' {c' : β | ord.lt c c'}) := by
  simp only [greedyPivotCols_def, Finset.mem_filter, Finset.mem_univ, true_and]

private def FinsetLexLt (ord : LinearOrder β) (S T : Finset β) : Prop :=
  ∃ γ ∈ T, γ ∉ S ∧ ∀ δ, ord.lt γ δ → (δ ∈ S ↔ δ ∈ T)

private theorem finsetLexLt_asymm {ord : LinearOrder β} {S T : Finset β}
    (h : FinsetLexLt ord S T) : ¬ FinsetLexLt ord T S := by
  let _ := ord
  rintro ⟨γ₂, hγ₂S, hγ₂T, h2⟩; obtain ⟨γ₁, hγ₁T, hγ₁S, h1⟩ := h
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · exact hγ₂T ((h1 γ₂ hlt).mp hγ₂S)
  · exact hγ₁S hγ₂S
  · exact hγ₁S ((h2 γ₁ hgt).mp hγ₁T)

private theorem finsetLexLt_trichotomous (ord : LinearOrder β) (S T : Finset β) :
    FinsetLexLt ord S T ∨ S = T ∨ FinsetLexLt ord T S := by
  classical
  let _ := ord
  by_cases hST : S = T
  · exact Or.inr (Or.inl hST)
  · have hne : (symmDiff S T).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun h ↦ hST (symmDiff_eq_bot.mp h)
    obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image (symmDiff S T) id hne
    have hagree : ∀ δ, ord.lt γ δ → (δ ∈ S ↔ δ ∈ T) := fun δ hδ ↦ by
      by_contra hiff
      exact not_le_of_gt hδ (hmax δ (by rw [Finset.mem_symmDiff]; tauto))
    rcases Finset.mem_symmDiff.mp hγ with ⟨hγS, hγT⟩ | ⟨hγT, hγS⟩
    · exact Or.inr (Or.inr ⟨γ, hγS, hγT, fun δ hδ ↦ (hagree δ hδ).symm⟩)
    · exact Or.inl ⟨γ, hγT, hγS, hagree⟩

private theorem col_mem_span_greedyPivotCols_pred [Fintype β] (ord : LinearOrder β)
    (B : Matrix α β K) (P : β → Prop) (hP : ∀ c₁ c₂, P c₁ → ord.lt c₁ c₂ → P c₂) :
    ∀ c : β, P c → B.col c ∈ Submodule.span K (B.col '' {δ | δ ∈ greedyPivotCols ord B ∧ P δ}) := by
  let _ := ord
  have hwf : WellFounded (fun a b : β ↦ ord.lt b a) :=
    Finite.wellFounded_of_trans_of_irrefl _
  intro c; induction c using hwf.induction with
  | h c ih =>
    intro hcP
    by_cases hc : c ∈ greedyPivotCols ord B
    · exact Submodule.subset_span ⟨c, ⟨hc, hcP⟩, rfl⟩
    · rw [mem_greedyPivotCols, not_not] at hc
      exact Submodule.span_le.mpr
        (by rintro _ ⟨c', hc', rfl⟩; exact ih c' hc' (hP c c' hcP hc')) hc

/-- The columns of `B` indexed by `greedyPivotCols ord B` are linearly independent over `K`. -/
theorem linearIndependent_cols_greedyPivotCols [Fintype β] (ord : LinearOrder β)
    (B : Matrix α β K) :
    LinearIndependent K (fun c : greedyPivotCols ord B ↦ B.col c.val) := by
  classical
  let _ := ord
  rw [Fintype.linearIndependent_iff]; intro v hv; by_contra hne
  have hsupp : (Finset.univ.filter fun c : greedyPivotCols ord B ↦ v c ≠ 0).Nonempty := by
    obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by by_contra h; push Not at h; exact hne h
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  obtain ⟨c₀, hc₀mem, hc₀min⟩ :=
    Finset.exists_min_image _ (fun c : greedyPivotCols ord B ↦ c.val) hsupp
  have hvc₀ : v c₀ ≠ 0 := (Finset.mem_filter.mp hc₀mem).2
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun c : greedyPivotCols ord B ↦ v c • B.col c.val) (Finset.mem_univ c₀)).trans hv
  have hcol :
      B.col c₀.val = ∑ c ∈ Finset.univ.erase c₀, (-(v c₀)⁻¹ * v c) • B.col c.val := by
    have h2 := congrArg ((v c₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
    rw [smul_smul, inv_mul_cancel₀ hvc₀, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h2
    exact h2.trans (Finset.sum_congr rfl fun c _ ↦ by rw [smul_smul, neg_mul, neg_smul])
  refine (mem_greedyPivotCols ord B c₀.val).mp c₀.property
    (hcol ▸ Submodule.sum_mem _ fun c hc ↦ ?_)
  by_cases hvc : v c = 0
  · simp [hvc]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.val, ?_, rfl⟩)
    exact lt_of_le_of_ne (hc₀min c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩)) fun heq ↦
      (Finset.mem_erase.mp hc).1 (Subtype.ext heq).symm

/-- The number of greedy pivot columns equals `B.rank`. -/
theorem card_greedyPivotCols [Fintype β] (ord : LinearOrder β) (B : Matrix α β K) :
    (greedyPivotCols ord B).card = B.rank := by
  have hspan : Submodule.span K (Set.range fun c : greedyPivotCols ord B ↦ B.col c.val) =
      Submodule.span K (Set.range B.col) :=
    le_antisymm (Submodule.span_mono fun _ ⟨c, h⟩ ↦ ⟨c.val, h⟩)
      (Submodule.span_le.mpr fun _ ⟨c, h⟩ ↦ h ▸ Submodule.span_mono
        (by rintro _ ⟨δ, ⟨hδ, _⟩, rfl⟩; exact ⟨⟨δ, hδ⟩, rfl⟩)
        (col_mem_span_greedyPivotCols_pred ord B (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) c trivial))
  rw [← Matrix.finrank_span_range_col, ← hspan,
    finrank_span_eq_card (linearIndependent_cols_greedyPivotCols ord B), Fintype.card_coe]

private theorem finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent [Fintype β]
    (ord : LinearOrder β) (B : Matrix α β K) {S : Finset β}
    (hS : LinearIndependent K (fun c : S ↦ B.col c.val)) :
    FinsetLexLt ord S (greedyPivotCols ord B) ∨ S = greedyPivotCols ord B := by
  let _ := ord
  rcases finsetLexLt_trichotomous ord S (greedyPivotCols ord B) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    obtain ⟨γ, hγS, hγP, hagree⟩ := hgt
    rw [mem_greedyPivotCols, not_not] at hγP
    have hspan_gt := Submodule.span_le.mpr (by
      rintro _ ⟨c', hc', rfl⟩
      exact col_mem_span_greedyPivotCols_pred ord B (fun δ ↦ ord.lt γ δ)
        (fun _ _ h1 h2 ↦ h1.trans h2) c' hc') hγP
    have hsub : B.col '' {δ | δ ∈ greedyPivotCols ord B ∧ ord.lt γ δ} ⊆
        (fun c : S ↦ B.col c.val) '' (Set.univ \ ({⟨γ, hγS⟩} : Set S)) := by
      rintro _ ⟨δ, ⟨hδP, hlt⟩, rfl⟩
      have hδS : δ ∈ S := (hagree δ hlt).mp hδP
      refine ⟨⟨δ, hδS⟩, ⟨Set.mem_univ _, fun h ↦ ?_⟩, rfl⟩
      have hEq : δ = γ := congrArg Subtype.val h
      exact lt_irrefl γ (hEq ▸ hlt)
    exact (linearIndependent_iff_notMem_span.mp hS ⟨γ, hγS⟩) (Submodule.span_mono hsub hspan_gt)

private theorem exists_minor_ne_zero_iff_linearIndependent_cols [Finite α] [DecidableEq β]
    (B : Matrix α β K) (S : Finset β) :
    (∃ rowIdx : S → α, (B.submatrix rowIdx (Subtype.val : S → β)).det ≠ 0) ↔
      LinearIndependent K (fun j : S ↦ B.col j.val) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  refine ⟨fun ⟨rowIdx, hdet⟩ ↦
      (Matrix.linearIndependent_cols_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet))).of_comp
          (LinearMap.funLeft K K rowIdx),
    fun hli ↦ ?_⟩
  let M : Matrix α S K := B.submatrix id Subtype.val
  have hspan_top : Submodule.span K (Set.range M.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_span_range_row,
        ← Matrix.finrank_span_range_col]
      exact finrank_span_eq_card hli
  obtain ⟨R, hRsub, hRspan, hRli⟩ := exists_linearIndependent K (Set.range M.row)
  let _ : Fintype R := (Set.Finite.subset (Set.finite_range M.row) hRsub).fintype
  have hRcard : Fintype.card R = Fintype.card S := by
    have h1 : Module.finrank K (Submodule.span K R) = Fintype.card R := by
      rw [← finrank_span_eq_card hRli, Subtype.range_coe]
    rw [hRspan, hspan_top, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : S ≃ R := Fintype.equivOfCardEq hRcard.symm
  choose rowIdx hrowIdx using fun s : S ↦ hRsub (e s).property
  refine ⟨rowIdx, ?_⟩
  have hrows_li : LinearIndependent K (B.submatrix rowIdx (Subtype.val : S → β)).row := by
    have heq : (B.submatrix rowIdx (Subtype.val : S → β)).row = fun s : S ↦ (e s).val := by
      ext s j; simpa [M, Matrix.row_apply] using congrFun (hrowIdx s) j
    exact heq ▸ hRli.comp e e.injective
  have hrank : (B.submatrix rowIdx (Subtype.val : S → β)).rank = Fintype.card S := by
    rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hrows_li]
  have hker : LinearMap.ker (B.submatrix rowIdx (Subtype.val : S → β)).mulVecLin = ⊥ := by
    have htop : LinearMap.range (B.submatrix rowIdx (Subtype.val : S → β)).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin]; exact hrank
    have h := LinearMap.finrank_range_add_finrank_ker
      (B.submatrix rowIdx (Subtype.val : S → β)).mulVecLin
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hbi : Function.Bijective (B.submatrix rowIdx (Subtype.val : S → β)).mulVecLin := by
    have hinj := LinearMap.ker_eq_bot.mp hker
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eqv := LinearEquiv.ofBijective _ hbi
  let N : Matrix S S K := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hMN : B.submatrix rowIdx (Subtype.val : S → β) * N = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext; intro v; exact eqv.apply_symm_apply v
  exact Matrix.det_ne_zero_of_right_inverse hMN

private theorem det_submatrix_map {R₁ R₂ γ : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype γ] [DecidableEq γ] (f : R₁ →+* R₂) (M : Matrix α β R₁) (r : γ → α) (c : γ → β) :
    ((M.map f).submatrix r c).det = f (M.submatrix r c).det := by
  change ((M.submatrix r c).map f).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]

private theorem exists_minor_ne_zero_generic_greedyPivotCols [Finite α] [Fintype β] [DecidableEq β]
    {σ : Type*} (ord : LinearOrder β) (B_gen : Matrix α β (MvPolynomial σ K)) :
    let F := FractionRing (MvPolynomial σ K)
    let S := greedyPivotCols ord (B_gen.map (algebraMap (MvPolynomial σ K) F))
    ∃ rowIdx : S → α, (B_gen.submatrix rowIdx (Subtype.val : S → β)).det ≠ 0 := by
  intro F S
  obtain ⟨rowIdx, hdet⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols _ S).mpr
    (linearIndependent_cols_greedyPivotCols ord (B_gen.map (algebraMap (MvPolynomial σ K) F)))
  exact ⟨rowIdx, fun h0 ↦ hdet (by rw [det_submatrix_map, h0, map_zero])⟩

private theorem greedyPivotCols_map_aeval_eq_iff [Finite α] [Fintype β] [DecidableEq β]
    {σ : Type*} (ord : LinearOrder β) (B_gen : Matrix α β (MvPolynomial σ K)) (ev : σ → K) :
    let F := FractionRing (MvPolynomial σ K)
    let S := greedyPivotCols ord (B_gen.map (algebraMap (MvPolynomial σ K) F))
    greedyPivotCols ord (B_gen.map (aeval ev)) = S ↔
      ∃ rowIdx : S → α, aeval ev (B_gen.submatrix rowIdx (Subtype.val : S → β)).det ≠ 0 := by
  intro F S
  let B_F := B_gen.map (algebraMap (MvPolynomial σ K) F)
  let B_ev := B_gen.map (aeval ev)
  refine ⟨fun heq ↦ ?_, fun ⟨rowIdx, hne⟩ ↦ ?_⟩
  · obtain ⟨r, hdet⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_ev S).mpr
      (heq ▸ linearIndependent_cols_greedyPivotCols ord B_ev)
    exact ⟨r, (det_submatrix_map (aeval ev).toRingHom B_gen r Subtype.val) ▸ hdet⟩
  · have hle1 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent ord B_ev <|
      (exists_minor_ne_zero_iff_linearIndependent_cols B_ev S).mp
        ⟨rowIdx, by
          rw [show B_ev = B_gen.map (aeval ev).toRingHom from rfl, det_submatrix_map]; exact hne⟩
    let T := greedyPivotCols ord B_ev
    obtain ⟨rT, hrT⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_ev T).mpr
      (linearIndependent_cols_greedyPivotCols ord B_ev)
    have hpoly_ne : (B_gen.submatrix rT (Subtype.val : T → β)).det ≠ 0 := fun h0 ↦
      hrT (by
        rw [show B_ev = B_gen.map (aeval ev).toRingHom from rfl, det_submatrix_map, h0]; simp)
    have hT_det_F : (B_F.submatrix rT (Subtype.val : T → β)).det ≠ 0 := fun h0 ↦
      hpoly_ne (IsFractionRing.injective (MvPolynomial σ K) F <| by
        rw [← det_submatrix_map (algebraMap (MvPolynomial σ K) F) B_gen rT Subtype.val, h0]; simp)
    have hle2 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent ord B_F
      ((exists_minor_ne_zero_iff_linearIndependent_cols B_F T).mp ⟨rT, hT_det_F⟩)
    rcases hle1 with hlt1 | heq1
    · rcases hle2 with hlt2 | heq2
      · exact False.elim (finsetLexLt_asymm hlt1 hlt2)
      · exact heq2
    · exact heq1.symm

end GreedyPivots

/-! ### 4. Generic Initial Submodules, Zariski-Open Constancy, and Hilbert Function -/

section GenericInitialSubmodule

variable {k V ι κ : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Finite type of free-module monomial indices `(i, τ)` of degree `j` under shift `d : ι → ℤ`. -/
abbrev degreeMonomialIndices (κ : Type*) {ι : Type*} (d : ι → ℤ) (j : ℤ) :=
  {p : ι × Finset κ // d p.1 + (p.2.card : ℤ) = j}

/-- Linear order on `degreeMonomialIndices κ d j` induced by an exterior free-module monomial
order `m`. -/
@[instance_reducible]
def degreeMonomialOrder [DecidableEq κ] (m : ExteriorFreeMonomialOrder κ ι) (d : ι → ℤ) (j : ℤ) :
    LinearOrder (degreeMonomialIndices κ d j) :=
  let _ := m.ord
  LinearOrder.lift' Subtype.val Subtype.val_injective

/-- The generic `κ × κ` matrix of indeterminates `X (r, c)` over `MvPolynomial (κ × κ) k`. -/
noncomputable def genericSubstMatrix (κ k : Type*) [CommSemiring k] :
    Matrix κ κ (MvPolynomial (κ × κ) k) :=
  Matrix.of fun r c ↦ X (r, c)

/-- Definitional unfolding of `ExteriorAlgebra.genericSubstMatrix`. -/
theorem genericSubstMatrix_def (κ k : Type*) [CommSemiring k] :
    genericSubstMatrix κ k = Matrix.of fun r c ↦ X (r, c) := by rfl

@[simp, grind =] theorem genericSubstMatrix_apply (κ k : Type*) [CommSemiring k] (r c : κ) :
    genericSubstMatrix κ k r c = X (r, c) := by rfl

private theorem genericSubstMatrix_map_aeval (A : Matrix κ κ k) :
    (genericSubstMatrix κ k).map (aeval (Function.uncurry A)) = A := by
  ext r c; simp [Function.uncurry]

private theorem det_genericSubstMatrix_ne_zero [Fintype κ] [DecidableEq κ] :
    (genericSubstMatrix κ k).det ≠ 0 := fun h0 ↦ by
  let ev1 : MvPolynomial (κ × κ) k →ₐ[k] k :=
    aeval (Function.uncurry (1 : Matrix κ κ k))
  have h2 : ev1 (genericSubstMatrix κ k).det = 1 := by
    change ev1.toRingHom (genericSubstMatrix κ k).det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change ((genericSubstMatrix κ k).map ev1).det = 1
    rw [genericSubstMatrix_map_aeval, Matrix.det_one]
  exact one_ne_zero (h2.symm.trans (by rw [h0, map_zero]))

/-- Degree-`j` `k`-submodule `M ∩ F_j` of a submodule `M ≤ (ι → ExteriorAlgebra k V)`. -/
noncomputable def submoduleDegreePiece [Finite ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    Submodule k (ι → ExteriorAlgebra k V) :=
  M.restrictScalars k ⊓ (freeGrading k V d).piece j

/-- Definitional unfolding of `ExteriorAlgebra.submoduleDegreePiece`. -/
theorem submoduleDegreePiece_def [Finite ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    submoduleDegreePiece d M j = M.restrictScalars k ⊓ (freeGrading k V d).piece j := by rfl

@[simp, grind =] theorem mem_submoduleDegreePiece [Finite ι] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ)
    (x : ι → ExteriorAlgebra k V) :
    x ∈ submoduleDegreePiece d M j ↔ x ∈ M ∧ x ∈ (freeGrading k V d).piece j := Iff.rfl

/-- Over a field `k` and finite-dimensional `V`, every `submoduleDegreePiece d M j` is
finite-dimensional over `k`. -/
instance instFinite_submoduleDegreePiece [Finite ι] [Module.Finite k V] (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    Module.Finite k (submoduleDegreePiece d M j) :=
  Module.Finite.of_injective
    (LinearMap.codRestrict ((freeGrading k V d).piece j) (Submodule.subtype _)
      fun x ↦ x.property.2)
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (freeGrading k V d).piece j → _) h)

/-- Generic degree-`j` coefficient matrix of `M` under the generic linear change of coordinates
`genericSubstMatrix κ k`, indexed by a basis of `submoduleDegreePiece d M j` and
`degreeMonomialIndices κ d j`. -/
noncomputable def genericDegreeMatrix [Finite ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    Matrix (Fin (Module.finrank k (submoduleDegreePiece d M j)))
      (degreeMonomialIndices κ d j) (MvPolynomial (κ × κ) k) :=
  let _ : Module.Finite k V := Module.Finite.of_basis b
  let bm := Module.finBasis k (submoduleDegreePiece d M j)
  Matrix.of fun r p ↦
    ∑ σ : Finset κ,
      C (b.ExteriorAlgebra.repr ((bm r : ι → ExteriorAlgebra k V) p.val.1) σ) *
        exteriorMinor (genericSubstMatrix κ k) p.val.2 σ

/-- Definitional unfolding of `ExteriorAlgebra.genericDegreeMatrix`. -/
theorem genericDegreeMatrix_def [Finite ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    let _ : Module.Finite k V := Module.Finite.of_basis b
    genericDegreeMatrix b d M j =
      Matrix.of fun r p ↦
        ∑ σ : Finset κ,
          C (b.ExteriorAlgebra.repr
              ((Module.finBasis k (submoduleDegreePiece d M j) r :
                ι → ExteriorAlgebra k V) p.val.1)
              σ) *
            exteriorMinor (genericSubstMatrix κ k) p.val.2 σ := by rfl

@[simp] theorem genericDegreeMatrix_apply [Finite ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ)
    (r : Fin (Module.finrank k (submoduleDegreePiece d M j)))
    (p : degreeMonomialIndices κ d j) :
    let _ : Module.Finite k V := Module.Finite.of_basis b
    genericDegreeMatrix b d M j r p =
      ∑ σ : Finset κ,
        C (b.ExteriorAlgebra.repr
            ((Module.finBasis k (submoduleDegreePiece d M j) r :
              ι → ExteriorAlgebra k V) p.val.1)
            σ) *
          exteriorMinor (genericSubstMatrix κ k) p.val.2 σ := by rfl

/-- Specialization of `genericDegreeMatrix b d M j` at `A : Matrix κ κ k` computes the basis
coefficients of `freeLinearSubst b A` applied to the basis of `submoduleDegreePiece d M j`. -/
theorem genericDegreeMatrix_map_aeval [Finite ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) (A : Matrix κ κ k) :
    let _ : Module.Finite k V := Module.Finite.of_basis b
    (genericDegreeMatrix b d M j).map (aeval (Function.uncurry A)) =
      Matrix.of fun r (p : degreeMonomialIndices κ d j) ↦
        (freeBasis b).repr
          (freeLinearSubst b A
            (Module.finBasis k (submoduleDegreePiece d M j) r : ι → ExteriorAlgebra k V))
          p.val := by
  let _ : Module.Finite k V := Module.Finite.of_basis b
  let ev : MvPolynomial (κ × κ) k →+* k := (aeval (Function.uncurry A)).toRingHom
  have hmap : (genericSubstMatrix κ k).map ev = A := genericSubstMatrix_map_aeval A
  ext r p
  rw [Matrix.map_apply, Matrix.of_apply, genericDegreeMatrix_apply, map_sum,
    freeBasis_repr_freeLinearSubst]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  exact (exteriorMinor_map ev (genericSubstMatrix κ k) p.val.2 σ).symm.trans (by rw [hmap])

/-- Generic pivot column set in degree `j` computed over
`FractionRing (MvPolynomial (κ × κ) k)`. -/
noncomputable def genericPivotCols [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    Finset (degreeMonomialIndices κ d j) :=
  greedyPivotCols (degreeMonomialOrder m d j)
    ((genericDegreeMatrix b d M j).map
      (algebraMap (MvPolynomial (κ × κ) k) (FractionRing (MvPolynomial (κ × κ) k))))

/-- Definitional unfolding of `ExteriorAlgebra.genericPivotCols`. -/
theorem genericPivotCols_def [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) (j : ℤ) :
    genericPivotCols m b d M j =
      greedyPivotCols (degreeMonomialOrder m d j)
        ((genericDegreeMatrix b d M j).map
          (algebraMap (MvPolynomial (κ × κ) k) (FractionRing (MvPolynomial (κ × κ) k)))) := by rfl

/-- The **generic initial submodule** of `M ≤ (ι → ExteriorAlgebra k V)` with respect to the
exterior free-module monomial order `m`, basis `b`, and grading shift `d`: the `ExteriorAlgebra k
V`-submodule generated by all generic pivot basis monomials across all degrees `j : ℤ`. -/
noncomputable def genericInitialSubmodule [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V) :=
  Submodule.span (ExteriorAlgebra k V)
    (freeBasis b '' (⋃ j : ℤ, Subtype.val '' (genericPivotCols m b d M j :
      Set (degreeMonomialIndices κ d j))))

/-- Definitional unfolding of `ExteriorAlgebra.genericInitialSubmodule`. -/
theorem genericInitialSubmodule_def [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    genericInitialSubmodule m b d M =
      Submodule.span (ExteriorAlgebra k V)
        (freeBasis b '' (⋃ j : ℤ, Subtype.val '' (genericPivotCols m b d M j :
          Set (degreeMonomialIndices κ d j)))) := by rfl

/-- `genericInitialSubmodule m b d M` is a monomial submodule relative to `b`. -/
theorem isMonomialSubmodule_genericInitialSubmodule [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    IsMonomialSubmodule b (genericInitialSubmodule m b d M) := by
  rw [genericInitialSubmodule_def]; exact isMonomialSubmodule_span_freeBasis_image b _

/-- `genericInitialSubmodule m b d M` is `ℤ`-homogeneous for `freeGrading k V d`. -/
theorem isHomogeneous_genericInitialSubmodule [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece
      (genericInitialSubmodule m b d M) :=
  (isMonomialSubmodule_genericInitialSubmodule m b d M).isHomogeneous d

private lemma degree_eq_of_mem_freeGrading_piece_repr [Finite ι] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ) {j : ℤ} {x : ι → ExteriorAlgebra k V}
    (hx : x ∈ (freeGrading k V d).piece j) {p : ι × Finset κ}
    (hp : (freeBasis b).repr x p ≠ 0) : d p.1 + (p.2.card : ℤ) = j := by
  have hp' : b.ExteriorAlgebra.repr (x p.1) p.2 ≠ 0 := by
    rwa [← freeBasis_repr_apply b x p.1 p.2]
  have hxi : x p.1 ∈ TauCeti.ExteriorAlgebra.integerGrading k V (j - d p.1) :=
    (mem_freeGrading_piece_iff d j x).mp hx p.1
  rcases lt_or_ge (j - d p.1) 0 with hlt | hge
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hlt, Submodule.mem_bot] at hxi
    exact absurd (by rw [hxi, map_zero, zero_apply]) hp'
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
    rw [hn, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hxi
    have hsupp : p.2 ∈ (b.ExteriorAlgebra.repr (x p.1)).support :=
      Finsupp.mem_support_iff.mpr hp'
    have hsum : x p.1 = ((b.exteriorPower n).repr ⟨x p.1, hxi⟩).sum
        fun s r ↦ r • b.ExteriorAlgebra s.val := by
      have hs := congrArg (⋀[k]^n V).subtype
        ((b.exteriorPower n).linearCombination_repr ⟨x p.1, hxi⟩).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hs
      refine hs.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [Submodule.coe_subtype, SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
    have hmem_span : x p.1 ∈ Submodule.span k (b.ExteriorAlgebra '' Set.powersetCard κ n) := by
      rw [hsum, Finsupp.sum]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.val, s.property, rfl⟩)
    have hcard : p.2.card = n := (b.ExteriorAlgebra.mem_span_image.mp hmem_span) hsupp
    omega

private lemma repr_decompose_freeGrading_eq' [Finite ι] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ) (x : ι → ExteriorAlgebra k V) (j : ℤ)
    {p : ι × Finset κ} (hp : d p.1 + (p.2.card : ℤ) = j) :
    (freeBasis b).repr (DirectSum.decompose (freeGrading k V d).piece x j :
      ι → ExteriorAlgebra k V) p = (freeBasis b).repr x p := by
  classical
  let G := freeGrading k V d
  have hsum : (freeBasis b).repr x p = ∑ j' ∈ (DirectSum.decompose G.piece x).support,
      (freeBasis b).repr (DirectSum.decompose G.piece x j' : ι → ExteriorAlgebra k V) p := by
    conv_lhs => rw [← DirectSum.sum_support_decompose G.piece x]
    rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]; rfl
  rw [hsum]; by_cases hj : j ∈ (DirectSum.decompose G.piece x).support
  · rw [Finset.sum_eq_single j _ fun hnot ↦ (hnot hj).elim]; intro j' _ hj'; by_contra hne0
    exact hj' ((degree_eq_of_mem_freeGrading_piece_repr b d
      (DirectSum.decompose G.piece x j').property hne0).symm.trans hp)
  · rw [DFinsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, map_zero,
      zero_apply, eq_comm]
    refine Finset.sum_eq_zero fun j' hj' ↦ ?_; by_contra hne0
    exact hj ((degree_eq_of_mem_freeGrading_piece_repr b d
      (DirectSum.decompose G.piece x j').property hne0).symm.trans hp ▸ hj')

private lemma eq_sum_degreeMonomialIndices [Fintype ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ) {j : ℤ} {x : ι → ExteriorAlgebra k V}
    (hx : x ∈ (freeGrading k V d).piece j) :
    x = ∑ p : degreeMonomialIndices κ d j, (freeBasis b).repr x p.val • freeBasis b p.val := by
  classical
  apply (freeBasis b).repr.injective; ext q
  conv_rhs => rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  by_cases hq : d q.1 + (q.2.card : ℤ) = j
  · let q' : degreeMonomialIndices κ d j := ⟨q, hq⟩
    rw [Finset.sum_eq_single q']
    · simp [FunLike.evalAddMonoidHom_apply, Module.Basis.repr_self, q']
    · intro p _ hp
      have hne : q ≠ p.val := fun heq ↦ hp (Subtype.ext heq.symm)
      rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · have hq0 : (freeBasis b).repr x q = 0 := by
      by_contra hne; exact hq (degree_eq_of_mem_freeGrading_piece_repr b d hx hne)
    rw [hq0, eq_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : q ≠ p.val := fun heq ↦ hq (heq.symm ▸ p.property)
    rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne, smul_zero]

private lemma mem_initialSubmodule_freeBasis_iff_exists_homogeneous [Finite ι] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M)
    {j : ℤ} (p : degreeMonomialIndices κ d j) :
    freeBasis b p.val ∈ initialSubmodule m b M ↔
      ∃ (x : ι → ExteriorAlgebra k V) (_ : x ∈ submoduleDegreePiece d M j) (hx : x ≠ 0),
        leadingMonomial m b x hx = p.val := by
  classical
  let G := freeGrading k V d
  rw [mem_initialSubmodule_iff, (freeBasis b).mem_span_image]
  constructor
  · intro h
    have hsupp : p.val ∈ ((freeBasis b).repr (freeBasis b p.val)).support := by
      rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨x, hxM, hxne, hlm⟩ := h hsupp
    let xj := (DirectSum.decompose G.piece x j : ι → ExteriorAlgebra k V)
    have hxjG : xj ∈ G.piece j := (DirectSum.decompose G.piece x j).property
    have hrepr_xj : (freeBasis b).repr xj p.val = (freeBasis b).repr x p.val :=
      repr_decompose_freeGrading_eq' b d x j p.property
    have hxj_ne : xj ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, zero_apply] at hrepr_xj
      exact (hlm ▸ repr_leadingMonomial_ne_zero m b hxne) hrepr_xj.symm
    have hxj_lm : leadingMonomial m b xj hxj_ne = p.val := by
      let _ := m.ord
      apply le_antisymm
      · by_contra hlt; rw [not_le] at hlt
        have hmem := leadingMonomial_mem_support m b hxj_ne
        have hq_deg := degree_eq_of_mem_freeGrading_piece_repr b d hxjG
          (Finsupp.mem_support_iff.mp hmem)
        exact Finsupp.mem_support_iff.mp hmem
          ((repr_decompose_freeGrading_eq' b d x j hq_deg).trans
            (repr_eq_zero_of_leadingMonomial_lt m b hxne (hlm.symm ▸ hlt)))
      · exact le_leadingMonomial_of_mem_support m b hxj_ne (Finsupp.mem_support_iff.mpr <| by
          rw [hrepr_xj]; exact hlm ▸ repr_leadingMonomial_ne_zero m b hxne)
    exact ⟨xj, ⟨hM j hxM, hxjG⟩, hxj_ne, hxj_lm⟩
  · rintro ⟨x, hx, hxne, hlm⟩ q hq
    rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_coe,
      Finset.mem_singleton] at hq
    rw [hq]; exact ⟨x, hx.1, hxne, hlm⟩

private lemma mem_greedyPivotCols_iff_freeBasis_mem_initialSubmodule
    [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M)
    {j : ℤ} {α : Type*} [Finite α]
    (B : Matrix α (degreeMonomialIndices κ d j) k)
    (hspan : Submodule.span k (Set.range fun r : α ↦
        ∑ p : degreeMonomialIndices κ d j, B r p • freeBasis b p.val) =
      submoduleDegreePiece d M j)
    (p : degreeMonomialIndices κ d j) :
    p ∈ greedyPivotCols (degreeMonomialOrder m d j) B ↔
      freeBasis b p.val ∈ initialSubmodule m b M := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let _ := m.ord
  have hrow_repr : ∀ (c : α → k) (q : degreeMonomialIndices κ d j),
      (freeBasis b).repr
        (∑ r : α, c r • ∑ s : degreeMonomialIndices κ d j, B r s • freeBasis b s.val) q.val =
      ∑ r : α, c r * B.col q r := fun c q ↦ by
    rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, smul_eq_mul, map_sum,
      ← FunLike.evalAddMonoidHom_apply, map_sum]
    congr 1
    rw [Finset.sum_eq_single q]
    · simp [FunLike.evalAddMonoidHom_apply, Module.Basis.repr_self, Matrix.col_apply]
    · intro s _ hs
      have hne : q.val ≠ s.val := fun heq ↦ hs (Subtype.ext heq.symm)
      rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [mem_initialSubmodule_freeBasis_iff_exists_homogeneous m b d hM p]
  constructor
  · intro hp
    obtain ⟨φ, hφne, hφW⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem
        ((mem_greedyPivotCols (degreeMonomialOrder m d j) B p).mp hp) inferInstance
    let c : α → k := fun r ↦ φ (Pi.single r 1)
    have hφ_eq : ∀ v : α → k, φ v = ∑ r : α, c r * v r := fun v ↦ by
      conv_lhs => rw [show v = ∑ r : α, v r • Pi.single r (1 : k) by ext r; simp [Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let x : ι → ExteriorAlgebra k V :=
      ∑ r : α, c r • ∑ s : degreeMonomialIndices κ d j, B r s • freeBasis b s.val
    have hx_mem : x ∈ submoduleDegreePiece d M j :=
      hspan ▸ Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hx_c : ∀ q : degreeMonomialIndices κ d j, (freeBasis b).repr x q.val = φ (B.col q) :=
      fun q ↦ (hrow_repr c q).trans (hφ_eq (B.col q)).symm
    have hxp : (freeBasis b).repr x p.val ≠ 0 := (hx_c p).symm ▸ hφne
    have hx_ne : x ≠ 0 := fun h0 ↦ hxp (by simp [h0])
    refine ⟨x, hx_mem, hx_ne, le_antisymm ?_
      (le_leadingMonomial_of_mem_support m b hx_ne (Finsupp.mem_support_iff.mpr hxp))⟩
    by_contra hlt; rw [not_le] at hlt
    have hmem := leadingMonomial_mem_support m b hx_ne
    have hqdeg : d (leadingMonomial m b x hx_ne).1 +
        ((leadingMonomial m b x hx_ne).2.card : ℤ) = j :=
      degree_eq_of_mem_freeGrading_piece_repr b d hx_mem.2 (Finsupp.mem_support_iff.mp hmem)
    have h0 : φ (B.col ⟨leadingMonomial m b x hx_ne, hqdeg⟩) = 0 := by
      have hm : φ (B.col ⟨leadingMonomial m b x hx_ne, hqdeg⟩) ∈
          (Submodule.span k (B.col '' {s : degreeMonomialIndices κ d j |
            (degreeMonomialOrder m d j).lt p s})).map φ :=
        ⟨_, Submodule.subset_span ⟨⟨leadingMonomial m b x hx_ne, hqdeg⟩, hlt, rfl⟩, rfl⟩
      rwa [hφW, Submodule.mem_bot] at hm
    exact (Finsupp.mem_support_iff.mp hmem)
      (by rw [hx_c ⟨leadingMonomial m b x hx_ne, hqdeg⟩, h0])
  · rintro ⟨x, hx, hxne, hlm⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hspan.symm ▸ hx)
    rw [mem_greedyPivotCols]; intro hcol
    let φ : (α → k) →ₗ[k] k :=
      { toFun := fun v ↦ ∑ r : α, c r * v r
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have hker : Submodule.span k
        (B.col '' {s : degreeMonomialIndices κ d j | (degreeMonomialOrder m d j).lt p s}) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩
      change ∑ r, c r * B.col s r = 0; rw [← hrow_repr c s]
      exact repr_eq_zero_of_leadingMonomial_lt m b hxne (hlm.symm ▸ hs)
    have hlc : (freeBasis b).repr
        (∑ r : α, c r • ∑ s : degreeMonomialIndices κ d j, B r s • freeBasis b s.val) p.val ≠ 0 :=
      hlm ▸ repr_leadingMonomial_ne_zero m b hxne
    exact hlc (by rw [hrow_repr c p]; exact LinearMap.mem_ker.mp (hker hcol))

private lemma span_rows_genericDegreeMatrix_aeval [Fintype ι] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    {A : Matrix κ κ k} (hA : IsUnit A.det) (j : ℤ) :
    let B := (genericDegreeMatrix b d M j).map (aeval (Function.uncurry A))
    Submodule.span k (Set.range fun r ↦
        ∑ p : degreeMonomialIndices κ d j, B r p • freeBasis b p.val) =
      submoduleDegreePiece d (freeLinearSubstSubmodule b hA M) j := by
  let _ : Module.Finite k V := Module.Finite.of_basis b
  let bm := Module.finBasis k (submoduleDegreePiece d M j)
  intro B
  have hrow : ∀ r, (∑ p : degreeMonomialIndices κ d j, B r p • freeBasis b p.val) =
      freeLinearSubst b A (bm r : ι → ExteriorAlgebra k V) := fun r ↦ by
    have hmem :
        freeLinearSubst b A (bm r : ι → ExteriorAlgebra k V) ∈ (freeGrading k V d).piece j :=
      freeLinearSubst_mem_freeGrading b A d (bm r).property.2
    conv_rhs => rw [eq_sum_degreeMonomialIndices b d hmem]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact congrFun (congrFun (genericDegreeMatrix_map_aeval b d M j A) r) p
  simp_rw [hrow]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨(freeLinearSubst_mem_freeLinearSubstSubmodule_iff b hA M _).mpr (bm r).property.1,
      freeLinearSubst_mem_freeGrading b A d (bm r).property.2⟩
  · intro x ⟨hxM, hxG⟩
    have hinv : freeLinearSubst b A⁻¹ x ∈ submoduleDegreePiece d M j :=
      ⟨(mem_freeLinearSubstSubmodule_iff_inv b hA M x).mp hxM,
        freeLinearSubst_mem_freeGrading b A⁻¹ d hxG⟩
    have hx_eq : x = freeLinearSubst b A (⟨freeLinearSubst b A⁻¹ x, hinv⟩ :
        submoduleDegreePiece d M j).val := ((freeLinearSubstEquiv b hA).apply_symm_apply x).symm
    rw [hx_eq, ← bm.sum_repr ⟨freeLinearSubst b A⁻¹ x, hinv⟩, Submodule.coe_sum, map_sum]
    exact Submodule.sum_mem _ fun r _ ↦ by
      rw [Submodule.coe_smul_of_tower, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- **Zariski-open constancy of the generic initial submodule.** For any `ℤ`-homogeneous submodule
`M ≤ (ι → ExteriorAlgebra k V)` and any exterior free-module monomial order `m`, there exists a
nonzero polynomial `P ∈ MvPolynomial (κ × κ) k` such that every matrix `A : Matrix κ κ k` with
`MvPolynomial.aeval (Function.uncurry A) P ≠ 0` is invertible (`IsUnit A.det`) and satisfies
`initialSubmodule m b (freeLinearSubstSubmodule b hA M) = genericInitialSubmodule m b d M`. -/
theorem exists_poly_initialSubmodule_freeLinearSubst_eq_genericInitialSubmodule
    [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) :
    ∃ P : MvPolynomial (κ × κ) k, P ≠ 0 ∧
      ∀ A : Matrix κ κ k, aeval (Function.uncurry A) P ≠ 0 →
        ∃ hA : IsUnit A.det,
          initialSubmodule m b (freeLinearSubstSubmodule b hA M) =
            genericInitialSubmodule m b d M := by
  classical
  let degs : Finset ℤ :=
    (Finset.univ : Finset (ι × Finset κ)).image fun p ↦ d p.1 + (p.2.card : ℤ)
  have hminor : ∀ j : ℤ, ∃ Pj : MvPolynomial (κ × κ) k, Pj ≠ 0 ∧
      ∀ (A : Matrix κ κ k) (hA : IsUnit A.det), aeval (Function.uncurry A) Pj ≠ 0 →
        ∀ p : degreeMonomialIndices κ d j,
          freeBasis b p.val ∈ initialSubmodule m b (freeLinearSubstSubmodule b hA M) ↔
            p ∈ genericPivotCols m b d M j := fun j ↦ by
    obtain ⟨r, hr⟩ := exists_minor_ne_zero_generic_greedyPivotCols
      (degreeMonomialOrder m d j) (genericDegreeMatrix b d M j)
    refine ⟨((genericDegreeMatrix b d M j).submatrix r Subtype.val).det, hr,
      fun A hA hP p ↦ ?_⟩
    have hpiv := (greedyPivotCols_map_aeval_eq_iff (degreeMonomialOrder m d j)
      (genericDegreeMatrix b d M j) (Function.uncurry A)).mpr ⟨r, hP⟩
    rw [genericPivotCols_def, ← hpiv]
    exact (mem_greedyPivotCols_iff_freeBasis_mem_initialSubmodule m b d
      (isHomogeneous_freeLinearSubstSubmodule b hA d hM)
      ((genericDegreeMatrix b d M j).map (aeval (Function.uncurry A)))
      (span_rows_genericDegreeMatrix_aeval b d M hA j) p).symm
  choose Pj hPj_ne hPj_spec using hminor
  let P : MvPolynomial (κ × κ) k :=
    (genericSubstMatrix κ k).det * ∏ j ∈ degs, Pj j
  refine ⟨P, mul_ne_zero det_genericSubstMatrix_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j), fun A hPA ↦ ?_⟩
  rw [map_mul, map_prod] at hPA
  have hdetA : IsUnit A.det := IsUnit.mk0 _ <| by
    have heq : aeval (Function.uncurry A) (genericSubstMatrix κ k).det = A.det := by
      change (aeval (Function.uncurry A)).toRingHom (genericSubstMatrix κ k).det = A.det
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      exact congrArg Matrix.det (genericSubstMatrix_map_aeval A)
    exact heq ▸ left_ne_zero_of_mul hPA
  refine ⟨hdetA, ?_⟩
  have hall : ∀ (j : ℤ) (p : degreeMonomialIndices κ d j),
      freeBasis b p.val ∈ initialSubmodule m b (freeLinearSubstSubmodule b hdetA M) ↔
        p ∈ genericPivotCols m b d M j := fun j p ↦
    hPj_spec j A hdetA
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hPA)) j
        (Finset.mem_image.mpr ⟨p.val, Finset.mem_univ _, p.property⟩)) p
  have hgen_le : genericInitialSubmodule m b d M ≤
      initialSubmodule m b (freeLinearSubstSubmodule b hdetA M) := by
    rw [genericInitialSubmodule_def, Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨j, ⟨p, hp, rfl⟩⟩ := Set.mem_iUnion.mp hq
    exact (hall j p).mpr hp
  refine le_antisymm ?_ hgen_le
  have hmono_in := isMonomialSubmodule_initialSubmodule m b (freeLinearSubstSubmodule b hdetA M)
  intro y hy
  have hmon_eq : ∀ q : ι × Finset κ,
      freeBasis b q ∈ initialSubmodule m b (freeLinearSubstSubmodule b hdetA M) →
        freeBasis b q ∈ genericInitialSubmodule m b d M := fun q hq ↦ by
    let j : ℤ := d q.1 + (q.2.card : ℤ)
    have hp : (⟨q, rfl⟩ : degreeMonomialIndices κ d j) ∈ genericPivotCols m b d M j :=
      (hall j ⟨q, rfl⟩).mp hq
    rw [genericInitialSubmodule_def]
    exact Submodule.subset_span ⟨q, Set.mem_iUnion.mpr ⟨j, ⟨⟨q, rfl⟩, hp, rfl⟩⟩, rfl⟩
  rw [← (freeBasis b).sum_repr y]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  by_cases hq : (freeBasis b).repr y q = 0
  · rw [hq, zero_smul]; exact Submodule.zero_mem _
  · rw [← algebraMap_smul (ExteriorAlgebra k V)]
    refine Submodule.smul_mem _ _ (hmon_eq q ?_)
    have hq' : b.ExteriorAlgebra.repr (y q.1) q.2 ≠ 0 := by
      rwa [← freeBasis_repr_apply b y q.1 q.2]
    exact hmono_in hy q.1 q.2 (Finsupp.mem_support_iff.mpr hq')

private theorem exists_aeval_ne_zero_of_ne_zero [Infinite k] {σ : Type*}
    {P : MvPolynomial σ k} (hP : P ≠ 0) : ∃ x : σ → k, aeval x P ≠ 0 := by
  by_contra hall; push Not at hall
  exact hP (MvPolynomial.funext fun x ↦ hall x)

/-- Over an infinite field `k`, there exists an invertible matrix `A : Matrix κ κ k` whose
coordinate change attains `genericInitialSubmodule m b d M`. -/
theorem exists_matrix_initialSubmodule_eq_genericInitialSubmodule [Infinite k]
    [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) :
    ∃ (A : Matrix κ κ k) (hA : IsUnit A.det),
      initialSubmodule m b (freeLinearSubstSubmodule b hA M) =
        genericInitialSubmodule m b d M := by
  obtain ⟨P, hP0, hP⟩ :=
    exists_poly_initialSubmodule_freeLinearSubst_eq_genericInitialSubmodule m b d hM
  obtain ⟨x, hx⟩ := exists_aeval_ne_zero_of_ne_zero hP0
  let A : Matrix κ κ k := Matrix.of fun r c ↦ x (r, c)
  have hAeq : Function.uncurry A = x := by ext ⟨r, c⟩; rfl
  obtain ⟨hA, heq⟩ := hP A (hAeq ▸ hx)
  exact ⟨A, hA, heq⟩

/-- **Uniqueness of the generic initial submodule.** Over an infinite field `k`, any submodule `N`
that coincides with `initialSubmodule m b (freeLinearSubstSubmodule b hA M)` on a nonempty
Zariski-open subset of `Matrix κ κ k` must equal `genericInitialSubmodule m b d M`. -/
theorem genericInitialSubmodule_unique [Infinite k] [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M N : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M)
    {Q : MvPolynomial (κ × κ) k} (hQ : Q ≠ 0)
    (hN : ∀ (A : Matrix κ κ k) (hA : IsUnit A.det), aeval (Function.uncurry A) Q ≠ 0 →
      initialSubmodule m b (freeLinearSubstSubmodule b hA M) = N) :
    N = genericInitialSubmodule m b d M := by
  obtain ⟨P, hP0, hP⟩ :=
    exists_poly_initialSubmodule_freeLinearSubst_eq_genericInitialSubmodule m b d hM
  obtain ⟨x, hx⟩ := exists_aeval_ne_zero_of_ne_zero (mul_ne_zero hP0 hQ)
  let A : Matrix κ κ k := Matrix.of fun r c ↦ x (r, c)
  have hAeq : Function.uncurry A = x := by ext ⟨r, c⟩; rfl
  rw [← hAeq, map_mul] at hx
  obtain ⟨hA, heq⟩ := hP A (left_ne_zero_of_mul hx)
  exact (hN A hA (right_ne_zero_of_mul hx)).symm.trans heq

/-- **Hilbert-function invariance of the generic initial submodule.** Over an infinite field `k`,
for every `ℤ`-homogeneous submodule `M ≤ (ι → ExteriorAlgebra k V)` and every degree `j : ℤ`,
the quotient `(ι → ExteriorAlgebra k V) ⧸ genericInitialSubmodule m b d M` has the exact same
`k`-dimension as `(ι → ExteriorAlgebra k V) ⧸ M`. -/
theorem finrank_quotientPiece_genericInitialSubmodule_eq [Infinite k]
    [Fintype ι] [Fintype κ] [LinearOrder κ]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V) (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).quotient (genericInitialSubmodule m b d M)
          (isHomogeneous_genericInitialSubmodule m b d M)).piece j) =
      Module.finrank k (((freeGrading k V d).quotient M hM).piece j) := by
  obtain ⟨A, hA, heq⟩ :=
    exists_matrix_initialSubmodule_eq_genericInitialSubmodule m b d hM
  have hcongr : ∀ {N₁ N₂ : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)}
      (_ : N₁ = N₂)
      {h₁ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece N₁}
      {h₂ : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece N₂},
      Module.finrank k (((freeGrading k V d).quotient N₁ h₁).piece j) =
        Module.finrank k (((freeGrading k V d).quotient N₂ h₂).piece j) := by
    intro _ _ hEq _ _; subst hEq; rfl
  rw [← hcongr heq (h₁ := isHomogeneous_initialSubmodule m b d (freeLinearSubstSubmodule b hA M)),
    finrank_quotientPiece_initialSubmodule_eq m b d (freeLinearSubstSubmodule b hA M)
      (isHomogeneous_freeLinearSubstSubmodule b hA d hM) j,
    finrank_quotientPiece_freeLinearSubstSubmodule b hA d M hM j]

end GenericInitialSubmodule

/-! ### 5. Concrete Nontrivial Witness -/

section Witness

/-- Concrete nontrivial witness over `ℚ`: for `V = Fin 2 → ℚ`, `F = Fin 1 → ExteriorAlgebra ℚ V`,
`d = 0`, and the non-monomial homogeneous submodule `M = span {fun _ ↦ ι ℚ e₀ + ι ℚ e₁}`, the
generic initial submodule under `pot` is a proper nonzero monomial submodule distinct from `M`
with identical Hilbert function `(1, 1, 0)` in degrees `0, 1, 2`. -/
theorem genericInitialSubmodule_witness_fin_two :
    let V := Fin 2 → ℚ
    let E := ExteriorAlgebra ℚ V
    let b := Pi.basisFun ℚ (Fin 2)
    let G := freeGrading ℚ V (0 : Fin 1 → ℤ)
    let g : Fin 1 → E := fun _ ↦ ι ℚ (b 0) + ι ℚ (b 1)
    let M : Submodule E (Fin 1 → E) := Submodule.span E ({g} : Set (Fin 1 → E))
    let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 2) (ι := Fin 1)
    let ginM := genericInitialSubmodule pot b (0 : Fin 1 → ℤ) M
    ∃ hM : DirectSum.SetLike.IsHomogeneous G.piece M,
      ¬ IsMonomialSubmodule b M ∧
      IsMonomialSubmodule b ginM ∧
      ginM ≠ M ∧
      ginM ≠ ⊥ ∧
      ginM ≠ ⊤ ∧
      (∀ j : ℤ,
        Module.finrank ℚ ((G.quotient ginM
          (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece j) =
        Module.finrank ℚ ((G.quotient M hM).piece j)) ∧
      Module.finrank ℚ ((G.quotient ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 0) = 1 ∧
      Module.finrank ℚ ((G.quotient ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 1) = 1 ∧
      Module.finrank ℚ ((G.quotient ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 2) = 0 := by
  classical
  let V := Fin 2 → ℚ
  let E := ExteriorAlgebra ℚ V
  let b := Pi.basisFun ℚ (Fin 2)
  let G := freeGrading ℚ V (0 : Fin 1 → ℤ)
  let g : Fin 1 → E := fun _ ↦ ι ℚ (b 0) + ι ℚ (b 1)
  let M : Submodule E (Fin 1 → E) := Submodule.span E ({g} : Set (Fin 1 → E))
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 2) (ι := Fin 1)
  let ginM := genericInitialSubmodule pot b (0 : Fin 1 → ℤ) M
  have hg1 : g ∈ G.piece 1 := by
    rw [mem_freeGrading_piece_iff]; intro i; simp only [Pi.zero_apply, sub_zero, g]
    exact Submodule.add_mem _ (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 0))
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 1))
  have hM : DirectSum.SetLike.IsHomogeneous G.piece M :=
    isHomogeneous_span_freeGrading (0 : Fin 1 → ℤ) ({g} : Set (Fin 1 → E))
      fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨1, hg1⟩
  have hnot_mono : ¬ IsMonomialSubmodule b M := fun hmono ↦ by
    have hslot := hmono.isIdealDirectSum.2 0
    have hEq : slotIdeal M 0 = Ideal.span ({ι ℚ (b 0) + ι ℚ (b 1)} : Set E) := by
      ext a; rw [mem_slotIdeal_iff, Submodule.mem_span_singleton]
      change (∃ c : E, c • g = Pi.single (0 : Fin 1) a) ↔
        a ∈ Submodule.span E ({ι ℚ (b 0) + ι ℚ (b 1)} : Set E)
      rw [Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [g] using congrFun hc 0⟩,
        fun ⟨c, hc⟩ ↦ ⟨c, by ext i; fin_cases i; simpa [g] using hc⟩⟩
    rw [hEq] at hslot; exact not_isMonomialIdeal_span_add ℚ hslot
  have hgin_mono : IsMonomialSubmodule b ginM :=
    isMonomialSubmodule_genericInitialSubmodule pot b 0 M
  have hgin_ne_M : ginM ≠ M := fun h ↦ hnot_mono (h ▸ hgin_mono)
  have hhilb : ∀ j : ℤ,
      Module.finrank ℚ ((G.quotient ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece j) =
      Module.finrank ℚ ((G.quotient M hM).piece j) :=
    fun j ↦ finrank_quotientPiece_genericInitialSubmodule_eq pot b 0 hM j
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun r c ↦
    if r = c then 1 else if r = 1 ∧ c = 0 then -1 else 0
  have hA : IsUnit A.det := by
    have hdet : A.det = 1 := by simp [Matrix.det_fin_two, A]
    rw [hdet]; exact isUnit_one
  let g0 : Fin 1 → E := fun _ ↦ ι ℚ (b 0)
  have hAg : freeLinearSubst b A g = g0 := by
    ext i; fin_cases i
    rw [freeLinearSubst_apply]; dsimp only [g, g0]
    rw [map_add, linearSubst_ι_basis, linearSubst_ι_basis, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, and_false,
      and_true, one_smul, zero_smul, zero_add, neg_smul]
    rw [add_assoc, neg_add_cancel, add_zero]
  let N : Submodule E (Fin 1 → E) := Submodule.span E ({g0} : Set (Fin 1 → E))
  have hMN : freeLinearSubstSubmodule b hA M = N := by
    ext x; rw [mem_freeLinearSubstSubmodule_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨linearSubst b A c, by rw [freeLinearSubst_smul_ext, hAg]⟩
    · rintro ⟨c, rfl⟩
      refine ⟨linearSubst b A⁻¹ c • g, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      rw [freeLinearSubst_smul_ext, hAg, ← linearSubstEquiv_symm_apply b hA,
        ← linearSubstEquiv_apply b hA, AlgEquiv.apply_symm_apply]
  have hN_eq : N = directSumSubmodule fun _ : Fin 1 ↦
      stanleyReisnerIdeal b (LowerSet.Iic ({1} : Finset (Fin 2))) := by
    ext x; rw [mem_directSumSubmodule_iff, Submodule.mem_span_singleton]
    have hsr : stanleyReisnerIdeal b (LowerSet.Iic ({1} : Finset (Fin 2))) =
        Ideal.span ({ι ℚ (b 0)} : Set E) := by
      refine le_antisymm ?_ ?_
      · rw [stanleyReisnerIdeal_def, Ideal.span_le]
        rintro _ ⟨σ, hσ, rfl⟩
        have h0σ : (0 : Fin 2) ∈ σ := by
          by_contra h0; refine hσ fun x hx ↦ ?_
          fin_cases x
          · exact (h0 hx).elim
          · exact Finset.mem_singleton_self 1
        have hsub : ({0} : Finset (Fin 2)) ⊆ σ := Finset.singleton_subset_iff.mpr h0σ
        exact basis_mem_of_subset_of_mem b hsub
          (by rw [TauCeti.ExteriorAlgebra.basis_singleton]; exact Ideal.subset_span rfl)
      · rw [Ideal.span_le]; rintro _ rfl
        rw [← TauCeti.ExteriorAlgebra.basis_singleton]
        exact basis_mem_stanleyReisnerIdeal b (fun h ↦ by
          have h01 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h (Finset.mem_singleton_self 0)
          simp at h01)
    constructor
    · rintro ⟨c, rfl⟩ i; fin_cases i; rw [hsr]
      exact Ideal.mul_mem_left _ c (Ideal.subset_span rfl)
    · intro hx
      have hx0 := hx 0; rw [hsr] at hx0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx0
      exact ⟨c, by ext i; fin_cases i; exact hc⟩
  have hN_hom : DirectSum.SetLike.IsHomogeneous G.piece N := by
    rw [hN_eq]; exact isHomogeneous_directSumSubmodule 0 _ fun _ ↦
      isHomogeneous_stanleyReisnerIdeal b _
  have hQ_eq : ∀ j : ℤ, Module.finrank ℚ ((G.quotient M hM).piece j) =
      if 0 ≤ j then (1 : ℕ).choose j.toNat else 0 := fun j ↦ by
    have h1 := finrank_quotientPiece_freeLinearSubstSubmodule b hA 0 M hM j
    have hcongr : ∀ {U₁ U₂ : Submodule E (Fin 1 → E)} (_ : U₁ = U₂)
        {h₁ : DirectSum.SetLike.IsHomogeneous G.piece U₁}
        {h₂ : DirectSum.SetLike.IsHomogeneous G.piece U₂},
        Module.finrank ℚ ((G.quotient U₁ h₁).piece j) =
          Module.finrank ℚ ((G.quotient U₂ h₂).piece j) := by
      intro _ _ hEq _ _; subst hEq; rfl
    rw [← h1, hcongr hMN (h₂ := hN_hom), hcongr hN_eq
      (h₂ := isHomogeneous_directSumSubmodule 0 _ fun _ ↦ isHomogeneous_stanleyReisnerIdeal b _),
      finrank_quotientPiece_directSumSubmodule_stanleyReisnerIdeal b 0 _ _ j]
    simp [LowerSet.faceCount_Iic]
  have hQ0 : Module.finrank ℚ ((G.quotient M hM).piece 0) = 1 := by rw [hQ_eq 0]; decide
  have hQ1 : Module.finrank ℚ ((G.quotient M hM).piece 1) = 1 := by rw [hQ_eq 1]; decide
  have hQ2 : Module.finrank ℚ ((G.quotient M hM).piece 2) = 0 := by rw [hQ_eq 2]; decide
  have hgin_ne_bot : ginM ≠ ⊥ := fun h ↦ by
    have hq1 := (hhilb 1).trans hQ1
    have hadd := finrank_quotient_piece_add_finrank_submodule_piece (k := ℚ) (V := V) 0 ginM
      (isHomogeneous_genericInitialSubmodule pot b 0 M) 1
    have htot : Module.finrank ℚ (G.piece 1) = 2 := by
      rw [finrank_freeGrading_piece_eq_sum_choose b 0 1]; simp
    have hsub0 : Module.finrank ℚ ((G.submodule ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 1) = 0 := by
      have hss : Subsingleton ((G.submodule ginM
          (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 1) :=
        ⟨fun ⟨⟨x, hx⟩, _⟩ ⟨⟨y, hy⟩, _⟩ ↦ by
          rw [h, Submodule.mem_bot] at hx hy; subst hx; subst hy; rfl⟩
      exact Module.finrank_zero_of_subsingleton
    change Module.finrank ℚ ((G.quotient ginM _).piece 1) +
        Module.finrank ℚ ((G.submodule ginM _).piece 1) = Module.finrank ℚ (G.piece 1) at hadd
    omega
  have hgin_ne_top : ginM ≠ ⊤ := fun h ↦ by
    have hq0 := (hhilb 0).trans hQ0
    have hzero : Module.finrank ℚ ((G.quotient ginM
        (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 0) = 0 := by
      have hss : Subsingleton ((G.quotient ginM
          (isHomogeneous_genericInitialSubmodule pot b 0 M)).piece 0) :=
        ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ by
          obtain ⟨x₁, _, rfl⟩ := (G.mem_quotient_piece_iff _ _).mp hy₁
          obtain ⟨x₂, _, rfl⟩ := (G.mem_quotient_piece_iff _ _).mp hy₂
          apply Subtype.ext
          change Submodule.Quotient.mk x₁ = Submodule.Quotient.mk x₂
          rw [(Submodule.Quotient.mk_eq_zero ginM).mpr (h ▸ Submodule.mem_top),
            (Submodule.Quotient.mk_eq_zero ginM).mpr (h ▸ Submodule.mem_top)]⟩
      exact Module.finrank_zero_of_subsingleton
    omega
  exact ⟨hM, hnot_mono, hgin_mono, hgin_ne_M, hgin_ne_bot, hgin_ne_top, hhilb,
    (hhilb 0).trans hQ0, (hhilb 1).trans hQ1, (hhilb 2).trans hQ2⟩

end Witness

end ExteriorAlgebra
