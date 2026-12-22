module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Diagonalizable Matrices and Splitting Criteria

Reusable theory of diagonalizable linear endomorphisms `Module.End.IsDiagonalizable` and
similarity-diagonalizable square matrices `Matrix.IsDiagonalizable` over commutative rings, fields,
and finite fields, unifying eigenspace direct-sum decompositions, eigenbasis characterizations,
semisimplicity, minimal-polynomial splitting and squarefreeness, block-diagonal descent, and the
finite-field `q`-potent criterion `A ^ q = A`.

## Main declarations

* **Diagonalizable endomorphisms (`Module.End`)**:
  `IsDiagonalizable`, `isDiagonalizable_def`, `isDiagonalizable_iff`, `isDiagonalizable_zero`,
  `isDiagonalizable_id`, `isDiagonalizable_one`, `isDiagonalizable_algebraMap`,
  `IsDiagonalizable.smul`, `IsDiagonalizable.neg`, `isDiagonalizable_neg_iff`,
  `IsDiagonalizable.add_smul_one`, `isDiagonalizable_add_smul_one_iff`,
  `IsDiagonalizable.sub_smul_one`, `isDiagonalizable_sub_smul_one_iff`,
  `IsDiagonalizable.aeval`, `IsDiagonalizable.pow`, `LinearEquiv.isDiagonalizable_conj_iff`,
  `Module.Basis.isDiagonalizable_of_apply_eq_smul`,
  `IsDiagonalizable.isSemisimple_of_isSemisimpleModule`, `IsDiagonalizable.isSemisimple`,
  `IsDiagonalizable.restrict`, `ker_aeval_prod_X_sub_C_eq_biSup_eigenspace`,
  `isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero`,
  `isDiagonalizable_of_squarefree_splits_aeval_eq_zero`,
  `IsDiagonalizable.minpoly_squarefree`, `IsDiagonalizable.splits_minpoly`,
  `isDiagonalizable_iff_splits_and_squarefree_minpoly`,
  `isDiagonalizable_iff_isSemisimple_and_splits_minpoly`,
  `isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero`,
  `isDiagonalizable_iff_pow_natCard_eq_self`, `isDiagonalizable_iff_pow_card_eq_self`.
* **Diagonalizable matrices (`Matrix`)**:
  `IsDiagonalizable`, `isDiagonalizable_def`, `isDiagonalizable_iff`,
  `isDiagonalizable_iff_exists_isConj`, `isDiagonalizable_diagonal`, `IsDiag.isDiagonalizable`,
  `isDiagonalizable_zero`, `isDiagonalizable_one`, `isDiagonalizable_scalar`,
  `IsDiagonalizable.of_isConj`, `isDiagonalizable_of_isConj_iff`, `IsDiagonalizable.conj`,
  `isDiagonalizable_conj_iff`, `isDiagonalizable_mul_inv_conj_iff`, `IsDiagonalizable.reindex`,
  `isDiagonalizable_reindex_iff`, `isDiagonalizable_submatrix_iff`,
  `isDiagonalizable_transpose_iff`, `IsDiagonalizable.map`,
  `IsDiagonalizable.smul`, `isDiagonalizable_neg_iff`, `IsDiagonalizable.add_smul_one`,
  `isDiagonalizable_add_smul_one_iff`, `IsDiagonalizable.sub_smul_one`,
  `isDiagonalizable_sub_smul_one_iff`, `IsDiagonalizable.aeval`, `IsDiagonalizable.pow`,
  `isDiagonalizable_iff_exists_basis`, `IsDiagonalizable.exists_basis_eigenvector`,
  `IsDiagonalizable.isDiagonalizable_toLin'`, `IsDiagonalizable.blockDiagonal'`,
  `IsDiagonalizable.blockDiagonal`, `IsDiagonalizable.fromBlocks_zero`,
  `isDiagonalizable_iff_isDiagonalizable_toLin'`, `IsDiagonalizable.splits_minpoly`,
  `IsDiagonalizable.minpoly_squarefree`, `isDiagonalizable_iff_splits_and_squarefree_minpoly`,
  `isDiagonalizable_iff_isSemisimple_and_splits_minpoly`,
  `isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero`,
  `isDiagonalizable_of_squarefree_splits_aeval_eq_zero`,
  `isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero`,
  `spectrum_subset_of_aeval_prod_X_sub_C_eq_zero`, `aeval_prod_X_sub_C_eq_zero_iff`,
  `isDiagonalizable_of_isIdempotentElem`, `isDiagonalizable_of_sq_eq_one`,
  `isDiagonalizable_blockDiagonal'_iff`, `isDiagonalizable_blockDiagonal_iff`,
  `isDiagonalizable_fromBlocks_zero_iff`, `isDiagonalizable_iff_pow_natCard_eq_self`,
  `isDiagonalizable_iff_pow_card_eq_self`.
* **Two-by-two witnesses and sharpness counterexamples (`Matrix`)**:
  `not_isDiag_companionFinTwo`, `isDiagonalizable_companionFinTwo_zero_neg_one`,
  `isDiagonalizable_companionFinTwo_fin2_rat`, `isDiagonalizable_companionFinTwo_fin2_zmod3`,
  `not_isDiagonalizable_companionFinTwo_fin2_zmod2`, `not_isDiagonalizable_single_zero_one`,
  `minpoly_single_zero_one_fin2`, `splits_and_not_squarefree_minpoly_single_fin2`,
  `isSemisimple_toLin'_companionFinTwo_zero_one`,
  `not_isDiagonalizable_companionFinTwo_zero_one_of_forall_sq_ne_neg_one`,
  `isSemisimple_and_not_isDiagonalizable_companionFinTwo_rat`,
  `isSemisimple_and_not_isDiagonalizable_companionFinTwo_zmod3`.

## References

* Peter Danchev, Esther García, Miguel Gómez Lozano, *Matrices over finite fields of odd
  characteristic as sums of diagonalizable and square-zero matrices*, arXiv:2507.05762 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix Polynomial

/-! ### 1. Diagonalizable linear endomorphisms -/

namespace Module.End

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An `R`-linear endomorphism `φ : Module.End R V` is **diagonalizable** if its eigenspaces
`φ.eigenspace μ` (`μ : R`) span `V`. -/
def IsDiagonalizable (φ : Module.End R V) : Prop :=
  ⨆ μ : R, φ.eigenspace μ = ⊤

/-- Definitional expansion of `Module.End.IsDiagonalizable`. -/
theorem isDiagonalizable_def (φ : Module.End R V) :
    φ.IsDiagonalizable ↔ ⨆ μ : R, φ.eigenspace μ = ⊤ := Iff.rfl

/-- `φ.IsDiagonalizable` holds if and only if `⨆ μ : R, φ.eigenspace μ = ⊤`. -/
@[grind =] theorem isDiagonalizable_iff {φ : Module.End R V} :
    φ.IsDiagonalizable ↔ ⨆ μ : R, φ.eigenspace μ = ⊤ := Iff.rfl

/-- The zero endomorphism is diagonalizable over any commutative ring. -/
@[simp] theorem isDiagonalizable_zero : (0 : Module.End R V).IsDiagonalizable := by
  rw [isDiagonalizable_iff, eq_top_iff]
  exact le_trans (by simp) (le_iSup (fun μ : R ↦ (0 : Module.End R V).eigenspace μ) 0)

/-- The multiplicative unit endomorphism `1` is diagonalizable over any commutative ring. -/
@[simp] theorem isDiagonalizable_one : (1 : Module.End R V).IsDiagonalizable := by
  rw [isDiagonalizable_iff, eq_top_iff]
  refine le_trans ?_ (le_iSup (fun μ : R ↦ (1 : Module.End R V).eigenspace μ) 1)
  intro x _
  simp

/-- The identity linear map is diagonalizable over any commutative ring. -/
theorem isDiagonalizable_id : IsDiagonalizable (LinearMap.id : Module.End R V) :=
  isDiagonalizable_one

/-- Every scalar endomorphism `algebraMap R (Module.End R V) c` is diagonalizable. -/
@[simp] theorem isDiagonalizable_algebraMap (c : R) :
    (algebraMap R (Module.End R V) c).IsDiagonalizable := by
  rw [isDiagonalizable_iff, eq_top_iff]
  refine le_trans ?_ (le_iSup (fun μ : R ↦ (algebraMap R (Module.End R V) c).eigenspace μ) c)
  intro x _
  simp [Module.algebraMap_end_apply]

/-- Scaling a diagonalizable endomorphism by any scalar `c : R` preserves diagonalizability. -/
theorem IsDiagonalizable.smul {φ : Module.End R V} (hφ : φ.IsDiagonalizable) (c : R) :
    (c • φ).IsDiagonalizable := by
  rw [isDiagonalizable_iff] at hφ ⊢
  rw [eq_top_iff, ← hφ]
  exact iSup_le fun μ ↦ (φ.genEigenspace_le_smul μ c 1).trans (le_iSup (c • φ).eigenspace (c * μ))

/-- Negating a diagonalizable endomorphism preserves diagonalizability. -/
theorem IsDiagonalizable.neg {φ : Module.End R V} (hφ : φ.IsDiagonalizable) :
    (-φ).IsDiagonalizable := by
  simpa using hφ.smul (-1 : R)

/-- Negation preserves endomorphism diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_neg_iff {φ : Module.End R V} :
    (-φ).IsDiagonalizable ↔ φ.IsDiagonalizable :=
  ⟨fun h ↦ neg_neg φ ▸ h.neg, IsDiagonalizable.neg⟩

private lemma eigenspace_add_smul_one (φ : Module.End R V) (c μ : R) :
    (φ + c • 1).eigenspace (μ + c) = φ.eigenspace μ := by
  ext x
  simp only [mem_eigenspace_iff, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    add_smul]
  exact add_left_inj (c • x)

/-- Shifting an endomorphism by `c • 1` preserves diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_add_smul_one_iff {φ : Module.End R V} (c : R) :
    (φ + c • 1).IsDiagonalizable ↔ φ.IsDiagonalizable := by
  simp only [isDiagonalizable_iff]
  rw [← (Equiv.addRight c).iSup_comp]
  dsimp
  simp_rw [eigenspace_add_smul_one]

/-- Adding a scalar multiple of `1` to a diagonalizable endomorphism preserves
diagonalizability. -/
theorem IsDiagonalizable.add_smul_one {φ : Module.End R V} (hφ : φ.IsDiagonalizable) (c : R) :
    (φ + c • 1).IsDiagonalizable :=
  (isDiagonalizable_add_smul_one_iff c).mpr hφ

/-- Subtracting a scalar multiple of `1` preserves diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_sub_smul_one_iff {φ : Module.End R V} (c : R) :
    (φ - c • 1).IsDiagonalizable ↔ φ.IsDiagonalizable := by
  rw [sub_eq_add_neg, ← neg_smul, isDiagonalizable_add_smul_one_iff]

/-- Subtracting a scalar multiple of `1` from a diagonalizable endomorphism preserves
diagonalizability. -/
theorem IsDiagonalizable.sub_smul_one {φ : Module.End R V} (hφ : φ.IsDiagonalizable) (c : R) :
    (φ - c • 1).IsDiagonalizable :=
  (isDiagonalizable_sub_smul_one_iff c).mpr hφ

/-- Any polynomial `p(φ)` in a diagonalizable endomorphism `φ` is diagonalizable. -/
theorem IsDiagonalizable.aeval {φ : Module.End R V} (hφ : φ.IsDiagonalizable) (p : R[X]) :
    (Polynomial.aeval φ p).IsDiagonalizable := by
  rw [isDiagonalizable_iff] at hφ ⊢
  rw [eq_top_iff, ← hφ]
  refine iSup_le fun μ ↦ le_trans (fun x hx ↦ ?_)
    (le_iSup (Polynomial.aeval φ p).eigenspace (p.eval μ))
  rw [mem_eigenspace_iff] at hx ⊢
  exact aeval_apply_of_mem_apply_eq_smul hx

/-- Any power `φ ^ k` of a diagonalizable endomorphism `φ` is diagonalizable. -/
theorem IsDiagonalizable.pow {φ : Module.End R V} (hφ : φ.IsDiagonalizable) (k : ℕ) :
    (φ ^ k).IsDiagonalizable := by
  simpa using hφ.aeval (X ^ k : R[X])

/-- Conjugation by a linear equivalence preserves diagonalizability of endomorphisms. -/
theorem _root_.LinearEquiv.isDiagonalizable_conj_iff {V₂ : Type*} [AddCommGroup V₂] [Module R V₂]
    (e : V ≃ₗ[R] V₂) (φ : Module.End R V) :
    (e.conj φ).IsDiagonalizable ↔ φ.IsDiagonalizable := by
  have heig (μ : R) : (e.conj φ).eigenspace μ = (φ.eigenspace μ).map (e : V →ₗ[R] V₂) := by
    ext y
    simp only [mem_eigenspace_iff, LinearEquiv.conj_apply_apply, Submodule.mem_map]
    refine ⟨fun h ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · apply e.injective
      rw [h, map_smul, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap, e.symm_apply_apply, hx, map_smul]
  simp only [isDiagonalizable_iff, heig, ← Submodule.map_iSup]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range]⟩
  have hcomap := congr_arg (Submodule.comap (e : V →ₗ[R] V₂)) h
  rwa [Submodule.comap_map_eq_of_injective e.injective, Submodule.comap_top] at hcomap

/-- An endomorphism diagonal in an `R`-basis `b` of `V` is diagonalizable. -/
theorem _root_.Module.Basis.isDiagonalizable_of_apply_eq_smul {ι : Type*} (b : Module.Basis ι R V)
    {φ : Module.End R V} {d : ι → R} (h : ∀ i, φ (b i) = d i • b i) :
    φ.IsDiagonalizable := by
  rw [isDiagonalizable_iff]
  refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦ ?_
  exact Submodule.mem_iSup_of_mem (d i) (mem_eigenspace_iff.mpr (h i))

/-- Over a semisimple `R`-module, every diagonalizable endomorphism is semisimple. -/
theorem IsDiagonalizable.isSemisimple_of_isSemisimpleModule [IsSemisimpleModule R V]
    {φ : Module.End R V} (hφ : φ.IsDiagonalizable) : φ.IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (isDiagonalizable_iff.mp hφ)

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field, every diagonalizable endomorphism is semisimple (in arbitrary dimension). -/
theorem IsDiagonalizable.isSemisimple {φ : Module.End K V} (hφ : φ.IsDiagonalizable) :
    φ.IsSemisimple :=
  hφ.isSemisimple_of_isSemisimpleModule

private lemma aeval_mem_of_forall_mem {φ : Module.End K V} {W : Submodule K V}
    (hW : ∀ x ∈ W, φ x ∈ W) (q : K[X]) {x : V} (hx : x ∈ W) :
    Polynomial.aeval φ q x ∈ W := by
  induction q using Polynomial.induction_on with
  | C a =>
    simpa [Module.algebraMap_end_apply] using W.smul_mem a hx
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem hp₁ hp₂
  | monomial n a ih =>
    have hEq : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [hEq, map_mul, aeval_X, mul_apply_eq_comp]
    exact hW _ ih

/-- Over a field (in arbitrary dimension), the restriction of a diagonalizable endomorphism `φ`
to any `φ`-invariant subspace `W` is diagonalizable. -/
theorem IsDiagonalizable.restrict {φ : Module.End K V} (hφ : φ.IsDiagonalizable)
    {W : Submodule K V} (hW : ∀ x ∈ W, φ x ∈ W) :
    IsDiagonalizable (φ.restrict hW) := by
  classical
  rw [isDiagonalizable_iff] at hφ ⊢
  rw [eq_top_iff]
  rintro ⟨x, hxW⟩ -
  have hx_top : x ∈ ⨆ μ : K, φ.eigenspace μ := hφ ▸ Submodule.mem_top
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx_top
  have hgW (μ : K) : g μ ∈ W := by
    by_cases hμ : μ ∈ g.support
    · let L : K[X] := ∏ ν ∈ g.support.erase μ, C (μ - ν)⁻¹ * (X - C ν)
      have hLx : Polynomial.aeval φ L x ∈ W := aeval_mem_of_forall_mem hW L hxW
      have hLeq : Polynomial.aeval φ L x = g μ := by
        rw [← hsum, Finsupp.sum, map_sum]
        refine (Finset.sum_eq_single μ (fun ν hν hνμ ↦ ?_) (fun hμ' ↦ absurd hμ hμ')).trans ?_
        · rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp (hg ν)),
            eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hνμ, hν⟩), zero_smul]
          simp
        · rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp (hg μ)), eval_prod]
          have hprod : (∏ ν ∈ g.support.erase μ, (C (μ - ν)⁻¹ * (X - C ν)).eval μ) = 1 :=
            Finset.prod_eq_one fun ν hν ↦ by
              simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm)]
          rw [hprod, one_smul]
      rwa [← hLeq]
    · rw [Finsupp.notMem_support_iff.mp hμ]
      exact W.zero_mem
  have hdecomp : (⟨x, hxW⟩ : W) = ∑ μ ∈ g.support, (⟨g μ, hgW μ⟩ : W) := by
    ext
    simpa [Finsupp.sum] using hsum.symm
  rw [hdecomp]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ ?_
  rw [mem_eigenspace_iff]
  ext
  exact mem_eigenspace_iff.mp (hg μ)

/-- Over a field, the kernel of `∏ μ ∈ s, (φ - μ • 1)` equals the supremum of the eigenspaces
`φ.eigenspace μ` for `μ ∈ s` (in arbitrary dimension). -/
theorem ker_aeval_prod_X_sub_C_eq_biSup_eigenspace (φ : Module.End K V) (s : Finset K) :
    LinearMap.ker (Polynomial.aeval φ (∏ μ ∈ s, (X - C μ))) = ⨆ μ ∈ s, φ.eigenspace μ := by
  classical
  refine le_antisymm ?_ ?_
  · induction s using Finset.cons_induction with
    | empty =>
      intro v hv
      simp only [Finset.prod_empty, map_one, LinearMap.mem_ker, one_apply_eq_self] at hv
      simp [hv]
    | cons a s ha ih =>
      intro v hv
      rw [Finset.prod_cons] at hv
      set q : K[X] := ∏ μ ∈ s, (X - C μ)
      have hcop : IsCoprime (X - C a) q :=
        IsCoprime.prod_right fun μ hμ ↦ isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (ne_of_mem_of_not_mem hμ ha).symm).isUnit
      obtain ⟨u, w, huw⟩ := hcop
      let v₁ : V := Polynomial.aeval φ (u * (X - C a)) v
      let v₂ : V := Polynomial.aeval φ (w * q) v
      have hv_sum : v = v₁ + v₂ := by
        calc v = Polynomial.aeval φ (1 : K[X]) v := by simp
          _ = Polynomial.aeval φ (u * (X - C a) + w * q) v := by rw [huw]
          _ = v₁ + v₂ := by rw [map_add, LinearMap.add_apply]
      have hv₁ : v₁ ∈ LinearMap.ker (Polynomial.aeval φ q) := by
        rw [LinearMap.mem_ker]
        calc Polynomial.aeval φ q (Polynomial.aeval φ (u * (X - C a)) v)
            = Polynomial.aeval φ (q * (u * (X - C a))) v := by rw [← mul_apply_eq_comp, ← map_mul]
          _ = Polynomial.aeval φ (u * ((X - C a) * q)) v := by ring_nf
          _ = Polynomial.aeval φ u (Polynomial.aeval φ ((X - C a) * q) v) := by
                rw [map_mul, mul_apply_eq_comp]
          _ = 0 := by rw [LinearMap.mem_ker.mp hv, map_zero]
      have hv₂ : v₂ ∈ φ.eigenspace a := by
        rw [eigenspace_def, LinearMap.mem_ker]
        have hXa : Polynomial.aeval φ (X - C a) = φ - a • 1 := by
          simp [Algebra.algebraMap_eq_smul_one]
        rw [← hXa]
        calc Polynomial.aeval φ (X - C a) (Polynomial.aeval φ (w * q) v)
            = Polynomial.aeval φ ((X - C a) * (w * q)) v := by rw [← mul_apply_eq_comp, ← map_mul]
          _ = Polynomial.aeval φ (w * ((X - C a) * q)) v := by ring_nf
          _ = Polynomial.aeval φ w (Polynomial.aeval φ ((X - C a) * q) v) := by
                rw [map_mul, mul_apply_eq_comp]
          _ = 0 := by rw [LinearMap.mem_ker.mp hv, map_zero]
      have hle : (⨆ μ ∈ s, φ.eigenspace μ) ≤ ⨆ μ ∈ Finset.cons a s ha, φ.eigenspace μ :=
        iSup₂_mono' fun μ hμ ↦ ⟨μ, Finset.mem_cons_of_mem hμ, le_rfl⟩
      rw [hv_sum]
      exact add_mem (hle (ih hv₁))
        (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Finset.mem_cons_self a s) hv₂))
  · refine iSup₂_le fun μ hμ x hx ↦ ?_
    rw [LinearMap.mem_ker, aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp hx), eval_prod,
      Finset.prod_eq_zero hμ (by simp), zero_smul]

/-- If `∏ μ ∈ s, (X - C μ)` annihilates `φ` over a field `K`, then `φ` is diagonalizable (in
arbitrary dimension). -/
theorem isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero {φ : Module.End K V} {s : Finset K}
    (h : Polynomial.aeval φ (∏ μ ∈ s, (X - C μ)) = 0) : φ.IsDiagonalizable := by
  rw [isDiagonalizable_iff, eq_top_iff]
  have hker : ⨆ μ ∈ s, φ.eigenspace μ = ⊤ := by
    rw [← ker_aeval_prod_X_sub_C_eq_biSup_eigenspace, h, LinearMap.ker_zero]
  rw [← hker]
  exact iSup₂_le fun μ _ ↦ le_iSup φ.eigenspace μ

/-- Over a field `K` (in arbitrary dimension), if `p : K[X]` is squarefree, splits over `K`, and
annihilates `φ`, then `φ` is diagonalizable. -/
theorem isDiagonalizable_of_squarefree_splits_aeval_eq_zero {φ : Module.End K V} {p : K[X]}
    (hsq : Squarefree p) (hsp : p.Splits) (hφ : Polynomial.aeval φ p = 0) :
    φ.IsDiagonalizable := by
  classical
  have hp0 : p ≠ 0 := hsq.ne_zero
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hnodup : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra! hgt
    rw [count_roots] at hgt
    have hdvd : (X - C a) * (X - C a) ∣ p := by
      rw [← sq]
      exact (pow_dvd_pow (X - C a) hgt).trans (pow_rootMultiplicity_dvd p a)
    exact not_isUnit_X_sub_C a (hsq (X - C a) hdvd)
  have hp_eq : p = C p.leadingCoeff * ∏ μ ∈ p.roots.toFinset, (X - C μ) := by
    conv_lhs => rw [hsp.eq_prod_roots]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hprod : Polynomial.aeval φ (∏ μ ∈ p.roots.toFinset, (X - C μ)) = 0 := by
    rw [hp_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hφ
    exact (smul_eq_zero.mp hφ).resolve_left hlc
  exact isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero hprod

section FiniteDimensional

variable [FiniteDimensional K V]

/-- On a finite-dimensional vector space over `K`, the minimal polynomial of a diagonalizable
endomorphism is squarefree. -/
theorem IsDiagonalizable.minpoly_squarefree {φ : Module.End K V} (hφ : φ.IsDiagonalizable) :
    Squarefree (minpoly K φ) :=
  hφ.isSemisimple.minpoly_squarefree

/-- On a finite-dimensional vector space over `K`, the minimal polynomial of a diagonalizable
endomorphism splits over `K`. -/
theorem IsDiagonalizable.splits_minpoly {φ : Module.End K V} (hφ : φ.IsDiagonalizable) :
    (minpoly K φ).Splits := by
  have hmax : ⨆ μ : K, φ.maxGenEigenspace μ = ⊤ :=
    (hφ.isSemisimple.iSup_maxGenEigenspace_eq_top_iff).mpr (isDiagonalizable_iff.mp hφ)
  have hdvd := minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top hmax
  have hsp : ((∏ μ ∈ (finite_hasEigenvalue φ).toFinset, (X - C μ)) ^ Module.finrank K V).Splits :=
    (Splits.prod fun _ _ ↦ Splits.X_sub_C _).pow _
  have hne : (∏ μ ∈ (finite_hasEigenvalue φ).toFinset, (X - C μ)) ^ Module.finrank K V ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)
  exact hsp.of_dvd hne hdvd

/-- On a finite-dimensional vector space over `K`, `φ` is diagonalizable if and only if its minimal
polynomial splits over `K` and is squarefree. -/
theorem isDiagonalizable_iff_splits_and_squarefree_minpoly {φ : Module.End K V} :
    φ.IsDiagonalizable ↔ (minpoly K φ).Splits ∧ Squarefree (minpoly K φ) :=
  ⟨fun hφ ↦ ⟨hφ.splits_minpoly, hφ.minpoly_squarefree⟩,
    fun ⟨hsp, hsq⟩ ↦
      isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp (minpoly.aeval K φ)⟩

/-- On a finite-dimensional vector space over `K`, `φ` is diagonalizable if and only if `φ` is
semisimple and its minimal polynomial splits over `K`. -/
theorem isDiagonalizable_iff_isSemisimple_and_splits_minpoly {φ : Module.End K V} :
    φ.IsDiagonalizable ↔ φ.IsSemisimple ∧ (minpoly K φ).Splits :=
  ⟨fun hφ ↦ ⟨hφ.isSemisimple, hφ.splits_minpoly⟩,
    fun ⟨hss, hsp⟩ ↦ isDiagonalizable_iff_splits_and_squarefree_minpoly.mpr
      ⟨hsp, hss.minpoly_squarefree⟩⟩

/-- On a finite-dimensional vector space over `K`, `φ` is diagonalizable if and only if it is
annihilated by a squarefree polynomial splitting over `K`. -/
theorem isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero {φ : Module.End K V} :
    φ.IsDiagonalizable ↔ ∃ p : K[X], Squarefree p ∧ p.Splits ∧ Polynomial.aeval φ p = 0 :=
  ⟨fun hφ ↦ ⟨minpoly K φ, hφ.minpoly_squarefree, hφ.splits_minpoly, minpoly.aeval K φ⟩,
    fun ⟨_, hsq, hsp, h⟩ ↦ isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp h⟩

end FiniteDimensional

/-- Over a finite field `K` (in arbitrary dimension), an endomorphism `φ : Module.End K V` is
diagonalizable if and only if `φ ^ Nat.card K = φ`. -/
theorem isDiagonalizable_iff_pow_natCard_eq_self [Finite K] {φ : Module.End K V} :
    φ.IsDiagonalizable ↔ φ ^ Nat.card K = φ := by
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun hφ ↦ LinearMap.ext fun x ↦ ?_, fun hpow ↦ ?_⟩
  · have hx : x ∈ ⨆ μ : K, φ.eigenspace μ := (isDiagonalizable_iff.mp hφ) ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ z hz =>
      have hpow_z : ∀ k : ℕ, (φ ^ k) z = μ ^ k • z := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
            mem_eigenspace_iff.mp hz, smul_smul, pow_succ]
      rw [hpow_z, FiniteField.pow_card, mem_eigenspace_iff.mp hz]
    | zero => simp
    | add _ _ _ _ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
  · obtain ⟨p, hp_char, n, _, hcard⟩ := FiniteField.card' K
    have : CharP K p := hp_char
    have hsep : Separable (X ^ Fintype.card K - X : K[X]) :=
      galois_poly_separable p (Fintype.card K) (hcard ▸ dvd_pow_self p n.ne_zero)
    have hsp : (X ^ Fintype.card K - X : K[X]).Splits := by
      rw [← Nat.card_eq_fintype_card]
      exact splits_X_pow_nat_card_sub_X
    refine isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp ?_
    rw [map_sub, map_pow, aeval_X, hpow, sub_self]

/-- Over a `[Fintype K]` finite field (in arbitrary dimension), `φ : Module.End K V` is
diagonalizable if and only if `φ ^ Fintype.card K = φ`. -/
theorem isDiagonalizable_iff_pow_card_eq_self [Fintype K] {φ : Module.End K V} :
    φ.IsDiagonalizable ↔ φ ^ Fintype.card K = φ := by
  rw [← Nat.card_eq_fintype_card, isDiagonalizable_iff_pow_natCard_eq_self]

end Field

end Module.End

/-! ### 2. Diagonalizable matrices: ring-general closure, similarity, and eigenbases -/

namespace Matrix

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A square matrix `A : Matrix n n R` over a commutative ring `R` is **diagonalizable** if there
exist `u : GL n R` and `d : n → R` such that `u⁻¹ * A * u = Matrix.diagonal d`. -/
def IsDiagonalizable (A : Matrix n n R) : Prop :=
  ∃ (u : GL n R) (d : n → R),
    ((u⁻¹ : GL n R) : Matrix n n R) * A * (u : Matrix n n R) = Matrix.diagonal d

/-- Definitional expansion of `Matrix.IsDiagonalizable`. -/
theorem isDiagonalizable_def (A : Matrix n n R) :
    A.IsDiagonalizable ↔
      ∃ (u : GL n R) (d : n → R),
        ((u⁻¹ : GL n R) : Matrix n n R) * A * (u : Matrix n n R) = Matrix.diagonal d :=
  Iff.rfl

/-- `A.IsDiagonalizable` holds if and only if `u⁻¹ * A * u = Matrix.diagonal d` for some
`u : GL n R` and `d : n → R`. -/
@[grind =] theorem isDiagonalizable_iff {A : Matrix n n R} :
    A.IsDiagonalizable ↔
      ∃ (u : GL n R) (d : n → R),
        ((u⁻¹ : GL n R) : Matrix n n R) * A * (u : Matrix n n R) = Matrix.diagonal d :=
  Iff.rfl

/-- `A` is diagonalizable if and only if `A` is conjugate in the multiplicative monoid
`Matrix n n R` to a diagonal matrix `Matrix.diagonal d`. -/
theorem isDiagonalizable_iff_exists_isConj {A : Matrix n n R} :
    A.IsDiagonalizable ↔ ∃ d : n → R, IsConj A (Matrix.diagonal d) := by
  rw [isDiagonalizable_iff]
  refine ⟨fun ⟨u, d, hu⟩ ↦ ⟨d, u⁻¹, ?_⟩, fun ⟨d, c, hc⟩ ↦ ⟨c⁻¹, d, ?_⟩⟩
  · rw [SemiconjBy, ← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rw [inv_inv, hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Every diagonal matrix `Matrix.diagonal d` is diagonalizable. -/
@[simp] theorem isDiagonalizable_diagonal (d : n → R) :
    (Matrix.diagonal d).IsDiagonalizable :=
  ⟨1, d, by simp⟩

/-- Every matrix satisfying `Matrix.IsDiag` is diagonalizable. -/
theorem IsDiag.isDiagonalizable {A : Matrix n n R} (hA : A.IsDiag) : A.IsDiagonalizable := by
  rw [← hA.diagonal_diag]
  exact isDiagonalizable_diagonal _

/-- The zero matrix is diagonalizable. -/
@[simp] theorem isDiagonalizable_zero : (0 : Matrix n n R).IsDiagonalizable := by
  rw [← Matrix.diagonal_zero]
  exact isDiagonalizable_diagonal 0

/-- The identity matrix is diagonalizable. -/
@[simp] theorem isDiagonalizable_one : (1 : Matrix n n R).IsDiagonalizable := by
  rw [← Matrix.diagonal_one]
  exact isDiagonalizable_diagonal 1

/-- Every scalar matrix `Matrix.scalar n r` is diagonalizable. -/
theorem isDiagonalizable_scalar (r : R) : (Matrix.scalar n r).IsDiagonalizable := by
  simp

/-- Conjugacy in `Matrix n n R` preserves diagonalizability. -/
theorem IsDiagonalizable.of_isConj {A B : Matrix n n R} (hAB : IsConj A B)
    (hA : A.IsDiagonalizable) : B.IsDiagonalizable := by
  obtain ⟨d, hd⟩ := isDiagonalizable_iff_exists_isConj.mp hA
  exact isDiagonalizable_iff_exists_isConj.mpr ⟨d, hAB.symm.trans hd⟩

/-- Conjugacy invariance of `Matrix.IsDiagonalizable`. -/
theorem isDiagonalizable_of_isConj_iff {A B : Matrix n n R} (hAB : IsConj A B) :
    A.IsDiagonalizable ↔ B.IsDiagonalizable :=
  ⟨IsDiagonalizable.of_isConj hAB, IsDiagonalizable.of_isConj hAB.symm⟩

/-- Conjugating `A` by `g : GL n R` as `g⁻¹ * A * g` preserves diagonalizability. -/
theorem IsDiagonalizable.conj {A : Matrix n n R} (hA : A.IsDiagonalizable) (g : GL n R) :
    (((g⁻¹ : GL n R) : Matrix n n R) * A * (g : Matrix n n R)).IsDiagonalizable := by
  refine hA.of_isConj ⟨g⁻¹, ?_⟩
  simp [SemiconjBy, Matrix.mul_assoc]

/-- Conjugating `A` by `g : GL n R` as `g⁻¹ * A * g` preserves diagonalizability in both
directions. -/
@[simp] theorem isDiagonalizable_conj_iff (g : GL n R) {A : Matrix n n R} :
    ((g : Matrix n n R)⁻¹ * A * (g : Matrix n n R)).IsDiagonalizable ↔
      A.IsDiagonalizable := by
  rw [← Matrix.coe_units_inv g]
  exact ⟨fun h ↦ by
    simpa [Matrix.mul_assoc, ← Matrix.mul_assoc (g : Matrix n n R)] using h.conj g⁻¹,
    fun h ↦ h.conj g⟩

/-- Conjugating `A` by `g : GL n R` as `g * A * g⁻¹` preserves diagonalizability in both
directions. -/
@[simp] theorem isDiagonalizable_mul_inv_conj_iff (g : GL n R) {A : Matrix n n R} :
    ((g : Matrix n n R) * A * (g : Matrix n n R)⁻¹).IsDiagonalizable ↔
      A.IsDiagonalizable := by
  rw [← Matrix.coe_units_inv g]
  exact ⟨fun h ↦ by
    simpa [Matrix.mul_assoc, ← Matrix.mul_assoc ((g⁻¹ : GL n R) : Matrix n n R)] using h.conj g,
    fun h ↦ by simpa using h.conj g⁻¹⟩

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves diagonalizability. -/
theorem IsDiagonalizable.reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    {A : Matrix n n R} (hA : A.IsDiagonalizable) :
    (Matrix.reindex e e A).IsDiagonalizable := by
  obtain ⟨d, hd⟩ := isDiagonalizable_iff_exists_isConj.mp hA
  refine isDiagonalizable_iff_exists_isConj.mpr ⟨d ∘ e.symm, ?_⟩
  have hmap := (Matrix.reindexRingEquiv R e).toMonoidHom.map_isConj hd
  simpa [Matrix.coe_reindexRingEquiv] using hmap

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves diagonalizability in
both directions. -/
theorem isDiagonalizable_reindex_iff {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    {A : Matrix n n R} :
    (Matrix.reindex e e A).IsDiagonalizable ↔ A.IsDiagonalizable :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Simultaneous row and column submatrix reindexing along `e : m ≃ n` preserves diagonalizability
in both directions. -/
@[simp] theorem isDiagonalizable_submatrix_iff {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) {A : Matrix n n R} :
    (A.submatrix e e).IsDiagonalizable ↔ A.IsDiagonalizable :=
  isDiagonalizable_reindex_iff e.symm

/-- Transposition preserves diagonalizability over any commutative ring. -/
@[simp] theorem isDiagonalizable_transpose_iff {A : Matrix n n R} :
    Aᵀ.IsDiagonalizable ↔ A.IsDiagonalizable := by
  have hfwd : ∀ {M : Matrix n n R}, M.IsDiagonalizable → Mᵀ.IsDiagonalizable := by
    rintro M ⟨u, d, hu⟩
    let v : GL n R := ⟨(u⁻¹ : GL n R)ᵀ, (u : Matrix n n R)ᵀ,
      by rw [← transpose_mul, Units.mul_inv, transpose_one],
      by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
    refine ⟨v, d, ?_⟩
    have hv : ((v⁻¹ : GL n R) : Matrix n n R) * Mᵀ * (v : Matrix n n R) =
        (((u⁻¹ : GL n R) : Matrix n n R) * M * (u : Matrix n n R))ᵀ := by
      simp [v, transpose_mul, Matrix.mul_assoc]
    rw [hv, hu, diagonal_transpose]
  exact ⟨fun h ↦ transpose_transpose A ▸ hfwd h, hfwd⟩

/-- Applying a ring homomorphism `f : R →+* S` entrywise preserves matrix diagonalizability. -/
theorem IsDiagonalizable.map {S : Type*} [CommRing S] (f : R →+* S) {A : Matrix n n R}
    (hA : A.IsDiagonalizable) : (A.map f).IsDiagonalizable := by
  obtain ⟨d, hd⟩ := isDiagonalizable_iff_exists_isConj.mp hA
  refine isDiagonalizable_iff_exists_isConj.mpr ⟨f ∘ d, ?_⟩
  have hmap := f.mapMatrix.toMonoidHom.map_isConj hd
  have hdiag : f.mapMatrix (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  change IsConj (A.map f) (f.mapMatrix (Matrix.diagonal d)) at hmap
  rwa [hdiag] at hmap

private lemma units_conj_aeval (u : GL n R) (A : Matrix n n R) (p : R[X]) :
    ((u⁻¹ : GL n R) : Matrix n n R) * Polynomial.aeval A p * (u : Matrix n n R) =
      Polynomial.aeval (((u⁻¹ : GL n R) : Matrix n n R) * A * (u : Matrix n n R)) p := by
  let φ : Matrix n n R →ₐ[R] Matrix n n R :=
    { toFun := fun M ↦ ((u⁻¹ : GL n R) : Matrix n n R) * M * (u : Matrix n n R)
      map_one' := by simp
      map_mul' := fun M N ↦ by
        calc ((u⁻¹ : GL n R) : Matrix n n R) * (M * N) * (u : Matrix n n R)
            = ((u⁻¹ : GL n R) : Matrix n n R) * M *
                ((u : Matrix n n R) * ((u⁻¹ : GL n R) : Matrix n n R)) * N *
                (u : Matrix n n R) := by simp [Matrix.mul_assoc]
          _ = (((u⁻¹ : GL n R) : Matrix n n R) * M * (u : Matrix n n R)) *
                (((u⁻¹ : GL n R) : Matrix n n R) * N * (u : Matrix n n R)) := by
                simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          Units.inv_mul] }
  exact (Polynomial.aeval_algHom_apply φ A p).symm

private lemma aeval_diagonal (d : n → R) (p : R[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, hp₁, hp₂]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k a ih =>
    have hEq : C a * X ^ (k + 1) = (C a * X ^ k) * X := by ring
    rw [hEq, map_mul, aeval_X, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, eval_mul]

/-- Evaluating any polynomial `p : R[X]` at a diagonalizable matrix `A` yields a diagonalizable
matrix. -/
theorem IsDiagonalizable.aeval {A : Matrix n n R} (hA : A.IsDiagonalizable) (p : R[X]) :
    (Polynomial.aeval A p).IsDiagonalizable := by
  obtain ⟨u, d, hu⟩ := hA
  exact ⟨u, fun i ↦ p.eval (d i), by rw [units_conj_aeval, hu, aeval_diagonal]⟩

/-- Scaling a diagonalizable matrix `A` by `c : R` preserves diagonalizability. -/
theorem IsDiagonalizable.smul {A : Matrix n n R} (hA : A.IsDiagonalizable) (c : R) :
    (c • A).IsDiagonalizable := by
  obtain ⟨u, d, hu⟩ := hA
  exact ⟨u, c • d, by rw [Matrix.mul_smul, Matrix.smul_mul, hu, diagonal_smul]⟩

/-- Negation preserves matrix diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_neg_iff {A : Matrix n n R} :
    (-A).IsDiagonalizable ↔ A.IsDiagonalizable :=
  ⟨fun h ↦ by simpa using h.smul (-1 : R), fun h ↦ by simpa using h.smul (-1 : R)⟩

/-- Adding `c • 1` to a diagonalizable matrix preserves diagonalizability. -/
theorem IsDiagonalizable.add_smul_one {A : Matrix n n R} (hA : A.IsDiagonalizable) (c : R) :
    (A + c • 1).IsDiagonalizable := by
  obtain ⟨u, d, hu⟩ := hA
  refine ⟨u, fun i ↦ d i + c, ?_⟩
  rw [mul_add, add_mul, hu, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.inv_mul]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Shifting a matrix by `c • 1` preserves diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_add_smul_one_iff {A : Matrix n n R} (c : R) :
    (A + c • 1).IsDiagonalizable ↔ A.IsDiagonalizable :=
  ⟨fun h ↦ by
    have h' := h.add_smul_one (-c)
    rwa [neg_smul, add_neg_cancel_right] at h',
    fun h ↦ h.add_smul_one c⟩

/-- Subtracting `c • 1` preserves matrix diagonalizability in both directions. -/
@[simp] theorem isDiagonalizable_sub_smul_one_iff {A : Matrix n n R} (c : R) :
    (A - c • 1).IsDiagonalizable ↔ A.IsDiagonalizable := by
  rw [sub_eq_add_neg, ← neg_smul, isDiagonalizable_add_smul_one_iff]

/-- Subtracting `c • 1` from a diagonalizable matrix preserves diagonalizability. -/
theorem IsDiagonalizable.sub_smul_one {A : Matrix n n R} (hA : A.IsDiagonalizable) (c : R) :
    (A - c • 1).IsDiagonalizable :=
  (isDiagonalizable_sub_smul_one_iff c).mpr hA

/-- Every power `A ^ k` of a diagonalizable matrix `A` is diagonalizable. -/
theorem IsDiagonalizable.pow {A : Matrix n n R} (hA : A.IsDiagonalizable) (k : ℕ) :
    (A ^ k).IsDiagonalizable := by
  simpa using hA.aeval (X ^ k : R[X])

/-- Over any commutative ring `R`, `A : Matrix n n R` is diagonalizable if and only if `n → R`
admits an `R`-basis `b` mapped by `A *ᵥ ·` to scalar multiples `d i • b i`. -/
theorem isDiagonalizable_iff_exists_basis {A : Matrix n n R} :
    A.IsDiagonalizable ↔
      ∃ (b : Module.Basis n R (n → R)) (d : n → R), ∀ i, A *ᵥ b i = d i • b i := by
  refine ⟨fun ⟨u, d, hu⟩ ↦ ?_, fun ⟨b, d, hb⟩ ↦ ?_⟩
  · let eu : (n → R) ≃ₗ[R] (n → R) :=
      LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R)
        (Units.map Matrix.toLinAlgEquiv'.toMonoidHom u)
    refine ⟨(Pi.basisFun R n).map eu, d, fun i ↦ ?_⟩
    have hAu : A * (u : Matrix n n R) = (u : Matrix n n R) * Matrix.diagonal d := by
      calc A * (u : Matrix n n R)
          = (u : Matrix n n R) * (((u⁻¹ : GL n R) : Matrix n n R) * A * (u : Matrix n n R)) := by
              simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix n n R)]
        _ = (u : Matrix n n R) * Matrix.diagonal d := by rw [hu]
    change A *ᵥ ((u : Matrix n n R) *ᵥ Pi.basisFun R n i) =
      d i • ((u : Matrix n n R) *ᵥ Pi.basisFun R n i)
    have hdiag : Matrix.diagonal d *ᵥ Pi.basisFun R n i = d i • Pi.basisFun R n i := by
      ext j
      by_cases hij : j = i <;> simp [Pi.basisFun_apply, mulVec_single, hij]
    rw [mulVec_mulVec, hAu, ← mulVec_mulVec, hdiag, mulVec_smul]
  · let e : (n → R) ≃ₗ[R] (n → R) := b.equiv (Pi.basisFun R n) (Equiv.refl n)
    have hconj : e.conj A.toLin' = (Matrix.diagonal d).toLin' := by
      refine (Pi.basisFun R n).ext fun i ↦ ?_
      have hesymm : e.symm (Pi.basisFun R n i) = b i := by
        rw [Module.Basis.equiv_symm, Equiv.refl_symm, Module.Basis.equiv_apply, Equiv.refl_apply]
      have heb : e (b i) = Pi.basisFun R n i := by
        rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      rw [LinearEquiv.conj_apply_apply, hesymm]
      change e (A *ᵥ b i) = Matrix.diagonal d *ᵥ Pi.basisFun R n i
      rw [hb i, map_smul, heb]
      ext j
      by_cases hij : j = i <;> simp [Pi.basisFun_apply, mulVec_single, hij]
    have horb : Matrix.diagonal d ∈ MulAction.orbit (ConjAct (GL n R)) A :=
      Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr ⟨e, hconj⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
    refine ⟨g.ofConjAct⁻¹, d, ?_⟩
    simpa [ConjAct.units_smul_def] using hg

/-- Over a nontrivial commutative ring `R`, a diagonalizable matrix `A : Matrix n n R` admits an
`R`-basis of `n → R` consisting of eigenvectors `Module.End.HasEigenvector` of `A.toLin'`. -/
theorem IsDiagonalizable.exists_basis_eigenvector [Nontrivial R] {A : Matrix n n R}
    (hA : A.IsDiagonalizable) :
    ∃ (b : Module.Basis n R (n → R)) (d : n → R),
      ∀ i, Module.End.HasEigenvector A.toLin' (d i) (b i) := by
  obtain ⟨b, d, hb⟩ := isDiagonalizable_iff_exists_basis.mp hA
  exact ⟨b, d, fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hb i), b.ne_zero i⟩⟩

/-- Over any commutative ring `R`, if `A : Matrix n n R` is diagonalizable, then `A.toLin'` is a
diagonalizable endomorphism of `n → R`. -/
theorem IsDiagonalizable.isDiagonalizable_toLin' {A : Matrix n n R} (hA : A.IsDiagonalizable) :
    Module.End.IsDiagonalizable A.toLin' := by
  obtain ⟨b, d, hb⟩ := isDiagonalizable_iff_exists_basis.mp hA
  exact b.isDiagonalizable_of_apply_eq_smul hb

/-- Over any commutative ring `R`, the heterogeneously-sized block-diagonal matrix
`Matrix.blockDiagonal' M` is diagonalizable whenever every block `M i` is diagonalizable. -/
theorem IsDiagonalizable.blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) R} (h : ∀ i, (M i).IsDiagonalizable) :
    (Matrix.blockDiagonal' M).IsDiagonalizable := by
  choose u d hu using h
  let U : (∀ i, Matrix (m' i) (m' i) R)ˣ :=
    ⟨fun i ↦ (u i : Matrix (m' i) (m' i) R),
      fun i ↦ (((u i)⁻¹ : GL (m' i) R) : Matrix (m' i) (m' i) R),
      funext fun i ↦ Units.mul_inv (u i), funext fun i ↦ Units.inv_mul (u i)⟩
  let W : GL (Σ i, m' i) R := Units.map (Matrix.blockDiagonal'RingHom m' R).toMonoidHom U
  refine ⟨W, fun ik ↦ d ik.1 ik.2, ?_⟩
  have hW : (W : Matrix (Σ i, m' i) (Σ i, m' i) R) =
      Matrix.blockDiagonal' (fun i ↦ (u i : Matrix (m' i) (m' i) R)) := rfl
  have hWinv : ((W⁻¹ : GL (Σ i, m' i) R) : Matrix (Σ i, m' i) (Σ i, m' i) R) =
      Matrix.blockDiagonal' (fun i ↦ (((u i)⁻¹ : GL (m' i) R) : Matrix (m' i) (m' i) R)) := rfl
  rw [hWinv, hW, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp_rw [hu, Matrix.blockDiagonal'_diagonal]

/-- Over any commutative ring `R`, the homogeneously-sized block-diagonal matrix
`Matrix.blockDiagonal M` is diagonalizable whenever every block `M i` is diagonalizable. -/
theorem IsDiagonalizable.blockDiagonal {o : Type*} [Fintype o] [DecidableEq o]
    {M : o → Matrix n n R} (h : ∀ i, (M i).IsDiagonalizable) :
    (Matrix.blockDiagonal M).IsDiagonalizable := by
  choose u d hu using h
  let U : (o → Matrix n n R)ˣ :=
    ⟨fun i ↦ (u i : Matrix n n R), fun i ↦ (((u i)⁻¹ : GL n R) : Matrix n n R),
      funext fun i ↦ Units.mul_inv (u i), funext fun i ↦ Units.inv_mul (u i)⟩
  let W : GL (n × o) R := Units.map (Matrix.blockDiagonalRingHom n o R).toMonoidHom U
  refine ⟨W, fun ik ↦ d ik.2 ik.1, ?_⟩
  have hW : (W : Matrix (n × o) (n × o) R) =
      Matrix.blockDiagonal (fun i ↦ (u i : Matrix n n R)) := rfl
  have hWinv : ((W⁻¹ : GL (n × o) R) : Matrix (n × o) (n × o) R) =
      Matrix.blockDiagonal (fun i ↦ (((u i)⁻¹ : GL n R) : Matrix n n R)) := rfl
  rw [hWinv, hW, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  simp_rw [hu, Matrix.blockDiagonal_diagonal]

/-- Over any commutative ring `R`, the `2 × 2` block-diagonal matrix `Matrix.fromBlocks A 0 0 D`
is diagonalizable whenever `A` and `D` are diagonalizable. -/
theorem IsDiagonalizable.fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n R} {D : Matrix m m R}
    (hA : A.IsDiagonalizable) (hD : D.IsDiagonalizable) :
    (Matrix.fromBlocks A 0 0 D).IsDiagonalizable := by
  obtain ⟨u, d₁, hu⟩ := hA
  obtain ⟨v, d₂, hv⟩ := hD
  let w : GL (n ⊕ m) R :=
    ⟨Matrix.fromBlocks (u : Matrix n n R) 0 0 (v : Matrix m m R),
      Matrix.fromBlocks ((u⁻¹ : GL n R) : Matrix n n R) 0 0 ((v⁻¹ : GL m R) : Matrix m m R),
      by simp [fromBlocks_multiply],
      by simp [fromBlocks_multiply]⟩
  refine ⟨w, Sum.elim d₁ d₂, ?_⟩
  have hw : ((w⁻¹ : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R) =
      Matrix.fromBlocks ((u⁻¹ : GL n R) : Matrix n n R) 0 0 ((v⁻¹ : GL m R) : Matrix m m R) := rfl
  have hw' : (w : Matrix (n ⊕ m) (n ⊕ m) R) =
      Matrix.fromBlocks (u : Matrix n n R) 0 0 (v : Matrix m m R) := rfl
  rw [hw, hw', fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hu, hv, fromBlocks_diagonal]

end CommRing

/-! ### 3. Splitting, semisimplicity, block-diagonal, and finite-field criteria over fields -/

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma toLin'_aeval (A : Matrix n n K) (p : K[X]) :
    (Matrix.toLin' (Polynomial.aeval A p) : Module.End K (n → K)) =
      Polynomial.aeval (Matrix.toLin' A : Module.End K (n → K)) p :=
  (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := n)).toAlgHom A p).symm

/-- Over a field `K`, a square matrix `A : Matrix n n K` is diagonalizable if and only if its
associated linear endomorphism `Matrix.toLin' A` is diagonalizable. -/
theorem isDiagonalizable_iff_isDiagonalizable_toLin' {A : Matrix n n K} :
    A.IsDiagonalizable ↔ Module.End.IsDiagonalizable (Matrix.toLin' A) := by
  refine ⟨IsDiagonalizable.isDiagonalizable_toLin', fun hlin ↦ ?_⟩
  classical
  let φ : Module.End K (n → K) := Matrix.toLin' A
  have hInt : DirectSum.IsInternal φ.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      φ.eigenspaces_iSupIndep (Module.End.isDiagonalizable_iff.mp hlin)
  let b_eig := fun μ : K ↦ Module.Basis.ofVectorSpace K (φ.eigenspace μ)
  let b₀ := hInt.collectedBasis b_eig
  let e := b₀.indexEquiv (Pi.basisFun K n)
  refine isDiagonalizable_iff_exists_basis.mpr ⟨b₀.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.mp (hInt.collectedBasis_mem b_eig (e.symm i))

/-- Over a field `K`, the minimal polynomial of a diagonalizable matrix splits over `K`. -/
theorem IsDiagonalizable.splits_minpoly {A : Matrix n n K} (hA : A.IsDiagonalizable) :
    (minpoly K A).Splits := by
  have hmin : minpoly K (Matrix.toLin' A) = minpoly K A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  rw [← hmin]
  exact (isDiagonalizable_iff_isDiagonalizable_toLin'.mp hA).splits_minpoly

/-- Over a field `K`, the minimal polynomial of a diagonalizable matrix is squarefree. -/
theorem IsDiagonalizable.minpoly_squarefree {A : Matrix n n K} (hA : A.IsDiagonalizable) :
    Squarefree (minpoly K A) := by
  have hmin : minpoly K (Matrix.toLin' A) = minpoly K A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  rw [← hmin]
  exact (isDiagonalizable_iff_isDiagonalizable_toLin'.mp hA).minpoly_squarefree

/-- Over a field `K`, `A : Matrix n n K` is diagonalizable if and only if `minpoly K A` splits
over `K` and is squarefree. -/
theorem isDiagonalizable_iff_splits_and_squarefree_minpoly {A : Matrix n n K} :
    A.IsDiagonalizable ↔ (minpoly K A).Splits ∧ Squarefree (minpoly K A) := by
  have hmin : minpoly K (Matrix.toLin' A) = minpoly K A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  rw [isDiagonalizable_iff_isDiagonalizable_toLin',
    Module.End.isDiagonalizable_iff_splits_and_squarefree_minpoly, hmin]

/-- Over a field `K`, `A : Matrix n n K` is diagonalizable if and only if `A.toLin'` is semisimple
and `minpoly K A` splits over `K`. -/
theorem isDiagonalizable_iff_isSemisimple_and_splits_minpoly {A : Matrix n n K} :
    A.IsDiagonalizable ↔ Module.End.IsSemisimple A.toLin' ∧ (minpoly K A).Splits := by
  have hmin : minpoly K (Matrix.toLin' A) = minpoly K A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  rw [isDiagonalizable_iff_isDiagonalizable_toLin',
    Module.End.isDiagonalizable_iff_isSemisimple_and_splits_minpoly, hmin]

/-- Over a field `K`, `A : Matrix n n K` is diagonalizable if and only if `A` is annihilated by a
squarefree polynomial splitting over `K`. -/
theorem isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero {A : Matrix n n K} :
    A.IsDiagonalizable ↔ ∃ p : K[X], Squarefree p ∧ p.Splits ∧ Polynomial.aeval A p = 0 := by
  rw [isDiagonalizable_iff_isDiagonalizable_toLin',
    Module.End.isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← toLin'_aeval, ← Matrix.toLinAlgEquiv'.injective.eq_iff, map_zero]
  rfl

/-- Over a field `K`, if `p : K[X]` is squarefree, splits over `K`, and `aeval A p = 0`, then `A`
is diagonalizable. -/
theorem isDiagonalizable_of_squarefree_splits_aeval_eq_zero {A : Matrix n n K} {p : K[X]}
    (hsq : Squarefree p) (hsp : p.Splits) (hA : Polynomial.aeval A p = 0) :
    A.IsDiagonalizable :=
  isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero.mpr ⟨p, hsq, hsp, hA⟩

/-- If `∏ μ ∈ s, (X - C μ)` annihilates `A : Matrix n n K`, then `A` is diagonalizable. -/
theorem isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero {A : Matrix n n K} {s : Finset K}
    (h : Polynomial.aeval A (∏ μ ∈ s, (X - C μ)) = 0) : A.IsDiagonalizable := by
  rw [isDiagonalizable_iff_isDiagonalizable_toLin']
  refine Module.End.isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero (s := s) ?_
  rw [← toLin'_aeval, h, map_zero]

/-- If `∏ μ ∈ s, (X - C μ)` annihilates `A : Matrix n n K`, then `spectrum K A ⊆ s`. -/
theorem spectrum_subset_of_aeval_prod_X_sub_C_eq_zero {A : Matrix n n K} {s : Finset K}
    (h : Polynomial.aeval A (∏ μ ∈ s, (X - C μ)) = 0) : spectrum K A ⊆ (s : Set K) := by
  intro μ hμ
  obtain ⟨v, hv0, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hlin : Polynomial.aeval (A.toLin' : Module.End K (n → K)) (∏ ν ∈ s, (X - C ν)) = 0 := by
    rw [← toLin'_aeval, h, map_zero]
  have hAv' : (A.toLin' : Module.End K (n → K)) v = μ • v := hAv
  have heval : (∏ ν ∈ s, (X - C ν)).eval μ • v = 0 := by
    rw [← Module.End.aeval_apply_of_mem_apply_eq_smul (p := ∏ ν ∈ s, (X - C ν)) hAv', hlin,
      LinearMap.zero_apply]
  have hprod0 : ∏ ν ∈ s, (μ - ν) = 0 := by
    simpa [eval_prod] using (smul_eq_zero.mp heval).resolve_right hv0
  obtain ⟨ν, hνs, hμν⟩ := Finset.prod_eq_zero_iff.mp hprod0
  rwa [sub_eq_zero.mp hμν]

/-- `∏ μ ∈ s, (X - C μ)` annihilates `A : Matrix n n K` if and only if `A` is diagonalizable and
`spectrum K A ⊆ s`. -/
theorem aeval_prod_X_sub_C_eq_zero_iff {A : Matrix n n K} {s : Finset K} :
    Polynomial.aeval A (∏ μ ∈ s, (X - C μ)) = 0 ↔
      A.IsDiagonalizable ∧ spectrum K A ⊆ (s : Set K) := by
  refine ⟨fun h ↦ ⟨isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero h,
    spectrum_subset_of_aeval_prod_X_sub_C_eq_zero h⟩, ?_⟩
  rintro ⟨⟨u, d, hu⟩, hs⟩
  have hspec : spectrum K (Matrix.diagonal d) = spectrum K A := by
    let φ : Matrix n n K ≃ₐ[K] Matrix n n K :=
      { toFun := fun M ↦ ((u⁻¹ : GL n K) : Matrix n n K) * M * (u : Matrix n n K)
        invFun := fun M ↦ (u : Matrix n n K) * M * ((u⁻¹ : GL n K) : Matrix n n K)
        left_inv := fun M ↦ by simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix n n K)]
        right_inv := fun M ↦ by
          calc ((u⁻¹ : GL n K) : Matrix n n K) *
                ((u : Matrix n n K) * M * ((u⁻¹ : GL n K) : Matrix n n K)) * (u : Matrix n n K)
              = (((u⁻¹ : GL n K) : Matrix n n K) * (u : Matrix n n K)) * M *
                  (((u⁻¹ : GL n K) : Matrix n n K) * (u : Matrix n n K)) := by
                  simp [Matrix.mul_assoc]
            _ = M := by simp
        map_mul' := fun M N ↦ by simp [Matrix.mul_assoc]
        map_add' := fun M N ↦ by simp [mul_add, add_mul]
        map_smul' := fun r M ↦ by simp }
    have hφ := AlgEquiv.spectrum_eq φ A
    change spectrum K (((u⁻¹ : GL n K) : Matrix n n K) * A * (u : Matrix n n K)) =
      spectrum K A at hφ
    rwa [hu] at hφ
  have hd_mem (i : n) : d i ∈ s := by
    have hdi : d i ∈ spectrum K A := by
      rw [← hspec, spectrum_diagonal]
      exact ⟨i, rfl⟩
    exact hs hdi
  have hdiag0 : Polynomial.aeval (Matrix.diagonal d) (∏ μ ∈ s, (X - C μ)) = 0 := by
    rw [aeval_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [eval_prod, Finset.prod_eq_zero (hd_mem i) (sub_self (d i))]
    · simp [hij]
  have hconj := units_conj_aeval u A (∏ μ ∈ s, (X - C μ))
  rw [hu, hdiag0] at hconj
  calc Polynomial.aeval A (∏ μ ∈ s, (X - C μ))
      = (u : Matrix n n K) *
          (((u⁻¹ : GL n K) : Matrix n n K) * Polynomial.aeval A (∏ μ ∈ s, (X - C μ)) *
            (u : Matrix n n K)) * ((u⁻¹ : GL n K) : Matrix n n K) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix n n K)]
    _ = 0 := by rw [hconj, mul_zero, zero_mul]

/-- Every idempotent matrix (`IsIdempotentElem A`, i.e. `A * A = A`) over a field is
diagonalizable. -/
theorem isDiagonalizable_of_isIdempotentElem {A : Matrix n n K} (hA : IsIdempotentElem A) :
    A.IsDiagonalizable := by
  classical
  refine isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero (s := ({0, 1} : Finset K)) ?_
  rw [Finset.prod_pair zero_ne_one]
  have hpoly : (X - C (0 : K)) * (X - C (1 : K)) = X ^ 2 - X := by
    simp only [map_zero, map_one]
    ring
  rw [hpoly, map_sub, map_pow, aeval_X, sq, hA.eq, sub_self]

/-- Over a field of characteristic not `2`, every involutive matrix (`A ^ 2 = 1`) is
diagonalizable. -/
theorem isDiagonalizable_of_sq_eq_one (h2 : (2 : K) ≠ 0) {A : Matrix n n K} (hA : A ^ 2 = 1) :
    A.IsDiagonalizable := by
  classical
  have hne : (1 : K) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  refine isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero (s := ({1, -1} : Finset K)) ?_
  rw [Finset.prod_pair hne]
  have hpoly : (X - C (1 : K)) * (X - C (-1 : K)) = X ^ 2 - 1 := by
    simp only [map_one, map_neg]
    ring
  rw [hpoly, map_sub, map_pow, map_one, aeval_X, hA, sub_self]

/-- Over a field `K`, the heterogeneously-sized block-diagonal matrix `Matrix.blockDiagonal' M` is
diagonalizable if and only if every diagonal block `M i` is diagonalizable. -/
@[simp] theorem isDiagonalizable_blockDiagonal'_iff {o : Type*} [Fintype o] [DecidableEq o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) K} :
    (Matrix.blockDiagonal' M).IsDiagonalizable ↔ ∀ i, (M i).IsDiagonalizable := by
  refine ⟨fun h i ↦ ?_, IsDiagonalizable.blockDiagonal'⟩
  obtain ⟨p, hsq, hsp, hp⟩ :=
    isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero.mp h
  let φ : (∀ j, Matrix (m' j) (m' j) K) →ₐ[K] Matrix (Σ j, m' j) (Σ j, m' j) K :=
    { Matrix.blockDiagonal'RingHom m' K with
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (Matrix.blockDiagonal'_smul r 1).trans (by rw [Matrix.blockDiagonal'_one]) }
  have hφ : Matrix.blockDiagonal' (fun j ↦ Polynomial.aeval (M j) p) = 0 := by
    have hcomp := Polynomial.aeval_algHom_apply φ M p
    have hpi : Polynomial.aeval M p = fun j ↦ Polynomial.aeval (M j) p := by
      funext j
      exact (Polynomial.aeval_algHom_apply
        (Pi.evalAlgHom K (fun j ↦ Matrix (m' j) (m' j) K) j) M p).symm
    change φ (fun j ↦ Polynomial.aeval (M j) p) = 0
    rw [← hpi, ← hcomp]
    exact hp
  rw [← Matrix.blockDiagonal'_zero, Matrix.blockDiagonal'_inj] at hφ
  exact isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp (congr_fun hφ i)

/-- Over a field `K`, the homogeneously-sized block-diagonal matrix `Matrix.blockDiagonal M` is
diagonalizable if and only if every diagonal block `M i` is diagonalizable. -/
@[simp] theorem isDiagonalizable_blockDiagonal_iff {o : Type*} [Fintype o] [DecidableEq o]
    {M : o → Matrix n n K} :
    (Matrix.blockDiagonal M).IsDiagonalizable ↔ ∀ i, (M i).IsDiagonalizable := by
  refine ⟨fun h i ↦ ?_, IsDiagonalizable.blockDiagonal⟩
  obtain ⟨p, hsq, hsp, hp⟩ :=
    isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero.mp h
  let φ : (o → Matrix n n K) →ₐ[K] Matrix (n × o) (n × o) K :=
    { Matrix.blockDiagonalRingHom n o K with
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (Matrix.blockDiagonal_smul r 1).trans (by rw [Matrix.blockDiagonal_one]) }
  have hφ : Matrix.blockDiagonal (fun j ↦ Polynomial.aeval (M j) p) = 0 := by
    have hcomp := Polynomial.aeval_algHom_apply φ M p
    have hpi : Polynomial.aeval M p = fun j ↦ Polynomial.aeval (M j) p := by
      funext j
      exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom K (fun _ ↦ Matrix n n K) j) M p).symm
    change φ (fun j ↦ Polynomial.aeval (M j) p) = 0
    rw [← hpi, ← hcomp]
    exact hp
  rw [← Matrix.blockDiagonal_zero, Matrix.blockDiagonal_inj] at hφ
  exact isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp (congr_fun hφ i)

private lemma aeval_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (D : Matrix m m K) (p : K[X]) :
    Polynomial.aeval (Matrix.fromBlocks A 0 0 D) p =
      Matrix.fromBlocks (Polynomial.aeval A p) 0 0 (Polynomial.aeval D p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, hp₁, hp₂, fromBlocks_add, add_zero]
  | monomial k a ih =>
    have hEq : C a * X ^ (k + 1) = (C a * X ^ k) * X := by ring
    rw [hEq]
    generalize C a * X ^ k = q at ih ⊢
    rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, aeval_X, ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Over a field `K`, `Matrix.fromBlocks A 0 0 D` is diagonalizable if and only if both `A` and
`D` are diagonalizable. -/
@[simp] theorem isDiagonalizable_fromBlocks_zero_iff {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n K} {D : Matrix m m K} :
    (Matrix.fromBlocks A 0 0 D).IsDiagonalizable ↔ A.IsDiagonalizable ∧ D.IsDiagonalizable := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hD⟩ ↦ hA.fromBlocks_zero hD⟩
  obtain ⟨p, hsq, hsp, hp⟩ :=
    isDiagonalizable_iff_exists_squarefree_splits_aeval_eq_zero.mp h
  rw [aeval_fromBlocks_zero, ← fromBlocks_zero, fromBlocks_inj] at hp
  exact ⟨isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp hp.1,
    isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsq hsp hp.2.2.2⟩

/-- Over a finite field `K`, a square matrix `A : Matrix n n K` is diagonalizable if and only if
`A ^ Nat.card K = A`. -/
theorem isDiagonalizable_iff_pow_natCard_eq_self [Finite K] {A : Matrix n n K} :
    A.IsDiagonalizable ↔ A ^ Nat.card K = A := by
  rw [isDiagonalizable_iff_isDiagonalizable_toLin',
    Module.End.isDiagonalizable_iff_pow_natCard_eq_self,
    ← Matrix.toLinAlgEquiv'.injective.eq_iff, map_pow]
  rfl

/-- Over a `[Fintype K]` finite field, `A : Matrix n n K` is diagonalizable if and only if
`A ^ Fintype.card K = A`. -/
theorem isDiagonalizable_iff_pow_card_eq_self [Fintype K] {A : Matrix n n K} :
    A.IsDiagonalizable ↔ A ^ Fintype.card K = A := by
  rw [← Nat.card_eq_fintype_card, isDiagonalizable_iff_pow_natCard_eq_self]

end Field

/-! ### 4. Concrete two-by-two witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Every `2 × 2` companion matrix `TauCeti.companionFinTwo t d` over a nontrivial commutative ring
is non-diagonal (`¬ IsDiag`), since its `(1, 0)` entry equals `1 ≠ 0`. -/
theorem not_isDiag_companionFinTwo {R : Type*} [CommRing R] [Nontrivial R] (t d : R) :
    ¬ (TauCeti.companionFinTwo t d).IsDiag := by
  intro h
  have h10 : TauCeti.companionFinTwo t d 1 0 = 0 := h (by decide)
  rw [TauCeti.companionFinTwo_def] at h10
  exact one_ne_zero h10

/-- The non-diagonal `2 × 2` swap matrix `TauCeti.companionFinTwo 0 (-1)` (`[[0, 1], [1, 0]]`) is
diagonalizable over every field `K` of characteristic not `2`. -/
theorem isDiagonalizable_companionFinTwo_zero_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (TauCeti.companionFinTwo (0 : K) (-1)).IsDiagonalizable := by
  refine isDiagonalizable_of_sq_eq_one h2 ?_
  rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
    TauCeti.det_companionFinTwo, zero_smul, neg_smul, one_smul, zero_sub, neg_neg]

/-- Positive `2 × 2` witness over `ℚ`: `TauCeti.companionFinTwo 0 (-1)` is non-diagonal and
diagonalizable. -/
theorem isDiagonalizable_companionFinTwo_fin2_rat :
    ¬ (TauCeti.companionFinTwo (0 : ℚ) (-1)).IsDiag ∧
      (TauCeti.companionFinTwo (0 : ℚ) (-1)).IsDiagonalizable :=
  ⟨not_isDiag_companionFinTwo 0 (-1), isDiagonalizable_companionFinTwo_zero_neg_one (by norm_num)⟩

/-- Positive `2 × 2` witness over `ZMod 3`: `TauCeti.companionFinTwo 0 (-1)` is non-diagonal,
satisfies `A ^ 3 = A`, and is diagonalizable. -/
theorem isDiagonalizable_companionFinTwo_fin2_zmod3 :
    ¬ (TauCeti.companionFinTwo (0 : ZMod 3) (-1)).IsDiag ∧
      (TauCeti.companionFinTwo (0 : ZMod 3) (-1)) ^ 3 = TauCeti.companionFinTwo 0 (-1) ∧
      (TauCeti.companionFinTwo (0 : ZMod 3) (-1)).IsDiagonalizable := by
  let S : Matrix (Fin 2) (Fin 2) (ZMod 3) := TauCeti.companionFinTwo 0 (-1)
  have hsq : S ^ 2 = 1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
      TauCeti.det_companionFinTwo, zero_smul, neg_smul, one_smul, zero_sub, neg_neg]
  have hcube : S ^ 3 = S := by
    calc S ^ 3 = S ^ 2 * S := by rw [pow_succ]
      _ = S := by rw [hsq, one_mul]
  refine ⟨not_isDiag_companionFinTwo 0 (-1), hcube, ?_⟩
  rw [isDiagonalizable_iff_pow_card_eq_self, ZMod.card]
  exact hcube

/-- Characteristic-`2` sharpness witness: over `ZMod 2`, `S = TauCeti.companionFinTwo 0 (-1)`
satisfies `S ^ 2 = 1 ≠ S` and is not diagonalizable. -/
theorem not_isDiagonalizable_companionFinTwo_fin2_zmod2 :
    (TauCeti.companionFinTwo (0 : ZMod 2) (-1)) ^ 2 = 1 ∧
      ¬ (TauCeti.companionFinTwo (0 : ZMod 2) (-1)).IsDiagonalizable := by
  have hsq : (TauCeti.companionFinTwo (0 : ZMod 2) (-1)) ^ 2 = 1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
      TauCeti.det_companionFinTwo, zero_smul, neg_smul, one_smul, zero_sub, neg_neg]
  refine ⟨hsq, ?_⟩
  rw [isDiagonalizable_iff_pow_card_eq_self, ZMod.card, hsq]
  intro h
  have h10 := congr_fun₂ h 1 0
  rw [TauCeti.companionFinTwo_def] at h10
  exact zero_ne_one h10

/-- Over any nontrivial reduced commutative ring `R`, the nonzero `2 × 2` Jordan nilpotent matrix
`Matrix.single 0 1 1` satisfies `J ≠ 0`, `J ^ 2 = 0`, and `¬ J.IsDiagonalizable`. -/
theorem not_isDiagonalizable_single_zero_one {R : Type*} [CommRing R] [IsReduced R] [Nontrivial R] :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)) ≠ 0 ∧
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)) ^ 2 = 0 ∧
      ¬ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)).IsDiagonalizable := by
  set J : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  have hJ0 : J ≠ 0 := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [J] at h01
  have hJsq : J ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hJ0, hJsq, ?_⟩
  rintro ⟨u, d, hu⟩
  have hd_sq : Matrix.diagonal (d ^ 2) = 0 := by
    rw [← Matrix.diagonal_pow, ← hu]
    calc (((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * J *
          (u : Matrix (Fin 2) (Fin 2) R)) ^ 2
        = ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * J *
            ((u : Matrix (Fin 2) (Fin 2) R) * ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) *
            J * (u : Matrix (Fin 2) (Fin 2) R) := by simp [sq, Matrix.mul_assoc]
      _ = ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * (J ^ 2) *
            (u : Matrix (Fin 2) (Fin 2) R) := by simp [sq, Matrix.mul_assoc]
      _ = 0 := by rw [hJsq, mul_zero, zero_mul]
  have hd0 : d = 0 := by
    ext i
    have hi : d i ^ 2 = 0 := by
      simpa [Pi.pow_apply] using congr_fun₂ hd_sq i i
    exact IsNilpotent.eq_zero ⟨2, hi⟩
  have hu0 : ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * J *
      (u : Matrix (Fin 2) (Fin 2) R) = 0 := by
    rw [hu, hd0]
    simp
  refine hJ0 ?_
  calc J = (u : Matrix (Fin 2) (Fin 2) R) *
        (((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * J * (u : Matrix (Fin 2) (Fin 2) R)) *
        ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin 2) (Fin 2) R)]
    _ = 0 := by rw [hu0, mul_zero, zero_mul]

/-- Over any field `K`, the minimal polynomial of the `2 × 2` Jordan nilpotent block
`Matrix.single 0 1 1` equals `X ^ 2`. -/
theorem minpoly_single_zero_one_fin2 {K : Type*} [Field K] :
    minpoly K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K)) = X ^ 2 := by
  set J : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1
  have hJsq : J ^ 2 = 0 := not_isDiagonalizable_single_zero_one.2.1
  have hJ2 : Polynomial.aeval J (X ^ 2 : K[X]) = 0 := by
    rw [map_pow, aeval_X, hJsq]
  have hdvd : minpoly K J ∣ (X ^ 2 : K[X]) := minpoly.dvd K J hJ2
  have hmonic : (minpoly K J).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral J)
  have hpos : 0 < (minpoly K J).natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral J)
  have hle : (minpoly K J).natDegree ≤ 2 :=
    (natDegree_le_of_dvd hdvd (pow_ne_zero 2 X_ne_zero)).trans_eq (natDegree_X_pow 2)
  have hne1 : (minpoly K J).natDegree ≠ 1 := by
    intro hdeg1
    have hc := hmonic.eq_X_add_C hdeg1
    have haev := minpoly.aeval K J
    rw [hc, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at haev
    have h01 := congr_fun₂ haev 0 1
    simp [J] at h01
  have hdeg2 : (minpoly K J).natDegree = 2 := by omega
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonic (monic_X_pow 2) hdvd (by simp [hdeg2])).symm

/-- Squarefreeness sharpness over any field `K`: `J = Matrix.single 0 1 1` has splitting minimal
polynomial `X ^ 2`, which is not squarefree, and `J` is not diagonalizable. -/
theorem splits_and_not_squarefree_minpoly_single_fin2 {K : Type*} [Field K] :
    (minpoly K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K))).Splits ∧
      ¬ Squarefree (minpoly K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K))) ∧
      ¬ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K)).IsDiagonalizable := by
  rw [minpoly_single_zero_one_fin2]
  refine ⟨Splits.X_pow 2, fun hsq ↦ not_isUnit_X (hsq X ⟨1, by ring⟩),
    not_isDiagonalizable_single_zero_one.2.2⟩

/-- Over any field `K` of characteristic not `2`, the rotation companion matrix
`TauCeti.companionFinTwo 0 1` (`[[0, -1], [1, 0]]`) defines a semisimple endomorphism on
`Fin 2 → K`. -/
theorem isSemisimple_toLin'_companionFinTwo_zero_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.End.IsSemisimple (TauCeti.companionFinTwo (0 : K) 1).toLin' := by
  let R₀ : Matrix (Fin 2) (Fin 2) K := TauCeti.companionFinTwo 0 1
  have hR₀_sq : R₀ ^ 2 = -1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
      TauCeti.det_companionFinTwo, zero_smul, one_smul, zero_sub]
  have hsep : Separable (X ^ 2 + 1 : K[X]) := by
    refine ⟨1, -(C (2 : K)⁻¹ * X), ?_⟩
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero, pow_one, Nat.cast_ofNat]
    calc 1 * (X ^ 2 + 1 : K[X]) + -(C (2 : K)⁻¹ * X) * (C (2 : K) * X)
        = X ^ 2 + 1 - (C (2 : K)⁻¹ * C (2 : K)) * X ^ 2 := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h2, map_one, one_mul, add_sub_cancel_left]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  have haev : Polynomial.aeval R₀ (X ^ 2 + 1 : K[X]) = 0 := by
    rw [map_add, map_pow, map_one, aeval_X, hR₀_sq, neg_add_cancel]
  rw [← toLin'_aeval, haev, map_zero]

/-- Over any field `K` in which `-1` is not a square, `TauCeti.companionFinTwo 0 1` is not
diagonalizable. -/
theorem not_isDiagonalizable_companionFinTwo_zero_one_of_forall_sq_ne_neg_one {K : Type*}
    [Field K] (hnsq : ∀ x : K, x ^ 2 ≠ -1) :
    ¬ (TauCeti.companionFinTwo (0 : K) 1).IsDiagonalizable := by
  set R₀ : Matrix (Fin 2) (Fin 2) K := TauCeti.companionFinTwo 0 1
  intro hdiag
  obtain ⟨b, d, hb⟩ := isDiagonalizable_iff_exists_basis.mp hdiag
  have hR₀_sq : R₀ ^ 2 = -1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
      TauCeti.det_companionFinTwo, zero_smul, one_smul, zero_sub]
  have hv : (d 0 ^ 2) • b 0 = -(b 0) := by
    calc (d 0 ^ 2) • b 0 = d 0 • (d 0 • b 0) := by rw [sq, mul_smul]
      _ = R₀ *ᵥ (R₀ *ᵥ b 0) := by rw [hb 0, mulVec_smul, hb 0]
      _ = (R₀ ^ 2) *ᵥ b 0 := by rw [mulVec_mulVec, sq]
      _ = -(b 0) := by rw [hR₀_sq, neg_mulVec, one_mulVec]
  have hzero : (d 0 ^ 2 + 1) • b 0 = 0 := by
    rw [add_smul, one_smul, hv, neg_add_cancel]
  exact hnsq (d 0)
    (eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hzero).resolve_right (b.ne_zero 0)))

/-- Splitting sharpness over `ℚ`: `TauCeti.companionFinTwo 0 1` induces a semisimple endomorphism
yet is not diagonalizable. -/
theorem isSemisimple_and_not_isDiagonalizable_companionFinTwo_rat :
    Module.End.IsSemisimple (TauCeti.companionFinTwo (0 : ℚ) 1).toLin' ∧
      ¬ (TauCeti.companionFinTwo (0 : ℚ) 1).IsDiagonalizable :=
  ⟨isSemisimple_toLin'_companionFinTwo_zero_one (by norm_num),
    not_isDiagonalizable_companionFinTwo_zero_one_of_forall_sq_ne_neg_one
      fun x h ↦ by nlinarith [sq_nonneg x]⟩

/-- Splitting sharpness over `ZMod 3`: `TauCeti.companionFinTwo 0 1` induces a semisimple
endomorphism, satisfies `R₀ ^ 3 = -R₀ ≠ R₀`, and is not diagonalizable. -/
theorem isSemisimple_and_not_isDiagonalizable_companionFinTwo_zmod3 :
    Module.End.IsSemisimple (TauCeti.companionFinTwo (0 : ZMod 3) 1).toLin' ∧
      (TauCeti.companionFinTwo (0 : ZMod 3) 1) ^ 3 = -TauCeti.companionFinTwo 0 1 ∧
      ¬ (TauCeti.companionFinTwo (0 : ZMod 3) 1).IsDiagonalizable := by
  let R₀ : Matrix (Fin 2) (Fin 2) (ZMod 3) := TauCeti.companionFinTwo 0 1
  have hsq : R₀ ^ 2 = -1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, TauCeti.trace_companionFinTwo,
      TauCeti.det_companionFinTwo, zero_smul, one_smul, zero_sub]
  have hcube : R₀ ^ 3 = -R₀ := by
    calc R₀ ^ 3 = R₀ ^ 2 * R₀ := by rw [pow_succ]
      _ = -R₀ := by rw [hsq, neg_one_mul]
  exact ⟨isSemisimple_toLin'_companionFinTwo_zero_one (by decide : (2 : ZMod 3) ≠ 0), hcube,
    not_isDiagonalizable_companionFinTwo_zero_one_of_forall_sq_ne_neg_one
      (by decide : ∀ x : ZMod 3, x ^ 2 ≠ -1)⟩

end Witnesses

end Matrix
