/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

The creation, contraction and occupation identities adapt Caius Folkerts's Lean proofs in
FermionExterior, two_fermion_coinvariants/source/two_fermion.lean,
caiusdfolkerts/research@4b455f80df437627864bbf3b44ccd44e03a92de8.
They are applied here to rank-one perturbations and the action of permutations.
-/
module

/- Source paper attribution (adapted work):
Caius Folkerts, Monomial bases for two-fermion coinvariants,
https://doi.org/10.5281/zenodo.24168002 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We use exterior operators to compute the matrix of a transposition on ordered wedges.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Compound
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne

/-!
# The exterior algebra on a permutation representation

A rank-one perturbation `1 - u ⊗ f` acts on the exterior algebra as the identity minus
contraction by `f` followed by left multiplication by `u`. Applying this formula to a
transposition gives its action in the ordered wedge basis. The diagonal entries for an
arbitrary permutation are the principal minors of the permutation matrix.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §§7 and 11.
* M. Haiman, *Macdonald polynomials and geometry*, MSRI Publ. **38** (1999),
  Proposition 5.3(3).
* C. Folkerts, *Monomial bases for two-fermion coinvariants*,
  doi:10.5281/zenodo.24168002, §3 and companion Lean formalization.
-/

public section

open Equiv Finset Matrix TauCeti.ExteriorAlgebra

namespace PaperLib.GarsiaHaiman

namespace Exterior

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

local notation "E" => ExteriorAlgebra R V
local notation "annihilation" => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V))

/-- Left exterior multiplication, viewed linearly as a function of its vector. -/
private noncomputable def creation : V →ₗ[R] Module.End R E :=
  (LinearMap.mul R E).comp (ExteriorAlgebra.ι R)

private theorem creation_apply (v : V) (w : E) :
    creation v w = ExteriorAlgebra.ι R v * w := rfl

/-- The creation-annihilation anticommutation relation, with its actual evaluation scalar. -/
private theorem annihilation_creation (l : Module.Dual R V) (v : V) :
    annihilation l * creation v + creation v * annihilation l = (l v) • 1 := by
  apply LinearMap.ext
  intro w
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, creation_apply]
  rw [CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel]

private theorem creation_anticomm (v w : V) :
    creation (R := R) v * creation w + creation w * creation v = 0 := by
  apply LinearMap.ext
  intro z
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply, creation_apply]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

private theorem creation_square (v : V) : creation (R := R) v * creation v = 0 := by
  apply LinearMap.ext
  intro w
  simp only [mul_apply_eq_comp, LinearMap.zero_apply, creation_apply]
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

/-- The commutator with creation recovers the action of the rank-one map on vectors. -/
private theorem creation_annihilation_creation (u : V) (l : Module.Dual R V) (v : V) :
    creation u * annihilation l * creation v =
      l v • creation u + creation v * (creation u * annihilation l) := by
  rw [mul_assoc, eq_sub_of_add_eq (annihilation_creation l v), mul_sub, mul_smul_comm,
    mul_one, ← mul_assoc, eq_neg_of_add_eq_zero_left (creation_anticomm u v),
    neg_mul (creation v * creation u) (annihilation l), sub_neg_eq_add, mul_assoc]

/-- On the exterior algebra, a rank-one perturbation of the identity is
linear in its perturbation. The quadratic term vanishes by `creation_square`. -/
private theorem map_sub_smulRight (u : V) (l : Module.Dual R V) :
    (ExteriorAlgebra.map (LinearMap.id - l.smulRight u)).toLinearMap =
      1 - creation u * annihilation l := by
  let f := LinearMap.id - l.smulRight u
  let F := 1 - creation u * annihilation l
  have h (v : V) : F * creation v = creation (f v) * F := by
    dsimp only [F, f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
    rw [sub_mul, one_mul, creation_annihilation_creation, map_sub, map_smul,
      mul_sub, mul_one, ← mul_assoc (_ - _) (creation u) (annihilation l), sub_mul,
      smul_mul_assoc, creation_square, smul_zero, sub_zero, mul_assoc, ← sub_sub]
  apply LinearMap.ext
  intro x
  induction x using CliffordAlgebra.left_induction (0 : QuadraticForm R V) with
  | algebraMap r => simp [mul_apply_eq_comp, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    change ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x) = F (creation v x)
    rw [← mul_apply_eq_comp F, h, mul_apply_eq_comp, ← hx, map_mul,
      ExteriorAlgebra.map_apply_ι]
    rfl

/-- A map exchanging two basis vectors acts by the corresponding reflection
on the exterior algebra, including in characteristic two. -/
private theorem map_basis_swap {ι : Type*} [DecidableEq ι] (b : Module.Basis ι R V) (i j : ι)
    {f : Module.End R V} (hf : ∀ k, f (b k) = b (Equiv.swap i j k)) :
    (ExteriorAlgebra.map f).toLinearMap =
      1 - creation (b i - b j) * annihilation (b.coord i - b.coord j) := by
  have he : f = LinearMap.id - (b.coord i - b.coord j).smulRight (b i - b j) := by
    refine b.ext fun k ↦ ?_
    simp only [hf, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  rw [he, map_sub_smulRight]

end Exterior

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Left exterior multiplication by the basis vector indexed by `i`. -/
noncomputable def creation (i : ι) : Matrix (Finset ι) (Finset ι) ℝ :=
  LinearMap.toMatrixAlgEquiv' ((Pi.basisFun ℝ ι).exteriorCreation i)

private lemma transpose_creation (i : ι) :
    (creation i)ᵀ = LinearMap.toMatrixAlgEquiv' ((Pi.basisFun ℝ ι).exteriorContraction i) := by
  ext s t
  rw [transpose_apply, creation, LinearMap.toMatrixAlgEquiv'_apply,
    LinearMap.toMatrixAlgEquiv'_apply]
  simpa only [Pi.single_apply, ite_mul, mul_ite, mul_zero, zero_mul, mul_one, one_mul,
    sum_ite_eq', mem_univ, ite_true] using
    (Pi.basisFun ℝ ι).sum_exteriorCreation_apply_mul i (Pi.single s 1) (Pi.single t 1)

private lemma creation_eq_toMatrix (i : ι) :
    creation i = LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ ι).ExteriorAlgebra
      (Exterior.creation (R := ℝ) (Pi.basisFun ℝ ι i)) := by
  ext s t
  rw [creation, LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv_apply,
    Exterior.creation_apply, Module.Basis.exteriorAlgebra_repr_ι_mul]
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

private theorem transpose_creation_eq_toMatrix (i : ι) :
    (creation i)ᵀ = LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ ι).ExteriorAlgebra
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ι → ℝ)))
        ((Pi.basisFun ℝ ι).coord i)) := by
  let b := (Pi.basisFun ℝ ι).ExteriorAlgebra
  ext s t
  have ht : b.equivFun (b t) = Pi.single t 1 := by
    ext x
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [transpose_creation, LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv_apply, ← ht,
    Module.Basis.exteriorContraction_equivFun, Module.Basis.equivFun_apply]

private lemma creation_apply (i : ι) (s t : Finset ι) :
    creation i s t = if i ∈ t then 0 else
      basisEraseSign i (insert i t) • (if insert i t = s then (1 : ℝ) else 0) := by
  change (creation i)ᵀ t s = _
  rw [transpose_creation, LinearMap.toMatrixAlgEquiv'_apply,
    Module.Basis.exteriorContraction_apply, Pi.single_apply]

/-- A nonzero creation coefficient inserts one new index. -/
theorem creation_ne_zero {i : ι} {s t : Finset ι} (h : creation i s t ≠ 0) :
    i ∉ t ∧ s = insert i t := by
  rw [creation_apply] at h
  split_ifs at h <;> simp_all

/-- Creation operators anticommute. -/
theorem creation_mul_creation_add (i j : ι) :
    creation i * creation j + creation j * creation i = 0 := by
  rw [creation, creation, ← map_mul, ← map_mul, ← map_add,
    Module.Basis.exteriorCreation_mul_exteriorCreation_add_swap, map_zero]

/-- The anticommutator of contraction and creation is the Kronecker delta. -/
theorem transpose_creation_mul_creation_add (i j : ι) :
    (creation i)ᵀ * creation j + creation j * (creation i)ᵀ = if i = j then 1 else 0 := by
  rw [add_comm, transpose_creation, creation, ← map_mul, ← map_mul, ← map_add,
    Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap]
  simp [eq_comm]

/-- Creation after contraction projects onto the wedges containing the given index. -/
theorem creation_mul_transpose_self (i : ι) :
    creation i * (creation i)ᵀ = diagonal (fun s : Finset ι ↦ if i ∈ s then (1 : ℝ) else 0) := by
  rw [transpose_creation, creation, ← map_mul]
  ext s t
  rw [LinearMap.toMatrixAlgEquiv'_apply,
    Module.Basis.exteriorCreation_mul_exteriorContraction_self_apply, diagonal_apply,
    Pi.single_apply]
  split_ifs <;> simp_all

/-- A nonzero matrix entry replaces the contracted index by the created index. -/
theorem creation_mul_transpose_ne_zero {i j : ι} {s t : Finset ι}
    (h : (creation i * (creation j)ᵀ) s t ≠ 0) :
    i = j ∧ s = t ∧ i ∈ s ∨ i ≠ j ∧ s = insert i (t.erase j) ∧ i ∉ t ∧ j ∈ t := by
  rw [Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hi, rfl⟩ := creation_ne_zero (left_ne_zero_of_mul hu)
  obtain ⟨hj, rfl⟩ := creation_ne_zero (right_ne_zero_of_mul hu)
  by_cases e : i = j <;> simp [e, hi, hj]

/-! ## The action of a permutation -/

/-- The signed action of permutations on the ordered wedge basis. -/
noncomputable def exteriorPerm : Perm ι →* Matrix (Finset ι) (Finset ι) ℝ where
  toFun σ := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ ι).ExteriorAlgebra
    (ExteriorAlgebra.map (σ⁻¹.permMatrix ℝ).mulVecLin).toLinearMap
  map_one' := by
    rw [inv_one, permMatrix_one, mulVecLin_one, ExteriorAlgebra.map_id]
    exact map_one _
  map_mul' σ τ := by
    rw [_root_.mul_inv_rev, permMatrix_mul, mulVecLin_mul, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_toLinearMap, ← map_mul]
    rfl

/-- Permutations transport creation operators. -/
theorem exteriorPerm_mul_creation (σ : Perm ι) (i : ι) :
    exteriorPerm σ * creation i = creation (σ i) * exteriorPerm σ := by
  simp only [exteriorPerm, MonoidHom.coe_mk, OneHom.coe_mk, creation_eq_toMatrix, ← map_mul]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, AlgHom.toLinearMap_apply, Exterior.creation_apply, map_mul,
    ExteriorAlgebra.map_apply_ι, Pi.basisFun_apply, mulVecLin_apply, permMatrix_mulVec,
    Pi.single_comp_equiv]
  rfl

/-- A transposition acts by reflection along the difference of two basis vectors. -/
theorem exteriorPerm_swap (i j : ι) :
    exteriorPerm (swap i j) = 1 - (creation i - creation j) * (creation i - creation j)ᵀ := by
  let b := Pi.basisFun ℝ ι
  have hs := Exterior.map_basis_swap b i j (f := ((swap i j)⁻¹.permMatrix ℝ).mulVecLin)
    (fun k ↦ by
      simp only [b, Pi.basisFun_apply, mulVecLin_apply, permMatrix_mulVec, Pi.single_comp_equiv]
      rfl)
  rw [transpose_sub, transpose_creation_eq_toMatrix, transpose_creation_eq_toMatrix]
  simp only [exteriorPerm, MonoidHom.coe_mk, OneHom.coe_mk, hs, map_sub, map_one,
    map_mul, creation_eq_toMatrix]
  rfl

/-- Permutations act orthogonally on the ordered wedge basis. -/
theorem transpose_exteriorPerm (σ : Perm ι) : (exteriorPerm σ)ᵀ = exteriorPerm σ⁻¹ := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j _ ih =>
    rw [map_mul, transpose_mul, ih, _root_.mul_inv_rev, map_mul]
    simp [exteriorPerm_swap]

/-- Permutations transport contraction operators. -/
theorem exteriorPerm_mul_transpose_creation (σ : Perm ι) (i : ι) :
    exteriorPerm σ * (creation i)ᵀ = (creation (σ i))ᵀ * exteriorPerm σ := by
  simpa [transpose_exteriorPerm] using
    congrArg Matrix.transpose (exteriorPerm_mul_creation σ⁻¹ (σ i)).symm

private lemma exteriorPerm_diag (σ : Perm ι) (s : Finset ι) :
    exteriorPerm σ s s = (σ.permMatrix ℝ).principalMinor s := by
  let b := Pi.basisFun ℝ ι
  let S : Set.powersetCard ι s.card := ⟨s, rfl⟩
  let A := σ⁻¹.permMatrix ℝ
  -- The degree-`s.card` block is the compound matrix of `A`.
  have he : exteriorPerm σ s s = A.compound s.card S S := by
    rw [← toMatrix_exteriorPower_map_toLin', LinearMap.toMatrix_apply]
    simp only [exteriorPerm, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrixAlgEquiv_apply,
      AlgHom.toLinearMap_apply]
    change b.ExteriorAlgebra.repr (ExteriorAlgebra.map A.toLin' (b.ExteriorAlgebra S)) S = _
    rw [ExteriorAlgebra.basis_eq_coe_basis, ← exteriorPower.coe_map,
      Module.Basis.exteriorAlgebra_repr_coe]
  rw [he, compound_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    ← principalMinor_transpose, transpose_permMatrix, principalMinor_def]
  exact det_submatrix_eq_of_range_eq (S.val.orderEmbOfFin S.prop).injective
    (Finset.range_orderEmbOfFin _ _) A

/-- The graded supertrace on the exterior algebra is the reversed characteristic polynomial. -/
theorem sum_exteriorPerm_diag (σ : Perm ι) (q : ℝ) :
    ∑ s : Finset ι, (-q) ^ s.card * exteriorPerm σ s s = (1 - q • σ.permMatrix ℝ).det := by
  rw [sub_eq_add_neg, ← neg_smul, add_comm]
  simpa only [one_smul, one_pow, one_mul, principalMinor_smul, exteriorPerm_diag] using
    (det_add_smul_one_eq_sum_principalMinor ((-q) • σ.permMatrix ℝ) 1).symm

end PaperLib.GarsiaHaiman
