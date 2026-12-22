module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Piola Pushforwards, Reference Cell Symmetries, and Sub-Entity Transformation Matrices

This module develops finite-element nodal dual pairs and their equivalence with Ciarlet
unisolvency (`Submodule.IsUnisolvent`), matrix actions on basis tuples and contravariantly
functorial sub-entity transformation matrices (with finite-order inverse and transpose-inverse
identities), bundled linear identity, covariant, and contravariant Piola pushforward operators
with tangential and normal-flux preservation, and canonical reference finite element polytopes
with affine symmetry generators and dihedral group relations.

## Main declarations

* `FiniteElement.IsNodalDualPair`, `FiniteElement.IsNodalDualPair.linearIndependent`,
  `FiniteElement.IsNodalDualPair.eq_sum_of_mem_span`,
  `FiniteElement.IsNodalDualPair.isUnisolvent_span`, `FiniteElement.isNodalDualPair_nodalBasis`,
  `FiniteElement.isUnisolvent_iff_exists_isNodalDualPair_span`.
* `FiniteElement.matrixActTuple`, `FiniteElement.subEntityTransformMatrix`,
  `FiniteElement.matrixActTuple_subEntityTransformMatrix`,
  `FiniteElement.subEntityTransformMatrix_comp`, `FiniteElement.subEntityTransformMatrix_pow`,
  `FiniteElement.mul_pow_sub_one_eq_one_of_pow_eq_one`,
  `FiniteElement.pow_sub_one_mul_eq_one_of_pow_eq_one`, `FiniteElement.isUnit_of_pow_eq_one`,
  `FiniteElement.inv_eq_pow_sub_one_of_pow_eq_one`,
  `FiniteElement.transpose_mul_transpose_pow_sub_one_of_pow_eq_one`,
  `FiniteElement.inv_transpose_eq_transpose_inv_of_pow_eq_one`,
  `FiniteElement.subEntityTransformMatrix_inv_eq_pow_sub_one`.
* `FiniteElement.idPushforward`, `FiniteElement.covariantPiolaPushforward`,
  `FiniteElement.dotProduct_covariantPiolaPushforward`,
  `FiniteElement.contravariantPiolaPushforward`,
  `FiniteElement.dotProduct_contravariantPiolaPushforward_covariantPiolaPushforward`,
  `FiniteElement.dotProduct_contravariantPiolaPushforward`,
  `FiniteElement.dotProduct_contravariantPiolaPushforward_adjugate`.
* `FiniteElement.refInterval`, `FiniteElement.refTriangle`, `FiniteElement.refQuadrilateral`,
  `FiniteElement.refTetrahedron`, `FiniteElement.intervalRefl`, `FiniteElement.triangleRot`,
  `FiniteElement.triangleRefl`, `FiniteElement.quadRot`, `FiniteElement.quadRefl`.
* `FiniteElement.exists_isNodalDualPair_fin_two`,
  `FiniteElement.exists_not_isNodalDualPair_fin_two`,
  `FiniteElement.exists_covariantPiolaPushforward_ne_idPushforward_triangleRot`.

## References

* Matthias Rambausek, Joachim Schöberl, *Curing spurious magneto-mechanical coupling in soft
  non-magnetic materials*, arXiv:2209.15349 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteElement

open scoped Matrix

/-! ### 1. Nodal Dual Pairs, Unisolvency Bridge, and Sub-Entity Transformation Matrices -/

section NodalDualPair

variable {R M N ι : Type*} [CommSemiring R] [DecidableEq ι] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A tuple of shape functions `φ : ι → M` and linear forms `L : ι → M →ₗ[R] R` form a **nodal
dual pair** if `L i (φ j) = if i = j then 1 else 0` for all `i, j`. -/
def IsNodalDualPair (φ : ι → M) (L : ι → M →ₗ[R] R) : Prop :=
  ∀ i j, L i (φ j) = if i = j then 1 else 0

theorem isNodalDualPair_def (φ : ι → M) (L : ι → M →ₗ[R] R) :
    IsNodalDualPair φ L = ∀ i j, L i (φ j) = if i = j then 1 else 0 := rfl

@[grind =] theorem isNodalDualPair_iff {φ : ι → M} {L : ι → M →ₗ[R] R} :
    IsNodalDualPair φ L ↔ ∀ i j, L i (φ j) = if i = j then 1 else 0 := Iff.rfl

@[simp] theorem IsNodalDualPair.apply_self {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) (i : ι) : L i (φ i) = 1 := by simpa using h i i

theorem IsNodalDualPair.apply_of_ne {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) {i j : ι} (hij : i ≠ j) : L i (φ j) = 0 := by simpa [hij] using h i j

/-- The primal family `φ` of any nodal dual pair `(φ, L)` is linearly independent over `R`. -/
theorem IsNodalDualPair.linearIndependent {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) : LinearIndependent R φ := by
  have heval : ∀ (l : ι →₀ R) (i : ι), L i (Finsupp.linearCombination R φ l) = l i := fun l i ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    calc
      ∑ j ∈ l.support, L i (l j • φ j)
        = ∑ j ∈ l.support, if j = i then l j else 0 := Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, smul_eq_mul, h i j]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, Ne.symm hji]
      _ = l i := by
            by_cases hi : i ∈ l.support
            · simp [hi]
            · simp [hi, Finsupp.notMem_support_iff.mp hi]
  intro l₁ l₂ hEq; ext i; rw [← heval l₁ i, ← heval l₂ i, hEq]

/-- Every vector `x` in `Submodule.span R (Set.range φ)` expands uniquely in a finite nodal dual
pair `(φ, L)` as `x = ∑ i, L i x • φ i`. -/
theorem IsNodalDualPair.eq_sum_of_mem_span [Fintype ι] {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) {x : M} (hx : x ∈ Submodule.span R (Set.range φ)) :
    x = ∑ i : ι, L i x • φ i := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    calc
      φ j = ∑ i : ι, (if i = j then (1 : R) else 0) • φ i := by simp
      _ = ∑ i : ι, L i (φ j) • φ i := Finset.sum_congr rfl fun i _ ↦ by rw [h i j]
  · intro y z _ _ hy hz
    simp only [map_add, add_smul, Finset.sum_add_distrib]; exact congrArg₂ (· + ·) hy hz
  · intro c y _ hy
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]; exact congrArg (c • ·) hy

/-- Two elements of `Submodule.span R (Set.range φ)` with identical nodal values under `L` are
equal. -/
theorem IsNodalDualPair.eq_of_forall_apply_eq [Finite ι] {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) {x y : M} (hx : x ∈ Submodule.span R (Set.range φ))
    (hy : y ∈ Submodule.span R (Set.range φ)) (heq : ∀ i : ι, L i x = L i y) : x = y := by
  let _ := Fintype.ofFinite ι
  rw [h.eq_sum_of_mem_span hx, h.eq_sum_of_mem_span hy]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heq i]

/-- Transport of `IsNodalDualPair` across a linear equivalence `Φ : M ≃ₗ[R] N`. -/
@[simp] theorem isNodalDualPair_map_linearEquiv_iff (φ : ι → M) (L : ι → M →ₗ[R] R)
    (Φ : M ≃ₗ[R] N) :
    IsNodalDualPair (Φ ∘ φ) (fun i ↦ (L i).comp Φ.symm.toLinearMap) ↔ IsNodalDualPair φ L := by
  simp [isNodalDualPair_iff]

/-- A finite nodal dual pair `(φ, L)` makes `Submodule.span R (Set.range φ)` unisolvent with
respect to `L`. -/
theorem IsNodalDualPair.isUnisolvent_span [Finite ι] {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) : (Submodule.span R (Set.range φ)).IsUnisolvent L := by
  let _ := Fintype.ofFinite ι
  rw [Submodule.isUnisolvent_iff]
  refine ⟨fun p q hpq ↦ Subtype.ext (h.eq_of_forall_apply_eq p.property q.property
      (congrFun hpq)), fun y ↦ ?_⟩
  refine ⟨⟨∑ j : ι, y j • φ j, Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (y j) (Submodule.subset_span ⟨j, rfl⟩)⟩, ?_⟩
  ext i
  simp only [Submodule.nodalEvalMap_apply, map_sum, map_smul, smul_eq_mul]
  calc
    ∑ j : ι, y j * L i (φ j) = ∑ j : ι, y j * if i = j then 1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [h i j]
    _ = y i := by simp

/-- The Ciarlet dual nodal basis induced by `IsNodalDualPair.isUnisolvent_span` recovers `φ`. -/
@[simp] theorem IsNodalDualPair.coe_nodalBasis_eq [Finite ι] {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) (i : ι) :
    ((h.isUnisolvent_span.nodalBasis i : Submodule.span R (Set.range φ)) : M) = φ i := by
  have hmem : φ i ∈ Submodule.span R (Set.range φ) := Submodule.subset_span ⟨i, rfl⟩
  have hq :
      (⟨φ i, hmem⟩ : Submodule.span R (Set.range φ)) = h.isUnisolvent_span.nodalBasis i :=
    h.isUnisolvent_span.eq_nodalBasis_of_kronecker (h.apply_self i) fun j hij ↦
      h.apply_of_ne hij.symm
  exact (congrArg Subtype.val hq).symm

/-- Conversely, the dual nodal basis `h.nodalBasis` of any unisolvent pair `(P, L)` forms a nodal
dual pair with `L`. -/
theorem isNodalDualPair_nodalBasis [Finite ι] {P : Submodule R M} {L : ι → M →ₗ[R] R}
    (h : P.IsUnisolvent L) : IsNodalDualPair (fun i ↦ (h.nodalBasis i : M)) L := fun i j ↦ by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, h.apply_nodalBasis_of_ne (Ne.symm hij)]

/-- Exact equivalence between Ciarlet unisolvency `P.IsUnisolvent L` and existence of a nodal dual
pair `(φ, L)` spanning `P`. -/
theorem isUnisolvent_iff_exists_isNodalDualPair_span [Finite ι] {P : Submodule R M}
    {L : ι → M →ₗ[R] R} :
    P.IsUnisolvent L ↔
      ∃ φ : ι → M, IsNodalDualPair φ L ∧ Submodule.span R (Set.range φ) = P := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun h ↦ ⟨fun i ↦ (h.nodalBasis i : M), isNodalDualPair_nodalBasis h,
    le_antisymm ?_ ?_⟩, fun ⟨φ, hφ, hspan⟩ ↦ hspan ▸ hφ.isUnisolvent_span⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (h.nodalBasis i).property
  · intro x hx
    have hx' : x = ∑ i : ι, L i x • (h.nodalBasis i : M) := by
      simpa [Submodule.IsUnisolvent.nodalInterpolant_def] using (h.nodalInterpolant_of_mem hx).symm
    rw [hx']
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (L i x) (Submodule.subset_span ⟨i, rfl⟩)

end NodalDualPair

section MatrixActionAndSubEntity

variable {R V W M ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [AddCommMonoid M] [Module R M]

/-- Left action of `A : Matrix ι ι R` on a tuple `φ : ι → V`: `(A · φ)_i = ∑ j, A i j • φ j`. -/
def matrixActTuple [Fintype ι] (A : Matrix ι ι R) (φ : ι → V) (i : ι) : V :=
  ∑ j : ι, A i j • φ j

theorem matrixActTuple_def [Fintype ι] (A : Matrix ι ι R) (φ : ι → V) :
    matrixActTuple A φ = fun i ↦ ∑ j : ι, A i j • φ j := rfl

@[simp, grind =] theorem matrixActTuple_apply [Fintype ι] (A : Matrix ι ι R) (φ : ι → V)
    (i : ι) : matrixActTuple A φ i = ∑ j : ι, A i j • φ j := rfl

@[simp] theorem matrixActTuple_one [Fintype ι] [DecidableEq ι] (φ : ι → V) :
    matrixActTuple (1 : Matrix ι ι R) φ = φ := by ext i; simp [Matrix.one_apply]

@[simp] theorem matrixActTuple_zero [Fintype ι] (φ : ι → V) :
    matrixActTuple (0 : Matrix ι ι R) φ = 0 := by ext i; simp

@[simp] theorem matrixActTuple_add [Fintype ι] (A B : Matrix ι ι R) (φ : ι → V) :
    matrixActTuple (A + B) φ = matrixActTuple A φ + matrixActTuple B φ := by
  ext i; simp [add_smul, Finset.sum_add_distrib]

@[simp] theorem matrixActTuple_smul [Fintype ι] (c : R) (A : Matrix ι ι R) (φ : ι → V) :
    matrixActTuple (c • A) φ = c • matrixActTuple A φ := by ext i; simp [mul_smul, Finset.smul_sum]

@[simp] theorem matrixActTuple_mul [Fintype ι] (A B : Matrix ι ι R) (φ : ι → V) :
    matrixActTuple (A * B) φ = matrixActTuple A (matrixActTuple B φ) := by
  ext i
  simp only [matrixActTuple_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Applying a linear map `f : V →ₗ[R] W` commutes with `matrixActTuple`. -/
theorem map_matrixActTuple [Fintype ι] (f : V →ₗ[R] W) (A : Matrix ι ι R) (φ : ι → V)
    (i : ι) : f (matrixActTuple A φ i) = matrixActTuple A (fun j ↦ f (φ j)) i := by
  simp [map_sum, map_smul]

@[simp] theorem comp_matrixActTuple [Fintype ι] (f : V →ₗ[R] W) (A : Matrix ι ι R)
    (φ : ι → V) : f ∘ matrixActTuple A φ = matrixActTuple A (f ∘ φ) :=
  funext (map_matrixActTuple f A φ)

/-- Every entry of `matrixActTuple A φ` lies in `Submodule.span R (Set.range φ)`. -/
theorem matrixActTuple_mem_span [Fintype ι] (A : Matrix ι ι R) (φ : ι → V) (i : ι) :
    matrixActTuple A φ i ∈ Submodule.span R (Set.range φ) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (A i j) (Submodule.subset_span ⟨j, rfl⟩)

/-- The sub-entity transformation matrix `(B_F)_{i j} = L j (F (φ i))` representing the action of
`F : M →ₗ[R] M` on `φ` with respect to dual functionals `L`, satisfying
`F (φ i) = ∑ j, (B_F)_{i j} • φ j` whenever `F (φ i) ∈ span φ`. -/
def subEntityTransformMatrix (φ : ι → M) (L : ι → M →ₗ[R] R) (F : M →ₗ[R] M) :
    Matrix ι ι R := Matrix.of fun i j ↦ L j (F (φ i))

theorem subEntityTransformMatrix_def (φ : ι → M) (L : ι → M →ₗ[R] R) (F : M →ₗ[R] M) :
    subEntityTransformMatrix φ L F = Matrix.of fun i j ↦ L j (F (φ i)) := rfl

@[simp, grind =] theorem subEntityTransformMatrix_apply (φ : ι → M) (L : ι → M →ₗ[R] R)
    (F : M →ₗ[R] M) (i j : ι) : subEntityTransformMatrix φ L F i j = L j (F (φ i)) := rfl

@[simp] theorem subEntityTransformMatrix_zero (φ : ι → M) (L : ι → M →ₗ[R] R) :
    subEntityTransformMatrix φ L 0 = 0 := by ext i j; simp

theorem subEntityTransformMatrix_add (φ : ι → M) (L : ι → M →ₗ[R] R) (F₁ F₂ : M →ₗ[R] M) :
    subEntityTransformMatrix φ L (F₁ + F₂) =
      subEntityTransformMatrix φ L F₁ + subEntityTransformMatrix φ L F₂ := by ext i j; simp

theorem subEntityTransformMatrix_smul (φ : ι → M) (L : ι → M →ₗ[R] R) (c : R) (F : M →ₗ[R] M) :
    subEntityTransformMatrix φ L (c • F) = c • subEntityTransformMatrix φ L F := by ext i j; simp

/-- The sub-entity transformation matrix of the identity operator on a nodal dual pair is `1`. -/
theorem subEntityTransformMatrix_id [DecidableEq ι] {φ : ι → M} {L : ι → M →ₗ[R] R}
    (h : IsNodalDualPair φ L) : subEntityTransformMatrix φ L LinearMap.id = 1 := by
  ext i j
  simp only [subEntityTransformMatrix_apply, LinearMap.id_apply, Matrix.one_apply]
  rw [h j i]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Expansion of `F (φ i)` via the sub-entity transformation matrix when `F (φ i) ∈ span φ`. -/
theorem matrixActTuple_subEntityTransformMatrix [Fintype ι] [DecidableEq ι] {φ : ι → M}
    {L : ι → M →ₗ[R] R} (h : IsNodalDualPair φ L) (F : M →ₗ[R] M) {i : ι}
    (hF : F (φ i) ∈ Submodule.span R (Set.range φ)) :
    matrixActTuple (subEntityTransformMatrix φ L F) φ i = F (φ i) := by
  simpa [matrixActTuple_apply, subEntityTransformMatrix_apply] using
    (h.eq_sum_of_mem_span hF).symm

/-- Functional form of `matrixActTuple_subEntityTransformMatrix` when `F` preserves `span φ`. -/
theorem matrixActTuple_subEntityTransformMatrix_eq_comp [Fintype ι] [DecidableEq ι]
    {φ : ι → M} {L : ι → M →ₗ[R] R} (h : IsNodalDualPair φ L) (F : M →ₗ[R] M)
    (hF : ∀ i, F (φ i) ∈ Submodule.span R (Set.range φ)) :
    matrixActTuple (subEntityTransformMatrix φ L F) φ = F ∘ φ :=
  funext fun i ↦ matrixActTuple_subEntityTransformMatrix h F (hF i)

/-- **Contravariant functoriality** of `subEntityTransformMatrix`: when `(φ, L)` is a nodal dual
pair and `F₂` leaves `Submodule.span R (Set.range φ)` invariant, the transformation matrix of
`F₁ ∘ F₂` equals `B_{F₂} * B_{F₁}`. -/
theorem subEntityTransformMatrix_comp [Fintype ι] [DecidableEq ι] {φ : ι → M}
    {L : ι → M →ₗ[R] R} (h : IsNodalDualPair φ L) (F₁ F₂ : M →ₗ[R] M)
    (hF₂ : ∀ i, F₂ (φ i) ∈ Submodule.span R (Set.range φ)) :
    subEntityTransformMatrix φ L (F₁.comp F₂) =
      subEntityTransformMatrix φ L F₂ * subEntityTransformMatrix φ L F₁ := by
  ext i j
  rw [subEntityTransformMatrix_apply, LinearMap.comp_apply,
    ← matrixActTuple_subEntityTransformMatrix h F₂ (hF₂ i),
    map_matrixActTuple, map_matrixActTuple, matrixActTuple_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]

/-- Compatibility of `subEntityTransformMatrix` with operator iterates `F ^ k` in `Module.End R M`
whenever `F` leaves `Submodule.span R (Set.range φ)` invariant. -/
theorem subEntityTransformMatrix_pow [Fintype ι] [DecidableEq ι] {φ : ι → M}
    {L : ι → M →ₗ[R] R} (h : IsNodalDualPair φ L) (F : Module.End R M)
    (hF : ∀ i, F (φ i) ∈ Submodule.span R (Set.range φ)) :
    ∀ k : ℕ, subEntityTransformMatrix φ L (F ^ k) = (subEntityTransformMatrix φ L F) ^ k := by
  intro k; induction k with
  | zero => simpa [Module.End.one_eq_id] using subEntityTransformMatrix_id h
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp, subEntityTransformMatrix_comp h (F ^ k) F hF, ih,
      pow_succ']

end MatrixActionAndSubEntity

section FiniteOrderMatrixInverse

variable {R ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right inverse power identity `A * A ^ (k - 1) = 1` for a matrix with `A ^ k = 1` (`k ≥ 1`). -/
theorem mul_pow_sub_one_eq_one_of_pow_eq_one [CommSemiring R] {A : Matrix ι ι R} {k : ℕ}
    (hk : 1 ≤ k) (hpow : A ^ k = 1) : A * A ^ (k - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel hk, hpow]

/-- Left inverse power identity `A ^ (k - 1) * A = 1` for a matrix with `A ^ k = 1` (`k ≥ 1`). -/
theorem pow_sub_one_mul_eq_one_of_pow_eq_one [CommSemiring R] {A : Matrix ι ι R} {k : ℕ}
    (hk : 1 ≤ k) (hpow : A ^ k = 1) : A ^ (k - 1) * A = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel hk, hpow]

/-- Any matrix `A` satisfying `A ^ k = 1` for `k ≥ 1` is a unit in `Matrix ι ι R`. -/
theorem isUnit_of_pow_eq_one [CommSemiring R] {A : Matrix ι ι R} {k : ℕ}
    (hk : 1 ≤ k) (hpow : A ^ k = 1) : IsUnit A :=
  ⟨⟨A, A ^ (k - 1), mul_pow_sub_one_eq_one_of_pow_eq_one hk hpow,
    pow_sub_one_mul_eq_one_of_pow_eq_one hk hpow⟩, rfl⟩

/-- Transpose right-inverse identity `Aᵀ * (A ^ (k - 1))ᵀ = 1` when `A ^ k = 1` (`k ≥ 1`). -/
theorem transpose_mul_transpose_pow_sub_one_of_pow_eq_one [CommSemiring R] {A : Matrix ι ι R}
    {k : ℕ} (hk : 1 ≤ k) (hpow : A ^ k = 1) : Aᵀ * (A ^ (k - 1))ᵀ = 1 := by
  rw [← Matrix.transpose_mul, pow_sub_one_mul_eq_one_of_pow_eq_one hk hpow, Matrix.transpose_one]

/-- Over a commutative ring, `A⁻¹ = A ^ (k - 1)` for any matrix `A` with `A ^ k = 1` (`k ≥ 1`). -/
theorem inv_eq_pow_sub_one_of_pow_eq_one [CommRing R] {A : Matrix ι ι R} {k : ℕ}
    (hk : 1 ≤ k) (hpow : A ^ k = 1) : A⁻¹ = A ^ (k - 1) :=
  Matrix.inv_eq_right_inv (mul_pow_sub_one_eq_one_of_pow_eq_one hk hpow)

/-- Over a commutative ring, `(Aᵀ)⁻¹ = (A⁻¹)ᵀ` for any matrix `A` with `A ^ k = 1` (`k ≥ 1`). -/
theorem inv_transpose_eq_transpose_inv_of_pow_eq_one [CommRing R] {A : Matrix ι ι R} {k : ℕ}
    (hk : 1 ≤ k) (hpow : A ^ k = 1) : (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
  rw [inv_eq_pow_sub_one_of_pow_eq_one hk hpow]
  exact Matrix.inv_eq_right_inv (transpose_mul_transpose_pow_sub_one_of_pow_eq_one hk hpow)

/-- For a finite-order operator `F ^ k = 1` (`k ≥ 1`) leaving `span φ` invariant on a nodal dual
pair `(φ, L)`, `B_F⁻¹ = B_F ^ (k - 1)`. -/
theorem subEntityTransformMatrix_inv_eq_pow_sub_one {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {φ : ι → M} {L : ι → M →ₗ[R] R} (h : IsNodalDualPair φ L)
    (F : Module.End R M) (hF : ∀ i, F (φ i) ∈ Submodule.span R (Set.range φ)) {k : ℕ}
    (hk : 1 ≤ k) (hFk : F ^ k = 1) :
    (subEntityTransformMatrix φ L F)⁻¹ = (subEntityTransformMatrix φ L F) ^ (k - 1) := by
  apply inv_eq_pow_sub_one_of_pow_eq_one hk
  rw [← subEntityTransformMatrix_pow h F hF k, hFk]
  exact subEntityTransformMatrix_id h

end FiniteOrderMatrixInverse

/-! ### 2. Bundled Identity, Covariant, and Contravariant Piola Pushforwards -/

section IdPushforward

variable {R X Y Z V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Scalar/identity pushforward `(X → V) →ₗ[R] (Y → V)` along `Φ : X ≃ Y`: `f ↦ f ∘ Φ.symm`. -/
def idPushforward (Φ : X ≃ Y) : (X → V) →ₗ[R] (Y → V) where
  toFun f := f ∘ Φ.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem idPushforward_def (Φ : X ≃ Y) (f : X → V) :
    idPushforward (R := R) Φ f = f ∘ Φ.symm := rfl

@[simp, grind =] theorem idPushforward_apply (Φ : X ≃ Y) (f : X → V) (y : Y) :
    idPushforward (R := R) Φ f y = f (Φ.symm y) := rfl

theorem idPushforward_apply_map (Φ : X ≃ Y) (f : X → V) (x : X) :
    idPushforward (R := R) Φ f (Φ x) = f x := by simp

@[simp] theorem idPushforward_refl :
    idPushforward (R := R) (V := V) (Equiv.refl X) = LinearMap.id := by ext f x; rfl

/-- Functoriality of `idPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem idPushforward_trans (Φ₁ : X ≃ Y) (Φ₂ : Y ≃ Z) :
    idPushforward (R := R) (V := V) (Φ₁.trans Φ₂) =
      (idPushforward (R := R) Φ₂).comp (idPushforward (R := R) Φ₁) := by ext f z; rfl

@[simp] theorem idPushforward_symm_comp (Φ : X ≃ Y) :
    (idPushforward (R := R) (V := V) Φ.symm).comp (idPushforward (R := R) Φ) = LinearMap.id := by
  rw [← idPushforward_trans, Equiv.self_trans_symm, idPushforward_refl]

@[simp] theorem idPushforward_comp_symm (Φ : X ≃ Y) :
    (idPushforward (R := R) (V := V) Φ).comp (idPushforward (R := R) Φ.symm) = LinearMap.id := by
  rw [← idPushforward_trans, Equiv.symm_trans_self, idPushforward_refl]

end IdPushforward

section CovariantPiola

variable {K : Type*} {d : ℕ} [CommRing K]

/-- The **covariant Piola pushforward** (`H(curl)`-conforming) induced by an affine automorphism
`Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)`, sending `v` to `y ↦ (J_Φ⁻¹)ᵀ v(Φ⁻¹ y)`. -/
def covariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → (Fin d → K)) →ₗ[K] ((Fin d → K) → (Fin d → K)) where
  toFun v y := (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec (v (Φ.symm y))
  map_add' v w := by ext y i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext y i; simp [Matrix.mulVec_smul]

theorem covariantPiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) :
    covariantPiolaPushforward Φ v =
      fun y ↦ (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec (v (Φ.symm y)) := rfl

@[simp, grind =] theorem covariantPiolaPushforward_apply (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) (y : Fin d → K) :
    covariantPiolaPushforward Φ v y =
      (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec (v (Φ.symm y)) := rfl

@[simp] theorem covariantPiolaPushforward_refl :
    covariantPiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by ext v y i; simp

/-- Functoriality of `covariantPiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem covariantPiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    covariantPiolaPushforward (Φ₁.trans Φ₂) =
      (covariantPiolaPushforward Φ₂).comp (covariantPiolaPushforward Φ₁) := by
  ext v y i
  change ((LinearMap.toMatrix' (Φ₁.linear.symm.toLinearMap.comp Φ₂.linear.symm.toLinearMap))ᵀ *ᵥ
      v (Φ₁.symm (Φ₂.symm y))) i = _
  simp only [LinearMap.comp_apply, covariantPiolaPushforward_apply]
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Power compatibility of `covariantPiolaPushforward` in `Module.End`. -/
theorem covariantPiolaPushforward_pow (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ∀ k : ℕ, covariantPiolaPushforward (Φ ^ k) = (covariantPiolaPushforward Φ) ^ k := by
  intro k; induction k with
  | zero => simp [AffineEquiv.one_def, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, AffineEquiv.mul_def, covariantPiolaPushforward_trans, ih, pow_succ,
      Module.End.mul_eq_comp]

@[simp] theorem covariantPiolaPushforward_symm_comp (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (covariantPiolaPushforward Φ.symm).comp (covariantPiolaPushforward Φ) = LinearMap.id := by
  rw [← covariantPiolaPushforward_trans, AffineEquiv.self_trans_symm,
    covariantPiolaPushforward_refl]

@[simp] theorem covariantPiolaPushforward_comp_symm (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (covariantPiolaPushforward Φ).comp (covariantPiolaPushforward Φ.symm) = LinearMap.id := by
  rw [← covariantPiolaPushforward_trans, AffineEquiv.symm_trans_self,
    covariantPiolaPushforward_refl]

/-- **Tangential component preservation** for the covariant Piola pushforward:
`covariantPiolaPushforward Φ v (Φ x) ⬝ᵥ Φ.linear t = v x ⬝ᵥ t`. -/
theorem dotProduct_covariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) (x t : Fin d → K) :
    covariantPiolaPushforward Φ v (Φ x) ⬝ᵥ Φ.linear t = v x ⬝ᵥ t := by
  rw [covariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
  exact congrArg (v x ⬝ᵥ ·) (Φ.linear.symm_apply_apply t)

end CovariantPiola

section ContravariantPiola

variable {K : Type*} {d : ℕ} [Field K]

/-- The Jacobian matrix of an affine equivalence `Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)` is
nonsingular (`det ≠ 0`). -/
theorem det_toMatrix'_linear_ne_zero (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (LinearMap.toMatrix' Φ.linear.toLinearMap).det ≠ 0 := by
  have hmul : LinearMap.toMatrix' Φ.linear.toLinearMap *
      LinearMap.toMatrix' Φ.linear.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, show Φ.linear.toLinearMap.comp Φ.linear.symm.toLinearMap =
      LinearMap.id from LinearMap.ext Φ.linear.apply_symm_apply, LinearMap.toMatrix'_id]
  intro hzero
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- The **contravariant Piola pushforward** (`H(div)`-conforming) induced by an affine
automorphism `Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)`, sending `v` to
`y ↦ (det J_Φ)⁻¹ • J_Φ (v (Φ⁻¹ y))`. -/
noncomputable def contravariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → (Fin d → K)) →ₗ[K] ((Fin d → K) → (Fin d → K)) where
  toFun v y := (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ • Φ.linear (v (Φ.symm y))
  map_add' v w := by ext y i; simp [map_add]; ring
  map_smul' c v := by ext y i; simp [map_smul]; ring

theorem contravariantPiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) :
    contravariantPiolaPushforward Φ v =
      fun y ↦ (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
        Φ.linear (v (Φ.symm y)) := rfl

@[simp, grind =] theorem contravariantPiolaPushforward_apply
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) (y : Fin d → K) :
    contravariantPiolaPushforward Φ v y =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ • Φ.linear (v (Φ.symm y)) := rfl

@[simp] theorem contravariantPiolaPushforward_refl :
    contravariantPiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by
  ext v y i; simp

/-- Functoriality of `contravariantPiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem contravariantPiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    contravariantPiolaPushforward (Φ₁.trans Φ₂) =
      (contravariantPiolaPushforward Φ₂).comp (contravariantPiolaPushforward Φ₁) := by
  ext v y i
  change ((LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap)).det⁻¹ •
      Φ₂.linear (Φ₁.linear (v (Φ₁.symm (Φ₂.symm y))))) i = _
  simp only [contravariantPiolaPushforward_apply, LinearMap.comp_apply, map_smul, smul_smul]
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul, mul_inv]

/-- Power compatibility of `contravariantPiolaPushforward` in `Module.End`. -/
theorem contravariantPiolaPushforward_pow (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ∀ k : ℕ,
      contravariantPiolaPushforward (Φ ^ k) = (contravariantPiolaPushforward Φ) ^ k := by
  intro k; induction k with
  | zero => simp [AffineEquiv.one_def, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, AffineEquiv.mul_def, contravariantPiolaPushforward_trans, ih, pow_succ,
      Module.End.mul_eq_comp]

@[simp] theorem contravariantPiolaPushforward_symm_comp
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (contravariantPiolaPushforward Φ.symm).comp (contravariantPiolaPushforward Φ) =
      LinearMap.id := by
  rw [← contravariantPiolaPushforward_trans, AffineEquiv.self_trans_symm,
    contravariantPiolaPushforward_refl]

@[simp] theorem contravariantPiolaPushforward_comp_symm
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (contravariantPiolaPushforward Φ).comp (contravariantPiolaPushforward Φ.symm) =
      LinearMap.id := by
  rw [← contravariantPiolaPushforward_trans, AffineEquiv.symm_trans_self,
    contravariantPiolaPushforward_refl]

/-- **Piola pairing duality**: the Euclidean pairing of a contravariant and a covariant Piola
pushforward scales by `(det J_Φ)⁻¹`. -/
theorem dotProduct_contravariantPiolaPushforward_covariantPiolaPushforward
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) (u w : (Fin d → K) → (Fin d → K))
    (x : Fin d → K) :
    contravariantPiolaPushforward Φ u (Φ x) ⬝ᵥ covariantPiolaPushforward Φ w (Φ x) =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ * (u x ⬝ᵥ w x) := by
  rw [contravariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply, smul_dotProduct,
    smul_eq_mul, dotProduct_comm, dotProduct_covariantPiolaPushforward, dotProduct_comm]

/-- **Normal flux preservation (Nanson formula)** for the contravariant Piola pushforward:
pairing `contravariantPiolaPushforward Φ v (Φ x)` against the cofactor-mapped normal
`(det J_Φ) • (J_Φ⁻¹)ᵀ n` recovers `v x ⬝ᵥ n`. -/
theorem dotProduct_contravariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) (x n : Fin d → K) :
    contravariantPiolaPushforward Φ v (Φ x) ⬝ᵥ
      ((LinearMap.toMatrix' Φ.linear.toLinearMap).det •
        (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec n) = v x ⬝ᵥ n := by
  have hcov : (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec n =
      covariantPiolaPushforward Φ (fun _ ↦ n) (Φ x) := by simp [covariantPiolaPushforward_apply]
  rw [hcov, dotProduct_smul, smul_eq_mul,
    dotProduct_contravariantPiolaPushforward_covariantPiolaPushforward, ← mul_assoc,
    mul_inv_cancel₀ (det_toMatrix'_linear_ne_zero Φ), one_mul]

/-- Adjugate form of Nanson's normal flux preservation identity: pairing
`contravariantPiolaPushforward Φ v (Φ x)` against `(adjugate J_Φ)ᵀ n` equals `v x ⬝ᵥ n`. -/
theorem dotProduct_contravariantPiolaPushforward_adjugate
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (v : (Fin d → K) → (Fin d → K)) (x n : Fin d → K) :
    contravariantPiolaPushforward Φ v (Φ x) ⬝ᵥ
      (LinearMap.toMatrix' Φ.linear.toLinearMap).adjugateᵀ.mulVec n = v x ⬝ᵥ n := by
  have hlin : (LinearMap.toMatrix' Φ.linear.toLinearMap).mulVec (v x) = Φ.linear (v x) :=
    LinearMap.toMatrix'_mulVec Φ.linear.toLinearMap (v x)
  rw [contravariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply, smul_dotProduct,
    smul_eq_mul, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← hlin,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm, ← mul_assoc,
    inv_mul_cancel₀ (det_toMatrix'_linear_ne_zero Φ), one_mul]

end ContravariantPiola

/-! ### 3. Reference Finite Element Polytopes and Symmetry Generators -/

section ReferencePolytopes

/-- The reference unit interval `[0, 1]` in `Fin 1 → ℝ`. -/
def refInterval : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

theorem refInterval_def : refInterval = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := rfl

@[simp, grind =] theorem mem_refInterval_iff {x : Fin 1 → ℝ} :
    x ∈ refInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

/-- The reference right triangle `{x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}`. -/
def refTriangle : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

theorem refTriangle_def :
    refTriangle = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := rfl

@[simp, grind =] theorem mem_refTriangle_iff {x : Fin 2 → ℝ} :
    x ∈ refTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := Iff.rfl

/-- The reference unit square `[0, 1]²` in `Fin 2 → ℝ`. -/
def refQuadrilateral : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

theorem refQuadrilateral_def :
    refQuadrilateral = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := rfl

@[simp, grind =] theorem mem_refQuadrilateral_iff {x : Fin 2 → ℝ} :
    x ∈ refQuadrilateral ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl

/-- The reference right tetrahedron `{x | x 0, x 1, x 2 ≥ 0, x 0 + x 1 + x 2 ≤ 1}`. -/
def refTetrahedron : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}

theorem refTetrahedron_def :
    refTetrahedron =
      {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1} := rfl

@[simp, grind =] theorem mem_refTetrahedron_iff {x : Fin 3 → ℝ} :
    x ∈ refTetrahedron ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 := Iff.rfl

end ReferencePolytopes

section SymmetryGenerators

private theorem image_affineEquiv_eq_self {d : ℕ}
    (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) {s : Set (Fin d → ℝ)}
    (hfwd : ∀ x ∈ s, e x ∈ s) (hbwd : ∀ y ∈ s, e.symm y ∈ s) : e '' s = s := by
  ext y
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hfwd x hx,
    fun hy ↦ ⟨e.symm y, hbwd y hy, e.apply_symm_apply y⟩⟩

private theorem image_affineEquiv_eq_self_of_symm {d : ℕ}
    (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) (hsym : e.symm = e) {s : Set (Fin d → ℝ)}
    (hfwd : ∀ x ∈ s, e x ∈ s) : e '' s = s :=
  image_affineEquiv_eq_self e hfwd fun y hy ↦ by simpa [hsym] using hfwd y hy

/-- Reflection symmetry `x ↦ (1 - x 0)` of the reference interval `[0, 1]` of order `2`. -/
def intervalRefl : (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin 1 → ℝ) where
  toFun x := ![1 - x 0]
  invFun x := ![1 - x 0]
  left_inv x := by ext i; fin_cases i; simp
  right_inv x := by ext i; fin_cases i; simp
  linear :=
    { toFun := fun v ↦ ![-v 0], invFun := fun v ↦ ![-v 0]
      left_inv := fun v ↦ by ext i; fin_cases i; simp
      right_inv := fun v ↦ by ext i; fin_cases i; simp
      map_add' := fun u v ↦ by ext i; fin_cases i; simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i; simp }
  map_vadd' p v := by ext i; fin_cases i; simp; ring

@[simp, grind =] theorem intervalRefl_apply (x : Fin 1 → ℝ) : intervalRefl x = ![1 - x 0] := rfl

@[simp] theorem intervalRefl_symm : intervalRefl.symm = intervalRefl := rfl

@[simp, grind =] theorem intervalRefl_linear_apply (v : Fin 1 → ℝ) :
    intervalRefl.linear v = ![-v 0] := rfl

@[simp] theorem intervalRefl_linear_symm : intervalRefl.linear.symm = intervalRefl.linear := rfl

theorem intervalRefl_trans_self :
    intervalRefl.trans intervalRefl = AffineEquiv.refl ℝ (Fin 1 → ℝ) := by
  ext x i; fin_cases i; simp

theorem intervalRefl_sq : intervalRefl ^ 2 = 1 := by
  rw [sq, AffineEquiv.mul_def, intervalRefl_trans_self, AffineEquiv.one_def]

/-- The reference interval reflection `intervalRefl` has exact order `2`. -/
theorem orderOf_intervalRefl : orderOf intervalRefl = 2 :=
  orderOf_eq_prime intervalRefl_sq fun h ↦ by
    have h0 := congrArg (fun e : (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin 1 → ℝ) ↦ e ![0] 0) h; norm_num at h0

/-- `intervalRefl` maps `refInterval` onto itself. -/
theorem image_intervalRefl_refInterval : intervalRefl '' refInterval = refInterval :=
  image_affineEquiv_eq_self_of_symm intervalRefl intervalRefl_symm fun _ hx ↦ by
    simp only [mem_refInterval_iff, intervalRefl_apply, Matrix.cons_val_zero] at hx ⊢
    constructor <;> linarith

/-- Cyclic vertex rotation `(x 0, x 1) ↦ (1 - x 0 - x 1, x 0)` of `refTriangle` of order `3`. -/
def triangleRot : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![1 - x 0 - x 1, x 0]
  invFun x := ![x 1, 1 - x 0 - x 1]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ ![-v 0 - v 1, v 0], invFun := fun v ↦ ![v 1, -v 0 - v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp; ring
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }
  map_vadd' p v := by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem triangleRot_apply (x : Fin 2 → ℝ) :
    triangleRot x = ![1 - x 0 - x 1, x 0] := rfl

@[simp, grind =] theorem triangleRot_symm_apply (x : Fin 2 → ℝ) :
    triangleRot.symm x = ![x 1, 1 - x 0 - x 1] := rfl

@[simp, grind =] theorem triangleRot_linear_apply (v : Fin 2 → ℝ) :
    triangleRot.linear v = ![-v 0 - v 1, v 0] := rfl

@[simp, grind =] theorem triangleRot_linear_symm_apply (v : Fin 2 → ℝ) :
    triangleRot.linear.symm v = ![v 1, -v 0 - v 1] := rfl

theorem triangleRot_trans_self_eq_symm :
    triangleRot.trans triangleRot = triangleRot.symm := by ext x i; fin_cases i <;> simp; ring

theorem triangleRot_pow_three : triangleRot ^ 3 = 1 := by
  rw [pow_succ, sq, AffineEquiv.mul_def, AffineEquiv.mul_def, triangleRot_trans_self_eq_symm,
    AffineEquiv.self_trans_symm, AffineEquiv.one_def]

/-- The reference triangle rotation `triangleRot` has exact order `3`. -/
theorem orderOf_triangleRot : orderOf triangleRot = 3 :=
  orderOf_eq_prime triangleRot_pow_three fun h ↦ by
    have h0 := congrArg (fun e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) ↦ e ![0, 0] 0) h; norm_num at h0

/-- `triangleRot` maps `refTriangle` onto itself. -/
theorem image_triangleRot_refTriangle : triangleRot '' refTriangle = refTriangle :=
  image_affineEquiv_eq_self triangleRot
    (fun _ hx ↦ by
      simp only [mem_refTriangle_iff, triangleRot_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hx ⊢
      exact ⟨by linarith, by linarith, by linarith⟩)
    (fun _ hy ↦ by
      simp only [mem_refTriangle_iff, triangleRot_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hy ⊢
      exact ⟨by linarith, by linarith, by linarith⟩)

/-- Diagonal reflection `(x 0, x 1) ↦ (x 1, x 0)` of `refTriangle` of order `2`. -/
def triangleRefl : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ ![v 1, v 0], invFun := fun v ↦ ![v 1, v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem triangleRefl_apply (x : Fin 2 → ℝ) : triangleRefl x = ![x 1, x 0] := rfl

@[simp] theorem triangleRefl_symm : triangleRefl.symm = triangleRefl := rfl

@[simp, grind =] theorem triangleRefl_linear_apply (v : Fin 2 → ℝ) :
    triangleRefl.linear v = ![v 1, v 0] := rfl

@[simp] theorem triangleRefl_linear_symm : triangleRefl.linear.symm = triangleRefl.linear := rfl

theorem triangleRefl_trans_self :
    triangleRefl.trans triangleRefl = AffineEquiv.refl ℝ (Fin 2 → ℝ) := by
  ext x i; fin_cases i <;> simp

theorem triangleRefl_sq : triangleRefl ^ 2 = 1 := by
  rw [sq, AffineEquiv.mul_def, triangleRefl_trans_self, AffineEquiv.one_def]

/-- The reference triangle reflection `triangleRefl` has exact order `2`. -/
theorem orderOf_triangleRefl : orderOf triangleRefl = 2 :=
  orderOf_eq_prime triangleRefl_sq fun h ↦ by
    have h0 := congrArg (fun e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) ↦ e ![1, 0] 0) h; norm_num at h0

/-- Dihedral relation `triangleRefl ∘ triangleRot ∘ triangleRefl = triangleRot⁻¹`. -/
theorem triangleRefl_trans_triangleRot_trans_triangleRefl :
    (triangleRefl.trans triangleRot).trans triangleRefl = triangleRot.symm := by
  ext x i; fin_cases i <;> simp; ring

theorem triangleRefl_mul_triangleRot_mul_triangleRefl :
    triangleRefl * triangleRot * triangleRefl = triangleRot⁻¹ :=
  triangleRefl_trans_triangleRot_trans_triangleRefl

/-- `triangleRefl` maps `refTriangle` onto itself. -/
theorem image_triangleRefl_refTriangle : triangleRefl '' refTriangle = refTriangle :=
  image_affineEquiv_eq_self_of_symm triangleRefl triangleRefl_symm fun _ hx ↦ by
    simp only [mem_refTriangle_iff, triangleRefl_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx ⊢
    exact ⟨hx.2.1, hx.1, by linarith⟩

/-- Quarter-turn rotation `(x 0, x 1) ↦ (1 - x 1, x 0)` of `refQuadrilateral` of order `4`. -/
def quadRot : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![1 - x 1, x 0]
  invFun x := ![x 1, 1 - x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ ![-v 1, v 0], invFun := fun v ↦ ![v 1, -v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem quadRot_apply (x : Fin 2 → ℝ) : quadRot x = ![1 - x 1, x 0] := rfl

@[simp, grind =] theorem quadRot_symm_apply (x : Fin 2 → ℝ) :
    quadRot.symm x = ![x 1, 1 - x 0] := rfl

@[simp, grind =] theorem quadRot_linear_apply (v : Fin 2 → ℝ) :
    quadRot.linear v = ![-v 1, v 0] := rfl

@[simp, grind =] theorem quadRot_linear_symm_apply (v : Fin 2 → ℝ) :
    quadRot.linear.symm v = ![v 1, -v 0] := rfl

theorem quadRot_pow_four : quadRot ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  ext x i; fin_cases i <;> simp

/-- The reference quadrilateral quarter-turn `quadRot` has exact order `4`. -/
theorem orderOf_quadRot : orderOf quadRot = 4 := by
  have hsq : quadRot ^ 2 ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) ↦ e ![0, 0] 0) h
    simp only [sq, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
      quadRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  have hdvd : orderOf quadRot ∣ 4 := orderOf_dvd_of_pow_eq_one quadRot_pow_four
  have hpos : 0 < orderOf quadRot :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, quadRot_pow_four⟩)
  have hle : orderOf quadRot ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  rcases (by omega : orderOf quadRot = 1 ∨ orderOf quadRot = 2 ∨ orderOf quadRot = 3 ∨
      orderOf quadRot = 4) with h | h | h | h
  · exact absurd (by simp [orderOf_eq_one_iff.mp h]) hsq
  · exact absurd (by simpa [h] using pow_orderOf_eq_one quadRot) hsq
  · rw [h] at hdvd; norm_num at hdvd
  · exact h

/-- `quadRot` maps `refQuadrilateral` onto itself. -/
theorem image_quadRot_refQuadrilateral : quadRot '' refQuadrilateral = refQuadrilateral :=
  image_affineEquiv_eq_self quadRot
    (fun _ hx ↦ by
      simp only [mem_refQuadrilateral_iff, quadRot_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hx ⊢
      exact ⟨by linarith, by linarith, hx.1, hx.2.1⟩)
    (fun _ hy ↦ by
      simp only [mem_refQuadrilateral_iff, quadRot_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hy ⊢
      exact ⟨hy.2.2.1, hy.2.2.2, by linarith, by linarith⟩)

/-- Diagonal reflection `(x 0, x 1) ↦ (x 1, x 0)` of `refQuadrilateral` of order `2`. -/
def quadRefl : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ ![v 1, v 0], invFun := fun v ↦ ![v 1, v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem quadRefl_apply (x : Fin 2 → ℝ) : quadRefl x = ![x 1, x 0] := rfl

@[simp] theorem quadRefl_symm : quadRefl.symm = quadRefl := rfl

@[simp, grind =] theorem quadRefl_linear_apply (v : Fin 2 → ℝ) :
    quadRefl.linear v = ![v 1, v 0] := rfl

@[simp] theorem quadRefl_linear_symm : quadRefl.linear.symm = quadRefl.linear := rfl

theorem quadRefl_trans_self :
    quadRefl.trans quadRefl = AffineEquiv.refl ℝ (Fin 2 → ℝ) := by ext x i; fin_cases i <;> simp

theorem quadRefl_sq : quadRefl ^ 2 = 1 := by
  rw [sq, AffineEquiv.mul_def, quadRefl_trans_self, AffineEquiv.one_def]

/-- The reference quadrilateral reflection `quadRefl` has exact order `2`. -/
theorem orderOf_quadRefl : orderOf quadRefl = 2 :=
  orderOf_eq_prime quadRefl_sq fun h ↦ by
    have h0 := congrArg (fun e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) ↦ e ![1, 0] 0) h; norm_num at h0

/-- Dihedral relation `quadRefl ∘ quadRot ∘ quadRefl = quadRot⁻¹`. -/
theorem quadRefl_trans_quadRot_trans_quadRefl :
    (quadRefl.trans quadRot).trans quadRefl = quadRot.symm := by ext x i; fin_cases i <;> simp

theorem quadRefl_mul_quadRot_mul_quadRefl :
    quadRefl * quadRot * quadRefl = quadRot⁻¹ :=
  quadRefl_trans_quadRot_trans_quadRefl

/-- `quadRefl` maps `refQuadrilateral` onto itself. -/
theorem image_quadRefl_refQuadrilateral : quadRefl '' refQuadrilateral = refQuadrilateral :=
  image_affineEquiv_eq_self_of_symm quadRefl quadRefl_symm fun _ hx ↦ by
    simp only [mem_refQuadrilateral_iff, quadRefl_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx ⊢
    exact ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩

end SymmetryGenerators

/-! ### 4. Nontrivial Witnesses and Piola Separation -/

section Witnesses

/-- Positive witness: the standard coordinate basis and coordinate projections on `Fin 2 → ℝ`
form a nodal dual pair. -/
theorem exists_isNodalDualPair_fin_two :
    ∃ (φ : Fin 2 → (Fin 2 → ℝ)) (L : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      IsNodalDualPair φ L := by
  refine ⟨fun i ↦ Pi.single i (1 : ℝ), fun i ↦ LinearMap.proj i, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Negative witness: a linearly independent basis of `Fin 2 → ℝ` need not form a nodal dual
pair with the coordinate projections. -/
theorem exists_not_isNodalDualPair_fin_two :
    ∃ (φ : Fin 2 → (Fin 2 → ℝ)) (L : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      LinearIndependent ℝ φ ∧ ¬ IsNodalDualPair φ L := by
  refine ⟨![![1, 0], ![1, 1]], fun i ↦ LinearMap.proj i, ?_, fun h ↦ by
      have h01 := h 0 1; norm_num at h01⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, zero_add,
    Pi.zero_apply] at h0 h1
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

/-- Separation witness on `triangleRot`: on the constant vector field `v _ = (1, 0)`, the
covariant Piola pushforward, the identity pushforward, and the contravariant Piola pushforward
are pairwise distinct. -/
theorem exists_covariantPiolaPushforward_ne_idPushforward_triangleRot :
    ∃ v : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      covariantPiolaPushforward triangleRot v ≠
          idPushforward (R := ℝ) triangleRot.toEquiv v ∧
        contravariantPiolaPushforward triangleRot v ≠
          idPushforward (R := ℝ) triangleRot.toEquiv v ∧
        covariantPiolaPushforward triangleRot v ≠
          contravariantPiolaPushforward triangleRot v := by
  let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  have hid : idPushforward (R := ℝ) triangleRot.toEquiv v 0 0 = 1 := rfl
  have hcov : covariantPiolaPushforward triangleRot v 0 0 = 0 := by
    simp only [v, covariantPiolaPushforward_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap,
      triangleRot_linear_symm_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcontra : contravariantPiolaPushforward triangleRot v 0 0 = -1 := by
    have hdet : (LinearMap.toMatrix' triangleRot.linear.toLinearMap).det = 1 := by
      rw [Matrix.det_fin_two]; simp [LinearMap.toMatrix'_apply]
    simp only [v, contravariantPiolaPushforward_apply, hdet, inv_one, one_smul,
      triangleRot_linear_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨v, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrFun h 0) 0; linarith
  · have h0 := congrFun (congrFun h 0) 0; linarith
  · have h0 := congrFun (congrFun h 0) 0; linarith

end Witnesses

end FiniteElement
