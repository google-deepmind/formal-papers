module

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Polyhedral Implicit Equalities, Relative Interiors, and Goldman–Tucker Strict Complementarity

This module develops the algebraic and polyhedral-geometric theory of implicit equalities, relative
interiors, Tucker's skew-symmetric theorem of the alternative, and Goldman–Tucker strict
complementarity for standard-form and inequality-form linear programs:

1. **Implicit equalities and relative interiors**: `Matrix.implicitEqRows`, simultaneous strict
   feasibility, Schrijver's Farkas and `affineSpan` theorems over linearly ordered fields, and
   unconditional `intrinsicInterior`, `intrinsicFrontier`, and `interior` theorems over `ℝ`.
2. **Tucker skew-symmetric and dual-cone strict complementarity**: over linearly ordered fields for
   subspaces, homogeneous Farkas dual cones, and skew-symmetric matrices `Mᵀ = -M`.
3. **Goldman–Tucker strict complementarity and optimal faces**: `IsStrictlyComplementary` and
   `IsIneqStrictlyComplementary`, existence over linearly ordered fields, canonical optimal support
   partition, maximal-support and optimal-face/`affineSpan` characterizations, and unconditional
   `intrinsicInterior` characterizations over `ℝ`.
4. **Sharpness counterexamples**: demonstrating necessity of `[Finite m]`, nonzero rows,
   skew-symmetry, joint feasibility, and relative-interior selection under extreme-point degeneracy.

## Main declarations

- `Matrix.implicitEqRows`, `Matrix.exists_mem_matrixPolyhedron_forall_lt`,
  `Matrix.mem_implicitEqRows_iff_exists_pos_transpose_mulVec_eq_zero`,
  `Matrix.affineSpan_matrixPolyhedron_eq`, `Matrix.mem_intrinsicInterior_matrixPolyhedron_iff`,
  `Matrix.intrinsicFrontier_matrixPolyhedron_eq`.
- `Submodule.exists_nonneg_mem_and_orthogonal_pos`,
  `Matrix.exists_nonneg_mulVec_eq_zero_and_transpose_mulVec_pos`,
  `Matrix.exists_nonneg_add_mulVec_pos_of_transpose_eq_neg`.
- `LinearProgramming.IsStrictlyComplementary`, `LinearProgramming.IsIneqStrictlyComplementary`,
  `LinearProgramming.primalOptimalSet`, `LinearProgramming.dualOptimalSet`,
  `LinearProgramming.primalSupportSet`, `LinearProgramming.dualSupportSet`.
- `LinearProgramming.exists_isIneqStrictlyComplementary_of_feasible`,
  `LinearProgramming.exists_isStrictlyComplementary_of_feasible`,
  `LinearProgramming.isStrictlyComplementary_iff_optimal_and_supports_eq`,
  `LinearProgramming.affineSpan_primalOptimalSet_eq`,
  `LinearProgramming.affineSpan_dualOptimalSet_eq`,
  `LinearProgramming.isStrictlyComplementary_iff_mem_intrinsicInterior`,
  `LinearProgramming.mem_intrinsicInterior_prod_optimalSet_iff`.

## References

* Ahmad Abdi, Gérard Cornuéjols, Bertrand Guenin, Levent Tunçel, *Dyadic linear programming and
  extensions*, arXiv:2309.04601 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set AffineSubspace
open scoped Matrix Topology

private lemma exists_pos_forall_mul_le {ι K : Type*} [Finite ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {u : ι → K} (hu : ∀ i, 0 < u i) (d : ι → K) :
    ∃ t : K, 0 < t ∧ ∀ i, t * d i ≤ u i := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ t : K, 0 < t ∧ ∀ i ∈ s, 0 < d i → t ≤ u i / d i by
    obtain ⟨t, ht_pos, ht⟩ := this Finset.univ
    refine ⟨t, ht_pos, fun i ↦ ?_⟩
    by_cases hd : 0 < d i
    · exact (le_div_iff₀ hd).mp (ht i (Finset.mem_univ i) hd)
    · exact (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hd)).trans (hu i).le
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨t, ht_pos, ht⟩ := ih
    by_cases hdi : 0 < d i
    · exact ⟨min t (u i / d i), lt_min ht_pos (div_pos (hu i) hdi),
        (Finset.forall_mem_insert _ _ _).mpr ⟨fun _ ↦ min_le_right _ _,
          fun k hk hdk ↦ (min_le_left _ _).trans (ht k hk hdk)⟩⟩
    · exact ⟨t, ht_pos, (Finset.forall_mem_insert _ _ _).mpr
        ⟨fun h ↦ (hdi h).elim, fun k hk hdk ↦ ht k hk hdk⟩⟩

/-! ### Implicit equalities, Farkas certificates, affine hulls, and relative interiors -/

namespace Matrix

section ImplicitEqDefs
variable {m n R : Type*} [Semiring R] [LE R] [Fintype n]

/-- The set of **implicit equality rows** of `A.matrixPolyhedron b`: row indices `i : m` for which
`(A *ᵥ x) i = b i` holds at every `x ∈ A.matrixPolyhedron b`. -/
def implicitEqRows (A : Matrix m n R) (b : m → R) : Set m :=
  {i | ∀ x ∈ A.matrixPolyhedron b, (A *ᵥ x) i = b i}

lemma implicitEqRows_def (A : Matrix m n R) (b : m → R) :
    A.implicitEqRows b = {i | ∀ x ∈ A.matrixPolyhedron b, (A *ᵥ x) i = b i} := rfl

@[simp, grind =] lemma mem_implicitEqRows_iff {A : Matrix m n R} {b : m → R} {i : m} :
    i ∈ A.implicitEqRows b ↔ ∀ x ∈ A.matrixPolyhedron b, (A *ᵥ x) i = b i := .rfl
end ImplicitEqDefs

section ImplicitEqPartialOrder
variable {m n R : Type*} [Semiring R] [PartialOrder R] [Fintype n]

/-- A row index `i` is not an implicit equality of `A.matrixPolyhedron b` iff some point
`x ∈ A.matrixPolyhedron b` satisfies `(A *ᵥ x) i < b i` strictly. -/
theorem notMem_implicitEqRows_iff {A : Matrix m n R} {b : m → R} {i : m} :
    i ∉ A.implicitEqRows b ↔ ∃ x ∈ A.matrixPolyhedron b, (A *ᵥ x) i < b i := by
  rw [mem_implicitEqRows_iff]
  exact ⟨fun h ↦ by
    push Not at h; obtain ⟨x, hx, hne⟩ := h
    exact ⟨x, hx, lt_of_le_of_ne (A.mem_matrixPolyhedron_iff.mp hx i) hne⟩,
    fun ⟨x, hx, hlt⟩ hall ↦ hlt.ne (hall x hx)⟩

end ImplicitEqPartialOrder

/-- Over `ℝ`, `Matrix.matrixPolyhedron` coincides definitionally with
`Matrix.halfspacePolyhedron`. -/
theorem matrixPolyhedron_eq_halfspacePolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) : A.matrixPolyhedron b = A.halfspacePolyhedron b := rfl

section ImplicitEqOrderedRing
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Unconditional Farkas soundness for implicit equalities: if `z ≥ 0` has `0 < z i`,
`Aᵀ *ᵥ z = 0`, and `z ⬝ᵥ b ≤ 0`, then row `i` is an implicit equality of `A.matrixPolyhedron b`. -/
theorem mem_implicitEqRows_of_exists_pos_transpose_mulVec_eq_zero
    {A : Matrix m n R} {b : m → R} {i : m}
    (hz : ∃ z : m → R, 0 ≤ z ∧ 0 < z i ∧ Aᵀ *ᵥ z = 0 ∧ z ⬝ᵥ b ≤ 0) :
    i ∈ A.implicitEqRows b := by
  obtain ⟨z, hz0, hzi, hAz, hzb⟩ := hz
  intro x hx
  have hxle := A.mem_matrixPolyhedron_iff.mp hx
  have hnonneg : ∀ k : m, 0 ≤ z k * (b k - (A *ᵥ x) k) := fun k ↦
    mul_nonneg (hz0 k) (sub_nonneg.mpr (hxle k))
  have hsum_le : ∑ k : m, z k * (b k - (A *ᵥ x) k) ≤ 0 := by
    have heq : ∑ k : m, z k * (b k - (A *ᵥ x) k) = z ⬝ᵥ b - (Aᵀ *ᵥ z) ⬝ᵥ x := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rwa [heq, hAz, zero_dotProduct, sub_zero]
  have hsum_zero : ∑ k : m, z k * (b k - (A *ᵥ x) k) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hnonneg k)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hsum_zero i
    (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hzi.ne')).symm

end ImplicitEqOrderedRing

section ImplicitEqField
variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Simultaneous strict feasibility on non-implicit rows**: over any linearly ordered field `K`,
if `m` is finite and `A.matrixPolyhedron b` is nonempty, there exists `x₀ ∈ A.matrixPolyhedron b`
such that `(A *ᵥ x₀) i < b i` simultaneously for all `i ∉ A.implicitEqRows b`. -/
theorem exists_mem_matrixPolyhedron_forall_lt [Finite m] {A : Matrix m n K} {b : m → K}
    (hne : (A.matrixPolyhedron b).Nonempty) :
    ∃ x₀ ∈ A.matrixPolyhedron b, ∀ i ∉ A.implicitEqRows b, (A *ᵥ x₀) i < b i := by
  classical
  cases nonempty_fintype m
  obtain ⟨p₀, hp₀⟩ := hne
  let S : Finset m := Finset.univ.filter fun i ↦ i ∉ A.implicitEqRows b
  have hex : ∀ k : S, ∃ p ∈ A.matrixPolyhedron b, (A *ᵥ p) k.val < b k.val := fun k ↦
    notMem_implicitEqRows_iff.mp (Finset.mem_filter.mp k.property).2
  choose p hp_mem hp_lt using hex
  let N : K := (S.card : K) + 1
  have hN : 0 < N := by positivity
  let x₀ : n → K := N⁻¹ • (p₀ + ∑ k : S, p k)
  have hmulVec : ∀ i : m, (A *ᵥ x₀) i = N⁻¹ * ((A *ᵥ p₀) i + ∑ k : S, (A *ᵥ p k) i) := fun i ↦ by
    let f : (n → K) →ₗ[K] K := LinearMap.proj i ∘ₗ A.mulVecLin
    change f (N⁻¹ • (p₀ + ∑ k : S, p k)) = N⁻¹ * (f p₀ + ∑ k : S, f (p k))
    simp only [map_smul, smul_eq_mul, map_add, map_sum]
  have hNb : ∀ i : m, b i + ∑ _k : S, b i = N * b i := fun i ↦ by
    simp only [N, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  refine ⟨x₀, A.mem_matrixPolyhedron_iff.mpr fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hmulVec i]
    have hsum_le : (A *ᵥ p₀) i + ∑ k : S, (A *ᵥ p k) i ≤ N * b i := by
      rw [← hNb i]
      exact add_le_add (A.mem_matrixPolyhedron_iff.mp hp₀ i)
        (Finset.sum_le_sum fun k _ ↦ A.mem_matrixPolyhedron_iff.mp (hp_mem k) i)
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)).trans_eq
      (inv_mul_cancel_left₀ hN.ne' (b i))
  · rw [hmulVec i]
    let k₀ : S := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsum_lt : (A *ᵥ p₀) i + ∑ k : S, (A *ᵥ p k) i < N * b i := by
      rw [← hNb i, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ (fun _ : S ↦ b i) (Finset.mem_univ k₀)]
      exact add_lt_add_of_le_of_lt (A.mem_matrixPolyhedron_iff.mp hp₀ i)
        (add_lt_add_of_lt_of_le (hp_lt k₀)
          (Finset.sum_le_sum fun k _ ↦ A.mem_matrixPolyhedron_iff.mp (hp_mem k) i))
    exact (mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hN)).trans_eq
      (inv_mul_cancel_left₀ hN.ne' (b i))

/-- **Schrijver's Farkas characterization of implicit equalities (inhomogeneous form)**: for a
nonempty matrix polyhedron over a linearly ordered field `K`, row `i` is an implicit equality iff
`-A i` is a nonnegative combination `Aᵀ *ᵥ y` with `y ⬝ᵥ b = -b i`. -/
theorem mem_implicitEqRows_iff_exists_nonneg_eq_neg_row [Fintype m] {A : Matrix m n K} {b : m → K}
    (hne : (A.matrixPolyhedron b).Nonempty) {i : m} :
    i ∈ A.implicitEqRows b ↔ ∃ y : m → K, 0 ≤ y ∧ Aᵀ *ᵥ y = -A i ∧ y ⬝ᵥ b = -b i := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀le := A.mem_matrixPolyhedron_iff.mp hx₀
  constructor
  · intro hi
    have hval : ∀ x : n → K, A *ᵥ x ≤ b → (-A i) ⬝ᵥ x ≤ -b i := fun x hx ↦ by
      rw [neg_dotProduct]; exact neg_le_neg (hi x (A.mem_matrixPolyhedron_iff.mpr hx)).ge
    obtain ⟨y, hy0, hAy, hyb⟩ := (A.farkas_affine ⟨x₀, hx₀le⟩ (-A i) (-b i)).mp hval
    have hge : -b i ≤ y ⬝ᵥ b := by
      calc -b i = -(A *ᵥ x₀) i := by rw [hi x₀ hx₀]
        _ = (-A i) ⬝ᵥ x₀ := (neg_dotProduct (A i) x₀).symm
        _ = y ⬝ᵥ (A *ᵥ x₀) := by rw [← hAy, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx₀le k) (hy0 k)
    exact ⟨y, hy0, hAy, le_antisymm hyb hge⟩
  · rintro ⟨y, hy0, hAy, hyb⟩ x hx
    have hxle := A.mem_matrixPolyhedron_iff.mp hx
    refine le_antisymm (hxle i) (neg_le_neg_iff.mp ?_)
    calc -(A *ᵥ x) i = (-A i) ⬝ᵥ x := (neg_dotProduct (A i) x).symm
      _ = y ⬝ᵥ (A *ᵥ x) := by rw [← hAy, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hxle k) (hy0 k)
      _ = -b i := hyb

/-- **Schrijver's Farkas characterization of implicit equalities (homogeneous multiplier form)**:
for a nonempty matrix polyhedron over a linearly ordered field `K`, row `i` is an implicit equality
iff there exists `z ≥ 0` with `0 < z i`, `Aᵀ *ᵥ z = 0`, and `z ⬝ᵥ b = 0`. -/
theorem mem_implicitEqRows_iff_exists_pos_transpose_mulVec_eq_zero [Fintype m]
    {A : Matrix m n K} {b : m → K} (hne : (A.matrixPolyhedron b).Nonempty) {i : m} :
    i ∈ A.implicitEqRows b ↔ ∃ z : m → K, 0 ≤ z ∧ 0 < z i ∧ Aᵀ *ᵥ z = 0 ∧ z ⬝ᵥ b = 0 := by
  classical
  refine ⟨fun hi ↦ ?_, fun ⟨z, hz0, hzi, hAz, hzb⟩ ↦
    mem_implicitEqRows_of_exists_pos_transpose_mulVec_eq_zero ⟨z, hz0, hzi, hAz, hzb.le⟩⟩
  obtain ⟨y, hy0, hAy, hyb⟩ := (mem_implicitEqRows_iff_exists_nonneg_eq_neg_row hne).mp hi
  refine ⟨y + Pi.single i 1, add_nonneg hy0 (Pi.single_nonneg.mpr zero_le_one), ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.single_eq_same]
    exact add_pos_of_nonneg_of_pos (hy0 i) zero_lt_one
  · rw [Matrix.mulVec_add, hAy]; ext j; simp
  · rw [add_dotProduct, hyb, single_dotProduct, one_mul, neg_add_cancel]

/-- **Schrijver's affine hull theorem**: over any linearly ordered field `K`, for finite `m` and
nonempty `A.matrixPolyhedron b`, `affineSpan K (A.matrixPolyhedron b)` is cut out precisely by its
implicit equality rows. -/
theorem affineSpan_matrixPolyhedron_eq [Finite m] {A : Matrix m n K} {b : m → K}
    (hne : (A.matrixPolyhedron b).Nonempty) :
    (affineSpan K (A.matrixPolyhedron b) : Set (n → K)) =
      {x | ∀ i ∈ A.implicitEqRows b, (A *ᵥ x) i = b i} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx i hi
    let f : (n → K) →ᵃ[K] K := (LinearMap.proj i ∘ₗ A.mulVecLin).toAffineMap
    have heq : (A.matrixPolyhedron b).EqOn f (AffineMap.const K (n → K) (b i)) :=
      fun p hp ↦ hi p hp
    exact AffineMap.eqOn_affineSpan heq hx
  · intro hx
    obtain ⟨x₀, hx₀P, hx₀_lt⟩ := exists_mem_matrixPolyhedron_forall_lt hne
    obtain ⟨t, ht_pos, ht⟩ := exists_pos_forall_mul_le
      (u := fun i : {i : m // i ∉ A.implicitEqRows b} ↦ b i.val - (A *ᵥ x₀) i.val)
      (fun i ↦ sub_pos.mpr (hx₀_lt i.val i.property))
      (fun i ↦ (A *ᵥ (x - x₀)) i.val)
    let z : n → K := AffineMap.lineMap x₀ x t
    have hz_eq : z = x₀ + t • (x - x₀) := by ext j; simp [z, AffineMap.lineMap_apply, add_comm]
    have hzP : z ∈ A.matrixPolyhedron b := A.mem_matrixPolyhedron_iff.mpr fun i ↦ by
      have hAz : (A *ᵥ z) i = (A *ᵥ x₀) i + t * (A *ᵥ (x - x₀)) i := by
        rw [hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hAz]
      by_cases hi : i ∈ A.implicitEqRows b
      · rw [Matrix.mulVec_sub, Pi.sub_apply, hx i hi, hi x₀ hx₀P, sub_self, mul_zero, add_zero]
      · linarith [ht ⟨i, hi⟩]
    have hmem := AffineMap.lineMap_mem t⁻¹
      (subset_affineSpan K (A.matrixPolyhedron b) hx₀P)
      (subset_affineSpan K (A.matrixPolyhedron b) hzP)
    have hline : AffineMap.lineMap x₀ z t⁻¹ = x := by
      ext j; simp [z, AffineMap.lineMap_apply, smul_smul, inv_mul_cancel₀ ht_pos.ne']
    rwa [hline] at hmem

/-- **Direction subspace of a matrix polyhedron**: over any linearly ordered field `K`, for finite
`m` and nonempty `A.matrixPolyhedron b`, the direction of `affineSpan K (A.matrixPolyhedron b)` is
`{d | ∀ i ∈ A.implicitEqRows b, (A *ᵥ d) i = 0}`. -/
theorem direction_affineSpan_matrixPolyhedron_eq [Finite m] {A : Matrix m n K} {b : m → K}
    (hne : (A.matrixPolyhedron b).Nonempty) :
    ((affineSpan K (A.matrixPolyhedron b)).direction : Set (n → K)) =
      {d | ∀ i ∈ A.implicitEqRows b, (A *ᵥ d) i = 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  ext d
  rw [SetLike.mem_coe,
    ← AffineSubspace.vadd_mem_iff_mem_direction d (subset_affineSpan K (A.matrixPolyhedron b) hx₀),
    vadd_eq_add, ← SetLike.mem_coe, affineSpan_matrixPolyhedron_eq ⟨x₀, hx₀⟩]
  simp only [Set.mem_ofPred_eq]
  exact forall₂_congr fun i hi ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply, hi x₀ hx₀, add_eq_right]

end ImplicitEqField

section RelativeInteriorReal
variable {m n : Type*} [Fintype n]

private def rowSubAff (A : Matrix m n ℝ) (b : m → ℝ) (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ j : n, A i j • ContinuousLinearMap.proj (R := ℝ) j).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (n → ℝ) (b i)

private lemma rowSubAff_apply (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ) :
    rowSubAff A b i x = (A *ᵥ x) i - b i := by simp [rowSubAff, Matrix.mulVec, dotProduct]

private lemma matrixPolyhedron_eq_setOf_rowSubAff (A : Matrix m n ℝ) (b : m → ℝ) :
    A.matrixPolyhedron b =
      {x | x ∈ affineSpan ℝ (A.matrixPolyhedron b) ∧ ∀ i, rowSubAff A b i x ≤ 0} := by
  ext x
  exact ⟨fun hx ↦ ⟨subset_affineSpan ℝ _ hx, fun i ↦ by
      simpa [rowSubAff_apply, sub_nonpos] using hx i⟩,
    fun hx i ↦ by simpa [rowSubAff_apply, sub_nonpos] using hx.2 i⟩

/-- **Unconditional relative interior characterization of a matrix polyhedron**: for finite `m`,
`x ∈ intrinsicInterior ℝ (A.matrixPolyhedron b)` iff `x ∈ A.matrixPolyhedron b` and
`(A *ᵥ x) i < b i` for every `i ∉ A.implicitEqRows b`. -/
theorem mem_intrinsicInterior_matrixPolyhedron_iff [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} :
    x ∈ intrinsicInterior ℝ (A.matrixPolyhedron b) ↔
      x ∈ A.matrixPolyhedron b ∧ ∀ i ∉ A.implicitEqRows b, (A *ᵥ x) i < b i := by
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt (rowSubAff A b)
    (matrixPolyhedron_eq_setOf_rowSubAff A b)]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    simp only [rowSubAff_apply, sub_neg, notMem_implicitEqRows_iff]

/-- Set-level relative interior formula for `A.matrixPolyhedron b` over `ℝ`. -/
theorem intrinsicInterior_matrixPolyhedron_eq [Finite m] (A : Matrix m n ℝ) (b : m → ℝ) :
    intrinsicInterior ℝ (A.matrixPolyhedron b) =
      {x ∈ A.matrixPolyhedron b | ∀ i ∉ A.implicitEqRows b, (A *ᵥ x) i < b i} := by
  ext x; exact mem_intrinsicInterior_matrixPolyhedron_iff

/-- **Unconditional relative boundary characterization of a matrix polyhedron**: for finite `m`, the
relative frontier of `A.matrixPolyhedron b` is the union of active-row faces over all
`i ∉ A.implicitEqRows b`. -/
theorem intrinsicFrontier_matrixPolyhedron_eq [Finite m] (A : Matrix m n ℝ) (b : m → ℝ) :
    intrinsicFrontier ℝ (A.matrixPolyhedron b) =
      ⋃ i ∉ A.implicitEqRows b, {x ∈ A.matrixPolyhedron b | (A *ᵥ x) i = b i} := by
  rw [TauCeti.intrinsicFrontier_eq_iUnion_active (rowSubAff A b)
    (matrixPolyhedron_eq_setOf_rowSubAff A b)]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, rowSubAff_apply, sub_neg, sub_eq_zero,
    ← notMem_implicitEqRows_iff]

/-- If `m` is finite and `A.implicitEqRows b = ∅`, then the topological interior of
`A.matrixPolyhedron b` equals `{x | ∀ i, (A *ᵥ x) i < b i}`. -/
theorem interior_matrixPolyhedron_eq_of_implicitEqRows_eq_empty [Finite m] {A : Matrix m n ℝ}
    {b : m → ℝ} (himp : A.implicitEqRows b = ∅) :
    interior (A.matrixPolyhedron b) = {x | ∀ i, (A *ᵥ x) i < b i} := by
  have hopen : IsOpen {x : n → ℝ | ∀ i, (A *ᵥ x) i < b i} := by
    have heq : {x : n → ℝ | ∀ i, (A *ᵥ x) i < b i} = ⋂ i : m, {x | rowSubAff A b i x < 0} := by
      ext x; simp [rowSubAff_apply]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (rowSubAff A b i).continuous continuous_const
  refine Subset.antisymm ?_
    (interior_maximal (fun x hx ↦ A.mem_matrixPolyhedron_iff.mpr fun i ↦ (hx i).le) hopen)
  intro x hx
  have hri : x ∈ intrinsicInterior ℝ (A.matrixPolyhedron b) := interior_subset_intrinsicInterior hx
  rw [mem_intrinsicInterior_matrixPolyhedron_iff, himp] at hri
  exact fun i ↦ hri.2 i (Set.notMem_empty i)

/-- When `A.matrixPolyhedron b` is nonempty and `A.implicitEqRows b = ∅` (`[Finite m]`), the
relative interior and topological interior of `A.matrixPolyhedron b` coincide and are nonempty. -/
theorem intrinsicInterior_eq_interior_of_implicitEqRows_eq_empty [Finite m] {A : Matrix m n ℝ}
    {b : m → ℝ} (hne : (A.matrixPolyhedron b).Nonempty) (himp : A.implicitEqRows b = ∅) :
    intrinsicInterior ℝ (A.matrixPolyhedron b) = interior (A.matrixPolyhedron b) ∧
      (interior (A.matrixPolyhedron b)).Nonempty := by
  rw [intrinsicInterior_matrixPolyhedron_eq,
    interior_matrixPolyhedron_eq_of_implicitEqRows_eq_empty himp, himp]
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_matrixPolyhedron_forall_lt hne
  rw [himp] at hx₀
  refine ⟨?_, ⟨x₀, fun i ↦ hx₀ i (Set.notMem_empty i)⟩⟩
  ext x
  simp only [Set.mem_empty_iff_false, not_false_eq_true, forall_const, Set.mem_ofPred_eq,
    Matrix.mem_matrixPolyhedron_iff, Pi.le_def, and_iff_right_iff_imp]
  exact fun h i ↦ (h i).le

/-- Conversely, if `interior (A.matrixPolyhedron b)` is nonempty and every row of `A` is nonzero,
then `A.implicitEqRows b = ∅` (even for infinite row sets `m`). -/
theorem implicitEqRows_eq_empty_of_interior_nonempty {A : Matrix m n ℝ} {b : m → ℝ}
    (hint : (interior (A.matrixPolyhedron b)).Nonempty) (hA : ∀ i, A i ≠ 0) :
    A.implicitEqRows b = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨x₀, hx₀⟩ := hint
  have ⟨j, hj⟩ : ∃ j : n, A i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hA i (funext hall)
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • Pi.single j (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ x₀ + t • Pi.single j (1 : ℝ)) ⁻¹'
      interior (A.matrixPolyhedron b) := by simp [hx₀]
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hcont).mem_nhds h0_mem)
  have hmemP : x₀ + (r / 2) • Pi.single j (1 : ℝ) ∈ A.matrixPolyhedron b := by
    apply interior_subset (hr _)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith
  have heq₁ : (A *ᵥ (x₀ + (r / 2) • Pi.single j (1 : ℝ))) i = b i := hi _ hmemP
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hi x₀ (interior_subset hx₀), show (A *ᵥ Pi.single j (1 : ℝ)) i = A i j by simp,
    add_eq_left] at heq₁
  exact mul_ne_zero (half_pos hr_pos).ne' hj heq₁

end RelativeInteriorReal
end Matrix

/-! ### Subspace, dual-cone, and Tucker skew-symmetric strict complementarity -/

section SubspaceComplementarity
variable {J K : Type*} [Fintype J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Subspace orthogonal-complement strict complementarity**: for any linear subspace `S` of
`J → K` over a linearly ordered field `K`, there exist `x ∈ S` and `s` orthogonal to `S` under
`dotProduct` such that `0 ≤ x`, `0 ≤ s`, `x j * s j = 0`, and `0 < x j + s j` for all `j : J`. -/
theorem Submodule.exists_nonneg_mem_and_orthogonal_pos (S : Submodule K (J → K)) :
    ∃ x s : J → K, x ∈ S ∧ 0 ≤ x ∧ 0 ≤ s ∧ (∀ z ∈ S, z ⬝ᵥ s = 0) ∧
      (∀ j, x j * s j = 0) ∧ ∀ j, 0 < x j + s j := by
  classical
  have hmk : ∀ z : J → K, ∑ j, z j • S.mkQ (Pi.single j 1) = S.mkQ z := fun z ↦ by
    conv_rhs => rw [pi_eq_sum_univ' z]
    simp only [map_sum, map_smul]
  obtain ⟨x, y, hx0, hsum, hy0, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K)
      fun j : J ↦ S.mkQ (Pi.single j 1)
  let s : J → K := fun j ↦ y (S.mkQ (Pi.single j 1))
  have hxS : x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp ((hmk x).symm.trans hsum)
  have horth : ∀ z ∈ S, z ⬝ᵥ s = 0 := fun z hz ↦ by
    have hyz := congrArg y (hmk z)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hz, map_zero] at hyz
    rw [dotProduct]; simpa [s, map_sum, map_smul, smul_eq_mul] using hyz
  exact ⟨x, s, hxS, hx0, hy0, horth,
    fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hx0 k) (hy0 k)).mp
      (horth x hxS) j (Finset.mem_univ j), hpos⟩

end SubspaceComplementarity

namespace Matrix
section TuckerSkewSymmetric
variable {I J K : Type*} [Fintype I] [Fintype J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Homogeneous Farkas–Tucker dual-cone strict complementarity**: for any matrix
`A : Matrix I J K` over a linearly ordered field `K`, there exist `x : J → K` and `y : I → K` with
`0 ≤ x`, `A *ᵥ x = 0`, `0 ≤ Aᵀ *ᵥ y`, `x j * (Aᵀ *ᵥ y) j = 0`, and `0 < x j + (Aᵀ *ᵥ y) j`. -/
theorem exists_nonneg_mulVec_eq_zero_and_transpose_mulVec_pos (A : Matrix I J K) :
    ∃ (x : J → K) (y : I → K), 0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ Aᵀ *ᵥ y ∧
      (∀ j, x j * (Aᵀ *ᵥ y) j = 0) ∧ ∀ j, 0 < x j + (Aᵀ *ᵥ y) j := by
  classical
  obtain ⟨x, ell, hx0, hsum, hell0, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K)
      fun j : J ↦ fun i : I ↦ A i j
  let y : I → K := fun i ↦ ell (Pi.single i 1)
  have hAy : ∀ j : J, (Aᵀ *ᵥ y) j = ell (fun i : I ↦ A i j) := fun j ↦ by
    conv_rhs => rw [pi_eq_sum_univ' (fun i : I ↦ A i j)]
    simp [y, Matrix.mulVec, dotProduct]
  have hAx : A *ᵥ x = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum i
  have hdot : x ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
    rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAx, dotProduct_zero]
  exact ⟨x, y, hx0, hAx, fun j ↦ by rw [hAy j]; exact hell0 j,
    fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hx0 k) (by rw [hAy k]; exact hell0 k)).mp hdot j (Finset.mem_univ j),
    fun j ↦ by rw [hAy j]; exact hpos j⟩

/-- **Tucker's skew-symmetric matrix theorem (1956)**: for every skew-symmetric matrix
`M : Matrix I I K` (`Mᵀ = -M`) over a linearly ordered field `K`, there exists `w : I → K` such that
`0 ≤ w`, `0 ≤ M *ᵥ w`, `w ⬝ᵥ (M *ᵥ w) = 0`, `w i * (M *ᵥ w) i = 0`, and `0 < w i + (M *ᵥ w) i`. -/
theorem exists_nonneg_add_mulVec_pos_of_transpose_eq_neg {M : Matrix I I K} (hM : Mᵀ = -M) :
    ∃ w : I → K, 0 ≤ w ∧ 0 ≤ M *ᵥ w ∧ w ⬝ᵥ (M *ᵥ w) = 0 ∧
      (∀ i, w i * (M *ᵥ w) i = 0) ∧ ∀ i, 0 < w i + (M *ᵥ w) i := by
  classical
  let φ : (I → K) →ₗ[K] (I ⊕ I → K) :=
    { toFun u := Sum.elim u (M *ᵥ u)
      map_add' u v := by ext (i | i) <;> simp [Matrix.mulVec_add]
      map_smul' c u := by ext (i | i) <;> simp [Matrix.mulVec_smul] }
  obtain ⟨p, q, hpS, hp0, hq0, horth, _, hpos⟩ :=
    Submodule.exists_nonneg_mem_and_orthogonal_pos (LinearMap.range φ)
  obtain ⟨w₁, hw₁_eq⟩ := LinearMap.mem_range.mp hpS
  let u₂ : I → K := fun i ↦ q (Sum.inl i)
  let v₂ : I → K := fun i ↦ q (Sum.inr i)
  have hu₂_eq : u₂ = M *ᵥ v₂ := by
    ext i
    have hi := horth (φ (Pi.single i 1)) (LinearMap.mem_range_self φ (Pi.single i 1))
    have hq_split : q = Sum.elim u₂ v₂ := by ext (k | k) <;> rfl
    rw [hq_split] at hi
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr] at hi
    have h1 : ∑ k : I, (Pi.single i 1 : I → K) k * u₂ k = u₂ i := by
      change (Pi.single i 1 : I → K) ⬝ᵥ u₂ = u₂ i; simp
    have h2 : ∑ k : I, (M *ᵥ (Pi.single i 1 : I → K)) k * v₂ k = -(M *ᵥ v₂) i := by
      change (M *ᵥ (Pi.single i 1 : I → K)) ⬝ᵥ v₂ = -(M *ᵥ v₂) i
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
        hM, Matrix.neg_mulVec, single_dotProduct, one_mul, Pi.neg_apply]
    linarith
  let w : I → K := w₁ + v₂
  have hw₁0 : 0 ≤ w₁ := fun i ↦ by have h := hp0 (.inl i); rwa [← hw₁_eq] at h
  have hMw₁0 : 0 ≤ M *ᵥ w₁ := fun i ↦ by have h := hp0 (.inr i); rwa [← hw₁_eq] at h
  have hw0 : 0 ≤ w := add_nonneg hw₁0 fun i ↦ hq0 (.inr i)
  have hMw0 : 0 ≤ M *ᵥ w := by
    rw [Matrix.mulVec_add, ← hu₂_eq]; exact add_nonneg hMw₁0 fun i ↦ hq0 (.inl i)
  have hskew : w ⬝ᵥ (M *ᵥ w) = 0 := by
    have hanti : w ⬝ᵥ (M *ᵥ w) = -(w ⬝ᵥ (M *ᵥ w)) := by
      calc w ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ w) ⬝ᵥ w := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = -(w ⬝ᵥ (M *ᵥ w)) := by rw [hM, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  refine ⟨w, hw0, hMw0, hskew,
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) (hMw0 k)).mp
      hskew i (Finset.mem_univ i), fun i ↦ ?_⟩
  have hpi : 0 < w₁ i + u₂ i := by have h := hpos (.inl i); rwa [← hw₁_eq] at h
  have hv₂i : 0 ≤ v₂ i := hq0 (.inr i)
  have hMw₁i : 0 ≤ (M *ᵥ w₁) i := hMw₁0 i
  rw [Matrix.mulVec_add, ← hu₂_eq]
  simp only [w, Pi.add_apply]
  linarith

end TuckerSkewSymmetric
end Matrix

/-! ### Strict complementarity, Goldman–Tucker, optimal partition, and relative interiors -/

namespace LinearProgramming
section StrictCompDefs
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]

/-- **Standard-form strict complementarity**: `(x, y)` is primal and dual feasible, satisfies
`dualSlack A c y j * x j = 0`, and has `0 < x j + dualSlack A c y j` for all `j : n`. -/
def IsStrictlyComplementary (A : Matrix m n R) (b : m → R) (c x : n → R) (y : m → R) : Prop :=
  IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧
    (∀ j, dualSlack A c y j * x j = 0) ∧ ∀ j, 0 < x j + dualSlack A c y j

lemma isStrictlyComplementary_def (A : Matrix m n R) (b : m → R) (c x : n → R) (y : m → R) :
    IsStrictlyComplementary A b c x y =
      (IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧
        (∀ j, dualSlack A c y j * x j = 0) ∧ ∀ j, 0 < x j + dualSlack A c y j) := rfl

/-- **Inequality-form strict complementarity**: `(x, y)` is inequality-form primal and dual
feasible, satisfies complementary slackness on variables and constraints, and satisfies
`0 < x j + dualSlack A c y j` and `0 < y i + ((A *ᵥ x) i - b i)` everywhere. -/
def IsIneqStrictlyComplementary (A : Matrix m n R) (b : m → R) (c x : n → R) (y : m → R) : Prop :=
  IsIneqPrimalFeasible A b x ∧ IsIneqDualFeasible A c y ∧
    (∀ j, dualSlack A c y j * x j = 0) ∧ (∀ i, ((A *ᵥ x) i - b i) * y i = 0) ∧
    (∀ j, 0 < x j + dualSlack A c y j) ∧ ∀ i, 0 < y i + ((A *ᵥ x) i - b i)

lemma isIneqStrictlyComplementary_def (A : Matrix m n R) (b : m → R) (c x : n → R) (y : m → R) :
    IsIneqStrictlyComplementary A b c x y =
      (IsIneqPrimalFeasible A b x ∧ IsIneqDualFeasible A c y ∧
        (∀ j, dualSlack A c y j * x j = 0) ∧ (∀ i, ((A *ᵥ x) i - b i) * y i = 0) ∧
        (∀ j, 0 < x j + dualSlack A c y j) ∧ ∀ i, 0 < y i + ((A *ᵥ x) i - b i)) := rfl

variable {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

@[simp, grind =] lemma isStrictlyComplementary_iff :
    IsStrictlyComplementary A b c x y ↔
      IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧
        (∀ j, dualSlack A c y j * x j = 0) ∧ ∀ j, 0 < x j + dualSlack A c y j := .rfl

/-- A strictly complementary pair `(x, y)` has primal-feasible `x`. -/
lemma IsStrictlyComplementary.isPrimalFeasible (h : IsStrictlyComplementary A b c x y) :
    IsPrimalFeasible A b x := h.1

/-- A strictly complementary pair `(x, y)` has dual-feasible `y`. -/
lemma IsStrictlyComplementary.isDualFeasible (h : IsStrictlyComplementary A b c x y) :
    IsDualFeasible A c y := h.2.1

/-- A strictly complementary pair `(x, y)` satisfies complementary slackness at coordinate `j`. -/
lemma IsStrictlyComplementary.complementary_slackness (h : IsStrictlyComplementary A b c x y)
    (j : n) : dualSlack A c y j * x j = 0 := h.2.2.1 j

/-- A strictly complementary pair `(x, y)` satisfies `0 < x j + dualSlack A c y j`. -/
lemma IsStrictlyComplementary.add_pos (h : IsStrictlyComplementary A b c x y) (j : n) :
    0 < x j + dualSlack A c y j := h.2.2.2 j

@[simp, grind =] lemma isIneqStrictlyComplementary_iff :
    IsIneqStrictlyComplementary A b c x y ↔
      IsIneqPrimalFeasible A b x ∧ IsIneqDualFeasible A c y ∧
        (∀ j, dualSlack A c y j * x j = 0) ∧ (∀ i, ((A *ᵥ x) i - b i) * y i = 0) ∧
        (∀ j, 0 < x j + dualSlack A c y j) ∧ ∀ i, 0 < y i + ((A *ᵥ x) i - b i) := .rfl

/-- An inequality-form strictly complementary pair `(x, y)` has primal-feasible `x`. -/
lemma IsIneqStrictlyComplementary.isIneqPrimalFeasible
    (h : IsIneqStrictlyComplementary A b c x y) : IsIneqPrimalFeasible A b x := h.1

/-- An inequality-form strictly complementary pair `(x, y)` has dual-feasible `y`. -/
lemma IsIneqStrictlyComplementary.isIneqDualFeasible
    (h : IsIneqStrictlyComplementary A b c x y) : IsIneqDualFeasible A c y := h.2.1
end StrictCompDefs

section OptimalFaceDefs
variable {m n R : Type*} [CommRing R] [PartialOrder R]

/-- The **primal optimal set** `{x | IsPrimalOptimal A b c x}` of a standard-form LP. -/
def primalOptimalSet [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) : Set (n → R) :=
  {x | IsPrimalOptimal A b c x}

lemma primalOptimalSet_def [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) :
    primalOptimalSet A b c = {x | IsPrimalOptimal A b c x} := rfl

@[simp, grind =] lemma mem_primalOptimalSet_iff [Fintype n] {A : Matrix m n R} {b : m → R}
    {c x : n → R} : x ∈ primalOptimalSet A b c ↔ IsPrimalOptimal A b c x := .rfl

/-- The **dual optimal set** `{y | IsDualOptimal A b c y}` of a standard-form LP. -/
def dualOptimalSet [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) : Set (m → R) :=
  {y | IsDualOptimal A b c y}

lemma dualOptimalSet_def [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) :
    dualOptimalSet A b c = {y | IsDualOptimal A b c y} := rfl

@[simp, grind =] lemma mem_dualOptimalSet_iff [Fintype m] {A : Matrix m n R} {b y : m → R}
    {c : n → R} : y ∈ dualOptimalSet A b c ↔ IsDualOptimal A b c y := .rfl

/-- The **primal support set** `{j | ∃ x, IsPrimalOptimal A b c x ∧ 0 < x j}` of coordinates
strictly positive in at least one primal optimal solution. -/
def primalSupportSet [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) : Set n :=
  {j | ∃ x, IsPrimalOptimal A b c x ∧ 0 < x j}

lemma primalSupportSet_def [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) :
    primalSupportSet A b c = {j | ∃ x, IsPrimalOptimal A b c x ∧ 0 < x j} := rfl

@[simp, grind =] lemma mem_primalSupportSet_iff [Fintype n] {A : Matrix m n R} {b : m → R}
    {c : n → R} {j : n} :
    j ∈ primalSupportSet A b c ↔ ∃ x, IsPrimalOptimal A b c x ∧ 0 < x j := .rfl

/-- The **dual slack support set** `{j | ∃ y, IsDualOptimal A b c y ∧ 0 < dualSlack A c y j}`. -/
def dualSupportSet [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) : Set n :=
  {j | ∃ y, IsDualOptimal A b c y ∧ 0 < dualSlack A c y j}

lemma dualSupportSet_def [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) :
    dualSupportSet A b c = {j | ∃ y, IsDualOptimal A b c y ∧ 0 < dualSlack A c y j} := rfl

@[simp, grind =] lemma mem_dualSupportSet_iff [Fintype m] {A : Matrix m n R} {b : m → R}
    {c : n → R} {j : n} :
    j ∈ dualSupportSet A b c ↔ ∃ y, IsDualOptimal A b c y ∧ 0 < dualSlack A c y j := .rfl
end OptimalFaceDefs

section StrictCompOrderedRing
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

section PartialOrder
variable [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
/-- A strictly complementary pair `(x, y)` has primal-optimal `x`. -/
lemma IsStrictlyComplementary.isPrimalOptimal (h : IsStrictlyComplementary A b c x y) :
    IsPrimalOptimal A b c x := isPrimalOptimal_of_complementary_slackness h.1 h.2.1 h.2.2.1

/-- A strictly complementary pair `(x, y)` has dual-optimal `y`. -/
lemma IsStrictlyComplementary.isDualOptimal (h : IsStrictlyComplementary A b c x y) :
    IsDualOptimal A b c y := isDualOptimal_of_complementary_slackness h.1 h.2.1 h.2.2.1

/-- A strictly complementary pair `(x, y)` attains equal primal and dual objectives. -/
lemma IsStrictlyComplementary.primalObj_eq_dualObj (h : IsStrictlyComplementary A b c x y) :
    c ⬝ᵥ x = b ⬝ᵥ y := (complementary_slackness_iff h.1 h.2.1).mpr h.2.2.1

/-- An inequality-form strictly complementary pair `(x, y)` has primal-optimal `x`. -/
lemma IsIneqStrictlyComplementary.isIneqPrimalOptimal
    (h : IsIneqStrictlyComplementary A b c x y) : IsIneqPrimalOptimal A b c x :=
  isIneqPrimalOptimal_of_complementary_slackness h.1 h.2.1 h.2.2.1 h.2.2.2.1

/-- An inequality-form strictly complementary pair `(x, y)` has dual-optimal `y`. -/
lemma IsIneqStrictlyComplementary.isIneqDualOptimal
    (h : IsIneqStrictlyComplementary A b c x y) : IsIneqDualOptimal A b c y :=
  isIneqDualOptimal_of_complementary_slackness h.1 h.2.1 h.2.2.1 h.2.2.2.1

/-- An inequality-form strictly complementary pair `(x, y)` has equal primal and dual values. -/
lemma IsIneqStrictlyComplementary.primalObj_eq_dualObj
    (h : IsIneqStrictlyComplementary A b c x y) : c ⬝ᵥ x = b ⬝ᵥ y :=
  (ineq_complementary_slackness_iff h.1 h.2.1).mpr ⟨h.2.2.1, h.2.2.2.1⟩
end PartialOrder

section LinearOrder
variable [LinearOrder R] [IsStrictOrderedRing R]
  {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- Over a linearly ordered ring, `IsStrictlyComplementary` is equivalent to primal and dual
feasibility together with the coordinatewise exclusive dichotomy
`(0 < x j ∧ dualSlack A c y j = 0) ∨ (x j = 0 ∧ 0 < dualSlack A c y j)`. -/
theorem isStrictlyComplementary_iff_dichotomy :
    IsStrictlyComplementary A b c x y ↔
      IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧
        ∀ j, (0 < x j ∧ dualSlack A c y j = 0) ∨ (x j = 0 ∧ 0 < dualSlack A c y j) := by
  rw [isStrictlyComplementary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hcs, hpos⟩ j ↦ ?_, fun hd ↦ ?_⟩
  · rcases mul_eq_zero.mp (hcs j) with hs0 | hx0
    · have hp := hpos j; rw [hs0, add_zero] at hp; exact .inl ⟨hp, hs0⟩
    · have hp := hpos j; rw [hx0, zero_add] at hp; exact .inr ⟨hx0, hp⟩
  · exact ⟨fun j ↦ (hd j).elim (fun h ↦ by rw [h.2, zero_mul]) (fun h ↦ by rw [h.1, mul_zero]),
      fun j ↦ (hd j).elim (fun h ↦ by have hp := h.1; rwa [h.2, add_zero])
        (fun h ↦ by have hp := h.2; rwa [h.1, zero_add])⟩

end LinearOrder
end StrictCompOrderedRing

section GoldmanTucker
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Inequality-form Goldman–Tucker strict complementarity**: over any linearly ordered field `K`,
whenever an inequality-form LP is both primal feasible and dual feasible, there exists an
inequality-form strictly complementary pair `(x, y)`. -/
theorem exists_isIneqStrictlyComplementary_of_feasible {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsIneqPrimalFeasible A b x) (hD : ∃ y, IsIneqDualFeasible A c y) :
    ∃ x y, IsIneqStrictlyComplementary A b c x y := by
  obtain ⟨x₀, hx₀⟩ := hP; obtain ⟨y₀, hy₀⟩ := hD
  let M : Matrix ((n ⊕ m) ⊕ Unit) ((n ⊕ m) ⊕ Unit) K := Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl _), .inl (.inl _) | .inl (.inr _), .inl (.inr _) | .inr (), .inr () => 0
    | .inl (.inl j), .inl (.inr i) => -A i j
    | .inl (.inl j), .inr () => c j
    | .inl (.inr i), .inl (.inl j) => A i j
    | .inl (.inr i), .inr () => -b i
    | .inr (), .inl (.inl j) => -c j
    | .inr (), .inl (.inr i) => b i
  have hM : Mᵀ = -M := by ext ((j₁ | i₁) | ⟨⟩) ((j₂ | i₂) | ⟨⟩) <;> simp [M]
  obtain ⟨w, hw0, hMw0, _, hcs, hpos⟩ := Matrix.exists_nonneg_add_mulVec_pos_of_transpose_eq_neg hM
  let x : n → K := fun j ↦ w (.inl (.inl j))
  let y : m → K := fun i ↦ w (.inl (.inr i))
  let τ : K := w (.inr ())
  have hMw_x : ∀ j : n, (M *ᵥ w) (.inl (.inl j)) = τ * c j - (Aᵀ *ᵥ y) j := fun j ↦ by
    simp only [M, y, τ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.of_apply, Matrix.transpose_apply, zero_mul, neg_mul, Finset.sum_const_zero, zero_add,
      Finset.sum_neg_distrib]
    ring
  have hMw_y : ∀ i : m, (M *ᵥ w) (.inl (.inr i)) = (A *ᵥ x) i - τ * b i := fun i ↦ by
    simp only [M, x, τ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.of_apply, zero_mul, neg_mul, Finset.sum_const_zero, add_zero]
    ring
  have hMw_τ : (M *ᵥ w) (.inr ()) = b ⬝ᵥ y - c ⬝ᵥ x := by
    simp only [M, x, y, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.of_apply, zero_mul, neg_mul, Finset.sum_neg_distrib, add_zero]
    ring
  have hτ_pos : 0 < τ := by
    have hτ_nn : 0 ≤ τ := hw0 (.inr ())
    refine lt_of_le_of_ne hτ_nn fun hτ0 ↦ ?_
    have hAy_le : ∀ j : n, (Aᵀ *ᵥ y) j ≤ 0 := fun j ↦ by
      have hj : 0 ≤ (M *ᵥ w) (.inl (.inl j)) := hMw0 (.inl (.inl j))
      rw [hMw_x j, ← hτ0, zero_mul, zero_sub] at hj; linarith
    have hAx_ge : ∀ i : m, 0 ≤ (A *ᵥ x) i := fun i ↦ by
      have hi : 0 ≤ (M *ᵥ w) (.inl (.inr i)) := hMw0 (.inl (.inr i))
      rwa [hMw_y i, ← hτ0, zero_mul, sub_zero] at hi
    have hby_le : b ⬝ᵥ y ≤ 0 := by
      have h1 : b ⬝ᵥ y ≤ (A *ᵥ x₀) ⬝ᵥ y := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hx₀.le_mulVec i) (hw0 (.inl (.inr i)))
      have h2 : (A *ᵥ x₀) ⬝ᵥ y ≤ 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hAy_le j) (hx₀.nonneg j)
      exact h1.trans h2
    have hcx_ge : 0 ≤ c ⬝ᵥ x := by
      have h1 : 0 ≤ y₀ ⬝ᵥ (A *ᵥ x) := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hy₀.nonneg i) (hAx_ge i)
      have h2 : y₀ ⬝ᵥ (A *ᵥ x) ≤ c ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy₀.le j)
          (hw0 (.inl (.inl j)))
      exact h1.trans h2
    have hpτ : 0 < τ + (M *ᵥ w) (.inr ()) := hpos (.inr ())
    rw [hMw_τ, ← hτ0] at hpτ; linarith
  have hτ_inv : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
  let x' : n → K := τ⁻¹ • x
  let y' : m → K := τ⁻¹ • y
  have hslack : ∀ j : n, dualSlack A c y' j = τ⁻¹ * (M *ᵥ w) (.inl (.inl j)) := fun j ↦ by
    rw [dualSlack_apply, hMw_x j, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hτ_pos.ne']
  have hsurp : ∀ i : m, (A *ᵥ x') i - b i = τ⁻¹ * (M *ᵥ w) (.inl (.inr i)) := fun i ↦ by
    rw [hMw_y i, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hτ_pos.ne']
  refine ⟨x', y', ⟨⟨fun i ↦ sub_nonneg.mp (by
      rw [hsurp i]; exact mul_nonneg hτ_inv.le (hMw0 (.inl (.inr i)))),
    fun j ↦ mul_nonneg hτ_inv.le (hw0 (.inl (.inl j)))⟩,
    ⟨fun j ↦ sub_nonneg.mp (by
      rw [← dualSlack_apply, hslack j]; exact mul_nonneg hτ_inv.le (hMw0 (.inl (.inl j)))),
    fun i ↦ mul_nonneg hτ_inv.le (hw0 (.inl (.inr i)))⟩,
    fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [hslack j]; change τ⁻¹ * (M *ᵥ w) (.inl (.inl j)) * (τ⁻¹ * w (.inl (.inl j))) = 0
    linear_combination τ⁻¹ * τ⁻¹ * hcs (.inl (.inl j))
  · rw [hsurp i]; change τ⁻¹ * (M *ᵥ w) (.inl (.inr i)) * (τ⁻¹ * w (.inl (.inr i))) = 0
    linear_combination τ⁻¹ * τ⁻¹ * hcs (.inl (.inr i))
  · rw [hslack j]; change 0 < τ⁻¹ * w (.inl (.inl j)) + τ⁻¹ * (M *ᵥ w) (.inl (.inl j))
    rw [← mul_add]; exact mul_pos hτ_inv (hpos (.inl (.inl j)))
  · rw [hsurp i]; change 0 < τ⁻¹ * w (.inl (.inr i)) + τ⁻¹ * (M *ᵥ w) (.inl (.inr i))
    rw [← mul_add]; exact mul_pos hτ_inv (hpos (.inl (.inr i)))

/-- **Inequality-form Goldman–Tucker from primal boundedness below**: over any linearly ordered
field `K`, if an inequality-form LP is primal feasible and its objective is bounded below, there
exists an inequality-form strictly complementary pair `(x, y)`. -/
theorem exists_isIneqStrictlyComplementary_of_bddBelow {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, IsIneqPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsIneqPrimalFeasible A b x})) :
    ∃ x y, IsIneqStrictlyComplementary A b c x y := by
  obtain ⟨_, y₀, _, hy₀, -⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  exact exists_isIneqStrictlyComplementary_of_feasible hfeas ⟨y₀, hy₀.isIneqDualFeasible⟩

/-- **Standard-form Goldman–Tucker strict complementarity**: over any linearly ordered field `K`,
whenever a standard-form LP is both primal feasible and dual feasible, there exists a strictly
complementary primal–dual pair `(x, y)`. -/
theorem exists_isStrictlyComplementary_of_feasible {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ x y, IsStrictlyComplementary A b c x y := by
  let A_hat : Matrix (m ⊕ m) n K := Matrix.of fun r j ↦ match r with
    | .inl i => A i j
    | .inr i => -A i j
  let b_hat : m ⊕ m → K := Sum.elim b (-b)
  have hmul_inl : ∀ (x : n → K) (i : m), (A_hat *ᵥ x) (.inl i) = (A *ᵥ x) i := fun x i ↦ rfl
  have hmul_inr : ∀ (x : n → K) (i : m), (A_hat *ᵥ x) (.inr i) = -(A *ᵥ x) i := fun x i ↦ by
    simp [A_hat, Matrix.mulVec, dotProduct]
  have hAy_hat : ∀ z : m ⊕ m → K,
      A_hatᵀ *ᵥ z = Aᵀ *ᵥ fun i ↦ z (.inl i) - z (.inr i) := fun z ↦ by
    ext j
    simp only [A_hat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
    ring
  have hP_hat : ∃ x, IsIneqPrimalFeasible A_hat b_hat x := by
    obtain ⟨x₀, hx₀⟩ := hP
    refine ⟨x₀, ⟨?_, hx₀.nonneg⟩⟩
    rintro (i | i)
    · rw [hmul_inl]; exact (congrFun hx₀.mulVec_eq i).ge
    · rw [hmul_inr]; exact neg_le_neg (congrFun hx₀.mulVec_eq i).le
  have hD_hat : ∃ z, IsIneqDualFeasible A_hat c z := by
    obtain ⟨y₀, hy₀⟩ := hD
    let z₀ : m ⊕ m → K := Sum.elim (fun i ↦ max (y₀ i) 0) (fun i ↦ max (-y₀ i) 0)
    have hdiff : (fun i ↦ z₀ (.inl i) - z₀ (.inr i)) = y₀ := by
      ext i; simp only [z₀, Sum.elim_inl, Sum.elim_inr]
      rcases le_total 0 (y₀ i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    exact ⟨z₀, ⟨fun j ↦ by rw [hAy_hat z₀, hdiff]; exact hy₀.le j, by rintro (i | i) <;> simp [z₀]⟩⟩
  obtain ⟨x, z, hsc⟩ := exists_isIneqStrictlyComplementary_of_feasible hP_hat hD_hat
  let y : m → K := fun i ↦ z (.inl i) - z (.inr i)
  have hslack : dualSlack A c y = dualSlack A_hat c z := by
    rw [dualSlack_def, dualSlack_def, hAy_hat z]
  have hxP : IsPrimalFeasible A b x := ⟨funext fun i ↦ le_antisymm
    (neg_le_neg_iff.mp (by simpa [hmul_inr, b_hat] using hsc.1.le_mulVec (.inr i)))
    (by simpa [hmul_inl, b_hat] using hsc.1.le_mulVec (.inl i)), hsc.1.nonneg⟩
  exact ⟨x, y, ⟨hxP, fun j ↦ by rw [← hAy_hat z]; exact hsc.2.1.le j,
    fun j ↦ by rw [hslack]; exact hsc.2.2.1 j,
    fun j ↦ by rw [hslack]; exact hsc.2.2.2.2.1 j⟩⟩

/-- **Standard-form Goldman–Tucker from primal boundedness below**: over any linearly ordered field
`K`, if a standard-form LP is primal feasible and its objective is bounded below, there exists a
strictly complementary primal–dual pair `(x, y)`. -/
theorem exists_isStrictlyComplementary_of_bddBelow {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsPrimalFeasible A b x})) :
    ∃ x y, IsStrictlyComplementary A b c x y := by
  obtain ⟨_, y₀, _, hy₀, -⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  exact exists_isStrictlyComplementary_of_feasible hfeas ⟨y₀, hy₀.isDualFeasible⟩

end GoldmanTucker

section OptimalPartition
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Matrix m n K} {b : m → K} {c x : n → K} {y : m → K}

/-- Over any linearly ordered field `K`, every primal optimal `x` and dual optimal `y` attain equal
objective values `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem primalObj_eq_dualObj_of_optimal (hx : IsPrimalOptimal A b c x)
    (hy : IsDualOptimal A b c y) : c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨y', hy', hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
  exact le_antisymm (hEq.symm.trans_le (hy.dotProduct_le hy'))
    (weak_duality hx.isPrimalFeasible hy.isDualFeasible)

/-- Over any linearly ordered field `K`, every primal optimal `x` and dual optimal `y` satisfy
`dualSlack A c y j * x j = 0`. -/
theorem complementary_slackness_of_optimal (hx : IsPrimalOptimal A b c x)
    (hy : IsDualOptimal A b c y) (j : n) : dualSlack A c y j * x j = 0 :=
  (complementary_slackness_iff hx.isPrimalFeasible hy.isDualFeasible).mp
    (primalObj_eq_dualObj_of_optimal hx hy) j

/-- **Unconditional disjointness of the optimal partition**: `primalSupportSet A b c` and
`dualSupportSet A b c` are disjoint for every `(A, b, c)`. -/
theorem disjoint_primalSupportSet_dualSupportSet (A : Matrix m n K) (b : m → K) (c : n → K) :
    Disjoint (primalSupportSet A b c) (dualSupportSet A b c) := by
  rw [Set.disjoint_left]
  rintro j ⟨x, hx, hxp⟩ ⟨y, hy, hsp⟩
  exact mul_ne_zero hsp.ne' hxp.ne' (complementary_slackness_of_optimal hx hy j)

/-- The positive support `{j | 0 < x j}` of any strictly complementary `x` equals
`primalSupportSet A b c`. -/
theorem IsStrictlyComplementary.setOf_pos_eq_primalSupportSet
    (h : IsStrictlyComplementary A b c x y) : {j | 0 < x j} = primalSupportSet A b c := by
  ext j; simp only [Set.mem_ofPred_eq, mem_primalSupportSet_iff]
  refine ⟨fun hxj ↦ ⟨x, h.isPrimalOptimal, hxj⟩, fun ⟨x', hx', hx'j⟩ ↦ ?_⟩
  have hs0 : dualSlack A c y j = 0 :=
    (mul_eq_zero.mp (complementary_slackness_of_optimal hx' h.isDualOptimal j)).resolve_right
      hx'j.ne'
  have hp := h.add_pos j; rwa [hs0, add_zero] at hp

/-- The positive slack support `{j | 0 < dualSlack A c y j}` of any strictly complementary `y`
equals `dualSupportSet A b c`. -/
theorem IsStrictlyComplementary.setOf_dualSlack_pos_eq_dualSupportSet
    (h : IsStrictlyComplementary A b c x y) :
    {j | 0 < dualSlack A c y j} = dualSupportSet A b c := by
  ext j; simp only [Set.mem_ofPred_eq, mem_dualSupportSet_iff]
  refine ⟨fun hsj ↦ ⟨y, h.isDualOptimal, hsj⟩, fun ⟨y', hy', hy'j⟩ ↦ ?_⟩
  have hx0 : x j = 0 :=
    (mul_eq_zero.mp (complementary_slackness_of_optimal h.isPrimalOptimal hy' j)).resolve_left
      hy'j.ne'
  have hp := h.add_pos j; rwa [hx0, zero_add] at hp

/-- **Exhaustion of the canonical optimal partition**: whenever a standard-form LP is both primal
and dual feasible, `primalSupportSet A b c ∪ dualSupportSet A b c = Set.univ`. -/
theorem primalSupportSet_union_dualSupportSet_eq_univ
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    primalSupportSet A b c ∪ dualSupportSet A b c = Set.univ := by
  obtain ⟨x, y, hsc⟩ := exists_isStrictlyComplementary_of_feasible hP hD
  rw [← hsc.setOf_pos_eq_primalSupportSet, ← hsc.setOf_dualSlack_pos_eq_dualSupportSet]
  ext j; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases (isStrictlyComplementary_iff_dichotomy.mp hsc).2.2 j with ⟨hxp, -⟩ | ⟨-, hsp⟩
  · exact .inl hxp
  · exact .inr hsp

/-- **Support-invariance characterization of strict complementarity**: unconditionally, `(x, y)` is
strictly complementary iff `x` is primal optimal, `y` is dual optimal, `{j | 0 < x j} =
primalSupportSet A b c`, and `{j | 0 < dualSlack A c y j} = dualSupportSet A b c`. -/
theorem isStrictlyComplementary_iff_optimal_and_supports_eq :
    IsStrictlyComplementary A b c x y ↔
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧
        {j | 0 < x j} = primalSupportSet A b c ∧
        {j | 0 < dualSlack A c y j} = dualSupportSet A b c := by
  refine ⟨fun h ↦ ⟨h.isPrimalOptimal, h.isDualOptimal, h.setOf_pos_eq_primalSupportSet,
    h.setOf_dualSlack_pos_eq_dualSupportSet⟩, ?_⟩
  rintro ⟨hx, hy, hsupp_x, hsupp_y⟩
  refine ⟨hx.isPrimalFeasible, hy.isDualFeasible, complementary_slackness_of_optimal hx hy,
    fun j ↦ ?_⟩
  have hunion := primalSupportSet_union_dualSupportSet_eq_univ ⟨x, hx.isPrimalFeasible⟩
    ⟨y, hy.isDualFeasible⟩
  rw [← hsupp_x, ← hsupp_y] at hunion
  have hj : j ∈ {j | 0 < x j} ∪ {j | 0 < dualSlack A c y j} := by rw [hunion]; trivial
  rcases hj with hxj | hsj
  · exact add_pos_of_pos_of_nonneg hxj (hy.isDualFeasible.dualSlack_nonneg j)
  · exact add_pos_of_nonneg_of_pos (hx.isPrimalFeasible.nonneg j) hsj

/-- **Unconditional maximal-support characterization (primal)**: `x` belongs to a strictly
complementary pair `(x, y)` iff `x` is primal optimal and its support contains that of every primal
optimal solution. -/
theorem exists_isStrictlyComplementary_right_iff_maximal_support :
    (∃ y, IsStrictlyComplementary A b c x y) ↔
      IsPrimalOptimal A b c x ∧ ∀ x', IsPrimalOptimal A b c x' → ∀ j, 0 < x' j → 0 < x j := by
  constructor
  · rintro ⟨y, hsc⟩
    refine ⟨hsc.isPrimalOptimal, fun x' hx' j hxj ↦ ?_⟩
    have hj : j ∈ primalSupportSet A b c := ⟨x', hx', hxj⟩
    rwa [← hsc.setOf_pos_eq_primalSupportSet] at hj
  · rintro ⟨hx, hmax⟩
    obtain ⟨y₀, hy₀, -⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
    obtain ⟨_, y_star, hsc⟩ :=
      exists_isStrictlyComplementary_of_feasible ⟨x, hx.isPrimalFeasible⟩ ⟨y₀, hy₀⟩
    refine ⟨y_star, isStrictlyComplementary_iff_optimal_and_supports_eq.mpr
      ⟨hx, hsc.isDualOptimal, ?_, hsc.setOf_dualSlack_pos_eq_dualSupportSet⟩⟩
    ext j; simp only [Set.mem_ofPred_eq, mem_primalSupportSet_iff]
    exact ⟨fun hxj ↦ ⟨x, hx, hxj⟩, fun ⟨x', hx', hxj⟩ ↦ hmax x' hx' j hxj⟩

/-- **Unconditional maximal-support characterization (dual)**: `y` belongs to a strictly
complementary pair `(x, y)` iff `y` is dual optimal and the support of `dualSlack A c y` contains
that of every dual optimal solution. -/
theorem exists_isStrictlyComplementary_left_iff_maximal_dualSlack_support :
    (∃ x, IsStrictlyComplementary A b c x y) ↔
      IsDualOptimal A b c y ∧
        ∀ y', IsDualOptimal A b c y' → ∀ j, 0 < dualSlack A c y' j → 0 < dualSlack A c y j := by
  constructor
  · rintro ⟨x, hsc⟩
    refine ⟨hsc.isDualOptimal, fun y' hy' j hsj ↦ ?_⟩
    have hj : j ∈ dualSupportSet A b c := ⟨y', hy', hsj⟩
    rwa [← hsc.setOf_dualSlack_pos_eq_dualSupportSet] at hj
  · rintro ⟨hy, hmax⟩
    obtain ⟨x₀, hx₀, -⟩ := exists_isPrimalFeasible_of_isDualOptimal hy
    obtain ⟨x_star, _, hsc⟩ :=
      exists_isStrictlyComplementary_of_feasible ⟨x₀, hx₀⟩ ⟨y, hy.isDualFeasible⟩
    refine ⟨x_star, isStrictlyComplementary_iff_optimal_and_supports_eq.mpr
      ⟨hsc.isPrimalOptimal, hy, hsc.setOf_pos_eq_primalSupportSet, ?_⟩⟩
    ext j; simp only [Set.mem_ofPred_eq, mem_dualSupportSet_iff]
    exact ⟨fun hsj ↦ ⟨y, hy, hsj⟩, fun ⟨y', hy', hsj⟩ ↦ hmax y' hy' j hsj⟩

/-- **Primal optimal face presentation**: whenever `primalOptimalSet A b c` is nonempty, it equals
`{x | IsPrimalFeasible A b x ∧ ∀ j ∈ dualSupportSet A b c, x j = 0}`. -/
theorem primalOptimalSet_eq_of_nonempty (hne : (primalOptimalSet A b c).Nonempty) :
    primalOptimalSet A b c =
      {x | IsPrimalFeasible A b x ∧ ∀ j ∈ dualSupportSet A b c, x j = 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := exists_isDualFeasible_of_isPrimalOptimal hx₀
  obtain ⟨_, y_star, hsc⟩ :=
    exists_isStrictlyComplementary_of_feasible ⟨x₀, hx₀.isPrimalFeasible⟩ ⟨y₀, hy₀⟩
  ext x; simp only [mem_primalOptimalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨hx.isPrimalFeasible, fun j ⟨y', hy', hy'j⟩ ↦
    (mul_eq_zero.mp (complementary_slackness_of_optimal hx hy' j)).resolve_left hy'j.ne'⟩, ?_⟩
  rintro ⟨hxP, hx0⟩
  refine isPrimalOptimal_of_complementary_slackness hxP hsc.isDualFeasible fun j ↦ ?_
  by_cases hj : 0 < dualSlack A c y_star j
  · rw [hx0 j ⟨y_star, hsc.isDualOptimal, hj⟩, mul_zero]
  · rw [le_antisymm (le_of_not_gt hj) (hsc.isDualFeasible.dualSlack_nonneg j), zero_mul]

/-- **Dual optimal face presentation**: whenever `dualOptimalSet A b c` is nonempty, it equals
`{y | IsDualFeasible A c y ∧ ∀ j ∈ primalSupportSet A b c, dualSlack A c y j = 0}`. -/
theorem dualOptimalSet_eq_of_nonempty (hne : (dualOptimalSet A b c).Nonempty) :
    dualOptimalSet A b c =
      {y | IsDualFeasible A c y ∧ ∀ j ∈ primalSupportSet A b c, dualSlack A c y j = 0} := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := exists_isPrimalFeasible_of_isDualOptimal hy₀
  obtain ⟨x_star, _, hsc⟩ :=
    exists_isStrictlyComplementary_of_feasible ⟨x₀, hx₀⟩ ⟨y₀, hy₀.isDualFeasible⟩
  ext y; simp only [mem_dualOptimalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨hy.isDualFeasible, fun j ⟨x', hx', hx'j⟩ ↦
    (mul_eq_zero.mp (complementary_slackness_of_optimal hx' hy j)).resolve_right hx'j.ne'⟩, ?_⟩
  rintro ⟨hyD, hy0⟩
  refine isDualOptimal_of_complementary_slackness hsc.isPrimalFeasible hyD fun j ↦ ?_
  by_cases hj : 0 < x_star j
  · rw [hy0 j ⟨x_star, hsc.isPrimalOptimal, hj⟩, zero_mul]
  · rw [le_antisymm (le_of_not_gt hj) (hsc.isPrimalFeasible.nonneg j), mul_zero]

private def primalOptMat [DecidableEq n] (A : Matrix m n K) (b : m → K) (c : n → K) :
    Matrix (((m ⊕ m) ⊕ n) ⊕ dualSupportSet A b c) n K :=
  Matrix.of fun r j ↦ match r with
    | .inl (.inl (.inl i)) => A i j
    | .inl (.inl (.inr i)) => -A i j
    | .inl (.inr j') => if j' = j then -1 else 0
    | .inr k => if k.val = j then 1 else 0

private def primalOptRhs (A : Matrix m n K) (b : m → K) (c : n → K) :
    ((m ⊕ m) ⊕ n) ⊕ dualSupportSet A b c → K :=
  Sum.elim (Sum.elim (Sum.elim b (-b)) 0) 0

private lemma primalOptimalSet_eq_matrixPolyhedron [DecidableEq n]
    (hne : (primalOptimalSet A b c).Nonempty) :
    primalOptimalSet A b c = (primalOptMat A b c).matrixPolyhedron (primalOptRhs A b c) := by
  classical
  rw [primalOptimalSet_eq_of_nonempty hne]
  ext z; rw [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨⟨hAz, hz0⟩, hzN⟩ (((i | i) | j) | k)
    · exact (congrFun hAz i).le
    · simp only [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      exact neg_le_neg (congrFun hAz i).ge
    · simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hz0 j
    · simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using
        (hzN k.val k.property).le
  · intro hMz
    have hz0 : 0 ≤ z := fun j ↦ by
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hMz (.inl (.inr j))
    refine ⟨⟨funext fun i ↦ le_antisymm (hMz (.inl (.inl (.inl i)))) (neg_le_neg_iff.mp (by
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using
        hMz (.inl (.inl (.inr i))))), hz0⟩, fun j hj ↦ le_antisymm ?_ (hz0 j)⟩
    simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hMz (.inr ⟨j, hj⟩)

private lemma notMem_implicitEqRows_primalOptMat_iff [DecidableEq n]
    (hne : (primalOptimalSet A b c).Nonempty) (r : ((m ⊕ m) ⊕ n) ⊕ dualSupportSet A b c) :
    r ∉ (primalOptMat A b c).implicitEqRows (primalOptRhs A b c) ↔
      ∃ j ∈ primalSupportSet A b c, r = .inl (.inr j) := by
  classical
  rw [Matrix.notMem_implicitEqRows_iff, ← primalOptimalSet_eq_matrixPolyhedron hne]
  rcases r with ((i | i) | j) | k
  · refine ⟨fun ⟨p, hp, hlt⟩ ↦ False.elim ?_, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    exact hlt.not_ge (congrFun hp.isPrimalFeasible.mulVec_eq i).ge
  · refine ⟨fun ⟨p, hp, hlt⟩ ↦ False.elim ?_, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    simp only [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hlt
    exact hlt.not_ge (neg_le_neg (congrFun hp.isPrimalFeasible.mulVec_eq i).le)
  · constructor
    · rintro ⟨p, hp, hlt⟩
      refine ⟨j, ⟨p, hp, ?_⟩, rfl⟩
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hlt
    · rintro ⟨j', ⟨p, hp, hpj⟩, heq⟩
      cases heq
      refine ⟨p, hp, ?_⟩
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hpj
  · refine ⟨fun ⟨p, hp, hlt⟩ ↦ False.elim ?_, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    rw [primalOptimalSet_eq_of_nonempty hne] at hp
    simp [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct, hp.2 k.val k.property] at hlt

/-- **Affine hull of the primal optimal face**: whenever `primalOptimalSet A b c` is nonempty over
a linearly ordered field `K`, its `K`-affine span is
`{x | A *ᵥ x = b ∧ ∀ j ∈ dualSupportSet A b c, x j = 0}`. -/
theorem affineSpan_primalOptimalSet_eq (hne : (primalOptimalSet A b c).Nonempty) :
    (affineSpan K (primalOptimalSet A b c) : Set (n → K)) =
      {x | A *ᵥ x = b ∧ ∀ j ∈ dualSupportSet A b c, x j = 0} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := exists_isDualFeasible_of_isPrimalOptimal hx₀
  have hpoly := primalOptimalSet_eq_matrixPolyhedron ⟨x₀, hx₀⟩
  rw [hpoly, (primalOptMat A b c).affineSpan_matrixPolyhedron_eq (hpoly ▸ ⟨x₀, hx₀⟩)]
  have hpart := primalSupportSet_union_dualSupportSet_eq_univ ⟨x₀, hx₀.isPrimalFeasible⟩ ⟨y₀, hy₀⟩
  have himp : ∀ r, r ∈ (primalOptMat A b c).implicitEqRows (primalOptRhs A b c) ↔
      ∀ j ∈ primalSupportSet A b c, r ≠ .inl (.inr j) := fun r ↦
    ⟨fun h j hj heq ↦ (notMem_implicitEqRows_primalOptMat_iff ⟨x₀, hx₀⟩ r).mpr ⟨j, hj, heq⟩ h,
     fun h ↦ by
       by_contra hnot
       obtain ⟨j, hj, heq⟩ := (notMem_implicitEqRows_primalOptMat_iff ⟨x₀, hx₀⟩ r).mp hnot
       exact h j hj heq⟩
  ext z; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ⟨funext fun i ↦ hz (.inl (.inl (.inl i))) ((himp _).mpr (by simp)),
    fun j hj ↦ by
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using
        hz (.inr ⟨j, hj⟩) ((himp _).mpr (by simp))⟩, ?_⟩
  rintro ⟨hAz, hzN⟩ (((i | i) | j) | k) hr
  · exact congrFun hAz i
  · simp only [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (congrFun hAz i)
  · have hjN : j ∈ dualSupportSet A b c :=
      (by rw [hpart]; trivial : j ∈ primalSupportSet A b c ∪ dualSupportSet A b c).resolve_left
        fun hj ↦ (himp _).mp hr j hj rfl
    simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hzN j hjN
  · simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hzN k.val k.property

private def dualOptMat (A : Matrix m n K) (b : m → K) (c : n → K) :
    Matrix (n ⊕ primalSupportSet A b c) m K :=
  Matrix.of fun r i ↦ match r with | .inl j => A i j | .inr k => -A i k.val

private def dualOptRhs (A : Matrix m n K) (b : m → K) (c : n → K) :
    n ⊕ primalSupportSet A b c → K :=
  Sum.elim c (fun k ↦ -c k.val)

omit [IsStrictOrderedRing K] in
private lemma dualOptMat_mulVec_inr (q : m → K) (k : primalSupportSet A b c) :
    (dualOptMat A b c *ᵥ q) (.inr k) = -(Aᵀ *ᵥ q) k.val := by
  simp [dualOptMat, Matrix.mulVec, dotProduct]

private lemma dualOptimalSet_eq_matrixPolyhedron (hne : (dualOptimalSet A b c).Nonempty) :
    dualOptimalSet A b c = (dualOptMat A b c).matrixPolyhedron (dualOptRhs A b c) := by
  rw [dualOptimalSet_eq_of_nonempty hne]
  ext q; rw [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨hqD, hqB⟩ (j | k)
    · exact hqD.le j
    · rw [dualOptMat_mulVec_inr, dualOptRhs, Sum.elim_inr]
      exact neg_le_neg (sub_eq_zero.mp (hqB k.val k.property)).le
  · intro hMq
    refine ⟨fun j ↦ hMq (.inl j), fun j hj ↦ sub_eq_zero.mpr (le_antisymm ?_ (hMq (.inl j)))⟩
    have hinr := hMq (.inr ⟨j, hj⟩)
    rw [dualOptMat_mulVec_inr, dualOptRhs, Sum.elim_inr] at hinr
    exact neg_le_neg_iff.mp hinr

private lemma notMem_implicitEqRows_dualOptMat_iff (hne : (dualOptimalSet A b c).Nonempty)
    (r : n ⊕ primalSupportSet A b c) :
    r ∉ (dualOptMat A b c).implicitEqRows (dualOptRhs A b c) ↔
      ∃ j ∈ dualSupportSet A b c, r = .inl j := by
  rw [Matrix.notMem_implicitEqRows_iff, ← dualOptimalSet_eq_matrixPolyhedron hne]
  rcases r with j | k
  · constructor
    · rintro ⟨q, hq, hlt⟩
      exact ⟨j, ⟨q, hq, sub_pos.mpr hlt⟩, rfl⟩
    · rintro ⟨j', ⟨q, hq, hqj⟩, heq⟩
      cases heq
      exact ⟨q, hq, sub_pos.mp hqj⟩
  · refine ⟨fun ⟨q, hq, hlt⟩ ↦ False.elim ?_, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    rw [dualOptimalSet_eq_of_nonempty hne] at hq
    rw [dualOptMat_mulVec_inr, dualOptRhs, Sum.elim_inr] at hlt
    exact hlt.not_ge (neg_le_neg (sub_eq_zero.mp (hq.2 k.val k.property)).ge)

/-- **Affine hull of the dual optimal face**: whenever `dualOptimalSet A b c` is nonempty over a
linearly ordered field `K`, its `K`-affine span is
`{y | ∀ j ∈ primalSupportSet A b c, dualSlack A c y j = 0}`. -/
theorem affineSpan_dualOptimalSet_eq (hne : (dualOptimalSet A b c).Nonempty) :
    (affineSpan K (dualOptimalSet A b c) : Set (m → K)) =
      {y | ∀ j ∈ primalSupportSet A b c, dualSlack A c y j = 0} := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := exists_isPrimalFeasible_of_isDualOptimal hy₀
  have hpoly := dualOptimalSet_eq_matrixPolyhedron ⟨y₀, hy₀⟩
  rw [hpoly, (dualOptMat A b c).affineSpan_matrixPolyhedron_eq (hpoly ▸ ⟨y₀, hy₀⟩)]
  have hpart := primalSupportSet_union_dualSupportSet_eq_univ ⟨x₀, hx₀⟩ ⟨y₀, hy₀.isDualFeasible⟩
  have himp : ∀ r, r ∈ (dualOptMat A b c).implicitEqRows (dualOptRhs A b c) ↔
      ∀ j ∈ dualSupportSet A b c, r ≠ .inl j := fun r ↦
    ⟨fun h j hj heq ↦ (notMem_implicitEqRows_dualOptMat_iff ⟨y₀, hy₀⟩ r).mpr ⟨j, hj, heq⟩ h,
     fun h ↦ by
       by_contra hnot
       obtain ⟨j, hj, heq⟩ := (notMem_implicitEqRows_dualOptMat_iff ⟨y₀, hy₀⟩ r).mp hnot
       exact h j hj heq⟩
  ext q; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hq j hj ↦ ?_, ?_⟩
  · have hqj := hq (.inr ⟨j, hj⟩) ((himp _).mpr (by simp))
    rw [dualOptMat_mulVec_inr, dualOptRhs, Sum.elim_inr, neg_inj] at hqj
    rw [dualSlack_apply, sub_eq_zero]; exact hqj.symm
  · rintro hqB (j | k) hr
    · have hjB : j ∈ primalSupportSet A b c :=
        (by rw [hpart]; trivial : j ∈ primalSupportSet A b c ∪ dualSupportSet A b c).resolve_right
          fun hj ↦ (himp _).mp hr j hj rfl
      exact (sub_eq_zero.mp (hqB j hjB)).symm
    · rw [dualOptMat_mulVec_inr, dualOptRhs, Sum.elim_inr]
      exact congrArg Neg.neg (sub_eq_zero.mp (hqB k.val k.property)).symm

end OptimalPartition

section OptimalFaceRelativeInterior
variable {m n : Type*} [Fintype m] [Fintype n]
  {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {y : m → ℝ}

/-- **Unconditional relative interior of the primal optimal face**: over `ℝ`,
`x ∈ intrinsicInterior ℝ (primalOptimalSet A b c)` iff there exists `y : m → ℝ` such that `(x, y)`
is strictly complementary. -/
theorem mem_intrinsicInterior_primalOptimalSet_iff :
    x ∈ intrinsicInterior ℝ (primalOptimalSet A b c) ↔
      ∃ y : m → ℝ, IsStrictlyComplementary A b c x y := by
  classical
  rcases (primalOptimalSet A b c).eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun hx ↦ ?_, fun ⟨_, hsc⟩ ↦ ?_⟩
    · rw [hemp, intrinsicInterior_empty] at hx; exact hx.elim
    · have hm : x ∈ primalOptimalSet A b c := hsc.isPrimalOptimal; rw [hemp] at hm; exact hm.elim
  · rw [primalOptimalSet_eq_matrixPolyhedron hne, Matrix.mem_intrinsicInterior_matrixPolyhedron_iff,
      ← primalOptimalSet_eq_matrixPolyhedron hne,
      exists_isStrictlyComplementary_right_iff_maximal_support, mem_primalOptimalSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun hlt x' hx' j hxj ↦ ?_, fun hmax r hr ↦ ?_⟩
    · have hlt' := hlt (.inl (.inr j))
        ((notMem_implicitEqRows_primalOptMat_iff hne _).mpr ⟨j, ⟨x', hx', hxj⟩, rfl⟩)
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hlt'
    · obtain ⟨j, ⟨x', hx', hxj⟩, rfl⟩ := (notMem_implicitEqRows_primalOptMat_iff hne r).mp hr
      simpa [primalOptMat, primalOptRhs, Matrix.mulVec, dotProduct] using hmax x' hx' j hxj

/-- **Unconditional relative interior of the dual optimal face**: over `ℝ`,
`y ∈ intrinsicInterior ℝ (dualOptimalSet A b c)` iff there exists `x : n → ℝ` such that `(x, y)` is
strictly complementary. -/
theorem mem_intrinsicInterior_dualOptimalSet_iff :
    y ∈ intrinsicInterior ℝ (dualOptimalSet A b c) ↔
      ∃ x : n → ℝ, IsStrictlyComplementary A b c x y := by
  rcases (dualOptimalSet A b c).eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun hy ↦ ?_, fun ⟨_, hsc⟩ ↦ ?_⟩
    · rw [hemp, intrinsicInterior_empty] at hy; exact hy.elim
    · have hm : y ∈ dualOptimalSet A b c := hsc.isDualOptimal; rw [hemp] at hm; exact hm.elim
  · rw [dualOptimalSet_eq_matrixPolyhedron hne, Matrix.mem_intrinsicInterior_matrixPolyhedron_iff,
      ← dualOptimalSet_eq_matrixPolyhedron hne,
      exists_isStrictlyComplementary_left_iff_maximal_dualSlack_support, mem_dualOptimalSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun hlt y' hy' j hsj ↦ ?_, fun hmax r hr ↦ ?_⟩
    · have hlt' := hlt (.inl j)
        ((notMem_implicitEqRows_dualOptMat_iff hne _).mpr ⟨j, ⟨y', hy', hsj⟩, rfl⟩)
      exact sub_pos.mpr hlt'
    · obtain ⟨j, ⟨y', hy', hsj⟩, rfl⟩ := (notMem_implicitEqRows_dualOptMat_iff hne r).mp hr
      exact sub_pos.mp (hmax y' hy' j hsj)

/-- **Geometric characterization of strict complementarity**: over `ℝ`, `(x, y)` is strictly
complementary iff `x ∈ intrinsicInterior ℝ (primalOptimalSet A b c)` and
`y ∈ intrinsicInterior ℝ (dualOptimalSet A b c)`. -/
theorem isStrictlyComplementary_iff_mem_intrinsicInterior :
    IsStrictlyComplementary A b c x y ↔
      x ∈ intrinsicInterior ℝ (primalOptimalSet A b c) ∧
        y ∈ intrinsicInterior ℝ (dualOptimalSet A b c) := by
  rw [mem_intrinsicInterior_primalOptimalSet_iff, mem_intrinsicInterior_dualOptimalSet_iff]
  exact ⟨fun h ↦ ⟨⟨y, h⟩, ⟨x, h⟩⟩, fun ⟨⟨_, hxy'⟩, ⟨_, hx'y⟩⟩ ↦
    isStrictlyComplementary_iff_optimal_and_supports_eq.mpr ⟨hxy'.isPrimalOptimal,
      hx'y.isDualOptimal, hxy'.setOf_pos_eq_primalSupportSet,
      hx'y.setOf_dualSlack_pos_eq_dualSupportSet⟩⟩

/-- **Product relative-interior characterization of strict complementarity**: over `ℝ`, `(x, y)`
lies in `intrinsicInterior ℝ (primalOptimalSet A b c ×ˢ dualOptimalSet A b c)` iff `(x, y)` is
strictly complementary. -/
theorem mem_intrinsicInterior_prod_optimalSet_iff :
    (x, y) ∈ intrinsicInterior ℝ (primalOptimalSet A b c ×ˢ dualOptimalSet A b c) ↔
      IsStrictlyComplementary A b c x y := by
  rw [intrinsicInterior_prod_eq, Set.mem_prod,
    ← isStrictlyComplementary_iff_mem_intrinsicInterior]

end OptimalFaceRelativeInterior
end LinearProgramming

/-! ### Nontrivial witnesses and sharpness counterexamples -/

namespace Matrix

private lemma interior_eq_empty_of_coord_zero {S : Set (Fin 2 → ℝ)} (hS : ∀ x ∈ S, x 0 = 0) :
    interior S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hy : (![r / 2, x 1] : Fin 2 → ℝ) ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, dist_eq_norm, hS x (interior_subset hx),
        sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; linarith
    · simpa using hr_pos
  exact (half_pos hr_pos).ne' (hS _ hy)

/-- Positive and negative `Fin 2` witnesses for `Matrix.implicitEqRows`, `intrinsicInterior`, and
`intrinsicFrontier` on the ray `{0} × [0, ∞)` in `Fin 2 → ℝ`. -/
theorem exists_mem_and_notMem_implicitEqRows_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ),
      (0 : Fin 3) ∈ A.implicitEqRows b ∧
      (2 : Fin 3) ∉ A.implicitEqRows b ∧
      interior (A.matrixPolyhedron b) = ∅ ∧
      ![0, 1] ∈ intrinsicInterior ℝ (A.matrixPolyhedron b) ∧
      ![0, 0] ∈ intrinsicFrontier ℝ (A.matrixPolyhedron b) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, -1]]
  let b : Fin 3 → ℝ := 0
  have hmem : ∀ x : Fin 2 → ℝ, x ∈ A.matrixPolyhedron b ↔ x 0 = 0 ∧ 0 ≤ x 1 := fun x ↦ by
    rw [A.mem_matrixPolyhedron_iff, Pi.le_def]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact ⟨by linarith, by linarith⟩
    · fin_cases i
      · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0]
      · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0]
      · simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0] using hx1
  have himp0 : (0 : Fin 3) ∈ A.implicitEqRows b := fun x hx ↦ by
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ((hmem x).mp hx).1]
  have himp1 : (1 : Fin 3) ∈ A.implicitEqRows b := fun x hx ↦ by
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ((hmem x).mp hx).1]
  have hnot2 : (2 : Fin 3) ∉ A.implicitEqRows b := notMem_implicitEqRows_iff.mpr
    ⟨![0, 1], (hmem _).mpr ⟨rfl, zero_le_one⟩, by
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  refine ⟨A, b, himp0, hnot2, interior_eq_empty_of_coord_zero fun x hx ↦ ((hmem x).mp hx).1,
    mem_intrinsicInterior_matrixPolyhedron_iff.mpr ⟨(hmem _).mpr ⟨rfl, zero_le_one⟩, fun i hi ↦ ?_⟩,
    by rw [intrinsicFrontier_matrixPolyhedron_eq, Set.mem_iUnion₂]
       exact ⟨2, hnot2, (hmem _).mpr ⟨rfl, le_rfl⟩, by
         simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
  fin_cases i
  · exact (hi himp0).elim
  · exact (hi himp1).elim
  · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Sharpness of `[Finite m]`**: on `Fin 2 → ℝ` with countable row set `ℕ ⊕ ℕ`, there exist `A, b`
with `∀ i, A i ≠ 0`, `(A.matrixPolyhedron b).Nonempty`, and `A.implicitEqRows b = ∅`, yet
`(affineSpan ℝ (A.matrixPolyhedron b) : Set (Fin 2 → ℝ)) ≠ {x | ∀ i ∈ A.implicitEqRows b,
(A *ᵥ x) i = b i}` and `interior (A.matrixPolyhedron b) = ∅`. -/
theorem exists_countable_matrixPolyhedron_affineSpan_ne_and_interior_empty :
    ∃ (A : Matrix (ℕ ⊕ ℕ) (Fin 2) ℝ) (b : ℕ ⊕ ℕ → ℝ),
      (∀ i, A i ≠ 0) ∧ (A.matrixPolyhedron b).Nonempty ∧ A.implicitEqRows b = ∅ ∧
      (affineSpan ℝ (A.matrixPolyhedron b) : Set (Fin 2 → ℝ)) ≠
        {x | ∀ i ∈ A.implicitEqRows b, (A *ᵥ x) i = b i} ∧
      interior (A.matrixPolyhedron b) = ∅ := by
  let A : Matrix (ℕ ⊕ ℕ) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | .inl _, 0 => 1 | .inr _, 0 => -1 | _, 1 => 0
  let b : ℕ ⊕ ℕ → ℝ := Sum.elim (fun k ↦ ((k : ℝ) + 1)⁻¹) (fun k ↦ ((k : ℝ) + 1)⁻¹)
  have hmem : ∀ x : Fin 2 → ℝ, x ∈ A.matrixPolyhedron b ↔ x 0 = 0 := fun x ↦ by
    rw [A.mem_matrixPolyhedron_iff, Pi.le_def]
    refine ⟨fun h ↦ ?_, fun hx0 i ↦ ?_⟩
    · by_contra hx0
      obtain ⟨k, hk⟩ := exists_nat_gt (|x 0|)⁻¹
      have hlt : ((k : ℝ) + 1)⁻¹ < |x 0| :=
        (inv_lt_comm₀ (by positivity) (abs_pos.mpr hx0)).mpr (by linarith)
      have h_inl := h (.inl k); have h_inr := h (.inr k)
      simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, zero_mul, add_zero, one_mul, neg_one_mul] at h_inl h_inr
      linarith [abs_le.mpr ⟨by linarith, h_inl⟩]
    · rcases i with k | k <;>
        simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, hx0, mul_zero, zero_mul, add_zero] <;> positivity
  have hA_ne : ∀ i : ℕ ⊕ ℕ, A i ≠ 0 := by
    rintro (k | k) h0 <;> { have := congrFun h0 0; norm_num [A] at this }
  have himp : A.implicitEqRows b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i ↦ by
    rcases i with k | k <;> rw [notMem_implicitEqRows_iff] <;> refine ⟨0, (hmem 0).mpr rfl, ?_⟩ <;>
      { simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero]; positivity }
  have haff_ne : (affineSpan ℝ (A.matrixPolyhedron b) : Set (Fin 2 → ℝ)) ≠
      {x | ∀ i ∈ A.implicitEqRows b, (A *ᵥ x) i = b i} := fun heq ↦ by
    have h1 : (![1, 0] : Fin 2 → ℝ) ∈ affineSpan ℝ (A.matrixPolyhedron b) := by
      change (![1, 0] : Fin 2 → ℝ) ∈ (affineSpan ℝ (A.matrixPolyhedron b) : Set (Fin 2 → ℝ))
      rw [heq]; simp [himp]
    let f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj 0).toAffineMap
    have heq0 : (A.matrixPolyhedron b).EqOn f (AffineMap.const ℝ (Fin 2 → ℝ) 0) :=
      fun p hp ↦ (hmem p).mp hp
    have hval := AffineMap.eqOn_affineSpan heq0 h1
    change (![1, 0] : Fin 2 → ℝ) 0 = 0 at hval; norm_num at hval
  exact ⟨A, b, hA_ne, ⟨0, (hmem 0).mpr rfl⟩, himp, haff_ne,
    interior_eq_empty_of_coord_zero fun x hx ↦ (hmem x).mp hx⟩

/-- **Sharpness of nonzero rows `∀ i, A i ≠ 0`**: on `Fin 2 → ℝ`, a zero row `0 ⬝ᵥ x ≤ 0` yields a
matrix polyhedron with nonempty topological interior whose `implicitEqRows` is nonempty. -/
theorem exists_zero_row_interior_nonempty_and_implicitEqRows_nonempty_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ),
      (interior (A.matrixPolyhedron b)).Nonempty ∧ (A.implicitEqRows b).Nonempty := by
  refine ⟨0, 0, ?_, ⟨0, fun _ _ ↦ by simp⟩⟩
  have huniv : (0 : Matrix (Fin 1) (Fin 2) ℝ).matrixPolyhedron 0 = Set.univ := by
    ext x; simp [Matrix.mem_matrixPolyhedron_iff]
  rw [huniv, interior_univ]; exact ⟨0, trivial⟩

/-- **Sharpness of skew-symmetry `Mᵀ = -M` in Tucker's theorem**: for `M = -1 : Matrix (Fin 2)
(Fin 2) ℚ`, no `w ≥ 0` satisfies both `0 ≤ M *ᵥ w` and `∀ i, 0 < w i + (M *ᵥ w) i`. -/
theorem not_exists_tucker_pos_of_neg_one_fin2 :
    ¬ ∃ w : Fin 2 → ℚ, 0 ≤ w ∧ 0 ≤ (-1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ w ∧
        ∀ i : Fin 2, 0 < w i + ((-1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ w) i := by
  rintro ⟨w, _, _, hpos⟩
  have h0 := hpos 0
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, add_neg_cancel, lt_irrefl] at h0

end Matrix

namespace LinearProgramming

/-- **Sharpness of dual feasibility in Goldman–Tucker**: on `Fin 2 → ℚ`, there exists a primal
feasible standard-form LP admitting no strictly complementary pair. -/
theorem exists_primalFeasible_not_exists_isStrictlyComplementary_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℚ) (b : Fin 1 → ℚ) (c : Fin 2 → ℚ),
      (∃ x, IsPrimalFeasible A b x) ∧ ¬ ∃ x y, IsStrictlyComplementary A b c x y := by
  refine ⟨0, 0, ![-1, 0], ⟨0, by simp [isPrimalFeasible_iff]⟩, fun ⟨_, _, hsc⟩ ↦ ?_⟩
  have hd := hsc.isDualFeasible.le 0
  norm_num [Matrix.mulVec] at hd

/-- **Sharpness of primal feasibility in Goldman–Tucker**: on `Fin 2 → ℚ`, there exists a dual
feasible standard-form LP admitting no strictly complementary pair. -/
theorem exists_dualFeasible_not_exists_isStrictlyComplementary_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℚ) (b : Fin 1 → ℚ) (c : Fin 2 → ℚ),
      (∃ y, IsDualFeasible A c y) ∧ ¬ ∃ x y, IsStrictlyComplementary A b c x y := by
  refine ⟨0, ![1], 0, ⟨0, by simp [isDualFeasible_iff]⟩, fun ⟨_, _, hsc⟩ ↦ ?_⟩
  have hp := congrFun hsc.isPrimalFeasible.mulVec_eq 0
  norm_num at hp

/-- Positive and negative `Fin 2 → ℚ` witnesses for `IsIneqStrictlyComplementary`. -/
theorem exists_isIneqStrictlyComplementary_and_not_fin2 :
    (∃ x y : Fin 2 → ℚ,
      IsIneqStrictlyComplementary (1 : Matrix (Fin 2) (Fin 2) ℚ) ![1, -1] ![1, 1] x y) ∧
    ∃ x y : Fin 2 → ℚ,
      ¬ IsIneqStrictlyComplementary (1 : Matrix (Fin 2) (Fin 2) ℚ) ![1, -1] ![1, 1] x y := by
  refine ⟨⟨![1, 0], ![1, 0], ?_⟩, ⟨0, 0, fun h ↦ ?_⟩⟩
  · rw [isIneqStrictlyComplementary_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun j ↦ by fin_cases j <;> norm_num [dualSlack_apply],
      fun i ↦ by fin_cases i <;> norm_num,
      fun j ↦ by fin_cases j <;> norm_num [dualSlack_apply],
      fun i ↦ by fin_cases i <;> norm_num⟩
  · have h0 := h.1.le_mulVec 0; norm_num at h0

/-- **Degenerate simplex LP witness on `Fin 3 → ℝ`**: for `min x 2` subject to
`x 0 + x 1 + x 2 = 1` and `x ≥ 0`, `![1, 0, 0]` is a primal optimal extreme point of the feasible
set, **every** primal optimal extreme point fails strict complementarity with every dual vector,
while `![1 / 2, 1 / 2, 0]` is strictly complementary with `0` and lies in
`intrinsicInterior ℝ (primalOptimalSet A b c)`. -/
theorem exists_degenerate_lp_extremePoints_not_strictlyComplementary_fin3 :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (b : Fin 1 → ℝ) (c : Fin 3 → ℝ),
      ![1, 0, 0] ∈ Set.extremePoints ℝ {x | IsPrimalFeasible A b x} ∧
      IsPrimalOptimal A b c ![1, 0, 0] ∧
      (∀ x ∈ Set.extremePoints ℝ {x | IsPrimalFeasible A b x},
        IsPrimalOptimal A b c x → ∀ y, ¬ IsStrictlyComplementary A b c x y) ∧
      IsStrictlyComplementary A b c ![1 / 2, 1 / 2, 0] 0 ∧
      ![1 / 2, 1 / 2, 0] ∈ intrinsicInterior ℝ (primalOptimalSet A b c) := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 3 → ℝ := ![0, 0, 1]
  have hmulVec : ∀ x : Fin 3 → ℝ, (A *ᵥ x) 0 = x 0 + x 1 + x 2 := fun x ↦ by
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, one_mul]
  have hAy : ∀ (y : Fin 1 → ℝ) (j : Fin 3), (Aᵀ *ᵥ y) j = y 0 := fun y j ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hc_dot : ∀ x : Fin 3 → ℝ, c ⬝ᵥ x = x 2 := fun x ↦ by simp [c, dotProduct, Fin.sum_univ_three]
  have he₀_feas : IsPrimalFeasible A b ![1, 0, 0] :=
    ⟨funext fun i ↦ by fin_cases i; norm_num [hmulVec, b], fun j ↦ by fin_cases j <;> norm_num⟩
  have he₁_feas : IsPrimalFeasible A b ![0, 1, 0] :=
    ⟨funext fun i ↦ by fin_cases i; norm_num [hmulVec, b], fun j ↦ by fin_cases j <;> norm_num⟩
  have he₀_opt : IsPrimalOptimal A b c ![1, 0, 0] :=
    ⟨he₀_feas, fun x' hx' ↦ by rw [hc_dot, hc_dot]; simpa using hx'.nonneg 2⟩
  have he₀_ext : ![1, 0, 0] ∈ Set.extremePoints ℝ {x | IsPrimalFeasible A b x} := by
    rw [mem_extremePoints_iff_left]
    refine ⟨he₀_feas, fun x hx y hy ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    have hcomb1 := congrFun hcomb 1; have hcomb2 := congrFun hcomb 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val] at hcomb1 hcomb2
    have hx1 : x 1 = 0 := by nlinarith [hx.nonneg 1, hy.nonneg 1]
    have hx2 : x 2 = 0 := by nlinarith [hx.nonneg 2, hy.nonneg 2]
    have hx_sum := congrFun hx.mulVec_eq 0; rw [hmulVec] at hx_sum
    have hx0 : x 0 = 1 := by simp only [b] at hx_sum; linarith
    ext j; fin_cases j <;> simp [hx0, hx1, hx2]
  have hmid_sc : IsStrictlyComplementary A b c ![1 / 2, 1 / 2, 0] 0 :=
    ⟨⟨funext fun i ↦ by fin_cases i; norm_num [hmulVec, b], fun j ↦ by fin_cases j <;> norm_num⟩,
      fun j ↦ by rw [hAy]; fin_cases j <;> norm_num [c],
      fun j ↦ by fin_cases j <;> norm_num [dualSlack_apply, hAy, c],
      fun j ↦ by fin_cases j <;> norm_num [dualSlack_apply, hAy, c]⟩
  refine ⟨A, b, c, he₀_ext, he₀_opt, fun x hx_ext hx_opt y hsc ↦ ?_, hmid_sc,
    mem_intrinsicInterior_primalOptimalSet_iff.mpr ⟨0, hmid_sc⟩⟩
  have hy0_eq : y 0 = 0 := by
    have hle : y 0 ≤ 0 := by have h := hsc.isDualFeasible.le 0; rwa [hAy] at h
    have h := primalObj_eq_dualObj_of_optimal he₀_opt hsc.isDualOptimal
    rw [hc_dot] at h
    simp only [b, dotProduct, Fin.sum_univ_one, one_mul, Fin.isValue, Matrix.cons_val] at h
    exact le_antisymm hle h.le
  have hx0_pos : 0 < x 0 := by simpa [dualSlack_apply, hAy, hy0_eq, c] using hsc.add_pos 0
  have hx1_pos : 0 < x 1 := by simpa [dualSlack_apply, hAy, hy0_eq, c] using hsc.add_pos 1
  have hx2_zero : x 2 = 0 := by
    have h := primalObj_eq_dualObj_of_optimal hx_opt hsc.isDualOptimal
    rw [hc_dot] at h; simpa [b, dotProduct, Fin.sum_univ_one, hy0_eq] using h
  have hx_sum : x 0 + x 1 = 1 := by
    have h := congrFun hx_opt.isPrimalFeasible.mulVec_eq 0
    rwa [hmulVec, hx2_zero, add_zero] at h
  rw [mem_extremePoints_iff_left] at hx_ext
  have hseg : x ∈ openSegment ℝ (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] :=
    ⟨x 0, x 1, hx0_pos, hx1_pos, hx_sum, by ext j; fin_cases j <;> simp [hx2_zero]⟩
  have h1 := congrFun (hx_ext.2 ![1, 0, 0] he₀_feas ![0, 1, 0] he₁_feas hseg) 1
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact hx1_pos.ne h1

end LinearProgramming
