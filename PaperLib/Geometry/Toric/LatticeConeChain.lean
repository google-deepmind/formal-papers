module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.Module.Primitive.Matrix
public import TauCeti.Algebra.Module.Primitive.Rational
public import TauCeti.Algebra.Module.Primitive.SingleRelation
public import TauCeti.Algebra.Module.Primitive.Submodule
public import TauCeti.Algebra.Module.Primitive.TensorProduct

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Ordered Simplicial Lattice Cones, Dual Bases, Cone Characters, and Cone Chains

Ordered simplicial lattice cones in `ℤ^n`, rational dual bases, fundamental parallelepipeds,
finite quotient character groups with orthogonality, `GL_n(ℤ)` action, free abelian cone chain
complexes (`∂² = 0`), and the Dedekind cone `C(q; p₁, …, p_d)` with its dual `Č(q; p₁, …, p_d)`.

## Main declarations

- `TauCeti.Toric.IsPrimitiveLatticeVector`, `TauCeti.Toric.LatticeCone`,
  `TauCeti.Toric.LatticeCone.generatorMatrix`, `TauCeti.Toric.LatticeCone.det`,
  `TauCeti.Toric.LatticeCone.IsNondegenerate`, `TauCeti.Toric.LatticeCone.IsNonsingular`,
  `TauCeti.Toric.LatticeCone.orientationSign`, `TauCeti.Toric.LatticeCone.deleteRay`,
  `TauCeti.Toric.LatticeCone.IsSalientCone`,
  `TauCeti.Toric.LatticeCone.isSalientCone_of_pos_functional`.
- `TauCeti.Toric.LatticeCone.sublattice`, `TauCeti.Toric.LatticeCone.QuotientGroup`,
  `TauCeti.Toric.LatticeCone.finite_quotientGroup`,
  `TauCeti.Toric.LatticeCone.card_quotientGroup`, `TauCeti.Toric.LatticeCone.dualBasisRat`,
  `TauCeti.Toric.LatticeCone.dualCoordRat`, `TauCeti.Toric.LatticeCone.coneCharVec`,
  `TauCeti.Toric.LatticeCone.coneCharQuot`,
  `TauCeti.Toric.LatticeCone.sum_prod_coneCharQuot_pow`,
  `TauCeti.Toric.LatticeCone.fundamentalParallelepiped`,
  `TauCeti.Toric.LatticeCone.fundamentalParallelepipedFinset`,
  `TauCeti.Toric.LatticeCone.parallelepipedEquivQuotient`,
  `TauCeti.Toric.LatticeCone.card_fundamentalParallelepipedFinset`,
  `TauCeti.Toric.LatticeCone.isNonsingular_tfae`.
- `TauCeti.Toric.LatticeCone.smulGL`, `TauCeti.Toric.ConeChain`,
  `TauCeti.Toric.coneBoundary`, `TauCeti.Toric.coneBoundary_comp_coneBoundary`.
- `TauCeti.Toric.dedekindCone`, `TauCeti.Toric.dedekindDualCone`,
  `TauCeti.Toric.det_dedekindCone`, `TauCeti.Toric.isNondegenerate_dedekindCone`,
  `TauCeti.Toric.isSalientCone_dedekindCone`,
  `TauCeti.Toric.exists_unimodular_extension_deleteRay_dedekindCone`,
  `TauCeti.Toric.dualBasisRat_dedekindCone`, `TauCeti.Toric.dedekindParallelepipedEquiv`,
  `TauCeti.Toric.dedekindDualParallelepipedEquiv`.
-/

public section

namespace TauCeti.Toric

open Matrix

/-! ### 1. Primitive lattice vectors -/

section PrimitiveLatticeVector

/-- A lattice vector `v ∈ ℤ^n` is *primitive* (alias for `TauCeti.IsPrimitive v`). -/
abbrev IsPrimitiveLatticeVector {n : ℕ} (v : Fin n → ℤ) : Prop :=
  TauCeti.IsPrimitive v

/-- Divisibility characterization of `IsPrimitiveLatticeVector` on `ℤ^n`: `v` is primitive iff
`v ≠ 0` and its only natural common divisor across all coordinates is `1`. -/
theorem isPrimitiveLatticeVector_iff {n : ℕ} {v : Fin n → ℤ} :
    IsPrimitiveLatticeVector v ↔ v ≠ 0 ∧ ∀ d : ℕ, (∀ i, (d : ℤ) ∣ v i) → d = 1 := by
  refine ⟨fun hv ↦ ⟨hv.ne_zero, fun d hd ↦ ?_⟩, fun ⟨hv0, hdiv⟩ ↦ ?_⟩
  · choose w hw using hd
    exact hv.eq_one_of_eq_nsmul (funext fun i ↦ by simpa [nsmul_eq_mul] using hw i)
  · obtain ⟨d, w, hd, hw, hvw⟩ := TauCeti.exists_eq_zsmul_isPrimitive hv0
    lift d to ℕ using hd.le
    have hd1 : d = 1 := hdiv d fun i ↦ ⟨w i, by simp [hvw]⟩
    subst hd1
    have hveq : v = w := by simpa using hvw
    exact hveq ▸ hw

/-- `IsPrimitiveLatticeVector` on `ℤ^n` is equivalent to `TauCeti.IsPrimitive`. -/
theorem isPrimitiveLatticeVector_iff_isPrimitive {n : ℕ} {v : Fin n → ℤ} :
    IsPrimitiveLatticeVector v ↔ TauCeti.IsPrimitive v := Iff.rfl

theorem isPrimitive_stdBasis {n : ℕ} (i : Fin n) :
    IsPrimitiveLatticeVector (Pi.single i (1 : ℤ) : Fin n → ℤ) :=
  TauCeti.isPrimitive_def.2 ⟨LinearMap.proj i, by simp⟩

theorem not_isPrimitiveLatticeVector_zero (n : ℕ) :
    ¬ IsPrimitiveLatticeVector (0 : Fin n → ℤ) :=
  TauCeti.not_isPrimitive_zero

theorem isPrimitive_neg {n : ℕ} {v : Fin n → ℤ} :
    IsPrimitiveLatticeVector (-v) ↔ IsPrimitiveLatticeVector v :=
  TauCeti.isPrimitive_neg

/-- Multiplying a primitive lattice vector in `ℤ^n` by a unimodular matrix preserves primitivity. -/
theorem isPrimitive_mulVec_of_isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsUnit A.det) {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v) :
    IsPrimitiveLatticeVector (A.mulVec v) := by
  let e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
      (LinearMap.ext fun x ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA])
      (LinearMap.ext fun x ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA])
  exact (LinearEquiv.isPrimitive_iff e).2 hv

/-- Non-vacuity and non-tautology witness on `ℤ²`. -/
theorem exists_isPrimitiveLatticeVector_and_not :
    (∃ v : Fin 2 → ℤ, IsPrimitiveLatticeVector v) ∧
      (∃ v : Fin 2 → ℤ, ¬ IsPrimitiveLatticeVector v) := by
  refine ⟨⟨Pi.single 0 1, isPrimitive_stdBasis 0⟩, ⟨![2, 0], fun h ↦ ?_⟩⟩
  have h2 : (2 : ℕ) = 1 := (isPrimitiveLatticeVector_iff.1 h).2 2 fun i ↦ by
    fin_cases i <;> norm_num
  omega

end PrimitiveLatticeVector

/-! ### 2. Ordered simplicial lattice cones -/

section LatticeConeBasic

/-- An ordered `m`-tuple of primitive lattice vectors in `ℤ^n`, representing an ordered
`m`-simplicial lattice cone `Cone(v₁, …, v_m)`. -/
@[ext]
structure LatticeCone (n m : ℕ) where
  /-- The ordered family of primitive lattice ray generators `v_j ∈ ℤ^n`. -/
  vec : Fin m → Fin n → ℤ
  /-- Every generator is a primitive lattice vector in `ℤ^n`. -/
  primitive : ∀ j, TauCeti.IsPrimitive (vec j)

namespace LatticeCone

variable {n m : ℕ}

/-- The `n × m` integer generator matrix `M_C` whose `j`-th column is `C.vec j`. -/
@[expose] def generatorMatrix (C : LatticeCone n m) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ C.vec j i

theorem generatorMatrix_def (C : LatticeCone n m) :
    C.generatorMatrix = Matrix.of fun i j ↦ C.vec j i := rfl

@[simp, grind =] theorem generatorMatrix_apply (C : LatticeCone n m) (i : Fin n) (j : Fin m) :
    C.generatorMatrix i j = C.vec j i := rfl

/-- The rational generator matrix `M_C` over `ℚ`. -/
@[expose] def ratMatrix (C : LatticeCone n m) : Matrix (Fin n) (Fin m) ℚ :=
  C.generatorMatrix.map (Int.cast : ℤ → ℚ)

theorem ratMatrix_def (C : LatticeCone n m) :
    C.ratMatrix = C.generatorMatrix.map (Int.cast : ℤ → ℚ) := rfl

@[simp, grind =] theorem ratMatrix_apply (C : LatticeCone n m) (i : Fin n) (j : Fin m) :
    C.ratMatrix i j = (C.vec j i : ℚ) := rfl

/-- The determinant `det M_C ∈ ℤ` of an `n`-simplicial lattice cone in `ℤ^n`. -/
@[expose] def det (C : LatticeCone n n) : ℤ := C.generatorMatrix.det

theorem det_def (C : LatticeCone n n) : C.det = C.generatorMatrix.det := rfl

@[simp] theorem det_ratMatrix (C : LatticeCone n n) : C.ratMatrix.det = (C.det : ℚ) := by
  simpa [ratMatrix, det] using (RingHom.map_det (Int.castRingHom ℚ) C.generatorMatrix).symm

/-- An `n`-simplicial lattice cone in `ℤ^n` is *nondegenerate* when `det M_C ≠ 0`. -/
@[expose] def IsNondegenerate (C : LatticeCone n n) : Prop := C.det ≠ 0

@[simp, grind =] theorem isNondegenerate_iff (C : LatticeCone n n) :
    C.IsNondegenerate ↔ C.det ≠ 0 := Iff.rfl

/-- An `n`-simplicial lattice cone in `ℤ^n` is *nonsingular* (unimodular) when `|det M_C| = 1`. -/
@[expose] def IsNonsingular (C : LatticeCone n n) : Prop := |C.det| = 1

@[simp, grind =] theorem isNonsingular_iff (C : LatticeCone n n) :
    C.IsNonsingular ↔ |C.det| = 1 := Iff.rfl

theorem IsNonsingular.isNondegenerate {C : LatticeCone n n} (hC : C.IsNonsingular) :
    C.IsNondegenerate := fun h0 ↦ by rw [isNonsingular_iff, h0, abs_zero] at hC; omega

/-- The orientation sign `Int.sign (det M_C) ∈ {-1, 0, 1}` of an `n`-cone in `ℤ^n`. -/
@[expose] def orientationSign (C : LatticeCone n n) : ℤ := Int.sign C.det

theorem orientationSign_def (C : LatticeCone n n) : C.orientationSign = Int.sign C.det := rfl

/-- Deleting the `k`-th ray of an `(m + 1)`-simplicial lattice cone via `Fin.succAbove k`. -/
@[expose] def deleteRay (C : LatticeCone n (m + 1)) (k : Fin (m + 1)) : LatticeCone n m where
  vec i := C.vec (k.succAbove i)
  primitive i := C.primitive (k.succAbove i)

@[simp, grind =] theorem deleteRay_vec (C : LatticeCone n (m + 1)) (k : Fin (m + 1)) (i : Fin m) :
    (C.deleteRay k).vec i = C.vec (k.succAbove i) := rfl

/-- An ordered `m`-simplicial lattice cone `C` is *salient* (strictly convex) when no nontrivial
nonnegative rational combination of its rays vanishes. -/
@[expose] def IsSalientCone (C : LatticeCone n m) : Prop :=
  ∀ a : Fin m → ℚ, (∀ i, 0 ≤ a i) →
    (∑ i : Fin m, a i • (fun r ↦ (C.vec i r : ℚ))) = 0 → ∀ i, a i = 0

@[simp, grind =]
theorem isSalientCone_iff (C : LatticeCone n m) :
    C.IsSalientCone ↔ ∀ a : Fin m → ℚ, (∀ i, 0 ≤ a i) →
      (∑ i : Fin m, a i • (fun r ↦ (C.vec i r : ℚ))) = 0 → ∀ i, a i = 0 := Iff.rfl

/-- Any rational functional strictly positive on all rays of `C` certifies `C.IsSalientCone`. -/
theorem isSalientCone_of_pos_functional {C : LatticeCone n m}
    (hu : ∃ u : Fin n → ℚ, ∀ i : Fin m, 0 < ∑ r : Fin n, u r * (C.vec i r : ℚ)) :
    C.IsSalientCone := by
  obtain ⟨u, hu⟩ := hu; intro a ha hsum
  have hdot : ∑ i : Fin m, a i * (∑ r : Fin n, u r * (C.vec i r : ℚ)) = 0 := by
    calc ∑ i : Fin m, a i * (∑ r : Fin n, u r * (C.vec i r : ℚ))
        = ∑ r : Fin n, u r * (∑ i : Fin m, a i * (C.vec i r : ℚ)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ r : Fin n, u r * 0 := Finset.sum_congr rfl fun r _ ↦ by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrArg (u r * ·) (congrFun hsum r)
      _ = 0 := by simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (ha i) (hu i).le).1 hdot
  exact fun i ↦ (mul_eq_zero.1 (hzero i (Finset.mem_univ i))).resolve_right (hu i).ne'

theorem IsSalientCone.deleteRay {C : LatticeCone n (m + 1)} (hC : C.IsSalientCone)
    (k : Fin (m + 1)) : (C.deleteRay k).IsSalientCone := by
  intro a ha hsum i
  let b : Fin (m + 1) → ℚ := Fin.insertNth k 0 a
  have hb0 : ∀ j, 0 ≤ b j :=
    Fin.succAboveCases k (by simp [b]) fun l ↦ by simpa [b] using ha l
  have hbs : (∑ j : Fin (m + 1), b j • (fun r ↦ (C.vec j r : ℚ))) = 0 := by
    rw [Fin.sum_univ_succAbove _ k]; simpa [b] using hsum
  simpa [b] using hC b hb0 hbs (k.succAbove i)

private theorem isUnit_det_ratMatrix {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    IsUnit C.ratMatrix.det := by
  rw [det_ratMatrix, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.2 hC

theorem IsNondegenerate.isSalientCone {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    C.IsSalientCone := by
  intro a _ hsum i
  have hmul : C.ratMatrix.mulVec a = 0 := funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hsum r
  have ha0 := congrArg (C.ratMatrix⁻¹).mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_ratMatrix hC),
    Matrix.one_mulVec, Matrix.mulVec_zero] at ha0
  exact congrFun ha0 i

/-- The standard positive-orthant cone `Cone(e₁, …, e_n)` in `ℤ^n`. -/
@[expose] def standard (n : ℕ) : LatticeCone n n where
  vec i := Pi.single i 1
  primitive i := isPrimitive_stdBasis i

@[simp, grind =] theorem standard_vec (n : ℕ) (i : Fin n) :
    (standard n).vec i = Pi.single i 1 := rfl

@[simp] theorem generatorMatrix_standard (n : ℕ) : (standard n).generatorMatrix = 1 := by
  ext i j; simp [Matrix.one_apply, Pi.single_apply]

@[simp] theorem det_standard (n : ℕ) : (standard n).det = 1 := by
  rw [det_def, generatorMatrix_standard, Matrix.det_one]

theorem isNonsingular_standard (n : ℕ) : (standard n).IsNonsingular := by simp [isNonsingular_iff]

/-- Non-vacuity and non-tautology witness for `IsSalientCone` on `ℤ²`. -/
theorem exists_isSalientCone_and_not :
    (∃ C : LatticeCone 2 2, C.IsSalientCone) ∧ (∃ C : LatticeCone 2 2, ¬ C.IsSalientCone) := by
  refine ⟨⟨standard 2, (isNonsingular_standard 2).isNondegenerate.isSalientCone⟩, ?_⟩
  let C : LatticeCone 2 2 :=
    { vec := ![Pi.single 0 1, -Pi.single 0 1]
      primitive := fun j ↦ by
        fin_cases j
        · exact isPrimitive_stdBasis 0
        · exact isPrimitive_neg.2 (isPrimitive_stdBasis 0) }
  refine ⟨C, fun h ↦ ?_⟩
  have h1 := h (fun _ ↦ 1) (fun _ ↦ by norm_num)
    (funext fun r ↦ by fin_cases r <;> simp [C, Fin.sum_univ_two]) 0
  norm_num at h1

/-! ### 3. Sublattice, finite quotient, dual basis, characters, and fundamental parallelepiped -/

/-- The ray sublattice `Λ_C = ∑_j ℤ v_j ⊆ ℤ^n` generated by the rays of `C`. -/
@[expose] def sublattice (C : LatticeCone n m) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure (Set.range C.vec)

theorem sublattice_def (C : LatticeCone n m) :
    C.sublattice = AddSubgroup.closure (Set.range C.vec) := rfl

@[simp] theorem vec_mem_sublattice (C : LatticeCone n m) (j : Fin m) : C.vec j ∈ C.sublattice :=
  AddSubgroup.subset_closure ⟨j, rfl⟩

/-- A vector `v ∈ ℤ^n` lies in `C.sublattice` iff `v = M_C a` for some `a ∈ ℤ^m`. -/
theorem mem_sublattice_iff (C : LatticeCone n m) (v : Fin n → ℤ) :
    v ∈ C.sublattice ↔ ∃ a : Fin m → ℤ, C.generatorMatrix.mulVec a = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · refine AddSubgroup.closure_induction
      (p := fun x _ ↦ ∃ a : Fin m → ℤ, C.generatorMatrix.mulVec a = x) ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [Matrix.mulVec_add, ha, hb]⟩)
      (fun _ _ ⟨a, ha⟩ ↦ ⟨-a, by rw [Matrix.mulVec_neg, ha]⟩) hv
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, funext fun i ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, generatorMatrix_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hj' ↦ absurd (Finset.mem_univ j) hj')]
    simp
  · subst ha
    have hsum : C.generatorMatrix.mulVec a = ∑ j : Fin m, a j • C.vec j := funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]; exact sum_mem fun j _ ↦ zsmul_mem (C.vec_mem_sublattice j) (a j)

/-- The quotient abelian group `Γ_C = ℤ^n / Λ_C` of a lattice cone `C`. -/
abbrev QuotientGroup (C : LatticeCone n m) : Type := (Fin n → ℤ) ⧸ C.sublattice

/-- The `i`-th rational dual basis vector `v_i^* ∈ ℚ^n` (the `i`-th row of `M_C⁻¹`). -/
@[expose] noncomputable def dualBasisRat (C : LatticeCone n n) (i : Fin n) : Fin n → ℚ :=
  fun r ↦ C.ratMatrix⁻¹ i r

theorem dualBasisRat_def (C : LatticeCone n n) (i : Fin n) :
    C.dualBasisRat i = fun r ↦ C.ratMatrix⁻¹ i r := rfl

@[simp, grind =] theorem dualBasisRat_apply (C : LatticeCone n n) (i r : Fin n) :
    C.dualBasisRat i r = C.ratMatrix⁻¹ i r := rfl

/-- Kronecker delta duality `⟨v_i^*, v_j⟩ = δ_{ij}` for a nondegenerate cone `C`. -/
theorem sum_dualBasisRat_mul_vec {C : LatticeCone n n} (hC : C.IsNondegenerate) (i j : Fin n) :
    (∑ r : Fin n, C.dualBasisRat i r * (C.vec j r : ℚ)) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (Matrix.nonsing_inv_mul C.ratMatrix (isUnit_det_ratMatrix hC)) i) j

/-- Adjugate formula `(det M_C) v_i^* = adj(M_C)_{i, ·}` for a nondegenerate cone `C`. -/
theorem det_mul_dualBasisRat {C : LatticeCone n n} (hC : C.IsNondegenerate) (i r : Fin n) :
    (C.det : ℚ) * C.dualBasisRat i r = (C.generatorMatrix.adjugate i r : ℚ) := by
  have hdet : (C.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hC
  rw [dualBasisRat_apply, Matrix.inv_def, Matrix.smul_apply, det_ratMatrix, Ring.inverse_eq_inv',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  have hmap : C.ratMatrix.adjugate = C.generatorMatrix.adjugate.map (Int.castRingHom ℚ) := by
    simpa [ratMatrix] using (RingHom.map_adjugate (Int.castRingHom ℚ) C.generatorMatrix).symm
  rw [hmap]; rfl

/-- The `i`-th rational dual coordinate `⟨v_i^*, m⟩ = ∑_r v_{i,r}^* m_r ∈ ℚ` of `m ∈ ℤ^n`. -/
@[expose] noncomputable def dualCoordRat (C : LatticeCone n n) (m : Fin n → ℤ) (i : Fin n) : ℚ :=
  ∑ r : Fin n, C.dualBasisRat i r * (m r : ℚ)

theorem dualCoordRat_def (C : LatticeCone n n) (m : Fin n → ℤ) (i : Fin n) :
    C.dualCoordRat m i = ∑ r : Fin n, C.dualBasisRat i r * (m r : ℚ) := rfl

@[simp] theorem dualCoordRat_zero (C : LatticeCone n n) (i : Fin n) : C.dualCoordRat 0 i = 0 := by
  simp [dualCoordRat]

theorem dualCoordRat_add (C : LatticeCone n n) (m₁ m₂ : Fin n → ℤ) (i : Fin n) :
    C.dualCoordRat (m₁ + m₂) i = C.dualCoordRat m₁ i + C.dualCoordRat m₂ i := by
  simp [dualCoordRat, mul_add, Finset.sum_add_distrib]

theorem dualCoordRat_sub (C : LatticeCone n n) (m₁ m₂ : Fin n → ℤ) (i : Fin n) :
    C.dualCoordRat (m₁ - m₂) i = C.dualCoordRat m₁ i - C.dualCoordRat m₂ i := by
  simp [dualCoordRat, mul_sub, Finset.sum_sub_distrib]

/-- Expansion of `m ∈ ℤ^n` in the rational ray basis of a nondegenerate cone `C`. -/
theorem sum_dualCoordRat_smul_vec {C : LatticeCone n n} (hC : C.IsNondegenerate) (m : Fin n → ℤ)
    (r : Fin n) : (∑ j : Fin n, C.dualCoordRat m j * (C.vec j r : ℚ)) = (m r : ℚ) := by
  have hmul : C.ratMatrix.mulVec (C.ratMatrix⁻¹.mulVec (fun k ↦ (m k : ℚ))) =
      fun k ↦ (m k : ℚ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_ratMatrix hC), Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, dualCoordRat, mul_comm] using congrFun hmul r

/-- Evaluating `dualCoordRat` on `M_C a` recovers `a i` for a nondegenerate cone `C`. -/
theorem dualCoordRat_mulVec {C : LatticeCone n n} (hC : C.IsNondegenerate) (a : Fin n → ℤ)
    (i : Fin n) : C.dualCoordRat (C.generatorMatrix.mulVec a) i = (a i : ℚ) := by
  have hvec : (fun r ↦ ((C.generatorMatrix.mulVec a) r : ℚ)) =
      C.ratMatrix.mulVec (fun j ↦ (a j : ℚ)) := funext fun r ↦ by simp [Matrix.mulVec, dotProduct]
  change C.ratMatrix⁻¹.mulVec (fun r ↦ ((C.generatorMatrix.mulVec a) r : ℚ)) i = (a i : ℚ)
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_ratMatrix hC),
    Matrix.one_mulVec]

/-- Membership in `C.sublattice` is equivalent to integrality of all rational dual coordinates. -/
theorem mem_sublattice_iff_forall_dualCoordRat_int {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (m : Fin n → ℤ) :
    m ∈ C.sublattice ↔ ∀ i : Fin n, ∃ z : ℤ, C.dualCoordRat m i = (z : ℚ) := by
  rw [mem_sublattice_iff]
  refine ⟨fun ⟨a, ha⟩ i ↦ ⟨a i, ha ▸ dualCoordRat_mulVec hC a i⟩, fun h ↦ ?_⟩
  choose a ha using h
  refine ⟨a, funext fun r ↦ Int.cast_injective (α := ℚ) ?_⟩
  have hsum := sum_dualCoordRat_smul_vec hC m r
  simp_rw [ha] at hsum; simpa [Matrix.mulVec, dotProduct, mul_comm] using hsum

/-- The `i`-th cone character on `ℤ^n`, defined by `χ_i^C(m) = exp(2πi ⟨v_i^*, m⟩)`. -/
@[expose] noncomputable def coneCharVec (C : LatticeCone n n) (m : Fin n → ℤ) (i : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (C.dualCoordRat m i : ℂ))

theorem coneCharVec_def (C : LatticeCone n n) (m : Fin n → ℤ) (i : Fin n) :
    C.coneCharVec m i = Complex.exp (2 * Real.pi * Complex.I * (C.dualCoordRat m i : ℂ)) := rfl

@[simp] theorem coneCharVec_zero (C : LatticeCone n n) (i : Fin n) : C.coneCharVec 0 i = 1 := by
  simp [coneCharVec]

theorem coneCharVec_add (C : LatticeCone n n) (m₁ m₂ : Fin n → ℤ) (i : Fin n) :
    C.coneCharVec (m₁ + m₂) i = C.coneCharVec m₁ i * C.coneCharVec m₂ i := by
  simp only [coneCharVec, dualCoordRat_add, Rat.cast_add, mul_add, Complex.exp_add]

theorem coneCharVec_eq_one_of_mem_sublattice {C : LatticeCone n n} (hC : C.IsNondegenerate)
    {m : Fin n → ℤ} (hm : m ∈ C.sublattice) (i : Fin n) : C.coneCharVec m i = 1 := by
  obtain ⟨z, hz⟩ := (mem_sublattice_iff_forall_dualCoordRat_int hC m).1 hm i
  rw [coneCharVec_def, hz, Rat.cast_intCast]
  simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I z

/-- The descended cone character `χ_i^C : Γ_C → ℂ` on `QuotientGroup C`. -/
@[expose] noncomputable def coneCharQuot {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (γ : C.QuotientGroup) (i : Fin n) : ℂ :=
  Quotient.liftOn' γ (fun m ↦ C.coneCharVec m i) fun m₁ m₂ h ↦ by
    have h1 := coneCharVec_eq_one_of_mem_sublattice hC (QuotientAddGroup.leftRel_apply.1 h) i
    have hm2 : m₂ = m₁ + (-m₁ + m₂) := by abel
    conv_rhs => rw [hm2, coneCharVec_add, h1, mul_one]

@[simp, grind =] theorem coneCharQuot_mk {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (m : Fin n → ℤ) (i : Fin n) : C.coneCharQuot hC (QuotientAddGroup.mk m) i = C.coneCharVec m i :=
  rfl

theorem coneCharQuot_add {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (γ₁ γ₂ : C.QuotientGroup) (i : Fin n) :
    C.coneCharQuot hC (γ₁ + γ₂) i = C.coneCharQuot hC γ₁ i * C.coneCharQuot hC γ₂ i := by
  induction γ₁ using QuotientAddGroup.induction_on with
  | H m₁ =>
    induction γ₂ using QuotientAddGroup.induction_on with
    | H m₂ => exact coneCharVec_add C m₁ m₂ i

/-- The fundamental lattice parallelepiped `P_C ∩ ℤ^n = {m ∈ ℤ^n | ∀ i, 0 ≤ ⟨v_i^*, m⟩ < 1}`. -/
@[expose] def fundamentalParallelepiped (C : LatticeCone n n) : Set (Fin n → ℤ) :=
  {m | ∀ i : Fin n, 0 ≤ C.dualCoordRat m i ∧ C.dualCoordRat m i < 1}

@[simp, grind =] theorem mem_fundamentalParallelepiped_iff (C : LatticeCone n n) (m : Fin n → ℤ) :
    m ∈ C.fundamentalParallelepiped ↔
      ∀ i : Fin n, 0 ≤ C.dualCoordRat m i ∧ C.dualCoordRat m i < 1 := Iff.rfl

theorem zero_mem_fundamentalParallelepiped (C : LatticeCone n n) :
    (0 : Fin n → ℤ) ∈ C.fundamentalParallelepiped := fun _ ↦ by simp

/-- The canonical representative of `m ∈ ℤ^n` inside `P_C ∩ ℤ^n`. -/
@[expose] noncomputable def parallelepipedRep (C : LatticeCone n n) (m : Fin n → ℤ) : Fin n → ℤ :=
  m - C.generatorMatrix.mulVec (fun i ↦ ⌊C.dualCoordRat m i⌋)

theorem parallelepipedRep_def (C : LatticeCone n n) (m : Fin n → ℤ) :
    C.parallelepipedRep m = m - C.generatorMatrix.mulVec (fun i ↦ ⌊C.dualCoordRat m i⌋) := rfl

theorem finite_fundamentalParallelepiped {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    C.fundamentalParallelepiped.Finite := by
  let B : Fin n → ℤ := fun r ↦ ∑ j : Fin n, |C.vec j r|
  refine (Set.Finite.pi fun r ↦ Set.finite_Icc (-B r) (B r)).subset fun m hm r _ ↦ ?_
  have habs : |(m r : ℚ)| ≤ ∑ j : Fin n, |(C.vec j r : ℚ)| := by
    rw [← sum_dualCoordRat_smul_vec hC m r]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hm j).1]; exact mul_le_of_le_one_left (abs_nonneg _) (hm j).2.le
  exact abs_le.1 (by exact_mod_cast habs : |m r| ≤ B r)

/-- The `Finset` of lattice points in the fundamental parallelepiped `P_C ∩ ℤ^n`. -/
noncomputable def fundamentalParallelepipedFinset {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    Finset (Fin n → ℤ) := (finite_fundamentalParallelepiped hC).toFinset

@[simp, grind =] theorem mem_fundamentalParallelepipedFinset_iff {C : LatticeCone n n}
    (hC : C.IsNondegenerate) (m : Fin n → ℤ) :
    m ∈ C.fundamentalParallelepipedFinset hC ↔ m ∈ C.fundamentalParallelepiped :=
  Set.Finite.mem_toFinset _

/-- Explicit bijection between `P_C ∩ ℤ^n` and the finite quotient group `Γ_C = ℤ^n / Λ_C`. -/
@[expose] noncomputable def parallelepipedEquivQuotient
    {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    C.fundamentalParallelepipedFinset hC ≃ C.QuotientGroup where
  toFun x := QuotientAddGroup.mk x.val
  invFun γ :=
    ⟨Quotient.liftOn' γ C.parallelepipedRep fun m₁ m₂ h ↦ by
        obtain ⟨a, ha⟩ := (mem_sublattice_iff C _).1 (QuotientAddGroup.leftRel_apply.1 h)
        have hm2 : m₂ = m₁ + C.generatorMatrix.mulVec a := by rw [ha]; abel
        have hfl : (fun i ↦ ⌊C.dualCoordRat (m₁ + C.generatorMatrix.mulVec a) i⌋) =
            (fun i ↦ ⌊C.dualCoordRat m₁ i⌋) + a := funext fun i ↦ by
          rw [dualCoordRat_add, dualCoordRat_mulVec hC, Int.floor_add_intCast, Pi.add_apply]
        rw [hm2, parallelepipedRep_def, parallelepipedRep_def, hfl, Matrix.mulVec_add]; abel,
      (mem_fundamentalParallelepipedFinset_iff hC _).2 <| by
        induction γ using QuotientAddGroup.induction_on with
        | H m =>
          intro i
          change 0 ≤ C.dualCoordRat (C.parallelepipedRep m) i ∧
            C.dualCoordRat (C.parallelepipedRep m) i < 1
          rw [parallelepipedRep_def, dualCoordRat_sub, dualCoordRat_mulVec hC]
          exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  left_inv x := by
    ext1; change C.parallelepipedRep x.val = x.val
    have hfl : (fun i ↦ ⌊C.dualCoordRat x.val i⌋) = 0 := funext fun i ↦
      Int.floor_eq_zero_iff.2 ((mem_fundamentalParallelepipedFinset_iff hC _).1 x.property i)
    rw [parallelepipedRep_def, hfl, Matrix.mulVec_zero, sub_zero]
  right_inv γ := by
    induction γ using QuotientAddGroup.induction_on with
    | H m =>
      change QuotientAddGroup.mk (C.parallelepipedRep m) = QuotientAddGroup.mk m
      rw [QuotientAddGroup.eq]
      have hsub : -C.parallelepipedRep m + m =
          C.generatorMatrix.mulVec (fun i ↦ ⌊C.dualCoordRat m i⌋) := by
        rw [parallelepipedRep_def]; abel
      rw [hsub]; exact (mem_sublattice_iff C _).2 ⟨_, rfl⟩

@[simp] theorem parallelepipedEquivQuotient_apply {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (x : C.fundamentalParallelepipedFinset hC) :
    C.parallelepipedEquivQuotient hC x = QuotientAddGroup.mk x.val := rfl

@[simp] theorem parallelepipedEquivQuotient_symm_mk {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (m : Fin n → ℤ) :
    ((C.parallelepipedEquivQuotient hC).symm (QuotientAddGroup.mk m) : Fin n → ℤ) =
      C.parallelepipedRep m := rfl

theorem finite_quotientGroup {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    Finite C.QuotientGroup := Finite.of_equiv _ (C.parallelepipedEquivQuotient hC)

private noncomputable def sublatticeBasis {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    Module.Basis (Fin n) ℤ C.sublattice :=
  Module.Basis.mk (v := fun j ↦ ⟨C.vec j, C.vec_mem_sublattice j⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro a ha j
      have hvec : C.generatorMatrix.mulVec a = 0 := funext fun r ↦ by
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
          congrFun (congrArg Subtype.val ha) r
      have hq := dualCoordRat_mulVec hC a j
      rw [hvec, dualCoordRat_zero] at hq; exact Int.cast_injective hq.symm)
    (by
      rintro ⟨v, hv⟩ -; obtain ⟨a, rfl⟩ := (mem_sublattice_iff C v).1 hv
      have hsum : (⟨C.generatorMatrix.mulVec a, hv⟩ : C.sublattice) =
          ∑ j : Fin n, a j • (⟨C.vec j, C.vec_mem_sublattice j⟩ : C.sublattice) := by
        ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum]; exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- The cardinality of `Γ_C = ℤ^n / Λ_C` equals `|det M_C|` for a nondegenerate cone `C`. -/
theorem card_quotientGroup {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    Nat.card C.QuotientGroup = C.det.natAbs := by
  have hidx := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) C.sublattice
    (sublatticeBasis hC)
  have hdet : (Pi.basisFun ℤ (Fin n)).det (fun j ↦ (sublatticeBasis hC j : Fin n → ℤ)) = C.det := by
    rw [Module.Basis.det_apply, det_def]
    congr 1; ext i j; simp [Module.Basis.toMatrix_apply, sublatticeBasis]
  rw [hdet] at hidx; exact hidx

/-- The cardinality of `fundamentalParallelepipedFinset C` equals `|det M_C|`. -/
theorem card_fundamentalParallelepipedFinset {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    (C.fundamentalParallelepipedFinset hC).card = C.det.natAbs := by
  have hcard : Nat.card (C.fundamentalParallelepipedFinset hC) = Nat.card C.QuotientGroup :=
    Nat.card_congr (C.parallelepipedEquivQuotient hC)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_quotientGroup hC] at hcard; exact hcard

/-- Character orthogonality over `Γ_C`: `∑_{γ ∈ Γ_C} ∏_j χ_j^C(γ)^{a_j}` equals `|Γ_C|` if
`∑_j a_j v_j^* ∈ ℤ^n` and `0` otherwise. -/
theorem sum_prod_coneCharQuot_pow {C : LatticeCone n n} (hC : C.IsNondegenerate)
    [Fintype C.QuotientGroup] (a : Fin n → ℤ)
    [Decidable (∀ r : Fin n, ∃ z : ℤ, (∑ j : Fin n, (a j : ℚ) * C.dualBasisRat j r) = (z : ℚ))] :
    (∑ γ : C.QuotientGroup, ∏ j : Fin n, (C.coneCharQuot hC γ j) ^ (a j)) =
      if ∀ r : Fin n, ∃ z : ℤ, (∑ j : Fin n, (a j : ℚ) * C.dualBasisRat j r) = (z : ℚ) then
        (Fintype.card C.QuotientGroup : ℂ)
      else 0 := by
  let ψ : C.QuotientGroup → ℂ := fun γ ↦ ∏ j : Fin n, (C.coneCharQuot hC γ j) ^ (a j)
  have hψ_add (γ₁ γ₂ : C.QuotientGroup) : ψ (γ₁ + γ₂) = ψ γ₁ * ψ γ₂ := by
    simp only [ψ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [coneCharQuot_add, mul_zpow]
  have hψ_mk (m : Fin n → ℤ) :
      ψ (QuotientAddGroup.mk m) = Complex.exp (2 * Real.pi * Complex.I *
        (∑ r : Fin n, (m r : ℂ) * ∑ j : Fin n, (a j : ℂ) * (C.dualBasisRat j r : ℂ))) := by
    simp only [ψ, coneCharQuot_mk, coneCharVec_def]
    have hpow (j : Fin n) :
        Complex.exp (2 * Real.pi * Complex.I * (C.dualCoordRat m j : ℂ)) ^ (a j) =
          Complex.exp (2 * Real.pi * Complex.I * ((a j : ℂ) * (C.dualCoordRat m j : ℂ))) := by
      rw [← Complex.exp_intCast_mul]; ring_nf
    simp_rw [hpow, ← Complex.exp_sum]; congr 1; rw [← Finset.mul_sum]; congr 1
    simp_rw [dualCoordRat_def, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htriv : (∀ γ : C.QuotientGroup, ψ γ = 1) ↔
      ∀ r : Fin n, ∃ z : ℤ, (∑ j : Fin n, (a j : ℚ) * C.dualBasisRat j r) = (z : ℚ) := by
    refine ⟨fun h r ↦ ?_, fun h γ ↦ ?_⟩
    · have hr := h (QuotientAddGroup.mk (Pi.single r (1 : ℤ)))
      rw [hψ_mk, Finset.sum_eq_single r (fun k _ hkr ↦ by simp [Pi.single_eq_of_ne hkr])
        (fun hr' ↦ absurd (Finset.mem_univ r) hr')] at hr
      simp only [Pi.single_eq_same, Int.cast_one, one_mul, Complex.exp_eq_one_iff] at hr
      obtain ⟨z, hz⟩ := hr
      refine ⟨z, Rat.cast_injective (α := ℂ) ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcz : (∑ j : Fin n, (a j : ℂ) * (C.dualBasisRat j r : ℂ)) = (z : ℂ) :=
        mul_left_cancel₀ hpi (by simpa [mul_comm, mul_assoc, mul_left_comm] using hz)
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcz
    · induction γ using QuotientAddGroup.induction_on with
      | H m =>
        choose z hz using h; rw [hψ_mk]
        have hsum :
            (∑ r : Fin n, (m r : ℂ) * ∑ j : Fin n, (a j : ℂ) * (C.dualBasisRat j r : ℂ)) =
              ((∑ r : Fin n, m r * z r : ℤ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hzr := congrArg (Rat.cast : ℚ → ℂ) (hz r)
          simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hzr; rw [hzr]
        rw [hsum]
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          Complex.exp_int_mul_two_pi_mul_I (∑ r : Fin n, m r * z r)
  split_ifs with hint
  · simp [ψ, htriv.2 hint]
  · obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : C.QuotientGroup, ψ γ₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hint (htriv.1 hall)
    have hshift : ψ γ₀ * (∑ γ : C.QuotientGroup, ψ γ) = ∑ γ : C.QuotientGroup, ψ γ := by
      rw [Finset.mul_sum]; simp_rw [← hψ_add]; exact Equiv.sum_comp (Equiv.addLeft γ₀) ψ
    exact (mul_eq_zero.1 (by linear_combination hshift : (ψ γ₀ - 1) * _ = 0)).resolve_left
      (sub_ne_zero.2 hγ₀)

/-- Six equivalent characterizations of nonsingularity for a nondegenerate `n`-cone `C`. -/
theorem isNonsingular_tfae {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    List.TFAE
      [C.IsNonsingular, IsUnit C.det, C.sublattice = ⊤, Nat.card C.QuotientGroup = 1,
       C.fundamentalParallelepiped = {0},
       ∀ i r : Fin n, ∃ z : ℤ, C.dualBasisRat i r = (z : ℚ)] := by
  tfae_have 1 ↔ 2 := by
    rw [isNonsingular_iff, Int.isUnit_iff, abs_eq (by positivity : (0 : ℤ) ≤ 1)]
  tfae_have 1 ↔ 4 := by
    rw [isNonsingular_iff, card_quotientGroup hC, ← Int.natCast_natAbs]
    constructor <;> intro h <;> omega
  tfae_have 3 ↔ 4 := by
    rw [Nat.card_eq_one_iff_unique, AddSubgroup.eq_top_iff']
    refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨0⟩⟩,
      fun ⟨hsub, _⟩ m ↦ (QuotientAddGroup.eq_zero_iff m).1 (hsub.elim _ _)⟩
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      induction y using QuotientAddGroup.induction_on with
      | H v => rw [QuotientAddGroup.eq]; exact h _
  tfae_have 4 ↔ 5 := by
    rw [← Nat.card_congr (C.parallelepipedEquivQuotient hC), Nat.card_eq_one_iff_unique]
    refine ⟨fun ⟨hsub, _⟩ ↦ Set.ext fun m ↦ ?_, fun h ↦ ⟨⟨fun x y ↦ ?_⟩,
      ⟨⟨0, (mem_fundamentalParallelepipedFinset_iff hC 0).2
        (zero_mem_fundamentalParallelepiped C)⟩⟩⟩⟩
    · simp only [Set.mem_singleton_iff]
      exact ⟨fun hm ↦ congrArg Subtype.val
        (hsub.elim ⟨m, (mem_fundamentalParallelepipedFinset_iff hC m).2 hm⟩
          ⟨0, (mem_fundamentalParallelepipedFinset_iff hC 0).2
            (zero_mem_fundamentalParallelepiped C)⟩),
        fun hm ↦ hm ▸ zero_mem_fundamentalParallelepiped C⟩
    · ext1
      have hx : x.val = 0 := by
        simpa [h] using (mem_fundamentalParallelepipedFinset_iff hC _).1 x.property
      have hy : y.val = 0 := by
        simpa [h] using (mem_fundamentalParallelepipedFinset_iff hC _).1 y.property
      exact hx.trans hy.symm
  tfae_have 3 ↔ 6 := by
    rw [AddSubgroup.eq_top_iff']
    refine ⟨fun h i r ↦ ?_, fun h m ↦ ?_⟩
    · obtain ⟨z, hz⟩ :=
        (mem_sublattice_iff_forall_dualCoordRat_int hC (Pi.single r 1)).1 (h _) i
      rw [dualCoordRat_def, Finset.sum_eq_single r (fun b _ hbr ↦ by simp [Pi.single_eq_of_ne hbr])
        (fun hr' ↦ absurd (Finset.mem_univ r) hr')] at hz
      exact ⟨z, by simpa using hz⟩
    · rw [mem_sublattice_iff_forall_dualCoordRat_int hC]; intro i; choose z hz using h
      exact ⟨∑ r : Fin n, z i r * m r, by simp_rw [dualCoordRat_def, hz]; simp⟩
  tfae_finish

/-! ### 4. `GL_n(ℤ)` action -/

/-- Left action of `g ∈ GL_n(ℤ)` on an ordered `m`-simplicial lattice cone `C` by `v_j ↦ g v_j`. -/
@[expose] def smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n m) :
    LatticeCone n m where
  vec j := g.val.mulVec (C.vec j)
  primitive j := isPrimitive_mulVec_of_isUnit_det g.det.isUnit (C.primitive j)

@[simp, grind =] theorem smulGL_vec (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n m)
    (j : Fin m) : (C.smulGL g).vec j = g.val.mulVec (C.vec j) := rfl

@[simp] theorem smulGL_one (C : LatticeCone n m) : C.smulGL 1 = C := by ext j r; simp

theorem smulGL_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n m) :
    C.smulGL (g₁ * g₂) = (C.smulGL g₂).smulGL g₁ := by ext j r; simp [Matrix.mulVec_mulVec]

theorem generatorMatrix_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n m) :
    (C.smulGL g).generatorMatrix = g.val * C.generatorMatrix := by
  ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

@[simp] theorem det_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n n) :
    (C.smulGL g).det = (g.det : ℤ) * C.det := by
  rw [det_def, generatorMatrix_smulGL, Matrix.det_mul, det_def]; rfl

theorem isNondegenerate_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n n) :
    (C.smulGL g).IsNondegenerate ↔ C.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, det_smulGL, mul_ne_zero_iff]
  exact and_iff_right g.det.ne_zero

theorem isNonsingular_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n n) :
    (C.smulGL g).IsNonsingular ↔ C.IsNonsingular := by
  rw [isNonsingular_iff, isNonsingular_iff, det_smulGL, abs_mul]
  rcases Int.isUnit_iff.1 g.det.isUnit with h | h <;> simp [h]

theorem isSalientCone_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n m) :
    (C.smulGL g).IsSalientCone ↔ C.IsSalientCone := by
  have himp (h : Matrix.GeneralLinearGroup (Fin n) ℤ) (D : LatticeCone n m)
      (hD : D.IsSalientCone) : (D.smulGL h).IsSalientCone := by
    intro a ha hsum; apply hD a ha
    let hQ : Matrix (Fin n) (Fin n) ℚ := h.val.map (Int.castRingHom ℚ)
    let hQinv : Matrix (Fin n) (Fin n) ℚ := (h⁻¹).val.map (Int.castRingHom ℚ)
    have hmul : hQinv * hQ = 1 := by
      have h1 : (h⁻¹).val * h.val = 1 := by exact_mod_cast Units.inv_mul h
      ext r c; simpa [hQ, hQinv, Matrix.mul_apply, Matrix.one_apply] using
        congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun h1 r) c)
    have hsum' : hQ.mulVec (∑ i : Fin m, a i • (fun r ↦ (D.vec i r : ℚ))) = 0 := funext fun r ↦ by
      have hr : (∑ i : Fin m, a i * ∑ x : Fin n, (h.val r x : ℚ) * (D.vec i x : ℚ)) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smulGL_vec, Matrix.mulVec,
          dotProduct] using congrFun hsum r
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hQ, Matrix.map_apply, Int.coe_castRingHom]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hr
    simpa [Matrix.mulVec_mulVec, hmul] using congrArg hQinv.mulVec hsum'
  refine ⟨fun h ↦ ?_, himp g C⟩
  have hback := himp g⁻¹ (C.smulGL g) h
  rwa [← smulGL_mul, inv_mul_cancel, smulGL_one] at hback

theorem deleteRay_smulGL (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (C : LatticeCone n (m + 1))
    (k : Fin (m + 1)) : (C.smulGL g).deleteRay k = (C.deleteRay k).smulGL g := rfl

end LatticeCone

end LatticeConeBasic

/-! ### 5. Free abelian cone chain complex -/

section ConeChainComplex

/-- The free abelian group `C_m(ℤ^n) = LatticeCone n m →₀ ℤ` of `m`-simplicial lattice cone
chains in `ℤ^n`. -/
abbrev ConeChain (n m : ℕ) : Type := LatticeCone n m →₀ ℤ

/-- The alternating boundary operator `∂ : ConeChain n (m + 1) →+ ConeChain n m` sending a
basis cone `C` to `∑_{k=0}^m (-1)^k C.deleteRay k`. -/
noncomputable def coneBoundary {n m : ℕ} : ConeChain n (m + 1) →+ ConeChain n m :=
  Finsupp.liftAddHom fun C ↦
    zmultiplesHom (ConeChain n m)
      (∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • Finsupp.single (C.deleteRay k) (1 : ℤ))

@[simp] theorem coneBoundary_single_one {n m : ℕ} (C : LatticeCone n (m + 1)) :
    coneBoundary (Finsupp.single C (1 : ℤ)) =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • Finsupp.single (C.deleteRay k) (1 : ℤ) := by
  simp [coneBoundary]

theorem coneBoundary_single {n m : ℕ} (C : LatticeCone n (m + 1)) (a : ℤ) :
    coneBoundary (Finsupp.single C a) =
      a • ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • Finsupp.single (C.deleteRay k) (1 : ℤ) := by
  simp [coneBoundary]

private theorem deleteRay_deleteRay_succAbove {n m : ℕ} (C : LatticeCone n (m + 2))
    (k : Fin (m + 2)) (j : Fin (m + 1)) (hjk : (j : ℕ) < (k : ℕ)) :
    (C.deleteRay k).deleteRay j =
      (C.deleteRay j.castSucc).deleteRay (k.pred (fun hk0 ↦ by
        have : (k : ℕ) = 0 := congrArg Fin.val hk0; omega)) := by
  ext i r; simp only [LatticeCone.deleteRay_vec]; congr 1; ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.val_pred, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The cone boundary operator satisfies `∂ ∘ ∂ = 0`. -/
theorem coneBoundary_comp_coneBoundary {n m : ℕ} :
    (coneBoundary (n := n) (m := m)).comp (coneBoundary (n := n) (m := m + 1)) = 0 := by
  ext C D
  change (coneBoundary (coneBoundary (Finsupp.single C (1 : ℤ)))) D = 0
  rw [coneBoundary_single_one, map_sum]
  simp_rw [map_zsmul, coneBoundary_single_one, Finset.smul_sum, smul_smul]
  suffices hsum : (∑ k : Fin (m + 2), ∑ j : Fin (m + 1),
      ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.single ((C.deleteRay k).deleteRay j) (1 : ℤ)) = 0 by rw [hsum]; rfl
  let term : Fin (m + 2) × Fin (m + 1) → ConeChain n m := fun p ↦
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single ((C.deleteRay p.1).deleteRay p.2) (1 : ℤ)
  rw [← Fintype.sum_prod_type']; change ∑ p : Fin (m + 2) × Fin (m + 1), term p = 0
  let S₁ := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 1) ↦ (p.2 : ℕ) < (p.1 : ℕ)
  let S₂ := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 1) ↦ ¬ (p.2 : ℕ) < (p.1 : ℕ)
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (m + 2) × Fin (m + 1) ↦ (p.2 : ℕ) < (p.1 : ℕ)) term).symm]
  change (∑ p ∈ S₁, term p) + ∑ p ∈ S₂, term p = 0
  have hbij : ∑ p ∈ S₁, term p = -(∑ p ∈ S₂, term p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp ↦ (p.2.castSucc, p.1.pred fun h0 ↦ by
        have hlt := (Finset.mem_filter.1 hp).2
        have : (p.1 : ℕ) = 0 := congrArg Fin.val h0; omega))
      (fun p hp ↦ by have hlt := (Finset.mem_filter.1 hp).2; simp [S₂]; omega)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hlt1 := (Finset.mem_filter.1 hp₁).2; have hlt2 := (Finset.mem_filter.1 hp₂).2
        have hv := congrArg (fun x : Fin (m + 2) × Fin (m + 1) ↦ x.2.val) heq
        simp only [Fin.val_pred] at hv
        exact Prod.ext (Fin.ext (by omega))
          (Fin.ext (congrArg (fun x : Fin (m + 2) × Fin (m + 1) ↦ x.1.val) heq)))
      (fun q hq ↦ by
        have hge : (q.1 : ℕ) ≤ (q.2 : ℕ) := by have := (Finset.mem_filter.1 hq).2; omega
        refine ⟨(q.2.succ, q.1.castPred fun hq1 ↦ by
          have hq2 := q.2.isLt; have hv : (q.1 : ℕ) = m + 1 := congrArg Fin.val hq1; omega),
          by simp [S₁]; omega, by ext <;> simp⟩)
      (fun p hp ↦ by
        have hlt := (Finset.mem_filter.1 hp).2; dsimp only [term]
        rw [deleteRay_deleteRay_succAbove C p.1 p.2 hlt, ← neg_smul]; congr 1
        have hpow : (p.1 : ℕ) = ((p.1 : ℕ) - 1) + 1 := by omega
        rw [Fin.val_castSucc, Fin.val_pred]; conv_lhs => rw [hpow, pow_succ]
        ring)
  rw [hbij, neg_add_cancel]

end ConeChainComplex

/-! ### 6. Dedekind cone `C(q; p₁, …, p_d)` and its dual `Č(q; p₁, …, p_d)` -/

section DedekindCone

variable {d : ℕ} (q : ℕ) (p : Fin d → ℤ)

/-- The `j`-th ray of `C(q; p₁, …, p_d)` in `ℤ^{d+1}`: `e_j` (`j < d`) and `(p₁, …, p_d, q)`. -/
def dedekindRay (j : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  Fin.lastCases (Fin.snoc p (q : ℤ)) (fun i ↦ Pi.single i.castSucc 1) j

@[simp, grind =] theorem dedekindRay_castSucc (i : Fin d) :
    dedekindRay q p i.castSucc = Pi.single i.castSucc 1 := by simp [dedekindRay]

@[simp, grind =] theorem dedekindRay_last : dedekindRay q p (Fin.last d) = Fin.snoc p (q : ℤ) := by
  simp [dedekindRay]

/-- The `j`-th ray of `Č(q; p₁, …, p_d)` in `ℤ^{d+1}`: `q e_i - p_i e_{d+1}` and `e_{d+1}`. -/
def dedekindDualRay (j : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  Fin.lastCases (Pi.single (Fin.last d) 1) (fun i ↦ Fin.snoc (Pi.single i (q : ℤ)) (-p i)) j

@[simp, grind =] theorem dedekindDualRay_castSucc (i : Fin d) :
    dedekindDualRay q p i.castSucc = Fin.snoc (Pi.single i (q : ℤ)) (-p i) := by
  simp [dedekindDualRay]

@[simp, grind =] theorem dedekindDualRay_last :
    dedekindDualRay q p (Fin.last d) = Pi.single (Fin.last d) 1 := by simp [dedekindDualRay]

/-- Pairing identity `∑_r u_{i,r} v_{j,r} = q δ_{ij}` between `Č(q; p)` and `C(q; p)`. -/
theorem sum_dedekindDualRay_mul_dedekindRay (i j : Fin (d + 1)) :
    (∑ r : Fin (d + 1), dedekindDualRay q p i r * dedekindRay q p j r) =
      if i = j then (q : ℤ) else 0 := by
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simp [Pi.single_apply])
      (fun j' ↦ by simp [Pi.single_apply, (Fin.castSucc_ne_last j').symm]) j
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [dedekindDualRay_castSucc, dedekindRay_last, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
      rw [Finset.sum_eq_single i' (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
        (fun h ↦ absurd (Finset.mem_univ i') h)]
      simp [mul_comm]
    · simp only [dedekindDualRay_castSucc, dedekindRay_castSucc, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_inj]
      rw [Finset.sum_eq_single j'
        (fun _ _ h ↦ by simp [Pi.single_eq_of_ne (fun e ↦ h (Fin.castSucc_injective _ e))])
        (fun h ↦ absurd (Finset.mem_univ j') h)]
      simp [Pi.single_apply, eq_comm]

theorem isPrimitive_dedekindRay (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) (j : Fin (d + 1)) : IsPrimitiveLatticeVector (dedekindRay q p j) := by
  refine Fin.lastCases ?_ (fun i ↦ by rw [dedekindRay_castSucc]; exact isPrimitive_stdBasis _) j
  rw [dedekindRay_last, isPrimitiveLatticeVector_iff]
  refine ⟨fun hz ↦ by have := congrFun hz (Fin.last d); simp at this; omega, fun k hk ↦ ?_⟩
  have hkq : (k : ℤ) ∣ (q : ℤ) := by simpa using hk (Fin.last d)
  cases d with
  | zero => rw [h0 rfl] at hkq; exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 hkq)
  | succ d' =>
    have hkp : (k : ℤ) ∣ p 0 := by simpa using hk (Fin.castSucc (0 : Fin (d' + 1)))
    rcases Int.isUnit_iff.1 ((hp 0).isUnit_of_dvd' hkp hkq) with h1 | h1 <;> omega

theorem isPrimitive_dedekindDualRay (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (j : Fin (d + 1)) : IsPrimitiveLatticeVector (dedekindDualRay q p j) := by
  refine Fin.lastCases (by rw [dedekindDualRay_last]; exact isPrimitive_stdBasis _) (fun i ↦ ?_) j
  rw [dedekindDualRay_castSucc, isPrimitiveLatticeVector_iff]
  refine ⟨fun hz ↦ by have := congrFun hz i.castSucc; simp at this; omega, fun k hk ↦ ?_⟩
  have hkq : (k : ℤ) ∣ (q : ℤ) := by simpa using hk i.castSucc
  have hkp : (k : ℤ) ∣ p i := dvd_neg.1 (by simpa using hk (Fin.last d))
  rcases Int.isUnit_iff.1 ((hp i).isUnit_of_dvd' hkp hkq) with h1 | h1 <;> omega

/-- The Dedekind cone `C(q; p₁, …, p_d)` in `ℤ^{d+1}`. -/
@[expose] def dedekindCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) : LatticeCone (d + 1) (d + 1) where
  vec := dedekindRay q p
  primitive := isPrimitive_dedekindRay q p hq hp h0

/-- The dual Dedekind cone `Č(q; p₁, …, p_d)` in `ℤ^{d+1}`. -/
@[expose] def dedekindDualCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    LatticeCone (d + 1) (d + 1) where
  vec := dedekindDualRay q p
  primitive := isPrimitive_dedekindDualRay q p hq hp

@[simp, grind =] theorem dedekindCone_vec (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) (j : Fin (d + 1)) :
    (dedekindCone q p hq hp h0).vec j = dedekindRay q p j := rfl

@[simp, grind =] theorem dedekindDualCone_vec (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (j : Fin (d + 1)) : (dedekindDualCone q p hq hp).vec j = dedekindDualRay q p j := rfl

@[simp] theorem det_dedekindCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) : (dedekindCone q p hq hp h0).det = (q : ℤ) := by
  rw [LatticeCone.det_def]
  have htri : (dedekindCone q p hq hp h0).generatorMatrix.IsUpperTriangular := by
    intro r c hrc; have hlt : c < r := hrc; revert hlt
    refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last r))) (fun c' h ↦ ?_) c
    simp only [LatticeCone.generatorMatrix_apply, dedekindCone_vec, dedekindRay_castSucc]
    simp [ne_of_gt h]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]; simp

@[simp] theorem det_dedekindDualCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    (dedekindDualCone q p hq hp).det = (q : ℤ) ^ d := by
  rw [LatticeCone.det_def]
  have htri : (dedekindDualCone q p hq hp).generatorMatrix.IsLowerTriangular := by
    intro r c hrc; have hlt : r < c := hrc; revert hlt
    refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last c))) (fun r' ↦ ?_) r
    refine Fin.lastCases (fun _ ↦ by simp) (fun c' h ↦ ?_) c
    simp only [LatticeCone.generatorMatrix_apply, dedekindDualCone_vec, dedekindDualRay_castSucc,
      Fin.snoc_castSucc]
    simp [ne_of_lt (Fin.castSucc_lt_castSucc_iff.1 h)]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_castSucc]; simp

theorem isNondegenerate_dedekindCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) : (dedekindCone q p hq hp h0).IsNondegenerate := by
  rw [LatticeCone.isNondegenerate_iff, det_dedekindCone]; exact Nat.cast_ne_zero.2 (by omega)

theorem isNondegenerate_dedekindDualCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    (dedekindDualCone q p hq hp).IsNondegenerate := by
  rw [LatticeCone.isNondegenerate_iff, det_dedekindDualCone]
  exact pow_ne_zero d (Nat.cast_ne_zero.2 (by omega))

theorem isSalientCone_dedekindCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) : (dedekindCone q p hq hp h0).IsSalientCone :=
  (isNondegenerate_dedekindCone q p hq hp h0).isSalientCone

theorem isSalientCone_dedekindDualCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    (dedekindDualCone q p hq hp).IsSalientCone :=
  (isNondegenerate_dedekindDualCone q p hq hp).isSalientCone

/-- Explicit rational dual basis of `C(q; p₁, …, p_d)`: `v_i^* = (1 / q) u_i`. -/
theorem dualBasisRat_dedekindCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) (i r : Fin (d + 1)) :
    (dedekindCone q p hq hp h0).dualBasisRat i r = (dedekindDualRay q p i r : ℚ) / (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hBC : (Matrix.of fun a b ↦ (dedekindDualRay q p a b : ℚ) / (q : ℚ)) *
      (dedekindCone q p hq hp h0).ratMatrix = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, LatticeCone.ratMatrix_apply, dedekindCone_vec,
      Matrix.one_apply]
    have hpair := congrArg (Int.cast : ℤ → ℚ) (sum_dedekindDualRay_mul_dedekindRay q p a b)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ), Int.cast_natCast,
      Int.cast_zero] at hpair
    rw [show (∑ j, (dedekindDualRay q p a j : ℚ) / (q : ℚ) * (dedekindRay q p b j : ℚ)) =
        (∑ j, (dedekindDualRay q p a j : ℚ) * (dedekindRay q p b j : ℚ)) / (q : ℚ) by
      rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hpair]
    by_cases hab : a = b <;> simp [hab, hq0]
  exact congrFun (congrFun (Matrix.inv_eq_left_inv hBC) i) r

/-- Explicit rational dual basis of `Č(q; p₁, …, p_d)`: `u_i^* = (1 / q) v_i`. -/
theorem dualBasisRat_dedekindDualCone (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (i r : Fin (d + 1)) :
    (dedekindDualCone q p hq hp).dualBasisRat i r = (dedekindRay q p i r : ℚ) / (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hBD : (Matrix.of fun a b ↦ (dedekindRay q p a b : ℚ) / (q : ℚ)) *
      (dedekindDualCone q p hq hp).ratMatrix = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, LatticeCone.ratMatrix_apply, dedekindDualCone_vec,
      Matrix.one_apply]
    have hpair := congrArg (Int.cast : ℤ → ℚ) (sum_dedekindDualRay_mul_dedekindRay q p b a)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ), Int.cast_natCast,
      Int.cast_zero] at hpair
    rw [show (∑ j, (dedekindRay q p a j : ℚ) / (q : ℚ) * (dedekindDualRay q p b j : ℚ)) =
        (∑ j, (dedekindDualRay q p b j : ℚ) * (dedekindRay q p a j : ℚ)) / (q : ℚ) by
      rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hpair]
    by_cases hab : a = b <;> simp [hab, eq_comm, hq0]
  exact congrFun (congrFun (Matrix.inv_eq_left_inv hBD) i) r

/-- Every proper boundary facet `C.deleteRay k` of `C(q; p₁, …, p_d)` extends to a unimodular
`ℤ`-basis. -/
theorem exists_unimodular_extension_deleteRay_dedekindCone (hq : 1 ≤ q)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1) (k : Fin (d + 1)) :
    ∃ D : LatticeCone (d + 1) (d + 1),
      D.deleteRay k = (dedekindCone q p hq hp h0).deleteRay k ∧ D.IsNonsingular := by
  let C := dedekindCone q p hq hp h0
  refine Fin.lastCases ⟨LatticeCone.standard (d + 1), by ext j r; simp,
    LatticeCone.isNonsingular_standard (d + 1)⟩ (fun i ↦ ?_) k
  obtain ⟨a, b, hab⟩ := hp i
  let w : Fin (d + 1) → ℤ := Fin.snoc (Pi.single i (-b)) a
  have hw_prim : TauCeti.IsPrimitive w :=
    TauCeti.isPrimitive_def.2
      ⟨-(q : ℤ) • LinearMap.proj i.castSucc + p i • LinearMap.proj (Fin.last d), by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, w,
          Fin.snoc_castSucc, Fin.snoc_last, Pi.single_eq_same]
        linear_combination hab⟩
  let D : LatticeCone (d + 1) (d + 1) :=
    { vec := Function.update C.vec i.castSucc w
      primitive := fun j ↦ by
        by_cases hj : j = i.castSucc
        · subst hj; simpa using hw_prim
        · simpa [Function.update_of_ne hj] using C.primitive j }
  refine ⟨D, by ext j r; simp [D, C, LatticeCone.deleteRay_vec], ?_⟩
  have hDmat : D.generatorMatrix = C.generatorMatrix.updateCol i.castSucc w := by
    ext r c; by_cases hc : c = i.castSucc <;> simp [D, hc]
  have hdetD : D.det = -1 := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hdetQ : (D.det : ℚ) = (-1 : ℚ) := by
      have hcr := congrArg (Int.cast : ℤ → ℚ) (Matrix.cramer_apply C.generatorMatrix w i.castSucc)
      rw [← hDmat, ← LatticeCone.det_def, Matrix.cramer_eq_adjugate_mulVec] at hcr; rw [← hcr]
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      have hadj (r : Fin (d + 1)) :
          (C.generatorMatrix.adjugate i.castSucc r : ℚ) =
            (dedekindDualRay q p i.castSucc r : ℚ) := by
        rw [← LatticeCone.det_mul_dualBasisRat (isNondegenerate_dedekindCone q p hq hp h0),
          det_dedekindCone, dualBasisRat_dedekindCone, Int.cast_natCast, mul_div_cancel₀ _ hq0]
      simp_rw [hadj, Fin.sum_univ_castSucc, dedekindDualRay_castSucc, w, Fin.snoc_castSucc,
        Fin.snoc_last]
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [Pi.single_eq_same, Int.cast_natCast, Int.cast_neg]
      have habQ : (a : ℚ) * (p i : ℚ) + (b : ℚ) * (q : ℚ) = 1 := by exact_mod_cast hab
      linarith
    exact Int.cast_injective hdetQ
  rw [LatticeCone.isNonsingular_iff, hdetD]; norm_num

/-- Explicit lattice point in `P_{C(q; p)} ∩ ℤ^{d+1}` indexed by `k : Fin q`. -/
def dedekindParallelepipedPoint (k : Fin q) : Fin (d + 1) → ℤ :=
  Fin.snoc (fun i : Fin d ↦ -((-p i * (k : ℤ)) / (q : ℤ))) (k : ℤ)

@[simp, grind =]
theorem dedekindParallelepipedPoint_castSucc (k : Fin q) (i : Fin d) :
    dedekindParallelepipedPoint q p k i.castSucc = -((-p i * (k : ℤ)) / (q : ℤ)) := by
  simp [dedekindParallelepipedPoint]

@[simp, grind =]
theorem dedekindParallelepipedPoint_last (k : Fin q) :
    dedekindParallelepipedPoint q p k (Fin.last d) = (k : ℤ) := by
  simp [dedekindParallelepipedPoint]

/-- Explicit lattice point in `P_{Č(q; p)} ∩ ℤ^{d+1}` indexed by `k : Fin d → Fin q`. -/
def dedekindDualParallelepipedPoint (k : Fin d → Fin q) : Fin (d + 1) → ℤ :=
  Fin.snoc (fun i : Fin d ↦ (k i : ℤ)) (-((∑ i : Fin d, p i * (k i : ℤ)) / (q : ℤ)))

@[simp, grind =]
theorem dedekindDualParallelepipedPoint_castSucc (k : Fin d → Fin q) (i : Fin d) :
    dedekindDualParallelepipedPoint q p k i.castSucc = (k i : ℤ) := by
  simp [dedekindDualParallelepipedPoint]

@[simp, grind =]
theorem dedekindDualParallelepipedPoint_last (k : Fin d → Fin q) :
    dedekindDualParallelepipedPoint q p k (Fin.last d) =
      -((∑ i : Fin d, p i * (k i : ℤ)) / (q : ℤ)) := by
  simp [dedekindDualParallelepipedPoint]

private theorem rat_div_mem_Ico_iff_eq_neg_ediv (hq : 1 ≤ q) (S x : ℤ) :
    (0 ≤ (((q : ℤ) * x + S : ℤ) : ℚ) / (q : ℚ) ∧
      (((q : ℤ) * x + S : ℤ) : ℚ) / (q : ℚ) < 1) ↔ x = -(S / (q : ℤ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hdiv := Int.mul_ediv_add_emod S (q : ℤ)
  have hrem0 : 0 ≤ S % (q : ℤ) := Int.emod_nonneg S (ne_of_gt hqZ)
  have hrem1 : S % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos S hqZ
  rw [div_nonneg_iff, div_lt_iff₀ hqQ, one_mul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases h1 with ⟨h1, _⟩ | h1
    · have hz1 : 0 ≤ (q : ℤ) * x + S := by exact_mod_cast h1
      have hz2 : (q : ℤ) * x + S < (q : ℤ) := by exact_mod_cast h2
      nlinarith
    · linarith
  · have hz1 : 0 ≤ (q : ℤ) * x + S := by rw [hx]; nlinarith
    have hz2 : (q : ℤ) * x + S < (q : ℤ) := by rw [hx]; nlinarith
    exact ⟨Or.inl ⟨by exact_mod_cast hz1, hqQ.le⟩, by exact_mod_cast hz2⟩

private theorem rat_div_mem_Ico_iff_int_Ico (hq : 1 ≤ q) (x : ℤ) :
    (0 ≤ (x : ℚ) / (q : ℚ) ∧ (x : ℚ) / (q : ℚ) < 1) ↔ (0 ≤ x ∧ x < (q : ℤ)) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  rw [div_nonneg_iff, div_lt_iff₀ hqQ, one_mul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦
    ⟨Or.inl ⟨by exact_mod_cast h1, hqQ.le⟩, by exact_mod_cast h2⟩⟩
  rcases h1 with ⟨h1, _⟩ | h1
  · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · linarith

theorem mem_fundamentalParallelepiped_dedekindCone_iff (hq : 1 ≤ q)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1) (m : Fin (d + 1) → ℤ) :
    m ∈ (dedekindCone q p hq hp h0).fundamentalParallelepiped ↔
      (0 ≤ m (Fin.last d) ∧ m (Fin.last d) < (q : ℤ)) ∧
        ∀ i : Fin d, m i.castSucc = -((-p i * m (Fin.last d)) / (q : ℤ)) := by
  rw [LatticeCone.mem_fundamentalParallelepiped_iff, Fin.forall_iff_castSucc]
  have hlast : (dedekindCone q p hq hp h0).dualCoordRat m (Fin.last d) =
      (m (Fin.last d) : ℚ) / (q : ℚ) := by
    rw [LatticeCone.dualCoordRat_def]; simp_rw [dualBasisRat_dedekindCone]
    simp [Pi.single_apply, div_eq_mul_inv, mul_comm]
  have hcast (i : Fin d) : (dedekindCone q p hq hp h0).dualCoordRat m i.castSucc =
      (((q : ℤ) * m i.castSucc + (-p i * m (Fin.last d)) : ℤ) : ℚ) / (q : ℚ) := by
    rw [LatticeCone.dualCoordRat_def]; simp_rw [dualBasisRat_dedekindCone]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [dedekindDualRay_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_eq_same,
      Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hlast, rat_div_mem_Ico_iff_int_Ico q hq]
  exact and_congr Iff.rfl (forall_congr' fun i ↦ by
    rw [hcast i, rat_div_mem_Ico_iff_eq_neg_ediv q hq])

theorem mem_fundamentalParallelepiped_dedekindDualCone_iff (hq : 1 ≤ q)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (m : Fin (d + 1) → ℤ) :
    m ∈ (dedekindDualCone q p hq hp).fundamentalParallelepiped ↔
      (∀ i : Fin d, 0 ≤ m i.castSucc ∧ m i.castSucc < (q : ℤ)) ∧
        m (Fin.last d) = -((∑ i : Fin d, p i * m i.castSucc) / (q : ℤ)) := by
  rw [LatticeCone.mem_fundamentalParallelepiped_iff, Fin.forall_iff_castSucc, and_comm]
  have hcast (i : Fin d) :
      (dedekindDualCone q p hq hp).dualCoordRat m i.castSucc = (m i.castSucc : ℚ) / (q : ℚ) := by
    rw [LatticeCone.dualCoordRat_def]; simp_rw [dualBasisRat_dedekindDualCone]
    rw [Finset.sum_eq_single i.castSucc (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun hi ↦ absurd (Finset.mem_univ i.castSucc) hi)]
    simp [div_eq_mul_inv, mul_comm]
  have hlast : (dedekindDualCone q p hq hp).dualCoordRat m (Fin.last d) =
      (((q : ℤ) * m (Fin.last d) + ∑ i : Fin d, p i * m i.castSucc : ℤ) : ℚ) / (q : ℚ) := by
    rw [LatticeCone.dualCoordRat_def]; simp_rw [dualBasisRat_dedekindDualCone]
    rw [Fin.sum_univ_castSucc]
    simp only [dedekindRay_last, Fin.snoc_castSucc, Fin.snoc_last, div_eq_mul_inv, mul_right_comm,
      ← Finset.sum_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    ring
  rw [hlast, rat_div_mem_Ico_iff_eq_neg_ediv q hq]
  exact and_congr (forall_congr' fun i ↦ by rw [hcast i, rat_div_mem_Ico_iff_int_Ico q hq]) Iff.rfl

/-- Explicit bijection `Fin q ≃ fundamentalParallelepipedFinset (dedekindCone ...)`. -/
@[expose] noncomputable def dedekindParallelepipedEquiv (hq : 1 ≤ q)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1) :
    Fin q ≃ (dedekindCone q p hq hp h0).fundamentalParallelepipedFinset
      (isNondegenerate_dedekindCone q p hq hp h0) where
  toFun k := ⟨dedekindParallelepipedPoint q p k,
    (LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).2 <|
      (mem_fundamentalParallelepiped_dedekindCone_iff q p hq hp h0 _).2
        ⟨⟨by simp, by simp [k.isLt]⟩, fun i ↦ by simp⟩⟩
  invFun x := ⟨(x.val (Fin.last d)).toNat, by
    have hx := (mem_fundamentalParallelepiped_dedekindCone_iff q p hq hp h0 x.val).1
      ((LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).1 x.property)
    omega⟩
  left_inv k := by ext; simp
  right_inv x := by
    have hx := (mem_fundamentalParallelepiped_dedekindCone_iff q p hq hp h0 x.val).1
      ((LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).1 x.property)
    have htoNat : ((x.val (Fin.last d)).toNat : ℤ) = x.val (Fin.last d) :=
      Int.toNat_of_nonneg hx.1.1
    ext r; refine Fin.lastCases (by simp [htoNat]) (fun i ↦ by simp [htoNat, hx.2 i]) r

@[simp]
theorem dedekindParallelepipedEquiv_apply (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (h0 : d = 0 → q = 1) (k : Fin q) :
    (dedekindParallelepipedEquiv q p hq hp h0 k : Fin (d + 1) → ℤ) =
      dedekindParallelepipedPoint q p k := rfl

/-- Explicit bijection `(Fin d → Fin q) ≃ fundamentalParallelepipedFinset` for
`dedekindDualCone`. -/
@[expose] noncomputable def dedekindDualParallelepipedEquiv (hq : 1 ≤ q)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    (Fin d → Fin q) ≃ (dedekindDualCone q p hq hp).fundamentalParallelepipedFinset
      (isNondegenerate_dedekindDualCone q p hq hp) where
  toFun k := ⟨dedekindDualParallelepipedPoint q p k,
    (LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).2 <|
      (mem_fundamentalParallelepiped_dedekindDualCone_iff q p hq hp _).2
        ⟨fun i ↦ ⟨by simp, by simp [(k i).isLt]⟩, by simp⟩⟩
  invFun x i := ⟨(x.val i.castSucc).toNat, by
    have hx := ((mem_fundamentalParallelepiped_dedekindDualCone_iff q p hq hp x.val).1
      ((LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).1 x.property)).1 i
    omega⟩
  left_inv k := by ext i; simp
  right_inv x := by
    have hx := (mem_fundamentalParallelepiped_dedekindDualCone_iff q p hq hp x.val).1
      ((LatticeCone.mem_fundamentalParallelepipedFinset_iff _ _).1 x.property)
    have htoNat (i : Fin d) : ((x.val i.castSucc).toNat : ℤ) = x.val i.castSucc :=
      Int.toNat_of_nonneg (hx.1 i).1
    ext r; refine Fin.lastCases (by simp [htoNat, hx.2]) (fun i ↦ by simp [htoNat]) r

@[simp]
theorem dedekindDualParallelepipedEquiv_apply (hq : 1 ≤ q) (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (k : Fin d → Fin q) :
    (dedekindDualParallelepipedEquiv q p hq hp k : Fin (d + 1) → ℤ) =
      dedekindDualParallelepipedPoint q p k := rfl

end DedekindCone

end TauCeti.Toric
