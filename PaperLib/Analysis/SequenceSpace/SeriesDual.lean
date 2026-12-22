module

public import PaperLib.Analysis.SequenceSpace.BoundedVariation
public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.Basic
public import PaperLib.Analysis.SequenceSpace.MatrixClass

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Difference, Series, and Multiplier Dual Sequence Spaces

Backward-difference and prefix-sum triangle matrices (`backDiffMatrix`, `sumMatrix`, aliased to
`bvBackDiffMatrix` and `sumTriangleMatrix`), null-series ($c_0 s$), bounded-variation ($bv$), and
null bounded-variation ($bv_0$) sequence spaces, matrix-domain characterizations of $bs$, $cs$,
$c_0 s$, and $bv$, multiplier dual identities $X^\alpha = M(X, \ell_1)$ and $X^\gamma = M(X, bs)$,
the Altay--Başar characterizations of multipliers and duals of triangle matrix domains, and
classical dual and matrix-class characterizations involving $\ell_1$, $bs$, $cs$, $c_0 s$, $bv$.

## Main declarations

* `backDiffMatrix`, `sumMatrix`, `isTriangleMatrix_backDiffMatrix`, `isTriangleMatrix_sumMatrix`,
  `triMatrixInv_backDiffMatrix`, `triMatrixInv_sumMatrix`.
* `memBSSeq_iff_memLInftySeq_sum`, `MemC0SSeq`, `MemBVSeq`, `MemBV0Seq`,
  `memBVSeq_iff_memBvSeq`, `memBV0Seq_iff_memBv0Seq`,
  `memBSSeq_iff_mem_matrixDomain_sumMatrix`, `memCSSeq_iff_mem_matrixDomain_sumMatrix`,
  `memC0SSeq_iff_mem_matrixDomain_sumMatrix`, `memBVSeq_iff_mem_matrixDomain_backDiffMatrix`,
  `alphaDual_eq_multiplierSpace`, `gammaDual_eq_multiplierSpace`.
* `diagMatrix`, `triConjDiagMatrix`, `triDualMatrix`,
  `IsTriangleMatrix.mem_multiplierSpace_matrixDomain_iff`,
  `IsTriangleMatrix.mem_{beta,gamma,alpha}Dual_matrixDomain_iff`.
* `memMatrixClass_l1_{c,c0,l1,l1_iff_finset,bs,cs,c0s}_iff`,
  `mem_{alpha,beta,gamma}Dual_bv_iff`, `mem_gammaDual_bs_iff`, `mem_betaDual_{cs,c0s,bs}_iff`,
  `exists_finset_sum_norm_sum_le_iff_norm_sum_sum_le`,
  `memMatrixClass_{bs,c0s,cs}_l1_iff`, `memMatrixClass_cs_l1_iff_ite`.

## References

* Murat Kirişci, *Integrated and differentiated sequence spaces*, arXiv:1402.5786 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

open PaperLib.SequenceSpace (MemBSSeq memBSSeq_def multiplierSpace mem_multiplierSpace_iff
  gammaDual gammaDual_def mem_gammaDual_iff)

private lemma Ico_succ_eq_Icc (k n : ℕ) : Finset.Ico k (n + 1) = Finset.Icc k n := by
  ext j; simp

private lemma Icc_zero_eq_range (n : ℕ) : Finset.Icc 0 n = Finset.range (n + 1) := by
  ext j; simp

/-! ### Section 1: Backward-difference and prefix-sum triangle matrices -/

section DifferenceAndSumMatrices
variable {𝕜 : Type*}

section BackDiffPrim
variable [Zero 𝕜] [One 𝕜] [Neg 𝕜]

/-- The backward-difference matrix `Δ` (`Δ_{n,n} = 1`, `Δ_{n,n-1} = -1`, and `0` elsewhere),
aliased to `SequenceSpace.bvBackDiffMatrix`. -/
abbrev backDiffMatrix : ℕ → ℕ → 𝕜 := bvBackDiffMatrix

theorem backDiffMatrix_def :
    (backDiffMatrix : ℕ → ℕ → 𝕜) =
      fun n k ↦ if n = k then 1 else if n = k + 1 then -1 else 0 :=
  funext fun n ↦ funext fun k ↦ by
    rw [backDiffMatrix, bvBackDiffMatrix_def]
    dsimp only
    simp [eq_comm]

@[simp, grind =]
theorem backDiffMatrix_apply (n k : ℕ) :
    (backDiffMatrix : ℕ → ℕ → 𝕜) n k =
      if n = k then 1 else if n = k + 1 then -1 else 0 := by
  rw [backDiffMatrix, bvBackDiffMatrix_def]
  simp [eq_comm]

/-- `backDiffMatrix` is lower-triangular. -/
theorem isLowerTriangularMatrix_backDiffMatrix :
    IsLowerTriangularMatrix (backDiffMatrix : ℕ → ℕ → 𝕜) :=
  isLowerTriangularMatrix_bvBackDiffMatrix
end BackDiffPrim

/-- `backDiffMatrix` is a triangle matrix over any nontrivial ring. -/
theorem isTriangleMatrix_backDiffMatrix [Ring 𝕜] [Nontrivial 𝕜] :
    IsTriangleMatrix (backDiffMatrix : ℕ → ℕ → 𝕜) :=
  isTriangleMatrix_bvBackDiffMatrix

section SumPrim
variable [Zero 𝕜] [One 𝕜]

/-- The lower-triangular prefix-sum matrix `Σ` (`Σ_{n,k} = 1` for `k ≤ n`, `0` for `n < k`),
aliased to `SequenceSpace.sumTriangleMatrix`. -/
abbrev sumMatrix : ℕ → ℕ → 𝕜 := sumTriangleMatrix

theorem sumMatrix_def :
    (sumMatrix : ℕ → ℕ → 𝕜) = fun n k ↦ if k ≤ n then 1 else 0 :=
  sumTriangleMatrix_def

@[grind =]
theorem sumMatrix_apply (n k : ℕ) :
    (sumMatrix : ℕ → ℕ → 𝕜) n k = if k ≤ n then 1 else 0 :=
  sumTriangleMatrix_apply n k

/-- `sumMatrix` is lower-triangular. -/
theorem isLowerTriangularMatrix_sumMatrix :
    IsLowerTriangularMatrix (sumMatrix : ℕ → ℕ → 𝕜) :=
  isLowerTriangularMatrix_sumTriangleMatrix
end SumPrim

/-- `sumMatrix` is a triangle matrix over any nontrivial semiring. -/
theorem isTriangleMatrix_sumMatrix [Semiring 𝕜] [Nontrivial 𝕜] :
    IsTriangleMatrix (sumMatrix : ℕ → ℕ → 𝕜) :=
  isTriangleMatrix_sumTriangleMatrix

/-- The `n`-th coordinate of `matrixTransform sumMatrix x` is the prefix sum up to `n`. -/
theorem matrixTransform_sumMatrix_apply [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform sumMatrix x n = ∑ k ∈ Finset.range (n + 1), x k :=
  matrixTransform_sumTriangleMatrix_apply x n

section RingTransforms
variable [Ring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]

/-- At index `0`, `matrixTransform backDiffMatrix x` equals `x 0`. -/
theorem matrixTransform_backDiffMatrix_zero (x : ℕ → 𝕜) :
    matrixTransform backDiffMatrix x 0 = x 0 :=
  matrixTransform_bvBackDiffMatrix_zero x

/-- At index `n + 1`, `matrixTransform backDiffMatrix x` equals `x (n + 1) - x n`. -/
theorem matrixTransform_backDiffMatrix_succ (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform backDiffMatrix x (n + 1) = x (n + 1) - x n :=
  matrixTransform_bvBackDiffMatrix_succ x n

/-- Telescoping partial sums of `matrixTransform backDiffMatrix x` recover `x`. -/
theorem sum_matrixTransform_backDiffMatrix (x : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), matrixTransform backDiffMatrix x k = x n := by
  rw [← matrixTransform_sumTriangleMatrix_apply,
    matrixTransform_sumTriangleMatrix_bvBackDiffMatrix]

/-- `sumMatrix` is a left inverse to `backDiffMatrix` under `matrixTransform`. -/
theorem matrixTransform_sumMatrix_backDiffMatrix (x : ℕ → 𝕜) :
    matrixTransform sumMatrix (matrixTransform backDiffMatrix x) = x :=
  matrixTransform_sumTriangleMatrix_bvBackDiffMatrix x

/-- `backDiffMatrix` is a left inverse to `sumMatrix` under `matrixTransform`. -/
theorem matrixTransform_backDiffMatrix_sumMatrix (x : ℕ → 𝕜) :
    matrixTransform backDiffMatrix (matrixTransform sumMatrix x) = x :=
  matrixTransform_bvBackDiffMatrix_sumTriangleMatrix x
end RingTransforms

/-- The triangular inverse of `backDiffMatrix` is `sumMatrix`. -/
@[simp]
theorem triMatrixInv_backDiffMatrix [DivisionRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] :
    triMatrixInv (backDiffMatrix : ℕ → ℕ → 𝕜) = sumMatrix :=
  (isTriangleMatrix_bvBackDiffMatrix.eq_triMatrixInv_of_matrixTransform_right
    matrixTransform_bvBackDiffMatrix_sumTriangleMatrix).symm

/-- The triangular inverse of `sumMatrix` is `backDiffMatrix`. -/
@[simp]
theorem triMatrixInv_sumMatrix [DivisionRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] :
    triMatrixInv (sumMatrix : ℕ → ℕ → 𝕜) = backDiffMatrix :=
  (isTriangleMatrix_sumTriangleMatrix.eq_triMatrixInv_of_matrixTransform_right
    matrixTransform_sumTriangleMatrix_bvBackDiffMatrix).symm
end DifferenceAndSumMatrices

/-! ### Section 2: Series and bounded-variation sequence predicates -/

section SeriesAndBVPredicates
variable {𝕜 : Type*}

theorem memBSSeq_iff_memLInftySeq_sum [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → 𝕜) :
    MemBSSeq x ↔ MemLInftySeq fun n ↦ ∑ k ∈ Finset.range (n + 1), x k := by
  rw [memBSSeq_def, memLInftySeq_def]

section NullSeries
variable [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]

/-- Membership in `c₀s`: sequences whose partial sums converge to `0`. -/
def MemC0SSeq (x : ℕ → 𝕜) : Prop :=
  Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 0)

theorem memC0SSeq_def (x : ℕ → 𝕜) :
    MemC0SSeq x ↔ Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 0) :=
  Iff.rfl

theorem memC0SSeq_iff_memC0Seq_sum (x : ℕ → 𝕜) :
    MemC0SSeq x ↔ MemC0Seq fun n ↦ ∑ k ∈ Finset.range (n + 1), x k := by
  rw [memC0SSeq_def, memC0Seq_def]

/-- Every `c₀s` sequence belongs to `cs` (`c₀s ⊆ cs`). -/
theorem MemC0SSeq.memCSSeq {x : ℕ → 𝕜} (hx : MemC0SSeq x) : MemCSSeq x :=
  (memCSSeq_def x).2 ⟨0, (memC0SSeq_def x).1 hx⟩

/-- Every `c₀s` sequence has conditional series limit `0`. -/
theorem MemC0SSeq.seriesLim_eq_zero [T2Space 𝕜] {x : ℕ → 𝕜} (hx : MemC0SSeq x) :
    seriesLim x = 0 :=
  seriesLim_eq_of_tendsto ((memC0SSeq_def x).1 hx)
end NullSeries

section SumMatrixDomains
variable [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]

private lemma mem_matrixDomain_sumMatrix_iff (Y : Set (ℕ → 𝕜)) (x : ℕ → 𝕜) :
    x ∈ matrixDomain sumMatrix Y ↔ (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) ∈ Y := by
  rw [mem_matrixDomain_iff,
    show matrixTransform sumMatrix x = fun n ↦ ∑ k ∈ Finset.range (n + 1), x k from
      funext (matrixTransform_sumMatrix_apply x)]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨isLowerTriangularMatrix_sumTriangleMatrix.memCSSeq_mul x, h⟩⟩

theorem memBSSeq_iff_mem_matrixDomain_sumMatrix [Norm 𝕜] (x : ℕ → 𝕜) :
    MemBSSeq x ↔ x ∈ matrixDomain sumMatrix {y | MemLInftySeq y} := by
  rw [mem_matrixDomain_sumMatrix_iff, Set.mem_ofPred_eq, memBSSeq_iff_memLInftySeq_sum]

theorem memCSSeq_iff_mem_matrixDomain_sumMatrix (x : ℕ → 𝕜) :
    MemCSSeq x ↔ x ∈ matrixDomain sumMatrix {y | MemConvergentSeq y} := by
  rw [mem_matrixDomain_sumMatrix_iff, Set.mem_ofPred_eq, memCSSeq_def, memConvergentSeq_def]

theorem memC0SSeq_iff_mem_matrixDomain_sumMatrix (x : ℕ → 𝕜) :
    MemC0SSeq x ↔ x ∈ matrixDomain sumMatrix {y | MemC0Seq y} := by
  rw [mem_matrixDomain_sumMatrix_iff, Set.mem_ofPred_eq, memC0SSeq_iff_memC0Seq_sum]
end SumMatrixDomains

section BVDefs
variable [Ring 𝕜] [TopologicalSpace 𝕜] [Norm 𝕜]

/-- Membership in `bv`: sequences of bounded variation (`Δ x ∈ ℓ_1`). -/
def MemBVSeq (x : ℕ → 𝕜) : Prop := MemL1Seq (matrixTransform bvBackDiffMatrix x)

theorem memBVSeq_def (x : ℕ → 𝕜) :
    MemBVSeq x ↔ MemL1Seq (matrixTransform backDiffMatrix x) :=
  Iff.rfl

theorem memBVSeq_iff_mem_matrixDomain_backDiffMatrix (x : ℕ → 𝕜) :
    MemBVSeq x ↔ x ∈ matrixDomain backDiffMatrix {y | MemL1Seq y} := by
  rw [mem_matrixDomain_iff, Set.mem_ofPred_eq, memBVSeq_def]
  exact ⟨fun h ↦ ⟨isLowerTriangularMatrix_bvBackDiffMatrix.memCSSeq_mul x, h⟩,
    fun h ↦ h.2⟩

/-- Membership in `bv₀ = bv ∩ c₀`: null sequences of bounded variation. -/
def MemBV0Seq (x : ℕ → 𝕜) : Prop := MemBVSeq x ∧ MemC0Seq x

theorem memBV0Seq_def (x : ℕ → 𝕜) : MemBV0Seq x ↔ MemBVSeq x ∧ MemC0Seq x := Iff.rfl
end BVDefs

theorem memBVSeq_iff_summable_norm_sub [NormedRing 𝕜] (x : ℕ → 𝕜) :
    MemBVSeq x ↔ Summable fun n ↦ ‖x (n + 1) - x n‖ := by
  rw [memBVSeq_def, memL1Seq_def, ← summable_nat_add_iff 1]
  simp only [matrixTransform_bvBackDiffMatrix_succ]

/-- Every sequence of bounded variation in a complete normed ring converges (`bv ⊆ c`). -/
theorem MemBVSeq.memConvergentSeq [NormedRing 𝕜] [CompleteSpace 𝕜] {x : ℕ → 𝕜}
    (hx : MemBVSeq x) : MemConvergentSeq x := by
  obtain ⟨s, hs⟩ := (memCSSeq_def _).1 (((memBVSeq_def x).1 hx).memCSSeq)
  exact (memConvergentSeq_def x).2
    ⟨s, hs.congr fun n ↦ sum_matrixTransform_backDiffMatrix x n⟩

/-- Every sequence of bounded variation in a normed ring is bounded (`bv ⊆ ℓ_∞`). -/
theorem MemBVSeq.memLInftySeq [NormedRing 𝕜] {x : ℕ → 𝕜} (hx : MemBVSeq x) :
    MemLInftySeq x := by
  have hsum := (memL1Seq_def _).1 ((memBVSeq_def x).1 hx)
  refine (memLInftySeq_def x).2 ⟨∑' k, ‖matrixTransform backDiffMatrix x k‖, ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only; rw [← sum_matrixTransform_backDiffMatrix x n]
  exact (norm_sum_le _ _).trans (hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)

/-- Over `RCLike 𝕜`, `MemBVSeq` coincides with `BoundedVariation.MemBvSeq`. -/
theorem memBVSeq_iff_memBvSeq [RCLike 𝕜] (x : ℕ → 𝕜) : MemBVSeq x ↔ MemBvSeq x := by
  rw [memBVSeq_iff_summable_norm_sub, memBvSeq_def]

/-- Over `RCLike 𝕜`, `MemBV0Seq` coincides with `BoundedVariation.MemBv0Seq`. -/
theorem memBV0Seq_iff_memBv0Seq [RCLike 𝕜] (x : ℕ → 𝕜) : MemBV0Seq x ↔ MemBv0Seq x := by
  rw [memBV0Seq_def, memBv0Seq_def, memBVSeq_iff_memBvSeq]
end SeriesAndBVPredicates

/-! ### Section 3: Multiplier spaces and $\alpha$-, $\gamma$-duals -/

section MultipliersAndDuals
variable {𝕜 : Type*}

/-- `X^α` equals the multiplier space `M(X, ℓ_1)`. -/
theorem alphaDual_eq_multiplierSpace [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    alphaDual X = multiplierSpace X {y | MemL1Seq y} := by
  ext a; rw [mem_alphaDual_iff, mem_multiplierSpace_iff]; rfl

/-- `X^γ` equals the multiplier space `M(X, bs)`. -/
theorem gammaDual_eq_multiplierSpace [AddCommMonoid 𝕜] [Mul 𝕜] [Norm 𝕜]
    (X : Set (ℕ → 𝕜)) :
    gammaDual X = multiplierSpace X {y | MemBSSeq y} := by
  rw [gammaDual_def]
end MultipliersAndDuals

/-! ### Section 4: Altay--Başar triangle-domain multiplier and dual characterizations -/

section AltayBasar
variable {𝕜 : Type*}

/-- The diagonal infinite matrix `D_a` with `(D_a)_{n,n} = a_n` and `0` off the diagonal. -/
def diagMatrix [Zero 𝕜] (a : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if n = k then a n else 0

theorem diagMatrix_def [Zero 𝕜] (a : ℕ → 𝕜) :
    diagMatrix a = fun n k ↦ if n = k then a n else 0 := (rfl)

@[simp, grind =] theorem diagMatrix_apply [Zero 𝕜] (a : ℕ → 𝕜) (n k : ℕ) :
    diagMatrix a n k = if n = k then a n else 0 := (rfl)

/-- Every diagonal matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_diagMatrix [Zero 𝕜] (a : ℕ → 𝕜) :
    IsLowerTriangularMatrix (diagMatrix a) :=
  (isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by rw [diagMatrix_apply, ite_eq_right hnk.ne]

/-- Applying `diagMatrix a` scales each coordinate `n` by `a n`. -/
theorem matrixTransform_diagMatrix_apply [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (a x : ℕ → 𝕜) (n : ℕ) : matrixTransform (diagMatrix a) x n = a n * x n := by
  rw [(isLowerTriangularMatrix_diagMatrix a).matrixTransform_apply, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; rw [diagMatrix_apply, ite_eq_right hkn.symm, zero_mul]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- Left triangular multiplication by `diagMatrix a` scales row `n` by `a n`. -/
theorem triMatrixMul_diagMatrix_left [Semiring 𝕜] (a : ℕ → 𝕜) (V : ℕ → ℕ → 𝕜)
    (n k : ℕ) :
    triMatrixMul (diagMatrix a) V n k = a n * V n k := by
  rw [triMatrixMul_apply, Finset.sum_eq_single n]
  · simp
  · intro j _ hjn; rw [diagMatrix_apply, ite_eq_right hjn.symm, zero_mul]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

private lemma IsLowerTriangularMatrix.memMatrixClass_iff_forall [Semiring 𝕜]
    [TopologicalSpace 𝕜] {M : ℕ → ℕ → 𝕜} (hM : IsLowerTriangularMatrix M)
    (X Y : Set (ℕ → 𝕜)) :
    MemMatrixClass M X Y ↔ ∀ y ∈ X, matrixTransform M y ∈ Y := by
  rw [memMatrixClass_iff]
  exact and_iff_right fun n ↦ mem_betaDual_iff.2 fun x _ ↦ hM.memCSSeq_mul x n

section DivisionRingDefs
variable [DivisionRing 𝕜]

/-- The conjugated diagonal lower-triangular matrix `U D_a U⁻¹` governing multipliers
on `X_U`. -/
noncomputable def triConjDiagMatrix (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    ℕ → ℕ → 𝕜 :=
  triMatrixMul U (triMatrixMul (diagMatrix a) (triMatrixInv U))

theorem triConjDiagMatrix_def (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    triConjDiagMatrix U a = triMatrixMul U (triMatrixMul (diagMatrix a) (triMatrixInv U)) := (rfl)

private theorem isLowerTriangularMatrix_triMatrixInv (U : ℕ → ℕ → 𝕜) :
    IsLowerTriangularMatrix (triMatrixInv U) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ triMatrixInv_of_lt U h

/-- `triConjDiagMatrix U a` is lower-triangular. -/
theorem isLowerTriangularMatrix_triConjDiagMatrix (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    IsLowerTriangularMatrix (triConjDiagMatrix U a) :=
  ((isLowerTriangularMatrix_triMatrixInv U).triMatrixMul (diagMatrix a)).triMatrixMul U

theorem triConjDiagMatrix_apply_of_gt (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) {n k : ℕ}
    (h : n < k) :
    triConjDiagMatrix U a n k = 0 :=
  (isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_triConjDiagMatrix U a) n k h

/-- The lower-triangular dual matrix `B^{U,a}_{n,k} = ∑_{j=k}^n a_j (U⁻¹)_{j,k}`
(`k ≤ n`). -/
noncomputable def triDualMatrix (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    ℕ → ℕ → 𝕜 :=
  fun n k ↦ if k ≤ n then ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k else 0

theorem triDualMatrix_def (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) : triDualMatrix U a =
      fun n k ↦ if k ≤ n then ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k else 0 := (rfl)

/-- `triDualMatrix U a` is lower-triangular. -/
theorem isLowerTriangularMatrix_triDualMatrix (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    IsLowerTriangularMatrix (triDualMatrix U a) :=
  (isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    rw [triDualMatrix_def]; dsimp only; rw [ite_eq_right (not_le.2 hnk)]

theorem triDualMatrix_apply_of_le (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) {n k : ℕ}
    (h : k ≤ n) :
    triDualMatrix U a n k = ∑ j ∈ Finset.Icc k n, a j * triMatrixInv U j k := by
  rw [triDualMatrix_def]; dsimp only; rw [ite_eq_left h]

theorem triDualMatrix_apply_of_gt (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) {n k : ℕ}
    (h : n < k) :
    triDualMatrix U a n k = 0 :=
  (isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_triDualMatrix U a) n k h

private lemma sum_range_mul_triMatrixInv_eq_Icc (U : ℕ → ℕ → 𝕜) (f : ℕ → 𝕜)
    {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (n + 1), f j * triMatrixInv U j k =
      ∑ j ∈ Finset.Icc k n, f j * triMatrixInv U j k := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hkn),
    Finset.sum_eq_zero fun j hj ↦ by rw [triMatrixInv_of_lt U (Finset.mem_range.1 hj), mul_zero],
    zero_add, Ico_succ_eq_Icc]

/-- Factorization `triDualMatrix U a = sumMatrix * (diagMatrix a * U⁻¹)`. -/
theorem triDualMatrix_eq_triMatrixMul (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    triDualMatrix U a =
      triMatrixMul sumMatrix (triMatrixMul (diagMatrix a) (triMatrixInv U)) := by
  ext n k; rw [triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rw [triDualMatrix_apply_of_le U a hkn, ← sum_range_mul_triMatrixInv_eq_Icc U a hkn]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [sumMatrix_apply,
        ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hj)), one_mul,
        triMatrixMul_diagMatrix_left]
  · have hnk : n < k := not_le.1 hkn
    rw [triDualMatrix_apply_of_gt U a hnk]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      rw [triMatrixMul_diagMatrix_left,
        triMatrixInv_of_lt U (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hnk),
        mul_zero, mul_zero]).symm
end DivisionRingDefs

theorem triConjDiagMatrix_apply_of_le [Field 𝕜] (U : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜)
    {n k : ℕ} (h : k ≤ n) :
    triConjDiagMatrix U a n k = ∑ j ∈ Finset.Icc k n, a j * U n j * triMatrixInv U j k := by
  rw [triConjDiagMatrix_def, triMatrixMul_apply, ← sum_range_mul_triMatrixInv_eq_Icc U _ h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [triMatrixMul_diagMatrix_left]; ring

section TriangleDomainCharacterizations
variable [DivisionRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]

private lemma IsTriangleMatrix.forall_mem_matrixDomain_iff {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) (P : (ℕ → 𝕜) → Prop) :
    (∀ x ∈ matrixDomain U X, P x) ↔ ∀ y ∈ X, P (matrixTransform (triMatrixInv U) y) := by
  have hU_low : IsLowerTriangularMatrix U := ((isTriangleMatrix_def U).1 hU).1
  simp only [mem_matrixDomain_iff, hU_low.memCSSeq_mul, forall_const, true_and]
  exact ⟨fun h y hy ↦ h _ (by rwa [hU.matrixTransform_triMatrixInv_right]),
    fun h x hx ↦ by simpa only [hU.matrixTransform_triMatrixInv_left] using h _ hx⟩

/-- **Altay--Başar multiplier characterization** for triangle matrix domains `X_U`. -/
theorem IsTriangleMatrix.mem_multiplierSpace_matrixDomain_iff {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ multiplierSpace (matrixDomain U X) (matrixDomain U X) ↔
      MemMatrixClass (triConjDiagMatrix U a) X X := by
  have hU_low : IsLowerTriangularMatrix U := ((isTriangleMatrix_def U).1 hU).1
  have hInv_low := isLowerTriangularMatrix_triMatrixInv U
  rw [mem_multiplierSpace_iff, hU.forall_mem_matrixDomain_iff,
    (isLowerTriangularMatrix_triConjDiagMatrix U a).memMatrixClass_iff_forall]
  refine forall₂_congr fun y _ ↦ ?_
  rw [mem_matrixDomain_iff, and_iff_right (hU_low.memCSSeq_mul _), triConjDiagMatrix_def,
    ← hU_low.matrixTransform_comp (hInv_low.triMatrixMul (diagMatrix a)),
    ← (isLowerTriangularMatrix_diagMatrix a).matrixTransform_comp hInv_low,
    show matrixTransform (diagMatrix a) (matrixTransform (triMatrixInv U) y) =
      fun k ↦ a k * matrixTransform (triMatrixInv U) y k from
        funext (matrixTransform_diagMatrix_apply a _)]

/-- Family form of the Altay--Başar triangle-domain multiplier characterization. -/
theorem IsTriangleMatrix.forall_mem_multiplierSpace_matrixDomain_iff
    {U : ℕ → ℕ → 𝕜} (hU : IsTriangleMatrix U) (X M : Set (ℕ → 𝕜)) :
    (∀ a ∈ M, ∀ x ∈ matrixDomain U X, (fun k ↦ a k * x k) ∈ matrixDomain U X) ↔
      ∀ a ∈ M, MemMatrixClass (triConjDiagMatrix U a) X X :=
  forall₂_congr fun a _ ↦ by
    rw [← mem_multiplierSpace_iff, hU.mem_multiplierSpace_matrixDomain_iff X a]

/-- Partial-sum duality identity: `∑_{j ≤ n} a_j (U⁻¹ y)_j = (triDualMatrix U a y)_n`. -/
theorem sum_mul_matrixTransform_triMatrixInv_eq (U : ℕ → ℕ → 𝕜) (a y : ℕ → 𝕜)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j * matrixTransform (triMatrixInv U) y j =
      matrixTransform (triDualMatrix U a) y n := by
  have hInv_low := isLowerTriangularMatrix_triMatrixInv U
  rw [triDualMatrix_eq_triMatrixMul,
    ← isLowerTriangularMatrix_sumTriangleMatrix.matrixTransform_comp
      (hInv_low.triMatrixMul (diagMatrix a)),
    ← (isLowerTriangularMatrix_diagMatrix a).matrixTransform_comp hInv_low,
    matrixTransform_sumTriangleMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (matrixTransform_diagMatrix_apply a _ j).symm

/-- **Altay--Başar `β`-dual characterization**:
`a ∈ (X_U)^β ↔ triDualMatrix U a ∈ (X, c)`. -/
theorem IsTriangleMatrix.mem_betaDual_matrixDomain_iff {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ betaDual (matrixDomain U X) ↔
      MemMatrixClass (triDualMatrix U a) X {x | MemConvergentSeq x} := by
  rw [mem_betaDual_iff, hU.forall_mem_matrixDomain_iff,
    (isLowerTriangularMatrix_triDualMatrix U a).memMatrixClass_iff_forall]
  refine forall₂_congr fun y _ ↦ ?_
  rw [Set.mem_ofPred_eq, memCSSeq_def, memConvergentSeq_def,
    funext (sum_mul_matrixTransform_triMatrixInv_eq U a y)]

/-- **Altay--Başar `γ`-dual characterization**:
`a ∈ (X_U)^γ ↔ triDualMatrix U a ∈ (X, ℓ_∞)`. -/
theorem IsTriangleMatrix.mem_gammaDual_matrixDomain_iff [Norm 𝕜] {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ gammaDual (matrixDomain U X) ↔
      MemMatrixClass (triDualMatrix U a) X {x | MemLInftySeq x} := by
  rw [mem_gammaDual_iff, hU.forall_mem_matrixDomain_iff,
    (isLowerTriangularMatrix_triDualMatrix U a).memMatrixClass_iff_forall]
  refine forall₂_congr fun y _ ↦ ?_
  rw [Set.mem_ofPred_eq, memBSSeq_iff_memLInftySeq_sum,
    funext (sum_mul_matrixTransform_triMatrixInv_eq U a y)]
end TriangleDomainCharacterizations

/-- **Altay--Başar `α`-dual characterization**:
`a ∈ (X_U)^α ↔ (diagMatrix a) U⁻¹ ∈ (X, ℓ_1)`. -/
theorem IsTriangleMatrix.mem_alphaDual_matrixDomain_iff
    [NormedField 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] {U : ℕ → ℕ → 𝕜}
    (hU : IsTriangleMatrix U) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ alphaDual (matrixDomain U X) ↔
      MemMatrixClass (SequenceSpace.triMatrixMul (diagMatrix a) (triMatrixInv U)) X
        {x | MemL1Seq x} := by
  have hInv_low := isLowerTriangularMatrix_triMatrixInv U
  rw [mem_alphaDual_iff, hU.forall_mem_matrixDomain_iff,
    (hInv_low.triMatrixMul (diagMatrix a)).memMatrixClass_iff_forall]
  refine forall₂_congr fun y _ ↦ ?_
  rw [Set.mem_ofPred_eq, ← (isLowerTriangularMatrix_diagMatrix a).matrixTransform_comp hInv_low,
    funext (matrixTransform_diagMatrix_apply a _)]
end AltayBasar

/-! ### Section 5: Classical $\ell_1$, series, and bounded-variation duals and matrix classes -/

section ClassicalSeriesDualsAndMatrixClasses
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma betaDualCLM_lp_one_single {a : ℕ → 𝕜}
    (ha : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)))) (k : ℕ) :
    betaDualCLM (isBKSpace_lp_one 𝕜) ha (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1) = a k := by
  rw [betaDualCLM_apply]
  have hfn :
      (fun j ↦ a j * FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1) j) =
      fun j ↦ a j * unitSeq k j := by
    ext j; simp [lp.single_apply, Pi.single_apply, unitSeq_apply]
  rw [hfn]; exact seriesLim_mul_unitSeq a k

private lemma mem_betaDual_l1_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemL1Seq x} ↔ MemLInftySeq a := by
  constructor
  · intro ha; rw [← range_coeLinearMap_lp_one 𝕜] at ha
    let f := betaDualCLM (isBKSpace_lp_one 𝕜) ha
    refine (memLInftySeq_def a).2 ⟨‖f‖, Set.forall_mem_range.2 fun k ↦ ?_⟩
    rw [← betaDualCLM_lp_one_single ha k]; exact f.norm_apply_lp_single_le k
  · intro ha; obtain ⟨M, hM⟩ := (memLInftySeq_def a).1 ha
    refine mem_betaDual_iff.2 fun x hx ↦ ((memL1Seq_def _).2 <|
      (((memL1Seq_def x).1 hx).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (norm_nonneg _)).memCSSeq

private lemma betaDualNorm_lp_one_eq_supSeqNorm {a : ℕ → 𝕜} (ha : MemLInftySeq a) :
    betaDualNorm (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) a = supSeqNorm a := by
  have ha' : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))) := by
    rw [range_coeLinearMap_lp_one 𝕜]; exact (mem_betaDual_l1_iff a).2 ha
  rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_lp_one 𝕜) ha',
    ContinuousLinearMap.norm_eq_ciSup_norm_lp_single, supSeqNorm_def, iSup]
  simp_rw [betaDualCLM_lp_one_single ha']

private lemma memMatrixClass_l1_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemLInftySeq x} ↔
      ∃ M : ℝ, ∀ n k, ‖A n k‖ ≤ M := by
  rw [← range_coeLinearMap_lp_one 𝕜, ← range_coeLinearMap_lp_infty 𝕜,
    memMatrixClass_lp_infty_iff (isBKSpace_lp_one 𝕜) A, range_coeLinearMap_lp_one 𝕜]
  constructor
  · rintro ⟨hrow, M, hM⟩; refine ⟨M, fun n k ↦ ?_⟩
    have hn := (mem_betaDual_l1_iff (A n)).1 (hrow n)
    exact (norm_apply_le_supSeqNorm hn k).trans
      ((betaDualNorm_lp_one_eq_supSeqNorm hn).symm ▸ hM ⟨n, rfl⟩)
  · rintro ⟨M, hM⟩
    have hrow (n : ℕ) : MemLInftySeq (A n) :=
      (memLInftySeq_def _).2 ⟨M, Set.forall_mem_range.2 (hM n)⟩
    refine ⟨fun n ↦ (mem_betaDual_l1_iff (A n)).2 (hrow n),
      M, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [betaDualNorm_lp_one_eq_supSeqNorm (hrow n)]; exact supSeqNorm_le (hM n)

private lemma lpOneBasis_toSeq (k : ℕ) :
    FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      ((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis k) =
      unitSeq k := by
  ext j; simp [lp.single_apply, Pi.single_apply, unitSeq_apply]

/-- Characterization of `(ℓ_1, c)`: bounded entries and convergent columns. -/
theorem memMatrixClass_l1_c_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemConvergentSeq x} ↔
      (∃ M : ℝ, ∀ n k, ‖A n k‖ ≤ M) ∧ ∀ k, MemConvergentSeq fun n ↦ A n k := by
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis (isBKSpace_lp_one 𝕜)
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis (A := A)
  rw [range_coeLinearMap_lp_one 𝕜, memMatrixClass_l1_lInfty_iff] at h
  rw [h]; exact and_congr_right fun _ ↦ forall_congr' fun k ↦ by
    rw [lpOneBasis_toSeq, matrixTransform_unitSeq]

/-- Characterization of `(ℓ_1, c_0)`: bounded entries and null columns. -/
theorem memMatrixClass_l1_c0_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemC0Seq x} ↔
      (∃ M : ℝ, ∀ n k, ‖A n k‖ ≤ M) ∧ ∀ k, MemC0Seq fun n ↦ A n k := by
  have h := memMatrixClass_c0_iff_of_schauderBasis (isBKSpace_lp_one 𝕜)
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis (A := A)
  rw [range_coeLinearMap_lp_one 𝕜, memMatrixClass_l1_lInfty_iff] at h
  rw [h]; exact and_congr_right fun _ ↦ forall_congr' fun k ↦ by
    rw [lpOneBasis_toSeq, matrixTransform_unitSeq]

/-- **Knopp--Lorentz theorem** for `(ℓ_1, ℓ_1)`: uniformly bounded column `ℓ^1`-norms. -/
theorem memMatrixClass_l1_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemL1Seq x} ↔
      (∀ k, Summable fun n ↦ ‖A n k‖) ∧
        ∃ M : ℝ, ∀ k, ∑' n, ‖A n k‖ ≤ M := by
  constructor
  · intro hA
    have hA' :
        MemMatrixClass A (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)))
          (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))) := by
      rwa [range_coeLinearMap_lp_one 𝕜]
    let L := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hA'
    let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k 1
    have hcol (k : ℕ) : (L (e k) : ℕ → 𝕜) = fun n ↦ A n k := funext fun n ↦ by
      have h1 := congrFun
        (matrixTransformCLM_apply (isBKSpace_lp_one 𝕜) (isBKSpace_lp_one 𝕜) hA' (e k)) n
      have hunit : FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (e k) = unitSeq k := by
        ext j; simp [e, lp.single_apply, Pi.single_apply, unitSeq_apply]
      rw [FunLike.coeLinearMap_apply, hunit, matrixTransform_unitSeq] at h1; exact h1
    refine ⟨fun k ↦ by simpa [hcol k] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 (L (e k)).memℓp,
      ‖L‖, fun k ↦ ?_⟩
    calc ∑' n, ‖A n k‖ = ‖L (e k)‖ := by
          rw [lp.norm_eq_tsum_rpow (by simp)]; simp [hcol k]
      _ ≤ ‖L‖ * ‖e k‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [e, lp.norm_single zero_lt_one]
  · rintro ⟨hcol, M, hM⟩
    have hentry (n k : ℕ) : ‖A n k‖ ≤ M :=
      ((hcol k).le_tsum n fun _ _ ↦ norm_nonneg _).trans (hM k)
    refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_l1_iff (A n)).2
      ((memLInftySeq_def _).2 ⟨M, Set.forall_mem_range.2 (hentry n)⟩), fun x hx ↦ ?_⟩
    have hx' := (memL1Seq_def x).1 hx
    refine (memL1Seq_def _).2 <| summable_of_sum_le (c := M * ∑' k, ‖x k‖)
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hterm (n : ℕ) : Summable fun k ↦ ‖A n k‖ * ‖x k‖ :=
      (hx'.mul_left M).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun k ↦ mul_le_mul_of_nonneg_right (hentry n k) (norm_nonneg _)
    have hN (k : ℕ) : ∑ n ∈ N, ‖A n k‖ ≤ M :=
      ((hcol k).sum_le_tsum N fun _ _ ↦ norm_nonneg _).trans (hM k)
    calc ∑ n ∈ N, ‖matrixTransform A x n‖
        ≤ ∑ n ∈ N, ∑' k, ‖A n k‖ * ‖x k‖ := Finset.sum_le_sum fun n _ ↦ by
          have hAx : Summable fun k ↦ ‖A n k * x k‖ := by simpa only [norm_mul] using hterm n
          rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hAx.of_norm]
          simpa only [norm_mul] using norm_tsum_le_tsum_norm hAx
      _ = ∑' k, (∑ n ∈ N, ‖A n k‖) * ‖x k‖ := by
        rw [← Summable.tsum_finsetSum fun n _ ↦ hterm n]
        exact tsum_congr fun k ↦ (Finset.sum_mul N (fun n ↦ ‖A n k‖) ‖x k‖).symm
      _ ≤ ∑' k, M * ‖x k‖ := ((hx'.mul_left M).of_nonneg_of_le
          (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
          fun k ↦ mul_le_mul_of_nonneg_right (hN k) (norm_nonneg _)).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right (hN k) (norm_nonneg _)) (hx'.mul_left M)
      _ = M * ∑' k, ‖x k‖ := tsum_mul_left

/-- Finite-subset form of the Knopp--Lorentz theorem for `(ℓ_1, ℓ_1)`. -/
theorem memMatrixClass_l1_l1_iff_finset (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ (N : Finset ℕ) (k : ℕ), ∑ n ∈ N, ‖A n k‖ ≤ M := by
  rw [memMatrixClass_l1_l1_iff]
  refine ⟨fun ⟨hcol, M, hM⟩ ↦
    ⟨M, fun N k ↦ ((hcol k).sum_le_tsum N fun _ _ ↦ norm_nonneg _).trans (hM k)⟩,
    fun ⟨M, hM⟩ ↦ ?_⟩
  have hcol (k : ℕ) : Summable fun n ↦ ‖A n k‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) fun N ↦ hM N k
  exact ⟨hcol, M, fun k ↦ le_of_tendsto (hcol k).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun r ↦ hM (Finset.range r) k)⟩

private lemma bv_eq_dom :
    ({x : ℕ → 𝕜 | MemBVSeq x}) = matrixDomain backDiffMatrix {x | MemL1Seq x} :=
  Set.ext memBVSeq_iff_mem_matrixDomain_backDiffMatrix

private lemma bs_eq_dom :
    ({x : ℕ → 𝕜 | MemBSSeq x}) = matrixDomain sumMatrix {x | MemLInftySeq x} :=
  Set.ext memBSSeq_iff_mem_matrixDomain_sumMatrix

private lemma cs_eq_dom :
    ({x : ℕ → 𝕜 | MemCSSeq x}) = matrixDomain sumMatrix {x | MemConvergentSeq x} :=
  Set.ext memCSSeq_iff_mem_matrixDomain_sumMatrix

private lemma c0s_eq_dom :
    ({x : ℕ → 𝕜 | MemC0SSeq x}) = matrixDomain sumMatrix {x | MemC0Seq x} :=
  Set.ext memC0SSeq_iff_mem_matrixDomain_sumMatrix

private lemma triDualMatrix_backDiffMatrix_apply (a : ℕ → 𝕜) (n k : ℕ) :
    triDualMatrix (backDiffMatrix : ℕ → ℕ → 𝕜) a n k =
      if k ≤ n then ∑ j ∈ Finset.Icc k n, a j else 0 := by
  by_cases hkn : k ≤ n
  · rw [triDualMatrix_apply_of_le _ a hkn, ite_eq_left hkn]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix, sumTriangleMatrix_apply,
        ite_eq_left (Finset.mem_Icc.1 hj).1, mul_one]
  · rw [triDualMatrix_apply_of_gt _ a (not_le.1 hkn), ite_eq_right hkn]

private lemma sum_Icc_eq_sub_sum_range (a : ℕ → 𝕜) {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n, a j =
      (∑ j ∈ Finset.range (n + 1), a j) - ∑ j ∈ Finset.range k, a j := by
  have hsplit := Finset.sum_range_add_sum_Ico a (Nat.le_succ_of_le hkn)
  rw [Ico_succ_eq_Icc] at hsplit; exact eq_sub_of_add_eq' hsplit

private lemma bdd_triDualMatrix_backDiffMatrix_of_memBSSeq {a : ℕ → 𝕜} (ha : MemBSSeq a) :
    ∃ M : ℝ, ∀ n k,
      ‖triDualMatrix (backDiffMatrix : ℕ → ℕ → 𝕜) a n k‖ ≤ M := by
  obtain ⟨C, hC⟩ := (memBSSeq_def a).1 ha
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  refine ⟨2 * C, fun n k ↦ ?_⟩
  rw [triDualMatrix_backDiffMatrix_apply]; split_ifs with hkn
  · rcases k.eq_zero_or_pos with rfl | hk
    · rw [Icc_zero_eq_range]; linarith [hC ⟨n, rfl⟩]
    · rw [sum_Icc_eq_sub_sum_range a hkn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      linarith [hC ⟨n, rfl⟩, hC ⟨m, rfl⟩,
        norm_sub_le (∑ j ∈ Finset.range (n + 1), a j) (∑ j ∈ Finset.range (m + 1), a j)]
  · simp only [norm_zero]; positivity

/-- The `α`-dual of `bv` is `ℓ_1`: `a ∈ bv^α ↔ MemL1Seq a`. -/
theorem mem_alphaDual_bv_iff (a : ℕ → 𝕜) :
    a ∈ alphaDual {x | MemBVSeq x} ↔ MemL1Seq a := by
  rw [bv_eq_dom, isTriangleMatrix_bvBackDiffMatrix.mem_alphaDual_matrixDomain_iff,
    triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix, memMatrixClass_l1_l1_iff]
  have hentry (n k : ℕ) :
      triMatrixMul (diagMatrix a) sumTriangleMatrix n k = if k ≤ n then a n else 0 := by
    rw [triMatrixMul_diagMatrix_left, sumTriangleMatrix_apply]; split_ifs <;> simp
  simp_rw [hentry]
  refine ⟨fun ⟨hcol, _⟩ ↦ by simpa [memL1Seq_def] using hcol 0, fun ha ↦ ?_⟩
  have ha' := (memL1Seq_def a).1 ha
  have hcol (k : ℕ) : Summable fun n ↦ ‖if k ≤ n then a n else 0‖ :=
    ha'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by split_ifs <;> simp [norm_nonneg]
  exact ⟨hcol, ∑' n, ‖a n‖, fun k ↦ (hcol k).tsum_le_tsum
    (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) ha'⟩

/-- The `β`-dual of `bv` is `cs`: `a ∈ bv^β ↔ MemCSSeq a`. -/
theorem mem_betaDual_bv_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemBVSeq x} ↔ MemCSSeq a := by
  have hset : {x : ℕ → 𝕜 | MemBVSeq x} = {x : ℕ → 𝕜 | MemBvSeq x} :=
    Set.ext memBVSeq_iff_memBvSeq
  rw [hset, betaDual_bv_eq_cs, Set.mem_ofPred_eq]

/-- The `γ`-dual of `bv` is `bs`: `a ∈ bv^γ ↔ MemBSSeq a`. -/
theorem mem_gammaDual_bv_iff (a : ℕ → 𝕜) :
    a ∈ gammaDual {x | MemBVSeq x} ↔ MemBSSeq a := by
  rw [bv_eq_dom, isTriangleMatrix_bvBackDiffMatrix.mem_gammaDual_matrixDomain_iff,
    memMatrixClass_l1_lInfty_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ (memBSSeq_def a).2 ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩,
    bdd_triDualMatrix_backDiffMatrix_of_memBSSeq⟩
  have h := hM n 0
  rwa [triDualMatrix_backDiffMatrix_apply, ite_eq_left (Nat.zero_le n), Icc_zero_eq_range] at h

private lemma triDualMatrix_sumMatrix_apply (a : ℕ → 𝕜) (n k : ℕ) :
    triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n k =
      if k < n then a k - a (k + 1) else if k = n then a n else 0 := by
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [triDualMatrix_apply_of_le _ a hlt.le, ite_eq_left hlt, triMatrixInv_sumMatrix]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Icc k n := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k))]; simp [sub_eq_add_neg]
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [backDiffMatrix_apply, ite_eq_right hj.1, ite_eq_right hj.2, mul_zero]
  · rw [triDualMatrix_apply_of_le _ a le_rfl, ite_eq_right (lt_irrefl k), ite_eq_left rfl,
      triMatrixInv_sumMatrix, Finset.Icc_self, Finset.sum_singleton]; simp
  · rw [triDualMatrix_apply_of_gt _ a hgt, ite_eq_right (not_lt.2 hgt.le), ite_eq_right hgt.ne']

private lemma summable_norm_triDualMatrix_sumMatrix (a : ℕ → 𝕜) (n : ℕ) :
    Summable fun k ↦ ‖triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n k‖ :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
    rw [triDualMatrix_apply_of_gt _ a (by simp only [Finset.mem_range, not_lt] at hk; omega),
      norm_zero]

private lemma hasBoundedRowL1_triDualMatrix_sumMatrix_iff (a : ℕ → 𝕜) :
    HasBoundedRowL1 (triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a) ↔ MemBVSeq a := by
  rw [hasBoundedRowL1_def, and_iff_right (summable_norm_triDualMatrix_sumMatrix a),
    memBVSeq_iff_summable_norm_sub]
  have hrow (n : ℕ) : ∑' k, ‖triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n k‖ =
      (∑ k ∈ Finset.range n, ‖a (k + 1) - a k‖) + ‖a n‖ := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [triDualMatrix_apply_of_gt _ a (by simp only [Finset.mem_range, not_lt] at hk; omega),
        norm_zero], Finset.sum_range_succ,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [triDualMatrix_sumMatrix_apply, ite_eq_left (Finset.mem_range.1 hk), norm_sub_rev],
      triDualMatrix_sumMatrix_apply, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
  simp_rw [hrow]; refine ⟨fun ⟨M, hM⟩ ↦ summable_of_sum_range_le (c := M)
    (fun _ ↦ norm_nonneg _) fun n ↦ by linarith [hM n, norm_nonneg (a n)], fun hsum ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    (memLInftySeq_def a).1 ((memBVSeq_iff_summable_norm_sub a).2 hsum).memLInftySeq
  exact ⟨(∑' k, ‖a (k + 1) - a k‖) + C, fun n ↦
    add_le_add (hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _) (hC ⟨n, rfl⟩)⟩

private lemma memConvergentSeq_col_triDualMatrix_sumMatrix (a : ℕ → 𝕜) (k : ℕ) :
    MemConvergentSeq fun n ↦ triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n k := by
  refine (memConvergentSeq_def _).2 ⟨a k - a (k + 1), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop k] with n hkn
  rw [triDualMatrix_sumMatrix_apply, ite_eq_left hkn]

private lemma sum_range_sub_succ (a : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k - a (k + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- The `γ`-dual of `bs` is `bv`: `a ∈ bs^γ ↔ MemBVSeq a`. -/
theorem mem_gammaDual_bs_iff (a : ℕ → 𝕜) :
    a ∈ gammaDual {x | MemBSSeq x} ↔ MemBVSeq a := by
  rw [bs_eq_dom, isTriangleMatrix_sumTriangleMatrix.mem_gammaDual_matrixDomain_iff,
    memMatrixClass_lInfty_lInfty_iff, hasBoundedRowL1_triDualMatrix_sumMatrix_iff]

/-- The `β`-dual of `c₀s` is `bv`: `a ∈ (c₀s)^β ↔ MemBVSeq a`. -/
theorem mem_betaDual_c0s_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemC0SSeq x} ↔ MemBVSeq a := by
  rw [c0s_eq_dom, isTriangleMatrix_sumTriangleMatrix.mem_betaDual_matrixDomain_iff,
    memMatrixClass_c0_c_iff, hasBoundedRowL1_triDualMatrix_sumMatrix_iff]
  exact and_iff_left (memConvergentSeq_col_triDualMatrix_sumMatrix a)

/-- The `β`-dual of `cs` is `bv`: `a ∈ cs^β ↔ MemBVSeq a`. -/
theorem mem_betaDual_cs_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemCSSeq x} ↔ MemBVSeq a := by
  rw [betaDual_cs_eq_bv, Set.mem_ofPred_eq, memBVSeq_iff_memBvSeq]

/-- The `β`-dual of `bs` is `bv₀ = bv ∩ c₀`: `a ∈ bs^β ↔ MemBV0Seq a`. -/
theorem mem_betaDual_bs_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemBSSeq x} ↔ MemBV0Seq a := by
  rw [bs_eq_dom, isTriangleMatrix_sumTriangleMatrix.mem_betaDual_matrixDomain_iff,
    memMatrixClass_lInfty_c_iff, memBV0Seq_def]
  have hdiff_sum {l : ℕ → 𝕜} (hl : Summable fun k ↦ ‖l k‖) (n : ℕ) :
      Summable fun k ↦ ‖triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n k - l k‖ :=
    ((summable_norm_triDualMatrix_sumMatrix a n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_sub_le _ _
  constructor
  · rintro ⟨_, l, hl, h0⟩
    have hl_eq (k : ℕ) : l k = a k - a (k + 1) := by
      refine tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm
        (fun n ↦ (hdiff_sum hl n).le_tsum k fun _ _ ↦ norm_nonneg _) h0)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop k] with n hkn
      rw [triDualMatrix_sumMatrix_apply, ite_eq_left hkn]
    refine ⟨(memBVSeq_iff_summable_norm_sub a).2
        (hl.congr fun k ↦ by rw [hl_eq k, norm_sub_rev]),
      (memC0Seq_def a).2
        (tendsto_add_atTop_iff_nat 1 |>.1 <| squeeze_zero_norm (fun n ↦ ?_) h0)⟩
    have hterm :
        ‖triDualMatrix (sumMatrix : ℕ → ℕ → 𝕜) a n n - l n‖ = ‖a (n + 1)‖ := by
      rw [hl_eq n, triDualMatrix_sumMatrix_apply, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
      exact congrArg norm (by ring)
    rw [← hterm]; exact (hdiff_sum hl n).le_tsum n fun _ _ ↦ norm_nonneg _
  · rintro ⟨hbv, hc0⟩; let l : ℕ → 𝕜 := fun k ↦ a k - a (k + 1)
    have hl :=
      ((memBVSeq_iff_summable_norm_sub a).1 hbv).congr fun k ↦ norm_sub_rev (a (k + 1)) _
    have han : Tendsto (fun n ↦ ‖a (n + 1)‖) atTop (𝓝 0) := by
      simpa using (((memC0Seq_def a).1 hc0).comp (tendsto_add_atTop_nat 1)).norm
    have hsum0 :
        Tendsto (fun n ↦ ‖a (n + 1)‖ + ∑' k, ‖l (k + (n + 1))‖) atTop (𝓝 0) := by
      simpa using han.add ((tendsto_sum_nat_add fun k ↦ ‖l k‖).comp (tendsto_add_atTop_nat 1))
    refine ⟨summable_norm_triDualMatrix_sumMatrix a, l, hl, hsum0.congr fun n ↦ ?_⟩
    rw [← (hdiff_sum hl n).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by
        rw [triDualMatrix_sumMatrix_apply, ite_eq_left (Finset.mem_range.1 hk)]; simp,
      zero_add, triDualMatrix_sumMatrix_apply, ite_eq_right (lt_irrefl n), ite_eq_left rfl,
      show ‖a n - l n‖ = ‖a (n + 1)‖ from congrArg norm (by dsimp only [l]; ring)]
    congr 1; exact (tsum_congr fun k ↦ by
      rw [triDualMatrix_apply_of_gt _ a (by omega), zero_sub, norm_neg]).symm

private lemma triMatrixMul_sumMatrix_left (A : ℕ → ℕ → 𝕜) (m k : ℕ) :
    triMatrixMul sumMatrix A m k = ∑ n ∈ Finset.range (m + 1), A n k := by
  rw [triMatrixMul_apply]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [sumMatrix_apply,
      ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hn)), one_mul]

/-- Characterization of `(ℓ_1, bs)`: uniformly bounded column prefix sums. -/
theorem memMatrixClass_l1_bs_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemBSSeq x} ↔
      ∃ M : ℝ, ∀ m k : ℕ, ‖∑ n ∈ Finset.range (m + 1), A n k‖ ≤ M := by
  rw [bs_eq_dom, isTriangleMatrix_sumTriangleMatrix.memMatrixClass_matrixDomain_iff,
    memMatrixClass_l1_lInfty_iff]; simp_rw [triMatrixMul_sumMatrix_left]

/-- Characterization of `(ℓ_1, cs)`: bounded column prefix sums and columns in `cs`. -/
theorem memMatrixClass_l1_cs_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemCSSeq x} ↔
      (∃ M : ℝ, ∀ m k : ℕ, ‖∑ n ∈ Finset.range (m + 1), A n k‖ ≤ M) ∧
        ∀ k, MemCSSeq fun n ↦ A n k := by
  rw [cs_eq_dom, isTriangleMatrix_sumTriangleMatrix.memMatrixClass_matrixDomain_iff,
    memMatrixClass_l1_c_iff]
  simp_rw [triMatrixMul_sumMatrix_left, memConvergentSeq_def, memCSSeq_def]

/-- Characterization of `(ℓ_1, c_0 s)`: bounded column prefix sums and columns in `c_0 s`. -/
theorem memMatrixClass_l1_c0s_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemC0SSeq x} ↔
      (∃ M : ℝ, ∀ m k : ℕ, ‖∑ n ∈ Finset.range (m + 1), A n k‖ ≤ M) ∧
        ∀ k, MemC0SSeq fun n ↦ A n k := by
  rw [c0s_eq_dom, isTriangleMatrix_sumTriangleMatrix.memMatrixClass_matrixDomain_iff,
    memMatrixClass_l1_c0_iff]
  simp_rw [triMatrixMul_sumMatrix_left, ← memC0SSeq_iff_memC0Seq_sum]

private lemma sum_abs_le_two_mul_of_subset {N : Finset ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ S ⊆ N, |∑ n ∈ S, f n| ≤ M) : ∑ n ∈ N, |f n| ≤ 2 * M := by
  rw [← Finset.sum_filter_add_sum_filter_not N (fun n ↦ 0 ≤ f n)]
  have hpos : ∑ n ∈ N.filter (fun n ↦ 0 ≤ f n), |f n| ≤ M := by
    rw [Finset.sum_congr rfl fun n hn ↦ abs_of_nonneg (Finset.mem_filter.1 hn).2]
    exact (le_abs_self _).trans (hf _ (Finset.filter_subset _ N))
  have hneg : ∑ n ∈ N.filter (fun n ↦ ¬0 ≤ f n), |f n| ≤ M := by
    have heq : ∑ n ∈ N.filter (fun n ↦ ¬0 ≤ f n), |f n| =
        -(∑ n ∈ N.filter (fun n ↦ ¬0 ≤ f n), f n) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n hn ↦ abs_of_neg (not_le.1 (Finset.mem_filter.1 hn).2)
    rw [heq]; exact (neg_le_abs _).trans (hf _ (Finset.filter_subset _ N))
  linarith

/-- Equivalence between uniform boundedness of `∑ n ∈ N, ‖∑ k ∈ K, A n k‖` and
`‖∑ n ∈ N, ∑ k ∈ K, A n k‖` over all finite subsets `N, K ⊆ ℕ`. -/
theorem exists_finset_sum_norm_sum_le_iff_norm_sum_sum_le (A : ℕ → ℕ → 𝕜) :
    (∃ M : ℝ, ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M) ↔
      ∃ M : ℝ, ∀ N K : Finset ℕ, ‖∑ n ∈ N, ∑ k ∈ K, A n k‖ ≤ M := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun N K ↦ (norm_sum_le _ _).trans (hM N K)⟩,
    fun ⟨M, hM⟩ ↦ ⟨4 * M, ?_⟩⟩
  intro N K; let z : ℕ → 𝕜 := fun n ↦ ∑ k ∈ K, A n k
  have hre : ∑ n ∈ N, |RCLike.re (z n)| ≤ 2 * M := sum_abs_le_two_mul_of_subset fun S _ ↦ by
    rw [← map_sum RCLike.re]; exact (RCLike.abs_re_le_norm _).trans (hM S K)
  have him : ∑ n ∈ N, |RCLike.im (z n)| ≤ 2 * M := sum_abs_le_two_mul_of_subset fun S _ ↦ by
    rw [← map_sum RCLike.im]; exact (RCLike.abs_im_le_norm _).trans (hM S K)
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  have hle : ∑ n ∈ N, ‖z n‖ ≤ ∑ n ∈ N, (|RCLike.re (z n)| + |RCLike.im (z n)|) :=
    Finset.sum_le_sum fun n _ ↦ by
      conv_lhs => rw [← RCLike.re_add_im (z n)]
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hI)
  rw [Finset.sum_add_distrib] at hle; linarith

private lemma sum_mul_eq_sum_sub_mul_sumMatrix (a x : ℕ → 𝕜) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), a k * x k =
      (∑ k ∈ Finset.range m, (a k - a (k + 1)) * matrixTransform sumMatrix x k) +
        a m * matrixTransform sumMatrix x m := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_zero, zero_add, matrixTransform_sumMatrix_apply,
      Finset.sum_range_one]
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    rw [ih, Finset.sum_range_succ,
      show x (m + 1) = matrixTransform sumMatrix x (m + 1) - matrixTransform sumMatrix x m by
        rw [← matrixTransform_bvBackDiffMatrix_succ,
          matrixTransform_bvBackDiffMatrix_sumTriangleMatrix]]
    ring

private lemma tendsto_mul_zero_of_memLInftySeq_of_memC0Seq {u v : ℕ → 𝕜}
    (hu : MemLInftySeq u) (hv : MemC0Seq v) : Tendsto (fun m ↦ u m * v m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (memLInftySeq_def u).1 hu
  refine squeeze_zero_norm (fun m ↦ ?_)
    (by simpa using (((memC0Seq_def v).1 hv).norm).const_mul C)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ⟨m, rfl⟩) (norm_nonneg _)

private lemma matrixTransform_eq_sub_sumMatrix {A : ℕ → ℕ → 𝕜} {x : ℕ → 𝕜}
    (hB : ∀ n, MemCSSeq fun k ↦ (A n k - A n (k + 1)) * matrixTransform sumMatrix x k)
    (hbnd : ∀ n, Tendsto (fun m ↦ A n m * matrixTransform sumMatrix x m) atTop (𝓝 0)) :
    matrixTransform A x =
      matrixTransform (fun n k ↦ A n k - A n (k + 1)) (matrixTransform sumMatrix x) :=
  funext fun n ↦ by
    rw [matrixTransform_apply, matrixTransform_apply]
    have h2 := (hB n).tendsto_sum_seriesLim.add ((hbnd n).comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h2; refine seriesLim_eq_of_tendsto ?_; rw [← tendsto_add_atTop_iff_nat 1]
    exact h2.congr fun m ↦ (sum_mul_eq_sum_sub_mul_sumMatrix (A n) x (m + 1)).symm

/-- **Stieglitz--Tietz characterization of `(c_0 s, ℓ_1)`**. -/
theorem memMatrixClass_c0s_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0SSeq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ N K : Finset ℕ,
        ‖∑ n ∈ N, ∑ k ∈ K, (A n k - A n (k + 1))‖ ≤ M := by
  let B : ℕ → ℕ → 𝕜 := fun n k ↦ A n k - A n (k + 1)
  rw [← exists_finset_sum_norm_sum_le_iff_norm_sum_sum_le B, ← memMatrixClass_c0_l1_iff B]
  constructor
  · intro hA; have hA' := memMatrixClass_iff.1 hA
    have hbv (n : ℕ) : MemBVSeq (A n) := (mem_betaDual_c0s_iff (A n)).1 (hA'.1 n)
    have hBrow (n : ℕ) : B n ∈ betaDual {y | MemC0Seq y} := (mem_betaDual_c0_iff (B n)).2
      (((memBVSeq_iff_summable_norm_sub (A n)).1 (hbv n)).congr fun _ ↦ norm_sub_rev _ _)
    refine memMatrixClass_iff.2 ⟨hBrow, fun y hy ↦ ?_⟩
    let x := matrixTransform bvBackDiffMatrix y
    have hy_sum : matrixTransform sumTriangleMatrix x = y :=
      matrixTransform_sumTriangleMatrix_bvBackDiffMatrix y
    have heq := matrixTransform_eq_sub_sumMatrix (A := A) (x := x)
      (fun n ↦ by rw [hy_sum]; exact mem_betaDual_iff.1 (hBrow n) y hy) fun n ↦ by
        rw [hy_sum]; exact tendsto_mul_zero_of_memLInftySeq_of_memC0Seq (hbv n).memLInftySeq hy
    rw [hy_sum] at heq; rw [← heq]
    exact hA'.2 x ((memC0SSeq_iff_mem_matrixDomain_sumMatrix x).2
      (mem_matrixDomain_iff.2
        ⟨isLowerTriangularMatrix_sumTriangleMatrix.memCSSeq_mul x, hy_sum.symm ▸ hy⟩))
  · intro hB; have hB' := memMatrixClass_iff.1 hB
    have hbv (n : ℕ) : MemBVSeq (A n) := (memBVSeq_iff_summable_norm_sub (A n)).2
      (((mem_betaDual_c0_iff (B n)).1 (hB'.1 n)).congr fun _ ↦ norm_sub_rev _ _)
    refine memMatrixClass_iff.2
      ⟨fun n ↦ (mem_betaDual_c0s_iff (A n)).2 (hbv n), fun x hx ↦ ?_⟩
    have hy : matrixTransform sumMatrix x ∈ {z | MemC0Seq z} :=
      (mem_matrixDomain_iff.1 ((memC0SSeq_iff_mem_matrixDomain_sumMatrix x).1 hx)).2
    rw [matrixTransform_eq_sub_sumMatrix (fun n ↦ mem_betaDual_iff.1 (hB'.1 n) _ hy)
      (fun n ↦ tendsto_mul_zero_of_memLInftySeq_of_memC0Seq (hbv n).memLInftySeq hy)]
    exact hB'.2 _ hy

/-- **Stieglitz--Tietz characterization of `(bs, ℓ_1)`**. -/
theorem memMatrixClass_bs_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemBSSeq x} {x | MemL1Seq x} ↔ (∀ n, MemC0Seq (A n)) ∧
      ∃ M : ℝ, ∀ N K : Finset ℕ,
        ‖∑ n ∈ N, ∑ k ∈ K, (A n k - A n (k + 1))‖ ≤ M := by
  let B : ℕ → ℕ → 𝕜 := fun n k ↦ A n k - A n (k + 1)
  constructor
  · intro hA; have hA' := memMatrixClass_iff.1 hA
    have hsub : ({x : ℕ → 𝕜 | MemC0SSeq x}) ⊆ {x | MemBSSeq x} := fun _ hx ↦
      PaperLib.SequenceSpace.MemCSSeq.memBSSeq hx.memCSSeq
    exact ⟨fun n ↦ ((memBV0Seq_def (A n)).1 ((mem_betaDual_bs_iff (A n)).1 (hA'.1 n))).2,
      (memMatrixClass_c0s_l1_iff A).1 (memMatrixClass_iff.2
        ⟨fun n ↦ betaDual_antitone hsub (hA'.1 n), fun x hx ↦ hA'.2 x (hsub hx)⟩)⟩
  · rintro ⟨hc0, hbound⟩
    have hB' := memMatrixClass_iff.1 ((memMatrixClass_lInfty_l1_iff B).2
      ((exists_finset_sum_norm_sum_le_iff_norm_sum_sum_le B).2 hbound))
    have hbv0 (n : ℕ) : MemBV0Seq (A n) := (memBV0Seq_def (A n)).2
      ⟨(memBVSeq_iff_summable_norm_sub (A n)).2
        (((mem_betaDual_lInfty_iff (B n)).1 (hB'.1 n)).congr fun _ ↦ norm_sub_rev _ _), hc0 n⟩
    refine memMatrixClass_iff.2
      ⟨fun n ↦ (mem_betaDual_bs_iff (A n)).2 (hbv0 n), fun x hx ↦ ?_⟩
    have hy : matrixTransform sumMatrix x ∈ {z | MemLInftySeq z} :=
      (mem_matrixDomain_iff.1 ((memBSSeq_iff_mem_matrixDomain_sumMatrix x).1 hx)).2
    rw [matrixTransform_eq_sub_sumMatrix (fun n ↦ mem_betaDual_iff.1 (hB'.1 n) _ hy) fun n ↦ by
      simpa only [mul_comm (A n _)] using tendsto_mul_zero_of_memLInftySeq_of_memC0Seq hy (hc0 n)]
    exact hB'.2 _ hy

private lemma sum_mul_sub_succ_eq_sum_backDiff (a r : ℕ → 𝕜) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), a k * (r k - r (k + 1)) =
      (∑ k ∈ Finset.range (m + 1), matrixTransform backDiffMatrix a k * r k) -
        a m * r (m + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, matrixTransform_bvBackDiffMatrix_zero]
    ring
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ, matrixTransform_bvBackDiffMatrix_succ]
    rw [ih]; ring

private lemma seriesLim_mul_sub_succ_eq {a r : ℕ → 𝕜} (ha : MemBVSeq a) (hr : MemC0Seq r) :
    seriesLim (fun k ↦ a k * (r k - r (k + 1))) =
      seriesLim (fun k ↦ matrixTransform backDiffMatrix a k * r k) := by
  have hC : MemCSSeq fun k ↦ matrixTransform backDiffMatrix a k * r k :=
    mem_betaDual_iff.1
      ((mem_betaDual_c0_iff _).2 ((memL1Seq_def _).1 ((memBVSeq_def a).1 ha))) r hr
  have hbnd : Tendsto (fun m ↦ a m * r (m + 1)) atTop (𝓝 0) :=
    tendsto_mul_zero_of_memLInftySeq_of_memC0Seq ha.memLInftySeq
      ((memC0Seq_def _).2 (((memC0Seq_def r).1 hr).comp (tendsto_add_atTop_nat 1)))
  have h1 := hC.tendsto_sum_seriesLim.sub hbnd; rw [sub_zero] at h1
  exact seriesLim_eq_of_tendsto (h1.congr fun m ↦ (sum_mul_sub_succ_eq_sum_backDiff a r m).symm)

/-- **Stieglitz--Tietz characterization of `(cs, ℓ_1)`**. -/
theorem memMatrixClass_cs_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemCSSeq x} {x | MemL1Seq x} ↔ ∃ M : ℝ, ∀ N K : Finset ℕ,
      ‖∑ n ∈ N, ∑ k ∈ K, matrixTransform backDiffMatrix (A n) k‖ ≤ M := by
  let C : ℕ → ℕ → 𝕜 := fun n k ↦ matrixTransform backDiffMatrix (A n) k
  rw [← exists_finset_sum_norm_sum_le_iff_norm_sum_sum_le C, ← memMatrixClass_c0_l1_iff C]
  constructor
  · intro hA; have hA' := memMatrixClass_iff.1 hA
    have hbv (n : ℕ) : MemBVSeq (A n) := (mem_betaDual_cs_iff (A n)).1 (hA'.1 n)
    refine memMatrixClass_iff.2
      ⟨fun n ↦ (mem_betaDual_c0_iff (C n)).2
        ((memL1Seq_def _).1 ((memBVSeq_def (A n)).1 (hbv n))), fun r hr ↦ ?_⟩
    let x : ℕ → 𝕜 := fun k ↦ r k - r (k + 1)
    have hlim := tendsto_const_nhds (x := r 0).sub
      (((memC0Seq_def r).1 hr).comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at hlim
    have heq : matrixTransform C r = matrixTransform A x := funext fun n ↦ by
      rw [matrixTransform_apply, matrixTransform_apply]
      exact (seriesLim_mul_sub_succ_eq (hbv n) hr).symm
    rw [heq]; exact hA'.2 x ((memCSSeq_def x).2
      ⟨r 0, hlim.congr fun m ↦ (sum_range_sub_succ r (m + 1)).symm⟩)
  · intro hC; have hC' := memMatrixClass_iff.1 hC
    have hbv (n : ℕ) : MemBVSeq (A n) :=
      (memBVSeq_def (A n)).2 ((memL1Seq_def _).2 ((mem_betaDual_c0_iff (C n)).1 (hC'.1 n)))
    refine memMatrixClass_iff.2
      ⟨fun n ↦ (mem_betaDual_cs_iff (A n)).2 (hbv n), fun x hx ↦ ?_⟩
    let r : ℕ → 𝕜 :=
      fun | 0 => seriesLim x | k + 1 => seriesLim x - ∑ j ∈ Finset.range (k + 1), x j
    have hr : r ∈ {z | MemC0Seq z} := by
      rw [Set.mem_ofPred_eq, memC0Seq_def, ← tendsto_add_atTop_iff_nat 1]
      have hlim := (tendsto_const_nhds (x := seriesLim x)).sub hx.tendsto_sum_seriesLim
      rwa [sub_self] at hlim
    have hxr (k : ℕ) : x k = r k - r (k + 1) := by
      cases k with | zero => simp [r] | succ k => simp only [r, Finset.sum_range_succ]; ring
    have heq : matrixTransform A x = matrixTransform C r := funext fun n ↦ by
      rw [matrixTransform_apply, matrixTransform_apply,
        show (fun k ↦ A n k * x k) = fun k ↦ A n k * (r k - r (k + 1)) from
          funext fun k ↦ by rw [hxr k]]
      exact seriesLim_mul_sub_succ_eq (hbv n) hr
    rw [heq]; exact hC'.2 r hr

/-- Explicit conditional entry form of the Stieglitz--Tietz characterization of `(cs, ℓ_1)`. -/
theorem memMatrixClass_cs_l1_iff_ite (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemCSSeq x} {x | MemL1Seq x} ↔ ∃ M : ℝ, ∀ N K : Finset ℕ,
      ‖∑ n ∈ N, ∑ k ∈ K, (if k = 0 then A n 0 else A n k - A n (k - 1))‖ ≤ M := by
  rw [memMatrixClass_cs_l1_iff]
  have hentry (n k : ℕ) : matrixTransform backDiffMatrix (A n) k =
      if k = 0 then A n 0 else A n k - A n (k - 1) := by
    cases k with
    | zero => rw [matrixTransform_bvBackDiffMatrix_zero, ite_eq_left rfl]
    | succ m =>
      rw [matrixTransform_bvBackDiffMatrix_succ, ite_eq_right (Nat.succ_ne_zero m),
        Nat.add_sub_cancel]
  simp_rw [hentry]

end ClassicalSeriesDualsAndMatrixClasses
end SequenceSpace
