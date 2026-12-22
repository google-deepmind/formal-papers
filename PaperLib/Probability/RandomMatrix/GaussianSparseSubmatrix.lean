module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Set.Card

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianNormMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sparse Submatrix Spectral Norms of Gaussian Random Matrices

This module defines the `s`-sparse column-submatrix Euclidean operator norm
`Matrix.sparseSubmatrixOpNorm`, proves its deterministic norm, submatrix, diagonal-mask, and
`1`-Lipschitz Frobenius properties, establishes Sudakov–Fernique Gaussian expectation bounds via
cutoff tail integration, and derives Gaussian Lipschitz concentration tails.

## References

* Dave Van Veen, Ajil Jalal, Mahdi Soltanolkotabi, Eric Price, Sriram Vishwanath, et al.,
  *Compressed Sensing with Deep Image Prior and Learned Regularization*, arXiv:1806.06438 (2018)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. Sparse column-submatrix operator norm -/

section SparseSubmatrixOpNorm

/-- The `s`-sparse column-submatrix Euclidean operator norm of a real matrix `V`, defined as the
maximum Euclidean operator norm over all column subsets `S` of cardinality at most `s`. -/
def sparseSubmatrixOpNorm {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (s : ℕ) : ℝ :=
  (Finset.univ.filter fun S : Finset d ↦ S.card ≤ s).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    fun S ↦ ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `Matrix.sparseSubmatrixOpNorm`. -/
theorem sparseSubmatrixOpNorm_def {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (s : ℕ) :
    sparseSubmatrixOpNorm V s = (Finset.univ.filter fun S : Finset d ↦ S.card ≤ s).sup'
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      fun S ↦ ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖ := by
  rfl

/-- Every sparse submatrix operator norm is nonnegative. -/
theorem sparseSubmatrixOpNorm_nonneg {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (s : ℕ) : 0 ≤ sparseSubmatrixOpNorm V s := by
  rw [sparseSubmatrixOpNorm_def]; exact (norm_nonneg _).trans (Finset.le_sup' (f := fun S :
    Finset d ↦ ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩))

/-- Any column submatrix of cardinality at most `s` has Euclidean operator norm at most
`Matrix.sparseSubmatrixOpNorm V s`. -/
theorem opNorm_submatrix_le_sparseSubmatrixOpNorm {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (V : Matrix m d ℝ) {s : ℕ} {S : Finset d} (hS : S.card ≤ s) :
    ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖ ≤
      sparseSubmatrixOpNorm V s := by
  rw [sparseSubmatrixOpNorm_def]; exact Finset.le_sup' (f := fun T : Finset d ↦
    ‖(V.submatrix id (fun j : T ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- For `s = 0`, the sparse submatrix operator norm vanishes identically. -/
@[simp] theorem sparseSubmatrixOpNorm_zero {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) : sparseSubmatrixOpNorm V 0 = 0 := by
  refine le_antisymm ?_ (sparseSubmatrixOpNorm_nonneg V 0)
  rw [sparseSubmatrixOpNorm_def]; refine Finset.sup'_le _ _ fun S hS ↦ ?_
  have hSe : S = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hS).2)
  subst hSe
  rw [show (V.submatrix id (fun j : (∅ : Finset d) ↦ j.val)).toEuclideanLin.toContinuousLinearMap =
    0 by ext v i; rw [Subsingleton.elim v 0, map_zero, zero_apply], norm_zero]

/-- The sparse submatrix operator norm of the zero matrix vanishes. -/
@[simp] theorem sparseSubmatrixOpNorm_zero_matrix {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (s : ℕ) : sparseSubmatrixOpNorm (0 : Matrix m d ℝ) s = 0 := by
  refine le_antisymm ?_ (sparseSubmatrixOpNorm_nonneg 0 s)
  rw [sparseSubmatrixOpNorm_def]; refine Finset.sup'_le _ _ fun S _ ↦ ?_
  rw [show (0 : Matrix m d ℝ).submatrix id (fun j : S ↦ j.val) = 0 from rfl,
    map_zero, map_zero, norm_zero]

/-- Negating a matrix leaves its sparse submatrix operator norm unchanged. -/
@[simp] theorem sparseSubmatrixOpNorm_neg {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (s : ℕ) : sparseSubmatrixOpNorm (-V) s = sparseSubmatrixOpNorm V s := by
  simp only [sparseSubmatrixOpNorm_def]; congr 1; funext S
  rw [show (-V).submatrix id (fun j : S ↦ j.val) = -(V.submatrix id (fun j : S ↦ j.val)) from rfl,
    map_neg, map_neg, norm_neg]

/-- Scaling a matrix by `c : ℝ` scales its sparse submatrix operator norm by `|c|`. -/
@[simp] theorem sparseSubmatrixOpNorm_smul {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (c : ℝ) (V : Matrix m d ℝ) (s : ℕ) :
    sparseSubmatrixOpNorm (c • V) s = |c| * sparseSubmatrixOpNorm V s := by
  let ℱ := Finset.univ.filter fun S : Finset d ↦ S.card ≤ s
  have hℱ : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hn (S : Finset d) : ‖((c • V).submatrix id
      (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖ =
      |c| * ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [show (c • V).submatrix id (fun j : S ↦ j.val) = c • V.submatrix id (fun j : S ↦ j.val)
      from rfl, map_smul, map_smul, norm_smul, Real.norm_eq_abs]
  simp only [sparseSubmatrixOpNorm_def, hn]
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup' hℱ fun T : Finset d ↦
    ‖(V.submatrix id (fun j : T ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖
  refine le_antisymm (Finset.sup'_le hℱ _ fun T hT ↦ mul_le_mul_of_nonneg_left (Finset.le_sup'
    (f := fun U : Finset d ↦ ‖(V.submatrix id
      (fun j : U ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖) hT) (abs_nonneg c)) ?_
  rw [heq]; exact Finset.le_sup' (f := fun U : Finset d ↦
    |c| * ‖(V.submatrix id (fun j : U ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖) hS

/-- Triangle inequality for the sparse submatrix operator norm. -/
theorem sparseSubmatrixOpNorm_add_le {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V W : Matrix m d ℝ) (s : ℕ) :
    sparseSubmatrixOpNorm (V + W) s ≤ sparseSubmatrixOpNorm V s + sparseSubmatrixOpNorm W s := by
  rw [sparseSubmatrixOpNorm_def]; refine Finset.sup'_le _ _ fun S hS ↦ ?_
  rw [show (V + W).submatrix id (fun j : S ↦ j.val) = V.submatrix id (fun j : S ↦ j.val) +
    W.submatrix id (fun j : S ↦ j.val) from rfl, map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_submatrix_le_sparseSubmatrixOpNorm V
    (Finset.mem_filter.mp hS).2) (opNorm_submatrix_le_sparseSubmatrixOpNorm W
    (Finset.mem_filter.mp hS).2))

/-- Monotonicity of `Matrix.sparseSubmatrixOpNorm` in the sparsity level `s`. -/
theorem sparseSubmatrixOpNorm_mono {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseSubmatrixOpNorm V s₁ ≤ sparseSubmatrixOpNorm V s₂ := by
  rw [sparseSubmatrixOpNorm_def]; exact Finset.sup'_le _ _ fun _ hS ↦
    opNorm_submatrix_le_sparseSubmatrixOpNorm V ((Finset.mem_filter.mp hS).2.trans hs)

private lemma opNorm_submatrix_le_of_equiv {m ι κ : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {d : Type*} (V : Matrix m d ℝ) (f : ι → d) (g : κ → d)
    (e : ι ≃ κ) (he : ∀ i, g (e i) = f i) :
    ‖(V.submatrix id f).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(V.submatrix id g).toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k ↦ v.ofLp (e.symm k)
  have hw : ‖w‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simpa [w] using Fintype.sum_equiv e.symm _ (fun i ↦ v.ofLp i ^ 2) fun _ ↦ rfl
  have hvec : (V.submatrix id f).toEuclideanLin v = (V.submatrix id g).toEuclideanLin w := by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, w]; exact Fintype.sum_equiv e _ _ fun a ↦ by simp [he a]
  change ‖(V.submatrix id f).toEuclideanLin v‖ ≤ _; rw [hvec, ← hw]
  exact (V.submatrix id g).toEuclideanLin.toContinuousLinearMap.le_opNorm w

/-- Any injective column indexing `f : ι → d` of size at most `s` has Euclidean operator norm at
most `Matrix.sparseSubmatrixOpNorm V s`. -/
theorem opNorm_submatrix_of_injective_le_sparseSubmatrixOpNorm {m d ι : Type*} [Fintype m]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (V : Matrix m d ℝ) {s : ℕ}
    {f : ι → d} (hf : Function.Injective f) (hcard : Fintype.card ι ≤ s) :
    ‖(V.submatrix id f).toEuclideanLin.toContinuousLinearMap‖ ≤ sparseSubmatrixOpNorm V s := by
  let S : Finset d := Finset.univ.image f
  have hS : S.card ≤ s := by rwa [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let e : ι ≃ S :=
    { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      invFun := fun j ↦ Classical.choose (Finset.mem_image.mp j.property)
      left_inv := fun i ↦ hf (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
      right_inv := fun j ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp j.property)).2 }
  exact (opNorm_submatrix_le_of_equiv V f (fun j : S ↦ j.val) e fun _ ↦ rfl).trans
    (opNorm_submatrix_le_sparseSubmatrixOpNorm V hS)

private lemma opNorm_submatrix_le_opNorm {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (S : Finset d) :
    ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖V.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  let v : EuclideanSpace ℝ d := WithLp.toLp 2 fun j ↦ if hj : j ∈ S then w.ofLp ⟨j, hj⟩ else 0
  have hv : ‖v‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ S)
        fun j _ hj ↦ by simp [v, hj], ← Finset.sum_coe_sort S fun j ↦ v.ofLp j ^ 2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.property]
  have hvec : (V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin w = V.toEuclideanLin v := by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq]; rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [v, hj],
      ← Finset.sum_coe_sort S fun j ↦ V i j * v.ofLp j]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.property]
  change ‖(V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin w‖ ≤ _; rw [hvec, ← hv]
  exact V.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- The sparse submatrix operator norm is always at most the full Euclidean operator norm. -/
theorem sparseSubmatrixOpNorm_le_opNorm {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (V : Matrix m d ℝ) (s : ℕ) :
    sparseSubmatrixOpNorm V s ≤ ‖V.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [sparseSubmatrixOpNorm_def]; exact Finset.sup'_le _ _ fun S _ ↦ opNorm_submatrix_le_opNorm V S

/-- When `Fintype.card d ≤ s`, `Matrix.sparseSubmatrixOpNorm V s` equals the full Euclidean
operator norm of `V`. -/
theorem sparseSubmatrixOpNorm_eq_opNorm_of_card_le {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (V : Matrix m d ℝ) {s : ℕ} (hds : Fintype.card d ≤ s) :
    sparseSubmatrixOpNorm V s = ‖V.toEuclideanLin.toContinuousLinearMap‖ := by
  refine le_antisymm (sparseSubmatrixOpNorm_le_opNorm V s) ?_
  let e : d ≃ (Finset.univ : Finset d) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, fun j ↦ j.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (opNorm_submatrix_le_of_equiv V id (fun j : (Finset.univ : Finset d) ↦ j.val) e
    fun _ ↦ rfl).trans (opNorm_submatrix_le_sparseSubmatrixOpNorm V (S := Finset.univ)
      (by simpa [Finset.card_univ] using hds))

/-- Masking a matrix on the right by a diagonal vector supported on at most `s` coordinates with
entries bounded by `1` in absolute value yields Euclidean operator norm at most
`Matrix.sparseSubmatrixOpNorm V s`. -/
theorem opNorm_mul_diagonal_le_sparseSubmatrixOpNorm {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (V : Matrix m d ℝ) (mask : d → ℝ) {s : ℕ}
    (hsupp : {j | mask j ≠ 0}.ncard ≤ s) (hmask : ∀ j, |mask j| ≤ 1) :
    ‖(V * Matrix.diagonal mask).toEuclideanLin.toContinuousLinearMap‖ ≤
      sparseSubmatrixOpNorm V s := by
  classical
  let S : Finset d := (Set.toFinite {j | mask j ≠ 0}).toFinset
  have hS : S.card ≤ s := by simpa [S, Set.ncard_eq_toFinset_card'] using hsupp
  refine ContinuousLinearMap.opNorm_le_bound _ (sparseSubmatrixOpNorm_nonneg V s) fun v ↦ ?_
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S ↦ mask j.val * v.ofLp j.val
  have hw : ‖w‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : S, w.ofLp j ^ 2 ≤ ∑ j : S, v.ofLp j.val ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have h1 : mask j.val ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hmask j.val)]
          dsimp [w]; nlinarith [sq_nonneg (v.ofLp j.val)]
      _ = ∑ j ∈ S, v.ofLp j ^ 2 := Finset.sum_coe_sort S fun j ↦ v.ofLp j ^ 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ sq_nonneg _
  have hvec : (V * Matrix.diagonal mask).toEuclideanLin v =
      (V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin w := by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_diagonal,
      Matrix.submatrix_apply, id_eq, w]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        have hj0 : mask j = 0 := by by_contra h; exact hj ((Set.Finite.mem_toFinset _).mpr h)
        simp [hj0], ← Finset.sum_coe_sort S fun j ↦ V i j * mask j * v.ofLp j]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(V * Matrix.diagonal mask).toEuclideanLin v‖ ≤ _; rw [hvec]
  exact ((V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap.le_opNorm
    w).trans (mul_le_mul (opNorm_submatrix_le_sparseSubmatrixOpNorm V hS) hw (norm_nonneg w)
    (sparseSubmatrixOpNorm_nonneg V s))

private lemma opNorm_toEuclideanLin_le_sqrt_sum_sq {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (A : Matrix m d ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (∑ i : m, ∑ j : d, A i j ^ 2) := by
  have hnn : 0 ≤ ∑ i : m, ∑ j : d, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖A.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
      (∑ i : m, ∑ j : d, A i j ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (A *ᵥ v.ofLp) i ^ 2 ≤ (∑ j : d, A i j ^ 2) * ∑ j : d, v.ofLp j ^ 2
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) fun j ↦ v.ofLp j
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)] at hrt

/-- As a function on `EuclideanSpace ℝ (m × d)`, `Matrix.sparseSubmatrixOpNorm` is
`1`-Lipschitz. -/
theorem lipschitzWith_sparseSubmatrixOpNorm {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (s : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (m × d) ↦
      sparseSubmatrixOpNorm (Matrix.of fun i j ↦ x.ofLp (i, j)) s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let X : Matrix m d ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let Y : Matrix m d ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have h1 : sparseSubmatrixOpNorm X s ≤
      sparseSubmatrixOpNorm Y s + sparseSubmatrixOpNorm (X - Y) s := by
    conv_lhs => rw [show X = Y + (X - Y) from (add_sub_cancel Y X).symm]
    exact sparseSubmatrixOpNorm_add_le Y (X - Y) s
  have h2 : sparseSubmatrixOpNorm Y s ≤
      sparseSubmatrixOpNorm X s + sparseSubmatrixOpNorm (X - Y) s := by
    conv_lhs => rw [show Y = X + (-(X - Y)) by abel]
    exact (sparseSubmatrixOpNorm_add_le X (-(X - Y)) s).trans_eq
      (by rw [sparseSubmatrixOpNorm_neg])
  have hfrob : Real.sqrt (∑ i : m, ∑ j : d, (X - Y) i j ^ 2) = dist x y := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp [X, Y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans ((sparseSubmatrixOpNorm_le_opNorm
    (X - Y) s).trans ((opNorm_toEuclideanLin_le_sqrt_sum_sq (X - Y)).trans_eq hfrob))

end SparseSubmatrixOpNorm

end Matrix

namespace ProbabilityTheory

/-! ### 2. Gaussian expectation bounds via Sudakov–Fernique and cutoff tail integration -/

section ExpectationBounds

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at h; exact h.symm

private lemma integral_max_sq_sub_sq_zero_gaussianReal_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ z : ℝ, max (z ^ 2 - T ^ 2) 0 ∂gaussianReal 0 1 ≤
      Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2) := by
  have hTpos : 0 < T := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun z : ℝ ↦ gaussianPDFReal 0 1 z • max (z ^ 2 - T ^ 2) 0) = fun z ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0) from
      funext fun z ↦ by simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
        smul_eq_mul, mul_assoc], integral_const_mul]
  have hsymm : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0 =
      2 * ∫ z in Set.Ioi T, Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0 := by
    have hcomp : (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0) =
        fun z ↦ (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2) * max (y ^ 2 - T ^ 2) 0) |z| :=
      funext fun z ↦ by simp [sq_abs]
    conv_lhs =>
      rw [hcomp,
        integral_comp_abs (f := fun y : ℝ ↦ Real.exp (-y ^ 2 / 2) * max (y ^ 2 - T ^ 2) 0)]
    congr 1
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun y : ℝ ↦ Real.exp (-y ^ 2 / 2) * max (y ^ 2 - T ^ 2) 0)
      measurableSet_Ioi (Set.Ioi_subset_Ioi hTpos.le) fun z hz ↦ by
        simp [max_eq_right (sub_nonpos.mpr
          (pow_le_pow_left₀ (Set.mem_Ioi.mp hz.1).le (not_lt.mp hz.2) 2))]
  let F : ℝ → ℝ := fun z ↦ -z * Real.exp (-z ^ 2 / 2)
  have hderiv (z : ℝ) : HasDerivAt F ((z ^ 2 - 1) * Real.exp (-z ^ 2 / 2)) z := by
    have h2 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-z) z :=
      ((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by ring)
    change HasDerivAt (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / 2)) _ z
    exact ((hasDerivAt_id z).neg.mul ((Real.hasDerivAt_exp _).comp z h2)).congr_deriv
      (by simp only [Function.comp_def, Pi.neg_apply, id_eq]; ring)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hle : ∀ᶠ z in Filter.atTop, -(2 / z) ≤ F z ∧ F z ≤ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz1
      have hinv : Real.exp (-z ^ 2 / 2) ≤ (z ^ 2 / 2)⁻¹ := by
        rw [neg_div, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (z ^ 2 / 2)])
      have hb : z * Real.exp (-z ^ 2 / 2) ≤ 2 / z :=
        (mul_le_mul_of_nonneg_left hinv (by linarith)).trans_eq (by field_simp)
      exact ⟨by dsimp [F]; linarith, mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.exp_pos _).le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Filter.tendsto_id).neg)
      tendsto_const_nhds (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
  have hnn : ∀ z ∈ Set.Ioi T, 0 ≤ (z ^ 2 - 1) * Real.exp (-z ^ 2 / 2) := fun z hz ↦
    mul_nonneg (by nlinarith [hT.trans (Set.mem_Ioi.mp hz).le]) (Real.exp_pos _).le
  have hint_r := integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hderiv z) hnn htend
  have hpt : ∀ z ∈ Set.Ioi T,
      Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0 ≤ (z ^ 2 - 1) * Real.exp (-z ^ 2 / 2) :=
    fun z hz ↦ by
      rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hTpos.le (Set.mem_Ioi.mp hz).le 2)),
        mul_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hint_le : ∫ z in Set.Ioi T, Real.exp (-z ^ 2 / 2) * max (z ^ 2 - T ^ 2) 0 ≤
      T * Real.exp (-T ^ 2 / 2) :=
    (setIntegral_mono_on (hint_r.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
          exact hpt z hz)) hint_r measurableSet_Ioi hpt).trans_eq (by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ ↦ hderiv z) hnn htend]; dsimp [F]; ring)
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    have hp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [← div_eq_inv_mul, div_eq_iff hp.ne']; conv_lhs => rw [← Real.sqrt_sq zero_le_two]
    rw [show (2 : ℝ) ^ 2 = (2 / Real.pi) * (2 * Real.pi) by field_simp,
      Real.sqrt_mul (by positivity)]
  rw [hsymm, ← mul_assoc, hconst, mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)

private lemma gordon_chevet_sq_sub_le {r k : ℕ} (x₁ x₂ : Fin r → ℝ) (y₁ y₂ : Fin k → ℝ) :
    ∑ q : Fin r × Fin k, (x₁ q.1 * y₁ q.2 - x₂ q.1 * y₂ q.2) ^ 2 ≤
      ∑ s : Fin r ⊕ Fin k,
        (Sum.elim (fun a ↦ ‖WithLp.toLp 2 y₁‖ * x₁ a)
            (fun b ↦ ‖WithLp.toLp 2 x₁‖ * y₁ b) s -
          Sum.elim (fun a ↦ ‖WithLp.toLp 2 y₂‖ * x₂ a)
            (fun b ↦ ‖WithLp.toLp 2 x₂‖ * y₂ b) s) ^ 2 := by
  have hsq {d : ℕ} (v : Fin d → ℝ) : ∑ i : Fin d, v i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hlin {d : ℕ} (c₁ c₂ : ℝ) (v₁ v₂ : Fin d → ℝ) :
      ∑ i : Fin d, (c₁ * v₁ i - c₂ * v₂ i) ^ 2 = c₁ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2 +
        c₂ ^ 2 * ‖WithLp.toLp 2 v₂‖ ^ 2 - 2 * c₁ * c₂ * ∑ i : Fin d, v₁ i * v₂ i := by
    simp_rw [show ∀ i, (c₁ * v₁ i - c₂ * v₂ i) ^ 2 = c₁ ^ 2 * v₁ i ^ 2 +
      c₂ ^ 2 * v₂ i ^ 2 - (2 * c₁ * c₂) * (v₁ i * v₂ i) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  have hin {d : ℕ} (u v : Fin d → ℝ) :
      ∑ i : Fin d, u i * v i ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
    simpa [PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ a b, (x₁ a * y₁ b - x₂ a * y₂ b) ^ 2 = x₁ a ^ 2 * y₁ b ^ 2 +
    x₂ a ^ 2 * y₂ b ^ 2 - 2 * (x₁ a * x₂ a * (y₁ b * y₂ b)) from fun _ _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsq,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hlin]
  linarith [add_nonneg (sq_nonneg (‖WithLp.toLp 2 x₁‖ * ‖WithLp.toLp 2 y₁‖ -
    ‖WithLp.toLp 2 x₂‖ * ‖WithLp.toLp 2 y₂‖))
    (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hin x₁ x₂)))
      (sub_nonneg.mpr (hin y₁ y₂)))]

private lemma exists_symm_finset_isCover_sphere_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    {η : ℝ≥0} (hη0 : 0 < η) :
    ∃ U : Finset (EuclideanSpace ℝ ι), (U : Set (EuclideanSpace ℝ ι)) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) U ∧
      U.Nonempty ∧ ∀ u ∈ U, -u ∈ U := by
  classical
  obtain ⟨U₀, hsub, hcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ ι) hη0.ne'
  refine ⟨U₀ ∪ U₀.image (-·), fun u hu ↦ ?_,
    hcov.mono fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hu), ?_, fun u hu ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu | hu
    · exact hsub hu
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; simpa [Metric.mem_sphere] using hsub hu'
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨u, hu, _⟩ := hcov.exists_norm_sub_le
      (by simp : EuclideanSpace.single i₀ (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨u, Finset.mem_union_left _ hu⟩
  · rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; exact Finset.mem_union_left _ (by simpa)

private lemma memLp_sparseSubmatrixOpNorm (n d s : ℕ) :
    MemLp (fun V : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.sparseSubmatrixOpNorm V s) 2
      (TauCeti.Probability.stdGaussianMatrix n d) := by
  have hcomp : (fun V : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.sparseSubmatrixOpNorm V s) =
      (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
        Matrix.sparseSubmatrixOpNorm (Matrix.of fun i j ↦ x.ofLp (i, j)) s) ∘
      (fun V : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ V p.1 p.2) :=
    rfl
  have hcont : Continuous (fun V : Matrix (Fin n) (Fin d) ℝ ↦
      Matrix.sparseSubmatrixOpNorm V s) := by
    rw [hcomp]; exact (Matrix.lipschitzWith_sparseSubmatrixOpNorm s).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n × Fin d ↦ ℝ)).comp
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)))
  let μV := TauCeti.Probability.stdGaussianMatrix n d
  have htr : Integrable (fun V : Matrix (Fin n) (Fin d) ℝ ↦
      ∑ i : Fin n, ∑ j : Fin d, V i j ^ 2) μV :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (show MemLp (fun V : Matrix (Fin n) (Fin d) ℝ ↦ V i j) 2 μV by
        simpa [μV, TauCeti.Probability.stdGaussianMatrix_def] using
          TauCeti.Probability.memLp_apply_matrixNormalMeasure
            (0 : Matrix (Fin n) (Fin d) ℝ) 1 1 i j 2).integrable_sq
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (htr.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun V ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Matrix.sparseSubmatrixOpNorm_nonneg V s)]
  exact (pow_le_pow_left₀ (Matrix.sparseSubmatrixOpNorm_nonneg V s)
    ((Matrix.sparseSubmatrixOpNorm_le_opNorm V s).trans
      (Matrix.opNorm_toEuclideanLin_le_sqrt_sum_sq V)) 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma integrable_sup'_linear_pi_gaussianReal {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (C : I → ι → ℝ) :
    Integrable
      (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcomp (i : I) : Integrable (fun x : ι → ℝ ↦ |∑ a : ι, C i a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul |C i a|).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hcomp i).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i : I ↦ ∑ a : ι, C i a * x a
  rw [Real.norm_eq_abs, hi₀]; exact Finset.single_le_sum (f := fun i ↦ |∑ a : ι, C i a * x a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)

private lemma integral_sqrt_sup_sq_pi_gaussianReal_le (d s : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    let ℱ : Finset (Finset (Fin d)) := Finset.univ.filter fun S ↦ S.card ≤ s
    have hℱ : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    let supSq : (Fin d → ℝ) → ℝ := fun h ↦ ℱ.sup' hℱ fun S ↦ ∑ b ∈ S, h b ^ 2
    Integrable (fun h ↦ Real.sqrt (supSq h)) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
      ∫ h, Real.sqrt (supSq h) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
        Real.sqrt ((s : ℝ) * T ^ 2 +
          (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2)) := by
  intro ℱ hℱ supSq
  let μh : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hnn (h : Fin d → ℝ) : 0 ≤ supSq h :=
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (f := fun S ↦ ∑ b ∈ S, h b ^ 2) hℱ.choose_spec)
  have hcont : Continuous supSq := Continuous.finset_sup'_apply hℱ fun S _ ↦ by fun_prop
  have hsq_int : Integrable supSq μh :=
    (integrable_finsetSum Finset.univ fun b _ ↦ ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) b)).integrable_sq).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (hnn h)]; exact Finset.sup'_le hℱ _ fun S _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _)
  have hmem : MemLp (fun h : Fin d → ℝ ↦ Real.sqrt (supSq h)) 2 μh :=
    (memLp_two_iff_integrable_sq_norm hcont.sqrt.aestronglyMeasurable).mpr
      (hsq_int.congr (ae_of_all _ fun h ↦ by
        change supSq h = ‖Real.sqrt (supSq h)‖ ^ 2
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn h)]))
  have hmax_int (b : Fin d) : Integrable (fun h : Fin d → ℝ ↦ max (h b ^ 2 - T ^ 2) 0) μh := by
    have hz : Integrable (fun z : ℝ ↦ max (z ^ 2 - T ^ 2) 0) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq.mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (sub_le_self _ (sq_nonneg T)) (sq_nonneg z))
    exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) b)
      |>.integrable_comp_of_integrable hz
  have hpt_le (h : Fin d → ℝ) : supSq h ≤ (s : ℝ) * T ^ 2 + ∑ b : Fin d, max (h b ^ 2 - T ^ 2) 0 :=
    Finset.sup'_le hℱ _ fun S hS ↦ by
      have hS_le : (S.card : ℝ) ≤ s := by exact_mod_cast (Finset.mem_filter.mp hS).2
      calc ∑ b ∈ S, h b ^ 2 ≤ ∑ b ∈ S, (T ^ 2 + max (h b ^ 2 - T ^ 2) 0) :=
            Finset.sum_le_sum fun b _ ↦ by linarith [le_max_left (h b ^ 2 - T ^ 2) 0]
        _ = (S.card : ℝ) * T ^ 2 + ∑ b ∈ S, max (h b ^ 2 - T ^ 2) 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hS_le (sq_nonneg T))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
              le_max_right _ _)
  have hexp : ∫ h, supSq h ∂μh ≤ (s : ℝ) * T ^ 2 +
      (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2) := by
    calc ∫ h, supSq h ∂μh
        ≤ ∫ h, ((s : ℝ) * T ^ 2 + ∑ b : Fin d, max (h b ^ 2 - T ^ 2) 0) ∂μh :=
          integral_mono hsq_int ((integrable_const _).add
            (integrable_finsetSum Finset.univ fun b _ ↦ hmax_int b)) hpt_le
      _ = (s : ℝ) * T ^ 2 + ∑ b : Fin d, ∫ z : ℝ, max (z ^ 2 - T ^ 2) 0 ∂gaussianReal 0 1 := by
          rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun b _ ↦
            hmax_int b), integral_const, probReal_univ, one_smul,
            integral_finsetSum Finset.univ fun b _ ↦ hmax_int b]
          congr 1; refine Finset.sum_congr rfl fun b _ ↦ integral_comp_mp
            (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) b)
            (g := fun z : ℝ ↦ max (z ^ 2 - T ^ 2) 0)
            (by fun_prop : Continuous _).aestronglyMeasurable
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith [integral_max_sq_sub_sq_zero_gaussianReal_le hT]
  refine ⟨hmem.integrable one_le_two, ?_⟩
  have hvar := variance_nonneg (fun h : Fin d → ℝ ↦ Real.sqrt (supSq h)) μh
  rw [variance_eq_sub hmem] at hvar
  exact Real.le_sqrt_of_sq_le (((by simpa only [Pi.pow_apply, sub_nonneg] using hvar :
    (∫ h, Real.sqrt (supSq h) ∂μh) ^ 2 ≤ _).trans_eq
      (integral_congr_ae (ae_of_all _ fun h ↦ Real.sq_sqrt (hnn h)))).trans hexp)

/-- **Cutoff Gaussian expectation bound for the sparse submatrix spectral norm.**
For `1 ≤ s ≤ d` and any cutoff `T ≥ 1`,
`𝔼[sparseSubmatrixOpNorm V s] ≤ √n + √(s T² + d √(2 / π) T exp(-T² / 2))`. -/
theorem integral_sparseSubmatrixOpNorm_le_cutoff {n d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ V, Matrix.sparseSubmatrixOpNorm V s ∂TauCeti.Probability.stdGaussianMatrix n d ≤
      Real.sqrt n + Real.sqrt ((s : ℝ) * T ^ 2 +
        (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2)) := by
  classical
  have hRHS_nn : 0 ≤ Real.sqrt n + Real.sqrt ((s : ℝ) * T ^ 2 +
      (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2)) := by positivity
  by_cases hn : n = 0
  · subst hn
    have hz (V : Matrix (Fin 0) (Fin d) ℝ) : Matrix.sparseSubmatrixOpNorm V s = 0 := by
      refine le_antisymm ?_ (Matrix.sparseSubmatrixOpNorm_nonneg V s)
      rw [Matrix.sparseSubmatrixOpNorm_def]; refine Finset.sup'_le _ _ fun S _ ↦ ?_
      rw [show (V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; exact Fin.elim0 i, norm_zero]
    simp_rw [hz, integral_zero]; exact hRHS_nn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hs) hsd
  set μV := TauCeti.Probability.stdGaussianMatrix n d
  set f : Matrix (Fin n) (Fin d) ℝ → ℝ := fun V ↦ Matrix.sparseSubmatrixOpNorm V s
  have hf_int : Integrable f μV := (memLp_sparseSubmatrixOpNorm n d s).integrable one_le_two
  set μS : Measure (Fin n ⊕ Fin d → ℝ) := Measure.pi fun _ : Fin n ⊕ Fin d ↦ gaussianReal 0 1
  set μg : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  set μh : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let gOf : (Fin n ⊕ Fin d → ℝ) → Fin n → ℝ := fun z a ↦ z (Sum.inl a)
  let hOf : (Fin n ⊕ Fin d → ℝ) → Fin d → ℝ := fun z b ↦ z (Sum.inr b)
  let ℱall : Finset (Finset (Fin d)) := Finset.univ.filter fun S ↦ S.card ≤ s
  have hℱall : ℱall.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let supSq : (Fin d → ℝ) → ℝ := fun h ↦ ℱall.sup' hℱall fun S ↦ ∑ b ∈ S, h b ^ 2
  have hmp_g : MeasurePreserving gOf μS μg :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
  have hmp_h : MeasurePreserving hOf μS μh :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
  have hg_int : Integrable (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) μg :=
    ((memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous _).aestronglyMeasurable).mpr
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Function.comp_def, id_eq] using integrable_finsetSum Finset.univ fun a _ ↦
          ((memLp_id_gaussianReal 2).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) a)).integrable_sq
      )).integrable one_le_two
  have hg_bd : ∫ g, ‖WithLp.toLp 2 g‖ ∂μg ≤ Real.sqrt n := by
    have h1id (g : Fin n → ℝ) :
        (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (WithLp.toLp 2 g) = WithLp.toLp 2 g := by
      ext i; simp
    simpa [h1id, Matrix.trace] using
      TauCeti.Probability.integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace
        (1 : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hh_int, hh_bd⟩ := integral_sqrt_sup_sq_pi_gaussianReal_le d s hT
  change Integrable (fun h ↦ Real.sqrt (supSq h)) μh at hh_int
  have hnet_bound (η : ℝ≥0) (hη0 : 0 < η) (hη : η < (1 / 2 : ℝ≥0)) :
      (1 - 2 * (η : ℝ)) * ∫ V, f V ∂μV ≤ Real.sqrt n + Real.sqrt ((s : ℝ) * T ^ 2 +
        (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    obtain ⟨U, hU_sub, hU_cov, hU_ne, hU_symm⟩ :=
      exists_symm_finset_isCover_sphere_aux (ι := Fin n) hη0
    let ℱ : Finset (Finset (Fin d)) := Finset.univ.filter fun S ↦ S.Nonempty ∧ S.card ≤ s
    have hℱ_ne : ℱ.Nonempty := ⟨{⟨0, hd_pos⟩}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simpa using hs⟩⟩
    have hW_ex (S : Finset (Fin d)) : ∃ W : Finset (EuclideanSpace ℝ S),
        S.Nonempty → (W : Set (EuclideanSpace ℝ S)) ⊆ Metric.sphere 0 1 ∧
          Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ S) 1) W ∧ W.Nonempty := by
      by_cases hSne : S.Nonempty
      · have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
        obtain ⟨W, hW1, hW2, hW3, _⟩ := exists_symm_finset_isCover_sphere_aux (ι := S) hη0
        exact ⟨W, fun _ ↦ ⟨hW1, hW2, hW3⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hSne⟩
    choose W hW_prop using hW_ex
    let SW := ℱ.sigma W
    have hW₀ := hW_prop _ (Finset.mem_filter.mp hℱ_ne.choose_spec).2.1
    have hSW_ne : SW.Nonempty := ⟨⟨hℱ_ne.choose, hW₀.2.2.choose⟩,
      Finset.mem_sigma.mpr ⟨hℱ_ne.choose_spec, hW₀.2.2.choose_spec⟩⟩
    let I := ↥(U ×ˢ SW); have : Nonempty I := (hU_ne.product hSW_ne).coe_sort
    let xVec : I → Fin n → ℝ := fun p ↦ p.val.1.ofLp
    let yVec : I → Fin d → ℝ := fun p j ↦ if hj : j ∈ p.val.2.1 then p.val.2.2.ofLp ⟨j, hj⟩ else 0
    have hnx (p : I) : ‖WithLp.toLp 2 (xVec p)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hU_sub (Finset.mem_product.mp p.property).1)
    have hny (p : I) : ‖WithLp.toLp 2 (yVec p)‖ = 1 := by
      have hpSW := Finset.mem_sigma.mp (Finset.mem_product.mp p.property).2
      have hw1 : ‖p.val.2.2‖ = 1 :=
        mem_sphere_zero_iff_norm.mp ((hW_prop _ (Finset.mem_filter.mp hpSW.1).2.1).1 hpSW.2)
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_subset (Finset.subset_univ p.val.2.1) fun j _ hj ↦ by simp [yVec, hj],
        ← Finset.sum_coe_sort p.val.2.1 fun j ↦ yVec p j ^ 2]
      calc ∑ j : p.val.2.1, yVec p j.val ^ 2 = ∑ j : p.val.2.1, p.val.2.2.ofLp j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [yVec, j.property]
        _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hw1, one_pow]
    let A : I → Fin n × Fin d → ℝ := fun p q ↦ xVec p q.1 * yVec p q.2
    let B : I → Fin n ⊕ Fin d → ℝ := fun p r ↦ Sum.elim (xVec p) (yVec p) r
    have hpt (V : Matrix (Fin n) (Fin d) ℝ) : (1 - 2 * (η : ℝ)) * f V ≤ Finset.univ.sup'
        Finset.univ_nonempty fun p : I ↦ ∑ q : Fin n × Fin d, A p q * V q.1 q.2 := by
      set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
        fun p : I ↦ ∑ q : Fin n × Fin d, A p q * V q.1 q.2
      let Vsub (S : Finset (Fin d)) := (V.submatrix id (fun j : S ↦ j.val)).toEuclideanLin
      have hinner_eq (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ U) (S : Finset (Fin d))
          (hS : S ∈ ℱ) (w : EuclideanSpace ℝ S) (hw : w ∈ W S) :
          ⟪u, Vsub S w⟫ = ∑ q : Fin n × Fin d,
            A ⟨(u, ⟨S, w⟩), Finset.mem_product.mpr ⟨hu, Finset.mem_sigma.mpr ⟨hS, hw⟩⟩⟩ q *
              V q.1 q.2 := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Vsub, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          id_eq, RCLike.inner_apply, conj_trivial, A, xVec, yVec]
        rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj],
          ← Finset.sum_coe_sort S fun j ↦ u.ofLp i * (if hj : j ∈ S then w.ofLp ⟨j, hj⟩ else 0)
            * V i j, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]; ring
      have hM_abs (S : Finset (Fin d)) (hS : S ∈ ℱ) : ∀ w ∈ (W S : Set _), ∀ u ∈ (U : Set _),
          |⟪u, (Vsub S).toContinuousLinearMap w⟫| ≤ M := fun w hw u hu ↦ abs_le.mpr ⟨by
          change -M ≤ ⟪u, Vsub S w⟫
          rw [← neg_le_neg_iff, neg_neg, ← inner_neg_left, hinner_eq (-u) (hU_symm u hu) S hS w hw]
          exact Finset.le_sup' (f := fun p : I ↦ ∑ q, A p q * V q.1 q.2) (Finset.mem_univ _), by
          change ⟪u, Vsub S w⟫ ≤ M; rw [hinner_eq u hu S hS w hw]
          exact Finset.le_sup' (f := fun p : I ↦ ∑ q, A p q * V q.1 q.2) (Finset.mem_univ _)⟩
      have hM0 : 0 ≤ M := (abs_nonneg _).trans
        (hM_abs _ hℱ_ne.choose_spec _ hW₀.2.2.choose_spec _ hU_ne.choose_spec)
      have hden : 0 < 1 - 2 * (η : ℝ) := by
        linarith [show (η : ℝ) < 1 / 2 from by exact_mod_cast hη]
      dsimp only [f]; rw [show (1 - 2 * (η : ℝ)) * Matrix.sparseSubmatrixOpNorm V s ≤ M ↔
        Matrix.sparseSubmatrixOpNorm V s ≤ (1 - 2 * (η : ℝ))⁻¹ * M from
          (le_inv_mul_iff₀ hden).symm, Matrix.sparseSubmatrixOpNorm_def]
      refine Finset.sup'_le _ _ fun S hS ↦ ?_
      by_cases hSne : S.Nonempty
      · exact ContinuousLinearMap.opNorm_le_of_isCover_sphere (Vsub S).toContinuousLinearMap
          hη hM0 (hU_sub.trans Metric.sphere_subset_closedBall)
          (hM_abs S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, (Finset.mem_filter.mp hS).2⟩))
          (hW_prop S hSne).2.1 hU_cov
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, show (Vsub ∅).toContinuousLinearMap = 0 by
          ext v i; rw [Subsingleton.elim v 0, map_zero, zero_apply], norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hden.le) hM0
    have hmpV := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n d
    have hcontX : Continuous (fun g : Fin n × Fin d → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : Fin n × Fin d, A p q * g q) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
    have hstep1 : (1 - 2 * (η : ℝ)) * ∫ V, f V ∂μV ≤
        ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, A p q * g q)
          ∂(Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1) := by
      rw [← integral_const_mul]
      exact (integral_mono (hf_int.const_mul _) (hmpV.integrable_comp_of_integrable
        (integrable_sup'_linear_pi_gaussianReal A)) hpt).trans_eq
        (integral_comp_mp hmpV hcontX.aestronglyMeasurable)
    have hSF := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B
      fun p₁ p₂ ↦ by simpa only [A, B, hnx p₁, hnx p₂, hny p₁, hny p₂, one_mul] using
        gordon_chevet_sq_sub_le (xVec p₁) (xVec p₂) (yVec p₁) (yVec p₂)
    have hY_pt (z : Fin n ⊕ Fin d → ℝ) :
        (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ r : Fin n ⊕ Fin d, B p r * z r) ≤
          ‖WithLp.toLp 2 (gOf z)‖ + Real.sqrt (supSq (hOf z)) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      have hpSW := Finset.mem_sigma.mp (Finset.mem_product.mp p.property).2
      have hu : ‖p.val.1‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hU_sub (Finset.mem_product.mp p.property).1)
      have hw1 : ‖p.val.2.2‖ = 1 :=
        mem_sphere_zero_iff_norm.mp ((hW_prop _ (Finset.mem_filter.mp hpSW.1).2.1).1 hpSW.2)
      rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
      refine add_le_add ?_ ?_
      · rw [show ∑ a : Fin n, xVec p a * gOf z a = ⟪p.val.1, WithLp.toLp 2 (gOf z)⟫ by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [xVec, mul_comm]]
        exact (real_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])
      · let hS_vec : EuclideanSpace ℝ p.val.2.1 := WithLp.toLp 2 fun j : p.val.2.1 ↦ hOf z j.val
        rw [show ∑ b : Fin d, yVec p b * hOf z b = ⟪p.val.2.2, hS_vec⟫ by
          rw [← Finset.sum_subset (Finset.subset_univ p.val.2.1) fun b _ hb ↦ by simp [yVec, hb],
            ← Finset.sum_coe_sort p.val.2.1 fun b ↦ yVec p b * hOf z b, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [yVec, j.property, hS_vec, mul_comm]]
        refine ((real_inner_le_norm _ _).trans_eq (by rw [hw1, one_mul])).trans ?_
        rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
        rw [show ∑ j : p.val.2.1, ‖hS_vec.ofLp j‖ ^ 2 = ∑ b ∈ p.val.2.1, hOf z b ^ 2 by
          rw [← Finset.sum_coe_sort p.val.2.1 fun b ↦ hOf z b ^ 2]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hS_vec, Real.norm_eq_abs, sq_abs]]
        exact Finset.le_sup' (f := fun S : Finset (Fin d) ↦ ∑ b ∈ S, hOf z b ^ 2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpSW.1).2.2⟩)
    have hg_comp := hmp_g.integrable_comp_of_integrable hg_int
    have hh_comp := hmp_h.integrable_comp_of_integrable hh_int
    have hadd : ∫ z, (‖WithLp.toLp 2 (gOf z)‖ + Real.sqrt (supSq (hOf z))) ∂μS =
        ∫ z, ‖WithLp.toLp 2 (gOf z)‖ ∂μS + ∫ z, Real.sqrt (supSq (hOf z)) ∂μS :=
      integral_add hg_comp hh_comp
    calc (1 - 2 * (η : ℝ)) * ∫ V, f V ∂μV
        ≤ ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, A p q * g q)
            ∂(Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1) := hstep1
      _ ≤ ∫ z, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ r, B p r * z r) ∂μS := hSF
      _ ≤ ∫ z, (‖WithLp.toLp 2 (gOf z)‖ + Real.sqrt (supSq (hOf z))) ∂μS :=
          integral_mono (integrable_sup'_linear_pi_gaussianReal B) (hg_comp.add hh_comp) hY_pt
      _ = ∫ g, ‖WithLp.toLp 2 g‖ ∂μg + ∫ h, Real.sqrt (supSq h) ∂μh := by
          rw [hadd, integral_comp_mp hmp_g hg_int.aestronglyMeasurable,
            integral_comp_mp hmp_h hh_int.aestronglyMeasurable]
      _ ≤ _ := add_le_add hg_bd hh_bd
  have hLHS_nn : 0 ≤ ∫ V, f V ∂μV :=
    integral_nonneg fun V ↦ Matrix.sparseSubmatrixOpNorm_nonneg V s
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨min (1 / 4) (ε / (2 * (∫ V, f V ∂μV) + 1)), by positivity⟩
  have h2η : 2 * (η : ℝ) * ∫ V, f V ∂μV ≤ ε := by
    have hpos : 0 < 2 * (∫ V, f V ∂μV) + 1 := by linarith
    calc 2 * (η : ℝ) * ∫ V, f V ∂μV ≤ 2 * (ε / (2 * (∫ V, f V ∂μV) + 1)) * ∫ V, f V ∂μV := by
          gcongr; exact min_le_right _ _
      _ = ε * ((2 * ∫ V, f V ∂μV) / (2 * (∫ V, f V ∂μV) + 1)) := by ring
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one hpos).mpr (by linarith))
  linarith [hnet_bound η (lt_min (by norm_num) (div_pos hε (by linarith)))
    ((min_le_left (1 / 4 : ℝ) _).trans_lt (by norm_num))]

/-- **Logarithmic-regime Gaussian expectation bound for the sparse submatrix spectral norm.**
When `1 ≤ s` and `exp(1/2) * s ≤ d`,
`𝔼[sparseSubmatrixOpNorm V s] ≤ √n + √(2 s log(d/s) + √(8/π) s √(log(d/s)))`. -/
theorem integral_sparseSubmatrixOpNorm_le_log {n d s : ℕ} (hs : 1 ≤ s)
    (hexp : Real.exp (1 / 2) * (s : ℝ) ≤ (d : ℝ)) :
    ∫ V, Matrix.sparseSubmatrixOpNorm V s ∂TauCeti.Probability.stdGaussianMatrix n d ≤
      Real.sqrt n + Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
        Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ)))) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsd_real : (s : ℝ) ≤ (d : ℝ) := by
    nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsd : s ≤ d := by exact_mod_cast hsd_real
  have hd_pos : (0 : ℝ) < d := hs_pos.trans_le hsd_real
  have hlog : 1 / 2 ≤ Real.log ((d : ℝ) / (s : ℝ)) := by
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hs_pos).mpr hexp)
  set T : ℝ := Real.sqrt (2 * Real.log ((d : ℝ) / (s : ℝ)))
  have hT : 1 ≤ T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hTsq : T ^ 2 = 2 * Real.log ((d : ℝ) / (s : ℝ)) := Real.sq_sqrt (by linarith)
  have hexp_eval : Real.exp (-T ^ 2 / 2) = (s : ℝ) / (d : ℝ) := by
    rw [hTsq, show -(2 * Real.log ((d : ℝ) / (s : ℝ))) / 2 = -Real.log ((d : ℝ) / (s : ℝ)) by
      ring, Real.exp_neg, Real.exp_log (div_pos hd_pos hs_pos), inv_div]
  refine (integral_sparseSubmatrixOpNorm_le_cutoff (n := n) hs hsd hT).trans
    (add_le_add_right (Real.sqrt_le_sqrt ?_) _)
  have hT_split : T = Real.sqrt 2 * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))) := by
    simp [T, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt4 : Real.sqrt (2 / Real.pi) * Real.sqrt 2 = Real.sqrt (4 / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [show (s : ℝ) * T ^ 2 = 2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) by rw [hTsq]; ring,
    show (d : ℝ) * Real.sqrt (2 / Real.pi) * T * Real.exp (-T ^ 2 / 2) =
      Real.sqrt (4 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))) by
      rw [hexp_eval, hT_split, ← hsqrt4]; field_simp [hd_pos.ne']]
  have h48 : Real.sqrt (4 / Real.pi) ≤ Real.sqrt (8 / Real.pi) :=
    Real.sqrt_le_sqrt (by gcongr; norm_num)
  gcongr

/-- **Universal Gaussian expectation bound for the sparse submatrix spectral norm.**
For all `1 ≤ s ≤ d`,
`𝔼[sparseSubmatrixOpNorm V s] ≤ √n + √s + √(2 s log(e d / s))`. -/
theorem integral_sparseSubmatrixOpNorm_le_univ {n d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    ∫ V, Matrix.sparseSubmatrixOpNorm V s ∂TauCeti.Probability.stdGaussianMatrix n d ≤
      Real.sqrt n + Real.sqrt (s : ℝ) +
        Real.sqrt (2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsd_real : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
  have hd_pos : (0 : ℝ) < d := hs_pos.trans_le hsd_real
  set L : ℝ := Real.log ((d : ℝ) / (s : ℝ))
  have hlog_eq : Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) = 1 + L := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_pos hd_pos hs_pos).ne',
      Real.log_exp]
  have hlog_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hs_pos).mpr hsd_real)
  by_cases hexp : Real.exp (1 / 2) * (s : ℝ) ≤ (d : ℝ)
  · refine (integral_sparseSubmatrixOpNorm_le_log (n := n) hs hexp).trans ?_
    rw [add_assoc]; refine add_le_add_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) _
    have h8 : (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq zero_le_two]
    have hrt : Real.sqrt (2 * (s : ℝ) * (1 + L)) =
        Real.sqrt (s : ℝ) * (Real.sqrt 2 * Real.sqrt (1 + L)) := by
      rw [show 2 * (s : ℝ) * (1 + L) = (s : ℝ) * (2 * (1 + L)) by ring,
        Real.sqrt_mul hs_pos.le, Real.sqrt_mul zero_le_two]
    have hexp_sq : (Real.sqrt (s : ℝ) +
          Real.sqrt (2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)))) ^ 2 =
        (s : ℝ) + 2 * (s : ℝ) * (1 + L) + Real.sqrt 8 * (s : ℝ) * Real.sqrt (1 + L) := by
      rw [hlog_eq, add_sq, Real.sq_sqrt hs_pos.le,
        Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hs_pos.le) (by linarith)), hrt]
      calc (s : ℝ) + 2 * Real.sqrt (s : ℝ) *
              (Real.sqrt (s : ℝ) * (Real.sqrt 2 * Real.sqrt (1 + L))) +
            2 * (s : ℝ) * (1 + L)
          = (s : ℝ) + 2 * (s : ℝ) * (1 + L) +
              (2 * Real.sqrt 2) * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) * Real.sqrt (1 + L) := by
              ring
        _ = _ := by rw [Real.mul_self_sqrt hs_pos.le, h8]
    have h8pi : Real.sqrt (8 / Real.pi) ≤ Real.sqrt 8 :=
      Real.sqrt_le_sqrt (div_le_self (by norm_num) (by linarith [Real.pi_gt_three]))
    have hlog_rt : Real.sqrt L ≤ Real.sqrt (1 + L) := Real.sqrt_le_sqrt (by linarith)
    have hterm : Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt L ≤
        Real.sqrt 8 * (s : ℝ) * Real.sqrt (1 + L) := by gcongr
    rw [hexp_sq]; linarith
  · have hd_lt : (d : ℝ) < Real.exp (1 / 2) * (s : ℝ) := lt_of_not_ge hexp
    refine (integral_sparseSubmatrixOpNorm_le_cutoff (n := n) hs hsd le_rfl (T := 1)).trans ?_
    rw [add_assoc]; refine add_le_add_right ?_ _
    have hexp_neg : (d : ℝ) * Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ (s : ℝ) := by
      rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    have h2pi : Real.sqrt (2 / Real.pi) ≤ 1 := Real.sqrt_le_one.mpr
      ((div_le_one (by linarith [Real.pi_gt_three])).mpr (by linarith [Real.pi_gt_three]))
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by rw [hlog_eq]; linarith
    have hm := mul_le_mul h2pi hexp_neg (by positivity) zero_le_one
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

end ExpectationBounds

/-! ### 3. High-probability Gaussian Lipschitz concentration tails -/

section ConcentrationBounds

/-- **Gaussian Lipschitz tail bound for the sparse submatrix spectral norm.** For every `t ≥ 0`,
`ℙ(sparseSubmatrixOpNorm V s > 𝔼[sparseSubmatrixOpNorm V s] + t) ≤ exp(-t² / 2)`. -/
theorem measureReal_sparseSubmatrixOpNorm_gt_le (n d s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix n d).real
        {V | (∫ W, Matrix.sparseSubmatrixOpNorm W s
          ∂TauCeti.Probability.stdGaussianMatrix n d) + t < Matrix.sparseSubmatrixOpNorm V s} ≤
      Real.exp (-t ^ 2 / 2) := by
  let g : EuclideanSpace ℝ (Fin n × Fin d) → ℝ := fun x ↦
    Matrix.sparseSubmatrixOpNorm (Matrix.of fun i j ↦ x.ofLp (i, j)) s
  have hlip : LipschitzWith 1 g := Matrix.lipschitzWith_sparseSubmatrixOpNorm s
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n d
  have hgf (V : Matrix (Fin n) (Fin d) ℝ) :
      g (WithLp.toLp 2 fun p : Fin n × Fin d ↦ V p.1 p.2) = Matrix.sparseSubmatrixOpNorm V s :=
    rfl
  have hmean : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)) =
      ∫ W, Matrix.sparseSubmatrixOpNorm W s ∂TauCeti.Probability.stdGaussianMatrix n d := by
    simpa [hgf] using (integral_comp_mp hmp hlip.continuous.aestronglyMeasurable).symm
  let E := {x : EuclideanSpace ℝ (Fin n × Fin d) |
    t ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))}
  have hms : MeasurableSet E :=
    measurableSet_le measurable_const (hlip.continuous.measurable.sub measurable_const)
  have hsub : {V : Matrix (Fin n) (Fin d) ℝ | (∫ W, Matrix.sparseSubmatrixOpNorm W s
        ∂TauCeti.Probability.stdGaussianMatrix n d) + t < Matrix.sparseSubmatrixOpNorm V s} ⊆
      (fun V : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ V p.1 p.2)
        ⁻¹' E := fun V hV ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E] at hV ⊢; rw [hgf]; linarith
  exact (measureReal_mono hsub).trans ((hmp.measureReal_preimage hms.nullMeasurableSet).trans_le
    (by simpa [E] using measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip ht))

/-- **Logarithmic-regime deviation bound** for any `t ≥ 0`: when `1 ≤ s` and `exp(1/2) * s ≤ d`,
`ℙ(sparseSubmatrixOpNorm V s > √n + √(2 s log(d/s) + √(8/π) s √(log(d/s))) + t)` is at most
`exp(-t² / 2)`. -/
theorem measureReal_sparseSubmatrixOpNorm_gt_log_add_le {n d s : ℕ} (hs : 1 ≤ s)
    (hexp : Real.exp (1 / 2) * (s : ℝ) ≤ (d : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix n d).real
        {V | Real.sqrt n + Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
              Real.sqrt (8 / Real.pi) * (s : ℝ) *
                Real.sqrt (Real.log ((d : ℝ) / (s : ℝ)))) + t <
            Matrix.sparseSubmatrixOpNorm V s} ≤
      Real.exp (-t ^ 2 / 2) := by
  refine (measureReal_mono ?_).trans (measureReal_sparseSubmatrixOpNorm_gt_le n d s ht)
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV ⊢
  exact lt_of_le_of_lt
    (add_le_add (integral_sparseSubmatrixOpNorm_le_log (n := n) hs hexp) le_rfl) hV

/-- **Universal deviation bound** for any `t ≥ 0`: for all `1 ≤ s ≤ d`,
`ℙ(sparseSubmatrixOpNorm V s > √n + √s + √(2 s log(e d / s)) + t) ≤ exp(-t² / 2)`. -/
theorem measureReal_sparseSubmatrixOpNorm_gt_univ_add_le {n d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix n d).real
        {V | Real.sqrt n + Real.sqrt (s : ℝ) +
              Real.sqrt (2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) + t <
            Matrix.sparseSubmatrixOpNorm V s} ≤
      Real.exp (-t ^ 2 / 2) := by
  refine (measureReal_mono ?_).trans (measureReal_sparseSubmatrixOpNorm_gt_le n d s ht)
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV ⊢
  exact lt_of_le_of_lt
    (add_le_add (integral_sparseSubmatrixOpNorm_le_univ (n := n) hs hsd) le_rfl) hV

/-- **Logarithmic-regime deviation bound** (`t = √n`): when `1 ≤ s` and `exp(1/2) * s ≤ d`,
`ℙ(sparseSubmatrixOpNorm V s > 2√n + √(2 s log(d/s) + √(8/π) s √(log(d/s)))) ≤ exp(-n / 2)`. -/
theorem measureReal_sparseSubmatrixOpNorm_gt_log_le {n d s : ℕ} (hs : 1 ≤ s)
    (hexp : Real.exp (1 / 2) * (s : ℝ) ≤ (d : ℝ)) :
    (TauCeti.Probability.stdGaussianMatrix n d).real
        {V | 2 * Real.sqrt n + Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
              Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ)))) <
          Matrix.sparseSubmatrixOpNorm V s} ≤
      Real.exp (-(n : ℝ) / 2) := by
  have hexpect := integral_sparseSubmatrixOpNorm_le_log (n := n) hs hexp
  have hconc := measureReal_sparseSubmatrixOpNorm_gt_le n d s (Real.sqrt_nonneg n)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hconc
  exact (measureReal_mono fun V hV ↦ by
    simp only [Set.mem_ofPred_eq] at hV ⊢; linarith).trans hconc

/-- **Universal deviation bound** (`t = √n`): for all `1 ≤ s ≤ d`,
`ℙ(sparseSubmatrixOpNorm V s > 2√n + √s + √(2 s log(e d / s))) ≤ exp(-n / 2)`. -/
theorem measureReal_sparseSubmatrixOpNorm_gt_univ_le {n d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    (TauCeti.Probability.stdGaussianMatrix n d).real
        {V | 2 * Real.sqrt n + Real.sqrt (s : ℝ) +
            Real.sqrt (2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) <
          Matrix.sparseSubmatrixOpNorm V s} ≤
      Real.exp (-(n : ℝ) / 2) := by
  have hexpect := integral_sparseSubmatrixOpNorm_le_univ (n := n) hs hsd
  have hconc := measureReal_sparseSubmatrixOpNorm_gt_le n d s (Real.sqrt_nonneg n)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hconc
  exact (measureReal_mono fun V hV ↦ by
    simp only [Set.mem_ofPred_eq] at hV ⊢; linarith).trans hconc

end ConcentrationBounds

/-! ### 4. Concrete non-vacuity witness and sharpness counterexample -/

section Witnesses

/-- **Non-vacuity witness (`n = 1, d = 4, s = 2`).** The logarithmic-regime hypothesis holds,
the exceedance event has strictly positive probability, and the tail bound `exp(-1/2) < 1` is
nontrivial. -/
theorem sparseSubmatrixOpNorm_tail_witness_one_four_two :
    Real.exp (1 / 2) * (2 : ℝ) ≤ (4 : ℝ) ∧
      0 < (TauCeti.Probability.stdGaussianMatrix 1 4).real
        {V | 2 * Real.sqrt 1 + Real.sqrt (2 * (2 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) +
              Real.sqrt (8 / Real.pi) * (2 : ℝ) * Real.sqrt (Real.log ((4 : ℝ) / (2 : ℝ)))) <
          Matrix.sparseSubmatrixOpNorm V 2} ∧
      (TauCeti.Probability.stdGaussianMatrix 1 4).real
        {V | 2 * Real.sqrt 1 + Real.sqrt (2 * (2 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) +
              Real.sqrt (8 / Real.pi) * (2 : ℝ) * Real.sqrt (Real.log ((4 : ℝ) / (2 : ℝ)))) <
          Matrix.sparseSubmatrixOpNorm V 2} ≤ Real.exp (-1 / 2) ∧
      Real.exp (-1 / 2) < (1 : ℝ) := by
  have hexp : Real.exp (1 / 2) * (2 : ℝ) ≤ (4 : ℝ) := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  let C : ℝ := 2 * Real.sqrt 1 + Real.sqrt (2 * (2 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) +
    Real.sqrt (8 / Real.pi) * (2 : ℝ) * Real.sqrt (Real.log ((4 : ℝ) / (2 : ℝ))))
  let S₀ : Finset (Fin 4) := {0}; let w : EuclideanSpace ℝ S₀ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    simp [w, S₀]
  have hsub_ev : {V : Matrix (Fin 1) (Fin 4) ℝ | C < V 0 0} ⊆
      {V | C < Matrix.sparseSubmatrixOpNorm V 2} := fun V hV ↦ by
    simp only [Set.mem_ofPred_eq] at hV ⊢
    have h1 : V 0 0 ≤ ‖(V.submatrix id (fun j : S₀ ↦ j.val)).toEuclideanLin w‖ :=
      (le_abs_self _).trans <| by
        simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, S₀, w, Real.norm_eq_abs] using
          PiLp.norm_apply_le ((V.submatrix id (fun j : S₀ ↦ j.val)).toEuclideanLin w) 0
    linarith [h1.trans ((((V.submatrix id
      (fun j : S₀ ↦ j.val)).toEuclideanLin.toContinuousLinearMap.le_opNorm w).trans_eq
      (by rw [hw, mul_one])).trans
      (Matrix.opNorm_submatrix_le_sparseSubmatrixOpNorm V (by decide : S₀.card ≤ 2)))]
  have hmap : (TauCeti.Probability.stdGaussianMatrix 1 4).map
      (fun V : Matrix (Fin 1) (Fin 4) ℝ ↦ V 0 0) = gaussianReal 0 1 := by
    simpa [TauCeti.Probability.stdGaussianMatrix_def] using
      TauCeti.Probability.map_apply_matrixNormalMeasure
        (0 : Matrix (Fin 1) (Fin 4) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one 0 0
  have hIoi : (TauCeti.Probability.stdGaussianMatrix 1 4).real
      {V : Matrix (Fin 1) (Fin 4) ℝ | C < V 0 0} = (gaussianReal 0 1).real (Set.Ioi C) := by
    rw [← hmap, Measure.real_def, Measure.real_def,
      Measure.map_apply (Matrix.measurable_apply : Measurable _) measurableSet_Ioi]; rfl
  refine ⟨hexp, lt_of_lt_of_le (hIoi ▸ TauCeti.Probability.measureReal_gaussianReal_pos 0
    one_ne_zero (EReal.coe_lt_top C) (by simp)) (measureReal_mono hsub_ev), ?_,
    Real.exp_lt_one_iff.mpr (by norm_num)⟩
  simpa using
    measureReal_sparseSubmatrixOpNorm_gt_log_le (n := 1) (d := 4) (s := 2) (by norm_num) hexp

/-- **Sharpness counterexample (`n = 1, d = 16, s = 16`).** Omitting the `√s` (or `e`) offset from
`2√n + √(2s log(d/s))` fails both in expectation and in the `exp(-n/2)` Gaussian deviation
bound: at `s = d = 16, n = 1`, the naive threshold equals `2`, yet
`𝔼[sparseSubmatrixOpNorm V 16] > 1 = √1 + √(2·16 log(16/16))` (in fact `> 7/2`) and
`ℙ(sparseSubmatrixOpNorm V 16 > 2) > exp(-1/2)`. -/
theorem not_measureReal_sparseSubmatrixOpNorm_gt_naive_le :
    2 * Real.sqrt 1 + Real.sqrt (2 * (16 : ℝ) * Real.log ((16 : ℝ) / (16 : ℝ))) = 2 ∧
      Real.exp (-(1 : ℝ) / 2) <
        (TauCeti.Probability.stdGaussianMatrix 1 16).real
          {V | 2 * Real.sqrt 1 + Real.sqrt (2 * (16 : ℝ) * Real.log ((16 : ℝ) / (16 : ℝ))) <
            Matrix.sparseSubmatrixOpNorm V 16} ∧
      Real.sqrt 1 + Real.sqrt (2 * (16 : ℝ) * Real.log ((16 : ℝ) / (16 : ℝ))) <
        ∫ V, Matrix.sparseSubmatrixOpNorm V 16 ∂TauCeti.Probability.stdGaussianMatrix 1 16 := by
  have hnorm_row (V : Matrix (Fin 1) (Fin 16) ℝ) :
      Matrix.sparseSubmatrixOpNorm V 16 = ‖WithLp.toLp 2 (V 0)‖ := by
    rw [Matrix.sparseSubmatrixOpNorm_eq_opNorm_of_card_le V (by simp)]
    let row : EuclideanSpace ℝ (Fin 16) := WithLp.toLp 2 (V 0)
    have hvec (x : EuclideanSpace ℝ (Fin 16)) : ‖V.toEuclideanLin x‖ = |⟪row, x⟫| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, row, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg row) fun x ↦ by
      change ‖V.toEuclideanLin x‖ ≤ _; rw [hvec]; exact abs_real_inner_le_norm row x) ?_
    by_cases hrow : row = 0
    · change ‖row‖ ≤ _; rw [hrow, norm_zero]; exact norm_nonneg _
    · have hle := V.toEuclideanLin.toContinuousLinearMap.le_opNorm row
      change ‖V.toEuclideanLin row‖ ≤ _ at hle
      rw [hvec, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hrow)
  let toRow : Matrix (Fin 1) (Fin 16) ℝ → EuclideanSpace ℝ (Fin 16) := fun V ↦ WithLp.toLp 2 (V 0)
  have hmp_row : MeasurePreserving toRow (TauCeti.Probability.stdGaussianMatrix 1 16)
      (stdGaussian (EuclideanSpace ℝ (Fin 16))) := by
    have hpi : MeasurePreserving (fun f : Fin 1 × Fin 16 → ℝ ↦ fun j : Fin 16 ↦ f (0, j))
        (Measure.pi fun _ : Fin 1 × Fin 16 ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin 16 ↦ gaussianReal 0 1) := by
      convert measurePreserving_piCongrLeft (fun _ : Fin 16 ↦ gaussianReal 0 1)
        (Equiv.uniqueProd (Fin 16) (Fin 1)) using 1
      funext f j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    exact (⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩ : MeasurePreserving
      (WithLp.toLp 2 : (Fin 16 → ℝ) → EuclideanSpace ℝ (Fin 16)) _ _).comp
      (hpi.comp (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 16))
  set a₁₆ : ℝ := ∫ g : EuclideanSpace ℝ (Fin 16), ‖g‖ ∂stdGaussian _
  have h17 : (7 / 2 : ℝ) < 16 / Real.sqrt 17 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17]
  have ha₁₆ : 7 / 2 < a₁₆ := by
    have hge := integral_norm_stdGaussian_fin_ge 16; norm_num at hge; exact h17.trans_le hge
  have hmean_eq : ∫ V, Matrix.sparseSubmatrixOpNorm V 16
      ∂TauCeti.Probability.stdGaussianMatrix 1 16 = a₁₆ := by
    simp_rw [hnorm_row]; exact integral_comp_mp hmp_row continuous_norm.aestronglyMeasurable
  have htail_le : (stdGaussian (EuclideanSpace ℝ (Fin 16))).real {g | ‖g‖ ≤ 2} ≤
      Real.exp (-(a₁₆ - 2) ^ 2 / 2) := by
    have hset : {g : EuclideanSpace ℝ (Fin 16) | ‖g‖ ≤ 2} = {g | ‖g‖ - a₁₆ ≤ -(a₁₆ - 2)} :=
      Set.ext fun g ↦ by simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    simpa only [hset, a₁₆] using measureReal_integral_sub_norm_ge_le_stdGaussian
      (E := EuclideanSpace ℝ (Fin 16)) (ε := a₁₆ - 2) (by linarith)
  have hexp1 : Real.exp (-(a₁₆ - 2) ^ 2 / 2) < 3 / 8 :=
    (Real.exp_lt_exp.mpr (by nlinarith : -(a₁₆ - 2) ^ 2 / 2 < -1)).trans (by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9])
  have hexp2 : Real.exp (-1 / 2 : ℝ) < 5 / 8 := by
    have hsq : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_gt_d9]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 8 / 5)
      (by nlinarith [Real.exp_pos (1 / 2 : ℝ)] : (8 / 5 : ℝ) < Real.exp (1 / 2))]
  have hprob_eq : (TauCeti.Probability.stdGaussianMatrix 1 16).real
      {V | 2 < Matrix.sparseSubmatrixOpNorm V 16} =
      1 - (stdGaussian (EuclideanSpace ℝ (Fin 16))).real {g | ‖g‖ ≤ 2} := by
    rw [show {V : Matrix (Fin 1) (Fin 16) ℝ | 2 < Matrix.sparseSubmatrixOpNorm V 16} =
      toRow ⁻¹' {g : EuclideanSpace ℝ (Fin 16) | 2 < ‖g‖} from Set.ext fun V ↦ by
        simp [toRow, hnorm_row V],
      hmp_row.measureReal_preimage
        (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet,
      show {g : EuclideanSpace ℝ (Fin 16) | 2 < ‖g‖} =
        {g : EuclideanSpace ℝ (Fin 16) | ‖g‖ ≤ 2}ᶜ from Set.ext fun g ↦ by simp [not_le],
      measureReal_compl (measurableSet_le continuous_norm.measurable measurable_const),
      probReal_univ]
  refine ⟨by simp, ?_, ?_⟩
  · simp only [div_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Real.log_one, mul_zero,
      Real.sqrt_zero, add_zero, Real.sqrt_one, mul_one]; linarith
  · simp only [div_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Real.log_one, mul_zero,
      Real.sqrt_zero, add_zero, Real.sqrt_one]; linarith

end Witnesses

end ProbabilityTheory
