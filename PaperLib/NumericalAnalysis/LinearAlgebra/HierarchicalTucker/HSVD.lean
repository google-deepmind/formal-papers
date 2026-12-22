module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.DimensionTree
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-! # Hierarchical Tucker Matricization and Hierarchical SVD Truncation
Multi-index tensor matricization `X^{(t)}(\Psi)` across bipartitions `(t, \bar{t})` of a finite
mode set `ι` (Grasedyck 2010, Definition 3.3), hierarchical singular values `\sigma_\alpha^{(t)}`,
fixed-rank Hierarchical Tucker (HT) classes, bottom-up Hierarchical Singular Value Decomposition
(HSVD) truncation `\Pi_r` (Grasedyck 2010, Algorithm 2), Grasedyck's Frobenius tail truncation
error bound (Grasedyck 2010, Theorem 3.11), and exponential approximation under exponential
hierarchical spectral decay.

## Main declarations

- `HierarchicalTucker.TensorSpace`, `HierarchicalTucker.RowIdx`, `HierarchicalTucker.ColIdx`,
  `HierarchicalTucker.splitIndexEquiv`: multi-way tensor carrier and mode bipartition index
  splitting.
- `HierarchicalTucker.matricize`, `HierarchicalTucker.matricize_apply`,
  `HierarchicalTucker.matricizeLinearEquiv`, `HierarchicalTucker.frobenius_norm_matricize_sq`:
  mode-subset matricization and Euclidean/Frobenius norm preservation.
- `HierarchicalTucker.hsvdSingularValues`, `HierarchicalTucker.htRank`,
  `HierarchicalTucker.IsFixedRankHT`: hierarchical singular values, HT node ranks, and fixed-rank
  HT tensor classes.
- `HierarchicalTucker.nodeTruncProj`: single-node rank-`r` SVD truncation projector with
  Pythagorean norm splitting and rank/singular-value monotonicity across nested or disjoint nodes.
- `HierarchicalTucker.hsvdTrunc`, `HierarchicalTucker.isFixedRankHT_hsvdTrunc`,
  `HierarchicalTucker.norm_sub_hsvdTrunc_sq_le`,
  `HierarchicalTucker.norm_sub_hsvdTrunc_le_of_expDecay`: bottom-up HSVD truncation into
  fixed-rank HT tensors and rank-dependent approximation guarantees.

## References

* Nahid Binandeh Dehaghani, Rafal Wisniewski, Julian Berberich, A. Pedro Aguiar, *Rank-Dependent
  Error Bounds and Near-Optimality in Quantum Control via Hierarchical Tucker Surrogates*,
  arXiv:2609.14686 (2026) (source licensed under CC BY 4.0). -/

namespace HierarchicalTucker

public section

open scoped InnerProductSpace Matrix

section Matricization

variable {ι : Type*}

/-- Multi-way tensor space `\bigotimes_{i \in \iota} \mathbb{K}^{d_i}` represented as functions
on dependent multi-indices `(i : \iota) \to \mathrm{Fin}(d_i)`. -/
abbrev TensorSpace (d : ι → ℕ) (𝕜 : Type*) :=
  ((i : ι) → Fin (d i)) → 𝕜

/-- Row multi-indices corresponding to modes inside `t \subseteq \iota`. -/
abbrev RowIdx (d : ι → ℕ) (t : Finset ι) :=
  (i : {i : ι // i ∈ t}) → Fin (d i.val)

/-- Column multi-indices corresponding to modes outside `t \subseteq \iota`. -/
abbrev ColIdx (d : ι → ℕ) (t : Finset ι) :=
  (j : {j : ι // j ∉ t}) → Fin (d j.val)

/-- Canonical equivalence splitting a full multi-index `(i : \iota) \to \mathrm{Fin}(d_i)` into
mode-`t` row indices and complementary mode-`\bar{t}` column indices. -/
@[expose]
def splitIndexEquiv [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) :
    (RowIdx d t × ColIdx d t) ≃ ((i : ι) → Fin (d i)) where
  toFun p i := if hi : i ∈ t then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  invFun idx := (fun i ↦ idx i.val, fun j ↦ idx j.val)
  left_inv p := by ext i <;> simp [i.property]
  right_inv idx := by ext i; by_cases hi : i ∈ t <;> simp [hi]

theorem splitIndexEquiv_apply [DecidableEq ι] (d : ι → ℕ) (t : Finset ι)
    (r : RowIdx d t) (c : ColIdx d t) (i : ι) :
    splitIndexEquiv d t (r, c) i = if hi : i ∈ t then r ⟨i, hi⟩ else c ⟨i, hi⟩ := rfl

theorem splitIndexEquiv_symm_apply_fst [DecidableEq ι] (d : ι → ℕ) (t : Finset ι)
    (idx : (i : ι) → Fin (d i)) (i : {i : ι // i ∈ t}) :
    ((splitIndexEquiv d t).symm idx).1 i = idx i.val := rfl

theorem splitIndexEquiv_symm_apply_snd [DecidableEq ι] (d : ι → ℕ) (t : Finset ι)
    (idx : (i : ι) → Fin (d i)) (j : {j : ι // j ∉ t}) :
    ((splitIndexEquiv d t).symm idx).2 j = idx j.val := rfl

/-- The `t`-matricization `X^{(t)}(\Psi)` of a tensor `\Psi` (Grasedyck 2010, Definition 3.3),
whose rows index modes in `t` and whose columns index modes in `\iota \setminus t`. -/
@[expose]
def matricize [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*} (Ψ : TensorSpace d 𝕜) :
    Matrix (RowIdx d t) (ColIdx d t) 𝕜 :=
  Matrix.of fun r c ↦ Ψ (splitIndexEquiv d t (r, c))

@[simp]
theorem matricize_apply [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*}
    (Ψ : TensorSpace d 𝕜) (r : RowIdx d t) (c : ColIdx d t) :
    matricize d t Ψ r c = Ψ (splitIndexEquiv d t (r, c)) := rfl

/-- Linear equivalence between `TensorSpace d 𝕜` and `t`-matricizations. -/
@[expose]
def matricizeLinearEquiv [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) (𝕜 : Type*) [Semiring 𝕜] :
    TensorSpace d 𝕜 ≃ₗ[𝕜] Matrix (RowIdx d t) (ColIdx d t) 𝕜 where
  toFun := matricize d t
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun M idx := M ((splitIndexEquiv d t).symm idx).1 ((splitIndexEquiv d t).symm idx).2
  left_inv Ψ := by ext idx; simp
  right_inv M := by ext r c; simp

@[simp]
theorem matricizeLinearEquiv_apply [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) (𝕜 : Type*)
    [Semiring 𝕜] (Ψ : TensorSpace d 𝕜) :
    matricizeLinearEquiv d t 𝕜 Ψ = matricize d t Ψ := rfl

@[simp]
theorem matricizeLinearEquiv_symm_apply [DecidableEq ι] (d : ι → ℕ) (t : Finset ι) (𝕜 : Type*)
    [Semiring 𝕜] (M : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (idx : (i : ι) → Fin (d i)) :
    (matricizeLinearEquiv d t 𝕜).symm M idx =
      M ((splitIndexEquiv d t).symm idx).1 ((splitIndexEquiv d t).symm idx).2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of any `t`-matricization equals the squared `L^2` norm of `\Psi`. -/
theorem frobenius_norm_matricize_sq [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (t : Finset ι)
    {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    ‖matricize d t Ψ‖ ^ 2 = ‖WithLp.toLp 2 Ψ‖ ^ 2 := by
  have hmat : ‖matricize d t Ψ‖ ^ 2 =
      ∑ r : RowIdx d t, ∑ c : ColIdx d t, ‖matricize d t Ψ r c‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast]
    have hnonneg : 0 ≤ ∑ r : RowIdx d t, ∑ c : ColIdx d t, ‖matricize d t Ψ r c‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_mul hnonneg]
    norm_num
  rw [hmat, PiLp.norm_sq_eq_of_L2]
  simp only [matricize_apply]
  rw [← Fintype.sum_prod_type']
  exact (splitIndexEquiv d t).sum_comp (fun idx ↦ ‖Ψ idx‖ ^ 2)

end Matricization

section HierarchicalSVD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hierarchical singular values `\sigma_\alpha^{(t)}(\Psi)` at node `t`, indexed from `0`. -/
@[expose]
noncomputable def hsvdSingularValues (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) : ℕ →₀ ℝ :=
  (Matrix.toEuclideanLin (matricize d t Ψ)).singularValues

/-- Definitional formula for `hsvdSingularValues`. -/
theorem hsvdSingularValues_def (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    hsvdSingularValues d t Ψ = (Matrix.toEuclideanLin (matricize d t Ψ)).singularValues := rfl

/-- Hierarchical Tucker rank `r_t(\Psi) = \mathrm{rank}(X^{(t)}(\Psi))` at node `t`. -/
@[expose]
noncomputable def htRank (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*} [CommRing 𝕜]
    (Ψ : TensorSpace d 𝕜) : ℕ :=
  (matricize d t Ψ).rank

omit [Fintype ι] in
/-- Definitional formula for `htRank`. -/
theorem htRank_def (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*} [CommRing 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    htRank d t Ψ = (matricize d t Ψ).rank := rfl

/-- Fixed-rank Hierarchical Tucker class `\mathcal{H}_r`: tensors whose `t`-matricization has
rank at most `r` at every non-root node `t \in \mathcal{T}^\circ`. -/
def IsFixedRankHT (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [CommRing 𝕜]
    (Ψ : TensorSpace d 𝕜) : Prop :=
  ∀ t ∈ T.nonRootNodes, htRank d t Ψ ≤ r

/-- Definitional characterization of `IsFixedRankHT`. -/
theorem isFixedRankHT_def (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [CommRing 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    IsFixedRankHT T d r Ψ ↔ ∀ t ∈ T.nonRootNodes, htRank d t Ψ ≤ r := Iff.rfl

private lemma toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_apply_symm_apply {m n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    (Matrix.toEuclideanLin.symm f).toEuclideanLin x = f x :=
  congr_fun (congr_arg DFunLike.coe (Matrix.toEuclideanLin.apply_symm_apply f)) x

private lemma toEuclideanLin_mul {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i
  simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_mulVec]

omit [Fintype ι] in
private lemma matricize_sub (d : ι → ℕ) (t : Finset ι) {𝕜 : Type*}
    [AddGroup 𝕜] (Ψ Φ : TensorSpace d 𝕜) :
    matricize d t (Ψ - Φ) = matricize d t Ψ - matricize d t Φ := rfl

private noncomputable def rightProjMat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) : Matrix n n 𝕜 :=
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  Matrix.toEuclideanLin.symm (V.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)

private theorem truncatedSVD_eq_mul_rightProjMat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) :
    A.truncatedSVD r = A * rightProjMat A r := by
  refine Matrix.toEuclideanLin.injective ?_
  ext x
  rw [Matrix.truncatedSVD_def, toEuclideanLin_apply_symm_apply, toEuclideanLin_mul,
    LinearMap.comp_apply, LinearMap.comp_apply]
  have hproj :
      ((A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r}).starProjection :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) x =
      (rightProjMat A r).toEuclideanLin x :=
    (toEuclideanLin_apply_symm_apply _ x).symm
  rw [hproj]

private theorem norm_rightProjMat_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ)
    (x : EuclideanSpace 𝕜 n) :
    ‖(rightProjMat A r).toEuclideanLin x‖ ≤ ‖x‖ := by
  dsimp only [rightProjMat]
  rw [toEuclideanLin_apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le _ x

/-- Orthogonal projector onto the span of the top `r` left singular vectors of `A`. -/
@[expose]
noncomputable def leftProjMat {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) : Matrix m m 𝕜 :=
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let U := Submodule.map A.toEuclideanLin V
  Matrix.toEuclideanLin.symm (U.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m)

/-- Definitional formula for `leftProjMat`. -/
theorem leftProjMat_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) :
    leftProjMat A r = Matrix.toEuclideanLin.symm ((Submodule.map A.toEuclideanLin
      (A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r})).starProjection :
        EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) := rfl

private theorem leftProjMat_mul_eq_mul_rightProjMat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) :
    leftProjMat A r * A = A * rightProjMat A r := by
  refine Matrix.toEuclideanLin.injective ?_
  rw [toEuclideanLin_mul, toEuclideanLin_mul]
  let L := A.toEuclideanLin; let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}; let U := Submodule.map L V
  refine v.toBasis.ext fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, leftProjMat, rightProjMat,
    toEuclideanLin_apply_symm_apply]
  change (U.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) (L (v i)) =
    L ((V.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) (v i))
  by_cases hi : (i : ℕ) < r
  · have hmV : v i ∈ V := v.mem_spanIndices_of_mem hi
    have hV : (V.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) (v i) = v i :=
      Submodule.starProjection_eq_self_iff.mpr hmV
    have hU : (U.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) (L (v i)) =
        L (v i) := Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map_of_mem hmV)
    rw [hV, hU]
  · have hv0 : (V.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) (v i) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).mpr
        (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi)
    rw [hv0, map_zero]
    refine (Submodule.starProjection_apply_eq_zero_iff U).mpr ?_
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩
    have hyspan : y ∈ Submodule.span 𝕜 (v '' {j | (j : ℕ) < r}) := by
      simpa [V, OrthonormalBasis.spanIndices_eq_span] using hy
    clear hy
    induction hyspan using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, hj, rfl⟩
      have hne : j ≠ i := fun hjeq ↦ hi (hjeq ▸ hj)
      have hadj : ⟪L (v j), L (v i)⟫_𝕜 = ⟪(L.adjoint ∘ₗ L) (v j), v i⟫_𝕜 := by
        simp [LinearMap.adjoint_inner_left]
      have hev' : (L.adjoint ∘ₗ L) (v j) =
          (L.isSymmetric_adjoint_comp_self.eigenvalues rfl j : 𝕜) • v j := by
        simp [v, LinearMap.rightSingularBasis_def]
      rw [hadj, hev', inner_smul_left, v.orthonormal.2 hne, mul_zero]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, inner_add_left, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [map_smul, inner_smul_left, ih, mul_zero]

/-- Left-multiplying `A` by `leftProjMat A r` recovers `A.truncatedSVD r`. -/
theorem leftProjMat_mul_eq_truncatedSVD {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) :
    leftProjMat A r * A = A.truncatedSVD r :=
  (leftProjMat_mul_eq_mul_rightProjMat A r).trans (truncatedSVD_eq_mul_rightProjMat A r).symm

/-- `leftProjMat M r` is symmetric over `ℝ`. -/
theorem isSymm_leftProjMat {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) : (leftProjMat M r).IsSymm := by
  refine Matrix.toEuclideanLin.injective ?_
  have hconj : (leftProjMat M r)ᵀ = (leftProjMat M r)ᴴ := by ext a b; rfl
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  let U := Submodule.map M.toEuclideanLin
    (M.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r})
  change ⟪x, (leftProjMat M r).toEuclideanLin y⟫_ℝ = ⟪(leftProjMat M r).toEuclideanLin x, y⟫_ℝ
  dsimp only [leftProjMat]; rw [Matrix.toEuclideanLin.apply_symm_apply]
  exact (U.starProjection_isSymmetric x y).symm

/-- `leftProjMat A r` is idempotent. -/
theorem leftProjMat_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) :
    leftProjMat A r * leftProjMat A r = leftProjMat A r := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
  rw [toEuclideanLin_mul, LinearMap.comp_apply]
  dsimp only [leftProjMat]; rw [Matrix.toEuclideanLin.apply_symm_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

/-- If `Q * A = A`, then `Q * leftProjMat A r = leftProjMat A r`. -/
theorem mul_leftProjMat_eq_of_mul_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ) {Q : Matrix m m 𝕜}
    (hQA : Q * A = A) : Q * leftProjMat A r = leftProjMat A r := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  rw [toEuclideanLin_mul, LinearMap.comp_apply]
  have hy : (leftProjMat A r).toEuclideanLin y ∈ Submodule.map A.toEuclideanLin
      (A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r}) := by
    dsimp only [leftProjMat]; rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact Submodule.starProjection_apply_mem _ y
  rcases hy with ⟨x, _, hx⟩
  rw [← hx, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hQA]

/-- If `Q` is symmetric and `Q * M = M`, then `leftProjMat M r * Q = leftProjMat M r`. -/
theorem leftProjMat_mul_eq_of_isSymm_mul_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) {Q : Matrix m m ℝ}
    (hQsym : Q.IsSymm) (hQM : Q * M = M) : leftProjMat M r * Q = leftProjMat M r := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, hQsym.eq, (isSymm_leftProjMat M r).eq]
  exact mul_leftProjMat_eq_of_mul_eq M r hQM

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm Eckart–Young tail identity for `leftProjMat M r`. -/
theorem frobenius_norm_sub_leftProjMat_mul_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    ‖M - leftProjMat M r * M‖ ^ 2 =
      ∑ i ∈ Finset.Ico r (Fintype.card m), (M.toEuclideanLin.singularValues i) ^ 2 := by
  rw [leftProjMat_mul_eq_truncatedSVD, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  symm; refine Finset.sum_bij_ne_zero (fun i _ hne ↦ ⟨i, by
    by_contra hge; rcases le_or_gt (Fintype.card n) (Fintype.card m) with hnm | hmn
    · have hge_n : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ i := by
        rw [finrank_euclideanSpace]; omega
      exact hne (by simp [M.toEuclideanLin.singularValues_of_finrank_le hge_n])
    · have hge_m : Module.finrank ℝ (EuclideanSpace ℝ m) ≤ i := by
        rw [finrank_euclideanSpace]; omega
      exact hne (by simp [M.toEuclideanLin.singularValues_of_finrank_le_right hge_m])⟩)
    (fun i hi _ ↦ by simp [(Finset.mem_Ico.mp hi).1]) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj hne ↦ ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,
      lt_of_lt_of_le j.isLt (min_le_right _ _)⟩, hne, by ext; rfl⟩) (fun _ _ _ ↦ rfl)

/-- Singular value contraction under left multiplication by a symmetric idempotent projector. -/
theorem singularValues_mul_left_le_of_isSymm_idemp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) {Q : Matrix m m ℝ}
    (hQsym : Q.IsSymm) (hQidemp : Q * Q = Q) (i : ℕ) :
    (Q * M).toEuclideanLin.singularValues i ≤ M.toEuclideanLin.singularValues i := by
  classical
  have hQ_le : ∀ y : EuclideanSpace ℝ m, ‖Q.toEuclideanLin y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    have hconj : Qᵀ = Qᴴ := by ext a b; rfl
    have hadj : LinearMap.adjoint Q.toEuclideanLin = Q.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hconj, hQsym.eq]
    have horth : ⟪Q.toEuclideanLin y, y - Q.toEuclideanLin y⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_right, hadj, map_sub, ← LinearMap.comp_apply,
        ← toEuclideanLin_mul, hQidemp, sub_self, inner_zero_right]
    have hsq : ‖Q.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      conv_rhs => rw [← (by abel : Q.toEuclideanLin y + (y - Q.toEuclideanLin y) = y)]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    simpa [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [toEuclideanLin_mul]
  simpa using LinearMap.singularValues_comp_le Q.toEuclideanLin M.toEuclideanLin hQ_le i

private theorem norm_leftProjMat_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (r : ℕ)
    (y : EuclideanSpace 𝕜 m) :
    ‖(leftProjMat A r).toEuclideanLin y‖ ≤ ‖y‖ := by
  dsimp only [leftProjMat]
  rw [toEuclideanLin_apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le _ y

/-- Single-node rank-`r` SVD truncation projector on mode subset `t`. -/
@[expose]
noncomputable def nodeTruncProj (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) : TensorSpace d 𝕜 :=
  (matricizeLinearEquiv d t 𝕜).symm ((matricize d t Ψ).truncatedSVD r)

/-- Definitional formula for `nodeTruncProj`. -/
theorem nodeTruncProj_def (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    nodeTruncProj d t r Ψ =
      (matricizeLinearEquiv d t 𝕜).symm ((matricize d t Ψ).truncatedSVD r) := rfl

/-- Characterization of `nodeTruncProj` via left-multiplication by `leftProjMat`. -/
theorem nodeTruncProj_eq_matricize_symm_leftProjMat (d : ι → ℕ) (t : Finset ι) (r : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    nodeTruncProj d t r Ψ =
      (matricizeLinearEquiv d t 𝕜).symm
        (leftProjMat (matricize d t Ψ) r * matricize d t Ψ) := by
  rw [nodeTruncProj_def, leftProjMat_mul_eq_truncatedSVD]

private theorem matricize_nodeTruncProj (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    matricize d t (nodeTruncProj d t r Ψ) = (matricize d t Ψ).truncatedSVD r :=
  (matricizeLinearEquiv d t 𝕜).apply_symm_apply _

/-- The `t`-rank of `nodeTruncProj d t r Ψ` is at most `r`. -/
theorem htRank_nodeTruncProj_le (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    htRank d t (nodeTruncProj d t r Ψ) ≤ r := by
  rw [htRank_def, matricize_nodeTruncProj]
  exact Matrix.rank_truncatedSVD_le _ r

open scoped Matrix.Norms.Frobenius in
/-- Exact squared `L^2` truncation error of `nodeTruncProj d t r` equals the tail sum of squared
hierarchical singular values at node `t`. -/
theorem norm_sub_nodeTruncProj_sq (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ)‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (ColIdx d t)) (Fintype.card (RowIdx d t))) ↦
            r ≤ (j : ℕ)),
        (hsvdSingularValues d t Ψ j) ^ 2 := by
  have hsub : WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ) =
      WithLp.toLp 2 (Ψ - nodeTruncProj d t r Ψ) := rfl
  rw [hsub, ← frobenius_norm_matricize_sq d t, matricize_sub, matricize_nodeTruncProj]
  exact Matrix.frobenius_norm_sub_truncatedSVD_sq (matricize d t Ψ) r

private noncomputable def rightOpOfSubset (d : ι → ℕ) {s t : Finset ι} (hst : s ⊆ t)
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ) :
    Matrix (ColIdx d s) (ColIdx d s) 𝕜 :=
  let Q := rightProjMat A r
  Matrix.of fun c₁ c₂ ↦
    if ∀ j : {j : ι // j ∉ s}, j.val ∈ t → c₁ j = c₂ j then
      Q (fun k : {k : ι // k ∉ t} ↦ c₁ ⟨k.val, fun hk ↦ k.property (hst hk)⟩)
        (fun k : {k : ι // k ∉ t} ↦ c₂ ⟨k.val, fun hk ↦ k.property (hst hk)⟩)
    else 0

private theorem matricize_nodeTruncProj_of_subset (d : ι → ℕ) {s t : Finset ι} (hst : s ⊆ t)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    matricize d s (nodeTruncProj d t r Ψ) =
      matricize d s Ψ * rightOpOfSubset d hst (matricize d t Ψ) r := by
  ext rs cs
  simp only [matricize_apply, nodeTruncProj_def, matricizeLinearEquiv_symm_apply,
    truncatedSVD_eq_mul_rightProjMat, Matrix.mul_apply, rightOpOfSubset, Matrix.of_apply]
  let idx0 := splitIndexEquiv d s (rs, cs)
  let r_t : RowIdx d t := fun i ↦ idx0 i.val
  have hrow : ((splitIndexEquiv d t).symm idx0).1 = r_t := rfl
  rw [hrow]
  let φ : ColIdx d t → ColIdx d s := fun k j ↦
    if hj : j.val ∈ t then cs j else k ⟨j.val, hj⟩
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    ext k
    have hk := congr_fun h ⟨k.val, fun hk ↦ k.property (hst hk)⟩
    simp only [φ, k.property, ↓reduceDIte] at hk
    exact Fin.val_eq_of_eq hk
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcond : ∀ j : {j : ι // j ∉ s}, j.val ∈ t → φ k j = cs j := by
      intro j hj
      simp only [φ, hj, ↓reduceDIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hcol : (fun k' : {k' : ι // k' ∉ t} ↦ φ k ⟨k'.val, fun hk ↦ k'.property (hst hk)⟩) =
        k := by
      ext k'
      simp only [φ, k'.property, ↓reduceDIte]
    rw [hcol]
    refine congr_arg₂ (· * ·) ?_ ?_
    · congr 1
      ext i
      rw [splitIndexEquiv_apply, splitIndexEquiv_apply]
      dsimp only [r_t, idx0, φ]
      rw [splitIndexEquiv_apply]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · exact absurd (hst h3) h1
      · rfl
    · congr 1
      ext j
      have hnj : j.val ∉ s := fun hj ↦ j.property (hst hj)
      simp [splitIndexEquiv_symm_apply_snd, splitIndexEquiv_apply, hnj]
  · intro c' _ hnotmem
    have hnot : ¬ ∀ j : {j : ι // j ∉ s}, j.val ∈ t → c' j = cs j := by
      intro hall
      apply hnotmem
      rw [Finset.mem_image]
      refine ⟨fun k ↦ c' ⟨k.val, fun hk ↦ k.property (hst hk)⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j.val ∈ t
      · simp only [φ, hj, ↓reduceDIte]
        exact Fin.val_eq_of_eq (hall j hj).symm
      · simp only [φ, hj, ↓reduceDIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]

private theorem norm_rightOpOfSubset_toEuclideanLin_le (d : ι → ℕ) {s t : Finset ι} (hst : s ⊆ t)
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ)
    (y : EuclideanSpace 𝕜 (ColIdx d s)) :
    ‖(rightOpOfSubset d hst A r).toEuclideanLin y‖ ≤ ‖y‖ := by
  let Diff := (j : {j : ι // j ∈ t ∧ j ∉ s}) → Fin (d j.val)
  let eFun : Diff × ColIdx d t → ColIdx d s := fun p j ↦
    if hj : j.val ∈ t then p.1 ⟨j.val, ⟨hj, j.property⟩⟩ else p.2 ⟨j.val, hj⟩
  let e : (Diff × ColIdx d t) ≃ ColIdx d s :=
    { toFun := eFun
      invFun := fun c ↦
        (fun j ↦ c ⟨j.val, j.property.2⟩, fun k ↦ c ⟨k.val, fun hk ↦ k.property (hst hk)⟩)
      left_inv := fun p ↦ by
        ext j
        · simp [eFun, j.property.1]
        · simp [eFun, j.property]
      right_inv := fun c ↦ by
        ext j
        by_cases hj : j.val ∈ t <;> simp [eFun, hj] }
  have he_apply : ∀ p j, e p j = eFun p j := fun _ _ ↦ rfl
  have hsq_lhs : ‖(rightOpOfSubset d hst A r).toEuclideanLin y‖ ^ 2 =
      ∑ w : Diff, ‖(rightProjMat A r).toEuclideanLin
        (WithLp.toLp 2 fun k : ColIdx d t ↦ y.ofLp (e (w, k)))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun c ↦ ‖((rightOpOfSubset d hst A r).toEuclideanLin y).ofLp c‖ ^ 2)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, rightOpOfSubset,
      Matrix.of_apply]
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type]
    have houter : ∀ w' : Diff,
        (∑ k' : ColIdx d t,
          (if ∀ j : {j : ι // j ∉ s}, j.val ∈ t → e (w, k) j = e (w', k') j then
            rightProjMat A r (fun k₁ ↦ e (w, k) ⟨k₁.val, fun hk ↦ k₁.property (hst hk)⟩)
              (fun k₂ ↦ e (w', k') ⟨k₂.val, fun hk ↦ k₂.property (hst hk)⟩)
          else 0) * y.ofLp (e (w', k'))) =
        if w' = w then
          ∑ k' : ColIdx d t, rightProjMat A r k k' * y.ofLp (e (w, k'))
        else 0 := by
      intro w'
      by_cases hww : w' = w
      · subst w'
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hcond : ∀ j : {j : ι // j ∉ s}, j.val ∈ t → e (w, k) j = e (w, k') j := by
          intro j hj
          simp only [he_apply, eFun, hj, ↓reduceDIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hk1 :
            (fun k₁ : {k₁ : ι // k₁ ∉ t} ↦ e (w, k) ⟨k₁.val, fun hk ↦ k₁.property (hst hk)⟩) =
                k := by
          ext k₁; simp only [he_apply, eFun, k₁.property, ↓reduceDIte]
        have hk2 :
            (fun k₂ : {k₂ : ι // k₂ ∉ t} ↦ e (w, k') ⟨k₂.val, fun hk ↦ k₂.property (hst hk)⟩) =
                k' := by
          ext k₂; simp only [he_apply, eFun, k₂.property, ↓reduceDIte]
        rw [hk1, hk2]
      · simp only [hww, ↓reduceIte]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hnot : ¬ ∀ j : {j : ι // j ∉ s}, j.val ∈ t → e (w, k) j = e (w', k') j := by
          intro hall
          apply hww
          ext j
          have h1 := hall ⟨j.val, j.property.2⟩ j.property.1
          simp only [he_apply, eFun, j.property.1, ↓reduceDIte] at h1
          exact Fin.val_eq_of_eq h1.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    simp_rw [houter]
    simp
  have hsq_rhs : ‖y‖ ^ 2 =
      ∑ w : Diff, ‖WithLp.toLp 2 fun k : ColIdx d t ↦ y.ofLp (e (w, k))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun c ↦ ‖y.ofLp c‖ ^ 2)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
  have hle_sq : ‖(rightOpOfSubset d hst A r).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [hsq_lhs, hsq_rhs]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact norm_rightProjMat_toEuclideanLin_le A r _)
  nlinarith [norm_nonneg ((rightOpOfSubset d hst A r).toEuclideanLin y), norm_nonneg y]

/-- Hierarchical singular values at any sub-node `s \subseteq t` do not increase under
`nodeTruncProj d t r`. -/
theorem hsvdSingularValues_nodeTruncProj_le_of_subset (d : ι → ℕ) {s t : Finset ι} (hst : s ⊆ t)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) (α : ℕ) :
    hsvdSingularValues d s (nodeTruncProj d t r Ψ) α ≤ hsvdSingularValues d s Ψ α := by
  rw [hsvdSingularValues_def, hsvdSingularValues_def, matricize_nodeTruncProj_of_subset d hst r Ψ,
    toEuclideanLin_mul]
  simpa only [one_mul] using LinearMap.singularValues_comp_le_right
    (Matrix.toEuclideanLin (matricize d s Ψ))
    (Matrix.toEuclideanLin (rightOpOfSubset d hst (matricize d t Ψ) r))
    zero_le_one (fun x ↦ by
      simpa only [one_mul] using
        norm_rightOpOfSubset_toEuclideanLin_le d hst (matricize d t Ψ) r x) α

/-- Hierarchical rank at any sub-node `s \subseteq t` does not increase under
`nodeTruncProj d t r`. -/
theorem htRank_nodeTruncProj_le_of_subset (d : ι → ℕ) {s t : Finset ι} (hst : s ⊆ t)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    htRank d s (nodeTruncProj d t r Ψ) ≤ htRank d s Ψ := by
  rw [htRank_def, htRank_def, matricize_nodeTruncProj_of_subset d hst r Ψ]
  exact Matrix.rank_mul_le_left _ _

private noncomputable def leftOpOfSuperset (d : ι → ℕ) {t s : Finset ι} (hts : t ⊆ s)
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ) :
    Matrix (RowIdx d s) (RowIdx d s) 𝕜 :=
  let P := leftProjMat A r
  Matrix.of fun r₁ r₂ ↦
    if ∀ i : {i : ι // i ∈ s}, i.val ∉ t → r₁ i = r₂ i then
      P (fun k : {k : ι // k ∈ t} ↦ r₁ ⟨k.val, hts k.property⟩)
        (fun k : {k : ι // k ∈ t} ↦ r₂ ⟨k.val, hts k.property⟩)
    else 0

private theorem matricize_nodeTruncProj_of_superset (d : ι → ℕ) {t s : Finset ι} (hts : t ⊆ s)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    matricize d s (nodeTruncProj d t r Ψ) =
      leftOpOfSuperset d hts (matricize d t Ψ) r * matricize d s Ψ := by
  ext rs cs
  simp only [matricize_apply, nodeTruncProj_def, matricizeLinearEquiv_symm_apply,
    truncatedSVD_eq_mul_rightProjMat, ← leftProjMat_mul_eq_mul_rightProjMat,
    Matrix.mul_apply, leftOpOfSuperset, Matrix.of_apply]
  let idx0 := splitIndexEquiv d s (rs, cs)
  let c_t : ColIdx d t := fun j ↦ idx0 j.val
  have hcol : ((splitIndexEquiv d t).symm idx0).2 = c_t := rfl
  rw [hcol]
  let φ : RowIdx d t → RowIdx d s := fun k i ↦
    if hi : i.val ∈ t then k ⟨i.val, hi⟩ else rs i
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    ext k
    have hk := congr_fun h ⟨k.val, hts k.property⟩
    simp only [φ, k.property, ↓reduceDIte] at hk
    exact Fin.val_eq_of_eq hk
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcond : ∀ i : {i : ι // i ∈ s}, i.val ∉ t → rs i = φ k i := by
      intro i hi
      simp only [φ, hi, ↓reduceDIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hrow : (fun k' : {k' : ι // k' ∈ t} ↦ φ k ⟨k'.val, hts k'.property⟩) = k := by
      ext k'
      simp only [φ, k'.property, ↓reduceDIte]
    rw [hrow]
    refine congr_arg₂ (· * ·) ?_ ?_
    · congr 1
      ext i
      simp [splitIndexEquiv_symm_apply_fst, splitIndexEquiv_apply, hts i.property]
    · congr 1
      ext i
      rw [splitIndexEquiv_apply, splitIndexEquiv_apply]
      dsimp only [c_t, idx0, φ]
      rw [splitIndexEquiv_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hts h1) h2
      · rfl
      · rfl
  · intro r' _ hnotmem
    have hnot : ¬ ∀ i : {i : ι // i ∈ s}, i.val ∉ t → rs i = r' i := by
      intro hall
      apply hnotmem
      rw [Finset.mem_image]
      refine ⟨fun k ↦ r' ⟨k.val, hts k.property⟩, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i.val ∈ t
      · simp only [φ, hi, ↓reduceDIte]
      · simp only [φ, hi, ↓reduceDIte]
        exact Fin.val_eq_of_eq (hall i hi)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]

private theorem norm_leftOpOfSuperset_toEuclideanLin_le (d : ι → ℕ) {t s : Finset ι} (hts : t ⊆ s)
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ)
    (y : EuclideanSpace 𝕜 (RowIdx d s)) :
    ‖(leftOpOfSuperset d hts A r).toEuclideanLin y‖ ≤ ‖y‖ := by
  let DiffRow := (i : {i : ι // i ∈ s ∧ i ∉ t}) → Fin (d i.val)
  let eFun : RowIdx d t × DiffRow → RowIdx d s := fun p i ↦
    if hi : i.val ∈ t then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val, ⟨i.property, hi⟩⟩
  let e : (RowIdx d t × DiffRow) ≃ RowIdx d s :=
    { toFun := eFun
      invFun := fun r' ↦
        (fun k ↦ r' ⟨k.val, hts k.property⟩, fun i ↦ r' ⟨i.val, i.property.1⟩)
      left_inv := fun p ↦ by
        ext i
        · simp [eFun, i.property]
        · simp [eFun, i.property.2]
      right_inv := fun r' ↦ by
        ext i
        by_cases hi : i.val ∈ t <;> simp [eFun, hi] }
  have he_apply : ∀ p i, e p i = eFun p i := fun _ _ ↦ rfl
  have hsq_lhs : ‖(leftOpOfSuperset d hts A r).toEuclideanLin y‖ ^ 2 =
      ∑ w : DiffRow, ‖(leftProjMat A r).toEuclideanLin
        (WithLp.toLp 2 fun k : RowIdx d t ↦ y.ofLp (e (k, w)))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun r' ↦ ‖((leftOpOfSuperset d hts A r).toEuclideanLin y).ofLp r'‖ ^ 2)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, leftOpOfSuperset,
      Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have houter : ∀ w' : DiffRow,
        (∑ k' : RowIdx d t,
          (if ∀ i : {i : ι // i ∈ s}, i.val ∉ t → e (k, w) i = e (k', w') i then
            leftProjMat A r (fun k₁ ↦ e (k, w) ⟨k₁.val, hts k₁.property⟩)
              (fun k₂ ↦ e (k', w') ⟨k₂.val, hts k₂.property⟩)
          else 0) * y.ofLp (e (k', w'))) =
        if w' = w then
          ∑ k' : RowIdx d t, leftProjMat A r k k' * y.ofLp (e (k', w))
        else 0 := by
      intro w'
      by_cases hww : w' = w
      · subst w'
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hcond : ∀ i : {i : ι // i ∈ s}, i.val ∉ t → e (k, w) i = e (k', w) i := by
          intro i hi
          simp only [he_apply, eFun, hi, ↓reduceDIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hk1 : (fun k₁ : {k₁ : ι // k₁ ∈ t} ↦ e (k, w) ⟨k₁.val, hts k₁.property⟩) = k := by
          ext k₁; simp only [he_apply, eFun, k₁.property, ↓reduceDIte]
        have hk2 : (fun k₂ : {k₂ : ι // k₂ ∈ t} ↦ e (k', w) ⟨k₂.val, hts k₂.property⟩) = k' := by
          ext k₂; simp only [he_apply, eFun, k₂.property, ↓reduceDIte]
        rw [hk1, hk2]
      · simp only [hww, ↓reduceIte]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hnot : ¬ ∀ i : {i : ι // i ∈ s}, i.val ∉ t → e (k, w) i = e (k', w') i := by
          intro hall
          apply hww
          ext i
          have h1 := hall ⟨i.val, i.property.1⟩ i.property.2
          simp only [he_apply, eFun, i.property.2, ↓reduceDIte] at h1
          exact Fin.val_eq_of_eq h1.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    simp_rw [houter]
    simp
  have hsq_rhs : ‖y‖ ^ 2 =
      ∑ w : DiffRow, ‖WithLp.toLp 2 fun k : RowIdx d t ↦ y.ofLp (e (k, w))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun r' ↦ ‖y.ofLp r'‖ ^ 2)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
  have hle_sq : ‖(leftOpOfSuperset d hts A r).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [hsq_lhs, hsq_rhs]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact norm_leftProjMat_toEuclideanLin_le A r _)
  nlinarith [norm_nonneg ((leftOpOfSuperset d hts A r).toEuclideanLin y), norm_nonneg y]

private theorem hsvdSingularValues_nodeTruncProj_le_of_superset (d : ι → ℕ) {t s : Finset ι}
    (hts : t ⊆ s) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) (α : ℕ) :
    hsvdSingularValues d s (nodeTruncProj d t r Ψ) α ≤ hsvdSingularValues d s Ψ α := by
  rw [hsvdSingularValues_def, hsvdSingularValues_def,
    matricize_nodeTruncProj_of_superset d hts r Ψ, toEuclideanLin_mul]
  have hC : ∀ y : EuclideanSpace 𝕜 (RowIdx d s),
      ‖(Matrix.toEuclideanLin (leftOpOfSuperset d hts (matricize d t Ψ) r)) y‖ ≤ 1 * ‖y‖ := by
    intro y
    rw [one_mul]
    exact norm_leftOpOfSuperset_toEuclideanLin_le d hts (matricize d t Ψ) r y
  have hle := LinearMap.singularValues_comp_le
    (Matrix.toEuclideanLin (leftOpOfSuperset d hts (matricize d t Ψ) r))
    (Matrix.toEuclideanLin (matricize d s Ψ)) hC α
  simpa only [one_mul] using hle

private noncomputable def rightOpOfDisjoint (d : ι → ℕ) {s t : Finset ι} (hst : Disjoint s t)
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ) :
    Matrix (ColIdx d s) (ColIdx d s) 𝕜 :=
  let P := leftProjMat A r
  Matrix.of fun c₁ c₂ ↦
    if ∀ j : {j : ι // j ∉ s}, j.val ∉ t → c₁ j = c₂ j then
      P (fun i : {i : ι // i ∈ t} ↦ c₂ ⟨i.val, Finset.disjoint_right.mp hst i.property⟩)
        (fun i : {i : ι // i ∈ t} ↦ c₁ ⟨i.val, Finset.disjoint_right.mp hst i.property⟩)
    else 0

private theorem matricize_nodeTruncProj_of_disjoint (d : ι → ℕ) {s t : Finset ι}
    (hst : Disjoint s t) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    matricize d s (nodeTruncProj d t r Ψ) =
      matricize d s Ψ * rightOpOfDisjoint d hst (matricize d t Ψ) r := by
  ext rs cs
  simp only [matricize_apply, nodeTruncProj_def, matricizeLinearEquiv_symm_apply,
    truncatedSVD_eq_mul_rightProjMat, ← leftProjMat_mul_eq_mul_rightProjMat,
    Matrix.mul_apply, rightOpOfDisjoint, Matrix.of_apply]
  let idx0 := splitIndexEquiv d s (rs, cs)
  let c_t : ColIdx d t := fun j ↦ idx0 j.val
  have hcol : ((splitIndexEquiv d t).symm idx0).2 = c_t := rfl
  rw [hcol]
  let φ : RowIdx d t → ColIdx d s := fun k j ↦
    if hj : j.val ∈ t then k ⟨j.val, hj⟩ else cs j
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    ext i
    have hi := congr_fun h ⟨i.val, Finset.disjoint_right.mp hst i.property⟩
    simp only [φ, i.property, ↓reduceDIte] at hi
    exact Fin.val_eq_of_eq hi
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcond : ∀ j : {j : ι // j ∉ s}, j.val ∉ t → φ k j = cs j := by
      intro j hj
      simp only [φ, hj, ↓reduceDIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hrow :
        (fun i : {i : ι // i ∈ t} ↦ φ k ⟨i.val, Finset.disjoint_right.mp hst i.property⟩) = k := by
      ext i
      simp only [φ, i.property, ↓reduceDIte]
    rw [hrow, mul_comm]
    refine congr_arg₂ (· * ·) ?_ ?_
    · congr 1
      ext i
      rw [splitIndexEquiv_apply, splitIndexEquiv_apply]
      dsimp only [c_t, idx0, φ]
      rw [splitIndexEquiv_apply]
      split_ifs with h1 h2 h3
      · exact absurd h2 (Finset.disjoint_right.mp hst h1)
      · rfl
      · rfl
      · rfl
    · congr 1
      ext i
      simp [splitIndexEquiv_symm_apply_fst, splitIndexEquiv_apply,
        Finset.disjoint_right.mp hst i.property]
  · intro c' _ hnotmem
    have hnot : ¬ ∀ j : {j : ι // j ∉ s}, j.val ∉ t → c' j = cs j := by
      intro hall
      apply hnotmem
      rw [Finset.mem_image]
      refine ⟨fun i ↦ c' ⟨i.val, Finset.disjoint_right.mp hst i.property⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j.val ∈ t
      · simp only [φ, hj, ↓reduceDIte]
      · simp only [φ, hj, ↓reduceDIte]
        exact Fin.val_eq_of_eq (hall j hj).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]

private theorem norm_conjTranspose_leftProjMat_toEuclideanLin_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜)
    (r : ℕ) (x : EuclideanSpace 𝕜 m) :
    ‖(leftProjMat A r)ᵀ.toEuclideanLin x‖ ≤ ‖x‖ := by
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 fun i ↦ star (x.ofLp i)
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp [y]
  have hP_herm : (leftProjMat A r).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    let v := A.toEuclideanLin.rightSingularBasis
    let V := v.spanIndices {i | (i : ℕ) < r}
    let U := Submodule.map A.toEuclideanLin V
    have hP_eq : ∀ a b, leftProjMat A r a b =
        inner 𝕜 (EuclideanSpace.single a 1) (U.starProjection (EuclideanSpace.single b 1)) := by
      intro a b
      have hcol : (leftProjMat A r).toEuclideanLin (EuclideanSpace.single b 1) =
          U.starProjection (EuclideanSpace.single b 1) := by
        dsimp only [leftProjMat, U, V]
        exact toEuclideanLin_apply_symm_apply _ _
      rw [← hcol, PiLp.inner_apply, Finset.sum_eq_single a]
      · simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_single]
      · intro c _ hca
        simp [Ne.symm hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hP_eq i j, hP_eq j i, ← inner_conj_symm, ← RCLike.star_def, star_star]
    exact U.starProjection_isSymmetric (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hout_norm : ‖(leftProjMat A r)ᵀ.toEuclideanLin x‖ =
      ‖(leftProjMat A r).toEuclideanLin y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : ((leftProjMat A r)ᵀ.toEuclideanLin x).ofLp i =
        star (((leftProjMat A r).toEuclideanLin y).ofLp i) := by
      simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        y, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj := congr_fun (congr_fun hP_herm.eq i) j
      simp only [Matrix.conjTranspose_apply] at hconj
      simp only [← hconj, star_star]
    rw [hentry, norm_star]
  rw [hout_norm, ← hy_norm]
  exact norm_leftProjMat_toEuclideanLin_le A r y

private theorem norm_rightOpOfDisjoint_toEuclideanLin_le (d : ι → ℕ) {s t : Finset ι}
    (hst : Disjoint s t) {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (RowIdx d t) (ColIdx d t) 𝕜) (r : ℕ)
    (y : EuclideanSpace 𝕜 (ColIdx d s)) :
    ‖(rightOpOfDisjoint d hst A r).toEuclideanLin y‖ ≤ ‖y‖ := by
  let Rem := (j : {j : ι // j ∉ s ∧ j ∉ t}) → Fin (d j.val)
  let eFun : RowIdx d t × Rem → ColIdx d s := fun p j ↦
    if hj : j.val ∈ t then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val, ⟨j.property, hj⟩⟩
  let e : (RowIdx d t × Rem) ≃ ColIdx d s :=
    { toFun := eFun
      invFun := fun c ↦
        (fun i ↦ c ⟨i.val, Finset.disjoint_right.mp hst i.property⟩, fun j ↦ c ⟨j.val,
            j.property.1⟩)
      left_inv := fun p ↦ by
        ext i
        · simp [eFun, i.property]
        · simp [eFun, i.property.2]
      right_inv := fun c ↦ by
        ext j
        by_cases hj : j.val ∈ t <;> simp [eFun, hj] }
  have he_apply : ∀ p j, e p j = eFun p j := fun _ _ ↦ rfl
  have hsq_lhs : ‖(rightOpOfDisjoint d hst A r).toEuclideanLin y‖ ^ 2 =
      ∑ w : Rem, ‖(leftProjMat A r)ᵀ.toEuclideanLin
        (WithLp.toLp 2 fun i : RowIdx d t ↦ y.ofLp (e (i, w)))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun c ↦ ‖((rightOpOfDisjoint d hst A r).toEuclideanLin y).ofLp c‖ ^ 2)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, rightOpOfDisjoint,
      Matrix.of_apply, Matrix.transpose_apply]
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have houter : ∀ w' : Rem,
        (∑ i' : RowIdx d t,
          (if ∀ j : {j : ι // j ∉ s}, j.val ∉ t → e (i, w) j = e (i', w') j then
            leftProjMat A r (fun i₂ ↦ e (i', w') ⟨i₂.val, Finset.disjoint_right.mp hst i₂.property⟩)
              (fun i₁ ↦ e (i, w) ⟨i₁.val, Finset.disjoint_right.mp hst i₁.property⟩)
          else 0) * y.ofLp (e (i', w'))) =
        if w' = w then
          ∑ i' : RowIdx d t, leftProjMat A r i' i * y.ofLp (e (i', w))
        else 0 := by
      intro w'
      by_cases hww : w' = w
      · subst w'
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        have hcond : ∀ j : {j : ι // j ∉ s}, j.val ∉ t → e (i, w) j = e (i', w) j := by
          intro j hj
          simp only [he_apply, eFun, hj, ↓reduceDIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hi1 : (fun i₁ : {i₁ : ι // i₁ ∈ t} ↦
              e (i, w) ⟨i₁.val, Finset.disjoint_right.mp hst i₁.property⟩) = i := by
          ext i₁; simp only [he_apply, eFun, i₁.property, ↓reduceDIte]
        have hi2 : (fun i₂ : {i₂ : ι // i₂ ∈ t} ↦
              e (i', w) ⟨i₂.val, Finset.disjoint_right.mp hst i₂.property⟩) = i' := by
          ext i₂; simp only [he_apply, eFun, i₂.property, ↓reduceDIte]
        rw [hi1, hi2]
      · simp only [hww, ↓reduceIte]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hnot : ¬ ∀ j : {j : ι // j ∉ s}, j.val ∉ t → e (i, w) j = e (i', w') j := by
          intro hall
          apply hww
          ext j
          have h1 := hall ⟨j.val, j.property.1⟩ j.property.2
          simp only [he_apply, eFun, j.property.2, ↓reduceDIte] at h1
          exact Fin.val_eq_of_eq h1.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    simp_rw [houter]
    simp
  have hsq_rhs : ‖y‖ ^ 2 =
      ∑ w : Rem, ‖WithLp.toLp 2 fun i : RowIdx d t ↦ y.ofLp (e (i, w))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← e.sum_comp (fun c ↦ ‖y.ofLp c‖ ^ 2)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
  have hle_sq : ‖(rightOpOfDisjoint d hst A r).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [hsq_lhs, hsq_rhs]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact norm_conjTranspose_leftProjMat_toEuclideanLin_le A r _)
  nlinarith [norm_nonneg ((rightOpOfDisjoint d hst A r).toEuclideanLin y), norm_nonneg y]

/-- Hierarchical singular values at any disjoint node `s` (`Disjoint s t`) do not increase under
`nodeTruncProj d t r`. -/
theorem hsvdSingularValues_nodeTruncProj_le_of_disjoint (d : ι → ℕ) {s t : Finset ι}
    (hst : Disjoint s t) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) (α : ℕ) :
    hsvdSingularValues d s (nodeTruncProj d t r Ψ) α ≤ hsvdSingularValues d s Ψ α := by
  rw [hsvdSingularValues_def, hsvdSingularValues_def,
    matricize_nodeTruncProj_of_disjoint d hst r Ψ, toEuclideanLin_mul]
  simpa only [one_mul] using LinearMap.singularValues_comp_le_right
    (Matrix.toEuclideanLin (matricize d s Ψ))
    (Matrix.toEuclideanLin (rightOpOfDisjoint d hst (matricize d t Ψ) r))
    zero_le_one (fun x ↦ by
      simpa only [one_mul] using
        norm_rightOpOfDisjoint_toEuclideanLin_le d hst (matricize d t Ψ) r x) α

/-- Hierarchical rank at any disjoint node `s` (`Disjoint s t`) does not increase under
`nodeTruncProj d t r`. -/
theorem htRank_nodeTruncProj_le_of_disjoint (d : ι → ℕ) {s t : Finset ι} (hst : Disjoint s t)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    htRank d s (nodeTruncProj d t r Ψ) ≤ htRank d s Ψ := by
  rw [htRank_def, htRank_def, matricize_nodeTruncProj_of_disjoint d hst r Ψ]
  exact Matrix.rank_mul_le_left _ _

/-- Auxiliary fold of `nodeTruncProj` along a list of tree nodes. -/
@[expose]
noncomputable def hsvdTruncList (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] :
    List (Finset ι) → TensorSpace d 𝕜 → TensorSpace d 𝕜
  | [], Ψ => Ψ
  | t :: ts, Ψ => hsvdTruncList d r ts (nodeTruncProj d t r Ψ)

/-- Bottom-up Hierarchical Singular Value Decomposition (HSVD) truncation operator `\Pi_r`
(Grasedyck 2010, Algorithm 2), folding single-node rank-`r` SVD projections along
`T.bottomUpList`. -/
@[expose]
noncomputable def hsvdTrunc (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) : TensorSpace d 𝕜 :=
  hsvdTruncList d r T.bottomUpList Ψ

/-- Definitional formula for `hsvdTrunc`. -/
theorem hsvdTrunc_def (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    hsvdTrunc T d r Ψ = hsvdTruncList d r T.bottomUpList Ψ := rfl

private theorem htRank_hsvdTruncList_le_of_not_ssubset (T : DimensionTree ι) (d : ι → ℕ)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] {t₀ : Finset ι} (ht₀ : t₀ ∈ T.nonRootNodes) :
    ∀ {ts : List (Finset ι)},
      (∀ s ∈ ts, s ∈ T.nonRootNodes ∧ ¬ s ⊆ t₀) →
      ∀ {Φ : TensorSpace d 𝕜}, htRank d t₀ Φ ≤ r →
      htRank d t₀ (hsvdTruncList d r ts Φ) ≤ r
  | [], _, _, hΦ => hΦ
  | s :: ts, hts, Φ, hΦ => by
    obtain ⟨hs_mem, hs_nsub⟩ := hts s (List.mem_cons_self ..)
    have hstep : htRank d t₀ (nodeTruncProj d s r Φ) ≤ r := by
      rcases T.laminar_nonRootNodes ht₀ hs_mem with ht₀s | hst₀ | hdisj
      · exact le_trans (htRank_nodeTruncProj_le_of_subset d ht₀s r Φ) hΦ
      · exact absurd hst₀ hs_nsub
      · exact le_trans (htRank_nodeTruncProj_le_of_disjoint d hdisj r Φ) hΦ
    exact htRank_hsvdTruncList_le_of_not_ssubset T d r ht₀
      (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu)) hstep

private theorem htRank_hsvdTruncList_le (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] :
    ∀ {L : List (Finset ι)},
      L.Pairwise (fun s t ↦ s.card ≤ t.card) →
      L.Nodup →
      (∀ t ∈ L, t ∈ T.nonRootNodes) →
      ∀ (Ψ : TensorSpace d 𝕜) {t : Finset ι}, t ∈ L →
      htRank d t (hsvdTruncList d r L Ψ) ≤ r
  | [], _, _, _, _, _, ht => by simp at ht
  | t₀ :: ts, hpair, hnodup, hmem, Ψ, t, ht => by
    cases hpair with
    | cons hp1 hp2 =>
      cases hnodup with
      | cons hn1 hn2 =>
        rw [List.mem_cons] at ht
        rcases ht with hteq | ht_ts
        · subst t
          have ht₀_mem := hmem t₀ (List.mem_cons_self ..)
          have hts_cond : ∀ s ∈ ts, s ∈ T.nonRootNodes ∧ ¬ s ⊆ t₀ := by
            intro s hs
            refine ⟨hmem s (List.mem_cons_of_mem _ hs), fun hsub ↦ ?_⟩
            have hne : s ≠ t₀ := fun hseq ↦ hn1 s (hseq ▸ hs) hseq.symm
            have hlt : s.card < t₀.card :=
              Finset.card_lt_card ⟨hsub, fun hsup ↦ hne (Finset.Subset.antisymm hsub hsup)⟩
            have hge : t₀.card ≤ s.card := hp1 s hs
            omega
          exact htRank_hsvdTruncList_le_of_not_ssubset T d r ht₀_mem hts_cond
            (htRank_nodeTruncProj_le d t₀ r Ψ)
        · exact htRank_hsvdTruncList_le T d r hp2 hn2
            (fun u hu ↦ hmem u (List.mem_cons_of_mem _ hu)) (nodeTruncProj d t₀ r Ψ) ht_ts

/-- Bottom-up HSVD truncation `hsvdTrunc T d r Ψ` always belongs to the fixed-rank Hierarchical
Tucker class `\mathcal{H}_r` (`IsFixedRankHT T d r`). -/
theorem isFixedRankHT_hsvdTrunc (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    IsFixedRankHT T d r (hsvdTrunc T d r Ψ) := by
  intro t ht
  exact htRank_hsvdTruncList_le T d r T.pairwise_card_bottomUpList T.nodup_bottomUpList
    (fun s hs ↦ T.mem_bottomUpList_iff.mp hs) Ψ (T.mem_bottomUpList_iff.mpr ht)

private noncomputable def tailSumSq (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) : ℝ :=
  ∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card (ColIdx d t)) (Fintype.card (RowIdx d t))) ↦ r ≤ (j : ℕ)),
    (hsvdSingularValues d t Ψ j) ^ 2

private theorem mem_leftRange_nodeTruncProj (d : ι → ℕ) (t : Finset ι) (r : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) :
    let A := matricize d t Ψ
    let V := A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r}
    let U := Submodule.map A.toEuclideanLin V
    ∀ c : ColIdx d t,
      WithLp.toLp 2 (fun row : RowIdx d t ↦ matricize d t (nodeTruncProj d t r Ψ) row c) ∈ U := by
  intro A V U c
  rw [matricize_nodeTruncProj]
  have hcol : WithLp.toLp 2 (fun row : RowIdx d t ↦ (A.truncatedSVD r) row c) =
      (A.truncatedSVD r).toEuclideanLin (EuclideanSpace.single c 1) := by
    ext row
    simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_single]
  rw [hcol, Matrix.truncatedSVD_def, toEuclideanLin_apply_symm_apply,
    LinearMap.comp_apply]
  exact Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem V _)

private theorem mem_leftRange_of_subset (d : ι → ℕ) {t₀ s : Finset ι} (ht₀s : t₀ ⊆ s)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (U : Submodule 𝕜 (EuclideanSpace 𝕜 (RowIdx d t₀)))
    {Φ : TensorSpace d 𝕜}
    (hΦ : ∀ c : ColIdx d t₀, WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Φ row c) ∈ U)
    (c : ColIdx d t₀) :
    WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ (nodeTruncProj d s r Φ) row c) ∈ U := by
  rw [matricize_nodeTruncProj_of_subset d ht₀s r Φ]
  let Q := rightOpOfSubset d ht₀s (matricize d s Φ) r
  have hvec : WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ (matricize d t₀ Φ * Q) row c) =
      ∑ c' : ColIdx d t₀, Q c' c •
        WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Φ row c') := by
    ext row
    simp only [Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hvec]
  exact Submodule.sum_mem U fun c' _ ↦ Submodule.smul_mem U _ (hΦ c')

private theorem mem_leftRange_of_disjoint (d : ι → ℕ) {t₀ s : Finset ι} (hdisj : Disjoint t₀ s)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (U : Submodule 𝕜 (EuclideanSpace 𝕜 (RowIdx d t₀)))
    {Φ : TensorSpace d 𝕜}
    (hΦ : ∀ c : ColIdx d t₀, WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Φ row c) ∈ U)
    (c : ColIdx d t₀) :
    WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ (nodeTruncProj d s r Φ) row c) ∈ U := by
  rw [matricize_nodeTruncProj_of_disjoint d hdisj r Φ]
  let Q := rightOpOfDisjoint d hdisj (matricize d s Φ) r
  have hvec : WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ (matricize d t₀ Φ * Q) row c) =
      ∑ c' : ColIdx d t₀, Q c' c •
        WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Φ row c') := by
    ext row
    simp only [Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hvec]
  exact Submodule.sum_mem U fun c' _ ↦ Submodule.smul_mem U _ (hΦ c')

private theorem mem_leftRange_hsvdTruncList (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] {t₀ : Finset ι} (ht₀ : t₀ ∈ T.nonRootNodes)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 (RowIdx d t₀))) :
    ∀ {ts : List (Finset ι)},
      (∀ s ∈ ts, s ∈ T.nonRootNodes ∧ ¬ s ⊆ t₀) →
      ∀ {Φ : TensorSpace d 𝕜},
      (∀ c : ColIdx d t₀, WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Φ row c) ∈ U) →
      ∀ c : ColIdx d t₀,
        WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ (hsvdTruncList d r ts Φ) row c) ∈ U
  | [], _, _, hΦ, c => hΦ c
  | s :: ts, hts, Φ, hΦ, c => by
    obtain ⟨hs_mem, hs_nsub⟩ := hts s (List.mem_cons_self ..)
    have hstep : ∀ c' : ColIdx d t₀,
        WithLp.toLp 2
          (fun row : RowIdx d t₀ ↦ matricize d t₀ (nodeTruncProj d s r Φ) row c') ∈ U := by
      rcases T.laminar_nonRootNodes ht₀ hs_mem with ht₀s | hst₀ | hdisj
      · exact mem_leftRange_of_subset d ht₀s r U hΦ
      · exact absurd hst₀ hs_nsub
      · exact mem_leftRange_of_disjoint d hdisj r U hΦ
    exact mem_leftRange_hsvdTruncList T d r ht₀ U
      (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu)) hstep c

private theorem starProjection_orthogonal_ofLp {m : Type*} [Fintype m]
    {𝕜 : Type*} [RCLike 𝕜] (U : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (x : EuclideanSpace 𝕜 m) (i : m) :
    (Uᗮ.starProjection x).ofLp i = x.ofLp i - (U.starProjection x).ofLp i := by
  rw [Submodule.starProjection_orthogonal_val]
  rfl

private theorem inner_starProjection_orthogonal_eq_zero {m : Type*} [Fintype m]
    {𝕜 : Type*} [RCLike 𝕜] (U : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (x y : EuclideanSpace 𝕜 m) (hy : y ∈ U) :
    ⟪Uᗮ.starProjection x, y⟫_𝕜 = 0 :=
  Submodule.inner_left_of_mem_orthogonal hy (Submodule.starProjection_apply_mem Uᗮ x)

private theorem inner_sub_nodeTruncProj_eq_zero_of_mem_leftRange (d : ι → ℕ) (t₀ : Finset ι)
    (r : ℕ) {𝕜 : Type*} [RCLike 𝕜] (Ψ Ξ : TensorSpace d 𝕜)
    (hΞ : ∀ c : ColIdx d t₀,
      WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ξ row c) ∈
        Submodule.map (matricize d t₀ Ψ).toEuclideanLin
          ((matricize d t₀ Ψ).toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r})) :
    ⟪WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t₀ r Ψ), WithLp.toLp 2 Ξ⟫_𝕜 = 0 := by
  let A := matricize d t₀ Ψ
  let L := A.toEuclideanLin
  let V := L.rightSingularBasis.spanIndices {i | (i : ℕ) < r}
  let U := Submodule.map L V
  rw [PiLp.inner_apply, ← (splitIndexEquiv d t₀).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hcol_lhs :
      WithLp.toLp 2 (fun row : RowIdx d t₀ ↦
        (WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t₀ r Ψ)).ofLp
          (splitIndexEquiv d t₀ (row, c))) =
      Uᗮ.starProjection (L (EuclideanSpace.single c 1)) := by
    ext row
    have hsingle : L (EuclideanSpace.single c 1) =
        WithLp.toLp 2 (fun row' : RowIdx d t₀ ↦ A row' c) := by
      ext row'
      simp [L, toEuclideanLin_apply_ofLp, Matrix.mulVec_single]
    have htr_entry :
        (A.truncatedSVD r) row c =
          ((leftProjMat A r).toEuclideanLin (L (EuclideanSpace.single c 1))).ofLp row := by
      have hmat : A.truncatedSVD r = leftProjMat A r * A := by
        rw [truncatedSVD_eq_mul_rightProjMat, leftProjMat_mul_eq_mul_rightProjMat]
      rw [hmat, hsingle]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hproj :
        (leftProjMat A r).toEuclideanLin (L (EuclideanSpace.single c 1)) =
          U.starProjection (L (EuclideanSpace.single c 1)) := by
      dsimp only [leftProjMat, U, V, L]
      exact toEuclideanLin_apply_symm_apply _ _
    have hsub_ofLp :
        (WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t₀ r Ψ)).ofLp
          (splitIndexEquiv d t₀ (row, c)) =
        matricize d t₀ Ψ row c - matricize d t₀ (nodeTruncProj d t₀ r Ψ) row c := rfl
    have hsingle' : (L (EuclideanSpace.single c 1)).ofLp row = A row c := by
      simp [L, toEuclideanLin_apply_ofLp, Matrix.mulVec_single]
    rw [hsub_ofLp, matricize_nodeTruncProj, htr_entry, hproj, starProjection_orthogonal_ofLp U]
    simp [hsingle', A]
  have hinner_col :
      ∑ row : RowIdx d t₀,
        inner 𝕜 ((WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t₀ r Ψ)).ofLp
          (splitIndexEquiv d t₀ (row, c)))
          ((WithLp.toLp 2 Ξ).ofLp (splitIndexEquiv d t₀ (row, c))) =
      ⟪Uᗮ.starProjection (L (EuclideanSpace.single c 1)),
        WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ξ row c)⟫_𝕜 := by
    rw [← hcol_lhs, PiLp.inner_apply]
    rfl
  rw [hinner_col]
  exact inner_starProjection_orthogonal_eq_zero U _ _ (hΞ c)

/-- Pythagorean `L^2` norm decomposition for `nodeTruncProj d t r`. -/
theorem norm_sq_eq_nodeTruncProj_add_sub (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    ‖WithLp.toLp 2 Ψ‖ ^ 2 =
      ‖WithLp.toLp 2 (nodeTruncProj d t r Ψ)‖ ^ 2 +
        ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ)‖ ^ 2 := by
  have horth :
      ⟪WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ),
        WithLp.toLp 2 (nodeTruncProj d t r Ψ)⟫_𝕜 = 0 :=
    inner_sub_nodeTruncProj_eq_zero_of_mem_leftRange d t r Ψ (nodeTruncProj d t r Ψ)
      (mem_leftRange_nodeTruncProj d t r Ψ)
  have hsplit : WithLp.toLp 2 Ψ =
      WithLp.toLp 2 (nodeTruncProj d t r Ψ) +
        (WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ)) := by
    abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq (𝕜 := 𝕜), ← inner_conj_symm, horth, map_zero, map_zero]
  ring

/-- `nodeTruncProj d t r` is non-expansive in the `L^2` norm. -/
theorem norm_nodeTruncProj_le (d : ι → ℕ) (t : Finset ι) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    ‖WithLp.toLp 2 (nodeTruncProj d t r Ψ)‖ ≤ ‖WithLp.toLp 2 Ψ‖ := by
  have hsq := norm_sq_eq_nodeTruncProj_add_sub d t r Ψ
  have hnonneg : 0 ≤ ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (nodeTruncProj d t r Ψ)‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 (nodeTruncProj d t r Ψ)), norm_nonneg (WithLp.toLp 2 Ψ)]

private theorem norm_sub_hsvdTruncList_sq_le (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] :
    ∀ {L : List (Finset ι)},
      L.Pairwise (fun s t ↦ s.card ≤ t.card) →
      L.Nodup →
      (∀ t ∈ L, t ∈ T.nonRootNodes) →
      ∀ (Ψ : TensorSpace d 𝕜),
        ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTruncList d r L Ψ)‖ ^ 2 ≤
          ∑ t ∈ L.toFinset, tailSumSq d t r Ψ
  | [], _, _, _, Ψ => by
    simp [hsvdTruncList]
  | t₀ :: ts, hpair, hnodup, hmem, Ψ => by
    cases hpair with
    | cons hp1 hp2 =>
      cases hnodup with
      | cons hn1 hn2 =>
        have ht₀_mem := hmem t₀ (List.mem_cons_self ..)
        have hts_cond : ∀ s ∈ ts, s ∈ T.nonRootNodes ∧ ¬ s ⊆ t₀ := by
          intro s hs
          refine ⟨hmem s (List.mem_cons_of_mem _ hs), fun hsub ↦ ?_⟩
          have hne : s ≠ t₀ := fun hseq ↦ hn1 s (hseq ▸ hs) hseq.symm
          have hlt : s.card < t₀.card :=
            Finset.card_lt_card ⟨hsub, fun hsup ↦ hne (Finset.Subset.antisymm hsub hsup)⟩
          have hge : t₀.card ≤ s.card := hp1 s hs
          omega
        let Ψ₀ := nodeTruncProj d t₀ r Ψ
        let Ψ_end := hsvdTruncList d r ts Ψ₀
        let A := matricize d t₀ Ψ
        let V := A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r}
        let U := Submodule.map A.toEuclideanLin V
        have hΨ₀_mem : ∀ c : ColIdx d t₀,
            WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ψ₀ row c) ∈ U :=
          mem_leftRange_nodeTruncProj d t₀ r Ψ
        have hΨ_end_mem : ∀ c : ColIdx d t₀,
            WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ψ_end row c) ∈ U :=
          mem_leftRange_hsvdTruncList T d r ht₀_mem U hts_cond hΨ₀_mem
        have hdiff_mem : ∀ c : ColIdx d t₀,
            WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ (Ψ₀ - Ψ_end) row c) ∈ U := by
          intro c
          have hvec : WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ (Ψ₀ - Ψ_end) row c) =
              WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ψ₀ row c) -
                WithLp.toLp 2 (fun row : RowIdx d t₀ ↦ matricize d t₀ Ψ_end row c) := by
            ext row; simp
          rw [hvec]
          exact Submodule.sub_mem U (hΨ₀_mem c) (hΨ_end_mem c)
        have horth :
            ⟪WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ₀, WithLp.toLp 2 Ψ₀ - WithLp.toLp 2 Ψ_end⟫_𝕜 = 0 :=
          inner_sub_nodeTruncProj_eq_zero_of_mem_leftRange d t₀ r Ψ (Ψ₀ - Ψ_end) hdiff_mem
        have hsplit :
            WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ_end =
              (WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ₀) + (WithLp.toLp 2 Ψ₀ - WithLp.toLp 2 Ψ_end) := by
          abel
        have hpyth :
            ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ_end‖ ^ 2 =
              ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ₀‖ ^ 2 +
                ‖WithLp.toLp 2 Ψ₀ - WithLp.toLp 2 Ψ_end‖ ^ 2 := by
          rw [hsplit, norm_add_sq (𝕜 := 𝕜), horth, map_zero]
          ring
        have hih := norm_sub_hsvdTruncList_sq_le T d r hp2 hn2
          (fun u hu ↦ hmem u (List.mem_cons_of_mem _ hu)) Ψ₀
        have htail_mono :
            ∑ s ∈ ts.toFinset, tailSumSq d s r Ψ₀ ≤ ∑ s ∈ ts.toFinset, tailSumSq d s r Ψ := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [List.mem_toFinset] at hs
          obtain ⟨hs_mem, hs_nsub⟩ := hts_cond s hs
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsv_nonneg : 0 ≤ hsvdSingularValues d s Ψ₀ j :=
            LinearMap.singularValues_nonneg _ _
          have hsv_nonneg_rhs : 0 ≤ hsvdSingularValues d s Ψ j :=
            LinearMap.singularValues_nonneg _ _
          have hsv_le : hsvdSingularValues d s Ψ₀ j ≤ hsvdSingularValues d s Ψ j := by
            rcases T.laminar_nonRootNodes hs_mem ht₀_mem with hst₀ | ht₀s | hdisj
            · exact absurd hst₀ hs_nsub
            · exact hsvdSingularValues_nodeTruncProj_le_of_superset d ht₀s r Ψ j
            · exact hsvdSingularValues_nodeTruncProj_le_of_disjoint d hdisj r Ψ j
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg hsv_nonneg, abs_of_nonneg hsv_nonneg_rhs]
            exact hsv_le)
        have hhead : ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 Ψ₀‖ ^ 2 = tailSumSq d t₀ r Ψ :=
          norm_sub_nodeTruncProj_sq d t₀ r Ψ
        have hfinset : (t₀ :: ts).toFinset = insert t₀ ts.toFinset := List.toFinset_cons
        have ht₀_not_ts : t₀ ∉ ts.toFinset := by
          rw [List.mem_toFinset]
          exact fun hmem_ts ↦ hn1 t₀ hmem_ts rfl
        rw [hsvdTruncList, hpyth, hfinset, Finset.sum_insert ht₀_not_ts, hhead]
        linarith

/-- **Grasedyck's HSVD Truncation Error Bound** (Grasedyck 2010, Theorem 3.11): the squared `L^2`
error of bottom-up HSVD truncation `\Pi_r(\Psi)` is bounded by the sum over all non-root tree
nodes `t \in \mathcal{T}^\circ` of the discarded squared hierarchical singular values. -/
theorem norm_sub_hsvdTrunc_sq_le (T : DimensionTree ι) (d : ι → ℕ) (r : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ : TensorSpace d 𝕜) :
    ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)‖ ^ 2 ≤
      ∑ t ∈ T.nonRootNodes,
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (ColIdx d t)) (Fintype.card (RowIdx d t))) ↦
              r ≤ (j : ℕ)),
          (hsvdSingularValues d t Ψ j) ^ 2 := by
  have hfinset : T.bottomUpList.toFinset = T.nonRootNodes := by
    ext t
    simp [T.mem_bottomUpList_iff]
  simpa [hsvdTrunc_def, tailSumSq, hfinset] using
    norm_sub_hsvdTruncList_sq_le T d r T.pairwise_card_bottomUpList T.nodup_bottomUpList
      (fun s hs ↦ T.mem_bottomUpList_iff.mp hs) Ψ

private theorem sum_filter_geom_tail_le {M r : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ r ≤ (j : ℕ)), q ^ ((j : ℕ) + 1) ≤
      q ^ (r + 1) / (1 - q) := by
  have hsub : (Finset.univ.filter (fun j : Fin M ↦ r ≤ (j : ℕ))).image (fun j : Fin M ↦ (j : ℕ)) ⊆
      Finset.Ico r (r + M) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Ico]
    exact ⟨hj.2, by omega⟩
  have hne : q ≠ 1 := ne_of_lt hq1
  have hsub1 : q - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub2 : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ r ≤ (j : ℕ)), q ^ ((j : ℕ) + 1)
      = ∑ k ∈ (Finset.univ.filter (fun j : Fin M ↦ r ≤ (j : ℕ))).image (fun j : Fin M ↦ (j : ℕ)),
          q ^ (k + 1) := by
        symm
        exact Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)
    _ ≤ ∑ k ∈ Finset.Ico r (r + M), q ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ pow_nonneg hq0 _)
    _ = ∑ m ∈ Finset.range M, q ^ (r + 1 + m) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring_nf
    _ = q ^ (r + 1) * ∑ m ∈ Finset.range M, q ^ m := by
        simp_rw [pow_add, ← Finset.mul_sum]
    _ = q ^ (r + 1) * ((1 - q ^ M) / (1 - q)) := by
        rw [geom_sum_eq hne]
        field_simp [hsub1, hsub2]
        ring
    _ ≤ q ^ (r + 1) / (1 - q) := by
        have hpos : 0 < 1 - q := sub_pos.mpr hq1
        have hnum : q ^ (r + 1) * (1 - q ^ M) ≤ q ^ (r + 1) := by
          have hqm : 0 ≤ q ^ M := pow_nonneg hq0 M
          nlinarith [pow_nonneg hq0 (r + 1)]
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum (le_of_lt hpos)

/-- Exponential hierarchical spectral decay `\sigma_\alpha^{(t)}(\Psi) \le C_1 e^{-c(\alpha+1)}`
across `t \in \mathcal{T}^\circ` implies exponential HSVD approximation error
`\|\Psi - \Pi_r(\Psi)\|_2 \le C_2 e^{-c r}` with `C_2 > 0` independent of `r`. -/
theorem norm_sub_hsvdTrunc_le_of_expDecay (T : DimensionTree ι) (d : ι → ℕ)
    {𝕜 : Type*} [RCLike 𝕜] (Ψ : TensorSpace d 𝕜) {C₁ c : ℝ} (hC₁ : 0 < C₁) (hc : 0 < c)
    (hdecay : ∀ t ∈ T.nonRootNodes, ∀ α : ℕ,
      hsvdSingularValues d t Ψ α ≤ C₁ * Real.exp (-c * ((α : ℝ) + 1))) :
    ∃ C₂ > 0, ∀ r : ℕ,
      ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)‖ ≤ C₂ * Real.exp (-c * (r : ℝ)) := by
  let q := Real.exp (-2 * c)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B := (T.nonRootNodes.card : ℝ) * (C₁ ^ 2 / (1 - q))
  have hB0 : 0 ≤ B := by
    refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_lt hq1)))
  refine ⟨Real.sqrt B + 1, by linarith [Real.sqrt_nonneg B], fun r ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)‖ ^ 2 ≤
      (Real.sqrt B * Real.exp (-c * (r : ℝ))) ^ 2 := by
    calc
      ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)‖ ^ 2
        ≤ ∑ t ∈ T.nonRootNodes,
            ∑ j ∈ Finset.univ.filter
                (fun j : Fin (min (Fintype.card (ColIdx d t)) (Fintype.card (RowIdx d t))) ↦
                  r ≤ (j : ℕ)),
              (hsvdSingularValues d t Ψ j) ^ 2 := norm_sub_hsvdTrunc_sq_le T d r Ψ
      _ ≤ ∑ t ∈ T.nonRootNodes,
            C₁ ^ 2 * ∑ j ∈ Finset.univ.filter
                (fun j : Fin (min (Fintype.card (ColIdx d t)) (Fintype.card (RowIdx d t))) ↦
                  r ≤ (j : ℕ)),
              q ^ ((j : ℕ) + 1) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : 0 ≤ hsvdSingularValues d t Ψ j := LinearMap.singularValues_nonneg _ _
          have h2 : hsvdSingularValues d t Ψ j ≤ C₁ * Real.exp (-c * (((j : ℕ) : ℝ) + 1)) :=
            hdecay t ht j
          have hsq_j : (hsvdSingularValues d t Ψ j) ^ 2 ≤
              (C₁ * Real.exp (-c * (((j : ℕ) : ℝ) + 1))) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg h1,
                abs_of_nonneg (mul_nonneg (le_of_lt hC₁)
                  (Real.exp_nonneg (-c * (((j : ℕ) : ℝ) + 1))))]
              exact h2)
          have hexp_j : (C₁ * Real.exp (-c * (((j : ℕ) : ℝ) + 1))) ^ 2 =
              C₁ ^ 2 * q ^ ((j : ℕ) + 1) := by
            rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            congr 2; push_cast; ring
          linarith
      _ ≤ ∑ _t ∈ T.nonRootNodes, C₁ ^ 2 * (q ^ (r + 1) / (1 - q)) :=
          Finset.sum_le_sum fun _ _ ↦
            mul_le_mul_of_nonneg_left (sum_filter_geom_tail_le hq0 hq1) (sq_nonneg C₁)
      _ = B * q ^ (r + 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul, B]; ring
      _ ≤ B * (Real.exp (-c * (r : ℝ))) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          refine Real.exp_le_exp.mpr ?_; push_cast; linarith
      _ = (Real.sqrt B * Real.exp (-c * (r : ℝ))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
  have hnorm_le : ‖WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)‖ ≤
      Real.sqrt B * Real.exp (-c * (r : ℝ)) := by
    nlinarith [norm_nonneg (WithLp.toLp 2 Ψ - WithLp.toLp 2 (hsvdTrunc T d r Ψ)),
      mul_nonneg (Real.sqrt_nonneg B) (Real.exp_nonneg (-c * (r : ℝ)))]
  have hexp_pos : 0 < Real.exp (-c * (r : ℝ)) := Real.exp_pos _
  linarith

end HierarchicalSVD

end

end HierarchicalTucker
