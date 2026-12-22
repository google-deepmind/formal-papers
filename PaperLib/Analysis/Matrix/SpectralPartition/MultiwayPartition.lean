/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.Basic

import PaperLib.Analysis.Matrix.SpectralPartition.BarrierBound
import PaperLib.Analysis.Matrix.SpectralPartition.ComplexMixedPoly
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multiway Isotropic Spectral Partitioning and Zero-Masked Principal Blocks

Multiway isotropic spectral partitioning and zero-masked principal-block operator-norm bounds on
finite-dimensional Euclidean spaces over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Zero-masked principal blocks and Gram norm duality**:
  coordinate-zeroed principal submatrices `Matrix.zeroMaskedBlock A T`, diagonal indicator-projector
  factorization `D_T * A * D_T`, preservation of symmetry, Hermitianness, and positive
  semidefiniteness, diagonal and squared-norm additivity across pairwise-disjoint partitions,
  Loewner monotonicity of the `Matrix.Norms.L2Operator` norm (`PosSemidef.l2_opNorm_le_of_le`,
  `PosSemidef.l2_opNorm_le_of_le_smul_one`, `PosSemidef.l2_opNorm_le_iff_le_smul_one`), and Gram /
  dual outer-product operator-norm identities.
* **Unconditional multiway regimes and orthonormal sharpness**:
  single-part (`r = 1`) and large-norm (`1 ≤ δ`) isotropic bounds, exact `(r : ℝ)⁻¹ • A` multiway
  splitting of `r`-duplicated families on `Fin r × ι`, and the standard orthonormal-basis
  obstruction refuting any upper bound `η • 1` with `η < 1` for `2 ≤ r`.
* **Marcus–Spielman–Srivastava random rank-one sum and multiway isotropic spectral partition**:
  `Matrix.marcusSpielmanSrivastava_random_rankOne_sum` (Marcus, Spielman, and Srivastava, *Ann. of
  Math.* (2) 182 (2015), 327–350, Theorem 1.4) and
  `Matrix.marcusSpielmanSrivastava_isotropic_partition` (Corollary 1.5), deduced via interlacing
  families of mixed characteristic polynomials and the multivariate barrier shift method, together
  with operator-norm, real, and unit-diagonal positive-semidefinite principal-block partitioning
  (`Matrix.PosSemidef.exists_zeroMaskedBlock_partition_opNorm_le`).

## Main declarations

* `Matrix.zeroMaskedBlock`, `Matrix.zeroMaskedBlock_def`, `Matrix.zeroMaskedBlock_apply`,
  `Matrix.zeroMaskedBlock_eq_diagonal_mul_diagonal`, `Matrix.IsSymm.zeroMaskedBlock`,
  `Matrix.IsHermitian.zeroMaskedBlock`, `Matrix.PosSemidef.zeroMaskedBlock`,
  `Matrix.dotProduct_zeroMaskedBlock_mulVec`, `Matrix.sum_zeroMaskedBlock_diag_of_partition`,
  `Matrix.sum_star_dotProduct_restrict_of_partition`, `Matrix.sum_dotProduct_restrict_of_partition`:
  zero-masked principal blocks and partition additivity.
* `Matrix.PosSemidef.l2_opNorm_le_of_le`, `Matrix.PosSemidef.l2_opNorm_le_of_le_smul_one`,
  `Matrix.PosSemidef.le_smul_one_of_l2_opNorm_le`,
  `Matrix.PosSemidef.l2_opNorm_le_iff_le_smul_one`, `Matrix.PosSemidef.le_l2_opNorm_smul_one`,
  `Matrix.zeroMaskedBlock_conjTranspose_mul_self`, `Matrix.zeroMaskedBlock_transpose_mul_self`,
  `Matrix.mul_diagonal_mul_conjTranspose_eq_finsetSumVecMulVec`,
  `Matrix.l2_opNorm_zeroMaskedBlock_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_zeroMaskedBlock_transpose_mul_self`: Loewner monotonicity of `L2Operator` norm
  and Gram-block operator-norm duality.
* `Matrix.exists_isotropic_partition_of_eq_one`, `Matrix.exists_isotropic_partition_of_one_le`,
  `Matrix.exists_multiway_partition_sumVecMulVec_eq_inv_smul`,
  `Matrix.not_exists_isotropic_partition_lt_one_of_orthonormal`: elementary multiway partition
  cases and orthonormal-basis sharpness.
* `Matrix.marcusSpielmanSrivastava_random_rankOne_sum`: Marcus–Spielman–Srivastava Theorem 1.4
  for independent finite rank-one vector distributions over `ℂ`.
* `Matrix.marcusSpielmanSrivastava_isotropic_partition`: Marcus–Spielman–Srivastava Corollary 1.5
  for multiway isotropic spectral partitioning over any `RCLike` scalar field `𝕜`.
* `Matrix.marcusSpielmanSrivastava_isotropic_partition_opNorm`,
  `Matrix.marcusSpielmanSrivastava_isotropic_partition_real`,
  `Matrix.PosSemidef.exists_zeroMaskedBlock_partition_opNorm_le`: operator-norm, real, and
  unit-diagonal correlation-matrix principal-block partitioning.

## References

* Raphael Steiner, *Locally bipartite subgraphs via multicolor Ramsey numbers*, arXiv:2608.02522
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Zero-Masked Principal Blocks and Gram Operator-Norm Duality -/

section ZeroMaskedBlock

/-- Coordinate-zeroed principal block of a square matrix `A : Matrix S S R` on `T : Finset S`,
retaining entries `(i, j) ∈ T ×ˢ T` and setting all other entries to `0`. -/
def zeroMaskedBlock {R S : Type*} [DecidableEq S] [Zero R] (A : Matrix S S R) (T : Finset S) :
    Matrix S S R :=
  Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then A i j else 0

/-- Definitional unfolding of `Matrix.zeroMaskedBlock`. -/
theorem zeroMaskedBlock_def {R S : Type*} [DecidableEq S] [Zero R] (A : Matrix S S R)
    (T : Finset S) :
    A.zeroMaskedBlock T = Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then A i j else 0 := by
  rw [zeroMaskedBlock]

@[simp, grind =]
theorem zeroMaskedBlock_apply {R S : Type*} [DecidableEq S] [Zero R] (A : Matrix S S R)
    (T : Finset S) (i j : S) :
    A.zeroMaskedBlock T i j = if i ∈ T ∧ j ∈ T then A i j else 0 := by
  rw [zeroMaskedBlock, Matrix.of_apply]

@[simp, grind =]
theorem zeroMaskedBlock_empty {R S : Type*} [DecidableEq S] [Zero R] (A : Matrix S S R) :
    A.zeroMaskedBlock ∅ = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem zeroMaskedBlock_univ {R S : Type*} [DecidableEq S] [Zero R] [Fintype S]
    (A : Matrix S S R) :
    A.zeroMaskedBlock Finset.univ = A := by
  ext i j
  simp

@[simp]
theorem zero_zeroMaskedBlock {R S : Type*} [DecidableEq S] [Zero R] (T : Finset S) :
    (0 : Matrix S S R).zeroMaskedBlock T = 0 := by
  ext i j
  simp

/-- Diagonal-projector factorization `A.zeroMaskedBlock T = D_T * A * D_T`, where
`D_T = diagonal (fun s ↦ if s ∈ T then 1 else 0)`. -/
theorem zeroMaskedBlock_eq_diagonal_mul_diagonal {R S : Type*} [Fintype S] [DecidableEq S]
    [Semiring R] (A : Matrix S S R) (T : Finset S) :
    A.zeroMaskedBlock T =
      diagonal (fun s : S ↦ if s ∈ T then (1 : R) else 0) * A *
        diagonal (fun s : S ↦ if s ∈ T then (1 : R) else 0) := by
  ext i j
  rw [zeroMaskedBlock_apply, mul_diagonal, diagonal_mul]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]

@[simp]
theorem zeroMaskedBlock_transpose {R S : Type*} [DecidableEq S] [Zero R] (A : Matrix S S R)
    (T : Finset S) :
    (A.zeroMaskedBlock T)ᵀ = Aᵀ.zeroMaskedBlock T := by
  ext i j
  simp only [transpose_apply, zeroMaskedBlock_apply, and_comm]

@[simp]
theorem zeroMaskedBlock_conjTranspose {R S : Type*} [DecidableEq S] [AddMonoid R]
    [StarAddMonoid R] (A : Matrix S S R) (T : Finset S) :
    (A.zeroMaskedBlock T)ᴴ = Aᴴ.zeroMaskedBlock T := by
  ext i j
  simp only [conjTranspose_apply, zeroMaskedBlock_apply]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]

/-- Zero-masking preserves matrix symmetry. -/
theorem IsSymm.zeroMaskedBlock {R S : Type*} [DecidableEq S] [Zero R] {A : Matrix S S R}
    (hA : A.IsSymm) (T : Finset S) :
    (A.zeroMaskedBlock T).IsSymm := by
  rw [IsSymm, zeroMaskedBlock_transpose, hA.eq]

/-- Zero-masking preserves Hermitianness. -/
theorem IsHermitian.zeroMaskedBlock {R S : Type*} [DecidableEq S] [AddMonoid R] [StarAddMonoid R]
    {A : Matrix S S R} (hA : A.IsHermitian) (T : Finset S) :
    (A.zeroMaskedBlock T).IsHermitian := by
  rw [IsHermitian, zeroMaskedBlock_conjTranspose, hA.eq]

/-- Bilinear-form evaluation of `A.zeroMaskedBlock T` via coordinate restriction to `T`. -/
theorem dotProduct_zeroMaskedBlock_mulVec {R S : Type*} [Fintype S] [DecidableEq S] [Semiring R]
    (A : Matrix S S R) (T : Finset S) (y x : S → R) :
    y ⬝ᵥ A.zeroMaskedBlock T *ᵥ x =
      (fun s ↦ if s ∈ T then y s else 0) ⬝ᵥ A *ᵥ (fun s ↦ if s ∈ T then x s else 0) := by
  let d : S → R := fun s ↦ if s ∈ T then 1 else 0
  have hd_mul (v : S → R) : diagonal d *ᵥ v = fun s ↦ if s ∈ T then v s else 0 := by
    ext s
    simp [d, mulVec_diagonal]
  have hvec_diag (v : S → R) : v ᵥ* diagonal d = fun s ↦ if s ∈ T then v s else 0 := by
    ext s
    simp [d, vecMul_diagonal]
  have hfact : A.zeroMaskedBlock T = diagonal d * A * diagonal d :=
    zeroMaskedBlock_eq_diagonal_mul_diagonal A T
  rw [hfact, ← mulVec_mulVec, hd_mul x, ← mulVec_mulVec, dotProduct_mulVec, hvec_diag y]

/-- Zero-masking preserves positive semidefiniteness. -/
theorem PosSemidef.zeroMaskedBlock {R S : Type*} [DecidableEq S] [Ring R] [PartialOrder R]
    [StarRing R] {A : Matrix S S R} (hA : A.PosSemidef) (T : Finset S) :
    (A.zeroMaskedBlock T).PosSemidef := by
  refine ⟨hA.isHermitian.zeroMaskedBlock T, fun x ↦ ?_⟩
  let xT : S →₀ R := x.filter (· ∈ T)
  have hsub_supp : xT.support ⊆ x.support := by
    intro s hs
    rw [Finsupp.mem_support_iff] at hs ⊢
    intro hxs
    apply hs
    dsimp only [xT]
    rw [Finsupp.filter_apply, hxs, ite_self]
  have hterm (i j : S) :
      star (x i) * A.zeroMaskedBlock T i j * x j = star (xT i) * A i j * xT j := by
    simp only [zeroMaskedBlock_apply, xT, Finsupp.filter_apply]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A.zeroMaskedBlock T i j * xj) =
        xT.sum fun i xi ↦ xT.sum fun j xj ↦ star xi * A i j * xj := by
    calc (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A.zeroMaskedBlock T i j * xj)
        = ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * A.zeroMaskedBlock T i j * x j := rfl
      _ = ∑ i ∈ x.support, ∑ j ∈ x.support, star (xT i) * A i j * xT j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = ∑ i ∈ x.support, xT.sum fun j xj ↦ star (xT i) * A i j * xj := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          symm
          exact Finsupp.sum_of_support_subset xT hsub_supp _ fun j _ ↦ mul_zero _
      _ = xT.sum fun i xi ↦ xT.sum fun j xj ↦ star xi * A i j * xj := by
          symm
          refine Finsupp.sum_of_support_subset xT hsub_supp _ fun i _ ↦ ?_
          simp [Finsupp.sum]
  rw [hsum]
  exact hA.2 xT

private lemma existsUnique_mem_of_disjoint_cover {S ι : Type*}
    {T : ι → Finset S} (hdisj : ∀ i j : ι, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : S, ∃ i : ι, s ∈ T i) (s : S) :
    ∃! i : ι, s ∈ T i := by
  obtain ⟨i, hi⟩ := hcov s
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (hdisj j i hji) hj hi

/-- Diagonal additivity of zero-masked blocks across a pairwise-disjoint covering `T : Fin q →
Finset S` of `S`. -/
theorem sum_zeroMaskedBlock_diag_of_partition {R S : Type*} [DecidableEq S] [AddCommMonoid R]
    (A : Matrix S S R) {q : ℕ} {T : Fin q → Finset S}
    (hdisj : ∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : S, ∃ i : Fin q, s ∈ T i) (s : S) :
    ∑ i : Fin q, A.zeroMaskedBlock (T i) s s = A s s := by
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_mem_of_disjoint_cover hdisj hcov s
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro j _ hji₀
    have hnot : s ∉ T j := fun hs ↦ hji₀ (huniq j hs)
    simp [hnot]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- Norm-square / inner-product additivity of coordinate restrictions across a pairwise-disjoint
covering `T : Fin q → Finset S` of a finite index type `S`. -/
theorem sum_star_dotProduct_restrict_of_partition {R S : Type*} [Fintype S] [DecidableEq S]
    [Semiring R] [StarAddMonoid R] {q : ℕ} {T : Fin q → Finset S}
    (hdisj : ∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : S, ∃ i : Fin q, s ∈ T i) (x : S → R) :
    ∑ i : Fin q,
        star (fun s ↦ if s ∈ T i then x s else 0) ⬝ᵥ (fun s ↦ if s ∈ T i then x s else 0) =
      star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_mem_of_disjoint_cover hdisj hcov s
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro j _ hji₀
    have hnot : s ∉ T j := fun hs ↦ hji₀ (huniq j hs)
    simp [hnot]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- Real `dotProduct` specialization of `Matrix.sum_star_dotProduct_restrict_of_partition`. -/
theorem sum_dotProduct_restrict_of_partition {R S : Type*} [Fintype S] [DecidableEq S]
    [Semiring R] {q : ℕ} {T : Fin q → Finset S}
    (hdisj : ∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : S, ∃ i : Fin q, s ∈ T i) (x : S → R) :
    ∑ i : Fin q, (fun s ↦ if s ∈ T i then x s else 0) ⬝ᵥ (fun s ↦ if s ∈ T i then x s else 0) =
      x ⬝ᵥ x := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_mem_of_disjoint_cover hdisj hcov s
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro j _ hji₀
    have hnot : s ∉ T j := fun hs ↦ hji₀ (huniq j hs)
    simp [hnot]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- Loewner monotonicity of the `Matrix.Norms.L2Operator` norm for positive-semidefinite matrices
over any `RCLike` scalar field `𝕜` (including empty index types). -/
theorem PosSemidef.l2_opNorm_le_of_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {B C : Matrix d d 𝕜} (hB : B.PosSemidef) (hle : B ≤ C) :
    ‖B‖ ≤ ‖C‖ := by
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg C)).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i)]
  let v : EuclideanSpace 𝕜 d := hB.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hB.isHermitian.eigenvectorBasis.norm_eq_one i
  have hBv : RCLike.re (star v.ofLp ⬝ᵥ B *ᵥ v.ofLp) = hB.isHermitian.eigenvalues i := by
    simpa [v] using (hB.isHermitian.eigenvalues_eq i).symm
  have hBC : RCLike.re (star v.ofLp ⬝ᵥ B *ᵥ v.ofLp) ≤ RCLike.re (star v.ofLp ⬝ᵥ C *ᵥ v.ofLp) := by
    have hsub := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v.ofLp
    rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hsub
  have hinner : star v.ofLp ⬝ᵥ C *ᵥ v.ofLp = ⟪v, C.toEuclideanLin v⟫_𝕜 := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hCv : RCLike.re (star v.ofLp ⬝ᵥ C *ᵥ v.ofLp) ≤ ‖C‖ := by
    calc RCLike.re (star v.ofLp ⬝ᵥ C *ᵥ v.ofLp)
        = RCLike.re ⟪v, C.toEuclideanLin v⟫_𝕜 := by rw [hinner]
      _ ≤ ‖⟪v, C.toEuclideanLin v⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖v‖ * ‖C.toEuclideanLin v‖ := norm_inner_le_norm v _
      _ ≤ ‖v‖ * (‖C‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (C.l2_opNorm_mulVec v) (norm_nonneg v)
      _ = ‖C‖ := by rw [hv_norm, one_mul, mul_one]
  exact hBv ▸ hBC.trans hCv

/-- If `B` is positive semidefinite and `B ≤ c • 1` with `0 ≤ c`, then `‖B‖ ≤ c` (including when
`d` is empty). -/
theorem PosSemidef.l2_opNorm_le_of_le_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {B : Matrix d d 𝕜} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : B ≤ c • (1 : Matrix d d 𝕜)) :
    ‖B‖ ≤ c := by
  let := Matrix.l2OpNormedAlgebraReal (n := d) (𝕜 := 𝕜)
  calc ‖B‖ ≤ ‖c • (1 : Matrix d d 𝕜)‖ := hB.l2_opNorm_le_of_le hle
    _ = |c| * ‖(1 : Matrix d d 𝕜)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = c * ‖(1 : Matrix d d 𝕜)‖ := by rw [abs_of_nonneg hc]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hc
    _ = c := mul_one c

/-- If `B` is positive semidefinite and `‖B‖ ≤ c` (which entails `0 ≤ c`), then `B ≤ c • 1`. -/
theorem PosSemidef.le_smul_one_of_l2_opNorm_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {B : Matrix d d 𝕜} (hB : B.PosSemidef) {c : ℝ} (hnorm : ‖B‖ ≤ c) :
    B ≤ c • (1 : Matrix d d 𝕜) := by
  have hc : 0 ≤ c := (norm_nonneg B).trans hnorm
  set U : Matrix d d 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix d d 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hspec : B = U * diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hsub : c • (1 : Matrix d d 𝕜) - B =
      U * diagonal (fun i ↦ ((c - hB.isHermitian.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    calc c • (1 : Matrix d d 𝕜) - B
        = U * (c • (1 : Matrix d d 𝕜) -
            diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hUU, ← hspec]
      _ = _ := by
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc] at hnorm
  rw [Matrix.le_iff, hsub]
  refine (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
  have hi := hnorm i
  rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i)] at hi
  exact RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hi, by simp⟩

/-- Equivalence between `‖B‖ ≤ c` and `B ≤ c • 1` for positive-semidefinite `B` and `0 ≤ c`
(including empty `d`). -/
theorem PosSemidef.l2_opNorm_le_iff_le_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {B : Matrix d d 𝕜} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ‖B‖ ≤ c ↔ B ≤ c • (1 : Matrix d d 𝕜) :=
  ⟨hB.le_smul_one_of_l2_opNorm_le, hB.l2_opNorm_le_of_le_smul_one hc⟩

/-- Every positive-semidefinite matrix `B` satisfies `B ≤ ‖B‖ • 1` in the Loewner order. -/
theorem PosSemidef.le_l2_opNorm_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {B : Matrix d d 𝕜} (hB : B.PosSemidef) :
    B ≤ ‖B‖ • (1 : Matrix d d 𝕜) :=
  hB.le_smul_one_of_l2_opNorm_le le_rfl

/-- Zero-masking a Gram matrix `Bᴴ * B` on `T : Finset S` equals the Gram matrix of the
column-masked factor `B * diagonal (fun s ↦ if s ∈ T then 1 else 0)`. -/
theorem zeroMaskedBlock_conjTranspose_mul_self {R m S : Type*} [Fintype m] [Fintype S]
    [DecidableEq S] [Semiring R] [StarRing R] (B : Matrix m S R) (T : Finset S) :
    (Bᴴ * B).zeroMaskedBlock T =
      (B * diagonal (fun s : S ↦ if s ∈ T then (1 : R) else 0))ᴴ *
        (B * diagonal (fun s : S ↦ if s ∈ T then (1 : R) else 0)) := by
  let D : Matrix S S R := diagonal (fun s : S ↦ if s ∈ T then (1 : R) else 0)
  have hd : Dᴴ = D := by
    dsimp only [D]
    rw [diagonal_conjTranspose]
    congr 1
    ext s
    by_cases hs : s ∈ T <;> simp [hs]
  change (Bᴴ * B).zeroMaskedBlock T = (B * D)ᴴ * (B * D)
  rw [zeroMaskedBlock_eq_diagonal_mul_diagonal, conjTranspose_mul, hd]
  simp only [D, Matrix.mul_assoc]

/-- Real transpose specialization of `Matrix.zeroMaskedBlock_conjTranspose_mul_self`. -/
theorem zeroMaskedBlock_transpose_mul_self {m S : Type*} [Fintype m] [Fintype S] [DecidableEq S]
    (B : Matrix m S ℝ) (T : Finset S) :
    (Bᵀ * B).zeroMaskedBlock T =
      (B * diagonal (fun s : S ↦ if s ∈ T then (1 : ℝ) else 0))ᵀ *
        (B * diagonal (fun s : S ↦ if s ∈ T then (1 : ℝ) else 0)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    zeroMaskedBlock_conjTranspose_mul_self B T

/-- Outer-product expansion of `B_T * B_Tᴴ` in terms of the columns `fun i ↦ B i s` of `B`. -/
theorem mul_diagonal_mul_conjTranspose_eq_finsetSumVecMulVec {𝕜 m S : Type*} [RCLike 𝕜]
    [Fintype S] [DecidableEq S] (B : Matrix m S 𝕜) (T : Finset S) :
    (B * diagonal (fun s : S ↦ if s ∈ T then (1 : 𝕜) else 0)) *
        (B * diagonal (fun s : S ↦ if s ∈ T then (1 : 𝕜) else 0))ᴴ =
      finsetSumVecMulVec T (fun s i ↦ B i s) := by
  set D : Matrix S S 𝕜 := diagonal (fun s : S ↦ if s ∈ T then (1 : 𝕜) else 0)
  have hBD (a : m) (s : S) : (B * D) a s = if s ∈ T then B a s else 0 := by
    rw [show D = diagonal (fun s : S ↦ if s ∈ T then (1 : 𝕜) else 0) from rfl, mul_diagonal]
    by_cases hs : s ∈ T <;> simp [hs]
  ext i j
  rw [Matrix.mul_apply, finsetSumVecMulVec_apply]
  have hterm (s : S) :
      (B * D) i s * (B * D)ᴴ s j = if s ∈ T then B i s * star (B j s) else 0 := by
    rw [conjTranspose_apply, hBD i s, hBD j s]
    by_cases hs : s ∈ T <;> simp [hs]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_ite_mem, Finset.univ_inter]

/-- Gram / outer-product operator-norm duality for zero-masked blocks over any `RCLike` scalar
field `𝕜`: `‖(Bᴴ * B).zeroMaskedBlock T‖ = ‖finsetSumVecMulVec T (fun s i ↦ B i s)‖`. -/
theorem l2_opNorm_zeroMaskedBlock_conjTranspose_mul_self {𝕜 m S : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype S] [DecidableEq S]
    (B : Matrix m S 𝕜) (T : Finset S) :
    ‖(Bᴴ * B).zeroMaskedBlock T‖ = ‖finsetSumVecMulVec T (fun s i ↦ B i s)‖ := by
  let BT : Matrix m S 𝕜 := B * diagonal (fun s : S ↦ if s ∈ T then (1 : 𝕜) else 0)
  calc ‖(Bᴴ * B).zeroMaskedBlock T‖
      = ‖BTᴴ * BT‖ := by rw [zeroMaskedBlock_conjTranspose_mul_self]
    _ = ‖BT‖ * ‖BT‖ := l2_opNorm_conjTranspose_mul_self BT
    _ = ‖BTᴴ‖ * ‖BTᴴ‖ := by rw [l2_opNorm_conjTranspose]
    _ = ‖BT * BTᴴ‖ := by
        simpa only [conjTranspose_conjTranspose] using (l2_opNorm_conjTranspose_mul_self BTᴴ).symm
    _ = ‖finsetSumVecMulVec T (fun s i ↦ B i s)‖ := by
        rw [mul_diagonal_mul_conjTranspose_eq_finsetSumVecMulVec]

/-- Real Gram / outer-product operator-norm duality for zero-masked blocks:
`‖(Bᵀ * B).zeroMaskedBlock T‖ = ‖finsetSumVecMulVec T (fun s i ↦ B i s)‖`. -/
theorem l2_opNorm_zeroMaskedBlock_transpose_mul_self {m S : Type*}
    [Fintype m] [DecidableEq m] [Fintype S] [DecidableEq S]
    (B : Matrix m S ℝ) (T : Finset S) :
    ‖(Bᵀ * B).zeroMaskedBlock T‖ = ‖finsetSumVecMulVec T (fun s i ↦ B i s)‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    l2_opNorm_zeroMaskedBlock_conjTranspose_mul_self B T

end ZeroMaskedBlock

/-! ### 2. Unconditional Multiway Regimes and Orthonormal Sharpness -/

section UnconditionalMultiway

/-- **Single-part (`r = 1`) isotropic bound** in Lean with standard Lean axioms: for any isotropic
family `sumVecMulVec u = 1` and `0 ≤ δ`, putting all indices in the single cell `T 0 = Finset.univ`
satisfies the multiway bound `((1 / √1 + √δ) ^ 2) • 1`. -/
theorem exists_isotropic_partition_of_eq_one {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq d] {r : ℕ} (hr : r = 1) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜)) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  subst hr
  refine ⟨fun _ ↦ Finset.univ, fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim,
    fun i ↦ ⟨0, Finset.mem_univ i⟩, fun j ↦ ?_⟩
  rw [finsetSumVecMulVec_univ, hiso, Nat.cast_one, Real.sqrt_one, div_one]
  have hsqrt_δ : Real.sqrt 0 ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ
  rw [Real.sqrt_zero] at hsqrt_δ
  have hge1 : (1 : ℝ) ≤ (1 + Real.sqrt δ) ^ 2 := by
    nlinarith
  rw [Matrix.le_iff]
  have hsub : ((1 + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) - 1 =
      (((1 + Real.sqrt δ) ^ 2 - 1 : ℝ)) • (1 : Matrix d d 𝕜) := by
    rw [sub_smul, one_smul]
  rw [hsub]
  exact PosSemidef.one.smul (sub_nonneg.mpr hge1)

/-- **Large-norm (`1 ≤ δ`) multiway isotropic bound** in Lean with standard Lean axioms: whenever
`1 ≤ r` and `1 ≤ δ`, putting all vectors into `T ⟨0, _⟩ = Finset.univ` and setting all remaining
cells to `∅` satisfies `finsetSumVecMulVec (T j) u ≤ ((1 / √r + √δ) ^ 2) • 1` for every `j`. -/
theorem exists_isotropic_partition_of_one_le {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq d] {r : ℕ} (hr : 1 ≤ r) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 1 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜)) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let T : Fin r → Finset ι := fun j ↦ if j = j₀ then Finset.univ else ∅
  have hsqrt_δ : 1 ≤ Real.sqrt δ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ
  have hdiv_nonneg : 0 ≤ 1 / Real.sqrt r := div_nonneg zero_le_one (Real.sqrt_nonneg r)
  set c : ℝ := (1 / Real.sqrt r + Real.sqrt δ) ^ 2
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    nlinarith
  refine ⟨T, ?_, fun i ↦ ⟨j₀, by simp [T]⟩, fun j ↦ ?_⟩
  · intro j₁ j₂ hne
    dsimp only [T]
    by_cases h₁ : j₁ = j₀
    · have h₂ : j₂ ≠ j₀ := fun h₂ ↦ hne (h₁.trans h₂.symm)
      simp [h₁, h₂]
    · simp [h₁]
  · dsimp only [T]
    split_ifs with hj
    · rw [finsetSumVecMulVec_univ, hiso, Matrix.le_iff]
      have hsub : c • (1 : Matrix d d 𝕜) - 1 = (c - 1) • (1 : Matrix d d 𝕜) := by
        rw [sub_smul, one_smul]
      rw [hsub]
      exact PosSemidef.one.smul (sub_nonneg.mpr hc1)
    · rw [finsetSumVecMulVec_empty]
      exact (PosSemidef.one.smul (zero_le_one.trans hc1)).nonneg

/-- **Exact `(r : ℝ)⁻¹ • A` multiway partition of `r`-duplicated families** in Lean with standard
Lean axioms: for `1 ≤ r` and any `v : ι → d → 𝕜`, the duplicated family `fun p : Fin r × ι ↦ v p.2`
splits into `r` pairwise-disjoint slices each achieving exact outer-product sum `(r : ℝ)⁻¹ • A`. -/
theorem exists_multiway_partition_sumVecMulVec_eq_inv_smul {𝕜 ι d : Type*} [RCLike 𝕜]
    [Fintype ι] {r : ℕ} (hr : 1 ≤ r) (v : ι → d → 𝕜) :
    ∃ T : Fin r → Finset (Fin r × ι),
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ p : Fin r × ι, ∃ j : Fin r, p ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) (fun p : Fin r × ι ↦ v p.2) =
          (r : ℝ)⁻¹ • sumVecMulVec (fun p : Fin r × ι ↦ v p.2) := by
  let emb (j : Fin r) : ι ↪ Fin r × ι :=
    ⟨fun i ↦ (j, i), fun i₁ i₂ h ↦ congrArg Prod.snd h⟩
  let T : Fin r → Finset (Fin r × ι) := fun j ↦ Finset.univ.map (emb j)
  have hslice (j : Fin r) :
      finsetSumVecMulVec (T j) (fun p : Fin r × ι ↦ v p.2) = sumVecMulVec v := by
    rw [finsetSumVecMulVec_def, sumVecMulVec_def, Finset.sum_map]
    rfl
  have hfull :
      sumVecMulVec (fun p : Fin r × ι ↦ v p.2) = (r : ℝ) • sumVecMulVec v := by
    calc sumVecMulVec (fun p : Fin r × ι ↦ v p.2)
        = ∑ _ : Fin r, sumVecMulVec v := by
          rw [sumVecMulVec_def, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ (sumVecMulVec_def v).symm
      _ = r • sumVecMulVec v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (r : ℝ) • sumVecMulVec v := by
          ext a b
          simp [RCLike.real_smul_eq_coe_mul]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨T, ?_, ?_, fun j ↦ ?_⟩
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨i₂, -, h₂⟩ := Finset.mem_map.mp hp₂
    exact hne (congrArg Prod.fst h₂).symm
  · rintro ⟨j, i⟩
    exact ⟨j, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  · rw [hslice j, hfull, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]

/-- **Orthonormal-basis sharpness of the `+ √δ` additive term** in Lean with standard Lean axioms:
for `2 ≤ r`, the standard basis `u : Fin r → Fin r → ℝ` satisfies `sumVecMulVec u = 1` and
`u i ⬝ᵥ u i ≤ 1`, yet for every `η < 1` no covering `T : Fin r → Finset (Fin r)` of `Fin r` can
bound all partial sums below `η • 1`. -/
theorem not_exists_isotropic_partition_lt_one_of_orthonormal {r : ℕ} (hr : 2 ≤ r) {η : ℝ}
    (hη : η < 1) :
    let u : Fin r → Fin r → ℝ := fun i j ↦ if i = j then 1 else 0
    (sumVecMulVec u = (1 : Matrix (Fin r) (Fin r) ℝ) ∧ ∀ i : Fin r, u i ⬝ᵥ u i ≤ 1) ∧
      ¬ ∃ T : Fin r → Finset (Fin r),
        (∀ i : Fin r, ∃ j : Fin r, i ∈ T j) ∧
        ∀ j : Fin r, finsetSumVecMulVec (T j) u ≤ η • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  dsimp only
  set u : Fin r → Fin r → ℝ := fun i j ↦ if i = j then 1 else 0
  have hu_dot (i : Fin r) : u i ⬝ᵥ u i = 1 := by
    simp [u, dotProduct]
  have hiso : sumVecMulVec u = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext a b
    rw [sumVecMulVec_apply, Matrix.one_apply]
    simp only [u, star_trivial]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia
        simp [hia]
      · intro ha
        exact (ha (Finset.mem_univ a)).elim
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i = a
      · subst hia
        simp [hab]
      · simp [hia]
  refine ⟨⟨hiso, fun i ↦ (hu_dot i).le⟩, ?_⟩
  rintro ⟨T, hcov, hbound⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  obtain ⟨j₀, hj₀⟩ := hcov i₀
  have hle : Matrix.vecMulVec (u i₀) (u i₀) ≤ η • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hmem : Matrix.vecMulVec (u i₀) (star (u i₀)) ≤ finsetSumVecMulVec (T j₀) u :=
      vecMulVec_le_finsetSumVecMulVec hj₀ u
    simpa only [star_trivial] using hmem.trans (hbound j₀)
  have hq :
      0 ≤ u i₀ ⬝ᵥ
        (η • (1 : Matrix (Fin r) (Fin r) ℝ) - Matrix.vecMulVec (u i₀) (u i₀)) *ᵥ u i₀ := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (u i₀)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_vecMulVec_mulVec, hu_dot i₀, mul_one, one_pow] at hq
  linarith

end UnconditionalMultiway

/-! ### 3. Marcus–Spielman–Srivastava Random Rank-One Sum and Multiway Isotropic Partition -/

section MultiwayPartitionTheorem

/-- Canonical star-ring embedding of any `RCLike` scalar field `𝕜` into `ℂ`. -/
private def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring
  map_mul' x y := by
    have hre : RCLike.re (x * y) = RCLike.re x * RCLike.re y - RCLike.im x * RCLike.im y := by
      simp
    have him : RCLike.im (x * y) = RCLike.re x * RCLike.im y + RCLike.im x * RCLike.re y := by
      simp
    rw [hre, him, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplex 𝕜 (star x) = star (rclikeToComplex 𝕜 x) := by
  change (RCLike.re (star x) : ℂ) + (RCLike.im (star x) : ℂ) * Complex.I =
    star ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I)
  simp only [RCLike.star_def, RCLike.conj_re, RCLike.conj_im, Complex.ofReal_neg, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (rclikeToComplex 𝕜 x).re = RCLike.re x := by
  simp [rclikeToComplex]

private lemma dotProduct_vecMulVec_mulVec_eq {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    (a b c d' : α → K) :
    a ⬝ᵥ Matrix.vecMulVec b c *ᵥ d' = (a ⬝ᵥ b) * (c ⬝ᵥ d') := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- **MSS Theorem 5.1 (Barrier root bound for the complex mixed characteristic polynomial):**
for Hermitian PSD matrices `A : Fin m → Matrix d d ℂ` summing to `1` with
`∀ i, (A i).trace.re ≤ ε` (`0 < ε`), every real root of `complexMixedCharPoly A` is at most
`(1 + Real.sqrt ε) ^ 2`. -/
private lemma complexMixedCharPoly_root_le {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {A : Fin m → Matrix d d ℂ} (hsum : ∑ i : Fin m, A i = 1)
    (hA : ∀ i : Fin m, (A i).PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (htr : ∀ i : Fin m, (A i).trace.re ≤ ε) :
    ∀ r ∈ (complexMixedCharPoly A).roots, r ≤ (1 + Real.sqrt ε) ^ 2 := by
  have hAherm (i : Fin m) : (A i).IsHermitian := (hA i).isHermitian
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.realPartMvPoly (linearPencilDetPoly A)
  have hQ_stab : (Q.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
    isHalfPlaneStable_map_realPartMvPoly_linearPencilDetPoly hsum hA
  let t : ℝ := ε + Real.sqrt ε
  let δ : ℝ := 1 + Real.sqrt ε
  let φ : ℝ := Real.sqrt ε / (1 + Real.sqrt ε)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ht : 0 < t := add_pos hε hsqrt_pos
  have hδ : 0 < δ := by positivity
  have hcond : φ + 1 / δ = 1 := by
    dsimp only [φ, δ]
    field_simp [hδ.ne']
    ring
  have hε_div_t : ε / t = φ := by
    dsimp only [t, φ]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc ε / (ε + Real.sqrt ε)
        = (Real.sqrt ε * Real.sqrt ε) / (Real.sqrt ε * Real.sqrt ε + Real.sqrt ε) := by
          rw [hsq]
      _ = Real.sqrt ε / (1 + Real.sqrt ε) := by
          field_simp [hsqrt_pos.ne', hδ.ne']
          ring
  have hQ_above : Q.IsRealAboveRoots (fun _ ↦ t) := by
    rw [MvPolynomial.isRealAboveRoots_iff]
    refine ⟨hQ_stab, ?_, fun y hy ↦ ?_⟩
    · simpa only [add_zero] using
        eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_pos hsum hA ht (fun _ ↦ le_rfl)
    · have hy' : y = fun i ↦ t + (y i - t) := by ext i; ring
      rw [hy']
      exact eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_ne_zero hsum hA ht
        fun i ↦ sub_nonneg.mpr (hy i)
  have hQ_bar : ∀ i : Fin m, MvPolynomial.barrierRatio Q i (fun _ ↦ t) ≤ φ := by
    intro i
    rw [MvPolynomial.barrierRatio_def,
      eval_pderiv_div_eval_realPartMvPoly_linearPencilDetPoly hsum hAherm ht i, ← hε_div_t]
    exact div_le_div_of_nonneg_right (htr i) ht.le
  have hind : ∀ l : List (Fin m), l.Nodup →
      let P := l.foldr (fun j R ↦ R - MvPolynomial.pderiv j R) Q
      let z : Fin m → ℝ := fun k ↦ if k ∈ l then t + δ else t
      P.IsRealAboveRoots z ∧ ∀ i : Fin m, MvPolynomial.barrierRatio P i z ≤ φ := by
    intro l hl
    induction l with
    | nil => simpa using ⟨hQ_above, hQ_bar⟩
    | cons a s ih =>
      obtain ⟨ha_not, hs_nd⟩ := List.nodup_cons.mp hl
      obtain ⟨hPs, hbrs⟩ := ih hs_nd
      let zs : Fin m → ℝ := fun k ↦ if k ∈ s then t + δ else t
      have hstep := hPs.sub_pderiv_shift a hδ (by linarith [hbrs a, hcond])
      have hz_eq :
          Function.update zs a (zs a + δ) = fun k ↦ if k ∈ a :: s then t + δ else t := by
        ext k
        by_cases hka : k = a
        · subst hka; simp [zs, ha_not]
        · simp [zs, hka]
      rw [hz_eq] at hstep
      exact ⟨hstep.1, fun i ↦ (hstep.2 i).trans (hbrs i)⟩
  have hfin := hind (List.finRange m) (List.nodup_finRange m)
  have htd : t + δ = (1 + Real.sqrt ε) ^ 2 := by
    dsimp only [t, δ]
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith
  have hfin_eq : (fun k : Fin m ↦ if k ∈ List.finRange m then t + δ else t) =
      fun _ ↦ (1 + Real.sqrt ε) ^ 2 := by
    ext k; simp [List.mem_finRange, htd]
  rw [hfin_eq] at hfin
  intro r hr
  by_contra hgt
  push Not at hgt
  have hne : MvPolynomial.eval (fun _ : Fin m ↦ r)
      ((List.finRange m).foldr (fun j R ↦ R - MvPolynomial.pderiv j R) Q) ≠ 0 :=
    hfin.1.eval_ne_zero fun _ ↦ hgt.le
  rw [← MvPolynomial.finsetProdOneSubPDeriv_univ_eq_foldr] at hne
  rw [← eval_complexMixedCharPoly_eq_finsetProdOneSubPDeriv_linearPencilDetPoly
    hsum hAherm r] at hne
  exact hne (Polynomial.isRoot_of_mem_roots hr)

/-- **Marcus–Spielman–Srivastava random rank-one sum theorem** (Marcus, Spielman, and Srivastava,
*Ann. of Math.* (2) 182 (2015), 327–350, Theorem 1.4). Let `d` be a finite index type and for each
`i : Fin m` let `(p i, v i)` be a finite probability distribution on vectors in `ℂ^d` (`0 ≤ p i j`,
`∑ j, p i j = 1`) such that the expected outer-product matrices satisfy
`∑ i, ∑ j, p i j • (v i j)(v i j)^* = 1` and each expected squared norm is at most `ε` (`0 ≤ ε`).
Then there exists a positive-probability choice `f : ∀ i, κ i` (`∀ i, 0 < p i (f i)`) such that
`∑ i, (v i (f i))(v i (f i))^* ≤ ((1 + √ε) ^ 2) • 1`. -/
theorem marcusSpielmanSrivastava_random_rankOne_sum
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, κ i → ℝ) (v : ∀ i, κ i → d → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j : κ i, p i j = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hiso : ∑ i : Fin m, ∑ j : κ i,
      (p i j : ℂ) • Matrix.vecMulVec (v i j) (star (v i j)) = (1 : Matrix d d ℂ))
    (hnorm : ∀ i : Fin m, ∑ j : κ i, p i j * (star (v i j) ⬝ᵥ v i j).re ≤ ε) :
    ∃ f : ∀ i : Fin m, κ i,
      (∀ i, 0 < p i (f i)) ∧
      (∑ i : Fin m, Matrix.vecMulVec (v i (f i)) (star (v i (f i)))) ≤
        ((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d ℂ) := by
  by_cases hd : Nonempty d
  · let : Nonempty d := hd
    let A : Fin m → Matrix d d ℂ :=
      fun i ↦ ∑ j : κ i, (p i j : ℂ) • Matrix.vecMulVec (v i j) (star (v i j))
    have hA_psd (i : Fin m) : (A i).PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
      simpa [← Complex.real_smul] using (posSemidef_vecMulVec_self_star (v i j)).smul (hp i j)
    have hA_tr (i : Fin m) : (A i).trace.re ≤ ε := by
      have htr_eq : (A i).trace.re = ∑ j : κ i, p i j * (star (v i j) ⬝ᵥ v i j).re := by
        simp only [A, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [htr_eq]
      exact hnorm i
    have hε_pos : 0 < ε := by
      by_contra hle
      have hε0 : ε = 0 := le_antisymm (not_lt.mp hle) hε
      have hsum_tr : (∑ i : Fin m, (A i).trace.re) = (Fintype.card d : ℝ) := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, hiso]
        simp [Matrix.trace_one]
      have hle0 : ∑ i : Fin m, (A i).trace.re ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ (hA_tr i).trans hε0.le
      have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
      linarith
    have hroots := complexMixedCharPoly_root_le hiso hA_psd hε_pos hA_tr
    exact exists_choice_loewner_le_of_complexMixedCharPoly_roots_le p v hp hsum hroots
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hex (i : Fin m) : ∃ j : κ i, 0 < p i j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : κ i, p i j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hp i j)
      linarith [hsum i]
    choose f hf using hex
    refine ⟨f, hf, ?_⟩
    rw [Subsingleton.elim (∑ i : Fin m, Matrix.vecMulVec (v i (f i)) (star (v i (f i))))
      (((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d ℂ))]

/-- **Marcus–Spielman–Srivastava multiway isotropic spectral partition theorem**
(Marcus, Spielman, and Srivastava, *Ann. of Math.* (2) 182 (2015), 327–350, Corollary 1.5).
Given `1 ≤ r`, an isotropic finite vector family `u : ι → d → 𝕜` (`sumVecMulVec u = 1`) over an
`RCLike` scalar field `𝕜`, and `0 ≤ δ` bounding `re (star (u i) ⬝ᵥ u i) ≤ δ` for every `i : ι`,
there exists a pairwise-disjoint `r`-partition `T : Fin r → Finset ι` covering `ι` such that
`finsetSumVecMulVec (T j) u ≤ ((1 / √r + √δ) ^ 2) • 1` for every `j : Fin r`. -/
theorem marcusSpielmanSrivastava_isotropic_partition
    {𝕜 : Type*} [RCLike 𝕜] {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {r : ℕ} (hr : 1 ≤ r) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜))
    (hnorm : ∀ i : ι, RCLike.re (star (u i) ⬝ᵥ u i) ≤ δ) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  by_cases hr1 : r = 1
  · exact exists_isotropic_partition_of_eq_one hr1 u hδ hiso
  by_cases hδ1 : 1 ≤ δ
  · exact exists_isotropic_partition_of_one_le hr u hδ1 hiso
  by_cases hd : IsEmpty d
  · let : IsEmpty d := hd
    let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    let T : Fin r → Finset ι := fun j ↦ if j = j₀ then Finset.univ else ∅
    refine ⟨T, ?_, fun i ↦ ⟨j₀, by simp [T]⟩, fun j ↦ ?_⟩
    · intro j₁ j₂ hne
      dsimp only [T]
      by_cases h₁ : j₁ = j₀
      · have h₂ : j₂ ≠ j₀ := fun h₂ ↦ hne (h₁.trans h₂.symm)
        simp [h₁, h₂]
      · simp [h₁]
    · rw [Subsingleton.elim (finsetSumVecMulVec (T j) u)
        (((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜))]
  have : Nonempty d := not_isEmpty_iff.mp hd
  classical
  let φ : 𝕜 →+* ℂ := rclikeToComplex 𝕜
  have hφ_star (x : 𝕜) : φ (star x) = star (φ x) := rclikeToComplex_star x
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let uC : Fin m → d → ℂ := fun i a ↦ φ (u (e i) a)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  let p : Fin m → Fin r → ℝ := fun _ _ ↦ (r : ℝ)⁻¹
  let w : Fin m → Fin r → (Fin r × d) → ℂ := fun i j ka ↦
    if ka.1 = j then (Real.sqrt (r : ℝ) : ℂ) * uC i ka.2 else 0
  have hp_nonneg (i : Fin m) (j : Fin r) : 0 ≤ p i j := inv_nonneg.mpr hr_pos.le
  have hp_sum (i : Fin m) : ∑ j : Fin r, p i j = 1 := by
    simp [p, Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hr_pos.ne']
  have hsq_r : (Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le, Complex.ofReal_natCast]
  have huC_iso : ∑ i : Fin m, Matrix.vecMulVec (uC i) (star (uC i)) = (1 : Matrix d d ℂ) := by
    ext a b
    have hmap := congrArg (fun x ↦ φ x) (congrFun (congrFun hiso a) b)
    rw [sumVecMulVec_apply, map_sum] at hmap
    have hesum : ∑ i : Fin m, uC i a * star (uC i b) = ∑ s : ι, φ (u s a * star (u s b)) := by
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      rw [map_mul, hφ_star]
    rw [Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hesum, hmap]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hw_iso : ∑ i : Fin m, ∑ j : Fin r,
      (p i j : ℂ) • Matrix.vecMulVec (w i j) (star (w i j)) =
      (1 : Matrix (Fin r × d) (Fin r × d) ℂ) := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, w, p]
    have hinner (i : Fin m) : ∑ j : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
        ((if k₁ = j then (Real.sqrt (r : ℝ) : ℂ) * uC i a₁ else 0) *
          star (if k₂ = j then (Real.sqrt (r : ℝ) : ℂ) * uC i a₂ else 0)) =
        if k₁ = k₂ then uC i a₁ * star (uC i a₂) else 0 := by
      rw [Finset.sum_eq_single k₁]
      · by_cases hk : k₁ = k₂
        · subst hk
          have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
            Complex.ofReal_inv]
          calc ((r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * uC i a₁ *
                ((Real.sqrt r : ℂ) * (starRingEnd ℂ) (uC i a₂)))
              = ((r : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))) *
                (uC i a₁ * (starRingEnd ℂ) (uC i a₂)) := by
                push_cast; ring
            _ = uC i a₁ * (starRingEnd ℂ) (uC i a₂) := by
                rw [hsq_r, inv_mul_cancel₀ hrC, one_mul]
        · have hk' : k₂ ≠ k₁ := Ne.symm hk
          simp [hk, hk']
      · intro j _ hjk₁
        have hk₁j : k₁ ≠ j := Ne.symm hjk₁
        simp [hk₁j]
      · intro h; exact (h (Finset.mem_univ k₁)).elim
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    by_cases hk : k₁ = k₂
    · subst hk
      have hab := congrFun (congrFun huC_iso a₁) a₂
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply] at hab
      simp only [↓reduceIte, hab]
      by_cases ha : a₁ = a₂ <;> simp [Matrix.one_apply, ha]
    · simp [hk]
  have hw_norm (i : Fin m) :
      ∑ j : Fin r, p i j * (star (w i j) ⬝ᵥ w i j).re ≤ (r : ℝ) * δ := by
    have hdot (j : Fin r) : (star (w i j) ⬝ᵥ w i j).re =
        (r : ℝ) * RCLike.re (star (u (e i)) ⬝ᵥ u (e i)) := by
      have hterm : star (w i j) ⬝ᵥ w i j =
          ((r : ℝ) : ℂ) * φ (star (u (e i)) ⬝ᵥ u (e i)) := by
        simp only [dotProduct, Pi.star_apply, w, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul, hφ_star]
          simp only [uC, star_mul', RCLike.star_def, Complex.conj_ofReal]
          calc (Real.sqrt r : ℂ) * (starRingEnd ℂ) (φ (u (e i) a)) *
                ((Real.sqrt r : ℂ) * φ (u (e i) a))
              = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by ring
            _ = (r : ℂ) * ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by rw [hsq_r]
            _ = ((r : ℝ) : ℂ) * ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by simp
        · intro k _ hkj
          simp [hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    simp_rw [hdot, p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (hnorm (e i)) hr_pos.le
  obtain ⟨f, _, hf_le⟩ := marcusSpielmanSrivastava_random_rankOne_sum p w hp_nonneg hp_sum
    (mul_nonneg hr_pos.le hδ) hw_iso hw_norm
  let T : Fin r → Finset ι := fun j ↦ Finset.univ.filter (fun s ↦ f (e.symm s) = j)
  refine ⟨T, ?_, ?_, fun j ↦ ?_⟩
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
    rw [Finset.mem_filter] at hs₁ hs₂
    exact hs₁.2.symm.trans hs₂.2
  · intro s
    exact ⟨f (e.symm s), Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  · have hbound_eq : (1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 / (r : ℝ) =
        (1 / Real.sqrt (r : ℝ) + Real.sqrt δ) ^ 2 := by
      rw [Real.sqrt_mul hr_pos.le]
      field_simp [hsqrt_r_pos.ne']
      exact Real.sq_sqrt hr_pos.le
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
        finsetSumVecMulVec (T j) u).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (posSemidef_finsetSumVecMulVec (T j) u).isHermitian
      simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    refine ⟨hH, fun x ↦ ?_⟩
    let xC : (Fin r × d) → ℂ := fun ka ↦ if ka.1 = j then φ (x ka.2) else 0
    have hq_nonneg := (Matrix.le_iff.mp hf_le).dotProduct_mulVec_nonneg xC
    have hq_re : 0 ≤ (star xC ⬝ᵥ
        (((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 : ℝ) • (1 : Matrix (Fin r × d) (Fin r × d) ℂ) -
          ∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ xC).re :=
      (RCLike.nonneg_iff.mp hq_nonneg).1
    have hterm1 : (star xC ⬝ᵥ (((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 : ℝ) •
        (1 : Matrix (Fin r × d) (Fin r × d) ℂ)) *ᵥ xC).re =
        (1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 * RCLike.re (star x ⬝ᵥ x) := by
      have hxC_dot : star xC ⬝ᵥ xC = φ (star x ⬝ᵥ x) := by
        simp only [dotProduct, Pi.star_apply, xC, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul, hφ_star]
        · intro k _ hkj; simp [hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hxC_dot, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    have hterm2 : (star xC ⬝ᵥ (∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ
        xC).re = (r : ℝ) * RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
      have hdot_sum : star xC ⬝ᵥ
          (∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ xC =
          ((r : ℝ) : ℂ) * φ (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        have hEach (i : Fin m) :
            star xC ⬝ᵥ Matrix.vecMulVec (w i (f i)) (star (w i (f i))) *ᵥ xC =
              if f i = j then ((r : ℝ) : ℂ) *
                φ (star x ⬝ᵥ Matrix.vecMulVec (u (e i)) (star (u (e i))) *ᵥ x) else 0 := by
          rw [dotProduct_vecMulVec_mulVec_eq, dotProduct_vecMulVec_mulVec_eq]
          have hwx : star xC ⬝ᵥ w i (f i) =
              if f i = j then (Real.sqrt r : ℂ) * φ (star x ⬝ᵥ u (e i)) else 0 := by
            simp only [dotProduct, Pi.star_apply, xC, w, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single j]
            · by_cases hfj : f i = j
              · subst hfj
                simp only [↓reduceIte, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul, hφ_star]
                simp only [uC]
                ring
              · have hjf : j ≠ f i := Ne.symm hfj
                simp [hfj, hjf]
            · intro k _ hkj; simp [hkj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          have hwx' : star (w i (f i)) ⬝ᵥ xC =
              if f i = j then (Real.sqrt r : ℂ) * φ (star (u (e i)) ⬝ᵥ x) else 0 := by
            simp only [dotProduct, Pi.star_apply, xC, w, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single j]
            · by_cases hfj : f i = j
              · subst hfj
                simp only [↓reduceIte, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul, hφ_star]
                simp only [uC, star_mul', RCLike.star_def, Complex.conj_ofReal]
                ring
              · have hjf : j ≠ f i := Ne.symm hfj
                simp [hfj, hjf]
            · intro k _ hkj; simp [hkj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hwx, hwx']
          by_cases hfj : f i = j
          · simp only [hfj, ↓reduceIte, map_mul]
            calc (Real.sqrt r : ℂ) * φ (star x ⬝ᵥ u (e i)) *
                  ((Real.sqrt r : ℂ) * φ (star (u (e i)) ⬝ᵥ x))
                = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                  (φ (star x ⬝ᵥ u (e i)) * φ (star (u (e i)) ⬝ᵥ x)) := by ring
              _ = ((r : ℝ) : ℂ) * (φ (star x ⬝ᵥ u (e i)) * φ (star (u (e i)) ⬝ᵥ x)) := by
                  rw [hsq_r, Complex.ofReal_natCast]
          · simp [hfj]
        simp_rw [hEach]
        rw [finsetSumVecMulVec_def, Matrix.sum_mulVec, dotProduct_sum, map_sum, Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi.2⟩
        · intro i₁ _ i₂ _ heq; exact e.injective heq
        · intro s hs
          rw [Finset.mem_filter] at hs
          exact ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, e.apply_symm_apply s⟩
        · intro _ _; rfl
      rw [hdot_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hterm1, hterm2] at hq_re
    have hdiv : 0 ≤ ((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 / (r : ℝ)) * RCLike.re (star x ⬝ᵥ x) -
        RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
      have hdiv' : 0 ≤ ((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 * RCLike.re (star x ⬝ᵥ x) -
          (r : ℝ) * RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x)) / (r : ℝ) :=
        div_nonneg hq_re hr_pos.le
      rwa [sub_div, mul_div_right_comm, mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv'
    rw [hbound_eq] at hdiv
    set A : Matrix d d 𝕜 :=
      ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
        finsetSumVecMulVec (T j) u
    have hval_eq :
        (star x ⬝ᵥ A *ᵥ x) =
          ((((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) * RCLike.re (star x ⬝ᵥ x) -
            RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) : ℝ) : 𝕜) := by
      have him0 : RCLike.im (star x ⬝ᵥ A *ᵥ x) = 0 := by
        have hconj : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
          calc star (star x ⬝ᵥ A *ᵥ x)
              = star (A *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star, dotProduct_comm]
            _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
            _ = star x ⬝ᵥ A *ᵥ x := by rw [hH.eq, ← Matrix.dotProduct_mulVec]
        exact RCLike.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj)
      have hre_eq : RCLike.re (star x ⬝ᵥ A *ᵥ x) =
          (1 / Real.sqrt r + Real.sqrt δ) ^ 2 * RCLike.re (star x ⬝ᵥ x) -
            RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
        rw [show A = ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
            finsetSumVecMulVec (T j) u from rfl,
          Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      rw [← hre_eq]
      exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him0)).symm
    change 0 ≤ star x ⬝ᵥ A *ᵥ x
    rw [hval_eq]
    exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; exact hdiv, RCLike.ofReal_im _⟩

/-- Euclidean `ℓ₂` operator-norm formulation of
`Matrix.marcusSpielmanSrivastava_isotropic_partition` over any `RCLike` scalar field `𝕜`. -/
theorem marcusSpielmanSrivastava_isotropic_partition_opNorm
    {𝕜 : Type*} [RCLike 𝕜] {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {r : ℕ} (hr : 1 ≤ r) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜))
    (hnorm : ∀ i : ι, RCLike.re (star (u i) ⬝ᵥ u i) ≤ δ) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        ‖finsetSumVecMulVec (T j) u‖ ≤ (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
  obtain ⟨T, hdisj, hcov, hbound⟩ :=
    marcusSpielmanSrivastava_isotropic_partition hr u hδ hiso hnorm
  refine ⟨T, hdisj, hcov, fun j ↦ ?_⟩
  exact (posSemidef_finsetSumVecMulVec (T j) u).l2_opNorm_le_of_le_smul_one
    (sq_nonneg _) (hbound j)

/-- Real specialization of `Matrix.marcusSpielmanSrivastava_isotropic_partition` delivering
pairwise disjointness, exhaustiveness, Loewner upper bounds, and Euclidean `ℓ₂` operator-norm
bounds simultaneously. -/
theorem marcusSpielmanSrivastava_isotropic_partition_real
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {r : ℕ} (hr : 1 ≤ r) (u : ι → d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d ℝ))
    (hnorm : ∀ i : ι, u i ⬝ᵥ u i ≤ δ) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      (∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d ℝ)) ∧
      ∀ j : Fin r,
        ‖finsetSumVecMulVec (T j) u‖ ≤ (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
  have hnorm' : ∀ i : ι, RCLike.re (star (u i) ⬝ᵥ u i) ≤ δ := by
    simpa only [star_trivial, RCLike.re_to_real] using hnorm
  obtain ⟨T, hdisj, hcov, hbound⟩ :=
    marcusSpielmanSrivastava_isotropic_partition hr u hδ hiso hnorm'
  refine ⟨T, hdisj, hcov, hbound, fun j ↦ ?_⟩
  exact (posSemidef_finsetSumVecMulVec (T j) u).l2_opNorm_le_of_le_smul_one
    (sq_nonneg _) (hbound j)

/-- **Unit-diagonal positive-semidefinite principal-block partitioning.** Every real
positive-semidefinite matrix `M : Matrix S S ℝ` on a finite set `S` with unit diagonal
`∀ s, M s s = 1` admits, for every `1 ≤ q`, a pairwise-disjoint `q`-partition `T : Fin q →
Finset S` covering `S` such that every zero-masked principal block satisfies
`‖M.zeroMaskedBlock (T i)‖ ≤ (√(‖M‖ / q) + 1) ^ 2`. -/
theorem PosSemidef.exists_zeroMaskedBlock_partition_opNorm_le
    {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M.PosSemidef) (hdiag : ∀ s : S, M s s = 1) {q : ℕ} (hq : 1 ≤ q) :
    ∃ T : Fin q → Finset S,
      (∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ s : S, ∃ i : Fin q, s ∈ T i) ∧
      ∀ i : Fin q, ‖M.zeroMaskedBlock (T i)‖ ≤ (Real.sqrt (‖M‖ / q) + 1) ^ 2 := by
  by_cases hS : Nonempty S
  · let : Nonempty S := hS
    obtain ⟨s₀⟩ := hS
    have hμ_ge_one : 1 ≤ ‖M‖ := by
      have h1 : ‖M s₀ s₀‖ ≤ ‖M‖ := Matrix.norm_apply_le_l2_opNorm M s₀ s₀
      simpa [hdiag s₀] using h1
    have hμ_pos : 0 < ‖M‖ := zero_lt_one.trans_le hμ_ge_one
    obtain ⟨B, hBM⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
    rw [conjTranspose_eq_transpose_of_trivial] at hBM
    let b : S → S → ℝ := fun s i ↦ B i s
    have hb_norm (s : S) : b s ⬝ᵥ b s = 1 := by
      have hss : (Bᵀ * B) s s = 1 := hBM ▸ hdiag s
      simpa [b, dotProduct, Matrix.mul_apply] using hss
    have hBBT : sumVecMulVec b = B * Bᵀ := by
      ext i j
      simp [b, sumVecMulVec_apply, Matrix.mul_apply]
    have hBBT_psd : (B * Bᵀ).PosSemidef := hBBT ▸ posSemidef_sumVecMulVec b
    have hBBT_norm : ‖B * Bᵀ‖ = ‖M‖ := by
      have h1 := l2_opNorm_zeroMaskedBlock_transpose_mul_self B Finset.univ
      rw [zeroMaskedBlock_univ, ← hBM, finsetSumVecMulVec_univ, hBBT] at h1
      exact h1.symm
    have hBBT_le : B * Bᵀ ≤ ‖M‖ • (1 : Matrix S S ℝ) :=
      hBBT_norm ▸ hBBT_psd.le_l2_opNorm_smul_one
    let u₀ : S → S → ℝ := fun s ↦ (Real.sqrt ‖M‖)⁻¹ • b s
    have hsq_inv : (Real.sqrt ‖M‖)⁻¹ * (Real.sqrt ‖M‖)⁻¹ = ‖M‖⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hμ_pos.le]
    have hu₀_sum : sumVecMulVec u₀ = ‖M‖⁻¹ • (B * Bᵀ) := by
      ext i j
      simp only [u₀, sumVecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_trivial,
        Matrix.smul_apply, ← hBBT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc (Real.sqrt ‖M‖)⁻¹ * b s i * ((Real.sqrt ‖M‖)⁻¹ * b s j)
          = ((Real.sqrt ‖M‖)⁻¹ * (Real.sqrt ‖M‖)⁻¹) * (b s i * b s j) := by ring
        _ = ‖M‖⁻¹ * (b s i * b s j) := by rw [hsq_inv]
    have hu₀_le_one : sumVecMulVec u₀ ≤ (1 : Matrix S S ℝ) := by
      rw [hu₀_sum, Matrix.le_iff]
      have hsub : (1 : Matrix S S ℝ) - ‖M‖⁻¹ • (B * Bᵀ) =
          ‖M‖⁻¹ • (‖M‖ • (1 : Matrix S S ℝ) - B * Bᵀ) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
      rw [hsub]
      exact (Matrix.le_iff.mp hBBT_le).smul (inv_nonneg.mpr hμ_pos.le)
    let C : Matrix S S ℝ := 1 - sumVecMulVec u₀
    have hC_psd : C.PosSemidef := Matrix.le_iff.mp hu₀_le_one
    obtain ⟨G, hGC⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hC_psd
    rw [conjTranspose_eq_transpose_of_trivial] at hGC
    let g : S → S → ℝ := fun k s ↦ G k s
    have hg_sum : sumVecMulVec g = C := by
      ext i j
      rw [hGC, sumVecMulVec_apply, Matrix.mul_apply]
      simp [g]
    have hg_norm (k : S) : g k ⬝ᵥ g k ≤ 1 := by
      have hk_le : Matrix.vecMulVec (g k) (g k) ≤ (1 : Matrix S S ℝ) := by
        have h1 : Matrix.vecMulVec (g k) (star (g k)) ≤ sumVecMulVec g :=
          vecMulVec_le_sumVecMulVec k g
        rw [star_trivial, hg_sum] at h1
        have hC_le : C ≤ (1 : Matrix S S ℝ) := by
          rw [Matrix.le_iff]
          simpa [C] using posSemidef_sumVecMulVec u₀
        exact h1.trans hC_le
      have hpinv1 : (1 : Matrix S S ℝ).hermitianPseudoInverse = 1 := by
        rw [hermitianPseudoInverse_of_posDef PosDef.one, inv_one]
      have hlev := dotProduct_hermitianPseudoInverse_mulVec_le_one_of_vecMulVec_le hk_le
      rwa [hpinv1, one_mulVec] at hlev
    let N : ℕ := Nat.ceil ‖M‖
    have hN_ge_M : ‖M‖ ≤ (N : ℝ) := Nat.le_ceil ‖M‖
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := hμ_ge_one.trans hN_ge_M
    have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN_ge_one
    let w : Fin N × S → S → ℝ := fun p ↦ (Real.sqrt N)⁻¹ • g p.2
    have hsq_N : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
    have hw_sum : sumVecMulVec w = C := by
      have hw_dup : sumVecMulVec w = (N : ℝ)⁻¹ • sumVecMulVec (fun p : Fin N × S ↦ g p.2) := by
        ext i j
        simp only [w, sumVecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_trivial,
          Matrix.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        calc (Real.sqrt N)⁻¹ * g p.2 i * ((Real.sqrt N)⁻¹ * g p.2 j)
            = ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) * (g p.2 i * g p.2 j) := by ring
          _ = (N : ℝ)⁻¹ * (g p.2 i * g p.2 j) := by rw [hsq_N]
      have hprod : sumVecMulVec (fun p : Fin N × S ↦ g p.2) = (N : ℝ) • sumVecMulVec g := by
        calc sumVecMulVec (fun p : Fin N × S ↦ g p.2)
            = ∑ _ : Fin N, sumVecMulVec g := by
              rw [sumVecMulVec_def, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun _ _ ↦ (sumVecMulVec_def g).symm
          _ = N • sumVecMulVec g := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ = (N : ℝ) • sumVecMulVec g := by
              ext a b
              simp
      rw [hw_dup, hprod, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul, hg_sum]
    let u : S ⊕ (Fin N × S) → S → ℝ := Sum.elim u₀ w
    have hu_iso : sumVecMulVec u = (1 : Matrix S S ℝ) := by
      rw [sumVecMulVec_def, Fintype.sum_sum_type]
      simp only [u, Sum.elim_inl, Sum.elim_inr]
      rw [← sumVecMulVec_def, ← sumVecMulVec_def, hw_sum]
      simp [C]
    have hu_norm : ∀ x : S ⊕ (Fin N × S), u x ⬝ᵥ u x ≤ ‖M‖⁻¹ := by
      rintro (s | p)
      · simp only [u, Sum.elim_inl, u₀]
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq_inv,
          hb_norm s, mul_one]
      · simp only [u, Sum.elim_inr, w]
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq_N]
        calc (N : ℝ)⁻¹ * (g p.2 ⬝ᵥ g p.2)
            ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hg_norm p.2) (inv_nonneg.mpr hN_pos.le)
          _ = (N : ℝ)⁻¹ := mul_one _
          _ ≤ ‖M‖⁻¹ := inv_anti₀ hμ_pos hN_ge_M
    obtain ⟨T', hdisj', hcov', hloew, -⟩ :=
      marcusSpielmanSrivastava_isotropic_partition_real hq u (inv_nonneg.mpr hμ_pos.le)
        hu_iso hu_norm
    let inlEmb : S ↪ S ⊕ (Fin N × S) := ⟨Sum.inl, Sum.inl_injective⟩
    let T : Fin q → Finset S := fun i ↦ Finset.univ.filter (fun s ↦ Sum.inl s ∈ T' i)
    refine ⟨T, ?_, ?_, fun i ↦ ?_⟩
    · intro i j hij
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      rw [Finset.mem_filter] at hs₁ hs₂
      exact Finset.disjoint_left.mp (hdisj' i j hij) hs₁.2 hs₂.2
    · intro s
      obtain ⟨i, hi⟩ := hcov' (Sum.inl s)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi⟩⟩
    · have hmap_sub : (T i).map inlEmb ⊆ T' i := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hs).2
      have hpart_u₀ :
          finsetSumVecMulVec (T i) u₀ ≤
            ((1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹) ^ 2 : ℝ) • (1 : Matrix S S ℝ) := by
        have heq_map : finsetSumVecMulVec ((T i).map inlEmb) u = finsetSumVecMulVec (T i) u₀ := by
          rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, Finset.sum_map]
          rfl
        rw [← heq_map]
        exact (finsetSumVecMulVec_mono hmap_sub u).trans (hloew i)
      have hpart_b :
          finsetSumVecMulVec (T i) b = ‖M‖ • finsetSumVecMulVec (T i) u₀ := by
        ext a₁ a₂
        simp only [finsetSumVecMulVec_apply, Matrix.smul_apply, u₀, Pi.smul_apply, smul_eq_mul,
          star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcancel : ‖M‖ * ((Real.sqrt ‖M‖)⁻¹ * (Real.sqrt ‖M‖)⁻¹) = 1 := by
          rw [hsq_inv, mul_inv_cancel₀ hμ_pos.ne']
        calc b s a₁ * b s a₂
            = (‖M‖ * ((Real.sqrt ‖M‖)⁻¹ * (Real.sqrt ‖M‖)⁻¹)) * (b s a₁ * b s a₂) := by
              rw [hcancel, one_mul]
          _ = ‖M‖ * ((Real.sqrt ‖M‖)⁻¹ * b s a₁ * ((Real.sqrt ‖M‖)⁻¹ * b s a₂)) := by ring
      have hscalar :
          ‖M‖ * (1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹) ^ 2 =
            (Real.sqrt (‖M‖ / q) + 1) ^ 2 := by
        have hsqrt_M_ne : Real.sqrt ‖M‖ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
        have hprod_sqrt :
            Real.sqrt ‖M‖ * (1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹) =
              Real.sqrt (‖M‖ / q) + 1 := by
          rw [Real.sqrt_inv, Real.sqrt_div hμ_pos.le, mul_add, mul_one_div,
            mul_inv_cancel₀ hsqrt_M_ne]
        calc ‖M‖ * (1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹) ^ 2
            = (Real.sqrt ‖M‖) ^ 2 * (1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹) ^ 2 := by
              rw [Real.sq_sqrt hμ_pos.le]
          _ = (Real.sqrt ‖M‖ * (1 / Real.sqrt q + Real.sqrt ‖M‖⁻¹)) ^ 2 := (mul_pow _ _ 2).symm
          _ = (Real.sqrt (‖M‖ / q) + 1) ^ 2 := by rw [hprod_sqrt]
      have hloew_b :
          finsetSumVecMulVec (T i) b ≤
            ((Real.sqrt (‖M‖ / q) + 1) ^ 2 : ℝ) • (1 : Matrix S S ℝ) := by
        rw [hpart_b, ← hscalar, ← smul_smul, Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hpart_u₀).smul hμ_pos.le
      have hblock_norm : ‖M.zeroMaskedBlock (T i)‖ = ‖finsetSumVecMulVec (T i) b‖ := by
        rw [hBM]
        exact l2_opNorm_zeroMaskedBlock_transpose_mul_self B (T i)
      rw [hblock_norm]
      exact (posSemidef_finsetSumVecMulVec (T i) b).l2_opNorm_le_of_le_smul_one
        (sq_nonneg _) hloew_b
  · have : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _, fun s ↦ (IsEmpty.false s).elim,
      fun i ↦ ?_⟩
    rw [Subsingleton.elim (M.zeroMaskedBlock ∅) 0, norm_zero]
    exact sq_nonneg _

end MultiwayPartitionTheorem

end Matrix

end
