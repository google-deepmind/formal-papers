/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Pre-Stability Structures, Weighted Grid Norms, and Discrete Contraction

Matrix theory of pre-stability structures for discrete relaxation and collision--streaming systems:
(1) block slices, block-diagonal positivity, inversion, and decoupling;
(2) `Matrix.IsPrestable` and the Banda--Junk--Rheinländer / Zhao--Yong symmetrizer theorem;
(3) collision contraction, `singleMetricStretching`, over-relaxation isometry, and BGK dichotomy;
(4) block-rank equilibrium projectors `Matrix.equilProj`, CFL positivity, and parity congruence;
(5) weighted `L^2` grid norms `Matrix.weightedGridNorm`, streaming/reflection isometries, and
multi-step stability; (6) explicit non-vacuity and sharpness witnesses on `Fin 2 × Fin 2`.

## References

* Oliver Boolakee, Martin Geier, Laura De Lorenzis, *Lattice Boltzmann for linear
  elastodynamics: periodic problems and Dirichlet boundary conditions*, arXiv:2408.01081 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Matrix

noncomputable section Prestability

/-! ### 1. Block Slices, Block-Diagonal Positivity, Inversion, and Decoupling -/

section BlockDiagonalHelpers

variable {n q : Type*}

/-- The `j`-th `ℝⁿ` block slice of a product-indexed vector `v : EuclideanSpace ℝ (n × q)`. -/
def blockSlice (v : EuclideanSpace ℝ (n × q)) (j : q) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ v (i, j))

/-- Unfolded definition of `Matrix.blockSlice`. -/
theorem blockSlice_def (v : EuclideanSpace ℝ (n × q)) (j : q) :
    blockSlice v j = WithLp.toLp 2 (fun i ↦ v (i, j)) := rfl

@[simp, grind =]
theorem blockSlice_apply (v : EuclideanSpace ℝ (n × q)) (j : q) (i : n) :
    blockSlice v j i = v (i, j) := rfl

@[simp, grind =] theorem blockSlice_zero (j : q) :
    blockSlice (0 : EuclideanSpace ℝ (n × q)) j = 0 := by ext i; rfl

@[simp, grind =] theorem blockSlice_neg (v : EuclideanSpace ℝ (n × q)) (j : q) :
    blockSlice (-v) j = -blockSlice v j := by ext i; rfl

@[simp, grind =] theorem blockSlice_add (u v : EuclideanSpace ℝ (n × q)) (j : q) :
    blockSlice (u + v) j = blockSlice u j + blockSlice v j := by ext i; rfl

@[simp, grind =] theorem blockSlice_sub (u v : EuclideanSpace ℝ (n × q)) (j : q) :
    blockSlice (u - v) j = blockSlice u j - blockSlice v j := by ext i; rfl

@[simp, grind =] theorem blockSlice_smul (c : ℝ) (v : EuclideanSpace ℝ (n × q)) (j : q) :
    blockSlice (c • v) j = c • blockSlice v j := by ext i; rfl

/-- Extensionality of `EuclideanSpace ℝ (n × q)` via all `blockSlice` projections. -/
theorem blockSlice_inj {u v : EuclideanSpace ℝ (n × q)}
    (h : ∀ j, blockSlice u j = blockSlice v j) : u = v := by
  ext ⟨i, j⟩; exact congrArg (fun w : EuclideanSpace ℝ n ↦ w i) (h j)

/-- Assembly of block slices `f : q → EuclideanSpace ℝ n` into `EuclideanSpace ℝ (n × q)`. -/
def blockVec (f : q → EuclideanSpace ℝ n) : EuclideanSpace ℝ (n × q) :=
  WithLp.toLp 2 (fun ij ↦ f ij.2 ij.1)

/-- Unfolded definition of `Matrix.blockVec`. -/
theorem blockVec_def (f : q → EuclideanSpace ℝ n) :
    blockVec f = WithLp.toLp 2 (fun ij ↦ f ij.2 ij.1) := rfl

@[simp, grind =] theorem blockVec_apply (f : q → EuclideanSpace ℝ n) (i : n) (j : q) :
    blockVec f (i, j) = f j i := rfl

@[simp, grind =] theorem blockSlice_blockVec (f : q → EuclideanSpace ℝ n) (j : q) :
    blockSlice (blockVec f) j = f j := by ext i; rfl

@[simp, grind =] theorem blockVec_blockSlice (v : EuclideanSpace ℝ (n × q)) :
    blockVec (blockSlice v) = v := by ext ⟨i, j⟩; rfl

/-- Squared Euclidean norm decomposition across block slices. -/
theorem norm_sq_eq_sum_norm_sq_blockSlice [Fintype n] [Fintype q]
    (v : EuclideanSpace ℝ (n × q)) :
    ‖v‖ ^ 2 = ∑ j : q, ‖blockSlice v j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Decoupling of the Euclidean pairing of `blockDiagonal k` across block slices. -/
theorem inner_blockDiagonal_toEuclideanLin [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (k : q → Matrix n n ℝ) (u v : EuclideanSpace ℝ (n × q)) :
    ⟪u, (blockDiagonal k).toEuclideanLin v⟫_ℝ =
      ∑ j : q, ⟪blockSlice u j, (k j).toEuclideanLin (blockSlice v j)⟫_ℝ := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type_right, blockSlice_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, blockDiagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; exact Finset.sum_eq_zero fun i' _ ↦ by simp [Ne.symm hj']
  · simp

/-- Block-diagonal positive semidefiniteness from blockwise positive semidefiniteness. -/
theorem PosSemidef.blockDiagonal [Finite n] [Finite q] [DecidableEq q]
    {k : q → Matrix n n ℝ} (hk : ∀ j, (k j).PosSemidef) :
    (Matrix.blockDiagonal k).PosSemidef := by
  classical
  cases nonempty_fintype n
  cases nonempty_fintype q
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨(isHermitian_blockDiagonal_iff).2 fun j ↦
    (hk j).isHermitian, fun v ↦ ?_⟩
  rw [star_trivial]
  have hquad : v ⬝ᵥ Matrix.blockDiagonal k *ᵥ v =
      ⟪WithLp.toLp 2 v, (Matrix.blockDiagonal k).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
    simpa only [toEuclideanCLM_apply] using
      (inner_toEuclideanCLM (Matrix.blockDiagonal k) (WithLp.toLp 2 v) (WithLp.toLp 2 v)).symm
  rw [hquad, inner_blockDiagonal_toEuclideanLin]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← toEuclideanCLM_apply, inner_toEuclideanCLM]
  simpa only [star_trivial] using
    (hk j).dotProduct_mulVec_nonneg (blockSlice (WithLp.toLp 2 v) j).ofLp

/-- Extraction of blockwise positive semidefiniteness from `blockDiagonal k`. -/
theorem PosSemidef.of_blockDiagonal [DecidableEq q]
    {k : q → Matrix n n ℝ} (h : (Matrix.blockDiagonal k).PosSemidef) (j : q) :
    (k j).PosSemidef := by
  have hsub : (Matrix.blockDiagonal k).submatrix (fun i ↦ (i, j)) (fun i ↦ (i, j)) = k j := by
    ext i i'; exact blockDiagonal_apply_eq k i i' j
  simpa only [hsub] using h.submatrix (fun i ↦ (i, j))

/-- Block-diagonal matrices are positive semidefinite if and only if each block is. -/
theorem blockDiagonal_posSemidef_iff [Finite n] [Finite q] [DecidableEq q]
    {k : q → Matrix n n ℝ} : (Matrix.blockDiagonal k).PosSemidef ↔ ∀ j, (k j).PosSemidef :=
  ⟨fun h j ↦ PosSemidef.of_blockDiagonal h j, fun hk ↦ PosSemidef.blockDiagonal hk⟩

/-- Block-diagonal positive definiteness from blockwise positive definiteness. -/
theorem PosDef.blockDiagonal [Finite n] [Finite q] [DecidableEq q]
    {k : q → Matrix n n ℝ} (hk : ∀ j, (k j).PosDef) :
    (Matrix.blockDiagonal k).PosDef := by
  classical
  cases nonempty_fintype n
  cases nonempty_fintype q
  refine PosDef.of_dotProduct_mulVec_pos ((isHermitian_blockDiagonal_iff).2 fun j ↦
    (hk j).isHermitian) fun v hv ↦ ?_
  rw [star_trivial]
  have hquad : v ⬝ᵥ Matrix.blockDiagonal k *ᵥ v =
      ⟪WithLp.toLp 2 v, (Matrix.blockDiagonal k).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
    simpa only [toEuclideanCLM_apply] using
      (inner_toEuclideanCLM (Matrix.blockDiagonal k) (WithLp.toLp 2 v) (WithLp.toLp 2 v)).symm
  rw [hquad, inner_blockDiagonal_toEuclideanLin]
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hv
  have hv₀ : (blockSlice (WithLp.toLp 2 v) j₀).ofLp ≠ 0 := fun h0 ↦ hij (congrFun h0 i₀)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rw [← toEuclideanCLM_apply, inner_toEuclideanCLM]
    simpa only [star_trivial] using
      (hk j).posSemidef.dotProduct_mulVec_nonneg (blockSlice (WithLp.toLp 2 v) j).ofLp
  · rw [← toEuclideanCLM_apply, inner_toEuclideanCLM]
    simpa only [star_trivial] using (hk j₀).dotProduct_mulVec_pos hv₀

/-- Extraction of blockwise positive definiteness from `blockDiagonal k`. -/
theorem PosDef.of_blockDiagonal [DecidableEq q]
    {k : q → Matrix n n ℝ} (h : (Matrix.blockDiagonal k).PosDef) (j : q) : (k j).PosDef := by
  have he : Function.Injective (fun i : n ↦ (i, j)) := fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
  have hsub : (Matrix.blockDiagonal k).submatrix (fun i ↦ (i, j)) (fun i ↦ (i, j)) = k j := by
    ext i i'; exact blockDiagonal_apply_eq k i i' j
  simpa only [hsub] using h.submatrix he

/-- Block-diagonal real matrices are positive definite if and only if each diagonal block is. -/
theorem blockDiagonal_posDef_iff [Finite n] [Finite q] [DecidableEq q]
    {k : q → Matrix n n ℝ} : (Matrix.blockDiagonal k).PosDef ↔ ∀ j, (k j).PosDef :=
  ⟨fun h j ↦ PosDef.of_blockDiagonal h j, fun hk ↦ PosDef.blockDiagonal hk⟩

/-- Blockwise inversion of a uniform block-diagonal matrix over a commutative ring when every block
is invertible. -/
theorem inv_blockDiagonal_of_isUnit {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] {k : q → Matrix n n R} (hk : ∀ j, IsUnit (k j)) :
    (Matrix.blockDiagonal k)⁻¹ = Matrix.blockDiagonal (fun j ↦ (k j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiagonal_mul]
  have hone : (fun j ↦ k j * (k j)⁻¹) = 1 := funext fun j ↦
    Matrix.mul_nonsing_inv (k j) ((Matrix.isUnit_iff_isUnit_det (k j)).mp (hk j))
  rw [hone, blockDiagonal_one]

/-- Blockwise inversion of a uniform block-diagonal matrix whose blocks are positive definite. -/
theorem inv_blockDiagonal_of_posDef [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    {k : q → Matrix n n ℝ} (hk : ∀ j, (k j).PosDef) :
    (Matrix.blockDiagonal k)⁻¹ = Matrix.blockDiagonal (fun j ↦ (k j)⁻¹) :=
  inv_blockDiagonal_of_isUnit fun j ↦ (hk j).isUnit

/-- Blockwise decoupling of `weightedNorm (blockDiagonal k) v ^ 2` for positive-semidefinite blocks.
-/
theorem weightedNorm_blockDiagonal_sq [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    {k : q → Matrix n n ℝ} (hk : ∀ j, (k j).PosSemidef) (v : EuclideanSpace ℝ (n × q)) :
    weightedNorm (Matrix.blockDiagonal k) v ^ 2 =
      ∑ j : q, weightedNorm (k j) (blockSlice v j) ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef (PosSemidef.blockDiagonal hk),
    inner_blockDiagonal_toEuclideanLin]
  exact Finset.sum_congr rfl fun j _ ↦ (weightedNorm_sq_of_posSemidef (hk j) _).symm

end BlockDiagonalHelpers

/-! ### 2. Pre-Stability Structures and the Symmetrizer Theorem -/

section PrestabilityStructure

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- A square real matrix `J : Matrix (n × q) (n × q) ℝ` admits a **pre-stability structure** if
there exist an invertible matrix `P`, a real diagonal tuple `lam : n × q → ℝ`, and positive-definite
blocks `p : q → Matrix n n ℝ` such that `P * J = -(diagonal lam * P)` and
`Pᵀ * P = blockDiagonal p`. -/
def IsPrestable (J : Matrix (n × q) (n × q) ℝ) : Prop :=
  ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ) (p : q → Matrix n n ℝ),
    IsUnit P ∧ P * J = -(diagonal lam * P) ∧
      Pᵀ * P = blockDiagonal p ∧ ∀ j, (p j).PosDef

/-- Unfolded definition of `Matrix.IsPrestable`. -/
theorem isPrestable_def (J : Matrix (n × q) (n × q) ℝ) :
    J.IsPrestable ↔
      ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ) (p : q → Matrix n n ℝ),
        IsUnit P ∧ P * J = -(diagonal lam * P) ∧
          Pᵀ * P = blockDiagonal p ∧ ∀ j, (p j).PosDef := Iff.rfl

@[grind =]
theorem isPrestable_iff (J : Matrix (n × q) (n × q) ℝ) :
    J.IsPrestable ↔
      ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ) (p : q → Matrix n n ℝ),
        IsUnit P ∧ P * J = -(diagonal lam * P) ∧
          Pᵀ * P = blockDiagonal p ∧ ∀ j, (p j).PosDef := Iff.rfl

/-- Symmetry of `K * J` is equivalent to the symmetrizer equation `K * J = Jᵀ * K` whenever `K`
is symmetric. -/
theorem isSymm_mul_iff_mul_eq_transpose_mul {ι R : Type*} [Fintype ι] [CommRing R]
    {K J : Matrix ι ι R} (hK : K.IsSymm) :
    (K * J).IsSymm ↔ K * J = Jᵀ * K := by
  rw [IsSymm, transpose_mul, hK.eq, eq_comm]

/-- For an invertible matrix `P` satisfying `P * J = -(diagonal lam * P)`, the real spectrum of `J`
equals `Set.range (fun i ↦ -lam i)`. -/
theorem spectrum_eq_range_neg_of_mul_eq_neg_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P J : Matrix ι ι ℝ} {lam : ι → ℝ} (hP : IsUnit P) (hPJ : P * J = -(diagonal lam * P)) :
    spectrum ℝ J = Set.range (fun i ↦ -lam i) := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hconj : P * J * P⁻¹ = diagonal (fun i ↦ -lam i) := by
    rw [hPJ, neg_mul, Matrix.mul_assoc, mul_nonsing_inv P hPdet, Matrix.mul_one, ← diagonal_neg]
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_range]
  have hsim : IsUnit (μ • (1 : Matrix ι ι ℝ) - J) ↔
      IsUnit (diagonal (fun i ↦ μ - (-lam i))) := by
    have hEq : P * (μ • (1 : Matrix ι ι ℝ) - J) * P⁻¹ = diagonal (fun i ↦ μ - (-lam i)) := by
      calc P * (μ • (1 : Matrix ι ι ℝ) - J) * P⁻¹
          = μ • (P * 1 * P⁻¹) - P * J * P⁻¹ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = μ • (1 : Matrix ι ι ℝ) - diagonal (fun i ↦ -lam i) := by
              rw [Matrix.mul_one, mul_nonsing_inv P hPdet, hconj]
        _ = diagonal (fun i ↦ μ - (-lam i)) := by
              ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hEq]
    constructor
    · intro h; exact (hP.mul h).mul (isUnit_nonsing_inv_iff.mpr hP)
    · intro h
      have hmid : IsUnit (P⁻¹ * (P * (μ • (1 : Matrix ι ι ℝ) - J) * P⁻¹) * P) :=
        ((isUnit_nonsing_inv_iff.mpr hP).mul h).mul hP
      simpa only [Matrix.mul_assoc, nonsing_inv_mul P hPdet, Matrix.mul_one,
        ← Matrix.mul_assoc P⁻¹ P _, Matrix.one_mul] using hmid
  rw [hsim, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, not_not,
    Finset.prod_eq_zero_iff]
  simp [add_eq_zero_iff_eq_neg, eq_comm]

/-- **Symmetrizer theorem (Banda–Junk–Rheinländer / Zhao–Yong)**: if `K = blockDiagonal k` with
every `k j` positive definite satisfies `K * J = Jᵀ * K`, then there exist an invertible `P` and
`lam : n × q → ℝ` such that `P * J = -(diagonal lam * P)`, `Pᵀ * P = K`, and
`∀ i, -lam i ∈ spectrum ℝ J`. -/
theorem exists_prestability_of_symmetrizer {k : q → Matrix n n ℝ}
    (hk : ∀ j, (k j).PosDef) {J : Matrix (n × q) (n × q) ℝ}
    (hsym : blockDiagonal k * J = Jᵀ * blockDiagonal k) :
    ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ),
      IsUnit P ∧ P * J = -(diagonal lam * P) ∧ Pᵀ * P = blockDiagonal k ∧
        ∀ i, -lam i ∈ spectrum ℝ J := by
  let K : Matrix (n × q) (n × q) ℝ := blockDiagonal k
  have hK_pd : K.PosDef := PosDef.blockDiagonal hk
  let R : Matrix (n × q) (n × q) ℝ := CFC.sqrt K
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hR_sym : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.eq]
  have hR_sq : R * R = K := CFC.sqrt_mul_sqrt_self K hK_pd.posSemidef.nonneg
  have hR_det_ne : R.det ≠ 0 := fun h0 ↦ by
    have hKdet := hK_pd.det_pos
    rw [← hR_sq, det_mul, h0, mul_zero] at hKdet
    exact lt_irrefl 0 hKdet
  have hR_det_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det_ne
  have hR_unit : IsUnit R := (isUnit_iff_isUnit_det R).mpr hR_det_unit
  have hR_inv_sym : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR_sym]
  let S : Matrix (n × q) (n × q) ℝ := R * J * R⁻¹
  have hS_sym : S.IsSymm := by
    have hcongr : R * Sᵀ * R = R * S * R := by
      calc R * Sᵀ * R
          = R * ((R⁻¹)ᵀ * Jᵀ * Rᵀ) * R := by simp [S, transpose_mul, Matrix.mul_assoc]
        _ = (R * R⁻¹) * Jᵀ * (R * R) := by rw [hR_inv_sym, hR_sym]; simp only [Matrix.mul_assoc]
        _ = Jᵀ * K := by rw [mul_nonsing_inv R hR_det_unit, Matrix.one_mul, hR_sq]
        _ = K * J := hsym.symm
        _ = (R * R) * J * (R⁻¹ * R) := by rw [nonsing_inv_mul R hR_det_unit, Matrix.mul_one, hR_sq]
        _ = R * S * R := by simp only [S, Matrix.mul_assoc]
    calc Sᵀ = (R⁻¹ * R) * Sᵀ * (R * R⁻¹) := by
            rw [nonsing_inv_mul R hR_det_unit, mul_nonsing_inv R hR_det_unit,
              Matrix.one_mul, Matrix.mul_one]
      _ = R⁻¹ * (R * Sᵀ * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (R * S * R) * R⁻¹ := by rw [hcongr]
      _ = (R⁻¹ * R) * S * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S := by
            rw [nonsing_inv_mul R hR_det_unit, mul_nonsing_inv R hR_det_unit,
              Matrix.one_mul, Matrix.mul_one]
  have hS_herm : S.IsHermitian := isHermitian_iff_isSymm.mpr hS_sym
  let U : Matrix (n × q) (n × q) ℝ := (hS_herm.eigenvectorUnitary : Matrix _ _ ℝ)
  have hUt : Uᵀ = (star hS_herm.eigenvectorUnitary : Matrix _ _ ℝ) := by
    simp [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUUt : U * Uᵀ = 1 := by rw [hUt]; exact Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by rw [hUt]; exact Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
  have hUt_unit : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUtU, hUUt⟩, rfl⟩
  have hspec : S = U * diagonal hS_herm.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hS_herm.spectral_theorem
  have hUtS : Uᵀ * S = diagonal hS_herm.eigenvalues * Uᵀ := by
    calc Uᵀ * S = Uᵀ * (U * diagonal hS_herm.eigenvalues * Uᵀ) := congrArg (Uᵀ * ·) hspec
      _ = (Uᵀ * U) * diagonal hS_herm.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal hS_herm.eigenvalues * Uᵀ := by rw [hUtU, Matrix.one_mul]
  let P : Matrix (n × q) (n × q) ℝ := Uᵀ * R
  let lam : n × q → ℝ := fun i ↦ -hS_herm.eigenvalues i
  have hP_unit : IsUnit P := hUt_unit.mul hR_unit
  have hPJ : P * J = -(diagonal lam * P) := by
    calc P * J = Uᵀ * (R * J * (R⁻¹ * R)) := by
            rw [nonsing_inv_mul R hR_det_unit, Matrix.mul_one]; simp only [P, Matrix.mul_assoc]
      _ = (Uᵀ * S) * R := by simp only [S, Matrix.mul_assoc]
      _ = diagonal hS_herm.eigenvalues * P := by rw [hUtS, Matrix.mul_assoc]
      _ = -(diagonal lam * P) := by
            rw [← neg_mul, ← diagonal_neg]
            congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hPtP : Pᵀ * P = K := by
    calc Pᵀ * P = Rᵀ * (U * Uᵀ) * R := by
            simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = K := by rw [hUUt, Matrix.mul_one, hR_sym, hR_sq]
  refine ⟨P, lam, hP_unit, hPJ, hPtP, fun i ↦ ?_⟩
  rw [spectrum_eq_range_neg_of_mul_eq_neg_diagonal_mul hP_unit hPJ]
  exact Set.mem_range_self i

/-- A block-diagonal positive-definite symmetrizer certifies `Matrix.IsPrestable`. -/
theorem isPrestable_of_symmetrizer {k : q → Matrix n n ℝ} (hk : ∀ j, (k j).PosDef)
    {J : Matrix (n × q) (n × q) ℝ} (hsym : blockDiagonal k * J = Jᵀ * blockDiagonal k) :
    J.IsPrestable := by
  obtain ⟨P, lam, hP, hPJ, hPtP, _⟩ := exists_prestability_of_symmetrizer hk hsym
  exact ⟨P, lam, k, hP, hPJ, hPtP, hk⟩

/-- Complete characterization of pre-stability structures via block-diagonal positive-definite
symmetrizers. -/
theorem isPrestable_iff_exists_symmetrizer {J : Matrix (n × q) (n × q) ℝ} :
    J.IsPrestable ↔
      ∃ k : q → Matrix n n ℝ, (∀ j, (k j).PosDef) ∧
        blockDiagonal k * J = Jᵀ * blockDiagonal k := by
  constructor
  · rintro ⟨P, lam, p, _, hPJ, hPtP, hp⟩
    refine ⟨p, hp, ?_⟩
    have hK_sym : (blockDiagonal p).IsSymm := (PosDef.blockDiagonal hp).isHermitian.isSymm
    rw [← isSymm_mul_iff_mul_eq_transpose_mul hK_sym, ← hPtP, Matrix.mul_assoc, hPJ, IsSymm,
      transpose_mul, transpose_neg, transpose_mul, diagonal_transpose, transpose_transpose,
      neg_mul, mul_neg, Matrix.mul_assoc]
  · rintro ⟨k, hk, hsym⟩
    exact isPrestable_of_symmetrizer hk hsym

end PrestabilityStructure

/-! ### 3. Collision Contraction, Stretching Factor, and Idempotent BGK -/

section CollisionStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Similarity factor relation `P * (1 + J) = diagonal (fun i ↦ 1 - lam i) * P`. -/
theorem mul_one_add_eq_diagonal_mul {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) :
    P * (1 + J) = diagonal (fun i ↦ 1 - lam i) * P := by
  have hdiag : (1 : Matrix ι ι ℝ) - diagonal lam = diagonal (fun i ↦ 1 - lam i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc P * (1 + J) = P + P * J := by rw [Matrix.mul_add, Matrix.mul_one]
    _ = (1 : Matrix ι ι ℝ) * P - diagonal lam * P := by rw [hPJ, Matrix.one_mul, sub_eq_add_neg]
    _ = ((1 : Matrix ι ι ℝ) - diagonal lam) * P := by rw [Matrix.sub_mul]
    _ = diagonal (fun i ↦ 1 - lam i) * P := by rw [hdiag]

/-- Exact modal squared-norm identity after collision:
`‖P ((1 + J) v)‖² = ∑ i, (1 - lam i)² * (P v i)²`. -/
theorem norm_toEuclideanLin_one_add_sq_eq {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (v : EuclideanSpace ℝ ι) :
    ‖P.toEuclideanLin ((1 + J).toEuclideanLin v)‖ ^ 2 =
      ∑ i : ι, (1 - lam i) ^ 2 * (P.toEuclideanLin v i) ^ 2 := by
  have hvec : P.toEuclideanLin ((1 + J).toEuclideanLin v) =
      (diagonal (fun i ↦ 1 - lam i)).toEuclideanLin (P.toEuclideanLin v) := by
    rw [← mul_toEuclideanLin_apply, mul_one_add_eq_diagonal_mul hPJ, mul_toEuclideanLin_apply]
  rw [hvec, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (diagonal (fun k ↦ 1 - lam k)).toEuclideanLin (P.toEuclideanLin v) i =
      (1 - lam i) * P.toEuclideanLin v i := by
    simpa [toEuclideanLin, toLpLin_apply] using
      mulVec_diagonal (fun k ↦ 1 - lam k) (P.toEuclideanLin v).ofLp i
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Exact single-metric stretching factor of `1 + J` in the metric factor `P`. -/
theorem singleMetricStretching_one_add_eq_norm {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hP : IsUnit P) (hPJ : P * J = -(diagonal lam * P)) :
    singleMetricStretching P (1 + J) = ‖fun i ↦ 1 - lam i‖ := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  rw [singleMetricStretching_def, mul_one_add_eq_diagonal_mul hPJ, Matrix.mul_assoc,
    mul_nonsing_inv P hPdet, Matrix.mul_one, Matrix.l2_opNorm_diagonal]

/-- Characterization of non-expansiveness `singleMetricStretching P (1 + J) ≤ 1` in terms of
`lam i ∈ [0, 2]`. -/
theorem singleMetricStretching_one_add_le_one_iff {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hP : IsUnit P) (hPJ : P * J = -(diagonal lam * P)) :
    singleMetricStretching P (1 + J) ≤ 1 ↔ ∀ i, lam i ∈ Set.Icc 0 2 := by
  rw [singleMetricStretching_one_add_eq_norm hP hPJ, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Modal collision contraction `‖P ((1 + J) v)‖ ≤ ‖P v‖` when `lam i ∈ [0, 2]` for all `i`. -/
theorem norm_toEuclideanLin_one_add_le {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hlam : ∀ i, lam i ∈ Set.Icc 0 2)
    (v : EuclideanSpace ℝ ι) :
    ‖P.toEuclideanLin ((1 + J).toEuclideanLin v)‖ ≤ ‖P.toEuclideanLin v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toEuclideanLin_one_add_sq_eq hPJ, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (1 - lam i) ^ 2 ≤ 1 := by have hi := hlam i; nlinarith [hi.1, hi.2]
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- Exact modal collision isometry `‖P ((1 + J) v)‖ = ‖P v‖` when `lam i = 0 ∨ lam i = 2` for
all `i`. -/
theorem norm_toEuclideanLin_one_add_eq_of_mem_pair {P J : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (v : EuclideanSpace ℝ ι) :
    ‖P.toEuclideanLin ((1 + J).toEuclideanLin v)‖ = ‖P.toEuclideanLin v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toEuclideanLin_one_add_sq_eq hPJ, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (1 - lam i) ^ 2 = 1 := by
    rcases hlam i with h0 | h2
    · rw [h0]; norm_num
    · rw [h2]; norm_num
  rw [hsq, one_mul, Real.norm_eq_abs, sq_abs]

/-- Quadratic identity `J * (J + ω • 1) = 0` for BGK operators `J = ω • (G - 1)` with idempotent
`G`. -/
theorem mul_add_smul_eq_zero_of_mul_self {G : Matrix ι ι ℝ} (hG : G * G = G) (ω : ℝ) :
    (ω • (G - 1)) * (ω • (G - 1) + ω • 1) = 0 := by
  have hsum : ω • (G - 1) + ω • (1 : Matrix ι ι ℝ) = ω • G := by
    rw [← smul_add, sub_add_cancel]
  rw [hsum, smul_mul_assoc, mul_smul_comm, sub_mul, Matrix.one_mul, hG, sub_self, smul_zero,
    smul_zero]

/-- For an idempotent BGK collision operator `ω • (G - 1)`, every pre-stability eigenvalue `lam i`
satisfies `lam i = 0 ∨ lam i = ω`. -/
theorem zero_or_eq_of_mul_eq_neg_diagonal_mul_of_mul_self {P G : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hP : IsUnit P) (hG : G * G = G) (ω : ℝ)
    (hPJ : P * (ω • (G - 1)) = -(diagonal lam * P)) (i : ι) :
    lam i = 0 ∨ lam i = ω := by
  let J := ω • (G - 1)
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have h0 : P * (J * (J + ω • 1)) * P⁻¹ = 0 := by
    rw [mul_add_smul_eq_zero_of_mul_self hG ω, Matrix.mul_zero, Matrix.zero_mul]
  have hJ2 : P * J = diagonal (fun k ↦ -lam k) * P := by
    rw [hPJ, ← neg_mul, ← diagonal_neg]
  have hadd : P * (J + ω • 1) = (diagonal (fun k ↦ -lam k) + ω • 1) * P := by
    rw [Matrix.mul_add, hJ2, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have hpow : P * (J * (J + ω • 1)) * P⁻¹ =
      diagonal (fun k ↦ (-lam k) * (-lam k + ω)) := by
    calc P * (J * (J + ω • 1)) * P⁻¹
        = (P * J) * (J + ω • 1) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun k ↦ -lam k) * (P * (J + ω • 1)) * P⁻¹ := by
            simp only [hJ2, Matrix.mul_assoc]
      _ = diagonal (fun k ↦ -lam k) * (diagonal (fun k ↦ -lam k) + ω • 1) *
            (P * P⁻¹) := by rw [hadd]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun k ↦ (-lam k) * (-lam k + ω)) := by
            rw [mul_nonsing_inv P hPdet, Matrix.mul_one]
            ext j k; by_cases hjk : j = k <;> simp [hjk]
  rw [hpow] at h0
  have hii := congrFun (congrFun h0 i) i
  simp only [diagonal_apply_eq, Matrix.zero_apply, mul_eq_zero] at hii
  rcases hii with hneg | hadd0
  · exact Or.inl (neg_eq_zero.mp hneg)
  · exact Or.inr (by linarith)

end CollisionStability

section BlockCollision

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- Weighted-norm collision contraction on `EuclideanSpace ℝ (n × q)`. -/
theorem weightedNorm_one_add_le_of_prestability {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {p : q → Matrix n n ℝ} (hPJ : P * J = -(diagonal lam * P))
    (hP : Pᵀ * P = blockDiagonal p) (hlam : ∀ i, lam i ∈ Set.Icc 0 2)
    (v : EuclideanSpace ℝ (n × q)) :
    weightedNorm (blockDiagonal p) ((1 + J).toEuclideanLin v) ≤
      weightedNorm (blockDiagonal p) v := by
  rw [weightedNorm_eq_norm_toEuclideanLin hP, weightedNorm_eq_norm_toEuclideanLin hP]
  exact norm_toEuclideanLin_one_add_le hPJ hlam v

/-- Weighted-norm exact collision isometry when `lam i ∈ {0, 2}`. -/
theorem weightedNorm_one_add_eq_of_mem_pair {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {p : q → Matrix n n ℝ} (hPJ : P * J = -(diagonal lam * P))
    (hP : Pᵀ * P = blockDiagonal p) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (v : EuclideanSpace ℝ (n × q)) :
    weightedNorm (blockDiagonal p) ((1 + J).toEuclideanLin v) =
      weightedNorm (blockDiagonal p) v := by
  rw [weightedNorm_eq_norm_toEuclideanLin hP, weightedNorm_eq_norm_toEuclideanLin hP]
  exact norm_toEuclideanLin_one_add_eq_of_mem_pair hPJ hlam v

/-- Pre-stability realization for an idempotent BGK collision matrix `ω • (G - 1)` when `K` is a
block-diagonal positive-definite symmetrizer of `G`. -/
theorem exists_prestability_of_symmetrizer_idempotent {k : q → Matrix n n ℝ}
    (hk : ∀ j, (k j).PosDef) {G : Matrix (n × q) (n × q) ℝ} (hG : G * G = G)
    (hsym : blockDiagonal k * G = Gᵀ * blockDiagonal k) (ω : ℝ) :
    ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ),
      IsUnit P ∧ P * (ω • (G - 1)) = -(diagonal lam * P) ∧
        Pᵀ * P = blockDiagonal k ∧ ∀ i, lam i = 0 ∨ lam i = ω := by
  have hsymJ : blockDiagonal k * (ω • (G - 1)) = (ω • (G - 1))ᵀ * blockDiagonal k := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hsym, transpose_smul, transpose_sub,
      transpose_one, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  obtain ⟨P, lam, hP, hPJ, hPtP, _⟩ := exists_prestability_of_symmetrizer hk hsymJ
  exact ⟨P, lam, hP, hPJ, hPtP, fun i ↦
    zero_or_eq_of_mul_eq_neg_diagonal_mul_of_mul_self hP hG ω hPJ i⟩

end BlockCollision

/-! ### 4. Equilibrium Projectors, Sub-Characteristic CFL Criteria, and Parity Congruence -/

section EquilibriumAndCFL

/-- The block-rank equilibrium projector `equilProj g`, whose `(j, j')`-block equals `g j` for
every `j, j' : q`. -/
def equilProj {n q : Type*} (g : q → Matrix n n ℝ) : Matrix (n × q) (n × q) ℝ :=
  Matrix.of fun ij kl ↦ g ij.2 ij.1 kl.1

/-- Unfolded definition of `Matrix.equilProj`. -/
theorem equilProj_def {n q : Type*} (g : q → Matrix n n ℝ) :
    equilProj g = Matrix.of fun ij kl ↦ g ij.2 ij.1 kl.1 := rfl

@[simp, grind =]
theorem equilProj_apply {n q : Type*} (g : q → Matrix n n ℝ) (i i' : n) (j j' : q) :
    equilProj g (i, j) (i', j') = g j i i' := rfl

/-- When `∑ j, g j = 1` (zeroth-order moment consistency), `equilProj g` is idempotent. -/
theorem equilProj_mul_equilProj_of_sum_eq_one {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] {g : q → Matrix n n ℝ} (hsum : ∑ j : q, g j = 1) :
    equilProj g * equilProj g = equilProj g := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, equilProj_apply]
  calc ∑ j'' : q, ∑ i'' : n, g j i i'' * g j'' i'' i'
      = ∑ i'' : n, g j i i'' * (∑ j'' : q, g j'') i'' i' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i'' _ ↦ ?_
          rw [← Finset.mul_sum, Matrix.sum_apply]
    _ = ∑ i'' : n, g j i i'' * (1 : Matrix n n ℝ) i'' i' := by rw [hsum]
    _ = g j i i' := by simp [Matrix.one_apply]

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- Multiplying `equilProj g` on the left by `blockDiagonal (fun j ↦ (g j)⁻¹)` yields the
all-identity-blocks matrix whenever every `g j` is invertible. -/
theorem blockDiagonal_inv_mul_equilProj {g : q → Matrix n n ℝ} (hg : ∀ j, IsUnit (g j)) :
    blockDiagonal (fun j ↦ (g j)⁻¹) * equilProj g =
      Matrix.of fun ij kl ↦ (1 : Matrix n n ℝ) ij.1 kl.1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, blockDiagonal_apply, equilProj_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    have hmul : (g j)⁻¹ * g j = 1 :=
      Matrix.nonsing_inv_mul (g j) ((Matrix.isUnit_iff_isUnit_det (g j)).mp (hg j))
    simpa only [Matrix.mul_apply] using congrFun (congrFun hmul i) i'
  · intro j'' _ hj''
    exact Finset.sum_eq_zero fun i'' _ ↦ by simp [Ne.symm hj'']
  · simp

/-- Symmetry of `blockDiagonal (fun j ↦ (g j)⁻¹) * equilProj g`. -/
theorem isSymm_blockDiagonal_inv_mul_equilProj {g : q → Matrix n n ℝ} (hg : ∀ j, IsUnit (g j)) :
    (blockDiagonal (fun j ↦ (g j)⁻¹) * equilProj g).IsSymm := by
  rw [blockDiagonal_inv_mul_equilProj hg, IsSymm]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.one_apply, eq_comm]

/-- Symmetrizer identity for `equilProj g` when every `g j` is positive definite. -/
theorem blockDiagonal_inv_mul_equilProj_eq_transpose_mul {g : q → Matrix n n ℝ}
    (hg : ∀ j, (g j).PosDef) :
    blockDiagonal (fun j ↦ (g j)⁻¹) * equilProj g =
      (equilProj g)ᵀ * blockDiagonal (fun j ↦ (g j)⁻¹) := by
  have hK : (blockDiagonal (fun j ↦ (g j)⁻¹)).IsSymm :=
    (PosDef.blockDiagonal fun j ↦ (hg j).inv).isHermitian.isSymm
  exact (isSymm_mul_iff_mul_eq_transpose_mul hK).mp
    (isSymm_blockDiagonal_inv_mul_equilProj fun j ↦ (hg j).isUnit)

/-- Full pre-stability realization for an equilibrium-projector BGK collision operator
`ω • (equilProj g - 1)` when `∑ j, g j = 1` and every `g j` is positive definite. -/
theorem exists_prestability_equilProj {g : q → Matrix n n ℝ} (hsum : ∑ j : q, g j = 1)
    (hg : ∀ j, (g j).PosDef) (ω : ℝ) :
    ∃ (P : Matrix (n × q) (n × q) ℝ) (lam : n × q → ℝ),
      IsUnit P ∧ P * (ω • (equilProj g - 1)) = -(diagonal lam * P) ∧
        Pᵀ * P = blockDiagonal (fun j ↦ (g j)⁻¹) ∧ ∀ i, lam i = 0 ∨ lam i = ω :=
  exists_prestability_of_symmetrizer_idempotent (fun j ↦ (hg j).inv)
    (equilProj_mul_equilProj_of_sum_eq_one hsum)
    (blockDiagonal_inv_mul_equilProj_eq_transpose_mul hg) ω

/-- Spectral characterization of `PosDef (a • 1 + B)` for a real symmetric (`IsHermitian`) matrix
`B`. -/
theorem IsHermitian.posDef_smul_one_add_iff_eigenvalues {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (a : ℝ) :
    (a • (1 : Matrix n n ℝ) + B).PosDef ↔ ∀ i, -a < hB.eigenvalues i := by
  let U : Matrix n n ℝ := (hB.eigenvectorUnitary : Matrix n n ℝ)
  have hUt : Uᵀ = (star hB.eigenvectorUnitary : Matrix n n ℝ) := by
    simp [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUUt : U * Uᵀ = 1 := by rw [hUt]; exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by rw [hUt]; exact Unitary.coe_star_mul_self hB.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal (fun i ↦ a + hB.eigenvalues i)
  have hdiag : a • (1 : Matrix n n ℝ) + B = U * D * Uᵀ := by
    have hd : D = a • (1 : Matrix n n ℝ) + diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    have hspec : B = U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Uᵀ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hB.spectral_theorem
    calc a • (1 : Matrix n n ℝ) + B
        = a • (U * Uᵀ) + B := by rw [hUUt]
      _ = a • (U * Uᵀ) + U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Uᵀ :=
            congrArg (a • (U * Uᵀ) + ·) hspec
      _ = U * (a • (1 : Matrix n n ℝ) + diagonal (RCLike.ofReal ∘ hB.eigenvalues)) * Uᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = U * D * Uᵀ := by rw [hd]
  have hsym : (a • (1 : Matrix n n ℝ) + B).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_smul, transpose_one,
      hB.isSymm.eq]
  have hquad : ∀ x : n → ℝ,
      x ⬝ᵥ (a • (1 : Matrix n n ℝ) + B) *ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ D *ᵥ (Uᵀ *ᵥ x) := fun x ↦ by
    rw [hdiag, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_mulVec]
  constructor
  · intro hpd i
    let x : n → ℝ := U *ᵥ Pi.single i 1
    have hUtx : Uᵀ *ᵥ x = Pi.single i 1 := by
      simp only [x, mulVec_mulVec, hUtU, one_mulVec]
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have h1 : (Pi.single i (1 : ℝ) : n → ℝ) i = 0 := by
        have := congrFun hUtx i
        rw [hx0, mulVec_zero, Pi.zero_apply] at this
        exact this.symm
      simp at h1
    have hpos := hpd.dotProduct_mulVec_pos hx_ne
    rw [star_trivial, hquad x, hUtx] at hpos
    have hval : (Pi.single i (1 : ℝ) ⬝ᵥ D *ᵥ Pi.single i 1) = a + hB.eigenvalues i := by
      simp [D, dotProduct, mulVec_diagonal, Pi.single_apply]
    linarith
  · intro heig
    refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
    rw [star_trivial, hquad x]
    let y : n → ℝ := Uᵀ *ᵥ x
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
      calc x = (U * Uᵀ) *ᵥ x := by rw [hUUt, one_mulVec]
        _ = U *ᵥ y := (mulVec_mulVec x U Uᵀ).symm
        _ = 0 := by rw [hy0, mulVec_zero]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    have hsum : y ⬝ᵥ D *ᵥ y = ∑ i : n, (a + hB.eigenvalues i) * (y i) ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, D]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (by linarith [heig i]) (sq_nonneg _)
    · exact mul_pos (by linarith [heig i₀]) (sq_pos_iff.mpr hi₀)

/-- **Sub-characteristic / CFL positivity criterion**: if `B` is real symmetric (`B.IsHermitian`)
and `‖B‖ < a` in the Euclidean operator norm, then `a • 1 + B` is positive definite. -/
theorem IsHermitian.posDef_smul_one_add_of_l2_opNorm_lt {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {a : ℝ} (hlt : ‖B‖ < a) :
    (a • (1 : Matrix n n ℝ) + B).PosDef := by
  have hsym : (a • (1 : Matrix n n ℝ) + B).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_smul, transpose_one, hB.isSymm.eq]
  refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))
  have hbound : |⟪v, B.toEuclideanLin v⟫_ℝ| ≤ ‖B‖ * ‖v‖ ^ 2 := by
    calc |⟪v, B.toEuclideanLin v⟫_ℝ| ≤ ‖v‖ * ‖B.toEuclideanLin v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖B‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v) (norm_nonneg v)
      _ = ‖B‖ * ‖v‖ ^ 2 := by ring
  have hdot : star x ⬝ᵥ (a • (1 : Matrix n n ℝ) + B) *ᵥ x =
      a * ‖v‖ ^ 2 + ⟪v, B.toEuclideanLin v⟫_ℝ := by
    rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hinnerB : x ⬝ᵥ (B *ᵥ x) = ⟪v, B.toEuclideanLin v⟫_ℝ := by
      simpa only [toEuclideanCLM_apply] using (inner_toEuclideanCLM B v v).symm
    have hdot_v : x ⬝ᵥ x = ∑ i : n, ⟪v i, v i⟫_ℝ := by simp [dotProduct, v, sq]
    rw [hdot_v, hinnerB]
  rw [hdot]
  have hneg : -(‖B‖ * ‖v‖ ^ 2) ≤ ⟪v, B.toEuclideanLin v⟫_ℝ := (abs_le.mp hbound).1
  have hpos : 0 < (a - ‖B‖) * ‖v‖ ^ 2 := mul_pos (sub_pos.mpr hlt) hv_sq
  linarith

/-- Symmetric negative-perturbation variant of the sub-characteristic positivity criterion: if
`B.IsHermitian` and `‖B‖ < a`, then `a • 1 - B` is positive definite. -/
theorem IsHermitian.posDef_smul_one_sub_of_l2_opNorm_lt {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {a : ℝ} (hlt : ‖B‖ < a) : (a • (1 : Matrix n n ℝ) - B).PosDef := by
  have hneg : (-B).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_neg, hB.isSymm.eq]
  rw [sub_eq_add_neg]
  exact hneg.posDef_smul_one_add_of_l2_opNorm_lt (by simpa only [norm_neg] using hlt)

/-- Trace upper bound `‖B‖ ^ 2 ≤ (B * B).trace` for any real symmetric matrix `B`. -/
theorem IsHermitian.l2_opNorm_sq_le_trace_mul_self {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ‖B‖ ^ 2 ≤ (B * B).trace := by
  have hsq_eq : ‖B‖ ^ 2 = ‖B * B‖ := by rw [← l2_opNorm_transpose_mul_self B, hB.isSymm.eq]
  have hpsd : (B * B).PosSemidef := by
    have h : Bᴴ * B = B * B := by rw [hB.eq]
    simpa only [h] using posSemidef_conjTranspose_mul_self B
  rw [hsq_eq, hpsd.isHermitian.l2_opNorm_eq_norm_eigenvalues,
    hpsd.isHermitian.trace_eq_sum_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦
    hpsd.eigenvalues_nonneg i)).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ ↦ hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Trace-based sub-characteristic positivity criterion: if `B.IsHermitian`, `0 < a`, and
`(B * B).trace < a ^ 2`, then `a • 1 + B` is positive definite. -/
theorem IsHermitian.posDef_smul_one_add_of_trace_mul_self_lt {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {a : ℝ} (ha : 0 < a) (htr : (B * B).trace < a ^ 2) :
    (a • (1 : Matrix n n ℝ) + B).PosDef := by
  have hsq : ‖B‖ ^ 2 < a ^ 2 := hB.l2_opNorm_sq_le_trace_mul_self.trans_lt htr
  have hlt : ‖B‖ < a := by
    rw [← Real.sqrt_sq (norm_nonneg B), ← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact hB.posDef_smul_one_add_of_l2_opNorm_lt hlt

/-- **Involutive parity congruence for inverse blocks**: if `D` is a symmetric involution
(`Dᵀ = D` and `D * D = 1`), `gPos` is invertible, and `D * gPos * D = gNeg`, then
`Dᵀ * gNeg⁻¹ * D = gPos⁻¹`. -/
theorem transpose_mul_inv_mul_eq_inv_of_involutive {D gPos gNeg : Matrix n n ℝ}
    (hDsym : Dᵀ = D) (hDsq : D * D = 1) (hg : IsUnit gPos) (hconj : D * gPos * D = gNeg) :
    Dᵀ * gNeg⁻¹ * D = gPos⁻¹ := by
  have hdet : IsUnit gPos.det := (isUnit_iff_isUnit_det gPos).mp hg
  have hginv : gNeg⁻¹ = D * gPos⁻¹ * D := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hconj]
    calc (D * gPos * D) * (D * gPos⁻¹ * D)
        = D * gPos * (D * D) * gPos⁻¹ * D := by simp only [Matrix.mul_assoc]
      _ = D * (gPos * gPos⁻¹) * D := by rw [hDsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv gPos hdet, Matrix.mul_one, hDsq]
  rw [hginv, hDsym]
  calc D * (D * gPos⁻¹ * D) * D = (D * D) * gPos⁻¹ * (D * D) := by simp only [Matrix.mul_assoc]
    _ = gPos⁻¹ := by rw [hDsq, Matrix.one_mul, Matrix.mul_one]

/-- Parity congruence specialized to `a • 1 ± B` when `D` anticommutes with `B`
(`D * B * D = -B`). -/
theorem transpose_mul_inv_smul_one_sub_mul_eq {D B : Matrix n n ℝ}
    (hDsym : Dᵀ = D) (hDsq : D * D = 1) (hanti : D * B * D = -B) {a : ℝ}
    (hpos : IsUnit (a • (1 : Matrix n n ℝ) + B)) :
    Dᵀ * (a • (1 : Matrix n n ℝ) - B)⁻¹ * D = (a • (1 : Matrix n n ℝ) + B)⁻¹ := by
  refine transpose_mul_inv_mul_eq_inv_of_involutive hDsym hDsq hpos ?_
  calc D * (a • (1 : Matrix n n ℝ) + B) * D
      = a • (D * D) + D * B * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = a • (1 : Matrix n n ℝ) - B := by rw [hDsq, hanti, sub_eq_add_neg]

end EquilibriumAndCFL

/-! ### 5. Weighted `L^2` Grid Norms, Streaming/Reflection Isometries, and Stability -/

section GridNormAndEvolution

variable {G n q : Type*} [Fintype G] [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- Squared weighted `L^2` grid norm `∑ x : G, ‖P (f x)‖²` on a finite lattice `G`. -/
def weightedGridNormSq (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : ℝ :=
  ∑ x : G, ‖P.toEuclideanLin (f x)‖ ^ 2

/-- Unfolded definition of `Matrix.weightedGridNormSq`. -/
theorem weightedGridNormSq_def (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNormSq P f = ∑ x : G, ‖P.toEuclideanLin (f x)‖ ^ 2 := rfl

/-- Weighted `L^2` grid norm `√(∑ x : G, ‖P (f x)‖²)` on a finite lattice `G`. -/
def weightedGridNorm (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : ℝ :=
  Real.sqrt (weightedGridNormSq P f)

/-- Unfolded definition of `Matrix.weightedGridNorm`. -/
theorem weightedGridNorm_def (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P f = Real.sqrt (weightedGridNormSq P f) := rfl

/-- Nonnegativity of `Matrix.weightedGridNormSq`. -/
theorem weightedGridNormSq_nonneg (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : 0 ≤ weightedGridNormSq P f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `Matrix.weightedGridNorm`. -/
theorem weightedGridNorm_nonneg (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : 0 ≤ weightedGridNorm P f := Real.sqrt_nonneg _

/-- Square identity `weightedGridNorm P f ^ 2 = weightedGridNormSq P f`. -/
theorem weightedGridNorm_sq (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : weightedGridNorm P f ^ 2 = weightedGridNormSq P f :=
  Real.sq_sqrt (weightedGridNormSq_nonneg P f)

@[simp, grind =]
theorem weightedGridNormSq_zero (P : Matrix (n × q) (n × q) ℝ) :
    weightedGridNormSq P (0 : G → EuclideanSpace ℝ (n × q)) = 0 := by simp [weightedGridNormSq_def]

@[simp, grind =]
theorem weightedGridNorm_zero (P : Matrix (n × q) (n × q) ℝ) :
    weightedGridNorm P (0 : G → EuclideanSpace ℝ (n × q)) = 0 := by simp [weightedGridNorm_def]

@[simp, grind =]
theorem weightedGridNormSq_neg (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNormSq P (-f) = weightedGridNormSq P f := by simp [weightedGridNormSq_def]

@[simp, grind =]
theorem weightedGridNorm_neg (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (-f) = weightedGridNorm P f := by simp [weightedGridNorm_def]

@[simp, grind =]
theorem weightedGridNorm_smul (P : Matrix (n × q) (n × q) ℝ) (c : ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (c • f) = |c| * weightedGridNorm P f := by
  rw [weightedGridNorm_def, weightedGridNormSq_def]
  have hsum : ∑ x : G, ‖P.toEuclideanLin ((c • f) x)‖ ^ 2 = c ^ 2 * weightedGridNormSq P f := by
    rw [weightedGridNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedGridNorm_def]

private def flattenWeighted (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : EuclideanSpace ℝ (G × (n × q)) :=
  WithLp.toLp 2 (fun xij ↦ P.toEuclideanLin (f xij.1) xij.2)

private lemma norm_flattenWeighted (P : Matrix (n × q) (n × q) ℝ)
    (f : G → EuclideanSpace ℝ (n × q)) : ‖flattenWeighted P f‖ = weightedGridNorm P f := by
  rw [weightedGridNorm_def, EuclideanSpace.norm_eq, weightedGridNormSq_def]
  refine congrArg Real.sqrt ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Triangle inequality for `Matrix.weightedGridNorm`. -/
theorem weightedGridNorm_add_le (P : Matrix (n × q) (n × q) ℝ)
    (f h : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (f + h) ≤ weightedGridNorm P f + weightedGridNorm P h := by
  have hadd : flattenWeighted P (f + h) = flattenWeighted P f + flattenWeighted P h := by
    ext ⟨x, i⟩; simp [flattenWeighted, map_add]
  rw [← norm_flattenWeighted P (f + h), ← norm_flattenWeighted P f,
    ← norm_flattenWeighted P h, hadd]
  exact norm_add_le _ _

/-- Definiteness of `Matrix.weightedGridNorm` when `IsUnit P`: `weightedGridNorm P f = 0 ↔ f = 0`.
-/
theorem weightedGridNorm_eq_zero_iff_of_isUnit {P : Matrix (n × q) (n × q) ℝ} (hP : IsUnit P)
    {f : G → EuclideanSpace ℝ (n × q)} : weightedGridNorm P f = 0 ↔ f = 0 := by
  rw [← norm_flattenWeighted P f, norm_eq_zero]
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro h0; ext x i
    have hx : P.toEuclideanLin (f x) = 0 := by
      ext j; exact congrArg (fun w : EuclideanSpace ℝ (G × (n × q)) ↦ w (x, j)) h0
    have hfx : f x = 0 := WithLp.ofLp_injective 2 <| by
      have hmul : P *ᵥ (f x).ofLp = 0 := congrArg WithLp.ofLp hx
      calc (f x).ofLp = (1 : Matrix (n × q) (n × q) ℝ) *ᵥ (f x).ofLp := (one_mulVec _).symm
        _ = (P⁻¹ * P) *ᵥ (f x).ofLp := by rw [nonsing_inv_mul P hPdet]
        _ = P⁻¹ *ᵥ (P *ᵥ (f x).ofLp) := (mulVec_mulVec _ P⁻¹ P).symm
        _ = 0 := by rw [hmul, mulVec_zero]
    rw [hfx]; rfl
  · intro hf; subst hf; ext ⟨x, i⟩; simp [flattenWeighted]

/-- Block-diagonal weighted-norm decomposition of `Matrix.weightedGridNormSq`:
`weightedGridNormSq P f = ∑ x : G, ∑ j : q, weightedNorm (k j) (blockSlice (f x) j) ^ 2` when
`Pᵀ * P = blockDiagonal k` with `∀ j, (k j).PosSemidef`. -/
theorem weightedGridNormSq_eq_sum_weightedNorm_sq {P : Matrix (n × q) (n × q) ℝ}
    {k : q → Matrix n n ℝ} (hP : Pᵀ * P = blockDiagonal k) (hk : ∀ j, (k j).PosSemidef)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNormSq P f =
      ∑ x : G, ∑ j : q, weightedNorm (k j) (blockSlice (f x) j) ^ 2 := by
  rw [weightedGridNormSq_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← weightedNorm_eq_norm_toEuclideanLin hP, weightedNorm_blockDiagonal_sq hk]

/-- Nodewise collision contraction for `Matrix.weightedGridNorm`. -/
theorem weightedGridNorm_collision_le (P : Matrix (n × q) (n × q) ℝ)
    (C : G → EuclideanSpace ℝ (n × q) → EuclideanSpace ℝ (n × q))
    (hC : ∀ x v, ‖P.toEuclideanLin (C x v)‖ ≤ ‖P.toEuclideanLin v‖)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (fun x ↦ C x (f x)) ≤ weightedGridNorm P f := by
  rw [weightedGridNorm_def, weightedGridNorm_def]; refine Real.sqrt_le_sqrt ?_
  rw [weightedGridNormSq_def, weightedGridNormSq_def]
  exact Finset.sum_le_sum fun x _ ↦ sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hC x (f x))

/-- Grid-norm collision contraction for linear pre-stable collision `1 + J` when
`lam i ∈ [0, 2]`. -/
theorem weightedGridNorm_one_add_le {P J : Matrix (n × q) (n × q) ℝ} {lam : n × q → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hlam : ∀ i, lam i ∈ Set.Icc 0 2)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (fun x ↦ (1 + J).toEuclideanLin (f x)) ≤ weightedGridNorm P f :=
  weightedGridNorm_collision_le P (fun _ v ↦ (1 + J).toEuclideanLin v)
    (fun _ v ↦ norm_toEuclideanLin_one_add_le hPJ hlam v) f

/-- Exact grid-norm collision isometry for `1 + J` when `lam i ∈ {0, 2}`. -/
theorem weightedGridNorm_one_add_eq {P J : Matrix (n × q) (n × q) ℝ} {lam : n × q → ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (f : G → EuclideanSpace ℝ (n × q)) :
    weightedGridNorm P (fun x ↦ (1 + J).toEuclideanLin (f x)) = weightedGridNorm P f := by
  rw [weightedGridNorm_def, weightedGridNorm_def]; refine congrArg Real.sqrt ?_
  rw [weightedGridNormSq_def, weightedGridNormSq_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_toEuclideanLin_one_add_eq_of_mem_pair hPJ hlam (f x)]

/-- **General bijection-congruence isometry** for `Matrix.weightedGridNorm`: if a bijection
`σ : G × q ≃ G × q` and slot transition matrices `T : G × q → Matrix n n ℝ` relate `fNext` to
`fStar` in block slices and satisfy `(T s)ᵀ * k (σ s).2 * T s = k s.2`, then
`weightedGridNorm P fNext = weightedGridNorm P fStar`. -/
theorem weightedGridNorm_eq_of_equiv_congruence {P : Matrix (n × q) (n × q) ℝ}
    {k : q → Matrix n n ℝ} (hP : Pᵀ * P = blockDiagonal k) (hk : ∀ j, (k j).PosSemidef)
    (σ : G × q ≃ G × q) (T : G × q → Matrix n n ℝ)
    {fStar fNext : G → EuclideanSpace ℝ (n × q)}
    (hstep : ∀ s : G × q,
      blockSlice (fNext (σ s).1) (σ s).2 = (T s).toEuclideanLin (blockSlice (fStar s.1) s.2))
    (hcongr : ∀ s : G × q, (T s)ᵀ * k (σ s).2 * T s = k s.2) :
    weightedGridNorm P fNext = weightedGridNorm P fStar := by
  rw [weightedGridNorm_def, weightedGridNorm_def]; refine congrArg Real.sqrt ?_
  rw [weightedGridNormSq_eq_sum_weightedNorm_sq hP hk,
    weightedGridNormSq_eq_sum_weightedNorm_sq hP hk,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Equiv.sum_comp σ fun t : G × q ↦
    weightedNorm (k t.2) (blockSlice (fNext t.1) t.2) ^ 2).symm.trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hstep s, weightedNorm_sq_of_posSemidef (hk (σ s).2), weightedNorm_sq_of_posSemidef (hk s.2),
    inner_toEuclideanLin_toEuclideanLin, conjTranspose_eq_transpose_of_trivial, hcongr s]

/-- **Periodic streaming isometry**: any slot bijection `χ : G × q ≃ G × q` preserving block
weights `k (χ s).2 = k s.2` (in particular, velocity-preserving permutations) induces an exact
isometry of `weightedGridNorm P`. -/
theorem weightedGridNorm_eq_of_streaming_equiv {P : Matrix (n × q) (n × q) ℝ}
    {k : q → Matrix n n ℝ} (hP : Pᵀ * P = blockDiagonal k) (hk : ∀ j, (k j).PosSemidef)
    (χ : G × q ≃ G × q) (hk_pres : ∀ s : G × q, k (χ s).2 = k s.2)
    {fStar fNext : G → EuclideanSpace ℝ (n × q)}
    (hstep : ∀ s : G × q,
      blockSlice (fNext (χ s).1) (χ s).2 = blockSlice (fStar s.1) s.2) :
    weightedGridNorm P fNext = weightedGridNorm P fStar :=
  weightedGridNorm_eq_of_equiv_congruence hP hk χ (fun _ ↦ 1)
    (fun s ↦ by simpa [toEuclideanLin, toLpLin_one] using hstep s)
    (fun s ↦ by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, hk_pres s])

/-- **Interior-streaming + Dirichlet boundary-reflection isometry**: splitting `G × q` into
non-outgoing/outgoing slots mapped via `χ` (preserving `k`) and `ψ` (with boundary reflection
matrix `D` satisfying `Dᵀ * k (ψ s).1.2 * D = k s.1.2`) preserves `weightedGridNorm P` exactly. -/
theorem weightedGridNorm_eq_of_streaming_reflection {P : Matrix (n × q) (n × q) ℝ}
    {k : q → Matrix n n ℝ} (hP : Pᵀ * P = blockDiagonal k) (hk : ∀ j, (k j).PosSemidef)
    (isOut isIn : G × q → Prop) (χ : {s : G × q // ¬ isOut s} ≃ {t : G × q // ¬ isIn t})
    (ψ : {s : G × q // isOut s} ≃ {t : G × q // isIn t}) (D : Matrix n n ℝ)
    {fStar fNext : G → EuclideanSpace ℝ (n × q)}
    (hχ_step : ∀ s : {s : G × q // ¬ isOut s},
      blockSlice (fNext (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2)
    (hχ_k : ∀ s : {s : G × q // ¬ isOut s}, k (χ s).val.2 = k s.val.2)
    (hψ_step : ∀ s : {s : G × q // isOut s},
      blockSlice (fNext (ψ s).val.1) (ψ s).val.2 =
          D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2))
    (hψ_k : ∀ s : {s : G × q // isOut s}, Dᵀ * k (ψ s).val.2 * D = k s.val.2) :
    weightedGridNorm P fNext = weightedGridNorm P fStar := by
  classical
  let σ : G × q ≃ G × q :=
    (Equiv.sumCompl isOut).symm.trans ((Equiv.sumCongr ψ χ).trans (Equiv.sumCompl isIn))
  let T : G × q → Matrix n n ℝ := fun s ↦ if isOut s then D else 1
  have hσ_out : ∀ (s : G × q) (hs : isOut s), σ s = (ψ ⟨s, hs⟩).val := fun s hs ↦ by
    have hsym : (Equiv.sumCompl isOut).symm s = Sum.inl ⟨s, hs⟩ :=
      (Equiv.sumCompl isOut).symm_apply_eq.mpr rfl
    simp [σ, hsym]
  have hσ_in : ∀ (s : G × q) (hns : ¬ isOut s), σ s = (χ ⟨s, hns⟩).val := fun s hns ↦ by
    have hsym : (Equiv.sumCompl isOut).symm s = Sum.inr ⟨s, hns⟩ :=
      (Equiv.sumCompl isOut).symm_apply_eq.mpr rfl
    simp [σ, hsym]
  refine weightedGridNorm_eq_of_equiv_congruence hP hk σ T (fun s ↦ ?_) (fun s ↦ ?_)
  · by_cases hs : isOut s
    · simp only [hσ_out s hs, T, hs, ↓reduceIte]; exact hψ_step ⟨s, hs⟩
    · simp only [hσ_in s hs, T, hs, ↓reduceIte, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      exact hχ_step ⟨s, hs⟩
  · by_cases hs : isOut s
    · simp only [hσ_out s hs, T, hs, ↓reduceIte]; exact hψ_k ⟨s, hs⟩
    · simp only [hσ_in s hs, T, hs, ↓reduceIte, transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact hχ_k ⟨s, hs⟩

/-- Multi-step grid-norm monotonicity for any contractive discrete evolution operator `step`. -/
theorem weightedGridNorm_iterate_le_of_step_le (P : Matrix (n × q) (n × q) ℝ)
    (step : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hstep : ∀ f, weightedGridNorm P (step f) ≤ weightedGridNorm P f)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P (step^[m] f₀) ≤ weightedGridNorm P f₀ := by
  induction m with | zero => exact le_rfl | succ m ih =>
    rw [Function.iterate_succ_apply']; exact (hstep _).trans ih

/-- Multi-step grid-norm conservation for any isometric discrete evolution operator `step`. -/
theorem weightedGridNorm_iterate_eq_of_step_eq (P : Matrix (n × q) (n × q) ℝ)
    (step : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hstep : ∀ f, weightedGridNorm P (step f) = weightedGridNorm P f)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P (step^[m] f₀) = weightedGridNorm P f₀ := by
  induction m with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply']; exact (hstep _).trans ih

/-- Multi-step stability for collision `1 + J` (`lam i ∈ [0, 2]`) followed by periodic streaming. -/
theorem weightedGridNorm_iterate_streaming_le {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {k : q → Matrix n n ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hP : Pᵀ * P = blockDiagonal k)
    (hk : ∀ j, (k j).PosSemidef) (hlam : ∀ i, lam i ∈ Set.Icc 0 2)
    (χ : G × q ≃ G × q) (hk_pres : ∀ s : G × q, k (χ s).2 = k s.2)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hstream : ∀ fStar s, blockSlice (stream fStar (χ s).1) (χ s).2 = blockSlice (fStar s.1) s.2)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P ((fun f ↦ stream fun x ↦ (1 + J).toEuclideanLin (f x))^[m] f₀) ≤
      weightedGridNorm P f₀ :=
  weightedGridNorm_iterate_le_of_step_le P _ (fun f ↦ by
    rw [weightedGridNorm_eq_of_streaming_equiv hP hk χ hk_pres (hstream _)]
    exact weightedGridNorm_one_add_le hPJ hlam f) f₀ m

/-- Multi-step conservation for collision `1 + J` (`lam i ∈ {0, 2}`) followed by periodic streaming.
-/
theorem weightedGridNorm_iterate_streaming_eq {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {k : q → Matrix n n ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hP : Pᵀ * P = blockDiagonal k)
    (hk : ∀ j, (k j).PosSemidef) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (χ : G × q ≃ G × q) (hk_pres : ∀ s : G × q, k (χ s).2 = k s.2)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hstream : ∀ fStar s, blockSlice (stream fStar (χ s).1) (χ s).2 = blockSlice (fStar s.1) s.2)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P ((fun f ↦ stream fun x ↦ (1 + J).toEuclideanLin (f x))^[m] f₀) =
      weightedGridNorm P f₀ :=
  weightedGridNorm_iterate_eq_of_step_eq P _ (fun f ↦ by
    rw [weightedGridNorm_eq_of_streaming_equiv hP hk χ hk_pres (hstream _)]
    exact weightedGridNorm_one_add_eq hPJ hlam f) f₀ m

/-- Multi-step stability for collision `1 + J` (`lam i ∈ [0, 2]`) followed by interior streaming
and `k`-compatible boundary reflection. -/
theorem weightedGridNorm_iterate_reflection_le {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {k : q → Matrix n n ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hP : Pᵀ * P = blockDiagonal k)
    (hk : ∀ j, (k j).PosSemidef) (hlam : ∀ i, lam i ∈ Set.Icc 0 2)
    (isOut isIn : G × q → Prop)
    (χ : {s : G × q // ¬ isOut s} ≃ {t : G × q // ¬ isIn t})
    (ψ : {s : G × q // isOut s} ≃ {t : G × q // isIn t}) (D : Matrix n n ℝ)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hχ_step : ∀ fStar (s : {s : G × q // ¬ isOut s}),
      blockSlice (stream fStar (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2)
    (hχ_k : ∀ s : {s : G × q // ¬ isOut s}, k (χ s).val.2 = k s.val.2)
    (hψ_step : ∀ fStar (s : {s : G × q // isOut s}),
      blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
        D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2))
    (hψ_k : ∀ s : {s : G × q // isOut s}, Dᵀ * k (ψ s).val.2 * D = k s.val.2)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P ((fun f ↦ stream fun x ↦ (1 + J).toEuclideanLin (f x))^[m] f₀) ≤
      weightedGridNorm P f₀ :=
  weightedGridNorm_iterate_le_of_step_le P _ (fun f ↦ by
    rw [weightedGridNorm_eq_of_streaming_reflection hP hk isOut isIn χ ψ D
      (hχ_step _) hχ_k (hψ_step _) hψ_k]
    exact weightedGridNorm_one_add_le hPJ hlam f) f₀ m

/-- Multi-step conservation for collision `1 + J` (`lam i ∈ {0, 2}`) followed by interior streaming
and `k`-compatible boundary reflection. -/
theorem weightedGridNorm_iterate_reflection_eq {P J : Matrix (n × q) (n × q) ℝ}
    {lam : n × q → ℝ} {k : q → Matrix n n ℝ}
    (hPJ : P * J = -(diagonal lam * P)) (hP : Pᵀ * P = blockDiagonal k)
    (hk : ∀ j, (k j).PosSemidef) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (isOut isIn : G × q → Prop)
    (χ : {s : G × q // ¬ isOut s} ≃ {t : G × q // ¬ isIn t})
    (ψ : {s : G × q // isOut s} ≃ {t : G × q // isIn t}) (D : Matrix n n ℝ)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hχ_step : ∀ fStar (s : {s : G × q // ¬ isOut s}),
      blockSlice (stream fStar (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2)
    (hχ_k : ∀ s : {s : G × q // ¬ isOut s}, k (χ s).val.2 = k s.val.2)
    (hψ_step : ∀ fStar (s : {s : G × q // isOut s}),
      blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
        D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2))
    (hψ_k : ∀ s : {s : G × q // isOut s}, Dᵀ * k (ψ s).val.2 * D = k s.val.2)
    (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ) :
    weightedGridNorm P ((fun f ↦ stream fun x ↦ (1 + J).toEuclideanLin (f x))^[m] f₀) =
      weightedGridNorm P f₀ :=
  weightedGridNorm_iterate_eq_of_step_eq P _ (fun f ↦ by
    rw [weightedGridNorm_eq_of_streaming_reflection hP hk isOut isIn χ ψ D
      (hχ_step _) hχ_k (hψ_step _) hψ_k]
    exact weightedGridNorm_one_add_eq hPJ hlam f) f₀ m

/-- End-to-end stability pipeline for equilibrium-projector BGK schemes with `ω ∈ [0, 2]` and
involutive parity-compatible boundary reflection. -/
theorem weightedGridNorm_iterate_equilProj_reflection_le {g : q → Matrix n n ℝ}
    (hsum : ∑ j : q, g j = 1) (hg : ∀ j, (g j).PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc 0 2)
    (opp : q → q) (D : Matrix n n ℝ) (hDsym : Dᵀ = D) (hDsq : D * D = 1)
    (hDconj : ∀ j, D * g j * D = g (opp j)) (isOut isIn : G × q → Prop)
    (χ : {s : G × q // ¬ isOut s} ≃ {t : G × q // ¬ isIn t})
    (ψ : {s : G × q // isOut s} ≃ {t : G × q // isIn t})
    (hχ_q : ∀ s : {s : G × q // ¬ isOut s}, (χ s).val.2 = s.val.2)
    (hψ_q : ∀ s : {s : G × q // isOut s}, (ψ s).val.2 = opp s.val.2)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hχ_step : ∀ fStar (s : {s : G × q // ¬ isOut s}),
      blockSlice (stream fStar (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2)
    (hψ_step : ∀ fStar (s : {s : G × q // isOut s}),
      blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
        D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2)) :
    ∃ P : Matrix (n × q) (n × q) ℝ,
      IsUnit P ∧ Pᵀ * P = blockDiagonal (fun j ↦ (g j)⁻¹) ∧
        ∀ (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ),
          weightedGridNorm P
            ((fun f ↦ stream fun x ↦ (1 + ω • (equilProj g - 1)).toEuclideanLin (f x))^[m] f₀) ≤
            weightedGridNorm P f₀ := by
  obtain ⟨P, lam, hP, hPJ, hPtP, hlam_pair⟩ := exists_prestability_equilProj hsum hg ω
  have hlam : ∀ i, lam i ∈ Set.Icc 0 2 := fun i ↦ by
    rcases hlam_pair i with h0 | hω_eq
    · rw [h0]; exact ⟨le_rfl, by norm_num⟩
    · rw [hω_eq]; exact hω
  refine ⟨P, hP, hPtP, fun f₀ m ↦ weightedGridNorm_iterate_reflection_le hPJ hPtP
    (fun j ↦ (hg j).inv.posSemidef) hlam isOut isIn χ ψ D stream hχ_step
    (fun s ↦ by rw [hχ_q s]) hψ_step (fun s ↦ ?_) f₀ m⟩
  rw [hψ_q s]
  exact transpose_mul_inv_mul_eq_inv_of_involutive hDsym hDsq (hg s.val.2).isUnit (hDconj s.val.2)

/-- End-to-end exact conservation pipeline for over-relaxed (`ω = 2`) equilibrium-projector BGK
schemes with involutive parity-compatible boundary reflection. -/
theorem weightedGridNorm_iterate_equilProj_reflection_eq {g : q → Matrix n n ℝ}
    (hsum : ∑ j : q, g j = 1) (hg : ∀ j, (g j).PosDef)
    (opp : q → q) (D : Matrix n n ℝ) (hDsym : Dᵀ = D) (hDsq : D * D = 1)
    (hDconj : ∀ j, D * g j * D = g (opp j)) (isOut isIn : G × q → Prop)
    (χ : {s : G × q // ¬ isOut s} ≃ {t : G × q // ¬ isIn t})
    (ψ : {s : G × q // isOut s} ≃ {t : G × q // isIn t})
    (hχ_q : ∀ s : {s : G × q // ¬ isOut s}, (χ s).val.2 = s.val.2)
    (hψ_q : ∀ s : {s : G × q // isOut s}, (ψ s).val.2 = opp s.val.2)
    (stream : (G → EuclideanSpace ℝ (n × q)) → (G → EuclideanSpace ℝ (n × q)))
    (hχ_step : ∀ fStar (s : {s : G × q // ¬ isOut s}),
      blockSlice (stream fStar (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2)
    (hψ_step : ∀ fStar (s : {s : G × q // isOut s}),
      blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
        D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2)) :
    ∃ P : Matrix (n × q) (n × q) ℝ,
      IsUnit P ∧ Pᵀ * P = blockDiagonal (fun j ↦ (g j)⁻¹) ∧
        ∀ (f₀ : G → EuclideanSpace ℝ (n × q)) (m : ℕ),
          weightedGridNorm P
            ((fun f ↦ stream fun x ↦
              (1 + (2 : ℝ) • (equilProj g - 1)).toEuclideanLin (f x))^[m] f₀) =
            weightedGridNorm P f₀ := by
  obtain ⟨P, lam, hP, hPJ, hPtP, hlam_pair⟩ := exists_prestability_equilProj hsum hg 2
  refine ⟨P, hP, hPtP, fun f₀ m ↦ weightedGridNorm_iterate_reflection_eq hPJ hPtP
    (fun j ↦ (hg j).inv.posSemidef) hlam_pair isOut isIn χ ψ D stream hχ_step
    (fun s ↦ by rw [hχ_q s]) hψ_step (fun s ↦ ?_) f₀ m⟩
  rw [hψ_q s]
  exact transpose_mul_inv_mul_eq_inv_of_involutive hDsym hDsq (hg s.val.2).isUnit (hDconj s.val.2)

end GridNormAndEvolution

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 2` -/

section Witnesses

private def witnessSwapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0

private def witnessReflectMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1]

private def witnessEquilFam (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • witnessSwapMat
  else (1 / 2 : ℝ) • 1 - (1 / 4 : ℝ) • witnessSwapMat

private lemma witnessSwapMat_symm : witnessSwapMat.IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm]
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSwapMat]

private lemma witnessSwapMat_sq : witnessSwapMat * witnessSwapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessReflectMat_symm : witnessReflectMatᵀ = witnessReflectMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessReflectMat]

private lemma witnessReflectMat_sq : witnessReflectMat * witnessReflectMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessReflectMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessReflectMat_anti :
    witnessReflectMat * witnessSwapMat * witnessReflectMat = -witnessSwapMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessReflectMat, witnessSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessEquilFam_sum : ∑ j : Fin 2, witnessEquilFam j = 1 := by
  rw [Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessEquilFam, witnessSwapMat] <;> norm_num

private lemma witnessEquilFam_posDef (j : Fin 2) : (witnessEquilFam j).PosDef := by
  have hB : ((1 / 4 : ℝ) • witnessSwapMat).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, witnessSwapMat_symm.isSymm.eq]
  have htr : (((1 / 4 : ℝ) • witnessSwapMat) * ((1 / 4 : ℝ) • witnessSwapMat)).trace <
      (1 / 2 : ℝ) ^ 2 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, witnessSwapMat_sq, smul_smul, trace_smul,
      trace_one, Fintype.card_fin, smul_eq_mul]; norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := (-1 : ℝ) • (1 / 4 : ℝ) • witnessSwapMat
  have hM : M.IsHermitian := by rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, hB.isSymm.eq]
  have hMtr : (M * M).trace < (1 / 2 : ℝ) ^ 2 := by
    simpa [M, Matrix.smul_mul, Matrix.mul_smul, smul_smul] using htr
  fin_cases j
  · simpa [witnessEquilFam] using hB.posDef_smul_one_add_of_trace_mul_self_lt (by norm_num) htr
  · simpa [witnessEquilFam, M, sub_eq_add_neg] using
      hM.posDef_smul_one_add_of_trace_mul_self_lt (by norm_num) hMtr

private lemma witnessEquilFam_conj (j : Fin 2) :
    witnessReflectMat * witnessEquilFam j * witnessReflectMat = witnessEquilFam (1 - j) := by
  fin_cases j
  · simp [witnessEquilFam, Matrix.mul_add, Matrix.add_mul, witnessReflectMat_sq,
      witnessReflectMat_anti, sub_eq_add_neg]
  · simp [witnessEquilFam, Matrix.mul_sub, Matrix.sub_mul, witnessReflectMat_sq,
      witnessReflectMat_anti, sub_neg_eq_add]

private lemma witnessEquilFam_entry_ne {ω : ℝ} (hω : ω ≠ 0) :
    ω • (equilProj witnessEquilFam - 1) ≠ 0 := by
  intro h0
  have hentry := congrFun (congrFun h0 (0, 0)) (1, 1)
  have hval : (ω • (equilProj witnessEquilFam - 1)) (0, 0) (1, 1) = ω * (1 / 4 : ℝ) := by
    have h01 : witnessEquilFam 0 0 1 = (1 / 4 : ℝ) := by simp [witnessEquilFam, witnessSwapMat]
    change ω * (witnessEquilFam 0 0 1 - (1 : Matrix (Fin 2 × Fin 2) _ ℝ) (0, 0) (1, 1)) = _
    rw [h01]; simp
  rw [hval, Matrix.zero_apply] at hentry; exact hω (by linarith)

private lemma exists_lam_eq_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P J : Matrix ι ι ℝ} {lam : ι → ℝ} {ω : ℝ} (hP : IsUnit P)
    (hPJ : P * J = -(diagonal lam * P)) (hpair : ∀ i, lam i = 0 ∨ lam i = ω)
    (hJ : J ≠ 0) : ∃ i₀, lam i₀ = ω := by
  by_contra hnone; push Not at hnone
  have hall0 : ∀ i, lam i = 0 := fun i ↦ Or.resolve_right (hpair i) (hnone i)
  have hPJ0 : P * J = 0 := by
    rw [hPJ]
    have hdiag0 : diagonal lam = 0 := by ext i j; by_cases hij : i = j <;> simp [hij, hall0]
    rw [hdiag0, Matrix.zero_mul, neg_zero]
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  exact hJ <| by
    calc J = (P⁻¹ * P) * J := by rw [nonsing_inv_mul P hPdet, Matrix.one_mul]
      _ = P⁻¹ * (P * J) := Matrix.mul_assoc P⁻¹ P J
      _ = 0 := by rw [hPJ0, Matrix.mul_zero]

/-- **Non-vacuity witness on `Fin 2 × Fin 2`**: the non-symmetric over-relaxed BGK operator
`J = 2 • (equilProj g - 1)` for `g 0 = (1/2) • 1 + (1/4) • A`, `g 1 = (1/2) • 1 - (1/4) • A`
(`A = [[0, 1], [1, 0]]`) has positive-definite equilibrium blocks, satisfies the parity congruence
`Dᵀ * (g 1)⁻¹ * D = (g 0)⁻¹` for `D = diag(-1, 1)`, is `IsPrestable` with `singleMetricStretching
P (1 + J) = 1`, and preserves `weightedGridNorm P` under two-node streaming with boundary
reflection for every iteration `m : ℕ`. -/
theorem prestability_equilProj_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 1]
    let g : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
      if j = 0 then (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • A else (1 / 2 : ℝ) • 1 - (1 / 4 : ℝ) • A
    let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (2 : ℝ) • (equilProj g - 1)
    let isOut : Fin 2 × Fin 2 → Prop := fun s ↦ s.1 = s.2
    let isIn : Fin 2 × Fin 2 → Prop := fun s ↦ s.1 ≠ s.2
    Nontrivial (Fin 2) ∧ (∀ j, (g j).PosDef) ∧ ∑ j : Fin 2, g j = 1 ∧
      Dᵀ * (g 1)⁻¹ * D = (g 0)⁻¹ ∧ Jᵀ ≠ J ∧ J.IsPrestable ∧
      ∃ P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        IsUnit P ∧ Pᵀ * P = blockDiagonal (fun j ↦ (g j)⁻¹) ∧
        singleMetricStretching P (1 + J) = 1 ∧
        ∃ (χ : {s : Fin 2 × Fin 2 // ¬ isOut s} ≃ {t : Fin 2 × Fin 2 // ¬ isIn t})
          (ψ : {s : Fin 2 × Fin 2 // isOut s} ≃ {t : Fin 2 × Fin 2 // isIn t})
          (stream : (Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) →
            (Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2))),
          (∀ fStar s, blockSlice (stream fStar (χ s).val.1) (χ s).val.2 =
            blockSlice (fStar s.val.1) s.val.2) ∧
          (∀ fStar s, blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
            D.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2)) ∧
          ∀ (f₀ : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) (m : ℕ),
            weightedGridNorm P
              ((fun f ↦ stream fun x ↦ (1 + J).toEuclideanLin (f x))^[m] f₀) =
              weightedGridNorm P f₀ := by
  dsimp only
  set J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (2 : ℝ) • (equilProj witnessEquilFam - 1)
  have hparity :
      witnessReflectMatᵀ * (witnessEquilFam 1)⁻¹ * witnessReflectMat = (witnessEquilFam 0)⁻¹ :=
    transpose_mul_inv_mul_eq_inv_of_involutive witnessReflectMat_symm witnessReflectMat_sq
      (witnessEquilFam_posDef 0).isUnit (by simpa using witnessEquilFam_conj 0)
  have hJ_nonsymm : Jᵀ ≠ J := fun hsym ↦ by
    have hentry := congrFun (congrFun hsym (0, 0)) (1, 1)
    have hL : Jᵀ (0, 0) (1, 1) = 2 * witnessEquilFam 1 1 0 := by
      change (2 : ℝ) * (witnessEquilFam 1 1 0 - (1 : Matrix (Fin 2 × Fin 2) _ ℝ) (1, 1) (0, 0)) = _
      simp
    have hR : J (0, 0) (1, 1) = 2 * witnessEquilFam 0 0 1 := by
      change (2 : ℝ) * (witnessEquilFam 0 0 1 - (1 : Matrix (Fin 2 × Fin 2) _ ℝ) (0, 0) (1, 1)) = _
      simp
    have h10 : witnessEquilFam 1 1 0 = (-(1 / 4) : ℝ) := by simp [witnessEquilFam, witnessSwapMat]
    have h01 : witnessEquilFam 0 0 1 = (1 / 4 : ℝ) := by simp [witnessEquilFam, witnessSwapMat]
    rw [hL, hR, h10, h01] at hentry; norm_num at hentry
  obtain ⟨P, lam, hP, hPJ, hPtP, hlam_pair⟩ :=
    exists_prestability_equilProj witnessEquilFam_sum witnessEquilFam_posDef 2
  have hPre : J.IsPrestable := ⟨P, lam, fun j ↦ (witnessEquilFam j)⁻¹, hP, hPJ, hPtP,
    fun j ↦ (witnessEquilFam_posDef j).inv⟩
  obtain ⟨i₀, hi₀⟩ :=
    exists_lam_eq_of_ne_zero hP hPJ hlam_pair (witnessEquilFam_entry_ne (by norm_num))
  have hstretch : singleMetricStretching P (1 + J) = 1 := by
    rw [singleMetricStretching_one_add_eq_norm hP hPJ]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · rcases hlam_pair i with h0 | h2 <;> [rw [h0]; rw [h2]] <;> norm_num
    · calc (1 : ℝ) = ‖(1 : ℝ) - lam i₀‖ := by rw [hi₀]; norm_num
        _ ≤ ‖fun i ↦ 1 - lam i‖ := norm_le_pi_norm (fun i ↦ 1 - lam i) i₀
  let isOut : Fin 2 × Fin 2 → Prop := fun s ↦ s.1 = s.2
  let isIn : Fin 2 × Fin 2 → Prop := fun s ↦ s.1 ≠ s.2
  let opp : Fin 2 → Fin 2 := fun j ↦ 1 - j
  let χ : {s : Fin 2 × Fin 2 // ¬ isOut s} ≃ {t : Fin 2 × Fin 2 // ¬ isIn t} :=
    { toFun := fun ⟨⟨x, j⟩, hns⟩ ↦ ⟨(1 - x, j), by
        dsimp only [isOut, isIn] at hns ⊢; fin_cases x <;> fin_cases j <;> simp_all⟩
      invFun := fun ⟨⟨x, j⟩, hns⟩ ↦ ⟨(1 - x, j), by
        dsimp only [isOut, isIn] at hns ⊢; fin_cases x <;> fin_cases j <;> simp_all⟩
      left_inv := fun ⟨⟨x, j⟩, _⟩ ↦ Subtype.ext <| Prod.ext (by fin_cases x <;> rfl) rfl
      right_inv := fun ⟨⟨x, j⟩, _⟩ ↦ Subtype.ext <| Prod.ext (by fin_cases x <;> rfl) rfl }
  let ψ : {s : Fin 2 × Fin 2 // isOut s} ≃ {t : Fin 2 × Fin 2 // isIn t} :=
    { toFun := fun ⟨⟨x, j⟩, hs⟩ ↦ ⟨(x, opp j), by
        dsimp only [isOut, isIn, opp] at hs ⊢; fin_cases x <;> fin_cases j <;> simp_all⟩
      invFun := fun ⟨⟨x, j⟩, hs⟩ ↦ ⟨(x, opp j), by
        dsimp only [isOut, isIn, opp] at hs ⊢; fin_cases x <;> fin_cases j <;> simp_all⟩
      left_inv := fun ⟨⟨x, j⟩, _⟩ ↦ Subtype.ext <| Prod.ext rfl (by fin_cases j <;> rfl)
      right_inv := fun ⟨⟨x, j⟩, _⟩ ↦ Subtype.ext <| Prod.ext rfl (by fin_cases j <;> rfl) }
  let stream : (Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) →
      (Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) := fun fStar x ↦ blockVec fun j ↦
    if x = j then blockSlice (fStar (1 - x)) j
    else witnessReflectMat.toEuclideanLin (blockSlice (fStar x) (opp j))
  have hχ_step : ∀ fStar (s : {s : Fin 2 × Fin 2 // ¬ isOut s}),
      blockSlice (stream fStar (χ s).val.1) (χ s).val.2 = blockSlice (fStar s.val.1) s.val.2 := by
    intro fStar ⟨⟨x, j⟩, hns⟩; change blockSlice (stream fStar (1 - x)) j = _
    dsimp only [isOut] at hns
    fin_cases x <;> fin_cases j <;> first | exact absurd rfl hns | simp [stream]
  have hψ_step : ∀ fStar (s : {s : Fin 2 × Fin 2 // isOut s}),
      blockSlice (stream fStar (ψ s).val.1) (ψ s).val.2 =
        witnessReflectMat.toEuclideanLin (blockSlice (fStar s.val.1) s.val.2) := by
    intro fStar ⟨⟨x, j⟩, hs⟩; change blockSlice (stream fStar x) (opp j) = _
    dsimp only [isOut] at hs
    fin_cases x <;> fin_cases j <;> first | exact absurd hs (by decide) | simp [stream, opp]
  have hψ_k : ∀ s : {s : Fin 2 × Fin 2 // isOut s},
      witnessReflectMatᵀ * (witnessEquilFam (ψ s).val.2)⁻¹ * witnessReflectMat =
        (witnessEquilFam s.val.2)⁻¹ := fun s ↦ by
    change witnessReflectMatᵀ * (witnessEquilFam (opp s.val.2))⁻¹ * witnessReflectMat = _
    exact transpose_mul_inv_mul_eq_inv_of_involutive witnessReflectMat_symm witnessReflectMat_sq
      (witnessEquilFam_posDef s.val.2).isUnit (witnessEquilFam_conj s.val.2)
  exact ⟨inferInstance, witnessEquilFam_posDef, witnessEquilFam_sum, hparity, hJ_nonsymm,
    hPre, P, hP, hPtP, hstretch, χ, ψ, stream, hχ_step, hψ_step, fun f₀ m ↦
    weightedGridNorm_iterate_reflection_eq hPJ hPtP
      (fun j ↦ (witnessEquilFam_posDef j).inv.posSemidef) hlam_pair isOut isIn χ ψ
      witnessReflectMat stream hχ_step (fun _ ↦ rfl) hψ_step hψ_k f₀ m⟩

/-- **CFL threshold sharpness witness**: at equality `‖B‖ = a` (`B = (1/2) • A`, `a = 1/2`),
`a • 1 + B` has determinant `0` and is not positive definite, showing strict inequality `<` in
`IsHermitian.posDef_smul_one_add_of_l2_opNorm_lt` cannot be relaxed to `≤`. -/
theorem prestability_cfl_breakdown_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • A
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1 + B
    B.IsHermitian ∧ ‖B‖ = 1 / 2 ∧ M.det = 0 ∧ ¬ M.PosDef := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • witnessSwapMat
  set M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1 + B
  have hB : B.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, witnessSwapMat_symm.isSymm.eq]
  have hnormA : ‖witnessSwapMat‖ = 1 := by
    refine le_antisymm ?_
      (by simpa [witnessSwapMat] using norm_apply_le_l2_opNorm witnessSwapMat 0 1)
    refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      witnessSwapMat, Matrix.of_apply, ne_eq, Fin.isValue]; norm_num; linarith
  have hnormB : ‖B‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnormA, mul_one]
  have hdet : M.det = 0 := by simp [M, B, Matrix.det_fin_two, witnessSwapMat]
  exact ⟨hB, hnormB, hdet, fun hpd ↦ hpd.det_pos.ne' hdet⟩

/-- **Over-relaxation sharpness witness**: for `ω = 3 > 2`, `J₃ = 3 • (equilProj g - 1)` still
admits a pre-stability realization `(P, lam)` with `Pᵀ * P = blockDiagonal (fun j ↦ (g j)⁻¹)`, yet
`singleMetricStretching P (1 + J₃) = 2 > 1` and there exists `v ≠ 0` whose weighted norm doubles
under `1 + J₃`. -/
theorem prestability_overrelaxation_instability_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0
    let g : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
      if j = 0 then (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • A else (1 / 2 : ℝ) • 1 - (1 / 4 : ℝ) • A
    let J₃ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (3 : ℝ) • (equilProj g - 1)
    let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := blockDiagonal (fun j ↦ (g j)⁻¹)
    J₃.IsPrestable ∧
      ∃ P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        IsUnit P ∧ Pᵀ * P = K ∧ singleMetricStretching P (1 + J₃) = 2 ∧
        ∃ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
          v ≠ 0 ∧ weightedNorm K ((1 + J₃).toEuclideanLin v) = 2 * weightedNorm K v ∧
          weightedNorm K v < weightedNorm K ((1 + J₃).toEuclideanLin v) := by
  dsimp only
  set J₃ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (3 : ℝ) • (equilProj witnessEquilFam - 1)
  set K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    blockDiagonal (fun j ↦ (witnessEquilFam j)⁻¹)
  obtain ⟨P, lam, hP, hPJ, hPtP, hlam_pair⟩ :=
    exists_prestability_equilProj witnessEquilFam_sum witnessEquilFam_posDef 3
  have hPre : J₃.IsPrestable := ⟨P, lam, fun j ↦ (witnessEquilFam j)⁻¹, hP, hPJ, hPtP,
    fun j ↦ (witnessEquilFam_posDef j).inv⟩
  obtain ⟨i₀, hi₀⟩ :=
    exists_lam_eq_of_ne_zero hP hPJ hlam_pair (witnessEquilFam_entry_ne (by norm_num))
  have hstretch : singleMetricStretching P (1 + J₃) = 2 := by
    rw [singleMetricStretching_one_add_eq_norm hP hPJ]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rcases hlam_pair i with h0 | h3 <;> [rw [h0]; rw [h3]] <;> norm_num
    · calc (2 : ℝ) = ‖(1 : ℝ) - lam i₀‖ := by rw [hi₀]; norm_num
        _ ≤ ‖fun i ↦ 1 - lam i‖ := norm_le_pi_norm (fun i ↦ 1 - lam i) i₀
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  let e : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single i₀ 1
  let v : EuclideanSpace ℝ (Fin 2 × Fin 2) := P⁻¹.toEuclideanLin e
  have hPv : P.toEuclideanLin v = e := by
    rw [← mul_toEuclideanLin_apply, mul_nonsing_inv P hPdet, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
  have hv_ne0 : v ≠ 0 := fun hv0 ↦ by
    have he0 : e = 0 := by rw [← hPv, hv0, map_zero]
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ w i₀) he0; simp [e] at h1
  have hnorm_v : weightedNorm K v = 1 := by
    rw [weightedNorm_eq_norm_toEuclideanLin hPtP, hPv]; simp [e, PiLp.norm_single]
  have hnorm_step : weightedNorm K ((1 + J₃).toEuclideanLin v) = 2 := by
    rw [weightedNorm_eq_norm_toEuclideanLin hPtP]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_toEuclideanLin_one_add_sq_eq hPJ, hPv, Finset.sum_eq_single i₀]
    · simp [e, hi₀]; norm_num
    · intro i _ hi; simp [e, hi]
    · simp
  exact (⟨hPre, P, hP, hPtP, hstretch, v, hv_ne0,
    by rw [hnorm_step, hnorm_v]; norm_num, by rw [hnorm_step, hnorm_v]; norm_num⟩ :
    J₃.IsPrestable ∧ ∃ P, IsUnit P ∧ Pᵀ * P = K ∧ singleMetricStretching P (1 + J₃) = 2 ∧
      ∃ v, v ≠ 0 ∧ weightedNorm K ((1 + J₃).toEuclideanLin v) = 2 * weightedNorm K v ∧
        weightedNorm K v < weightedNorm K ((1 + J₃).toEuclideanLin v))

end Witnesses

end Prestability

end Matrix
