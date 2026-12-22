module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Feedthrough-Preserving Descriptor Tangential Interpolation and Semi-Explicit Schur Realizations

This module develops the Mayo--Antoulas (2007) and Gugercin--Stykel--Wyatt (2013) algebraic and
analytic theory of feedthrough-preserving rational Krylov tangential interpolation for descriptor
systems, together with Schur-complement realizations for semi-explicit index-1 and saddle-point
index-2 differential-algebraic pencils:

1. **Descriptor transfer functions with feedthrough and Mayo--Antoulas shifted realizations**:
   * `Matrix.pencilTransferWithFeedthrough E A B C D s` (`pencilTransfer E A B C s + D`),
     columnwise rational Krylov right and left basis constructors `Matrix.rationalKrylovRightBasis`
     and `Matrix.rationalKrylovLeftBasis`, and the feedthrough-shifted reduced state, input, and
     output matrices `Matrix.feedthroughRedA`, `Matrix.feedthroughRedB`, `Matrix.feedthroughRedC`.
   * Auxiliary-matrix projection invariance (`Matrix.feedthroughRedA_eq_proj_perturbation`,
     `Matrix.feedthroughRedB_eq_proj_perturbation`, `Matrix.feedthroughRedC_eq_proj_perturbation`)
     and explicit Gram-matrix construction of `(F, Fbar)`
     (`Matrix.exists_transpose_mul_eq_and_mul_eq`).
2. **Feedthrough-preserving tangential and Hermite bitangential interpolation**:
   * Exact reduced-resolvent coordinate recovery (`Matrix.feedthrough_resolvent_eq_single`,
     `Matrix.feedthrough_dual_resolvent_eq_single`), right and left tangential transfer matching
     (`Matrix.pencilTransferWithFeedthrough_right_tangential_interp`,
     `Matrix.pencilTransferWithFeedthrough_left_tangential_interp`), bitangential value and
     resolvent-product matching (`Matrix.pencilTransferWithFeedthrough_bitangential_interp`,
     `Matrix.pencilTransferWithFeedthrough_hermite_interp`), complex derivative matching over `ℂ`
     (`Matrix.hasDerivAt_pencilTransferWithFeedthrough`,
     `Matrix.deriv_pencilTransferWithFeedthrough_hermite_interp`), and `D = 0` specializations
     (`Matrix.pencilTransfer_right_tangential_interp_feedthrough`,
     `Matrix.pencilTransfer_left_tangential_interp_feedthrough`,
     `Matrix.pencilTransfer_bitangential_interp_feedthrough`,
     `Matrix.pencilTransfer_hermite_interp_feedthrough`).
3. **Semi-explicit index-1 and saddle-point index-2 Schur realizations**:
   * Semi-explicit index-1 block pencil `fromBlocks E₁₁ 0 0 0` and `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`
     with invertible `A₂₂`: Schur-complement invertibility equivalence
     `Matrix.isUnit_fromBlocks_semiExplicit_iff` and exact transfer decomposition
     `Matrix.pencilTransfer_semiExplicit_eq_pencilTransferWithFeedthrough` with constant
     feedthrough `-C₂ * A₂₂⁻¹ * B₂`.
   * Saddle-point index-2 block pencil `fromBlocks S 0 0 0` and `fromBlocks 0 (-M) Mᵀ 0` with
     invertible `S` and `K_S := Mᵀ * S⁻¹ * M`: explicit block resolvent
     `Matrix.saddlePointResolvent`, two-sided inverse identities
     (`Matrix.mul_saddlePointResolvent`, `Matrix.saddlePointResolvent_mul`,
     `Matrix.isUnit_saddlePointPencil`, `Matrix.inv_saddlePointPencil`), and three-term Laurent
     transfer expansion `Matrix.pencilTransfer_saddlePoint_eq` with degree-1 polynomial term
     `s • (C₂ * K_S⁻¹ * B₂)`.
4. **Two-dimensional MIMO witnesses and sharpness**:
   * Concrete `Fin 2` MIMO descriptor system reduced to `Fin 1` with nonzero `D_r` verifying
     simultaneous tangential value and Hermite derivative interpolation
     (`Matrix.feedthrough_tangential_hermite_witness_fin_two`), paired with an unshifted
     Petrov--Galerkin sharpness counterexample
     (`Matrix.unshifted_feedthrough_interp_fails_fin_two`).

## Main declarations

* `Matrix.pencilTransferWithFeedthrough`, `Matrix.rationalKrylovRightBasis`,
  `Matrix.rationalKrylovLeftBasis`, `Matrix.feedthroughRedA`, `Matrix.feedthroughRedB`,
  `Matrix.feedthroughRedC`.
* `Matrix.feedthroughRedA_eq_proj_perturbation`, `Matrix.feedthroughRedB_eq_proj_perturbation`,
  `Matrix.feedthroughRedC_eq_proj_perturbation`, `Matrix.exists_transpose_mul_eq_and_mul_eq`.
* `Matrix.feedthrough_resolvent_eq_single`, `Matrix.feedthrough_dual_resolvent_eq_single`,
  `Matrix.pencilTransferWithFeedthrough_right_tangential_interp`,
  `Matrix.pencilTransferWithFeedthrough_left_tangential_interp`,
  `Matrix.pencilTransferWithFeedthrough_bitangential_interp`,
  `Matrix.pencilTransferWithFeedthrough_hermite_interp`,
  `Matrix.hasDerivAt_pencilTransferWithFeedthrough`,
  `Matrix.deriv_pencilTransferWithFeedthrough_hermite_interp`,
  `Matrix.pencilTransfer_right_tangential_interp_feedthrough`,
  `Matrix.pencilTransfer_left_tangential_interp_feedthrough`,
  `Matrix.pencilTransfer_bitangential_interp_feedthrough`,
  `Matrix.pencilTransfer_hermite_interp_feedthrough`.
* `Matrix.isUnit_fromBlocks_semiExplicit_iff`,
  `Matrix.pencilTransfer_semiExplicit_eq_pencilTransferWithFeedthrough`.
* `Matrix.saddlePointResolvent`, `Matrix.mul_saddlePointResolvent`,
  `Matrix.saddlePointResolvent_mul`, `Matrix.isUnit_saddlePointPencil`,
  `Matrix.inv_saddlePointPencil`, `Matrix.pencilTransfer_saddlePoint_eq`.
* `Matrix.feedthrough_tangential_hermite_witness_fin_two`,
  `Matrix.unshifted_feedthrough_interp_fails_fin_two`.

## References

* Saleha Kiran, Farhan Hussain, Mian Ilyas Ahmad, *Computationally Efficient Analysis of Energy
  Distribution Networks using Finite Volume Method and Interpolatory Model Order Reduction*,
  arXiv:2503.19826 (2025) (source licensed under CC BY 4.0).
-/

open scoped Matrix

namespace Matrix

private lemma mul_inv_cancel_left_of_isUnit {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n m 𝕜) :
    A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma inv_mul_cancel_left_of_isUnit {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n m 𝕜) :
    A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma inv_mulVec_cancel_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (x : n → 𝕜) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma isUnit_transpose_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact hA

private lemma neg_nonsing_inv {𝕜 : Type*} [CommRing 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
    {M : Matrix q q 𝕜} (hM : IsUnit M) : (-M)⁻¹ = -M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [neg_mul_neg, Matrix.mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 hM)]

end Matrix

@[expose] public section

namespace Matrix

/-! ### 1. Descriptor Transfer Function with Feedthrough and Shifted Reduced Matrices -/

section FeedthroughDefs

section TransferWithFeedthrough

variable {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

/-- Descriptor transfer function `H(s) = C * (s • E - A)⁻¹ * B + D` with feedthrough `D`. -/
noncomputable def pencilTransferWithFeedthrough (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) : Matrix p m 𝕜 :=
  pencilTransfer E A B C s + D

/-- Definitional equation for `Matrix.pencilTransferWithFeedthrough`. -/
theorem pencilTransferWithFeedthrough_def (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) :
    pencilTransferWithFeedthrough E A B C D s = pencilTransfer E A B C s + D :=
  rfl

/-- Explicit resolvent expansion of `Matrix.pencilTransferWithFeedthrough`. -/
theorem pencilTransferWithFeedthrough_eq_add (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) :
    pencilTransferWithFeedthrough E A B C D s = C * (s • E - A)⁻¹ * B + D := by
  rw [pencilTransferWithFeedthrough_def, pencilTransfer_def]

@[simp, grind =]
theorem pencilTransferWithFeedthrough_apply (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) (i : p) (j : m) :
    pencilTransferWithFeedthrough E A B C D s i j = pencilTransfer E A B C s i j + D i j :=
  rfl

@[simp, grind =]
theorem pencilTransferWithFeedthrough_zero_feedthrough (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (s : 𝕜) :
    pencilTransferWithFeedthrough E A B C 0 s = pencilTransfer E A B C s := by
  rw [pencilTransferWithFeedthrough_def, add_zero]

/-- Transpose of `Matrix.pencilTransferWithFeedthrough`. -/
theorem transpose_pencilTransferWithFeedthrough (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) :
    (pencilTransferWithFeedthrough E A B C D s)ᵀ =
      pencilTransferWithFeedthrough Eᵀ Aᵀ Cᵀ Bᵀ Dᵀ s := by
  rw [pencilTransferWithFeedthrough_def, pencilTransferWithFeedthrough_def, transpose_add,
    transpose_pencilTransfer]

/-- Conjugate transpose of `Matrix.pencilTransferWithFeedthrough`. -/
theorem conjTranspose_pencilTransferWithFeedthrough [StarRing 𝕜] (E A : Matrix n n 𝕜)
    (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜) (s : 𝕜) :
    (pencilTransferWithFeedthrough E A B C D s)ᴴ =
      pencilTransferWithFeedthrough Eᴴ Aᴴ Cᴴ Bᴴ Dᴴ (star s) := by
  rw [pencilTransferWithFeedthrough_def, pencilTransferWithFeedthrough_def, conjTranspose_add,
    conjTranspose_pencilTransfer]

end TransferWithFeedthrough

section RationalKrylovBases

variable {n m p r 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

/-- Rational Krylov right basis matrix `V` with `i`-th column `(σ i • E - A)⁻¹ *ᵥ (B *ᵥ Bdir.col i)`
associated with interpolation shifts `σ : r → 𝕜` and right tangential directions
`Bdir : Matrix m r 𝕜`. -/
noncomputable def rationalKrylovRightBasis [Fintype m] (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (σ : r → 𝕜) (Bdir : Matrix m r 𝕜) : Matrix n r 𝕜 :=
  Matrix.of fun k i ↦ ((σ i • E - A)⁻¹ *ᵥ (B *ᵥ Bdir.col i)) k

/-- Definitional equation for `Matrix.rationalKrylovRightBasis`. -/
theorem rationalKrylovRightBasis_def [Fintype m] (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (σ : r → 𝕜) (Bdir : Matrix m r 𝕜) :
    rationalKrylovRightBasis E A B σ Bdir =
      Matrix.of fun k i ↦ ((σ i • E - A)⁻¹ *ᵥ (B *ᵥ Bdir.col i)) k :=
  rfl

@[simp, grind =]
theorem rationalKrylovRightBasis_apply [Fintype m] (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (σ : r → 𝕜) (Bdir : Matrix m r 𝕜) (k : n) (i : r) :
    rationalKrylovRightBasis E A B σ Bdir k i =
      ((σ i • E - A)⁻¹ *ᵥ (B *ᵥ Bdir.col i)) k :=
  rfl

/-- Applying `rationalKrylovRightBasis` to standard basis vector `Pi.single i 1` extracts the
`i`-th resolvent column. -/
theorem rationalKrylovRightBasis_mulVec_single [Fintype m] [Fintype r] [DecidableEq r]
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (σ : r → 𝕜) (Bdir : Matrix m r 𝕜) (i : r) :
    rationalKrylovRightBasis E A B σ Bdir *ᵥ Pi.single i 1 =
      (σ i • E - A)⁻¹ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
  ext k
  have hcol : Bdir *ᵥ Pi.single i 1 = Bdir.col i := by
    ext j; simp [mulVec_single]
  rw [mulVec_single_one, hcol]
  rfl

/-- When `σ i • E - A` is invertible, the `i`-th column of `rationalKrylovRightBasis` satisfies the
primal tangential linear system `(σ i • E - A) *ᵥ (V *ᵥ e_i) = B *ᵥ (Bdir *ᵥ e_i)`. -/
theorem mulVec_rationalKrylovRightBasis_single [Fintype m] [Fintype r] [DecidableEq r]
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (σ : r → 𝕜) (Bdir : Matrix m r 𝕜) (i : r)
    (hfull : IsUnit (σ i • E - A)) :
    (σ i • E - A) *ᵥ (rationalKrylovRightBasis E A B σ Bdir *ᵥ Pi.single i 1) =
      B *ᵥ (Bdir *ᵥ Pi.single i 1) := by
  rw [rationalKrylovRightBasis_mulVec_single, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hfull), one_mulVec]

/-- Rational Krylov left basis matrix `W` with `i`-th column
`(σ i • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ Cdir.col i)` associated with interpolation shifts `σ : r → 𝕜` and
left tangential directions `Cdir : Matrix p r 𝕜`. -/
noncomputable def rationalKrylovLeftBasis [Fintype p] (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜)
    (σ : r → 𝕜) (Cdir : Matrix p r 𝕜) : Matrix n r 𝕜 :=
  rationalKrylovRightBasis Eᵀ Aᵀ Cᵀ σ Cdir

/-- Definitional equation for `Matrix.rationalKrylovLeftBasis`. -/
theorem rationalKrylovLeftBasis_def [Fintype p] (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜)
    (σ : r → 𝕜) (Cdir : Matrix p r 𝕜) :
    rationalKrylovLeftBasis E A C σ Cdir = rationalKrylovRightBasis Eᵀ Aᵀ Cᵀ σ Cdir :=
  rfl

@[simp, grind =]
theorem rationalKrylovLeftBasis_apply [Fintype p] (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜)
    (σ : r → 𝕜) (Cdir : Matrix p r 𝕜) (k : n) (i : r) :
    rationalKrylovLeftBasis E A C σ Cdir k i =
      ((σ i • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ Cdir.col i)) k :=
  rfl

/-- Applying `rationalKrylovLeftBasis` to `Pi.single i 1` extracts the `i`-th dual resolvent
column. -/
theorem rationalKrylovLeftBasis_mulVec_single [Fintype p] [Fintype r] [DecidableEq r]
    (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜) (σ : r → 𝕜) (Cdir : Matrix p r 𝕜) (i : r) :
    rationalKrylovLeftBasis E A C σ Cdir *ᵥ Pi.single i 1 =
      (σ i • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1)) :=
  rationalKrylovRightBasis_mulVec_single Eᵀ Aᵀ Cᵀ σ Cdir i

/-- When `σ i • E - A` is invertible, the `i`-th column of `rationalKrylovLeftBasis` satisfies the
dual tangential linear system `(σ i • Eᵀ - Aᵀ) *ᵥ (W *ᵥ e_i) = Cᵀ *ᵥ (Cdir *ᵥ e_i)`. -/
theorem mulVec_rationalKrylovLeftBasis_single [Fintype p] [Fintype r] [DecidableEq r]
    (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜) (σ : r → 𝕜) (Cdir : Matrix p r 𝕜) (i : r)
    (hfull : IsUnit (σ i • E - A)) :
    (σ i • Eᵀ - Aᵀ) *ᵥ (rationalKrylovLeftBasis E A C σ Cdir *ᵥ Pi.single i 1) =
      Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1) := by
  have hfullT : IsUnit (σ i • Eᵀ - Aᵀ) := by
    rw [← transpose_smul, ← transpose_sub]
    exact isUnit_transpose_of_isUnit hfull
  exact mulVec_rationalKrylovRightBasis_single Eᵀ Aᵀ Cᵀ σ Cdir i hfullT

end RationalKrylovBases

section ShiftedReducedMatrices

variable {n m p r 𝕜 : Type*} [CommRing 𝕜]

/-- Mayo--Antoulas / Gugercin--Stykel--Wyatt feedthrough-shifted reduced state matrix
`Â = Wᵀ * A * V + Cdirᵀ * ΔD * Bdir` associated with feedthrough shift `ΔD = D_r - D`. -/
def feedthroughRedA [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) : Matrix r r 𝕜 :=
  Wᵀ * A * V + Cdirᵀ * ΔD * Bdir

/-- Definitional equation for `Matrix.feedthroughRedA`. -/
theorem feedthroughRedA_def [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) :
    feedthroughRedA A V W Bdir Cdir ΔD = Wᵀ * A * V + Cdirᵀ * ΔD * Bdir :=
  rfl

@[simp, grind =]
theorem feedthroughRedA_apply [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) (i j : r) :
    feedthroughRedA A V W Bdir Cdir ΔD i j =
      (Wᵀ * A * V) i j + (Cdirᵀ * ΔD * Bdir) i j :=
  rfl

@[simp, grind =]
theorem feedthroughRedA_zero [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜) :
    feedthroughRedA A V W Bdir Cdir (0 : Matrix p m 𝕜) = Wᵀ * A * V := by
  simp [feedthroughRedA_def]

/-- Transpose duality for `Matrix.feedthroughRedA`. -/
theorem transpose_feedthroughRedA [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) :
    (feedthroughRedA A V W Bdir Cdir ΔD)ᵀ = feedthroughRedA Aᵀ W V Cdir Bdir ΔDᵀ := by
  simp only [feedthroughRedA_def, transpose_add, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

/-- Mayo--Antoulas / Gugercin--Stykel--Wyatt feedthrough-shifted reduced input matrix
`B̂ = Wᵀ * B - Cdirᵀ * ΔD`. -/
def feedthroughRedB [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) : Matrix r m 𝕜 :=
  Wᵀ * B - Cdirᵀ * ΔD

/-- Definitional equation for `Matrix.feedthroughRedB`. -/
theorem feedthroughRedB_def [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜) :
    feedthroughRedB B W Cdir ΔD = Wᵀ * B - Cdirᵀ * ΔD :=
  rfl

@[simp, grind =]
theorem feedthroughRedB_apply [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜)
    (i : r) (j : m) :
    feedthroughRedB B W Cdir ΔD i j = (Wᵀ * B) i j - (Cdirᵀ * ΔD) i j :=
  rfl

@[simp, grind =]
theorem feedthroughRedB_zero [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜) :
    feedthroughRedB B W Cdir (0 : Matrix p m 𝕜) = Wᵀ * B := by
  simp [feedthroughRedB_def]

/-- Mayo--Antoulas / Gugercin--Stykel--Wyatt feedthrough-shifted reduced output matrix
`Ĉ = C * V - ΔD * Bdir`. -/
def feedthroughRedC [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜)
    (ΔD : Matrix p m 𝕜) : Matrix p r 𝕜 :=
  C * V - ΔD * Bdir

/-- Definitional equation for `Matrix.feedthroughRedC`. -/
theorem feedthroughRedC_def [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (ΔD : Matrix p m 𝕜) :
    feedthroughRedC C V Bdir ΔD = C * V - ΔD * Bdir :=
  rfl

@[simp, grind =]
theorem feedthroughRedC_apply [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (ΔD : Matrix p m 𝕜)
    (i : p) (j : r) :
    feedthroughRedC C V Bdir ΔD i j = (C * V) i j - (ΔD * Bdir) i j :=
  rfl

@[simp, grind =]
theorem feedthroughRedC_zero [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) :
    feedthroughRedC C V Bdir (0 : Matrix p m 𝕜) = C * V := by
  simp [feedthroughRedC_def]

/-- Transpose duality between `feedthroughRedB` and `feedthroughRedC`. -/
theorem transpose_feedthroughRedB [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜) :
    (feedthroughRedB B W Cdir ΔD)ᵀ = feedthroughRedC Bᵀ W Cdir ΔDᵀ := by
  simp only [feedthroughRedB_def, feedthroughRedC_def, transpose_sub, transpose_mul,
    transpose_transpose]

/-- Transpose duality between `feedthroughRedC` and `feedthroughRedB`. -/
theorem transpose_feedthroughRedC [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (ΔD : Matrix p m 𝕜) :
    (feedthroughRedC C V Bdir ΔD)ᵀ = feedthroughRedB Cᵀ V Bdir ΔDᵀ := by
  simp only [feedthroughRedB_def, feedthroughRedC_def, transpose_sub, transpose_mul]

end ShiftedReducedMatrices

end FeedthroughDefs

/-! ### 2. Auxiliary-Matrix Projection Invariance and Tangential Interpolation -/

section AuxiliaryProjectionInvariance

variable {n m p r 𝕜 : Type*} [CommRing 𝕜]

/-- **Auxiliary-matrix projection invariance for `Â`**: for any full-state matrices
`F : Matrix n m 𝕜` and `Fbar : Matrix n p 𝕜` satisfying `Fᵀ * V = Bdir` and `Wᵀ * Fbar = Cdirᵀ`,
the Petrov--Galerkin projection `Wᵀ * (A + Fbar * ΔD * Fᵀ) * V` equals `feedthroughRedA`,
independently of the choice of `F` and `Fbar`. -/
theorem feedthroughRedA_eq_proj_perturbation [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (ΔD : Matrix p m 𝕜) {F : Matrix n m 𝕜} {Fbar : Matrix n p 𝕜}
    (hF : Fᵀ * V = Bdir) (hFbar : Wᵀ * Fbar = Cdirᵀ) :
    Wᵀ * (A + Fbar * ΔD * Fᵀ) * V = feedthroughRedA A V W Bdir Cdir ΔD := by
  rw [feedthroughRedA_def, Matrix.mul_add, Matrix.add_mul]
  congr 1
  calc
    Wᵀ * (Fbar * ΔD * Fᵀ) * V
        = (Wᵀ * Fbar) * ΔD * (Fᵀ * V) := by simp only [Matrix.mul_assoc]
    _ = Cdirᵀ * ΔD * Bdir := by rw [hFbar, hF]

/-- **Auxiliary-matrix projection invariance for `B̂`**: whenever `Wᵀ * Fbar = Cdirᵀ`,
`Wᵀ * (B - Fbar * ΔD) = feedthroughRedB B W Cdir ΔD`. -/
theorem feedthroughRedB_eq_proj_perturbation [Fintype n] [Fintype p]
    (B : Matrix n m 𝕜) (W : Matrix n r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜)
    {Fbar : Matrix n p 𝕜} (hFbar : Wᵀ * Fbar = Cdirᵀ) :
    Wᵀ * (B - Fbar * ΔD) = feedthroughRedB B W Cdir ΔD := by
  rw [feedthroughRedB_def, Matrix.mul_sub, ← Matrix.mul_assoc, hFbar]

/-- **Auxiliary-matrix projection invariance for `Ĉ`**: whenever `Fᵀ * V = Bdir`,
`(C - ΔD * Fᵀ) * V = feedthroughRedC C V Bdir ΔD`. -/
theorem feedthroughRedC_eq_proj_perturbation [Fintype n] [Fintype m]
    (C : Matrix p n 𝕜) (V : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (ΔD : Matrix p m 𝕜)
    {F : Matrix n m 𝕜} (hF : Fᵀ * V = Bdir) :
    (C - ΔD * Fᵀ) * V = feedthroughRedC C V Bdir ΔD := by
  rw [feedthroughRedC_def, Matrix.sub_mul, Matrix.mul_assoc, hF]

/-- **Existence of auxiliary matrices `(F, Fbar)` from Gram invertibility**: when `Vᵀ * V` and
`Wᵀ * W` are invertible, `F := V * (Vᵀ * V)⁻¹ * Bdirᵀ` and `Fbar := W * (Wᵀ * W)⁻¹ * Cdirᵀ`
satisfy `Fᵀ * V = Bdir` and `Wᵀ * Fbar = Cdirᵀ`. -/
theorem exists_transpose_mul_eq_and_mul_eq [Fintype n] [Fintype r] [DecidableEq r]
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (hV : IsUnit (Vᵀ * V)) (hW : IsUnit (Wᵀ * W)) :
    let F : Matrix n m 𝕜 := V * (Vᵀ * V)⁻¹ * Bdirᵀ
    let Fbar : Matrix n p 𝕜 := W * (Wᵀ * W)⁻¹ * Cdirᵀ
    (Fᵀ * V = Bdir ∧ Wᵀ * Fbar = Cdirᵀ) ∧ ∃ F' Fbar', F'ᵀ * V = Bdir ∧ Wᵀ * Fbar' = Cdirᵀ := by
  intro F Fbar
  have hFV : Fᵀ * V = Bdir := by
    have hsymm : (Vᵀ * V)ᵀ = Vᵀ * V := by
      rw [transpose_mul, transpose_transpose]
    calc
      Fᵀ * V = Bdir * ((Vᵀ * V)ᵀ)⁻¹ * (Vᵀ * V) := by
        simp only [F, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
      _ = Bdir * ((Vᵀ * V)⁻¹ * (Vᵀ * V)) := by rw [hsymm, Matrix.mul_assoc]
      _ = Bdir := by
        rw [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hV), Matrix.mul_one]
  have hWFbar : Wᵀ * Fbar = Cdirᵀ := by
    calc
      Wᵀ * Fbar = (Wᵀ * W) * ((Wᵀ * W)⁻¹ * Cdirᵀ) := by
        simp only [Fbar, Matrix.mul_assoc]
      _ = Cdirᵀ := mul_inv_cancel_left_of_isUnit hW Cdirᵀ
  exact ⟨⟨hFV, hWFbar⟩, ⟨F, Fbar, hFV, hWFbar⟩⟩

end AuxiliaryProjectionInvariance

section FeedthroughTangentialInterpolation

section ResolventSingle

variable {n m p r 𝕜 : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
  [DecidableEq r] [CommRing 𝕜]

/-- **Mayo--Antoulas reduced resolvent coordinate identity**: if `(s • E - A) *ᵥ (V *ᵥ e_i) =
B *ᵥ (Bdir *ᵥ e_i)` and `s • E_r - Â` is invertible (for an arbitrary test basis `W`), then
`(s • E_r - Â)⁻¹ *ᵥ (B̂ *ᵥ (Bdir *ᵥ e_i)) = e_i`. -/
theorem feedthrough_resolvent_eq_single
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (V W : Matrix n r 𝕜)
    (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)) :
    (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *ᵥ
        (feedthroughRedB B W Cdir ΔD *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      Pi.single i 1 := by
  have hlin : (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD) *ᵥ Pi.single i 1 =
      feedthroughRedB B W Cdir ΔD *ᵥ (Bdir *ᵥ Pi.single i 1) := by
    calc
      (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD) *ᵥ Pi.single i 1
          = (Wᵀ * ((s • E - A) * V) - (Cdirᵀ * ΔD) * Bdir) *ᵥ Pi.single i 1 := by
            rw [feedthroughRedA_def]
            have h1 : s • (Wᵀ * E * V) - (Wᵀ * A * V + Cdirᵀ * ΔD * Bdir) =
                Wᵀ * ((s • E - A) * V) - (Cdirᵀ * ΔD) * Bdir := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.mul_assoc, sub_add_eq_sub_sub]
            rw [h1]
      _ = Wᵀ *ᵥ ((s • E - A) *ᵥ (V *ᵥ Pi.single i 1)) -
            (Cdirᵀ * ΔD) *ᵥ (Bdir *ᵥ Pi.single i 1) := by
            simp only [sub_mulVec, mulVec_mulVec]
      _ = Wᵀ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1)) -
            (Cdirᵀ * ΔD) *ᵥ (Bdir *ᵥ Pi.single i 1) := by rw [hVcol]
      _ = feedthroughRedB B W Cdir ΔD *ᵥ (Bdir *ᵥ Pi.single i 1) := by
            rw [feedthroughRedB_def, sub_mulVec, mulVec_mulVec]
  rw [← hlin]
  exact inv_mulVec_cancel_of_isUnit hred (Pi.single i 1)

/-- **Mayo--Antoulas dual reduced resolvent coordinate identity**: if `(s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ e_i)
= Cᵀ *ᵥ (Cdir *ᵥ e_i)` and `s • E_r - Â` is invertible (for an arbitrary trial basis `V`), then
`(s • E_rᵀ - Âᵀ)⁻¹ *ᵥ (Ĉᵀ *ᵥ (Cdir *ᵥ e_i)) = e_i`. -/
theorem feedthrough_dual_resolvent_eq_single
    (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜) (V W : Matrix n r 𝕜)
    (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜) (ΔD : Matrix p m 𝕜)
    (s : 𝕜) (i : r)
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)) :
    (s • (Wᵀ * E * V)ᵀ - (feedthroughRedA A V W Bdir Cdir ΔD)ᵀ)⁻¹ *ᵥ
        ((feedthroughRedC C V Bdir ΔD)ᵀ *ᵥ (Cdir *ᵥ Pi.single i 1)) =
      Pi.single i 1 := by
  have hE : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hredT : IsUnit (s • (Vᵀ * Eᵀ * W) - feedthroughRedA Aᵀ W V Cdir Bdir ΔDᵀ) := by
    have hEq : s • (Vᵀ * Eᵀ * W) - feedthroughRedA Aᵀ W V Cdir Bdir ΔDᵀ =
        (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)ᵀ := by
      rw [hE, ← transpose_feedthroughRedA, ← transpose_smul, ← transpose_sub]
    rw [hEq]
    exact isUnit_transpose_of_isUnit hred
  have h := feedthrough_resolvent_eq_single Eᵀ Aᵀ Cᵀ W V Cdir Bdir ΔDᵀ s i hWcol hredT
  rwa [hE, ← transpose_feedthroughRedA, ← transpose_feedthroughRedC] at h

end ResolventSingle

section RightAndLeftInterp

variable {n m p r 𝕜 : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing 𝕜]

/-- **Feedthrough-preserving right tangential interpolation**: for any prescribed reduced
feedthrough `D_r` (`ΔD = D_r - D`) and arbitrary test basis `W`, if `(s • E - A) *ᵥ (V *ᵥ e_i) =
B *ᵥ b_i` (`b_i := Bdir *ᵥ e_i`) and both `s • E - A` and `s • E_r - Â` are invertible, then
`H_r(s) *ᵥ b_i = H(s) *ᵥ b_i`. -/
theorem pencilTransferWithFeedthrough_right_tangential_interp
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))) :
    pencilTransferWithFeedthrough (Wᵀ * E * V)
        (feedthroughRedA A V W Bdir Cdir (D_r - D))
        (feedthroughRedB B W Cdir (D_r - D))
        (feedthroughRedC C V Bdir (D_r - D)) D_r s *ᵥ (Bdir *ᵥ Pi.single i 1) =
      pencilTransferWithFeedthrough E A B C D s *ᵥ (Bdir *ᵥ Pi.single i 1) := by
  have hres_red := feedthrough_resolvent_eq_single E A B V W Bdir Cdir (D_r - D) s i hVcol hred
  have hres_full : (s • E - A)⁻¹ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1)) = V *ᵥ Pi.single i 1 := by
    rw [← hVcol]
    exact inv_mulVec_cancel_of_isUnit hfull (V *ᵥ Pi.single i 1)
  rw [pencilTransferWithFeedthrough_eq_add, pencilTransferWithFeedthrough_eq_add,
    add_mulVec, add_mulVec]
  calc
    (feedthroughRedC C V Bdir (D_r - D) *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *
          feedthroughRedB B W Cdir (D_r - D)) *ᵥ (Bdir *ᵥ Pi.single i 1) +
        D_r *ᵥ (Bdir *ᵥ Pi.single i 1)
        = feedthroughRedC C V Bdir (D_r - D) *ᵥ
            ((s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *ᵥ
              (feedthroughRedB B W Cdir (D_r - D) *ᵥ (Bdir *ᵥ Pi.single i 1))) +
            D_r *ᵥ (Bdir *ᵥ Pi.single i 1) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = feedthroughRedC C V Bdir (D_r - D) *ᵥ Pi.single i 1 +
          D_r *ᵥ (Bdir *ᵥ Pi.single i 1) := by rw [hres_red]
    _ = C *ᵥ (V *ᵥ Pi.single i 1) - (D_r - D) *ᵥ (Bdir *ᵥ Pi.single i 1) +
          D_r *ᵥ (Bdir *ᵥ Pi.single i 1) := by
          simp only [feedthroughRedC_def, sub_mulVec, mulVec_mulVec]
    _ = C *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1))) +
          D *ᵥ (Bdir *ᵥ Pi.single i 1) := by
          rw [hres_full, sub_mulVec]
          abel
    _ = (C * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1) +
          D *ᵥ (Bdir *ᵥ Pi.single i 1) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]

/-- **Feedthrough-preserving left tangential interpolation**: for any prescribed reduced
feedthrough `D_r` and arbitrary trial basis `V`, if `(s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ e_i) = Cᵀ *ᵥ c_i`
(`c_i := Cdir *ᵥ e_i`) and both `s • E - A` and `s • E_r - Â` are invertible, then
`c_i ᵥ* H_r(s) = c_i ᵥ* H(s)`. -/
theorem pencilTransferWithFeedthrough_left_tangential_interp
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))) :
    (Cdir *ᵥ Pi.single i 1) ᵥ* pencilTransferWithFeedthrough (Wᵀ * E * V)
        (feedthroughRedA A V W Bdir Cdir (D_r - D))
        (feedthroughRedB B W Cdir (D_r - D))
        (feedthroughRedC C V Bdir (D_r - D)) D_r s =
      (Cdir *ᵥ Pi.single i 1) ᵥ* pencilTransferWithFeedthrough E A B C D s := by
  have hfullT : IsUnit (s • Eᵀ - Aᵀ) := by
    rw [← transpose_smul, ← transpose_sub]
    exact isUnit_transpose_of_isUnit hfull
  have hE : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hΔD : D_rᵀ - Dᵀ = (D_r - D)ᵀ := (transpose_sub D_r D).symm
  have hredT : IsUnit (s • (Vᵀ * Eᵀ * W) - feedthroughRedA Aᵀ W V Cdir Bdir (D_rᵀ - Dᵀ)) := by
    have hEq : s • (Vᵀ * Eᵀ * W) - feedthroughRedA Aᵀ W V Cdir Bdir (D_rᵀ - Dᵀ) =
        (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))ᵀ := by
      rw [hE, hΔD, ← transpose_feedthroughRedA, ← transpose_smul, ← transpose_sub]
    rw [hEq]
    exact isUnit_transpose_of_isUnit hred
  have hR := pencilTransferWithFeedthrough_right_tangential_interp
    Eᵀ Aᵀ Cᵀ Bᵀ Dᵀ D_rᵀ W V Cdir Bdir s i hWcol hfullT hredT
  rw [← mulVec_transpose, ← mulVec_transpose, transpose_pencilTransferWithFeedthrough,
    transpose_pencilTransferWithFeedthrough, transpose_feedthroughRedA,
    transpose_feedthroughRedB, transpose_feedthroughRedC, ← hE, ← hΔD]
  exact hR

/-- **Feedthrough-preserving bitangential value interpolation**: when `(s • E - A) *ᵥ (V *ᵥ e_i)
= B *ᵥ b_i` (or `(s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ e_i) = Cᵀ *ᵥ c_i`), the scalar bitangential evaluation
`c_i ⬝ᵥ (H_r(s) *ᵥ b_i)` matches `c_i ⬝ᵥ (H(s) *ᵥ b_i)`. -/
theorem pencilTransferWithFeedthrough_bitangential_interp
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))) :
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (pencilTransferWithFeedthrough (Wᵀ * E * V)
          (feedthroughRedA A V W Bdir Cdir (D_r - D))
          (feedthroughRedB B W Cdir (D_r - D))
          (feedthroughRedC C V Bdir (D_r - D)) D_r s *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (pencilTransferWithFeedthrough E A B C D s *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
  rw [pencilTransferWithFeedthrough_right_tangential_interp
    E A B C D D_r V W Bdir Cdir s i hVcol hfull hred]

/-- **Feedthrough-preserving Hermite bitangential resolvent-product interpolation**: when both
primal and dual column equations hold at `(s, i)`, the bitangential resolvent product
`c_i ⬝ᵥ ((Ĉ * (s • E_r - Â)⁻¹ * E_r * (s • E_r - Â)⁻¹ * B̂) *ᵥ b_i)` equals both
`(Pi.single i 1) ⬝ᵥ (E_r *ᵥ Pi.single i 1)` and the full-order resolvent product
`c_i ⬝ᵥ ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ b_i)` for any feedthrough shift `ΔD`. -/
theorem pencilTransferWithFeedthrough_hermite_interp
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (ΔD : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)) :
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((feedthroughRedC C V Bdir ΔD *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
          (Wᵀ * E * V) *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
          feedthroughRedB B W Cdir ΔD) *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
  have hresR := feedthrough_resolvent_eq_single E A B V W Bdir Cdir ΔD s i hVcol hred
  have hresL := feedthrough_dual_resolvent_eq_single E A C V W Bdir Cdir ΔD s i hWcol hred
  have hfullR : (s • E - A)⁻¹ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1)) = V *ᵥ Pi.single i 1 := by
    rw [← hVcol]
    exact inv_mulVec_cancel_of_isUnit hfull (V *ᵥ Pi.single i 1)
  have hfullT : IsUnit (s • Eᵀ - Aᵀ) := by
    rw [← transpose_smul, ← transpose_sub]
    exact isUnit_transpose_of_isUnit hfull
  have hfullL : (s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1)) = W *ᵥ Pi.single i 1 := by
    rw [← hWcol]
    exact inv_mulVec_cancel_of_isUnit hfullT (W *ᵥ Pi.single i 1)
  have hred_lhs :
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((feedthroughRedC C V Bdir ΔD *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
          (Wᵀ * E * V) *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
          feedthroughRedB B W Cdir ΔD) *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      Pi.single i 1 ⬝ᵥ ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by
    calc
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
          ((feedthroughRedC C V Bdir ΔD *
            (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
            (Wᵀ * E * V) *
            (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *
            feedthroughRedB B W Cdir ΔD) *ᵥ (Bdir *ᵥ Pi.single i 1))
          = (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
              ((feedthroughRedC C V Bdir ΔD *
                (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹) *ᵥ
                ((Wᵀ * E * V) *ᵥ
                  ((s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹ *ᵥ
                    (feedthroughRedB B W Cdir ΔD *ᵥ (Bdir *ᵥ Pi.single i 1))))) := by
              simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (((feedthroughRedC C V Bdir ΔD *
              (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir ΔD)⁻¹)ᵀ *ᵥ
              (Cdir *ᵥ Pi.single i 1))) ⬝ᵥ ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by
              rw [hresR, dotProduct_mulVec, ← mulVec_transpose]
      _ = ((s • (Wᵀ * E * V)ᵀ - (feedthroughRedA A V W Bdir Cdir ΔD)ᵀ)⁻¹ *ᵥ
              ((feedthroughRedC C V Bdir ΔD)ᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))) ⬝ᵥ
            ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by
              rw [transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_smul,
                ← mulVec_mulVec]
      _ = Pi.single i 1 ⬝ᵥ ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by rw [hresL]
  have hfull_rhs :
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      Pi.single i 1 ⬝ᵥ ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by
    calc
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
          ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1))
          = (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
              ((C * (s • E - A)⁻¹) *ᵥ
                (E *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ (Bdir *ᵥ Pi.single i 1))))) := by
              simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (((C * (s • E - A)⁻¹)ᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))) ⬝ᵥ
            (E *ᵥ (V *ᵥ Pi.single i 1)) := by
              rw [hfullR, dotProduct_mulVec, ← mulVec_transpose]
      _ = ((s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))) ⬝ᵥ
            (E *ᵥ (V *ᵥ Pi.single i 1)) := by
              rw [transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_smul,
                ← mulVec_mulVec]
      _ = (W *ᵥ Pi.single i 1) ⬝ᵥ (E *ᵥ (V *ᵥ Pi.single i 1)) := by rw [hfullL]
      _ = Pi.single i 1 ⬝ᵥ ((Wᵀ * E * V) *ᵥ Pi.single i 1) := by
              rw [← vecMul_transpose W, ← dotProduct_mulVec]
              simp only [Matrix.mul_assoc, mulVec_mulVec]
  exact hred_lhs.trans hfull_rhs.symm

/-! #### Zero-Full-Feedthrough (`D = 0`) Specializations -/

/-- Right tangential interpolation when the full-order descriptor pencil has zero feedthrough
(`D = 0`) and the reduced model has prescribed feedthrough `D_r`. -/
theorem pencilTransfer_right_tangential_interp_feedthrough
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)) :
    pencilTransferWithFeedthrough (Wᵀ * E * V)
        (feedthroughRedA A V W Bdir Cdir D_r)
        (feedthroughRedB B W Cdir D_r)
        (feedthroughRedC C V Bdir D_r) D_r s *ᵥ (Bdir *ᵥ Pi.single i 1) =
      pencilTransfer E A B C s *ᵥ (Bdir *ᵥ Pi.single i 1) := by
  simpa only [sub_zero, pencilTransferWithFeedthrough_zero_feedthrough] using
    pencilTransferWithFeedthrough_right_tangential_interp
      E A B C 0 D_r V W Bdir Cdir s i hVcol hfull (by simpa only [sub_zero] using hred)

/-- Left tangential interpolation when `D = 0` and the reduced model has feedthrough `D_r`. -/
theorem pencilTransfer_left_tangential_interp_feedthrough
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)) :
    (Cdir *ᵥ Pi.single i 1) ᵥ* pencilTransferWithFeedthrough (Wᵀ * E * V)
        (feedthroughRedA A V W Bdir Cdir D_r)
        (feedthroughRedB B W Cdir D_r)
        (feedthroughRedC C V Bdir D_r) D_r s =
      (Cdir *ᵥ Pi.single i 1) ᵥ* pencilTransfer E A B C s := by
  simpa only [sub_zero, pencilTransferWithFeedthrough_zero_feedthrough] using
    pencilTransferWithFeedthrough_left_tangential_interp
      E A B C 0 D_r V W Bdir Cdir s i hWcol hfull (by simpa only [sub_zero] using hred)

/-- Bitangential value interpolation when `D = 0` and the reduced model has feedthrough `D_r`. -/
theorem pencilTransfer_bitangential_interp_feedthrough
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)) :
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (pencilTransferWithFeedthrough (Wᵀ * E * V)
          (feedthroughRedA A V W Bdir Cdir D_r)
          (feedthroughRedB B W Cdir D_r)
          (feedthroughRedC C V Bdir D_r) D_r s *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ (pencilTransfer E A B C s *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
  rw [pencilTransfer_right_tangential_interp_feedthrough
    E A B C D_r V W Bdir Cdir s i hVcol hfull hred]

/-- Hermite bitangential resolvent-product interpolation specialized to `D = 0` (`ΔD = D_r`). -/
theorem pencilTransfer_hermite_interp_feedthrough
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D_r : Matrix p m 𝕜)
    (V W : Matrix n r 𝕜) (Bdir : Matrix m r 𝕜) (Cdir : Matrix p r 𝕜)
    (s : 𝕜) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)) :
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((feedthroughRedC C V Bdir D_r *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)⁻¹ *
          (Wᵀ * E * V) *
          (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir D_r)⁻¹ *
          feedthroughRedB B W Cdir D_r) *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1)) :=
  pencilTransferWithFeedthrough_hermite_interp E A B C D_r V W Bdir Cdir s i hVcol hWcol hfull hred

end RightAndLeftInterp

section ComplexDerivInterp

open scoped Matrix.Norms.Frobenius

/-- Complex Fréchet derivative of `Matrix.pencilTransferWithFeedthrough` at any regular point `s`:
adding the constant feedthrough `D` leaves the derivative equal to
`-(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)`. -/
theorem hasDerivAt_pencilTransferWithFeedthrough {n m p : Type*}
    [Fintype n] [DecidableEq n] [Finite m] [Finite p]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D : Matrix p m ℂ)
    {s : ℂ} (hs : IsUnit (s • E - A)) :
    HasDerivAt (pencilTransferWithFeedthrough E A B C D)
      (-(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)) s := by
  have _ : Fintype m := Fintype.ofFinite m
  have _ : Fintype p := Fintype.ofFinite p
  have hfun : pencilTransferWithFeedthrough E A B C D =
      fun z : ℂ ↦ pencilTransfer E A B C z + D := by
    ext z i j; rfl
  rw [hfun]
  exact (hasDerivAt_pencilTransfer E A B C hs).add_const D

/-- **Complex Hermite derivative interpolation with feedthrough**: over `ℂ`, when both primal and
dual column equations hold at `(s, i)` and both `s • E - A` and `s • E_r - Â` are invertible,
`c_i ⬝ᵥ (deriv H_r s *ᵥ b_i) = c_i ⬝ᵥ (deriv H s *ᵥ b_i)`. -/
theorem deriv_pencilTransferWithFeedthrough_hermite_interp {n m p r : Type*}
    [Fintype n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq n] [DecidableEq r]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D D_r : Matrix p m ℂ)
    (V W : Matrix n r ℂ) (Bdir : Matrix m r ℂ) (Cdir : Matrix p r ℂ)
    (s : ℂ) (i : r)
    (hVcol : (s • E - A) *ᵥ (V *ᵥ Pi.single i 1) = B *ᵥ (Bdir *ᵥ Pi.single i 1))
    (hWcol : (s • Eᵀ - Aᵀ) *ᵥ (W *ᵥ Pi.single i 1) = Cᵀ *ᵥ (Cdir *ᵥ Pi.single i 1))
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))) :
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (deriv (pencilTransferWithFeedthrough (Wᵀ * E * V)
          (feedthroughRedA A V W Bdir Cdir (D_r - D))
          (feedthroughRedB B W Cdir (D_r - D))
          (feedthroughRedC C V Bdir (D_r - D)) D_r) s *ᵥ (Bdir *ᵥ Pi.single i 1)) =
      (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (deriv (pencilTransferWithFeedthrough E A B C D) s *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
  have hder_full := (hasDerivAt_pencilTransferWithFeedthrough E A B C D hfull).deriv
  have hder_red := (hasDerivAt_pencilTransferWithFeedthrough (Wᵀ * E * V)
    (feedthroughRedA A V W Bdir Cdir (D_r - D))
    (feedthroughRedB B W Cdir (D_r - D))
    (feedthroughRedC C V Bdir (D_r - D)) D_r hred).deriv
  have hherm := pencilTransferWithFeedthrough_hermite_interp
    E A B C (D_r - D) V W Bdir Cdir s i hVcol hWcol hfull hred
  calc
    (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
        (deriv (pencilTransferWithFeedthrough (Wᵀ * E * V)
          (feedthroughRedA A V W Bdir Cdir (D_r - D))
          (feedthroughRedB B W Cdir (D_r - D))
          (feedthroughRedC C V Bdir (D_r - D)) D_r) s *ᵥ (Bdir *ᵥ Pi.single i 1))
        = (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
            ((-(feedthroughRedC C V Bdir (D_r - D) *
              (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *
              (Wᵀ * E * V) *
              (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *
              feedthroughRedB B W Cdir (D_r - D))) *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
          exact congrArg (fun M ↦ (Cdir *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ (Bdir *ᵥ Pi.single i 1)))
            hder_red
    _ = -((Cdir *ᵥ Pi.single i 1) ⬝ᵥ
            ((feedthroughRedC C V Bdir (D_r - D) *
              (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *
              (Wᵀ * E * V) *
              (s • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D))⁻¹ *
              feedthroughRedB B W Cdir (D_r - D)) *ᵥ (Bdir *ᵥ Pi.single i 1))) := by
          rw [neg_mulVec, dotProduct_neg]
    _ = -((Cdir *ᵥ Pi.single i 1) ⬝ᵥ
            ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ (Bdir *ᵥ Pi.single i 1))) := by
          rw [hherm]
    _ = (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
            ((-(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)) *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
          rw [neg_mulVec, dotProduct_neg]
    _ = (Cdir *ᵥ Pi.single i 1) ⬝ᵥ
          (deriv (pencilTransferWithFeedthrough E A B C D) s *ᵥ (Bdir *ᵥ Pi.single i 1)) := by
          exact congrArg (fun M ↦ (Cdir *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ (Bdir *ᵥ Pi.single i 1)))
            hder_full.symm

end ComplexDerivInterp

end FeedthroughTangentialInterpolation

/-! ### 3. Semi-Explicit Index-1 and Saddle-Point Index-2 Schur Realizations -/

section SemiExplicitIndex1

variable {n₁ n₂ m p 𝕜 : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
  [CommRing 𝕜]

/-- **Semi-explicit index-1 Schur invertibility criterion**: for the block pencil
`E = fromBlocks E₁₁ 0 0 0` and `A = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` with `IsUnit A₂₂`, `s • E - A` is a
unit if and only if the Schur-complement state pencil `s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)` is a
unit. -/
theorem isUnit_fromBlocks_semiExplicit_iff
    (E₁₁ A₁₁ : Matrix n₁ n₁ 𝕜) (A₁₂ : Matrix n₁ n₂ 𝕜) (A₂₁ : Matrix n₂ n₁ 𝕜)
    (A₂₂ : Matrix n₂ n₂ 𝕜) (s : 𝕜) (hA₂₂ : IsUnit A₂₂) :
    IsUnit (s • fromBlocks E₁₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ↔
      IsUnit (s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)) := by
  have hnegA₂₂ : IsUnit (-A₂₂) := hA₂₂.neg
  cases hnegA₂₂.nonempty_invertible
  have hinv : (⅟(-A₂₂) : Matrix n₂ n₂ 𝕜) = -A₂₂⁻¹ := by
    rw [invOf_eq_nonsing_inv, neg_nonsing_inv hA₂₂]
  have hblock :
      s • fromBlocks E₁₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ =
      fromBlocks (s • E₁₁ - A₁₁) (-A₁₂) (-A₂₁) (-A₂₂) := by
    rw [fromBlocks_smul, smul_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hschur :
      (s • E₁₁ - A₁₁) - (-A₁₂) * ⅟(-A₂₂) * (-A₂₁) =
        s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) := by
    rw [hinv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  rw [hblock, isUnit_fromBlocks_iff_of_invertible₂₂, hschur]

/-- **Semi-explicit index-1 Schur transfer-function decomposition**: for `E = fromBlocks E₁₁ 0 0 0`,
`A = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` with `IsUnit A₂₂`, `B = fromRows B₁ B₂`, and `C = fromCols C₁ C₂`,
whenever `s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)` is invertible, the descriptor transfer function
equals the strictly proper reduced-dimension transfer function plus constant feedthrough
`D_∞ = -C₂ * A₂₂⁻¹ * B₂`. -/
theorem pencilTransfer_semiExplicit_eq_pencilTransferWithFeedthrough
    (E₁₁ A₁₁ : Matrix n₁ n₁ 𝕜) (A₁₂ : Matrix n₁ n₂ 𝕜) (A₂₁ : Matrix n₂ n₁ 𝕜)
    (A₂₂ : Matrix n₂ n₂ 𝕜) (B₁ : Matrix n₁ m 𝕜) (B₂ : Matrix n₂ m 𝕜)
    (C₁ : Matrix p n₁ 𝕜) (C₂ : Matrix p n₂ 𝕜) (s : 𝕜)
    (hA₂₂ : IsUnit A₂₂)
    (hschur : IsUnit (s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁))) :
    pencilTransfer
        (fromBlocks E₁₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜))
        (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (fromRows B₁ B₂) (fromCols C₁ C₂) s =
      pencilTransferWithFeedthrough E₁₁ (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)
        (B₁ - A₁₂ * A₂₂⁻¹ * B₂) (C₁ - C₂ * A₂₂⁻¹ * A₂₁) (-(C₂ * A₂₂⁻¹ * B₂)) s := by
  have hnegA₂₂ : IsUnit (-A₂₂) := hA₂₂.neg
  cases hnegA₂₂.nonempty_invertible
  have hinv₂₂ : (⅟(-A₂₂) : Matrix n₂ n₂ 𝕜) = -A₂₂⁻¹ := by
    rw [invOf_eq_nonsing_inv, neg_nonsing_inv hA₂₂]
  have hschur_eq :
      (s • E₁₁ - A₁₁) - (-A₁₂) * ⅟(-A₂₂) * (-A₂₁) =
        s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) := by
    rw [hinv₂₂]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  have hschur' : IsUnit ((s • E₁₁ - A₁₁) - (-A₁₂) * ⅟(-A₂₂) * (-A₂₁)) := by
    rwa [hschur_eq]
  cases hschur'.nonempty_invertible
  let M := fromBlocks (s • E₁₁ - A₁₁) (-A₁₂) (-A₂₁) (-A₂₂)
  let instM : Invertible M := fromBlocks₂₂Invertible (s • E₁₁ - A₁₁) (-A₁₂) (-A₂₁) (-A₂₂)
  have hblock :
      s • fromBlocks E₁₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ = M := by
    rw [fromBlocks_smul, smul_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [M, sub_eq_add_neg]
  let Rsp := (s • E₁₁ - (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁))⁻¹
  have hinv_schur : (⅟((s • E₁₁ - A₁₁) - (-A₁₂) * ⅟(-A₂₂) * (-A₂₁)) : Matrix n₁ n₁ 𝕜) = Rsp := by
    rw [invOf_eq_nonsing_inv, hschur_eq]
  have hMinv :
      M⁻¹ = fromBlocks Rsp (-(Rsp * A₁₂ * A₂₂⁻¹))
        (-(A₂₂⁻¹ * A₂₁ * Rsp))
        (-A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * Rsp * A₁₂ * A₂₂⁻¹) := by
    rw [← invOf_eq_nonsing_inv (A := M),
      invOf_fromBlocks₂₂_eq (s • E₁₁ - A₁₁) (-A₁₂) (-A₂₁) (-A₂₂), hinv_schur, hinv₂₂]
    congr 1 <;> simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [pencilTransfer_def, pencilTransferWithFeedthrough_eq_add, hblock, hMinv,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  change (C₁ * Rsp + C₂ * -(A₂₂⁻¹ * A₂₁ * Rsp)) * B₁ +
      (C₁ * -(Rsp * A₁₂ * A₂₂⁻¹) + C₂ * (-A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * Rsp * A₁₂ * A₂₂⁻¹)) * B₂ =
    (C₁ - C₂ * A₂₂⁻¹ * A₂₁) * Rsp * (B₁ - A₁₂ * A₂₂⁻¹ * B₂) + -(C₂ * A₂₂⁻¹ * B₂)
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end SemiExplicitIndex1

section SaddlePointIndex2

variable {n₁ n₂ m p 𝕜 : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
  [CommRing 𝕜]

/-- Explicit block resolvent `(s • E - A)⁻¹` for a saddle-point index-2 descriptor pencil
`E = fromBlocks S 0 0 0`, `A = fromBlocks 0 (-M) Mᵀ 0` at a scalar unit `s : 𝕜ˣ` (`sInv = ↑s⁻¹`),
with Schur Gram matrix `K_S := Mᵀ * S⁻¹ * M`:
`fromBlocks (sInv • (S⁻¹ - S⁻¹ * M * K_S⁻¹ * Mᵀ * S⁻¹)) (-(S⁻¹ * M * K_S⁻¹))
  (K_S⁻¹ * Mᵀ * S⁻¹) (s • K_S⁻¹)`. -/
noncomputable def saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (s sInv : 𝕜) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) 𝕜 :=
  let K_S := Mᵀ * S⁻¹ * M
  fromBlocks
    (sInv • (S⁻¹ - S⁻¹ * M * K_S⁻¹ * Mᵀ * S⁻¹))
    (-(S⁻¹ * M * K_S⁻¹))
    (K_S⁻¹ * Mᵀ * S⁻¹)
    (s • K_S⁻¹)

/-- Definitional equation for `Matrix.saddlePointResolvent`. -/
theorem saddlePointResolvent_def (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s sInv : 𝕜) :
    saddlePointResolvent S M s sInv =
      fromBlocks
        (sInv • (S⁻¹ - S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹))
        (-(S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹))
        ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)
        (s • (Mᵀ * S⁻¹ * M)⁻¹) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s sInv : 𝕜) :
    (saddlePointResolvent S M s sInv).toBlocks₁₁ =
      sInv • (S⁻¹ - S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s sInv : 𝕜) :
    (saddlePointResolvent S M s sInv).toBlocks₁₂ = -(S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹) :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s sInv : 𝕜) :
    (saddlePointResolvent S M s sInv).toBlocks₂₁ = (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s sInv : 𝕜) :
    (saddlePointResolvent S M s sInv).toBlocks₂₂ = s • (Mᵀ * S⁻¹ * M)⁻¹ :=
  rfl

@[simp, grind =]
theorem saddlePointResolvent_apply_inl_inl (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (s sInv : 𝕜) (i j : n₁) :
    saddlePointResolvent S M s sInv (Sum.inl i) (Sum.inl j) =
      (sInv • (S⁻¹ - S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)) i j :=
  rfl

@[simp, grind =]
theorem saddlePointResolvent_apply_inl_inr (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (s sInv : 𝕜) (i : n₁) (j : n₂) :
    saddlePointResolvent S M s sInv (Sum.inl i) (Sum.inr j) =
      (-(S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹)) i j :=
  rfl

@[simp, grind =]
theorem saddlePointResolvent_apply_inr_inl (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (s sInv : 𝕜) (i : n₂) (j : n₁) :
    saddlePointResolvent S M s sInv (Sum.inr i) (Sum.inl j) =
      ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) i j :=
  rfl

@[simp, grind =]
theorem saddlePointResolvent_apply_inr_inr (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (s sInv : 𝕜) (i j : n₂) :
    saddlePointResolvent S M s sInv (Sum.inr i) (Sum.inr j) =
      (s • (Mᵀ * S⁻¹ * M)⁻¹) i j :=
  rfl

/-- Right-inverse identity `(s • E - A) * saddlePointResolvent S M s s⁻¹ = 1` for a saddle-point
index-2 pencil with invertible `S`, invertible `Mᵀ * S⁻¹ * M`, and unit `s`. -/
theorem mul_saddlePointResolvent (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s : 𝕜ˣ)
    (hS : IsUnit S) (hKS : IsUnit (Mᵀ * S⁻¹ * M)) :
    ((s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜)) *
      saddlePointResolvent S M (s : 𝕜) (↑s⁻¹ : 𝕜) = 1 := by
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS
  have hKS_det : IsUnit (Mᵀ * S⁻¹ * M).det := (isUnit_iff_isUnit_det _).1 hKS
  have hpencil :
      (s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜) =
      fromBlocks ((s : 𝕜) • S) M (-Mᵀ) 0 := by
    rw [fromBlocks_smul, smul_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [hpencil, saddlePointResolvent_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Matrix.mul_sub]
    have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    have h2 : S * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) =
        M * ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) := by
      calc
        S * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)
            = (S * S⁻¹) * (M * ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)) := by
              simp only [Matrix.mul_assoc]
        _ = M * ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) := by rw [h1, Matrix.one_mul]
    rw [h1, h2, sub_add_cancel]
  · rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
    have h1 : S * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹) = M * (Mᵀ * S⁻¹ * M)⁻¹ := by
      calc
        S * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹)
            = (S * S⁻¹) * (M * (Mᵀ * S⁻¹ * M)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M * (Mᵀ * S⁻¹ * M)⁻¹ := by
              rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]
    rw [h1, neg_add_cancel]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_sub]
    have h1 : Mᵀ * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) = Mᵀ * S⁻¹ := by
      calc
        Mᵀ * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)
            = ((Mᵀ * S⁻¹ * M) * (Mᵀ * S⁻¹ * M)⁻¹) * (Mᵀ * S⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = Mᵀ * S⁻¹ := by rw [Matrix.mul_nonsing_inv _ hKS_det, Matrix.one_mul]
    rw [h1, sub_self, neg_zero, smul_zero]
  · rw [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc
      Mᵀ * (S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹)
          = (Mᵀ * S⁻¹ * M) * (Mᵀ * S⁻¹ * M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.mul_nonsing_inv _ hKS_det

/-- Left-inverse identity `saddlePointResolvent S M s s⁻¹ * (s • E - A) = 1` for a saddle-point
index-2 pencil with invertible `S`, invertible `Mᵀ * S⁻¹ * M`, and unit `s`. -/
theorem saddlePointResolvent_mul (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s : 𝕜ˣ)
    (hS : IsUnit S) (hKS : IsUnit (Mᵀ * S⁻¹ * M)) :
    saddlePointResolvent S M (s : 𝕜) (↑s⁻¹ : 𝕜) *
      ((s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜)) = 1 := by
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS
  have hKS_det : IsUnit (Mᵀ * S⁻¹ * M).det := (isUnit_iff_isUnit_det _).1 hKS
  have hpencil :
      (s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜) =
      fromBlocks ((s : 𝕜) • S) M (-Mᵀ) 0 := by
    rw [fromBlocks_smul, smul_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [hpencil, saddlePointResolvent_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
    have h2 : S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * S =
        S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ := by
      rw [Matrix.mul_assoc _ S⁻¹ S, h1, Matrix.mul_one]
    rw [h1, h2, sub_add_cancel]
  · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.sub_mul]
    have h1 : S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * M = S⁻¹ * M := by
      calc
        S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * M
            = (S⁻¹ * M) * ((Mᵀ * S⁻¹ * M)⁻¹ * (Mᵀ * S⁻¹ * M)) := by
              simp only [Matrix.mul_assoc]
        _ = S⁻¹ * M := by rw [Matrix.nonsing_inv_mul _ hKS_det, Matrix.mul_one]
    rw [h1, sub_self, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← sub_eq_add_neg]
    have h1 : (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * S = (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ := by
      rw [Matrix.mul_assoc _ S⁻¹ S, Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one]
    rw [h1, sub_self]
  · rw [Matrix.mul_zero, add_zero]
    calc
      (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * M
          = (Mᵀ * S⁻¹ * M)⁻¹ * (Mᵀ * S⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ hKS_det

/-- **Invertibility of the saddle-point index-2 pencil**: when `IsUnit S` and
`IsUnit (Mᵀ * S⁻¹ * M)`, `s • fromBlocks S 0 0 0 - fromBlocks 0 (-M) Mᵀ 0` is a unit for every
scalar unit `s : 𝕜ˣ`. -/
theorem isUnit_saddlePointPencil (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s : 𝕜ˣ)
    (hS : IsUnit S) (hKS : IsUnit (Mᵀ * S⁻¹ * M)) :
    IsUnit ((s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
      fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜)) :=
  ⟨⟨_, saddlePointResolvent S M (s : 𝕜) (↑s⁻¹ : 𝕜),
    mul_saddlePointResolvent S M s hS hKS,
    saddlePointResolvent_mul S M s hS hKS⟩, rfl⟩

/-- **Explicit inverse of the saddle-point index-2 pencil**: `(s • E - A)⁻¹` equals
`saddlePointResolvent S M s s⁻¹`. -/
theorem inv_saddlePointPencil (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜) (s : 𝕜ˣ)
    (hS : IsUnit S) (hKS : IsUnit (Mᵀ * S⁻¹ * M)) :
    ((s : 𝕜) • fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜))⁻¹ =
      saddlePointResolvent S M (s : 𝕜) (↑s⁻¹ : 𝕜) :=
  Matrix.inv_eq_right_inv (mul_saddlePointResolvent S M s hS hKS)

/-- **Saddle-point index-2 Laurent transfer expansion**: for `E = fromBlocks S 0 0 0`,
`A = fromBlocks 0 (-M) Mᵀ 0`, `B = fromRows B₁ B₂`, and `C = fromCols C₁ C₂`, at every unit `s : 𝕜ˣ`
the descriptor transfer function splits into an `O(s⁻¹)` strictly proper part, a constant
feedthrough `C₂ * K_S⁻¹ * Mᵀ * S⁻¹ * B₁ - C₁ * S⁻¹ * M * K_S⁻¹ * B₂`, and a linear polynomial
term `s • (C₂ * K_S⁻¹ * B₂)`. -/
theorem pencilTransfer_saddlePoint_eq (S : Matrix n₁ n₁ 𝕜) (M : Matrix n₁ n₂ 𝕜)
    (B₁ : Matrix n₁ m 𝕜) (B₂ : Matrix n₂ m 𝕜)
    (C₁ : Matrix p n₁ 𝕜) (C₂ : Matrix p n₂ 𝕜) (s : 𝕜ˣ)
    (hS : IsUnit S) (hKS : IsUnit (Mᵀ * S⁻¹ * M)) :
    pencilTransfer
        (fromBlocks S (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜))
        (fromBlocks (0 : Matrix n₁ n₁ 𝕜) (-M) Mᵀ (0 : Matrix n₂ n₂ 𝕜))
        (fromRows B₁ B₂) (fromCols C₁ C₂) (s : 𝕜) =
      (↑s⁻¹ : 𝕜) • (C₁ * (S⁻¹ - S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) * B₁) +
        (C₂ * (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * B₁ - C₁ * S⁻¹ * M * (Mᵀ * S⁻¹ * M)⁻¹ * B₂) +
        (s : 𝕜) • (C₂ * (Mᵀ * S⁻¹ * M)⁻¹ * B₂) := by
  rw [pencilTransfer_def, inv_saddlePointPencil S M s hS hKS, saddlePointResolvent_def,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  let Kinv := (Mᵀ * S⁻¹ * M)⁻¹
  let PiS := S⁻¹ - S⁻¹ * M * Kinv * Mᵀ * S⁻¹
  change (C₁ * ((↑s⁻¹ : 𝕜) • PiS) + C₂ * (Kinv * Mᵀ * S⁻¹)) * B₁ +
      (C₁ * (-(S⁻¹ * M * Kinv)) + C₂ * ((s : 𝕜) • Kinv)) * B₂ =
    (↑s⁻¹ : 𝕜) • (C₁ * PiS * B₁) +
      (C₂ * Kinv * Mᵀ * S⁻¹ * B₁ - C₁ * S⁻¹ * M * Kinv * B₂) +
      (s : 𝕜) • (C₂ * Kinv * B₂)
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

end SaddlePointIndex2

/-! ### 4. Two-Dimensional MIMO Witness and Unshifted Feedthrough Sharpness -/

section Witnesses

private lemma isUnit_diagonal_fin_two_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_fin_two_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- **Positive `Fin 2` MIMO feedthrough-preserving witness** (reduced order `Fin 1`): for the
non-identity descriptor system `E = diagonal ![2, 1]`, `A = diagonal ![1, 3]`, `B = 1`, `C = 1`,
`D = 0` over `ℂ` at shift `σ₀ = 2` with directions `b₀ = ![1, 1]`, `c₀ = ![1, -1]` and nonzero
reduced feedthrough `D_r = diagonal ![1, 2]`:
1. Both full and Mayo--Antoulas shifted reduced pencils are invertible at `s = 2`, and the Gram
   matrices `Vᵀ * V` and `Wᵀ * W` are invertible.
2. Right tangential, left tangential, bitangential value, and complex Hermite derivative
   interpolation all hold simultaneously despite `D_r ≠ D`. -/
theorem feedthrough_tangential_hermite_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 3]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := 0
    let D_r : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
    let σ : Fin 1 → ℂ := ![2]
    let Bdir : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun j _ ↦ ![1, 1] j
    let Cdir : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun j _ ↦ ![1, -1] j
    let V := rationalKrylovRightBasis E A B σ Bdir
    let W := rationalKrylovLeftBasis E A C σ Cdir
    let E_r := Wᵀ * E * V
    let A_hat := feedthroughRedA A V W Bdir Cdir (D_r - D)
    let B_hat := feedthroughRedB B W Cdir (D_r - D)
    let C_hat := feedthroughRedC C V Bdir (D_r - D)
    D_r ≠ D ∧
      IsUnit (σ 0 • E - A) ∧
      IsUnit (σ 0 • E_r - A_hat) ∧
      IsUnit (Vᵀ * V) ∧
      IsUnit (Wᵀ * W) ∧
      pencilTransferWithFeedthrough E_r A_hat B_hat C_hat D_r (σ 0) *ᵥ (Bdir *ᵥ Pi.single 0 1) =
        pencilTransferWithFeedthrough E A B C D (σ 0) *ᵥ (Bdir *ᵥ Pi.single 0 1) ∧
      (Cdir *ᵥ Pi.single 0 1) ᵥ* pencilTransferWithFeedthrough E_r A_hat B_hat C_hat D_r (σ 0) =
        (Cdir *ᵥ Pi.single 0 1) ᵥ* pencilTransferWithFeedthrough E A B C D (σ 0) ∧
      (Cdir *ᵥ Pi.single 0 1) ⬝ᵥ
          (deriv (pencilTransferWithFeedthrough E_r A_hat B_hat C_hat D_r) (σ 0) *ᵥ
            (Bdir *ᵥ Pi.single 0 1)) =
        (Cdir *ᵥ Pi.single 0 1) ⬝ᵥ
          (deriv (pencilTransferWithFeedthrough E A B C D) (σ 0) *ᵥ
            (Bdir *ᵥ Pi.single 0 1)) := by
  intro E A B C D D_r σ Bdir Cdir V W E_r A_hat B_hat C_hat
  have hDr_ne : D_r ≠ D := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [D_r, D] at h00
  have hsE_eq : σ 0 • E - A = diagonal ![(3 : ℂ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A, σ] <;> norm_num
  have hfull : IsUnit (σ 0 • E - A) := by
    rw [hsE_eq]
    exact isUnit_diagonal_fin_two_complex (by norm_num) (by norm_num)
  have hsE_inv : (σ 0 • E - A)⁻¹ = diagonal ![(3 : ℂ)⁻¹, -1] := by
    rw [hsE_eq]
    simpa using inv_diagonal_fin_two_complex (a := 3) (b := -1) (by norm_num) (by norm_num)
  have hV_eq : V = Matrix.of fun k _ ↦ ![(3 : ℂ)⁻¹, -1] k := by
    ext k i
    rw [Subsingleton.elim i 0]
    change rationalKrylovRightBasis E A B σ Bdir k 0 = ![(3 : ℂ)⁻¹, -1] k
    rw [rationalKrylovRightBasis_apply, hsE_inv]
    fin_cases k <;> simp [B, Bdir, mulVec, dotProduct]
  have hW_eq : W = Matrix.of fun k _ ↦ ![(3 : ℂ)⁻¹, 1] k := by
    ext k i
    rw [Subsingleton.elim i 0]
    have hET : σ 0 • Eᵀ - Aᵀ = σ 0 • E - A := by simp [E, A]
    change rationalKrylovLeftBasis E A C σ Cdir k 0 = ![(3 : ℂ)⁻¹, 1] k
    rw [rationalKrylovLeftBasis_apply, hET, hsE_inv]
    fin_cases k <;> simp [C, Cdir, mulVec, dotProduct]
  have hVV : IsUnit (Vᵀ * V) := by
    have hEq : Vᵀ * V = Matrix.of fun _ _ ↦ (10 / 9 : ℂ) := by
      rw [hV_eq]; ext i j; fin_cases i; fin_cases j
      simp [Function.swap, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hEq, isUnit_iff_isUnit_det]; norm_num
  have hWW : IsUnit (Wᵀ * W) := by
    have hEq : Wᵀ * W = Matrix.of fun _ _ ↦ (10 / 9 : ℂ) := by
      rw [hW_eq]; ext i j; fin_cases i; fin_cases j
      simp [Function.swap, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hEq, isUnit_iff_isUnit_det]; norm_num
  have hred : IsUnit (σ 0 • E_r - A_hat) := by
    have hEq : σ 0 • E_r - A_hat = Matrix.of fun _ _ ↦ (7 / 3 : ℂ) := by
      change σ 0 • (Wᵀ * E * V) - feedthroughRedA A V W Bdir Cdir (D_r - D) = _
      rw [feedthroughRedA_def, hV_eq, hW_eq]
      ext i j; fin_cases i; fin_cases j
      simp [E, A, D_r, D, σ, Bdir, Cdir, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hEq, isUnit_iff_isUnit_det]; norm_num
  have hVcol := mulVec_rationalKrylovRightBasis_single E A B σ Bdir 0 hfull
  have hWcol := mulVec_rationalKrylovLeftBasis_single E A C σ Cdir 0 hfull
  refine ⟨hDr_ne, hfull, hred, hVV, hWW,
    pencilTransferWithFeedthrough_right_tangential_interp
      E A B C D D_r V W Bdir Cdir (σ 0) 0 hVcol hfull hred,
    pencilTransferWithFeedthrough_left_tangential_interp
      E A B C D D_r V W Bdir Cdir (σ 0) 0 hWcol hfull hred,
    deriv_pencilTransferWithFeedthrough_hermite_interp
      E A B C D D_r V W Bdir Cdir (σ 0) 0 hVcol hWcol hfull hred⟩

/-- **Negative `Fin 2` unshifted-feedthrough sharpness witness**: for the exact same descriptor
system, rational Krylov bases `(V, W)`, and nonzero reduced feedthrough `D_r = diagonal ![1, 2]` as
`Matrix.feedthrough_tangential_hermite_witness_fin_two`, appending `D_r` to the unshifted
Petrov--Galerkin matrices `(Wᵀ * E * V, Wᵀ * A * V, Wᵀ * B, C * V)` without the Mayo--Antoulas
compensation shifts breaks tangential interpolation at `σ 0 = 2`, even though both full and
unshifted reduced pencils are invertible. -/
theorem unshifted_feedthrough_interp_fails_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 3]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := 0
    let D_r : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
    let σ : Fin 1 → ℂ := ![2]
    let Bdir : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun j _ ↦ ![1, 1] j
    let Cdir : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun j _ ↦ ![1, -1] j
    let V := rationalKrylovRightBasis E A B σ Bdir
    let W := rationalKrylovLeftBasis E A C σ Cdir
    IsUnit (σ 0 • E - A) ∧
      IsUnit (σ 0 • (Wᵀ * E * V) - Wᵀ * A * V) ∧
      pencilTransferWithFeedthrough (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) D_r (σ 0) *ᵥ
          (Bdir *ᵥ Pi.single 0 1) ≠
        pencilTransferWithFeedthrough E A B C D (σ 0) *ᵥ (Bdir *ᵥ Pi.single 0 1) := by
  intro E A B C D D_r σ Bdir Cdir V W
  have hsE_eq : σ 0 • E - A = diagonal ![(3 : ℂ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A, σ] <;> norm_num
  have hfull : IsUnit (σ 0 • E - A) := by
    rw [hsE_eq]
    exact isUnit_diagonal_fin_two_complex (by norm_num) (by norm_num)
  have hsE_inv : (σ 0 • E - A)⁻¹ = diagonal ![(3 : ℂ)⁻¹, -1] := by
    rw [hsE_eq]
    simpa using inv_diagonal_fin_two_complex (a := 3) (b := -1) (by norm_num) (by norm_num)
  have hV_eq : V = Matrix.of fun k _ ↦ ![(3 : ℂ)⁻¹, -1] k := by
    ext k i
    rw [Subsingleton.elim i 0]
    change rationalKrylovRightBasis E A B σ Bdir k 0 = ![(3 : ℂ)⁻¹, -1] k
    rw [rationalKrylovRightBasis_apply, hsE_inv]
    fin_cases k <;> simp [B, Bdir, mulVec, dotProduct]
  have hW_eq : W = Matrix.of fun k _ ↦ ![(3 : ℂ)⁻¹, 1] k := by
    ext k i
    rw [Subsingleton.elim i 0]
    have hET : σ 0 • Eᵀ - Aᵀ = σ 0 • E - A := by simp [E, A]
    change rationalKrylovLeftBasis E A C σ Cdir k 0 = ![(3 : ℂ)⁻¹, 1] k
    rw [rationalKrylovLeftBasis_apply, hET, hsE_inv]
    fin_cases k <;> simp [C, Cdir, mulVec, dotProduct]
  have hunshifted_eq : σ 0 • (Wᵀ * E * V) - Wᵀ * A * V = Matrix.of fun _ _ ↦ (4 / 3 : ℂ) := by
    rw [hV_eq, hW_eq]
    ext i j; fin_cases i; fin_cases j
    simp [E, A, σ, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hunshifted_unit : IsUnit (σ 0 • (Wᵀ * E * V) - Wᵀ * A * V) := by
    rw [hunshifted_eq, isUnit_iff_isUnit_det]; norm_num
  have hunshifted_inv :
      (σ 0 • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ = Matrix.of fun _ _ ↦ (3 / 4 : ℂ) := by
    rw [hunshifted_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hfail :
      pencilTransferWithFeedthrough (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) D_r (σ 0) *ᵥ
          (Bdir *ᵥ Pi.single 0 1) ≠
        pencilTransferWithFeedthrough E A B C D (σ 0) *ᵥ (Bdir *ᵥ Pi.single 0 1) := by
    intro heq
    have h0 := congrFun heq 0
    rw [pencilTransferWithFeedthrough_eq_add, pencilTransferWithFeedthrough_eq_add,
      hunshifted_inv, hsE_inv, hV_eq, hW_eq] at h0
    simp [B, C, D, D_r, Bdir, Function.swap, Matrix.mul_apply, mulVec, dotProduct,
      Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨hfull, hunshifted_unit, hfail⟩

end Witnesses

end Matrix
