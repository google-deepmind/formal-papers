module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Third-Order Real Tensors, Mode-3 DFT Diagonalization, and the T-SVD

Foundational algebraic and spectral theory of third-order real tensors
`Tensor3 N₁ N₂ N₃ ℝ := Fin N₁ → Fin N₂ → Fin N₃ → ℝ` under the Kilmer–Martin circular
t-product (`tMul`), mode-3 discrete Fourier transform (`fft3` / `ifft3`), tensor transpose
(`tTranspose`), identity tensor (`tId`), orthogonal and f-diagonal tensors, Frobenius Parseval
identity, and the Tensor Singular Value Decomposition (`exists_tsvd`).

## Main declarations

- **Slices & entrywise maps**: `Tensor3`, `frontalSlice`, `lateralSlice`, `ofFrontalSlices`,
  `Tensor3.map`.
- **Mode-3 Fourier transforms**: `fft3`, `ifft3`, `fft3_apply`, `ifft3_apply`, `ifft3_fft3`,
  `fft3_injective`, `ifft3_im_eq_zero_of_conjSymm`, `fft3_ifft3`.
- **Time-domain t-product operations**: `tTranspose`, `tId`, `tMul`, `fft3_tMul`,
  `fft3_tTranspose`, `fft3_tId`, `tMul_assoc`, `tId_tMul`, `tMul_tId`, `tTranspose_tTranspose`,
  `tTranspose_tMul`.
- **Orthogonal & f-diagonal tensors**: `IsOrthogonalTensor`, `isOrthogonalTensor_iff_unitary`,
  `IsFDiagonal`, `isFDiagonal_iff_fft3`.
- **Frobenius norm & Parseval's identity**: `tFrobNormSq`, `tFrobNorm`,
  `tFrobNormSq_eq_div_sum_fft3`, `frobenius_norm_sq_unitary_mul`, `frobenius_norm_sq_mul_unitary`,
  `tFrobNormSq_tMul_orthogonal_left`, `tFrobNormSq_tMul_orthogonal_right`.
- **Rectangular SVD & T-SVD**: `exists_unitary_mul_rectDiagonal_mul_unitary`,
  `singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary`,
  `singularValues_toEuclideanLin_map_star`, `exists_tsvd`.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *A low-rank non-convex norm method for
  multiview graph clustering*, arXiv:2312.11157 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix.TProduct

/-! ### 1. Third-order tensors and slice conversions -/

/-- A third-order `N₁ × N₂ × N₃` tensor with entries in `𝕜`. -/
abbrev Tensor3 (N₁ N₂ N₃ : ℕ) (𝕜 : Type*) := Fin N₁ → Fin N₂ → Fin N₃ → 𝕜

/-- The `k`-th frontal slice `X[:, :, k]` of a third-order tensor `X`. -/
def frontalSlice {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} (X : Tensor3 N₁ N₂ N₃ 𝕜) (k : Fin N₃) :
    Matrix (Fin N₁) (Fin N₂) 𝕜 :=
  Matrix.of fun i j ↦ X i j k

/-- The `j`-th lateral slice `X[:, j, :]` of a third-order tensor `X`. -/
def lateralSlice {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} (X : Tensor3 N₁ N₂ N₃ 𝕜) (j : Fin N₂) :
    Matrix (Fin N₁) (Fin N₃) 𝕜 :=
  Matrix.of fun i k ↦ X i j k

/-- Assemble a third-order tensor from its `N₃` frontal slices. -/
def ofFrontalSlices {N₁ N₂ N₃ : ℕ} {𝕜 : Type*}
    (M : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) : Tensor3 N₁ N₂ N₃ 𝕜 :=
  fun i j k ↦ M k i j

/-- Apply a function entrywise to a third-order tensor. -/
def Tensor3.map {N₁ N₂ N₃ : ℕ} {α β : Type*} (X : Tensor3 N₁ N₂ N₃ α) (f : α → β) :
    Tensor3 N₁ N₂ N₃ β :=
  fun i j k ↦ f (X i j k)

@[simp, grind =]
theorem frontalSlice_apply {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} (X : Tensor3 N₁ N₂ N₃ 𝕜)
    (k : Fin N₃) (i : Fin N₁) (j : Fin N₂) :
    frontalSlice X k i j = X i j k :=
  rfl

@[simp, grind =]
theorem lateralSlice_apply {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} (X : Tensor3 N₁ N₂ N₃ 𝕜)
    (j : Fin N₂) (i : Fin N₁) (k : Fin N₃) :
    lateralSlice X j i k = X i j k :=
  rfl

@[simp, grind =]
theorem ofFrontalSlices_apply {N₁ N₂ N₃ : ℕ} {𝕜 : Type*}
    (M : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    ofFrontalSlices M i j k = M k i j :=
  rfl

@[simp, grind =]
theorem Tensor3.map_apply {N₁ N₂ N₃ : ℕ} {α β : Type*} (X : Tensor3 N₁ N₂ N₃ α)
    (f : α → β) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    X.map f i j k = f (X i j k) :=
  rfl

@[simp, grind =]
theorem frontalSlice_ofFrontalSlices {N₁ N₂ N₃ : ℕ} {𝕜 : Type*}
    (M : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) (k : Fin N₃) :
    frontalSlice (ofFrontalSlices M) k = M k := by
  ext i j
  rfl

@[simp, grind =]
theorem ofFrontalSlices_frontalSlice {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} (X : Tensor3 N₁ N₂ N₃ 𝕜) :
    ofFrontalSlices (frontalSlice X) = X :=
  rfl

@[simp, grind =]
theorem frontalSlice_zero {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} [Zero 𝕜] (k : Fin N₃) :
    frontalSlice (0 : Tensor3 N₁ N₂ N₃ 𝕜) k = 0 :=
  rfl

@[simp, grind =]
theorem frontalSlice_add {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} [Add 𝕜]
    (A B : Tensor3 N₁ N₂ N₃ 𝕜) (k : Fin N₃) :
    frontalSlice (A + B) k = frontalSlice A k + frontalSlice B k :=
  rfl

@[simp, grind =]
theorem frontalSlice_sub {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} [Sub 𝕜]
    (A B : Tensor3 N₁ N₂ N₃ 𝕜) (k : Fin N₃) :
    frontalSlice (A - B) k = frontalSlice A k - frontalSlice B k :=
  rfl

@[simp, grind =]
theorem frontalSlice_neg {N₁ N₂ N₃ : ℕ} {𝕜 : Type*} [Neg 𝕜]
    (A : Tensor3 N₁ N₂ N₃ 𝕜) (k : Fin N₃) :
    frontalSlice (-A) k = -frontalSlice A k :=
  rfl

@[simp, grind =]
theorem frontalSlice_smul {N₁ N₂ N₃ : ℕ} {R 𝕜 : Type*} [SMul R 𝕜]
    (r : R) (A : Tensor3 N₁ N₂ N₃ 𝕜) (k : Fin N₃) :
    frontalSlice (r • A) k = r • frontalSlice A k :=
  rfl

/-! ### 2. Mode-3 discrete Fourier transform and conjugate symmetry -/

/-- Mode-3 discrete Fourier transform of a real third-order tensor `X`, returning the `k`-th
complex frontal slice `fft3 X k`. -/
noncomputable def fft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃) :
    Matrix (Fin N₁) (Fin N₂) ℂ :=
  ZMod.dft (fun m : ZMod N₃ ↦ (frontalSlice X ((ZMod.finEquiv N₃).symm m)).map Complex.ofReal)
    (ZMod.finEquiv N₃ k)

/-- Inverse mode-3 discrete Fourier transform mapping a family of `N₃` complex frontal slices to a
complex third-order tensor. -/
noncomputable def ifft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (Y : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ) : Tensor3 N₁ N₂ N₃ ℂ :=
  ofFrontalSlices fun k : Fin N₃ ↦
    ZMod.dft.symm (fun m : ZMod N₃ ↦ Y ((ZMod.finEquiv N₃).symm m)) (ZMod.finEquiv N₃ k)

/-- Entrywise expansion of `fft3 X k`. -/
theorem fft3_apply {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃)
    (i : Fin N₁) (j : Fin N₂) :
    fft3 X k i j = ∑ m : ZMod N₃,
      (ZMod.stdAddChar (-(m * ZMod.finEquiv N₃ k)) : ℂ) *
        (X i j ((ZMod.finEquiv N₃).symm m) : ℂ) := by
  simp only [fft3, ZMod.dft_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, frontalSlice_apply]

/-- Entrywise expansion of `ifft3 Y`. -/
theorem ifft3_apply {N₁ N₂ N₃ : ℕ} [NeZero N₃] (Y : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    ifft3 Y i j k = (N₃ : ℂ)⁻¹ * ∑ m : ZMod N₃,
      (ZMod.stdAddChar (m * ZMod.finEquiv N₃ k) : ℂ) *
        Y ((ZMod.finEquiv N₃).symm m) i j := by
  simp only [ifft3, ofFrontalSlices_apply, ZMod.invDFT_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]

private lemma star_stdAddChar_coe {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  simp [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Complex.inv_def,
    Complex.normSq_eq_norm_sq, Circle.norm_coe]

/-- Complex conjugation of `fft3 X` negates the frequency index in `ZMod N₃`. -/
theorem fft3_neg_eq_map_star {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ)
    (k : ZMod N₃) :
    fft3 X ((ZMod.finEquiv N₃).symm (-k)) =
      (fft3 X ((ZMod.finEquiv N₃).symm k)).map star := by
  ext i j
  rw [fft3_apply, Matrix.map_apply, fft3_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, star_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul, star_stdAddChar_coe, Complex.star_def, Complex.conj_ofReal, mul_comm]
  congr 2
  ring

/-- Applying `ifft3` to `fft3 X` recovers `X` embedded into `ℂ`. -/
@[simp, grind =]
theorem ifft3_fft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    ifft3 (fft3 X) = X.map Complex.ofReal := by
  ext i j k
  simp only [ifft3, fft3, ofFrontalSlices_apply, RingEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, Matrix.map_apply, frontalSlice_apply, Tensor3.map_apply]
  rw [RingEquiv.symm_apply_apply]

/-- The mode-3 discrete Fourier transform `fft3` is injective on real tensors. -/
theorem fft3_injective {N₁ N₂ N₃ : ℕ} [NeZero N₃] :
    Function.Injective (fft3 (N₁ := N₁) (N₂ := N₂) (N₃ := N₃)) := by
  intro A B hAB
  have h := congrArg ifft3 hAB
  rw [ifft3_fft3, ifft3_fft3] at h
  ext i j k
  exact Complex.ofReal_injective (congrFun (congrFun (congrFun h i) j) k)

/-- If a frequency family `Y : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ` is conjugate-symmetric
across negated `ZMod N₃` indices, every entry of `ifft3 Y` has zero imaginary part. -/
theorem ifft3_im_eq_zero_of_conjSymm {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    {Y : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ}
    (hY : ∀ k : ZMod N₃, Y ((ZMod.finEquiv N₃).symm (-k)) =
      (Y ((ZMod.finEquiv N₃).symm k)).map star)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (ifft3 Y i j k).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ifft3_apply, star_mul,
    Complex.star_def, map_inv₀, Complex.conj_natCast, ← Complex.star_def, star_sum, mul_comm]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N₃)) _ _ fun m ↦ ?_
  rw [Equiv.neg_apply, star_mul, star_stdAddChar_coe, ← neg_mul]
  have hm := congrFun (congrFun (hY m) i) j
  rw [Matrix.map_apply] at hm
  rw [hm, mul_comm]

/-- If `Y` is conjugate-symmetric across negated `ZMod N₃` indices, casting
`(ifft3 Y).map Complex.re` back to `ℂ` via `fft3` recovers `Y`. -/
theorem fft3_ifft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    {Y : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ}
    (hY : ∀ k : ZMod N₃, Y ((ZMod.finEquiv N₃).symm (-k)) =
      (Y ((ZMod.finEquiv N₃).symm k)).map star) :
    fft3 ((ifft3 Y).map Complex.re) = Y := by
  have hreal : (fun m : ZMod N₃ ↦
      (frontalSlice ((ifft3 Y).map Complex.re) ((ZMod.finEquiv N₃).symm m)).map Complex.ofReal) =
      fun m : ZMod N₃ ↦ frontalSlice (ifft3 Y) ((ZMod.finEquiv N₃).symm m) := by
    ext m i j
    refine Complex.ext rfl ?_
    simp [ifft3_im_eq_zero_of_conjSymm hY i j ((ZMod.finEquiv N₃).symm m)]
  ext k i j
  rw [fft3, hreal]
  have hslice : (fun m : ZMod N₃ ↦ frontalSlice (ifft3 Y) ((ZMod.finEquiv N₃).symm m)) =
      ZMod.dft.symm (fun m : ZMod N₃ ↦ Y ((ZMod.finEquiv N₃).symm m)) := by
    ext m a b
    simp [ifft3]
  rw [hslice, LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

/-! ### 3. Time-domain t-product operations and Fourier diagonalization -/

/-- Tensor transpose `Xᵀ`: transposes each frontal slice and reverses slices `1 .. N₃ - 1`. -/
def tTranspose {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) : Tensor3 N₂ N₁ N₃ ℝ :=
  fun i j k ↦ X j i ((ZMod.finEquiv N₃).symm (-(ZMod.finEquiv N₃ k)))

/-- Tensor identity `tId N N₃`: `1` on frontal slice `0` and `0` on all other frontal slices. -/
def tId (N N₃ : ℕ) [NeZero N₃] : Tensor3 N N N₃ ℝ :=
  ofFrontalSlices fun k : Fin N₃ ↦ if k = 0 then 1 else 0

/-- Circular tensor t-product `A *ₜ B` of `A : Tensor3 N₁ N₄ N₃ ℝ` and
`B : Tensor3 N₄ N₂ N₃ ℝ`. -/
def tMul {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ) (B : Tensor3 N₄ N₂ N₃ ℝ) :
    Tensor3 N₁ N₂ N₃ ℝ :=
  ofFrontalSlices fun k : Fin N₃ ↦ ∑ m : Fin N₃,
    frontalSlice A m * frontalSlice B ((ZMod.finEquiv N₃).symm
      (ZMod.finEquiv N₃ k - ZMod.finEquiv N₃ m))

@[simp, grind =]
theorem tTranspose_apply {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ)
    (i : Fin N₂) (j : Fin N₁) (k : Fin N₃) :
    tTranspose X i j k = X j i (-k) := by
  simp [tTranspose, ← map_neg]

@[simp, grind =]
theorem tId_apply {N N₃ : ℕ} [NeZero N₃] (i j : Fin N) (k : Fin N₃) :
    tId N N₃ i j k = if k = 0 then (1 : Matrix (Fin N) (Fin N) ℝ) i j else 0 := by
  simp only [tId, ofFrontalSlices_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem frontalSlice_tId {N N₃ : ℕ} [NeZero N₃] (k : Fin N₃) :
    frontalSlice (tId N N₃) k = if k = 0 then 1 else 0 := by
  simp [tId]

theorem tMul_apply {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ)
    (B : Tensor3 N₄ N₂ N₃ ℝ) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    tMul A B i j k = ∑ m : Fin N₃, ∑ l : Fin N₄, A i l m * B l j (k - m) := by
  rw [tMul, ofFrontalSlices_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [frontalSlice_apply, ← map_sub, RingEquiv.symm_apply_apply]

/-- Linearity of `fft3`: addition. -/
@[simp, grind =]
theorem fft3_add {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A B : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃) :
    fft3 (A + B) k = fft3 A k + fft3 B k := by
  ext i j
  simp [fft3_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `fft3`: subtraction. -/
@[simp, grind =]
theorem fft3_sub {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A B : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃) :
    fft3 (A - B) k = fft3 A k - fft3 B k := by
  ext i j
  simp [fft3_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `fft3`: negation. -/
@[simp, grind =]
theorem fft3_neg {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃) :
    fft3 (-A) k = -fft3 A k := by
  ext i j
  simp [fft3_apply, Finset.sum_neg_distrib]

/-- Linearity of `fft3`: zero. -/
@[simp, grind =]
theorem fft3_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃] (k : Fin N₃) :
    fft3 (0 : Tensor3 N₁ N₂ N₃ ℝ) k = 0 := by
  ext i j
  simp [fft3_apply]

/-- Fourier diagonalization of the t-product: `fft3 (tMul A B) k = fft3 A k * fft3 B k`. -/
@[simp, grind =]
theorem fft3_tMul {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ)
    (B : Tensor3 N₄ N₂ N₃ ℝ) (k : Fin N₃) :
    fft3 (tMul A B) k = fft3 A k * fft3 B k := by
  ext i j
  rw [fft3_apply, Matrix.mul_apply]
  set e := ZMod.finEquiv N₃
  have h1 : (∑ r : ZMod N₃, (ZMod.stdAddChar (-(r * e k)) : ℂ) *
      ((tMul A B) i j (e.symm r) : ℂ)) =
      ∑ r : ZMod N₃, ∑ p : ZMod N₃, ∑ l : Fin N₄,
        (ZMod.stdAddChar (-(r * e k)) : ℂ) *
          ((A i l (e.symm p) : ℂ) * (B l j (e.symm (r - p)) : ℂ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tMul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun m ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [map_sub]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ p : ZMod N₃, ∑ r : ZMod N₃, ∑ l : Fin N₄,
      (ZMod.stdAddChar (-(r * e k)) : ℂ) *
        ((A i l (e.symm p) : ℂ) * (B l j (e.symm (r - p)) : ℂ))) =
      ∑ p : ZMod N₃, ∑ l : Fin N₄,
        (ZMod.stdAddChar (-(p * e k)) : ℂ) * (A i l (e.symm p) : ℂ) *
          ∑ q : ZMod N₃, (ZMod.stdAddChar (-(q * e k)) : ℂ) * (B l j (e.symm q) : ℂ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft p) _ _ fun q ↦ ?_).symm
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    have hchar : (ZMod.stdAddChar (-((p + q) * e k)) : ℂ) =
        (ZMod.stdAddChar (-(p * e k)) : ℂ) * (ZMod.stdAddChar (-(q * e k)) : ℂ) := by
      rw [add_mul, neg_add, AddChar.map_add_eq_mul]
    rw [hchar]
    ring
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, fft3_apply, fft3_apply]

/-- Fourier conjugate transposition law: `fft3 (tTranspose A) k = (fft3 A k)ᴴ`. -/
@[simp, grind =]
theorem fft3_tTranspose {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₂ N₃ ℝ) (k : Fin N₃) :
    fft3 (tTranspose A) k = (fft3 A k)ᴴ := by
  ext i j
  rw [fft3_apply, Matrix.conjTranspose_apply, fft3_apply, Complex.star_def, map_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N₃)) _ _ fun m ↦ ?_
  rw [Equiv.neg_apply, tTranspose_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    star_stdAddChar_coe]
  congr 1
  · congr 1
    ring
  · rw [← map_neg (ZMod.finEquiv N₃).symm]

/-- Fourier identity law: `fft3 (tId N N₃) k = 1`. -/
@[simp, grind =]
theorem fft3_tId {N N₃ : ℕ} [NeZero N₃] (k : Fin N₃) :
    fft3 (tId N N₃) k = 1 := by
  ext i j
  rw [fft3_apply, Finset.sum_eq_single 0]
  · have h0 : (ZMod.finEquiv N₃).symm 0 = 0 := map_zero _
    rw [h0]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · intro m _ hm
    have hm' : (ZMod.finEquiv N₃).symm m ≠ 0 := by
      intro h0
      exact hm ((ZMod.finEquiv N₃).symm.injective (h0.trans (map_zero _).symm))
    rw [tId_apply, ite_eq_right (fun h ↦ (hm' h).elim), Complex.ofReal_zero, mul_zero]
  · simp

/-- Associativity of the tensor t-product. -/
theorem tMul_assoc {N₁ N₄ N₅ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ)
    (B : Tensor3 N₄ N₅ N₃ ℝ) (C : Tensor3 N₅ N₂ N₃ ℝ) :
    tMul (tMul A B) C = tMul A (tMul B C) := by
  apply fft3_injective
  funext k
  rw [fft3_tMul, fft3_tMul, fft3_tMul, fft3_tMul, Matrix.mul_assoc]

/-- Left identity law for the tensor t-product. -/
@[simp, grind =]
theorem tId_tMul {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₂ N₃ ℝ) :
    tMul (tId N₁ N₃) A = A := by
  apply fft3_injective
  funext k
  rw [fft3_tMul, fft3_tId, Matrix.one_mul]

/-- Right identity law for the tensor t-product. -/
@[simp, grind =]
theorem tMul_tId {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₂ N₃ ℝ) :
    tMul A (tId N₂ N₃) = A := by
  apply fft3_injective
  funext k
  rw [fft3_tMul, fft3_tId, Matrix.mul_one]

/-- Double transpose of a third-order tensor recovers the tensor. -/
@[simp, grind =]
theorem tTranspose_tTranspose {N₁ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₂ N₃ ℝ) :
    tTranspose (tTranspose A) = A := by
  apply fft3_injective
  funext k
  rw [fft3_tTranspose, fft3_tTranspose, Matrix.conjTranspose_conjTranspose]

/-- Anti-distributivity of tensor transpose over the t-product. -/
theorem tTranspose_tMul {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ)
    (B : Tensor3 N₄ N₂ N₃ ℝ) :
    tTranspose (tMul A B) = tMul (tTranspose B) (tTranspose A) := by
  apply fft3_injective
  funext k
  rw [fft3_tTranspose, fft3_tMul, fft3_tMul, fft3_tTranspose, fft3_tTranspose,
    Matrix.conjTranspose_mul]

/-- The tensor identity is symmetric under tensor transpose. -/
@[simp, grind =]
theorem tTranspose_tId {N N₃ : ℕ} [NeZero N₃] :
    tTranspose (tId N N₃) = tId N N₃ := by
  apply fft3_injective
  funext k
  rw [fft3_tTranspose, fft3_tId, Matrix.conjTranspose_one]

/-- Left distributivity of t-product over subtraction. -/
theorem tMul_sub {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A : Tensor3 N₁ N₄ N₃ ℝ)
    (B C : Tensor3 N₄ N₂ N₃ ℝ) :
    tMul A (B - C) = tMul A B - tMul A C := by
  apply fft3_injective
  funext k
  rw [fft3_tMul, fft3_sub, fft3_sub, fft3_tMul, fft3_tMul, Matrix.mul_sub]

/-- Right distributivity of t-product over subtraction. -/
theorem sub_tMul {N₁ N₄ N₂ N₃ : ℕ} [NeZero N₃] (A B : Tensor3 N₁ N₄ N₃ ℝ)
    (C : Tensor3 N₄ N₂ N₃ ℝ) :
    tMul (A - B) C = tMul A C - tMul B C := by
  apply fft3_injective
  funext k
  rw [fft3_tMul, fft3_sub, fft3_sub, fft3_tMul, fft3_tMul, Matrix.sub_mul]

/-! ### 4. Orthogonal and f-diagonal tensors -/

/-- A real square third-order tensor `X : Tensor3 N N N₃ ℝ` is **orthogonal** if
`Xᵀ *ₜ X = I` and `X *ₜ Xᵀ = I`. -/
def IsOrthogonalTensor {N N₃ : ℕ} [NeZero N₃] (X : Tensor3 N N N₃ ℝ) : Prop :=
  tMul (tTranspose X) X = tId N N₃ ∧ tMul X (tTranspose X) = tId N N₃

/-- A tensor `X` is orthogonal if and only if each of its mode-3 Fourier slices belongs to the
complex unitary group `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem isOrthogonalTensor_iff_unitary {N N₃ : ℕ} [NeZero N₃] (X : Tensor3 N N N₃ ℝ) :
    IsOrthogonalTensor X ↔ ∀ k : Fin N₃, fft3 X k ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  simp only [IsOrthogonalTensor, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  constructor
  · rintro ⟨_, h2⟩ k
    have hk := congrArg (fun Z ↦ fft3 Z k) h2
    simpa only [fft3_tMul, fft3_tTranspose, fft3_tId] using hk
  · intro h
    refine ⟨fft3_injective ?_, fft3_injective ?_⟩
    · funext k
      have hk : fft3 X k ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using h k)
      have hk' := Matrix.mem_unitaryGroup_iff'.mp hk
      rw [Matrix.star_eq_conjTranspose] at hk'
      rw [fft3_tMul, fft3_tTranspose, fft3_tId, hk']
    · funext k
      rw [fft3_tMul, fft3_tTranspose, fft3_tId, h k]

/-- A third-order tensor `S : Tensor3 N₁ N₂ N₃ ℝ` is **f-diagonal** if every frontal slice is
diagonal (`S i j k = 0` whenever `(i : ℕ) ≠ j`). -/
def IsFDiagonal {N₁ N₂ N₃ : ℕ} (S : Tensor3 N₁ N₂ N₃ ℝ) : Prop :=
  ∀ k : Fin N₃, ∀ i : Fin N₁, ∀ j : Fin N₂, (i : ℕ) ≠ j → S i j k = 0

/-- A real tensor `S` is f-diagonal if and only if every Fourier slice `fft3 S k` has vanishing
off-diagonal entries. -/
theorem isFDiagonal_iff_fft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃] (S : Tensor3 N₁ N₂ N₃ ℝ) :
    IsFDiagonal S ↔
      ∀ k : Fin N₃, ∀ i : Fin N₁, ∀ j : Fin N₂, (i : ℕ) ≠ j → fft3 S k i j = 0 := by
  constructor
  · intro hS k i j hij
    rw [fft3_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [hS ((ZMod.finEquiv N₃).symm m) i j hij]
  · intro hF k i j hij
    have h0 := congrFun (congrFun (congrFun (ifft3_fft3 S) i) j) k
    rw [Tensor3.map_apply, ifft3_apply] at h0
    have hsum : (∑ m : ZMod N₃, (ZMod.stdAddChar (m * ZMod.finEquiv N₃ k) : ℂ) *
        fft3 S ((ZMod.finEquiv N₃).symm m) i j) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [hF ((ZMod.finEquiv N₃).symm m) i j hij]
    rw [hsum, mul_zero] at h0
    exact Complex.ofReal_eq_zero.mp h0.symm

/-! ### 5. Frobenius norm, Parseval's identity, and orthogonal invariance -/

/-- The squared Frobenius norm `‖X‖_F^2 = ∑ i, ∑ j, ∑ k, (X i j k) ^ 2` of a real third-order
tensor. -/
def tFrobNormSq {N₁ N₂ N₃ : ℕ} (X : Tensor3 N₁ N₂ N₃ ℝ) : ℝ :=
  ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, (X i j k) ^ 2

/-- The Frobenius norm `‖X‖_F = √(tFrobNormSq X)` of a real third-order tensor. -/
noncomputable def tFrobNorm {N₁ N₂ N₃ : ℕ} (X : Tensor3 N₁ N₂ N₃ ℝ) : ℝ :=
  Real.sqrt (tFrobNormSq X)

/-- Nonnegativity of `tFrobNormSq X`. -/
theorem tFrobNormSq_nonneg {N₁ N₂ N₃ : ℕ} (X : Tensor3 N₁ N₂ N₃ ℝ) :
    0 ≤ tFrobNormSq X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squaring `tFrobNorm X` recovers `tFrobNormSq X`. -/
theorem tFrobNorm_sq {N₁ N₂ N₃ : ℕ} (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tFrobNorm X ^ 2 = tFrobNormSq X :=
  Real.sq_sqrt (tFrobNormSq_nonneg X)

private lemma sum_stdAddChar_mul_eq {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ k : ZMod N, (ZMod.stdAddChar (t * k) : ℂ) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp
  · have hprim := ZMod.isPrimitive_stdAddChar N ht
    have hsum : ∑ k : ZMod N, ZMod.stdAddChar.mulShift t k = 0 :=
      AddChar.sum_eq_zero_of_ne_one hprim
    simpa [AddChar.mulShift_apply, mul_comm t] using hsum

private lemma sum_normSq_dft_real {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ k : ZMod N, Complex.normSq (ZMod.dft (fun m ↦ (f m : ℂ)) k) =
      (N : ℝ) * ∑ m : ZMod N, (f m) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hL : (∑ k : ZMod N, (Complex.normSq (ZMod.dft (fun m ↦ (f m : ℂ)) k) : ℂ)) =
      ∑ k : ZMod N, (ZMod.dft (fun m ↦ (f m : ℂ)) k) *
        star (ZMod.dft (fun m ↦ (f m : ℂ)) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hL]
  have h1 : (∑ k : ZMod N, (ZMod.dft (fun m ↦ (f m : ℂ)) k) *
      star (ZMod.dft (fun m ↦ (f m : ℂ)) k)) =
      ∑ m : ZMod N, ∑ n : ZMod N, ((f m : ℂ) * (f n : ℂ)) *
        ∑ k : ZMod N, (ZMod.stdAddChar ((n - m) * k) : ℂ) := by
    simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    calc ∑ k : ZMod N, (∑ m : ZMod N, (ZMod.stdAddChar (-(m * k)) : ℂ) * (f m : ℂ)) *
          (∑ n : ZMod N, (f n : ℂ) * star (ZMod.stdAddChar (-(n * k)) : ℂ))
        = ∑ k : ZMod N, ∑ m : ZMod N, ∑ n : ZMod N,
            ((f m : ℂ) * (f n : ℂ)) * (ZMod.stdAddChar ((n - m) * k) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [star_stdAddChar_coe, neg_neg]
          have hchar : (ZMod.stdAddChar (-(m * k)) : ℂ) * (ZMod.stdAddChar (n * k) : ℂ) =
              (ZMod.stdAddChar ((n - m) * k) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            ring
          calc (ZMod.stdAddChar (-(m * k)) : ℂ) * (f m : ℂ) *
                ((f n : ℂ) * (ZMod.stdAddChar (n * k) : ℂ))
              = ((f m : ℂ) * (f n : ℂ)) *
                  ((ZMod.stdAddChar (-(m * k)) : ℂ) * (ZMod.stdAddChar (n * k) : ℂ)) := by ring
            _ = ((f m : ℂ) * (f n : ℂ)) * (ZMod.stdAddChar ((n - m) * k) : ℂ) := by
                rw [hchar]
      _ = ∑ m : ZMod N, ∑ n : ZMod N, ((f m : ℂ) * (f n : ℂ)) *
            ∑ k : ZMod N, (ZMod.stdAddChar ((n - m) * k) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.mul_sum]
  rw [h1]
  have h2 : (∑ m : ZMod N, ∑ n : ZMod N, ((f m : ℂ) * (f n : ℂ)) *
      ∑ k : ZMod N, (ZMod.stdAddChar ((n - m) * k) : ℂ)) =
      ∑ m : ZMod N, ((f m : ℂ) * (f m : ℂ)) * (N : ℂ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      have hnm' : n - m ≠ 0 := sub_ne_zero.mpr hnm
      rw [sum_stdAddChar_mul_eq, ite_eq_right (fun h ↦ (hnm' h).elim), mul_zero]
    · simp
  rw [h2, ← Finset.sum_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Parseval's identity for the mode-3 DFT**:
`tFrobNormSq X = (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, ‖fft3 X k‖ ^ 2`. -/
theorem tFrobNormSq_eq_div_sum_fft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tFrobNormSq X = (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, ‖fft3 X k‖ ^ 2 := by
  have hsum : (∑ k : Fin N₃, ‖fft3 X k‖ ^ 2) = (N₃ : ℝ) * tFrobNormSq X := by
    simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin N₁, ∑ k : Fin N₃, ∑ j : Fin N₂, Complex.normSq (fft3 X k i j)) =
        ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, Complex.normSq (fft3 X k i j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, tFrobNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ k : Fin N₃, Complex.normSq (fft3 X k i j) =
        Complex.normSq
          (ZMod.dft (fun m ↦ (X i j ((ZMod.finEquiv N₃).symm m) : ℂ)) (ZMod.finEquiv N₃ k)) := by
      intro k
      rw [fft3_apply, ZMod.dft_apply]
      simp only [smul_eq_mul]
    have hk : (∑ k : Fin N₃, Complex.normSq (fft3 X k i j)) =
        ∑ k : ZMod N₃, Complex.normSq
          (ZMod.dft (fun m ↦ (X i j ((ZMod.finEquiv N₃).symm m) : ℂ)) k) :=
      Fintype.sum_equiv (ZMod.finEquiv N₃).toEquiv _ _ hterm
    rw [hk, sum_normSq_dft_real]
    congr 1
    exact Fintype.sum_equiv (ZMod.finEquiv N₃).symm _ _ fun _ ↦ rfl
  rw [hsum]
  have hN : (N₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₃)
  field_simp

/-- Left multiplication by a complex unitary matrix preserves squared Frobenius norm. -/
theorem frobenius_norm_sq_unitary_mul {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hleft : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hnorm (B : Matrix (Fin m) (Fin n) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [hnorm, hnorm, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
    hleft, Matrix.one_mul]

/-- Right multiplication by a complex unitary matrix preserves squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_unitary {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  have hright : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV)
  have hnorm (B : Matrix (Fin m) (Fin n) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hassoc : (A * V)ᴴ * (A * V) = Vᴴ * (Aᴴ * A) * V := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [hnorm, hnorm, hassoc, Matrix.trace_mul_cycle Vᴴ (Aᴴ * A) V, hright, Matrix.one_mul]

/-- Left multiplication by an orthogonal tensor preserves `tFrobNormSq`. -/
theorem tFrobNormSq_tMul_orthogonal_left {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    {U : Tensor3 N₁ N₁ N₃ ℝ} (hU : IsOrthogonalTensor U) (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tFrobNormSq (tMul U X) = tFrobNormSq X := by
  rw [tFrobNormSq_eq_div_sum_fft3, tFrobNormSq_eq_div_sum_fft3]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fft3_tMul]
  exact frobenius_norm_sq_unitary_mul _ ((isOrthogonalTensor_iff_unitary U).mp hU k) _

/-- Right multiplication by an orthogonal tensor preserves `tFrobNormSq`. -/
theorem tFrobNormSq_tMul_orthogonal_right {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) {V : Tensor3 N₂ N₂ N₃ ℝ} (hV : IsOrthogonalTensor V) :
    tFrobNormSq (tMul X V) = tFrobNormSq X := by
  rw [tFrobNormSq_eq_div_sum_fft3, tFrobNormSq_eq_div_sum_fft3]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fft3_tMul]
  exact frobenius_norm_sq_mul_unitary _ _ ((isOrthogonalTensor_iff_unitary V).mp hV k)

/-! ### 6. Rectangular matrix SVD and Tensor SVD (T-SVD) -/

/-- **Rectangular matrix singular value decomposition**: every `m × n` matrix `A` over `𝕜` (`ℝ` or
`ℂ`) factors as `U * D * Vᴴ`, where `U` and `V` are unitary (orthogonal when `𝕜 = ℝ`) and `D` has
the ordered singular values of `A` on its main diagonal. -/
theorem exists_unitary_mul_rectDiagonal_mul_unitary {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜),
      A = (U : Matrix (Fin m) (Fin m) 𝕜) *
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦
          if (i : ℕ) = j then ((Matrix.toEuclideanLin A).singularValues j : 𝕜) else 0) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U, V, h⟩ :=
    (Matrix.toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcU : (U : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      U.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  have hcV : (V : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      V.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  rw [hcU, hcV] at h
  let U_mat : Matrix.unitaryGroup (Fin m) 𝕜 :=
    ⟨U.toMatrix f.toBasis f.toBasis, U.toMatrix_mem_unitaryGroup f f⟩
  let V_mat : Matrix.unitaryGroup (Fin n) 𝕜 :=
    ⟨V.toMatrix e.toBasis e.toBasis, V.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨U_mat, star V_mat, ?_⟩
  have hVstar : ((star V_mat : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      (V_mat : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hVstar]
  simpa only [e, f, U_mat, V_mat, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using
    congrArg (LinearMap.toMatrix e.toBasis f.toBasis) h

private lemma sum_range_eq_sum_range_of_zero {term : ℕ → ℝ} {p N : ℕ} (hp : p ≤ N)
    (htail : ∀ k, p ≤ k → term k = 0) :
    ∑ k ∈ Finset.range N, term k = ∑ k ∈ Finset.range p, term k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih (by omega), htail (p + d) (by omega), add_zero]

/-- Uniqueness of singular values in a rectangular unitary factorization `A = U * D * Vᴴ` with
nonnegative nonincreasing diagonal entries `d` supported below `min m n`. -/
theorem singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
    {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (d : Fin n → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hanti : Antitone d) (hzero : ∀ j : Fin n, m ≤ (j : ℕ) → d j = 0)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜)
    (h : A = (U : Matrix (Fin m) (Fin m) 𝕜) *
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (d j : 𝕜) else 0) *
      (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ)
    (j : Fin n) :
    (Matrix.toEuclideanLin A).singularValues j = d j := by
  let D_rect : Matrix (Fin m) (Fin n) 𝕜 :=
    Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (d j : 𝕜) else 0
  let D_sq : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.diagonal fun j : Fin n ↦ (d j : 𝕜)
  have hnorm_eq : ∀ x : EuclideanSpace 𝕜 (Fin n),
      ‖Matrix.toEuclideanLin D_rect x‖ = ‖Matrix.toEuclideanLin D_sq x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    let term : ℕ → ℝ := fun k ↦ if hk : k < n then ‖(d ⟨k, hk⟩ : 𝕜) * x ⟨k, hk⟩‖ ^ 2 else 0
    have hL : (∑ i : Fin m, ‖∑ j : Fin n, D_rect i j * x j‖ ^ 2) =
        ∑ k ∈ Finset.range m, term k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [term, D_rect, Matrix.of_apply]
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i, hi⟩
          (fun j _ hj ↦ by simp [show (i : ℕ) ≠ j from fun h' ↦ hj (Fin.ext h'.symm)])
          (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun j _ ↦ by
          simp [show (i : ℕ) ≠ j from fun h' ↦ hi (h' ▸ j.isLt)]]
        simp
    have hR : (∑ i : Fin n, ‖∑ j : Fin n, D_sq i j * x j‖ ^ 2) =
        ∑ k ∈ Finset.range n, term k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [D_sq, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [term]
    rw [hL, hR]
    have htail : ∀ k, min m n ≤ k → term k = 0 := by
      intro k hk
      dsimp only [term]
      split_ifs with hkn
      · have hmk : m ≤ k := by omega
        simp [hzero ⟨k, hkn⟩ hmk]
      · rfl
    rw [sum_range_eq_sum_range_of_zero (min_le_left m n) htail,
      sum_range_eq_sum_range_of_zero (min_le_right m n) htail]
  have hsv_eq : (Matrix.toEuclideanLin D_rect).singularValues =
      (Matrix.toEuclideanLin D_sq).singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq
  have hVstar : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      ((star V : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) :=
    rfl
  rw [h, hVstar, Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]
  change (Matrix.toEuclideanLin D_rect).singularValues j = d j
  rw [hsv_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hnorm (k : Fin n) : ‖(d k : 𝕜)‖ = d k := RCLike.norm_of_nonneg (hd k)
  simpa only [Equiv.refl_apply, hnorm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) 𝕜)
      (fun k ↦ (d k : 𝕜)) (Equiv.refl _) (by simpa only [Equiv.refl_apply, hnorm] using hanti) j

private lemma matrix_map_ringHom_mul {m k n : ℕ} {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin n) R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_ofReal_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_conjTranspose_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.map Aᴴ (starRingEnd ℂ) = (A.map star)ᴴ :=
  rfl

private lemma matrix_map_conjTranspose_ofReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.map Aᴴ Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j
  simp

private lemma unitary_map_star {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.map star ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  ext i j
  have hij := congrArg star (congrFun (congrFun hU i) j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using hij

private lemma ofReal_map_mem_unitaryGroup {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hU
  ext i j
  have hij := congrArg Complex.ofReal (congrFun (congrFun hU i) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul] at hij
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal]
  rw [hij]
  by_cases hij' : i = j <;> simp [hij', Matrix.one_apply]

private lemma rectDiag_map_star {m n : ℕ} (d : Fin n → ℝ) :
    Matrix.map (Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if (i : ℕ) = j then (d j : ℂ) else 0) (starRingEnd ℂ) =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = j then (d j : ℂ) else 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Entrywise complex conjugation preserves the singular values of any complex matrix. -/
theorem singularValues_toEuclideanLin_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.toEuclideanLin (A.map star)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_rectDiagonal_mul_unitary A
  ext j
  rcases lt_or_ge j n with hj | hj
  · let j' : Fin n := ⟨j, hj⟩
    change (Matrix.toEuclideanLin (A.map star)).singularValues j' =
      (Matrix.toEuclideanLin A).singularValues j'
    refine singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
      (A.map star) (fun l : Fin n ↦ (Matrix.toEuclideanLin A).singularValues l)
      (fun l ↦ LinearMap.singularValues_nonneg _ l)
      (fun a b hab ↦ LinearMap.singularValues_antitone _ hab)
      (fun l hl ↦ LinearMap.singularValues_of_finrank_le_right _
        (by simpa [finrank_euclideanSpace] using hl))
      ⟨(U : Matrix (Fin m) (Fin m) ℂ).map star, unitary_map_star _ U.property⟩
      ⟨(V : Matrix (Fin n) (Fin n) ℂ).map star, unitary_map_star _ V.property⟩
      ?_ j'
    let D : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun (i : Fin m) (l : Fin n) ↦
      if (i : ℕ) = l then ((Matrix.toEuclideanLin A).singularValues l : ℂ) else 0
    have hA' : A = (U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := hA
    have hmap : A.map star = Matrix.map
        ((U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
        (starRingEnd ℂ) := by
      rw [hA']
      rfl
    rw [hmap, matrix_map_ringHom_mul (starRingEnd ℂ), matrix_map_ringHom_mul (starRingEnd ℂ),
      matrix_map_conjTranspose_star,
      rectDiag_map_star (fun l : Fin n ↦ (Matrix.toEuclideanLin A).singularValues l)]
    rfl
  · have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ j := by
      simpa [finrank_euclideanSpace] using hj
    rw [LinearMap.singularValues_of_finrank_le _ hn,
      LinearMap.singularValues_of_finrank_le _ hn]

private lemma zmod_neg_val_eq {N : ℕ} [NeZero N] (m : ZMod N) (hm : m.val ≠ 0) :
    (-m).val = N - m.val := by
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ ZMod.val_zero)
  rw [ZMod.neg_val, ite_eq_right (fun h ↦ (hm0 h).elim)]

private lemma zmod_self_neg_iff {N : ℕ} [NeZero N] (m : ZMod N) :
    (m.val = 0 ∨ 2 * m.val = N) ↔ (-m = m) := by
  have hlt := ZMod.val_lt m
  constructor
  · rintro (h0 | hhalf)
    · have hm0 : m = 0 := by
        rw [← ZMod.natCast_zmod_val m, h0, Nat.cast_zero]
      rw [hm0, neg_zero]
    · apply ZMod.val_injective
      rw [zmod_neg_val_eq m (by omega)]
      omega
  · intro hneg
    by_cases hm0 : m.val = 0
    · exact Or.inl hm0
    · right
      have hval := congrArg ZMod.val hneg
      rw [zmod_neg_val_eq m hm0] at hval
      omega

private lemma conjSymm_piecewise_unitary {N n : ℕ} [NeZero N]
    (R : ZMod N → Matrix (Fin n) (Fin n) ℝ)
    (C : ZMod N → Matrix (Fin n) (Fin n) ℂ) (m : ZMod N) :
    (if (-m).val = 0 ∨ 2 * (-m).val = N then (R (-m)).map Complex.ofReal
      else if 2 * (-m).val < N then C (-m)
      else (C (- -m)).map star) =
    (if m.val = 0 ∨ 2 * m.val = N then (R m).map Complex.ofReal
      else if 2 * m.val < N then C m
      else (C (-m)).map star).map star := by
  have hlt := ZMod.val_lt m
  by_cases h1 : m.val = 0 ∨ 2 * m.val = N
  · have h1' : (-m).val = 0 ∨ 2 * (-m).val = N := by
      rwa [zmod_self_neg_iff (-m), neg_neg, eq_comm, ← zmod_self_neg_iff m]
    simp only [h1, h1', ↓reduceIte]
    rw [(zmod_self_neg_iff m).mp h1]
    ext i j; simp
  · have hm0 : m.val ≠ 0 := fun h0 ↦ h1 (Or.inl h0)
    have h1' : ¬ ((-m).val = 0 ∨ 2 * (-m).val = N) := by
      rwa [zmod_self_neg_iff (-m), neg_neg, eq_comm, ← zmod_self_neg_iff m]
    by_cases h2 : 2 * m.val < N
    · have h2' : ¬ (2 * (-m).val < N) := by
        rw [zmod_neg_val_eq m hm0]
        omega
      simp only [h1, h1', h2, h2', ↓reduceIte, neg_neg]
    · have h2' : 2 * (-m).val < N := by
        rw [zmod_neg_val_eq m hm0]
        omega
      simp only [h1, h1', h2, h2', ↓reduceIte]
      ext i j; simp

/-- **Tensor Singular Value Decomposition (T-SVD)** (Kilmer–Martin 2011):
every third-order real tensor `X : Tensor3 N₁ N₂ N₃ ℝ` (`[NeZero N₃]`) factors as
`X = tMul (tMul U S) (tTranspose V)`, where `U` and `V` are orthogonal tensors and `S` is an
f-diagonal real tensor whose mode-3 Fourier slices carry the ordered singular values of `fft3 X k`.
-/
theorem exists_tsvd {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    ∃ (U : Tensor3 N₁ N₁ N₃ ℝ) (S : Tensor3 N₁ N₂ N₃ ℝ) (V : Tensor3 N₂ N₂ N₃ ℝ),
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonal S ∧
        X = tMul (tMul U S) (tTranspose V) ∧
        ∀ k : Fin N₃, ∀ i : Fin N₁, ∀ j : Fin N₂,
          fft3 S k i j = if (i : ℕ) = j then
            ((Matrix.toEuclideanLin (fft3 X k)).singularValues j : ℂ) else 0 := by
  classical
  let e := ZMod.finEquiv N₃
  let F : ZMod N₃ → Matrix (Fin N₁) (Fin N₂) ℂ := fun m ↦ fft3 X (e.symm m)
  let rSVD : ∀ m : ZMod N₃,
      Matrix.unitaryGroup (Fin N₁) ℝ × Matrix.unitaryGroup (Fin N₂) ℝ := fun m ↦
    let Fr : Matrix (Fin N₁) (Fin N₂) ℝ := (F m).map Complex.re
    ⟨Classical.choose (exists_unitary_mul_rectDiagonal_mul_unitary Fr),
      Classical.choose (Classical.choose_spec (exists_unitary_mul_rectDiagonal_mul_unitary Fr))⟩
  let cSVD : ∀ m : ZMod N₃,
      Matrix.unitaryGroup (Fin N₁) ℂ × Matrix.unitaryGroup (Fin N₂) ℂ := fun m ↦
    ⟨Classical.choose (exists_unitary_mul_rectDiagonal_mul_unitary (F m)),
      Classical.choose (Classical.choose_spec
        (exists_unitary_mul_rectDiagonal_mul_unitary (F m)))⟩
  let Uhat : ZMod N₃ → Matrix (Fin N₁) (Fin N₁) ℂ := fun m ↦
    if m.val = 0 ∨ 2 * m.val = N₃ then
      ((rSVD m).1 : Matrix (Fin N₁) (Fin N₁) ℝ).map Complex.ofReal
    else if 2 * m.val < N₃ then
      ((cSVD m).1 : Matrix (Fin N₁) (Fin N₁) ℂ)
    else
      ((cSVD (-m)).1 : Matrix (Fin N₁) (Fin N₁) ℂ).map star
  let Vhat : ZMod N₃ → Matrix (Fin N₂) (Fin N₂) ℂ := fun m ↦
    if m.val = 0 ∨ 2 * m.val = N₃ then
      ((rSVD m).2 : Matrix (Fin N₂) (Fin N₂) ℝ).map Complex.ofReal
    else if 2 * m.val < N₃ then
      ((cSVD m).2 : Matrix (Fin N₂) (Fin N₂) ℂ)
    else
      ((cSVD (-m)).2 : Matrix (Fin N₂) (Fin N₂) ℂ).map star
  let dHat : ZMod N₃ → Fin N₂ → ℝ := fun m j ↦
    if m.val = 0 ∨ 2 * m.val = N₃ then
      (Matrix.toEuclideanLin ((F m).map Complex.re)).singularValues j
    else if 2 * m.val < N₃ then
      (Matrix.toEuclideanLin (F m)).singularValues j
    else
      (Matrix.toEuclideanLin (F (-m))).singularValues j
  let Shat : ZMod N₃ → Matrix (Fin N₁) (Fin N₂) ℂ := fun m ↦
    Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
      if (i : ℕ) = j then (dHat m j : ℂ) else 0
  have hU_unit : ∀ m : ZMod N₃, Uhat m ∈ Matrix.unitaryGroup (Fin N₁) ℂ := by
    intro m
    dsimp only [Uhat]
    split_ifs
    · exact ofReal_map_mem_unitaryGroup _
    · exact (cSVD m).1.property
    · exact unitary_map_star _ (cSVD (-m)).1.property
  have hV_unit : ∀ m : ZMod N₃, Vhat m ∈ Matrix.unitaryGroup (Fin N₂) ℂ := by
    intro m
    dsimp only [Vhat]
    split_ifs
    · exact ofReal_map_mem_unitaryGroup _
    · exact (cSVD m).2.property
    · exact unitary_map_star _ (cSVD (-m)).2.property
  have hF_conj : ∀ m : ZMod N₃, F (-m) = (F m).map star :=
    fun m ↦ fft3_neg_eq_map_star X m
  have hF_fact : ∀ m : ZMod N₃, F m = Uhat m * Shat m * (Vhat m)ᴴ := by
    intro m
    dsimp only [Uhat, Shat, Vhat]
    split_ifs with h1 h2
    · have hself : -m = m := (zmod_self_neg_iff m).mp h1
      have hFreal : F m = ((F m).map Complex.re).map Complex.ofReal := by
        ext i j
        have hij := congrFun (congrFun (hF_conj m) i) j
        rw [hself, Matrix.map_apply] at hij
        refine Complex.ext rfl ?_
        simp [Complex.conj_eq_iff_im.mp hij.symm]
      let Dr : Matrix (Fin N₁) (Fin N₂) ℝ := Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
        if (i : ℕ) = j then (Matrix.toEuclideanLin ((F m).map Complex.re)).singularValues j else 0
      have hrspec : (F m).map Complex.re =
          ((rSVD m).1 : Matrix (Fin N₁) (Fin N₁) ℝ) * Dr *
            ((rSVD m).2 : Matrix (Fin N₂) (Fin N₂) ℝ)ᴴ :=
        Classical.choose_spec (Classical.choose_spec
          (exists_unitary_mul_rectDiagonal_mul_unitary ((F m).map Complex.re)))
      have hS1 : (Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
          if (i : ℕ) = j then (dHat m j : ℂ) else 0) = Dr.map Complex.ofReal := by
        ext i j
        simp only [Dr, Matrix.map_apply, Matrix.of_apply, dHat, ite_eq_left h1]
        split_ifs <;> simp
      rw [hS1, hFreal, hrspec, matrix_map_ofReal_mul, matrix_map_ofReal_mul,
        matrix_map_conjTranspose_ofReal]
    · have hc := Classical.choose_spec (Classical.choose_spec
        (exists_unitary_mul_rectDiagonal_mul_unitary (F m)))
      change F m = ((cSVD m).1 : Matrix (Fin N₁) (Fin N₁) ℂ) * _ *
        ((cSVD m).2 : Matrix (Fin N₂) (Fin N₂) ℂ)ᴴ at hc
      have hS2 : (Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
          if (i : ℕ) = j then (dHat m j : ℂ) else 0) =
          Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
            if (i : ℕ) = j then ((Matrix.toEuclideanLin (F m)).singularValues j : ℂ) else 0 := by
        ext i j
        simp only [Matrix.of_apply, dHat, ite_eq_right (fun h ↦ (h1 h).elim), ite_eq_left h2]
      rw [hS2]
      exact hc
    · let Dm : Matrix (Fin N₁) (Fin N₂) ℂ := Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
        if (i : ℕ) = j then ((Matrix.toEuclideanLin (F (-m))).singularValues j : ℂ) else 0
      have hc : F (-m) = ((cSVD (-m)).1 : Matrix (Fin N₁) (Fin N₁) ℂ) * Dm *
          ((cSVD (-m)).2 : Matrix (Fin N₂) (Fin N₂) ℂ)ᴴ :=
        Classical.choose_spec (Classical.choose_spec
          (exists_unitary_mul_rectDiagonal_mul_unitary (F (-m))))
      have hF' : F m = (F (-m)).map star := by
        have h := hF_conj (-m)
        rwa [neg_neg] at h
      have hS3 : (Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
          if (i : ℕ) = j then (dHat m j : ℂ) else 0) = Dm := by
        ext i j
        simp only [Dm, Matrix.of_apply, dHat, ite_eq_right (fun h ↦ (h1 h).elim),
          ite_eq_right (fun h ↦ (h2 h).elim)]
      have hFmap : F m = Matrix.map
          (((cSVD (-m)).1 : Matrix (Fin N₁) (Fin N₁) ℂ) * Dm *
            ((cSVD (-m)).2 : Matrix (Fin N₂) (Fin N₂) ℂ)ᴴ) (starRingEnd ℂ) := by
        rw [← hc, hF']
        rfl
      rw [hS3, hFmap, matrix_map_ringHom_mul (starRingEnd ℂ),
        matrix_map_ringHom_mul (starRingEnd ℂ), matrix_map_conjTranspose_star,
        rectDiag_map_star (fun j : Fin N₂ ↦ (Matrix.toEuclideanLin (F (-m))).singularValues j)]
      rfl
  have hd_nonneg : ∀ m : ZMod N₃, ∀ j : Fin N₂, 0 ≤ dHat m j := by
    intro m j
    dsimp only [dHat]
    split_ifs <;> exact LinearMap.singularValues_nonneg _ _
  have hd_anti : ∀ m : ZMod N₃, Antitone (dHat m) := by
    intro m a b hab
    dsimp only [dHat]
    split_ifs <;> exact LinearMap.singularValues_antitone _ hab
  have hd_zero : ∀ m : ZMod N₃, ∀ j : Fin N₂, N₁ ≤ (j : ℕ) → dHat m j = 0 := by
    intro m j hj
    have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin N₁)) ≤ j := by
      simpa [finrank_euclideanSpace] using hj
    have hfrR : Module.finrank ℝ (EuclideanSpace ℝ (Fin N₁)) ≤ j := by
      simpa [finrank_euclideanSpace] using hj
    dsimp only [dHat]
    split_ifs
    · exact LinearMap.singularValues_of_finrank_le_right _ hfrR
    · exact LinearMap.singularValues_of_finrank_le_right _ hfr
    · exact LinearMap.singularValues_of_finrank_le_right _ hfr
  have hd_eq : ∀ m : ZMod N₃, ∀ j : Fin N₂,
      dHat m j = (Matrix.toEuclideanLin (F m)).singularValues j := fun m j ↦
    (singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
      (F m) (dHat m) (hd_nonneg m) (hd_anti m) (hd_zero m)
      ⟨Uhat m, hU_unit m⟩ ⟨Vhat m, hV_unit m⟩ (hF_fact m) j).symm
  have hU_conj : ∀ m : ZMod N₃, Uhat (-m) = (Uhat m).map star := fun m ↦
    conjSymm_piecewise_unitary
      (fun k : ZMod N₃ ↦ ((rSVD k).1 : Matrix (Fin N₁) (Fin N₁) ℝ))
      (fun k : ZMod N₃ ↦ ((cSVD k).1 : Matrix (Fin N₁) (Fin N₁) ℂ)) m
  have hV_conj : ∀ m : ZMod N₃, Vhat (-m) = (Vhat m).map star := fun m ↦
    conjSymm_piecewise_unitary
      (fun k : ZMod N₃ ↦ ((rSVD k).2 : Matrix (Fin N₂) (Fin N₂) ℝ))
      (fun k : ZMod N₃ ↦ ((cSVD k).2 : Matrix (Fin N₂) (Fin N₂) ℂ)) m
  have hS_conj : ∀ m : ZMod N₃, Shat (-m) = (Shat m).map star := by
    intro m
    have hdneg : dHat (-m) = dHat m := by
      ext j
      rw [hd_eq (-m) j, hd_eq m j, hF_conj m, singularValues_toEuclideanLin_map_star]
    have hS1 : Shat (-m) = Shat m := by
      ext i j
      simp [Shat, hdneg]
    rw [hS1]
    exact (rectDiag_map_star (dHat m)).symm
  let U : Tensor3 N₁ N₁ N₃ ℝ := (ifft3 (fun k ↦ Uhat (e k))).map Complex.re
  let S : Tensor3 N₁ N₂ N₃ ℝ := (ifft3 (fun k ↦ Shat (e k))).map Complex.re
  let V : Tensor3 N₂ N₂ N₃ ℝ := (ifft3 (fun k ↦ Vhat (e k))).map Complex.re
  have hU_fft : ∀ k : Fin N₃, fft3 U k = Uhat (e k) := fun k ↦
    congrFun (fft3_ifft3 (fun m ↦ by simpa [e] using hU_conj m)) k
  have hS_fft : ∀ k : Fin N₃, fft3 S k = Shat (e k) := fun k ↦
    congrFun (fft3_ifft3 (fun m ↦ by simpa [e] using hS_conj m)) k
  have hV_fft : ∀ k : Fin N₃, fft3 V k = Vhat (e k) := fun k ↦
    congrFun (fft3_ifft3 (fun m ↦ by simpa [e] using hV_conj m)) k
  refine ⟨U, S, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOrthogonalTensor_iff_unitary]
    intro k
    rw [hU_fft]
    exact hU_unit (e k)
  · rw [isOrthogonalTensor_iff_unitary]
    intro k
    rw [hV_fft]
    exact hV_unit (e k)
  · rw [isFDiagonal_iff_fft3]
    intro k i j hij
    rw [hS_fft]
    simp [Shat, hij]
  · apply fft3_injective
    ext k i j
    simp only [fft3_tMul, fft3_tTranspose, hU_fft, hS_fft, hV_fft]
    have hk := hF_fact (e k)
    simp only [F, RingEquiv.symm_apply_apply] at hk
    rw [hk]
  · intro k i j
    rw [hS_fft]
    simp only [Shat, Matrix.of_apply]
    split_ifs with hij
    · rw [hd_eq (e k) j]
      simp [F, e]
    · rfl

end Matrix.TProduct

end
