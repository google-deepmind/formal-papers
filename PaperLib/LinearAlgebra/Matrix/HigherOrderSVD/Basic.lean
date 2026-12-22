module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Higher-Order Singular Value Decomposition (HOSVD)

This module develops the Higher-Order Singular Value Decomposition (HOSVD) of finite multiway
tensors `H : ((k : Fin d) → Fin (n k)) → 𝕜` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) inside
`namespace PaperLib.Matrix`, following De Lathauwer, De Moor, and Vandewalle.

## Main declarations

* `PaperLib.Matrix.modeSlice`, `PaperLib.Matrix.modeSliceInner`,
  `PaperLib.Matrix.modeSliceNormSq`, `PaperLib.Matrix.modeSliceNorm`:
  mode-`k` subtensor slices, their sesquilinear inner products, squared Frobenius norms, and
  Frobenius norms, together with their link to `Matrix.modeUnfold` and
  `(modeUnfold k H) * (modeUnfold k H)ᴴ`.
* `PaperLib.Matrix.IsAllOrthogonal`, `PaperLib.Matrix.IsModeOrdered`, `PaperLib.Matrix.IsHOSVD`:
  all-orthogonality of mode subtensors, nonincreasing mode-slice energy ordering, and the bundled
  HOSVD predicate `H = multilinearContract (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)) S`
  with unitary mode factors `V k : Matrix.unitaryGroup (Fin (n k)) 𝕜`.
* `PaperLib.Matrix.conjTranspose_modeKronOp`, `PaperLib.Matrix.transpose_mem_unitaryGroup`,
  `PaperLib.Matrix.modeKronOp_mem_unitaryGroup`,
  `PaperLib.Matrix.transpose_modeKronOp_mem_unitaryGroup`,
  `PaperLib.Matrix.modeUnfold_eq_of_isHOSVD`,
  `PaperLib.Matrix.modeUnfold_mul_conjTranspose_eq_diagonal_of_isAllOrthogonal`: unitary Kronecker
  product closure and mode-`k` unfolding diagonalization of HOSVD core tensors.
* `PaperLib.Matrix.exists_isHOSVD`,
  `PaperLib.Matrix.modeSliceNormSq_eq_singularValues_sq_of_isHOSVD`,
  `PaperLib.Matrix.modeSliceNorm_eq_singularValues_of_isHOSVD`,
  `PaperLib.Matrix.modeSliceNorm_eq_of_isHOSVD`,
  `PaperLib.Matrix.singularValues_modeUnfold_multilinearContract_unitary`,
  `PaperLib.Matrix.isHOSVD_multilinearContract_unitary`,
  `PaperLib.Matrix.isHOSVD_permuteModes`, `PaperLib.Matrix.isHOSVD_permuteModes_cuboid`:
  constructive existence of the HOSVD for all orders `d : ℕ` and dimensions `n : Fin d → ℕ`,
  uniqueness of mode-`k` singular values (identified with
  `(toEuclideanLin (modeUnfold k H)).singularValues`), invariance under all-mode unitary
  transformations, and equivariance under mode permutations.
* `PaperLib.Matrix.diagTensorFinTwoThree`, `PaperLib.Matrix.isHOSVD_diag_fin_two_three`,
  `PaperLib.Matrix.not_isAllOrthogonal_fin_two_three`,
  `PaperLib.Matrix.not_isModeOrdered_fin_two_three`:
  concrete `2 × 2 × 2` positive and negative non-vacuity witnesses.

## References

* Isaac Dobes, Naihuan Jing, *Qubits as Hypermatrices and Entanglement*, arXiv:2312.06944 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped InnerProductSpace

/-! ### 1. Mode subtensors, slice inner products, all-orthogonality, ordering, and HOSVD -/

section ModeSlices

section GeneralRing

/-- Mode-`k` subtensor slice obtained by fixing the `k`-th coordinate of `H` to `α : Fin (n k)`
and varying the complementary multi-index `rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.1)`. -/
def modeSlice {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) → R :=
  fun rest ↦ modeUnfold k H α rest

/-- Definitional expansion of `PaperLib.Matrix.modeSlice`. -/
theorem modeSlice_def {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    modeSlice H k α = fun rest ↦ modeUnfold k H α rest := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.modeSlice`. -/
@[simp, grind =] theorem modeSlice_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k))
    (rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.val)) :
    modeSlice H k α rest = H fun j ↦ if h : j = k then h ▸ α else rest ⟨j, h⟩ := by rfl

/-- Identification of `PaperLib.Matrix.modeSlice` with rows of `Matrix.modeUnfold`. -/
theorem modeSlice_eq_modeUnfold {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k))
    (rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.val)) :
    modeSlice H k α rest = modeUnfold k H α rest := by rfl

/-- Mode-`k` slicing sends the zero tensor to `0`. -/
@[simp, grind =] theorem modeSlice_zero {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (k : Fin d) (α : Fin (n k)) :
    modeSlice (0 : ((k : Fin d) → Fin (n k)) → R) k α = 0 := by rfl

/-- Mode-`k` slicing is additive in the tensor argument. -/
theorem modeSlice_add {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Add R]
    (H₁ H₂ : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    modeSlice (H₁ + H₂) k α = modeSlice H₁ k α + modeSlice H₂ k α := by rfl

/-- Mode-`k` slicing commutes with scalar multiplication. -/
theorem modeSlice_smul {d : ℕ} {n : Fin d → ℕ} {S R : Type*} [SMul S R] (c : S)
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    modeSlice (c • H) k α = c • modeSlice H k α := by rfl

/-- Mode-`k` slicing commutes with negation. -/
@[simp, grind =] theorem modeSlice_neg {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Neg R]
    (H : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    modeSlice (-H) k α = -modeSlice H k α := by rfl

/-- Mode-`k` slicing commutes with subtraction. -/
theorem modeSlice_sub {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Sub R]
    (H₁ H₂ : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) (α : Fin (n k)) :
    modeSlice (H₁ - H₂) k α = modeSlice H₁ k α - modeSlice H₂ k α := by rfl

end GeneralRing

section RCLikeSlices

/-- Sesquilinear inner product `dotProduct (star (modeSlice H k α)) (modeSlice H k β)` between
two mode-`k` subtensors of `H` over `𝕜 ∈ {ℝ, ℂ}`. -/
def modeSliceInner {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) : 𝕜 :=
  dotProduct (star (modeSlice H k α)) (modeSlice H k β)

/-- Definitional expansion of `PaperLib.Matrix.modeSliceInner`. -/
theorem modeSliceInner_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    modeSliceInner H k α β = dotProduct (star (modeSlice H k α)) (modeSlice H k β) := by rfl

/-- Sum expansion of `PaperLib.Matrix.modeSliceInner`. -/
theorem modeSliceInner_apply {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    modeSliceInner H k α β =
      ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.val),
        star (modeSlice H k α rest) * modeSlice H k β rest := by rfl

/-- Squared Frobenius norm of the `α`-th mode-`k` subtensor slice of `H`. -/
def modeSliceNormSq {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) : ℝ :=
  ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.val), ‖modeSlice H k α rest‖ ^ 2

/-- Definitional expansion of `PaperLib.Matrix.modeSliceNormSq`. -/
theorem modeSliceNormSq_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq H k α =
      ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.val), ‖modeSlice H k α rest‖ ^ 2 := by rfl

/-- Frobenius norm of the `α`-th mode-`k` subtensor slice of `H`. -/
noncomputable def modeSliceNorm {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) : ℝ :=
  Real.sqrt (modeSliceNormSq H k α)

/-- Definitional expansion of `PaperLib.Matrix.modeSliceNorm`. -/
theorem modeSliceNorm_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm H k α = Real.sqrt (modeSliceNormSq H k α) := by rfl

/-- Conjugate symmetry of `PaperLib.Matrix.modeSliceInner`. -/
theorem modeSliceInner_conj_symm {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    star (modeSliceInner H k α β) = modeSliceInner H k β α := by
  simp [modeSliceInner_apply, star_sum, mul_comm]

/-- `PaperLib.Matrix.modeSliceInner` vanishes on the zero tensor. -/
@[simp, grind =] theorem modeSliceInner_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : Fin d) (α β : Fin (n k)) :
    modeSliceInner (0 : ((k : Fin d) → Fin (n k)) → 𝕜) k α β = 0 := by
  simp [modeSliceInner_def]

/-- `PaperLib.Matrix.modeSliceInner` is invariant under negating the tensor. -/
@[simp, grind =] theorem modeSliceInner_neg {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    modeSliceInner (-H) k α β = modeSliceInner H k α β := by
  simp [modeSliceInner_def]

/-- Scaling the tensor scales `PaperLib.Matrix.modeSliceInner` by `star c * c`. -/
theorem modeSliceInner_smul {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    modeSliceInner (c • H) k α β = (star c * c) * modeSliceInner H k α β := by
  simp only [modeSliceInner_apply, modeSlice_smul, Pi.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `PaperLib.Matrix.modeSliceNormSq`. -/
theorem modeSliceNormSq_nonneg {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    0 ≤ modeSliceNormSq H k α :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `PaperLib.Matrix.modeSliceNormSq` vanishes on the zero tensor. -/
@[simp, grind =] theorem modeSliceNormSq_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq (0 : ((k : Fin d) → Fin (n k)) → 𝕜) k α = 0 := by
  simp [modeSliceNormSq_def]

/-- `PaperLib.Matrix.modeSliceNormSq` vanishes iff the slice is identically zero. -/
@[simp, grind =] theorem modeSliceNormSq_eq_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq H k α = 0 ↔ modeSlice H k α = 0 := by
  rw [modeSliceNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Scaling the tensor scales `PaperLib.Matrix.modeSliceNormSq` by `‖c‖ ^ 2`. -/
theorem modeSliceNormSq_smul {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq (c • H) k α = ‖c‖ ^ 2 * modeSliceNormSq H k α := by
  simp only [modeSliceNormSq_def, modeSlice_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]

/-- Nonnegativity of `PaperLib.Matrix.modeSliceNorm`. -/
theorem modeSliceNorm_nonneg {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    0 ≤ modeSliceNorm H k α :=
  Real.sqrt_nonneg _

/-- `PaperLib.Matrix.modeSliceNorm` vanishes on the zero tensor. -/
@[simp, grind =] theorem modeSliceNorm_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm (0 : ((k : Fin d) → Fin (n k)) → 𝕜) k α = 0 := by
  simp [modeSliceNorm_def]

/-- `PaperLib.Matrix.modeSliceNorm` vanishes iff the slice is identically zero. -/
@[simp, grind =] theorem modeSliceNorm_eq_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm H k α = 0 ↔ modeSlice H k α = 0 := by
  rw [modeSliceNorm_def, Real.sqrt_eq_zero (modeSliceNormSq_nonneg H k α), modeSliceNormSq_eq_zero]

/-- Squared `PaperLib.Matrix.modeSliceNorm` equals `PaperLib.Matrix.modeSliceNormSq`. -/
@[simp, grind =] theorem sq_modeSliceNorm {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm H k α ^ 2 = modeSliceNormSq H k α :=
  Real.sq_sqrt (modeSliceNormSq_nonneg H k α)

/-- Scaling the tensor scales `PaperLib.Matrix.modeSliceNorm` by `‖c‖`. -/
theorem modeSliceNorm_smul {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm (c • H) k α = ‖c‖ * modeSliceNorm H k α := by
  rw [modeSliceNorm_def, modeSliceNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), modeSliceNorm_def]

/-- Self-inner product of a mode-`k` slice equals its squared norm cast to `𝕜`. -/
theorem modeSliceInner_self_eq_modeSliceNormSq {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α : Fin (n k)) :
    modeSliceInner H k α α = (modeSliceNormSq H k α : 𝕜) := by
  simp only [modeSliceInner_apply, modeSliceNormSq_def, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  rw [← starRingEnd_apply, RCLike.conj_mul]
  norm_cast

/-- Entries of `(modeUnfold k H) * (modeUnfold k H)ᴴ` equal `modeSliceInner H k β α`. -/
theorem modeUnfold_mul_conjTranspose_apply {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    (modeUnfold k H * (modeUnfold k H)ᴴ) α β = modeSliceInner H k β α := by
  simp only [Matrix.mul_apply, conjTranspose_apply, modeSliceInner_apply, modeSlice_eq_modeUnfold]
  refine Finset.sum_congr rfl fun rest _ ↦ mul_comm _ _

/-- Entries of `((modeUnfold k H) * (modeUnfold k H)ᴴ)ᵀ` equal `modeSliceInner H k α β`. -/
theorem transpose_modeUnfold_mul_conjTranspose_apply {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) (α β : Fin (n k)) :
    ((modeUnfold k H * (modeUnfold k H)ᴴ)ᵀ) α β = modeSliceInner H k α β :=
  modeUnfold_mul_conjTranspose_apply H k β α

/-- Summing `modeSliceNormSq H k α` over `α : Fin (n k)` recovers total squared Frobenius energy.
-/
theorem sum_modeSliceNormSq_eq_sum_norm_sq {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) :
    (∑ α : Fin (n k), modeSliceNormSq H k α) =
      ∑ θ : (j : Fin d) → Fin (n j), ‖H θ‖ ^ 2 := by
  simp only [modeSliceNormSq_def, modeSlice_apply]
  let e : ((j : Fin d) → Fin (n j)) ≃
      Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) :=
    Equiv.piSplitAt k (fun j ↦ Fin (n j))
  have hsplit : (∑ θ : (j : Fin d) → Fin (n j), ‖H θ‖ ^ 2) =
      ∑ p : Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)),
        ‖H (fun j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩)‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun θ ↦ ?_
    congr 2
    refine congr_arg H (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  rw [hsplit, Fintype.sum_prod_type]

/-- A tensor `S` is *all-orthogonal* if distinct mode-`k` subtensor slices are orthogonal for every
mode `k : Fin d`. -/
def IsAllOrthogonal {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) : Prop :=
  ∀ (k : Fin d) (α β : Fin (n k)), α ≠ β → modeSliceInner S k α β = 0

/-- Definitional expansion of `PaperLib.Matrix.IsAllOrthogonal`. -/
theorem isAllOrthogonal_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) :
    IsAllOrthogonal S ↔ ∀ (k : Fin d) (α β : Fin (n k)), α ≠ β → modeSliceInner S k α β = 0 :=
  Iff.rfl

/-- The zero tensor is all-orthogonal. -/
@[simp] theorem isAllOrthogonal_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    IsAllOrthogonal (0 : ((k : Fin d) → Fin (n k)) → 𝕜) := by
  intro k α β _; simp

/-- Scalar multiplication preserves `PaperLib.Matrix.IsAllOrthogonal`. -/
theorem IsAllOrthogonal.smul {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsAllOrthogonal S) :
    IsAllOrthogonal (c • S) := by
  intro k α β hne
  rw [modeSliceInner_smul, hS k α β hne, mul_zero]

/-- Negation preserves `PaperLib.Matrix.IsAllOrthogonal`. -/
theorem IsAllOrthogonal.neg {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsAllOrthogonal S) :
    IsAllOrthogonal (-S) := by
  intro k α β hne
  rw [modeSliceInner_neg, hS k α β hne]

/-- A tensor `S` is *mode-ordered* if its mode-`k` slice energies `modeSliceNormSq S k α` are
nonincreasing in `α : Fin (n k)` for every mode `k : Fin d`. -/
def IsModeOrdered {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) : Prop :=
  ∀ (k : Fin d) (α β : Fin (n k)), α ≤ β → modeSliceNormSq S k β ≤ modeSliceNormSq S k α

/-- Definitional expansion of `PaperLib.Matrix.IsModeOrdered`. -/
theorem isModeOrdered_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) :
    IsModeOrdered S ↔
      ∀ (k : Fin d) (α β : Fin (n k)), α ≤ β → modeSliceNormSq S k β ≤ modeSliceNormSq S k α :=
  Iff.rfl

/-- The zero tensor is mode-ordered. -/
@[simp] theorem isModeOrdered_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    IsModeOrdered (0 : ((k : Fin d) → Fin (n k)) → 𝕜) := by
  intro k α β _; simp

/-- Mode-ordering implies `Antitone (modeSliceNormSq S k)` in every mode `k`. -/
theorem IsModeOrdered.antitone {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsModeOrdered S) (k : Fin d) :
    Antitone (modeSliceNormSq S k) :=
  hS k

/-- Mode-ordering implies `Antitone (modeSliceNorm S k)` in every mode `k`. -/
theorem IsModeOrdered.antitone_norm {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsModeOrdered S) (k : Fin d) :
    Antitone (modeSliceNorm S k) :=
  fun α β hle ↦ Real.sqrt_le_sqrt (hS k α β hle)

/-- Scalar multiplication preserves `PaperLib.Matrix.IsModeOrdered`. -/
theorem IsModeOrdered.smul {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsModeOrdered S) :
    IsModeOrdered (c • S) := by
  intro k α β hle
  rw [modeSliceNormSq_smul, modeSliceNormSq_smul]
  exact mul_le_mul_of_nonneg_left (hS k α β hle) (sq_nonneg _)

/-- `(V, S)` is a *Higher-Order Singular Value Decomposition (HOSVD)* of `H` if each `V k` is
unitary, `H = multilinearContract (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)) S`, and
the core tensor `S` is all-orthogonal and mode-ordered. -/
def IsHOSVD {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜)
    (V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) : Prop :=
  H = multilinearContract (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)) S ∧
    IsAllOrthogonal S ∧ IsModeOrdered S

/-- Definitional expansion of `PaperLib.Matrix.IsHOSVD`. -/
theorem isHOSVD_def {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜)
    (V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) :
    IsHOSVD H V S ↔
      H = multilinearContract (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)) S ∧
        IsAllOrthogonal S ∧ IsModeOrdered S :=
  Iff.rfl

/-- The zero tensor admits the trivial HOSVD with identity unitary factors and zero core. -/
theorem isHOSVD_zero {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    IsHOSVD (0 : ((k : Fin d) → Fin (n k)) → 𝕜) (fun _ ↦ 1) 0 :=
  ⟨by simp, isAllOrthogonal_zero, isModeOrdered_zero⟩

end RCLikeSlices

end ModeSlices

/-! ### 2. Unitary Kronecker products and mode-`k` unfolding factorizations -/

section UnfoldingAndUnitary

/-- Conjugate transpose distributes across `Matrix.modeKronOp`. -/
@[simp, grind =] theorem conjTranspose_modeKronOp {ι : Type*} [Fintype ι] {Ω Θ : ι → Type*}
    {R : Type*} [CommSemiring R] [StarRing R] (A : (k : ι) → Matrix (Ω k) (Θ k) R) :
    (modeKronOp A)ᴴ = modeKronOp (fun k ↦ (A k)ᴴ) := by
  ext i j; simp [conjTranspose_apply, star_prod]

/-- Over a commutative star ring, the transpose of a unitary matrix is unitary. -/
theorem transpose_mem_unitaryGroup {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [StarRing R] {U : Matrix α α R} (hU : U ∈ Matrix.unitaryGroup α R) :
    Uᵀ ∈ Matrix.unitaryGroup α R := by
  rw [mem_unitaryGroup_iff]
  ext i j
  have h := congr_fun (congr_fun (mem_unitaryGroup_iff'.mp hU) j) i
  simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.one_apply, mul_comm, eq_comm] using h

/-- The Kronecker product `Matrix.modeKronOp` of unitary matrices is unitary. -/
theorem modeKronOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : (j : ι) → Matrix.unitaryGroup (Θ j) 𝕜) :
    modeKronOp (fun j ↦ (U j : Matrix (Θ j) (Θ j) 𝕜)) ∈
      Matrix.unitaryGroup ((j : ι) → Θ j) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_modeKronOp, modeKronOp_mul]
  have h1 : (fun j ↦ (U j : Matrix (Θ j) (Θ j) 𝕜) * (U j : Matrix (Θ j) (Θ j) 𝕜)ᴴ) =
      fun _ ↦ 1 := funext fun j ↦ by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (U j).property
  rw [h1, modeKronOp_one]

/-- The transpose of `Matrix.modeKronOp` of unitary matrices is unitary. -/
theorem transpose_modeKronOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : (j : ι) → Matrix.unitaryGroup (Θ j) 𝕜) :
    (modeKronOp (fun j ↦ (U j : Matrix (Θ j) (Θ j) 𝕜)))ᵀ ∈
      Matrix.unitaryGroup ((j : ι) → Θ j) 𝕜 :=
  transpose_mem_unitaryGroup (modeKronOp_mem_unitaryGroup U)

/-- **Mode-`k` unfolding factorization of an HOSVD**: if `IsHOSVD H V S`, then for every
`k : Fin d`, `modeUnfold k H = V k * modeUnfold k S * (modeKronOp (fun j : {j // j ≠ k} ↦ V j.1))ᵀ`.
-/
theorem modeUnfold_eq_of_isHOSVD {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h : IsHOSVD H V S) (k : Fin d) :
    modeUnfold k H = (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜) * modeUnfold k S *
      (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦
        (V j.val : Matrix (Fin (n j.val)) (Fin (n j.val)) 𝕜)))ᵀ := by
  rw [h.1]
  exact modeUnfold_multilinearContract k (fun j ↦ (V j : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) S

/-- If `S` is all-orthogonal, then `(modeUnfold k S) * (modeUnfold k S)ᴴ` is diagonal with
entries `modeSliceNormSq S k α`. -/
theorem modeUnfold_mul_conjTranspose_eq_diagonal_of_isAllOrthogonal
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (hS : IsAllOrthogonal S) (k : Fin d) :
    (modeUnfold k S) * (modeUnfold k S)ᴴ = diagonal (fun α ↦ (modeSliceNormSq S k α : 𝕜)) := by
  ext α β
  rw [modeUnfold_mul_conjTranspose_apply]
  rcases eq_or_ne α β with rfl | hne
  · rw [modeSliceInner_self_eq_modeSliceNormSq, diagonal_apply_eq]
  · rw [hS k β α hne.symm, diagonal_apply_ne _ hne]

/-- Characterization of `PaperLib.Matrix.IsAllOrthogonal` via diagonal row Gram matrices of mode
unfoldings. -/
theorem isAllOrthogonal_iff_modeUnfold_mul_conjTranspose_eq_diagonal
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : ((k : Fin d) → Fin (n k)) → 𝕜) :
    IsAllOrthogonal S ↔
      ∀ k : Fin d, (modeUnfold k S) * (modeUnfold k S)ᴴ =
        diagonal (fun α ↦ (modeSliceNormSq S k α : 𝕜)) := by
  refine ⟨fun hS k ↦ modeUnfold_mul_conjTranspose_eq_diagonal_of_isAllOrthogonal hS k, ?_⟩
  intro hdiag k α β hne
  have hentry := congr_fun (congr_fun (hdiag k) β) α
  rw [modeUnfold_mul_conjTranspose_apply, diagonal_apply_ne _ hne.symm] at hentry
  exact hentry

end UnfoldingAndUnitary

/-! ### 3. Existence, singular-value uniqueness, unitary invariance, and mode permutations -/

section ExistenceAndUniqueness

private lemma conjTranspose_eigenvector_mul_self_mul {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.IsHermitian) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr hM
    let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = m :=
      (finrank_euclideanSpace).trans (Fintype.card_fin m)
    let b := hT.eigenvectorBasis hn
    let Vmat : Matrix (Fin m) (Fin m) 𝕜 :=
      (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix b.toBasis
    Vmatᴴ * M * Vmat = diagonal (fun α ↦ (hT.eigenvalues hn α : 𝕜)) := by
  intro hT hn b Vmat
  set μ : Fin m → ℝ := hT.eigenvalues hn
  have hV_col : ∀ j : Fin m, Vmat *ᵥ Pi.single j 1 = (b j).ofLp := fun j ↦ by
    ext i
    rw [mulVec_single_one]
    rfl
  have hV_star : ∀ j : Fin m, Vmatᴴ *ᵥ (b j).ofLp = Pi.single j 1 := fun j ↦ by
    ext i
    simp only [mulVec, dotProduct, conjTranspose_apply]
    have hinner : (∑ x : Fin m, star (Vmat x i) * (b j).ofLp x) = ⟪b i, b j⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal i j, Pi.single_apply, eq_comm]
  have hM_eig : ∀ j : Fin m, M *ᵥ (b j).ofLp = (μ j : 𝕜) • (b j).ofLp := fun j ↦ by
    have happ := hT.apply_eigenvectorBasis hn j
    ext i
    have hi := congr_arg (fun x : EuclideanSpace 𝕜 (Fin m) ↦ x.ofLp i) happ
    change (M *ᵥ (hT.eigenvectorBasis hn j).ofLp) i =
      ((hT.eigenvalues hn j : 𝕜) • (hT.eigenvectorBasis hn j).ofLp) i
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul] using hi
  ext i j
  have hcol : ((Vmatᴴ * M * Vmat) *ᵥ Pi.single j 1) i =
      (diagonal (fun α ↦ (μ α : 𝕜)) *ᵥ Pi.single j 1) i := by
    rw [← mulVec_mulVec, hV_col j, ← mulVec_mulVec, hM_eig j, mulVec_smul, hV_star j,
      mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  simpa only [mulVec_single_one, col_apply] using hcol

/-- **Existence of the Higher-Order Singular Value Decomposition (HOSVD)**: every finite
multiway tensor `H : ((k : Fin d) → Fin (n k)) → 𝕜` over `𝕜 ∈ {ℝ, ℂ}` admits unitary mode
matrices `V k : Matrix.unitaryGroup (Fin (n k)) 𝕜` and an all-orthogonal, mode-ordered core
tensor `S` such that `H = multilinearContract (fun k ↦ (V k : Matrix _ _ 𝕜)) S`. -/
theorem exists_isHOSVD {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) :
    ∃ (V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
      (S : ((k : Fin d) → Fin (n k)) → 𝕜), IsHOSVD H V S := by
  let A : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) 𝕜 :=
    fun k ↦ modeUnfold k H * (modeUnfold k H)ᴴ
  have hHerm : ∀ k : Fin d, (A k).IsHermitian :=
    fun k ↦ isHermitian_mul_conjTranspose_self (modeUnfold k H)
  have hT : ∀ k : Fin d, (toEuclideanLin (A k)).IsSymmetric :=
    fun k ↦ isSymmetric_toEuclideanLin_iff.mpr (hHerm k)
  have hn : ∀ k : Fin d, Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (n k))) = n k :=
    fun k ↦ (finrank_euclideanSpace).trans (Fintype.card_fin (n k))
  let b : ∀ k : Fin d, OrthonormalBasis (Fin (n k)) 𝕜 (EuclideanSpace 𝕜 (Fin (n k))) :=
    fun k ↦ (hT k).eigenvectorBasis (hn k)
  let V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜 := fun k ↦
    ⟨(EuclideanSpace.basisFun (Fin (n k)) 𝕜).toBasis.toMatrix (b k).toBasis,
      (EuclideanSpace.basisFun (Fin (n k)) 𝕜).toMatrix_orthonormalBasis_mem_unitary (b k)⟩
  let S : ((k : Fin d) → Fin (n k)) → 𝕜 :=
    multilinearContract (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)ᴴ) H
  have hS_gram : ∀ k : Fin d,
      modeUnfold k S * (modeUnfold k S)ᴴ =
        diagonal (fun α ↦ ((hT k).eigenvalues (hn k) α : 𝕜)) := fun k ↦ by
    let Vk : Matrix (Fin (n k)) (Fin (n k)) 𝕜 := V k
    let W := (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦
      (V j.val : Matrix (Fin (n j.val)) (Fin (n j.val)) 𝕜)ᴴ))ᵀ
    have hunf : modeUnfold k S = Vkᴴ * modeUnfold k H * W :=
      modeUnfold_multilinearContract k
        (fun j ↦ (V j : Matrix (Fin (n j)) (Fin (n j)) 𝕜)ᴴ) H
    let Vrest : (j : {j : Fin d // j ≠ k}) → Matrix.unitaryGroup (Fin (n j.val)) 𝕜 :=
      fun j ↦ star (V j.val)
    have hW_mem := transpose_modeKronOp_mem_unitaryGroup Vrest
    have hW_mul : W * Wᴴ = 1 := by
      simpa [W, Vrest, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW_mem
    calc modeUnfold k S * (modeUnfold k S)ᴴ
        = (Vkᴴ * modeUnfold k H * W) * (Vkᴴ * modeUnfold k H * W)ᴴ := by
          rw [hunf]
      _ = Vkᴴ * modeUnfold k H * (W * Wᴴ) * (modeUnfold k H)ᴴ * Vk := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vkᴴ * A k * Vk := by
          rw [hW_mul, Matrix.mul_one]
          simp only [A, Matrix.mul_assoc]
      _ = diagonal (fun α ↦ ((hT k).eigenvalues (hn k) α : 𝕜)) :=
          conjTranspose_eigenvector_mul_self_mul (hHerm k)
  refine ⟨V, S, ?_, ?_, ?_⟩
  · rw [multilinearContract_multilinearContract]
    have hVV : (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜) *
        (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)ᴴ) = fun _ ↦ 1 :=
      funext fun k ↦ by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (V k).property
    rw [hVV, multilinearContract_one]
  · rw [isAllOrthogonal_iff_modeUnfold_mul_conjTranspose_eq_diagonal]
    intro k
    rw [hS_gram k]
    congr 1
    funext α
    have hdiag := congr_fun (congr_fun (hS_gram k) α) α
    rw [modeUnfold_mul_conjTranspose_apply, modeSliceInner_self_eq_modeSliceNormSq,
      diagonal_apply_eq] at hdiag
    exact hdiag.symm
  · intro k α β hle
    have hnorm : ∀ γ : Fin (n k), modeSliceNormSq S k γ = (hT k).eigenvalues (hn k) γ := fun γ ↦ by
      have hdiag := congr_fun (congr_fun (hS_gram k) γ) γ
      rw [modeUnfold_mul_conjTranspose_apply, modeSliceInner_self_eq_modeSliceNormSq,
        diagonal_apply_eq] at hdiag
      exact RCLike.ofReal_inj.mp hdiag
    rw [hnorm α, hnorm β]
    exact (hT k).eigenvalues_antitone (hn k) hle

/-- **Squared singular-value identification for HOSVD**: in any HOSVD `(V, S)` of `H`, the
squared Frobenius norm `modeSliceNormSq S k α` of the `α`-th mode-`k` core slice equals the
square of the `α`-th singular value `(toEuclideanLin (modeUnfold k H)).singularValues α`. -/
theorem modeSliceNormSq_eq_singularValues_sq_of_isHOSVD
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h : IsHOSVD H V S) (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq S k α = ((toEuclideanLin (modeUnfold k H)).singularValues α) ^ 2 := by
  let M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) 𝕜 := modeUnfold k H
  let T := toEuclideanLin M
  let A := LinearMap.adjoint T
  let Vmat : Matrix (Fin (n k)) (Fin (n k)) 𝕜 := V k
  have hV_unit : Vmatᴴ * Vmat = 1 := by
    simpa [Vmat, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (V k).property
  let W := (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦
    (V j.val : Matrix (Fin (n j.val)) (Fin (n j.val)) 𝕜)))ᵀ
  have hW_mem := transpose_modeKronOp_mem_unitaryGroup
    (fun j : {j : Fin d // j ≠ k} ↦ V j.val)
  have hW_mul : W * Wᴴ = 1 := by
    simpa [W, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW_mem
  have hMMH : M * Mᴴ = Vmat * diagonal (fun γ ↦ (modeSliceNormSq S k γ : 𝕜)) * Vmatᴴ := by
    have hunf : M = Vmat * modeUnfold k S * W := modeUnfold_eq_of_isHOSVD h k
    calc M * Mᴴ
        = (Vmat * modeUnfold k S * W) * (Vmat * modeUnfold k S * W)ᴴ := by
          rw [hunf]
      _ = Vmat * modeUnfold k S * (W * Wᴴ) * (modeUnfold k S)ᴴ * Vmatᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Vmat * (modeUnfold k S * (modeUnfold k S)ᴴ) * Vmatᴴ := by
          rw [hW_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Vmat * diagonal (fun γ ↦ (modeSliceNormSq S k γ : 𝕜)) * Vmatᴴ := by
          rw [modeUnfold_mul_conjTranspose_eq_diagonal_of_isAllOrthogonal h.2.1 k]
  let v : Fin (n k) → EuclideanSpace 𝕜 (Fin (n k)) :=
    fun γ ↦ WithLp.toLp 2 (Vmat *ᵥ Pi.single γ 1)
  have hv_ortho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro γ₁ γ₂
    have h1 : (v γ₁).ofLp = Vmat *ᵥ Pi.single γ₁ 1 := rfl
    have h2 : (v γ₂).ofLp = Vmat *ᵥ Pi.single γ₂ 1 := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, h1, h2, star_mulVec,
      dotProduct_comm (Vmat *ᵥ _), dotProduct_mulVec, vecMul_vecMul, hV_unit, vecMul_one,
      dotProduct_single]
    simp [Pi.single_apply, eq_comm]
  let e : OrthonormalBasis (Fin (n k)) 𝕜 (EuclideanSpace 𝕜 (Fin (n k))) :=
    OrthonormalBasis.mk hv_ortho
      (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, finrank_euclideanSpace])).ge
  have he_apply : ∀ γ : Fin (n k), e γ = v γ := fun γ ↦ by
    rw [OrthonormalBasis.coe_mk]
  have he_eig : ∀ γ : Fin (n k),
      (LinearMap.adjoint A ∘ₗ A) (e γ) = (modeSliceNormSq S k γ : 𝕜) • e γ := fun γ ↦ by
    have hAA : LinearMap.adjoint A ∘ₗ A = toEuclideanLin (M * Mᴴ) := by
      ext x i
      have hadj : A = toEuclideanLin Mᴴ := (toEuclideanLin_conjTranspose_eq_adjoint M).symm
      have hcomp : LinearMap.adjoint A = T := LinearMap.adjoint_adjoint T
      rw [LinearMap.comp_apply, hcomp, hadj]
      simp [T, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    rw [hAA, he_apply γ]
    ext i
    have hmul : (M * Mᴴ) *ᵥ (Vmat *ᵥ Pi.single γ 1) =
        (modeSliceNormSq S k γ : 𝕜) • (Vmat *ᵥ Pi.single γ 1) := by
      have hv : Vmatᴴ *ᵥ (Vmat *ᵥ Pi.single γ 1) = Pi.single γ 1 := by
        have h1 := congr_arg (· *ᵥ Pi.single γ 1) hV_unit
        simpa only [mulVec_mulVec, one_mulVec] using h1
      rw [hMMH, ← mulVec_mulVec, ← mulVec_mulVec, hv, diagonal_mulVec_single]
      simp only [mul_one, mulVec_single, op_smul_eq_smul, one_smul]
    have hi := congr_fun hmul i
    simp only [v, toEuclideanLin, toLpLin_apply]
    exact hi
  have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e (h.2.2 k) he_eig α
  have hadj_sv : A.singularValues = T.singularValues := LinearMap.singularValues_adjoint T
  rw [← hsq, hadj_sv]

/-- **Singular-value identification for HOSVD**: in any HOSVD `(V, S)` of `H`, the Frobenius norm
`modeSliceNorm S k α` of the `α`-th mode-`k` core slice equals the `α`-th singular value
`(toEuclideanLin (modeUnfold k H)).singularValues α`. -/
theorem modeSliceNorm_eq_singularValues_of_isHOSVD
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h : IsHOSVD H V S) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm S k α = (toEuclideanLin (modeUnfold k H)).singularValues α := by
  rw [modeSliceNorm_def, modeSliceNormSq_eq_singularValues_sq_of_isHOSVD h k α,
    Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

/-- **Uniqueness of squared mode singular values across HOSVDs**: any two HOSVDs `(V₁, S₁)` and
`(V₂, S₂)` of the same tensor `H` have identical squared slice norms `modeSliceNormSq`. -/
theorem modeSliceNormSq_eq_of_isHOSVD {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V₁ V₂ : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S₁ S₂ : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h₁ : IsHOSVD H V₁ S₁) (h₂ : IsHOSVD H V₂ S₂) (k : Fin d) (α : Fin (n k)) :
    modeSliceNormSq S₁ k α = modeSliceNormSq S₂ k α := by
  rw [modeSliceNormSq_eq_singularValues_sq_of_isHOSVD h₁ k α,
    modeSliceNormSq_eq_singularValues_sq_of_isHOSVD h₂ k α]

/-- **Uniqueness of mode singular values across HOSVDs**: any two HOSVDs `(V₁, S₁)` and
`(V₂, S₂)` of the same tensor `H` have identical mode-`k` slice norms `modeSliceNorm`. -/
theorem modeSliceNorm_eq_of_isHOSVD {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V₁ V₂ : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S₁ S₂ : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h₁ : IsHOSVD H V₁ S₁) (h₂ : IsHOSVD H V₂ S₂) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm S₁ k α = modeSliceNorm S₂ k α := by
  rw [modeSliceNorm_eq_singularValues_of_isHOSVD h₁ k α,
    modeSliceNorm_eq_singularValues_of_isHOSVD h₂ k α]

end ExistenceAndUniqueness

section InvarianceAndPermutation

/-- **Unitary invariance of mode-`k` unfolding singular values**: transforming all modes of `H`
by unitary matrices `U k : Matrix.unitaryGroup (Fin (n k)) 𝕜` preserves all singular values of
`toEuclideanLin (modeUnfold k H)`. -/
theorem singularValues_modeUnfold_multilinearContract_unitary
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
    (H : ((k : Fin d) → Fin (n k)) → 𝕜) (k : Fin d) :
    (toEuclideanLin (modeUnfold k (multilinearContract
        (fun j ↦ (U j : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) H))).singularValues =
      (toEuclideanLin (modeUnfold k H)).singularValues := by
  rw [modeUnfold_multilinearContract]
  have hW : (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦
      (U j.val : Matrix (Fin (n j.val)) (Fin (n j.val)) 𝕜)))ᵀ ∈
      Matrix.unitaryGroup ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) 𝕜 := by
    convert transpose_modeKronOp_mem_unitaryGroup (fun j : {j : Fin d // j ≠ k} ↦ U j.val)
  let W : Matrix.unitaryGroup ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) 𝕜 := ⟨_, hW⟩
  change (toEuclideanLin ((U k : Matrix (Fin (n k)) (Fin (n k)) 𝕜) * modeUnfold k H *
      (W : Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j.val))
        ((j : {j : Fin d // j ≠ k}) → Fin (n j.val)) 𝕜))).singularValues =
    (toEuclideanLin (modeUnfold k H)).singularValues
  rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]

/-- Mode-`k` slice norms of any HOSVD core of `multilinearContract U H` equal those of `H` when
every `U k` is unitary. -/
theorem modeSliceNorm_eq_of_isHOSVD_multilinearContract_unitary
    {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V₁ V₂ : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S₁ S₂ : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h₁ : IsHOSVD (multilinearContract (fun j ↦ (U j : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) H)
      V₁ S₁)
    (h₂ : IsHOSVD H V₂ S₂) (k : Fin d) (α : Fin (n k)) :
    modeSliceNorm S₁ k α = modeSliceNorm S₂ k α := by
  rw [modeSliceNorm_eq_singularValues_of_isHOSVD h₁ k α,
    singularValues_modeUnfold_multilinearContract_unitary U H k,
    ← modeSliceNorm_eq_singularValues_of_isHOSVD h₂ k α]

/-- **Core invariance under all-mode unitary transformation**: if `(V, S)` is an HOSVD of `H` and
`U k` are unitary matrices, then `(fun k ↦ U k * V k, S)` is an HOSVD of `multilinearContract U H`.
-/
theorem isHOSVD_multilinearContract_unitary {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
    {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h : IsHOSVD H V S) :
    IsHOSVD (multilinearContract (fun j ↦ (U j : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) H)
      (fun k ↦ U k * V k) S := by
  refine ⟨?_, h.2.1, h.2.2⟩
  conv_lhs => rw [h.1]
  rw [multilinearContract_multilinearContract]
  rfl

/-- Mode permutation commutes with `Matrix.multilinearContract`. -/
theorem permuteModes_multilinearContract {d : ℕ} {n m : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (π : Equiv.Perm (Fin d))
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (S : ((k : Fin d) → Fin (n k)) → R) :
    permuteModes R π (multilinearContract U S) =
      multilinearContract (fun k' ↦ U (π k')) (permuteModes R π S) := by
  ext ω'
  simp only [permuteModes_apply, multilinearContract_apply]
  let e : ((k' : Fin d) → Fin (n (π k'))) ≃ ((k : Fin d) → Fin (n k)) :=
    Equiv.piCongrLeft (fun k ↦ Fin (n k)) π
  refine (e.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  congr 1
  refine (Equiv.prod_comp (π : Fin d ≃ Fin d) _).symm.trans ?_
  exact Finset.prod_congr rfl fun k' _ ↦ by
    rw [Equiv.piCongrLeft_apply_apply (fun k ↦ Fin (m k)) π ω' k',
      Equiv.piCongrLeft_apply_apply (fun k ↦ Fin (n k)) π θ' k']

private def permRestSubtypeEquiv {d : ℕ} (π : Equiv.Perm (Fin d)) (k' : Fin d) :
    {j' : Fin d // j' ≠ k'} ≃ {j : Fin d // j ≠ π k'} where
  toFun j' := ⟨π j'.val, π.injective.ne j'.property⟩
  invFun j := ⟨π.symm j.val, fun h ↦ j.property ((π.apply_symm_apply j.val).symm.trans
      (congr_arg π h))⟩
  left_inv j' := Subtype.ext (π.symm_apply_apply j'.val)
  right_inv j := Subtype.ext (π.apply_symm_apply j.val)

private def permRestDomEquiv {d : ℕ} (n : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (k' : Fin d) :
    ((j' : {j' : Fin d // j' ≠ k'}) → Fin (n (π j'.val))) ≃
      ((j : {j : Fin d // j ≠ π k'}) → Fin (n j.val)) :=
  Equiv.piCongrLeft (fun j : {j : Fin d // j ≠ π k'} ↦ Fin (n j.val))
    (permRestSubtypeEquiv π k')

private lemma modeSlice_permuteModes_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (π : Equiv.Perm (Fin d)) (S : ((k : Fin d) → Fin (n k)) → R)
    (k' : Fin d) (α : Fin (n (π k')))
    (rest' : (j' : {j' : Fin d // j' ≠ k'}) → Fin (n (π j'.val))) :
    modeSlice (permuteModes R π S) k' α rest' =
      modeSlice S (π k') α (permRestDomEquiv n π k' rest') := by
  simp only [modeSlice_apply, permuteModes_apply]
  refine congr_arg S (funext fun j ↦ ?_)
  obtain ⟨j', rfl⟩ := π.surjective j
  rw [Equiv.piCongrLeft_apply_apply]
  by_cases hj' : j' = k'
  · subst hj'; simp
  · have hne : π j' ≠ π k' := π.injective.ne hj'
    simp only [hj', hne, ↓reduceDIte]
    dsimp only [permRestDomEquiv]
    exact (Equiv.piCongrLeft_apply_apply
      (fun j : {j : Fin d // j ≠ π k'} ↦ Fin (n j.val))
      (permRestSubtypeEquiv π k') rest' ⟨j', hj'⟩).symm

/-- Mode permutation preserves `PaperLib.Matrix.IsAllOrthogonal`. -/
theorem isAllOrthogonal_permuteModes {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (π : Equiv.Perm (Fin d)) {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (hS : IsAllOrthogonal S) :
    IsAllOrthogonal (permuteModes 𝕜 π S) := by
  intro k' α β hne
  have hinner : modeSliceInner (permuteModes 𝕜 π S) k' α β = modeSliceInner S (π k') α β := by
    simp only [modeSliceInner_apply]
    simp_rw [modeSlice_permuteModes_apply]
    exact (permRestDomEquiv n π k').sum_comp
      (fun rest ↦ star (modeSlice S (π k') α rest) * modeSlice S (π k') β rest)
  rw [hinner]
  exact hS (π k') α β hne

/-- Mode permutation preserves `PaperLib.Matrix.IsModeOrdered`. -/
theorem isModeOrdered_permuteModes {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (π : Equiv.Perm (Fin d)) {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (hS : IsModeOrdered S) :
    IsModeOrdered (permuteModes 𝕜 π S) := by
  intro k' α β hle
  have hnorm : ∀ γ : Fin (n (π k')),
      modeSliceNormSq (permuteModes 𝕜 π S) k' γ = modeSliceNormSq S (π k') γ := fun γ ↦ by
    simp only [modeSliceNormSq_def]
    simp_rw [modeSlice_permuteModes_apply]
    exact (permRestDomEquiv n π k').sum_comp (fun rest ↦ ‖modeSlice S (π k') γ rest‖ ^ 2)
  rw [hnorm α, hnorm β]
  exact hS (π k') α β hle

/-- **Mode-permutation equivariance of HOSVD**: if `(V, S)` is an HOSVD of `H` and
`π : Equiv.Perm (Fin d)`, then `(fun k' ↦ V (π k'), permuteModes 𝕜 π S)` is an HOSVD of
`permuteModes 𝕜 π H`. -/
theorem isHOSVD_permuteModes {d : ℕ} {n : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (π : Equiv.Perm (Fin d)) {H : ((k : Fin d) → Fin (n k)) → 𝕜}
    {V : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜}
    (h : IsHOSVD H V S) :
    IsHOSVD (permuteModes 𝕜 π H) (fun k' ↦ V (π k')) (permuteModes 𝕜 π S) := by
  refine ⟨?_, isAllOrthogonal_permuteModes π h.2.1, isModeOrdered_permuteModes π h.2.2⟩
  conv_lhs => rw [h.1]
  exact permuteModes_multilinearContract π
    (fun k ↦ (V k : Matrix (Fin (n k)) (Fin (n k)) 𝕜)) S

/-- **Cuboid specialization of mode-permutation equivariance**: on uniform-dimension tensors
`n = fun _ : Fin d ↦ m`, permuting modes by `π : Equiv.Perm (Fin d)` preserves HOSVD without
changing the dimension profile. -/
theorem isHOSVD_permuteModes_cuboid {d m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (π : Equiv.Perm (Fin d)) {H : (Fin d → Fin m) → 𝕜}
    {V : Fin d → Matrix.unitaryGroup (Fin m) 𝕜}
    {S : (Fin d → Fin m) → 𝕜}
    (h : IsHOSVD H V S) :
    IsHOSVD (permuteModes 𝕜 π H) (fun k' ↦ V (π k')) (permuteModes 𝕜 π S) :=
  isHOSVD_permuteModes (n := fun _ : Fin d ↦ m) π h

end InvarianceAndPermutation

/-! ### 4. Concrete `2 × 2 × 2` positive and negative non-vacuity witnesses -/

section Witnesses

/-- Concrete `2 × 2 × 2` diagonal real core tensor with diagonal entries `2` at `(0, 0, 0)`
and `1` at `(1, 1, 1)`. -/
def diagTensorFinTwoThree : (Fin 3 → Fin 2) → ℝ :=
  fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 2
    else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.diagTensorFinTwoThree`. -/
theorem diagTensorFinTwoThree_def :
    diagTensorFinTwoThree = fun i : Fin 3 → Fin 2 ↦
      if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then (2 : ℝ)
      else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 1 else 0 := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.diagTensorFinTwoThree`. -/
@[simp, grind =] theorem diagTensorFinTwoThree_apply (i : Fin 3 → Fin 2) :
    diagTensorFinTwoThree i =
      if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then (2 : ℝ)
      else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 1 else 0 := by rfl

private lemma diagTensorFinTwoThree_eq_of_ne_zero {i : Fin 3 → Fin 2}
    (h : diagTensorFinTwoThree i ≠ 0) (j₁ j₂ : Fin 3) : i j₁ = i j₂ := by
  simp only [diagTensorFinTwoThree_apply] at h
  split_ifs at h with h0 h1
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [h0]
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [h1]
  · exact absurd rfl h

/-- `PaperLib.Matrix.diagTensorFinTwoThree` is all-orthogonal across all three modes. -/
theorem isAllOrthogonal_diagTensorFinTwoThree : IsAllOrthogonal diagTensorFinTwoThree := by
  intro k α β hne
  rw [modeSliceInner_apply]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  by_cases hα : modeSlice diagTensorFinTwoThree k α rest = 0
  · rw [hα, star_zero, zero_mul]
  · by_cases hβ : modeSlice diagTensorFinTwoThree k β rest = 0
    · rw [hβ, mul_zero]
    · exfalso
      simp only [modeSlice_apply] at hα hβ
      let j₀ : Fin 3 := ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      have hj₀ : j₀ ≠ k := by fin_cases k <;> decide
      have h1 := diagTensorFinTwoThree_eq_of_ne_zero hα k j₀
      have h2 := diagTensorFinTwoThree_eq_of_ne_zero hβ k j₀
      simp only [hj₀, ↓reduceDIte] at h1 h2
      exact hne (h1.trans h2.symm)

private lemma modeSliceNormSq_diagTensorFinTwoThree (k : Fin 3) (α : Fin 2) :
    modeSliceNormSq diagTensorFinTwoThree k α = if α = 0 then 4 else 1 := by
  rw [modeSliceNormSq_def]
  let r0 : (j : {j : Fin 3 // j ≠ k}) → Fin 2 := fun _ ↦ α
  rw [Finset.sum_eq_single r0]
  · simp only [modeSlice_apply]
    fin_cases k <;> fin_cases α <;> norm_num [diagTensorFinTwoThree_apply, r0]
  · intro rest _ hrest
    have hne : ∃ j : {j : Fin 3 // j ≠ k}, rest j ≠ α := by
      by_contra h
      push Not at h
      exact hrest (funext h)
    obtain ⟨⟨j, hj⟩, hjne⟩ := hne
    have hzero : modeSlice diagTensorFinTwoThree k α rest = 0 := by
      rw [modeSlice_apply]
      by_contra hnz
      have heq := diagTensorFinTwoThree_eq_of_ne_zero hnz j k
      simp only [hj, ↓reduceDIte] at heq
      exact hjne heq
    rw [hzero, norm_zero, sq, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `PaperLib.Matrix.diagTensorFinTwoThree` is mode-ordered across all three modes, with slice
energies `4 ≥ 1`. -/
theorem isModeOrdered_diagTensorFinTwoThree : IsModeOrdered diagTensorFinTwoThree := by
  intro k α β hle
  rw [modeSliceNormSq_diagTensorFinTwoThree, modeSliceNormSq_diagTensorFinTwoThree]
  fin_cases α <;> fin_cases β <;> simp_all

/-- Concrete `2 × 2 × 2` positive HOSVD witness with nontrivial Givens rotation factors
`Matrix.givensFinTwo` and core `PaperLib.Matrix.diagTensorFinTwoThree`. -/
theorem isHOSVD_diag_fin_two_three :
    let U : Matrix.unitaryGroup (Fin 2) ℝ :=
      ⟨givensFinTwo, by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
          ← isOrthonormalCols_iff]
        exact isOrthonormalCols_givensFinTwo⟩
    let V : Fin 3 → Matrix.unitaryGroup (Fin 2) ℝ := fun _ ↦ U
    let H := multilinearContract (fun k ↦ (V k : Matrix (Fin 2) (Fin 2) ℝ)) diagTensorFinTwoThree
    IsAllOrthogonal diagTensorFinTwoThree ∧ IsModeOrdered diagTensorFinTwoThree ∧
      IsHOSVD H V diagTensorFinTwoThree ∧ H ≠ 0 := by
  intro U V H
  have hHOSVD : IsHOSVD H V diagTensorFinTwoThree :=
    ⟨rfl, isAllOrthogonal_diagTensorFinTwoThree, isModeOrdered_diagTensorFinTwoThree⟩
  refine ⟨isAllOrthogonal_diagTensorFinTwoThree, isModeOrdered_diagTensorFinTwoThree, hHOSVD, ?_⟩
  intro hzero
  have hnorm : modeSliceNorm diagTensorFinTwoThree 0 0 = 0 := by
    have hsv := modeSliceNorm_eq_singularValues_of_isHOSVD hHOSVD 0 0
    have hunf : modeUnfold (0 : Fin 3) H = 0 := by
      ext i rest; simp [hzero]
    rw [hunf, map_zero, LinearMap.singularValues_zero, zero_apply] at hsv
    exact hsv
  have hsq : modeSliceNormSq diagTensorFinTwoThree 0 0 = 0 := by
    rw [← sq_modeSliceNorm, hnorm]; norm_num
  rw [modeSliceNormSq_diagTensorFinTwoThree] at hsq
  norm_num at hsq

/-- Concrete `2 × 2 × 2` negative witness showing that the constant-`1` tensor fails
`PaperLib.Matrix.IsAllOrthogonal`. -/
theorem not_isAllOrthogonal_fin_two_three :
    ¬ IsAllOrthogonal (fun _ : Fin 3 → Fin 2 ↦ (1 : ℝ)) := by
  intro h
  have h01 := h 0 0 1 (by decide)
  simp [modeSliceInner_apply] at h01

private def revDiagTensorFinTwoThree : (Fin 3 → Fin 2) → ℝ :=
  fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 1
    else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 2 else 0

private lemma revDiagTensorFinTwoThree_eq_of_ne_zero {i : Fin 3 → Fin 2}
    (h : revDiagTensorFinTwoThree i ≠ 0) (j₁ j₂ : Fin 3) : i j₁ = i j₂ := by
  simp only [revDiagTensorFinTwoThree] at h
  split_ifs at h with h0 h1
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [h0]
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [h1]
  · exact absurd rfl h

private lemma modeSliceNormSq_revDiagTensorFinTwoThree (α : Fin 2) :
    modeSliceNormSq revDiagTensorFinTwoThree 0 α = if α = 0 then 1 else 4 := by
  rw [modeSliceNormSq_def]
  let r0 : (j : {j : Fin 3 // j ≠ 0}) → Fin 2 := fun _ ↦ α
  rw [Finset.sum_eq_single r0]
  · simp only [modeSlice_apply]
    fin_cases α <;> norm_num [revDiagTensorFinTwoThree, r0]
  · intro rest _ hrest
    have hne : ∃ j : {j : Fin 3 // j ≠ 0}, rest j ≠ α := by
      by_contra h
      push Not at h
      exact hrest (funext h)
    obtain ⟨⟨j, hj⟩, hjne⟩ := hne
    have hzero : modeSlice revDiagTensorFinTwoThree 0 α rest = 0 := by
      rw [modeSlice_apply]
      by_contra hnz
      have heq := revDiagTensorFinTwoThree_eq_of_ne_zero hnz j 0
      simp only [hj, ↓reduceDIte] at heq
      exact hjne heq
    rw [hzero, norm_zero, sq, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Concrete `2 × 2 × 2` negative witness showing that reversing slice energies (`1` before `4`)
violates `PaperLib.Matrix.IsModeOrdered`. -/
theorem not_isModeOrdered_fin_two_three :
    ¬ IsModeOrdered (fun i : Fin 3 → Fin 2 ↦
      if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then (1 : ℝ)
      else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 2 else 0) := by
  change ¬ IsModeOrdered revDiagTensorFinTwoThree
  intro h
  have hle := h 0 0 1 (by decide)
  rw [modeSliceNormSq_revDiagTensorFinTwoThree, modeSliceNormSq_revDiagTensorFinTwoThree] at hle
  norm_num at hle

end Witnesses

end PaperLib.Matrix
