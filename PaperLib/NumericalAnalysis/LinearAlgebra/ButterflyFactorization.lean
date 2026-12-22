module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Butterfly Matrix Factorization and Complementary Low-Rank Oscillatory Kernels

Algebraic, analytic, and complexity foundations for multilevel butterfly matrix factorizations and
complementary low-rank oscillatory kernel approximations: contiguous block-diagonal assembly
`Matrix.blockDiagonalFin`, two-step MVT mixed-partial bounds and rank-`≤ r` Taylor-separated
approximations `separablePhaseApprox`, and multilevel butterfly factorizations
`Matrix.ButterflyFactors` (`toMatrix`, `leftFactorAt`, `rightFactorAt`, telescoping identity
`toMatrix_eq_mid`, middle-block rank-`≤ r` bound, `Asymptotics.IsBigO` complexity, and `Fin 4`
witnesses).

## Main declarations

`Matrix.blockDiagonalFin`, `Matrix.blockDiagonalFin_def`, `Matrix.blockDiagonalFin_apply`,
`Matrix.blockDiagonalFin_apply_finProd`, `Matrix.blockDiagonalFin_zero`,
`Matrix.blockDiagonalFin_one`, `Matrix.blockDiagonalFin_add`, `Matrix.blockDiagonalFin_mul`,
`Matrix.blockDiagonalFin_conjTranspose`, `Matrix.blockDiagonalFin_transpose`,
`Matrix.blockDiagonalFin_mulVec`, `Matrix.blockDiagonalFin_mulVec_finProd`,
`Matrix.phaseSliceLeft`, `Matrix.phaseSliceRight`, `Matrix.phaseRemainder`,
`Matrix.abs_phaseRemainder_le`, `Matrix.norm_cexp_sub_separable_le`,
`Matrix.separablePhaseApprox`, `Matrix.rank_separablePhaseApprox_le`,
`Matrix.norm_cexp_sub_separablePhaseApprox_le`, `Matrix.ButterflyFactors`,
`Matrix.ButterflyFactors.transferLeftMat`, `Matrix.ButterflyFactors.transferRightMat`,
`Matrix.ButterflyFactors.switchMat`, `Matrix.ButterflyFactors.toMatrix`,
`Matrix.ButterflyFactors.leftBlockAt`, `Matrix.ButterflyFactors.rightBlockAt`,
`Matrix.ButterflyFactors.leftFactorAt`, `Matrix.ButterflyFactors.rightFactorAt`,
`Matrix.ButterflyFactors.leftFactorAt_eq_succ_mul`,
`Matrix.ButterflyFactors.rightFactorAt_eq_succ_mul`, `Matrix.ButterflyFactors.toMatrix_eq_mid`,
`Matrix.midBlock`, `Matrix.ButterflyFactors.midBlock_toMatrix`,
`Matrix.ButterflyFactors.rank_midBlock_toMatrix_le`, `Matrix.ButterflyFactors.ParamIndex`,
`Matrix.ButterflyFactors.coordEquiv`, `Matrix.butterflyDim`, `Matrix.butterflyParamCount`,
`Matrix.ButterflyFactors.card_paramIndex_eq`, `Matrix.butterflyMatVecFlops`,
`Matrix.butterflyMatMatFlops`, `Matrix.butterflyParamCount_le`,
`Matrix.butterflyParamCount_isBigO`, `Matrix.butterflyMatVecFlops_isBigO`,
`Matrix.butterflyMatMatFlops_isBigO`, `Matrix.exists_butterflyFactors_ne_zero_fin_four`,
`Matrix.not_exists_butterflyFactors_one_fin_four`.

## References

* Borong Zhang, Leonardo Zepeda-Núñez, Qin Li, *Solving the Wide-band Inverse Scattering Problem
  via Equivariant Neural Networks*, arXiv:2212.06068 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Contiguous block-diagonal matrix assembly (`Matrix.blockDiagonalFin`) -/

section BlockDiagonalFin

/-- Assemble `A : Fin b → Matrix (Fin p) (Fin q) R` into a contiguous `(b * p) × (b * q)`
block-diagonal matrix along `finProdFinEquiv`. -/
def blockDiagonalFin {b p q : ℕ} {R : Type*} [Zero R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) : Matrix (Fin (b * p)) (Fin (b * q)) R :=
  (Matrix.blockDiagonal' A).submatrix
    ((Equiv.sigmaEquivProd (Fin b) (Fin p)).trans finProdFinEquiv).symm
    ((Equiv.sigmaEquivProd (Fin b) (Fin q)).trans finProdFinEquiv).symm

theorem blockDiagonalFin_def {b p q : ℕ} {R : Type*} [Zero R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) :
    blockDiagonalFin A = (Matrix.blockDiagonal' A).submatrix
      ((Equiv.sigmaEquivProd (Fin b) (Fin p)).trans finProdFinEquiv).symm
      ((Equiv.sigmaEquivProd (Fin b) (Fin q)).trans finProdFinEquiv).symm := by rfl

@[simp, grind =] theorem blockDiagonalFin_apply {b p q : ℕ} {R : Type*} [Zero R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) (i : Fin (b * p)) (j : Fin (b * q)) :
    blockDiagonalFin A i j =
      if i.divNat = j.divNat then A i.divNat i.modNat j.modNat else 0 := by
  simp only [blockDiagonalFin_def, submatrix_apply, Equiv.symm_trans_apply,
    Equiv.sigmaEquivProd_symm_apply, finProdFinEquiv_symm_apply, blockDiagonal'_apply]
  split_ifs with h <;> simp [h]

/-- Block-coordinate evaluation of `Matrix.blockDiagonalFin` at `finProdFinEquiv` indices. -/
theorem blockDiagonalFin_apply_finProd {b p q : ℕ} {R : Type*} [Zero R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) (k k' : Fin b) (i : Fin p) (j : Fin q) :
    blockDiagonalFin A (finProdFinEquiv (k, i)) (finProdFinEquiv (k', j)) =
      if k = k' then A k i j else 0 := by
  simp only [blockDiagonalFin_def, submatrix_apply, Equiv.symm_trans_apply,
    Equiv.sigmaEquivProd_symm_apply, Equiv.symm_apply_apply, blockDiagonal'_apply]
  split_ifs with h <;> simp [h]

@[simp] theorem blockDiagonalFin_zero {b p q : ℕ} {R : Type*} [Zero R] :
    blockDiagonalFin (0 : Fin b → Matrix (Fin p) (Fin q) R) = 0 := by ext i j; simp

@[simp] theorem blockDiagonalFin_one {b p : ℕ} {R : Type*} [Zero R] [One R] :
    blockDiagonalFin (1 : Fin b → Matrix (Fin p) (Fin p) R) = 1 := by
  ext i j; simp only [blockDiagonalFin_def, submatrix_apply, blockDiagonal'_one, Matrix.one_apply,
    ((Equiv.sigmaEquivProd (Fin b) (Fin p)).trans finProdFinEquiv).symm.injective.eq_iff]

@[simp] theorem blockDiagonalFin_add {b p q : ℕ} {R : Type*} [AddZeroClass R]
    (A B : Fin b → Matrix (Fin p) (Fin q) R) :
    blockDiagonalFin (A + B) = blockDiagonalFin A + blockDiagonalFin B := by
  ext i j; simp only [blockDiagonalFin_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp] theorem blockDiagonalFin_mul {b p q r : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) (B : Fin b → Matrix (Fin q) (Fin r) R) :
    blockDiagonalFin (fun k ↦ A k * B k) = blockDiagonalFin A * blockDiagonalFin B := by
  simp only [blockDiagonalFin_def, Matrix.blockDiagonal'_mul, Matrix.submatrix_mul_equiv]

@[simp] theorem blockDiagonalFin_transpose {b p q : ℕ} {R : Type*} [Zero R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) :
    (blockDiagonalFin A)ᵀ = blockDiagonalFin fun k ↦ (A k)ᵀ := by
  simp only [blockDiagonalFin_def, Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose]

@[simp] theorem blockDiagonalFin_conjTranspose {b p q : ℕ} {R : Type*} [AddMonoid R]
    [StarAddMonoid R] (A : Fin b → Matrix (Fin p) (Fin q) R) :
    (blockDiagonalFin A)ᴴ = blockDiagonalFin fun k ↦ (A k)ᴴ := by
  simp only [blockDiagonalFin_def, Matrix.conjTranspose_submatrix,
    Matrix.blockDiagonal'_conjTranspose]

/-- Matrix-vector action of `Matrix.blockDiagonalFin A` decouples blockwise. -/
theorem blockDiagonalFin_mulVec {b p q : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) (v : Fin (b * q) → R) (i : Fin (b * p)) :
    (blockDiagonalFin A *ᵥ v) i =
      (A i.divNat *ᵥ fun j ↦ v (finProdFinEquiv (i.divNat, j))) i.modNat := by
  rw [blockDiagonalFin_def, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.sigmaEquivProd_symm_apply,
    finProdFinEquiv_symm_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i.divNat]
  · simp [Equiv.trans_apply, Equiv.sigmaEquivProd_apply]
  · intro k hk; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]

/-- Block-coordinate matrix-vector action of `Matrix.blockDiagonalFin A`. -/
theorem blockDiagonalFin_mulVec_finProd {b p q : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Fin b → Matrix (Fin p) (Fin q) R) (v : Fin (b * q) → R) (k : Fin b) (i : Fin p) :
    (blockDiagonalFin A *ᵥ v) (finProdFinEquiv (k, i)) =
      (A k *ᵥ fun j ↦ v (finProdFinEquiv (k, j))) i := by
  rw [blockDiagonalFin_mulVec,
    show (finProdFinEquiv (k, i)).divNat = k from
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, i)),
    show (finProdFinEquiv (k, i)).modNat = i from
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, i))]

end BlockDiagonalFin

/-! ### 2. Complementary low-rank oscillatory phase approximation -/

section OscillatoryPhase

/-- Left phase slice `x ↦ φ x y₀` anchored at `y₀`. -/
def phaseSliceLeft {α β R : Type*} (φ : α → β → R) (y₀ : β) (x : α) : R := φ x y₀

theorem phaseSliceLeft_def {α β R : Type*} (φ : α → β → R) (y₀ : β) (x : α) :
    phaseSliceLeft φ y₀ x = φ x y₀ := by rfl

@[simp, grind =] theorem phaseSliceLeft_apply {α β R : Type*} (φ : α → β → R) (y₀ : β)
    (x : α) : phaseSliceLeft φ y₀ x = φ x y₀ := by rfl

/-- Right phase slice `y ↦ φ x₀ y - φ x₀ y₀` anchored at `(x₀, y₀)`. -/
def phaseSliceRight {α β R : Type*} [Sub R] (φ : α → β → R) (x₀ : α) (y₀ y : β) : R :=
  φ x₀ y - φ x₀ y₀

theorem phaseSliceRight_def {α β R : Type*} [Sub R] (φ : α → β → R) (x₀ : α) (y₀ y : β) :
    phaseSliceRight φ x₀ y₀ y = φ x₀ y - φ x₀ y₀ := by rfl

@[simp, grind =] theorem phaseSliceRight_apply {α β R : Type*} [Sub R] (φ : α → β → R)
    (x₀ : α) (y₀ y : β) : phaseSliceRight φ x₀ y₀ y = φ x₀ y - φ x₀ y₀ := by rfl

/-- Mixed complementary phase remainder
`φ x y - phaseSliceLeft φ y₀ x - phaseSliceRight φ x₀ y₀ y`. -/
def phaseRemainder {α β R : Type*} [Sub R] (φ : α → β → R) (x₀ : α) (y₀ : β) (x : α) (y : β) :
    R := φ x y - phaseSliceLeft φ y₀ x - phaseSliceRight φ x₀ y₀ y

theorem phaseRemainder_def {α β R : Type*} [Sub R] (φ : α → β → R) (x₀ : α) (y₀ : β)
    (x : α) (y : β) :
    phaseRemainder φ x₀ y₀ x y =
      φ x y - phaseSliceLeft φ y₀ x - phaseSliceRight φ x₀ y₀ y := by rfl

@[simp, grind =] theorem phaseRemainder_apply {α β R : Type*} [Sub R] (φ : α → β → R)
    (x₀ : α) (y₀ : β) (x : α) (y : β) :
    phaseRemainder φ x₀ y₀ x y = φ x y - φ x y₀ - (φ x₀ y - φ x₀ y₀) := by rfl

/-- Exact reconstruction `phaseSliceLeft + phaseSliceRight + phaseRemainder = φ x y`. -/
theorem phaseSliceLeft_add_phaseSliceRight_add_phaseRemainder {α β R : Type*} [AddCommGroup R]
    (φ : α → β → R) (x₀ : α) (y₀ : β) (x : α) (y : β) :
    phaseSliceLeft φ y₀ x + phaseSliceRight φ x₀ y₀ y + phaseRemainder φ x₀ y₀ x y =
      φ x y := by
  simp only [phaseSliceLeft_def, phaseSliceRight_def, phaseRemainder_def]; abel

/-- Difference-of-differences form `(φ x y - φ x y₀) - (φ x₀ y - φ x₀ y₀)`. -/
theorem phaseRemainder_eq_sub {α β R : Type*} [AddCommGroup R]
    (φ : α → β → R) (x₀ : α) (y₀ : β) (x : α) (y : β) :
    phaseRemainder φ x₀ y₀ x y = (φ x y - φ x y₀) - (φ x₀ y - φ x₀ y₀) := by
  simp only [phaseRemainder_apply]

/-- Rank-1 bilinear phase `φ x y = a x * b y` has remainder `(a x - a x₀) * (b y - b y₀)`. -/
theorem phaseRemainder_rankOne {α β R : Type*} [Ring R] (a : α → R) (b : β → R)
    (x₀ : α) (y₀ : β) (x : α) (y : β) :
    phaseRemainder (fun u v ↦ a u * b v) x₀ y₀ x y = (a x - a x₀) * (b y - b y₀) := by
  simp only [phaseRemainder_apply, mul_sub, sub_mul]; abel

/-- **Two-step mean-value mixed-partial bound**: if `φ` has `x`-derivative `φ₁` and mixed
`y`-derivative `φ₁₂` bounded by `M` on `[x₀ - dx, x₀ + dx] × [y₀ - dy, y₀ + dy]`, then
`|phaseRemainder φ x₀ y₀ x y| ≤ M * |x - x₀| * |y - y₀|`. -/
theorem abs_phaseRemainder_le {φ φ₁ φ₁₂ : ℝ → ℝ → ℝ} {x₀ y₀ dx dy M x y : ℝ}
    (hx : x ∈ Set.Icc (x₀ - dx) (x₀ + dx)) (hy : y ∈ Set.Icc (y₀ - dy) (y₀ + dy))
    (hφx : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      HasDerivWithinAt (fun u ↦ φ u t) (φ₁ s t) (Set.Icc (x₀ - dx) (x₀ + dx)) s)
    (hφxy : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      HasDerivWithinAt (fun v ↦ φ₁ s v) (φ₁₂ s t) (Set.Icc (y₀ - dy) (y₀ + dy)) t)
    (hM : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      |φ₁₂ s t| ≤ M) :
    |phaseRemainder φ x₀ y₀ x y| ≤ M * |x - x₀| * |y - y₀| := by
  have hmvt := (convex_Icc (x₀ - dx) (x₀ + dx)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ φ u y - φ u y₀) (f' := fun s ↦ φ₁ s y - φ₁ s y₀)
    (fun s hs ↦ (hφx s hs y hy).sub
      (hφx s hs y₀ ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩))
    (fun s hs ↦ by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (y₀ - dy) (y₀ + dy)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (hφxy s hs) (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM s hs t ht)
          ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩ hy)
    ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩ hx
  rw [phaseRemainder_eq_sub]
  simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hmvt

/-- **Oscillatory separable-phase approximation bound**:
on `[x₀ - dx, x₀ + dx] × [y₀ - dy, y₀ + dy]`, `Complex.exp (Complex.I * ω * φ x y)` differs from
`Complex.exp (Complex.I * ω * phaseSliceLeft φ y₀ x) *
Complex.exp (Complex.I * ω * phaseSliceRight φ x₀ y₀ y)` by at most `|ω| * M * dx * dy`. -/
theorem norm_cexp_sub_separable_le {φ φ₁ φ₁₂ : ℝ → ℝ → ℝ} {ω x₀ y₀ dx dy M x y : ℝ}
    (hx : x ∈ Set.Icc (x₀ - dx) (x₀ + dx)) (hy : y ∈ Set.Icc (y₀ - dy) (y₀ + dy))
    (hφx : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      HasDerivWithinAt (fun u ↦ φ u t) (φ₁ s t) (Set.Icc (x₀ - dx) (x₀ + dx)) s)
    (hφxy : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      HasDerivWithinAt (fun v ↦ φ₁ s v) (φ₁₂ s t) (Set.Icc (y₀ - dy) (y₀ + dy)) t)
    (hM : ∀ s ∈ Set.Icc (x₀ - dx) (x₀ + dx), ∀ t ∈ Set.Icc (y₀ - dy) (y₀ + dy),
      |φ₁₂ s t| ≤ M) :
    ‖Complex.exp (Complex.I * ω * φ x y) -
        Complex.exp (Complex.I * ω * phaseSliceLeft φ y₀ x) *
          Complex.exp (Complex.I * ω * phaseSliceRight φ x₀ y₀ y)‖ ≤
      |ω| * M * dx * dy := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ₁₂ x y)).trans (hM x hx y hy)
  have hMdx : 0 ≤ M * dx := mul_nonneg hM0 (by linarith [hx.1, hx.2])
  have hax : |x - x₀| ≤ dx := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hay : |y - y₀| ≤ dy := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrem := abs_phaseRemainder_le hx hy hφx hφxy hM
  have hfac : Complex.exp (Complex.I * ω * φ x y) -
      Complex.exp (Complex.I * ω * phaseSliceLeft φ y₀ x) *
        Complex.exp (Complex.I * ω * phaseSliceRight φ x₀ y₀ y) =
      Complex.exp (Complex.I * ω * phaseSliceLeft φ y₀ x) *
        Complex.exp (Complex.I * ω * phaseSliceRight φ x₀ y₀ y) *
        (Complex.exp (Complex.I * ω * ((phaseRemainder φ x₀ y₀ x y : ℝ) : ℂ)) - 1) := by
    rw [show Complex.I * (ω : ℂ) * ((φ x y : ℝ) : ℂ) =
        Complex.I * ω * ((phaseSliceLeft φ y₀ x : ℝ) : ℂ) +
          Complex.I * ω * ((phaseSliceRight φ x₀ y₀ y : ℝ) : ℂ) +
          Complex.I * ω * ((phaseRemainder φ x₀ y₀ x y : ℝ) : ℂ) by
      rw [← phaseSliceLeft_add_phaseSliceRight_add_phaseRemainder φ x₀ y₀ x y]; push_cast; ring,
      Complex.exp_add, Complex.exp_add]; ring
  rw [hfac, Complex.norm_mul, Complex.norm_mul,
    show ‖Complex.exp (Complex.I * ω * ((phaseSliceLeft φ y₀ x : ℝ) : ℂ))‖ = 1 by
      rw [mul_assoc, ← Complex.ofReal_mul]; exact Complex.norm_exp_I_mul_ofReal _,
    show ‖Complex.exp (Complex.I * ω * ((phaseSliceRight φ x₀ y₀ y : ℝ) : ℂ))‖ = 1 by
      rw [mul_assoc, ← Complex.ofReal_mul]; exact Complex.norm_exp_I_mul_ofReal _,
    one_mul, one_mul]
  calc ‖Complex.exp (Complex.I * ω * ((phaseRemainder φ x₀ y₀ x y : ℝ) : ℂ)) - 1‖
      ≤ |ω| * |phaseRemainder φ x₀ y₀ x y| := by
        rw [mul_assoc, ← Complex.ofReal_mul, ← abs_mul]
        simpa [Real.norm_eq_abs] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := ω * phaseRemainder φ x₀ y₀ x y)
    _ ≤ |ω| * (M * |x - x₀| * |y - y₀|) := by gcongr
    _ ≤ |ω| * (M * dx * dy) := by gcongr
    _ = |ω| * M * dx * dy := by ring

/-- `r`-term Taylor-separated matrix approximation to the oscillatory rank-1 phase kernel
`(i, j) ↦ Complex.exp (Complex.I * ω * (a (x i) * b (y j)))` anchored at `(x₀, y₀)`. -/
noncomputable def separablePhaseApprox {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ) (r : ℕ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
      Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
      ∑ k ∈ Finset.range r,
        (Complex.I * ω * ((a (x i) - a x₀) * (b (y j) - b y₀))) ^ k / (k.factorial : ℂ)

theorem separablePhaseApprox_def {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ) (r : ℕ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    separablePhaseApprox ω x₀ y₀ a b r x y = Matrix.of fun i j ↦
      Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
        Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
        ∑ k ∈ Finset.range r,
          (Complex.I * ω * ((a (x i) - a x₀) * (b (y j) - b y₀))) ^ k /
            (k.factorial : ℂ) := by rfl

@[simp, grind =] theorem separablePhaseApprox_apply {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ)
    (r : ℕ) (x : Fin m → ℝ) (y : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    separablePhaseApprox ω x₀ y₀ a b r x y i j =
      Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
        Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
        ∑ k ∈ Finset.range r,
          (Complex.I * ω * ((a (x i) - a x₀) * (b (y j) - b y₀))) ^ k /
            (k.factorial : ℂ) := by rfl

/-- Explicit rank-`r` factorization `separablePhaseApprox ω x₀ y₀ a b r x y = U * V`. -/
theorem separablePhaseApprox_eq_mul {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ) (r : ℕ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ∃ (U : Matrix (Fin m) (Fin r) ℂ) (V : Matrix (Fin r) (Fin n) ℂ),
      separablePhaseApprox ω x₀ y₀ a b r x y = U * V := by
  refine ⟨Matrix.of fun i k ↦ Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
      ((Complex.I * ω) ^ k.val / (k.val.factorial : ℂ)) * ((a (x i) - a x₀ : ℝ) : ℂ) ^ k.val,
    Matrix.of fun k j ↦ Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
      ((b (y j) - b y₀ : ℝ) : ℂ) ^ k.val, ?_⟩
  ext i j; rw [separablePhaseApprox_apply, Matrix.mul_apply]; simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
        ((Complex.I * ω) ^ k / (k.factorial : ℂ)) * ((a (x i) - a x₀ : ℝ) : ℂ) ^ k) *
        (Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
          ((b (y j) - b y₀ : ℝ) : ℂ) ^ k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Complex.ofReal_sub, mul_pow]; ring

/-- The `r`-term truncated separable phase matrix has rank at most `r`. -/
theorem rank_separablePhaseApprox_le {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ) (r : ℕ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : (separablePhaseApprox ω x₀ y₀ a b r x y).rank ≤ r := by
  obtain ⟨U, V, hUV⟩ := separablePhaseApprox_eq_mul ω x₀ y₀ a b r x y
  rw [hUV]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

private lemma norm_cexp_sub_sum_range_le (z : ℂ) (r : ℕ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range r, z ^ k / (k.factorial : ℂ)‖ ≤
      ‖z‖ ^ r / (r.factorial : ℝ) * Real.exp ‖z‖ := by
  have hsumC : Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).congr fun k ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hsumR : Summable fun k : ℕ ↦ ‖z‖ ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖z‖
  have hexpR : Real.exp ‖z‖ = ∑' k : ℕ, ‖z‖ ^ k / (k.factorial : ℝ) := by
    rw [congr_fun Real.exp_eq_exp_ℝ ‖z‖, NormedSpace.exp_eq_tsum_div]
  rw [congr_fun Complex.exp_eq_exp_ℂ z, NormedSpace.exp_eq_tsum_div]; dsimp only
  rw [← hsumC.sum_add_tsum_nat_add r, add_sub_cancel_left]
  have htailR : Summable fun k : ℕ ↦ ‖z ^ (k + r) / ((k + r).factorial : ℂ)‖ := by
    simpa [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast] using
      (summable_nat_add_iff r).mpr hsumR
  have hle : ∀ k : ℕ, ‖z ^ (k + r) / ((k + r).factorial : ℂ)‖ ≤
      (‖z‖ ^ r / (r.factorial : ℝ)) * (‖z‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast, pow_add, mul_comm (‖z‖ ^ k)]
    have hfac : (r.factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + r).factorial : ℝ) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k)
      rw [Nat.add_sub_cancel] at hmul
      exact_mod_cast (by nlinarith [Nat.choose_pos (Nat.le_add_left r k),
        Nat.factorial_pos r, Nat.factorial_pos k] : r.factorial * k.factorial ≤ (k + r).factorial)
    have hpos : (0 : ℝ) < (r.factorial : ℝ) * (k.factorial : ℝ) := by positivity
    calc (‖z‖ ^ r * ‖z‖ ^ k) / ((k + r).factorial : ℝ)
        ≤ (‖z‖ ^ r * ‖z‖ ^ k) / ((r.factorial : ℝ) * (k.factorial : ℝ)) := by gcongr
      _ = (‖z‖ ^ r / (r.factorial : ℝ)) * (‖z‖ ^ k / (k.factorial : ℝ)) := by ring
  calc ‖∑' k : ℕ, z ^ (k + r) / ((k + r).factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖z ^ (k + r) / ((k + r).factorial : ℂ)‖ := norm_tsum_le_tsum_norm htailR
    _ ≤ ∑' k : ℕ, (‖z‖ ^ r / (r.factorial : ℝ)) * (‖z‖ ^ k / (k.factorial : ℝ)) :=
        htailR.tsum_le_tsum hle (hsumR.mul_left _)
    _ = (‖z‖ ^ r / (r.factorial : ℝ)) * Real.exp ‖z‖ := by rw [tsum_mul_left, ← hexpR]

/-- **Uniform entrywise Taylor-butterfly error bound** for `Matrix.separablePhaseApprox`:
on grids satisfying `|a (x i) - a x₀| ≤ da` and `|b (y j) - b y₀| ≤ db`, the `r`-term
separable approximation error is at most `(|ω| * da * db) ^ r / r! * exp (|ω| * da * db)`. -/
theorem norm_cexp_sub_separablePhaseApprox_le {m n : ℕ} (ω x₀ y₀ : ℝ) (a b : ℝ → ℝ)
    (r : ℕ) (x : Fin m → ℝ) (y : Fin n → ℝ) {da db : ℝ}
    (ha : ∀ i, |a (x i) - a x₀| ≤ da) (hb : ∀ j, |b (y j) - b y₀| ≤ db)
    (i : Fin m) (j : Fin n) :
    ‖Complex.exp (Complex.I * ω * (a (x i) * b (y j))) -
        separablePhaseApprox ω x₀ y₀ a b r x y i j‖ ≤
      (|ω| * da * db) ^ r / (r.factorial : ℝ) * Real.exp (|ω| * da * db) := by
  let z : ℂ := Complex.I * ω * ((a (x i) - a x₀) * (b (y j) - b y₀))
  have hfac : Complex.exp (Complex.I * ω * (a (x i) * b (y j))) -
      separablePhaseApprox ω x₀ y₀ a b r x y i j =
      Complex.exp (Complex.I * ω * (a (x i) * b y₀)) *
        Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀))) *
        (Complex.exp z - ∑ k ∈ Finset.range r, z ^ k / (k.factorial : ℂ)) := by
    rw [separablePhaseApprox_apply, show Complex.I * (ω : ℂ) * ((a (x i) : ℂ) * (b (y j) : ℂ)) =
        Complex.I * ω * ((a (x i) : ℂ) * (b y₀ : ℂ)) +
          Complex.I * ω * ((a x₀ : ℂ) * ((b (y j) : ℂ) - (b y₀ : ℂ))) + z by simp only [z]; ring,
      Complex.exp_add, Complex.exp_add]; ring
  have hda : 0 ≤ da := (abs_nonneg _).trans (ha i)
  have hdb : 0 ≤ db := (abs_nonneg _).trans (hb j)
  have hz : ‖z‖ ≤ |ω| * da * db := by
    rw [show z = Complex.I * ((ω * ((a (x i) - a x₀) * (b (y j) - b y₀)) : ℝ) : ℂ) by
        simp only [z]; push_cast; ring,
      Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul]
    calc |ω| * (|a (x i) - a x₀| * |b (y j) - b y₀|)
        ≤ |ω| * (da * db) := by gcongr; exacts [ha i, hb j]
      _ = |ω| * da * db := by ring
  rw [hfac, Complex.norm_mul, Complex.norm_mul,
    show ‖Complex.exp (Complex.I * ω * (a (x i) * b y₀))‖ = 1 by
      rw [mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact Complex.norm_exp_I_mul_ofReal _,
    show ‖Complex.exp (Complex.I * ω * (a x₀ * (b (y j) - b y₀)))‖ = 1 by
      rw [mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact Complex.norm_exp_I_mul_ofReal _,
    one_mul, one_mul]
  exact (norm_cexp_sub_sum_range_le z r).trans (by gcongr)

end OscillatoryPhase

/-! ### 3. Multilevel butterfly matrix factorization (`Matrix.ButterflyFactors`) -/
section ButterflyStructure

/-- Decompose `Fin (2 ^ (2 * k) * d)` into `(blockIdx, localOffset)` at level `k + t` (`t ≤ k`). -/
def levelRowEquiv {k t : ℕ} (ht : t ≤ k) (d : ℕ) :
    Fin (2 ^ (2 * k) * d) ≃ Fin (2 ^ (k + t)) × Fin (2 ^ (k - t) * d) :=
  (finCongr (by rw [← mul_assoc, ← pow_add, show k + t + (k - t) = 2 * k by omega])).trans
    finProdFinEquiv.symm

/-- Decompose `Fin (2 ^ (2 * k) * r)` into `(rowBlk, colBlk, rankIdx)` at level `k + t`. -/
def levelColEquiv {k t : ℕ} (ht : t ≤ k) (r : ℕ) :
    Fin (2 ^ (2 * k) * r) ≃ Fin (2 ^ (k + t)) × Fin (2 ^ (k - t)) × Fin r :=
  (levelRowEquiv ht r).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem levelColEquiv_vals {k t : ℕ} (ht : t ≤ k) (r : ℕ) (q : Fin (2 ^ (2 * k) * r)) :
    (levelColEquiv ht r q).1.val = q.val / (2 ^ (k - t) * r) ∧
      (levelColEquiv ht r q).2.1.val = (q.val % (2 ^ (k - t) * r)) / r ∧
      (levelColEquiv ht r q).2.2.val = (q.val % (2 ^ (k - t) * r)) % r := by
  exact ⟨rfl, rfl, rfl⟩

private lemma div_eq_mod_mul_two_div (p B : ℕ) :
    p / B = p % (2 * B) / B + 2 * (p / (2 * B)) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · conv_lhs => rw [show p = B * (2 * (p / (2 * B))) + p % (2 * B) by
      rw [← mul_assoc, mul_comm B 2, Nat.div_add_mod]]
    rw [Nat.mul_add_div hB, add_comm]

private lemma levelRowEquiv_succ_fst {k t : ℕ} (ht : t < k) (d : ℕ) (p : Fin (2 ^ (2 * k) * d)) :
    (levelRowEquiv ht d p).1.val = (finProdFinEquiv ((levelRowEquiv ht.le d p).1,
      ((finProdFinEquiv (m := 2) (n := 2 ^ (k - (t + 1)) * d)).symm (finCongr
        (by rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.pow_succ', mul_assoc])
        (levelRowEquiv ht.le d p).2)).1)).val := by
  simp only [levelRowEquiv, Equiv.trans_apply, finProdFinEquiv_symm_apply, finCongr_apply,
    Fin.divNat, Fin.modNat, Fin.val_cast, show k - Nat.succ t = k - (t + 1) from rfl]
  change p.val / (2 ^ (k - (t + 1)) * d) =
    (p.val % (2 ^ (k - t) * d)) / (2 ^ (k - (t + 1)) * d) + 2 * (p.val / (2 ^ (k - t) * d))
  rw [show 2 ^ (k - t) * d = 2 * (2 ^ (k - (t + 1)) * d) by
    rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.pow_succ', mul_assoc]]
  exact div_eq_mod_mul_two_div p.val (2 ^ (k - (t + 1)) * d)

private lemma levelRowEquiv_succ_snd {k t : ℕ} (ht : t < k) (d : ℕ) (p : Fin (2 ^ (2 * k) * d)) :
    (levelRowEquiv ht d p).2.val =
      ((finProdFinEquiv (m := 2) (n := 2 ^ (k - (t + 1)) * d)).symm (finCongr
        (by rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.pow_succ', mul_assoc])
        (levelRowEquiv ht.le d p).2)).2.val := by
  simp only [levelRowEquiv, Equiv.trans_apply, finCongr_apply, finProdFinEquiv_symm_apply,
    Fin.modNat, Fin.val_cast, show k - Nat.succ t = k - (t + 1) from rfl]
  rw [show 2 ^ (k - t) * d = 2 * (2 ^ (k - (t + 1)) * d) by
    rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.pow_succ', mul_assoc]]
  exact (Nat.mod_mod_of_dvd p.val (dvd_mul_left _ 2)).symm

/-- Multilevel butterfly factorization storing leaf factors `leafLeft`/`leafRight`, `k` levels of
transfer blocks `transferLeft`/`transferRight`, and middle switch blocks `switchBlocks` (`M^k`). -/
@[ext] structure ButterflyFactors (R : Type*) (k s r : ℕ) where
  /-- Leaf left factor blocks (`s × r`) for each of the `2 ^ (2 * k)` row clusters. -/
  leafLeft : Fin (2 ^ (2 * k)) → Matrix (Fin s) (Fin r) R
  /-- Leaf right factor blocks (`s × r`) for each of the `2 ^ (2 * k)` column clusters. -/
  leafRight : Fin (2 ^ (2 * k)) → Matrix (Fin s) (Fin r) R
  /-- Left transfer blocks (`r × 2r`) at level `t : Fin k`. -/
  transferLeft : (t : Fin k) → Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) →
    Matrix (Fin r) (Fin (2 * r)) R
  /-- Right transfer blocks (`r × 2r`) at level `t : Fin k`. -/
  transferRight : (t : Fin k) → Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) →
    Matrix (Fin r) (Fin (2 * r)) R
  /-- Middle switch blocks (`r × r`) indexed by `(rowBlk, colBlk) : Fin (2 ^ k) × Fin (2 ^ k)`. -/
  switchBlocks : Fin (2 ^ k) → Fin (2 ^ k) → Matrix (Fin r) (Fin r) R

namespace ButterflyFactors
section Assembly
variable {k s r : ℕ} {R : Type*}

/-- Assemble one sparse `(2^(2k) * r) × (2^(2k) * r)` transfer matrix at level `t : Fin k`. -/
def assembleTransferMat [Zero R] (t : Fin k)
    (G : Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) → Matrix (Fin r) (Fin (2 * r)) R) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R :=
  Matrix.of fun p q ↦
    let p' := levelColEquiv (show t.val + 1 ≤ k from t.isLt) r p
    let q' := levelColEquiv (show t.val ≤ k from t.isLt.le) r q
    let i_row := ((finProdFinEquiv (m := 2 ^ (k + t.val)) (n := 2)).symm
      (finCongr (Nat.pow_succ 2 (k + t.val)) p'.1)).1
    let j_col := (finProdFinEquiv (m := 2 ^ (k - (t.val + 1))) (n := 2)).symm
      (finCongr (by rw [show k - t.val = (k - (t.val + 1)) + 1 by omega, Nat.pow_succ]) q'.2.1)
    if i_row = q'.1 ∧ p'.2.1 = j_col.1 then
      G p'.1 p'.2.1 p'.2.2 (finProdFinEquiv (j_col.2, q'.2.2)) else 0

/-- Sparse left transfer matrix `G^{k + t}` at level `t : Fin k`. -/
def transferLeftMat [Zero R] (F : ButterflyFactors R k s r) (t : Fin k) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R :=
  assembleTransferMat t (F.transferLeft t)

/-- Sparse right transfer matrix `H^{k + t}` at level `t : Fin k`. -/
def transferRightMat [Zero R] (F : ButterflyFactors R k s r) (t : Fin k) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R :=
  assembleTransferMat t (F.transferRight t)

theorem transferLeftMat_def [Zero R] (F : ButterflyFactors R k s r) (t : Fin k) :
    F.transferLeftMat t = assembleTransferMat t (F.transferLeft t) := by rfl

theorem transferRightMat_def [Zero R] (F : ButterflyFactors R k s r) (t : Fin k) :
    F.transferRightMat t = assembleTransferMat t (F.transferRight t) := by rfl

theorem transferLeftMat_apply [Zero R] (F : ButterflyFactors R k s r) (t : Fin k)
    (p q : Fin (2 ^ (2 * k) * r)) :
    F.transferLeftMat t p q =
      let p' := levelColEquiv (show t.val + 1 ≤ k from t.isLt) r p
      let q' := levelColEquiv (show t.val ≤ k from t.isLt.le) r q
      let i_row := ((finProdFinEquiv (m := 2 ^ (k + t.val)) (n := 2)).symm
        (finCongr (Nat.pow_succ 2 (k + t.val)) p'.1)).1
      let j_col := (finProdFinEquiv (m := 2 ^ (k - (t.val + 1))) (n := 2)).symm
        (finCongr (by rw [show k - t.val = (k - (t.val + 1)) + 1 by omega, Nat.pow_succ]) q'.2.1)
      if i_row = q'.1 ∧ p'.2.1 = j_col.1 then
        F.transferLeft t p'.1 p'.2.1 p'.2.2 (finProdFinEquiv (j_col.2, q'.2.2))
      else 0 := by rfl

theorem transferRightMat_apply [Zero R] (F : ButterflyFactors R k s r) (t : Fin k)
    (p q : Fin (2 ^ (2 * k) * r)) :
    F.transferRightMat t p q =
      let p' := levelColEquiv (show t.val + 1 ≤ k from t.isLt) r p
      let q' := levelColEquiv (show t.val ≤ k from t.isLt.le) r q
      let i_row := ((finProdFinEquiv (m := 2 ^ (k + t.val)) (n := 2)).symm
        (finCongr (Nat.pow_succ 2 (k + t.val)) p'.1)).1
      let j_col := (finProdFinEquiv (m := 2 ^ (k - (t.val + 1))) (n := 2)).symm
        (finCongr (by rw [show k - t.val = (k - (t.val + 1)) + 1 by omega, Nat.pow_succ]) q'.2.1)
      if i_row = q'.1 ∧ p'.2.1 = j_col.1 then
        F.transferRight t p'.1 p'.2.1 p'.2.2 (finProdFinEquiv (j_col.2, q'.2.2))
      else 0 := by rfl

/-- Middle switch matrix `M^k` placing `F.switchBlocks i j` in sub-block `(j, i)` of `(i, j)`. -/
def switchMat [Zero R] (F : ButterflyFactors R k s r) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R :=
  Matrix.of fun p q ↦
    let p' := levelColEquiv (Nat.zero_le k) r p; let q' := levelColEquiv (Nat.zero_le k) r q
    if p'.2.1 = q'.1 ∧ q'.2.1 = p'.1 then F.switchBlocks p'.1 q'.1 p'.2.2 q'.2.2 else 0

theorem switchMat_def [Zero R] (F : ButterflyFactors R k s r) :
    F.switchMat = Matrix.of fun p q ↦
      let p' := levelColEquiv (Nat.zero_le k) r p; let q' := levelColEquiv (Nat.zero_le k) r q
      if p'.2.1 = q'.1 ∧ q'.2.1 = p'.1 then F.switchBlocks p'.1 q'.1 p'.2.2 q'.2.2
      else 0 := by rfl

/-- Entry evaluation of `switchMat` at middle-level block coordinates `(i₁, j₁, α)` and
`(j₂, i₂, β)`. -/
theorem switchMat_apply_mid [Zero R] (F : ButterflyFactors R k s r)
    (i₁ j₁ i₂ j₂ : Fin (2 ^ k)) (α β : Fin r) :
    F.switchMat ((levelColEquiv (Nat.zero_le k) r).symm (i₁, j₁, α))
      ((levelColEquiv (Nat.zero_le k) r).symm (j₂, i₂, β)) =
      if j₁ = j₂ ∧ i₂ = i₁ then F.switchBlocks i₁ j₂ α β else 0 := by
  simp only [switchMat_def, Matrix.of_apply, Equiv.apply_symm_apply]

/-- Ordered product `T (k - 1) * ⋯ * T t` of level transfer matrices from `k - 1` down to `t`. -/
def transferChain [Semiring R]
    (T : Fin k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R) :
    (t : ℕ) → t ≤ k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R
  | t, _ => if hlt : t < k then transferChain T (t + 1) hlt * T ⟨t, hlt⟩ else 1
termination_by t _ => k - t

private theorem transferChain_self [Semiring R]
    (T : Fin k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R) :
    transferChain T k le_rfl = 1 := by rw [transferChain, dite_eq_right (lt_irrefl k)]

private theorem transferChain_step [Semiring R]
    (T : Fin k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) R) (t : Fin k) :
    transferChain T t.val t.isLt.le = transferChain T (t.val + 1) t.isLt * T t := by
  conv_lhs => rw [transferChain, dite_eq_left t.isLt]

/-- Assembled `(2 * k + 3)`-factor butterfly operator `U^L * G^{L-1} * ⋯ * M^k * ⋯ * (V^L)ᴴ`. -/
def toMatrix [Semiring R] [StarRing R] (F : ButterflyFactors R k s r) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) R :=
  blockDiagonalFin F.leafLeft * transferChain F.transferLeftMat 0 (Nat.zero_le k) *
    F.switchMat * (transferChain F.transferRightMat 0 (Nat.zero_le k))ᴴ *
    (blockDiagonalFin F.leafRight)ᴴ

theorem toMatrix_def [Semiring R] [StarRing R] (F : ButterflyFactors R k s r) :
    F.toMatrix = blockDiagonalFin F.leafLeft * transferChain F.transferLeftMat 0 (Nat.zero_le k) *
      F.switchMat * (transferChain F.transferRightMat 0 (Nat.zero_le k))ᴴ *
      (blockDiagonalFin F.leafRight)ᴴ := by rfl

/-- Recursive block family `U_{i, j}^{k + t}` (`t ≤ k`) from leaf (`t = k`) to middle (`t = 0`). -/
def factorBlocksAux [Semiring R]
    (leaf : Fin (2 ^ (2 * k)) → Matrix (Fin s) (Fin r) R)
    (transfer : (t : Fin k) → Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) →
      Matrix (Fin r) (Fin (2 * r)) R) :
    (t : ℕ) → t ≤ k →
      Fin (2 ^ (k + t)) → Fin (2 ^ (k - t)) → Matrix (Fin (2 ^ (k - t) * s)) (Fin r) R
  | t, _ =>
      if hlt : t < k then
        let tf : Fin k := ⟨t, hlt⟩; let prev := factorBlocksAux leaf transfer (t + 1) hlt
        let hkt : k - t = (k - (t + 1)) + 1 := by omega
        fun i j ↦
          let j'c := (finProdFinEquiv (m := 2 ^ (k - (t + 1))) (n := 2)).symm
            (finCongr (by rw [hkt, Nat.pow_succ]) j)
          Matrix.of fun x α ↦
            let bx := (finProdFinEquiv (m := 2) (n := 2 ^ (k - (t + 1)) * s)).symm
              (finCongr (by rw [hkt, Nat.pow_succ', mul_assoc]) x)
            let i' := finCongr (Nat.pow_succ 2 (k + t)) (finProdFinEquiv (i, bx.1))
            ∑ β : Fin r,
              prev i' j'c.1 bx.2 β * transfer tf i' j'c.1 β (finProdFinEquiv (j'c.2, α))
      else
        let htk : t = k := by omega
        fun i _ ↦ (leaf (finCongr (by rw [htk, two_mul]) i)).submatrix
          (finCongr (by rw [show k - t = 0 by omega, pow_zero, one_mul])) id
termination_by t _ => k - t

/-- Intermediate left blocks `U_{i, j}^{k + t}` for `t : Fin (k + 1)`. -/
def leftBlockAt [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    Fin (2 ^ (k + t.val)) → Fin (2 ^ (k - t.val)) → Matrix (Fin (2 ^ (k - t.val) * s)) (Fin r) R :=
  factorBlocksAux F.leafLeft F.transferLeft t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Intermediate right blocks `V_{i, j}^{k + t}` for `t : Fin (k + 1)`. -/
def rightBlockAt [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    Fin (2 ^ (k + t.val)) → Fin (2 ^ (k - t.val)) → Matrix (Fin (2 ^ (k - t.val) * s)) (Fin r) R :=
  factorBlocksAux F.leafRight F.transferRight t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Assemble block family `U` at level `k + t` (`t ≤ k`) into a `(2^(2k)*s) × (2^(2k)*r)` matrix. -/
def assembleFactorMat [Zero R] {t : ℕ} (ht : t ≤ k)
    (U : Fin (2 ^ (k + t)) → Fin (2 ^ (k - t)) → Matrix (Fin (2 ^ (k - t) * s)) (Fin r) R) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * r)) R :=
  Matrix.of fun p q ↦
    let p' := levelRowEquiv ht s p; let q' := levelColEquiv ht r q
    if p'.1 = q'.1 then U p'.1 q'.2.1 p'.2 q'.2.2 else 0

/-- Assembled intermediate left factor `U^{k + t}` at level `t : Fin (k + 1)`. -/
def leftFactorAt [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * r)) R :=
  assembleFactorMat (Nat.lt_succ_iff.mp t.isLt) (F.leftBlockAt t)

/-- Assembled intermediate right factor `V^{k + t}` at level `t : Fin (k + 1)`. -/
def rightFactorAt [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * r)) R :=
  assembleFactorMat (Nat.lt_succ_iff.mp t.isLt) (F.rightBlockAt t)

theorem leftFactorAt_def [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    F.leftFactorAt t =
      assembleFactorMat (Nat.lt_succ_iff.mp t.isLt) (F.leftBlockAt t) := by rfl

theorem rightFactorAt_def [Semiring R] (F : ButterflyFactors R k s r) (t : Fin (k + 1)) :
    F.rightFactorAt t =
      assembleFactorMat (Nat.lt_succ_iff.mp t.isLt) (F.rightBlockAt t) := by rfl

private lemma assembleFactorMat_last [Semiring R]
    (leaf : Fin (2 ^ (2 * k)) → Matrix (Fin s) (Fin r) R)
    (transfer : (t : Fin k) → Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) →
      Matrix (Fin r) (Fin (2 * r)) R) :
    assembleFactorMat (le_refl k) (factorBlocksAux leaf transfer k le_rfl) =
      blockDiagonalFin leaf := by
  ext p q; simp only [assembleFactorMat, blockDiagonalFin_apply, Matrix.of_apply]
  have hpq_iff : (levelRowEquiv (le_refl k) s p).1 = (levelColEquiv (le_refl k) r q).1 ↔
      p.divNat = q.divNat := by simp [levelRowEquiv, levelColEquiv, Fin.ext_iff, Fin.divNat]
  by_cases hpq : p.divNat = q.divNat
  · rw [ite_eq_left (hpq_iff.mpr hpq), ite_eq_left hpq, factorBlocksAux,
      dite_eq_right (lt_irrefl k)]
    simp only [Matrix.submatrix_apply, id_eq]; congr 1 <;>
      · ext; simp [levelRowEquiv, levelColEquiv, Fin.divNat, Fin.modNat]
  · rw [ite_eq_right (hpq_iff.not.mpr hpq), ite_eq_right hpq]

private lemma assembleFactorMat_step [Semiring R]
    (leaf : Fin (2 ^ (2 * k)) → Matrix (Fin s) (Fin r) R)
    (transfer : (t : Fin k) → Fin (2 ^ (k + t.val + 1)) → Fin (2 ^ (k - (t.val + 1))) →
      Matrix (Fin r) (Fin (2 * r)) R) (t : Fin k) :
    assembleFactorMat t.isLt.le (factorBlocksAux leaf transfer t.val t.isLt.le) =
      assembleFactorMat t.isLt (factorBlocksAux leaf transfer (t.val + 1) t.isLt) *
        assembleTransferMat t (transfer t) := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_equiv (levelColEquiv t.isLt r) _
    (fun z ↦ assembleFactorMat t.isLt (factorBlocksAux leaf transfer (t.val + 1) t.isLt) p
        ((levelColEquiv t.isLt r).symm z) *
      assembleTransferMat t (transfer t) ((levelColEquiv t.isLt r).symm z) q) (fun _ ↦ by simp)]
  simp_rw [Fintype.sum_prod_type]
  let p_t := levelRowEquiv t.isLt.le s p; let p_s := levelRowEquiv t.isLt s p
  let q_t := levelColEquiv t.isLt.le r q
  have hkt : k - t.val = (k - (t.val + 1)) + 1 := by omega
  let bx := (finProdFinEquiv (m := 2) (n := 2 ^ (k - (t.val + 1)) * s)).symm
    (finCongr (by rw [hkt, Nat.pow_succ', mul_assoc]) p_t.2)
  let j'c := (finProdFinEquiv (m := 2 ^ (k - (t.val + 1))) (n := 2)).symm
    (finCongr (by rw [hkt, Nat.pow_succ]) q_t.2.1)
  have hpi : p_s.1 = finCongr (Nat.pow_succ 2 (k + t.val)) (finProdFinEquiv (p_t.1, bx.1)) :=
    Fin.ext (levelRowEquiv_succ_fst t.isLt s p)
  have hpx : p_s.2 = bx.2 := Fin.ext (levelRowEquiv_succ_snd t.isLt s p)
  have hi_div : ((finProdFinEquiv (m := 2 ^ (k + t.val)) (n := 2)).symm
      (finCongr (Nat.pow_succ 2 (k + t.val)) p_s.1)).1 = p_t.1 := by
    ext; simp only [finProdFinEquiv_symm_apply, Fin.divNat, hpi]
    change (bx.1.val + 2 * p_t.1.val) / 2 = p_t.1.val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bx.1.isLt, Nat.zero_add]
  rw [Fintype.sum_eq_single p_s.1 (fun i' hi' ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by
      simp only [assembleFactorMat, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [ite_eq_right (fun h ↦ hi' h.symm), zero_mul]),
    Fintype.sum_eq_single j'c.1 (fun _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [assembleTransferMat, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [ite_eq_right (fun ⟨_, h2⟩ ↦ hj' h2), mul_zero])]
  simp only [assembleFactorMat, assembleTransferMat, Matrix.of_apply, Equiv.apply_symm_apply]
  by_cases hpq : p_t.1 = q_t.1
  · rw [ite_eq_left hpq]; conv_lhs => rw [factorBlocksAux, dite_eq_left t.isLt]
    simp only [Matrix.of_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [ite_eq_left (rfl : p_s.1 = p_s.1), ite_eq_left ⟨hi_div.trans hpq, rfl⟩, hpi, hpx]
  · rw [ite_eq_right hpq, Finset.sum_eq_zero]; intro β _
    have hneg : ¬ (((finProdFinEquiv (m := 2 ^ (k + t.val)) (n := 2)).symm
        (finCongr (Nat.pow_succ 2 (k + t.val)) p_s.1)).1 = q_t.1 ∧ j'c.1 = j'c.1) :=
      fun ⟨h1, _⟩ ↦ hpq (hi_div.symm.trans h1)
    rw [ite_eq_right hneg, mul_zero]

@[simp] theorem leftFactorAt_last [Semiring R] (F : ButterflyFactors R k s r) :
    F.leftFactorAt (Fin.last k) = blockDiagonalFin F.leafLeft := by
  simpa only [leftFactorAt_def, leftBlockAt, Fin.val_last] using
    assembleFactorMat_last F.leafLeft F.transferLeft

@[simp] theorem rightFactorAt_last [Semiring R] (F : ButterflyFactors R k s r) :
    F.rightFactorAt (Fin.last k) = blockDiagonalFin F.leafRight := by
  simpa only [rightFactorAt_def, rightBlockAt, Fin.val_last] using
    assembleFactorMat_last F.leafRight F.transferRight

/-- **Recursive splitting law for `leftFactorAt`**: `U^{k + t} = U^{k + t + 1} * G^{k + t}`. -/
theorem leftFactorAt_eq_succ_mul [Semiring R] (F : ButterflyFactors R k s r) (t : Fin k) :
    F.leftFactorAt t.castSucc = F.leftFactorAt t.succ * F.transferLeftMat t := by
  simpa only [leftFactorAt_def, leftBlockAt, transferLeftMat_def, Fin.val_castSucc,
    Fin.val_succ] using assembleFactorMat_step F.leafLeft F.transferLeft t

/-- **Recursive splitting law for `rightFactorAt`**: `V^{k + t} = V^{k + t + 1} * H^{k + t}`. -/
theorem rightFactorAt_eq_succ_mul [Semiring R] (F : ButterflyFactors R k s r) (t : Fin k) :
    F.rightFactorAt t.castSucc = F.rightFactorAt t.succ * F.transferRightMat t := by
  simpa only [rightFactorAt_def, rightBlockAt, transferRightMat_def, Fin.val_castSucc,
    Fin.val_succ] using assembleFactorMat_step F.leafRight F.transferRight t

private lemma factorAt_eq_leaf_mul_transferChain [Semiring R]
    (F : ButterflyFactors R k s r) (t : ℕ) (ht : t ≤ k) :
    F.leftFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ =
      blockDiagonalFin F.leafLeft * transferChain F.transferLeftMat t ht ∧
    F.rightFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ =
      blockDiagonalFin F.leafRight * transferChain F.transferRightMat t ht := by
  generalize hm : k - t = m
  induction m generalizing t with
  | zero =>
    have htk : t = k := by omega
    subst t
    rw [show (⟨k, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
      leftFactorAt_last, rightFactorAt_last, transferChain_self, transferChain_self,
      Matrix.mul_one, Matrix.mul_one]
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hlt : t < k := by omega
    have hih := ih (t + 1) hlt (by omega); let tf : Fin k := ⟨t, hlt⟩
    rw [show (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.castSucc from Fin.ext rfl,
      leftFactorAt_eq_succ_mul F tf, rightFactorAt_eq_succ_mul F tf,
      show tf.succ = ⟨t + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext rfl, hih.1, hih.2,
      Matrix.mul_assoc, Matrix.mul_assoc, ← transferChain_step F.transferLeftMat tf,
      ← transferChain_step F.transferRightMat tf]
    exact ⟨rfl, rfl⟩

/-- **Butterfly telescoping theorem**: `F.toMatrix` equals the middle-level factorization
`F.leftFactorAt 0 * F.switchMat * (F.rightFactorAt 0)ᴴ`. -/
theorem toMatrix_eq_mid [Semiring R] [StarRing R] (F : ButterflyFactors R k s r) :
    F.toMatrix = F.leftFactorAt 0 * F.switchMat * (F.rightFactorAt 0)ᴴ := by
  have h := factorAt_eq_leaf_mul_transferChain F 0 (Nat.zero_le k)
  rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ : Fin (k + 1)) = 0 from Fin.ext rfl] at h
  rw [toMatrix_def, h.1, h.2, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
end Assembly
end ButterflyFactors

/-- Extract the `(i, j)` middle-level block (`(2 ^ k * s) × (2 ^ k * s)`). -/
def midBlock {k s : ℕ} {R : Type*} (A : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) R)
    (i j : Fin (2 ^ k)) : Matrix (Fin (2 ^ k * s)) (Fin (2 ^ k * s)) R :=
  A.submatrix (fun x ↦ (levelRowEquiv (Nat.zero_le k) s).symm (i, x))
    (fun y ↦ (levelRowEquiv (Nat.zero_le k) s).symm (j, y))

theorem midBlock_def {k s : ℕ} {R : Type*}
    (A : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) R) (i j : Fin (2 ^ k)) :
    midBlock A i j = A.submatrix (fun x ↦ (levelRowEquiv (Nat.zero_le k) s).symm (i, x))
      (fun y ↦ (levelRowEquiv (Nat.zero_le k) s).symm (j, y)) := by rfl

@[simp, grind =] theorem midBlock_apply {k s : ℕ} {R : Type*}
    (A : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) R)
    (i j : Fin (2 ^ k)) (x y : Fin (2 ^ k * s)) :
    midBlock A i j x y = A ((levelRowEquiv (Nat.zero_le k) s).symm (i, x))
      ((levelRowEquiv (Nat.zero_le k) s).symm (j, y)) := by rfl

@[simp] theorem midBlock_one_diag {k s : ℕ} {R : Type*} [Zero R] [One R] (i : Fin (2 ^ k)) :
    midBlock (1 : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) R) i i = 1 := by
  ext x y; simp [midBlock_apply, Matrix.one_apply,
    (levelRowEquiv (Nat.zero_le k) s).symm.injective.eq_iff]

namespace ButterflyFactors
/-- **Middle-level block extraction formula**: the `(i, j)` block of size
`(2 ^ k * s) × (2 ^ k * s)` of `F.toMatrix` equals `U_{i, j}^k * S_{i, j}^k * (V_{j, i}^k)ᴴ`. -/
theorem midBlock_toMatrix {k s r : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (F : ButterflyFactors R k s r) (i j : Fin (2 ^ k)) :
    midBlock F.toMatrix i j =
      F.leftBlockAt 0 i j * F.switchBlocks i j * (F.rightBlockAt 0 j i)ᴴ := by
  ext x y
  let i₀ : Fin (2 ^ (k + 0)) := i; let j₀ : Fin (2 ^ (k + 0)) := j
  let i₁₀ : Fin (2 ^ (k - 0)) := i; let j₁₀ : Fin (2 ^ (k - 0)) := j
  let x₀ : Fin (2 ^ (k - 0) * s) := x; let y₀ : Fin (2 ^ (k - 0) * s) := y
  have hL0 : F.leftFactorAt 0 = assembleFactorMat (Nat.zero_le k) (F.leftBlockAt 0) := rfl
  have hR0 : F.rightFactorAt 0 = assembleFactorMat (Nat.zero_le k) (F.rightBlockAt 0) := rfl
  rw [midBlock_apply, toMatrix_eq_mid, hL0, hR0, Matrix.mul_assoc, Matrix.mul_apply,
    show (levelRowEquiv (Nat.zero_le k) s).symm (i, x) =
      (levelRowEquiv (Nat.zero_le k) s).symm (i₀, x₀) from rfl,
    show (levelRowEquiv (Nat.zero_le k) s).symm (j, y) =
      (levelRowEquiv (Nat.zero_le k) s).symm (j₀, y₀) from rfl,
    Fintype.sum_equiv (levelColEquiv (Nat.zero_le k) r) _
      (fun z ↦ assembleFactorMat (Nat.zero_le k) (F.leftBlockAt 0)
          ((levelRowEquiv (Nat.zero_le k) s).symm (i₀, x₀))
          ((levelColEquiv (Nat.zero_le k) r).symm z) *
        (F.switchMat * (assembleFactorMat (Nat.zero_le k) (F.rightBlockAt 0))ᴴ)
          ((levelColEquiv (Nat.zero_le k) r).symm z)
          ((levelRowEquiv (Nat.zero_le k) s).symm (j₀, y₀))) (fun _ ↦ by simp)]
  simp_rw [Fintype.sum_prod_type]
  have hsw_eval : ∀ j₁ : Fin (2 ^ (k - 0)), ∀ α : Fin r,
      (F.switchMat * (assembleFactorMat (Nat.zero_le k) (F.rightBlockAt 0))ᴴ)
        ((levelColEquiv (Nat.zero_le k) r).symm (i₀, j₁, α))
        ((levelRowEquiv (Nat.zero_le k) s).symm (j₀, y₀)) =
      if j₁ = j₁₀ then ∑ β : Fin r, F.switchBlocks i j α β * star (F.rightBlockAt 0 j i y β)
      else 0 := by
    intro j₁ α
    rw [Matrix.mul_apply, Fintype.sum_equiv (levelColEquiv (Nat.zero_le k) r) _
      (fun w ↦ F.switchMat ((levelColEquiv (Nat.zero_le k) r).symm (i₀, j₁, α))
          ((levelColEquiv (Nat.zero_le k) r).symm w) *
        (assembleFactorMat (Nat.zero_le k) (F.rightBlockAt 0))ᴴ
          ((levelColEquiv (Nat.zero_le k) r).symm w)
          ((levelRowEquiv (Nat.zero_le k) s).symm (j₀, y₀))) (fun _ ↦ by simp)]
    simp_rw [Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single j₀ fun j₂ hj₂ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Matrix.conjTranspose_apply, assembleFactorMat, Matrix.of_apply,
          Equiv.apply_symm_apply]
        rw [ite_eq_right (fun h ↦ hj₂ h.symm), star_zero, mul_zero]).trans ?_
    refine (Fintype.sum_eq_single i₁₀ fun i₂ hi₂ ↦ Finset.sum_eq_zero fun β _ ↦ by
      simp only [switchMat_def, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [ite_eq_right (fun h ↦ hi₂ h.2), zero_mul]).trans ?_
    by_cases hjj : j₁ = j₁₀
    · subst hjj; rw [ite_eq_left (rfl : j₁ = j₁)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [switchMat_def, Matrix.of_apply, Equiv.apply_symm_apply,
        Matrix.conjTranspose_apply, assembleFactorMat, ↓reduceIte]
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hjj]; exact Finset.sum_eq_zero fun β _ ↦ by
        simp only [switchMat_def, Matrix.of_apply, Equiv.apply_symm_apply]
        rw [ite_eq_right (fun h ↦ hjj h.1), zero_mul]
  refine (Fintype.sum_eq_single i₀ fun i₁ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by
      simp only [assembleFactorMat, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [ite_eq_right (fun h ↦ hi₁ h.symm), zero_mul]).trans ?_
  simp_rw [hsw_eval]
  refine (Fintype.sum_eq_single j₁₀ fun j₁ hj₁ ↦ by simp [hj₁]).trans ?_
  simp only [↓reduceIte, assembleFactorMat, Matrix.of_apply, Equiv.apply_symm_apply]
  calc (∑ α : Fin r, F.leftBlockAt 0 i j x α *
        ∑ β : Fin r, F.switchBlocks i j α β * star (F.rightBlockAt 0 j i y β))
      = ∑ β : Fin r, (∑ α : Fin r, F.leftBlockAt 0 i j x α * F.switchBlocks i j α β) *
          star (F.rightBlockAt 0 j i y β) := by
        simp_rw [Finset.mul_sum, ← mul_assoc, Finset.sum_mul]; rw [Finset.sum_comm]
    _ = ∑ β : Fin r, (F.leftBlockAt 0 i j * F.switchBlocks i j) x β *
          (F.rightBlockAt 0 j i)ᴴ β y :=
        Finset.sum_congr rfl fun β _ ↦
          congrArg (fun t ↦ t * (F.rightBlockAt 0 j i)ᴴ β y) Matrix.mul_apply.symm
    _ = (F.leftBlockAt 0 i j * F.switchBlocks i j * (F.rightBlockAt 0 j i)ᴴ) x y :=
        Matrix.mul_apply.symm

/-- **Complementary low-rank property of butterfly matrices**: every middle-level `(i, j)` block
of `F.toMatrix` has rank at most `r`. -/
theorem rank_midBlock_toMatrix_le {k s r : ℕ} {R : Type*} [CommRing R] [StrongRankCondition R]
    [StarRing R] (F : ButterflyFactors R k s r) (i j : Fin (2 ^ k)) :
    (midBlock F.toMatrix i j).rank ≤ r := by
  rw [midBlock_toMatrix, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
end ButterflyFactors
end ButterflyStructure

/-! ### 4. Parameter index equivalence, FLOP counts, and `Asymptotics.IsBigO` complexity -/
section Complexity
/-- Ambient dimension `N = 2 ^ (2 * k) * s` for a `k`-level butterfly factorization. -/
def butterflyDim (k s : ℕ) : ℕ := 2 ^ (2 * k) * s

/-- Exact algebraic scalar entry count of `Matrix.ButterflyFactors R k s r`. -/
def butterflyParamCount (k s r : ℕ) : ℕ :=
  2 * s * r * 2 ^ (2 * k) + (4 * k + 1) * r ^ 2 * 2 ^ (2 * k)

/-- Exact scalar FLOP count (`2` ops per multiply-add) for applying `F.toMatrix` to a vector. -/
def butterflyMatVecFlops (k s r : ℕ) : ℕ :=
  4 * s * r * 2 ^ (2 * k) + (8 * k + 2) * r ^ 2 * 2 ^ (2 * k)

/-- Exact scalar FLOP count for multiplying `F.toMatrix` against a square `N × N` matrix. -/
def butterflyMatMatFlops (k s r : ℕ) : ℕ := (2 ^ (2 * k) * s) * butterflyMatVecFlops k s r

theorem butterflyDim_def (k s : ℕ) : butterflyDim k s = 2 ^ (2 * k) * s := by rfl

theorem butterflyParamCount_def (k s r : ℕ) :
    butterflyParamCount k s r =
      2 * s * r * 2 ^ (2 * k) + (4 * k + 1) * r ^ 2 * 2 ^ (2 * k) := by rfl

theorem butterflyMatVecFlops_def (k s r : ℕ) : butterflyMatVecFlops k s r =
    4 * s * r * 2 ^ (2 * k) + (8 * k + 2) * r ^ 2 * 2 ^ (2 * k) := by rfl

theorem butterflyMatMatFlops_def (k s r : ℕ) :
    butterflyMatMatFlops k s r = (2 ^ (2 * k) * s) * butterflyMatVecFlops k s r := by rfl

namespace ButterflyFactors
/-- Canonical scalar parameter index type for `Matrix.ButterflyFactors R k s r`. -/
abbrev ParamIndex (k s r : ℕ) : Type :=
  (Fin 2 × Fin (2 ^ (2 * k)) × Fin s × Fin r) ⊕
    ((Fin 2 × Σ t : Fin k, Fin (2 ^ (k + t.val + 1)) × Fin (2 ^ (k - (t.val + 1))) ×
        Fin r × Fin (2 * r)) ⊕
      (Fin (2 ^ k) × Fin (2 ^ k) × Fin r × Fin r))

/-- Coordinate bijection identifying `Matrix.ButterflyFactors R k s r` with
`ParamIndex k s r → R`. -/
def coordEquiv (R : Type*) (k s r : ℕ) : ButterflyFactors R k s r ≃ (ParamIndex k s r → R) where
  toFun F idx := match idx with
    | .inl (0, m, u, α) => F.leafLeft m u α
    | .inl (1, m, u, α) => F.leafRight m u α
    | .inr (.inl (0, ⟨t, i, j, α, γ⟩)) => F.transferLeft t i j α γ
    | .inr (.inl (1, ⟨t, i, j, α, γ⟩)) => F.transferRight t i j α γ
    | .inr (.inr (i, j, α, β)) => F.switchBlocks i j α β
  invFun f :=
    { leafLeft := fun m ↦ Matrix.of fun u α ↦ f (.inl (0, m, u, α))
      leafRight := fun m ↦ Matrix.of fun u α ↦ f (.inl (1, m, u, α))
      transferLeft := fun t i j ↦ Matrix.of fun α γ ↦ f (.inr (.inl (0, ⟨t, i, j, α, γ⟩)))
      transferRight := fun t i j ↦ Matrix.of fun α γ ↦ f (.inr (.inl (1, ⟨t, i, j, α, γ⟩)))
      switchBlocks := fun i j ↦ Matrix.of fun α β ↦ f (.inr (.inr (i, j, α, β))) }
  left_inv F := by ext <;> rfl
  right_inv f := by
    funext idx
    rcases idx with ⟨a, m, u, α⟩ | (⟨b, ⟨t, i, j, α, γ⟩⟩ | ⟨i, j, α, β⟩)
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · rfl

/-- Exact cardinality identity `Fintype.card (ParamIndex k s r) = butterflyParamCount k s r`. -/
theorem card_paramIndex_eq (k s r : ℕ) :
    Fintype.card (ParamIndex k s r) = butterflyParamCount k s r := by
  simp only [ParamIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  have hlev : ∀ t : Fin k, 2 ^ (k + t.val + 1) * (2 ^ (k - (t.val + 1)) * (r * (2 * r))) =
      2 * r ^ 2 * 2 ^ (2 * k) := fun t ↦ by
    have hpow : 2 ^ (k + t.val + 1) * 2 ^ (k - (t.val + 1)) = 2 ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ (k + t.val + 1) * (2 ^ (k - (t.val + 1)) * (r * (2 * r)))
        = (2 ^ (k + t.val + 1) * 2 ^ (k - (t.val + 1))) * (2 * r ^ 2) := by ring
      _ = 2 ^ (2 * k) * (2 * r ^ 2) := by rw [hpow]
      _ = 2 * r ^ 2 * 2 ^ (2 * k) := by ring
  simp_rw [hlev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    butterflyParamCount_def, show 2 ^ k * (2 ^ k * (r * r)) = (2 ^ k * 2 ^ k) * r ^ 2 by ring,
    ← pow_add, ← two_mul]
  ring
end ButterflyFactors

private lemma butterfly_linear_log_bound (a b c : ℕ) {k s r : ℕ}
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (a : ℝ) * s * r * 2 ^ (2 * k) + ((b : ℝ) * k + c) * r ^ 2 * 2 ^ (2 * k) ≤
      (((a + b + c : ℕ) : ℝ) / (2 * Real.log 2)) * ((r : ℝ) ^ 2 *
        ((s * 2 ^ (2 * k) : ℕ) : ℝ) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set N : ℝ := ((s * 2 ^ (2 * k) : ℕ) : ℝ); set L : ℝ := Real.log N
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
  have hN_eq : (s : ℝ) * (2 : ℝ) ^ (2 * k) = N := by simp [N]
  have h2k_le : (2 : ℝ) ^ (2 * k) ≤ N := by rw [← hN_eq]; nlinarith
  have hlog_ge : (2 * k : ℝ) * Real.log 2 ≤ L := by
    rw [show (2 * k : ℝ) * Real.log 2 = ((2 * k : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      ← Real.log_pow 2 (2 * k)]; exact Real.log_le_log (by positivity) h2k_le
  have hL_ge : 2 * Real.log 2 ≤ L := by nlinarith
  have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : ((a : ℝ) * s * r * 2 ^ (2 * k)) * (2 * Real.log 2) ≤
      (a : ℝ) * ((r : ℝ) ^ 2 * N * L) := by
    rw [show ((a : ℝ) * s * r * 2 ^ (2 * k)) * (2 * Real.log 2) =
        ((a : ℝ) * r * N) * (2 * Real.log 2) by rw [← hN_eq]; ring,
      show (a : ℝ) * ((r : ℝ) ^ 2 * N * L) = ((a : ℝ) * r ^ 2 * N) * L by ring]
    exact mul_le_mul (by gcongr) hL_ge (by positivity) (by positivity)
  have h2 : (((b : ℝ) * k + c) * r ^ 2 * 2 ^ (2 * k)) * (2 * Real.log 2) ≤
      ((b + c : ℕ) : ℝ) * ((r : ℝ) ^ 2 * N * L) := by
    rw [show (((b : ℝ) * k + c) * r ^ 2 * 2 ^ (2 * k)) * (2 * Real.log 2) =
        (((b : ℝ) * k + c) * (2 * Real.log 2)) * ((r : ℝ) ^ 2 * 2 ^ (2 * k)) by ring,
      show ((b + c : ℕ) : ℝ) * ((r : ℝ) ^ 2 * N * L) =
        (((b + c : ℕ) : ℝ) * L) * ((r : ℝ) ^ 2 * N) by ring]
    exact mul_le_mul (by push_cast; nlinarith) (by gcongr) (by positivity) (by positivity)
  linarith [h1, h2, show ((a + b + c : ℕ) : ℝ) * ((r : ℝ) ^ 2 * N * L) =
    (a : ℝ) * ((r : ℝ) ^ 2 * N * L) + ((b + c : ℕ) : ℝ) * ((r : ℝ) ^ 2 * N * L) by push_cast; ring]

private lemma butterfly_isBigO_of_linear_log (f : ℕ → ℕ) (a b c s r : ℕ)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hf : ∀ k, (f k : ℝ) ≤
      (a : ℝ) * s * r * 2 ^ (2 * k) + ((b : ℝ) * k + c) * r ^ 2 * 2 ^ (2 * k)) :
    (fun k ↦ (f k : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (((a + b + c : ℕ) : ℝ) / (2 * Real.log 2))
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hL : 0 ≤ Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := Real.log_nonneg
    (by exact_mod_cast Nat.mul_pos hs (pow_pos (by decide) (2 * k)))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (hf k).trans (butterfly_linear_log_bound a b c hk hs hr)

/-- Non-asymptotic `O(r ^ 2 * N * log N)` upper bound on `butterflyParamCount`. -/
theorem butterflyParamCount_le {k s r : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (butterflyParamCount k s r : ℝ) ≤ (7 / (2 * Real.log 2)) *
      ((r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) := by
  have h := butterfly_linear_log_bound 2 4 1 hk hs hr
  rw [butterflyParamCount_def]; push_cast at h ⊢; exact h

/-- Asymptotic parameter count `butterflyParamCount k s r = O(r ^ 2 * N * log N)`. -/
theorem butterflyParamCount_isBigO {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ (butterflyParamCount k s r : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) :=
  butterfly_isBigO_of_linear_log (fun k ↦ butterflyParamCount k s r) 2 4 1 s r hs hr fun k ↦ by
    rw [butterflyParamCount_def]; push_cast; ring_nf; rfl

/-- Asymptotic matrix-vector FLOP count `butterflyMatVecFlops = O(r ^ 2 * N * log N)`. -/
theorem butterflyMatVecFlops_isBigO {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ (butterflyMatVecFlops k s r : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) :=
  butterfly_isBigO_of_linear_log (fun k ↦ butterflyMatVecFlops k s r) 4 8 2 s r hs hr
    fun k ↦ by rw [butterflyMatVecFlops_def]; push_cast; ring_nf; rfl

/-- Asymptotic matrix-matrix FLOP count `butterflyMatMatFlops = O(r ^ 2 * N ^ 2 * log N)`. -/
theorem butterflyMatMatFlops_isBigO {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ (butterflyMatMatFlops k s r : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 2 *
        Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
  refine ((butterflyMatVecFlops_isBigO hs hr).mul (Asymptotics.isBigO_refl
    (fun k ↦ ((s * 2 ^ (2 * k) : ℕ) : ℝ)) Filter.atTop)).congr (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [butterflyMatMatFlops_def]; push_cast; ring
  · ring
end Complexity

/-! ### 5. Positive and negative `Fin 4` witnesses at `(k, s, r) = (1, 1, 1)` -/
section Witnesses
/-- **Positive `Fin 4` witness**: nonzero `4 × 4` real matrix represented at `(1, 1, 1)`. -/
theorem exists_butterflyFactors_ne_zero_fin_four :
    ∃ F : ButterflyFactors ℝ 1 1 1, F.toMatrix ≠ 0 := by
  let F : ButterflyFactors ℝ 1 1 1 :=
    { leafLeft := fun _ ↦ 1, leafRight := fun _ ↦ 1,
      transferLeft := fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1,
      transferRight := fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1, switchBlocks := fun _ _ ↦ 1 }
  refine ⟨F, fun h0 ↦ ?_⟩
  have hblk := congrArg (fun M ↦ midBlock M 0 0 0 0) h0
  rw [ButterflyFactors.midBlock_toMatrix F 0 0] at hblk
  have h1 : (F.leftBlockAt 0 0 0 * F.switchBlocks 0 0 * (F.rightBlockAt 0 0 0)ᴴ) 0 0 = 1 := by
    simp [F, ButterflyFactors.leftBlockAt, ButterflyFactors.rightBlockAt,
      ButterflyFactors.factorBlocksAux, Matrix.mul_apply, Subsingleton.elim _ (0 : Fin 1)]
  simp only [midBlock_apply, Matrix.zero_apply] at hblk; linarith

/-- **Negative `Fin 4` witness**: `1 : Matrix (Fin 4) (Fin 4) ℝ` admits no `(1, 1, 1)` factor. -/
theorem not_exists_butterflyFactors_one_fin_four :
    ¬ ∃ F : ButterflyFactors ℝ 1 1 1, F.toMatrix = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rintro ⟨F, hF⟩
  have hrank : (midBlock F.toMatrix 0 0).rank ≤ 1 := F.rank_midBlock_toMatrix_le 0 0
  rw [hF, midBlock_one_diag 0, show (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 from by
    simp [Matrix.rank_of_det_ne_zero (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0)]] at hrank
  omega
end Witnesses
end Matrix
