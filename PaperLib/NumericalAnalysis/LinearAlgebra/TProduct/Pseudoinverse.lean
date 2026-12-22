module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Fourier
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Tensor Moore–Penrose Pseudoinverse, T-Invertibility, Least Squares, and CUR Recovery

Spectral and algebraic theory of the tensor Moore–Penrose pseudoinverse under the Kilmer–Martin
T-product on third-order tensors `Fin p → Matrix m n ℝ` and `Fin p → Matrix m n ℂ`:

1. **Tensor Moore–Penrose predicates and uniqueness (`Matrix.IsTMoorePenrose`,
   `Matrix.IsTMoorePenroseReal`)**: the four Penrose equations with `Matrix.tMul` and
   `Matrix.tConjTranspose` (complex) or `Matrix.tTranspose` (real), symmetry, slicewise Fourier
   characterizations, and algebraic uniqueness.
2. **Constructive tensor Moore–Penrose pseudoinverse (`Matrix.tMoorePenrose`,
   `Matrix.tMoorePenroseReal`)**: slicewise Moore–Penrose inversion in the discrete Fourier
   domain via `Matrix.tIfft` and `Matrix.tIfftReal`, preservation of real conjugate symmetry under
   entrywise conjugation of `Matrix.pinv`, Penrose verification, involution, and transpose /
   conjugate-transpose commutation.
3. **T-invertibility (`Matrix.IsTInvertible`, `Matrix.tInv`, `Matrix.tInvReal`) and full-rank
   normal formulas**: two-sided invertibility under `Matrix.tMul`, slicewise `IsUnit`
   characterization in the Fourier domain, product and transpose inversion laws, coincidence with
   `tMoorePenrose` / `tMoorePenroseReal`, and full-column-rank / full-row-rank normal-equation
   pseudoinverse identities.
4. **Tensor Frobenius least squares, two-sided optimality, and exact CUR skeleton recovery**:
   `Matrix.IsTLeastSquares`, Pythagorean residual decomposition via `tMul X (tMoorePenroseReal X)`,
   three-way equivalence (`List.TFAE`) between least-squares minimization, tensor normal equations,
   and range projection, minimum-norm uniqueness, two-sided Frobenius optimality of
   `tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)`, and exact tensor CUR skeleton
   recovery when every Fourier slice of `W` has the same rank as `X`.
5. **Concrete `2 × 2 × 2` (`p = 2`) singular non-invertible witness**:
   `A 0 = 1`, `A 1 = 1` on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` is not t-invertible and satisfies
   `tMoorePenroseReal A = (1 / 4 : ℝ) • A` and `tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A ≠ 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.IsTMoorePenrose`, `Matrix.IsTMoorePenrose.symm`, `Matrix.IsTMoorePenrose.eq`,
  `Matrix.isTMoorePenrose_iff_tFft`, `Matrix.IsTMoorePenroseReal`,
  `Matrix.IsTMoorePenroseReal.symm`, `Matrix.IsTMoorePenroseReal.eq`,
  `Matrix.isTMoorePenroseReal_iff_tFftReal`.
- `Matrix.tMoorePenrose`, `Matrix.tFft_tMoorePenrose`, `Matrix.isTMoorePenrose_tMoorePenrose`,
  `Matrix.tMoorePenrose_eq_iff`, `Matrix.tMoorePenrose_zero`, `Matrix.tMoorePenrose_tIdentity`,
  `Matrix.tMoorePenrose_tMoorePenrose`, `Matrix.tMoorePenrose_tConjTranspose`,
  `Matrix.tMoorePenroseReal`, `Matrix.isConjSymmFreq_pinv_tFftReal`,
  `Matrix.tFftReal_tMoorePenroseReal`, `Matrix.isTMoorePenroseReal_tMoorePenroseReal`,
  `Matrix.tMoorePenroseReal_eq_iff`, `Matrix.tMoorePenroseReal_zero`,
  `Matrix.tMoorePenroseReal_tIdentity`, `Matrix.tMoorePenroseReal_tMoorePenroseReal`,
  `Matrix.tMoorePenroseReal_tTranspose`.
- `Matrix.IsTInvertible`, `Matrix.IsTInvertible.existsUnique`, `Matrix.tInv`, `Matrix.tFft_tInv`,
  `Matrix.isTInvertible_iff_tFft_isUnit`, `Matrix.tMul_tInv_self`, `Matrix.tInv_tMul_self`,
  `Matrix.tMoorePenrose_eq_tInv`, `Matrix.tInvReal`, `Matrix.tFftReal_tInvReal`,
  `Matrix.isTInvertible_iff_tFftReal_isUnit`, `Matrix.tMul_tInvReal_self`,
  `Matrix.tInvReal_tMul_self`, `Matrix.tInvReal_tTranspose`, `Matrix.tInvReal_tMul`,
  `Matrix.tMoorePenroseReal_eq_tInvReal`,
  `Matrix.isTInvertible_tTranspose_tMul_self_of_mulVec_injective`,
  `Matrix.tMoorePenroseReal_eq_of_mulVec_injective`,
  `Matrix.tMoorePenroseReal_tMul_self_of_mulVec_injective`,
  `Matrix.isTInvertible_self_tMul_tTranspose_of_vecMul_injective`,
  `Matrix.tMoorePenroseReal_eq_of_vecMul_injective`,
  `Matrix.tMul_tMoorePenroseReal_self_of_vecMul_injective`.
- `Matrix.IsTLeastSquares`, `Matrix.tFrobNormSq_tMul_sub_eq_tMoorePenroseReal`,
  `Matrix.isTLeastSquares_tfae`, `Matrix.tFrobNormSq_tMoorePenroseReal_tMul_le`,
  `Matrix.tFrobNormSq_eq_tMoorePenroseReal_tMul_iff`,
  `Matrix.tFrobNormSq_sub_tMul_tMul_eq_tMoorePenroseReal`,
  `Matrix.tFrobNormSq_le_of_tMul_tMul_eq`, `Matrix.tFrobNormSq_eq_of_tMul_tMul_eq_iff`,
  `Matrix.tMul_tMul_tMoorePenroseReal_submatrix_eq`,
  `Matrix.tMul_tMul_tMoorePenroseReal_twoSided_submatrix_eq`.
- `Matrix.not_isTInvertible_const_one_fin_two`, `Matrix.tMoorePenroseReal_const_one_fin_two`,
  `Matrix.tMul_tMoorePenroseReal_const_one_fin_two_ne`,
  `Matrix.exists_not_isTInvertible_tMoorePenroseReal_fin_two`.

## References

* Salman Ahmadi-Asl, Naeim Rezaeian, Cesar F. Caiafa, Andre L. F. de Almeidad, *Efficient
  Techniques for Low-Rank Tensor Approximation and Applications in Robust Object Detection*,
  arXiv:2412.02598 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder
open scoped Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Tensor Moore–Penrose pseudoinverse predicates and uniqueness -/

section PenrosePredicates

variable {m n : Type*} {p : ℕ} [Fintype m] [Fintype n]

/-- A complex third-order tensor `Y : Fin p → Matrix n m ℂ` is a *tensor Moore–Penrose
pseudoinverse* of `X : Fin p → Matrix m n ℂ` if it satisfies the four tensor Penrose equations
with respect to `Matrix.tMul` and `Matrix.tConjTranspose`:
`X * Y * X = X`, `Y * X * Y = Y`, `(X * Y)ᴴ = X * Y`, and `(Y * X)ᴴ = Y * X`. -/
def IsTMoorePenrose (X : Fin p → Matrix m n ℂ) (Y : Fin p → Matrix n m ℂ) : Prop :=
  tMul (tMul X Y) X = X ∧
    tMul (tMul Y X) Y = Y ∧
    tConjTranspose (tMul X Y) = tMul X Y ∧
    tConjTranspose (tMul Y X) = tMul Y X

/-- Definitional characterization of `Matrix.IsTMoorePenrose`. -/
theorem isTMoorePenrose_def (X : Fin p → Matrix m n ℂ) (Y : Fin p → Matrix n m ℂ) :
    IsTMoorePenrose X Y ↔
      tMul (tMul X Y) X = X ∧
        tMul (tMul Y X) Y = Y ∧
        tConjTranspose (tMul X Y) = tMul X Y ∧
        tConjTranspose (tMul Y X) = tMul Y X := Iff.rfl

/-- Characterization of `Matrix.IsTMoorePenrose X Y` by the four tensor Penrose equations. -/
@[grind =]
theorem isTMoorePenrose_iff {X : Fin p → Matrix m n ℂ} {Y : Fin p → Matrix n m ℂ} :
    IsTMoorePenrose X Y ↔
      tMul (tMul X Y) X = X ∧
        tMul (tMul Y X) Y = Y ∧
        tConjTranspose (tMul X Y) = tMul X Y ∧
        tConjTranspose (tMul Y X) = tMul Y X := Iff.rfl

/-- Symmetry of `Matrix.IsTMoorePenrose`: if `Y` is a tensor Moore–Penrose inverse of `X`, then
`X` is a tensor Moore–Penrose inverse of `Y`. -/
theorem IsTMoorePenrose.symm {X : Fin p → Matrix m n ℂ} {Y : Fin p → Matrix n m ℂ}
    (h : IsTMoorePenrose X Y) : IsTMoorePenrose Y X :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- **Uniqueness of the complex tensor Moore–Penrose pseudoinverse.** Any two tensors satisfying
`Matrix.IsTMoorePenrose X` are equal. -/
theorem IsTMoorePenrose.eq [NeZero p] {X : Fin p → Matrix m n ℂ} {Y₁ Y₂ : Fin p → Matrix n m ℂ}
    (h₁ : IsTMoorePenrose X Y₁) (h₂ : IsTMoorePenrose X Y₂) : Y₁ = Y₂ := by
  have hXY : tMul X Y₁ = tMul X Y₂ := by
    calc tMul X Y₁
        = tMul (tMul (tMul X Y₂) X) Y₁ := by rw [h₂.1]
      _ = tMul (tMul X Y₂) (tMul X Y₁) := by rw [tMul_assoc, tMul_assoc]
      _ = tMul (tConjTranspose (tMul X Y₂)) (tConjTranspose (tMul X Y₁)) := by
            rw [h₂.2.2.1, h₁.2.2.1]
      _ = tConjTranspose (tMul (tMul X Y₁) (tMul X Y₂)) := by rw [← tConjTranspose_tMul]
      _ = tConjTranspose (tMul (tMul (tMul X Y₁) X) Y₂) := by
            rw [tMul_assoc (tMul X Y₁) X Y₂]
      _ = tConjTranspose (tMul X Y₂) := by rw [h₁.1]
      _ = tMul X Y₂ := h₂.2.2.1
  have hYX : tMul Y₁ X = tMul Y₂ X := by
    calc tMul Y₁ X
        = tMul Y₁ (tMul (tMul X Y₂) X) := by rw [h₂.1]
      _ = tMul (tMul Y₁ X) (tMul Y₂ X) := by simp only [tMul_assoc]
      _ = tMul (tConjTranspose (tMul Y₁ X)) (tConjTranspose (tMul Y₂ X)) := by
            rw [h₁.2.2.2, h₂.2.2.2]
      _ = tConjTranspose (tMul (tMul Y₂ X) (tMul Y₁ X)) := by rw [← tConjTranspose_tMul]
      _ = tConjTranspose (tMul Y₂ (tMul (tMul X Y₁) X)) := by
            congr 1
            simp only [tMul_assoc]
      _ = tConjTranspose (tMul Y₂ X) := by rw [h₁.1]
      _ = tMul Y₂ X := h₂.2.2.2
  calc Y₁
      = tMul (tMul Y₁ X) Y₁ := h₁.2.1.symm
    _ = tMul (tMul Y₂ X) Y₁ := by rw [hYX]
    _ = tMul Y₂ (tMul X Y₁) := tMul_assoc Y₂ X Y₁
    _ = tMul Y₂ (tMul X Y₂) := by rw [hXY]
    _ = tMul (tMul Y₂ X) Y₂ := (tMul_assoc Y₂ X Y₂).symm
    _ = Y₂ := h₂.2.1

/-- Fourier characterization of `Matrix.IsTMoorePenrose`: `Y` is a tensor Moore–Penrose
pseudoinverse of `X` if and only if `tFft Y ξ` is a matrix Moore–Penrose inverse of `tFft X ξ`
at every frequency `ξ : Fin p`. -/
theorem isTMoorePenrose_iff_tFft [NeZero p] {X : Fin p → Matrix m n ℂ}
    {Y : Fin p → Matrix n m ℂ} :
    IsTMoorePenrose X Y ↔ ∀ ξ : Fin p, IsMoorePenroseInverse (tFft X ξ) (tFft Y ξ) := by
  rw [isTMoorePenrose_iff,
    ← tFft_inj (X := tMul (tMul X Y) X),
    ← tFft_inj (X := tMul (tMul Y X) Y),
    ← tFft_inj (X := tConjTranspose (tMul X Y)),
    ← tFft_inj (X := tConjTranspose (tMul Y X))]
  simp only [funext_iff, tFft_tMul, tFft_tConjTranspose, isMoorePenroseInverse_iff,
    Matrix.IsHermitian, forall_and]

/-- A real third-order tensor `Y : Fin p → Matrix n m ℝ` is a *real tensor Moore–Penrose
pseudoinverse* of `X : Fin p → Matrix m n ℝ` if it satisfies the four tensor Penrose equations
with respect to `Matrix.tMul` and `Matrix.tTranspose`:
`X * Y * X = X`, `Y * X * Y = Y`, `(X * Y)ᵀ = X * Y`, and `(Y * X)ᵀ = Y * X`. -/
def IsTMoorePenroseReal (X : Fin p → Matrix m n ℝ) (Y : Fin p → Matrix n m ℝ) : Prop :=
  tMul (tMul X Y) X = X ∧
    tMul (tMul Y X) Y = Y ∧
    tTranspose (tMul X Y) = tMul X Y ∧
    tTranspose (tMul Y X) = tMul Y X

/-- Definitional characterization of `Matrix.IsTMoorePenroseReal`. -/
theorem isTMoorePenroseReal_def (X : Fin p → Matrix m n ℝ) (Y : Fin p → Matrix n m ℝ) :
    IsTMoorePenroseReal X Y ↔
      tMul (tMul X Y) X = X ∧
        tMul (tMul Y X) Y = Y ∧
        tTranspose (tMul X Y) = tMul X Y ∧
        tTranspose (tMul Y X) = tMul Y X := Iff.rfl

/-- Characterization of `Matrix.IsTMoorePenroseReal X Y` by the four real tensor Penrose equations.
-/
@[grind =]
theorem isTMoorePenroseReal_iff {X : Fin p → Matrix m n ℝ} {Y : Fin p → Matrix n m ℝ} :
    IsTMoorePenroseReal X Y ↔
      tMul (tMul X Y) X = X ∧
        tMul (tMul Y X) Y = Y ∧
        tTranspose (tMul X Y) = tMul X Y ∧
        tTranspose (tMul Y X) = tMul Y X := Iff.rfl

/-- Symmetry of `Matrix.IsTMoorePenroseReal`: if `Y` is a real tensor Moore–Penrose inverse of
`X`, then `X` is a real tensor Moore–Penrose inverse of `Y`. -/
theorem IsTMoorePenroseReal.symm {X : Fin p → Matrix m n ℝ} {Y : Fin p → Matrix n m ℝ}
    (h : IsTMoorePenroseReal X Y) : IsTMoorePenroseReal Y X :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- **Uniqueness of the real tensor Moore–Penrose pseudoinverse.** Any two real tensors satisfying
`Matrix.IsTMoorePenroseReal X` are equal. -/
theorem IsTMoorePenroseReal.eq [NeZero p] {X : Fin p → Matrix m n ℝ} {Y₁ Y₂ : Fin p → Matrix n m ℝ}
    (h₁ : IsTMoorePenroseReal X Y₁) (h₂ : IsTMoorePenroseReal X Y₂) : Y₁ = Y₂ := by
  have hXY : tMul X Y₁ = tMul X Y₂ := by
    calc tMul X Y₁
        = tMul (tMul (tMul X Y₂) X) Y₁ := by rw [h₂.1]
      _ = tMul (tMul X Y₂) (tMul X Y₁) := by rw [tMul_assoc, tMul_assoc]
      _ = tMul (tTranspose (tMul X Y₂)) (tTranspose (tMul X Y₁)) := by
            rw [h₂.2.2.1, h₁.2.2.1]
      _ = tTranspose (tMul (tMul X Y₁) (tMul X Y₂)) := by rw [← tTranspose_tMul]
      _ = tTranspose (tMul (tMul (tMul X Y₁) X) Y₂) := by
            rw [tMul_assoc (tMul X Y₁) X Y₂]
      _ = tTranspose (tMul X Y₂) := by rw [h₁.1]
      _ = tMul X Y₂ := h₂.2.2.1
  have hYX : tMul Y₁ X = tMul Y₂ X := by
    calc tMul Y₁ X
        = tMul Y₁ (tMul (tMul X Y₂) X) := by rw [h₂.1]
      _ = tMul (tMul Y₁ X) (tMul Y₂ X) := by simp only [tMul_assoc]
      _ = tMul (tTranspose (tMul Y₁ X)) (tTranspose (tMul Y₂ X)) := by
            rw [h₁.2.2.2, h₂.2.2.2]
      _ = tTranspose (tMul (tMul Y₂ X) (tMul Y₁ X)) := by rw [← tTranspose_tMul]
      _ = tTranspose (tMul Y₂ (tMul (tMul X Y₁) X)) := by
            congr 1
            simp only [tMul_assoc]
      _ = tTranspose (tMul Y₂ X) := by rw [h₁.1]
      _ = tMul Y₂ X := h₂.2.2.2
  calc Y₁
      = tMul (tMul Y₁ X) Y₁ := h₁.2.1.symm
    _ = tMul (tMul Y₂ X) Y₁ := by rw [hYX]
    _ = tMul Y₂ (tMul X Y₁) := tMul_assoc Y₂ X Y₁
    _ = tMul Y₂ (tMul X Y₂) := by rw [hXY]
    _ = tMul (tMul Y₂ X) Y₂ := (tMul_assoc Y₂ X Y₂).symm
    _ = Y₂ := h₂.2.1

/-- Fourier characterization of `Matrix.IsTMoorePenroseReal`: `Y` is a real tensor Moore–Penrose
pseudoinverse of `X` if and only if `tFftReal Y ξ` is a matrix Moore–Penrose inverse of
`tFftReal X ξ` at every frequency `ξ : Fin p`. -/
theorem isTMoorePenroseReal_iff_tFftReal [NeZero p] {X : Fin p → Matrix m n ℝ}
    {Y : Fin p → Matrix n m ℝ} :
    IsTMoorePenroseReal X Y ↔ ∀ ξ : Fin p, IsMoorePenroseInverse (tFftReal X ξ) (tFftReal Y ξ) := by
  rw [isTMoorePenroseReal_iff,
    ← tFftReal_inj (X := tMul (tMul X Y) X),
    ← tFftReal_inj (X := tMul (tMul Y X) Y),
    ← tFftReal_inj (X := tTranspose (tMul X Y)),
    ← tFftReal_inj (X := tTranspose (tMul Y X))]
  simp only [funext_iff, tFftReal_tMul, tFftReal_tTranspose,
    isMoorePenroseInverse_iff, Matrix.IsHermitian, forall_and]

end PenrosePredicates

/-! ### 2. Constructive tensor Moore–Penrose pseudoinverse (`tMoorePenrose`, `tMoorePenroseReal`) -/

section ConstructivePinv

variable {m n : Type*} {p : ℕ} [NeZero p] [Fintype m] [Fintype n]

private lemma isHermitian_map_star {k : Type*} {M : Matrix k k ℂ} (hM : M.IsHermitian) :
    (M.map star).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.conjTranspose_map star (fun _ ↦ rfl), hM.eq]

private lemma pinv_map_star (M : Matrix m n ℂ) :
    (M.map star).pinv = M.pinv.map star := by
  change (M.map (starRingEnd ℂ)).pinv = M.pinv.map (starRingEnd ℂ)
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff,
    ← Matrix.map_mul (L := M) (M := M.pinv) (f := starRingEnd ℂ),
    ← Matrix.map_mul (L := M * M.pinv) (M := M) (f := starRingEnd ℂ),
    mul_pinv_mul_self,
    ← Matrix.map_mul (L := M.pinv) (M := M) (f := starRingEnd ℂ),
    ← Matrix.map_mul (L := M.pinv * M) (M := M.pinv) (f := starRingEnd ℂ),
    pinv_mul_self_mul_pinv]
  exact ⟨rfl, rfl, isHermitian_map_star (isHermitian_mul_pinv M),
    isHermitian_map_star (isHermitian_pinv_mul M)⟩

/-- Constructive **complex tensor Moore–Penrose pseudoinverse** of `X : Fin p → Matrix m n ℂ`,
computed by applying `Matrix.pinv` slicewise in the discrete Fourier domain and transforming back
via `Matrix.tIfft`. -/
noncomputable def tMoorePenrose (X : Fin p → Matrix m n ℂ) : Fin p → Matrix n m ℂ :=
  tIfft fun ξ ↦ (tFft X ξ).pinv

/-- Definitional formula for `Matrix.tMoorePenrose`. -/
theorem tMoorePenrose_def (X : Fin p → Matrix m n ℂ) :
    tMoorePenrose X = tIfft fun ξ ↦ (tFft X ξ).pinv := rfl

/-- Each Fourier slice of `tMoorePenrose X` is `(tFft X ξ).pinv`. -/
@[simp, grind =]
theorem tFft_tMoorePenrose (X : Fin p → Matrix m n ℂ) (ξ : Fin p) :
    tFft (tMoorePenrose X) ξ = (tFft X ξ).pinv := by
  rw [tMoorePenrose_def, tFft_tIfft]

/-- `Matrix.tMoorePenrose X` satisfies all four complex tensor Penrose equations for `X`. -/
theorem isTMoorePenrose_tMoorePenrose (X : Fin p → Matrix m n ℂ) :
    IsTMoorePenrose X (tMoorePenrose X) :=
  isTMoorePenrose_iff_tFft.mpr fun ξ ↦ by
    rw [tFft_tMoorePenrose]
    exact isMoorePenroseInverse_pinv (tFft X ξ)

/-- Characterization of `tMoorePenrose X = Y` via the four complex tensor Penrose equations. -/
theorem tMoorePenrose_eq_iff {X : Fin p → Matrix m n ℂ} {Y : Fin p → Matrix n m ℂ} :
    tMoorePenrose X = Y ↔ IsTMoorePenrose X Y :=
  ⟨fun h ↦ h ▸ isTMoorePenrose_tMoorePenrose X,
    fun h ↦ (isTMoorePenrose_tMoorePenrose X).eq h⟩

/-- The complex tensor Moore–Penrose pseudoinverse of `0` is `0`. -/
@[simp, grind =]
theorem tMoorePenrose_zero :
    tMoorePenrose (0 : Fin p → Matrix m n ℂ) = 0 :=
  tMoorePenrose_eq_iff.mpr (isTMoorePenrose_iff_tFft.mpr fun ξ ↦ by
    simp [isMoorePenroseInverse_zero])

/-- The complex tensor Moore–Penrose pseudoinverse of `tIdentity m p ℂ` is `tIdentity m p ℂ`. -/
@[simp, grind =]
theorem tMoorePenrose_tIdentity [DecidableEq m] :
    tMoorePenrose (tIdentity m p ℂ) = tIdentity m p ℂ :=
  tMoorePenrose_eq_iff.mpr (isTMoorePenrose_iff_tFft.mpr fun ξ ↦ by
    simp [isMoorePenroseInverse_one])

/-- Involution law `tMoorePenrose (tMoorePenrose X) = X`. -/
@[simp, grind =]
theorem tMoorePenrose_tMoorePenrose (X : Fin p → Matrix m n ℂ) :
    tMoorePenrose (tMoorePenrose X) = X :=
  tMoorePenrose_eq_iff.mpr (isTMoorePenrose_tMoorePenrose X).symm

/-- Conjugate transposition commutes with `Matrix.tMoorePenrose`:
`tMoorePenrose (tConjTranspose X) = tConjTranspose (tMoorePenrose X)`. -/
@[simp, grind =]
theorem tMoorePenrose_tConjTranspose (X : Fin p → Matrix m n ℂ) :
    tMoorePenrose (tConjTranspose X) = tConjTranspose (tMoorePenrose X) := by
  refine tFft_injective (funext fun ξ ↦ ?_)
  rw [tFft_tMoorePenrose, tFft_tConjTranspose, tFft_tConjTranspose, tFft_tMoorePenrose,
    pinv_conjTranspose]

/-- For every real tensor `X : Fin p → Matrix m n ℝ`, the slicewise pseudoinverse frequency
family `fun ξ ↦ (tFftReal X ξ).pinv` is conjugate symmetric. -/
theorem isConjSymmFreq_pinv_tFftReal (X : Fin p → Matrix m n ℝ) :
    IsConjSymmFreq fun ξ ↦ (tFftReal X ξ).pinv := by
  intro ξ
  dsimp only
  rw [isConjSymmFreq_tFftReal X ξ, pinv_map_star]

/-- Constructive **real tensor Moore–Penrose pseudoinverse** of `X : Fin p → Matrix m n ℝ`,
computed by applying `Matrix.pinv` slicewise in the Fourier domain and inverting via
`Matrix.tIfftReal`. -/
noncomputable def tMoorePenroseReal (X : Fin p → Matrix m n ℝ) : Fin p → Matrix n m ℝ :=
  tIfftReal fun ξ ↦ (tFftReal X ξ).pinv

/-- Definitional formula for `Matrix.tMoorePenroseReal`. -/
theorem tMoorePenroseReal_def (X : Fin p → Matrix m n ℝ) :
    tMoorePenroseReal X = tIfftReal fun ξ ↦ (tFftReal X ξ).pinv := rfl

/-- Each Fourier slice of `tMoorePenroseReal X` is `(tFftReal X ξ).pinv`. -/
@[simp, grind =]
theorem tFftReal_tMoorePenroseReal (X : Fin p → Matrix m n ℝ) (ξ : Fin p) :
    tFftReal (tMoorePenroseReal X) ξ = (tFftReal X ξ).pinv :=
  congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_pinv_tFftReal X)) ξ

/-- Embedding `tMoorePenroseReal X` into complex tensors yields `tMoorePenrose (tComplexOfReal X)`.
-/
@[simp, grind =]
theorem tComplexOfReal_tMoorePenroseReal (X : Fin p → Matrix m n ℝ) :
    tComplexOfReal (tMoorePenroseReal X) = tMoorePenrose (tComplexOfReal X) := by
  refine tFft_injective (funext fun ξ ↦ ?_)
  rw [← tFftReal_def, tFftReal_tMoorePenroseReal, tFft_tMoorePenrose, tFftReal_def]

/-- `Matrix.tMoorePenroseReal X` satisfies all four real tensor Penrose equations for `X`. -/
theorem isTMoorePenroseReal_tMoorePenroseReal (X : Fin p → Matrix m n ℝ) :
    IsTMoorePenroseReal X (tMoorePenroseReal X) :=
  isTMoorePenroseReal_iff_tFftReal.mpr fun ξ ↦ by
    rw [tFftReal_tMoorePenroseReal]
    exact isMoorePenroseInverse_pinv (tFftReal X ξ)

/-- Characterization of `tMoorePenroseReal X = Y` via the four real tensor Penrose equations. -/
theorem tMoorePenroseReal_eq_iff {X : Fin p → Matrix m n ℝ} {Y : Fin p → Matrix n m ℝ} :
    tMoorePenroseReal X = Y ↔ IsTMoorePenroseReal X Y :=
  ⟨fun h ↦ h ▸ isTMoorePenroseReal_tMoorePenroseReal X,
    fun h ↦ (isTMoorePenroseReal_tMoorePenroseReal X).eq h⟩

/-- The real tensor Moore–Penrose pseudoinverse of `0` is `0`. -/
@[simp, grind =]
theorem tMoorePenroseReal_zero :
    tMoorePenroseReal (0 : Fin p → Matrix m n ℝ) = 0 :=
  tMoorePenroseReal_eq_iff.mpr (isTMoorePenroseReal_iff_tFftReal.mpr fun ξ ↦ by
    simp [isMoorePenroseInverse_zero])

/-- The real tensor Moore–Penrose pseudoinverse of `tIdentity m p ℝ` is `tIdentity m p ℝ`. -/
@[simp, grind =]
theorem tMoorePenroseReal_tIdentity [DecidableEq m] :
    tMoorePenroseReal (tIdentity m p ℝ) = tIdentity m p ℝ :=
  tMoorePenroseReal_eq_iff.mpr (isTMoorePenroseReal_iff_tFftReal.mpr fun ξ ↦ by
    simp [isMoorePenroseInverse_one])

/-- Involution law `tMoorePenroseReal (tMoorePenroseReal X) = X`. -/
@[simp, grind =]
theorem tMoorePenroseReal_tMoorePenroseReal (X : Fin p → Matrix m n ℝ) :
    tMoorePenroseReal (tMoorePenroseReal X) = X :=
  tMoorePenroseReal_eq_iff.mpr (isTMoorePenroseReal_tMoorePenroseReal X).symm

/-- Mode-3 tensor transposition commutes with `Matrix.tMoorePenroseReal`:
`tMoorePenroseReal (tTranspose X) = tTranspose (tMoorePenroseReal X)`. -/
@[simp, grind =]
theorem tMoorePenroseReal_tTranspose (X : Fin p → Matrix m n ℝ) :
    tMoorePenroseReal (tTranspose X) = tTranspose (tMoorePenroseReal X) := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMoorePenroseReal, tFftReal_tTranspose, tFftReal_tTranspose,
    tFftReal_tMoorePenroseReal, pinv_conjTranspose]

end ConstructivePinv

/-! ### 3. T-invertibility (`IsTInvertible`, `tInv`, `tInvReal`) and full-rank normal formulas -/

section TInvertibility

/-- Over a semiring `R`, a square third-order tensor `A : Fin p → Matrix n n R` is *t-invertible*
(`IsTInvertible`) if it admits a two-sided multiplicative inverse under `Matrix.tMul`:
`∃ B, tMul A B = tIdentity n p R ∧ tMul B A = tIdentity n p R`. -/
def IsTInvertible {n R : Type*} {p : ℕ} [NeZero p] [Semiring R] [Fintype n] [DecidableEq n]
    (A : Fin p → Matrix n n R) : Prop :=
  ∃ B : Fin p → Matrix n n R, tMul A B = tIdentity n p R ∧ tMul B A = tIdentity n p R

/-- Definitional characterization of `Matrix.IsTInvertible`. -/
theorem isTInvertible_def {n R : Type*} {p : ℕ} [NeZero p] [Semiring R] [Fintype n] [DecidableEq n]
    (A : Fin p → Matrix n n R) :
    IsTInvertible A ↔
      ∃ B : Fin p → Matrix n n R, tMul A B = tIdentity n p R ∧ tMul B A = tIdentity n p R :=
  Iff.rfl

/-- Characterization of `Matrix.IsTInvertible A`. -/
@[grind =]
theorem isTInvertible_iff {n R : Type*} {p : ℕ} [NeZero p] [Semiring R] [Fintype n] [DecidableEq n]
    {A : Fin p → Matrix n n R} :
    IsTInvertible A ↔
      ∃ B : Fin p → Matrix n n R, tMul A B = tIdentity n p R ∧ tMul B A = tIdentity n p R :=
  Iff.rfl

/-- Uniqueness of the two-sided T-inverse of a t-invertible tensor. -/
theorem IsTInvertible.existsUnique {n R : Type*} {p : ℕ} [NeZero p] [Semiring R] [Fintype n]
    [DecidableEq n] {A : Fin p → Matrix n n R} (hA : IsTInvertible A) :
    ∃! B : Fin p → Matrix n n R, tMul A B = tIdentity n p R ∧ tMul B A = tIdentity n p R := by
  obtain ⟨B, hAB, hBA⟩ := hA
  refine ⟨B, ⟨hAB, hBA⟩, ?_⟩
  rintro B' ⟨hAB', _⟩
  calc B'
      = tMul (tIdentity n p R) B' := (tIdentity_tMul B').symm
    _ = tMul (tMul B A) B' := by rw [hBA]
    _ = tMul B (tMul A B') := tMul_assoc B A B'
    _ = tMul B (tIdentity n p R) := by rw [hAB']
    _ = B := tMul_tIdentity B

section ComplexTInv

variable {n : Type*} {p : ℕ} [NeZero p] [Fintype n] [DecidableEq n]

/-- Constructive complex T-inverse `tInv A` of `A : Fin p → Matrix n n ℂ`, defined by applying
the matrix inverse `⁻¹` slicewise in the discrete Fourier domain. -/
noncomputable def tInv (A : Fin p → Matrix n n ℂ) : Fin p → Matrix n n ℂ :=
  tIfft fun ξ ↦ (tFft A ξ)⁻¹

/-- Definitional formula for `Matrix.tInv`. -/
theorem tInv_def (A : Fin p → Matrix n n ℂ) :
    tInv A = tIfft fun ξ ↦ (tFft A ξ)⁻¹ := rfl

/-- Each Fourier slice of `tInv A` is `(tFft A ξ)⁻¹`. -/
@[simp, grind =]
theorem tFft_tInv (A : Fin p → Matrix n n ℂ) (ξ : Fin p) :
    tFft (tInv A) ξ = (tFft A ξ)⁻¹ := by
  rw [tInv_def, tFft_tIfft]

/-- A complex square tensor `A : Fin p → Matrix n n ℂ` is t-invertible if and only if every
Fourier slice `tFft A ξ` is nonsingular (`IsUnit`). -/
theorem isTInvertible_iff_tFft_isUnit {A : Fin p → Matrix n n ℂ} :
    IsTInvertible A ↔ ∀ ξ : Fin p, IsUnit (tFft A ξ) := by
  refine ⟨?_, fun h ↦ ⟨tInv A, ?_, ?_⟩⟩
  · rintro ⟨B, hAB, hBA⟩ ξ
    have h1 : tFft A ξ * tFft B ξ = 1 := by
      simpa only [tFft_tMul, tFft_tIdentity] using congrFun (congrArg tFft hAB) ξ
    have h2 : tFft B ξ * tFft A ξ = 1 := by
      simpa only [tFft_tMul, tFft_tIdentity] using congrFun (congrArg tFft hBA) ξ
    exact ⟨⟨tFft A ξ, tFft B ξ, h1, h2⟩, rfl⟩
  · refine tFft_injective (funext fun ξ ↦ ?_)
    have hdet : IsUnit (tFft A ξ).det := (isUnit_iff_isUnit_det _).mp (h ξ)
    rw [tFft_tMul, tFft_tInv, tFft_tIdentity, Matrix.mul_nonsing_inv _ hdet]
  · refine tFft_injective (funext fun ξ ↦ ?_)
    have hdet : IsUnit (tFft A ξ).det := (isUnit_iff_isUnit_det _).mp (h ξ)
    rw [tFft_tMul, tFft_tInv, tFft_tIdentity, Matrix.nonsing_inv_mul _ hdet]

/-- Right inverse property `tMul A (tInv A) = tIdentity n p ℂ` for t-invertible complex tensors. -/
theorem tMul_tInv_self {A : Fin p → Matrix n n ℂ} (hA : IsTInvertible A) :
    tMul A (tInv A) = tIdentity n p ℂ := by
  refine tFft_injective (funext fun ξ ↦ ?_)
  have hdet : IsUnit (tFft A ξ).det :=
    (isUnit_iff_isUnit_det _).mp (isTInvertible_iff_tFft_isUnit.mp hA ξ)
  rw [tFft_tMul, tFft_tInv, tFft_tIdentity, Matrix.mul_nonsing_inv _ hdet]

/-- Left inverse property `tMul (tInv A) A = tIdentity n p ℂ` for t-invertible complex tensors. -/
theorem tInv_tMul_self {A : Fin p → Matrix n n ℂ} (hA : IsTInvertible A) :
    tMul (tInv A) A = tIdentity n p ℂ := by
  refine tFft_injective (funext fun ξ ↦ ?_)
  have hdet : IsUnit (tFft A ξ).det :=
    (isUnit_iff_isUnit_det _).mp (isTInvertible_iff_tFft_isUnit.mp hA ξ)
  rw [tFft_tMul, tFft_tInv, tFft_tIdentity, Matrix.nonsing_inv_mul _ hdet]

/-- For a t-invertible complex tensor `A`, `tMoorePenrose A` coincides with `tInv A`. -/
theorem tMoorePenrose_eq_tInv {A : Fin p → Matrix n n ℂ} (hA : IsTInvertible A) :
    tMoorePenrose A = tInv A := by
  refine tFft_injective (funext fun ξ ↦ ?_)
  rw [tFft_tMoorePenrose, tFft_tInv,
    Matrix.IsUnit.pinv_eq_inv (isTInvertible_iff_tFft_isUnit.mp hA ξ)]

end ComplexTInv

section RealTInv

variable {n : Type*} {p : ℕ} [NeZero p] [Fintype n] [DecidableEq n]

private lemma inv_map_star (M : Matrix n n ℂ) :
    (M.map star)⁻¹ = M⁻¹.map star := by
  ext i j
  change (M.map (starRingEnd ℂ))⁻¹ i j = starRingEnd ℂ (M⁻¹ i j)
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, ← RingHom.mapMatrix_apply (starRingEnd ℂ), ← RingHom.map_det,
    ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply]
  simp

/-- For every real square tensor `A : Fin p → Matrix n n ℝ`, the slicewise inverse frequency
family `fun ξ ↦ (tFftReal A ξ)⁻¹` is conjugate symmetric. -/
theorem isConjSymmFreq_inv_tFftReal (A : Fin p → Matrix n n ℝ) :
    IsConjSymmFreq fun ξ ↦ (tFftReal A ξ)⁻¹ := by
  intro ξ
  dsimp only
  rw [isConjSymmFreq_tFftReal A ξ, inv_map_star]

/-- Constructive real T-inverse `tInvReal A` of `A : Fin p → Matrix n n ℝ`, defined by applying
the matrix inverse `⁻¹` slicewise in the Fourier domain and inverting via `Matrix.tIfftReal`. -/
noncomputable def tInvReal (A : Fin p → Matrix n n ℝ) : Fin p → Matrix n n ℝ :=
  tIfftReal fun ξ ↦ (tFftReal A ξ)⁻¹

/-- Definitional formula for `Matrix.tInvReal`. -/
theorem tInvReal_def (A : Fin p → Matrix n n ℝ) :
    tInvReal A = tIfftReal fun ξ ↦ (tFftReal A ξ)⁻¹ := rfl

/-- Each Fourier slice of `tInvReal A` is `(tFftReal A ξ)⁻¹`. -/
@[simp, grind =]
theorem tFftReal_tInvReal (A : Fin p → Matrix n n ℝ) (ξ : Fin p) :
    tFftReal (tInvReal A) ξ = (tFftReal A ξ)⁻¹ :=
  congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_inv_tFftReal A)) ξ

/-- A real square tensor `A : Fin p → Matrix n n ℝ` is t-invertible if and only if every Fourier
slice `tFftReal A ξ` is nonsingular (`IsUnit`). -/
theorem isTInvertible_iff_tFftReal_isUnit {A : Fin p → Matrix n n ℝ} :
    IsTInvertible A ↔ ∀ ξ : Fin p, IsUnit (tFftReal A ξ) := by
  refine ⟨?_, fun h ↦ ⟨tInvReal A, ?_, ?_⟩⟩
  · rintro ⟨B, hAB, hBA⟩ ξ
    have h1 : tFftReal A ξ * tFftReal B ξ = 1 := by
      simpa only [tFftReal_tMul, tFftReal_tIdentity] using congrFun (congrArg tFftReal hAB) ξ
    have h2 : tFftReal B ξ * tFftReal A ξ = 1 := by
      simpa only [tFftReal_tMul, tFftReal_tIdentity] using congrFun (congrArg tFftReal hBA) ξ
    exact ⟨⟨tFftReal A ξ, tFftReal B ξ, h1, h2⟩, rfl⟩
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    have hdet : IsUnit (tFftReal A ξ).det := (isUnit_iff_isUnit_det _).mp (h ξ)
    rw [tFftReal_tMul, tFftReal_tInvReal, tFftReal_tIdentity, Matrix.mul_nonsing_inv _ hdet]
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    have hdet : IsUnit (tFftReal A ξ).det := (isUnit_iff_isUnit_det _).mp (h ξ)
    rw [tFftReal_tMul, tFftReal_tInvReal, tFftReal_tIdentity, Matrix.nonsing_inv_mul _ hdet]

/-- Right inverse property `tMul A (tInvReal A) = tIdentity n p ℝ` for t-invertible real tensors.
-/
theorem tMul_tInvReal_self {A : Fin p → Matrix n n ℝ} (hA : IsTInvertible A) :
    tMul A (tInvReal A) = tIdentity n p ℝ := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  have hdet : IsUnit (tFftReal A ξ).det :=
    (isUnit_iff_isUnit_det _).mp (isTInvertible_iff_tFftReal_isUnit.mp hA ξ)
  rw [tFftReal_tMul, tFftReal_tInvReal, tFftReal_tIdentity, Matrix.mul_nonsing_inv _ hdet]

/-- Left inverse property `tMul (tInvReal A) A = tIdentity n p ℝ` for t-invertible real tensors.
-/
theorem tInvReal_tMul_self {A : Fin p → Matrix n n ℝ} (hA : IsTInvertible A) :
    tMul (tInvReal A) A = tIdentity n p ℝ := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  have hdet : IsUnit (tFftReal A ξ).det :=
    (isUnit_iff_isUnit_det _).mp (isTInvertible_iff_tFftReal_isUnit.mp hA ξ)
  rw [tFftReal_tMul, tFftReal_tInvReal, tFftReal_tIdentity, Matrix.nonsing_inv_mul _ hdet]

/-- Mode-3 tensor transposition commutes with `Matrix.tInvReal`:
`tInvReal (tTranspose A) = tTranspose (tInvReal A)`. -/
@[simp, grind =]
theorem tInvReal_tTranspose (A : Fin p → Matrix n n ℝ) :
    tInvReal (tTranspose A) = tTranspose (tInvReal A) := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tInvReal, tFftReal_tTranspose, tFftReal_tTranspose, tFftReal_tInvReal,
    Matrix.conjTranspose_nonsing_inv]

/-- Reverse-order inverse law `tInvReal (tMul A B) = tMul (tInvReal B) (tInvReal A)` for
t-invertible real tensors `A` and `B`. -/
theorem tInvReal_tMul {A B : Fin p → Matrix n n ℝ} (hA : IsTInvertible A)
    (hB : IsTInvertible B) :
    tInvReal (tMul A B) = tMul (tInvReal B) (tInvReal A) := by
  have hright : tMul (tMul A B) (tMul (tInvReal B) (tInvReal A)) = tIdentity n p ℝ := by
    rw [tMul_assoc, ← tMul_assoc B, tMul_tInvReal_self hB, tIdentity_tMul, tMul_tInvReal_self hA]
  have hleft : tMul (tMul (tInvReal B) (tInvReal A)) (tMul A B) = tIdentity n p ℝ := by
    rw [tMul_assoc, ← tMul_assoc (tInvReal A), tInvReal_tMul_self hA, tIdentity_tMul,
      tInvReal_tMul_self hB]
  have hAB : IsTInvertible (tMul A B) := ⟨tMul (tInvReal B) (tInvReal A), hright, hleft⟩
  calc tInvReal (tMul A B)
      = tMul (tInvReal (tMul A B)) (tIdentity n p ℝ) := (tMul_tIdentity _).symm
    _ = tMul (tInvReal (tMul A B)) (tMul (tMul A B) (tMul (tInvReal B) (tInvReal A))) := by
          rw [hright]
    _ = tMul (tMul (tInvReal (tMul A B)) (tMul A B)) (tMul (tInvReal B) (tInvReal A)) :=
          (tMul_assoc _ _ _).symm
    _ = tMul (tInvReal B) (tInvReal A) := by rw [tInvReal_tMul_self hAB, tIdentity_tMul]

/-- For a t-invertible real tensor `A`, `tMoorePenroseReal A` coincides with `tInvReal A`. -/
theorem tMoorePenroseReal_eq_tInvReal {A : Fin p → Matrix n n ℝ} (hA : IsTInvertible A) :
    tMoorePenroseReal A = tInvReal A := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMoorePenroseReal, tFftReal_tInvReal,
    Matrix.IsUnit.pinv_eq_inv (isTInvertible_iff_tFftReal_isUnit.mp hA ξ)]

end RealTInv

section FullRankNormal

variable {m n : Type*} {p : ℕ} [NeZero p]

/-- **Full-column-rank Gram invertibility**: if `(tFftReal X ξ).mulVec` is injective at every
frequency `ξ : Fin p`, then `tMul (tTranspose X) X` is t-invertible. -/
theorem isTInvertible_tTranspose_tMul_self_of_mulVec_injective [Fintype m] [Fintype n]
    [DecidableEq n] {X : Fin p → Matrix m n ℝ}
    (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).mulVec) :
    IsTInvertible (tMul (tTranspose X) X) :=
  isTInvertible_iff_tFftReal_isUnit.mpr fun ξ ↦ by
    rw [tFftReal_tMul, tFftReal_tTranspose]
    exact (isUnit_conjTranspose_mul_self_iff_mulVec_injective (tFftReal X ξ)).mpr (hX ξ)

/-- **Full-column-rank normal-equation formula**: if `(tFftReal X ξ).mulVec` is injective at
every frequency `ξ : Fin p`, then
`tMoorePenroseReal X = tMul (tInvReal (tMul (tTranspose X) X)) (tTranspose X)`. -/
theorem tMoorePenroseReal_eq_of_mulVec_injective [Fintype m] [Fintype n] [DecidableEq n]
    {X : Fin p → Matrix m n ℝ} (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).mulVec) :
    tMoorePenroseReal X = tMul (tInvReal (tMul (tTranspose X) X)) (tTranspose X) := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMoorePenroseReal, tFftReal_tMul, tFftReal_tInvReal, tFftReal_tMul,
    tFftReal_tTranspose]
  exact pinv_eq_of_mulVec_injective (hX ξ)

/-- **Full-column-rank left inverse identity**: if `(tFftReal X ξ).mulVec` is injective at every
frequency `ξ : Fin p`, then `tMul (tMoorePenroseReal X) X = tIdentity n p ℝ`. -/
theorem tMoorePenroseReal_tMul_self_of_mulVec_injective [Fintype m] [Fintype n] [DecidableEq n]
    {X : Fin p → Matrix m n ℝ} (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).mulVec) :
    tMul (tMoorePenroseReal X) X = tIdentity n p ℝ := by
  rw [tMoorePenroseReal_eq_of_mulVec_injective hX, tMul_assoc,
    tInvReal_tMul_self (isTInvertible_tTranspose_tMul_self_of_mulVec_injective hX)]

/-- **Full-row-rank Gram invertibility**: if `(tFftReal X ξ).vecMul` is injective at every
frequency `ξ : Fin p`, then `tMul X (tTranspose X)` is t-invertible. -/
theorem isTInvertible_self_tMul_tTranspose_of_vecMul_injective [Fintype m] [DecidableEq m]
    [Fintype n] {X : Fin p → Matrix m n ℝ}
    (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).vecMul) :
    IsTInvertible (tMul X (tTranspose X)) :=
  isTInvertible_iff_tFftReal_isUnit.mpr fun ξ ↦ by
    rw [tFftReal_tMul, tFftReal_tTranspose]
    exact (isUnit_self_mul_conjTranspose_iff_vecMul_injective (tFftReal X ξ)).mpr (hX ξ)

/-- **Full-row-rank normal-equation formula**: if `(tFftReal X ξ).vecMul` is injective at every
frequency `ξ : Fin p`, then
`tMoorePenroseReal X = tMul (tTranspose X) (tInvReal (tMul X (tTranspose X)))`. -/
theorem tMoorePenroseReal_eq_of_vecMul_injective [Fintype m] [DecidableEq m] [Fintype n]
    {X : Fin p → Matrix m n ℝ} (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).vecMul) :
    tMoorePenroseReal X = tMul (tTranspose X) (tInvReal (tMul X (tTranspose X))) := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMoorePenroseReal, tFftReal_tMul, tFftReal_tInvReal, tFftReal_tMul,
    tFftReal_tTranspose]
  exact pinv_eq_of_vecMul_injective (hX ξ)

/-- **Full-row-rank right inverse identity**: if `(tFftReal X ξ).vecMul` is injective at every
frequency `ξ : Fin p`, then `tMul X (tMoorePenroseReal X) = tIdentity m p ℝ`. -/
theorem tMul_tMoorePenroseReal_self_of_vecMul_injective [Fintype m] [DecidableEq m] [Fintype n]
    {X : Fin p → Matrix m n ℝ} (hX : ∀ ξ : Fin p, Function.Injective (tFftReal X ξ).vecMul) :
    tMul X (tMoorePenroseReal X) = tIdentity m p ℝ := by
  rw [tMoorePenroseReal_eq_of_vecMul_injective hX, ← tMul_assoc,
    tMul_tInvReal_self (isTInvertible_self_tMul_tTranspose_of_vecMul_injective hX)]

end FullRankNormal

end TInvertibility

/-! ### 4. Tensor Frobenius least squares, two-sided optimality, and exact CUR recovery -/

section LeastSquaresAndCUR

private lemma tFrobNormSq_add_of_tFrobInner_eq_zero {m n : Type*} {p : ℕ} [Fintype m] [Fintype n]
    {U V : Fin p → Matrix m n ℝ} (hUV : tFrobInner U V = 0) :
    tFrobNormSq (U + V) = tFrobNormSq U + tFrobNormSq V := by
  rw [tFrobNormSq_def, tFrobNormSq_def, tFrobNormSq_def, tFrobInner_add_left,
    tFrobInner_add_right, tFrobInner_add_right, tFrobInner_comm V U, hUV]
  ring

private lemma tFrobNormSq_sub_of_tFrobInner_eq_zero {m n : Type*} {p : ℕ} [Fintype m] [Fintype n]
    {U V : Fin p → Matrix m n ℝ} (hUV : tFrobInner U V = 0) :
    tFrobNormSq (U - V) = tFrobNormSq U + tFrobNormSq V := by
  have hneg : tFrobInner U (-V) = 0 := by
    have hsub := tFrobInner_sub_right U 0 V
    rw [zero_sub, tFrobInner_zero_right, hUV, sub_self] at hsub
    exact hsub
  have hnorm_neg : tFrobNormSq (-V) = tFrobNormSq V := by
    rw [tFrobNormSq_def, tFrobNormSq_def]
    have h1 := tFrobInner_sub_left 0 V (-V)
    rw [zero_sub, tFrobInner_zero_left, zero_sub] at h1
    have h2 := tFrobInner_sub_right V 0 V
    rw [zero_sub, tFrobInner_zero_right, zero_sub] at h2
    linarith
  rw [sub_eq_add_neg, tFrobNormSq_add_of_tFrobInner_eq_zero hneg, hnorm_neg]

/-- A real tensor `M : Fin p → Matrix n q ℝ` is a *tensor Frobenius least-squares minimizer*
(`IsTLeastSquares`) for `(X, B)` if `tFrobNormSq (tMul X M - B) ≤ tFrobNormSq (tMul X N - B)`
for every `N : Fin p → Matrix n q ℝ`. -/
def IsTLeastSquares {m n q : Type*} {p : ℕ} [Fintype m] [Fintype n] [Fintype q]
    (X : Fin p → Matrix m n ℝ) (B : Fin p → Matrix m q ℝ) (M : Fin p → Matrix n q ℝ) : Prop :=
  ∀ N : Fin p → Matrix n q ℝ, tFrobNormSq (tMul X M - B) ≤ tFrobNormSq (tMul X N - B)

/-- Definitional characterization of `Matrix.IsTLeastSquares`. -/
theorem isTLeastSquares_def {m n q : Type*} {p : ℕ} [Fintype m] [Fintype n] [Fintype q]
    (X : Fin p → Matrix m n ℝ) (B : Fin p → Matrix m q ℝ) (M : Fin p → Matrix n q ℝ) :
    IsTLeastSquares X B M ↔
      ∀ N : Fin p → Matrix n q ℝ, tFrobNormSq (tMul X M - B) ≤ tFrobNormSq (tMul X N - B) :=
  Iff.rfl

/-- Characterization of `Matrix.IsTLeastSquares X B M`. -/
@[grind =]
theorem isTLeastSquares_iff {m n q : Type*} {p : ℕ} [Fintype m] [Fintype n] [Fintype q]
    {X : Fin p → Matrix m n ℝ} {B : Fin p → Matrix m q ℝ} {M : Fin p → Matrix n q ℝ} :
    IsTLeastSquares X B M ↔
      ∀ N : Fin p → Matrix n q ℝ, tFrobNormSq (tMul X M - B) ≤ tFrobNormSq (tMul X N - B) :=
  Iff.rfl

section TensorLeastSquaresPinv

variable {m n q : Type*} {p : ℕ} [NeZero p] [Fintype m] [Fintype n] [Fintype q]

omit [Fintype q] in
private lemma tTranspose_tMul_tMoorePenroseReal_eq (X : Fin p → Matrix m n ℝ) :
    tTranspose (tMul X (tMoorePenroseReal X)) = tMul X (tMoorePenroseReal X) :=
  (isTMoorePenroseReal_tMoorePenroseReal X).2.2.1

omit [Fintype q] in
private lemma tTranspose_tMoorePenroseReal_tMul_eq (X : Fin p → Matrix m n ℝ) :
    tTranspose (tMul (tMoorePenroseReal X) X) = tMul (tMoorePenroseReal X) X :=
  (isTMoorePenroseReal_tMoorePenroseReal X).2.2.2

omit [Fintype q] in
private lemma tMul_tMoorePenroseReal_tMul_eq (X : Fin p → Matrix m n ℝ) :
    tMul (tMul X (tMoorePenroseReal X)) X = X :=
  (isTMoorePenroseReal_tMoorePenroseReal X).1

omit [Fintype q] in
private lemma tMoorePenroseReal_tMul_tMoorePenroseReal_eq (X : Fin p → Matrix m n ℝ) :
    tMul (tMul (tMoorePenroseReal X) X) (tMoorePenroseReal X) = tMoorePenroseReal X :=
  (isTMoorePenroseReal_tMoorePenroseReal X).2.1

omit [Fintype q] in
private lemma tTranspose_tMul_sub_tMul_tMoorePenroseReal (X : Fin p → Matrix m n ℝ)
    (B : Fin p → Matrix m q ℝ) :
    tMul (tTranspose X) (B - tMul X (tMul (tMoorePenroseReal X) B)) = 0 := by
  have h1 : tMul (tTranspose X) (tMul X (tMul (tMoorePenroseReal X) B)) =
      tMul (tTranspose X) B := by
    calc tMul (tTranspose X) (tMul X (tMul (tMoorePenroseReal X) B))
        = tMul (tTranspose X) (tMul (tMul X (tMoorePenroseReal X)) B) := by rw [tMul_assoc]
      _ = tMul (tMul (tTranspose X) (tMul X (tMoorePenroseReal X))) B := by rw [← tMul_assoc]
      _ = tMul (tMul (tTranspose X) (tTranspose (tMul X (tMoorePenroseReal X)))) B := by
            rw [tTranspose_tMul_tMoorePenroseReal_eq]
      _ = tMul (tTranspose (tMul (tMul X (tMoorePenroseReal X)) X)) B := by
            rw [← tTranspose_tMul]
      _ = tMul (tTranspose X) B := by rw [tMul_tMoorePenroseReal_tMul_eq]
  rw [tMul_sub, h1, sub_self]

/-- **Pythagorean residual split for tensor Frobenius least squares**: for every `X`, `B`, and `N`,
`tFrobNormSq (tMul X N - B) = tFrobNormSq (tMul X N - tMul X (tMul (tMoorePenroseReal X) B)) +`
`tFrobNormSq (tMul (tIdentity m p ℝ - tMul X (tMoorePenroseReal X)) B)`. -/
theorem tFrobNormSq_tMul_sub_eq_tMoorePenroseReal [DecidableEq m]
    (X : Fin p → Matrix m n ℝ) (B : Fin p → Matrix m q ℝ) (N : Fin p → Matrix n q ℝ) :
    tFrobNormSq (tMul X N - B) =
      tFrobNormSq (tMul X N - tMul X (tMul (tMoorePenroseReal X) B)) +
        tFrobNormSq (tMul (tIdentity m p ℝ - tMul X (tMoorePenroseReal X)) B) := by
  let M₀ := tMul (tMoorePenroseReal X) B
  let D := N - M₀
  have hproj : tMul (tIdentity m p ℝ - tMul X (tMoorePenroseReal X)) B = B - tMul X M₀ := by
    rw [sub_tMul, tIdentity_tMul, tMul_assoc]
  have hsplit : tMul X N - B =
      tMul X D - tMul (tIdentity m p ℝ - tMul X (tMoorePenroseReal X)) B := by
    dsimp only [D]
    rw [hproj, tMul_sub]
    abel
  have horth :
      tFrobInner (tMul X D) (tMul (tIdentity m p ℝ - tMul X (tMoorePenroseReal X)) B) = 0 := by
    rw [tFrobInner_tMul_left, hproj, tTranspose_tMul_sub_tMul_tMoorePenroseReal,
      tFrobInner_zero_right]
  rw [hsplit, tFrobNormSq_sub_of_tFrobInner_eq_zero horth]
  dsimp only [D, M₀]
  rw [tMul_sub]

/-- `M` is a tensor Frobenius least-squares minimizer for `(X, B)` if and only if
`tMul X M = tMul X (tMul (tMoorePenroseReal X) B)`. -/
theorem isTLeastSquares_iff_tMul_eq {X : Fin p → Matrix m n ℝ} {B : Fin p → Matrix m q ℝ}
    {M : Fin p → Matrix n q ℝ} :
    IsTLeastSquares X B M ↔ tMul X M = tMul X (tMul (tMoorePenroseReal X) B) := by
  classical
  refine ⟨fun h ↦ ?_, fun h N ↦ ?_⟩
  · have hle := h (tMul (tMoorePenroseReal X) B)
    rw [tFrobNormSq_tMul_sub_eq_tMoorePenroseReal X B M,
      tFrobNormSq_tMul_sub_eq_tMoorePenroseReal X B (tMul (tMoorePenroseReal X) B),
      sub_self, tFrobNormSq_zero, zero_add] at hle
    have hzero : tFrobNormSq (tMul X M - tMul X (tMul (tMoorePenroseReal X) B)) = 0 :=
      le_antisymm (by linarith) (tFrobNormSq_nonneg _)
    exact sub_eq_zero.mp (tFrobNormSq_eq_zero_iff.mp hzero)
  · rw [tFrobNormSq_tMul_sub_eq_tMoorePenroseReal X B M,
      tFrobNormSq_tMul_sub_eq_tMoorePenroseReal X B N, h, sub_self, tFrobNormSq_zero, zero_add]
    exact le_add_of_nonneg_left (tFrobNormSq_nonneg _)

/-- **Tensor normal-equations characterization**: `M` is a tensor Frobenius least-squares
minimizer for `(X, B)` if and only if `tMul (tTranspose X) (tMul X M - B) = 0`. -/
theorem isTLeastSquares_iff_normal_eq {X : Fin p → Matrix m n ℝ} {B : Fin p → Matrix m q ℝ}
    {M : Fin p → Matrix n q ℝ} :
    IsTLeastSquares X B M ↔ tMul (tTranspose X) (tMul X M - B) = 0 := by
  rw [isTLeastSquares_iff_tMul_eq]
  let M₀ := tMul (tMoorePenroseReal X) B
  have hnorm0 : tMul (tTranspose X) (tMul X M₀ - B) = 0 := by
    have h := tTranspose_tMul_sub_tMul_tMoorePenroseReal X B
    have hneg : tMul (tTranspose X) (tMul X M₀ - B) =
        -(tMul (tTranspose X) (B - tMul X M₀)) := by
      rw [← neg_sub B (tMul X M₀)]
      have hsub := tMul_sub (tTranspose X) 0 (B - tMul X M₀)
      simpa using hsub
    rw [hneg, h, neg_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · dsimp only [M₀] at hnorm0
    rwa [h]
  · let D := M - M₀
    have hXD_norm : tMul (tTranspose X) (tMul X D) = 0 := by
      have hsub : tMul X D = (tMul X M - B) - (tMul X M₀ - B) := by
        dsimp only [D]
        rw [tMul_sub]
        abel
      rw [hsub, tMul_sub, h, hnorm0, sub_self]
    have hsq : tFrobNormSq (tMul X D) = 0 := by
      rw [tFrobNormSq_def, tFrobInner_tMul_left, hXD_norm, tFrobInner_zero_right]
    have hXD : tMul X D = 0 := tFrobNormSq_eq_zero_iff.mp hsq
    dsimp only [D, M₀] at hXD
    rw [tMul_sub] at hXD
    exact sub_eq_zero.mp hXD

/-- **Three-way equivalence (`List.TFAE`) for tensor Frobenius least squares**:
`IsTLeastSquares X B M`, tensor normal equations `tMul (tTranspose X) (tMul X M - B) = 0`, and
range projection `tMul X M = tMul X (tMul (tMoorePenroseReal X) B)`. -/
theorem isTLeastSquares_tfae (X : Fin p → Matrix m n ℝ) (B : Fin p → Matrix m q ℝ)
    (M : Fin p → Matrix n q ℝ) :
    List.TFAE [IsTLeastSquares X B M,
      tMul (tTranspose X) (tMul X M - B) = 0,
      tMul X M = tMul X (tMul (tMoorePenroseReal X) B)] := by
  tfae_have 1 ↔ 2 := isTLeastSquares_iff_normal_eq
  tfae_have 1 ↔ 3 := isTLeastSquares_iff_tMul_eq
  tfae_finish

/-- `tMul (tMoorePenroseReal X) B` is a tensor Frobenius least-squares minimizer for `(X, B)`. -/
theorem isTLeastSquares_tMoorePenroseReal_tMul (X : Fin p → Matrix m n ℝ)
    (B : Fin p → Matrix m q ℝ) :
    IsTLeastSquares X B (tMul (tMoorePenroseReal X) B) :=
  isTLeastSquares_iff_tMul_eq.mpr rfl

/-- **Pythagorean minimum-norm decomposition**: for every tensor Frobenius least-squares
minimizer `M` of `(X, B)`,
`tFrobNormSq M = tFrobNormSq (tMul (tMoorePenroseReal X) B) +`
`tFrobNormSq (M - tMul (tMoorePenroseReal X) B)`. -/
theorem tFrobNormSq_eq_tMoorePenroseReal_add {X : Fin p → Matrix m n ℝ}
    {B : Fin p → Matrix m q ℝ} {M : Fin p → Matrix n q ℝ} (hM : IsTLeastSquares X B M) :
    tFrobNormSq M =
      tFrobNormSq (tMul (tMoorePenroseReal X) B) +
        tFrobNormSq (M - tMul (tMoorePenroseReal X) B) := by
  let M₀ := tMul (tMoorePenroseReal X) B
  let D := M - M₀
  have hXD : tMul X D = 0 := by
    dsimp only [D, M₀]
    rw [tMul_sub, isTLeastSquares_iff_tMul_eq.mp hM, sub_self]
  have hpinv : tMoorePenroseReal X =
      tMul (tTranspose X) (tMul (tTranspose (tMoorePenroseReal X)) (tMoorePenroseReal X)) := by
    calc tMoorePenroseReal X
        = tMul (tMul (tMoorePenroseReal X) X) (tMoorePenroseReal X) :=
            (tMoorePenroseReal_tMul_tMoorePenroseReal_eq X).symm
      _ = tMul (tTranspose (tMul (tMoorePenroseReal X) X)) (tMoorePenroseReal X) := by
            rw [tTranspose_tMoorePenroseReal_tMul_eq]
      _ = tMul (tMul (tTranspose X) (tTranspose (tMoorePenroseReal X))) (tMoorePenroseReal X) := by
            rw [tTranspose_tMul]
      _ = tMul (tTranspose X) (tMul (tTranspose (tMoorePenroseReal X)) (tMoorePenroseReal X)) :=
            tMul_assoc _ _ _
  have horth : tFrobInner M₀ D = 0 := by
    dsimp only [M₀]
    conv_lhs => rw [hpinv, tMul_assoc]
    rw [tFrobInner_tMul_left, tTranspose_tTranspose, hXD, tFrobInner_zero_right]
  have hsplit : M = M₀ + D := by
    dsimp only [D]
    abel
  conv_lhs => rw [hsplit]
  exact tFrobNormSq_add_of_tFrobInner_eq_zero horth

/-- `tMul (tMoorePenroseReal X) B` has minimum Frobenius norm among all tensor least-squares
minimizers of `(X, B)`. -/
theorem tFrobNormSq_tMoorePenroseReal_tMul_le {X : Fin p → Matrix m n ℝ}
    {B : Fin p → Matrix m q ℝ} {M : Fin p → Matrix n q ℝ} (hM : IsTLeastSquares X B M) :
    tFrobNormSq (tMul (tMoorePenroseReal X) B) ≤ tFrobNormSq M := by
  rw [tFrobNormSq_eq_tMoorePenroseReal_add hM]
  exact le_add_of_nonneg_right (tFrobNormSq_nonneg _)

/-- Among tensor Frobenius least-squares minimizers of `(X, B)`, equality
`tFrobNormSq M = tFrobNormSq (tMul (tMoorePenroseReal X) B)` holds if and only if
`M = tMul (tMoorePenroseReal X) B`. -/
theorem tFrobNormSq_eq_tMoorePenroseReal_tMul_iff {X : Fin p → Matrix m n ℝ}
    {B : Fin p → Matrix m q ℝ} {M : Fin p → Matrix n q ℝ} (hM : IsTLeastSquares X B M) :
    tFrobNormSq M = tFrobNormSq (tMul (tMoorePenroseReal X) B) ↔
      M = tMul (tMoorePenroseReal X) B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg tFrobNormSq h⟩
  rw [tFrobNormSq_eq_tMoorePenroseReal_add hM] at heq
  have hzero : tFrobNormSq (M - tMul (tMoorePenroseReal X) B) = 0 :=
    le_antisymm (by linarith) (tFrobNormSq_nonneg _)
  exact sub_eq_zero.mp (tFrobNormSq_eq_zero_iff.mp hzero)

end TensorLeastSquaresPinv

section TwoSidedOptimality

variable {m r c n : Type*} {p : ℕ} [NeZero p] [Fintype m] [Fintype r] [Fintype c] [Fintype n]

private lemma tFrobInner_twoSided_orth
    (C : Fin p → Matrix m r ℝ) (A : Fin p → Matrix m n ℝ) (R : Fin p → Matrix c n ℝ)
    {D : Fin p → Matrix r c ℝ} (hCDR : tMul (tMul C D) R = 0) :
    tFrobInner (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)) D = 0 := by
  have hpinvC : tMoorePenroseReal C =
      tMul (tTranspose C) (tMul (tTranspose (tMoorePenroseReal C)) (tMoorePenroseReal C)) := by
    calc tMoorePenroseReal C
        = tMul (tMul (tMoorePenroseReal C) C) (tMoorePenroseReal C) :=
            ((isTMoorePenroseReal_tMoorePenroseReal C).2.1).symm
      _ = tMul (tTranspose (tMul (tMoorePenroseReal C) C)) (tMoorePenroseReal C) := by
            rw [(isTMoorePenroseReal_tMoorePenroseReal C).2.2.2]
      _ = tMul (tMul (tTranspose C) (tTranspose (tMoorePenroseReal C))) (tMoorePenroseReal C) := by
            rw [tTranspose_tMul]
      _ = tMul (tTranspose C) (tMul (tTranspose (tMoorePenroseReal C)) (tMoorePenroseReal C)) :=
            tMul_assoc _ _ _
  have hpinvR : tMoorePenroseReal R =
      tMul (tMul (tMoorePenroseReal R) (tTranspose (tMoorePenroseReal R))) (tTranspose R) := by
    calc tMoorePenroseReal R
        = tMul (tMoorePenroseReal R) (tMul R (tMoorePenroseReal R)) := by
            rw [← tMul_assoc, (isTMoorePenroseReal_tMoorePenroseReal R).2.1]
      _ = tMul (tMoorePenroseReal R) (tTranspose (tMul R (tMoorePenroseReal R))) := by
            rw [(isTMoorePenroseReal_tMoorePenroseReal R).2.2.1]
      _ = tMul (tMoorePenroseReal R) (tMul (tTranspose (tMoorePenroseReal R)) (tTranspose R)) := by
            rw [tTranspose_tMul]
      _ = tMul (tMul (tMoorePenroseReal R) (tTranspose (tMoorePenroseReal R))) (tTranspose R) :=
            (tMul_assoc _ _ _).symm
  conv_lhs => rw [hpinvC, hpinvR]
  have hassoc :
      tMul (tMul (tMul (tTranspose C)
            (tMul (tTranspose (tMoorePenroseReal C)) (tMoorePenroseReal C))) A)
          (tMul (tMul (tMoorePenroseReal R) (tTranspose (tMoorePenroseReal R)))
            (tTranspose R)) =
        tMul (tTranspose C)
          (tMul (tMul (tMul (tTranspose (tMoorePenroseReal C)) (tMoorePenroseReal C))
            (tMul A (tMul (tMoorePenroseReal R) (tTranspose (tMoorePenroseReal R)))))
            (tTranspose R)) := by
    simp only [tMul_assoc]
  rw [hassoc, tFrobInner_tMul_left, tFrobInner_tMul_right, tTranspose_tTranspose,
    tTranspose_tTranspose, hCDR, tFrobInner_zero_right]

/-- **Two-sided tensor Frobenius Pythagorean optimality**: for
`U_star := tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)` and every `U`,
`tFrobNormSq (A - tMul (tMul C U) R) =`
`tFrobNormSq (A - tMul (tMul C U_star) R) + tFrobNormSq (tMul (tMul C (U_star - U)) R)`. -/
theorem tFrobNormSq_sub_tMul_tMul_eq_tMoorePenroseReal
    (C : Fin p → Matrix m r ℝ) (A : Fin p → Matrix m n ℝ) (R : Fin p → Matrix c n ℝ)
    (U : Fin p → Matrix r c ℝ) :
    let U_star := tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)
    tFrobNormSq (A - tMul (tMul C U) R) =
      tFrobNormSq (A - tMul (tMul C U_star) R) +
        tFrobNormSq (tMul (tMul C (U_star - U)) R) := by
  intro U_star
  let D := U_star - U
  have hsplit : A - tMul (tMul C U) R =
      (A - tMul (tMul C U_star) R) + tMul (tMul C D) R := by
    dsimp only [D]
    rw [tMul_sub, sub_tMul]
    abel
  have hleft : tMul (tTranspose C) (tMul C (tMoorePenroseReal C)) = tTranspose C := by
    calc tMul (tTranspose C) (tMul C (tMoorePenroseReal C))
        = tMul (tTranspose C) (tTranspose (tMul C (tMoorePenroseReal C))) := by
            rw [(isTMoorePenroseReal_tMoorePenroseReal C).2.2.1]
      _ = tTranspose (tMul (tMul C (tMoorePenroseReal C)) C) := by rw [← tTranspose_tMul]
      _ = tTranspose C := by rw [(isTMoorePenroseReal_tMoorePenroseReal C).1]
  have hright : tMul (tMul (tMoorePenroseReal R) R) (tTranspose R) = tTranspose R := by
    calc tMul (tMul (tMoorePenroseReal R) R) (tTranspose R)
        = tMul (tTranspose (tMul (tMoorePenroseReal R) R)) (tTranspose R) := by
            rw [(isTMoorePenroseReal_tMoorePenroseReal R).2.2.2]
      _ = tTranspose (tMul R (tMul (tMoorePenroseReal R) R)) := by rw [← tTranspose_tMul]
      _ = tTranspose (tMul (tMul R (tMoorePenroseReal R)) R) := by rw [tMul_assoc]
      _ = tTranspose R := by rw [(isTMoorePenroseReal_tMoorePenroseReal R).1]
  have hnormal : tMul (tMul (tTranspose C) (A - tMul (tMul C U_star) R)) (tTranspose R) = 0 := by
    have hprod :
        tMul (tMul (tTranspose C) (tMul (tMul C U_star) R)) (tTranspose R) =
          tMul (tMul (tTranspose C) A) (tTranspose R) := by
      dsimp only [U_star]
      calc tMul (tMul (tTranspose C)
              (tMul (tMul C (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R))) R))
              (tTranspose R)
          = tMul (tMul (tMul (tTranspose C) (tMul C (tMoorePenroseReal C))) A)
              (tMul (tMul (tMoorePenroseReal R) R) (tTranspose R)) := by
                simp only [tMul_assoc]
        _ = tMul (tMul (tTranspose C) A) (tTranspose R) := by rw [hleft, hright]
    rw [tMul_sub, sub_tMul, hprod, sub_self]
  have horth : tFrobInner (A - tMul (tMul C U_star) R) (tMul (tMul C D) R) = 0 := by
    rw [tFrobInner_comm, tFrobInner_tMul_right, tFrobInner_tMul_left, ← tMul_assoc, hnormal,
      tFrobInner_zero_right]
  rw [hsplit, tFrobNormSq_add_of_tFrobInner_eq_zero horth]

/-- **Minimum-norm property for two-sided Frobenius approximation**: among all `U` attaining
the optimal two-sided projection `tMul (tMul C U) R = tMul (tMul C U_star) R`,
`U_star := tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)` has minimum Frobenius norm. -/
theorem tFrobNormSq_le_of_tMul_tMul_eq
    {C : Fin p → Matrix m r ℝ} {A : Fin p → Matrix m n ℝ} {R : Fin p → Matrix c n ℝ}
    {U : Fin p → Matrix r c ℝ}
    (hU : tMul (tMul C U) R =
      tMul (tMul C (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R))) R) :
    tFrobNormSq (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)) ≤
      tFrobNormSq U := by
  let U_star := tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)
  let D := U - U_star
  have hCDR : tMul (tMul C D) R = 0 := by
    dsimp only [D, U_star]
    rw [tMul_sub, sub_tMul, hU, sub_self]
  have horth : tFrobInner U_star D = 0 := tFrobInner_twoSided_orth C A R hCDR
  have hsplit : U = U_star + D := by
    dsimp only [D]
    abel
  conv_rhs => rw [hsplit]
  rw [tFrobNormSq_add_of_tFrobInner_eq_zero horth]
  exact le_add_of_nonneg_right (tFrobNormSq_nonneg _)

/-- Equality in `Matrix.tFrobNormSq_le_of_tMul_tMul_eq` holds if and only if
`U = tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)`. -/
theorem tFrobNormSq_eq_of_tMul_tMul_eq_iff
    {C : Fin p → Matrix m r ℝ} {A : Fin p → Matrix m n ℝ} {R : Fin p → Matrix c n ℝ}
    {U : Fin p → Matrix r c ℝ}
    (hU : tMul (tMul C U) R =
      tMul (tMul C (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R))) R) :
    tFrobNormSq U =
      tFrobNormSq (tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)) ↔
      U = tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg tFrobNormSq h⟩
  let U_star := tMul (tMul (tMoorePenroseReal C) A) (tMoorePenroseReal R)
  let D := U - U_star
  have hCDR : tMul (tMul C D) R = 0 := by
    dsimp only [D, U_star]
    rw [tMul_sub, sub_tMul, hU, sub_self]
  have horth : tFrobInner U_star D = 0 := tFrobInner_twoSided_orth C A R hCDR
  have hsplit : U = U_star + D := by
    dsimp only [D]
    abel
  have hpyth : tFrobNormSq U = tFrobNormSq U_star + tFrobNormSq D := by
    conv_lhs => rw [hsplit]
    exact tFrobNormSq_add_of_tFrobInner_eq_zero horth
  rw [hpyth] at heq
  have hzero : tFrobNormSq D = 0 := le_antisymm (by linarith) (tFrobNormSq_nonneg _)
  exact sub_eq_zero.mp (tFrobNormSq_eq_zero_iff.mp hzero)

end TwoSidedOptimality

section ExactCUR

private lemma exists_submatrix_col_mul_eq {m n c : Type*} [Finite n] [Fintype c]
    (M : Matrix m n ℂ) (J : c → n) (hcol : (M.submatrix id J).rank = M.rank) :
    ∃ B : Matrix c n ℂ, M = M.submatrix id J * B := by
  classical
  let _ := Fintype.ofFinite n
  have hle : LinearMap.range (M.submatrix id J).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun j ↦ ∑ l : c, if J l = j then v l else 0, ?_⟩
    ext i
    simp only [mulVecLin_apply, mulVec, dotProduct, submatrix_apply, id_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  have hfin : Module.finrank ℂ (LinearMap.range (M.submatrix id J).mulVecLin) =
      Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hcol]
  have hrange : LinearMap.range (M.submatrix id J).mulVecLin = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  have hex : ∀ j : n, ∃ b : c → ℂ, (M.submatrix id J) *ᵥ b = M *ᵥ Pi.single j 1 := by
    intro j
    have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range (M.submatrix id J).mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    exact hmem
  refine ⟨Matrix.of fun l j ↦ (hex j).choose l, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hj := congrFun (hex j).choose_spec i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq] at hj
  rw [Matrix.mul_apply]
  simpa [Pi.single_apply] using hj.symm

private lemma exists_mul_submatrix_row_eq {m n r : Type*} [Finite m] [Finite n] [Fintype r]
    (M : Matrix m n ℂ) (I : r → m) (hrow : (M.submatrix I id).rank = M.rank) :
    ∃ A : Matrix m r ℂ, M = A * M.submatrix I id := by
  have hcol : (Mᵀ.submatrix id I).rank = Mᵀ.rank := by
    rw [← Matrix.transpose_submatrix, Matrix.rank_transpose, Matrix.rank_transpose, hrow]
  obtain ⟨B, hB⟩ := exists_submatrix_col_mul_eq Mᵀ I hcol
  refine ⟨Bᵀ, ?_⟩
  calc M
      = Mᵀᵀ := (Matrix.transpose_transpose M).symm
    _ = (Mᵀ.submatrix id I * B)ᵀ := congrArg Matrix.transpose hB
    _ = Bᵀ * M.submatrix I id := by rw [Matrix.transpose_mul, ← Matrix.transpose_submatrix,
          Matrix.transpose_transpose]

private lemma matrix_cur_recovery {m n r c : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype c]
    (M : Matrix m n ℂ) (I : r → m) (J : c → n)
    (hW : (M.submatrix I J).rank = M.rank) :
    M.submatrix id J * (M.submatrix I J).pinv * M.submatrix I id = M ∧
      M.submatrix id J * ((M.submatrix id J).pinv * M * (M.submatrix I id).pinv) *
        M.submatrix I id = M := by
  have hcol_le : (M.submatrix id J).rank ≤ M.rank := Matrix.rank_submatrix_le M id J
  have hW_col : (M.submatrix I J).rank ≤ (M.submatrix id J).rank := by
    simpa [Matrix.submatrix_submatrix] using Matrix.rank_submatrix_le (M.submatrix id J) I id
  have hcol : (M.submatrix id J).rank = M.rank := le_antisymm hcol_le (hW ▸ hW_col)
  have hrow_le : (M.submatrix I id).rank ≤ M.rank := Matrix.rank_submatrix_le M I id
  have hW_row : (M.submatrix I J).rank ≤ (M.submatrix I id).rank := by
    simpa [Matrix.submatrix_submatrix] using Matrix.rank_submatrix_le (M.submatrix I id) id J
  have hrow : (M.submatrix I id).rank = M.rank := le_antisymm hrow_le (hW ▸ hW_row)
  obtain ⟨B, hB⟩ := exists_submatrix_col_mul_eq M J hcol
  obtain ⟨A, hA⟩ := exists_mul_submatrix_row_eq M I hrow
  have hCW : M.submatrix id J = A * M.submatrix I J := by
    conv_lhs => rw [hA]
    ext i l
    simp [Matrix.mul_apply]
  have hWR : M.submatrix I id = M.submatrix I J * B := by
    conv_lhs => rw [hB]
    ext k j
    simp [Matrix.mul_apply]
  have hAWB : M = A * M.submatrix I J * B := by
    calc M
        = A * M.submatrix I id := hA
      _ = A * (M.submatrix I J * B) := by rw [hWR]
      _ = A * M.submatrix I J * B := (Matrix.mul_assoc _ _ _).symm
  refine ⟨?_, ?_⟩
  · calc M.submatrix id J * (M.submatrix I J).pinv * M.submatrix I id
        = (A * M.submatrix I J) * (M.submatrix I J).pinv * (M.submatrix I J * B) := by
            rw [hCW, hWR]
      _ = A * (M.submatrix I J * (M.submatrix I J).pinv * M.submatrix I J) * B := by
            simp only [Matrix.mul_assoc]
      _ = A * M.submatrix I J * B := by rw [mul_pinv_mul_self]
      _ = M := hAWB.symm
  · have hCM : M.submatrix id J * ((M.submatrix id J).pinv * M) = M := by
      calc M.submatrix id J * ((M.submatrix id J).pinv * M)
          = M.submatrix id J * ((M.submatrix id J).pinv * (M.submatrix id J * B)) := by
              congr 2
        _ = (M.submatrix id J * (M.submatrix id J).pinv * M.submatrix id J) * B := by
              simp only [Matrix.mul_assoc]
        _ = M.submatrix id J * B := by rw [mul_pinv_mul_self]
        _ = M := hB.symm
    have hMR : (M * (M.submatrix I id).pinv) * M.submatrix I id = M := by
      calc (M * (M.submatrix I id).pinv) * M.submatrix I id
          = (A * M.submatrix I id * (M.submatrix I id).pinv) * M.submatrix I id := by
              rw [← hA]
        _ = A * (M.submatrix I id * (M.submatrix I id).pinv * M.submatrix I id) := by
              simp only [Matrix.mul_assoc]
        _ = A * M.submatrix I id := by rw [mul_pinv_mul_self]
        _ = M := hA.symm
    calc M.submatrix id J * ((M.submatrix id J).pinv * M * (M.submatrix I id).pinv) *
          M.submatrix I id
        = (M.submatrix id J * ((M.submatrix id J).pinv * M) * (M.submatrix I id).pinv) *
            M.submatrix I id := by simp only [Matrix.mul_assoc]
      _ = (M * (M.submatrix I id).pinv) * M.submatrix I id := by rw [hCM]
      _ = M := hMR

/-- **Exact tensor CUR skeleton recovery (canonical `W⁺` form)**: if every Fourier slice of the
intersection subtensor `W k = (X k).submatrix I J` has the same rank as `tFftReal X ξ`, then
`tMul (tMul C (tMoorePenroseReal W)) R = X` where `C k = (X k).submatrix id J` and
`R k = (X k).submatrix I id`. -/
theorem tMul_tMul_tMoorePenroseReal_submatrix_eq {m n r c : Type*} {p : ℕ} [NeZero p]
    [Finite m] [Finite n] [Fintype r] [Fintype c]
    (X : Fin p → Matrix m n ℝ) (I : r → m) (J : c → n)
    (hW : ∀ ξ : Fin p, (tFftReal (fun k ↦ (X k).submatrix I J) ξ).rank = (tFftReal X ξ).rank) :
    let C := fun k ↦ (X k).submatrix id J
    let R := fun k ↦ (X k).submatrix I id
    let W := fun k ↦ (X k).submatrix I J
    tMul (tMul C (tMoorePenroseReal W)) R = X := by
  intro C R W
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tMoorePenroseReal]
  have hC : tFftReal C ξ = (tFftReal X ξ).submatrix id J := tFftReal_submatrix X id J ξ
  have hR : tFftReal R ξ = (tFftReal X ξ).submatrix I id := tFftReal_submatrix X I id ξ
  have hWξ : tFftReal W ξ = (tFftReal X ξ).submatrix I J := tFftReal_submatrix X I J ξ
  have hrank : ((tFftReal X ξ).submatrix I J).rank = (tFftReal X ξ).rank :=
    (tFftReal_submatrix X I J ξ) ▸ hW ξ
  rw [hC, hR, hWξ]
  exact (matrix_cur_recovery (tFftReal X ξ) I J hrank).1

/-- **Exact tensor CUR skeleton recovery (two-sided `C⁺ X R⁺` form)**: if every Fourier slice of
the intersection subtensor `W k = (X k).submatrix I J` has the same rank as `tFftReal X ξ`, then
`tMul (tMul C (tMul (tMul (tMoorePenroseReal C) X) (tMoorePenroseReal R))) R = X`. -/
theorem tMul_tMul_tMoorePenroseReal_twoSided_submatrix_eq {m n r c : Type*} {p : ℕ} [NeZero p]
    [Fintype m] [Fintype n] [Fintype r] [Fintype c]
    (X : Fin p → Matrix m n ℝ) (I : r → m) (J : c → n)
    (hW : ∀ ξ : Fin p, (tFftReal (fun k ↦ (X k).submatrix I J) ξ).rank = (tFftReal X ξ).rank) :
    let C := fun k ↦ (X k).submatrix id J
    let R := fun k ↦ (X k).submatrix I id
    tMul (tMul C (tMul (tMul (tMoorePenroseReal C) X) (tMoorePenroseReal R))) R = X := by
  intro C R
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tMul, tFftReal_tMul,
    tFftReal_tMoorePenroseReal, tFftReal_tMoorePenroseReal]
  have hC : tFftReal C ξ = (tFftReal X ξ).submatrix id J := tFftReal_submatrix X id J ξ
  have hR : tFftReal R ξ = (tFftReal X ξ).submatrix I id := tFftReal_submatrix X I id ξ
  have hrank : ((tFftReal X ξ).submatrix I J).rank = (tFftReal X ξ).rank :=
    (tFftReal_submatrix X I J ξ) ▸ hW ξ
  rw [hC, hR]
  exact (matrix_cur_recovery (tFftReal X ξ) I J hrank).2

end ExactCUR

end LeastSquaresAndCUR

/-! ### 5. Concrete `2 × 2 × 2` (`p = 2`) singular non-invertible witness -/

section Witnesses

private lemma tMul_const_one_fin_two_self :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    tMul A A = (2 : ℝ) • A := by
  intro A
  ext k i j
  rw [tMul_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num

private lemma tTranspose_const_one_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    tTranspose A = A := by
  ext k i j
  fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2 × 2` (`p = 2`) real tensor `A` with frontal slices `A 0 = 1` and `A 1 = 1` is
not t-invertible. -/
theorem not_isTInvertible_const_one_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    ¬ IsTInvertible A := by
  intro A ⟨B, hAB, _⟩
  have h0 : tMul A B 0 = B 0 + B 1 := by
    rw [tMul_apply, Fin.sum_univ_two]
    simp [A]
  have h1 : tMul A B 1 = B 0 + B 1 := by
    rw [tMul_apply, Fin.sum_univ_two]
    simp [A]
  have heq : (tIdentity (Fin 2) 2 ℝ 0) 0 0 = (tIdentity (Fin 2) 2 ℝ 1) 0 0 := by
    rw [← hAB, h0, h1]
  simp at heq

/-- For the `2 × 2 × 2` (`p = 2`) real tensor `A` with `A 0 = 1` and `A 1 = 1`,
`tMoorePenroseReal A = (1 / 4 : ℝ) • A`. -/
theorem tMoorePenroseReal_const_one_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    tMoorePenroseReal A = (1 / 4 : ℝ) • A := by
  intro A
  refine tMoorePenroseReal_eq_iff.mpr ?_
  have hAA : tMul A A = (2 : ℝ) • A := tMul_const_one_fin_two_self
  have hAT : tTranspose A = A := tTranspose_const_one_fin_two
  have hAY : tMul A ((1 / 4 : ℝ) • A) = (1 / 2 : ℝ) • A := by
    rw [tMul_smul, hAA, smul_smul]
    norm_num
  have hYA : tMul ((1 / 4 : ℝ) • A) A = (1 / 2 : ℝ) • A := by
    rw [smul_tMul, hAA, smul_smul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAY, smul_tMul, hAA, smul_smul]
    norm_num
  · rw [hYA, tMul_smul, smul_tMul, hAA, smul_smul, smul_smul]
    norm_num
  · rw [hAY, tTranspose_smul, hAT]
  · rw [hYA, tTranspose_smul, hAT]

/-- For the `2 × 2 × 2` (`p = 2`) real tensor `A` with `A 0 = 1` and `A 1 = 1`,
`tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A ≠ tIdentity (Fin 2) 2 ℝ`. -/
theorem tMul_tMoorePenroseReal_const_one_fin_two_ne :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A ∧
      tMul A (tMoorePenroseReal A) ≠ tIdentity (Fin 2) 2 ℝ := by
  intro A
  have hmp : tMoorePenroseReal A = (1 / 4 : ℝ) • A := tMoorePenroseReal_const_one_fin_two
  have hAA : tMul A A = (2 : ℝ) • A := tMul_const_one_fin_two_self
  have hprod : tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A := by
    rw [hmp, tMul_smul, hAA, smul_smul]
    norm_num
  refine ⟨hprod, fun hne ↦ ?_⟩
  have h100 := congrArg (fun T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ ↦ T 1 0 0) hne
  rw [hprod] at h100
  simp [A] at h100

/-- **Existential `2 × 2 × 2` (`p = 2`) singular tensor witness**: there exists
`A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with `A 0 = 1` and `A 1 = 1` such that `¬ IsTInvertible A`,
`tMoorePenroseReal A = (1 / 4 : ℝ) • A`, and
`tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A ≠ tIdentity (Fin 2) 2 ℝ`. -/
theorem exists_not_isTInvertible_tMoorePenroseReal_fin_two :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      A 0 = 1 ∧ A 1 = 1 ∧
      ¬ IsTInvertible A ∧
      tMoorePenroseReal A = (1 / 4 : ℝ) • A ∧
      tMul A (tMoorePenroseReal A) = (1 / 2 : ℝ) • A ∧
      tMul A (tMoorePenroseReal A) ≠ tIdentity (Fin 2) 2 ℝ := by
  refine ⟨fun _ ↦ 1, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact not_isTInvertible_const_one_fin_two
  · exact tMoorePenroseReal_const_one_fin_two
  · exact tMul_tMoorePenroseReal_const_one_fin_two_ne.1
  · exact tMul_tMoorePenroseReal_const_one_fin_two_ne.2

end Witnesses

end Matrix
