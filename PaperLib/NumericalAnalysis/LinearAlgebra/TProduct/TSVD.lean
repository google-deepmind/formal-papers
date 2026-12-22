module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Decompositions
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ordered Full and Economic T-SVD, Tubal Rank, and Tensor Mirsky–Eckart–Young

Tensor singular value decompositions, tubal rank, and optimal low-tubal-rank Frobenius
approximation for third-order real tensors `X : Fin p → Matrix (Fin m) (Fin n) ℝ` under the
Kilmer–Martin T-product (`Matrix.tMul`), established via tube-wise discrete Fourier
diagonalization (`Matrix.tFftReal`, `Matrix.tConjSymmLift`) and proven under standard Lean axioms:

1. **Ordered Full and Economic T-SVD (`Matrix.IsFullTSVD`, `Matrix.IsOrderedFullTSVD`,
   `Matrix.IsEconomicTSVD`)**: existence of ordered full and economic T-SVD factorizations
   (`exists_orderedFullTSVD`, `exists_economicTSVD`) and uniqueness of Fourier singular values
   (`IsOrderedFullTSVD.fourier_singularValue_eq`).
2. **Tubal Rank and F-Diagonal Truncation (`Matrix.tubalRank`, `Matrix.tTruncateFDiag`)**:
   characterization of tubal rank as the number of nonzero singular-value tubes
   (`tubalRank_eq_card_nonzero_tubes`), transpose invariance (`tubalRank_tTranspose`), subadditivity
   (`tubalRank_add_le`), submultiplicativity (`tubalRank_tMul_le`), and the rank bound
   `tubalRank_tMul_tTruncateFDiag_le`.
3. **Tensor Mirsky–Eckart–Young Best Tubal-Rank-`R` Approximation (`Matrix.tEckartYoung_eq`,
   `Matrix.tEckartYoung_le`)**: exact squared Frobenius tail error and optimality among all
   tensors of tubal rank at most `R`.
4. **Concrete `2 × 2 × 2` (`p = 2`) witness**: T-PSD f-diagonal square-root and tubal-rank-`1`
   Eckart–Young verification `2 < 43` (`exists_isTPSD_tSqrtFDiag_tEckartYoung_fin_two`).

## Main declarations

- `Matrix.IsFullTSVD`, `Matrix.IsOrderedFullTSVD`, `Matrix.IsEconomicTSVD`,
  `Matrix.exists_orderedFullTSVD`, `Matrix.exists_economicTSVD`,
  `Matrix.IsOrderedFullTSVD.fourier_singularValue_eq`.
- `Matrix.tubalRank`, `Matrix.tTruncateFDiag`, `Matrix.tubalRank_eq_card_nonzero_tubes`,
  `Matrix.tubalRank_tTranspose`, `Matrix.tubalRank_add_le`, `Matrix.tubalRank_tMul_le`,
  `Matrix.tubalRank_tMul_tTruncateFDiag_le`, `Matrix.tEckartYoung_eq`, `Matrix.tEckartYoung_le`.
- `Matrix.exists_isTPSD_tSqrtFDiag_tEckartYoung_fin_two`.

## References

* Salman Ahmadi-Asl, Naeim Rezaeian, Cesar F. Caiafa, Andre L. F. de Almeidad, *Efficient
  Techniques for Low-Rank Tensor Approximation and Applications in Robust Object Detection*,
  arXiv:2412.02598 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Private real-embedding, SVD, and rank helpers -/

section PrivateHelpers

private lemma map_ofReal_mul {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma map_ofReal_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp

private lemma map_star_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A.map star)ᴴ = Aᴴ.map star := by
  ext i j; simp

private lemma map_star_mul {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin q) ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private lemma map_ofReal_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal).map star = A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_re_of_map_star_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : A.map star = A) :
    (A.map Complex.re).map Complex.ofReal = A := by
  ext i j
  have hij : star (A i j) = A i j := congrFun (congrFun hA i) j
  have him : (A i j).im = 0 := by
    have h1 := congrArg Complex.im hij
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, map_ofReal_conjTranspose, ← map_ofReal_mul,
    ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, hU]
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma map_star_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    U.map star ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, map_star_conjTranspose, ← map_star_mul, ← star_eq_conjTranspose, hU]
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma exists_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ U ∈ unitaryGroup (Fin m) 𝕜, ∃ V ∈ unitaryGroup (Fin n) 𝕜,
      A = (U : Matrix (Fin m) (Fin m) 𝕜) *
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦
          if (i : ℕ) = (j : ℕ) then (A.toEuclideanLin.singularValues j : 𝕜) else 0) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U_iso, V_iso, hSVD⟩ := A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  obtain ⟨U, hU⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective U_iso
  obtain ⟨W, hW⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective V_iso
  let S : Matrix (Fin m) (Fin n) 𝕜 := Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then (A.toEuclideanLin.singularValues j : 𝕜) else 0
  refine ⟨U, U.property, star W, Unitary.star_mem W.property, ?_⟩
  refine Matrix.toEuclideanLin.injective ?_
  conv_lhs => rw [hSVD]
  ext x j
  have hU_lin : ∀ y : EuclideanSpace 𝕜 (Fin m),
      (U_iso : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) y =
        (U : Matrix (Fin m) (Fin m) 𝕜).toEuclideanLin y := fun y ↦ by
    have hy := congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hU) y))
    ext i
    simpa [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply] using (hy i).symm
  have hW_lin : ∀ z : EuclideanSpace 𝕜 (Fin n),
      (V_iso : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) z =
        (W : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin z := fun z ↦ by
    have hz := congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hW) z))
    ext i
    simpa [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply] using (hz i).symm
  have hS_eq : (Matrix.of fun (j : Fin m) (i : Fin n) ↦
      if (j : ℕ) = (i : ℕ) then (A.toEuclideanLin.singularValues i : 𝕜) else 0) = S := by
    ext i k
    simp only [S, Matrix.of_apply]
  have hS_lin : Matrix.toLin e.toBasis f.toBasis
      (Matrix.of fun (j : Fin m) (i : Fin n) ↦
        if (j : ℕ) = (i : ℕ) then (A.toEuclideanLin.singularValues i : 𝕜) else 0) =
      S.toEuclideanLin := by
    rw [hS_eq, toEuclideanLin_eq_toLin_orthonormal]
  have hRHS : ((U : Matrix (Fin m) (Fin m) 𝕜) * S *
      ((star W : Matrix (Fin n) (Fin n) 𝕜))ᴴ).toEuclideanLin =
      (U : Matrix (Fin m) (Fin m) 𝕜).toEuclideanLin ∘ₗ
        (S.toEuclideanLin ∘ₗ (W : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin) := by
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_assoc]
  simp only [LinearMap.coe_comp, Function.comp_apply, hU_lin, hW_lin, hS_lin]
  rw [hRHS]
  rfl

private lemma stdAddChar_zmod_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hz : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := rfl
  rw [hz, ZMod.stdAddChar_coe]
  push_cast
  have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I := by ring
  rw [harg, Complex.exp_pi_mul_I]

end PrivateHelpers

/-! ### 1. Ordered Full & Economic T-SVD, Tubal Rank, and Tensor Mirsky–Eckart–Young -/

section TSVDAndTubalRank

/-- A *full tensor singular value decomposition* (`IsFullTSVD X U S V`) of a real tensor
`X : Fin p → Matrix (Fin m) (Fin n) ℝ` consists of t-orthogonal tensors `U, V` and an f-diagonal
tensor `S` such that `X = tMul (tMul U S) (tTranspose V)`. -/
def IsFullTSVD {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTOrthogonal U ∧ IsFDiagonal S ∧ IsTOrthogonal V ∧ X = tMul (tMul U S) (tTranspose V)

/-- Definitional characterization of `Matrix.IsFullTSVD`. -/
theorem isFullTSVD_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsFullTSVD X U S V ↔
      IsTOrthogonal U ∧ IsFDiagonal S ∧ IsTOrthogonal V ∧ X = tMul (tMul U S) (tTranspose V) :=
  Iff.rfl

@[simp, grind =]
theorem isFullTSVD_iff {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {S : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsFullTSVD X U S V ↔
      IsTOrthogonal U ∧ IsFDiagonal S ∧ IsTOrthogonal V ∧ X = tMul (tMul U S) (tTranspose V) :=
  Iff.rfl

/-- An *ordered full T-SVD* (`IsOrderedFullTSVD X U S V`) is a full T-SVD whose Fourier singular
values `(tFftReal S ξ j j)` are real, nonnegative, and nonincreasing (`Antitone`) at every
frequency `ξ : Fin p`. -/
def IsOrderedFullTSVD {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFullTSVD X U S V ∧
    (∀ (ξ : Fin p) (j : Fin (min m n)),
      0 ≤ (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
            (Fin.castLE (Nat.min_le_right m n) j)).re ∧
      (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
            (Fin.castLE (Nat.min_le_right m n) j)).im = 0) ∧
    ∀ ξ : Fin p, Antitone fun j : Fin (min m n) ↦
      (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
        (Fin.castLE (Nat.min_le_right m n) j)).re

/-- Definitional characterization of `Matrix.IsOrderedFullTSVD`. -/
theorem isOrderedFullTSVD_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsOrderedFullTSVD X U S V ↔
      IsFullTSVD X U S V ∧
        (∀ (ξ : Fin p) (j : Fin (min m n)),
          0 ≤ (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
                (Fin.castLE (Nat.min_le_right m n) j)).re ∧
          (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
                (Fin.castLE (Nat.min_le_right m n) j)).im = 0) ∧
        ∀ ξ : Fin p, Antitone fun j : Fin (min m n) ↦
          (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
            (Fin.castLE (Nat.min_le_right m n) j)).re :=
  Iff.rfl

/-- An *economic T-SVD* (`IsEconomicTSVD X U₁ S₁ V`) of `X : Fin p → Matrix (Fin m) (Fin n) ℝ`
consists of `U₁` with t-orthonormal lateral slices (`IsTOrthonormalCols U₁`), an f-diagonal tensor
`S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ`, and a t-orthogonal tensor `V` such that
`X = tMul (tMul U₁ S₁) (tTranspose V)`. -/
def IsEconomicTSVD {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U₁ : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTOrthonormalCols U₁ ∧ IsFDiagonal S₁ ∧ IsTOrthogonal V ∧
    X = tMul (tMul U₁ S₁) (tTranspose V)

/-- Definitional characterization of `Matrix.IsEconomicTSVD`. -/
theorem isEconomicTSVD_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (U₁ : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsEconomicTSVD X U₁ S₁ V ↔
      IsTOrthonormalCols U₁ ∧ IsFDiagonal S₁ ∧ IsTOrthogonal V ∧
        X = tMul (tMul U₁ S₁) (tTranspose V) :=
  Iff.rfl

@[simp, grind =]
theorem isEconomicTSVD_iff {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U₁ : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsEconomicTSVD X U₁ S₁ V ↔
      IsTOrthonormalCols U₁ ∧ IsFDiagonal S₁ ∧ IsTOrthogonal V ∧
        X = tMul (tMul U₁ S₁) (tTranspose V) :=
  Iff.rfl

/-- **Existence of ordered full T-SVD**: every real tensor `X : Fin p → Matrix (Fin m) (Fin n) ℝ`
admits an ordered full tensor singular value decomposition `IsOrderedFullTSVD X U S V`. -/
theorem exists_orderedFullTSVD {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
      (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
      (V : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrderedFullTSVD X U S V := by
  classical
  have hslice : ∀ ξ : Fin p, ∃ (Uξ : Matrix (Fin m) (Fin m) ℂ)
      (Sξ : Matrix (Fin m) (Fin n) ℂ) (Vξ : Matrix (Fin n) (Fin n) ℂ),
      Uξ ∈ unitaryGroup (Fin m) ℂ ∧ Vξ ∈ unitaryGroup (Fin n) ℂ ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → Sξ i j = 0) ∧
      (∀ j : Fin (min m n),
        0 ≤ (Sξ (Fin.castLE (Nat.min_le_left m n) j)
              (Fin.castLE (Nat.min_le_right m n) j)).re ∧
        (Sξ (Fin.castLE (Nat.min_le_left m n) j)
              (Fin.castLE (Nat.min_le_right m n) j)).im = 0) ∧
      Antitone (fun j : Fin (min m n) ↦
        (Sξ (Fin.castLE (Nat.min_le_left m n) j)
          (Fin.castLE (Nat.min_le_right m n) j)).re) ∧
      tFftReal X ξ = Uξ * Sξ * Vξᴴ ∧
      (-ξ = ξ → Uξ.map star = Uξ ∧ Sξ.map star = Sξ ∧ Vξ.map star = Vξ) := by
    intro ξ
    by_cases hneg : -ξ = ξ
    · let Ar : Matrix (Fin m) (Fin n) ℝ := (tFftReal X ξ).map Complex.re
      have hAr_eq : Ar.map Complex.ofReal = tFftReal X ξ :=
        map_ofReal_re_of_map_star_eq ((isConjSymmFreq_tFftReal X).map_star_of_neg_eq hneg)
      obtain ⟨Ur, hUr, Vr, hVr, hAr_svd⟩ := exists_matrix_svd Ar
      let Sr : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) then Ar.toEuclideanLin.singularValues j else 0
      refine ⟨(Ur : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, Sr.map Complex.ofReal,
        (Vr : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal,
        map_ofReal_mem_unitaryGroup hUr, map_ofReal_mem_unitaryGroup hVr,
        fun i j hij ↦ by simp [Sr, hij],
        fun j ↦ by simp [Sr, LinearMap.singularValues_nonneg],
        fun j₁ j₂ hle ↦ by simpa [Sr] using Ar.toEuclideanLin.singularValues_antitone hle,
        ?_, fun _ ↦ ⟨map_ofReal_map_star _, map_ofReal_map_star _, map_ofReal_map_star _⟩⟩
      rw [← hAr_eq, hAr_svd, map_ofReal_mul, map_ofReal_mul, map_ofReal_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
      rfl
    · obtain ⟨Uc, hUc, Vc, hVc, hAc_svd⟩ := exists_matrix_svd (tFftReal X ξ)
      let Sc : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) then ((tFftReal X ξ).toEuclideanLin.singularValues j : ℂ) else 0
      refine ⟨Uc, Sc, Vc, hUc, hVc, fun i j hij ↦ by simp [Sc, hij],
        fun j ↦ by simp [Sc, LinearMap.singularValues_nonneg],
        fun j₁ j₂ hle ↦ by
          simpa [Sc] using (tFftReal X ξ).toEuclideanLin.singularValues_antitone hle,
        hAc_svd, fun h ↦ absurd h hneg⟩
  choose U₀ S₀ V₀ hU₀_u hV₀_u hS₀_diag hS₀_nn hS₀_anti hX₀ hself using hslice
  let U := tIfftReal (tConjSymmLift U₀)
  let S := tIfftReal (tConjSymmLift S₀)
  let V := tIfftReal (tConjSymmLift V₀)
  have hU_fft : tFftReal U = tConjSymmLift U₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).1)
  have hS_fft : tFftReal S = tConjSymmLift S₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).2.1)
  have hV_fft : tFftReal V = tConjSymmLift V₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).2.2)
  refine ⟨U, S, V, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [isTOrthogonal_iff_tFftReal_mem_unitaryGroup, hU_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le U₀ hξ]; exact hU₀_u ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul U₀ (not_le.mp hξ)]
      exact map_star_mem_unitaryGroup (hU₀_u (-ξ))
  · rw [isFDiagonal_iff_tFftReal, hS_fft]
    intro ξ i j hij
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le S₀ hξ]; exact hS₀_diag ξ i j hij
    · rw [tConjSymmLift_apply_of_lt_two_mul S₀ (not_le.mp hξ)]; simp [hS₀_diag (-ξ) i j hij]
  · rw [isTOrthogonal_iff_tFftReal_mem_unitaryGroup, hV_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le V₀ hξ]; exact hV₀_u ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul V₀ (not_le.mp hξ)]
      exact map_star_mem_unitaryGroup (hV₀_u (-ξ))
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose, hU_fft, hS_fft, hV_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le U₀ hξ, tConjSymmLift_apply_of_two_mul_le S₀ hξ,
        tConjSymmLift_apply_of_two_mul_le V₀ hξ, hX₀ ξ]
    · rw [tConjSymmLift_apply_of_lt_two_mul U₀ (not_le.mp hξ),
        tConjSymmLift_apply_of_lt_two_mul S₀ (not_le.mp hξ),
        tConjSymmLift_apply_of_lt_two_mul V₀ (not_le.mp hξ), map_star_conjTranspose,
        ← map_star_mul, ← map_star_mul, ← hX₀ (-ξ), isConjSymmFreq_tFftReal X ξ]
      ext i j; simp
  · intro ξ j
    rw [hS_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le S₀ hξ]; exact hS₀_nn ξ j
    · rw [tConjSymmLift_apply_of_lt_two_mul S₀ (not_le.mp hξ)]; simpa using hS₀_nn (-ξ) j
  · intro ξ j₁ j₂ hle
    rw [hS_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le S₀ hξ]; exact hS₀_anti ξ hle
    · rw [tConjSymmLift_apply_of_lt_two_mul S₀ (not_le.mp hξ)]
      simpa using hS₀_anti (-ξ) hle

/-- **Existence of ordered economic T-SVD**: when `n ≤ m`, every real tensor
`X : Fin p → Matrix (Fin m) (Fin n) ℝ` admits an economic T-SVD `IsEconomicTSVD X U₁ S₁ V`
whose Fourier singular values are real, nonnegative, and nonincreasing. -/
theorem exists_economicTSVD {m n p : ℕ} [NeZero p] (hmn : n ≤ m)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U₁ : Fin p → Matrix (Fin m) (Fin n) ℝ)
      (S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ)
      (V : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsEconomicTSVD X U₁ S₁ V ∧
      (∀ (ξ : Fin p) (j : Fin n),
        0 ≤ (tFftReal S₁ ξ j j).re ∧ (tFftReal S₁ ξ j j).im = 0) ∧
      ∀ ξ : Fin p, Antitone fun j : Fin n ↦ (tFftReal S₁ ξ j j).re := by
  obtain ⟨U, S, V, hFull, hnn, hanti⟩ := exists_orderedFullTSVD X
  let U₁ : Fin p → Matrix (Fin m) (Fin n) ℝ := fun k ↦ (U k).submatrix id (Fin.castLE hmn)
  let S₁ : Fin p → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (S k).submatrix (Fin.castLE hmn) id
  have hU₁ : IsTOrthonormalCols U₁ := by
    rw [isTOrthonormalCols_iff_tFftReal]
    intro ξ
    rw [tFftReal_submatrix]
    have hU_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hFull.1 ξ
    ext i j
    have hUU : ((tFftReal U ξ)ᴴ * tFftReal U ξ) (Fin.castLE hmn i) (Fin.castLE hmn j) =
        (1 : Matrix (Fin m) (Fin m) ℂ) (Fin.castLE hmn i) (Fin.castLE hmn j) := by
      simpa [Matrix.star_eq_conjTranspose] using
        congrFun (congrFun (mem_unitaryGroup_iff'.mp hU_mem) (Fin.castLE hmn i)) (Fin.castLE hmn j)
    simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      Fin.castLE_inj] using hUU
  have hS₁_diag : IsFDiagonal S₁ := fun k i j hij ↦ hFull.2.1 k (Fin.castLE hmn i) j hij
  have hUS_eq : tMul U₁ S₁ = tMul U S := by
    refine tFftReal_injective (funext fun ξ ↦ ?_)
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_submatrix, tFftReal_submatrix]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hmn) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro r _ hr
      have hrn : n ≤ (r : ℕ) := by
        by_contra hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      have hSr0 : tFftReal S ξ r j = 0 :=
        isFDiagonal_iff_tFftReal.mp hFull.2.1 ξ r j (by omega)
      rw [hSr0, mul_zero]
  have hmin : min m n = n := Nat.min_eq_right hmn
  let e : Fin n ≃ Fin (min m n) := Fin.castOrderIso hmin.symm |>.toEquiv
  have hej : ∀ j : Fin n, Fin.castLE (Nat.min_le_left m n) (e j) = Fin.castLE hmn j :=
    fun _ ↦ Fin.ext rfl
  have hej' : ∀ j : Fin n, Fin.castLE (Nat.min_le_right m n) (e j) = j :=
    fun _ ↦ Fin.ext rfl
  refine ⟨U₁, S₁, V, ⟨hU₁, hS₁_diag, hFull.2.2.1, hFull.2.2.2.trans (by rw [hUS_eq])⟩, ?_, ?_⟩
  · intro ξ j
    rw [tFftReal_submatrix, submatrix_apply, id_eq]
    simpa only [hej j, hej' j] using hnn ξ (e j)
  · intro ξ j₁ j₂ hle
    dsimp only [S₁]
    simp only [tFftReal_submatrix, submatrix_apply, id_eq]
    simpa only [hej j₁, hej' j₁, hej j₂, hej' j₂] using hanti ξ (show e j₁ ≤ e j₂ from hle)

/-- **Uniqueness of Fourier singular values**: in any ordered full T-SVD
`IsOrderedFullTSVD X U S V`, the real Fourier diagonal entries of `S` at frequency `ξ` coincide
with the singular values of `tFftReal X ξ`. -/
theorem IsOrderedFullTSVD.fourier_singularValue_eq {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {S : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hSVD : IsOrderedFullTSVD X U S V) (ξ : Fin p) (j : Fin (min m n)) :
    (tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) j)
      (Fin.castLE (Nat.min_le_right m n) j)).re =
      (tFftReal X ξ).toEuclideanLin.singularValues j := by
  let A := tFftReal X ξ
  let Uξ := tFftReal U ξ
  let Sξ := tFftReal S ξ
  let Vξ := tFftReal V ξ
  have hU_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hSVD.1.1 ξ
  have hV_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hSVD.1.2.2.1 ξ
  have hX_eq : A = Uξ * Sξ * Vξᴴ := by
    dsimp [A, Uξ, Sξ, Vξ]
    rw [hSVD.1.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
  let σ : Fin (min m n) → ℝ := fun r ↦
    (Sξ (Fin.castLE (Nat.min_le_left m n) r) (Fin.castLE (Nat.min_le_right m n) r)).re
  let μ : Fin n → ℝ := fun r ↦ if h : (r : ℕ) < min m n then σ ⟨r, h⟩ ^ 2 else 0
  have hgram : Aᴴ * A = Vξ * diagonal (fun r ↦ (μ r : ℂ)) * Vξᴴ := by
    have hUU : Uξᴴ * Uξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
    have hSS : Sξᴴ * Sξ = diagonal (fun r ↦ (μ r : ℂ)) := by
      ext r₁ r₂
      dsimp only [Sξ]
      rcases eq_or_ne r₁ r₂ with rfl | hr
      · simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_eq]
        by_cases hlt : (r₁ : ℕ) < min m n
        · let r₀ : Fin (min m n) := ⟨r₁, hlt⟩
          have hr₀_R : Fin.castLE (Nat.min_le_right m n) r₀ = r₁ := Fin.ext rfl
          rw [Finset.sum_eq_single (Fin.castLE (Nat.min_le_left m n) r₀)]
          · have him := (hSVD.2.1 ξ r₀).2
            have hS_eq : tFftReal S ξ (Fin.castLE (Nat.min_le_left m n) r₀) r₁ = (σ r₀ : ℂ) := by
              rw [← hr₀_R]
              exact Complex.ext rfl him
            rw [hS_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
            simp only [μ, hlt, ↓reduceDIte, r₀]
          · intro i _ hi
            have hne : (i : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hi (Fin.ext h)
            rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i r₁ hne, star_zero, zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · have hzero : ∀ i : Fin m, tFftReal S ξ i r₁ = 0 := fun i ↦
            isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i r₁ (by omega)
          simp only [hzero, μ, hlt, ↓reduceDIte, star_zero, zero_mul, Finset.sum_const_zero,
            Complex.ofReal_zero]
      · simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_ne _ hr]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hir : (i : ℕ) = (r₁ : ℕ)
        · rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i r₂ (by omega), mul_zero]
        · rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i r₁ hir, star_zero, zero_mul]
    calc Aᴴ * A = (Uξ * Sξ * Vξᴴ)ᴴ * (Uξ * Sξ * Vξᴴ) := by rw [hX_eq]
      _ = Vξ * (Sξᴴ * (Uξᴴ * Uξ) * Sξ) * Vξᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vξ * diagonal (fun r ↦ (μ r : ℂ)) * Vξᴴ := by rw [hUU, Matrix.mul_one, hSS]
  let V_iso := UnitaryGroup.toLinearIsometryEquiv ⟨Vξ, hV_mem⟩
  let e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℂ).map V_iso
  have he : ∀ r : Fin n,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e r) = (μ r : ℂ) • e r := by
    intro r
    have hV_mul : Vξᴴ *ᵥ (Vξ *ᵥ Pi.single r 1) = Pi.single r 1 := by
      have hVV : Vξᴴ * Vξ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV_mem
      rw [mulVec_mulVec, hVV, one_mulVec]
    have hV_col : Vξ *ᵥ Pi.single r 1 = Vξ.col r := by
      ext k
      simp
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, hgram]
    ext i
    simp only [e, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, V_iso,
      UnitaryGroup.toLinearIsometryEquiv_single, toLpLin_apply, WithLp.ofLp_toLp,
      ← mulVec_mulVec]
    rw [← hV_col, hV_mul,
      show diagonal (fun r ↦ (μ r : ℂ)) *ᵥ Pi.single r 1 = (μ r : ℂ) • Pi.single r 1 by
        ext k
        by_cases hk : k = r <;> simp [mulVec_diagonal, hk],
      mulVec_smul, hV_col]
    simp
  have hμ_anti : Antitone μ := by
    intro r₁ r₂ hle
    by_cases h1 : (r₁ : ℕ) < min m n
    · by_cases h2 : (r₂ : ℕ) < min m n
      · simp only [μ, h1, h2, ↓reduceDIte]
        exact pow_le_pow_left₀ (hSVD.2.1 ξ ⟨r₂, h2⟩).1 (hSVD.2.2 ξ hle) 2
      · simp only [μ, h1, h2, ↓reduceDIte]
        exact sq_nonneg _
    · have h2 : ¬ (r₂ : ℕ) < min m n := by omega
      simp only [μ, h1, h2, ↓reduceDIte, le_refl]
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he
    (Fin.castLE (Nat.min_le_right m n) j)
  have hμj : μ (Fin.castLE (Nat.min_le_right m n) j) = σ j ^ 2 := by
    simp only [μ, Fin.val_castLE, j.isLt, ↓reduceDIte]
  rw [hμj] at hsq
  exact ((sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg j) (hSVD.2.1 ξ j).1).mp hsq).symm

/-- The *tubal rank* `tubalRank X` of `X : Fin p → Matrix (Fin m) (Fin n) ℝ`, defined as the
maximum matrix rank among all Fourier frontal slices `tFftReal X ξ`. -/
noncomputable def tubalRank {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Finset.univ.sup fun ξ : Fin p ↦ (tFftReal X ξ).rank

/-- Definitional expansion of `Matrix.tubalRank`. -/
theorem tubalRank_def {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tubalRank X = Finset.univ.sup fun ξ : Fin p ↦ (tFftReal X ξ).rank := rfl

/-- The tubal rank of the zero tensor is `0`. -/
@[simp, grind =]
theorem tubalRank_zero {m n p : ℕ} [NeZero p] :
    tubalRank (0 : Fin p → Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [tubalRank_def]

/-- Every Fourier slice rank is bounded above by `Matrix.tubalRank`. -/
theorem rank_tFftReal_le_tubalRank {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ξ : Fin p) :
    (tFftReal X ξ).rank ≤ tubalRank X :=
  Finset.le_sup (f := fun ξ : Fin p ↦ (tFftReal X ξ).rank) (Finset.mem_univ ξ)

/-- Universal upper-bound characterization of `Matrix.tubalRank`. -/
theorem tubalRank_le_iff {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ} {R : ℕ} :
    tubalRank X ≤ R ↔ ∀ ξ : Fin p, (tFftReal X ξ).rank ≤ R := by
  rw [tubalRank_def, Finset.sup_le_iff]
  exact ⟨fun h ξ ↦ h ξ (Finset.mem_univ ξ), fun h ξ _ ↦ h ξ⟩

/-- The tubal rank of an `m × n × p` tensor is at most `min m n`. -/
theorem tubalRank_le_min {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tubalRank X ≤ min m n := by
  rw [tubalRank_le_iff]
  intro ξ
  exact le_min (by simpa using (tFftReal X ξ).rank_le_card_height)
    (by simpa using (tFftReal X ξ).rank_le_card_width)

/-- Tensor transposition preserves tubal rank: `tubalRank (tTranspose X) = tubalRank X`. -/
@[simp, grind =]
theorem tubalRank_tTranspose {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tubalRank (tTranspose X) = tubalRank X := by
  simp [tubalRank_def, tFftReal_tTranspose]

/-- Subadditivity of tubal rank under tensor addition:
`tubalRank (X + Y) ≤ tubalRank X + tubalRank Y`. -/
theorem tubalRank_add_le {m n p : ℕ} [NeZero p]
    (X Y : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tubalRank (X + Y) ≤ tubalRank X + tubalRank Y := by
  rw [tubalRank_le_iff]
  intro ξ
  rw [tFftReal_add]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_tFftReal_le_tubalRank X ξ) (rank_tFftReal_le_tubalRank Y ξ))

/-- Submultiplicativity of tubal rank under `Matrix.tMul`:
`tubalRank (tMul A B) ≤ min (tubalRank A) (tubalRank B)`. -/
theorem tubalRank_tMul_le {m n q p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin m) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin q) ℝ) :
    tubalRank (tMul A B) ≤ min (tubalRank A) (tubalRank B) := by
  rw [tubalRank_le_iff]
  intro ξ
  rw [tFftReal_tMul]
  exact le_min ((Matrix.rank_mul_le_left _ _).trans (rank_tFftReal_le_tubalRank A ξ))
    ((Matrix.rank_mul_le_right _ _).trans (rank_tFftReal_le_tubalRank B ξ))

/-- F-diagonal rank-`R` truncation `tTruncateFDiag S R`, retaining only main-diagonal tubes
`(i : ℕ) = (j : ℕ)` with `(i : ℕ) < R`. -/
def tTruncateFDiag {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℝ) (R : ℕ) :
    Fin p → Matrix (Fin m) (Fin n) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R then S k i j else 0

/-- Definitional expansion of `Matrix.tTruncateFDiag`. -/
theorem tTruncateFDiag_def {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℝ) (R : ℕ) :
    tTruncateFDiag S R =
      fun k ↦ Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R then S k i j else 0 := rfl

@[simp, grind =]
theorem tTruncateFDiag_apply {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℝ) (R : ℕ)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    tTruncateFDiag S R k i j = if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R then S k i j else 0 := rfl

/-- `Matrix.tTruncateFDiag S R` is always f-diagonal. -/
theorem isFDiagonal_tTruncateFDiag {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℝ) (R : ℕ) :
    IsFDiagonal (tTruncateFDiag S R) := by
  intro k i j hij; simp [hij]

/-- Truncating to `R = 0` yields the zero tensor. -/
@[simp, grind =]
theorem tTruncateFDiag_zero {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tTruncateFDiag S 0 = 0 := by
  ext k i j; simp

/-- **Tubal rank equals the number of nonzero singular-value tubes**: in any ordered full T-SVD
`IsOrderedFullTSVD X U S V`, `tubalRank X` equals the number of indices `j : Fin (min m n)` whose
diagonal tube `k ↦ S k j j` is not identically zero. -/
theorem tubalRank_eq_card_nonzero_tubes {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {S : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hSVD : IsOrderedFullTSVD X U S V) :
    tubalRank X = Finset.card (Finset.univ.filter fun j : Fin (min m n) ↦
      ∃ k : Fin p,
        S k (Fin.castLE (Nat.min_le_left m n) j) (Fin.castLE (Nat.min_le_right m n) j) ≠ 0) := by
  classical
  let iL := Fin.castLE (Nat.min_le_left m n)
  let iR := Fin.castLE (Nat.min_le_right m n)
  have htube_iff : ∀ j : Fin (min m n),
      (∃ k : Fin p, S k (iL j) (iR j) ≠ 0) ↔
        ∃ ξ : Fin p, tFftReal S ξ (iL j) (iR j) ≠ 0 := by
    intro j
    rw [← not_iff_not]
    push Not
    refine ⟨fun h ξ ↦ ?_, fun h k ↦ ?_⟩
    · rw [tFftReal_def, tFft_entry]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [h k]
    · rw [← tIfftReal_tFftReal S, tIfftReal_def, tRe_apply, tIfft_entry]
      have hsum : ∑ ξ : Fin p, ZMod.stdAddChar (ZMod.finEquiv p ξ * ZMod.finEquiv p k) *
          tFftReal S ξ (iL j) (iR j) = 0 :=
        Finset.sum_eq_zero fun ξ _ ↦ by rw [h ξ, mul_zero]
      rw [hsum, mul_zero, Complex.zero_re]
  have hfreq_iff : ∀ (ξ : Fin p) (j : Fin (min m n)),
      tFftReal S ξ (iL j) (iR j) ≠ 0 ↔ (j : ℕ) < (tFftReal X ξ).rank := by
    intro ξ j
    have hX_rk : (tFftReal X ξ).rank = (tFftReal S ξ).rank := by
      have hU_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hSVD.1.1 ξ
      have hV_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hSVD.1.2.2.1 ξ
      have hX_eq : tFftReal X ξ = tFftReal U ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ := by
        rw [hSVD.1.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
      have hU_inv : (tFftReal U ξ)ᴴ * tFftReal U ξ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
      refine le_antisymm ?_ ?_
      · rw [hX_eq]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · have hS_eq : tFftReal S ξ = (tFftReal U ξ)ᴴ * tFftReal X ξ * tFftReal V ξ := by
          have hV_inv' : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV_mem
          rw [hX_eq]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((tFftReal U ξ)ᴴ), hU_inv, Matrix.one_mul, hV_inv',
            Matrix.mul_one]
        rw [hS_eq]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hS_rk : (tFftReal S ξ).rank =
        Finset.card
          (Finset.univ.filter fun r : Fin (min m n) ↦ tFftReal S ξ (iL r) (iR r) ≠ 0) := by
      let f : Fin (min m n) → Fin m → ℂ :=
        fun r ↦ Pi.single (iL r) (tFftReal S ξ (iL r) (iR r))
      have hrange : LinearMap.range (tFftReal S ξ).mulVecLin =
          Submodule.span ℂ (Set.range f) := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          have hv : (tFftReal S ξ).mulVec v =
              ∑ r : Fin (min m n), v (iR r) • f r := by
            ext i
            simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, f, Pi.single_apply,
              smul_eq_mul, mul_ite, mul_zero]
            by_cases him : (i : ℕ) < min m n
            · let r₀ : Fin (min m n) := ⟨i, him⟩
              have hiL : iL r₀ = i := Fin.ext rfl
              rw [Finset.sum_eq_single (iR r₀), Finset.sum_eq_single r₀]
              · simp [hiL, mul_comm]
              · intro r _ hr
                have hne : iL r ≠ i :=
                  fun h ↦ hr (Fin.ext (by simpa [iL] using congrArg Fin.val h))
                simp [hne.symm]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
              · intro c _ hc
                have hne : (i : ℕ) ≠ (c : ℕ) :=
                  fun h ↦ hc (Fin.ext (by simpa [iR] using h.symm))
                rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i c hne, zero_mul]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
              · intro r _
                have hne : iL r ≠ i := fun h ↦ him (h ▸ r.isLt)
                simp [hne.symm]
              · intro c _
                rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i c (by omega), zero_mul]
          rw [mulVecLin_apply, hv]
          exact Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          refine ⟨Pi.single (iR r) 1, ?_⟩
          ext i
          simp only [mulVecLin_apply, mulVec_single_one, f, Pi.single_apply]
          by_cases hi : i = iL r
          · subst hi; simp
          · have hne : (i : ℕ) ≠ (iR r : ℕ) := fun h ↦ hi (Fin.ext h)
            simp [hi, isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i (iR r) hne]
      rw [← Matrix.finrank_range_mulVecLin, hrange]
      let s := Finset.univ.filter fun r : Fin (min m n) ↦ tFftReal S ξ (iL r) (iR r) ≠ 0
      have hspan_s : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (f '' (s : Set _)) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          by_cases hr : tFftReal S ξ (iL r) (iR r) = 0
          · have hf0 : f r = 0 := by ext i; simp [f, hr]
            rw [hf0]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
        · exact Submodule.span_mono (Set.image_subset_range _ _)
      rw [hspan_s]
      have hli : LinearIndependent ℂ (fun r : s ↦ f r.val) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc r
        have hcoord := congrFun hc (iL r.val)
        simp only [Finset.sum_apply, Pi.smul_apply, f, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_zero] at hcoord
        rw [Finset.sum_eq_single r] at hcoord
        · simp only [↓reduceIte] at hcoord
          exact (mul_eq_zero.mp hcoord).resolve_right (Finset.mem_filter.mp r.property).2
        · intro r' _ hr'
          have hne : iL r'.val ≠ iL r.val := fun h ↦ hr' (Subtype.ext (Fin.castLE_injective _ h))
          simp [hne.symm]
        · exact fun h ↦ absurd (Finset.mem_univ r) h
      have hset_eq : (f '' (s : Set (Fin (min m n)))) = Set.range (fun r : s ↦ f r.val) := by
        ext y; simp [s]
      rw [hset_eq, finrank_span_eq_card hli, Fintype.card_coe]
    rw [hX_rk, hS_rk]
    let s := Finset.univ.filter fun r : Fin (min m n) ↦ tFftReal S ξ (iL r) (iR r) ≠ 0
    have hdown : ∀ r₁ r₂ : Fin (min m n), r₁ ≤ r₂ → r₂ ∈ s → r₁ ∈ s := by
      intro r₁ r₂ hle hr₂
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂ ⊢
      intro hzero
      have hre0 : (tFftReal S ξ (iL r₁) (iR r₁)).re = 0 := by simp [hzero]
      have hanti := hSVD.2.2 ξ hle
      have hnn := (hSVD.2.1 ξ r₂).1
      have him := (hSVD.2.1 ξ r₂).2
      have hre2 : (tFftReal S ξ (iL r₂) (iR r₂)).re = 0 := by linarith
      exact hr₂ (Complex.ext hre2 him)
    have hs_eq : s = Finset.univ.filter (fun r : Fin (min m n) ↦ (r : ℕ) < s.card) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hr ↦ ?_, fun hlt ↦ ?_⟩
      · have hsub : Finset.univ.filter (fun r' : Fin (min m n) ↦ r' ≤ r) ⊆ s := fun r' hr' ↦
          hdown r' r (Finset.mem_filter.mp hr').2 hr
        have hcard_le := Finset.card_le_card hsub
        have hcard_Iic : (Finset.univ.filter (fun r' : Fin (min m n) ↦ r' ≤ r)).card =
            (r : ℕ) + 1 := by
          rw [show (Finset.univ.filter fun r' : Fin (min m n) ↦ r' ≤ r) = Finset.Iic r by
            ext x; simp]
          rw [Fin.card_Iic]
        omega
      · by_contra hrs
        have hsub : s ⊆ Finset.univ.filter (fun r' : Fin (min m n) ↦ (r' : ℕ) < (r : ℕ)) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hge
          exact hrs (hdown r r' (Fin.le_def.mpr (not_lt.mp hge)) hr')
        have hcard_le := Finset.card_le_card hsub
        rw [Fin.card_filter_val_lt] at hcard_le
        omega
    refine ⟨fun hj ↦ ?_, fun hlt ↦ ?_⟩
    · have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hs_eq, Finset.mem_filter] at hj_mem
      exact hj_mem.2
    · have hj_mem : j ∈ Finset.univ.filter (fun r : Fin (min m n) ↦ (r : ℕ) < s.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [← hs_eq, Finset.mem_filter] at hj_mem
      exact hj_mem.2
  have hfilter : (Finset.univ.filter fun j : Fin (min m n) ↦
      ∃ k : Fin p, S k (iL j) (iR j) ≠ 0) =
      Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < tubalRank X) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htube_iff, hfreq_iff]
    rw [tubalRank_def]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ lt_of_lt_of_le hξ
      (Finset.le_sup (f := fun ξ : Fin p ↦ (tFftReal X ξ).rank) (Finset.mem_univ ξ)),
      fun hlt ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hsup : (Finset.univ.sup fun ξ : Fin p ↦ (tFftReal X ξ).rank) ≤ (j : ℕ) :=
      Finset.sup_le fun ξ _ ↦ hnone ξ
    exact Nat.not_lt_of_ge hsup hlt
  rw [hfilter, Fin.card_filter_val_lt, min_eq_right (tubalRank_le_min X)]

/-- The rank-`R` truncated T-SVD approximant `tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)`
has tubal rank at most `R`. -/
theorem tubalRank_tMul_tTruncateFDiag_le {m n p : ℕ} [NeZero p]
    (U : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (S : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (V : Fin p → Matrix (Fin n) (Fin n) ℝ) (R : ℕ) :
    tubalRank (tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)) ≤ R := by
  refine (tubalRank_tMul_le _ _).trans ((min_le_left _ _).trans ?_)
  refine (tubalRank_tMul_le _ _).trans ((min_le_right _ _).trans ?_)
  rw [tubalRank_le_iff]
  intro ξ
  let S_R := tFftReal (tTruncateFDiag S R) ξ
  have hS_R : ∀ (i : Fin m) (j : Fin n), ¬ ((i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R) → S_R i j = 0 := by
    intro i j hij
    dsimp only [S_R]
    rw [tFftReal_def, tFft_entry]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hij]
  let idx := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < R
  have hrange : LinearMap.range S_R.mulVecLin ≤
      Submodule.span ℂ (Set.image (fun j : Fin n ↦ S_R.col j) (idx : Set (Fin n))) := by
    rintro _ ⟨v, rfl⟩
    have hv : S_R.mulVec v = ∑ j ∈ idx, v j • S_R.col j := by
      ext i
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
        smul_eq_mul]
      dsimp only [idx]
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n ↦ (j : ℕ) < R) Finset.univ)]
      · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · intro j _ hj
        have hnot : ¬ ((i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          omega
        rw [hS_R i j hnot, zero_mul]
    rw [mulVecLin_apply, hv]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  calc S_R.rank = Module.finrank ℂ (LinearMap.range S_R.mulVecLin) :=
        (Matrix.finrank_range_mulVecLin S_R).symm
    _ ≤ Module.finrank ℂ (Submodule.span ℂ
          (Set.image (fun j : Fin n ↦ S_R.col j) (idx : Set (Fin n)))) :=
        Submodule.finrank_mono hrange
    _ ≤ (Set.image (fun j : Fin n ↦ S_R.col j) (idx : Set (Fin n))).ncard :=
        finrank_span_le_ncard _ (Set.toFinite _)
    _ ≤ (idx : Set (Fin n)).ncard := Set.ncard_image_le
    _ = idx.card := Set.ncard_coe_finset idx
    _ ≤ R := by rw [Fin.card_filter_val_lt]; exact min_le_right n R

/-- **Exact Frobenius tail error of truncated T-SVD**: for any ordered full T-SVD
`IsOrderedFullTSVD X U S V` and truncation rank `R : ℕ`, setting
`X_R := tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)`, the squared Frobenius error equals the
sum of squared discarded singular-value tubes. -/
theorem tEckartYoung_eq {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {S : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hSVD : IsOrderedFullTSVD X U S V) (R : ℕ) :
    let X_R := tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)
    tFrobNormSq (X - X_R) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ R ≤ (j : ℕ)),
        ∑ k : Fin p,
          (S k (Fin.castLE (Nat.min_le_left m n) j)
            (Fin.castLE (Nat.min_le_right m n) j)) ^ 2 := by
  intro X_R
  have hdiff : X - X_R = tMul (tMul U (S - tTruncateFDiag S R)) (tTranspose V) := by
    dsimp [X_R]
    conv_lhs => rw [hSVD.1.2.2.2]
    rw [← sub_tMul, ← tMul_sub]
  have hU_orth : IsTOrthonormalCols U := hSVD.1.1.isTOrthonormalCols
  have hV_orth : IsTOrthonormalCols V := hSVD.1.2.2.1.isTOrthonormalCols
  have hnorm_eq : tFrobNormSq (X - X_R) = tFrobNormSq (S - tTruncateFDiag S R) := by
    rw [hdiff, ← tFrobNormSq_tTranspose (tMul (tMul U (S - tTruncateFDiag S R)) (tTranspose V)),
      tTranspose_tMul, tTranspose_tTranspose, hV_orth.tFrobNormSq_tMul, tFrobNormSq_tTranspose,
      hU_orth.tFrobNormSq_tMul]
  rw [hnorm_eq, tFrobNormSq_def, tFrobInner_def]
  simp only [Pi.sub_apply, Matrix.sub_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : ∀ i : Fin m,
      (∑ j : Fin n, (S k i j - tTruncateFDiag S R k i j) * (S k i j - tTruncateFDiag S R k i j)) =
      if h : (i : ℕ) < min m n ∧ R ≤ (i : ℕ) then
        S k i ⟨i, lt_of_lt_of_le h.1 (Nat.min_le_right m n)⟩ ^ 2
      else 0 := by
    intro i
    by_cases him : (i : ℕ) < min m n ∧ R ≤ (i : ℕ)
    · rw [dite_eq_left him]
      let j₀ : Fin n := ⟨i, lt_of_lt_of_le him.1 (Nat.min_le_right m n)⟩
      rw [Finset.sum_eq_single j₀]
      · have hnot : ¬ ((i : ℕ) = (j₀ : ℕ) ∧ (i : ℕ) < R) := by simp [j₀]; omega
        rw [tTruncateFDiag_apply, ite_eq_right hnot, sub_zero, sq]
      · intro j _ hj
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simpa [j₀] using h.symm))
        rw [isFDiagonal_iff.mp hSVD.1.2.1 k i j hne]
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h
    · rw [dite_eq_right him]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hltR : (i : ℕ) < R := by
          have hmin : (i : ℕ) < min m n := lt_min i.isLt (hij ▸ j.isLt)
          omega
        rw [tTruncateFDiag_apply, ite_eq_left ⟨hij, hltR⟩, sub_self, mul_zero]
      · rw [isFDiagonal_iff.mp hSVD.1.2.1 k i j hij]
        simp [hij]
  simp_rw [hrow]
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE (Nat.min_le_left m n) j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective _ h
  · intro i _ hne
    have hcond : (i : ℕ) < min m n ∧ R ≤ (i : ℕ) := by
      by_contra hnot
      rw [dite_eq_right hnot] at hne
      exact hne rfl
    exact ⟨⟨i, hcond.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩,
      fun h0 ↦ by
        simp only [hcond] at hne
        exact hne h0,
      Fin.ext rfl⟩
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hcond : (j : ℕ) < min m n ∧ R ≤ (j : ℕ) := ⟨j.isLt, hj⟩
    simp only [Fin.val_castLE, hcond]
    rfl

/-- **Tensor Mirsky–Eckart–Young best tubal-rank-`R` approximation theorem**: for any ordered
full T-SVD `IsOrderedFullTSVD X U S V` and truncation rank `R : ℕ`, the truncated T-SVD
approximant `X_R := tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)` minimizes
`tFrobNormSq (X - Y)` over all real tensors `Y` with `tubalRank Y ≤ R`. -/
theorem tEckartYoung_le {m n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {U : Fin p → Matrix (Fin m) (Fin m) ℝ}
    {S : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {V : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hSVD : IsOrderedFullTSVD X U S V) (R : ℕ)
    {Y : Fin p → Matrix (Fin m) (Fin n) ℝ} (hY : tubalRank Y ≤ R) :
    let X_R := tMul (tMul U (tTruncateFDiag S R)) (tTranspose V)
    tFrobNormSq (X - X_R) ≤ tFrobNormSq (X - Y) := by
  open scoped Matrix.Norms.Frobenius in
  intro X_R
  have hdiff : X - X_R = tMul (tMul U (S - tTruncateFDiag S R)) (tTranspose V) := by
    dsimp [X_R]
    conv_lhs => rw [hSVD.1.2.2.2]
    rw [← sub_tMul, ← tMul_sub]
  have hU_orth : IsTOrthonormalCols U := hSVD.1.1.isTOrthonormalCols
  have hV_orth : IsTOrthonormalCols V := hSVD.1.2.2.1.isTOrthonormalCols
  have hXR_frob : tFrobNormSq (X - X_R) =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ R ≤ (j : ℕ)),
          ((tFftReal X ξ).toEuclideanLin.singularValues j) ^ 2 := by
    have hnorm_eq : tFrobNormSq (X - X_R) = tFrobNormSq (S - tTruncateFDiag S R) := by
      rw [hdiff, ← tFrobNormSq_tTranspose (tMul (tMul U (S - tTruncateFDiag S R)) (tTranspose V)),
        tTranspose_tMul, tTranspose_tTranspose, hV_orth.tFrobNormSq_tMul, tFrobNormSq_tTranspose,
        hU_orth.tFrobNormSq_tMul]
    rw [hnorm_eq, tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [frobenius_norm_sq_eq_sum_normSq, tFftReal_sub]
    simp only [Pi.sub_apply, Matrix.sub_apply]
    let iL := Fin.castLE (Nat.min_le_left m n)
    let iR := Fin.castLE (Nat.min_le_right m n)
    have hrow : ∀ i : Fin m,
        (∑ j : Fin n, Complex.normSq (tFftReal S ξ i j - tFftReal (tTruncateFDiag S R) ξ i j)) =
        if h : (i : ℕ) < min m n ∧ R ≤ (i : ℕ) then
          ((tFftReal X ξ).toEuclideanLin.singularValues i) ^ 2
        else 0 := by
      intro i
      by_cases him : (i : ℕ) < min m n ∧ R ≤ (i : ℕ)
      · rw [dite_eq_left him]
        let j₀ : Fin n := ⟨i, lt_of_lt_of_le him.1 (Nat.min_le_right m n)⟩
        rw [Finset.sum_eq_single j₀]
        · have htr0 : tFftReal (tTruncateFDiag S R) ξ i j₀ = 0 := by
            rw [tFftReal_def, tFft_entry]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hnot : ¬ ((i : ℕ) = (j₀ : ℕ) ∧ (i : ℕ) < R) := by simp [j₀]; omega
            rw [tComplexOfReal_apply, tTruncateFDiag_apply, ite_eq_right hnot, Complex.ofReal_zero,
              mul_zero]
          rw [htr0, sub_zero]
          let r₀ : Fin (min m n) := ⟨i, him.1⟩
          have hr₀_L : iL r₀ = i := Fin.ext rfl
          have hr₀_R : iR r₀ = j₀ := Fin.ext rfl
          have hσ := hSVD.fourier_singularValue_eq ξ r₀
          have him0 := (hSVD.2.1 ξ r₀).2
          rw [← hr₀_L, ← hr₀_R, Complex.normSq_apply, him0, mul_zero, add_zero, ← sq, hσ]
          rfl
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simpa [j₀] using h.symm))
          rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i j hne,
            isFDiagonal_iff_tFftReal.mp (isFDiagonal_tTruncateFDiag S R) ξ i j hne,
            sub_zero, Complex.normSq_zero]
        · exact fun h ↦ absurd (Finset.mem_univ j₀) h
      · rw [dite_eq_right him]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hltR : (i : ℕ) < R := by
            have hmin : (i : ℕ) < min m n := lt_min i.isLt (hij ▸ j.isLt)
            omega
          have htr_eq : tFftReal (tTruncateFDiag S R) ξ i j = tFftReal S ξ i j := by
            rw [tFftReal_def, tFftReal_def, tFft_entry, tFft_entry]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [tComplexOfReal_apply, tComplexOfReal_apply, tTruncateFDiag_apply,
              ite_eq_left ⟨hij, hltR⟩]
          rw [htr_eq, sub_self, Complex.normSq_zero]
        · rw [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i j hij,
            isFDiagonal_iff_tFftReal.mp (isFDiagonal_tTruncateFDiag S R) ξ i j hij,
            sub_zero, Complex.normSq_zero]
    simp_rw [hrow]
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ iL j) ?_ ?_ ?_ ?_
    · intro j hj _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcond : (j : ℕ) < min m n ∧ R ≤ (j : ℕ) := ⟨j.isLt, hj⟩
      simp [iL]
    · intro _ _ _ _ _ _ h
      exact Fin.castLE_injective _ h
    · intro i _ hne
      have hcond : (i : ℕ) < min m n ∧ R ≤ (i : ℕ) := by
        by_contra hnot
        rw [dite_eq_right hnot] at hne
        exact hne rfl
      exact ⟨⟨i, hcond.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩,
        fun h0 ↦ hne (by simp [hcond, h0]), Fin.ext rfl⟩
    · intro j hj _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcond : (j : ℕ) < min m n ∧ R ≤ (j : ℕ) := ⟨j.isLt, hj⟩
      simp [iL, hcond]
  rw [hXR_frob, tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal (X - Y)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hYξ : (tFftReal Y ξ).rank ≤ R := (rank_tFftReal_le_tubalRank Y ξ).trans hY
  have hmirsky := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (tFftReal X ξ) hYξ
  rw [tFftReal_sub]
  refine le_trans (le_of_eq ?_) hmirsky
  let e : Fin (min m n) ≃ Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) :=
    (Fin.castOrderIso (by simp [Nat.min_comm])).toEquiv
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    simpa [e] using hj
  · intro j _
    simp [e]

end TSVDAndTubalRank

/-! ### 2. Concrete `2 × 2 × 2` (`p = 2`) T-PSD / Eckart–Young witness -/

section Witnesses

/-- **T-PSD f-diagonal square-root and tubal-rank-`1` Eckart–Young witness on
`Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`p = 2`)**: for `M 0 = diag(5, 1)` and `M 1 = diag(4, 1)`,
`IsTPSD M`, `tubalRank M = 2`, `tMul (tSqrtFDiag M) (tSqrtFDiag M) = M`, and truncating to tubal
rank `1` incurs exact squared Frobenius error `2 < 43 = tFrobNormSq M`. -/
theorem exists_isTPSD_tSqrtFDiag_tEckartYoung_fin_two :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      M 0 = diagonal ![5, 1] ∧ M 1 = diagonal ![4, 1] ∧
      IsTPSD M ∧ tubalRank M = 2 ∧
      tMul (tSqrtFDiag M) (tSqrtFDiag M) = M ∧
      tFrobNormSq (M - tTruncateFDiag M 1) = 2 ∧
      tFrobNormSq M = 43 := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then diagonal ![5, 1] else diagonal ![4, 1]
  have hM0 : M 0 = diagonal ![5, 1] := rfl
  have hM1 : M 1 = diagonal ![4, 1] := rfl
  have hM_diag : IsFDiagonal M := by
    intro k i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hij <;> simp [M]
  have hfft0 : tFftReal M 0 = diagonal ![(9 : ℂ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tFftReal_def, tFft_entry, Fin.sum_univ_two, M] <;> norm_num
  have hfft1 : tFftReal M 1 = diagonal ![(1 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tFftReal_def, tFft_entry, Fin.sum_univ_two, M, stdAddChar_zmod_two_one]; norm_num
  have hPSD : IsTPSD M := by
    rw [isTPSD_iff_tFftReal_posSemidef]
    intro ξ
    fin_cases ξ
    · change (tFftReal M 0).PosSemidef
      rw [hfft0, posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
      simp only [dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
      have h0 : 0 ≤ star (v 0) * (9 * v 0) := by
        rw [show star (v 0) * (9 * v 0) = (9 : ℂ) * (star (v 0) * v 0) by ring]
        exact mul_nonneg (by norm_num) (star_mul_self_nonneg _)
      have h1 : 0 ≤ star (v 1) * (2 * v 1) := by
        rw [show star (v 1) * (2 * v 1) = (2 : ℂ) * (star (v 1) * v 1) by ring]
        exact mul_nonneg (by norm_num) (star_mul_self_nonneg _)
      exact add_nonneg h0 h1
    · change (tFftReal M 1).PosSemidef
      rw [hfft1, posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
      simp only [dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul]
      simp only [mul_zero, add_zero]
      exact star_mul_self_nonneg (v 0)
  have hrk : tubalRank M = 2 := by
    rw [tubalRank_def]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.sup_insert, Finset.sup_singleton, hfft0, hfft1]
    have hr0 : (diagonal ![(9 : ℂ), 2]).rank = 2 := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
      norm_num
    have hr1 : (diagonal ![(1 : ℂ), 0]).rank = 1 := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
      norm_num
    rw [hr0, hr1]
    decide
  have htrunc : tFrobNormSq (M - tTruncateFDiag M 1) = 2 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, M]
    norm_num
  have hfrob : tFrobNormSq M = 43 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, M]
    norm_num
  exact ⟨M, hM0, hM1, hPSD, hrk, tSqrtFDiag_tMul_tSqrtFDiag hM_diag hPSD, htrunc, hfrob⟩

end Witnesses

end Matrix
