/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.BlockSparse
public import PaperLib.Analysis.Matrix.Loewner.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Block-Diagonal Majorization, Weyl Monotonicity, and Block-Inverse Inequalities

For matrices over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$), this module develops:

1. **Main block-diagonal extraction (`Matrix.diagSigmaBlock`)**: for a dependent block-partitioned
   matrix `C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜`, `diagSigmaBlock C` is the direct sum of
   its diagonal blocks `Matrix.sigmaBlock C k k`, with trace, Hermiticity, positive definiteness,
   determinant, and inverse API.
2. **Ky Fan block-diagonal majorization
   (`Matrix.IsHermitian.eigenvalues₀_diagSigmaBlock_majorizedBy`)**:
   the decreasing eigenvalues of `diagSigmaBlock C` are majorized by those of `C`.
3. **Weyl Loewner monotonicity (`Matrix.IsHermitian.eigenvalues₀_le_of_le`)**: for Hermitian
   matrices `A ≤ B`, every sorted eigenvalue satisfies `λ_i(A) ≤ λ_i(B)`.
4. **Principal submatrix inverse Loewner bound (`Matrix.PosDef.inv_submatrix_le_submatrix_inv`,
   `Matrix.PosSemidef.inv_submatrix_le_submatrix_inv`,
   `Matrix.PosDef.inv_sigmaBlock_le_sigmaBlock_inv`)**:
   for positive semidefinite `A` with invertible `A`, `[A]⁻¹ ≤ [A⁻¹]` for every principal
   submatrix `[A]`.
5. **Choi's block-inverse determinant inequality
   (`Matrix.PosDef.prod_det_sum_inv_sigmaBlock_le_det_sum_inv`)**:
   for positive definite `A₁, ..., Aₘ`,
   `∏ k, det (∑ i, (sigmaBlock (A i) k k)⁻¹) ≤ det (∑ i, (A i)⁻¹)`.
6. **Non-vacuity and sharpness witnesses**: concrete `Fin 2 × Fin 2` witnesses.

## Main declarations

* `Matrix.diagSigmaBlock`, `Matrix.diagSigmaBlock_def`, `Matrix.diagSigmaBlock_apply`,
  `Matrix.trace_diagSigmaBlock`, `Matrix.IsHermitian.diagSigmaBlock`,
  `Matrix.PosDef.diagSigmaBlock`, `Matrix.det_diagSigmaBlock`, `Matrix.diagSigmaBlock_inv`.
* `Matrix.IsHermitian.eigenvalues₀_diagSigmaBlock_majorizedBy`,
  `Matrix.IsHermitian.eigenvalues₀_le_of_le`.
* `Matrix.PosDef.inv_toBlocks₁₁_le`, `Matrix.PosDef.inv_submatrix_le_submatrix_inv`,
  `Matrix.PosSemidef.inv_submatrix_le_submatrix_inv`,
  `Matrix.PosDef.inv_sigmaBlock_le_sigmaBlock_inv`.
* `Matrix.PosDef.prod_det_sum_inv_sigmaBlock_le_det_sum_inv`.

## References

* Tin-Yau Tam, Pingping Zhang, *Weak log majorization and determinantal inequalities*,
  arXiv:1611.05108 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Main Block-Diagonal Extraction -/

section BlockDiagPart

variable {ι 𝕜 : Type*} {α : ι → Type*}

/-- The main block-diagonal part `Diag C = ⨁ k, C_{k, k}` of a dependent block-partitioned
matrix `C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜`. -/
@[expose] def diagSigmaBlock [DecidableEq ι] [Zero 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) :
    Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 :=
  Matrix.blockDiagonal' (fun k ↦ Matrix.sigmaBlock C k k)

theorem diagSigmaBlock_def [DecidableEq ι] [Zero 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) :
    diagSigmaBlock C = Matrix.blockDiagonal' (fun k ↦ Matrix.sigmaBlock C k k) := rfl

@[simp, grind =]
theorem diagSigmaBlock_apply [DecidableEq ι] [Zero 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) (p q : Σ k : ι, α k) :
    diagSigmaBlock C p q = if h : p.1 = q.1 then C p ⟨p.1, h ▸ q.2⟩ else 0 := by
  rcases p with ⟨k, i⟩
  rcases q with ⟨l, j⟩
  rw [diagSigmaBlock_def, blockDiagonal'_apply]
  by_cases h : k = l
  · subst h; simp
  · simp [h]

@[simp, grind =]
theorem sigmaBlock_diagSigmaBlock_self [DecidableEq ι] [Zero 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) (k : ι) :
    sigmaBlock (diagSigmaBlock C) k k = sigmaBlock C k k := by
  ext i j; simp

@[simp, grind =]
theorem sigmaBlock_diagSigmaBlock_of_ne [DecidableEq ι] [Zero 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) {k l : ι} (hkl : k ≠ l) :
    sigmaBlock (diagSigmaBlock C) k l = 0 := by
  ext i j; simp [hkl]

theorem trace_diagSigmaBlock [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [AddCommMonoid 𝕜]
    (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) :
    (diagSigmaBlock C).trace = C.trace := by
  simp only [Matrix.trace, Matrix.diag, diagSigmaBlock_apply, ↓reduceDIte]

theorem IsHermitian.sigmaBlock {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} [Star 𝕜]
    (hC : C.IsHermitian) (k : ι) : (Matrix.sigmaBlock C k k).IsHermitian := by
  ext i j; simpa using hC.apply ⟨k, i⟩ ⟨k, j⟩

theorem IsHermitian.diagSigmaBlock {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜}
    [DecidableEq ι] [AddCommMonoid 𝕜] [StarAddMonoid 𝕜] (hC : C.IsHermitian) :
    (Matrix.diagSigmaBlock C).IsHermitian := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [conjTranspose_apply, diagSigmaBlock_apply]
  by_cases h : k = l
  · subst h; simpa using hC.apply ⟨k, i⟩ ⟨k, j⟩
  · have h' : l ≠ k := fun e ↦ h e.symm
    simp [h, h']

theorem PosDef.sigmaBlock [RCLike 𝕜]
    {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef) (k : ι) :
    (Matrix.sigmaBlock C k k).PosDef :=
  hC.submatrix (fun i j hij ↦ by simpa using hij)

theorem posDef_blockDiagonal'_iff_posDef [RCLike 𝕜] [Finite ι] [DecidableEq ι] [∀ k, Finite (α k)]
    (D : ∀ k : ι, Matrix (α k) (α k) 𝕜) :
    (Matrix.blockDiagonal' D).PosDef ↔ ∀ k : ι, (D k).PosDef := by
  let := Fintype.ofFinite ι
  let := fun k ↦ Fintype.ofFinite (α k)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp_rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hherm, hpos⟩ k ↦ ⟨?_, fun x hx ↦ ?_⟩, fun h ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · ext i j; simpa using hherm.apply ⟨k, i⟩ ⟨k, j⟩
  · let y : (Σ l : ι, α l) → 𝕜 := fun ⟨l, i⟩ ↦ if hl : l = k then x (hl ▸ i) else 0
    have hy : y ≠ 0 := by
      intro h0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have h0i := congrFun h0 ⟨k, i₀⟩
      simp only [y, ↓reduceDIte] at h0i
      exact hi₀ h0i
    have hquad : star y ⬝ᵥ Matrix.blockDiagonal' D *ᵥ y = star x ⬝ᵥ D k *ᵥ x := by
      simp only [dotProduct, mulVec, blockDiagonal'_apply, Fintype.sum_sigma, y]
      rw [Finset.sum_eq_single k
        (fun l _ hlk ↦ Finset.sum_eq_zero fun i _ ↦ by
          by_cases h : l = k
          · exact absurd h hlk
          · simp [h])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      · simp
      · rw [Finset.sum_eq_single k
          (fun l _ hlk ↦ Finset.sum_eq_zero fun j _ ↦ by
            by_cases h : k = l
            · exact absurd h.symm hlk
            · simp [h])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
    simpa [hquad] using hpos hy
  · ext ⟨k, i⟩ ⟨l, j⟩
    simp only [conjTranspose_apply, blockDiagonal'_apply]
    by_cases hkl : k = l
    · subst hkl; simpa using (h k).1.apply i j
    · have hlk : l ≠ k := fun e ↦ hkl e.symm
      simp [hkl, hlk]
  · have hsum : star x ⬝ᵥ Matrix.blockDiagonal' D *ᵥ x =
        ∑ k : ι, star (fun i : α k ↦ x ⟨k, i⟩) ⬝ᵥ (D k) *ᵥ (fun i : α k ↦ x ⟨k, i⟩) := by
      simp only [dotProduct, mulVec, blockDiagonal'_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single k
        (fun l _ hlk ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases h : k = l
          · exact absurd h.symm hlk
          · simp [h])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum]
    obtain ⟨⟨k₀, i₀⟩, hk₀⟩ := Function.ne_iff.mp hx
    have hk₀_ne : (fun i : α k₀ ↦ x ⟨k₀, i⟩) ≠ 0 := fun h0 ↦ hk₀ (congrFun h0 i₀)
    exact Finset.sum_pos'
      (fun k _ ↦ (PosSemidef.of_dotProduct_mulVec_nonneg (h k).1
        (fun y ↦ (by
          by_cases hy : y = 0
          · subst hy; simp
          · exact ((h k).2 hy).le))).dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, (h k₀).2 hk₀_ne⟩

theorem PosDef.diagSigmaBlock [RCLike 𝕜] [Finite ι] [DecidableEq ι] [∀ k, Finite (α k)]
    {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef) :
    (Matrix.diagSigmaBlock C).PosDef :=
  (posDef_blockDiagonal'_iff_posDef _).mpr fun k ↦ hC.sigmaBlock k

theorem det_diagSigmaBlock [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    [CommRing 𝕜] (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) :
    (Matrix.diagSigmaBlock C).det = ∏ k : ι, (Matrix.sigmaBlock C k k).det :=
  Matrix.det_blockDiagonal' _

theorem diagSigmaBlock_inv [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    [CommRing 𝕜] (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜)
    (hU : ∀ k : ι, IsUnit (Matrix.sigmaBlock C k k)) :
    (Matrix.diagSigmaBlock C)⁻¹ = Matrix.blockDiagonal' (fun k ↦ (Matrix.sigmaBlock C k k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  calc (Matrix.diagSigmaBlock C) * Matrix.blockDiagonal' (fun k ↦ (Matrix.sigmaBlock C k k)⁻¹)
      = Matrix.blockDiagonal' (fun k ↦ Matrix.sigmaBlock C k k * (Matrix.sigmaBlock C k k)⁻¹) :=
        (Matrix.blockDiagonal'_mul _ _).symm
    _ = Matrix.blockDiagonal' (fun _ ↦ 1) := by
        congr 1; ext1 k
        exact Matrix.mul_nonsing_inv _ ((hU k).map Matrix.detMonoidHom)
    _ = 1 := Matrix.blockDiagonal'_one

theorem PosDef.diagSigmaBlock_inv [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef) :
    (Matrix.diagSigmaBlock C)⁻¹ = Matrix.blockDiagonal' (fun k ↦ (Matrix.sigmaBlock C k k)⁻¹) :=
  Matrix.diagSigmaBlock_inv C fun k ↦ (hC.sigmaBlock k).isUnit

end BlockDiagPart

/-! ### 2. Ky Fan Block-Diagonal Majorization and Weyl Monotonicity -/

section BlockSpectral

variable {𝕜 : Type*} [RCLike 𝕜]

private def sigmaMkEmb {ι : Type*} (α : ι → Type*) (k : ι) : α k ↪ Σ l : ι, α l :=
  ⟨Sigma.mk k, fun _ _ h ↦ by injection h⟩

private lemma not_mem_range_sigmaMkEmb {ι : Type*} (α : ι → Type*) {k l : ι} (hkl : k ≠ l)
    (j : α k) : (⟨k, j⟩ : Σ r, α r) ∉ Set.range (sigmaMkEmb α l) := by
  rintro ⟨a, ha⟩
  exact hkl (congrArg Sigma.fst ha).symm

private noncomputable def sigmaBlockEmbed {ι : Type*} (α : ι → Type*)
    [Fintype ι] [∀ l, Fintype (α l)] (k : ι) :
    EuclideanSpace 𝕜 (α k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Σ l : ι, α l) :=
  LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (sigmaMkEmb α k)

private lemma inner_sigmaBlockEmbed_of_ne {ι : Type*} (α : ι → Type*)
    [Fintype ι] [∀ l, Fintype (α l)] {k l : ι} (hkl : k ≠ l)
    (x : EuclideanSpace 𝕜 (α k)) (y : EuclideanSpace 𝕜 (α l)) :
    ⟪sigmaBlockEmbed (𝕜 := 𝕜) α k x, sigmaBlockEmbed (𝕜 := 𝕜) α l y⟫_𝕜 = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, sigmaBlockEmbed]
  refine Finset.sum_eq_zero fun ⟨m, j⟩ _ ↦ ?_
  by_cases hmk : m = k
  · subst hmk
    simp [LinearIsometry.piLpExtendByZero_apply_eq_zero (not_mem_range_sigmaMkEmb α hkl j)]
  · simp [LinearIsometry.piLpExtendByZero_apply_eq_zero (not_mem_range_sigmaMkEmb α hmk j)]

private lemma inner_toEuclideanLin_sigmaBlockEmbed {ι : Type*} [DecidableEq ι] (α : ι → Type*)
    [Fintype ι] [∀ l, Fintype (α l)] [∀ l, DecidableEq (α l)]
    (C : Matrix (Σ l : ι, α l) (Σ l : ι, α l) 𝕜) (k : ι)
    (x : EuclideanSpace 𝕜 (α k)) :
    ⟪C.toEuclideanLin (sigmaBlockEmbed (𝕜 := 𝕜) α k x), sigmaBlockEmbed (𝕜 := 𝕜) α k x⟫_𝕜 =
      ⟪(Matrix.sigmaBlock C k k).toEuclideanLin x, x⟫_𝕜 :=
  Matrix.inner_toEuclideanLin_piLpExtendByZero C (sigmaMkEmb α k) x

/-- **Ky Fan block-diagonal majorization**: for any Hermitian matrix `C` partitioned into blocks
`Σ k : ι, α k`, the decreasing eigenvalues of `diagSigmaBlock C` are majorized by those of `C`. -/
theorem IsHermitian.eigenvalues₀_diagSigmaBlock_majorizedBy
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*) [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜}
    (hC : C.IsHermitian) :
    TauCeti.MajorizedBy hC.diagSigmaBlock.eigenvalues₀ hC.eigenvalues₀ := by
  let hBD : (Matrix.diagSigmaBlock C).IsHermitian := hC.diagSigmaBlock
  change TauCeti.MajorizedBy hBD.eigenvalues₀ hC.eigenvalues₀
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  set N := Fintype.card (Σ k : ι, α k)
  have hsum : ∑ i : Fin N, hBD.eigenvalues₀ i = ∑ i : Fin N, hC.eigenvalues₀ i := by
    have htr : ∀ {M : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hM : M.IsHermitian),
        ∑ i : Fin N, hM.eigenvalues₀ i = RCLike.re M.trace := fun hM ↦ by
      rw [hM.trace_eq_sum_eigenvalues, map_sum]
      simp only [RCLike.ofReal_re]
      exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin N)) _ _
        fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm)
    rw [htr hBD, htr hC, trace_diagSigmaBlock]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_, hsum⟩
  rw [← TauCeti.prefixSum_min m (TauCeti.decSort hBD.eigenvalues₀),
    ← TauCeti.prefixSum_min m (TauCeti.decSort hC.eigenvalues₀)]
  set M := min m N
  have hMN : M ≤ N := min_le_right m N
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hM0 : M = 0 := by omega
    simp [hM0]
  · have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    let hkSymm : ∀ k : ι, (Matrix.sigmaBlock C k k).IsHermitian := fun k ↦ hC.sigmaBlock k
    let b : ∀ k : ι, OrthonormalBasis (Fin (Fintype.card (α k))) 𝕜 (EuclideanSpace 𝕜 (α k)) :=
      fun k ↦ (isSymmetric_toEuclideanLin_iff.mpr (hkSymm k)).eigenvectorBasis
        finrank_euclideanSpace
    let μ : (Σ k : ι, Fin (Fintype.card (α k))) → ℝ :=
      fun p ↦ (hkSymm p.1).eigenvalues₀ p.2
    have hcard_eq : Fintype.card (Fin N) = Fintype.card (Σ k : ι, Fin (Fintype.card (α k))) := by
      simp [N, Fintype.card_sigma]
    let eIdx : Fin N ≃ Σ k : ι, Fin (Fintype.card (α k)) :=
      Fintype.equivOfCardEq hcard_eq
    let μFin : Fin N → ℝ := μ ∘ eIdx
    let σ : Equiv.Perm (Fin N) := Tuple.sortDesc μFin
    let idx : Fin N → Σ k : ι, Fin (Fintype.card (α k)) := fun j ↦ eIdx (σ j)
    let w : Fin N → EuclideanSpace 𝕜 (Σ l : ι, α l) :=
      fun j ↦ sigmaBlockEmbed (𝕜 := 𝕜) α (idx j).1 (b (idx j).1 (idx j).2)
    have hw_ortho : Orthonormal 𝕜 w := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, w]
        rw [LinearIsometry.inner_map_map]
        exact (orthonormal_iff_ite.mp (b (idx i).1).orthonormal _ _).trans (by simp)
      · simp only [hij, ↓reduceIte, w]
        have hidx_ne : idx i ≠ idx j := fun h ↦ hij (σ.injective (eIdx.injective h))
        cases h1 : idx i with
        | mk k a₁ =>
          cases h2 : idx j with
          | mk k' a₂ =>
            by_cases hblock : k = k'
            · subst hblock
              have ha_ne : a₁ ≠ a₂ := fun h ↦ hidx_ne (by rw [h1, h2, h])
              rw [LinearIsometry.inner_map_map]
              exact (orthonormal_iff_ite.mp (b k).orthonormal a₁ a₂).trans (by simp [ha_ne])
            · exact inner_sigmaBlockEmbed_of_ne α hblock _ _
    have hμ_anti : Antitone (μFin ∘ σ) := Tuple.antitone_sortDesc μFin
    have hcard_full : Fintype.card (Fin N) =
        Module.finrank 𝕜 (EuclideanSpace 𝕜 (Σ l : ι, α l)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    let vFull : Module.Basis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Σ l : ι, α l)) :=
      basisOfLinearIndependentOfCardEqFinrank (b := w) hw_ortho.linearIndependent hcard_full
    have hvFull : ∀ j : Fin N, vFull j = w j := fun j ↦
      coe_basisOfLinearIndependentOfCardEqFinrank hw_ortho.linearIndependent hcard_full ▸ rfl
    have hvFull_fun : (vFull : Fin N → EuclideanSpace 𝕜 (Σ l : ι, α l)) = w := funext hvFull
    let bFull : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Σ l : ι, α l)) :=
      vFull.toOrthonormalBasis (hvFull_fun ▸ hw_ortho)
    have hw_eigen : ∀ j : Fin N,
        (Matrix.diagSigmaBlock C).toEuclideanLin (bFull j) = (μFin (σ j) : 𝕜) • bFull j := by
      intro j
      have hbFull : bFull j = w j := by
        dsimp only [bFull]
        rw [Module.Basis.coe_toOrthonormalBasis, hvFull j]
      rw [hbFull]
      apply WithLp.ofLp_injective 2
      ext ⟨l, r⟩
      rw [toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Fintype.sum_sigma]
      simp only [diagSigmaBlock_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w,
        sigmaBlockEmbed]
      rw [Finset.sum_eq_single (idx j).1
        (fun m _ hm ↦ Finset.sum_eq_zero fun q _ ↦ by
          rw [LinearIsometry.piLpExtendByZero_apply_eq_zero
            (not_mem_range_sigmaMkEmb α hm q), mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      by_cases hlj : l = (idx j).1
      · subst hlj
        have heig_vec := congrArg (fun v : EuclideanSpace 𝕜 (α (idx j).1) ↦ v.ofLp r)
          ((isSymmetric_toEuclideanLin_iff.mpr (hkSymm (idx j).1)).apply_eigenvectorBasis
            finrank_euclideanSpace (idx j).2)
        simp only [toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at heig_vec
        calc ∑ q : α (idx j).1,
                (if h : (idx j).1 = (idx j).1 then
                  C ⟨(idx j).1, r⟩ ⟨(idx j).1, h ▸ q⟩ else 0) *
                  ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜
                    (sigmaMkEmb α (idx j).1)) (b (idx j).1 (idx j).2)).ofLp ⟨(idx j).1, q⟩
            = ∑ q : α (idx j).1,
                C ⟨(idx j).1, r⟩ ⟨(idx j).1, q⟩ * (b (idx j).1 (idx j).2).ofLp q := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              congr 1
              · simp
              · change ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜
                    (sigmaMkEmb α (idx j).1)) (b (idx j).1 (idx j).2)).ofLp
                    (sigmaMkEmb α (idx j).1 q) = _
                exact LinearIsometry.piLpExtendByZero_apply_apply
                  (sigmaMkEmb α (idx j).1) (b (idx j).1 (idx j).2) q
          _ = ((Matrix.sigmaBlock C (idx j).1 (idx j).1) *ᵥ
                (b (idx j).1 (idx j).2).ofLp) r := rfl
          _ = (μFin (σ j) : 𝕜) * (b (idx j).1 (idx j).2).ofLp r := heig_vec
          _ = (μFin (σ j) : 𝕜) * ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜
                (sigmaMkEmb α (idx j).1)) (b (idx j).1 (idx j).2)).ofLp ⟨(idx j).1, r⟩ := by
              change _ = (μFin (σ j) : 𝕜) * ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜
                (sigmaMkEmb α (idx j).1)) (b (idx j).1 (idx j).2)).ofLp
                (sigmaMkEmb α (idx j).1 r)
              rw [LinearIsometry.piLpExtendByZero_apply_apply]
      · have hzero1 : ∀ q : α (idx j).1,
            (if h : l = (idx j).1 then C ⟨l, r⟩ ⟨l, h ▸ q⟩ else 0) = 0 :=
          fun q ↦ dite_eq_right hlj
        simp only [hzero1, zero_mul, Finset.sum_const_zero]
        rw [LinearIsometry.piLpExtendByZero_apply_eq_zero (not_mem_range_sigmaMkEmb α hlj r),
          mul_zero]
    have heig_diag : hBD.eigenvalues₀ = μFin ∘ σ :=
      (isSymmetric_toEuclideanLin_iff.mpr hBD).eigenvalues_eq_of_eigenbasis
        finrank_euclideanSpace bFull.toBasis hμ_anti hw_eigen
    have hinner_w : ∀ j : Fin N,
        RCLike.re ⟪C.toEuclideanLin (w j), w j⟫_𝕜 = μFin (σ j) := fun j ↦ by
      dsimp only [w]
      rw [inner_toEuclideanLin_sigmaBlockEmbed]
      set k := (idx j).1
      set a := (idx j).2
      have heig_eq := (isSymmetric_toEuclideanLin_iff.mpr (hkSymm k)).apply_eigenvectorBasis
        finrank_euclideanSpace a
      have hbasis_eq : b k a = (isSymmetric_toEuclideanLin_iff.mpr (hkSymm k)).eigenvectorBasis
          finrank_euclideanSpace a := rfl
      rw [← hbasis_eq] at heig_eq
      rw [heig_eq, inner_smul_left, (b k).inner_eq_ite a a]
      simp only [↓reduceIte, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
      rfl
    have hwM : Orthonormal 𝕜 (fun j : Fin M ↦ w (Fin.castLE hMN j)) :=
      hw_ortho.comp _ (Fin.castLE_injective hMN)
    have hkyfan :=
      (isSymmetric_toEuclideanLin_iff.mpr hC).sum_re_inner_apply_self_le_sum_eigenvalues
        finrank_euclideanSpace hwM
    simp only [Fintype.card_fin] at hkyfan
    rw [TauCeti.decSort_eq_self_of_antitone hBD.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone hC.eigenvalues₀_antitone,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    have hsub_sum :
        (∑ i : Fin N with i.val < M, hBD.eigenvalues₀ i) =
          ∑ j : Fin M, RCLike.re ⟪C.toEuclideanLin (w (Fin.castLE hMN j)),
            w (Fin.castLE hMN j)⟫_𝕜 := by
      have hbij : (univ.filter fun i : Fin N ↦ i.val < M) = univ.map (Fin.castLEEmb hMN) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.castLEEmb_apply, heig_diag, Function.comp_apply, hinner_w]
    rw [hsub_sum]
    exact hkyfan

/-- **Weyl Loewner monotonicity**: if `A` and `B` are Hermitian matrices with `A ≤ B` in the
Loewner order, then `hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for every index `i`. -/
theorem IsHermitian.eigenvalues₀_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
  refine (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) i
  have hre : ∀ (M : Matrix n n 𝕜), M.IsHermitian →
      RCLike.re ⟪Matrix.toEuclideanLin M x, x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp) :=
    fun M hM ↦ by
      have hinner : ⟪Matrix.toEuclideanLin M x, x⟫_𝕜 = star (M *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, mul_comm]
        rfl
      rw [hinner, Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]
  rw [hre A hA, hre B hB]
  have hnonneg := hBA.re_dotProduct_nonneg x.ofLp
  simpa [Matrix.sub_mulVec, dotProduct_sub] using hnonneg

end BlockSpectral

/-! ### 3. Principal Submatrix Inverse Loewner Bound and Choi's Inequality -/

section SubmatrixInverseAndChoi

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma det_eq_ofReal_re_herm {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : M.IsHermitian) :
    M.det = ((RCLike.re M.det : ℝ) : 𝕜) := by
  have hconj : star M.det = M.det := by rw [← det_conjTranspose, hM.eq]
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm

private lemma det_inv_re {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : M.PosDef) :
    RCLike.re (M⁻¹).det = (RCLike.re M.det)⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  conv_lhs => rw [det_eq_ofReal_re_herm hM.isHermitian, ← RCLike.ofReal_inv, RCLike.ofReal_re]

private lemma submatrix_equiv_inv {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e)⁻¹ = (A⁻¹).submatrix e e := by
  by_cases hU : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    have hmul : A.submatrix e e * (A⁻¹).submatrix e e = (A * A⁻¹).submatrix e e := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun k ↦ A (e i) k * A⁻¹ k (e j)
    rw [hmul, Matrix.mul_nonsing_inv A hU, Matrix.submatrix_one_equiv e]
  · have hUsub : ¬ IsUnit (A.submatrix e e).det := by
      rwa [Matrix.det_submatrix_equiv_self e]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hU, Matrix.nonsing_inv_apply_not_isUnit _ hUsub]
    ext i j; rfl

/-- For a positive definite block matrix `fromBlocks A B Bᴴ D`, the inverse of the top-left
diagonal block is Loewner-bounded above by the top-left block of the inverse:
`A⁻¹ ≤ (fromBlocks A B Bᴴ D)⁻¹.toBlocks₁₁`. -/
theorem PosDef.inv_toBlocks₁₁_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) :
    A⁻¹ ≤ (Matrix.fromBlocks A B Bᴴ D)⁻¹.toBlocks₁₁ := by
  have hD : D.PosDef := by
    have hsub := hM.submatrix Sum.inr_injective
    have heq : (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr = D := by ext i j; simp
    rwa [heq] at hsub
  let _ : Invertible (Matrix.fromBlocks A B Bᴴ D) := hM.isUnit.invertible
  let _ : Invertible D := hD.isUnit.invertible
  let iSchur : Invertible (A - B * ⅟D * Bᴴ) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible A B Bᴴ D
  have hinv_eq : (Matrix.fromBlocks A B Bᴴ D)⁻¹.toBlocks₁₁ = (A - B * D⁻¹ * Bᴴ)⁻¹ := by
    rw [← invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq A B Bᴴ D, Matrix.toBlocks_fromBlocks₁₁,
      invOf_eq_nonsing_inv, invOf_eq_nonsing_inv]
  rw [hinv_eq]
  have hschur_posDef : (A - B * D⁻¹ * Bᴴ).PosDef := by
    have hswap : (Matrix.fromBlocks D Bᴴ Bᴴᴴ A).PosDef := by
      have heq : Matrix.fromBlocks D Bᴴ Bᴴᴴ A =
          (Matrix.fromBlocks A B Bᴴ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) := by
        ext (i | i) (j | j) <;> simp
      rw [heq]
      exact hM.submatrix (Equiv.sumComm n m).injective
    have hle : quadOverLin Bᴴ D ≤ A :=
      (hD.posSemidef_fromBlocks_iff_quadOverLin_le Bᴴ A).mp hswap.posSemidef
    rw [quadOverLin_def, conjTranspose_conjTranspose] at hle
    have hunit : IsUnit (A - B * D⁻¹ * Bᴴ) := by
      simpa [invOf_eq_nonsing_inv] using @isUnit_of_invertible _ _ _ iSchur
    have hpsd : (A - B * D⁻¹ * Bᴴ).PosSemidef := Matrix.le_iff.mp hle
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
    have hne : (A - B * D⁻¹ * Bᴴ) *ᵥ x ≠ 0 := by
      rw [← Matrix.mulVec_zero (A - B * D⁻¹ * Bᴴ)]
      exact (Matrix.mulVec_injective_of_isUnit hunit).ne hx
    have hnonneg : 0 ≤ star x ⬝ᵥ (A - B * D⁻¹ * Bᴴ) *ᵥ x :=
      hpsd.dotProduct_mulVec_nonneg x
    have hnotzero : star x ⬝ᵥ (A - B * D⁻¹ * Bᴴ) *ᵥ x ≠ 0 :=
      (hpsd.dotProduct_mulVec_zero_iff).not.mpr hne
    exact lt_of_le_of_ne hnonneg (Ne.symm hnotzero)
  have hleA : A - B * D⁻¹ * Bᴴ ≤ A := by
    rw [Matrix.le_iff, sub_sub_cancel]
    simpa [Matrix.mul_assoc] using hD.inv.posSemidef.mul_mul_conjTranspose_same B
  exact hschur_posDef.inv_le_inv hleA

/-- **Principal submatrix inverse Loewner inequality (positive definite case)**: for any
positive definite matrix `A` and any injection `f : m ↪ n`,
`(A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f`. -/
theorem PosDef.inv_submatrix_le_submatrix_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) (f : m ↪ n) :
    (A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f := by
  classical
  let e : m ⊕ {x : n // x ∉ Set.range f} ≃ n :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range f))
  have he_inl : ∀ i : m, e (Sum.inl i) = f i := fun i ↦ by
    rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.ofInjective_apply]
    exact Equiv.Set.sumCompl_apply_inl (Set.range f) ⟨f i, Set.mem_range_self i⟩
  have he_inr : ∀ j : {x : n // x ∉ Set.range f}, e (Sum.inr j) = j.val := fun j ↦ by
    rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
    exact Equiv.Set.sumCompl_apply_inr (Set.range f) j
  let B : Matrix m {x : n // x ∉ Set.range f} 𝕜 :=
    Matrix.of fun i j ↦ A (f i) j.val
  let D : Matrix {x : n // x ∉ Set.range f} {x : n // x ∉ Set.range f} 𝕜 :=
    Matrix.of fun i j ↦ A i.val j.val
  have hblock : A.submatrix e e = Matrix.fromBlocks (A.submatrix f f) B Bᴴ D := by
    ext (i | i) (j | j)
    · simp [he_inl]
    · simp [B, he_inl, he_inr]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, conjTranspose_apply, B,
        Matrix.of_apply, he_inl, he_inr]
      exact (hA.isHermitian.apply i.val (f j)).symm
    · simp [D, he_inr]
  have hM : (Matrix.fromBlocks (A.submatrix f f) B Bᴴ D).PosDef :=
    hblock ▸ hA.submatrix e.injective
  have hinv_sub : (Matrix.fromBlocks (A.submatrix f f) B Bᴴ D)⁻¹ = (A⁻¹).submatrix e e := by
    rw [← hblock, submatrix_equiv_inv]
  have hle := hM.inv_toBlocks₁₁_le
  have hto11 : (Matrix.fromBlocks (A.submatrix f f) B Bᴴ D)⁻¹.toBlocks₁₁ =
      (A⁻¹).submatrix f f := by
    rw [hinv_sub]
    ext i j
    simp [Matrix.toBlocks₁₁, he_inl]
  rwa [hto11] at hle

/-- **Principal submatrix inverse Loewner inequality (positive semidefinite case)**: for any
invertible positive semidefinite matrix `A` and any injection `f : m ↪ n`,
`(A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f`. -/
theorem PosSemidef.inv_submatrix_le_submatrix_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hU : IsUnit A)
    (f : m ↪ n) :
    (A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f := by
  have hpos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian, fun x hx ↦ ?_⟩
    have hne : A *ᵥ x ≠ 0 := by
      rw [← Matrix.mulVec_zero A]
      exact (Matrix.mulVec_injective_of_isUnit hU).ne hx
    exact lt_of_le_of_ne (hA.dotProduct_mulVec_nonneg x)
      (Ne.symm (hA.dotProduct_mulVec_zero_iff.not.mpr hne))
  exact hpos.inv_submatrix_le_submatrix_inv f

/-- Diagonal-block specialization of `PosDef.inv_submatrix_le_submatrix_inv`:
`(sigmaBlock A k k)⁻¹ ≤ sigmaBlock (A⁻¹) k k`. -/
theorem PosDef.inv_sigmaBlock_le_sigmaBlock_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {A : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hA : A.PosDef) (k : ι) :
    (Matrix.sigmaBlock A k k)⁻¹ ≤ Matrix.sigmaBlock (A⁻¹) k k :=
  hA.inv_submatrix_le_submatrix_inv ⟨Sigma.mk k, fun _ _ h ↦ by simpa using h⟩

/-- **Choi's block-inverse determinant inequality**: for positive definite matrices
`A₁, ..., Aₘ` (`0 < m`) partitioned along `Σ k : ι, α k`,
`∏ k, det (∑ i, (sigmaBlock (A i) k k)⁻¹) ≤ det (∑ i, (A i)⁻¹)`. -/
theorem PosDef.prod_det_sum_inv_sigmaBlock_le_det_sum_inv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) (hA : ∀ i, (A i).PosDef) :
    ∏ k : ι, (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det ≤
      (∑ i : Fin m, (A i)⁻¹).det := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hY : ∀ i ∈ (Finset.univ : Finset (Fin m)), ((A i)⁻¹).PosDef := fun i _ ↦ (hA i).inv
  have hsum_inv_posDef : (∑ i : Fin m, (A i)⁻¹).PosDef := PosDef.finset_sum hs hY
  set H : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := (∑ i : Fin m, (A i)⁻¹)⁻¹
  have hH_posDef : H.PosDef := hsum_inv_posDef.inv
  have hblock_le : ∀ k : ι,
      Matrix.sigmaBlock H k k ≤ (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹)⁻¹ := by
    intro k
    have hSk_posDef : (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).PosDef :=
      PosDef.finset_sum hs fun i _ ↦ ((hA i).sigmaBlock k).inv
    let S : Matrix (α k) (α k) 𝕜 := ∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹
    let P : Matrix (Σ l : ι, α l) (α k) 𝕜 :=
      Matrix.of fun p j ↦ if h : p.1 = k then (if h ▸ p.2 = j then 1 else 0) else 0
    let X : Fin m → Matrix (Σ l : ι, α l) (α k) 𝕜 :=
      fun i ↦ P * (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹
    have hP_conj_mul_P : ∀ M : Matrix (Σ l : ι, α l) (Σ l : ι, α l) 𝕜,
        Pᴴ * M * P = Matrix.sigmaBlock M k k := by
      intro M
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply, sigmaBlock_apply,
        Fintype.sum_sigma]
      rw [Finset.sum_eq_single k
        (fun l _ hlk ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hlk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      rw [Finset.sum_eq_single j
        (fun b _ hbj ↦ by simp [hbj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      rw [Finset.sum_eq_single k
        (fun l _ hlk ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hlk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      rw [Finset.sum_eq_single i
        (fun a _ hai ↦ by simp [hai])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    have hsumX : ∑ i : Fin m, X i = P := by
      calc ∑ i : Fin m, X i
          = ∑ i : Fin m, (P * (Matrix.sigmaBlock (A i) k k)⁻¹) * S⁻¹ := rfl
        _ = (∑ i : Fin m, P * (Matrix.sigmaBlock (A i) k k)⁻¹) * S⁻¹ :=
            (Matrix.sum_mul Finset.univ (fun i ↦ P * (Matrix.sigmaBlock (A i) k k)⁻¹) S⁻¹).symm
        _ = P * (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹) * S⁻¹ := by
            rw [← Matrix.mul_sum]
        _ = P * (S * S⁻¹) := by rw [Matrix.mul_assoc]
        _ = P := by
            rw [Matrix.mul_nonsing_inv S (hSk_posDef.isUnit.map Matrix.detMonoidHom),
              Matrix.mul_one]
    have hkiefer := Matrix.quadOverLin_sum_le hs X (Y := fun i ↦ (A i)⁻¹) hY
    simp only [quadOverLin_def, hsumX] at hkiefer
    have hYinv : ∀ i : Fin m, ((A i)⁻¹)⁻¹ = A i := fun i ↦
      Matrix.nonsing_inv_nonsing_inv (A i) ((hA i).isUnit.map Matrix.detMonoidHom)
    simp_rw [hYinv] at hkiefer
    have hlhs : Pᴴ * (∑ i : Fin m, (A i)⁻¹)⁻¹ * P = Matrix.sigmaBlock H k k :=
      hP_conj_mul_P H
    have hrhs : (∑ i : Fin m, (X i)ᴴ * (A i) * X i) = S⁻¹ := by
      have hterm : ∀ i : Fin m, (X i)ᴴ * (A i) * X i =
          S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹ := fun i ↦ by
        have hAi_herm : (Matrix.sigmaBlock (A i) k k)⁻¹ᴴ = (Matrix.sigmaBlock (A i) k k)⁻¹ :=
          ((hA i).sigmaBlock k).inv.isHermitian
        have hS_herm : S⁻¹ᴴ = S⁻¹ := hSk_posDef.inv.isHermitian
        calc (X i)ᴴ * (A i) * X i
            = S⁻¹ᴴ * (Matrix.sigmaBlock (A i) k k)⁻¹ᴴ * (Pᴴ * (A i) * P) *
                (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹ := by
              simp only [X, conjTranspose_mul, Matrix.mul_assoc]
          _ = S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹ * Matrix.sigmaBlock (A i) k k *
                (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹ := by
              rw [hS_herm, hAi_herm, hP_conj_mul_P]
          _ = (S⁻¹ * ((Matrix.sigmaBlock (A i) k k)⁻¹ * Matrix.sigmaBlock (A i) k k)) *
                (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹ * S⁻¹ := by
              rw [Matrix.nonsing_inv_mul _
                (((hA i).sigmaBlock k).isUnit.map Matrix.detMonoidHom), Matrix.mul_one]
      calc ∑ i : Fin m, (X i)ᴴ * (A i) * X i
          = ∑ i : Fin m, (S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹) * S⁻¹ :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : Fin m, S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹) * S⁻¹ :=
            (Matrix.sum_mul Finset.univ (fun i ↦ S⁻¹ * (Matrix.sigmaBlock (A i) k k)⁻¹) S⁻¹).symm
        _ = (S⁻¹ * S) * S⁻¹ := by rw [← Matrix.mul_sum]
        _ = S⁻¹ := by
            rw [Matrix.nonsing_inv_mul S (hSk_posDef.isUnit.map Matrix.detMonoidHom),
              Matrix.one_mul]
    rw [hlhs, hrhs] at hkiefer
    exact hkiefer
  have hfiber_det : ∀ k : ι,
      (H.toBlock (fun x ↦ x.1 = k) (fun x ↦ x.1 = k)).det =
        (Matrix.sigmaBlock H k k).det := fun k ↦ by
    let ek : α k ≃ {x : Σ l : ι, α l // x.1 = k} :=
      { toFun := fun a ↦ ⟨⟨k, a⟩, rfl⟩
        invFun := fun ⟨⟨l, a⟩, hl⟩ ↦ hl ▸ a
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨l, a⟩, hl⟩ ↦ by subst hl; rfl }
    have hsub : Matrix.sigmaBlock H k k =
        (H.toBlock (fun x ↦ x.1 = k) (fun x ↦ x.1 = k)).submatrix ek ek := by
      ext i j; simp [ek]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hfischer_re : RCLike.re H.det ≤ ∏ k : ι, RCLike.re (Matrix.sigmaBlock H k k).det := by
    have hind : ∀ s : Finset ι,
        RCLike.re (H.toBlock (fun x ↦ x.1 ∈ s) (fun x ↦ x.1 ∈ s)).det ≤
          ∏ k ∈ s, RCLike.re (H.toBlock (fun x ↦ x.1 = k) (fun x ↦ x.1 = k)).det := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : IsEmpty {x : Σ l : ι, α l // x.1 ∈ (∅ : Finset ι)} :=
          ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
        simp [Matrix.det_isEmpty]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hstep := hH_posDef.posSemidef.det_toBlock_le_mul
          (p := fun x ↦ x.1 = a) (q := fun x ↦ x.1 ∈ s) (r := fun x ↦ x.1 ∈ insert a s)
          (fun x hxa hxs ↦ ha (hxa ▸ hxs)) (fun x ↦ Finset.mem_insert)
        have hre_step : RCLike.re (H.toBlock (fun x ↦ x.1 ∈ insert a s)
              (fun x ↦ x.1 ∈ insert a s)).det ≤
            RCLike.re (H.toBlock (fun x ↦ x.1 = a) (fun x ↦ x.1 = a)).det *
              RCLike.re (H.toBlock (fun x ↦ x.1 ∈ s) (fun x ↦ x.1 ∈ s)).det := by
          have h1 := (RCLike.le_iff_re_im.mp hstep).1
          have hda := det_eq_ofReal_re_herm (hH_posDef.posSemidef.submatrix
            (Subtype.val (p := fun x : Σ l : ι, α l ↦ x.1 = a))).isHermitian
          have hds := det_eq_ofReal_re_herm (hH_posDef.posSemidef.submatrix
            (Subtype.val (p := fun x : Σ l : ι, α l ↦ x.1 ∈ s))).isHermitian
          rw [hda, hds, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h1
          exact h1
        have hnn : 0 ≤ RCLike.re (H.toBlock (fun x ↦ x.1 = a) (fun x ↦ x.1 = a)).det := by
          simpa using (RCLike.le_iff_re_im.mp
            (hH_posDef.posSemidef.submatrix
              (Subtype.val (p := fun x : Σ l : ι, α l ↦ x.1 = a))).det_nonneg).1
        exact hre_step.trans (mul_le_mul_of_nonneg_left ih hnn)
    have huniv : (H.toBlock (fun x ↦ x.1 ∈ (Finset.univ : Finset ι))
        (fun x ↦ x.1 ∈ (Finset.univ : Finset ι))).det = H.det := by
      let eu : (Σ l : ι, α l) ≃ {x : Σ l : ι, α l // x.1 ∈ (Finset.univ : Finset ι)} :=
        (Equiv.subtypeUnivEquiv fun (x : Σ l : ι, α l) ↦ Finset.mem_univ x.1).symm
      have hsub : H = (H.toBlock (fun x ↦ x.1 ∈ (Finset.univ : Finset ι))
          (fun x ↦ x.1 ∈ (Finset.univ : Finset ι))).submatrix eu eu := by
        ext p q; simp [eu]
      conv_rhs => rw [hsub, Matrix.det_submatrix_equiv_self]
    simpa only [huniv, hfiber_det] using hind Finset.univ
  have hdet_le : ∀ k : ι,
      RCLike.re (Matrix.sigmaBlock H k k).det ≤
        RCLike.re ((∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹)⁻¹).det := fun k ↦ by
    have hle_det := (hH_posDef.sigmaBlock k).posSemidef.det_le_det (hblock_le k)
    exact (RCLike.le_iff_re_im.mp hle_det).1
  have hprod_re : RCLike.re H.det ≤
      ∏ k : ι, RCLike.re ((∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹)⁻¹).det :=
    hfischer_re.trans (Finset.prod_le_prod₀
      (fun k _ ↦ (RCLike.pos_iff.mp (hH_posDef.sigmaBlock k).det_pos).1.le)
      (fun k _ ↦ hdet_le k))
  have hSk_posDef : ∀ k : ι, (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).PosDef := fun k ↦
    PosDef.finset_sum hs fun i _ ↦ ((hA i).sigmaBlock k).inv
  have hH_eq : RCLike.re H.det = (RCLike.re (∑ i : Fin m, (A i)⁻¹).det)⁻¹ :=
    det_inv_re hsum_inv_posDef
  rw [hH_eq] at hprod_re
  have hprod_eq :
      (∏ k : ι, RCLike.re ((∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹)⁻¹).det) =
        (∏ k : ι, RCLike.re (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det)⁻¹ := by
    simp_rw [det_inv_re (hSk_posDef _), Finset.prod_inv_distrib]
  rw [hprod_eq] at hprod_re
  have hprod_pos : 0 < ∏ k : ι,
      RCLike.re (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det :=
    Finset.prod_pos fun k _ ↦ (RCLike.pos_iff.mp (hSk_posDef k).det_pos).1
  have hle_real : ∏ k : ι, RCLike.re (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det ≤
      RCLike.re (∑ i : Fin m, (A i)⁻¹).det :=
    (inv_le_inv₀ (RCLike.pos_iff.mp hsum_inv_posDef.det_pos).1 hprod_pos).mp hprod_re
  have hprod_cast : (∏ k : ι, (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det) =
      ((∏ k : ι, RCLike.re (∑ i : Fin m, (Matrix.sigmaBlock (A i) k k)⁻¹).det : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ det_eq_ofReal_re_herm (hSk_posDef k).isHermitian
  rw [hprod_cast, det_eq_ofReal_re_herm hsum_inv_posDef.isHermitian, RCLike.le_iff_re_im]
  simp only [RCLike.ofReal_re, RCLike.ofReal_im]
  exact ⟨hle_real, trivial⟩

end SubmatrixInverseAndChoi

section Witnesses

-- Concrete `Fin 2 × Fin 2` witness showing strict block-diagonal majorization and strict
-- submatrix-inverse Loewner inequality.
example :
    ∃ (C : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ) (hC : C.PosDef),
      hC.isHermitian.diagSigmaBlock.eigenvalues₀ ≠ hC.isHermitian.eigenvalues₀ ∧
        (Matrix.sigmaBlock C 0 0)⁻¹ ≠ Matrix.sigmaBlock (C⁻¹) 0 0 := by
  let C : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p = q then 2 else 1
  have hC_symm : C.IsHermitian := by
    ext p q
    simp only [C, conjTranspose_apply, Matrix.of_apply, star_trivial, eq_comm]
  have hC_posDef : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hC_symm, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ C *ᵥ x = (∑ p, x p) ^ 2 + ∑ p, x p ^ 2 := by
      simp only [dotProduct, mulVec, C, Matrix.of_apply, star_trivial]
      have hrow : ∀ p, (∑ q, (if p = q then (2 : ℝ) else 1) * x q) = (∑ q, x q) + x p := fun p ↦ by
        have hsplit : ∀ q, (if p = q then (2 : ℝ) else 1) * x q =
            x q + if p = q then x q else 0 := fun q ↦ by
          by_cases hpq : p = q
          · simp [hpq]; ring
          · simp [hpq]
        rw [Finset.sum_congr rfl fun q _ ↦ hsplit q, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
      calc ∑ p, x p * ∑ q, (if p = q then (2 : ℝ) else 1) * x q
          = ∑ p, x p * ((∑ q, x q) + x p) := Finset.sum_congr rfl fun p _ ↦ by rw [hrow p]
        _ = ∑ p, (x p * ∑ q, x q + x p ^ 2) := Finset.sum_congr rfl fun p _ ↦ by ring
        _ = (∑ p, x p) ^ 2 + ∑ p, x p ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]
    rw [hquad]
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx
    have hsq_pos : 0 < ∑ p, x p ^ 2 :=
      Finset.sum_pos' (fun p _ ↦ sq_nonneg (x p)) ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero hp₀⟩
    linarith [sq_nonneg (∑ p, x p)]
  refine ⟨C, hC_posDef, ?_, ?_⟩
  · intro heig
    have hdet_eq : (Matrix.diagSigmaBlock C).det = C.det := by
      have hprod : ∀ {M : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ}
          (hM : M.IsHermitian),
          M.det = ∏ i : Fin (Fintype.card (Σ _ : Fin 2, Fin 2)), hM.eigenvalues₀ i := fun hM ↦ by
        rw [hM.det_eq_prod_eigenvalues]
        exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _))
          hM.eigenvalues₀ hM.eigenvalues
          fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm
      rw [hprod hC_symm.diagSigmaBlock, hprod hC_symm, heig]
    have hCdet_ne : C.det ≠ (Matrix.diagSigmaBlock C).det := by
      rw [det_diagSigmaBlock]
      have hsub0 : (Matrix.sigmaBlock C 0 0).det = 3 := by
        rw [Matrix.det_fin_two]
        simp [C]
        norm_num
      have hsub1 : (Matrix.sigmaBlock C 1 1).det = 3 := by
        rw [Matrix.det_fin_two]
        simp [C]
        norm_num
      have hC_det : C.det = 5 := by
        let e : Fin 4 ≃ Σ _ : Fin 2, Fin 2 :=
          { toFun := fun m ↦ match m with
              | 0 => ⟨0, 0⟩
              | 1 => ⟨0, 1⟩
              | 2 => ⟨1, 0⟩
              | 3 => ⟨1, 1⟩
            invFun := fun ⟨k, i⟩ ↦ ⟨2 * k.val + i.val, by omega⟩
            left_inv := fun m ↦ by fin_cases m <;> rfl
            right_inv := fun ⟨k, i⟩ ↦ by fin_cases k <;> fin_cases i <;> rfl }
        have hsub : C.submatrix e e =
            !![(2 : ℝ), 1, 1, 1; 1, 2, 1, 1; 1, 1, 2, 1; 1, 1, 1, 2] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
        norm_num
      rw [Fin.prod_univ_two, hsub0, hsub1, hC_det]
      norm_num
    exact hCdet_ne hdet_eq.symm
  · have hCinv_eq : C⁻¹ = Matrix.of (fun p q : Σ _ : Fin 2, Fin 2 ↦
        if p = q then (4 / 5 : ℝ) else -(1 / 5)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨k, i⟩ ⟨l, j⟩
      fin_cases k <;> fin_cases i <;> fin_cases l <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num
    have hBinv_eq : (Matrix.sigmaBlock C 0 0)⁻¹ = Matrix.of (fun i j : Fin 2 ↦
        if i = j then (2 / 3 : ℝ) else -(1 / 3)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hBinv_eq, hCinv_eq] at h00
    simp at h00
    norm_num at h00

end Witnesses

end Matrix
