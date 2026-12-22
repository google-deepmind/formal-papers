/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TProduct

import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tensor Norms, the t-Gamma Quasi-Norm, Rank Limits, and the t-Gamma Proximal Operator

Spectral quasi-norms, asymptotic rank/nuclear limits, and proximal optimization for third-order
real tensors under the Kilmer–Martin t-product, proved unconditionally under standard Lean axioms
inside `namespace Matrix.TProduct`:

- **Matrix & tensor norms**: `Matrix.TProduct.matGammaNorm`, `Matrix.TProduct.tNuclearNorm`,
  `Matrix.TProduct.weightedTNuclearNorm`, `Matrix.TProduct.tGammaNorm`,
  `Matrix.TProduct.tAvgRank`, and `Matrix.TProduct.tTubalRank`.
- **Algebraic & asymptotic properties (`0 < γ`, `[NeZero N₃]`)**: nonnegativity and positive
  definiteness, two-sided orthogonal invariance, convergence as `γ → 0⁺` to the average rank and
  to the tubal rank under constant Fourier slice rank, a `1 × 1 × 2` separation witness, and
  convergence as `γ → ∞` to the normalized tensor nuclear norm.
- **Scalar & tensor t-Gamma proximal operator**: `Matrix.TProduct.scalarGammaProxObj`,
  `Matrix.TProduct.gammaProxStep`, global attainment, interval localization, first-order
  fixed-point characterization, Topkis crossing monotonicity, monotone Picard convergence from
  zero, and global tensor t-Gamma proximal optimality via T-SVD and rectangular singular-value
  Hoffman–Wielandt.

## Main definitions

- `Matrix.TProduct.matGammaNorm`, `Matrix.TProduct.tNuclearNorm`,
  `Matrix.TProduct.weightedTNuclearNorm`, `Matrix.TProduct.tGammaNorm`,
  `Matrix.TProduct.tAvgRank`, `Matrix.TProduct.tTubalRank`.
- `Matrix.TProduct.witnessAvgNeTubal`, `Matrix.TProduct.scalarGammaProxObj`,
  `Matrix.TProduct.gammaProxStep`.

## Main results

- `Matrix.TProduct.tGammaNorm_nonneg`, `Matrix.TProduct.tGammaNorm_eq_zero_iff`,
  `Matrix.TProduct.tGammaNorm_orthogonal_mul`, `Matrix.TProduct.tendsto_tGammaNorm_nhdsWithin_zero`,
  `Matrix.TProduct.tAvgRank_eq_tTubalRank_of_const_rank`,
  `Matrix.TProduct.tGammaNorm_limit_zero_eq_tTubalRank`,
  `Matrix.TProduct.witnessAvgNeTubal_tAvgRank_ne_tTubalRank`,
  `Matrix.TProduct.tendsto_tGammaNorm_atTop`.
- `Matrix.TProduct.mem_Icc_of_isMinOn_scalarGammaProxObj`,
  `Matrix.TProduct.exists_isMinOn_scalarGammaProxObj`,
  `Matrix.TProduct.gammaProxStep_eq_self_of_isMinOn`,
  `Matrix.TProduct.topkis_crossing_scalarGammaProxObj`,
  `Matrix.TProduct.mono_scalarGammaProxObj_minimizer`,
  `Matrix.TProduct.tendsto_iterate_gammaProxStep_zero`,
  `Matrix.TProduct.exists_isMin_tGammaProxObj`.

## References

- C. Lu, J. Feng, Y. Chen, W. Liu, Z. Lin, S. Yan, "Tensor Robust Principal Component Analysis
  with a New Tensor Nuclear Norm," *IEEE Trans. Pattern Anal. Mach. Intell.* **42** (2019),
  925–938, doi:10.1109/tpami.2019.2891760.
- X. Zhang, "A Nonconvex Relaxation Approach to Low-Rank Tensor Completion," *IEEE Trans. Neural
  Netw. Learn. Syst.* **30** (2018), 1659–1671, doi:10.1109/tnnls.2018.2872583.
- Z. Zhang, G. Ely, S. Aeron, N. Hao, M. Kilmer, "Novel Methods for Multilinear Data Completion
  and De-noising Based on Tensor-SVD," *CVPR* (2014), 3842–3849, doi:10.1109/cvpr.2014.485.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer, 1997,
  doi:10.1007/978-1-4612-0653-8.
* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *A low-rank non-convex norm method for
  multiview graph clustering*, arXiv:2312.11157 (2023) (source licensed under CC BY 4.0).

## Tags

tensor norm, t-product, t-SVD, t-Gamma quasi-norm, proximal operator, Hoffman–Wielandt
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix.TProduct

/-! ### 1. Matrix Gamma quasi-norm and tensor spectral norms -/

/-- The matrix Gamma quasi-norm
`‖Z‖_γ = ∑ i : Fin (min N₁ N₂), (1 + γ) * σᵢ(Z) / (γ + σᵢ(Z))`. -/
@[expose]
noncomputable def matGammaNorm {N₁ N₂ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin N₁) (Fin N₂) 𝕜) (γ : ℝ) : ℝ :=
  ∑ i : Fin (min N₁ N₂),
    (1 + γ) * (Matrix.toEuclideanLin Z).singularValues i /
      (γ + (Matrix.toEuclideanLin Z).singularValues i)

/-- The tensor nuclear norm `‖X‖_* = ∑ k, ∑ i, σᵢ(fft3 X k)`. -/
@[expose]
noncomputable def tNuclearNorm {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) : ℝ :=
  ∑ k : Fin N₃, ∑ i : Fin (min N₁ N₂),
    (Matrix.toEuclideanLin (fft3 X k)).singularValues i

/-- The weighted tensor nuclear norm `‖X‖_{w, *} = ∑ k, ∑ i, wᵢ * σᵢ(fft3 X k)`. -/
@[expose]
noncomputable def weightedTNuclearNorm {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) (w : Fin (min N₁ N₂) → ℝ) : ℝ :=
  ∑ k : Fin N₃, ∑ i : Fin (min N₁ N₂),
    w i * (Matrix.toEuclideanLin (fft3 X k)).singularValues i

/-- The tensor t-Gamma quasi-norm `‖X‖_γ = (1 / N₃) ∑ k, matGammaNorm (fft3 X k) γ`. -/
@[expose]
noncomputable def tGammaNorm {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) (γ : ℝ) : ℝ :=
  (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, matGammaNorm (fft3 X k) γ

/-- The tensor average rank `rank_a(X) = (1 / N₃) ∑ k, rank(fft3 X k)`. -/
@[expose]
noncomputable def tAvgRank {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) : ℝ :=
  (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, (Matrix.rank (fft3 X k) : ℝ)

/-- The tensor tubal rank `rank_t(X) = max_k rank(fft3 X k)`. -/
@[expose]
noncomputable def tTubalRank {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) : ℕ :=
  Finset.sup Finset.univ fun k : Fin N₃ ↦ Matrix.rank (fft3 X k)

/-- Definitional equality for `matGammaNorm`. -/
theorem matGammaNorm_def {N₁ N₂ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin N₁) (Fin N₂) 𝕜) (γ : ℝ) :
    matGammaNorm Z γ = ∑ i : Fin (min N₁ N₂),
      (1 + γ) * (Matrix.toEuclideanLin Z).singularValues i /
        (γ + (Matrix.toEuclideanLin Z).singularValues i) :=
  rfl

/-- Definitional equality for `tNuclearNorm`. -/
theorem tNuclearNorm_def {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tNuclearNorm X = ∑ k : Fin N₃, ∑ i : Fin (min N₁ N₂),
      (Matrix.toEuclideanLin (fft3 X k)).singularValues i :=
  rfl

/-- Definitional equality for `weightedTNuclearNorm`. -/
theorem weightedTNuclearNorm_def {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) (w : Fin (min N₁ N₂) → ℝ) :
    weightedTNuclearNorm X w = ∑ k : Fin N₃, ∑ i : Fin (min N₁ N₂),
      w i * (Matrix.toEuclideanLin (fft3 X k)).singularValues i :=
  rfl

/-- Definitional equality for `tGammaNorm`. -/
theorem tGammaNorm_def {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) (γ : ℝ) :
    tGammaNorm X γ = (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, matGammaNorm (fft3 X k) γ :=
  rfl

/-- Definitional equality for `tAvgRank`. -/
theorem tAvgRank_def {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tAvgRank X = (1 / (N₃ : ℝ)) * ∑ k : Fin N₃, (Matrix.rank (fft3 X k) : ℝ) :=
  rfl

/-- Definitional equality for `tTubalRank`. -/
theorem tTubalRank_def {N₁ N₂ N₃ : ℕ} [NeZero N₃] (X : Tensor3 N₁ N₂ N₃ ℝ) :
    tTubalRank X = Finset.sup Finset.univ fun k : Fin N₃ ↦ Matrix.rank (fft3 X k) :=
  rfl

@[simp, grind =]
theorem matGammaNorm_zero {N₁ N₂ : ℕ} {𝕜 : Type*} [RCLike 𝕜] (γ : ℝ) :
    matGammaNorm (0 : Matrix (Fin N₁) (Fin N₂) 𝕜) γ = 0 := by
  simp [matGammaNorm]

@[simp, grind =]
theorem tNuclearNorm_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃] :
    tNuclearNorm (0 : Tensor3 N₁ N₂ N₃ ℝ) = 0 := by
  simp [tNuclearNorm]

@[simp, grind =]
theorem weightedTNuclearNorm_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (w : Fin (min N₁ N₂) → ℝ) :
    weightedTNuclearNorm (0 : Tensor3 N₁ N₂ N₃ ℝ) w = 0 := by
  simp [weightedTNuclearNorm]

@[simp, grind =]
theorem tGammaNorm_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃] (γ : ℝ) :
    tGammaNorm (0 : Tensor3 N₁ N₂ N₃ ℝ) γ = 0 := by
  simp [tGammaNorm]

@[simp, grind =]
theorem tAvgRank_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃] :
    tAvgRank (0 : Tensor3 N₁ N₂ N₃ ℝ) = 0 := by
  simp [tAvgRank]

@[simp, grind =]
theorem tTubalRank_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃] :
    tTubalRank (0 : Tensor3 N₁ N₂ N₃ ℝ) = 0 := by
  simp [tTubalRank]

/-! ### 2. Nonnegativity, positive definiteness, orthogonal invariance, and limits -/

/-- Nonnegativity of `matGammaNorm` for `0 < γ`. -/
theorem matGammaNorm_nonneg {N₁ N₂ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin N₁) (Fin N₂) 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ matGammaNorm Z γ := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hσ := (Matrix.toEuclideanLin Z).singularValues_nonneg i
  positivity

/-- Nonnegativity of `tGammaNorm` for `0 < γ`. -/
theorem tGammaNorm_nonneg {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ tGammaNorm X γ := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ matGammaNorm_nonneg _ hγ)

/-- Positive definiteness of `matGammaNorm`: for `0 < γ`, `matGammaNorm Z γ = 0 ↔ Z = 0`. -/
theorem matGammaNorm_eq_zero_iff {N₁ N₂ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin N₁) (Fin N₂) 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    matGammaNorm Z γ = 0 ↔ Z = 0 := by
  constructor
  · intro hZ
    have hterm : ∀ i : Fin (min N₁ N₂),
        (1 + γ) * (Matrix.toEuclideanLin Z).singularValues i /
          (γ + (Matrix.toEuclideanLin Z).singularValues i) = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (min N₁ N₂))),
          0 ≤ (1 + γ) * (Matrix.toEuclideanLin Z).singularValues i /
            (γ + (Matrix.toEuclideanLin Z).singularValues i) := fun i _ ↦ by
        have hσ := (Matrix.toEuclideanLin Z).singularValues_nonneg i
        positivity
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hZ i (Finset.mem_univ i)
    have hσ0 : ∀ i : Fin (min N₁ N₂), (Matrix.toEuclideanLin Z).singularValues i = 0 := by
      intro i
      have hσ := (Matrix.toEuclideanLin Z).singularValues_nonneg i
      have hden : γ + (Matrix.toEuclideanLin Z).singularValues i ≠ 0 := by linarith
      have hnum : (1 + γ) * (Matrix.toEuclideanLin Z).singularValues i = 0 :=
        (div_eq_zero_iff.mp (hterm i)).resolve_right hden
      exact (mul_eq_zero.mp hnum).resolve_left (by linarith)
    have hrk : Matrix.rank Z = 0 := by
      by_contra hrk0
      have hpos : 0 < Matrix.rank Z := Nat.pos_of_ne_zero hrk0
      have hmin : 0 < min N₁ N₂ :=
        lt_of_lt_of_le hpos (le_min (Matrix.rank_le_height Z) (Matrix.rank_le_width Z))
      have hlt : (0 : ℕ) < Module.finrank 𝕜 (LinearMap.range (Matrix.toEuclideanLin Z)) := by
        rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
      have hσpos := (LinearMap.singularValues_pos_iff_lt_finrank_range
        (Matrix.toEuclideanLin Z)).mpr hlt
      exact hσpos.ne' (hσ0 ⟨0, hmin⟩)
    apply Matrix.toEuclideanLin.injective
    rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrk]
  · rintro rfl
    simp [matGammaNorm]

/-- Positive definiteness of `tGammaNorm`: for `0 < γ`, `tGammaNorm X γ = 0 ↔ X = 0`. -/
theorem tGammaNorm_eq_zero_iff {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) {γ : ℝ} (hγ : 0 < γ) :
    tGammaNorm X γ = 0 ↔ X = 0 := by
  constructor
  · intro hX
    have hN0 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
    have hN : (1 / (N₃ : ℝ)) ≠ 0 := by positivity
    have hsum : (∑ k : Fin N₃, matGammaNorm (fft3 X k) γ) = 0 :=
      (mul_eq_zero.mp hX).resolve_left hN
    have hk : ∀ k : Fin N₃, matGammaNorm (fft3 X k) γ = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ matGammaNorm_nonneg _ hγ)).mp hsum k
        (Finset.mem_univ k)
    apply fft3_injective
    funext k
    rw [fft3_zero, ← matGammaNorm_eq_zero_iff (fft3 X k) hγ]
    exact hk k
  · rintro rfl
    simp [tGammaNorm, matGammaNorm]

/-- Two-sided orthogonal invariance of `tGammaNorm`:
`tGammaNorm (tMul (tMul U X) (tTranspose V)) γ = tGammaNorm X γ`. -/
theorem tGammaNorm_orthogonal_mul {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    {U : Tensor3 N₁ N₁ N₃ ℝ} (hU : IsOrthogonalTensor U)
    (X : Tensor3 N₁ N₂ N₃ ℝ)
    {V : Tensor3 N₂ N₂ N₃ ℝ} (hV : IsOrthogonalTensor V) (γ : ℝ) :
    tGammaNorm (tMul (tMul U X) (tTranspose V)) γ = tGammaNorm X γ := by
  rw [tGammaNorm, tGammaNorm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUk : fft3 U k ∈ Matrix.unitaryGroup (Fin N₁) ℂ :=
    (isOrthogonalTensor_iff_unitary U).mp hU k
  have hVk : (fft3 V k)ᴴ ∈ Matrix.unitaryGroup (Fin N₂) ℂ :=
    Unitary.star_mem ((isOrthogonalTensor_iff_unitary V).mp hV k)
  simp only [matGammaNorm, fft3_tMul, fft3_tTranspose]
  have hsv : (Matrix.toEuclideanLin (fft3 U k * fft3 X k * (fft3 V k)ᴴ)).singularValues =
      (Matrix.toEuclideanLin (fft3 X k)).singularValues := by
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨(fft3 V k)ᴴ, hVk⟩,
      Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨fft3 U k, hUk⟩]
  simp_rw [hsv]

/-- As `γ → 0⁺`, `tGammaNorm X γ` converges to the average rank `tAvgRank X`. -/
theorem tendsto_tGammaNorm_nhdsWithin_zero {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) :
    Filter.Tendsto (fun γ ↦ tGammaNorm X γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (tAvgRank X)) := by
  rw [tAvgRank]
  refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
  have hslice : Filter.Tendsto (fun γ ↦ matGammaNorm (fft3 X k) γ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : Fin (min N₁ N₂),
        if (i : ℕ) < Matrix.rank (fft3 X k) then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    set σ := (Matrix.toEuclideanLin (fft3 X k)).singularValues i
    split_ifs with hi
    · have hlt : (i : ℕ) < Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (fft3 X k))) :=
        Matrix.rank_eq_finrank_range_toEuclideanLin (fft3 X k) ▸ hi
      have hσpos : 0 < σ :=
        (LinearMap.singularValues_pos_iff_lt_finrank_range _).mpr hlt
      have hnum : Tendsto (fun γ : ℝ ↦ (1 + γ) * σ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 + 0) * σ)) :=
        ((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).mul_const σ
      have hden : Tendsto (fun γ : ℝ ↦ γ + σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 + σ)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).add_const σ
      have hdiv : Tendsto (fun γ : ℝ ↦ (1 + γ) * σ / (γ + σ)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((1 + 0) * σ) / (0 + σ))) :=
        hnum.div hden (by linarith)
      rwa [add_zero, zero_add, one_mul, div_self hσpos.ne'] at hdiv
    · have hle : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (fft3 X k))) ≤ i := by
        rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp hi
      have hσ0 : σ = 0 := (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr hle
      simp [hσ0]
  have hsum_rank : (∑ i : Fin (min N₁ N₂),
      if (i : ℕ) < Matrix.rank (fft3 X k) then (1 : ℝ) else 0) =
      (Matrix.rank (fft3 X k) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < Matrix.rank (fft3 X k) then (1 : ℝ) else 0)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      (le_min (Matrix.rank_le_height (fft3 X k)) (Matrix.rank_le_width (fft3 X k)))
    rw [hd, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range (Matrix.rank (fft3 X k)),
        if x < Matrix.rank (fft3 X k) then (1 : ℝ) else 0) =
        ∑ _ ∈ Finset.range (Matrix.rank (fft3 X k)), (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)
    have h2 : (∑ x ∈ Finset.range d,
        if Matrix.rank (fft3 X k) + x < Matrix.rank (fft3 X k) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ ite_eq_right (fun h ↦ by omega)
    rw [h1, h2, add_zero]
    simp
  rwa [hsum_rank] at hslice

/-- When all mode-3 Fourier slices have equal rank, `tAvgRank X = tTubalRank X`. -/
theorem tAvgRank_eq_tTubalRank_of_const_rank {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) {r : ℕ} (hr : ∀ k : Fin N₃, Matrix.rank (fft3 X k) = r) :
    tAvgRank X = (tTubalRank X : ℝ) := by
  have hsup : tTubalRank X = r := by
    rw [tTubalRank]
    refine le_antisymm (Finset.sup_le fun k _ ↦ (hr k).le) ?_
    exact (hr 0).ge.trans
      (Finset.le_sup (f := fun k : Fin N₃ ↦ Matrix.rank (fft3 X k)) (Finset.mem_univ 0))
  rw [tAvgRank, hsup]
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (N₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₃)
  field_simp

/-- When all mode-3 Fourier slices have equal rank, `tGammaNorm X γ` converges to `tTubalRank X` as
`γ → 0⁺`. -/
theorem tGammaNorm_limit_zero_eq_tTubalRank {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) {r : ℕ} (hr : ∀ k : Fin N₃, Matrix.rank (fft3 X k) = r) :
    Filter.Tendsto (fun γ ↦ tGammaNorm X γ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tTubalRank X : ℝ)) := by
  rw [← tAvgRank_eq_tTubalRank_of_const_rank X hr]
  exact tendsto_tGammaNorm_nhdsWithin_zero X

/-- Concrete `1 × 1 × 2` real tensor witness with all entries equal to `1`, separating average rank
(`1 / 2`) from tubal rank (`1`). -/
@[expose]
def witnessAvgNeTubal : Tensor3 1 1 2 ℝ := fun _ _ _ ↦ 1

/-- Separation witness: on `witnessAvgNeTubal : Tensor3 1 1 2 ℝ`, `tAvgRank = 1 / 2 ≠ 1 =
tTubalRank`. -/
theorem witnessAvgNeTubal_tAvgRank_ne_tTubalRank :
    tAvgRank witnessAvgNeTubal = 1 / 2 ∧ (tTubalRank witnessAvgNeTubal : ℝ) = 1 ∧
      tAvgRank witnessAvgNeTubal ≠ (tTubalRank witnessAvgNeTubal : ℝ) := by
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h0_val : fft3 witnessAvgNeTubal 0 0 0 = 2 := by
    rw [fft3_apply, huniv2, Finset.sum_pair h01]
    simp [witnessAvgNeTubal]
    norm_num
  have h0_rk : Matrix.rank (fft3 witnessAvgNeTubal 0) = 1 := by
    refine le_antisymm (Matrix.rank_le_height (fft3 witnessAvgNeTubal 0)) ?_
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hne : Matrix.toEuclideanLin (fft3 witnessAvgNeTubal 0) ≠ 0 := by
      intro hzero
      have h00 := congrArg (fun f ↦ f (EuclideanSpace.single 0 1) 0) hzero
      simp [Matrix.toLpLin_apply, h0_val] at h00
    exact Nat.pos_of_ne_zero (fun h ↦ hne (LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp h)))
  have h1_val : fft3 witnessAvgNeTubal 1 0 0 = 0 := by
    rw [fft3_apply, huniv2, Finset.sum_pair h01]
    have h10 : (ZMod.finEquiv 2) 1 = (1 : ZMod 2) := by decide
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    simp only [witnessAvgNeTubal, Complex.ofReal_one, mul_one, neg_zero,
      AddChar.map_zero_eq_one, h10, hneg1]
    set z : ℂ := ZMod.stdAddChar (1 : ZMod 2)
    have hz_sq : z * z = 1 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← AddChar.map_add_eq_mul, h11, AddChar.map_zero_eq_one]
    have hz_ne : z ≠ 1 := by
      intro h1
      have hinj := ZMod.injective_stdAddChar (N := 2)
      have h10' : (1 : ZMod 2) = 0 := hinj (h1.trans (AddChar.map_zero_eq_one _).symm)
      exact absurd h10' (by decide)
    have hfac : (z - 1) * (z + 1) = 0 := by
      linear_combination hz_sq
    rw [add_comm]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz_ne)
  have h1_mat : fft3 witnessAvgNeTubal 1 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    exact h1_val
  have h1_rk : Matrix.rank (fft3 witnessAvgNeTubal 1) = 0 := by
    rw [h1_mat, Matrix.rank_zero]
  have huniv_fin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01_fin : (0 : Fin 2) ≠ 1 := by decide
  have havg : tAvgRank witnessAvgNeTubal = 1 / 2 := by
    rw [tAvgRank, huniv_fin, Finset.sum_pair h01_fin, h0_rk, h1_rk]
    norm_num
  have htub : tTubalRank witnessAvgNeTubal = 1 := by
    rw [tTubalRank, huniv_fin, Finset.sup_insert, Finset.sup_singleton, h0_rk, h1_rk]
    decide
  refine ⟨havg, by simp [htub], ?_⟩
  rw [havg, htub]
  norm_num

/-- As `γ → ∞`, `tGammaNorm X γ` converges to `(1 / (N₃ : ℝ)) * tNuclearNorm X`. -/
theorem tendsto_tGammaNorm_atTop {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Tensor3 N₁ N₂ N₃ ℝ) :
    Filter.Tendsto (fun γ ↦ tGammaNorm X γ) Filter.atTop
      (nhds ((1 / (N₃ : ℝ)) * tNuclearNorm X)) := by
  rw [tNuclearNorm]
  refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  set σ := (Matrix.toEuclideanLin (fft3 X k)).singularValues i
  have hev : (fun γ : ℝ ↦ (1 + γ) * σ / (γ + σ)) =ᶠ[Filter.atTop]
      fun γ : ℝ ↦ (γ⁻¹ + 1) * σ / (1 + σ * γ⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hσ := (Matrix.toEuclideanLin (fft3 X k)).singularValues_nonneg i
    have hden1 : γ + σ ≠ 0 := by linarith
    field_simp
  refine Tendsto.congr' hev.symm ?_
  have hnum : Tendsto (fun γ : ℝ ↦ (γ⁻¹ + 1) * σ) Filter.atTop (nhds ((0 + 1) * σ)) :=
    (tendsto_inv_atTop_zero.add_const 1).mul_const σ
  have hden : Tendsto (fun γ : ℝ ↦ 1 + σ * γ⁻¹) Filter.atTop (nhds (1 + σ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hdiv : Tendsto (fun γ : ℝ ↦ (γ⁻¹ + 1) * σ / (1 + σ * γ⁻¹)) Filter.atTop
      (nhds (((0 + 1) * σ) / (1 + σ * 0))) :=
    hnum.div hden (by norm_num)
  simpa using hdiv

/-! ### 3. Scalar and tensor t-Gamma proximal operators (Cai et al. 2019) -/

/-- Scalar t-Gamma proximal objective
`g_{s, ρ, γ}(ω) = (1 / 2) * (ω - s) ^ 2 + ρ * (1 + γ) * ω / (γ + ω)`. -/
@[expose]
noncomputable def scalarGammaProxObj (s ρ γ ω : ℝ) : ℝ :=
  (1 / 2) * (ω - s) ^ 2 + ρ * (1 + γ) * ω / (γ + ω)

/-- Fixed-point update map for the scalar t-Gamma proximal problem:
`Φ_{s, ρ, γ}(ω) = max (s - ρ * γ * (1 + γ) / (γ + ω) ^ 2) 0`. -/
@[expose]
noncomputable def gammaProxStep (s ρ γ ω : ℝ) : ℝ :=
  max (s - ρ * γ * (1 + γ) / (γ + ω) ^ 2) 0

private lemma scalarGammaProxObj_sub_eq {s ρ γ y ω : ℝ}
    (hy : γ + y ≠ 0) (hω : γ + ω ≠ 0) :
    scalarGammaProxObj s ρ γ y - scalarGammaProxObj s ρ γ ω =
      (y - ω) * ((y + ω) / 2 - s + ρ * γ * (1 + γ) / ((γ + y) * (γ + ω))) := by
  simp only [scalarGammaProxObj]
  field_simp
  ring

private lemma scalarGammaProxObj_lt_of_gt {s ρ γ ω : ℝ}
    (hs : 0 ≤ s) (hρ : 0 < ρ) (hγ : 0 < γ) (hω : s < ω) :
    scalarGammaProxObj s ρ γ s < scalarGammaProxObj s ρ γ ω := by
  have hs0 : γ + s ≠ 0 := by linarith
  have hω0 : γ + ω ≠ 0 := by linarith
  rw [← sub_pos, scalarGammaProxObj_sub_eq hω0 hs0]
  have h1 : 0 < ω - s := sub_pos.mpr hω
  have h2 : 0 < (ω + s) / 2 - s + ρ * γ * (1 + γ) / ((γ + ω) * (γ + s)) := by
    have hden1 : 0 < γ + ω := by linarith
    have hb : 0 < ρ * γ * (1 + γ) / ((γ + ω) * (γ + s)) := by positivity
    linarith
  exact mul_pos h1 h2

/-- Any global minimizer `ω ≥ 0` of `scalarGammaProxObj s ρ γ` lies in `Set.Icc 0 s` when
`0 ≤ s`, `0 < ρ`, and `0 < γ`. -/
theorem mem_Icc_of_isMinOn_scalarGammaProxObj {s ρ γ ω : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hγ : 0 < γ) (hω0 : ω ∈ Set.Ici (0 : ℝ))
    (hmin : IsMinOn (scalarGammaProxObj s ρ γ) (Set.Ici 0) ω) :
    ω ∈ Set.Icc 0 s := by
  refine ⟨hω0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hle := hmin (Set.mem_Ici.mpr hs)
  exact absurd (scalarGammaProxObj_lt_of_gt hs hρ hγ hlt) (not_lt.mpr hle)

/-- Global attainment on `Set.Ici 0` for `scalarGammaProxObj s ρ γ` whenever `0 < ρ` and `0 < γ`. -/
theorem exists_isMinOn_scalarGammaProxObj {s ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ ω ∈ Set.Ici (0 : ℝ), IsMinOn (scalarGammaProxObj s ρ γ) (Set.Ici 0) ω := by
  let M : ℝ := max s 0
  have hM0 : 0 ≤ M := le_max_right s 0
  have hMs : s ≤ M := le_max_left s 0
  have hcont : ContinuousOn (scalarGammaProxObj s ρ γ) (Set.Icc 0 M) := by
    refine ContinuousOn.add ?_ ?_
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
    · refine ContinuousOn.div
        ((continuous_const.mul continuous_id).continuousOn)
        ((continuous_const.add continuous_id).continuousOn)
        (fun x hx ↦ by linarith [hx.1])
  obtain ⟨ω, hωIcc, hωmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hM0) hcont
  refine ⟨ω, hωIcc.1, fun y hy ↦ ?_⟩
  by_cases hyM : y ≤ M
  · exact hωmin ⟨hy, hyM⟩
  · push Not at hyM
    have hM_lt : scalarGammaProxObj s ρ γ M < scalarGammaProxObj s ρ γ y := by
      have hMden : γ + M ≠ 0 := by linarith
      have hyden : γ + y ≠ 0 := by linarith
      rw [← sub_pos, scalarGammaProxObj_sub_eq hyden hMden]
      have h1 : 0 < y - M := sub_pos.mpr hyM
      have h2 : 0 < (y + M) / 2 - s + ρ * γ * (1 + γ) / ((γ + y) * (γ + M)) := by
        have hden1 : 0 < γ + y := by linarith
        have hb : 0 < ρ * γ * (1 + γ) / ((γ + y) * (γ + M)) := by positivity
        linarith
      exact mul_pos h1 h2
    exact (hωmin ⟨hM0, le_rfl⟩).trans hM_lt.le

/-- Every global minimizer `ω ∈ Set.Ici 0` of `scalarGammaProxObj s ρ γ` is a fixed point of
`gammaProxStep s ρ γ`. -/
theorem gammaProxStep_eq_self_of_isMinOn {s ρ γ ω : ℝ} (hγ : 0 < γ)
    (hω0 : ω ∈ Set.Ici (0 : ℝ))
    (hmin : IsMinOn (scalarGammaProxObj s ρ γ) (Set.Ici 0) ω) :
    gammaProxStep s ρ γ ω = ω := by
  have hω_nonneg : 0 ≤ ω := hω0
  set d : ℝ := ω - s + ρ * γ * (1 + γ) / (γ + ω) ^ 2
  have hd_eq : s - ρ * γ * (1 + γ) / (γ + ω) ^ 2 = ω - d := by
    simp only [d]
    ring
  have hd_nonneg : 0 ≤ d := by
    have ht_nonneg : ∀ t : ℝ, 0 < t →
        0 ≤ (2 * ω + t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω + t)) * (γ + ω)) := by
      intro t ht
      have hmem : ω + t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
      have hsub : 0 ≤ scalarGammaProxObj s ρ γ (ω + t) - scalarGammaProxObj s ρ γ ω :=
        sub_nonneg.mpr (hmin hmem)
      rw [scalarGammaProxObj_sub_eq (by linarith) (by linarith)] at hsub
      have hmul : 0 ≤ t * ((2 * ω + t) / 2 - s +
          ρ * γ * (1 + γ) / ((γ + (ω + t)) * (γ + ω))) := by
        calc 0 ≤ (ω + t - ω) * ((ω + t + ω) / 2 - s +
              ρ * γ * (1 + γ) / ((γ + (ω + t)) * (γ + ω))) := hsub
          _ = _ := by ring
      exact nonneg_of_mul_nonneg_right hmul ht
    have htend : Tendsto
        (fun t : ℝ ↦ (2 * ω + t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω + t)) * (γ + ω)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
      have hcont : ContinuousAt
          (fun t : ℝ ↦ (2 * ω + t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω + t)) * (γ + ω))) 0 := by
        refine ContinuousAt.add ?_ ?_
        · exact (((continuous_const.add continuous_id).div_const 2).sub
            continuous_const).continuousAt
        · refine ContinuousAt.div continuousAt_const ?_ (by positivity)
          exact ((continuous_const.add (continuous_const.add continuous_id)).mul
            continuous_const).continuousAt
      have hd0 : (2 * ω + 0) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω + 0)) * (γ + ω)) = d := by
        simp only [d]
        ring
      rw [← hd0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun t ht ↦ ht_nonneg t (Set.mem_Ioi.mp ht)))
  rw [gammaProxStep, hd_eq]
  rcases eq_or_lt_of_le hω_nonneg with rfl | hω_pos
  · simp [hd_nonneg]
  · have hd_nonpos : d ≤ 0 := by
      have ht_nonpos : ∀ t ∈ Set.Ioo 0 ω,
          (2 * ω - t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω)) ≤ 0 := by
        rintro t ⟨ht0, htω⟩
        have hmem : ω - t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
        have hsub : 0 ≤ scalarGammaProxObj s ρ γ (ω - t) - scalarGammaProxObj s ρ γ ω :=
          sub_nonneg.mpr (hmin hmem)
        rw [scalarGammaProxObj_sub_eq (by linarith) (by linarith)] at hsub
        have hmul : 0 ≤ (-t) * ((2 * ω - t) / 2 - s +
            ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω))) := by
          calc 0 ≤ (ω - t - ω) * ((ω - t + ω) / 2 - s +
                ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω))) := hsub
            _ = _ := by ring
        linarith [nonpos_of_mul_nonneg_right hmul (by linarith : -t < 0)]
      have htend : Tendsto
          (fun t : ℝ ↦ (2 * ω - t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
        have hcont : ContinuousAt
            (fun t : ℝ ↦ (2 * ω - t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω)))
            0 := by
          refine ContinuousAt.add ?_ ?_
          · exact (((continuous_const.sub continuous_id).div_const 2).sub
              continuous_const).continuousAt
          · refine ContinuousAt.div continuousAt_const ?_ (by positivity)
            exact ((continuous_const.add (continuous_const.sub continuous_id)).mul
              continuous_const).continuousAt
        have hd0 : (2 * ω - 0) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω - 0)) * (γ + ω)) = d := by
          simp only [d]
          ring
        rw [← hd0]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hmem_Ioo : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) →
          (2 * ω - t) / 2 - s + ρ * γ * (1 + γ) / ((γ + (ω - t)) * (γ + ω)) ≤ 0 := by
        filter_upwards [Iio_mem_nhds hω_pos] with t ht hgt
        exact ht_nonpos t ⟨Set.mem_Ioi.mp hgt, Set.mem_Iio.mp ht⟩
      exact le_of_tendsto htend (eventually_nhdsWithin_iff.mpr hmem_Ioo)
    have hd0 : d = 0 := le_antisymm hd_nonpos hd_nonneg
    rw [hd0, sub_zero, max_eq_left hω_pos.le]

/-- **Topkis crossing inequality** for `scalarGammaProxObj`: for any `s₁, s₂` and minimizers
`ω₁, ω₂ ≥ 0`, `0 ≤ (s₂ - s₁) * (ω₂ - ω₁)`. -/
theorem topkis_crossing_scalarGammaProxObj {s₁ s₂ ρ γ ω₁ ω₂ : ℝ}
    (hω₁ : ω₁ ∈ Set.Ici (0 : ℝ)) (hω₂ : ω₂ ∈ Set.Ici (0 : ℝ))
    (hmin₁ : IsMinOn (scalarGammaProxObj s₁ ρ γ) (Set.Ici 0) ω₁)
    (hmin₂ : IsMinOn (scalarGammaProxObj s₂ ρ γ) (Set.Ici 0) ω₂) :
    0 ≤ (s₂ - s₁) * (ω₂ - ω₁) := by
  have h1 : 0 ≤ scalarGammaProxObj s₁ ρ γ ω₂ - scalarGammaProxObj s₁ ρ γ ω₁ :=
    sub_nonneg.mpr (hmin₁ hω₂)
  have h2 : 0 ≤ scalarGammaProxObj s₂ ρ γ ω₁ - scalarGammaProxObj s₂ ρ γ ω₂ :=
    sub_nonneg.mpr (hmin₂ hω₁)
  have hid : (scalarGammaProxObj s₁ ρ γ ω₂ - scalarGammaProxObj s₁ ρ γ ω₁) +
      (scalarGammaProxObj s₂ ρ γ ω₁ - scalarGammaProxObj s₂ ρ γ ω₂) =
      (s₂ - s₁) * (ω₂ - ω₁) := by
    simp only [scalarGammaProxObj]
    ring
  linarith

/-- **Monotonicity of global minimizers** of `scalarGammaProxObj` with respect to `s`:
if `s₁ < s₂` and `ω₁, ω₂ ≥ 0` minimize `scalarGammaProxObj s₁ ρ γ` and `scalarGammaProxObj s₂ ρ γ`,
then `ω₁ ≤ ω₂`. -/
theorem mono_scalarGammaProxObj_minimizer {s₁ s₂ ρ γ ω₁ ω₂ : ℝ} (hs : s₁ < s₂)
    (hω₁ : ω₁ ∈ Set.Ici (0 : ℝ)) (hω₂ : ω₂ ∈ Set.Ici (0 : ℝ))
    (hmin₁ : IsMinOn (scalarGammaProxObj s₁ ρ γ) (Set.Ici 0) ω₁)
    (hmin₂ : IsMinOn (scalarGammaProxObj s₂ ρ γ) (Set.Ici 0) ω₂) :
    ω₁ ≤ ω₂ := by
  have hcross := topkis_crossing_scalarGammaProxObj hω₁ hω₂ hmin₁ hmin₂
  have hdiff : 0 ≤ ω₂ - ω₁ := nonneg_of_mul_nonneg_right hcross (sub_pos.mpr hs)
  linarith

private lemma gammaProxStep_mono_on {s ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gammaProxStep s ρ γ x ≤ gammaProxStep s ρ γ y := by
  rw [gammaProxStep, gammaProxStep]
  refine max_le_max ?_ le_rfl
  have hden1 : 0 < γ + x := by linarith
  have hden2 : γ + x ≤ γ + y := by linarith
  have hsq : (γ + x) ^ 2 ≤ (γ + y) ^ 2 := pow_le_pow_left₀ hden1.le hden2 2
  have hnum : 0 < ρ * γ * (1 + γ) := by positivity
  have hdiv : ρ * γ * (1 + γ) / (γ + y) ^ 2 ≤ ρ * γ * (1 + γ) / (γ + x) ^ 2 :=
    div_le_div_of_nonneg_left hnum.le (sq_pos_of_pos hden1) hsq
  linarith

private lemma gammaProxStep_mem_Icc {s ρ γ ω : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hω : 0 ≤ ω) :
    gammaProxStep s ρ γ ω ∈ Set.Icc 0 s := by
  refine ⟨le_max_right _ _, max_le ?_ hs⟩
  have hpos : 0 < ρ * γ * (1 + γ) / (γ + ω) ^ 2 := by positivity
  linarith

/-- For `0 ≤ s`, `0 < ρ`, and `0 < γ`, every iterate `(gammaProxStep s ρ γ)^[k] 0` lies in
`Set.Icc 0 s`. -/
theorem iterate_gammaProxStep_zero_mem_Icc {s ρ γ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hγ : 0 < γ) (k : ℕ) :
    (gammaProxStep s ρ γ)^[k] 0 ∈ Set.Icc 0 s := by
  induction k with
  | zero => exact ⟨le_rfl, hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gammaProxStep_mem_Icc hs hρ hγ ih.1

/-- For `0 ≤ s`, `0 < ρ`, and `0 < γ`, the sequence `k ↦ (gammaProxStep s ρ γ)^[k] 0` is monotone
increasing. -/
theorem monotone_iterate_gammaProxStep_zero {s ρ γ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hγ : 0 < γ) :
    Monotone fun k : ℕ ↦ (gammaProxStep s ρ γ)^[k] 0 := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact le_max_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gammaProxStep_mono_on hρ hγ (iterate_gammaProxStep_zero_mem_Icc hs hρ hγ k).1 ih

/-- **Fixed-point convergence of the scalar t-Gamma proximal iteration** (Cai et al. 2019):
for `0 ≤ s`, `0 < ρ`, and `0 < γ`, the monotone sequence `k ↦ (gammaProxStep s ρ γ)^[k] 0`
converges to a fixed point `ωstar ∈ Set.Icc 0 s` of `gammaProxStep s ρ γ`. -/
theorem tendsto_iterate_gammaProxStep_zero {s ρ γ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hγ : 0 < γ) :
    ∃ ωstar ∈ Set.Icc 0 s, gammaProxStep s ρ γ ωstar = ωstar ∧
      Filter.Tendsto (fun k : ℕ ↦ (gammaProxStep s ρ γ)^[k] 0) Filter.atTop (nhds ωstar) := by
  let seq : ℕ → ℝ := fun k ↦ (gammaProxStep s ρ γ)^[k] 0
  have hmono : Monotone seq := monotone_iterate_gammaProxStep_zero hs hρ hγ
  have hbdd : BddAbove (Set.range seq) :=
    ⟨s, by rintro _ ⟨k, rfl⟩; exact (iterate_gammaProxStep_zero_mem_Icc hs hρ hγ k).2⟩
  let ωstar : ℝ := ⨆ k, seq k
  have hlim : Tendsto seq Filter.atTop (nhds ωstar) := tendsto_atTop_ciSup hmono hbdd
  have hmem : ωstar ∈ Set.Icc 0 s := by
    refine ⟨?_, ?_⟩
    · exact ge_of_tendsto' hlim fun k ↦ (iterate_gammaProxStep_zero_mem_Icc hs hρ hγ k).1
    · exact le_of_tendsto' hlim fun k ↦ (iterate_gammaProxStep_zero_mem_Icc hs hρ hγ k).2
  have hcont : ContinuousAt (gammaProxStep s ρ γ) ωstar := by
    have hmax : Continuous (fun y : ℝ ↦ max y 0) := continuous_id.max continuous_const
    have hden_pos : 0 < γ + ωstar := by linarith [hmem.1]
    refine hmax.continuousAt.comp ?_
    refine ContinuousAt.sub continuousAt_const ?_
    refine ContinuousAt.div continuousAt_const ?_ (pow_ne_zero 2 hden_pos.ne')
    exact ((continuous_const.add continuous_id).pow 2).continuousAt
  have hstep : Tendsto (fun k : ℕ ↦ gammaProxStep s ρ γ (seq k)) Filter.atTop
      (nhds (gammaProxStep s ρ γ ωstar)) :=
    hcont.tendsto.comp hlim
  have hshift : Tendsto (fun k : ℕ ↦ gammaProxStep s ρ γ (seq k)) Filter.atTop (nhds ωstar) := by
    have hseq : (fun k : ℕ ↦ gammaProxStep s ρ γ (seq k)) = fun k ↦ seq (k + 1) := by
      ext k
      exact (Function.iterate_succ_apply' (gammaProxStep s ρ γ) k 0).symm
    rw [hseq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hlim
  exact ⟨ωstar, hmem, tendsto_nhds_unique hstep hshift, hlim⟩

private lemma frobenius_norm_sq_rectDiag_sub {m n : ℕ} (a b : Fin n → ℝ) :
    ‖(Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (a j : ℂ) else 0) -
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (b j : ℂ) else 0)‖ ^ 2 =
      ∑ l : Fin (min m n), (a ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩ -
        b ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have h1 : (∑ i : Fin m, ∑ j : Fin n, Complex.normSq
      (((Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (a j : ℂ) else 0) -
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (b j : ℂ) else 0)) i j)) =
      ∑ i : Fin m, if h : (i : ℕ) < n then (a ⟨i, h⟩ - b ⟨i, h⟩) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩
        (fun j _ hj ↦ by simp [show (i : ℕ) ≠ j from fun h' ↦ hj (Fin.ext h'.symm)])
        (by simp)]
      simp only [Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sub,
        Complex.normSq_ofReal]
      ring
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show (i : ℕ) ≠ j from fun h' ↦ hi (h' ▸ j.isLt)]
  let term : ℕ → ℝ := fun k ↦ if h : k < n then (a ⟨k, h⟩ - b ⟨k, h⟩) ^ 2 else 0
  rw [h1, Fin.sum_univ_eq_sum_range term]
  have hR : (∑ l : Fin (min m n), (a ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩ -
      b ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩) ^ 2) =
      ∑ k ∈ Finset.range (min m n), term k := by
    rw [← Fin.sum_univ_eq_sum_range term]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : (l : ℕ) < n := lt_of_lt_of_le l.isLt (min_le_right m n)
    simp only [term, dite_eq_left hl]
  rw [hR]
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
    rw [min_eq_right hnm, hd, Finset.sum_range_add]
    have htail : ∑ k ∈ Finset.range d, term (n + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ dite_eq_right (fun h ↦ by omega)
    rw [htail, add_zero]

private lemma slice_tGammaProxObj_le {N₁ N₂ : ℕ} {ρ γ : ℝ} {ωStar : ℝ → ℝ}
    (hω_min : ∀ s : ℝ, IsMinOn (scalarGammaProxObj s ρ γ) (Set.Ici 0) (ωStar s))
    (A B C : Matrix (Fin N₁) (Fin N₂) ℂ)
    (hFrob : ‖A - B‖ ^ 2 = ∑ l : Fin (min N₁ N₂),
      ((Matrix.toEuclideanLin A).singularValues l -
        ωStar ((Matrix.toEuclideanLin A).singularValues l)) ^ 2)
    (hB_sv : ∀ l : Fin (min N₁ N₂),
      (Matrix.toEuclideanLin B).singularValues l =
        ωStar ((Matrix.toEuclideanLin A).singularValues l)) :
    (1 / 2) * ‖A - B‖ ^ 2 + ρ * matGammaNorm B γ ≤
      (1 / 2) * ‖A - C‖ ^ 2 + ρ * matGammaNorm C γ := by
  rw [hFrob]
  simp only [matGammaNorm, hB_sv, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpt : (∑ l : Fin (min N₁ N₂),
      ((1 / 2) * ((Matrix.toEuclideanLin A).singularValues l -
        ωStar ((Matrix.toEuclideanLin A).singularValues l)) ^ 2 +
        ρ * ((1 + γ) * ωStar ((Matrix.toEuclideanLin A).singularValues l) /
          (γ + ωStar ((Matrix.toEuclideanLin A).singularValues l))))) ≤
      ∑ l : Fin (min N₁ N₂),
        ((1 / 2) * ((Matrix.toEuclideanLin A).singularValues l -
          (Matrix.toEuclideanLin C).singularValues l) ^ 2 +
          ρ * ((1 + γ) * (Matrix.toEuclideanLin C).singularValues l /
            (γ + (Matrix.toEuclideanLin C).singularValues l))) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    set s := (Matrix.toEuclideanLin A).singularValues l
    set t := (Matrix.toEuclideanLin C).singularValues l
    have hmin_l := hω_min s
      (Set.mem_Ici.mpr ((Matrix.toEuclideanLin C).singularValues_nonneg l))
    dsimp only [scalarGammaProxObj] at hmin_l
    calc (1 / 2) * (s - ωStar s) ^ 2 + ρ * ((1 + γ) * ωStar s / (γ + ωStar s))
        = (1 / 2) * (ωStar s - s) ^ 2 + ρ * (1 + γ) * ωStar s / (γ + ωStar s) := by ring
      _ ≤ (1 / 2) * (t - s) ^ 2 + ρ * (1 + γ) * t / (γ + t) := hmin_l
      _ = (1 / 2) * (s - t) ^ 2 + ρ * ((1 + γ) * t / (γ + t)) := by ring
  refine hpt.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
    A C (k := min N₁ N₂)
  exact add_le_add (mul_le_mul_of_nonneg_left hhw (by norm_num)) le_rfl

/-- **Tensor t-Gamma proximal optimality theorem** (Cai et al. 2019):
given `F : Tensor3 N₁ N₂ N₃ ℝ` (`[NeZero N₃]`), `0 < ρ`, and `0 < γ`, there exist orthogonal
tensors `U`, `V` and f-diagonal real tensors `S`, `Ω` forming a T-SVD
`F = tMul (tMul U S) (tTranspose V)` such that each Fourier diagonal entry `fft3 Ω k i j`
(`(i : ℕ) = j`) is real, nonnegative, and a fixed point of
`gammaProxStep (fft3 S k i j).re ρ γ`, and `T* = tMul (tMul U Ω) (tTranspose V)` globally
minimizes `(1 / 2) * tFrobNormSq (F - T) + ρ * tGammaNorm T γ` over all
`T : Tensor3 N₁ N₂ N₃ ℝ`. -/
theorem exists_isMin_tGammaProxObj {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (F : Tensor3 N₁ N₂ N₃ ℝ) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ (U : Tensor3 N₁ N₁ N₃ ℝ) (S Ω : Tensor3 N₁ N₂ N₃ ℝ) (V : Tensor3 N₂ N₂ N₃ ℝ),
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonal S ∧
        F = tMul (tMul U S) (tTranspose V) ∧ IsFDiagonal Ω ∧
        (∀ (k : Fin N₃) (i : Fin N₁) (j : Fin N₂), (i : ℕ) = j →
          0 ≤ (fft3 Ω k i j).re ∧ (fft3 Ω k i j).im = 0 ∧
            gammaProxStep (fft3 S k i j).re ρ γ (fft3 Ω k i j).re = (fft3 Ω k i j).re) ∧
        ∀ T : Tensor3 N₁ N₂ N₃ ℝ,
          (1 / 2) * tFrobNormSq (F - tMul (tMul U Ω) (tTranspose V)) +
            ρ * tGammaNorm (tMul (tMul U Ω) (tTranspose V)) γ ≤
          (1 / 2) * tFrobNormSq (F - T) + ρ * tGammaNorm T γ := by
  classical
  -- Step 1: Extract T-SVD of F and a monotone scalar proximal minimizer selector ωStar.
  obtain ⟨U, S, V, hU, hV, hS, hF, hS_sv⟩ := exists_tsvd F
  let ωStar : ℝ → ℝ := fun s ↦
    Classical.choose (exists_isMinOn_scalarGammaProxObj (s := s) hρ hγ)
  have hω_nonneg : ∀ s : ℝ, 0 ≤ ωStar s := fun s ↦
    (Classical.choose_spec (exists_isMinOn_scalarGammaProxObj (s := s) hρ hγ)).1
  have hω_min : ∀ s : ℝ, IsMinOn (scalarGammaProxObj s ρ γ) (Set.Ici 0) (ωStar s) := fun s ↦
    (Classical.choose_spec (exists_isMinOn_scalarGammaProxObj (s := s) hρ hγ)).2
  have hω_zero : ωStar 0 = 0 := by
    have hmem := mem_Icc_of_isMinOn_scalarGammaProxObj le_rfl hρ hγ (hω_nonneg 0) (hω_min 0)
    exact le_antisymm hmem.2 hmem.1
  have hω_mono : Monotone ωStar := by
    intro s₁ s₂ hs
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · exact mono_scalarGammaProxObj_minimizer hlt (hω_nonneg s₁) (hω_nonneg s₂)
        (hω_min s₁) (hω_min s₂)
  -- Step 2: Construct conjugate-symmetric Fourier slices Ωhat and real f-diagonal tensor Ω.
  let Ωhat : Fin N₃ → Matrix (Fin N₁) (Fin N₂) ℂ := fun k ↦
    Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
      if (i : ℕ) = j then
        (ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues j) : ℂ)
      else 0
  have hΩ_conj : ∀ m : ZMod N₃, Ωhat ((ZMod.finEquiv N₃).symm (-m)) =
      (Ωhat ((ZMod.finEquiv N₃).symm m)).map star := by
    intro m
    have hsv_neg :
        (Matrix.toEuclideanLin (fft3 F ((ZMod.finEquiv N₃).symm (-m)))).singularValues =
        (Matrix.toEuclideanLin (fft3 F ((ZMod.finEquiv N₃).symm m))).singularValues := by
      rw [fft3_neg_eq_map_star, singularValues_toEuclideanLin_map_star]
    ext i j
    simp only [Ωhat, Matrix.map_apply, Matrix.of_apply, hsv_neg]
    split_ifs <;> simp
  let Ω : Tensor3 N₁ N₂ N₃ ℝ := (ifft3 Ωhat).map Complex.re
  have hΩ_fft : ∀ k : Fin N₃, fft3 Ω k = Ωhat k := fun k ↦
    congrFun (fft3_ifft3 hΩ_conj) k
  have hΩ_diag : IsFDiagonal Ω := by
    rw [isFDiagonal_iff_fft3]
    intro k i j hij
    rw [hΩ_fft k]
    simp [Ωhat, hij]
  have hΩ_fp : ∀ (k : Fin N₃) (i : Fin N₁) (j : Fin N₂), (i : ℕ) = j →
      0 ≤ (fft3 Ω k i j).re ∧ (fft3 Ω k i j).im = 0 ∧
        gammaProxStep (fft3 S k i j).re ρ γ (fft3 Ω k i j).re = (fft3 Ω k i j).re := by
    intro k i j hij
    have hΩ_ij : fft3 Ω k i j =
        (ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues j) : ℂ) := by
      rw [hΩ_fft k]
      simp [Ωhat, hij]
    have hS_ij : fft3 S k i j =
        ((Matrix.toEuclideanLin (fft3 F k)).singularValues j : ℂ) := by
      rw [hS_sv k i j]
      simp [hij]
    rw [hΩ_ij, hS_ij]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hω_nonneg _, trivial, gammaProxStep_eq_self_of_isMinOn hγ (hω_nonneg _) (hω_min _)⟩
  -- Step 3: Form candidate Tstar and identify singular values and Frobenius error of each slice.
  let Tstar : Tensor3 N₁ N₂ N₃ ℝ := tMul (tMul U Ω) (tTranspose V)
  refine ⟨U, S, Ω, V, hU, hV, hS, hF, hΩ_diag, hΩ_fp, fun T ↦ ?_⟩
  have hUk : ∀ k : Fin N₃, fft3 U k ∈ Matrix.unitaryGroup (Fin N₁) ℂ :=
    (isOrthogonalTensor_iff_unitary U).mp hU
  have hVk : ∀ k : Fin N₃, fft3 V k ∈ Matrix.unitaryGroup (Fin N₂) ℂ :=
    (isOrthogonalTensor_iff_unitary V).mp hV
  have hTstar_sv : ∀ k : Fin N₃, ∀ j : Fin N₂,
      (Matrix.toEuclideanLin (fft3 Tstar k)).singularValues j =
        ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues j) := by
    intro k j
    have hfact : fft3 Tstar k = fft3 U k * Ωhat k * (fft3 V k)ᴴ := by
      simp only [Tstar, fft3_tMul, fft3_tTranspose, hΩ_fft]
    refine singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
      (fft3 Tstar k)
      (fun j ↦ ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues j))
      (fun j ↦ hω_nonneg _)
      (fun a b hab ↦ hω_mono (LinearMap.singularValues_antitone _ hab))
      (fun j hj ↦ by
        have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin N₁)) ≤ j := by
          simpa [finrank_euclideanSpace] using hj
        rw [LinearMap.singularValues_of_finrank_le_right _ hfr, hω_zero])
      ⟨fft3 U k, hUk k⟩ ⟨fft3 V k, hVk k⟩ hfact j
  have hTstar_sv' : ∀ k : Fin N₃, ∀ l : Fin (min N₁ N₂),
      (Matrix.toEuclideanLin (fft3 Tstar k)).singularValues l =
        ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues l) := fun k l ↦
    hTstar_sv k ⟨l, lt_of_lt_of_le l.isLt (min_le_right N₁ N₂)⟩
  have hFrob_Tstar : ∀ k : Fin N₃,
      ‖fft3 F k - fft3 Tstar k‖ ^ 2 = ∑ l : Fin (min N₁ N₂),
        ((Matrix.toEuclideanLin (fft3 F k)).singularValues l -
          ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues l)) ^ 2 := by
    intro k
    have hdiff : fft3 F k - fft3 Tstar k =
        fft3 U k * (fft3 S k - fft3 Ω k) * (fft3 V k)ᴴ := by
      have hF' : fft3 F k = fft3 U k * fft3 S k * (fft3 V k)ᴴ := by
        conv_lhs => rw [hF]
        simp only [fft3_tMul, fft3_tTranspose]
      have hT' : fft3 Tstar k = fft3 U k * fft3 Ω k * (fft3 V k)ᴴ := by
        simp only [Tstar, fft3_tMul, fft3_tTranspose]
      rw [hF', hT', Matrix.mul_sub, Matrix.sub_mul]
    have hVk' : (fft3 V k)ᴴ ∈ Matrix.unitaryGroup (Fin N₂) ℂ := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem (hVk k)
    rw [hdiff, frobenius_norm_sq_mul_unitary _ _ hVk',
      frobenius_norm_sq_unitary_mul _ (hUk k) _]
    have hS_mat : fft3 S k = Matrix.of fun (i : Fin N₁) (j : Fin N₂) ↦
        if (i : ℕ) = j then ((Matrix.toEuclideanLin (fft3 F k)).singularValues j : ℂ) else 0 := by
      ext i j
      exact hS_sv k i j
    rw [hS_mat, hΩ_fft k]
    dsimp only [Ωhat]
    simpa using frobenius_norm_sq_rectDiag_sub (m := N₁) (n := N₂)
      (fun j : Fin N₂ ↦ (Matrix.toEuclideanLin (fft3 F k)).singularValues j)
      (fun j : Fin N₂ ↦ ωStar ((Matrix.toEuclideanLin (fft3 F k)).singularValues j))
  -- Step 4: Compare objectives slice-by-slice via Hoffman–Wielandt and aggregate via Parseval.
  have hslice_le : ∀ k : Fin N₃,
      (1 / 2) * ‖fft3 (F - Tstar) k‖ ^ 2 + ρ * matGammaNorm (fft3 Tstar k) γ ≤
        (1 / 2) * ‖fft3 (F - T) k‖ ^ 2 + ρ * matGammaNorm (fft3 T k) γ := by
    intro k
    rw [fft3_sub, fft3_sub]
    exact slice_tGammaProxObj_le hω_min (fft3 F k) (fft3 Tstar k) (fft3 T k)
      (hFrob_Tstar k) (hTstar_sv' k)
  rw [tFrobNormSq_eq_div_sum_fft3, tFrobNormSq_eq_div_sum_fft3, tGammaNorm, tGammaNorm]
  have hN3 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
  have hN : (0 : ℝ) < 1 / (N₃ : ℝ) := by positivity
  have hL : (1 / 2) * ((1 / (N₃ : ℝ)) * ∑ k : Fin N₃, ‖fft3 (F - Tstar) k‖ ^ 2) +
      ρ * ((1 / (N₃ : ℝ)) * ∑ k : Fin N₃, matGammaNorm (fft3 Tstar k) γ) =
      (1 / (N₃ : ℝ)) * ∑ k : Fin N₃,
        ((1 / 2) * ‖fft3 (F - Tstar) k‖ ^ 2 + ρ * matGammaNorm (fft3 Tstar k) γ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hR : (1 / 2) * ((1 / (N₃ : ℝ)) * ∑ k : Fin N₃, ‖fft3 (F - T) k‖ ^ 2) +
      ρ * ((1 / (N₃ : ℝ)) * ∑ k : Fin N₃, matGammaNorm (fft3 T k) γ) =
      (1 / (N₃ : ℝ)) * ∑ k : Fin N₃,
        ((1 / 2) * ‖fft3 (F - T) k‖ ^ 2 + ρ * matGammaNorm (fft3 T k) γ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hslice_le k) hN.le

end Matrix.TProduct

end
