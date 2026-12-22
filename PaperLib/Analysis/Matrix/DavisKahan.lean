/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# One-Dimensional Symmetric Davis–Kahan Theorem (Yu–Wang–Samworth Form)

This module develops the one-dimensional symmetric Davis–Kahan eigenvector perturbation theorem in
the variant of Yu, Wang, and Samworth (2015, Corollary 1) for real symmetric matrices over any
finite index type `ι : Type*` as well as sorted `Fin M` eigendecompositions:

1. **Optimal sign alignment in Euclidean space**: for unit vectors `u, v : EuclideanSpace ℝ ι`,
   choosing `s ∈ {1, -1}` to align `⟪u, v⟫_ℝ` satisfies `‖u - s • v‖ ^ 2 = 2 * (1 - |⟪u, v⟫_ℝ|)`
   and `‖u - s • v‖ ≤ √2 * Real.sin (Submodule.vecAngle ℝ u v)`.
2. **One-dimensional Yu–Wang–Samworth bound (operator norm, Frobenius norm, and `ℓ∞`)**: for
   real symmetric matrices `A` and `Ahat`, an orthonormal eigenbasis `(v, lam)` of `A`, a unit
   eigenvector `vhat` of `Ahat` with eigenvalue `μ` satisfying
   `|μ - lam j| ≤ ‖Ahat - A‖` (for the `ℓ²` operator norm `Matrix.Norms.L2Operator`), and a
   positive gap `0 < δ ≤ |lam k - lam j|` (`k ≠ j`), there exists `s ∈ {1, -1}` with
   `‖vhat - s • v j‖ ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ` (in `ℓ²` operator norm),
   hence `‖vhat - s • v j‖ ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ` (in Frobenius norm) and
   coordinatewise `|vhat i - s * v j i| ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ`.
3. **Antitone neighbor spectral gaps and sorted eigendecompositions**: equivalence between
   `∀ k ≠ j, δ ≤ |lam k - lam j|` and neighbor differences `min (λ_{j-1} - λ_j, λ_j - λ_{j+1})`
   for antitone spectra, `ENNReal` infinite-boundary gap `Matrix.eigenNeighborGap` (with
   `λ_{-1} = ∞`, `λ_M = -∞`), sorted `Fin M` orthogonal eigendecomposition versions (with `M = 1`),
   and `2 × 2` nontrivial witnesses.

## Main declarations

* `EuclideanSpace.exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle`
* `Matrix.antitone_forall_ne_abs_sub_ge_iff`, `Matrix.eigenNeighborGap`,
  `Matrix.eigenNeighborGap_def`
* `Matrix.yuWangSamworth_oneDim_opNorm`, `Matrix.yuWangSamworth_oneDim_frobenius`,
  `Matrix.yuWangSamworth_oneDim_entrywise`
* `Matrix.yuWangSamworth_sorted_fin`, `Matrix.yuWangSamworth_sorted_fin_of_dotProduct_nonneg`,
  `Matrix.yuWangSamworth_sorted_ennreal`,
  `Matrix.yuWangSamworth_sorted_ennreal_of_dotProduct_nonneg`
* `Matrix.finTwo_yuWangSamworth_witness`, `Matrix.finTwo_yuWangSamworth_sorted_witness`,
  `Matrix.finOne_unit_eigenvector_aligned`

## References

* Jan O. Bauer, *Correlation Based Principal Loading Analysis*, arXiv:2102.09912 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

/-! ### Private algebraic and spectral helpers -/

private lemma two_mul_sqrt_two_eq_rpow : (2 : ℝ) * √2 = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hpow : ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [hpow, Real.rpow_add zero_lt_two, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma toEuclideanLin_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {lam : ι → ℝ}
    (hAv : ∀ k, A *ᵥ (v k).ofLp = lam k • (v k).ofLp) (k : ι) :
    A.toEuclideanLin (v k) = lam k • v k := by
  ext i
  exact congrFun (hAv k) i

private lemma columnBasis_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    ∃ b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), ∀ k i, b k i = U i k := by
  have hUu : U ∈ Matrix.unitaryGroup ι ℝ := hU
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hUu⟩
  refine ⟨(EuclideanSpace.basisFun ι ℝ).map e, fun k i ↦ ?_⟩
  rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  have hs := Matrix.UnitaryGroup.toLinearIsometryEquiv_single ⟨U, hUu⟩ k
  change (e (EuclideanSpace.single k 1)) i = U i k
  rw [hs]
  rfl

private lemma eigenvalues₀_eq_of_orthogonal_antitone {M : ℕ}
    {A U : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) {lam : Fin M → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin M) ℝ) (hanti : Antitone lam)
    (hdecomp : A = U * Matrix.diagonal lam * Uᵀ) :
    hA.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin M).symm = lam := by
  obtain ⟨b, hb⟩ := columnBasis_of_orthogonal hU
  let w : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) := b
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hAw : ∀ k, A.toEuclideanLin (w k) = lam k • w k := by
    intro k
    ext i
    have hmul : A *ᵥ (w k).ofLp = lam k • (w k).ofLp := by
      have hcol : (w k).ofLp = U.col k := funext fun r ↦ hb k r
      rw [hcol, hdecomp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hUt_col : Uᵀ *ᵥ U.col k = Pi.single k 1 := by
        ext r
        have h1 : (Uᵀ * U) r k = (1 : Matrix (Fin M) (Fin M) ℝ) r k := by rw [hUtU]
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
          Matrix.col, eq_comm] using h1
      rw [hUt_col, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single]
      simp [Matrix.col]
    exact congrFun hmul i
  let eCard : Fin M ≃ Fin (Fintype.card (Fin M)) := finCongr (Fintype.card_fin M).symm
  let w0 : OrthonormalBasis (Fin (Fintype.card (Fin M))) ℝ (EuclideanSpace ℝ (Fin M)) :=
    w.reindex eCard
  have hanti0 : Antitone (lam ∘ eCard.symm) := fun i j hij ↦
    hanti (Fin.mk_le_mk.mpr hij)
  have hAw0 : ∀ k, A.toEuclideanLin (w0.toBasis k) = (lam (eCard.symm k)) • w0.toBasis k :=
    fun k ↦ by simpa [w0] using hAw (eCard.symm k)
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have heq := hsymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w0.toBasis hanti0 hAw0
  funext k
  have hk := congrFun heq (eCard k)
  simpa [Matrix.IsHermitian.eigenvalues₀, eCard] using hk

/-! ### 1. Sign-aligned `L²` vs `sin θ` bound for unit vectors -/

namespace EuclideanSpace

open scoped RealInnerProductSpace

/-- Given two unit vectors `u, v : EuclideanSpace ℝ ι`, there exists `s ∈ {1, -1}` (namely the
sign of `⟪u, v⟫_ℝ`) such that `‖u - s • v‖ ^ 2 = 2 * (1 - |⟪u, v⟫_ℝ|)`,
`‖u - s • v‖ ≤ √2`, and `‖u - s • v‖ ≤ √2 * Real.sin (Submodule.vecAngle ℝ u v)`. -/
theorem exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖u - s • v‖ ^ 2 = 2 * (1 - |⟪u, v⟫_ℝ|) ∧
      ‖u - s • v‖ ≤ √2 ∧
      ‖u - s • v‖ ≤ √2 * Real.sin (Submodule.vecAngle ℝ u v) := by
  let s : ℝ := if 0 ≤ ⟪u, v⟫_ℝ then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by
    by_cases h0 : 0 ≤ ⟪u, v⟫_ℝ <;> simp [s, h0]
  have hs_sq : s ^ 2 = 1 := by rcases hs_cases with h1 | h1 <;> simp [h1]
  have hs_mul : s * ⟪u, v⟫_ℝ = |⟪u, v⟫_ℝ| := by
    by_cases h0 : 0 ≤ ⟪u, v⟫_ℝ
    · simp [s, h0, abs_of_nonneg h0]
    · simp [s, h0, abs_of_neg (lt_of_not_ge h0)]
  have hsq : ‖u - s • v‖ ^ 2 = 2 * (1 - |⟪u, v⟫_ℝ|) := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, hv, Real.norm_eq_abs, mul_pow,
      sq_abs, hs_sq, hs_mul]
    ring
  have hnorm_le : ‖u - s • v‖ ≤ √2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hsq, Real.sq_sqrt (by norm_num)]
    linarith [abs_nonneg ⟪u, v⟫_ℝ]
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hproj : ‖u - (Submodule.span ℝ {v}).starProjection u‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [Submodule.starProjection_unit_singleton ℝ hv u, norm_sub_sq_real,
      inner_smul_right, real_inner_comm v u, norm_smul, hu, hv, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsin_sq : Real.sin (Submodule.vecAngle ℝ u v) ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [Submodule.sin_vecAngle_eq ℝ hu0 hv0, hu, div_one, hproj]
  have hsin_nonneg : 0 ≤ Real.sin (Submodule.vecAngle ℝ u v) := by
    rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
    exact Submodule.projectionGap_nonneg _ _
  have habs_le : |⟪u, v⟫_ℝ| ≤ 1 := by
    simpa [hu, hv, mul_one] using abs_real_inner_le_norm u v
  have hle_sin : ‖u - s • v‖ ≤ √2 * Real.sin (Submodule.vecAngle ℝ u v) := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hsin_nonneg)).mp ?_
    rw [hsq, mul_pow, Real.sq_sqrt (by norm_num), hsin_sq]
    have hfactor : (1 - |⟪u, v⟫_ℝ|) ≤ 1 - ⟪u, v⟫_ℝ ^ 2 := by
      rw [← sq_abs ⟪u, v⟫_ℝ]
      nlinarith [abs_nonneg ⟪u, v⟫_ℝ]
    linarith
  exact ⟨s, hs_cases, hsq, hnorm_le, hle_sin⟩

end EuclideanSpace

/-! ### 2. Antitone neighbor spectral gaps and infinite-boundary gaps -/

namespace Matrix

section NeighborGaps

/-- For an antitone eigenvalue sequence `lam : Fin M → ℝ`, separation `δ ≤ |lam k - lam j|`
for every `k ≠ j` holds if and only if `δ` is at most the left neighbor difference
`lam ⟨j.1 - 1, _⟩ - lam j` (when `0 < j.1`) and at most the right neighbor difference
`lam j - lam ⟨j.1 + 1, _⟩` (when `j.1 + 1 < M`). -/
theorem antitone_forall_ne_abs_sub_ge_iff {M : ℕ} {lam : Fin M → ℝ} (hanti : Antitone lam)
    (j : Fin M) (δ : ℝ) :
    (∀ k ≠ j, δ ≤ |lam k - lam j|) ↔
      (∀ hj : 0 < j.val, δ ≤ lam ⟨j.val - 1, by omega⟩ - lam j) ∧
      (∀ hj : j.val + 1 < M, δ ≤ lam j - lam ⟨j.val + 1, hj⟩) := by
  constructor
  · intro h
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have hne : (⟨j.val - 1, by omega⟩ : Fin M) ≠ j := by
        intro heq; have hval : j.val - 1 = j.val := congrArg Fin.val heq; omega
      have hge : lam j ≤ lam ⟨j.val - 1, by omega⟩ :=
        hanti (Fin.mk_le_mk.mpr (by omega))
      simpa [abs_of_nonneg (sub_nonneg.mpr hge)] using h ⟨j.val - 1, by omega⟩ hne
    · have hne : (⟨j.val + 1, hj⟩ : Fin M) ≠ j := by
        intro heq; have hval : j.val + 1 = j.val := congrArg Fin.val heq; omega
      have hle : lam ⟨j.val + 1, hj⟩ ≤ lam j :=
        hanti (Fin.mk_le_mk.mpr (by omega))
      simpa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] using h ⟨j.val + 1, hj⟩ hne
  · rintro ⟨hleft, hright⟩ k hkj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
    · have hj : 0 < j.val := by omega
      have hkle : k ≤ ⟨j.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hge1 : lam ⟨j.val - 1, by omega⟩ ≤ lam k := hanti hkle
      have hge2 : lam j ≤ lam k := hanti (Fin.mk_le_mk.mpr hlt.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hge2)]
      exact (hleft hj).trans (sub_le_sub_right hge1 _)
    · have hj : j.val + 1 < M := by omega
      have hle_k : ⟨j.val + 1, hj⟩ ≤ k := Fin.mk_le_mk.mpr (by omega)
      have hle1 : lam k ≤ lam ⟨j.val + 1, hj⟩ := hanti hle_k
      have hle2 : lam k ≤ lam j := hanti (Fin.mk_le_mk.mpr hgt.le)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle2)]
      exact (hright hj).trans (sub_le_sub_left hle1 _)

/-- The neighbor spectral gap `min (λ_{j-1} - λ_j, λ_j - λ_{j+1})` in `ENNReal`, using the
standard boundary conventions `λ_{-1} = +∞` and `λ_M = -∞` (so boundary differences are `⊤`). -/
@[expose] noncomputable def eigenNeighborGap {M : ℕ} (lam : Fin M → ℝ) (j : Fin M) : ENNReal :=
  min
    (if hj : 0 < j.val then ENNReal.ofReal (lam ⟨j.val - 1, by omega⟩ - lam j) else ⊤)
    (if hj : j.val + 1 < M then ENNReal.ofReal (lam j - lam ⟨j.val + 1, hj⟩) else ⊤)

/-- Definitional expansion of `Matrix.eigenNeighborGap`. -/
theorem eigenNeighborGap_def {M : ℕ} (lam : Fin M → ℝ) (j : Fin M) :
    eigenNeighborGap lam j =
      min
        (if hj : 0 < j.val then ENNReal.ofReal (lam ⟨j.val - 1, by omega⟩ - lam j) else ⊤)
        (if hj : j.val + 1 < M then ENNReal.ofReal (lam j - lam ⟨j.val + 1, hj⟩) else ⊤) :=
  rfl

/-- For `M = 1`, the neighbor spectral gap is infinite (`⊤`). -/
@[simp]
theorem eigenNeighborGap_finOne (lam : Fin 1 → ℝ) (j : Fin 1) :
    eigenNeighborGap lam j = ⊤ := by
  simp [eigenNeighborGap_def]

/-- Equivalence between a lower bound on `eigenNeighborGap` and uniform eigenvalue
separation from all other eigenvalues when `lam` is antitone. -/
theorem ofReal_le_eigenNeighborGap_iff {M : ℕ} {lam : Fin M → ℝ} (hanti : Antitone lam)
    (j : Fin M) (δ : ℝ) :
    ENNReal.ofReal δ ≤ eigenNeighborGap lam j ↔ ∀ k ≠ j, δ ≤ |lam k - lam j| := by
  rw [eigenNeighborGap_def, le_min_iff, antitone_forall_ne_abs_sub_ge_iff hanti j δ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · simp only [hj, ↓reduceDIte] at h1
      have hge : 0 ≤ lam ⟨j.val - 1, by omega⟩ - lam j :=
        sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (by omega)))
      exact (ENNReal.ofReal_le_ofReal_iff hge).1 h1
    · simp only [hj, ↓reduceDIte] at h2
      have hge : 0 ≤ lam j - lam ⟨j.val + 1, hj⟩ :=
        sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (by omega)))
      exact (ENNReal.ofReal_le_ofReal_iff hge).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        exact ENNReal.ofReal_le_ofReal (h1 hj)
      · simp [hj]
    · by_cases hj : j.val + 1 < M
      · simp only [hj, ↓reduceDIte]
        exact ENNReal.ofReal_le_ofReal (h2 hj)
      · simp [hj]

end NeighborGaps

/-! ### 3. One-dimensional Yu–Wang–Samworth Davis–Kahan theorems -/

section OneDimDavisKahan

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- **One-dimensional symmetric Davis–Kahan bound (Yu–Wang–Samworth 2015, Corollary 1,
operator-norm form)**: given real symmetric matrices `A, Ahat`, an orthonormal eigenbasis `(v, lam)`
of `A`, a unit eigenvector `vhat` of `Ahat` for eigenvalue `μ` satisfying
`|μ - lam j| ≤ ‖Ahat - A‖` (in the `ℓ²` operator norm), and `0 < δ ≤ |lam k - lam j|` for all
`k ≠ j`, there exists `s ∈ {1, -1}` such that
`‖vhat - s • v j‖ ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ`. -/
theorem yuWangSamworth_oneDim_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (hAv : ∀ k, A *ᵥ (v k).ofLp = lam k • (v k).ofLp)
    {vhat : EuclideanSpace ℝ ι} (hvhat : ‖vhat‖ = 1) {μ : ℝ}
    (hAhat_eig : Ahat *ᵥ vhat.ofLp = μ • vhat.ofLp)
    {j : ι} {δ : ℝ} (hδ_pos : 0 < δ) (hgap : ∀ k ≠ j, δ ≤ |lam k - lam j|)
    (hweyl : |μ - lam j| ≤ ‖Ahat - A‖) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖vhat - s • v j‖ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ := by
  obtain ⟨s, hs_cases, _, hnorm_le_sqrt2, hnorm_le_sin⟩ :=
    EuclideanSpace.exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle hvhat (v.norm_eq_one j)
  refine ⟨s, hs_cases, ?_⟩
  rw [← two_mul_sqrt_two_eq_rpow]
  by_cases hbig : δ / 2 ≤ ‖Ahat - A‖
  · have hdiv : √2 ≤ 2 * √2 * ‖Ahat - A‖ / δ := by
      have h1 : √2 * δ ≤ √2 * (2 * ‖Ahat - A‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      exact (le_div_iff₀ hδ_pos).2 (by linarith)
    exact hnorm_le_sqrt2.trans hdiv
  · push Not at hbig
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hgap_mu : ∀ k ≠ j, δ / 2 ≤ |μ - lam k| := by
      intro k hkj
      have htri : |lam k - lam j| ≤ |μ - lam k| + |μ - lam j| := by
        simpa [abs_sub_comm] using abs_sub_le (lam k) μ (lam j)
      linarith [hgap k hkj]
    have hparlett :
        Real.sin (Submodule.vecAngle ℝ vhat (v j)) ≤
          ‖A.toEuclideanLin vhat - μ • vhat‖ / (δ / 2) :=
      sin_vecAngle_le_norm_sub_smul_div_of_orthonormal A v lam
        (toEuclideanLin_orthonormalBasis hAv) hvhat j μ (δ / 2) hδ2_pos hgap_mu
    have hres_eq : A.toEuclideanLin vhat - μ • vhat = -((Ahat - A).toEuclideanLin vhat) := by
      ext i
      have heig_i := congrFun hAhat_eig i
      simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        Pi.sub_apply, Pi.smul_apply, Matrix.sub_mulVec, smul_eq_mul] at heig_i ⊢
      linarith
    have hres_le : ‖A.toEuclideanLin vhat - μ • vhat‖ ≤ ‖Ahat - A‖ := by
      rw [hres_eq, norm_neg, Matrix.toLpLin_apply]
      simpa [hvhat, mul_one] using Matrix.l2_opNorm_mulVec (Ahat - A) vhat.ofLp
    have hsin_bound :
        Real.sin (Submodule.vecAngle ℝ vhat (v j)) ≤ 2 * ‖Ahat - A‖ / δ := by
      refine hparlett.trans ?_
      rw [div_div_eq_mul_div]
      calc ‖A.toEuclideanLin vhat - μ • vhat‖ * 2 / δ
          ≤ ‖Ahat - A‖ * 2 / δ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hres_le zero_le_two) hδ_pos.le
        _ = 2 * ‖Ahat - A‖ / δ := by ring
    calc ‖vhat - s • v j‖
        ≤ √2 * Real.sin (Submodule.vecAngle ℝ vhat (v j)) := hnorm_le_sin
      _ ≤ √2 * (2 * ‖Ahat - A‖ / δ) :=
          mul_le_mul_of_nonneg_left hsin_bound (Real.sqrt_nonneg _)
      _ = 2 * √2 * ‖Ahat - A‖ / δ := by ring

end OpNorm

section FrobeniusAndEntrywise

/-- **One-dimensional symmetric Davis–Kahan bound (Frobenius-norm form)**: under the hypotheses
of `Matrix.yuWangSamworth_oneDim_opNorm` (with `ℓ²` operator-norm eigenvalue slack
`|μ - lam j| ≤ (open scoped Matrix.Norms.L2Operator in ‖Ahat - A‖)`), there exists `s ∈ {1, -1}`
such that `‖vhat - s • v j‖ ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ` (for the Frobenius norm). -/
theorem yuWangSamworth_oneDim_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (hAv : ∀ k, A *ᵥ (v k).ofLp = lam k • (v k).ofLp)
    {vhat : EuclideanSpace ℝ ι} (hvhat : ‖vhat‖ = 1) {μ : ℝ}
    (hAhat_eig : Ahat *ᵥ vhat.ofLp = μ • vhat.ofLp)
    {j : ι} {δ : ℝ} (hδ_pos : 0 < δ) (hgap : ∀ k ≠ j, δ ≤ |lam k - lam j|)
    (hweyl : |μ - lam j| ≤ (open scoped Matrix.Norms.L2Operator in ‖Ahat - A‖)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖vhat - s • v j‖ ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (open scoped Matrix.Norms.Frobenius in ‖Ahat - A‖) / δ := by
  obtain ⟨s, hs, hbound⟩ :=
    yuWangSamworth_oneDim_opNorm v lam hAv hvhat hAhat_eig hδ_pos hgap hweyl
  have hfrob :
      (open scoped Matrix.Norms.L2Operator in ‖Ahat - A‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Ahat - A‖) :=
    Matrix.l2_opNorm_le_frobenius_norm (Ahat - A)
  have hdiv :
      (2 : ℝ) ^ ((3 : ℝ) / 2) * (open scoped Matrix.Norms.L2Operator in ‖Ahat - A‖) / δ ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (open scoped Matrix.Norms.Frobenius in ‖Ahat - A‖) / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrob (by positivity)) hδ_pos.le
  exact ⟨s, hs, hbound.trans hdiv⟩

/-- **Coordinatewise `ℓ∞` Yu–Wang–Samworth bound**: under the same hypotheses,
`∀ i, |vhat i - s * v j i| ≤ 2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ` (for the Frobenius norm). -/
theorem yuWangSamworth_oneDim_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (hAv : ∀ k, A *ᵥ (v k).ofLp = lam k • (v k).ofLp)
    {vhat : EuclideanSpace ℝ ι} (hvhat : ‖vhat‖ = 1) {μ : ℝ}
    (hAhat_eig : Ahat *ᵥ vhat.ofLp = μ • vhat.ofLp)
    {j : ι} {δ : ℝ} (hδ_pos : 0 < δ) (hgap : ∀ k ≠ j, δ ≤ |lam k - lam j|)
    (hweyl : |μ - lam j| ≤ (open scoped Matrix.Norms.L2Operator in ‖Ahat - A‖)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i, |vhat i - s * v j i| ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (open scoped Matrix.Norms.Frobenius in ‖Ahat - A‖) / δ := by
  obtain ⟨s, hs, hbound⟩ :=
    yuWangSamworth_oneDim_frobenius v lam hAv hvhat hAhat_eig hδ_pos hgap hweyl
  refine ⟨s, hs, fun i ↦ ?_⟩
  have hcoord : |vhat i - s * v j i| ≤ ‖vhat - s • v j‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      PiLp.norm_apply_le (vhat - s • v j) i
  exact hcoord.trans hbound

end FrobeniusAndEntrywise

/-! ### 4. Sorted `Fin M` eigendecomposition and `ENNReal` boundary theorems -/

section SortedEigendecomp

open scoped Matrix.Norms.Frobenius

private lemma col_eigenvector_of_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℝ} {lam : ι → ℝ} (hU : U ∈ orthogonalGroup ι ℝ)
    (hdecomp : A = U * diagonal lam * Uᵀ) (k : ι) :
    A *ᵥ U.col k = lam k • U.col k := by
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  rw [hdecomp, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hUt_col : Uᵀ *ᵥ U.col k = Pi.single k 1 := by
    ext r
    have h1 : (Uᵀ * U) r k = (1 : Matrix ι ι ℝ) r k := by rw [hUtU]
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, col,
      eq_comm] using h1
  rw [hUt_col, diagonal_mulVec_single, mul_one, mulVec_single]
  ext r
  simp [col, mul_comm]

private lemma norm_toLp_col_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) (k : ι) :
    ‖WithLp.toLp 2 (U.col k)‖ = 1 := by
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hsq : ‖WithLp.toLp 2 (U.col k)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hkk : (Uᵀ * U) k k = 1 := by rw [hUtU]; simp
    rw [Matrix.mul_apply] at hkk
    simpa [col, transpose_apply, Real.norm_eq_abs, sq_abs, sq] using hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)

/-- **One-dimensional Yu–Wang–Samworth theorem for sorted `Fin M` eigendecompositions**:
given symmetric `A, Ahat : Matrix (Fin M) (Fin M) ℝ` with sorted orthogonal eigendecompositions
`A = V * diag(lam) * Vᵀ` and `Ahat = Vhat * diag(lamHat) * Vhatᵀ`, if `0 < δ` separates `lam j`
from its neighbors, then there exists `s ∈ {1, -1}` such that both the Euclidean norm `‖·‖₂` and
maximum entry norm `‖·‖∞` of `Vhat.col j - s • V.col j` are at most
`2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / δ`. -/
theorem yuWangSamworth_sorted_fin {M : ℕ}
    {A Ahat : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian)
    {V Vhat : Matrix (Fin M) (Fin M) ℝ} {lam lamHat : Fin M → ℝ}
    (hV : V ∈ orthogonalGroup (Fin M) ℝ) (hanti : Antitone lam)
    (hdecomp : A = V * diagonal lam * Vᵀ)
    (hVhat : Vhat ∈ orthogonalGroup (Fin M) ℝ) (hantiHat : Antitone lamHat)
    (hdecompHat : Ahat = Vhat * diagonal lamHat * Vhatᵀ)
    (j : Fin M) {δ : ℝ} (hδ_pos : 0 < δ)
    (hleft : ∀ hj : 0 < j.val, δ ≤ lam ⟨j.val - 1, by omega⟩ - lam j)
    (hright : ∀ hj : j.val + 1 < M, δ ≤ lam j - lam ⟨j.val + 1, hj⟩) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖WithLp.toLp 2 (Vhat.col j) - s • WithLp.toLp 2 (V.col j)‖ ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ ∧
      ∀ i, |Vhat i j - s * V i j| ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ := by
  obtain ⟨v, hv⟩ := columnBasis_of_orthogonal hV
  have hAv : ∀ k, A *ᵥ (v k).ofLp = lam k • (v k).ofLp := fun k ↦ by
    have hcol : (v k).ofLp = V.col k := funext fun i ↦ hv k i
    rw [hcol]
    exact col_eigenvector_of_decomp hV hdecomp k
  let vhat : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (Vhat.col j)
  have hvhat_norm : ‖vhat‖ = 1 := norm_toLp_col_of_orthogonal hVhat j
  have hAhat_eig : Ahat *ᵥ vhat.ofLp = lamHat j • vhat.ofLp :=
    col_eigenvector_of_decomp hVhat hdecompHat j
  let j0 : Fin (Fintype.card (Fin M)) := Fin.cast (Fintype.card_fin M).symm j
  have heqA : hA.eigenvalues₀ j0 = lam j :=
    congrFun (eigenvalues₀_eq_of_orthogonal_antitone hA hV hanti hdecomp) j
  have heqAhat : hAhat.eigenvalues₀ j0 = lamHat j :=
    congrFun (eigenvalues₀_eq_of_orthogonal_antitone hAhat hVhat hantiHat hdecompHat) j
  have hweyl := hAhat.abs_eigenvalues₀_sub_le_norm hA j0
  rw [heqA, heqAhat] at hweyl
  have hgap := (antitone_forall_ne_abs_sub_ge_iff hanti j δ).2 ⟨hleft, hright⟩
  obtain ⟨s, hs, hnorm⟩ :=
    yuWangSamworth_oneDim_frobenius v lam hAv hvhat_norm hAhat_eig hδ_pos hgap hweyl
  have hv_col : v j = WithLp.toLp 2 (V.col j) := by ext i; exact hv j i
  rw [hv_col] at hnorm
  refine ⟨s, hs, hnorm, fun i ↦ ?_⟩
  have hcoord : |Vhat i j - s * V i j| ≤
      ‖WithLp.toLp 2 (Vhat.col j) - s • WithLp.toLp 2 (V.col j)‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, col] using
      PiLp.norm_apply_le (WithLp.toLp 2 (Vhat.col j) - s • WithLp.toLp 2 (V.col j)) i
  exact hcoord.trans hnorm

/-- Sign-oriented corollary of `Matrix.yuWangSamworth_sorted_fin`: when `0 ≤ Vhat.col j ⬝ᵥ V.col j`,
`‖Vhat.col j - V.col j‖₂ ≤ ‖Vhat.col j + V.col j‖₂`, so the Yu–Wang–Samworth `ℓ²` and `ℓ∞` bounds
hold directly with sign `+1`. -/
theorem yuWangSamworth_sorted_fin_of_dotProduct_nonneg {M : ℕ}
    {A Ahat : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian)
    {V Vhat : Matrix (Fin M) (Fin M) ℝ} {lam lamHat : Fin M → ℝ}
    (hV : V ∈ orthogonalGroup (Fin M) ℝ) (hanti : Antitone lam)
    (hdecomp : A = V * diagonal lam * Vᵀ)
    (hVhat : Vhat ∈ orthogonalGroup (Fin M) ℝ) (hantiHat : Antitone lamHat)
    (hdecompHat : Ahat = Vhat * diagonal lamHat * Vhatᵀ)
    (j : Fin M) (horient : 0 ≤ Vhat.col j ⬝ᵥ V.col j) {δ : ℝ} (hδ_pos : 0 < δ)
    (hleft : ∀ hj : 0 < j.val, δ ≤ lam ⟨j.val - 1, by omega⟩ - lam j)
    (hright : ∀ hj : j.val + 1 < M, δ ≤ lam j - lam ⟨j.val + 1, hj⟩) :
    ‖WithLp.toLp 2 (Vhat.col j) - WithLp.toLp 2 (V.col j)‖ ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ ∧
      ∀ i, |Vhat i j - V i j| ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ := by
  obtain ⟨s, hs, hnorm, _⟩ :=
    yuWangSamworth_sorted_fin hA hAhat hV hanti hdecomp hVhat hantiHat hdecompHat j
      hδ_pos hleft hright
  let u : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (Vhat.col j)
  let v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (V.col j)
  have hnorm_le : ‖u - v‖ ≤ ‖u - s • v‖ := by
    rcases hs with rfl | rfl
    · simp
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hinner : 0 ≤ ⟪u, v⟫_ℝ := by
        rw [PiLp.inner_apply]
        simpa [u, v, dotProduct, mul_comm] using horient
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul]
      norm_num
      linarith
  have hbound : ‖u - v‖ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ := hnorm_le.trans hnorm
  refine ⟨hbound, fun i ↦ ?_⟩
  have hcoord : |Vhat i j - V i j| ≤ ‖u - v‖ := by
    simpa [u, v, Real.norm_eq_abs, PiLp.sub_apply, col] using PiLp.norm_apply_le (u - v) i
  exact hcoord.trans hbound

/-- In dimension `M = 1`, any two orthogonal `1 × 1` matrices have aligned column `0` (`s = ±1`). -/
theorem finOne_unit_eigenvector_aligned {V Vhat : Matrix (Fin 1) (Fin 1) ℝ}
    (hV : V ∈ orthogonalGroup (Fin 1) ℝ) (hVhat : Vhat ∈ orthogonalGroup (Fin 1) ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i : Fin 1, Vhat i 0 = s * V i 0 := by
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have hVhtVh : Vhatᵀ * Vhat = 1 := by rwa [mem_orthogonalGroup_iff'] at hVhat
  have hV0 : V 0 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hVtV 0) 0
    simpa [Matrix.mul_apply, sq] using h
  have hVh0 : Vhat 0 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hVhtVh 0) 0
    simpa [Matrix.mul_apply, sq] using h
  rcases sq_eq_one_iff.1 hV0 with h1 | h1 <;> rcases sq_eq_one_iff.1 hVh0 with h2 | h2
  · refine ⟨1, Or.inl rfl, fun i ↦ ?_⟩; fin_cases i; simp [h1, h2]
  · refine ⟨-1, Or.inr rfl, fun i ↦ ?_⟩; fin_cases i; simp [h1, h2]
  · refine ⟨-1, Or.inr rfl, fun i ↦ ?_⟩; fin_cases i; simp [h1, h2]
  · refine ⟨1, Or.inl rfl, fun i ↦ ?_⟩; fin_cases i; simp [h1, h2]

/-- **Infinite-boundary `ENNReal` Yu–Wang–Samworth implication**: matching the literal convention
`λ_{-1} = +∞`, `λ_M = -∞`, whenever `0 < eigenNeighborGap lam j` and
`2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / eigenNeighborGap lam j < τ` (in `ENNReal`), there exists a sign
`s ∈ {1, -1}` such that `∀ i, |Vhat i j - s * V i j| < τ`. -/
theorem yuWangSamworth_sorted_ennreal {M : ℕ}
    {A Ahat : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian)
    {V Vhat : Matrix (Fin M) (Fin M) ℝ} {lam lamHat : Fin M → ℝ}
    (hV : V ∈ orthogonalGroup (Fin M) ℝ) (hanti : Antitone lam)
    (hdecomp : A = V * diagonal lam * Vᵀ)
    (hVhat : Vhat ∈ orthogonalGroup (Fin M) ℝ) (hantiHat : Antitone lamHat)
    (hdecompHat : Ahat = Vhat * diagonal lamHat * Vhatᵀ)
    (j : Fin M) {τ : ℝ} (hgap_pos : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, |Vhat i j - s * V i j| < τ := by
  have hτ_pos : 0 < τ := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hlt
    exact not_lt_zero hlt
  rcases eq_or_ne (eigenNeighborGap lam j) ⊤ with htop | hne_top
  · have hM1 : M = 1 := by
      by_contra hne
      have hM2 : 2 ≤ M := by
        have hpos : 0 < M := j.pos
        omega
      have hex : 0 < j.val ∨ j.val + 1 < M := by omega
      rw [eigenNeighborGap_def, min_eq_top] at htop
      rcases hex with hj | hj
      · have h1 := htop.1
        simp only [hj, ↓reduceDIte] at h1
        exact ENNReal.ofReal_ne_top h1
      · have h2 := htop.2
        simp only [hj, ↓reduceDIte] at h2
        exact ENNReal.ofReal_ne_top h2
    subst hM1
    obtain ⟨s, hs, haligned⟩ := finOne_unit_eigenvector_aligned hV hVhat
    refine ⟨s, hs, fun i ↦ ?_⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simpa [haligned i] using hτ_pos
  · let δ : ℝ := (eigenNeighborGap lam j).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hgap_pos.ne' hne_top
    have hgap_eq : ENNReal.ofReal δ = eigenNeighborGap lam j := ENNReal.ofReal_toReal hne_top
    have hle_gap : ∀ k ≠ j, δ ≤ |lam k - lam j| :=
      (ofReal_le_eigenNeighborGap_iff hanti j δ).1 hgap_eq.le
    obtain ⟨hleft, hright⟩ := (antitone_forall_ne_abs_sub_ge_iff hanti j δ).1 hle_gap
    obtain ⟨s, hs, _, hcoord⟩ :=
      yuWangSamworth_sorted_fin hA hAhat hV hanti hdecomp hVhat hantiHat hdecompHat j
        hδ_pos hleft hright
    have hbound_lt : (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ < τ := by
      have hdiv_lt :
          ENNReal.ofReal (((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖) / δ) < ENNReal.ofReal τ := by
        rwa [ENNReal.ofReal_div_of_pos hδ_pos, hgap_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hτ_pos).1 hdiv_lt
    exact ⟨s, hs, fun i ↦ (hcoord i).trans_lt hbound_lt⟩

/-- Sign-oriented infinite-boundary `ENNReal` Yu–Wang–Samworth implication: when
`0 ≤ Vhat.col j ⬝ᵥ V.col j`, `0 < eigenNeighborGap lam j`, and
`2 ^ (3 / 2 : ℝ) * ‖Ahat - A‖ / eigenNeighborGap lam j < τ` (in `ENNReal`), every coordinate
satisfies `|Vhat i j - V i j| < τ`. -/
theorem yuWangSamworth_sorted_ennreal_of_dotProduct_nonneg {M : ℕ}
    {A Ahat : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian)
    {V Vhat : Matrix (Fin M) (Fin M) ℝ} {lam lamHat : Fin M → ℝ}
    (hV : V ∈ orthogonalGroup (Fin M) ℝ) (hanti : Antitone lam)
    (hdecomp : A = V * diagonal lam * Vᵀ)
    (hVhat : Vhat ∈ orthogonalGroup (Fin M) ℝ) (hantiHat : Antitone lamHat)
    (hdecompHat : Ahat = Vhat * diagonal lamHat * Vhatᵀ)
    (j : Fin M) (horient : 0 ≤ Vhat.col j ⬝ᵥ V.col j) {τ : ℝ}
    (hgap_pos : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    ∀ i, |Vhat i j - V i j| < τ := by
  have hτ_pos : 0 < τ := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hlt
    exact not_lt_zero hlt
  rcases eq_or_ne (eigenNeighborGap lam j) ⊤ with htop | hne_top
  · have hM1 : M = 1 := by
      by_contra hne
      have hpos : 0 < M := j.pos
      have hex : 0 < j.val ∨ j.val + 1 < M := by omega
      rw [eigenNeighborGap_def, min_eq_top] at htop
      rcases hex with hj | hj
      · have h1 := htop.1
        simp only [hj, ↓reduceDIte] at h1
        exact ENNReal.ofReal_ne_top h1
      · have h2 := htop.2
        simp only [hj, ↓reduceDIte] at h2
        exact ENNReal.ofReal_ne_top h2
    subst hM1
    obtain ⟨s, hs, haligned⟩ := finOne_unit_eigenvector_aligned hV hVhat
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
    have hVsq : V 0 0 ^ 2 = 1 := by
      have h := congrFun (congrFun hVtV 0) 0
      simpa [Matrix.mul_apply, sq] using h
    have hdot : 0 ≤ Vhat 0 0 * V 0 0 := by
      simpa [dotProduct, col] using horient
    rw [haligned 0] at hdot ⊢
    rcases hs with rfl | rfl
    · simpa using hτ_pos
    · exfalso; nlinarith
  · let δ : ℝ := (eigenNeighborGap lam j).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hgap_pos.ne' hne_top
    have hgap_eq : ENNReal.ofReal δ = eigenNeighborGap lam j := ENNReal.ofReal_toReal hne_top
    have hle_gap : ∀ k ≠ j, δ ≤ |lam k - lam j| :=
      (ofReal_le_eigenNeighborGap_iff hanti j δ).1 hgap_eq.le
    obtain ⟨hleft, hright⟩ := (antitone_forall_ne_abs_sub_ge_iff hanti j δ).1 hle_gap
    obtain ⟨_, hcoord⟩ :=
      yuWangSamworth_sorted_fin_of_dotProduct_nonneg hA hAhat hV hanti hdecomp hVhat hantiHat
        hdecompHat j horient hδ_pos hleft hright
    have hbound_lt : (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / δ < τ := by
      have hdiv_lt :
          ENNReal.ofReal (((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖) / δ) < ENNReal.ofReal τ := by
        rwa [ENNReal.ofReal_div_of_pos hδ_pos, hgap_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hτ_pos).1 hdiv_lt
    exact fun i ↦ (hcoord i).trans_lt hbound_lt

end SortedEigendecomp

end OneDimDavisKahan

/-! ### 5. Unmarked nontrivial witnesses under standard Lean axioms -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma exists_sorted_decomp_fin {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian) :
    ∃ (lam : Fin M → ℝ) (V : Matrix (Fin M) (Fin M) ℝ),
      V ∈ orthogonalGroup (Fin M) ℝ ∧ Antitone lam ∧ A = V * diagonal lam * Vᵀ := by
  let eCard : Fin M ≃ Fin (Fintype.card (Fin M)) := finCongr (Fintype.card_fin M).symm
  let σ : Fin M ≃ Fin (Fintype.card (Fin M)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))).symm
  let τ : Fin M ≃ Fin M := σ.trans eCard.symm
  let lam : Fin M → ℝ := fun i ↦ hA.eigenvalues₀ (eCard i)
  let U₀ : Matrix (Fin M) (Fin M) ℝ := (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  let V : Matrix (Fin M) (Fin M) ℝ := U₀.submatrix id τ.symm
  have hanti : Antitone lam := fun i j hij ↦
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  have hU₀ : U₀ ∈ orthogonalGroup (Fin M) ℝ := hA.eigenvectorUnitary.property
  have hV : V ∈ orthogonalGroup (Fin M) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    have hU₀t : U₀ * U₀ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU₀
    have h := congrArg (fun M ↦ M i j) hU₀t
    simp only [V, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp τ.symm] at h
    exact h
  have heig : ∀ k : Fin M, lam (τ k) = hA.eigenvalues k := fun k ↦ by
    simp [lam, τ, σ, IsHermitian.eigenvalues]
  have hdecomp : A = V * diagonal lam * Vᵀ := by
    have hspec : A = U₀ * diagonal hA.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
    rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [V, mul_diagonal, transpose_apply, submatrix_apply, id_eq]
    rw [← Equiv.sum_comp τ.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (fun x ↦ U₀ i (τ.symm k) * x * U₀ j (τ.symm k))
      (by rw [← heig, τ.apply_symm_apply])
  exact ⟨lam, V, hV, hanti, hdecomp⟩

/-- Explicit `2 × 2` symmetric Yu–Wang–Samworth witness comparing `A = diag(4, 0)` with
`Ahat = [[3, 1], [1, 3]]` (having eigenvalues `4, 2` and unit eigenvector `(1/√2, 1/√2)`):
`0 < ‖vhat - s • v₀‖` and the Yu–Wang–Samworth bound holds strictly. -/
theorem finTwo_yuWangSamworth_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
    let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    let vhat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < ‖vhat - s • b 0‖ ∧
      ‖vhat - s • b 0‖ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
  let Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let lam : Fin 2 → ℝ := ![4, 0]
  have hAv : ∀ k, A *ᵥ (b k).ofLp = lam k • (b k).ofLp := fun k ↦ by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [A, lam, b]
  let vhat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  have hvhat_norm : ‖vhat‖ = 1 := by
    have hsq : ‖vhat‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [vhat, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  have hAhat_eig : Ahat *ᵥ vhat.ofLp = (4 : ℝ) • vhat.ofLp := by
    ext i; fin_cases i <;> simp [Ahat, vhat, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hgap : ∀ k ≠ (0 : Fin 2), (4 : ℝ) ≤ |lam k - lam 0| := fun k hk ↦ by
    fin_cases k
    · exact False.elim (hk rfl)
    · norm_num [lam]
  obtain ⟨s, hs, hbound⟩ :=
    yuWangSamworth_oneDim_frobenius b lam hAv hvhat_norm hAhat_eig (by norm_num) hgap
      (by norm_num [lam]; rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact norm_nonneg _)
  have hne0 : 0 < ‖vhat - s • b 0‖ := by
    rw [norm_pos_iff]
    intro h0
    have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp only [vhat, b, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, smul_eq_mul, PiLp.zero_apply] at hc1
    norm_num [Pi.single_apply] at hc1
  exact ⟨s, hs, hne0, hbound⟩

/-- Nontrivial `2 × 2` sorted-eigendecomposition witness instantiating
`Matrix.yuWangSamworth_sorted_fin` on `A = diag(4, 0)` and `Ahat = [[4, 1], [1, 0]]`. -/
theorem finTwo_yuWangSamworth_sorted_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := A + E
    A.IsHermitian ∧ Ahat.IsHermitian ∧
      ∃ (V Vhat : Matrix (Fin 2) (Fin 2) ℝ) (lam lamHat : Fin 2 → ℝ) (s : ℝ),
        V ∈ orthogonalGroup (Fin 2) ℝ ∧ Antitone lam ∧ A = V * diagonal lam * Vᵀ ∧
        Vhat ∈ orthogonalGroup (Fin 2) ℝ ∧ Antitone lamHat ∧
        Ahat = Vhat * diagonal lamHat * Vhatᵀ ∧
        (s = 1 ∨ s = -1) ∧
        ‖WithLp.toLp 2 (Vhat.col 0) - s • WithLp.toLp 2 (V.col 0)‖ ≤
          (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖ / 4 := by
  intro A E Ahat
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint _ rfl
  have hAhat : Ahat.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ahat, A, E]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let lam : Fin 2 → ℝ := ![4, 0]
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := by rw [mem_orthogonalGroup_iff]; simp [V]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hdecomp : A = V * diagonal lam * Vᵀ := by simp [A, V, lam]
  obtain ⟨lamHat, Vhat, hVhat, hantiHat, hdecompHat⟩ := exists_sorted_decomp_fin hAhat
  obtain ⟨s, hs, hbound, _⟩ :=
    yuWangSamworth_sorted_fin hA hAhat hV hanti hdecomp hVhat hantiHat hdecompHat 0
      (by norm_num : (0 : ℝ) < 4) (fun h ↦ by omega) (fun _ ↦ by norm_num [lam])
  exact ⟨hA, hAhat, V, Vhat, lam, lamHat, s, hV, hanti, hdecomp, hVhat, hantiHat, hdecompHat,
    hs, hbound⟩

end Witnesses

end Matrix
