module

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.PointProcess.DeterminantalPointProcess.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# $L$-Ensembles, Fixed-Size $k$-DPPs, and Volume Sampling

This module develops $L$-ensemble determinantal point processes, fixed-cardinality $k$-DPPs, and
Gram-matrix / singular-vector volume sampling on finite ground sets on top of
`PaperLib.Probability.PointProcess.DeterminantalPointProcess.Basic`:

1. **Principal-minor sum and positive-semidefinite contraction identities**:
   for any square matrix `L : Matrix ι ι R` over a commutative ring, the sum of all principal minors
   equals `(1 + L).det` and the superset minor sum over `{S | T ⊆ S}` equals
   `(diagonal (fun i ↦ if i ∈ T then 0 else 1) + L).det`. When `L : Matrix ι ι ℝ` is positive
   semidefinite, every principal minor is nonnegative, `1 + L` and `L + 1` are positive definite
   with `1 ≤ (1 + L).det`, `K = L * (L + 1)⁻¹` satisfies `K.PosSemidef` and `(1 - K).PosSemidef`,
   and `0 < L.principalMinorSum k ↔ k ≤ L.rank`.
2. **$L$-ensembles and the Kulesza–Taskar marginal kernel bridge**:
   `PaperLib.ProbabilityTheory.lEnsemblePMF` and `PaperLib.ProbabilityTheory.lEnsembleMeasure`
   define the normalized $L$-ensemble law on `Finset ι`, evaluate every upward inclusion
   probability as `(L * (L + 1)⁻¹).principalMinor T`, and identify `lEnsembleMeasure L hL` (and
   `lEnsemblePMF`) with `PaperLib.ProbabilityTheory.dppMeasure (L * (L + 1)⁻¹)` via Möbius
   inclusion uniqueness.
3. **Fixed-size $k$-DPPs, volume sampling, and projection DPP equivalence**:
   conditioning `lEnsembleMeasure` on `{S | S.card = k}` for `k ≤ L.rank` yields
   `PaperLib.ProbabilityTheory.kDppPMF` and `PaperLib.ProbabilityTheory.kDppMeasure`. Specializing
   to `L = Aᵀ * A` yields `PaperLib.ProbabilityTheory.volumeSamplingPMF` and
   `PaperLib.ProbabilityTheory.volumeSamplingMeasure`, identifying rank-`k` volume sampling with
   `PaperLib.ProbabilityTheory.projDppPMF` / `PaperLib.ProbabilityTheory.projDppMeasure` under
   Gram or orthonormal-column factorizations, and characterizing the row-volume-sampling support of
   full-column-rank matrices by nonsingular square submatrices.

## Main declarations

* `PaperLib.Matrix.sum_principalMinor_eq_det_one_add`,
  `PaperLib.Matrix.sum_principalMinor_superset_eq`, `PaperLib.Matrix.principalMinorSum_mul_card`,
  `PaperLib.Matrix.principalMinorSum_mul_transpose_card`,
  `PaperLib.Matrix.principalMinor_mul_transpose_of_equiv`
* `PaperLib.Matrix.principalMinor_nonneg_of_posSemidef`,
  `PaperLib.Matrix.principalMinorSum_nonneg_of_posSemidef`,
  `PaperLib.Matrix.posDef_one_add_of_posSemidef`, `PaperLib.Matrix.posDef_add_one_of_posSemidef`,
  `PaperLib.Matrix.one_le_det_one_add_of_posSemidef`,
  `PaperLib.Matrix.isUnit_one_add_of_posSemidef`, `PaperLib.Matrix.isUnit_add_one_of_posSemidef`,
  `PaperLib.Matrix.posSemidef_mul_inv_add_one`,
  `PaperLib.Matrix.posSemidef_one_sub_mul_inv_add_one`,
  `PaperLib.Matrix.principalMinorSum_pos_iff_le_rank`
* `PaperLib.Matrix.rank_eq_card_of_transpose_mul_self`,
  `PaperLib.Matrix.posDef_transpose_mul_self_of_rank_eq`,
  `PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq`
* `PaperLib.ProbabilityTheory.sum_ofReal_lEnsemble`, `PaperLib.ProbabilityTheory.lEnsemblePMF`,
  `PaperLib.ProbabilityTheory.lEnsemblePMF_def`, `PaperLib.ProbabilityTheory.lEnsemblePMF_apply`,
  `PaperLib.ProbabilityTheory.toReal_lEnsemblePMF_apply`,
  `PaperLib.ProbabilityTheory.lEnsembleMeasure`, `PaperLib.ProbabilityTheory.lEnsembleMeasure_def`,
  `PaperLib.ProbabilityTheory.integral_lEnsembleMeasure`,
  `PaperLib.ProbabilityTheory.lEnsembleMeasure_real_superset`,
  `PaperLib.ProbabilityTheory.isDiscreteDPP_lEnsembleMeasure`,
  `PaperLib.ProbabilityTheory.lEnsembleMeasure_eq_dppMeasure`,
  `PaperLib.ProbabilityTheory.lEnsemblePMF_eq_dppPMF`
* `PaperLib.ProbabilityTheory.sum_ofReal_kDpp`, `PaperLib.ProbabilityTheory.kDppPMF`,
  `PaperLib.ProbabilityTheory.kDppPMF_def`, `PaperLib.ProbabilityTheory.kDppPMF_apply`,
  `PaperLib.ProbabilityTheory.toReal_kDppPMF_apply`, `PaperLib.ProbabilityTheory.kDppMeasure`,
  `PaperLib.ProbabilityTheory.kDppMeasure_def`, `PaperLib.ProbabilityTheory.integral_kDppMeasure`,
  `PaperLib.ProbabilityTheory.kDppMeasure_real_eq_div_lEnsembleMeasure_real`
* `PaperLib.ProbabilityTheory.sum_ofReal_volumeSampling`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF_def`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF_apply`,
  `PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_apply`,
  `PaperLib.ProbabilityTheory.volumeSamplingMeasure`,
  `PaperLib.ProbabilityTheory.volumeSamplingMeasure_def`,
  `PaperLib.ProbabilityTheory.integral_volumeSamplingMeasure`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF_eq_kDppPMF`,
  `PaperLib.ProbabilityTheory.volumeSamplingMeasure_eq_kDppMeasure`,
  `PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_of_transpose_mul_self_eq`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF_eq_projDppPMF_of_transpose_mul_self_eq`,
  `PaperLib.ProbabilityTheory.volumeSamplingMeasure_eq_projDppMeasure_of_transpose_mul_self_eq`,
  `PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_of_mul_mul_transpose_eq`,
  `PaperLib.ProbabilityTheory.volumeSamplingPMF_transpose_eq_projDppPMF`,
  `PaperLib.ProbabilityTheory.volumeSamplingMeasure_transpose_eq_projDppMeasure`,
  `PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_transpose_of_rank_eq`,
  `PaperLib.ProbabilityTheory.mem_support_volumeSamplingPMF_transpose_iff`

## References

* Laura Grigori, Zhipeng Xue, *Incremental Column Subset Selection via Conditional Determinantal
  Point Processes*, arXiv:2609.20556 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### 1. Matrix identities for $L$-ensembles, $k$-DPPs, and volume sampling -/

namespace PaperLib.Matrix

open _root_.Matrix

section CommRingIdentities

variable {ι m κ R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the sum of all principal minors of a square matrix
`L : Matrix ι ι R` equals `(1 + L).det`. -/
theorem sum_principalMinor_eq_det_one_add [Fintype ι] [DecidableEq ι] (L : Matrix ι ι R) :
    ∑ S : Finset ι, L.principalMinor S = (1 + L).det := by
  have h1 : (1 - -L).principalMinor (Finset.univ : Finset ι) = (1 + L).det := by
    rw [sub_neg_eq_add, principalMinor_univ]
  rw [← h1, principalMinor_one_sub (-L) Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hneg : (-L).principalMinor S = (-1 : R) ^ S.card * L.principalMinor S := by
    rw [← neg_one_smul R L, principalMinor_smul]
  rw [hneg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Over any commutative ring `R`, the sum of `L.principalMinor S` over all supersets `T ⊆ S`
equals `(diagonal (fun i ↦ if i ∈ T then 0 else 1) + L).det`. -/
theorem sum_principalMinor_superset_eq [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι R) (T : Finset ι) :
    (∑ S : Finset ι with T ⊆ S, L.principalMinor S) =
      (diagonal (fun i : ι ↦ if i ∈ T then (0 : R) else 1) + L).det := by
  rw [det_diagonal_add, Finset.sum_filter]
  let e : Finset ι ≃ Finset ι := ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change (if T ⊆ Sᶜ then L.principalMinor Sᶜ else 0) =
    (∏ i ∈ S, if i ∈ T then (0 : R) else 1) * L.principalMinor Sᶜ
  by_cases hTS : T ⊆ Sᶜ
  · have hprod : (∏ i ∈ S, if i ∈ T then (0 : R) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hiT : i ∉ T := fun h ↦ Finset.mem_compl.mp (hTS h) hi
        simp [hiT]
    simp [hTS, hprod]
  · obtain ⟨i, hiT, hiSc⟩ := Finset.not_subset.mp hTS
    have hiS : i ∈ S := by simpa using hiSc
    have hprod : (∏ j ∈ S, if j ∈ T then (0 : R) else 1) = 0 :=
      Finset.prod_eq_zero hiS (by simp [hiT])
    simp [hTS, hprod]

private lemma det_one_sub_diagonal_ite_mul [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (T : Finset ι) :
    (1 - diagonal (fun i : ι ↦ if i ∈ T then (1 : R) else 0) * B).det =
      (1 - B).principalMinor T := by
  let P : Matrix ι ι R := diagonal fun i : ι ↦ if i ∈ T then (1 : R) else 0
  let e : T ⊕ ↥(Tᶜ) ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ T then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · simp [Finset.mem_compl.mp hi]
      right_inv := fun i ↦ by by_cases hi : i ∈ T <;> simp [hi] }
  let M₁₁ : Matrix T T R := (1 - B).submatrix (Subtype.val : T → ι) Subtype.val
  let M₁₂ : Matrix T ↥(Tᶜ) R := of fun i j ↦ (1 - P * B) i.val j.val
  have hblocks : (1 - P * B).submatrix e e = fromBlocks M₁₁ M₁₂ 0 1 := by
    ext (i | i) (j | j)
    · have hi : i.val ∈ T := i.property
      calc ((1 - P * B).submatrix e e) (Sum.inl i) (Sum.inl j)
          = (1 : Matrix ι ι R) i.val j.val - (P * B) i.val j.val := rfl
        _ = (1 : Matrix ι ι R) i.val j.val - B i.val j.val := by simp [P, diagonal_mul, hi]
        _ = M₁₁ i j := rfl
    · rfl
    · have hi : i.val ∉ T := Finset.mem_compl.mp i.property
      have hne : i.val ≠ j.val := fun h ↦ hi (h ▸ j.property)
      calc ((1 - P * B).submatrix e e) (Sum.inr i) (Sum.inl j)
          = (1 : Matrix ι ι R) i.val j.val - (P * B) i.val j.val := rfl
        _ = 0 := by simp [P, diagonal_mul, hi, Matrix.one_apply_ne hne]
    · have hi : i.val ∉ T := Finset.mem_compl.mp i.property
      have hsub : ((1 - P * B).submatrix e e) (Sum.inr i) (Sum.inr j) =
          (1 : Matrix ι ι R) i.val j.val := by
        calc ((1 - P * B).submatrix e e) (Sum.inr i) (Sum.inr j)
            = (1 : Matrix ι ι R) i.val j.val - (P * B) i.val j.val := rfl
          _ = (1 : Matrix ι ι R) i.val j.val := by simp [P, diagonal_mul, hi]
      rw [hsub, fromBlocks_apply₂₂]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
        rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
  change (1 - P * B).det = _
  rw [← det_submatrix_equiv_self e (1 - P * B), hblocks, det_fromBlocks_zero₂₁, det_one, mul_one,
    principalMinor_def]

/-- **Cauchy–Binet principal minor sum identity.** Over any commutative ring `R`, for rectangular
matrices `X : Matrix m κ R` and `Y : Matrix κ m R`, the sum of order-`|κ|` principal minors of
`X * Y` equals `(Y * X).det`. -/
theorem principalMinorSum_mul_card [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m κ R) (Y : Matrix κ m R) :
    (X * Y).principalMinorSum (Fintype.card κ) = (Y * X).det := by
  let M := Fintype.card m; let k := Fintype.card κ
  let em : Fin M ≃ m := (Fintype.equivFin m).symm
  let ek : Fin k ≃ κ := (Fintype.equivFin κ).symm
  let X' := X.submatrix em ek; let Y' := Y.submatrix ek em
  have hXY : reindex em.symm em.symm (X * Y) = X' * Y' := by
    ext i j; simp [X', Y', Matrix.mul_apply, ← ek.sum_comp]
  have hYX : (Y * X).submatrix ek ek = Y' * X' := by
    ext i j; simp [X', Y', Matrix.mul_apply, ← em.sum_comp]
  rw [← principalMinorSum_reindex em.symm (X * Y) k, hXY, ← det_submatrix_equiv_self ek (Y * X),
    hYX, det_mul_eq_sum_fin_orderEmb, principalMinorSum_def]
  let equiv : (Fin k ↪o Fin M) ≃ ↥((Finset.univ : Finset (Fin M)).powersetCard k) :=
    Set.powersetCard.ofFinEmbEquiv.trans
      { toFun := fun s ↦ ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
        invFun := fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin M)).powersetCard k), ← equiv.sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hf_map : (equiv f).val = Finset.univ.map f.toEmbedding := rfl
  have hpm : (X' * Y').principalMinor (equiv f).val = ((X' * Y').submatrix f f).det := by
    rw [hf_map, ← principalMinor_submatrix (X' * Y') f.toEmbedding Finset.univ, principalMinor_univ]
    rfl
  have hsub : (X' * Y').submatrix f f = X'.submatrix f id * Y'.submatrix id f := by
    ext i j; simp [Matrix.mul_apply]
  rw [hpm, hsub, det_mul, mul_comm]

/-- Over any commutative ring `R`, the order-`|κ|` principal minor sum of `X * Xᵀ` equals
`(Xᵀ * X).det`. -/
theorem principalMinorSum_mul_transpose_card [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (X : Matrix m κ R) :
    (X * Xᵀ).principalMinorSum (Fintype.card κ) = (Xᵀ * X).det :=
  principalMinorSum_mul_card X Xᵀ

/-- Over any commutative ring `R`, if `e : κ ≃ S` indexes a subset `S : Finset m` of cardinality
`Fintype.card κ`, then `(X * Xᵀ).principalMinor S = (X.submatrix (Subtype.val ∘ e) id).det ^ 2`. -/
theorem principalMinor_mul_transpose_of_equiv [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m κ R) (S : Finset m) (e : κ ≃ S) :
    (X * Xᵀ).principalMinor S = (X.submatrix (Subtype.val ∘ e) id).det ^ 2 :=
  principalMinor_mul_transpose_eq_sq_det X S e

private lemma principalMinor_mul_mul_transpose_of_card_eq [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (V : Matrix m κ R) (Λ : Matrix κ κ R) {S : Finset m}
    (hS : S.card = Fintype.card κ) :
    (V * Λ * Vᵀ).principalMinor S = Λ.det * (V * Vᵀ).principalMinor S := by
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq (hS.symm.trans (Fintype.card_coe S).symm)
  let Ve : Matrix κ κ R := V.submatrix (Subtype.val ∘ e) id
  have hsub :
      ((V * Λ * Vᵀ).submatrix (Subtype.val : S → m) Subtype.val).submatrix e e = Ve * Λ * Veᵀ := by
    ext i j; simp [Ve, Matrix.mul_apply]
  have h1 : (V * Λ * Vᵀ).principalMinor S = (Ve * Λ * Veᵀ).det := by
    rw [principalMinor_def,
      ← det_submatrix_equiv_self e ((V * Λ * Vᵀ).submatrix (Subtype.val : S → m) Subtype.val),
      hsub]
  rw [h1, principalMinor_mul_transpose_of_equiv V S e, det_mul, det_mul, det_transpose]
  ring

end CommRingIdentities

section RealPosSemidef

variable {ι m n κ : Type*}

/-- Every principal minor of a real positive semidefinite matrix `L : Matrix ι ι ℝ` is
nonnegative. -/
theorem principalMinor_nonneg_of_posSemidef [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) (S : Finset ι) : 0 ≤ L.principalMinor S := by
  rw [principalMinor_def]; exact (hL.submatrix Subtype.val).det_nonneg

/-- For positive semidefinite `L : Matrix ι ι ℝ`, every order-`k` principal minor sum is
nonnegative. -/
theorem principalMinorSum_nonneg_of_posSemidef [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) (k : ℕ) : 0 ≤ L.principalMinorSum k := by
  rw [principalMinorSum_def]
  exact Finset.sum_nonneg fun S _ ↦ principalMinor_nonneg_of_posSemidef hL S

/-- If `L : Matrix ι ι ℝ` is positive semidefinite, then `1 + L` is positive definite. -/
theorem posDef_one_add_of_posSemidef [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : (1 + L).PosDef := PosDef.one.add_posSemidef hL

/-- If `L : Matrix ι ι ℝ` is positive semidefinite, then `L + 1` is positive definite. -/
theorem posDef_add_one_of_posSemidef [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : (L + 1).PosDef := PosDef.posSemidef_add hL PosDef.one

/-- If `L : Matrix ι ι ℝ` is positive semidefinite, then `1 ≤ (1 + L).det`. -/
theorem one_le_det_one_add_of_posSemidef [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : 1 ≤ (1 + L).det := by
  rw [← sum_principalMinor_eq_det_one_add L, ← L.principalMinor_empty]
  exact Finset.single_le_sum (fun S _ ↦ principalMinor_nonneg_of_posSemidef hL S)
    (Finset.mem_univ ∅)

/-- If `L : Matrix ι ι ℝ` is positive semidefinite, then `1 + L` is nonsingular (`IsUnit`). -/
theorem isUnit_one_add_of_posSemidef [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : IsUnit (1 + L) := (posDef_one_add_of_posSemidef hL).isUnit

/-- If `L : Matrix ι ι ℝ` is positive semidefinite, then `L + 1` is nonsingular (`IsUnit`). -/
theorem isUnit_add_one_of_posSemidef [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : IsUnit (L + 1) := (posDef_add_one_of_posSemidef hL).isUnit

private lemma one_sub_mul_inv_add_one_eq_inv [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : 1 - L * (L + 1)⁻¹ = (L + 1)⁻¹ := by
  have hdet : IsUnit (L + 1).det := (isUnit_iff_isUnit_det _).mp (isUnit_add_one_of_posSemidef hL)
  calc 1 - L * (L + 1)⁻¹ = (L + 1) * (L + 1)⁻¹ - L * (L + 1)⁻¹ := by rw [mul_nonsing_inv _ hdet]
    _ = (L + 1 - L) * (L + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
    _ = (L + 1)⁻¹ := by rw [add_sub_cancel_left, Matrix.one_mul]

/-- **Kulesza–Taskar marginal kernel positivity (`0 ≤ K`).** For positive semidefinite
`L : Matrix ι ι ℝ`, the marginal kernel `L * (L + 1)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_inv_add_one [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : (L * (L + 1)⁻¹).PosSemidef := by
  have hdet : IsUnit (L + 1).det := (isUnit_iff_isUnit_det _).mp (isUnit_add_one_of_posSemidef hL)
  have hH : (L + 1)⁻¹ᴴ = (L + 1)⁻¹ := by
    rw [conjTranspose_nonsing_inv, (posDef_add_one_of_posSemidef hL).isHermitian.eq]
  have hfac : ((L + 1)⁻¹)ᴴ * (L + Lᴴ * L) * (L + 1)⁻¹ = L * (L + 1)⁻¹ := by
    have hmid : L + Lᴴ * L = (L + 1) * L := by
      rw [hL.isHermitian.eq, Matrix.add_mul, Matrix.one_mul, add_comm]
    rw [hH, hmid, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← hfac]
  exact (hL.add (posSemidef_conjTranspose_mul_self L)).conjTranspose_mul_mul_same (L + 1)⁻¹

/-- **Kulesza–Taskar marginal kernel upper bound (`K ≤ 1`).** For positive semidefinite
`L : Matrix ι ι ℝ`, `1 - L * (L + 1)⁻¹ = (L + 1)⁻¹` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_inv_add_one [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : (1 - L * (L + 1)⁻¹).PosSemidef := by
  rw [one_sub_mul_inv_add_one_eq_inv hL]
  have hdet : IsUnit (L + 1).det := (isUnit_iff_isUnit_det _).mp (isUnit_add_one_of_posSemidef hL)
  have hH : (L + 1)⁻¹ᴴ = (L + 1)⁻¹ := by
    rw [conjTranspose_nonsing_inv, (posDef_add_one_of_posSemidef hL).isHermitian.eq]
  have hfac : ((L + 1)⁻¹)ᴴ * (L + 1) * (L + 1)⁻¹ = (L + 1)⁻¹ := by
    rw [hH, nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← hfac]
  exact (posDef_add_one_of_posSemidef hL).posSemidef.conjTranspose_mul_mul_same (L + 1)⁻¹

/-- **Rank threshold for positive semidefinite principal minor sums.** For positive semidefinite
`L : Matrix ι ι ℝ`, `0 < L.principalMinorSum k` holds if and only if `k ≤ L.rank`. -/
theorem principalMinorSum_pos_iff_le_rank [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) (k : ℕ) : 0 < L.principalMinorSum k ↔ k ≤ L.rank := by
  let hH := hL.isHermitian; let U := Unitary.toUnits hH.eigenvectorUnitary
  have hspec : L = (U : Matrix ι ι ℝ) * diagonal hH.eigenvalues * (U⁻¹ : (Matrix ι ι ℝ)ˣ) := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hpms : L.principalMinorSum k =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, hH.eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [principalMinorSum_units_conj U (diagonal hH.eigenvalues) k, principalMinorSum_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [principalMinor_def, det_submatrix_diagonal _ Subtype.val_injective,
      Finset.prod_coe_sort S hH.eigenvalues]
  let P : Finset ι := Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ≠ 0
  have hrank : L.rank = P.card := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_of_subtype P fun _ ↦ Finset.mem_filter_univ _]
  rw [hpms, hrank]
  have hterm_nn : ∀ S : Finset ι, 0 ≤ ∏ i ∈ S, hH.eigenvalues i := fun S ↦
    Finset.prod_nonneg fun i _ ↦ hL.eigenvalues_nonneg i
  constructor
  · intro hpos; by_contra! hlt
    have hzero :
        (∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, hH.eigenvalues i) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hnotSub : ¬ S ⊆ P := fun hsub ↦ not_le_of_gt hlt (hScard ▸ Finset.card_le_card hsub)
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      exact Finset.prod_eq_zero hiS (by simpa [P] using hiP)
    linarith
  · intro hk
    obtain ⟨S₀, hS₀P, hS₀card⟩ := Finset.exists_subset_card_eq hk
    have hS₀pos : 0 < ∏ i ∈ S₀, hH.eigenvalues i := Finset.prod_pos fun i hi ↦
      lt_of_le_of_ne (hL.eigenvalues_nonneg i) (Finset.mem_filter.mp (hS₀P hi)).2.symm
    exact lt_of_lt_of_le hS₀pos (Finset.single_le_sum (fun S _ ↦ hterm_nn S)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀card⟩))

/-- If `V : Matrix m κ ℝ` has orthonormal columns (`Vᵀ * V = 1`), then `V` has full column rank
`Fintype.card κ`. -/
theorem rank_eq_card_of_transpose_mul_self [Fintype m] [Fintype κ] [DecidableEq κ]
    {V : Matrix m κ ℝ} (hV : Vᵀ * V = 1) : V.rank = Fintype.card κ := by
  refine (rank_eq_card_iff_mulVec_injective V).mpr fun u v huv ↦ ?_
  calc u = (Vᵀ * V) *ᵥ u := by rw [hV, one_mulVec]
    _ = Vᵀ *ᵥ (V *ᵥ v) := by rw [← mulVec_mulVec, huv]
    _ = v := by rw [mulVec_mulVec, hV, one_mulVec]

/-- If `X : Matrix m κ ℝ` has full column rank `Fintype.card κ`, then `Xᵀ * X` is positive
definite. -/
theorem posDef_transpose_mul_self_of_rank_eq [Fintype m] [Fintype κ] {X : Matrix m κ ℝ}
    (hX : X.rank = Fintype.card κ) : (Xᵀ * X).PosDef := by
  classical
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self X).posDef_iff_isUnit.mpr
    ((isUnit_conjTranspose_mul_self_iff_rank_eq_card X).mpr hX)

/-- If `X : Matrix m κ ℝ` has full column rank `Fintype.card κ`, then `0 < (Xᵀ * X).det`. -/
theorem det_transpose_mul_self_pos_of_rank_eq [Fintype m] [Fintype κ] [DecidableEq κ]
    {X : Matrix m κ ℝ} (hX : X.rank = Fintype.card κ) : 0 < (Xᵀ * X).det :=
  (posDef_transpose_mul_self_of_rank_eq hX).det_pos

end RealPosSemidef

end PaperLib.Matrix

/-! ### 2. $L$-ensemble DPPs, fixed-size $k$-DPPs, and volume sampling -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section FinitePMFHelpers

private lemma measureReal_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = ∑ x : α, A.indicator (fun y ↦ (p y).toReal) x := by
  rw [measureReal_def, p.toMeasure_apply_fintype A,
    ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, p.apply_ne_top x]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

private lemma pmf_eq_of_forall_toReal_eq {α : Type*} {p₁ p₂ : PMF α}
    (h : ∀ x : α, (p₁ x).toReal = (p₂ x).toReal) : p₁ = p₂ :=
  PMF.ext fun x ↦
    (ENNReal.toReal_eq_toReal_iff' (p₁.apply_ne_top x) (p₂.apply_ne_top x)).mp (h x)

end FinitePMFHelpers

section LEnsemble

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalization of the $L$-ensemble principal-minor weights over `Finset ι`. -/
lemma sum_ofReal_lEnsemble (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    ∑ S : Finset ι, ENNReal.ofReal (L.principalMinor S / (1 + L).det) = 1 := by
  have hdet_pos : 0 < (1 + L).det :=
    lt_of_lt_of_le zero_lt_one (PaperLib.Matrix.one_le_det_one_add_of_posSemidef hL)
  have hnn : ∀ S : Finset ι, 0 ≤ L.principalMinor S / (1 + L).det := fun S ↦
    div_nonneg (PaperLib.Matrix.principalMinor_nonneg_of_posSemidef hL S) hdet_pos.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnn S, ← Finset.sum_div,
    PaperLib.Matrix.sum_principalMinor_eq_det_one_add, div_self hdet_pos.ne', ENNReal.ofReal_one]

/-- **$L$-ensemble determinantal point process (`PMF`).** Given a positive semidefinite matrix
`L : Matrix ι ι ℝ` on a finite ground set `ι`, `lEnsemblePMF L hL` assigns probability mass
`L.principalMinor S / (1 + L).det` to each subset `S : Finset ι`. -/
def lEnsemblePMF (L : Matrix ι ι ℝ) (hL : L.PosSemidef) : PMF (Finset ι) :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (L.principalMinor S / (1 + L).det))
    (sum_ofReal_lEnsemble L hL)

/-- Definitional formula for `PaperLib.ProbabilityTheory.lEnsemblePMF`. -/
theorem lEnsemblePMF_def (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    lEnsemblePMF L hL =
      PMF.ofFintype (fun S ↦ ENNReal.ofReal (L.principalMinor S / (1 + L).det))
        (sum_ofReal_lEnsemble L hL) := by rfl

/-- `ℝ≥0∞`-valued point mass of `PaperLib.ProbabilityTheory.lEnsemblePMF`. -/
theorem lEnsemblePMF_apply (L : Matrix ι ι ℝ) (hL : L.PosSemidef) (S : Finset ι) :
    lEnsemblePMF L hL S = ENNReal.ofReal (L.principalMinor S / (1 + L).det) := by rfl

/-- Real point mass of `PaperLib.ProbabilityTheory.lEnsemblePMF`:
`((lEnsemblePMF L hL) S).toReal = L.principalMinor S / (1 + L).det`. -/
@[simp, grind =]
theorem toReal_lEnsemblePMF_apply (L : Matrix ι ι ℝ) (hL : L.PosSemidef) (S : Finset ι) :
    ((lEnsemblePMF L hL) S).toReal = L.principalMinor S / (1 + L).det := by
  have hdet_pos : 0 < (1 + L).det :=
    lt_of_lt_of_le zero_lt_one (PaperLib.Matrix.one_le_det_one_add_of_posSemidef hL)
  rw [lEnsemblePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (PaperLib.Matrix.principalMinor_nonneg_of_posSemidef hL S) hdet_pos.le)]

/-- **$L$-ensemble probability measure** on `Finset ι` induced by `lEnsemblePMF L hL`. -/
def lEnsembleMeasure (L : Matrix ι ι ℝ) (hL : L.PosSemidef) : Measure (Finset ι) :=
  (lEnsemblePMF L hL).toMeasure

/-- Definitional formula for `PaperLib.ProbabilityTheory.lEnsembleMeasure`. -/
theorem lEnsembleMeasure_def (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    lEnsembleMeasure L hL = (lEnsemblePMF L hL).toMeasure := by rfl

/-- `lEnsembleMeasure L hL` is a probability measure on `Finset ι`. -/
instance instIsProbabilityMeasureLEnsembleMeasure (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    IsProbabilityMeasure (lEnsembleMeasure L hL) := PMF.toMeasure.isProbabilityMeasure _

/-- Expectation under `lEnsembleMeasure L hL` expands as a finite sum weighted by
`L.principalMinor S / (1 + L).det`. -/
theorem integral_lEnsembleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : Matrix ι ι ℝ) (hL : L.PosSemidef) (f : Finset ι → E) :
    ∫ S, f S ∂(lEnsembleMeasure L hL) =
      ∑ S : Finset ι, (L.principalMinor S / (1 + L).det) • f S := by
  rw [lEnsembleMeasure_def, PMF.integral_eq_sum]; simp only [toReal_lEnsemblePMF_apply]

/-- **Kulesza–Taskar marginal inclusion identity.** Under `lEnsembleMeasure L hL`, the real
probability of the event `{S | T ⊆ S}` equals `(L * (L + 1)⁻¹).principalMinor T` for every
`T : Finset ι`. -/
theorem lEnsembleMeasure_real_superset (L : Matrix ι ι ℝ) (hL : L.PosSemidef) (T : Finset ι) :
    (lEnsembleMeasure L hL).real {S : Finset ι | T ⊆ S} = (L * (L + 1)⁻¹).principalMinor T := by
  have hdet_pos : 0 < (1 + L).det :=
    lt_of_lt_of_le zero_lt_one (PaperLib.Matrix.one_le_det_one_add_of_posSemidef hL)
  have hdet_unit : IsUnit (L + 1).det :=
    (_root_.Matrix.isUnit_iff_isUnit_det _).mp (PaperLib.Matrix.isUnit_add_one_of_posSemidef hL)
  have hdet_comm : (L + 1).det = (1 + L).det := by rw [add_comm]
  rw [lEnsembleMeasure_def, measureReal_toMeasure_fintype]
  have hsum :
      (∑ S : Finset ι, ({S' : Finset ι | T ⊆ S'}.indicator
          (fun U ↦ ((lEnsemblePMF L hL) U).toReal) S)) =
        (∑ S : Finset ι with T ⊆ S, L.principalMinor S) / (1 + L).det := by
    rw [Finset.sum_div, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by by_cases hTS : T ⊆ S <;> simp [hTS]
  rw [hsum, PaperLib.Matrix.sum_principalMinor_superset_eq]
  let P : Matrix ι ι ℝ := _root_.Matrix.diagonal fun i : ι ↦ if i ∈ T then (1 : ℝ) else 0
  have hshift :
      _root_.Matrix.diagonal (fun i : ι ↦ if i ∈ T then (0 : ℝ) else 1) + L =
        (1 - P * (L + 1)⁻¹) * (L + 1) := by
    have hdiag : _root_.Matrix.diagonal (fun i : ι ↦ if i ∈ T then (0 : ℝ) else 1) = 1 - P := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [P, hi]
      · simp [P, hij, _root_.Matrix.one_apply_ne hij]
    rw [hdiag, _root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc,
      _root_.Matrix.nonsing_inv_mul (L + 1) hdet_unit, _root_.Matrix.mul_one]
    abel
  have hinv_eq : (1 : Matrix ι ι ℝ) - (L + 1)⁻¹ = L * (L + 1)⁻¹ :=
    sub_eq_iff_eq_add.mpr
      ((sub_eq_iff_eq_add.mp (PaperLib.Matrix.one_sub_mul_inv_add_one_eq_inv hL)).trans
        (add_comm _ _))
  rw [hshift, _root_.Matrix.det_mul, hdet_comm, mul_div_cancel_right₀ _ hdet_pos.ne',
    PaperLib.Matrix.det_one_sub_diagonal_ite_mul (L + 1)⁻¹ T, hinv_eq]

/-- `lEnsembleMeasure L hL` is a discrete determinantal point process with marginal kernel
`L * (L + 1)⁻¹`. -/
theorem isDiscreteDPP_lEnsembleMeasure (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    IsDiscreteDPP (L * (L + 1)⁻¹) (lEnsembleMeasure L hL) :=
  isDiscreteDPP_iff.mpr ⟨inferInstance, lEnsembleMeasure_real_superset L hL⟩

/-- **Kulesza–Taskar law equivalence (`Measure` form).** The $L$-ensemble measure
`lEnsembleMeasure L hL` coincides with `dppMeasure (L * (L + 1)⁻¹)`. -/
theorem lEnsembleMeasure_eq_dppMeasure (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    lEnsembleMeasure L hL =
      dppMeasure (L * (L + 1)⁻¹) (PaperLib.Matrix.posSemidef_mul_inv_add_one hL)
        (PaperLib.Matrix.posSemidef_one_sub_mul_inv_add_one hL) :=
  (isDiscreteDPP_lEnsembleMeasure L hL).eq (isDiscreteDPP_dppMeasure _ _ _)

/-- **Kulesza–Taskar law equivalence (`PMF` form).** The $L$-ensemble probability mass function
`lEnsemblePMF L hL` coincides with `dppPMF (L * (L + 1)⁻¹)`. -/
theorem lEnsemblePMF_eq_dppPMF (L : Matrix ι ι ℝ) (hL : L.PosSemidef) :
    lEnsemblePMF L hL =
      dppPMF (L * (L + 1)⁻¹) (PaperLib.Matrix.posSemidef_mul_inv_add_one hL)
        (PaperLib.Matrix.posSemidef_one_sub_mul_inv_add_one hL) := by
  apply pmf_eq_of_toMeasure_eq
  rw [← lEnsembleMeasure_def, ← dppMeasure_def]
  exact lEnsembleMeasure_eq_dppMeasure L hL

end LEnsemble

section KDppAndVolumeSampling

variable {ι m n κ : Type*}

/-- Normalization of the fixed-size $k$-DPP weights over `Finset ι` when `k ≤ L.rank`. -/
lemma sum_ofReal_kDpp [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) :
    ∑ S : Finset ι,
        ENNReal.ofReal (if S.card = k then L.principalMinor S / L.principalMinorSum k else 0) =
      1 := by
  have hpms_pos : 0 < L.principalMinorSum k :=
    (PaperLib.Matrix.principalMinorSum_pos_iff_le_rank hL k).mpr hk
  have hnn : ∀ S : Finset ι,
      0 ≤ (if S.card = k then L.principalMinor S / L.principalMinorSum k else 0) := fun S ↦ by
    split_ifs
    · exact div_nonneg (PaperLib.Matrix.principalMinor_nonneg_of_posSemidef hL S) hpms_pos.le
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnn S, ← Finset.sum_filter, ← Finset.sum_div]
  have hfilt :
      (Finset.univ.filter fun S : Finset ι ↦ S.card = k) = Finset.univ.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, ← _root_.Matrix.principalMinorSum_def, div_self hpms_pos.ne', ENNReal.ofReal_one]

/-- **Fixed-size $k$-DPP (`PMF`).** Given positive semidefinite `L : Matrix ι ι ℝ` and
`hk : k ≤ L.rank`, `kDppPMF L k hL hk` assigns probability mass
`L.principalMinor S / L.principalMinorSum k` to subsets `S : Finset ι` of cardinality `k` and `0`
otherwise. -/
def kDppPMF [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) : PMF (Finset ι) :=
  PMF.ofFintype
    (fun S ↦ ENNReal.ofReal (if S.card = k then L.principalMinor S / L.principalMinorSum k else 0))
    (sum_ofReal_kDpp L k hL hk)

/-- Definitional formula for `PaperLib.ProbabilityTheory.kDppPMF`. -/
theorem kDppPMF_def [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) :
    kDppPMF L k hL hk =
      PMF.ofFintype
        (fun S ↦
          ENNReal.ofReal (if S.card = k then L.principalMinor S / L.principalMinorSum k else 0))
        (sum_ofReal_kDpp L k hL hk) := by rfl

/-- `ℝ≥0∞`-valued point mass of `PaperLib.ProbabilityTheory.kDppPMF`. -/
theorem kDppPMF_apply [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) (S : Finset ι) :
    kDppPMF L k hL hk S =
      ENNReal.ofReal (if S.card = k then L.principalMinor S / L.principalMinorSum k else 0) := by
  rfl

/-- Real point mass of `PaperLib.ProbabilityTheory.kDppPMF`. -/
@[simp, grind =]
theorem toReal_kDppPMF_apply [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) (S : Finset ι) :
    ((kDppPMF L k hL hk) S).toReal =
      if S.card = k then L.principalMinor S / L.principalMinorSum k else 0 := by
  have hpms_pos : 0 < L.principalMinorSum k :=
    (PaperLib.Matrix.principalMinorSum_pos_iff_le_rank hL k).mpr hk
  rw [kDppPMF_apply]; split_ifs
  · exact ENNReal.toReal_ofReal
      (div_nonneg (PaperLib.Matrix.principalMinor_nonneg_of_posSemidef hL S) hpms_pos.le)
  · simp

/-- **Fixed-size $k$-DPP probability measure** on `Finset ι`. -/
def kDppMeasure [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) : Measure (Finset ι) := (kDppPMF L k hL hk).toMeasure

/-- Definitional formula for `PaperLib.ProbabilityTheory.kDppMeasure`. -/
theorem kDppMeasure_def [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (k : ℕ)
    (hL : L.PosSemidef) (hk : k ≤ L.rank) :
    kDppMeasure L k hL hk = (kDppPMF L k hL hk).toMeasure := by rfl

/-- `kDppMeasure L k hL hk` is a probability measure on `Finset ι`. -/
instance instIsProbabilityMeasureKDppMeasure [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ)
    (k : ℕ) (hL : L.PosSemidef) (hk : k ≤ L.rank) :
    IsProbabilityMeasure (kDppMeasure L k hL hk) := PMF.toMeasure.isProbabilityMeasure _

/-- Expectation under `kDppMeasure L k hL hk` expands over `Finset.univ.powersetCard k`. -/
theorem integral_kDppMeasure [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (L : Matrix ι ι ℝ) (k : ℕ) (hL : L.PosSemidef)
    (hk : k ≤ L.rank) (f : Finset ι → E) :
    ∫ S, f S ∂(kDppMeasure L k hL hk) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        (L.principalMinor S / L.principalMinorSum k) • f S := by
  rw [kDppMeasure_def, PMF.integral_eq_sum]
  have hfilt : (Finset.univ.filter fun S : Finset ι ↦ S.card = k) = Finset.univ.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [toReal_kDppPMF_apply]; split_ifs <;> simp

/-- **Conditional-law characterization of `kDppMeasure`.** For every event `A : Set (Finset ι)`,
`(kDppMeasure L k hL hk).real A` equals the conditional probability of `A` given `{S | S.card = k}`
under `lEnsembleMeasure L hL`. -/
theorem kDppMeasure_real_eq_div_lEnsembleMeasure_real [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (k : ℕ) (hL : L.PosSemidef) (hk : k ≤ L.rank) (A : Set (Finset ι)) :
    (kDppMeasure L k hL hk).real A =
      (lEnsembleMeasure L hL).real (A ∩ {S : Finset ι | S.card = k}) /
        (lEnsembleMeasure L hL).real {S : Finset ι | S.card = k} := by
  have hdet_ne : (1 + L).det ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (PaperLib.Matrix.one_le_det_one_add_of_posSemidef hL)).ne'
  rw [kDppMeasure_def, lEnsembleMeasure_def, measureReal_toMeasure_fintype,
    measureReal_toMeasure_fintype, measureReal_toMeasure_fintype]
  have hden :
      (∑ S : Finset ι,
          ({S' : Finset ι | S'.card = k}.indicator
            (fun U ↦ ((lEnsemblePMF L hL) U).toReal) S)) =
        L.principalMinorSum k / (1 + L).det := by
    rw [_root_.Matrix.principalMinorSum_def, Finset.sum_div]
    have hfilt :
        (Finset.univ.filter fun S : Finset ι ↦ S.card = k) = Finset.univ.powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [← hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S.card = k <;> simp [hS]
  have hnum :
      (∑ S : Finset ι,
          ((A ∩ {S' : Finset ι | S'.card = k}).indicator
            (fun U ↦ ((lEnsemblePMF L hL) U).toReal) S)) =
        (∑ S : Finset ι,
          A.indicator (fun U ↦ if U.card = k then L.principalMinor U else 0) S) / (1 + L).det := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hSA : S ∈ A <;> by_cases hSk : S.card = k <;> simp [hSA, hSk]
  have hlhs :
      (∑ S : Finset ι, A.indicator (fun U ↦ ((kDppPMF L k hL hk) U).toReal) S) =
        (∑ S : Finset ι,
          A.indicator (fun U ↦ if U.card = k then L.principalMinor U else 0) S) /
          L.principalMinorSum k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hSA : S ∈ A <;> by_cases hSk : S.card = k <;> simp [hSA, hSk]
  rw [hlhs, hnum, hden, div_div_div_cancel_right₀ hdet_ne]

/-- Normalization of the size-`k` volume-sampling weights over `Finset n` when `k ≤ A.rank`. -/
lemma sum_ofReal_volumeSampling [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    ∑ S : Finset n,
        ENNReal.ofReal
          (if S.card = k then (Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k else 0) =
      1 :=
  sum_ofReal_kDpp (Aᵀ * A) k (_root_.Matrix.posSemidef_transpose_mul_self A)
    (by rwa [_root_.Matrix.rank_transpose_mul_self])

/-- **Size-`k` volume-sampling distribution (`PMF`)** on column subsets `Finset n` of a matrix
`A : Matrix m n ℝ` with `hk : k ≤ A.rank`, assigning weight
`(Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k` to subsets `S` of size `k`. -/
def volumeSamplingPMF [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) : PMF (Finset n) :=
  PMF.ofFintype
    (fun S ↦
      ENNReal.ofReal
        (if S.card = k then (Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k else 0))
    (sum_ofReal_volumeSampling A k hk)

/-- Definitional formula for `PaperLib.ProbabilityTheory.volumeSamplingPMF`. -/
theorem volumeSamplingPMF_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    volumeSamplingPMF A k hk =
      PMF.ofFintype
        (fun S ↦
          ENNReal.ofReal
            (if S.card = k then (Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k else 0))
        (sum_ofReal_volumeSampling A k hk) := by rfl

/-- `ℝ≥0∞`-valued point mass of `PaperLib.ProbabilityTheory.volumeSamplingPMF`. -/
theorem volumeSamplingPMF_apply [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) (S : Finset n) :
    volumeSamplingPMF A k hk S =
      ENNReal.ofReal
        (if S.card = k then (Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k else 0) := by
  rfl

/-- Real point mass of `PaperLib.ProbabilityTheory.volumeSamplingPMF`. -/
@[simp, grind =]
theorem toReal_volumeSamplingPMF_apply [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) (S : Finset n) :
    ((volumeSamplingPMF A k hk) S).toReal =
      if S.card = k then (Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k else 0 :=
  toReal_kDppPMF_apply (Aᵀ * A) k (_root_.Matrix.posSemidef_transpose_mul_self A)
    (by rwa [_root_.Matrix.rank_transpose_mul_self]) S

/-- **Size-`k` volume-sampling probability measure** on `Finset n`. -/
def volumeSamplingMeasure [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) : Measure (Finset n) :=
  (volumeSamplingPMF A k hk).toMeasure

/-- Definitional formula for `PaperLib.ProbabilityTheory.volumeSamplingMeasure`. -/
theorem volumeSamplingMeasure_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    volumeSamplingMeasure A k hk = (volumeSamplingPMF A k hk).toMeasure := by rfl

/-- `volumeSamplingMeasure A k hk` is a probability measure on `Finset n`. -/
instance instIsProbabilityMeasureVolumeSamplingMeasure [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    IsProbabilityMeasure (volumeSamplingMeasure A k hk) := PMF.toMeasure.isProbabilityMeasure _

/-- `volumeSamplingPMF A k hk` coincides with `kDppPMF (Aᵀ * A) k`. -/
theorem volumeSamplingPMF_eq_kDppPMF [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    volumeSamplingPMF A k hk =
      kDppPMF (Aᵀ * A) k (_root_.Matrix.posSemidef_transpose_mul_self A)
        (by rwa [_root_.Matrix.rank_transpose_mul_self]) :=
  PMF.ext fun _ ↦ rfl

/-- `volumeSamplingMeasure A k hk` coincides with `kDppMeasure (Aᵀ * A) k`. -/
theorem volumeSamplingMeasure_eq_kDppMeasure [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) :
    volumeSamplingMeasure A k hk =
      kDppMeasure (Aᵀ * A) k (_root_.Matrix.posSemidef_transpose_mul_self A)
        (by rwa [_root_.Matrix.rank_transpose_mul_self]) := by
  rw [volumeSamplingMeasure_def, kDppMeasure_def, volumeSamplingPMF_eq_kDppPMF]

/-- Expectation under `volumeSamplingMeasure A k hk` expands over `Finset.univ.powersetCard k`. -/
theorem integral_volumeSamplingMeasure [Fintype m] [Fintype n] [DecidableEq n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Matrix m n ℝ) (k : ℕ) (hk : k ≤ A.rank) (f : Finset n → E) :
    ∫ S, f S ∂(volumeSamplingMeasure A k hk) =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        ((Aᵀ * A).principalMinor S / (Aᵀ * A).principalMinorSum k) • f S :=
  integral_kDppMeasure (Aᵀ * A) k (_root_.Matrix.posSemidef_transpose_mul_self A)
    (by rwa [_root_.Matrix.rank_transpose_mul_self]) f

/-- **Rank-`k` right-singular-vector factorization of volume sampling (Gram-factorization form).**
If `A : Matrix m n ℝ` has rank `Fintype.card κ` and `V : Matrix n κ ℝ` satisfies `Vᵀ * V = 1` and
`Aᵀ * A = V * Λ * Vᵀ` for some `Λ : Matrix κ κ ℝ`, then volume sampling at size `Fintype.card κ`
assigns mass `(V * Vᵀ).principalMinor S` to each `S` of cardinality `Fintype.card κ`. -/
theorem toReal_volumeSamplingPMF_of_transpose_mul_self_eq [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix m n ℝ} {V : Matrix n κ ℝ} {Λ : Matrix κ κ ℝ}
    (hA : A.rank = Fintype.card κ) (hV : Vᵀ * V = 1) (hATA : Aᵀ * A = V * Λ * Vᵀ)
    (S : Finset n) :
    ((volumeSamplingPMF A (Fintype.card κ) hA.ge) S).toReal =
      if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0 := by
  rw [toReal_volumeSamplingPMF_apply]
  split_ifs with hS
  · have hpms_pos : 0 < (Aᵀ * A).principalMinorSum (Fintype.card κ) := by
      have hpsd : (Aᵀ * A).PosSemidef := _root_.Matrix.posSemidef_transpose_mul_self A
      have hrk : Fintype.card κ ≤ (Aᵀ * A).rank := by
        rw [_root_.Matrix.rank_transpose_mul_self]; exact hA.ge
      exact (PaperLib.Matrix.principalMinorSum_pos_iff_le_rank hpsd (Fintype.card κ)).mpr hrk
    have hpms_eq : (Aᵀ * A).principalMinorSum (Fintype.card κ) = Λ.det := by
      rw [hATA, PaperLib.Matrix.principalMinorSum_mul_card (V * Λ) Vᵀ, ← _root_.Matrix.mul_assoc,
        hV, _root_.Matrix.one_mul]
    rw [hpms_eq, hATA, PaperLib.Matrix.principalMinor_mul_mul_transpose_of_card_eq V Λ hS,
      mul_div_cancel_left₀ _ (hpms_eq ▸ hpms_pos).ne']
  · rfl

/-- **Rank-`k` SVD equivalence between volume sampling and projection DPPs (`PMF` form).** If
`A : Matrix m n ℝ` has rank `Fintype.card κ`, `V : Matrix n κ ℝ` satisfies `Vᵀ * V = 1`, and
`Aᵀ * A = V * Λ * Vᵀ`, then `volumeSamplingPMF A (Fintype.card κ) hA.ge = projDppPMF V hV`. -/
theorem volumeSamplingPMF_eq_projDppPMF_of_transpose_mul_self_eq
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {A : Matrix m n ℝ} {V : Matrix n κ ℝ} {Λ : Matrix κ κ ℝ}
    (hA : A.rank = Fintype.card κ) (hV : Vᵀ * V = 1) (hATA : Aᵀ * A = V * Λ * Vᵀ) :
    volumeSamplingPMF A (Fintype.card κ) hA.ge = projDppPMF V hV :=
  pmf_eq_of_forall_toReal_eq fun S ↦ by
    rw [toReal_volumeSamplingPMF_of_transpose_mul_self_eq hA hV hATA S, toReal_projDppPMF_apply]

/-- **Rank-`k` SVD equivalence between volume sampling and projection DPPs (`Measure` form).** If
`A : Matrix m n ℝ` has rank `Fintype.card κ`, `V : Matrix n κ ℝ` satisfies `Vᵀ * V = 1`, and
`Aᵀ * A = V * Λ * Vᵀ`, then
`volumeSamplingMeasure A (Fintype.card κ) hA.ge = projDppMeasure V hV`. -/
theorem volumeSamplingMeasure_eq_projDppMeasure_of_transpose_mul_self_eq
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {A : Matrix m n ℝ} {V : Matrix n κ ℝ} {Λ : Matrix κ κ ℝ}
    (hA : A.rank = Fintype.card κ) (hV : Vᵀ * V = 1) (hATA : Aᵀ * A = V * Λ * Vᵀ) :
    volumeSamplingMeasure A (Fintype.card κ) hA.ge = projDppMeasure V hV := by
  rw [volumeSamplingMeasure_def, projDppMeasure_def,
    volumeSamplingPMF_eq_projDppPMF_of_transpose_mul_self_eq hA hV hATA]

/-- **Rank-`k` right-singular-vector factorization of volume sampling (row-projector form).** If
`A : Matrix m n ℝ` has rank `Fintype.card κ` and `V : Matrix n κ ℝ` satisfies `Vᵀ * V = 1` and
`A * V * Vᵀ = A`, then volume sampling at size `Fintype.card κ` assigns mass
`(V * Vᵀ).principalMinor S` to each `S` of cardinality `Fintype.card κ`. -/
theorem toReal_volumeSamplingPMF_of_mul_mul_transpose_eq [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix m n ℝ} {V : Matrix n κ ℝ}
    (hA : A.rank = Fintype.card κ) (hV : Vᵀ * V = 1) (hAV : A * V * Vᵀ = A) (S : Finset n) :
    ((volumeSamplingPMF A (Fintype.card κ) hA.ge) S).toReal =
      if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0 := by
  have hATA : Aᵀ * A = V * ((A * V)ᵀ * (A * V)) * Vᵀ := by
    calc Aᵀ * A = (A * V * Vᵀ)ᵀ * (A * V * Vᵀ) := by rw [hAV]
      _ = V * ((A * V)ᵀ * (A * V)) * Vᵀ := by
          simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
  exact toReal_volumeSamplingPMF_of_transpose_mul_self_eq hA hV hATA S

/-- Row volume sampling on an orthonormal-column matrix `V : Matrix n κ ℝ` (`Vᵀ * V = 1`)
coincides with `projDppPMF V hV`. -/
theorem volumeSamplingPMF_transpose_eq_projDppPMF [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (V : Matrix n κ ℝ) (hV : Vᵀ * V = 1) :
    volumeSamplingPMF Vᵀ (Fintype.card κ)
      (by rw [_root_.Matrix.rank_transpose,
        PaperLib.Matrix.rank_eq_card_of_transpose_mul_self hV]) =
      projDppPMF V hV := by
  have hVT : Vᵀ.rank = Fintype.card κ := by
    rw [_root_.Matrix.rank_transpose, PaperLib.Matrix.rank_eq_card_of_transpose_mul_self hV]
  have hgram : (Vᵀ)ᵀ * Vᵀ = V * (1 : Matrix κ κ ℝ) * Vᵀ := by
    rw [_root_.Matrix.transpose_transpose, _root_.Matrix.mul_one]
  exact volumeSamplingPMF_eq_projDppPMF_of_transpose_mul_self_eq hVT hV hgram

/-- Row volume sampling on an orthonormal-column matrix `V : Matrix n κ ℝ` (`Vᵀ * V = 1`)
coincides with `projDppMeasure V hV`. -/
theorem volumeSamplingMeasure_transpose_eq_projDppMeasure [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (V : Matrix n κ ℝ) (hV : Vᵀ * V = 1) :
    volumeSamplingMeasure Vᵀ (Fintype.card κ)
      (by rw [_root_.Matrix.rank_transpose,
        PaperLib.Matrix.rank_eq_card_of_transpose_mul_self hV]) =
      projDppMeasure V hV := by
  rw [volumeSamplingMeasure_def, projDppMeasure_def,
    volumeSamplingPMF_transpose_eq_projDppPMF V hV]

/-- **Full-column-rank row-volume-sampling point-mass formula.** For `X : Matrix m κ ℝ` with
`X.rank = Fintype.card κ` and any `S : Finset m` equipped with `e : κ ≃ S`, the real probability of
`S` under `volumeSamplingPMF Xᵀ (Fintype.card κ)` equals
`(X.submatrix (Subtype.val ∘ e) id).det ^ 2 / (Xᵀ * X).det`. -/
theorem toReal_volumeSamplingPMF_transpose_of_rank_eq [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {X : Matrix m κ ℝ} (hX : X.rank = Fintype.card κ)
    (S : Finset m) (e : κ ≃ S) :
    ((volumeSamplingPMF Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)) S).toReal =
      (X.submatrix (Subtype.val ∘ e) id).det ^ 2 / (Xᵀ * X).det := by
  have hScard : S.card = Fintype.card κ := by
    rw [← Fintype.card_coe S, Fintype.card_congr e.symm]
  simp only [toReal_volumeSamplingPMF_apply, hScard, ↓reduceIte, _root_.Matrix.transpose_transpose,
    PaperLib.Matrix.principalMinor_mul_transpose_of_equiv X S e,
    PaperLib.Matrix.principalMinorSum_mul_transpose_card X]

/-- **Support characterization of full-column-rank row volume sampling.** A subset `S : Finset m`
lies in the support of `volumeSamplingPMF Xᵀ (Fintype.card κ)` if and only if there exists a
bijection `e : κ ≃ S` such that `X.submatrix (Subtype.val ∘ e) id` is nonsingular (`IsUnit`). -/
theorem mem_support_volumeSamplingPMF_transpose_iff [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {X : Matrix m κ ℝ} (hX : X.rank = Fintype.card κ)
    (S : Finset m) :
    S ∈ (volumeSamplingPMF Xᵀ (Fintype.card κ)
        (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)).support ↔
      ∃ e : κ ≃ S, IsUnit (X.submatrix (Subtype.val ∘ e) id) := by
  set p :=
    volumeSamplingPMF Xᵀ (Fintype.card κ) (by rw [_root_.Matrix.rank_transpose]; exact hX.ge)
  have hdet_pos : 0 < (Xᵀ * X).det := PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq hX
  have htoReal : p S ≠ 0 ↔ (p S).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]; exact ⟨fun h ↦ ⟨h, p.apply_ne_top S⟩, fun h ↦ h.1⟩
  rw [PMF.mem_support_iff, htoReal]
  constructor
  · intro hne
    have hcard : S.card = Fintype.card κ := by
      by_contra hnc
      simp [p, hnc] at hne
    obtain ⟨e⟩ := Fintype.truncEquivOfCardEq (hcard.symm.trans (Fintype.card_coe S).symm)
    rw [toReal_volumeSamplingPMF_transpose_of_rank_eq hX S e, div_ne_zero_iff] at hne
    have hdet_ne : (X.submatrix (Subtype.val ∘ e) id).det ≠ 0 :=
      (pow_ne_zero_iff two_ne_zero).mp hne.1
    exact ⟨e, (_root_.Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit⟩
  · rintro ⟨e, hunit⟩
    rw [toReal_volumeSamplingPMF_transpose_of_rank_eq hX S e]
    exact div_ne_zero (pow_ne_zero 2 ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero)
      hdet_pos.ne'

end KDppAndVolumeSampling

end PaperLib.ProbabilityTheory
