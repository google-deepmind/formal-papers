module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
import TauCeti.Data.Finset.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-! # Finite Determinantal Point Processes, Spectral Mixtures, and Schur Conditioning

This module develops determinantal point processes (DPPs) on finite ground sets `ι`:
1. **Projection DPPs (`PaperLib.ProbabilityTheory.projDppPMF`,
   `PaperLib.ProbabilityTheory.projDppMeasure`)**: normalization via Cauchy–Binet, squared
   maximal-minor support characterization, upward inclusion marginals `(V * Vᵀ).principalMinor T`,
   singleton leverage scores `∑ j, (V i j) ^ 2`, and linear-statistic mean and variance.
2. **Discrete DPPs and Boolean Möbius uniqueness (`PaperLib.ProbabilityTheory.IsDiscreteDPP`)**:
   inclusion-exclusion singleton recovery, uniqueness of finite measures with prescribed upward
   inclusion probabilities, and discrete linear-statistic mean and variance formulas.
3. **HKPV spectral mixture (`PaperLib.ProbabilityTheory.dppPMF`,
   `PaperLib.ProbabilityTheory.dppMeasure`)**: existence and uniqueness for symmetric contractions
   `0 ≤ K ≤ 1`, agreement with `projDppMeasure` on `V * Vᵀ`, and the rank-`K.rank`
   Poisson-binomial / independent-Bernoulli cardinality law.
4. **Schur conditioning and subspace reduction (`PaperLib.Matrix.schurKernel`)**: contraction
   closure, disjoint union minor factorization, conditional law under `(S ∪ ·)`, and orthonormal
   nullspace factorization `(V * Vᵀ).schurKernel S = (V * B) * (V * B)ᵀ`.

## Main declarations

* `PaperLib.Matrix`: `principalMinor_mul_transpose_eq_sq_det`, `posSemidef_one_sub_mul_transpose`,
  `posSemidef_mul_transpose_of_transpose_mul_self`, `sum_powersetCard_principalMinor_mul_transpose`,
  `IsHermitian.eigenvectorUnitary_transpose_mul_self`, `PosSemidef.eigenvalues_mem_unitInterval`,
  `IsHermitian.eigenvectorUnitary_mul_transpose_self`,
  `IsHermitian.eq_eigenvectorUnitary_mul_diagonal_mul_transpose`,
  `IsHermitian.eigenvectorUnitary_submatrix_transpose_mul_self`, `schurKernel`, `schurKernel_def`,
  `schurKernel_apply`, `schurKernel_empty`, `schurKernel_zero`, `IsSymm.schurKernel`,
  `IsHermitian.schurKernel`, `posDef_submatrix_of_principalMinor_pos`, `posSemidef_schurKernel`,
  `isUnit_submatrix_of_principalMinor_pos`, `posSemidef_one_sub_schurKernel`,
  `schurKernel_apply_eq_zero_left`, `schurKernel_apply_eq_zero_right`,
  `principalMinor_union_eq_mul_schurKernel`, `posDef_submatrix_mul_transpose_of_rank_eq_card`,
  `principalMinor_mul_transpose_pos_of_rank_eq_card`, `transpose_mul_self_of_orthonormal_nullspace`,
  `exists_orthonormal_nullspace_matrix`, `mul_transpose_eq_one_sub_proj_of_orthonormal_nullspace`,
  `schurKernel_mul_transpose_eq_of_orthonormal_nullspace`
* `PaperLib.ProbabilityTheory`: `sum_ofReal_projDppWeight_eq_one`, `projDppPMF`, `projDppMeasure`,
`toReal_projDppPMF_apply`, `toReal_projDppPMF_of_card_eq`, `toReal_projDppPMF_of_card_ne`,
`integral_projDppMeasure`, `mem_support_projDppPMF_iff`, `projDppMeasure_real_superset`,
`mem_support_projDppPMF_iff_exists_equiv_isUnit`, `projDppMeasure_real_mem_eq_diag`,
`projDppMeasure_real_mem`, `projDppMeasure_real_card_eq`, `integral_sum_projDppMeasure`,
`variance_sum_projDppMeasure`, `IsDiscreteDPP`, `isDiscreteDPP_def`, `isDiscreteDPP_iff`,
`IsDiscreteDPP.isProbabilityMeasure`, `IsDiscreteDPP.measureReal_superset`, `IsDiscreteDPP.eq`,
`IsDiscreteDPP.integral_sum`, `IsDiscreteDPP.variance_sum`,
`IsDiscreteDPP.variance_sum_of_isSymm_of_mul_self`, `isDiscreteDPP_projDppMeasure`,
`pmf_eq_of_toMeasure_eq`, `measureReal_singleton_eq_sum_powerset_compl`,
`measure_eq_of_forall_measureReal_superset_eq`, `dppPMF`, `dppMeasure`, `toReal_dppPMF_apply`,
`integral_dppMeasure`, `dppMeasure_real_superset`, `isDiscreteDPP_dppMeasure`, `dppMeasure_congr`,
`dppPMF_congr`, `dppMeasure_mul_transpose_eq_projDppMeasure`, `dppPMF_mul_transpose_eq_projDppPMF`,
`hasLaw_card_dppMeasure`, `exists_indep_bernoulli_hasLaw_card_dppMeasure`,
`disjoint_of_mem_support_dppPMF_schurKernel`,
`map_union_dppMeasure_schurKernel_eq_cond`,
`dppMeasure_schurKernel_mul_transpose_eq_projDppMeasure`,
`dppPMF_schurKernel_mul_transpose_eq_projDppPMF`, `mem_support_dppPMF_schurKernel_mul_transpose`

## References

* Laura Grigori, Zhipeng Xue, *Incremental Column Subset Selection via Conditional Determinantal
  Point Processes*, arXiv:2609.20556 (2026) (source licensed under CC BY 4.0). -/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal _root_.Matrix NNReal InnerProductSpace _root_.ProbabilityTheory
  unitInterval

namespace PaperLib.Matrix

open PaperLib _root_.Matrix

section ProjectionMinors
variable {ι κ R : Type*}

/-- Over any commutative ring `R`, for `V : Matrix ι κ R`, `S : Finset ι`, and `e : κ ≃ S`,
`(V * Vᵀ).principalMinor S` equals `(V.submatrix (Subtype.val ∘ e) id).det ^ 2`. -/
theorem principalMinor_mul_transpose_eq_sq_det [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing R] (V : Matrix ι κ R) (S : Finset ι) (e : κ ≃ S) :
    (V * Vᵀ).principalMinor S = (V.submatrix (Subtype.val ∘ e) id).det ^ 2 := by
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  have hsub : ((V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val).submatrix e e =
      V.submatrix (Subtype.val ∘ e) id * (V.submatrix (Subtype.val ∘ e) id)ᵀ := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, det_mul, det_transpose, sq]

/-- If `V : Matrix ι κ ℝ` satisfies `Vᵀ * V = 1`, then `V * Vᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose_of_transpose_mul_self [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1) : (V * Vᵀ).PosSemidef := by
  have hidem : (V * Vᵀ)ᴴ * (V * Vᵀ) = V * Vᵀ := by
    calc (V * Vᵀ)ᴴ * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hV, Matrix.mul_one]
  exact hidem ▸ posSemidef_conjTranspose_mul_self (V * Vᵀ)

/-- If `V : Matrix ι κ ℝ` satisfies `Vᵀ * V = 1`, then `1 - V * Vᵀ` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_transpose [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1) : (1 - V * Vᵀ).PosSemidef := by
  have hmul : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    calc (V * Vᵀ) * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hV, Matrix.mul_one]
  have hidem : (1 - V * Vᵀ)ᴴ * (1 - V * Vᵀ) = 1 - V * Vᵀ := by
    have hsymm : (1 - V * Vᵀ)ᴴ = 1 - V * Vᵀ := by simp
    rw [hsymm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hmul, sub_self,
      sub_zero]
  exact hidem ▸ posSemidef_conjTranspose_mul_self (1 - V * Vᵀ)

private lemma principalMinor_mul_transpose_nonneg [DecidableEq ι] [Fintype κ]
    (V : Matrix ι κ ℝ) (S : Finset ι) : 0 ≤ (V * Vᵀ).principalMinor S := by
  rw [principalMinor_def]
  let Vs : Matrix S κ ℝ := V.submatrix (Subtype.val : S → ι) id
  have hsub : (V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val = Vs * Vsᴴ := by
    ext r s; simp [Vs, Matrix.mul_apply]
  rw [hsub]
  exact (posSemidef_self_mul_conjTranspose Vs).det_nonneg

/-- **Cauchy–Binet inclusion marginal identity for orthonormal-column matrices.** -/
theorem sum_powersetCard_principalMinor_mul_transpose [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1) (T : Finset ι) :
    (∑ S ∈ (Finset.univ.powersetCard (Fintype.card κ)).filter (fun S ↦ T ⊆ S),
        (V * Vᵀ).principalMinor S) = (V * Vᵀ).principalMinor T := by
  set k := Fintype.card κ; set n := Fintype.card ι
  let eκ : κ ≃ Fin k := Fintype.equivFin κ; let eι : ι ≃ Fin n := Fintype.equivFin ι
  let Q : Matrix (Fin k) (Fin n) ℝ := (V.submatrix eι.symm eκ.symm)ᵀ
  have hQ : Q * Qᴴ = 1 := by
    ext r s
    have h := congr_fun (congr_fun hV (eκ.symm r)) (eκ.symm s)
    have hsum := Equiv.sum_comp eι.symm fun i ↦ V i (eκ.symm r) * V i (eκ.symm s)
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, eκ.symm.injective.eq_iff, hsum] using h
  have hQQ : Qᴴ * Q = (V * Vᵀ).submatrix eι.symm.toEmbedding eι.symm.toEmbedding := by
    ext a b
    simp only [Q, conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_apply,
      submatrix_apply, transpose_apply, Equiv.coe_toEmbedding]
    exact Equiv.sum_comp eκ.symm fun j ↦ V (eι.symm a) j * V (eι.symm b) j
  let T' : Finset (Fin n) := T.map eι.toEmbedding
  have hpm : ∀ U : Finset (Fin n),
      (Qᴴ * Q).principalMinor U = (V * Vᵀ).principalMinor (U.map eι.symm.toEmbedding) := fun U ↦ by
    rw [hQQ, principalMinor_submatrix (V * Vᵀ) eι.symm.toEmbedding U]
  have hT' : (Qᴴ * Q).principalMinor T' = (V * Vᵀ).principalMinor T := by
    rw [hpm T']; congr 1; ext x; simp [T']
  rw [← hT', principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ T']
  simp_rw [← principalMinor_conjTranspose_mul_image_orderEmb hQ]
  let equivEmb : (Fin k ↪o Fin n) ≃ Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmbEquiv
  symm
  refine Finset.sum_bij
    (fun f _ ↦ (Finset.univ.image (f : Fin k → Fin n)).map eι.symm.toEmbedding)
    (fun f hf ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hf ⊢
      refine ⟨⟨Finset.subset_univ _, ?_⟩, fun x hx ↦
        Finset.mem_map.mpr ⟨eι x, hf (Finset.mem_map.mpr ⟨x, hx, rfl⟩), by simp⟩⟩
      rw [Finset.card_map, Finset.card_image_of_injective _ f.injective, Finset.card_univ,
        Fintype.card_fin])
    (fun f₁ _ f₂ _ hφ ↦ equivEmb.injective <| Subtype.ext <| by
      simpa [equivEmb, Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using
        Finset.map_inj.mp hφ)
    (fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let B : Finset (Fin n) := S.map eι.toEmbedding
      let f : Fin k ↪o Fin n := equivEmb.symm ⟨B, (Finset.card_map _).trans hS.1⟩
      have hf_img : Finset.univ.image (f : Fin k → Fin n) = B := by
        have hmap := congrArg Subtype.val
          (equivEmb.apply_symm_apply ⟨B, (Finset.card_map _).trans hS.1⟩)
        simpa [f, equivEmb, Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using hmap
      refine ⟨f, ?_, by rw [hf_img]; ext x; simp [B]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_img]
      rintro y hy; rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_map.mpr ⟨x, hS.2 hx, rfl⟩)
    (fun f _ ↦ hpm (Finset.univ.image (f : Fin k → Fin n)))
end ProjectionMinors

section SpectralContractions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For real symmetric `K`, `hH.eigenvectorUnitary` satisfies `Uᵀ * U = 1`. -/
theorem IsHermitian.eigenvectorUnitary_transpose_mul_self {K : Matrix ι ι ℝ}
    (hH : K.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary

/-- For real symmetric `K`, `hH.eigenvectorUnitary` satisfies `U * Uᵀ = 1`. -/
theorem IsHermitian.eigenvectorUnitary_mul_transpose_self {K : Matrix ι ι ℝ}
    (hH : K.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ) * (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary

/-- Orthogonal spectral decomposition `K = U * diagonal eig * Uᵀ` of a real symmetric matrix `K`. -/
theorem IsHermitian.eq_eigenvectorUnitary_mul_diagonal_mul_transpose {K : Matrix ι ι ℝ}
    (hH : K.IsHermitian) :
    K = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal hH.eigenvalues * (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hH.spectral_theorem

/-- Restricting the columns of `hH.eigenvectorUnitary` to `J : Finset ι` preserves column
orthonormality. -/
theorem IsHermitian.eigenvectorUnitary_submatrix_transpose_mul_self {K : Matrix ι ι ℝ}
    (hH : K.IsHermitian) (J : Finset ι) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))ᵀ *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι) = 1 := by
  have hsub :
      ((hH.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))ᵀ *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι) =
        ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
          (hH.eigenvectorUnitary : Matrix ι ι ℝ)).submatrix Subtype.val Subtype.val := by
    ext a b; simp [Matrix.mul_apply]
  rw [hsub, hH.eigenvectorUnitary_transpose_mul_self]
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (fun h : (a : ι) = b ↦ hab (Subtype.ext h))]

/-- Every eigenvalue of a real symmetric contraction `K` (`K.PosSemidef` and `(1 - K).PosSemidef`)
belongs to `unitInterval` `[0, 1]`. -/
theorem PosSemidef.eigenvalues_mem_unitInterval {K : Matrix ι ι ℝ}
    (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) (i : ι) :
    hK₀.isHermitian.eigenvalues i ∈ unitInterval := by
  refine ⟨hK₀.eigenvalues_nonneg i, ?_⟩
  let hH := hK₀.isHermitian; let v : ι → ℝ := ⇑(hH.eigenvectorBasis i)
  have hnorm : v ⬝ᵥ v = 1 := by
    simpa [v, Matrix.mul_apply, dotProduct, Matrix.one_apply_eq] using
      congr_fun (congr_fun hH.eigenvectorUnitary_transpose_mul_self i) i
  have hnonneg := hK₁.dotProduct_mulVec_nonneg v
  have heval : star v ⬝ᵥ ((1 - K) *ᵥ v) = 1 - hH.eigenvalues i := by
    rw [star_trivial, sub_mulVec, one_mulVec, hH.mulVec_eigenvectorBasis i, dotProduct_sub,
      dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  linarith
end SpectralContractions

section SchurKernel
variable {ι : Type*} [DecidableEq ι]

/-- The **principal Schur-complement kernel** `K / S = K - K_{:, S} (K_{S, S})⁻¹ K_{S, :}`. -/
def schurKernel (K : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  K - K.submatrix id (Subtype.val : S → ι) * (K.submatrix (Subtype.val : S → ι) Subtype.val)⁻¹ *
    K.submatrix (Subtype.val : S → ι) id

/-- Definitional expansion of `PaperLib.Matrix.schurKernel`. -/
theorem schurKernel_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    K.schurKernel S = K - K.submatrix id (Subtype.val : S → ι) *
      (K.submatrix (Subtype.val : S → ι) Subtype.val)⁻¹ * K.submatrix (Subtype.val : S → ι) id := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.schurKernel`. -/
@[simp, grind =]
theorem schurKernel_apply (K : Matrix ι ι ℝ) (S : Finset ι) (i j : ι) :
    K.schurKernel S i j = K i j - ∑ r : S, ∑ s : S,
      K i r.val * (K.submatrix (Subtype.val : S → ι) Subtype.val)⁻¹ r s * K s.val j := by
  rw [schurKernel_def, Matrix.sub_apply]; congr 1
  rw [Matrix.mul_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [submatrix_apply, id_eq]

/-- Conditioning on `∅` leaves `K` unchanged. -/
@[simp, grind =]
theorem schurKernel_empty (K : Matrix ι ι ℝ) : K.schurKernel ∅ = K := by
  ext i j; simp [schurKernel_apply]

/-- The Schur complement of `0` is `0`. -/
@[simp, grind =]
theorem schurKernel_zero (S : Finset ι) : (0 : Matrix ι ι ℝ).schurKernel S = 0 := by
  ext i j; simp [schurKernel_apply]

/-- Symmetry is preserved by `PaperLib.Matrix.schurKernel`. -/
theorem IsSymm.schurKernel {K : Matrix ι ι ℝ} (hK : K.IsSymm) (S : Finset ι) :
    (K.schurKernel S).IsSymm := by
  rw [IsSymm, schurKernel_def, transpose_sub, hK.eq]; congr 1
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc]
  have h1 : (K.submatrix (Subtype.val : S → ι) id)ᵀ = K.submatrix id (Subtype.val : S → ι) := by
    ext i s; exact hK.apply i s.val
  have h2 : (K.submatrix id (Subtype.val : S → ι))ᵀ = K.submatrix (Subtype.val : S → ι) id := by
    ext s j; exact hK.apply s.val j
  have h3 : (K.submatrix (Subtype.val : S → ι) Subtype.val)ᵀ =
      K.submatrix (Subtype.val : S → ι) Subtype.val := by ext r s; exact hK.apply r.val s.val
  rw [h1, h2, h3]

/-- Hermitian symmetry over `ℝ` is preserved by `PaperLib.Matrix.schurKernel`. -/
theorem IsHermitian.schurKernel {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (S : Finset ι) :
    (K.schurKernel S).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp hK).schurKernel S)

/-- If `K` is positive semidefinite and `0 < K.principalMinor S`, then `K_{S, S}` is `PosDef`. -/
theorem posDef_submatrix_of_principalMinor_pos {K : Matrix ι ι ℝ} (hK₀ : K.PosSemidef)
    {S : Finset ι} (hS : 0 < K.principalMinor S) :
    (K.submatrix (Subtype.val : S → ι) Subtype.val).PosDef :=
  (hK₀.submatrix (Subtype.val : S → ι)).posDef_iff_det_ne_zero.mpr <| by
    rw [← principalMinor_def]; exact hS.ne'

/-- If `K` is positive semidefinite and `0 < K.principalMinor S`, then `K_{S, S}` is a unit. -/
theorem isUnit_submatrix_of_principalMinor_pos {K : Matrix ι ι ℝ} (hK₀ : K.PosSemidef)
    {S : Finset ι} (hS : 0 < K.principalMinor S) :
    IsUnit (K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) :=
  (posDef_submatrix_of_principalMinor_pos hK₀ hS).isUnit

/-- When `K.principalMinor S ≠ 0`, `K.schurKernel S` vanishes on every row `i ∈ S`. -/
theorem schurKernel_apply_eq_zero_left {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : K.principalMinor S ≠ 0) {i : ι} (hi : i ∈ S) (j : ι) : K.schurKernel S i j = 0 := by
  let A : Matrix S S ℝ := K.submatrix (Subtype.val : S → ι) Subtype.val
  have hdet : IsUnit A.det := by rw [← principalMinor_def]; exact hS.isUnit
  have hrow : ((K.submatrix id (Subtype.val : S → ι) * A⁻¹) *
      K.submatrix (Subtype.val : S → ι) id) i j =
      ((A * A⁻¹) * K.submatrix (Subtype.val : S → ι) id) ⟨i, hi⟩ j := by
    simp only [A, Matrix.mul_apply, submatrix_apply, id_eq]
  change K i j - ((K.submatrix id (Subtype.val : S → ι) * A⁻¹) *
      K.submatrix (Subtype.val : S → ι) id) i j = 0
  rw [hrow, Matrix.mul_nonsing_inv A hdet, Matrix.one_mul, submatrix_apply, id_eq, sub_self]

/-- When `K.principalMinor S ≠ 0`, `K.schurKernel S` vanishes on every column `j ∈ S`. -/
theorem schurKernel_apply_eq_zero_right {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : K.principalMinor S ≠ 0) (i : ι) {j : ι} (hj : j ∈ S) : K.schurKernel S i j = 0 := by
  let A : Matrix S S ℝ := K.submatrix (Subtype.val : S → ι) Subtype.val
  have hdet : IsUnit A.det := by rw [← principalMinor_def]; exact hS.isUnit
  have hcol : (K.submatrix id (Subtype.val : S → ι) *
      (A⁻¹ * K.submatrix (Subtype.val : S → ι) id)) i j =
      (K.submatrix id (Subtype.val : S → ι) * (A⁻¹ * A)) i ⟨j, hj⟩ := by
    simp only [A, Matrix.mul_apply, submatrix_apply, id_eq]
  change K i j - ((K.submatrix id (Subtype.val : S → ι) * A⁻¹) *
      K.submatrix (Subtype.val : S → ι) id) i j = 0
  rw [Matrix.mul_assoc, hcol, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one, submatrix_apply,
    id_eq, sub_self]

/-- **Positive-semidefinite closure of `PaperLib.Matrix.schurKernel`.** -/
theorem posSemidef_schurKernel [Finite ι] {K : Matrix ι ι ℝ} (hK₀ : K.PosSemidef) {S : Finset ι}
    (hS : 0 < K.principalMinor S) : (K.schurKernel S).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Matrix S S ℝ := K.submatrix (Subtype.val : S → ι) Subtype.val
  let C : Matrix S ι ℝ := K.submatrix (Subtype.val : S → ι) id
  let E : Matrix ι S ℝ := (1 : Matrix ι ι ℝ).submatrix id Subtype.val
  have hA : A.PosDef := posDef_submatrix_of_principalMinor_pos hK₀ hS
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK₀.isHermitian
  have hAsymm : (A⁻¹)ᵀ = A⁻¹ := isHermitian_iff_isSymm.mp hA.inv.isHermitian
  have hCE : C * E = A := by ext r s; simp [C, E, A, Matrix.mul_apply, Matrix.one_apply]
  have hEK : Eᵀ * K = C := by ext r j; simp [E, C, Matrix.mul_apply, Matrix.one_apply]
  have hKE : K * E = Cᵀ := by
    ext i s; simp [E, C, Matrix.mul_apply, Matrix.one_apply, hKsymm.apply i s.val]
  have hCsub : K.submatrix id (Subtype.val : S → ι) = Cᵀ := by
    ext i s; exact (hKsymm.apply i s.val).symm
  let P : Matrix ι ι ℝ := 1 - E * A⁻¹ * C
  have hcong : Pᴴ * K * P = K.schurKernel S := by
    have hPH : Pᴴ = 1 - Cᵀ * A⁻¹ * Eᵀ := by
      rw [conjTranspose_eq_transpose_of_trivial]
      simp only [P, transpose_sub, transpose_one, transpose_mul, hAsymm, Matrix.mul_assoc]
    have hleft : Pᴴ * K = K - Cᵀ * A⁻¹ * C := by
      rw [hPH, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Cᵀ * A⁻¹) Eᵀ K, hEK,
        Matrix.mul_assoc]
    rw [hleft, Matrix.mul_sub, Matrix.mul_one, schurKernel_def, hCsub, Matrix.sub_mul,
      show K * (E * A⁻¹ * C) = Cᵀ * A⁻¹ * C by
        rw [← Matrix.mul_assoc K (E * A⁻¹) C, ← Matrix.mul_assoc K E A⁻¹, hKE],
      show (Cᵀ * A⁻¹ * C) * (E * A⁻¹ * C) = Cᵀ * A⁻¹ * C by
        rw [← Matrix.mul_assoc (Cᵀ * A⁻¹ * C) (E * A⁻¹) C,
          Matrix.mul_assoc (Cᵀ * A⁻¹) C (E * A⁻¹), ← Matrix.mul_assoc C E A⁻¹, hCE,
          Matrix.mul_assoc Cᵀ A⁻¹ (A * A⁻¹), Matrix.mul_nonsing_inv A hdet, Matrix.mul_one],
      sub_self, sub_zero]
  exact hcong ▸ hK₀.conjTranspose_mul_mul_same P

/-- **Contraction closure of `PaperLib.Matrix.schurKernel`.** -/
theorem posSemidef_one_sub_schurKernel [Finite ι] {K : Matrix ι ι ℝ} (hK₀ : K.PosSemidef)
    (hK₁ : (1 - K).PosSemidef) {S : Finset ι} (hS : 0 < K.principalMinor S) :
    (1 - K.schurKernel S).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Matrix S S ℝ := K.submatrix (Subtype.val : S → ι) Subtype.val
  let C : Matrix S ι ℝ := K.submatrix (Subtype.val : S → ι) id
  have hA : A.PosDef := posDef_submatrix_of_principalMinor_pos hK₀ hS
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK₀.isHermitian
  have hCsub : K.submatrix id (Subtype.val : S → ι) = Cᴴ := by
    ext i s; exact (hKsymm.apply i s.val).symm
  have heq : 1 - K.schurKernel S = (1 - K) + Cᴴ * A⁻¹ * C := by rw [schurKernel_def, hCsub]; abel
  exact heq ▸ hK₁.add (hA.inv.posSemidef.conjTranspose_mul_mul_same C)

private def sumUnionEquiv {S R : Finset ι} (hSR : Disjoint S R) : S ⊕ R ≃ ↥(S ∪ R) where
  toFun
    | Sum.inl x => ⟨x.val, Finset.mem_union_left R x.property⟩
    | Sum.inr y => ⟨y.val, Finset.mem_union_right S y.property⟩
  invFun z := if hz : z.val ∈ S then Sum.inl ⟨z.val, hz⟩
    else Sum.inr ⟨z.val, (Finset.mem_union.mp z.property).resolve_left hz⟩
  left_inv
    | Sum.inl x => by simp [x.property]
    | Sum.inr y => by simp [Finset.disjoint_right.mp hSR y.property]
  right_inv z := by by_cases hz : z.val ∈ S <;> simp [hz]

/-- **Schur determinant factorization for disjoint union principal minors.** -/
theorem principalMinor_union_eq_mul_schurKernel {K : Matrix ι ι ℝ} {S R : Finset ι}
    (hS : K.principalMinor S ≠ 0) (hSR : Disjoint S R) :
    K.principalMinor (S ∪ R) = K.principalMinor S * (K.schurKernel S).principalMinor R := by
  let e : S ⊕ R ≃ ↥(S ∪ R) := sumUnionEquiv hSR
  let A : Matrix S S ℝ := K.submatrix (Subtype.val : S → ι) Subtype.val
  let B : Matrix S R ℝ := K.submatrix (Subtype.val : S → ι) (Subtype.val : R → ι)
  let C : Matrix R S ℝ := K.submatrix (Subtype.val : R → ι) (Subtype.val : S → ι)
  let D : Matrix R R ℝ := K.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι)
  have hA_unit : IsUnit A := by
    rw [isUnit_iff_isUnit_det]; rw [principalMinor_def] at hS; exact hS.isUnit
  let _ : Invertible A := hA_unit.invertible
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  have hblocks : ((K.submatrix (Subtype.val : ↥(S ∪ R) → ι) Subtype.val).submatrix e e) =
      fromBlocks A B C D := by ext (i | i) (j | j) <;> rfl
  rw [hblocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv, ← principalMinor_def]
  congr 1; rw [principalMinor_def]; rfl
end SchurKernel

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory
open PaperLib PaperLib.Matrix _root_.Matrix _root_.ProbabilityTheory

section PMFFiniteHelpers
private lemma toMeasure_real_apply_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = ∑ x : α, A.indicator (fun y ↦ (p y).toReal) x := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  · exact fun x _ ↦ ne_of_lt (lt_of_le_of_lt (Set.indicator_le_self _ _ x) (p.apply_lt_top x))

/-- Two `PMF`s on a measurable singleton space are equal whenever their induced measures agree. -/
theorem pmf_eq_of_toMeasure_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p₁ p₂ : PMF α} (h : p₁.toMeasure = p₂.toMeasure) : p₁ = p₂ :=
  PMF.toMeasure_injective h
end PMFFiniteHelpers

section ProjectionDPP
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Normalization of the projection DPP weights over `Finset ι`. -/
theorem sum_ofReal_projDppWeight_eq_one (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    (∑ S : Finset ι,
        ENNReal.ofReal (if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ by
      split_ifs; exacts [PaperLib.Matrix.principalMinor_mul_transpose_nonneg V S, le_rfl],
    show (∑ S : Finset ι, if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0) =
      ∑ S ∈ (Finset.univ.powersetCard (Fintype.card κ)).filter (fun S ↦ (∅ : Finset ι) ⊆ S),
        (V * Vᵀ).principalMinor S from by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl,
    PaperLib.Matrix.sum_powersetCard_principalMinor_mul_transpose hV ∅,
    _root_.Matrix.principalMinor_empty, ENNReal.ofReal_one]

/-- The **projection determinantal point process** `PMF` on `Finset ι` associated with `V`. -/
def projDppPMF (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) : PMF (Finset ι) :=
  PMF.ofFintype
    (fun S ↦ ENNReal.ofReal (if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0))
    (sum_ofReal_projDppWeight_eq_one V hV)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.projDppPMF`. -/
theorem projDppPMF_def (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    projDppPMF V hV = PMF.ofFintype
      (fun S ↦ ENNReal.ofReal (if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0))
      (sum_ofReal_projDppWeight_eq_one V hV) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.projDppPMF` in `ℝ≥0∞`. -/
theorem projDppPMF_apply (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (S : Finset ι) :
    projDppPMF V hV S =
      ENNReal.ofReal (if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0) := by rfl

/-- Real-valued probability mass of `PaperLib.ProbabilityTheory.projDppPMF` at `S`. -/
@[simp, grind =]
theorem toReal_projDppPMF_apply (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (S : Finset ι) :
    (projDppPMF V hV S).toReal =
      if S.card = Fintype.card κ then (V * Vᵀ).principalMinor S else 0 := by
  rw [projDppPMF_apply, ENNReal.toReal_ofReal]
  split_ifs; exacts [PaperLib.Matrix.principalMinor_mul_transpose_nonneg V S, le_rfl]

/-- On subsets of cardinality `Fintype.card κ`, `(projDppPMF V hV S).toReal` equals
`(V * Vᵀ).principalMinor S`. -/
theorem toReal_projDppPMF_of_card_eq (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) {S : Finset ι}
    (hS : S.card = Fintype.card κ) :
    (projDppPMF V hV S).toReal = (V * Vᵀ).principalMinor S := by simp [hS]

/-- Off cardinality `Fintype.card κ`, `(projDppPMF V hV S).toReal` vanishes. -/
theorem toReal_projDppPMF_of_card_ne (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) {S : Finset ι}
    (hS : S.card ≠ Fintype.card κ) : (projDppPMF V hV S).toReal = 0 := by simp [hS]

/-- The **projection determinantal point process** probability measure on `Finset ι`. -/
def projDppMeasure (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) : Measure (Finset ι) :=
  (projDppPMF V hV).toMeasure

/-- Definitional expansion of `PaperLib.ProbabilityTheory.projDppMeasure`. -/
theorem projDppMeasure_def (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    projDppMeasure V hV = (projDppPMF V hV).toMeasure := by rfl

/-- `PaperLib.ProbabilityTheory.projDppMeasure` is a probability measure on `Finset ι`. -/
instance instIsProbabilityMeasureProjDppMeasure (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    IsProbabilityMeasure (projDppMeasure V hV) :=
  PMF.toMeasure.isProbabilityMeasure (projDppPMF V hV)

/-- Integration of a real-valued function against `PaperLib.ProbabilityTheory.projDppMeasure`. -/
theorem integral_projDppMeasure (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (f : Finset ι → ℝ) :
    ∫ S, f S ∂(projDppMeasure V hV) = ∑ S : Finset ι, (projDppPMF V hV S).toReal * f S := by
  rw [projDppMeasure_def, PMF.integral_eq_sum]; simp only [smul_eq_mul]

/-- Support membership for `projDppPMF V hV` via subset cardinality and minor positivity. -/
theorem mem_support_projDppPMF_iff (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (S : Finset ι) :
    S ∈ (projDppPMF V hV).support ↔
      S.card = Fintype.card κ ∧ 0 < (V * Vᵀ).principalMinor S := by
  rw [PMF.mem_support_iff, projDppPMF_apply, ne_eq, ENNReal.ofReal_eq_zero]
  by_cases hcard : S.card = Fintype.card κ <;> simp [hcard]

/-- Support membership for `projDppPMF V hV` iff there exists `e : κ ≃ S` with `V_{e, :}`
invertible. -/
theorem mem_support_projDppPMF_iff_exists_equiv_isUnit (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1)
    (S : Finset ι) :
    S ∈ (projDppPMF V hV).support ↔ ∃ e : κ ≃ S, IsUnit (V.submatrix (Subtype.val ∘ e) id) := by
  rw [mem_support_projDppPMF_iff]
  constructor
  · rintro ⟨hcard, hpos⟩
    let e : κ ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
    rw [PaperLib.Matrix.principalMinor_mul_transpose_eq_sq_det V S e] at hpos
    have hdet : (V.submatrix (Subtype.val ∘ e) id).det ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    exact ⟨e, (_root_.Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit⟩
  · rintro ⟨e, hu⟩
    refine ⟨by rw [← Fintype.card_coe, Fintype.card_congr e], ?_⟩
    rw [PaperLib.Matrix.principalMinor_mul_transpose_eq_sq_det V S e]
    exact sq_pos_of_ne_zero (((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero)

/-- **Inclusion marginal theorem for projection DPPs.** -/
theorem projDppMeasure_real_superset (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (T : Finset ι) :
    (projDppMeasure V hV).real {S | T ⊆ S} = (V * Vᵀ).principalMinor T := by
  rw [projDppMeasure_def, toMeasure_real_apply_fintype,
    show (∑ S : Finset ι, ({S : Finset ι | T ⊆ S}).indicator
        (fun U ↦ (projDppPMF V hV U).toReal) S) =
      ∑ S ∈ (Finset.univ.powersetCard (Fintype.card κ)).filter (fun S ↦ T ⊆ S),
        (V * Vᵀ).principalMinor S from by
      rw [Finset.sum_filter, Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by
        by_cases hT : T ⊆ S <;> by_cases hc : S.card = Fintype.card κ <;> simp [hT, hc]]
  exact PaperLib.Matrix.sum_powersetCard_principalMinor_mul_transpose hV T

/-- Diagonal-entry form of the singleton inclusion marginal of `projDppMeasure V hV`. -/
theorem projDppMeasure_real_mem_eq_diag (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (i : ι) :
    (projDppMeasure V hV).real {S | i ∈ S} = (V * Vᵀ) i i := by
  rw [show ({S : Finset ι | i ∈ S} : Set (Finset ι)) = {S | ({i} : Finset ι) ⊆ S} by
      ext S; simp,
    projDppMeasure_real_superset, _root_.Matrix.principalMinor_singleton]

/-- **Singleton leverage-score marginal for projection DPPs.** -/
theorem projDppMeasure_real_mem (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (i : ι) :
    (projDppMeasure V hV).real {S | i ∈ S} = ∑ j : κ, (V i j) ^ 2 := by
  rw [projDppMeasure_real_mem_eq_diag, _root_.Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [_root_.Matrix.transpose_apply, sq]

/-- Under `projDppMeasure V hV`, `S.card = Fintype.card κ` holds with probability `1`. -/
theorem projDppMeasure_real_card_eq (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    (projDppMeasure V hV).real {S | S.card = Fintype.card κ} = 1 := by
  rw [projDppMeasure_def, toMeasure_real_apply_fintype,
    show (∑ S : Finset ι, ({S : Finset ι | S.card = Fintype.card κ}).indicator
        (fun U ↦ (projDppPMF V hV U).toReal) S) =
          ∑ S : Finset ι, (projDppPMF V hV S).toReal from
      Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S.card = Fintype.card κ <;> simp [hS],
    PMF.sum_toReal_eq_one]
end ProjectionDPP

section DiscreteDPPAndMoebius
/-- A measure `μ` on `Finset ι` is a **discrete determinantal point process** with marginal kernel
`K : Matrix ι ι ℝ` if `IsProbabilityMeasure μ` and `μ.real {S | T ⊆ S} = K.principalMinor T` for
all `T : Finset ι`. -/
def IsDiscreteDPP {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (μ : Measure (Finset ι)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ T : Finset ι, μ.real {S | T ⊆ S} = K.principalMinor T

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsDiscreteDPP`. -/
theorem isDiscreteDPP_def {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (μ : Measure (Finset ι)) :
    IsDiscreteDPP K μ =
      (IsProbabilityMeasure μ ∧ ∀ T : Finset ι, μ.real {S | T ⊆ S} = K.principalMinor T) := by rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsDiscreteDPP`. -/
@[grind =]
theorem isDiscreteDPP_iff {ι : Type*} [DecidableEq ι] {K : Matrix ι ι ℝ}
    {μ : Measure (Finset ι)} :
    IsDiscreteDPP K μ ↔
      IsProbabilityMeasure μ ∧ ∀ T : Finset ι, μ.real {S | T ⊆ S} = K.principalMinor T := by
  rfl

/-- Extracts `IsProbabilityMeasure μ` from `IsDiscreteDPP K μ`. -/
theorem IsDiscreteDPP.isProbabilityMeasure {ι : Type*} [DecidableEq ι] {K : Matrix ι ι ℝ}
    {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ) : IsProbabilityMeasure μ := h.1

/-- Evaluates `μ.real {S | T ⊆ S}` for `IsDiscreteDPP K μ`. -/
theorem IsDiscreteDPP.measureReal_superset {ι : Type*} [DecidableEq ι] {K : Matrix ι ι ℝ}
    {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ) (T : Finset ι) :
    μ.real {S | T ⊆ S} = K.principalMinor T := h.2 T

/-- Every projection DPP `projDppMeasure V hV` is a discrete DPP with marginal kernel `V * Vᵀ`. -/
theorem isDiscreteDPP_projDppMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    IsDiscreteDPP (V * Vᵀ) (projDppMeasure V hV) :=
  ⟨inferInstance, projDppMeasure_real_superset V hV⟩

private lemma sum_powerset_compl_alternating {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : Finset ι) :
    (∑ B ∈ Aᶜ.powerset, (-1 : ℝ) ^ B.card * (if A ∪ B ⊆ U then 1 else 0)) =
      if U = A then 1 else 0 := by
  by_cases hAU : A ⊆ U
  · have hset : Aᶜ.powerset.filter (fun B ↦ A ∪ B ⊆ U) = (U \ A).powerset := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hBc, hsub⟩ x hxB ↦ Finset.mem_sdiff.mpr
          ⟨hsub (Finset.mem_union_right A hxB), Finset.mem_compl.mp (hBc hxB)⟩,
        fun hB ↦ ⟨fun x hxB ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hB hxB)).2,
          Finset.union_subset hAU (hB.trans Finset.sdiff_subset)⟩⟩
    have hmul_ite : (∑ B ∈ Aᶜ.powerset, (-1 : ℝ) ^ B.card * (if A ∪ B ⊆ U then 1 else 0)) =
        ∑ B ∈ Aᶜ.powerset, if A ∪ B ⊆ U then (-1 : ℝ) ^ B.card else 0 :=
      Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> ring
    rw [hmul_ite, ← Finset.sum_filter, hset, Finset.sum_powerset_neg_one_pow_card_of_ring]
    have hiff : U \ A = ∅ ↔ U = A := Finset.sdiff_eq_empty_iff_subset.trans
      ⟨fun h ↦ h.antisymm hAU, fun h ↦ h ▸ Finset.Subset.rfl⟩
    by_cases hUA : U = A <;> simp [hUA, hiff]
  · simp only [show U ≠ A from fun h ↦ hAU (h ▸ Finset.Subset.rfl), ↓reduceIte]
    exact Finset.sum_eq_zero fun B _ ↦ by
      simp [show ¬ (A ∪ B ⊆ U) from fun h ↦ hAU (Finset.subset_union_left.trans h)]

private lemma measureReal_coe_finset {ι : Type*} [Countable ι] (μ : Measure (Finset ι))
    [IsFiniteMeasure μ] (F : Finset (Finset ι)) :
    μ.real (↑F : Set (Finset ι)) = ∑ U ∈ F, μ.real {U} := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hdisj : Disjoint ({x} : Set (Finset ι)) ↑s := Set.disjoint_singleton_left.mpr hx
    rw [Finset.coe_insert, Set.insert_eq,
      measureReal_union hdisj s.measurableSet (measure_ne_top μ _) (measure_ne_top μ _),
      Finset.sum_insert hx, ih]

private lemma measureReal_superset_eq_sum_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (Finset ι)) [IsFiniteMeasure μ] (T : Finset ι) :
    μ.real {S | T ⊆ S} = ∑ U : Finset ι, (if T ⊆ U then (1 : ℝ) else 0) * μ.real {U} := by
  let F : Finset (Finset ι) := Finset.univ.filter fun U : Finset ι ↦ T ⊆ U
  rw [show ({S : Finset ι | T ⊆ S} : Set (Finset ι)) = ↑F by ext U; simp [F],
    measureReal_coe_finset μ F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun U _ ↦ by by_cases hTU : T ⊆ U <;> simp [hTU]

/-- **Upward Boolean Möbius inversion for finite measures on `Finset ι`.** -/
theorem measureReal_singleton_eq_sum_powerset_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (Finset ι)) [IsFiniteMeasure μ] (A : Finset ι) :
    μ.real {A} = ∑ B ∈ Aᶜ.powerset, (-1 : ℝ) ^ B.card * μ.real {S | A ∪ B ⊆ S} := by
  simp_rw [measureReal_superset_eq_sum_singleton μ, Finset.mul_sum]
  rw [Finset.sum_comm, show (∑ U : Finset ι, ∑ B ∈ Aᶜ.powerset,
      (-1 : ℝ) ^ B.card * ((if A ∪ B ⊆ U then (1 : ℝ) else 0) * μ.real {U})) =
    ∑ U : Finset ι, (if U = A then (1 : ℝ) else 0) * μ.real {U} from
      Finset.sum_congr rfl fun U _ ↦ by
        rw [← sum_powerset_compl_alternating A U, Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ ↦ by ring]
  simp

/-- **Upward Möbius uniqueness for finite measures on `Finset ι`.** -/
theorem measure_eq_of_forall_measureReal_superset_eq {ι : Type*} [Finite ι]
    {μ₁ μ₂ : Measure (Finset ι)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ T : Finset ι, μ₁.real {S | T ⊆ S} = μ₂.real {S | T ⊆ S}) : μ₁ = μ₂ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Measure.ext_of_singleton fun A ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ {A}) (measure_ne_top μ₂ {A})).mp ?_
  simp_rw [← measureReal_def, measureReal_singleton_eq_sum_powerset_compl]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [h (A ∪ B)]

/-- **Uniqueness of discrete determinantal point processes.** -/
theorem IsDiscreteDPP.eq {ι : Type*} [Finite ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    {μ₁ μ₂ : Measure (Finset ι)} (h₁ : IsDiscreteDPP K μ₁) (h₂ : IsDiscreteDPP K μ₂) :
    μ₁ = μ₂ :=
  let _ := h₁.isProbabilityMeasure; let _ := h₂.isProbabilityMeasure
  measure_eq_of_forall_measureReal_superset_eq fun T ↦ (h₁.2 T).trans (h₂.2 T).symm

/-- Closed-form Möbius inclusion-exclusion formula for `μ.real {A}` under `IsDiscreteDPP K μ`. -/
theorem IsDiscreteDPP.measureReal_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ) (A : Finset ι) :
    μ.real {A} = ∑ B ∈ Aᶜ.powerset, (-1 : ℝ) ^ B.card * K.principalMinor (A ∪ B) := by
  let _ := h.isProbabilityMeasure
  rw [measureReal_singleton_eq_sum_powerset_compl μ A]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [h.measureReal_superset (A ∪ B)]

private lemma principalMinor_pair {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) {t s : ι}
    (hts : t ≠ s) : K.principalMinor {t, s} = K t t * K s s - K t s * K s t := by
  let e : Fin 2 ≃ ({t, s} : Finset ι) :=
    ⟨fun i ↦ if i = 0 then ⟨t, by simp⟩ else ⟨s, by simp⟩,
     fun x ↦ if x.val = t then 0 else 1, fun i ↦ by fin_cases i <;> simp [hts.symm],
     fun ⟨x, hx⟩ ↦ by
       rcases Finset.mem_insert.mp hx with rfl | hxs
       · simp
       · rcases Finset.mem_singleton.mp hxs with rfl; simp [hts.symm]⟩
  rw [_root_.Matrix.principalMinor_def, ← _root_.Matrix.det_submatrix_equiv_self e,
    _root_.Matrix.det_fin_two]; simp [e]

/-- **Expectation of a discrete linear statistic `∑ i ∈ S, f i`** under `IsDiscreteDPP K μ`. -/
theorem IsDiscreteDPP.integral_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ) (f : ι → ℝ) :
    ∫ S : Finset ι, (∑ i ∈ S, f i) ∂μ = ∑ t : ι, f t * K t t := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hsum : (fun S : Finset ι ↦ ∑ i ∈ S, f i) = fun S ↦ ∑ t : ι,
      ({U : Finset ι | ({t} : Finset ι) ⊆ U}.indicator (fun _ ↦ f t) S) := by
    ext S; simp [Set.indicator_apply]
  rw [hsum, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm,
    h.measureReal_superset {t}, _root_.Matrix.principalMinor_singleton]

/-- **Variance of a discrete linear statistic `∑ i ∈ S, f i`** under `IsDiscreteDPP K μ`. -/
theorem IsDiscreteDPP.variance_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ) (f : ι → ℝ) :
    variance (fun S : Finset ι ↦ ∑ i ∈ S, f i) μ =
      ∑ t : ι, f t ^ 2 * K t t - ∑ t : ι, ∑ s : ι, f t * f s * (K t s * K s t) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hLp : MemLp (fun S : Finset ι ↦ ∑ i ∈ S, f i) 2 μ :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr Integrable.of_finite
  rw [variance_eq_sub hLp, h.integral_sum f]
  have hsq : (fun S : Finset ι ↦ (∑ i ∈ S, f i) ^ 2) = fun S ↦ ∑ t : ι, ∑ s : ι,
      ({U : Finset ι | ({t, s} : Finset ι) ⊆ U}.indicator (fun _ ↦ f t * f s) S) := by
    ext S; rw [sq, ← show (∑ t : ι, if t ∈ S then f t else 0) = ∑ i ∈ S, f i by simp,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      by_cases ht : t ∈ S <;> by_cases hs : s ∈ S <;>
        simp [Finset.insert_subset_iff, ht, hs]
  have hint : ∫ S : Finset ι, (∑ i ∈ S, f i) ^ 2 ∂μ =
      ∑ t : ι, ∑ s : ι, f t * f s * K.principalMinor {t, s} := by
    rw [hsq, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun t _ ↦
      (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).trans
        (Finset.sum_congr rfl fun s _ ↦ by
          rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm,
            h.measureReal_superset {t, s}])
  have hrow : ∀ t : ι, ∑ s : ι, f t * f s * K.principalMinor {t, s} =
      f t ^ 2 * K t t + ∑ s : ι, f t * f s * (K t t * K s s - K t s * K s t) := fun t ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase Finset.univ
        (fun s ↦ f t * f s * (K t t * K s s - K t s * K s t)) (Finset.mem_univ t)]
    simp only [Finset.pair_eq_singleton, _root_.Matrix.principalMinor_singleton, sub_self,
      mul_zero, zero_add, sq]
    exact congrArg (f t * f t * K t t + ·) (Finset.sum_congr rfl fun s hs ↦ by
      rw [principalMinor_pair K (Finset.ne_of_mem_erase hs).symm])
  have hprod : ∑ t : ι, ∑ s : ι, f t * f s * (K t t * K s s - K t s * K s t) =
      (∑ t : ι, f t * K t t) ^ 2 - ∑ t : ι, ∑ s : ι, f t * f s * (K t s * K s t) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    exact congrArg (· - _)
      (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)
  change ∫ S : Finset ι, (∑ i ∈ S, f i) ^ 2 ∂μ - (∑ t : ι, f t * K t t) ^ 2 = _
  simp_rw [hint, hrow, Finset.sum_add_distrib, hprod]; ring

/-- **Variance of a discrete linear statistic `∑ i ∈ S, f i`** for a symmetric idempotent kernel
(`K.IsSymm` and `K * K = K`). -/
theorem IsDiscreteDPP.variance_sum_of_isSymm_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {μ : Measure (Finset ι)} (h : IsDiscreteDPP K μ)
    (hSymm : K.IsSymm) (hIdem : K * K = K) (f : ι → ℝ) :
    variance (fun S : Finset ι ↦ ∑ i ∈ S, f i) μ =
      (1 / 2 : ℝ) * ∑ t : ι, ∑ s : ι, (f t - f s) ^ 2 * K t s ^ 2 := by
  rw [h.variance_sum f]
  have hdiag : ∀ t : ι, K t t = ∑ s : ι, K t s ^ 2 := fun t ↦ by
    have hkk := congr_fun (congr_fun hIdem.symm t) t; rw [_root_.Matrix.mul_apply] at hkk
    exact hkk.trans (Finset.sum_congr rfl fun s _ ↦ by rw [hSymm.apply s t, sq])
  have hsum1 : ∑ t : ι, f t ^ 2 * K t t = ∑ t : ι, ∑ s : ι, f t ^ 2 * K t s ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hdiag t, Finset.mul_sum]
  have hsum2 : ∑ t : ι, ∑ s : ι, f t ^ 2 * K t s ^ 2 =
      ∑ t : ι, ∑ s : ι, f s ^ 2 * K t s ^ 2 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hSymm.apply])
  have hcross : ∑ t : ι, ∑ s : ι, f t * f s * (K t s * K s t) =
      ∑ t : ι, ∑ s : ι, f t * f s * K t s ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hSymm.apply s t, sq]
  have hdiff : ∑ t : ι, ∑ s : ι, (f t - f s) ^ 2 * K t s ^ 2 =
      ∑ t : ι, ∑ s : ι, f t ^ 2 * K t s ^ 2 + ∑ t : ι, ∑ s : ι, f s ^ 2 * K t s ^ 2 -
        2 * ∑ t : ι, ∑ s : ι, f t * f s * K t s ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  linarith

/-- Expectation of a discrete linear statistic `∑ i ∈ S, f i` under `projDppMeasure V hV`. -/
theorem integral_sum_projDppMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (f : ι → ℝ) :
    ∫ S : Finset ι, (∑ i ∈ S, f i) ∂(projDppMeasure V hV) =
      ∑ t : ι, f t * (V * Vᵀ) t t :=
  (isDiscreteDPP_projDppMeasure V hV).integral_sum f

/-- **Variance of a discrete linear statistic `∑ i ∈ S, f i`** under `projDppMeasure V hV`. -/
theorem variance_sum_projDppMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) (f : ι → ℝ) :
    variance (fun S : Finset ι ↦ ∑ i ∈ S, f i) (projDppMeasure V hV) =
      (1 / 2 : ℝ) * ∑ t : ι, ∑ s : ι, (f t - f s) ^ 2 * ((V * Vᵀ) t s) ^ 2 :=
  (isDiscreteDPP_projDppMeasure V hV).variance_sum_of_isSymm_of_mul_self
    (by ext i j; simp [_root_.Matrix.mul_apply, mul_comm])
    (by rw [← _root_.Matrix.mul_assoc (V * Vᵀ) V Vᵀ, _root_.Matrix.mul_assoc V Vᵀ V, hV,
      _root_.Matrix.mul_one]) f
end DiscreteDPPAndMoebius

section SpectralMixtureDPP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **determinantal point process** `PMF` on `Finset ι` associated with `K`. -/
def dppPMF (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) : PMF (Finset ι) :=
  (PMF.ofFintype
    (fun J : Finset ι ↦ (TauCeti.Probability.poissonBinomialWeight
      (fun i ↦ ⟨hK₀.isHermitian.eigenvalues i, hK₀.eigenvalues_mem_unitInterval hK₁ i⟩) J : ℝ≥0∞))
    (by exact_mod_cast (TauCeti.Probability.sum_poissonBinomialWeight
      (fun i ↦ ⟨hK₀.isHermitian.eigenvalues i,
        hK₀.eigenvalues_mem_unitInterval hK₁ i⟩)))).bind
    fun J ↦ projDppPMF
      ((hK₀.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))
      (hK₀.isHermitian.eigenvectorUnitary_submatrix_transpose_mul_self J)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.dppPMF`. -/
theorem dppPMF_def (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) :
    dppPMF K hK₀ hK₁ = (PMF.ofFintype
      (fun J : Finset ι ↦ (TauCeti.Probability.poissonBinomialWeight
        (fun i ↦ ⟨hK₀.isHermitian.eigenvalues i,
          hK₀.eigenvalues_mem_unitInterval hK₁ i⟩) J : ℝ≥0∞))
      (by exact_mod_cast (TauCeti.Probability.sum_poissonBinomialWeight
        (fun i ↦ ⟨hK₀.isHermitian.eigenvalues i,
          hK₀.eigenvalues_mem_unitInterval hK₁ i⟩)))).bind
      fun J ↦ projDppPMF
        ((hK₀.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))
        (hK₀.isHermitian.eigenvectorUnitary_submatrix_transpose_mul_self J) := by rfl

/-- Real-valued probability mass of `PaperLib.ProbabilityTheory.dppPMF` at `S`. -/
@[simp, grind =]
theorem toReal_dppPMF_apply (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef)
    (S : Finset ι) :
    (dppPMF K hK₀ hK₁ S).toReal = ∑ J : Finset ι,
      (TauCeti.Probability.poissonBinomialWeight
        (fun i ↦ ⟨hK₀.isHermitian.eigenvalues i, hK₀.eigenvalues_mem_unitInterval hK₁ i⟩) J : ℝ) *
        (projDppPMF ((hK₀.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id
          (Subtype.val : J → ι))
          (hK₀.isHermitian.eigenvectorUnitary_submatrix_transpose_mul_self J) S).toReal := by
  rw [dppPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
  · exact fun J _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ S)

/-- The **determinantal point process** probability measure on `Finset ι` associated with `K`. -/
def dppMeasure (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) :
    Measure (Finset ι) := (dppPMF K hK₀ hK₁).toMeasure

/-- Definitional expansion of `PaperLib.ProbabilityTheory.dppMeasure`. -/
theorem dppMeasure_def (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) :
    dppMeasure K hK₀ hK₁ = (dppPMF K hK₀ hK₁).toMeasure := by rfl

/-- `PaperLib.ProbabilityTheory.dppMeasure` is a probability measure on `Finset ι`. -/
instance instIsProbabilityMeasureDppMeasure (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef)
    (hK₁ : (1 - K).PosSemidef) : IsProbabilityMeasure (dppMeasure K hK₀ hK₁) :=
  PMF.toMeasure.isProbabilityMeasure (dppPMF K hK₀ hK₁)

/-- Integration of a real-valued function against `PaperLib.ProbabilityTheory.dppMeasure`. -/
theorem integral_dppMeasure (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef)
    (f : Finset ι → ℝ) :
    ∫ S, f S ∂(dppMeasure K hK₀ hK₁) = ∑ S : Finset ι, (dppPMF K hK₀ hK₁ S).toReal * f S := by
  rw [dppMeasure_def, PMF.integral_eq_sum]; simp only [smul_eq_mul]

private lemma sum_poissonBinomialWeight_superset (p : ι → unitInterval) (L : Finset ι) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ L ⊆ J),
        (TauCeti.Probability.poissonBinomialWeight p J : ℝ)) = ∏ i ∈ L, (p i : ℝ) := by
  let g : ι → ℝ := fun i ↦ if i ∈ L then 0 else (σ (p i) : ℝ)
  have hprod : (∏ i : ι, ((p i : ℝ) + g i)) = ∏ i ∈ L, (p i : ℝ) := by
    refine (Finset.prod_subset (Finset.subset_univ L) fun i _ hi ↦ ?_).symm.trans
      (Finset.prod_congr rfl fun i hi ↦ by simp [g, hi])
    simp [g, hi, unitInterval.coe_symm_eq]
  rw [← hprod, Fintype.prod_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hLJ : L ⊆ J
  · simp only [hLJ, ↓reduceIte, TauCeti.Probability.poissonBinomialWeight_def]
    push_cast; simp only [unitInterval.coe_toNNReal]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      simp [g, show i ∉ L from fun hiL ↦ Finset.mem_compl.mp hi (hLJ hiL)]
  · simp only [hLJ, ↓reduceIte]
    obtain ⟨i₀, hi₀L, hi₀J⟩ := Finset.not_subset.mp hLJ
    exact (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_compl.mpr hi₀J) (by simp [g, hi₀L]))).symm

private lemma det_mul_diagonal_mul_transpose_fin {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    (W * Matrix.diagonal d * Wᵀ).det =
      ∑ f : Fin m ↪o Fin n, (∏ r : Fin m, d (f r)) * (W.submatrix id f).det ^ 2 := by
  rw [_root_.Matrix.det_mul_eq_sum_orderEmb (W * Matrix.diagonal d) Wᵀ]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hsub1 : (W * Matrix.diagonal d).submatrix id f =
      Matrix.of fun r c : Fin m ↦ d (f c) * (W.submatrix id f) r c := by
    ext r c; rw [submatrix_apply, id_eq, mul_diagonal, of_apply, submatrix_apply, id_eq, mul_comm]
  have hsub2 : Wᵀ.submatrix f id = (W.submatrix id f)ᵀ := by ext r c; rfl
  rw [hsub1, _root_.Matrix.det_mul_row (fun c : Fin m ↦ d (f c)) (W.submatrix id f), hsub2,
    det_transpose, mul_assoc, sq]

private lemma principalMinor_mul_diagonal_mul_transpose (U : Matrix ι ι ℝ) (d : ι → ℝ)
    (T : Finset ι) :
    (U * Matrix.diagonal d * Uᵀ).principalMinor T =
      ((U.submatrix (Subtype.val ∘ (Fintype.equivFin T).symm) (Fintype.equivFin ι).symm) *
        Matrix.diagonal (d ∘ (Fintype.equivFin ι).symm) *
        (U.submatrix (Subtype.val ∘ (Fintype.equivFin T).symm)
          (Fintype.equivFin ι).symm)ᵀ).det := by
  let eT := Fintype.equivFin T; let eι := Fintype.equivFin ι
  rw [principalMinor_def, ← det_submatrix_equiv_self eT.symm]; congr 1; ext r s
  change (∑ i : ι, (∑ j : ι, U (eT.symm r).val j * (if j =
      i then d j else 0)) * U (eT.symm s).val i) =
    ∑ c, (∑ c', U (eT.symm r).val (eι.symm c') * (if c' = c then d (eι.symm c') else 0)) *
      U (eT.symm s).val (eι.symm c)
  refine (Equiv.sum_comp eι.symm _).symm.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  congr 1
  exact (Equiv.sum_comp eι.symm _).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ by simp [eι.symm.injective.eq_iff])

/-- **Inclusion marginal theorem for general finite DPPs.** -/
theorem dppMeasure_real_superset (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef)
    (hK₁ : (1 - K).PosSemidef) (T : Finset ι) :
    (dppMeasure K hK₀ hK₁).real {S | T ⊆ S} = K.principalMinor T := by
  let hH := hK₀.isHermitian; let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let eig : ι → ℝ := hH.eigenvalues
  let p : ι → unitInterval := fun i ↦ ⟨eig i, hK₀.eigenvalues_mem_unitInterval hK₁ i⟩
  have hmeas : (dppMeasure K hK₀ hK₁).real {S | T ⊆ S} =
      ∑ J : Finset ι, (TauCeti.Probability.poissonBinomialWeight p J : ℝ) *
        ((U.submatrix id (Subtype.val : J → ι)) *
          (U.submatrix id (Subtype.val : J → ι))ᵀ).principalMinor T := by
    rw [dppMeasure_def, dppPMF_def, measureReal_def,
      PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
        ← projDppMeasure_def, projDppMeasure_real_superset]
    · exact fun J _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hUJ_eq : ∀ J : Finset ι, (U.submatrix id (Subtype.val : J → ι)) *
      (U.submatrix id (Subtype.val : J → ι))ᵀ =
      U * Matrix.diagonal (fun i : ι ↦ if i ∈ J then (1 : ℝ) else 0) * Uᵀ := fun J ↦ by
    ext a b
    calc ((U.submatrix id (Subtype.val : J → ι)) * (U.submatrix id (Subtype.val : J → ι))ᵀ) a b
        = ∑ i ∈ J, U a i * U b i := by
          simpa [_root_.Matrix.mul_apply] using Finset.sum_coe_sort J (fun i ↦ U a i * U b i)
      _ = ∑ i : ι, if i ∈ J then U a i * U b i else 0 := by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      _ = (U * Matrix.diagonal (fun i : ι ↦ if i ∈ J then (1 : ℝ) else 0) * Uᵀ) a b := by
          simp only [_root_.Matrix.mul_apply, diagonal_apply, transpose_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
          by_cases hi : i ∈ J <;> simp [hi]
  rw [hmeas]
  conv_rhs => rw [hH.eq_eigenvectorUnitary_mul_diagonal_mul_transpose]
  simp_rw [hUJ_eq, principalMinor_mul_diagonal_mul_transpose, det_mul_diagonal_mul_transpose_fin,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  let W := U.submatrix (Subtype.val ∘ (Fintype.equivFin T).symm) (Fintype.equivFin ι).symm
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let L : Finset ι := (Finset.univ.image (f : Fin (Fintype.card T) → Fin (Fintype.card ι))).map
    (Fintype.equivFin ι).symm.toEmbedding
  have hprod_ind : ∀ J : Finset ι,
      (∏ r, ((fun i ↦ if i ∈ J then (1 : ℝ) else 0) ∘ (Fintype.equivFin ι).symm) (f r)) =
        if L ⊆ J then 1 else 0 := fun J ↦ by
    by_cases hLJ : L ⊆ J
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hLJ h]
      exact Finset.prod_eq_one fun r _ ↦ by
        dsimp only [Function.comp_apply]; split_ifs with h
        · rfl
        · exact absurd (hLJ (Finset.mem_map.mpr
            ⟨f r, Finset.mem_image_of_mem _ (Finset.mem_univ r), rfl⟩)) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hLJ]
      obtain ⟨x, hxL, hxJ⟩ := Finset.not_subset.mp hLJ
      rcases Finset.mem_map.mp hxL with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₀, _, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by
        dsimp only [Function.comp_apply]; split_ifs with h
        · exact absurd h hxJ
        · rfl)
  have hprod_eig : (∏ r, (eig ∘ (Fintype.equivFin ι).symm) (f r)) = ∏ i ∈ L, (p i : ℝ) := by
    simp only [L, Finset.prod_map, Finset.prod_image (fun _ _ _ _ h ↦ f.injective h)]; rfl
  have hsum_eq :
      (∑ J : Finset ι, (TauCeti.Probability.poissonBinomialWeight p J : ℝ) *
          ((∏ r, ((fun i ↦ if i ∈ J then (1 : ℝ) else 0) ∘ (Fintype.equivFin ι).symm) (f r)) *
            (W.submatrix id f).det ^ 2)) =
        (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ L ⊆ J),
          (TauCeti.Probability.poissonBinomialWeight p J : ℝ)) * (W.submatrix id f).det ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [hprod_ind J]; split_ifs <;> ring
  rw [hsum_eq, sum_poissonBinomialWeight_superset p L, hprod_eig]

/-- `dppMeasure K hK₀ hK₁` is the unique discrete DPP with marginal kernel `K`. -/
theorem isDiscreteDPP_dppMeasure (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef)
    (hK₁ : (1 - K).PosSemidef) : IsDiscreteDPP K (dppMeasure K hK₀ hK₁) :=
  ⟨inferInstance, dppMeasure_real_superset K hK₀ hK₁⟩

/-- Congruence of `PaperLib.ProbabilityTheory.dppMeasure` across equal kernel matrices. -/
theorem dppMeasure_congr {K₁ K₂ : Matrix ι ι ℝ} (hEq : K₁ = K₂)
    (hK₁₀ : K₁.PosSemidef) (hK₁₁ : (1 - K₁).PosSemidef)
    (hK₂₀ : K₂.PosSemidef) (hK₂₁ : (1 - K₂).PosSemidef) :
    dppMeasure K₁ hK₁₀ hK₁₁ = dppMeasure K₂ hK₂₀ hK₂₁ :=
  (isDiscreteDPP_dppMeasure K₁ hK₁₀ hK₁₁).eq (hEq ▸ isDiscreteDPP_dppMeasure K₂ hK₂₀ hK₂₁)

/-- Congruence of `PaperLib.ProbabilityTheory.dppPMF` across equal kernel matrices. -/
theorem dppPMF_congr {K₁ K₂ : Matrix ι ι ℝ} (hEq : K₁ = K₂)
    (hK₁₀ : K₁.PosSemidef) (hK₁₁ : (1 - K₁).PosSemidef)
    (hK₂₀ : K₂.PosSemidef) (hK₂₁ : (1 - K₂).PosSemidef) :
    dppPMF K₁ hK₁₀ hK₁₁ = dppPMF K₂ hK₂₀ hK₂₁ :=
  pmf_eq_of_toMeasure_eq (dppMeasure_congr hEq hK₁₀ hK₁₁ hK₂₀ hK₂₁)

/-- **Projection agreement (`Measure` form).** -/
theorem dppMeasure_mul_transpose_eq_projDppMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    dppMeasure (V * Vᵀ) (posSemidef_mul_transpose_of_transpose_mul_self hV)
      (posSemidef_one_sub_mul_transpose hV) = projDppMeasure V hV :=
  (isDiscreteDPP_dppMeasure _ _ _).eq (isDiscreteDPP_projDppMeasure V hV)

/-- **Projection agreement (`PMF` form).** -/
theorem dppPMF_mul_transpose_eq_projDppPMF {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) :
    dppPMF (V * Vᵀ) (posSemidef_mul_transpose_of_transpose_mul_self hV)
      (posSemidef_one_sub_mul_transpose hV) = projDppPMF V hV :=
  pmf_eq_of_toMeasure_eq (dppMeasure_mul_transpose_eq_projDppMeasure V hV)

private lemma map_card_dppMeasure_eq_full_poissonBinomial (K : Matrix ι ι ℝ)
    (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) :
    (dppMeasure K hK₀ hK₁).map Finset.card =
      TauCeti.Probability.poissonBinomialMeasure
        (fun i : ι ↦ ⟨hK₀.isHermitian.eigenvalues i, hK₀.eigenvalues_mem_unitInterval hK₁ i⟩) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    TauCeti.Probability.poissonBinomialMeasure_singleton, dppMeasure_def, dppPMF_def,
    PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_fintype]
  have hcard_meas : ∀ J : Finset ι, (projDppPMF
      ((hK₀.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))
      (hK₀.isHermitian.eigenvectorUnitary_submatrix_transpose_mul_self J)).toMeasure
        (Finset.card ⁻¹' {k}) = if J.card = k then 1 else 0 := fun J ↦ by
    let pJ := projDppPMF
      ((hK₀.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id (Subtype.val : J → ι))
      (hK₀.isHermitian.eigenvectorUnitary_submatrix_transpose_mul_self J)
    by_cases hJk : J.card = k <;> simp only [hJk, ↓reduceIte]
    · rw [show Finset.card ⁻¹' ({k} : Set ℕ) = {S : Finset ι | S.card = Fintype.card J} by
          ext S; simp [Fintype.card_coe, hJk],
        PMF.toMeasure_apply_eq_one_iff pJ MeasurableSet.of_discrete]
      exact fun S hS ↦ ((mem_support_projDppPMF_iff _ _ S).mp hS).1
    · rw [PMF.toMeasure_apply_eq_zero_iff pJ MeasurableSet.of_discrete, Set.disjoint_left]
      intro S hS hmem
      have hScard := ((mem_support_projDppPMF_iff _ _ S).mp hS).1
      rw [Fintype.card_coe] at hScard; exact hJk (hScard.symm.trans hmem)
  simp_rw [PMF.ofFintype_apply, hcard_meas]
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  exact Finset.sum_congr rfl fun J _ ↦ by by_cases hJk : J.card = k <;> simp [hJk]

/-- **HKPV Poisson-binomial cardinality theorem (`HasLaw` form).** -/
theorem hasLaw_card_dppMeasure (K : Matrix ι ι ℝ) (hK₀ : K.PosSemidef)
    (hK₁ : (1 - K).PosSemidef) :
    HasLaw (Finset.card : Finset ι → ℕ)
      (TauCeti.Probability.poissonBinomialMeasure
        (fun i : {i : ι // hK₀.isHermitian.eigenvalues i ≠ 0} ↦
          ⟨hK₀.isHermitian.eigenvalues i.val, hK₀.eigenvalues_mem_unitInterval hK₁ i.val⟩))
      (dppMeasure K hK₀ hK₁) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [map_card_dppMeasure_eq_full_poissonBinomial K hK₀ hK₁]
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  simp_rw [TauCeti.Probability.pgf_poissonBinomialMeasure]
  let f : ι → ℝ := fun i ↦ 1 - hK₀.isHermitian.eigenvalues i + hK₀.isHermitian.eigenvalues i * z
  change (∏ i : ι, f i) = ∏ i : {i : ι // hK₀.isHermitian.eigenvalues i ≠ 0}, f i.val
  rw [← Finset.prod_subtype (Finset.univ.filter fun i : ι ↦ hK₀.isHermitian.eigenvalues i ≠ 0)
    (by simp) f]
  exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simp [f, (by simpa using hi : hK₀.isHermitian.eigenvalues i = 0)]).symm

/-- **HKPV independent Bernoulli sum representation of `|S|`.** -/
theorem exists_indep_bernoulli_hasLaw_card_dppMeasure (K : Matrix ι ι ℝ)
    (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) :
    ∃ p : Fin K.rank → unitInterval,
      (∀ j : Fin K.rank, 0 < (p j : ℝ)) ∧
      iIndepFun (fun (j : Fin K.rank) (ω : Fin K.rank → ℕ) ↦ ω j)
        (Measure.pi fun j ↦ _root_.ProbabilityTheory.bernoulliMeasure 1 0 (p j)) ∧
      (∀ j : Fin K.rank, HasLaw (fun ω : Fin K.rank → ℕ ↦ ω j)
        (_root_.ProbabilityTheory.bernoulliMeasure 1 0 (p j))
        (Measure.pi fun j ↦ _root_.ProbabilityTheory.bernoulliMeasure 1 0 (p j))) ∧
      Measure.map Finset.card (dppMeasure K hK₀ hK₁) =
        Measure.map (fun ω : Fin K.rank → ℕ ↦ ∑ j : Fin K.rank, ω j)
          (Measure.pi fun j ↦ _root_.ProbabilityTheory.bernoulliMeasure 1 0 (p j)) := by
  let e : Fin K.rank ≃ {i : ι // hK₀.isHermitian.eigenvalues i ≠ 0} :=
    Fintype.equivOfCardEq ((Fintype.card_fin K.rank).trans
      hK₀.isHermitian.rank_eq_card_non_zero_eigs)
  let pPos : {i : ι // hK₀.isHermitian.eigenvalues i ≠ 0} → unitInterval :=
    fun i ↦ ⟨hK₀.isHermitian.eigenvalues i.val, hK₀.eigenvalues_mem_unitInterval hK₁ i.val⟩
  let p : Fin K.rank → unitInterval := fun j ↦ pPos (e j)
  refine ⟨p, fun j ↦ lt_of_le_of_ne (hK₀.eigenvalues_nonneg (e j).val) (Ne.symm (e j).property),
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id,
    fun j ↦ (measurePreserving_eval
      (fun k : Fin K.rank ↦ _root_.ProbabilityTheory.bernoulliMeasure 1 0 (p k)) j).hasLaw, ?_⟩
  rw [(hasLaw_card_dppMeasure K hK₀ hK₁).map_eq,
    TauCeti.Probability.map_sum_pi_bernoulliMeasure p]
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  simp_rw [TauCeti.Probability.pgf_poissonBinomialMeasure]
  exact (Equiv.prod_comp e fun i ↦ 1 - (pPos i : ℝ) + (pPos i : ℝ) * z).symm
end SpectralMixtureDPP

section SchurConditioning
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every subset `T` in the support of `dppPMF (K.schurKernel S)` is disjoint from `S`. -/
theorem disjoint_of_mem_support_dppPMF_schurKernel {K : Matrix ι ι ℝ}
    (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) {S : Finset ι}
    (hS : 0 < K.principalMinor S) {T : Finset ι}
    (hT : T ∈ (dppPMF (K.schurKernel S)
      (posSemidef_schurKernel hK₀ hS) (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)).support) :
    Disjoint S T := by
  rw [Finset.disjoint_left]; intro i hiS hiT
  let pS := dppPMF (K.schurKernel S)
    (posSemidef_schurKernel hK₀ hS) (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)
  have hzero_real : (dppMeasure (K.schurKernel S)
      (posSemidef_schurKernel hK₀ hS) (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)).real
      {U | ({i} : Finset ι) ⊆ U} = 0 := by
    rw [dppMeasure_real_superset, _root_.Matrix.principalMinor_singleton,
      PaperLib.Matrix.schurKernel_apply_eq_zero_left hS.ne' hiS i]
  have hzero : pS.toMeasure {U | ({i} : Finset ι) ⊆ U} = 0 :=
    (measureReal_eq_zero_iff (μ := pS.toMeasure)).mp hzero_real
  have hdisj := (PMF.toMeasure_apply_eq_zero_iff pS MeasurableSet.of_discrete).mp hzero
  exact Set.disjoint_left.mp hdisj hT (Finset.singleton_subset_iff.mpr hiT)

/-- **Schur-complement conditional DPP theorem.** Pushing `dppMeasure (K.schurKernel S)` forward
along `(S ∪ ·)` yields the conditional law of `dppMeasure K` given `{U | S ⊆ U}`. -/
theorem map_union_dppMeasure_schurKernel_eq_cond {K : Matrix ι ι ℝ}
    (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef) {S : Finset ι}
    (hS : 0 < K.principalMinor S) (A : Set (Finset ι)) :
    ((dppMeasure (K.schurKernel S) (posSemidef_schurKernel hK₀ hS)
      (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)).map (S ∪ ·)).real A =
      (dppMeasure K hK₀ hK₁).real (A ∩ {U | S ⊆ U}) /
        (dppMeasure K hK₀ hK₁).real {U | S ⊆ U} := by
  let c : ℝ≥0 := ((K.principalMinor S)⁻¹).toNNReal
  have hc : (c : ℝ) = (K.principalMinor S)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hS.le)
  let ν₁ : Measure (Finset ι) := (dppMeasure (K.schurKernel S) (posSemidef_schurKernel hK₀ hS)
    (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)).map (S ∪ ·)
  let ν₂ : Measure (Finset ι) := c • (dppMeasure K hK₀ hK₁).restrict {U | S ⊆ U}
  have hν_eq : ν₁ = ν₂ := by
    apply measure_eq_of_forall_measureReal_superset_eq; intro W
    let R : Finset ι := W \ S
    have hpre : ((S ∪ ·) ⁻¹' {U : Finset ι | W ⊆ U}) = {T : Finset ι | R ⊆ T} := by
      ext T; simp only [Set.mem_preimage, Set.mem_ofPred_eq, R]
      exact ⟨fun h x hx ↦ (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1)).resolve_left
          (Finset.mem_sdiff.mp hx).2,
        fun h x hx ↦ if hxS : x ∈ S then Finset.mem_union_left _ hxS
          else Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))⟩
    have hν₁ : ν₁.real {U | W ⊆ U} = (K.schurKernel S).principalMinor R := by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
        ← Measure.real, dppMeasure_real_superset]
    have hinter : ({U : Finset ι | W ⊆ U} ∩ {U | S ⊆ U}) = {U | S ∪ R ⊆ U} := by
      ext U; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R,
        Finset.union_sdiff_self_eq_union, Finset.union_subset_iff, and_comm]
    have hν₂ : ν₂.real {U | W ⊆ U} = (K.schurKernel S).principalMinor R := by
      rw [measureReal_nnreal_smul_apply, hc, measureReal_restrict_apply MeasurableSet.of_discrete,
        hinter, dppMeasure_real_superset, PaperLib.Matrix.principalMinor_union_eq_mul_schurKernel
        hS.ne' Finset.disjoint_sdiff, inv_mul_cancel_left₀ hS.ne']
    exact hν₁.trans hν₂.symm
  rw [congrArg (fun m : Measure (Finset ι) ↦ m.real A) hν_eq, measureReal_nnreal_smul_apply, hc,
    measureReal_restrict_apply MeasurableSet.of_discrete, dppMeasure_real_superset, div_eq_inv_mul]
end SchurConditioning
end PaperLib.ProbabilityTheory

namespace PaperLib.Matrix
open PaperLib _root_.Matrix
section ProjectionSchurFactorization
variable {ι κ π : Type*}

/-- If `V : Matrix ι κ ℝ` has full row rank `S.card` on `S`, then `(V * Vᵀ)_{S, S}` is `PosDef`. -/
theorem posDef_submatrix_mul_transpose_of_rank_eq_card [Fintype κ]
    (V : Matrix ι κ ℝ) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card) :
    ((V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val).PosDef := by
  classical
  let Vs : Matrix S κ ℝ := V.submatrix (Subtype.val : S → ι) id
  have hsub : (V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val = Vs * Vsᴴ := by
    ext r s; simp [Vs, Matrix.mul_apply]
  rw [hsub]
  have hunit : IsUnit (Vs * Vsᴴ) := by
    rw [isUnit_self_mul_conjTranspose_iff_rank_eq_card, Fintype.card_coe]; exact hrank
  exact (posSemidef_self_mul_conjTranspose Vs).posDef_iff_isUnit.mpr hunit

/-- Full row rank `S.card` on `S` implies `0 < (V * Vᵀ).principalMinor S`. -/
theorem principalMinor_mul_transpose_pos_of_rank_eq_card [DecidableEq ι] [Fintype κ]
    (V : Matrix ι κ ℝ) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card) :
    0 < (V * Vᵀ).principalMinor S := by
  rw [principalMinor_def]
  exact (posDef_submatrix_mul_transpose_of_rank_eq_card V hrank).det_pos

/-- Composing `V` (`Vᵀ * V = 1`) with `B` (`Bᵀ * B = 1`) preserves column orthonormality. -/
theorem transpose_mul_self_of_orthonormal_nullspace [Fintype ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq π] {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1) {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1) :
    (V * B)ᵀ * (V * B) = 1 := by
  calc (V * B)ᵀ * (V * B) = Bᵀ * (Vᵀ * V) * B := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hV, Matrix.mul_one, hB]

/-- **Orthogonal nullspace projector identity.** -/
theorem mul_transpose_eq_one_sub_proj_of_orthonormal_nullspace [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype π] [DecidableEq π] (V : Matrix ι κ ℝ) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card)
    {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1)
    (hker : V.submatrix (Subtype.val : S → ι) id * B = 0)
    (hdim : S.card + Fintype.card π = Fintype.card κ) :
    B * Bᵀ = 1 - (V.submatrix (Subtype.val : S → ι) id)ᵀ *
      ((V.submatrix (Subtype.val : S → ι) id) * (V.submatrix (Subtype.val : S → ι) id)ᵀ)⁻¹ *
      (V.submatrix (Subtype.val : S → ι) id) := by
  let Vs : Matrix S κ ℝ := V.submatrix (Subtype.val : S → ι) id
  let G : Matrix S S ℝ := Vs * Vsᵀ; let Q : Matrix κ κ ℝ := Vsᵀ * G⁻¹ * Vs
  let H : Matrix κ κ ℝ := 1 - Q - B * Bᵀ
  have hGsub : G = (V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val := by
    ext r s; simp [G, Vs, Matrix.mul_apply]
  have hGpos : G.PosDef := hGsub ▸ posDef_submatrix_mul_transpose_of_rank_eq_card V hrank
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hGpos.isUnit
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := isHermitian_iff_isSymm.mp hGpos.inv.isHermitian
  have hkerT : Bᵀ * Vsᵀ = 0 := by rw [← transpose_mul, hker, transpose_zero]
  have hQQ : Q * Q = Q := by
    rw [show Q * Q = Vsᵀ * (G⁻¹ * G) * G⁻¹ * Vs by simp [Q, G, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
  have hBB : (B * Bᵀ) * (B * Bᵀ) = B * Bᵀ := by
    rw [show (B * Bᵀ) * (B * Bᵀ) = B * (Bᵀ * B) * Bᵀ by simp [Matrix.mul_assoc], hB,
      Matrix.mul_one]
  have hQB : Q * (B * Bᵀ) = 0 := by
    rw [show Q * (B * Bᵀ) = Vsᵀ * G⁻¹ * (Vs * B) * Bᵀ by simp [Q, Matrix.mul_assoc], hker,
      Matrix.mul_zero, Matrix.zero_mul]
  have hBQ : (B * Bᵀ) * Q = 0 := by
    rw [show (B * Bᵀ) * Q = B * (Bᵀ * Vsᵀ) * G⁻¹ * Vs by simp [Q, Matrix.mul_assoc], hkerT,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hHsymm : Hᴴ = H := by
    rw [conjTranspose_eq_transpose_of_trivial]; simp [H, Q, hGinv_symm, Matrix.mul_assoc]
  have hHidem : Hᴴ * H = H := by
    rw [hHsymm]
    calc (1 - Q - B * Bᵀ) * (1 - Q - B * Bᵀ) = 1 - Q - B * Bᵀ - Q + Q * Q + Q * (B * Bᵀ) -
          B * Bᵀ + (B * Bᵀ) * Q + (B * Bᵀ) * (B * Bᵀ) := by noncomm_ring
      _ = 1 - Q - B * Bᵀ := by rw [hQQ, hBB, hQB, hBQ]; abel
  have htrQ : Q.trace = S.card := by
    dsimp only [Q]; rw [Matrix.mul_assoc, Matrix.trace_mul_comm Vsᵀ (G⁻¹ * Vs),
      Matrix.mul_assoc G⁻¹ Vs Vsᵀ, Matrix.nonsing_inv_mul G hGdet,
      Matrix.trace_one, Fintype.card_coe]
  have htrH : H.trace = 0 := by
    simp only [H, trace_sub, trace_one, htrQ, Matrix.trace_mul_comm B Bᵀ, hB]
    linarith [show (S.card : ℝ) + Fintype.card π = Fintype.card κ by exact_mod_cast hdim]
  exact (sub_eq_zero.mp ((hHidem ▸ posSemidef_conjTranspose_mul_self H).trace_eq_zero_iff.mp
    htrH)).symm

/-- **Projection Schur-complement factorization.** -/
theorem schurKernel_mul_transpose_eq_of_orthonormal_nullspace [DecidableEq ι] [Fintype κ]
    [Fintype π] [DecidableEq π] (V : Matrix ι κ ℝ) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card)
    {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1)
    (hker : V.submatrix (Subtype.val : S → ι) id * B = 0)
    (hdim : S.card + Fintype.card π = Fintype.card κ) :
    (V * Vᵀ).schurKernel S = (V * B) * (V * B)ᵀ := by
  classical
  let Vs : Matrix S κ ℝ := V.submatrix (Subtype.val : S → ι) id
  have hBB := mul_transpose_eq_one_sub_proj_of_orthonormal_nullspace V hrank hB hker hdim
  have h1 : V * Vsᵀ = (V * Vᵀ).submatrix id (Subtype.val : S → ι) := by
    ext i s; simp [Vs, Matrix.mul_apply]
  have h2 : Vs * Vᵀ = (V * Vᵀ).submatrix (Subtype.val : S → ι) id := by
    ext s j; simp [Vs, Matrix.mul_apply]
  have h3 : Vs * Vsᵀ = (V * Vᵀ).submatrix (Subtype.val : S → ι) Subtype.val := by
    ext r s; simp [Vs, Matrix.mul_apply]
  rw [schurKernel_def, ← h1, ← h2, ← h3,
    show V * Vᵀ - V * Vsᵀ * (Vs * Vsᵀ)⁻¹ * (Vs * Vᵀ) =
        V * (1 - Vsᵀ * (Vs * Vsᵀ)⁻¹ * Vs) * Vᵀ by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc],
    ← hBB]; simp [Matrix.mul_assoc]

/-- **Existence of an orthonormal nullspace basis matrix.** -/
theorem exists_orthonormal_nullspace_matrix [Fintype κ] (V : Matrix ι κ ℝ) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card) :
    ∃ B : Matrix κ (Fin (Fintype.card κ - S.card)) ℝ,
      Bᵀ * B = 1 ∧ V.submatrix (Subtype.val : S → ι) id * B = 0 ∧
      S.card + (Fintype.card κ - S.card) = Fintype.card κ := by
  classical
  let Vs : Matrix S κ ℝ := V.submatrix (Subtype.val : S → ι) id
  have hle : S.card ≤ Fintype.card κ := hrank ▸ Vs.rank_le_card_width
  let L : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ S := Matrix.toEuclideanLin Vs
  let W : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.ker L
  have hrange : Module.finrank ℝ (LinearMap.range L) = S.card := by
    have heq : LinearMap.range L =
        (LinearMap.range Vs.mulVecLin).map (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap := by
      ext y; simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin, LinearEquiv.trans_apply,
        LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨Vs *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩, rfl⟩,
        fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ hy ▸ ⟨WithLp.toLp 2 w, rfl⟩⟩
    rw [heq, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]; exact hrank
  have hfinrankW : Module.finrank ℝ W = Fintype.card κ - S.card := by
    have hrn : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ W = Fintype.card κ :=
      (LinearMap.finrank_range_add_finrank_ker L).trans (finrank_euclideanSpace (𝕜 := ℝ) (ι := κ))
    rw [hrange] at hrn; omega
  let b : OrthonormalBasis (Fin (Fintype.card κ - S.card)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hfinrankW)
  let B : Matrix κ (Fin (Fintype.card κ - S.card)) ℝ :=
    Matrix.of fun k j ↦ (b j : EuclideanSpace ℝ κ).ofLp k
  refine ⟨B, ?_, funext fun s ↦ funext fun j ↦
      congrArg (fun y : EuclideanSpace ℝ S ↦ y.ofLp s) ((b j).property : L (b j).val = 0),
    Nat.add_sub_of_le hle⟩
  ext j₁ j₂
  have hinner : ⟪(b j₁ : EuclideanSpace ℝ κ), (b j₂ : EuclideanSpace ℝ κ)⟫_ℝ =
      if j₁ = j₂ then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [B, transpose_apply, of_apply, star_trivial]; ring
end ProjectionSchurFactorization
end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory
open PaperLib PaperLib.Matrix _root_.Matrix _root_.ProbabilityTheory

section ProjectionSchurDPP
variable {ι κ π : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype π] [DecidableEq π]

/-- **Projection Schur-complement DPP reduction (`Measure` form).** -/
theorem dppMeasure_schurKernel_mul_transpose_eq_projDppMeasure
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card)
    {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1) (hker : V.submatrix (Subtype.val : S → ι) id * B = 0)
    (hdim : S.card + Fintype.card π = Fintype.card κ) :
    dppMeasure ((V * Vᵀ).schurKernel S)
      (posSemidef_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank))
      (posSemidef_one_sub_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (posSemidef_one_sub_mul_transpose hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank)) =
      projDppMeasure (V * B) (transpose_mul_self_of_orthonormal_nullspace hV hB) :=
  (isDiscreteDPP_dppMeasure _ _ _).eq
    ((schurKernel_mul_transpose_eq_of_orthonormal_nullspace V hrank hB hker hdim) ▸
      isDiscreteDPP_projDppMeasure (V * B) (transpose_mul_self_of_orthonormal_nullspace hV hB))

/-- **Projection Schur-complement DPP reduction (`PMF` form).** -/
theorem dppPMF_schurKernel_mul_transpose_eq_projDppPMF
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card)
    {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1) (hker : V.submatrix (Subtype.val : S → ι) id * B = 0)
    (hdim : S.card + Fintype.card π = Fintype.card κ) :
    dppPMF ((V * Vᵀ).schurKernel S)
      (posSemidef_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank))
      (posSemidef_one_sub_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (posSemidef_one_sub_mul_transpose hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank)) =
      projDppPMF (V * B) (transpose_mul_self_of_orthonormal_nullspace hV hB) :=
  pmf_eq_of_toMeasure_eq
    (dppMeasure_schurKernel_mul_transpose_eq_projDppMeasure V hV hrank hB hker hdim)

/-- **Nonsingular augmentation on the support of a conditioned projection DPP.** -/
theorem mem_support_dppPMF_schurKernel_mul_transpose
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) {S : Finset ι}
    (hrank : (V.submatrix (Subtype.val : S → ι) id).rank = S.card)
    {B : Matrix κ π ℝ} (hB : Bᵀ * B = 1) (hker : V.submatrix (Subtype.val : S → ι) id * B = 0)
    (hdim : S.card + Fintype.card π = Fintype.card κ) {T : Finset ι}
    (hT : T ∈ (dppPMF ((V * Vᵀ).schurKernel S)
      (posSemidef_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank))
      (posSemidef_one_sub_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
        (posSemidef_one_sub_mul_transpose hV)
        (principalMinor_mul_transpose_pos_of_rank_eq_card V hrank))).support) :
    Disjoint S T ∧ (S ∪ T).card = Fintype.card κ ∧
      (∃ eT : π ≃ T, IsUnit ((V * B).submatrix (Subtype.val ∘ eT) id)) ∧
      (∀ eU : κ ≃ ↥(S ∪ T), IsUnit (V.submatrix (Subtype.val ∘ eU) id)) := by
  have hSpos := principalMinor_mul_transpose_pos_of_rank_eq_card V hrank
  have hdisj : Disjoint S T := disjoint_of_mem_support_dppPMF_schurKernel
    (posSemidef_mul_transpose_of_transpose_mul_self hV) (posSemidef_one_sub_mul_transpose hV)
    hSpos hT
  have hTproj : T ∈ (projDppPMF (V * B)
      (transpose_mul_self_of_orthonormal_nullspace hV hB)).support := by
    rwa [← dppPMF_schurKernel_mul_transpose_eq_projDppPMF V hV hrank hB hker hdim]
  obtain ⟨hTcard, hTminor⟩ := (mem_support_projDppPMF_iff _ _ T).mp hTproj
  refine ⟨hdisj, by rw [Finset.card_union_of_disjoint hdisj, hTcard, hdim],
    (mem_support_projDppPMF_iff_exists_equiv_isUnit _ _ T).mp hTproj, fun eU ↦ ?_⟩
  have hunion_pos : 0 < (V * Vᵀ).principalMinor (S ∪ T) := by
    rw [PaperLib.Matrix.principalMinor_union_eq_mul_schurKernel hSpos.ne' hdisj,
      schurKernel_mul_transpose_eq_of_orthonormal_nullspace V hrank hB hker hdim]
    exact mul_pos hSpos hTminor
  rw [principalMinor_mul_transpose_eq_sq_det V (S ∪ T) eU] at hunion_pos
  exact (_root_.Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit fun h0 ↦ by simp [h0] at hunion_pos)
end ProjectionSchurDPP

section BenchmarkWitnesses
private lemma det_pair_submatrix_fin3 (V : Matrix (Fin 3) (Fin 2) ℝ) {a b : Fin 3} (hab : a ≠ b) :
    (V * Vᵀ).principalMinor {a, b} = (V a 0 * V b 1 - V a 1 * V b 0) ^ 2 := by
  rw [principalMinor_pair (V * Vᵀ) hab]
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, Fin.sum_univ_two]; ring

/-- Concrete `3 × 2` projection DPP witness verifying subset probabilities (`1 / 2`, `1 / 2`, `0`),
singleton leverage scores, and Schur conditioning on `{0}` concentrated on `{2}`. -/
private theorem projDppMeasure_fin_three_witness :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℝ) (hV : Vᵀ * V = 1),
      (projDppPMF V hV {0, 2}).toReal = 1 / 2 ∧ (projDppPMF V hV {1, 2}).toReal = 1 / 2 ∧
      (projDppPMF V hV {0, 1}).toReal = 0 ∧
      (projDppMeasure V hV).real {S | (0 : Fin 3) ∈ S} = 1 / 2 ∧
      (projDppMeasure V hV).real {S | (2 : Fin 3) ∈ S} = 1 ∧
      ∃ hS : 0 < (V * Vᵀ).principalMinor ({0} : Finset (Fin 3)),
        ((dppMeasure ((V * Vᵀ).schurKernel {0})
          (posSemidef_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV) hS)
          (posSemidef_one_sub_schurKernel (posSemidef_mul_transpose_of_transpose_mul_self hV)
            (posSemidef_one_sub_mul_transpose hV) hS)).map ({0} ∪ ·)).real
          {({0, 2} : Finset (Fin 3))} = 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => s | 1, 0 => s | 2, 1 => 1 | _, _ => 0
  have hs_sq : s * s = 1 / 2 := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Function.swap, _root_.Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  have h02 : (projDppPMF V hV {0, 2}).toReal = 1 / 2 := by
    rw [toReal_projDppPMF_of_card_eq V hV (by decide), det_pair_submatrix_fin3 V (by decide)]
    simp [V, sq, hs_sq]
  have hmem0 : (projDppMeasure V hV).real {S | (0 : Fin 3) ∈ S} = 1 / 2 := by
    rw [projDppMeasure_real_mem]; simp [V, Fin.sum_univ_two, sq, hs_sq]
  refine ⟨V, hV, h02,
    by rw [toReal_projDppPMF_of_card_eq V hV (by decide), det_pair_submatrix_fin3 V (by decide)]
       simp [V, sq, hs_sq],
    by rw [toReal_projDppPMF_of_card_eq V hV (by decide), det_pair_submatrix_fin3 V (by decide)]
       simp [V],
    hmem0, by rw [projDppMeasure_real_mem]; simp [V, Fin.sum_univ_two], ?_⟩
  · have hS : 0 < (V * Vᵀ).principalMinor ({0} : Finset (Fin 3)) := by
      rw [_root_.Matrix.principalMinor_singleton,
        show (V * Vᵀ) 0 0 = 1 / 2 by
          simp [V, Function.swap, _root_.Matrix.mul_apply, Fin.sum_univ_two]; linarith]
      norm_num
    refine ⟨hS, ?_⟩
    rw [map_union_dppMeasure_schurKernel_eq_cond (posSemidef_mul_transpose_of_transpose_mul_self hV)
      (posSemidef_one_sub_mul_transpose hV) hS, dppMeasure_mul_transpose_eq_projDppMeasure V hV,
      show ({({0, 2} : Finset (Fin 3))} ∩ {U | ({0} : Finset (Fin 3)) ⊆ U}) =
        {({0, 2} : Finset (Fin 3))} by ext U; simp,
      show (projDppMeasure V hV).real {({0, 2} : Finset (Fin 3))} = 1 / 2 by
        rw [projDppMeasure_def, measureReal_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), h02],
      show (projDppMeasure V hV).real {U | ({0} : Finset (Fin 3)) ⊆ U} = 1 / 2 by
        simpa using hmem0]; norm_num

/-- Concrete `2 × 2` strictly fractional contraction DPP witness `K = [[1/2, 1/4], [1/4, 1/2]]`. -/
private theorem dppMeasure_fin_two_contraction_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (hK₀ : K.PosSemidef) (hK₁ : (1 - K).PosSemidef),
      K * K ≠ K ∧ (dppMeasure K hK₀ hK₁).real {(∅ : Finset (Fin 2))} = 3 / 16 ∧
      (dppMeasure K hK₀ hK₁).real {({0} : Finset (Fin 2))} = 5 / 16 ∧
      (dppMeasure K hK₀ hK₁).real {({0, 1} : Finset (Fin 2))} = 3 / 16 ∧
      (dppMeasure K hK₀ hK₁).real {({0, 1} : Finset (Fin 2))} <
        (dppMeasure K hK₀ hK₁).real {S | (0 : Fin 2) ∈ S} *
          (dppMeasure K hK₀ hK₁).real {S | (1 : Fin 2) ∈ S} ∧
      ∃ hS : 0 < K.principalMinor ({0} : Finset (Fin 2)),
        ((dppMeasure (K.schurKernel {0}) (posSemidef_schurKernel hK₀ hS)
          (posSemidef_one_sub_schurKernel hK₀ hK₁ hS)).map ({0} ∪ ·)).real
          {({0, 1} : Finset (Fin 2))} = 3 / 8 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  have hK₀ : K.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [K]) fun x ↦ by
      rw [show star x ⬝ᵥ (K *ᵥ x) = ((x 0 + x 1) ^ 2 * 3 + (x 0 - x 1) ^ 2) / 8 by
        simp [K, dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity
  have hK₁ : (1 - K).PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [K]) fun x ↦ by
      rw [show star x ⬝ᵥ ((1 - K) *ᵥ x) = ((x 0 - x 1) ^ 2 * 3 + (x 0 + x 1) ^ 2) / 8 by
        simp [K, dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity
  have hdetK : K.det = 3 / 16 := by rw [_root_.Matrix.det_fin_two]; norm_num [K]
  have hdpp := isDiscreteDPP_dppMeasure K hK₀ hK₁
  have h_univ : (dppMeasure K hK₀ hK₁).real {({0, 1} : Finset (Fin 2))} = 3 / 16 := by
    rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide,
      show ({Finset.univ} : Set (Finset (Fin 2))) = {S | Finset.univ ⊆ S} by
        ext S; simp [Finset.univ_subset_iff],
      dppMeasure_real_superset, _root_.Matrix.principalMinor_univ, hdetK]
  have h_0 : (dppMeasure K hK₀ hK₁).real {({0} : Finset (Fin 2))} = 5 / 16 := by
    rw [hdpp.measureReal_singleton {0},
      show ({0} : Finset (Fin 2))ᶜ.powerset = {∅, {1}} by decide, Finset.sum_pair (by decide)]
    simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton,
      _root_.Matrix.principalMinor_singleton, pow_one,
      show ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ by decide,
      _root_.Matrix.principalMinor_univ, hdetK]; norm_num [K]
  have h_empty : (dppMeasure K hK₀ hK₁).real {(∅ : Finset (Fin 2))} = 3 / 16 := by
    rw [hdpp.measureReal_singleton ∅,
      show (∅ : Finset (Fin 2))ᶜ.powerset = {∅, {0}, {1}, Finset.univ} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Finset.empty_union, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton,
      pow_one, _root_.Matrix.principalMinor_empty, _root_.Matrix.principalMinor_singleton,
      _root_.Matrix.principalMinor_univ, hdetK, Fintype.card_fin, Finset.card_univ]; norm_num [K]
  have hmem : ∀ i : Fin 2, (dppMeasure K hK₀ hK₁).real {S | i ∈ S} = 1 / 2 := fun i ↦ by
    rw [show ({S : Finset (Fin 2) | i ∈ S}) = {S | ({i} : Finset (Fin 2)) ⊆ S} by ext S; simp,
      dppMeasure_real_superset, _root_.Matrix.principalMinor_singleton]
    fin_cases i <;> norm_num [K]
  have hS : 0 < K.principalMinor ({0} : Finset (Fin 2)) := by
    rw [_root_.Matrix.principalMinor_singleton]; norm_num [K]
  refine ⟨K, hK₀, hK₁, fun h ↦ by
      have h00 := congr_fun (congr_fun h 0) 0
      simp [K, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00,
    h_empty, h_0, h_univ, by rw [h_univ, hmem 0, hmem 1]; norm_num, hS, ?_⟩
  rw [map_union_dppMeasure_schurKernel_eq_cond hK₀ hK₁ hS,
    show ({({0, 1} : Finset (Fin 2))} ∩ {U | ({0} : Finset (Fin 2)) ⊆ U}) =
      {({0, 1} : Finset (Fin 2))} by ext U; simp, h_univ,
    show (dppMeasure K hK₀ hK₁).real {U | ({0} : Finset (Fin 2)) ⊆ U} = 1 / 2 by
      rw [dppMeasure_real_superset, _root_.Matrix.principalMinor_singleton]; norm_num [K]]
  norm_num
end BenchmarkWitnesses
end PaperLib.ProbabilityTheory
