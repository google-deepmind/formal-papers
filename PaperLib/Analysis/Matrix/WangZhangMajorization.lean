module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.FinCases
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Wang–Zhang Eigenvalue Majorization Inequalities for PSD Matrix Products

For finite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module builds on the Hermitian sandwich
eigenvalues `(isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀` of `F^{1/2} G F^{1/2}`
(isospectral to `F * G`) and the Wielandt flag, von Neumann trace, Cauchy interlacing, and polar
decomposition machinery in `TauCeti` to develop:

1. **Additional spectral bridges** (`Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt`,
   `Matrix.PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal`).
2. **Wang–Zhang (1992) Theorems 3 & 4**:
   two-sided eigenvalue-sum majorization bounds for arbitrary strictly increasing index selections
   `idx : Fin k ↪o Fin d` (and general finite index types `n`), together with the single-eigenvalue
   corollaries `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul` and
   `Matrix.PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt`.
3. **Concrete `Fin 3` witnesses**: a non-commuting `3 × 3` PSD strict-separation witness and
   sharpness counterexamples showing neither strict monotonicity of `idx` nor positive
   semidefiniteness can be relaxed.

## Main declarations

- `Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal`.
- `Matrix.PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le`,
  `Matrix.PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype`,
  `Matrix.PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul`,
  `Matrix.PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt`.
- `Matrix.exists_wangZhang_noncomm_witness_fin_three`,
  `Matrix.exists_wangZhang_monotone_not_strictMono_counterexample_fin_three`,
  `Matrix.exists_wangZhang_not_posSemidef_counterexample_fin_three`.

## References

* Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller, *New
  bounds on the condition number of the Hessian of the preconditioned variational data
  assimilation problem*, arXiv:2010.08416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Spectral Bridges for PSD Product Eigenvalues -/

section MulEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Characteristic polynomial invariance `(F^{1/2} G F^{1/2}).charpoly = (F G).charpoly` for
positive semidefinite `F`. -/
theorem PosSemidef.charpoly_sqrt_mul_mul_sqrt {F : Matrix n n 𝕜} (hF : F.PosSemidef)
    (G : Matrix n n 𝕜) : (CFC.sqrt F * G * CFC.sqrt F).charpoly = (F * G).charpoly := by
  have hF_sq : CFC.sqrt F * CFC.sqrt F = F := CFC.sqrt_mul_sqrt_self F hF.nonneg
  calc (CFC.sqrt F * G * CFC.sqrt F).charpoly
      = (CFC.sqrt F * (G * CFC.sqrt F)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((G * CFC.sqrt F) * CFC.sqrt F).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (G * (CFC.sqrt F * CFC.sqrt F)).charpoly := by rw [Matrix.mul_assoc]
    _ = (G * F).charpoly := by rw [hF_sq]
    _ = (F * G).charpoly := Matrix.charpoly_mul_comm G F

/-- Factorization of `(F * G).charpoly` into linear factors over the ordered eigenvalues of
`CFC.sqrt F * G * CFC.sqrt F`. -/
theorem PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul {F G : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) :
    (F * G).charpoly =
      ∏ i : Fin (Fintype.card n),
        (Polynomial.X -
          Polynomial.C (((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i : ℝ) :
            𝕜)) := by
  rw [← hF.charpoly_sqrt_mul_mul_sqrt G,
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).charpoly_eq_prod_eigenvalues₀]

/-- Identification of `(isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀` with the
eigenvalues of any Hermitian matrix having the same characteristic polynomial as `F * G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq {F G M : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) (hM : M.IsHermitian)
    (hchar : (F * G).charpoly = M.charpoly) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ = hM.eigenvalues₀ :=
  ((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀_eq_eigenvalues₀_iff hM).mpr
    ((hF.charpoly_sqrt_mul_mul_sqrt G).trans hchar)

/-- Symmetry of product eigenvalues: `F^{1/2} G F^{1/2}` and `G^{1/2} F G^{1/2}` share the same
descending eigenvalue sequence for positive semidefinite `F` and `G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm {F G : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt G hF.isHermitian).eigenvalues₀ := by
  refine ((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀_eq_eigenvalues₀_iff _).mpr
    ?_
  rw [hF.charpoly_sqrt_mul_mul_sqrt G, Matrix.charpoly_mul_comm,
    ← hG.charpoly_sqrt_mul_mul_sqrt F]

/-- Lifting real PSD matrices to `[RCLike 𝕜]` preserves the product eigenvalues of
`CFC.sqrt F * G * CFC.sqrt F`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal {F G : Matrix n n ℝ}
    (hF : F.PosSemidef) (hG : G.PosSemidef)
    (hG' : (G.map (RCLike.ofReal (K := 𝕜))).PosSemidef :=
      hG.map (algebraMap ℝ 𝕜) (fun _ _ h ↦ RCLike.ofReal_le_ofReal.mpr h)
        (fun _ ↦ by simp)) :
    (isHermitian_sqrt_mul_mul_sqrt (F.map (RCLike.ofReal (K := 𝕜)))
        hG'.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ := by
  let M : Matrix n n ℝ := CFC.sqrt F * G * CFC.sqrt F
  let hM : M.IsHermitian := isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  have hF' : (F.map (RCLike.ofReal (K := 𝕜))).PosSemidef :=
    hF.map (algebraMap ℝ 𝕜) (fun _ _ h ↦ RCLike.ofReal_le_ofReal.mpr h) (fun _ ↦ by simp)
  have hM' : (M.map (algebraMap ℝ 𝕜)).IsHermitian :=
    hM.map (algebraMap ℝ 𝕜) (fun _ ↦ by simp)
  have hmul : F.map (RCLike.ofReal (K := 𝕜)) * G.map (RCLike.ofReal (K := 𝕜)) =
      (F * G).map (algebraMap ℝ 𝕜) := by
    ext i j
    simpa only [map_apply, RCLike.algebraMap_eq_ofReal] using
      ((algebraMap ℝ 𝕜).map_matrix_mul F G i j).symm
  have hchar : (F.map (RCLike.ofReal (K := 𝕜)) * G.map (RCLike.ofReal (K := 𝕜))).charpoly =
      (M.map (algebraMap ℝ 𝕜)).charpoly := by
    rw [hmul, Matrix.charpoly_map, Matrix.charpoly_map, hF.charpoly_sqrt_mul_mul_sqrt G]
  rw [hF'.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG' hM' hchar,
    hM.eigenvalues₀_map_algebraMap hM']

end MulEigenvalues

/-! ### 2. Wang–Zhang (1992) Theorems 3 and 4 -/

section WangZhangInequalities

private noncomputable def headEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Iic (Fin.cast (Fintype.card_fin d).symm j))

private lemma headEigenSubspace_mono {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Monotone (headEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Iic, Set.Iic_subset_Iic, Fin.le_def, Fin.val_cast]; exact hij)

private lemma headEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (headEigenSubspace hA j) = (j : ℕ) + 1 := by
  rw [headEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.val_cast]

private noncomputable def tailEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Ici (Fin.cast (Fintype.card_fin d).symm j))

private lemma tailEigenSubspace_anti {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Antitone (tailEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Ici, Set.Ici_subset_Ici, Fin.le_def, Fin.val_cast]; exact hij)

private lemma tailEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (tailEigenSubspace hA j) = d - (j : ℕ) := by
  rw [tailEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
    Fintype.card_fin]

private lemma isometry_eigenvalues₀_le_of_finrank_inf {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) {V : Matrix (Fin d) (Fin k) 𝕜}
    (hV : Vᴴ * V = 1) {j : Fin d} {t : Fin k}
    (hdim : (t : ℕ) + 1 ≤ Module.finrank 𝕜
      ↥(LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j)) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm t) := by
  let ι := toEuclideanLinearIsometry hV
  have hι : ι.toLinearMap = V.toEuclideanLin :=
    LinearMap.ext fun x ↦ congrFun (coe_toEuclideanLinearIsometry hV) x
  let T' := (LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j).comap ι.toLinearMap
  have hT'_dim : (t : ℕ) + 1 ≤ Module.finrank 𝕜 T' := by
    have hrg : LinearMap.range ι.toLinearMap = LinearMap.range V.toEuclideanLin :=
      congrArg LinearMap.range hι
    rw [(Submodule.equivMapOfInjective _ ι.injective T').finrank_eq, Submodule.map_comap_eq,
      hrg, ← inf_assoc, inf_idem]; exact hdim
  let hBV := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul V hA)
  obtain ⟨z, hzT', hz1, hzle⟩ := hBV.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin k).symm t) T' (by simpa using hT'_dim)
  have hlow := (isSymmetric_toEuclideanLin_iff.mpr hA).le_re_inner_apply_self_of_mem_spanIndices
    finrank_euclideanSpace (fun _ hik ↦ hA.eigenvalues₀_antitone (by simpa using hik))
    (Submodule.mem_inf.mp hzT').2
  change hA.eigenvalues₀ _ * ‖ι z‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin (ι z), ι z⟫_𝕜 at hlow
  rw [ι.norm_map, hz1, one_pow, mul_one, inner_toEuclideanLin_toEuclideanLinearIsometry hV A z]
    at hlow
  exact hlow.trans hzle

private noncomputable def isometryMatrixOfOrthonormal {𝕜 : Type*} {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin k) 𝕜 :=
  Matrix.of fun i t ↦ x t i

private lemma toEuclideanLin_isometryMatrixOfOrthonormal_single {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) (t : Fin k) :
    (isometryMatrixOfOrthonormal x).toEuclideanLin (EuclideanSpace.single t (1 : 𝕜)) = x t := by
  apply WithLp.ofLp_injective 2; ext i
  simp [toLpLin_apply, EuclideanSpace.single, mulVec_single, isometryMatrixOfOrthonormal]

private lemma range_isometryMatrixOfOrthonormal {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) :
    LinearMap.range (isometryMatrixOfOrthonormal x).toEuclideanLin =
      Submodule.span 𝕜 (Set.range x) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv : v = ∑ t : Fin k, v t • EuclideanSpace.single t (1 : 𝕜) := by
      apply WithLp.ofLp_injective 2; ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    exact Submodule.sum_mem _ fun t _ ↦ by
      rw [map_smul, toEuclideanLin_isometryMatrixOfOrthonormal_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
    exact ⟨EuclideanSpace.single t 1, toEuclideanLin_isometryMatrixOfOrthonormal_single x t⟩

private lemma conjTranspose_mul_self_isometryMatrixOfOrthonormal {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {x : Fin k → EuclideanSpace 𝕜 (Fin d)} (hx : Orthonormal 𝕜 x) :
    (isometryMatrixOfOrthonormal x)ᴴ * isometryMatrixOfOrthonormal x = 1 := by
  ext i j
  have hinner : ⟪x i, x j⟫_𝕜 =
      ((isometryMatrixOfOrthonormal x)ᴴ * isometryMatrixOfOrthonormal x) i j := by
    simp only [Matrix.mul_apply, conjTranspose_apply, isometryMatrixOfOrthonormal, of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [← hinner, orthonormal_iff_ite.mp hx i j, Matrix.one_apply]

private lemma re_trace_conjTranspose_mul_isometryMatrixOfOrthonormal {𝕜 : Type*} [RCLike 𝕜]
    {d k : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) (x : Fin k → EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re ((isometryMatrixOfOrthonormal x)ᴴ * A * isometryMatrixOfOrthonormal x).trace =
      ∑ t : Fin k, RCLike.re ⟪A.toEuclideanLin (x t), x t⟫_𝕜 := by
  rw [Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let V := isometryMatrixOfOrthonormal x
  have hdiag : (Vᴴ * A * V) t t =
      ⟪EuclideanSpace.single t (1 : 𝕜),
        (Vᴴ * A * V).toEuclideanLin (EuclideanSpace.single t (1 : 𝕜))⟫_𝕜 := by
    simp [EuclideanSpace.inner_single_left, toLpLin_apply, mulVec_single, Matrix.mul_apply,
      mulVec, dotProduct]
  rw [Matrix.diag_apply, hdiag, ← inner_toEuclideanLin_toEuclideanLin V A,
    toEuclideanLin_isometryMatrixOfOrthonormal_single, inner_re_symm]

private lemma prefix_sum_le_of_cols_in_tail {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (idx : Fin k ↪o Fin d)
    {V : Matrix (Fin d) (Fin k) 𝕜} (hV : Vᴴ * V = 1)
    (hcols : ∀ t : Fin k, WithLp.toLp 2 (V.col t) ∈ tailEigenSubspace hF.isHermitian (idx t))
    (r : ℕ) (hr : r ≤ k) :
    ∑ t : Fin r, (isHermitian_conjTranspose_mul_mul V hF.isHermitian).eigenvalues₀
        (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) ≤
      ∑ t : Fin r, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx (Fin.castLE hr t))) := by
  let B := Vᴴ * F * V
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  let bB := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvectorBasis finrank_euclideanSpace
    |>.reindex (finCongr (Fintype.card_fin k))
  let ι := toEuclideanLinearIsometry hV
  have hι : ι.toLinearMap = V.toEuclideanLin :=
    LinearMap.ext fun x ↦ congrFun (coe_toEuclideanLinearIsometry hV) x
  let b₁ : Fin r → EuclideanSpace 𝕜 (Fin d) := fun t ↦ ι (bB (Fin.castLE hr t))
  have hb₁_ortho : Orthonormal 𝕜 b₁ := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪ι (bB (Fin.castLE hr i)), ι (bB (Fin.castLE hr j))⟫_𝕜 = if i = j then 1 else 0
    rw [ι.inner_map_map, orthonormal_iff_ite.mp bB.orthonormal (Fin.castLE hr i) (Fin.castLE hr j)]
    simp only [Fin.castLE_inj]
  let S := LinearMap.range V.toEuclideanLin
  let T : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) := Submodule.span 𝕜 (Set.range b₁)
  have hT_le_S : T ≤ S := Submodule.span_le.mpr <| by
    rintro _ ⟨t, rfl⟩
    exact ⟨bB (Fin.castLE hr t), (congrFun (coe_toEuclideanLinearIsometry hV) _).symm⟩
  have hS_dim : Module.finrank 𝕜 S = k := by
    rw [show S = LinearMap.range ι.toLinearMap from congrArg LinearMap.range hι.symm,
      LinearMap.finrank_range_of_inj ι.injective, finrank_euclideanSpace_fin]
  have hT_dim : Module.finrank 𝕜 T = r := by
    rw [finrank_span_eq_card hb₁_ortho.linearIndependent, Fintype.card_fin]
  let x : Fin k → EuclideanSpace 𝕜 (Fin d) := fun t ↦ WithLp.toLp 2 (V.col t)
  have hx_ortho : Orthonormal 𝕜 x := orthonormal_iff_ite.mpr fun i j ↦ by
    have hinner : ⟪x i, x j⟫_𝕜 = (Vᴴ * V) i j := by
      simp only [Matrix.mul_apply, conjTranspose_apply, x, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, col_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hinner, hV, Matrix.one_apply]
  let St : Fin r → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) := fun t ↦
    Submodule.span 𝕜 (Set.range fun j : Fin (k - t.val) ↦ x ⟨t.val + j.val, by omega⟩)
  have hSt_le_S : ∀ t : Fin r, St t ≤ S := fun t ↦ by
    have hx_V : isometryMatrixOfOrthonormal x = V := by ext i j; rfl
    have hx_span : S = Submodule.span 𝕜 (Set.range x) := by
      dsimp [S]; rw [← hx_V, range_isometryMatrixOfOrthonormal x]
    rw [hx_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨t.val + j.val, by omega⟩, rfl⟩
  have hSt_dim : ∀ t : Fin r, Module.finrank 𝕜 (St t) = k - t.val := fun t ↦ by
    have hlin : LinearIndependent 𝕜 (fun j : Fin (k - t.val) ↦ x ⟨t.val + j.val, by omega⟩) :=
      (hx_ortho.comp _ fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).linearIndependent
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hdim_inf : ∀ t : Fin r, r - t.val ≤ Module.finrank 𝕜 ↥(T ⊓ St t) := fun t ↦ by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq T (St t)
    have hsup_le : Module.finrank 𝕜 ↥(T ⊔ St t) ≤ k :=
      (Submodule.finrank_mono (sup_le hT_le_S (hSt_le_S t))).trans_eq hS_dim
    have := hT_dim; have := hSt_dim t; omega
  obtain ⟨w, hw_ortho, hw_St, hw_span⟩ := TauCeti.exists_orthonormal_mem_span_eq hT_dim
    (X := St ∘ Fin.rev) fun j ↦ by
      have := hdim_inf j.rev
      simp only [Fin.val_rev, Function.comp_apply] at this ⊢
      omega
  let e : Fin r → EuclideanSpace 𝕜 (Fin d) := w ∘ Fin.rev
  have he_ortho : Orthonormal 𝕜 e := hw_ortho.comp _ Fin.rev_injective
  have he_span : Submodule.span 𝕜 (Set.range e) = T := by
    rw [Fin.rev_surjective.range_comp, hw_span]
  have htr_eq := congrArg RCLike.re
    (hb₁_ortho.sum_inner_apply_self_eq_of_span_eq he_ortho he_span.symm F.toEuclideanLin)
  simp only [map_sum] at htr_eq
  have hLHS : ∑ t : Fin r, hB.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) =
      ∑ t : Fin r, RCLike.re ⟪F.toEuclideanLin (b₁ t), b₁ t⟫_𝕜 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have heig : B.toEuclideanLin (bB (Fin.castLE hr t)) =
        ((hB.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) : ℝ) : 𝕜) •
          bB (Fin.castLE hr t) := by
      have hidx_eq : (finCongr (Fintype.card_fin k)).symm (Fin.castLE hr t) =
          Fin.castLE (by rw [Fintype.card_fin]; exact hr) t := Fin.ext rfl
      dsimp only [bB]; rw [OrthonormalBasis.reindex_apply, hidx_eq]
      exact (isSymmetric_toEuclideanLin_iff.mpr hB).apply_eigenvectorBasis finrank_euclideanSpace
        (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t)
    rw [inner_toEuclideanLin_toEuclideanLinearIsometry hV F (bB (Fin.castLE hr t)), heig,
      inner_smul_left, orthonormal_iff_ite.mp bB.orthonormal]
    simp only [↓reduceIte, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
  rw [hLHS, htr_eq]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hSt_tail : St t ≤ tailEigenSubspace hF.isHermitian (idx (Fin.castLE hr t)) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact tailEigenSubspace_anti hF.isHermitian
      (idx.monotone (Fin.le_def.mpr (by dsimp; omega))) (hcols ⟨t.val + j.val, by omega⟩)
  have he_mem : e t ∈ St t := by simpa [e] using hw_St t.rev
  have hup :=
    (isSymmetric_toEuclideanLin_iff.mpr hF.isHermitian).re_inner_apply_self_le_of_mem_spanIndices
      finrank_euclideanSpace (fun _ hik ↦ hF.isHermitian.eigenvalues₀_antitone (by simpa using hik))
      (hSt_tail he_mem)
  rwa [he_ortho.norm_eq_one t, one_pow, mul_one] at hup

private lemma abel_sum_fin {k : ℕ} {a b g : Fin k → ℝ}
    (hpref : ∀ (r : ℕ) (hr : r ≤ k), ∑ t : Fin r, a (Fin.castLE hr t) ≤
      ∑ t : Fin r, b (Fin.castLE hr t))
    (hg_anti : Antitone g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∑ t : Fin k, a t * g t ≤ ∑ t : Fin k, b t * g t := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  let f1 : ℕ → ℝ := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else 0
  let f2 : ℕ → ℝ := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < k then g ⟨i, hi⟩ else 0
  have hfg : ∀ r ≤ k, ∑ i ∈ Finset.range r, f1 i ≤ ∑ i ∈ Finset.range r, f2 i := fun r hr ↦ by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hcongr : ∀ (u : Fin k → ℝ), ∑ i : Fin r, (if hi : i.val < k then u ⟨i.val, hi⟩ else 0) =
        ∑ i : Fin r, u (Fin.castLE hr i) := fun u ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [lt_of_lt_of_le i.isLt hr, ↓reduceDIte]; rfl
    rw [hcongr a, hcongr b]; exact hpref r hr
  have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
  have hw_anti : ∀ i, i + 1 < k → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi0 : i < k := Nat.lt_of_succ_lt hi
    simp only [w, hi, hi0, ↓reduceDIte]
    exact hg_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hw_nn : 0 ≤ w (k - 1) := by
    simp only [w, hk1, ↓reduceDIte]
    exact hg_nn _
  have hsum := TauCeti.sum_range_smul_le_sum_range_smul hfg hw_anti hw_nn
  simp only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range] at hsum
  have hlhs : ∑ i : Fin k, w i.val * f1 i.val = ∑ t : Fin k, a t * g t :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [w, f1]; simp only [t.isLt, ↓reduceDIte, mul_comm]
  have hrhs : ∑ i : Fin k, w i.val * f2 i.val = ∑ t : Fin k, b t * g t :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [w, f2]; simp only [t.isLt, ↓reduceDIte, mul_comm]
  rwa [hlhs, hrhs] at hsum

private lemma exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le {𝕜 : Type*} [RCLike 𝕜]
    {d k : ℕ} (hkd : k ≤ d) (Y : Matrix (Fin d) (Fin k) 𝕜) :
    ∃ U : Matrix (Fin d) (Fin k) 𝕜, Uᴴ * U = 1 ∧ Y = U * CFC.sqrt (Yᴴ * Y) := by
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) ≤
      Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hkd
  obtain ⟨W, hW⟩ := Y.toEuclideanLin.exists_linearIsometry_eqOn_polarFactor hdim
  have hfac : W.toLinearMap ∘ₗ Y.toEuclideanLin.operatorAbs = Y.toEuclideanLin :=
    (Y.toEuclideanLin.comp_operatorAbs_eq_iff_eqOn_polarFactor W.toLinearMap).mpr hW
  let R : Matrix (Fin k) (Fin k) 𝕜 := CFC.sqrt (Yᴴ * Y)
  have hR_pos : R.toEuclideanLin.IsPositive :=
    isPositive_toEuclideanLin_iff.mpr (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Yᴴ * Y)))
  have hR_sq : R.toEuclideanLin ∘ₗ R.toEuclideanLin =
      Y.toEuclideanLin.adjoint ∘ₗ Y.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same, ← toLpLin_mul_same,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self Y).nonneg]
  have hR_abs : R.toEuclideanLin = Y.toEuclideanLin.operatorAbs := hR_pos.eq_operatorAbs hR_sq
  let U : Matrix (Fin d) (Fin k) 𝕜 := toEuclideanLin.symm W.toLinearMap
  have hU_lin : U.toEuclideanLin = W.toLinearMap := toEuclideanLin.apply_symm_apply W.toLinearMap
  refine ⟨U, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  · apply LinearMap.ext; intro x; apply ext_inner_left 𝕜; intro y
    rw [toLpLin_one, LinearMap.id_apply, toLpLin_mul_same, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hU_lin]
    exact W.inner_map_map y x
  · rw [toLpLin_mul_same, hU_lin, hR_abs, hfac]

private lemma wangZhang_polar_reduction {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (_hG : G.PosSemidef)
    (V : Matrix (Fin d) (Fin k) 𝕜) :
    ∃ U : Matrix (Fin d) (Fin k) 𝕜,
      Uᴴ * U = 1 ∧
      (Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V).trace =
        ((Vᴴ * F * V) * (Uᴴ * G * U)).trace := by
  let Y : Matrix (Fin d) (Fin k) 𝕜 := CFC.sqrt F * V
  obtain ⟨U, hU, hYU⟩ := exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le hkd Y
  have hsqrtF_H : (CFC.sqrt F).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have hYY : Yᴴ * Y = Vᴴ * F * V := by
    calc Yᴴ * Y = Vᴴ * (CFC.sqrt F * CFC.sqrt F) * V := by
          simp only [Y, conjTranspose_mul, hsqrtF_H.eq, Matrix.mul_assoc]
      _ = Vᴴ * F * V := by rw [CFC.sqrt_mul_sqrt_self F hF.nonneg]
  let R_k : Matrix (Fin k) (Fin k) 𝕜 := CFC.sqrt (Vᴴ * F * V)
  have hRk_H : R_k.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Vᴴ * F * V))).isHermitian
  have hRk_sq : R_k * R_k = Vᴴ * F * V :=
    CFC.sqrt_mul_sqrt_self _ (hF.conjTranspose_mul_mul_same V).nonneg
  refine ⟨U, hU, ?_⟩
  have hVMV : Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V = Yᴴ * G * Y := by
    simp only [Y, conjTranspose_mul, hsqrtF_H.eq, Matrix.mul_assoc]
  have hYGY : Yᴴ * G * Y = R_k * (Uᴴ * G * U) * R_k := by
    have hY_eq : Y = U * R_k := by rwa [hYY] at hYU
    calc Yᴴ * G * Y = (U * R_k)ᴴ * G * (U * R_k) := by rw [hY_eq]
      _ = R_k * (Uᴴ * G * U) * R_k := by
          simp only [conjTranspose_mul, hRk_H.eq, Matrix.mul_assoc]
  rw [hVMV, hYGY, trace_mul_comm, ← Matrix.mul_assoc, hRk_sq]

private lemma interlaces_eigenvalues₀_le {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {G : Matrix (Fin d) (Fin d) 𝕜} (hG : G.IsHermitian) {U : Matrix (Fin d) (Fin k) 𝕜}
    (hU : Uᴴ * U = 1) (i : Fin (Fintype.card (Fin k))) :
    (isHermitian_conjTranspose_mul_mul U hG).eigenvalues₀ i ≤
      hG.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin, Fintype.card_fin]; exact hkd) i) :=
  (TauCeti.interlaces_iff.mp (hG.interlaces_eigenvalues₀_conjTranspose_mul_mul hU)).2.1 i _ rfl

private lemma interlaces_le_eigenvalues₀_rev {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {G : Matrix (Fin d) (Fin d) 𝕜} (hG : G.IsHermitian) {U : Matrix (Fin d) (Fin k) 𝕜}
    (hU : Uᴴ * U = 1) (t : Fin k) :
    hG.eigenvalues₀ ⟨d - 1 - t.val, by rw [Fintype.card_fin]; have := t.isLt; omega⟩ ≤
      (isHermitian_conjTranspose_mul_mul U hG).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm t).rev :=
  (TauCeti.interlaces_iff.mp (hG.interlaces_eigenvalues₀_conjTranspose_mul_mul hU)).2.2 _ _ (by
    simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]; have := t.isLt; omega)

private lemma re_trace_mul_le_sum_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hA).re_trace_comp_le_sum_eigenvalues_mul_eigenvalues
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace
  have htr : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (A.toEuclideanLin ∘ₗ B.toEuclideanLin) =
      (A * B).trace := by
    rw [show A.toEuclideanLin ∘ₗ B.toEuclideanLin = (A * B).toEuclideanLin from
      (toLpLin_mul_same 2 A B).symm, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  simpa only [htr, IsHermitian.eigenvalues₀] using h

private lemma sum_eigenvalues₀_rev_mul_le_re_trace_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev ≤ RCLike.re (A * B).trace := by
  have h := re_trace_mul_le_sum_eigenvalues₀ hA hB.neg
  simp only [trace_neg, map_neg, hB.eigenvalues₀_neg, mul_neg, Finset.sum_neg_distrib,
    neg_le_neg_iff] at h
  exact h

private lemma exists_orthonormal_span_eq_flags {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    (idx : Fin k ↪o Fin d) {V W : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d))}
    (hV : Monotone V) (hW : Antitone W)
    (hVd : ∀ j, Module.finrank 𝕜 (V j) = (idx j : ℕ) + 1)
    (hWd : ∀ j, Module.finrank 𝕜 (W j) = d - (idx j : ℕ)) :
    ∃ v w : Fin k → EuclideanSpace 𝕜 (Fin d), Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧
      (∀ j, v j ∈ V j) ∧ (∀ j, w j ∈ W j) ∧
      Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w) := by
  have hstep : ∀ (j l : Fin k), j ≤ l → (idx j : ℕ) + ((l : ℕ) - (j : ℕ)) ≤ (idx l : ℕ) := by
    intro j l hjl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) ≤ l from hjl)
    have haux : ∀ (m : ℕ) (hm : (j : ℕ) + m < k),
        (idx j : ℕ) + m ≤ (idx ⟨(j : ℕ) + m, hm⟩ : ℕ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlt : (idx ⟨(j : ℕ) + m, by omega⟩ : ℕ) < (idx ⟨(j : ℕ) + (m + 1), hm⟩ : ℕ) :=
          idx.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hprev := ih (by omega)
        omega
    have heq : (⟨(j : ℕ) + m, by omega⟩ : Fin k) = l := Fin.ext hm.symm
    have hbound := haux m (by omega)
    rw [heq] at hbound
    omega
  obtain ⟨U, _, hU, -, hUVW⟩ := TauCeti.exists_submodule_le_finrank_inf hV hW fun j l hjl ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V l) (W j)
    have h2 : Module.finrank 𝕜 ↥(V l ⊔ W j) ≤ d :=
      (V l ⊔ W j).finrank_le.trans_eq finrank_euclideanSpace_fin
    have h3 := hVd l
    have h4 := hWd j
    have h5 := hstep j l hjl
    omega
  obtain ⟨v, hv, hvV, hvU⟩ := TauCeti.exists_orthonormal_mem_span_eq hU fun j ↦ (hUVW j).1
  obtain ⟨w, hw, hwW, hwU⟩ := TauCeti.exists_orthonormal_mem_span_eq hU (X := W ∘ Fin.rev)
    fun j ↦ by
      have := (hUVW (Fin.rev j)).2
      simp only [Fin.val_rev, Function.comp_apply] at this ⊢
      omega
  refine ⟨v, w ∘ Fin.rev, hv, hw.comp _ Fin.rev_injective, hvV, fun j ↦ by
    simpa using hwW (Fin.rev j), ?_⟩
  rw [hvU, Fin.rev_surjective.range_comp, hwU]

/-- **Wang–Zhang (1992), Theorem 3**: for PSD `F, G : Matrix (Fin d) (Fin d) 𝕜` and
`idx : Fin k ↪o Fin d`,
`∑ t, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) ≤
∑ t, hF.isHermitian.eigenvalues₀ (idx t) * hG.isHermitian.eigenvalues₀ t`. -/
theorem PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE
          (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding)
          t) := by
  have hkd : k ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
  let hM : (CFC.sqrt F * G * CFC.sqrt F).IsHermitian :=
    isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  obtain ⟨v, w, hv, hw, hvV, hwW, hspan⟩ := exists_orthonormal_span_eq_flags idx
    (V := fun t ↦ headEigenSubspace hM (idx t))
    (W := fun t ↦ tailEigenSubspace hF.isHermitian (idx t))
    (fun _ _ h ↦ headEigenSubspace_mono hM (idx.monotone h))
    (fun _ _ h ↦ tailEigenSubspace_anti hF.isHermitian (idx.monotone h))
    (fun t ↦ headEigenSubspace_finrank hM (idx t))
    (fun t ↦ tailEigenSubspace_finrank hF.isHermitian (idx t))
  let V : Matrix (Fin d) (Fin k) 𝕜 := isometryMatrixOfOrthonormal w
  have hV : Vᴴ * V = 1 := conjTranspose_mul_self_isometryMatrixOfOrthonormal hw
  have hcols : ∀ t : Fin k, WithLp.toLp 2 (V.col t) ∈ tailEigenSubspace hF.isHermitian (idx t) :=
    hwW
  have htrM : ∑ t : Fin k, hM.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
      RCLike.re (Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V).trace := by
    rw [re_trace_conjTranspose_mul_isometryMatrixOfOrthonormal, ← map_sum,
      ← hv.sum_inner_apply_self_eq_of_span_eq hw hspan _, map_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hlow := (isSymmetric_toEuclideanLin_iff.mpr hM).le_re_inner_apply_self_of_mem_spanIndices
      finrank_euclideanSpace (fun _ hik ↦ hM.eigenvalues₀_antitone (by simpa using hik)) (hvV t)
    rwa [hv.norm_eq_one t, one_pow, mul_one] at hlow
  obtain ⟨U, hU, htr_eq⟩ := wangZhang_polar_reduction hkd hF hG V
  have hAk : (Vᴴ * F * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  have hBk : (Uᴴ * G * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hG.isHermitian
  have hvn := re_trace_mul_le_sum_eigenvalues₀ hAk hBk
  have hAk_nn : ∀ i, 0 ≤ hAk.eigenvalues₀ i := fun i ↦
    (hF.conjTranspose_mul_mul_same V).eigenvalues₀_nonneg i
  have hG_nn : ∀ t : Fin k, 0 ≤ hG.isHermitian.eigenvalues₀
      (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t) := fun t ↦
    hG.eigenvalues₀_nonneg _
  have hstep1 : ∑ i : Fin (Fintype.card (Fin k)), hAk.eigenvalues₀ i * hBk.eigenvalues₀ i ≤
      ∑ t : Fin k, hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t) := by
    rw [← (finCongr (Fintype.card_fin k).symm).sum_comp]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hAk_nn _)
    exact (interlaces_eigenvalues₀_le hkd hG.isHermitian hU
      (Fin.cast (Fintype.card_fin k).symm t)).trans_eq (congrArg _ (Fin.ext rfl))
  have hpref : ∀ (r : ℕ) (hr : r ≤ k),
      ∑ t : Fin r, hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm (Fin.castLE hr t)) ≤
      ∑ t : Fin r, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx (Fin.castLE hr t))) := fun r hr ↦ by
    simpa only [Fin.cast_castLE] using prefix_sum_le_of_cols_in_tail hF idx hV hcols r hr
  have hstep2 := abel_sum_fin (k := k)
    (a := fun t : Fin k ↦ hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t))
    (b := fun t : Fin k ↦ hF.isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin d).symm (idx t)))
    (g := fun t : Fin k ↦ hG.isHermitian.eigenvalues₀
      (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t))
    hpref (fun _ _ h ↦ hG.isHermitian.eigenvalues₀_antitone h) hG_nn
  exact htrM.trans (by rw [htr_eq]; exact hvn.trans (hstep1.trans hstep2))

/-- **Wang–Zhang (1992), Theorem 4**: for PSD `F, G : Matrix (Fin d) (Fin d) 𝕜` and
`idx : Fin k ↪o Fin d`, `∑ t, hF.isHermitian.eigenvalues₀ (idx t) *
hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, _⟩ ≤
∑ t, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t)`. -/
theorem PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.val, by
          rw [Fintype.card_fin]; have := t.isLt
          have hkd : k ≤ d := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) := by
  have hkd : k ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
  let hM : (CFC.sqrt F * G * CFC.sqrt F).IsHermitian :=
    isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  obtain ⟨v, w, hv, hw, hvV, hwW, hspan⟩ := exists_orthonormal_span_eq_flags idx
    (V := fun t ↦ headEigenSubspace hF.isHermitian (idx t))
    (W := fun t ↦ tailEigenSubspace hM (idx t))
    (fun _ _ h ↦ headEigenSubspace_mono hF.isHermitian (idx.monotone h))
    (fun _ _ h ↦ tailEigenSubspace_anti hM (idx.monotone h))
    (fun t ↦ headEigenSubspace_finrank hF.isHermitian (idx t))
    (fun t ↦ tailEigenSubspace_finrank hM (idx t))
  let V : Matrix (Fin d) (Fin k) 𝕜 := isometryMatrixOfOrthonormal v
  have hV : Vᴴ * V = 1 := conjTranspose_mul_self_isometryMatrixOfOrthonormal hv
  have hdim : ∀ t : Fin k, (t : ℕ) + 1 ≤ Module.finrank 𝕜
      ↥(LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hF.isHermitian (idx t)) := fun t ↦ by
    let p : Fin (t.val + 1) → EuclideanSpace 𝕜 (Fin d) := fun s ↦ v ⟨s.val, by omega⟩
    have hp_lin : LinearIndependent 𝕜 p :=
      (hv.comp _ fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).linearIndependent
    have hp_le : Submodule.span 𝕜 (Set.range p) ≤
        LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hF.isHermitian (idx t) := by
      rw [range_isometryMatrixOfOrthonormal, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine ⟨Submodule.subset_span ⟨⟨s.val, by omega⟩, rfl⟩,
        headEigenSubspace_mono hF.isHermitian
          (idx.monotone (Fin.le_def.mpr (by dsimp; omega))) (hvV ⟨s.val, by omega⟩)⟩
    calc (t : ℕ) + 1 = Module.finrank 𝕜 ↥(Submodule.span 𝕜 (Set.range p)) := by
          rw [finrank_span_eq_card hp_lin, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono hp_le
  have htrM : RCLike.re (Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V).trace ≤
      ∑ t : Fin k, hM.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) := by
    rw [re_trace_conjTranspose_mul_isometryMatrixOfOrthonormal, ← map_sum,
      hv.sum_inner_apply_self_eq_of_span_eq hw hspan _, map_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hup := (isSymmetric_toEuclideanLin_iff.mpr hM).re_inner_apply_self_le_of_mem_spanIndices
      finrank_euclideanSpace (fun _ hik ↦ hM.eigenvalues₀_antitone (by simpa using hik)) (hwW t)
    rwa [hw.norm_eq_one t, one_pow, mul_one] at hup
  obtain ⟨U, hU, htr_eq⟩ := wangZhang_polar_reduction hkd hF hG V
  have hAk : (Vᴴ * F * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  have hBk : (Uᴴ * G * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hG.isHermitian
  have hvn := sum_eigenvalues₀_rev_mul_le_re_trace_mul hAk hBk
  have hF_bound : ∀ t : Fin k,
      hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
        hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) := fun t ↦
    isometry_eigenvalues₀_le_of_finrank_inf hF.isHermitian hV (hdim t)
  have hF_nn : ∀ t : Fin k, 0 ≤
      hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) := fun t ↦
    hF.eigenvalues₀_nonneg _
  have hG_nn : ∀ t : Fin k, 0 ≤ hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.val, by
      rw [Fintype.card_fin]; have := t.isLt; omega⟩ := fun t ↦
    hG.eigenvalues₀_nonneg _
  have hstep1 : ∑ t : Fin k, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.val, by
          rw [Fintype.card_fin]; have := t.isLt; omega⟩ ≤
      ∑ i : Fin (Fintype.card (Fin k)), hAk.eigenvalues₀ i * hBk.eigenvalues₀ i.rev := by
    rw [← (finCongr (Fintype.card_fin k).symm).sum_comp]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul (hF_bound t)
      (interlaces_le_eigenvalues₀_rev hkd hG.isHermitian hU t) (hG_nn t)
      ((hF_nn t).trans (hF_bound t))
  exact hstep1.trans (hvn.trans (by rw [← htr_eq]; exact htrM))

private lemma charpoly_submatrix_equiv_local {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n 𝕜) (e : m ≃ n) :
    (A.submatrix e e).charpoly = A.charpoly := by
  simp only [Matrix.charpoly, Matrix.charmatrix]
  rw [← det_submatrix_equiv_self e]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]

private lemma submatrix_equiv_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (e : Fin (Fintype.card n) ≃ n)
    (i : Fin (Fintype.card n)) :
    (hA.submatrix e).eigenvalues₀ (Fin.cast (Fintype.card_fin (Fintype.card n)).symm i) =
      hA.eigenvalues₀ i := by
  have hlist : List.ofFn (hA.submatrix e).eigenvalues₀ = List.ofFn hA.eigenvalues₀ := by
    rw [← (hA.submatrix e).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, charpoly_submatrix_equiv_local]
  have hs := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    show i.val < Fintype.card (Fin (Fintype.card n)) from by rw [Fintype.card_fin]; exact i.isLt,
    Option.some.injEq] at hs
  exact hs

private lemma submatrix_equiv_sqrt_mul_mul_sqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (e : Fin (Fintype.card n) ≃ n) (i : Fin (Fintype.card n)) :
    (isHermitian_sqrt_mul_mul_sqrt (F.submatrix e e)
        (hG.submatrix e).isHermitian).eigenvalues₀
        (Fin.cast (Fintype.card_fin (Fintype.card n)).symm i) =
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i := by
  have hchar : (F.submatrix e e * G.submatrix e e).charpoly =
      ((CFC.sqrt F * G * CFC.sqrt F).submatrix e e).charpoly := by
    rw [submatrix_mul_equiv F G e e e, charpoly_submatrix_equiv_local,
      charpoly_submatrix_equiv_local, ← hF.charpoly_sqrt_mul_mul_sqrt G]
  have hM := (hF.submatrix e).eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq (hG.submatrix e)
    ((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).submatrix e) hchar
  exact (congrFun hM _).trans (submatrix_equiv_eigenvalues₀ _ e i)

/-- **Wang–Zhang (1992), Theorem 3** on an arbitrary finite index type `n`. -/
theorem PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef)
    (hG : G.PosSemidef) (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding) t) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hfin := (hF.submatrix e).sum_eigenvalues₀_sqrt_mul_mul_sqrt_le (hG.submatrix e) idx
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦
    (submatrix_equiv_sqrt_mul_mul_sqrt hF hG e (idx t)).symm)) (hfin.trans_eq ?_)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [submatrix_equiv_eigenvalues₀ hF.isHermitian e (idx t)]
  congr 2; rw [← submatrix_equiv_eigenvalues₀ hG.isHermitian e]; congr 2

/-- **Wang–Zhang (1992), Theorem 4** on an arbitrary finite index type `n`. -/
theorem PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef)
    (hG : G.PosSemidef) (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1 - t.val, by
          have := t.isLt
          have hkn : k ≤ Fintype.card n := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hfin := (hF.submatrix e).sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt (hG.submatrix e) idx
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_))
    (hfin.trans_eq (Finset.sum_congr rfl fun t _ ↦
      submatrix_equiv_sqrt_mul_mul_sqrt hF hG e (idx t)))
  rw [submatrix_equiv_eigenvalues₀ hF.isHermitian e (idx t),
    ← submatrix_equiv_eigenvalues₀ hG.isHermitian e]
  rfl

/-- **Wang–Zhang single-eigenvalue upper bound (`k = 1` case of Theorem 3)**:
`λ_i(F * G) ≤ λ_i(F) * λ_0(G)` for positive semidefinite `F, G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i ≤
      hF.isHermitian.eigenvalues₀ i * hG.isHermitian.eigenvalues₀ ⟨0, i.pos⟩ := by
  let idx : Fin 1 ↪o Fin (Fintype.card n) :=
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by simp only [Subsingleton.elim a b, le_refl]⟩
  have h := hF.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype hG idx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  exact h.trans_eq (by congr 2)

/-- **Wang–Zhang single-eigenvalue lower bound (`k = 1` case of Theorem 4)**:
`λ_i(F) * λ_{n-1}(G) ≤ λ_i(F * G)` for positive semidefinite `F, G`. -/
theorem PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hF.isHermitian.eigenvalues₀ i *
        hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt i.pos Nat.one_pos⟩ ≤
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i := by
  let idx : Fin 1 ↪o Fin (Fintype.card n) :=
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by simp only [Subsingleton.elim a b, le_refl]⟩
  have h := hF.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype hG idx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  exact (le_of_eq (by congr 2)).trans h

end WangZhangInequalities

/-! ### 3. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section WitnessesFinThree

private lemma posSemidef_diag3 {𝕜 : Type*} [RCLike 𝕜] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> assumption)

private lemma diag_isHermitian_ofReal_fin_three {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eigenvalues₀_diagonal_fin_three {𝕜 : Type*} [RCLike 𝕜] {a b c : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b)
    (hD : (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).IsHermitian) (i : Fin 3) :
    hD.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) = ![a, b, c] i := by
  let d : Fin 3 → ℝ := ![a, b, c]
  have hd : Antitone d := fun x y hxy ↦ by
    dsimp only [d]; fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> linarith
  have hroots : ((diagonal fun j ↦ (d j : 𝕜)).charpoly.roots.map RCLike.re) =
      Multiset.map d Finset.univ.val := by
    rw [charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort₀ : List.ofFn hD.eigenvalues₀ = List.ofFn d := by
    rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hd.sortedGE_ofFn
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fintype.card_fin, Option.some.injEq]
    using congrArg (fun l : List ℝ ↦ l[i.val]?) hsort₀

private lemma eigs_of_charpoly_diag3 {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin 3) (Fin 3) 𝕜}
    (hA : A.IsHermitian) {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b)
    (hchar : A.charpoly = (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).charpoly)
    (i : Fin 3) : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) = ![a, b, c] i := by
  have hD := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![a, b, c]
  rw [(hA.eigenvalues₀_eq_eigenvalues₀_iff hD).mpr hchar]
  exact eigenvalues₀_diagonal_fin_three hab hbc hD i

private lemma not_posSemidef_diag_of_neg {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ) (i : Fin 3)
    (hdi : d i < 0) : ¬ (diagonal fun j ↦ (d j : 𝕜)).PosSemidef := fun hpsd ↦ by
  have hdiag := hpsd.diag_nonneg (i := i)
  simp only [diagonal_apply_eq, RCLike.ofReal_nonneg] at hdiag; linarith

private lemma castLE_fin3_eq (t : Fin 2) :
    Fin.castLE (by simp [Fintype.card_fin]) t =
      Fin.cast (Fintype.card_fin 3).symm ⟨t.val, by omega⟩ := Fin.ext rfl

private lemma rev_sub_fin3_eq (t : Fin 2) :
    (⟨3 - 1 - t.val, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 3))) =
      Fin.cast (Fintype.card_fin 3).symm ⟨2 - t.val, by omega⟩ := Fin.ext rfl

/-- **Non-commuting `Fin 3` PSD witness** for Wang–Zhang Theorems 3 & 4 at `idx = ![0, 2]`:
`F = diag(4, 2, 1)` and `G = ![![3, 0, 2], ![0, 3, 0], ![2, 0, 6]]` satisfy `F * G ≠ G * F` and
strict inequalities `11 < 18 < 31` for `λ₀(FG) + λ₂(FG) = 14 + 4 = 18`. -/
theorem exists_wangZhang_noncomm_witness_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![4, 2, 1] i : ℝ) : 𝕜))
    let G : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of ![![3, 0, 2], ![0, 3, 0], ![2, 0, 6]]
    let idx : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    ∃ (hF : F.PosSemidef) (hG : G.PosSemidef),
      F * G ≠ G * F ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG.isHermitian.eigenvalues₀ ⟨3 - 1 - t.val, by rw [Fintype.card_fin]; omega⟩ = 11) ∧
      (∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx t)) = 18) ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) = 31) := by
  intro F G idx
  have hF : F.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hG_herm : G.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_char : G.charpoly = (diagonal fun i : Fin 3 ↦ ((![7, 3, 2] i : ℝ) : 𝕜)).charpoly := by
    rw [charpoly_diagonal]
    simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Fin.prod_univ_three, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, G]
    norm_num; simp only [map_ofNat]; ring
  have hG_eigs := eigs_of_charpoly_diag3 hG_herm (a := 7) (b := 3) (c := 2)
    (by norm_num) (by norm_num) hG_char
  have hG : G.PosSemidef := hG_herm.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ by
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm i
    change 0 ≤ hG_herm.eigenvalues₀ j
    rw [show j = Fin.cast (Fintype.card_fin 3).symm (Fin.cast (Fintype.card_fin 3) j) from rfl,
      hG_eigs]
    rcases Fin.cast (Fintype.card_fin 3) j with ⟨_ | _ | _, _⟩ <;> norm_num
  have hF_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hF.isHermitian
  have hFG_char :
      (F * G).charpoly = (diagonal fun i : Fin 3 ↦ ((![14, 6, 4] i : ℝ) : 𝕜)).charpoly := by
    rw [charpoly_diagonal]
    simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Fin.prod_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, F, G]
    norm_num; simp only [map_ofNat]; ring
  have hFG_eigs : ∀ i : Fin 3,
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm i) =
        ![14, 6, 4] i := fun i ↦ by
    rw [hF.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG
      (diag_isHermitian_ofReal_fin_three _) hFG_char]
    exact eigenvalues₀_diagonal_fin_three (by norm_num) (by norm_num) _ i
  have hnc : F * G ≠ G * F := fun h ↦ by
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ RCLike.re (M 0 2)) h
    simp [Matrix.mul_apply, Fin.sum_univ_three, F, G] at h02
  have hidx0 : idx 0 = 0 := rfl; have hidx1 : idx 1 = 2 := rfl
  refine ⟨hF, hG, hnc, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF_eigs, rev_sub_fin3_eq, hG_eigs]; norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hFG_eigs]; norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF_eigs, castLE_fin3_eq, hG_eigs]; norm_num

/-- **Strict-monotonicity sharpness counterexample (`Fin 3`)**: relaxing `idx : Fin 2 ↪o Fin 3`
to a merely monotone map (`idx₀ = ![0, 0]` or `idx₂ = ![2, 2]`) violates both Theorem 3 (`12 < 16`)
and Theorem 4 (`2 < 3`) on `F = diag(2, 2, 1)`, `G = diag(4, 2, 1)`. -/
theorem exists_wangZhang_monotone_not_strictMono_counterexample_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![2, 2, 1] i : ℝ) : 𝕜))
    let G : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![4, 2, 1] i : ℝ) : 𝕜))
    let idx0 : Fin 2 → Fin 3 := fun _ ↦ 0
    let idx2 : Fin 2 → Fin 3 := fun _ ↦ 2
    ∃ (hF : F.PosSemidef) (hG : G.PosSemidef),
      Monotone idx0 ∧ ¬ StrictMono idx0 ∧ Monotone idx2 ∧ ¬ StrictMono idx2 ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx0 t)) *
          hG.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) <
        ∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx0 t))) ∧
      (∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx2 t)) <
        ∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx2 t)) *
          hG.isHermitian.eigenvalues₀ ⟨3 - 1 - t.val, by rw [Fintype.card_fin]; omega⟩) := by
  intro F G idx0 idx2
  have hF : F.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hG : G.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hFG_eq : F * G = diagonal (fun i : Fin 3 ↦ ((![8, 4, 1] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, G, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_cast
  have hF_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hF.isHermitian
  have hG_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hG.isHermitian
  have hFG_eigs : ∀ i : Fin 3,
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm i) =
        ![8, 4, 1] i := fun i ↦ by
    rw [hF.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG
      (diag_isHermitian_ofReal_fin_three _) (congrArg Matrix.charpoly hFG_eq)]
    exact eigenvalues₀_diagonal_fin_three (by norm_num) (by norm_num) _ i
  refine ⟨hF, hG, fun _ _ _ ↦ le_rfl, fun h ↦ (h (show (0 : Fin 2) < 1 by decide)).false,
    fun _ _ _ ↦ le_rfl, fun h ↦ (h (show (0 : Fin 2) < 1 by decide)).false, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, idx0, hF_eigs, hFG_eigs, castLE_fin3_eq, hG_eigs]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.isValue, idx2, hF_eigs, hFG_eigs, rev_sub_fin3_eq, hG_eigs]
    norm_num

/-- **Positive-semidefiniteness sharpness counterexample (`Fin 3`)**: dropping `PosSemidef` violates
both Theorem 3 (on `F₁ = diag(1, 0, -1)`, `G₁ = diag(1, 0, -2)` at `idx = ![0, 2]`, giving `1 < 2`)
and Theorem 4 (even with `G₂ = diag(2, 1, 1)` PSD and `F₂ = diag(-1, -2, -3)`, giving `-5 < -4`). -/
theorem exists_wangZhang_not_posSemidef_counterexample_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![1, 0, -1] i : ℝ) : 𝕜))
    let G₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![1, 0, -2] i : ℝ) : 𝕜))
    let F₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![-1, -2, -3] i : ℝ) : 𝕜))
    let G₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![2, 1, 1] i : ℝ) : 𝕜))
    let idx : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    ∃ (hF₁ : F₁.IsHermitian) (hG₁ : G₁.IsHermitian) (hFG₁ : (F₁ * G₁).IsHermitian)
      (hF₂ : F₂.IsHermitian) (hG₂ : G₂.PosSemidef) (hFG₂ : (F₂ * G₂).IsHermitian),
      ¬ F₁.PosSemidef ∧ ¬ G₁.PosSemidef ∧ ¬ F₂.PosSemidef ∧
      (∑ t : Fin 2, hF₁.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG₁.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) <
        ∑ t : Fin 2, hFG₁.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t))) ∧
      (∑ t : Fin 2, hFG₂.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) <
        ∑ t : Fin 2, hF₂.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG₂.isHermitian.eigenvalues₀ ⟨3 - 1 - t.val, by rw [Fintype.card_fin]; omega⟩) := by
  intro F₁ G₁ F₂ G₂ idx
  have hF₁ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![1, 0, -1]
  have hG₁ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![1, 0, -2]
  have hF₂ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![-1, -2, -3]
  have hG₂ : G₂.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hFG₁_eq : F₁ * G₁ = diagonal (fun i ↦ ((![1, 0, 2] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F₁, G₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hFG₂_eq : F₂ * G₂ = diagonal (fun i ↦ ((![-2, -2, -3] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F₂, G₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hFG₁ : (F₁ * G₁).IsHermitian := hFG₁_eq ▸ diag_isHermitian_ofReal_fin_three _
  have hFG₂ : (F₂ * G₂).IsHermitian := hFG₂_eq ▸ diag_isHermitian_ofReal_fin_three _
  have hF₁_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hF₁
  have hG₁_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hG₁
  have hF₂_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hF₂
  have hG₂_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hG₂.isHermitian
  have hFG₁_eigs := eigs_of_charpoly_diag3 hFG₁ (a := 2) (b := 1) (c := 0)
    (by norm_num) (by norm_num)
    (by rw [hFG₁_eq, charpoly_diagonal, charpoly_diagonal, Fin.prod_univ_three, Fin.prod_univ_three]
        norm_num; simp only [map_ofNat]; ring)
  have hFG₂_eigs := eigs_of_charpoly_diag3 hFG₂ (a := -2) (b := -2) (c := -3)
    (by norm_num) (by norm_num) (congrArg Matrix.charpoly hFG₂_eq)
  have hidx0 : idx 0 = 0 := rfl; have hidx1 : idx 1 = 2 := rfl
  refine ⟨hF₁, hG₁, hFG₁, hF₂, hG₂, hFG₂,
    not_posSemidef_diag_of_neg ![1, 0, -1] 2 (by norm_num),
    not_posSemidef_diag_of_neg ![1, 0, -2] 2 (by norm_num),
    not_posSemidef_diag_of_neg ![-1, -2, -3] 0 (by norm_num), ?_, ?_⟩
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF₁_eigs, hFG₁_eigs, castLE_fin3_eq, hG₁_eigs]
    norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF₂_eigs, hFG₂_eigs, rev_sub_fin3_eq, hG₂_eigs]
    norm_num

end WitnessesFinThree

end Matrix
