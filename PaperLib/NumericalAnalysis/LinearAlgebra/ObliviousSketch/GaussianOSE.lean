module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Topology.MetricSpace.AlmostHomogeneous

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gaussian Oblivious Subspace Embeddings via $\varepsilon$-Net Concentration

This module constructs the canonical scaled Gaussian sketch distribution
`Matrix.scaledGaussianMatrixMeasure s m` on `Matrix (Fin s) (Fin m) ℝ` (entries i.i.d.
$\mathcal{N}(0, 1/s)$) and proves under standard Lean axioms that it is an `(r, ε, δ)`-oblivious
subspace embedding (`Matrix.IsObliviousSubspaceEmbedding`) whenever `1 ≤ r`, `0 < ε < 1`,
`0 < δ < 1 / 10`, and `96 * ε⁻¹ ^ 2 * r * log (r / δ) ≤ s`:

1. **Scaled Gaussian matrix distribution (`Matrix.gaussianScaledMatrix`,
   `Matrix.scaledGaussianMatrixMeasure`)**: defines `(1 / √s) • Matrix.of G`, establishes
   continuity, measurability, probability-measure status, and exact agreement of
   `(gaussianScaledMatrix s m G).toEuclideanLin` with
   `ProbabilityTheory.gaussianProjectionLinearMap`.
2. **Net-to-subspace-embedding bridge (`Matrix.l2_opNorm_sub_one_le_of_net`,
   `Matrix.isNormSubspaceEmbedding_of_l2_opNorm_sub_one_le`,
   `Matrix.exists_unitSphere_quarter_net`)**: proves via the Hermitian spectral theorem for
   `H = Mᵀ * M - 1` that `|‖M u‖² - 1| ≤ ε / 2` on a `(1 / 4)`-net of the Euclidean unit sphere
   `S^{r-1}` implies `‖Mᵀ * M - 1‖ ≤ ε`, which implies `IsNormSubspaceEmbedding`, and extracts a
   `(1 / 4)`-net of cardinality at most `10 ^ r` from `Metric.euclidean_packing_bound`.
3. **Gaussian OSE theorem (`Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure`,
   `Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure_zero`)**: combines the
   chi-squared projection tail bound
   `ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le` with a union
   bound over the `10 ^ r`-point net, plus the `r = 0` base case and a concrete dimension-reducing
   non-vacuity witness (`m = 2`, `r = 1`, `s = 11000`, `ε = 1 / 4`, `δ = 1 / 100`).

## Main declarations

- `Matrix.gaussianScaledMatrix`, `Matrix.gaussianScaledMatrix_def`,
  `Matrix.gaussianScaledMatrix_apply`, `Matrix.continuous_gaussianScaledMatrix`,
  `Matrix.measurable_gaussianScaledMatrix`, `Matrix.gaussianScaledMatrix_toEuclideanLin_eq`,
  `Matrix.scaledGaussianMatrixMeasure`, `Matrix.scaledGaussianMatrixMeasure_def`,
  `Matrix.isProbabilityMeasure_scaledGaussianMatrixMeasure`.
- `Matrix.exists_unitSphere_quarter_net`, `Matrix.l2_opNorm_sub_one_le_of_net`,
  `Matrix.isNormSubspaceEmbedding_of_l2_opNorm_sub_one_le`.
- `Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure_zero`,
  `Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure`,
  `Matrix.exists_scaledGaussian_obliviousSubspaceEmbedding_witness`.

## References

* John M. Mango, Ronald Katende, *Preserving Extreme Singular Values with One Oblivious Sketch*,
  arXiv:2511.12802 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open MeasureTheory Metric Set
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Scaled Gaussian matrix distribution -/

section ScaledGaussianMatrix

/-- Rescale a standard Gaussian array `G : Fin s → Fin m → ℝ` into the sketching matrix
`(1 / √s) • Matrix.of G : Matrix (Fin s) (Fin m) ℝ`. -/
noncomputable def gaussianScaledMatrix (s m : ℕ) (G : Fin s → Fin m → ℝ) :
    Matrix (Fin s) (Fin m) ℝ :=
  (1 / Real.sqrt (s : ℝ)) • Matrix.of G

/-- Definitional expansion of `Matrix.gaussianScaledMatrix`. -/
theorem gaussianScaledMatrix_def (s m : ℕ) (G : Fin s → Fin m → ℝ) :
    gaussianScaledMatrix s m G = (1 / Real.sqrt (s : ℝ)) • Matrix.of G :=
  rfl

/-- Entrywise evaluation of `Matrix.gaussianScaledMatrix`. -/
@[simp, grind =]
theorem gaussianScaledMatrix_apply (s m : ℕ) (G : Fin s → Fin m → ℝ) (i : Fin s) (j : Fin m) :
    gaussianScaledMatrix s m G i j = (1 / Real.sqrt (s : ℝ)) * G i j :=
  rfl

/-- `Matrix.gaussianScaledMatrix s m` is continuous. -/
theorem continuous_gaussianScaledMatrix (s m : ℕ) : Continuous (gaussianScaledMatrix s m) := by
  refine continuous_matrix fun i j ↦ ?_
  exact continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- `Matrix.gaussianScaledMatrix s m` is Borel measurable. -/
theorem measurable_gaussianScaledMatrix (s m : ℕ) : Measurable (gaussianScaledMatrix s m) :=
  (continuous_gaussianScaledMatrix s m).measurable

/-- Action of `(Matrix.gaussianScaledMatrix s m G).toEuclideanLin` coincides with
`ProbabilityTheory.gaussianProjectionLinearMap G`. -/
theorem gaussianScaledMatrix_toEuclideanLin_eq {s m : ℕ} (G : Fin s → Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (gaussianScaledMatrix s m G).toEuclideanLin v =
      ProbabilityTheory.gaussianProjectionLinearMap G v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ProbabilityTheory.gaussianProjectionLinearMap_apply, mul_assoc]

/-- The scaled Gaussian matrix probability measure on `Matrix (Fin s) (Fin m) ℝ` with i.i.d.
$\mathcal{N}(0, 1 / s)$ entries. -/
noncomputable def scaledGaussianMatrixMeasure (s m : ℕ) :
    Measure (Matrix (Fin s) (Fin m) ℝ) :=
  (ProbabilityTheory.jlGaussianMatrixMeasure s m).map (gaussianScaledMatrix s m)

/-- Definitional expansion of `Matrix.scaledGaussianMatrixMeasure`. -/
theorem scaledGaussianMatrixMeasure_def (s m : ℕ) :
    scaledGaussianMatrixMeasure s m =
      (ProbabilityTheory.jlGaussianMatrixMeasure s m).map (gaussianScaledMatrix s m) :=
  rfl

/-- `Matrix.scaledGaussianMatrixMeasure s m` is a probability measure for all `s, m : ℕ`. -/
instance isProbabilityMeasure_scaledGaussianMatrixMeasure (s m : ℕ) :
    IsProbabilityMeasure (scaledGaussianMatrixMeasure s m) := by
  rw [scaledGaussianMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_gaussianScaledMatrix s m).aemeasurable).mpr inferInstance

end ScaledGaussianMatrix

/-! ### 2. Euclidean $\varepsilon$-net and Hermitian Rayleigh operator-norm bound -/

section NetAndRayleigh

/-- Every Euclidean unit sphere `sphere 0 1` in `EuclideanSpace ℝ (Fin r)` admits a finite
`(1 / 4)`-net `N` of cardinality at most `10 ^ r`. -/
theorem exists_unitSphere_quarter_net (r : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin r)),
      N.card ≤ 10 ^ r ∧
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin r), ‖x‖ = 1 → ∃ u ∈ N, ‖x - u‖ < 1 / 4) := by
  have hbdd : ∀ T : Finset (EuclideanSpace ℝ (Fin r)),
      (T : Set (EuclideanSpace ℝ (Fin r))) ⊆ Metric.sphere 0 1 →
      Metric.IsSeparatedBy (1 / 4 : ℝ) (T : Set (EuclideanSpace ℝ (Fin r))) →
      T.card ≤ 10 ^ r := by
    intro T hT hsep
    have hT_ball : (T : Set (EuclideanSpace ℝ (Fin r))) ⊆ Metric.ball 0 (9 / 8 : ℝ) := by
      intro x hx
      have hs : dist x 0 = 1 := Metric.mem_sphere.mp (hT hx)
      rw [Metric.mem_ball, hs]
      norm_num
    have hpack := (Metric.euclidean_packing_bound (0 : EuclideanSpace ℝ (Fin r))
      (by norm_num : (0 : ℝ) < 9 / 8) (by norm_num : (0 : ℝ) < 1 / 4) hT_ball hsep).2
    rw [Set.ncard_coe_finset] at hpack
    have hten : (1 + 2 * (9 / 8 : ℝ) / (1 / 4) : ℝ) = (10 : ℝ) := by norm_num
    rw [hten] at hpack
    exact_mod_cast hpack
  obtain ⟨N, hN_sub, hN_sep, -, hN_cov⟩ := Metric.exists_finset_maximal_isSeparatedBy
    (A := Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (ρ := 1 / 4) (by norm_num)
    ⟨10 ^ r, hbdd⟩
  refine ⟨N, hbdd N hN_sub hN_sep, fun u hu ↦ by simpa [Metric.mem_sphere] using hN_sub hu,
    fun x hx ↦ ?_⟩
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    simpa [Metric.mem_sphere] using hx
  rcases Set.mem_iUnion₂.mp (hN_cov hx_sph) with ⟨u, hu, hxu⟩
  exact ⟨u, hu, by simpa [Metric.mem_ball, dist_eq_norm] using hxu⟩

/-- **Net-to-operator-norm quadratic-form bound**: if `N` is a `(1 / 4)`-net of the unit sphere in
`EuclideanSpace ℝ (Fin r)` and `|‖M u‖ ^ 2 - 1| ≤ ε / 2` for all `u ∈ N` (`0 ≤ ε`), then
`‖Mᵀ * M - 1‖ ≤ ε`. -/
theorem l2_opNorm_sub_one_le_of_net {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℝ)
    {N : Finset (EuclideanSpace ℝ (Fin r))} (hN_unit : ∀ u ∈ N, ‖u‖ = 1)
    (hN_net : ∀ x : EuclideanSpace ℝ (Fin r), ‖x‖ = 1 → ∃ u ∈ N, ‖x - u‖ < 1 / 4)
    {ε : ℝ} (hε : 0 ≤ ε) (hM_net : ∀ u ∈ N, |‖M.toEuclideanLin u‖ ^ 2 - 1| ≤ ε / 2) :
    ‖Mᵀ * M - 1‖ ≤ ε := by
  let H : Matrix (Fin r) (Fin r) ℝ := Mᵀ * M - 1
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [H, Matrix.transpose_mul]
  have heig_le : ∀ i : Fin r, |hH.eigenvalues i| ≤ (1 / 2) * ‖H‖ + ε / 2 := by
    intro i
    let x : EuclideanSpace ℝ (Fin r) := hH.eigenvectorBasis i
    have hx1 : ‖x‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
    have hx_eig : H.toEuclideanLin x = hH.eigenvalues i • x := by
      apply WithLp.ofLp_injective 2
      simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, x] using
        hH.mulVec_eigenvectorBasis i
    have hx_inner : ⟪x, H.toEuclideanLin x⟫_ℝ = hH.eigenvalues i := by
      rw [hx_eig, inner_smul_right, real_inner_self_eq_norm_sq, hx1, one_pow, mul_one]
    obtain ⟨u, huN, hxu⟩ := hN_net x hx1
    have hu1 : ‖u‖ = 1 := hN_unit u huN
    have hsymm : ⟪x, H.toEuclideanLin u⟫_ℝ = ⟪u, H.toEuclideanLin x⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq,
        real_inner_comm]
    have hdiff_eq : ⟪x, H.toEuclideanLin x⟫_ℝ - ⟪u, H.toEuclideanLin u⟫_ℝ =
        ⟪x - u, H.toEuclideanLin (x + u)⟫_ℝ := by
      rw [inner_sub_left, map_add, inner_add_right, inner_add_right, hsymm]
      ring
    have hdiff_bound : |⟪x - u, H.toEuclideanLin (x + u)⟫_ℝ| ≤ (1 / 2) * ‖H‖ := by
      have hcs := abs_real_inner_le_norm (x - u) (H.toEuclideanLin (x + u))
      have hHop : ‖H.toEuclideanLin (x + u)‖ ≤ ‖H‖ * ‖x + u‖ := H.l2_opNorm_mulVec (x + u)
      have hxu_add : ‖x + u‖ ≤ 2 := (norm_add_le x u).trans (by linarith)
      have hmul1 : ‖H.toEuclideanLin (x + u)‖ ≤ ‖H‖ * 2 :=
        hHop.trans (mul_le_mul_of_nonneg_left hxu_add (norm_nonneg H))
      have hmul2 : ‖x - u‖ * ‖H.toEuclideanLin (x + u)‖ ≤ (1 / 4) * (‖H‖ * 2) :=
        mul_le_mul hxu.le hmul1 (norm_nonneg _) (by norm_num)
      exact hcs.trans (hmul2.trans_eq (by ring))
    have hu_inner : ⟪u, H.toEuclideanLin u⟫_ℝ = ‖M.toEuclideanLin u‖ ^ 2 - 1 := by
      have hMinner : ⟪u, (Mᵀ * M).toEuclideanLin u⟫_ℝ = ‖M.toEuclideanLin u‖ ^ 2 := by
        have hq := M.inner_toEuclideanLin_toEuclideanLin 1 u
        simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
          conjTranspose_eq_transpose_of_trivial] at hq
        rw [real_inner_self_eq_norm_sq] at hq
        exact hq.symm
      rw [show H = Mᵀ * M - 1 from rfl, map_sub, LinearMap.sub_apply, inner_sub_right,
        hMinner, show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin u = u by
          simp [toEuclideanLin, toLpLin_one],
        real_inner_self_eq_norm_sq, hu1, one_pow]
    have htri : |hH.eigenvalues i| ≤
        |⟪x - u, H.toEuclideanLin (x + u)⟫_ℝ| + |⟪u, H.toEuclideanLin u⟫_ℝ| := by
      rw [← hx_inner, ← hdiff_eq]
      have h1 : ⟪x, H.toEuclideanLin x⟫_ℝ =
          (⟪x, H.toEuclideanLin x⟫_ℝ - ⟪u, H.toEuclideanLin u⟫_ℝ) +
            ⟪u, H.toEuclideanLin u⟫_ℝ := by ring
      calc |⟪x, H.toEuclideanLin x⟫_ℝ|
          = |(⟪x, H.toEuclideanLin x⟫_ℝ - ⟪u, H.toEuclideanLin u⟫_ℝ) +
              ⟪u, H.toEuclideanLin u⟫_ℝ| := by rw [← h1]
        _ ≤ |⟪x, H.toEuclideanLin x⟫_ℝ - ⟪u, H.toEuclideanLin u⟫_ℝ| +
              |⟪u, H.toEuclideanLin u⟫_ℝ| := abs_add_le _ _
    exact htri.trans (add_le_add hdiff_bound (by rw [hu_inner]; exact hM_net u huN))
  have hnorm_le : ‖hH.eigenvalues‖ ≤ (1 / 2) * ‖H‖ + ε / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using heig_le i
  rw [← hH.l2_opNorm_eq_norm_eigenvalues] at hnorm_le
  linarith

/-- If `U : Matrix (Fin m) (Fin r) ℝ` has orthonormal columns and `‖(S * U)ᵀ * (S * U) - 1‖ ≤ ε`
with `0 ≤ ε < 1`, then `S` is an `ε`-norm subspace embedding for
`LinearMap.range U.toEuclideanLin`. -/
theorem isNormSubspaceEmbedding_of_l2_opNorm_sub_one_le {s m r : ℕ}
    {S : Matrix (Fin s) (Fin m) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hH : ‖(S * U)ᵀ * (S * U) - 1‖ ≤ ε) :
    S.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε := by
  refine ⟨hε0, hε1, ?_⟩
  rintro _ ⟨x, rfl⟩
  let M : Matrix (Fin s) (Fin r) ℝ := S * U
  let H : Matrix (Fin r) (Fin r) ℝ := Mᵀ * M - 1
  have hU_norm : ‖U.toEuclideanLin x‖ = ‖x‖ := by
    have hq := U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial, hU] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  have hcomp : S.toEuclideanLin (U.toEuclideanLin x) = M.toEuclideanLin x := by
    simp only [M, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hMinner : ‖M.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 = ⟪x, H.toEuclideanLin x⟫_ℝ := by
    have hq := M.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      conjTranspose_eq_transpose_of_trivial] at hq
    rw [real_inner_self_eq_norm_sq] at hq
    have h1 : ⟪x, (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by
      simp [toEuclideanLin, toLpLin_one]
    rw [show H = Mᵀ * M - 1 from rfl, map_sub, LinearMap.sub_apply, inner_sub_right, hq, h1]
  have hquad_err : |‖M.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
    rw [hMinner]
    calc |⟪x, H.toEuclideanLin x⟫_ℝ|
        ≤ ‖x‖ * ‖H.toEuclideanLin x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (‖H‖ * ‖x‖) := mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec x) (norm_nonneg x)
      _ = ‖H‖ * ‖x‖ ^ 2 := by ring
      _ ≤ ε * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
  have hsq_bounds : (1 - ε) ^ 2 * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 ∧
      ‖M.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖x‖ ^ 2 := by
    have habs := abs_le.mp hquad_err
    have hlo_sq : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    have hhi_sq : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hlo_sq (sq_nonneg _)).trans (by linarith)
    · exact (by linarith : ‖M.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right hhi_sq (sq_nonneg _))
  rw [hcomp, hU_norm]
  refine ⟨?_, ?_⟩
  · refine (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow]
    exact hsq_bounds.1
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp ?_
    rw [mul_pow]
    exact hsq_bounds.2

end NetAndRayleigh

/-! ### 3. Gaussian oblivious subspace embedding theorem -/

section GaussianOSETheorem

/-- At rank `r = 0`, `Matrix.scaledGaussianMatrixMeasure s m` is an `(0, ε, δ)`-oblivious subspace
embedding for every `s, m : ℕ`, `0 ≤ ε < 1`, and `0 ≤ δ ≤ 1`. -/
theorem isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure_zero (s m : ℕ) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsObliviousSubspaceEmbedding (scaledGaussianMatrixMeasure s m) 0 ε δ := by
  refine ⟨inferInstance, hε0, hε1, hδ0, hδ1, fun W hW ↦ ?_⟩
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
  have huniv :
      {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isNormSubspaceEmbedding_iff,
      hε0, hε1, true_and]
    intro y hy
    rw [hWbot, Submodule.mem_bot] at hy
    simp [hy]
  rw [huniv, probReal_univ]
  linarith

/-- **Gaussian Oblivious Subspace Embedding Theorem**: for `1 ≤ r`, `0 < ε < 1`,
`0 < δ < 1 / 10`, and `96 * ε⁻¹ ^ 2 * r * log (r / δ) ≤ s`, the scaled Gaussian matrix measure
`Matrix.scaledGaussianMatrixMeasure s m` is an `(r, ε, δ)`-oblivious subspace embedding. -/
theorem isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure {s m r : ℕ} (hr : 1 ≤ r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hs : 96 * ε⁻¹ ^ 2 * (r : ℝ) * Real.log ((r : ℝ) / δ) ≤ (s : ℝ)) :
    IsObliviousSubspaceEmbedding (scaledGaussianMatrixMeasure s m) r ε δ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrδ_gt : (10 : ℝ) < (r : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have hlog_pos : 0 < Real.log ((r : ℝ) / δ) := Real.log_pos (by linarith)
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := by
    have hpos : 0 < 96 * ε⁻¹ ^ 2 * (r : ℝ) * Real.log ((r : ℝ) / δ) := by positivity
    exact lt_of_lt_of_le hpos hs
  have hs_ge_one : 1 ≤ s := Nat.succ_le_of_lt (Nat.cast_pos.mp hs_pos_real)
  rw [isObliviousSubspaceEmbedding_iff_orthonormal_cols]
  refine ⟨inferInstance, hε0.le, hε1, hδ0.le, by linarith, fun U hU ↦ ?_⟩
  obtain ⟨N, hN_card, hN_unit, hN_net⟩ := exists_unitSphere_quarter_net r
  let η : ℝ := ε / 2
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η < 1 := by dsimp [η]; linarith
  let badSet : EuclideanSpace ℝ (Fin r) → Set (Fin s → Fin m → ℝ) := fun u ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (U.toEuclideanLin u)‖ ^ 2 <
        (1 - η) * ‖U.toEuclideanLin u‖ ^ 2 ∨
      (1 + η) * ‖U.toEuclideanLin u‖ ^ 2 <
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (U.toEuclideanLin u)‖ ^ 2}
  let badUnion : Set (Fin s → Fin m → ℝ) := ⋃ u ∈ N, badSet u
  let goodSet : Set (Matrix (Fin s) (Fin m) ℝ) :=
    {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε}
  have hgood_meas : MeasurableSet goodSet :=
    measurableSet_setOf_isNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε
  have hsub_bad : (gaussianScaledMatrix s m) ⁻¹' goodSetᶜ ⊆ badUnion := by
    intro G hG
    by_contra hnot
    apply hG
    change (gaussianScaledMatrix s m G).IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε
    have hM_net : ∀ u ∈ N,
        |‖(gaussianScaledMatrix s m G * U).toEuclideanLin u‖ ^ 2 - 1| ≤ ε / 2 := by
      intro u hu
      have hGu : G ∉ badSet u := fun hc ↦ hnot (Set.mem_iUnion₂.mpr ⟨u, hu, hc⟩)
      simp only [badSet, Set.mem_ofPred_eq, not_or, not_lt] at hGu
      have hU_u : ‖U.toEuclideanLin u‖ = 1 := by
        have hq := U.inner_toEuclideanLin_toEuclideanLin 1 u
        simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
          conjTranspose_eq_transpose_of_trivial, hU] at hq
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN_unit u hu, one_pow] at hq
        simpa using (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hq.trans (one_pow 2).symm)
      have hcomp_u : (gaussianScaledMatrix s m G * U).toEuclideanLin u =
          ProbabilityTheory.gaussianProjectionLinearMap G (U.toEuclideanLin u) := by
        rw [← gaussianScaledMatrix_toEuclideanLin_eq G (U.toEuclideanLin u)]
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp_u]
      rw [hU_u, one_pow, mul_one, mul_one] at hGu
      dsimp [η] at hGu
      exact abs_le.mpr ⟨by linarith [hGu.1], by linarith [hGu.2]⟩
    have hH_norm : ‖(gaussianScaledMatrix s m G * U)ᵀ * (gaussianScaledMatrix s m G * U) - 1‖ ≤ ε :=
      l2_opNorm_sub_one_le_of_net (gaussianScaledMatrix s m G * U) hN_unit hN_net hε0.le hM_net
    exact isNormSubspaceEmbedding_of_l2_opNorm_sub_one_le hU hε0.le hε1 hH_norm
  have hbad_prob : (ProbabilityTheory.jlGaussianMatrixMeasure s m).real badUnion ≤ δ := by
    have hcubic : ε ^ 2 / 12 ≤ η ^ 2 / 2 - η ^ 3 / 3 := by
      have hη_eq : η = ε / 2 := rfl
      rw [hη_eq]
      have h1 : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg (sq_nonneg ε) (by linarith)
      linarith
    have hexp_bound : Real.exp (-(s : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) ≤
        ((δ / (r : ℝ)) ^ 4) ^ r := by
      have h1 : -(s : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 ≤ -(s : ℝ) * ε ^ 2 / 24 := by
        nlinarith [hs_pos_real]
      have hs_mul : 96 * (r : ℝ) * Real.log ((r : ℝ) / δ) ≤ (s : ℝ) * ε ^ 2 := by
        have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
        calc 96 * (r : ℝ) * Real.log ((r : ℝ) / δ)
            = (96 * ε⁻¹ ^ 2 * (r : ℝ) * Real.log ((r : ℝ) / δ)) * ε ^ 2 := by
                field_simp [hε0.ne']
          _ ≤ (s : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hs hε_sq_pos.le
      have h2 : -(s : ℝ) * ε ^ 2 / 24 ≤ -(4 * (r : ℝ) * Real.log ((r : ℝ) / δ)) := by linarith
      have h3 : Real.exp (-(4 * (r : ℝ) * Real.log ((r : ℝ) / δ))) = ((δ / (r : ℝ)) ^ 4) ^ r := by
        have hlog_neg : -Real.log ((r : ℝ) / δ) = Real.log (δ / (r : ℝ)) := by
          rw [Real.log_div hr_pos.ne' hδ0.ne', Real.log_div hδ0.ne' hr_pos.ne']
          ring
        have h4 : -(4 * (r : ℝ) * Real.log ((r : ℝ) / δ)) =
            (r : ℝ) * (((4 : ℕ) : ℝ) * Real.log (δ / (r : ℝ))) := by
          rw [show -(4 * (r : ℝ) * Real.log ((r : ℝ) / δ)) =
              4 * (r : ℝ) * (-Real.log ((r : ℝ) / δ)) by ring, hlog_neg]
          norm_num
          ring
        rw [h4, Real.exp_natCast_mul, Real.exp_natCast_mul,
          Real.exp_log (div_pos hδ0 hr_pos)]
      exact (Real.exp_le_exp.mpr (h1.trans h2)).trans_eq h3
    have hbase_le : (10 : ℝ) * (δ / (r : ℝ)) ^ 4 ≤ δ / 100 := by
      have hdiv_le : δ / (r : ℝ) ≤ δ := div_le_self hδ0.le hr1
      have hpow4 : (δ / (r : ℝ)) ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ (by positivity) hdiv_le 4
      have hδ_cube : δ ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0.le hδ1.le 3
      calc (10 : ℝ) * (δ / (r : ℝ)) ^ 4
          ≤ 10 * δ ^ 4 := by gcongr
        _ = (10 * δ ^ 3) * δ := by ring
        _ ≤ (10 * (1 / 10 : ℝ) ^ 3) * δ := by gcongr
        _ = δ / 100 := by norm_num; ring
    have hpow_r_le : (10 * (δ / (r : ℝ)) ^ 4) ^ r ≤ δ / 100 := by
      have hle1 : (10 : ℝ) * (δ / (r : ℝ)) ^ 4 ≤ 1 := by linarith
      calc (10 * (δ / (r : ℝ)) ^ 4) ^ r
          ≤ (10 * (δ / (r : ℝ)) ^ 4) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 hr
        _ = 10 * (δ / (r : ℝ)) ^ 4 := pow_one _
        _ ≤ δ / 100 := hbase_le
    calc (ProbabilityTheory.jlGaussianMatrixMeasure s m).real badUnion
        ≤ ∑ u ∈ N, (ProbabilityTheory.jlGaussianMatrixMeasure s m).real (badSet u) :=
          measureReal_biUnion_finset_le N badSet
      _ ≤ ∑ _u ∈ N, (2 * Real.exp (-(s : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) :=
          Finset.sum_le_sum fun u _ ↦
            ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
              hs_ge_one hη0 hη1 (U.toEuclideanLin u)
      _ = (N.card : ℝ) * (2 * Real.exp (-(s : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((10 ^ r : ℕ) : ℝ) * (2 * ((δ / (r : ℝ)) ^ 4) ^ r) := by
          gcongr
      _ = 2 * (10 * (δ / (r : ℝ)) ^ 4) ^ r := by
          push_cast
          rw [mul_pow]
          ring
      _ ≤ 2 * (δ / 100) := by gcongr
      _ ≤ δ := by linarith
  have hcompl : (scaledGaussianMatrixMeasure s m).real goodSetᶜ ≤ δ := by
    rw [scaledGaussianMatrixMeasure_def, measureReal_def,
      Measure.map_apply (measurable_gaussianScaledMatrix s m) hgood_meas.compl]
    have hprob_mono : (ProbabilityTheory.jlGaussianMatrixMeasure s m)
        ((gaussianScaledMatrix s m) ⁻¹' goodSetᶜ) ≤
        (ProbabilityTheory.jlGaussianMatrixMeasure s m) badUnion :=
      measure_mono hsub_bad
    have hreal_mono :
        ((ProbabilityTheory.jlGaussianMatrixMeasure s m)
          ((gaussianScaledMatrix s m) ⁻¹' goodSetᶜ)).toReal ≤
        ((ProbabilityTheory.jlGaussianMatrixMeasure s m) badUnion).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hprob_mono
    exact hreal_mono.trans hbad_prob
  have hprob_good : 1 - δ ≤ (scaledGaussianMatrixMeasure s m).real goodSet := by
    have hcomp_eq : (scaledGaussianMatrixMeasure s m).real goodSetᶜ =
        1 - (scaledGaussianMatrixMeasure s m).real goodSet := by
      rw [measureReal_compl hgood_meas, probReal_univ]
    linarith
  exact hprob_good

/-- Concrete dimension-reducing witness for
`isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure` with `m = 2`, `r = 1`, `s = 11000`,
`ε = 1 / 4`, and `δ = 1 / 100`. -/
theorem exists_scaledGaussian_obliviousSubspaceEmbedding_witness :
    IsObliviousSubspaceEmbedding (scaledGaussianMatrixMeasure 11000 2) 1 (1 / 4) (1 / 100) := by
  refine isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hexp : (100 : ℝ) < Real.exp 7 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ (Real.exp 1) ^ (7 : ℕ) := by gcongr
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hlog : Real.log ((1 : ℕ) / (1 / 100 : ℝ)) < 7 := by
    have h100 : ((1 : ℕ) : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
    rw [h100]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  norm_num
  linarith

end GaussianOSETheorem

end Matrix
