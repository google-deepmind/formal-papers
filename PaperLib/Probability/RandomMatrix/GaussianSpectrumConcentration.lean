module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Probability.Distributions.ChiMeanBounds
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.GordonMinMax
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Minimum Singular Values and Two-Sided Spectrum Concentration of Gaussian Matrices

Lipschitz continuity, Bochner integrability, and Gordon's expected minimum singular-value lower
bound `√d - √m ≤ 𝔼[σ_min(G)]` for standard real Gaussian matrices `stdGaussianMatrix d m`,
together with one-sided (`<` and `≤`) and two-sided (`Icc` and `Ioo`) non-asymptotic singular-value
concentration inequalities for standard and `(√m)⁻¹`-scaled real Gaussian matrices, plus scalar
(`1 × 1`) non-vacuity and zero-row (`d = 0`) boundary witnesses.

## Main declarations

* `ProbabilityTheory.lipschitzWith_minSingularValue`,
  `ProbabilityTheory.integrable_minSingularValue_stdGaussianMatrix`,
  `ProbabilityTheory.integral_minSingularValue_stdGaussianMatrix_ge`: `1`-Lipschitz continuity,
  Bochner integrability, and Gordon's expected minimum singular-value lower bound.
* `ProbabilityTheory.measureReal_opNorm_stdGaussianMatrix_gt_le`,
  `ProbabilityTheory.measureReal_opNorm_stdGaussianMatrix_ge_le`,
  `ProbabilityTheory.measureReal_minSingularValue_stdGaussianMatrix_lt_le`,
  `ProbabilityTheory.measureReal_minSingularValue_stdGaussianMatrix_le_le`,
  `ProbabilityTheory.measureReal_minSingularValue_lt_or_opNorm_gt_stdGaussianMatrix_le`,
  `ProbabilityTheory.measureReal_minSingularValue_le_or_opNorm_ge_stdGaussianMatrix_le`,
  `ProbabilityTheory.le_measureReal_singularValues_stdGaussianMatrix_Icc`,
  `ProbabilityTheory.le_measureReal_singularValues_stdGaussianMatrix_Ioo`: one-sided and two-sided
  singular-value concentration for `stdGaussianMatrix`.
* `ProbabilityTheory.measureReal_opNorm_scaledGaussianMatrix_invSqrt_gt_le`,
  `ProbabilityTheory.measureReal_opNorm_scaledGaussianMatrix_ge_le`,
  `ProbabilityTheory.measureReal_minSingularValue_scaledGaussianMatrix_lt_le`,
  `ProbabilityTheory.measureReal_minSingularValue_scaledGaussianMatrix_le_le`,
  `ProbabilityTheory.measureReal_minSingularValue_lt_or_opNorm_gt_scaledGaussianMatrix_le`,
  `ProbabilityTheory.measureReal_minSingularValue_le_or_opNorm_ge_scaledGaussianMatrix_le`,
  `ProbabilityTheory.le_measureReal_singularValues_scaledGaussianMatrix_Icc`,
  `ProbabilityTheory.le_measureReal_singularValues_scaledGaussianMatrix_Ioo`: one-sided and
  two-sided singular-value concentration for `(√m)⁻¹`-scaled real Gaussian matrices.
* `ProbabilityTheory.integral_minSingularValue_stdGaussianMatrix_one_one`,
  `ProbabilityTheory.exists_stdGaussianMatrix_one_one_concentration_witness`,
  `ProbabilityTheory.stdGaussianMatrix_zero_rows_spectrum_witness`: `1 × 1` and `d = 0` witnesses.

## References

* Rajarshi Saha, Varun Srivastava, Mert Pilanci, *Matrix Compression via Randomized Low Rank and
  Low Precision Factorization*, arXiv:2310.11028 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped Topology ENNReal NNReal Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gordon's expected minimum singular value lower bound -/

section GordonMinSingularValue

private lemma minSingularValue_eq_zero_of_lt {d m : ℕ} (hdm : d < m)
    (G : Matrix (Fin d) (Fin m) ℝ) : G.minSingularValue = 0 := by
  rw [Matrix.minSingularValue_def]
  exact G.toEuclideanLin.singularValues_of_finrank_le_right (by simp; omega)

/-- `Matrix.minSingularValue` is `1`-Lipschitz with respect to the Euclidean (Frobenius) metric
on `EuclideanSpace ℝ (Fin d × Fin m)`. -/
theorem lipschitzWith_minSingularValue (d m : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
      (Matrix.of fun i j ↦ x.ofLp (i, j)).minSingularValue) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [Matrix.minSingularValue_of_isEmpty]
  by_cases hdm : d < m; · simp [minSingularValue_eq_zero_of_lt hdm]
  have hmd : m ≤ d := Nat.not_lt.mp hdm
  set A : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  set B : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  refine (abs_le_of_sq_le_sq' ?_ dist_nonneg).2; rw [sq_abs]
  open scoped Matrix.Norms.Frobenius in
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B
    (k := min (Fintype.card (Fin m)) (Fintype.card (Fin d)))
  have hfrob : ‖A - B‖ ^ 2 = dist x y ^ 2 := by
    have h1 : ‖A - B‖ = √(∑ i : Fin d, ∑ j : Fin m, ‖(A - B) i j‖ ^ (2 : ℝ)) :=
      (Matrix.frobenius_norm_def (A - B)).trans (Real.sqrt_eq_rpow _).symm
    simp_rw [Real.rpow_two] at h1
    rw [h1, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [A, B, sq_abs]
  let i₀ : Fin (min (Fintype.card (Fin m)) (Fintype.card (Fin d))) := ⟨m - 1, by simp; omega⟩
  have hterm := Finset.single_le_sum (f := fun i : Fin (min (Fintype.card (Fin m))
      (Fintype.card (Fin d))) ↦
    ((Matrix.toEuclideanLin A).singularValues (i : ℕ) -
      (Matrix.toEuclideanLin B).singularValues (i : ℕ)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  simp only [Matrix.minSingularValue_def, Fintype.card_fin]
  exact hterm.trans (hhw.trans_eq hfrob)

private lemma opNorm_toEuclideanLin_le_sum_abs {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin d, ∑ j : Fin m, |G i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖G.toEuclideanLin.toContinuousLinearMap v‖ =
          Real.sqrt (∑ i : Fin d, |(G *ᵥ v.ofLp) i| ^ 2) := by
        change ‖G.toEuclideanLin v‖ = _; rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ i : Fin d, |(G *ᵥ v.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin d, ∑ j : Fin m, |G i j| * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]; refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _)
    _ = (∑ i : Fin d, ∑ j : Fin m, |G i j|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma integrable_sum_abs_stdGaussianMatrix (d m : ℕ) :
    Integrable (fun G : Matrix (Fin d) (Fin m) ℝ ↦ ∑ i : Fin d, ∑ j : Fin m, |G i j|)
      (stdGaussianMatrix d m) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
    simpa [stdGaussianMatrix_def] using
      (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin d) (Fin m) ℝ) 1 1 i j 1).integrable
        le_rfl |>.abs

private lemma continuous_minSingularValue (d m : ℕ) :
    Continuous (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue) := by
  rw [show (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue) =
      (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
        (Matrix.of fun i j ↦ x.ofLp (i, j)).minSingularValue) ∘
        fun G : Matrix (Fin d) (Fin m) ℝ ↦ WithLp.toLp 2 (fun p : Fin d × Fin m ↦ G p.1 p.2) from
      funext fun G ↦ by congr 1]
  exact (lipschitzWith_minSingularValue d m).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      (continuous_apply _).comp (continuous_apply _)))

private lemma continuous_opNorm_toEuclideanLin (d m : ℕ) :
    Continuous (fun G : Matrix (Fin d) (Fin m) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  let φ : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma integrable_opNorm_stdGaussianMatrix (d m : ℕ) :
    Integrable (fun G : Matrix (Fin d) (Fin m) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖)
      (stdGaussianMatrix d m) :=
  (integrable_sum_abs_stdGaussianMatrix d m).mono'
    (continuous_opNorm_toEuclideanLin d m).aestronglyMeasurable (ae_of_all _ fun G ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact opNorm_toEuclideanLin_le_sum_abs G)

/-- `G ↦ G.minSingularValue` is Bochner integrable under `stdGaussianMatrix d m`. -/
theorem integrable_minSingularValue_stdGaussianMatrix (d m : ℕ) :
    Integrable (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue) (stdGaussianMatrix d m) :=
  (integrable_sum_abs_stdGaussianMatrix d m).mono'
    (continuous_minSingularValue d m).aestronglyMeasurable (ae_of_all _ fun G ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg G.minSingularValue_nonneg]
      open scoped Matrix.Norms.L2Operator in
      exact G.minSingularValue_le_opNorm.trans (opNorm_toEuclideanLin_le_sum_abs G))

private lemma exists_nonempty_finset_isCover_sphere {d : ℕ} (hd : 0 < d) {η : ℝ≥0} (hη : 0 < η) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)),
      (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) U ∧ U.Nonempty := by
  classical
  obtain ⟨U, hsub, hcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη.ne'
  obtain ⟨u, hu, _⟩ := hcov.exists_norm_sub_le
    (by simp : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Metric.sphere 0 1)
  exact ⟨U, hsub, hcov, ⟨u, hu⟩⟩

private lemma one_sub_mul_norm_le_sup'_inner {d : ℕ} {η : ℝ≥0}
    {U : Finset (EuclideanSpace ℝ (Fin d))} [Nonempty ↥U]
    (hU_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) U)
    (y : EuclideanSpace ℝ (Fin d)) :
    (1 - (η : ℝ)) * ‖y‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : ↥U ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫) := by
  by_cases hy : y = 0
  · subst hy; obtain ⟨u₀⟩ := ‹Nonempty ↥U›
    exact (by simp : (1 - (η : ℝ)) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤
        inner ℝ (u₀ : EuclideanSpace ℝ (Fin d)) 0).trans
      (Finset.le_sup' (f := fun u : ↥U ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), 0⟫) (Finset.mem_univ u₀))
  · let w : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
    obtain ⟨u, hu, hwu⟩ := hU_cov.exists_norm_sub_le
      (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hy))
    have hwy : ⟪w, y⟫ = ‖y‖ := by
      dsimp only [w]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hy]
    have hdiff : ⟪w, y⟫ - ⟪u, y⟫ ≤ (η : ℝ) * ‖y‖ := by
      rw [← inner_sub_left]
      exact (real_inner_le_norm (w - u) y).trans (mul_le_mul_of_nonneg_right hwu (norm_nonneg y))
    have hle := Finset.le_sup'
      (f := fun u' : ↥U ↦ ⟪(u' : EuclideanSpace ℝ (Fin d)), y⟫) (Finset.mem_univ (⟨u, hu⟩ : ↥U))
    dsimp only at hle; linarith

private def netMinMax {d m : ℕ} (U : Finset (EuclideanSpace ℝ (Fin d))) [Nonempty ↥U]
    (V : Finset (EuclideanSpace ℝ (Fin m))) [Nonempty ↥V] (G : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun v : ↥V ↦
    Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦
      ⟪(u : EuclideanSpace ℝ (Fin d)), G.toEuclideanLin (v : EuclideanSpace ℝ (Fin m))⟫

private lemma inf'_sup'_inner_le_minSingularValue_add {d m : ℕ} (hm : 1 ≤ m) {η : ℝ≥0}
    {U : Finset (EuclideanSpace ℝ (Fin d))} [Nonempty ↥U]
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    {V : Finset (EuclideanSpace ℝ (Fin m))} [Nonempty ↥V]
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) V)
    (G : Matrix (Fin d) (Fin m) ℝ) :
    netMinMax U V G ≤ G.minSingularValue + (η : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
  let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨m - 1, by rw [finrank_euclideanSpace]; simp; omega⟩
  let v₀ : EuclideanSpace ℝ (Fin m) := G.toEuclideanLin.rightSingularBasis k₀
  obtain ⟨v₁, hv₁, hv_dist⟩ := hV_cov.exists_norm_sub_le
    (mem_sphere_zero_iff_norm.mpr (G.toEuclideanLin.rightSingularBasis.norm_eq_one k₀))
  rw [norm_sub_rev] at hv_dist
  have hGv₁ : ‖G.toEuclideanLin v₁‖ ≤
      G.minSingularValue + (η : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
    calc ‖G.toEuclideanLin v₁‖ = ‖G.toEuclideanLin v₀ + G.toEuclideanLin (v₁ - v₀)‖ := by
          rw [← map_add, add_sub_cancel]
      _ ≤ ‖G.toEuclideanLin v₀‖ + ‖G.toEuclideanLin (v₁ - v₀)‖ := norm_add_le _ _
      _ ≤ G.minSingularValue + ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖v₁ - v₀‖ := by
          rw [G.toEuclideanLin.norm_apply_rightSingularBasis k₀, Matrix.minSingularValue_def]
          simp only [Fintype.card_fin, k₀]; gcongr
          change ‖G.toEuclideanLin.toContinuousLinearMap (v₁ - v₀)‖ ≤ _
          exact G.toEuclideanLin.toContinuousLinearMap.le_opNorm (v₁ - v₀)
      _ ≤ G.minSingularValue + ‖G.toEuclideanLin.toContinuousLinearMap‖ * (η : ℝ) := by gcongr
      _ = G.minSingularValue + (η : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ := by ring
  exact (Finset.inf'_le (f := fun v : ↥V ↦ Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦
      ⟪(u : EuclideanSpace ℝ (Fin d)), G.toEuclideanLin (v : EuclideanSpace ℝ (Fin m))⟫)
    (Finset.mem_univ (⟨v₁, hv₁⟩ : ↥V))).trans ((Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
      (real_inner_le_norm _ _).trans_eq (by
        rw [mem_sphere_zero_iff_norm.mp (hU_sub u.property), one_mul])).trans hGv₁)

private lemma finset_sup'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) : s.sup' hs (fun x ↦ f x + c) = s.sup' hs f + c := by
  refine le_antisymm (Finset.sup'_le hs _ fun x hx ↦ by linarith [Finset.le_sup' f hx]) ?_
  linarith [Finset.sup'_le hs (f := f) (a := s.sup' hs (fun x ↦ f x + c) - c) fun x hx ↦ by
    linarith [Finset.le_sup' (fun x ↦ f x + c) hx]]

private lemma finset_inf'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) : s.inf' hs (fun x ↦ f x + c) = s.inf' hs f + c := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun x hx ↦ by linarith [Finset.inf'_le f hx])
  linarith [Finset.le_inf' hs (f := f) (a := s.inf' hs (fun x ↦ f x + c) - c) fun x hx ↦ by
    linarith [Finset.inf'_le (fun x ↦ f x + c) hx]]

private lemma integrable_and_integral_norm_toLp_comp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d : ℕ) (h : Ω → Fin d → ℝ)
    (hmp : MeasurePreserving h μ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) :
    Integrable (fun z : Ω ↦ ‖(WithLp.toLp 2 (h z) : EuclideanSpace ℝ (Fin d))‖) μ ∧
      ∫ z : Ω, ‖(WithLp.toLp 2 (h z) : EuclideanSpace ℝ (Fin d))‖ ∂μ = ∫ x, x ∂chiMeasure d 1 := by
  have hcont : Continuous (fun g : Fin d → ℝ ↦ ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hid : Integrable (fun x : ℝ ↦ x) (chiMeasure d 1) := by
    simpa using integrable_pow_chiMeasure d 1 1
  have hmap := map_norm_pi_gaussianReal (ι := Fin d) one_ne_zero
  have hint_pi : Integrable (fun g : Fin d → ℝ ↦ ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    (integrable_map_measure (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (g := fun x : ℝ ↦ x)
      continuous_id.aestronglyMeasurable hcont.measurable.aemeasurable).mp
        (by rw [hmap]; simpa using hid)
  refine ⟨(hmp.integrable_comp hcont.aestronglyMeasurable).mpr hint_pi, ?_⟩
  have h1 := integral_map (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
    hcont.measurable.aemeasurable continuous_id.aestronglyMeasurable
  have h2 := integral_map (μ := μ) hmp.measurable.aemeasurable hcont.aestronglyMeasurable
  simp only [id_eq] at h1; rw [hmap] at h1; rw [hmp.map_eq, ← h1] at h2; simpa using h2.symm

private lemma gordon_net_ab_props {d m : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin d))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU : ∀ u : ↥U, ‖u.val‖ = 1) (hV : ∀ v : ↥V, ‖v.val‖ = 1) :
    let A : ↥U → ↥V → (Fin d × Fin m) ⊕ Unit → ℝ :=
      fun u v ↦ Sum.elim (fun p ↦ u.val.ofLp p.1 * v.val.ofLp p.2) (fun _ ↦ 1)
    let B : ↥U → ↥V → Fin d ⊕ Fin m → ℝ :=
      fun u v ↦ Sum.elim (fun i ↦ u.val.ofLp i) (fun j ↦ v.val.ofLp j)
    (∀ u v, ∑ a, A u v a ^ 2 = ∑ b, B u v b ^ 2) ∧
      (∀ u v u' v', ∑ a, (A u v a - A u' v' a) ^ 2 ≤ ∑ b, (B u v b - B u' v' b) ^ 2) ∧
      (∀ u u' v, ∑ a, (A u v a - A u' v a) ^ 2 = ∑ b, (B u v b - B u' v b) ^ 2) := by
  intro A B
  have hu_sq (u : ↥U) : ∑ i : Fin d, u.val.ofLp i ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq, hU u] using (EuclideanSpace.real_norm_sq_eq u.val).symm
  have hv_sq (v : ↥V) : ∑ j : Fin m, v.val.ofLp j ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq, hV v] using (EuclideanSpace.real_norm_sq_eq v.val).symm
  have hu_in (u u' : ↥U) : ∑ i : Fin d, u.val.ofLp i * u'.val.ofLp i = ⟪u.val, u'.val⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hv_in (v v' : ↥V) : ∑ j : Fin m, v.val.ofLp j * v'.val.ofLp j = ⟪v.val, v'.val⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hsumA (u : ↥U) (v : ↥V) (u' : ↥U) (v' : ↥V) :
      ∑ a, (A u v a - A u' v' a) ^ 2 = 2 - 2 * ⟪u.val, u'.val⟫ * ⟪v.val, v'.val⟫ := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [A, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    simp_rw [show ∀ i j, (u.val.ofLp i * v.val.ofLp j - u'.val.ofLp i * v'.val.ofLp j) ^ 2 =
        u.val.ofLp i ^ 2 * v.val.ofLp j ^ 2 + u'.val.ofLp i ^ 2 * v'.val.ofLp j ^ 2 -
          2 * ((u.val.ofLp i * u'.val.ofLp i) *
              (v.val.ofLp j * v'.val.ofLp j)) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hu_sq, hv_sq, hu_in, hv_in]; ring
  have hsumB (u : ↥U) (v : ↥V) (u' : ↥U) (v' : ↥V) :
      ∑ b, (B u v b - B u' v' b) ^ 2 = 4 - 2 * ⟪u.val, u'.val⟫ - 2 * ⟪v.val, v'.val⟫ := by
    rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hu_sq, hv_sq, hu_in, hv_in]; ring
  refine ⟨fun u v ↦ ?_, fun u v u' v' ↦ ?_, fun u u' v ↦ ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, one_pow]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hu_sq u, hv_sq v]; norm_num
  · rw [hsumA, hsumB]
    nlinarith [(real_inner_le_norm u.val u'.val).trans_eq (by rw [hU u, hU u', mul_one]),
      (real_inner_le_norm v.val v'.val).trans_eq (by rw [hV v, hV v', mul_one])]
  · rw [hsumA, hsumB, real_inner_self_eq_norm_sq, hV v]; ring

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have heval (a : ι) :
      Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
      (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (heval a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma integrable_inf_sup_linear_pi_gaussianReal {U V ι : Type*}
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [Fintype ι] (C : U → V → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun v : V ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ a : ι, C u v a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  have hcont : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun v : V ↦
      Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ a : ι, C u v a * x a) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun v _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun v _ ↦ integrable_finsetSum Finset.univ fun u _ ↦
      integrable_abs_linear_pi_gaussianReal (C u v)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun v : V ↦ Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ a : ι, C u v a * x a)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : U ↦ ∑ a : ι, C u v₀ a * x a)
  rw [Real.norm_eq_abs, hv₀.trans hu₀]
  exact (Finset.single_le_sum (f := fun u : U ↦ |∑ a : ι, C u v₀ a * x a|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ u₀)).trans (Finset.single_le_sum
      (f := fun v : V ↦ ∑ u : U, |∑ a : ι, C u v a * x a|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v₀))

/-- **Gordon's expected minimum singular value lower bound.** For a `d × m` standard real
Gaussian matrix `G` with `1 ≤ m ≤ d`, `√d - √m ≤ 𝔼[σ_min(G)]`. -/
theorem integral_minSingularValue_stdGaussianMatrix_ge {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    Real.sqrt d - Real.sqrt m ≤ ∫ G, G.minSingularValue ∂(stdGaussianMatrix d m) := by
  classical
  have hd : 0 < d := by omega
  have hm0 : 0 < m := by omega
  let C : ℝ := (∫ x, x ∂chiMeasure d 1) +
    (∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix d m))
  have hC_nonneg : 0 ≤ C := add_nonneg (integral_id_chiMeasure_nonneg d 1)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hnet (η : ℝ≥0) (hη : 0 < η) :
      (1 - (η : ℝ)) * (∫ x, x ∂chiMeasure d 1) - (∫ x, x ∂chiMeasure m 1) ≤
        (∫ G, G.minSingularValue ∂(stdGaussianMatrix d m)) +
          (η : ℝ) * (∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix d m)) := by
    obtain ⟨U, hU_sub, hU_cov, hU_ne⟩ := exists_nonempty_finset_isCover_sphere hd hη
    obtain ⟨V, hV_sub, hV_cov, hV_ne⟩ := exists_nonempty_finset_isCover_sphere hm0 hη
    have : Nonempty ↥U := hU_ne.coe_sort; have : Nonempty ↥V := hV_ne.coe_sort
    obtain ⟨hdiag, hcomp, heq⟩ := gordon_net_ab_props
      (fun u : ↥U ↦ mem_sphere_zero_iff_norm.mp (hU_sub u.property))
      (fun v : ↥V ↦ mem_sphere_zero_iff_norm.mp (hV_sub v.property))
    let A : ↥U → ↥V → (Fin d × Fin m) ⊕ Unit → ℝ :=
      fun u v ↦ Sum.elim (fun p ↦ u.val.ofLp p.1 * v.val.ofLp p.2) (fun _ ↦ 1)
    let B : ↥U → ↥V → Fin d ⊕ Fin m → ℝ :=
      fun u v ↦ Sum.elim (fun i ↦ u.val.ofLp i) (fun j ↦ v.val.ofLp j)
    have hGord := integral_inf'_sup'_ge_of_gordon_pi_gaussianReal
      (fun v u ↦ A u v) (fun v u ↦ B u v) (fun v u ↦ hdiag u v)
      (fun v u₁ u₂ ↦ (heq u₁ u₂ v).ge) (fun v₁ v₂ u₁ u₂ _ ↦ hcomp u₁ v₁ u₂ v₂)
    set μA := Measure.pi fun _ : (Fin d × Fin m) ⊕ Unit ↦ gaussianReal 0 1
    set μB := Measure.pi fun _ : Fin d ⊕ Fin m ↦ gaussianReal 0 1
    let gMat : ((Fin d × Fin m) ⊕ Unit → ℝ) → Matrix (Fin d) (Fin m) ℝ :=
      fun z i j ↦ z (Sum.inl (i, j))
    let gUnit : ((Fin d × Fin m) ⊕ Unit → ℝ) → ℝ := fun z ↦ z (Sum.inr ())
    let hLeft : (Fin d ⊕ Fin m → ℝ) → Fin d → ℝ := fun z i ↦ z (Sum.inl i)
    let hRight : (Fin d ⊕ Fin m → ℝ) → Fin m → ℝ := fun z j ↦ z (Sum.inr j)
    have hcont : Continuous (netMinMax U V) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun v _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ ↦ continuous_const.inner ?_
      rw [show (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.toEuclideanLin v.val) =
          fun G ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin m, G i j * v.val.ofLp j) from
          funext fun G ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
    have hint : Integrable (netMinMax U V) (stdGaussianMatrix d m) :=
      (integrable_opNorm_stdGaussianMatrix d m).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun G ↦ by
          obtain ⟨v₁, _, hv₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun v : ↥V ↦ Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦ ⟪u.val,
              G.toEuclideanLin v.val⟫)
          obtain ⟨u₁, _, hu₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun u : ↥U ↦ ⟪u.val, G.toEuclideanLin v₁.val⟫)
          rw [Real.norm_eq_abs, show netMinMax U V G = ⟪u₁.val, G.toEuclideanLin v₁.val⟫ from
            hv₁.trans hu₁]
          calc |⟪u₁.val, G.toEuclideanLin v₁.val⟫| ≤ ‖u₁.val‖ * ‖G.toEuclideanLin v₁.val‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖G.toEuclideanLin.toContinuousLinearMap v₁.val‖ := by
                rw [mem_sphere_zero_iff_norm.mp (hU_sub u₁.property), one_mul]; rfl
            _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖v₁.val‖ :=
                G.toEuclideanLin.toContinuousLinearMap.le_opNorm v₁.val
            _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
                rw [mem_sphere_zero_iff_norm.mp (hV_sub v₁.property), mul_one])
    have hfNet_le : ∫ G, netMinMax U V G ∂(stdGaussianMatrix d m) ≤
        (∫ G, G.minSingularValue ∂(stdGaussianMatrix d m)) +
          (η : ℝ) * (∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix d m)) := by
      rw [← integral_const_mul, ← integral_add (integrable_minSingularValue_stdGaussianMatrix d m)
        ((integrable_opNorm_stdGaussianMatrix d m).const_mul _)]
      exact integral_mono hint ((integrable_minSingularValue_stdGaussianMatrix d m).add
        ((integrable_opNorm_stdGaussianMatrix d m).const_mul _))
        (inf'_sup'_inner_le_minSingularValue_add hm hU_sub hV_cov)
    have hA_split (z : (Fin d × Fin m) ⊕ Unit → ℝ) :
        (Finset.univ.inf' Finset.univ_nonempty fun v : ↥V ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦ ∑ a, A u v a * z a) =
          netMinMax U V (gMat z) + gUnit z := by
      have hterm (u : ↥U) (v : ↥V) : ∑ a, A u v a * z a =
          ⟪u.val, (gMat z).toEuclideanLin v.val⟫ + gUnit z := by
        rw [Fintype.sum_sum_type, PiLp.inner_apply, Fintype.sum_prod_type]
        simp only [A, gUnit, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
          Finset.sum_singleton, one_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          RCLike.inner_apply, conj_trivial]
        refine congrArg (· + z (Sum.inr ())) (Finset.sum_congr rfl fun i _ ↦ ?_)
        dsimp only [gMat]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, finset_sup'_add_const, finset_inf'_add_const]; rfl
    have hmp_gMat : MeasurePreserving gMat μA (stdGaussianMatrix d m) :=
      (measurePreserving_of_pi_stdGaussianMatrix d m).comp (measurePreserving_fst.comp
        (measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1))
    have hgUnit_mp := measurePreserving_eval
      (fun _ : (Fin d × Fin m) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
    have hA_int_eq : (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun v : ↥V ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦ ∑ a, A u v a * g a) ∂μA) =
        ∫ G, netMinMax U V G ∂(stdGaussianMatrix d m) := by
      have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      simp_rw [hA_split]; rw [integral_add (f := fun g ↦ netMinMax U V (gMat g)) (g := gUnit)
        ((hmp_gMat.integrable_comp hcont.aestronglyMeasurable).mpr hint)
        ((hgUnit_mp.integrable_comp hid_int.aestronglyMeasurable).mpr hid_int)]
      have h1 := integral_map (μ := μA) hgUnit_mp.measurable.aemeasurable
        continuous_id.aestronglyMeasurable
      have h2 := integral_map (μ := μA) hmp_gMat.measurable.aemeasurable hcont.aestronglyMeasurable
      rw [hgUnit_mp.map_eq] at h1; simp only [id_eq, integral_id_gaussianReal] at h1
      rw [hmp_gMat.map_eq] at h2
      change (∫ g, netMinMax U V (gMat g) ∂μA) + (∫ g, gUnit g ∂μA) =
        ∫ G, netMinMax U V G ∂(stdGaussianMatrix d m)
      rw [← h2, show ∫ g, gUnit g ∂μA = 0 from by simpa using h1.symm, add_zero]
    have hB_low : (1 - (η : ℝ)) * (∫ x, x ∂chiMeasure d 1) - (∫ x, x ∂chiMeasure m 1) ≤
        ∫ z, (Finset.univ.inf' Finset.univ_nonempty fun v : ↥V ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : ↥U ↦ ∑ b, B u v b * z b) ∂μB := by
      obtain ⟨hL_int, hL_eq⟩ := integrable_and_integral_norm_toLp_comp μB d hLeft
        (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1))
      obtain ⟨hR_int, hR_eq⟩ := integrable_and_integral_norm_toLp_comp μB m hRight
        (measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1))
      rw [← hL_eq, ← hR_eq, ← integral_const_mul, ← integral_sub (hL_int.const_mul _) hR_int]
      refine integral_mono ((hL_int.const_mul _).sub hR_int)
        (integrable_inf_sup_linear_pi_gaussianReal B) fun z ↦ ?_
      have hterm (u : ↥U) (v : ↥V) : ∑ b, B u v b * z b =
          ⟪u.val, WithLp.toLp 2 (hLeft z)⟫ + ⟪v.val, WithLp.toLp 2 (hRight z)⟫ := by
        rw [Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]; exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by
            simp [B, hLeft, RCLike.inner_apply, conj_trivial, mul_comm])
          (Finset.sum_congr rfl fun j _ ↦ by
            simp [B, hRight, RCLike.inner_apply, conj_trivial, mul_comm])
      have hinf_ge : -‖(WithLp.toLp 2 (hRight z) : EuclideanSpace ℝ (Fin m))‖ ≤
          Finset.univ.inf' Finset.univ_nonempty fun v : ↥V ↦ ⟪v.val, WithLp.toLp 2 (hRight z)⟫ :=
        Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ by
          have h1 := (abs_le.mp (abs_real_inner_le_norm v.val (WithLp.toLp 2 (hRight z)))).1
          rwa [mem_sphere_zero_iff_norm.mp (hV_sub v.property), one_mul] at h1
      have hsup_ge := one_sub_mul_norm_le_sup'_inner hU_cov (WithLp.toLp 2 (hLeft z))
      simp_rw [hterm, finset_sup'_add_const, add_comm (Finset.univ.sup' _ _), finset_inf'_add_const]
      linarith
    linarith
  refine (sqrt_sub_sqrt_le_integral_id_chiMeasure_sub hm hmd).trans
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let η : ℝ≥0 := ⟨ε / (C + 1), by positivity⟩
  have hηC : (η : ℝ) * C ≤ ε := by
    rw [show (η : ℝ) * C = ε * (C / (C + 1)) by change (ε / (C + 1)) * C = _; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  have hstep := hnet η (div_pos hε (by linarith)); dsimp only [C] at hηC; linarith

end GordonMinSingularValue

/-! ### 2. Vershynin non-asymptotic singular-value concentration -/

section SingularValueConcentration

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma opNorm_toEuclideanLin_one (n : ℕ) (hn : 1 ≤ n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext v i; simp
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⟨0, by omega⟩) h; simp at h0⟩⟩
  rw [h1, ContinuousLinearMap.norm_id]

private lemma le_exp_neg_mul_sq_div_two_of_forall_lt {m c t : ℝ} (hc1 : c ≤ 1)
    (ht : 0 ≤ t) (h : ∀ t', 0 ≤ t' → t' < t → c ≤ Real.exp (-m * t' ^ 2 / 2)) :
    c ≤ Real.exp (-m * t ^ 2 / 2) := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simpa using hc1
  have hu_tend : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ge_of_tendsto' ((Real.continuous_exp.tendsto _).comp
      (((hu_tend.pow 2).const_mul (-m)).div_const 2)) fun n ↦
    h _ (mul_nonneg ht_pos.le (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))))
      (mul_lt_of_lt_one_right ht_pos (sub_lt_self 1 (div_pos one_pos (by positivity))))

private lemma measureReal_empty_of_opNorm_zero {d m : ℕ}
    (hzero : ∀ G : Matrix (Fin d) (Fin m) ℝ, ‖G.toEuclideanLin.toContinuousLinearMap‖ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real
      {G | Real.sqrt d + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  rw [show {G : Matrix (Fin d) (Fin m) ℝ |
      Real.sqrt d + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} = ∅ by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G]
    positivity, measureReal_empty]; exact (Real.exp_pos _).le

/-- **Upper singular-value tail bound (`<` form) for `stdGaussianMatrix`.** For all `d, m : ℕ`
and `0 ≤ t`, `P(‖G‖₂ > √d + √m + t) ≤ exp (-t² / 2)`. -/
theorem measureReal_opNorm_stdGaussianMatrix_gt_le (d m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real
        {G | Real.sqrt d + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact measureReal_empty_of_opNorm_zero (fun G ↦ by
      rw [show G.toEuclideanLin.toContinuousLinearMap = 0 by ext v i; exact Fin.elim0 i, norm_zero])
      ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact measureReal_empty_of_opNorm_zero (fun G ↦ by
      rw [show G.toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; simp [Subsingleton.elim v 0], norm_zero]) ht
  have h := measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
    (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) ht
  rw [opNorm_toEuclideanLin_one d hd, opNorm_toEuclideanLin_one m hm] at h
  simp only [one_mul, mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one,
    Matrix.trace_one, Fintype.card_fin] at h
  rwa [add_comm (Real.sqrt m) (Real.sqrt d)] at h

/-- **Upper singular-value tail bound (`≤` form) for `stdGaussianMatrix`.** For all `d, m : ℕ`
and `0 ≤ t`, `P(‖G‖₂ ≥ √d + √m + t) ≤ exp (-t² / 2)`. -/
private theorem measureReal_opNorm_stdGaussianMatrix_ge_le (d m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real
        {G | Real.sqrt d + Real.sqrt m + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  have hsub (t' : ℝ) (ht't : t' < t) :
      {G : Matrix (Fin d) (Fin m) ℝ |
        Real.sqrt d + Real.sqrt m + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆
      {G : Matrix (Fin d) (Fin m) ℝ |
        Real.sqrt d + Real.sqrt m + t' < ‖G.toEuclideanLin.toContinuousLinearMap‖} :=
    fun G hG ↦ by simp only [Set.mem_ofPred_eq] at hG ⊢; linarith
  simpa using le_exp_neg_mul_sq_div_two_of_forall_lt (m := 1) (measureReal_le_one _ _) ht
    fun t' ht' ht't ↦ (measureReal_mono (hsub t' ht't)).trans
      (by simpa using measureReal_opNorm_stdGaussianMatrix_gt_le d m ht')

/-- **Lower singular-value tail bound (`<` form) for `stdGaussianMatrix`.** For `1 ≤ m`, all
`d : ℕ`, and `0 ≤ t`, `P(σ_min(G) < √d - √m - t) ≤ exp (-t² / 2)`. -/
theorem measureReal_minSingularValue_stdGaussianMatrix_lt_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real {G | G.minSingularValue < Real.sqrt d - Real.sqrt m - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  by_cases hdm : d < m
  · have hsqrt : Real.sqrt d ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hdm.le)
    have hempty : {G : Matrix (Fin d) (Fin m) ℝ |
        G.minSingularValue < Real.sqrt d - Real.sqrt m - t} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [G.minSingularValue_nonneg]
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  have hmd : m ≤ d := Nat.not_lt.mp hdm
  let f : EuclideanSpace ℝ (Fin d × Fin m) → ℝ :=
    fun x ↦ -(Matrix.of fun i j ↦ x.ofLp (i, j)).minSingularValue
  have hlip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simpa [f, Real.dist_eq, abs_sub_comm] using lipschitzWith_iff_dist_le_mul.mp
      (lipschitzWith_minSingularValue d m) x y
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix d m
  have hmean_eq : ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin m)) =
      -(∫ G, G.minSingularValue ∂(stdGaussianMatrix d m)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
    exact integral_neg (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue)
  have hgordon := integral_minSingularValue_stdGaussianMatrix_ge hm hmd
  have htail := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip ht
  have hpre := hmp.measureReal_preimage
    (s := {y | t ≤ f y - ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin m))})
    (measurableSet_le measurable_const
      (hlip.continuous.sub continuous_const).measurable).nullMeasurableSet
  rw [← hpre] at htail
  refine (measureReal_mono
    (s₁ := {G : Matrix (Fin d) (Fin m) ℝ | G.minSingularValue < Real.sqrt d - Real.sqrt m - t})
    fun G hG ↦ ?_).trans (htail.trans_eq (by simp))
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hG ⊢; rw [hmean_eq]
  change t ≤ -G.minSingularValue - -(∫ G', G'.minSingularValue ∂(stdGaussianMatrix d m)); linarith

/-- **Lower singular-value tail bound (`≤` form) for `stdGaussianMatrix`.** For `1 ≤ m`, all
`d : ℕ`, and `0 ≤ t`, `P(σ_min(G) ≤ √d - √m - t) ≤ exp (-t² / 2)`. -/
theorem measureReal_minSingularValue_stdGaussianMatrix_le_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real {G | G.minSingularValue ≤ Real.sqrt d - Real.sqrt m - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  have hsub (t' : ℝ) (ht't : t' < t) :
      {G : Matrix (Fin d) (Fin m) ℝ | G.minSingularValue ≤ Real.sqrt d - Real.sqrt m - t} ⊆
      {G : Matrix (Fin d) (Fin m) ℝ | G.minSingularValue < Real.sqrt d - Real.sqrt m - t'} :=
    fun G hG ↦ by simp only [Set.mem_ofPred_eq] at hG ⊢; linarith
  simpa using le_exp_neg_mul_sq_div_two_of_forall_lt (m := 1) (measureReal_le_one _ _) ht
    fun t' ht' ht't ↦ (measureReal_mono (hsub t' ht't)).trans
      (by simpa using measureReal_minSingularValue_stdGaussianMatrix_lt_le hm ht')

private lemma measureReal_union_le_two_mul_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s₁ s₂ : Set α} {t b : ℝ} (ht : 0 ≤ t)
    (h0 : t = 0 → b = 1) (hs₁ : μ.real s₁ ≤ b) (hs₂ : μ.real s₂ ≤ b) :
    μ.real (s₁ ∪ s₂) ≤ 2 * b := by
  rcases ht.eq_or_lt with rfl | _
  · rw [h0 rfl, mul_one]; exact (measureReal_le_one μ _).trans one_le_two
  · exact (measureReal_union_le s₁ s₂).trans (by linarith)

/-- **Two-sided singular-value failure bound (`<` form) for `stdGaussianMatrix`.** For `1 ≤ m`,
all `d : ℕ`, and `0 ≤ t`,
`P(σ_min(G) < √d - √m - t ∨ √d + √m + t < ‖G‖₂) ≤ 2 * exp (-t² / 2)`. -/
theorem measureReal_minSingularValue_lt_or_opNorm_gt_stdGaussianMatrix_le
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real {G | G.minSingularValue < Real.sqrt d - Real.sqrt m - t ∨
          Real.sqrt d + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-t ^ 2 / 2) :=
  measureReal_union_le_two_mul_of_le (stdGaussianMatrix d m) ht (fun h ↦ by simp [h])
    (measureReal_minSingularValue_stdGaussianMatrix_lt_le hm ht)
    (measureReal_opNorm_stdGaussianMatrix_gt_le d m ht)

/-- **Two-sided singular-value failure bound (`≤` form) for `stdGaussianMatrix`.** For `1 ≤ m`,
all `d : ℕ`, and `0 ≤ t`,
`P(σ_min(G) ≤ √d - √m - t ∨ √d + √m + t ≤ ‖G‖₂) ≤ 2 * exp (-t² / 2)`. -/
theorem measureReal_minSingularValue_le_or_opNorm_ge_stdGaussianMatrix_le
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix d m).real {G | G.minSingularValue ≤ Real.sqrt d - Real.sqrt m - t ∨
          Real.sqrt d + Real.sqrt m + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-t ^ 2 / 2) :=
  measureReal_union_le_two_mul_of_le (stdGaussianMatrix d m) ht (fun h ↦ by simp [h])
    (measureReal_minSingularValue_stdGaussianMatrix_le_le hm ht)
    (measureReal_opNorm_stdGaussianMatrix_ge_le d m ht)

private lemma one_sub_le_measureReal_Icc_of_compl_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) {a b B : ℝ} (h : μ.real {x | f x < a ∨ b < g x} ≤ B) :
    1 - B ≤ μ.real {x | a ≤ f x ∧ g x ≤ b} := by
  have hm : MeasurableSet {x | a ≤ f x ∧ g x ≤ b} :=
    (measurableSet_le measurable_const hf).inter (measurableSet_le hg measurable_const)
  have hsum := probReal_add_probReal_compl (μ := μ) hm
  rw [show {x | a ≤ f x ∧ g x ≤ b}ᶜ = {x | f x < a ∨ b < g x} by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]] at hsum
  linarith

private lemma one_sub_le_measureReal_Ioo_of_compl_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) {a b B : ℝ} (h : μ.real {x | f x ≤ a ∨ b ≤ g x} ≤ B) :
    1 - B ≤ μ.real {x | a < f x ∧ g x < b} := by
  have hm : MeasurableSet {x | a < f x ∧ g x < b} :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt hg measurable_const)
  have hsum := probReal_add_probReal_compl (μ := μ) hm
  rw [show {x | a < f x ∧ g x < b}ᶜ = {x | f x ≤ a ∨ b ≤ g x} by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt]] at hsum
  linarith

/-- **Two-sided closed-interval singular-value concentration for `stdGaussianMatrix`.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`1 - 2 * exp (-t² / 2) ≤ P(√d - √m - t ≤ σ_min(G) ∧ ‖G‖₂ ≤ √d + √m + t)`. -/
theorem le_measureReal_singularValues_stdGaussianMatrix_Icc
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (stdGaussianMatrix d m).real
        {G | Real.sqrt d - Real.sqrt m - t ≤ G.minSingularValue ∧
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt d + Real.sqrt m + t} :=
  one_sub_le_measureReal_Icc_of_compl_le (stdGaussianMatrix d m)
    (continuous_minSingularValue d m).measurable (continuous_opNorm_toEuclideanLin d m).measurable
    (measureReal_minSingularValue_lt_or_opNorm_gt_stdGaussianMatrix_le hm ht)

/-- **Two-sided open-interval singular-value concentration for `stdGaussianMatrix`.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`1 - 2 * exp (-t² / 2) ≤ P(√d - √m - t < σ_min(G) ∧ ‖G‖₂ < √d + √m + t)`. -/
theorem le_measureReal_singularValues_stdGaussianMatrix_Ioo
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (stdGaussianMatrix d m).real
        {G | Real.sqrt d - Real.sqrt m - t < G.minSingularValue ∧
          ‖G.toEuclideanLin.toContinuousLinearMap‖ < Real.sqrt d + Real.sqrt m + t} :=
  one_sub_le_measureReal_Ioo_of_compl_le (stdGaussianMatrix d m)
    (continuous_minSingularValue d m).measurable (continuous_opNorm_toEuclideanLin d m).measurable
    (measureReal_minSingularValue_le_or_opNorm_ge_stdGaussianMatrix_le hm ht)

private lemma measureReal_scaled_mem_iff {d m : ℕ}
    {f : Matrix (Fin d) (Fin m) ℝ → ℝ} (hf_cont : Continuous f)
    (hf_smul : ∀ {σ : ℝ}, 0 ≤ σ → ∀ G, f (σ • G) = σ * f G) {S : Set ℝ} (hS : MeasurableSet S) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real (f ⁻¹' S) =
      (stdGaussianMatrix d m).real {G | (Real.sqrt m)⁻¹ * f G ∈ S} := by
  rw [scaledGaussianMatrix_def, Measure.real,
    Measure.map_apply (continuous_const_smul _).measurable (hS.preimage hf_cont.measurable)]
  exact congrArg ENNReal.toReal (congrArg (stdGaussianMatrix d m)
    (by ext G; simp [hf_smul (inv_nonneg.mpr (Real.sqrt_nonneg m))]))

private lemma measureReal_scaled_tail_le_of_lt {d m : ℕ}
    (P_le P_lt : ℝ → Matrix (Fin d) (Fin m) ℝ → Prop) {t : ℝ} (ht : 0 ≤ t)
    (hmono : ∀ {t'}, 0 ≤ t' → t' < t → ∀ A, P_le t A → P_lt t' A)
    (hlt : ∀ {t'}, 0 ≤ t' →
      (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real {A | P_lt t' A} ≤
        Real.exp (-(m : ℝ) * t' ^ 2 / 2)) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real {A | P_le t A} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  le_exp_neg_mul_sq_div_two_of_forall_lt (measureReal_le_one _ _) ht
    fun t' ht' ht't ↦ (measureReal_mono (s₁ := {A | P_le t A}) fun A hA ↦
      hmono ht' ht't A hA).trans (hlt ht')

/-- **Upper singular-value tail bound (`<` form) for `(√m)⁻¹`-scaled Gaussian matrices.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`, `P(‖A‖₂ > √(d / m) + (1 + t)) ≤ exp (-m * t² / 2)`. -/
theorem measureReal_opNorm_scaledGaussianMatrix_invSqrt_gt_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | Real.sqrt ((d : ℝ) / m) + (1 + t) < ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h1 := measureReal_scaled_mem_iff (continuous_opNorm_toEuclideanLin d m) (fun {σ} hσ G ↦ by
      rw [show (σ • G).toEuclideanLin.toContinuousLinearMap =
        σ • G.toEuclideanLin.toContinuousLinearMap by
        ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum],
        norm_smul, Real.norm_of_nonneg hσ])
    (measurableSet_Ioi (a := Real.sqrt ((d : ℝ) / m) + (1 + t)))
  have hpm : Real.sqrt m * (Real.sqrt ((d : ℝ) / m) + (1 + t)) =
      Real.sqrt d + Real.sqrt m + Real.sqrt m * t := by
    rw [Real.sqrt_div (Nat.cast_nonneg d)]; field_simp [hs_pos.ne']; ring
  simp only [Set.preimage, Set.mem_Ioi, lt_inv_mul_iff₀ hs_pos, hpm] at h1
  rw [h1, show -(m : ℝ) * t ^ 2 / 2 = -(Real.sqrt m * t) ^ 2 / 2 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring]
  exact measureReal_opNorm_stdGaussianMatrix_gt_le d m (mul_nonneg hs_pos.le ht)

/-- **Upper singular-value tail bound (`≤` form) for `(√m)⁻¹`-scaled Gaussian matrices.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`, `P(‖A‖₂ ≥ √(d / m) + (1 + t)) ≤ exp (-m * t² / 2)`. -/
private theorem measureReal_opNorm_scaledGaussianMatrix_ge_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | Real.sqrt ((d : ℝ) / m) + (1 + t) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  measureReal_scaled_tail_le_of_lt
    (fun t A ↦ Real.sqrt ((d : ℝ) / m) + (1 + t) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖)
    (fun t A ↦ Real.sqrt ((d : ℝ) / m) + (1 + t) < ‖A.toEuclideanLin.toContinuousLinearMap‖) ht
    (fun _ ht't _ hA ↦ by change _ ≤ _ at hA; linarith)
    (measureReal_opNorm_scaledGaussianMatrix_invSqrt_gt_le hm)

/-- **Lower singular-value tail bound (`<` form) for `(√m)⁻¹`-scaled Gaussian matrices.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`, `P(σ_min(A) < √(d / m) - (1 + t)) ≤ exp (-m * t² / 2)`. -/
theorem measureReal_minSingularValue_scaledGaussianMatrix_lt_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | A.minSingularValue < Real.sqrt ((d : ℝ) / m) - (1 + t)} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h1 := measureReal_scaled_mem_iff (continuous_minSingularValue d m) (fun {σ} hσ G ↦ by
      rw [Matrix.minSingularValue_def, map_smul Matrix.toEuclideanLin σ G,
        LinearMap.singularValues_smul, smul_apply, smul_eq_mul, Real.norm_of_nonneg hσ,
        Matrix.minSingularValue_def])
    (measurableSet_Iio (a := Real.sqrt ((d : ℝ) / m) - (1 + t)))
  have hpm : Real.sqrt m * (Real.sqrt ((d : ℝ) / m) - (1 + t)) =
      Real.sqrt d - Real.sqrt m - Real.sqrt m * t := by
    rw [Real.sqrt_div (Nat.cast_nonneg d)]; field_simp [hs_pos.ne']; ring
  simp only [Set.preimage, Set.mem_Iio, inv_mul_lt_iff₀ hs_pos, hpm] at h1
  rw [h1, show -(m : ℝ) * t ^ 2 / 2 = -(Real.sqrt m * t) ^ 2 / 2 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring]
  exact measureReal_minSingularValue_stdGaussianMatrix_lt_le hm (mul_nonneg hs_pos.le ht)

/-- **Lower singular-value tail bound (`≤` form) for `(√m)⁻¹`-scaled Gaussian matrices.** For
`1 ≤ m`, all `d : ℕ`, and `0 ≤ t`, `P(σ_min(A) ≤ √(d / m) - (1 + t)) ≤ exp (-m * t² / 2)`. -/
theorem measureReal_minSingularValue_scaledGaussianMatrix_le_le {d m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | A.minSingularValue ≤ Real.sqrt ((d : ℝ) / m) - (1 + t)} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  measureReal_scaled_tail_le_of_lt
    (fun t A ↦ A.minSingularValue ≤ Real.sqrt ((d : ℝ) / m) - (1 + t))
    (fun t A ↦ A.minSingularValue < Real.sqrt ((d : ℝ) / m) - (1 + t)) ht
    (fun _ ht't _ hA ↦ by change _ ≤ _ at hA; linarith)
    (measureReal_minSingularValue_scaledGaussianMatrix_lt_le hm)

/-- **Two-sided singular-value failure bound (`<` form) for `(√m)⁻¹`-scaled Gaussian matrices.**
For `1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`P(σ_min(A) < √(d / m) - (1 + t) ∨ √(d / m) + (1 + t) < ‖A‖₂) ≤ 2 * exp (-m * t² / 2)`. -/
theorem measureReal_minSingularValue_lt_or_opNorm_gt_scaledGaussianMatrix_le
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | A.minSingularValue < Real.sqrt ((d : ℝ) / m) - (1 + t) ∨
          Real.sqrt ((d : ℝ) / m) + (1 + t) < ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  measureReal_union_le_two_mul_of_le (scaledGaussianMatrix d m (Real.sqrt m)⁻¹) ht
    (fun h ↦ by simp [h]) (measureReal_minSingularValue_scaledGaussianMatrix_lt_le hm ht)
    (measureReal_opNorm_scaledGaussianMatrix_invSqrt_gt_le hm ht)

/-- **Two-sided singular-value failure bound (`≤` form) for `(√m)⁻¹`-scaled Gaussian matrices.**
For `1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`P(σ_min(A) ≤ √(d / m) - (1 + t) ∨ √(d / m) + (1 + t) ≤ ‖A‖₂) ≤ 2 * exp (-m * t² / 2)`. -/
theorem measureReal_minSingularValue_le_or_opNorm_ge_scaledGaussianMatrix_le
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | A.minSingularValue ≤ Real.sqrt ((d : ℝ) / m) - (1 + t) ∨
          Real.sqrt ((d : ℝ) / m) + (1 + t) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  measureReal_union_le_two_mul_of_le (scaledGaussianMatrix d m (Real.sqrt m)⁻¹) ht
    (fun h ↦ by simp [h]) (measureReal_minSingularValue_scaledGaussianMatrix_le_le hm ht)
    (measureReal_opNorm_scaledGaussianMatrix_ge_le hm ht)

/-- **Two-sided closed-interval singular-value concentration for `(√m)⁻¹`-scaled Gaussian
matrices.** For `1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`1 - 2 * exp (-m * t² / 2) ≤ P(√(d / m) - (1 + t) ≤ σ_min(A) ∧ ‖A‖₂ ≤ √(d / m) + (1 + t))`. -/
theorem le_measureReal_singularValues_scaledGaussianMatrix_Icc
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) ≤ (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | Real.sqrt ((d : ℝ) / m) - (1 + t) ≤ A.minSingularValue ∧
          ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((d : ℝ) / m) + (1 + t)} :=
  one_sub_le_measureReal_Icc_of_compl_le (scaledGaussianMatrix d m (Real.sqrt m)⁻¹)
    (continuous_minSingularValue d m).measurable (continuous_opNorm_toEuclideanLin d m).measurable
    (measureReal_minSingularValue_lt_or_opNorm_gt_scaledGaussianMatrix_le hm ht)

/-- **Two-sided open-interval singular-value concentration for `(√m)⁻¹`-scaled Gaussian
matrices.** For `1 ≤ m`, all `d : ℕ`, and `0 ≤ t`,
`1 - 2 * exp (-m * t² / 2) ≤ P(√(d / m) - (1 + t) < σ_min(A) ∧ ‖A‖₂ < √(d / m) + (1 + t))`. -/
theorem le_measureReal_singularValues_scaledGaussianMatrix_Ioo
    {d m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) ≤ (scaledGaussianMatrix d m (Real.sqrt m)⁻¹).real
        {A | Real.sqrt ((d : ℝ) / m) - (1 + t) < A.minSingularValue ∧
          ‖A.toEuclideanLin.toContinuousLinearMap‖ < Real.sqrt ((d : ℝ) / m) + (1 + t)} :=
  one_sub_le_measureReal_Ioo_of_compl_le (scaledGaussianMatrix d m (Real.sqrt m)⁻¹)
    (continuous_minSingularValue d m).measurable (continuous_opNorm_toEuclideanLin d m).measurable
    (measureReal_minSingularValue_le_or_opNorm_ge_scaledGaussianMatrix_le hm ht)

end SingularValueConcentration

/-! ### 3. Non-vacuity and boundary witnesses -/

section Witnesses

/-- **Non-vacuity witness (`1 × 1` expected minimum singular value).** For
`G ~ stdGaussianMatrix 1 1`, `𝔼[σ_min(G)] = √(2 / π)`, strictly exceeding Gordon's lower bound
`√1 - √1 = 0`. -/
theorem integral_minSingularValue_stdGaussianMatrix_one_one :
    ∫ G, G.minSingularValue ∂(stdGaussianMatrix 1 1) = Real.sqrt (2 / Real.pi) ∧
      Real.sqrt (1 : ℕ) - Real.sqrt (1 : ℕ) <
        ∫ G, G.minSingularValue ∂(stdGaussianMatrix 1 1) := by
  have hmin_one (G : Matrix (Fin 1) (Fin 1) ℝ) : G.minSingularValue = |G 0 0| := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hsv := G.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one (by simp) (x := e₀)
      (by rw [EuclideanSpace.norm_eq]; simp [e₀])
    have happly : (G.toEuclideanLin e₀).ofLp 0 = G 0 0 := by
      simp [e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.minSingularValue_def]
    simp only [Fintype.card_fin, Nat.sub_self, hsv, Finsupp.single_eq_same, EuclideanSpace.norm_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, happly, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_sq_eq_abs (G 0 0)
  have hexp : ∫ G, G.minSingularValue ∂(stdGaussianMatrix 1 1) = Real.sqrt (2 / Real.pi) := by
    simp_rw [hmin_one]
    rw [← integral_map (Matrix.measurable_apply (i := 0) (j := 0)).aemeasurable (by fun_prop),
      show (stdGaussianMatrix 1 1).map (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) =
        gaussianReal 0 1 by
        simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure
          (0 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one 0 0]
    simpa using integral_abs_gaussianReal 1
  exact ⟨hexp, by rw [hexp, sub_self]; exact Real.sqrt_pos.mpr (by positivity)⟩

/-- **Non-vacuity concentration witness (`1 × 1` at `t = 2`).** For `G ~ stdGaussianMatrix 1 1`,
the two-sided singular-value interval `[√1 - √1 - 2, √1 + √1 + 2]` has probability at least
`1 - 2 * exp (-2) ≥ 1 / 3 > 0`. -/
theorem exists_stdGaussianMatrix_one_one_concentration_witness :
    (1 : ℝ) / 3 ≤ (stdGaussianMatrix 1 1).real
      {G | Real.sqrt (1 : ℕ) - Real.sqrt (1 : ℕ) - 2 ≤ G.minSingularValue ∧
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (1 : ℕ) + Real.sqrt (1 : ℕ) + 2} := by
  have hconc := le_measureReal_singularValues_stdGaussianMatrix_Icc (d := 1) (m := 1) le_rfl
    (t := 2) zero_le_two
  have h3 : (1 / 3 : ℝ)⁻¹ ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp : Real.exp (-(2 : ℝ) ^ 2 / 2) ≤ 1 / 3 := by
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr h3
  linarith

/-- **Boundary witness (`d = 0`).** When `d = 0`, both `G.minSingularValue` and the operator norm
vanish identically, and both upper and lower deviation events have probability zero. -/
theorem stdGaussianMatrix_zero_rows_spectrum_witness (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ G : Matrix (Fin 0) (Fin m) ℝ,
      G.minSingularValue = 0 ∧ ‖G.toEuclideanLin.toContinuousLinearMap‖ = 0) ∧
    (stdGaussianMatrix 0 m).real
      {G | Real.sqrt (0 : ℕ) + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} = 0 ∧
    (1 ≤ m → (stdGaussianMatrix 0 m).real
      {G | G.minSingularValue < Real.sqrt (0 : ℕ) - Real.sqrt m - t} = 0) := by
  have hzero (G : Matrix (Fin 0) (Fin m) ℝ) :
      G.minSingularValue = 0 ∧ ‖G.toEuclideanLin.toContinuousLinearMap‖ = 0 :=
    ⟨by rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact Matrix.minSingularValue_of_isEmpty G
        · exact minSingularValue_eq_zero_of_lt hm G,
      by rw [show G.toEuclideanLin.toContinuousLinearMap = 0 by ext v i; exact Fin.elim0 i,
        norm_zero]⟩
  refine ⟨hzero, ?_, fun hm ↦ ?_⟩
  · rw [show {G : Matrix (Fin 0) (Fin m) ℝ |
        Real.sqrt (0 : ℕ) + Real.sqrt m + t < ‖G.toEuclideanLin.toContinuousLinearMap‖} = ∅ by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, (hzero G).2]
      positivity, measureReal_empty]
  · have hm_pos : (1 : ℝ) ≤ Real.sqrt m := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm)
    rw [show {G : Matrix (Fin 0) (Fin m) ℝ |
        G.minSingularValue < Real.sqrt (0 : ℕ) - Real.sqrt m - t} = ∅ by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, (hzero G).1,
        Nat.cast_zero, Real.sqrt_zero]; linarith, measureReal_empty]

end Witnesses

end ProbabilityTheory

end
