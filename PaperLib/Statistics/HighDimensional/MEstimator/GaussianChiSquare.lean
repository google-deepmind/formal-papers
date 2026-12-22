module

public import PaperLib.Statistics.HighDimensional.MEstimator.ChiSquareSmooth

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Chi-Square Moment Inequalities for Locally Lipschitz Vector Fields

Extends `ProbabilityTheory.chiSquare_moment_bound_l2_smooth` from `C²` bounded maps to general
locally Lipschitz matrix vector fields via radial bump cutoff, shrinking mollification, and
dominated convergence (Bellec 2023, Theorem 7.2).

## Main declarations

* `ProbabilityTheory.integrable_chiSquare_moment_l2`
* `ProbabilityTheory.chiSquare_moment_bound_l2`
* `ProbabilityTheory.chiSquare_moment_bound_l2_softClip_witness`

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius NNReal Pointwise Topology

namespace ProbabilityTheory

private abbrev μG (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  TauCeti.Probability.stdGaussianMatrix n p

private instance instSecondCountableMatrixFrob (n p : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin p → ℝ))

private instance instBorelSpaceMatrixFrob (n p : ℕ) :
    let : TopologicalSpace (Matrix (Fin n) (Fin p) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    BorelSpace (Matrix (Fin n) (Fin p) ℝ) :=
  let hB : @BorelSpace (Matrix (Fin n) (Fin p) ℝ) Pi.topologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))
  ⟨hB.measurable_eq⟩

/-! ### 1. Euclidean isometry transfer, compact Lipschitzization, and `L²` chi-square bound -/

section L2ChiSquare

private def matToEuc (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin p) where
  toFun G := WithLp.toLp 2 fun q : Fin n × Fin p ↦ G q.1 q.2
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv G := by ext i j; rfl
  right_inv x := by ext q; rfl
  map_add' G H := by ext q; rfl
  map_smul' c G := by ext q; rfl
  norm_map' G := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_prod_type]

private def eBasis (n p : ℕ) (k : Fin n) (j : Fin p) : EuclideanSpace ℝ (Fin n × Fin p) :=
  WithLp.toLp 2 (Pi.single (k, j) 1)

private lemma matToEuc_single (n p : ℕ) (k : Fin n) (j : Fin p) :
    matToEuc n p (Matrix.single k j 1) = eBasis n p k j := by
  ext ⟨i, r⟩
  simp [matToEuc, eBasis, Matrix.single, Prod.mk.injEq]
  aesop

private lemma norm_eBasis (n p : ℕ) (k : Fin n) (j : Fin p) : ‖eBasis n p k j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp [eBasis]

private lemma differentiableAt_comp_matToEuc {n p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : Matrix (Fin n) (Fin p) ℝ → Y) (G : Matrix (Fin n) (Fin p) ℝ) :
    DifferentiableAt ℝ f G ↔
      DifferentiableAt ℝ (fun x ↦ f ((matToEuc n p).symm x)) (matToEuc n p G) := by
  constructor
  · intro h
    have h1 := h.comp (matToEuc n p G) (matToEuc n p).symm.toContinuousLinearEquiv.differentiableAt
    convert h1 using 1
    funext M; simp
  · intro h
    have heq : f = (fun x ↦ f ((matToEuc n p).symm x)) ∘ (matToEuc n p) := by
      funext M; simp
    rw [heq]
    exact h.comp G (matToEuc n p).toContinuousLinearEquiv.differentiableAt

private lemma fderiv_comp_matToEuc {n p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : Matrix (Fin n) (Fin p) ℝ → Y) (G v : Matrix (Fin n) (Fin p) ℝ) :
    fderiv ℝ f G v =
      fderiv ℝ (fun x ↦ f ((matToEuc n p).symm x)) (matToEuc n p G) (matToEuc n p v) := by
  let e := matToEuc n p
  by_cases hdiff : DifferentiableAt ℝ f G
  · have hdiffE : DifferentiableAt ℝ (fun x ↦ f (e.symm x)) (e G) :=
      (differentiableAt_comp_matToEuc f G).mp hdiff
    have heq : f = (fun x ↦ f (e.symm x)) ∘ e := by funext M; simp [e]
    have hcomp : HasFDerivAt f
        ((fderiv ℝ (fun x ↦ f (e.symm x)) (e G)).comp e.toContinuousLinearMap) G := by
      rw [heq]
      exact hdiffE.hasFDerivAt.comp G e.toContinuousLinearMap.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  · have hndiffE : ¬ DifferentiableAt ℝ (fun x ↦ f (e.symm x)) (e G) := by
      rwa [← differentiableAt_comp_matToEuc f G]
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hndiffE]
    simp

private lemma ae_stdGaussianMatrix_of_ae_volume_euc {n p : ℕ}
    {P : EuclideanSpace ℝ (Fin n × Fin p) → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n × Fin p))), P x) :
    ∀ᵐ G ∂μG n p, P (matToEuc n p G) := by
  have hac : stdGaussian (EuclideanSpace ℝ (Fin n × Fin p)) ≪ volume := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hmp : MeasurePreserving (matToEuc n p) (μG n p)
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin p))) :=
    TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n p
  exact hmp.quasiMeasurePreserving.ae (hac.ae_le hP)

private lemma ae_differentiableAt_matrix {n p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : Matrix (Fin n) (Fin p) ℝ → Y}
    (hf : LocallyLipschitz f) : ∀ᵐ G ∂μG n p, DifferentiableAt ℝ f G := by
  let fE : EuclideanSpace ℝ (Fin n × Fin p) → Y := fun x ↦ f ((matToEuc n p).symm x)
  have hfE : LocallyLipschitz fE :=
    hf.comp (matToEuc n p).symm.lipschitzWith.locallyLipschitz
  have hvol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n × Fin p))),
      DifferentiableAt ℝ fE x := by
    simpa [mem_univ] using
      (locallyLipschitzOn_univ.mpr hfE).ae_differentiableAt_of_mem isOpen_univ
  filter_upwards [ae_stdGaussianMatrix_of_ae_volume_euc hvol] with G hG
  exact (differentiableAt_comp_matToEuc f G).mpr hG

private lemma lipschitzOnWith_of_locallyLipschitz_isCompact {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : LocallyLipschitz f) {s : Set E} (hs : IsCompact s) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hf.continuous.continuousOn
  set M' := max M 0
  have hball : ∀ x ∈ s, ∃ (Kx : ℝ≥0) (rx : ℝ), 0 < rx ∧ LipschitzOnWith Kx f (ball x rx) := by
    intro x _
    obtain ⟨Kx, t, ht, hKt⟩ := hf x
    obtain ⟨rx, hrx, hsub⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨Kx, rx, hrx, hKt.mono hsub⟩
  choose! Kx rx hrx hKt using hball
  obtain ⟨t, hts, hcov⟩ := hs.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (ε := rx x / 2) (x := x))
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos (hrx x hx))⟩)
  let tf : Finset E := hcov.1.toFinset
  have htfs : ∀ x ∈ tf, x ∈ s := fun x hx ↦ hts (hcov.1.mem_toFinset.mp hx)
  by_cases htf_ne : tf.Nonempty
  · set δ := tf.inf' htf_ne (fun x ↦ rx x / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff htf_ne).mpr fun x hx ↦ half_pos (hrx x (htfs x hx))
    set Kmax := tf.sup Kx
    set K := max Kmax (Real.toNNReal (2 * M' / δ))
    refine ⟨K, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    by_cases hduv : dist u v < δ
    · obtain ⟨x, hxt_set, hux⟩ := mem_iUnion₂.mp (hcov.2 hu)
      have hxt : x ∈ tf := hcov.1.mem_toFinset.mpr hxt_set
      have hux' : dist u x < rx x / 2 := mem_ball.mp hux
      have hδx : δ ≤ rx x / 2 := Finset.inf'_le _ hxt
      have hvx : dist v x < rx x := calc
        dist v x ≤ dist v u + dist u x := dist_triangle v u x
        _ = dist u v + dist u x := by rw [dist_comm]
        _ < δ + rx x / 2 := add_lt_add hduv hux'
        _ ≤ rx x / 2 + rx x / 2 := add_le_add_left hδx _
        _ = rx x := add_halves _
      have hu_ball : u ∈ ball x (rx x) :=
        mem_ball.mpr (hux'.trans (half_lt_self (hrx x (htfs x hxt))))
      have hv_ball : v ∈ ball x (rx x) := mem_ball.mpr hvx
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp (hKt x (htfs x hxt))) u hu_ball v hv_ball
      have hKx_le : (Kx x : ℝ) ≤ K := by
        exact_mod_cast (Finset.le_sup hxt).trans (le_max_left _ _)
      exact hlip.trans (mul_le_mul_of_nonneg_right hKx_le dist_nonneg)
    · push Not at hduv
      have h1 : dist (f u) (f v) ≤ 2 * M' := by
        rw [dist_eq_norm]
        exact (norm_sub_le (f u) (f v)).trans (by
          linarith [(hM u hu).trans (le_max_left M 0), (hM v hv).trans (le_max_left M 0)])
      have h2 : 2 * M' ≤ (2 * M' / δ) * dist u v := by
        have hM0 : 0 ≤ 2 * M' / δ := by positivity
        calc 2 * M' = (2 * M' / δ) * δ := by field_simp [hδ.ne']
          _ ≤ (2 * M' / δ) * dist u v := mul_le_mul_of_nonneg_left hduv hM0
      have h3 : 2 * M' / δ ≤ (K : ℝ) := by
        have hle := Real.le_coe_toNNReal (2 * M' / δ)
        have hle2 : ((Real.toNNReal (2 * M' / δ) : ℝ≥0) : ℝ) ≤ K := by
          exact_mod_cast le_max_right Kmax _
        exact hle.trans hle2
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 dist_nonneg))
  · rw [Finset.not_nonempty_iff_eq_empty] at htf_ne
    have ht_empty : t = ∅ := by
      ext x; constructor
      · intro hx; have := hcov.1.mem_toFinset.mpr hx; simp [tf, htf_ne] at this
      · intro hx; exact hx.elim
    have hs_empty : s = ∅ := by
      ext x; constructor
      · intro hx; simpa [ht_empty] using hcov.2 hx
      · intro hx; exact hx.elim
    subst hs_empty
    exact ⟨0, lipschitzOnWith_empty _ _⟩

private lemma norm_steinCol_bound {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)} (hf1 : ∀ G, ‖f G‖ ≤ 1)
    {G : Matrix (Fin n) (Fin p) ℝ} {B : ℝ}
    (hB : ∀ k : Fin n, ∀ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ≤ B) :
    |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2| ≤
      (p : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) + 2 * (p : ℝ) * ((n : ℝ) * B) ^ 2 := by
  have h1 : ‖f G‖ ^ 2 ≤ 1 := by nlinarith [hf1 G, norm_nonneg (f G)]
  have hpf : (p : ℝ) * ‖f G‖ ^ 2 ≤ p := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hsum_nn : 0 ≤ ∑ j : Fin p,
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hj_le (j : Fin p) :
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2 ≤
      2 * (∑ i : Fin n, (G i j) ^ 2) + 2 * ((n : ℝ) * B) ^ 2 := by
    set a := ⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ
    set b := ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i
    have hab : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
    have ha : a ^ 2 ≤ ∑ i : Fin n, (G i j) ^ 2 := by
      have hcs := abs_real_inner_le_norm (f G) (WithLp.toLp 2 (fun i : Fin n ↦ G i j))
      have hle : |a| ≤ ‖WithLp.toLp 2 (fun i : Fin n ↦ G i j)‖ :=
        hcs.trans (by simpa using mul_le_mul_of_nonneg_right (hf1 G) (norm_nonneg _))
      have hsq : a ^ 2 ≤ ‖WithLp.toLp 2 (fun i : Fin n ↦ G i j)‖ ^ 2 := by
        rw [← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [EuclideanSpace.real_norm_sq_eq] at hsq
    have hb : b ^ 2 ≤ ((n : ℝ) * B) ^ 2 := by
      have hle : |b| ≤ (n : ℝ) * B := by
        calc |∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i|
            ≤ ∑ i : Fin n, |(fderiv ℝ f G (Matrix.single i j 1)).ofLp i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, B := Finset.sum_le_sum fun i _ ↦ by
              have hi := PiLp.norm_apply_le (fderiv ℝ f G (Matrix.single i j 1)) i
              rw [Real.norm_eq_abs] at hi
              exact hi.trans (hB i j)
          _ = (n : ℝ) * B := by simp
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    linarith
  have hsum_le : ∑ j : Fin p,
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2 ≤
      2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) + 2 * (p : ℝ) * ((n : ℝ) * B) ^ 2 := by
    calc ∑ j : Fin p, (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2
        ≤ ∑ j : Fin p, (2 * (∑ i : Fin n, (G i j) ^ 2) + 2 * ((n : ℝ) * B) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = 2 * (∑ j : Fin p, ∑ i : Fin n, (G i j) ^ 2) + 2 * (p : ℝ) * ((n : ℝ) * B) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
      _ = 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) + 2 * (p : ℝ) * ((n : ℝ) * B) ^ 2 := by
          rw [Finset.sum_comm]
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg ‖f G‖)]
  · linarith

private lemma aestronglyMeasurable_chiSquare_integrand {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f) :
    AEStronglyMeasurable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|)
      (μG n p) := by
  have hm_f : Measurable f := hf_cont.measurable
  have hm_col (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (fun i : Fin n ↦ G i j)) := by
    have hc : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        WithLp.toLp 2 (fun i : Fin n ↦ G i j)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply_apply i j)
    exact hc.measurable
  have hm_fd (i : Fin n) (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) :=
    (continuous_apply i).measurable.comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp
        (measurable_fderiv_apply_const ℝ f (Matrix.single i j 1)))
  have hm_inn (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        ⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ) :=
    Continuous.measurable continuous_inner |>.comp (hm_f.prodMk (hm_col j))
  have hm_all : Measurable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|) := by
    refine continuous_abs.measurable.comp (Measurable.sub
      (measurable_const.mul (hm_f.norm.pow_const 2))
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    exact ((hm_inn j).sub (Finset.measurable_sum Finset.univ fun i _ ↦ hm_fd i j)).pow_const 2
  exact hm_all.aestronglyMeasurable

private lemma integrable_sum_sq_stdGaussianMatrix (n p : ℕ) :
    Integrable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2)
      (μG n p) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (memLp_apply_stdGaussianMatrix i j 2).integrable_sq

private lemma chiSquare_l2_of_compact_lip {n p : ℕ} {K : ℝ≥0}
    {hM : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hhM_lip : LipschitzWith K hM) (hhM1 : ∀ G, ‖hM G‖ ≤ 1) (hcs_hM : HasCompactSupport hM) :
    Integrable (fun G ↦ |(p : ℝ) * ‖hM G‖ ^ 2 - ∑ j : Fin p,
        (⟪hM G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ hM G (Matrix.single i j 1)).ofLp i) ^ 2|) (μG n p) ∧
      ∫ G, |(p : ℝ) * ‖hM G‖ ^ 2 - ∑ j : Fin p,
          (⟪hM G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ hM G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p ≤
        9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ hM G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) +
          ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ hM G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) := by
  let e := matToEuc n p
  let E := EuclideanSpace ℝ (Fin n × Fin p)
  let hE : E → EuclideanSpace ℝ (Fin n) := fun x ↦ hM (e.symm x)
  have hhE_lip : LipschitzWith K hE := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [hE, e.symm.dist_map] using hhM_lip.dist_le_mul (e.symm x) (e.symm y)
  have hhE1 : ∀ x, ‖hE x‖ ≤ 1 := fun x ↦ hhM1 (e.symm x)
  have hcs_hE : HasCompactSupport hE := hcs_hM.comp_homeomorph e.symm.toHomeomorph
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let gE : ℕ → E → EuclideanSpace ℝ (Fin n) :=
    fun k x ↦ ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] hE) x
  let gM : ℕ → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) := fun k G ↦ gE k (e G)
  let proj (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hgE_cd_inf (k : ℕ) : ContDiff ℝ ∞ (gE k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (ρ k).contDiff_normed
      hhE_lip.continuous.locallyIntegrable
  have hgE_cd (k : ℕ) : ContDiff ℝ 2 (gE k) := (hgE_cd_inf k).of_le (by simp)
  have hgE_cs (k : ℕ) : HasCompactSupport (gE k) := by
    have hsub := ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (g := hE) (ρ k)
    have hkc : IsCompact (closedBall (0 : E) (ρ k).rOut + tsupport hE) :=
      (isCompact_closedBall 0 (ρ k).rOut).add hcs_hE.isCompact
    exact IsCompact.of_isClosed_subset hkc (isClosed_tsupport _) (hsub.trans' Subset.rfl)
  have hgE_lip (k : ℕ) : LipschitzWith K (gE k) := hhE_lip.normed_convolution (ρ k)
  have hgE1 (k : ℕ) (x : E) : ‖gE k x‖ ≤ 1 :=
    ContDiffBump.norm_normed_convolution_le (ρ k) (ae_of_all _ hhE1) x
  have hgM_smooth (k : ℕ) :
      ∫ G, |(p : ℝ) * ‖gM k G‖ ^ 2 - ∑ j : Fin p,
          (⟪gM k G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (gM k) G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p ≤
        9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) +
          ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) := by
    have hcd : ContDiff ℝ 2 (gM k) :=
      (hgE_cd k).comp e.toContinuousLinearMap.contDiff
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ (gE k)) := (hgE_cd_inf k).fderiv_right (by simp)
    let φE (i r : Fin n) (j : Fin p) : E → ℝ :=
      fun x ↦ (fderiv ℝ (gE k) x (eBasis n p r j)).ofLp i
    have hφE_cd (i r : Fin n) (j : Fin p) : ContDiff ℝ 1 (φE i r j) :=
      (proj i).contDiff.comp (hcd1.clm_apply contDiff_const)
    have hφE_cs (i r : Fin n) (j : Fin p) : HasCompactSupport (φE i r j) :=
      HasCompactSupport.comp_left
        (g := fun L : E →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ (L (eBasis n p r j)).ofLp i)
        ((hgE_cs k).fderiv ℝ) (by simp)
    have hφE_eq (i r : Fin n) (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) :
        (fderiv ℝ (gM k) G (Matrix.single r j 1)).ofLp i = φE i r j (e G) := by
      rw [fderiv_comp_matToEuc (gM k) G (Matrix.single r j 1), matToEuc_single]
      have heq : (fun x ↦ gM k (e.symm x)) = gE k := funext fun x ↦ by simp [gM, e]
      rw [heq]
    have hB : ∃ B, ∀ G i r j, |(fderiv ℝ (gM k) G (Matrix.single r j 1)).ofLp i| ≤ B := by
      have hfn_bd (i r : Fin n) (j : Fin p) :
          ∃ B_irj : ℝ, 0 ≤ B_irj ∧ ∀ x : E, |φE i r j x| ≤ B_irj := by
        obtain ⟨C₀, hC₀⟩ := (hφE_cs i r j).isCompact.exists_bound_of_continuousOn
          (hφE_cd i r j).continuous.continuousOn
        refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
        by_cases hx : φE i r j x = 0
        · simp [hx]
        · exact le_trans (by simpa [Real.norm_eq_abs] using hC₀ x (subset_tsupport _ hx))
            (le_max_left _ _)
      choose B_irj hB_nn hB_bd using hfn_bd
      refine ⟨∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin p, B_irj i r j, fun G i r j ↦ ?_⟩
      rw [hφE_eq i r j G]
      have h1 : B_irj i r j ≤ ∑ j' : Fin p, B_irj i r j' :=
        Finset.single_le_sum (fun j' _ ↦ hB_nn i r j') (Finset.mem_univ j)
      have h2 : ∑ j' : Fin p, B_irj i r j' ≤ ∑ r' : Fin n, ∑ j' : Fin p, B_irj i r' j' :=
        Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_nn i r' j')
          (Finset.mem_univ r)
      have h3 : ∑ r' : Fin n, ∑ j' : Fin p, B_irj i r' j' ≤
          ∑ i' : Fin n, ∑ r' : Fin n, ∑ j' : Fin p, B_irj i' r' j' :=
        Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_nn i' r' j')
          (Finset.mem_univ i)
      exact (hB_bd i r j (e G)).trans (h1.trans (h2.trans h3))
    have hC : ∃ C, ∀ G i k₁ j₁ k₂ j₂,
        |fderiv ℝ (fun M ↦ (fderiv ℝ (gM k) M (Matrix.single k₁ j₁ 1)).ofLp i) G
          (Matrix.single k₂ j₂ 1)| ≤ C := by
      have hfn_bd (i k₁ : Fin n) (j₁ : Fin p) (k₂ : Fin n) (j₂ : Fin p) :
          ∃ C_q : ℝ, 0 ≤ C_q ∧
            ∀ x : E, |fderiv ℝ (φE i k₁ j₁) x (eBasis n p k₂ j₂)| ≤ C_q := by
        let φ₂E : E → ℝ := fun x ↦ fderiv ℝ (φE i k₁ j₁) x (eBasis n p k₂ j₂)
        have hφ₂E_cont : Continuous φ₂E :=
          ((hφE_cd i k₁ j₁).continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hφ₂E_cs : HasCompactSupport φ₂E :=
          HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (eBasis n p k₂ j₂))
            ((hφE_cs i k₁ j₁).fderiv ℝ) (by simp)
        obtain ⟨C₀, hC₀⟩ :=
          hφ₂E_cs.isCompact.exists_bound_of_continuousOn hφ₂E_cont.continuousOn
        refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
        by_cases hx : φ₂E x = 0
        · have hx0 : fderiv ℝ (φE i k₁ j₁) x (eBasis n p k₂ j₂) = 0 := hx
          rw [hx0]; simp
        · exact le_trans (by simpa [Real.norm_eq_abs] using hC₀ x (subset_tsupport _ hx))
            (le_max_left _ _)
      choose C_q hC_nn hC_bd using hfn_bd
      refine ⟨∑ i : Fin n, ∑ k₁ : Fin n, ∑ j₁ : Fin p, ∑ k₂ : Fin n, ∑ j₂ : Fin p,
          C_q i k₁ j₁ k₂ j₂, fun G i k₁ j₁ k₂ j₂ ↦ ?_⟩
      have heq_f : (fun M ↦ (fderiv ℝ (gM k) M (Matrix.single k₁ j₁ 1)).ofLp i) =
          fun M ↦ φE i k₁ j₁ (e M) := funext fun M ↦ hφE_eq i k₁ j₁ M
      rw [heq_f, fderiv_comp_matToEuc (fun M ↦ φE i k₁ j₁ (e M)) G (Matrix.single k₂ j₂ 1),
        matToEuc_single]
      have heqE : (fun x ↦ φE i k₁ j₁ (e (e.symm x))) = φE i k₁ j₁ :=
        funext fun x ↦ by simp [e]
      rw [heqE]
      have s1 : C_q i k₁ j₁ k₂ j₂ ≤ ∑ j₂' : Fin p, C_q i k₁ j₁ k₂ j₂' :=
        Finset.single_le_sum (fun j₂' _ ↦ hC_nn i k₁ j₁ k₂ j₂') (Finset.mem_univ j₂)
      have s2 : ∑ j₂' : Fin p, C_q i k₁ j₁ k₂ j₂' ≤
          ∑ k₂' : Fin n, ∑ j₂' : Fin p, C_q i k₁ j₁ k₂' j₂' :=
        Finset.single_le_sum (fun k₂' _ ↦ Finset.sum_nonneg fun j₂' _ ↦ hC_nn i k₁ j₁ k₂' j₂')
          (Finset.mem_univ k₂)
      have s3 : ∑ k₂' : Fin n, ∑ j₂' : Fin p, C_q i k₁ j₁ k₂' j₂' ≤
          ∑ j₁' : Fin p, ∑ k₂' : Fin n, ∑ j₂' : Fin p, C_q i k₁ j₁' k₂' j₂' :=
        Finset.single_le_sum (fun j₁' _ ↦ Finset.sum_nonneg fun k₂' _ ↦
          Finset.sum_nonneg fun j₂' _ ↦ hC_nn i k₁ j₁' k₂' j₂') (Finset.mem_univ j₁)
      have s4 : ∑ j₁' : Fin p, ∑ k₂' : Fin n, ∑ j₂' : Fin p, C_q i k₁ j₁' k₂' j₂' ≤
          ∑ k₁' : Fin n, ∑ j₁' : Fin p, ∑ k₂' : Fin n, ∑ j₂' : Fin p, C_q i k₁' j₁' k₂' j₂' :=
        Finset.single_le_sum (fun k₁' _ ↦ Finset.sum_nonneg fun j₁' _ ↦
          Finset.sum_nonneg fun k₂' _ ↦ Finset.sum_nonneg fun j₂' _ ↦ hC_nn i k₁' j₁' k₂' j₂')
          (Finset.mem_univ k₁)
      have s5 : ∑ k₁' : Fin n, ∑ j₁' : Fin p, ∑ k₂' : Fin n, ∑ j₂' : Fin p,
            C_q i k₁' j₁' k₂' j₂' ≤
          ∑ i' : Fin n, ∑ k₁' : Fin n, ∑ j₁' : Fin p, ∑ k₂' : Fin n, ∑ j₂' : Fin p,
            C_q i' k₁' j₁' k₂' j₂' :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k₁' _ ↦
          Finset.sum_nonneg fun j₁' _ ↦ Finset.sum_nonneg fun k₂' _ ↦
          Finset.sum_nonneg fun j₂' _ ↦ hC_nn i' k₁' j₁' k₂' j₂') (Finset.mem_univ i)
      exact (hC_bd i k₁ j₁ k₂ j₂ (e G)).trans (s1.trans (s2.trans (s3.trans (s4.trans s5))))
    exact chiSquare_moment_bound_l2_smooth hcd (fun G ↦ hgE1 k (e G)) hB hC
  have hρ_out : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
    Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le
  have h_unif_gE : TendstoUniformly gE hE atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hρ_out hhE_lip.uniformContinuous
  have h_pt_gM (G : Matrix (Fin n) (Fin p) ℝ) :
      Tendsto (fun k ↦ gM k G) atTop (𝓝 (hM G)) :=
    h_unif_gE.tendsto_at (e G)
  have hgE_coord (k : ℕ) (i : Fin n) (x : E) :
      (gE k x).ofLp i = ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ (hE y).ofLp i) x := by
    have hconv_ex : ConvolutionExistsAt ((ρ k).normed volume) hE x (lsmul ℝ ℝ) volume :=
      (ρ k).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        (lsmul ℝ ℝ) (ρ k).integrable_normed.locallyIntegrable hhE_lip.continuous x
    change proj i (gE k x) = _
    dsimp [gE]
    rw [convolution_def, ((proj i).integral_comp_comm hconv_ex.integrable).symm, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [proj]
  have h_ae_diff_hE : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ hE x :=
    hhE_lip.ae_differentiableAt
  have h_ae_fd_coord (i r : Fin n) (j : Fin p) : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun k ↦ (fderiv ℝ (gE k) x (eBasis n p r j)).ofLp i) atTop
        (𝓝 ((fderiv ℝ hE x (eBasis n p r j)).ofLp i)) := by
    let hEi : E → ℝ := fun y ↦ (hE y).ofLp i
    have hhEi_lip : LipschitzWith K hEi := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      have h1 : ‖(hE a - hE b).ofLp i‖ ≤ ‖hE a - hE b‖ := PiLp.norm_apply_le (hE a - hE b) i
      rw [Real.dist_eq]
      simpa [hEi, dist_eq_norm] using h1.trans (hhE_lip.dist_le_mul a b)
    have hmoll := hhEi_lip.ae_tendsto_fderiv_normed_convolution_apply (μ := volume)
      hρ_out hρ_ratio (eBasis n p r j)
    filter_upwards [hmoll, h_ae_diff_hE] with x hx hdiff
    have hproj_g (k : ℕ) :
        fderiv ℝ ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] hEi) x (eBasis n p r j) =
          (fderiv ℝ (gE k) x (eBasis n p r j)).ofLp i := by
      have heq : ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] hEi) = fun y ↦ (gE k y).ofLp i :=
        funext fun y ↦ (hgE_coord k i y).symm
      rw [heq]
      have heq2 : (fun y ↦ (gE k y).ofLp i) = (proj i) ∘ (gE k) := rfl
      have hcomp := (proj i).hasFDerivAt.comp x
        (((hgE_cd k).differentiable two_ne_zero x).hasFDerivAt)
      rw [heq2, hcomp.fderiv]; rfl
    have hline : lineDeriv ℝ hEi x (eBasis n p r j) =
        (fderiv ℝ hE x (eBasis n p r j)).ofLp i := by
      have heq2 : hEi = (proj i) ∘ hE := rfl
      have hcomp := (proj i).hasFDerivAt.comp x hdiff.hasFDerivAt
      have hdiff_i : DifferentiableAt ℝ hEi x := hcomp.differentiableAt
      rw [hdiff_i.lineDeriv_eq_fderiv, heq2, hcomp.fderiv]; rfl
    rw [hline] at hx
    exact hx.congr fun k ↦ hproj_g k
  have h_ae_fd_all : ∀ᵐ G ∂μG n p, ∀ i r : Fin n, ∀ j : Fin p,
      Tendsto (fun k ↦ (fderiv ℝ (gM k) G (Matrix.single r j 1)).ofLp i) atTop
        (𝓝 ((fderiv ℝ hM G (Matrix.single r j 1)).ofLp i)) := by
    have hvol : ∀ᵐ x ∂(volume : Measure E), ∀ i r : Fin n, ∀ j : Fin p,
        Tendsto (fun k ↦ (fderiv ℝ (gE k) x (eBasis n p r j)).ofLp i) atTop
          (𝓝 ((fderiv ℝ hE x (eBasis n p r j)).ofLp i)) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro j
      exact h_ae_fd_coord i r j
    filter_upwards [ae_stdGaussianMatrix_of_ae_volume_euc hvol] with G hG i r j
    have heq1 (k : ℕ) : (fderiv ℝ (gM k) G (Matrix.single r j 1)).ofLp i =
        (fderiv ℝ (gE k) (e G) (eBasis n p r j)).ofLp i := by
      rw [fderiv_comp_matToEuc (gM k) G (Matrix.single r j 1), matToEuc_single]
      have heq : (fun x ↦ gM k (e.symm x)) = gE k := funext fun x ↦ by simp [gM, e]
      rw [heq]
    have heq2 : (fderiv ℝ hM G (Matrix.single r j 1)).ofLp i =
        (fderiv ℝ hE (e G) (eBasis n p r j)).ofLp i := by
      rw [fderiv_comp_matToEuc hM G (Matrix.single r j 1), matToEuc_single]
    rw [heq2]
    exact (hG i r j).congr fun k ↦ (heq1 k).symm
  have hgM_fd_bd (k : ℕ) (G : Matrix (Fin n) (Fin p) ℝ) (r : Fin n) (j : Fin p) :
      ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ≤ K := by
    rw [fderiv_comp_matToEuc (gM k) G (Matrix.single r j 1), matToEuc_single]
    have heq : (fun x ↦ gM k (e.symm x)) = gE k := funext fun x ↦ by simp [gM, e]
    rw [heq]
    calc ‖fderiv ℝ (gE k) (e G) (eBasis n p r j)‖
        ≤ ‖fderiv ℝ (gE k) (e G)‖ * ‖eBasis n p r j‖ := (fderiv ℝ (gE k) (e G)).le_opNorm _
      _ ≤ K * 1 := by
          rw [norm_eBasis]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hgE_lip k)) zero_le_one
      _ = K := mul_one _
  have hhM_fd_bd (G : Matrix (Fin n) (Fin p) ℝ) (r : Fin n) (j : Fin p) :
      ‖fderiv ℝ hM G (Matrix.single r j 1)‖ ≤ K := by
    rw [fderiv_comp_matToEuc hM G (Matrix.single r j 1), matToEuc_single]
    calc ‖fderiv ℝ hE (e G) (eBasis n p r j)‖
        ≤ ‖fderiv ℝ hE (e G)‖ * ‖eBasis n p r j‖ := (fderiv ℝ hE (e G)).le_opNorm _
      _ ≤ K * 1 := by
          rw [norm_eBasis]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hhE_lip) zero_le_one
      _ = K := mul_one _
  let dom_L : Matrix (Fin n) (Fin p) ℝ → ℝ :=
    fun G ↦ (p : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) +
      2 * (p : ℝ) * ((n : ℝ) * (K : ℝ)) ^ 2
  have hdom_L_int : Integrable dom_L (μG n p) :=
    ((integrable_const (p : ℝ)).add ((integrable_sum_sq_stdGaussianMatrix n p).const_mul 2)).add
      (integrable_const _)
  have hdom_L_nn (G : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ dom_L G := by
    dsimp [dom_L]
    have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hL_bound (k : ℕ) (G : Matrix (Fin n) (Fin p) ℝ) :
      ‖|(p : ℝ) * ‖gM k G‖ ^ 2 - ∑ j : Fin p,
          (⟪gM k G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (gM k) G (Matrix.single i j 1)).ofLp i) ^ 2|‖ ≤ dom_L G := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact norm_steinCol_bound (fun M ↦ hgE1 k (e M)) (hgM_fd_bd k G)
  have hhM_cont : Continuous hM := hhM_lip.continuous
  have hhM_L_int : Integrable (fun G ↦ |(p : ℝ) * ‖hM G‖ ^ 2 - ∑ j : Fin p,
      (⟪hM G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ hM G (Matrix.single i j 1)).ofLp i) ^ 2|) (μG n p) := by
    refine hdom_L_int.mono (aestronglyMeasurable_chiSquare_integrand hhM_cont)
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hdom_L_nn G)]
    exact norm_steinCol_bound hhM1 (hhM_fd_bd G)
  have hL_tendsto :
      Tendsto (fun k ↦ ∫ G, |(p : ℝ) * ‖gM k G‖ ^ 2 - ∑ j : Fin p,
          (⟪gM k G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (gM k) G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p)
        atTop
        (𝓝 (∫ G, |(p : ℝ) * ‖hM G‖ ^ 2 - ∑ j : Fin p,
            (⟪hM G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ hM G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p)) := by
    refine tendsto_integral_of_dominated_convergence dom_L
      (fun k ↦ aestronglyMeasurable_chiSquare_integrand ((hgE_cd k).continuous.comp e.continuous))
      hdom_L_int (fun k ↦ ae_of_all _ (hL_bound k)) ?_
    filter_upwards [h_ae_fd_all] with G hG
    refine ((tendsto_const_nhds.mul ((h_pt_gM G).norm.pow 2)).sub
      (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)).abs
    refine (((h_pt_gM G).inner tendsto_const_nhds).sub
      (tendsto_finsetSum Finset.univ fun i _ ↦ hG i i j)).pow 2
  have hR_tendsto :
      Tendsto (fun k ↦ ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) atTop
        (𝓝 (∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ hM G (Matrix.single r j 1)‖ ^ 2 ∂μG n p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) * (p : ℝ) * (K : ℝ) ^ 2)
      (fun k ↦ (Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_fderiv_apply_const ℝ (gM k)
            (Matrix.single r j 1)).norm.pow_const 2)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun G ↦ by
        rw [Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2
            ≤ ∑ _ : Fin n, ∑ _ : Fin p, (K : ℝ) ^ 2 :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hgM_fd_bd k G r j) 2
          _ = (n : ℝ) * (p : ℝ) * (K : ℝ) ^ 2 := by simp; ring) ?_
    filter_upwards [h_ae_fd_all] with G hG
    refine tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hvec : Tendsto (fun k ↦ fderiv ℝ (gM k) G (Matrix.single r j 1)) atTop
        (𝓝 (fderiv ℝ hM G (Matrix.single r j 1))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have heq (k : ℕ) : ‖fderiv ℝ (gM k) G (Matrix.single r j 1) -
          fderiv ℝ hM G (Matrix.single r j 1)‖ =
          Real.sqrt (∑ i : Fin n, ((fderiv ℝ (gM k) G (Matrix.single r j 1)).ofLp i -
            (fderiv ℝ hM G (Matrix.single r j 1)).ofLp i) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; rfl
      simp_rw [heq]
      have hlim_zero : Real.sqrt (∑ i : Fin n, ((fderiv ℝ hM G (Matrix.single r j 1)).ofLp i -
          (fderiv ℝ hM G (Matrix.single r j 1)).ofLp i) ^ 2) = 0 := by
        simp
      rw [← hlim_zero]
      refine (tendsto_finsetSum Finset.univ fun i _ ↦
        (((hG i r j).sub tendsto_const_nhds).pow 2)).sqrt
    exact hvec.norm.pow 2
  have hR_lim :
      Tendsto (fun k ↦ 9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) +
        ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (gM k) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p)) atTop
        (𝓝 (9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ hM G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) +
          ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ hM G (Matrix.single r j 1)‖ ^ 2 ∂μG n p))) :=
    Tendsto.const_mul 9
      ((Tendsto.const_mul (Real.sqrt p) (tendsto_const_nhds.add hR_tendsto).sqrt).add hR_tendsto)
  exact ⟨hhM_L_int, le_of_tendsto_of_tendsto hL_tendsto hR_lim (Eventually.of_forall hgM_smooth)⟩

private lemma chiSquare_l2_integrable_and_bound {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LocallyLipschitz f) (hf1 : ∀ G, ‖f G‖ ≤ 1)
    (hD_int : Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
        ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (μG n p)) :
    Integrable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|) (μG n p) ∧
      ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
          (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p ≤
        9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) +
          ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) := by
  let e := matToEuc n p
  let E := EuclideanSpace ℝ (Fin n × Fin p)
  let fE : E → EuclideanSpace ℝ (Fin n) := fun x ↦ f (e.symm x)
  have hfE_lip : LocallyLipschitz fE := hf_lip.comp e.symm.lipschitzWith.locallyLipschitz
  have hfE1 : ∀ x, ‖fE x‖ ≤ 1 := fun x ↦ hf1 (e.symm x)
  let χ₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ₀_cd : ContDiff ℝ 1 (χ₀ : E → ℝ) := χ₀.contDiff
  have hχ₀_cs : HasCompactSupport (fderiv ℝ (χ₀ : E → ℝ)) := χ₀.hasCompactSupport.fderiv ℝ
  obtain ⟨C_χ0, hC_χ0⟩ :=
    hχ₀_cs.isCompact.exists_bound_of_continuousOn
      ((hχ₀_cd.continuous_fderiv one_ne_zero).norm.continuousOn)
  have hC_χ : ∃ C_χ : ℝ, 0 ≤ C_χ ∧ ∀ y : E, ‖fderiv ℝ (χ₀ : E → ℝ) y‖ ≤ C_χ := by
    refine ⟨max C_χ0 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : fderiv ℝ (χ₀ : E → ℝ) y = 0
    · simp [hy]
    · have hle := hC_χ0 y (subset_tsupport _ hy)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      exact hle.trans (le_max_left _ _)
  obtain ⟨C_χ, hC_χ0_nn, hC_χ_bd⟩ := hC_χ
  have hχ₀_lip : LipschitzWith (Real.toNNReal C_χ) (χ₀ : E → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (hχ₀_cd.differentiable one_ne_zero) fun y ↦
      by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC_χ_bd y).trans (Real.le_coe_toNNReal _)
  let χ : ℕ → E → ℝ := fun m x ↦ χ₀ (((m : ℝ) + 1)⁻¹ • x)
  let hE : ℕ → E → EuclideanSpace ℝ (Fin n) := fun m x ↦ χ m x • fE x
  let hM : ℕ → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) := fun m G ↦ hE m (e G)
  have hχ_01 (m : ℕ) (x : E) : 0 ≤ χ m x ∧ χ m x ≤ 1 := ⟨χ₀.nonneg, χ₀.le_one⟩
  have hE1 (m : ℕ) (x : E) : ‖hE m x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hχ_01 m x).1]
    simpa only [one_mul] using mul_le_mul (hχ_01 m x).2 (hfE1 x) (norm_nonneg _) zero_le_one
  have hχ_cd (m : ℕ) : ContDiff ℝ 2 (χ m) :=
    χ₀.contDiff.comp ((contDiff_const (c := ((m : ℝ) + 1)⁻¹)).smul contDiff_id)
  have hχ_fd_le (m : ℕ) (x : E) : ‖fderiv ℝ (χ m) x‖ ≤ C_χ := by
    let Rm : ℝ := (m : ℝ) + 1
    have hRm : 1 ≤ Rm := by linarith [Nat.cast_nonneg (α := ℝ) m]
    let L : E →L[ℝ] E := Rm⁻¹ • ContinuousLinearMap.id ℝ E
    have hcomp : HasFDerivAt (χ m) ((fderiv ℝ (χ₀ : E → ℝ) (Rm⁻¹ • x)).comp L) x := by
      have h1 := ((hχ₀_cd.differentiable one_ne_zero) (Rm⁻¹ • x)).hasFDerivAt
      exact h1.comp x L.hasFDerivAt
    rw [hcomp.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hRm)
    exact (mul_le_mul (hC_χ_bd _) hL (norm_nonneg _) hC_χ0_nn).trans_eq (mul_one _)
  have hE_step (m : ℕ) :
      Integrable (fun G ↦ |(p : ℝ) * ‖hM m G‖ ^ 2 - ∑ j : Fin p,
          (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2|) (μG n p) ∧
        ∫ G, |(p : ℝ) * ‖hM m G‖ ^ 2 - ∑ j : Fin p,
            (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p ≤
          9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
              ‖fderiv ℝ (hM m) G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) +
            ∫ G, ∑ k : Fin n, ∑ j : Fin p,
              ‖fderiv ℝ (hM m) G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) := by
    let Rm : ℝ := (m : ℝ) + 1
    have hRm_pos : 0 < Rm := by positivity
    have hRm_ge1 : 1 ≤ Rm := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsupp_hE : Function.support (hE m) ⊆ closedBall 0 (2 * Rm) := by
      intro x hx
      rw [mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hx_out : χ₀.rOut ≤ dist (Rm⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        change 2 ≤ Rm⁻¹ * ‖x‖
        rw [le_inv_mul_iff₀ hRm_pos]
        linarith
      have hz : χ m x = 0 := χ₀.zero_of_le_dist hx_out
      exact hx (by simp [hE, hz])
    have hcs_hE : HasCompactSupport (hE m) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * Rm)) (isClosed_tsupport _)
        (closure_minimal hsupp_hE isClosed_closedBall)
    obtain ⟨Kball, hKball⟩ :=
      lipschitzOnWith_of_locallyLipschitz_isCompact hfE_lip (isCompact_closedBall 0 (2 * Rm + 1))
    let Km : ℝ≥0 := max (Real.toNNReal C_χ + Kball) 2
    have hhE_lip : LipschitzWith Km (hE m) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      by_cases hxy : 1 ≤ dist x y
      · have h2 : dist (hE m x) (hE m y) ≤ 2 := by
          rw [dist_eq_norm]
          exact (norm_sub_le _ _).trans (by linarith [hE1 m x, hE1 m y])
        have h2Km : (2 : ℝ) ≤ Km := by exact_mod_cast le_max_right (Real.toNNReal C_χ + Kball) 2
        calc dist (hE m x) (hE m y) ≤ 2 := h2
          _ ≤ 2 * dist x y := le_mul_of_one_le_right zero_le_two hxy
          _ ≤ Km * dist x y := mul_le_mul_of_nonneg_right h2Km dist_nonneg
      · push Not at hxy
        by_cases hx_out : x ∉ closedBall 0 (2 * Rm) ∧ y ∉ closedBall 0 (2 * Rm)
        · have hx0 : hE m x = 0 := by
            by_contra hne; exact hx_out.1 (hsupp_hE hne)
          have hy0 : hE m y = 0 := by
            by_contra hne; exact hx_out.2 (hsupp_hE hne)
          rw [hx0, hy0, dist_self]; positivity
        · have hxy_cb : x ∈ closedBall 0 (2 * Rm + 1) ∧ y ∈ closedBall 0 (2 * Rm + 1) := by
            rw [not_and_or, not_not, not_not] at hx_out
            rcases hx_out with hx | hy
            · refine ⟨(mem_closedBall.mp hx).trans (by linarith), ?_⟩
              rw [mem_closedBall, dist_comm]
              calc dist 0 y ≤ dist 0 x + dist x y := dist_triangle _ _ _
                _ ≤ 2 * Rm + 1 :=
                  add_le_add (by simpa [dist_comm] using mem_closedBall.mp hx) hxy.le
            · refine ⟨?_, (mem_closedBall.mp hy).trans (by linarith)⟩
              rw [mem_closedBall]
              calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle _ _ _
                _ ≤ 1 + 2 * Rm := add_le_add hxy.le (mem_closedBall.mp hy)
                _ = 2 * Rm + 1 := by ring
          have hχ_diff : |χ m x - χ m y| ≤ C_χ * dist x y := by
            have h1 := hχ₀_lip.dist_le_mul (Rm⁻¹ • x) (Rm⁻¹ • y)
            rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (by positivity)] at h1
            have hinv : Rm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRm_ge1
            have hC_eq : ((Real.toNNReal C_χ : ℝ≥0) : ℝ) = C_χ := Real.coe_toNNReal C_χ hC_χ0_nn
            rw [hC_eq] at h1
            calc |χ m x - χ m y| ≤ C_χ * (Rm⁻¹ * ‖x - y‖) := h1
              _ ≤ C_χ * (1 * dist x y) := by
                  rw [← dist_eq_norm]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hinv dist_nonneg) hC_χ0_nn
              _ = C_χ * dist x y := by rw [one_mul]
          have hf_diff : dist (fE x) (fE y) ≤ Kball * dist x y :=
            (lipschitzOnWith_iff_dist_le_mul.mp hKball) x hxy_cb.1 y hxy_cb.2
          have hsub : hE m x - hE m y = (χ m x - χ m y) • fE x + χ m y • (fE x - fE y) := by
            dsimp [hE]; rw [sub_smul, smul_sub]; abel
          have hnorm : dist (hE m x) (hE m y) ≤ (C_χ + Kball) * dist x y := by
            rw [dist_eq_norm, hsub]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hχ_01 m y).1,
              ← dist_eq_norm (fE x) (fE y)]
            calc |χ m x - χ m y| * ‖fE x‖ + χ m y * dist (fE x) (fE y)
                ≤ (C_χ * dist x y) * 1 + 1 * (Kball * dist x y) :=
                  add_le_add (mul_le_mul hχ_diff (hfE1 x) (norm_nonneg _) (by positivity))
                    (mul_le_mul (hχ_01 m y).2 hf_diff dist_nonneg zero_le_one)
              _ = (C_χ + Kball) * dist x y := by ring
          have hKm_le : C_χ + (Kball : ℝ) ≤ Km := by
            have h1 : (Real.toNNReal C_χ + Kball : ℝ≥0) ≤ Km := le_max_left _ _
            have h1' : ((Real.toNNReal C_χ : ℝ≥0) : ℝ) + Kball ≤ Km := by exact_mod_cast h1
            rwa [Real.coe_toNNReal C_χ hC_χ0_nn] at h1'
          exact hnorm.trans (mul_le_mul_of_nonneg_right hKm_le dist_nonneg)
    have hhM_lip : LipschitzWith Km (hM m) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro A B
      simpa [hM, e.dist_map] using hhE_lip.dist_le_mul (e A) (e B)
    have hcs_hM : HasCompactSupport (hM m) := hcs_hE.comp_homeomorph e.toHomeomorph
    exact chiSquare_l2_of_compact_lip hhM_lip (fun G ↦ hE1 m (e G)) hcs_hM
  have h_ae_diff_f : ∀ᵐ G ∂μG n p, DifferentiableAt ℝ f G := ae_differentiableAt_matrix hf_lip
  have h_ev_eq (G : Matrix (Fin n) (Fin p) ℝ) :
      ∀ᶠ m in atTop, hM m G = f G ∧ fderiv ℝ (hM m) G = fderiv ℝ f G := by
    obtain ⟨M0, hM0⟩ := exists_nat_gt ‖e G‖
    refine eventually_atTop.mpr ⟨M0, fun m hm ↦ ?_⟩
    have hlt : dist (e G) 0 < (m : ℝ) + 1 := by
      have : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [dist_zero_right]
      linarith
    have heq_nhds : hE m =ᶠ[𝓝 (e G)] fE := by
      refine eventually_of_mem (isOpen_ball.mem_nhds hlt) fun y hy ↦ ?_
      have hy1 : ((m : ℝ) + 1)⁻¹ • y ∈ closedBall (0 : E) χ₀.rIn := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hy_lt : ‖y‖ < (m : ℝ) + 1 := by simpa [mem_ball, dist_zero_right] using hy
        change ((m : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
        rw [inv_mul_le_one₀ (by positivity)]
        exact hy_lt.le
      simp only [hE, χ, χ₀.one_of_mem_closedBall hy1, one_smul]
    have heq_M : hM m =ᶠ[𝓝 G] f := by
      have hev := (e.continuous.continuousAt (x := G)).eventually heq_nhds
      filter_upwards [hev] with M hM'
      simpa [hM, fE, e] using hM'
    exact ⟨heq_M.eq_of_nhds, heq_M.fderiv_eq⟩
  have h_fd_m_le (m : ℕ) {G : Matrix (Fin n) (Fin p) ℝ} (hdiff : DifferentiableAt ℝ f G)
      (r : Fin n) (j : Fin p) :
      ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ≤
        C_χ + ‖fderiv ℝ f G (Matrix.single r j 1)‖ := by
    have hdiffE : DifferentiableAt ℝ fE (e G) :=
      (differentiableAt_comp_matToEuc f G).mp hdiff
    have hsmul : HasFDerivAt (hE m)
        (χ m (e G) • fderiv ℝ fE (e G) + (fderiv ℝ (χ m) (e G)).smulRight (fE (e G))) (e G) :=
      ((hχ_cd m).differentiable two_ne_zero (e G)).hasFDerivAt.smul hdiffE.hasFDerivAt
    rw [fderiv_comp_matToEuc (hM m) G (Matrix.single r j 1),
      fderiv_comp_matToEuc f G (Matrix.single r j 1)]
    have heq1 : (fun x ↦ hM m (e.symm x)) = hE m := funext fun x ↦ by simp [hM, e]
    have heq2 : (fun x ↦ f (e.symm x)) = fE := rfl
    rw [heq1, heq2, hsmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    rw [add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      calc |fderiv ℝ (χ m) (e G) (e (Matrix.single r j 1))| * ‖fE (e G)‖
          ≤ (‖fderiv ℝ (χ m) (e G)‖ * ‖e (Matrix.single r j 1)‖) * 1 :=
            mul_le_mul ((fderiv ℝ (χ m) (e G)).le_opNorm _) (hfE1 (e G)) (norm_nonneg _)
              (by positivity)
        _ ≤ (C_χ * 1) * 1 := by
            rw [matToEuc_single, norm_eBasis]
            gcongr
            exact hχ_fd_le m (e G)
        _ = C_χ := by ring
    · rw [norm_smul, Real.norm_of_nonneg (hχ_01 m (e G)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 m (e G)).2
  have h_fd_sq_le (m : ℕ) {G : Matrix (Fin n) (Fin p) ℝ} (hdiff : DifferentiableAt ℝ f G) :
      ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 ≤
        2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
          2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 := by
    calc ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2
        ≤ ∑ r : Fin n, ∑ j : Fin p,
            (2 * C_χ ^ 2 + 2 * ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (h_fd_m_le m hdiff r j) 2
          have h2 : (C_χ + ‖fderiv ℝ f G (Matrix.single r j 1)‖) ^ 2 ≤
              2 * C_χ ^ 2 + 2 * ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 := by
            nlinarith [sq_nonneg (C_χ - ‖fderiv ℝ f G (Matrix.single r j 1)‖)]
          exact h1.trans h2
      _ = 2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
            2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have h_lhs_le (m : ℕ) {G : Matrix (Fin n) (Fin p) ℝ} (hdiff : DifferentiableAt ℝ f G) :
      |(p : ℝ) * ‖hM m G‖ ^ 2 - ∑ j : Fin p,
          (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2| ≤
        (p : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) +
          2 * (n : ℝ) * (2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
            2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2) := by
    have h1 : ‖hM m G‖ ^ 2 ≤ 1 := by nlinarith [hE1 m (e G), norm_nonneg (hM m G)]
    have hpf : (p : ℝ) * ‖hM m G‖ ^ 2 ≤ p := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hsum_nn : 0 ≤ ∑ j : Fin p,
        (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : ∑ j : Fin p,
        (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2 ≤
        2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) +
          2 * (n : ℝ) * ∑ j : Fin p, ∑ i : Fin n,
            ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2 := by
      have hj (j : Fin p) :
          (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2 ≤
          2 * (∑ i : Fin n, (G i j) ^ 2) +
            2 * (n : ℝ) * ∑ i : Fin n, ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2 := by
        set a := ⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ
        set b := ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i
        have hab : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
        have ha : a ^ 2 ≤ ∑ i : Fin n, (G i j) ^ 2 := by
          have hcs := abs_real_inner_le_norm (hM m G) (WithLp.toLp 2 (fun i : Fin n ↦ G i j))
          have hle : |a| ≤ ‖WithLp.toLp 2 (fun i : Fin n ↦ G i j)‖ :=
            hcs.trans (by simpa using mul_le_mul_of_nonneg_right (hE1 m (e G)) (norm_nonneg _))
          have hsq : a ^ 2 ≤ ‖WithLp.toLp 2 (fun i : Fin n ↦ G i j)‖ ^ 2 := by
            rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          rwa [EuclideanSpace.real_norm_sq_eq] at hsq
        have hb : b ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2 := by
          have hcs := sum_sqrt_le_sqrt_card_mul_sum (Finset.univ : Finset (Fin n))
            (fun i _ ↦ sq_nonneg ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i))
          simp only [Real.sqrt_sq_eq_abs, Finset.card_univ, Fintype.card_fin] at hcs
          have hb_abs : |b| ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n,
              ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2) :=
            (Finset.abs_sum_le_sum_abs _ _).trans hcs
          have hb1 : b ^ 2 ≤ (n : ℝ) * ∑ i : Fin n,
              ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2 := by
            rw [← sq_abs b]
            calc |b| ^ 2 ≤ (Real.sqrt n * Real.sqrt (∑ i : Fin n,
                    ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
              _ = (n : ℝ) * ∑ i : Fin n,
                  ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          refine hb1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (Nat.cast_nonneg n))
          have hi := PiLp.norm_apply_le (fderiv ℝ (hM m) G (Matrix.single i j 1)) i
          rw [Real.norm_eq_abs] at hi
          rw [← sq_abs ((fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        linarith
      calc ∑ j : Fin p, (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2
          ≤ ∑ j : Fin p, (2 * (∑ i : Fin n, (G i j) ^ 2) +
              2 * (n : ℝ) * ∑ i : Fin n, ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hj j
        _ = 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) +
              2 * (n : ℝ) * ∑ j : Fin p, ∑ i : Fin n,
                ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ j : Fin p, ∑ i : Fin n, ‖fderiv ℝ (hM m) G (Matrix.single i j 1)‖ ^ 2 =
        ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 := Finset.sum_comm
    rw [hswap] at hsum_le
    have hfd_bound := h_fd_sq_le m hdiff
    have hmul_fd : 2 * (n : ℝ) * ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 ≤
        2 * (n : ℝ) * (2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
          2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hfd_bound (by positivity)
    have hG_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfd_nn : 0 ≤ ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htail_nn : 0 ≤ 2 * (n : ℝ) * (2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
        2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2) := by
      positivity
    rw [abs_le]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg ‖hM m G‖)]
    · linarith
  let dom_M_R : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    2 * (n : ℝ) * (p : ℝ) * C_χ ^ 2 +
      2 * ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2
  have hdom_M_R_int : Integrable dom_M_R (μG n p) :=
    (integrable_const _).add (hD_int.const_mul 2)
  let dom_M_L : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    (p : ℝ) + 2 * (∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2) + 2 * (n : ℝ) * dom_M_R G
  have hdom_M_L_int : Integrable dom_M_L (μG n p) :=
    ((integrable_const (p : ℝ)).add ((integrable_sum_sq_stdGaussianMatrix n p).const_mul 2)).add
      (hdom_M_R_int.const_mul (2 * (n : ℝ)))
  have hdom_M_L_nn (G : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ dom_M_L G := by
    dsimp [dom_M_L, dom_M_R]
    have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ r : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hf_int : Integrable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|) (μG n p) := by
    refine hdom_M_L_int.mono (aestronglyMeasurable_chiSquare_integrand hf_lip.continuous) ?_
    filter_upwards [h_ae_diff_f] with G hdiff
    obtain ⟨M0, hM0⟩ := eventually_atTop.mp (h_ev_eq G)
    have hM0_eq := hM0 M0 le_rfl
    have hle := h_lhs_le M0 hdiff
    rw [hM0_eq.1, hM0_eq.2] at hle
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hdom_M_L_nn G)]
    exact hle
  have hL_lim :
      Tendsto (fun m ↦ ∫ G, |(p : ℝ) * ‖hM m G‖ ^ 2 - ∑ j : Fin p,
          (⟪hM m G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ (hM m) G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p)
        atTop
        (𝓝 (∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
            (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2| ∂μG n p)) := by
    refine tendsto_integral_of_dominated_convergence dom_M_L
      (fun m ↦ (hE_step m).1.aestronglyMeasurable) hdom_M_L_int (fun m ↦ ?_) ?_
    · filter_upwards [h_ae_diff_f] with G hdiff
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact h_lhs_le m hdiff
    · refine ae_of_all _ fun G ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev_eq G] with m hm
      rw [hm.1, hm.2]
  have hR_lim :
      Tendsto (fun m ↦ ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) atTop
        (𝓝 (∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 ∂μG n p)) := by
    refine tendsto_integral_of_dominated_convergence dom_M_R
      (fun m ↦ (Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_fderiv_apply_const ℝ (hM m)
            (Matrix.single r j 1)).norm.pow_const 2)).aestronglyMeasurable)
      hdom_M_R_int (fun m ↦ ?_) ?_
    · filter_upwards [h_ae_diff_f] with G hdiff
      rw [Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact h_fd_sq_le m hdiff
    · refine ae_of_all _ fun G ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev_eq G] with m hm
      rw [hm.2]
  have hR_lim' :
      Tendsto (fun m ↦ 9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) +
        ∫ G, ∑ r : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ (hM m) G (Matrix.single r j 1)‖ ^ 2 ∂μG n p)) atTop
        (𝓝 (9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 ∂μG n p) +
          ∫ G, ∑ r : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ f G (Matrix.single r j 1)‖ ^ 2 ∂μG n p))) :=
    Tendsto.const_mul 9
      ((Tendsto.const_mul (Real.sqrt p) (tendsto_const_nhds.add hR_lim).sqrt).add hR_lim)
  exact ⟨hf_int, le_of_tendsto_of_tendsto hL_lim hR_lim'
    (Eventually.of_forall fun m ↦ (hE_step m).2)⟩

/-- Integrability of the `L²`-gradient Gaussian chi-square residual for locally Lipschitz maps. -/
theorem integrable_chiSquare_moment_l2 {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LocallyLipschitz f) (hf1 : ∀ G, ‖f G‖ ≤ 1)
    (hD_int : Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
        ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (TauCeti.Probability.stdGaussianMatrix n p)) :
    Integrable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|)
      (TauCeti.Probability.stdGaussianMatrix n p) :=
  (chiSquare_l2_integrable_and_bound hf_lip hf1 hD_int).1

/-- **Gaussian chi-square moment inequality (`L²`-gradient form, Bellec 2023, Theorem 7.2).**
For any locally Lipschitz `f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)` with `‖f‖ ≤ 1`
and `L²`-integrable partials under `stdGaussianMatrix n p`,
`𝔼[|p ‖f(G)‖² - ∑_j (⟨f(G), G_{·,j}⟩ - ∑_i ∂_{ij} f_i(G))²|] ≤
  9 * (√p * √(1 + 𝔼[∑_{k,j} ‖∂_{kj} f(G)‖²]) + 𝔼[∑_{k,j} ‖∂_{kj} f(G)‖²])`. -/
theorem chiSquare_moment_bound_l2 {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LocallyLipschitz f) (hf1 : ∀ G, ‖f G‖ ≤ 1)
    (hD_int : Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
        ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (TauCeti.Probability.stdGaussianMatrix n p)) :
    ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|
        ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
      9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix n p)) +
        ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
          ∂(TauCeti.Probability.stdGaussianMatrix n p)) :=
  (chiSquare_l2_integrable_and_bound hf_lip hf1 hD_int).2

/-- Non-degenerate non-smooth locally Lipschitz witness: the coordinatewise soft-clipping map
on the first matrix column scaled by `(n + 1) ^ (-1/2)` satisfies `‖f G‖ ≤ 1`,
`LocallyLipschitz f`, and `L²`-integrability of all partials under `stdGaussianMatrix n p`,
yielding `integrable_chiSquare_moment_l2` and `chiSquare_moment_bound_l2`. -/
theorem chiSquare_moment_bound_l2_softClip_witness (n p : ℕ) :
    let f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) := fun G ↦
      WithLp.toLp 2 fun i : Fin n ↦
        (Real.sqrt ((n : ℝ) + 1))⁻¹ *
          max (-1 : ℝ) (min 1 (if h : 0 < p then G i ⟨0, h⟩ else 0))
    (∀ G, ‖f G‖ ≤ 1) ∧ LocallyLipschitz f ∧
      Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
        ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (TauCeti.Probability.stdGaussianMatrix n p) ∧
      Integrable (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|)
        (TauCeti.Probability.stdGaussianMatrix n p) ∧
      ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
          (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|
          ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
        9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
            ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
              ∂(TauCeti.Probability.stdGaussianMatrix n p)) +
          ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
            ∂(TauCeti.Probability.stdGaussianMatrix n p)) := by
  intro f
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hclip_bd : ∀ u : ℝ, |max (-1 : ℝ) (min 1 u)| ≤ 1 := fun u ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf1 : ∀ G, ‖f G‖ ≤ 1 := fun G ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, (f G).ofLp i ^ 2
        ≤ ∑ _ : Fin n, ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [f]
          rw [mul_pow, ← sq_abs (max (-1 : ℝ) (min 1 _))]
          have hsq : |max (-1 : ℝ) (min 1 (if h : 0 < p then G i ⟨0, h⟩ else 0))| ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hclip_bd _) 2
          nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1))⁻¹]
      _ = (n : ℝ) / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_pow,
            Real.sq_sqrt hn1_pos.le, div_eq_mul_inv]
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) hn1_pos.le
  have hclip_lip : LipschitzWith 1 (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  have hf_lip1 : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro A B
    rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, ← (matToEuc n p).norm_map (A - B),
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    calc ∑ i : Fin n, ((f A - f B).ofLp i) ^ 2
        ≤ ∑ i : Fin n, ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 *
            (if h : 0 < p then (A i ⟨0, h⟩ - B i ⟨0, h⟩) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ((f A).ofLp i - (f B).ofLp i) ^ 2 ≤ _
          dsimp [f]
          rw [← mul_sub, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          split_ifs with hp
          · have h1 := hclip_lip.dist_le_mul (A i ⟨0, hp⟩) (B i ⟨0, hp⟩)
            rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
            rw [← sq_abs (max (-1 : ℝ) (min 1 (A i ⟨0, hp⟩)) - max (-1 : ℝ) (min 1 (B i ⟨0, hp⟩))),
              ← sq_abs (A i ⟨0, hp⟩ - B i ⟨0, hp⟩)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          · simp
      _ ≤ ∑ i : Fin n, 1 * ∑ j : Fin p, ((A - B) i j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hinv_le : ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 ≤ 1 := by
            rw [inv_pow, Real.sq_sqrt hn1_pos.le]
            exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hs_le : (if h : 0 < p then (A i ⟨0, h⟩ - B i ⟨0, h⟩) ^ 2 else 0) ≤
              ∑ j : Fin p, ((A - B) i j) ^ 2 := by
            split_ifs with hp
            · exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((A - B) i j))
                (Finset.mem_univ (⟨0, hp⟩ : Fin p))
            · exact Finset.sum_nonneg fun j _ ↦ sq_nonneg ((A - B) i j)
          exact mul_le_mul hinv_le hs_le (by split_ifs <;> positivity) zero_le_one
      _ = ∑ i : Fin n, ∑ j : Fin p, ((matToEuc n p (A - B)).ofLp (i, j)) ^ 2 := by simp [matToEuc]
  have hsingle_norm (k : Fin n) (j : Fin p) : ‖Matrix.single k j (1 : ℝ)‖ ≤ 1 := by
    rw [← (matToEuc n p).norm_map, matToEuc_single, norm_eBasis]
  have hD_int : Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
      ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (μG n p) := by
    refine Integrable.of_bound ?_ ((n : ℝ) * (p : ℝ)) (ae_of_all _ fun G ↦ ?_)
    · exact (Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ
        fun j _ ↦ ((measurable_fderiv_apply_const ℝ f
          (Matrix.single k j 1)).norm.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
          ≤ ∑ _ : Fin n, ∑ _ : Fin p, (1 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : ‖fderiv ℝ f G (Matrix.single k j 1)‖ ≤ 1 :=
              ((fderiv ℝ f G).le_opNorm _).trans
                ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf_lip1) (hsingle_norm k j)
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (n : ℝ) * (p : ℝ) := by simp
  exact ⟨hf1, hf_lip1.locallyLipschitz, hD_int,
    integrable_chiSquare_moment_l2 hf_lip1.locallyLipschitz hf1 hD_int,
    chiSquare_moment_bound_l2 hf_lip1.locallyLipschitz hf1 hD_int⟩

end L2ChiSquare

end ProbabilityTheory
