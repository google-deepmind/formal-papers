module

public import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Lipschitz Bowl Approximations, Gaussian Prior Tilting, and Cube Partitioning

This module provides the analytical approximation toolkit for the Le Cam–Hájek local asymptotic
minimax theorem: Lipschitz sublevel-distance minorants (`ProbabilityTheory.bowlStepApprox`),
centered multivariate Gaussian prior-posterior covariance identities
(`ProbabilityTheory.lamPriorCov`, `ProbabilityTheory.lamPostCov`, `ProbabilityTheory.lamMargCov`)
with Anderson-shift bounds, and measurable grid partitioning of `[-R, R]^{I₀}`
(`ProbabilityTheory.lamCube`, `ProbabilityTheory.lamSubCube`,
`ProbabilityTheory.lamSubCubeCenter`).

## Main declarations

* `ProbabilityTheory.bowlStepApprox`, `ProbabilityTheory.bowlStepApprox_def`: Lipschitz minorant
  approximating `min b (W u)` monotonically from below while preserving `IsBowlShaped` termwise.
* `ProbabilityTheory.lamPriorCov`, `ProbabilityTheory.lamPostCov`, `ProbabilityTheory.lamMargCov`:
  Gaussian prior, posterior, and marginal covariances and their Anderson shift inequality
  (`ProbabilityTheory.anderson_tilted_gaussian_le`,
  `ProbabilityTheory.exists_tau_bowl_min_le`).
* `ProbabilityTheory.lamCube`, `ProbabilityTheory.lamSubCube`,
  `ProbabilityTheory.lamSubCubeCenter`, `ProbabilityTheory.lamSubCube_partition`,
  `ProbabilityTheory.tail_exp_integrableOn_and_tonelli`:
  cube exhaustion, finite subcube partitioning, and exponential tilt integrability.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section MinimaxApproximation


private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪A.transpose.toEuclideanLin x, y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_mul_apply {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma integrable_and_integral_exp_lin_of_hasLaw {I₀ E' : Type*} [Fintype I₀]
    [DecidableEq I₀] [MeasurableSpace E'] (μ : Measure E')
    {Z : E' → EuclideanSpace ℝ I₀} {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 I_mat) μ) (h : EuclideanSpace ℝ I₀) :
    Integrable (fun x ↦ Real.exp (⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)) μ ∧
      ∫ x, Real.exp (⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2) ∂μ = 1 := by
  let σ_sq : ℝ≥0 := ⟨⟪h, I_mat.toEuclideanLin h⟫, by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI.dotProduct_mulVec_nonneg h.ofLp⟩
  have hv : (⟨h.ofLp ⬝ᵥ I_mat.mulVec h.ofLp, hI.dotProduct_mulVec_nonneg h.ofLp⟩ : ℝ≥0) =
      σ_sq := by
    ext; exact (Matrix.inner_toEuclideanCLM I_mat h h).symm.trans
      (congrArg (⟪h, ·⟫) (Matrix.toEuclideanCLM_apply I_mat h))
  have hproj' : HasLaw (fun x ↦ ⟪Z x, h⟫) (gaussianReal 0 σ_sq) μ := by
    simpa [inner_zero_left, hv] using hasLaw_inner_right_multivariateGaussian hI hZ h
  have hfun : (fun x ↦ ⟪Z x, h⟫ + -(σ_sq : ℝ) / 2) =
      fun x ↦ ⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2 := by
    ext x; rw [show (σ_sq : ℝ) = ⟪h, I_mat.toEuclideanLin h⟫ from rfl, real_inner_comm]; ring
  have hlin_law : HasLaw (fun x ↦ ⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)
      (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) μ := by
    simpa [hfun] using gaussianReal_add_const hproj' (-(σ_sq : ℝ) / 2)
  refine ⟨by simpa [one_mul] using
      hlin_law.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(σ_sq : ℝ) / 2) 1), ?_⟩
  rw [← Function.comp_def,
    hlin_law.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
  exact integral_exp_gaussianReal_neg_half_var σ_sq

open TauCeti.Probability (multivariateGaussianPDF multivariateGaussianPDFReal
  multivariateGaussian_eq_withDensity multivariateGaussianPDFReal_def multivariateGaussianPDF_def
  multivariateGaussianPDFReal_pos multivariateGaussianPDFReal_nonneg
  measurable_multivariateGaussianPDF)

private noncomputable def bowlStepTerm {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) (b : ℝ) (M : ℕ) (δ : ℝ) (k : Fin M) (u : E) : ℝ :=
  @ite _ {v : E | W v ≤ ((k : ℕ) + 1 : ℝ) / (M : ℝ) * b}.Nonempty
    (Classical.propDecidable _)
    (min 1 (Metric.infDist u {v : E | W v ≤ ((k : ℕ) + 1 : ℝ) / (M : ℝ) * b} / δ)) 1

/-- Lipschitz step-sum approximation to `min b (W u)` using `M` levels and sublevel distance
smoothing width `δ > 0`. -/
noncomputable def bowlStepApprox {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) (b : ℝ) (M : ℕ) (δ : ℝ) (u : E) : ℝ :=
  (b / (M : ℝ)) * ∑ k : Fin M, bowlStepTerm W b M δ k u

/-- Definitional equality for `bowlStepApprox`. -/
theorem bowlStepApprox_def {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) (b : ℝ) (M : ℕ) (δ : ℝ) :
    bowlStepApprox W b M δ = fun u ↦ (b / (M : ℝ)) * ∑ k : Fin M,
      @ite _ {v : E | W v ≤ ((k : ℕ) + 1 : ℝ) / (M : ℝ) * b}.Nonempty
        (Classical.propDecidable _)
        (min 1 (Metric.infDist u {v : E | W v ≤ ((k : ℕ) + 1 : ℝ) / (M : ℝ) * b} / δ)) 1 := by
  rfl

private lemma bowlStepTerm_nonneg {E : Type*} [PseudoMetricSpace E]
    {W : E → ℝ} {b : ℝ} {M : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : Fin M) (u : E) :
    0 ≤ bowlStepTerm W b M δ k u := by
  dsimp only [bowlStepTerm]; split_ifs
  · exact le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδ.le)
  · exact zero_le_one

private lemma bowlStepTerm_le_one {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) (b : ℝ) (M : ℕ) (δ : ℝ) (k : Fin M) (u : E) :
    bowlStepTerm W b M δ k u ≤ 1 := by
  dsimp only [bowlStepTerm]; split_ifs <;> [exact min_le_left 1 _; exact le_rfl]

private lemma bowlStepTerm_isBowlShaped {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : IsBowlShaped W) {b : ℝ} (_hb : 0 ≤ b) {M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (k : Fin M) : IsBowlShaped (bowlStepTerm W b M δ k) := by
  let S : Set E := {v | W v ≤ ((k : ℕ) + 1 : ℝ) / (M : ℝ) * b}
  rw [isBowlShaped_iff]
  refine ⟨fun u ↦ bowlStepTerm_nonneg hδ k u, fun a ha ↦ ?_⟩
  by_cases hS : S.Nonempty
  · rcases le_or_gt 1 a with ha1 | ha1
    · rw [show {u | bowlStepTerm W b M δ k u ≤ a} = Set.univ from
        eq_univ_iff_forall.mpr fun u ↦ (bowlStepTerm_le_one W b M δ k u).trans ha1]
      exact ⟨isClosed_univ, convex_univ,
        fun u _ ↦ (bowlStepTerm_le_one W b M δ k (-u)).trans ha1⟩
    · have heq : {u | bowlStepTerm W b M δ k u ≤ a} = {u | Metric.infDist u S ≤ a * δ} := by
        ext u; simp only [mem_ofPred_eq]; dsimp only [bowlStepTerm]
        split_ifs with hS'
        · rw [min_le_iff, div_le_iff₀ hδ]
          exact ⟨fun h ↦ h.resolve_left (not_le.mpr ha1), fun h ↦ Or.inr h⟩
        · exact absurd hS hS'
      rw [heq]
      refine ⟨isClosed_Iic.preimage (Metric.lipschitz_infDist_pt S).continuous, ?_, fun u hu ↦ ?_⟩
      · intro u hu v hv t₁ t₂ ht₁ ht₂ hsum
        rw [mem_ofPred_eq] at hu hv ⊢
        refine le_iff_forall_pos_lt_add.mpr fun ε hε ↦ ?_
        obtain ⟨s₁, hs₁, hds₁⟩ :=
          (Metric.infDist_lt_iff hS).mp (hu.trans_lt (lt_add_of_pos_right _ hε))
        obtain ⟨s₂, hs₂, hds₂⟩ :=
          (Metric.infDist_lt_iff hS).mp (hv.trans_lt (lt_add_of_pos_right _ hε))
        refine (Metric.infDist_le_dist_of_mem
          (hW.convex_sublevel _ hs₁ hs₂ ht₁ ht₂ hsum)).trans_lt ?_
        have htri : dist (t₁ • u + t₂ • v) (t₁ • s₁ + t₂ • s₂) ≤
            t₁ * dist u s₁ + t₂ * dist v s₂ := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
            show (t₁ • u + t₂ • v) - (t₁ • s₁ + t₂ • s₂) = t₁ • (u - s₁) + t₂ • (v - s₂) by
              simp [smul_sub]; abel]
          calc ‖t₁ • (u - s₁) + t₂ • (v - s₂)‖
            _ ≤ ‖t₁ • (u - s₁)‖ + ‖t₂ • (v - s₂)‖ := norm_add_le _ _
            _ = t₁ * ‖u - s₁‖ + t₂ * ‖v - s₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
        refine htri.trans_lt ?_
        have h1 : t₁ * dist u s₁ + t₂ * dist v s₂ < t₁ * (a * δ + ε) + t₂ * (a * δ + ε) := by
          rcases eq_or_lt_of_le ht₁ with rfl | ht1
          · simpa [show t₂ = 1 by linarith] using hds₂
          · linarith [mul_lt_mul_of_pos_left hds₁ ht1, mul_le_mul_of_nonneg_left hds₂.le ht₂]
        simpa [← add_mul, hsum, one_mul] using h1
      · have hneg : Neg.neg '' S = S := by
          ext v; simp only [mem_image, mem_ofPred_eq, S]
          exact ⟨fun ⟨w, hw, hwe⟩ ↦ hwe ▸ hW.symm_sublevel _ hw,
            fun hv ↦ ⟨-v, hW.symm_sublevel _ hv, neg_neg v⟩⟩
        have hu' : Metric.infDist u S ≤ a * δ := (Set.ext_iff.mp heq u).mp hu
        refine (Set.ext_iff.mp heq (-u)).mpr ?_
        change Metric.infDist (-u) S ≤ a * δ
        rwa [← hneg, Metric.infDist_image (Isometry.of_dist_eq dist_neg_neg)]
  · have hconst (u) : bowlStepTerm W b M δ k u = 1 := by
      dsimp [bowlStepTerm]; split_ifs with hS'
      · exact absurd hS' hS
      · rfl
    simp_rw [hconst]
    rcases le_or_gt 1 a with ha1 | ha1
    · rw [show {u : E | (1 : ℝ) ≤ a} = Set.univ from eq_univ_iff_forall.mpr fun _ ↦ ha1]
      exact ⟨isClosed_univ, convex_univ, fun _ _ ↦ ha1⟩
    · rw [show {u : E | (1 : ℝ) ≤ a} = ∅ from eq_empty_of_forall_notMem fun _ h ↦
        not_lt_of_ge h ha1]
      exact ⟨isClosed_empty, convex_empty, fun _ h ↦ absurd h (not_le_of_gt ha1)⟩

/-- Nonnegativity of `bowlStepApprox` when `0 ≤ b` and `0 < δ`. -/
theorem bowlStepApprox_nonneg {E : Type*} [PseudoMetricSpace E]
    {W : E → ℝ} {b : ℝ} (hb : 0 ≤ b) {M : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : E) :
    0 ≤ bowlStepApprox W b M δ u :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ bowlStepTerm_nonneg hδ k u)

/-- Pointwise minorant bound `bowlStepApprox W b M δ u ≤ min b (W u)`. -/
theorem bowlStepApprox_le_min {E : Type*} [PseudoMetricSpace E]
    {W : E → ℝ} (hW_nn : ∀ v, 0 ≤ W v) {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 1 ≤ M)
    {δ : ℝ} (_hδ : 0 < δ) (u : E) :
    bowlStepApprox W b M δ u ≤ min b (W u) := by
  have hM_pos : (0 : ℝ) < M := by positivity
  refine le_min ?_ ?_
  · calc bowlStepApprox W b M δ u ≤ (b / M) * ∑ _k : Fin M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ bowlStepTerm_le_one W b M δ k u)
            (by positivity)
      _ = b := by simp [hM_pos.ne']
  · let s : Finset (Fin M) := Finset.univ.filter fun k ↦ ((k : ℕ) + 1 : ℝ) / M * b < W u
    have hterm_le (k : Fin M) : bowlStepTerm W b M δ k u ≤ if k ∈ s then 1 else 0 := by
      by_cases hk : k ∈ s
      · split_ifs; exact bowlStepTerm_le_one W b M δ k u
      · split_ifs
        have hW_le : W u ≤ ((k : ℕ) + 1 : ℝ) / M * b := by simpa [s] using hk
        dsimp only [bowlStepTerm]
        split_ifs with hS
        · rw [Metric.infDist_zero_of_mem hW_le]; simp
        · exact absurd ⟨u, hW_le⟩ hS
    have hsum_le : ∑ k : Fin M, bowlStepTerm W b M δ k u ≤ (s.card : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (by simp)
    rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
    · calc bowlStepApprox W b M δ u ≤ (b / M) * (s.card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 0 := by simp [hs0]
        _ ≤ W u := hW_nn u
    · let k_max : Fin M := s.max' (Finset.card_pos.mp hs_pos)
      have hcard_le : s.card ≤ (k_max : ℕ) + 1 :=
        (Finset.card_le_card (s := s) (t := Finset.Iic k_max) fun k hk ↦
          Finset.mem_Iic.mpr (Finset.le_max' s k hk)).trans_eq (by simp [Fin.card_Iic])
      have hk_max : ((k_max : ℕ) + 1 : ℝ) / M * b < W u :=
        (Finset.mem_filter.mp (Finset.max'_mem s (Finset.card_pos.mp hs_pos))).2
      calc bowlStepApprox W b M δ u ≤ (b / M) * (s.card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (b / M) * ((k_max : ℕ) + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (by positivity)
        _ = ((k_max : ℕ) + 1 : ℝ) / M * b := by ring
        _ ≤ W u := hk_max.le

private lemma stepIndicator_sum_ge {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb : 0 < b) (w : ℝ) :
    min b w - b / M ≤
      (b / M) * ∑ k : Fin M, (if ((k : ℕ) + 1 : ℝ) / M * b < w then (1 : ℝ) else 0) := by
  let s : Finset (Fin M) := Finset.univ.filter fun k ↦ ((k : ℕ) + 1 : ℝ) / M * b < w
  rw [show (∑ k : Fin M, (if ((k : ℕ) + 1 : ℝ) / M * b < w then (1 : ℝ) else 0)) = (s.card : ℝ)
    by simp [s]]
  by_cases hcard : s.card = M
  · have hM_pos : (0 : ℝ) < M := by positivity
    rw [hcard]; have hbm : b / (M : ℝ) * (M : ℝ) = b := by field_simp
    linarith [min_le_left b w, show (0 : ℝ) ≤ b / M from by positivity]
  · let k₀ : Fin M := ⟨s.card, lt_of_le_of_ne (by simpa using Finset.card_le_univ s) hcard⟩
    have hk₀_not : k₀ ∉ s := by
      intro hk₀
      have hsub : Finset.Iic k₀ ⊆ s := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show ((j : ℕ) + 1 : ℝ) / M * b ≤ ((k₀ : ℕ) + 1 : ℝ) / M * b by
          gcongr; exact Fin.le_def.mp (Finset.mem_Iic.mp hj)).trans_lt
          (Finset.mem_filter.mp hk₀).2⟩
      linarith [Finset.card_le_card hsub,
        show (Finset.Iic k₀).card = s.card + 1 by simp [k₀, Fin.card_Iic]]
    have hw_le : w ≤ ((k₀ : ℕ) + 1 : ℝ) / M * b := by simpa [s] using hk₀_not
    have hk₀_eq : ((k₀ : ℕ) + 1 : ℝ) / M * b = (b / M) * (s.card : ℝ) + b / M := by
      simp [k₀]; ring
    linarith [min_le_right b w]

/-- Global `(b / δ)`-Lipschitz bound for `bowlStepApprox`. -/
theorem bowlStepApprox_lipschitz {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) {b : ℝ} (hb : 0 ≤ b) {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) (u v : E) :
    |bowlStepApprox W b M δ u - bowlStepApprox W b M δ v| ≤ (b / δ) * dist u v := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmin (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith)]
      linarith [le_abs_self (x - y)]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), neg_sub]
      linarith [neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_right hy]
  have hterm (k : Fin M) :
      |bowlStepTerm W b M δ k u - bowlStepTerm W b M δ k v| ≤ dist u v / δ := by
    dsimp only [bowlStepTerm]; split_ifs with hS
    · refine (hmin _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
        ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
         sub_le_iff_le_add'.mpr (by rw [dist_comm u v]; exact Metric.infDist_le_infDist_add_dist)⟩)
        hδ.le
    · simp only [sub_self, abs_zero]; positivity
  dsimp only [bowlStepApprox]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (b / M) * |∑ k : Fin M, (bowlStepTerm W b M δ k u - bowlStepTerm W b M δ k v)|
    _ ≤ (b / M) * ∑ k : Fin M, |bowlStepTerm W b M δ k u - bowlStepTerm W b M δ k v| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (b / M) * ∑ _k : Fin M, (dist u v / δ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
    _ = (b / δ) * dist u v := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

/-- Continuity of `bowlStepApprox`. -/
theorem bowlStepApprox_continuous {E : Type*} [PseudoMetricSpace E]
    (W : E → ℝ) {b : ℝ} (hb : 0 ≤ b) {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (bowlStepApprox W b M δ) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (b / δ + 1), by positivity, fun {v} hv ↦ ?_⟩
  rw [Real.dist_eq]
  calc |bowlStepApprox W b M δ v - bowlStepApprox W b M δ u|
    _ ≤ (b / δ) * dist v u := bowlStepApprox_lipschitz W hb hM hδ v u
    _ ≤ (b / δ + 1) * dist v u := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (b / δ + 1) * (ε / (b / δ + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Anderson shift inequality for `bowlStepApprox` under a centered Gaussian law. -/
theorem bowlStepApprox_le_integral_sub {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (m x : EuclideanSpace ℝ I₀) {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef) :
    ∫ h, bowlStepApprox W b M δ h ∂(multivariateGaussian 0 S) ≤
      ∫ h, bowlStepApprox W b M δ (x - h) ∂(multivariateGaussian m S) := by
  have hint_0 (k : Fin M) :
      Integrable (fun h ↦ bowlStepTerm W b M δ k h) (multivariateGaussian 0 S) :=
    Integrable.of_bound
      ((bowlStepTerm_isBowlShaped hW hb hδ k).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (bowlStepTerm_nonneg hδ k h)]
        exact bowlStepTerm_le_one W b M δ k h)
  have hint_m (k : Fin M) :
      Integrable (fun h ↦ bowlStepTerm W b M δ k (x - h)) (multivariateGaussian m S) :=
    Integrable.of_bound
      (((bowlStepTerm_isBowlShaped hW hb hδ k).measurable).comp (by fun_prop)
        ).aestronglyMeasurable 1 (ae_of_all _ fun h ↦ by
          rw [Real.norm_of_nonneg (bowlStepTerm_nonneg hδ k _)]
          exact bowlStepTerm_le_one W b M δ k _)
  dsimp only [bowlStepApprox]
  simp_rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ hint_0 k),
    integral_finsetSum _ (fun k _ ↦ hint_m k)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  simpa only [min_eq_right (bowlStepTerm_le_one W b M δ k _)] using
    (bowlStepTerm_isBowlShaped hW hb hδ k).le_integral_sub_of_multivariateGaussian
      zero_le_one m x hS

/-- Existence of smoothing width `δ > 0` approximating `∫ min b (W h) ∂γ` within `η`. -/
theorem exists_delta_bowlStepApprox_integral {I₀ : Type*} [Fintype I₀]
    (γ : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure γ]
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 < b)
    {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : b / (M : ℝ) < η) :
    ∃ δ > 0, ∫ h, min b (W h) ∂γ - η ≤ ∫ h, bowlStepApprox W b M δ h ∂γ := by
  let δn : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hδn_pos (j : ℕ) : 0 < δn j := by dsimp [δn]; positivity
  let step : EuclideanSpace ℝ I₀ → ℝ := fun u ↦
    (b / M) * ∑ k : Fin M, if ((k : ℕ) + 1 : ℝ) / M * b < W u then 1 else 0
  have hlim :
      Tendsto (fun j ↦ ∫ h, bowlStepApprox W b M (δn j) h ∂γ) atTop (𝓝 (∫ h, step h ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ b)
      (fun j ↦ (bowlStepApprox_continuous W hb.le hM (hδn_pos j)).measurable.aestronglyMeasurable)
      (integrable_const b) (fun j ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · rw [Real.norm_of_nonneg (bowlStepApprox_nonneg hb.le (hδn_pos j) u)]
      exact (bowlStepApprox_le_min hW.nonneg hb hM (hδn_pos j) u).trans (min_le_left b (W u))
    · refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
      let S := {v : EuclideanSpace ℝ I₀ | W v ≤ ((k : ℕ) + 1 : ℝ) / M * b}
      by_cases hlt : ((k : ℕ) + 1 : ℝ) / M * b < W u
      · rw [ite_eq_left hlt]
        by_cases hS : S.Nonempty
        · have hu_pos : 0 < Metric.infDist u S :=
            ((hW.isClosed_sublevel _).notMem_iff_infDist_pos hS).1 (by simpa [S] using hlt)
          obtain ⟨J, hJ⟩ := exists_nat_gt (1 / Metric.infDist u S)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop J] with j hj
          have hinv : 1 ≤ Metric.infDist u S / δn j := by
            dsimp [δn]; rw [div_inv_eq_mul, ← inv_le_iff_one_le_mul₀' hu_pos]
            exact ((one_div (Metric.infDist u S)) ▸ hJ.le).trans
              (by exact_mod_cast hj.trans (Nat.le_succ j))
          dsimp only [bowlStepTerm]; split_ifs with hS'
          · rw [min_eq_left hinv]
          · exact absurd hS hS'
        · exact tendsto_const_nhds.congr fun j ↦ by
            dsimp [bowlStepTerm]; split_ifs with hS' <;> [exact absurd hS' hS; rfl]
      · rw [ite_eq_right hlt]
        have hu_mem : u ∈ S := by simpa [S] using le_of_not_gt hlt
        exact tendsto_const_nhds.congr fun j ↦ by
          dsimp only [bowlStepTerm]; split_ifs with hS'
          · rw [Metric.infDist_zero_of_mem hu_mem]; simp
          · exact absurd ⟨u, hu_mem⟩ hS'
  have hstep_int : Integrable step γ := by
    refine Integrable.of_bound ?_ b (ae_of_all _ fun u ↦ ?_)
    · refine (Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (measurableSet_lt measurable_const hW.measurable)
          measurable_const measurable_const) _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num))]
      calc step u ≤ (b / M) * ∑ _k : Fin M, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num)
              (by positivity)
        _ = b := by
          have hMp : (0 : ℝ) < M := by positivity
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_mul_cancel₀ _ hMp.ne']
  have hmin_int : Integrable (fun h ↦ min b (W h)) γ :=
    Integrable.of_bound (measurable_const.min hW.measurable).aestronglyMeasurable b
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (le_min hb.le (hW.nonneg u))]; exact min_le_left b (W u))
  have hle_int : ∫ h, min b (W h) ∂γ - b / M ≤ ∫ h, step h ∂γ := by
    calc ∫ h, min b (W h) ∂γ - b / M
      _ = ∫ h, (min b (W h) - b / M) ∂γ := by
        rw [integral_sub hmin_int (integrable_const _), integral_const]; simp
      _ ≤ ∫ h, step h ∂γ := integral_mono (hmin_int.sub (integrable_const _)) hstep_int
        fun u ↦ stepIndicator_sum_ge hM hb (W u)
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).1 (∫ h, min b (W h) ∂γ - η) (by linarith)).exists
  exact ⟨δn j, hδn_pos j, hj.le⟩

/-- Diagonal Gaussian prior covariance `τ^2 I` used in the Le Cam–Hájek minimax prior tilt. -/
noncomputable def lamPriorCov (I₀ : Type*) [DecidableEq I₀] (τ : ℝ) :
    Matrix I₀ I₀ ℝ := (τ ^ 2) • (1 : Matrix I₀ I₀ ℝ)

private noncomputable def lamAmat {I₀ : Type*} [DecidableEq I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (τ : ℝ) : Matrix I₀ I₀ ℝ :=
  I₀_mat + (τ⁻¹ ^ 2) • (1 : Matrix I₀ I₀ ℝ)

/-- Posterior covariance `(I₀ + τ^{-2} I)⁻¹` under a Gaussian prior `N(0, τ^2 I)`. -/
noncomputable def lamPostCov {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (τ : ℝ) : Matrix I₀ I₀ ℝ := (lamAmat I₀_mat τ)⁻¹

/-- Marginal covariance `τ^2 I₀^2 + I₀` under a Gaussian prior `N(0, τ^2 I)`. -/
noncomputable def lamMargCov {I₀ : Type*} [Fintype I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (τ : ℝ) : Matrix I₀ I₀ ℝ :=
  (τ ^ 2) • (I₀_mat * I₀_mat) + I₀_mat

/-- Positive definiteness of the prior, posterior, and marginal covariances `lamPriorCov`,
`lamPostCov`, and `lamMargCov` whenever `I₀_mat.PosDef` and `0 < τ`. -/
theorem lamTilt_posDef {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (lamPriorCov I₀ τ).PosDef ∧ (lamPostCov I₀_mat τ).PosDef ∧ (lamMargCov I₀_mat τ).PosDef := by
  have hA : (lamAmat I₀_mat τ).PosDef := hI₀.add (Matrix.PosDef.one.smul (by positivity))
  have hsq : (I₀_mat * I₀_mat).PosSemidef := by simpa [sq] using hI₀.posSemidef.pow 2
  exact ⟨Matrix.PosDef.one.smul (by positivity), hA.inv,
    Matrix.PosDef.posSemidef_add (hsq.smul (by positivity)) hI₀⟩

private lemma lamTilt_inv_det {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (lamPriorCov I₀ τ)⁻¹ = (τ⁻¹ ^ 2) • (1 : Matrix I₀ I₀ ℝ) ∧
      (lamPostCov I₀_mat τ)⁻¹ = lamAmat I₀_mat τ ∧
      (lamMargCov I₀_mat τ)⁻¹ = I₀_mat⁻¹ - lamPostCov I₀_mat τ ∧
      (lamPostCov I₀_mat τ).det * (lamMargCov I₀_mat τ).det =
        (lamPriorCov I₀ τ).det * I₀_mat.det := by
  have hA : (lamAmat I₀_mat τ).PosDef := hI₀.add (Matrix.PosDef.one.smul (by positivity))
  have hPinv : (lamPriorCov I₀ τ)⁻¹ = (τ⁻¹ ^ 2) • (1 : Matrix I₀ I₀ ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; dsimp only [lamPriorCov]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      show τ ^ 2 * τ⁻¹ ^ 2 = 1 from by field_simp, one_smul]
  have hVinv : (lamPostCov I₀_mat τ)⁻¹ = lamAmat I₀_mat τ :=
    Matrix.nonsing_inv_nonsing_inv (lamAmat I₀_mat τ) (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hQ_eq1 : lamMargCov I₀_mat τ = I₀_mat * lamAmat I₀_mat τ * lamPriorCov I₀ τ := by
    dsimp only [lamMargCov, lamAmat, lamPriorCov]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_one, smul_smul,
      show τ ^ 2 * τ⁻¹ ^ 2 = 1 from by field_simp, one_smul, add_comm]
  have hcomm : I₀_mat * lamAmat I₀_mat τ = lamAmat I₀_mat τ * I₀_mat := by
    dsimp only [lamAmat]; simp [Matrix.mul_add, Matrix.add_mul]
  have hQinv : (lamMargCov I₀_mat τ)⁻¹ = I₀_mat⁻¹ - lamPostCov I₀_mat τ := by
    refine Matrix.inv_eq_left_inv ?_; rw [Matrix.sub_mul]
    calc I₀_mat⁻¹ * lamMargCov I₀_mat τ - lamPostCov I₀_mat τ * lamMargCov I₀_mat τ
      _ = (I₀_mat⁻¹ * I₀_mat) * lamAmat I₀_mat τ * lamPriorCov I₀ τ -
          (lamPostCov I₀_mat τ * lamAmat I₀_mat τ) * I₀_mat * lamPriorCov I₀ τ := by
        conv_lhs => arg 1; rw [hQ_eq1]; simp only [← Matrix.mul_assoc]
        conv_lhs => arg 2; rw [hQ_eq1, hcomm]; simp only [← Matrix.mul_assoc]
      _ = (lamAmat I₀_mat τ - I₀_mat) * lamPriorCov I₀ τ := by
        dsimp only [lamPostCov]
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'), Matrix.one_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul,
          Matrix.sub_mul]
      _ = 1 := by
        dsimp only [lamAmat, lamPriorCov]
        rw [add_sub_cancel_left, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          show τ⁻¹ ^ 2 * τ ^ 2 = 1 from by field_simp, one_smul]
  have hdet :
      (lamPostCov I₀_mat τ).det * (lamMargCov I₀_mat τ).det =
        (lamPriorCov I₀ τ).det * I₀_mat.det := by
    dsimp only [lamPostCov]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hQ_eq1, Matrix.det_mul, Matrix.det_mul]
    field_simp [hA.det_pos.ne']
  exact ⟨hPinv, hVinv, hQinv, hdet⟩

private lemma lamTilt_pdf_eq {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (h z : EuclideanSpace ℝ I₀) :
    multivariateGaussianPDFReal 0 (lamPriorCov I₀ τ) h *
        Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) *
        multivariateGaussianPDFReal 0 I₀_mat z =
      multivariateGaussianPDFReal ((lamPostCov I₀_mat τ).toEuclideanLin z)
          (lamPostCov I₀_mat τ) h *
        multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z := by
  obtain ⟨hP, hV, hQ⟩ := lamTilt_posDef hI₀ hτ
  have hA : (lamAmat I₀_mat τ).PosDef := hI₀.add (Matrix.PosDef.one.smul (by positivity))
  obtain ⟨_, hVinv, hQinv, hdet⟩ := lamTilt_inv_det hI₀ hτ
  simp only [multivariateGaussianPDFReal_def, sub_zero]
  let cπ : ℝ := (2 * Real.pi) ^ (-(Fintype.card I₀ : ℝ) / 2)
  change cπ * (lamPriorCov I₀ τ).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪h, (lamPriorCov I₀ τ)⁻¹.toEuclideanLin h⟫ / 2) *
      Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) *
      (cπ * I₀_mat.det ^ (-(1 : ℝ) / 2) * Real.exp (-⟪z, I₀_mat⁻¹.toEuclideanLin z⟫ / 2)) =
    cπ * (lamPostCov I₀_mat τ).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪h - (lamPostCov I₀_mat τ).toEuclideanLin z,
        (lamPostCov I₀_mat τ)⁻¹.toEuclideanLin (h - (lamPostCov I₀_mat τ).toEuclideanLin z)⟫ / 2) *
      (cπ * (lamMargCov I₀_mat τ).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪z, (lamMargCov I₀_mat τ)⁻¹.toEuclideanLin z⟫ / 2))
  have hpow : (lamPriorCov I₀ τ).det ^ (-(1 : ℝ) / 2) * I₀_mat.det ^ (-(1 : ℝ) / 2) =
      (lamPostCov I₀_mat τ).det ^ (-(1 : ℝ) / 2) * (lamMargCov I₀_mat τ).det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hP.det_pos.le hI₀.det_pos.le,
      ← Real.mul_rpow hV.det_pos.le hQ.det_pos.le, hdet]
  have hexp : -⟪h, (lamPriorCov I₀ τ)⁻¹.toEuclideanLin h⟫ / 2 +
      (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) + -⟪z, I₀_mat⁻¹.toEuclideanLin z⟫ / 2 =
      -⟪h - (lamPostCov I₀_mat τ).toEuclideanLin z,
        (lamPostCov I₀_mat τ)⁻¹.toEuclideanLin (h - (lamPostCov I₀_mat τ).toEuclideanLin z)⟫ / 2 +
      -⟪z, (lamMargCov I₀_mat τ)⁻¹.toEuclideanLin z⟫ / 2 := by
    have hA_symm : (lamAmat I₀_mat τ).transpose = lamAmat I₀_mat τ := by
      simpa [Matrix.isHermitian_iff_isSymm] using hA.isHermitian.eq
    have hAV : (lamAmat I₀_mat τ).toEuclideanLin ((lamPostCov I₀_mat τ).toEuclideanLin z) = z := by
      dsimp only [lamPostCov]
      rw [← toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hA_split : (lamAmat I₀_mat τ).toEuclideanLin h =
        I₀_mat.toEuclideanLin h + (lamPriorCov I₀ τ)⁻¹.toEuclideanLin h := by
      rw [(lamTilt_inv_det hI₀ hτ).1]; dsimp only [lamAmat]; ext i; simp [Matrix.toLpLin_apply]
    have hQ_split : (lamMargCov I₀_mat τ)⁻¹.toEuclideanLin z =
        I₀_mat⁻¹.toEuclideanLin z - (lamPostCov I₀_mat τ).toEuclideanLin z := by
      rw [hQinv]; ext i; simp [Matrix.toLpLin_apply]
    have hcross : ⟪(lamPostCov I₀_mat τ).toEuclideanLin z, (lamAmat I₀_mat τ).toEuclideanLin h⟫ =
        ⟪z, h⟫ := by rw [inner_toEuclideanLin_transpose, hA_symm, hAV]
    rw [hVinv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAV, hcross, hA_split,
      inner_add_right, hQ_split, inner_sub_right, real_inner_comm z h,
      real_inner_comm ((lamPostCov I₀_mat τ).toEuclideanLin z) z]; ring
  calc _ = (cπ ^ 2 * ((lamPriorCov I₀ τ).det ^ (-(1 : ℝ) / 2) * I₀_mat.det ^ (-(1 : ℝ) / 2))) *
        Real.exp (-⟪h, (lamPriorCov I₀ τ)⁻¹.toEuclideanLin h⟫ / 2 +
          (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) + -⟪z, I₀_mat⁻¹.toEuclideanLin z⟫ / 2) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ = (cπ ^ 2 * ((lamPostCov I₀_mat τ).det ^ (-(1 : ℝ) / 2) *
          (lamMargCov I₀_mat τ).det ^ (-(1 : ℝ) / 2))) *
        Real.exp (-⟪h - (lamPostCov I₀_mat τ).toEuclideanLin z,
          (lamPostCov I₀_mat τ)⁻¹.toEuclideanLin
            (h - (lamPostCov I₀_mat τ).toEuclideanLin z)⟫ / 2 +
          -⟪z, (lamMargCov I₀_mat τ)⁻¹.toEuclideanLin z⟫ / 2) := by rw [hpow, hexp]
    _ = _ := by rw [Real.exp_add]; ring

private lemma lamTilt_pdf_mul_eq {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (h z : EuclideanSpace ℝ I₀) (a : ℝ) :
    (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
        multivariateGaussianPDFReal 0 I₀_mat z) *
        (multivariateGaussianPDFReal ((lamPostCov I₀_mat τ).toEuclideanLin z)
          (lamPostCov I₀_mat τ) h * a) =
      multivariateGaussianPDFReal 0 (lamPriorCov I₀ τ) h *
        (a * Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)) := by
  have hpdf0_pos := multivariateGaussianPDFReal_pos hI₀.det_pos 0 z
  have hpdf := lamTilt_pdf_eq hI₀ hτ h z
  calc (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
        multivariateGaussianPDFReal 0 I₀_mat z) *
      (multivariateGaussianPDFReal ((lamPostCov I₀_mat τ).toEuclideanLin z)
        (lamPostCov I₀_mat τ) h * a)
    _ = (multivariateGaussianPDFReal ((lamPostCov I₀_mat τ).toEuclideanLin z)
          (lamPostCov I₀_mat τ) h *
        multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z) * a /
        multivariateGaussianPDFReal 0 I₀_mat z := by ring
    _ = (multivariateGaussianPDFReal 0 (lamPriorCov I₀ τ) h *
        Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) *
        multivariateGaussianPDFReal 0 I₀_mat z) * a /
        multivariateGaussianPDFReal 0 I₀_mat z := by rw [← hpdf]
    _ = _ := by field_simp [hpdf0_pos.ne']

/-- Integrability and Lebesgue-density integral representation for `multivariateGaussian m S`
with `S.PosDef`. -/
theorem integrable_and_integral_multivariateGaussian_iff {I₀ : Type*} [Fintype I₀]
    [DecidableEq I₀] (m : EuclideanSpace ℝ I₀) {S : Matrix I₀ I₀ ℝ} (hS : S.PosDef)
    (f : EuclideanSpace ℝ I₀ → ℝ) :
    (Integrable f (multivariateGaussian m S) ↔
      Integrable (fun h ↦ multivariateGaussianPDFReal m S h * f h) volume) ∧
      ∫ h, f h ∂(multivariateGaussian m S) =
        ∫ h, multivariateGaussianPDFReal m S h * f h ∂volume := by
  have heq : (fun h ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S h)) =
      fun h ↦ ((multivariateGaussianPDFReal m S h).toNNReal : ℝ≥0∞) := rfl
  have hmeas : Measurable fun h ↦ (multivariateGaussianPDFReal m S h).toNNReal := by fun_prop
  have hsmul : (fun h ↦ (multivariateGaussianPDFReal m S h).toNNReal • f h) =
      fun h ↦ multivariateGaussianPDFReal m S h * f h := funext fun h ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (multivariateGaussianPDFReal_nonneg _ _ _)]
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussianPDF_def, heq]
  exact ⟨by rw [integrable_withDensity_iff_integrable_smul₀ hmeas.aemeasurable, hsmul],
    by rw [integral_withDensity_eq_integral_smul₀ hmeas.aemeasurable, hsmul]⟩

/-- Tilted Anderson inequality: for any `u, z`, the Gaussian-prior-averaged tilted integral of
`Φ (u - h)` dominates the posterior integral of `Φ` scaled by the marginal-to-model density
ratio. -/
theorem anderson_tilted_gaussian_le {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 < b)
    {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) {τ : ℝ} (hτ : 1 ≤ τ)
    (u z : EuclideanSpace ℝ I₀) :
    let Φ := bowlStepApprox W b M δ
    Integrable (fun h ↦ Φ (u - h) * Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2))
      (multivariateGaussian 0 (lamPriorCov I₀ τ)) ∧
    (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
        multivariateGaussianPDFReal 0 I₀_mat z) *
        ∫ h, Φ h ∂(multivariateGaussian 0 (lamPostCov I₀_mat τ)) ≤
      ∫ h, Φ (u - h) * Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)
        ∂(multivariateGaussian 0 (lamPriorCov I₀ τ)) := by
  intro Φ
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  obtain ⟨hP, hV, _⟩ := lamTilt_posDef hI₀ hτ_pos
  have hint_V : Integrable (fun h ↦ Φ (u - h))
      (multivariateGaussian ((lamPostCov I₀_mat τ).toEuclideanLin z) (lamPostCov I₀_mat τ)) :=
    Integrable.of_bound
      ((bowlStepApprox_continuous W hb.le hM hδ).comp (continuous_const.sub continuous_id)
        ).aestronglyMeasurable b
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (bowlStepApprox_nonneg hb.le hδ _)]
        exact (bowlStepApprox_le_min hW.nonneg hb hM hδ _).trans (min_le_left b _))
  have hint_vol_V := (integrable_and_integral_multivariateGaussian_iff _ hV _).1.mp hint_V
  let cz := multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
    multivariateGaussianPDFReal 0 I₀_mat z
  have hcz_nn : 0 ≤ cz := div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
    (multivariateGaussianPDFReal_pos hI₀.det_pos 0 z).le
  have hint_P : Integrable
      (fun h ↦ Φ (u - h) * Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2))
      (multivariateGaussian 0 (lamPriorCov I₀ τ)) :=
    (integrable_and_integral_multivariateGaussian_iff 0 hP _).1.mpr
      ((hint_vol_V.const_mul cz).congr (ae_of_all _ fun h ↦ lamTilt_pdf_mul_eq hI₀ hτ_pos h z _))
  refine ⟨hint_P, (mul_le_mul_of_nonneg_left (bowlStepApprox_le_integral_sub hW hb.le hM hδ
    ((lamPostCov I₀_mat τ).toEuclideanLin z) u hV.posSemidef) hcz_nn).trans_eq ?_⟩
  rw [(integrable_and_integral_multivariateGaussian_iff _ hV _).2, ← integral_const_mul,
    (integrable_and_integral_multivariateGaussian_iff 0 hP _).2]
  exact integral_congr_ae (ae_of_all _ fun h ↦ lamTilt_pdf_mul_eq hI₀ hτ_pos h z (Φ (u - h)))

/-- Lower semicontinuous (Fatou) prior-scale selection `τ ≥ 1` making the posterior risk
under `lamPostCov I₀_mat τ` within `η` of the optimal Gaussian risk. -/
theorem exists_tau_bowl_min_le {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 < b)
    (η : ℝ) (hη : 0 < η) :
    ∃ τ : ℝ, 1 ≤ τ ∧
      ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) - η ≤
        ∫ z, min b (W z) ∂(multivariateGaussian 0 (lamPostCov I₀_mat τ)) := by
  let L := ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹)
  have hW_nn (z) : 0 ≤ min b (W z) := le_min hb.le (hW.nonneg z)
  by_cases hL : L ≤ η
  · exact ⟨1, le_rfl, (sub_nonpos.mpr hL).trans (integral_nonneg hW_nn)⟩
  have hL_gt : η < L := not_le.mp hL
  let τn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hτ_ge (n : ℕ) : 1 ≤ τn n := by dsimp [τn]; linarith
  have hA_lim : Tendsto (fun n ↦ lamAmat I₀_mat (τn n)) atTop (𝓝 I₀_mat) := by
    have hinv : Tendsto (fun n : ℕ ↦ (τn n)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).pow 2
    simpa [lamAmat] using (tendsto_const_nhds : Tendsto _ atTop (𝓝 I₀_mat)).add
      (hinv.smul (tendsto_const_nhds : Tendsto _ atTop (𝓝 (1 : Matrix I₀ I₀ ℝ))))
  have hpdf_lim (z : EuclideanSpace ℝ I₀) :
      Tendsto (fun n ↦ multivariateGaussianPDF 0 (lamPostCov I₀_mat (τn n)) z)
        atTop (𝓝 (multivariateGaussianPDF 0 I₀_mat⁻¹ z)) := by
    have hVinv (n : ℕ) : (lamPostCov I₀_mat (τn n))⁻¹ = lamAmat I₀_mat (τn n) :=
      (lamTilt_inv_det hI₀ (zero_lt_one.trans_le (hτ_ge n))).2.1
    have hVdet (n : ℕ) : (lamPostCov I₀_mat (τn n)).det = (lamAmat I₀_mat (τn n)).det⁻¹ := by
      dsimp only [lamPostCov]; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hIinv_inv : (I₀_mat⁻¹)⁻¹ = I₀_mat :=
      Matrix.nonsing_inv_nonsing_inv I₀_mat (isUnit_iff_ne_zero.mpr hI₀.det_pos.ne')
    have hIinv_det : (I₀_mat⁻¹).det = I₀_mat.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hrpow_lim : Tendsto (fun n ↦ ((lamAmat I₀_mat (τn n)).det⁻¹) ^ (-(1 : ℝ) / 2))
        atTop (𝓝 (I₀_mat.det⁻¹ ^ (-(1 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (inv_pos.mpr hI₀.det_pos).ne')).tendsto.comp
        ((continuous_id.matrix_det.continuousAt.tendsto.comp hA_lim).inv₀ hI₀.det_pos.ne')
    have hquad_lim : Tendsto (fun n ↦ ⟪z, (lamAmat I₀_mat (τn n)).toEuclideanLin z⟫)
        atTop (𝓝 ⟪z, I₀_mat.toEuclideanLin z⟫) := by
      have hcoord (A : Matrix I₀ I₀ ℝ) :
          ⟪z, A.toEuclideanLin z⟫ = ∑ i, ∑ j, z i * A i j * z j := by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      simp_rw [hcoord]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (tendsto_const_nhds.mul
          ((continuous_apply_apply i j).continuousAt.tendsto.comp hA_lim)).mul
            tendsto_const_nhds
    simp_rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, hVinv, hVdet,
      hIinv_inv, hIinv_det, sub_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hrpow_lim).mul
        (Real.continuous_exp.continuousAt.tendsto.comp ((hquad_lim.neg).div_const 2)))
  let Φ_enn : EuclideanSpace ℝ I₀ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min b (W z))
  have hΦ_meas : Measurable Φ_enn := (measurable_const.min hW.measurable).ennreal_ofReal
  have hfatou : ∫⁻ z, Φ_enn z ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤
      Filter.liminf (fun n ↦ ∫⁻ z, Φ_enn z ∂(multivariateGaussian 0 (lamPostCov I₀_mat (τn n))))
        atTop := by
    have hliminf_pt (z : EuclideanSpace ℝ I₀) :
        multivariateGaussianPDF 0 I₀_mat⁻¹ z * Φ_enn z =
          Filter.liminf (fun n ↦ multivariateGaussianPDF 0
            (lamPostCov I₀_mat (τn n)) z * Φ_enn z) atTop :=
      (ENNReal.Tendsto.mul_const (hpdf_lim z) (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm
    rw [multivariateGaussian_eq_withDensity hI₀.inv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hΦ_meas]
    change ∫⁻ z, multivariateGaussianPDF 0 I₀_mat⁻¹ z * Φ_enn z ∂volume ≤ _
    rw [lintegral_congr hliminf_pt]
    refine (lintegral_liminf_le fun n ↦
      (measurable_multivariateGaussianPDF _ _).mul hΦ_meas).trans_eq ?_
    congr 1; funext n
    have hVn := (lamTilt_posDef hI₀ (zero_lt_one.trans_le (hτ_ge n))).2.1
    rw [multivariateGaussian_eq_withDensity hVn,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hΦ_meas]
  have hint_W (S : Matrix I₀ I₀ ℝ) :
      Integrable (fun z ↦ min b (W z)) (multivariateGaussian 0 S) :=
    Integrable.of_bound (measurable_const.min hW.measurable).aestronglyMeasurable b
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hW_nn z)]; exact min_le_left b _)
  by_contra! hcontra
  have hle_n (n : ℕ) :
      ∫⁻ z, Φ_enn z ∂(multivariateGaussian 0 (lamPostCov I₀_mat (τn n))) ≤
        ENNReal.ofReal (L - η) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_W _) (ae_of_all _ hW_nn)]
    exact ENNReal.ofReal_le_ofReal (hcontra (τn n) (hτ_ge n)).le
  have hL_le : ENNReal.ofReal L ≤ ENNReal.ofReal (L - η) := by
    calc ENNReal.ofReal L = ∫⁻ z, Φ_enn z ∂(multivariateGaussian 0 I₀_mat⁻¹) :=
        ofReal_integral_eq_lintegral_ofReal (hint_W _) (ae_of_all _ hW_nn)
      _ ≤ _ := hfatou
      _ ≤ ENNReal.ofReal (L - η) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hle_n).frequently
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hL_gt.le)).mp hL_le) (by linarith)

/-- Closed coordinate cube `[-R, R]^{I₀}` in `EuclideanSpace ℝ I₀`. -/
def lamCube (I₀ : Type*) (R : ℝ) : Set (EuclideanSpace ℝ I₀) :=
  {h | ∀ i, h i ∈ Set.Icc (-R) R}

/-- Definitional equality for `lamCube`. -/
theorem lamCube_def (I₀ : Type*) (R : ℝ) :
    lamCube I₀ R = {h : EuclideanSpace ℝ I₀ | ∀ i, h i ∈ Set.Icc (-R) R} := by rfl

private noncomputable def lamGridInt (R : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  if (k : ℕ) + 1 < N then
    Set.Ico (-R + (k : ℕ) * (2 * R / N)) (-R + ((k : ℕ) + 1) * (2 * R / N))
  else Set.Icc (-R + (k : ℕ) * (2 * R / N)) R

/-- Coordinate subcube of `lamCube I₀ R` indexed by `j : I₀ → Fin N`. -/
noncomputable def lamSubCube {I₀ : Type*} (R : ℝ) (N : ℕ) (j : I₀ → Fin N) :
    Set (EuclideanSpace ℝ I₀) :=
  {h | ∀ i, h i ∈ lamGridInt R N (j i)}

/-- Center point of the coordinate subcube `lamSubCube R N j`. -/
noncomputable def lamSubCubeCenter {I₀ : Type*} (R : ℝ) (N : ℕ) (j : I₀ → Fin N) :
    EuclideanSpace ℝ I₀ :=
  toLp 2 fun i ↦ -R + ((j i : ℕ) + 1 / 2 : ℝ) * (2 * R / N)

/-- Measurability of the closed coordinate cube `lamCube I₀ R` when `I₀` is finite. -/
theorem lamCube_measurableSet {I₀ : Type*} [Finite I₀] (R : ℝ) :
    MeasurableSet (lamCube I₀ R) := by
  rw [show lamCube I₀ R = ⋂ i : I₀, (fun p : EuclideanSpace ℝ I₀ ↦ p i) ⁻¹' Set.Icc (-R) R from by
    ext p; simp [lamCube_def]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable

/-- Euclidean ball containment `lamCube I₀ R ⊆ Metric.closedBall 0 (√(card I₀) * R)`. -/
theorem lamCube_subset_closedBall {I₀ : Type*} [Fintype I₀] {R : ℝ} (hR : 0 ≤ R) :
    lamCube I₀ R ⊆ Metric.closedBall 0 (√(Fintype.card I₀ : ℝ) * R) := by
  intro h hh
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg h),
    EuclideanSpace.real_norm_sq_eq, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hR), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : I₀, (h i) ^ 2 ≤ ∑ _ : I₀, R ^ 2 := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (Fintype.card I₀ : ℝ) * R ^ 2 := by simp
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h i)) (abs_le.mpr (hh i)) 2

/-- Tail exhaustion of `[- (k + 1), k + 1]^{I₀}` for any probability measure on
`EuclideanSpace ℝ I₀`. -/
theorem tendsto_measureReal_lamCube_compl {I₀ : Type*} [Finite I₀]
    (μ : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ ↦ μ.real (lamCube I₀ ((k : ℝ) + 1))ᶜ) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite I₀
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun k : ℕ ↦ (lamCube I₀ ((k : ℝ) + 1))ᶜ)
    (fun k ↦ (lamCube_measurableSet _).compl.nullMeasurableSet)
    (fun k₁ k₂ hk h hmem hmem1 ↦ hmem fun i ↦ by
      have hi := hmem1 i
      have hk' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩)
    ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ k : ℕ, (lamCube I₀ ((k : ℝ) + 1))ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun h hh ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖h‖
    refine mem_iInter.mp hh k fun i ↦
      abs_le.mp ((PiLp.norm_apply_le h i).trans (hk.trans (by linarith)))
  have hlim0 : Tendsto (fun k : ℕ ↦ μ (lamCube I₀ ((k : ℝ) + 1))ᶜ) atTop (𝓝 0) := by
    rw [hempty, measure_empty] at hlim
    exact hlim
  simp_rw [measureReal_def]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim0

/-- Finite measurable grid partition of `lamCube I₀ R` into `N^{|I₀|}` subcubes of diameter at
most `√(card I₀) * (2 * R / N)`. -/
theorem lamSubCube_partition {I₀ : Type*} [Fintype I₀]
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) :
    (∀ j : I₀ → Fin N, MeasurableSet (lamSubCube R N j)) ∧
      Pairwise (Function.onFun Disjoint (lamSubCube (I₀ := I₀) R N)) ∧
      (⋃ j, lamSubCube (I₀ := I₀) R N j) = lamCube I₀ R ∧
      (∀ j : I₀ → Fin N, lamSubCubeCenter R N j ∈ lamSubCube R N j) ∧
      (∀ j : I₀ → Fin N, ∀ h ∈ lamSubCube R N j,
        ‖h - lamSubCubeCenter R N j‖ ≤ √(Fintype.card I₀ : ℝ) * (2 * R / N)) := by
  classical
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_pos : 0 < 2 * R / N := by positivity
  have hgrid_meas (k : Fin N) : MeasurableSet (lamGridInt R N k) := by
    dsimp only [lamGridInt]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]
  have hgrid_sub (k : Fin N) : lamGridInt R N k ⊆ Set.Icc (-R) R := by
    intro x hx; dsimp only [lamGridInt] at hx
    have hk_le : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.isLt
    split_ifs at hx
    · refine ⟨by linarith [hx.1, show (0 : ℝ) ≤ (k : ℕ) * (2 * R / N) from by positivity], ?_⟩
      have h1 : ((k : ℕ) + 1 : ℝ) * (2 * R / N) ≤ (N : ℝ) * (2 * R / N) := by gcongr
      rw [mul_div_cancel₀ _ hN_pos.ne'] at h1; linarith [hx.2]
    · exact ⟨by linarith [hx.1, show (0 : ℝ) ≤ (k : ℕ) * (2 * R / N) from by positivity], hx.2⟩
  have hgrid_disj {k₁ k₂ : Fin N} (hlt : (k₁ : ℕ) < (k₂ : ℕ)) :
      Disjoint (lamGridInt R N k₁) (lamGridInt R N k₂) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hk₁_lt : (k₁ : ℕ) + 1 < N := lt_of_le_of_lt hlt k₂.isLt
    dsimp only [lamGridInt] at hx₁ hx₂
    rw [ite_eq_left hk₁_lt] at hx₁
    have hx₂_lo : -R + (k₂ : ℕ) * (2 * R / N) ≤ x := by
      split_ifs at hx₂ <;> exact hx₂.1
    have hle : ((k₁ : ℕ) + 1 : ℝ) * (2 * R / N) ≤ (k₂ : ℕ) * (2 * R / N) := by
      gcongr; exact_mod_cast hlt
    linarith [hx₁.2]
  have hgrid_cov {x : ℝ} (hx : x ∈ Set.Icc (-R) R) : ∃ k : Fin N, x ∈ lamGridInt R N k := by
    rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
      dsimp only [lamGridInt]; split_ifs with hlt'
      · omega
      have hle : ((N - 1 : ℕ) : ℝ) * (2 * R / N) ≤ (N : ℝ) * (2 * R / N) := by
        gcongr; exact_mod_cast Nat.sub_le N 1
      rw [mul_div_cancel₀ _ hN_pos.ne'] at hle; exact ⟨by linarith, le_of_eq hx_eq⟩
    · let m := Nat.floor ((x + R) / (2 * R / N))
      have hm_lt : m < N := by
        rw [Nat.floor_lt (div_nonneg (by linarith [hx.1]) hstep_pos.le), div_lt_iff₀ hstep_pos]
        have heq : (N : ℝ) * (2 * R / N) = 2 * R := mul_div_cancel₀ _ hN_pos.ne'
        linarith [hx_lt]
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      have hlo : (m : ℝ) ≤ (x + R) / (2 * R / N) :=
        Nat.floor_le (div_nonneg (by linarith [hx.1]) hstep_pos.le)
      have hhi : (x + R) / (2 * R / N) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hstep_pos] at hlo; rw [div_lt_iff₀ hstep_pos] at hhi
      dsimp only [lamGridInt]; split_ifs <;> exact ⟨by linarith, by linarith [hx.2]⟩
  have hctr (j : I₀ → Fin N) : lamSubCubeCenter R N j ∈ lamSubCube R N j := by
    intro i; dsimp only [lamSubCubeCenter, lamGridInt]
    change -R + ((j i : ℕ) + 1 / 2 : ℝ) * (2 * R / N) ∈ _
    have hhi_le : ((j i : ℕ) + 1 / 2 : ℝ) * (2 * R / N) ≤ (N : ℝ) * (2 * R / N) :=
      mul_le_mul_of_nonneg_right (by
        have : ((j i : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast (j i).isLt
        linarith) hstep_pos.le
    rw [mul_div_cancel₀ _ hN_pos.ne'] at hhi_le
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_, fun j ↦ hctr j, fun j h hh ↦ ?_⟩
  · rw [show lamSubCube R N j =
        ⋂ i, (fun p : EuclideanSpace ℝ I₀ ↦ p i) ⁻¹' lamGridInt R N (j i) from by
      ext; simp [lamSubCube]]
    exact MeasurableSet.iInter fun i ↦
      (hgrid_meas (j i)).preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  · obtain ⟨i, hi⟩ : ∃ i, j₁ i ≠ j₂ i := by by_contra! hall; exact hne (funext hall)
    refine Set.disjoint_left.mpr fun h hh₁ hh₂ ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
    · exact (hgrid_disj hlt).notMem_of_mem_left (hh₁ i) (hh₂ i)
    · exact (hgrid_disj hlt).notMem_of_mem_right (hh₁ i) (hh₂ i)
  · refine Subset.antisymm (iUnion_subset fun j h hh i ↦ hgrid_sub (j i) (hh i)) fun h hh ↦ ?_
    choose j hj using fun i ↦ hgrid_cov (hh i)
    exact mem_iUnion.mpr ⟨j, hj⟩
  · rw [← Real.sqrt_sq (norm_nonneg (h - lamSubCubeCenter R N j)),
      EuclideanSpace.real_norm_sq_eq,
      ← Real.sqrt_sq (show 0 ≤ √(Fintype.card I₀ : ℝ) * (2 * R / N) by positivity),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : I₀, (h i - lamSubCubeCenter R N j i) ^ 2
      _ ≤ ∑ _ : I₀, (2 * R / N) ^ 2 := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (Fintype.card I₀ : ℝ) * (2 * R / N) ^ 2 := by simp
    have hupper (x : ℝ) (hx : x ∈ lamGridInt R N (j i)) :
        -R + (j i : ℕ) * (2 * R / N) ≤ x ∧ x ≤ -R + ((j i : ℕ) + 1) * (2 * R / N) := by
      dsimp only [lamGridInt] at hx; split_ifs at hx with hlt
      · exact ⟨hx.1, hx.2.le⟩
      · have heq : ((j i : ℕ) + 1 : ℝ) = N := by
          exact_mod_cast le_antisymm (j i).isLt (not_lt.mp hlt)
        rw [heq, mul_div_cancel₀ _ hN_pos.ne']; exact ⟨hx.1, by linarith [hx.2]⟩
    rcases hupper (h i) (hh i) with ⟨h1l, h1u⟩
    rcases hupper (lamSubCubeCenter R N j i) (hctr j i) with ⟨h2l, h2u⟩
    have hsub_abs : |h i - lamSubCubeCenter R N j i| ≤ 2 * R / N :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2)

/-- Integrability of the LAN exponential tilt `exp(⟪h, z⟫ - ⟪h, I₀ h⟫ / 2)` under a centered
Gaussian measure `N(0, S)`. -/
theorem integrable_exp_lin_gaussian {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat S : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosSemidef) (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ I₀) :
    Integrable (fun h ↦ Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2))
      (multivariateGaussian 0 S) := by
  let piLaw := multivariateGaussian 0 S
  have h1 : Integrable (fun h ↦ Real.exp (1 * ⟪z, h⟫)) piLaw := by
    have hlaw := hasLaw_inner_right_multivariateGaussian (P' := piLaw) hS
      (HasLaw.id (μ := piLaw)) z
    rw [show (fun h ↦ Real.exp (1 * ⟪z, h⟫)) = (fun x : ℝ ↦ Real.exp (1 * x)) ∘ (fun h ↦ ⟪h, z⟫)
      from funext fun h ↦ by simp [real_inner_comm]]
    exact hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  refine h1.mono' (by fun_prop) (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, real_inner_comm z h,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  have hnn : 0 ≤ h.ofLp ⬝ᵥ I₀_mat *ᵥ h.ofLp := by
    simpa using hI₀.dotProduct_mulVec_nonneg h.ofLp
  exact Real.exp_le_exp.mpr (by linarith)

/-- Integrability on `closedBall 0 M_z` and Tonelli tail bound for the prior-integrated
LAN likelihood ratio outside `lamCube I₀ R`. -/
theorem tail_exp_integrableOn_and_tonelli {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (R M_z : ℝ) :
    let γ := multivariateGaussian 0 I₀_mat
    let prior_τ := multivariateGaussian 0 (lamPriorCov I₀ τ)
    let E_fun : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ → ℝ :=
      fun h z ↦ Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)
    IntegrableOn (fun z ↦ ∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ)
      (Metric.closedBall 0 M_z) γ ∧
    ∫ z in Metric.closedBall 0 M_z, (∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ) ∂γ ≤
      prior_τ.real (lamCube I₀ R)ᶜ := by
  intro γ prior_τ E_fun
  have hI_nn (h : EuclideanSpace ℝ I₀) : 0 ≤ ⟪h, I₀_mat.toEuclideanLin h⟫ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI₀.dotProduct_mulVec_nonneg h.ofLp
  have hP_psd : (lamPriorCov I₀ τ).PosSemidef :=
    (Matrix.PosDef.one.smul (by positivity)).posSemidef
  have hint_h (z : EuclideanSpace ℝ I₀) : Integrable (fun h ↦ E_fun h z) prior_τ :=
    integrable_exp_lin_gaussian hI₀ hP_psd z
  let tail_enn : EuclideanSpace ℝ I₀ → ℝ≥0∞ :=
    fun z ↦ ∫⁻ h in (lamCube I₀ R)ᶜ, ENNReal.ofReal (E_fun h z) ∂prior_τ
  have htail_eq (z : EuclideanSpace ℝ I₀) :
      ENNReal.ofReal (∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ) = tail_enn z :=
    ofReal_integral_eq_lintegral_ofReal (hint_h z).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have htail_meas : Measurable (fun z ↦ ∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ) := by
    have hm_enn : Measurable tail_enn :=
      (by fun_prop : Measurable (Function.uncurry fun h z ↦
        ENNReal.ofReal (E_fun h z))).lintegral_prod_left
    rw [show (fun z ↦ ∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ) =
        fun z ↦ (tail_enn z).toReal from
      funext fun z ↦ by rw [← htail_eq z, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        (Real.exp_pos _).le)]]
    exact hm_enn.ennreal_toReal
  obtain ⟨Cf, hCf_pos, hCf_int⟩ := IsGaussian.exists_integrable_exp_sq prior_τ
  let B_tail : ℝ := Real.exp (M_z ^ 2 / (4 * Cf)) * ∫ h, Real.exp (Cf * ‖h‖ ^ 2) ∂prior_τ
  have htail_int : IntegrableOn (fun z ↦ ∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ)
      (Metric.closedBall 0 M_z) γ := by
    refine Integrable.of_bound htail_meas.aestronglyMeasurable B_tail ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    calc ∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ
      _ ≤ ∫ h, E_fun h z ∂prior_τ :=
          setIntegral_le_integral (hint_h z) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫ h, Real.exp (M_z ^ 2 / (4 * Cf)) * Real.exp (Cf * ‖h‖ ^ 2) ∂prior_τ := by
        refine integral_mono (hint_h z) (hCf_int.const_mul _) fun h ↦ ?_
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hq : M_z * ‖h‖ ≤ Cf * ‖h‖ ^ 2 + M_z ^ 2 / (4 * Cf) := by
          have h1 : 0 ≤ (2 * Cf * ‖h‖ - M_z) ^ 2 := sq_nonneg _
          have h2 : M_z * ‖h‖ * (4 * Cf) ≤ Cf * ‖h‖ ^ 2 * (4 * Cf) + M_z ^ 2 := by nlinarith
          have h4 : 0 < 4 * Cf := by positivity
          calc M_z * ‖h‖ = (M_z * ‖h‖ * (4 * Cf)) / (4 * Cf) := by field_simp
            _ ≤ (Cf * ‖h‖ ^ 2 * (4 * Cf) + M_z ^ 2) / (4 * Cf) := by gcongr
            _ = Cf * ‖h‖ ^ 2 + M_z ^ 2 / (4 * Cf) := by field_simp
        linarith [real_inner_le_norm h z, hI_nn h, mul_le_mul_of_nonneg_right hz (norm_nonneg h)]
      _ = B_tail := integral_const_mul _ _
  refine ⟨htail_int, (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal htail_int
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc ∫⁻ z in Metric.closedBall 0 M_z,
        ENNReal.ofReal (∫ h in (lamCube I₀ R)ᶜ, E_fun h z ∂prior_τ) ∂γ
    _ ≤ ∫⁻ z, tail_enn z ∂γ := by simp_rw [htail_eq]; exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ h in (lamCube I₀ R)ᶜ, (∫⁻ z, ENNReal.ofReal (E_fun h z) ∂γ) ∂prior_τ := by
      dsimp only [tail_enn]
      exact lintegral_lintegral_swap (μ := γ) (ν := prior_τ.restrict (lamCube I₀ R)ᶜ)
        (f := fun z h ↦ ENNReal.ofReal (E_fun h z))
        (by fun_prop : Measurable (Function.uncurry fun z h ↦
          ENNReal.ofReal (E_fun h z))).aemeasurable
    _ = prior_τ (lamCube I₀ R)ᶜ := by
      have h1 (h : EuclideanSpace ℝ I₀) : ∫⁻ z, ENNReal.ofReal (E_fun h z) ∂γ = 1 := by
        obtain ⟨hint_z, heq1⟩ := integrable_and_integral_exp_lin_of_hasLaw γ hI₀
          (HasLaw.id (μ := γ)) h
        rw [← ofReal_integral_eq_lintegral_ofReal (by simpa [E_fun] using hint_z)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        simpa [E_fun] using heq1
      simp_rw [h1]; simp


/-- Membership characterization for `lamCube`. -/
@[simp]
theorem mem_lamCube_iff {I₀ : Type*} (R : ℝ) (h : EuclideanSpace ℝ I₀) :
    h ∈ lamCube I₀ R ↔ ∀ i, h i ∈ Set.Icc (-R) R := Iff.rfl

/-- Definitional equality for `lamPriorCov`. -/
theorem lamPriorCov_def (I₀ : Type*) [DecidableEq I₀] (τ : ℝ) :
    lamPriorCov I₀ τ = (τ ^ 2) • (1 : Matrix I₀ I₀ ℝ) := by rfl

/-- Entrywise evaluation of `lamPriorCov`. -/
@[simp]
theorem lamPriorCov_apply (I₀ : Type*) [DecidableEq I₀] (τ : ℝ) (i j : I₀) :
    lamPriorCov I₀ τ i j = if i = j then τ ^ 2 else 0 := by
  simp [lamPriorCov, Matrix.one_apply]

/-- Definitional equality for `lamPostCov`. -/
theorem lamPostCov_def {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (τ : ℝ) :
    lamPostCov I₀_mat τ = (I₀_mat + (τ⁻¹ ^ 2) • (1 : Matrix I₀ I₀ ℝ))⁻¹ := by rfl

/-- Definitional equality for `lamMargCov`. -/
theorem lamMargCov_def {I₀ : Type*} [Fintype I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (τ : ℝ) :
    lamMargCov I₀_mat τ = (τ ^ 2) • (I₀_mat * I₀_mat) + I₀_mat := by rfl

/-- Definitional equality for `lamSubCubeCenter`. -/
theorem lamSubCubeCenter_def {I₀ : Type*} (R : ℝ) (N : ℕ) (j : I₀ → Fin N) :
    lamSubCubeCenter R N j = toLp 2 fun i ↦ -R + ((j i : ℕ) + 1 / 2 : ℝ) * (2 * R / N) := by rfl

/-- Coordinatewise evaluation of `lamSubCubeCenter`. -/
@[simp]
theorem lamSubCubeCenter_apply {I₀ : Type*} (R : ℝ) (N : ℕ) (j : I₀ → Fin N) (i : I₀) :
    lamSubCubeCenter R N j i = -R + ((j i : ℕ) + 1 / 2 : ℝ) * (2 * R / N) := by
  rw [lamSubCubeCenter_def]

end MinimaxApproximation

end ProbabilityTheory
