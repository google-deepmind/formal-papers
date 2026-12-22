module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Probability.Concentration.MatrixBrascampLieb.BochnerIdentity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

/-!
# Matrix-Weighted Bochner--Bakry--Émery Curvature Inequality

This module proves the global matrix-weighted Bochner--Bakry--Émery $L^2$ curvature inequality for
weak solutions $u \in W^{2,2}_{\mathrm{loc}}(\mathbb{R}^n, \mathbb{R}^d)$ of the divergence-form
equation $-\sum_{i=1}^n M(g)^{-1} \partial_i(M(g)\, du_i(g)) = h(g)$ with
$h \in W^{1,2}_{\mathrm{loc}}$ under a uniform matrix Bakry--Émery curvature lower bound
$\mathcal{K}_M(g) \succeq \kappa (I_n \otimes M(g))$ ($\kappa > 0$).

## Main results

- `PaperLib.ProbabilityTheory.matrixDirichlet_le_of_weakDiv_wkpTwo`: for a smooth ($C^\infty$)
  pointwise positive-definite matrix weight `M` satisfying the uniform Bakry--Émery curvature
  lower bound `κ • matrixBlockMetric M g ≤ matrixCurvature M g` (`κ > 0`), any
  $W^{2,2}_{\mathrm{loc}}$ weak solution of $-\sum_i \partial_i(M\, du_i) = M h$ with
  $h \in W^{1,2}_{\mathrm{loc}}$ and globally integrable weighted Dirichlet and $h$-energies
  satisfies `κ * ∫ g, ∑ i, du i g ⬝ᵥ (M g *ᵥ du i g) ≤ ∫ g, h g ⬝ᵥ (M g *ᵥ h g)`.

## References

* D. Cordero-Erausquin, *On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities* (2019), Advances in Mathematics 351, 96--116, Section 2,
  doi:10.1016/j.aim.2019.04.046.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Sections
  5.2--5.3 and 6.3, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev eVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

private abbrev ballSet (n : ℕ) (R : ℝ) : Set (E n) := Metric.ball (0 : E n) (3 * R)

private abbrev ballMeas (n : ℕ) (R : ℝ) : Measure (E n) := volume.restrict (ballSet n R)

private abbrev ballOpens (n : ℕ) (R : ℝ) : TopologicalSpace.Opens (E n) :=
  ⟨ballSet n R, Metric.isOpen_ball⟩

/-! ### 1. Quadratic-Form Inequalities and Matrix Continuity Helpers -/

private lemma sum_sq_fderiv_single {n : ℕ} (f : E n → ℝ) (g : E n) :
    ∑ i : Fin n, fderiv ℝ f g (eVec i) ^ 2 = ‖fderiv ℝ f g‖ ^ 2 := by
  have h1 : ∀ i : Fin n, fderiv ℝ f g (eVec i) =
      ⟪(InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f g),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := fun i ↦ by
    rw [EuclideanSpace.basisFun_apply, InnerProductSpace.toDual_symm_apply]
  simp_rw [h1]
  simpa only [Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map, real_inner_comm] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_right
      ((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f g))

private lemma dotProduct_mulVec_sq_le_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have hcomm : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm v u
  set p := u ⬝ᵥ (A *ᵥ u); set q := v ⬝ᵥ (A *ᵥ v); set r := u ⬝ᵥ (A *ᵥ v)
  have hpoly : ∀ t : ℝ, 0 ≤ p + 2 * r * t + q * t ^ 2 := fun t ↦ by
    have hnn := hA.dotProduct_mulVec_nonneg (u + t • v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm] at hnn; linarith [hnn]
  by_cases hq : q = 0
  · have hr0 : r = 0 := by
      by_contra hr; have hbad := hpoly (-(p + 1) / (2 * r)); rw [hq, zero_mul, add_zero] at hbad
      have hs : 2 * r * (-(p + 1) / (2 * r)) = -(p + 1) := by field_simp
      linarith
    rw [hq, hr0]; norm_num
  · have hq_pos : 0 < q :=
      lt_of_le_of_ne (by simpa using hA.dotProduct_mulVec_nonneg v) (Ne.symm hq)
    have hbad := hpoly (-r / q)
    have hs : p + 2 * r * (-r / q) + q * (-r / q) ^ 2 = (p * q - r ^ 2) / q := by field_simp; ring
    rw [hs, div_nonneg_iff] at hbad; rcases hbad with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma abs_dotProduct_mulVec_le_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ Real.sqrt (u ⬝ᵥ (A *ᵥ u)) * Real.sqrt (v ⬝ᵥ (A *ᵥ v)) := by
  have hp : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.dotProduct_mulVec_nonneg u
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hp]
  exact Real.sqrt_le_sqrt (dotProduct_mulVec_sq_le_of_posSemidef hA u v)

private lemma two_abs_dotProduct_mulVec_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    2 * |u ⬝ᵥ (A *ᵥ v)| ≤ (1 / 2) * (u ⬝ᵥ (A *ᵥ u)) + 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  have hcomm : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm v u
  have hsub : 0 ≤ (u - (2 : ℝ) • v) ⬝ᵥ (A *ᵥ (u - (2 : ℝ) • v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u - (2 : ℝ) • v)
  have hadd : 0 ≤ (u + (2 : ℝ) • v) ⬝ᵥ (A *ᵥ (u + (2 : ℝ) • v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u + (2 : ℝ) • v)
  simp only [mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct, dotProduct_sub,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm] at hsub hadd
  rcases abs_cases (u ⬝ᵥ (A *ᵥ v)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma sum_smul_dotProduct_mulVec_le {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (c : Fin n → ℝ) (u : Fin n → Fin d → ℝ) :
    (∑ j : Fin n, c j • u j) ⬝ᵥ (A *ᵥ ∑ k : Fin n, c k • u k) ≤
      (∑ j : Fin n, c j ^ 2) * (∑ j : Fin n, u j ⬝ᵥ (A *ᵥ u j)) := by
  have hcomm : ∀ j k, u j ⬝ᵥ (A *ᵥ u k) = u k ⬝ᵥ (A *ᵥ u j) := fun j k ↦ by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm (u j) (u k)
  have hterm : ∀ j k, (c j • u k - c k • u j) ⬝ᵥ (A *ᵥ (c j • u k - c k • u j)) =
      c j ^ 2 * (u k ⬝ᵥ (A *ᵥ u k)) - 2 * (c j * c k * (u j ⬝ᵥ (A *ᵥ u k))) +
        c k ^ 2 * (u j ⬝ᵥ (A *ᵥ u j)) := fun j k ↦ by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hcomm j k]; ring
  have hsum_nn : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      (c j • u k - c k • u j) ⬝ᵥ (A *ᵥ (c j • u k - c k • u j)) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by
      simpa using hA.dotProduct_mulVec_nonneg (c j • u k - c k • u j)
  have hquad : (∑ j : Fin n, c j • u j) ⬝ᵥ (A *ᵥ ∑ k : Fin n, c k • u k) =
      ∑ j : Fin n, ∑ k : Fin n, c j * c k * (u j ⬝ᵥ (A *ᵥ u k)) := by
    rw [sum_dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hexpand : (∑ j : Fin n, ∑ k : Fin n,
      (c j • u k - c k • u j) ⬝ᵥ (A *ᵥ (c j • u k - c k • u j))) =
      2 * ((∑ j : Fin n, c j ^ 2) * (∑ j : Fin n, u j ⬝ᵥ (A *ᵥ u j)) -
        (∑ j : Fin n, c j • u j) ⬝ᵥ (A *ᵥ ∑ k : Fin n, c k • u k)) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hquad]
    have hswap : (∑ i : Fin n, u i ⬝ᵥ (A *ᵥ u i)) * (∑ j : Fin n, c j ^ 2) =
        ∑ x : Fin n, (∑ y : Fin n, c y ^ 2) * (u x ⬝ᵥ (A *ᵥ u x)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith [hswap]
  linarith

private noncomputable def entryCLM (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by change ‖A a b‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A a b

private lemma continuous_partialDerivMatrix {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (i : Fin n) : Continuous (partialDerivMatrix M i) :=
  (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ)
    (eVec i)).continuous.comp (hM.continuous_fderiv (by simp))

private lemma continuous_secondPartialDerivMatrix {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (i j : Fin n) : Continuous (secondPartialDerivMatrix M i j) :=
  (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ) (eVec j)).continuous.comp <|
    (ContinuousLinearMap.apply ℝ (E n →L[ℝ] Matrix (Fin d) (Fin d) ℝ) (eVec i)).continuous.comp
      ((hM.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero)

private lemma continuous_matrix_inv_of_posDef {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : Continuous M) (hM_pos : ∀ g, (M g).PosDef) : Continuous (fun g ↦ (M g)⁻¹) := by
  rw [show (fun g ↦ (M g)⁻¹) = fun g ↦ (M g).det⁻¹ • (M g).adjugate from
    funext fun g ↦ by simp [Matrix.inv_def]]
  exact (hM.matrix_det.inv₀ fun g ↦ (hM_pos g).det_pos.ne').smul hM.matrix_adjugate

private lemma memLp_two_mul_of_continuous {n : ℕ} {R : ℝ} {f u : E n → ℝ} (hf : Continuous f)
    (hu : MemLp u 2 (ballMeas n R)) : MemLp (fun g ↦ f g * u g) 2 (ballMeas n R) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E n) (3 * R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_le (hu.const_mul (max K 0))
    (hf.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with g hg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right K 0)]
  exact mul_le_mul_of_nonneg_right
    ((hK g (Metric.ball_subset_closedBall hg)).trans (le_max_left K 0)) (abs_nonneg _)

private lemma integrable_mul_of_continuous {n : ℕ} {R : ℝ} {f u v : E n → ℝ} (hf : Continuous f)
    (hu : MemLp u 2 (ballMeas n R)) (hv : MemLp v 2 (ballMeas n R)) :
    Integrable (fun g ↦ f g * u g * v g) (ballMeas n R) :=
  (memLp_two_mul_of_continuous hf hu).integrable_mul hv

private lemma integrable_ball_pair {n d : ℕ} {R : ℝ} {B : E n → Matrix (Fin d) (Fin d) ℝ}
    (hB : Continuous B) {f : E n → ℝ} (hf : Continuous f) {v w : E n → Fin d → ℝ}
    (hv : ∀ a, MemLp (fun g ↦ v g a) 2 (ballMeas n R))
    (hw : ∀ b, MemLp (fun g ↦ w g b) 2 (ballMeas n R)) :
    Integrable (fun g ↦ f g * (v g ⬝ᵥ (B g *ᵥ w g))) (ballMeas n R) := by
  rw [show (fun g ↦ f g * (v g ⬝ᵥ (B g *ᵥ w g))) =
      fun g ↦ ∑ a : Fin d, ∑ b : Fin d, (f g * B g a b) * v g a * w g b from by
    funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_mul_of_continuous (hf.mul ((entryCLM d a b).continuous.comp hB)) (hv a) (hw b)

/-! ### 2. Quantitative Cutoff Estimate and Global Curvature Inequality -/

private noncomputable def d2uVec {n d : ℕ} {R : ℝ}
    (dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2)
    (i j : Fin n) (g : E n) (a : Fin d) : ℝ := ⟪TauCeti.W1p.gradient (dU j a) g, eVec i⟫_ℝ

private lemma memLp_d2uVec_coord {n d : ℕ} {R : ℝ}
    (dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2) (i j : Fin n) (a : Fin d) :
    MemLp (fun g ↦ d2uVec dU i j g a) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.gradient (dU j a))).inner_const (eVec i)

private structure CurvCtx (n d : ℕ) (R : ℝ) where
  M : E n → Matrix (Fin d) (Fin d) ℝ
  hM_diff : ContDiff ℝ ∞ M
  hM_pos : ∀ g, (M g).PosDef
  h : E n → Fin d → ℝ
  du : Fin n → E n → Fin d → ℝ
  dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2
  hdU_val : ∀ j a, TauCeti.W1p.value (dU j a) =ᵐ[ballMeas n R] fun g ↦ du j g a
  H : Fin d → TauCeti.W1p volume (ballOpens n R) 2
  hH_val : ∀ a, TauCeti.W1p.value (H a) =ᵐ[ballMeas n R] fun g ↦ h g a
  η : E n → ℝ
  hη : ContDiff ℝ ∞ η

private lemma CurvCtx.du_lp {n d : ℕ} {R : ℝ} (c : CurvCtx n d R) (i : Fin n) (b : Fin d) :
    MemLp (fun g ↦ c.du i g b) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.value (c.dU i b))).ae_eq (c.hdU_val i b)

private lemma CurvCtx.h_lp {n d : ℕ} {R : ℝ} (c : CurvCtx n d R) (b : Fin d) :
    MemLp (fun g ↦ c.h g b) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.value (c.H b))).ae_eq (c.hH_val b)

private lemma CurvCtx.eta2_cont {n d : ℕ} {R : ℝ} (c : CurvCtx n d R) :
    Continuous (fun g ↦ c.η g ^ 2) := (c.hη.pow 2).continuous

private lemma CurvCtx.fd_cont {n d : ℕ} {R : ℝ} (c : CurvCtx n d R) (i : Fin n) :
    Continuous (fun g ↦ c.η g * fderiv ℝ c.η g (eVec i)) :=
  c.hη.continuous.mul ((c.hη.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma extract_dU_and_H {n d : ℕ} {R : ℝ} (hR : 0 < R) {u h : E n → Fin d → ℝ}
    {du : Fin n → E n → Fin d → ℝ}
    (h_u_wkp : ∀ R : ℝ, 0 < R → let Ω : TopologicalSpace.Opens (E n) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ U : TauCeti.Wkp volume Ω 2 2,
        (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
        ∀ i : Fin n, (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g,
            eVec i⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ du i g a)
    (h_h_w1p : ∀ R : ℝ, 0 < R → let Ω : TopologicalSpace.Opens (E n) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ H : TauCeti.W1p volume Ω 2,
        TauCeti.W1p.value H =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ h g a) :
    ∃ (dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2)
      (H : Fin d → TauCeti.W1p volume (ballOpens n R) 2),
      (∀ j a, TauCeti.W1p.value (dU j a) =ᵐ[ballMeas n R] fun g ↦ du j g a) ∧
      (∀ i j a, (fun g ↦ d2uVec dU i j g a) =ᵐ[ballMeas n R] fun g ↦ d2uVec dU j i g a) ∧
      (∀ a, TauCeti.W1p.value (H a) =ᵐ[ballMeas n R] fun g ↦ h g a) := by
  choose U _ hU_grad using h_u_wkp (3 * R) (by positivity)
  choose H hH_val using h_h_w1p (3 * R) (by positivity)
  choose dU hdU_deriv hdU_hess using fun j a ↦
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq (U a) (eVec j)
  refine ⟨dU, H, fun j a ↦ ?_, fun i j a ↦ ?_, hH_val⟩
  · have hw := (TauCeti.Wkp.hasWeakFDerivOn_value
      (TauCeti.Wkp.lowerOrder 1 (U a))).hasWeakLineDerivOn (eVec j)
    rw [← TauCeti.Wkp.value_succ 1 (U a)] at hw
    exact ((hdU_deriv j a).ae_eq hw).trans (hU_grad a j)
  · have hsym := TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq (U a) (eVec i) (eVec j)
    filter_upwards [hdU_hess j a (eVec i), hdU_hess i a (eVec j), hsym] with g hg1 hg2 hs
    dsimp only [d2uVec]; rw [hg1, hg2, hs]

private lemma cutoff_term1_le {n d : ℕ} {R C₀ : ℝ} (c : CurvCtx n d R) (hR : 0 < R) (hC₀ : 0 ≤ C₀)
    (hdu_int : Integrable (fun g ↦ ∑ i : Fin n, c.du i g ⬝ᵥ (c.M g *ᵥ c.du i g)) volume)
    (hh_int : Integrable (fun g ↦ c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) volume)
    (hη_rng : ∀ g, 0 ≤ c.η g ∧ c.η g ≤ 1) (hfd_bd : ∀ g, ‖fderiv ℝ c.η g‖ ≤ C₀ / R) :
    -(2 * ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) ≤
      (2 * C₀ / R) * Real.sqrt (∫ g, c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) *
        Real.sqrt (∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) := by
  let Sdu : E n → ℝ := fun g ↦ Real.sqrt (∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))
  let Sh : E n → ℝ := fun g ↦ Real.sqrt (c.h g ⬝ᵥ (c.M g *ᵥ c.h g))
  have hdu_nn : ∀ g, 0 ≤ ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := fun g ↦ Finset.sum_nonneg
    fun j _ ↦ by simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.du j g)
  have hh_nn : ∀ g, 0 ≤ c.h g ⬝ᵥ (c.M g *ᵥ c.h g) := fun g ↦ by
    simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.h g)
  have hSdu_sq : ∀ g, Sdu g ^ 2 = ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) :=
    fun g ↦ Real.sq_sqrt (hdu_nn g)
  have hSh_sq : ∀ g, Sh g ^ 2 = c.h g ⬝ᵥ (c.M g *ᵥ c.h g) := fun g ↦ Real.sq_sqrt (hh_nn g)
  have hSdu_lp : MemLp Sdu 2 volume := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hdu_int.aestronglyMeasurable)).2
    (hdu_int.congr (ae_of_all _ fun g ↦ (hSdu_sq g).symm))
  have hSh_lp : MemLp Sh 2 volume := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)).2
    (hh_int.congr (ae_of_all _ fun g ↦ (hSh_sq g).symm))
  have hprod_int : Integrable (fun g ↦ (2 * C₀ / R) * (Sh g * Sdu g)) volume :=
    (hSh_lp.integrable_mul hSdu_lp).const_mul _
  have hI_j : ∀ j, Integrable (fun g ↦ c.η g * fderiv ℝ c.η g (eVec j) *
      (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) (ballMeas n R) := fun j ↦
    integrable_ball_pair c.hM_diff.continuous (c.fd_cont j) (c.du_lp j) c.h_lp
  have hsum_eq : -(2 * ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) =
        ∫ g in ballSet n R, -2 * ((∑ j : Fin n, fderiv ℝ c.η g (eVec j) • c.du j g) ⬝ᵥ
            (c.M g *ᵥ (c.η g • c.h g))) := by
    rw [← integral_finsetSum _ fun j _ ↦ hI_j j, ← neg_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun g _ ↦ ?_
    simp only [mulVec_smul, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpt : ∀ g, -2 * ((∑ j : Fin n, fderiv ℝ c.η g (eVec j) • c.du j g) ⬝ᵥ
      (c.M g *ᵥ (c.η g • c.h g))) ≤ (2 * C₀ / R) * (Sh g * Sdu g) := fun g ↦ by
    set w := ∑ j : Fin n, fderiv ℝ c.η g (eVec j) • c.du j g
    have h1 : w ⬝ᵥ (c.M g *ᵥ w) ≤ (C₀ / R) ^ 2 * Sdu g ^ 2 := by
      refine (sum_smul_dotProduct_mulVec_le (c.hM_pos g).posSemidef _ _).trans ?_
      rw [sum_sq_fderiv_single, hSdu_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfd_bd g) 2) (hdu_nn g)
    have h1s : Real.sqrt (w ⬝ᵥ (c.M g *ᵥ w)) ≤ (C₀ / R) * Sdu g :=
      (Real.sqrt_le_sqrt h1).trans_eq <| by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hC₀ hR.le),
          Real.sqrt_sq (Real.sqrt_nonneg _)]
    have h2 : (c.η g • c.h g) ⬝ᵥ (c.M g *ᵥ (c.η g • c.h g)) ≤ Sh g ^ 2 := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hSh_sq]
      rw [show c.η g * (c.η g * (c.h g ⬝ᵥ (c.M g *ᵥ c.h g))) =
          c.η g ^ 2 * (c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) by ring]
      exact mul_le_of_le_one_left (hh_nn g) (by nlinarith [(hη_rng g).1, (hη_rng g).2])
    have hab := (neg_le_abs (w ⬝ᵥ (c.M g *ᵥ (c.η g • c.h g)))).trans <|
      (abs_dotProduct_mulVec_le_sqrt (c.hM_pos g).posSemidef w (c.η g • c.h g)).trans
        (mul_le_mul h1s ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg hC₀ hR.le) (Real.sqrt_nonneg _)))
    linarith [hab, show (2 * C₀ / R) * (Sh g * Sdu g) = 2 * ((C₀ / R * Sdu g) * Sh g) by ring]
  have hint_ball : (∫ g in ballSet n R, -2 * ((∑ j : Fin n,
          fderiv ℝ c.η g (eVec j) • c.du j g) ⬝ᵥ (c.M g *ᵥ (c.η g • c.h g)))) ≤
        (2 * C₀ / R) * ∫ g, Sh g * Sdu g := by
    have hI_lhs : Integrable (fun g ↦ -2 * ((∑ j : Fin n, fderiv ℝ c.η g (eVec j) • c.du j g) ⬝ᵥ
        (c.M g *ᵥ (c.η g • c.h g)))) (ballMeas n R) := by
      rw [show (fun g ↦ -2 * ((∑ j : Fin n, fderiv ℝ c.η g (eVec j) • c.du j g) ⬝ᵥ
          (c.M g *ᵥ (c.η g • c.h g)))) = fun g ↦ ∑ j : Fin n, (-2) *
          (c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) from by
        funext g; simp only [mulVec_smul, sum_dotProduct, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact integrable_finsetSum _ fun j _ ↦ (hI_j j).const_mul (-2)
    refine (integral_mono_ae hI_lhs hprod_int.restrict (ae_of_all _ hpt)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_le_integral hprod_int (ae_of_all _ fun _ ↦
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC₀) hR.le)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (by simpa [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] using hSh_lp)
    (by simpa [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] using hSdu_lp)
  have hholder' : (∫ g, Sh g * Sdu g) ≤ Real.sqrt (∫ g, c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) *
      Real.sqrt (∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) := by
    have hL : (∫ g, ‖Sh g‖ * ‖Sdu g‖) = ∫ g, Sh g * Sdu g := integral_congr_ae
      (ae_of_all _ fun g ↦ by
        dsimp only [Sh, Sdu]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have hR1 : (∫ g, ‖Sh g‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ g, c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) := by
      rw [← Real.sqrt_eq_rpow]
      refine congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
      dsimp only [Sh]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, hSh_sq]
    have hR2 : (∫ g, ‖Sdu g‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) := by
      rw [← Real.sqrt_eq_rpow]
      refine congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
      dsimp only [Sdu]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, hSdu_sq]
    calc ∫ g, Sh g * Sdu g = ∫ g, ‖Sh g‖ * ‖Sdu g‖ := hL.symm
      _ ≤ (∫ g, ‖Sh g‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ g, ‖Sdu g‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hholder
      _ = _ := by rw [hR1, hR2]
  rw [hsum_eq]; refine hint_ball.trans ?_
  calc (2 * C₀ / R) * ∫ g, Sh g * Sdu g
      ≤ (2 * C₀ / R) * (Real.sqrt (∫ g, c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) *
          Real.sqrt (∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) :=
        mul_le_mul_of_nonneg_left hholder' (div_nonneg (mul_nonneg zero_le_two hC₀) hR.le)
    _ = _ := by ring

private lemma cutoff_term2_le {n d : ℕ} {R C₀ : ℝ} (c : CurvCtx n d R)
    (hdu_int : Integrable (fun g ↦ ∑ i : Fin n, c.du i g ⬝ᵥ (c.M g *ᵥ c.du i g)) volume)
    (hfd_bd : ∀ g, ‖fderiv ℝ c.η g‖ ≤ C₀ / R) :
    -(2 * ∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g * fderiv ℝ c.η g (eVec i) * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g))) ≤
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))) +
        (2 * C₀ ^ 2 / R ^ 2) * ∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := by
  have hfd_sq_cont : ∀ i : Fin n, Continuous (fun g ↦ fderiv ℝ c.η g (eVec i) ^ 2) :=
    fun i ↦ ((c.hη.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hpair : ∀ i j : Fin n, -2 * ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g)) ≤
      (1 / 2) * (∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))) +
        2 * ∫ g in ballSet n R, fderiv ℝ c.η g (eVec i) ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) :=
    fun i j ↦ by
      have I_cross := (integrable_ball_pair c.hM_diff.continuous (c.fd_cont i)
        (memLp_d2uVec_coord c.dU i j) (c.du_lp j)).const_mul (-2)
      have I_d2u := (integrable_ball_pair c.hM_diff.continuous c.eta2_cont
        (memLp_d2uVec_coord c.dU i j) (memLp_d2uVec_coord c.dU i j)).const_mul (1 / 2 : ℝ)
      have I_du := (integrable_ball_pair c.hM_diff.continuous (hfd_sq_cont i)
        (c.du_lp j) (c.du_lp j)).const_mul 2
      rw [← integral_const_mul (-2), ← integral_const_mul (1 / 2 : ℝ),
        ← integral_const_mul (2 : ℝ), ← integral_add I_d2u I_du]
      refine integral_mono I_cross (I_d2u.add I_du) fun g ↦ ?_
      have hbd := two_abs_dotProduct_mulVec_le (c.hM_pos g).posSemidef
        (c.η g • d2uVec c.dU i j g) (fderiv ℝ c.η g (eVec i) • c.du j g)
      have hneg := mul_le_mul_of_nonneg_left (neg_le_abs ((c.η g • d2uVec c.dU i j g) ⬝ᵥ
        (c.M g *ᵥ (fderiv ℝ c.η g (eVec i) • c.du j g)))) zero_le_two
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hneg hbd; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htail : (2 * ∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
          fderiv ℝ c.η g (eVec i) ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) ≤
        (2 * C₀ ^ 2 / R ^ 2) * ∫ g, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := by
    have hI : ∀ i j, Integrable (fun g ↦ fderiv ℝ c.η g (eVec i) ^ 2 *
        (c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) (ballMeas n R) := fun i j ↦
      integrable_ball_pair c.hM_diff.continuous (hfd_sq_cont i) (c.du_lp j) (c.du_lp j)
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hI i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j,
      ← integral_const_mul]
    have hpt : ∀ g, 2 * ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ c.η g (eVec i) ^ 2 *
        (c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) ≤
        (2 * C₀ ^ 2 / R ^ 2) * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := fun g ↦ by
      rw [show ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ c.η g (eVec i) ^ 2 *
          (c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) =
          ‖fderiv ℝ c.η g‖ ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) from by
        rw [← sum_sq_fderiv_single c.η g, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm]
      have hdu_nn : 0 ≤ ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := Finset.sum_nonneg
        fun j _ ↦ by simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.du j g)
      have hbd : 2 * ‖fderiv ℝ c.η g‖ ^ 2 ≤ 2 * C₀ ^ 2 / R ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) (hfd_bd g) 2; rw [div_pow] at hp
        rw [mul_div_assoc (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hp zero_le_two
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbd hdu_nn
    have hbound : Integrable (fun g ↦ (2 * C₀ ^ 2 / R ^ 2) *
        ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) volume := hdu_int.const_mul _
    refine (integral_mono_ae ((integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hI i j).const_mul 2)
      hbound.restrict (ae_of_all _ hpt)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_le_integral hbound (ae_of_all _ fun g ↦ mul_nonneg
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg C₀)) (sq_nonneg R))
      (Finset.sum_nonneg fun j _ ↦ by
        simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.du j g)))
  linarith

private lemma cutoff_curv_le {n d : ℕ} {R : ℝ} (c : CurvCtx n d R) (hR : 0 < R)
    {κ : ℝ} (hκ : 0 < κ) (hcurv : ∀ g, κ • matrixBlockMetric c.M g ≤ matrixCurvature c.M g)
    (hdu_int : Integrable (fun g ↦ ∑ i : Fin n, c.du i g ⬝ᵥ (c.M g *ᵥ c.du i g)) volume)
    (hη_rng : ∀ g, 0 ≤ c.η g ∧ c.η g ≤ 1)
    (hη_one : ∀ g ∈ Metric.closedBall (0 : E n) R, c.η g = 1) :
    κ * ∫ g in Metric.closedBall 0 R, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) ≤
      ∫ g in ballSet n R, c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) := by
  have hMinv := continuous_matrix_inv_of_posDef c.hM_diff.continuous c.hM_pos
  have hK_cont : ∀ i j : Fin n, Continuous (fun g ↦ matrixCurvatureBlock c.M g i j) := fun i j ↦
    (((continuous_partialDerivMatrix c.hM_diff i).matrix_mul hMinv).matrix_mul
      (continuous_partialDerivMatrix c.hM_diff j)).sub
      (continuous_secondPartialDerivMatrix c.hM_diff i j)
  have hpt : ∀ g, κ * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) ≤
      ∑ i : Fin n, ∑ j : Fin n, c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) :=
    fun g ↦ by
      have hpsd : (matrixCurvature c.M g - κ • matrixBlockMetric c.M g).PosSemidef := hcurv g
      have hnn := hpsd.dotProduct_mulVec_nonneg (Function.uncurry fun i a ↦ c.du i g a)
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
        matrixCurvature_def, dotProduct_matrixOfBlocks_mulVec,
        matrixBlockMetric_def, dotProduct_kronecker_one_left_mulVec] at hnn; linarith
  have hI_curv : Integrable (fun g ↦ c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g)) (ballMeas n R) := by
    rw [show (fun g ↦ c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g)) =
          fun g ↦ ∑ i : Fin n, ∑ j : Fin n,
          c.η g ^ 2 * (c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g)) from
      funext fun g ↦ by simp_rw [Finset.mul_sum]]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_ball_pair (hK_cont i j) c.eta2_cont (c.du_lp i) (c.du_lp j)
  have hI_du_eta : Integrable
      (fun g ↦ κ * (c.η g ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) (ballMeas n R) := by
    refine (hdu_int.const_mul κ).restrict.mono'
      ((c.eta2_cont.aestronglyMeasurable.mul hdu_int.aestronglyMeasurable).const_mul κ).restrict
      (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) := Finset.sum_nonneg fun j _ ↦ by
      simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.du j g)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ.le (mul_nonneg (sq_nonneg _) hnn))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hnn (by nlinarith [(hη_rng g).1, (hη_rng g).2])) hκ.le
  have hset1 : κ * ∫ g in Metric.closedBall 0 R, ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g) =
      ∫ g in Metric.closedBall 0 R,
        κ * (c.η g ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall fun g hg ↦ by
      rw [hη_one g hg, one_pow, one_mul]
  have hset2 : (∫ g in Metric.closedBall 0 R,
        κ * (c.η g ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) ≤
      ∫ g in ballSet n R, κ * (c.η g ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g)) :=
    setIntegral_mono_set hI_du_eta (ae_of_all _ fun g ↦ mul_nonneg hκ.le
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ by
        simpa using (c.hM_pos g).posSemidef.dotProduct_mulVec_nonneg (c.du j g))))
      (Filter.Eventually.of_forall fun _ hg ↦ Metric.closedBall_subset_ball (by linarith) hg)
  have hset3 : (∫ g in ballSet n R,
        κ * (c.η g ^ 2 * ∑ j : Fin n, c.du j g ⬝ᵥ (c.M g *ᵥ c.du j g))) ≤
      ∫ g in ballSet n R, c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) :=
    integral_mono_ae hI_du_eta hI_curv (ae_of_all _ fun g ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hpt g) (sq_nonneg (c.η g)); linarith)
  exact hset1.trans_le (hset2.trans hset3)

private lemma curv_cutoff_combine {I_lhs S1 S2 H K J E1 E2 L : ℝ}
    (hboch : I_lhs = 2 * S1 + 2 * S2 + H + K) (hLHS : I_lhs ≤ J)
    (hT1 : -(2 * S1) ≤ E1) (hT2 : -(2 * S2) ≤ (1 / 2) * H + E2)
    (hCurv : L ≤ K) (hH : 0 ≤ H) :
    L ≤ J + E1 + E2 := by
  linarith

private lemma cutoff_dirichlet_le {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef) {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g, κ • matrixBlockMetric M g ≤ matrixCurvature M g) {u h : E n → Fin d → ℝ}
    {du : Fin n → E n → Fin d → ℝ}
    (hdu_int : Integrable (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) volume)
    (hh_int : Integrable (fun g ↦ h g ⬝ᵥ (M g *ᵥ h g)) volume)
    (h_weak : ∀ φ : E n → Fin d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i)) = ∫ g, h g ⬝ᵥ (M g *ᵥ φ g))
    (h_u_wkp : ∀ R : ℝ, 0 < R → let Ω : TopologicalSpace.Opens (E n) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ U : TauCeti.Wkp volume Ω 2 2,
        (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
        ∀ i : Fin n, (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g,
            eVec i⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ du i g a)
    (h_h_w1p : ∀ R : ℝ, 0 < R → let Ω : TopologicalSpace.Opens (E n) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ H : TauCeti.W1p volume Ω 2,
        TauCeti.W1p.value H =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ h g a) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ R : ℝ, 1 ≤ R →
      κ * ∫ g in Metric.closedBall 0 R, ∑ j : Fin n, du j g ⬝ᵥ (M g *ᵥ du j g) ≤
        (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) +
          (2 * C₀ / R) * Real.sqrt (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) *
            Real.sqrt (∫ g, ∑ j : Fin n, du j g ⬝ᵥ (M g *ᵥ du j g)) +
          (2 * C₀ ^ 2 / R ^ 2) * ∫ g, ∑ j : Fin n, du j g ⬝ᵥ (M g *ᵥ du j g) := by
  obtain ⟨C₀, hC₀, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E n)
  refine ⟨C₀, hC₀, fun R hR1 ↦ ?_⟩
  have hR : 0 < R := by linarith
  obtain ⟨η, η', hη_diff, hη_rng, hη_one, hη_zero, hη_fd, hη_bd⟩ := hcut 0 R hR
  have hη : ContDiff ℝ ∞ η := hη_diff ⊤
  have hη_supp : Function.support η ⊆ Metric.closedBall 0 (2 * R) := fun g hg ↦ by
    by_contra hmem; exact hg (hη_zero g (by simpa [Metric.mem_closedBall] using hmem))
  have hηc : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) hη_supp
  have hηs : tsupport η ⊆ ballSet n R := (closure_minimal hη_supp isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))
  have hfd_bd : ∀ g, ‖fderiv ℝ η g‖ ≤ C₀ / R := fun g ↦ by
    rw [(hη_fd g).fderiv, div_eq_mul_inv]; exact hη_bd.1 g
  obtain ⟨dU, H, hdU_val, hd2u_symm, hH_val⟩ := extract_dU_and_H hR h_u_wkp h_h_w1p
  let c : CurvCtx n d R := ⟨M, hM_diff, hM_pos, h, du, dU, hdU_val, H, hH_val, η, hη⟩
  have hboch := cutoff_bochner_identity hM_diff hM_pos h_weak dU hdU_val hd2u_symm H hH_val
    hη hηc hηs
  have hLHS_int_eta : Integrable (fun g ↦ η g ^ 2 * (h g ⬝ᵥ (M g *ᵥ h g))) volume := by
    refine hh_int.mono' ((hη.pow 2).continuous.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ h g ⬝ᵥ (M g *ᵥ h g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (h g)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    exact mul_le_of_le_one_left hnn (by nlinarith [(hη_rng g).1, (hη_rng g).2])
  have hLHS_le : (∫ g in ballSet n R, η g ^ 2 * (h g ⬝ᵥ (M g *ᵥ h g))) ≤
      ∫ g, h g ⬝ᵥ (M g *ᵥ h g) := by
    refine (setIntegral_le_integral hLHS_int_eta (ae_of_all _ fun g ↦ mul_nonneg (sq_nonneg _)
      (by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (h g)))).trans ?_
    exact integral_mono hLHS_int_eta hh_int fun g ↦ mul_le_of_le_one_left
      (by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (h g))
      (by nlinarith [(hη_rng g).1, (hη_rng g).2])
  have hT1 := cutoff_term1_le c hR hC₀ hdu_int hh_int hη_rng hfd_bd
  have hT2 := cutoff_term2_le c hdu_int hfd_bd
  have hCurv := cutoff_curv_le c hR hκ hcurv hdu_int hη_rng hη_one
  have hHess_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
      η g ^ 2 * (d2uVec dU i j g ⬝ᵥ (M g *ᵥ d2uVec dU i j g)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun g ↦
      mul_nonneg (sq_nonneg _) (by
        simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (d2uVec dU i j g))
  exact curv_cutoff_combine hboch hLHS_le hT1 hT2 hCurv hHess_nn

/-- Global matrix-weighted Bochner--Bakry--Émery $L^2$ curvature inequality on $\mathbb{R}^n$:
under a uniform lower bound `κ • matrixBlockMetric M g ≤ matrixCurvature M g` (`κ > 0`) for a
smooth pointwise positive-definite matrix weight `M`, any locally $W^{2,2}$ weak solution of
$-\sum_{i=1}^n \partial_i(M\, du_i) = M h$ with $h \in W^{1,2}_{\mathrm{loc}}$ and globally
integrable weighted Dirichlet and $h$-energies satisfies
`κ * ∫ g, ∑ i, du i g ⬝ᵥ (M g *ᵥ du i g) ≤ ∫ g, h g ⬝ᵥ (M g *ᵥ h g)`. -/
theorem matrixDirichlet_le_of_weakDiv_wkpTwo
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M)
    (hM_pos : ∀ g, (M g).PosDef)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g, κ • matrixBlockMetric M g ≤ matrixCurvature M g)
    {u h : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hdu_int : Integrable (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) volume)
    (hh_int : Integrable (fun g ↦ h g ⬝ᵥ (M g *ᵥ h g)) volume)
    (h_weak : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)) =
        ∫ g, h g ⬝ᵥ (M g *ᵥ φ g))
    (h_u_wkp : ∀ R : ℝ, 0 < R →
      let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ U : TauCeti.Wkp volume Ω 2 2,
        (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
        ∀ i : Fin n,
          (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g,
            EuclideanSpace.single i 1⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            fun g ↦ du i g a)
    (h_h_w1p : ∀ R : ℝ, 0 < R →
      let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ H : TauCeti.W1p volume Ω 2,
        TauCeti.W1p.value H =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ h g a) :
    κ * ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g) ≤
      ∫ g, h g ⬝ᵥ (M g *ᵥ h g) := by
  by_cases hn : n = 0
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero, mul_zero]
    exact integral_nonneg fun g ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (h g)
  obtain ⟨C₀, _, hR_bd⟩ := cutoff_dirichlet_le hM_diff hM_pos hκ hcurv hdu_int hh_int
    h_weak h_u_wkp h_h_w1p
  let F : E n → ℝ := fun g ↦ ∑ j : Fin n, du j g ⬝ᵥ (M g *ᵥ du j g)
  have hF_nn : ∀ g, 0 ≤ F g := fun g ↦ Finset.sum_nonneg fun j _ ↦ by
    simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du j g)
  have hLHS_lim : Tendsto (fun k : ℕ ↦ κ * ∫ g in Metric.closedBall 0 ((k : ℝ) + 1), F g)
      atTop (𝓝 (κ * ∫ g, F g)) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [show ∀ k : ℕ, (∫ g in Metric.closedBall 0 ((k : ℝ) + 1), F g) =
        ∫ g, (Metric.closedBall (0 : E n) ((k : ℝ) + 1)).indicator F g from
      fun k ↦ (integral_indicator measurableSet_closedBall).symm]
    refine tendsto_integral_of_dominated_convergence F
      (fun k ↦ hdu_int.aestronglyMeasurable.indicator measurableSet_closedBall) hdu_int
      (fun k ↦ ae_of_all _ fun g ↦ ?_) (ae_of_all _ fun g ↦ ?_)
    · by_cases hg : g ∈ Metric.closedBall (0 : E n) ((k : ℝ) + 1) <;>
        simp [hg, Real.norm_eq_abs, abs_of_nonneg (hF_nn g), hF_nn g]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖g‖] with k hk
      rw [Set.indicator_of_mem (Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith))]
  have hrad : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hRHS_lim : Tendsto (fun k : ℕ ↦ (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) +
        (2 * C₀ / ((k : ℝ) + 1)) * Real.sqrt (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) *
          Real.sqrt (∫ g, F g) + (2 * C₀ ^ 2 / ((k : ℝ) + 1) ^ 2) * ∫ g, F g)
      atTop (𝓝 (∫ g, h g ⬝ᵥ (M g *ᵥ h g))) := by
    have ht1 : Tendsto (fun k : ℕ ↦ 2 * C₀ / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrad
    have ht2 : Tendsto (fun k : ℕ ↦ 2 * C₀ ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hrad)
    have hmul1 : Tendsto (fun k : ℕ ↦ (2 * C₀ / ((k : ℝ) + 1)) *
        Real.sqrt (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) * Real.sqrt (∫ g, F g)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) * Real.sqrt (∫ g, h g ⬝ᵥ (M g *ᵥ h g)) * Real.sqrt (∫ g, F g) = 0 := by
        ring
      rw [← h0]; exact (ht1.mul tendsto_const_nhds).mul tendsto_const_nhds
    have hmul2 : Tendsto (fun k : ℕ ↦ (2 * C₀ ^ 2 / ((k : ℝ) + 1) ^ 2) * ∫ g, F g)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) * ∫ g, F g = 0 := zero_mul _
      rw [← h0]; exact ht2.mul tendsto_const_nhds
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := ∫ g, h g ⬝ᵥ (M g *ᵥ h g)).add hmul1).add hmul2)
  exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun k ↦ hR_bd ((k : ℝ) + 1) (by linarith)

end PaperLib.ProbabilityTheory
