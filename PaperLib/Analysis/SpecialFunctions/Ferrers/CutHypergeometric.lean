module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cut-Plane Analytic Continuation and Unit-Circle Convergence of the Gauss Hypergeometric Function

This module constructs the canonical analytic continuation of the regularized Gaussian
hypergeometric function `Complex.regularizedGaussHGFun` and the ordinary Gaussian hypergeometric
function `ordinaryHypergeometric` (`₂F₁`) from the open unit disk `{z : ℂ | ‖z‖ < 1}` to the
complex cut plane `PaperLib.Complex.cutPlane = ℂ \ [1, ∞)`, and establishes convergence and radial
boundary evaluation on the punctured unit circle `{w : ℂ | ‖w‖ = 1 ∧ w ≠ 1}` (DLMF §15.2(i)).

## Main declarations

* `PaperLib.Complex.cutPlane`, `PaperLib.Complex.cutPlane_def`,
  `PaperLib.Complex.mem_cutPlane_iff`, `PaperLib.Complex.mem_cutPlane_iff_notMem_Ici`,
  `PaperLib.Complex.isOpen_cutPlane`, `PaperLib.Complex.starConvex_cutPlane`,
  `PaperLib.Complex.isConnected_cutPlane`, `PaperLib.Complex.one_sub_mul_mem_slitPlane`,
  `PaperLib.Complex.mem_cutPlane_of_norm_lt_one`,
  `PaperLib.Complex.mem_cutPlane_of_norm_eq_one_of_ne_one`,
  `PaperLib.Complex.neg_one_mem_cutPlane`: geometry and topology of the cut plane `ℂ \ [1, ∞)`.
* `PaperLib.Complex.regularizedGaussHGFunCut`, `PaperLib.Complex.ordinaryHypergeometricCut`,
  `PaperLib.Complex.ordinaryHypergeometricCut_def`: analytic continuations of
  `Complex.regularizedGaussHGFun` and `ordinaryHypergeometric` to `PaperLib.Complex.cutPlane` for
  all `a b c : ℂ`, via Euler's regularized Beta integral and algebraic contiguous parameter lifting.
* `PaperLib.Complex.regularizedGaussHGFunCut_eq_regularizedGaussHGFun`,
  `PaperLib.Complex.regularizedGaussHGFunCut_zero`,
  `PaperLib.Complex.regularizedGaussHGFunCut_eq_betaIntegral`,
  `PaperLib.Complex.analyticOnNhd_regularizedGaussHGFunCut`,
  `PaperLib.Complex.eqOn_regularizedGaussHGFunCut_of_analyticOnNhd`,
  `PaperLib.Complex.regularizedGaussHGFunCut_symm`,
  `PaperLib.Complex.differentiable_regularizedGaussHGFunCut_comp`,
  `PaperLib.Complex.analyticOnNhd_regularizedGaussHGFunCut_left`,
  `PaperLib.Complex.analyticOnNhd_regularizedGaussHGFunCut_middle`,
  `PaperLib.Complex.analyticOnNhd_regularizedGaussHGFunCut_right`: unit-disk agreement, Euler
  integral representation, holomorphicity on `PaperLib.Complex.cutPlane`, uniqueness, symmetry, and
  parameter entirety.
* `PaperLib.Complex.hasDerivAt_regularizedGaussHGFunCut`,
  `PaperLib.Complex.deriv_regularizedGaussHGFunCut`,
  `PaperLib.Complex.regularizedGaussHGFunCut_ode`: derivative shift law and Gauss's hypergeometric
  differential equation on `PaperLib.Complex.cutPlane` for all `a b c : ℂ`.
* `PaperLib.Complex.ordinaryHypergeometricCut_eq_ordinaryHypergeometric`,
  `PaperLib.Complex.ordinaryHypergeometricCut_div_Gamma_eq`,
  `PaperLib.Complex.ordinaryHypergeometricCut_zero`,
  `PaperLib.Complex.ordinaryHypergeometricCut_symm`,
  `PaperLib.Complex.analyticOnNhd_ordinaryHypergeometricCut`: cut-plane API for `₂F₁`.
* `PaperLib.Complex.summable_norm_regularizedGaussHGFunSeries_of_unit_circle`,
  `PaperLib.Complex.tendsto_sum_regularizedGaussHGFunCut_of_unit_circle`,
  `PaperLib.Complex.hasSum_regularizedGaussHGFunCut_of_unit_circle`,
  `PaperLib.Complex.summable_norm_ordinaryHypergeometricSeries_of_unit_circle`,
  `PaperLib.Complex.tendsto_sum_ordinaryHypergeometricCut_of_unit_circle`,
  `PaperLib.Complex.hasSum_ordinaryHypergeometricCut_of_unit_circle`: unit-circle convergence and
  radial boundary evaluation.
* `PaperLib.Complex.regularizedGaussHGFunCut_one_one_two_neg_one`,
  `PaperLib.Complex.ordinaryHypergeometricCut_one_one_two_neg_one`,
  `PaperLib.Complex.not_exists_tendsto_sum_regularizedGaussHGFunSeries_one_one_one_neg_one`:
  concrete evaluation outside `{z : ℂ | ‖z‖ < 1}` and critical-line sharpness at
  `(c - a - b).re = -1`.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.),
  *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, §15.2.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia Math. Appl. 71,
  Cambridge University Press, 1999, Chapter 2.
* F. W. J. Olver and J. M. Smith, "Associated Legendre functions on the cut",
  *J. Comput. Phys.* 51 (1983), no. 3, 502–518.
* Hans Volkmer, *Fourier series representation of Ferrers function P*, arXiv:2109.00156 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. The Cut Plane `ℂ \ [1, ∞)` -/

/-- The complex cut plane `PaperLib.Complex.cutPlane = ℂ \ [1, ∞)`, consisting of all `z : ℂ` not
lying on the real ray `[1, ∞)`. -/
def cutPlane : Set ℂ := {z : ℂ | ¬ (z.im = 0 ∧ 1 ≤ z.re)}

/-- Definitional unfolding of `PaperLib.Complex.cutPlane`. -/
lemma cutPlane_def : cutPlane = {z : ℂ | ¬ (z.im = 0 ∧ 1 ≤ z.re)} := by rfl

/-- Membership characterization of `PaperLib.Complex.cutPlane`. -/
@[simp, grind =]
theorem mem_cutPlane_iff {z : ℂ} : z ∈ cutPlane ↔ ¬ (z.im = 0 ∧ 1 ≤ z.re) := by rfl

private lemma mem_cutPlane_iff_one_sub_mem_slitPlane {z : ℂ} :
    z ∈ cutPlane ↔ 1 - z ∈ slitPlane := by
  rw [mem_cutPlane_iff, mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero]
  grind

/-- Characterization of `PaperLib.Complex.cutPlane` as the complement of the real ray `[1, ∞)`
in `ℂ`. -/
theorem mem_cutPlane_iff_notMem_Ici {z : ℂ} :
    z ∈ cutPlane ↔ z ∉ _root_.Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rw [mem_cutPlane_iff]
  refine not_congr ⟨fun ⟨him, hre⟩ ↦ ⟨z.re, hre, _root_.Complex.ext rfl (by simp [him])⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨ofReal_im x, by simpa using hx⟩

/-- The cut plane `ℂ \ [1, ∞)` is open in `ℂ`. -/
theorem isOpen_cutPlane : IsOpen cutPlane := by
  have h : cutPlane = (fun z : ℂ ↦ 1 - z) ⁻¹' slitPlane :=
    Set.ext fun _ ↦ mem_cutPlane_iff_one_sub_mem_slitPlane
  rw [h]
  exact isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- For `z ∈ cutPlane` and `t ∈ [0, 1]`, the point `1 - t * z` lies in `Complex.slitPlane`. -/
theorem one_sub_mul_mem_slitPlane {z : ℂ} (hz : z ∈ cutPlane) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - (t : ℂ) * z ∈ slitPlane := by
  have hz' : 1 - z ∈ slitPlane := mem_cutPlane_iff_one_sub_mem_slitPlane.mp hz
  convert starConvex_one_slitPlane hz' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
  simp only [_root_.Complex.real_smul, ofReal_sub, ofReal_one]; ring

/-- The cut plane `ℂ \ [1, ∞)` is star-convex with respect to `0`. -/
theorem starConvex_cutPlane : StarConvex ℝ 0 cutPlane := by
  intro z hz a b ha hb hab
  rw [smul_zero, zero_add, mem_cutPlane_iff_one_sub_mem_slitPlane, _root_.Complex.real_smul]
  exact one_sub_mul_mem_slitPlane hz ⟨hb, by linarith⟩

/-- The cut plane `ℂ \ [1, ∞)` is connected. -/
theorem isConnected_cutPlane : IsConnected cutPlane :=
  (starConvex_cutPlane.isPathConnected (by simp)).isConnected

/-- Every point of the open unit disk `{z : ℂ | ‖z‖ < 1}` belongs to
`PaperLib.Complex.cutPlane`. -/
theorem mem_cutPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z ∈ cutPlane := by
  rw [mem_cutPlane_iff]; rintro ⟨_, hre⟩; linarith [re_le_norm z]

/-- Every point on the unit circle distinct from `1` belongs to `PaperLib.Complex.cutPlane`. -/
theorem mem_cutPlane_of_norm_eq_one_of_ne_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    w ∈ cutPlane := by
  rw [mem_cutPlane_iff]
  rintro ⟨him, hre⟩
  have hweq : w = (w.re : ℂ) := _root_.Complex.ext rfl (by simp [him])
  rw [hweq, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hw
  exact hw1 (by rw [hweq, hw, ofReal_one])

/-- The boundary point `-1` belongs to `PaperLib.Complex.cutPlane`. -/
theorem neg_one_mem_cutPlane : (-1 : ℂ) ∈ cutPlane := by simp

/-! ### 2. Analytic Continuation via Euler's Integral and Contiguous Parameter Lifting -/

private def eulerRegularizedIntegral (a b c z : ℂ) : ℂ :=
  (Gamma b * Gamma (c - b))⁻¹ *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)

private lemma integrableOn_betaKernel {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaIntegral_convergent hu hv)

private lemma continuousAt_one_sub_ofReal_mul (z : ℂ) {t : ℝ} :
    ContinuousAt (fun x : ℝ ↦ 1 - (x : ℂ) * z) t :=
  continuousAt_const.sub (continuous_ofReal.continuousAt.mul continuousAt_const)

private lemma continuousOn_one_sub_mul_cpow {z : ℂ} (hz : z ∈ cutPlane) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ s) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_of_forall_continuousAt fun _ ht ↦
    (continuousAt_one_sub_ofReal_mul z).cpow continuousAt_const (one_sub_mul_mem_slitPlane hz ht)

private lemma integrableOn_eulerKernel (a : ℂ) {u v z : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : z ∈ cutPlane) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) * (1 - (t : ℂ) * z) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (-a)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_one_sub_mul_cpow hz (-a)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((betaIntegral_convergent hu hv).mul_continuousOn hcont)

private lemma continuousOn_betaKernel_Ioo (u v : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  have ht1 : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht.1
  have ht2 : 1 - (t : ℂ) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
  exact (continuous_ofReal.continuousAt.cpow continuousAt_const ht1).mul
    ((continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const ht2)

private lemma eulerRegularizedIntegral_eq_regularizedGaussHGFun (a : ℂ) {b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : ‖z‖ < 1) :
    eulerRegularizedIntegral a b c z = regularizedGaussHGFun a b c z := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hc_ne : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ by
    have hre : c.re = -(k : ℝ) := by simpa using congrArg _root_.Complex.re hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc_ne
  have hcancel : ∀ x y : ℂ, Gamma c / x * y / Gamma c = x⁻¹ * y := fun x y ↦ by field_simp [hGc]
  rw [← ordinaryHypergeometric_div_Gamma_eq hc_ne,
    ordinaryHypergeometric_eq_gamma_mul_betaIntegral hz hb hcb, eulerRegularizedIntegral]
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  rw [hint, hcancel]

private lemma differentiableAt_eulerKernel_param {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    {g g' : ℂ → ℝ → ℂ} {x₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg_int : ∀ x ∈ Metric.ball x₀ r, IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) * g x t) (Set.Ioo (0 : ℝ) 1) volume)
    (hg'_cont : ContinuousOn g'.uncurry (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1))
    (hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun w ↦ g w t) (g' x t) x) :
    DifferentiableAt ℂ
      (fun x ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) * g x t) x₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ r).prod isCompact_Icc).bddAbove_image
    (continuous_norm.comp_continuousOn hg'_cont)
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun x t ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) * g x t
  let F' : ℂ → ℝ → ℂ := fun x t ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) * g' x t
  have hF'0_cont : ContinuousOn (F' x₀) (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_betaKernel_Ioo u v).mul
      (hg'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨Metric.mem_closedBall_self hr.le, ht.1.le, ht.2.le⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (s := Metric.ball x₀ r)
    (bound := fun t : ℝ ↦ ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ * M)
    (Metric.ball_mem_nhds x₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx ↦ (hg_int x hx).aestronglyMeasurable)
    (hg_int x₀ (Metric.mem_ball_self hr))
    (hF'0_cont.aestronglyMeasurable measurableSet_Ioo)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
      dsimp only [F']; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM ⟨(x, t), ⟨Metric.ball_subset_closedBall hx, ht.1.le, ht.2.le⟩, rfl⟩) (norm_nonneg _))
    ((integrableOn_betaKernel hu hv).norm.mul_const M)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
      exact (hg_deriv t ht x hx).const_mul _)).2.differentiableAt

private lemma analyticOnNhd_eulerRegularizedIntegral (a : ℂ) {b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    AnalyticOnNhd ℂ (eulerRegularizedIntegral a b c) cutPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) isOpen_cutPlane
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_cutPlane.mem_nhds hz₀)
  refine ((differentiableAt_eulerKernel_param hb hcb hr
    (fun z hz ↦ integrableOn_eulerKernel a hb hcb (hK (Metric.ball_subset_closedBall hz)))
    (g' := fun z t ↦ (-a) * (1 - (t : ℂ) * z) ^ (-a - 1) * -(t : ℂ))
    (continuousOn_of_forall_continuousAt fun p hp ↦ ?_)
    fun t ht z hz ↦ ?_).const_mul _).differentiableWithinAt
  · have hslit : 1 - (p.2 : ℂ) * p.1 ∈ slitPlane := one_sub_mul_mem_slitPlane (hK hp.1) hp.2
    have hbase : ContinuousAt (fun q : ℂ × ℝ ↦ 1 - (q.2 : ℂ) * q.1) p :=
      continuousAt_const.sub ((continuous_ofReal.comp continuous_snd).continuousAt.mul
        continuous_fst.continuousAt)
    exact (continuousAt_const.mul (hbase.cpow continuousAt_const hslit)).mul
      (continuous_ofReal.comp continuous_snd).continuousAt.neg
  · have hslit : 1 - (t : ℂ) * z ∈ slitPlane :=
      one_sub_mul_mem_slitPlane (hK (Metric.ball_subset_closedBall hz)) ⟨ht.1.le, ht.2.le⟩
    have hinner : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    exact hinner.cpow_const hslit

private lemma abs_log_le_inv_mul_rpow_neg {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hδ : 0 < δ) :
    |Real.log t| ≤ δ⁻¹ * t ^ (-δ) := by
  rw [abs_of_neg (Real.log_neg ht0 ht1), ← Real.log_inv]
  have h1 : δ * Real.log t⁻¹ ≤ t ^ (-δ) := by
    calc δ * Real.log t⁻¹ = Real.log ((t⁻¹) ^ δ) := (Real.log_rpow (inv_pos.mpr ht0) δ).symm
      _ ≤ (t⁻¹) ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht0) δ)
      _ ≤ (t⁻¹) ^ δ := by linarith
      _ = t ^ (-δ) := by rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  rwa [← le_div_iff₀' hδ, div_eq_inv_mul] at h1

private lemma differentiableAt_eulerIntegral_wuv {z : ℂ} (hz : z ∈ cutPlane)
    {w u v : ℂ → ℂ} (hw : Differentiable ℂ w) (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    {s₀ : ℂ} (hu0 : 0 < (u s₀).re) (hv0 : 0 < (v s₀).re) :
    DifferentiableAt ℂ
      (fun s ↦ (Gamma (u s) * Gamma (v s))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (u s - 1) * (1 - (t : ℂ)) ^ (v s - 1) * (1 - (t : ℂ) * z) ^ (-w s)) s₀ := by
  have hG : DifferentiableAt ℂ (fun s ↦ (Gamma (u s) * Gamma (v s))⁻¹) s₀ := by
    have heq : (fun s ↦ (Gamma (u s) * Gamma (v s))⁻¹) =
        fun s ↦ (Gamma (u s))⁻¹ * (Gamma (v s))⁻¹ := funext fun _ ↦ mul_inv _ _
    rw [heq]
    exact ((differentiable_one_div_Gamma.comp hu) s₀).mul
      ((differentiable_one_div_Gamma.comp hv) s₀)
  refine hG.mul ?_
  set σ₁ : ℝ := (u s₀).re / 2
  set σ₂ : ℝ := (v s₀).re / 2
  have hσ₁ : 0 < σ₁ := half_pos hu0
  have hσ₂ : 0 < σ₂ := half_pos hv0
  have hopen : IsOpen {s : ℂ | σ₁ < (u s).re ∧ σ₂ < (v s).re} :=
    (isOpen_lt continuous_const (continuous_re.comp hu.continuous)).inter
      (isOpen_lt continuous_const (continuous_re.comp hv.continuous))
  obtain ⟨r, hr, hK_re⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hopen.mem_nhds ⟨half_lt_self hu0, half_lt_self hv0⟩)
  obtain ⟨Bu, hBu⟩ := (isCompact_closedBall s₀ r).bddAbove_image
    (continuous_norm.comp_continuousOn hu.deriv.continuous.continuousOn)
  obtain ⟨Bv, hBv⟩ := (isCompact_closedBall s₀ r).bddAbove_image
    (continuous_norm.comp_continuousOn hv.deriv.continuous.continuousOn)
  have hz_cont : ContinuousOn (fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ) * z) ^ (-w p.1))
      (Metric.closedBall s₀ r ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun p hp ↦
      (continuousAt_const.sub ((continuous_ofReal.comp continuous_snd).continuousAt.mul
        continuousAt_const)).cpow ((hw.neg.continuous).comp continuous_fst).continuousAt
        (one_sub_mul_mem_slitPlane hz hp.2)
  have hw_cont : ContinuousOn
      (fun p : ℂ × ℝ ↦
        (1 - (p.2 : ℂ) * z) ^ (-w p.1) * _root_.Complex.log (1 - (p.2 : ℂ) * z) * deriv w p.1)
      (Metric.closedBall s₀ r ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun p hp ↦ by
      have hslit := one_sub_mul_mem_slitPlane hz hp.2
      have hb : ContinuousAt (fun q : ℂ × ℝ ↦ 1 - (q.2 : ℂ) * z) p :=
        continuousAt_const.sub
          ((continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const)
      exact ((hb.cpow ((hw.neg.continuous).comp continuous_fst).continuousAt hslit).mul
        (hb.clog hslit)).mul (hw.deriv.continuous.comp continuous_fst).continuousAt
  obtain ⟨Mz, hMz⟩ := ((isCompact_closedBall s₀ r).prod isCompact_Icc).bddAbove_image
    (continuous_norm.comp_continuousOn hz_cont)
  obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall s₀ r).prod isCompact_Icc).bddAbove_image
    (continuous_norm.comp_continuousOn hw_cont)
  have hBu0 : 0 ≤ Bu := (norm_nonneg _).trans (hBu ⟨s₀, Metric.mem_closedBall_self hr.le, rfl⟩)
  have hMz0 : 0 ≤ Mz := (norm_nonneg _).trans (hMz ⟨(s₀, 0), ⟨Metric.mem_closedBall_self hr.le,
    ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (u s - 1) * (1 - (t : ℂ)) ^ (v s - 1) * (1 - (t : ℂ) * z) ^ (-w s)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (((t : ℂ) ^ (u s - 1) * _root_.Complex.log (t : ℂ) * deriv u s) *
        (1 - (t : ℂ)) ^ (v s - 1) +
      (t : ℂ) ^ (u s - 1) *
        ((1 - (t : ℂ)) ^ (v s - 1) * _root_.Complex.log (1 - (t : ℂ)) * deriv v s)) *
      (1 - (t : ℂ) * z) ^ (-w s) -
      (t : ℂ) ^ (u s - 1) * (1 - (t : ℂ)) ^ (v s - 1) *
        ((1 - (t : ℂ) * z) ^ (-w s) * _root_.Complex.log (1 - (t : ℂ) * z) * deriv w s)
  set C₁ : ℝ := (σ₁ / 2)⁻¹ * Bu * Mz
  set C₂ : ℝ := (σ₂ / 2)⁻¹ * Bv * Mz
  let bound : ℝ → ℝ := fun t ↦
    C₁ * (t ^ (σ₁ / 2 - 1) * (1 - t) ^ (σ₂ - 1)) +
      C₂ * (t ^ (σ₁ - 1) * (1 - t) ^ (σ₂ / 2 - 1)) +
      Mw * (t ^ (σ₁ - 1) * (1 - t) ^ (σ₂ - 1))
  have hbound_int : Integrable bound μ :=
    (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨half_pos hσ₁, hσ₂⟩).const_mul C₁).add
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hσ₁, half_pos hσ₂⟩).const_mul C₂)).add
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hσ₁, hσ₂⟩).const_mul Mw)
  have hF'0_cont : ContinuousOn (F' s₀) (Set.Ioo (0 : ℝ) 1) := by
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    have ht1 : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht.1
    have ht2 : 1 - (t : ℂ) ∈ slitPlane := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
    have ht3 : 1 - (t : ℂ) * z ∈ slitPlane := one_sub_mul_mem_slitPlane hz ⟨ht.1.le, ht.2.le⟩
    have hc1 : ContinuousAt (fun x : ℝ ↦ (x : ℂ)) t := continuous_ofReal.continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ 1 - (x : ℂ)) t :=
      continuousAt_const.sub continuous_ofReal.continuousAt
    have hc3 := continuousAt_one_sub_ofReal_mul z (t := t)
    exact (((((hc1.cpow continuousAt_const ht1).mul (hc1.clog ht1)).mul continuousAt_const).mul
      (hc2.cpow continuousAt_const ht2)).add
      ((hc1.cpow continuousAt_const ht1).mul
        (((hc2.cpow continuousAt_const ht2).mul (hc2.clog ht2)).mul continuousAt_const))).mul
      (hc3.cpow continuousAt_const ht3) |>.sub
      (((hc1.cpow continuousAt_const ht1).mul (hc2.cpow continuousAt_const ht2)).mul
        (((hc3.cpow continuousAt_const ht3).mul (hc3.clog ht3)).mul continuousAt_const))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (s := Metric.ball s₀ r) (bound := bound) (Metric.ball_mem_nhds s₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds s₀ hr) fun s hs ↦ by
      have hs' := hK_re (Metric.ball_subset_closedBall hs)
      exact (integrableOn_eulerKernel (w s) (hσ₁.trans hs'.1)
        (hσ₂.trans hs'.2) hz).aestronglyMeasurable)
    (integrableOn_eulerKernel (w s₀) hu0 hv0 hz)
    (hF'0_cont.aestronglyMeasurable measurableSet_Ioo)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
      have ht0 : 0 < t := ht.1
      have hsK := Metric.ball_subset_closedBall hs
      have hre := hK_re hsK
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t_lt : 1 - t < 1 := by linarith [ht0]
      have htu : ‖(t : ℂ) ^ (u s - 1)‖ ≤ t ^ (σ₁ - 1) := by
        rw [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith [hre.1])
      have htv : ‖(1 - (t : ℂ)) ^ (v s - 1)‖ ≤ (1 - t) ^ (σ₂ - 1) := by
        rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos h1t, sub_re, one_re]
        exact Real.rpow_le_rpow_of_exponent_ge h1t h1t_lt.le (by linarith [hre.2])
      have hlogt : ‖_root_.Complex.log (t : ℂ)‖ ≤ (σ₁ / 2)⁻¹ * t ^ (-(σ₁ / 2)) := by
        rw [← ofReal_log ht0.le, norm_real, Real.norm_eq_abs]
        exact abs_log_le_inv_mul_rpow_neg ht0 ht.2 (half_pos hσ₁)
      have hlog1t : ‖_root_.Complex.log (1 - (t : ℂ))‖ ≤ (σ₂ / 2)⁻¹ * (1 - t) ^ (-(σ₂ / 2)) := by
        rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
          ← ofReal_log h1t.le, norm_real, Real.norm_eq_abs]
        exact abs_log_le_inv_mul_rpow_neg h1t h1t_lt (half_pos hσ₂)
      have hdu : ‖deriv u s‖ ≤ Bu := hBu ⟨s, hsK, rfl⟩
      have hdv : ‖deriv v s‖ ≤ Bv := hBv ⟨s, hsK, rfl⟩
      have hmz : ‖(1 - (t : ℂ) * z) ^ (-w s)‖ ≤ Mz :=
        hMz ⟨(s, t), ⟨hsK, ⟨ht0.le, ht.2.le⟩⟩, rfl⟩
      have hmw :
          ‖(1 - (t : ℂ) * z) ^ (-w s) * _root_.Complex.log (1 - (t : ℂ) * z) *
            deriv w s‖ ≤ Mw :=
        hMw ⟨(s, t), ⟨hsK, ⟨ht0.le, ht.2.le⟩⟩, rfl⟩
      have hp1 : t ^ (σ₁ - 1) * t ^ (-(σ₁ / 2)) = t ^ (σ₁ / 2 - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hp2 : (1 - t) ^ (σ₂ - 1) * (1 - t) ^ (-(σ₂ / 2)) = (1 - t) ^ (σ₂ / 2 - 1) := by
        rw [← Real.rpow_add h1t]; congr 1; ring
      dsimp only [F', bound]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine (mul_le_mul (norm_add_le _ _) hmz (norm_nonneg _) (by positivity)).trans ?_
        rw [add_mul]; refine add_le_add ?_ ?_
        · rw [norm_mul, norm_mul, norm_mul]
          calc ‖(t : ℂ) ^ (u s - 1)‖ * ‖_root_.Complex.log (t : ℂ)‖ * ‖deriv u s‖ *
                ‖(1 - (t : ℂ)) ^ (v s - 1)‖ * Mz
              ≤ t ^ (σ₁ - 1) * ((σ₁ / 2)⁻¹ * t ^ (-(σ₁ / 2))) * Bu * (1 - t) ^ (σ₂ - 1) * Mz := by
                gcongr
            _ = C₁ * (t ^ (σ₁ / 2 - 1) * (1 - t) ^ (σ₂ - 1)) := by
                rw [← hp1]; dsimp only [C₁]; ring
        · rw [norm_mul, norm_mul, norm_mul]
          calc ‖(t : ℂ) ^ (u s - 1)‖ *
                (‖(1 - (t : ℂ)) ^ (v s - 1)‖ * ‖_root_.Complex.log (1 - (t : ℂ))‖ *
                  ‖deriv v s‖) * Mz
              ≤ t ^ (σ₁ - 1) *
                ((1 - t) ^ (σ₂ - 1) * ((σ₂ / 2)⁻¹ * (1 - t) ^ (-(σ₂ / 2))) * Bv) * Mz := by
                gcongr
            _ = C₂ * (t ^ (σ₁ - 1) * (1 - t) ^ (σ₂ / 2 - 1)) := by
                rw [← hp2]; dsimp only [C₂]; ring
      · rw [norm_mul, norm_mul]
        calc ‖(t : ℂ) ^ (u s - 1)‖ * ‖(1 - (t : ℂ)) ^ (v s - 1)‖ *
              ‖(1 - (t : ℂ) * z) ^ (-w s) * _root_.Complex.log (1 - (t : ℂ) * z) * deriv w s‖
            ≤ t ^ (σ₁ - 1) * (1 - t) ^ (σ₂ - 1) * Mw := by gcongr
          _ = Mw * (t ^ (σ₁ - 1) * (1 - t) ^ (σ₂ - 1)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s _
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have h1t_ne : 1 - (t : ℂ) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
      have hz_ne : 1 - (t : ℂ) * z ≠ 0 :=
        slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz ⟨ht.1.le, ht.2.le⟩)
      have hdu := ((hu s).hasDerivAt.sub_const 1).const_cpow (c := (t : ℂ)) (Or.inl ht_ne)
      have hdv := ((hv s).hasDerivAt.sub_const 1).const_cpow (c := 1 - (t : ℂ)) (Or.inl h1t_ne)
      have hdw := ((hw s).hasDerivAt.neg).const_cpow (c := 1 - (t : ℂ) * z) (Or.inl hz_ne)
      convert ((hdu.mul hdv).mul hdw) using 1
      simp only [F', Pi.mul_apply, Pi.neg_apply]
      ring)).2.differentiableAt

/-! #### Contiguous parameter-lifting recursions and power-series identities -/

private def liftC : ℕ → (ℂ → ℂ → ℂ → ℂ → ℂ) → (ℂ → ℂ → ℂ → ℂ → ℂ)
  | 0, F, a, b, c, z => F a b c z
  | n + 1, F, a, b, c, z =>
      c * liftC n F a b (c + 1) z + a * b * z * liftC n F (a + 1) (b + 1) (c + 2) z

private def liftB : ℕ → (ℂ → ℂ → ℂ → ℂ → ℂ) → (ℂ → ℂ → ℂ → ℂ → ℂ)
  | 0, G, a, b, c, z => G a b c z
  | m + 1, G, a, b, c, z =>
      liftB m G a (b + 1) c z - a * z * liftB m G (a + 1) (b + 1) (c + 1) z

private lemma eval_ascPochhammer_succ_left_complex (k : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (k + 1)).eval a = a * (ascPochhammer ℂ k).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]; simp

private lemma inv_factorial_eq_mul_inv_factorial_succ (k : ℕ) :
    ((k ! : ℂ))⁻¹ = ((k + 1 : ℕ) : ℂ) * (((k + 1)! : ℂ))⁻¹ := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ hk1]

private lemma coeff_regularizedGaussHGFunSeries_zero (a b c : ℂ) :
    (regularizedGaussHGFunSeries a b c).coeff 0 = (Gamma c)⁻¹ := by
  simp [coeff_regularizedGaussHGFunSeries]

private lemma coeff_regularizedGaussHGFunSeries_liftC (a b c : ℂ) (k : ℕ) :
    (regularizedGaussHGFunSeries a b c).coeff (k + 1) =
      c * (regularizedGaussHGFunSeries a b (c + 1)).coeff (k + 1) +
        a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 2)).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [eval_ascPochhammer_succ_left_complex k a, eval_ascPochhammer_succ_left_complex k b,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + ((k + 1 : ℕ) : ℂ)),
    inv_factorial_eq_mul_inv_factorial_succ k,
    show c + (1 : ℂ) + ((k + 1 : ℕ) : ℂ) = c + ((k + 1 : ℕ) : ℂ) + 1 by ring,
    show c + (2 : ℂ) + (k : ℂ) = c + ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
  push_cast; ring

private lemma coeff_regularizedGaussHGFunSeries_liftB (a b c : ℂ) (k : ℕ) :
    (regularizedGaussHGFunSeries a b c).coeff (k + 1) =
      (regularizedGaussHGFunSeries a (b + 1) c).coeff (k + 1) -
        a * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [eval_ascPochhammer_succ_left_complex k a, eval_ascPochhammer_succ_left_complex k b,
    ascPochhammer_succ_eval k (b + 1), inv_factorial_eq_mul_inv_factorial_succ k,
    show c + (1 : ℂ) + (k : ℂ) = c + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  push_cast; ring

private lemma coeff_regularizedGaussHGFunSeries_deriv (a b c : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (k + 1) =
      a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [eval_ascPochhammer_succ_left_complex k a, eval_ascPochhammer_succ_left_complex k b,
    inv_factorial_eq_mul_inv_factorial_succ k,
    show c + (1 : ℂ) + (k : ℂ) = c + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  push_cast; ring

private lemma coeff_regularizedGaussHGFunSeries_ode (a b c : ℂ) (k : ℕ) :
    (c + k) * (((k : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (k + 1)) =
      (a + k) * (b + k) * (regularizedGaussHGFunSeries a b c).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv, ascPochhammer_succ_eval]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + (k : ℂ)),
    inv_factorial_eq_mul_inv_factorial_succ k,
    show c + ((k + 1 : ℕ) : ℂ) = c + (k : ℂ) + 1 by push_cast; ring]
  push_cast; ring

private lemma hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (regularizedGaussHGFun a b c z) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((regularizedGaussHGFunSeries a b c).hasSum hmem).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]; simp [mul_comm]

private lemma regularizedGaussHGFun_liftC_step (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      c * regularizedGaussHGFun a b (c + 1) z +
        a * b * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z := by
  have hs0 := hasSum_regularizedGaussHGFun a b c hz
  have hs1 := (hasSum_regularizedGaussHGFun a b (c + 1) hz).mul_left c
  have hs2 := (hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 2) hz).mul_left (a * b * z)
  rw [← hasSum_nat_add_iff' 1] at hs0 hs1
  simp only [range_one, sum_singleton, pow_zero, mul_one,
    coeff_regularizedGaussHGFunSeries_zero] at hs0 hs1
  have hcomb := hs1.add hs2
  rw [← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one c] at hcomb
  linear_combination hs0.unique (hcomb.congr_fun fun k ↦ by
    rw [coeff_regularizedGaussHGFunSeries_liftC a b c k, pow_succ]; ring)

private lemma regularizedGaussHGFun_liftB_step (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a (b + 1) c z -
        a * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z := by
  have hs0 := hasSum_regularizedGaussHGFun a b c hz
  have hs1 := hasSum_regularizedGaussHGFun a (b + 1) c hz
  have hs2 := (hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).mul_left (a * z)
  rw [← hasSum_nat_add_iff' 1] at hs0 hs1
  simp only [range_one, sum_singleton, pow_zero, mul_one,
    coeff_regularizedGaussHGFunSeries_zero] at hs0 hs1
  linear_combination hs0.unique ((hs1.sub hs2).congr_fun fun k ↦ by
    rw [coeff_regularizedGaussHGFunSeries_liftB a b c k, pow_succ]; ring)

private lemma re_add_two_sub_add_one (c b : ℂ) : (c + 2 - (b + 1)).re = (c - b).re + 1 := by
  rw [show c + 2 - (b + 1) = (c - b) + 1 by ring, add_re, one_re]

private lemma liftC_eq_regularizedGaussHGFun :
    ∀ (N : ℕ) (a b c z : ℂ), 0 < b.re → 0 < (c - b).re + N → ‖z‖ < 1 →
      liftC N eulerRegularizedIntegral a b c z = regularizedGaussHGFun a b c z
  | 0, a, b, c, z, hb, hcb, hz =>
      eulerRegularizedIntegral_eq_regularizedGaussHGFun a hb (by simpa using hcb) hz
  | N + 1, a, b, c, z, hb, hcb, hz => by
      have h1 := liftC_eq_regularizedGaussHGFun N a b (c + 1) z hb
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      have h2 := liftC_eq_regularizedGaussHGFun N (a + 1) (b + 1) (c + 2) z
        (by simp only [add_re, one_re]; linarith)
        (by rw [re_add_two_sub_add_one]; push_cast at hcb; linarith) hz
      rw [liftC, h1, h2, ← regularizedGaussHGFun_liftC_step a b c hz]

private lemma liftB_liftC_eq_regularizedGaussHGFun :
    ∀ (M N : ℕ) (a b c z : ℂ), 0 < b.re + M → 0 < (c - b).re - M + N → ‖z‖ < 1 →
      liftB M (liftC N eulerRegularizedIntegral) a b c z = regularizedGaussHGFun a b c z
  | 0, N, a, b, c, z, hb, hcb, hz =>
      liftC_eq_regularizedGaussHGFun N a b c z (by simpa using hb) (by simpa using hcb) hz
  | M + 1, N, a, b, c, z, hb, hcb, hz => by
      have h1 := liftB_liftC_eq_regularizedGaussHGFun M N a (b + 1) c z
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      have h2 := liftB_liftC_eq_regularizedGaussHGFun M N (a + 1) (b + 1) (c + 1) z
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      rw [liftB, h1, h2, ← regularizedGaussHGFun_liftB_step a b c hz]

private lemma analyticOnNhd_liftC :
    ∀ (N : ℕ) (a b c : ℂ), 0 < b.re → 0 < (c - b).re + N →
      AnalyticOnNhd ℂ (liftC N eulerRegularizedIntegral a b c) cutPlane
  | 0, a, b, c, hb, hcb => analyticOnNhd_eulerRegularizedIntegral a hb (by simpa using hcb)
  | N + 1, a, b, c, hb, hcb => by
      have h1 := analyticOnNhd_liftC N a b (c + 1) hb
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
      have h2 := analyticOnNhd_liftC N (a + 1) (b + 1) (c + 2)
        (by simp only [add_re, one_re]; linarith)
        (by rw [re_add_two_sub_add_one]; push_cast at hcb; linarith)
      exact (analyticOnNhd_const.mul h1).add ((analyticOnNhd_const.mul analyticOnNhd_id).mul h2)

private lemma analyticOnNhd_liftB_liftC :
    ∀ (M N : ℕ) (a b c : ℂ), 0 < b.re + M → 0 < (c - b).re - M + N →
      AnalyticOnNhd ℂ (liftB M (liftC N eulerRegularizedIntegral) a b c) cutPlane
  | 0, N, a, b, c, hb, hcb => analyticOnNhd_liftC N a b c (by simpa using hb) (by simpa using hcb)
  | M + 1, N, a, b, c, hb, hcb => by
      have h1 := analyticOnNhd_liftB_liftC M N a (b + 1) c
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
      have h2 := analyticOnNhd_liftB_liftC M N (a + 1) (b + 1) (c + 1)
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
      exact h1.sub ((analyticOnNhd_const.mul analyticOnNhd_id).mul h2)

private lemma differentiableAt_liftC_abc :
    ∀ (N : ℕ) (z s₀ : ℂ) (fa fb fc : ℂ → ℂ),
      Differentiable ℂ fa → Differentiable ℂ fb → Differentiable ℂ fc →
      0 < (fb s₀).re → 0 < (fc s₀ - fb s₀).re + N → z ∈ cutPlane →
      DifferentiableAt ℂ (fun s ↦ liftC N eulerRegularizedIntegral (fa s) (fb s) (fc s) z) s₀
  | 0, z, s₀, fa, fb, fc, hfa, hfb, hfc, hb, hcb, hz =>
      differentiableAt_eulerIntegral_wuv hz hfa hfb (hfc.sub hfb) hb (by simpa using hcb)
  | N + 1, z, s₀, fa, fb, fc, hfa, hfb, hfc, hb, hcb, hz => by
      have h1 := differentiableAt_liftC_abc N z s₀ fa fb (fun s ↦ fc s + 1) hfa hfb
        (hfc.add (differentiable_const 1)) hb
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      have h2 := differentiableAt_liftC_abc N z s₀ (fun s ↦ fa s + 1) (fun s ↦ fb s + 1)
        (fun s ↦ fc s + 2)
        (hfa.add (differentiable_const 1)) (hfb.add (differentiable_const 1))
        (hfc.add (differentiable_const 2))
        (by simp only [add_re, one_re]; linarith)
        (by rw [re_add_two_sub_add_one]; push_cast at hcb; linarith) hz
      exact ((hfc s₀).mul h1).add ((((hfa s₀).mul (hfb s₀)).mul_const z).mul h2)

private lemma differentiableAt_liftB_liftC_abc :
    ∀ (M N : ℕ) (z s₀ : ℂ) (fa fb fc : ℂ → ℂ),
      Differentiable ℂ fa → Differentiable ℂ fb → Differentiable ℂ fc →
      0 < (fb s₀).re + M → 0 < (fc s₀ - fb s₀).re - M + N → z ∈ cutPlane →
      DifferentiableAt ℂ
        (fun s ↦ liftB M (liftC N eulerRegularizedIntegral) (fa s) (fb s) (fc s) z) s₀
  | 0, N, z, s₀, fa, fb, fc, hfa, hfb, hfc, hb, hcb, hz =>
      differentiableAt_liftC_abc N z s₀ fa fb fc hfa hfb hfc
        (by simpa using hb) (by simpa using hcb) hz
  | M + 1, N, z, s₀, fa, fb, fc, hfa, hfb, hfc, hb, hcb, hz => by
      have h1 := differentiableAt_liftB_liftC_abc M N z s₀ fa (fun s ↦ fb s + 1) fc
        hfa (hfb.add (differentiable_const 1)) hfc
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      have h2 := differentiableAt_liftB_liftC_abc M N z s₀ (fun s ↦ fa s + 1)
        (fun s ↦ fb s + 1) (fun s ↦ fc s + 1)
        (hfa.add (differentiable_const 1)) (hfb.add (differentiable_const 1))
        (hfc.add (differentiable_const 1))
        (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith) hz
      exact h1.sub (((hfa s₀).mul_const z).mul h2)

/-! #### Public `regularizedGaussHGFunCut` and `ordinaryHypergeometricCut` APIs -/

/-- Canonical analytic continuation of the regularized Gaussian hypergeometric function
`Complex.regularizedGaussHGFun a b c` from the open unit disk `{z : ℂ | ‖z‖ < 1}` to
`PaperLib.Complex.cutPlane = ℂ \ [1, ∞)`, valid for all complex parameters `a b c : ℂ`. -/
def regularizedGaussHGFunCut (a b c z : ℂ) : ℂ :=
  liftB (⌊1 - b.re⌋₊) (liftC (⌊1 - ((c - b).re - (⌊1 - b.re⌋₊ : ℝ))⌋₊) eulerRegularizedIntegral)
    a b c z

private lemma regularizedGaussHGFunCut_def (a b c z : ℂ) :
    regularizedGaussHGFunCut a b c z =
      liftB (⌊1 - b.re⌋₊)
        (liftC (⌊1 - ((c - b).re - (⌊1 - b.re⌋₊ : ℝ))⌋₊) eulerRegularizedIntegral) a b c z := rfl

private lemma floor_one_sub_add_pos (x : ℝ) : 0 < x + (⌊1 - x⌋₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one (1 - x)]

/-- On the open unit disk `‖z‖ < 1`, `PaperLib.Complex.regularizedGaussHGFunCut a b c z`
coincides with the power-series definition `Complex.regularizedGaussHGFun a b c z` for all
`a b c : ℂ`. -/
theorem regularizedGaussHGFunCut_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFunCut a b c z = regularizedGaussHGFun a b c z :=
  liftB_liftC_eq_regularizedGaussHGFun _ _ a b c z (floor_one_sub_add_pos b.re)
    (floor_one_sub_add_pos ((c - b).re - (⌊1 - b.re⌋₊ : ℝ))) hz

/-- At `z = 0`, `PaperLib.Complex.regularizedGaussHGFunCut a b c 0 = (Γ(c))⁻¹`. -/
@[simp, grind =]
theorem regularizedGaussHGFunCut_zero (a b c : ℂ) :
    regularizedGaussHGFunCut a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c (by simp)]
  have hs := hasSum_regularizedGaussHGFun a b c (z := 0) (by simp)
  let f0 : ℕ → ℂ := fun n ↦ (regularizedGaussHGFunSeries a b c).coeff n * (0 : ℂ) ^ n
  have h0 : HasSum f0 (f0 0) :=
    hasSum_single 0 fun n hn ↦ by dsimp only [f0]; rw [zero_pow hn, mul_zero]
  rw [hs.unique h0]
  simp [f0, coeff_regularizedGaussHGFunSeries_zero]

/-- For every `a b c : ℂ`, `PaperLib.Complex.regularizedGaussHGFunCut a b c` is complex-analytic
on neighborhoods throughout `PaperLib.Complex.cutPlane`. -/
theorem analyticOnNhd_regularizedGaussHGFunCut (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFunCut a b c) cutPlane :=
  analyticOnNhd_liftB_liftC _ _ a b c (floor_one_sub_add_pos b.re)
    (floor_one_sub_add_pos ((c - b).re - (⌊1 - b.re⌋₊ : ℝ)))

/-- **Uniqueness of the cut-plane analytic continuation**: any function `f` analytic on
`PaperLib.Complex.cutPlane` that agrees with `Complex.regularizedGaussHGFun a b c` on the open
unit disk equals `PaperLib.Complex.regularizedGaussHGFunCut a b c` throughout
`PaperLib.Complex.cutPlane`. -/
theorem eqOn_regularizedGaussHGFunCut_of_analyticOnNhd {a b c : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f cutPlane)
    (hball : ∀ z : ℂ, ‖z‖ < 1 → f z = regularizedGaussHGFun a b c z) :
    Set.EqOn f (regularizedGaussHGFunCut a b c) cutPlane := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_regularizedGaussHGFunCut a b c)
    isConnected_cutPlane.isPreconnected (by simp : (0 : ℂ) ∈ cutPlane) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [hball z hz, regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hz]

private lemma regularizedGaussHGFunCut_eq_lift {M N : ℕ} {a b c z : ℂ}
    (hb : 0 < b.re + M) (hcb : 0 < (c - b).re - M + N) (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z = liftB M (liftC N eulerRegularizedIntegral) a b c z :=
  (eqOn_regularizedGaussHGFunCut_of_analyticOnNhd
    (analyticOnNhd_liftB_liftC M N a b c hb hcb)
    (fun w hw ↦ liftB_liftC_eq_regularizedGaussHGFun M N a b c w hb hcb hw) hz).symm

/-- **Euler's regularized Beta integral representation on `PaperLib.Complex.cutPlane`**: for
`0 < b.re`, `0 < (c - b).re`, and `z ∈ cutPlane`,
`regularizedGaussHGFunCut a b c z = (Γ(b) Γ(c - b))⁻¹ ∫₀¹ t^(b - 1) (1 - t)^(c - b - 1)`
`(1 - t z)^(-a) dt`. -/
theorem regularizedGaussHGFunCut_eq_betaIntegral (a : ℂ) {b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z =
      (Gamma b * Gamma (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
  regularizedGaussHGFunCut_eq_lift (M := 0) (N := 0) (by simpa using hb) (by simpa using hcb) hz

/-- Upper-parameter symmetry `regularizedGaussHGFunCut a b c z = regularizedGaussHGFunCut b a c z`
for all `a b c : ℂ` and `z ∈ PaperLib.Complex.cutPlane`. -/
theorem regularizedGaussHGFunCut_symm (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z = regularizedGaussHGFunCut b a c z :=
  (eqOn_regularizedGaussHGFunCut_of_analyticOnNhd
    (analyticOnNhd_regularizedGaussHGFunCut b a c)
    (fun w hw ↦ by
      rw [regularizedGaussHGFunCut_eq_regularizedGaussHGFun b a c hw, regularizedGaussHGFun_symm])
    hz).symm

/-- For any entire parameter curves `fa, fb, fc : ℂ → ℂ` and fixed `z ∈ cutPlane`,
`s ↦ regularizedGaussHGFunCut (fa s) (fb s) (fc s) z` is entire. -/
theorem differentiable_regularizedGaussHGFunCut_comp {fa fb fc : ℂ → ℂ}
    (hfa : Differentiable ℂ fa) (hfb : Differentiable ℂ fb) (hfc : Differentiable ℂ fc)
    {z : ℂ} (hz : z ∈ cutPlane) :
    Differentiable ℂ (fun s ↦ regularizedGaussHGFunCut (fa s) (fb s) (fc s) z) := by
  intro s₀
  set M : ℕ := ⌊2 - (fb s₀).re⌋₊
  set N : ℕ := ⌊2 - ((fc s₀ - fb s₀).re - (M : ℝ))⌋₊
  have hM : 1 < (fb s₀).re + (M : ℝ) := by linarith [Nat.lt_floor_add_one (2 - (fb s₀).re)]
  have hN : 1 < (fc s₀ - fb s₀).re - (M : ℝ) + (N : ℝ) := by
    linarith [Nat.lt_floor_add_one (2 - ((fc s₀ - fb s₀).re - (M : ℝ)))]
  have hd := differentiableAt_liftB_liftC_abc M N z s₀ fa fb fc hfa hfb hfc
    (by linarith) (by linarith) hz
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen {s : ℂ | 0 < (fb s).re + (M : ℝ) ∧
      0 < (fc s - fb s).re - (M : ℝ) + (N : ℝ)} :=
    (isOpen_lt continuous_const
      ((continuous_re.comp hfb.continuous).add continuous_const)).inter
      (isOpen_lt continuous_const
        (((continuous_re.comp (hfc.sub hfb).continuous).sub continuous_const).add continuous_const))
  filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with s hs
  exact regularizedGaussHGFunCut_eq_lift hs.1 hs.2 hz

/-- For fixed `b c : ℂ` and `z ∈ cutPlane`, `a ↦ regularizedGaussHGFunCut a b c z` is entire. -/
theorem analyticOnNhd_regularizedGaussHGFunCut_left (b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    AnalyticOnNhd ℂ (fun a ↦ regularizedGaussHGFunCut a b c z) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_regularizedGaussHGFunCut_comp differentiable_id (differentiable_const b)
      (differentiable_const c) hz)

/-- For fixed `a c : ℂ` and `z ∈ cutPlane`, `b ↦ regularizedGaussHGFunCut a b c z` is entire. -/
theorem analyticOnNhd_regularizedGaussHGFunCut_middle (a c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    AnalyticOnNhd ℂ (fun b ↦ regularizedGaussHGFunCut a b c z) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_regularizedGaussHGFunCut_comp (differentiable_const a) differentiable_id
      (differentiable_const c) hz)

/-- For fixed `a b : ℂ` and `z ∈ cutPlane`, `c ↦ regularizedGaussHGFunCut a b c z` is entire. -/
theorem analyticOnNhd_regularizedGaussHGFunCut_right (a b : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    AnalyticOnNhd ℂ (fun c ↦ regularizedGaussHGFunCut a b c z) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_regularizedGaussHGFunCut_comp (differentiable_const a) (differentiable_const b)
      differentiable_id hz)

/-! #### Derivative and Gauss Hypergeometric ODE on `PaperLib.Complex.cutPlane` -/

private lemma summable_norm_regularizedGaussHGFun (a b c : ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * r ^ n) := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((regularizedGaussHGFunSeries a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_comm]

private lemma hasDerivAt_regularizedGaussHGFun_ball (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) z := by
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  let g : ℕ → ℂ → ℂ := fun m w ↦ (regularizedGaussHGFunSeries a b c).coeff m * w ^ m
  let g' : ℕ → ℂ → ℂ := fun m w ↦
    (m : ℂ) * (regularizedGaussHGFunSeries a b c).coeff m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | n + 1 => ‖a * b‖ *
        (‖(regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n‖ * R ^ n)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hR0.le hR1).mul_left _
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul ((regularizedGaussHGFunSeries a b c).coeff m)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → ‖g' m w‖ ≤ u m := by
    intro m w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, Nat.cast_succ, coeff_regularizedGaussHGFunSeries_deriv a b c n,
        norm_mul, norm_mul, norm_pow, mul_assoc]; gcongr
  have hg0 : Summable (fun m ↦ g m 0) :=
    (hasSum_regularizedGaussHGFun a b c (z := 0) (by simp)).summable
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hzR
  have hfun : regularizedGaussHGFun a b c =ᶠ[𝓝 z] fun w : ℂ ↦ ∑' m, g m w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasSum_regularizedGaussHGFun a b c hw).tsum_eq.symm
  refine (hd.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hsum_rhs : HasSum (fun m : ℕ ↦ g' m z)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ range 1, g' i z = 0 := by simp [g']
    rw [h0, sub_zero]
    refine ((hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b)).congr_fun fun n ↦ ?_
    dsimp only [g']
    rw [Nat.add_sub_cancel, Nat.cast_succ, coeff_regularizedGaussHGFunSeries_deriv a b c n,
      mul_assoc]
  exact hsum_rhs.tsum_eq

private lemma hasSum_mul_pow_shift₁_complex (g : ℕ → ℂ) (z S : ℂ)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma regularizedGaussHGFun_ode_ball (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (regularizedGaussHGFun a b c)) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFun a b c) z -
      a * b * regularizedGaussHGFun a b c z = 0 := by
  let f : ℂ → ℂ := regularizedGaussHGFun a b c
  let d : ℕ → ℂ := (regularizedGaussHGFunSeries a b c).coeff
  have hf0 : HasSum (fun n : ℕ ↦ d n * z ^ n) (f z) := hasSum_regularizedGaussHGFun a b c hz
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * d (n + 1) * z ^ n) (deriv f z) := by
    rw [show f = regularizedGaussHGFun a b c from rfl,
      (hasDerivAt_regularizedGaussHGFun_ball a b c hz).deriv]
    refine ((hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b)).congr_fun fun n ↦ ?_
    dsimp only [d]; rw [coeff_regularizedGaussHGFunSeries_deriv a b c n, mul_assoc]
  have hd_nhd : deriv f =ᶠ[𝓝 z]
      fun w ↦ a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_regularizedGaussHGFun_ball a b c hw).deriv
  have hd2_eq : deriv (deriv f) z =
      (a * b) * ((a + 1) * (b + 1) * regularizedGaussHGFun (a + 2) (b + 2) (c + 2) z) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_regularizedGaussHGFun_ball (a + 1) (b + 1) (c + 1) hz).const_mul (a * b)).deriv]
    simp [add_assoc, one_add_one_eq_two]
  have hf2 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 2) * ((m : ℂ) + 1) * d (m + 2) * z ^ m)
      (deriv (deriv f) z) := by
    rw [hd2_eq]
    refine (((hasSum_regularizedGaussHGFun (a + 2) (b + 2) (c + 2) hz).mul_left
      ((a + 1) * (b + 1))).mul_left (a * b)).congr_fun fun m ↦ ?_
    have hstep1 := coeff_regularizedGaussHGFunSeries_deriv a b c (m + 1)
    have hstep2 := coeff_regularizedGaussHGFunSeries_deriv (a + 1) (b + 1) (c + 1) m
    simp only [add_assoc, one_add_one_eq_two] at hstep2
    dsimp only [d]; push_cast at hstep1 ⊢
    linear_combination ((m : ℂ) + 1) * z ^ m * hstep1 + (a * b) * z ^ m * hstep2
  have hzf2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) + 1) * d (n + 1) * z ^ n)
      (z * deriv (deriv f) z) :=
    (hasSum_mul_pow_shift₁_complex _ z _ hf2).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hz2f2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * d n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    have h := hasSum_mul_pow_shift₁_complex _ z _ hzf2
    rw [← mul_assoc, ← sq] at h
    refine h.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hzf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * d n * z ^ n) (z * deriv f z) :=
    (hasSum_mul_pow_shift₁_complex _ z _ hf1).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hcomb := (hzf2.add (hf1.mul_left c)).sub
    ((hz2f2.add (hzf1.mul_left (a + b + 1))).add (hf0.mul_left (a * b)))
  linear_combination hcomb.unique ((hasSum_zero (α := ℂ)).congr_fun fun n ↦ calc
      (n : ℂ) * ((n : ℂ) + 1) * d (n + 1) * z ^ n + c * (((n : ℂ) + 1) * d (n + 1) * z ^ n) -
        ((n : ℂ) * ((n : ℂ) - 1) * d n * z ^ n + (a + b + 1) * ((n : ℂ) * d n * z ^ n) +
          a * b * (d n * z ^ n))
        = ((c + n) * (((n : ℂ) + 1) * d (n + 1)) - (a + n) * (b + n) * d n) * z ^ n := by ring
      _ = 0 := by rw [coeff_regularizedGaussHGFunSeries_ode a b c n, sub_self, zero_mul])

/-- Derivative shift formula
`deriv (regularizedGaussHGFunCut a b c) z =`
`a * b * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) z`
on `PaperLib.Complex.cutPlane` for all `a b c : ℂ`. -/
theorem deriv_regularizedGaussHGFunCut (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    deriv (regularizedGaussHGFunCut a b c) z =
      a * b * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) z := by
  have hf_an := (analyticOnNhd_regularizedGaussHGFunCut a b c).deriv
  have hg_an : AnalyticOnNhd ℂ
      (fun w ↦ a * b * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) w) cutPlane :=
    analyticOnNhd_const.mul (analyticOnNhd_regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1))
  refine hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isConnected_cutPlane.isPreconnected
    (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  have hball_eq : regularizedGaussHGFunCut a b c =ᶠ[𝓝 (0 : ℂ)] regularizedGaussHGFun a b c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hw
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, hball_eq.deriv] with w hw hdw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [hdw, (hasDerivAt_regularizedGaussHGFun_ball a b c hw).deriv,
    regularizedGaussHGFunCut_eq_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hw]

/-- Derivative shift law `HasDerivAt` for `PaperLib.Complex.regularizedGaussHGFunCut a b c` on
`PaperLib.Complex.cutPlane` for all `a b c : ℂ`. -/
theorem hasDerivAt_regularizedGaussHGFunCut (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    HasDerivAt (regularizedGaussHGFunCut a b c)
      (a * b * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) z) z := by
  rw [← deriv_regularizedGaussHGFunCut a b c hz]
  exact ((analyticOnNhd_regularizedGaussHGFunCut a b c z hz).differentiableAt).hasDerivAt

/-- **Gauss's hypergeometric differential equation on `PaperLib.Complex.cutPlane`**: for all
`a b c : ℂ` and `z ∈ cutPlane`, `f = regularizedGaussHGFunCut a b c` satisfies
`z (1 - z) f''(z) + (c - (a + b + 1) z) f'(z) - a b f(z) = 0`. -/
theorem regularizedGaussHGFunCut_ode (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    z * (1 - z) * deriv (deriv (regularizedGaussHGFunCut a b c)) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFunCut a b c) z -
      a * b * regularizedGaussHGFunCut a b c z = 0 := by
  let f := regularizedGaussHGFunCut a b c
  have hf : AnalyticOnNhd ℂ f cutPlane := analyticOnNhd_regularizedGaussHGFunCut a b c
  have hL : AnalyticOnNhd ℂ
      (fun w ↦ w * (1 - w) * deriv (deriv f) w + (c - (a + b + 1) * w) * deriv f w - a * b * f w)
      cutPlane :=
    (((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul hf.deriv.deriv).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul hf.deriv)).sub
      (analyticOnNhd_const.mul hf)
  refine hL.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_cutPlane.isPreconnected
    (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  have hball_eq : f =ᶠ[𝓝 (0 : ℂ)] regularizedGaussHGFun a b c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hw
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, hball_eq, hball_eq.deriv,
    hball_eq.deriv.deriv] with w hw hfw hdw hd2w
  rw [Metric.mem_ball, dist_zero_right] at hw
  simp only [Pi.zero_apply, hfw, hdw, hd2w]
  exact regularizedGaussHGFun_ode_ball a b c hw

/-! #### Unregularized `ordinaryHypergeometricCut` on `PaperLib.Complex.cutPlane` -/

/-- Analytic continuation of Gauss's ordinary hypergeometric function `₂F₁(a, b; c; z)` to
`PaperLib.Complex.cutPlane = ℂ \ [1, ∞)`, defined as
`Γ(c) * PaperLib.Complex.regularizedGaussHGFunCut a b c z`. -/
def ordinaryHypergeometricCut (a b c z : ℂ) : ℂ :=
  Gamma c * regularizedGaussHGFunCut a b c z

/-- Definitional unfolding of `PaperLib.Complex.ordinaryHypergeometricCut`. -/
lemma ordinaryHypergeometricCut_def (a b c z : ℂ) :
    ordinaryHypergeometricCut a b c z = Gamma c * regularizedGaussHGFunCut a b c z := by rfl

/-- On the open unit disk `‖z‖ < 1`, when `c` is not a nonpositive integer,
`PaperLib.Complex.ordinaryHypergeometricCut a b c z` agrees with `₂F₁ a b c z`. -/
theorem ordinaryHypergeometricCut_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    ordinaryHypergeometricCut a b c z = ₂F₁ a b c z := by
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc
  rw [ordinaryHypergeometricCut_def, regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hz,
    ← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ hGc]

/-- Dividing `PaperLib.Complex.ordinaryHypergeometricCut a b c z` by `Γ(c)` recovers
`PaperLib.Complex.regularizedGaussHGFunCut a b c z` whenever `c` is not a nonpositive integer. -/
theorem ordinaryHypergeometricCut_div_Gamma_eq (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (z : ℂ) :
    ordinaryHypergeometricCut a b c z / Gamma c = regularizedGaussHGFunCut a b c z :=
  mul_div_cancel_left₀ _ (Gamma_ne_zero hc)

/-- At `z = 0`, `PaperLib.Complex.ordinaryHypergeometricCut a b c 0 = 1` when `c ∉ -ℕ`. -/
@[simp, grind =]
theorem ordinaryHypergeometricCut_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) :
    ordinaryHypergeometricCut a b c 0 = 1 := by
  rw [ordinaryHypergeometricCut_def, regularizedGaussHGFunCut_zero,
    mul_inv_cancel₀ (Gamma_ne_zero hc)]

/-- Upper-parameter symmetry
`ordinaryHypergeometricCut a b c z = ordinaryHypergeometricCut b a c z` on
`PaperLib.Complex.cutPlane`. -/
theorem ordinaryHypergeometricCut_symm (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    ordinaryHypergeometricCut a b c z = ordinaryHypergeometricCut b a c z := by
  rw [ordinaryHypergeometricCut_def, ordinaryHypergeometricCut_def,
    regularizedGaussHGFunCut_symm a b c hz]

/-- For every `a b c : ℂ`, `PaperLib.Complex.ordinaryHypergeometricCut a b c` is complex-analytic
on neighborhoods throughout `PaperLib.Complex.cutPlane`. -/
theorem analyticOnNhd_ordinaryHypergeometricCut (a b c : ℂ) :
    AnalyticOnNhd ℂ (ordinaryHypergeometricCut a b c) cutPlane :=
  analyticOnNhd_const.mul (analyticOnNhd_regularizedGaussHGFunCut a b c)

/-! ### 3. Unit-Circle Convergence and Abel Radial Boundary Evaluation -/

private lemma coeff_regularizedGaussHGFunSeries_eq_zero_of_neg_nat {a b c : ℂ} {m k : ℕ}
    (hab : a = -(m : ℂ) ∨ b = -(m : ℂ)) (hmk : m < k) :
    (regularizedGaussHGFunSeries a b c).coeff k = 0 := by
  rw [coeff_regularizedGaussHGFunSeries]
  rcases hab with rfl | rfl <;>
    simp [ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hmk]

private lemma regularizedGaussHGFunCut_eq_sum_of_neg_nat {a b c z : ℂ} {m : ℕ}
    (hab : a = -(m : ℂ) ∨ b = -(m : ℂ)) (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z =
      ∑ k ∈ Finset.range (m + 1), (regularizedGaussHGFunSeries a b c).coeff k * z ^ k := by
  let P : ℂ → ℂ := fun w ↦
    ∑ k ∈ Finset.range (m + 1), (regularizedGaussHGFunSeries a b c).coeff k * w ^ k
  have hP_an : AnalyticOnNhd ℂ P cutPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w _ ↦ ?_) isOpen_cutPlane
    exact (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pow k).const_mul _).differentiableWithinAt
  refine (eqOn_regularizedGaussHGFunCut_of_analyticOnNhd hP_an (fun w hw ↦ ?_) hz).symm
  have hfin : HasSum (fun k : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff k * w ^ k) (P w) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [coeff_regularizedGaussHGFunSeries_eq_zero_of_neg_nat hab
        (by rw [Finset.mem_range, not_lt] at hk; omega), zero_mul]
  exact hfin.unique (hasSum_regularizedGaussHGFun a b c hw)

private lemma coeff_regularizedGaussHGFunSeries_eq_gamma_ratio {a b c : ℂ}
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (k : ℕ) :
    (regularizedGaussHGFunSeries a b c).coeff k =
      (Gamma a * Gamma b)⁻¹ *
        (Gamma ((k : ℂ) + a) / Gamma ((k : ℂ) + c)) *
        (Gamma ((k : ℂ) + b) / Gamma ((k : ℂ) + 1)) := by
  rw [coeff_regularizedGaussHGFunSeries, ← Gamma_add_nat_div_Gamma_eq a ha,
    ← Gamma_add_nat_div_Gamma_eq b hb, ← Gamma_nat_eq_factorial k,
    add_comm a, add_comm b, add_comm c]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma norm_gamma_ratio_le_two_mul_rpow {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk_pos : (0 : ℝ) < k)
    (hk_ceil : 16 + 12 * R ^ 2 + 4 * R ≤ (k : ℝ)) {u v : ℂ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖Gamma ((k : ℂ) + u) / Gamma ((k : ℂ) + v)‖ ≤ 2 * (k : ℝ) ^ (u - v).re := by
  have hk_base : 8 + 6 * R ^ 2 + 2 * R ≤ (k : ℝ) := by nlinarith
  have h := (norm_gamma_ratio_div_cpow_sub_one_le hR hk_base hu hv).trans
    ((div_le_one hk_pos).mpr hk_ceil)
  have htri := norm_sub_norm_le
    (Gamma ((k : ℂ) + u) / Gamma ((k : ℂ) + v) / (k : ℂ) ^ (u - v)) 1
  rw [norm_one] at htri
  have h2 : ‖Gamma ((k : ℂ) + u) / Gamma ((k : ℂ) + v) / (k : ℂ) ^ (u - v)‖ ≤ 2 := by linarith
  have hpow : ‖(k : ℂ) ^ (u - v)‖ = (k : ℝ) ^ (u - v).re := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hk_pos]
  rwa [norm_div, hpow, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)] at h2

private lemma exists_norm_coeff_regularizedGaussHGFunSeries_le {a b c : ℂ}
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) :
    ∃ (K₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k ≥ K₀, 1 ≤ k ∧
      ‖(regularizedGaussHGFunSeries a b c).coeff k‖ ≤
        C * (k : ℝ) ^ ((a + b - c).re - 1) := by
  set R : ℝ := max (max ‖a‖ ‖b‖) (max ‖c‖ 1)
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have haR : ‖a‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hbR : ‖b‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hcR : ‖c‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h1R : ‖(1 : ℂ)‖ ≤ R := by simpa using hR1
  set K₀ : ℕ := ⌈16 + 12 * R ^ 2 + 4 * R⌉₊ + 1
  refine ⟨K₀, 4 * ‖(Gamma a * Gamma b)⁻¹‖, by positivity, fun k hk ↦ ⟨by omega, ?_⟩⟩
  have hk_ceil : 16 + 12 * R ^ 2 + 4 * R ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr1 := norm_gamma_ratio_le_two_mul_rpow hR0 hk_pos hk_ceil haR hcR
  have hr2 := norm_gamma_ratio_le_two_mul_rpow hR0 hk_pos hk_ceil hbR h1R
  rw [coeff_regularizedGaussHGFunSeries_eq_gamma_ratio ha hb k, norm_mul, norm_mul]
  calc ‖(Gamma a * Gamma b)⁻¹‖ * ‖Gamma ((k : ℂ) + a) / Gamma ((k : ℂ) + c)‖ *
        ‖Gamma ((k : ℂ) + b) / Gamma ((k : ℂ) + 1)‖
      ≤ ‖(Gamma a * Gamma b)⁻¹‖ * (2 * (k : ℝ) ^ (a - c).re) * (2 * (k : ℝ) ^ (b - 1).re) := by
        gcongr
    _ = 4 * ‖(Gamma a * Gamma b)⁻¹‖ * ((k : ℝ) ^ (a - c).re * (k : ℝ) ^ (b - 1).re) := by ring
    _ = 4 * ‖(Gamma a * Gamma b)⁻¹‖ * (k : ℝ) ^ ((a + b - c).re - 1) := by
        rw [← Real.rpow_add hk_pos]; congr 2; simp only [sub_re, add_re, one_re]; ring

/-- **Absolute convergence on the unit circle**: for `‖w‖ = 1` and `0 < (c - a - b).re`, the
regularized Gaussian hypergeometric series `∑ k, coeff k * w ^ k` is absolutely summable. -/
theorem summable_norm_regularizedGaussHGFunSeries_of_unit_circle {a b c w : ℂ}
    (hw : ‖w‖ = 1) (hre : 0 < (c - a - b).re) :
    Summable (fun k : ℕ ↦ ‖(regularizedGaussHGFunSeries a b c).coeff k * w ^ k‖) := by
  by_cases hab : ∃ m : ℕ, a = -(m : ℂ) ∨ b = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hab
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ ?_
    rw [coeff_regularizedGaussHGFunSeries_eq_zero_of_neg_nat hm
      (by rw [Finset.mem_range, not_lt] at hk; omega), zero_mul, norm_zero]
  push Not at hab
  obtain ⟨K₀, C, _, hbound⟩ := exists_norm_coeff_regularizedGaussHGFunSeries_le
    (fun m ↦ (hab m).1) (fun m ↦ (hab m).2)
  rw [← summable_nat_add_iff K₀]
  have hexp : (a + b - c).re - 1 < -1 := by simp only [sub_re, add_re] at hre ⊢; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((Real.summable_nat_rpow.mpr hexp).comp_injective (add_left_injective K₀)).mul_left C)
  rw [norm_mul, norm_pow, hw, one_pow, mul_one]
  exact (hbound (n + K₀) (Nat.le_add_left K₀ n)).2

private lemma summable_norm_sub_coeff_regularizedGaussHGFunSeries {a b c : ℂ}
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ))
    (hre : -1 < (c - a - b).re) :
    Summable (fun k : ℕ ↦
      ‖(regularizedGaussHGFunSeries a b c).coeff (k + 1) -
        (regularizedGaussHGFunSeries a b c).coeff k‖) := by
  let A : ℕ → ℂ := (regularizedGaussHGFunSeries a b c).coeff
  obtain ⟨K₀, C, hC, hbound⟩ := exists_norm_coeff_regularizedGaussHGFunSeries_le ha hb
  set K₁ : ℕ := max K₀ (⌈2 * ‖c‖⌉₊ + 1)
  set D : ℝ := 2 * (‖a + b - c - 1‖ + ‖a * b - c‖)
  rw [← summable_nat_add_iff K₁]
  have hexp : (a + b - c).re - 2 < -1 := by simp only [sub_re, add_re] at hre ⊢; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((Real.summable_nat_rpow.mpr hexp).comp_injective (add_left_injective K₁)).mul_left (C * D))
  set k : ℕ := n + K₁
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans (Nat.le_add_left K₁ n)
  have hk_c : ⌈2 * ‖c‖⌉₊ + 1 ≤ k := (le_max_right _ _).trans (Nat.le_add_left K₁ n)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (hbound k hkK₀).1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_2c : 2 * ‖c‖ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hk_c)
  have hck_norm : (k : ℝ) / 2 ≤ ‖c + (k : ℂ)‖ := by
    have htri := norm_sub_norm_le (k : ℂ) (-c)
    rw [sub_neg_eq_add, add_comm (k : ℂ) c, _root_.Complex.norm_natCast, norm_neg] at htri
    linarith
  have hck_ne : c + (k : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hck_norm; linarith
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hAk1 : A (k + 1) = (a + k) * (b + k) * A k / ((c + k) * ((k : ℂ) + 1)) := by
    rw [eq_div_iff (mul_ne_zero hck_ne hk1_ne)]
    linear_combination coeff_regularizedGaussHGFunSeries_ode a b c k
  have hdiff_eq : A (k + 1) - A k =
      A k * (((a + b - c - 1) * (k : ℂ) + (a * b - c)) / ((c + k) * ((k : ℂ) + 1))) := by
    rw [hAk1]; field_simp [hck_ne, hk1_ne]; ring
  have hnum : ‖(a + b - c - 1) * (k : ℂ) + (a * b - c)‖ ≤
      (‖a + b - c - 1‖ + ‖a * b - c‖) * (k : ℝ) := by
    calc ‖(a + b - c - 1) * (k : ℂ) + (a * b - c)‖
        ≤ ‖(a + b - c - 1) * (k : ℂ)‖ + ‖a * b - c‖ * 1 := by
          simpa using norm_add_le ((a + b - c - 1) * (k : ℂ)) (a * b - c)
      _ ≤ ‖a + b - c - 1‖ * (k : ℝ) + ‖a * b - c‖ * (k : ℝ) := by
          rw [norm_mul, _root_.Complex.norm_natCast]; gcongr
      _ = (‖a + b - c - 1‖ + ‖a * b - c‖) * (k : ℝ) := by ring
  have hden : (k : ℝ) ^ 2 / 2 ≤ ‖(c + (k : ℂ)) * ((k : ℂ) + 1)‖ := by
    have hk1_norm : (k : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, _root_.Complex.norm_natCast]
      push_cast; linarith
    rw [norm_mul]; nlinarith [norm_nonneg (c + (k : ℂ))]
  have hrat : ‖((a + b - c - 1) * (k : ℂ) + (a * b - c)) / ((c + k) * ((k : ℂ) + 1))‖ ≤
      D * (k : ℝ) ^ (-1 : ℝ) := by
    rw [norm_div, Real.rpow_neg_one]
    calc ‖(a + b - c - 1) * (k : ℂ) + (a * b - c)‖ / ‖(c + (k : ℂ)) * ((k : ℂ) + 1)‖
        ≤ ((‖a + b - c - 1‖ + ‖a * b - c‖) * (k : ℝ)) / ((k : ℝ) ^ 2 / 2) := by gcongr
      _ = D * (k : ℝ)⁻¹ := by dsimp only [D]; field_simp [hk_pos.ne']
  change ‖A (k + 1) - A k‖ ≤ C * D * (k : ℝ) ^ ((a + b - c).re - 2)
  rw [hdiff_eq, norm_mul]
  calc ‖A k‖ * ‖((a + b - c - 1) * (k : ℂ) + (a * b - c)) / ((c + k) * ((k : ℂ) + 1))‖
      ≤ (C * (k : ℝ) ^ ((a + b - c).re - 1)) * (D * (k : ℝ) ^ (-1 : ℝ)) :=
        mul_le_mul (hbound k hkK₀).2 hrat (norm_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg hk_pos.le _))
    _ = C * D * (k : ℝ) ^ ((a + b - c).re - 2) := by
        rw [show (a + b - c).re - 2 = ((a + b - c).re - 1) + (-1 : ℝ) by ring,
          Real.rpow_add hk_pos]; ring

private lemma exists_tendsto_sum_mul_pow_of_summable_sub {A : ℕ → ℂ}
    (hA0 : Tendsto A atTop (𝓝 0))
    (hdiff : Summable (fun k : ℕ ↦ ‖A (k + 1) - A k‖))
    {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ∃ S : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A k * w ^ k) atTop (𝓝 S) := by
  let W : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range n, w ^ j
  have hw_sub : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
  have hW_bound : ∀ n : ℕ, ‖W n‖ ≤ 2 / ‖w - 1‖ := fun n ↦ by
    dsimp only [W]; rw [geom_sum_eq hw1, norm_div]
    refine div_le_div_of_nonneg_right ?_ hw_sub.le
    calc ‖w ^ n - 1‖ ≤ ‖w ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num
  have hterm_sum : Summable (fun k : ℕ ↦ (A (k + 1) - A k) * W (k + 1)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hdiff.mul_right (2 / ‖w - 1‖))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hW_bound (k + 1)) (norm_nonneg _)
  have hAN : Tendsto (fun N : ℕ ↦ A N * W N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp hA0).mul_const (2 / ‖w - 1‖)
    rw [zero_mul] at h0
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hW_bound N) (norm_nonneg _)) h0
  refine ⟨-(∑' k : ℕ, (A (k + 1) - A k) * W (k + 1)), ?_⟩
  have hlim := hAN.sub hterm_sum.hasSum.tendsto_sum_nat
  rw [zero_sub] at hlim
  refine hlim.congr fun N ↦ ?_
  have htel : ∑ k ∈ Finset.range N, (A (k + 1) * W (k + 1) - A k * W k) = A N * W N := by
    rw [Finset.sum_range_sub (fun k ↦ A k * W k) N]; simp [W]
  rw [← htel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show W (k + 1) = W k + w ^ k from Finset.sum_range_succ _ k]; ring

/-- **Unit-circle convergence and radial boundary evaluation of
`PaperLib.Complex.regularizedGaussHGFunCut`** (DLMF §15.2(i)): for `‖w‖ = 1`, `w ≠ 1`, and
`-1 < (c - a - b).re`, the partial sums of `regularizedGaussHGFunSeries a b c` at `w` converge to
`PaperLib.Complex.regularizedGaussHGFunCut a b c w`. -/
theorem tendsto_sum_regularizedGaussHGFunCut_of_unit_circle {a b c w : ℂ}
    (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hre : -1 < (c - a - b).re) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (regularizedGaussHGFunSeries a b c).coeff k * w ^ k)
      Filter.atTop (nhds (regularizedGaussHGFunCut a b c w)) := by
  have hw_cut : w ∈ cutPlane := mem_cutPlane_of_norm_eq_one_of_ne_one hw hw1
  by_cases hab : ∃ m : ℕ, a = -(m : ℂ) ∨ b = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hab
    rw [regularizedGaussHGFunCut_eq_sum_of_neg_nat hm hw_cut]
    refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
    refine (Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_).symm
    rw [coeff_regularizedGaussHGFunSeries_eq_zero_of_neg_nat hm
      (by rw [Finset.mem_range, not_lt] at hk; omega), zero_mul]
  push Not at hab
  let A : ℕ → ℂ := (regularizedGaussHGFunSeries a b c).coeff
  obtain ⟨K₀, C, _, hbound⟩ := exists_norm_coeff_regularizedGaussHGFunSeries_le
    (fun m ↦ (hab m).1) (fun m ↦ (hab m).2)
  have hA0 : Tendsto A atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp : 0 < -((a + b - c).re - 1) := by simp only [sub_re, add_re] at hre ⊢; linarith
    have hrpow : Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ ((a + b - c).re - 1)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by simp only [Function.comp_apply, neg_neg]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [eventually_ge_atTop K₀] with k hk using (hbound k hk).2
  obtain ⟨S, hS⟩ := exists_tendsto_sum_mul_pow_of_summable_sub hA0
    (summable_norm_sub_coeff_regularizedGaussHGFunSeries
      (fun m ↦ (hab m).1) (fun m ↦ (hab m).2) hre) hw hw1
  suffices hSeq : S = regularizedGaussHGFunCut a b c w by rwa [← hSeq]
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp only [r]
    linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)]
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    rwa [sub_zero] at h1
  have hr_lt_lim :
      Tendsto (fun n : ℕ ↦ (r n : ℂ)) atTop ((𝓝[<] (1 : ℝ)).map _root_.Complex.ofReal) :=
    tendsto_map.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_lim
      (Eventually.of_forall hr_lt))
  have habel := (tendsto_tsum_powerSeries_nhdsWithin_lt hS).comp hr_lt_lim
  have hcut_lim : Tendsto (fun n : ℕ ↦ regularizedGaussHGFunCut a b c ((r n : ℂ) * w)) atTop
      (𝓝 (regularizedGaussHGFunCut a b c w)) := by
    have hrw : Tendsto (fun n : ℕ ↦ (r n : ℂ) * w) atTop (𝓝 w) := by
      simpa using (continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const w
    exact (analyticOnNhd_regularizedGaussHGFunCut a b c w hw_cut).continuousAt.tendsto.comp hrw
  refine tendsto_nhds_unique (habel.congr fun n ↦ ?_) hcut_lim
  have hrw_norm : ‖(r n : ℂ) * w‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos n), hw, mul_one]; exact hr_lt n
  simp only [Function.comp_apply]
  calc (∑' k : ℕ, A k * w ^ k * (r n : ℂ) ^ k)
      = ∑' k : ℕ, A k * ((r n : ℂ) * w) ^ k := tsum_congr fun k ↦ by rw [mul_pow]; ring
    _ = regularizedGaussHGFun a b c ((r n : ℂ) * w) :=
        (hasSum_regularizedGaussHGFun a b c hrw_norm).tsum_eq
    _ = regularizedGaussHGFunCut a b c ((r n : ℂ) * w) :=
        (regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hrw_norm).symm

/-- **Unconditional `HasSum` evaluation on the punctured unit circle**: for `‖w‖ = 1`, `w ≠ 1`,
and `0 < (c - a - b).re`, the regularized Gaussian hypergeometric series at `w` sums
unconditionally to `PaperLib.Complex.regularizedGaussHGFunCut a b c w`. -/
theorem hasSum_regularizedGaussHGFunCut_of_unit_circle {a b c w : ℂ}
    (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hre : 0 < (c - a - b).re) :
    HasSum (fun k : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff k * w ^ k)
      (regularizedGaussHGFunCut a b c w) := by
  have hsum := (summable_norm_regularizedGaussHGFunSeries_of_unit_circle hw hre).of_norm
  have htend := tendsto_sum_regularizedGaussHGFunCut_of_unit_circle hw hw1 (by linarith)
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend ▸ hsum.hasSum

private lemma coeff_ordinaryHypergeometricSeries_eq_mul {a b c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (n : ℕ) :
    (ordinaryHypergeometricSeries ℂ a b c).coeff n =
      Gamma c * (regularizedGaussHGFunSeries a b c).coeff n := by
  rw [← Gamma_inv_mul_ordinaryHypergeometricSeries_eq hc, ← mul_assoc,
    mul_inv_cancel₀ (Gamma_ne_zero hc), one_mul]

/-- **Absolute convergence of `ordinaryHypergeometricSeries` on the unit circle** when `c` is not
a nonpositive integer, `‖w‖ = 1`, and `0 < (c - a - b).re`. -/
theorem summable_norm_ordinaryHypergeometricSeries_of_unit_circle {a b c w : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hw : ‖w‖ = 1) (hre : 0 < (c - a - b).re) :
    Summable (fun k : ℕ ↦ ‖(ordinaryHypergeometricSeries ℂ a b c).coeff k * w ^ k‖) := by
  refine ((summable_norm_regularizedGaussHGFunSeries_of_unit_circle (a := a) (b := b)
    hw hre).mul_left ‖Gamma c‖).congr fun k ↦ ?_
  rw [coeff_ordinaryHypergeometricSeries_eq_mul hc k, mul_assoc, ← norm_mul]

/-- **Unit-circle partial-sum convergence for `PaperLib.Complex.ordinaryHypergeometricCut`**: for
`∀ k : ℕ, c ≠ -k`, `‖w‖ = 1`, `w ≠ 1`, and `-1 < (c - a - b).re`, the partial sums of
`ordinaryHypergeometricSeries ℂ a b c` at `w` converge to
`PaperLib.Complex.ordinaryHypergeometricCut a b c w`. -/
theorem tendsto_sum_ordinaryHypergeometricCut_of_unit_circle {a b c w : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hre : -1 < (c - a - b).re) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (ordinaryHypergeometricSeries ℂ a b c).coeff k * w ^ k)
      Filter.atTop (nhds (ordinaryHypergeometricCut a b c w)) := by
  rw [ordinaryHypergeometricCut_def]
  refine ((tendsto_sum_regularizedGaussHGFunCut_of_unit_circle hw hw1 hre).const_mul
    (Gamma c)).congr fun N ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_ordinaryHypergeometricSeries_eq_mul hc k, mul_assoc]

/-- **Unconditional `HasSum` evaluation for `PaperLib.Complex.ordinaryHypergeometricCut` on the
punctured unit circle**: for `∀ k : ℕ, c ≠ -k`, `‖w‖ = 1`, `w ≠ 1`, and `0 < (c - a - b).re`,
the ordinary hypergeometric series at `w` sums unconditionally to
`PaperLib.Complex.ordinaryHypergeometricCut a b c w`. -/
theorem hasSum_ordinaryHypergeometricCut_of_unit_circle {a b c w : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hre : 0 < (c - a - b).re) :
    HasSum (fun k : ℕ ↦ (ordinaryHypergeometricSeries ℂ a b c).coeff k * w ^ k)
      (ordinaryHypergeometricCut a b c w) := by
  rw [ordinaryHypergeometricCut_def]
  refine ((hasSum_regularizedGaussHGFunCut_of_unit_circle hw hw1 hre).mul_left
    (Gamma c)).congr_fun fun k ↦ ?_
  rw [coeff_ordinaryHypergeometricSeries_eq_mul hc k, mul_assoc]

/-! ### 4. Benchmark Evaluation and Boundary-Sharpness Witnesses -/

/-- Concrete evaluation on `PaperLib.Complex.cutPlane` outside the open unit disk:
`PaperLib.Complex.regularizedGaussHGFunCut 1 1 2 (-1) = Real.log 2`. -/
theorem regularizedGaussHGFunCut_one_one_two_neg_one :
    regularizedGaussHGFunCut 1 1 2 (-1) = _root_.Complex.ofReal (Real.log 2) := by
  have hbeta := regularizedGaussHGFunCut_eq_betaIntegral 1 (b := 1) (c := 2) (z := -1)
    (by simp) (by norm_num) neg_one_mem_cutPlane
  rw [hbeta, show (2 : ℂ) - 1 = 1 by ring, Gamma_one, mul_one, inv_one, one_mul, sub_self]
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (0 : ℂ) * (1 - (t : ℂ)) ^ (0 : ℂ) * (1 - (t : ℂ) * (-1)) ^ (-(1 : ℂ))) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (((1 + t)⁻¹ : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [cpow_zero, cpow_zero, one_mul, one_mul, mul_neg_one, sub_neg_eq_add, cpow_neg_one]
    push_cast; rfl
  rw [hint, integral_complex_ofReal]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + t)⁻¹ t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).const_add 1).log ht1
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun t ht ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.add continuousAt_id).inv₀ ht1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]; norm_num

/-- Concrete evaluation of `PaperLib.Complex.ordinaryHypergeometricCut` outside the open unit
disk: `₂F₁(1, 1; 2; -1) = Real.log 2`. -/
theorem ordinaryHypergeometricCut_one_one_two_neg_one :
    ordinaryHypergeometricCut 1 1 2 (-1) = _root_.Complex.ofReal (Real.log 2) := by
  rw [ordinaryHypergeometricCut_def, regularizedGaussHGFunCut_one_one_two_neg_one,
    show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial 1, Nat.factorial_one,
    Nat.cast_one, one_mul]

/-- **Sharpness of `-1 < (c - a - b).re` on the unit circle**: at `a = 1, b = 1, c = 1, w = -1`,
where `(c - a - b).re = -1`, the partial sums of `regularizedGaussHGFunSeries 1 1 1` at `-1` do not
converge to any complex limit. -/
theorem not_exists_tendsto_sum_regularizedGaussHGFunSeries_one_one_one_neg_one :
    ¬ ∃ S : ℂ, Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (regularizedGaussHGFunSeries 1 1 1).coeff k * (-1 : ℂ) ^ k)
      Filter.atTop (nhds S) := by
  have hcoeff : ∀ k : ℕ, (regularizedGaussHGFunSeries 1 1 1).coeff k = 1 := fun k ↦ by
    rw [coeff_regularizedGaussHGFunSeries, ascPochhammer_eval_one, add_comm (1 : ℂ) (k : ℂ),
      Gamma_nat_eq_factorial k]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  simp_rw [hcoeff, one_mul]
  rintro ⟨S, hS⟩
  have hdiff := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
  rw [sub_self] at hdiff
  have hnorm := (hdiff.congr fun N ↦ Finset.sum_range_succ_sub_sum (fun k ↦ (-1 : ℂ) ^ k)).norm
  rw [norm_zero] at hnorm
  simp only [norm_pow, norm_neg, norm_one, one_pow] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end PaperLib.Complex

end
