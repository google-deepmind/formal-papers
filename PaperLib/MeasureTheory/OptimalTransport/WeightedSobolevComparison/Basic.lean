module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Weighted Homogeneous $\dot{H}^{-1}$ Seminorms, Poincaré–Wirtinger Bound, and Riesz Representation

Weighted and unweighted homogeneous negative Sobolev seminorms `‖h‖_{\dot{H}^{-1}(T, w)}`
on measurable subsets `T` of real normed spaces, basic seminorm and scaling properties, the
Poincaré–Wirtinger `L² → \dot{H}^{-1}` estimate on bounded convex open domains, weighted
drift-Laplacian integration by parts, Hahn–Banach/Riesz weak-gradient representation, and the
weak-inverse identity.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace MeasureTheory

section PrivateHelpers

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} {T : Set α}

private lemma rpow_half_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

private lemma eq_top_of_forall_real_mul_le {a X : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (h : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r * a ≤ X) : X = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun b ↦ by
    set t := a.toReal; have ht : 0 < t := ENNReal.toReal_pos ha0 hatop
    have hr : 0 ≤ (b : ℝ) / t := div_nonneg b.coe_nonneg ht.le
    have ha : a = ENNReal.ofReal t := (ENNReal.ofReal_toReal hatop).symm
    exact (show (b : ℝ≥0∞) = ENNReal.ofReal ((b : ℝ) / t) * a by
      rw [ha, ← ENNReal.ofReal_mul hr, div_mul_cancel₀ _ ht.ne', ENNReal.ofReal_coe_nnreal]
      ).trans_le (h _ hr)

private lemma eLpNorm_two_eq_rpow_lintegral [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.toReal_ofNat] using
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf

private lemma eLpNorm_sq_eq_ofReal_integral [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f 2 μ) : eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (ae_of_all _ fun _ ↦ sq_nonneg _), eLpNorm_two_eq_rpow_lintegral hf.aestronglyMeasurable,
    rpow_half_two]
  exact lintegral_congr fun _ ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]

private lemma lintegral_withDensity_ofReal_eq {w : α → ℝ} {g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x))) :
    ∫⁻ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫⁻ x, ENNReal.ofReal (w x) * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul₀' (ENNReal.measurable_ofReal.comp_aemeasurable hw) hg

private lemma setIntegral_mul_const_smul (h φ : α → ℝ) (c : ℝ) :
    ∫ x in T, h x * (c * φ x) ∂μ = c * ∫ x in T, h x * φ x ∂μ := by
  rw [← integral_const_mul]; congr 1; ext x; ring

end PrivateHelpers

/-! ### Section 1: Weighted and unweighted homogeneous $\dot{H}^{-1}$ seminorms -/

section WeightedSobolevDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C²` test function `φ : E → ℝ` with globally bounded value, derivative, and Lipschitz `Dφ`. -/
def IsSmoothBoundedTest (φ : E → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∃ M, ∀ x, ‖φ x‖ ≤ M) ∧ (∃ M₁, ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) ∧
    ∃ L, LipschitzWith L (fderiv ℝ φ)

/-- Definitional unfolding of `IsSmoothBoundedTest`. -/
theorem isSmoothBoundedTest_iff (φ : E → ℝ) :
    IsSmoothBoundedTest φ ↔ ContDiff ℝ 2 φ ∧ (∃ M, ∀ x, ‖φ x‖ ≤ M) ∧
      (∃ M₁, ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) ∧ ∃ L, LipschitzWith L (fderiv ℝ φ) := by rfl

/-- Constant functions belong to `IsSmoothBoundedTest`. -/
theorem isSmoothBoundedTest_const (c : ℝ) : IsSmoothBoundedTest (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, ⟨‖c‖, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩, ⟨0, ?_⟩⟩
  rw [show fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 by ext x; simp]; exact LipschitzWith.const 0

/-- The zero function belongs to `IsSmoothBoundedTest`. -/
theorem isSmoothBoundedTest_zero : IsSmoothBoundedTest (0 : E → ℝ) := isSmoothBoundedTest_const 0

/-- The identity function on `ℝ` is unbounded and therefore fails `IsSmoothBoundedTest`. -/
theorem not_isSmoothBoundedTest_id : ¬ IsSmoothBoundedTest (id : ℝ → ℝ) := by
  rintro ⟨_, ⟨M, hM⟩, _, _⟩
  have h1 := hM (max M 0 + 1)
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  linarith [le_max_left M 0]

/-- `IsSmoothBoundedTest` is closed under scalar multiplication. -/
theorem IsSmoothBoundedTest.const_smul {φ : E → ℝ} (hφ : IsSmoothBoundedTest φ) (c : ℝ) :
    IsSmoothBoundedTest (fun x ↦ c * φ x) := by
  obtain ⟨hc2, ⟨M, hM⟩, ⟨M₁, hM₁⟩, ⟨L, hL⟩⟩ := hφ
  have hfd : fderiv ℝ (fun x ↦ c * φ x) = fun x ↦ c • fderiv ℝ φ x := by
    ext x v; exact congrArg (· v) (fderiv_const_mul (hc2.differentiable (by norm_num) x) c)
  refine ⟨contDiff_const.mul hc2,
    ⟨‖c‖ * M, fun x ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg c)⟩,
    ⟨‖c‖ * M₁, fun x ↦ by
      rw [hfd, norm_smul]; exact mul_le_mul_of_nonneg_left (hM₁ x) (norm_nonneg c)⟩,
    ⟨‖c‖₊ * L, fun x y ↦ ?_⟩⟩
  rw [hfd, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, ENNReal.coe_mul, mul_assoc, eNorm_eq_nnNorm]
  have hxy : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ₑ ≤ L * edist x y := by
    simpa [eDist_eq_eNorm_sub] using hL x y
  gcongr

/-- `IsSmoothBoundedTest` is closed under negation. -/
theorem IsSmoothBoundedTest.neg {φ : E → ℝ} (hφ : IsSmoothBoundedTest φ) :
    IsSmoothBoundedTest (fun x ↦ -φ x) := by simpa using hφ.const_smul (-1)

/-- `IsSmoothBoundedTest` is closed under addition. -/
theorem IsSmoothBoundedTest.add {φ ψ : E → ℝ} (hφ : IsSmoothBoundedTest φ)
    (hψ : IsSmoothBoundedTest ψ) : IsSmoothBoundedTest (fun x ↦ φ x + ψ x) := by
  obtain ⟨hφ2, ⟨Mφ, hMφ⟩, ⟨M₁φ, hM₁φ⟩, ⟨Lφ, hLφ⟩⟩ := hφ
  obtain ⟨hψ2, ⟨Mψ, hMψ⟩, ⟨M₁ψ, hM₁ψ⟩, ⟨Lψ, hLψ⟩⟩ := hψ
  have hfd : fderiv ℝ (fun x ↦ φ x + ψ x) = fun x ↦ fderiv ℝ φ x + fderiv ℝ ψ x := by
    ext x v; exact congrArg (· v)
      (fderiv_fun_add (hφ2.differentiable (by norm_num) x) (hψ2.differentiable (by norm_num) x))
  refine ⟨hφ2.add hψ2, ⟨Mφ + Mψ, fun x ↦ (norm_add_le _ _).trans (add_le_add (hMφ x) (hMψ x))⟩,
    ⟨M₁φ + M₁ψ, fun x ↦ by
      rw [hfd]; exact (norm_add_le _ _).trans (add_le_add (hM₁φ x) (hM₁ψ x))⟩,
    ⟨Lφ + Lψ, by rw [hfd]; exact hLφ.add hLψ⟩⟩

/-- `IsSmoothBoundedTest` is closed under subtraction. -/
theorem IsSmoothBoundedTest.sub {φ ψ : E → ℝ} (hφ : IsSmoothBoundedTest φ)
    (hψ : IsSmoothBoundedTest ψ) : IsSmoothBoundedTest (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Every compactly supported `C²` function belongs to `IsSmoothBoundedTest`. -/
theorem isSmoothBoundedTest_of_contDiff_hasCompactSupport {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : IsSmoothBoundedTest φ := by
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M₁, hM₁⟩ :=
    (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ :=
    (hfd1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support ((hφc.fderiv ℝ).fderiv ℝ)
  exact ⟨hφ, ⟨M, hM⟩, ⟨M₁, hM₁⟩, ⟨⟨M₂, (norm_nonneg _).trans (hM₂ 0)⟩,
    lipschitzWith_of_nnNorm_fderiv_le (hfd1.differentiable one_ne_zero) fun x ↦
      NNReal.coe_le_coe.1 (hM₂ x)⟩⟩

/-- Multiplying an integrable density on `T` by a smooth bounded test function preserves
integrability on `T`. -/
theorem IsSmoothBoundedTest.integrableOn_mul [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {T : Set E} {h ψ : E → ℝ} (hh : IntegrableOn h T μ)
    (hψ : IsSmoothBoundedTest ψ) : IntegrableOn (fun x ↦ h x * ψ x) T μ :=
  let ⟨_, hM⟩ := hψ.2.1
  (hh.bdd_mul hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hM)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Quadratic Taylor remainder bound `|φ y - φ x - Dφ(x)(y - x)| ≤ (L / 2) * ‖y - x‖²`. -/
theorem IsSmoothBoundedTest.abs_sub_sub_fderiv_le {φ : E → ℝ} {L : ℝ≥0}
    (hφ : ContDiff ℝ 2 φ) (hL : LipschitzWith L (fderiv ℝ φ)) (x y : E) :
    |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let γ (t : ℝ) : E := x + t • (y - x)
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ φ (γ t) (y - x) :=
    ((hφ.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ φ (γ s)) (fun t _ ↦
    (hφ.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (by
      simpa [γ] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const (y - x))))
    (hcont.intervalIntegrable 0 1)
  simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
  rw [show φ y - φ x - fderiv ℝ φ x (y - x) =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ φ (γ t) - fderiv ℝ φ x) (y - x) by
    rw [← hftc, show fderiv ℝ φ x (y - x) = ∫ _ in (0 : ℝ)..1, fderiv ℝ φ x (y - x) by simp,
      ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
    simp only [sub_apply], ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on (g := fun t ↦ ((L : ℝ) * ‖y - x‖ ^ 2) * t) zero_le_one
      ((hcont.sub continuous_const).norm.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_id]; ring)
  have hlip := hL.dist_le_mul (γ t) x
  rw [dist_eq_norm, dist_eq_norm, show γ t - x = t • (y - x) by simp [γ],
    norm_smul, Real.norm_of_nonneg ht.1] at hlip
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))).trans_eq (by ring)

section SeminormDefs

variable [MeasurableSpace E] (μ : Measure E) (T : Set E)

/-- Weighted Dirichlet energy `∫⁻ x in T, ofReal (w x) * ‖Dφ x‖ₑ² dμ` in `ℝ≥0∞`. -/
def weightedDirichletEnergy (w φ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in T, ENNReal.ofReal (w x) * ‖fderiv ℝ φ x‖ₑ ^ (2 : ℝ) ∂μ

/-- Definitional unfolding of `weightedDirichletEnergy`. -/
theorem weightedDirichletEnergy_def (w φ : E → ℝ) :
    weightedDirichletEnergy μ T w φ =
      ∫⁻ x in T, ENNReal.ofReal (w x) * ‖fderiv ℝ φ x‖ₑ ^ (2 : ℝ) ∂μ := by rfl

/-- Constant functions have zero weighted Dirichlet energy. -/
@[simp] theorem weightedDirichletEnergy_const (w : E → ℝ) (c : ℝ) :
    weightedDirichletEnergy μ T w (fun _ ↦ c) = 0 := by simp [weightedDirichletEnergy_def]

/-- Scaling the test function scales the weighted Dirichlet energy quadratically. -/
theorem weightedDirichletEnergy_const_smul (w : E → ℝ) {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (c : ℝ) :
    weightedDirichletEnergy μ T w (fun x ↦ c * φ x) =
      ‖c‖ₑ ^ (2 : ℝ) * weightedDirichletEnergy μ T w φ := by
  rw [weightedDirichletEnergy_def, weightedDirichletEnergy_def, ← lintegral_const_mul'
    (‖c‖ₑ ^ (2 : ℝ)) _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)]
  exact lintegral_congr fun x ↦ by
    rw [fderiv_const_mul (hφ x) c, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; ring

private lemma weightedDirichletEnergy_of_mul_nonneg (w : E → ℝ) {φ : E → ℝ}
    (hφ : Differentiable ℝ φ) {c : ℝ} (hc : 0 ≤ c) :
    weightedDirichletEnergy μ T w (fun x ↦ c * φ x) =
      ENNReal.ofReal (c ^ 2) * weightedDirichletEnergy μ T w φ := by
  rw [weightedDirichletEnergy_const_smul μ T w hφ c, ← ofReal_norm, Real.norm_of_nonneg hc,
    ENNReal.rpow_two, ENNReal.ofReal_pow hc]

/-- Weighted homogeneous $\dot{H}^{-1}(T, w)$ extended seminorm in `ℝ≥0∞`. -/
def weightedHomogeneousSobolevDualENorm (w h : E → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : E → ℝ) (_ : IsSmoothBoundedTest φ) (_ : weightedDirichletEnergy μ T w φ ≤ 1),
    ‖∫ x in T, h x * φ x ∂μ‖ₑ

/-- Definitional unfolding of `weightedHomogeneousSobolevDualENorm`. -/
theorem weightedHomogeneousSobolevDualENorm_def (w h : E → ℝ) :
    weightedHomogeneousSobolevDualENorm μ T w h =
      ⨆ (φ : E → ℝ) (_ : IsSmoothBoundedTest φ) (_ : weightedDirichletEnergy μ T w φ ≤ 1),
        ‖∫ x in T, h x * φ x ∂μ‖ₑ := by rfl

/-- Real-valued weighted homogeneous $\dot{H}^{-1}(T, w)$ seminorm. -/
def weightedHomogeneousSobolevDualNorm (w h : E → ℝ) : ℝ :=
  (weightedHomogeneousSobolevDualENorm μ T w h).toReal

/-- Definitional unfolding of `weightedHomogeneousSobolevDualNorm`. -/
theorem weightedHomogeneousSobolevDualNorm_def (w h : E → ℝ) :
    weightedHomogeneousSobolevDualNorm μ T w h =
      (weightedHomogeneousSobolevDualENorm μ T w h).toReal := by rfl

/-- Unweighted homogeneous $\dot{H}^{-1}(T)$ extended seminorm (`w = 1`). -/
def homogeneousSobolevDualENorm (h : E → ℝ) : ℝ≥0∞ :=
  weightedHomogeneousSobolevDualENorm μ T (fun _ ↦ 1) h

/-- Definitional unfolding of `homogeneousSobolevDualENorm`. -/
theorem homogeneousSobolevDualENorm_def (h : E → ℝ) :
    homogeneousSobolevDualENorm μ T h =
      weightedHomogeneousSobolevDualENorm μ T (fun _ ↦ 1) h := by rfl

/-- Real-valued unweighted homogeneous $\dot{H}^{-1}(T)$ seminorm. -/
def homogeneousSobolevDualNorm (h : E → ℝ) : ℝ := (homogeneousSobolevDualENorm μ T h).toReal

/-- Definitional unfolding of `homogeneousSobolevDualNorm`. -/
theorem homogeneousSobolevDualNorm_def (h : E → ℝ) :
    homogeneousSobolevDualNorm μ T h = (homogeneousSobolevDualENorm μ T h).toReal := by rfl

end SeminormDefs

section BasicProperties

variable [MeasurableSpace E] {μ : Measure E} {T : Set E} {w w₁ w₂ h h₁ h₂ : E → ℝ}

/-- Universal upper-bound characterization of `weightedHomogeneousSobolevDualENorm`. -/
theorem weightedHomogeneousSobolevDualENorm_le {C : ℝ≥0∞}
    (hC : ∀ φ, IsSmoothBoundedTest φ → weightedDirichletEnergy μ T w φ ≤ 1 →
      ‖∫ x in T, h x * φ x ∂μ‖ₑ ≤ C) : weightedHomogeneousSobolevDualENorm μ T w h ≤ C :=
  iSup₂_le fun φ hφ ↦ iSup_le fun hE ↦ hC φ hφ hE

/-- Upper bound via a homogeneous pairing estimate over all test functions. -/
theorem weightedHomogeneousSobolevDualENorm_le_of_pairing {C : ℝ≥0∞}
    (hC : ∀ φ, IsSmoothBoundedTest φ →
      ‖∫ x in T, h x * φ x ∂μ‖ₑ ≤ C * weightedDirichletEnergy μ T w φ ^ (1 / 2 : ℝ)) :
    weightedHomogeneousSobolevDualENorm μ T w h ≤ C :=
  weightedHomogeneousSobolevDualENorm_le fun φ hφ hE ↦ (hC φ hφ).trans <|
    (mul_le_mul_right (by simpa using ENNReal.rpow_le_rpow hE (by norm_num : (0 : ℝ) ≤ 1 / 2))
      C).trans_eq (mul_one C)

/-- Lower bound on `weightedHomogeneousSobolevDualENorm` from a single admissible test function. -/
theorem le_weightedHomogeneousSobolevDualENorm {φ : E → ℝ} (hφ : IsSmoothBoundedTest φ)
    (hE : weightedDirichletEnergy μ T w φ ≤ 1) :
    ‖∫ x in T, h x * φ x ∂μ‖ₑ ≤ weightedHomogeneousSobolevDualENorm μ T w h :=
  le_iSup_of_le φ <| le_iSup_of_le hφ <| le_iSup_of_le hE le_rfl

/-- Zero density has zero weighted $\dot{H}^{-1}$ seminorm. -/
@[simp] theorem weightedHomogeneousSobolevDualENorm_zero :
    weightedHomogeneousSobolevDualENorm μ T w 0 = 0 :=
  le_antisymm (weightedHomogeneousSobolevDualENorm_le fun _ _ _ ↦ by simp) bot_le

/-- Pairing inequality `‖∫_T h φ dμ‖ₑ ≤ ‖h‖_{\dot{H}^{-1}(T, w)} * E_w(φ)^{1/2}`. -/
theorem enorm_setIntegral_mul_le_weightedHomogeneousSobolevDualENorm {φ : E → ℝ}
    (hφ : IsSmoothBoundedTest φ) (hfin : weightedHomogeneousSobolevDualENorm μ T w h ≠ ∞)
    (hEfin : weightedDirichletEnergy μ T w φ ≠ ∞) :
    ‖∫ x in T, h x * φ x ∂μ‖ₑ ≤
      weightedHomogeneousSobolevDualENorm μ T w h *
        weightedDirichletEnergy μ T w φ ^ (1 / 2 : ℝ) := by
  set Eφ := weightedDirichletEnergy μ T w φ
  by_cases hE0 : Eφ = 0
  · suffices ∫ x in T, h x * φ x ∂μ = 0 by simp [this]
    by_contra hne; apply hfin
    refine eq_top_of_forall_real_mul_le (eNorm_ne_zero.2 hne) eNorm_ne_top fun r hr ↦ ?_
    have hle := le_weightedHomogeneousSobolevDualENorm (h := h) (hφ.const_smul r) (by
      rw [weightedDirichletEnergy_of_mul_nonneg μ T w (hφ.1.differentiable (by norm_num)) hr]
      simp [Eφ, hE0])
    rwa [setIntegral_mul_const_smul, eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg hr] at hle
  · set s : ℝ := Real.sqrt Eφ.toReal
    have hEpos : 0 < Eφ.toReal := ENNReal.toReal_pos hE0 hEfin
    have hspos : 0 < s := Real.sqrt_pos.2 hEpos
    have hle := le_weightedHomogeneousSobolevDualENorm (h := h) (hφ.const_smul s⁻¹) (by
      rw [weightedDirichletEnergy_of_mul_nonneg μ T w (hφ.1.differentiable (by norm_num))
        (inv_nonneg.2 hspos.le), inv_pow, Real.sq_sqrt hEpos.le,
        ENNReal.ofReal_inv_of_pos hEpos, ENNReal.ofReal_toReal hEfin,
        ENNReal.inv_mul_cancel hE0 hEfin])
    have hs_eq : ENNReal.ofReal s = Eφ ^ (1 / 2 : ℝ) := by
      rw [show s = Eφ.toReal ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← ENNReal.ofReal_rpow_of_nonneg hEpos.le (by norm_num), ENNReal.ofReal_toReal hEfin]
    rw [setIntegral_mul_const_smul, eNorm_mul, ← ofReal_norm,
      Real.norm_of_nonneg (inv_nonneg.2 hspos.le), ENNReal.ofReal_inv_of_pos hspos, hs_eq] at hle
    exact (show ‖∫ x in T, h x * φ x ∂μ‖ₑ =
        (Eφ ^ (1 / 2 : ℝ))⁻¹ * ‖∫ x in T, h x * φ x ∂μ‖ₑ * Eφ ^ (1 / 2 : ℝ) by
      rw [mul_right_comm, ENNReal.inv_mul_cancel
        (by rw [← hs_eq]; exact (ENNReal.ofReal_pos.2 hspos).ne')
        (by rw [← hs_eq]; exact ENNReal.ofReal_ne_top), one_mul]).trans_le (by gcongr)

/-- Positive homogeneity in the density argument. -/
theorem weightedHomogeneousSobolevDualENorm_smul (c : ℝ) :
    weightedHomogeneousSobolevDualENorm μ T w (fun x ↦ c * h x) =
      ‖c‖ₑ * weightedHomogeneousSobolevDualENorm μ T w h := by
  by_cases hc : c = 0
  · subst hc; rw [show (fun x ↦ (0 : ℝ) * h x) = 0 by ext; simp]; simp
  · simp_rw [weightedHomogeneousSobolevDualENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    rw [show ∫ x in T, (c * h x) * φ x ∂μ = c * ∫ x in T, h x * φ x ∂μ by
      rw [← integral_const_mul]; congr 1; ext x; ring, eNorm_mul]

/-- Symmetry under negation of the density argument. -/
@[simp] theorem weightedHomogeneousSobolevDualENorm_neg :
    weightedHomogeneousSobolevDualENorm μ T w (fun x ↦ -h x) =
      weightedHomogeneousSobolevDualENorm μ T w h := by
  simpa using weightedHomogeneousSobolevDualENorm_smul (μ := μ) (T := T) (w := w) (h := h) (-1)

/-- Symmetry of difference `‖f - g‖ = ‖g - f‖` in weighted $\dot{H}^{-1}$. -/
theorem weightedHomogeneousSobolevDualENorm_sub_comm (f g : E → ℝ) :
    weightedHomogeneousSobolevDualENorm μ T w (fun x ↦ f x - g x) =
      weightedHomogeneousSobolevDualENorm μ T w (fun x ↦ g x - f x) := by
  rw [show (fun x ↦ f x - g x) = fun x ↦ -(g x - f x) by ext x; ring,
    weightedHomogeneousSobolevDualENorm_neg]

/-- Triangle inequality for integrable densities on `T`. -/
theorem weightedHomogeneousSobolevDualENorm_add_le [OpensMeasurableSpace E]
    (h₁i : IntegrableOn h₁ T μ) (h₂i : IntegrableOn h₂ T μ) :
    weightedHomogeneousSobolevDualENorm μ T w (fun x ↦ h₁ x + h₂ x) ≤
      weightedHomogeneousSobolevDualENorm μ T w h₁ +
        weightedHomogeneousSobolevDualENorm μ T w h₂ :=
  weightedHomogeneousSobolevDualENorm_le fun φ hφ hE ↦ by
    rw [show ∫ x in T, (h₁ x + h₂ x) * φ x ∂μ =
        (∫ x in T, h₁ x * φ x ∂μ) + ∫ x in T, h₂ x * φ x ∂μ by
      simp_rw [add_mul]
      exact integral_add (IsSmoothBoundedTest.integrableOn_mul h₁i hφ)
        (IsSmoothBoundedTest.integrableOn_mul h₂i hφ)]
    exact (eNorm_add_le _ _).trans (add_le_add (le_weightedHomogeneousSobolevDualENorm hφ hE)
      (le_weightedHomogeneousSobolevDualENorm hφ hE))

/-- Antitonicity in the weight: larger weight yields a smaller dual $\dot{H}^{-1}$ seminorm. -/
theorem weightedHomogeneousSobolevDualENorm_anti_weight (hw : ∀ᵐ x ∂μ.restrict T, w₁ x ≤ w₂ x) :
    weightedHomogeneousSobolevDualENorm μ T w₂ h ≤ weightedHomogeneousSobolevDualENorm μ T w₁ h :=
  weightedHomogeneousSobolevDualENorm_le fun _ hφ hE ↦
    le_weightedHomogeneousSobolevDualENorm hφ
      ((lintegral_mono_ae (hw.mono fun _ hx ↦ by gcongr)).trans hE)

/-- Positive scaling of the weight scales the dual $\dot{H}^{-1}$ seminorm by `c^{-1/2}`. -/
theorem weightedHomogeneousSobolevDualENorm_smul_weight {c : ℝ} (hc : 0 < c) :
    weightedHomogeneousSobolevDualENorm μ T (fun x ↦ c * w x) h =
      ENNReal.ofReal (Real.sqrt c)⁻¹ * weightedHomogeneousSobolevDualENorm μ T w h := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hEscale (φ : E → ℝ) : weightedDirichletEnergy μ T (fun x ↦ c * w x) φ =
      ENNReal.ofReal c * weightedDirichletEnergy μ T w φ := by
    rw [weightedDirichletEnergy_def, weightedDirichletEnergy_def,
      ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_mul hc.le, mul_assoc]
  refine le_antisymm (weightedHomogeneousSobolevDualENorm_le fun φ hφ hE ↦ ?_) ?_
  · have hle := le_weightedHomogeneousSobolevDualENorm (h := h) (hφ.const_smul (Real.sqrt c)) (by
      rw [weightedDirichletEnergy_of_mul_nonneg μ T w (hφ.1.differentiable (by norm_num)) hsc.le,
        Real.sq_sqrt hc.le, ← hEscale φ]; exact hE)
    rw [setIntegral_mul_const_smul, eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg hsc.le] at hle
    exact (show ‖∫ x in T, h x * φ x ∂μ‖ₑ = ENNReal.ofReal (Real.sqrt c)⁻¹ *
        (ENNReal.ofReal (Real.sqrt c) * ‖∫ x in T, h x * φ x ∂μ‖ₑ) by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hsc.le), inv_mul_cancel₀ hsc.ne',
        ENNReal.ofReal_one, one_mul]).trans_le (by gcongr)
  · simp_rw [weightedHomogeneousSobolevDualENorm_def (w := w), ENNReal.mul_iSup]
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hE ↦ ?_
    have hle := le_weightedHomogeneousSobolevDualENorm (h := h) (hφ.const_smul (Real.sqrt c)⁻¹) (by
      rw [hEscale, weightedDirichletEnergy_of_mul_nonneg μ T w (hφ.1.differentiable (by norm_num))
        (inv_nonneg.2 hsc.le), inv_pow, Real.sq_sqrt hc.le, ← mul_assoc,
        ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
      exact hE)
    rwa [setIntegral_mul_const_smul, eNorm_mul, ← ofReal_norm,
      Real.norm_of_nonneg (inv_nonneg.2 hsc.le)] at hle

/-- Zero-mean necessity: if `∫_T h dμ ≠ 0`, then the weighted $\dot{H}^{-1}$ seminorm is `⊤`. -/
theorem weightedHomogeneousSobolevDualENorm_eq_top_of_integral_ne_zero
    (hmean : ∫ x in T, h x ∂μ ≠ 0) : weightedHomogeneousSobolevDualENorm μ T w h = ∞ :=
  eq_top_of_forall_real_mul_le (eNorm_ne_zero.2 hmean) eNorm_ne_top fun r hr ↦ by
    have hle := le_weightedHomogeneousSobolevDualENorm (μ := μ) (T := T) (w := w) (h := h)
      (isSmoothBoundedTest_const r) (by simp)
    rwa [show ∫ x in T, h x * r ∂μ = r * ∫ x in T, h x ∂μ by
      rw [← integral_const_mul]; congr 1; ext x; ring, eNorm_mul, ← ofReal_norm,
      Real.norm_of_nonneg hr] at hle

end BasicProperties

section PoincareWirtinger

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- **Poincaré–Wirtinger $L^2 \to \dot{H}^{-1}$ bound on a bounded convex open domain.** -/
theorem homogeneousSobolevDualENorm_le_poincare_mul_eLpNorm {T : Set E} (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hTb : Bornology.IsBounded T) (hT0 : ρ T ≠ 0) {h : E → ℝ}
    (hh : MemLp h 2 (ρ.restrict T)) (hmean : ∫ x in T, h x ∂ρ = 0) :
    homogeneousSobolevDualENorm ρ T h ≤
      ENNReal.ofReal (ρ.real (ball (0 : E) 1) * diam T ^ (finrank ℝ E + 1) / ρ.real T) *
        eLpNorm h 2 (ρ.restrict T) := by
  have : IsFiniteMeasure (ρ.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hTb.measure_lt_top⟩
  have hhi : IntegrableOn h T ρ := memLp_one_iff_integrable.1 (hh.mono_exponent one_le_two)
  refine weightedHomogeneousSobolevDualENorm_le_of_pairing fun φ hφ ↦ ?_
  set m : ℝ := ⨍ y in T, φ y ∂ρ
  have _ := hTo
  have hpw := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := ρ) hTc hTb
    ((hφ.1.of_le (by norm_num)).contDiffOn) Subset.rfl hT0 one_le_two ENNReal.ofNat_ne_top
  have hgrad : eLpNorm (fderiv ℝ φ) 2 (ρ.restrict T) =
      weightedDirichletEnergy ρ T (fun _ ↦ 1) φ ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq_rpow_lintegral (hφ.1.continuous_fderiv (by norm_num)).aestronglyMeasurable,
      weightedDirichletEnergy_def]; simp
  rw [show ∫ x in T, h x * φ x ∂ρ = ∫ x in T, h x * (φ x - m) ∂ρ by
    rw [show ∫ x in T, h x * (φ x - m) ∂ρ = (∫ x in T, h x * φ x ∂ρ) - ∫ x in T, h x * m ∂ρ by
      simp_rw [mul_sub]
      exact integral_sub (IsSmoothBoundedTest.integrableOn_mul hhi hφ) (hhi.mul_const m),
      integral_mul_const, hmean, zero_mul, sub_zero]]
  have hcm : AEStronglyMeasurable (fun x ↦ φ x - m) (ρ.restrict T) :=
    (hφ.1.continuous.fun_sub continuous_const).aestronglyMeasurable
  calc ‖∫ x in T, h x * (φ x - m) ∂ρ‖ₑ
      ≤ ∫⁻ x in T, ‖h x‖ₑ * ‖φ x - m‖ₑ ∂ρ := by
        simpa only [eNorm_mul] using
          eNorm_integral_le_lintegral_eNorm (μ := ρ.restrict T) (fun x ↦ h x * (φ x - m))
    _ ≤ eLpNorm h 2 (ρ.restrict T) * eLpNorm (fun x ↦ φ x - m) 2 (ρ.restrict T) := by
        rw [eLpNorm_two_eq_rpow_lintegral hh.aestronglyMeasurable,
          eLpNorm_two_eq_rpow_lintegral hcm]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
          hh.aestronglyMeasurable.eNorm hcm.eNorm
    _ ≤ eLpNorm h 2 (ρ.restrict T) *
          (ENNReal.ofReal (ρ.real (ball (0 : E) 1) * diam T ^ (finrank ℝ E + 1) / ρ.real T) *
            eLpNorm (fderiv ℝ φ) 2 (ρ.restrict T)) := by gcongr
    _ = _ := by rw [hgrad]; ring

end PoincareWirtinger

end WeightedSobolevDefs

/-! ### Section 2: Weighted drift-Laplacian IBP, Riesz representation, and weak-inverse identity -/

section WeightedEllipticAndRiesz

section DriftLaplacianDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Weighted drift-Laplacian `L_w φ (x) = -(Δ φ x + ⟪∇ (log ∘ w) x, ∇ φ x⟫_ℝ)`. -/
def weightedDriftLaplacian (w φ : E → ℝ) (x : E) : ℝ :=
  -(Δ φ x + ⟪∇ (fun y ↦ Real.log (w y)) x, ∇ φ x⟫_ℝ)

/-- Definitional unfolding of `weightedDriftLaplacian`. -/
theorem weightedDriftLaplacian_def (w φ : E → ℝ) (x : E) :
    weightedDriftLaplacian w φ x = -(Δ φ x + ⟪∇ (fun y ↦ Real.log (w y)) x, ∇ φ x⟫_ℝ) := by rfl

end DriftLaplacianDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Weighted drift-Laplacian integration by parts.** -/
theorem integral_inner_gradient_mul_eq_weightedDriftLaplacian {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {w φ ψ : E → ℝ} (hw : ContDiff ℝ 1 w) (hw_pos : ∀ x, 0 < w x) (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ⟪∇ φ x, ∇ ψ x⟫_ℝ * w x ∂ρ = ∫ x, weightedDriftLaplacian w φ x * ψ x * w x ∂ρ := by
  have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := ρ)
    (fun _ _ ↦ hφ.contDiffAt) (hw.mul hψ) hψc.mul_left
  have hdw := hw.differentiable one_ne_zero; have hdψ := hψ.differentiable one_ne_zero
  have hprod_grad (x : E) : ∇ (fun y ↦ w y * ψ y) x = w x • ∇ ψ x + ψ x • ∇ w x :=
    ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, ((hdw x).hasFDerivAt.fun_mul (hdψ x).hasFDerivAt).fderiv]
      simp [inner_add_left, inner_smul_left, inner_gradient_left]
  have hlog_grad (x : E) : ∇ (fun y ↦ Real.log (w y)) x = (w x)⁻¹ • ∇ w x :=
    ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, show fderiv ℝ (fun y ↦ Real.log (w y)) x =
        fderiv ℝ (Real.log ∘ w) x from rfl,
        ((Real.hasDerivAt_log (hw_pos x).ne').comp_hasFDerivAt x (hdw x).hasFDerivAt).fderiv]
      simp [inner_smul_left, inner_gradient_left]
  have hint1 : Integrable (fun x ↦ ⟪∇ φ x, ∇ ψ x⟫_ℝ * w x) ρ :=
    (((hφ.continuous_gradient (by norm_num)).inner (hψ.continuous_gradient one_ne_zero)).mul
      hw.continuous).integrable_of_hasCompactSupport
        (hψc.gradient.mono fun _ hx h0 ↦ hx (by rw [Pi.mul_apply, h0, inner_zero_right, zero_mul]))
  have hint2 : Integrable (fun x ↦ ⟪∇ φ x, ∇ w x⟫_ℝ * ψ x) ρ :=
    (((hφ.continuous_gradient (by norm_num)).inner (hw.continuous_gradient one_ne_zero)).mul
      hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hint3 : Integrable (fun x ↦ (w x * ψ x) * Δ φ x) ρ :=
    ((hw.continuous.mul hψ.continuous).mul hφ.continuous_laplacian).integrable_of_hasCompactSupport
      hψc.mul_left.mul_right
  have hsplit : ∫ x, ⟪∇ φ x, ∇ (fun y ↦ w y * ψ y) x⟫_ℝ ∂ρ =
      (∫ x, ⟪∇ φ x, ∇ ψ x⟫_ℝ * w x ∂ρ) + ∫ x, ⟪∇ φ x, ∇ w x⟫_ℝ * ψ x ∂ρ := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [hprod_grad x, inner_add_right, inner_smul_right, inner_smul_right]; ring)
  have hrhs : ∫ x, weightedDriftLaplacian w φ x * ψ x * w x ∂ρ =
      -(∫ x, (w x * ψ x) * Δ φ x ∂ρ) - ∫ x, ⟪∇ φ x, ∇ w x⟫_ℝ * ψ x ∂ρ := by
    rw [← integral_neg, ← integral_sub hint3.fun_neg hint2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      have hwx : w x ≠ 0 := (hw_pos x).ne'
      simp only [weightedDriftLaplacian_def, hlog_grad x, inner_smul_left,
        real_inner_comm (∇ w x) (∇ φ x), conj_trivial]; field_simp; ring)
  linarith [hgreen, hsplit, hrhs]

section WeightedRiesz

variable {μ : Measure E} {T : Set E} {w h φ : E → ℝ}

private lemma eLpNorm_gradient_eq_weightedDirichletEnergy (hwm : AEMeasurable w (μ.restrict T))
    (hφ : IsSmoothBoundedTest φ) :
    eLpNorm (∇ φ) 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) =
      weightedDirichletEnergy μ T w φ ^ (1 / 2 : ℝ) := by
  have hcont := hφ.1.continuous_gradient (by norm_num)
  rw [eLpNorm_two_eq_rpow_lintegral hcont.aestronglyMeasurable, weightedDirichletEnergy_def]
  congr 1
  rw [lintegral_withDensity_ofReal_eq hwm (hcont.measurable.eNorm.pow_const _).aemeasurable]
  exact lintegral_congr fun _ ↦ by simp only [← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]

private lemma memLp_gradient_of_isSmoothBoundedTest (hφ : IsSmoothBoundedTest φ)
    (hfin_w : IsFiniteMeasure ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x))) :
    MemLp (∇ φ) 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) :=
  let ⟨M₁, hM₁⟩ := hφ.2.2.1
  MemLp.of_bound (hφ.1.continuous_gradient (by norm_num)).aestronglyMeasurable M₁
    (ae_of_all _ fun x ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ _).trans_le (hM₁ x))

private lemma weightedDirichletEnergy_ne_top_of_finite (hwm : AEMeasurable w (μ.restrict T))
    (hφ : IsSmoothBoundedTest φ)
    (hfin_w : IsFiniteMeasure ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x))) :
    weightedDirichletEnergy μ T w φ ≠ ∞ := fun htop ↦ by
  have hlt := (memLp_gradient_of_isSmoothBoundedTest hφ hfin_w).eLpNorm_lt_top
  rw [eLpNorm_gradient_eq_weightedDirichletEnergy hwm hφ, htop,
    ENNReal.top_rpow_of_pos (by norm_num)] at hlt
  exact lt_irrefl ∞ hlt

private lemma weightedSobolevENorm_le_eLpNorm_of_weak_flux (hwm : AEMeasurable w (μ.restrict T))
    {G : E → E} (hG_mem : MemLp G 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)))
    (hG_eq : ∀ φ, IsSmoothBoundedTest φ →
      ∫ x, ⟪G x, ∇ φ x⟫_ℝ ∂((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) =
        ∫ x in T, h x * φ x ∂μ) :
    weightedHomogeneousSobolevDualENorm μ T w h ≤
      eLpNorm G 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  set μw : Measure E := (μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)
  refine weightedHomogeneousSobolevDualENorm_le_of_pairing fun φ hφ ↦ ?_
  rw [← hG_eq φ hφ, ← eLpNorm_gradient_eq_weightedDirichletEnergy hwm hφ]
  have hcont := hφ.1.continuous_gradient (by norm_num)
  refine ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono (g := fun x ↦ ‖G x‖ₑ * ‖∇ φ x‖ₑ) fun _ ↦ by
      dsimp only
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _))).trans ?_
  rw [eLpNorm_two_eq_rpow_lintegral hG_mem.aestronglyMeasurable,
    eLpNorm_two_eq_rpow_lintegral hcont.aestronglyMeasurable]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μw Real.HolderConjugate.two_two
    hG_mem.aestronglyMeasurable.eNorm hcont.aestronglyMeasurable.eNorm

/-- **Hahn–Banach/Riesz weak-gradient representation.** If `μ_w` is finite with measurable weight
`w`, `h` is integrable on `T`, and `‖h‖_{\dot{H}^{-1}(T, w)} < ∞`, then there exists measurable
`G ∈ L²(μ_w; E)` with `eLpNorm G 2 μ_w = ‖h‖_{\dot{H}^{-1}(T, w)}` and
`∫ ⟪G, ∇ φ⟫ dμ_w = ∫_T h φ dμ` for all smooth bounded test functions `φ`. -/
theorem exists_memLp_inner_gradient_eq_integral_of_weightedSobolevENorm_ne_top
    (hwm : AEMeasurable w (μ.restrict T)) (hh : IntegrableOn h T μ)
    (hfin_w : IsFiniteMeasure ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)))
    (hfin : weightedHomogeneousSobolevDualENorm μ T w h ≠ ∞) :
    ∃ G : E → E, Measurable G ∧
      MemLp G 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) ∧
      eLpNorm G 2 ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) =
        weightedHomogeneousSobolevDualENorm μ T w h ∧
      ∀ φ, IsSmoothBoundedTest φ →
        ∫ x, ⟪G x, ∇ φ x⟫_ℝ ∂((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) =
          ∫ x in T, h x * φ x ∂μ := by
  classical
  set μw : Measure E := (μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)
  have hmem (φ : E → ℝ) (hφ : IsSmoothBoundedTest φ) : MemLp (∇ φ) 2 μw :=
    memLp_gradient_of_isSmoothBoundedTest hφ hfin_w
  let gradLp (φ : E → ℝ) (hφ : IsSmoothBoundedTest φ) : Lp E 2 μw := (hmem φ hφ).toLp (∇ φ)
  have hgradLp_add {φ ψ : E → ℝ} (hφ : IsSmoothBoundedTest φ) (hψ : IsSmoothBoundedTest ψ) :
      gradLp (fun x ↦ φ x + ψ x) (hφ.add hψ) = gradLp φ hφ + gradLp ψ hψ := Lp.ext <| by
    filter_upwards [(hmem _ (hφ.add hψ)).coeFn_toLp, Lp.coeFn_add (gradLp φ hφ) (gradLp ψ hψ),
      (hmem φ hφ).coeFn_toLp, (hmem ψ hψ).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact TauCeti.gradient_add (hφ.1.differentiable (by norm_num) x)
      (hψ.1.differentiable (by norm_num) x)
  have hgradLp_smul (c : ℝ) {φ : E → ℝ} (hφ : IsSmoothBoundedTest φ) :
      gradLp (fun x ↦ c * φ x) (hφ.const_smul c) = c • gradLp φ hφ := Lp.ext <| by
    filter_upwards [(hmem _ (hφ.const_smul c)).coeFn_toLp, Lp.coeFn_smul c (gradLp φ hφ),
      (hmem φ hφ).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    simpa [Pi.smul_def, smul_eq_mul] using TauCeti.gradient_const_smul (f := φ) (x := x) c
  let V : Subspace ℝ (Lp E 2 μw) :=
    { carrier := {u | ∃ (φ : E → ℝ) (hφ : IsSmoothBoundedTest φ), gradLp φ hφ = u}
      add_mem' := by rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩; exact ⟨_, hφ.add hψ, hgradLp_add hφ hψ⟩
      zero_mem' := ⟨0, isSmoothBoundedTest_zero, Lp.ext <| by
        filter_upwards [(hmem 0 isSmoothBoundedTest_zero).coeFn_toLp, Lp.coeFn_zero E 2 μw]
          with x hx h0
        rw [hx, h0]; exact (TauCeti.gradient_eq_zero_iff (f := (0 : E → ℝ)) (x := x)).2 (by simp)⟩
      smul_mem' := by rintro c _ ⟨φ, hφ, rfl⟩; exact ⟨_, hφ.const_smul c, hgradLp_smul c hφ⟩ }
  set C : ℝ := (weightedHomogeneousSobolevDualENorm μ T w h).toReal
  have hpair_real (φ : E → ℝ) (hφ : IsSmoothBoundedTest φ) :
      ‖∫ x in T, h x * φ x ∂μ‖ ≤ C * ‖gradLp φ hφ‖ := by
    have hEtop := weightedDirichletEnergy_ne_top_of_finite hwm hφ hfin_w
    rw [show ‖gradLp φ hφ‖ = (weightedDirichletEnergy μ T w φ ^ (1 / 2 : ℝ)).toReal by
      rw [Lp.norm_def, eLpNorm_congr_ae (hmem φ hφ).coeFn_toLp,
        eLpNorm_gradient_eq_weightedDirichletEnergy hwm hφ], ← ENNReal.toReal_mul]
    simpa [C] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top hfin (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEtop))
      (enorm_setIntegral_mul_le_weightedHomogeneousSobolevDualENorm hφ hfin hEtop)
  have hwell {φ ψ : E → ℝ} (hφ : IsSmoothBoundedTest φ) (hψ : IsSmoothBoundedTest ψ)
      (heq : gradLp φ hφ = gradLp ψ hψ) : ∫ x in T, h x * φ x ∂μ = ∫ x in T, h x * ψ x ∂μ := by
    have hsub0 : gradLp (fun x ↦ φ x - ψ x) (hφ.sub hψ) = 0 := Lp.ext <| by
      filter_upwards [(hmem _ (hφ.sub hψ)).coeFn_toLp, Lp.coeFn_zero E 2 μw,
        (hmem φ hφ).coeFn_toLp, (hmem ψ hψ).coeFn_toLp, Lp.ext_iff.1 heq] with x h1 h0 h2 h3 h4
      rw [h1, h0, show ∇ (fun y ↦ φ y - ψ y) x = ∇ (φ - ψ) x from rfl,
        TauCeti.gradient_sub (hφ.1.differentiable (by norm_num) x)
          (hψ.1.differentiable (by norm_num) x), ← h2, ← h3, h4, sub_self, Pi.zero_apply]
    have hz : ∫ x in T, h x * (φ x - ψ x) ∂μ = 0 :=
      norm_le_zero_iff.1 (by simpa [hsub0] using hpair_real _ (hφ.sub hψ))
    rw [show ∫ x in T, h x * (φ x - ψ x) ∂μ =
        (∫ x in T, h x * φ x ∂μ) - ∫ x in T, h x * ψ x ∂μ by
      simp_rw [mul_sub]
      exact integral_sub (IsSmoothBoundedTest.integrableOn_mul hh hφ)
        (IsSmoothBoundedTest.integrableOn_mul hh hψ)] at hz; linarith
  let Λ₀ : StrongDual ℝ V := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in T, h x * (Classical.choose u.property) x ∂μ
      map_add' := fun u v ↦ by
        have hu := Classical.choose_spec u.property; have hv := Classical.choose_spec v.property
        have huv := Classical.choose_spec (u + v).property
        rw [hwell (Classical.choose huv) ((Classical.choose hu).add (Classical.choose hv)) (by
          rw [Classical.choose_spec huv, hgradLp_add (Classical.choose hu) (Classical.choose hv),
            Classical.choose_spec hu, Classical.choose_spec hv]; rfl)]
        simp_rw [mul_add]
        exact integral_add (IsSmoothBoundedTest.integrableOn_mul hh (Classical.choose hu))
          (IsSmoothBoundedTest.integrableOn_mul hh (Classical.choose hv))
      map_smul' := fun c u ↦ by
        have hu := Classical.choose_spec u.property; have hcu :=
          Classical.choose_spec (c • u).property
        rw [hwell (Classical.choose hcu) ((Classical.choose hu).const_smul c) (by
          rw [Classical.choose_spec hcu, hgradLp_smul c (Classical.choose hu),
            Classical.choose_spec hu]; rfl)]
        simp only [RingHom.id_apply, smul_eq_mul, setIntegral_mul_const_smul] }
    C fun u ↦ by
      have hu := Classical.choose_spec u.property
      simpa [Classical.choose_spec hu] using hpair_real _ (Classical.choose hu)
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq V Λ₀
  let GLp : Lp E 2 μw := (InnerProductSpace.toDual ℝ (Lp E 2 μw)).symm Λ
  let G : E → E := (Lp.memLp GLp).aestronglyMeasurable.mk GLp
  have hG_ae : (GLp : E → E) =ᵐ[μw] G := (Lp.memLp GLp).aestronglyMeasurable.ae_eq_mk
  have hG_mem : MemLp G 2 μw := (Lp.memLp GLp).ae_eq hG_ae
  have hG_inner (φ : E → ℝ) (hφ : IsSmoothBoundedTest φ) :
      ∫ x, ⟪G x, ∇ φ x⟫_ℝ ∂μw = ∫ x in T, h x * φ x ∂μ := by
    have hmemV : gradLp φ hφ ∈ V := ⟨φ, hφ, rfl⟩
    rw [show ∫ x, ⟪G x, ∇ φ x⟫_ℝ ∂μw = ⟪GLp, gradLp φ hφ⟫_ℝ by
        rw [L2.inner_def]
        exact integral_congr_ae (hG_ae.mp ((hmem φ hφ).coeFn_toLp.mono fun _ hφx hGx ↦ by
          dsimp only; rw [hGx, hφx])),
      ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      hΛ_ext ⟨gradLp φ hφ, hmemV⟩]
    exact hwell (Classical.choose (Classical.choose_spec hmemV)) hφ
      (Classical.choose_spec (Classical.choose_spec hmemV))
  refine ⟨G, (Lp.memLp GLp).aestronglyMeasurable.measurable_mk, hG_mem, le_antisymm ?_
    (weightedSobolevENorm_le_eLpNorm_of_weak_flux hwm hG_mem hG_inner), hG_inner⟩
  rw [eLpNorm_congr_ae hG_ae.symm, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal
    ((LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (Lp E 2 μw)).symm Λ).trans_le
      (hΛ_norm.trans_le (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)))).trans_eq
    (ENNReal.ofReal_toReal hfin)

/-- **Weak-inverse characterization of weighted $\dot{H}^{-1}$.** -/
theorem weightedHomogeneousSobolevDualNorm_sq_eq_integral_of_weak_solution
    (hwm : AEMeasurable w (μ.restrict T)) (hφ : IsSmoothBoundedTest φ)
    (hfin_w : IsFiniteMeasure ((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)))
    (hsol : ∀ ψ, IsSmoothBoundedTest ψ →
      ∫ x, ⟪∇ φ x, ∇ ψ x⟫_ℝ ∂((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) =
        ∫ x in T, h x * ψ x ∂μ) :
    weightedHomogeneousSobolevDualNorm μ T w h ^ 2 =
        ∫ x, ‖∇ φ x‖ ^ 2 ∂((μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)) ∧
      weightedHomogeneousSobolevDualNorm μ T w h ^ 2 = ∫ x in T, h x * φ x ∂μ := by
  set μw : Measure E := (μ.restrict T).withDensity fun x ↦ ENNReal.ofReal (w x)
  have hmemφ := memLp_gradient_of_isSmoothBoundedTest hφ hfin_w
  have hφ_int : ∫ x, ‖∇ φ x‖ ^ 2 ∂μw = ∫ x in T, h x * φ x ∂μ := by
    rw [← hsol φ hφ]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
  have hle_up := weightedSobolevENorm_le_eLpNorm_of_weak_flux hwm hmemφ hsol
  have heLp_sq := eLpNorm_sq_eq_ofReal_integral hmemφ
  have hEnorm_eq : weightedHomogeneousSobolevDualENorm μ T w h = eLpNorm (∇ φ) 2 μw := by
    refine le_antisymm hle_up ?_
    have hpair := enorm_setIntegral_mul_le_weightedHomogeneousSobolevDualENorm hφ
      (ne_top_of_le_ne_top hmemφ.eLpNorm_lt_top.ne hle_up)
      (weightedDirichletEnergy_ne_top_of_finite hwm hφ hfin_w)
    rw [← eLpNorm_gradient_eq_weightedDirichletEnergy hwm hφ, ← hφ_int, ← ofReal_norm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← heLp_sq, ENNReal.rpow_two,
      sq] at hpair
    by_cases h0 : eLpNorm (∇ φ) 2 μw = 0
    · rw [h0]; exact bot_le
    · exact (ENNReal.mul_le_mul_iff_left h0 hmemφ.eLpNorm_lt_top.ne).1 hpair
  have hreal_sq : weightedHomogeneousSobolevDualNorm μ T w h ^ 2 = ∫ x, ‖∇ φ x‖ ^ 2 ∂μw := by
    have h2 := congrArg ENNReal.toReal heLp_sq
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.rpow_two] at h2
    rw [weightedHomogeneousSobolevDualNorm_def, hEnorm_eq, h2]
  exact ⟨hreal_sq, hreal_sq.trans hφ_int⟩

end WeightedRiesz

end WeightedEllipticAndRiesz

end MeasureTheory

end

end
