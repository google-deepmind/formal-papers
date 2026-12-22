module

public import PaperLib.Analysis.PDE.SecondOrderHyperbolic.GalerkinEnergy
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Bochner.TemporalPoincare
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Lions–Magenes Weak and Strong Well-Posedness for Second-Order Hyperbolic Equations

Existence, uniqueness, $L^\infty$-in-time energy regularity, zero-boundary weak–weak adjoint
reciprocity, and strong $W(0, T)$ well-posedness for the abstract second-order hyperbolic
evolution equation
$$\rho \, u''(t) + A \, u(t) = f(t)$$
on $(0, T)$ over a real Gelfand triple $\iota : V \to H$ with $V$ a separable uniformly convex
Banach space and $H$ a real Hilbert space, under pure standard Lean axioms.

## Main declarations

* `SecondOrderHyperbolic.existsUnique_isWeakSolution`: forward weak well-posedness for forcing
  $f(t) = \iota^*(g(t)) + (h_0 + \int_0^t h'(s)\,\mathrm{d}s)$ in $L^2(0, T; H) + H^1(0, T; V^*)$
  with $u \in L^\infty((0, T]; V)$, $v \in L^\infty((0, T]; H)$, and explicit energy stability.
* `SecondOrderHyperbolic.energy_bound_of_isWeakSolution`: automatic $L^\infty$ regularity and
  energy stability bound for any forward weak solution.
* `SecondOrderHyperbolic.existsUnique_isWeakSolution_of_L2`: forward weak well-posedness for pure
  $L^2(0, T; H)$ forcing ($h_0 = 0, h' = 0$).
* `SecondOrderHyperbolic.existsUnique_isBackwardWeakSolution`,
  `SecondOrderHyperbolic.existsUnique_isBackwardWeakSolution_of_L2`: backward adjoint weak
  well-posedness deduced via time reversal.
* `SecondOrderHyperbolic.weak_weak_adjoint_reciprocity_zero`: zero-boundary weak–weak
  integration-by-parts reciprocity pairing forward and backward weak solutions via Galerkin limits.
* `SecondOrderHyperbolic.existsUnique_isStrongSolution`,
  `SecondOrderHyperbolic.energy_bound_of_isStrongSolution`: strong
  $W(0, T) = H^1((0, T]; V) \cap H^2((0, T]; H)$ well-posedness and automatic regularity under
  first-order compatibility.
* `SecondOrderHyperbolic.existsUnique_isStrongSolution_oneDim`: 1D positive witness under
  standard Lean axioms.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Ch. 3, §8.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §7.2.
* Benedikt Klein, Mario Ohlberger, Thomas Schuster, *Adaptive Reduced-Basis Trust-Region Methods
  for Defect Identification in Elastic Materials*, arXiv:2605.19896 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SecondOrderHyperbolic

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti
  PaperLib.Analysis.Bochner PaperLib.MeasureTheory
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

universe u v

/-! ### Part 1: Private Bochner, Lp, and weak-compactness helpers -/

section Helpers

private lemma intervalIntegrable_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume 0 t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)

private lemma intervalIntegral_congr_ae_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {f g : ℝ → E}
    (hae : f =ᵐ[volume.restrict (Ioc 0 T)] g) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae)

private lemma continuousOn_primitive_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : IntegrableOn w (Ioo 0 T) := by
    change Integrable w (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hw.integrable one_le_two
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hint (left_mem_Icc.mpr hT)

private lemma memLp_two_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Ioc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact (hf.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self).mono_exponent le_top

private lemma memLp_const_add_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (c : E) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ c + ∫ s in (0 : ℝ)..t, w s) 2 (volume.restrict (Ioc 0 T)) :=
  memLp_two_of_continuousOn_Icc (continuousOn_const.add (continuousOn_primitive_of_memLp_Ioc hT hw))

private lemma norm_intervalIntegral_Lp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Lp E 2 (volume.restrict (Ioc 0 T))) :
    ‖∫ s in (0 : ℝ)..t, z s‖ ≤ Real.sqrt T * ‖z‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h := norm_integral_le_sqrt_mul_sqrt_integral_sq ht.1 ht.2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)))
  rwa [intervalIntegral.integral_of_le hT, Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)] at h

private lemma norm_Lp_le_sqrt_mul_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) {x : Lp E 2 (volume.restrict (Ioc 0 T))}
    {f : ℝ → E} (hae : (x : ℝ → E) =ᵐ[volume.restrict (Ioc 0 T)] f)
    (hbd : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ M) :
    ‖x‖ ≤ Real.sqrt T * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← intervalIntegral.integral_of_le hT, mul_pow,
    Real.sq_sqrt hT]
  have hf := (Lp.memLp x).ae_eq hae
  have hint : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  calc ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2
      = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := intervalIntegral_congr_ae_Ioc (right_mem_Icc.mpr hT)
          (hae.mono fun _ ht ↦ by dsimp only; rw [ht])
    _ ≤ T * M ^ 2 := integral_norm_sq_le_mul_sq hT hint hbd

private lemma norm_le_sqrt_div_of_mul_sq_le {a b x R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (h : a * x ^ 2 ≤ R * b ^ 2) : |x| ≤ Real.sqrt (a⁻¹ * R) * |b| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by positivity), ← mul_le_mul_iff_right₀ ha]
  calc a * x ^ 2 ≤ R * b ^ 2 := h
    _ = a * (a⁻¹ * R * b ^ 2) := by field_simp [ha.ne']

private lemma exists_weak_subseq_Lp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] {μ : Measure ℝ} {u : ℕ → Lp E 2 μ} {R : ℝ}
    (hbound : ∀ n, ‖u n‖ ≤ R) :
    ∃ (x : Lp E 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp E 2 μ) x)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨-, ⟨x, hx, rfl⟩, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
      (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) (p := 2) (μ := μ)
        (by norm_num) (by norm_num)) 0 R))
      (x := fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u n))
      (fun n ↦ mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hbound n))
  exact ⟨x, φ, hφ, by simpa [Metric.mem_closedBall] using hx, hlim⟩

private lemma exists_weak_subseq_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] {x : ℕ → E} {R : ℝ} (hbound : ∀ n, ‖x n‖ ≤ R) :
    ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖y‖ ≤ R ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E y)) := by
  obtain ⟨-, ⟨y, hy, rfl⟩, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R))
      (x := fun n ↦ toWeakSpace ℝ E (x n))
      (fun n ↦ mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hbound n))
  exact ⟨y, φ, hφ, by simpa [Metric.mem_closedBall] using hy, hlim⟩

private def dualSetIntegralLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (S : Set ℝ) (hS : MeasurableSet S)
    (ℓ : StrongDual ℝ E) : StrongDual ℝ (Lp E 2 μ) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ t in S, ℓ (z t) ∂μ
      map_add' := fun z₁ z₂ ↦ by
        rw [← integral_add ((ℓ.integrable_comp ((Lp.memLp z₁).integrable one_le_two)).restrict)
          ((ℓ.integrable_comp ((Lp.memLp z₂).integrable one_le_two)).restrict)]
        exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_add z₁ z₂).mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.add_apply, map_add]))
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_smul c z).mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.smul_apply, map_smul, smul_eq_mul])) }
    (‖ℓ‖ * (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) fun z ↦ by
      have hi := (ℓ.integrable_comp ((Lp.memLp z).integrable one_le_two)).restrict (s := S)
      calc ‖∫ t in S, ℓ (z t) ∂μ‖
          ≤ ∫ t in S, ‖ℓ (z t)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in S, ‖ℓ‖ * ‖z t‖ ∂μ := setIntegral_mono_on hi.norm
            (((Lp.memLp z).integrable one_le_two).norm.const_mul ‖ℓ‖).integrableOn hS
            fun t _ ↦ ℓ.le_opNorm (z t)
        _ = ‖ℓ‖ * ∫ t in S, ‖z t‖ ∂μ := integral_const_mul _ _
        _ ≤ ‖ℓ‖ * ∫ t, ‖z t‖ ∂μ := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral ((Lp.memLp z).integrable one_le_two).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)) (norm_nonneg _)
        _ ≤ (‖ℓ‖ * (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) * ‖z‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Lp.integral_norm_le_mul_norm z)
              (norm_nonneg _)

private lemma tendsto_setIntegral_dual_of_weak_Lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℕ → Lp E 2 μ} {x : Lp E 2 μ}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)))
    {S : Set ℝ} (hS : MeasurableSet S) (ℓ : StrongDual ℝ E) :
    Tendsto (fun n ↦ ∫ t in S, ℓ (u n t) ∂μ) atTop (𝓝 (∫ t in S, ℓ (x t) ∂μ)) :=
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (dualSetIntegralLp S hS ℓ)

private lemma tendsto_dual_intervalIntegral_of_weak_Lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {u : ℕ → Lp E 2 (volume.restrict (Ioc 0 T))}
    {x : Lp E 2 (volume.restrict (Ioc 0 T))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (ℓ : StrongDual ℝ E) :
    Tendsto (fun n ↦ ℓ (∫ s in (0 : ℝ)..t, u n s)) atTop
      (𝓝 (ℓ (∫ s in (0 : ℝ)..t, x s))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have heq (z : Lp E 2 (volume.restrict (Ioc 0 T))) :
      ℓ (∫ s in (0 : ℝ)..t, z s) = ∫ s in Ioc 0 t, ℓ (z s) ∂(volume.restrict (Ioc 0 T)) := by
    have h1 := ℓ.intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht (Lp.memLp z))
    rw [← h1, intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left ht.2]
  simpa only [heq] using tendsto_setIntegral_dual_of_weak_Lp hlim measurableSet_Ioc ℓ

private lemma approx_L2_props {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    {fn : ℕ → BoundedContinuousFunction ℝ E}
    (hfn_mem : ∀ n, MemLp (fn n) 2 (volume.restrict (Ioc 0 T)))
    (hfn_sub : ∀ n, ‖(hfn_mem n).toLp (fn n) - hf.toLp f‖ ≤ 1 / (n + 1 : ℝ)) :
    Tendsto (fun n ↦ (hfn_mem n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖fn n t‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) ∧
    (∀ n, ∫ t in (0 : ℝ)..T, ‖fn n t‖ ^ 2 ≤ (‖hf.toLp f‖ + 1) ^ 2) := by
  have hLp : Tendsto (fun n ↦ (hfn_mem n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hfn_sub tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨hLp, by simpa only [MemLp.norm_toLp_sq, intervalIntegral.integral_of_le hT] using
    (hLp.norm.pow 2), fun n ↦ ?_⟩
  have hle : ‖(hfn_mem n).toLp (fn n) - hf.toLp f‖ ≤ 1 := (hfn_sub n).trans
    ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h1 : ‖(hfn_mem n).toLp (fn n)‖ ≤ ‖hf.toLp f‖ + 1 := by
    linarith [norm_add_le ((hfn_mem n).toLp (fn n) - hf.toLp f) (hf.toLp f),
      show ‖(hfn_mem n).toLp (fn n) - hf.toLp f + hf.toLp f‖ =
        ‖(hfn_mem n).toLp (fn n)‖ by rw [sub_add_cancel]]
  rw [intervalIntegral.integral_of_le hT, ← MemLp.norm_toLp_sq (hfn_mem n)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma finiteDimensional_map_sub {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] : FiniteDimensional ℝ (W.map f) :=
  FiniteDimensional.of_surjective
    (LinearMap.codRestrict (W.map f) (f.comp W.subtype) fun x ↦
      Submodule.mem_map_of_mem x.property)
    fun ⟨_, hy⟩ ↦ by rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

private lemma integral_dual_apply_le_norm_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ}
    (F : Lp (StrongDual ℝ E) 2 μ) (X : Lp E 2 μ) :
    Integrable (fun t ↦ F t (X t)) μ ∧ ‖∫ t, F t (X t) ∂μ‖ ≤ ‖F‖ * ‖X‖ := by
  have hF := Lp.memLp F; have hX := Lp.memLp X
  have hnorm_int : Integrable (fun t ↦ ‖F t‖ * ‖X t‖) μ := hF.norm.integrable_mul hX.norm
  have hint : Integrable (fun t ↦ F t (X t)) μ := hnorm_int.mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ E)).continuous₂.comp_aestronglyMeasurable
      (hF.aestronglyMeasurable.prodMk hX.aestronglyMeasurable))
    (Eventually.of_forall fun t ↦ (F t).le_opNorm (X t))
  refine ⟨hint, ?_⟩
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hF.norm) (by simpa using hX.norm)
  have hF_sq : (∫ t, ‖F t‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖F‖ := by
    simp_rw [Real.rpow_two]
    rw [Lp.integral_norm_sq_eq_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg F)]
  have hX_sq : (∫ t, ‖X t‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖X‖ := by
    simp_rw [Real.rpow_two]
    rw [Lp.integral_norm_sq_eq_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg X)]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hint.norm hnorm_int fun t ↦ (F t).le_opNorm (X t)).trans
      (by simpa only [norm_norm, hF_sq, hX_sq] using hcs)

private def dualPairingLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    (F : Lp (StrongDual ℝ E) 2 μ) : StrongDual ℝ (Lp E 2 μ) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ∫ t, F t (X t) ∂μ
      map_add' := fun X₁ X₂ ↦ by
        rw [← integral_add (integral_dual_apply_le_norm_mul_norm F X₁).1
          (integral_dual_apply_le_norm_mul_norm F X₂).1]
        exact integral_congr_ae ((Lp.coeFn_add X₁ X₂).mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.add_apply, map_add])
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae ((Lp.coeFn_smul c X).mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.smul_apply, map_smul, smul_eq_mul]) }
    ‖F‖ fun X ↦ (integral_dual_apply_le_norm_mul_norm F X).2

private lemma tendsto_integral_dual_apply_strong_weak {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ}
    {Fn : ℕ → Lp (StrongDual ℝ E) 2 μ} {F : Lp (StrongDual ℝ E) 2 μ}
    {Xn : ℕ → Lp E 2 μ} {X : Lp E 2 μ} {R : ℝ}
    (hF : Tendsto Fn atTop (𝓝 F))
    (hX : Tendsto (fun n ↦ toWeakSpace ℝ _ (Xn n)) atTop (𝓝 (toWeakSpace ℝ _ X)))
    (hX_bd : ∀ n, ‖Xn n‖ ≤ R) :
    Tendsto (fun n ↦ ∫ t, Fn n t (Xn n t) ∂μ) atTop (𝓝 (∫ t, F t (X t) ∂μ)) := by
  have hweak : Tendsto (fun n ↦ ∫ t, F t (Xn n t) ∂μ) atTop (𝓝 (∫ t, F t (X t) ∂μ)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hX) (dualPairingLp F)
  have hdiff : Tendsto (fun n ↦ (∫ t, Fn n t (Xn n t) ∂μ) - (∫ t, F t (Xn n t) ∂μ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hF).mul_const (max R 0))
    have hsub_eq : (∫ t, Fn n t (Xn n t) ∂μ) - (∫ t, F t (Xn n t) ∂μ) =
        ∫ t, (Fn n - F) t (Xn n t) ∂μ := by
      rw [← integral_sub (integral_dual_apply_le_norm_mul_norm (Fn n) (Xn n)).1
        (integral_dual_apply_le_norm_mul_norm F (Xn n)).1]
      exact integral_congr_ae ((Lp.coeFn_sub (Fn n) F).mono fun _ ht ↦ by
        dsimp only; rw [ht, Pi.sub_apply, sub_apply])
    rw [hsub_eq]
    exact (integral_dual_apply_le_norm_mul_norm (Fn n - F) (Xn n)).2.trans
      (mul_le_mul_of_nonneg_left ((hX_bd n).trans (le_max_left R 0)) (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hweak

private lemma tendsto_toLp_timeReverse {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    {fn : ℕ → ℝ → E} {f : ℝ → E}
    (hfn : ∀ n, MemLp (fn n) 2 (volume.restrict (Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hlim : Tendsto (fun n ↦ (hfn n).toLp (fn n)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun n ↦ (memLp_timeReverse_Ioc_iff.mpr (hfn n)).toLp (timeReverse T (fn n))) atTop
      (𝓝 ((memLp_timeReverse_Ioc_iff.mpr hf).toLp (timeReverse T f))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine hlim.congr fun n ↦ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).symm
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT]
  simpa only [Pi.sub_apply, timeReverse_apply] using
    integral_norm_sq_timeReverse T (fun t ↦ fn n t - f t)

private lemma tendsto_forcing_Lp {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) {g : ℝ → H}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) (h₀ : StrongDual ℝ V)
    {h' : ℝ → StrongDual ℝ V} (hh' : MemLp h' 2 (volume.restrict (Ioc 0 T)))
    {gn : ℕ → BoundedContinuousFunction ℝ H}
    (hgn_mem : ∀ n, MemLp (gn n) 2 (volume.restrict (Ioc 0 T)))
    (hgn_Lp : Tendsto (fun n ↦ (hgn_mem n).toLp (gn n)) atTop (𝓝 (hg.toLp g)))
    {h'n : ℕ → BoundedContinuousFunction ℝ (StrongDual ℝ V)}
    (hh'n_mem : ∀ n, MemLp (h'n n) 2 (volume.restrict (Ioc 0 T)))
    (hh'n_sub : ∀ n, ‖(hh'n_mem n).toLp (h'n n) - hh'.toLp h'‖ ≤ 1 / (n + 1 : ℝ)) :
    ∃ (hfn : ∀ n, MemLp (fun t ↦ ι.gelfandDual (gn n t) +
        (h₀ + ∫ s in (0 : ℝ)..t, h'n n s)) 2 (volume.restrict (Ioc 0 T)))
      (hf : MemLp (fun t ↦ ι.gelfandDual (g t) +
        (h₀ + ∫ s in (0 : ℝ)..t, h' s)) 2 (volume.restrict (Ioc 0 T))),
      Tendsto (fun n ↦ (hfn n).toLp (fun t ↦ ι.gelfandDual (gn n t) +
        (h₀ + ∫ s in (0 : ℝ)..t, h'n n s))) atTop
        (𝓝 (hf.toLp (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s)))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hgn_d : ∀ n, MemLp (fun t ↦ ι.gelfandDual (gn n t)) 2 μ := fun n ↦
    ι.gelfandDual.comp_memLp' (hgn_mem n)
  have hg_d : MemLp (fun t ↦ ι.gelfandDual (g t)) 2 μ := ι.gelfandDual.comp_memLp' hg
  have hhn_m : ∀ n, MemLp (fun t ↦ h₀ + ∫ s in (0 : ℝ)..t, h'n n s) 2 μ := fun n ↦
    memLp_const_add_primitive hT h₀ (hh'n_mem n)
  have hh_m : MemLp (fun t ↦ h₀ + ∫ s in (0 : ℝ)..t, h' s) 2 μ :=
    memLp_const_add_primitive hT h₀ hh'
  refine ⟨fun n ↦ (hgn_d n).add (hhn_m n), hg_d.add hh_m, ?_⟩
  have hcomp_eq {z : ℝ → H} (hz : MemLp z 2 μ) : (ι.gelfandDual.compLpL 2 μ) (hz.toLp z) =
      (ι.gelfandDual.comp_memLp' hz).toLp (fun t ↦ ι.gelfandDual (z t)) := by
    refine Lp.ext ?_
    filter_upwards [ι.gelfandDual.coeFn_compLp' (hz.toLp z), hz.coeFn_toLp,
      (ι.gelfandDual.comp_memLp' hz).coeFn_toLp] with t h1 h2 h3
    change (ι.gelfandDual.compLp (hz.toLp z)) t = _
    rw [h1, h2]; exact h3.symm
  have h1 : Tendsto (fun n ↦ (hgn_d n).toLp (fun t ↦ ι.gelfandDual (gn n t))) atTop
      (𝓝 (hg_d.toLp (fun t ↦ ι.gelfandDual (g t)))) := by
    simpa only [Function.comp_def, hcomp_eq] using
      ((ι.gelfandDual.compLpL 2 μ).continuous.tendsto (hg.toLp g)).comp hgn_Lp
  have h2 : Tendsto (fun n ↦ (hhn_m n).toLp (fun t ↦ h₀ + ∫ s in (0 : ℝ)..t, h'n n s)) atTop
      (𝓝 (hh_m.toLp (fun t ↦ h₀ + ∫ s in (0 : ℝ)..t, h' s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using ((tendsto_const_nhds (x := Real.sqrt T * Real.sqrt T)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat))
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        ‖(h₀ + ∫ s in (0 : ℝ)..t, h'n n s) - (h₀ + ∫ s in (0 : ℝ)..t, h' s)‖ ≤
          Real.sqrt T * (1 / (n + 1 : ℝ)) := fun t ht ↦ by
      have hsub : (h₀ + ∫ s in (0 : ℝ)..t, h'n n s) - (h₀ + ∫ s in (0 : ℝ)..t, h' s) =
          ∫ s in (0 : ℝ)..t, ((hh'n_mem n).toLp (h'n n) - hh'.toLp h') s := by
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          ((h'n n).continuous.intervalIntegrable 0 t) (intervalIntegrable_of_memLp_Ioc ht hh')]
        refine intervalIntegral_congr_ae_Ioc ht ?_
        filter_upwards [(hh'n_mem n).coeFn_toLp, hh'.coeFn_toLp,
          Lp.coeFn_sub ((hh'n_mem n).toLp (h'n n)) (hh'.toLp h')] with s h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2]
      rw [hsub]
      exact (norm_intervalIntegral_Lp_le ht _).trans
        (mul_le_mul_of_nonneg_left (hh'n_sub n) (Real.sqrt_nonneg _))
    have hae : (((hhn_m n).toLp _ - hh_m.toLp _ : Lp (StrongDual ℝ V) 2 μ) :
          ℝ → StrongDual ℝ V) =ᵐ[μ]
        fun t ↦ (h₀ + ∫ s in (0 : ℝ)..t, h'n n s) - (h₀ + ∫ s in (0 : ℝ)..t, h' s) := by
      filter_upwards [Lp.coeFn_sub ((hhn_m n).toLp _) (hh_m.toLp _), (hhn_m n).coeFn_toLp,
        hh_m.coeFn_toLp] with t h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    exact (norm_Lp_le_sqrt_mul_of_ae_eq hT (by positivity) hae hpt).trans_eq (by ring)
  have heq : ∀ n, ((hgn_d n).add (hhn_m n)).toLp
        (fun t ↦ ι.gelfandDual (gn n t) + (h₀ + ∫ s in (0 : ℝ)..t, h'n n s)) =
      (hgn_d n).toLp _ + (hhn_m n).toLp _ := fun n ↦ MemLp.toLp_add (hgn_d n) (hhn_m n)
  have heq0 : (hg_d.add hh_m).toLp
        (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s)) =
      hg_d.toLp _ + hh_m.toLp _ := MemLp.toLp_add hg_d hh_m
  simpa only [heq, heq0] using h1.add h2

end Helpers

/-! ### Part 2: Weak well-posedness for $L^2(0, T; H) + H^1(0, T; V^*)$ forcing -/

section WeakWellPosedness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [UniformConvexSpace V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [UniformConvexSpace V] [CompleteSpace V] [SeparableSpace V] [CompleteSpace H] in
private lemma exists_galerkin_vel_init
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {d : ℕ → V} (hd_dense : DenseRange d)
    (W : ℕ → Submodule ℝ V) (hW_fin : ∀ n, FiniteDimensional ℝ (W n))
    (hW_mem : ∀ m n, m ≤ n → d m ∈ W n) (u₁ : H) :
    ∃ v₀ : ℕ → V, (∀ n, v₀ n ∈ W n) ∧ (∀ n, ‖ι (v₀ n)‖ ≤ ‖u₁‖) ∧
      Tendsto (fun n ↦ ι (v₀ n)) atTop (𝓝 u₁) := by
  have hproj : ∀ n, ∃ w₁ ∈ W n, ι w₁ = ((W n).map (ι : V →ₗ[ℝ] H)).starProjection u₁ := fun n ↦ by
    have := hW_fin n
    let K : Submodule ℝ H := (W n).map (ι : V →ₗ[ℝ] H)
    have : FiniteDimensional ℝ K := finiteDimensional_map_sub _ _
    have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    rcases Submodule.mem_map.mp (K.starProjection_apply_mem u₁) with ⟨w₁, hw₁, heq⟩
    exact ⟨w₁, hw₁, heq⟩
  choose v₀ hv₀_mem hv₀_eq using hproj
  refine ⟨v₀, hv₀_mem, fun n ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have := hW_fin n
    let K : Submodule ℝ H := (W n).map (ι : V →ₗ[ℝ] H)
    have : FiniteDimensional ℝ K := finiteDimensional_map_sub _ _
    have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    exact hv₀_eq n ▸ K.norm_starProjection_apply_le u₁
  · obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (hι_dense.comp hd_dense ι.continuous) u₁ ε hε
    refine ⟨m, fun n hmn ↦ ?_⟩
    have := hW_fin n
    let K : Submodule ℝ H := (W n).map (ι : V →ₗ[ℝ] H)
    have : FiniteDimensional ℝ K := finiteDimensional_map_sub _ _
    have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    rw [dist_eq_norm, Function.comp_apply] at hm
    rw [dist_comm, dist_eq_norm, hv₀_eq n, K.starProjection_minimal u₁]
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      ⟨ι (d m), Submodule.mem_map_of_mem (hW_mem m n hmn)⟩).trans_lt hm

omit [TopologicalSpace.SeparableSpace V] in
private lemma galerkin_extract_u
    {ι : V →L[ℝ] H} (hι_inj : Function.Injective ι) {T Ru Rv : ℝ} (hT : 0 < T)
    (u₀ : V) {wn : ℕ → ℝ → V}
    {unLp : ℕ → Lp V 2 (volume.restrict (Ioc 0 T))}
    {vnLp : ℕ → Lp H 2 (volume.restrict (Ioc 0 T))}
    {uLp : Lp V 2 (volume.restrict (Ioc 0 T))} {vLp : Lp H 2 (volume.restrict (Ioc 0 T))}
    {φ : ℕ → ℕ}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (unLp (φ k))) atTop (𝓝 (toWeakSpace ℝ _ uLp)))
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (vnLp (φ k))) atTop (𝓝 (toWeakSpace ℝ _ vLp)))
    (hun_coe : ∀ n, (unLp n : ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] wn n)
    (hvn_bd : ∀ n, ‖vnLp n‖ ≤ Real.sqrt T * Rv)
    (hwn_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ‖wn n s‖ ≤ Ru)
    (hι_prim_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
      ι u₀ + ∫ s in (0 : ℝ)..t, vnLp (φ k) s = ι (wn (φ k) t)) :
    ∃ u : ℝ → V, (∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ Ru) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, vLp s) ∧
      (u =ᵐ[volume.restrict (Ioc 0 T)] uLp) := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hιuLp_ae : ∀ᵐ t ∂μ, ι (uLp t) = ι u₀ + ∫ s in (0 : ℝ)..t, vLp s := by
    have hprim_int : Integrable (fun t ↦ ι u₀ + ∫ s in (0 : ℝ)..t, vLp s) μ :=
      (continuousOn_const.add
        (continuousOn_primitive_of_memLp_Ioc hT.le (Lp.memLp vLp))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hιu_int := ι.integrable_comp ((Lp.memLp uLp).integrable one_le_two)
    suffices hdiff : (fun t ↦ ι (uLp t) - (ι u₀ + ∫ s in (0 : ℝ)..t, vLp s)) =ᵐ[μ] 0 from
      hdiff.mono fun _ ht ↦ sub_eq_zero.mp ht
    refine (hιu_int.sub hprim_int).ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦
      ext_inner_left ℝ fun h ↦ ?_
    rw [inner_zero_right, ← integral_inner (hιu_int.sub hprim_int).restrict]
    have hLHS : Tendsto (fun k ↦ ∫ t in S, ⟪h, ι (unLp (φ k) t)⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪h, ι (uLp t)⟫_ℝ ∂μ)) := by
      have h1 := tendsto_setIntegral_dual_of_weak_Lp hu_weak hS (ι.gelfandDual h)
      simpa only [ContinuousLinearMap.gelfandDual_apply] using h1
    have hRHS : Tendsto (fun k ↦ ∫ t in S, ⟪h, ι u₀ + ∫ s in (0 : ℝ)..t, vnLp (φ k) s⟫_ℝ ∂μ)
        atTop (𝓝 (∫ t in S, ⟪h, ι u₀ + ∫ s in (0 : ℝ)..t, vLp s⟫_ℝ ∂μ)) :=
      tendsto_integral_of_dominated_convergence
        (fun _ ↦ ‖h‖ * (‖ι u₀‖ + Real.sqrt T * (Real.sqrt T * Rv)))
        (fun k ↦ (((innerSL ℝ h).continuous.comp_continuousOn (continuousOn_const.add
          (continuousOn_primitive_of_memLp_Ioc hT.le (Lp.memLp (vnLp (φ k)))))).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.restrict)
        (integrable_const _)
        (fun k ↦ (ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)).mono fun t ht ↦ by
          have hint_le : ‖∫ s in (0 : ℝ)..t, vnLp (φ k) s‖ ≤ Real.sqrt T * (Real.sqrt T * Rv) :=
            (norm_intervalIntegral_Lp_le (Ioc_subset_Icc_self ht) (vnLp (φ k))).trans
              (mul_le_mul_of_nonneg_left (hvn_bd (φ k)) (Real.sqrt_nonneg _))
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add_right hint_le ‖ι u₀‖)) (norm_nonneg _)))
        ((ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)).mono fun t ht ↦ by
          have h1 := (tendsto_dual_intervalIntegral_of_weak_Lp hv_weak (Ioc_subset_Icc_self ht)
            (innerSL ℝ h)).const_add ⟪h, ι u₀⟫_ℝ
          simpa only [innerSL_apply_apply, inner_add_right] using h1)
    have hsame : ∀ k, ∫ t in S, ⟪h, ι (unLp (φ k) t)⟫_ℝ ∂μ =
        ∫ t in S, ⟪h, ι u₀ + ∫ s in (0 : ℝ)..t, vnLp (φ k) s⟫_ℝ ∂μ := fun k ↦
      integral_congr_ae <| by
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc),
          ae_restrict_of_ae (hun_coe (φ k))] with t ht hut
        rw [hut, hι_prim_eq t (Ioc_subset_Icc_self ht) k]
    have heq_int := tendsto_nhds_unique hLHS (by simpa only [hsame] using hRHS)
    have heq_sub : ∫ t in S, ⟪h, ((fun a ↦ ι (uLp a)) -
          fun t ↦ ι u₀ + ∫ s in (0 : ℝ)..t, vLp s) t⟫_ℝ ∂μ =
        (∫ t in S, ⟪h, ι (uLp t)⟫_ℝ ∂μ) -
          (∫ t in S, ⟪h, ι u₀ + ∫ s in (0 : ℝ)..t, vLp s⟫_ℝ ∂μ) := by
      simp_rw [Pi.sub_apply, inner_sub_right]
      exact integral_sub ((innerSL ℝ h).integrable_comp hιu_int.restrict)
        ((innerSL ℝ h).integrable_comp hprim_int.restrict)
    rw [heq_sub, heq_int, sub_self]
  have hu_exists_pt : ∀ s ∈ Icc (0 : ℝ) T,
      ∃ x : V, ‖x‖ ≤ Ru ∧ ι x = ι u₀ + ∫ r in (0 : ℝ)..s, vLp r := fun s hs ↦ by
    obtain ⟨x, ψ, hψ, hx_bd, hxlim⟩ := exists_weak_subseq_closedBall (fun k ↦ hwn_pt_bd (φ k) s hs)
    refine ⟨x, hx_bd, ext_inner_left ℝ fun h ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ ⟪h, ι u₀⟫_ℝ + ((innerSL ℝ h) (∫ r in (0 : ℝ)..s, vnLp (φ (ψ k)) r)))
        atTop (𝓝 (⟪h, ι u₀⟫_ℝ + ((innerSL ℝ h) (∫ r in (0 : ℝ)..s, vLp r)))) :=
      ((tendsto_dual_intervalIntegral_of_weak_Lp hv_weak hs (innerSL ℝ h)).comp
        hψ.tendsto_atTop).const_add ⟪h, ι u₀⟫_ℝ
    have h2 : Tendsto (fun k ↦ ⟪h, ι (wn (φ (ψ k)) s)⟫_ℝ) atTop
        (𝓝 ⟪h, ι u₀ + ∫ r in (0 : ℝ)..s, vLp r⟫_ℝ) := by
      simpa only [innerSL_apply_apply, ← inner_add_right, hι_prim_eq s hs] using h1
    exact tendsto_nhds_unique
      (by simpa only [ContinuousLinearMap.gelfandDual_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxlim) (ι.gelfandDual h)) h2
  classical
  let u : ℝ → V := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (hu_exists_pt t ht).choose else uLp t
  refine ⟨u,
    fun t ht ↦ by dsimp only [u]; rw [dite_eq_left ht]; exact (hu_exists_pt t ht).choose_spec.1,
    fun t ht ↦ by dsimp only [u]; rw [dite_eq_left ht]; exact (hu_exists_pt t ht).choose_spec.2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hιuLp_ae] with t ht hιt
  have htI := Ioc_subset_Icc_self ht
  have hut : ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, vLp s := by
    dsimp only [u]; rw [dite_eq_left htI]; exact (hu_exists_pt t htI).choose_spec.2
  exact hι_inj (hut.trans hιt.symm)

omit [SeparableSpace V] in
private lemma galerkin_extract_v
    {ι : V →L[ℝ] H} (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    {ρ T α : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α)
    {d : ℕ → V} (hd_dense : DenseRange d) (u₀ : V) (u₁ : H)
    {wn wn' : ℕ → ℝ → V} {u : ℝ → V} {aDual : ℝ → StrongDual ℝ V}
    {vLp : Lp H 2 (volume.restrict (Ioc 0 T))}
    {vnLp : ℕ → Lp H 2 (volume.restrict (Ioc 0 T))} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Ru Rv : ℝ} {E_rhs : ℕ → ℝ} {E_lim : ℝ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (vnLp (φ k))) atTop (𝓝 (toWeakSpace ℝ _ vLp)))
    (hvn_coe : ∀ n, (vnLp n : ℝ → H) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ ι (wn' n t))
    (hcont_vn : ∀ n, Continuous (fun t ↦ ι (wn' n t)))
    (hwn_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ‖wn n s‖ ≤ Ru)
    (hwn'_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ‖ι (wn' n s)‖ ≤ Rv)
    (hapriori : ∀ n, ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖ι (wn' n s)‖ ^ 2 + (α / 2) * ‖wn n s‖ ^ 2 ≤ E_rhs n)
    (hE_lim_tend : Tendsto E_rhs atTop (𝓝 E_lim))
    (haDual_mem : MemLp aDual 2 (volume.restrict (Ioc 0 T)))
    (hu_ι : ∀ t ∈ Icc (0 : ℝ) T, ι (u t) = ι u₀ + ∫ s in (0 : ℝ)..t, vLp s)
    (hι_prim_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
      ι u₀ + ∫ s in (0 : ℝ)..t, vnLp (φ k) s = ι (wn (φ k) t))
    (hvel_dense_lim : ∀ t ∈ Icc (0 : ℝ) T, ∀ m : ℕ,
      Tendsto (fun k ↦ ρ * ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ) atTop
        (𝓝 (ρ * ⟪u₁, ι (d m)⟫_ℝ + ρ * (∫ s in (0 : ℝ)..t, aDual s) (d m)))) :
    ∃ v : ℝ → H, (∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ Rv) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ι.gelfandDual (v t) = ι.gelfandDual u₁ + ∫ s in (0 : ℝ)..t, aDual s) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ρ * ‖v s‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤ E_lim) ∧
      (v =ᵐ[volume.restrict (Ioc 0 T)] vLp) := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hv_exists_pt : ∀ s ∈ Icc (0 : ℝ) T,
      ∃ y : H, ‖y‖ ≤ Rv ∧
        ι.gelfandDual y = ι.gelfandDual u₁ + ∫ r in (0 : ℝ)..s, aDual r ∧
        ρ * ‖y‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤ E_lim := fun s hs ↦ by
    obtain ⟨x, ψ₁, hψ₁, -, hxlim⟩ := exists_weak_subseq_closedBall (fun k ↦ hwn_pt_bd (φ k) s hs)
    obtain ⟨y, ψ₂, hψ₂, hy_bd, hylim⟩ :=
      exists_weak_subseq_closedBall (fun k ↦ hwn'_pt_bd (φ (ψ₁ k)) s hs)
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂; have hψ : StrictMono ψ := hψ₁.comp hψ₂
    have hx_lim : Tendsto (fun k ↦ toWeakSpace ℝ V (wn (φ (ψ k)) s)) atTop
        (𝓝 (toWeakSpace ℝ V x)) := hxlim.comp hψ₂.tendsto_atTop
    have hx_ι : ι x = ι u₀ + ∫ r in (0 : ℝ)..s, vLp r := by
      refine ext_inner_left ℝ fun h ↦ ?_
      have h1 :
          Tendsto (fun k ↦ ⟪h, ι u₀⟫_ℝ + ((innerSL ℝ h) (∫ r in (0 : ℝ)..s, vnLp (φ (ψ k)) r)))
            atTop (𝓝 (⟪h, ι u₀⟫_ℝ + ((innerSL ℝ h) (∫ r in (0 : ℝ)..s, vLp r)))) :=
        ((tendsto_dual_intervalIntegral_of_weak_Lp hv_weak hs (innerSL ℝ h)).comp
          hψ.tendsto_atTop).const_add ⟪h, ι u₀⟫_ℝ
      have h2 : Tendsto (fun k ↦ ⟪h, ι (wn (φ (ψ k)) s)⟫_ℝ) atTop
          (𝓝 ⟪h, ι u₀ + ∫ r in (0 : ℝ)..s, vLp r⟫_ℝ) := by
        simpa only [innerSL_apply_apply, ← inner_add_right, hι_prim_eq s hs] using h1
      exact tendsto_nhds_unique
        (by simpa only [ContinuousLinearMap.gelfandDual_apply] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_lim) (ι.gelfandDual h)) h2
    have hx_eq : x = u s := hι_inj (hx_ι.trans (hu_ι s hs).symm)
    have hy_gelfand : ι.gelfandDual y = ι.gelfandDual u₁ + ∫ r in (0 : ℝ)..s, aDual r := by
      ext z; simp only [ContinuousLinearMap.gelfandDual_apply, add_apply]
      refine congrFun (hd_dense.equalizer ((innerSL ℝ y).continuous.comp ι.continuous)
        (((innerSL ℝ u₁).continuous.comp ι.continuous).add (∫ r in (0 : ℝ)..s, aDual r).continuous)
        (funext fun m ↦ mul_left_cancel₀ hρ.ne' ?_)) z
      have hLHS : Tendsto (fun k ↦ ρ * ⟪ι (wn' (φ (ψ k)) s), ι (d m)⟫_ℝ) atTop
          (𝓝 (ρ * ⟪y, ι (d m)⟫_ℝ)) := by
        change Tendsto (fun n ↦ ρ * ⟪ι (wn' (φ (ψ₁ (ψ₂ n))) s), ι (d m)⟫_ℝ) atTop
          (𝓝 (ρ * ⟪y, ι (d m)⟫_ℝ))
        exact tendsto_const_nhds.mul (by simpa only [innerSL_apply_apply, real_inner_comm] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hylim) (innerSL ℝ (ι (d m))))
      have hlim_eq := tendsto_nhds_unique hLHS ((hvel_dense_lim s hs m).comp hψ.tendsto_atTop)
      simp only [Function.comp_apply, Pi.add_apply, innerSL_apply_apply]
      linarith
    obtain ⟨ℓV, hℓV_norm, hℓV_apply⟩ := exists_dual_vector'' ℝ x
    obtain ⟨ℓH, hℓH_norm, hℓH_apply⟩ := exists_dual_vector'' ℝ y
    have hV_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_lim) ℓV
    have hH_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hylim) ℓH
    rw [hℓV_apply] at hV_lim; rw [hℓH_apply] at hH_lim
    have hbound_k : ∀ k,
        ρ * (ℓH (ι (wn' (φ (ψ k)) s))) ^ 2 + (α / 2) * (ℓV (wn (φ (ψ k)) s)) ^ 2 ≤
          E_rhs (φ (ψ k)) := fun k ↦ by
      have hH_le : (ℓH (ι (wn' (φ (ψ k)) s))) ^ 2 ≤ ‖ι (wn' (φ (ψ k)) s)‖ ^ 2 := by
        have h1 := (ℓH.le_opNorm (ι (wn' (φ (ψ k)) s))).trans
          (mul_le_of_le_one_left (norm_nonneg _) hℓH_norm)
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hV_le : (ℓV (wn (φ (ψ k)) s)) ^ 2 ≤ ‖wn (φ (ψ k)) s‖ ^ 2 := by
        have h2 := (ℓV.le_opNorm (wn (φ (ψ k)) s)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hℓV_norm)
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      exact (add_le_add (mul_le_mul_of_nonneg_left hH_le hρ.le)
        (mul_le_mul_of_nonneg_left hV_le (by positivity))).trans (hapriori (φ (ψ k)) s hs)
    have hle := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul (hH_lim.pow 2)).add (tendsto_const_nhds.mul (hV_lim.pow 2)))
      (hE_lim_tend.comp (hφ.comp hψ).tendsto_atTop) (Eventually.of_forall hbound_k)
    rw [hx_eq] at hle; exact ⟨y, hy_bd, hy_gelfand, hle⟩
  classical
  let v : ℝ → H := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (hv_exists_pt t ht).choose else vLp t
  have hv_ι : ∀ t ∈ Icc (0 : ℝ) T,
      ι.gelfandDual (v t) = ι.gelfandDual u₁ + ∫ s in (0 : ℝ)..t, aDual s := fun t ht ↦ by
    dsimp only [v]; rw [dite_eq_left ht]; exact (hv_exists_pt t ht).choose_spec.2.1
  refine ⟨v,
    fun t ht ↦ by dsimp only [v]; rw [dite_eq_left ht]; exact (hv_exists_pt t ht).choose_spec.1,
    hv_ι,
    fun t ht ↦ by dsimp only [v]; rw [dite_eq_left ht]; exact (hv_exists_pt t ht).choose_spec.2.2,
    ?_⟩
  have hv_dense : ∀ m : ℕ, ∀ᵐ t ∂μ, ⟪v t, ι (d m)⟫_ℝ = ⟪vLp t, ι (d m)⟫_ℝ := fun m ↦ by
    have hint_v : Integrable (fun t ↦ ⟪v t, ι (d m)⟫_ℝ) μ :=
      (((show ContinuousOn (fun _ : ℝ ↦ ⟪u₁, ι (d m)⟫_ℝ) (Icc 0 T) from continuousOn_const).add
        ((ContinuousLinearMap.apply ℝ ℝ (d m)).continuous.comp_continuousOn
          (continuousOn_primitive_of_memLp_Ioc hT.le haDual_mem))).congr fun t ht ↦ by
            have hev := congr($(hv_ι t ht) (d m))
            simpa only [ContinuousLinearMap.gelfandDual_apply, add_apply, Function.comp_apply,
              Pi.add_apply, ContinuousLinearMap.apply_apply] using hev).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint_vLp : Integrable (fun t ↦ ⟪vLp t, ι (d m)⟫_ℝ) μ := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (ι (d m))).integrable_comp ((Lp.memLp vLp).integrable one_le_two)
    suffices hr0 : (fun t ↦ ⟪v t, ι (d m)⟫_ℝ - ⟪vLp t, ι (d m)⟫_ℝ) =ᵐ[μ] 0 from
      hr0.mono fun _ ht ↦ sub_eq_zero.mp ht
    refine (hint_v.sub hint_vLp).ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦ ?_
    have hLHS : Tendsto (fun k ↦ ∫ t in S, ⟪vnLp (φ k) t, ι (d m)⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪vLp t, ι (d m)⟫_ℝ ∂μ)) := by
      simpa only [innerSL_apply_apply, real_inner_comm (ι (d m))] using
        tendsto_setIntegral_dual_of_weak_Lp hv_weak hS (innerSL ℝ (ι (d m)))
    have hRHS : Tendsto (fun k ↦ ∫ t in S, ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪v t, ι (d m)⟫_ℝ ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Rv * ‖ι (d m)‖)
        (fun k ↦ ((hcont_vn (φ k)).inner continuous_const).aestronglyMeasurable.restrict)
        (integrable_const _)
        (fun k ↦ (ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)).mono fun t ht ↦
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (hwn'_pt_bd (φ k) t (Ioc_subset_Icc_self ht)) (norm_nonneg _)))
        ((ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)).mono fun t ht ↦ by
          have hev := congr($(hv_ι t (Ioc_subset_Icc_self ht)) (d m))
          simp only [ContinuousLinearMap.gelfandDual_apply, add_apply] at hev
          have hlim_pt : Tendsto (fun k ↦ ρ * ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ) atTop
              (𝓝 (ρ * ⟪v t, ι (d m)⟫_ℝ)) := by
            rw [hev, mul_add]; exact hvel_dense_lim t (Ioc_subset_Icc_self ht) m
          simpa only [inv_mul_cancel_left₀ hρ.ne'] using
            (tendsto_const_nhds.mul hlim_pt : Tendsto (fun k ↦ ρ⁻¹ * _) _ _))
    have hsame : ∀ k, ∫ t in S, ⟪vnLp (φ k) t, ι (d m)⟫_ℝ ∂μ =
        ∫ t in S, ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ ∂μ := fun k ↦
      integral_congr_ae (ae_restrict_of_ae ((hvn_coe (φ k)).mono fun _ ht ↦ by
        dsimp only; rw [ht]))
    have heq_int := tendsto_nhds_unique hLHS (by simpa only [hsame] using hRHS)
    simp only [Pi.sub_apply]
    rw [integral_sub hint_v.restrict hint_vLp.restrict, ← heq_int, sub_self]
  filter_upwards [ae_all_iff.mpr hv_dense] with t ht
  exact sub_eq_zero.mp ((hι_dense.comp hd_dense ι.continuous).eq_zero_of_inner_left ℝ fun m ↦ by
    simp only [Function.comp_apply, inner_sub_left, ht m, sub_self])

omit [TopologicalSpace.SeparableSpace V] in
private lemma exists_galerkin_seq
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {d : ℕ → V} (hd_dense : DenseRange d)
    (W : ℕ → Submodule ℝ V) (hW_fin : ∀ n, FiniteDimensional ℝ (W n))
    (u₀ : V) (hW_u₀ : ∀ n, u₀ ∈ W n) (hW_d : ∀ m n, m ≤ n → d m ∈ W n)
    (u₁ : H) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (h₀ : StrongDual ℝ V) {h' : ℝ → StrongDual ℝ V}
    (hh' : MemLp h' 2 (volume.restrict (Ioc 0 T))) :
    ∃ (fn : ℕ → ℝ → StrongDual ℝ V) (wn wn' wn'' : ℕ → ℝ → V)
      (unLp : ℕ → Lp V 2 (volume.restrict (Ioc 0 T)))
      (vnLp : ℕ → Lp H 2 (volume.restrict (Ioc 0 T))) (Ru Rv : ℝ),
      (∀ n, Continuous (fn n)) ∧
      (∀ n, wn n 0 = u₀) ∧
      (∀ n, ‖ι (wn' n 0)‖ ≤ ‖u₁‖) ∧
      (∀ n t, wn n t ∈ W n ∧ wn' n t ∈ W n ∧ wn'' n t ∈ W n) ∧
      (∀ n t, HasDerivAt (wn n) (wn' n t) t) ∧
      (∀ n t, HasDerivAt (wn' n) (wn'' n t) t) ∧
      (∀ n, Continuous (wn'' n)) ∧
      (∀ n t, ∀ φ ∈ W n, ρ * ⟪ι (wn'' n t), ι φ⟫_ℝ + aForm (wn n t) φ = fn n t φ) ∧
      (∀ n, (unLp n : ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] wn n) ∧
      (∀ n, ‖unLp n‖ ≤ Real.sqrt T * Ru) ∧
      (∀ n, ‖vnLp n‖ ≤ Real.sqrt T * Rv) ∧
      (∃ (hfn : ∀ n, MemLp (fn n) 2 (volume.restrict (Ioc 0 T)))
         (hf : MemLp (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s)) 2
           (volume.restrict (Ioc 0 T))),
        Tendsto (fun n ↦ (hfn n).toLp (fn n)) atTop
          (𝓝 (hf.toLp (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s))))) ∧
      (∀ (uLp : Lp V 2 (volume.restrict (Ioc 0 T))) (vLp : Lp H 2 (volume.restrict (Ioc 0 T)))
          (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ _ (unLp (φ k))) atTop (𝓝 (toWeakSpace ℝ _ uLp)) →
        Tendsto (fun k ↦ toWeakSpace ℝ _ (vnLp (φ k))) atTop (𝓝 (toWeakSpace ℝ _ vLp)) →
        ∃ u : ℝ → V, ∃ v : ℝ → H, ∃ aDual : ℝ → StrongDual ℝ V,
          IsWeakSolution ι aForm ρ T
            (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s))
            u₀ u₁ u v aDual ∧
          MemLp u ∞ (volume.restrict (Ioc 0 T)) ∧
          MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
          (∀ s ∈ Icc (0 : ℝ) T,
            ρ * ‖v s‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤
              energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
                (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 +
                  (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2))) ∧
          (u =ᵐ[volume.restrict (Ioc 0 T)] uLp)) := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : μ.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top measure_Ioc_lt_top.ne
  obtain ⟨v₀, hv₀_mem, hv₀_norm, hv₀_lim⟩ :=
    exists_galerkin_vel_init hι_dense hd_dense W hW_fin hW_d u₁
  choose gn hgn_dist hgn_mem using fun n : ℕ ↦
    hg.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
  choose h'n hh'n_dist hh'n_mem using fun n : ℕ ↦
    hh'.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
  let hn : ℕ → ℝ → StrongDual ℝ V := fun n t ↦ h₀ + ∫ s in (0 : ℝ)..t, h'n n s
  have hhn_deriv : ∀ n t, HasDerivAt (hn n) (h'n n t) t := fun n t ↦
    (intervalIntegral.integral_hasDerivAt_right ((h'n n).continuous.intervalIntegrable 0 t)
      (h'n n).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (h'n n).continuous.continuousAt).const_add h₀
  have hhn_cont : ∀ n, Continuous (hn n) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hhn_deriv n t).continuousAt
  let fn : ℕ → ℝ → StrongDual ℝ V := fun n t ↦ ι.gelfandDual (gn n t) + hn n t
  choose wn wn' wn'' hwn0 hwn'0 hwn_mem hwn_d hwn'_d hwn''_cont hwn_eq using fun n ↦
    let _ := hW_fin n
    exists_galerkin_secondOrderHyperbolic ι hι_inj aForm hρ (W n) (gn n).continuous
      (hhn_cont n) ⟨u₀, hW_u₀ n⟩ ⟨v₀ n, hv₀_mem n⟩
  let C : ℝ := energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T
  have hC_pos : 0 < C := energyEstimateConst_pos ‖ι‖ ‖aForm‖ ρ α lam T
  have hgn_sub : ∀ n, ‖(hgn_mem n).toLp (gn n) - hg.toLp g‖ ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    rw [norm_sub_rev, Lp.norm_def, ← MemLp.toLp_sub hg (hgn_mem n),
      eLpNorm_congr_ae ((hg.sub (hgn_mem n)).coeFn_toLp)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hgn_dist n)
  have hh'n_sub : ∀ n, ‖(hh'n_mem n).toLp (h'n n) - hh'.toLp h'‖ ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    rw [norm_sub_rev, Lp.norm_def, ← MemLp.toLp_sub hh' (hh'n_mem n),
      eLpNorm_congr_ae ((hh'.sub (hh'n_mem n)).coeFn_toLp)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hh'n_dist n)
  obtain ⟨hgn_Lp, hgn_sq, hgn_bd⟩ := approx_L2_props hT.le hg hgn_mem hgn_sub
  obtain ⟨hh'n_Lp, hh'n_sq, hh'n_bd⟩ := approx_L2_props hT.le hh' hh'n_mem hh'n_sub
  let E_rhs : ℕ → ℝ := fun n ↦ C * (ρ * ‖ι (v₀ n)‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 +
    (∫ t in (0 : ℝ)..T, ‖gn n t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h'n n t‖ ^ 2))
  let E_lim : ℝ := C * (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 +
    (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2))
  have hapriori : ∀ n, ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖ι (wn' n s)‖ ^ 2 + (α / 2) * ‖wn n s‖ ^ 2 ≤ E_rhs n := fun n ↦ by
    have h := secondOrderHyperbolic_energy_estimate hT.le hρ hα hlam ha_symm hcoer
      (fun t _ ↦ hwn_d n t) (fun t _ ↦ hwn'_d n t) (gn n).continuous.continuousOn
      (fun t _ ↦ hhn_deriv n t) (h'n n).continuous.continuousOn
      (fun t _ ↦ hwn_eq n t (wn' n t) (hwn_mem n t).2.1)
    simpa only [hwn0 n, hwn'0 n, hn, intervalIntegral.integral_same, add_zero] using h
  have hE_lim_tend : Tendsto E_rhs atTop (𝓝 E_lim) :=
    tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul (hv₀_lim.norm.pow 2)).add tendsto_const_nhds).add
        tendsto_const_nhds).add hgn_sq |>.add hh'n_sq)
  let E_max : ℝ := C * (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 + (‖hg.toLp g‖ + 1) ^ 2 +
    (‖hh'.toLp h'‖ + 1) ^ 2)
  have hE_le : ∀ n, E_rhs n ≤ E_max := fun n ↦ mul_le_mul_of_nonneg_left (by
    have hv := pow_le_pow_left₀ (norm_nonneg _) (hv₀_norm n) 2
    linarith [mul_le_mul_of_nonneg_left hv hρ.le, hgn_bd n, hh'n_bd n]) hC_pos.le
  let Ru : ℝ := Real.sqrt ((2 / α) * E_max)
  let Rv : ℝ := Real.sqrt (ρ⁻¹ * E_max)
  have hwn_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ‖wn n s‖ ≤ Ru := fun n s hs ↦ by
    have h := (hapriori n s hs).trans (hE_le n)
    have hnn : 0 ≤ ρ * ‖ι (wn' n s)‖ ^ 2 := by positivity
    simpa only [Ru, abs_norm, abs_one, mul_one, inv_div] using
      norm_le_sqrt_div_of_mul_sq_le (x := ‖wn n s‖) (b := (1 : ℝ))
        (by positivity : 0 < α / 2) (by positivity : 0 ≤ E_max) (by linarith)
  have hwn'_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ‖ι (wn' n s)‖ ≤ Rv := fun n s hs ↦ by
    have h := (hapriori n s hs).trans (hE_le n)
    have hnn : 0 ≤ (α / 2) * ‖wn n s‖ ^ 2 := by positivity
    simpa only [Rv, abs_norm, abs_one, mul_one] using
      norm_le_sqrt_div_of_mul_sq_le (x := ‖ι (wn' n s)‖) (b := (1 : ℝ))
        hρ (by positivity : 0 ≤ E_max) (by linarith)
  have hcont_un : ∀ n, Continuous (wn n) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hwn_d n t).continuousAt
  have hcont_vn : ∀ n, Continuous (fun t ↦ ι (wn' n t)) := fun n ↦
    ι.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦ (hwn'_d n t).continuousAt)
  have hun_mem : ∀ n, MemLp (wn n) 2 μ := fun n ↦
    memLp_two_of_continuousOn_Icc (hcont_un n).continuousOn
  have hvn_mem : ∀ n, MemLp (fun t ↦ ι (wn' n t)) 2 μ := fun n ↦
    memLp_two_of_continuousOn_Icc (hcont_vn n).continuousOn
  let unLp : ℕ → Lp V 2 μ := fun n ↦ (hun_mem n).toLp (wn n)
  let vnLp : ℕ → Lp H 2 μ := fun n ↦ (hvn_mem n).toLp (fun t ↦ ι (wn' n t))
  have hun_norm_le : ∀ n, ‖unLp n‖ ≤ Real.sqrt T * Ru := fun n ↦
    norm_Lp_le_sqrt_mul_of_ae_eq hT.le (Real.sqrt_nonneg _) (hun_mem n).coeFn_toLp (hwn_pt_bd n)
  have hvn_norm_le : ∀ n, ‖vnLp n‖ ≤ Real.sqrt T * Rv := fun n ↦
    norm_Lp_le_sqrt_mul_of_ae_eq hT.le (Real.sqrt_nonneg _) (hvn_mem n).coeFn_toLp (hwn'_pt_bd n)
  obtain ⟨hfn_mem, hf_mem, hfn_lim⟩ :=
    tendsto_forcing_Lp ι hT.le hg h₀ hh' hgn_mem hgn_Lp hh'n_mem hh'n_sub
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
    (ι.gelfandDual.continuous.comp (gn n).continuous).add (hhn_cont n)
  have hwn_eq' : ∀ n t, ∀ φ ∈ W n, ρ * ⟪ι (wn'' n t), ι φ⟫_ℝ + aForm (wn n t) φ = fn n t φ :=
    fun n t φ hφ ↦ by
      simpa only [fn, add_apply, ContinuousLinearMap.gelfandDual_apply] using hwn_eq n t φ hφ
  refine ⟨fn, wn, wn', wn'', unLp, vnLp, Ru, Rv, hfn_cont,
    hwn0, fun n ↦ (hwn'0 n).symm ▸ hv₀_norm n, hwn_mem, hwn_d, hwn'_d, hwn''_cont, hwn_eq',
    fun n ↦ (hun_mem n).coeFn_toLp, hun_norm_le, hvn_norm_le, ⟨hfn_mem, hf_mem, hfn_lim⟩,
    fun uLp vLp φ hφ hu_weak hv_weak ↦ ?_⟩
  have hι_prim_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
      ι u₀ + ∫ s in (0 : ℝ)..t, vnLp (φ k) s = ι (wn (φ k) t) := fun t ht k ↦ by
    rw [intervalIntegral_congr_ae_Ioc ht (hvn_mem (φ k)).coeFn_toLp]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ι.hasFDerivAt.comp_hasDerivAt s (hwn_d (φ k) s))
      ((hcont_vn (φ k)).intervalIntegrable 0 t)
    simpa [hwn0 (φ k)] using (eq_add_of_sub_eq' hftc.symm).symm
  obtain ⟨u, hu_pt_bd, hu_ι, hu_ae_eq⟩ := galerkin_extract_u hι_inj hT u₀
    hu_weak hv_weak (fun n ↦ (hun_mem n).coeFn_toLp) hvn_norm_le hwn_pt_bd hι_prim_eq
  have hu_mem : MemLp u 2 μ := (Lp.memLp uLp).ae_eq hu_ae_eq.symm
  have hu_mem_top : MemLp u ∞ μ := memLp_top_of_bound hu_mem.aestronglyMeasurable Ru
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hu_pt_bd t (Ioc_subset_Icc_self ht))
  let f : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s)
  let aDual : ℝ → StrongDual ℝ V := fun t ↦ ρ⁻¹ • (f t - aForm (u t))
  have haDual_mem : MemLp aDual 2 μ := (hf_mem.sub (aForm.comp_memLp' hu_mem)).const_smul ρ⁻¹
  have hpde_aDual : ∀ᵐ t ∂μ, ∀ φ_test : V, ρ * aDual t φ_test + aForm (u t) φ_test = f t φ_test :=
    Eventually.of_forall fun t φ_test ↦ by
      simp only [aDual, smul_apply, sub_apply, smul_eq_mul]; field_simp [hρ.ne']; ring
  have hvel_dense_lim : ∀ t ∈ Icc (0 : ℝ) T, ∀ m : ℕ,
      Tendsto (fun k ↦ ρ * ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ) atTop
        (𝓝 (ρ * ⟪u₁, ι (d m)⟫_ℝ + ρ * (∫ s in (0 : ℝ)..t, aDual s) (d m))) := fun t ht m ↦ by
    have hfn_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, fn n s (d m)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, f s (d m))) := by
      have heq (z : ℝ → StrongDual ℝ V) (hz : MemLp z 2 μ) :
          ∫ s in (0 : ℝ)..t, z s (d m) = dualSetIntegralLp (Ioc 0 t) measurableSet_Ioc
            (ContinuousLinearMap.apply ℝ ℝ (d m)) (hz.toLp z) := by
        change (∫ s in (0 : ℝ)..t, z s (d m)) =
          ∫ s in Ioc 0 t, (hz.toLp z) s (d m) ∂(volume.restrict (Ioc 0 T))
        rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict measurableSet_Ioc,
          Ioc_inter_Ioc, max_self, min_eq_left ht.2]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioc_right ht.2) hz.coeFn_toLp).mono fun _ hs ↦ by dsimp only; rw [hs])
      have h_lim := ((ContinuousLinearMap.continuous (dualSetIntegralLp (Ioc 0 t)
        measurableSet_Ioc (ContinuousLinearMap.apply ℝ ℝ (d m)))).tendsto _).comp hfn_lim
      simpa only [Function.comp_def, ← heq _ (hfn_mem _), ← heq _ hf_mem] using h_lim
    have hgal_eq : ∀ᶠ k in atTop, ρ * ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ =
        ρ * ⟪ι (v₀ (φ k)), ι (d m)⟫_ℝ + (∫ s in (0 : ℝ)..t, fn (φ k) s (d m)) -
          aForm (∫ s in (0 : ℝ)..t, unLp (φ k) s) (d m) := by
      filter_upwards [eventually_ge_atTop m] with k hk
      have hcont_inner : Continuous (fun s ↦ ρ * ⟪ι (wn'' (φ k) s), ι (d m)⟫_ℝ) := by
        have hc : Continuous (fun s ↦ ρ * ((innerSL ℝ (ι (d m))).comp ι) (wn'' (φ k) s)) :=
          continuous_const.mul
            (((innerSL ℝ (ι (d m))).comp ι).continuous.comp (hwn''_cont (φ k)))
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using hc
      have h1 : ∫ s in (0 : ℝ)..t, ρ * ⟪ι (wn'' (φ k) s), ι (d m)⟫_ℝ =
          ρ * ⟪ι (wn' (φ k) t), ι (d m)⟫_ℝ - ρ * ⟪ι (v₀ (φ k)), ι (d m)⟫_ℝ := by
        have hd_inner : ∀ s, HasDerivAt (fun r ↦ ρ * ⟪ι (wn' (φ k) r), ι (d m)⟫_ℝ)
            (ρ * ⟪ι (wn'' (φ k) s), ι (d m)⟫_ℝ) s := fun s ↦ by
          have hd_mul :=
            (ρ • ((innerSL ℝ (ι (d m))).comp ι)).hasFDerivAt.comp_hasDerivAt s (hwn'_d (φ k) s)
          simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply, smul_eq_mul, real_inner_comm] using hd_mul
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_inner s)
          (hcont_inner.intervalIntegrable 0 t)
        rw [hwn'0 (φ k)] at hftc; linarith
      have h2 : ∫ s in (0 : ℝ)..t, aForm (wn (φ k) s) (d m) =
          aForm (∫ s in (0 : ℝ)..t, unLp (φ k) s) (d m) := by
        have ha_comm := ((aForm.flip (d m)).intervalIntegral_comp_comm
          (intervalIntegrable_of_memLp_Ioc ht (hun_mem (φ k)))).symm
        rw [← intervalIntegral_congr_ae_Ioc ht (hun_mem (φ k)).coeFn_toLp] at ha_comm
        exact ha_comm.symm
      have h3 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := t) fun s _ ↦
        hwn_eq' (φ k) s (d m) (hW_d m (φ k) (hk.trans (hφ.id_le k)))
      have hiL2 : IntervalIntegrable (fun x ↦ aForm (wn (φ k) x) (d m)) volume 0 t :=
        ((aForm.flip (d m)).continuous.comp (hcont_un (φ k))).intervalIntegrable 0 t
      rw [intervalIntegral.integral_add (hcont_inner.intervalIntegrable 0 t) hiL2] at h3
      linarith
    have ha_lim := tendsto_dual_intervalIntegral_of_weak_Lp hu_weak ht (aForm.flip (d m))
    have hv0_lim' : Tendsto (fun k ↦ ρ * ⟪ι (v₀ (φ k)), ι (d m)⟫_ℝ) atTop
        (𝓝 (ρ * ⟪u₁, ι (d m)⟫_ℝ)) :=
      tendsto_const_nhds.mul ((hv₀_lim.comp hφ.tendsto_atTop).inner tendsto_const_nhds)
    have hlim_eq : ρ * ⟪u₁, ι (d m)⟫_ℝ + (∫ s in (0 : ℝ)..t, f s (d m)) -
        aForm (∫ s in (0 : ℝ)..t, uLp s) (d m) =
        ρ * ⟪u₁, ι (d m)⟫_ℝ + ρ * (∫ s in (0 : ℝ)..t, aDual s) (d m) := by
      have happ_aDual : (∫ s in (0 : ℝ)..t, aDual s) (d m) = ∫ s in (0 : ℝ)..t, aDual s (d m) :=
        ((ContinuousLinearMap.apply ℝ ℝ (d m) : StrongDual ℝ V →L[ℝ] ℝ).intervalIntegral_comp_comm
          (intervalIntegrable_of_memLp_Ioc ht haDual_mem)).symm
      rw [intervalIntegral_congr_ae_Ioc ht hu_ae_eq.symm, happ_aDual,
        ← intervalIntegral.integral_const_mul]
      have hpde_dm : ∀ s, ρ * aDual s (d m) = f s (d m) - aForm (u s) (d m) := fun s ↦ by
        simp only [aDual, smul_apply, sub_apply, smul_eq_mul]; field_simp [hρ.ne']
      have hi1 : IntervalIntegrable (fun s ↦ f s (d m)) volume 0 t :=
        intervalIntegrable_of_memLp_Ioc ht
          ((ContinuousLinearMap.apply ℝ ℝ (d m) : StrongDual ℝ V →L[ℝ] ℝ).comp_memLp' hf_mem)
      have hi3 : IntervalIntegrable (fun s ↦ aForm (u s) (d m)) volume 0 t :=
        intervalIntegrable_of_memLp_Ioc ht ((aForm.flip (d m)).comp_memLp' hu_mem)
      have hv_u : aForm (∫ s in (0 : ℝ)..t, u s) (d m) = ∫ s in (0 : ℝ)..t, aForm (u s) (d m) :=
        ((aForm.flip (d m)).intervalIntegral_comp_comm
          (intervalIntegrable_of_memLp_Ioc ht hu_mem)).symm
      rw [intervalIntegral.integral_congr fun s _ ↦ hpde_dm s,
        intervalIntegral.integral_sub hi1 hi3, hv_u]
      ring
    rw [← hlim_eq]
    exact ((hv0_lim'.add (hfn_int.comp hφ.tendsto_atTop)).sub ha_lim).congr'
      (hgal_eq.mono fun _ h ↦ h.symm)
  obtain ⟨v, hv_pt_bd, hv_ι, hstab, hv_ae_eq⟩ := galerkin_extract_v hι_inj hι_dense hT hρ hα
    hd_dense u₀ u₁ hφ hv_weak (fun n ↦ (hvn_mem n).coeFn_toLp) hcont_vn hwn_pt_bd hwn'_pt_bd
    hapriori hE_lim_tend haDual_mem hu_ι hι_prim_eq hvel_dense_lim
  have hv_mem : MemLp v 2 μ := (Lp.memLp vLp).ae_eq hv_ae_eq.symm
  have hv_mem_top : MemLp v ∞ μ := memLp_top_of_bound hv_mem.aestronglyMeasurable Rv
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hv_pt_bd t (Ioc_subset_Icc_self ht))
  exact ⟨u, v, aDual, ⟨hu_mem, hv_mem, haDual_mem,
      fun t ht ↦ (hu_ι t ht).trans (by rw [intervalIntegral_congr_ae_Ioc ht hv_ae_eq.symm]),
      hv_ι, hpde_aDual⟩, hu_mem_top, hv_mem_top, (by simpa only [E_lim] using hstab), hu_ae_eq⟩

/-- **Existence and uniqueness of forward weak solutions** for forcing
`f t = ι.gelfandDual (g t) + (h₀ + ∫₀ᵗ h')` in `L²(0, T; H) + H¹(0, T; V*)`, with
`u ∈ L^∞(0, T; V)`, `v ∈ L^∞(0, T; H)`, and explicit energy stability bound on `[0, T]`. -/
theorem existsUnique_isWeakSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    (u₀ : V) (u₁ : H) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (h₀ : StrongDual ℝ V) {h' : ℝ → StrongDual ℝ V}
    (hh' : MemLp h' 2 (volume.restrict (Ioc 0 T))) :
    ∃ u : ℝ → V, ∃ v : ℝ → H, ∃ aDual : ℝ → StrongDual ℝ V,
      IsWeakSolution ι aForm ρ T
        (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s))
        u₀ u₁ u v aDual ∧
      MemLp u ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖v s‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
            (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 +
              (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2))) ∧
      (∀ u' v' aDual',
        IsWeakSolution ι aForm ρ T
          (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s))
          u₀ u₁ u' v' aDual' →
        (∀ t ∈ Icc (0 : ℝ) T, u' t = u t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v' t = v t) ∧
        (aDual' =ᵐ[volume.restrict (Ioc 0 T)] aDual)) := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq V
  let W : ℕ → Submodule ℝ V := fun n ↦ Submodule.span ℝ (insert u₀ (d '' Set.Iic n))
  obtain ⟨_, _, _, _, unLp, vnLp, _, _, -, -, -, -, -, -, -, -, -, hun_bd, hvn_bd, -, hsub⟩ :=
    exists_galerkin_seq hT hρ hα hlam hι_inj hι_dense ha_symm hcoer hd_dense W
      (fun n ↦ FiniteDimensional.span_of_finite ℝ (((Set.finite_Iic n).image d).insert u₀)) u₀
      (fun n ↦ Submodule.subset_span (Set.mem_insert u₀ _))
      (fun m n hmn ↦ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨m, hmn, rfl⟩)) u₁ hg h₀ hh'
  obtain ⟨uLp, φ₁, hφ₁, -, hu_weak₁⟩ := exists_weak_subseq_Lp_two hun_bd
  obtain ⟨vLp, φ₂, hφ₂, -, hv_weak⟩ := exists_weak_subseq_Lp_two (fun k ↦ hvn_bd (φ₁ k))
  obtain ⟨u, v, aDual, hsol, hu_top, hv_top, hstab, -⟩ :=
    hsub uLp vLp (φ₁ ∘ φ₂) (hφ₁.comp hφ₂) (hu_weak₁.comp hφ₂.tendsto_atTop) hv_weak
  refine ⟨u, v, aDual, hsol, hu_top, hv_top, hstab, fun u' v' aDual' hsol' ↦ ?_⟩
  obtain ⟨hu_eq, -, ha_ae⟩ :=
    unique_isWeakSolution hT hρ hα hlam hι_inj ha_symm hcoer hsol' hsol
  refine ⟨hu_eq, fun t ht ↦ (ι.gelfandDual_injective hι_dense) ?_, ha_ae⟩
  rw [hsol'.2.2.2.2.1 t ht, hsol.2.2.2.2.1 t ht, intervalIntegral_congr_ae_Ioc ht ha_ae]

/-- **Automatic `L^∞` regularity and energy stability bound** for any forward weak solution
with forcing in `L²(0, T; H) + H¹(0, T; V*)`. -/
theorem energy_bound_of_isWeakSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {u₀ : V} {u₁ : H} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (h₀ : StrongDual ℝ V) {h' : ℝ → StrongDual ℝ V}
    (hh' : MemLp h' 2 (volume.restrict (Ioc 0 T)))
    {u : ℝ → V} {v : ℝ → H} {aDual : ℝ → StrongDual ℝ V}
    (hsol : IsWeakSolution ι aForm ρ T
      (fun t ↦ ι.gelfandDual (g t) + (h₀ + ∫ s in (0 : ℝ)..t, h' s)) u₀ u₁ u v aDual) :
    MemLp u ∞ (volume.restrict (Ioc 0 T)) ∧
    MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
    ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖v s‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤
        energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
          (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ‖h₀‖ ^ 2 +
            (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := by
  obtain ⟨u', v', _, _, hu'_top, hv'_top, hstab, huniq⟩ :=
    existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha_symm hcoer u₀ u₁ hg h₀ hh'
  obtain ⟨hu_eq, hv_eq, -⟩ := huniq u v aDual hsol
  refine ⟨hu'_top.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (hu_eq t (Ioc_subset_Icc_self ht)).symm),
    hv'_top.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (hv_eq t (Ioc_subset_Icc_self ht)).symm),
    fun s hs ↦ ?_⟩
  rw [hu_eq s hs, hv_eq s hs]; exact hstab s hs

/-- **Forward weak well-posedness for pure `L²(0, T; H)` forcing** (`h₀ = 0, h' = 0`). -/
theorem existsUnique_isWeakSolution_of_L2
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    (u₀ : V) (u₁ : H) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    ∃ u : ℝ → V, ∃ v : ℝ → H, ∃ aDual : ℝ → StrongDual ℝ V,
      IsWeakSolution ι aForm ρ T (ι.gelfandDual ∘ g) u₀ u₁ u v aDual ∧
      MemLp u ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖v s‖ ^ 2 + (α / 2) * ‖u s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
            (ρ * ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2)) ∧
      (∀ u' v' aDual',
        IsWeakSolution ι aForm ρ T (ι.gelfandDual ∘ g) u₀ u₁ u' v' aDual' →
        (∀ t ∈ Icc (0 : ℝ) T, u' t = u t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v' t = v t) ∧
        (aDual' =ᵐ[volume.restrict (Ioc 0 T)] aDual)) := by
  simpa only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero, norm_zero,
    zero_pow two_ne_zero, Function.comp_def] using
    existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense ha_symm hcoer u₀ u₁ hg 0
      (MemLp.zero (ε := StrongDual ℝ V))

/-- **Existence and uniqueness of backward adjoint weak solutions** for forcing
`f t = ι.gelfandDual (g t) + (hT - ∫ₜᵀ h')`, deduced from forward well-posedness via
`isBackwardWeakSolution_iff_timeReverse`. -/
theorem existsUnique_isBackwardWeakSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    (uT : V) (vT : H) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (hT_dual : StrongDual ℝ V) {h' : ℝ → StrongDual ℝ V}
    (hh' : MemLp h' 2 (volume.restrict (Ioc 0 T))) :
    ∃ p : ℝ → V, ∃ q : ℝ → H, ∃ bDual : ℝ → StrongDual ℝ V,
      IsBackwardWeakSolution ι aForm ρ T
        (fun t ↦ ι.gelfandDual (g t) + (hT_dual - ∫ s in t..T, h' s))
        uT vT p q bDual ∧
      MemLp p ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp q ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖q s‖ ^ 2 + (α / 2) * ‖p s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
            (ρ * ‖vT‖ ^ 2 + ‖uT‖ ^ 2 + ‖hT_dual‖ ^ 2 +
              (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2))) ∧
      (∀ p' q' bDual',
        IsBackwardWeakSolution ι aForm ρ T
          (fun t ↦ ι.gelfandDual (g t) + (hT_dual - ∫ s in t..T, h' s))
          uT vT p' q' bDual' →
        (∀ t ∈ Icc (0 : ℝ) T, p' t = p t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, q' t = q t) ∧
        (bDual' =ᵐ[volume.restrict (Ioc 0 T)] bDual)) := by
  let g_rev : ℝ → H := timeReverse T g
  let h'_rev : ℝ → StrongDual ℝ V := -timeReverse T h'
  obtain ⟨u_f, v_f, a_f, hsol_f, huf_top, hvf_top, hstab_f, -⟩ :=
    existsUnique_isWeakSolution hT hρ hα hlam hι_inj hι_dense (fun x y ↦ ha_symm x y)
      (fun x ↦ hcoer x) uT (-vT) (memLp_timeReverse_Ioc_iff.mpr hg) hT_dual
      (memLp_timeReverse_Ioc_iff.mpr hh').neg
  let p : ℝ → V := timeReverse T u_f
  let q : ℝ → H := -timeReverse T v_f
  let bDual : ℝ → StrongDual ℝ V := timeReverse T a_f
  have hrev_f :
      timeReverse T (fun t ↦ ι.gelfandDual (g t) + (hT_dual - ∫ s in t..T, h' s)) =
        fun t ↦ ι.gelfandDual (g_rev t) + (hT_dual + ∫ s in (0 : ℝ)..t, h'_rev s) := by
    ext t φ
    simp only [timeReverse_apply, g_rev, h'_rev, Pi.neg_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left, sub_zero]; abel
  have hsol : IsBackwardWeakSolution ι aForm ρ T
      (fun t ↦ ι.gelfandDual (g t) + (hT_dual - ∫ s in t..T, h' s)) uT vT p q bDual := by
    have ha_flip : aForm.flip = aForm := by ext x y; exact ha_symm y x
    rw [isBackwardWeakSolution_iff_timeReverse, hrev_f, ha_flip]
    simpa only [p, q, bDual, g_rev, h'_rev, timeReverse_timeReverse,
      neg_neg, show -(-timeReverse T v_f) = timeReverse T v_f from neg_neg _,
      show timeReverse T (-timeReverse T v_f) = -v_f by
        ext t; simp only [Pi.neg_apply, timeReverse_apply, sub_sub_cancel]] using hsol_f
  have hstab : ∀ s ∈ Icc (0 : ℝ) T, ρ * ‖q s‖ ^ 2 + (α / 2) * ‖p s‖ ^ 2 ≤
      energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T * (ρ * ‖vT‖ ^ 2 + ‖uT‖ ^ 2 + ‖hT_dual‖ ^ 2 +
        (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := fun s hs ↦ by
    have h1 := hstab_f (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show ‖q s‖ = ‖v_f (T - s)‖ by simp only [q, Pi.neg_apply, norm_neg, timeReverse_apply],
      show ‖p s‖ = ‖u_f (T - s)‖ by simp only [p, timeReverse_apply]]
    simpa only [aForm.opNorm_flip, h'_rev, Pi.neg_apply, norm_neg,
      integral_norm_sq_timeReverse T g, integral_norm_sq_timeReverse T h'] using h1
  refine ⟨p, q, bDual, hsol, memLp_timeReverse_Ioc_iff.mpr huf_top,
    (memLp_timeReverse_Ioc_iff.mpr hvf_top).neg, hstab, fun p' q' bDual' hsol' ↦ ?_⟩
  obtain ⟨hp_eq, -, hb_ae⟩ :=
    unique_isBackwardWeakSolution hT hρ hα hlam hι_inj ha_symm hcoer hsol' hsol
  refine ⟨hp_eq, fun t ht ↦ (ι.gelfandDual_injective hι_dense) ?_, hb_ae⟩
  rw [hsol'.2.2.2.2.1 t ht, hsol.2.2.2.2.1 t ht]
  congr 1; rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht.1) hb_ae)

/-- **Backward adjoint weak well-posedness for pure `L²(0, T; H)` forcing**. -/
theorem existsUnique_isBackwardWeakSolution_of_L2
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    (uT : V) (vT : H) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    ∃ p : ℝ → V, ∃ q : ℝ → H, ∃ bDual : ℝ → StrongDual ℝ V,
      IsBackwardWeakSolution ι aForm ρ T (ι.gelfandDual ∘ g) uT vT p q bDual ∧
      MemLp p ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp q ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖q s‖ ^ 2 + (α / 2) * ‖p s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
            (ρ * ‖vT‖ ^ 2 + ‖uT‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2)) ∧
      (∀ p' q' bDual',
        IsBackwardWeakSolution ι aForm ρ T (ι.gelfandDual ∘ g) uT vT p' q' bDual' →
        (∀ t ∈ Icc (0 : ℝ) T, p' t = p t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, q' t = q t) ∧
        (bDual' =ᵐ[volume.restrict (Ioc 0 T)] bDual)) := by
  simpa only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero, add_zero, norm_zero,
    zero_pow two_ne_zero, Function.comp_def] using
    existsUnique_isBackwardWeakSolution hT hρ hα hlam hι_inj hι_dense ha_symm hcoer uT vT hg 0
      (MemLp.zero (ε := StrongDual ℝ V))

/-- **Zero-boundary weak–weak integration-by-parts reciprocity** pairing a forward weak solution
`(u, v_u, aDual_u)` for `f_u(t) = ι*(g_u t) + h₀_u + ∫₀ᵗ h'_u` with a backward adjoint weak
solution `(p, v_p, bDual_p)` for `f_p(t) = ι*(g_p t) + hT_p - ∫ₜᵀ h'_p` (both with zero boundary
data), proved by passing to the limit from finite-dimensional Galerkin reciprocity under pure
standard Lean axioms. -/
theorem weak_weak_adjoint_reciprocity_zero
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {g_u : ℝ → H} (hg_u : MemLp g_u 2 (volume.restrict (Ioc 0 T)))
    (h₀_u : StrongDual ℝ V) {h'_u : ℝ → StrongDual ℝ V}
    (hh'_u : MemLp h'_u 2 (volume.restrict (Ioc 0 T)))
    {g_p : ℝ → H} (hg_p : MemLp g_p 2 (volume.restrict (Ioc 0 T)))
    (hT_p : StrongDual ℝ V) {h'_p : ℝ → StrongDual ℝ V}
    (hh'_p : MemLp h'_p 2 (volume.restrict (Ioc 0 T)))
    {u : ℝ → V} {v_u : ℝ → H} {aDual_u : ℝ → StrongDual ℝ V}
    {p : ℝ → V} {v_p : ℝ → H} {bDual_p : ℝ → StrongDual ℝ V}
    (hu : IsWeakSolution ι aForm ρ T
      (fun t ↦ ι.gelfandDual (g_u t) + (h₀_u + ∫ s in (0 : ℝ)..t, h'_u s)) 0 0 u v_u aDual_u)
    (hp : IsBackwardWeakSolution ι aForm ρ T
      (fun t ↦ ι.gelfandDual (g_p t) + (hT_p - ∫ s in t..T, h'_p s)) 0 0 p v_p bDual_p) :
    ∫ t in (0 : ℝ)..T, (ι.gelfandDual (g_u t) + (h₀_u + ∫ s in (0 : ℝ)..t, h'_u s)) (p t) =
      ∫ t in (0 : ℝ)..T, (ι.gelfandDual (g_p t) + (hT_p - ∫ s in t..T, h'_p s)) (u t) := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  let f_u : ℝ → StrongDual ℝ V :=
    fun t ↦ ι.gelfandDual (g_u t) + (h₀_u + ∫ s in (0 : ℝ)..t, h'_u s)
  let f_p : ℝ → StrongDual ℝ V :=
    fun t ↦ ι.gelfandDual (g_p t) + (hT_p - ∫ s in t..T, h'_p s)
  let g_rev : ℝ → H := timeReverse T g_p; let h'_rev : ℝ → StrongDual ℝ V := -timeReverse T h'_p
  have hf_p_rev : timeReverse T f_p =
      fun t ↦ ι.gelfandDual (g_rev t) + (hT_p + ∫ s in (0 : ℝ)..t, h'_rev s) := by
    ext t φ
    simp only [f_p, timeReverse_apply, g_rev, h'_rev, Pi.neg_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left, sub_zero]; abel
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq V
  let W : ℕ → Submodule ℝ V := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
  have hW_fin : ∀ n, FiniteDimensional ℝ (W n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
  have hW_d : ∀ m n, m ≤ n → d m ∈ W n := fun m n hmn ↦ Submodule.subset_span ⟨m, hmn, rfl⟩
  obtain ⟨fn_u, wn_u, wn'_u, wn''_u, unLp_u, vnLp_u, Ru_u, Rv_u, hfn_u_cont, hwn_u0, hwn'_u0,
      hwn_u_mem, hwn_u_d, hwn'_u_d, -, hwn_u_eq, hun_u_coe, hun_u_bd, hvn_u_bd,
      ⟨hfn_u_mem, hf_u_mem, hfn_u_lim⟩, hsub_u⟩ :=
    exists_galerkin_seq hT hρ hα hlam hι_inj hι_dense ha_symm hcoer hd_dense W hW_fin 0
      (fun n ↦ (W n).zero_mem) hW_d 0 hg_u h₀_u hh'_u
  obtain ⟨fn_q, wn_q, wn'_q, wn''_q, unLp_q, vnLp_q, Ru_q, Rv_q, hfn_q_cont, hwn_q0, hwn'_q0,
      hwn_q_mem, hwn_q_d, hwn'_q_d, -, hwn_q_eq, hun_q_coe, hun_q_bd, hvn_q_bd,
      ⟨hfn_q_mem, hf_q_mem, hfn_q_lim⟩, hsub_q⟩ :=
    exists_galerkin_seq hT hρ hα hlam hι_inj hι_dense ha_symm hcoer hd_dense W hW_fin 0
      (fun n ↦ (W n).zero_mem) hW_d 0 (memLp_timeReverse_Ioc_iff.mpr hg_p) hT_p
      (memLp_timeReverse_Ioc_iff.mpr hh'_p).neg
  obtain ⟨uLp, φ₁, hφ₁, -, hu_w₁⟩ := exists_weak_subseq_Lp_two hun_u_bd
  obtain ⟨vLp, φ₂, hφ₂, -, hv_w₂⟩ := exists_weak_subseq_Lp_two (fun k ↦ hvn_u_bd (φ₁ k))
  obtain ⟨qLp, φ₃, hφ₃, -, hq_w₃⟩ := exists_weak_subseq_Lp_two (fun k ↦ hun_q_bd (φ₁ (φ₂ k)))
  obtain ⟨wLp, φ₄, hφ₄, -, hw_w⟩ := exists_weak_subseq_Lp_two (fun k ↦ hvn_q_bd (φ₁ (φ₂ (φ₃ k))))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hu_w : Tendsto (fun k ↦ toWeakSpace ℝ _ (unLp_u (φ k))) atTop (𝓝 (toWeakSpace ℝ _ uLp)) :=
    hu_w₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have hv_w : Tendsto (fun k ↦ toWeakSpace ℝ _ (vnLp_u (φ k))) atTop (𝓝 (toWeakSpace ℝ _ vLp)) :=
    hv_w₂.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hq_w : Tendsto (fun k ↦ toWeakSpace ℝ _ (unLp_q (φ k))) atTop (𝓝 (toWeakSpace ℝ _ qLp)) :=
    hq_w₃.comp hφ₄.tendsto_atTop
  obtain ⟨u', _, _, hu', -, -, -, hu'_ae⟩ := hsub_u uLp vLp φ hφ hu_w hv_w
  obtain ⟨q', _, _, hq', -, -, -, hq'_ae⟩ := hsub_q qLp wLp φ hφ hq_w hw_w
  have hu_eq : (uLp : ℝ → V) =ᵐ[μ] u := by
    have h1 := (unique_isWeakSolution hT hρ hα hlam hι_inj ha_symm hcoer hu' hu).1
    filter_upwards [hu'_ae, ae_restrict_mem measurableSet_Ioc] with t ht htm
    rw [← ht, h1 t (Ioc_subset_Icc_self htm)]
  have hq_eq : (qLp : ℝ → V) =ᵐ[μ] timeReverse T p := by
    have hp_fwd := isBackwardWeakSolution_iff_timeReverse.mp hp
    have ha_flip : aForm.flip = aForm := by ext x y; exact ha_symm y x
    rw [ha_flip, neg_zero, hf_p_rev] at hp_fwd
    have h1 := (unique_isWeakSolution hT hρ hα hlam hι_inj ha_symm hcoer hq' hp_fwd).1
    filter_upwards [hq'_ae, ae_restrict_mem measurableSet_Ioc] with t ht htm
    rw [← ht, h1 t (Ioc_subset_Icc_self htm)]
  have hgal_rec : ∀ n,
      ∫ s in (0 : ℝ)..T, timeReverse T (fn_u n) s (wn_q n s) =
        ∫ t in (0 : ℝ)..T, timeReverse T (fn_q n) t (wn_u n t) := fun n ↦ by
    let pn : ℝ → V := fun t ↦ wn_q n (T - t); let pn' : ℝ → V := fun t ↦ -wn'_q n (T - t)
    let pn'' : ℝ → V := fun t ↦ wn''_q n (T - t)
    have hpn_d : ∀ t, HasDerivAt pn (pn' t) t := fun t ↦ by
      have h := (hwn_q_d n (T - t)).scomp t ((hasDerivAt_id t).const_sub T)
      simpa only [Function.comp_def, neg_one_smul] using h
    have hpn'_d : ∀ t, HasDerivAt pn' (pn'' t) t := fun t ↦ by
      have h := ((hwn'_q_d n (T - t)).scomp t ((hasDerivAt_id t).const_sub T)).neg
      simpa only [Pi.neg_def, Function.comp_def, neg_one_smul, neg_neg] using h
    have hd_Φ : ∀ t, HasDerivAt
        (fun s ↦ ρ * (⟪ι (wn'_u n s), ι (pn s)⟫_ℝ - ⟪ι (wn_u n s), ι (pn' s)⟫_ℝ))
        (fn_u n t (pn t) - fn_q n (T - t) (wn_u n t)) t := fun t ↦ by
      have h1 := HasDerivAt.inner ℝ (ι.hasFDerivAt.comp_hasDerivAt t (hwn'_u_d n t))
        (ι.hasFDerivAt.comp_hasDerivAt t (hpn_d t))
      have h2 := HasDerivAt.inner ℝ (ι.hasFDerivAt.comp_hasDerivAt t (hwn_u_d n t))
        (ι.hasFDerivAt.comp_hasDerivAt t (hpn'_d t))
      have heq1 := hwn_u_eq n t (pn t) (hwn_q_mem n (T - t)).1
      have heq2 := hwn_q_eq n (T - t) (wn_u n t) (hwn_u_mem n t).1
      have hsymm : aForm (wn_q n (T - t)) (wn_u n t) = aForm (wn_u n t) (pn t) := ha_symm _ _
      have hcomm : ⟪ι (wn_u n t), ι (pn'' t)⟫_ℝ = ⟪ι (wn''_q n (T - t)), ι (wn_u n t)⟫_ℝ :=
        real_inner_comm _ _
      have hd := (ρ • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.sub h1 h2)
      simp only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Pi.sub_apply] at hd
      exact hd.congr_deriv (by rw [hcomm]; linear_combination heq1 - heq2 + hsymm)
    have hc1 : Continuous (fun t ↦ fn_u n t (pn t)) :=
      (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
        ((hfn_u_cont n).prodMk (continuous_iff_continuousAt.mpr fun t ↦ (hpn_d t).continuousAt))
    have hc2 : Continuous (fun t ↦ fn_q n (T - t) (wn_u n t)) :=
      (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
        (((hfn_q_cont n).comp (continuous_const.sub continuous_id)).prodMk
          (continuous_iff_continuousAt.mpr fun t ↦ (hwn_u_d n t).continuousAt))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_Φ t)
      ((hc1.sub hc2).intervalIntegrable 0 T)
    have hιu'0 : ι (wn'_u n 0) = 0 :=
      norm_le_zero_iff.mp (by simpa only [norm_zero] using hwn'_u0 n)
    have hιq'0 : ι (wn'_q n 0) = 0 :=
      norm_le_zero_iff.mp (by simpa only [norm_zero] using hwn'_q0 n)
    have hΦ0 : ρ * (⟪ι (wn'_u n 0), ι (pn 0)⟫_ℝ - ⟪ι (wn_u n 0), ι (pn' 0)⟫_ℝ) = 0 := by
      simp [hwn_u0 n, hιu'0]
    have hΦT : ρ * (⟪ι (wn'_u n T), ι (pn T)⟫_ℝ - ⟪ι (wn_u n T), ι (pn' T)⟫_ℝ) = 0 := by
      simp [pn, pn', hwn_q0 n, hιq'0]
    rw [hΦT, hΦ0, sub_zero, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 T)
      (hc2.intervalIntegrable 0 T)] at hftc
    have hsub_L : ∫ s in (0 : ℝ)..T, timeReverse T (fn_u n) s (wn_q n s) =
        ∫ t in (0 : ℝ)..T, fn_u n t (pn t) := by
      simpa only [timeReverse_apply, pn, sub_sub_cancel, sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun t ↦ fn_u n t (wn_q n (T - t))) T
          (a := 0) (b := T)
    rw [hsub_L]; exact sub_eq_zero.mp hftc
  have hLHS_lim := tendsto_integral_dual_apply_strong_weak
    ((tendsto_toLp_timeReverse hT.le hfn_u_mem hf_u_mem hfn_u_lim).comp hφ.tendsto_atTop)
    hq_w (fun k ↦ hun_q_bd (φ k))
  have hRHS_lim := tendsto_integral_dual_apply_strong_weak
    ((tendsto_toLp_timeReverse hT.le hfn_q_mem hf_q_mem hfn_q_lim).comp hφ.tendsto_atTop)
    hu_w (fun k ↦ hun_u_bd (φ k))
  have hpair_eq {F : ℝ → StrongDual ℝ V} (hF : MemLp F 2 μ) {X : Lp V 2 μ} {x : ℝ → V}
      (hx : (X : ℝ → V) =ᵐ[μ] x) :
      (∫ t, (hF.toLp F) t (X t) ∂μ) = ∫ t in (0 : ℝ)..T, F t (x t) := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_congr_ae (hF.coeFn_toLp.mp (hx.mono fun _ h2 h1 ↦ by dsimp only; rw [h1, h2]))
  have hlim_eq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [hpair_eq (memLp_timeReverse_Ioc_iff.mpr (hfn_q_mem (φ k))) (hun_u_coe (φ k)),
      hpair_eq (memLp_timeReverse_Ioc_iff.mpr (hfn_u_mem (φ k))) (hun_q_coe (φ k)),
      hgal_rec (φ k)])
  rw [hpair_eq (memLp_timeReverse_Ioc_iff.mpr hf_u_mem) hq_eq,
    hpair_eq (memLp_timeReverse_Ioc_iff.mpr hf_q_mem) hu_eq] at hlim_eq
  have hL : ∫ s in (0 : ℝ)..T, timeReverse T f_u s (timeReverse T p s) =
      ∫ t in (0 : ℝ)..T, f_u t (p t) := by
    simpa only [timeReverse_apply, sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun t ↦ f_u t (p t)) T (a := 0) (b := T)
  have hR : ∫ t in (0 : ℝ)..T,
        timeReverse T (fun s ↦ ι.gelfandDual (g_rev s) + (hT_p + ∫ r in (0 : ℝ)..s, h'_rev r)) t
          (u t) = ∫ t in (0 : ℝ)..T, f_p t (u t) := by
    rw [← hf_p_rev, timeReverse_timeReverse]
  rw [← hL, ← hR]; exact hlim_eq

end WeakWellPosedness

/-! ### Part 3: Strong $W(0, T)$ well-posedness via time integration -/

section StrongWellPosedness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [UniformConvexSpace V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [UniformConvexSpace V] [SeparableSpace V] [CompleteSpace H] in
private lemma integrate_weak_variational_eq
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T : ℝ}
    {f bDual : ℝ → StrongDual ℝ V} {v : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hb : MemLp bDual 2 (volume.restrict (Ioc 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hpde : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : V, ρ * bDual s φ + aForm (v s) φ = f s φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (φ : V) :
    ρ * (∫ s in (0 : ℝ)..t, bDual s) φ + aForm (∫ s in (0 : ℝ)..t, v s) φ =
      (∫ s in (0 : ℝ)..t, f s) φ := by
  have hint_eq : ∫ s in (0 : ℝ)..t, (ρ * bDual s φ + aForm (v s) φ) =
      ∫ s in (0 : ℝ)..t, f s φ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      hpde).mono fun _ h ↦ h φ)
  have hi_b : IntervalIntegrable (fun s ↦ bDual s φ) volume 0 t :=
    intervalIntegrable_of_memLp_Ioc ht
      ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).comp_memLp' hb)
  have hi_v : IntervalIntegrable (fun s ↦ aForm (v s) φ) volume 0 t :=
    intervalIntegrable_of_memLp_Ioc ht ((aForm.flip φ).comp_memLp' hv)
  have hb_comm : (∫ s in (0 : ℝ)..t, bDual s) φ = ∫ s in (0 : ℝ)..t, bDual s φ :=
    ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc ht hb)).symm
  have hv_comm : aForm (∫ s in (0 : ℝ)..t, v s) φ = ∫ s in (0 : ℝ)..t, aForm (v s) φ :=
    ((aForm.flip φ).intervalIntegral_comp_comm (intervalIntegrable_of_memLp_Ioc ht hv)).symm
  have hf_comm : (∫ s in (0 : ℝ)..t, f s) φ = ∫ s in (0 : ℝ)..t, f s φ :=
    ((ContinuousLinearMap.apply ℝ ℝ φ : StrongDual ℝ V →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioc ht hf)).symm
  rw [hb_comm, hv_comm, hf_comm, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi_b.const_mul ρ) hi_v]
  exact hint_eq

/-- **Strong $W(0, T)$ well-posedness under first-order compatibility**: given `u₀ u₁ : V`,
compatible `hw₀ : ∃ w₀ : H, ∀ φ : V, aForm u₀ φ = ⟪w₀, ι φ⟫_ℝ`, `g₀ : H`, and `g' ∈ L²(0, T; H)`,
there exists a unique strong solution `(u, v, aH)` for `g t = g₀ + ∫₀ᵗ g'`, obtained by
integrating `existsUnique_isWeakSolution_of_L2` in time, with `v ∈ L^∞(0, T; V)`,
`aH ∈ L^∞(0, T; H)`, and an explicit `W(0, T)` stability bound. -/
theorem existsUnique_isStrongSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    (u₀ u₁ : V) (hw₀ : ∃ w₀ : H, ∀ φ : V, aForm u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    (g₀ : H) {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    ∃ u v : ℝ → V, ∃ aH : ℝ → H,
      IsStrongSolution ι aForm ρ T (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u v aH ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp aH ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ w₀ : H, (∀ φ : V, aForm u₀ φ = ⟪w₀, ι φ⟫_ℝ) → ∀ s ∈ Icc (0 : ℝ) T,
        ρ * ‖aH s‖ ^ 2 + (α / 2) * ‖v s‖ ^ 2 ≤
          energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
            (ρ * ‖ρ⁻¹ • (g₀ - w₀)‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)) ∧
      (∀ u' v' aH',
        IsStrongSolution ι aForm ρ T (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u' v' aH' →
        (∀ t ∈ Icc (0 : ℝ) T, u' t = u t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v' t = v t) ∧
        (aH' =ᵐ[volume.restrict (Ioc 0 T)] aH)) := by
  obtain ⟨w₀, hw₀_eq⟩ := hw₀
  let v₁ : H := ρ⁻¹ • (g₀ - w₀)
  obtain ⟨v, aH, bDual, hweak, hv_top, haH_top, hstab_v, -⟩ :=
    existsUnique_isWeakSolution_of_L2 hT hρ hα hlam hι_inj hι_dense ha_symm hcoer u₁ v₁ hg'
  let u : ℝ → V := fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, v s
  have hpde_pt : ∀ t ∈ Icc (0 : ℝ) T, ∀ φ : V,
      ρ * ⟪aH t, ι φ⟫_ℝ + aForm (u t) φ =
        ⟪g₀ + ∫ s in (0 : ℝ)..t, g' s, ι φ⟫_ℝ := fun t ht φ ↦ by
    have hfg' : MemLp (fun s ↦ ι.gelfandDual (g' s)) 2 (volume.restrict (Ioc 0 T)) :=
      ι.gelfandDual.comp_memLp' hg'
    have hint := integrate_weak_variational_eq hfg' hweak.2.2.1 hweak.1 hweak.2.2.2.2.2 ht φ
    have hcomm_g' :
        (∫ s in (0 : ℝ)..t, ι.gelfandDual (g' s)) φ = ⟪∫ s in (0 : ℝ)..t, g' s, ι φ⟫_ℝ :=
      (congrArg (fun f : StrongDual ℝ V ↦ f φ)
        (ι.gelfandDual.intervalIntegral_comp_comm
          (intervalIntegrable_of_memLp_Ioc ht hg'))).trans
        (ContinuousLinearMap.gelfandDual_apply ι _ φ)
    have h_bd := congr($(hweak.2.2.2.2.1 t ht) φ)
    simp only [ContinuousLinearMap.gelfandDual_apply, add_apply] at h_bd
    have hv1_eq : ρ * ⟪v₁, ι φ⟫_ℝ = ⟪g₀, ι φ⟫_ℝ - ⟪w₀, ι φ⟫_ℝ := by
      simp only [v₁, real_inner_smul_left, inner_sub_left]
      rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    have ha_u : aForm (u t) φ = ⟪w₀, ι φ⟫_ℝ + aForm (∫ s in (0 : ℝ)..t, v s) φ := by
      simp only [u, map_add, add_apply, hw₀_eq φ]
    rw [hcomm_g'] at hint; rw [ha_u, h_bd, inner_add_left]; linarith [hv1_eq]
  have hsol : IsStrongSolution ι aForm ρ T
      (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u v aH :=
    ⟨hweak.1, hweak.2.1, fun _ _ ↦ rfl, hweak.2.2.2.1,
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht φ ↦ hpde_pt t (Ioc_subset_Icc_self ht) φ⟩
  refine ⟨u, v, aH, hsol, hv_top, haH_top, fun w₀' hw₀'_eq s hs ↦ ?_, fun _ _ _ hsol' ↦
    unique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha_symm hcoer hsol' hsol⟩
  have hw₀'_eq_w₀ : w₀' = w₀ := sub_eq_zero.mp (hι_dense.eq_zero_of_inner_left ℝ fun φ ↦ by
    rw [inner_sub_left, ← hw₀'_eq φ, ← hw₀_eq φ, sub_self])
  rw [hw₀'_eq_w₀]; exact hstab_v s hs

/-- **Automatic `W(0, T)` `L^∞` regularity and stability bound** for any strong solution with
compatible initial data and `H¹(0, T; H)` forcing `g t = g₀ + ∫₀ᵗ g'`. -/
theorem energy_bound_of_isStrongSolution
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {ρ T α lam : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {u₀ u₁ : V} {w₀ : H} (hw₀ : ∀ φ : V, aForm u₀ φ = ⟪w₀, ι φ⟫_ℝ)
    {g₀ : H} {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    {u v : ℝ → V} {aH : ℝ → H}
    (hsol : IsStrongSolution ι aForm ρ T (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u v aH) :
    MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
    MemLp aH ∞ (volume.restrict (Ioc 0 T)) ∧
    (∀ s ∈ Icc (0 : ℝ) T, (α / 2) * ‖v s‖ ^ 2 ≤
      energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
        (ρ * ‖ρ⁻¹ • (g₀ - w₀)‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)) ∧
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), ρ * ‖aH s‖ ^ 2 + (α / 2) * ‖v s‖ ^ 2 ≤
      energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
        (ρ * ‖ρ⁻¹ • (g₀ - w₀)‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)) := by
  obtain ⟨_, v', aH', _, hv'_top, haH'_top, hstab, huniq⟩ :=
    existsUnique_isStrongSolution hT hρ hα hlam hι_inj hι_dense ha_symm hcoer u₀ u₁ ⟨w₀, hw₀⟩ g₀ hg'
  obtain ⟨-, hv_eq, haH_ae⟩ := huniq u v aH hsol
  refine ⟨hv'_top.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (hv_eq t (Ioc_subset_Icc_self ht)).symm),
    haH'_top.ae_eq haH_ae.symm, fun s hs ↦ ?_, ?_⟩
  · have hnn : 0 ≤ ρ * ‖aH' s‖ ^ 2 := by positivity
    rw [hv_eq s hs]; linarith [hstab w₀ hw₀ s hs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, haH_ae] with s hs has
    rw [has, hv_eq s (Ioc_subset_Icc_self hs)]; exact hstab w₀ hw₀ s (Ioc_subset_Icc_self hs)

end StrongWellPosedness

/-! ### Part 4: Pure standard-axiom 1D witness -/

section Witness

/-- **1D positive witness for `existsUnique_isStrongSolution`** on `V = H = ℝ`, `ι = id`,
`aForm = mul`, `ρ = 1`, `T = 1`, zero initial data, and unit forcing `g ≡ 1`. -/
theorem existsUnique_isStrongSolution_oneDim :
    ∃ u v aH : ℝ → ℝ,
      IsStrongSolution (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) 1 1
        (fun t ↦ (1 : ℝ) + ∫ _s in (0 : ℝ)..t, (0 : ℝ)) 0 0 u v aH ∧
      MemLp v ∞ (volume.restrict (Ioc 0 1)) ∧ MemLp aH ∞ (volume.restrict (Ioc 0 1)) := by
  obtain ⟨u, v, aH, hsol, hv_top, haH_top, -, -⟩ := existsUnique_isStrongSolution
    (ι := ContinuousLinearMap.id ℝ ℝ) (aForm := ContinuousLinearMap.mul ℝ ℝ)
    (T := 1) (ρ := 1) (α := 1) (lam := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl
    Function.injective_id denseRange_id mul_comm (fun x ↦ by
      dsimp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply]
      rw [Real.norm_eq_abs, sq_abs, sq]; linarith)
    0 0 ⟨0, fun _ ↦ by simp only [map_zero, zero_apply, inner_zero_left]⟩
    1 (MemLp.zero (ε := ℝ))
  exact ⟨u, v, aH, hsol, hv_top, haH_top⟩

end Witness

end SecondOrderHyperbolic
