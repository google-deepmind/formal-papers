/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.L2Form
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Pointwise Measurable Representatives of `L²` Differential Forms

On a compact oriented smooth Riemannian manifold `(M, g, o)` of dimension `m = k + l`, every
Hilbert-space element `w : TauCeti.HodgeL2 o hkl` admits an almost-everywhere-defined pointwise
section `DifferentialForm.hodgeL2SectionRep o hkl w : TauCeti.RoughForm I M ℝ k` obtained as the
pointwise limit of a geometrically convergent smooth approximating sequence.

## Main declarations

* `DifferentialForm.hodgeL2SectionRep`, `DifferentialForm.tendsto_hodgeL2SectionRep_ae`,
  `DifferentialForm.hodgeL2SectionRep_ae_eq_of_tendsto`,
  `DifferentialForm.hodgeL2SectionRep_ae_eq_of_eq_inner`.
* `DifferentialForm.aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep`,
  `DifferentialForm.integrable_fiberEuclidNorm_hodgeL2SectionRep`,
  `DifferentialForm.integrable_fiberEuclidNorm_sq_hodgeL2SectionRep`,
  `DifferentialForm.integrable_massNorm_hodgeL2SectionRep`.
* `DifferentialForm.inner_hodgeL2_toH`, `DifferentialForm.inner_toHodgeL2_left`,
  `DifferentialForm.continuousFormHodgePairing_eq_integral_hodgeL2SectionRep`,
  `DifferentialForm.norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep`.
* `DifferentialForm.hodgeL2SectionRep_zero`, `DifferentialForm.hodgeL2SectionRep_toH`,
  `DifferentialForm.hodgeL2SectionRep_toHodgeL2`, `DifferentialForm.hodgeL2SectionRep_add`,
  `DifferentialForm.hodgeL2SectionRep_smul`, `DifferentialForm.hodgeL2SectionRep_hodgeStarL2`.
* `DifferentialForm.l1Norm`, `DifferentialForm.l1Norm_def`, `DifferentialForm.l1MassNorm`,
  `DifferentialForm.l1MassNorm_def`, `DifferentialForm.l1Norm_nonneg`,
  `DifferentialForm.l1MassNorm_nonneg`, `DifferentialForm.l1Norm_zero`,
  `DifferentialForm.l1MassNorm_zero`, `DifferentialForm.l1Norm_le_l1MassNorm`,
  `DifferentialForm.l1MassNorm_le_sqrt_choose_mul_l1Norm`,
  `DifferentialForm.l1Norm_le_sqrt_measure_mul_norm`,
  `DifferentialForm.abs_continuousFormHodgePairing_le_l1MassNorm`.
* `DifferentialForm.exists_roughForm_mem_cone_ae_eq_iff`,
  `DifferentialForm.hodgeL2SectionRep_toHodgeL2_mem_cone_ae`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace DifferentialForm

section Helpers

private lemma integral_mul_le_sqrt_mul_sqrt {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {f g : M → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ)
    (hg : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set F : ℝ := ∫ x, f x ^ 2 ∂μ
  set G : ℝ := ∫ x, g x ^ 2 ∂μ
  set P : ℝ := ∫ x, f x * g x ∂μ
  have hF_nn : 0 ≤ F := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * G - 2 * t * P + F := by
    have hpt (x : M) : 0 ≤ t ^ 2 * g x ^ 2 - 2 * t * (f x * g x) + f x ^ 2 := by
      nlinarith [sq_nonneg (f x - t * g x)]
    have hi : Integrable (fun x ↦ t ^ 2 * g x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hg.const_mul _).sub (hfg.const_mul _)
    have heq : ∫ x, (t ^ 2 * g x ^ 2 - 2 * t * (f x * g x) + f x ^ 2) ∂μ =
        t ^ 2 * G - 2 * t * P + F := by
      rw [integral_add hi hf, integral_sub (hg.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← heq]
    exact integral_nonneg hpt
  have hsq : P ^ 2 ≤ F * G := by
    rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
    · have hP0 : P = 0 := by
        by_contra hne
        have ht := hquad ((F + 1) / (2 * P))
        rw [← hG0, mul_zero, zero_sub] at ht
        have hdiv : 2 * ((F + 1) / (2 * P)) * P = F + 1 := by field_simp
        linarith
      rw [hP0, ← hG0]; norm_num
    · have ht := hquad (P / G)
      have hcalc : (P / G) ^ 2 * G - 2 * (P / G) * P + F = F - P ^ 2 / G := by
        field_simp; ring
      rw [hcalc] at ht
      exact (div_le_iff₀ hG_pos).mp (by linarith)
  rw [← Real.sqrt_sq (abs_nonneg P), ← Real.sqrt_mul hF_nn, sq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma integrable_mul_of_sq {M : Type*} [MeasurableSpace M] (μ : Measure M) {f g : M → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hf2.add hg2).mono' (hfm.mul hgm) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
  nlinarith [sq_nonneg (f x - g x)]

private lemma integrable_of_integrable_sq {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] {f : M → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hfm : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hfm (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (hf0 x)]
  nlinarith [sq_nonneg (f x - 1)]

private lemma integral_le_sqrt_measure_mul_sqrt_sq {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] {f : M → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hle := integral_mul_le_sqrt_mul_sqrt μ (f := f) (g := fun _ ↦ (1 : ℝ)) hf2
    (integrable_const _) (by simpa only [mul_one] using hf)
  rw [show (fun x ↦ f x * (1 : ℝ)) = f from funext fun _ ↦ mul_one _,
    abs_of_nonneg (integral_nonneg hf0)] at hle
  simpa [integral_const, smul_eq_mul, mul_comm] using hle

private lemma contRiem {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

private lemma borel_bs (M : Type*) [t : TopologicalSpace M] :
    @BorelSpace M t (borel M) := @BorelSpace.mk M t (borel M) rfl

section SmoothFormSub

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

private lemma smoothForm_sub_apply (α β : TauCeti.SmoothForm I M ℝ k) (x : M) :
    (α - β).val x = α.val x - β.val x := by
  rw [← ContinuousForm.ofSmoothForm_apply, map_sub, ContinuousForm.sub_apply,
    ContinuousForm.ofSmoothForm_apply, ContinuousForm.ofSmoothForm_apply]

end SmoothFormSub

section FiberSummable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

private lemma exists_tendsto_of_summable_fiberEuclidNorm
    {β : ℕ → TauCeti.SmoothForm I M ℝ k} {x : M}
    (hx : Summable (fun n ↦ fiberEuclidNorm (TangentSpace I x) ((β (n + 1) - β n).val x))) :
    ∃ L : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, Tendsto (fun n ↦ (β n).val x) atTop (𝓝 L) := by
  have hnorm : Summable (fun n ↦ ‖(β (n + 1)).val x - (β n).val x‖) :=
    hx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [← smoothForm_sub_apply]
      exact opNorm_le_fiberEuclidNorm _
  have hsum : Summable (fun n ↦ (β (n + 1)).val x - (β n).val x) := hnorm.of_norm
  refine ⟨(β 0).val x + ∑' n : ℕ, ((β (n + 1)).val x - (β n).val x), ?_⟩
  have ht := hsum.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((β (n + 1)).val x - (β n).val x)) =
      fun N ↦ (β N).val x - (β 0).val x :=
          funext fun N ↦ Finset.sum_range_sub (fun n ↦ (β n).val x) N
  rw [heq] at ht
  simpa using (tendsto_const_nhds (x := (β 0).val x)).add ht

end FiberSummable

section ApproxHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ} [NeZero m]

private lemma exists_smoothApprox (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) (n : ℕ) :
    ∃ α : TauCeti.SmoothForm I M ℝ k, ‖TauCeti.toH o hkl α - w‖ < (2 : ℝ)⁻¹ ^ (n + 2) := by
  obtain ⟨α, hα⟩ := Metric.denseRange_iff.mp (TauCeti.denseRange_toH o hkl) w
    ((2 : ℝ)⁻¹ ^ (n + 2)) (by positivity)
  exact ⟨α, by simpa only [dist_eq_norm, norm_sub_rev] using hα⟩

private noncomputable def smoothApproxSeq (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) : ℕ → TauCeti.SmoothForm I M ℝ k :=
  fun n ↦ Classical.choose (exists_smoothApprox o hkl w n)

private lemma norm_toH_smoothApproxSeq_sub_lt (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) (n : ℕ) :
    ‖TauCeti.toH o hkl (smoothApproxSeq o hkl w n) - w‖ < (2 : ℝ)⁻¹ ^ (n + 2) :=
  Classical.choose_spec (exists_smoothApprox o hkl w n)

private lemma summable_norm_toH_smoothApproxSeq_sub (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    Summable (fun n ↦ ‖TauCeti.toH o hkl (smoothApproxSeq o hkl w n) - w‖) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
      (add_left_injective 2)
  exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ (norm_toH_smoothApproxSeq_sub_lt o hkl w n).le

private lemma tendsto_toH_smoothApproxSeq (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    Tendsto (fun n ↦ TauCeti.toH o hkl (smoothApproxSeq o hkl w n)) atTop (𝓝 w) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    ((summable_norm_toH_smoothApproxSeq_sub o hkl w).tendsto_atTop_zero)

end ApproxHelpers

end Helpers

section Representative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ} [NeZero m]

/-- Pointwise representative `TauCeti.RoughForm I M ℝ k` of an `L²` differential form
`w : TauCeti.HodgeL2 o hkl`, defined as the almost-everywhere pointwise limit of a geometrically
convergent smooth approximating sequence (and `0` on the remaining null set). -/
def hodgeL2SectionRep (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : TauCeti.RoughForm I M ℝ k := by
  classical
  exact fun x ↦
    if h : ∃ L, Tendsto (fun n ↦ (smoothApproxSeq o hkl w n).val x) atTop (𝓝 L) then
      Classical.choose h
    else 0

section BorelCore

variable [hR : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [mM : MeasurableSpace M] [hB : BorelSpace M]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] mM hB in
private lemma continuous_fiberEuclidNorm_smooth (α : TauCeti.SmoothForm I M ℝ k) :
    Continuous (fun x ↦ fiberEuclidNorm (TangentSpace I x) (α.val x)) := by
  simpa only [ContinuousForm.ofSmoothForm_apply] using
    ContinuousForm.continuous_fiberEuclidNorm (ContinuousForm.ofSmoothForm α)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma integrable_continuous_riemannian {f : M → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.riemannianVolume I M) := by
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_toH_sq_eq_integral_riem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : TauCeti.SmoothForm I M ℝ k) :
    ‖TauCeti.toH o hkl α‖ ^ 2 =
      ∫ x, fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2 ∂TauCeti.riemannianVolume I M := by
  rw [TauCeti.norm_toH_sq, TauCeti.hodgeInner_def]
  have hcont : Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2) :=
    (continuous_fiberEuclidNorm_smooth α).pow 2
  rw [← integral_manifoldMeasure_eq_riemannianVolume,
    ← integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure o hcont]
  congr 1; funext x; rw [fiberEuclidNorm_sq]

private lemma integral_fiberEuclidNorm_le_sqrt_measure_mul_norm_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    ∫ x, fiberEuclidNorm (TangentSpace I x) (α.val x) ∂TauCeti.riemannianVolume I M ≤
      Real.sqrt ((TauCeti.riemannianVolume I M).real Set.univ) * ‖TauCeti.toH o hkl α‖ := by
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
  have hcont := continuous_fiberEuclidNorm_smooth α
  have hle := integral_le_sqrt_measure_mul_sqrt_sq (TauCeti.riemannianVolume I M)
    (integrable_continuous_riemannian hcont) (integrable_continuous_riemannian (hcont.pow 2))
    fun _ ↦ fiberEuclidNorm_nonneg _
  rwa [← norm_toH_sq_eq_integral_riem o hkl α, Real.sqrt_sq (norm_nonneg _)] at hle

private lemma ae_summable_fiberEuclidNorm_of_summable_norm_toH_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {γ : ℕ → TauCeti.SmoothForm I M ℝ k}
    (hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (γ n)‖)) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      Summable (fun n ↦ fiberEuclidNorm (TangentSpace I x) ((γ n).val x)) := by
  let μ := TauCeti.riemannianVolume I M
  let C : ℝ := Real.sqrt (μ.real Set.univ)
  let f : ℕ → M → ℝ := fun n x ↦ fiberEuclidNorm (TangentSpace I x) ((γ n).val x)
  have hf_cont (n : ℕ) : Continuous (f n) := continuous_fiberEuclidNorm_smooth (γ n)
  have hf_int (n : ℕ) : Integrable (f n) μ := integrable_continuous_riemannian (hf_cont n)
  have hsum_int : Summable (fun n ↦ ∫ x, f n x ∂μ) :=
    (hsum.mul_left C).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ fiberEuclidNorm_nonneg _)
      (fun n ↦ integral_fiberEuclidNorm_le_sqrt_measure_mul_norm_riem o hkl (γ n))
  have hlt_top : ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal (f n x)) ∂μ < ⊤ := by
    have hts : ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal (f n x)) ∂μ =
        ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ :=
      lintegral_tsum (f := fun n x ↦ ENNReal.ofReal (f n x)) fun n ↦
        (ENNReal.continuous_ofReal.comp (hf_cont n)).measurable.aemeasurable
    rw [hts]
    have heq : (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) =
        ∑' n : ℕ, ENNReal.ofReal (∫ x, f n x ∂μ) := by
      congr 1; funext n
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int n)
        (Eventually.of_forall fun _ ↦ fiberEuclidNorm_nonneg _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦
      fiberEuclidNorm_nonneg _) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂μ, (∑' n : ℕ, ENNReal.ofReal (f n x)) < ⊤ :=
    ae_lt_top (Measurable.tsum fun n ↦
      (ENNReal.continuous_ofReal.comp (hf_cont n)).measurable) hlt_top.ne
  filter_upwards [hae_lt] with x hx
  set S : ℝ := (∑' n : ℕ, ENNReal.ofReal (f n x)).toReal
  have hS : ENNReal.ofReal S = ∑' n : ℕ, ENNReal.ofReal (f n x) := ENNReal.ofReal_toReal hx.ne
  refine summable_of_sum_range_le (c := S) (fun _ ↦ fiberEuclidNorm_nonneg _) fun N ↦ ?_
  have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.range N, f n x) ≤ ENNReal.ofReal S := by
    rw [hS, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ fiberEuclidNorm_nonneg _)]
    exact sum_le_tsum (f := fun n ↦ ENNReal.ofReal (f n x)) (Finset.range N)
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn

private lemma tendsto_smoothApproxSeq_ae_riem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      Tendsto (fun n ↦ (smoothApproxSeq o hkl w n).val x) atTop
        (𝓝 (hodgeL2SectionRep o hkl w x)) := by
  have hsum_diff : Summable (fun n ↦
      ‖TauCeti.toH o hkl (smoothApproxSeq o hkl w (n + 1) - smoothApproxSeq o hkl w n)‖) := by
    have hsw := summable_norm_toH_smoothApproxSeq_sub o hkl w
    refine ((hsw.comp_injective Nat.succ_injective).add hsw).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_sub, show TauCeti.toH o hkl (smoothApproxSeq o hkl w (n + 1)) -
        TauCeti.toH o hkl (smoothApproxSeq o hkl w n) =
      (TauCeti.toH o hkl (smoothApproxSeq o hkl w (n + 1)) - w) -
        (TauCeti.toH o hkl (smoothApproxSeq o hkl w n) - w) by abel]
    exact norm_sub_le _ _
  filter_upwards [ae_summable_fiberEuclidNorm_of_summable_norm_toH_riem o hkl hsum_diff]
    with x hx
  have hex := exists_tendsto_of_summable_fiberEuclidNorm hx
  rw [hodgeL2SectionRep]
  split_ifs with h_pos
  · exact Classical.choose_spec h_pos
  · exact absurd hex h_pos

private lemma hodgeL2SectionRep_ae_eq_of_tendsto_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl)
    {s : TauCeti.RoughForm I M ℝ k} {β : ℕ → TauCeti.SmoothForm I M ℝ k}
    (hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (β n) - w‖))
    (hlim : ∀ᵐ x ∂TauCeti.riemannianVolume I M, Tendsto (fun n ↦ (β n).val x) atTop (𝓝 (s x))) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M, s x = hodgeL2SectionRep o hkl w x := by
  let α := smoothApproxSeq o hkl w
  have hsum_diff : Summable (fun n ↦ ‖TauCeti.toH o hkl (β n - α n)‖) := by
    refine (hsum.add (summable_norm_toH_smoothApproxSeq_sub o hkl w)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_sub, show TauCeti.toH o hkl (β n) - TauCeti.toH o hkl (α n) =
      (TauCeti.toH o hkl (β n) - w) - (TauCeti.toH o hkl (α n) - w) by abel]
    exact norm_sub_le _ _
  have hae_sum := ae_summable_fiberEuclidNorm_of_summable_norm_toH_riem o hkl hsum_diff
  filter_upwards [hae_sum, hlim, tendsto_smoothApproxSeq_ae_riem o hkl w]
    with x hx_sum hx_β hx_α
  have hdiff0 : Tendsto (fun n ↦ (β n).val x - (α n).val x) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hx_sum.tendsto_atTop_zero
    rw [sub_zero, ← smoothForm_sub_apply]
    exact opNorm_le_fiberEuclidNorm ((β n - α n).val x)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hx_β.sub hx_α) hdiff0)

private lemma aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    AEStronglyMeasurable
      (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x))
      (TauCeti.riemannianVolume I M) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x ↦ fiberEuclidNorm (TangentSpace I x) ((smoothApproxSeq o hkl w n).val x))
    (fun n ↦ (continuous_fiberEuclidNorm_smooth (smoothApproxSeq o hkl w n)).aestronglyMeasurable)
    ?_
  filter_upwards [tendsto_smoothApproxSeq_ae_riem o hkl w] with x hx
  exact (continuous_fiberEuclidNorm_map (V := TangentSpace I x)).continuousAt.tendsto.comp hx

private lemma aestronglyMeasurable_fiberEuclidNorm_sub_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) (n : ℕ) :
    AEStronglyMeasurable
      (fun x ↦ fiberEuclidNorm (TangentSpace I x)
        (hodgeL2SectionRep o hkl w x - (smoothApproxSeq o hkl w n).val x))
      (TauCeti.riemannianVolume I M) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun j x ↦ fiberEuclidNorm (TangentSpace I x)
      ((smoothApproxSeq o hkl w j).val x - (smoothApproxSeq o hkl w n).val x))
    (fun j ↦ ?_) ?_
  · have hcont : Continuous (fun x ↦ fiberEuclidNorm (TangentSpace I x)
        ((smoothApproxSeq o hkl w j).val x - (smoothApproxSeq o hkl w n).val x)) := by
      simpa only [smoothForm_sub_apply] using
        continuous_fiberEuclidNorm_smooth (smoothApproxSeq o hkl w j - smoothApproxSeq o hkl w n)
    exact hcont.aestronglyMeasurable
  · filter_upwards [tendsto_smoothApproxSeq_ae_riem o hkl w] with x hx
    have hsub : Tendsto (fun j ↦ (smoothApproxSeq o hkl w j).val x -
        (smoothApproxSeq o hkl w n).val x) atTop
        (𝓝 (hodgeL2SectionRep o hkl w x - (smoothApproxSeq o hkl w n).val x)) :=
      hx.sub tendsto_const_nhds
    exact (continuous_fiberEuclidNorm_map (V := TangentSpace I x)).continuousAt.tendsto.comp hsub

private lemma integral_fiberEuclidNorm_sub_sq_le_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) (n : ℕ) :
    Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x)
        (hodgeL2SectionRep o hkl w x - (smoothApproxSeq o hkl w n).val x) ^ 2)
      (TauCeti.riemannianVolume I M) ∧
    ∫ x, fiberEuclidNorm (TangentSpace I x)
          (hodgeL2SectionRep o hkl w x - (smoothApproxSeq o hkl w n).val x) ^ 2
        ∂TauCeti.riemannianVolume I M ≤
      ‖w - TauCeti.toH o hkl (smoothApproxSeq o hkl w n)‖ ^ 2 := by
  let μ := TauCeti.riemannianVolume I M
  let α := smoothApproxSeq o hkl w
  let L : M → ℝ := fun x ↦ fiberEuclidNorm (TangentSpace I x)
    (hodgeL2SectionRep o hkl w x - (α n).val x) ^ 2
  let g : ℕ → M → ℝ := fun j x ↦ fiberEuclidNorm (TangentSpace I x) ((α j - α n).val x) ^ 2
  have hg_cont (j : ℕ) : Continuous (g j) := (continuous_fiberEuclidNorm_smooth (α j - α n)).pow 2
  have hg_int (j : ℕ) : Integrable (g j) μ := integrable_continuous_riemannian (hg_cont j)
  have hlim_ae : ∀ᵐ x ∂μ,
      Filter.liminf (fun j ↦ ENNReal.ofReal (g j x)) atTop = ENNReal.ofReal (L x) := by
    filter_upwards [tendsto_smoothApproxSeq_ae_riem o hkl w] with x hx
    have hsub : Tendsto (fun j ↦ (α j).val x - (α n).val x) atTop
        (𝓝 (hodgeL2SectionRep o hkl w x - (α n).val x)) := hx.sub tendsto_const_nhds
    have ht_fn : Tendsto (fun j ↦ g j x) atTop (𝓝 (L x)) := by
      dsimp only [L]
      simpa only [g, smoothForm_sub_apply, Function.comp_apply] using
        ((continuous_fiberEuclidNorm_map (V := TangentSpace I x)).continuousAt.tendsto.comp
          hsub).pow 2
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_fn).liminf_eq
  have hlint_le : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≤
      ENNReal.ofReal (‖w - TauCeti.toH o hkl (α n)‖ ^ 2) := by
    rw [← lintegral_congr_ae hlim_ae]
    refine (lintegral_liminf_le fun j ↦
      (ENNReal.continuous_ofReal.comp (hg_cont j)).measurable).trans_eq ?_
    have heq_int : (fun j ↦ ∫⁻ x, (ENNReal.ofReal ∘ g j) x ∂μ) =
        fun j ↦ ENNReal.ofReal (‖TauCeti.toH o hkl (α j) - TauCeti.toH o hkl (α n)‖ ^ 2) := by
      funext j
      dsimp only [Function.comp_apply, g]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int j)
        (Eventually.of_forall fun _ ↦ sq_nonneg _), ← map_sub, norm_toH_sq_eq_integral_riem o hkl]
    rw [heq_int]
    have ht_norm : Tendsto
        (fun j ↦ ENNReal.ofReal (‖TauCeti.toH o hkl (α j) - TauCeti.toH o hkl (α n)‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖w - TauCeti.toH o hkl (α n)‖ ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((tendsto_toH_smoothApproxSeq o hkl w).sub tendsto_const_nhds).norm).pow 2)
    exact ht_norm.liminf_eq
  have hfin : HasFiniteIntegral L μ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hL_int : Integrable L μ :=
    ⟨(aestronglyMeasurable_fiberEuclidNorm_sub_riem o hkl w n).pow 2, hfin⟩
  refine ⟨hL_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hL_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hlint_le

private lemma integrable_fiberEuclidNorm_sq_hodgeL2SectionRep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2)
      (TauCeti.riemannianVolume I M) := by
  let α₀ := smoothApproxSeq o hkl w 0
  have hsub_int := (integral_fiberEuclidNorm_sub_sq_le_riem o hkl w 0).1
  have hα_cont : Continuous (fun x ↦ fiberEuclidNorm (TangentSpace I x) (α₀.val x) ^ 2) :=
    (continuous_fiberEuclidNorm_smooth α₀).pow 2
  have hα_int : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (α₀.val x) ^ 2)
      (TauCeti.riemannianVolume I M) := integrable_continuous_riemannian hα_cont
  have haesm := (aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).pow 2
  refine ((hsub_int.const_mul 2).add (hα_int.const_mul 2)).mono' haesm
    (Eventually.of_forall fun x ↦ ?_)
  have htri : fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ≤
      fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - α₀.val x) +
        fiberEuclidNorm (TangentSpace I x) (α₀.val x) := by
    simpa only [sub_add_cancel] using fiberEuclidNorm_add_le
      (hodgeL2SectionRep o hkl w x - α₀.val x) (α₀.val x)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [fiberEuclidNorm_nonneg (hodgeL2SectionRep o hkl w x),
    fiberEuclidNorm_nonneg (hodgeL2SectionRep o hkl w x - α₀.val x),
    fiberEuclidNorm_nonneg (α₀.val x),
    sq_nonneg (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - α₀.val x) -
      fiberEuclidNorm (TangentSpace I x) (α₀.val x))]

private lemma integrable_fiberEuclidNorm_hodgeL2SectionRep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x))
      (TauCeti.riemannianVolume I M) := by
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
  exact integrable_of_integrable_sq (TauCeti.riemannianVolume I M)
    (integrable_fiberEuclidNorm_sq_hodgeL2SectionRep_riem o hkl w)
    (aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w)
    fun _ ↦ fiberEuclidNorm_nonneg _

private lemma integrable_massNorm_hodgeL2SectionRep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    Integrable (fun x ↦ (hodgeL2SectionRep o hkl w x).massNorm)
      (TauCeti.riemannianVolume I M) := by
  have haesm : AEStronglyMeasurable (fun x ↦ (hodgeL2SectionRep o hkl w x).massNorm)
      (TauCeti.riemannianVolume I M) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x ↦ ((smoothApproxSeq o hkl w n).val x).massNorm) (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun x ↦ ((smoothApproxSeq o hkl w n).val x).massNorm) := by
        simpa only [ContinuousForm.ofSmoothForm_apply] using
          continuous_massNorm o (ContinuousForm.ofSmoothForm (smoothApproxSeq o hkl w n))
      exact hcont.aestronglyMeasurable
    · filter_upwards [tendsto_smoothApproxSeq_ae_riem o hkl w] with x hx
      exact ContinuousAlternatingMap.continuous_massNorm.continuousAt.tendsto.comp hx
  refine ((integrable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).const_mul
    (Real.sqrt (m.choose k))).mono' haesm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (ContinuousAlternatingMap.massNorm_nonneg _)]
  have hle := massNorm_le_sqrt_choose_mul_fiberEuclidNorm (hodgeL2SectionRep o hkl w x)
  rwa [(o.fact_finrank_tangentSpace x).out] at hle

private lemma integrable_alternatingFormInner_continuous_rep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hkl) :
    Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
      (ρ x) (hodgeL2SectionRep o hkl w x)) (TauCeti.riemannianVolume I M) := by
  let α := smoothApproxSeq o hkl w
  have haesm : AEStronglyMeasurable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
      (ρ x) (hodgeL2SectionRep o hkl w x)) (TauCeti.riemannianVolume I M) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) ((α n).val x))
      (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun x ↦
          TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) ((α n).val x)) := by
        simpa only [ContinuousForm.ofSmoothForm_apply] using
          ContinuousForm.continuous_alternatingFormInner ρ (ContinuousForm.ofSmoothForm (α n))
      exact hcont.aestronglyMeasurable
    · filter_upwards [tendsto_smoothApproxSeq_ae_riem o hkl w] with x hx
      let F := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
      have hlin : Continuous (fun A : F ↦
          TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) A) :=
        LinearMap.continuous_of_finiteDimensional
          { toFun := fun A ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) A
            map_add' := fun A₁ A₂ ↦ map_add _ A₁ A₂
            map_smul' := fun r A ↦ by rw [map_smul, RingHom.id_apply] }
      exact hlin.continuousAt.tendsto.comp hx
  refine ((integrable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).const_mul ‖ρ‖).mono' haesm
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_alternatingFormInner_le_fiberEuclidNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousForm.fiberEuclidNorm_apply_le_norm ρ x)
      (fiberEuclidNorm_nonneg _))

private lemma inner_toHodgeL2_toH_riem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) (α : TauCeti.SmoothForm I M ℝ k) :
    ⟪ContinuousForm.toHodgeL2 o hkl ρ, TauCeti.toH o hkl α⟫ =
      ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)
        ∂TauCeti.riemannianVolume I M := by
  rw [ContinuousForm.inner_toHodgeL2_toH, integral_manifoldMeasure_eq_riemannianVolume]

private lemma norm_toHodgeL2_le_riem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) :
    ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ≤
      Real.sqrt ((TauCeti.riemannianVolume I M).real Set.univ) * ‖ρ‖ := by
  refine (ContinuousForm.norm_toHodgeL2_le o hkl ρ).trans_eq ?_
  simp [Measure.real_def, manifoldMeasure_eq_riemannianVolume]

private lemma inner_hodgeL2_toH_riem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) (β : TauCeti.SmoothForm I M ℝ k) :
    ⟪w, TauCeti.toH o hkl β⟫ =
      ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
        (hodgeL2SectionRep o hkl w x) (β.val x) ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  let α := smoothApproxSeq o hkl w
  have hw_int : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
      (hodgeL2SectionRep o hkl w x) (β.val x)) μ := by
    have hcomm : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (hodgeL2SectionRep o hkl w x) (β.val x)) =
        fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          ((ContinuousForm.ofSmoothForm β) x) (hodgeL2SectionRep o hkl w x) := by
      funext x
      rw [ContinuousForm.ofSmoothForm_apply, TauCeti.alternatingFormInner_comm]
    rw [hcomm]
    exact integrable_alternatingFormInner_continuous_rep_riem o hkl
      (ContinuousForm.ofSmoothForm β) w
  have hL : Tendsto (fun n ↦ ⟪TauCeti.toH o hkl (α n), TauCeti.toH o hkl β⟫) atTop
      (𝓝 ⟪w, TauCeti.toH o hkl β⟫) :=
    (tendsto_toH_smoothApproxSeq o hkl w).inner tendsto_const_nhds
  have hR : Tendsto (fun n ↦ ⟪TauCeti.toH o hkl (α n), TauCeti.toH o hkl β⟫) atTop
      (𝓝 (∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
        (hodgeL2SectionRep o hkl w x) (β.val x) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖⟪TauCeti.toH o hkl (α n), TauCeti.toH o hkl β⟫ -
        ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
          (hodgeL2SectionRep o hkl w x) (β.val x) ∂μ‖ ≤
        ‖w - TauCeti.toH o hkl (α n)‖ * ‖TauCeti.toH o hkl β‖ := fun n ↦ by
      have hα_int : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          ((α n).val x) (β.val x)) μ := by
        have hcont : Continuous (fun x ↦
            TauCeti.alternatingFormInner (TangentSpace I x) k ((α n).val x) (β.val x)) := by
          simpa only [ContinuousForm.ofSmoothForm_apply] using
            ContinuousForm.continuous_alternatingFormInner (ContinuousForm.ofSmoothForm (α n))
              (ContinuousForm.ofSmoothForm β)
        exact integrable_continuous_riemannian hcont
      have hinner_α : ⟪TauCeti.toH o hkl (α n), TauCeti.toH o hkl β⟫ =
          ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k ((α n).val x) (β.val x) ∂μ := by
        simpa only [ContinuousForm.toHodgeL2_ofSmoothForm,
          ContinuousForm.ofSmoothForm_apply] using
          inner_toHodgeL2_toH_riem o hkl (ContinuousForm.ofSmoothForm (α n)) β
      rw [hinner_α, ← integral_sub hα_int hw_int, Real.norm_eq_abs]
      have hsub_eq : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            ((α n).val x) (β.val x) - TauCeti.alternatingFormInner (TangentSpace I x) k
            (hodgeL2SectionRep o hkl w x) (β.val x)) =
          fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            ((α n).val x - hodgeL2SectionRep o hkl w x) (β.val x) := by
        funext x; rw [map_sub, LinearMap.sub_apply]
      rw [hsub_eq]
      have hcs_pt : ∀ x, |TauCeti.alternatingFormInner (TangentSpace I x) k
          ((α n).val x - hodgeL2SectionRep o hkl w x) (β.val x)| ≤
          fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
            fiberEuclidNorm (TangentSpace I x) (β.val x) := fun x ↦ by
        rw [← fiberEuclidNorm_neg, neg_sub]
        exact abs_alternatingFormInner_le_fiberEuclidNorm _ _
      have hdiff_int := (integral_fiberEuclidNorm_sub_sq_le_riem o hkl w n).1
      have hβ_cont : Continuous (fun x ↦ fiberEuclidNorm (TangentSpace I x) (β.val x)) :=
        continuous_fiberEuclidNorm_smooth β
      have hβ2_int : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (β.val x) ^ 2) μ :=
        integrable_continuous_riemannian (hβ_cont.pow 2)
      have hmul_int : Integrable (fun x ↦
          fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
            fiberEuclidNorm (TangentSpace I x) (β.val x)) μ :=
        integrable_mul_of_sq μ hdiff_int hβ2_int
          (aestronglyMeasurable_fiberEuclidNorm_sub_riem o hkl w n) hβ_cont.aestronglyMeasurable
          (fun _ ↦ fiberEuclidNorm_nonneg _) (fun _ ↦ fiberEuclidNorm_nonneg _)
      calc |∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
            ((α n).val x - hodgeL2SectionRep o hkl w x) (β.val x) ∂μ|
          ≤ ∫ x, |TauCeti.alternatingFormInner (TangentSpace I x) k
              ((α n).val x - hodgeL2SectionRep o hkl w x) (β.val x)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
              fiberEuclidNorm (TangentSpace I x) (β.val x) ∂μ :=
            integral_mono ((hα_int.sub hw_int).congr (Eventually.of_forall fun x ↦ by
              simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply])).abs hmul_int hcs_pt
        _ ≤ Real.sqrt (∫ x, fiberEuclidNorm (TangentSpace I x)
              (hodgeL2SectionRep o hkl w x - (α n).val x) ^ 2 ∂μ) *
              Real.sqrt (∫ x, fiberEuclidNorm (TangentSpace I x) (β.val x) ^ 2 ∂μ) := by
            rw [← abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (fiberEuclidNorm_nonneg _)
              (fiberEuclidNorm_nonneg _))]
            exact integral_mul_le_sqrt_mul_sqrt μ hdiff_int hβ2_int hmul_int
        _ ≤ ‖w - TauCeti.toH o hkl (α n)‖ * ‖TauCeti.toH o hkl β‖ := by
            rw [← norm_toH_sq_eq_integral_riem o hkl β, Real.sqrt_sq (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
              (integral_fiberEuclidNorm_sub_sq_le_riem o hkl w n).2⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n ↦ ‖w - TauCeti.toH o hkl (α n)‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        (summable_norm_toH_smoothApproxSeq_sub o hkl w).tendsto_atTop_zero
    simpa only [zero_mul] using h0.mul tendsto_const_nhds
  exact tendsto_nhds_unique hL hR

private lemma inner_toHodgeL2_left_riem [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (ρ : ContinuousForm I M k)
    (w : TauCeti.HodgeL2 o hkl) :
    ⟪ContinuousForm.toHodgeL2 o hkl ρ, w⟫ =
      ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) (hodgeL2SectionRep o hkl w x) ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  have hex (n : ℕ) : ∃ β : TauCeti.SmoothForm I M ℝ k,
      ‖ρ - ContinuousForm.ofSmoothForm β‖ < (n + 1 : ℝ)⁻¹ :=
    ρ.exists_smoothForm_norm_sub_lt (by positivity)
  choose β hβ using hex
  have hβ_tendsto : Tendsto (fun n ↦ ContinuousForm.ofSmoothForm (β n)) atTop (𝓝 ρ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [norm_sub_rev, one_div] using (hβ n).le
  have hL : Tendsto (fun n ↦ ⟪TauCeti.toH o hkl (β n), w⟫) atTop
      (𝓝 ⟪ContinuousForm.toHodgeL2 o hkl ρ, w⟫) := by
    have ht : Tendsto (fun n ↦ ContinuousForm.toHodgeL2 o hkl (ContinuousForm.ofSmoothForm (β n)))
        atTop (𝓝 (ContinuousForm.toHodgeL2 o hkl ρ)) :=
      (ContinuousForm.toHodgeL2 o hkl).continuous.continuousAt.tendsto.comp hβ_tendsto
    simp_rw [ContinuousForm.toHodgeL2_ofSmoothForm] at ht
    exact ht.inner tendsto_const_nhds
  have hρw_int := integrable_alternatingFormInner_continuous_rep_riem o hkl ρ w
  have hR : Tendsto (fun n ↦ ⟪TauCeti.toH o hkl (β n), w⟫) atTop
      (𝓝 (∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) (hodgeL2SectionRep o hkl w x) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖⟪TauCeti.toH o hkl (β n), w⟫ -
        ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
          (ρ x) (hodgeL2SectionRep o hkl w x) ∂μ‖ ≤
        ‖ρ - ContinuousForm.ofSmoothForm (β n)‖ *
          ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ∂μ := fun n ↦ by
      have hβ_int : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          ((β n).val x) (hodgeL2SectionRep o hkl w x)) μ := by
        simpa only [ContinuousForm.ofSmoothForm_apply] using
          integrable_alternatingFormInner_continuous_rep_riem o hkl
            (ContinuousForm.ofSmoothForm (β n)) w
      have hinner_β : ⟪TauCeti.toH o hkl (β n), w⟫ =
          ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
            ((β n).val x) (hodgeL2SectionRep o hkl w x) ∂μ := by
        rw [real_inner_comm, inner_hodgeL2_toH_riem]
        congr 1; funext x; exact TauCeti.alternatingFormInner_comm _ _
      rw [hinner_β, ← integral_sub hβ_int hρw_int, Real.norm_eq_abs]
      have hsub_eq : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            ((β n).val x) (hodgeL2SectionRep o hkl w x) -
            TauCeti.alternatingFormInner (TangentSpace I x) k
              (ρ x) (hodgeL2SectionRep o hkl w x)) =
          fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            ((β n).val x - ρ x) (hodgeL2SectionRep o hkl w x) := by
        funext x; rw [map_sub, LinearMap.sub_apply]
      rw [hsub_eq]
      calc |∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
            ((β n).val x - ρ x) (hodgeL2SectionRep o hkl w x) ∂μ|
          ≤ ∫ x, |TauCeti.alternatingFormInner (TangentSpace I x) k
              ((β n).val x - ρ x) (hodgeL2SectionRep o hkl w x)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, ‖ρ - ContinuousForm.ofSmoothForm (β n)‖ *
              fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ∂μ := by
            refine integral_mono ((hβ_int.sub hρw_int).congr (Eventually.of_forall fun x ↦ by
              simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply])).abs
              ((integrable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).const_mul _) fun x ↦ ?_
            refine (abs_alternatingFormInner_le_fiberEuclidNorm _ _).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (fiberEuclidNorm_nonneg _)
            rw [← fiberEuclidNorm_neg, neg_sub, ← ContinuousForm.ofSmoothForm_apply,
              ← ContinuousForm.sub_apply]
            exact ContinuousForm.fiberEuclidNorm_apply_le_norm _ x
        _ = ‖ρ - ContinuousForm.ofSmoothForm (β n)‖ *
              ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ∂μ :=
            integral_const_mul _ _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n ↦ ‖ρ - ContinuousForm.ofSmoothForm (β n)‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev, tendsto_iff_norm_sub_tendsto_zero, sub_zero, norm_norm] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hβ_tendsto)
    simpa only [zero_mul] using h0.mul tendsto_const_nhds
  exact tendsto_nhds_unique hL hR

private lemma norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    ‖w‖ ^ 2 =
      ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2
        ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  let α := smoothApproxSeq o hkl w
  have hw2_int := integrable_fiberEuclidNorm_sq_hodgeL2SectionRep_riem o hkl w
  have hL : Tendsto (fun n ↦ ‖TauCeti.toH o hkl (α n)‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
    ((tendsto_toH_smoothApproxSeq o hkl w).norm).pow 2
  have hR : Tendsto (fun n ↦ ‖TauCeti.toH o hkl (α n)‖ ^ 2) atTop
      (𝓝 (∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let B : ℕ → ℝ := fun n ↦ ‖w - TauCeti.toH o hkl (α n)‖ *
      Real.sqrt (2 * (∫ x, fiberEuclidNorm (TangentSpace I x)
          (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ) +
        2 * ‖TauCeti.toH o hkl (α n)‖ ^ 2)
    have hbd : ∀ n : ℕ, ‖‖TauCeti.toH o hkl (α n)‖ ^ 2 -
        ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ‖ ≤
        B n := fun n ↦ by
      have hα_cont : Continuous (fun x ↦ fiberEuclidNorm (TangentSpace I x) ((α n).val x)) :=
        continuous_fiberEuclidNorm_smooth (α n)
      have hα2_int : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) ((α n).val x) ^ 2) μ :=
        integrable_continuous_riemannian (hα_cont.pow 2)
      have hdiff_int := (integral_fiberEuclidNorm_sub_sq_le_riem o hkl w n).1
      have hsum_int : Integrable (fun x ↦
          (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
            fiberEuclidNorm (TangentSpace I x) ((α n).val x)) ^ 2) μ := by
        refine ((hw2_int.const_mul 2).add (hα2_int.const_mul 2)).mono'
          (((aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).add
            hα_cont.aestronglyMeasurable).pow 2)
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) -
          fiberEuclidNorm (TangentSpace I x) ((α n).val x))]
      have hmul_int : Integrable (fun x ↦
          fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
            (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
              fiberEuclidNorm (TangentSpace I x) ((α n).val x))) μ :=
        integrable_mul_of_sq μ hdiff_int hsum_int
          (aestronglyMeasurable_fiberEuclidNorm_sub_riem o hkl w n)
          ((aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w).add
            hα_cont.aestronglyMeasurable)
          (fun _ ↦ fiberEuclidNorm_nonneg _)
          (fun _ ↦ add_nonneg (fiberEuclidNorm_nonneg _) (fiberEuclidNorm_nonneg _))
      rw [norm_toH_sq_eq_integral_riem o hkl (α n), ← integral_sub hα2_int hw2_int,
        Real.norm_eq_abs]
      have hpt : ∀ x, |fiberEuclidNorm (TangentSpace I x) ((α n).val x) ^ 2 -
          fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2| ≤
          fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
            (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
              fiberEuclidNorm (TangentSpace I x) ((α n).val x)) := fun x ↦ by
        rw [show fiberEuclidNorm (TangentSpace I x) ((α n).val x) ^ 2 -
            fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 =
          -( (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) -
              fiberEuclidNorm (TangentSpace I x) ((α n).val x)) *
            (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
              fiberEuclidNorm (TangentSpace I x) ((α n).val x)) ) by ring,
          abs_neg, abs_mul, abs_of_nonneg (add_nonneg (fiberEuclidNorm_nonneg _)
            (fiberEuclidNorm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_fiberEuclidNorm_sub_le _ _)
          (add_nonneg (fiberEuclidNorm_nonneg _) (fiberEuclidNorm_nonneg _))
      have hint_sum_le : ∫ x, (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
            fiberEuclidNorm (TangentSpace I x) ((α n).val x)) ^ 2 ∂μ ≤
          2 * (∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ) +
            2 * ‖TauCeti.toH o hkl (α n)‖ ^ 2 := by
        rw [norm_toH_sq_eq_integral_riem o hkl (α n), ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hw2_int.const_mul 2) (hα2_int.const_mul 2)]
        exact integral_mono hsum_int ((hw2_int.const_mul 2).add (hα2_int.const_mul 2)) fun x ↦ by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) -
            fiberEuclidNorm (TangentSpace I x) ((α n).val x))]
      calc |∫ x, (fiberEuclidNorm (TangentSpace I x) ((α n).val x) ^ 2 -
            fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2) ∂μ|
          ≤ ∫ x, |fiberEuclidNorm (TangentSpace I x) ((α n).val x) ^ 2 -
              fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x - (α n).val x) *
              (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) +
                fiberEuclidNorm (TangentSpace I x) ((α n).val x)) ∂μ :=
            integral_mono (hα2_int.sub hw2_int).abs hmul_int hpt
        _ ≤ Real.sqrt (∫ x, fiberEuclidNorm (TangentSpace I x)
              (hodgeL2SectionRep o hkl w x - (α n).val x) ^ 2 ∂μ) *
              Real.sqrt (∫ x, (fiberEuclidNorm (TangentSpace I x)
                (hodgeL2SectionRep o hkl w x) +
                fiberEuclidNorm (TangentSpace I x) ((α n).val x)) ^ 2 ∂μ) := by
            rw [← abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (fiberEuclidNorm_nonneg _)
              (add_nonneg (fiberEuclidNorm_nonneg _) (fiberEuclidNorm_nonneg _)))]
            exact integral_mul_le_sqrt_mul_sqrt μ hdiff_int hsum_int hmul_int
        _ ≤ B n := mul_le_mul
            (Real.sqrt_le_iff.mpr
              ⟨norm_nonneg _, (integral_fiberEuclidNorm_sub_sq_le_riem o hkl w n).2⟩)
            (Real.sqrt_le_sqrt hint_sum_le) (Real.sqrt_nonneg _) (norm_nonneg _)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n ↦ ‖w - TauCeti.toH o hkl (α n)‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        (summable_norm_toH_smoothApproxSeq_sub o hkl w).tendsto_atTop_zero
    have hrad : Tendsto (fun n ↦ Real.sqrt (2 *
        (∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ) +
        2 * ‖TauCeti.toH o hkl (α n)‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (2 *
          (∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2 ∂μ) +
          2 * ‖w‖ ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hL))
    simpa only [B, zero_mul] using h0.mul hrad
  exact tendsto_nhds_unique hL hR

private lemma hodgeL2SectionRep_toHodgeL2_riem [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (ρ : ContinuousForm I M k) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      hodgeL2SectionRep o hkl (ContinuousForm.toHodgeL2 o hkl ρ) x = ρ x := by
  have hex (n : ℕ) : ∃ β : TauCeti.SmoothForm I M ℝ k,
      ‖ρ - ContinuousForm.ofSmoothForm β‖ < (2 : ℝ)⁻¹ ^ n :=
    ρ.exists_smoothForm_norm_sub_lt (by positivity)
  choose β hβ using hex
  have hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (β n) - ContinuousForm.toHodgeL2 o hkl ρ‖) := by
    have hgeom : Summable (fun n : ℕ ↦
        Real.sqrt ((TauCeti.riemannianVolume I M).real Set.univ) * (2 : ℝ)⁻¹ ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← ContinuousForm.toHodgeL2_ofSmoothForm o hkl (β n), norm_sub_rev, ← map_sub]
    exact (norm_toHodgeL2_le_riem o hkl _).trans
      (mul_le_mul_of_nonneg_left (hβ n).le (Real.sqrt_nonneg _))
  have hlim : ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      Tendsto (fun n ↦ (β n).val x) atTop (𝓝 (ρ x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgeom0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom0
    rw [← ContinuousForm.ofSmoothForm_apply, ← neg_sub, norm_neg, ← ContinuousForm.sub_apply]
    exact (ContinuousForm.opNorm_apply_le_norm _ x).trans (hβ n).le
  have h := hodgeL2SectionRep_ae_eq_of_tendsto_riem o hkl (ContinuousForm.toHodgeL2 o hkl ρ)
    (s := ρ.toRoughForm) hsum hlim
  filter_upwards [h] with x hx
  exact hx.symm

private lemma l1Norm_le_sqrt_measure_mul_norm_riem
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    ∫ x, fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x)
        ∂TauCeti.riemannianVolume I M ≤
      Real.sqrt ((TauCeti.riemannianVolume I M).real Set.univ) * ‖w‖ := by
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
  have hle := integral_le_sqrt_measure_mul_sqrt_sq (TauCeti.riemannianVolume I M)
    (integrable_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w)
    (integrable_fiberEuclidNorm_sq_hodgeL2SectionRep_riem o hkl w)
    fun _ ↦ fiberEuclidNorm_nonneg _
  rwa [← norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep_riem o hkl w,
    Real.sqrt_sq (norm_nonneg w)] at hle

private lemma abs_continuousFormHodgePairing_le_l1MassNorm_riem [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    |continuousFormHodgePairing o hkl hlk ρ w| ≤
      ‖ρ‖ * ∫ x, (hodgeL2SectionRep o hlk w x).massNorm ∂TauCeti.riemannianVolume I M := by
  rw [continuousFormHodgePairing_apply, inner_toHodgeL2_left_riem, ← integral_const_mul]
  have hint := integrable_alternatingFormInner_continuous_rep_riem o hlk (ρ.hodgeStar o hkl) w
  refine abs_integral_le_integral_abs.trans
    (integral_mono hint.abs
      ((integrable_massNorm_hodgeL2SectionRep_riem o hlk w).const_mul ‖ρ‖) fun x ↦ ?_)
  refine (abs_alternatingFormInner_le_fiberEuclidNorm _ _).trans ?_
  have hstar_norm : fiberEuclidNorm (TangentSpace I x) ((ρ.hodgeStar o hkl) x) ≤ ‖ρ‖ := by
    let _ := o.fact_finrank_tangentSpace x
    rw [ContinuousForm.hodgeStar_apply, fiberEuclidNorm_formHodgeStar]
    exact ContinuousForm.fiberEuclidNorm_apply_le_norm ρ x
  have heuc_mass : fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hlk w x) ≤
      (hodgeL2SectionRep o hlk w x).massNorm := by
    rw [fiberEuclidNorm_eq_norm_symm, ← ContinuousAlternatingMap.euclidNorm_def]
    exact ContinuousAlternatingMap.euclidNorm_le_massNorm _
  exact mul_le_mul hstar_norm heuc_mass (fiberEuclidNorm_nonneg _) (norm_nonneg ρ)

end BorelCore

private lemma tendsto_smoothApproxSeq_ae (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      Tendsto (fun n ↦ (smoothApproxSeq o hkl w n).val x) atTop
        (𝓝 (hodgeL2SectionRep o hkl w x)) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    tendsto_smoothApproxSeq_ae_riem (mM := borel M) (hB := borel_bs M) o hkl w

/-- There exists a smooth sequence converging geometrically in `L²` to `w` and converging
pointwise almost everywhere to `hodgeL2SectionRep o hkl w`. -/
theorem tendsto_hodgeL2SectionRep_ae (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    ∃ α : ℕ → TauCeti.SmoothForm I M ℝ k,
      (∀ n, ‖TauCeti.toH o hkl (α n) - w‖ < (2 : ℝ)⁻¹ ^ (n + 2)) ∧
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M),
        Tendsto (fun n ↦ (α n).val x) atTop (𝓝 (hodgeL2SectionRep o hkl w x)) :=
  ⟨smoothApproxSeq o hkl w, norm_toH_smoothApproxSeq_sub_lt o hkl w,
    tendsto_smoothApproxSeq_ae o hkl w⟩

/-- Almost-everywhere uniqueness criterion: any rough form that is the almost-everywhere pointwise
limit of a sequence of smooth forms `β n` with `∑ ‖toH (β n) - w‖ < ∞` agrees almost everywhere
with `hodgeL2SectionRep o hkl w`. -/
theorem hodgeL2SectionRep_ae_eq_of_tendsto (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) {s : TauCeti.RoughForm I M ℝ k}
    {β : ℕ → TauCeti.SmoothForm I M ℝ k}
    (hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (β n) - w‖))
    (hlim :
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M), Tendsto (fun n ↦ (β n).val x) atTop (𝓝 (s x))) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M), s x = hodgeL2SectionRep o hkl w x := by
  let _ := contRiem I M
  rw [manifoldMeasure_def] at hlim ⊢
  exact hodgeL2SectionRep_ae_eq_of_tendsto_riem (mM := borel M) (hB := borel_bs M)
    o hkl w hsum hlim

/-- The pointwise Euclidean norm of `hodgeL2SectionRep o hkl w` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    @MeasureTheory.AEStronglyMeasurable M ℝ _ (borel M) _
      (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x))
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
       manifoldMeasure I M) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep_riem
      (mM := borel M) (hB := borel_bs M) o hkl w

/-- The squared pointwise Euclidean norm of `hodgeL2SectionRep o hkl w` is integrable. -/
theorem integrable_fiberEuclidNorm_sq_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    MeasureTheory.Integrable
      (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2)
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
       manifoldMeasure I M) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    integrable_fiberEuclidNorm_sq_hodgeL2SectionRep_riem (mM := borel M) (hB := borel_bs M) o hkl w

/-- The pointwise Euclidean norm of `hodgeL2SectionRep o hkl w` is integrable. -/
theorem integrable_fiberEuclidNorm_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    MeasureTheory.Integrable
      (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x))
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
       manifoldMeasure I M) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    integrable_fiberEuclidNorm_hodgeL2SectionRep_riem (mM := borel M) (hB := borel_bs M) o hkl w

/-- The pointwise mass norm of `hodgeL2SectionRep o hkl w` is integrable. -/
theorem integrable_massNorm_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    MeasureTheory.Integrable
      (fun x ↦ (hodgeL2SectionRep o hkl w x).massNorm)
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
       manifoldMeasure I M) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    integrable_massNorm_hodgeL2SectionRep_riem (mM := borel M) (hB := borel_bs M) o hkl w

/-- Inner product of `w : TauCeti.HodgeL2 o hkl` with any smooth form `TauCeti.toH o hkl β`,
expressed as a Bochner integral against `hodgeL2SectionRep o hkl w`. -/
theorem inner_hodgeL2_toH (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) (β : TauCeti.SmoothForm I M ℝ k) :
    ⟪w, TauCeti.toH o hkl β⟫ =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (hodgeL2SectionRep o hkl w x) (β.val x)) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    inner_hodgeL2_toH_riem (mM := borel M) (hB := borel_bs M) o hkl w β

/-- Inner product of `ContinuousForm.toHodgeL2 o hkl ρ` against `w : TauCeti.HodgeL2 o hkl`,
expressed as a Bochner integral against `hodgeL2SectionRep o hkl w`. -/
theorem inner_toHodgeL2_left [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hkl) :
    ⟪ContinuousForm.toHodgeL2 o hkl ρ, w⟫ =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (ρ x) (hodgeL2SectionRep o hkl w x)) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    inner_toHodgeL2_left_riem (mM := borel M) (hB := borel_bs M) o hkl ρ w

/-- Integral representation of `continuousFormHodgePairing` against `hodgeL2SectionRep`. -/
theorem continuousFormHodgePairing_eq_integral_hodgeL2SectionRep [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    continuousFormHodgePairing o hkl hlk ρ w =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦
          let _ := o.fact_finrank_tangentSpace x
          ExteriorCalculus.topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
            ((ρ x).wedge (hodgeL2SectionRep o hlk w x))) := by
  let _ := contRiem I M
  rw [continuousFormHodgePairing_apply, inner_toHodgeL2_left]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [ContinuousForm.hodgeStar_apply, ExteriorCalculus.topFormCoeff_wedge_eq_inner_formHodgeStar]

/-- Squared Hilbert norm of `w : TauCeti.HodgeL2 o hkl` equals the Bochner integral of the squared
pointwise Euclidean norm of `hodgeL2SectionRep o hkl w`. -/
theorem norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    ‖w‖ ^ 2 =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x) ^ 2) := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep_riem
      (mM := borel M) (hB := borel_bs M) o hkl w

end Representative

section UniquenessAndCompatibility

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ} [NeZero m]

/-- Pointwise representative of `0 : TauCeti.HodgeL2 o hkl` vanishes almost everywhere. -/
theorem hodgeL2SectionRep_zero (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M), hodgeL2SectionRep o hkl (0 : TauCeti.HodgeL2 o hkl) x = 0 := by
  have h := hodgeL2SectionRep_ae_eq_of_tendsto o hkl (0 : TauCeti.HodgeL2 o hkl)
    (s := (0 : TauCeti.RoughForm I M ℝ k)) (β := fun _ ↦ 0)
    (by simpa only [map_zero, sub_zero, norm_zero] using summable_zero)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  filter_upwards [h] with x hx
  exact hx.symm

/-- Pointwise representative of `TauCeti.toH o hkl α` agrees almost everywhere with `α.1`. -/
theorem hodgeL2SectionRep_toH (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M), hodgeL2SectionRep o hkl (TauCeti.toH o hkl α) x = α.val x := by
  have h := hodgeL2SectionRep_ae_eq_of_tendsto o hkl (TauCeti.toH o hkl α)
    (s := (α : TauCeti.RoughForm I M ℝ k)) (β := fun _ ↦ α)
    (by simpa only [sub_self, norm_zero] using summable_zero)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  filter_upwards [h] with x hx
  exact hx.symm

/-- Pointwise representative of `ContinuousForm.toHodgeL2 o hkl ρ` agrees almost everywhere with
`ρ.toRoughForm`. -/
theorem hodgeL2SectionRep_toHodgeL2 [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hkl (ContinuousForm.toHodgeL2 o hkl ρ) x = ρ x := by
  let _ := contRiem I M
  simpa only [manifoldMeasure_def] using
    hodgeL2SectionRep_toHodgeL2_riem (mM := borel M) (hB := borel_bs M) o hkl ρ

/-- A continuous form whose `L²` inner product against all smooth forms matches `w` agrees almost
everywhere with `hodgeL2SectionRep o hkl w`. -/
theorem hodgeL2SectionRep_ae_eq_of_eq_inner [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) (ρ : ContinuousForm I M k)
    (hinner : ∀ α : TauCeti.SmoothForm I M ℝ k,
      ⟪w, TauCeti.toH o hkl α⟫ =
        @MeasureTheory.integral M ℝ _ _ (borel M)
          (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
           manifoldMeasure I M)
          (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x))) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M), hodgeL2SectionRep o hkl w x = ρ x := by
  have hw_eq : w = ContinuousForm.toHodgeL2 o hkl ρ := by
    refine (TauCeti.denseRange_toH o hkl).eq_of_inner_left ℝ fun α ↦ ?_
    rw [hinner α, ← ContinuousForm.inner_toHodgeL2_toH o hkl ρ α]
  rw [hw_eq]
  exact hodgeL2SectionRep_toHodgeL2 o hkl ρ

/-- Pointwise representative respects addition almost everywhere. -/
theorem hodgeL2SectionRep_add (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w₁ w₂ : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hkl (w₁ + w₂) x =
        hodgeL2SectionRep o hkl w₁ x + hodgeL2SectionRep o hkl w₂ x := by
  let α₁ := smoothApproxSeq o hkl w₁
  let α₂ := smoothApproxSeq o hkl w₂
  have hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (α₁ n + α₂ n) - (w₁ + w₂)‖) := by
    have hs₁ := summable_norm_toH_smoothApproxSeq_sub o hkl w₁
    have hs₂ := summable_norm_toH_smoothApproxSeq_sub o hkl w₂
    refine (hs₁.add hs₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_add, show TauCeti.toH o hkl (α₁ n) + TauCeti.toH o hkl (α₂ n) - (w₁ + w₂) =
      (TauCeti.toH o hkl (α₁ n) - w₁) + (TauCeti.toH o hkl (α₂ n) - w₂) by abel]
    exact norm_add_le _ _
  have hlim :
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M),
      Tendsto (fun n ↦ (α₁ n + α₂ n).val x) atTop
        (𝓝 (hodgeL2SectionRep o hkl w₁ x + hodgeL2SectionRep o hkl w₂ x)) := by
    filter_upwards [tendsto_smoothApproxSeq_ae o hkl w₁,
      tendsto_smoothApproxSeq_ae o hkl w₂] with x hx₁ hx₂
    simpa only [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply] using hx₁.add hx₂
  have h := hodgeL2SectionRep_ae_eq_of_tendsto o hkl (w₁ + w₂)
    (s := hodgeL2SectionRep o hkl w₁ + hodgeL2SectionRep o hkl w₂) hsum hlim
  filter_upwards [h] with x hx
  exact hx.symm

/-- Pointwise representative respects scalar multiplication almost everywhere. -/
theorem hodgeL2SectionRep_smul (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (c : ℝ) (w : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hkl (c • w) x = c • hodgeL2SectionRep o hkl w x := by
  let α := smoothApproxSeq o hkl w
  have hsum : Summable (fun n ↦ ‖TauCeti.toH o hkl (c • α n) - c • w‖) := by
    have hs := (summable_norm_toH_smoothApproxSeq_sub o hkl w).mul_left |c|
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hlim :
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M),
      Tendsto (fun n ↦ (c • α n).val x) atTop (𝓝 (c • hodgeL2SectionRep o hkl w x)) := by
    filter_upwards [tendsto_smoothApproxSeq_ae o hkl w] with x hx
    have hsm : ∀ n, (c • α n).val x = c • (α n).val x := fun n ↦ by
      rw [← ContinuousForm.ofSmoothForm_apply, map_smul, ContinuousForm.smul_apply,
        ContinuousForm.ofSmoothForm_apply]
    simp_rw [hsm]
    exact tendsto_const_nhds.smul hx
  have h := hodgeL2SectionRep_ae_eq_of_tendsto o hkl (c • w)
    (s := c • hodgeL2SectionRep o hkl w) hsum hlim
  filter_upwards [h] with x hx
  exact hx.symm

/-- Pointwise representative commutes almost everywhere with the Hilbert Hodge star. -/
theorem hodgeL2SectionRep_hodgeStarL2 (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (w : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hlk (hodgeStarL2 o hkl hlk w) x =
        TauCeti.RoughForm.hodgeStar o hkl (hodgeL2SectionRep o hkl w) x := by
  let α := smoothApproxSeq o hkl w
  let β : ℕ → TauCeti.SmoothForm I M ℝ l := fun n ↦ TauCeti.SmoothForm.hodgeStar o hkl (α n)
  have hsum : Summable (fun n ↦ ‖TauCeti.toH o hlk (β n) - hodgeStarL2 o hkl hlk w‖) := by
    refine (summable_norm_toH_smoothApproxSeq_sub o hkl w).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [show TauCeti.toH o hlk (β n) = hodgeStarL2 o hkl hlk (TauCeti.toH o hkl (α n)) from
      (hodgeStarL2_toH o hkl hlk (α n)).symm, ← map_sub, (hodgeStarL2 o hkl hlk).norm_map]
  have hlim :
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M),
      Tendsto (fun n ↦ (β n).val x) atTop
        (𝓝 (TauCeti.RoughForm.hodgeStar o hkl (hodgeL2SectionRep o hkl w) x)) := by
    filter_upwards [tendsto_smoothApproxSeq_ae o hkl w] with x hx
    let _ := o.fact_finrank_tangentSpace x
    have hcont : Continuous ((o.orientationAt x).formHodgeStar
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)).toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    have ht := hcont.continuousAt.tendsto.comp hx
    have hmem : ∀ n, (β n).val x = (o.orientationAt x).formHodgeStar
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((α n).val x) := fun n ↦ by
      rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
    simp_rw [hmem]
    rw [TauCeti.RoughForm.hodgeStar_apply]
    exact ht
  have h := hodgeL2SectionRep_ae_eq_of_tendsto o hlk (hodgeStarL2 o hkl hlk w)
    (s := TauCeti.RoughForm.hodgeStar o hkl (hodgeL2SectionRep o hkl w)) hsum hlim
  filter_upwards [h] with x hx
  exact hx.symm

end UniquenessAndCompatibility

section L1NormsAndBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ} [NeZero m]

/-- `L¹` Euclidean norm `∫_M |w_x| dμ` of an `L²` differential form. -/
def l1Norm (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : ℝ :=
  @MeasureTheory.integral M ℝ _ _ (borel M)
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
     manifoldMeasure I M)
    (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x))

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    l1Norm o hkl w = @MeasureTheory.integral M ℝ _ _ (borel M)
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
       manifoldMeasure I M)
      (fun x ↦ fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl w x)) := by rfl

/-- `L¹` mass norm `∫_M ‖w_x‖_mass dμ` of an `L²` differential form. -/
def l1MassNorm (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : ℝ :=
  @MeasureTheory.integral M ℝ _ _ (borel M)
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
     manifoldMeasure I M)
    (fun x ↦ (hodgeL2SectionRep o hkl w x).massNorm)

/-- Definitional unfolding of `l1MassNorm`. -/
theorem l1MassNorm_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) :
    l1MassNorm o hkl w = @MeasureTheory.integral M ℝ _ _ (borel M)
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
       manifoldMeasure I M)
      (fun x ↦ (hodgeL2SectionRep o hkl w x).massNorm) := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : 0 ≤ l1Norm o hkl w := by
  let _ : MeasurableSpace M := borel M
  exact integral_nonneg fun _ ↦ fiberEuclidNorm_nonneg _

/-- Nonnegativity of `l1MassNorm`. -/
theorem l1MassNorm_nonneg (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : 0 ≤ l1MassNorm o hkl w := by
  let _ : MeasurableSpace M := borel M
  exact integral_nonneg fun _ ↦ ContinuousAlternatingMap.massNorm_nonneg _

/-- `l1Norm` vanishes on `0`. -/
@[simp]
theorem l1Norm_zero (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    l1Norm o hkl (0 : TauCeti.HodgeL2 o hkl) = 0 := by
  let _ : MeasurableSpace M := borel M
  rw [l1Norm_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hodgeL2SectionRep_zero o hkl] with x hx
  rw [hx, Pi.zero_apply, fiberEuclidNorm_zero]

/-- `l1MassNorm` vanishes on `0`. -/
@[simp]
theorem l1MassNorm_zero (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    l1MassNorm o hkl (0 : TauCeti.HodgeL2 o hkl) = 0 := by
  let _ : MeasurableSpace M := borel M
  rw [l1MassNorm_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hodgeL2SectionRep_zero o hkl] with x hx
  rw [hx, Pi.zero_apply, ContinuousAlternatingMap.massNorm_zero]

/-- The Hilbert Hodge star preserves `l1Norm`. -/
@[simp]
theorem l1Norm_hodgeStarL2 (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (w : TauCeti.HodgeL2 o hkl) :
    l1Norm o hlk (hodgeStarL2 o hkl hlk w) = l1Norm o hkl w := by
  let _ : MeasurableSpace M := borel M
  rw [l1Norm_def, l1Norm_def]
  refine integral_congr_ae ?_
  filter_upwards [hodgeL2SectionRep_hodgeStarL2 o hkl hlk w] with x hx
  let _ := o.fact_finrank_tangentSpace x
  rw [hx, TauCeti.RoughForm.hodgeStar_apply, fiberEuclidNorm_formHodgeStar]

/-- Pointwise Euclidean `L¹` norm is bounded above by the `L¹` mass norm. -/
theorem l1Norm_le_l1MassNorm (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl) : l1Norm o hkl w ≤ l1MassNorm o hkl w := by
  let _ : MeasurableSpace M := borel M
  rw [l1Norm_def, l1MassNorm_def]
  refine integral_mono (integrable_fiberEuclidNorm_hodgeL2SectionRep o hkl w)
    (integrable_massNorm_hodgeL2SectionRep o hkl w) fun x ↦ ?_
  rw [fiberEuclidNorm_eq_norm_symm, ← ContinuousAlternatingMap.euclidNorm_def]
  exact ContinuousAlternatingMap.euclidNorm_le_massNorm _

/-- Upper equivalence bound `l1MassNorm o hkl w ≤ √(m.choose k) * l1Norm o hkl w`. -/
theorem l1MassNorm_le_sqrt_choose_mul_l1Norm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    l1MassNorm o hkl w ≤ Real.sqrt (m.choose k) * l1Norm o hkl w := by
  let _ : MeasurableSpace M := borel M
  rw [l1MassNorm_def, l1Norm_def, ← integral_const_mul]
  refine integral_mono (integrable_massNorm_hodgeL2SectionRep o hkl w)
    ((integrable_fiberEuclidNorm_hodgeL2SectionRep o hkl w).const_mul _) fun x ↦ ?_
  have hle := massNorm_le_sqrt_choose_mul_fiberEuclidNorm (hodgeL2SectionRep o hkl w x)
  rwa [(o.fact_finrank_tangentSpace x).out] at hle

/-- Cauchy–Schwarz bound `l1Norm o hkl w ≤ √(μ M) * ‖w‖`. -/
theorem l1Norm_le_sqrt_measure_mul_norm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (w : TauCeti.HodgeL2 o hkl) :
    l1Norm o hkl w ≤
      Real.sqrt
          (@MeasureTheory.Measure.real M (borel M)
            (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
             manifoldMeasure I M)
            Set.univ) *
        ‖w‖ := by
  let _ := contRiem I M
  rw [l1Norm_def]
  simpa only [manifoldMeasure_def] using
    l1Norm_le_sqrt_measure_mul_norm_riem (mM := borel M) (hB := borel_bs M) o hkl w

/-- Mass-dual bound on the continuous–`L²` wedge pairing:
`|continuousFormHodgePairing o hkl hlk ρ w| ≤ ‖ρ‖ * l1MassNorm o hlk w`. -/
theorem abs_continuousFormHodgePairing_le_l1MassNorm [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    |continuousFormHodgePairing o hkl hlk ρ w| ≤ ‖ρ‖ * l1MassNorm o hlk w := by
  let _ := contRiem I M
  rw [l1MassNorm_def]
  simpa only [manifoldMeasure_def] using
    abs_continuousFormHodgePairing_le_l1MassNorm_riem
      (mM := borel M) (hB := borel_bs M) o hkl hlk ρ w

end L1NormsAndBounds

section PointwiseCone

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ} [NeZero m]

/-- An `L²` representative lies almost everywhere in a fiberwise pointed cone field `Λ` if and
only if it agrees almost everywhere with a rough form taking values in `Λ` everywhere. -/
theorem exists_roughForm_mem_cone_ae_eq_iff
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : TauCeti.HodgeL2 o hkl)
    (Λ : (x : M) → PointedCone ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :
    (∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
               (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
             manifoldMeasure I M), hodgeL2SectionRep o hkl w x ∈ Λ x) ↔
      ∃ sec : TauCeti.RoughForm I M ℝ k,
        (∀ x : M, sec x ∈ Λ x) ∧
          ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
                  manifoldMeasure I M), sec x = hodgeL2SectionRep o hkl w x := by
  classical
  constructor
  · intro hae
    refine ⟨fun x ↦ if hodgeL2SectionRep o hkl w x ∈ Λ x then hodgeL2SectionRep o hkl w x else 0,
      fun x ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hx
      · exact hx
      · exact Submodule.zero_mem _
    · filter_upwards [hae] with x hx
      simp only [ite_eq_left_iff]
      intro hnot
      exact absurd hx hnot
  · rintro ⟨sec, hsec, hae⟩
    filter_upwards [hae] with x hx
    rw [← hx]
    exact hsec x

/-- A continuous form taking values everywhere in a fiberwise pointed cone field `Λ` has `L²`
representative taking values almost everywhere in `Λ`. -/
theorem hodgeL2SectionRep_toHodgeL2_mem_cone_ae [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (Λ : (x : M) → PointedCone ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (ρ : ContinuousForm I M k) (hρ : ∀ x : M, ρ x ∈ Λ x) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hkl (ContinuousForm.toHodgeL2 o hkl ρ) x ∈ Λ x := by
  filter_upwards [hodgeL2SectionRep_toHodgeL2 o hkl ρ] with x hx
  rw [hx]
  exact hρ x

end PointwiseCone

end DifferentialForm

end
