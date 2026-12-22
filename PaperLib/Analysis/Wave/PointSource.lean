/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.AcousticOperator
public import PaperLib.Analysis.Wave.SphericalMean

import PaperLib.Analysis.Wave.EuclideanWave
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Retarded Euclidean Point-Source Wave Distribution

This module defines the retarded three-dimensional Euclidean point-source Green's function
`euclPointSourceFun p z = 1_{‖z.fst - p‖ ≤ z.snd} ‖z.fst - p‖⁻¹` on `Spacetime 3` and its
associated
distribution `euclPointSourceDist p`, establishes local `L¹` and `L²` integrability, causal
vanishing for `t < 0`, exact forward light-cone support `{z | ‖z.fst - p‖ ≤ z.snd}`, and proves
the global distributional fundamental-solution equation
`ℒ_{I,0,0}(euclPointSourceDist p) = 4π • pointSourceImpulse p` via three-dimensional spherical
means and
Darboux's identity.

## Main declarations

* `TauCeti.euclPointSourceFun`, `TauCeti.locallyIntegrable_euclPointSourceFun`,
  `TauCeti.memLp_two_euclPointSourceFun_of_isCompact`: retarded point-source Green's function on
  `Spacetime 3` and its local `L¹` and `L²` integrability.
* `TauCeti.euclPointSourceDist`, `TauCeti.isVanishingOn_euclPointSourceDist_lt_zero`,
  `TauCeti.dsupport_euclPointSourceDist`, `TauCeti.euclPointSourceDist_ne_zero`: retarded
  point-source distribution, vanishing on `{t < 0}`, exact solid light-cone support, and
  nonvanishing witness.
* `TauCeti.acousticWaveOpDist_euclPointSourceDist`: global distributional wave equation
  `□ U_{p,Eucl} = 4π H(t) δ(x - p)` on `Spacetime 3`.
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter Function InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric PaperLib Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Retarded Euclidean point-source Green's function -/

section EuclPointSourceFun

/-- The retarded three-dimensional Euclidean point-source Green's function
`G_p(x, t) = 1_{‖x - p‖ ≤ t} ‖x - p‖⁻¹` on `Spacetime 3` (taking value `0` at `x = p` via
`0⁻¹ = 0`). -/
def euclPointSourceFun (p : EuclideanSpace ℝ (Fin 3)) (z : Spacetime 3) : ℝ :=
  if ‖z.fst - p‖ ≤ z.snd then ‖z.fst - p‖⁻¹ else 0

/-- Definitional unfolding of `TauCeti.euclPointSourceFun`. -/
theorem euclPointSourceFun_def (p : EuclideanSpace ℝ (Fin 3)) :
    euclPointSourceFun p = fun z ↦ if ‖z.fst - p‖ ≤ z.snd then ‖z.fst - p‖⁻¹ else 0 := rfl

/-- Pointwise evaluation of `TauCeti.euclPointSourceFun`. -/
@[simp, grind =]
theorem euclPointSourceFun_apply (p : EuclideanSpace ℝ (Fin 3)) (z : Spacetime 3) :
    euclPointSourceFun p z = if ‖z.fst - p‖ ≤ z.snd then ‖z.fst - p‖⁻¹ else 0 := rfl

end EuclPointSourceFun

/-! ### Retarded Euclidean point-source distribution and Darboux wave equation -/

section EuclPointSourceDist

private lemma aestronglyMeasurable_euclPointSourceFun (p : E3) :
    AEStronglyMeasurable (fun z : Spacetime 3 ↦ (euclPointSourceFun p z : ℂ))
      volume := by
  have hmeas : Measurable (fun z : Spacetime 3 ↦ euclPointSourceFun p z) := by
    simp only [euclPointSourceFun_def]
    exact Measurable.ite (isClosed_le ((continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub
      continuous_const))) (WithLp.sndL 2 ℝ E3 ℝ).continuous |>.measurableSet)
      (continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const)
        |>.measurable.inv) measurable_const
  exact (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable

private lemma integrableOn_closedBall_norm_sub_inv (p : E3) (R : ℝ) :
    IntegrableOn (fun x : E3 ↦ ‖x - p‖⁻¹) (closedBall p R) volume := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.mpr hR]
  refine IntegrableOn.mono_set ?_ (closedBall_subset_ball (by linarith : R < R + 1))
  rw [integrableOn_fun_norm_sub_addHaar (f := fun y : ℝ ↦ y⁻¹), finrank_euclideanSpace_fin]
  have hcongr : EqOn (fun y : ℝ ↦ y ^ (3 - 1) • y⁻¹) (fun y ↦ y) (Ioo 0 (R + 1)) := fun y hy ↦ by
    change y ^ 2 * y⁻¹ = y; field_simp [hy.1.ne']
  exact (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun y hy ↦ (hcongr hy).symm) measurableSet_Ioo

private lemma integrableOn_closedBall_norm_sub_inv_sq (p : E3) (R : ℝ) :
    IntegrableOn (fun x : E3 ↦ (‖x - p‖ ^ 2)⁻¹) (closedBall p R) volume := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.mpr hR]
  refine IntegrableOn.mono_set ?_ (closedBall_subset_ball (by linarith : R < R + 1))
  rw [integrableOn_fun_norm_sub_addHaar (f := fun y : ℝ ↦ (y ^ 2)⁻¹),
    finrank_euclideanSpace_fin]
  have hcongr : EqOn (fun y : ℝ ↦ y ^ (3 - 1) • (y ^ 2)⁻¹) (fun _ ↦ 1) (Ioo 0 (R + 1)) :=
    fun y hy ↦ by change y ^ 2 * (y ^ 2)⁻¹ = 1; exact mul_inv_cancel₀ (pow_ne_zero 2 hy.1.ne')
  exact (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun y hy ↦ (hcongr hy).symm) measurableSet_Ioo

private lemma integrableOn_box_of_integrableOn_closedBall {f : E3 → ℝ} {R : ℝ} (M : ℝ) (p : E3)
    (hf : IntegrableOn f (closedBall p R) volume) :
    IntegrableOn (fun z : Spacetime 3 ↦ f z.fst)
      ((WithLp.ofLp) ⁻¹' (closedBall p R ×ˢ Icc (-M) M)) volume := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-M) M) volume :=
    continuousOn_const.integrableOn_Icc
  have hprod : IntegrableOn (fun q : E3 × ℝ ↦ f q.1) (closedBall p R ×ˢ Icc (-M) M)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; simpa [mul_one] using hf.mul_prod h1
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  exact ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integrableOn_comp_preimage
    e.measurableEmbedding).mpr hprod

private lemma compact_subset_spacetime_box (p : E3) {K : Set (Spacetime 3)}
    (hK : IsCompact K) :
    ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ K ⊆ (WithLp.ofLp) ⁻¹' (closedBall p R ×ˢ Icc (-M) M) := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (toLp 2 (p, (0 : ℝ)))
  refine ⟨max 0 B, max 0 B, le_max_left _ _, le_max_left _ _, fun z hz ↦ ?_⟩
  have hdist : ‖z - toLp 2 (p, (0 : ℝ))‖ ≤ B := by
    simpa only [mem_closedBall, dist_eq_norm] using hB hz
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (z - toLp 2 (p, (0 : ℝ)))
  have h1 : ‖z.fst - p‖ ≤ ‖z - toLp 2 (p, (0 : ℝ))‖ := by
    have hfst : (z - toLp 2 (p, (0 : ℝ))).fst = z.fst - p := rfl
    nlinarith [norm_nonneg (z.fst - p), norm_nonneg (z - toLp 2 (p, (0 : ℝ))),
      sq_nonneg ‖(z - toLp 2 (p, (0 : ℝ))).snd‖, hfst ▸ hsq]
  have h2 : |z.snd| ≤ ‖z - toLp 2 (p, (0 : ℝ))‖ := by
    have hsnd : ‖(z - toLp 2 (p, (0 : ℝ))).snd‖ = |z.snd| := by simp [Real.norm_eq_abs]
    nlinarith [abs_nonneg z.snd, norm_nonneg (z - toLp 2 (p, (0 : ℝ))),
      sq_nonneg ‖(z - toLp 2 (p, (0 : ℝ))).fst‖, hsnd ▸ hsq]
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact h1.trans (hdist.trans (le_max_right 0 B)),
    by rw [mem_Icc, ← abs_le]; exact h2.trans (hdist.trans (le_max_right 0 B))⟩

/-- The Euclidean point-source solution `z ↦ (euclPointSourceFun p z : ℂ)` is locally
integrable on `Spacetime 3`. -/
theorem locallyIntegrable_euclPointSourceFun (p : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.LocallyIntegrable
      (fun z : Spacetime 3 ↦ (euclPointSourceFun p z : ℂ))
      MeasureTheory.volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, M, _, _, hsub⟩ := compact_subset_spacetime_box p hK
  refine ((integrableOn_box_of_integrableOn_closedBall M p
    (integrableOn_closedBall_norm_sub_inv p R)).mono_set hsub).mono'
    (aestronglyMeasurable_euclPointSourceFun p).restrict (Eventually.of_forall fun z ↦ ?_)
  rw [Complex.norm_real, euclPointSourceFun_apply]
  split_ifs
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  · rw [norm_zero]; positivity

/-- On every compact set `K ⊆ Spacetime 3`, the Euclidean point-source solution belongs to
`L²(K, volume)`. -/
theorem memLp_two_euclPointSourceFun_of_isCompact (p : EuclideanSpace ℝ (Fin 3))
    {K : Set (Spacetime 3)} (hK : IsCompact K) :
    MeasureTheory.MemLp
      (fun z : Spacetime 3 ↦ (euclPointSourceFun p z : ℂ))
      2 (MeasureTheory.volume.restrict K) := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_euclPointSourceFun p).restrict]
  obtain ⟨R, M, _, _, hsub⟩ := compact_subset_spacetime_box p hK
  refine ((integrableOn_box_of_integrableOn_closedBall M p
    (integrableOn_closedBall_norm_sub_inv_sq p R)).mono_set hsub).mono'
    ((aestronglyMeasurable_euclPointSourceFun p).restrict.norm.pow 2)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, euclPointSourceFun_apply]
  split_ifs
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow]
  · simp

/-- The complex distribution on `Spacetime 3` induced by `euclPointSourceFun p`. -/
def euclPointSourceDist (p : EuclideanSpace ℝ (Fin 3)) :
    𝓓'((⊤ : Opens (Spacetime 3)), ℂ) :=
  Distribution.ofFun (⊤ : Opens (Spacetime 3))
    (fun z ↦ (euclPointSourceFun p z : ℂ)) MeasureTheory.volume ⊤

/-- Definitional unfolding of `euclPointSourceDist`. -/
theorem euclPointSourceDist_def (p : EuclideanSpace ℝ (Fin 3)) :
    euclPointSourceDist p = Distribution.ofFun (⊤ : Opens (Spacetime 3))
      (fun z ↦ (euclPointSourceFun p z : ℂ)) MeasureTheory.volume ⊤ := by
  rw [euclPointSourceDist]

/-- Evaluation of `euclPointSourceDist p` against a real test function on `Spacetime 3`. -/
@[simp, grind =]
theorem euclPointSourceDist_apply (p : EuclideanSpace ℝ (Fin 3))
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    euclPointSourceDist p φ =
      ∫ z : Spacetime 3, (φ z : ℂ) * (euclPointSourceFun p z : ℂ) := by
  rw [euclPointSourceDist_def,
    Distribution.ofFun_apply ((locallyIntegrable_euclPointSourceFun p).locallyIntegrableOn _)]
  simp [Complex.real_smul]

/-- The distribution `euclPointSourceDist p` vanishes on the past half-space `{z | z.snd < 0}`. -/
theorem isVanishingOn_euclPointSourceDist_lt_zero (p : EuclideanSpace ℝ (Fin 3)) :
    IsVanishingOn (euclPointSourceDist p) {z : Spacetime 3 | z.snd < 0} := fun φ hφ ↦ by
  rw [euclPointSourceDist_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport φ
  · simp [euclPointSourceFun_apply, not_le.mpr ((hφ hz).trans_le (norm_nonneg _))]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private lemma mem_dsupport_euclPointSourceDist_of_le (p : E3) {z : Spacetime 3}
    (hz : ‖z.fst - p‖ ≤ z.snd) : z ∈ dsupport (euclPointSourceDist p) := by
  rw [mem_dsupport_iff_not_isVanishingOn]; intro s hzs hs_open hvan
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open z hzs
  let u0 : E3 := EuclideanSpace.single 0 1
  let w : Spacetime 3 := if z.fst = p then toLp 2 (p + (ε / 4) • u0, z.snd + ε / 2)
    else toLp 2 (z.fst, z.snd + ε / 2)
  have hw_s : w ∈ s := hball <| by
    rw [Metric.mem_ball, dist_eq_norm]; dsimp only [w]; split_ifs with hzp
    · have hle := WithLp.prod_norm_le_norm_fst_add_norm_snd
        (toLp 2 (p + (ε / 4) • u0, z.snd + ε / 2) - z)
      have h1 : (toLp 2 (p + (ε / 4) • u0, z.snd + ε / 2) - z).fst = (ε / 4) • u0 := by simp [hzp]
      have h2 : (toLp 2 (p + (ε / 4) • u0, z.snd + ε / 2) - z).snd = ε / 2 := by simp
      rw [h1, h2, norm_smul, Real.norm_of_nonneg (by positivity), show ‖u0‖ = 1 by simp [u0],
        mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)] at hle; linarith
    · have hle := WithLp.prod_norm_le_norm_fst_add_norm_snd (toLp 2 (z.fst, z.snd + ε / 2) - z)
      have h1 : (toLp 2 (z.fst, z.snd + ε / 2) - z).fst = 0 := by simp
      have h2 : (toLp 2 (z.fst, z.snd + ε / 2) - z).snd = ε / 2 := by simp
      rw [h1, h2, norm_zero, zero_add, Real.norm_eq_abs, abs_of_pos (half_pos hε)] at hle; linarith
  let V : Set (Spacetime 3) := s ∩ ({q | ‖q.fst - p‖ < q.snd} ∩ {q | q.fst ≠ p})
  have hcnorm : Continuous (fun q : Spacetime 3 ↦ ‖q.fst - p‖) :=
    continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const)
  have hVo : IsOpen V := hs_open.inter <|
    (isOpen_lt hcnorm (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      (isClosed_singleton.preimage (WithLp.fstL 2 ℝ E3 ℝ).continuous).isOpen_compl
  have hw_V : w ∈ V := ⟨hw_s, by
    dsimp only [w]; split_ifs with hzp
    · have hz0 : 0 ≤ z.snd := (norm_nonneg _).trans hz
      change ‖(p + (ε / 4) • u0) - p‖ < z.snd + ε / 2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖u0‖ = 1 by simp [u0], mul_one]; linarith
    · change ‖z.fst - p‖ < z.snd + ε / 2; linarith, by
    dsimp only [w]; split_ifs with hzp
    · intro heq; have h0 : ((ε / 4) • u0 : E3) 0 = 0 := by
        simpa using congrArg (fun x : E3 ↦ x 0) (add_eq_left.mp heq)
      simp [u0, hε.ne'] at h0
    · exact hzp⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hVo w hw_V
  let fB : ContDiffBump w := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
    ⟨fB, fB.contDiff, fB.hasCompactSupport, subset_univ _⟩
  have htsupp : tsupport (φ : Spacetime 3 → ℝ) ⊆ V := by
    change tsupport (fB : Spacetime 3 → ℝ) ⊆ V; rw [fB.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change δ / 2 < δ; linarith)).trans hδV
  have h0 := hvan φ (htsupp.trans inter_subset_left)
  rw [euclPointSourceDist_apply] at h0
  have hreal : (∫ q : Spacetime 3, (φ q : ℂ) * (euclPointSourceFun p q : ℂ)) =
      ((∫ q : Spacetime 3, φ q * euclPointSourceFun p q : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [hreal, Complex.ofReal_eq_zero] at h0
  have hinv_cont : ContinuousOn (fun q : Spacetime 3 ↦ (‖q.fst - p‖)⁻¹) V :=
    hcnorm.continuousOn.inv₀ fun q hq ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq.2.2)
  have hsol_cont : ContinuousOn (fun q : Spacetime 3 ↦ euclPointSourceFun p q) V :=
    hinv_cont.congr fun q hq ↦ by
      have hq_lt : ‖q.fst - p‖ < q.snd := hq.2.1
      simp [euclPointSourceFun_apply, hq_lt.le]
  have hglob : Continuous
      (fun q : Spacetime 3 ↦ φ q * euclPointSourceFun p q) := by
    refine continuous_iff_continuousAt.mpr fun q ↦ ?_
    by_cases hq : q ∈ V
    · exact φ.contDiff.continuous.continuousAt.mul (hsol_cont.continuousAt (hVo.mem_nhds hq))
    · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hq (htsupp h)] with y hy
      simp [hy]
  have hint : Integrable (fun q ↦ φ q * euclPointSourceFun p q) volume :=
    hglob.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hnonneg : ∀ q : Spacetime 3, 0 ≤ φ q * euclPointSourceFun p q :=
    fun q ↦ mul_nonneg fB.nonneg (by rw [euclPointSourceFun_apply]; split_ifs <;> positivity)
  have hpos_w : 0 < φ w * euclPointSourceFun p w := by
    change 0 < fB w * euclPointSourceFun p w
    rw [fB.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_mul,
      euclPointSourceFun_apply]
    have hw_lt : ‖w.fst - p‖ < w.snd := hw_V.2.1
    have hw_ne : w.fst ≠ p := hw_V.2.2
    split_ifs with hle_w
    · exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
    · exact absurd hw_lt.le hle_w
  have hae0 : (fun q ↦ φ q * euclPointSourceFun p q) =ᵐ[volume.restrict univ] 0 := by
    rw [Measure.restrict_univ]; exact (integral_eq_zero_iff_of_nonneg hnonneg hint).mp h0
  exact hpos_w.ne' (Measure.eqOn_open_of_ae_eq hae0 isOpen_univ hglob.continuousOn
    continuousOn_const (mem_univ w))

/-- The distributional support of `euclPointSourceDist p` is the solid forward light cone
`{z : Spacetime 3 | ‖z.fst - p‖ ≤ z.snd}`. -/
theorem dsupport_euclPointSourceDist (p : EuclideanSpace ℝ (Fin 3)) :
    dsupport (euclPointSourceDist p) = {z : Spacetime 3 | ‖z.fst - p‖ ≤ z.snd} := by
  ext z; refine ⟨fun hz ↦ ?_, mem_dsupport_euclPointSourceDist_of_le p⟩
  by_contra hnot; rw [Set.mem_ofPred_eq, not_le] at hnot
  let U : Set (Spacetime 3) := {w | w.snd < ‖w.fst - p‖}
  have hUo : IsOpen U := isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous
    (continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const))
  have hvan : IsVanishingOn (euclPointSourceDist p) U := fun φ hφ ↦ by
    rw [euclPointSourceDist_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ tsupport φ
    · have hw_lt : w.snd < ‖w.fst - p‖ := hφ hw
      simp [euclPointSourceFun_apply, not_le.mpr hw_lt]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  exact Set.disjoint_left.mp ((Distribution.isVanishingOn_iff_disjoint_dsupport _ hUo).mp hvan)
    hnot hz

/-- The distribution `euclPointSourceDist p` is nonzero. -/
theorem euclPointSourceDist_ne_zero (p : EuclideanSpace ℝ (Fin 3)) :
    euclPointSourceDist p ≠ 0 := fun h0 ↦ by
  have hmem : toLp 2 (p, (0 : ℝ)) ∈ dsupport (euclPointSourceDist p) := by
    rw [dsupport_euclPointSourceDist]; simp
  rw [h0, (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ))).mpr rfl]
    at hmem
  exact hmem

private lemma testFunction_time_lineDeriv_eq_deriv (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t : ℝ) :
    (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (x, t)) = deriv (fun r ↦ φ (toLp 2 (x, r))) t := by
  have hd := φ.contDiff.differentiable (by simp) (toLp 2 (x, t))
  rw [TestFunction.lineDerivOp_apply, hd.lineDeriv_eq_fderiv]
  have hγ : HasDerivAt (fun r : ℝ ↦ toLp 2 (x, r)) spacetimeBasisTime t :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt t hγ).deriv.symm

private lemma testFunction_hasDerivAt_time (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t : ℝ) :
    HasDerivAt (fun r ↦ φ (toLp 2 (x, r)))
      ((∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (x, t))) t := by
  have hd := φ.contDiff.differentiable (by simp) (toLp 2 (x, t))
  have hγ : HasDerivAt (fun r : ℝ ↦ toLp 2 (x, r)) spacetimeBasisTime t :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  refine (hd.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  rw [TestFunction.lineDerivOp_apply, hd.lineDeriv_eq_fderiv]


private lemma spatial_wave_sum_eq_laplacian (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (x : E3) (t : ℝ) :
    (∑ i : Fin 3, (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) (toLp 2 (x, t))) =
      Δ (fun y : E3 ↦ φ (toLp 2 (y, t))) x := by
  let ι : E3 →L[ℝ] Spacetime 3 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E3 ℝ)
  have hslice_cinf : ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 ↦ φ (toLp 2 (y, t))) :=
    φ.contDiff.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const))
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (fun y : E3 ↦ φ (toLp 2 (y, t)))) x :=
    ((hslice_cinf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable one_ne_zero) x
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff_fd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  have h1 : ∀ w : E3, fderiv ℝ (fun y : E3 ↦ φ (toLp 2 (y, t))) w (EuclideanSpace.single i 1) =
      ∂_{spacetimeBasisSpatial i} φ (toLp 2 (w, t)) := fun w ↦ by
    have hγ : HasFDerivAt (fun y : E3 ↦ toLp 2 (y, t)) ι w :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp w
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const t w))
    have hcomp : fderiv ℝ (fun y : E3 ↦ φ (toLp 2 (y, t))) w =
        (fderiv ℝ (φ : Spacetime 3 → ℝ) (toLp 2 (w, t))).comp ι :=
      ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp w hγ).fderiv
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hcomp, ContinuousLinearMap.comp_apply]
    rfl
  simp_rw [h1]
  let ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial i} φ
  have hγx : HasFDerivAt (fun y : E3 ↦ toLp 2 (y, t)) ι x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have hcomp2 : fderiv ℝ (fun y : E3 ↦ ψ (toLp 2 (y, t))) x =
      (fderiv ℝ (ψ : Spacetime 3 → ℝ) (toLp 2 (x, t))).comp ι :=
    ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp x hγx).fderiv
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, hcomp2, ContinuousLinearMap.comp_apply]
  rfl

/-- Joint `C^∞` regularity in `(r, t)` of the spherical mean `r ↦ sphericalMean (g · t) r p` of a
jointly smooth function `g : ℝ³ → ℝ → ℝ`. -/
theorem contDiff_sphericalMean_uncurry {g : E3 → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (p : E3) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ sphericalMean (fun y ↦ g y q.2) q.1 p) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : (ℝ × ℝ) × E3 ↦ Function.uncurry g (p + w.1.1 • w.2, w.1.2)) univ :=
    ((hg.of_le (by simp)).comp (((contDiff_const.add
      ((contDiff_fst.comp contDiff_fst).smul contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
    (μ := (volume : Measure E3).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : sphere (0 : E3) 1 → E3)) (integrable_const (1 : ℝ))
    continuous_subtypeVal isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  have htop : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ ↦ sphericalMean (fun y ↦ g y q.2) q.1 p) := by
    convert (contDiff_const (c := ((volume : Measure E3).toSphere.real univ)⁻¹)).smul
      (contDiffOn_univ.mp hint) using 1
    funext q; simp [sphericalMean_eq_integral]
  exact contDiff_infty.mpr fun n ↦ htop.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Time derivative of the spherical mean of a spacetime test function equals the spherical mean of
its temporal directional derivative. -/
theorem hasDerivAt_sphericalMean_time (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (p : E3) (r t : ℝ) :
    HasDerivAt (fun s ↦ sphericalMean (fun y ↦ φ (toLp 2 (y, s))) r p)
      (sphericalMean
        (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) r p) t := by
  have hmap : ContDiff ℝ 1 (fun q : ℝ × E3 ↦ toLp 2 (p + r • q.2, q.1)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (((contDiff_const (c := p)).add ((contDiff_const (c := r)).smul contDiff_snd)).prodMk
        contDiff_fst)
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × E3 ↦ φ (toLp 2 (p + r • q.2, q.1))) univ :=
    ((φ.contDiff.of_le (by simp)).comp hmap).contDiffOn
  have hfd := hasFDerivAt_integral_smul_of_contDiffOn (μ := (volume : Measure E3).toSphere)
    (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : sphere (0 : E3) 1 → E3))
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF (x₀ := t) (fun _ ↦ mem_univ _)
  have hd : HasDerivAt (fun s ↦ sphericalMean (fun y ↦ φ (toLp 2 (y, s))) r p)
      ((((volume : Measure E3).toSphere.real univ)⁻¹ •
        ∫ θ : sphere (0 : E3) 1, (1 : ℝ) •
          fderiv ℝ (fun s ↦ φ (toLp 2 (p + r • (θ : E3), s))) t
            ∂(volume : Measure E3).toSphere) 1) t := by
    convert (hfd.const_smul ((volume : Measure E3).toSphere.real univ)⁻¹).hasDerivAt using 1
    funext s; simp [sphericalMean_eq_integral]
  refine hd.congr_deriv ?_
  rw [sphericalMean_eq_integral]; simp only [smul_apply, one_smul]; congr 1
  have hDcont := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF)
    isOpen_univ).continuousOn
  have hint_clm : Integrable
      (fun θ : sphere (0 : E3) 1 ↦ fderiv ℝ (fun s ↦ φ (toLp 2 (p + r • (θ : E3), s))) t)
      (volume : Measure E3).toSphere := by
    simpa only [one_smul] using integrable_smul_of_continuousOn
      (μ := (volume : Measure E3).toSphere) (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
      (integrable_const (1 : ℝ)) continuous_subtypeVal hDcont (x := t) (fun _ ↦ mem_univ _)
  rw [ContinuousLinearMap.integral_apply hint_clm 1]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    dsimp only; rw [(testFunction_hasDerivAt_time φ (p + r • (θ : E3)) t).hasFDerivAt.fderiv]; simp)

/-- Every real spacetime test function vanishes outside a bounded spatial ball around `p` and a
bounded time interval. -/
theorem exists_spacetime_support_bound (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (p : E3) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (x : E3) (t : ℝ), (R < ‖x - p‖ ∨ R < |t|) → φ (toLp 2 (x, t)) = 0 := by
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (toLp 2 (p, (0 : ℝ)))
  refine ⟨max 1 B, le_max_left 1 B, fun x t hout ↦ ?_⟩
  by_contra hne
  have hmem : ‖toLp 2 (x, t) - toLp 2 (p, (0 : ℝ))‖ ≤ B := by
    simpa only [mem_closedBall, dist_eq_norm] using hB (subset_tsupport φ hne)
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (x, t) - toLp 2 (p, (0 : ℝ)))
  have hfst : ‖(toLp 2 (x, t) - toLp 2 (p, (0 : ℝ))).fst‖ = ‖x - p‖ := rfl
  have hsnd : ‖(toLp 2 (x, t) - toLp 2 (p, (0 : ℝ))).snd‖ = |t| := by simp [Real.norm_eq_abs]
  rcases hout with hx | ht
  · nlinarith [norm_nonneg (x - p), norm_nonneg (toLp 2 (x, t) - toLp 2 (p, (0 : ℝ))),
      sq_nonneg |t|, hfst ▸ hsnd ▸ hsq, le_max_right 1 B, hmem]
  · nlinarith [abs_nonneg t, norm_nonneg (toLp 2 (x, t) - toLp 2 (p, (0 : ℝ))),
      sq_nonneg ‖x - p‖, hfst ▸ hsnd ▸ hsq, le_max_right 1 B, hmem]

/-- Polar-spherical decomposition of pairing a real spacetime test function against
`euclPointSourceFun p`. -/
theorem polar_integral_euclPointSourceFun (p : E3)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (∫ z : Spacetime 3, ψ z * euclPointSourceFun p z) =
      4 * Real.pi * ∫ r in Ioi (0 : ℝ),
        r * ∫ t in Ici r, sphericalMean (fun y ↦ ψ (toLp 2 (y, t))) r p := by
  obtain ⟨R, _, hψ_zero⟩ := exists_spacetime_support_bound ψ p
  let F : E3 × ℝ → ℝ := fun q ↦ ψ (toLp 2 q) * euclPointSourceFun p (toLp 2 q)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    refine ((ψ.contDiff.continuous.measurable.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.measurable).mul ?_
      ).aestronglyMeasurable
    simp only [euclPointSourceFun_def]
    exact Measurable.ite (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const))
      continuous_snd |>.measurableSet)
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable.inv measurable_const
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ψ.contDiff.continuous.continuousOn
  let Cψ := max 0 Mψ
  have hψ_bound : ∀ z : Spacetime 3, ‖ψ z‖ ≤ Cψ := fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · exact (hMψ z hz).trans (le_max_right 0 Mψ)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_left 0 Mψ
  have h1_Icc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-R) R) volume :=
    continuousOn_const.integrableOn_Icc
  have hF_int : Integrable F (volume.prod volume) := by
    have hbox : IntegrableOn (fun q : E3 × ℝ ↦ (Cψ * ‖q.1 - p‖⁻¹) * 1)
        (closedBall p R ×ˢ Icc (-R) R) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact ((integrableOn_closedBall_norm_sub_inv p R).const_mul Cψ).mul_prod h1_Icc
    refine ((hbox.congr_fun (fun _ _ ↦ mul_one _)
      (isClosed_closedBall.measurableSet.prod isClosed_Icc.measurableSet)).integrable_indicator
      (isClosed_closedBall.measurableSet.prod isClosed_Icc.measurableSet)).mono' hF_meas
      (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q ∈ closedBall p R ×ˢ Icc (-R) R
    · rw [indicator_of_mem hq]; dsimp only [F]; rw [norm_mul, euclPointSourceFun_apply]; split_ifs
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hψ_bound _) (inv_nonneg.mpr (norm_nonneg _))
      · rw [norm_zero, mul_zero]; positivity
    · rw [indicator_of_notMem hq]
      have h0 : ψ (toLp 2 q) = 0 := hψ_zero q.1 q.2 <| by
        rwa [mem_prod, mem_closedBall, dist_eq_norm, mem_Icc, ← abs_le, not_and_or, not_le,
          not_le] at hq
      simp [F, h0]
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have htrans : (∫ z : Spacetime 3, F (e z)) = ∫ q : E3 × ℝ, F q ∂(volume.prod volume) :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integral_comp
      e.measurableEmbedding F
  rw [show (∫ z : Spacetime 3, ψ z * euclPointSourceFun p z) =
    ∫ z, F (e z) from rfl, htrans, MeasureTheory.integral_prod _ hF_int]
  have hinner : ∀ x : E3, ∫ t : ℝ, F (x, t) =
      ‖x - p‖⁻¹ * ∫ t in Ici ‖x - p‖, ψ (toLp 2 (x, t)) := fun x ↦ by
    have hcongr : (fun t : ℝ ↦ F (x, t)) =
        (Ici ‖x - p‖).indicator (fun t ↦ ‖x - p‖⁻¹ * ψ (toLp 2 (x, t))) := funext fun t ↦ by
      dsimp only [F]; rw [euclPointSourceFun_apply]
      by_cases ht : ‖x - p‖ ≤ t <;> simp [ht, mul_comm]
    rw [hcongr, integral_indicator measurableSet_Ici, integral_const_mul]
  have hx_int : Integrable (fun x : E3 ↦ ‖x - p‖⁻¹ * ∫ t in Ici ‖x - p‖, ψ (toLp 2 (x, t)))
      volume := by simpa only [hinner] using hF_int.integral_prod_left
  simp_rw [hinner]
  rw [← integral_add_left_eq_self
    (fun x : E3 ↦ ‖x - p‖⁻¹ * ∫ t in Ici ‖x - p‖, ψ (toLp 2 (x, t))) p,
    integral_eq_integral_Ioi_integral_toSphere _ (hx_int.comp_add_left p)]
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  have hrad : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • ∫ θ : sphere (0 : E3) 1,
      (‖(p + r • (θ : E3)) - p‖⁻¹ *
        ∫ t in Ici ‖(p + r • (θ : E3)) - p‖, ψ (toLp 2 (p + r • (θ : E3), t)) ∂volume)
      ∂(volume : Measure E3).toSphere)
      (fun r : ℝ ↦ 4 * Real.pi *
        (r * ∫ t in Ici r, sphericalMean (fun y ↦ ψ (toLp 2 (y, t))) r p))
      (Ioi 0) := fun r (hr : 0 < r) ↦ by
    have hnorm : ∀ θ : sphere (0 : E3) 1, ‖(p + r • (θ : E3)) - p‖ = r := fun θ ↦ by
      rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hr.le]
    simp_rw [hnorm]; rw [integral_const_mul]
    change r ^ 2 * (r⁻¹ * ∫ θ : sphere (0 : E3) 1,
      (∫ t in Ici r, ψ (toLp 2 (p + r • (θ : E3), t)) ∂volume) ∂(volume : Measure E3).toSphere) = _
    rw [← mul_assoc, show r ^ 2 * r⁻¹ = r by field_simp [hr.ne']]
    have hprod_sph : Integrable (fun q : sphere (0 : E3) 1 × ℝ ↦
        (Ici r).indicator (fun t ↦ ψ (toLp 2 (p + r • (q.1 : E3), t))) q.2)
        ((volume : Measure E3).toSphere.prod volume) := by
      have hsph_c : IntegrableOn (fun _ : sphere (0 : E3) 1 ↦ Cψ) univ
          (volume : Measure E3).toSphere := (integrable_const Cψ).integrableOn
      have hsub_box : IntegrableOn (fun _ : sphere (0 : E3) 1 × ℝ ↦ Cψ * 1)
          (univ ×ˢ Icc (-R) R) ((volume : Measure E3).toSphere.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]; exact hsph_c.mul_prod h1_Icc
      refine ((hsub_box.congr_fun (fun _ _ ↦ mul_one Cψ)
        (MeasurableSet.univ.prod isClosed_Icc.measurableSet)).integrable_indicator
        (MeasurableSet.univ.prod isClosed_Icc.measurableSet)).mono' ?_
        (Eventually.of_forall fun q ↦ ?_)
      · have hc_sph : Continuous (fun q : sphere (0 : E3) 1 × ℝ ↦
            (p + r • (q.1 : E3), q.2)) := by fun_prop
        exact ((ψ.contDiff.continuous.measurable.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.measurable.comp
            hc_sph.measurable)).indicator (measurableSet_Ici.preimage measurable_snd)
          ).aestronglyMeasurable
      · by_cases hq2 : q.2 ∈ Icc (-R) R
        · have hmem : q ∈ (univ : Set (sphere (0 : E3) 1)) ×ˢ Icc (-R) R := ⟨trivial, hq2⟩
          rw [indicator_of_mem hmem]
          by_cases hIci : r ≤ q.2
          · rw [indicator_of_mem hIci]; exact hψ_bound _
          · rw [indicator_of_notMem hIci, norm_zero]; positivity
        · have hnot : q ∉ (univ : Set (sphere (0 : E3) 1)) ×ˢ Icc (-R) R := fun h ↦ hq2 h.2
          rw [indicator_of_notMem hnot]
          have h0 : ψ (toLp 2 (p + r • (q.1 : E3), q.2)) = 0 := hψ_zero _ _ <| Or.inr <| by
            rwa [mem_Icc, ← abs_le, not_le] at hq2
          simp [indicator_apply, h0]
    have hlhs_ind : (∫ θ : sphere (0 : E3) 1,
        (∫ t in Ici r, ψ (toLp 2 (p + r • (θ : E3), t)) ∂volume)
          ∂(volume : Measure E3).toSphere) =
        ∫ θ : sphere (0 : E3) 1,
          (∫ t : ℝ, (Ici r).indicator (fun s ↦ ψ (toLp 2 (p + r • (θ : E3), s))) t ∂volume)
            ∂(volume : Measure E3).toSphere :=
      integral_congr_ae (ae_of_all _ fun θ ↦ (integral_indicator measurableSet_Ici).symm)
    rw [hlhs_ind, ← MeasureTheory.integral_prod _ hprod_sph,
      MeasureTheory.integral_prod_symm _ hprod_sph]
    have hsm : ∀ t : ℝ, ∫ θ : sphere (0 : E3) 1, ψ (toLp 2 (p + r • (θ : E3), t))
        ∂(volume : Measure E3).toSphere =
        (4 * Real.pi) * sphericalMean (fun y ↦ ψ (toLp 2 (y, t))) r p := fun t ↦ by
      rw [sphericalMean_eq_integral, volume_toSphere_univ_of_finrank_three hdim,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hcongr_t : (fun t : ℝ ↦ ∫ θ : sphere (0 : E3) 1,
        (Ici r).indicator (fun s ↦ ψ (toLp 2 (p + r • (θ : E3), s))) t
        ∂(volume : Measure E3).toSphere) = (Ici r).indicator
          (fun t ↦ (4 * Real.pi) * sphericalMean (fun y ↦ ψ (toLp 2 (y, t))) r p) :=
      funext fun t ↦ by by_cases ht : r ≤ t <;> simp [ht, hsm t]
    rw [hcongr_t, integral_indicator measurableSet_Ici, integral_const_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_const_mul]

private lemma time_integral_euclPointSourceFun (p : E3)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (∫ z : Spacetime 3,
        (∂_{spacetimeBasisTime (n := 3)} (∂_{spacetimeBasisTime (n := 3)} φ)) z *
          euclPointSourceFun p z) =
      -(4 * Real.pi) * ∫ r in Ioi (0 : ℝ),
        r * sphericalMean
          (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, r))) r p := by
  let φ₁ := ∂_{spacetimeBasisTime (n := 3)} φ
  let φ₂ := ∂_{spacetimeBasisTime (n := 3)} φ₁
  rw [polar_integral_euclPointSourceFun p φ₂]
  have hcongr : EqOn
      (fun r : ℝ ↦ r * ∫ t in Ici r, sphericalMean (fun y ↦ φ₂ (toLp 2 (y, t))) r p)
      (fun r : ℝ ↦ -(r * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, r))) r p)) (Ioi 0) :=
    fun r (_ : 0 < r) ↦ by
      dsimp only
      obtain ⟨R₁, _, hφ₁_zero⟩ := exists_spacetime_support_bound φ₁ p
      obtain ⟨R₂, _, hφ₂_zero⟩ := exists_spacetime_support_bound φ₂ p
      let M₁ : ℝ → ℝ := fun t ↦ sphericalMean (fun y ↦ φ₁ (toLp 2 (y, t))) r p
      have hM₁_zero : Tendsto M₁ atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop R₁] with t ht
        dsimp only [M₁]; rw [sphericalMean_eq_integral]
        simp [hφ₁_zero _ t (Or.inr (ht.trans_le (le_abs_self t)))]
      have hM₂_sm : ContDiff ℝ ∞
          (fun t : ℝ ↦ sphericalMean (fun y ↦ φ₂ (toLp 2 (y, t))) r p) :=
        (contDiff_sphericalMean_uncurry (g := fun y t ↦ φ₂ (toLp 2 (y, t)))
          (φ₂.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p).comp
          (contDiff_const.prodMk contDiff_id)
      have hM₂_int : IntegrableOn
          (fun t ↦ sphericalMean (fun y ↦ φ₂ (toLp 2 (y, t))) r p) (Ioi r) := by
        refine (hM₂_sm.continuous.integrable_of_hasCompactSupport ?_).integrableOn
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₂) (b := R₂))
          fun t ht ↦ ?_
        rw [Function.mem_support] at ht; by_contra hout; apply ht
        rw [sphericalMean_eq_integral]
        have habs : R₂ < |t| := by rwa [mem_Icc, ← abs_le, not_le] at hout
        have hθ0 : ∀ θ : sphere (0 : E3) 1, φ₂ (toLp 2 (p + r • (θ : E3), t)) = 0 :=
          fun θ ↦ hφ₂_zero _ t (Or.inr habs)
        simp [hθ0]
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
        MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
          (fun t _ ↦ hasDerivAt_sphericalMean_time φ₁ p r t) hM₂_int hM₁_zero]
      change r * (0 - sphericalMean (fun y ↦ φ₁ (toLp 2 (y, r))) r p) = _; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_neg]; ring

private lemma integrable_sphericalMean_triangle (p : E3)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    Integrable (fun q : ℝ × ℝ ↦
      if 0 < q.1 ∧ q.1 ≤ q.2 then
        q.1 * sphericalMean (fun y ↦ ψ (toLp 2 (y, q.2))) q.1 p
      else 0) (volume.prod volume) := by
  obtain ⟨R, _, hsp_zero⟩ := exists_spacetime_support_bound ψ p
  have hM_cont : Continuous (fun q : ℝ × ℝ ↦
      q.1 * sphericalMean (fun y ↦ ψ (toLp 2 (y, q.2))) q.1 p) :=
    continuous_fst.mul (contDiff_sphericalMean_uncurry (g := fun y t ↦ ψ (toLp 2 (y, t)))
      (ψ.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p).continuous
  obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn hM_cont.continuousOn
  let CK := max 0 MK
  have hc1 : IntegrableOn (fun _ : ℝ ↦ CK) (Icc 0 R) volume := continuousOn_const.integrableOn_Icc
  have hc2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 R) volume :=
    continuousOn_const.integrableOn_Icc
  have hbox : IntegrableOn (fun _ : ℝ × ℝ ↦ CK * 1) (Icc 0 R ×ˢ Icc 0 R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact hc1.mul_prod hc2
  refine ((hbox.congr_fun (fun _ _ ↦ mul_one CK)
    (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet)).integrable_indicator
    (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet)).mono'
    (hM_cont.measurable.ite ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst continuous_snd).measurableSet) measurable_const
      |>.aestronglyMeasurable) (Eventually.of_forall fun q ↦ ?_)
  split_ifs with hcond
  · by_cases hq_box : q ∈ Icc 0 R ×ˢ Icc 0 R
    · rw [indicator_of_mem hq_box]; exact (hMK q hq_box).trans (le_max_right 0 MK)
    · rw [indicator_of_notMem hq_box, sphericalMean_eq_integral]
      have hθ0 : ∀ θ : sphere (0 : E3) 1, ψ (toLp 2 (p + q.1 • (θ : E3), q.2)) = 0 :=
        fun θ ↦ hsp_zero _ _ <| by
          by_cases h1 : q.1 ≤ R
          · right
            have hgt : R < q.2 := not_le.mp fun h2 ↦ hq_box ⟨⟨hcond.1.le, h1⟩,
              hcond.1.le.trans hcond.2, h2⟩
            exact hgt.trans_le (le_abs_self q.2)
          · left; rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hcond.1.le]; exact not_le.mp h1
      simp [hθ0]
  · rw [norm_zero]
    by_cases hq : q ∈ Icc 0 R ×ˢ Icc 0 R
    · rw [indicator_of_mem hq]; exact le_max_left 0 MK
    · rw [indicator_of_notMem hq]

private lemma space_integral_euclPointSourceFun (p : E3)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (∫ z : Spacetime 3,
        (∑ i : Fin 3, (∂_{spacetimeBasisSpatial i}
          (∂_{spacetimeBasisSpatial i} φ)) z) * euclPointSourceFun p z) =
      (4 * Real.pi) *
        ((∫ s in Ioi (0 : ℝ), deriv (fun u ↦ u *
            sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s) -
          ∫ s in Ici (0 : ℝ), φ (toLp 2 (p, s))) := by
  let φ_sp : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∑ i : Fin 3,
    ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)
  have hsum_apply : ∀ z : Spacetime 3,
      (∑ i : Fin 3, (∂_{spacetimeBasisSpatial i}
        (∂_{spacetimeBasisSpatial i} φ)) z) = φ_sp z := fun z ↦ by simp [φ_sp]
  simp_rw [hsum_apply]; rw [polar_integral_euclPointSourceFun p φ_sp]; congr 1
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hg₂_eq : ∀ x t, φ_sp (toLp 2 (x, t)) = Δ (fun y ↦ φ (toLp 2 (y, t))) x := fun x t ↦ by
    rw [← hsum_apply]
    exact spatial_wave_sum_eq_laplacian φ x t
  have hM_cont : Continuous (fun q : ℝ × ℝ ↦
      q.1 * sphericalMean (fun y ↦ φ_sp (toLp 2 (y, q.2))) q.1 p) :=
    continuous_fst.mul (contDiff_sphericalMean_uncurry (g := fun y t ↦ φ_sp (toLp 2 (y, t)))
      (φ_sp.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p).continuous
  let K : ℝ × ℝ → ℝ := fun q ↦ if 0 < q.1 ∧ q.1 ≤ q.2 then
    q.1 * sphericalMean (fun y ↦ φ_sp (toLp 2 (y, q.2))) q.1 p else 0
  have hK_int : Integrable K (volume.prod volume) := integrable_sphericalMean_triangle p φ_sp
  have hlhs_K : (∫ r in Ioi (0 : ℝ), r * ∫ t in Ici r,
      sphericalMean (fun y ↦ φ_sp (toLp 2 (y, t))) r p) = ∫ r : ℝ, ∫ t : ℝ, K (r, t) := by
    have hcongr : (fun r : ℝ ↦ ∫ t : ℝ, K (r, t)) = (Ioi (0 : ℝ)).indicator
        (fun r ↦ r * ∫ t in Ici r, sphericalMean (fun y ↦ φ_sp (toLp 2 (y, t))) r p) :=
      funext fun r ↦ by
        by_cases hr : 0 < r
        · rw [indicator_of_mem hr, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by
            dsimp only [K]; by_cases ht : r ≤ t <;> simp [hr, ht])
        · rw [indicator_of_notMem hr]
          exact integral_eq_zero_of_ae (ae_of_all _ fun t ↦ by dsimp only [K]; simp [hr])
    rw [hcongr, integral_indicator measurableSet_Ioi]
  rw [hlhs_K, ← MeasureTheory.integral_prod _ hK_int, MeasureTheory.integral_prod_symm _ hK_int]
  have hrhs_K : ∀ s : ℝ, ∫ r : ℝ, K (r, s) = (Ioi (0 : ℝ)).indicator (fun s ↦
      deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s -
        φ (toLp 2 (p, s))) s := fun s ↦ by
    by_cases hs : 0 < s
    · rw [indicator_of_mem hs]
      have hK_slice : (fun r : ℝ ↦ K (r, s)) = (Ioc 0 s).indicator
          (fun r ↦ r * sphericalMean (fun y ↦ φ_sp (toLp 2 (y, s))) r p) :=
        funext fun r ↦ by dsimp only [K]; by_cases hr : 0 < r ∧ r ≤ s <;> simp [hr]
      rw [hK_slice, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hs.le]
      let f_s : E3 → ℝ := fun y ↦ φ (toLp 2 (y, s))
      have hf_s : ContDiff ℝ 2 f_s := ((φ.contDiff.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))).of_le (by simp))
      have hdarb : ∀ r : ℝ, HasDerivAt
          (fun v ↦ deriv (fun u ↦ u * sphericalMean f_s u p) v)
          (r * sphericalMean (fun y ↦ φ_sp (toLp 2 (y, s))) r p) r := fun r ↦ by
        have hlap : Δ f_s = fun y ↦ φ_sp (toLp 2 (y, s)) := funext fun y ↦ (hg₂_eq y s).symm
        simpa only [hlap, smul_eq_mul] using
          hasDerivAt_deriv_mul_sphericalMean_three hdim hf_s p r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hdarb r)
        ((hM_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s)]
      have hM1 : ContDiff ℝ 1 (fun u ↦ sphericalMean f_s u p) :=
        (contDiff_sphericalMean (hf_s.of_le (by norm_num))).comp
          (contDiff_id.prodMk contDiff_const)
      have hprod : HasDerivAt (fun u ↦ u * sphericalMean f_s u p)
          (1 * sphericalMean f_s 0 p +
            0 * deriv (fun u ↦ sphericalMean f_s u p) 0) 0 :=
        (hasDerivAt_id 0).fun_mul (hM1.differentiable one_ne_zero 0).hasDerivAt
      rw [hprod.deriv, one_mul, zero_mul, add_zero, sphericalMean_zero_radius]
    · rw [indicator_of_notMem hs]
      exact integral_eq_zero_of_ae (ae_of_all _ fun r ↦ by
        have hnot : ¬ (0 < r ∧ r ≤ s) := fun h ↦ hs (h.1.trans_le h.2); simp [K, hnot])
  simp_rw [hrhs_K]; rw [integral_indicator measurableSet_Ioi]
  let H : ℝ × ℝ → ℝ := fun q ↦ q.1 * sphericalMean (fun y ↦ φ (toLp 2 (y, q.2))) q.1 p
  have hH_sm : ContDiff ℝ ∞ H := contDiff_fst.mul (contDiff_sphericalMean_uncurry
    (g := fun y t ↦ φ (toLp 2 (y, t)))
    (φ.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p)
  let D : ℝ → ℝ := fun s ↦
    deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s
  have hD_sm : ContDiff ℝ ∞ D := by
    have hD_eq : D = fun s ↦ fderiv ℝ H (s, s) (1, 0) := funext fun s ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ (u, s)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s s)
      exact (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (u, s)) s
        (hH_sm.differentiable (by simp) (s, s)).hasFDerivAt hp).deriv
    rw [hD_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hH_sm.fderiv_right (by simp))).comp (contDiff_id.prodMk contDiff_id)
  obtain ⟨Rφ, _, hφ_zero⟩ := exists_spacetime_support_bound φ p
  have hD_int : IntegrableOn D (Ioi 0) := by
    refine (hD_sm.continuous.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Rφ) (b := Rφ))
      fun s hs ↦ ?_
    rw [Function.mem_support] at hs; by_contra hout; apply hs
    have habs : Rφ < |s| := by rwa [mem_Icc, ← abs_le, not_le] at hout
    have h0 : ∀ u : ℝ, u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p = 0 := fun u ↦ by
      rw [sphericalMean_eq_integral]
      have hθ0 : ∀ θ : sphere (0 : E3) 1, φ (toLp 2 (p + u • (θ : E3), s)) = 0 :=
        fun θ ↦ hφ_zero (p + u • (θ : E3)) s (Or.inr habs)
      simp [hθ0]
    dsimp only [D]; simp [h0]
  have hφp_int : IntegrableOn (fun s ↦ φ (toLp 2 (p, s))) (Ioi 0) := by
    have hc : Continuous (fun s : ℝ ↦ φ (toLp 2 (p, s))) := φ.contDiff.continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    refine (hc.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Rφ) (b := Rφ))
      fun s hs ↦ ?_
    rw [Function.mem_support] at hs; by_contra hout; apply hs
    exact hφ_zero p s (Or.inr (by rwa [mem_Icc, ← abs_le, not_le] at hout))
  rw [integral_sub hD_int hφp_int, MeasureTheory.integral_Ici_eq_integral_Ioi]

private lemma integral_Ioi_sphericalMean_diag_add_eq_zero (p : E3)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (∫ s in Ioi (0 : ℝ), s * sphericalMean
        (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, s))) s p) +
      (∫ s in Ioi (0 : ℝ),
        deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s) = 0 := by
  let H : ℝ × ℝ → ℝ := fun q ↦ q.1 * sphericalMean (fun y ↦ φ (toLp 2 (y, q.2))) q.1 p
  have hH_sm : ContDiff ℝ ∞ H := contDiff_fst.mul (contDiff_sphericalMean_uncurry
    (g := fun y t ↦ φ (toLp 2 (y, t)))
    (φ.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p)
  let diagH : ℝ → ℝ := fun s ↦ H (s, s)
  have hdiag_deriv : ∀ s : ℝ, HasDerivAt diagH
      (s * sphericalMean (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, s))) s p +
        deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s) s :=
    fun s ↦ by
      have hd1 := ((hH_sm.comp (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable
        (by simp) s).hasDerivAt
      have hd2 := (hasDerivAt_sphericalMean_time φ p s s).const_mul s
      have hp10 : HasDerivAt (fun u : ℝ ↦ (u, s)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s s)
      have hp01 : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s s).prodMk (hasDerivAt_id s)
      have hp11 : HasDerivAt (fun t : ℝ ↦ (t, t)) ((1 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_id s)
      have hH_fd := (hH_sm.differentiable (by simp) (s, s)).hasFDerivAt
      have h10 := (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (u, s)) s hH_fd hp10).unique hd1
      have h01 := (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (s, t)) s hH_fd hp01).unique hd2
      refine (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) s hH_fd hp11).congr_deriv ?_
      have hsplit : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      rw [hsplit, map_add, h10, h01, add_comm]; rfl
  obtain ⟨Rφ, hRφ1, hφ_zero⟩ := exists_spacetime_support_bound φ p
  have hdiag_zero_out : ∀ s : ℝ, Rφ < |s| → diagH s = 0 := fun s hs ↦ by
    dsimp only [diagH, H]; rw [sphericalMean_eq_integral]
    have hθ0 : ∀ θ : sphere (0 : E3) 1, φ (toLp 2 (p + s • (θ : E3), s)) = 0 :=
      fun θ ↦ hφ_zero (p + s • (θ : E3)) s (Or.inr hs)
    simp [hθ0]
  have hdiag_tendsto : Tendsto diagH atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop Rφ] with s hs
    exact (hdiag_zero_out s (hs.trans_le (le_abs_self s))).symm
  let φ₁ := ∂_{spacetimeBasisTime (n := 3)} φ
  obtain ⟨R₁, _, hφ₁_zero⟩ := exists_spacetime_support_bound φ₁ p
  have hint1 : IntegrableOn
      (fun s ↦ s * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, s))) s p) (Ioi 0) := by
    have hf1_sm : ContDiff ℝ ∞
        (fun s ↦ s * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, s))) s p) :=
      contDiff_id.mul ((contDiff_sphericalMean_uncurry (g := fun y t ↦ φ₁ (toLp 2 (y, t)))
        (φ₁.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p).comp
        (contDiff_id.prodMk contDiff_id))
    refine (hf1_sm.continuous.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₁) (b := R₁))
      fun s hs ↦ ?_
    rw [Function.mem_support] at hs; by_contra hout; apply hs
    rw [sphericalMean_eq_integral]
    have habs : R₁ < |s| := by rwa [mem_Icc, ← abs_le, not_le] at hout
    have hθ0 : ∀ θ : sphere (0 : E3) 1, φ₁ (toLp 2 (p + s • (θ : E3), s)) = 0 :=
      fun θ ↦ hφ₁_zero (p + s • (θ : E3)) s (Or.inr habs)
    simp [hθ0]
  have hint_diag : IntegrableOn (deriv diagH) (Ioi 0) := by
    have hdiag_sm : ContDiff ℝ ∞ diagH := hH_sm.comp (contDiff_id.prodMk contDiff_id)
    refine ((hdiag_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Rφ) (b := Rφ))
      fun s hs ↦ ?_
    rw [Function.mem_support] at hs; by_contra hout; apply hs
    have hev : diagH =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hout
      rcases hout with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with t ht
        have ht_lt : t < -Rφ := ht
        have ht_neg : t < 0 := by linarith
        exact hdiag_zero_out t (by rw [abs_of_neg ht_neg]; linarith)
      · filter_upwards [Ioi_mem_nhds hgt] with t ht
        exact hdiag_zero_out t ((ht : Rφ < t).trans_le (le_abs_self t))
    rw [hev.deriv_eq, deriv_const]
  have hint2 : IntegrableOn
      (fun s ↦ deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s)
      (Ioi 0) := by
    have heq : (fun s ↦ deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s)
        = fun s ↦ deriv diagH s - s * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, s))) s p :=
      funext fun s ↦ by rw [(hdiag_deriv s).deriv]; ring
    rw [heq]; exact hint_diag.sub hint1
  rw [← integral_add hint1 hint2]
  have hd_eq : (fun s ↦ s * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, s))) s p +
      deriv (fun u ↦ u * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s) =
      deriv diagH := funext fun s ↦ (hdiag_deriv s).deriv.symm
  rw [hd_eq, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ (hdiag_deriv s).congr_deriv (hdiag_deriv s).deriv.symm) hint_diag hdiag_tendsto,
    show diagH 0 = 0 by dsimp [diagH, H]; simp, sub_self]

/-- The Euclidean point-source distribution solves the global distributional wave equation
`□ U_{p,Eucl} = 4π H(t) δ(x - p)` on `Spacetime 3`. -/
theorem acousticWaveOpDist_euclPointSourceDist (p : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOpDist (A := fun _ ↦ (1 : M3)) (b := fun _ ↦ (0 : E3))
      (c := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      contDiff_const (euclPointSourceDist p) =
    ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p := by
  ext φ; let U := euclPointSourceDist p
  rw [acousticWaveOpDist_apply]
  have hsmul0 : ∀ {f : E3 → ℝ} (_hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x = 0)
      (T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)),
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        (f ∘ WithLp.fstL 2 ℝ E3 ℝ) T φ = 0 :=
    fun {f} hf hf0 T ↦ by
      rw [Distribution.smulLeftCLM_apply_apply]
      have h0 : TestFunction.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℝ ⊤
          (f ∘ WithLp.fstL 2 ℝ E3 ℝ) φ = 0 := by
        ext z
        simp [TestFunction.smulLeftCLM_apply_apply (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff),
          hf0 z.fst]
      rw [h0, map_zero]
  have hsmul1 : ∀ {f : E3 → ℝ} (_hf : ContDiff ℝ ∞ f) (hf1 : ∀ x, f x = 1)
      (T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)),
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        (f ∘ WithLp.fstL 2 ℝ E3 ℝ) T φ = T φ :=
    fun hf hf1 T ↦ by
      rw [Distribution.smulLeftCLM_apply_apply]
      congr 1; ext z
      simp [TestFunction.smulLeftCLM_apply_apply (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff),
        hf1 z.fst]
  have hA_sum : (∑ i : Fin 3, ∑ j : Fin 3,
      (Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        ((fun _ ↦ (1 : M3) i j) ∘ WithLp.fstL 2 ℝ E3 ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U))) φ) =
      ∑ i : Fin 3, U (∂_{spacetimeBasisSpatial i}
        (∂_{spacetimeBasisSpatial i} φ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hsmul1 (contDiff_const (c := (1 : M3) i i)) (fun _ ↦ Matrix.one_apply_eq i)]
      simp [lineDerivOp_apply_apply]
    · exact fun j _ hji ↦
        hsmul0 (contDiff_const (c := (1 : M3) i j)) (fun _ ↦ Matrix.one_apply_ne' hji) _
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hb_sum : (∑ i : Fin 3,
      (Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        ((fun _ ↦ (0 : E3) i) ∘ WithLp.fstL 2 ℝ E3 ℝ)
        (∂_{spacetimeBasisSpatial i} U)) φ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hsmul0 (contDiff_const (c := (0 : E3) i)) (fun _ ↦ rfl) _
  have htime2 : (∂_{spacetimeBasisTime (n := 3)} (∂_{spacetimeBasisTime (n := 3)} U) :
      𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) φ =
      U (∂_{spacetimeBasisTime (n := 3)} (∂_{spacetimeBasisTime (n := 3)} φ)) := by
    simp [lineDerivOp_apply_apply]
  have hc_term : Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
      ((fun _ ↦ (0 : ℝ)) ∘ WithLp.fstL 2 ℝ E3 ℝ) U φ = 0 :=
    hsmul0 (contDiff_const (c := (0 : ℝ))) (fun _ ↦ rfl) _
  rw [hc_term, sub_zero, hb_sum, sub_zero, hA_sum, htime2, ← map_sum, euclPointSourceDist_apply,
    euclPointSourceDist_apply]
  have hcast1 : (∫ z : Spacetime 3,
      ((∂_{spacetimeBasisTime (n := 3)} (∂_{spacetimeBasisTime (n := 3)} φ)) z : ℂ) *
        (euclPointSourceFun p z : ℂ)) =
      ((∫ z : Spacetime 3,
        (∂_{spacetimeBasisTime (n := 3)} (∂_{spacetimeBasisTime (n := 3)} φ)) z *
          euclPointSourceFun p z : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  have hcast2 : (∫ z : Spacetime 3,
      ((∑ i : Fin 3, ∂_{spacetimeBasisSpatial i}
        (∂_{spacetimeBasisSpatial i} φ)) z : ℂ) *
        (euclPointSourceFun p z : ℂ)) =
      ((∫ z : Spacetime 3,
        (∑ i : Fin 3, (∂_{spacetimeBasisSpatial i}
          (∂_{spacetimeBasisSpatial i} φ)) z) *
          euclPointSourceFun p z : ℝ) : ℂ) := by
    have hsum_z : ∀ z : Spacetime 3, (∑ i : Fin 3, ∂_{spacetimeBasisSpatial i}
        (∂_{spacetimeBasisSpatial i} φ)) z = ∑ i : Fin 3,
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) z :=
      fun z ↦ by simp
    simp_rw [hsum_z, ← Complex.ofReal_mul]; exact integral_ofReal
  have hrhs_cast : (((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p) φ =
      ((4 * Real.pi * ∫ t in Ici (0 : ℝ), φ (toLp 2 (p, t)) : ℝ) : ℂ) := by
    rw [smul_apply, pointSourceImpulse_apply, smul_eq_mul]
    have hint_c : (∫ t in Ici (0 : ℝ), (φ (toLp 2 (p, t)) : ℂ)) =
        ((∫ t in Ici (0 : ℝ), φ (toLp 2 (p, t)) : ℝ) : ℂ) := integral_ofReal
    rw [hint_c, ← Complex.ofReal_mul]
  rw [hcast1, hcast2, hrhs_cast, ← Complex.ofReal_sub]; congr 1
  rw [time_integral_euclPointSourceFun p φ, space_integral_euclPointSourceFun p φ]
  have h4pi : (4 * Real.pi) * ((∫ s in Ioi (0 : ℝ), s * sphericalMean
      (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, s))) s p) +
      (∫ s in Ioi (0 : ℝ), deriv (fun u ↦ u *
        sphericalMean (fun y ↦ φ (toLp 2 (y, s))) u p) s)) = 0 := by
    rw [integral_Ioi_sphericalMean_diag_add_eq_zero p φ, mul_zero]
  linarith [h4pi]


end EuclPointSourceDist

end TauCeti

end
