/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Sturm
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Regular Sturm–Liouville Operators and Weak-to-Classical Regularity

Regular Sturm–Liouville boundary-value problems on `[a, b]` (`a < b`):
`-(p u')' + q u = w g`, `u(a) = u(b) = 0`, with continuous `p, w > 0` and `q ≥ 0`.

## Main declarations

* `SturmLiouville.RegularOperator`, `pMin`, `pMax`, `wMin`, `wMax`, `qMax`, `pInvEssSup_eq`.
* `weightedMeasure`, `WeightedL2`, `IntervalW120`, `l2Equiv`, `inner_weightedL2_eq_integral`,
  `valueWeightedL`, `isCompactOperator_valueWeightedL`, `denseRange_valueWeightedL`,
  `injective_valueWeightedL`, `valueWeightedL_ne_zero`, `not_finiteDimensional_weightedL2`.
* `energyForm`, `norm_value_sq_le_interval_sq_mul_norm_gradient_sq`, `isCoercive_energyForm`,
  `abs_intervalRepresentativeL_sq_le_energyForm`, `norm_intervalRepresentativeL_le_sqrt_energy`,
  `solutionMap`, `solutionOp`.
* `toWeightedL2`, `constOneWeightedL2`, `exists_quasiDeriv_of_solutionMap`,
  `isSturmLiouvilleSolOn_of_weakEigenpair`, `contDiffOn_two_of_solutionMap`,
  `solutionMap_eq_of_quasiDeriv`.
* `nonneg_of_weak_nonneg`, `landscape_pos_Ioo`, `eigenfunction_abs_le_mul_landscape`.
* `constLaplacianOp`, `not_mem_w1p0Submodule_const_one`.

## References

* Mirza Karamehmedović, Faouzi Triki, *Localization and the landscape function for regular
  Sturm-Liouville operators*, arXiv:2306.16137 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval

namespace SturmLiouville

/-! ### 1. Regular Sturm–Liouville Operators and Compact Extrema -/

/-- A regular Sturm–Liouville differential operator `-(p u')' + q u` on `[a, b]` (`a < b`) with
weight `w`, where `p, w, q` are continuous on `[a, b]`, `p, w > 0`, and `q ≥ 0`. -/
@[ext]
structure RegularOperator (a b : ℝ) where
  /-- Diffusion/principal coefficient `p`. -/
  p : ℝ → ℝ
  /-- Spectral weight coefficient `w`. -/
  w : ℝ → ℝ
  /-- Potential coefficient `q`. -/
  q : ℝ → ℝ
  /-- Strict ordering of the interval endpoints. -/
  hab : a < b
  /-- Continuity of `p` on `[a, b]`. -/
  hp_cont : ContinuousOn p (Icc a b)
  /-- Continuity of `w` on `[a, b]`. -/
  hw_cont : ContinuousOn w (Icc a b)
  /-- Continuity of `q` on `[a, b]`. -/
  hq_cont : ContinuousOn q (Icc a b)
  /-- Strict positivity of `p` on `[a, b]`. -/
  hp_pos : ∀ x ∈ Icc a b, 0 < p x
  /-- Strict positivity of `w` on `[a, b]`. -/
  hw_pos : ∀ x ∈ Icc a b, 0 < w x
  /-- Nonnegativity of `q` on `[a, b]`. -/
  hq_nonneg : ∀ x ∈ Icc a b, 0 ≤ q x

namespace RegularOperator

section Extrema

variable {a b : ℝ}

/-- Minimum value of `L.p` on `[a, b]`. -/
def pMin (L : RegularOperator a b) : ℝ :=
  L.p (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hp_cont).choose

private lemma exists_p_eq_pMin (L : RegularOperator a b) : ∃ x ∈ Icc a b, L.p x = L.pMin :=
  let h := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hp_cont
  ⟨h.choose, h.choose_spec.1, rfl⟩

/-- `L.pMin` is strictly positive. -/
theorem pMin_pos (L : RegularOperator a b) : 0 < L.pMin :=
  let ⟨x, hx, hfx⟩ := L.exists_p_eq_pMin; hfx ▸ L.hp_pos x hx

/-- `L.pMin` bounds `L.p` below on `[a, b]`. -/
theorem pMin_le (L : RegularOperator a b) {x : ℝ} (hx : x ∈ Icc a b) : L.pMin ≤ L.p x :=
  (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hp_cont).choose_spec.2 hx

/-- Maximum value of `L.p` on `[a, b]`. -/
def pMax (L : RegularOperator a b) : ℝ :=
  L.p (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hp_cont).choose

/-- `L.pMax` bounds `L.p` above on `[a, b]`. -/
theorem le_pMax (L : RegularOperator a b) {x : ℝ} (hx : x ∈ Icc a b) : L.p x ≤ L.pMax :=
  (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hp_cont).choose_spec.2 hx

/-- Minimum value of `L.w` on `[a, b]`. -/
def wMin (L : RegularOperator a b) : ℝ :=
  L.w (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hw_cont).choose

/-- `L.wMin` is strictly positive. -/
theorem wMin_pos (L : RegularOperator a b) : 0 < L.wMin :=
  let h := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hw_cont
  L.hw_pos h.choose h.choose_spec.1

/-- `L.wMin` bounds `L.w` below on `[a, b]`. -/
theorem wMin_le (L : RegularOperator a b) {x : ℝ} (hx : x ∈ Icc a b) : L.wMin ≤ L.w x :=
  (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr L.hab.le) L.hw_cont).choose_spec.2 hx

/-- Maximum value of `L.w` on `[a, b]`. -/
def wMax (L : RegularOperator a b) : ℝ :=
  L.w (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hw_cont).choose

/-- `L.wMax` bounds `L.w` above on `[a, b]`. -/
theorem le_wMax (L : RegularOperator a b) {x : ℝ} (hx : x ∈ Icc a b) : L.w x ≤ L.wMax :=
  (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hw_cont).choose_spec.2 hx

/-- Maximum value of `L.q` on `[a, b]`. -/
def qMax (L : RegularOperator a b) : ℝ :=
  L.q (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hq_cont).choose

/-- `L.qMax` is nonnegative. -/
theorem qMax_nonneg (L : RegularOperator a b) : 0 ≤ L.qMax :=
  let h := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hq_cont
  L.hq_nonneg h.choose h.choose_spec.1

/-- `L.qMax` bounds `L.q` above on `[a, b]`. -/
theorem le_qMax (L : RegularOperator a b) {x : ℝ} (hx : x ∈ Icc a b) : L.q x ≤ L.qMax :=
  (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr L.hab.le) L.hq_cont).choose_spec.2 hx

/-- The `L^∞((a, b))` essential supremum of `(L.p)⁻¹` equals `(L.pMin)⁻¹`. -/
theorem pInvEssSup_eq (L : RegularOperator a b) :
    eLpNorm (fun x ↦ (L.p x)⁻¹) ⊤ (volume.restrict (Ioo a b)) = ENNReal.ofReal (L.pMin)⁻¹ := by
  have hinv_cont : ContinuousOn (fun x ↦ (L.p x)⁻¹) (Icc a b) :=
    L.hp_cont.inv₀ fun x hx ↦ (L.hp_pos x hx).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ (L.p x)⁻¹) (volume.restrict (Ioo a b)) :=
    (hinv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr (L.hp_pos x hxIcc))]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ L.pMin_pos (L.pMin_le hxIcc))
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := L.exists_p_eq_pMin
    have hlt_x₀ : essSup (fun x ↦ ‖(L.p x)⁻¹‖ₑ) (volume.restrict (Ioo a b)) < ‖(L.p x₀)⁻¹‖ₑ := by
      rwa [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr (L.hp_pos x₀ hx₀)), hx₀_eq]
    have hev : ∀ᶠ x in 𝓝[Icc a b] x₀,
        essSup (fun y ↦ ‖(L.p y)⁻¹‖ₑ) (volume.restrict (Ioo a b)) < ‖(L.p x)⁻¹‖ₑ :=
      ((continuous_eNorm.comp_continuousOn hinv_cont).continuousWithinAt hx₀).eventually
        (eventually_gt_nhds hlt_x₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨y, hyI, hyd⟩ := Metric.mem_closure_iff.mp ((closure_Ioo L.hab.ne).symm ▸ hx₀) δ hδ
    have hpos_meas : 0 < volume (Metric.ball x₀ δ ∩ Ioo a b) :=
      (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume
        ⟨y, Metric.mem_ball.mpr (by simpa [Real.dist_eq, dist_comm] using hyd), hyI⟩
    have h_ae : ∀ᵐ z ∂volume, z ∈ Ioo a b →
        ‖(L.p z)⁻¹‖ₑ ≤ essSup (fun u ↦ ‖(L.p u)⁻¹‖ₑ) (volume.restrict (Ioo a b)) :=
      (ae_restrict_iff' measurableSet_Ioo).mp (ENNReal.ae_le_essSup _)
    have hzero : volume (Metric.ball x₀ δ ∩ Ioo a b) = 0 := by
      refine measure_mono_null (fun z ⟨hzB, hzI⟩ ↦ ?_) (ae_iff.mp h_ae)
      simp only [Set.mem_ofPred_eq, not_forall, not_le]
      exact ⟨hzI, hball ⟨hzB, Ioo_subset_Icc_self hzI⟩⟩
    exact hpos_meas.ne' hzero

end Extrema

/-! ### 2. Weighted `L²_w(a, b)` and `W^{1,2}_0(a, b)` -/

section WeightedL2

variable {a b : ℝ}

/-- Weighted Lebesgue measure `w(x) dx` restricted to `(a, b)`. -/
def weightedMeasure (L : RegularOperator a b) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (L.w x))

/-- Definitional formula for `weightedMeasure`. -/
theorem weightedMeasure_def (L : RegularOperator a b) :
    L.weightedMeasure =
      (volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (L.w x)) := rfl

/-- Upper domination of `weightedMeasure` by a constant multiple of restricted Lebesgue volume. -/
theorem weightedMeasure_le_smul (L : RegularOperator a b) :
    L.weightedMeasure ≤ ENNReal.ofReal L.wMax • volume.restrict (Ioo a b) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [weightedMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono_ae (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx _
  exact ENNReal.ofReal_le_ofReal (L.le_wMax (Ioo_subset_Icc_self hx))

/-- Lower domination of restricted Lebesgue volume by a constant multiple of `weightedMeasure`. -/
theorem volume_restrict_le_smul_weightedMeasure (L : RegularOperator a b) :
    volume.restrict (Ioo a b) ≤ ENNReal.ofReal (L.wMin)⁻¹ • L.weightedMeasure := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [weightedMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : (volume.restrict (Ioo a b)) s = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume.restrict (Ioo a b) := by
    rw [setLIntegral_one]
  rw [h1]
  refine setLIntegral_mono_ae (aemeasurable_const.mul
    ((((L.hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).aemeasurable.ennreal_ofReal).mono_measure Measure.restrict_le_self)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr L.wMin_pos.le)]
  exact ENNReal.one_le_ofReal.mpr <| (inv_mul_cancel₀ L.wMin_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (L.wMin_le (Ioo_subset_Icc_self hx)) (inv_nonneg.mpr L.wMin_pos.le))

/-- The weighted Lebesgue measure on `(a, b)` is finite. -/
instance instIsFiniteMeasureWeightedMeasure (L : RegularOperator a b) :
    IsFiniteMeasure L.weightedMeasure := by
  refine ⟨lt_of_le_of_lt (L.weightedMeasure_le_smul Set.univ) ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Equivalence of almost-everywhere predicates under `L.weightedMeasure` and `volume` on `(a, b)`.
-/
theorem ae_weightedMeasure_iff (L : RegularOperator a b) {P : ℝ → Prop} :
    (∀ᵐ x ∂L.weightedMeasure, P x) ↔ (∀ᵐ x ∂volume.restrict (Ioo a b), P x) := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have h := L.volume_restrict_le_smul_weightedMeasure {x | ¬ P x}
    rw [smul_apply, ae_iff.mp hP, smul_zero] at h
    exact ae_iff.mpr (le_antisymm h zero_le)
  · have h := L.weightedMeasure_le_smul {x | ¬ P x}
    rw [smul_apply, ae_iff.mp hP, smul_zero] at h
    exact ae_iff.mpr (le_antisymm h zero_le)

/-- Weighted `L²_w(a, b)` space with respect to `L.weightedMeasure`. -/
abbrev WeightedL2 (L : RegularOperator a b) := Lp ℝ 2 L.weightedMeasure

/-- Canonical continuous linear equivalence `L²(a, b) ≃L[ℝ] L²_w(a, b)`. -/
def l2Equiv (L : RegularOperator a b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) ≃L[ℝ] L.WeightedL2 :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top L.weightedMeasure_le_smul)
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top L.volume_restrict_le_smul_weightedMeasure)
    (ContinuousLinearMap.ext fun f ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        L.weightedMeasure_le_smul _).trans <|
      (L.ae_weightedMeasure_iff).mpr <|
        Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
          L.volume_restrict_le_smul_weightedMeasure f)
    (ContinuousLinearMap.ext fun f ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        L.volume_restrict_le_smul_weightedMeasure _).trans <|
      (L.ae_weightedMeasure_iff).mp <|
        Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top L.weightedMeasure_le_smul f)

/-- Almost everywhere under `L.weightedMeasure`, `L.l2Equiv f` agrees with `f`. -/
theorem coeFn_l2Equiv_ae (L : RegularOperator a b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (L.l2Equiv f : ℝ → ℝ) =ᵐ[L.weightedMeasure] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top L.weightedMeasure_le_smul f

/-- Almost everywhere on `(a, b)`, `L.l2Equiv.symm f` agrees with `f`. -/
theorem coeFn_l2Equiv_symm_ae (L : RegularOperator a b) (f : L.WeightedL2) :
    (L.l2Equiv.symm f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    L.volume_restrict_le_smul_weightedMeasure f

/-- Integral formula for the inner product on `L²_w(a, b)`. -/
theorem inner_weightedL2_eq_integral (L : RegularOperator a b) (f g : L.WeightedL2) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x * L.w x := by
  let f₀ : ℝ → ℝ := L.l2Equiv.symm f
  let g₀ : ℝ → ℝ := L.l2Equiv.symm g
  have h1 : ⟪f, g⟫_ℝ = ∫ x, f₀ x * g₀ x ∂L.weightedMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(L.ae_weightedMeasure_iff).mpr (L.coeFn_l2Equiv_symm_ae f),
      (L.ae_weightedMeasure_iff).mpr (L.coeFn_l2Equiv_symm_ae g)] with x hf hg
    have hfx : f x = f₀ x := hf.symm
    have hgx : g x = g₀ x := hg.symm
    rw [hfx, hgx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have h2 : ∫ x, f₀ x * g₀ x ∂L.weightedMeasure =
      ∫ x in Ioo a b, ENNReal.toReal (ENNReal.ofReal (L.w x)) • (f₀ x * g₀ x) := by
    rw [weightedMeasure_def]
    exact integral_withDensity_eq_integral_toReal_smul₀
      (((L.hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ f₀ x * g₀ x)
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_l2Equiv_symm_ae f, L.coeFn_l2Equiv_symm_ae g,
    ae_restrict_mem measurableSet_Ioo] with x hf hg hx
  have hfx : f₀ x = f x := hf
  have hgx : g₀ x = g x := hg
  rw [hfx, hgx, ENNReal.toReal_ofReal (L.hw_pos x (Ioo_subset_Icc_self hx)).le, smul_eq_mul]
  ring

end WeightedL2

end RegularOperator

/-- One-dimensional zero-boundary Sobolev space `W^{1,2}_0(a, b)` on `(a, b)`. -/
abbrev IntervalW120 (a b : ℝ) := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2

namespace RegularOperator

section ValueEmbedding

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {a b : ℝ}

/-- Canonical embedding `W^{1,2}_0(a, b) →L[ℝ] L²_w(a, b)`. -/
def valueWeightedL (L : RegularOperator a b) : IntervalW120 a b →L[ℝ] L.WeightedL2 :=
  L.l2Equiv.toContinuousLinearMap.comp TauCeti.W1p0.valueL

/-- Definitional expansion of `valueWeightedL`. -/
theorem valueWeightedL_def (L : RegularOperator a b) :
    L.valueWeightedL = L.l2Equiv.toContinuousLinearMap.comp TauCeti.W1p0.valueL := rfl

/-- Almost everywhere on `(a, b)`, `L.valueWeightedL u` agrees with `TauCeti.W1p.value u.1`. -/
theorem coeFn_valueWeightedL_ae (L : RegularOperator a b) (u : IntervalW120 a b) :
    (L.valueWeightedL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] TauCeti.W1p.value u.val := by
  rw [valueWeightedL_def, ContinuousLinearMap.comp_apply, TauCeti.W1p0.valueL_apply]
  exact (L.ae_weightedMeasure_iff).mp (L.coeFn_l2Equiv_ae (TauCeti.W1p.value u.val))

private lemma inner_valueWeightedL_eq_integral (L : RegularOperator a b) (u v : IntervalW120 a b) :
    ⟪L.valueWeightedL u, L.valueWeightedL v⟫_ℝ =
      ∫ x in Ioo a b, TauCeti.W1p.value u.val x * TauCeti.W1p.value v.val x * L.w x := by
  rw [L.inner_weightedL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_valueWeightedL_ae u, L.coeFn_valueWeightedL_ae v] with x hu hv
  rw [hu, hv]

/-- Compactness of `L.valueWeightedL` via Rellich–Kondrachov on `(a, b)`. -/
theorem isCompactOperator_valueWeightedL (L : RegularOperator a b) :
    IsCompactOperator L.valueWeightedL :=
  (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (p := 2) ENNReal.ofNat_ne_top (by simpa using Metric.isBounded_Ioo a b)).clm_comp
    L.l2Equiv.toContinuousLinearMap

/-- Dense range of `L.valueWeightedL` in `L²_w(a, b)`. -/
theorem denseRange_valueWeightedL (L : RegularOperator a b) : DenseRange L.valueWeightedL :=
  L.l2Equiv.surjective.denseRange.comp
    (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩))
    L.l2Equiv.continuous

/-- Injectivity of `L.valueWeightedL`. -/
theorem injective_valueWeightedL (L : RegularOperator a b) :
    Function.Injective L.valueWeightedL := by
  intro u v huv
  rw [valueWeightedL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at huv
  have hu := L.l2Equiv.injective huv
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply] at hu
  exact Subtype.ext (TauCeti.W1p.ext_value hu)

/-- Nonvanishing of `L.valueWeightedL`. -/
theorem valueWeightedL_ne_zero (L : RegularOperator a b) : L.valueWeightedL ≠ 0 := by
  intro hz
  have hv : TauCeti.W1p0.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) = 0 := by
    ext1 u
    have hu := DFunLike.congr_fun hz u
    rw [valueWeightedL_def, ContinuousLinearMap.comp_apply, zero_apply] at hu
    exact L.l2Equiv.injective (by simpa using hu)
  exact TauCeti.W1p0.valueL_ne_zero (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
    (nonempty_Ioo.mpr L.hab) hv

/-- The weighted space `L²_w(a, b)` is infinite-dimensional. -/
theorem not_finiteDimensional_weightedL2 (L : RegularOperator a b) :
    ¬ FiniteDimensional ℝ L.WeightedL2 := by
  intro hfin
  have hfin_vol : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    Module.Finite.equiv L.l2Equiv.symm.toLinearEquiv
  exact TauCeti.W1p.not_finiteDimensional (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) (nonempty_Ioo.mpr L.hab)
    (Module.Finite.of_injective
      (TauCeti.W1p.value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).toLinearMap
      TauCeti.W1p.value_injective)

end ValueEmbedding

/-! ### 3. Energy Form, Coercivity, Lax–Milgram Operator, and Sobolev Sup Bound -/

section EnergyForm

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {a b : ℝ}

/-- Boundedness in `L^∞((a, b))` of scalar multiplication by a function continuous on `[a, b]`. -/
theorem continuousOn_mul_bilin_memLp (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp (fun x ↦ f x • ContinuousLinearMap.mul ℝ ℝ) ⊤ (volume.restrict (Ioo a b)) := by
  obtain ⟨x₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf.abs
  have hm_real : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hm : AEStronglyMeasurable (fun x ↦ f x • ContinuousLinearMap.mul ℝ ℝ)
      (volume.restrict (Ioo a b)) :=
    hm_real.smul (aestronglyMeasurable_const (b := ContinuousLinearMap.mul ℝ ℝ))
  let C : ℝ := |f x₁| * ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
  refine memLp_top_of_bound (E := ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hm C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hle : |f x| ≤ |f x₁| := hmax (Ioo_subset_Icc_self hx)
  exact (ContinuousLinearMap.opNorm_smul_le (f x)
    (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma integrable_coeff_mul_lp (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable (fun x ↦ f x * (g₁ x * g₂ x)) (volume.restrict (Ioo a b)) :=
  ((continuousOn_mul_bilin_memLp hab hf).integrable_bilinear_apply (Lp.memLp g₁)
    (Lp.memLp g₂)).congr (Eventually.of_forall fun _ ↦ rfl)

/-- `L^∞((a, b))` representative of `x ↦ f x • ContinuousLinearMap.mul ℝ ℝ`. -/
def smulMulLp (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Lp (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ⊤ (volume.restrict (Ioo a b)) :=
  (continuousOn_mul_bilin_memLp hab hf).toLp (fun x ↦ f x • ContinuousLinearMap.mul ℝ ℝ)

private lemma smulMulLp_ae (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    (smulMulLp hab hf : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ f x • ContinuousLinearMap.mul ℝ ℝ :=
  MemLp.coeFn_toLp (continuousOn_mul_bilin_memLp hab hf)

/-- Energy bilinear form `B_L(u, v) = ∫ₐᵇ (p u' v' + q u v)` on `W^{1,2}_0(a, b)`. -/
def energyForm (L : RegularOperator a b) : IntervalW120 a b →L[ℝ] IntervalW120 a b →L[ℝ] ℝ :=
  let sub :=
    (TauCeti.w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL
  let gradL :=
    (TauCeti.W1p.gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).comp sub
  let valL := TauCeti.W1p0.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
  (TauCeti.lpBilinearMap (volume.restrict (Ioo a b)) (smulMulLp L.hab L.hp_cont)).bilinearComp
      gradL gradL +
    (TauCeti.lpBilinearMap (volume.restrict (Ioo a b)) (smulMulLp L.hab L.hq_cont)).bilinearComp
      valL valL

/-- Integral evaluation of `L.energyForm u v`. -/
theorem energyForm_apply (L : RegularOperator a b) (u v : IntervalW120 a b) :
    L.energyForm u v =
      ∫ x in Ioo a b,
        L.p x * (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient v.val x) +
          L.q x * (TauCeti.W1p.value u.val x * TauCeti.W1p.value v.val x) := by
  let sub :=
    (TauCeti.w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL
  let gradL :=
    (TauCeti.W1p.gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).comp sub
  let valL := TauCeti.W1p0.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
  have hdef : L.energyForm u v =
      TauCeti.lpBilinearMap (volume.restrict (Ioo a b)) (smulMulLp L.hab L.hp_cont)
        (gradL u) (gradL v) +
      TauCeti.lpBilinearMap (volume.restrict (Ioo a b)) (smulMulLp L.hab L.hq_cont)
        (valL u) (valL v) := rfl
  rw [hdef, TauCeti.lpBilinearMap_apply, TauCeti.lpBilinearMap_apply]
  have h1 : gradL u = TauCeti.W1p.gradient u.val := rfl
  have h2 : gradL v = TauCeti.W1p.gradient v.val := rfl
  have h3 : valL u = TauCeti.W1p.value u.val := TauCeti.W1p0.valueL_apply u
  have h4 : valL v = TauCeti.W1p.value v.val := TauCeti.W1p0.valueL_apply v
  rw [h1, h2, h3, h4]
  have hp_ae :
      (fun x ↦ (smulMulLp L.hab L.hp_cont) x
        (TauCeti.W1p.gradient u.val x) (TauCeti.W1p.gradient v.val x))
        =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ L.p x * (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient v.val x) := by
    filter_upwards [smulMulLp_ae L.hab L.hp_cont] with x hx
    have hfx : (smulMulLp L.hab L.hp_cont : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x =
        L.p x • ContinuousLinearMap.mul ℝ ℝ := hx
    change ((smulMulLp L.hab L.hp_cont : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x)
      (TauCeti.W1p.gradient u.val x) (TauCeti.W1p.gradient v.val x) = _
    rw [hfx]; rfl
  have hq_ae :
      (fun x ↦ (smulMulLp L.hab L.hq_cont) x
        (TauCeti.W1p.value u.val x) (TauCeti.W1p.value v.val x)) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ L.q x * (TauCeti.W1p.value u.val x * TauCeti.W1p.value v.val x) := by
    filter_upwards [smulMulLp_ae L.hab L.hq_cont] with x hx
    have hfx : (smulMulLp L.hab L.hq_cont : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x =
        L.q x • ContinuousLinearMap.mul ℝ ℝ := hx
    change ((smulMulLp L.hab L.hq_cont : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x)
      (TauCeti.W1p.value u.val x) (TauCeti.W1p.value v.val x) = _
    rw [hfx]; rfl
  rw [integral_congr_ae hp_ae, integral_congr_ae hq_ae,
    ← integral_add (integrable_coeff_mul_lp L.hab L.hp_cont _ _)
      (integrable_coeff_mul_lp L.hab L.hq_cont _ _)]

/-- Symmetry of the energy form `L.energyForm`. -/
theorem energyForm_comm (L : RegularOperator a b) (u v : IntervalW120 a b) :
    L.energyForm u v = L.energyForm v u := by
  rw [L.energyForm_apply, L.energyForm_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

end EnergyForm

end RegularOperator

section PoincareAndSup

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma intervalRepresentativeL_endpoints_eq_zero {a b : ℝ} (hab : a < b)
    (u : IntervalW120 a b) :
    TauCeti.W1p.intervalRepresentativeL hab u.val ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hab u.val ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htrace
  exact ⟨congrArg Prod.fst htrace, congrArg Prod.snd htrace⟩

private lemma abs_intervalRepresentativeL_sq_le_mul_norm_gradient_sq {a b : ℝ} (hab : a < b)
    (u : IntervalW120 a b) (x : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL hab u.val x ^ 2 ≤
      (b - a) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u.val
    ⟨a, left_mem_Icc.mpr hab.le⟩ x
  rw [(intervalRepresentativeL_endpoints_eq_zero hab u).1, sub_zero] at hftc
  have hg_sq_int : Integrable (fun t ↦ TauCeti.W1p.gradient u.val t ^ 2)
      (volume.restrict (Ioo a b)) := by
    change Integrable (fun t ↦ TauCeti.W1p.gradient u.val t ^ 2)
      (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ))
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (TauCeti.W1p.gradient u.val)).aestronglyMeasurable).1
        (Lp.memLp (TauCeti.W1p.gradient u.val))
  have hg_ii : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient u.val t ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg_sq_int
  have hg_ax : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient u.val t ^ 2) volume a x.val :=
    hg_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc x.property))
  have hcs1 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq x.property.1 hg_ax
  have hcs2 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
    (g := fun t ↦ -TauCeti.W1p.gradient u.val t) x.property.1 (by simpa only [neg_sq] using hg_ax)
  rw [intervalIntegral.integral_neg] at hcs2
  simp only [neg_sq] at hcs2
  have habs : |TauCeti.W1p.intervalRepresentativeL hab u.val x| ≤
      Real.sqrt (x.val - a) * Real.sqrt (∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2) := by
    rw [← hftc]; exact abs_le.mpr ⟨by linarith, hcs1⟩
  have hsq1 : TauCeti.W1p.intervalRepresentativeL hab u.val x ^ 2 ≤
      (x.val - a) * ∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (x.val - a) *
        Real.sqrt (∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2) := by positivity
    have h : (TauCeti.W1p.intervalRepresentativeL hab u.val x) ^ 2 ≤
        (Real.sqrt (x.val - a) *
          Real.sqrt (∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2)) ^ 2 := by
      have h1 : |TauCeti.W1p.intervalRepresentativeL hab u.val x| ≤
          |Real.sqrt (x.val -
              a) * Real.sqrt (∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2)| := by
        rw [abs_of_nonneg hnn]; exact habs
      exact sq_le_sq.mpr h1
    rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr x.property.1),
      Real.sq_sqrt (intervalIntegral.integral_nonneg x.property.1 fun _ _ ↦ sq_nonneg _)] at h
  have hmono_int : ∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2 ≤
      ∫ t in a..b, TauCeti.W1p.gradient u.val t ^ 2 := by
    rw [intervalIntegral.integral_of_le x.property.1, intervalIntegral.integral_of_le hab.le]
    exact setIntegral_mono_set hg_ii.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Ioc_subset_Ioc_right x.property.2).eventuallySubset
  have hgrad_norm : ∫ t in a..b, TauCeti.W1p.gradient u.val t ^ 2 =
      ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.val]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  calc TauCeti.W1p.intervalRepresentativeL hab u.val x ^ 2
      ≤ (x.val - a) * ∫ t in a..x.val, TauCeti.W1p.gradient u.val t ^ 2 := hsq1
    _ ≤ (b - a) * ∫ t in a..b, TauCeti.W1p.gradient u.val t ^ 2 :=
        mul_le_mul (sub_le_sub_right x.property.2 a) hmono_int
          (intervalIntegral.integral_nonneg x.property.1 fun _ _ ↦ sq_nonneg _)
              (sub_nonneg.mpr hab.le)
    _ = (b - a) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by rw [hgrad_norm]

/-- **One-dimensional Poincaré inequality** on `IntervalW120 a b`. -/
theorem norm_value_sq_le_interval_sq_mul_norm_gradient_sq {a b : ℝ} (u : IntervalW120 a b) :
    ‖TauCeti.W1p.value u.val‖ ^ 2 ≤ (b - a) ^ 2 * ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    have hv0 : TauCeti.W1p.value u.val = 0 := Lp.ext (by simp [h0, EventuallyEq])
    rw [hv0, norm_zero, zero_pow two_ne_zero]; positivity
  · rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u.val]
    have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u.val
    have hval_eq : ∫ x in Ioo a b, TauCeti.W1p.value u.val x ^ 2 =
        ∫ x in Ioo a b,
          TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) ^ 2 :=
      integral_congr_ae (hae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    have hint_rep : Integrable (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u.val
        (projIcc a b hab.le x) ^ 2) (volume.restrict (Ioo a b)) := by
      have hv_sq : Integrable (fun x ↦ TauCeti.W1p.value u.val x ^ 2)
          (volume.restrict (Ioo a b)) := by
        change Integrable (fun x ↦ TauCeti.W1p.value u.val x ^ 2)
          (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ))
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm
            (Lp.memLp (TauCeti.W1p.value u.val)).aestronglyMeasurable).mp
            (Lp.memLp (TauCeti.W1p.value u.val))
      exact hv_sq.congr (hae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    change ∫ x in Ioo a b, TauCeti.W1p.value u.val x ^ 2 ≤ _
    rw [hval_eq]
    have hle : ∫ x in Ioo a b,
        TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) ^ 2 ≤
        ∫ _x in Ioo a b, ((b - a) * ‖TauCeti.W1p.gradient u.val‖ ^ 2) := by
      refine integral_mono_ae hint_rep (integrableOn_const measure_Ioo_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      exact abs_intervalRepresentativeL_sq_le_mul_norm_gradient_sq hab u _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hle
    linarith

end PoincareAndSup

namespace RegularOperator

section CoercivityAndSolution

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {a b : ℝ}

private lemma pMin_mul_norm_gradient_sq_le_energyForm (L : RegularOperator a b)
    (u : IntervalW120 a b) :
    L.pMin * ‖TauCeti.W1p.gradient u.val‖ ^ 2 ≤ L.energyForm u u := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.val, L.energyForm_apply,
    ← integral_const_mul]
  change ∫ x in Ioo a b, L.pMin * ‖TauCeti.W1p.gradient u.val x‖ ^ 2 ≤ _
  have hg_sq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u.val x‖ ^ 2)
      (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (TauCeti.W1p.gradient u.val)).aestronglyMeasurable).1
      (Lp.memLp (TauCeti.W1p.gradient u.val))
  refine integral_mono_ae (hg_sq.const_mul L.pMin)
    ((integrable_coeff_mul_lp L.hab L.hp_cont _ _).add
      (integrable_coeff_mul_lp L.hab L.hq_cont _ _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxIcc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  rw [Real.norm_eq_abs, sq_abs, ← sq]
  have h1 : L.pMin * TauCeti.W1p.gradient u.val x ^ 2 ≤
      L.p x * (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient u.val x) := by
    rw [← sq]; exact mul_le_mul_of_nonneg_right (L.pMin_le hxIcc) (sq_nonneg _)
  have h2 : 0 ≤ L.q x * (TauCeti.W1p.value u.val x * TauCeti.W1p.value u.val x) := by
    rw [← sq]; exact mul_nonneg (L.hq_nonneg x hxIcc) (sq_nonneg _)
  linarith

/-- Coercivity of `L.energyForm` on `IntervalW120 a b`. -/
theorem isCoercive_energyForm (L : RegularOperator a b) : IsCoercive L.energyForm := by
  refine ⟨L.pMin / ((b - a) ^ 2 + 1), div_pos L.pMin_pos (by positivity), fun u ↦ ?_⟩
  have hpoin := norm_value_sq_le_interval_sq_mul_norm_gradient_sq u
  have hgrad := L.pMin_mul_norm_gradient_sq_le_energyForm u
  have hnorm_sq : ‖u‖ * ‖u‖ =
      ‖TauCeti.W1p.value u.val‖ ^ 2 + ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
    rw [← sq, show ‖u‖ = ‖u.val‖ from rfl,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val]
  have hden : 0 < (b - a) ^ 2 + 1 := by positivity
  rw [mul_assoc, hnorm_sq, div_mul_eq_mul_div, div_le_iff₀ hden]
  calc L.pMin * (‖TauCeti.W1p.value u.val‖ ^ 2 + ‖TauCeti.W1p.gradient u.val‖ ^ 2)
      ≤ L.pMin * (((b - a) ^ 2 + 1) * ‖TauCeti.W1p.gradient u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) L.pMin_pos.le
    _ = (L.pMin * ‖TauCeti.W1p.gradient u.val‖ ^ 2) * ((b - a) ^ 2 + 1) := by ring
    _ ≤ L.energyForm u u * ((b - a) ^ 2 + 1) := mul_le_mul_of_nonneg_right hgrad hden.le

/-- Pointwise squared Sobolev sup bound controlled by the energy form. -/
theorem abs_intervalRepresentativeL_sq_le_energyForm (L : RegularOperator a b)
    (u : IntervalW120 a b) (x : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL L.hab u.val x ^ 2 ≤
      ((b - a) / L.pMin) * L.energyForm u u := by
  have h1 := abs_intervalRepresentativeL_sq_le_mul_norm_gradient_sq L.hab u x
  have hgrad : ‖TauCeti.W1p.gradient u.val‖ ^ 2 ≤ L.energyForm u u / L.pMin :=
    (le_div_iff₀' L.pMin_pos).mpr (L.pMin_mul_norm_gradient_sq_le_energyForm u)
  calc TauCeti.W1p.intervalRepresentativeL L.hab u.val x ^ 2
      ≤ (b - a) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 := h1
    _ ≤ (b - a) * (L.energyForm u u / L.pMin) :=
        mul_le_mul_of_nonneg_left hgrad (sub_nonneg.mpr L.hab.le)
    _ = ((b - a) / L.pMin) * L.energyForm u u := by ring

/-- Uniform `C([a, b])` norm bound controlled by the square root of the energy form. -/
theorem norm_intervalRepresentativeL_le_sqrt_energy (L : RegularOperator a b)
    (u : IntervalW120 a b) :
    ‖TauCeti.W1p.intervalRepresentativeL L.hab u.val‖ ≤
      Real.sqrt ((b - a) / L.pMin) * Real.sqrt (L.energyForm u u) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr L.hab.le) L.pMin_pos.le)]
  exact Real.abs_le_sqrt (L.abs_intervalRepresentativeL_sq_le_energyForm u x)

/-- Lax–Milgram solution map `L²_w(a, b) →L[ℝ] W^{1,2}_0(a, b)`. -/
def solutionMap (L : RegularOperator a b) : L.WeightedL2 →L[ℝ] IntervalW120 a b :=
  L.isCoercive_energyForm.formSolutionMap L.valueWeightedL

/-- Definitional expansion of `solutionMap`. -/
theorem solutionMap_def (L : RegularOperator a b) :
    L.solutionMap = L.isCoercive_energyForm.formSolutionMap L.valueWeightedL := rfl

/-- Lax–Milgram solution operator `L²_w(a, b) →L[ℝ] L²_w(a, b)`. -/
def solutionOp (L : RegularOperator a b) : L.WeightedL2 →L[ℝ] L.WeightedL2 :=
  L.isCoercive_energyForm.formSolutionOperator L.valueWeightedL

/-- Definitional expansion of `solutionOp`. -/
theorem solutionOp_def (L : RegularOperator a b) :
    L.solutionOp = L.isCoercive_energyForm.formSolutionOperator L.valueWeightedL := rfl

@[simp]
theorem solutionOp_apply (L : RegularOperator a b) (f : L.WeightedL2) :
    L.solutionOp f = L.valueWeightedL (L.solutionMap f) :=
  L.isCoercive_energyForm.formSolutionOperator_apply L.valueWeightedL f

/-- Variational equation solved by `L.solutionMap`. -/
theorem apply_solutionMap (L : RegularOperator a b) (f : L.WeightedL2) (v : IntervalW120 a b) :
    L.energyForm (L.solutionMap f) v = ⟪f, L.valueWeightedL v⟫_ℝ :=
  L.isCoercive_energyForm.apply_formSolutionMap L.valueWeightedL f v

/-- Compactness of `L.solutionOp` on `L²_w(a, b)`. -/
theorem isCompactOperator_solutionOp (L : RegularOperator a b) :
    IsCompactOperator L.solutionOp :=
  L.isCoercive_energyForm.isCompactOperator_formSolutionOperator L.isCompactOperator_valueWeightedL

/-- Symmetry of `L.solutionOp` on `L²_w(a, b)`. -/
theorem isSymmetric_solutionOp (L : RegularOperator a b) :
    LinearMap.IsSymmetric (L.solutionOp : L.WeightedL2 →ₗ[ℝ] L.WeightedL2) :=
  L.isCoercive_energyForm.isSymmetric_formSolutionOperator L.valueWeightedL L.energyForm_comm

/-- Positivity of `L.solutionOp` on `L²_w(a, b)`. -/
theorem inner_solutionOp_self_nonneg (L : RegularOperator a b) (f : L.WeightedL2) :
    0 ≤ ⟪f, L.solutionOp f⟫_ℝ :=
  L.isCoercive_energyForm.inner_formSolutionOperator_self_nonneg L.valueWeightedL f

/-- Injectivity of `L.solutionOp` on `L²_w(a, b)`. -/
theorem injective_solutionOp (L : RegularOperator a b) : Function.Injective L.solutionOp := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [solutionOp_def, L.isCoercive_energyForm.formSolutionOperator_apply_eq_zero_iff] at hf
  exact L.denseRange_valueWeightedL.eq_zero_of_inner_left ℝ hf

end CoercivityAndSolution

/-! ### 4. Weak-to-Classical Elliptic Regularity and ODE Correspondence -/

section Regularity

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {a b : ℝ}

/-- Membership in `L²_w(a, b)` of a function continuous on `[a, b]`. -/
theorem continuousOn_memLp_weightedMeasure (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : MemLp g 2 L.weightedMeasure :=
  (hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2).of_measure_le_smul ENNReal.ofReal_ne_top L.weightedMeasure_le_smul

/-- Embed a function continuous on `[a, b]` into `L.WeightedL2`. -/
def toWeightedL2 (L : RegularOperator a b) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
    L.WeightedL2 :=
  (L.continuousOn_memLp_weightedMeasure hg).toLp g

/-- Almost everywhere with respect to `L.weightedMeasure`, `L.toWeightedL2 g hg` equals `g`. -/
theorem coeFn_toWeightedL2_ae (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    (L.toWeightedL2 g hg : ℝ → ℝ) =ᵐ[L.weightedMeasure] g :=
  (L.continuousOn_memLp_weightedMeasure hg).coeFn_toLp

/-- Almost everywhere on `(a, b)`, `L.toWeightedL2 g hg` equals `g`. -/
theorem coeFn_toWeightedL2_ae_volume (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    (L.toWeightedL2 g hg : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g :=
  (L.ae_weightedMeasure_iff).mp (L.coeFn_toWeightedL2_ae hg)

/-- The constant function `1` in `L.WeightedL2`. -/
def constOneWeightedL2 (L : RegularOperator a b) : L.WeightedL2 :=
  L.toWeightedL2 (fun _ ↦ 1) continuousOn_const

/-- Definitional expansion of `constOneWeightedL2`. -/
theorem constOneWeightedL2_def (L : RegularOperator a b) :
    L.constOneWeightedL2 = L.toWeightedL2 (fun _ ↦ 1) continuousOn_const := rfl

private lemma inner_toWeightedL2_valueWeightedL (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (v : IntervalW120 a b) :
    ⟪L.toWeightedL2 g hg, L.valueWeightedL v⟫_ℝ =
      ∫ x in Ioo a b, L.w x * g x * TauCeti.W1p.value v.val x := by
  rw [L.inner_weightedL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_toWeightedL2_ae_volume hg, L.coeFn_valueWeightedL_ae v] with x hgx hvx
  rw [hgx, hvx]
  ring

private lemma hasDerivWithinAt_integral_Icc {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ t in a..y, F t) (F x) (Icc a b) x := by
  have hfact : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hF.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hF x hx)

/-- **Weak-to-classical quasi-derivative regularity** for `L.solutionMap (L.toWeightedL2 g hg)`:
the continuous representative `û` vanishes at `a` and `b` and admits a continuous quasi-derivative
`u₁` on `[a, b]` solving `û' = u₁ / p`, `u₁' = q û - w g`. -/
theorem exists_quasiDeriv_of_solutionMap (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    let u := L.solutionMap (L.toWeightedL2 g hg)
    let uHat := fun x ↦ TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le x)
    uHat a = 0 ∧ uHat b = 0 ∧
      ∃ u₁ : ℝ → ℝ, ContinuousOn u₁ (Icc a b) ∧
        (∀ x ∈ Icc a b, HasDerivWithinAt uHat (u₁ x / L.p x) (Icc a b) x) ∧
        (∀ x ∈ Icc a b, HasDerivWithinAt u₁ (L.q x * uHat x - L.w x * g x) (Icc a b) x) := by
  intro u uHat
  have hend := intervalRepresentativeL_endpoints_eq_zero L.hab u
  have hua : uHat a = 0 := by
    simpa only [uHat, projIcc_of_mem L.hab.le (left_mem_Icc.mpr L.hab.le)] using hend.1
  have hub : uHat b = 0 := by
    simpa only [uHat, projIcc_of_mem L.hab.le (right_mem_Icc.mpr L.hab.le)] using hend.2
  have huHat_cont : ContinuousOn uHat (Icc a b) :=
    ((TauCeti.W1p.intervalRepresentativeL L.hab u.val).continuous.comp
      continuous_projIcc).continuousOn
  let F : ℝ → ℝ := fun x ↦ L.q x * uHat x - L.w x * g x
  have hF_cont : ContinuousOn F (Icc a b) := (L.hq_cont.mul huHat_cont).sub (L.hw_cont.mul hg)
  let G : ℝ → ℝ := fun x ↦ ∫ t in a..x, F t
  have hG_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt G (F x) (Icc a b) x :=
    fun x hx ↦ hasDerivWithinAt_integral_Icc hF_cont hx
  have hG_cont : ContinuousOn G (Icc a b) := fun x hx ↦ (hG_deriv x hx).continuousWithinAt
  let f : ℝ → ℝ := fun x ↦ L.p x * TauCeti.W1p.gradient u.val x - G x
  have hf_loc : LocallyIntegrableOn f (Ioo a b) := by
    have hp_grad : Integrable (fun x ↦ L.p x * TauCeti.W1p.gradient u.val x)
        (volume.restrict (Ioo a b)) := by
      have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) := memLp_const 1
      refine (integrable_coeff_mul_lp L.hab L.hp_cont (TauCeti.W1p.gradient u.val)
        (h1.toLp _)).congr ?_
      filter_upwards [h1.coeFn_toLp] with x hx
      change L.p x * (TauCeti.W1p.gradient u.val x * (h1.toLp _) x) = _
      rw [hx, mul_one]
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (hp_grad.sub (hG_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).locallyIntegrable
  have hf_pair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x • f x = 0 := by
    intro ψ hψ hψs
    let phi : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) :=
      ⟨ψ, hψ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
        (hψs.trans Ioo_subset_Icc_self), hψs⟩
    let v : IntervalW120 a b :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hv_val : TauCeti.W1p.value v.val =ᵐ[volume.restrict (Ioo a b)] ψ :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae phi
    have hv_grad : TauCeti.W1p.gradient v.val =ᵐ[volume.restrict (Ioo a b)] deriv ψ := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 phi] with x hx
      rw [hx, gradient_eq_deriv']; rfl
    have heq := L.apply_solutionMap (L.toWeightedL2 g hg) v
    rw [L.energyForm_apply, L.inner_toWeightedL2_valueWeightedL] at heq
    have hL : ∫ x in Ioo a b, L.p x *
        (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient v.val x) +
          L.q x * (TauCeti.W1p.value u.val x * TauCeti.W1p.value v.val x) =
        ∫ x in Ioo a b, L.p x * (TauCeti.W1p.gradient u.val x * deriv ψ x) +
          L.q x * (uHat x * ψ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val, hv_grad, TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab u.val]
        with x hvv hvg hu_ae
      have hp_eq : L.p x * (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient v.val x) =
          L.p x * (TauCeti.W1p.gradient u.val x * deriv ψ x) := by rw [hvg]
      have hq_eq : L.q x * (TauCeti.W1p.value u.val x * TauCeti.W1p.value v.val x) =
          L.q x * (uHat x * ψ x) := by rw [hvv, hu_ae]
      rw [hp_eq, hq_eq]
    have hR : (∫ x in Ioo a b, L.w x * g x * TauCeti.W1p.value v.val x) =
        ∫ x in Ioo a b, L.w x * g x * ψ x :=
      integral_congr_ae (hv_val.mono fun x hvv ↦ by change L.w x * g x * _ = _; rw [hvv])
    have hint1 : Integrable (fun x ↦ L.p x * (TauCeti.W1p.gradient u.val x * deriv ψ x))
        (volume.restrict (Ioo a b)) :=
      (integrable_coeff_mul_lp L.hab L.hp_cont (TauCeti.W1p.gradient u.val)
        (TauCeti.W1p.gradient v.val)).congr (hv_grad.mono fun x hx ↦ by
          change L.p x * (TauCeti.W1p.gradient u.val x * TauCeti.W1p.gradient v.val x) = _
          rw [hx])
    have hint2 : Integrable (fun x ↦ L.q x * (uHat x * ψ x)) (volume.restrict (Ioo a b)) :=
      (L.hq_cont.mul (huHat_cont.mul hψ.continuous.continuousOn)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hint3 : Integrable (fun x ↦ L.w x * g x * ψ x) (volume.restrict (Ioo a b)) :=
      ((L.hw_cont.mul hg).mul hψ.continuous.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [hL, hR, integral_add hint1 hint2] at heq
    have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
    have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
    have hibp : ∫ x in a..b, G x * deriv ψ x = - ∫ x in a..b, F x * ψ x := by
      have hG' : ∀ x ∈ [[a, b]], HasDerivWithinAt G (F x) [[a, b]] x := fun x hx ↦ by
        rw [uIcc_of_le L.hab.le] at hx ⊢
        exact hG_deriv x hx
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (u := G) (v := ψ) (u' := F) (v' := deriv ψ) hG'
        (fun x _ ↦ ((hψ.differentiable (by simp)) x).hasDerivAt.hasDerivWithinAt)
        ((hF_cont.mono (uIcc_of_le L.hab.le ▸ Subset.rfl)).intervalIntegrable_of_Icc L.hab.le)
        ((hψ.continuous_deriv (by simp)).intervalIntegrable a b)
      rw [hψa, hψb, mul_zero, mul_zero, sub_zero, zero_sub] at h1
      exact h1
    have hIoo_G : ∫ x in Ioo a b, deriv ψ x * G x = - ∫ x in Ioo a b, F x * ψ x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le L.hab.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le L.hab.le]
      simpa only [mul_comm (deriv ψ _)] using hibp
    have hIoo_F : ∫ x in Ioo a b, F x * ψ x =
        (∫ x in Ioo a b, L.q x * (uHat x * ψ x)) - ∫ x in Ioo a b, L.w x * g x * ψ x := by
      rw [← integral_sub hint2 hint3]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [F]; ring)
    have hIoo_f : ∫ x in Ioo a b, deriv ψ x * f x = 0 := by
      have hintG : Integrable (fun x ↦ deriv ψ x * G x) (volume.restrict (Ioo a b)) :=
        ((hψ.continuous_deriv (by simp)).continuousOn.mul hG_cont).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hintP : Integrable (fun x ↦ deriv ψ x * (L.p x * TauCeti.W1p.gradient u.val x))
          (volume.restrict (Ioo a b)) := hint1.congr (Eventually.of_forall fun _ ↦ by ring)
      rw [show (fun x ↦ deriv ψ x * f x) =
          fun x ↦ deriv ψ x * (L.p x * TauCeti.W1p.gradient u.val x) - deriv ψ x * G x from
          funext fun _ ↦ by simp only [f]; ring,
        integral_sub hintP hintG,
        show ∫ x in Ioo a b, deriv ψ x * (L.p x * TauCeti.W1p.gradient u.val x) =
          ∫ x in Ioo a b, L.p x * (TauCeti.W1p.gradient u.val x * deriv ψ x) from
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
        hIoo_G, hIoo_F]
      linarith
    rw [← hIoo_f]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have h0 : deriv ψ x = 0 := Function.notMem_support.mp fun hd ↦
      hx (hψs (support_deriv_subset hd))
    simp [h0]
  obtain ⟨c, hc_ae⟩ := hf_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hf_pair
  refine ⟨hua, hub, fun x ↦ G x + c, hG_cont.add continuousOn_const, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hgrad_ae : TauCeti.W1p.gradient u.val =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (G t + c) / L.p t := by
      filter_upwards [hc_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
      simp only [f] at ht
      exact (eq_div_iff (L.hp_pos t (Ioo_subset_Icc_self htI)).ne').mpr (by linarith)
    have hcont_rhs : ContinuousOn (fun t ↦ (G t + c) / L.p t) (Icc a b) :=
      (hG_cont.add continuousOn_const).div L.hp_cont fun t ht ↦ (L.hp_pos t ht).ne'
    have hrep_eq : ∀ y ∈ Icc a b, uHat y = ∫ t in a..y, (G t + c) / L.p t := fun y hy ↦ by
      have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub L.hab u.val
        ⟨a, left_mem_Icc.mpr L.hab.le⟩ ⟨y, hy⟩
      have h_int_eq : ∫ t in a..y, TauCeti.W1p.gradient u.val t =
          ∫ t in a..y, (G t + c) / L.p t := by
        rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right hy.2) hgrad_ae)
      have hy_eq : uHat y = TauCeti.W1p.intervalRepresentativeL L.hab u.val ⟨y, hy⟩ := by
        dsimp only [uHat]; rw [projIcc_of_mem L.hab.le hy]
      rw [hy_eq, ← sub_zero (TauCeti.W1p.intervalRepresentativeL L.hab u.val ⟨y, hy⟩),
        ← hend.1, ← hftc, h_int_eq]
    exact (hasDerivWithinAt_integral_Icc hcont_rhs hx).congr hrep_eq (hrep_eq x hx)
  · simpa only [F] using (hG_deriv x hx).add_const c

/-- **Weak-to-ODE eigenpair bridge**: any weak eigenpair `(u, lam)` yields a Sturm–Liouville
quasi-derivative solution `(û, u₁)` for `(L.p, lam * L.w - L.q)` on `[a, b]`. -/
theorem isSturmLiouvilleSolOn_of_weakEigenpair (L : RegularOperator a b) {u : IntervalW120 a b}
    {lam : ℝ}
    (hu : ∀ v : IntervalW120 a b,
      L.energyForm u v = lam * ⟪L.valueWeightedL u, L.valueWeightedL v⟫_ℝ) :
    let uHat := fun x ↦ TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le x)
    ∃ u₁ : ℝ → ℝ, ContinuousOn u₁ (Icc a b) ∧
      ODE.IsSturmLiouvilleSolOn L.p (fun x ↦ lam * L.w x - L.q x) uHat u₁ (Icc a b) := by
  intro uHat
  have huHat_cont : ContinuousOn uHat (Icc a b) :=
    ((TauCeti.W1p.intervalRepresentativeL L.hab u.val).continuous.comp
      continuous_projIcc).continuousOn
  let g : ℝ → ℝ := fun x ↦ lam * uHat x
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_const.mul huHat_cont
  have htoW : L.toWeightedL2 g hg_cont = lam • L.valueWeightedL u := by
    apply Lp.ext
    refine (L.coeFn_toWeightedL2_ae hg_cont).trans ((L.ae_weightedMeasure_iff).mpr ?_)
    have hsmul_ae : (⇑(lam • L.valueWeightedL u)) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ lam * L.valueWeightedL u x := by
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul
        L.volume_restrict_le_smul_weightedMeasure).ae_eq
        (Lp.coeFn_smul lam (L.valueWeightedL u))] with x hsmul
      exact hsmul
    filter_upwards [hsmul_ae, L.coeFn_valueWeightedL_ae u,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab u.val] with x hsmul hvx hrep
    rw [hsmul, hvx, hrep]
  have hsol : u = L.solutionMap (L.toWeightedL2 g hg_cont) := by
    refine L.isCoercive_energyForm.eq_formSolutionMap L.valueWeightedL fun v ↦ ?_
    have hinner : ⟪L.toWeightedL2 g hg_cont, L.valueWeightedL v⟫_ℝ =
        lam * ⟪L.valueWeightedL u, L.valueWeightedL v⟫_ℝ := by
      rw [htoW, real_inner_smul_left]
    exact (hu v).trans hinner.symm
  obtain ⟨_, _, u₁, hu₁_cont, huHat_deriv, hu₁_deriv⟩ := L.exists_quasiDeriv_of_solutionMap hg_cont
  refine ⟨u₁, hu₁_cont, ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦ ⟨L.hp_pos x hx, ?_, ?_⟩⟩
  · simpa only [← hsol] using huHat_deriv x hx
  · have h2 := hu₁_deriv x hx
    simp only [← hsol] at h2
    exact h2.congr_deriv (by simp only [g]; ring)

/-- **`C²` elliptic regularity** of `L.solutionMap (L.toWeightedL2 g hg)` when `p ∈ C¹([a, b])`. -/
theorem contDiffOn_two_of_solutionMap (L : RegularOperator a b)
    (hp1 : ContDiffOn ℝ 1 L.p (Icc a b)) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    let u := L.solutionMap (L.toWeightedL2 g hg)
    let uHat := fun x ↦ TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le x)
    ContDiffOn ℝ 2 uHat (Icc a b) ∧
      ∀ x ∈ Ioo a b, -(L.p x * deriv (deriv uHat) x + deriv L.p x * deriv uHat x) +
        L.q x * uHat x = L.w x * g x := by
  intro u uHat
  obtain ⟨_, _, u₁, hu₁_cont, huHat_deriv, hu₁_deriv⟩ := L.exists_quasiDeriv_of_solutionMap hg
  have huHat_cont : ContinuousOn uHat (Icc a b) :=
    ((TauCeti.W1p.intervalRepresentativeL L.hab u.val).continuous.comp
      continuous_projIcc).continuousOn
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc L.hab)]
    refine ⟨fun x hx ↦ (hu₁_deriv x hx).differentiableWithinAt,
      ((L.hq_cont.mul huHat_cont).sub (L.hw_cont.mul hg)).congr fun x hx ↦
        (hu₁_deriv x hx).derivWithin (uniqueDiffOn_Icc L.hab x hx)⟩
  have hdiv_c1 : ContDiffOn ℝ 1 (fun x ↦ u₁ x / L.p x) (Icc a b) :=
    hu₁_c1.div hp1 fun x hx ↦ (L.hp_pos x hx).ne'
  have huHat_c2 : ContDiffOn ℝ 2 uHat (Icc a b) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc L.hab)]
    refine ⟨fun x hx ↦ (huHat_deriv x hx).differentiableWithinAt, by simp,
      hdiv_c1.congr fun x hx ↦ (huHat_deriv x hx).derivWithin (uniqueDiffOn_Icc L.hab x hx)⟩
  refine ⟨huHat_c2, fun x hx ↦ ?_⟩
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hp_d : HasDerivAt L.p (deriv L.p x) x :=
    ((hp1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
      hnhds).hasDerivAt
  have hdu_diff : DifferentiableAt ℝ (deriv uHat) x := by
    have hc1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      ((huHat_c2.mono Ioo_subset_Icc_self).of_le (m := (1 : ℕ∞ω) + 1) (by norm_num))
    exact (hc1.2.2.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hprod : HasDerivAt (fun y ↦ L.p y * deriv uHat y)
      (deriv L.p x * deriv uHat x + L.p x * deriv (deriv uHat) x) x :=
    hp_d.mul hdu_diff.hasDerivAt
  have hprod_ev : (fun y ↦ L.p y * deriv uHat y) =ᶠ[𝓝 x] u₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyd : HasDerivAt uHat (u₁ y / L.p y) y :=
      (huHat_deriv y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    rw [hyd.deriv, mul_div_cancel₀ _ (L.hp_pos y (Ioo_subset_Icc_self hy)).ne']
  have heq := (hprod.congr_of_eventuallyEq hprod_ev.symm).unique
    ((hu₁_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt hnhds)
  linarith

/-- **Classical-to-weak converse**: any quasi-derivative solution `(u, u₁)` on `[a, b]` with
`u a = u b = 0` belongs to `IntervalW120 a b` and equals `L.solutionMap (L.toWeightedL2 g hg)`. -/
theorem solutionMap_eq_of_quasiDeriv (L : RegularOperator a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) {u u₁ : ℝ → ℝ}
    (hu_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt u (u₁ x / L.p x) (Icc a b) x)
    (hu₁_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt u₁ (L.q x * u x - L.w x * g x) (Icc a b) x)
    (hua : u a = 0) (hub : u b = 0) :
    ∃ U : IntervalW120 a b,
      (∀ (x : ℝ) (hx : x ∈ Icc a b),
        TauCeti.W1p.intervalRepresentativeL L.hab U.val ⟨x, hx⟩ = u x) ∧
      (TauCeti.W1p.value U.val =ᵐ[volume.restrict (Ioo a b)] u) ∧
      (TauCeti.W1p.gradient U.val =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u₁ x / L.p x) ∧
      U = L.solutionMap (L.toWeightedL2 g hg) := by
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦ (hu_deriv x hx).continuousWithinAt
  have hu₁_cont : ContinuousOn u₁ (Icc a b) := fun x hx ↦ (hu₁_deriv x hx).continuousWithinAt
  have hu'_cont : ContinuousOn (fun x ↦ u₁ x / L.p x) (Icc a b) :=
    hu₁_cont.div L.hp_cont fun x hx ↦ (L.hp_pos x hx).ne'
  have hu_c1 : ContDiffOn ℝ 1 u (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc L.hab)]
    exact ⟨fun x hx ↦ (hu_deriv x hx).differentiableWithinAt,
      hu'_cont.congr fun x hx ↦ (hu_deriv x hx).derivWithin (uniqueDiffOn_Icc L.hab x hx)⟩
  have hu_ac : AbsolutelyContinuousOnInterval u a b := by
    rw [← uIcc_of_le L.hab.le] at hu_c1
    exact hu_c1.absolutelyContinuousOnInterval
  have hdu_ae : deriv u =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u₁ x / L.p x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ((hu_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  have hdu_memLp : MemLp (deriv u) 2 (volume.restrict (Ioo a b)) :=
    (hu'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).ae_eq hdu_ae.symm
  obtain ⟨U₀, hU₀_val, hU₀_grad⟩ := hu_ac.exists_w1p_value_gradient_ae_eq hdu_memLp
  have hU₀_grad' : TauCeti.W1p.gradient U₀ =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u₁ x / L.p x :=
    hU₀_grad.trans hdu_ae
  have hrep_eq : ∀ (x : ℝ) (hx : x ∈ Icc a b),
      TauCeti.W1p.intervalRepresentativeL L.hab U₀ ⟨x, hx⟩ = u x := by
    let w : C(Icc a b, ℝ) := ⟨fun t ↦ u t.val, hu_cont.comp_continuous continuous_subtypeVal
      fun t ↦ t.property⟩
    have hw_eq : TauCeti.W1p.intervalRepresentativeL L.hab U₀ = w := by
      refine (TauCeti.W1p.intervalRepresentativeL_eq_iff L.hab U₀ w).mpr ?_
      filter_upwards [hU₀_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      simpa only [w, ContinuousMap.coe_mk, projIcc_of_mem L.hab.le (Ioo_subset_Icc_self hmem)]
        using hx
    intro x hx; exact congrArg (fun f : C(Icc a b, ℝ) ↦ f ⟨x, hx⟩) hw_eq
  have hU₀_mem : U₀ ∈ TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top L.hab, TauCeti.W1p.intervalTraceL_apply]
    exact Prod.ext ((hrep_eq a (left_mem_Icc.mpr L.hab.le)).trans hua)
      ((hrep_eq b (right_mem_Icc.mpr L.hab.le)).trans hub)
  let U : IntervalW120 a b := ⟨U₀, hU₀_mem⟩
  refine ⟨U, hrep_eq, hU₀_val, hU₀_grad',
    L.isCoercive_energyForm.eq_formSolutionMap L.valueWeightedL fun v ↦ ?_⟩
  rw [L.energyForm_apply, L.inner_toWeightedL2_valueWeightedL]
  let vHat : ℝ → ℝ :=
      fun x ↦ TauCeti.W1p.intervalRepresentativeL L.hab v.val (projIcc a b L.hab.le x)
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc L.hab)]
    exact ⟨fun x hx ↦ (hu₁_deriv x hx).differentiableWithinAt,
      ((L.hq_cont.mul hu_cont).sub (L.hw_cont.mul hg)).congr fun x hx ↦
        (hu₁_deriv x hx).derivWithin (uniqueDiffOn_Icc L.hab x hx)⟩
  have hu₁_ac : AbsolutelyContinuousOnInterval u₁ a b := by
    rw [← uIcc_of_le L.hab.le] at hu₁_c1
    exact hu₁_c1.absolutelyContinuousOnInterval
  have hu₁_ae : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u₁ (L.q x * u x - L.w x * g x) x := by
    filter_upwards [volume.ae_ne b] with x hxb hx
    rw [uIoc_of_le L.hab.le] at hx
    have hxI : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    exact (hu₁_deriv x (Ioo_subset_Icc_self hxI)).hasDerivAt (Icc_mem_nhds hxI.1 hxI.2)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hu₁_ac (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL L.hab v.val)
    hu₁_ae (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL L.hab v.val)
  have hv_end := intervalRepresentativeL_endpoints_eq_zero L.hab v
  have hva : vHat a = 0 := by
    simpa only [vHat, projIcc_of_mem L.hab.le (left_mem_Icc.mpr L.hab.le)] using hv_end.1
  have hvb : vHat b = 0 := by
    simpa only [vHat, projIcc_of_mem L.hab.le (right_mem_Icc.mpr L.hab.le)] using hv_end.2
  change ∫ t in a..b, u₁ t * TauCeti.W1p.gradient v.val t =
    u₁ b * vHat b - u₁ a * vHat a - ∫ t in a..b, (L.q t * u t - L.w t * g t) * vHat t at hibp
  rw [hvb, hva, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hibp_Ioo : ∫ x in Ioo a b, u₁ x * TauCeti.W1p.gradient v.val x =
      ∫ x in Ioo a b, (L.w x * g x - L.q x * u x) * vHat x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le L.hab.le, hibp,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le L.hab.le,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have h1 : (∫ x in Ioo a b, L.p x * (TauCeti.W1p.gradient U.val x * TauCeti.W1p.gradient v.val x) +
      L.q x * (TauCeti.W1p.value U.val x * TauCeti.W1p.value v.val x)) =
      ∫ x in Ioo a b, (u₁ x * TauCeti.W1p.gradient v.val x + L.q x * u x * vHat x) := by
    refine integral_congr_ae ?_
    filter_upwards [hU₀_grad', hU₀_val, TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab v.val,
      ae_restrict_mem measurableSet_Ioo] with x hUg hUv hvv hxI
    have hpx : L.p x ≠ 0 := (L.hp_pos x (Ioo_subset_Icc_self hxI)).ne'
    change L.p x * (TauCeti.W1p.gradient U₀ x * TauCeti.W1p.gradient v.val x) +
        L.q x * (TauCeti.W1p.value U₀ x * TauCeti.W1p.value v.val x) =
      u₁ x * TauCeti.W1p.gradient v.val x + L.q x * u x * vHat x
    rw [hUg, hUv, hvv]
    have hmul : L.p x * (u₁ x / L.p x * TauCeti.W1p.gradient v.val x) =
        u₁ x * TauCeti.W1p.gradient v.val x := by field_simp [hpx]
    rw [hmul]; ring
  have hint_u₁v' : Integrable (fun x ↦ u₁ x * TauCeti.W1p.gradient v.val x)
      (volume.restrict (Ioo a b)) := by
    have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) := memLp_const 1
    refine (integrable_coeff_mul_lp L.hab hu₁_cont (TauCeti.W1p.gradient v.val)
      (h1.toLp _)).congr ?_
    filter_upwards [h1.coeFn_toLp] with x hx
    change u₁ x * (TauCeti.W1p.gradient v.val x * (h1.toLp _) x) = _
    rw [hx, mul_one]
  have hvHat_cont : ContinuousOn vHat (Icc a b) :=
    ((TauCeti.W1p.intervalRepresentativeL L.hab v.val).continuous.comp
      continuous_projIcc).continuousOn
  have hint_quv : Integrable (fun x ↦ L.q x * u x * vHat x) (volume.restrict (Ioo a b)) :=
    ((L.hq_cont.mul hu_cont).mul hvHat_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_wgv : Integrable (fun x ↦ L.w x * g x * vHat x) (volume.restrict (Ioo a b)) :=
    ((L.hw_cont.mul hg).mul hvHat_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [h1, integral_add hint_u₁v' hint_quv, hibp_Ioo,
    show (fun x ↦ (L.w x * g x - L.q x * u x) * vHat x) =
      fun x ↦ L.w x * g x * vHat x - L.q x * u x * vHat x from funext fun _ ↦ by ring,
    integral_sub hint_wgv hint_quv, sub_add_cancel]
  refine integral_congr_ae ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab v.val).mono
    fun x hx ↦ ?_)
  change L.w x * g x * (TauCeti.W1p.intervalRepresentativeL L.hab v.val (projIcc a b L.hab.le x)) =
    L.w x * g x * TauCeti.W1p.value v.val x
  rw [hx]

end Regularity

/-! ### 5. Maximum Principle and Landscape Inequality -/

section MaximumPrinciple

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {a b : ℝ}

/-- **Weak maximum principle**: a weak supersolution in `IntervalW120 a b` has a nonnegative
continuous representative everywhere on `[a, b]`. -/
theorem nonneg_of_weak_nonneg (L : RegularOperator a b) {u : IntervalW120 a b}
    (hu : ∀ v : IntervalW120 a b,
      (∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ TauCeti.W1p.value v.val x) → 0 ≤ L.energyForm u v)
    (x : Icc a b) :
    0 ≤ TauCeti.W1p.intervalRepresentativeL L.hab u.val x := by
  let w₀ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.val)
  have hw_mem : w₀ ∈ TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top
      ((TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).neg_mem u.property)
  let w : IntervalW120 a b := ⟨w₀, hw_mem⟩
  have hw_val : TauCeti.W1p.value w.val =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ max (-TauCeti.W1p.value u.val y) 0 := by
    change TauCeti.W1p.value (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.val)) =ᵐ[
      volume.restrict (Ioo a b)] _
    rw [TauCeti.W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-u.val)),
      TauCeti.W1p.value_neg_ae u.val] with y h1 h2
    rw [h1, h2, Pi.neg_apply]
  have hw_nonneg : ∀ᵐ y ∂volume.restrict (Ioo a b), 0 ≤ TauCeti.W1p.value w.val y :=
    hw_val.mono fun _ hy ↦ hy.symm ▸ le_max_right _ _
  have hw_grad : TauCeti.W1p.gradient w.val =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ if 0 < -TauCeti.W1p.value u.val y then -TauCeti.W1p.gradient u.val y else 0 := by
    change TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.val)) =ᵐ[
      volume.restrict (Ioo a b)] _
    filter_upwards [TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-u.val),
      TauCeti.W1p.value_neg_ae u.val,
      Lp.coeFn_neg (TauCeti.W1p.gradient u.val)] with y hg hv hgn
    have hgrad_neg : TauCeti.W1p.gradient (-u.val) y = -TauCeti.W1p.gradient u.val y := by
      rw [map_neg]; exact hgn
    rw [hg]
    by_cases hy : 0 < -TauCeti.W1p.value u.val y
    · have hy' : 0 < TauCeti.W1p.value (-u.val) y := by rwa [hv, Pi.neg_apply]
      have hind : {x | 0 < TauCeti.W1p.value (-u.val) x}.indicator ⇑(TauCeti.W1p.gradient
          (-u.val)) y =
          TauCeti.W1p.gradient (-u.val) y :=
        Set.indicator_of_mem hy' _
      rw [hind, hgrad_neg, ite_eq_left_iff.mpr (by tauto)]
    · have hy' : ¬ (0 < TauCeti.W1p.value (-u.val) y) := by rwa [hv, Pi.neg_apply]
      have hind : {x | 0 < TauCeti.W1p.value (-u.val) x}.indicator ⇑(TauCeti.W1p.gradient
          (-u.val)) y =
          0 :=
        Set.indicator_of_notMem hy' _
      rw [hind, ite_eq_right_iff.mpr (by tauto)]
  have henergy_eq : L.energyForm u w = -L.energyForm w w := by
    rw [L.energyForm_apply, L.energyForm_apply, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hw_val, hw_grad] with y hvy hgy
    rw [hvy, hgy]
    rcases lt_or_ge (TauCeti.W1p.value u.val y) 0 with hy | hy
    · have hy_pos : 0 < -TauCeti.W1p.value u.val y := neg_pos.mpr hy
      rw [max_eq_left hy_pos.le, ite_eq_left_iff.mpr (by tauto)]; ring
    · have hy_nonpos : -TauCeti.W1p.value u.val y ≤ 0 := neg_nonpos.mpr hy
      rw [max_eq_right hy_nonpos, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy_nonpos)]
      ring
  have hge0 : 0 ≤ L.energyForm u w := hu w hw_nonneg
  have hle0 : L.energyForm w w ≤ 0 := by linarith
  have hw_sq_le : TauCeti.W1p.value w.val = 0 := by
    obtain ⟨c₀, hc₀, hcoerc⟩ := L.isCoercive_energyForm
    have hnorm0 : ‖w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne (Ne.symm hne)
      have hmul : 0 < c₀ * ‖w‖ * ‖w‖ := mul_pos (mul_pos hc₀ hpos) hpos
      linarith [hcoerc w]
    have hw0 : w.val = 0 := congrArg Subtype.val (norm_eq_zero.mp hnorm0)
    rw [hw0, map_zero]
  have hu_ae_nonneg : ∀ᵐ y ∂volume.restrict (Ioo a b), 0 ≤ TauCeti.W1p.value u.val y := by
    have hz : TauCeti.W1p.value w.val =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 0 := by
      rw [hw_sq_le]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))
    filter_upwards [hw_val, hz] with y h1 h2
    linarith [le_max_left (-TauCeti.W1p.value u.val y) 0, h1.symm.trans h2]
  have hae_max :
      (fun y ↦ max (TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le y)) 0) =ᵐ[
        volume.restrict (Icc a b)]
        fun y ↦ TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le y) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab u.val,
      hu_ae_nonneg] with y hy hnn
    rw [← hy, max_eq_left hnn]
  have hcont_rep : ContinuousOn
      (fun y ↦ TauCeti.W1p.intervalRepresentativeL L.hab u.val (projIcc a b L.hab.le y))
          (Icc a b) :=
    ((TauCeti.W1p.intervalRepresentativeL L.hab u.val).continuous.comp
      continuous_projIcc).continuousOn
  have heq_on := Measure.eqOn_Icc_of_ae_eq volume L.hab.ne hae_max
    ((continuous_id.max continuous_const).comp_continuousOn hcont_rep) hcont_rep
  have hx_eq := heq_on x.property
  simp only [projIcc_of_mem L.hab.le x.property] at hx_eq
  exact (le_max_right _ 0).trans hx_eq.le

/-- **Strict interior positivity of the landscape function**: the torsion solution
`ℓ := L.solutionMap L.constOneWeightedL2` satisfies `0 < ℓ̂ x` for every `x ∈ (a, b)`. -/
theorem landscape_pos_Ioo (L : RegularOperator a b) :
    ∀ x (hx : x ∈ Ioo a b),
      0 < TauCeti.W1p.intervalRepresentativeL L.hab
        (L.solutionMap L.constOneWeightedL2).val ⟨x, Ioo_subset_Icc_self hx⟩ := by
  let ell := L.solutionMap L.constOneWeightedL2
  let ellHat : ℝ → ℝ :=
    fun x ↦ TauCeti.W1p.intervalRepresentativeL L.hab ell.val (projIcc a b L.hab.le x)
  have hnonneg : ∀ x : Icc a b, 0 ≤ TauCeti.W1p.intervalRepresentativeL L.hab ell.val x := by
    refine L.nonneg_of_weak_nonneg fun v hv ↦ ?_
    rw [L.apply_solutionMap, constOneWeightedL2_def, L.inner_toWeightedL2_valueWeightedL]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    exact mul_nonneg (mul_nonneg (L.hw_pos y (Ioo_subset_Icc_self hyI)).le zero_le_one) hy
  obtain ⟨_, _, ell₁, _, hellHat_deriv, hell₁_deriv⟩ :=
    L.exists_quasiDeriv_of_solutionMap (g := fun _ ↦ 1) continuousOn_const
  intro x₀ hx₀
  refine lt_of_le_of_ne (hnonneg ⟨x₀, Ioo_subset_Icc_self hx₀⟩) ?_
  intro hzero
  have hellHat_x₀ : ellHat x₀ = 0 := by
    simpa only [ellHat, projIcc_of_mem L.hab.le (Ioo_subset_Icc_self hx₀)] using hzero.symm
  have hmin : IsLocalMin ellHat x₀ := by
    refine Filter.eventually_of_mem (Icc_mem_nhds hx₀.1 hx₀.2) fun y hy ↦ ?_
    rw [hellHat_x₀]
    simpa only [ellHat, projIcc_of_mem L.hab.le hy] using hnonneg ⟨y, hy⟩
  have hd_x₀ : HasDerivAt ellHat (ell₁ x₀ / L.p x₀) x₀ :=
    (hellHat_deriv x₀ (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
  have hell₁_x₀ : ell₁ x₀ = 0 :=
    (div_eq_zero_iff.mp (hmin.hasDerivAt_eq_zero hd_x₀)).resolve_right
      (L.hp_pos x₀ (Ioo_subset_Icc_self hx₀)).ne'
  have hd₁_x₀ : HasDerivAt ell₁ (-L.w x₀) x₀ := by
    have h := (hell₁_deriv x₀ (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
    change HasDerivAt ell₁ (L.q x₀ * ellHat x₀ - L.w x₀ * 1) x₀ at h
    rw [hellHat_x₀, mul_zero, zero_sub, mul_one] at h
    exact h
  have hslope_lim : Tendsto (fun t ↦ (t - x₀)⁻¹ * (ell₁ t - ell₁ x₀)) (𝓝[>] x₀)
      (𝓝 (-L.w x₀)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd₁_x₀
    have hlim := hd₁_x₀.mono_left (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    refine hlim.congr fun t ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hev_neg : ∀ᶠ t in 𝓝[>] x₀, ell₁ t < 0 := by
    have hneg_w : -L.w x₀ < 0 := neg_lt_zero.mpr (L.hw_pos x₀ (Ioo_subset_Icc_self hx₀))
    filter_upwards [hslope_lim.eventually (eventually_lt_nhds hneg_w),
      self_mem_nhdsWithin] with t ht htx
    rw [hell₁_x₀, sub_zero] at ht
    have hpos_inv : 0 < (t - x₀)⁻¹ := inv_pos.mpr (sub_pos.mpr htx)
    nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hev_neg.and (nhdsWithin_le_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)))
  set y₀ : ℝ := x₀ + δ / 2 with hy₀_def
  have hy₀_gt : x₀ < y₀ := by dsimp [y₀]; linarith
  have hy₀_mem : y₀ ∈ Metric.ball x₀ δ ∩ Ioi x₀ := by
    refine ⟨Metric.mem_ball.mpr ?_, hy₀_gt⟩
    rw [Real.dist_eq, hy₀_def, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hy₀_Ioo : y₀ ∈ Ioo a b := (hball hy₀_mem).2
  have hmvt := exists_hasDerivAt_eq_slope ellHat (fun t ↦ ell₁ t / L.p t) hy₀_gt
    (((TauCeti.W1p.intervalRepresentativeL L.hab ell.val).continuous.comp
      continuous_projIcc).continuousOn)
    (fun t ht ↦ (hellHat_deriv t ⟨hx₀.1.le.trans ht.1.le, ht.2.le.trans hy₀_Ioo.2.le⟩).hasDerivAt
      (Icc_mem_nhds (hx₀.1.trans ht.1) (ht.2.trans hy₀_Ioo.2)))
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
  have hc_ball : c ∈ Metric.ball x₀ δ ∩ Ioi x₀ := by
    refine ⟨Metric.mem_ball.mpr ?_, hc_mem.1⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    dsimp [y₀] at hc_mem; linarith [hc_mem.2]
  have hc_neg : ell₁ c / L.p c < 0 :=
    div_neg_of_neg_of_pos (hball hc_ball).1
      (L.hp_pos c ⟨hx₀.1.le.trans hc_mem.1.le, hc_mem.2.le.trans hy₀_Ioo.2.le⟩)
  have hy₀_nonneg : 0 ≤ ellHat y₀ := by
    simpa only [ellHat, projIcc_of_mem L.hab.le (Ioo_subset_Icc_self hy₀_Ioo)] using
      hnonneg ⟨y₀, Ioo_subset_Icc_self hy₀_Ioo⟩
  have hrhs_nonneg : 0 ≤ (ellHat y₀ - ellHat x₀) / (y₀ - x₀) := by
    rw [hellHat_x₀, sub_zero]
    exact div_nonneg hy₀_nonneg (sub_pos.mpr hy₀_gt).le
  linarith

private lemma energyForm_smul_sub_apply (L : RegularOperator a b) (c : ℝ)
    (u₁ u₂ v : IntervalW120 a b) :
    L.energyForm (c • u₁ - u₂) v = c * L.energyForm u₁ v - L.energyForm u₂ v := by
  have hsub : L.energyForm (c • u₁ - u₂) = L.energyForm (c • u₁) - L.energyForm u₂ :=
    L.energyForm.map_sub (c • u₁) u₂
  have hsmul : L.energyForm (c • u₁) = c • L.energyForm u₁ :=
    L.energyForm.map_smul c u₁
  calc L.energyForm (c • u₁ - u₂) v
      = (L.energyForm (c • u₁) - L.energyForm u₂) v := congrArg (· v) hsub
    _ = L.energyForm (c • u₁) v - L.energyForm u₂ v := rfl
    _ = (c • L.energyForm u₁) v - L.energyForm u₂ v := by rw [hsmul]
    _ = c * L.energyForm u₁ v - L.energyForm u₂ v := rfl

private lemma integrable_w_mul_val (L : RegularOperator a b) (v : IntervalW120 a b) :
    Integrable (fun y ↦ L.w y * TauCeti.W1p.value v.val y) (volume.restrict (Ioo a b)) := by
  let oneMem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) := memLp_const 1
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := oneMem.toLp (fun _ ↦ 1)
  refine (integrable_coeff_mul_lp L.hab L.hw_cont (TauCeti.W1p.value v.val) oneLp).congr ?_
  filter_upwards [oneMem.coeFn_toLp] with y hy
  have hy1 : oneLp y = 1 := hy
  change L.w y * (TauCeti.W1p.value v.val y * oneLp y) = L.w y * TauCeti.W1p.value v.val y
  rw [hy1, mul_one]

private lemma intervalRep_smul_sub {a b : ℝ} (hab : a < b) (c : ℝ) (u₁ u₂ : IntervalW120 a b)
    (x : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL hab (c • u₁ - u₂).val x =
      c * TauCeti.W1p.intervalRepresentativeL hab u₁.val x -
        TauCeti.W1p.intervalRepresentativeL hab u₂.val x := by
  have h1 : (c • u₁ - u₂).val = c • u₁.val - u₂.val := rfl
  rw [h1, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]

private lemma le_mul_landscape_of_weakEigenpair (L : RegularOperator a b) {φ : IntervalW120 a b}
    {lam : ℝ} (hlam : 0 < lam)
    (hφ : ∀ v : IntervalW120 a b,
      L.energyForm φ v = lam * ⟪L.valueWeightedL φ, L.valueWeightedL v⟫_ℝ)
    (x : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL L.hab φ.val x ≤
      lam * ‖TauCeti.W1p.intervalRepresentativeL L.hab φ.val‖ *
        TauCeti.W1p.intervalRepresentativeL L.hab (L.solutionMap L.constOneWeightedL2).val x := by
  let M : ℝ := lam * ‖TauCeti.W1p.intervalRepresentativeL L.hab φ.val‖
  let ell : IntervalW120 a b := L.solutionMap L.constOneWeightedL2
  have hsuper : ∀ v : IntervalW120 a b,
      (∀ᵐ y ∂volume.restrict (Ioo a b), 0 ≤ TauCeti.W1p.value v.val y) →
      0 ≤ L.energyForm (M • ell - φ) v := by
    intro v hv
    have hlhs : L.energyForm (M • ell - φ) v =
        M * ⟪L.constOneWeightedL2, L.valueWeightedL v⟫_ℝ -
          lam * ⟪L.valueWeightedL φ, L.valueWeightedL v⟫_ℝ := by
      rw [L.energyForm_smul_sub_apply, L.apply_solutionMap, hφ v]
    have hI1 : M * ⟪L.constOneWeightedL2, L.valueWeightedL v⟫_ℝ =
        ∫ y in Ioo a b, M * (L.w y * TauCeti.W1p.value v.val y) := by
      rw [constOneWeightedL2_def, L.inner_toWeightedL2_valueWeightedL, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hI2 : lam * ⟪L.valueWeightedL φ, L.valueWeightedL v⟫_ℝ =
        ∫ y in Ioo a b, lam * (L.w y *
            (TauCeti.W1p.value φ.val y * TauCeti.W1p.value v.val y)) := by
      rw [L.inner_valueWeightedL_eq_integral, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hint1 : Integrable (fun y ↦ M * (L.w y * TauCeti.W1p.value v.val y))
        (volume.restrict (Ioo a b)) :=
      (L.integrable_w_mul_val v).const_mul M
    have hint2 : Integrable (fun y ↦ lam * (L.w y * (TauCeti.W1p.value φ.val y *
        TauCeti.W1p.value v.val y))) (volume.restrict (Ioo a b)) :=
      (integrable_coeff_mul_lp L.hab L.hw_cont (TauCeti.W1p.value φ.val)
        (TauCeti.W1p.value v.val)).const_mul lam
    rw [hlhs, hI1, hI2, ← integral_sub hint1 hint2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv, TauCeti.W1p.value_ae_eq_intervalRepresentativeL L.hab φ.val,
      ae_restrict_mem measurableSet_Ioo] with y hy hrep hyI
    have hbound : TauCeti.W1p.value φ.val y ≤
        ‖TauCeti.W1p.intervalRepresentativeL L.hab φ.val‖ := by
      rw [hrep]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((TauCeti.W1p.intervalRepresentativeL L.hab φ.val).norm_coe_le_norm _))
    have hdiff : M * (L.w y * TauCeti.W1p.value v.val y) -
        lam * (L.w y * (TauCeti.W1p.value φ.val y * TauCeti.W1p.value v.val y)) =
        lam * (‖TauCeti.W1p.intervalRepresentativeL L.hab φ.val‖ - TauCeti.W1p.value φ.val y) *
          TauCeti.W1p.value v.val y * L.w y := by
      dsimp only [M]; ring
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hbound)) hy)
      (L.hw_pos y (Ioo_subset_Icc_self hyI)).le
  have hnonneg : 0 ≤ TauCeti.W1p.intervalRepresentativeL L.hab (M • ell - φ).val x :=
    L.nonneg_of_weak_nonneg hsuper x
  rw [intervalRep_smul_sub L.hab M ell φ x] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Landscape inequality** for weak eigenfunctions: `|φ̂ x| ≤ lam * ‖φ̂‖ * ℓ̂ x` on `[a, b]`. -/
theorem eigenfunction_abs_le_mul_landscape (L : RegularOperator a b) {φ : IntervalW120 a b}
    {lam : ℝ} (hlam : 0 < lam)
    (hφ : ∀ v : IntervalW120 a b,
      L.energyForm φ v = lam * ⟪L.valueWeightedL φ, L.valueWeightedL v⟫_ℝ)
    (x : Icc a b) :
    |TauCeti.W1p.intervalRepresentativeL L.hab φ.val x| ≤
      lam * ‖TauCeti.W1p.intervalRepresentativeL L.hab φ.val‖ *
        TauCeti.W1p.intervalRepresentativeL L.hab (L.solutionMap L.constOneWeightedL2).val x := by
  have hpos := L.le_mul_landscape_of_weakEigenpair hlam hφ x
  have hneg_eq : ∀ v : IntervalW120 a b,
      L.energyForm (-φ) v = lam * ⟪L.valueWeightedL (-φ), L.valueWeightedL v⟫_ℝ := fun v ↦ by
    rw [map_neg, neg_apply, map_neg, inner_neg_left, mul_neg, hφ v]
  have hneg := L.le_mul_landscape_of_weakEigenpair hlam hneg_eq x
  rw [Submodule.coe_neg, map_neg, neg_apply, norm_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

end MaximumPrinciple

end RegularOperator

/-! ### 6. Concrete Witnesses -/

section Witnesses

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Standard constant-coefficient Laplacian operator `-(u'')` on `[a, b]` (`p = 1, w = 1, q = 0`).
-/
def constLaplacianOp (a b : ℝ) (hab : a < b) : RegularOperator a b where
  p := fun _ ↦ 1
  w := fun _ ↦ 1
  q := fun _ ↦ 0
  hab := hab
  hp_cont := continuousOn_const
  hw_cont := continuousOn_const
  hq_cont := continuousOn_const
  hp_pos := fun _ _ ↦ zero_lt_one
  hw_pos := fun _ _ ↦ zero_lt_one
  hq_nonneg := fun _ _ ↦ le_rfl

@[simp]
theorem constLaplacianOp_p (a b : ℝ) (hab : a < b) (x : ℝ) :
    (constLaplacianOp a b hab).p x = 1 := rfl

@[simp]
theorem constLaplacianOp_w (a b : ℝ) (hab : a < b) (x : ℝ) :
    (constLaplacianOp a b hab).w x = 1 := rfl

@[simp]
theorem constLaplacianOp_q (a b : ℝ) (hab : a < b) (x : ℝ) :
    (constLaplacianOp a b hab).q x = 0 := rfl

local instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure (volume.restrict
    ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Negative witness: the constant function `1` does not belong to `W^{1,2}_0(0, 1)`. -/
theorem not_mem_w1p0Submodule_const_one :
    TauCeti.W1p.const (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) (1 : ℝ) ∉
      TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  intro hmem
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hmem
  have h0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.W1p.const (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) (1 : ℝ))
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa only [TauCeti.W1p.intervalTraceL_apply, Prod.fst_zero] using congrArg Prod.fst htrace
  rw [TauCeti.W1p.intervalRepresentativeL_const] at h0
  simp at h0

end Witnesses

end SturmLiouville

end
