module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Right-Shift Contraction Semigroup on $L^1((0, \infty), \mathbb{R})$

This module constructs the right-shift strongly continuous contraction semigroup
$(T(t)\phi)(a) = \phi(a - t)\mathbf{1}_{(t, \infty)}(a)$ on the Lebesgue space
$L^1((0, \infty), \mathbb{R})$ and characterizes its infinitesimal generator as
$A\phi = -\phi'$ on the Sobolev domain
$W^{1,1}_0((0, \infty), \mathbb{R}) = \{\phi \in W^{1,1}((0, \infty), \mathbb{R}) : \phi(0) = 0\}$.

## Main declarations

* `MeasureTheory.rightShiftHalfLineL1CLM`: continuous linear right-shift operator at real time
  `t` (defined by `0`-extension on `(0, t]` for `0 ≤ t` and `id` for `t ≤ 0`).
* `MeasureTheory.norm_rightShiftHalfLineL1CLM_apply`: isometric norm preservation for `0 ≤ t`.
* `MeasureTheory.rightShiftHalfLineL1CLM_nonneg`: preservation of a.e. nonnegativity.
* `MeasureTheory.rightShiftHalfLineL1Semigroup`: the right-shift `ContractionSemigroup` on
  `Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))`.
* `MeasureTheory.IsW11ZeroHalfLine`, `MeasureTheory.w11ZeroHalfLineSubmodule`: the Sobolev domain
  $W^{1,1}_0((0, \infty), \mathbb{R})$ characterized by absolutely continuous primitives vanishing
  at $0$.
* `MeasureTheory.rightShiftHalfLineL1Semigroup_generator_domain`,
  `MeasureTheory.rightShiftHalfLineL1Semigroup_generator_apply`: identification of the
  infinitesimal generator domain with $W^{1,1}_0((0, \infty), \mathbb{R})$ and its action
  $A\phi = -\phi'$.
* `MeasureTheory.exists_mem_w11ZeroHalfLineSubmodule_ne_zero`: non-vacuity witness
  $\phi(a) = a e^{-a} \in W^{1,1}_0((0, \infty), \mathbb{R}) \setminus \{0\}$.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Section I.4.c and Example II.2.10.
* Jacques Demongeot, Pierre Magal, *Population dynamics model for aging*, arXiv:2309.17106
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private abbrev HalfLineMeas : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

private abbrev HalfLineL1Space : Type := Lp ℝ 1 HalfLineMeas

private lemma halfLineLp_integrable (φ : HalfLineL1Space) : IntegrableOn φ (Ioi 0) :=
  memLp_one_iff_integrable.mp (Lp.memLp φ)

private def shiftRaw (t : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  if t < a then f (a - t) else 0

private lemma measurable_shiftRaw (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (shiftRaw t f) :=
  Measurable.ite measurableSet_Ioi (hf.comp (measurable_id.sub_const t)) measurable_const

private lemma shiftRaw_add {s t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) (a : ℝ) :
    shiftRaw s (shiftRaw t f) a = shiftRaw (s + t) f a := by
  simp only [shiftRaw]
  split_ifs with hsa hta hsta hsta
  · rw [sub_sub]
  · linarith
  · linarith [ht]
  · rfl
  · linarith [ht]
  · rfl

private lemma map_add_right_halfLine (t : ℝ) :
    Measure.map (fun y : ℝ ↦ y + t) HalfLineMeas = volume.restrict (Ioi t) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const t) hs,
    Measure.restrict_apply ((measurable_add_const t) hs),
    Measure.restrict_apply hs]
  have hpre : (fun y : ℝ ↦ y + t) ⁻¹' s ∩ Ioi 0 =
      (fun y : ℝ ↦ y + t) ⁻¹' (s ∩ Ioi t) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    exact ⟨fun ⟨hys, hy0⟩ ↦ ⟨hys, by linarith⟩, fun ⟨hys, hyt⟩ ↦ ⟨hys, by linarith⟩⟩
  rw [hpre]
  exact (measurePreserving_add_right volume t).measure_preimage_emb
    (measurableEmbedding_addRight t) (s ∩ Ioi t)

private lemma map_sub_right_Ioi (t : ℝ) :
    Measure.map (fun a : ℝ ↦ a - t) (volume.restrict (Ioi t)) = HalfLineMeas := by
  rw [← map_add_right_halfLine t,
    Measure.map_map (measurable_sub_const t) (measurable_add_const t)]
  have hid : ((fun a : ℝ ↦ a - t) ∘ fun y : ℝ ↦ y + t) = id := by
    ext y
    simp
  rw [hid, Measure.map_id]

private lemma halfLineMeas_eq_add {t : ℝ} (ht : 0 ≤ t) :
    HalfLineMeas = volume.restrict (Ioc 0 t) + volume.restrict (Ioi t) := by
  rw [← Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi ht]

private lemma ae_halfLineMeas_of_add {t : ℝ} (ht : 0 ≤ t) {P : ℝ → Prop}
    (h1 : ∀ᵐ a ∂volume.restrict (Ioc 0 t), P a)
    (h2 : ∀ᵐ a ∂volume.restrict (Ioi t), P a) :
    ∀ᵐ a ∂HalfLineMeas, P a := by
  rw [halfLineMeas_eq_add ht, ae_add_measure_iff]
  exact ⟨h1, h2⟩

private lemma shiftRaw_ae_eventually {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} {P : ℝ → Prop}
    (hP0 : P 0) (hP : ∀ᵐ y ∂HalfLineMeas, P (f y)) :
    ∀ᵐ a ∂HalfLineMeas, P (shiftRaw t f a) := by
  refine ae_halfLineMeas_of_add ht ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
    simp only [shiftRaw, ite_eq_right (not_lt.mpr ha.2)]
    exact hP0
  · have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ a - t)
        (volume.restrict (Ioi t)) HalfLineMeas :=
      ⟨(measurable_sub_const t).aemeasurable, (map_sub_right_Ioi t).le.absolutelyContinuous⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hqmp.ae hP] with a ha hPa
    simp only [shiftRaw]
    rw [ite_eq_left (mem_Ioi.mp ha)]
    exact hPa

private lemma shiftRaw_ae_congr {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[HalfLineMeas] f₂) :
    shiftRaw t f₁ =ᵐ[HalfLineMeas] shiftRaw t f₂ := by
  refine ae_halfLineMeas_of_add ht ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
    simp only [shiftRaw, ite_eq_right (not_lt.mpr ha.2)]
  · have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ a - t)
        (volume.restrict (Ioi t)) HalfLineMeas :=
      ⟨(measurable_sub_const t).aemeasurable, (map_sub_right_Ioi t).le.absolutelyContinuous⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hqmp.ae hf] with a ha hfa
    simp only [shiftRaw]
    rw [ite_eq_left (mem_Ioi.mp ha), ite_eq_left (mem_Ioi.mp ha)]
    exact hfa

private lemma shiftRaw_ae_nonneg {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[HalfLineMeas] f) :
    0 ≤ᵐ[HalfLineMeas] shiftRaw t f :=
  shiftRaw_ae_eventually ht (f := f) (P := fun y ↦ 0 ≤ y) le_rfl hf

private lemma lintegral_shiftRaw_ennreal {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ a in Ioi (0 : ℝ), (if t < a then g (a - t) else 0) = ∫⁻ y in Ioi (0 : ℝ), g y := by
  conv_lhs =>
    change ∫⁻ a, (if t < a then g (a - t) else 0) ∂HalfLineMeas
    rw [halfLineMeas_eq_add ht, lintegral_add_measure]
  have hzero : ∫⁻ a in Ioc (0 : ℝ) t, (if t < a then g (a - t) else 0) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ite_eq_right (not_lt.mpr ha.2)]
    simp
  have hpos : ∫⁻ a in Ioi t, (if t < a then g (a - t) else 0) = ∫⁻ a in Ioi t, g (a - t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ite_eq_left (mem_Ioi.mp ha)
  rw [hzero, zero_add, hpos, ← map_add_right_halfLine t]
  change ∫⁻ a, (g ∘ fun x ↦ x - t) a ∂Measure.map (fun y ↦ y + t) HalfLineMeas = _
  rw [lintegral_map (hg.comp (measurable_sub_const t)) (measurable_add_const t)]
  simp only [Function.comp_apply, add_sub_cancel_right]

private lemma eLpNorm_shiftRaw_one {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) :
    eLpNorm (shiftRaw t f) 1 HalfLineMeas = eLpNorm f 1 HalfLineMeas := by
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_shiftRaw t hf).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have hcong : (fun a ↦ ‖shiftRaw t f a‖ₑ) =
      (fun a ↦ if t < a then ‖f (a - t)‖ₑ else 0) := by
    ext a
    simp only [shiftRaw]
    split_ifs <;> simp
  rw [hcong]
  exact lintegral_shiftRaw_ennreal ht hf.eNorm

private lemma integrableOn_shiftRaw {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (shiftRaw t f) (Ioi 0) := by
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable
  have hg_int : Integrable g HalfLineMeas := hf.congr_fun_ae hfg
  have hfin : HasFiniteIntegral (shiftRaw t g) HalfLineMeas := by
    rw [hasFiniteIntegral_iff_eNorm]
    have h1 := eLpNorm_shiftRaw_one ht hgm.measurable
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_shiftRaw t hgm.measurable).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hg_int.1] at h1
    rw [h1]
    exact hg_int.2
  exact Integrable.congr ⟨(measurable_shiftRaw t hgm.measurable).aestronglyMeasurable, hfin⟩
    (shiftRaw_ae_congr ht hfg).symm

private def rightShiftNonnegLin {t : ℝ} (ht : 0 ≤ t) :
    HalfLineL1Space →ₗ[ℝ] HalfLineL1Space where
  toFun φ :=
    (memLp_one_iff_integrable.mpr (integrableOn_shiftRaw ht (halfLineLp_integrable φ))).toLp
      (shiftRaw t φ)
  map_add' φ ψ := by
    ext1
    refine (MemLp.coeFn_toLp _).trans ?_
    refine (EventuallyEq.trans ?_ (Lp.coeFn_add
      ((memLp_one_iff_integrable.mpr
        (integrableOn_shiftRaw ht (halfLineLp_integrable φ))).toLp (shiftRaw t φ))
      ((memLp_one_iff_integrable.mpr
        (integrableOn_shiftRaw ht (halfLineLp_integrable ψ))).toLp (shiftRaw t ψ))).symm)
    have hae_rhs : (fun a ↦ shiftRaw t φ a + shiftRaw t ψ a) =ᵐ[HalfLineMeas]
        (↑↑((memLp_one_iff_integrable.mpr
          (integrableOn_shiftRaw ht (halfLineLp_integrable φ))).toLp (shiftRaw t φ)) +
        ↑↑((memLp_one_iff_integrable.mpr
          (integrableOn_shiftRaw ht (halfLineLp_integrable ψ))).toLp (shiftRaw t ψ))) := by
      filter_upwards [MemLp.coeFn_toLp
          (memLp_one_iff_integrable.mpr (integrableOn_shiftRaw ht (halfLineLp_integrable φ))),
        MemLp.coeFn_toLp
          (memLp_one_iff_integrable.mpr (integrableOn_shiftRaw ht (halfLineLp_integrable ψ)))]
        with a hφ hψ
      rw [Pi.add_apply, hφ, hψ]
    refine EventuallyEq.trans ?_ hae_rhs
    refine ae_halfLineMeas_of_add ht ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
      simp only [shiftRaw, ite_eq_right (not_lt.mpr ha.2), add_zero]
    · have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ a - t)
          (volume.restrict (Ioi t)) HalfLineMeas :=
        ⟨(measurable_sub_const t).aemeasurable, (map_sub_right_Ioi t).le.absolutelyContinuous⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hqmp.ae (Lp.coeFn_add φ ψ)]
        with a ha hadd
      have hta : t < a := mem_Ioi.mp ha
      simp only [shiftRaw]
      rw [ite_eq_left hta, ite_eq_left hta, ite_eq_left hta, hadd, Pi.add_apply]
  map_smul' c φ := by
    ext1
    refine (MemLp.coeFn_toLp _).trans ?_
    rw [RingHom.id_apply]
    refine (EventuallyEq.trans ?_ (Lp.coeFn_smul c
      ((memLp_one_iff_integrable.mpr
        (integrableOn_shiftRaw ht (halfLineLp_integrable φ))).toLp (shiftRaw t φ))).symm)
    have hae_rhs : (fun a ↦ c * shiftRaw t φ a) =ᵐ[HalfLineMeas]
        (c • ↑↑((memLp_one_iff_integrable.mpr
          (integrableOn_shiftRaw ht (halfLineLp_integrable φ))).toLp (shiftRaw t φ))) := by
      filter_upwards [MemLp.coeFn_toLp
          (memLp_one_iff_integrable.mpr (integrableOn_shiftRaw ht (halfLineLp_integrable φ)))]
        with a hφ
      rw [Pi.smul_apply, smul_eq_mul, hφ]
    refine EventuallyEq.trans ?_ hae_rhs
    refine ae_halfLineMeas_of_add ht ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
      simp only [shiftRaw, ite_eq_right (not_lt.mpr ha.2), mul_zero]
    · have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ a - t)
          (volume.restrict (Ioi t)) HalfLineMeas :=
        ⟨(measurable_sub_const t).aemeasurable, (map_sub_right_Ioi t).le.absolutelyContinuous⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hqmp.ae (Lp.coeFn_smul c φ)]
        with a ha hsmul
      have hta : t < a := mem_Ioi.mp ha
      simp only [shiftRaw]
      rw [ite_eq_left hta, ite_eq_left hta, hsmul, Pi.smul_apply, smul_eq_mul]

private lemma norm_rightShiftNonnegLin {t : ℝ} (ht : 0 ≤ t) (φ : HalfLineL1Space) :
    ‖rightShiftNonnegLin ht φ‖ = ‖φ‖ := by
  obtain ⟨g, hgm, hfg⟩ := Lp.aestronglyMeasurable φ
  unfold rightShiftNonnegLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp _).trans (shiftRaw_ae_congr ht hfg)),
    eLpNorm_shiftRaw_one ht hgm.measurable, ← eLpNorm_congr_ae hfg]

private noncomputable def rightShiftNonnegCLM {t : ℝ} (ht : 0 ≤ t) :
    HalfLineL1Space →L[ℝ] HalfLineL1Space :=
  (rightShiftNonnegLin ht).mkContinuous 1 fun φ ↦ by
    rw [one_mul, norm_rightShiftNonnegLin ht φ]

/-- Right-shift operator on $L^1((0, \infty), \mathbb{R})$ at real time `t`: for `0 ≤ t`, maps
`φ` to `a ↦ if t < a then φ (a - t) else 0`, and for `t ≤ 0` acts as the identity. -/
noncomputable def rightShiftHalfLineL1CLM (t : ℝ) :
    Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ))) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  if ht : 0 ≤ t then rightShiftNonnegCLM ht else ContinuousLinearMap.id ℝ _

/-- Definitional unfolding of `rightShiftHalfLineL1CLM` at nonnegative times. -/
theorem rightShiftHalfLineL1CLM_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hmem : MemLp (fun a ↦ if t < a then φ (a - t) else 0) 1
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    rightShiftHalfLineL1CLM t φ =
      hmem.toLp (fun a ↦ if t < a then φ (a - t) else 0) := by
  rw [rightShiftHalfLineL1CLM, dite_eq_left ht, rightShiftNonnegCLM,
    LinearMap.mkContinuous_apply, rightShiftNonnegLin, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Pointwise almost-everywhere characterization of `rightShiftHalfLineL1CLM t φ` for `0 ≤ t`. -/
theorem rightShiftHalfLineL1CLM_ae_eq {t : ℝ} (ht : 0 ≤ t)
    (φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (rightShiftHalfLineL1CLM t φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun a ↦ if t < a then φ (a - t) else 0 := by
  have hmem : MemLp (fun a ↦ if t < a then φ (a - t) else 0) 1 HalfLineMeas :=
    memLp_one_iff_integrable.mpr (integrableOn_shiftRaw ht (halfLineLp_integrable φ))
  rw [rightShiftHalfLineL1CLM_apply_of_nonneg ht φ hmem]
  exact MemLp.coeFn_toLp hmem

/-- For `0 ≤ t`, `rightShiftHalfLineL1CLM t` is a linear isometry on $L^1((0, \infty))$. -/
theorem norm_rightShiftHalfLineL1CLM_apply {t : ℝ} (ht : 0 ≤ t)
    (φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ‖rightShiftHalfLineL1CLM t φ‖ = ‖φ‖ := by
  rw [rightShiftHalfLineL1CLM, dite_eq_left ht, rightShiftNonnegCLM,
    LinearMap.mkContinuous_apply]
  exact norm_rightShiftNonnegLin ht φ

/-- For `t ≤ 0`, `rightShiftHalfLineL1CLM t` is the identity operator. -/
theorem rightShiftHalfLineL1CLM_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    rightShiftHalfLineL1CLM t = ContinuousLinearMap.id ℝ _ := by
  rcases ht.eq_or_lt with rfl | hlt
  · ext φ : 1
    ext1
    refine (rightShiftHalfLineL1CLM_ae_eq le_rfl φ).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [ite_eq_left (mem_Ioi.mp ha), sub_zero, ContinuousLinearMap.id_apply]
  · rw [rightShiftHalfLineL1CLM, dite_eq_right (not_le.mpr hlt)]

/-- Right-shift preserves almost-everywhere nonnegativity on $(0, \infty)$. -/
theorem rightShiftHalfLineL1CLM_nonneg {t : ℝ}
    {φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))}
    (hφ : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] φ) :
    0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] rightShiftHalfLineL1CLM t φ := by
  rcases le_total 0 t with ht | ht
  · filter_upwards [rightShiftHalfLineL1CLM_ae_eq ht φ, shiftRaw_ae_nonneg ht hφ]
      with a ha1 ha2
    simpa [ha1, shiftRaw] using ha2
  · rw [rightShiftHalfLineL1CLM_of_nonpos ht, ContinuousLinearMap.id_apply]
    exact hφ

private lemma rightShiftHalfLineL1CLM_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rightShiftHalfLineL1CLM (s + t) =
      (rightShiftHalfLineL1CLM s).comp (rightShiftHalfLineL1CLM t) := by
  ext φ : 1
  ext1
  have hst : 0 ≤ s + t := add_nonneg hs ht
  have h1 := rightShiftHalfLineL1CLM_ae_eq hst φ
  have h2 := rightShiftHalfLineL1CLM_ae_eq hs (rightShiftHalfLineL1CLM t φ)
  have h4 := shiftRaw_ae_congr hs (rightShiftHalfLineL1CLM_ae_eq ht φ)
  filter_upwards [h1, h2, h4] with a ha1 ha2 ha4
  rw [ContinuousLinearMap.comp_apply, ha1, ha2]
  have hrew : (if s < a then (rightShiftHalfLineL1CLM t φ : ℝ → ℝ) (a - s) else 0) =
      shiftRaw s (rightShiftHalfLineL1CLM t φ) a := rfl
  rw [hrew, ha4]
  exact (shiftRaw_add ht φ a).symm

private lemma tendsto_rightShift_boundedContinuous
    (g : BoundedContinuousFunction ℝ ℝ) (hg : MemLp g 1 HalfLineMeas) :
    Tendsto (fun t : ℝ≥0 ↦ rightShiftHalfLineL1CLM t (hg.toLp g))
      (𝓝 0) (𝓝 (hg.toLp g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg_int : IntegrableOn g (Ioi 0) := memLp_one_iff_integrable.mp hg
  have hinter_empty : (⋂ R : ℝ, Ioi R) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x, le_rfl⟩
  have htail : Tendsto (fun R : ℝ ↦ ∫ x in Ioi R, ‖g x‖) atTop (𝓝 0) := by
    have h0 := tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ioi)
      (fun _ _ h ↦ Ioi_subset_Ioi h) ⟨0, hg_int.norm⟩
    rwa [hinter_empty, setIntegral_empty] at h0
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.tendsto_nhds.mp htail (ε / 4) (by linarith)).exists_forall_of_atTop
  set R := max R₀ 1
  have hR_tail : ∫ x in Ioi R, ‖g x‖ < ε / 4 := by
    have h1 := hR₀ R (le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun _ _ ↦ norm_nonneg _)] at h1
    exact h1
  have hdom_fn : IntegrableOn (fun _ : ℝ ↦ 2 * ‖g‖) (Ioc 0 (R + 1)) :=
    integrableOn_const (by simp)
  have hpt : ∀ a ∈ Ioc (0 : ℝ) (R + 1),
      Tendsto (fun t : ℝ≥0 ↦ ‖shiftRaw t g a - g a‖) (𝓝 0) (𝓝 0) := by
    intro a ha
    have ha0 : 0 < a := ha.1
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) < a :=
      (Nonneg.continuous_val.tendsto 0).eventually (Iio_mem_nhds ha0)
    have hcont : Tendsto (fun t : ℝ≥0 ↦ ‖g (a - (t : ℝ)) - g a‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 ↦ ‖g (a - (t : ℝ)) - g a‖) :=
        ((g.continuous.comp (continuous_const.sub Nonneg.continuous_val)).sub
          continuous_const).norm
      simpa using hc.tendsto 0
    refine hcont.congr' ?_
    filter_upwards [hev] with t ht
    simp [shiftRaw, ht]
  have hdom_lim : Tendsto (fun t : ℝ≥0 ↦ ∫ a in Ioc 0 (R + 1), ‖shiftRaw t g a - g a‖)
      (𝓝 0) (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (F := fun t : ℝ≥0 ↦ fun a : ℝ ↦ ‖shiftRaw t g a - g a‖)
      (fun _ ↦ 2 * ‖g‖)
      (Eventually.of_forall fun t ↦ ((measurable_shiftRaw t g.continuous.measurable).sub
        g.continuous.measurable).norm.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simp only [shiftRaw]
        split_ifs
        · calc ‖g (a - (t : ℝ)) - g a‖ ≤ ‖g (a - (t : ℝ))‖ + ‖g a‖ := norm_sub_le _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            _ = 2 * ‖g‖ := by ring
        · calc ‖0 - g a‖ = ‖g a‖ := by simp
            _ ≤ ‖g‖ := g.norm_coe_le_norm a
            _ ≤ 2 * ‖g‖ := by linarith [norm_nonneg g])
      hdom_fn
      ((ae_restrict_mem measurableSet_Ioc).mono fun a ha ↦ hpt a ha)
    simpa only [integral_zero] using hlim
  have hdom_ev : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      ∫ a in Ioc 0 (R + 1), ‖shiftRaw t g a - g a‖ < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hdom_lim (ε / 2) (by linarith)] with t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ norm_nonneg _)] at ht
  have ht1_ev : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) ≤ 1 :=
    (Nonneg.continuous_val.tendsto 0).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hdom_ev, ht1_ev] with t hdom_t ht1
  have ht0 : 0 ≤ (t : ℝ) := t.val_nonneg
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hae_diff : ((rightShiftHalfLineL1CLM t (hg.toLp g) - hg.toLp g : HalfLineL1Space) : ℝ → ℝ)
      =ᵐ[HalfLineMeas] fun a ↦ shiftRaw t g a - g a := by
    filter_upwards [Lp.coeFn_sub (rightShiftHalfLineL1CLM t (hg.toLp g)) (hg.toLp g),
      rightShiftHalfLineL1CLM_ae_eq ht0 (hg.toLp g),
      shiftRaw_ae_congr ht0 (MemLp.coeFn_toLp hg), MemLp.coeFn_toLp hg]
      with a hsub hclm hsg hfg
    rw [hsub, Pi.sub_apply, hclm]
    change shiftRaw t (hg.toLp g) a - (hg.toLp g : ℝ → ℝ) a = shiftRaw t g a - g a
    rw [hsg, hfg]
  have hint_diff : IntegrableOn (fun a ↦ shiftRaw t g a - g a) (Ioi 0) :=
    (integrableOn_shiftRaw ht0 hg_int).sub hg_int
  have hnorm_eq : ∫ a in Ioi (0 : ℝ),
      ‖((rightShiftHalfLineL1CLM t (hg.toLp g) - hg.toLp g : HalfLineL1Space) : ℝ → ℝ) a‖ =
      ∫ a in Ioi (0 : ℝ), ‖shiftRaw t g a - g a‖ :=
    integral_congr_ae (hae_diff.mono fun _ h ↦ congrArg norm h)
  rw [hnorm_eq]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (R + 1) ∪ Ioi (R + 1) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith [le_max_right R₀ 1])).symm
  have hsub_R1 : Ioi (R + 1) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [le_max_right R₀ 1])
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_diff.mono_set Ioc_subset_Ioi_self).norm
    (hint_diff.mono_set hsub_R1).norm]
  have htail_diff : ∫ a in Ioi (R + 1), ‖shiftRaw t g a - g a‖ ≤
      (∫ a in Ioi (R + 1), ‖shiftRaw t g a‖) + ∫ a in Ioi (R + 1), ‖g a‖ := by
    rw [← integral_add ((integrableOn_shiftRaw ht0 hg_int).mono_set hsub_R1).norm
      (hg_int.mono_set hsub_R1).norm]
    exact setIntegral_mono_on (hint_diff.mono_set hsub_R1).norm
      (((integrableOn_shiftRaw ht0 hg_int).mono_set hsub_R1).norm.add
        (hg_int.mono_set hsub_R1).norm)
      measurableSet_Ioi fun a _ ↦ norm_sub_le _ _
  have htail1 : ∫ a in Ioi (R + 1), ‖shiftRaw t g a‖ ≤ ∫ y in Ioi R, ‖g y‖ := by
    have hpos : ∫ a in Ioi (R + 1), ‖shiftRaw t g a‖ = ∫ a in Ioi (R + 1), ‖g (a - (t : ℝ))‖ :=
      setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by
        simp only [shiftRaw]
        rw [ite_eq_left (by linarith [mem_Ioi.mp ha, le_max_right R₀ 1])]
    rw [hpos]
    have hmap : Measure.map (fun y : ℝ ↦ y + (t : ℝ)) (volume.restrict (Ioi (R + 1 - (t : ℝ)))) =
        volume.restrict (Ioi (R + 1)) := by
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply ((measurable_add_const _) hs),
        Measure.restrict_apply hs]
      have hpre : (fun y : ℝ ↦ y + (t : ℝ)) ⁻¹' s ∩ Ioi (R + 1 - (t : ℝ)) =
          (fun y : ℝ ↦ y + (t : ℝ)) ⁻¹' (s ∩ Ioi (R + 1)) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        exact ⟨fun ⟨hys, hy⟩ ↦ ⟨hys, by linarith⟩, fun ⟨hys, hyt⟩ ↦ ⟨hys, by linarith⟩⟩
      rw [hpre]
      exact (measurePreserving_add_right volume (t : ℝ)).measure_preimage_emb
        (measurableEmbedding_addRight (t : ℝ)) (s ∩ Ioi (R + 1))
    rw [← hmap]
    change ∫ a, ‖g (a - (t : ℝ))‖
      ∂Measure.map (fun y ↦ y + (t : ℝ)) (volume.restrict (Ioi (R + 1 - (t : ℝ)))) ≤
      ∫ y in Ioi R, ‖g y‖
    have hcont : Continuous fun a : ℝ ↦ ‖g (a - (t : ℝ))‖ := by continuity
    rw [integral_map (measurable_add_const _).aemeasurable
      hcont.measurable.aestronglyMeasurable]
    simp only [add_sub_cancel_right]
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right R₀ 1)
    exact setIntegral_mono_set
      (hg_int.mono_set (Ioi_subset_Ioi hR0)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
  have htail2 : ∫ a in Ioi (R + 1), ‖g a‖ ≤ ∫ y in Ioi R, ‖g y‖ := by
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right R₀ 1)
    exact setIntegral_mono_set
      (hg_int.mono_set (Ioi_subset_Ioi hR0)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
  linarith

private lemma dense_boundedContinuous_halfLineL1 :
    Dense {φ : HalfLineL1Space | ∃ (g : BoundedContinuousFunction ℝ ℝ)
      (hg : MemLp g 1 HalfLineMeas), φ = hg.toLp g} := by
  rw [Metric.dense_iff]
  intro φ ε hε
  obtain ⟨g, hsub, hg_int⟩ :=
    (halfLineLp_integrable φ).exists_boundedContinuous_integral_sub_le (by linarith : 0 < ε / 2)
  have hg : MemLp g 1 HalfLineMeas := memLp_one_iff_integrable.mpr hg_int
  refine ⟨hg.toLp g, ?_, ⟨g, hg, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, L1.norm_eq_integral_norm]
  have hae : ((hg.toLp g - φ : HalfLineL1Space) : ℝ → ℝ) =ᵐ[HalfLineMeas]
      fun a ↦ g a - (φ : ℝ → ℝ) a := by
    filter_upwards [Lp.coeFn_sub (hg.toLp g) φ, MemLp.coeFn_toLp hg] with a h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hnorm_eq : ∫ a in Ioi (0 : ℝ),
      ‖((hg.toLp g - φ : HalfLineL1Space) : ℝ → ℝ) a‖ =
      ∫ a in Ioi (0 : ℝ), ‖(φ : ℝ → ℝ) a - g a‖ :=
    integral_congr_ae (hae.mono fun a ha ↦ by dsimp only; rw [ha, norm_sub_rev])
  rw [hnorm_eq]
  linarith

/-- The right-shift contraction semigroup on $L^1((0, \infty), \mathbb{R})$:
`T(t) φ (a) = φ(a - t)` for `a > t` and `0` for `0 < a ≤ t`. -/
noncomputable def rightShiftHalfLineL1Semigroup :
    ContractionSemigroup (Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) where
  toStronglyContinuousSemigroup :=
    StronglyContinuousSemigroup.ofDense
      (fun t : ℝ≥0 ↦ rightShiftHalfLineL1CLM (t : ℝ))
      (by
        rw [NNReal.coe_zero]
        exact rightShiftHalfLineL1CLM_of_nonpos le_rfl)
      (fun s t ↦ by
        rw [NNReal.coe_add]
        exact rightShiftHalfLineL1CLM_add s.val_nonneg t.val_nonneg)
      ⟨1, zero_lt_one, 1, fun t _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
        rw [one_mul]
        exact (norm_rightShiftHalfLineL1CLM_apply t.val_nonneg φ).le⟩
      dense_boundedContinuous_halfLineL1
      (by
        rintro _ ⟨g, hg, rfl⟩
        rw [ContinuousAt]
        simpa [rightShiftHalfLineL1CLM_of_nonpos le_rfl] using
          tendsto_rightShift_boundedContinuous g hg)
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    change ‖(StronglyContinuousSemigroup.ofDense _ _ _ _ _ _ t) φ‖ ≤ 1 * ‖φ‖
    rw [StronglyContinuousSemigroup.ofDense_apply, one_mul]
    exact (norm_rightShiftHalfLineL1CLM_apply t.val_nonneg φ).le

/-- The semigroup operator of `rightShiftHalfLineL1Semigroup` at time `t : ℝ≥0` is
`rightShiftHalfLineL1CLM t`. -/
@[simp]
theorem rightShiftHalfLineL1Semigroup_apply (t : ℝ≥0) :
    rightShiftHalfLineL1Semigroup t = rightShiftHalfLineL1CLM (t : ℝ) :=
  StronglyContinuousSemigroup.ofDense_apply _ _ _ _ _ _ t

/-- Real-time operator of `rightShiftHalfLineL1Semigroup` equals `rightShiftHalfLineL1CLM t`
for every `t : ℝ`. -/
@[simp]
theorem rightShiftHalfLineL1Semigroup_realOperator (t : ℝ) :
    rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.realOperator t =
      rightShiftHalfLineL1CLM t := by
  rcases le_total 0 t with ht | ht
  · have hcoe : ((t.toNNReal : ℝ) = t) := Real.coe_toNNReal t ht
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      rightShiftHalfLineL1Semigroup_apply, hcoe]
  · rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ ht,
      rightShiftHalfLineL1CLM_of_nonpos ht]

/-! ### Infinitesimal Generator Characterization on $W^{1,1}_0((0, \infty), \mathbb{R})$ -/

/-- Membership in the Sobolev space $W^{1,1}_0((0, \infty), \mathbb{R})$: there exists a weak
derivative $\psi \in L^1((0, \infty), \mathbb{R})$ such that $\phi(a) = \int_0^a \psi(s)\,ds$ for
almost every $a > 0$. -/
def IsW11ZeroHalfLine (φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) : Prop :=
  ∃ ψ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ))),
    ∀ᵐ a ∂volume.restrict (Set.Ioi (0 : ℝ)), φ a = ∫ s in Set.Ioc 0 a, ψ s

/-- Unfolding of `IsW11ZeroHalfLine`. -/
@[simp, grind =]
theorem isW11ZeroHalfLine_iff (φ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    IsW11ZeroHalfLine φ ↔
      ∃ ψ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ᵐ a ∂volume.restrict (Set.Ioi (0 : ℝ)), φ a = ∫ s in Set.Ioc 0 a, ψ s :=
  Iff.rfl

/-- The Sobolev subspace $W^{1,1}_0((0, \infty), \mathbb{R})$ inside
$L^1((0, \infty), \mathbb{R})$. -/
def w11ZeroHalfLineSubmodule :
    Submodule ℝ (Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))) where
  carrier := {φ | IsW11ZeroHalfLine φ}
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ 1 HalfLineMeas,
      ae_restrict_mem measurableSet_Ioi] with a ha _
    have h0 : (0 : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 a)] fun _ ↦ (0 : ℝ) :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_zero ℝ 1 HalfLineMeas)
    rw [ha, Pi.zero_apply, integral_congr_ae h0, integral_zero]⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    obtain ⟨ψ₁, hψ₁⟩ := h₁
    obtain ⟨ψ₂, hψ₂⟩ := h₂
    refine ⟨ψ₁ + ψ₂, ?_⟩
    filter_upwards [Lp.coeFn_add φ₁ φ₂, hψ₁, hψ₂] with a hadd h1 h2
    have hi₁ : IntegrableOn ψ₁ (Ioc 0 a) :=
      (halfLineLp_integrable ψ₁).mono_set Ioc_subset_Ioi_self
    have hi₂ : IntegrableOn ψ₂ (Ioc 0 a) :=
      (halfLineLp_integrable ψ₂).mono_set Ioc_subset_Ioi_self
    have hae_add : (ψ₁ + ψ₂ : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 a)]
        fun s ↦ ψ₁ s + ψ₂ s :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_add ψ₁ ψ₂)
    rw [hadd, Pi.add_apply, h1, h2, integral_congr_ae hae_add, integral_add hi₁ hi₂]
  smul_mem' c {φ} hφ := by
    obtain ⟨ψ, hψ⟩ := hφ
    refine ⟨c • ψ, ?_⟩
    filter_upwards [Lp.coeFn_smul c φ, hψ] with a hsmul h1
    have hae_smul : (c • ψ : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 a)]
        fun s ↦ c * ψ s :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_smul c ψ)
    rw [hsmul, Pi.smul_apply, smul_eq_mul, h1, integral_congr_ae hae_smul, integral_const_mul]

private lemma tendsto_quot_of_isW11ZeroHalfLine
    {φ ψ : HalfLineL1Space}
    (hφψ : ∀ᵐ a ∂HalfLineMeas, φ a = ∫ s in Ioc 0 a, ψ s) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
        (rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.realOperator t φ - φ))
      (𝓝[>] 0) (𝓝 (-ψ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt
      (fun u : ℝ ↦ ‖rightShiftHalfLineL1CLM u ψ - ψ‖) 0 := by
    have h1 : ContinuousAt (fun u : ℝ ↦ rightShiftHalfLineL1CLM u ψ) 0 := by
      have h2 :=
        rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.realOperator_continuousAt_zero
          ψ
      simpa only [rightShiftHalfLineL1Semigroup_realOperator] using h2
    exact (h1.sub continuousAt_const).norm
  have hcont0 : ‖rightShiftHalfLineL1CLM 0 ψ - ψ‖ = 0 := by
    rw [rightShiftHalfLineL1CLM_of_nonpos le_rfl, ContinuousLinearMap.id_apply, sub_self, norm_zero]
  have hlim0 : Tendsto (fun u : ℝ ↦ ‖rightShiftHalfLineL1CLM u ψ - ψ‖) (𝓝 0) (𝓝 0) := by
    simpa [hcont0] using hcont.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hlim0 (ε / 2) (by linarith))
  refine ⟨δ, hδ_pos, fun t ht0 htdist ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht0
  have ht_nonneg : 0 ≤ t := ht_pos.le
  rw [rightShiftHalfLineL1Semigroup_realOperator, dist_eq_norm, sub_neg_eq_add]
  let F : ℝ → ℝ := fun a ↦ ∫ s in Ioc 0 a, ψ s
  have hpt_id : ∀ a ∈ Ioi (0 : ℝ),
      shiftRaw t F a - F a = - ∫ u in Ioc 0 t, shiftRaw u ψ a := by
    intro a ha
    have ha0 : 0 < a := mem_Ioi.mp ha
    by_cases hta : t < a
    · simp only [shiftRaw, F, ite_eq_left hta]
      have hsplit : Ioc 0 a = Ioc 0 (a - t) ∪ Ioc (a - t) a :=
        (Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hta.le) (by linarith)).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) (a - t)) (Ioc (a - t) a) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hi1 : IntegrableOn ψ (Ioc 0 (a - t)) :=
        (halfLineLp_integrable ψ).mono_set Ioc_subset_Ioi_self
      have hi2 : IntegrableOn ψ (Ioc (a - t) a) :=
        (halfLineLp_integrable ψ).mono_set (fun _ h ↦ lt_of_le_of_lt (sub_nonneg.mpr hta.le) h.1)
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
      have hsub_int : ∫ s in Ioc (a - t) a, ψ s = ∫ u in Ioc 0 t, ψ (a - u) := by
        have h1 : ∫ s in Ioc (a - t) a, ψ s = ∫ s in (a - t)..a, ψ s :=
          (intervalIntegral.integral_of_le (by linarith)).symm
        have h2 : ∫ u in Ioc 0 t, ψ (a - u) = ∫ u in (0 : ℝ)..t, ψ (a - u) :=
          (intervalIntegral.integral_of_le ht_nonneg).symm
        rw [h1, h2]
        simpa only [sub_zero] using
          (intervalIntegral.integral_comp_sub_left (fun x ↦ ψ x) a (a := 0) (b := t)).symm
      have hshift_eq : (∫ u in Ioc 0 t, if u < a then ψ (a - u) else 0) =
          ∫ u in Ioc 0 t, ψ (a - u) :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          ite_eq_left (lt_of_le_of_lt hu.2 hta)
      rw [hsub_int, hshift_eq]
      ring
    · push Not at hta
      simp only [shiftRaw, F, ite_eq_right (not_lt.mpr hta)]
      rw [zero_sub]
      congr 1
      have hsplit : Ioc 0 t = Ioc 0 a ∪ Ioc a t :=
        (Ioc_union_Ioc_eq_Ioc ha0.le hta).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hsub_int : ∫ u in Ioc 0 a, ψ (a - u) = ∫ s in Ioc 0 a, ψ s := by
        have h1 : ∫ u in Ioc 0 a, ψ (a - u) = ∫ u in (0 : ℝ)..a, ψ (a - u) :=
          (intervalIntegral.integral_of_le ha0.le).symm
        have h2 : ∫ s in Ioc 0 a, ψ s = ∫ s in (0 : ℝ)..a, ψ s :=
          (intervalIntegral.integral_of_le ha0.le).symm
        rw [h1, h2]
        simp [intervalIntegral.integral_comp_sub_left (fun x ↦ ψ x) a (a := 0) (b := a)]
      have hint_sub : IntegrableOn (fun u ↦ ψ (a - u)) (Ioc 0 a) := by
        have h1 : IntervalIntegrable (fun u ↦ ψ (a - u)) volume (a - 0) (a - a) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mpr
            ((halfLineLp_integrable ψ).mono_set Ioc_subset_Ioi_self)).comp_sub_left a
        rw [sub_zero, sub_self] at h1
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mp h1.symm
      have hint_u : IntegrableOn (fun u ↦ if u < a then ψ (a - u) else 0) (Ioc 0 t) := by
        rw [hsplit]
        refine IntegrableOn.union ?_ ?_
        · refine hint_sub.congr_fun_ae ?_
          have hae_ne : ∀ᵐ u ∂volume.restrict (Ioc 0 a), u ≠ a :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioc] with u hne hu
          exact (ite_eq_left (lt_of_le_of_ne hu.2 hne)).symm
        · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc a t)).congr_fun_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact (ite_eq_right (not_lt.mpr hu.1.le)).symm
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hint_u.mono_set (Ioc_subset_Ioc_right hta))
        (hint_u.mono_set (Ioc_subset_Ioc_left ha0.le))]
      have hleft : (∫ u in Ioc 0 a, if u < a then ψ (a - u) else 0) =
          ∫ u in Ioc 0 a, ψ (a - u) := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae_ne : ∀ᵐ u ∂volume, u ≠ a := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with u hne hu
        exact ite_eq_left (lt_of_le_of_ne hu.2 hne)
      have hright : (∫ u in Ioc a t, if u < a then ψ (a - u) else 0) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
        exact ite_eq_right (not_lt.mpr hu.1.le)
      rw [hleft, hright, add_zero, hsub_int]
  obtain ⟨g, hgm, hfg⟩ := Lp.aestronglyMeasurable ψ
  have hg_int : IntegrableOn g (Ioi 0) := (halfLineLp_integrable ψ).congr_fun_ae hfg
  have hmeas2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖shiftRaw p.1 g p.2 - g p.2‖)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioi 0))) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ shiftRaw p.1 g p.2) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hgm.measurable.comp (measurable_snd.sub measurable_fst)) measurable_const
    exact (hm1.sub (hgm.measurable.comp measurable_snd)).norm.aestronglyMeasurable
  have hbound_u : ∀ u ∈ Ioc (0 : ℝ) t,
      ∫ a in Ioi (0 : ℝ), ‖shiftRaw u g a - g a‖ ≤ 2 * ∫ y in Ioi (0 : ℝ), ‖g y‖ := by
    intro u hu
    have hi1 := integrableOn_shiftRaw hu.1.le hg_int
    calc ∫ a in Ioi (0 : ℝ), ‖shiftRaw u g a - g a‖
        ≤ ∫ a in Ioi (0 : ℝ), (‖shiftRaw u g a‖ + ‖g a‖) :=
          setIntegral_mono_on (hi1.sub hg_int).norm (hi1.norm.add hg_int.norm)
            measurableSet_Ioi fun a _ ↦ norm_sub_le _ _
      _ = (∫ a in Ioi (0 : ℝ), ‖shiftRaw u g a‖) + ∫ a in Ioi (0 : ℝ), ‖g a‖ :=
          integral_add hi1.norm hg_int.norm
      _ = 2 * ∫ y in Ioi (0 : ℝ), ‖g y‖ := by
          have hnorm_u : ∫ a in Ioi (0 : ℝ), ‖shiftRaw u g a‖ = ∫ y in Ioi (0 : ℝ), ‖g y‖ := by
            rw [integral_norm_eq_lintegral_eNorm hi1.1,
              integral_norm_eq_lintegral_eNorm hg_int.1]
            congr 1
            have h1 := eLpNorm_shiftRaw_one hu.1.le hgm.measurable
            rw [eLpNorm_one_eq_lintegral_eNorm hi1.1,
              eLpNorm_one_eq_lintegral_eNorm hg_int.1] at h1
            exact h1
          linarith
  have hprod_g : Integrable (fun p : ℝ × ℝ ↦ ‖shiftRaw p.1 g p.2 - g p.2‖)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hmeas2]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ((integrableOn_shiftRaw hu.1.le hg_int).sub hg_int).norm
    · refine (integrableOn_const (C := 2 * ∫ y in Ioi (0 : ℝ), ‖g y‖) (by simp)).mono'
        (by simpa only [norm_norm] using AEStronglyMeasurable.integral_prod_right' hmeas2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
      simpa only [norm_norm] using hbound_u u hu
  have hψg_int : IntegrableOn (fun a ↦ ∫ u in Ioc 0 t, ‖shiftRaw u g a - g a‖) (Ioi 0) :=
    hprod_g.integral_prod_right
  have hae_lhs : (((1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ : HalfLineL1Space) : ℝ → ℝ)
      =ᵐ[HalfLineMeas] fun a ↦ -(1 / t) * ∫ u in Ioc 0 t, (shiftRaw u ψ a - ψ a) := by
    filter_upwards [Lp.coeFn_add ((1 / t) • (rightShiftHalfLineL1CLM t φ - φ)) ψ,
      Lp.coeFn_smul (1 / t) (rightShiftHalfLineL1CLM t φ - φ),
      Lp.coeFn_sub (rightShiftHalfLineL1CLM t φ) φ,
      rightShiftHalfLineL1CLM_ae_eq ht_nonneg φ,
      shiftRaw_ae_congr ht_nonneg hφψ, hφψ, ae_restrict_mem measurableSet_Ioi]
      with a hadd hsmul hsub hclm hsf hφa ha
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hclm]
    change (1 / t) * (shiftRaw t φ a - φ a) + ψ a = _
    rw [hsf, hφa, hpt_id a ha]
    have hint_u1 : IntegrableOn (fun u ↦ shiftRaw u ψ a) (Ioc 0 t) := by
      have ha0 : 0 < a := mem_Ioi.mp ha
      by_cases hta : t < a
      · have heq : EqOn (fun u ↦ shiftRaw u ψ a) (fun u ↦ ψ (a - u)) (Ioc 0 t) :=
          fun u hu ↦ ite_eq_left (lt_of_le_of_lt hu.2 hta)
        have h1 : IntervalIntegrable (fun u ↦ ψ (a - u)) volume (a - (a - t)) (a - a) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
            ((halfLineLp_integrable ψ).mono_set
              (fun _ h ↦ lt_of_le_of_lt (sub_nonneg.mpr hta.le) h.1))).comp_sub_left a
        rw [sub_sub_self, sub_self] at h1
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg).mp h1.symm).congr_fun
          heq.symm measurableSet_Ioc
      · push Not at hta
        have hsplit : Ioc 0 t = Ioc 0 a ∪ Ioc a t := (Ioc_union_Ioc_eq_Ioc ha0.le hta).symm
        rw [hsplit]
        refine IntegrableOn.union ?_ ?_
        · have h1 : IntervalIntegrable (fun u ↦ ψ (a - u)) volume a 0 := by
            simpa only [sub_zero, sub_self] using
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mpr
                ((halfLineLp_integrable ψ).mono_set Ioc_subset_Ioi_self)).comp_sub_left a
          have hsub_int : IntegrableOn (fun u ↦ ψ (a - u)) (Ioc 0 a) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mp h1.symm
          refine hsub_int.congr_fun_ae ?_
          have hae_ne : ∀ᵐ u ∂volume.restrict (Ioc 0 a), u ≠ a :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioc] with u hne hu
          exact (ite_eq_left (lt_of_le_of_ne hu.2 hne)).symm
        · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc a t)).congr_fun_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact (ite_eq_right (not_lt.mpr hu.1.le)).symm
    have hint_u2 : IntegrableOn (fun _ : ℝ ↦ ψ a) (Ioc 0 t) := integrableOn_const (by simp)
    rw [integral_sub hint_u1 hint_u2, setIntegral_const, Real.volume_real_Ioc_of_le ht_nonneg,
      sub_zero, smul_eq_mul]
    field_simp [ht_pos.ne']
    ring
  have hnorm_ae_le : ∀ᵐ a ∂HalfLineMeas,
      ‖(((1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ : HalfLineL1Space) : ℝ → ℝ) a‖ ≤
        (1 / t) * ∫ u in Ioc 0 t, ‖shiftRaw u g a - g a‖ := by
    filter_upwards [hae_lhs, ae_restrict_mem measurableSet_Ioi, hfg] with a ha ha0 hfg_a
    rw [ha, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr ht_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr ht_nonneg)
    have hcong_u : ∫ u in Ioc 0 t, (shiftRaw u ψ a - ψ a) =
        ∫ u in Ioc 0 t, (shiftRaw u g a - g a) := by
      have hae_u : ∀ᵐ u ∂volume.restrict (Ioc 0 t),
          shiftRaw u ψ a - ψ a = shiftRaw u g a - g a := by
        have hmeas_bad : MeasurableSet {y : ℝ | (ψ : ℝ → ℝ) y ≠ g y} :=
          (measurableSet_eq_fun (Lp.stronglyMeasurable ψ).measurable hgm.measurable).compl
        have hnull : volume ({y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y}) = 0 := by
          have h1 := ae_iff.mp hfg
          rw [Measure.restrict_apply hmeas_bad] at h1
          convert h1 using 2
          ext y; simp [and_comm]
        have hbad : {u ∈ Ioc (0 : ℝ) t | shiftRaw u ψ a - ψ a ≠ shiftRaw u g a - g a} ⊆
            (fun y : ℝ ↦ a - y) '' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y} := by
          intro u ⟨_, hne⟩
          simp only [shiftRaw] at hne
          by_cases hua : u < a
          · rw [ite_eq_left hua, ite_eq_left hua] at hne
            refine ⟨a - u, ⟨⟨sub_pos.mpr hua, ?_⟩, sub_sub_cancel a u⟩⟩
            intro heq
            exact absurd (by rw [heq, hfg_a]) hne
          · rw [ite_eq_right hua, ite_eq_right hua] at hne
            exact absurd (by simp [hfg_a]) hne
        have hvol0 :
            volume {u ∈ Ioc (0 : ℝ) t | shiftRaw u ψ a - ψ a ≠ shiftRaw u g a - g a} = 0 := by
          refine measure_mono_null hbad ?_
          have h1 : (fun y : ℝ ↦ a - y) = (fun z : ℝ ↦ z + a) ∘ Neg.neg := by
            ext y; simp [sub_eq_add_neg, add_comm]
          rw [h1, Set.image_comp]
          have hneg_eq : Neg.neg '' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y} =
              Neg.neg ⁻¹' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y} :=
            (MeasurableEquiv.neg ℝ).image_eq_preimage_symm _
          have hadd_eq : (fun z : ℝ ↦ z + a) ''
              (Neg.neg '' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y}) =
              (fun z : ℝ ↦ z + (-a)) ⁻¹'
                (Neg.neg '' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y}) :=
            (MeasurableEquiv.addRight a).image_eq_preimage_symm _
          have hmeas_bad_ioi : MeasurableSet {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y} :=
            measurableSet_Ioi.inter hmeas_bad
          have hmeas_neg : MeasurableSet
              (Neg.neg '' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y}) := by
            rw [hneg_eq]; exact measurable_neg hmeas_bad_ioi
          have hneg_vol : volume (Neg.neg ⁻¹' {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y}) =
              volume {y ∈ Ioi (0 : ℝ) | (ψ : ℝ → ℝ) y ≠ g y} :=
            (Measure.measurePreserving_neg volume).measure_preimage hmeas_bad_ioi.nullMeasurableSet
          rw [hadd_eq,
            (measurePreserving_add_right volume (-a)).measure_preimage hmeas_neg.nullMeasurableSet,
            hneg_eq, hneg_vol, hnull]
        rw [ae_iff]
        have hmeas_u : MeasurableSet {u : ℝ | shiftRaw u ψ a - ψ a ≠ shiftRaw u g a - g a} := by
          have hmψ : Measurable (fun u : ℝ ↦ shiftRaw u ψ a) :=
            Measurable.ite measurableSet_Iio
              ((Lp.stronglyMeasurable ψ).measurable.comp (measurable_const.sub measurable_id))
              measurable_const
          have hmg : Measurable (fun u : ℝ ↦ shiftRaw u g a) :=
            Measurable.ite measurableSet_Iio
              (hgm.measurable.comp (measurable_const.sub measurable_id)) measurable_const
          exact (measurableSet_eq_fun (hmψ.sub measurable_const) (hmg.sub measurable_const)).compl
        rw [Measure.restrict_apply hmeas_u]
        convert hvol0 using 2
        ext u
        simp [and_comm]
      exact integral_congr_ae hae_u
    rw [hcong_u]
    exact norm_integral_le_integral_norm _
  have hnorm_bound : ‖(1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ‖ ≤
      (1 / t) * ∫ u in Ioc 0 t, ‖rightShiftHalfLineL1CLM u ψ - ψ‖ := by
    have hint := (memLp_one_iff_integrable.mp
      (Lp.memLp (((1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ : HalfLineL1Space)))).norm
    rw [L1.norm_eq_integral_norm]
    calc ∫ a in Ioi (0 : ℝ),
          ‖(((1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ : HalfLineL1Space) : ℝ → ℝ) a‖
        ≤ ∫ a in Ioi (0 : ℝ), (1 / t) * ∫ u in Ioc 0 t, ‖shiftRaw u g a - g a‖ :=
          integral_mono_ae hint (hψg_int.const_mul (1 / t)) hnorm_ae_le
      _ = (1 / t) * ∫ a in Ioi (0 : ℝ), ∫ u in Ioc 0 t, ‖shiftRaw u g a - g a‖ :=
          integral_const_mul _ _
      _ = (1 / t) * ∫ u in Ioc 0 t, ∫ a in Ioi (0 : ℝ), ‖shiftRaw u g a - g a‖ := by
          rw [← integral_integral_swap hprod_g]
      _ = (1 / t) * ∫ u in Ioc 0 t, ‖rightShiftHalfLineL1CLM u ψ - ψ‖ := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hu0 : 0 ≤ u := hu.1.le
          have hae_u : ((rightShiftHalfLineL1CLM u ψ - ψ : HalfLineL1Space) : ℝ → ℝ)
              =ᵐ[HalfLineMeas] fun a ↦ shiftRaw u g a - g a := by
            filter_upwards [Lp.coeFn_sub (rightShiftHalfLineL1CLM u ψ) ψ,
              rightShiftHalfLineL1CLM_ae_eq hu0 ψ,
              shiftRaw_ae_congr hu0 hfg, hfg] with a hsub hclm hsg hfg_a
            rw [hsub, Pi.sub_apply, hclm]
            change shiftRaw u ψ a - (ψ : ℝ → ℝ) a = shiftRaw u g a - g a
            rw [hsg, hfg_a]
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae (hae_u.symm.mono fun _ ha ↦ congrArg norm ha)
  have hint_eps : ∫ u in Ioc 0 t, ‖rightShiftHalfLineL1CLM u ψ - ψ‖ ≤ t * (ε / 2) := by
    have hcont_u : ContinuousOn (fun u : ℝ ↦ ‖rightShiftHalfLineL1CLM u ψ - ψ‖) (Icc 0 t) := by
      have h1 : Continuous (fun u : ℝ ↦ rightShiftHalfLineL1CLM u ψ) := by
        have h2 :=
          rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply
            ψ
        simpa only [rightShiftHalfLineL1Semigroup_realOperator] using h2
      exact (h1.sub continuous_const).norm.continuousOn
    calc ∫ u in Ioc 0 t, ‖rightShiftHalfLineL1CLM u ψ - ψ‖
        ≤ ∫ _ in Ioc 0 t, (ε / 2) := by
          refine setIntegral_mono_on (hcont_u.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
          have hudist : dist u 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
            have htd : dist t 0 < δ := htdist
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
            exact lt_of_le_of_lt hu.2 htd
          have h1 := hδ hudist
          dsimp only [Set.mem_ofPred_eq] at h1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          exact h1.le
      _ = t * (ε / 2) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ht_nonneg, sub_zero, smul_eq_mul]
  calc ‖(1 / t) • (rightShiftHalfLineL1CLM t φ - φ) + ψ‖
      ≤ (1 / t) * ∫ u in Ioc 0 t, ‖rightShiftHalfLineL1CLM u ψ - ψ‖ := hnorm_bound
    _ ≤ (1 / t) * (t * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hint_eps (one_div_nonneg.mpr ht_nonneg)
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := by linarith

private lemma ae_eq_zero_of_setIntegral_Ioc_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0))
    (hIoc : ∀ b : ℝ, 0 < b → ∫ s in Ioc 0 b, f s = 0) :
    f =ᵐ[HalfLineMeas] 0 := by
  let fpos : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (f s) 0)
  let fneg : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (-f s) 0)
  have hfpos_meas : AEMeasurable fpos HalfLineMeas :=
    (hf.1.sup aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
  have hfneg_meas : AEMeasurable fneg HalfLineMeas :=
    (hf.1.neg.sup aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
  let μpos : Measure ℝ := HalfLineMeas.withDensity fpos
  let μneg : Measure ℝ := HalfLineMeas.withDensity fneg
  have hfin_pos : IsFiniteMeasure μpos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ s, fpos s ∂HalfLineMeas ≤ ∫⁻ s, ‖f s‖ₑ ∂HalfLineMeas := by
      refine lintegral_mono fun s ↦ ?_
      simp only [fpos, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
    exact lt_of_le_of_lt hle hf.2
  have hfin_neg : IsFiniteMeasure μneg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ s, fneg s ∂HalfLineMeas ≤ ∫⁻ s, ‖f s‖ₑ ∂HalfLineMeas := by
      refine lintegral_mono fun s ↦ ?_
      simp only [fneg, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
    exact lt_of_le_of_lt hle hf.2
  have hμ_eq : μpos = μneg := by
    refine Measure.ext_of_Ioc μpos μneg fun a b hab ↦ ?_
    have htoReal : (μpos (Ioc a b)).toReal = (μneg (Ioc a b)).toReal := by
      rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
      have h1 : (∫⁻ s in Ioc a b, fpos s ∂HalfLineMeas).toReal =
          ∫ s in Ioc a b, max (f s) (0 : ℝ) ∂HalfLineMeas := by
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun s ↦ max (f s) (0 : ℝ))
          (ae_of_all _ fun _ ↦ le_max_right _ _)
          (hf.1.sup aestronglyMeasurable_const).restrict]
      have h2 : (∫⁻ s in Ioc a b, fneg s ∂HalfLineMeas).toReal =
          ∫ s in Ioc a b, max (-f s) (0 : ℝ) ∂HalfLineMeas := by
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun s ↦ max (-f s) (0 : ℝ))
          (ae_of_all _ fun _ ↦ le_max_right _ _)
          (hf.1.neg.sup aestronglyMeasurable_const).restrict]
      rw [h1, h2]
      apply sub_eq_zero.mp
      have hsub_int : (∫ s in Ioc a b, max (f s) (0 : ℝ) ∂HalfLineMeas) -
          (∫ s in Ioc a b, max (-f s) (0 : ℝ) ∂HalfLineMeas) =
          ∫ s in Ioc a b, f s ∂HalfLineMeas := by
        have hf_ab : Integrable f (HalfLineMeas.restrict (Ioc a b)) :=
          hf.integrableOn.mono_set (subset_univ _)
        have h0_ab : Integrable (fun _ : ℝ ↦ (0 : ℝ)) (HalfLineMeas.restrict (Ioc a b)) := by
          rw [Measure.restrict_restrict measurableSet_Ioc]
          exact integrableOn_const
            (hs := ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne)
        change (∫ s in Ioc a b, (f ⊔ fun _ : ℝ ↦ (0 : ℝ)) s ∂HalfLineMeas) -
            (∫ s in Ioc a b, (-f ⊔ fun _ : ℝ ↦ (0 : ℝ)) s ∂HalfLineMeas) =
            ∫ s in Ioc a b, f s ∂HalfLineMeas
        rw [← integral_sub (hf_ab.sup h0_ab) (hf_ab.neg.sup h0_ab)]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        simp only [Pi.sup_apply, Pi.neg_apply]
        change max (f s) 0 - max (-f s) 0 = f s
        rcases le_total 0 (f s) with hs | hs
        · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
        · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]
      rw [hsub_int, Measure.restrict_restrict measurableSet_Ioc]
      by_cases hb0 : b ≤ 0
      · have hemp : Ioc a b ∩ Ioi (0 : ℝ) = ∅ := by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
          intro ⟨⟨_, hsb⟩, hs0⟩; linarith
        rw [hemp, setIntegral_empty]
      · push Not at hb0
        by_cases ha0 : a ≤ 0
        · have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc 0 b := by
            ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
            exact ⟨fun ⟨⟨_, hsb⟩, hs0⟩ ↦ ⟨hs0, hsb⟩, fun ⟨hs0, hsb⟩ ↦ ⟨⟨by linarith, hsb⟩, hs0⟩⟩
          rw [hinter, hIoc b hb0]
        · push Not at ha0
          have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc a b := by
            ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_trans ha0 h.1⟩⟩
          rw [hinter]
          have hsplit : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha0.le hab.le).symm
          have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
          have h0 : ∫ s in Ioc 0 b, f s = (∫ s in Ioc 0 a, f s) + ∫ s in Ioc a b, f s := by
            rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
              (hf.mono_set Ioc_subset_Ioi_self)
              (hf.mono_set (fun _ h ↦ lt_of_le_of_lt ha0.le h.1))]
          linarith [hIoc a ha0, hIoc b hb0]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μpos _) (measure_ne_top μneg _)).mp htoReal
  have hae_dens := (withDensity_eq_iff_of_sigmaFinite hfpos_meas hfneg_meas).mp hμ_eq
  filter_upwards [hae_dens] with s hs
  rw [Pi.zero_apply]
  have h0 : ENNReal.ofReal (max (f s) 0) = ENNReal.ofReal (max (-f s) 0) := hs
  rcases le_total 0 (f s) with hfs | hfs
  · rw [max_eq_left hfs, max_eq_right (neg_nonpos.mpr hfs), ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 hfs
  · rw [max_eq_right hfs, max_eq_left (neg_nonneg.mpr hfs), ENNReal.ofReal_zero,
      eq_comm, ENNReal.ofReal_eq_zero] at h0
    linarith

/-- The domain of the infinitesimal generator of `rightShiftHalfLineL1Semigroup` is
`w11ZeroHalfLineSubmodule` ($W^{1,1}_0((0, \infty), \mathbb{R})$). -/
theorem rightShiftHalfLineL1Semigroup_generator_domain :
    rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.generator.domain =
      w11ZeroHalfLineSubmodule := by
  let S := rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup
  ext φ
  rw [S.generator_domain, S.mem_domain_iff_tendsto]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    let ψ : HalfLineL1Space := -y
    let ψ_ext : ℝ → ℝ := fun u ↦ if 0 < u then (ψ : ℝ → ℝ) u else 0
    have hψ_ext_loc : LocallyIntegrable ψ_ext volume := by
      intro x
      refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      have hsub : Ioo (x - 1) (x + 1) ⊆ Ioi 0 ∪ Iic 0 := fun s _ ↦
        (lt_or_ge 0 s).imp id fun h ↦ mem_Iic.mpr h
      have hpos : IntegrableOn ψ_ext (Ioi 0) :=
        (halfLineLp_integrable ψ).congr_fun_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          simp [ψ_ext, mem_Ioi.mp hu])
      have hneg : IntegrableOn ψ_ext (Iic 0) :=
        (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0)).congr_fun
          (fun _ hu ↦ (ite_eq_right (not_lt.mpr (mem_Iic.mp hu))).symm) measurableSet_Iic
      exact (hpos.union hneg).mono_set hsub
    let G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ψ_ext u
    have hG_cont : Continuous G :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_iff.mpr
          ((hψ_ext_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)) 0
    have hG_eq_Ioc : ∀ b : ℝ, 0 ≤ b → G b = ∫ u in Ioc 0 b, ψ u := by
      intro b hb
      simp only [G, intervalIntegral.integral_of_le hb]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      simp [ψ_ext, hu.1]
    have hG_int_Ioi : ∀ b : ℝ, 0 < b → IntegrableOn G (Ioc 0 b) :=
      fun _ _ ↦ hG_cont.integrableOn_Ioc
    have h_avg_phi : ∀ b : ℝ, 0 < b →
        Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in Ioc (b - t) b, φ s)
          (𝓝[>] 0) (𝓝 (G b)) := by
      intro b hb
      let Λ : HalfLineL1Space →ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ ∫ a in Ioc 0 b, f a
          map_add' := fun f₁ f₂ ↦ by
            have hae : (f₁ + f₂ : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 b)]
                fun a ↦ f₁ a + f₂ a :=
              ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_add f₁ f₂)
            rw [integral_congr_ae hae, integral_add
              ((halfLineLp_integrable f₁).mono_set Ioc_subset_Ioi_self)
              ((halfLineLp_integrable f₂).mono_set Ioc_subset_Ioi_self)]
          map_smul' := fun c f ↦ by
            have hae : (c • f : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 b)]
                fun a ↦ c * f a :=
              ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_smul c f)
            rw [RingHom.id_apply, integral_congr_ae hae, integral_const_mul, smul_eq_mul] }
      let Λc : HalfLineL1Space →L[ℝ] ℝ :=
        Λ.mkContinuous 1 fun f ↦ by
          rw [one_mul]
          calc ‖∫ a in Ioc 0 b, f a‖
              ≤ ∫ a in Ioc 0 b, ‖f a‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ a in Ioi (0 : ℝ), ‖f a‖ :=
                setIntegral_mono_set (halfLineLp_integrable f).norm
                  (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (Eventually.of_forall Ioc_subset_Ioi_self)
            _ = ‖f‖ := by
                have hf_meas : AEStronglyMeasurable (f : ℝ → ℝ) (volume.restrict (Ioi 0)) :=
                  Lp.aestronglyMeasurable f
                rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hf_meas,
                  integral_norm_eq_lintegral_eNorm hf_meas]
      have hΛ_tendsto := (Λc.continuous.tendsto y).comp hy
      have hΛ_neg : Tendsto (fun t : ℝ ↦ -(Λc ((1 / t) • (S.realOperator t φ - φ))))
          (𝓝[>] 0) (𝓝 (-Λc y)) := hΛ_tendsto.neg
      have h_target : -Λc y = G b := by
        rw [hG_eq_Ioc b hb.le]
        change -(∫ a in Ioc 0 b, y a) = ∫ a in Ioc 0 b, (-y : HalfLineL1Space) a
        have hae_neg : (-y : HalfLineL1Space) =ᵐ[volume.restrict (Ioc 0 b)] fun a ↦ -y a :=
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_neg y)
        rw [integral_congr_ae hae_neg, integral_neg]
      rw [h_target] at hΛ_neg
      refine hΛ_neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb] with t ht
      have ht0 : 0 < t := ht.1
      have htb : t < b := ht.2
      have hΛ_eq : -(Λc ((1 / t) • (S.realOperator t φ - φ))) =
          -((1 / t) * ∫ a in Ioc 0 b,
            ((S.realOperator t φ - φ : HalfLineL1Space) : ℝ → ℝ) a) := by
        simp only [Λc, LinearMap.mkContinuous_apply, Λ, LinearMap.coe_mk, AddHom.coe_mk]
        have hae_smul : ((1 / t) • (S.realOperator t φ - φ) : HalfLineL1Space)
            =ᵐ[volume.restrict (Ioc 0 b)] fun a ↦
              (1 / t) * ((S.realOperator t φ - φ : HalfLineL1Space) : ℝ → ℝ) a :=
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
            (Lp.coeFn_smul (1 / t) (S.realOperator t φ - φ))
        rw [integral_congr_ae hae_smul, integral_const_mul]
      rw [hΛ_eq]
      have hae_sub : ((S.realOperator t φ - φ : HalfLineL1Space) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioc 0 b)] fun a ↦ shiftRaw t φ a - φ a := by
        refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ?_
        filter_upwards [Lp.coeFn_sub (S.realOperator t φ) φ,
          rightShiftHalfLineL1CLM_ae_eq ht0.le φ] with a hsub hclm
        rw [hsub, Pi.sub_apply, rightShiftHalfLineL1Semigroup_realOperator, hclm]
        rfl
      rw [integral_congr_ae hae_sub,
        integral_sub ((integrableOn_shiftRaw ht0.le (halfLineLp_integrable φ)).mono_set
          Ioc_subset_Ioi_self) ((halfLineLp_integrable φ).mono_set Ioc_subset_Ioi_self)]
      have hsplit_b : Ioc 0 b = Ioc 0 t ∪ Ioc t b := (Ioc_union_Ioc_eq_Ioc ht0.le htb.le).symm
      have hdisj_b : Disjoint (Ioc (0 : ℝ) t) (Ioc t b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hshift_b : ∫ a in Ioc 0 b, shiftRaw t φ a = ∫ s in Ioc 0 (b - t), φ s := by
        rw [hsplit_b, setIntegral_union hdisj_b measurableSet_Ioc
          ((integrableOn_shiftRaw ht0.le (halfLineLp_integrable φ)).mono_set Ioc_subset_Ioi_self)
          ((integrableOn_shiftRaw ht0.le (halfLineLp_integrable φ)).mono_set
            (fun _ h ↦ lt_trans ht0 h.1))]
        have h0 : ∫ a in Ioc 0 t, shiftRaw t φ a = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ite_eq_right (not_lt.mpr ha.2)
        have h1 : ∫ a in Ioc t b, shiftRaw t φ a = ∫ a in Ioc t b, φ (a - t) :=
          setIntegral_congr_fun measurableSet_Ioc fun _ ha ↦ ite_eq_left ha.1
        rw [h0, zero_add, h1]
        have hi1 : ∫ a in Ioc t b, φ (a - t) = ∫ a in t..b, φ (a - t) :=
          (intervalIntegral.integral_of_le htb.le).symm
        have hi2 : ∫ s in Ioc 0 (b - t), φ s = ∫ s in (0 : ℝ)..(b - t), φ s :=
          (intervalIntegral.integral_of_le (by linarith)).symm
        rw [hi1, hi2]
        simp [intervalIntegral.integral_comp_sub_right (fun x ↦ φ x) t (a := t) (b := b)]
      have hsplit_phi : Ioc 0 b = Ioc 0 (b - t) ∪ Ioc (b - t) b :=
        (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
      have hdisj_phi : Disjoint (Ioc (0 : ℝ) (b - t)) (Ioc (b - t) b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hphi_b : ∫ a in Ioc 0 b, φ a =
          (∫ s in Ioc 0 (b - t), φ s) + ∫ s in Ioc (b - t) b, φ s := by
        rw [hsplit_phi, setIntegral_union hdisj_phi measurableSet_Ioc
          ((halfLineLp_integrable φ).mono_set Ioc_subset_Ioi_self)
          ((halfLineLp_integrable φ).mono_set (fun _ h ↦ lt_of_le_of_lt (by linarith) h.1))]
      rw [hshift_b, hphi_b]
      ring
    have h_avg_G : ∀ b : ℝ, 0 < b →
        Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in Ioc (b - t) b, G s)
          (𝓝[>] 0) (𝓝 (G b)) := by
      intro b _
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp (hG_cont.tendsto b) (ε / 2) (by linarith))
      refine ⟨δ, hδ_pos, fun t ht0 htdist ↦ ?_⟩
      have ht_pos : 0 < t := mem_Ioi.mp ht0
      have htd : t < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htdist
        exact htdist
      have h_eq_G : G b = (1 / t) * ∫ _ in Ioc (b - t) b, G b := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel,
          smul_eq_mul]
        field_simp [ht_pos.ne']
      rw [h_eq_G, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos),
        ← integral_sub hG_cont.integrableOn_Ioc (integrableOn_const (by simp)), ← Real.norm_eq_abs]
      calc (1 / t) * ‖∫ s in Ioc (b - t) b, (G s - G b)‖
          ≤ (1 / t) * ∫ s in Ioc (b - t) b, ‖G s - G b‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (one_div_nonneg.mpr ht_pos.le)
        _ ≤ (1 / t) * ∫ _ in Ioc (b - t) b, (ε / 2) := by
            refine mul_le_mul_of_nonneg_left
              (setIntegral_mono_on (hG_cont.sub continuous_const).norm.integrableOn_Ioc
                (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦ ?_)
              (one_div_nonneg.mpr ht_pos.le)
            have hsdist : dist s b < δ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
              linarith [hs.1]
            have h1 := hδ hsdist
            simp only [Set.mem_ofPred_eq, Real.dist_eq] at h1
            exact h1.le
        _ = ε / 2 := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel,
              smul_eq_mul]
            field_simp [ht_pos.ne']
        _ < ε := by linarith
    let f_ext : ℝ → ℝ := fun s ↦ if 0 < s then (φ : ℝ → ℝ) s - G s else 0
    have hf_ext_loc : LocallyIntegrable f_ext volume := by
      intro x
      refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      have hsub : Ioo (x - 1) (x + 1) ⊆ Ioc 0 (max (x + 1) 1) ∪ Iic 0 := fun s hs ↦
        (lt_or_ge 0 s).imp (fun h0 ↦ ⟨h0, le_trans hs.2.le (le_max_left _ _)⟩)
          (fun hle ↦ mem_Iic.mpr hle)
      have hint_pos : IntegrableOn f_ext (Ioc 0 (max (x + 1) 1)) := by
        have hpos_mem : 0 < max (x + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine (((halfLineLp_integrable φ).mono_set Ioc_subset_Ioi_self).sub
          (hG_int_Ioi _ hpos_mem)).congr_fun_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simp [f_ext, hs.1]
      have hint_neg : IntegrableOn f_ext (Iic 0) := by
        refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0)).congr_fun_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        simp [f_ext, not_lt.mpr (mem_Iic.mp hs)]
      exact (hint_pos.union hint_neg).mono_set hsub
    let H : ℝ → ℝ := fun b ↦ ∫ s in (0 : ℝ)..b, f_ext s
    have hH_cont : Continuous H :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_iff.mpr
          ((hf_ext_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)) 0
    have hH_zero : H 0 = 0 := intervalIntegral.integral_same
    have hH_left_deriv : ∀ b : ℝ, 0 < b → HasDerivWithinAt H 0 (Iic b) b := by
      intro b hb
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hlim : Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in Ioc (b - t) b, (φ s - G s))
          (𝓝[>] 0) (𝓝 0) := by
        have hsub_lim := (h_avg_phi b hb).sub (h_avg_G b hb)
        rw [sub_self] at hsub_lim
        refine hsub_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hb] with t ht
        rw [integral_sub ((halfLineLp_integrable φ).mono_set
            (fun _ (h : _ ∈ Ioc (b - t) b) ↦ lt_of_le_of_lt (sub_nonneg.mpr ht.2.le) h.1))
          hG_cont.integrableOn_Ioc, mul_sub]
      have hinv_map : Tendsto (fun x : ℝ ↦ b - x) (𝓝[<] b) (𝓝[>] 0) := by
        have hcont_sub : Tendsto (fun x : ℝ ↦ b - x) (𝓝 b) (𝓝 0) := by
          simpa using (tendsto_id.const_sub b : Tendsto (fun x : ℝ ↦ b - x) (𝓝 b) (𝓝 (b - b)))
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hcont_sub.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr (mem_Iio.mp hx)
      have hsdiff : Iic b \ {b} = Iio b := by
        ext x
        simp only [Set.mem_sdiff, mem_Iic, mem_singleton_iff, mem_Iio]
        exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2, fun h ↦ ⟨h.le, h.ne⟩⟩
      rw [hsdiff]
      refine (hlim.comp hinv_map).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with x hx
      have hxb : x < b := hx.2
      have hx0 : 0 < x := hx.1
      simp only [Function.comp_apply, slope_def_field, H]
      have hH_sub : (∫ s in (0 : ℝ)..x, f_ext s) - ∫ s in (0 : ℝ)..b, f_ext s =
          - ∫ s in Ioc x b, (φ s - G s) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_iff.mpr
              ((hf_ext_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc))
            (intervalIntegrable_iff.mpr
              ((hf_ext_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)),
          add_sub_cancel_left, intervalIntegral.integral_symm x b,
          intervalIntegral.integral_of_le hxb.le]
        have heq_f : EqOn f_ext (fun s ↦ φ s - G s) (Ioc x b) := fun s hs ↦ by
          simp [f_ext, lt_trans hx0 hs.1]
        rw [setIntegral_congr_fun measurableSet_Ioc heq_f]
      rw [hH_sub, sub_sub_cancel, one_div, inv_mul_eq_div,
        div_eq_div_iff (sub_pos.mpr hxb).ne' (sub_ne_zero.mpr hxb.ne)]
      ring
    have hH_eq_zero : ∀ b : ℝ, 0 ≤ b → H b = 0 := by
      intro b hb
      rcases hb.eq_or_lt with rfl | hb_pos
      · exact hH_zero
      · let K : ℝ → ℝ := fun u ↦ H (-u)
        have hK_cont : ContinuousOn K (Icc (-b) 0) :=
          (hH_cont.comp continuous_neg).continuousOn
        have hK_deriv : ∀ u ∈ Ico (-b) 0, HasDerivWithinAt K 0 (Ici u) u := by
          intro u hu
          have hu_neg : 0 < -u := neg_pos.mpr hu.2
          have h1 := hH_left_deriv (-u) hu_neg
          have h2 : HasDerivWithinAt (fun z : ℝ ↦ -z) (-1) (Ici u) u :=
            (hasDerivAt_neg u).hasDerivWithinAt
          have hmaps : MapsTo (fun z : ℝ ↦ -z) (Ici u) (Iic (-u)) :=
            fun z hz ↦ neg_le_neg (mem_Ici.mp hz)
          have hcomp : HasDerivWithinAt (H ∘ Neg.neg) 0 (Ici u) u := by
            simpa using HasDerivWithinAt.comp u h1 h2 hmaps
          exact hcomp
        have hK_le1 : K 0 ≤ gronwallBound (K (-b)) 0 0 (0 - (-b)) :=
          le_gronwallBound_of_liminf_deriv_right_le hK_cont
            (fun u hu r hr ↦ by
              have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hK_deriv u hu)
              rw [Ici_sdiff_left] at hsl
              have hr0 : (0 : ℝ) < r := by linarith
              refine (hsl.eventually (gt_mem_nhds hr0)).frequently.mono fun z hz ↦ ?_
              simpa [slope_def_field, div_eq_inv_mul] using hz)
            le_rfl (fun _ _ ↦ le_rfl) 0 (right_mem_Icc.mpr (neg_nonpos.mpr hb_pos.le))
        have hK_neg_cont : ContinuousOn (fun u ↦ -K u) (Icc (-b) 0) := hK_cont.neg
        have hK_le2 : -K 0 ≤ gronwallBound (-K (-b)) 0 0 (0 - (-b)) :=
          le_gronwallBound_of_liminf_deriv_right_le hK_neg_cont
            (fun u hu r hr ↦ by
              have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hK_deriv u hu).neg
              rw [Ici_sdiff_left] at hsl
              have hr0 : (-0 : ℝ) < r := by linarith
              refine (hsl.eventually (gt_mem_nhds hr0)).frequently.mono fun z hz ↦ ?_
              simpa [slope_def_field, div_eq_inv_mul] using hz)
            le_rfl (fun _ _ ↦ le_rfl) 0 (right_mem_Icc.mpr (neg_nonpos.mpr hb_pos.le))
        simp only [gronwallBound_K0, zero_mul, add_zero, K, neg_zero, neg_neg, hH_zero]
          at hK_le1 hK_le2
        linarith
    have hIoc_zero : ∀ b : ℝ, 0 < b → ∫ s in Ioc 0 b, (φ s - G s) = 0 := by
      intro b hb
      have hHb := hH_eq_zero b hb.le
      simp only [H, intervalIntegral.integral_of_le hb.le] at hHb
      have heq_f : EqOn f_ext (fun s ↦ φ s - G s) (Ioc 0 b) := fun s hs ↦ by
        simp [f_ext, hs.1]
      rwa [setIntegral_congr_fun measurableSet_Ioc heq_f] at hHb
    have hsplit_union : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n + 1 : ℝ) := by
      ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun hs ↦ ⟨⌊s⌋₊, hs, by linarith [Nat.lt_floor_add_one s]⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
    have hae_n : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 (n + 1 : ℝ)), φ s - G s = 0 := by
      intro n
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hint_n : IntegrableOn (fun s ↦ φ s - G s) (Ioc 0 (n + 1 : ℝ)) :=
        ((halfLineLp_integrable φ).mono_set Ioc_subset_Ioi_self).sub (hG_int_Ioi _ hn_pos)
      let fn : ℝ → ℝ := (Ioc 0 (n + 1 : ℝ)).indicator (fun s ↦ φ s - G s)
      have hfn_int : IntegrableOn fn (Ioi 0) :=
        (hint_n.integrable_indicator measurableSet_Ioc).integrableOn
      have hfn_ae := ae_eq_zero_of_setIntegral_Ioc_zero hfn_int fun b hb ↦ by
        have hinter : Ioc 0 b ∩ Ioc 0 (n + 1 : ℝ) = Ioc 0 (min b (n + 1 : ℝ)) := by
          ext s; simp only [mem_inter_iff, mem_Ioc, le_min_iff]; tauto
        rw [setIntegral_indicator measurableSet_Ioc, hinter]
        exact hIoc_zero _ (lt_min hb hn_pos)
      have h1 : ∀ᵐ s ∂volume.restrict (Ioc 0 (n + 1 : ℝ)), fn s = 0 :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hfn_ae
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2
      simpa [fn, indicator_of_mem hs2] using hs1
    have hmeas_zero : MeasurableSet {s : ℝ | ¬((φ : ℝ → ℝ) s - G s = 0)} :=
      (measurableSet_eq_fun ((Lp.stronglyMeasurable φ).measurable.sub hG_cont.measurable)
        measurable_const).compl
    have hae_all : ∀ᵐ s ∂HalfLineMeas, φ s - G s = 0 := by
      rw [ae_iff]
      change (volume.restrict (Ioi (0 : ℝ))) {s : ℝ | ¬((φ : ℝ → ℝ) s - G s = 0)} = 0
      rw [Measure.restrict_apply hmeas_zero]
      have hsub_null : {s : ℝ | ¬(φ s - G s = 0)} ∩ Ioi 0 ⊆
          ⋃ n : ℕ, ({s : ℝ | ¬(φ s - G s = 0)} ∩ Ioc 0 (n + 1 : ℝ)) := by
        intro s ⟨hs1, hs2⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hsplit_union ▸ hs2)
        exact mem_iUnion.mpr ⟨n, hs1, hn⟩
      refine measure_mono_null hsub_null (measure_iUnion_null fun n ↦ ?_)
      have hn := hae_n n
      rw [ae_iff, Measure.restrict_apply hmeas_zero] at hn
      exact hn
    filter_upwards [hae_all, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have heqG : (φ : ℝ → ℝ) s = G s := sub_eq_zero.mp hs
    rw [heqG, hG_eq_Ioc s (mem_Ioi.mp hs0).le]
  · intro hφ
    obtain ⟨ψ, hφψ⟩ := hφ
    exact ⟨-ψ, tendsto_quot_of_isW11ZeroHalfLine hφψ⟩

/-- On $W^{1,1}_0((0, \infty), \mathbb{R})$, the infinitesimal generator of
`rightShiftHalfLineL1Semigroup` acts by `A φ = -ψ` where `φ(a) = ∫₀ᵃ ψ(s) ds`. -/
theorem rightShiftHalfLineL1Semigroup_generator_apply
    {φ ψ : Lp ℝ 1 (volume.restrict (Set.Ioi (0 : ℝ)))}
    (hφ : φ ∈ rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.generator.domain)
    (hφψ : ∀ᵐ a ∂volume.restrict (Set.Ioi (0 : ℝ)), φ a = ∫ s in Set.Ioc 0 a, ψ s) :
    rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.generator ⟨φ, hφ⟩ = -ψ :=
  rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.generator_eq_of_tendsto
    (by simpa [StronglyContinuousSemigroup.generator_domain] using hφ)
    (tendsto_quot_of_isW11ZeroHalfLine hφψ)

/-- Non-vacuity witness: `a ↦ a * Real.exp (-a)` defines a nonzero element of
`w11ZeroHalfLineSubmodule` ($W^{1,1}_0((0, \infty), \mathbb{R})$). -/
theorem exists_mem_w11ZeroHalfLineSubmodule_ne_zero :
    ∃ φ ∈ w11ZeroHalfLineSubmodule, φ ≠ 0 := by
  let f : ℝ → ℝ := fun a ↦ a * Real.exp (-a)
  let g : ℝ → ℝ := fun a ↦ (1 - a) * Real.exp (-a)
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine (Real.GammaIntegral_convergent (s := 2) zero_lt_two).congr_fun ?_ measurableSet_Ioi
    intro a _
    simp only [f]
    norm_num
    ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    have h0 : IntegrableOn (fun a : ℝ ↦ Real.exp (-a)) (Ioi 0) := by
      refine (Real.GammaIntegral_convergent (s := 1) zero_lt_one).congr_fun ?_ measurableSet_Ioi
      intro a _
      simp
    have heq : EqOn (fun a ↦ Real.exp (-a) - f a) g (Ioi 0) := fun a _ ↦ by
      simp [g, f]; ring
    exact (h0.sub hf_int).congr_fun heq measurableSet_Ioi
  let φ : HalfLineL1Space := (memLp_one_iff_integrable.mpr hf_int).toLp f
  let ψ : HalfLineL1Space := (memLp_one_iff_integrable.mpr hg_int).toLp g
  refine ⟨φ, ⟨ψ, ?_⟩, ?_⟩
  · filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf_int),
      ae_restrict_mem measurableSet_Ioi] with a hφa ha
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hae_g : (ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 a)] g :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
        (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg_int))
    rw [hφa, integral_congr_ae hae_g, ← intervalIntegral.integral_of_le ha0.le]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt f (g x) x := by
      intro x _
      have h1 : HasDerivAt (fun z : ℝ ↦ z * Real.exp (-z))
          (1 * Real.exp (-x) + x * (Real.exp (-x) * -1)) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_neg x).exp)
      convert h1 using 1
      simp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mpr
        (hg_int.mono_set Ioc_subset_Ioi_self))]
    simp [f]
  · intro h0
    have hint0 : ∫ a in Ioi (0 : ℝ), f a = 0 := by
      rw [← integral_congr_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf_int))]
      change ∫ a in Ioi (0 : ℝ), (φ : ℝ → ℝ) a = 0
      rw [h0, integral_congr_ae (Lp.coeFn_zero ℝ 1 HalfLineMeas)]
      simp
    have hgamma : ∫ a in Ioi (0 : ℝ), f a = Real.Gamma 2 := by
      rw [Real.Gamma_eq_integral zero_lt_two]
      refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      simp only [f]
      norm_num
      ring
    have hgamma2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hgamma, hgamma2] at hint0
    norm_num at hint0

end MeasureTheory

end
