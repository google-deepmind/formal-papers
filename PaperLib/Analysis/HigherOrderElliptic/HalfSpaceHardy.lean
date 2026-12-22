/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator
public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceSymbol

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Half-Space Hardy–Hilbert Bound and Vanishing-Trace Cutoff

This module develops two analytic ingredients for constant-coefficient higher-order elliptic
boundary value problems on the upper half-space `ℝ^{d+1}_+ = {y | 0 < y_d}`:

1. The `L^p(0, ∞)` boundedness of the Hardy–Hilbert integral operator
   `F ↦ (t ↦ ∫_0^∞ F(s)/(t+s) ds)` for `1 < p < ∞`, proved via the scaling change of variables
   `s = t u` and Minkowski's integral inequality.
2. The higher-order Hardy vanishing-trace cutoff theorem showing that a function
   `u ∈ W^{2m, p}(ℝ^{d+1}_+; ℂ)` with a `C^m` representative whose derivatives of order `< m`
   vanish at the boundary `{y_d = 0}` belongs to
   `dirichletDomainSubmodule volume (halfSpaceOpen d) p m`.

## Main declarations

* `HigherOrderElliptic.halfSpaceOpen`, `HigherOrderElliptic.mem_halfSpaceOpen_iff`,
  `HigherOrderElliptic.appendCoordCLE`, `HigherOrderElliptic.appendCoordMeasurableEquiv`,
  `HigherOrderElliptic.volume_preserving_appendCoordMeasurableEquiv`,
  `HigherOrderElliptic.lintegral_halfSpaceOpen_eq`.
* `HigherOrderElliptic.hardyHilbertConst`, `HigherOrderElliptic.hardyHilbertConst_pos`,
  `HigherOrderElliptic.eLpNorm_hardyHilbert_lintegral_le`,
  `HigherOrderElliptic.eLpNorm_hardyHilbert_le`.
* `HigherOrderElliptic.mem_dirichletDomainSubmodule_halfSpace_of_smooth_vanishing`,
  `HigherOrderElliptic.mem_dirichletDomainSubmodule_halfSpace_of_coordMultiDeriv_vanishing`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### 1. The Upper Half-Space Open Set and Coordinate Splitting -/

section HalfSpaceOpen

/-- The open upper half-space `{y ∈ ℝ^{d+1} | 0 < y_d}`. -/
def halfSpaceOpen (d : ℕ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨{y | 0 < y (Fin.last d)},
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d)).continuous⟩

@[simp, grind =]
theorem mem_halfSpaceOpen_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))} :
    y ∈ halfSpaceOpen d ↔ 0 < y (Fin.last d) := by rfl

theorem halfSpaceOpen_nonempty (d : ℕ) :
    (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty :=
  ⟨EuclideanSpace.single (Fin.last d) 1, by simp [mem_halfSpaceOpen_iff]⟩

/-- Continuous linear equivalence splitting `ℝ^{d+1}` into tangential and normal coordinates. -/
def appendCoordCLE (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ appendCoord p.1 p.2
      invFun := fun y ↦ (WithLp.toLp 2 (fun i : Fin d ↦ y i.castSucc), y (Fin.last d))
      map_add' := fun p q ↦ by
        ext k; refine Fin.lastCases (by simp [appendCoord_last])
          (fun i ↦ by simp [appendCoord_castSucc]) k
      map_smul' := fun r p ↦ by
        ext k; refine Fin.lastCases (by simp [appendCoord_last])
          (fun i ↦ by simp [appendCoord_castSucc]) k
      left_inv := fun p ↦ by ext k <;> simp [appendCoord_castSucc, appendCoord_last]
      right_inv := fun y ↦ by
        ext k; refine Fin.lastCases (by simp [appendCoord_last])
          (fun i ↦ by simp [appendCoord_castSucc]) k }

@[simp]
theorem appendCoordCLE_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    appendCoordCLE d p = appendCoord p.1 p.2 := by rfl

@[simp]
theorem appendCoordCLE_symm_snd {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ((appendCoordCLE d).symm y).2 = y (Fin.last d) := by rfl

/-- Measurable equivalence `(y', t) ↦ appendCoord y' t` between `ℝ^d × ℝ` and `ℝ^{d+1}`. -/
def appendCoordMeasurableEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (appendCoordCLE d).toHomeomorph.toMeasurableEquiv

@[simp]
theorem appendCoordMeasurableEquiv_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    appendCoordMeasurableEquiv d p = appendCoord p.1 p.2 := by rfl

theorem volume_preserving_appendCoordMeasurableEquiv (d : ℕ) :
    MeasurePreserving (appendCoordMeasurableEquiv d)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let e1 : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (Fin d → ℝ) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e2 : ((Fin d → ℝ) × ℝ) ≃ᵐ ℝ × (Fin d → ℝ) := MeasurableEquiv.prodComm
  let e3 : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  let e4 : (Fin (d + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
  have h1 : MeasurePreserving e1 (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
      (MeasurePreserving.id _)
  have h2 : MeasurePreserving e2 (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving e3 (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  have h4 : MeasurePreserving e4 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
  convert h4.comp (h3.comp (h2.comp h1)) using 1
  funext ⟨y', t⟩; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [e1, e2, e3, e4, appendCoord_last]; rfl
  · simp [e1, e2, e3, e4, appendCoord_castSucc]; rfl

theorem lintegral_halfSpaceOpen_eq {d : ℕ} (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞)
    (hg : AEMeasurable g
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ∫⁻ y in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))), g y =
      ∫⁻ y' : EuclideanSpace ℝ (Fin d), ∫⁻ t in Ioi (0 : ℝ), g (appendCoord y' t) := by
  let e := appendCoordMeasurableEquiv d
  have hpre : e ⁻¹' (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      Set.univ ×ˢ Ioi (0 : ℝ) := by
    ext ⟨y', t⟩; simp [e, mem_halfSpaceOpen_iff, appendCoord_last]
  have hrest : MeasurePreserving e
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)).restrict
        (Set.univ ×ˢ Ioi (0 : ℝ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict
        (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    rw [← hpre]
    exact (volume_preserving_appendCoordMeasurableEquiv d).restrict_preimage
      (halfSpaceOpen d).isOpen.measurableSet
  have hprod : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [← hrest.lintegral_comp_emb e.measurableEmbedding, hprod]
  have hgm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g (e p))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← hprod]; exact hg.comp_quasiMeasurePreserving hrest.quasiMeasurePreserving
  simpa [e] using lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g (e p)) hgm

end HalfSpaceOpen

/-! ### 2. The Hardy–Hilbert Integral Operator on `L^p(0, ∞)` -/

section HardyHilbert

/-- The Hardy–Hilbert constant `C_H(p) = ∫_0^∞ u^{-1/p} / (1 + u) du` for `1 < p < ∞`. -/
def hardyHilbertConst (p : ℝ≥0∞) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ (-(1 / p.toReal)) / (1 + u)

theorem hardyHilbertConst_def (p : ℝ≥0∞) :
    hardyHilbertConst p = ∫ u in Ioi (0 : ℝ), u ^ (-(1 / p.toReal)) / (1 + u) := by rfl

theorem integrableOn_hardyHilbert_kernel {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal)) / (1 + u)) (Ioi (0 : ℝ)) volume := by
  have hp_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-(1 / p.toReal)) / (1 + u)) volume :=
    ((measurable_id.pow_const _).div (measurable_const.add measurable_id)).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal)) / (1 + u)) (Ioc (0 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal))) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by have : 1 / p.toReal < 1 := (div_lt_one hp_pos).2 hp_gt; linarith)).1
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal)) / (1 + u)) (Ioi (1 : ℝ)) volume := by
    have hlt2 : -(1 / p.toReal) - 1 < -1 := by
      have : 0 < 1 / p.toReal := by positivity
      linarith
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal) - 1)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt hlt2 zero_lt_one
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hu0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (by positivity) hu0 (by linarith)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

theorem hardyHilbertConst_pos {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    0 < hardyHilbertConst p := by
  rw [hardyHilbertConst_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_hardyHilbert_kernel hp1 hp_top)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : 0 < u := hu; positivity
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ ↦ u ^ (-(1 / p.toReal)) / (1 + u)) ∩
        Ioi (0 : ℝ) := fun u hu ↦ ⟨ne_of_gt (by have : 0 < u := hu; positivity), hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma lintegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), g (c * u) = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioi (0 : ℝ), g s := by
  have h := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hc measurableSet_Ioi
    (S := Ioi (0 : ℝ)) (fun s ↦ by simp [mul_pos_iff_of_pos_left hc]) (fun _ hs ↦ hs.le) 0
  simpa [Real.rpow_zero, Real.rpow_neg_one] using h

private lemma aemeasurable_comp_mul_Ioi {G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Ioi (0 : ℝ)))) :
    AEMeasurable (fun q : ℝ × ℝ ↦ G (q.1 * q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hG.ae_eq_mk)
  refine ⟨fun q ↦ hG.mk G (q.1 * q.2), hG.measurable_mk.comp measurable_mul, ?_⟩
  have hpre_meas : MeasurableSet ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' N) :=
    hN_meas.preimage measurable_mul
  have hpre_zero : (ν.prod ν) ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply hpre_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre_meas)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.zero_apply]
    have hsec : Prod.mk t ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' N) = (fun u ↦ t * u) ⁻¹' N := rfl
    rw [hsec, ← lintegral_indicator_one (hN_meas.preimage (measurable_const_mul t))]
    have hind : ((fun u : ℝ ↦ t * u) ⁻¹' N).indicator (1 : ℝ → ℝ≥0∞) =
        fun u ↦ N.indicator (1 : ℝ → ℝ≥0∞) (t * u) := by
      funext u; by_cases h : t * u ∈ N <;> simp [h]
    rw [hind, lintegral_Ioi_comp_mul_left ht, lintegral_indicator_one hN_meas, hN_zero, mul_zero]
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun q hq ↦ hN_sub hq) hpre_zero

/-- `L^p(0, ∞)` Hardy–Hilbert inequality in `lintegral` form for `1 < p < ∞`. -/
theorem eLpNorm_hardyHilbert_lintegral_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {G : ℝ → ℝ≥0∞} (hG : AEMeasurable G (volume.restrict (Ioi (0 : ℝ)))) :
    (∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ s in Ioi (0 : ℝ), G s / ENNReal.ofReal (t + s)) ^ p.toReal) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (hardyHilbertConst p) *
        (∫⁻ s in Ioi (0 : ℝ), G s ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hchange : ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioi (0 : ℝ), G s / ENNReal.ofReal (t + s) =
        ∫⁻ u in Ioi (0 : ℝ), G (t * u) / ENNReal.ofReal (1 + u) := fun t ht ↦ by
    have hmul := lintegral_Ioi_comp_mul_left ht (fun s ↦ G s / ENNReal.ofReal (t + s))
    have hmul' : ∫⁻ s in Ioi (0 : ℝ), G s / ENNReal.ofReal (t + s) =
        ENNReal.ofReal t * ∫⁻ u in Ioi (0 : ℝ), G (t * u) / ENNReal.ofReal (t + t * u) := by
      rw [hmul, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
        ENNReal.ofReal_one, one_mul]
    rw [hmul', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show t + t * u = t * (1 + u) by ring, ENNReal.ofReal_mul ht.le, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 ht).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_left_comm (ENNReal.ofReal t), ← mul_assoc (ENNReal.ofReal t),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
      one_mul, ← div_eq_mul_inv]
  have hstep1 :
      (∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ s in Ioi (0 : ℝ), G s / ENNReal.ofReal (t + s)) ^ p.toReal) ^ (1 / p.toReal) =
        (∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ u in Ioi (0 : ℝ), G (t * u) / ENNReal.ofReal (1 + u)) ^ p.toReal) ^
            (1 / p.toReal) := by
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hchange t ht]
  rw [hstep1]
  let f : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ G (t * u) / ENNReal.ofReal (1 + u)
  have hf_meas : AEMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (aemeasurable_comp_mul_Ioi hG).div
      ((ENNReal.measurable_ofReal.comp (measurable_const.add measurable_snd)).aemeasurable)
  refine (TauCeti.lintegral_Lp_lintegral_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ))) hf_meas hp_gt.le).trans ?_
  have hinner : ∀ u : ℝ, 0 < u →
      (∫⁻ t in Ioi (0 : ℝ), f t u ^ p.toReal) ^ (1 / p.toReal) =
        ENNReal.ofReal (u ^ (-(1 / p.toReal)) / (1 + u)) *
          (∫⁻ s in Ioi (0 : ℝ), G s ^ p.toReal) ^ (1 / p.toReal) := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith
    have heq_t : ∫⁻ t in Ioi (0 : ℝ), f t u ^ p.toReal =
        (ENNReal.ofReal (1 + u) ^ p.toReal)⁻¹ *
          (ENNReal.ofReal u⁻¹ * ∫⁻ s in Ioi (0 : ℝ), G s ^ p.toReal) := by
      have hcomm : (fun t : ℝ ↦ f t u ^ p.toReal) =
          fun t ↦ (ENNReal.ofReal (1 + u) ^ p.toReal)⁻¹ * G (u * t) ^ p.toReal := by
        funext t; dsimp only [f]
        rw [mul_comm t u, ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, div_eq_mul_inv, mul_comm]
      rw [hcomm, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 h1u) ENNReal.ofReal_ne_top).ne'),
        lintegral_Ioi_comp_mul_left hu (fun s ↦ G s ^ p.toReal)]
    rw [heq_t, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p.toReal * (-1 * (1 / p.toReal)) = -1 by field_simp,
      ENNReal.rpow_neg_one, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hu),
      Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← mul_assoc,
      mul_comm (ENNReal.ofReal (1 + u))⁻¹, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos h1u]
  have hker_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(1 / p.toReal)) / (1 + u))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).div (measurable_const.add measurable_id))
  rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hinner u hu,
    lintegral_mul_const _ hker_meas,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_hardyHilbert_kernel hp1 hp_top)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have : 0 < u :=
        hu; positivity),
    ← hardyHilbertConst_def]

/-- `L^p(0, ∞)` boundedness of the Hardy–Hilbert integral operator for `1 < p < ∞`. -/
theorem eLpNorm_hardyHilbert_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {F : ℝ → ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ)))) :
    eLpNorm (fun t ↦ ∫ s in Ioi (0 : ℝ), F s / (t + s)) p (volume.restrict (Ioi (0 : ℝ))) ≤
      ENNReal.ofReal (hardyHilbertConst p) * eLpNorm F p (volume.restrict (Ioi (0 : ℝ))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hT_meas : AEStronglyMeasurable (fun t ↦ ∫ s in Ioi (0 : ℝ), F s / (t + s))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hprod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F q.2 / (q.1 + q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (hF.comp_snd.mul (measurable_fst.add measurable_snd).inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    exact hprod.integral_prod_right'
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hT_meas, eLpNorm_eq_eLpNorm' hp0 hp_top hF,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  refine le_trans ?_ (eLpNorm_hardyHilbert_lintegral_le hp1 hp_top (G := fun s ↦ ‖F s‖ₑ) hF.eNorm)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
  refine ENNReal.rpow_le_rpow ?_ hp_pos.le
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_)
  have hts : 0 < t + s := add_pos ht hs
  rw [eNorm_eq_nnNorm, nnNorm_div, ENNReal.coe_div (nnNorm_ne_zero_iff.2 hts.ne'),
    ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal hts.le]

end HardyHilbert

/-! ### 3. Higher-Order Hardy Vanishing-Trace Cutoff on `halfSpaceOpen d` -/

section HardyCutoff

private lemma norm_iteratedFDeriv_smul_le_of_contDiffOn {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ (Ω : Set _))
    {i : ℕ} (hi : i ≤ m) (ha : ContDiff ℝ i a) (hf : ContDiffOn ℝ m f (Ω : Set _)) :
    ‖iteratedFDeriv ℝ i (fun z ↦ a z • f z) y‖ ≤
      ∑ k ∈ Finset.range (i + 1),
        (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k a y‖ * ‖iteratedFDeriv ℝ (i - k) f y‖ := by
  obtain ⟨ρ, hρ_cd, _, hρ1, _, hρ_tsupp⟩ :=
    (isCompact_singleton (x := y)).exists_contDiff_cutoff Ω.isOpen (singleton_subset_iff.2 hy)
  let f_loc : EuclideanSpace ℝ (Fin N) → ℂ := fun z ↦ ρ z • f z
  have hf_loc : ContDiff ℝ m f_loc :=
    hf.contDiff_smul_of_tsupport_subset Ω.isOpen
      (hρ_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn hρ_tsupp
  have hρ_ev : ρ =ᶠ[𝓝 y] 1 := by
    filter_upwards [isOpen_interior.mem_nhds (hρ1 rfl)] with z hz; exact interior_subset hz
  have hf_ev : f_loc =ᶠ[𝓝 y] f := hρ_ev.mono fun z hz ↦ by simp [f_loc, hz]
  have haf_ev : (fun z ↦ a z • f_loc z) =ᶠ[𝓝 y] fun z ↦ a z • f z :=
    hf_ev.mono fun z hz ↦ by simp [hz]
  rw [← (haf_ev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (norm_iteratedFDeriv_smul_le ha (hf_loc.of_le (by exact_mod_cast hi)) y le_rfl).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hf_ev.iteratedFDeriv ℝ (i - k)).eq_of_nhds]

private lemma enorm_iteratedFDeriv_le_lintegral_succ {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {r : ℕ} (hr : r < m)
    (hvanish : ∀ y' : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ iteratedFDeriv ℝ r f (appendCoord y' t)) (𝓝[>] 0) (𝓝 0))
    (y' : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) t, ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ := by
  let g : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
    fun s ↦ iteratedFDeriv ℝ r f (appendCoord y' s)
  have hcd_r : ContDiffOn ℝ 1 (iteratedFDeriv ℝ r f)
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun x hx ↦ by
    have h1 : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hr
    exact (((hf.of_le h1).contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hx)).iteratedFDeriv_right
      (by norm_cast; omega)).contDiffWithinAt
  have hdiff_s : ∀ s : ℝ, 0 < s →
      HasDerivAt g
        (fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)
          (EuclideanSpace.single (Fin.last d) 1)) s := fun s hs ↦ by
    have hmem : appendCoord y' s ∈ (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      simp [mem_halfSpaceOpen_iff, appendCoord_last, hs]
    have hfd : HasFDerivAt (iteratedFDeriv ℝ r f)
        (fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)) (appendCoord y' s) :=
      ((hcd_r.contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hmem)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ appendCoord y' τ)
        (EuclideanSpace.single (Fin.last d) 1) s := by
      have heq : (fun τ : ℝ ↦ appendCoord y' τ) =
          fun τ ↦ appendCoordCLE d (y', 0) + τ • EuclideanSpace.single (Fin.last d) 1 := by
        funext τ; ext k; refine Fin.lastCases (by simp [appendCoord_last])
          (fun i ↦ by simp [appendCoord_castSucc]) k
      rw [heq]
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ • EuclideanSpace.single (Fin.last d) (1 : ℝ))
          (EuclideanSpace.single (Fin.last d) 1) s := by
        simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (Fin.last d) (1 : ℝ))
      exact h1.const_add (appendCoordCLE d (y', 0))
    exact hfd.comp_hasDerivAt s hline
  have hbound_ε : ∀ ε : ℝ, 0 < ε → ε < t →
      ‖g t - g ε‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) t, ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ := by
    intro ε hε hεt
    have hcont : ContinuousOn (fun s ↦ fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)
        (EuclideanSpace.single (Fin.last d) 1)) (uIcc ε t) := by
      rw [uIcc_of_le hεt.le]
      have hfd_cont : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ r f))
          (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
        hcd_r.continuousOn_fderiv_of_isOpen (halfSpaceOpen d).isOpen le_rfl
      have happ_cont : Continuous (fun s : ℝ ↦ appendCoord y' s) :=
        (appendCoordCLE d).continuous.comp (continuous_const.prodMk continuous_id)
      have hmaps : MapsTo (fun s : ℝ ↦ appendCoord y' s) (Icc ε t)
          (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun s hs ↦ by
        simp [mem_halfSpaceOpen_iff, appendCoord_last]; linarith [hs.1]
      exact (ContinuousLinearMap.apply ℝ _
        (EuclideanSpace.single (Fin.last d) 1)).continuous.comp_continuousOn
        (hfd_cont.comp happ_cont.continuousOn hmaps)
    have hftc : ∫ s in ε..t, fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)
        (EuclideanSpace.single (Fin.last d) 1) = g t - g ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hdiff_s s (by rw [uIcc_of_le hεt.le] at hs; linarith [hs.1]))
        hcont.intervalIntegrable
    rw [← hftc, intervalIntegral.integral_of_le hεt.le]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (lintegral_mono_set (Ioc_subset_Ioc_left hε.le)).trans ?_
    refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun s _ ↦ ?_)
    have hnorm : ‖fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)
        (EuclideanSpace.single (Fin.last d) 1)‖ ≤
        ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ := by
      calc ‖fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)
              (EuclideanSpace.single (Fin.last d) 1)‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ r f) (appendCoord y' s)‖ *
              ‖EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ := by
            rw [PiLp.norm_single, norm_one, mul_one, norm_fderiv_iteratedFDeriv]
    simpa only [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 (show ‖_‖₊ ≤ ‖_‖₊ from hnorm)
  have htend : Tendsto (fun ε ↦ ‖g t - g ε‖ₑ) (𝓝[>] 0) (𝓝 ‖g t‖ₑ) := by
    have h1 : Tendsto (fun ε ↦ g t - g ε) (𝓝[>] 0) (𝓝 (g t - 0)) :=
      tendsto_const_nhds.sub (hvanish y')
    rw [sub_zero] at h1
    exact continuous_eNorm.continuousAt.tendsto.comp h1
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖g t - g ε‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) t, ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with ε hε1 hε2
    exact hbound_ε ε hε1 hε2
  exact le_of_tendsto htend hev

private lemma hardy_weight_memLp_step {d m : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {r j : ℕ} (hr : r < m)
    (hvanish : ∀ y' : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ iteratedFDeriv ℝ r f (appendCoord y' t)) (𝓝[>] 0) (𝓝 0))
    (hnext : MemLp (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖iteratedFDeriv ℝ (r + 1) f y‖ / (y (Fin.last d)) ^ j) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    MemLp (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖iteratedFDeriv ℝ r f y‖ / (y (Fin.last d)) ^ (j + 1)) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let Ω := halfSpaceOpen d
  have hmeas_r : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ‖iteratedFDeriv ℝ r f y‖ / (y (Fin.last d)) ^ (j + 1))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    have hcont_r : ContinuousOn (iteratedFDeriv ℝ r f) (Ω : Set _) :=
      ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen (by exact_mod_cast hr.le)
    exact (hcont_r.norm.div ((EuclideanSpace.proj (Fin.last d)).continuous.continuousOn.pow _)
      (fun y hy ↦ pow_ne_zero _ (mem_halfSpaceOpen_iff.1 hy).ne')).aestronglyMeasurable
      Ω.isOpen.measurableSet
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hmeas_r).2 ?_
  have hpt : ∀ y' : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
      ‖‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ / t ^ (j + 1)‖ₑ ≤
        2 * ∫⁻ s in Ioi (0 : ℝ),
          ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ /
            ENNReal.ofReal (t + s) := fun y' t ht ↦ by
    have h1 := enorm_iteratedFDeriv_le_lintegral_succ hf hr hvanish y' ht
    have hdiv_lhs : ‖‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ / t ^ (j + 1)‖ₑ =
        ‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ₑ / ENNReal.ofReal (t ^ (j + 1)) := by
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_div_of_pos (pow_pos ht _),
        ofReal_norm]
    rw [hdiv_lhs]
    have hmul_inv : ‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ₑ / ENNReal.ofReal (t ^ (j + 1)) ≤
        ∫⁻ s in Ioc (0 : ℝ) t,
          ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ / ENNReal.ofReal (t ^ (j + 1)) := by
      calc ‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ₑ / ENNReal.ofReal (t ^ (j + 1))
          = (ENNReal.ofReal (t ^ (j + 1)))⁻¹ * ‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ₑ := by
              rw [div_eq_mul_inv, mul_comm]
        _ ≤ (ENNReal.ofReal (t ^ (j + 1)))⁻¹ *
              ∫⁻ s in Ioc (0 : ℝ) t, ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ := by
              gcongr
        _ = ∫⁻ s in Ioc (0 : ℝ) t,
              ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ / ENNReal.ofReal (t ^ (j + 1)) := by
              rw [← lintegral_const_mul' _ _
                (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (pow_pos ht _)).ne')]
              exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
                rw [div_eq_mul_inv, mul_comm]
    refine hmul_inv.trans ?_
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine le_trans ?_ (lintegral_mono_set (show Ioc (0 : ℝ) t ⊆ Ioi 0 from Ioc_subset_Ioi_self))
    refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 < s := hs.1
    have hts : 0 < t + s := add_pos ht hs0
    have hden : s ^ j * (t + s) ≤ 2 * t ^ (j + 1) := by
      calc s ^ j * (t + s) ≤ t ^ j * (2 * t) :=
            mul_le_mul (pow_le_pow_left₀ hs0.le hs.2 j) (by linarith [hs.2]) hts.le
              (pow_nonneg ht.le j)
        _ = 2 * t ^ (j + 1) := by rw [pow_succ]; ring
    have hdiv_rhs : ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ /
        ENNReal.ofReal (t + s) =
        ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ₑ /
          ENNReal.ofReal (s ^ j * (t + s)) := by
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_div_of_pos (pow_pos hs0 _),
        ofReal_norm, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hs0 _)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (pow_nonneg hs0.le _), ← div_eq_mul_inv]
    rw [hdiv_rhs, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm (2 : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos ht _),
      ← ENNReal.ofReal_inv_of_pos (mul_pos (pow_pos hs0 _) hts),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_iff_one_le_mul₀' (pow_pos ht _), mul_left_comm, ← div_eq_mul_inv,
      ← mul_div_assoc, one_le_div (mul_pos (pow_pos hs0 _) hts)]
    linarith
  have hcont_next : ContinuousOn (iteratedFDeriv ℝ (r + 1) f) (Ω : Set _) :=
    ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen (by exact_mod_cast hr)
  have hfiber : ∀ y' : EuclideanSpace ℝ (Fin d),
      ∫⁻ t in Ioi (0 : ℝ), ‖‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ / t ^ (j + 1)‖ₑ ^ p.toReal ≤
        (2 * ENNReal.ofReal (hardyHilbertConst p)) ^ p.toReal *
          ∫⁻ s in Ioi (0 : ℝ),
            ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ ^ p.toReal := fun y' ↦ by
    have hG_meas : AEMeasurable
        (fun s : ℝ ↦ ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hcont_s : ContinuousOn (fun s : ℝ ↦
          ‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j) (Ioi (0 : ℝ)) :=
        (hcont_next.norm.comp
          ((appendCoordCLE d).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun s hs ↦ by simpa [Ω, mem_halfSpaceOpen_iff, appendCoord_last] using hs)).div
          (continuousOn_pow j) (fun s hs ↦ pow_ne_zero j (ne_of_gt hs))
      exact (hcont_s.aestronglyMeasurable measurableSet_Ioi).eNorm
    have hle_in : ∫⁻ t in Ioi (0 : ℝ),
          ‖‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ / t ^ (j + 1)‖ₑ ^ p.toReal ≤
        2 ^ p.toReal * ∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ s in Ioi (0 : ℝ),
            ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ /
              ENNReal.ofReal (t + s)) ^ p.toReal := by
      rw [← lintegral_const_mul' (2 ^ p.toReal) _
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      exact ENNReal.rpow_le_rpow (hpt y' t ht) hp_pos.le
    have hstep1 : (∫⁻ t in Ioi (0 : ℝ),
        ‖‖iteratedFDeriv ℝ r f (appendCoord y' t)‖ / t ^ (j + 1)‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
        2 * ENNReal.ofReal (hardyHilbertConst p) *
          (∫⁻ s in Ioi (0 : ℝ),
            ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ ^ p.toReal) ^
            (1 / p.toReal) := by
      calc _ ≤ (2 ^ p.toReal * ∫⁻ t in Ioi (0 : ℝ),
              (∫⁻ s in Ioi (0 : ℝ),
                ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ /
                  ENNReal.ofReal (t + s)) ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow hle_in (by positivity)
        _ = 2 * (∫⁻ t in Ioi (0 : ℝ),
              (∫⁻ s in Ioi (0 : ℝ),
                ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ /
                  ENNReal.ofReal (t + s)) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ 2 * (ENNReal.ofReal (hardyHilbertConst p) *
              (∫⁻ s in Ioi (0 : ℝ),
                ‖‖iteratedFDeriv ℝ (r + 1) f (appendCoord y' s)‖ / s ^ j‖ₑ ^ p.toReal) ^
                (1 / p.toReal)) := by
            gcongr; exact eLpNorm_hardyHilbert_lintegral_le hp1 hp_top hG_meas
        _ = _ := by ring
    have hrpow := ENNReal.rpow_le_rpow hstep1 hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    exact hrpow
  have hfin_next : ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖‖iteratedFDeriv ℝ (r + 1) f y‖ / (y (Fin.last d)) ^ j‖ₑ ^ p.toReal < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hnext.eLpNorm_lt_top
  have htot : ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖‖iteratedFDeriv ℝ r f y‖ / (y (Fin.last d)) ^ (j + 1)‖ₑ ^ p.toReal ≤
      (2 * ENNReal.ofReal (hardyHilbertConst p)) ^ p.toReal *
        ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          ‖‖iteratedFDeriv ℝ (r + 1) f y‖ / (y (Fin.last d)) ^ j‖ₑ ^ p.toReal := by
    rw [lintegral_halfSpaceOpen_eq _ (hmeas_r.eNorm.pow_const p.toReal),
      lintegral_halfSpaceOpen_eq _ (hnext.aestronglyMeasurable.eNorm.pow_const p.toReal),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))]
    exact lintegral_mono fun y' ↦ by simpa only [appendCoord_last] using hfiber y'
  exact htot.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)) hfin_next)

private lemma hardy_weight_memLp {d m : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hmem : ∀ r ≤ m, MemLp (iteratedFDeriv ℝ r f) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hvanish : ∀ r < m, ∀ y' : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ iteratedFDeriv ℝ r f (appendCoord y' t)) (𝓝[>] 0) (𝓝 0)) :
    ∀ j : ℕ, ∀ r : ℕ, r + j ≤ m →
      MemLp (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ‖iteratedFDeriv ℝ r f y‖ / (y (Fin.last d)) ^ j) p
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  intro j; induction j with
  | zero => intro r hr; simpa only [pow_zero, div_one] using (hmem r (by omega)).norm
  | succ j ih =>
    intro r hr
    exact hardy_weight_memLp_step hp1 hp_top hf (by omega) (hvanish r (by omega))
      (ih (r + 1) (by omega))

private lemma exists_bound_iteratedFDeriv_smoothTransition (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, ‖iteratedFDeriv ℝ k (fun x ↦ Real.smoothTransition (x - 1)) t‖ ≤ B := by
  let φ : ℝ → ℝ := fun x ↦ Real.smoothTransition (x - 1)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (hφ_cd.continuous_iteratedFDeriv (by simp)).continuousOn
  refine ⟨max M 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 3
  · exact (hM t ht).trans (le_max_left M 1)
  · cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (Real.smoothTransition.le_one _).trans (le_max_right M 1)
    | succ k =>
      have hloc : iteratedFDeriv ℝ (k + 1) φ t = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht0 | ht3
        · have hev : φ =ᶠ[𝓝 t] 0 := by
            filter_upwards [Iio_mem_nhds ht0] with x hx
            have hx' : x < 0 := mem_Iio.1 hx
            exact Real.smoothTransition.zero_of_nonpos (by linarith)
          simpa using (hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds
        · have hev : φ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds ht3] with x hx
            have hx' : 3 < x := mem_Ioi.1 hx
            exact Real.smoothTransition.one_of_one_le (by linarith)
          rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
          rfl
      rw [hloc, norm_zero]; positivity

private lemma memLp_iteratedFDeriv_smul_scaled_cutoff {N : ℕ} {p : ℝ≥0∞}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} {χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hχ : ContDiff ℝ (∞ : ℕ∞ω) χ) {Bχ : ℕ → ℝ}
    (hBχ : ∀ k x, ‖iteratedFDeriv ℝ k χ x‖ ≤ Bχ k)
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {m : ℕ} (hg : ContDiff ℝ m g)
    (hg_mem : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j g) p ν) (R : ℕ) {i : ℕ} (hi : i ≤ m) :
    MemLp (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y)) p ν := by
  have hχR : ContDiff ℝ (i : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin N) ↦
      χ (((R : ℝ) + 1)⁻¹ • y)) :=
    (hχ.comp (contDiff_const_smul (((R : ℝ) + 1)⁻¹ : ℝ))).of_le (WithTop.coe_le_coe.2 le_top)
  refine TauCeti.memLp_iteratedFDeriv_smul_of_bounded hχR
    (B := fun k ↦ Bχ k * (((R : ℝ) + 1)⁻¹) ^ k) (fun k _ y ↦ ?_)
    (hg.of_le (by exact_mod_cast hi)) (fun j hj ↦ hg_mem j (hj.trans hi))
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (((R : ℝ) + 1)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  have hL : ‖L‖ ≤ ((R : ℝ) + 1)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      simp [L, norm_smul, abs_of_pos (show (0 : ℝ) < (R : ℝ) + 1 by positivity)]
  change ‖iteratedFDeriv ℝ k (χ ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hχ y (WithTop.coe_le_coe.2 le_top)]
  have hprod : ∏ _ : Fin k, ‖L‖ ≤ ∏ _ : Fin k, ((R : ℝ) + 1)⁻¹ := by
    gcongr
  calc ‖(iteratedFDeriv ℝ k χ (L y)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ k χ (L y)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ Bχ k * ∏ _ : Fin k, ((R : ℝ) + 1)⁻¹ :=
        mul_le_mul (hBχ k (L y)) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          ((norm_nonneg _).trans (hBχ k (L y)))
    _ = Bχ k * (((R : ℝ) + 1)⁻¹) ^ k := by simp

private lemma complexWkp_norm_le_sum_eLpNorm_of_contDiffOn {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : ComplexWkp volume Ω p m) {h : EuclideanSpace ℝ (Fin N) → ℂ}
    (hh : ContDiffOn ℝ m h (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hw : (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Ω : Set _)] h)
    (hmem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i h) p (volume.restrict (Ω : Set _))) :
    ‖w‖ ≤ 2 * Real.sqrt 2 *
      ∑ i ∈ Finset.range (m + 1),
        (eLpNorm (iteratedFDeriv ℝ i h) p (volume.restrict (Ω : Set _))).toReal := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u : TauCeti.Wkp volume Ω p m),
      (Wkp.value m u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] (fun y ↦ L (h y)) →
      ‖u‖ ≤ ∑ i ∈ Finset.range (m + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal := by
    intro L hL u hu
    refine (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m u
      (L.contDiff.comp_contDiffOn hh) hu).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    change (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ L (h y))) p ν).toReal ≤ _
    have hmeas_Lh : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun y ↦ L (h y))) ν :=
      (ContinuousOn.continuousOn_iteratedFDeriv (L.contDiff.comp_contDiffOn hh) Ω.isOpen
        (by exact_mod_cast hi_le)).aestronglyMeasurable Ω.isOpen.measurableSet
    refine ENNReal.toReal_mono (hmem i hi_le).eLpNorm_lt_top.ne (eLpNorm_mono_ae hmeas_Lh ?_)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hcd : ContDiffAt ℝ i h y :=
      (hh.of_le (by exact_mod_cast hi_le)).contDiffAt (Ω.isOpen.mem_nhds hy)
    change ‖iteratedFDeriv ℝ i (L ∘ h) y‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left L hcd le_rfl]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ i h y)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ i h y‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ i h y‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ i h y‖ := one_mul _
  have hre : ‖w.re‖ ≤ ∑ i ∈ Finset.range (m + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal :=
    hpart Complex.reCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using Complex.abs_re_le_norm z)
      w.re (by
        filter_upwards [ComplexWkp.toLp_ae_eq w, hw] with y h1 h2
        simpa using congrArg Complex.re (h1.symm.trans h2))
  have him : ‖w.im‖ ≤ ∑ i ∈ Finset.range (m + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal :=
    hpart Complex.imCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using Complex.abs_im_le_norm z)
      w.im (by
        filter_upwards [ComplexWkp.toLp_ae_eq w, hw] with y h1 h2
        simpa using congrArg Complex.im (h1.symm.trans h2))
  have hnorm : ‖w‖ ≤ Real.sqrt 2 * (‖w.re‖ + ‖w.im‖) := by
    refine (ComplexWkp.norm_le_sqrt_two_mul_pairNorm w).trans ?_
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg w.re, norm_nonneg w.im]⟩
  calc ‖w‖ ≤ Real.sqrt 2 * (‖w.re‖ + ‖w.im‖) := hnorm
    _ ≤ Real.sqrt 2 * (∑ i ∈ Finset.range (m + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal +
          ∑ i ∈ Finset.range (m + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal) := by gcongr
    _ = 2 * Real.sqrt 2 * ∑ i ∈ Finset.range (m + 1),
          (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal := by ring

private lemma memLp_iteratedFDeriv_of_complexWkp {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u_m : ComplexWkp volume Ω p m) {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (huf : (ComplexWkp.toLp u_m : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    ∀ r ≤ m, MemLp (iteratedFDeriv ℝ r f) p (volume.restrict (Ω : Set _)) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hre_ae : (Wkp.value m u_m.re : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] fun y ↦ (f y).re := by
    filter_upwards [ComplexWkp.toLp_ae_eq u_m, huf] with y hy1 hy2
    simpa using congrArg Complex.re (hy1.symm.trans hy2)
  have him_ae : (Wkp.value m u_m.im : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] fun y ↦ (f y).im := by
    filter_upwards [ComplexWkp.toLp_ae_eq u_m, huf] with y hy1 hy2
    simpa using congrArg Complex.im (hy1.symm.trans hy2)
  intro r hr
  have hre := Wkp.memLp_iteratedFDeriv_of_contDiffOn m u_m.re
    (Complex.reCLM.contDiff.comp_contDiffOn hf) hre_ae r hr
  have him := Wkp.memLp_iteratedFDeriv_of_contDiffOn m u_m.im
    (Complex.imCLM.contDiff.comp_contDiffOn hf) him_ae r hr
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ r f) ν :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen
      (by exact_mod_cast hr)).aestronglyMeasurable Ω.isOpen.measurableSet
  refine (hre.norm.add him.norm).mono' hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  have hcd : ContDiffAt ℝ r f y :=
    (hf.of_le (by exact_mod_cast hr)).contDiffAt (Ω.isOpen.mem_nhds hy)
  have hdecomp : f = (Complex.ofRealCLM ∘ (Complex.reCLM ∘ f)) +
      ((Complex.I • Complex.ofRealCLM) ∘ (Complex.imCLM ∘ f)) := by
    funext z; simp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hre_at : ContDiffAt ℝ r (Complex.ofRealCLM ∘ (Complex.reCLM ∘ f)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (Complex.reCLM.contDiff.contDiffAt.comp y hcd)
  have him_at : ContDiffAt ℝ r ((Complex.I • Complex.ofRealCLM) ∘ (Complex.imCLM ∘ f)) y :=
    (Complex.I • Complex.ofRealCLM).contDiff.contDiffAt.comp y
      (Complex.imCLM.contDiff.contDiffAt.comp y hcd)
  have hsum : iteratedFDeriv ℝ r f y =
      iteratedFDeriv ℝ r (Complex.ofRealCLM ∘ (Complex.reCLM ∘ f)) y +
        iteratedFDeriv ℝ r ((Complex.I • Complex.ofRealCLM) ∘ (Complex.imCLM ∘ f)) y := by
    conv_lhs => rw [hdecomp]
    exact fun_iteratedFDeriv_add_apply hre_at him_at
  rw [hsum]
  have h1 : ‖iteratedFDeriv ℝ r (Complex.ofRealCLM ∘ (Complex.reCLM ∘ f)) y‖ ≤
      ‖iteratedFDeriv ℝ r (Complex.reCLM ∘ f) y‖ := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM
      (Complex.reCLM.contDiff.contDiffAt.comp y hcd) le_rfl]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound Complex.ofRealCLM zero_le_one fun s ↦ by simp)
        (norm_nonneg _)
  have h2 : ‖iteratedFDeriv ℝ r ((Complex.I • Complex.ofRealCLM) ∘ (Complex.imCLM ∘ f)) y‖ ≤
      ‖iteratedFDeriv ℝ r (Complex.imCLM ∘ f) y‖ := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left (Complex.I • Complex.ofRealCLM)
      (Complex.imCLM.contDiff.contDiffAt.comp y hcd) le_rfl]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound (Complex.I • Complex.ofRealCLM) zero_le_one
          fun s ↦ by simp) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private def verticalCutoff (d n : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  Real.smoothTransition (y (Fin.last d) * ((n : ℝ) + 1) - 1)

private lemma contDiff_verticalCutoff (d n : ℕ) :
    ContDiff ℝ (∞ : ℕ∞ω) (verticalCutoff d n) := by
  have hproj : ContDiff ℝ (∞ : ℕ∞ω)
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ y (Fin.last d)) :=
    (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le
      (WithTop.coe_le_coe.2 le_top)
  exact (Real.smoothTransition.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp
    ((hproj.mul (contDiff_const (c := (n : ℝ) + 1))).sub (contDiff_const (c := (1 : ℝ))))

private lemma tsupport_verticalCutoff_subset (d n : ℕ) :
    tsupport (verticalCutoff d n) ⊆
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hsupp : Function.support (verticalCutoff d n) ⊆
      {y | ((n : ℝ) + 1)⁻¹ ≤ y (Fin.last d)} := fun y hy ↦ by
    by_contra hlt; simp only [mem_ofPred_eq, not_le] at hlt
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have h1 : y (Fin.last d) * ((n : ℝ) + 1) < 1 := by
      simpa [inv_mul_cancel₀ hn.ne'] using mul_lt_mul_of_pos_right hlt hn
    exact hy (Real.smoothTransition.zero_of_nonpos (by linarith))
  exact (closure_minimal hsupp (isClosed_le continuous_const
    (EuclideanSpace.proj (Fin.last d)).continuous)).trans fun y hy ↦
    lt_of_lt_of_le (inv_pos.2 (show (0 : ℝ) < (n : ℝ) + 1 by positivity)) hy

private lemma norm_iteratedFDeriv_verticalCutoff_le {d : ℕ} {B : ℕ → ℝ}
    (hB : ∀ k t, ‖iteratedFDeriv ℝ k (fun x ↦ Real.smoothTransition (x - 1)) t‖ ≤ B k)
    (n k : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖iteratedFDeriv ℝ k (verticalCutoff d n) y‖ ≤ B k * ((n : ℝ) + 1) ^ k := by
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
    ((n : ℝ) + 1) • EuclideanSpace.proj (Fin.last d)
  let φ : ℝ → ℝ := fun x ↦ Real.smoothTransition (x - 1)
  have hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ :=
    (Real.smoothTransition.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp
      (contDiff_id.sub contDiff_const)
  have hθ_eq : verticalCutoff d n = φ ∘ L := by
    funext z; simp [verticalCutoff, φ, L, mul_comm]
  rw [hθ_eq, L.iteratedFDeriv_comp_right hφ_cd y (WithTop.coe_le_coe.2 le_top)]
  have hL_norm : ‖L‖ ≤ (n : ℝ) + 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
    simp only [L, smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (Fin.last d)) (by positivity)
  have hprod : ∏ _ : Fin k, ‖L‖ ≤ ∏ _ : Fin k, ((n : ℝ) + 1) := by
    gcongr
  calc ‖(iteratedFDeriv ℝ k φ (L y)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ k φ (L y)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ B k * ∏ _ : Fin k, ((n : ℝ) + 1) :=
        mul_le_mul (hB k (L y)) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          ((norm_nonneg _).trans (hB k (L y)))
    _ = B k * ((n : ℝ) + 1) ^ k := by simp

private lemma norm_iteratedFDeriv_verticalCutoff_sub_one_le {d : ℕ} {B : ℕ → ℝ}
    (hB_nn : ∀ k, 0 ≤ B k)
    (hB : ∀ k t, ‖iteratedFDeriv ℝ k (fun x ↦ Real.smoothTransition (x - 1)) t‖ ≤ B k)
    (n k : ℕ) {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : 0 < y (Fin.last d)) :
    ‖iteratedFDeriv ℝ k (fun z ↦ verticalCutoff d n z - 1) y‖ ≤
      (B k + 1) * (2 : ℝ) ^ k / (y (Fin.last d)) ^ k := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, pow_zero, mul_one, div_one, Real.norm_eq_abs, abs_le]
    dsimp only [verticalCutoff]
    exact ⟨by linarith [Real.smoothTransition.nonneg (y (Fin.last d) * ((n : ℝ) + 1) - 1), hB_nn 0],
      by linarith [Real.smoothTransition.le_one (y (Fin.last d) * ((n : ℝ) + 1) - 1), hB_nn 0]⟩
  | succ k =>
    have hθ_k : ContDiffAt ℝ (k + 1 : ℕ) (verticalCutoff d n) y :=
      ((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [fun_iteratedFDeriv_sub_apply hθ_k contDiff_const.contDiffAt,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, sub_zero]
    by_cases hstrip : y (Fin.last d) * ((n : ℝ) + 1) ≤ 2
    · have hn_le : (n : ℝ) + 1 ≤ 2 / y (Fin.last d) := (le_div_iff₀ hy).2 (by linarith)
      have hB1 : 0 ≤ B (k + 1) := hB_nn (k + 1)
      calc ‖iteratedFDeriv ℝ (k + 1) (verticalCutoff d n) y‖
          ≤ B (k + 1) * ((n : ℝ) + 1) ^ (k + 1) :=
            norm_iteratedFDeriv_verticalCutoff_le hB n (k + 1) y
        _ ≤ (B (k + 1) + 1) * (2 / y (Fin.last d)) ^ (k + 1) := by gcongr; linarith
        _ = (B (k + 1) + 1) * (2 : ℝ) ^ (k + 1) / (y (Fin.last d)) ^ (k + 1) := by
            rw [div_pow, mul_div_assoc]
    · push Not at hstrip
      have hev : verticalCutoff d n =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 1)) |
            2 < z (Fin.last d) * ((n : ℝ) + 1)} :=
          isOpen_lt continuous_const
            ((EuclideanSpace.proj (Fin.last d)).continuous.mul continuous_const)
        filter_upwards [hopen.mem_nhds hstrip] with z hz
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      have := hB_nn (k + 1); positivity

private lemma tendsto_verticalCutoff_sub_pointwise {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} {i : ℕ}
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : 0 < y (Fin.last d)) :
    Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ i (fun z ↦ (verticalCutoff d n z - 1) • f z) y)
      atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / y (Fin.last d))
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
  have hgt : 2 < y (Fin.last d) * ((n : ℝ) + 1) := by
    have h1 : 2 / y (Fin.last d) < (n : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact ((div_lt_iff₀ hy).1 h1).trans_eq (mul_comm _ _)
  have hev : (fun z ↦ (verticalCutoff d n z - 1) • f z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 1)) |
        2 < z (Fin.last d) * ((n : ℝ) + 1)} :=
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (Fin.last d)).continuous.mul continuous_const)
    filter_upwards [hopen.mem_nhds hgt] with z hz
    have h1 : verticalCutoff d n z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [h1, sub_self, zero_smul]
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  cases i with
  | zero => ext v; simp
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl

private lemma verticalCutoff_sub_dom_ae {d m : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {B : ℕ → ℝ} (hB_nn : ∀ k, 0 ≤ B k)
    (hB : ∀ k t, ‖iteratedFDeriv ℝ k (fun x ↦ Real.smoothTransition (x - 1)) t‖ ≤ B k)
    {i : ℕ} (hi : i ≤ m) (n : ℕ) :
    ∀ᵐ y ∂(volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      ‖iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y) y‖ₑ ≤
        (1 : ℝ≥0) * ‖∑ k ∈ Finset.range (i + 1),
          (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k) *
            (‖iteratedFDeriv ℝ (i - k) f y‖ / (y (Fin.last d)) ^ k)‖ₑ := by
  filter_upwards [ae_restrict_mem (halfSpaceOpen d).isOpen.measurableSet] with y hy
  have hle : ‖iteratedFDeriv ℝ i (fun z ↦ (verticalCutoff d n z - 1) • f z) y‖ ≤
      ∑ k ∈ Finset.range (i + 1),
        (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k) *
          (‖iteratedFDeriv ℝ (i - k) f y‖ / (y (Fin.last d)) ^ k) := by
    refine (norm_iteratedFDeriv_smul_le_of_contDiffOn hy hi
      (((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const)
      hf).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun z ↦ verticalCutoff d n z - 1) y‖ *
          ‖iteratedFDeriv ℝ (i - k) f y‖
        ≤ (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k / (y (Fin.last d)) ^ k) *
          ‖iteratedFDeriv ℝ (i - k) f y‖ := by
          gcongr; exact norm_iteratedFDeriv_verticalCutoff_sub_one_le hB_nn hB n k hy
      _ = (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k) *
          (‖iteratedFDeriv ℝ (i - k) f y‖ / (y (Fin.last d)) ^ k) := by ring
  have hb_nn : 0 ≤ ∑ k ∈ Finset.range (i + 1),
      (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k) *
        (‖iteratedFDeriv ℝ (i - k) f y‖ / (y (Fin.last d)) ^ k) :=
    Finset.sum_nonneg fun k _ ↦ by have : 0 < y (Fin.last d) := hy; have := hB_nn k; positivity
  rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal hb_nn, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle

private lemma tendsto_eLpNorm_verticalCutoff_sub {d m : ℕ} {p : ℝ≥0∞}
    (hp_top : p ≠ ⊤) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hhardy : ∀ j r : ℕ, r + j ≤ m →
      MemLp (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ‖iteratedFDeriv ℝ r f y‖ / (y (Fin.last d)) ^ j) p
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {i : ℕ} (hi : i ≤ m) :
    Tendsto (fun n : ℕ ↦ eLpNorm
      (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) atTop (𝓝 0) := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  choose B hB_nn hB using exists_bound_iteratedFDeriv_smoothTransition
  let bound : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦
    ∑ k ∈ Finset.range (i + 1),
      (i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k) *
        (‖iteratedFDeriv ℝ (i - k) f y‖ / (y (Fin.last d)) ^ k)
  have hbmem : MemLp bound p ν := by
    refine (memLp_finsetSum (Finset.range (i + 1)) fun k hk ↦
      (hhardy k (i - k) (by have := Finset.mem_range.1 hk; omega)).const_smul
        ((i.choose k : ℝ) * ((B k + 1) * (2 : ℝ) ^ k))).ae_eq ?_
    exact Eventually.of_forall fun y ↦ by simp only [bound, Pi.smul_apply, smul_eq_mul]
  have hmeas_n : ∀ n, AEStronglyMeasurable
      (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) ν := fun n ↦
    (ContinuousOn.continuousOn_iteratedFDeriv
      ((((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top)).sub
        contDiff_const).contDiffOn.smul (hf.of_le (by exact_mod_cast hi)))
      Ω.isOpen le_rfl).aestronglyMeasurable Ω.isOpen.measurableSet
  have hdom : ∀ n, ∀ᵐ y ∂ν,
      ‖iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y) y - 0‖ₑ ≤
        (1 : ℝ≥0) * ‖bound y‖ₑ := fun n ↦
    (verticalCutoff_sub_dom_ae hf hB_nn hB hi n).mono fun y hy ↦ by rw [sub_zero]; exact hy
  have hlim : ∀ᵐ y ∂ν,
      Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ i (fun z ↦ (verticalCutoff d n z - 1) • f z) y)
        atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact tendsto_verticalCutoff_sub_pointwise hy
  have ht := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := fun _ ↦ 0) hp_top
    (Eventually.of_forall hmeas_n) hbmem (Eventually.of_forall hdom) hlim
  exact ht.congr fun n ↦ by congr 1; funext y; exact sub_zero _

private lemma eLpNorm_combinedCutoff_le {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hmem_f : ∀ r ≤ m, MemLp (iteratedFDeriv ℝ r f) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {χ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hχ_cd : ContDiff ℝ (∞ : ℕ∞ω) χ)
    {Bχ : ℕ → ℝ} (hBχ : ∀ k x, ‖iteratedFDeriv ℝ k χ x‖ ≤ Bχ k)
    (n R : ℕ) {i : ℕ} (hi : i ≤ m)
    (hg_cd : ContDiff ℝ m (fun y ↦ verticalCutoff d n y • f y))
    (hg_mem : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun y ↦ verticalCutoff d n y • f y)) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    let ν := volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))
    let g := fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ verticalCutoff d n y • f y
    let η := fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      χ (((R : ℝ) + 1)⁻¹ • y) * verticalCutoff d n y
    (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν).toReal ≤
      (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) -
        iteratedFDeriv ℝ i g) p ν).toReal +
      (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν).toReal := by
  intro ν g η
  have hsplit_ae : iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y) =ᵐ[ν]
      (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) - iteratedFDeriv ℝ i g) +
        iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y) := by
    filter_upwards [ae_restrict_mem (halfSpaceOpen d).isOpen.measurableSet] with y hy
    have hcd_g : ContDiffAt ℝ i g y := (hg_cd.of_le (by exact_mod_cast hi)).contDiffAt
    have hcd_χg : ContDiffAt ℝ i (fun z ↦ χ (((R : ℝ) + 1)⁻¹ • z) • g z) y :=
      (((hχ_cd.comp (contDiff_const_smul (((R : ℝ) + 1)⁻¹ : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).smul (hg_cd.of_le (by exact_mod_cast hi))).contDiffAt
    have hcd_θf : ContDiffAt ℝ i (fun z ↦ (verticalCutoff d n z - 1) • f z) y :=
      (((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top) |>.sub
        contDiff_const).contDiffAt).smul
        ((hf.of_le (by exact_mod_cast hi)).contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hy))
    have heq_fn : (fun z ↦ (η z - 1) • f z) =
        fun z ↦ (χ (((R : ℝ) + 1)⁻¹ • z) • g z - g z) + (verticalCutoff d n z - 1) • f z := by
      funext z; simp only [η, g, sub_smul, mul_smul, one_smul]; abel
    rw [heq_fn, fun_iteratedFDeriv_add_apply (hcd_χg.sub hcd_g) hcd_θf,
      fun_iteratedFDeriv_sub_apply hcd_χg hcd_g]; rfl
  have hmem1 := (memLp_iteratedFDeriv_smul_scaled_cutoff hχ_cd hBχ hg_cd hg_mem R hi).sub
    (hg_mem i hi)
  have hmem2 : MemLp (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν := by
    refine (hg_mem i hi |>.sub (hmem_f i hi)).ae_eq ?_
    filter_upwards [ae_restrict_mem (halfSpaceOpen d).isOpen.measurableSet] with y hy
    have heq_fn : (fun z ↦ (verticalCutoff d n z - 1) • f z) = fun z ↦ g z - f z := by
      funext z; simp [g, sub_smul]
    rw [heq_fn, fun_iteratedFDeriv_sub_apply (hg_cd.of_le (by exact_mod_cast hi)).contDiffAt
      ((hf.of_le (by exact_mod_cast hi)).contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hy))]; rfl
  have htri : eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν ≤
      eLpNorm (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) -
        iteratedFDeriv ℝ i g) p ν +
      eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν := by
    rw [eLpNorm_congr_ae hsplit_ae]
    exact eLpNorm_add_le (Fact.out : 1 ≤ p)
  rw [← ENNReal.toReal_add hmem1.eLpNorm_lt_top.ne hmem2.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hmem1.eLpNorm_lt_top.ne, hmem2.eLpNorm_lt_top.ne⟩) htri

/-- Hardy vanishing-trace cutoff theorem: if `u ∈ W^{2m, p}(ℝ^{d+1}_+; ℂ)` (`1 < p < ∞`) has a
`C^m` representative `f` on `halfSpaceOpen d` whose derivatives of order `< m` vanish as `y_d → 0⁺`,
then `u` belongs to `dirichletDomainSubmodule volume (halfSpaceOpen d) p m`. -/
theorem mem_dirichletDomainSubmodule_halfSpace_of_smooth_vanishing {d m : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (u : ComplexWkp volume (halfSpaceOpen d) p (2 * m))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (huf : (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))] f)
    (hvanish : ∀ r < m, ∀ y' : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ iteratedFDeriv ℝ r f (appendCoord y' t)) (𝓝[>] 0) (𝓝 0)) :
    u ∈ dirichletDomainSubmodule volume (halfSpaceOpen d) p m := by
  rw [mem_dirichletDomainSubmodule_iff, hasZeroDirichletTraceM_def]
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let u_m : ComplexWkp volume Ω p m := ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left m two_pos) u
  have huf_m : (ComplexWkp.toLp u_m : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[ν] f := by
    rw [ComplexWkp.toLp_lowerOrderLe]; exact huf
  have hmem_f := memLp_iteratedFDeriv_of_complexWkp u_m hf huf_m
  have hhardy := hardy_weight_memLp hp1 hp_top hf hmem_f hvanish
  choose B hB_nn hB using exists_bound_iteratedFDeriv_smoothTransition
  obtain ⟨χ, hχ_cd, _, hχ1_int, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball one_lt_two)
  have hχ1 : χ =ᶠ[𝓝 0] 1 := by
    filter_upwards [isOpen_interior.mem_nhds (hχ1_int (mem_closedBall_self zero_le_one))] with z hz
    exact interior_subset hz
  choose Bχ hBχ using fun i : ℕ ↦ (hχ_cpt.iteratedFDeriv i).exists_bound_of_continuous
    (hχ_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
  rw [← SetLike.mem_coe, ← (complexWkp0Submodule volume Ω p m).isClosed.closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  have hev_n : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (m + 1),
      (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν).toReal <
        ε / (4 * Real.sqrt 2 * ((m : ℝ) + 1)) := by
    refine (Filter.eventually_all_finset _).2 fun i hi ↦ ?_
    have ht0 : Tendsto (fun n : ℕ ↦
        (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν).toReal)
        atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_verticalCutoff_sub hp_top hf hhardy
          (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))).congr fun _ ↦ rfl
    exact ht0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := hev_n.exists
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun y ↦ verticalCutoff d n y • f y
  have hg_cd : ContDiff ℝ m g :=
    hf.contDiff_smul_of_tsupport_subset Ω.isOpen
      ((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
      (tsupport_verticalCutoff_subset d n)
  have hg_mem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i g) p ν := fun i hi ↦ by
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i g) ν :=
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable
    refine (memLp_finsetSum (Finset.range (i + 1)) fun k _ ↦
      (hmem_f (i - k) (le_trans (Nat.sub_le i k) hi)).norm.const_smul
        ((i.choose k : ℝ) * (B k * ((n : ℝ) + 1) ^ k))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    refine (norm_iteratedFDeriv_smul_le_of_contDiffOn hy hi
      ((contDiff_verticalCutoff d n).of_le (WithTop.coe_le_coe.2 le_top)) hf).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    gcongr; exact norm_iteratedFDeriv_verticalCutoff_le hB n k y
  have hev_R : ∀ᶠ R : ℕ in atTop, ∀ i ∈ Finset.range (m + 1),
      (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) -
        iteratedFDeriv ℝ i g) p ν).toReal <
        ε / (4 * Real.sqrt 2 * ((m : ℝ) + 1)) := by
    refine (Filter.eventually_all_finset _).2 fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have ht := TauCeti.tendsto_eLpNorm_iteratedFDeriv_cutoff_sub (μ := ν) (p := p) hp_top
      (r := fun R : ℕ ↦ (R : ℝ) + 1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      (hχ_cd.of_le (WithTop.coe_le_coe.2 le_top)) hχ1 (fun j _ y ↦ hBχ j y)
      (hg_cd.of_le (by exact_mod_cast hi_le)) (fun j hj ↦ hg_mem j (hj.trans hi_le))
    have ht0 : Tendsto (fun R : ℕ ↦
        (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) -
          iteratedFDeriv ℝ i g) p ν).toReal) atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht).congr fun _ ↦ rfl
    exact ht0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨R, hR⟩ := hev_R.exists
  let η : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) * verticalCutoff d n y
  have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η :=
    (hχ_cd.comp (contDiff_const_smul (((R : ℝ) + 1)⁻¹ : ℝ))).mul (contDiff_verticalCutoff d n)
  have hη_cpt : HasCompactSupport η :=
    (hχ_cpt.comp_homeomorph (Homeomorph.smulOfNeZero (((R : ℝ) + 1)⁻¹)
      (inv_ne_zero (by positivity)))).mul_right
  have hη_tsupp : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    Set.Subset.trans
      (tsupport_mul_subset_right (f := fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y)) (g := verticalCutoff d n))
      (tsupport_verticalCutoff_subset d n)
  obtain ⟨v, hv_mem, hv_ae⟩ :=
    exists_mem_complexWkp0Submodule_toLp_ae_eq_mul (μ := volume) (Ω := Ω) (p := p)
      hp_top hη_cd hη_cpt hη_tsupp m u_m
  refine ⟨v, hv_mem, ?_⟩
  rw [dist_eq_norm, show u_m - v = -(v - u_m) by abel, norm_neg]
  have hdiff_ae : (ComplexWkp.toLp (v - u_m) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[ν]
      fun y ↦ (η y - 1) • f y := by
    filter_upwards [map_sub ComplexWkp.toLp v u_m ▸
      Lp.coeFn_sub (ComplexWkp.toLp v) (ComplexWkp.toLp u_m), hv_ae, huf_m] with y hsub hv1 hu1
    rw [hsub, Pi.sub_apply, hv1, hu1]; simp only [Complex.real_smul]; push_cast; ring
  have hdiff_cd : ContDiffOn ℝ m (fun y ↦ (η y - 1) • f y) (Ω : Set _) :=
    (((hη_cd.of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const).contDiffOn).smul hf
  have hmem_diff : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν :=
    fun i hi ↦ by
    refine ((memLp_iteratedFDeriv_smul_scaled_cutoff hχ_cd hBχ hg_cd hg_mem R hi).sub
      (hmem_f i hi)).ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have h1_cd : ContDiffAt ℝ i (fun z ↦ χ (((R : ℝ) + 1)⁻¹ • z) • g z) y :=
      (((hχ_cd.comp (contDiff_const_smul (((R : ℝ) + 1)⁻¹ : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).smul (hg_cd.of_le (by exact_mod_cast hi))).contDiffAt
    have h2_cd : ContDiffAt ℝ i f y :=
      (hf.of_le (by exact_mod_cast hi)).contDiffAt (Ω.isOpen.mem_nhds hy)
    have heq_fn : (fun z ↦ (η z - 1) • f z) = fun z ↦ χ (((R : ℝ) + 1)⁻¹ • z) • g z - f z := by
      funext z; simp [η, g, sub_smul, mul_smul]
    rw [heq_fn, fun_iteratedFDeriv_sub_apply h1_cd h2_cd]; rfl
  have hterm_lt : ∀ i ∈ Finset.range (m + 1),
      (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν).toReal <
        ε / (2 * Real.sqrt 2 * ((m : ℝ) + 1)) := fun i hi ↦ by
    have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν).toReal
        ≤ (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ χ (((R : ℝ) + 1)⁻¹ • y) • g y) -
            iteratedFDeriv ℝ i g) p ν).toReal +
          (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (verticalCutoff d n y - 1) • f y)) p ν).toReal :=
          eLpNorm_combinedCutoff_le hf hmem_f hχ_cd hBχ n R hi_le hg_cd hg_mem
      _ < ε / (4 * Real.sqrt 2 * ((m : ℝ) + 1)) + ε / (4 * Real.sqrt 2 * ((m : ℝ) + 1)) :=
          add_lt_add (hR i hi) (hn i hi)
      _ = ε / (2 * Real.sqrt 2 * ((m : ℝ) + 1)) := by field_simp; ring
  calc ‖v - u_m‖
      ≤ 2 * Real.sqrt 2 * ∑ i ∈ Finset.range (m + 1),
          (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ (η y - 1) • f y)) p ν).toReal :=
        complexWkp_norm_le_sum_eLpNorm_of_contDiffOn (v - u_m) hdiff_cd hdiff_ae hmem_diff
    _ < 2 * Real.sqrt 2 * ∑ _ ∈ Finset.range (m + 1), ε / (2 * Real.sqrt 2 * ((m : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left
          (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.succ_pos m)⟩ hterm_lt)
          (by positivity)
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private lemma norm_iteratedFDeriv_le_sum_coordMultiDeriv {N r : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ r f x) :
    ‖iteratedFDeriv ℝ r f x‖ ≤
      ∑ σ : Fin r → Fin N,
        ‖coordMultiDeriv (fun j : Fin N ↦ (Finset.univ.filter fun k : Fin r ↦ σ k =
          j).card) f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv_expand : ∀ k : Fin r, v k = ∑ j : Fin N, (v k j) • EuclideanSpace.single j (1 : ℝ) :=
    fun k ↦ by ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hml : iteratedFDeriv ℝ r f x v =
      ∑ σ : Fin r → Fin N,
        (∏ k : Fin r, v k (σ k)) •
          iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) := by
    have h1 : iteratedFDeriv ℝ r f x v =
        iteratedFDeriv ℝ r f x (fun k ↦ ∑ j : Fin N,
          (v k j) • EuclideanSpace.single j (1 : ℝ)) := by
      congr 1; funext k; exact hv_expand k
    rw [h1, ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simpa [Fintype.piFinset_univ] using
      (iteratedFDeriv ℝ r f x).map_smul_univ (fun k ↦ v k (σ k))
        (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ))
  rw [hml]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hprod : ∏ k : Fin r, |v k (σ k)| ≤ ∏ k : Fin r, ‖v k‖ := by
    gcongr with k _
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) (σ k)
  let α : MultiIndex N := fun j : Fin N ↦ (Finset.univ.filter fun k : Fin r ↦ σ k = j).card
  have hperm : (List.ofFn σ).Perm (multiIndexCoordList α) := by
    rw [List.perm_iff_count]; intro j; rw [count_multiIndexCoordList]
    simp only [α, List.count_ofFn, Finset.card_filter]
  have heq_deriv : iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
      coordMultiDeriv α f x := by
    rw [coordMultiDeriv_def]
    have hcd_l : ContDiffAt ℝ (List.ofFn σ).length f x := by simpa [List.length_ofFn] using hf
    rw [← coordinateDeriv_perm_eq hperm hcd_l,
      coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt (List.ofFn σ) hcd_l]
    have hcast : ∀ {n : ℕ} (hn : n = r) (w : Fin n → EuclideanSpace ℝ (Fin N))
        (hw : ∀ i : Fin n, w i = EuclideanSpace.single (σ (i.cast hn)) (1 : ℝ)),
        iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
          iteratedFDeriv ℝ n f x w := by
      rintro _ rfl w hw; congr 1; funext k; exact (hw k).symm
    exact hcast List.length_ofFn _ (fun i ↦ by
      simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl)
  rw [heq_deriv, mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Corollary of `mem_dirichletDomainSubmodule_halfSpace_of_smooth_vanishing` stated directly in
terms of vanishing coordinate multi-derivatives `coordMultiDeriv α f` of order `< m`. -/
theorem mem_dirichletDomainSubmodule_halfSpace_of_coordMultiDeriv_vanishing {d m : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (u : ComplexWkp volume (halfSpaceOpen d) p (2 * m))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ContDiffOn ℝ m f (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (huf : (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))] f)
    (hvanish : ∀ α : MultiIndex (d + 1), MultiIndex.degree α < m →
      ∀ y' : EuclideanSpace ℝ (Fin d),
        Tendsto (fun t ↦ coordMultiDeriv α f (appendCoord y' t)) (𝓝[>] 0) (𝓝 0)) :
    u ∈ dirichletDomainSubmodule volume (halfSpaceOpen d) p m := by
  refine mem_dirichletDomainSubmodule_halfSpace_of_smooth_vanishing hp1 hp_top u hf huf ?_
  intro r hr y'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g_bound : ℝ → ℝ := fun t ↦ ∑ σ : Fin r → Fin (d + 1),
    ‖coordMultiDeriv (fun j : Fin (d + 1) ↦
      (Finset.univ.filter fun k : Fin r ↦ σ k = j).card) f (appendCoord y' t)‖
  refine squeeze_zero' (g := g_bound) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : appendCoord y' t ∈ (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      simp [mem_halfSpaceOpen_iff, appendCoord_last, ht]
    exact norm_iteratedFDeriv_le_sum_coordMultiDeriv
      ((hf.of_le (by exact_mod_cast hr.le)).contDiffAt ((halfSpaceOpen d).isOpen.mem_nhds hmem))
  · have hsum_zero : ∀ s : Finset (Fin r → Fin (d + 1)),
        Tendsto (fun t : ℝ ↦ ∑ σ ∈ s,
          ‖coordMultiDeriv (fun j : Fin (d + 1) ↦
            (Finset.univ.filter fun k : Fin r ↦ σ k = j).card) f (appendCoord y' t)‖)
          (𝓝[>] 0) (𝓝 0) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert σ s hσ ih =>
        let ασ : MultiIndex (d + 1) :=
          fun j : Fin (d + 1) ↦ (Finset.univ.filter fun k : Fin r ↦ σ k = j).card
        have hdeg : MultiIndex.degree ασ = r := by
          rw [MultiIndex.degree_def]
          have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := (Finset.univ : Finset (Fin r)))
            (t := (Finset.univ : Finset (Fin (d + 1)))) (fun _ _ ↦ Finset.mem_univ _)
          simpa [ασ, Finset.card_univ, Fintype.card_fin] using this.symm
        have hσ0 := tendsto_zero_iff_norm_tendsto_zero.1 (hvanish ασ (by omega) y')
        have hadd := hσ0.add ih
        rw [add_zero] at hadd
        simpa [ασ, Finset.sum_insert hσ] using hadd
    exact hsum_zero Finset.univ

end HardyCutoff

end HigherOrderElliptic

end
