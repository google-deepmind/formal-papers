/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.BidiscCarleson

import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Bounded Composition Operators on Bidisc Weighted Bergman Spaces

Defines bounded composition operators
$C_\Phi \colon A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$
between Hilbert weighted Bergman spaces on the open unit bidisc $\mathbb{D}^2$, proves uniqueness
of the realizing continuous complex-linear operator together with its canonical operator
extraction API, and characterizes boundedness for $a, \beta > -1$ and holomorphic self-maps
$\Phi \colon \mathbb{D}^2 \to \mathbb{D}^2$ in terms of the product Carleson box bound
$V_\beta(\Phi^{-1}(S(\zeta, \delta))) \le C V_a(S(\zeta, \delta))$.

## Main declarations

* `Complex.IsBoundedBidiscCompOp`, `Complex.isBoundedBidiscCompOp_def`,
  `Complex.isBoundedBidiscCompOp_iff`:
  predicate asserting that $\Phi$ induces a bounded composition operator
  $A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$.
* `Complex.IsBoundedBidiscCompOp.unique`, `Complex.IsBoundedBidiscCompOp.compOp`,
  `Complex.IsBoundedBidiscCompOp.compOp_apply_of_mem`,
  `Complex.IsBoundedBidiscCompOp.compOp_apply_of_notMem`,
  `Complex.IsBoundedBidiscCompOp.eq_compOp`:
  uniqueness and canonical operator extractor for bounded bidisc composition operators.
* `Complex.bidiscCompOp_bounded_iff_carleson`:
  characterization of bounded composition operators
  $C_\Phi \colon A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ ($a, \beta > -1$) by the
  Carleson box pullback bound
  $V_\beta(\Phi^{-1}(S(\zeta, \delta))) \le C V_a(S(\zeta, \delta))$.

## References

* Athanasios Beslikas, *Composition Operators and Rational Inner Functions II: Boundedness
  between two different Bergman Spaces*, arXiv:2509.04366 (2025) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-- Module-local witness `Fact (1 ≤ (2 : ℝ))` supplying the normed-space structure on
`BidiscWeightedBergmanSpace 2 α` and `DiskWeightedBergmanSpace 2 α`. -/
local instance instFactOneLeTwoRealBidiscComp : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-! ### Bounded Composition Operators and Canonical Operator Extraction -/

section CompositionOperatorAPI

/-- A map `Φ : ℂ × ℂ → ℂ × ℂ` induces a bounded composition operator
$C_\Phi \colon A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ if there exists a continuous
complex-linear operator `T : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β`
such that `T f z = f (Φ z)` for all `f` and all `z ∈ Complex.bidisc`. -/
def IsBoundedBidiscCompOp (a β : ℝ) (Φ : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∃ T : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β,
    ∀ f : BidiscWeightedBergmanSpace 2 a, ∀ z ∈ bidisc, T f z = f (Φ z)

/-- Definitional expansion of `Complex.IsBoundedBidiscCompOp`. -/
theorem isBoundedBidiscCompOp_def (a β : ℝ) (Φ : ℂ × ℂ → ℂ × ℂ) :
    IsBoundedBidiscCompOp a β Φ ↔
      ∃ T : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β,
        ∀ f : BidiscWeightedBergmanSpace 2 a, ∀ z ∈ bidisc, T f z = f (Φ z) := by rfl

/-- Characterization of `Complex.IsBoundedBidiscCompOp`. -/
@[simp]
theorem isBoundedBidiscCompOp_iff (a β : ℝ) (Φ : ℂ × ℂ → ℂ × ℂ) :
    IsBoundedBidiscCompOp a β Φ ↔
      ∃ T : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β,
        ∀ f : BidiscWeightedBergmanSpace 2 a,
          ∀ z : ℂ × ℂ, ‖z.1‖ < 1 → ‖z.2‖ < 1 → T f z = f (Φ z) := by
  simp only [isBoundedBidiscCompOp_def, mem_bidisc_iff, and_imp]

namespace IsBoundedBidiscCompOp

/-- Uniqueness of the bounded composition operator induced by `Φ` on
`BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β`. -/
theorem unique {a β : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ}
    {T₁ T₂ : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β}
    (h₁ : ∀ f : BidiscWeightedBergmanSpace 2 a, ∀ z ∈ bidisc, T₁ f z = f (Φ z))
    (h₂ : ∀ f : BidiscWeightedBergmanSpace 2 a, ∀ z ∈ bidisc, T₂ f z = f (Φ z)) :
    T₁ = T₂ :=
  ContinuousLinearMap.ext fun f ↦
    BidiscWeightedBergmanSpace.ext fun z hz ↦ (h₁ f z hz).trans (h₂ f z hz).symm

/-- The canonical continuous complex-linear composition operator
`C_Φ : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β` associated to a proof
`h : IsBoundedBidiscCompOp a β Φ`. -/
def compOp {a β : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ} (h : IsBoundedBidiscCompOp a β Φ) :
    BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β :=
  Classical.choose h

/-- Evaluation of `IsBoundedBidiscCompOp.compOp` at a point `z ∈ Complex.bidisc`. -/
@[simp, grind =]
theorem compOp_apply_of_mem {a β : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ}
    (h : IsBoundedBidiscCompOp a β Φ) (f : BidiscWeightedBergmanSpace 2 a)
    {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    h.compOp f z = f (Φ z) :=
  Classical.choose_spec h f z hz

/-- Evaluation of `IsBoundedBidiscCompOp.compOp` outside `Complex.bidisc`. -/
theorem compOp_apply_of_notMem {a β : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ}
    (h : IsBoundedBidiscCompOp a β Φ) (f : BidiscWeightedBergmanSpace 2 a)
    {z : ℂ × ℂ} (hz : z ∉ bidisc) :
    h.compOp f z = 0 :=
  (h.compOp f).eq_zero_of_notMem hz

/-- Any continuous linear operator realizing composition with `Φ` on `Complex.bidisc` coincides
with `h.compOp`. -/
theorem eq_compOp {a β : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ} (h : IsBoundedBidiscCompOp a β Φ)
    {T : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β}
    (hT : ∀ f : BidiscWeightedBergmanSpace 2 a, ∀ z ∈ bidisc, T f z = f (Φ z)) :
    T = h.compOp :=
  unique hT fun f _ hz ↦ h.compOp_apply_of_mem f hz

end IsBoundedBidiscCompOp

end CompositionOperatorAPI

/-! ### Carleson Characterization of Bounded Bidisc Composition Operators -/

section CarlesonCharacterization

private lemma measurable_bergman_norm_sq {a : ℝ} (f : BidiscWeightedBergmanSpace 2 a) :
    Measurable (fun w : ℂ × ℂ ↦ ENNReal.ofReal (‖f w‖ ^ 2)) := by
  classical
  have hf_eq : (f : ℂ × ℂ → ℂ) = bidisc.indicator f := by
    funext w
    by_cases hw : w ∈ bidisc
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, f.eq_zero_of_notMem hw]
  have hf_meas : Measurable (f : ℂ × ℂ → ℂ) := by
    rw [hf_eq]
    have hm := f.continuousOn.measurable_piecewise (g := 0) continuousOn_const measurableSet_bidisc
    rwa [piecewise_eq_indicator] at hm
  exact ((hf_meas.norm).pow_const 2).ennreal_ofReal

private lemma one_sub_conj_mul_mem_slitPlane {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) w * z ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖(starRingEnd ℂ) w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hre := Complex.re_le_norm ((starRingEnd ℂ) w * z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_norm_moebius_sq {w z : ℂ} (hden : 1 - (starRingEnd ℂ) w * z ≠ 0) :
    1 - ‖(z - w) / (1 - (starRingEnd ℂ) w * z)‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  ring

private lemma differentiableOn_diskTestKernelFun (a : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ (1 - (starRingEnd ℂ) w * z) ^ ((-(a + 2) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) :=
  fun _ hz ↦
    (((differentiableAt_const 1).sub
      ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
      (one_sub_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp hw) hz)).differentiableWithinAt

private def diskTestKernel (a : ℝ) [Fact (-1 < a)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DiskWeightedBergmanSpace 2 a :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 a
    (fun z ↦ (1 - (starRingEnd ℂ) w * z) ^ ((-(a + 2) : ℝ) : ℂ))
    (differentiableOn_diskTestKernelFun a hw) <| by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have ha2 : 0 < a + 2 := by linarith [(Fact.out : -1 < a)]
    refine MemLp.of_bound
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (differentiableOn_diskTestKernelFun a hw).continuousOn)
      ((1 - ‖w‖) ^ (-(a + 2))) ?_
    filter_upwards [ae_mem_ball_weightedDiskAreaMeasure a] with z hz
    have hden_ne : 1 - (starRingEnd ℂ) w * z ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane hw_lt hz)
    have hden_lo : 1 - ‖w‖ ≤ ‖1 - (starRingEnd ℂ) w * z‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖(starRingEnd ℂ) w * z‖ ≤ ‖1 - (starRingEnd ℂ) w * z‖ :=
        norm_sub_norm_le _ _
      have h2 : ‖(starRingEnd ℂ) w * z‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le
      simp only [norm_one] at h1; linarith
    rw [Complex.norm_cpow_of_ne_zero hden_ne]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos h1w_pos hden_lo (by linarith)

private lemma norm_sq_diskTestKernel (a : ℝ) [Fact (-1 < a)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖diskTestKernel a hw‖ ^ 2 = (a + 1)⁻¹ * (1 - ‖w‖ ^ 2) ^ (-(a + 2)) := by
  have ha1 : 0 < a + 1 := by linarith [(Fact.out : -1 < a)]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpow : ‖diskTestKernel a hw‖ ^ (2 : ℝ) =
      ∫ z, ‖diskTestKernel a hw z‖ ^ (2 : ℝ) ∂weightedDiskAreaMeasure a :=
    (diskTestKernel a hw).norm_rpow_eq_integral
  rw [Real.rpow_two] at hpow
  rw [hpow, integral_weightedDiskAreaMeasure_eq]
  let ψ : ℂ → ℂ := fun z ↦ (z - w) / (1 - (starRingEnd ℂ) w * z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_lt
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-w)) / (1 - (starRingEnd ℂ) (-w) * u),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hw_lt) hu, ?_⟩
    simpa [ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -w) (by simpa using hw_lt) hu
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖z‖ ^ 2) ^ a) • ‖diskTestKernel a hw z‖ ^ (2 : ℝ) =
        (1 - ‖w‖ ^ 2) ^ (-(a + 2)) * ((1 - ‖ψ z‖ ^ 2) ^ a * ‖deriv ψ z‖ ^ 2) := fun z hz ↦ by
    have hden_ne : 1 - (starRingEnd ℂ) w * z ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane hw_lt hz)
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ := norm_pos_iff.mpr hden_ne
    have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := sq_pos_of_pos hden_pos
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have heval : diskTestKernel a hw z =
        (1 - (starRingEnd ℂ) w * z) ^ ((-(a + 2) : ℝ) : ℂ) :=
      DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 a _ _ _ hz
    have hnorm2 : ‖diskTestKernel a hw z‖ ^ (2 : ℝ) =
        ‖1 - (starRingEnd ℂ) w * z‖ ^ (-(2 * (a + 2))) := by
      rw [heval, Complex.norm_cpow_of_ne_zero hden_ne]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      rw [← Real.rpow_mul hden_pos.le]
      congr 1; ring
    have hψ_1sq := one_sub_norm_moebius_sq hden_ne
    have hderiv_ψ : ‖deriv ψ z‖ = (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := by
      rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula w z hden_ne).deriv, norm_div, norm_pow]
      congr 1
      have hww : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
      rw [hww, show (1 : ℂ) - ((‖w‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1w.le]
    rw [smul_eq_mul, hnorm2, hψ_1sq, hderiv_ψ,
      Real.div_rpow (mul_nonneg h1w.le h1z_pos.le) hden_sq_pos.le,
      Real.mul_rpow h1w.le h1z_pos.le, div_pow,
      show (1 - ‖w‖ ^ 2) ^ (-(a + 2)) = ((1 - ‖w‖ ^ 2) ^ a * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ by
        rw [Real.rpow_neg h1w.le, Real.rpow_add h1w, Real.rpow_two],
      show ‖1 - (starRingEnd ℂ) w * z‖ ^ (-(2 * (a + 2))) =
        ((‖1 - (starRingEnd ℂ) w * z‖ ^ 2) ^ a * (‖1 - (starRingEnd ℂ) w * z‖ ^ 2) ^ 2)⁻¹ by
        rw [← Real.rpow_natCast ‖1 - (starRingEnd ℂ) w * z‖ 2, ← Real.rpow_mul hden_pos.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
          ← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]; congr 1; ring]
    have hd1 : (‖1 - (starRingEnd ℂ) w * z‖ ^ 2) ^ a ≠ 0 :=
      (Real.rpow_pos_of_pos hden_sq_pos _).ne'
    have hw1 : (1 - ‖w‖ ^ 2) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1w _).ne'
    field_simp [hd1, hden_sq_pos.ne', hw1, h1w.ne']
  have hcongr : ∫ z, ((1 - ‖z‖ ^ 2) ^ a) • ‖diskTestKernel a hw z‖ ^ (2 : ℝ) ∂diskAreaMeasure =
      (1 - ‖w‖ ^ 2) ^ (-(a + 2)) *
        ∫ z, (1 - ‖ψ z‖ ^ 2) ^ a * ‖deriv ψ z‖ ^ 2 ∂diskAreaMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ hpt z hz)
  rw [hcongr, integral_diskAreaMeasure_eq, smul_eq_mul]
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have himg : ∫ z in ball (0 : ℂ) 1, (1 - ‖ψ z‖ ^ 2) ^ a * ‖deriv ψ z‖ ^ 2 =
      ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ a := by
    conv_rhs => rw [← hψ_bij.image_eq]
    rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at
      isOpen_ball.measurableSet hψ_bij.injOn]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by
      simp [smul_eq_mul, mul_comm]
  rw [himg]
  have hmass : Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ a = (a + 1)⁻¹ := by
    have h1 := DiskWeightedBergmanSpace.norm_monomial_zero_rpow (p := 2) (α := a)
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_setIntegral_ball] at h1
    have h2 : ∫ z in ball (0 : ℂ) 1,
          ‖DiskWeightedBergmanSpace.monomial 2 a 0 z‖ ^ (2 : ℝ) * (1 - ‖z‖ ^ 2) ^ a =
        ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ a :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by simp [hu]
    rw [h2, one_div] at h1
    exact h1
  rw [hmass, mul_comm]

private lemma weightedBidiscMeasure_inter_bidisc (β : ℝ) (A : Set (ℂ × ℂ)) :
    weightedBidiscMeasure β A = weightedBidiscMeasure β (A ∩ bidisc) := by
  have hzero : weightedBidiscMeasure β bidiscᶜ = 0 :=
    ae_iff.mp (ae_mem_bidisc_weightedBidiscMeasure β)
  apply le_antisymm
  · calc weightedBidiscMeasure β A
        ≤ weightedBidiscMeasure β ((A ∩ bidisc) ∪ bidiscᶜ) :=
          measure_mono fun x hx ↦ by
            by_cases hB : x ∈ bidisc
            · exact Or.inl ⟨hx, hB⟩
            · exact Or.inr hB
      _ ≤ weightedBidiscMeasure β (A ∩ bidisc) + weightedBidiscMeasure β bidiscᶜ :=
          measure_union_le _ _
      _ = weightedBidiscMeasure β (A ∩ bidisc) := by rw [hzero, add_zero]
  · exact measure_mono inter_subset_left

/-- **Carleson measure characterization of bounded composition operators on
$A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$**: for $a > -1$, $\beta \in \mathbb{R}$, and a
holomorphic self-map `Φ` of `Complex.bidisc`, `Φ` induces a bounded composition operator
`C_Φ : BidiscWeightedBergmanSpace 2 a →L[ℂ] BidiscWeightedBergmanSpace 2 β` if and only if the
pullback of `Complex.weightedBidiscMeasure β` along `Φ` satisfies the Carleson box bound against
`Complex.weightedBidiscMeasure a`. -/
theorem bidiscCompOp_bounded_iff_carleson (a β : ℝ) [Fact (-1 < a)]
    {Φ : ℂ × ℂ → ℂ × ℂ} (hΦ_diff : DifferentiableOn ℂ Φ bidisc)
    (hΦ_maps : MapsTo Φ bidisc bidisc) :
    IsBoundedBidiscCompOp a β Φ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ distinguishedBoundary, ∀ δ : ℝ × ℝ,
        δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
          weightedBidiscMeasure β (Φ ⁻¹' bidiscCarlesonBox ζ δ) ≤
            ENNReal.ofReal C * weightedBidiscMeasure a (bidiscCarlesonBox ζ δ) := by
  have ha1 : 0 < a + 1 := by linarith [(Fact.out : -1 < a)]
  have ha2 : 0 < a + 2 := by linarith [(Fact.out : -1 < a)]
  constructor
  · intro ⟨T, hT⟩
    obtain ⟨c₁, _, hc₁, _, hbox_bounds⟩ := weightedBidiscMeasure_bidiscCarlesonBox_bounds a
    let C : ℝ :=
      ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2 * (25 / 4 : ℝ) ^ (2 * (a + 2))) / c₁
    refine ⟨C, by positivity, fun ζ hζ δ hδ1 hδ2 ↦ ?_⟩
    have hδ1_pos : 0 < δ.1 := hδ1.1
    have hδ2_pos : 0 < δ.2 := hδ2.1
    rw [mem_distinguishedBoundary_iff] at hζ
    let w₁ : ℂ := ((1 - δ.1 / 4 : ℝ) : ℂ) * ζ.1
    let w₂ : ℂ := ((1 - δ.2 / 4 : ℝ) : ℂ) * ζ.2
    have hw1_pos : 0 < 1 - δ.1 / 4 := by linarith [hδ1.2]
    have hw2_pos : 0 < 1 - δ.2 / 4 := by linarith [hδ2.2]
    have hw1_norm : ‖w₁‖ = 1 - δ.1 / 4 := by
      rw [norm_mul, Complex.norm_of_nonneg hw1_pos.le, hζ.1, mul_one]
    have hw2_norm : ‖w₂‖ = 1 - δ.2 / 4 := by
      rw [norm_mul, Complex.norm_of_nonneg hw2_pos.le, hζ.2, mul_one]
    have hw1_mem : w₁ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hw1_norm]; linarith [hδ1.1]
    have hw2_mem : w₂ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hw2_norm]; linarith [hδ2.1]
    let g₁ : DiskWeightedBergmanSpace 2 a := diskTestKernel a hw1_mem
    let g₂ : DiskWeightedBergmanSpace 2 a := diskTestKernel a hw2_mem
    let F : BidiscWeightedBergmanSpace 2 a := BidiscWeightedBergmanSpace.prodFun g₁ g₂
    have hF_norm_sq : ‖F‖ ^ 2 ≤
        (a + 1)⁻¹ ^ 2 * ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))) := by
      rw [BidiscWeightedBergmanSpace.norm_prodFun, mul_pow,
        norm_sq_diskTestKernel a hw1_mem, norm_sq_diskTestKernel a hw2_mem]
      have h1w1 : δ.1 / 4 ≤ 1 - ‖w₁‖ ^ 2 := by rw [hw1_norm]; nlinarith [hδ1.1, hδ1.2]
      have h1w2 : δ.2 / 4 ≤ 1 - ‖w₂‖ ^ 2 := by rw [hw2_norm]; nlinarith [hδ2.1, hδ2.2]
      have hle1 : (1 - ‖w₁‖ ^ 2) ^ (-(a + 2)) ≤ (δ.1 / 4) ^ (-(a + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hδ1.1]) h1w1 (by linarith)
      have hle2 : (1 - ‖w₂‖ ^ 2) ^ (-(a + 2)) ≤ (δ.2 / 4) ^ (-(a + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hδ2.1]) h1w2 (by linarith)
      have hprod : (1 - ‖w₁‖ ^ 2) ^ (-(a + 2)) * (1 - ‖w₂‖ ^ 2) ^ (-(a + 2)) ≤
          (δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2)) :=
        mul_le_mul hle1 hle2 (Real.rpow_nonneg (by linarith [hδ2.1, h1w2]) _)
          (Real.rpow_nonneg (by linarith [hδ1.1]) _)
      calc (a + 1)⁻¹ * (1 - ‖w₁‖ ^ 2) ^ (-(a + 2)) *
              ((a + 1)⁻¹ * (1 - ‖w₂‖ ^ 2) ^ (-(a + 2)))
          = (a + 1)⁻¹ ^ 2 *
              ((1 - ‖w₁‖ ^ 2) ^ (-(a + 2)) * (1 - ‖w₂‖ ^ 2) ^ (-(a + 2))) := by ring
        _ ≤ (a + 1)⁻¹ ^ 2 * ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    have hden_bound : ∀ (ζ₀ w₀ z₀ : ℂ) (δ₀ : ℝ),
        ‖ζ₀‖ = 1 → 0 < δ₀ → δ₀ < 2 → w₀ = ((1 - δ₀ / 4 : ℝ) : ℂ) * ζ₀ →
        z₀ ∈ diskCarlesonBall ζ₀ δ₀ →
        ‖1 - (starRingEnd ℂ) w₀ * z₀‖ ≤ (5 / 4) * δ₀ := by
      intro ζ₀ w₀ z₀ δ₀ hζ₀ hδ₀ _ hw₀ hz₀
      rw [mem_diskCarlesonBall_iff] at hz₀
      have hstar : (starRingEnd ℂ) ζ₀ * ζ₀ = 1 := by
        rw [mul_comm, Complex.mul_conj', hζ₀]; norm_num
      have hsplit : 1 - (starRingEnd ℂ) w₀ * z₀ =
          (starRingEnd ℂ) ζ₀ * (ζ₀ - z₀) +
            ((δ₀ / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) ζ₀ * z₀) := by
        rw [hw₀, map_mul, Complex.conj_ofReal]
        calc (1 : ℂ) - ((1 - δ₀ / 4 : ℝ) : ℂ) * (starRingEnd ℂ) ζ₀ * z₀
            = (starRingEnd ℂ) ζ₀ * ζ₀ - ((1 - δ₀ / 4 : ℝ) : ℂ) * (starRingEnd ℂ) ζ₀ * z₀ := by
              rw [hstar]
          _ = (starRingEnd ℂ) ζ₀ * (ζ₀ - z₀) +
                ((δ₀ / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) ζ₀ * z₀) := by
              push_cast; ring
      have htri : ‖1 - (starRingEnd ℂ) w₀ * z₀‖ ≤
          ‖(starRingEnd ℂ) ζ₀ * (ζ₀ - z₀)‖ +
            ‖((δ₀ / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) ζ₀ * z₀)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have h1 : ‖(starRingEnd ℂ) ζ₀ * (ζ₀ - z₀)‖ = ‖z₀ - ζ₀‖ := by
        rw [norm_mul, Complex.norm_conj, hζ₀, one_mul, norm_sub_rev]
      have h2 : ‖((δ₀ / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) ζ₀ * z₀)‖ ≤ δ₀ / 4 := by
        rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_mul, Complex.norm_conj, hζ₀,
          one_mul]
        exact mul_le_of_le_one_right (by linarith) hz₀.1.le
      linarith [hz₀.2]
    let S₀ : Set (ℂ × ℂ) := (Φ ⁻¹' bidiscCarlesonBox ζ δ) ∩ bidisc
    have hS₀_meas : MeasurableSet S₀ := by
      have hopen : IsOpen (bidisc ∩ Φ ⁻¹' bidiscCarlesonBox ζ δ) :=
        hΦ_diff.continuousOn.isOpen_inter_preimage isOpen_bidisc (isOpen_bidiscCarlesonBox ζ δ)
      simpa [S₀, inter_comm] using hopen.measurableSet
    have hpt_lo : ∀ z ∈ S₀,
        ((5 / 4 : ℝ) * δ.1) ^ (-(2 * (a + 2))) * ((5 / 4 : ℝ) * δ.2) ^ (-(2 * (a + 2))) ≤
          ‖T F z‖ ^ 2 := fun z ⟨hzS, hzB⟩ ↦ by
      rw [hT F z hzB, BidiscWeightedBergmanSpace.prodFun_apply_of_mem g₁ g₂ (hΦ_maps hzB),
        norm_mul, mul_pow]
      have hΦ1 : (Φ z).1 ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (mem_bidisc_iff.mp (hΦ_maps hzB)).1
      have hΦ2 : (Φ z).2 ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (mem_bidisc_iff.mp (hΦ_maps hzB)).2
      have hΦS := mem_bidiscCarlesonBox_iff.mp hzS
      have hg1 : ‖g₁ (Φ z).1‖ ^ 2 ≥ ((5 / 4 : ℝ) * δ.1) ^ (-(2 * (a + 2))) := by
        have hden_ne : 1 - (starRingEnd ℂ) w₁ * (Φ z).1 ≠ 0 :=
          slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp hw1_mem) hΦ1)
        have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w₁ * (Φ z).1‖ := norm_pos_iff.mpr hden_ne
        have heval : g₁ (Φ z).1 = (1 - (starRingEnd ℂ) w₁ * (Φ z).1) ^ ((-(a + 2) : ℝ) : ℂ) :=
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 a _ _ _ hΦ1
        rw [heval, Complex.norm_cpow_of_ne_zero hden_ne]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
        rw [← Real.rpow_two, ← Real.rpow_mul hden_pos.le,
          show -(a + 2) * 2 = -(2 * (a + 2)) by ring]
        exact Real.rpow_le_rpow_of_nonpos hden_pos
          (hden_bound ζ.1 w₁ (Φ z).1 δ.1 hζ.1 hδ1.1 hδ1.2 rfl
            (mem_diskCarlesonBall_iff.mpr hΦS.1)) (by linarith)
      have hg2 : ‖g₂ (Φ z).2‖ ^ 2 ≥ ((5 / 4 : ℝ) * δ.2) ^ (-(2 * (a + 2))) := by
        have hden_ne : 1 - (starRingEnd ℂ) w₂ * (Φ z).2 ≠ 0 :=
          slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp hw2_mem) hΦ2)
        have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w₂ * (Φ z).2‖ := norm_pos_iff.mpr hden_ne
        have heval : g₂ (Φ z).2 = (1 - (starRingEnd ℂ) w₂ * (Φ z).2) ^ ((-(a + 2) : ℝ) : ℂ) :=
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 a _ _ _ hΦ2
        rw [heval, Complex.norm_cpow_of_ne_zero hden_ne]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
        rw [← Real.rpow_two, ← Real.rpow_mul hden_pos.le,
          show -(a + 2) * 2 = -(2 * (a + 2)) by ring]
        exact Real.rpow_le_rpow_of_nonpos hden_pos
          (hden_bound ζ.2 w₂ (Φ z).2 δ.2 hζ.2 hδ2.1 hδ2.2 rfl
            (mem_diskCarlesonBall_iff.mpr hΦS.2)) (by linarith)
      exact mul_le_mul hg1 hg2 (by positivity) (sq_nonneg _)
    let L : ℝ := ((5 / 4 : ℝ) * δ.1) ^ (-(2 * (a + 2))) * ((5 / 4 : ℝ) * δ.2) ^ (-(2 * (a + 2)))
    have hL_pos : 0 < L := by positivity
    have hTF_le : ENNReal.ofReal L * weightedBidiscMeasure β S₀ ≤
        ENNReal.ofReal ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2 *
          ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2)))) := by
      have hnorm_le : ‖T F‖ ^ 2 ≤
          (‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2 *
            ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))) := by
        have h1 : ‖T F‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖F‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm F) 2
        have h2 : ‖T‖ ^ 2 * ‖F‖ ^ 2 ≤ (‖T‖ ^ 2 + 1) * ‖F‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact (h1.trans h2).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hF_norm_sq (by positivity))
      calc ENNReal.ofReal L * weightedBidiscMeasure β S₀
          = ∫⁻ _ in S₀, ENNReal.ofReal L ∂weightedBidiscMeasure β :=
            (setLIntegral_const S₀ _).symm
        _ ≤ ∫⁻ z in S₀, ENNReal.ofReal (‖T F z‖ ^ 2) ∂weightedBidiscMeasure β :=
            setLIntegral_mono' hS₀_meas fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt_lo z hz)
        _ ≤ ∫⁻ z, ENNReal.ofReal (‖T F z‖ ^ 2) ∂weightedBidiscMeasure β :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (‖T F‖ ^ 2) := lintegral_weightedBidiscMeasure_norm_sq β (T F)
        _ ≤ ENNReal.ofReal ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2 *
              ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2)))) :=
            ENNReal.ofReal_le_ofReal hnorm_le
    have hLinv_mul : L⁻¹ * ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))) =
        (25 / 4 : ℝ) ^ (2 * (a + 2)) * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2)) := by
      have hfactor : ∀ d : ℝ, 0 < d →
          (((5 / 4 : ℝ) * d) ^ (-(2 * (a + 2))))⁻¹ * (d / 4) ^ (-(a + 2)) =
            (25 / 4 : ℝ) ^ (a + 2) * d ^ (a + 2) := fun d hd ↦ by
        have hd_pow1 : ((5 / 4 : ℝ) * d) ^ (2 * (a + 2)) =
            (25 / 16 : ℝ) ^ (a + 2) * d ^ (2 * (a + 2)) := by
          rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_mul (by norm_num), Real.rpow_two]
          norm_num
        have hd_pow2 : (d / 4) ^ (-(a + 2)) = (4 : ℝ) ^ (a + 2) * d ^ (-(a + 2)) := by
          rw [show d / 4 = (1 / 4 : ℝ) * d by ring, Real.mul_rpow (by norm_num) hd.le,
            one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        have hd_comb : d ^ (2 * (a + 2)) * d ^ (-(a + 2)) = d ^ (a + 2) := by
          rw [← Real.rpow_add hd]; congr 1; ring
        have hconst : (25 / 16 : ℝ) ^ (a + 2) * (4 : ℝ) ^ (a + 2) = (25 / 4 : ℝ) ^ (a + 2) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        rw [← Real.rpow_neg (by positivity), neg_neg, hd_pow1, hd_pow2]
        calc (25 / 16 : ℝ) ^ (a + 2) * d ^ (2 * (a + 2)) *
              ((4 : ℝ) ^ (a + 2) * d ^ (-(a + 2)))
            = ((25 / 16 : ℝ) ^ (a + 2) * (4 : ℝ) ^ (a + 2)) *
                (d ^ (2 * (a + 2)) * d ^ (-(a + 2))) := by ring
          _ = (25 / 4 : ℝ) ^ (a + 2) * d ^ (a + 2) := by rw [hconst, hd_comb]
      dsimp only [L]
      rw [mul_inv, show (((5 / 4 : ℝ) * δ.1) ^ (-(2 * (a + 2))))⁻¹ *
            (((5 / 4 : ℝ) * δ.2) ^ (-(2 * (a + 2))))⁻¹ *
            ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))) =
          ((((5 / 4 : ℝ) * δ.1) ^ (-(2 * (a + 2))))⁻¹ * (δ.1 / 4) ^ (-(a + 2))) *
          ((((5 / 4 : ℝ) * δ.2) ^ (-(2 * (a + 2))))⁻¹ * (δ.2 / 4) ^ (-(a + 2))) by ring,
        hfactor δ.1 hδ1.1, hfactor δ.2 hδ2.1,
        show (25 / 4 : ℝ) ^ (a + 2) * δ.1 ^ (a + 2) * ((25 / 4 : ℝ) ^ (a + 2) * δ.2 ^ (a + 2)) =
          ((25 / 4 : ℝ) ^ (a + 2) * (25 / 4 : ℝ) ^ (a + 2)) * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2)) by
            ring,
        ← Real.rpow_add (by norm_num), show a + 2 + (a + 2) = 2 * (a + 2) by ring]
    have hS₀_le : weightedBidiscMeasure β S₀ ≤
        ENNReal.ofReal (C * (c₁ * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2)))) := by
      have h1 := mul_le_mul_of_nonneg_left hTF_le (zero_le (a := ENNReal.ofReal L⁻¹))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hL_pos).le,
        inv_mul_cancel₀ hL_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (inv_pos.mpr hL_pos).le] at h1
      refine h1.trans_eq ?_
      congr 1
      calc L⁻¹ * ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2 *
              ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2))))
          = ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2) *
              (L⁻¹ * ((δ.1 / 4) ^ (-(a + 2)) * (δ.2 / 4) ^ (-(a + 2)))) := by ring
        _ = ((‖T‖ ^ 2 + 1) * (a + 1)⁻¹ ^ 2) *
              ((25 / 4 : ℝ) ^ (2 * (a + 2)) * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2))) := by
            rw [hLinv_mul]
        _ = C * (c₁ * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2))) := by
            dsimp only [C]; field_simp [hc₁.ne']
    have hbox_lo := (hbox_bounds ζ (mem_distinguishedBoundary_iff.mpr hζ) δ hδ1 hδ2).1
    calc weightedBidiscMeasure β (Φ ⁻¹' bidiscCarlesonBox ζ δ)
        = weightedBidiscMeasure β S₀ := weightedBidiscMeasure_inter_bidisc β _
      _ ≤ ENNReal.ofReal (C * (c₁ * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2)))) := hS₀_le
      _ = ENNReal.ofReal C * ENNReal.ofReal (c₁ * (δ.1 ^ (a + 2) * δ.2 ^ (a + 2))) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal C * weightedBidiscMeasure a (bidiscCarlesonBox ζ δ) :=
          mul_le_mul_of_nonneg_left hbox_lo zero_le
  · rintro ⟨C, hC, hcarl⟩
    classical
    let Φ₀ : ℂ × ℂ → ℂ × ℂ := bidisc.indicator Φ
    have hΦ₀_meas : Measurable Φ₀ := by
      have hm := hΦ_diff.continuousOn.measurable_piecewise (g := 0) continuousOn_const
        measurableSet_bidisc
      rwa [piecewise_eq_indicator] at hm
    let μ : Measure (ℂ × ℂ) := (weightedBidiscMeasure β).map Φ₀
    have hμ_supp : ∀ᵐ w ∂μ, w ∈ bidisc := by
      refine (ae_map_iff hΦ₀_meas.aemeasurable measurableSet_bidisc).mpr ?_
      filter_upwards [ae_mem_bidisc_weightedBidiscMeasure β] with z hz
      change Φ₀ z ∈ bidisc
      rw [show Φ₀ z = Φ z from indicator_of_mem hz Φ]
      exact hΦ_maps hz
    have hμ_carl : ∀ ζ ∈ distinguishedBoundary, ∀ δ : ℝ × ℝ,
        δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
          μ (bidiscCarlesonBox ζ δ) ≤
            ENNReal.ofReal C * weightedBidiscMeasure a (bidiscCarlesonBox ζ δ) := by
      intro ζ hζ δ hδ1 hδ2
      rw [Measure.map_apply hΦ₀_meas (measurableSet_bidiscCarlesonBox ζ δ),
        weightedBidiscMeasure_inter_bidisc β (Φ₀ ⁻¹' bidiscCarlesonBox ζ δ)]
      have hpre_eq : Φ₀ ⁻¹' bidiscCarlesonBox ζ δ ∩ bidisc =
          Φ ⁻¹' bidiscCarlesonBox ζ δ ∩ bidisc := by
        ext z; simp only [mem_inter_iff, mem_preimage]
        exact and_congr_left fun hz ↦ by rw [show Φ₀ z = Φ z from indicator_of_mem hz Φ]
      rw [hpre_eq, ← weightedBidiscMeasure_inter_bidisc β (Φ ⁻¹' bidiscCarlesonBox ζ δ)]
      exact hcarl ζ hζ δ hδ1 hδ2
    obtain ⟨K, hK, hK_bound⟩ := lintegral_bidisc_le_of_carleson a hμ_supp hC hμ_carl
    have hcomp_lintegral : ∀ f : BidiscWeightedBergmanSpace 2 a,
        ∫⁻ z, ENNReal.ofReal (‖f (Φ z)‖ ^ 2) ∂weightedBidiscMeasure β ≤
          ENNReal.ofReal (K * C * ‖f‖ ^ 2) := fun f ↦ by
      have hae : ∫⁻ z, ENNReal.ofReal (‖f (Φ z)‖ ^ 2) ∂weightedBidiscMeasure β =
          ∫⁻ z, ENNReal.ofReal (‖f (Φ₀ z)‖ ^ 2) ∂weightedBidiscMeasure β :=
        lintegral_congr_ae ((ae_mem_bidisc_weightedBidiscMeasure β).mono fun z hz ↦ by
          dsimp only
          rw [show Φ₀ z = Φ z from indicator_of_mem hz Φ])
      rw [hae, ← lintegral_map (measurable_bergman_norm_sq f) hΦ₀_meas]
      exact hK_bound f
    have hcomp_memLp : ∀ f : BidiscWeightedBergmanSpace 2 a,
        MemLp (f ∘ Φ) (ENNReal.ofReal 2) (weightedBidiscMeasure β) := fun f ↦ by
      have hmeas : AEStronglyMeasurable (f ∘ Φ) (weightedBidiscMeasure β) := by
        rw [← weightedBidiscMeasure_restrict_bidisc β]
        exact (f.continuousOn.comp hΦ_diff.continuousOn hΦ_maps).aestronglyMeasurable
          measurableSet_bidisc
      have h2ne : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top h2ne ENNReal.ofReal_ne_top hmeas,
        ENNReal.toReal_ofReal zero_le_two]
      have heq : ∫⁻ z, ‖(f ∘ Φ) z‖ₑ ^ (2 : ℝ) ∂weightedBidiscMeasure β =
          ∫⁻ z, ENNReal.ofReal (‖f (Φ z)‖ ^ 2) ∂weightedBidiscMeasure β :=
        lintegral_congr fun z ↦ by
          rw [Function.comp_apply, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      rw [heq]
      exact (hcomp_lintegral f).trans_lt ENNReal.ofReal_lt_top
    let L : BidiscWeightedBergmanSpace 2 a →ₗ[ℂ] BidiscWeightedBergmanSpace 2 β :=
      { toFun := fun f ↦ BidiscWeightedBergmanSpace.mkOfDifferentiableOn 2 β (f ∘ Φ)
          (f.differentiableOn.comp hΦ_diff hΦ_maps) (hcomp_memLp f)
        map_add' := fun f g ↦ BidiscWeightedBergmanSpace.ext fun z hz ↦ by simp [hz]
        map_smul' := fun c f ↦ BidiscWeightedBergmanSpace.ext fun z hz ↦ by simp [hz] }
    have hL_bound : ∀ f : BidiscWeightedBergmanSpace 2 a, ‖L f‖ ≤ Real.sqrt (K * C) * ‖f‖ := by
      intro f
      have h2ne : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
      have hlint : ∫⁻ z, ‖(L f : ℂ × ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂weightedBidiscMeasure β ≤
          ENNReal.ofReal (K * C * ‖f‖ ^ 2) := by
        have heq : ∫⁻ z, ‖(L f : ℂ × ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂weightedBidiscMeasure β =
            ∫⁻ z, ENNReal.ofReal (‖f (Φ z)‖ ^ 2) ∂weightedBidiscMeasure β :=
          lintegral_congr_ae ((ae_mem_bidisc_weightedBidiscMeasure β).mono fun z hz ↦ by
            dsimp only
            have hval : (L f) z = f (Φ z) :=
              BidiscWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz
            rw [hval, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two])
        rw [heq]
        exact hcomp_lintegral f
      have heLp : eLpNorm (L f : ℂ × ℂ → ℂ) (ENNReal.ofReal 2) (weightedBidiscMeasure β) ≤
          ENNReal.ofReal (Real.sqrt (K * C) * ‖f‖) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofReal_ne_top
          (L f).memLp.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two]
        calc (∫⁻ z, ‖(L f : ℂ × ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂weightedBidiscMeasure β) ^ (1 / (2 : ℝ))
            ≤ (ENNReal.ofReal (K * C * ‖f‖ ^ 2)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow hlint (by positivity)
          _ = ENNReal.ofReal (Real.sqrt (K * C) * ‖f‖) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (sq_nonneg ‖f‖),
                ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
      rw [BidiscWeightedBergmanSpace.norm_eq_eLpNorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)))
    refine ⟨L.mkContinuous (Real.sqrt (K * C)) hL_bound, fun f z hz ↦ ?_⟩
    exact BidiscWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz

end CarlesonCharacterization

end Complex
