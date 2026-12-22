/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.Radial.Uniqueness

/-!
# Frostman Shifts, Disc Automorphisms, and Blaschke Mean Log-Modulus Criterion

Unimodular scaling, innerness and Möbius involution laws for Frostman shifts, classification of
holomorphic disc automorphisms inside `Complex.HInftyBanachAlg (ball (0 : ℂ) 1)`, and the mean
log-modulus characterization of Blaschke products,

## Main declarations

- `Complex.isInnerElement_algebraMap_mul`, `Complex.isInnerElement_neg`,
  `Complex.isBlaschkeElement_algebraMap_mul`, `Complex.isBlaschkeElement_neg`,
  `Complex.isInnerElement_frostmanShift`, `Complex.isInnerElement_neg_frostmanShift`,
  `Complex.frostmanShift_neg_frostmanShift`,
  `Complex.mapsTo_ball_iff_not_const_of_isInnerElement`,
  `Complex.bijOn_ball_iff_exists_unitDiscStandardAutomorphismEquiv`:
  unimodular scaling, Frostman shift innerness and involution, and characterization of holomorphic
  disc automorphisms among bounded holomorphic inner elements.
- `Complex.tendsto_circleAverage_log_norm_of_isBlaschkeElement`,
  `Complex.isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero`,
  `Complex.isBlaschkeElement_iff_tendsto_circleAverage_log_norm`:
  mean log-modulus characterization of Blaschke products in $H^\infty_b(B(0, 1))$.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

open PaperLib.Complex

private def radSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radSeq_pos (n : ℕ) : 0 < radSeq n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radSeq]; linarith

private lemma radSeq_lt_one (n : ℕ) : radSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma radSeq_mem (n : ℕ) : radSeq n ∈ Ioo (0 : ℝ) 1 := ⟨radSeq_pos n, radSeq_lt_one n⟩

private lemma tendsto_radSeq : Tendsto radSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [show radSeq = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from rfl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radSeq_nhdsLT : Tendsto radSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radSeq
    (Eventually.of_forall radSeq_lt_one)

private lemma mul_toCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]; exact hr1

/-! ### Unimodular scaling, Frostman shift innerness, and disc automorphisms -/

section FrostmanShiftAndAutomorphisms

/-- Multiplying an inner element by a unimodular constant `u : Circle` preserves innerness. -/
theorem isInnerElement_algebraMap_mul {φ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hφ : IsInnerElement φ) (u : Circle) :
    IsInnerElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * φ) := by
  have hnorm : ‖algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * φ‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by
      refine (mul_le_mul ?_ hφ.norm_le_one (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [Algebra.algebraMap_eq_smul_one]
      exact (norm_smul_le _ _).trans_eq (by
        rw [Circle.norm_coe, one_mul, norm_one_hInftyBanachAlg_ball]))
  refine isInnerElement_iff.mpr ⟨hnorm, ?_⟩
  filter_upwards [hφ.2] with t ⟨L, hL, hL1⟩
  refine ⟨(u : ℂ) * L, ?_, by rw [norm_mul, Circle.norm_coe, one_mul, hL1]⟩
  rw [hasRadialBoundaryLimitAt_iff] at hL ⊢
  refine (tendsto_const_nhds.mul hL).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hmem := mul_toCircle_mem_ball hr0.le hr1 t
  change (u : ℂ) * bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
    bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * φ).val
      ((r : ℂ) * (AddCircle.toCircle t : ℂ))
  rw [bcfZeroExtend_of_mem _ hmem, bcfZeroExtend_of_mem _ hmem]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Negating an inner element preserves innerness. -/
theorem isInnerElement_neg {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    IsInnerElement (-φ) := by
  have heq : -φ = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ((-1 : Circle) : ℂ) * φ := by
    apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]
  exact heq ▸ isInnerElement_algebraMap_mul hφ (-1)

/-- Multiplying a Blaschke element by a unimodular constant `u : Circle` yields a Blaschke
element. -/
theorem isBlaschkeElement_algebraMap_mul {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) (u : Circle) :
    IsBlaschkeElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * B) := by
  rcases isBlaschkeElement_iff.mp hB with ⟨v, A, hA, rfl⟩ | ⟨v, z, hz, rfl⟩
  · refine isBlaschkeElement_iff.mpr (Or.inl ⟨u * v, A, hA, Subtype.ext ?_⟩); ext w
    change (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)).val w *
      (finiteBlaschkeHInfty v hA).val w = (finiteBlaschkeHInfty (u * v) hA).val w
    rw [coe_finiteBlaschkeHInfty_apply, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def,
      blaschkeProduct_def, Circle.coe_mul, mul_assoc]
    simp [Algebra.algebraMap_eq_smul_one]
  · refine isBlaschkeElement_iff.mpr (Or.inr ⟨u * v, z, hz, Subtype.ext ?_⟩); ext w
    change (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)).val w *
      (blaschkeSeqHInfty v hz).val w = (blaschkeSeqHInfty (u * v) hz).val w
    rw [coe_blaschkeSeqHInfty_apply, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
      blaschkeSeqMap_def, Circle.coe_mul, mul_assoc]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Negating a Blaschke element yields a Blaschke element. -/
theorem isBlaschkeElement_neg {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) :
    IsBlaschkeElement (-B) := by
  have heq : -B = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ((-1 : Circle) : ℂ) * B := by
    apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]
  exact heq ▸ isBlaschkeElement_algebraMap_mul hB (-1)

/-- Every Frostman shift `frostmanShift w φ hφ.norm_le_one` ($w \in B(0, 1)$) of an inner element
`φ` is an inner element. -/
theorem isInnerElement_frostmanShift (w : ball (0 : ℂ) 1)
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    IsInnerElement (frostmanShift w φ hφ.norm_le_one) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  refine isInnerElement_iff.mpr ⟨norm_frostmanShift_le_one w φ hφ.norm_le_one, ?_⟩
  filter_upwards [hφ.2] with t ⟨L, hL, hL1⟩
  have hden : 1 - starRingEnd ℂ w.val * L ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hL1.le hw_lt
  refine ⟨(L - w.val) / (1 - starRingEnd ℂ w.val * L), ?_, ?_⟩
  · rw [hasRadialBoundaryLimitAt_iff] at hL ⊢
    refine ((hL.sub tendsto_const_nhds).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hL)) hden).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem := mul_toCircle_mem_ball hr0.le hr1 t
    change (bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - w.val) /
      (1 - starRingEnd ℂ w.val * bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))) =
      bcfZeroExtend (frostmanShift w φ hφ.norm_le_one).val ((r : ℂ) * (AddCircle.toCircle t : ℂ))
    rw [bcfZeroExtend_of_mem _ hmem, bcfZeroExtend_of_mem _ hmem,
      coe_frostmanShift_apply w φ hφ.norm_le_one ⟨_, hmem⟩]
  · have hden_pos : 0 < ‖1 - starRingEnd ℂ w.val * L‖ := norm_pos_iff.mpr hden
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub L w.val
    rw [hL1, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
    rw [norm_div, div_eq_one_iff_eq hden_pos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) hden_pos.le).mp hid.symm

/-- Every negated Frostman shift `-frostmanShift w φ hφ.norm_le_one` ($w \in B(0, 1)$),
representing $z \mapsto (w - \varphi(z))/(1 - \bar{w}\varphi(z))$, is an inner element. -/
theorem isInnerElement_neg_frostmanShift (w : ball (0 : ℂ) 1)
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    IsInnerElement (-frostmanShift w φ hφ.norm_le_one) :=
  isInnerElement_neg (isInnerElement_frostmanShift w hφ)

/-- Möbius inversion identity for Frostman shifts: shifting by `-w` recovers `B` from
`frostmanShift w B hB`. -/
theorem frostmanShift_neg_frostmanShift (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) :
    frostmanShift ⟨-w.val, by simpa only [mem_ball_zero_iff, norm_neg] using w.property⟩
      (frostmanShift w B hB) (norm_frostmanShift_le_one w B hB) = B := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  apply Subtype.ext; ext z
  rw [coe_frostmanShift_apply, coe_frostmanShift_apply]
  have hBz : ‖B.val z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm B.val z).trans hB
  have hden1 : 1 - starRingEnd ℂ w.val * B.val z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hBz hw_lt
  have hden1' : 1 - B.val z * starRingEnd ℂ w.val ≠ 0 := by simpa [mul_comm] using hden1
  have hww : 1 - starRingEnd ℂ w.val * w.val ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_lt.le hw_lt
  have hid1 : (B.val z - w.val) / (1 - starRingEnd ℂ w.val * B.val z) - (-w.val) =
      B.val z * (1 - starRingEnd ℂ w.val * w.val) / (1 - starRingEnd ℂ w.val * B.val z) := by
    field_simp [hden1, hden1']; ring
  have hid2 : 1 - (-starRingEnd ℂ w.val) * ((B.val z - w.val) / (1 -
      starRingEnd ℂ w.val * B.val z)) =
      (1 - starRingEnd ℂ w.val * w.val) / (1 - starRingEnd ℂ w.val * B.val z) := by
    field_simp [hden1, hden1']; ring
  rw [map_neg, hid1, hid2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ _ hww]

private lemma eq_algebraMap_circle_of_isInnerElement_of_const
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    {c : ℂ} (hc : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend φ.val z = c) :
    ∃ u : Circle, φ = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  obtain ⟨t, ⟨L, hL, hL1⟩⟩ := (hφ.2).exists
  have hc_lim : Tendsto (fun r : ℝ ↦ bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
      (𝓝[<] 1) (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (hc _ (mul_toCircle_mem_ball hr0.le hr1 t)).symm)
  have hc1 : ‖c‖ = 1 := (tendsto_nhds_unique (hasRadialBoundaryLimitAt_iff.mp hL) hc_lim) ▸ hL1
  refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc1⟩, Subtype.ext ?_⟩; ext w
  simpa [bcfZeroExtend_of_mem _ w.property, Algebra.algebraMap_eq_smul_one] using hc w.val
      w.property

/-- A nonconstant inner element `φ` satisfies `‖φ(z)‖ < 1` everywhere on $B(0, 1)$, and conversely
any inner element mapping $B(0, 1)$ into $B(0, 1)$ is nonconstant (not a unimodular constant). -/
theorem mapsTo_ball_iff_not_const_of_isInnerElement
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    MapsTo (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ↔
      ∀ u : Circle, φ ≠ algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  constructor
  · intro hmaps u hu
    have h0 := hmaps (mem_ball_self zero_lt_one)
    rw [mem_ball_zero_iff, bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one), hu,
      Algebra.algebraMap_eq_smul_one] at h0
    change ‖((u : ℂ) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))).val
      ⟨0, mem_ball_self zero_lt_one⟩‖ < 1 at h0
    simp at h0
  · intro hnc z hz
    rw [mem_ball_zero_iff, bcfZeroExtend_of_mem _ hz]
    by_contra hnot
    have heq1 : ‖φ.val ⟨z, hz⟩‖ = 1 := le_antisymm
      ((BoundedContinuousFunction.norm_coe_le_norm φ.val ⟨z, hz⟩).trans hφ.norm_le_one)
      (not_lt.mp hnot)
    have hmax : IsMaxOn (norm ∘ bcfZeroExtend φ.val) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      change ‖bcfZeroExtend φ.val w‖ ≤ ‖bcfZeroExtend φ.val z‖
      rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hz, heq1]
      exact (BoundedContinuousFunction.norm_coe_le_norm φ.val ⟨w, hw⟩).trans hφ.norm_le_one
    have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      (isBoundedHolomorphicOn_bcfZeroExtend φ).1 hz hmax
    obtain ⟨u, hu⟩ := eq_algebraMap_circle_of_isInnerElement_of_const hφ heqOn
    exact hnc u hu

/-- Characterization of holomorphic disc automorphisms in $H^\infty_b(B(0, 1))$: a bounded
holomorphic self-map of $B(0, 1)$ is bijective on $B(0, 1)$ if and only if it agrees on
$B(0, 1)$ with a standard disc automorphism `TauCeti.unitDiscStandardAutomorphismEquiv u a`. -/
theorem bijOn_ball_iff_exists_unitDiscStandardAutomorphismEquiv
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hmaps : MapsTo (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    BijOn (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ↔
      ∃ (u : Circle) (a : Complex.UnitDisc), ∀ z : Complex.UnitDisc,
        φ.val ⟨z.val, mem_ball_zero_iff.mpr z.norm_lt_one⟩ =
          (TauCeti.unitDiscStandardAutomorphismEquiv u a z : ℂ) := by
  constructor
  · intro hbij
    let f : ℂ → ℂ := bcfZeroExtend φ.val
    have hf := (isBoundedHolomorphicOn_bcfZeroExtend φ).1
    let e := hf.toOpenPartialHomeomorph isOpen_ball hbij.injOn
    have hg : DifferentiableOn ℂ (e.symm : ℂ → ℂ) (ball (0 : ℂ) 1) := by
      simpa only [e, f, hbij.image_eq] using
        hf.differentiableOn_toOpenPartialHomeomorph_symm isOpen_ball hbij.injOn
    have hgmaps : MapsTo (e.symm : ℂ → ℂ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
      have hwt : w ∈ e.target := by
        rw [hf.toOpenPartialHomeomorph_target isOpen_ball hbij.injOn]; exact hbij.image_eq.symm ▸ hw
      have hms := e.map_target hwt
      rwa [hf.toOpenPartialHomeomorph_source isOpen_ball hbij.injOn] at hms
    have hgf : LeftInvOn (e.symm : ℂ → ℂ) f (ball (0 : ℂ) 1) := fun z hz ↦ by
      have hzs : z ∈ e.source := by
        rwa [hf.toOpenPartialHomeomorph_source isOpen_ball hbij.injOn]
      simpa only [e, f, hf.toOpenPartialHomeomorph_apply isOpen_ball hbij.injOn] using
        e.left_inv hzs
    have hfg : RightInvOn (e.symm : ℂ → ℂ) f (ball (0 : ℂ) 1) := fun w hw ↦ by
      have hwt : w ∈ e.target := by
        rw [hf.toOpenPartialHomeomorph_target isOpen_ball hbij.injOn]
        exact hbij.image_eq.symm ▸ hw
      simpa only [e, f, hf.toOpenPartialHomeomorph_apply isOpen_ball hbij.injOn] using
        e.right_inv hwt
    obtain ⟨u, a, -, hua⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
        hf hg hmaps hgmaps hgf hfg
    refine ⟨u, a, fun z ↦ ?_⟩
    have hz_ball : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
    have hφ_z : φ.val ⟨z.val, mem_ball_zero_iff.mpr z.norm_lt_one⟩ = f z.val :=
      (bcfZeroExtend_of_mem _ hz_ball).symm
    rw [hφ_z]
    exact hua z
  · rintro ⟨u, a, hua⟩
    refine ⟨hmaps, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [bcfZeroExtend_of_mem _ hz₁, bcfZeroExtend_of_mem _ hz₂] at hfeq
      let w₁ : Complex.UnitDisc := Complex.UnitDisc.mk z₁ (mem_ball_zero_iff.mp hz₁)
      let w₂ : Complex.UnitDisc := Complex.UnitDisc.mk z₂ (mem_ball_zero_iff.mp hz₂)
      have heq' : TauCeti.unitDiscStandardAutomorphismEquiv u a w₁ =
          TauCeti.unitDiscStandardAutomorphismEquiv u a w₂ := by
        apply Complex.UnitDisc.coe_injective
        rw [← hua w₁, ← hua w₂]
        exact hfeq
      exact congrArg Subtype.val ((TauCeti.unitDiscStandardAutomorphismEquiv u a).injective heq')
    · let z' := (TauCeti.unitDiscStandardAutomorphismEquiv u a).symm
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
      have hz'_ball : (z' : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z'.norm_lt_one
      refine ⟨z'.val, hz'_ball, ?_⟩
      change bcfZeroExtend φ.val (z' : ℂ) = w
      rw [bcfZeroExtend_of_mem _ hz'_ball]
      have hval : φ.val ⟨z'.val, mem_ball_zero_iff.mpr z'.norm_lt_one⟩ =
          (TauCeti.unitDiscStandardAutomorphismEquiv u a z' : ℂ) := hua z'
      change φ.val ⟨z'.val, mem_ball_zero_iff.mpr z'.norm_lt_one⟩ = w
      rw [hval, Equiv.apply_symm_apply]
      rfl

end FrostmanShiftAndAutomorphisms

/-! ### Blaschke mean log-modulus criterion -/

section BlaschkeLogMean

private lemma sphere_abs_subset_ball_of_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
  rw [abs_of_pos hr0]; exact sphere_subset_ball hr1

private lemma codiscreteWithin_sphere_ne_zero_of_analyticOnNhd {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0)
    (hr0 : 0 < r) (hr1 : r < 1) :
    {z : ℂ | f z ≠ 0} ∈ codiscreteWithin (sphere (0 : ℂ) |r|) := by
  obtain ⟨w, hw, hfw⟩ := hne
  have hcod := hf.preimage_zero_mem_codiscreteWithin hfw hw
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
  exact codiscreteWithin_mono (sphere_abs_subset_ball_of_Ioo hr0 hr1) hcod

private lemma exists_ne_zero_of_isInnerElement (B : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hB : IsInnerElement B) : ∃ w ∈ ball (0 : ℂ) 1, bcfZeroExtend B.val w ≠ 0 := by
  by_contra! hall
  have h0 : B = 0 := Subtype.ext (BoundedContinuousFunction.ext fun w ↦ by
    simpa [bcfZeroExtend_of_mem _ w.property] using hall w.val w.property)
  exact not_isInnerElement_zero (h0 ▸ hB)

private lemma circleAverage_log_norm_mul_of_mem {φ B S : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hφ_eq : φ = B * S) (hB : IsInnerElement B) (hS : IsInnerElement S)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 r =
      Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖) 0 r +
      Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend S.val z‖) 0 r := by
  have hB_an : AnalyticOnNhd ℂ (bcfZeroExtend B.val) (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend B).1.analyticOnNhd isOpen_ball
  have hS_an : AnalyticOnNhd ℂ (bcfZeroExtend S.val) (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend S).1.analyticOnNhd isOpen_ball
  have hcod_B := codiscreteWithin_sphere_ne_zero_of_analyticOnNhd hB_an
    (exists_ne_zero_of_isInnerElement B hB) hr0 hr1
  have hcod_S := codiscreteWithin_sphere_ne_zero_of_analyticOnNhd hS_an
    (exists_ne_zero_of_isInnerElement S hS) hr0 hr1
  have hcongr : (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖)
      =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)]
      (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖ + Real.log ‖bcfZeroExtend S.val z‖) := by
    filter_upwards [self_mem_codiscreteWithin _, hcod_B, hcod_S] with w hw hw1 hw2
    have hw_ball := sphere_abs_subset_ball_of_Ioo hr0 hr1 hw
    have hmul_w : bcfZeroExtend φ.val w = bcfZeroExtend B.val w * bcfZeroExtend S.val w := by
      rw [bcfZeroExtend_of_mem _ hw_ball, bcfZeroExtend_of_mem _ hw_ball,
        bcfZeroExtend_of_mem _ hw_ball, hφ_eq]; rfl
    rw [hmul_w, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hw1) (norm_ne_zero_iff.mpr hw2)]
  have hci_B : CircleIntegrable (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖) 0 r :=
    (hB_an.mono (sphere_abs_subset_ball_of_Ioo hr0 hr1)).meromorphicOn.circleIntegrable_log_norm
  have hci_S : CircleIntegrable (fun z ↦ Real.log ‖bcfZeroExtend S.val z‖) 0 r :=
    (hS_an.mono (sphere_abs_subset_ball_of_Ioo hr0 hr1)).meromorphicOn.circleIntegrable_log_norm
  rw [Real.circleAverage_congr_codiscreteWithin hcongr hr0.ne',
    ← Real.circleAverage_add hci_B hci_S]
  rfl

private lemma tendsto_circleAverage_log_norm_finiteBlaschkeHInfty (u : Circle)
    {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1) :
    Tendsto (fun r : ℝ ↦
      Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend (finiteBlaschkeHInfty u hA).val z‖) 0 r)
      (𝓝[<] 1) (𝓝 0) := by
  classical
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  let S : Finset ℂ := insert 0 A.toFinset
  let fNorm : ℂ → ℝ := fun a ↦ if a ∈ A then ‖a‖ else 0
  let M₀ : ℝ := S.sup' (Finset.insert_nonempty 0 _) fNorm
  have hM₀_lt : M₀ < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ by
    dsimp [fNorm]; split_ifs with ha
    · exact hA a ha
    · exact zero_lt_one
  have hM₀_ge : ∀ a ∈ A, ‖a‖ ≤ M₀ := fun a ha ↦ by
    have hle := Finset.le_sup' (s := S) fNorm
      (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ha))
    dsimp [M₀, fNorm] at hle
    simp only [ha, ↓reduceIte] at hle
    exact hle
  have hM₀_nn : 0 ≤ M₀ := by
    have hle := Finset.le_sup' (s := S) fNorm (Finset.mem_insert_self 0 _)
    dsimp [fNorm] at hle; split_ifs at hle <;> linarith [norm_nonneg (0 : ℂ)]
  let r₀ : ℝ := (M₀ + 1) / 2
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hM₀_lt_r₀ : M₀ < r₀ := by dsimp [r₀]; linarith
  have hB_nz : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → blaschkeProduct u A z ≠ 0 := fun z hzr hz1 ↦ by
    rw [blaschkeProduct_def, mul_ne_zero_iff]
    refine ⟨Circle.coe_ne_zero u, Multiset.prod_ne_zero ?_⟩
    rw [Multiset.mem_map]; rintro ⟨a, ha, hfac⟩
    have hden := one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA' ha
      (mem_closedBall_zero_iff.mpr hz1)
    rw [blaschkeFactor_def, div_eq_zero_iff, or_iff_left hden, sub_eq_zero] at hfac
    linarith [hM₀_ge a ha, hfac ▸ hzr]
  have hcont_log : ContinuousOn (fun z : ℂ ↦ Real.log ‖blaschkeProduct u A z‖)
      {z : ℂ | ‖z - 0‖ ∈ Icc r₀ 1} :=
    ((analyticOnNhd_blaschkeProduct_closedBall u hA').continuousOn.mono fun z hz ↦ by
      simpa [mem_closedBall_zero_iff] using hz.2).norm.log fun z hz ↦
      norm_ne_zero_iff.mpr (hB_nz z (by simpa using hz.1) (by simpa using hz.2))
  have hcont_avg : ContinuousOn (Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A z‖) 0)
      (Icc r₀ 1) := Real.ContinuousOn.circleAverage hcont_log fun r hr ↦ hr₀_pos.le.trans hr.1
  have hval_one : Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A z‖) 0 1 = 0 := by
    have heq : EqOn (fun z ↦ Real.log ‖blaschkeProduct u A z‖) (fun _ ↦ (0 : ℝ))
        (sphere (0 : ℂ) |(1 : ℝ)|) := fun z hz ↦ by
      rw [abs_one] at hz; dsimp only; rw [norm_blaschkeProduct_eq_one u hA' hz, Real.log_one]
    rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_const]
  have htend_B : Tendsto (Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A z‖) 0)
      (𝓝[<] 1) (𝓝 0) := by
    have ht := (hcont_avg.continuousWithinAt (right_mem_Icc.mpr hr₀_lt.le)).tendsto
    rw [hval_one] at ht
    exact ht.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr; exact ⟨hr.1.le, hr.2.le⟩))
  refine htend_B.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [bcfZeroExtend_of_mem _ (sphere_abs_subset_ball_of_Ioo (hr₀_pos.trans hr.1) hr.2 hz),
    coe_finiteBlaschkeHInfty_apply]

private def tailPhaseAux (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma summable_normalizedBlaschkeFactor_sub_one {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw_lt : ‖w‖ < 1) :
    Summable (fun k : ℕ ↦ ‖normalizedBlaschkeFactor (z k) w - 1‖) := by
  refine (hz.2.mul_left ((1 + ‖w‖) / (1 - ‖w‖))).of_norm_bounded_eventually ?_
  filter_upwards [hz.2.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hk0 : z k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
  have ha : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_lt.le ha
  have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ (z k) * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * w)
    rw [norm_one, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le le_rfl (norm_nonneg w) zero_le_one]
  have hapos : 0 < ‖z k‖ := norm_pos_iff.mpr hk0
  have hnum_le : ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖ ≤ 1 + ‖w‖ :=
    (norm_add_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le,
        div_self hapos.ne', one_mul])
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev,
    one_sub_normalizedBlaschkeFactor hk0 (norm_ne_zero_iff.mp hden_pos.ne'), norm_div, norm_mul,
    Complex.norm_of_nonneg (sub_nonneg.mpr ha.le), div_le_iff₀ hden_pos]
  calc (1 - ‖z k‖) * ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖
      ≤ (1 - ‖z k‖) * (1 + ‖w‖) := mul_le_mul_of_nonneg_left hnum_le (sub_nonneg.mpr ha.le)
    _ = (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * (1 - ‖w‖) := by
        field_simp [(sub_pos.mpr hw_lt).ne']
    _ ≤ (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * ‖1 - starRingEnd ℂ (z k) * w‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma factor_blaschkeSeqHInfty_tail (u : Circle) {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    (N : ℕ) :
    ∃ (u' : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1)
      (hzN : IsBlaschkeSeq (fun k : ℕ ↦ z (k + N))),
      blaschkeSeqHInfty u hz = finiteBlaschkeHInfty u' hA * blaschkeSeqHInfty 1 hzN := by
  have hzN : IsBlaschkeSeq (fun k : ℕ ↦ z (k + N)) :=
    ⟨fun k ↦ hz.1 (k + N), (summable_nat_add_iff N).mpr hz.2⟩
  let P : Circle := ∏ k ∈ Finset.range N, tailPhaseAux (z k)
  let u' : Circle := u * P
  let A : Multiset ℂ := (Finset.range N).val.map z
  have hA : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ by
    rcases Multiset.mem_map.mp ha with ⟨k, _, rfl⟩; exact mem_ball_zero_iff.mp (hz.1 k)
  have hP_coe : (P : ℂ) = ∏ k ∈ Finset.range N, (tailPhaseAux (z k) : ℂ) :=
    map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) (fun k ↦ tailPhaseAux (z k))
      (Finset.range N)
  refine ⟨u', A, hA, hzN, Subtype.ext ?_⟩
  ext w
  change (blaschkeSeqHInfty u hz).val w =
    (finiteBlaschkeHInfty u' hA).val w * (blaschkeSeqHInfty 1 hzN).val w
  have hlhs : (blaschkeSeqHInfty u hz).val w =
      (u : ℂ) * ∏' k : ℕ, normalizedBlaschkeFactor (z k) w.val := by
    rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def]
  have hrhs1 : (finiteBlaschkeHInfty u' hA).val w =
      (u' : ℂ) * ∏ k ∈ Finset.range N, blaschkeFactor (z k) w.val := by
    rw [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, Multiset.map_map, Function.comp_def,
      Finset.prod_eq_multiset_prod]
  have hrhs2 : (blaschkeSeqHInfty 1 hzN).val w =
      ∏' k : ℕ, normalizedBlaschkeFactor (z (k + N)) w.val := by
    rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul]
  have hhead : (u' : ℂ) * ∏ k ∈ Finset.range N, blaschkeFactor (z k) w.val =
      (u : ℂ) * ∏ k ∈ Finset.range N, normalizedBlaschkeFactor (z k) w.val := by
    rw [show (u' : ℂ) = (u : ℂ) * (P : ℂ) from Circle.coe_mul u P, hP_coe, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : z k = 0
    · simp [tailPhaseAux, hk, normalizedBlaschkeFactor_def, blaschkeFactor_def]
    · simp only [tailPhaseAux, hk, ↓reduceDIte, ↓reduceIte, normalizedBlaschkeFactor_def,
        blaschkeFactor_def]; ring
  rw [hlhs, hrhs1, hrhs2, hhead, mul_assoc]; congr 1
  have hmN : Multipliable (fun k : ℕ ↦ normalizedBlaschkeFactor (z (k + N)) w.val) := by
    simpa using multipliable_one_add_of_summable
      (summable_normalizedBlaschkeFactor_sub_one hzN (mem_ball_zero_iff.mp w.property))
  exact (hmN.prod_mul_tprod_nat_mul').symm

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hsum_nn := Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith [ha0 x (Finset.mem_insert_self x s), ha1 x (Finset.mem_insert_self x s),
      ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))]

/-- For every Blaschke element $B \in H^\infty_b(B(0, 1))$, the circle averages of
$\log \|B(r e^{i\theta})\|$ converge to $0$ as $r \to 1^-$. -/
theorem tendsto_circleAverage_log_norm_of_isBlaschkeElement
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) :
    Tendsto (fun r : ℝ ↦ Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖) 0 r)
      (𝓝[<] 1) (𝓝 0) := by
  rcases isBlaschkeElement_iff.mp hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · exact tendsto_circleAverage_log_norm_finiteBlaschkeHInfty u hA
  · rw [Metric.tendsto_nhds]; intro ε hε
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (1 - ‖z (k + N)‖)) atTop (𝓝 0) := by
      simpa using tendsto_sum_nat_add fun k ↦ 1 - ‖z k‖
    have hlog_lim : Tendsto (fun N : ℕ ↦ Real.log (1 - ∑' k : ℕ, (1 - ‖z (k + N)‖)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ ↦ 1 - ∑' k : ℕ, (1 - ‖z (k + N)‖)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htail_lim
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hsub
    obtain ⟨N, hN_log, hN_half⟩ :=
      ((hlog_lim.eventually (lt_mem_nhds (by linarith : -(ε / 2) < 0))).and
        (htail_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    obtain ⟨u', A, hA, hzN, hfac⟩ := factor_blaschkeSeqHInfty_tail u hz N
    let BN := finiteBlaschkeHInfty u' hA
    let RN := blaschkeSeqHInfty 1 hzN
    have hBN_in := isInnerElement_finiteBlaschkeHInfty u' hA
    have hRN_in : IsInnerElement RN :=
      (isBlaschkeElement_iff.mpr (Or.inr ⟨1, _, hzN, rfl⟩)).isInnerElement
    have hBN_ev := (tendsto_circleAverage_log_norm_finiteBlaschkeHInfty u' hA).eventually
      (Metric.ball_mem_nhds 0 (half_pos hε))
    have hRN0_lb : 1 - ∑' k : ℕ, (1 - ‖z (k + N)‖) ≤ ‖RN.val ⟨0, mem_ball_self zero_lt_one⟩‖ := by
      rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul]
      have hnorm_sub : ∀ k : ℕ, ‖normalizedBlaschkeFactor (z (k + N)) 0 - 1‖ =
          1 - ‖z (k + N)‖ := fun k ↦ by
        have ha : ‖z (k + N)‖ < 1 := mem_ball_zero_iff.mp (hzN.1 k)
        by_cases hk : z (k + N) = 0
        · simp [normalizedBlaschkeFactor_def, hk]
        · have hne : (‖z (k + N)‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne'
          have hval : normalizedBlaschkeFactor (z (k + N)) 0 = (‖z (k + N)‖ : ℂ) := by
            simp only [normalizedBlaschkeFactor_def, hk, ↓reduceIte,
              mul_zero, sub_zero, div_one]
            rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
          rw [hval, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha.le), neg_sub]
      have hsumm_c : Summable (fun k : ℕ ↦ ‖normalizedBlaschkeFactor (z (k + N)) 0 - 1‖) := by
        simpa [hnorm_sub] using hzN.2
      have hm_c : Multipliable (fun k : ℕ ↦ normalizedBlaschkeFactor (z (k + N)) 0) := by
        simpa using multipliable_one_add_of_summable hsumm_c
      refine ge_of_tendsto hm_c.hasProd.norm (Eventually.of_forall fun s ↦ ?_)
      have h1 := one_sub_sum_le_prod_one_sub s (a := fun k ↦ 1 - ‖z (k + N)‖)
        (fun k _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hzN.1 k)).le)
        (fun k _ ↦ by linarith [norm_nonneg (z (k + N))])
      have h2 := hzN.2.sum_le_tsum s fun k _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hzN.1 k)).le
      have hprod_eq : ∏ k ∈ s, (1 - (1 - ‖z (k + N)‖)) =
          ∏ k ∈ s, ‖normalizedBlaschkeFactor (z (k + N)) 0‖ :=
        Finset.prod_congr rfl fun k _ ↦ by
          simp [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
            TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      rw [norm_prod, ← hprod_eq]
      linarith
    have hRN0_ne : bcfZeroExtend RN.val 0 ≠ 0 := by
      rw [bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)]; exact norm_pos_iff.mp (by linarith)
    have hRN_an := (isBoundedHolomorphicOn_bcfZeroExtend RN).1.analyticOnNhd isOpen_ball
    filter_upwards [hBN_ev, Ioo_mem_nhdsLT zero_lt_one] with r hBN_ball ⟨hr0, hr1⟩
    have havg_split := circleAverage_log_norm_mul_of_mem hfac hBN_in hRN_in hr0 hr1
    have hci_RN : CircleIntegrable (fun z ↦ Real.log ‖bcfZeroExtend RN.val z‖) 0 r :=
      (hRN_an.mono (sphere_abs_subset_ball_of_Ioo hr0 hr1)).meromorphicOn.circleIntegrable_log_norm
    have hRN_ub : Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend RN.val z‖) 0 r ≤ 0 :=
      Real.circleAverage_mono_on_of_le_circle hci_RN fun w _ ↦
        Real.log_nonpos (norm_nonneg _)
          ((norm_bcfZeroExtend_le_norm RN w).trans (norm_blaschkeSeqHInfty_le_one 1 hzN))
    have hRN_lb : -(ε / 2) < Real.circleAverage
        (fun z ↦ Real.log ‖bcfZeroExtend RN.val z‖) 0 r := by
      have hjen := (hRN_an.mono (by
        rw [abs_of_pos hr0]; exact closedBall_subset_ball hr1)).le_circleAverage_log_norm hr0.ne'
      have hord : analyticOrderNatAt (bcfZeroExtend RN.val) 0 = 0 := by
        rw [analyticOrderNatAt, (hRN_an 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr
          hRN0_ne]; rfl
      have htrail := (hRN_an 0 (mem_ball_self zero_lt_one)).meromorphicTrailingCoeffAt_of_ne_zero
        hRN0_ne
      rw [hord, Nat.cast_zero, zero_mul, zero_add, htrail,
        bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)] at hjen
      linarith [Real.log_le_log (by linarith : 0 < 1 - ∑' k, (1 - ‖z (k + N)‖)) hRN0_lb]
    have hBN_bd : |Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend BN.val z‖) 0 r| < ε / 2 := by
      simpa [Real.dist_eq] using hBN_ball
    rw [Real.dist_eq, sub_zero, havg_split]
    exact abs_lt.mpr ⟨by linarith [abs_lt.mp hBN_bd], by linarith [abs_lt.mp hBN_bd]⟩

/-- If `φ` is an inner element and there exists a sequence `r n ∈ (0, 1)` tending to `1` such that
`liminf_{n → ∞} ENNReal.ofReal (-circleAverage (log ‖φ‖) 0 (r n)) = 0`, then `φ` is a Blaschke
element. -/
theorem isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (htend : Tendsto r atTop (𝓝 1))
    (hlim : Filter.liminf (fun n ↦ ENNReal.ofReal
      (-Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 (r n))) atTop = 0) :
    IsBlaschkeElement φ := by
  have hφ_ne : φ ≠ 0 := fun h0 ↦ not_isInnerElement_zero (h0 ▸ hφ)
  obtain ⟨B, S, hB_bl, hfac, hS_nz, _, hS_imp⟩ := exists_blaschke_mul_nonvanishing hφ_ne
  have hS_in : IsInnerElement S := hS_imp hφ
  have hS_an := (isBoundedHolomorphicOn_bcfZeroExtend S).1.analyticOnNhd isOpen_ball
  have hS_avg : ∀ n, Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend S.val z‖) 0 (r n) =
      Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ := fun n ↦ by
    have hcl : closedBall (0 : ℂ) |r n| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos (hr n).1]; exact closedBall_subset_ball (hr n).2
    have havg := (hS_an.mono hcl).circleAverage_log_norm_of_ne_zero fun z hz ↦ by
      rw [bcfZeroExtend_of_mem _ (hcl hz)]; exact hS_nz ⟨z, hcl hz⟩
    rwa [bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)] at havg
  have hlim_B : Tendsto (fun n ↦
      Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖) 0 (r n)) atTop (𝓝 0) :=
    (tendsto_circleAverage_log_norm_of_isBlaschkeElement hB_bl).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun n ↦ (hr n).2))
  have hlim_φ : Tendsto (fun n ↦ ENNReal.ofReal
      (-Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 (r n))) atTop
      (𝓝 (ENNReal.ofReal (-Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have heq : (fun n ↦ -Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 (r n)) =
        fun n ↦ -(Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend B.val z‖) 0 (r n) +
          Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖) := funext fun n ↦ by
      rw [circleAverage_log_norm_mul_of_mem hfac hB_bl.isInnerElement hS_in (hr n).1 (hr n).2,
        hS_avg n]
    rw [heq]; simpa using (hlim_B.add tendsto_const_nhds).neg
  have heq0 : ENNReal.ofReal (-Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖) = 0 :=
    (hlim_φ.liminf_eq).symm.trans hlim
  have hS0_eq : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 := le_antisymm
    ((BoundedContinuousFunction.norm_coe_le_norm S.val _).trans hS_in.norm_le_one)
    ((Real.log_nonneg_iff (norm_pos_iff.mpr (hS_nz ⟨0, mem_ball_self zero_lt_one⟩))).mp
      (by linarith [ENNReal.ofReal_eq_zero.mp heq0]))
  have hmax : IsMaxOn (norm ∘ bcfZeroExtend S.val) (ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    change ‖bcfZeroExtend S.val w‖ ≤ ‖bcfZeroExtend S.val 0‖
    rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one), hS0_eq]
    exact (BoundedContinuousFunction.norm_coe_le_norm S.val ⟨w, hw⟩).trans hS_in.norm_le_one
  have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (isBoundedHolomorphicOn_bcfZeroExtend S).1
    (mem_ball_self zero_lt_one) hmax
  obtain ⟨uS, hS_eq⟩ := eq_algebraMap_circle_of_isInnerElement_of_const hS_in heqOn
  rw [hfac, hS_eq, mul_comm]; exact isBlaschkeElement_algebraMap_mul hB_bl uS

/-- **Mean log-modulus characterization of Blaschke products**: an inner element
`φ : HInftyBanachAlg (ball 0 1)` is a Blaschke element if and only if
$\lim_{r \to 1^-} \frac{1}{2\pi}\int_0^{2\pi} \log \|\varphi(r e^{i\theta})\|\,d\theta = 0$. -/
theorem isBlaschkeElement_iff_tendsto_circleAverage_log_norm
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    IsBlaschkeElement φ ↔
      Tendsto (fun r : ℝ ↦ Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 r)
        (𝓝[<] 1) (𝓝 0) := by
  refine ⟨tendsto_circleAverage_log_norm_of_isBlaschkeElement, fun htend ↦ ?_⟩
  refine isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero hφ radSeq_mem tendsto_radSeq ?_
  have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (htend.comp tendsto_radSeq_nhdsLT).neg
  simpa [Function.comp_def] using hcomp.liminf_eq

end BlaschkeLogMean

end Complex

end
