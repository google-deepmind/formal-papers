/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.SmirnovClass

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Pythagorean Pairs and the Smirnov Class Bijection

Develops the canonical bijection between the Smirnov class $N^+(\mathbb{D})$ and Pythagorean pairs
$(a, b)$ of bounded holomorphic functions via $\varphi = b / a$, together with outer factor
cancellation, the boundary defect integrability criteria for $b/a \in H^p(\mathbb{D})$ and
$a^{-1} \in H^p(\mathbb{D})$ ($0 < p \le \infty$, including $p = 1$ and $p = \infty$), Hardy-space
quotients with outer denominators bounded below a.e. on $\mathbb{T}$, and outer unit truncation
$\|u^*\| = \max(\|v^*\|, \varepsilon)$, all under standard Lean axioms.

## Main declarations

- Outer cancellation and $H^p$ containment: `Complex.IsOuterElement.of_mul_left`,
  `Complex.IsOuterElement.of_mul_right`, `Complex.memDiskHardySpace_evalHInftyDisc`.
- Smirnov--Pythagorean bijection: `Complex.IsPythagoreanPair.isDiskSmirnov_div`,
  `Complex.IsPythagoreanPair.isDiskSmirnov_inv`,
  `Complex.existsUnique_pythagoreanPair_of_isDiskSmirnov`.
- Boundary defect integrability, $L^\infty$ boundedness, and outer-unit truncation:
  `Complex.MemDiskHardy`,
  `Complex.IsPythagoreanPair.memDiskHardySpace_inv_iff_defect_integrable`,
  `Complex.memDiskHardySpace_smirnov_iff_defect_integrable`,
  `Complex.memDiskHardySpace_smirnov_one_iff_defect_integrable`,
  `Complex.IsPythagoreanPair.isBoundedHolomorphicOn_inv_iff_defect_ae_le`,
  `Complex.IsPythagoreanPair.isBoundedHolomorphicOn_inv_iff_defect_memLp_top`,
  `Complex.isBoundedHolomorphicOn_smirnov_iff_defect_ae_le`,
  `Complex.isBoundedHolomorphicOn_smirnov_iff_defect_memLp_top`,
  `Complex.IsPythagoreanPair.memDiskHardy_inv_iff_defect_memLp`,
  `Complex.memDiskHardy_smirnov_iff_defect_memLp`,
  `Complex.IsOuterElement.memDiskHardySpace_div_of_ae_le_norm`,
  `Complex.IsPythagoreanPair.memDiskHardySpace_div_of_ae_le_norm`,
  `Complex.exists_isUnit_isOuterElement_ae_norm_eq_max`.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma mul_toCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma eq_of_isOuterElement_ae_norm_eq {a a₁ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha : IsOuterElement a) (ha₁ : IsOuterElement a₁)
    (ha_pos : 0 < (evalHInftyDisc a 0).re ∧ (evalHInftyDisc a 0).im = 0)
    (ha₁_pos : 0 < (evalHInftyDisc a₁ 0).re ∧ (evalHInftyDisc a₁ 0).im = 0)
    (hnorm : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue a₁ t‖ = ‖radialBoundaryValue a t‖) :
    a₁ = a := by
  obtain ⟨q₁, hq₁_norm, hq₁_eq⟩ :=
    ha.div_of_ae_norm_le zero_le_one (hnorm.mono fun _ h ↦ by rw [h, one_mul])
  obtain ⟨q₂, hq₂_norm, hq₂_eq⟩ :=
    ha₁.div_of_ae_norm_le zero_le_one (hnorm.mono fun _ h ↦ by rw [← h, one_mul])
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hprod0 : evalHInftyDisc q₁ 0 * evalHInftyDisc q₂ 0 = 1 := by
    have hmul : (q₁ * q₂) * a = a := by rw [mul_comm q₁ q₂, mul_assoc, hq₁_eq, hq₂_eq]
    have hval := congrArg (fun x ↦ evalHInftyDisc x 0) hmul
    rw [evalHInftyDisc_mul_of_mem _ _ z0.property,
      evalHInftyDisc_mul_of_mem _ _ z0.property] at hval
    exact mul_right_cancel₀ (ha.evalHInftyDisc_ne_zero z0.property) (hval.trans (one_mul _).symm)
  have hq₁_0_ge : 1 ≤ ‖evalHInftyDisc q₁ 0‖ := by
    have h0 := congrArg Norm.norm hprod0; rw [norm_mul, norm_one] at h0
    have h2 : ‖evalHInftyDisc q₂ 0‖ ≤ 1 := (norm_evalHInftyDisc_le q₂ 0).trans hq₂_norm
    nlinarith [norm_nonneg (evalHInftyDisc q₁ 0)]
  have hq₁_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
        (differentiableOn_evalHInftyDisc q₁) z0.property
    fun w _ ↦ ((norm_evalHInftyDisc_le q₁ w).trans hq₁_norm).trans hq₁_0_ge
  have h0_eq := congrArg (fun x ↦ evalHInftyDisc x 0) hq₁_eq
  rw [evalHInftyDisc_mul_of_mem _ _ z0.property] at h0_eq
  have ha_real : evalHInftyDisc a 0 = ((evalHInftyDisc a 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha_pos.2])
  have ha₁_real : evalHInftyDisc a₁ 0 = ((evalHInftyDisc a₁ 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha₁_pos.2])
  have hq₁_0_val : evalHInftyDisc q₁ 0 = 1 := by
    have hdiv : evalHInftyDisc q₁ 0 =
        (((evalHInftyDisc a₁ 0).re / (evalHInftyDisc a 0).re : ℝ) : ℂ) := by
      rw [ha_real, ha₁_real] at h0_eq; push_cast
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr ha_pos.1.ne') (by simpa using h0_eq)
    have hn1 : ‖evalHInftyDisc q₁ 0‖ = 1 :=
      le_antisymm ((norm_evalHInftyDisc_le q₁ 0).trans hq₁_norm) hq₁_0_ge
    rw [hdiv, Complex.norm_of_nonneg (div_nonneg ha₁_pos.1.le ha_pos.1.le)] at hn1
    rw [hdiv, hn1, Complex.ofReal_one]
  have hq₁_one : q₁ = 1 := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    have hz := (hq₁_const z.property).trans hq₁_0_val
    rwa [evalHInftyDisc_def, bcfZeroExtend_of_mem q₁.val z.property] at hz
  rw [hq₁_one, one_mul] at hq₁_eq; exact hq₁_eq.symm

/-! ### 1. Outer Factor Cancellation and $H^\infty \subseteq H^p$ -/

section OuterCancellation

/-- If a product `u * v` in $H^\infty_b(B(0, 1))$ is outer, then the left factor `u` is outer. -/
theorem IsOuterElement.of_mul_left {u v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (huv : IsOuterElement (u * v)) : IsOuterElement u := by
  have hu_nz : ∀ z : ball (0 : ℂ) 1, u.val z ≠ 0 := fun z h0 ↦
    huv.apply_ne_zero z (by change u.val z * v.val z = 0; rw [h0, zero_mul])
  have hv_nz : ∀ z : ball (0 : ℂ) 1, v.val z ≠ 0 := fun z h0 ↦
    huv.apply_ne_zero z (by change u.val z * v.val z = 0; rw [h0, mul_zero])
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hu_ne : ∃ z ∈ ball (0 : ℂ) 1, evalHInftyDisc u z ≠ 0 :=
    ⟨0, z0.property, by
      rw [evalHInftyDisc_def, bcfZeroExtend_of_mem u.val z0.property]
      exact hu_nz z0⟩
  have hv_ne : ∃ z ∈ ball (0 : ℂ) 1, evalHInftyDisc v z ≠ 0 :=
    ⟨0, z0.property, by
      rw [evalHInftyDisc_def, bcfZeroExtend_of_mem v.val z0.property]
      exact hv_nz z0⟩
  have hu_sm : IsDiskSmirnov (evalHInftyDisc u) := IsDiskSmirnov.of_hInfty u
  have hv_sm : IsDiskSmirnov (evalHInftyDisc v) := IsDiskSmirnov.of_hInfty v
  have hu_ae_nz : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue u t ≠ 0 :=
    (hu_sm.ae_ne_zero hu_ne).mono fun _ h ↦ by rwa [← smirnovBoundaryValue_evalHInftyDisc]
  have hv_ae_nz : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0 :=
    (hv_sm.ae_ne_zero hv_ne).mono fun _ h ↦ by rwa [← smirnovBoundaryValue_evalHInftyDisc]
  have hu_log : Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue u t‖) volume :=
    (hu_sm.integrable_log_norm_smirnovBoundaryValue hu_ne).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [smirnovBoundaryValue_evalHInftyDisc])
  have hv_log : Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) volume :=
    (hv_sm.integrable_log_norm_smirnovBoundaryValue hv_ne).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [smirnovBoundaryValue_evalHInftyDisc])
  have hpk0 : ∀ s : UnitAddCircle, poissonKernel 0 0 (AddCircle.toCircle s : ℂ) = 1 := fun s ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_zero, Circle.norm_coe]; norm_num
  have hu_le : Real.log ‖u.val z0‖ ≤ ∫ s : UnitAddCircle, Real.log ‖radialBoundaryValue u s‖ := by
    have hbd := hu_sm.norm_apply_le_exp_integral_poissonKernel_log hu_ne z0.property
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem u.val z0.property] at hbd
    have hlog := Real.log_le_log (norm_pos_iff.mpr (hu_nz z0)) hbd
    rw [Real.log_exp] at hlog
    refine hlog.trans_eq (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
    change poissonKernel 0 0 (AddCircle.toCircle s : ℂ) *
      Real.log ‖smirnovBoundaryValue (evalHInftyDisc u) s‖ = _
    rw [hpk0 s, one_mul, smirnovBoundaryValue_evalHInftyDisc]
  have hv_le : Real.log ‖v.val z0‖ ≤ ∫ s : UnitAddCircle, Real.log ‖radialBoundaryValue v s‖ := by
    have hbd := hv_sm.norm_apply_le_exp_integral_poissonKernel_log hv_ne z0.property
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem v.val z0.property] at hbd
    have hlog := Real.log_le_log (norm_pos_iff.mpr (hv_nz z0)) hbd
    rw [Real.log_exp] at hlog
    refine hlog.trans_eq (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
    change poissonKernel 0 0 (AddCircle.toCircle s : ℂ) *
      Real.log ‖smirnovBoundaryValue (evalHInftyDisc v) s‖ = _
    rw [hpk0 s, one_mul, smirnovBoundaryValue_evalHInftyDisc]
  have huv_eq : Real.log ‖u.val z0‖ + Real.log ‖v.val z0‖ =
      (∫ s : UnitAddCircle, Real.log ‖radialBoundaryValue u s‖) +
        ∫ s : UnitAddCircle, Real.log ‖radialBoundaryValue v s‖ := by
    have h0 := (isOuterElement_iff.mp huv).2.2.2.2
    have hmul0 : (u * v).val z0 = u.val z0 * v.val z0 := rfl
    rw [hmul0, norm_mul, Real.log_mul (norm_pos_iff.mpr (hu_nz z0)).ne'
      (norm_pos_iff.mpr (hv_nz z0)).ne'] at h0
    rw [h0, ← integral_add hu_log hv_log]
    refine integral_congr_ae ?_
    filter_upwards [fatouRadialLimitProperty u, fatouRadialLimitProperty v, hu_ae_nz, hv_ae_nz]
      with s ⟨Lu, hLu⟩ ⟨Lv, hLv⟩ hsu hsv
    change Real.log ‖radialBoundaryValue (u * v) s‖ =
      Real.log ‖radialBoundaryValue u s‖ + Real.log ‖radialBoundaryValue v s‖
    rw [(hLu.mul hLv).radialBoundaryValue_eq, hLu.radialBoundaryValue_eq,
      hLv.radialBoundaryValue_eq, norm_mul,
      Real.log_mul (norm_pos_iff.mpr (by rwa [← hLu.radialBoundaryValue_eq])).ne'
        (norm_pos_iff.mpr (by rwa [← hLv.radialBoundaryValue_eq])).ne']
  exact isOuterElement_iff.mpr ⟨hu_nz, fatouRadialLimitProperty u, hu_ae_nz, hu_log, by linarith⟩

/-- If a product `u * v` in $H^\infty_b(B(0, 1))$ is outer, then the right factor `v` is outer. -/
theorem IsOuterElement.of_mul_right {u v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (huv : IsOuterElement (u * v)) : IsOuterElement v :=
  IsOuterElement.of_mul_left (mul_comm u v ▸ huv)

/-- Every bounded holomorphic function `evalHInftyDisc b` belongs to $H^p(\mathbb{D})$ for every
$p > 0$. -/
theorem memDiskHardySpace_evalHInftyDisc (b : HInftyBanachAlg (ball (0 : ℂ) 1)) {p : ℝ}
    (hp : 0 < p) : MemDiskHardySpace (evalHInftyDisc b) p :=
  ⟨differentiableOn_evalHInftyDisc b, hp, ‖b‖, norm_nonneg b, fun _ _ ↦
    diskIntegralMeanLp_le_of_norm_le_const hp (norm_nonneg b)
      fun _ _ ↦ norm_evalHInftyDisc_le b _⟩

end OuterCancellation

/-! ### 2. Bijection Between Pythagorean Pairs and the Smirnov Class $N^+(\mathbb{D})$ -/

section PythagoreanSmirnovBijection

/-- If $(a, b)$ is a Pythagorean pair, then $b / a \in N^+(\mathbb{D})$. -/
theorem IsPythagoreanPair.isDiskSmirnov_div {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : IsPythagoreanPair a b) :
    IsDiskSmirnov (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) :=
  isDiskSmirnov_iff.mpr ⟨b, a, (isPythagoreanPair_iff.mp hab).2.2.1, fun _ _ ↦ rfl⟩

/-- If $(a, b)$ is a Pythagorean pair, then $a^{-1} \in N^+(\mathbb{D})$. -/
theorem IsPythagoreanPair.isDiskSmirnov_inv {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : IsPythagoreanPair a b) :
    IsDiskSmirnov (fun z ↦ (evalHInftyDisc a z)⁻¹) :=
  isDiskSmirnov_iff.mpr ⟨1, a, (isPythagoreanPair_iff.mp hab).2.2.1, fun _ hz ↦ by
    rw [evalHInftyDisc_one_of_mem hz, one_div]⟩

/-- **Smirnov--Pythagorean Bijection.** Every $\varphi \in N^+(\mathbb{D})$ corresponds to a unique
Pythagorean pair $(a, b)$ satisfying $b(z) / a(z) = \varphi(z)$ for all $z \in B(0, 1)$. -/
theorem existsUnique_pythagoreanPair_of_isDiskSmirnov {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) :
    ∃! p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1),
      IsPythagoreanPair p.1 p.2 ∧
        ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc p.2 z / evalHInftyDisc p.1 z = φ z := by
  obtain ⟨ψ, χ, hχ, hφ_eq⟩ := isDiskSmirnov_iff.mp hφ
  let u : UnitAddCircle → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (1 + ‖smirnovBoundaryValue φ t‖ ^ 2)
  have hu_le0 : ∀ t, u t ≤ 0 := fun t ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [sq_nonneg ‖smirnovBoundaryValue φ t‖]))
  have hu_int : Integrable u volume := by
    let C : ℝ := Real.log (‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + 1)
    have hdom : Integrable (fun t : UnitAddCircle ↦
        (1 / 2 : ℝ) * (C - 2 * Real.log ‖radialBoundaryValue χ t‖)) volume :=
      ((integrable_const C).sub (hχ.2.2.2.1.const_mul 2)).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (((Real.measurable_log.comp_aemeasurable (aemeasurable_const.add
      (hφ.aestronglyMeasurable_smirnovBoundaryValue.norm.aemeasurable.pow_const 2))).const_mul
        (-(1 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [IsDiskSmirnov.smirnovBoundaryValue_eq_div hχ hφ_eq, hχ.2.2.1]
      with t hdiv hχt
    have hχ_pos : 0 < ‖radialBoundaryValue χ t‖ := norm_pos_iff.mpr hχt
    have hnum_pos : 0 < ‖radialBoundaryValue χ t‖ ^ 2 + ‖radialBoundaryValue ψ t‖ ^ 2 := by
      positivity
    have hnum_le : ‖radialBoundaryValue χ t‖ ^ 2 + ‖radialBoundaryValue ψ t‖ ^ 2 ≤
        ‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + 1 := by
      have h1 := norm_radialBoundaryValue_le_norm χ t
      have h2 := norm_radialBoundaryValue_le_norm ψ t
      nlinarith [norm_nonneg (radialBoundaryValue χ t), norm_nonneg (radialBoundaryValue ψ t)]
    have hrat_eq : 1 + ‖smirnovBoundaryValue φ t‖ ^ 2 =
        (‖radialBoundaryValue χ t‖ ^ 2 + ‖radialBoundaryValue ψ t‖ ^ 2) /
          ‖radialBoundaryValue χ t‖ ^ 2 := by
      rw [hdiv, norm_div, div_pow, one_add_div (pow_ne_zero 2 hχ_pos.ne')]
    have hlog_le : Real.log (1 + ‖smirnovBoundaryValue φ t‖ ^ 2) ≤
        C - 2 * Real.log ‖radialBoundaryValue χ t‖ := by
      rw [hrat_eq, Real.log_div hnum_pos.ne' (pow_ne_zero 2 hχ_pos.ne'), Real.log_pow,
        Nat.cast_ofNat]
      exact sub_le_sub_right (Real.log_le_log hnum_pos hnum_le) _
    rw [Real.norm_eq_abs, abs_of_nonpos (hu_le0 t)]
    dsimp only [u]; linarith
  obtain ⟨v, hv_norm, hv_bd, hv_out⟩ :=
    exists_outer_norm_le_and_ae_radialBoundaryValue_eq hu_int (M := 0) (Eventually.of_forall hu_le0)
  rw [Real.exp_zero] at hv_norm
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let v0 : ℂ := v.val z0
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr (hv_out.apply_ne_zero z0)
  let c : ℂ := starRingEnd ℂ v0 / (‖v0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hv0_pos.le,
      div_self hv0_pos.ne']
  let a : HInftyBanachAlg (ball (0 : ℂ) 1) := c • v
  have ha_norm : ‖a‖ ≤ 1 := by
    dsimp only [a]; rw [norm_smul, hc_norm, one_mul]; exact hv_norm
  have ha_out : IsOuterElement a := hv_out.smul_circle hc_norm
  have ha_0 : evalHInftyDisc a 0 = (‖v0‖ : ℂ) := by
    rw [evalHInftyDisc_smul, evalHInftyDisc_def, bcfZeroExtend_of_mem v.val z0.property]
    change (starRingEnd ℂ v0 / (‖v0‖ : ℂ)) * v0 = (‖v0‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hv0_pos.ne')]
  have ha_bd : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue a t‖ = Real.exp (u t) := by
    filter_upwards [hv_out.2.1, hv_bd] with t ⟨Lv, hLv⟩ hvt
    rw [(hLv.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
      ← hLv.radialBoundaryValue_eq, hvt]
  let bFun : ℂ → ℂ := fun z ↦ evalHInftyDisc a z * φ z
  have hbFun_sm : IsDiskSmirnov bFun := (IsDiskSmirnov.of_hInfty a).mul hφ
  have hbFun_bd_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      smirnovBoundaryValue bFun t = radialBoundaryValue a t * smirnovBoundaryValue φ t := by
    filter_upwards [fatouRadialLimitProperty a, hφ.ae_tendsto_smirnovBoundaryValue]
      with t ⟨La, hLa⟩ hφ_lim
    rw [← hLa.radialBoundaryValue_eq] at hLa
    have hlim_a : Tendsto (fun r : ℝ ↦ evalHInftyDisc a ((r : ℂ) * toC t))
        (𝓝[<] (1 : ℝ)) (𝓝 (radialBoundaryValue a t)) :=
      (hasRadialBoundaryLimitAt_iff.mp hLa).congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _; rw [evalHInftyDisc_def])
    exact smirnovBoundaryValue_eq_of_tendsto (hlim_a.mul hφ_lim)
  have hbFun_sq_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue a t‖ ^ 2 = (1 + ‖smirnovBoundaryValue φ t‖ ^ 2)⁻¹ := by
    filter_upwards [ha_bd] with t hat
    have h1 : 0 < 1 + ‖smirnovBoundaryValue φ t‖ ^ 2 := by positivity
    rw [hat, ← Real.exp_natCast_mul]
    have hexp : ((2 : ℕ) : ℝ) * u t = -Real.log (1 + ‖smirnovBoundaryValue φ t‖ ^ 2) := by
      dsimp only [u]; ring
    rw [hexp, Real.exp_neg, Real.exp_log h1]
  have hbFun_le1 : ∀ᵐ t : UnitAddCircle ∂volume, ‖smirnovBoundaryValue bFun t‖ ≤ 1 := by
    filter_upwards [hbFun_bd_ae, hbFun_sq_ae] with t hbd hsq
    have hsq_le : ‖smirnovBoundaryValue bFun t‖ ^ 2 ≤ 1 := by
      rw [hbd, norm_mul, mul_pow, hsq]
      exact (inv_mul_le_iff₀ (by positivity)).mpr
        (by linarith [sq_nonneg ‖smirnovBoundaryValue φ t‖])
    nlinarith [norm_nonneg (smirnovBoundaryValue bFun t)]
  have hb_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) bFun :=
    hbFun_sm.isBoundedHolomorphicOn_of_ae_norm_le zero_le_one hbFun_le1
  let b : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hb_hol
  have hb_norm : ‖b‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖b.val z‖ ≤ 1; rw [coe_toHInftyBanachAlg_apply]
    exact hbFun_sm.norm_apply_le_of_ae_norm_smirnovBoundaryValue_le zero_le_one hbFun_le1 z.property
  have hb_eval : ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc b z = evalHInftyDisc a z * φ z :=
    fun z hz ↦ by rw [evalHInftyDisc_def, bcfZeroExtend_of_mem b.val hz,
        coe_toHInftyBanachAlg_apply]
  have hb_bd_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue b t = smirnovBoundaryValue bFun t := by
    filter_upwards [fatouRadialLimitProperty b, hbFun_sm.ae_tendsto_smirnovBoundaryValue]
      with t ⟨Lb, hLb⟩ hb_lim
    have hlim_b : Tendsto (fun r : ℝ ↦ bFun ((r : ℂ) * toC t)) (𝓝[<] (1 : ℝ)) (𝓝 Lb) :=
      (hasRadialBoundaryLimitAt_iff.mp hLb).congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hw := mul_toCircle_mem_ball hr0.le hr1 t
        change bcfZeroExtend b.val ((r : ℂ) * toC t) = bFun ((r : ℂ) * toC t)
        rw [← evalHInftyDisc_def, hb_eval _ hw])
    rw [hLb.radialBoundaryValue_eq]; exact tendsto_nhds_unique hlim_b hb_lim
  have hab_pair : IsPythagoreanPair a b := by
    refine isPythagoreanPair_iff.mpr ⟨ha_norm, hb_norm, ha_out,
      by rw [ha_0, Complex.ofReal_re]; exact hv0_pos, by rw [ha_0, Complex.ofReal_im], ?_⟩
    filter_upwards [hb_bd_ae, hbFun_bd_ae, hbFun_sq_ae] with t hb_eq hbd hsq
    have h1 : 0 < 1 + ‖smirnovBoundaryValue φ t‖ ^ 2 := by positivity
    rw [hb_eq, hbd, norm_mul, mul_pow, hsq, ← mul_one_add, inv_mul_cancel₀ h1.ne']
  refine ⟨(a, b), ⟨hab_pair, fun z hz ↦ ?_⟩, fun ⟨a₁, b₁⟩ ⟨ha₁b₁, hdiv₁⟩ ↦ ?_⟩
  · rw [hb_eval z hz, mul_div_cancel_left₀ _ (ha_out.evalHInftyDisc_ne_zero hz)]
  · dsimp only at ha₁b₁ hdiv₁
    obtain ⟨_, _, ha₁_out, ha₁_re, ha₁_im, hpy₁⟩ := isPythagoreanPair_iff.mp ha₁b₁
    have hbd_div₁ : ∀ᵐ t : UnitAddCircle ∂volume,
        smirnovBoundaryValue φ t = radialBoundaryValue b₁ t / radialBoundaryValue a₁ t :=
      IsDiskSmirnov.smirnovBoundaryValue_eq_div ha₁_out fun z hz ↦ (hdiv₁ z hz).symm
    have ha₁_norm_ae : ∀ᵐ t : UnitAddCircle ∂volume,
        ‖radialBoundaryValue a₁ t‖ = ‖radialBoundaryValue a t‖ := by
      filter_upwards [hbd_div₁, ha₁_out.2.2.1, hpy₁, hbFun_sq_ae]
        with t hdivt ha₁t hpyt hsqt
      have ha₁_pos : 0 < ‖radialBoundaryValue a₁ t‖ := norm_pos_iff.mpr ha₁t
      have h1 : ‖radialBoundaryValue a₁ t‖ ^ 2 * (1 + ‖smirnovBoundaryValue φ t‖ ^ 2) = 1 := by
        rw [hdivt, norm_div, div_pow, mul_one_add,
          mul_div_cancel₀ _ (pow_ne_zero 2 ha₁_pos.ne'), hpyt]
      have hsq_eq : ‖radialBoundaryValue a₁ t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 := by
        rw [hsqt]; exact eq_inv_of_mul_eq_one_left h1
      nlinarith [norm_nonneg (radialBoundaryValue a₁ t), norm_nonneg (radialBoundaryValue a t)]
    have ha₁_eq : a₁ = a := eq_of_isOuterElement_ae_norm_eq ha_out ha₁_out
      ⟨by rw [ha_0, Complex.ofReal_re]; exact hv0_pos, by rw [ha_0, Complex.ofReal_im]⟩
      ⟨ha₁_re, ha₁_im⟩ ha₁_norm_ae
    have hb₁_eq : b₁ = b := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
      have hz1 : evalHInftyDisc b₁ z.val = evalHInftyDisc b z.val := by
        calc evalHInftyDisc b₁ z.val
            = (evalHInftyDisc b₁ z.val / evalHInftyDisc a z.val) * evalHInftyDisc a z.val :=
              (div_mul_cancel₀ _ (ha_out.evalHInftyDisc_ne_zero z.property)).symm
          _ = φ z.val * evalHInftyDisc a z.val := by rw [← ha₁_eq, hdiv₁ z.val z.property]
          _ = evalHInftyDisc b z.val := by rw [hb_eval z.val z.property, mul_comm]
      simpa only [evalHInftyDisc_def, bcfZeroExtend_of_mem _ z.property] using hz1
    exact Prod.ext ha₁_eq hb₁_eq

end PythagoreanSmirnovBijection

/-! ### 3. Boundary Defect Integrability Criteria and Outer Quotient Helpers -/

section DefectHardyAndTruncation

/-- For a Pythagorean pair $(a, b)$ and $0 < p < \infty$, $a^{-1} \in H^p(\mathbb{D})$ if and
only if $(1 - \|b^*\|^2)^{-p/2} \in L^1(\mathbb{T})$. -/
theorem IsPythagoreanPair.memDiskHardySpace_inv_iff_defect_integrable
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {p : ℝ} (hp : 0 < p) :
    MemDiskHardySpace (fun z ↦ (evalHInftyDisc a z)⁻¹) p ↔
      Integrable (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2)))
        volume := by
  have ha_out := (isPythagoreanPair_iff.mp hab).2.2.1
  have hpy := (isPythagoreanPair_iff.mp hab).2.2.2.2.2
  rw [hab.isDiskSmirnov_inv.memDiskHardySpace_iff_integrable_rpow hp]
  refine integrable_congr ?_
  have hdiv := IsDiskSmirnov.smirnovBoundaryValue_eq_div ha_out
    (ψ := 1) (φ := fun z ↦ (evalHInftyDisc a z)⁻¹)
    (fun _ hz ↦ by rw [evalHInftyDisc_one_of_mem hz, one_div])
  filter_upwards [hdiv, ha_out.2.2.1, hpy] with t hdivt ha_nz hpyt
  have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
  have hsq : ‖radialBoundaryValue a t‖ ^ 2 = 1 - ‖radialBoundaryValue b t‖ ^ 2 := by linarith
  change ‖smirnovBoundaryValue (fun z ↦ (evalHInftyDisc a z)⁻¹) t‖ ^ p =
    (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2))
  rw [hdivt, radialBoundaryValue_one, one_div, norm_inv, ← Real.rpow_neg_one,
    ← Real.rpow_mul ha_pos.le, show (-1 : ℝ) * p = (2 : ℝ) * (-(p / 2)) by ring,
    Real.rpow_mul ha_pos.le, Real.rpow_two, hsq]

/-- For a Pythagorean pair $(a, b)$ and $0 < p < \infty$, the Smirnov quotient
$b / a$ belongs to $H^p(\mathbb{D})$ if and only if
$(1 - \|b^*\|^2)^{-p/2} \in L^1(\mathbb{T})$. -/
theorem memDiskHardySpace_smirnov_iff_defect_integrable
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {p : ℝ} (hp : 0 < p) :
    MemDiskHardySpace (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) p ↔
      Integrable (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2)))
        volume := by
  let φ : ℂ → ℂ := fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z
  have hφ : IsDiskSmirnov φ := hab.isDiskSmirnov_div
  have ha_out := (isPythagoreanPair_iff.mp hab).2.2.1
  have hb_norm := (isPythagoreanPair_iff.mp hab).2.1
  have hpy := (isPythagoreanPair_iff.mp hab).2.2.2.2.2
  have hdiv := IsDiskSmirnov.smirnovBoundaryValue_eq_div ha_out (ψ := b) (φ := φ) (fun _ _ ↦ rfl)
  rw [hφ.memDiskHardySpace_iff_integrable_rpow hp]
  constructor
  · intro hint
    have hmeas : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2))) volume :=
      ((aemeasurable_const.sub
        ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const
          2)).pow_const (-(p / 2))).aestronglyMeasurable
    refine ((integrable_const (1 : ℝ)).add hint).const_mul (2 ^ (p / 2)) |>.mono' hmeas ?_
    filter_upwards [hdiv, ha_out.2.2.1, hpy] with t hdivt ha_nz hpyt
    have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
    have hdef_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
      rw [show 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 by linarith]
      exact pow_pos ha_pos 2
    let x : ℝ := ‖smirnovBoundaryValue φ t‖
    have hx_eq : x = ‖radialBoundaryValue b t‖ / ‖radialBoundaryValue a t‖ := by
      dsimp only [x]; rw [hdivt, norm_div]
    have hinv_eq : (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2)) = (1 + x ^ 2) ^ (p / 2) := by
      have hid : (1 - ‖radialBoundaryValue b t‖ ^ 2)⁻¹ = 1 + x ^ 2 := by
        rw [show 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 by linarith,
          hx_eq, div_pow, one_add_div (pow_ne_zero 2 ha_pos.ne'), hpyt, one_div]
      rw [Real.rpow_neg hdef_pos.le, ← Real.inv_rpow hdef_pos.le, hid]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hdef_pos.le _), hinv_eq]
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : (1 + x ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by nlinarith [sq_nonneg x, norm_nonneg (smirnovBoundaryValue φ t)]) (by positivity)
      have h2 : 1 ≤ 1 + x ^ p := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)
      calc (1 + x ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2) * 1 := by linarith
        _ ≤ 2 ^ (p / 2) * (1 + x ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)
    · have hx_pos : 0 < x := by linarith
      have h1 : (1 + x ^ 2) ^ (p / 2) ≤ (2 * x ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have h2 : (2 * x ^ 2) ^ (p / 2) = 2 ^ (p / 2) * x ^ p := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg x), ← Real.rpow_two x,
          ← Real.rpow_mul hx_pos.le, show (2 : ℝ) * (p / 2) = p by ring]
      have h3 : x ^ p ≤ 1 + x ^ p := le_add_of_nonneg_left zero_le_one
      calc (1 + x ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2) * x ^ p := h1.trans_eq h2
        _ ≤ 2 ^ (p / 2) * (1 + x ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)
  · intro hint
    have hmeas : AEStronglyMeasurable (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p)
        volume :=
      ((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
        hφ.aestronglyMeasurable_smirnovBoundaryValue
    refine hint.mono' hmeas ?_
    filter_upwards [hdiv, ha_out.2.2.1, hpy] with t hdivt ha_nz hpyt
    have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
    have hb_le1 : ‖radialBoundaryValue b t‖ ≤ 1 :=
      (norm_radialBoundaryValue_le_norm b t).trans hb_norm
    have hle_inv : ‖smirnovBoundaryValue φ t‖ ≤ ‖radialBoundaryValue a t‖⁻¹ := by
      rw [hdivt, norm_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ha_pos.le) hb_le1
    have hpow : ‖smirnovBoundaryValue φ t‖ ^ p ≤ (‖radialBoundaryValue a t‖⁻¹) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hle_inv hp.le
    have hid : (‖radialBoundaryValue a t‖⁻¹) ^ p =
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p / 2)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul ha_pos.le,
        show (-1 : ℝ) * p = (2 : ℝ) * (-(p / 2)) by ring, Real.rpow_mul ha_pos.le,
        Real.rpow_two, show ‖radialBoundaryValue a t‖ ^ 2 = 1 - ‖radialBoundaryValue b t‖ ^ 2 by
          linarith]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hpow.trans_eq hid

/-- Corollary at $p = 1$: for a Pythagorean pair $(a, b)$, $b / a \in H^1(\mathbb{D})$ if and
only if $(1 - \|b^*\|^2)^{-1/2} \in L^1(\mathbb{T})$. -/
theorem memDiskHardySpace_smirnov_one_iff_defect_integrable
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b) :
    MemDiskHardySpace (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) 1 ↔
      Integrable (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)))
        volume :=
  memDiskHardySpace_smirnov_iff_defect_integrable hab zero_lt_one

/-- Unified Hardy-space membership $H^p(\mathbb{D})$ for $p \in \mathbb{R}_{\ge 0}^\infty$:
bounded holomorphic functions on $B(0, 1)$ at $p = \infty$ and `MemDiskHardySpace f p.toReal` for
$p < \infty$. -/
def MemDiskHardy (f : ℂ → ℂ) (p : ℝ≥0∞) : Prop :=
  if p = ∞ then IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f else MemDiskHardySpace f p.toReal

theorem memDiskHardy_def (f : ℂ → ℂ) (p : ℝ≥0∞) :
    MemDiskHardy f p ↔
      if p = ∞ then IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f else MemDiskHardySpace f p.toReal :=
  Iff.rfl

@[simp]
theorem memDiskHardy_top (f : ℂ → ℂ) :
    MemDiskHardy f ∞ ↔ IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f := by
  simp [MemDiskHardy]

theorem memDiskHardy_of_ne_top (f : ℂ → ℂ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemDiskHardy f p ↔ MemDiskHardySpace f p.toReal := by
  simp [MemDiskHardy, hp]

@[simp]
theorem memDiskHardy_ofReal (f : ℂ → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    MemDiskHardy f (ENNReal.ofReal p) ↔ MemDiskHardySpace f p := by
  rw [memDiskHardy_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp]

@[simp]
theorem memDiskHardy_coe_nnreal (f : ℂ → ℂ) (p : ℝ≥0) :
    MemDiskHardy f (p : ℝ≥0∞) ↔ MemDiskHardySpace f (p : ℝ) := by
  rw [memDiskHardy_of_ne_top _ ENNReal.coe_ne_top, ENNReal.coe_toReal]

private lemma ae_norm_smirnovBoundaryValue_le_of_isBoundedHolomorphicOn {φ : ℂ → ℂ}
    (hφ : IsDiskSmirnov φ) (hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t : UnitAddCircle ∂volume, ‖smirnovBoundaryValue φ t‖ ≤ M := by
  obtain ⟨_, M, hM, hbd⟩ := isBoundedHolomorphicOn_iff.mp hhol
  refine ⟨M, hM, hφ.ae_tendsto_smirnovBoundaryValue.mono fun t ht ↦ ?_⟩
  refine le_of_tendsto (tendsto_norm.comp ht) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact hbd _ (mul_toCircle_mem_ball hr.1.le hr.2 t)

private lemma ae_defect_aestronglyMeasurable (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) volume :=
  ((aemeasurable_const.sub
    ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const
      2)).pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable

private lemma defect_memLp_top_iff_ae_le {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1) :
    MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∞
        volume ↔
      ∃ M : ℝ, ∀ᵐ t : UnitAddCircle ∂volume,
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ M := by
  let g : UnitAddCircle → ℝ := fun t ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hg_meas : AEStronglyMeasurable g volume := ae_defect_aestronglyMeasurable b
  have hg_nn : ∀ t : UnitAddCircle, 0 ≤ g t := fun t ↦ by
    have hbt : ‖radialBoundaryValue b t‖ ≤ 1 := (norm_radialBoundaryValue_le_norm b t).trans hb
    exact Real.rpow_nonneg (by nlinarith [norm_nonneg (radialBoundaryValue b t)]) _
  constructor
  · intro hmem
    have hlt : eLpNormEssSup g volume < ∞ := by
      rw [← eLpNorm_exponent_top hg_meas]
      exact hmem.eLpNorm_lt_top
    obtain ⟨M, hM⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    refine ⟨(M : ℝ), (eventually_map.mp hM).mono fun t ht ↦ ?_⟩
    change g t ≤ (M : ℝ)
    rw [← Real.norm_of_nonneg (hg_nn t), ← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr ht
  · rintro ⟨M, hM⟩
    exact memLp_top_of_bound hg_meas M (hM.mono fun t ht ↦ by
      change ‖g t‖ ≤ M
      rwa [Real.norm_of_nonneg (hg_nn t)])

/-- For a Pythagorean pair $(a, b)$, $a^{-1} \in H^\infty(\mathbb{D})$ if and only if
$(1 - \|b^*\|^2)^{-1/2}$ is essentially bounded on $\mathbb{T}$. -/
theorem IsPythagoreanPair.isBoundedHolomorphicOn_inv_iff_defect_ae_le
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ (evalHInftyDisc a z)⁻¹) ↔
      ∃ M : ℝ, ∀ᵐ t : UnitAddCircle ∂volume,
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have ha_out := (isPythagoreanPair_iff.mp hab).2.2.1
  have hpy := (isPythagoreanPair_iff.mp hab).2.2.2.2.2
  have hsm : IsDiskSmirnov (fun z ↦ (evalHInftyDisc a z)⁻¹) := hab.isDiskSmirnov_inv
  have hdiv := IsDiskSmirnov.smirnovBoundaryValue_eq_div ha_out
    (ψ := 1) (φ := fun z ↦ (evalHInftyDisc a z)⁻¹)
    (fun _ hz ↦ by rw [evalHInftyDisc_one_of_mem hz, one_div])
  have hae_eq : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖smirnovBoundaryValue (fun z ↦ (evalHInftyDisc a z)⁻¹) t‖ =
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hdiv, ha_out.2.2.1, hpy] with t hdivt ha_nz hpyt
    have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
    have hsq : ‖radialBoundaryValue a t‖ ^ 2 = 1 - ‖radialBoundaryValue b t‖ ^ 2 := by linarith
    change ‖smirnovBoundaryValue (fun z ↦ (evalHInftyDisc a z)⁻¹) t‖ = _
    rw [hdivt, radialBoundaryValue_one, one_div, norm_inv, ← Real.rpow_neg_one,
      show (-1 : ℝ) = (2 : ℝ) * (-(1 / 2 : ℝ)) by norm_num, Real.rpow_mul ha_pos.le,
      Real.rpow_two, hsq]
  constructor
  · intro hhol
    obtain ⟨M, _, hbd⟩ := ae_norm_smirnovBoundaryValue_le_of_isBoundedHolomorphicOn hsm hhol
    exact ⟨M, by filter_upwards [hae_eq, hbd] with t heq ht; rw [← heq]; exact ht⟩
  · rintro ⟨M, hM⟩
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    refine hsm.isBoundedHolomorphicOn_of_ae_norm_le hM0 ?_
    filter_upwards [hae_eq, hM] with t heq ht
    rw [heq]; exact ht.trans (le_max_left M 0)

/-- For a Pythagorean pair $(a, b)$, $a^{-1} \in H^\infty(\mathbb{D})$ if and only if
$(1 - \|b^*\|^2)^{-1/2} \in L^\infty(\mathbb{T})$. -/
theorem IsPythagoreanPair.isBoundedHolomorphicOn_inv_iff_defect_memLp_top
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ (evalHInftyDisc a z)⁻¹) ↔
      MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∞
        volume :=
  hab.isBoundedHolomorphicOn_inv_iff_defect_ae_le.trans
    (defect_memLp_top_iff_ae_le (isPythagoreanPair_iff.mp hab).2.1).symm

/-- For a Pythagorean pair $(a, b)$, the Smirnov quotient $b / a \in H^\infty(\mathbb{D})$ if and
only if $(1 - \|b^*\|^2)^{-1/2}$ is essentially bounded on $\mathbb{T}$. -/
theorem isBoundedHolomorphicOn_smirnov_iff_defect_ae_le
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
        (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) ↔
      ∃ M : ℝ, ∀ᵐ t : UnitAddCircle ∂volume,
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ M := by
  let φ : ℂ → ℂ := fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z
  have hsm : IsDiskSmirnov φ := hab.isDiskSmirnov_div
  have ha_out := (isPythagoreanPair_iff.mp hab).2.2.1
  have hb_norm := (isPythagoreanPair_iff.mp hab).2.1
  have hpy := (isPythagoreanPair_iff.mp hab).2.2.2.2.2
  have hdiv := IsDiskSmirnov.smirnovBoundaryValue_eq_div ha_out (ψ := b) (φ := φ) (fun _ _ ↦ rfl)
  constructor
  · intro hhol
    obtain ⟨M, hM0, hbd⟩ := ae_norm_smirnovBoundaryValue_le_of_isBoundedHolomorphicOn hsm hhol
    refine ⟨Real.sqrt (1 + M ^ 2), ?_⟩
    filter_upwards [hdiv, ha_out.2.2.1, hpy, hbd] with t hdivt ha_nz hpyt hφt
    have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
    have hdef_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
      rw [show 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 by linarith]
      exact pow_pos ha_pos 2
    have hinv_eq : (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt (1 + ‖smirnovBoundaryValue φ t‖ ^ 2) := by
      have hid : (1 - ‖radialBoundaryValue b t‖ ^ 2)⁻¹ = 1 + ‖smirnovBoundaryValue φ t‖ ^ 2 := by
        rw [show 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 by linarith,
          hdivt, norm_div, div_pow, one_add_div (pow_ne_zero 2 ha_pos.ne'), hpyt, one_div]
      rw [Real.rpow_neg hdef_pos.le, ← Real.inv_rpow hdef_pos.le, hid, Real.sqrt_eq_rpow]
    rw [hinv_eq]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (smirnovBoundaryValue φ t)])
  · rintro ⟨M, hM⟩
    refine hsm.isBoundedHolomorphicOn_of_ae_norm_le (le_max_right M 0) ?_
    filter_upwards [hdiv, ha_out.2.2.1, hpy, hM] with t hdivt ha_nz hpyt ht
    have ha_pos : 0 < ‖radialBoundaryValue a t‖ := norm_pos_iff.mpr ha_nz
    have hsq : ‖radialBoundaryValue a t‖ ^ 2 = 1 - ‖radialBoundaryValue b t‖ ^ 2 := by linarith
    have hb_le1 : ‖radialBoundaryValue b t‖ ≤ 1 :=
      (norm_radialBoundaryValue_le_norm b t).trans hb_norm
    have hinv_eq : ‖radialBoundaryValue a t‖⁻¹ =
        (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, show (-1 : ℝ) = (2 : ℝ) * (-(1 / 2 : ℝ)) by norm_num,
        Real.rpow_mul ha_pos.le, Real.rpow_two, hsq]
    have hle : ‖smirnovBoundaryValue φ t‖ ≤ ‖radialBoundaryValue a t‖⁻¹ := by
      rw [hdivt, norm_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ha_pos.le) hb_le1
    exact hle.trans (hinv_eq ▸ ht.trans (le_max_left M 0))

/-- For a Pythagorean pair $(a, b)$, the Smirnov quotient $b / a \in H^\infty(\mathbb{D})$ if and
only if $(1 - \|b^*\|^2)^{-1/2} \in L^\infty(\mathbb{T})$. -/
theorem isBoundedHolomorphicOn_smirnov_iff_defect_memLp_top
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
        (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) ↔
      MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∞
        volume :=
  (isBoundedHolomorphicOn_smirnov_iff_defect_ae_le hab).trans
    (defect_memLp_top_iff_ae_le (isPythagoreanPair_iff.mp hab).2.1).symm

private lemma defect_memLp_iff_integrable_of_ne_zero_ne_top
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) p
        volume ↔
      Integrable
        (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(p.toReal / 2)))
        volume := by
  let g : UnitAddCircle → ℝ := fun t ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hg_meas : AEStronglyMeasurable g volume := ae_defect_aestronglyMeasurable b
  have hb_norm := (isPythagoreanPair_iff.mp hab).2.1
  have hg_nn : ∀ t : UnitAddCircle, 0 ≤ g t := fun t ↦ by
    have hbt : ‖radialBoundaryValue b t‖ ≤ 1 := (norm_radialBoundaryValue_le_norm b t).trans hb_norm
    exact Real.rpow_nonneg (by nlinarith [norm_nonneg (radialBoundaryValue b t)]) _
  rw [← integrable_norm_rpow_iff hg_meas hp0 hp_top]
  refine integrable_congr ?_
  have ha_out := (isPythagoreanPair_iff.mp hab).2.2.1
  have hpy := (isPythagoreanPair_iff.mp hab).2.2.2.2.2
  filter_upwards [ha_out.2.2.1, hpy] with t ha_nz hpyt
  have hdef_nonneg : 0 ≤ 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
    rw [show 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 by linarith]
    exact sq_nonneg _
  dsimp only [g]
  rw [Real.norm_of_nonneg (hg_nn t), ← Real.rpow_mul hdef_nonneg]
  congr 1; ring

/-- Unified $0 < p \le \infty$ boundary defect criterion for $a^{-1}$: for a Pythagorean pair
$(a, b)$ and $p \in (0, \infty]$, $a^{-1} \in H^p(\mathbb{D})$ if and only if
$(1 - \|b^*\|^2)^{-1/2} \in L^p(\mathbb{T})$. -/
theorem IsPythagoreanPair.memDiskHardy_inv_iff_defect_memLp
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {p : ℝ≥0∞} (hp : 0 < p) :
    MemDiskHardy (fun z ↦ (evalHInftyDisc a z)⁻¹) p ↔
      MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) p
        volume := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memDiskHardy_top]
    exact hab.isBoundedHolomorphicOn_inv_iff_defect_memLp_top
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [memDiskHardy_of_ne_top _ hp_top,
      hab.memDiskHardySpace_inv_iff_defect_integrable hp_pos,
      ← defect_memLp_iff_integrable_of_ne_zero_ne_top hab hp.ne' hp_top]

/-- Unified $0 < p \le \infty$ boundary defect criterion for $\phi = b / a$: for a Pythagorean pair
$(a, b)$ and $p \in (0, \infty]$, $b / a \in H^p(\mathbb{D})$ if and only if
$(1 - \|b^*\|^2)^{-1/2} \in L^p(\mathbb{T})$. -/
theorem memDiskHardy_smirnov_iff_defect_memLp
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {p : ℝ≥0∞} (hp : 0 < p) :
    MemDiskHardy (fun z ↦ evalHInftyDisc b z / evalHInftyDisc a z) p ↔
      MemLp (fun t : UnitAddCircle ↦ (1 - ‖radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) p
        volume := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memDiskHardy_top]
    exact isBoundedHolomorphicOn_smirnov_iff_defect_memLp_top hab
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [memDiskHardy_of_ne_top _ hp_top,
      memDiskHardySpace_smirnov_iff_defect_integrable hab hp_pos,
      ← defect_memLp_iff_integrable_of_ne_zero_ne_top hab hp.ne' hp_top]

/-- If $a \in H^\infty_b(B(0, 1))$ is outer with $\|a^*(t)\| \ge \eta > 0$ almost everywhere on
$\mathbb{T}$, and $\varphi \in N^+(\mathbb{D}) \cap H^p(\mathbb{D})$, then
$\varphi / a \in H^p(\mathbb{D})$. -/
theorem IsOuterElement.memDiskHardySpace_div_of_ae_le_norm
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha : IsOuterElement a)
    {η : ℝ} (hη : 0 < η) (hlow : ∀ᵐ t : UnitAddCircle ∂volume, η ≤ ‖radialBoundaryValue a t‖)
    {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) {p : ℝ} (hHp : MemDiskHardySpace φ p) :
    MemDiskHardySpace (fun z ↦ φ z / evalHInftyDisc a z) p := by
  have hp : 0 < p := hHp.pos
  have hdiv_sm : IsDiskSmirnov (fun z ↦ φ z / evalHInftyDisc a z) := hφ.div_outer ha
  have hint_φ := (hφ.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace hHp).1
  have hdiv_bd : ∀ᵐ t : UnitAddCircle ∂volume,
      smirnovBoundaryValue (fun z ↦ φ z / evalHInftyDisc a z) t =
        smirnovBoundaryValue φ t / radialBoundaryValue a t := by
    filter_upwards [hφ.ae_tendsto_smirnovBoundaryValue, fatouRadialLimitProperty a, ha.2.2.1]
      with t hφ_lim ⟨La, hLa⟩ ha_nz
    rw [← hLa.radialBoundaryValue_eq] at hLa
    have hlim_a : Tendsto (fun r : ℝ ↦ evalHInftyDisc a ((r : ℂ) * toC t))
        (𝓝[<] (1 : ℝ)) (𝓝 (radialBoundaryValue a t)) :=
      (hasRadialBoundaryLimitAt_iff.mp hLa).congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _; rw [evalHInftyDisc_def])
    exact smirnovBoundaryValue_eq_of_tendsto (hφ_lim.div hlim_a ha_nz)
  have hint_div : Integrable (fun t : UnitAddCircle ↦
      ‖smirnovBoundaryValue (fun z ↦ φ z / evalHInftyDisc a z) t‖ ^ p) volume := by
    refine (hint_φ.const_mul (η ^ (-p))).mono'
      (((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
        hdiv_sm.aestronglyMeasurable_smirnovBoundaryValue) ?_
    filter_upwards [hdiv_bd, hlow] with t hbd hle
    have hdiv_le : ‖smirnovBoundaryValue (fun z ↦ φ z / evalHInftyDisc a z) t‖ ≤
        η⁻¹ * ‖smirnovBoundaryValue φ t‖ := by
      rw [hbd, norm_div, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hη.trans_le hle) hη).mpr hle)
        (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    calc ‖smirnovBoundaryValue (fun z ↦ φ z / evalHInftyDisc a z) t‖ ^ p
        ≤ (η⁻¹ * ‖smirnovBoundaryValue φ t‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hdiv_le hp.le
      _ = η ^ (-p) * ‖smirnovBoundaryValue φ t‖ ^ p := by
          rw [Real.mul_rpow (inv_nonneg.mpr hη.le) (norm_nonneg _), Real.rpow_neg hη.le,
            Real.inv_rpow hη.le]
  exact (hdiv_sm.memDiskHardySpace_of_integrable_rpow hp hint_div).1

/-- For a Pythagorean pair $(a, b)$ whose outer mate satisfies $\|a^*(t)\| \ge \eta > 0$ almost
everywhere on $\mathbb{T}$, $\varphi / a \in H^p(\mathbb{D})$ whenever
$\varphi \in N^+(\mathbb{D}) \cap H^p(\mathbb{D})$. -/
theorem IsPythagoreanPair.memDiskHardySpace_div_of_ae_le_norm
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : IsPythagoreanPair a b)
    {η : ℝ} (hη : 0 < η) (hlow : ∀ᵐ t : UnitAddCircle ∂volume, η ≤ ‖radialBoundaryValue a t‖)
    {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) {p : ℝ} (hHp : MemDiskHardySpace φ p) :
    MemDiskHardySpace (fun z ↦ φ z / evalHInftyDisc a z) p :=
  (isPythagoreanPair_iff.mp hab).2.2.1.memDiskHardySpace_div_of_ae_le_norm hη hlow hφ hHp

/-- For every $v \in H^\infty_b(B(0, 1))$ and $\varepsilon > 0$, there exists an outer unit
$u \in H^\infty_b(B(0, 1))$ with $\|u\| \le \max(\|v\|, \varepsilon)$ and
$\|u^*(t)\| = \max(\|v^*(t)\|, \varepsilon)$ almost everywhere on $\mathbb{T}$. -/
theorem exists_isUnit_isOuterElement_ae_norm_eq_max
    (v : HInftyBanachAlg (ball (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsUnit u ∧ IsOuterElement u ∧ ‖u‖ ≤ max ‖v‖ ε ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        ‖radialBoundaryValue u t‖ = max ‖radialBoundaryValue v t‖ ε) := by
  let M : ℝ := max ‖v‖ ε
  have hM_pos : 0 < M := hε.trans_le (le_max_right _ _)
  let g : UnitAddCircle → ℝ := fun t ↦ Real.log (max ‖radialBoundaryValue v t‖ ε)
  have hg_le : ∀ t : UnitAddCircle, g t ≤ Real.log M := fun t ↦
    Real.log_le_log (hε.trans_le (le_max_right _ _))
      (max_le ((norm_radialBoundaryValue_le_norm v t).trans (le_max_left _ _)) (le_max_right _ _))
  have hg_ge : ∀ t : UnitAddCircle, Real.log ε ≤ g t := fun t ↦
    Real.log_le_log hε (le_max_right _ _)
  have hg_int : Integrable g volume := by
    refine (integrable_const (max |Real.log ε| |Real.log M|)).mono'
      ((Real.measurable_log.comp_aemeasurable
        ((integrable_radialBoundaryValue_hInfty v).aestronglyMeasurable.norm.aemeasurable.max
          aemeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hg_ge t)),
      (hg_le t).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  obtain ⟨u, hu_norm, hu_bd, hu_out⟩ := exists_outer_norm_le_and_ae_radialBoundaryValue_eq hg_int
    (M := Real.log M) (Eventually.of_forall hg_le)
  rw [Real.exp_log hM_pos] at hu_norm
  have hu_eq : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue u t‖ = max ‖radialBoundaryValue v t‖ ε :=
    hu_bd.mono fun t ht ↦ by
      rw [ht]; dsimp only [g]; exact Real.exp_log (hε.trans_le (le_max_right _ _))
  have hu_unit : IsUnit u := isUnit_of_isOuterElement_of_ae_le_norm hu_out hε
    (hu_eq.mono fun t ht ↦ ht.symm ▸ le_max_right _ _)
  exact ⟨u, hu_unit, hu_out, hu_norm, hu_eq⟩

end DefectHardyAndTruncation

end Complex
