/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Prox-Regular Proximal Mappings, Envelope Regularity, and Gradient Clarke Jacobians

Variational theory of quadratic proximal operators and Moreau envelopes of prox-regular and
prox-bounded potentials, together with gradient Clarke Jacobian symmetry and right-diffeomorphism
chain rules:

1. **Uniform global quadratic minorant characterization**:
   `VariationalAnalysis.isProxRegularAt_iff_uniform_minorant` characterizes prox-regularity at
   `xBar` for proper, lower semicontinuous, quadratically prox-bounded potentials by a uniform
   strict global quadratic minorant near `xBar` and near bounded subsets of
   `innerLimitingSubdiff h xBar`.
2. **Local single-valuedness, Lipschitz continuity, and monotonicity of `highOrderProxOp`**:
   `VariationalAnalysis.proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant`,
   `VariationalAnalysis.exists_proxOp_singleValued_lipschitz_monotone_of_isProxRegularAt`, and
   `VariationalAnalysis.proxOp_singleValued_lipschitz_monotone_of_proxRegular_modulus_lt`.
3. **Strict and continuous differentiability of the quadratic Moreau envelope**:
   `VariationalAnalysis.hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued`,
   `VariationalAnalysis.hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued`, and
   `VariationalAnalysis.contDiffAt_one_toReal_highOrderMoreauEnv_of_singleValued`.
4. **Clarke Jacobian symmetry and right-diffeomorphism chain rule**:
   `VariationalAnalysis.adjoint_eq_self_of_mem_clarkeJacobian_gradient` and
   `VariationalAnalysis.clarkeJacobian_comp_eq_of_hasStrictFDerivAt_right`.
5. **Positive and sharpness witnesses**: `|·|` at `0` (nontrivial subdifferential with locally
   constant single-valued proximal map) and `-√|·|` at `0` (vacuously prox-regular with empty
   limiting subdifferential and non-subsingleton proximal set for every `γ > 0`).

## Main declarations

- `VariationalAnalysis.isProxRegularAt_iff_uniform_minorant`.
- `VariationalAnalysis.proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant`,
  `VariationalAnalysis.exists_proxOp_singleValued_lipschitz_monotone_of_isProxRegularAt`,
  `VariationalAnalysis.proxOp_singleValued_lipschitz_monotone_of_proxRegular_modulus_lt`.
- `VariationalAnalysis.hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued`,
  `VariationalAnalysis.hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued`,
  `VariationalAnalysis.contDiffAt_one_toReal_highOrderMoreauEnv_of_singleValued`.
- `VariationalAnalysis.adjoint_eq_self_of_mem_clarkeJacobian_gradient`,
  `VariationalAnalysis.clarkeJacobian_comp_eq_of_hasStrictFDerivAt_right`.
- `VariationalAnalysis.exists_nontrivial_proxOp_singleValued_abs_zero`,
  `VariationalAnalysis.neg_sqrt_abs_innerLimitingSubdiff_empty`,
  `VariationalAnalysis.neg_sqrt_abs_isProxRegularAt_zero`,
  `VariationalAnalysis.neg_sqrt_abs_not_subsingleton_highOrderProxOp`,
  `VariationalAnalysis.exists_nontrivial_proxRegularAt_empty_subdiff_non_singleValued`.

## Source clarifications

None.

## References

* Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, Xiaoqi Yang, *A Globalized Semismooth Newton
  Method for Prox-regular Optimization Problems*, arXiv:2509.05765 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Uniform Global Quadratic Minorant Characterization -/

section UniformMinorant

private lemma exists_quadratic_lower_bound_of_pos_threshold {E : Type*} [SeminormedAddCommGroup E]
    {h : E → EReal} (hthresh : 0 < highOrderProxThreshold h 2) :
    ∃ γ' > (0 : ℝ), ENNReal.ofReal γ' ≤ highOrderProxThreshold h 2 ∧
      ∃ (x₁ : E) (ℓ : ℝ),
        ∀ z : E, (ℓ : EReal) ≤ h z + ((‖x₁ - z‖ ^ 2 / (2 * γ') : ℝ) : EReal) := by
  have h0 : ENNReal.ofReal 0 < highOrderProxThreshold h 2 := by simpa using hthresh
  obtain ⟨γ', _, hγ'_pos, x₁, hx₁⟩ := exists_gt_of_lt_highOrderProxThreshold h0
  have hγ'_le : ENNReal.ofReal γ' ≤ highOrderProxThreshold h 2 := by
    rw [highOrderProxThreshold_def]
    exact le_sSup ⟨γ', hγ'_pos, rfl, x₁, hx₁⟩
  rcases eq_or_ne (highOrderMoreauEnv h 2 γ' x₁) ⊤ with htop | hne_top
  · refine ⟨γ', hγ'_pos, hγ'_le, x₁, 0, fun z ↦ ?_⟩
    have hle := highOrderMoreauEnv_le h 2 γ' x₁ z
    rw [htop, top_le_iff] at hle
    rw [highOrderProxObj_apply, Real.rpow_two] at hle
    exact hle ▸ le_top
  · refine ⟨γ', hγ'_pos, hγ'_le, x₁, (highOrderMoreauEnv h 2 γ' x₁).toReal, fun z ↦ ?_⟩
    have hcoe : ((highOrderMoreauEnv h 2 γ' x₁).toReal : EReal) =
        highOrderMoreauEnv h 2 γ' x₁ :=
      EReal.coe_toReal hne_top hx₁.ne'
    have hle := hcoe.le.trans (highOrderMoreauEnv_le h 2 γ' x₁ z)
    rwa [highOrderProxObj_apply, Real.rpow_two] at hle

private lemma exists_global_quad_minorant_of_isProxRegularAtFor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → EReal} {xBar vBar : H} (hh : IsProperPotential h)
    (hthresh : 0 < highOrderProxThreshold h 2) (hfor : IsProxRegularAtFor h xBar vBar) :
    ∃ ε₀ > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ENNReal.ofReal ρ₀ < highOrderProxThreshold h 2 ∧
      ∀ x ∈ Metric.closedBall xBar ε₀,
        ∀ v ∈ innerLimitingSubdiff h x ∩ Metric.closedBall vBar ε₀,
          h x ≤ (((h xBar).toReal + ε₀ : ℝ) : EReal) →
          ∀ x' : H, x' ≠ x →
            (((h x).toReal + ⟪v, x' - x⟫_ℝ - (1 / (2 * ρ₀)) * ‖x' - x‖ ^ 2 : ℝ) : EReal) <
              h x' := by
  rcases hfor with ⟨_, _, ε₁, hε₁, r₁, hr₁, hquad⟩
  obtain ⟨γ', hγ', hγ'_le, x₁, ℓ, hmin⟩ :=
    exists_quadratic_lower_bound_of_pos_threshold hthresh
  let ε₀ : ℝ := min (ε₁ / 2) 1
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε₁) zero_lt_one
  let D : ℝ := ‖x₁ - xBar‖ + 1
  let A : ℝ := |(h xBar).toReal + 1 - ℓ + D ^ 2 / γ'|
  let B : ℝ := ‖vBar‖ + 1
  let C : ℝ := 1 / γ'
  let M : ℝ := A * (4 / ε₁ ^ 2) + B * (2 / ε₁) + C
  have hM_nn : 0 ≤ M := by positivity
  let R : ℝ := max (r₁ / 2) M + 1
  have hR_pos : 0 < R := by positivity
  let ρ₀ : ℝ := min (γ' / 2) (1 / (2 * R))
  have hρ₀_pos : 0 < ρ₀ := lt_min (half_pos hγ') (div_pos one_pos (by positivity))
  have hρ₀_lt_thresh : ENNReal.ofReal ρ₀ < highOrderProxThreshold h 2 := by
    have hlt : ρ₀ < γ' := (min_le_left _ _).trans_lt (half_lt_self hγ')
    exact ((ENNReal.ofReal_lt_ofReal_iff hγ').2 hlt).trans_le hγ'_le
  have hρ₀_gt_R : R ≤ 1 / (2 * ρ₀) := by
    have hle : ρ₀ ≤ 1 / (2 * R) := min_le_right _ _
    have hmul : 2 * ρ₀ ≤ 1 / R := by
      calc 2 * ρ₀ ≤ 2 * (1 / (2 * R)) := mul_le_mul_of_nonneg_left hle zero_le_two
        _ = 1 / R := by field_simp [hR_pos.ne']
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ₀)).2
      (by simpa [mul_comm] using (le_div_iff₀ hR_pos).1 hmul)
  have hρ₀_gt_half_r₁ : r₁ / 2 < 1 / (2 * ρ₀) :=
    (le_max_left _ M).trans_lt ((lt_add_one _).trans_le hρ₀_gt_R)
  have hρ₀_gt_M : M < 1 / (2 * ρ₀) :=
    (le_max_right (r₁ / 2) M).trans_lt ((lt_add_one _).trans_le hρ₀_gt_R)
  refine ⟨ε₀, hε₀, ρ₀, hρ₀_pos, hρ₀_lt_thresh, fun x hx v hv hx_le x' hx'x ↦ ?_⟩
  have hε₀_le_ε₁ : ε₀ ≤ ε₁ := (min_le_left _ _).trans (half_le_self hε₁.le)
  have hε₀_le_half : ε₀ ≤ ε₁ / 2 := min_le_left _ _
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right _ _
  have hx_bot : h x ≠ ⊥ :=
    ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
  have hx_top : h x ≠ ⊤ :=
    ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
  have hx_dist_pos : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx'x)
  by_cases hx'_ball : x' ∈ Metric.closedBall xBar ε₁
  · have hq := hquad x (Metric.closedBall_subset_closedBall hε₀_le_ε₁ hx) x' hx'_ball
      (hx_le.trans (EReal.coe_le_coe_iff.2 (by linarith))) v
      ⟨hv.1, Metric.closedBall_subset_closedBall hε₀_le_ε₁ hv.2⟩
    refine lt_of_lt_of_le ?_ hq
    rw [EReal.coe_lt_coe_iff]
    have hsq : 0 < ‖x' - x‖ ^ 2 := sq_pos_of_pos hx_dist_pos
    nlinarith
  · rcases eq_or_ne (h x') ⊤ with hx'top | hx'top
    · rw [hx'top]; exact EReal.coe_lt_top _
    have hmin_x' := hmin x'
    rw [← EReal.coe_toReal hx'top (hh.ne_bot x'), ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_x'
    have hx_real_le : (h x).toReal ≤ (h xBar).toReal + 1 := by
      rw [← EReal.coe_toReal hx_top hx_bot, EReal.coe_le_coe_iff] at hx_le
      linarith
    have hx_norm_xBar : ‖x - xBar‖ ≤ ε₁ / 2 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - xBar‖ ≤ ε₀).trans
        hε₀_le_half
    have hv_norm : ‖v‖ ≤ B := by
      have hv_dist : ‖v - vBar‖ ≤ 1 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.2 : ‖v - vBar‖ ≤ ε₀).trans
          hε₀_le_one
      calc ‖v‖ = ‖vBar + (v - vBar)‖ := by rw [add_sub_cancel]
        _ ≤ ‖vBar‖ + ‖v - vBar‖ := norm_add_le _ _
        _ ≤ ‖vBar‖ + 1 := by linarith
    have hx'_gt_half : ε₁ / 2 < ‖x' - x‖ := by
      have hx'_gt : ε₁ < ‖x' - xBar‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx'_ball
      have htri : ‖x' - xBar‖ ≤ ‖x' - x‖ + ‖x - xBar‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - xBar)
      linarith
    have h1_lt : 1 < (4 / ε₁ ^ 2) * ‖x' - x‖ ^ 2 := by
      have hsq : (ε₁ / 2) ^ 2 < ‖x' - x‖ ^ 2 := by nlinarith [hε₁]
      calc (1 : ℝ) = (4 / ε₁ ^ 2) * (ε₁ / 2) ^ 2 := by field_simp [hε₁.ne']; ring
        _ < (4 / ε₁ ^ 2) * ‖x' - x‖ ^ 2 := mul_lt_mul_of_pos_left hsq (by positivity)
    have hnorm_lt : ‖x' - x‖ < (2 / ε₁) * ‖x' - x‖ ^ 2 := by
      have hdiv : 1 < (2 / ε₁) * ‖x' - x‖ := by
        calc (1 : ℝ) = (2 / ε₁) * (ε₁ / 2) := by field_simp [hε₁.ne']
          _ < (2 / ε₁) * ‖x' - x‖ := mul_lt_mul_of_pos_left hx'_gt_half (by positivity)
      calc ‖x' - x‖ = 1 * ‖x' - x‖ := (one_mul _).symm
        _ < ((2 / ε₁) * ‖x' - x‖) * ‖x' - x‖ := mul_lt_mul_of_pos_right hdiv hx_dist_pos
        _ = (2 / ε₁) * ‖x' - x‖ ^ 2 := by ring
    have hdist_x1 : ‖x₁ - x'‖ ≤ D + ‖x' - x‖ := by
      have hxBar_x : ‖xBar - x‖ ≤ 1 := by
        rw [norm_sub_rev]
        exact (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - xBar‖ ≤ ε₀).trans
          hε₀_le_one
      calc ‖x₁ - x'‖ = ‖(x₁ - xBar) + (xBar - x) - (x' - x)‖ := by abel_nf
        _ ≤ ‖(x₁ - xBar) + (xBar - x)‖ + ‖x' - x‖ := norm_sub_le _ _
        _ ≤ ‖x₁ - xBar‖ + ‖xBar - x‖ + ‖x' - x‖ := by gcongr; exact norm_add_le _ _
        _ ≤ D + ‖x' - x‖ := by dsimp only [D]; linarith
    have hsq_x1 : ‖x₁ - x'‖ ^ 2 ≤ 2 * D ^ 2 + 2 * ‖x' - x‖ ^ 2 := by
      have h1 : ‖x₁ - x'‖ ^ 2 ≤ (D + ‖x' - x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist_x1 2
      linarith [sq_nonneg (D - ‖x' - x‖)]
    have hdiv_x1 : ‖x₁ - x'‖ ^ 2 / (2 * γ') ≤ D ^ 2 / γ' + C * ‖x' - x‖ ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hsq_x1 (by positivity : 0 ≤ 2 * γ')
      have h2 : (2 * D ^ 2 + 2 * ‖x' - x‖ ^ 2) / (2 * γ') = D ^ 2 / γ' + C * ‖x' - x‖ ^ 2 := by
        dsimp only [C]; field_simp [hγ'.ne']
      linarith
    have hinner : ⟪v, x' - x⟫_ℝ ≤ B * ‖x' - x‖ :=
      (real_inner_le_norm v (x' - x)).trans (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _))
    have hdiff : (h x).toReal + ⟪v, x' - x⟫_ℝ - (h x').toReal ≤
        A + B * ‖x' - x‖ + C * ‖x' - x‖ ^ 2 := by
      have hA : (h xBar).toReal + 1 - ℓ + D ^ 2 / γ' ≤ A := le_abs_self _
      linarith
    have hbound : A + B * ‖x' - x‖ + C * ‖x' - x‖ ^ 2 ≤ M * ‖x' - x‖ ^ 2 := by
      have hA_mul : A ≤ (A * (4 / ε₁ ^ 2)) * ‖x' - x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1_lt.le (abs_nonneg _ : 0 ≤ A)
        simpa [mul_assoc] using this
      have hB_mul : B * ‖x' - x‖ ≤ (B * (2 / ε₁)) * ‖x' - x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_lt.le (by positivity : 0 ≤ B)
        simpa [mul_assoc] using this
      dsimp only [M]; linarith
    have hstrict :
        (h x).toReal + ⟪v, x' - x⟫_ℝ - (1 / (2 * ρ₀)) * ‖x' - x‖ ^ 2 < (h x').toReal := by
      have hsq : 0 < ‖x' - x‖ ^ 2 := sq_pos_of_pos hx_dist_pos
      nlinarith
    rw [← EReal.coe_toReal hx'top (hh.ne_bot x'), EReal.coe_lt_coe_iff]
    exact hstrict

/-- **Uniform global quadratic minorant characterization of prox-regularity**: on a
finite-dimensional real inner product space, a proper, lower semicontinuous, quadratically
prox-bounded potential `h` with `h xBar ≠ ⊤` is prox-regular at `xBar` if and only if for every
`r > 0`, there exist `ε > 0` and `0 < ρ < highOrderProxThreshold h 2` yielding a strict global
quadratic minorant with modulus `ρ⁻¹` whenever `x` is `ε`-close to `xBar`,
`h x < (h xBar).toReal + ε`, and `v ∈ innerLimitingSubdiff h x` is `ε`-close to
`innerLimitingSubdiff h xBar ∩ closedBall 0 r`. -/
theorem isProxRegularAt_iff_uniform_minorant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {h : H → EReal} {xBar : H} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hthresh : 0 < highOrderProxThreshold h 2) (hxBar : h xBar ≠ ⊤) :
    IsProxRegularAt h xBar ↔
      ∀ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ENNReal.ofReal ρ < highOrderProxThreshold h 2 ∧
          ∀ x v, v ∈ innerLimitingSubdiff h x → ‖x - xBar‖ < ε →
            ((innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r).Nonempty ∧
              Metric.infDist v (innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r) < ε) →
            h x < (((h xBar).toReal + ε : ℝ) : EReal) →
            ∀ x', x' ≠ x →
              (((h x).toReal + ⟪v, x' - x⟫_ℝ - (1 / (2 * ρ)) * ‖x' - x‖ ^ 2 : ℝ) : EReal) <
                h x' := by
  constructor
  · intro hprox r hr
    by_contra hnot
    obtain ⟨γ₀, hγ₀_pos, hγ₀_le, _, _, _⟩ :=
      exists_quadratic_lower_bound_of_pos_threshold hthresh
    let γ₁ : ℝ := γ₀ / 2
    have hγ₁_pos : 0 < γ₁ := half_pos hγ₀_pos
    have hγ₁_lt : ENNReal.ofReal γ₁ < highOrderProxThreshold h 2 :=
      ((ENNReal.ofReal_lt_ofReal_iff hγ₀_pos).2 (half_lt_self hγ₀_pos)).trans_le hγ₀_le
    let ρseq : ℕ → ℝ := fun k ↦ γ₁ / ((k : ℝ) + 1)
    have hρseq_pos : ∀ k : ℕ, 0 < ρseq k := fun k ↦ by dsimp [ρseq]; positivity
    have hρseq_lt : ∀ k : ℕ, ENNReal.ofReal (ρseq k) < highOrderProxThreshold h 2 := fun k ↦ by
      have hle : ρseq k ≤ γ₁ := div_le_self hγ₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (ENNReal.ofReal_le_ofReal hle).trans_lt hγ₁_lt
    have hbad : ∀ k : ℕ, ∃ x v x' : H,
        v ∈ innerLimitingSubdiff h x ∧
        ‖x - xBar‖ < 1 / ((k : ℝ) + 1) ∧
        (innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r).Nonempty ∧
        Metric.infDist v (innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r) <
          1 / ((k : ℝ) + 1) ∧
        h x < (((h xBar).toReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ∧
        x' ≠ x ∧
        h x' ≤ (((h x).toReal + ⟪v, x' - x⟫_ℝ - (1 / (2 * ρseq k)) * ‖x' - x‖ ^ 2 : ℝ) : EReal)
        := fun k ↦ by
      push Not at hnot
      obtain ⟨x, v, hv, hx, ⟨hne_S, hinf⟩, hfx, x', hx'x, hle⟩ :=
        hnot (1 / ((k : ℝ) + 1)) (by positivity) (ρseq k) (hρseq_pos k) (hρseq_lt k)
      exact ⟨x, v, x', hv, hx, hne_S, hinf, hfx, hx'x, hle⟩
    choose x v x' hv_mem hx_near hne_S hinf_near hx_val hx'x hbad_le using hbad
    have hw : ∀ k : ℕ, ∃ w ∈ innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r,
        dist (v k) w < 1 / ((k : ℝ) + 1) := fun k ↦
      (Metric.infDist_lt_iff (hne_S k)).1 (hinf_near k)
    choose w hw_mem hw_dist using hw
    have hcpt : IsCompact (innerLimitingSubdiff h xBar ∩ Metric.closedBall (0 : H) r) :=
      (isCompact_closedBall (0 : H) r).of_isClosed_subset
        ((isClosed_innerLimitingSubdiff h xBar).inter Metric.isClosed_closedBall)
        inter_subset_right
    obtain ⟨vBar, hvBar_mem, φ, hφ_mono, hw_lim⟩ := hcpt.tendsto_subseq hw_mem
    have hv_lim : Tendsto (v ∘ φ) atTop (𝓝 vBar) := by
      refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (dist_triangle (v (φ k)) (w (φ k)) vBar).trans
          (add_le_add (hw_dist (φ k)).le le_rfl)) ?_
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1) + dist (w (φ k)) vBar) atTop
          (𝓝 (0 + 0)) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop).add
          (tendsto_iff_dist_tendsto_zero.1 hw_lim)
      simpa using h0
    have hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xBar) := by
      refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ by simpa [dist_eq_norm] using (hx_near (φ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    obtain ⟨ε₀, hε₀, ρ₀, hρ₀, _, hminor⟩ :=
      exists_global_quad_minorant_of_isProxRegularAtFor hh hthresh (hprox.for_mem hvBar_mem.1)
    have h1_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hρ_lim : Tendsto (ρseq ∘ φ) atTop (𝓝 0) := by
      simpa [Function.comp_def, ρseq, div_eq_mul_inv, mul_zero] using h1_lim.const_mul γ₁
    obtain ⟨k, hkx, hkv, hk_eps, hk_ρ⟩ :=
      ((hx_lim.eventually (Metric.closedBall_mem_nhds xBar hε₀)).and
        ((hv_lim.eventually (Metric.closedBall_mem_nhds vBar hε₀)).and
          ((h1_lim.eventually (Iio_mem_nhds hε₀)).and
            (hρ_lim.eventually (Iio_mem_nhds hρ₀))))).exists
    have hxk_le : h (x (φ k)) ≤ (((h xBar).toReal + ε₀ : ℝ) : EReal) :=
      (hx_val (φ k)).le.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hlt_k := hminor (x (φ k)) hkx (v (φ k)) ⟨hv_mem (φ k), hkv⟩ hxk_le
      (x' (φ k)) (hx'x (φ k))
    have hcomb := hlt_k.trans_le (hbad_le (φ k))
    rw [EReal.coe_lt_coe_iff] at hcomb
    have hsq : 0 < ‖x' (φ k) - x (φ k)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx'x (φ k))))
    have hinv_lt : 1 / (2 * ρseq (φ k)) < 1 / (2 * ρ₀) := by nlinarith
    have hρ_lt_back : ρ₀ < ρseq (φ k) := by
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)] at hinv_lt
      linarith
    dsimp only [Function.comp_apply] at hk_ρ
    linarith
  · intro hunif
    refine ⟨hlsc.isLocallyLowerSemicontinuousAt (hh.ne_bot xBar) hxBar, fun vBar hvBar ↦ ?_⟩
    refine ⟨hlsc.isLocallyLowerSemicontinuousAt (hh.ne_bot xBar) hxBar, hvBar, ?_⟩
    obtain ⟨ε₀, hε₀, ρ, hρ, _, hminor⟩ := hunif (‖vBar‖ + 1) (by positivity)
    let ε : ℝ := ε₀ / 2
    have hε : 0 < ε := half_pos hε₀
    refine ⟨ε, hε, 1 / ρ, (one_div_pos.2 hρ).le, fun x hx x' hx' hfx_le v ⟨hv_mem, hv_ball⟩ ↦ ?_⟩
    have hv_bot : h x ≠ ⊥ := by
      rw [mem_innerLimitingSubdiff_iff] at hv_mem; exact ne_bot_of_mem_limitingSubdiff hv_mem
    have hv_top : h x ≠ ⊤ := by
      rw [mem_innerLimitingSubdiff_iff] at hv_mem; exact ne_top_of_mem_limitingSubdiff hv_mem
    by_cases hx'x : x' = x
    · subst hx'x
      simp only [sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
        sub_zero]
      exact (EReal.coe_toReal hv_top hv_bot).le
    · have hvBar_in : vBar ∈ innerLimitingSubdiff h xBar ∩ Metric.closedBall (0 : H) (‖vBar‖ + 1)
          := ⟨hvBar, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
      have hx_norm : ‖x - xBar‖ < ε₀ :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - xBar‖ ≤ ε).trans_lt
          (half_lt_self hε₀)
      have hv_inf : Metric.infDist v
          (innerLimitingSubdiff h xBar ∩ Metric.closedBall (0 : H) (‖vBar‖ + 1)) < ε₀ := by
        have hle : dist v vBar ≤ ε := by simpa [Metric.mem_closedBall] using hv_ball
        exact (Metric.infDist_le_dist_of_mem hvBar_in).trans_lt (hle.trans_lt (half_lt_self hε₀))
      have hfx_lt : h x < (((h xBar).toReal + ε₀ : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_le_coe_iff] at hfx_le
        rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_lt_coe_iff]
        dsimp only [ε] at hfx_le
        linarith
      have hlt := hminor x v hv_mem hx_norm ⟨⟨vBar, hvBar_in⟩, hv_inf⟩ hfx_lt x' hx'x
      refine le_trans ?_ hlt.le
      rw [EReal.coe_le_coe_iff, show (1 / ρ) / 2 = 1 / (2 * ρ) by ring]

end UniformMinorant

/-! ### Local Single-Valuedness, Lipschitz Continuity, and Monotonicity of HOPE -/

section ProxRegularProximalMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Under a two-point quadratic minorant on proximal points over `S : Set H` with modulus
`r < γ⁻¹`, `highOrderProxOp h 2 γ` is single-valued, Lipschitz continuous with constant
`γ⁻¹ / (γ⁻¹ - r)`, and monotone on `S`. -/
theorem proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ r : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    (hr : r < γ⁻¹) {S : Set H}
    (hquad : ∀ x₁ ∈ S, ∀ p₁ ∈ highOrderProxOp h 2 γ x₁,
      ∀ x₂ ∈ S, ∀ p₂ ∈ highOrderProxOp h 2 γ x₂,
        (((h p₁).toReal + ⟪γ⁻¹ • (x₁ - p₁), p₂ - p₁⟫_ℝ - (r / 2) * ‖p₂ - p₁‖ ^ 2 : ℝ) : EReal) ≤
          h p₂) :
    ∃ K : ℝ≥0, ∃ p : H → H,
      (∀ x ∈ S, highOrderProxOp h 2 γ x = {p x}) ∧
        LipschitzOnWith K p S ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, 0 ≤ ⟪p x₁ - p x₂, x₁ - x₂⟫_ℝ) := by
  classical
  let p : H → H := fun x ↦ (nonempty_highOrderProxOp hh hlsc one_lt_two hγ hγlt x).some
  have hp_mem : ∀ x : H, p x ∈ highOrderProxOp h 2 γ x := fun x ↦
    (nonempty_highOrderProxOp hh hlsc one_lt_two hγ hγlt x).some_mem
  have hdiff_pos : 0 < γ⁻¹ - r := sub_pos.2 hr
  have htwo_pt : ∀ x₁ ∈ S, ∀ p₁ ∈ highOrderProxOp h 2 γ x₁,
      ∀ x₂ ∈ S, ∀ p₂ ∈ highOrderProxOp h 2 γ x₂,
        (γ⁻¹ - r) * ‖p₁ - p₂‖ ^ 2 ≤ γ⁻¹ * ⟪p₁ - p₂, x₁ - x₂⟫_ℝ :=
    fun x₁ hx₁ p₁ hp₁ x₂ hx₂ p₂ hp₂ ↦ by
      have h12 := hquad x₁ hx₁ p₁ hp₁ x₂ hx₂ p₂ hp₂
      have h21 := hquad x₂ hx₂ p₂ hp₂ x₁ hx₁ p₁ hp₁
      rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₂)
        (apply_ne_bot_of_mem_highOrderProxOp hp₂), EReal.coe_le_coe_iff] at h12
      rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
        (apply_ne_bot_of_mem_highOrderProxOp hp₁), EReal.coe_le_coe_iff] at h21
      have hsum : ⟪γ⁻¹ • (x₁ - p₁), p₂ - p₁⟫_ℝ + ⟪γ⁻¹ • (x₂ - p₂), p₁ - p₂⟫_ℝ -
          (r / 2) * ‖p₂ - p₁‖ ^ 2 - (r / 2) * ‖p₁ - p₂‖ ^ 2 ≤ 0 := by linarith
      have hid : ⟪γ⁻¹ • (x₁ - p₁), p₂ - p₁⟫_ℝ + ⟪γ⁻¹ • (x₂ - p₂), p₁ - p₂⟫_ℝ =
          γ⁻¹ * ‖p₁ - p₂‖ ^ 2 - γ⁻¹ * ⟪p₁ - p₂, x₁ - x₂⟫_ℝ := by
        rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right, neg_add_eq_sub,
          real_inner_smul_left, real_inner_smul_left, ← mul_sub, ← inner_sub_left,
          show (x₂ - p₂) - (x₁ - p₁) = (p₁ - p₂) - (x₁ - x₂) by abel,
          inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (x₁ - x₂) (p₁ - p₂)]
        ring
      rw [hid, norm_sub_rev p₂ p₁] at hsum
      linarith
  have hsingle : ∀ x ∈ S, highOrderProxOp h 2 γ x = {p x} := fun x hx ↦ by
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hp_mem x⟩
    have hineq := htwo_pt x hx y hy x hx (p x) (hp_mem x)
    rw [sub_self, inner_zero_right, mul_zero] at hineq
    have hsq_le : ‖y - p x‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _))))
  let K : ℝ≥0 := (γ⁻¹ / (γ⁻¹ - r)).toNNReal
  have hK_eq : (K : ℝ) = γ⁻¹ / (γ⁻¹ - r) :=
    Real.coe_toNNReal _ (div_nonneg (inv_nonneg.2 hγ.le) hdiff_pos.le)
  refine ⟨K, p, hsingle, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, hK_eq]
    by_cases h0 : ‖p x₁ - p x₂‖ = 0
    · rw [h0]; exact mul_nonneg (div_nonneg (inv_nonneg.2 hγ.le) hdiff_pos.le) (norm_nonneg _)
    · have hpos : 0 < ‖p x₁ - p x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hineq := htwo_pt x₁ hx₁ (p x₁) (hp_mem x₁) x₂ hx₂ (p x₂) (hp_mem x₂)
      have hcs : ⟪p x₁ - p x₂, x₁ - x₂⟫_ℝ ≤ ‖p x₁ - p x₂‖ * ‖x₁ - x₂‖ :=
        real_inner_le_norm (p x₁ - p x₂) (x₁ - x₂)
      have hmul : (γ⁻¹ - r) * ‖p x₁ - p x₂‖ ^ 2 ≤ γ⁻¹ * (‖p x₁ - p x₂‖ * ‖x₁ - x₂‖) :=
        hineq.trans (mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hγ.le))
      have hlin : (γ⁻¹ - r) * ‖p x₁ - p x₂‖ ≤ γ⁻¹ * ‖x₁ - x₂‖ :=
        (mul_le_mul_iff_right₀ hpos).1 (by linarith [sq (‖p x₁ - p x₂‖)])
      exact ((le_div_iff₀' hdiff_pos).2 hlin).trans_eq (by ring)
  · have hineq := htwo_pt x₁ hx₁ (p x₁) (hp_mem x₁) x₂ hx₂ (p x₂) (hp_mem x₂)
    have hnn : 0 ≤ (γ⁻¹ - r) * ‖p x₁ - p x₂‖ ^ 2 := mul_nonneg hdiff_pos.le (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (hnn.trans hineq) (inv_pos.2 hγ)

private lemma exists_closedBall_mem_proxOp_nhds_of_singleton
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    {uBar xBar : H} (huBar : highOrderProxOp h 2 γ uBar = {xBar})
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall uBar δ, ∀ p ∈ highOrderProxOp h 2 γ x,
      ‖p - xBar‖ < η ∧
      ‖γ⁻¹ • (x - p) - γ⁻¹ • (uBar - xBar)‖ < η ∧
      |(h p).toReal - (h xBar).toReal| < η := by
  by_contra hnot
  have hbad : ∀ k : ℕ, ∃ x p : H,
      x ∈ Metric.closedBall uBar (1 / ((k : ℝ) + 1)) ∧ p ∈ highOrderProxOp h 2 γ x ∧
        ¬ (‖p - xBar‖ < η ∧
          ‖γ⁻¹ • (x - p) - γ⁻¹ • (uBar - xBar)‖ < η ∧
          |(h p).toReal - (h xBar).toReal| < η) := fun k ↦ by
    push Not at hnot
    obtain ⟨x, hx, p, hp, hbad'⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, p, hx, hp, fun ⟨h1, h2, h3⟩ ↦ (hbad' h1 h2).not_gt h3⟩
  choose u p hu_ball hp_mem hp_bad using hbad
  have hu_lim : Tendsto u atTop (𝓝 uBar) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ Metric.mem_closedBall.1 (hu_ball k))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨hbdd, hosc⟩ := highOrderProxOp_outer_semicontinuous hh hlsc one_lt_two hγ hγlt hu_lim
    (tendsto_const_nhds (x := γ)) hp_mem
  obtain ⟨p_lim, _, σ, hσ_mono, hp_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  obtain ⟨hp_lim_mem, hval_lim⟩ := hosc σ p_lim hσ_mono hp_lim
  have hp_eq : p_lim = xBar := by
    rw [huBar, Set.mem_singleton_iff] at hp_lim_mem; exact hp_lim_mem
  rw [hp_eq] at hp_lim hval_lim
  have hz_lim : Tendsto (fun k ↦ γ⁻¹ • (u (σ k) - p (σ k))) atTop
      (𝓝 (γ⁻¹ • (uBar - xBar))) :=
    tendsto_const_nhds.smul ((hu_lim.comp hσ_mono.tendsto_atTop).sub hp_lim)
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    ((hp_lim.eventually (Metric.ball_mem_nhds xBar hη)).and
      ((hz_lim.eventually (Metric.ball_mem_nhds (γ⁻¹ • (uBar - xBar)) hη)).and
        (hval_lim.eventually (Metric.ball_mem_nhds (h xBar).toReal hη)))).exists
  exact hp_bad (σ k) ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hk1,
    by simpa [Metric.mem_ball, dist_eq_norm] using hk2,
    by simpa [Metric.mem_ball, Real.dist_eq] using hk3⟩

omit [FiniteDimensional ℝ H] in
private lemma smul_sub_mem_innerLimitingSubdiff_of_mem_highOrderProxOp
    {h : H → EReal} {γ : ℝ} (hγ : 0 < γ) {x p : H} (hp : p ∈ highOrderProxOp h 2 γ x) :
    γ⁻¹ • (x - p) ∈ innerLimitingSubdiff h p := by
  have hf := mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hγ hp
  rw [sub_self, Real.rpow_zero, mul_one, one_div] at hf
  exact innerFrechetSubdiff_subset_innerLimitingSubdiff h p
    (by simpa [mem_innerFrechetSubdiff_iff, map_smul] using hf)

/-- **Local single-valuedness, Lipschitz continuity, and monotonicity of the quadratic proximal
map under prox-regularity**: if `h` is proper, lsc, quadratically prox-bounded, prox-regular at
`xBar`, and `(innerLimitingSubdiff h xBar).Nonempty`, then for all sufficiently small `γ > 0`
there is a closed ball `Metric.closedBall xBar δ` on which `highOrderProxOp h 2 γ` is
single-valued, Lipschitz continuous, and monotone. -/
theorem exists_proxOp_singleValued_lipschitz_monotone_of_isProxRegularAt
    {h : H → EReal} {xBar : H} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hthresh : 0 < highOrderProxThreshold h 2) (hprox : IsProxRegularAt h xBar)
    (hne : (innerLimitingSubdiff h xBar).Nonempty) :
    ∃ γHat > (0 : ℝ), ENNReal.ofReal γHat < highOrderProxThreshold h 2 ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) γHat, ∃ δ > (0 : ℝ), ∃ K : ℝ≥0, ∃ p : H → H,
        (∀ x ∈ Metric.closedBall xBar δ, highOrderProxOp h 2 γ x = {p x}) ∧
          LipschitzOnWith K p (Metric.closedBall xBar δ) ∧
          (∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
            0 ≤ ⟪p x₁ - p x₂, x₁ - x₂⟫_ℝ) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hxBar_top : h xBar ≠ ⊤ := hprox.isLocallyLowerSemicontinuousAt.ne_top
  have hxBar_bot : h xBar ≠ ⊥ := hh.ne_bot xBar
  let R₀ : ℝ := 1 + 4 * ‖v₀‖
  have hR₀ : 0 < R₀ := by positivity
  let S₀ : Set H := innerLimitingSubdiff h xBar ∩ Metric.closedBall (0 : H) R₀
  have hv₀_S₀ : v₀ ∈ S₀ := ⟨hv₀, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  have hS₀_ne : S₀.Nonempty := ⟨v₀, hv₀_S₀⟩
  obtain ⟨ε, hε, ρ, hρ, hρ_lt, hminor⟩ :=
    (isProxRegularAt_iff_uniform_minorant hh hlsc hthresh hxBar_top).1 hprox R₀ hR₀
  have hstep1 : ∀ {γ : ℝ}, 0 < γ → γ < ρ / 2 →
      ∀ xγ ∈ highOrderProxOp h 2 γ xBar,
        ‖γ⁻¹ • (xBar - xγ)‖ ≤ 4 * ‖v₀‖ ∧ ‖xBar - xγ‖ ≤ 4 * γ * ‖v₀‖ ∧
        (h xγ).toReal ≤ (h xBar).toReal := fun {γ} hγ hγ_lt xγ hxγ ↦ by
    have hγ_prox_lt : ENNReal.ofReal γ < highOrderProxThreshold h 2 :=
      ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (hγ_lt.trans (half_lt_self hρ))).trans hρ_lt
    have henv_le : (highOrderMoreauEnv h 2 γ xBar).toReal ≤ (h xBar).toReal :=
      EReal.toReal_le_toReal (highOrderMoreauEnv_le_self h two_pos xBar)
        (highOrderMoreauEnv_ne_bot hh hlsc one_lt_two hγ hγ_prox_lt xBar) hxBar_top
    have hxγ_eq := toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hxγ
    have hxγ_h_le : (h xγ).toReal ≤ (h xBar).toReal := by
      have hpen : 0 ≤ ‖xBar - xγ‖ ^ (2 : ℝ) / (2 * γ) := by positivity
      linarith
    have hdist_le : ‖xBar - xγ‖ ≤ 4 * γ * ‖v₀‖ := by
      by_cases hxeq : xγ = xBar
      · subst hxeq; rw [sub_self, norm_zero]; positivity
      · have hlt := hminor xBar v₀ hv₀ (by simp [hε]) ⟨hS₀_ne, by
          rw [Metric.infDist_zero_of_mem hv₀_S₀]; exact hε⟩
          (by
            conv_lhs => rw [← EReal.coe_toReal hxBar_top hxBar_bot]
            rw [EReal.coe_lt_coe_iff]
            linarith)
          xγ hxeq
        rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hxγ)
          (apply_ne_bot_of_mem_highOrderProxOp hxγ), EReal.coe_lt_coe_iff] at hlt
        have hdiff_le : (1 / (2 * γ) - 1 / (2 * ρ)) * ‖xBar - xγ‖ ^ 2 ≤
            ⟪v₀, xBar - xγ⟫_ℝ := by
          rw [Real.rpow_two] at hxγ_eq
          rw [show xγ - xBar = -(xBar - xγ) by abel, inner_neg_right, norm_neg] at hlt
          have hmul : (1 / (2 * γ) - 1 / (2 * ρ)) * ‖xBar - xγ‖ ^ 2 =
              ‖xBar - xγ‖ ^ 2 / (2 * γ) - (1 / (2 * ρ)) * ‖xBar - xγ‖ ^ 2 := by ring
          linarith
        have h14 : 1 / (4 * γ) < 1 / (2 * γ) - 1 / (2 * ρ) := by
          have hinv : 1 / (2 * ρ) < 1 / (4 * γ) := by
            rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
            linarith
          linarith [show 1 / (2 * γ) - 1 / (4 * γ) = 1 / (4 * γ) by field_simp [hγ.ne']; ring]
        have hnorm_pos : 0 < ‖xBar - xγ‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxeq))
        have hcs : ⟪v₀, xBar - xγ⟫_ℝ ≤ ‖v₀‖ * ‖xBar - xγ‖ := real_inner_le_norm v₀ (xBar - xγ)
        have hmul : (1 / (4 * γ)) * ‖xBar - xγ‖ ^ 2 ≤ ‖v₀‖ * ‖xBar - xγ‖ := by
          nlinarith [sq_pos_of_pos hnorm_pos]
        have h1 : (1 / (4 * γ)) * ‖xBar - xγ‖ ≤ ‖v₀‖ :=
          (mul_le_mul_iff_right₀ hnorm_pos).1 (by linarith [sq (‖xBar - xγ‖)])
        calc ‖xBar - xγ‖ = (4 * γ) * ((1 / (4 * γ)) * ‖xBar - xγ‖) := by
              field_simp [hγ.ne']
          _ ≤ (4 * γ) * ‖v₀‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * γ * ‖v₀‖ := by ring
    refine ⟨?_, hdist_le, hxγ_h_le⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    calc γ⁻¹ * ‖xBar - xγ‖ ≤ γ⁻¹ * (4 * γ * ‖v₀‖) :=
          mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.2 hγ.le)
      _ = 4 * ‖v₀‖ := by field_simp [hγ.ne']
  have hclaim2 : ∃ γHat ∈ Set.Ioo (0 : ℝ) (ρ / 2),
      ∀ γ ∈ Set.Ioo (0 : ℝ) γHat, ∀ xγ ∈ highOrderProxOp h 2 γ xBar,
        ‖xγ - xBar‖ < ε / 2 ∧
        Metric.infDist (γ⁻¹ • (xBar - xγ)) S₀ < ε / 2 := by
    by_contra hnot
    push Not at hnot
    have hseq : ∀ k : ℕ, ∃ γ : ℝ, ∃ xγ : H,
        0 < γ ∧ γ < min (ρ / 2) (1 / ((k : ℝ) + 1)) ∧
        xγ ∈ highOrderProxOp h 2 γ xBar ∧
        ¬ (‖xγ - xBar‖ < ε / 2 ∧ Metric.infDist (γ⁻¹ • (xBar - xγ)) S₀ < ε / 2) := fun k ↦ by
      obtain ⟨γ, hγ_mem, xγ, hxγ, hbad⟩ :=
        hnot (min (ρ / 4) (1 / ((k : ℝ) + 1)))
          ⟨lt_min (div_pos hρ (by norm_num)) (by positivity),
            (min_le_left _ _).trans_lt (by linarith)⟩
      exact ⟨γ, xγ, hγ_mem.1, hγ_mem.2.trans_le (min_le_min (by linarith) le_rfl), hxγ,
        fun ⟨h1, h2⟩ ↦ (hbad h1).not_gt h2⟩
    choose γseq xseq hγ_pos hγ_lt hxseq_mem hxseq_bad using hseq
    have hγ_lim : Tendsto γseq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hγ_pos k).le)
        (fun k ↦ (hγ_lt k).le.trans (min_le_right _ _))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hxseq_lim : Tendsto xseq atTop (𝓝 xBar) := by
      refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (by simpa [mul_zero] using hγ_lim.const_mul (4 * ‖v₀‖))
      rw [dist_eq_norm, norm_sub_rev]
      have hbd := (hstep1 (hγ_pos k) ((hγ_lt k).trans_le (min_le_left _ _)) (xseq k)
        (hxseq_mem k)).2.1
      linarith
    let zseq : ℕ → H := fun k ↦ (γseq k)⁻¹ • (xBar - xseq k)
    have hzseq_cb : ∀ k : ℕ, zseq k ∈ Metric.closedBall (0 : H) R₀ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbd := (hstep1 (hγ_pos k) ((hγ_lt k).trans_le (min_le_left _ _)) (xseq k)
        (hxseq_mem k)).1
      dsimp only [zseq, R₀]; linarith
    obtain ⟨zBar, hzBar_cb, σ, hσ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : H) R₀).tendsto_subseq hzseq_cb
    have hz_mem : ∀ k : ℕ, innerSL ℝ (zseq (σ k)) ∈ limitingSubdiff h (xseq (σ k)) := fun k ↦ by
      rw [← mem_innerLimitingSubdiff_iff]
      exact smul_sub_mem_innerLimitingSubdiff_of_mem_highOrderProxOp (hγ_pos (σ k))
        (hxseq_mem (σ k))
    have hx_val_lim : Tendsto (fun k ↦ (h (xseq (σ k))).toReal) atTop (𝓝 (h xBar).toReal) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hlsc_at := hlsc xBar (((h xBar).toReal - δ : ℝ) : EReal)
        (by
          change (((h xBar).toReal - δ : ℝ) : EReal) < h xBar
          conv_rhs => rw [← EReal.coe_toReal hxBar_top hxBar_bot]
          rw [EReal.coe_lt_coe_iff]
          linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hxseq_lim.comp hσ_mono.tendsto_atTop).eventually hlsc_at)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt_k : (((h xBar).toReal - δ : ℝ) : EReal) < h (xseq (σ k)) := hN k hk
      have hbot_k := apply_ne_bot_of_mem_highOrderProxOp (hxseq_mem (σ k))
      have htop_k := apply_ne_top_of_mem_highOrderProxOp (hxseq_mem (σ k))
      rw [← EReal.coe_toReal htop_k hbot_k, EReal.coe_lt_coe_iff] at hlt_k
      have hle_k := (hstep1 (hγ_pos (σ k)) ((hγ_lt (σ k)).trans_le (min_le_left _ _))
        (xseq (σ k)) (hxseq_mem (σ k))).2.2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hzBar_sub : zBar ∈ innerLimitingSubdiff h xBar := by
      rw [mem_innerLimitingSubdiff_iff]
      exact mem_limitingSubdiff_of_tendsto hxBar_bot hxBar_top hz_mem
        (hxseq_lim.comp hσ_mono.tendsto_atTop) hx_val_lim
        (((innerSL ℝ).continuous.tendsto zBar).comp hz_lim)
    have hzBar_S₀ : zBar ∈ S₀ := ⟨hzBar_sub, hzBar_cb⟩
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist (zseq (σ k)) S₀) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun k ↦ Metric.infDist_le_dist_of_mem hzBar_S₀)
        (tendsto_iff_dist_tendsto_zero.1 hz_lim)
    obtain ⟨k, hk1, hk2⟩ :=
      (((hxseq_lim.comp hσ_mono.tendsto_atTop).eventually
          (Metric.ball_mem_nhds xBar (half_pos hε))).and
        (hinf_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
    exact hxseq_bad (σ k) ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hk1, hk2⟩
  obtain ⟨γHat, hγHat_mem, hγHat_prop⟩ := hclaim2
  have hγHat_lt_thresh : ENNReal.ofReal γHat < highOrderProxThreshold h 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (hγHat_mem.2.trans (half_lt_self hρ))).trans hρ_lt
  refine ⟨γHat, hγHat_mem.1, hγHat_lt_thresh, fun γ hγ_mem ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ_mem.1
  have hγ_lt_half : γ < ρ / 2 := hγ_mem.2.trans hγHat_mem.2
  have hγ_lt_ρ : γ < ρ := hγ_lt_half.trans (half_lt_self hρ)
  have hγ_lt_thresh : ENNReal.ofReal γ < highOrderProxThreshold h 2 :=
    (ENNReal.ofReal_lt_ofReal_iff hγHat_mem.1 |>.2 hγ_mem.2).trans hγHat_lt_thresh
  have hmod_lt : ρ⁻¹ < γ⁻¹ := inv_strictAnti₀ hγ_pos hγ_lt_ρ
  obtain ⟨_, p₀, hp₀_eq, _⟩ := proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant
    hh hlsc hγ_pos hγ_lt_thresh hmod_lt (S := {xBar}) fun x₁ hx₁ p₁ hp₁ x₂ hx₂ p₂ hp₂ ↦ by
      rw [Set.mem_singleton_iff] at hx₁ hx₂; subst x₁ x₂
      by_cases hpeq : p₂ = p₁
      · subst hpeq
        simp only [sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
          sub_zero]
        rw [EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
          (apply_ne_bot_of_mem_highOrderProxOp hp₁)]
      · have hp₁_near := hγHat_prop γ hγ_mem p₁ hp₁
        have hp₁_h := (hstep1 hγ_pos hγ_lt_half p₁ hp₁).2.2
        have hlt := hminor p₁ (γ⁻¹ • (xBar - p₁))
          (smul_sub_mem_innerLimitingSubdiff_of_mem_highOrderProxOp hγ_pos hp₁)
          (hp₁_near.1.trans (half_lt_self hε))
          ⟨hS₀_ne, hp₁_near.2.trans (half_lt_self hε)⟩
          (by rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
            (apply_ne_bot_of_mem_highOrderProxOp hp₁), EReal.coe_lt_coe_iff]; linarith)
          p₂ hpeq
        simpa [show ρ⁻¹ / 2 = 1 / (2 * ρ) by ring] using hlt.le
  have hxγ_mem : p₀ xBar ∈ highOrderProxOp h 2 γ xBar := by
    rw [hp₀_eq xBar (Set.mem_singleton xBar)]; exact Set.mem_singleton (p₀ xBar)
  have hxγ_near := hγHat_prop γ hγ_mem (p₀ xBar) hxγ_mem
  have hxγ_h := (hstep1 hγ_pos hγ_lt_half (p₀ xBar) hxγ_mem).2.2
  obtain ⟨δ, hδ, hball_conf⟩ := exists_closedBall_mem_proxOp_nhds_of_singleton
    hh hlsc hγ_pos hγ_lt_thresh (hp₀_eq xBar (Set.mem_singleton xBar)) (half_pos hε)
  obtain ⟨K, p, hp_eq, hp_lip, hp_mono⟩ :=
    proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant
      hh hlsc hγ_pos hγ_lt_thresh hmod_lt (S := Metric.closedBall xBar δ)
      fun x₁ hx₁ p₁ hp₁ x₂ hx₂ p₂ hp₂ ↦ by
        by_cases hpeq : p₂ = p₁
        · subst hpeq
          simp only [sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero,
            mul_zero, sub_zero]
          rw [EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
            (apply_ne_bot_of_mem_highOrderProxOp hp₁)]
        · have hconf₁ := hball_conf x₁ hx₁ p₁ hp₁
          have hp₁_norm : ‖p₁ - xBar‖ < ε := by
            calc ‖p₁ - xBar‖ ≤ ‖p₁ - p₀ xBar‖ + ‖p₀ xBar - xBar‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (p₁ - p₀ xBar) (p₀ xBar - xBar)
              _ < ε / 2 + ε / 2 := add_lt_add hconf₁.1 hxγ_near.1
              _ = ε := add_halves ε
          have hp₁_inf : Metric.infDist (γ⁻¹ • (x₁ - p₁)) S₀ < ε := by
            have htri := Metric.infDist_le_infDist_add_dist
              (x := γ⁻¹ • (x₁ - p₁)) (y := γ⁻¹ • (xBar - p₀ xBar)) (s := S₀)
            rw [dist_eq_norm] at htri
            linarith [hconf₁.2.1, hxγ_near.2]
          have hp₁_h : h p₁ < (((h xBar).toReal + ε : ℝ) : EReal) := by
            rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
              (apply_ne_bot_of_mem_highOrderProxOp hp₁), EReal.coe_lt_coe_iff]
            linarith [(abs_lt.1 hconf₁.2.2).2, hxγ_h]
          have hlt := hminor p₁ (γ⁻¹ • (x₁ - p₁))
            (smul_sub_mem_innerLimitingSubdiff_of_mem_highOrderProxOp hγ_pos hp₁)
            hp₁_norm ⟨hS₀_ne, hp₁_inf⟩ hp₁_h p₂ hpeq
          simpa [show ρ⁻¹ / 2 = 1 / (2 * ρ) by ring] using hlt.le
  exact ⟨δ, hδ, K, p, hp_eq, hp_lip, hp_mono⟩

/-- **Local single-valuedness, Lipschitz continuity, and monotonicity of `highOrderProxOp` at a
singleton proximal point under modulus `r < γ⁻¹`**: if `highOrderProxOp h 2 γ uBar = {xBar}` and
`h` satisfies a local prox-regular quadratic minorant around `(xBar, γ⁻¹ • (uBar - xBar))` with
modulus `r < γ⁻¹`, then `highOrderProxOp h 2 γ` is single-valued, Lipschitz continuous, and
monotone on some closed ball `Metric.closedBall uBar δ`. -/
theorem proxOp_singleValued_lipschitz_monotone_of_proxRegular_modulus_lt
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    {uBar xBar : H} (huBar : highOrderProxOp h 2 γ uBar = {xBar})
    {ε r : ℝ} (hε : 0 < ε) (hr : r < γ⁻¹)
    (hquad : ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
      h x ≤ (((h xBar).toReal + ε : ℝ) : EReal) →
        ∀ v ∈ innerLimitingSubdiff h x ∩ Metric.closedBall (γ⁻¹ • (uBar - xBar)) ε,
          (((h x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ h x') :
    ∃ δ > (0 : ℝ), ∃ K : ℝ≥0, ∃ p : H → H,
      (∀ x ∈ Metric.closedBall uBar δ, highOrderProxOp h 2 γ x = {p x}) ∧
        LipschitzOnWith K p (Metric.closedBall uBar δ) ∧
        (∀ x₁ ∈ Metric.closedBall uBar δ, ∀ x₂ ∈ Metric.closedBall uBar δ,
          0 ≤ ⟪p x₁ - p x₂, x₁ - x₂⟫_ℝ) := by
  obtain ⟨δ, hδ, hconf⟩ := exists_closedBall_mem_proxOp_nhds_of_singleton
    hh hlsc hγ hγlt huBar hε
  obtain ⟨K, p, hp_eq, hp_lip, hp_mono⟩ :=
    proxOp_singleValued_lipschitz_monotone_of_local_quad_minorant
      hh hlsc hγ hγlt hr (S := Metric.closedBall uBar δ)
      fun x₁ hx₁ p₁ hp₁ x₂ hx₂ p₂ hp₂ ↦ by
        have h1 := hconf x₁ hx₁ p₁ hp₁
        have h2 := hconf x₂ hx₂ p₂ hp₂
        have hp₁_ball : p₁ ∈ Metric.closedBall xBar ε := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.1.le
        have hp₂_ball : p₂ ∈ Metric.closedBall xBar ε := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact h2.1.le
        have hv₁_ball : γ⁻¹ • (x₁ - p₁) ∈ Metric.closedBall (γ⁻¹ • (uBar - xBar)) ε := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.2.1.le
        have hp₁_h : h p₁ ≤ (((h xBar).toReal + ε : ℝ) : EReal) := by
          rw [← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₁)
            (apply_ne_bot_of_mem_highOrderProxOp hp₁), EReal.coe_le_coe_iff]
          linarith [(abs_lt.1 h1.2.2).2]
        exact hquad p₁ hp₁_ball p₂ hp₂_ball hp₁_h (γ⁻¹ • (x₁ - p₁))
          ⟨smul_sub_mem_innerLimitingSubdiff_of_mem_highOrderProxOp hγ hp₁, hv₁_ball⟩
  exact ⟨δ, hδ, K, p, hp_eq, hp_lip, hp_mono⟩

end ProxRegularProximalMap

/-! ### Strict and Continuous Differentiability of the Quadratic Moreau Envelope -/

section EnvelopeRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Strict differentiability of the quadratic Moreau envelope under local single-valuedness**:
if `h` is proper and lsc, `0 < γ`, `ENNReal.ofReal γ < highOrderProxThreshold h 2`, and
`highOrderProxOp h 2 γ z = {p z}` on `U ∈ 𝓝 x`, then `p` is continuous at `x` and
`z ↦ (highOrderMoreauEnv h 2 γ z).toReal` is strictly Fréchet differentiable at `x` with
derivative `innerSL ℝ (γ⁻¹ • (x - p x))`. -/
theorem hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    {U : Set H} {x : H} {p : H → H} (hU : U ∈ 𝓝 x)
    (hp : ∀ z ∈ U, highOrderProxOp h 2 γ z = {p z}) :
    ContinuousAt p x ∧
      HasStrictFDerivAt (fun z ↦ (highOrderMoreauEnv h 2 γ z).toReal)
        (innerSL ℝ (γ⁻¹ • (x - p x))) x := by
  classical
  have hcont_p : ContinuousAt p x := by
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro u hu
    let y : ℕ → H := fun k ↦ if u k ∈ U then p (u k)
      else (nonempty_highOrderProxOp hh hlsc one_lt_two hγ hγlt (u k)).some
    have hy_mem : ∀ k : ℕ, y k ∈ highOrderProxOp h 2 γ (u k) := fun k ↦ by
      by_cases hku : u k ∈ U
      · simp only [y, hku, ↓reduceIte]
        rw [hp (u k) hku]
        exact Set.mem_singleton _
      · simp only [y, hku, ↓reduceIte]
        exact (nonempty_highOrderProxOp hh hlsc one_lt_two hγ hγlt (u k)).some_mem
    obtain ⟨hbdd, hosc⟩ := highOrderProxOp_outer_semicontinuous hh hlsc one_lt_two hγ hγlt hu
      (tendsto_const_nhds (x := γ)) hy_mem
    have hy_tend : Tendsto y atTop (𝓝 (p x)) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      obtain ⟨τ, hτ_mono, hτ_dist⟩ :=
        Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hfreq)
      obtain ⟨y_lim, _, σ, hσ_mono, hy_lim⟩ :=
        tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self (τ k)
      obtain ⟨hy_lim_mem, _⟩ := hosc (τ ∘ σ) y_lim (hτ_mono.comp hσ_mono) hy_lim
      have hy_eq : y_lim = p x := by
        rw [hp x (mem_of_mem_nhds hU), Set.mem_singleton_iff] at hy_lim_mem
        exact hy_lim_mem
      rw [hy_eq] at hy_lim
      obtain ⟨k, hk⟩ := (hy_lim.eventually (Metric.ball_mem_nhds (p x) hε)).exists
      exact not_lt_of_ge (hτ_dist (σ k)) (by simpa [Metric.mem_ball] using hk)
    have hev_eq : ∀ᶠ k in atTop, y k = p (u k) := (hu.eventually hU).mono fun k hku ↦ by
      dsimp only [y]; split_ifs <;> [rfl; contradiction]
    exact hy_tend.congr' hev_eq
  refine ⟨hcont_p, ?_⟩
  let e : H → ℝ := fun z ↦ (highOrderMoreauEnv h 2 γ z).toReal
  let g : H → H := fun z ↦ γ⁻¹ • (z - p z)
  have he_diff_le : ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      e z₁ - e z₂ ≤ ⟪g z₂, z₁ - z₂⟫_ℝ + (1 / (2 * γ)) * ‖z₁ - z₂‖ ^ 2 := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hp₂ : p z₂ ∈ highOrderProxOp h 2 γ z₂ := by
      rw [hp z₂ hz₂]; exact Set.mem_singleton (p z₂)
    have he₂ := toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hp₂
    rw [Real.rpow_two] at he₂
    have hle₁ := highOrderMoreauEnv_le h 2 γ z₁ (p z₂)
    rw [highOrderProxObj_apply, Real.rpow_two,
      ← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hp₂)
        (apply_ne_bot_of_mem_highOrderProxOp hp₂), ← EReal.coe_add] at hle₁
    have hto₁ := EReal.toReal_le_toReal hle₁
      (highOrderMoreauEnv_ne_bot hh hlsc one_lt_two hγ hγlt z₁) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hto₁
    have hid : (‖z₁ - p z₂‖ ^ 2 - ‖z₂ - p z₂‖ ^ 2) / (2 * γ) =
        ⟪g z₂, z₁ - z₂⟫_ℝ + (1 / (2 * γ)) * ‖z₁ - z₂‖ ^ 2 := by
      have hnorm : ‖z₁ - p z₂‖ ^ 2 =
          ‖z₂ - p z₂‖ ^ 2 + 2 * ⟪z₂ - p z₂, z₁ - z₂⟫_ℝ + ‖z₁ - z₂‖ ^ 2 := by
        rw [show z₁ - p z₂ = (z₂ - p z₂) + (z₁ - z₂) by abel, norm_add_sq_real]
      rw [hnorm, show g z₂ = γ⁻¹ • (z₂ - p z₂) from rfl, real_inner_smul_left]
      field_simp [hγ.ne']
      ring
    change e z₁ - e z₂ ≤ _
    dsimp only [e]
    rw [sub_div] at hid
    linarith
  have hcont_g : ContinuousAt g x :=
    continuousAt_const.smul (continuousAt_id.sub hcont_p)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  have h1 : ∀ᶠ q : H × H in 𝓝 (x, x), q.1 ∈ U :=
    continuousAt_fst.eventually hU
  have h2 : ∀ᶠ q : H × H in 𝓝 (x, x), q.2 ∈ U :=
    continuousAt_snd.eventually hU
  have h3 : ∀ᶠ q : H × H in 𝓝 (x, x), ‖g q.1 - g x‖ < c / 3 :=
    ((hcont_g.tendsto.comp continuousAt_fst.tendsto).eventually
      (Metric.ball_mem_nhds (g x) hc3)).mono
      fun _ hq ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have h4 : ∀ᶠ q : H × H in 𝓝 (x, x), ‖g q.2 - g x‖ < c / 3 :=
    ((hcont_g.tendsto.comp continuousAt_snd.tendsto).eventually
      (Metric.ball_mem_nhds (g x) hc3)).mono
      fun _ hq ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have h5 : ∀ᶠ q : H × H in 𝓝 (x, x), (1 / (2 * γ)) * ‖q.1 - q.2‖ < c / 3 := by
    have hc_fn : ContinuousAt (fun q : H × H ↦ (1 / (2 * γ)) * ‖q.1 - q.2‖) (x, x) :=
      continuousAt_const.mul ((continuousAt_fst.sub continuousAt_snd).norm)
    have h0 : (1 / (2 * γ)) * ‖(x, x).1 - (x, x).2‖ = 0 := by simp
    exact hc_fn.tendsto.eventually (by rw [h0]; exact Iio_mem_nhds hc3)
  filter_upwards [h1, h2, h3, h4, h5] with q hq1 hq2 hq3 hq4 hq5
  change ‖e q.1 - e q.2 - (innerSL ℝ (g x)) (q.1 - q.2)‖ ≤ c * ‖q.1 - q.2‖
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_le]
  have hub := he_diff_le q.1 hq1 q.2 hq2
  have hlb := he_diff_le q.2 hq2 q.1 hq1
  have hcs₁ : ⟪g q.2 - g x, q.1 - q.2⟫_ℝ ≤ ‖g q.2 - g x‖ * ‖q.1 - q.2‖ :=
    real_inner_le_norm (g q.2 - g x) (q.1 - q.2)
  have hcs₂ : ⟪g q.1 - g x, q.2 - q.1⟫_ℝ ≤ ‖g q.1 - g x‖ * ‖q.1 - q.2‖ := by
    simpa [norm_sub_rev] using real_inner_le_norm (g q.1 - g x) (q.2 - q.1)
  have hid₁ : e q.1 - e q.2 - ⟪g x, q.1 - q.2⟫_ℝ ≤
      ⟪g q.2 - g x, q.1 - q.2⟫_ℝ + (1 / (2 * γ)) * ‖q.1 - q.2‖ ^ 2 := by
    rw [inner_sub_left]; linarith
  have hid₂ : -(e q.1 - e q.2 - ⟪g x, q.1 - q.2⟫_ℝ) ≤
      ⟪g q.1 - g x, q.2 - q.1⟫_ℝ + (1 / (2 * γ)) * ‖q.1 - q.2‖ ^ 2 := by
    rw [norm_sub_rev q.2 q.1] at hlb
    have hneg : ⟪g x, q.2 - q.1⟫_ℝ = -⟪g x, q.1 - q.2⟫_ℝ := by
      rw [show q.2 - q.1 = -(q.1 - q.2) by abel, inner_neg_right]
    rw [inner_sub_left, hneg]
    linarith
  have hq3_mul : ‖g q.1 - g x‖ * ‖q.1 - q.2‖ ≤ (c / 3) * ‖q.1 - q.2‖ :=
    mul_le_mul_of_nonneg_right hq3.le (norm_nonneg _)
  have hq4_mul : ‖g q.2 - g x‖ * ‖q.1 - q.2‖ ≤ (c / 3) * ‖q.1 - q.2‖ :=
    mul_le_mul_of_nonneg_right hq4.le (norm_nonneg _)
  have hq5_mul : (1 / (2 * γ)) * ‖q.1 - q.2‖ ^ 2 ≤ (c / 3) * ‖q.1 - q.2‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq5.le (norm_nonneg _)
  constructor <;> linarith

/-- **Fréchet differentiability of the quadratic Moreau envelope under local single-valuedness**.
-/
theorem hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    {U : Set H} {x : H} {p : H → H} (hU : U ∈ 𝓝 x)
    (hp : ∀ z ∈ U, highOrderProxOp h 2 γ z = {p z}) :
    HasFDerivAt (fun z ↦ (highOrderMoreauEnv h 2 γ z).toReal)
      (innerSL ℝ (γ⁻¹ • (x - p x))) x :=
  (hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hh hlsc hγ hγlt hU hp).2.hasFDerivAt

/-- **Continuous differentiability (`C¹`) of the quadratic Moreau envelope under local
single-valuedness**. -/
theorem contDiffAt_one_toReal_highOrderMoreauEnv_of_singleValued
    {h : H → EReal} (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (hγlt : ENNReal.ofReal γ < highOrderProxThreshold h 2)
    {U : Set H} {x : H} {p : H → H} (hU : U ∈ 𝓝 x)
    (hp : ∀ z ∈ U, highOrderProxOp h 2 γ z = {p z}) :
    ContDiffAt ℝ 1 (fun z ↦ (highOrderMoreauEnv h 2 γ z).toReal) x := by
  rw [contDiffAt_one_iff]
  refine ⟨fun z ↦ innerSL ℝ (γ⁻¹ • (z - p z)), interior U, interior_mem_nhds.2 hU, ?_, ?_⟩
  · intro z hz
    have hcont := (hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hh hlsc hγ hγlt
      (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset) hp).1
    exact ((innerSL ℝ).continuous.continuousAt.comp
      (continuousAt_const.smul (continuousAt_id.sub hcont))).continuousWithinAt
  · intro z hz
    exact hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hh hlsc hγ hγlt
      (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset) hp

end EnvelopeRegularity

/-! ### Gradient Clarke Jacobian Symmetry and Right-Diffeomorphism Chain Rule -/

section ClarkeJacobianGradAndDiffeo

/-- **Symmetry of the Clarke generalized Jacobian of a gradient field**: if `ψ : H → ℝ`
satisfies `∀ᶠ z in 𝓝 x, HasFDerivAt ψ (innerSL ℝ (g z)) z`, then every `W ∈ clarkeJacobian g x`
is symmetric with respect to the real inner product. -/
theorem adjoint_eq_self_of_mem_clarkeJacobian_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → ℝ} {g : H → H} {x : H}
    (hψ : ∀ᶠ z in 𝓝 x, HasFDerivAt ψ (innerSL ℝ (g z)) z)
    {W : H →L[ℝ] H} (hW : W ∈ clarkeJacobian g x) (u v : H) :
    ⟪W u, v⟫_ℝ = ⟪u, W v⟫_ℝ := by
  let S : Set (H →L[ℝ] H) := {A : H →L[ℝ] H | ∀ a b : H, ⟪A a, b⟫_ℝ = ⟪a, A b⟫_ℝ}
  have hS_conv : Convex ℝ S := fun A hA B hB a b _ _ _ x₁ x₂ ↦ by
    change ⟪(a • A + b • B) x₁, x₂⟫_ℝ = ⟪x₁, (a • A + b • B) x₂⟫_ℝ
    simp only [add_apply, smul_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hA x₁ x₂, hB x₁ x₂]
  have hsub : bouligandJacobian g x ⊆ S := by
    rintro M hM a b
    rw [mem_bouligandJacobian_iff] at hM
    rcases hM with ⟨z, hz_lim, hz_diff, hz_fderiv⟩
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.1 hψ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_lim.eventually (hV_open.mem_nhds hxV))
    have hev_eq : ∀ n ≥ N, ⟪fderiv ℝ g (z n) a, b⟫_ℝ = ⟪a, fderiv ℝ g (z n) b⟫_ℝ := fun n hn ↦ by
      have hV_mem : ∀ᶠ y in 𝓝 (z n), HasFDerivAt ψ (innerSL ℝ (g y)) y :=
        Filter.eventually_of_mem (hV_open.mem_nhds (hN n hn)) hV_sub
      have hcomp : HasFDerivAt (fun y ↦ innerSL ℝ (g y))
          ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (fderiv ℝ g (z n))) (z n) :=
        (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp (z n) (hz_diff n).hasFDerivAt
      have hsym := second_derivative_symmetric_of_eventually_of_real hV_mem hcomp a b
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm (fderiv ℝ g (z n) b) a] using hsym
    have hlimL : Tendsto (fun n ↦ ⟪fderiv ℝ g (z n) a, b⟫_ℝ) atTop (𝓝 ⟪M a, b⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ H a).continuous.tendsto M).comp hz_fderiv).inner
        tendsto_const_nhds
    have hlimR : Tendsto (fun n ↦ ⟪a, fderiv ℝ g (z n) b⟫_ℝ) atTop (𝓝 ⟪a, M b⟫_ℝ) :=
      tendsto_const_nhds.inner
        (((ContinuousLinearMap.apply ℝ H b).continuous.tendsto M).comp hz_fderiv)
    exact tendsto_nhds_unique hlimL
      (hlimR.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (hev_eq n hn).symm))
  rw [clarkeJacobian_def] at hW
  exact convexHull_min hsub hS_conv hW u v

private lemma clarkeJacobian_comp_subset_of_hasStrictFDerivAt_right
    {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {H : E → F} {G : F → W} {L : E →L[ℝ] F} {x : E}
    (hH : HasStrictFDerivAt H L x) (hG : LocallyLipschitzAt G (H x)) :
    clarkeJacobian (G ∘ H) x ⊆ (fun M : F →L[ℝ] W ↦ M.comp L) '' clarkeJacobian G (H x) := by
  have hsub := clarkeJacobian_comp_subset hH.locallyLipschitzAt hG
  let φ : (F →L[ℝ] W) →ₗ[ℝ] (E →L[ℝ] W) :=
    ((ContinuousLinearMap.compL ℝ E F W).flip L).toLinearMap
  have hset : {T : E →L[ℝ] W | ∃ A ∈ clarkeJacobian G (H x), ∃ B ∈ clarkeJacobian H x,
      T = A.comp B} = φ '' clarkeJacobian G (H x) := by
    ext T
    rw [hH.clarkeJacobian_eq_singleton]
    simp [φ, eq_comm]
  rw [hset] at hsub
  exact hsub.trans_eq ((convex_clarkeJacobian G (H x)).linear_image φ).convexHull_eq

/-- **Exact finite-dimensional right-diffeomorphism Clarke generalized Jacobian chain rule**:
if `H : E → F` has a bijective strict Fréchet derivative `L` at `x` and `G : F → W` is locally
Lipschitz at `H x`, then
`clarkeJacobian (G ∘ H) x = (fun M ↦ M.comp L) '' clarkeJacobian G (H x)`. -/
theorem clarkeJacobian_comp_eq_of_hasStrictFDerivAt_right
    {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {H : E → F} {G : F → W} {L : E →L[ℝ] F} {x : E}
    (hH : HasStrictFDerivAt H L x) (hL : Function.Bijective L)
    (hG : LocallyLipschitzAt G (H x)) :
    clarkeJacobian (G ∘ H) x = (fun M : F →L[ℝ] W ↦ M.comp L) '' clarkeJacobian G (H x) := by
  refine subset_antisymm (clarkeJacobian_comp_subset_of_hasStrictFDerivAt_right hH hG) ?_
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  have he_coe : (e : E →L[ℝ] F) = L := by ext v; rfl
  have hHe : HasStrictFDerivAt H (e : E →L[ℝ] F) x := he_coe ▸ hH
  let H_inv : F → E := hHe.localInverse H e x
  have hH_inv_at : H_inv (H x) = x := hHe.localInverse_apply_image
  have hH_inv_diff : HasStrictFDerivAt H_inv (e.symm : F →L[ℝ] E) (H x) :=
    hHe.to_localInverse
  have hcongr : G =ᶠ[𝓝 (H x)] (G ∘ H) ∘ H_inv :=
    hHe.eventually_right_inverse.mono fun y hy ↦ by dsimp only [Function.comp_apply, H_inv]; rw [hy]
  have hGH_lip : LocallyLipschitzAt (G ∘ H) (H_inv (H x)) := by
    rw [hH_inv_at]
    exact hG.comp hH.locallyLipschitzAt
  have hsup := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_right hH_inv_diff hGH_lip
  rw [← clarkeJacobian_congr hcongr, hH_inv_at] at hsup
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨N, hN, hNM⟩ := hsup hM
  have hN_eq : M.comp L = N := by
    rw [← hNM, ← he_coe]
    ext v
    simp
  change M.comp L ∈ clarkeJacobian (G ∘ H) x
  exact hN_eq ▸ hN

end ClarkeJacobianGradAndDiffeo

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `ℝ`**: `h(t) = |t|` is proper, lower semicontinuous, quadratically
prox-bounded with threshold `⊤`, prox-regular at `0`, and has nontrivial `innerLimitingSubdiff h 0`
containing `{-1, 1}`. Moreover, for every `γ > 0`, `highOrderProxOp h 2 γ x = {0}` on
`Metric.closedBall 0 γ`, and `z ↦ (highOrderMoreauEnv h 2 γ z).toReal` is strictly Fréchet
differentiable at `0` with zero derivative. -/
theorem exists_nontrivial_proxOp_singleValued_abs_zero :
    let h : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
    IsProperPotential h ∧ LowerSemicontinuous h ∧ highOrderProxThreshold h 2 = ⊤ ∧
      IsProxRegularAt h 0 ∧ (innerLimitingSubdiff h 0).Nonempty ∧
      ∀ {γ : ℝ}, 0 < γ →
        (∀ x ∈ Metric.closedBall (0 : ℝ) γ, highOrderProxOp h 2 γ x = {0}) ∧
        HasStrictFDerivAt (fun z ↦ (highOrderMoreauEnv h 2 γ z).toReal) (0 : ℝ →L[ℝ] ℝ) 0 := by
  let h : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
  have hh : IsProperPotential h := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hthresh : highOrderProxThreshold h 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos
      (fun y ↦ EReal.coe_le_coe_iff.2 (abs_nonneg y))
  have h0_sub : (0 : ℝ) ∈ innerLimitingSubdiff h 0 := by
    refine innerFrechetSubdiff_subset_innerLimitingSubdiff h 0 ?_
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, one_pos, fun y _ ↦ ?_⟩⟩
    dsimp only [h]
    rw [EReal.toReal_coe, abs_zero, zero_add, inner_zero_left, zero_sub, EReal.coe_le_coe_iff]
    exact le_trans (neg_nonpos.2 (mul_nonneg hε.le (norm_nonneg _))) (abs_nonneg y)
  refine ⟨hh, hlsc, hthresh, isProxRegularAt_abs_zero, ⟨0, h0_sub⟩, fun {γ} hγ ↦ ?_⟩
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold h 2 := by
    rw [hthresh]; exact ENNReal.ofReal_lt_top
  have hprox_ball : ∀ x ∈ Metric.closedBall (0 : ℝ) γ, highOrderProxOp h 2 γ x = {0} := by
    intro x hx
    have hx_le : |x| ≤ γ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hmin : IsMinOn (highOrderProxObj h 2 γ x) Set.univ (0 : ℝ) :=
      isMinOn_univ_iff.2 fun y ↦ by
        simp only [h, highOrderProxObj_apply, abs_zero, sub_zero, zero_add, Real.rpow_two,
          Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have h1 : x ^ 2 - (x - y) ^ 2 = 2 * x * y - y ^ 2 := by ring
        have h2 : |x * y| ≤ γ * |y| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx_le (abs_nonneg y)
        have h3 : (x * y) / γ ≤ |y| := (div_le_iff₀ hγ).2 ((le_abs_self _).trans (by linarith))
        have h4 : (2 * x * y) / (2 * γ) ≤ |y| := by
          simpa [show (2 * x * y) / (2 * γ) = (x * y) / γ by field_simp [hγ.ne']] using h3
        have h5 : (x ^ 2 - (x - y) ^ 2) / (2 * γ) ≤ |y| := by
          rw [h1, sub_div]
          linarith [show 0 ≤ y ^ 2 / (2 * γ) by positivity]
        rw [sub_div] at h5
        linarith
    have h0_mem : (0 : ℝ) ∈ highOrderProxOp h 2 γ x := mem_highOrderProxOp_of_isMinOn
      (by simp [h, highOrderProxObj_apply, EReal.coe_ne_bot])
      (by simp [h, highOrderProxObj_apply, EReal.coe_ne_top]) hmin
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h0_mem⟩
    by_contra hy0
    have hy_eq : highOrderProxObj h 2 γ x y = highOrderProxObj h 2 γ x 0 :=
      hy.2.2.trans h0_mem.2.2.symm
    simp only [h, highOrderProxObj_apply, abs_zero, sub_zero, zero_add, Real.rpow_two,
      Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hy_eq
    have h2 : |x * y| ≤ γ * |y| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx_le (abs_nonneg y)
    have h3 : (x * y) / γ ≤ |y| := (div_le_iff₀ hγ).2 ((le_abs_self _).trans (by linarith))
    have hy_sq_pos : 0 < y ^ 2 / (2 * γ) := by positivity [sq_pos_of_ne_zero hy0]
    have hident : (|y| + (x - y) ^ 2 / (2 * γ)) - x ^ 2 / (2 * γ) =
        (|y| - (x * y) / γ) + y ^ 2 / (2 * γ) := by field_simp [hγ.ne']; ring
    linarith
  have hdiff := hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hh hlsc hγ hγ_lt
    (Metric.closedBall_mem_nhds (0 : ℝ) hγ) hprox_ball
  refine ⟨hprox_ball, ?_⟩
  simpa [sub_zero, smul_zero, map_zero] using hdiff.2

private noncomputable def negSqrtAbs (t : ℝ) : EReal :=
  ((-Real.sqrt |t| : ℝ) : EReal)

private lemma negSqrtAbs_isProperPotential : IsProperPotential negSqrtAbs :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma negSqrtAbs_lowerSemicontinuous : LowerSemicontinuous negSqrtAbs :=
  (continuous_coe_real_ereal.comp
    (Real.continuous_sqrt.comp continuous_abs).neg).lowerSemicontinuous

private lemma negSqrtAbs_highOrderProxThreshold : highOrderProxThreshold negSqrtAbs 2 = ⊤ := by
  rw [highOrderProxThreshold_def, sSup_eq_top]
  intro b hb
  let γ : ℝ := b.toReal + 1
  have hγ : 0 < γ := by positivity
  refine ⟨ENNReal.ofReal γ, ⟨γ, hγ, rfl, 0, ?_⟩, ?_⟩
  · let c : ℝ := -(1 / 4 + γ / 2)
    refine (EReal.bot_lt_coe c).trans_le (le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)
    rw [highOrderProxObj_apply, negSqrtAbs, zero_sub, norm_neg, Real.norm_eq_abs, Real.rpow_two,
      sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    let t : ℝ := Real.sqrt |y|
    have ht_sq : t ^ 2 = |y| := Real.sq_sqrt (abs_nonneg y)
    have hy_sq : y ^ 2 = t ^ 4 := by
      calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        _ = (t ^ 2) ^ 2 := by rw [ht_sq]
        _ = t ^ 4 := by ring
    have hsq1 : 0 ≤ ((1 / (2 * γ)) * t ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
    have hmul1 : 0 ≤ (2 * γ) * ((1 / (2 * γ)) * t ^ 2 - 1 / 2) ^ 2 :=
      mul_nonneg (by positivity) hsq1
    have hexp1 : (2 * γ) * ((1 / (2 * γ)) * t ^ 2 - 1 / 2) ^ 2 =
        (1 / (2 * γ)) * t ^ 4 - t ^ 2 + γ / 2 := by
      field_simp [hγ.ne']; ring
    have h1 : t ^ 2 ≤ (1 / (2 * γ)) * t ^ 4 + γ / 2 := by linarith
    have h2 : t ≤ t ^ 2 + 1 / 4 := by linarith
    change c ≤ -t + y ^ 2 / (2 * γ)
    rw [hy_sq]
    have hdiv : t ^ 4 / (2 * γ) = (1 / (2 * γ)) * t ^ 4 := by ring
    dsimp only [c]; linarith
  · conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by linarith)

private lemma eq_of_mem_innerFrechetSubdiff_of_hasDerivAt {g : ℝ → ℝ} {g' d x : ℝ}
    (hg : HasDerivAt g g' x) (hd : d ∈ innerFrechetSubdiff (fun t ↦ (g t : EReal)) x) :
    d = g' := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hd
  have hle : ∀ ε > (0 : ℝ), d ≤ g' + ε ∧ g' ≤ d + ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hd.2.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1
      (hg.hasFDerivAt.isLittleO.bound (half_pos hε))
    let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have ht_lt₁ : ‖(x + t) - x‖ < δ₁ := by
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have ht_lt₂ : dist (x + t) x < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have htm_lt₁ : ‖(x - t) - x‖ < δ₁ := by
      rw [sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have htm_lt₂ : dist (x - t) x < δ₂ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have h1 := hball₁ (x + t) ht_lt₁
    have h2 := hball₂ (Metric.mem_ball.2 ht_lt₂)
    have h3 := hball₁ (x - t) htm_lt₁
    have h4 := hball₂ (Metric.mem_ball.2 htm_lt₂)
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_pos ht_pos] at h1
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos] at h3
    change g x + t * d - ε / 2 * t ≤ g (x + t) at h1
    change g x + (-t) * d - ε / 2 * t ≤ g (x - t) at h3
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, add_sub_cancel_left, sub_sub_cancel_left,
      Real.norm_eq_abs, abs_of_pos ht_pos, abs_neg, abs_le] at h2 h4
    have hmul₁ : d * t ≤ (g' + ε) * t := by linarith
    have hmul₂ : g' * t ≤ (d + ε) * t := by linarith
    exact ⟨(mul_le_mul_iff_left₀ ht_pos).1 hmul₁, (mul_le_mul_iff_left₀ ht_pos).1 hmul₂⟩
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (hle ε hε).1)
    (le_of_forall_pos_le_add fun ε hε ↦ (hle ε hε).2)

/-- **Sharpness witness (`-√|·|` at `0`)**: the inner limiting subdifferential of
`t ↦ (-Real.sqrt |t| : EReal)` at `0` is empty. -/
theorem neg_sqrt_abs_innerLimitingSubdiff_empty :
    innerLimitingSubdiff (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g hg ↦ ?_
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu_lim, _, hd_lim⟩
  have hnot0 : ∀ n : ℕ, u n ≠ 0 := fun n hn0 ↦ by
    have hdn := hmem n
    rw [hn0, mem_innerFrechetSubdiff_iff_exists_pos] at hdn
    obtain ⟨δ, hδ, hball⟩ := hdn.2.2 1 zero_lt_one
    let y : ℝ := min (δ / 2) (1 / (|d n| + 2) ^ 2)
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by positivity)
    have hy_lt : ‖y - (0 : ℝ)‖ < δ := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hineq := hball y hy_lt
    simp only [EReal.toReal_coe, abs_zero, Real.sqrt_zero, neg_zero, zero_add, sub_zero,
      Real.norm_eq_abs, abs_of_pos hy_pos, one_mul, EReal.coe_le_coe_iff] at hineq
    change y * d n - y ≤ -Real.sqrt y at hineq
    have hsqrt_le : Real.sqrt y ≤ (|d n| + 1) * y := by
      have hdn_y : -(y * d n) ≤ |d n| * y := by
        simpa [abs_mul, abs_of_pos hy_pos, mul_comm] using neg_le_abs (y * d n)
      linarith
    have hy_le : y ≤ 1 / (|d n| + 2) ^ 2 := min_le_right _ _
    have hsqrt_bd : Real.sqrt y ≤ 1 / (|d n| + 2) := by
      calc Real.sqrt y ≤ Real.sqrt (1 / (|d n| + 2) ^ 2) := Real.sqrt_le_sqrt hy_le
        _ = 1 / (|d n| + 2) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.2 hy_pos
    have h1 : 1 ≤ (|d n| + 1) * Real.sqrt y := by
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      refine (mul_le_mul_iff_right₀ hsqrt_pos).1 ?_
      calc Real.sqrt y * 1 = Real.sqrt y := mul_one _
        _ ≤ (|d n| + 1) * y := hsqrt_le
        _ = (|d n| + 1) * (Real.sqrt y * Real.sqrt y) := by rw [hsq]
        _ = Real.sqrt y * ((|d n| + 1) * Real.sqrt y) := by ring
    have h2 : (|d n| + 1) * Real.sqrt y ≤ (|d n| + 1) / (|d n| + 2) := by
      calc (|d n| + 1) * Real.sqrt y ≤ (|d n| + 1) * (1 / (|d n| + 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)
        _ = (|d n| + 1) / (|d n| + 2) := by ring
    have h3 : (|d n| + 1) / (|d n| + 2) < 1 :=
      (div_lt_one (by positivity : 0 < |d n| + 2)).2 (by linarith)
    linarith
  have hprod_one : ∀ n : ℕ, 2 * Real.sqrt |u n| * |d n| = 1 := fun n ↦ by
    have hdn := hmem n
    rcases lt_or_gt_of_ne (hnot0 n) with hu_neg | hu_pos
    · have hev : (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) =ᶠ[𝓝 (u n)]
          fun t ↦ ((-Real.sqrt (-t) : ℝ) : EReal) := by
        filter_upwards [Iio_mem_nhds hu_neg] with t ht
        rw [abs_of_neg ht]
      have hdn' :
          d n ∈ innerFrechetSubdiff (fun t : ℝ ↦ ((-Real.sqrt (-t) : ℝ) : EReal)) (u n) := by
        rw [mem_innerFrechetSubdiff_iff_exists_pos] at hdn ⊢
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        obtain ⟨δ₁, hδ₁, hball₁⟩ := hdn.2.2 ε hε
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hev
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
        have h1 := hball₁ y (hy.trans_le (min_le_left _ _))
        have hy_ball : dist y (u n) < δ₂ := by
          rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)
        have h2 : ((-Real.sqrt |y| : ℝ) : EReal) = ((-Real.sqrt (-y) : ℝ) : EReal) :=
          hball₂ (Metric.mem_ball.2 hy_ball)
        have h2u : ((-Real.sqrt |u n| : ℝ) : EReal) = ((-Real.sqrt (-u n) : ℝ) : EReal) :=
          hev.eq_of_nhds
        rwa [h2u, h2] at h1
      have h1 := ((Real.hasDerivAt_sqrt (neg_pos.2 hu_neg).ne').comp (u n)
        (hasDerivAt_neg (u n))).fun_neg
      have hder : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (-t)) (1 / (2 * Real.sqrt (-u n))) (u n) := by
        simpa [Function.comp_def] using h1.congr_deriv (by ring)
      have hdeq := eq_of_mem_innerFrechetSubdiff_of_hasDerivAt hder hdn'
      have hsq_pos : 0 < Real.sqrt (-u n) := Real.sqrt_pos.2 (neg_pos.2 hu_neg)
      rw [hdeq, abs_of_neg hu_neg, abs_of_pos (by positivity)]
      field_simp [hsq_pos.ne']
    · have hev : (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) =ᶠ[𝓝 (u n)]
          fun t ↦ ((-Real.sqrt t : ℝ) : EReal) := by
        filter_upwards [Ioi_mem_nhds hu_pos] with t ht
        rw [abs_of_pos ht]
      have hdn' : d n ∈ innerFrechetSubdiff (fun t : ℝ ↦ ((-Real.sqrt t : ℝ) : EReal)) (u n) := by
        rw [mem_innerFrechetSubdiff_iff_exists_pos] at hdn ⊢
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        obtain ⟨δ₁, hδ₁, hball₁⟩ := hdn.2.2 ε hε
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hev
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
        have h1 := hball₁ y (hy.trans_le (min_le_left _ _))
        have hy_ball : dist y (u n) < δ₂ := by
          rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)
        have h2 : ((-Real.sqrt |y| : ℝ) : EReal) = ((-Real.sqrt y : ℝ) : EReal) :=
          hball₂ (Metric.mem_ball.2 hy_ball)
        have h2u : ((-Real.sqrt |u n| : ℝ) : EReal) = ((-Real.sqrt (u n) : ℝ) : EReal) :=
          hev.eq_of_nhds
        rwa [h2u, h2] at h1
      have hder : HasDerivAt (fun t : ℝ ↦ -Real.sqrt t) (-(1 / (2 * Real.sqrt (u n)))) (u n) := by
        simpa [one_div] using (Real.hasDerivAt_sqrt hu_pos.ne').fun_neg
      have hdeq := eq_of_mem_innerFrechetSubdiff_of_hasDerivAt hder hdn'
      have hsq_pos : 0 < Real.sqrt (u n) := Real.sqrt_pos.2 hu_pos
      rw [hdeq, abs_of_pos hu_pos, abs_neg, abs_of_pos (by positivity)]
      field_simp [hsq_pos.ne']
  have hlim :
      Tendsto (fun n : ℕ ↦ 2 * Real.sqrt |u n| * |d n|) atTop (𝓝 (2 * Real.sqrt |0| * |g|)) :=
    (tendsto_const_nhds.mul
      ((Real.continuous_sqrt.comp continuous_abs).tendsto 0 |>.comp hu_lim)).mul
      (continuous_abs.tendsto g |>.comp hd_lim)
  simp only [abs_zero, Real.sqrt_zero, mul_zero, zero_mul] at hlim
  have heq := tendsto_nhds_unique (hlim.congr fun n ↦ hprod_one n) tendsto_const_nhds
  norm_num at heq

/-- **Sharpness witness (`-√|·|` at `0`)**: `t ↦ (-Real.sqrt |t| : EReal)` is vacuously
prox-regular at `0`. -/
theorem neg_sqrt_abs_isProxRegularAt_zero :
    IsProxRegularAt (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) 0 := by
  refine ⟨negSqrtAbs_lowerSemicontinuous.isLocallyLowerSemicontinuousAt
    (negSqrtAbs_isProperPotential.ne_bot 0) (EReal.coe_ne_top _), fun v hv ↦ ?_⟩
  exfalso
  have hmem : v ∈ innerLimitingSubdiff (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) 0 := hv
  rw [neg_sqrt_abs_innerLimitingSubdiff_empty] at hmem
  exact hmem

/-- **Sharpness witness (`-√|·|` at `0`)**: for every `γ > 0`,
`highOrderProxOp (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) 2 γ 0` is not a subsingleton. -/
theorem neg_sqrt_abs_not_subsingleton_highOrderProxOp {γ : ℝ} (hγ : 0 < γ) :
    ¬ (highOrderProxOp (fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal)) 2 γ 0).Subsingleton := by
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold negSqrtAbs 2 := by
    rw [negSqrtAbs_highOrderProxThreshold]; exact ENNReal.ofReal_lt_top
  obtain ⟨y, hy⟩ := nonempty_highOrderProxOp negSqrtAbs_isProperPotential
    negSqrtAbs_lowerSemicontinuous one_lt_two hγ hγ_lt 0
  have hy_ne : y ≠ 0 := by
    rintro rfl
    let t : ℝ := min 1 γ
    have ht_pos : 0 < t := lt_min zero_lt_one hγ
    have ht3 : t ^ 3 ≤ γ := by
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      calc t ^ 3 = t * t ^ 2 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht2 ht_pos.le
        _ = t := mul_one t
        _ ≤ γ := min_le_right _ _
    have hlt : highOrderProxObj negSqrtAbs 2 γ 0 (t ^ 2) <
        highOrderProxObj negSqrtAbs 2 γ 0 0 := by
      simp only [negSqrtAbs, highOrderProxObj_apply, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_zero, Real.sqrt_zero, neg_zero, Real.rpow_two, zero_pow two_ne_zero, zero_div,
        add_zero, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht_pos.le, ← EReal.coe_add,
        EReal.coe_lt_coe_iff]
      have hdiv : (t ^ 2) ^ 2 / (2 * γ) ≤ t / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [ht_pos]
      linarith
    exact hlt.not_ge ((hy.2.2.le).trans (highOrderMoreauEnv_le negSqrtAbs 2 γ 0 (t ^ 2)))
  have hneg_mem : -y ∈ highOrderProxOp negSqrtAbs 2 γ 0 := by
    refine ⟨hy.1, hy.2.1, ?_⟩
    have heq : highOrderProxObj negSqrtAbs 2 γ 0 (-y) = highOrderProxObj negSqrtAbs 2 γ 0 y := by
      simp [negSqrtAbs, highOrderProxObj_apply]
    exact heq.trans hy.2.2
  intro hsub
  exact hy_ne (by linarith [hsub hy hneg_mem])

/-- **Sharpness witness bundling empty limiting subdifferential and non-single-valued proximal
operator**: `∃ h xBar` proper, lsc, quadratically prox-bounded (`threshold = ⊤`), and
prox-regular at `xBar`, yet with `innerLimitingSubdiff h xBar = ∅` and
`¬ (highOrderProxOp h 2 γ xBar).Subsingleton` for every `γ > 0`. -/
theorem exists_nontrivial_proxRegularAt_empty_subdiff_non_singleValued :
    ∃ (h : ℝ → EReal) (xBar : ℝ),
      IsProperPotential h ∧ LowerSemicontinuous h ∧ highOrderProxThreshold h 2 = ⊤ ∧
      IsProxRegularAt h xBar ∧ innerLimitingSubdiff h xBar = ∅ ∧
      ∀ {γ : ℝ}, 0 < γ → ¬ (highOrderProxOp h 2 γ xBar).Subsingleton :=
  ⟨negSqrtAbs, 0, negSqrtAbs_isProperPotential, negSqrtAbs_lowerSemicontinuous,
    negSqrtAbs_highOrderProxThreshold, neg_sqrt_abs_isProxRegularAt_zero,
    neg_sqrt_abs_innerLimitingSubdiff_empty, fun hγ ↦
      neg_sqrt_abs_not_subsingleton_highOrderProxOp hγ⟩

end Witnesses

end VariationalAnalysis
