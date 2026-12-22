/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Moreau–Yosida Convergence, the Brézis Chain Rule, and Extended-Real Jensen's Inequality

On a real Hilbert space `H`, the Moreau–Yosida regularization `moreauEnvelope φ τ` of a proper
lower semicontinuous functional `φ : H → EReal` with convex real epigraph is `C¹`, increases
monotonically toward `(φ x).toReal` as `τ → 0⁺` on the effective domain `φ x ≠ ⊤` (with
`proximalMap φ τ x → x`), and diverges to `+∞` wherever `φ x = ⊤`. Its gradient
`(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` is dominated in norm by every subgradient
`ξ ∈ subdifferential (innerₗ H) φ x`.

Combining these estimates with the pointwise subgradient chain rule yields the Brézis convex
subdifferential chain rule along any absolutely continuous, almost-everywhere differentiable curve
`x : ℝ → H` in a complete real Hilbert space (and automatically along any Bochner `W^{1,2}` curve
`x t - x a = ∫ s in a..t, v s` with `v ∈ L²([a, b]; H)` via Lebesgue differentiation, or in finite
dimension via bounded variation) with `deriv x ∈ L²([a, b]; H)` admitting an `L²` selection
`ξ t ∈ subdifferential (innerₗ H) φ (x t)` almost everywhere on `[a, b]`: the curve stays in the
effective domain everywhere on `[a, b]` (for `a < b`), the composition `t ↦ (φ (x t)).toReal` is
absolutely continuous on `[a, b]`, its derivative equals `⟪deriv x t, h⟫` for almost every
`t ∈ [a, b]` and every `h ∈ subdifferential (innerₗ H) φ (x t)`, and the fundamental-theorem
identity `(φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫` holds.

We also prove the extended-real Bochner Jensen inequality on arbitrary Banach spaces for proper
lower semicontinuous convex functionals `φ : E → EReal` via continuous affine minorants
(`TauCeti.exists_affine_le_of_lt`), without requiring domain closure or continuity of `φ`.

## Main declarations

* `TauCeti.moreauEnvelope_le_toReal`, `TauCeti.moreauEnvelope_antitone_param`,
  `TauCeti.contDiff_one_moreauEnvelope`,
  `TauCeti.norm_smul_sub_proximalMap_le_of_mem_subdifferential`,
  `TauCeti.tendsto_proximalMap_nhdsGT`, `TauCeti.tendsto_moreauEnvelope_nhdsGT`, and
  `TauCeti.tendsto_moreauEnvelope_atTop_of_eq_top`: monotonicity, `C¹` regularity, gradient norm
  domination, and `τ → 0⁺` convergence or divergence of the Moreau–Yosida regularization on
  Hilbert spaces.
* `TauCeti.hasDerivAt_comp_toReal_of_mem_subdifferential`: pointwise convex subdifferential chain
  rule at any differentiability point of `t ↦ (φ (x t)).toReal` inside the effective domain.
* `TauCeti.ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt`,
  `TauCeti.absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt`
  (and `TauCeti.ae_hasDerivAt_toReal_comp_of_mem_subdifferential_of_ae_differentiableAt`,
  `TauCeti.integral_inner_deriv_eq_sub_of_mem_subdifferential_of_ae_differentiableAt`,
  `TauCeti.brezis_convex_chain_rule_of_ae_differentiableAt`, and
  `TauCeti.brezis_convex_chain_rule_of_sub_eq_intervalIntegral`): Brézis's convex subdifferential
  chain rule on arbitrary complete real Hilbert spaces (alongside the finite-dimensional corollaries
  `TauCeti.ne_top_of_mem_subdifferential_ae`,
  `TauCeti.absolutelyContinuousOnInterval_toReal_comp_of_mem_subdifferential`,
  `TauCeti.ae_hasDerivAt_toReal_comp_of_mem_subdifferential`,
  `TauCeti.integral_inner_deriv_eq_sub_of_mem_subdifferential`, and
  `TauCeti.brezis_convex_chain_rule`).
* `TauCeti.ereal_integral_le_coe_integral_toReal` and
  `TauCeti.ereal_smul_intervalIntegral_le_coe`: extended-real Bochner Jensen inequalities for
  probability measures and positive-weight interval averages on Banach spaces.
* `TauCeti.exists_nontrivial_brezis_convex_chain_rule`,
  `TauCeti.exists_infiniteDimensional_brezis_convex_chain_rule`, and
  `TauCeti.exists_not_differentiableAt_toReal_comp_of_mem_subdifferential`: non-vacuity witnesses
  (including on infinite-dimensional `ℓ²(ℕ)`) and a.e.-differentiability sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Moreau–Yosida regularization monotonicity, smoothness, and convergence -/

section MoreauYosidaConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- On a Hilbert space, the real Moreau–Yosida envelope lies below `(φ x).toReal` at every point
`x` in the effective domain `φ x ≠ ⊤`. -/
theorem moreauEnvelope_le_toReal (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {x : H} (hx : φ x ≠ ⊤) :
    moreauEnvelope φ τ x ≤ (φ x).toReal := by
  simpa using moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ x hx

/-- On a Hilbert space, the real Moreau–Yosida envelope is antitone in the positive regularization
parameter `τ`. -/
theorem moreauEnvelope_antitone_param (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) (x : H) :
    moreauEnvelope φ τ₂ x ≤ moreauEnvelope φ τ₁ x := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hle
  rw [← EReal.coe_le_coe_iff, coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ₂ x,
    coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ₁ x]
  exact antitone_moreauYosida φ x hle

/-- On a Hilbert space, the real Moreau–Yosida envelope `moreauEnvelope φ τ` is continuously
differentiable (`ContDiff ℝ 1`) for every `0 < τ`. -/
theorem contDiff_one_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) : ContDiff ℝ 1 (moreauEnvelope φ τ) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦
      (InnerProductSpace.toDual ℝ H) ((τ : ℝ)⁻¹ • (x - proximalMap φ τ x)),
    (InnerProductSpace.toDual ℝ H).continuous.comp
      (lipschitzWith_smul_sub_proximalMap hφ hconv hlsc hτ).continuous,
    fun x ↦ (hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x).hasFDerivAt⟩

/-- **Yosida gradient norm domination.** On a Hilbert space, if
`ξ ∈ subdifferential (innerₗ H) φ x` and `0 < τ`, then the Yosida approximation
`(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` has norm at most `‖ξ‖`. -/
theorem norm_smul_sub_proximalMap_le_of_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {x ξ : H} (hξ : ξ ∈ subdifferential (innerₗ H) φ x) :
    ‖(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)‖ ≤ ‖ξ‖ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set g := (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x) hξ
  simp only [innerₗ_apply_apply] at hmono
  have h1 : (τ : ℝ) * ‖g‖ ^ 2 ≤ (τ : ℝ) * ⟪g, ξ⟫ :=
    calc (τ : ℝ) * ‖g‖ ^ 2 = ⟪(τ : ℝ) • g, g⟫ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = ⟪x - proximalMap φ τ x, g⟫ := by simp only [g, smul_inv_smul₀ hτ'.ne']
      _ ≤ ⟪x - proximalMap φ τ x, ξ⟫ := hmono
      _ = ⟪(τ : ℝ) • g, ξ⟫ := by simp only [g, smul_inv_smul₀ hτ'.ne']
      _ = (τ : ℝ) * ⟪g, ξ⟫ := real_inner_smul_left _ _ _
  have hsq : ‖g‖ ^ 2 ≤ ‖g‖ * ‖ξ‖ :=
    (le_of_mul_le_mul_left h1 hτ').trans (real_inner_le_norm g ξ)
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · rw [← h0]; exact norm_nonneg ξ
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

private lemma affine_lower_bound_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {v₀ : H} {c : ℝ} (hle : ∀ y, ((⟪v₀, y⟫ + c : ℝ) : EReal) ≤ φ y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ⟪v₀, x⟫ + c - (τ : ℝ) / 2 * ‖v₀‖ ^ 2 ≤ moreauEnvelope φ τ x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := proximalMap φ τ x
  have hp_top := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  have hmin := hle p
  rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), EReal.coe_le_coe_iff] at hmin
  have henv := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
  have hsq : ⟪v₀, p⟫ + c + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖(p - x) + (τ : ℝ) • v₀‖ ^ 2 / (2 * (τ : ℝ)) +
        (⟪v₀, x⟫ + c - (τ : ℝ) / 2 * ‖v₀‖ ^ 2) := by
    rw [norm_sub_rev x p, norm_add_sq_real, real_inner_smul_right, inner_sub_left,
      real_inner_comm x v₀, real_inner_comm p v₀, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  have hnn : 0 ≤ ‖(p - x) + (τ : ℝ) • v₀‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  linarith

/-- **Strong convergence of the proximal operator as `τ → 0⁺`.** On a Hilbert space, if `φ` is
proper, lower semicontinuous, and has convex real epigraph, then `proximalMap φ τ x → x` as
`τ → 0⁺` for every `x` in the effective domain `φ x ≠ ⊤`. -/
theorem tendsto_proximalMap_nhdsGT (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x ≠ ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ proximalMap φ τ x) (𝓝[>] 0) (𝓝 x) := by
  have ht : (((φ x).toReal - 1 : ℝ) : EReal) < φ x :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx (hφ.ne_bot x))
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hconv hlsc hφ.ne_bot ht
  set v₀ := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hv₀ (y : H) : ⟪v₀, y⟫ = ℓ y := InnerProductSpace.toDual_symm_apply
  set C := (φ x).toReal - ⟪v₀, x⟫ - c
  have hbound : ∀ τ : ℝ≥0, 0 < τ →
      ‖proximalMap φ τ x - x‖ ^ 2 ≤ 4 * (τ : ℝ) * (C + (τ : ℝ) * ‖v₀‖ ^ 2) := by
    intro τ hτ
    have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    set p := proximalMap φ τ x
    have hp_top := apply_proximalMap_ne_top hφ hconv hlsc hτ x
    have hmin := hle p
    rw [← hv₀ p, ← EReal.coe_toReal hp_top (hφ.ne_bot p), EReal.coe_le_coe_iff] at hmin
    have henv := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
    have htop := moreauEnvelope_le_toReal hφ hconv hlsc hτ hx
    have hcs : ⟪v₀, x - p⟫ ≤ ‖v₀‖ * ‖x - p‖ := real_inner_le_norm v₀ (x - p)
    have hsub : ⟪v₀, x⟫ - ⟪v₀, p⟫ = ⟪v₀, x - p⟫ := (inner_sub_right v₀ x p).symm
    have hyoung : ‖v₀‖ * ‖x - p‖ ≤
        ‖x - p‖ ^ 2 / (4 * (τ : ℝ)) + (τ : ℝ) * ‖v₀‖ ^ 2 := by
      have hsq : 0 ≤ (‖x - p‖ - 2 * (τ : ℝ) * ‖v₀‖) ^ 2 := sq_nonneg _
      have hdiv :
          0 ≤ (‖x - p‖ - 2 * (τ : ℝ) * ‖v₀‖) ^ 2 / (4 * (τ : ℝ)) := by positivity
      have hid : (‖x - p‖ - 2 * (τ : ℝ) * ‖v₀‖) ^ 2 / (4 * (τ : ℝ)) =
          ‖x - p‖ ^ 2 / (4 * (τ : ℝ)) - ‖v₀‖ * ‖x - p‖ +
            (τ : ℝ) * ‖v₀‖ ^ 2 := by
        field_simp; ring
      linarith
    have hq : ‖x - p‖ ^ 2 / (4 * (τ : ℝ)) ≤ C + (τ : ℝ) * ‖v₀‖ ^ 2 := by
      have hsplit : ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) =
          ‖x - p‖ ^ 2 / (4 * (τ : ℝ)) + ‖x - p‖ ^ 2 / (4 * (τ : ℝ)) := by ring
      simp only [C]
      linarith
    rw [norm_sub_rev p x]
    exact (div_le_iff₀ (by positivity)).1 hq |>.trans_eq (by ring)
  have hrhs : Tendsto (fun τ : ℝ≥0 ↦ 4 * (τ : ℝ) * (C + (τ : ℝ) * ‖v₀‖ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hcoe : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.mul hcoe).mul
      (tendsto_const_nhds.add (hcoe.mul tendsto_const_nhds))
  have hsq_lim :
      Tendsto (fun τ : ℝ≥0 ↦ ‖proximalMap φ τ x - x‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hbound τ hτ) hrhs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- **Pointwise convergence of the Moreau–Yosida envelope on the effective domain.** On a Hilbert
space, if `φ` is proper, lower semicontinuous, and has convex real epigraph, then
`moreauEnvelope φ τ x → (φ x).toReal` as `τ → 0⁺` for every `x` with `φ x ≠ ⊤`. -/
theorem tendsto_moreauEnvelope_nhdsGT (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x ≠ ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ moreauEnvelope φ τ x) (𝓝[>] 0) (𝓝 (φ x).toReal) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : (((φ x).toReal - ε : ℝ) : EReal) < φ x :=
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal hx (hφ.ne_bot x))
  have hev_lsc : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0,
      (((φ x).toReal - ε : ℝ) : EReal) < φ (proximalMap φ τ x) :=
    (tendsto_proximalMap_nhdsGT hφ hconv hlsc hx).eventually
      ((hlsc.isOpen_preimage _).mem_nhds hlt)
  filter_upwards [hev_lsc, self_mem_nhdsWithin] with τ hτ_lsc hτ
  have hp_top := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  rw [← EReal.coe_toReal hp_top (hφ.ne_bot _), EReal.coe_lt_coe_iff] at hτ_lsc
  have hlo : (φ (proximalMap φ τ x)).toReal ≤ moreauEnvelope φ τ x := by
    rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x]
    exact le_add_of_nonneg_right (by positivity)
  have hhi := moreauEnvelope_le_toReal hφ hconv hlsc hτ hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Divergence of the Moreau–Yosida envelope outside the effective domain.** On a Hilbert space,
if `φ` is proper, lower semicontinuous, and has convex real epigraph, and `φ x = ⊤`, then
`moreauEnvelope φ τ x → +∞` as `τ → 0⁺`. -/
theorem tendsto_moreauEnvelope_atTop_of_eq_top (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x = ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ moreauEnvelope φ τ x) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  have hlt : (((M + 1 : ℝ) : EReal)) < φ x := hx ▸ EReal.coe_lt_top (M + 1)
  obtain ⟨ℓ, c, hle, hval⟩ := exists_affine_le_of_lt hconv hlsc hφ.ne_bot hlt
  set v₀ := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hv₀ (y : H) : ⟪v₀, y⟫ = ℓ y := InnerProductSpace.toDual_symm_apply
  have hle' (y : H) : ((⟪v₀, y⟫ + c : ℝ) : EReal) ≤ φ y := by rw [hv₀]; exact hle y
  have hlim : Tendsto (fun τ : ℝ≥0 ↦ (M + 1) - (τ : ℝ) / 2 * ‖v₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 (M + 1)) := by
    have hcoe : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub ((hcoe.div_const 2).mul tendsto_const_nhds)
  have hev : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0, M < (M + 1) - (τ : ℝ) / 2 * ‖v₀‖ ^ 2 :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with τ hτM hτ
  have hlb := affine_lower_bound_moreauEnvelope hφ hconv hlsc hle' hτ x
  rw [hv₀ x, hval] at hlb
  exact hτM.le.trans hlb

end MoreauYosidaConvergence

/-! ### Pointwise convex subdifferential chain rule -/

section PointwiseChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Pointwise convex subdifferential chain rule.** On a real inner product space `H`, if `x`
has derivative `v` at `t`, `φ (x s) ≠ ⊤` near `t`, `s ↦ (φ (x s)).toReal` is differentiable
at `t`, and `h ∈ subdifferential (innerₗ H) φ (x t)`, then `s ↦ (φ (x s)).toReal` has
derivative `⟪v, h⟫` at `t`. -/
theorem hasDerivAt_comp_toReal_of_mem_subdifferential {φ : H → EReal}
    {x : ℝ → H} {v : H} {t : ℝ} (hx : HasDerivAt x v t)
    (hfin : ∀ᶠ s in 𝓝 t, φ (x s) ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun s ↦ (φ (x s)).toReal) t)
    {h : H} (hh : h ∈ subdifferential (innerₗ H) φ (x t)) :
    HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪v, h⟫ t := by
  set g : ℝ → ℝ := fun s ↦ (φ (x s)).toReal
  have hsub_ev : ∀ᶠ s in 𝓝 t, ⟪x s - x t, h⟫ ≤ g s - g t :=
    hfin.mono fun s hs ↦ by
      have hle := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hh hs
      rw [innerₗ_apply_apply] at hle
      simp only [g]; linarith
  have hgx := hasDerivAt_iff_tendsto_slope_left_right.1 hdiff.hasDerivAt
  have hxx := hasDerivAt_iff_tendsto_slope_left_right.1 hx
  have hinner_cont : Continuous (fun w : H ↦ ⟪w, h⟫) := continuous_id.inner continuous_const
  have hge : ⟪v, h⟫ ≤ deriv g t := by
    refine le_of_tendsto_of_tendsto ((hinner_cont.tendsto v).comp hxx.2) hgx.2 ?_
    filter_upwards [nhdsWithin_le_nhds hsub_ev, self_mem_nhdsWithin] with s hs hst
    have hpos : 0 < (s - t)⁻¹ := inv_pos.2 (sub_pos.2 hst)
    simp only [Function.comp_apply, slope_def_module, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hs hpos.le
  have hle : deriv g t ≤ ⟪v, h⟫ := by
    refine le_of_tendsto_of_tendsto hgx.1 ((hinner_cont.tendsto v).comp hxx.1) ?_
    filter_upwards [nhdsWithin_le_nhds hsub_ev, self_mem_nhdsWithin] with s hs hst
    have hneg : (s - t)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hst)
    simp only [Function.comp_apply, slope_def_module, real_inner_smul_left]
    exact mul_le_mul_of_nonpos_left hs hneg.le
  have hderiv : deriv g t = ⟪v, h⟫ := le_antisymm hle hge
  exact hderiv ▸ hdiff.hasDerivAt

end PointwiseChainRule

/-! ### Brézis convex subdifferential chain rule -/

section BrezisChainRule

private lemma intervalIntegrable_norm_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x ξ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun u ↦ ‖ξ u‖ * ‖deriv x u‖) volume a b := by
  have hint_Icc : IntegrableOn (fun u ↦ ‖ξ u‖ * ‖deriv x u‖) (Icc a b) volume := by
    refine (hξ.norm.integrable_sq.add hdx.norm.integrable_sq).mono'
      (hξ.norm.aestronglyMeasurable.mul hdx.norm.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖ξ u‖ - ‖deriv x u‖)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hint_Icc.mono_set Ioc_subset_Icc_self

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

private lemma abs_sub_moreauEnvelope_le_integral_of_ae_differentiableAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t))
    {τ : ℝ≥0} (hτ : 0 < τ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) :
    |moreauEnvelope φ τ (x t) - moreauEnvelope φ τ (x s)| ≤
      ∫ u in s..t, ‖ξ u‖ * ‖deriv x u‖ := by
  have hsub_uIcc : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2
  have hsub_Ioc : Ioc s t ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  have hx_st : AbsolutelyContinuousOnInterval x s t := hx.mono hsub_uIcc
  have hV : ∀ᵐ u, u ∈ uIoc s t → HasDerivAt x (deriv x u) u := by
    have hx_diff' := hx_diff
    rw [ae_restrict_iff' measurableSet_Icc] at hx_diff'
    filter_upwards [hx_diff'] with u hu hmem
    exact (hu (hsub_Ioc (uIoc_of_le hst ▸ hmem))).hasDerivAt
  have hftc := hx_st.integral_fderiv_apply_eq_sub hV
    (contDiff_one_moreauEnvelope hφ hconv hlsc hτ)
  have hfderiv (u : ℝ) :
      fderiv ℝ (moreauEnvelope φ τ) (x u) (deriv x u) =
        ⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫ := by
    rw [(hasGradientAt_moreauEnvelope hφ hconv hlsc hτ (x u)).hasFDerivAt.fderiv]
    exact InnerProductSpace.toDual_apply_apply
  simp_rw [hfderiv] at hftc
  have hint_rhs : IntervalIntegrable (fun u ↦ ‖ξ u‖ * ‖deriv x u‖) volume s t :=
    (intervalIntegrable_norm_mul_norm hab hdx hξ).mono_set hsub_uIcc
  have hgrad_cont : Continuous (fun u ↦ (τ : ℝ)⁻¹ • (u - proximalMap φ τ u)) :=
    (lipschitzWith_smul_sub_proximalMap hφ hconv hlsc hτ).continuous
  have hdx_int : IntegrableOn (deriv x) (Ioc s t) volume :=
    (show IntegrableOn (deriv x) (Icc a b) volume from hdx.integrable one_le_two).mono_set
      hsub_Ioc
  have hint_lhs : IntervalIntegrable
      (fun u ↦ ⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫)
      volume s t := by
    have hcont :
        ContinuousOn (fun u ↦ (τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u))) (Icc s t) :=
      uIcc_of_le hst ▸ hgrad_cont.comp_continuousOn hx_st.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have haesm : AEStronglyMeasurable
        (fun u ↦ ⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫)
        (volume.restrict (Ioc s t)) :=
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).inner
        hdx_int.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine (hdx_int.norm.const_mul M).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    calc ‖⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫‖
        ≤ ‖(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u))‖ * ‖deriv x u‖ :=
          norm_inner_le_norm _ _
      _ ≤ M * ‖deriv x u‖ :=
          mul_le_mul_of_nonneg_right (hM u (Ioc_subset_Icc_self hu)) (norm_nonneg _)
  have hae_le : ∀ᵐ u ∂volume.restrict (Ioc s t),
      ‖⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫‖ ≤
        ‖ξ u‖ * ‖deriv x u‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioc hξ_sub] with u hu
    calc ‖⟪(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u)), deriv x u⟫‖
        ≤ ‖(τ : ℝ)⁻¹ • (x u - proximalMap φ τ (x u))‖ * ‖deriv x u‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖ξ u‖ * ‖deriv x u‖ :=
          mul_le_mul_of_nonneg_right
            (norm_smul_sub_proximalMap_le_of_mem_subdifferential hφ hconv hlsc hτ hu)
            (norm_nonneg _)
  rw [← hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  exact integral_mono_ae hint_lhs.1.norm hint_rhs.1 hae_le

/-- **Hilbert-space Brézis domain regularity.** On a complete real inner product space `H`, if `φ`
is proper, lower semicontinuous, and has convex real epigraph, `a < b`, `x` is absolutely continuous
and almost everywhere differentiable on `[a, b]` with `deriv x ∈ L²([a, b]; H)`, and
`ξ ∈ L²([a, b]; H)` satisfies `ξ t ∈ subdifferential (innerₗ H) φ (x t)` a.e. on `[a, b]`, then
`φ (x t) ≠ ⊤` for every `t ∈ [a, b]`. -/
theorem ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a < b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t))
    {t : ℝ} (ht : t ∈ Icc a b) : φ (x t) ≠ ⊤ := by
  have hne_zero : (volume.restrict (Icc a b)) ≠ 0 := by
    intro h0
    have hvol : volume (Icc a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ univ) h0
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have : NeZero (volume.restrict (Icc a b)) := ⟨hne_zero⟩
  obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ :
      ∃ t₀ ∈ Icc a b, ξ t₀ ∈ subdifferential (innerₗ H) φ (x t₀) :=
    (hξ_sub.and (ae_restrict_mem measurableSet_Icc)).exists.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have ht₀_top : φ (x t₀) ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ H) ht₀_sub
  have hint := intervalIntegrable_norm_mul_norm hab.le hdx hξ
  set B := (φ (x t₀)).toReal + ∫ u in a..b, ‖ξ u‖ * ‖deriv x u‖
  have hbound : ∀ τ : ℝ≥0, 0 < τ → moreauEnvelope φ τ (x t) ≤ B := fun τ hτ ↦ by
    have hle₀ := moreauEnvelope_le_toReal hφ hconv hlsc hτ ht₀_top
    have hdiff : |moreauEnvelope φ τ (x t) - moreauEnvelope φ τ (x t₀)| ≤
        ∫ u in a..b, ‖ξ u‖ * ‖deriv x u‖ := by
      rcases le_total t₀ t with hle | hle
      · exact (abs_sub_moreauEnvelope_le_integral_of_ae_differentiableAt
          hφ hconv hlsc hab.le hx hx_diff hdx hξ hξ_sub hτ
          ht₀_mem ht hle).trans (intervalIntegral.integral_mono_interval ht₀_mem.1 hle ht.2
          (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hint)
      · rw [abs_sub_comm]
        exact (abs_sub_moreauEnvelope_le_integral_of_ae_differentiableAt
          hφ hconv hlsc hab.le hx hx_diff hdx hξ hξ_sub hτ
          ht ht₀_mem hle).trans (intervalIntegral.integral_mono_interval ht.1 hle ht₀_mem.2
          (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hint)
    have h1 := (abs_le.1 hdiff).2
    simp only [B]; linarith
  intro htop
  have hdiv := (tendsto_atTop.1
    (tendsto_moreauEnvelope_atTop_of_eq_top hφ hconv hlsc htop)) (B + 1)
  obtain ⟨τ, hτ_ge, hτ_pos⟩ := (hdiv.and self_mem_nhdsWithin).exists
  linarith [hbound τ hτ_pos]

/-- **Hilbert-space Brézis absolute continuity of `t ↦ (φ (x t)).toReal`.** On a complete real
inner product space `H`, under the hypotheses of the Brézis chain rule on `[a, b]` (`a ≤ b`), the
real-valued composition `t ↦ (φ (x t)).toReal` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt
    (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact AbsolutelyContinuousOnInterval.rfl
  have hdom : ∀ t ∈ Icc a b, φ (x t) ≠ ⊤ := fun t ht ↦
    ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt
      hφ hconv hlsc hlt hx hx_diff hdx hξ hξ_sub ht
  have hint := intervalIntegrable_norm_mul_norm hab hdx hξ
  have hF_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ ∫ u in a..t, ‖ξ u‖ * ‖deriv x u‖) a b :=
    hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdist_le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (φ (x s)).toReal (φ (x t)).toReal ≤
        dist (∫ u in a..s, ‖ξ u‖ * ‖deriv x u‖)
          (∫ u in a..t, ‖ξ u‖ * ‖deriv x u‖) := by
    have hstep : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        |(φ (x t)).toReal - (φ (x s)).toReal| ≤ ∫ u in s..t, ‖ξ u‖ * ‖deriv x u‖ :=
      fun s hs t ht hst ↦ by
        have hlim :
            Tendsto (fun τ : ℝ≥0 ↦ |moreauEnvelope φ τ (x t) - moreauEnvelope φ τ (x s)|)
              (𝓝[>] 0) (𝓝 |(φ (x t)).toReal - (φ (x s)).toReal|) :=
          ((tendsto_moreauEnvelope_nhdsGT hφ hconv hlsc (hdom t ht)).sub
            (tendsto_moreauEnvelope_nhdsGT hφ hconv hlsc (hdom s hs))).abs
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦
          abs_sub_moreauEnvelope_le_integral_of_ae_differentiableAt
            hφ hconv hlsc hab hx hx_diff hdx hξ hξ_sub hτ hs ht hst)
    intro s hs t ht
    have hsub_s : uIcc a s ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hs)
    have hsub_t : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht)
    rw [Real.dist_eq, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hint.mono_set hsub_s) (hint.mono_set hsub_t)]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hst fun u _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hstep s hs t ht hst
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hts fun u _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hstep t ht s hs hts
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hF_ac
  rw [eventually_inf_principal]
  filter_upwards with E hE
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 := (hE.1 i hi).1
  have h2 := (hE.1 i hi).2
  rw [uIcc_of_le hab] at h1 h2
  exact hdist_le _ h1 _ h2

/-- **Hilbert-space Brézis almost-everywhere convex chain rule.** On a complete real inner product
space `H`, under the hypotheses of the Brézis chain rule on `[a, b]` (`a ≤ b`), for almost every
`t ∈ [a, b]` and every `h ∈ subdifferential (innerₗ H) φ (x t)`, the function
`s ↦ (φ (x s)).toReal` has derivative `⟪deriv x t, h⟫` at `t`. -/
theorem ae_hasDerivAt_toReal_comp_of_mem_subdifferential_of_ae_differentiableAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ h ∈ subdifferential (innerₗ H) φ (x t),
      HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪deriv x t, h⟫ t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hdom : ∀ t ∈ Icc a b, φ (x t) ≠ ⊤ := fun t ht ↦
    ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt
      hφ hconv hlsc hlt hx hx_diff hdx hξ hξ_sub ht
  have hcomp_ac :=
    absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt
      hφ hconv hlsc hab hx hx_diff hdx hξ hξ_sub
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hae_comp : ∀ᵐ t ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ (fun s ↦ (φ (x s)).toReal) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcomp_ac.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  filter_upwards [hae_Ioo, hx_diff, hae_comp] with t ht_Ioo hxt hct h hh
  have hfin : ∀ᶠ s in 𝓝 t, φ (x s) ≠ ⊤ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦ hdom s (Ioo_subset_Icc_self hs)
  exact hasDerivAt_comp_toReal_of_mem_subdifferential hxt.hasDerivAt hfin hct hh

/-- **Hilbert-space Brézis integral energy identity.** On a complete real inner product space `H`,
under the hypotheses of the Brézis chain rule on `[a, b]` (`a ≤ b`),
`(φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫`. -/
theorem integral_inner_deriv_eq_sub_of_mem_subdifferential_of_ae_differentiableAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    (φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫ := by
  have hcomp_ac :=
    absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt
      hφ hconv hlsc hab hx hx_diff hdx hξ hξ_sub
  rw [← hcomp_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hae :=
    ae_hasDerivAt_toReal_comp_of_mem_subdifferential_of_ae_differentiableAt
      hφ hconv hlsc hab hx hx_diff hdx hξ hξ_sub
  have hae' : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s ↦ (φ (x s)).toReal) t = ⟪deriv x t, ξ t⟫ := by
    filter_upwards [hae, hξ_sub] with t ht hξt
    exact (ht (ξ t) hξt).deriv
  rw [ae_restrict_iff' measurableSet_Icc] at hae'
  filter_upwards [hae'] with t ht hmem
  exact ht (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hmem))

/-- **Hilbert-space Brézis convex subdifferential chain rule (`[15, Lemme 3.3]`).** On any complete
real inner product space `H`, if `φ : H → EReal` is proper, lower semicontinuous, and has convex
real epigraph, `a < b`, `x : ℝ → H` is absolutely continuous and almost everywhere differentiable
on `[a, b]` with `deriv x ∈ L²([a, b]; H)`, and `ξ ∈ L²([a, b]; H)` satisfies
`ξ t ∈ subdifferential (innerₗ H) φ (x t)` almost everywhere on `[a, b]`, then:
1. `φ (x t) ≠ ⊤` for all `t ∈ [a, b]`,
2. `t ↦ (φ (x t)).toReal` is absolutely continuous on `[a, b]`,
3. for almost every `t ∈ [a, b]` and every `h ∈ subdifferential (innerₗ H) φ (x t)`,
   `s ↦ (φ (x s)).toReal` has derivative `⟪deriv x t, h⟫` at `t`,
4. `(φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫`. -/
theorem brezis_convex_chain_rule_of_ae_differentiableAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a < b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    (∀ t ∈ Icc a b, φ (x t) ≠ ⊤) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ h ∈ subdifferential (innerₗ H) φ (x t),
        HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪deriv x t, h⟫ t) ∧
      (φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫ :=
  ⟨fun _ ht ↦
      ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt
        hφ hconv hlsc hab hx hx_diff hdx hξ hξ_sub ht,
    absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt
      hφ hconv hlsc hab.le hx hx_diff hdx hξ hξ_sub,
    ae_hasDerivAt_toReal_comp_of_mem_subdifferential_of_ae_differentiableAt
      hφ hconv hlsc hab.le hx hx_diff hdx hξ hξ_sub,
    integral_inner_deriv_eq_sub_of_mem_subdifferential_of_ae_differentiableAt
      hφ hconv hlsc hab.le hx hx_diff hdx hξ hξ_sub⟩

/-- **Hilbert-space Brézis convex subdifferential chain rule for Bochner `W^{1,2}` curves.** On any
complete real inner product space `H`, if `x t - x a = ∫ s in a..t, v s` for all `t ∈ [a, b]`
(`a < b`) with `v ∈ L²([a, b]; H)` and `ξ ∈ L²([a, b]; H)` satisfies
`ξ t ∈ subdifferential (innerₗ H) φ (x t)` almost everywhere on `[a, b]`, then `x` is automatically
absolutely continuous and almost everywhere differentiable on `[a, b]` with `deriv x =ᵐ v`, and all
four conclusions of Brézis's chain rule hold without any finite-dimensionality or separate
differentiability assumption. -/
theorem brezis_convex_chain_rule_of_sub_eq_intervalIntegral (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a < b) {x v ξ : ℝ → H}
    (hx_int : ∀ t ∈ Icc a b, x t - x a = ∫ s in a..t, v s)
    (hv : MemLp v 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    AbsolutelyContinuousOnInterval x a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t) ∧
      (∀ t ∈ Icc a b, φ (x t) ≠ ⊤) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ h ∈ subdifferential (innerₗ H) φ (x t),
        HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪v t, h⟫ t) ∧
      (φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪v t, ξ t⟫ := by
  have hv_int : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact (show IntegrableOn v (Icc a b) volume from hv.integrable one_le_two).mono_set
      Ioc_subset_Icc_self
  have hx_eq : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, v s := fun t ht ↦
    eq_add_of_sub_eq' (hx_int t ht)
  have hx_ac : AbsolutelyContinuousOnInterval x a b := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x a) a b :=
      (LipschitzWith.const (x a)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hconst.add (hv_int.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc)).congr fun t ht ↦ (hx_eq t (uIcc_of_le hab.le ▸ ht)).symm
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hae_ldt : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ ∫ u in a..s, v u) (v t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hv_int.ae_hasDerivAt_integral] with t ht hmem
    exact ht (uIcc_of_le hab.le ▸ hmem) a left_mem_uIcc
  have hx_hasDeriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t := by
    filter_upwards [hae_Ioo, hae_ldt] with t ht_Ioo ht_int
    have hcongr : x =ᶠ[𝓝 t] fun s ↦ x a + ∫ u in a..s, v u :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
        hx_eq s (Ioo_subset_Icc_self hs)
    exact ((hasDerivAt_const t (x a)).add ht_int |>.congr_of_eventuallyEq hcongr).congr_deriv
      (zero_add (v t))
  have hx_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t :=
    hx_hasDeriv.mono fun _ ht ↦ ht.differentiableAt
  have hv_ae : v =ᵐ[volume.restrict (Icc a b)] deriv x :=
    hx_hasDeriv.mono fun _ ht ↦ ht.deriv.symm
  have hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)) := hv.ae_eq hv_ae
  obtain ⟨hdom, hac, hae_chain, hint_eq⟩ :=
    brezis_convex_chain_rule_of_ae_differentiableAt hφ hconv hlsc hab hx_ac hx_diff hdx hξ hξ_sub
  refine ⟨hx_ac, hx_hasDeriv, hdom, hac, ?_, ?_⟩
  · filter_upwards [hae_chain, hv_ae] with t ht hvt h hh
    simpa only [hvt] using ht h hh
  · rw [hint_eq]
    refine intervalIntegral.integral_congr_ae ?_
    have hv_ae' := hv_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hv_ae'
    filter_upwards [hv_ae'] with t ht hmem
    rw [ht (Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ hmem))]

end CompleteHilbert

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {φ : H → EReal}

private lemma ae_differentiableAt_of_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → H} (hx : AbsolutelyContinuousOnInterval x a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ x t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact ht (uIcc_of_le hab ▸ hmem)

/-- **Brézis domain regularity.** On a finite-dimensional real inner product space `H`, if `φ` is
proper, lower semicontinuous, and has convex real epigraph, `a < b`, `x` is absolutely continuous
on `[a, b]` with `deriv x ∈ L²([a, b]; H)`, and `ξ ∈ L²([a, b]; H)` satisfies
`ξ t ∈ subdifferential (innerₗ H) φ (x t)` a.e. on `[a, b]`, then `φ (x t) ≠ ⊤` for every
`t ∈ [a, b]`. -/
theorem ne_top_of_mem_subdifferential_ae (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a < b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t))
    {t : ℝ} (ht : t ∈ Icc a b) : φ (x t) ≠ ⊤ :=
  ne_top_of_mem_subdifferential_ae_of_ae_differentiableAt hφ hconv hlsc hab hx
    (ae_differentiableAt_of_absolutelyContinuousOnInterval hab.le hx) hdx hξ hξ_sub ht

/-- **Brézis absolute continuity of `t ↦ (φ (x t)).toReal`.** Under the hypotheses of the
Brézis chain rule on `[a, b]` (`a ≤ b`), the real-valued composition `t ↦ (φ (x t)).toReal` is
absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_toReal_comp_of_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) a b :=
  absolutelyContinuousOnInterval_toReal_comp_of_ae_differentiableAt
    hφ hconv hlsc hab hx (ae_differentiableAt_of_absolutelyContinuousOnInterval hab hx)
    hdx hξ hξ_sub

/-- **Brézis almost-everywhere convex chain rule.** Under the hypotheses of the Brézis chain rule
on `[a, b]` (`a ≤ b`), for almost every `t ∈ [a, b]` and every
`h ∈ subdifferential (innerₗ H) φ (x t)`, the function `s ↦ (φ (x s)).toReal` has derivative
`⟪deriv x t, h⟫` at `t`. -/
theorem ae_hasDerivAt_toReal_comp_of_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ h ∈ subdifferential (innerₗ H) φ (x t),
      HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪deriv x t, h⟫ t :=
  ae_hasDerivAt_toReal_comp_of_mem_subdifferential_of_ae_differentiableAt
    hφ hconv hlsc hab hx (ae_differentiableAt_of_absolutelyContinuousOnInterval hab hx)
    hdx hξ hξ_sub

/-- **Brézis integral energy identity.** Under the hypotheses of the Brézis chain rule on `[a, b]`
(`a ≤ b`), `(φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫`. -/
theorem integral_inner_deriv_eq_sub_of_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a ≤ b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    (φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫ :=
  integral_inner_deriv_eq_sub_of_mem_subdifferential_of_ae_differentiableAt
    hφ hconv hlsc hab hx (ae_differentiableAt_of_absolutelyContinuousOnInterval hab hx)
    hdx hξ hξ_sub

/-- **Brézis convex subdifferential chain rule.** On a finite-dimensional real inner product space
`H`, if `φ : H → EReal` is proper, lower semicontinuous, and has convex real epigraph, `a < b`,
`x : ℝ → H` is absolutely continuous on `[a, b]` with `deriv x ∈ L²([a, b]; H)`, and
`ξ ∈ L²([a, b]; H)` satisfies `ξ t ∈ subdifferential (innerₗ H) φ (x t)` almost everywhere
on `[a, b]`, then:
1. `φ (x t) ≠ ⊤` for all `t ∈ [a, b]`,
2. `t ↦ (φ (x t)).toReal` is absolutely continuous on `[a, b]`,
3. for almost every `t ∈ [a, b]` and every `h ∈ subdifferential (innerₗ H) φ (x t)`,
   `s ↦ (φ (x s)).toReal` has derivative `⟪deriv x t, h⟫` at `t`,
4. `(φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫`. -/
theorem brezis_convex_chain_rule (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (hab : a < b) {x ξ : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdx : MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Icc a b)))
    (hξ_sub : ∀ᵐ t ∂volume.restrict (Icc a b),
      ξ t ∈ subdifferential (innerₗ H) φ (x t)) :
    (∀ t ∈ Icc a b, φ (x t) ≠ ⊤) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ h ∈ subdifferential (innerₗ H) φ (x t),
        HasDerivAt (fun s ↦ (φ (x s)).toReal) ⟪deriv x t, h⟫ t) ∧
      (φ (x b)).toReal - (φ (x a)).toReal = ∫ t in a..b, ⟪deriv x t, ξ t⟫ :=
  brezis_convex_chain_rule_of_ae_differentiableAt hφ hconv hlsc hab hx
    (ae_differentiableAt_of_absolutelyContinuousOnInterval hab.le hx) hdx hξ hξ_sub

end FiniteDimensional

end BrezisChainRule

/-! ### Extended-real Bochner Jensen's inequality via continuous affine minorants -/

section BochnerJensen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Extended-real Bochner Jensen's inequality for probability measures.** On a real Banach space
`E`, if `φ : E → EReal` has convex real epigraph, is lower semicontinuous, and never takes `⊥`, and
`x : Ω → E` is Bochner integrable with respect to a probability measure `μ` with `φ (x ω) ≠ ⊤`
almost everywhere and `ω ↦ (φ (x ω)).toReal` integrable, then
`φ (∫ ω, x ω ∂μ) ≤ ((∫ ω, (φ (x ω)).toReal ∂μ : ℝ) : EReal)` (so in particular
`φ (∫ ω, x ω ∂μ) ≠ ⊤` and `(φ (∫ ω, x ω ∂μ)).toReal ≤ ∫ ω, (φ (x ω)).toReal ∂μ`). Unlike finite
domain-restricted Jensen inequalities, no continuity of `φ` on `dom φ` or closedness of `dom φ` is
required. -/
theorem ereal_integral_le_coe_integral_toReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ z, φ z ≠ ⊥) {x : Ω → E} (hx : Integrable x μ)
    (hdom : ∀ᵐ ω ∂μ, φ (x ω) ≠ ⊤) (hφx : Integrable (fun ω ↦ (φ (x ω)).toReal) μ) :
    φ (∫ ω, x ω ∂μ) ≤ ((∫ ω, (φ (x ω)).toReal ∂μ : ℝ) : EReal) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
  obtain ⟨ℓ, c, hle, heq⟩ := exists_affine_le_of_lt hconv hlsc hbot hr
  have hint_aff : Integrable (fun ω ↦ ℓ (x ω) + c) μ :=
    (ℓ.integrable_comp hx).add (integrable_const c)
  have hae_le : ∀ᵐ ω ∂μ, ℓ (x ω) + c ≤ (φ (x ω)).toReal := by
    filter_upwards [hdom] with ω hω
    have h1 := hle (x ω)
    rw [← EReal.coe_toReal hω (hbot (x ω))] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hint_le : ∫ ω, (ℓ (x ω) + c) ∂μ ≤ ∫ ω, (φ (x ω)).toReal ∂μ :=
    integral_mono_ae hint_aff hφx hae_le
  have hint_eval : ∫ ω, (ℓ (x ω) + c) ∂μ = r := by
    rw [integral_add (ℓ.integrable_comp hx) (integrable_const c), ℓ.integral_comp_comm hx,
      integral_const, probReal_univ, one_smul, heq]
  exact EReal.coe_le_coe_iff.2 (hint_eval ▸ hint_le)

/-- **Extended-real weighted interval Bochner Jensen's inequality.** On a real Banach space `E`, let
`φ : E → EReal` have convex real epigraph, be lower semicontinuous, and never take `⊥`. Let `a ≤ b`,
let `w : ℝ → ℝ` be interval integrable on `[a, b]` with `0 ≤ w` a.e. on `(a, b]` and
`0 < ∫ s in a..b, w s`, and let `x : ℝ → E` satisfy that `s ↦ w s • x s` and
`s ↦ w s * (φ (x s)).toReal` are interval integrable on `[a, b]` with `φ (x s) ≠ ⊤` a.e. on
`(a, b]`. Then the ergodic average `x̄ := (∫ s in a..b, w s)⁻¹ • ∫ s in a..b, w s • x s` satisfies
`φ x̄ ≤ (((∫ s in a..b, w s)⁻¹ * ∫ s in a..b, w s * (φ (x s)).toReal : ℝ) : EReal)`. -/
theorem ereal_smul_intervalIntegral_le_coe {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ z, φ z ≠ ⊥) {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} {x : ℝ → E}
    (hw_int : IntervalIntegrable w volume a b)
    (hw_nonneg : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ w s)
    (hw_pos : 0 < ∫ s in a..b, w s)
    (hwx_int : IntervalIntegrable (fun s ↦ w s • x s) volume a b)
    (hdom : ∀ᵐ s ∂volume.restrict (Ioc a b), φ (x s) ≠ ⊤)
    (hwφ_int : IntervalIntegrable (fun s ↦ w s * (φ (x s)).toReal) volume a b) :
    φ ((∫ s in a..b, w s)⁻¹ • ∫ s in a..b, w s • x s) ≤
      (((∫ s in a..b, w s)⁻¹ * ∫ s in a..b, w s * (φ (x s)).toReal : ℝ) : EReal) := by
  set W := ∫ s in a..b, w s
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
  obtain ⟨ℓ, c, hle, heq⟩ := exists_affine_le_of_lt hconv hlsc hbot hr
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (w s • x s)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hwx_int ⊢
    exact ℓ.integrable_comp hwx_int
  have hint_aff : IntervalIntegrable (fun s ↦ w s * (ℓ (x s) + c)) volume a b := by
    have heq_fn : (fun s ↦ w s * (ℓ (x s) + c)) = fun s ↦ ℓ (w s • x s) + c * w s := by
      ext s; rw [map_smul, smul_eq_mul]; ring
    rw [heq_fn]
    exact hℓ_int.add (hw_int.const_mul c)
  have hae_le : ∀ᵐ s ∂volume.restrict (Ioc a b),
      w s * (ℓ (x s) + c) ≤ w s * (φ (x s)).toReal := by
    filter_upwards [hw_nonneg, hdom] with s hws hs_top
    have h1 := hle (x s)
    rw [← EReal.coe_toReal hs_top (hbot (x s))] at h1
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 h1) hws
  have hint_le : ∫ s in a..b, w s * (ℓ (x s) + c) ≤ ∫ s in a..b, w s * (φ (x s)).toReal := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_aff hwφ_int
    exact integral_mono_ae hint_aff hwφ_int hae_le
  have hℓ_comm : ∫ s in a..b, ℓ (w s • x s) = ℓ (∫ s in a..b, w s • x s) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hwx_int
    exact ℓ.integral_comp_comm hwx_int
  have hint_eval : W⁻¹ * ∫ s in a..b, w s * (ℓ (x s) + c) = r := by
    have heq_fn : (fun s ↦ w s * (ℓ (x s) + c)) = fun s ↦ ℓ (w s • x s) + c * w s := by
      ext s; rw [map_smul, smul_eq_mul]; ring
    rw [heq_fn, intervalIntegral.integral_add hℓ_int (hw_int.const_mul c), hℓ_comm,
      intervalIntegral.integral_const_mul]
    have hmap : W⁻¹ * ℓ (∫ s in a..b, w s • x s) = ℓ (W⁻¹ • ∫ s in a..b, w s • x s) := by
      rw [map_smul, smul_eq_mul]
    calc W⁻¹ * (ℓ (∫ s in a..b, w s • x s) + c * W)
        = W⁻¹ * ℓ (∫ s in a..b, w s • x s) + c * (W⁻¹ * W) := by ring
      _ = ℓ (W⁻¹ • ∫ s in a..b, w s • x s) + c := by
          rw [hmap, inv_mul_cancel₀ hw_pos.ne', mul_one]
      _ = r := heq
  exact EReal.coe_le_coe_iff.2
    (hint_eval ▸ mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hw_pos.le))

end BochnerJensen

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `brezis_convex_chain_rule`: on `ℝ` with `φ u = (u ^ 2 / 2 : EReal)`,
`x t = t`, and `ξ t = t` on `[0, 1]`, all hypotheses hold and the chain rule yields the nontrivial
energy increment
`(φ (x 1)).toReal - (φ (x 0)).toReal = ∫ t in 0..1, ⟪deriv x t, ξ t⟫ = 1 / 2`. -/
theorem exists_nontrivial_brezis_convex_chain_rule :
    ∃ (φ : ℝ → EReal) (x ξ : ℝ → ℝ),
      IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      AbsolutelyContinuousOnInterval x 0 1 ∧
      MemLp (deriv x) 2 (volume.restrict (Icc 0 1)) ∧
      MemLp ξ 2 (volume.restrict (Icc 0 1)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1), ξ t ∈ subdifferential (innerₗ ℝ) φ (x t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ (x t) ≠ ⊤) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) 0 1 ∧
      (φ (x 1)).toReal - (φ (x 0)).toReal = ∫ t in (0 : ℝ)..1, ⟪deriv x t, ξ t⟫ ∧
      (φ (x 1)).toReal - (φ (x 0)).toReal = 1 / 2 := by
  let φ : ℝ → EReal := fun u ↦ ((u ^ 2 / 2 : ℝ) : EReal)
  have hφ_eq : φ = fun u : ℝ ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext u; simp [φ]
  have hφ : IsProper φ := hφ_eq ▸ isProper_half_norm_sq
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} :=
    hφ_eq ▸ convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φ := hφ_eq ▸ lowerSemicontinuous_half_norm_sq
  have hx_ac : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 1 :=
    (LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
  have hdx_eq : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ (hasDerivAt_id t).deriv
  have hdx : MemLp (deriv (id : ℝ → ℝ)) 2 (volume.restrict (Icc 0 1)) := by
    rw [hdx_eq]; exact memLp_const 1
  have hξ : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Icc 0 1)) := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [id_eq, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hξ_sub : ∀ᵐ t ∂volume.restrict (Icc 0 1), t ∈ subdifferential (innerₗ ℝ) φ t :=
    Eventually.of_forall fun t ↦ by
      rw [mem_subdifferential_coe_iff]
      intro y
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (y - t)]
  obtain ⟨hdom, hac, -, hint⟩ :=
    brezis_convex_chain_rule hφ hconv hlsc zero_lt_one hx_ac hdx hξ hξ_sub
  refine ⟨φ, id, id, hφ, hconv, hlsc, hx_ac, hdx, hξ, hξ_sub, hdom, hac, hint, ?_⟩
  simp only [id_eq, φ, EReal.toReal_coe]
  norm_num

/-- Infinite-dimensional non-vacuity witness for
`brezis_convex_chain_rule_of_sub_eq_intervalIntegral`: on the infinite-dimensional real Hilbert
space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` with `φ u = (‖u‖ ^ 2 / 2 : EReal)`, `v t = e₀`,
`x t = t • e₀`, and `ξ t = t • e₀` on `[0, 1]`, all hypotheses hold without finite-dimensionality
and yield `(φ (x 1)).toReal - (φ (x 0)).toReal = ∫ t in 0..1, ⟪v t, ξ t⟫ = 1 / 2`. -/
theorem exists_infiniteDimensional_brezis_convex_chain_rule :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (φ : lp (fun _ : ℕ ↦ ℝ) 2 → EReal)
      (x v ξ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
      IsProper φ ∧
      Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t - x 0 = ∫ s in (0 : ℝ)..t, v s) ∧
      MemLp v 2 (volume.restrict (Icc 0 1)) ∧
      MemLp ξ 2 (volume.restrict (Icc 0 1)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1),
        ξ t ∈ subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) φ (x t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ (x t) ≠ ⊤) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (x t)).toReal) 0 1 ∧
      (φ (x 1)).toReal - (φ (x 0)).toReal = ∫ t in (0 : ℝ)..1, ⟪v t, ξ t⟫ ∧
      (φ (x 1)).toReal - (φ (x 0)).toReal = 1 / 2 := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hnot_fd : ¬ FiniteDimensional ℝ H := by
    intro hfd
    have hli : LinearIndependent ℝ (fun i : ℕ ↦ (lp.single 2 i (1 : ℝ) : H)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have h0 : ((∑ j ∈ s, g j • (lp.single 2 j (1 : ℝ) : H) : H) : ℕ → ℝ) i = 0 := by
        rw [hg]; rfl
      rw [FunLike.coe_sum, Finset.sum_apply] at h0
      have hsum : (∑ j ∈ s, ((g j • (lp.single 2 j (1 : ℝ) : H) : H) : ℕ → ℝ) i) = g i := by
        rw [Finset.sum_eq_single i]
        · simp [lp.single_apply]
        · intro j _ hji
          simp [lp.single_apply, hji.symm]
        · intro hi_not
          exact absurd hi hi_not
      linarith
    exact Infinite.not_finite hli.finite
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  let φ : H → EReal := fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
  let x : ℝ → H := fun t ↦ t • e₀
  let v : ℝ → H := fun _ ↦ e₀
  have hφ : IsProper φ := isProper_half_norm_sq
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_half_norm_sq
  have hx_int : ∀ t ∈ Icc (0 : ℝ) 1, x t - x 0 = ∫ _ in (0 : ℝ)..t, v 0 := fun t _ ↦ by
    simp [x, v]
  have hv : MemLp v 2 (volume.restrict (Icc 0 1)) := memLp_const e₀
  have hξ : MemLp x 2 (volume.restrict (Icc 0 1)) := by
    refine MemLp.of_bound (continuous_id.smul continuous_const).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hξ_sub : ∀ᵐ t ∂volume.restrict (Icc 0 1), x t ∈ subdifferential (innerₗ H) φ (x t) :=
    Eventually.of_forall fun t ↦ by
      rw [mem_subdifferential_coe_iff]
      intro y
      simp only [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ ‖y - x t‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
  obtain ⟨-, -, hdom, hac, -, hint⟩ :=
    brezis_convex_chain_rule_of_sub_eq_intervalIntegral
      hφ hconv hlsc zero_lt_one hx_int hv hξ hξ_sub
  refine ⟨hnot_fd, φ, x, v, x, hφ, hconv, hlsc, hx_int, hv, hξ, hξ_sub, hdom, hac, hint, ?_⟩
  simp only [φ, x, zero_smul, norm_zero, one_smul, he₀_norm, EReal.toReal_coe]
  norm_num

/-- Sharpness witness for the almost-everywhere quantifier in `brezis_convex_chain_rule`: on `ℝ`
with `φ u = (|u| : EReal)` and `x t = t - 1` on `[0, 2]`, all hypotheses of the chain rule hold and
`0 ∈ subdifferential (innerₗ ℝ) φ (x 1)` at the interior point `1 ∈ (0, 2)`, yet
`s ↦ (φ (x s)).toReal` is not differentiable at `1`. -/
theorem exists_not_differentiableAt_toReal_comp_of_mem_subdifferential :
    ∃ (φ : ℝ → EReal) (x ξ : ℝ → ℝ),
      IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      AbsolutelyContinuousOnInterval x 0 2 ∧
      MemLp (deriv x) 2 (volume.restrict (Icc 0 2)) ∧
      MemLp ξ 2 (volume.restrict (Icc 0 2)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 2), ξ t ∈ subdifferential (innerₗ ℝ) φ (x t)) ∧
      (1 : ℝ) ∈ Ioo 0 2 ∧
      (0 : ℝ) ∈ subdifferential (innerₗ ℝ) φ (x 1) ∧
      ¬ DifferentiableAt ℝ (fun s ↦ (φ (x s)).toReal) 1 := by
  let φ : ℝ → EReal := fun u ↦ ((|u| : ℝ) : EReal)
  let x : ℝ → ℝ := fun t ↦ t - 1
  let ξ : ℝ → ℝ := fun t ↦ if t < 1 then -1 else 1
  have hφ : IsProper φ := isProper_coe abs
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, φ, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    calc |a * p₁.1 + b * p₂.1|
        ≤ |a * p₁.1| + |b * p₂.1| := abs_add_le _ _
      _ = a * |p₁.1| + b * |p₂.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * p₁.2 + b * p₂.2 := by gcongr
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hx_ac : AbsolutelyContinuousOnInterval x 0 2 :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
      simp [x, Real.dist_eq]).lipschitzOnWith.absolutelyContinuousOnInterval
  have hx_deriv : ∀ t, HasDerivAt x 1 t := fun t ↦ (hasDerivAt_id t).sub_const 1
  have hdx : MemLp (deriv x) 2 (volume.restrict (Icc 0 2)) := by
    rw [show deriv x = fun _ ↦ (1 : ℝ) from funext fun t ↦ (hx_deriv t).deriv]
    exact memLp_const 1
  have hξ : MemLp ξ 2 (volume.restrict (Icc 0 2)) := by
    refine MemLp.of_bound
      (stronglyMeasurable_const.ite measurableSet_Iio stronglyMeasurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ξ]; split_ifs <;> norm_num
  have hmem_zero : ∀ w : ℝ, |w| ≤ 1 → w ∈ subdifferential (innerₗ ℝ) φ 0 := by
    intro w hw
    rw [mem_subdifferential_coe_iff]
    intro y
    simp only [abs_zero, zero_add, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    calc w * y ≤ |w * y| := le_abs_self _
      _ = |w| * |y| := abs_mul w y
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hw (abs_nonneg y)
      _ = |y| := one_mul _
  have hξ_sub :
      ∀ᵐ t ∂volume.restrict (Icc 0 2), ξ t ∈ subdifferential (innerₗ ℝ) φ (x t) :=
    Eventually.of_forall fun t ↦ by
      rw [mem_subdifferential_coe_iff]
      intro y
      simp only [x, ξ, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      split_ifs with ht
      · rw [abs_of_neg (sub_neg.2 ht)]; linarith [neg_le_abs y]
      · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 ht))]; linarith [le_abs_self y]
  have hx1 : x 1 = 0 := by simp [x]
  have hnot_diff : ¬ DifferentiableAt ℝ (fun s ↦ (φ (x s)).toReal) 1 := fun hdiff ↦ by
    have hfin : ∀ᶠ s in 𝓝 (1 : ℝ), φ (x s) ≠ ⊤ :=
      Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
    have h1 := hasDerivAt_comp_toReal_of_mem_subdifferential (hx_deriv 1) hfin hdiff
      (hx1.symm ▸ hmem_zero 1 (by norm_num))
    have h2 := hasDerivAt_comp_toReal_of_mem_subdifferential (hx_deriv 1) hfin hdiff
      (hx1.symm ▸ hmem_zero (-1) (by norm_num))
    have heq := h1.unique h2
    simp only [RCLike.inner_apply, conj_trivial] at heq
    norm_num at heq
  refine ⟨φ, x, ξ, hφ, hconv, hlsc, hx_ac, hdx, hξ, hξ_sub,
    ⟨by norm_num, by norm_num⟩, ?_, hnot_diff⟩
  exact hx1.symm ▸ hmem_zero 0 (by norm_num)

end Witnesses

end TauCeti

end

end
