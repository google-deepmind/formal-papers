/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.CaratheodoryKato
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.EllipticPDE.QuasilinearCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTestFunc
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Ball Sobolev Inequality, Logarithmic BMO Crossover, and Moser Iteration for Carathéodory
`p`-Elliptic Supersolutions

Under standard Lean axioms, this module establishes the Moser–Trudinger iteration machinery for
local weak supersolutions $-\mathrm{div}\, A(x, \nabla u) \ge a$ of Carathéodory $p$-elliptic
inequalities across the full range $1 < p < \infty$:

1. **Sobolev gain exponent**: `caratheodoryGain N p = 2 N / (2 N - min p N)` satisfies
   `1 < caratheodoryGain N p` and `p⁻¹ - (caratheodoryGain N p * p)⁻¹ < N⁻¹` for all `N ≥ 1` and
   `p > 1`.
2. **General-exponent ball Sobolev inequality**: `caratheodory_sobolev_ball_mul_comp` lifts
   localized compositions `η * Φ(u)` from `IsLocW1pOn` to `W^{1,p}_0(B)` via
   `TauCeti.W1p.normedBumpL` and proves the sharp scale-invariant ball Sobolev inequality for
   every exponent `s ≥ p` with `p⁻¹ - s⁻¹ < N⁻¹`.
3. **Logarithmic BMO + John–Nirenberg crossover**: `caratheodory_log_crossover` establishes
   uniform `BMO` control of `log (u + ε)` via `caratheodory_negPow_caccioppoli` at `β = p - 1`
   and deduces the John–Nirenberg product bound on `B(y, 4 ρ)`.
4. **Negative and positive Moser iterations**: `caratheodory_negMoser` iterates negative powers
   from `L^{q₀}` to `L^∞`, and `caratheodory_posMoser_iter_of_le` iterates positive powers up to
   any target exponent `q_tgt > γ_top` with `p⁻¹ - (p * (q_tgt / γ_top))⁻¹ < N⁻¹`.

## Main declarations

* `EllipticPDE.caratheodoryGain`, `EllipticPDE.one_lt_caratheodoryGain`,
  `EllipticPDE.caratheodoryGain_inv_sub_lt`
* `EllipticPDE.caratheodory_sobolev_ball_mul_comp`
* `EllipticPDE.caratheodory_log_crossover`
* `EllipticPDE.caratheodory_negMoser`
* `EllipticPDE.caratheodory_posMoser_iter_of_le`

## References

* A. A. Kon'kov, A. E. Shishkov, *On global solutions of quasilinear second-order elliptic
  inequalities*, arXiv:2401.07095 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

open TauCeti

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Sobolev Gain Exponent and Local Sobolev Lifting Helpers -/

section Helpers

/-- Sobolev gain factor `2 N / (2 N - min p N)` used in Moser iteration for all `1 < p < ∞` and
`N ≥ 1`. -/
def caratheodoryGain (N : ℕ) (p : ℝ) : ℝ :=
  2 * (N : ℝ) / (2 * (N : ℝ) - min p (N : ℝ))

/-- Definitional equality for `caratheodoryGain`. -/
theorem caratheodoryGain_def (N : ℕ) (p : ℝ) :
    caratheodoryGain N p = 2 * (N : ℝ) / (2 * (N : ℝ) - min p (N : ℝ)) := by rfl

/-- For `N ≥ 1` and `1 < p`, `caratheodoryGain N p` is strictly greater than `1`. -/
theorem one_lt_caratheodoryGain {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) :
    1 < caratheodoryGain N p := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hm_pos : 0 < min p (N : ℝ) := lt_min (zero_lt_one.trans hp1) (by linarith)
  have hm_le : min p (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
  have hden : 0 < 2 * (N : ℝ) - min p (N : ℝ) := by linarith
  rw [caratheodoryGain, one_lt_div hden]; linarith

/-- The Sobolev gain `caratheodoryGain N p` satisfies the strict subcritical gap
`p⁻¹ - (caratheodoryGain N p * p)⁻¹ < N⁻¹`. -/
theorem caratheodoryGain_inv_sub_lt {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) :
    p⁻¹ - (caratheodoryGain N p * p)⁻¹ < (N : ℝ)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hm_le_p : min p (N : ℝ) ≤ p := min_le_left _ _
  have hm_le_N : min p (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
  have hden : (2 * (N : ℝ) - min p (N : ℝ)) ≠ 0 := by linarith
  have hdiff : p⁻¹ - (caratheodoryGain N p * p)⁻¹ = min p (N : ℝ) / (2 * (N : ℝ) * p) := by
    dsimp only [caratheodoryGain]; field_simp [hp0.ne', hN0.ne', hden]; ring
  rw [hdiff]
  calc min p (N : ℝ) / (2 * (N : ℝ) * p)
      ≤ p / (2 * (N : ℝ) * p) := div_le_div_of_nonneg_right hm_le_p (by positivity)
    _ = 1 / (2 * (N : ℝ)) := by field_simp [hp0.ne', hN0.ne']
    _ < (N : ℝ)⁻¹ := by rw [one_div]; exact inv_strictAnti₀ hN0 (by linarith)

private lemma ae_open_eq_zero_of_ae_zero {N : ℕ} {U : Set ℝ^[N]} (hU : IsOpen U)
    {φ : ℝ^[N] → ℝ} (hcont : Continuous φ) (hzero : ∀ᵐ x ∂volume, x ∈ U → φ x = 0)
    {x : ℝ^[N]} (hx : x ∈ U) : φ x = 0 := by
  by_contra hne
  have hpos : 0 < volume {y : ℝ^[N] | y ∈ U ∧ φ y ≠ 0} :=
    (hU.inter (isOpen_ne_fun hcont continuous_const)).measure_pos volume ⟨x, hx, hne⟩
  exact hpos.ne' (measure_mono_null (t := {y : ℝ^[N] | ¬(y ∈ U → φ y = 0)})
    (fun _ hy h ↦ hy.2 (h hy.1)) (ae_iff.mp hzero))

private lemma aestronglyMeasurable_val_grad {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (hloc : IsLocW1pOn p Ω u grad_u) :
    AEStronglyMeasurable u (volume.restrict Ω) ∧
      AEStronglyMeasurable grad_u (volume.restrict Ω) := by
  have hgrad_eq : grad_u = fun x ↦
      (InnerProductSpace.toDual ℝ ℝ^[N]).symm (innerSL ℝ (grad_u x)) := by
    funext x; apply (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp; ext z
    simp [InnerProductSpace.toDual_symm_apply]
  obtain ⟨hweak, _⟩ := isLocW1pOn_iff.mp hloc
  refine ⟨hweak.locallyIntegrableOn.aestronglyMeasurable, ?_⟩
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp_aestronglyMeasurable
    hweak.locallyIntegrableOn_deriv.aestronglyMeasurable

private lemma memLp_top_of_restrict_eq_zero {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {V : Opens ℝ^[N]} {K : Set ℝ^[N]} (hKV : K ⊆ (V : Set ℝ^[N])) {p : ℝ≥0∞}
    {f : ℝ^[N] → F} (hfV : MemLp f p (volume.restrict V)) (hf0 : ∀ x ∉ K, f x = 0) :
    MemLp f p (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
  have heq : (V : Set ℝ^[N]).indicator f = f := by
    ext x; by_cases hx : x ∈ (V : Set ℝ^[N])
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf0 x fun h ↦ hx (hKV h)]
  rw [Opens.coe_top, Measure.restrict_univ, ← heq,
    memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet]
  exact hfV

private lemma memLp_and_hasWeakFDerivOn_comp {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {Ω V : Opens ℝ^[N]} (hVc : IsCompact (closure (V : Set ℝ^[N])))
    (hVΩ : closure (V : Set ℝ^[N]) ⊆ (Ω : Set ℝ^[N]))
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (hloc : IsLocW1pOn p Ω u grad_u)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L) :
    MemLp (fun x ↦ Φ (u x)) (ENNReal.ofReal p) (volume.restrict V) ∧
    MemLp (fun x ↦ deriv Φ (u x) • grad_u x) (ENNReal.ofReal p) (volume.restrict V) ∧
    HasWeakFDerivOn volume V (fun x ↦ Φ (u x)) (fun x ↦ innerSL ℝ (deriv Φ (u x) • grad_u x)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  obtain ⟨U, hUv, hUg⟩ := hloc.exists_w1p hp1 (V := V) hVc hVΩ
  let Ψ : ℝ → ℝ := fun t ↦ Φ t - Φ 0
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.sub contDiff_const
  have hΨ' : ∀ t, deriv Ψ t = deriv Φ t := fun t ↦ by
    simpa only [Ψ] using ((hΦ.differentiable one_ne_zero t).hasDerivAt.sub_const (Φ 0)).deriv
  have hΨ_nn : ∀ t, ‖deriv Ψ t‖₊ ≤ Real.toNNReal L := fun t ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL, coe_nnNorm, Real.norm_eq_abs, hΨ' t]
    exact hΦ' t
  have hV_fin : IsFiniteMeasure (volume.restrict (V : Set ℝ^[N])) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top⟩
  let W₁ := W1p.contDiffComp ENNReal.ofReal_ne_top hΨ hΨ_nn (sub_self (Φ 0)) U
  let W : W1p volume V (ENNReal.ofReal p) := W₁ + W1p.const (Φ 0)
  have hW_v : (W1p.value W : ℝ^[N] → ℝ) =ᵐ[volume.restrict V] fun x ↦ Φ (u x) := by
    filter_upwards [W1p.value_add_const_ae W₁ (Φ 0),
      W1p.value_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn (sub_self (Φ 0)) U, hUv]
      with x h1 h2 h3
    rw [h1, h2, h3]; dsimp only [Ψ]; ring
  have hW_g : (W1p.gradient W : ℝ^[N] → ℝ^[N]) =ᵐ[volume.restrict V]
      fun x ↦ deriv Φ (u x) • grad_u x := by
    rw [show W1p.gradient W = W1p.gradient W₁ from W1p.gradient_add_const W₁ (Φ 0)]
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn (sub_self (Φ 0)) U,
      hUv, hUg] with x h1 h2 h3
    rw [h1, h2, h3, hΨ']
  exact ⟨(Lp.memLp (W1p.value W)).ae_eq hW_v, (Lp.memLp (W1p.gradient W)).ae_eq hW_g,
    ((W1p.hasWeakFDerivOn W).congr_ae hW_v).congr_ae_deriv
      (hW_g.mono fun x hx ↦ congrArg (innerSL ℝ) hx)⟩

private lemma exists_w1p_top_mul_comp {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω B : Opens ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hloc : IsLocW1pOn p Ω u grad_u)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ (B : Set ℝ^[N])) (hηΩ : tsupport η ⊆ (Ω : Set ℝ^[N]))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L) :
    ∃ w : W1p volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p),
      (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] (fun x ↦ η x * Φ (u x)) ∧
      (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        (fun x ↦ η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x) ∧
      (∀ x ∉ tsupport η, η x * Φ (u x) = 0) ∧
      (∀ x ∉ tsupport η, η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x = 0) := by
  set K : Set ℝ^[N] := tsupport η
  obtain ⟨V₀, hV₀_open, hKV₀, hV₀U, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure hηc (Ω.isOpen.inter B.isOpen) (subset_inter hηΩ hηB)
  let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
  obtain ⟨hΦu_lp, hdΦg_lp, hΦu_weak⟩ :=
    memLp_and_hasWeakFDerivOn_comp hp1 (V := V) hV₀c (hV₀U.trans inter_subset_left) hloc hΦ hL hΦ'
  let f : ℝ^[N] → ℝ := fun x ↦ η x * Φ (u x)
  let gf : ℝ^[N] → ℝ^[N] := fun x ↦ η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x
  have hf_supp : ∀ x ∉ K, f x = 0 := fun x hx ↦ by simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hgf_supp : ∀ x ∉ K, gf x = 0 := fun x hx ↦ by
    have hgηx : ∇ η x = 0 := by
      rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h),
        map_zero]
    simp [gf, image_eq_zero_of_notMem_tsupport hx, hgηx]
  have hf_weak_top : HasWeakFDerivOn volume (⊤ : Opens ℝ^[N]) f (fun x ↦ innerSL ℝ (gf x)) := by
    have hf_weakV : HasWeakFDerivOn volume V f (fun x ↦ innerSL ℝ (gf x)) :=
      (hΦu_weak.contDiffOn_smul_of_ne_zero hη.contDiffOn one_ne_zero).congr_ae_deriv
        (Eventually.of_forall fun x ↦ by ext y; simp [gf, inner_gradient_left (𝕜 := ℝ), mul_comm])
    have hind := hf_weakV.indicator_of_isCompact hηc hKV₀ (Eventually.of_forall hf_supp)
      (Eventually.of_forall fun x hx ↦ by simp [hgf_supp x hx])
    refine (hind.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ (V : Set ℝ^[N])
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hf_supp x fun h ↦ hx (hKV₀ h)]
    · by_cases hx : x ∈ (V : Set ℝ^[N])
      · rw [indicator_of_mem hx]
      · dsimp only; rw [indicator_of_notMem hx, hgf_supp x fun h ↦ hx (hKV₀ h), map_zero]
  obtain ⟨M₀, hM₀_le⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hgη_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  obtain ⟨M₁, hM₁_le⟩ :=
    ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
  have hf_lpV : MemLp f (ENNReal.ofReal p) (volume.restrict V) :=
    (hΦu_lp.norm.const_mul (max M₀ 0)).mono'
      (hη.continuous.aestronglyMeasurable.restrict.mul hΦu_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM₀_le x).trans (le_max_left _ _)) (abs_nonneg _))
  have hgf_lpV : MemLp gf (ENNReal.ofReal p) (volume.restrict V) :=
    ((hdΦg_lp.norm.const_mul (max M₀ 0)).mono'
      (hη.continuous.aestronglyMeasurable.restrict.smul hdΦg_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖η x • (deriv Φ (u x) • grad_u x)‖ ≤ max M₀ 0 * ‖deriv Φ (u x) • grad_u x‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM₀_le x).trans (le_max_left _ _)) (norm_nonneg _))).add
      ((hΦu_lp.norm.const_mul (max M₁ 0)).mono'
        (hΦu_lp.aestronglyMeasurable.smul hgη_cont.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM₁_le x).trans (le_max_left _ _)) (abs_nonneg _)))
  have hgf_lp_top := memLp_top_of_restrict_eq_zero hKV₀ hgf_lpV hgf_supp
  obtain ⟨w, hw_v, hw_g⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_top_of_restrict_eq_zero hKV₀ hf_lpV hf_supp)
    (hgf_lp_top.of_le ((innerSL ℝ (E := ℝ^[N])).continuous.comp_aestronglyMeasurable
      hgf_lp_top.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)) hf_weak_top
  refine ⟨w, by simpa only [Opens.coe_top, Measure.restrict_univ] using hw_v, ?_,
    hf_supp, hgf_supp⟩
  refine (by simpa only [Opens.coe_top, Measure.restrict_univ] using hw_g :
    (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (InnerProductSpace.toDual ℝ ℝ^[N]).symm (innerSL ℝ (gf x))).mono fun x hx ↦ ?_
  rw [hx]; apply (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp; ext y
  simp [gf, InnerProductSpace.toDual_symm_apply, inner_gradient_left]

end Helpers

/-! ### 2. General-Exponent Ball Sobolev Inequality and Unified Moser Step -/

section BallSobolevAndMoserCore

/-- Scale-invariant ball Sobolev inequality for localized `C¹` compositions `η * Φ(u)` of a
locally `W^{1,p}` function `u` at any subcritical exponent `s ≥ p` satisfying
`p⁻¹ - s⁻¹ < N⁻¹`. -/
theorem caratheodory_sobolev_ball_mul_comp {N : ℕ} [NeZero N] {p s : ℝ}
    (hp1 : 1 < p) (hps : p ≤ s) (hδn : p⁻¹ - s⁻¹ < (N : ℝ)⁻¹) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]},
        IsLocW1pOn p Ω u grad_u →
        ∀ {x₀ : ℝ^[N]} {r : ℝ}, 0 < r →
        ∀ {η : ℝ^[N] → ℝ}, ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Metric.ball x₀ r → tsupport η ⊆ (Ω : Set ℝ^[N]) →
        ∀ {Φ : ℝ → ℝ}, ContDiff ℝ 1 Φ → ∀ {L : ℝ}, 0 ≤ L → (∀ t, |deriv Φ t| ≤ L) →
        (⨍⁻ x in Metric.ball x₀ r, ‖η x * Φ (u x)‖ₑ ^ s ∂volume) ^ (1 / s) ≤
          ENNReal.ofReal (C_S * r) *
            (⨍⁻ x in Metric.ball x₀ r,
              ‖η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x‖ₑ ^ p ∂volume) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs0 : 0 < s := hp0.trans_le hps
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  set δ : ℝ := p⁻¹ - s⁻¹
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (inv_anti₀ hp0 hps)
  have hδ_lt1 : δ < 1 := by
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    dsimp only [δ]; linarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  have hNδ_pos : 0 < (N : ℝ)⁻¹ - δ := sub_pos.mpr hδn
  set C_S : ℝ := (N : ℝ)⁻¹ * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
  refine ⟨C_S, by dsimp only [C_S]; positivity, ?_⟩
  intro Ω u grad_u hloc x₀ r hr η hη hηc hηB hηΩ Φ hΦ L hL hΦ'
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  let B : Opens ℝ^[N] := ⟨Metric.ball x₀ r, isOpen_ball⟩
  obtain ⟨w, hw_v, hw_g, hf_supp, hgf_supp⟩ :=
    exists_w1p_top_mul_comp hp1.le hloc hη hηc (B := B) hηB hηΩ hΦ hL hΦ'
  set f : ℝ^[N] → ℝ := fun x ↦ η x * Φ (u x)
  set gf : ℝ^[N] → ℝ^[N] := fun x ↦ η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x
  set wB : W1p volume B (ENNReal.ofReal p) := W1p.restrictL (le_top : B ≤ ⊤) w
  have hwB_mem : wB ∈ w1p0Submodule volume B (ENNReal.ofReal p) := by
    rcases (tsupport η).eq_empty_or_nonempty with h_emp | _
    · have hw_val0 : W1p.value w = 0 := by
        apply Lp.ext
        filter_upwards [hw_v.filter_mono (ae_mono Measure.restrict_le_self),
          Lp.coeFn_zero ℝ (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))] with x hx hz
        rw [hz, hx]; exact hf_supp x (by rw [h_emp]; exact notMem_empty x)
      have hw0 : w = 0 :=
        W1p.ext_value (by simpa only [map_zero] using hw_val0)
      rw [show wB = 0 by dsimp only [wB]; rw [hw0, map_zero]]; exact Submodule.zero_mem _
    · have hp_ne_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
      set K : Set ℝ^[N] := tsupport η
      obtain ⟨δ_t, hδ_t, hδ_tB⟩ := hηc.exists_cthickening_subset_open B.isOpen hηB
      let bumps : ℕ → ContDiffBump (0 : ℝ^[N]) := ContDiffBump.shrinking hδ_t
      have hw_supp_top : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])),
          x ∉ K → W1p.value w x = 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          hw_v.mono fun x hx hxK ↦ hx.trans (hf_supp x hxK)
      have hw_jet_supp : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])),
          x ∉ K → (w : Sobolev1JetLp volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p)) x = 0 := by
        filter_upwards [hw_supp_top,
          W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hηc.isClosed hw_supp_top,
          W1p.value_apply_ae w, W1p.gradient_apply_ae w] with x hxv hxg hv hg hxK
        exact (WithLp.ext_iff _).mpr
          (Prod.ext (hv.symm.trans (hxv hxK)) (hg.symm.trans (hxg hxK)))
      have hΦ_ex : ∀ k : ℕ, ∃ Φ_t : 𝓓((⊤ : Opens ℝ^[N]), ℝ),
          W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p) Φ_t =
            W1p.normedBumpL hp_ne_top (bumps k) w :=
        fun k ↦ W1p.normedBumpL_mem_range_of_ae_eq_zero hp_ne_top (bumps k) hηc hw_jet_supp
      choose Φ_t hΦ_t using hΦ_ex
      let f_tr : ℝ^[N] → ℝ := K.indicator (W1p.value w)
      have hf_tr_ae :
          (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] f_tr := by
        filter_upwards [hw_supp_top] with x hx
        by_cases hxK : x ∈ K <;> simp [f_tr, hxK, hx]
      have hf_tr_mem : MemLp f_tr (ENNReal.ofReal p)
          (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) :=
        (Lp.memLp (W1p.value w)).ae_eq hf_tr_ae
      have htsupp_ftr : tsupport f_tr ⊆ K :=
        closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ indicator_of_notMem hy _)
          hηc.isClosed
      have hΦ_supp : ∀ k, tsupport (Φ_t k : ℝ^[N] → ℝ) ⊆ (B : Set ℝ^[N]) := fun k ↦ by
        have h1 : W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N])
            (ENNReal.ofReal p) (Φ_t k)) =
            normedBumpLp hp_ne_top (bumps k)
              (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) (hf_tr_mem.toLp f_tr) := by
          rw [hΦ_t k, W1p.value_normedBumpL, Lp.ext (hf_tr_mem.coeFn_toLp.trans hf_tr_ae.symm)]
        have h2 := normedBumpLp_ae_eq_convolution hp_ne_top (bumps k) hf_tr_mem
        rw [← h1] at h2
        have hΦ_conv : (Φ_t k : ℝ^[N] → ℝ) =ᵐ[volume]
            (bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_tr :=
          (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p)
            (Φ_t k)).symm.trans (by simpa only [Opens.coe_top, Measure.restrict_univ] using h2)
        have hconv_supp : tsupport
            ((bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_tr) ⊆
            cthickening δ_t K := by
          refine (ContDiffBump.tsupport_normed_convolution_subset (bumps k)).trans fun z hz ↦ ?_
          rcases Set.mem_add.mp hz with ⟨y, hy, z₀, hz₀, rfl⟩
          refine mem_cthickening_of_dist_le (y + z₀) z₀ δ_t K (htsupp_ftr hz₀) ?_
          rw [dist_eq_norm, add_sub_cancel_right]
          exact (mem_closedBall_zero_iff.mp hy).trans <| by
            dsimp only [bumps]; rw [ContDiffBump.rOut_shrinking]
            exact div_le_self hδ_t.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
        have hzero_ae : ∀ᵐ x ∂volume, x ∈ (cthickening δ_t K)ᶜ → Φ_t k x = 0 := by
          filter_upwards [hΦ_conv] with x hx hmem
          rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hconv_supp hm)
        exact (closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦
          ae_open_eq_zero_of_ae_zero isClosed_cthickening.isOpen_compl
            (Φ_t k).contDiff.continuous hzero_ae hx) isClosed_cthickening).trans hδ_tB
      let ψ : ℕ → 𝓓(B, ℝ) := fun k ↦
        ⟨Φ_t k, (Φ_t k).contDiff, (Φ_t k).hasCompactSupport, hΦ_supp k⟩
      have hres_eq : ∀ k, W1p.restrictL (le_top : B ≤ ⊤)
          (W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p) (Φ_t k)) =
          W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) (ψ k) := fun k ↦
        W1p.ext_value <| Lp.ext <| (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : B ≤ ⊤)
          (Φ_t k)).trans (W1p.value_ofTestFunctionₗ_ae (ψ k)).symm
      have htend_top : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N])
          (ENNReal.ofReal p) (Φ_t k)) atTop (𝓝 w) := by
        simp_rw [hΦ_t]; exact W1p.tendsto_normedBumpL hp_ne_top
          (ContDiffBump.tendsto_rOut_shrinking hδ_t) w
      have htend_B : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) (ψ k))
          atTop (𝓝 wB) := by
        simpa only [Function.comp_def, hres_eq] using
          ((W1p.restrictL (mu := volume) (p := ENNReal.ofReal p)
            (le_top : B ≤ ⊤)).continuous.tendsto w).comp htend_top
      exact (w1p0Submodule volume B (ENNReal.ofReal p)).isClosed.mem_of_tendsto htend_B
        (Eventually.of_forall fun k ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ k))
  have hNontriv : Nontrivial ℝ^[N] :=
    ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, fun h ↦ by
      have := congrArg (fun v : ℝ^[N] ↦ v ⟨0, NeZero.pos N⟩) h; simp at this⟩⟩
  let sNN : ℝ≥0 := ⟨s, hs0.le⟩
  have hsob_raw := W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
    (mu := volume) (Omega := B) (p := ENNReal.ofReal p) (q := sNN) rfl
    (by rw [ENNReal.ofReal_eq_coe_nnreal hp0.le]; exact_mod_cast hps)
    (δ := δ) (by rw [ENNReal.toReal_ofReal hp0.le]; rfl)
    (by simpa [finrank_euclideanSpace_fin] using hδn) hwB_mem
  rw [finrank_euclideanSpace_fin] at hsob_raw
  have hwB_v : (W1p.value wB : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])] f :=
    (W1p.value_restrictL_ae (le_top : B ≤ ⊤) w).trans
      (hw_v.filter_mono (ae_mono Measure.restrict_le_self))
  have hwB_g : (W1p.gradient wB : ℝ^[N] → ℝ^[N]) =ᵐ[volume.restrict (B : Set ℝ^[N])] gf :=
    (W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) w).trans
      (hw_g.filter_mono (ae_mono Measure.restrict_le_self))
  rw [eLpNorm_congr_ae hwB_v,
    eLpNorm_nnreal_eq_lintegral (show sNN ≠ 0 from NNReal.coe_ne_zero.mp hs0.ne')
      ((Lp.aestronglyMeasurable (W1p.value wB)).congr hwB_v),
    Lp.eNorm_def, eLpNorm_congr_ae hwB_g,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top ((Lp.aestronglyMeasurable (W1p.gradient wB)).congr hwB_g),
    ENNReal.toReal_ofReal hp0.le, show (B : Set ℝ^[N]) = Metric.ball x₀ r from rfl] at hsob_raw
  set V_B : ℝ≥0∞ := volume (Metric.ball x₀ r)
  have hVB_0 : V_B ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hVB_top : V_B ≠ ⊤ := measure_ball_lt_top.ne
  have hω_pos : 0 < volume.real (Metric.ball (0 : ℝ^[N]) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[N]) one_pos).ne' measure_ball_lt_top.ne
  have hVB_pow : V_B ^ (1 / p) * V_B ^ (-(1 / s)) =
      ENNReal.ofReal (r ^ ((N : ℝ) * δ) * volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ δ) := by
    rw [← ENNReal.rpow_add _ _ hVB_0 hVB_top, show 1 / p + -(1 / s) = δ by dsimp only [δ]; ring,
      show V_B = ENNReal.ofReal (r ^ N * volume.real (Metric.ball (0 : ℝ^[N]) 1)) by
        dsimp only [V_B]
        rw [TauCeti.PDE.volume_ball_eq_ofReal_pow x₀ hr,
          ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hr.le N)],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ0,
      Real.mul_rpow (pow_nonneg hr.le N) hω_pos.le, ← Real.rpow_natCast r N,
      ← Real.rpow_mul hr.le]
  have hconst_eq : ((N : ℝ)⁻¹ * volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ (-δ) *
      ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) * r ^ (1 - (N : ℝ) * δ)) *
      (r ^ ((N : ℝ) * δ) * volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ δ) = C_S * r := by
    have hr_pow : r ^ (1 - (N : ℝ) * δ) * r ^ ((N : ℝ) * δ) = r := by
      rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
    have hω_pow : volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ (-δ) *
        volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ δ = 1 := by
      rw [← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero]
    dsimp only [C_S]
    calc _ = (N : ℝ)⁻¹ * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) *
          (r ^ (1 - (N : ℝ) * δ) * r ^ ((N : ℝ) * δ)) *
          (volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ (-δ) *
            volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ δ) := by ring
      _ = C_S * r := by rw [hr_pow, hω_pow, mul_one]
  calc (⨍⁻ x in Metric.ball x₀ r, ‖f x‖ₑ ^ s ∂volume) ^ (1 / s)
      = (∫⁻ x in Metric.ball x₀ r, ‖f x‖ₑ ^ s ∂volume) ^ (1 / s) * V_B ^ (-(1 / s)) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            mul_comm, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]
    _ ≤ (ENNReal.ofReal ((N : ℝ)⁻¹ * volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ (-δ) *
            ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) * r ^ (1 - (N : ℝ) * δ)) *
            (∫⁻ x in Metric.ball x₀ r, ‖gf x‖ₑ ^ p ∂volume) ^ (1 / p)) * V_B ^ (-(1 / s)) :=
          mul_le_mul_of_nonneg_right hsob_raw (by positivity)
    _ = (ENNReal.ofReal ((N : ℝ)⁻¹ * volume.real (Metric.ball (0 : ℝ^[N]) 1) ^ (-δ) *
            ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) * r ^ (1 - (N : ℝ) * δ)) *
            (V_B ^ (1 / p) * V_B ^ (-(1 / s)))) *
          (⨍⁻ x in Metric.ball x₀ r, ‖gf x‖ₑ ^ p ∂volume) ^ (1 / p) := by
          rw [show (∫⁻ x in Metric.ball x₀ r, ‖gf x‖ₑ ^ p ∂volume) ^ (1 / p) =
            V_B ^ (1 / p) * (⨍⁻ x in Metric.ball x₀ r, ‖gf x‖ₑ ^ p ∂volume) ^ (1 / p) by
            rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_neg_one,
              ← ENNReal.rpow_mul, neg_one_mul, ← mul_assoc, ← ENNReal.rpow_add _ _ hVB_0 hVB_top,
              add_neg_cancel, ENNReal.rpow_zero, one_mul]]; ring
    _ = ENNReal.ofReal (C_S * r) * (⨍⁻ x in Metric.ball x₀ r, ‖gf x‖ₑ ^ p ∂volume) ^ (1 / p) := by
          rw [hVB_pow, ← ENNReal.ofReal_mul (by positivity), hconst_eq]

private lemma caratheodory_moser_step_core {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ C_S c_η κ_step C_cac : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryEllipticSupersol Ω A p u grad_u a)
    (hC_S : 0 < C_S) (hc_η : 0 < c_η) (hκ1 : 1 < κ_step) (hC_cac : 0 ≤ C_cac)
    (hsob : ∀ {x₀ : ℝ^[N]} {r : ℝ}, 0 < r →
      ∀ {η : ℝ^[N] → ℝ}, ContDiff ℝ 1 η → HasCompactSupport η →
        tsupport η ⊆ Metric.ball x₀ r → tsupport η ⊆ (Ω : Set ℝ^[N]) →
      ∀ {Φ : ℝ → ℝ}, ContDiff ℝ 1 Φ → ∀ {L : ℝ}, 0 ≤ L → (∀ t, |deriv Φ t| ≤ L) →
      (⨍⁻ x in Metric.ball x₀ r, ‖η x * Φ (u x)‖ₑ ^ (κ_step * p) ∂volume) ^ (1 / (κ_step * p)) ≤
        ENNReal.ofReal (C_S * r) *
          (⨍⁻ x in Metric.ball x₀ r,
            ‖η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x‖ₑ ^ p ∂volume) ^ (1 / p))
    {y : ℝ^[N]} {ρ₁ ρ₂ ε γ q β : ℝ} (hρ₁ : 0 < ρ₁) (h12 : ρ₁ < ρ₂) (hε : 0 < ε) (hγ : 0 < γ)
    (hβ : 0 < β) (hqp : q * p = p - 1 - β)
    (hcac_le : |q| ^ p * ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) *
      ((Nat.ceil p : ℝ) / p) ^ p) ≤ C_cac)
    (hB₂Ω : Metric.ball y ρ₂ ⊆ (Ω : Set ℝ^[N]))
    (hu_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), 0 ≤ u x)
    (ha_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), 0 ≤ a x)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_one : ∀ x ∈ Metric.closedBall y ρ₁, η x = 1)
    (hηB : tsupport η ⊆ Metric.ball y ρ₂) (hη_grad : ∀ x, ‖∇ η x‖ ≤ c_η / (ρ₂ - ρ₁))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L)
    (hΦ_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      Φ (u x) = (u x + ε) ^ q ∧ |deriv Φ (u x)| = |q| * (u x + ε) ^ (q - 1))
    {F : ℝ^[N] → ℝ≥0∞}
    (hF_pow : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      F x ^ (κ_step * γ) = ‖Φ (u x)‖ₑ ^ (κ_step * p))
    (hF_q : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      ENNReal.ofReal (u x + ε) ^ (q * p) = F x ^ γ)
    (hV_int : IntegrableOn (fun x ↦ (u x + ε) ^ (q * p)) (Metric.ball y ρ₂) volume) :
    let m := Nat.ceil p
    (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ_step * γ) ∂volume) ^ (1 / (κ_step * γ)) ≤
      ENNReal.ofReal ((C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η *
        (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ_step * p)) * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
        (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / γ) := by
  intro m
  obtain ⟨hp1, _, _, _, _⟩ := isCaratheodoryPElliptic_iff.mp hA
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hκ0 : 0 < κ_step := zero_lt_one.trans hκ1
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
  have hdiff_pos : 0 < ρ₂ - ρ₁ := sub_pos.mpr h12
  have hm_ne : m ≠ 0 :=
    Nat.ne_of_gt (lt_trans zero_lt_one (by exact_mod_cast hp1.trans_le (Nat.le_ceil p)))
  set gslope : ℝ := c_η / (ρ₂ - ρ₁)
  have hgslope_nn : 0 ≤ gslope := div_nonneg hc_η.le hdiff_pos.le
  set ηm : ℝ^[N] → ℝ := fun x ↦ η x ^ m
  have hηm_B : tsupport ηm ⊆ Metric.ball y ρ₂ := (TauCeti.PDE.tsupport_pow_le hm_ne).trans hηB
  have hsob_q := hsob hρ₂ (hη.pow m) (TauCeti.PDE.hasCompactSupport_pow_of_ne_zero hηc hm_ne)
    hηm_B (hηm_B.trans hB₂Ω) hΦ hL hΦ'
  have h1_le : (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ_step * γ) ∂volume) ^ (1 / (κ_step * p)) ≤
      ENNReal.ofReal ((ρ₂ / ρ₁) ^ ((N : ℝ) / (κ_step * p))) *
        (⨍⁻ x in Metric.ball y ρ₂, ‖ηm x * Φ (u x)‖ₑ ^ (κ_step * p) ∂volume) ^
          (1 / (κ_step * p)) := by
    have havg_eq : ⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ_step * γ) ∂volume =
        ⨍⁻ x in Metric.ball y ρ₁, ‖ηm x * Φ (u x)‖ₑ ^ (κ_step * p) ∂volume := by
      rw [setLAverage_eq, setLAverage_eq]; congr 1; refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h12.le) le_rfl)
        hF_pow, ae_restrict_mem measurableSet_ball] with x hfp hx1
      simp only [ηm, hη_one x (Metric.ball_subset_closedBall hx1), one_pow, one_mul, hfp]
    rw [havg_eq]
    have hmono := ENNReal.rpow_le_rpow
      (TauCeti.PDE.setLAverage_ball_mono_radius (x₀ := y) hρ₁ h12.le
        (fun x ↦ ‖ηm x * Φ (u x)‖ₑ ^ (κ_step * p)))
      (show 0 ≤ 1 / (κ_step * p) by positivity)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity), ← Real.rpow_natCast (ρ₂ / ρ₁) N,
      ← Real.rpow_mul (by positivity), mul_one_div] at hmono
  have hcac := caratheodory_negPow_caccioppoli hA hsol hε hβ hB₂Ω hu_2 ha_2 hη hηc hη01 hηB
  simp only [sub_zero] at hcac
  have hLHS_int := integrableOn_caratheodory_negPow_lhs hA hsol hε hβ hB₂Ω hu_2 hη hηc hη01 hηB
  simp only [sub_zero] at hLHS_int
  have hgη_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hI2_int : IntegrableOn (fun x ↦ (u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p)
      (Metric.ball y ρ₂) volume := by
    rw [← hqp]
    refine (hV_int.const_mul (gslope ^ p)).mono' (hV_int.aestronglyMeasurable.mul
      (hgη_cont.norm.measurable.pow_const p).aestronglyMeasurable.restrict)
      (hu_2.mono fun x hux ↦ ?_)
    have hv : 0 < u x + ε := by linarith
    calc ‖(u x + ε) ^ (q * p) * ‖∇ η x‖ ^ p‖
        = (u x + ε) ^ (q * p) * ‖∇ η x‖ ^ p := Real.norm_of_nonneg (by positivity)
      _ ≤ (u x + ε) ^ (q * p) * gslope ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
            (Real.rpow_nonneg hv.le _)
      _ = gslope ^ p * (u x + ε) ^ (q * p) := mul_comm _ _
  have hI2_le : ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume ≤
      gslope ^ p * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) ∂volume := by
    rw [← integral_const_mul]
    refine integral_mono_ae hI2_int (by simpa only [← hqp] using hV_int.const_mul (gslope ^ p))
      (hu_2.mono fun x hux ↦ ?_)
    dsimp only; rw [mul_comm (gslope ^ p)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
      (Real.rpow_nonneg (by linarith) _)
  have hpt_g : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      ‖ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ p * (|q| ^ p * (η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p) +
        (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p))) := by
    filter_upwards [hu_2, hΦ_ae] with x hux ⟨hΦ_eq, hdΦ_eq⟩
    have hv_pos : 0 < u x + ε := by linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖ηm x • (deriv Φ (u x) • grad_u x)‖ ^ p ≤
        |q| ^ p * (η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p) := by
      rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (hη01 x).1 m), hdΦ_eq,
        Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 m)
          (mul_nonneg (abs_nonneg q) (Real.rpow_nonneg hv_pos.le _))) (norm_nonneg _),
        Real.mul_rpow (pow_nonneg (hη01 x).1 m)
          (mul_nonneg (abs_nonneg q) (Real.rpow_nonneg hv_pos.le _)),
        Real.mul_rpow (abs_nonneg q) (Real.rpow_nonneg hv_pos.le _), ← Real.rpow_mul hv_pos.le,
        show (q - 1) * p = -β - 1 by linarith]
      have hηmp : (ηm x) ^ p ≤ η x ^ m := by
        dsimp only [ηm]
        rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 m) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp0.ne']
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos (pow_le_one₀ (hη01 x).1 (hη01 x).2)
            hp1.le).trans_eq (Real.rpow_one _)
      have hnn : 0 ≤ |q| ^ p * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p := by positivity
      linarith [mul_le_mul_of_nonneg_right hηmp hnn]
    have h2 : ‖Φ (u x) • ∇ ηm x‖ ^ p ≤
        (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p) := by
      rw [hΦ_eq, TauCeti.PDE.gradient_pow_apply hη m x, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le q)
          (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hη01 x).1 (m - 1))))]
      have hq_nn : 0 ≤ (u x + ε) ^ q := Real.rpow_nonneg hv_pos.le q
      have hnorm_le : (u x + ε) ^ q * ((m : ℝ) * η x ^ (m - 1)) * ‖∇ η x‖ ≤
          (m : ℝ) * (u x + ε) ^ q * ‖∇ η x‖ := by
        have hle1 : η x ^ (m - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
        have : 0 ≤ (u x + ε) ^ q * (m : ℝ) * ‖∇ η x‖ :=
          mul_nonneg (mul_nonneg hq_nn (Nat.cast_nonneg m)) (norm_nonneg _)
        nlinarith
      calc ((u x + ε) ^ q * ((m : ℝ) * η x ^ (m - 1)) * ‖∇ η x‖) ^ p
          ≤ ((m : ℝ) * (u x + ε) ^ q * ‖∇ η x‖) ^ p :=
            Real.rpow_le_rpow (mul_nonneg (mul_nonneg hq_nn
              (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hη01 x).1 (m - 1)))) (norm_nonneg _))
              hnorm_le hp0.le
        _ = (m : ℝ) ^ p * (((u x + ε) ^ q) ^ p * ‖∇ η x‖ ^ p) := by
            rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg m) hq_nn) (norm_nonneg _),
              Real.mul_rpow (Nat.cast_nonneg m) hq_nn, mul_assoc]
        _ = (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p) := by
            rw [← Real.rpow_mul hv_pos.le, hqp]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
      ((TauCeti.PDE.rpow_add_le_two_rpow hp0.le (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)))
  set K_g : ℝ := 2 ^ p * (C_cac + (m : ℝ) ^ p) * gslope ^ p
  have hsum_real : ∫ x in Metric.ball y ρ₂,
      2 ^ p * (|q| ^ p * (η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p) +
        (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p)) ∂volume ≤
      K_g * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) ∂volume := by
    rw [integral_const_mul, integral_add (hLHS_int.const_mul _) (hI2_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hI2_nn : 0 ≤ ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume :=
      integral_nonneg_of_ae (hu_2.mono fun x hux ↦
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (norm_nonneg _) p))
    have h1 : |q| ^ p * ∫ x in Metric.ball y ρ₂,
        η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p ∂volume ≤
        C_cac * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume := by
      have hcac' := mul_le_mul_of_nonneg_left hcac (show 0 ≤ |q| ^ p by positivity)
      rw [← mul_assoc] at hcac'
      exact hcac'.trans (mul_le_mul_of_nonneg_right hcac_le hI2_nn)
    calc _ ≤ 2 ^ p * ((C_cac + (m : ℝ) ^ p) *
            ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p ∂volume) := by
          rw [add_mul]; exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
      _ ≤ 2 ^ p * ((C_cac + (m : ℝ) ^ p) *
            (gslope ^ p * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) ∂volume)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI2_le (by positivity))
            (by positivity)
      _ = K_g * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) ∂volume := by
          dsimp only [K_g]; ring
  have hgrad_le : ∫⁻ x in Metric.ball y ρ₂,
      ‖ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal K_g * ∫⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
    have hV_int' : IntegrableOn (fun x ↦ (u x + ε) ^ (p - 1 - β)) (Metric.ball y ρ₂) volume :=
      hqp ▸ hV_int
    have hsum_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        0 ≤ 2 ^ p * (|q| ^ p * (η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p) +
          (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p)) :=
      hu_2.mono fun x hux ↦ by
        have h1 : 0 ≤ (u x + ε) ^ (-β - 1) := Real.rpow_nonneg (by linarith) _
        have h2 : 0 ≤ (u x + ε) ^ (p - 1 - β) := Real.rpow_nonneg (by linarith) _
        have h3 : 0 ≤ η x ^ m := pow_nonneg (hη01 x).1 m
        positivity
    calc _ ≤ ENNReal.ofReal (∫ x in Metric.ball y ρ₂,
            2 ^ p * (|q| ^ p * (η x ^ m * (u x + ε) ^ (-β - 1) * ‖grad_u x‖ ^ p) +
              (m : ℝ) ^ p * ((u x + ε) ^ (p - 1 - β) * ‖∇ η x‖ ^ p)) ∂volume) :=
          (lintegral_mono_ae hpt_g).trans_eq (ofReal_integral_eq_lintegral_ofReal
            (((hLHS_int.const_mul _).add (hI2_int.const_mul _)).const_mul _) hsum_nn).symm
      _ ≤ ENNReal.ofReal (K_g * ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) ∂volume) :=
          ENNReal.ofReal_le_ofReal hsum_real
      _ = ENNReal.ofReal K_g * ∫⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
          rw [ENNReal.ofReal_mul (by dsimp only [K_g]; positivity)]; congr 1
          rw [ofReal_integral_eq_lintegral_ofReal hV_int'
            (hu_2.mono fun x hux ↦ Real.rpow_nonneg (by linarith) _), ← hqp]
          refine lintegral_congr_ae (hu_2.and hF_q |>.mono fun x ⟨hux, hfq⟩ ↦ ?_)
          dsimp only; rw [← ENNReal.ofReal_rpow_of_pos (by linarith), hfq]
  have havg_grad : (⨍⁻ x in Metric.ball y ρ₂,
      ‖ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * gslope) *
        (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
    have h1 : ⨍⁻ x in Metric.ball y ρ₂,
        ‖ηm x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ ηm x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal K_g * ⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        mul_left_comm]; exact mul_le_mul' le_rfl hgrad_le
    calc _ ≤ (ENNReal.ofReal K_g * ⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = ENNReal.ofReal (K_g ^ (1 / p)) *
            (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by dsimp only [K_g]; positivity) (by positivity)]
      _ = _ := by
          rw [show K_g ^ (1 / p) = 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * gslope by
            dsimp only [K_g]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul hgslope_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
              Real.rpow_one]]
  have hcomb : (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ_step * γ) ∂volume) ^ (1 / (κ_step * p)) ≤
      ENNReal.ofReal (C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η *
        (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ_step * p)) * (ρ₂ / (ρ₂ - ρ₁))) *
        (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
    calc _ ≤ ENNReal.ofReal ((ρ₂ / ρ₁) ^ ((N : ℝ) / (κ_step * p))) * (ENNReal.ofReal (C_S * ρ₂) *
              (ENNReal.ofReal (2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * gslope) *
                (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p))) :=
          h1_le.trans (mul_le_mul' le_rfl (hsob_q.trans (mul_le_mul' le_rfl havg_grad)))
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; dsimp only [gslope]; ring
  have hpow := ENNReal.rpow_le_rpow hcomb (show 0 ≤ p / γ by positivity)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
  rwa [show 1 / (κ_step * p) * (p / γ) = 1 / (κ_step * γ) by field_simp [hp0.ne', hκ0.ne', hγ.ne'],
    show 1 / p * (p / γ) = 1 / γ by field_simp [hp0.ne', hγ.ne']] at hpow

end BallSobolevAndMoserCore

/-! ### 3. Logarithmic BMO + John–Nirenberg Crossover -/

section LogCrossover

/-- Logarithmic BMO + John–Nirenberg crossover for Carathéodory `p`-elliptic supersolutions:
for any `γ_top > 0`, there exist `m : ℕ` and `C_JN > 0` (depending only on `N, p, C₁, C₂, γ_top`)
such that with `q₀ = γ_top / caratheodoryGain N p ^ m`, the product of `q₀`-th power averages of
`u + ε` and `(u + ε)⁻¹` on `B(y, 4 ρ)` is bounded by `C_JN` whenever `B(y, 16 √N ρ) ⊆ Ω`. -/
theorem caratheodory_log_crossover {N : ℕ} [NeZero N] {p C₁ C₂ γ_top : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hγ_top : 0 < γ_top) :
    ∃ m : ℕ, ∃ C_JN : ℝ, 0 < C_JN ∧
      let q₀ := γ_top / caratheodoryGain N p ^ m
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {y : ℝ^[N]} {ρ ε : ℝ}, 0 < ρ → 0 < ε →
          Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ (Ω : Set ℝ^[N]) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), 0 ≤ u x) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), 0 ≤ a x) →
          (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) *
            (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume) ≤
            ENNReal.ofReal C_JN := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := caratheodoryGain N p
  have hκ1 : 1 < κ := one_lt_caratheodoryGain hp1
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨A_JN, hA_JN, C_JN_nn, hJN⟩ :=
    exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := Fin N)
  set n : ℕ := Nat.ceil p
  set C_cac : ℝ := (2 * C₂ / (C₁ * (p - 1))) ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p
  have hC_cac_pos : 0 < C_cac := by
    have : (0 : ℝ) < (n : ℝ) := by have := Nat.le_ceil p; linarith
    dsimp only [C_cac]; have := sub_pos.mpr hp1; positivity
  set C_grad : ℝ := (C_cac * c_η ^ p * (2 : ℝ) ^ N) ^ (1 / p)
  have hC_grad_pos : 0 < C_grad := by dsimp only [C_grad]; positivity
  set M_real : ℝ := (2 : ℝ) ^ (N + 1) * C_grad
  have hM_pos : 0 < M_real := by dsimp only [M_real]; positivity
  set M_nn : ℝ≥0 := M_real.toNNReal
  have hM_coe : (M_nn : ℝ) = M_real := Real.coe_toNNReal M_real hM_pos.le
  obtain ⟨m, hm⟩ := exists_nat_gt ((γ_top * M_real / A_JN) / (κ - 1))
  set q₀ : ℝ := γ_top / κ ^ m
  have hq₀_pos : 0 < q₀ := div_pos hγ_top (pow_pos hκ0 m)
  have hq₀_M : |q₀| * (M_nn : ℝ) ≤ A_JN := by
    rw [abs_of_pos hq₀_pos, hM_coe]
    have hbern : 1 + (m : ℝ) * (κ - 1) ≤ κ ^ m := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ κ - 1 by linarith) m
    have h1 : γ_top * M_real / A_JN < (m : ℝ) * (κ - 1) :=
      (div_lt_iff₀ (sub_pos.mpr hκ1)).mp hm
    have h2 : γ_top * M_real ≤ A_JN * κ ^ m := by
      have hlt : γ_top * M_real < A_JN * ((m : ℝ) * (κ - 1)) := by
        have := (div_lt_iff₀ hA_JN).mp h1
        linarith
      have hle : A_JN * ((m : ℝ) * (κ - 1)) ≤ A_JN * κ ^ m :=
        mul_le_mul_of_nonneg_left (by linarith) hA_JN.le
      exact hlt.le.trans hle
    dsimp only [q₀]; rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hκ0 m)]
    linarith
  refine ⟨m, (C_JN_nn : ℝ) + 1, by positivity, ?_⟩
  dsimp only; intro Ω A u grad_u a hA hsol y ρ ε hρ hε hBΩ hu_nn ha_nn
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  set sN : ℝ := √(N : ℝ)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  set R : ℝ := 8 * sN * ρ
  have hR_pos : 0 < R := by positivity
  have h2R_eq : 2 * R = 16 * sN * ρ := by dsimp only [R]; ring
  have hB2R : Metric.ball y (2 * R) ⊆ (Ω : Set ℝ^[N]) := by rwa [h2R_eq]
  have hu_2R : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * R))), 0 ≤ u x := by rwa [h2R_eq]
  have ha_2R : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * R))), 0 ≤ a x := by rwa [h2R_eq]
  have hBR_sub : Metric.ball y R ⊆ Metric.ball y (2 * R) := Metric.ball_subset_ball (by linarith)
  let U : Opens ℝ^[N] := ⟨Metric.ball y R, Metric.isOpen_ball⟩
  obtain ⟨U_w1p, hUv, hUg⟩ := (isCaratheodoryEllipticSupersol_iff.mp hsol).1.exists_w1p hp1.le
    (V := U) ((isCompact_closedBall y R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    ((closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans hB2R)
  let Ψ : ℝ → ℝ := fun t ↦ TauCeti.PDE.logTest 0 ε t - TauCeti.PDE.logTest 0 ε 0
  have hΨ : ContDiff ℝ 1 Ψ := (TauCeti.PDE.contDiff_logTest hε).sub contDiff_const
  have hΨ' : ∀ t, deriv Ψ t = deriv (TauCeti.PDE.logTest 0 ε) t := fun t ↦ by
    simpa only [Ψ] using
      (((TauCeti.PDE.contDiff_logTest hε).differentiable one_ne_zero t).hasDerivAt.sub_const
        (TauCeti.PDE.logTest 0 ε 0)).deriv
  have hΨ_nn : ∀ t, ‖deriv Ψ t‖₊ ≤ Real.toNNReal ε⁻¹ := fun t ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), coe_nnNorm,
      Real.norm_eq_abs, hΨ' t]; exact TauCeti.PDE.abs_deriv_logTest_le hε t
  have hU_fin : IsFiniteMeasure (volume.restrict (U : Set ℝ^[N])) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let W₁ := W1p.contDiffComp ENNReal.ofReal_ne_top hΨ hΨ_nn
    (sub_self (TauCeti.PDE.logTest 0 ε 0)) U_w1p
  let W : W1p volume U (ENNReal.ofReal p) := W₁ + W1p.const (TauCeti.PDE.logTest 0 ε 0)
  have hu_R := ae_mono (Measure.restrict_mono hBR_sub le_rfl) hu_2R
  have hW_log : ∀ᵐ x ∂(volume.restrict (Metric.ball y R)),
      W1p.value W x = Real.log (u x + ε) ∧ W1p.gradient W x = (u x + ε)⁻¹ • grad_u x := by
    filter_upwards [W1p.value_add_const_ae W₁ (TauCeti.PDE.logTest 0 ε 0),
      W1p.value_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn
        (sub_self (TauCeti.PDE.logTest 0 ε 0)) U_w1p,
      W1p.gradient_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn
        (sub_self (TauCeti.PDE.logTest 0 ε 0)) U_w1p,
      hUv, hUg, hu_R] with x h1 h2 h3 hxv hxg hux
    have hgW : W1p.gradient W x = W1p.gradient W₁ x := by
      dsimp only [W]; rw [W1p.gradient_add_const]
    exact ⟨by rw [h1, h2, hxv]; dsimp only [Ψ]; rw [sub_add_cancel]
              simpa [sub_zero] using TauCeti.PDE.logTest_eq_of_ge hux,
      by rw [hgW, h3, hxv, hxg, hΨ']
         simpa [sub_zero] using
           congrArg (· • grad_u x) (TauCeti.PDE.deriv_logTest_eq_of_ge hε hux)⟩
  have hBMO : ∀ z s, Metric.ball z s ⊆ Metric.ball y R →
      ⨍⁻ x in Metric.ball z s,
        ‖W1p.value W x - ⨍ t in Metric.ball z s, W1p.value W t ∂volume‖ₑ ∂volume ≤ M_nn := by
    intro z s hsub
    rcases le_or_gt s 0 with hs | hs
    · simp [Metric.ball_eq_empty.mpr hs]
    have h2s_sub : Metric.ball z (2 * s) ⊆ Metric.ball y (2 * R) := by
      have h1 : s + dist z y ≤ R := (TauCeti.ball_subset_ball_iff hs).mp hsub
      have h2 : 0 ≤ dist z y := dist_nonneg
      exact Metric.ball_subset_ball' (by linarith)
    have h2s_Ω : Metric.ball z (2 * s) ⊆ (Ω : Set ℝ^[N]) := h2s_sub.trans hB2R
    have hu_2s : ∀ᵐ x ∂(volume.restrict (Metric.ball z (2 * s))), 0 ≤ u x :=
      ae_mono (Measure.restrict_mono h2s_sub le_rfl) hu_2R
    obtain ⟨η_z, hηz_sm, hηz_c, hηz_01, hηz_one, hηz_B, hηz_grad⟩ :=
      hcut z hs.le (by linarith : s < 2 * s)
    have hηz_cd : ContDiff ℝ 1 η_z := hηz_sm.of_le (by simp)
    have hcac := caratheodory_negPow_caccioppoli hA hsol hε (sub_pos.mpr hp1) h2s_Ω
      hu_2s (ae_mono (Measure.restrict_mono h2s_sub le_rfl) ha_2R) hηz_cd hηz_c hηz_01 hηz_B
    simp only [sub_zero] at hcac
    have hsub_s : Metric.ball z s ⊆ Metric.ball z (2 * s) := Metric.ball_subset_ball (by linarith)
    have hLHS_int := integrableOn_caratheodory_negPow_lhs hA hsol hε (sub_pos.mpr hp1) h2s_Ω
      hu_2s hηz_cd hηz_c hηz_01 hηz_B
    simp only [sub_zero] at hLHS_int
    have hgηz_cont : Continuous (∇ η_z) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hηz_cd.continuous_fderiv one_ne_zero)
    have hRHS_le : ∫ x in Metric.ball z (2 * s),
        (u x + ε) ^ (p - 1 - (p - 1)) * ‖∇ η_z x‖ ^ p ∂volume ≤
        (c_η / s) ^ p * (volume (Metric.ball z (2 * s))).toReal := by
      simp_rw [sub_self, Real.rpow_zero, one_mul]
      have hdiff : 2 * s - s = s := by ring
      have hint_g : IntegrableOn (fun x ↦ ‖∇ η_z x‖ ^ p) (Metric.ball z (2 * s)) volume :=
        (integrableOn_const (C := (c_η / s) ^ p) measure_ball_lt_top.ne).mono'
          (hgηz_cont.norm.measurable.pow_const p).aestronglyMeasurable.restrict
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hdiff ▸ hηz_grad x) hp0.le)
      exact (integral_mono hint_g (integrableOn_const measure_ball_lt_top.ne) fun x ↦
        Real.rpow_le_rpow (norm_nonneg _) (hdiff ▸ hηz_grad x) hp0.le).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm])
    have hgrad_lp : eLpNorm (W1p.gradient W) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball z s)) ≤
        ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹ := by
      have hcongr : eLpNorm (W1p.gradient W) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball z s)) =
          (∫⁻ x in Metric.ball z s, ‖(u x + ε)⁻¹ • grad_u x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top ((Lp.aestronglyMeasurable (W1p.gradient W)).mono_measure
              (Measure.restrict_mono hsub le_rfl)), ENNReal.toReal_ofReal hp0.le]
        congr 1; exact lintegral_congr_ae
          ((hW_log.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))).mono
            fun x hx ↦ by dsimp only; rw [hx.2])
      have hlint_le : ∫⁻ x in Metric.ball z s, ‖(u x + ε)⁻¹ • grad_u x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s) := by
        have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball z s)), ‖(u x + ε)⁻¹ • grad_u x‖ₑ ^ p ≤
            ENNReal.ofReal (η_z x ^ n * (u x + ε) ^ (-(p - 1) - 1) * ‖grad_u x‖ ^ p) := by
          filter_upwards [ae_mono (Measure.restrict_mono hsub_s le_rfl) hu_2s,
            ae_restrict_mem measurableSet_ball] with x hux hxs
          have hv : 0 < u x + ε := by linarith
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
            hηz_one x (Metric.ball_subset_closedBall hxs), one_pow, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
            Real.mul_rpow (inv_nonneg.mpr hv.le) (norm_nonneg _), Real.inv_rpow hv.le,
            ← Real.rpow_neg hv.le, show -(p - 1) - 1 = -p by ring]
        have hvol_2s : (volume (Metric.ball z (2 * s))).toReal =
            (2 : ℝ) ^ N * (volume (Metric.ball z s)).toReal := by
          rw [TauCeti.PDE.volume_ball_eq_ofReal_pow z (by positivity),
            TauCeti.PDE.volume_ball_eq_ofReal_pow z hs,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity), mul_pow, mul_assoc]
        have hC_eq : C_cac * (c_η / s) ^ p * (2 : ℝ) ^ N = (C_grad / s) ^ p := by
          rw [Real.div_rpow hc_η.le hs.le, Real.div_rpow hC_grad_pos.le hs.le]
          dsimp only [C_grad]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]; ring
        have hnn_2s : ∀ᵐ x ∂(volume.restrict (Metric.ball z (2 * s))),
            0 ≤ η_z x ^ n * (u x + ε) ^ (-(p - 1) - 1) * ‖grad_u x‖ ^ p :=
          hu_2s.mono fun x hux ↦ mul_nonneg (mul_nonneg (pow_nonneg (hηz_01 x).1 n)
            (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (norm_nonneg _) p)
        calc ∫⁻ x in Metric.ball z s, ‖(u x + ε)⁻¹ • grad_u x‖ₑ ^ p ∂volume
            ≤ ENNReal.ofReal (∫ x in Metric.ball z (2 * s),
                η_z x ^ n * (u x + ε) ^ (-(p - 1) - 1) * ‖grad_u x‖ ^ p ∂volume) :=
              ((lintegral_mono_ae hpt).trans (lintegral_mono_set hsub_s)).trans_eq
                (ofReal_integral_eq_lintegral_ofReal hLHS_int hnn_2s).symm
          _ ≤ ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s) := by
              rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (hcac.trans ((mul_le_mul_of_nonneg_left hRHS_le
                hC_cac_pos.le).trans_eq (by rw [hvol_2s, ← hC_eq]; ring)))
      rw [hcongr]
      calc (∫⁻ x in Metric.ball z s, ‖(u x + ε)⁻¹ • grad_u x‖ₑ ^ p ∂volume) ^ (1 / p)
          ≤ (ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hp0.le),
              ← Real.rpow_mul (div_nonneg hC_grad_pos.le hs.le), mul_inv_cancel₀ hp0.ne',
              Real.rpow_one]
    have hPW := W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow
      (mu := volume) (Omega := U) (p := ENNReal.ofReal p) hsub W
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp0.le] at hPW
    have hB0 : volume (Metric.ball z s) ≠ 0 := (measure_ball_pos volume z hs).ne'
    have hBtop : volume (Metric.ball z s) ≠ ⊤ := measure_ball_lt_top.ne
    calc _ ≤ ENNReal.ofReal (2 ^ (N + 1) * s) * volume (Metric.ball z s) ^ (-p⁻¹) *
            (ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹) :=
          hPW.trans (mul_le_mul' le_rfl hgrad_lp)
      _ = M_nn := by
          rw [mul_comm (ENNReal.ofReal (C_grad / s)), ← mul_assoc,
            mul_assoc (ENNReal.ofReal (2 ^ (N + 1) * s)), ← ENNReal.rpow_add _ _ hB0 hBtop,
            neg_add_cancel, ENNReal.rpow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity),
            show 2 ^ (N + 1) * s * (C_grad / s) = M_real by
              dsimp only [M_real]; field_simp [hs.ne'],
            ← hM_coe, ENNReal.ofReal_coe_nnreal]
  have hJ := hJN (μ := volume) ((Lp.memLp (W1p.value W)).integrable Fact.out) hBMO hq₀_M
  rw [show R / (2 * √(Fintype.card (Fin N) : ℝ)) = 4 * ρ by
    rw [Fintype.card_fin]
    have hne : √(N : ℝ) ≠ 0 := hsN_pos.ne'
    dsimp only [R, sN]
    field_simp [hne]; ring] at hJ
  have h4ρ_sub : Metric.ball y (4 * ρ) ⊆ Metric.ball y R := Metric.ball_subset_ball (by
    have hs1 : 1 ≤ sN := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := N))
    dsimp only [R]; nlinarith)
  have hu_4ρ : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono h4ρ_sub le_rfl) hu_R
  have hW_4ρ : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
      W1p.value W x = Real.log (u x + ε) ∧ W1p.gradient W x = (u x + ε)⁻¹ • grad_u x :=
    ae_mono (Measure.restrict_mono h4ρ_sub le_rfl) hW_log
  have hpos_4ρ : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
      0 < u x + ε ∧ W1p.value W x = Real.log (u x + ε) :=
    (hu_4ρ.and hW_4ρ).mono fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, h2.1⟩
  have hexp_pos : ∫⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume =
      ∫⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (Real.exp (q₀ * W1p.value W x)) ∂volume :=
    lintegral_congr_ae (hpos_4ρ.mono fun x ⟨hv, hl⟩ ↦ by
      dsimp only; rw [hl, ENNReal.ofReal_rpow_of_pos hv, Real.rpow_def_of_pos hv, mul_comm])
  have hexp_neg : ∫⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume =
      ∫⁻ x in Metric.ball y (4 * ρ),
        ENNReal.ofReal (Real.exp (-(q₀ * W1p.value W x))) ∂volume :=
    lintegral_congr_ae (hpos_4ρ.mono fun x ⟨hv, hl⟩ ↦ by
      dsimp only; rw [hl, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv), Real.inv_rpow hv.le,
        ← Real.rpow_neg hv.le, Real.rpow_def_of_pos hv]; congr 2; ring)
  have hB4_0 : volume (Metric.ball y (4 * ρ)) ≠ 0 :=
    (measure_ball_pos volume y (by positivity)).ne'
  have hB4_top : volume (Metric.ball y (4 * ρ)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [setLAverage_eq, setLAverage_eq, hexp_pos, hexp_neg]
  calc _ = ((∫⁻ x in Metric.ball y (4 * ρ),
            ENNReal.ofReal (Real.exp (q₀ * W1p.value W x)) ∂volume) *
          (∫⁻ x in Metric.ball y (4 * ρ),
            ENNReal.ofReal (Real.exp (-(q₀ * W1p.value W x))) ∂volume)) /
          volume (Metric.ball y (4 * ρ)) ^ 2 := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, sq,
          ENNReal.mul_inv (Or.inl hB4_0) (Or.inl hB4_top)]; ring
    _ ≤ (C_JN_nn : ℝ≥0∞) := by
        calc _ ≤ ((C_JN_nn : ℝ≥0∞) * volume (Metric.ball y (4 * ρ)) ^ 2) /
                volume (Metric.ball y (4 * ρ)) ^ 2 := ENNReal.div_le_div_right hJ _
          _ = _ := ENNReal.mul_div_cancel_right (pow_ne_zero 2 hB4_0) (ENNReal.pow_ne_top hB4_top)
    _ ≤ ENNReal.ofReal ((C_JN_nn : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)

end LogCrossover

/-! ### 4. Negative and Positive Moser Iteration -/

section MoserIter

/-- Negative Moser iteration (`L^{q₀} → L^∞`) for Carathéodory `p`-elliptic supersolutions:
for any `q₀ > 0`, `(u + ε)⁻¹` on `B(y, 2 ρ)` is bounded a.e. by a uniform constant times its
`L^{q₀}` average on `B(y, 4 ρ)`. -/
theorem caratheodory_negMoser {N : ℕ} [NeZero N] {p C₁ C₂ q₀ : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq₀ : 0 < q₀) :
    ∃ C_neg : ℝ, 0 < C_neg ∧
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {y : ℝ^[N]} {ρ ε : ℝ}, 0 < ρ → 0 < ε →
          Metric.ball y (4 * ρ) ⊆ (Ω : Set ℝ^[N]) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ u x) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ a x) →
          ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))),
            ENNReal.ofReal ((u x + ε)⁻¹) ≤ ENNReal.ofReal C_neg *
              (⨍⁻ z in Metric.ball y (4 * ρ),
                ENNReal.ofReal ((u z + ε)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := caratheodoryGain N p
  have hκ1 : 1 < κ := one_lt_caratheodoryGain hp1
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := caratheodory_sobolev_ball_mul_comp (N := N) hp1
    (by nlinarith : p ≤ κ * p) (caratheodoryGain_inv_sub_lt hp1)
  set m : ℕ := Nat.ceil p
  set C_cac : ℝ := (2 * C₂ / C₁) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p / p ^ p
  have hC_cac_nn : 0 ≤ C_cac := by dsimp only [C_cac]; have := sub_pos.mpr hp1; positivity
  set A₀ : ℝ :=
    max 1 (C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η * 2 ^ ((N : ℝ) / (κ * p)))
  set C_M : ℝ := (A₀ * 4) ^ (p * κ / (q₀ * (κ - 1))) * 2 ^ (p * κ / (q₀ * (κ - 1) ^ 2))
  refine ⟨C_M, by dsimp only [C_M]; have := sub_pos.mpr hκ1; positivity, ?_⟩
  intro Ω A u grad_u a hA hsol y ρ ε hρ hε hB4Ω hu_4 ha_4
  set F : ℝ^[N] → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((u x + ε)⁻¹)
  obtain ⟨hu_mΩ, _⟩ := aestronglyMeasurable_val_grad (isCaratheodoryEllipticSupersol_iff.mp hsol).1
  have hu_m4 := hu_mΩ.mono_measure (Measure.restrict_mono hB4Ω le_rfl)
  have hF_m : AEMeasurable F (volume.restrict (Metric.ball y (4 * ρ))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_id.add continuous_const).measurable.inv)).comp_aemeasurable hu_m4.aemeasurable
  have hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, (4 * ρ) / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 4 * ρ → q₀ ≤ γ →
      (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A₀ * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
          (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / γ) := by
    intro ρ₁ ρ₂ γ hlo h12 hhi hγ
    have hρ₁ : 0 < ρ₁ := by linarith
    have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
    have hγ0 : 0 < γ := hq₀.trans_le hγ
    have hB₂4 : Metric.ball y ρ₂ ⊆ Metric.ball y (4 * ρ) := Metric.ball_subset_ball hhi
    have hu_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), 0 ≤ u x :=
      ae_mono (Measure.restrict_mono hB₂4 le_rfl) hu_4
    set q : ℝ := γ / p
    have hq0 : 0 < q := div_pos hγ0 hp0
    set β : ℝ := γ + p - 1
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcut y hρ₁.le h12
    have hV_int : IntegrableOn (fun x ↦ (u x + ε) ^ (-q * p)) (Metric.ball y ρ₂) volume := by
      rw [show -q * p = -γ by dsimp only [q]; field_simp [hp0.ne']]
      refine (integrableOn_const (C := ε ^ (-γ)) measure_ball_lt_top.ne).mono'
        (((measurable_id.pow_const (-γ)).comp
          (continuous_id.add continuous_const).measurable).comp_aemeasurable
          (hu_m4.mono_measure
            (Measure.restrict_mono hB₂4 le_rfl)).aemeasurable).aestronglyMeasurable
        (hu_2.mono fun x hux ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
    have hΦ_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        TauCeti.PDE.negPowTest 0 ε q (u x) = (u x + ε) ^ (-q) ∧
        |deriv (TauCeti.PDE.negPowTest 0 ε q) (u x)| = |-q| * (u x + ε) ^ (-q - 1) :=
      hu_2.mono fun x hux ↦ ⟨by simpa [sub_zero] using TauCeti.PDE.negPowTest_eq_of_ge hux, by
        rw [TauCeti.PDE.deriv_negPowTest_eq_of_ge hε hux, sub_zero, abs_neg, abs_neg,
          abs_of_pos hq0, abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _))]⟩
    have hF_pow : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        F x ^ (κ * γ) = ‖TauCeti.PDE.negPowTest 0 ε q (u x)‖ₑ ^ (κ * p) :=
      (hu_2.and hΦ_ae).mono fun x ⟨hux, hΦe, _⟩ ↦ by
        have hv : 0 < u x + ε := by linarith
        rw [hΦe, Real.eNorm_eq_ofReal (Real.rpow_nonneg hv.le _), Real.rpow_neg hv.le,
          ← Real.inv_rpow hv.le, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv), ← ENNReal.rpow_mul]
        dsimp only [F, q]; congr 1; field_simp [hp0.ne']
    have hF_q : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        ENNReal.ofReal (u x + ε) ^ (-q * p) = F x ^ γ :=
      hu_2.mono fun x hux ↦ by
        have hv : 0 < u x + ε := by linarith
        rw [show -q * p = -γ by dsimp only [q]; field_simp [hp0.ne']]
        dsimp only [F]; rw [ENNReal.ofReal_inv_of_pos hv, ENNReal.inv_rpow, ENNReal.rpow_neg]
    have hcac_le : |-q| ^ p * ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) *
        ((m : ℝ) / p) ^ p) ≤ C_cac := by
      rw [abs_neg, abs_of_pos hq0]
      have hqβ : q / β ≤ 1 / p := by
        dsimp only [q, β]; rw [div_div, div_le_div_iff₀ (by positivity) hp0]; nlinarith
      have hqp_le := Real.rpow_le_rpow (by positivity) hqβ hp0.le
      rw [Real.div_rpow hq0.le hβ0.le, Real.div_rpow zero_le_one hp0.le, Real.one_rpow] at hqp_le
      rw [show q ^ p * ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p) =
          (2 * C₂ / C₁) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p * (q ^ p / β ^ p) by
        rw [div_mul_eq_div_div (2 * C₂) C₁ β, Real.div_rpow (by positivity) hβ0.le]; ring]
      dsimp only [C_cac]
      rw [div_eq_mul_inv ((2 * C₂ / C₁) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p), ← one_div]
      exact mul_le_mul_of_nonneg_left hqp_le (by have := sub_pos.mpr hp1; positivity)
    have hcore := caratheodory_moser_step_core hA hsol hC_S hc_η hκ1 hC_cac_nn
      (fun {_} {r₁} hr₁ {_} hη₁ hηc₁ hηB₁ hηΩ₁ {_} hΦ₁ {_} hL₁ hΦ'₁ ↦
        hsob (isCaratheodoryEllipticSupersol_iff.mp hsol).1 hr₁ hη₁ hηc₁ hηB₁ hηΩ₁ hΦ₁ hL₁ hΦ'₁)
      hρ₁ h12 hε hγ0 hβ0 (by dsimp only [q, β]; field_simp [hp0.ne']; ring) hcac_le
      (hB₂4.trans hB4Ω) hu_2 (ae_mono (Measure.restrict_mono hB₂4 le_rfl) ha_4)
      (hη_sm.of_le (by simp)) hηc hη01 hη_one hηB hη_grad
      (TauCeti.PDE.contDiff_negPowTest (a := 0) (ε := ε) (β := q) hε) (by positivity)
      (TauCeti.PDE.abs_deriv_negPowTest_le hε hq0) hΦ_ae hF_pow hF_q hV_int
    refine hcore.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity))) le_rfl)
    have hrat : (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) ≤ 2 ^ ((N : ℝ) / (κ * p)) :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hρ₁]; linarith) (by positivity)
    have hA_ge : C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η * 2 ^ ((N : ℝ) / (κ * p)) ≤ A₀ :=
      le_max_right _ _
    calc _ ≤ (C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η * 2 ^ ((N : ℝ) / (κ * p))) *
            (ρ₂ / (ρ₂ - ρ₁)) := by gcongr
      _ ≤ A₀ * (ρ₂ / (ρ₂ - ρ₁)) :=
          mul_le_mul_of_nonneg_right hA_ge (div_nonneg hρ₂.le (sub_pos.mpr h12).le)
  simpa only [show (4 * ρ) / 2 = 2 * ρ by ring, F] using
    TauCeti.PDE.moser_iteration hκ1 hp0 hq₀ (le_max_left _ _) (by positivity : 0 < 4 * ρ) hF_m hstep

private lemma caratheodory_posMoser_step_of_le {N : ℕ} [NeZero N] {p C₁ C₂ γ_hi κ_step : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hγ_hi0 : 0 < γ_hi) (hγ_hi1 : γ_hi < p - 1)
    (hκ1 : 1 < κ_step) (hκ_dim : p⁻¹ - (κ_step * p)⁻¹ < (N : ℝ)⁻¹) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {y : ℝ^[N]} {ρ₁ ρ₂ k ε γ : ℝ},
          0 < ρ₁ → ρ₁ < ρ₂ → 0 < k → 0 < ε → 0 < γ → γ ≤ γ_hi →
          Metric.ball y ρ₂ ⊆ (Ω : Set ℝ^[N]) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), 0 ≤ u x ∧ u x ≤ k) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), 0 ≤ a x) →
          (⨍⁻ x in Metric.ball y ρ₁, ENNReal.ofReal (u x + ε) ^ (κ_step * γ) ∂volume) ^
              (1 / (κ_step * γ)) ≤
            ENNReal.ofReal ((C_pos * (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ_step * p)) *
              (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
              (⨍⁻ x in Metric.ball y ρ₂, ENNReal.ofReal (u x + ε) ^ γ ∂volume) ^ (1 / γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set β_star : ℝ := p - 1 - γ_hi
  have hβ_pos : 0 < β_star := sub_pos.mpr hγ_hi1
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := caratheodory_sobolev_ball_mul_comp (N := N) hp1
    (by nlinarith : p ≤ κ_step * p) hκ_dim
  set m : ℕ := Nat.ceil p
  set C_cac : ℝ := (2 * C₂ / C₁) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p *
    (γ_hi / (p * β_star)) ^ p
  have hC_cac_nn : 0 ≤ C_cac := by dsimp only [C_cac]; have := sub_pos.mpr hp1; positivity
  set C_pos : ℝ := C_S * 2 * (C_cac + (m : ℝ) ^ p) ^ (1 / p) * c_η
  refine ⟨C_pos, by dsimp only [C_pos]; positivity, ?_⟩
  intro Ω A u grad_u a hA hsol y ρ₁ ρ₂ k ε γ hρ₁ h12 hk0 hε hγ0 hγ_le hB₂Ω huk ha_2
  set q : ℝ := γ / p
  have hq0 : 0 < q := div_pos hγ0 hp0
  set β : ℝ := p - 1 - γ
  have hβ_ge : β_star ≤ β := by dsimp only [β, β_star]; linarith
  have hβ0 : 0 < β := hβ_pos.trans_le hβ_ge
  obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcut y hρ₁.le h12
  obtain ⟨hu_mΩ, _⟩ := aestronglyMeasurable_val_grad (isCaratheodoryEllipticSupersol_iff.mp hsol).1
  have hV_int : IntegrableOn (fun x ↦ (u x + ε) ^ (q * p)) (Metric.ball y ρ₂) volume := by
    rw [show q * p = γ by dsimp only [q]; field_simp [hp0.ne']]
    refine (integrableOn_const (C := (k + ε) ^ γ) measure_ball_lt_top.ne).mono'
      (((continuous_id.add continuous_const).rpow_const fun _ ↦
        Or.inr hγ0.le).comp_aestronglyMeasurable
        (hu_mΩ.mono_measure (Measure.restrict_mono hB₂Ω le_rfl))) (huk.mono fun x hxb ↦ ?_)
    have hv : 0 < u x + ε := by linarith [hxb.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.le _)]
    exact Real.rpow_le_rpow hv.le (by linarith [hxb.2]) hγ0.le
  have hΦ_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      TauCeti.PDE.posPowClamp 0 k ε q (u x) = (u x + ε) ^ q ∧
      |deriv (TauCeti.PDE.posPowClamp 0 k ε q) (u x)| = |q| * (u x + ε) ^ (q - 1) :=
    huk.mono fun x hxb ↦ ⟨by simpa [sub_zero] using TauCeti.PDE.posPowClamp_eq_of_mem hxb.1 hxb.2,
      by
        have hv : 0 < u x + ε := by linarith [hxb.1]
        rw [TauCeti.PDE.deriv_posPowClamp_eq_of_mem hk0 hε hxb.1 hxb.2, sub_zero, abs_of_pos hq0,
          abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hv.le _))]⟩
  set F : ℝ^[N] → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u x + ε)
  have hF_pow : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      F x ^ (κ_step * γ) = ‖TauCeti.PDE.posPowClamp 0 k ε q (u x)‖ₑ ^ (κ_step * p) :=
    (huk.and hΦ_ae).mono fun x ⟨hxb, hΦe, _⟩ ↦ by
      have hv : 0 < u x + ε := by linarith [hxb.1]
      rw [hΦe, Real.eNorm_eq_ofReal (Real.rpow_nonneg hv.le _),
        ← ENNReal.ofReal_rpow_of_pos hv, ← ENNReal.rpow_mul]
      dsimp only [F, q]; congr 1; field_simp [hp0.ne']
  have hF_q : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
      ENNReal.ofReal (u x + ε) ^ (q * p) = F x ^ γ :=
    Eventually.of_forall fun _ ↦ by dsimp only [F, q]; rw [div_mul_cancel₀ _ hp0.ne']
  have hcac_le : |q| ^ p * ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) *
      ((m : ℝ) / p) ^ p) ≤ C_cac := by
    rw [abs_of_pos hq0]
    have hqβ : q / β ≤ γ_hi / (p * β_star) := by
      dsimp only [q]; rw [div_div]
      exact div_le_div₀ hγ_hi0.le hγ_le (by positivity) (mul_le_mul_of_nonneg_left hβ_ge hp0.le)
    have hqp_le := Real.rpow_le_rpow (by positivity) hqβ hp0.le
    rw [Real.div_rpow hq0.le hβ0.le] at hqp_le
    rw [show q ^ p * ((2 * C₂ / (C₁ * β)) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p) =
        (2 * C₂ / C₁) ^ p * (p - 1) ^ (p - 1) * ((m : ℝ) / p) ^ p * (q ^ p / β ^ p) by
      rw [div_mul_eq_div_div (2 * C₂) C₁ β, Real.div_rpow (by positivity) hβ0.le]; ring]
    dsimp only [C_cac]
    exact mul_le_mul_of_nonneg_left hqp_le (by have := sub_pos.mpr hp1; positivity)
  exact caratheodory_moser_step_core hA hsol hC_S hc_η hκ1 hC_cac_nn
    (fun {_} {r₁} hr₁ {_} hη₁ hηc₁ hηB₁ hηΩ₁ {_} hΦ₁ {_} hL₁ hΦ'₁ ↦
      hsob (isCaratheodoryEllipticSupersol_iff.mp hsol).1 hr₁ hη₁ hηc₁ hηB₁ hηΩ₁ hΦ₁ hL₁ hΦ'₁)
    hρ₁ h12 hε hγ0 hβ0 (by dsimp only [q, β]; field_simp [hp0.ne']; ring) hcac_le
    hB₂Ω (huk.mono fun _ h ↦ h.1) ha_2 (hη_sm.of_le (by simp)) hηc hη01 hη_one hηB hη_grad
    (TauCeti.PDE.contDiff_posPowClamp hk0 hε)
    (mul_nonneg hq0.le ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _)))
    (TauCeti.PDE.abs_deriv_posPowClamp_le hk0 hε hq0) hΦ_ae hF_pow hF_q hV_int

/-- Positive Moser iteration from `q₀ = γ_top / caratheodoryGain N p ^ m` to `q_tgt` for bounded
nonnegative Carathéodory `p`-elliptic supersolutions. -/
theorem caratheodory_posMoser_iter_of_le {N : ℕ} [NeZero N] {p C₁ C₂ γ_top q_tgt : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hγ_pos : 0 < γ_top) (hγ_lt : γ_top < p - 1)
    (hγ_qt : γ_top < q_tgt) (hq_dim : p⁻¹ - (p * (q_tgt / γ_top))⁻¹ < (N : ℝ)⁻¹) (m : ℕ) :
    let q₀ := γ_top / caratheodoryGain N p ^ m
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {y : ℝ^[N]} {ρ k ε : ℝ}, 0 < ρ → 0 < k → 0 < ε →
          Metric.ball y (4 * ρ) ⊆ (Ω : Set ℝ^[N]) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ u x ∧ u x ≤ k) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ a x) →
          (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x + ε) ^ q_tgt ∂volume) ^
              (1 / q_tgt) ≤
            ENNReal.ofReal C_pos *
              (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^
                (1 / q₀) := by
  intro q₀
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := caratheodoryGain N p
  have hκ1 : 1 < κ := one_lt_caratheodoryGain hp1
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hq₀_pos : 0 < q₀ := div_pos hγ_pos (pow_pos hκ0 m)
  obtain ⟨C_it, hC_it, hiter_step⟩ := caratheodory_posMoser_step_of_le (N := N) hp1 hC₁ hC₂
    hγ_pos hγ_lt hκ1 (caratheodoryGain_inv_sub_lt hp1)
  set κ_fin : ℝ := q_tgt / γ_top
  have hκf_pos : 0 < κ_fin := div_pos (hγ_pos.trans hγ_qt) hγ_pos
  obtain ⟨C_fin, hC_fin, hfin_step⟩ := caratheodory_posMoser_step_of_le (N := N) hp1 hC₁ hC₂
    hγ_pos hγ_lt ((one_lt_div hγ_pos).mpr hγ_qt) (by rwa [mul_comm κ_fin p])
  let fac : ℕ → ℝ := fun j ↦
    (C_it * 2 ^ ((N : ℝ) / (κ * p)) * (4 * ((m : ℝ) + 1))) ^ (p / (κ ^ j * q₀))
  have hfac_pos : ∀ j, 0 < fac j := fun j ↦ by dsimp only [fac]; positivity
  set C_iter_tot : ℝ := ∏ j ∈ Finset.range m, fac j
  set C_fin_fac : ℝ := (C_fin * 2 ^ ((N : ℝ) / (κ_fin * p)) * 4) ^ (p / γ_top)
  refine ⟨C_fin_fac * C_iter_tot, mul_pos (by dsimp only [C_fin_fac]; positivity)
    (Finset.prod_pos fun j _ ↦ hfac_pos j), ?_⟩
  intro Ω A u grad_u a hA hsol y ρ k ε hρ hk hε hB4Ω huk ha_4
  let r : ℕ → ℝ := fun j ↦ 4 * ρ - (j : ℝ) * (ρ / ((m : ℝ) + 1))
  let γ : ℕ → ℝ := fun j ↦ κ ^ j * q₀
  have hr_bounds : ∀ j ≤ m, 3 * ρ < r j ∧ r j ≤ 4 * ρ := fun j hj ↦ by
    have hj_lt : (j : ℝ) / ((m : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_of_le hj)
    have hmul : (j : ℝ) * (ρ / ((m : ℝ) + 1)) < ρ := by
      rw [mul_div_assoc']
      exact ((mul_lt_mul_of_pos_right hj_lt hρ).trans_eq (one_mul _)).trans_eq' (by ring)
    have hnn : 0 ≤ (j : ℝ) * (ρ / ((m : ℝ) + 1)) := by positivity
    dsimp only [r]; exact ⟨by linarith, by linarith⟩
  have hγ_le : ∀ j ≤ m, γ j ≤ γ_top := fun j hj ↦ by
    dsimp only [γ, q₀]; change κ ^ j * (γ_top / κ ^ m) ≤ γ_top
    rw [mul_div_assoc', mul_comm (κ ^ j)]
    exact div_le_of_le_mul₀ (pow_nonneg hκ0.le m) hγ_pos.le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hκ1.le hj) hγ_pos.le)
  have hind : ∀ j ≤ m,
      (⨍⁻ x in Metric.ball y (r j), ENNReal.ofReal (u x + ε) ^ γ j ∂volume) ^ (1 / γ j) ≤
        ENNReal.ofReal (∏ i ∈ Finset.range j, fac i) *
          (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^ (1 / q₀) := by
    intro j hj; induction j with
    | zero => simp [r, γ]
    | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      obtain ⟨hrj_lo, hrj_hi⟩ := hr_bounds j hj_le
      obtain ⟨hrj1_lo, _⟩ := hr_bounds (j + 1) hj
      have hrj_pos : 0 < r j := by linarith
      have hrj1_pos : 0 < r (j + 1) := by linarith
      have h12 : r (j + 1) < r j := by
        dsimp only [r]; push_cast; have hpos : 0 < ρ / ((m : ℝ) + 1) := by positivity
        linarith [show ((j : ℝ) + 1) * (ρ / ((m : ℝ) + 1)) =
          (j : ℝ) * (ρ / ((m : ℝ) + 1)) + ρ / ((m : ℝ) + 1) by ring]
      have hB_j := (Metric.ball_subset_ball hrj_hi).trans hB4Ω
      have hstep := hiter_step hA hsol hrj1_pos h12 hk hε (mul_pos (pow_pos hκ0 j) hq₀_pos)
        (hγ_le j hj_le) hB_j
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball hrj_hi) le_rfl) huk)
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball hrj_hi) le_rfl) ha_4)
      have hfac_le : (C_it * (r j / r (j + 1)) ^ ((N : ℝ) / (κ * p)) *
          (r j / (r j - r (j + 1)))) ^ (p / γ j) ≤ fac j := by
        dsimp only [fac, γ]; refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have hrat1 : r j / r (j + 1) ≤ 2 := (div_le_iff₀ hrj1_pos).mpr (by linarith)
        have hrat2 : r j / (r j - r (j + 1)) ≤ 4 * ((m : ℝ) + 1) := by
          rw [show r j - r (j + 1) = ρ / ((m : ℝ) + 1) by dsimp only [r]; push_cast; ring,
            div_div_eq_mul_div, div_le_iff₀ hρ]
          calc r j * ((m : ℝ) + 1) ≤ (4 * ρ) * ((m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hrj_hi (by positivity)
            _ = 4 * ((m : ℝ) + 1) * ρ := by ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hrat1 (by positivity)) hC_it.le)
          hrat2 (div_nonneg hrj_pos.le (sub_pos.mpr h12).le) (by positivity)
      calc (⨍⁻ x in Metric.ball y (r (j + 1)), ENNReal.ofReal (u x + ε) ^ γ (j + 1) ∂volume) ^
              (1 / γ (j + 1))
          ≤ ENNReal.ofReal (fac j) *
              (⨍⁻ x in Metric.ball y (r j), ENNReal.ofReal (u x + ε) ^ γ j ∂volume) ^
                (1 / γ j) := by
            rw [show γ (j + 1) = κ * γ j by dsimp only [γ]; rw [pow_succ']; ring]
            exact hstep.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hfac_le) le_rfl)
        _ ≤ ENNReal.ofReal (fac j) * (ENNReal.ofReal (∏ i ∈ Finset.range j, fac i) *
              (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^
                (1 / q₀)) := mul_le_mul' le_rfl (ih hj_le)
        _ = ENNReal.ofReal (∏ i ∈ Finset.range (j + 1), fac i) *
              (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^
                (1 / q₀) := by
            rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range j, fac i),
              ENNReal.ofReal_mul (hfac_pos j).le, mul_assoc]
  obtain ⟨hrm_lo, hrm_hi⟩ := hr_bounds m le_rfl
  have hrm_pos : 0 < r m := by linarith
  have h2m : 2 * ρ < r m := by linarith
  have hBm_sub : Metric.ball y (r m) ⊆ Metric.ball y (4 * ρ) := Metric.ball_subset_ball hrm_hi
  have hfin := hfin_step hA hsol (by positivity : 0 < 2 * ρ) h2m hk hε hγ_pos le_rfl
    (hBm_sub.trans hB4Ω) (ae_mono (Measure.restrict_mono hBm_sub le_rfl) huk)
    (ae_mono (Measure.restrict_mono hBm_sub le_rfl) ha_4)
  have hfin_le : (C_fin * (r m / (2 * ρ)) ^ ((N : ℝ) / (κ_fin * p)) *
      (r m / (r m - 2 * ρ))) ^ (p / γ_top) ≤ C_fin_fac := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hr1 : r m / (2 * ρ) ≤ 2 := (div_le_iff₀ (by positivity : 0 < 2 * ρ)).mpr (by linarith)
    have hr2 : r m / (r m - 2 * ρ) ≤ 4 := (div_le_iff₀ (sub_pos.mpr h2m)).mpr (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hrm_pos.le (by positivity)) hr1 (by positivity)) hC_fin.le)
      hr2 (div_nonneg hrm_pos.le (sub_pos.mpr h2m).le) (by positivity)
  have hm_bd := hind m le_rfl
  rw [show γ m = γ_top by
    dsimp only [γ, q₀]; exact mul_div_cancel₀ _ (pow_ne_zero m hκ0.ne')] at hm_bd
  rw [show κ_fin * γ_top = q_tgt by
    dsimp only [κ_fin]; exact div_mul_cancel₀ _ hγ_pos.ne'] at hfin
  calc (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x + ε) ^ q_tgt ∂volume) ^ (1 / q_tgt)
      ≤ ENNReal.ofReal C_fin_fac *
          (⨍⁻ x in Metric.ball y (r m), ENNReal.ofReal (u x + ε) ^ γ_top ∂volume) ^
            (1 / γ_top) :=
        hfin.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hfin_le) le_rfl)
    _ ≤ ENNReal.ofReal C_fin_fac * (ENNReal.ofReal C_iter_tot *
          (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^ (1 / q₀)) :=
        mul_le_mul' le_rfl hm_bd
    _ = ENNReal.ofReal (C_fin_fac * C_iter_tot) *
          (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^ (1 / q₀) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by dsimp only [C_fin_fac]; positivity)]

end MoserIter

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness: for `N = 2` and `p = 2`, the constant function `u ≡ 1` on `⊤ : Opens ℝ^[2]`
satisfies all hypotheses of the Carathéodory Moser iteration estimates for the Laplacian
`A(x, ξ) = ξ`. -/
theorem exists_caratheodory_moser_witness :
    ∃ (Ω : Opens ℝ^[2]) (A : ℝ^[2] → ℝ^[2] → ℝ^[2]) (u : ℝ^[2] → ℝ) (grad_u : ℝ^[2] → ℝ^[2]),
      IsCaratheodoryPElliptic (Ω : Set ℝ^[2]) A 2 1 1 ∧
      IsCaratheodoryEllipticSupersol Ω A 2 u grad_u 0 ∧
      Metric.ball (0 : ℝ^[2]) (16 * √(2 : ℝ) * 1) ⊆ (Ω : Set ℝ^[2]) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[2]) (16 * √(2 : ℝ) * 1))), 0 ≤ u x) := by
  refine ⟨⊤, fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ, fun _ ↦ 1, 0,
    isCaratheodoryPElliptic_pLaplace Set.univ (by norm_num), ?_, Set.subset_univ _,
    Eventually.of_forall fun _ ↦ zero_le_one⟩
  have hloc : IsLocW1pOn 2 (⊤ : Opens ℝ^[2]) (fun _ : ℝ^[2] ↦ (1 : ℝ)) 0 := by
    have hcd := IsLocW1pOn.of_contDiffOn (N := 2) (p := 2) (by norm_num)
      (contDiffOn_const (c := (1 : ℝ)) (s := ((⊤ : Opens ℝ^[2]) : Set ℝ^[2])))
    have hg0 : ∇ (fun _ : ℝ^[2] ↦ (1 : ℝ)) = 0 := by ext x; simp [gradient]
    rw [hg0] at hcd
    exact hcd
  refine isCaratheodoryEllipticSupersol_iff.mpr ⟨hloc, locallyIntegrableOn_const 0, fun φ _ ↦ ?_⟩
  exact ⟨by simp, by simp, by simp⟩

end Witness

end EllipticPDE

end
