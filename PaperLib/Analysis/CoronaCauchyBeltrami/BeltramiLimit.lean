module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiSmooth

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Beltrami Approximation Limits for Compactly Supported Coefficients

This module bridges smooth compactly supported Beltrami diffeomorphisms (`BeltramiSmooth`) to
general compactly supported measurable Beltrami coefficients via mollification and uniform
inverse Morrey convergence:

- `Complex.planarWirtingerDeriv_ae_eq_one_add_beurlingLp`: `∂ ψ = 1 + B_p (∂̄ ψ)` a.e. for
  normalized `C¹` Beltrami maps.
- `Complex.exists_smooth_beltrami_approx_of_compact`: mollifying any measurable compactly
  supported Beltrami coefficient `ν` (`‖ν‖ ≤ k < 1`) produces smooth Beltrami diffeomorphisms
  `ψs n` converging uniformly (together with their inverses `(ψs n).symm`) to a global
  homeomorphism `ψ : ℂ ≃ₜ ℂ`, with `L^p` convergence of `∂̄ (ψs n)` and `∂ (ψs n)`.
- `Complex.IsCompactBeltramiSolution.exists_smooth_approx`: specializes the approximation to
  any existing `IsCompactBeltramiSolution k μ ρ`, identifying the limit homeomorphism with `ρ`.
-/

public section

noncomputable section

namespace Complex

open MeasureTheory Metric Set Filter TopologicalSpace Bornology
open scoped ComplexConjugate Topology ENNReal NNReal Real ContDiff Distributions Convolution

/-! ### Section 1: Beurling identity for normalized `C¹` Beltrami maps -/

section BeurlingHelper

/-- For a `C¹` map `ψ : ℂ → ℂ` satisfying `ψ z = z + cauchyTransform (∂̄ ψ) z` with compactly
supported `∂̄ ψ ∈ L^p(ℂ)` (`1 < p < ∞`), we have `∂ ψ = 1 + B_p (∂̄ ψ)` almost everywhere. -/
theorem planarWirtingerDeriv_ae_eq_one_add_beurlingLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {R : ℝ} {ψ : ℂ → ℂ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_T : ∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z)
    (hψ_supp : Function.support (planarWirtingerDerivBar ψ) ⊆ closedBall 0 R)
    (hbar_p : MemLp (planarWirtingerDerivBar ψ) p volume) :
    planarWirtingerDeriv ψ =ᵐ[volume]
      fun z ↦ 1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
        (hbar_p.toLp (planarWirtingerDerivBar ψ)) z := by
  have hT_eq : TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) = fun z ↦ ψ z - z :=
    funext fun z ↦ by linear_combination -(hψ_T z)
  have hT_cd : ContDiff ℝ 1 (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) :=
    hT_eq ▸ hψ_cd.sub contDiff_id
  have hbeurl := TauCeti.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp_of_memLp
    hp1 hp_top hbar_p hψ_supp hT_cd
  have hψ_eq : ψ = id + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) :=
    funext hψ_T
  filter_upwards [hbeurl] with z hz
  have hW : TauCeti.wirtingerDeriv ψ z 1 =
      1 + TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) z 1 := by
    calc TauCeti.wirtingerDeriv ψ z 1
        = TauCeti.wirtingerDeriv (id + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) z 1 :=
          congrArg (fun f ↦ TauCeti.wirtingerDeriv f z 1) hψ_eq
      _ = (TauCeti.wirtingerDeriv id z +
            TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) z) 1 := by
          rw [TauCeti.wirtingerDeriv_add differentiableAt_id (hT_cd.differentiable one_ne_zero z)]
      _ = 1 + TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) z 1 := by
          rw [TauCeti.wirtingerDeriv_id]; rfl
  rw [planarWirtingerDeriv_apply, hW, hz]

end BeurlingHelper

/-! ### Section 2: Smooth Beltrami approximation of compactly supported Beltrami coefficients -/

section BeltramiApprox

/-- For any compactly supported measurable Beltrami coefficient `ν` with `‖ν z‖ ≤ k < 1` a.e. and
`ν = 0` a.e. outside `closedBall 0 R`, and any `2 < p < ∞` with `k * ‖beurlingLp p‖ < 1`,
mollifying `ν` produces smooth `C^∞` coefficients `νs n` and smooth `C¹` Beltrami diffeomorphisms
`ψs n : ℂ ≃ₜ ℂ` converging uniformly (together with their inverses `(ψs n).symm`) to a global
homeomorphism `ψ : ℂ ≃ₜ ℂ`, with `L^p` convergence of `∂̄ (ψs n)` and `∂ (ψs n)`. -/
theorem exists_smooth_beltrami_approx_of_compact {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hR : 0 < R) {ν : ℂ → ℂ} (hν_meas : AEStronglyMeasurable ν volume)
    (hν_le : ∀ᵐ z : ℂ ∂volume, ‖ν z‖ ≤ k)
    (hν_out : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R → ν z = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hp_gt2 : 2 < p)
    (hkB : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    ∃ (ψ : ℂ ≃ₜ ℂ) (h_lim : ℂ → ℂ) (νs : ℕ → ℂ → ℂ) (ψs : ℕ → (ℂ ≃ₜ ℂ)),
      (∀ n, ContDiff ℝ ∞ (νs n) ∧ Function.support (νs n) ⊆ closedBall 0 (R + 1) ∧
        ∀ z : ℂ, ‖νs n z‖ ≤ k) ∧
      (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ νs n z) atTop (𝓝 (ν z))) ∧
      (∀ n, ContDiff ℝ 1 (ψs n : ℂ → ℂ) ∧ ContDiff ℝ 1 ((ψs n).symm : ℂ → ℂ) ∧
        (∀ z : ℂ, 0 < complexJacobian (ψs n) z) ∧
        (∀ z : ℂ, planarWirtingerDerivBar (ψs n) z = νs n z * planarWirtingerDeriv (ψs n) z)) ∧
      TendstoUniformly (fun n ↦ (ψs n : ℂ → ℂ)) (ψ : ℂ → ℂ) atTop ∧
      TendstoUniformly (fun n ↦ ((ψs n).symm : ℂ → ℂ)) (ψ.symm : ℂ → ℂ) atTop ∧
      (∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform h_lim z) ∧
      ∃ hh_p : MemLp h_lim p volume,
        Function.support h_lim ⊆ closedBall 0 (R + 1) ∧
        (∀ᵐ z : ℂ ∂volume, h_lim z =
          ν z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim) z)) ∧
        Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (ψs n) z -
            (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim) z)) p volume)
          atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := hp1.ne_bot
  have hR1 : 0 < R + 1 := by linarith
  have hdenom : 0 < 1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ := sub_pos.2 hkB
  -- Step 1: Truncate `ν` to an everywhere bounded, compactly supported `ν₀ =ᵐ ν`.
  let ν₀ : ℂ → ℂ := (closedBall (0 : ℂ) R ∩ {z : ℂ | ‖ν z‖ ≤ k}).indicator ν
  have hν₀_ae : ν₀ =ᵐ[volume] ν := by
    filter_upwards [hν_le, hν_out] with z hle hout
    dsimp only [ν₀]
    by_cases hzm : z ∈ closedBall (0 : ℂ) R
    · exact indicator_of_mem (s := closedBall (0 : ℂ) R ∩ {w : ℂ | ‖ν w‖ ≤ k}) ⟨hzm, hle⟩ ν
    · rw [indicator_of_notMem (s := closedBall (0 : ℂ) R ∩ {w : ℂ | ‖ν w‖ ≤ k})
        (fun h ↦ hzm h.1), hout hzm]
  have hν₀_meas : AEStronglyMeasurable ν₀ volume := hν_meas.congr hν₀_ae.symm
  have hν₀_le : ∀ z : ℂ, ‖ν₀ z‖ ≤ k := fun z ↦ by
    dsimp only [ν₀]
    by_cases h : z ∈ closedBall (0 : ℂ) R ∩ {w : ℂ | ‖ν w‖ ≤ k}
    · rw [indicator_of_mem h]; exact h.2
    · rw [indicator_of_notMem h, norm_zero]; exact hk0
  have hν₀_supp : Function.support ν₀ ⊆ closedBall 0 R := fun z hz ↦ by
    by_contra hnot
    exact hz (by
      dsimp only [ν₀]
      exact indicator_of_notMem (s := closedBall (0 : ℂ) R ∩ {w : ℂ | ‖ν w‖ ≤ k})
        (fun h ↦ hnot h.1) ν)
  have hν₀_p : MemLp ν₀ p volume := by
    have hind : MemLp ((closedBall (0 : ℂ) R).indicator fun _ ↦ k) p volume :=
      memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet k
        (.inr measure_closedBall_lt_top.ne)
    refine hind.mono' hν₀_meas (ae_of_all _ fun z ↦ ?_)
    by_cases hzm : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hzm]; exact hν₀_le z
    · rw [indicator_of_notMem hzm, Function.notMem_support.1 fun h' ↦ hzm (hν₀_supp h'), norm_zero]
  have hν₀_int : Integrable ν₀ volume :=
    integrable_of_memLp_of_support_subset hp1.le hν₀_p hν₀_supp
  have hν₀_loc : LocallyIntegrable ν₀ volume := hν₀_int.locallyIntegrable
  -- Step 2: Mollify `ν₀` with a shrinking family of normed `ContDiffBump` functions.
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    { rIn := (2 * ((n : ℝ) + 1))⁻¹
      rOut := ((n : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact inv_strictAnti₀ hn (by linarith) }
  let νs : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ν₀
  have hνs_cd : ∀ n, ContDiff ℝ ∞ (νs n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hν₀_loc
  have hνs_supp : ∀ n, Function.support (νs n) ⊆ closedBall 0 (R + 1) := fun n ↦ by
    refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at hx
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hν₀_supp hy)
    have hrOut_le : (φ n).rOut ≤ 1 := by
      dsimp only [φ]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [mem_closedBall_zero_iff]
    calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ 1 + R := by linarith
      _ = R + 1 := by ring
  have hνs_le : ∀ n (z : ℂ), ‖νs n z‖ ≤ k := fun n z ↦ by
    dsimp only [νs]
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    have hnorm_int : Integrable (fun t ↦ (φ n).normed volume t * k) volume :=
      (((φ n).contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed).mul_const k
    have hmeas_t : AEStronglyMeasurable (fun t ↦ ((φ n).normed volume t) • ν₀ (z - t)) volume :=
      (((φ n).contDiff_normed (n := 0)).continuous.aestronglyMeasurable).smul
        (hν₀_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume z))
    have hpt_le : ∀ t : ℂ, ‖((φ n).normed volume t) • ν₀ (z - t)‖ ≤
        (φ n).normed volume t * k := fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hν₀_le (z - t)) ((φ n).nonneg_normed t)
    have hint_f : Integrable (fun t ↦ ‖((φ n).normed volume t) • ν₀ (z - t)‖) volume :=
      hnorm_int.mono' hmeas_t.norm (ae_of_all _ fun t ↦ by rw [norm_norm]; exact hpt_le t)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_f hnorm_int hpt_le).trans_eq ?_)
    rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hνs_lim : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ νs n z) atTop (𝓝 (ν z)) := by
    have hrOut_tend : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
      simpa [φ, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
      Eventually.of_forall fun n ↦ by
        dsimp only [φ]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hrOut_tend hratio hν₀_loc
    filter_upwards [hconv, hν₀_ae] with z hz hzeq
    simpa [νs, hzeq] using hz
  -- Step 3: Solve each smooth Beltrami equation `νs n` via `exists_smooth_beltrami_diffeo`.
  have hex_smooth : ∀ n, ∃ ψ : ℂ ≃ₜ ℂ,
      ContDiff ℝ 1 (ψ : ℂ → ℂ) ∧
      ContDiff ℝ 1 (ψ.symm : ℂ → ℂ) ∧
      (∀ z : ℂ, 0 < complexJacobian ψ z) ∧
      (∀ z : ℂ, planarWirtingerDerivBar ψ z = νs n z * planarWirtingerDeriv ψ z) ∧
      Tendsto (fun z : ℂ ↦ ψ z - z) (cocompact ℂ) (𝓝 0) ∧
      (∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z) ∧
      Function.support (planarWirtingerDerivBar ψ) ⊆ closedBall 0 (R + 1) ∧
      (∃ hbar_p : MemLp (planarWirtingerDerivBar ψ) p volume,
        ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ψ z =
          νs n z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hbar_p.toLp (planarWirtingerDerivBar ψ)) z)) ∧
      (∀ w : ℂ, ψ.symm w = w + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w) ∧
      (∀ w : ℂ, ‖planarWirtingerDerivBar ψ.symm w‖ ≤ k * ‖planarWirtingerDeriv ψ.symm w‖) ∧
      (∀ w : ℂ, ψ.symm w ∉ closedBall 0 (R + 1) → planarWirtingerDerivBar ψ.symm w = 0) :=
    fun n ↦ exists_smooth_beltrami_diffeo hk0 hk1 (hνs_cd n) (hνs_supp n) (hνs_le n)
      hp1 hp_top hp_gt2 hkB
  choose ψs hψs_cd hψs_symm_cd hψs_jac hψs_belt _hψs_tend hψs_T hψs_supp hψs_fix
    hψs_inv_T hψs_inv_le hψs_inv_out using hex_smooth
  -- Step 4: Solve the limit fixed-point equation `u = ν₀ * (1 + B_p u)` in `Lp ℂ p volume`.
  have hν₀_top : MemLp ν₀ ⊤ volume := memLp_top_of_bound hν₀_meas k (ae_of_all _ hν₀_le)
  set ν₀_inf : Lp ℂ ⊤ (volume : Measure ℂ) := hν₀_top.toLp ν₀
  have hν₀_inf_norm : ‖ν₀_inf‖ ≤ k := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hk0 ?_
    rw [eLpNorm_exponent_top hν₀_meas]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hν₀_le)
  set mul_ν₀ : Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p ν₀_inf
  have hmul_le : ∀ w : Lp ℂ p (volume : Measure ℂ), ‖mul_ν₀ w‖ ≤ k * ‖w‖ := fun w ↦ by
    have hcoe : (mul_ν₀ w : ℂ → ℂ) =ᵐ[volume] (ν₀_inf • w : Lp ℂ p (volume : Measure ℂ)) := by
      filter_upwards [
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) ν₀_inf w,
        MeasureTheory.Lp.coeFn_lpSMul (r := p) ν₀_inf w] with z h1 h2
      dsimp only [mul_ν₀]
      rw [ContinuousLinearMap.holderL_apply_apply, h1, h2]
      rfl
    have hEq : mul_ν₀ w = (ν₀_inf • w : Lp ℂ p (volume : Measure ℂ)) := Lp.ext hcoe
    rw [hEq]
    exact (MeasureTheory.Lp.norm_smul_le ν₀_inf w).trans
      (mul_le_mul_of_nonneg_right hν₀_inf_norm (norm_nonneg w))
  set K_p : ℝ≥0 := ⟨k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖, by positivity⟩
  have hKp_lt : K_p < 1 := by exact_mod_cast hkB
  let Φ : Lp ℂ p (volume : Measure ℂ) → Lp ℂ p (volume : Measure ℂ) :=
    fun v ↦ hν₀_p.toLp ν₀ + mul_ν₀ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v)
  have hΦ_contr : ContractingWith K_p Φ := by
    refine ⟨hKp_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ v₁ - Φ v₂ =
        mul_ν₀ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)) := by
      simp [Φ, map_sub]
    rw [hsub]
    calc ‖mul_ν₀ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂))‖
        ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)‖ := hmul_le _
      _ ≤ k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) := by
          gcongr
          exact (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm _
      _ = (K_p : ℝ) * ‖v₁ - v₂‖ := by
          change k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) =
            (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖v₁ - v₂‖
          ring
  set u : Lp ℂ p (volume : Measure ℂ) := hΦ_contr.fixedPoint Φ
  have hu_fix : Φ u = u := hΦ_contr.fixedPoint_isFixedPt
  have hu_ae : (u : ℂ → ℂ) =ᵐ[volume] fun z ↦
      ν₀ z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u z) := by
    have h1 : (Φ u : ℂ → ℂ) =ᵐ[volume] u := by rw [hu_fix]
    filter_upwards [h1,
      Lp.coeFn_add (hν₀_p.toLp ν₀) (mul_ν₀ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u)),
      hν₀_p.coeFn_toLp,
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) ν₀_inf
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u),
      hν₀_top.coeFn_toLp] with z h1 h2 h3 h4 h5
    rw [← h1, h2, Pi.add_apply, h3]
    dsimp only [mul_ν₀]
    rw [ContinuousLinearMap.holderL_apply_apply, h4, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, h5]
    ring
  let h_lim : ℂ → ℂ := (closedBall (0 : ℂ) (R + 1)).indicator (u : ℂ → ℂ)
  have hh_ae_u : h_lim =ᵐ[volume] (u : ℂ → ℂ) := by
    filter_upwards [hu_ae] with z hz
    by_cases hzm : z ∈ closedBall (0 : ℂ) (R + 1)
    · simp [h_lim, hzm]
    · have hzmR : z ∉ closedBall (0 : ℂ) R := fun h' ↦
        hzm (closedBall_subset_closedBall (by linarith) h')
      have hν0 : ν₀ z = 0 := Function.notMem_support.1 fun h' ↦ hzmR (hν₀_supp h')
      simp [h_lim, hzm, hz, hν0]
  have hh_p : MemLp h_lim p volume := (Lp.memLp u).ae_eq hh_ae_u.symm
  have hh_toLp_eq : hh_p.toLp h_lim = u := by
    apply Lp.ext
    exact hh_p.coeFn_toLp.trans hh_ae_u
  have hh_supp : Function.support h_lim ⊆ closedBall 0 (R + 1) := fun z hz ↦ by
    by_contra hnot
    exact hz (indicator_of_notMem hnot _)
  have hh_fix : ∀ᵐ z : ℂ ∂volume, h_lim z =
      ν z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim) z) := by
    rw [hh_toLp_eq]
    filter_upwards [hh_ae_u, hu_ae, hν₀_ae] with z h1 h2 h3
    rw [h1, h2, h3]
  -- Step 5: `L^p` convergence `∂̄ (ψs n) → h_lim` and `∂ (ψs n) → 1 + B_p h_lim`.
  have hbar_p : ∀ n, MemLp (planarWirtingerDerivBar (ψs n)) p volume :=
    fun n ↦ (hψs_fix n).1
  have hbar_fix : ∀ n, ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar (ψs n) z =
      νs n z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
        ((hbar_p n).toLp (planarWirtingerDerivBar (ψs n))) z) :=
    fun n ↦ (hψs_fix n).2
  set Bu : Lp ℂ p (volume : Measure ℂ) := TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u
  have hrem_tend : Tendsto (fun n ↦
      eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume) atTop (𝓝 0) := by
    have hdom_mem : MemLp (fun z ↦
        (closedBall (0 : ℂ) (R + 1)).indicator (fun _ ↦ 2 * k) z + 2 * k * ‖Bu z‖) p volume := by
      have h1 : MemLp ((closedBall (0 : ℂ) (R + 1)).indicator fun _ ↦ 2 * k) p volume :=
        memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet (2 * k)
          (.inr measure_closedBall_lt_top.ne)
      have h2 : MemLp (fun z ↦ 2 * k * ‖Bu z‖) p volume :=
        (Lp.memLp Bu).norm.const_mul (2 * k)
      exact h1.add h2
    have hle_pt : ∀ n (z : ℂ),
        ‖(νs n z - ν₀ z) * (1 + Bu z)‖ ≤
          (closedBall (0 : ℂ) (R + 1)).indicator (fun _ ↦ 2 * k) z + 2 * k * ‖Bu z‖ := fun n z ↦ by
      have hdiff_le : ‖νs n z - ν₀ z‖ ≤ 2 * k := by
        calc ‖νs n z - ν₀ z‖ ≤ ‖νs n z‖ + ‖ν₀ z‖ := norm_sub_le _ _
          _ ≤ k + k := add_le_add (hνs_le n z) (hν₀_le z)
          _ = 2 * k := by ring
      by_cases hzm : z ∈ closedBall (0 : ℂ) (R + 1)
      · rw [indicator_of_mem hzm, norm_mul]
        calc ‖νs n z - ν₀ z‖ * ‖1 + Bu z‖
            ≤ (2 * k) * (‖(1 : ℂ)‖ + ‖Bu z‖) := by gcongr; exact norm_add_le _ _
          _ = 2 * k + 2 * k * ‖Bu z‖ := by simp [mul_add]
      · have h1 : νs n z = 0 := Function.notMem_support.1 fun h' ↦ hzm (hνs_supp n h')
        have h2 : ν₀ z = 0 := Function.notMem_support.1 fun h' ↦
          hzm (closedBall_subset_closedBall (by linarith) (hν₀_supp h'))
        rw [h1, h2, sub_self, zero_mul, norm_zero, indicator_of_notMem hzm, zero_add]
        positivity
    simpa only [sub_zero] using TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
      (f := fun n z ↦ (νs n z - ν₀ z) * (1 + Bu z)) (g := 0) (C := 1) hp_top
      (Eventually.of_forall fun n ↦
        (((hνs_cd n).continuous.aestronglyMeasurable).sub hν₀_meas).mul
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable Bu)))
      hdom_mem (Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ by
        rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hle_pt n z).trans (le_abs_self _)))
      (by
        filter_upwards [hνs_lim, hν₀_ae] with z hlim heq
        rw [← heq] at hlim
        have hsub : Tendsto (fun n ↦ νs n z - ν₀ z) atTop (𝓝 0) := by
          simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := ν₀ z))
        simpa using hsub.mul_const (1 + Bu z))
  have hbar_tend : Tendsto (fun n ↦
      eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume) atTop (𝓝 0) := by
    have hle_n : ∀ n, (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal
        ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ *
          (eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume).toReal := fun n ↦ by
      set hn_lp : Lp ℂ p (volume : Measure ℂ) := (hbar_p n).toLp (planarWirtingerDerivBar (ψs n))
      set Bdiff : Lp ℂ p (volume : Measure ℂ) :=
        TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hn_lp - u)
      have hdiff_mem : MemLp (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume :=
        (hbar_p n).sub hh_p
      have hrem_mem : MemLp (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume := by
        have h1 : MemLp (fun z ↦ (νs n z - ν₀ z) * (1 : ℂ)) p volume := by
          have hs : Function.support (fun z ↦ νs n z - ν₀ z) ⊆ closedBall 0 (R + 1) :=
            fun z hz ↦ by
              by_contra hnot
              apply hz
              have a1 : νs n z = 0 := Function.notMem_support.1 fun h' ↦ hnot (hνs_supp n h')
              have a2 : ν₀ z = 0 := Function.notMem_support.1 fun h' ↦
                hnot (closedBall_subset_closedBall (by linarith) (hν₀_supp h'))
              simp [a1, a2]
          have hind := memLp_indicator_const p
            isClosed_closedBall.measurableSet.nullMeasurableSet (2 * k)
            (.inr measure_closedBall_lt_top.ne) (μ := (volume : Measure ℂ))
            (s := closedBall 0 (R + 1))
          refine hind.mono' ((((hνs_cd n).continuous.aestronglyMeasurable).sub hν₀_meas).mul
            aestronglyMeasurable_const) (ae_of_all _ fun z ↦ ?_)
          by_cases hzm : z ∈ closedBall (0 : ℂ) (R + 1)
          · rw [indicator_of_mem hzm, mul_one]
            calc ‖νs n z - ν₀ z‖ ≤ ‖νs n z‖ + ‖ν₀ z‖ := norm_sub_le _ _
              _ ≤ k + k := add_le_add (hνs_le n z) (hν₀_le z)
              _ = 2 * k := by ring
          · rw [indicator_of_notMem hzm, mul_one,
              Function.notMem_support.1 fun h' ↦ hzm (hs h'), norm_zero]
        have h2 : MemLp (fun z ↦ (νs n z - ν₀ z) * Bu z) p volume :=
          ((Lp.memLp Bu).norm.const_mul (2 * k)).mono'
            ((((hνs_cd n).continuous.aestronglyMeasurable).sub hν₀_meas).mul
              (Lp.aestronglyMeasurable Bu))
            (ae_of_all _ fun z ↦ by
              rw [norm_mul]
              gcongr
              calc ‖νs n z - ν₀ z‖ ≤ ‖νs n z‖ + ‖ν₀ z‖ := norm_sub_le _ _
                _ ≤ k + k := add_le_add (hνs_le n z) (hν₀_le z)
                _ = 2 * k := by ring)
        have hadd := h1.add h2
        have hfun : (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) =
            (fun z ↦ (νs n z - ν₀ z) * (1 : ℂ)) + (fun z ↦ (νs n z - ν₀ z) * Bu z) := by
          ext z; simp only [Pi.add_apply]; ring
        rwa [hfun]
      have hB_ae : (Bdiff : ℂ → ℂ) =ᵐ[volume] fun z ↦
          TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hn_lp z - Bu z := by
        have hlin : Bdiff = TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hn_lp - Bu :=
          map_sub _ hn_lp u
        rw [hlin]
        exact Lp.coeFn_sub _ _
      have hpt : ∀ᵐ z : ℂ ∂volume,
          ‖planarWirtingerDerivBar (ψs n) z - h_lim z‖ ≤
            ‖(νs n z - ν₀ z) * (1 + Bu z)‖ + k * ‖Bdiff z‖ := by
        filter_upwards [hbar_fix n, hh_ae_u, hu_ae, hB_ae] with z h1 h2 h3 h4
        have hid : planarWirtingerDerivBar (ψs n) z - h_lim z =
            (νs n z - ν₀ z) * (1 + Bu z) + νs n z * Bdiff z := by
          rw [h1, h2, h3, h4]
          ring
        rw [hid]
        calc ‖(νs n z - ν₀ z) * (1 + Bu z) + νs n z * Bdiff z‖
            ≤ ‖(νs n z - ν₀ z) * (1 + Bu z)‖ + ‖νs n z * Bdiff z‖ := norm_add_le _ _
          _ = ‖(νs n z - ν₀ z) * (1 + Bu z)‖ + ‖νs n z‖ * ‖Bdiff z‖ := by
              rw [norm_mul (νs n z)]
          _ ≤ ‖(νs n z - ν₀ z) * (1 + Bu z)‖ + k * ‖Bdiff z‖ := by gcongr; exact hνs_le n z
      have hB_le : eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume ≤
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume := by
        have h1 : eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume =
            ENNReal.ofReal k * eLpNorm Bdiff p volume := by
          calc eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume
              = ‖k‖ₑ * eLpNorm (fun z ↦ ‖Bdiff z‖) p volume :=
                eLpNorm_const_smul k (fun z ↦ ‖Bdiff z‖) p volume
            _ = ENNReal.ofReal k * eLpNorm Bdiff p volume := by
                rw [Real.eNorm_eq_ofReal hk0, eLpNorm_norm _ (Lp.aestronglyMeasurable Bdiff)]
        have h2 : eLpNorm Bdiff p volume ≤
            ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
              eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume := by
          have hn := (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm (hn_lp - u)
          have h3 := ENNReal.ofReal_le_ofReal hn
          have hsub_ae : ((hn_lp - u : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
              fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z := by
            filter_upwards [Lp.coeFn_sub hn_lp u, (hbar_p n).coeFn_toLp, hh_ae_u] with z hz1 hz2 hz3
            rw [hz1, Pi.sub_apply, hz3]
            dsimp only [hn_lp]
            rw [hz2]
          rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Bdiff),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae hsub_ae] at h3
          exact h3
        rw [h1, ENNReal.ofReal_mul hk0, mul_assoc]
        gcongr
      have hle_eLp : eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume ≤
          eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume +
            ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
              eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume := by
        calc eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume
            ≤ eLpNorm (fun z ↦ ‖(νs n z - ν₀ z) * (1 + Bu z)‖ + k * ‖Bdiff z‖) p volume :=
              eLpNorm_mono_ae_real hdiff_mem.aestronglyMeasurable hpt
          _ ≤ eLpNorm (fun z ↦ ‖(νs n z - ν₀ z) * (1 + Bu z)‖) p volume +
                eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume :=
              eLpNorm_add_le hp1.le
          _ = eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume +
                eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume := by
              rw [eLpNorm_norm _ hrem_mem.aestronglyMeasurable]
          _ ≤ _ := by gcongr
      have hfin : eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume +
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hrem_mem.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff_mem.eLpNorm_ne_top⟩
      have hreal : (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal ≤
          (eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume).toReal +
            (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
              (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal := by
        refine (ENNReal.toReal_mono hfin hle_eLp).trans_eq ?_
        rw [ENNReal.toReal_add hrem_mem.eLpNorm_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff_mem.eLpNorm_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hmul : (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal ≤
          (eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume).toReal := by linarith
      rw [← div_eq_inv_mul, le_div_iff₀' hdenom]
      exact hmul
    have hrem_toReal : Tendsto (fun n ↦
        (eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrem_tend
    have hbar_toReal : Tendsto (fun n ↦
        (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal)
        atTop (𝓝 0) := by
      have hmul_tend : Tendsto (fun n ↦
          (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ *
            (eLpNorm (fun z ↦ (νs n z - ν₀ z) * (1 + Bu z)) p volume).toReal) atTop (𝓝 0) := by
        simpa using hrem_toReal.const_mul (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹
      exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle_n hmul_tend
    have hbar_ofReal : Tendsto (fun n ↦
        ENNReal.ofReal
          (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hbar_toReal
    refine hbar_ofReal.congr fun n ↦ ?_
    exact ENNReal.ofReal_toReal ((hbar_p n).sub hh_p).eLpNorm_ne_top
  have hpart_tend : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (ψs n) z -
      (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim) z)) p volume)
      atTop (𝓝 0) := by
    have hle_n : ∀ n, eLpNorm (fun z ↦ planarWirtingerDeriv (ψs n) z -
        (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim) z)) p volume ≤
        ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
          eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume := fun n ↦ by
      set hn_lp : Lp ℂ p (volume : Measure ℂ) := (hbar_p n).toLp (planarWirtingerDerivBar (ψs n))
      set hlim_lp : Lp ℂ p (volume : Measure ℂ) := hh_p.toLp h_lim
      have hpart_ae := planarWirtingerDeriv_ae_eq_one_add_beurlingLp hp1 hp_top (hψs_cd n)
        (hψs_T n) (hψs_supp n) (hbar_p n)
      have hae : (fun z ↦ planarWirtingerDeriv (ψs n) z -
            (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hlim_lp z)) =ᵐ[volume]
          ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hn_lp - hlim_lp) : Lp ℂ p _) : ℂ → ℂ) := by
        have hlin : TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hn_lp - hlim_lp) =
            TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hn_lp -
              TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hlim_lp := map_sub _ _ _
        rw [hlin]
        filter_upwards [hpart_ae, Lp.coeFn_sub
          (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hn_lp)
          (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top hlim_lp)] with z hz1 hz2
        rw [hz1, hz2, Pi.sub_apply]
        dsimp only [hn_lp]
        ring
      rw [eLpNorm_congr_ae hae]
      have hn := (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm (hn_lp - hlim_lp)
      have h3 := ENNReal.ofReal_le_ofReal hn
      have hsub_ae : ((hn_lp - hlim_lp : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
          fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z := by
        filter_upwards [Lp.coeFn_sub hn_lp hlim_lp, (hbar_p n).coeFn_toLp,
          hh_p.coeFn_toLp] with z hz1 hz2 hz3
        rw [hz1, Pi.sub_apply]
        dsimp only [hn_lp, hlim_lp]
        rw [hz2, hz3]
      rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hsub_ae] at h3
      exact h3
    have hmul_bar : Tendsto (fun n ↦
        ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
          eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hbar_tend
        (a := ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)
        (.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_bar
      (fun _ ↦ zero_le) hle_n
  -- Step 6: Uniform convergence `ψs n → ψ₀`, uniform Cauchyness of `(ψs n).symm`, and `ψ : ℂ ≃ₜ ℂ`.
  let ψ₀ : ℂ → ℂ := fun z ↦ z + TauCeti.cauchyTransform h_lim z
  have hψ₀_unif : TendstoUniformly (fun n ↦ (ψs n : ℂ → ℂ)) ψ₀ atTop := by
    obtain ⟨C_T, hC_T_pos, hC_T⟩ := exists_norm_cauchyTransform_le_of_memLp hp_gt2 hp_top hR1
    have hbar_toReal : Tendsto (fun n ↦
        (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hbar_tend
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hmul_CT : Tendsto (fun n ↦
        C_T * (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal)
        atTop (𝓝 0) := by
      simpa using hbar_toReal.const_mul C_T
    have hev : ∀ᶠ n in atTop,
        C_T * (eLpNorm (fun z ↦ planarWirtingerDerivBar (ψs n) z - h_lim z) p volume).toReal < ε :=
      hmul_CT.eventually (gt_mem_nhds hε)
    filter_upwards [hev] with n hn z
    rw [dist_comm, dist_eq_norm]
    have hdiff : ψs n z - ψ₀ z =
        TauCeti.cauchyTransform (fun x ↦ planarWirtingerDerivBar (ψs n) x - h_lim x) z := by
      have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
      have hq_lt2 : p.conjExponent < 2 := ENNReal.HolderConjugate.lt_two (p := p) hp_gt2
      have hsub_T := congrFun (TauCeti.cauchyTransform_sub_of_memLp hq_lt2
        (hbar_p n) (hψs_supp n) hh_p hh_supp) z
      dsimp only [ψ₀]
      rw [hψs_T n z, add_sub_add_left_eq_sub]
      exact hsub_T.symm
    have hsupp_diff : Function.support (fun x ↦ planarWirtingerDerivBar (ψs n) x - h_lim x) ⊆
        closedBall 0 (R + 1) := fun x hx ↦ by
      by_contra hnot
      apply hx
      have a1 : planarWirtingerDerivBar (ψs n) x = 0 :=
        Function.notMem_support.1 fun h' ↦ hnot (hψs_supp n h')
      have a2 : h_lim x = 0 := Function.notMem_support.1 fun h' ↦ hnot (hh_supp h')
      simp [a1, a2]
    rw [hdiff]
    exact (hC_T _ ((hbar_p n).sub hh_p) hsupp_diff z).trans_lt hn
  obtain ⟨_M_disp, M_inv, _hM_disp_pos, hM_inv_pos, hbounds⟩ :=
    exists_uniform_smooth_beltrami_bounds hk0 hR1 hp1 hp_top hp_gt2 hkB
  set α : ℝ := (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h2p_lt : (2 : ℝ≥0∞) / p < 1 := by
      rw [ENNReal.div_lt_iff (.inl hp0) (.inl hp_top), one_mul]
      exact hp_gt2
    have hsub_pos : (0 : ℝ≥0∞) < 1 - 2 / p := tsub_pos_of_lt h2p_lt
    have hsub_ne_top : (1 : ℝ≥0∞) - 2 / p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    exact_mod_cast ENNReal.toNNReal_pos hsub_pos.ne' hsub_ne_top
  have hinv_morrey : ∀ n (w₁ w₂ : ℂ),
      dist ((ψs n).symm w₁) ((ψs n).symm w₂) ≤
        dist w₁ w₂ + M_inv * dist w₁ w₂ ^ α := fun n ↦
    (hbounds (ψs n) (νs n) (hψs_symm_cd n) (hνs_le n) (hψs_T n) (hψs_supp n) (hψs_fix n)
      (hψs_inv_T n) (hψs_inv_le n) (hψs_inv_out n)).2
  -- Show `ψ₀` is injective via the inverse Morrey bound.
  have hψ₀_inj : Function.Injective ψ₀ := fun z₁ z₂ heq ↦ by
    have hle : ∀ n, dist z₁ z₂ ≤
        dist (ψs n z₁) (ψs n z₂) + M_inv * dist (ψs n z₁) (ψs n z₂) ^ α := fun n ↦ by
      simpa [(ψs n).symm_apply_apply] using hinv_morrey n (ψs n z₁) (ψs n z₂)
    have hdt : Tendsto (fun n ↦ dist (ψs n z₁) (ψs n z₂)) atTop (𝓝 (dist (ψ₀ z₁) (ψ₀ z₂))) :=
      (hψ₀_unif.tendsto_at z₁).dist (hψ₀_unif.tendsto_at z₂)
    have hrhs : Tendsto (fun n ↦
        dist (ψs n z₁) (ψs n z₂) + M_inv * dist (ψs n z₁) (ψs n z₂) ^ α) atTop (𝓝 0) := by
      rw [heq, dist_self] at hdt
      have hpow : Tendsto (fun n ↦ dist (ψs n z₁) (ψs n z₂) ^ α) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
          (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp hdt
      simpa using hdt.add (hpow.const_mul M_inv)
    have hdist0 : dist z₁ z₂ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall hle)
    exact dist_le_zero.1 hdist0
  -- Show `n ↦ (ψs n).symm` is uniformly Cauchy on `ℂ`, hence converges uniformly to some `φ₀`.
  have hmod_tend : Tendsto (fun t : ℝ ↦ t + M_inv * t ^ α) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t + M_inv * t ^ α) :=
      continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hα_pos.le))
    simpa [Real.zero_rpow hα_pos.ne'] using hc.tendsto 0
  have hinv_ucauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ w : ℂ,
      dist ((ψs m).symm w) ((ψs n).symm w) < ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.1 hmod_tend ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 hψ₀_unif) (δ / 2) (by positivity))
    refine ⟨N, fun m hm n hn w ↦ ?_⟩
    set z : ℂ := (ψs m).symm w
    have hdist_nm : dist (ψs n z) (ψs m z) < δ := by
      calc dist (ψs n z) (ψs m z)
          ≤ dist (ψs n z) (ψ₀ z) + dist (ψ₀ z) (ψs m z) := dist_triangle _ _ _
        _ = dist (ψ₀ z) (ψs n z) + dist (ψ₀ z) (ψs m z) := by rw [dist_comm (ψs n z)]
        _ < δ / 2 + δ / 2 := add_lt_add (hN n hn z) (hN m hm z)
        _ = δ := add_halves δ
    have hstep : dist ((ψs m).symm w) ((ψs n).symm w) ≤
        dist (ψs n z) (ψs m z) + M_inv * dist (ψs n z) (ψs m z) ^ α := by
      have h1 : (ψs m).symm w = (ψs n).symm (ψs n z) := by simp [z]
      have h2 : (ψs n).symm w = (ψs n).symm (ψs m z) := by simp [z]
      rw [h1, h2]
      exact hinv_morrey n (ψs n z) (ψs m z)
    have hdist_lt : dist (dist (ψs n z) (ψs m z)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hdist_nm
    have hlt := hδ hdist_lt
    have hnn : 0 ≤ dist (ψs n z) (ψs m z) + M_inv * dist (ψs n z) (ψs m z) ^ α :=
      add_nonneg dist_nonneg (mul_nonneg hM_inv_pos.le (Real.rpow_nonneg dist_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact hstep.trans_lt hlt
  have hinv_conv : ∀ w : ℂ, ∃ y : ℂ, Tendsto (fun n ↦ (ψs n).symm w) atTop (𝓝 y) := fun w ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hinv_ucauchy ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn w⟩
  choose φ₀ hφ₀ using hinv_conv
  have hφ₀_unif : TendstoUniformly (fun n ↦ ((ψs n).symm : ℂ → ℂ)) φ₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hinv_ucauchy (ε / 2) (by positivity)
    refine eventually_atTop.2 ⟨N, fun n hn w ↦ ?_⟩
    have hle : dist (φ₀ w) ((ψs n).symm w) ≤ ε / 2 := by
      have ht : Tendsto (fun m ↦ dist ((ψs m).symm w) ((ψs n).symm w)) atTop
          (𝓝 (dist (φ₀ w) ((ψs n).symm w))) := (hφ₀ w).dist tendsto_const_nhds
      refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm ↦ (hN m hm n hn w).le⟩)
    linarith
  have hψ₀_cont : Continuous ψ₀ :=
    hψ₀_unif.continuous (Eventually.of_forall fun n ↦ (ψs n).continuous).frequently
  have hφ₀_cont : Continuous φ₀ :=
    hφ₀_unif.continuous (Eventually.of_forall fun n ↦ (ψs n).symm.continuous).frequently
  have hright_inv : Function.RightInverse φ₀ ψ₀ := fun w ↦ by
    have h1 : Tendsto (fun n ↦ dist (ψ₀ (φ₀ w)) (ψ₀ ((ψs n).symm w))) atTop (𝓝 0) := by
      simpa [dist_self] using (tendsto_const_nhds (x := ψ₀ (φ₀ w))).dist
        ((hψ₀_cont.tendsto (φ₀ w)).comp (hφ₀ w))
    have h2 : Tendsto (fun n ↦ dist (ψ₀ ((ψs n).symm w)) w) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformly_iff.1 hψ₀_unif) ε hε] with n hn
      have hw : ψs n ((ψs n).symm w) = w := (ψs n).apply_symm_apply w
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg, hw] using hn ((ψs n).symm w)
    have hsum : Tendsto (fun n ↦
        dist (ψ₀ (φ₀ w)) (ψ₀ ((ψs n).symm w)) + dist (ψ₀ ((ψs n).symm w)) w) atTop (𝓝 0) := by
      simpa using h1.add h2
    have hle : dist (ψ₀ (φ₀ w)) w ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum
        (Eventually.of_forall fun n ↦ dist_triangle _ _ _)
    exact dist_le_zero.1 hle
  have hleft_inv : Function.LeftInverse φ₀ ψ₀ := fun z ↦
    hψ₀_inj (hright_inv (ψ₀ z))
  let ψ : ℂ ≃ₜ ℂ :=
    { toFun := ψ₀
      invFun := φ₀
      left_inv := hleft_inv
      right_inv := hright_inv
      continuous_toFun := hψ₀_cont
      continuous_invFun := hφ₀_cont }
  refine ⟨ψ, h_lim, νs, ψs, fun n ↦ ⟨hνs_cd n, hνs_supp n, hνs_le n⟩, hνs_lim,
    fun n ↦ ⟨hψs_cd n, hψs_symm_cd n, hψs_jac n, hψs_belt n⟩,
    hψ₀_unif, hφ₀_unif, fun z ↦ rfl,
    ⟨hh_p, hh_supp, hh_fix, hbar_tend, hpart_tend⟩⟩

/-- Every `IsCompactBeltramiSolution k μ ρ` admits a sequence of smooth `C¹` Beltrami
diffeomorphisms `ρs n` (with smooth `C^∞` coefficients `μs n` bounded by `k`, supported in a fixed
ball `closedBall 0 R'`, converging a.e. to `μ`) such that `ρs n → ρ` and `(ρs n).symm → ρ.symm`
uniformly on `ℂ`, while `∂̄ (ρs n) → ∂̄ ρ` and `∂ (ρs n) → ∂ ρ` in `L^p(ℂ)` for some `2 < p < 4`. -/
theorem IsCompactBeltramiSolution.exists_smooth_approx {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (_ : 1 < p) (_ : p ≠ ⊤) (R : ℝ),
      2 < p ∧ p < 4 ∧ 0 < R ∧
      ∃ (μs : ℕ → ℂ → ℂ) (ρs : ℕ → (ℂ ≃ₜ ℂ)),
        (∀ n, ContDiff ℝ ∞ (μs n) ∧ Function.support (μs n) ⊆ closedBall 0 R ∧
          ∀ z : ℂ, ‖μs n z‖ ≤ k) ∧
        (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μs n z) atTop (𝓝 (μ z))) ∧
        (∀ n, ContDiff ℝ 1 (ρs n : ℂ → ℂ) ∧ ContDiff ℝ 1 ((ρs n).symm : ℂ → ℂ) ∧
          (∀ z : ℂ, 0 < complexJacobian (ρs n) z) ∧
          (∀ z : ℂ, planarWirtingerDerivBar (ρs n) z = μs n z * planarWirtingerDeriv (ρs n) z)) ∧
        TendstoUniformly (fun n ↦ (ρs n : ℂ → ℂ)) (ρ : ℂ → ℂ) atTop ∧
        TendstoUniformly (fun n ↦ ((ρs n).symm : ℂ → ℂ)) (ρ.symm : ℂ → ℂ) atTop ∧
        MemLp (planarWirtingerDerivBar ρ) p volume ∧
        (∀ᵐ z : ℂ ∂volume, z ∉ closedBall 0 R → μ z = 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDerivBar (ρs n) z -
            planarWirtingerDerivBar ρ z) p volume) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (ρs n) z -
            planarWirtingerDeriv ρ z) p volume) atTop (𝓝 0) := by
  have hk0 : 0 ≤ k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hk1 : k < 1 := hρ.isCompactBeltramiCoeff.isBeltramiCoeff.lt_one
  obtain ⟨p, hp_fact, hp1, hp_top, hp_gt2, hp_lt4, hkB, hbar_Lp, _hρ_w1p, hρ_T, hρ_bar_fix,
    hρ_part_fix⟩ := hρ.exists_memLp_representation
  obtain ⟨R₀, hR₀⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R₁ : ℝ := max R₀ 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right R₀ 0]
  have htsupp_R₁ : tsupport μ ⊆ closedBall 0 R₁ :=
    hR₀.trans (closedBall_subset_closedBall (by dsimp [R₁]; linarith [le_max_left R₀ 0]))
  have hμ_out : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R₁ → μ z = 0 :=
    ae_of_all _ fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (htsupp_R₁ h')
  obtain ⟨ψ, h_lim, μs, ρs, hμs_prop, hμs_lim, hρs_prop, hψ_unif, hψ_symm_unif, hψ_T,
    ⟨hh_p, _hh_supp, hh_fix, hbar_tend, hpart_tend⟩⟩ :=
    exists_smooth_beltrami_approx_of_compact hk0 hk1 hR₁_pos
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable hρ.isCompactBeltramiCoeff.ae_norm_le hμ_out
      hp1 hp_top hp_gt2 hkB
  -- Uniqueness of the `L^p` Beltrami fixed point identifies `h_lim =ᵐ ∂̄ ρ` and hence `ψ = ρ`.
  have hh_eq_bar : h_lim =ᵐ[volume] planarWirtingerDerivBar ρ := by
    set u₁ : Lp ℂ p (volume : Measure ℂ) := hh_p.toLp h_lim
    set u₂ : Lp ℂ p (volume : Measure ℂ) := hbar_Lp.toLp (planarWirtingerDerivBar ρ)
    have hdiff_ae : ∀ᵐ z : ℂ ∂volume,
        h_lim z - planarWirtingerDerivBar ρ z =
          μ z * TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (u₁ - u₂) z := by
      have hlin : TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (u₁ - u₂) =
          TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u₁ -
            TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u₂ := map_sub _ _ _
      rw [hlin]
      filter_upwards [hh_fix, hρ_bar_fix, Lp.coeFn_sub
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u₁)
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u₂)] with z h1 h2 h3
      rw [h1, h2, h3, Pi.sub_apply]
      ring
    have hle : (eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume).toReal ≤
        (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          (eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume).toReal := by
      set Bdiff := TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (u₁ - u₂)
      have hdiff_mem : MemLp (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume :=
        hh_p.sub hbar_Lp
      have hpt : ∀ᵐ z : ℂ ∂volume,
          ‖h_lim z - planarWirtingerDerivBar ρ z‖ ≤ k * ‖Bdiff z‖ := by
        filter_upwards [hdiff_ae, hρ.isCompactBeltramiCoeff.ae_norm_le] with z h1 h2
        rw [h1, norm_mul]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have hB_le : eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume ≤
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume := by
        have h1 : eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume =
            ENNReal.ofReal k * eLpNorm Bdiff p volume := by
          calc eLpNorm (fun z ↦ k * ‖Bdiff z‖) p volume
              = ‖k‖ₑ * eLpNorm (fun z ↦ ‖Bdiff z‖) p volume :=
                eLpNorm_const_smul k (fun z ↦ ‖Bdiff z‖) p volume
            _ = ENNReal.ofReal k * eLpNorm Bdiff p volume := by
                rw [Real.eNorm_eq_ofReal hk0, eLpNorm_norm _ (Lp.aestronglyMeasurable Bdiff)]
        have h2 : eLpNorm Bdiff p volume ≤
            ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
              eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume := by
          have hn := (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm (u₁ - u₂)
          have h3 := ENNReal.ofReal_le_ofReal hn
          have hsub_ae : ((u₁ - u₂ : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
              fun z ↦ h_lim z - planarWirtingerDerivBar ρ z := by
            filter_upwards [Lp.coeFn_sub u₁ u₂, hh_p.coeFn_toLp, hbar_Lp.coeFn_toLp] with z a b c
            rw [a, Pi.sub_apply]
            dsimp only [u₁, u₂]
            rw [b, c]
          rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Bdiff),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae hsub_ae] at h3
          exact h3
        rw [h1, ENNReal.ofReal_mul hk0, mul_assoc]
        gcongr
      have heLp : eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume ≤
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume :=
        (eLpNorm_mono_ae_real hdiff_mem.aestronglyMeasurable hpt).trans hB_le
      have hfin : ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff_mem.eLpNorm_ne_top
      refine (ENNReal.toReal_mono hfin heLp).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hzero_real :
        (eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume).toReal = 0 := by
      have hnn : 0 ≤ (eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume).toReal :=
        ENNReal.toReal_nonneg
      have hsub_pos : 0 < 1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ := sub_pos.2 hkB
      nlinarith
    have hzero : eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume = 0 := by
      have hne : eLpNorm (fun z ↦ h_lim z - planarWirtingerDerivBar ρ z) p volume ≠ ⊤ :=
        (hh_p.sub hbar_Lp).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hne, hzero_real, ENNReal.ofReal_zero]
    have hae0 := (eLpNorm_eq_zero_iff hp1.ne_bot).1 hzero
    filter_upwards [hae0] with z hz
    exact sub_eq_zero.1 hz
  have hψ_eq_ρ : (ψ : ℂ → ℂ) = (ρ : ℂ → ℂ) := funext fun z ↦ by
    rw [hψ_T z, hρ_T z, TauCeti.cauchyTransform_congr_ae hh_eq_bar]
  have hψ_symm_eq : (ψ.symm : ℂ → ℂ) = (ρ.symm : ℂ → ℂ) := funext fun w ↦ by
    apply ρ.injective
    have h1 := congrFun hψ_eq_ρ (ψ.symm w)
    rw [ψ.apply_symm_apply] at h1
    rw [ρ.apply_symm_apply]
    exact h1.symm
  have htoLp_eq : hh_p.toLp h_lim = hbar_Lp.toLp (planarWirtingerDerivBar ρ) := by
    apply Lp.ext
    exact hh_p.coeFn_toLp.trans (hh_eq_bar.trans hbar_Lp.coeFn_toLp.symm)
  have hbar_tend' : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDerivBar (ρs n) z -
      planarWirtingerDerivBar ρ z) p volume) atTop (𝓝 0) := by
    refine hbar_tend.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hh_eq_bar] with z hz
    rw [hz]
  have hpart_tend' : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (ρs n) z -
      planarWirtingerDeriv ρ z) p volume) atTop (𝓝 0) := by
    refine hpart_tend.congr fun n ↦ eLpNorm_congr_ae ?_
    rw [htoLp_eq]
    filter_upwards [hρ_part_fix] with z hz
    rw [hz]
  refine ⟨p, hp_fact, hp1, hp_top, R₁ + 1, hp_gt2, hp_lt4, by linarith, μs, ρs,
    hμs_prop, hμs_lim, hρs_prop, hψ_eq_ρ ▸ hψ_unif, hψ_symm_eq ▸ hψ_symm_unif,
    hbar_Lp, ?_, hbar_tend', hpart_tend'⟩
  filter_upwards [hμ_out] with z hz hnot
  exact hz fun h' ↦ hnot (closedBall_subset_closedBall (by linarith) h')

end BeltramiApprox

end Complex
