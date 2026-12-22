/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Hardy.Operator

import PaperLib.Analysis.Sobolev.Hardy.Hilbert
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Non-Attainment and Strictness of the Sharp `L²` Hardy Inequality

This module proves non-attainment of the sharp `L²` Hardy constant `((finrank ℝ E - 2) / 2) ^ 2`
on `W^{1,2}_0(Ω, μ)` in dimension `3 ≤ finrank ℝ E` under standard Lean axioms, deduces strict
positivity and strict inequality for the bounded linear Hardy operator `W1p0.hardyL` on arbitrary
nonzero elements of `W^{1,p}_0(Ω, μ)` / `W^{1,2}_0(Ω, μ)`, and establishes the existence of an
active strict-inequality element on every nonempty open subset `Ω ⊆ E`.

## Main results

* `PaperLib.W1p.integral_norm_gradient_sq_eq_hardy_iff`:
  non-attainment of the sharp `L²` Hardy constant on `w1p0Submodule mu Omega 2` (`u = 0` iff
  equality).
* `PaperLib.W1p.hardy_const_mul_integral_lt_integral_norm_gradient_sq`:
  strict integral `L²` Hardy inequality for every nonzero `u ∈ w1p0Submodule mu Omega 2`.
* `PaperLib.W1p0.norm_hardyL_pos_of_ne_zero`:
  strict positivity `0 < ‖W1p0.hardyL x₀ hp hpn u‖` for every nonzero `u : W1p0 mu Omega p`
  (`1 ≤ p < ∞`, `p.toReal < finrank ℝ E`).
* `PaperLib.W1p0.norm_hardyL_lt_of_ne_zero`:
  strict Hardy operator norm bound `‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ <
  (2 / (finrank ℝ E - 2)) * ‖∇u‖` for every nonzero `u : W1p0 mu Omega 2`.
* `PaperLib.W1p0.exists_norm_hardyL_pos_and_lt`:
  existence of a nonzero `u : W1p0 mu Omega 2` satisfying both strict positivity and strict Hardy
  inequality on any nonempty open set `Omega : Opens E`.

## References

* G. H. Hardy, "Note on a theorem of Hilbert", *Math. Z.* **6** (1920), 314–317,
  doi:10.1007/BF01199965.
* R. L. Frank and R. Seiringer, "Non-linear ground state representations and sharp Hardy
  inequalities", *J. Funct. Anal.* **255** (2008), 3407–3430, doi:10.1016/j.jfa.2008.05.015.
* A. A. Balinsky, W. D. Evans, and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, doi:10.1007/978-3-319-22870-9.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge University Press, 1995,
  doi:10.1017/CBO9780511623721.
* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Non-attainment on `W^{1,2}_0(Ω, μ)` -/

section NonAttainment

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- **Non-attainment of the `L²` Hardy constant on `W^{1,2}_0(Ω, μ)`.** In dimension
`3 ≤ finrank ℝ E`, equality `∫_Ω ‖∇u‖² = ((finrank ℝ E - 2) / 2) ^ 2 * ∫_Ω (u / ‖· - x₀‖)²` holds
for `u ∈ w1p0Submodule mu Omega 2` if and only if `u = 0`. -/
theorem W1p.integral_norm_gradient_sq_eq_hardy_iff {Omega : Opens E} (x₀ : E)
    (hn : 3 ≤ finrank ℝ E) {u : W1p mu Omega 2} (hu : u ∈ w1p0Submodule mu Omega 2) :
    (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) =
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu ↔ u = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ ?_⟩
  · have hnpos : 0 < finrank ℝ E := by omega
    have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
    have h1lt : 1 < Module.rank ℝ E := by
      have hcard : (1 : Cardinal) < (finrank ℝ E : Cardinal) := by
        exact_mod_cast (show 1 < finrank ℝ E by omega)
      rwa [← Module.finrank_eq_rank]
    have h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E := by rw [ENNReal.toReal_ofNat]; exact_mod_cast hn
    let u₀ : W1p0 mu Omega 2 := ⟨u, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu⟩
    let U₀ : W1p0 mu ⊤ 2 := W1p0.extendByZeroL le_top u₀
    let U : W1p mu ⊤ 2 := (U₀ : W1p mu ⊤ 2)
    have hU_mem : U ∈ w1p0Submodule mu ⊤ 2 :=
        (ClosedSubmodule.mem_toSubmodule_iff _ _).1 U₀.property
    have hU_grad_sq : (∫ x in (⊤ : Opens E), ‖W1p.gradient U x‖ ^ 2 ∂mu) =
        ∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu := by
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact congrArg (· ^ 2) (W1p0.norm_gradient_extendByZeroL le_top u₀)
    have hU_val_ae : (W1p.value U : E → ℝ) =ᵐ[mu]
        (Omega : Set E).indicator (W1p.value u : E → ℝ) := by
      have h1 : (W1p.value U : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)]
          (Omega : Set E).indicator (W1p.value u : E → ℝ) := by
        dsimp [U, U₀]; rw [W1p0.value_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ _ _ _ _
      simpa [Opens.coe_top] using h1
    have hU_div_sq : (∫ x in (⊤ : Opens E), (W1p.value U x / ‖x - x₀‖) ^ 2 ∂mu) =
        ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu := by
      set fU : E → ℝ := fun x ↦ (W1p.value U x / ‖x - x₀‖) ^ 2
      change (∫ x in (⊤ : Opens E), fU x ∂mu) = _
      rw [Opens.coe_top, Measure.restrict_univ, ← integral_indicator Omega.isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hU_val_ae] with x hx
      dsimp [fU]; rw [hx]; by_cases hxo : x ∈ (Omega : Set E) <;> simp [hxo]
    have hrem_zero : ∫ x in (⊤ : Opens E), ‖W1p.gradient U x +
        (((finrank ℝ E : ℝ) - 2) / 2 * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 ∂mu = 0 := by
      rw [← W1p.integral_norm_gradient_sq_sub_eq_remainder x₀ hn hU_mem, hU_grad_sq, hU_div_sq,
        heq, sub_self]
    set α := ((finrank ℝ E : ℝ) - 2) / 2
    have h_int_rem : Integrable (fun x ↦ ‖W1p.gradient U x +
        (α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2) (mu.restrict (⊤ : Opens E)) := by
      have hg2 : Integrable (fun x ↦ ‖W1p.gradient U x‖ ^ 2) (mu.restrict (⊤ : Opens E)) :=
        (Lp.memLp (W1p.gradient U)).integrable_norm_pow two_ne_zero
      have hd2 : Integrable (fun x ↦ (W1p.value U x / ‖x - x₀‖) ^ 2)
          (mu.restrict (⊤ : Opens E)) := by
        simpa using (W1p.memLp_value_div_norm_sub x₀ ENNReal.ofNat_ne_top h2lt hU_mem).integrable_sq
      refine ((hg2.const_mul 2).add (hd2.const_mul (2 * α ^ 2))).mono' ?_ ?_
      · refine (((Lp.aestronglyMeasurable (W1p.gradient U)).add ?_).norm.pow 2)
        exact ((aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable (W1p.value U)).mul
          ((((measurable_id.sub measurable_const).norm.pow_const
            2).inv).aestronglyMeasurable))).smul
          (measurable_id.sub measurable_const).aestronglyMeasurable).congr
          (Eventually.of_forall fun x ↦ by dsimp; rw [div_eq_mul_inv])
      · filter_upwards [ae_restrict_of_ae
          (show ∀ᵐ x ∂mu, x ≠ x₀ by rw [ae_iff]; simp [measure_singleton])] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
        have htri := norm_add_le (W1p.gradient U x)
          ((α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀))
        have hsq : (‖W1p.gradient U x‖ +
            ‖(α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖) ^ 2 ≤
            2 * ‖W1p.gradient U x‖ ^ 2 +
              2 * ‖(α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖W1p.gradient U x‖ -
            ‖(α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖)]
        have heq_t : ‖(α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 =
            α ^ 2 * (W1p.value U x / ‖x - x₀‖) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, div_pow, div_pow]
          field_simp [hp.ne']
        refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq.trans_eq ?_)
        rw [heq_t]; dsimp; ring
    have hae_ode_top :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_int_rem).1 hrem_zero
    have hae_ode : ∀ᵐ x ∂mu, W1p.gradient U x +
        (α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀) = 0 := by
      have h1 : (fun x ↦ ‖W1p.gradient U x +
          (α * (W1p.value U x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2) =ᵐ[mu] 0 := by
        simpa [Opens.coe_top] using hae_ode_top
      filter_upwards [h1] with x hx
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
    let ψ : E → ℝ := fun x ↦ ‖x - x₀‖ ^ α
    let E₀ : Set E := {x₀}ᶜ
    have hE₀_conn : IsPreconnected E₀ :=
      (isConnected_compl_singleton_of_one_lt_rank h1lt x₀).isPreconnected
    have hloc_const : ∀ y ∈ E₀, ∃ c : ℝ, ∃ V ∈ 𝓝 y,
        ∀ᵐ z ∂mu.restrict V, ψ z * W1p.value U z = c := by
      intro y hy; have hy_ne : y ≠ x₀ := hy; set r := ‖y - x₀‖ / 2
      have hr : 0 < r := div_pos (norm_sub_pos_iff.2 hy_ne) zero_lt_two
      let B : Opens E := ⟨ball y r, isOpen_ball⟩
      have hB_away : ∀ z ∈ closedBall y r, r ≤ ‖z - x₀‖ := by
        intro z hz
        have hdist : ‖y - z‖ ≤ r := by simpa [dist_comm, dist_eq_norm] using mem_closedBall.1 hz
        have htri : ‖y - x₀‖ ≤ ‖y - z‖ + ‖z - x₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y - z) (z - x₀)
        have hr_def : r = ‖y - x₀‖ / 2 := rfl
        linarith
      have hψ_smooth_on : ContDiffOn ℝ (⊤ : ℕ∞) ψ B := by
        intro z hz; have hz_r : r ≤ ‖z - x₀‖ := hB_away z (ball_subset_closedBall hz)
        have hq_ne : ‖z - x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (lt_of_lt_of_le hr hz_r).ne'
        have heq_ψ : ψ = fun w ↦ (‖w - x₀‖ ^ 2) ^ (α / 2) := by
          ext w; dsimp [ψ]; rw [← Real.rpow_two ‖w - x₀‖, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        rw [heq_ψ]
        exact ((((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).rpow_const_of_ne
          hq_ne).contDiffWithinAt)
      have hψ_grad (z : E) (hz : z ∈ B) :
          ∇ ψ z = (α * ‖z - x₀‖ ^ (α - 2)) • (z - x₀) := by
        have hz_pos : 0 < ‖z - x₀‖ := lt_of_lt_of_le hr (hB_away z (ball_subset_closedBall hz))
        have h1 : HasFDerivAt (fun w : E ↦ ‖w - x₀‖ ^ 2) (2 • innerSL ℝ (z - x₀)) z :=
          ((hasFDerivAt_id z).sub_const x₀).norm_sq
        have heq_ψ : ψ = fun w ↦ (‖w - x₀‖ ^ 2) ^ (α / 2) := by
          ext w; dsimp [ψ]; rw [← Real.rpow_two ‖w - x₀‖, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        have hd : HasFDerivAt ψ (innerSL ℝ ((α * ‖z - x₀‖ ^ (α - 2)) • (z - x₀))) z := by
          rw [heq_ψ]
          refine (h1.rpow_const (p := α / 2) (Or.inl (sq_pos_of_pos hz_pos).ne')).congr_fderiv ?_
          ext w
          simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
            nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
          have hp2 : (‖z - x₀‖ ^ 2) ^ (α / 2 - 1) = ‖z - x₀‖ ^ (α - 2) := by
            rw [← Real.rpow_two ‖z - x₀‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
          rw [hp2]; ring
        exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient
      let U_B : W1p mu B 2 := W1p.restrictL (le_top : B ≤ ⊤) U
      have hweak_prod := (W1p.hasWeakFDerivOn U_B).contDiffOn_smul_gradient hψ_smooth_on
      have hgrad_zero_ae : ∀ᵐ z ∂mu.restrict B,
          ψ z • W1p.gradient U_B z + W1p.value U_B z • ∇ ψ z = 0 := by
        filter_upwards [W1p.value_restrictL_ae (le_top : B ≤ ⊤) U, W1p.gradient_restrictL_ae
          (le_top : B ≤ ⊤) U, ae_restrict_mem B.isOpen.measurableSet, ae_restrict_of_ae hae_ode]
          with z hv hg hzB hode
        rw [hv, hg, hψ_grad z hzB]
        have hz_pos : 0 < ‖z - x₀‖ := lt_of_lt_of_le hr (hB_away z (ball_subset_closedBall hzB))
        have hpow_split : ‖z - x₀‖ ^ (α - 2) = ψ z / ‖z - x₀‖ ^ 2 := by
          dsimp [ψ]; rw [Real.rpow_sub hz_pos, Real.rpow_two]
        rw [smul_smul, hpow_split, show W1p.value U z * (α * (ψ z / ‖z - x₀‖ ^ 2)) =
            ψ z * (α * (W1p.value U z / ‖z - x₀‖ ^ 2)) by ring,
          ← smul_smul, ← smul_add, hode, smul_zero]
      have hmem_prod : MemLp (fun z ↦ ψ z * W1p.value U_B z) 2 (mu.restrict B) := by
        have hψ_cb : ContinuousOn ψ (closedBall y r) := by
          intro z hz; have hz_r : r ≤ ‖z - x₀‖ := hB_away z hz
          exact (((continuousAt_id.sub continuousAt_const).norm.rpow_const
            (Or.inl (lt_of_lt_of_le hr hz_r).ne')).continuousWithinAt)
        obtain ⟨M, hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hψ_cb
        refine MemLp.mono' ((Lp.memLp (W1p.value U_B)).norm.const_mul M) ?_ ?_
        · exact (hψ_smooth_on.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet).mul
            (Lp.aestronglyMeasurable (W1p.value U_B))
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM z (ball_subset_closedBall hz)) (norm_nonneg _)
      have hweak_mk : HasWeakFDerivOn mu B (hmem_prod.toLp _)
          (fun z ↦ innerSL ℝ ((0 : Lp E 2 (mu.restrict B)) z)) := by
        refine (hweak_prod.congr_ae hmem_prod.coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [hgrad_zero_ae, Lp.coeFn_zero E 2 (mu.restrict B)] with z hz1 hz0
        rw [hz1, hz0, Pi.zero_apply]
      let W_sobolev : W1p mu B 2 := W1p.mk (hmem_prod.toLp _) 0 hweak_mk
      have hW_grad0 : W1p.gradient W_sobolev = 0 := W1p.gradient_mk _ _ _
      obtain ⟨c, hc⟩ :=
        W1p.exists_value_ae_eq_const_of_gradient_eq_zero (convex_ball y r).isPreconnected hW_grad0
      refine ⟨c, ball y r, ball_mem_nhds y hr, ?_⟩
      have hval_W : (W1p.value W_sobolev : E → ℝ) =ᵐ[mu.restrict B]
          fun z ↦ ψ z * W1p.value U z := by
        rw [W1p.value_mk]
        filter_upwards [hmem_prod.coeFn_toLp, W1p.value_restrictL_ae (le_top : B ≤ ⊤) U]
          with z hz1 hz2
        rw [hz1, hz2]
      filter_upwards [hc, hval_W] with z hcz hvz
      rwa [← hvz]
    obtain ⟨c, hc_E₀⟩ := hE₀_conn.exists_ae_eq_const_of_forall_nhds
      (HereditarilyLindelofSpace.isLindelof _) hloc_const
    have hc_all : ∀ᵐ z ∂mu, W1p.value U z = c * ‖z - x₀‖ ^ (-α) := by
      have h1 := (ae_restrict_iff' isOpen_compl_singleton.measurableSet).1 hc_E₀
      have h2 : ∀ᵐ z ∂mu, z ≠ x₀ := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [h1, h2] with z hz1 hz2
      have hpos : 0 < ‖z - x₀‖ := norm_sub_pos_iff.2 hz2
      have hmul : ‖z - x₀‖ ^ α * W1p.value U z = c := hz1 hz2
      calc W1p.value U z = (‖z - x₀‖ ^ α * W1p.value U z) * ‖z - x₀‖ ^ (-α) := by
            rw [mul_comm, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
              one_mul]
        _ = c * ‖z - x₀‖ ^ (-α) := by rw [hmul]
    have hint_U2 : Integrable (fun z ↦ W1p.value U z ^ 2) mu := (W1p.memLp_value U).integrable_sq
    have hc_zero : c = 0 := by
      set M_U := ∫ z, W1p.value U z ^ 2 ∂mu; by_contra hc_ne
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
      have hb0_pos : 0 < mu.real (ball 0 1) :=
        ENNReal.toReal_pos (measure_ball_pos mu (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
      have h2n_pos : 0 < (2 : ℝ) ^ finrank ℝ E - 1 := by
        have : (1 : ℝ) < 2 ^ finrank ℝ E := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      set K_const := c ^ 2 * 2 ^ (-(finrank ℝ E : ℝ) + 2) * ((2 : ℝ) ^ finrank ℝ E - 1) *
        mu.real (ball 0 1)
      have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
      have hann_le (R : ℝ) (hR : 0 < R) : K_const * R ^ 2 ≤ M_U := by
        let S : Set E := ball x₀ (2 * R) \ ball x₀ R
        have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
        have hS_real :
            mu.real S = ((2 : ℝ) ^ finrank ℝ E - 1) * R ^ finrank ℝ E * mu.real (ball 0 1) := by
          have hsub : ball x₀ R ⊆ ball x₀ (2 * R) := Metric.ball_subset_ball (by linarith)
          rw [measureReal_sdiff hsub measurableSet_ball,
            mu.addHaar_real_ball_of_pos x₀ (by linarith),
            mu.addHaar_real_ball_of_pos x₀ hR, mul_pow]
          ring
        have hlow : ∫ _ in S, c ^ 2 * (2 * R) ^ (-(finrank ℝ E : ℝ) + 2) ∂mu ≤
            ∫ z in S, W1p.value U z ^ 2 ∂mu := by
          refine setIntegral_mono_ae_restrict (integrableOn_const (hs := by
            have hle_b : mu S ≤ mu (ball x₀ (2 * R)) := measure_mono sdiff_subset
            exact (hle_b.trans_lt measure_ball_lt_top).ne)) hint_U2.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hc_all, ae_restrict_mem hS_meas] with z hz_eq hzS
          have hlt2R : ‖z - x₀‖ < 2 * R := by simpa [dist_eq_norm] using hzS.1
          have hgeR : R ≤ ‖z - x₀‖ := by
            have hnot : ¬ dist z x₀ < R := by simpa [mem_ball] using hzS.2
            simpa [dist_eq_norm] using not_lt.1 hnot
          have hz_pos : 0 < ‖z - x₀‖ := lt_of_lt_of_le hR hgeR
          rw [hz_eq, mul_pow, ← Real.rpow_two (‖z - x₀‖ ^ (-α)), ← Real.rpow_mul hz_pos.le]
          have hexp : -α * 2 = -(finrank ℝ E : ℝ) + 2 := by dsimp [α]; ring
          rw [hexp]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
          exact Real.rpow_le_rpow_of_nonpos hz_pos hlt2R.le (by
            have : (3 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
            linarith)
        have hle_tot : ∫ z in S, W1p.value U z ^ 2 ∂mu ≤ M_U :=
          setIntegral_le_integral hint_U2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        have hlhs_eq :
            (∫ _ in S, c ^ 2 * (2 * R) ^ (-(finrank ℝ E : ℝ) + 2) ∂mu) = K_const * R ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, hS_real, Real.mul_rpow (by norm_num) hR.le]
          have hR_comb : R ^ (-(finrank ℝ E : ℝ) + 2) * R ^ finrank ℝ E = R ^ 2 := by
            rw [← Real.rpow_natCast R (finrank ℝ E), ← Real.rpow_add hR, ← Real.rpow_two R]
            congr 1; ring
          dsimp [K_const]
          calc ((2 : ℝ) ^ finrank ℝ E - 1) * R ^ finrank ℝ E * mu.real (ball 0 1) *
                  (c ^ 2 * (2 ^ (-(finrank ℝ E : ℝ) + 2) * R ^ (-(finrank ℝ E : ℝ) + 2)))
              = c ^ 2 * 2 ^ (-(finrank ℝ E : ℝ) + 2) * ((2 : ℝ) ^ finrank ℝ E - 1) *
                  mu.real (ball 0 1) * (R ^ (-(finrank ℝ E : ℝ) + 2) * R ^ finrank ℝ E) := by ring
            _ = c ^ 2 * 2 ^ (-(finrank ℝ E : ℝ) + 2) * ((2 : ℝ) ^ finrank ℝ E - 1) *
                  mu.real (ball 0 1) * R ^ 2 := by rw [hR_comb]
        linarith
      set R_bad := max 1 (|M_U| / K_const + 1)
      have hR_pos : 0 < R_bad := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hR_ge1 : 1 ≤ R_bad := le_max_left _ _
      have hR_gt : M_U / K_const < R_bad := by
        have h1 : M_U / K_const ≤ |M_U| / K_const :=
          div_le_div_of_nonneg_right (le_abs_self _) hK_pos.le
        have h2 : |M_U| / K_const + 1 ≤ R_bad := le_max_right _ _
        linarith
      have hgt_M : M_U < K_const * R_bad ^ 2 := by
        have h1 : M_U < K_const * R_bad := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hR_gt
        have hsq_ge : R_bad ≤ R_bad ^ 2 := by nlinarith
        exact h1.trans_le (mul_le_mul_of_nonneg_left hsq_ge hK_pos.le)
      linarith [hann_le R_bad hR_pos]
    have hU_val0 : W1p.value U = 0 := by
      apply Lp.ext
      have h1 : (W1p.value U : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)] 0 := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hc_all] with z hz
        rw [hz, hc_zero, zero_mul, Pi.zero_apply]
      exact h1.trans (Lp.coeFn_zero ℝ 2 _).symm
    have hU_grad0 : W1p.gradient U = 0 := by
      apply Lp.ext
      have h1 : (W1p.gradient U : E → E) =ᵐ[mu.restrict (⊤ : Opens E)] 0 := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hae_ode, hc_all] with z hode hz
        rw [hz, hc_zero, zero_mul, zero_div, mul_zero, zero_smul, add_zero] at hode; exact hode
      exact h1.trans (Lp.coeFn_zero E 2 _).symm
    have hU_eq0 : U = 0 := by
      refine W1p.ext ?_ ?_
      · rw [hU_val0, map_zero]
      · rw [hU_grad0, map_zero]
    have hu_eq : W1p.restrictL (le_top : Omega ≤ ⊤) U = u := by
      simpa [U, U₀, u₀] using W1p0.restrictL_extendByZeroL (le_top : Omega ≤ ⊤) u₀
    rw [← hu_eq, hU_eq0, map_zero]
  · subst h0
    have hg0 : W1p.gradient (0 : W1p mu Omega 2) = 0 := map_zero _
    have hv0 : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
    rw [hg0, hv0]
    have hi1 : ∫ x in Omega, ‖(0 : Lp E 2 (mu.restrict Omega)) x‖ ^ 2 ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero E 2 (mu.restrict Omega)] with x hx
      change ‖(0 : Lp E 2 (mu.restrict Omega)) x‖ ^ 2 = 0
      rw [hx, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
    have hi2 : ∫ x in Omega, ((0 : Lp ℝ 2 (mu.restrict Omega)) x / ‖x - x₀‖) ^ 2 ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hx
      change ((0 : Lp ℝ 2 (mu.restrict Omega)) x / ‖x - x₀‖) ^ 2 = 0
      rw [hx, Pi.zero_apply, zero_div, zero_pow two_ne_zero]
    rw [hi1, hi2, mul_zero]

/-- **Strict integral `L²` Hardy inequality on `W^{1,2}_0(Ω, μ)`.** In dimension `3 ≤ finrank ℝ E`,
every nonzero `u ∈ w1p0Submodule mu Omega 2` satisfies
`((finrank ℝ E - 2) / 2) ^ 2 * ∫_Ω (u / ‖· - x₀‖)² < ∫_Ω ‖∇u‖²`. -/
theorem W1p.hardy_const_mul_integral_lt_integral_norm_gradient_sq {Omega : Opens E} (x₀ : E)
    (hn : 3 ≤ finrank ℝ E) {u : W1p mu Omega 2} (hu : u ∈ w1p0Submodule mu Omega 2)
    (hu_ne : u ≠ 0) :
    (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu <
      ∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu := by
  have hsub : 0 ≤ (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu := by
    rw [W1p.integral_norm_gradient_sq_sub_eq_remainder x₀ hn hu]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hne : (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) ≠
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu :=
    fun heq ↦ hu_ne ((W1p.integral_norm_gradient_sq_eq_hardy_iff x₀ hn hu).1 heq)
  exact lt_of_le_of_ne (sub_nonneg.1 hsub) hne.symm

end NonAttainment

/-! ### Strictness of the bounded linear Hardy operator on `W^{1,p}_0(Ω, μ)` -/

section StrictOperator

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- **Strict positivity of the Hardy operator on nonzero `W^{1,p}_0(Ω, μ)` functions.** For
`1 ≤ p < ∞`, `p.toReal < finrank ℝ E`, and any nonzero `u : W1p0 mu Omega p`, the `Lᵖ` Hardy
image `W1p0.hardyL x₀ hp hpn u` has strictly positive norm. -/
theorem W1p0.norm_hardyL_pos_of_ne_zero {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
    (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) {u : W1p0 mu Omega p}
    (hu : u ≠ 0) :
    0 < ‖W1p0.hardyL x₀ hp hpn u‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hnpos : 0 < finrank ℝ E := Nat.cast_pos.1 (hp_pos.trans hpn)
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  refine norm_pos_iff.2 fun h0 ↦ hu ?_
  have h_ae_zero : (W1p0.hardyL x₀ hp hpn u : E → ℝ) =ᵐ[mu.restrict Omega] 0 :=
    h0 ▸ Lp.coeFn_zero ℝ p (mu.restrict Omega)
  have hval_ae : (W1p.value (u : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega]
      (0 : Lp ℝ p (mu.restrict Omega)) := by
    filter_upwards [W1p0.hardyL_apply_ae x₀ hp hpn u, h_ae_zero,
      Lp.coeFn_zero ℝ p (mu.restrict Omega),
      ae_restrict_of_ae (show ∀ᵐ x ∂mu, x ≠ x₀ by rw [ae_iff]; simp [measure_singleton])]
      with x hx1 hx2 hx3 hxne
    rw [hx2, Pi.zero_apply] at hx1
    have hval0 : W1p.value (u : W1p mu Omega p) x = 0 :=
      (div_eq_zero_iff.1 hx1.symm).resolve_right (norm_sub_pos_iff.2 hxne).ne'
    rw [hval0, hx3, Pi.zero_apply]
  have hval_eq : W1p.value (u : W1p mu Omega p) = W1p.value (0 : W1p mu Omega p) := by
    rw [map_zero]
    exact Lp.ext hval_ae
  exact Subtype.ext (W1p.ext_value hval_eq)

/-- **Strict `L²` Hardy operator norm bound for arbitrary nonzero `u ∈ W^{1,2}_0(Ω, μ)`.** In
dimension `2 < finrank ℝ E` (equivalently `3 ≤ finrank ℝ E`), every nonzero `u : W1p0 mu Omega 2`
satisfies `‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ < (2 / (finrank ℝ E - 2)) * ‖∇u‖`. -/
theorem W1p0.norm_hardyL_lt_of_ne_zero {Omega : Opens E} (x₀ : E)
    (h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E) {u : W1p0 mu Omega 2} (hu : u ≠ 0) :
    ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ <
      (2 / ((finrank ℝ E : ℝ) - 2)) * ‖W1p.gradient (u : W1p mu Omega 2)‖ := by
  have hn3 : 3 ≤ finrank ℝ E := by
    rw [ENNReal.toReal_ofNat] at h2lt
    have h2 : 2 < finrank ℝ E := by exact_mod_cast h2lt
    omega
  have hle : ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) * ‖W1p.gradient (u : W1p mu Omega 2)‖ := by
    simpa only [ENNReal.toReal_ofNat] using W1p0.norm_hardyL_le x₀ ENNReal.ofNat_ne_top h2lt u
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnorm_sq : ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ ^ 2 =
      ∫ x in Omega, (W1p.value (u : W1p mu Omega 2) x / ‖x - x₀‖) ^ 2 ∂mu := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p0.hardyL_apply_ae x₀ ENNReal.ofNat_ne_top h2lt u] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hn2_ne : (finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn3
    linarith
  have hsq_eq : ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 =
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ ^ 2 := by
    rw [heq]
    field_simp [hn2_ne]
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hnorm_sq] at hsq_eq
  exact hu (Subtype.ext ((W1p.integral_norm_gradient_sq_eq_hardy_iff x₀ hn3
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).1 hsq_eq))

/-- **Existence of an active strict Hardy element on any nonempty open set.** In dimension
`2 < finrank ℝ E`, on any nonempty open set `Omega : Opens E` and around any pole `x₀ : E`, there
exists a nonzero `u : W1p0 mu Omega 2` whose Hardy image has strictly positive `L²` norm and lies
strictly below `(2 / (finrank ℝ E - 2)) * ‖∇u‖`. -/
theorem W1p0.exists_norm_hardyL_pos_and_lt {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty)
    (x₀ : E) (h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E) :
    ∃ u : W1p0 mu Omega 2,
      u ≠ 0 ∧ 0 < ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ ∧
        ‖W1p0.hardyL x₀ ENNReal.ofNat_ne_top h2lt u‖ <
          (2 / ((finrank ℝ E : ℝ) - 2)) * ‖W1p.gradient (u : W1p mu Omega 2)‖ := by
  obtain ⟨u, hu_val⟩ := W1p0.exists_value_ne_zero (mu := mu) (p := 2) hΩ
  have hu_ne : u ≠ 0 := fun h0 ↦
    hu_val (by rw [h0, Submodule.coe_zero, map_zero])
  exact ⟨u, hu_ne, W1p0.norm_hardyL_pos_of_ne_zero x₀ ENNReal.ofNat_ne_top h2lt hu_ne,
    W1p0.norm_hardyL_lt_of_ne_zero x₀ h2lt hu_ne⟩

end StrictOperator

/-! ### Non-vacuity check in three dimensions -/

example :
    ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2,
      u ≠ 0 ∧
      0 < ‖W1p0.hardyL (0 : EuclideanSpace ℝ (Fin 3)) ENNReal.ofNat_ne_top
        (by rw [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]; norm_num) u‖ ∧
      ‖W1p0.hardyL (0 : EuclideanSpace ℝ (Fin 3)) ENNReal.ofNat_ne_top
        (by rw [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]; norm_num) u‖ <
        2 * ‖W1p.gradient (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2)‖ := by
  have hgen {E : Type} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
      (hdim : finrank ℝ E = 3) (h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E) :
      ∃ u : W1p0 mu ⊤ 2,
        u ≠ 0 ∧ 0 < ‖W1p0.hardyL (0 : E) ENNReal.ofNat_ne_top h2lt u‖ ∧
          ‖W1p0.hardyL (0 : E) ENNReal.ofNat_ne_top h2lt u‖ <
            2 * ‖W1p.gradient (u : W1p mu ⊤ 2)‖ := by
    obtain ⟨u, hu_ne, hpos, hlt⟩ :=
      W1p0.exists_norm_hardyL_pos_and_lt (mu := mu) (Omega := ⊤) ⟨0, trivial⟩ 0 h2lt
    have hconst : (2 : ℝ) / ((finrank ℝ E : ℝ) - 2) = 2 := by rw [hdim]; norm_num
    rw [hconst] at hlt
    exact ⟨u, hu_ne, hpos, hlt⟩
  exact hgen (E := EuclideanSpace ℝ (Fin 3)) volume
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) _

end PaperLib
