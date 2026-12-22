/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Local Two-Timescale Singular Perturbation Stability and Converse Hurwitz Bridge

This module develops local two-timescale singular perturbation stability (Khalil, *Nonlinear
Systems*, 3rd ed., Lemma 11.4) together with the converse Hurwitz criterion from local exponential
decay, on finite-dimensional real inner product spaces:

1. **Converse Hurwitz stability from local exponential decay**:
   `ContinuousLinearMap.exists_unit_norm_exp_ge_one_of_not_isHurwitzStable` shows that any
   non-Hurwitz operator `A` on a finite-dimensional real normed space admits a unit vector `v`
   satisfying `1 ≤ ‖exp (T • A) v‖` at any `T ≥ 0`. Comparing rescaled nonlinear trajectories
   against the linearized flow via Grönwall's inequality yields
   `ODE.isHurwitzStable_of_localExpDecay`.
2. **Frozen-Jacobian boundary-layer quadratic Lyapunov function**:
   `ODE.exists_boundaryLayer_lyapunov_of_isHurwitzStable` lifts the quadratic Lyapunov form
   `A.lyapunovQuadratic` of the frozen fast Jacobian `A = J xBar ηBar` to a local boundary-layer
   Lyapunov function `W` for the nonlinear fast vector field `F_fast (y + x_ss η) η`.
3. **Local composite-Lyapunov singular perturbation stability (Khalil Lemma 11.4)**:
   `ODE.localSingPertThreshold` defines an explicit positive speed threshold depending solely on
   the reduced/fast decay and coupling constants `(α₁, β₁, α₂, b₃, L_xss, L_gred, L_gy)` and
   independent of the quadratic sandwich constants `(c₁, c₂)` of `V_s`.
   `ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov` proves local invariance and uniform
   exponential decay for general speed-bounded slow dynamics via the composite Lyapunov function
   `U(x, η) = V_s(η) + θ W(x - x_ss(η))` and barrier comparison. Corollaries automate the fast
   decay hypothesis (`ODE.exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay`) and
   specialize to the single-parameter system `x' = F_fast x η`, `η' = ε • G_slow₀ x η`
   (`ODE.exists_threshold_localExpDecay_khalil`).
4. **Concrete positive and negative examples**:
   a nonlinear two-dimensional two-timescale system on `ℝ × ℝ` verifying local exponential
   stability below the threshold, and a converse-Hurwitz sharpness example refuting local
   exponential decay for `x' = x`.

## Main declarations

* `ContinuousLinearMap.exists_unit_norm_exp_ge_one_of_not_isHurwitzStable`
* `ODE.isHurwitzStable_of_localExpDecay`
* `ODE.exists_boundaryLayer_lyapunov_of_isHurwitzStable`
* `ODE.localSingPertThreshold`, `ODE.localSingPertThreshold_def`, `ODE.localSingPertThreshold_pos`
* `ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv`
* `ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov`
* `ODE.exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay_rightDeriv`
* `ODE.exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay`
* `ODE.exists_threshold_localExpDecay_khalil`
* `ODE.twoTimescale_nonlinear_real_witness`
* `ODE.not_localExpDecay_id_via_converse_witness`

## References

* John W. Simpson-Porco, Nima Monshizadeh, *Diagonal Stability of Systems with Rank-1
  Interconnections and Application to Automatic Generation Control in Power Systems*,
  arXiv:2105.09912 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric NormedSpace Polynomial Set Topology
open scoped InnerProductSpace

/-! ### 1. Converse Hurwitz Stability from Local Exponential Decay -/

namespace ContinuousLinearMap

section NonHurwitzExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_eigenmode_of_not_isHurwitzStable {A : E →L[ℝ] E} (hA : ¬ A.IsHurwitzStable) :
    ∃ (z : ℂ) (u w : E), 0 ≤ z.re ∧ (u ≠ 0 ∨ w ≠ 0) ∧
      A u = z.re • u - z.im • w ∧ A w = z.im • u + z.re • w := by
  rw [isHurwitzStable_iff] at hA
  push Not at hA
  obtain ⟨z, hz_root, hz_re⟩ := hA
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  have hM_root : aeval z M.charpoly = 0 := by
    rwa [LinearMap.charpoly_toMatrix (A : E →ₗ[ℝ] E) b]
  have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hM_root
  obtain ⟨v, hv_ne, hv_eq⟩ := hM_root
  have hmv : (M.map (algebraMap ℝ ℂ)).mulVec v = z • v := by
    have hsub : z • v - (M.map (algebraMap ℝ ℂ)).mulVec v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq
    exact (sub_eq_zero.mp hsub).symm
  let ur : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ (v i).re
  let wr : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ (v i).im
  have hMu : M.mulVec ur = z.re • ur - z.im • wr := by
    ext i
    simpa [ur, wr, Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hMw : M.mulVec wr = z.im • ur + z.re • wr := by
    ext i
    simpa [ur, wr, Matrix.mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  let u : E := b.equivFun.symm ur
  let w : E := b.equivFun.symm wr
  have hA_repr (c : Fin (Module.finrank ℝ E) → ℝ) :
      A (b.equivFun.symm c) = b.equivFun.symm (M.mulVec c) := by
    apply b.equivFun.injective
    have hrepr := LinearMap.toMatrix_mulVec_repr b b (A : E →ₗ[ℝ] E) (b.equivFun.symm c)
    change M.mulVec (b.equivFun (b.equivFun.symm c)) = b.equivFun (A (b.equivFun.symm c)) at hrepr
    simpa only [LinearEquiv.apply_symm_apply] using hrepr.symm
  have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    have hur0 : ur = 0 := by
      have h1 : b.equivFun u = 0 := by rw [h.1, map_zero]
      simpa only [u, LinearEquiv.apply_symm_apply] using h1
    have hwr0 : wr = 0 := by
      have h2 : b.equivFun w = 0 := by rw [h.2, map_zero]
      simpa only [w, LinearEquiv.apply_symm_apply] using h2
    exact hv_ne (funext fun i ↦ Complex.ext (congrFun hur0 i) (congrFun hwr0 i))
  refine ⟨z, u, w, hz_re, huw_ne, ?_, ?_⟩
  · rw [hA_repr, hMu, map_sub, map_smul, map_smul]
  · rw [hA_repr, hMw, map_add, map_smul, map_smul]

private lemma exp_smul_eigenmode {A : E →L[ℝ] E} {z : ℂ} {u w : E}
    (hu : A u = z.re • u - z.im • w) (hw : A w = z.im • u + z.re • w) (t : ℝ) :
    exp (t • A) u = Real.exp (z.re * t) • (Real.cos (z.im * t) • u - Real.sin (z.im * t) • w) ∧
    exp (t • A) w = Real.exp (z.re * t) • (Real.sin (z.im * t) • u + Real.cos (z.im * t) • w) := by
  let sol (a b : E) : ℝ → E := fun s ↦
    Real.exp (z.re * s) • (Real.cos (z.im * s) • a - Real.sin (z.im * s) • b)
  have hsol (a b : E) (ha : A a = z.re • a - z.im • b) (hb : A b = z.im • a + z.re • b) :
      ODE.IsLinearSol A 0 (sol a b) := (ODE.isLinearSol_iff (A := A) (g := 0) (x := sol a b)).2 <|
    fun s ↦ by
      have de : HasDerivAt (fun y : ℝ ↦ Real.exp (z.re * y)) (Real.exp (z.re * s) * z.re) s := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_exp (z.re * s)).comp s ((hasDerivAt_id s).const_mul z.re)
      have dc : HasDerivAt (fun y : ℝ ↦ Real.cos (z.im * y))
          (-Real.sin (z.im * s) * z.im) s := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_cos (z.im * s)).comp s ((hasDerivAt_id s).const_mul z.im)
      have ds : HasDerivAt (fun y : ℝ ↦ Real.sin (z.im * y))
          (Real.cos (z.im * s) * z.im) s := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (z.im * s)).comp s ((hasDerivAt_id s).const_mul z.im)
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.cos (z.im * y) • a - Real.sin (z.im * y) • b)
          ((-Real.sin (z.im * s) * z.im) • a - (Real.cos (z.im * s) * z.im) • b) s :=
        (dc.smul_const a).sub (ds.smul_const b)
      refine (de.smul hlin).congr_deriv ?_
      dsimp only [sol]
      rw [Pi.zero_apply, add_zero, map_smul, map_sub, map_smul, map_smul, ha, hb]
      module
  have h1 := ODE.eq_exp_smul_of_isLinearSol_zero (hsol u w hu hw) t 0
  have h2 := ODE.eq_exp_smul_of_isLinearSol_zero
    (hsol w (-u) (by simp [hw, sub_neg_eq_add, add_comm])
      (by rw [map_neg, hu, smul_neg]; abel)) t 0
  refine ⟨?_, ?_⟩
  · simpa [sol] using h1.symm
  · simpa [sol, smul_neg, sub_neg_eq_add, add_comm] using h2.symm

/-- **Non-Hurwitz exponential growth direction**: if `A : E →L[ℝ] E` on a finite-dimensional real
normed space is not Hurwitz stable, then for every `T ≥ 0` there exists a unit vector `v : E`
(`‖v‖ = 1`) such that `1 ≤ ‖NormedSpace.exp (T • A) v‖`. -/
theorem exists_unit_norm_exp_ge_one_of_not_isHurwitzStable {A : E →L[ℝ] E}
    (hA : ¬ A.IsHurwitzStable) {T : ℝ} (hT : 0 ≤ T) :
    ∃ v : E, ‖v‖ = 1 ∧ 1 ≤ ‖exp (T • A) v‖ := by
  obtain ⟨z, u, w, hz_re, huw_ne, hAu, hAw⟩ := exists_eigenmode_of_not_isHurwitzStable hA
  obtain ⟨hexp_u, hexp_w⟩ := exp_smul_eigenmode hAu hAw T
  set E₀ : ℝ := Real.exp (z.re * T)
  have hE₀_ge : 1 ≤ E₀ := Real.one_le_exp (mul_nonneg hz_re hT)
  by_cases him : z.im = 0
  · rcases huw_ne with hu_ne | hw_ne
    · refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)], ?_⟩
      rw [map_smul, hexp_u, him, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        sub_zero, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, mul_comm ‖u‖⁻¹, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne), mul_one]
      exact hE₀_ge
    · refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
      rw [map_smul, hexp_w, him, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        zero_add, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, mul_comm ‖w‖⁻¹, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
      exact hE₀_ge
  · let x : ℝ → E := fun θ ↦ Real.cos θ • u + Real.sin θ • w
    have hx_ne : ∀ θ : ℝ, x θ ≠ 0 := fun θ hθ ↦ by
      have hA_zero : A (x θ) = 0 := by rw [hθ, map_zero]
      have hA_calc : A (x θ) = z.re • x θ + z.im • (Real.sin θ • u - Real.cos θ • w) := by
        dsimp only [x]
        rw [map_add, map_smul, map_smul, hAu, hAw]
        module
      rw [hA_zero, hθ, smul_zero, zero_add] at hA_calc
      have hperp : Real.sin θ • u - Real.cos θ • w = 0 :=
        (smul_eq_zero.mp hA_calc.symm).resolve_left him
      have hu0 : u = 0 := by
        have h1 : Real.cos θ • x θ + Real.sin θ • (Real.sin θ • u - Real.cos θ • w) = u := by
          dsimp only [x]
          calc Real.cos θ • (Real.cos θ • u + Real.sin θ • w) +
                Real.sin θ • (Real.sin θ • u - Real.cos θ • w)
              = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • u := by module
            _ = u := by rw [Real.cos_sq_add_sin_sq, one_smul]
        rw [hθ, hperp, smul_zero, smul_zero, add_zero] at h1
        exact h1.symm
      have hw0 : w = 0 := by
        have h2 : Real.sin θ • x θ - Real.cos θ • (Real.sin θ • u - Real.cos θ • w) = w := by
          dsimp only [x]
          calc Real.sin θ • (Real.cos θ • u + Real.sin θ • w) -
                Real.cos θ • (Real.sin θ • u - Real.cos θ • w)
              = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • w := by module
            _ = w := by rw [Real.cos_sq_add_sin_sq, one_smul]
        rw [hθ, hperp, smul_zero, smul_zero, sub_zero] at h2
        exact h2.symm
      exact huw_ne.elim (· hu0) (· hw0)
    let φ : ℝ → ℝ := fun θ ↦ ‖x θ‖
    have hφ_cont : Continuous φ :=
      ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)).norm
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      simp only [φ, x, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨θ₀, _, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hφ_cont.continuousOn
    have hmin_all : ∀ θ : ℝ, φ θ₀ ≤ φ θ := fun θ ↦ by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (θ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi] at hfl
        rw [div_lt_iff₀ h2pi] at hlt
        exact ⟨by dsimp [θ', k]; linarith, by dsimp [θ', k]; linarith⟩
      have hper : φ θ = φ θ' := by
        have hshift := hφ_per.int_mul k θ'
        simpa [θ', sub_add_cancel] using hshift
      rw [hper]
      exact hθ₀_min hθ'_mem
    have hexp_x : exp (T • A) (x θ₀) = E₀ • x (θ₀ - z.im * T) := by
      dsimp only [x]
      rw [map_add, map_smul, map_smul, hexp_u, hexp_w, Real.cos_sub, Real.sin_sub]
      module
    have hpos : 0 < ‖x θ₀‖ := norm_pos_iff.mpr (hx_ne θ₀)
    refine ⟨‖x θ₀‖⁻¹ • x θ₀, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne'], ?_⟩
    rw [map_smul, hexp_x, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : ‖x θ₀‖ ≤ E₀ * ‖x (θ₀ - z.im * T)‖ :=
      calc ‖x θ₀‖ = 1 * ‖x θ₀‖ := (one_mul _).symm
        _ ≤ E₀ * ‖x (θ₀ - z.im * T)‖ :=
            mul_le_mul hE₀_ge (hmin_all (θ₀ - z.im * T)) hpos.le (Real.exp_pos _).le
    rw [← div_eq_inv_mul, one_le_div hpos]
    exact hle

end NonHurwitzExp

end ContinuousLinearMap

namespace ODE

section ConverseHurwitz

/-- **Converse Hurwitz stability from local exponential decay**: if `f : E → E` on a
finite-dimensional real normed space satisfies `f x₀ = 0`, `HasFDerivAt f A x₀`, and admits local
exponentially decaying forward solutions from every initial state in an open ball around `x₀`, then
the linearization `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_localExpDecay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (hdec : ∃ r > (0 : ℝ), ∃ M ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ y ∈ Metric.ball x₀ r, ∃ x : ℝ → E,
        ContinuousOn x (Set.Ici 0) ∧ x 0 = y ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) ∧
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ M * Real.exp (-γ * t) * ‖y - x₀‖) :
    A.IsHurwitzStable := by
  by_contra hnot
  obtain ⟨r, hr, M, hM, γ, hγ, hsol⟩ := hdec
  let T : ℝ := Real.log (5 * M) / γ
  have h5M : 1 < 5 * M := by linarith
  have hT_pos : 0 < T := div_pos (Real.log_pos h5M) hγ
  have hdecayT : M * Real.exp (-γ * T) < 1 / 4 := by
    have h1 : -γ * T = -Real.log (5 * M) := by dsimp [T]; field_simp [hγ.ne']
    rw [h1, Real.exp_neg, Real.exp_log (by linarith)]
    have hMpos : 0 < M := by linarith
    have h2 : M * (5 * M)⁻¹ = 1 / 5 := by field_simp [hMpos.ne']
    linarith
  obtain ⟨v, hv_norm, hv_exp⟩ :=
    ContinuousLinearMap.exists_unit_norm_exp_ge_one_of_not_isHurwitzStable hnot hT_pos.le
  let K : ℝ := ‖A‖ + 1
  have hK_pos : 0 < K := by positivity
  let ε₀ : ℝ := 1 / (4 * M * (Real.exp (K * T) - 1) / K + 1)
  have hε₀_pos : 0 < ε₀ := by
    have hKT : 0 < K * T := mul_pos hK_pos hT_pos
    have hexp_sub : 0 < Real.exp (K * T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hKT)
    have hMpos : 0 < M := by linarith
    have hden : 0 < 4 * M * (Real.exp (K * T) - 1) / K + 1 := by positivity
    exact div_pos one_pos hden
  obtain ⟨ρ, hρ_pos, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO hε₀_pos)
  let s : ℝ := min (r / 2) (ρ / (2 * M))
  have hs_pos : 0 < s := lt_min (half_pos hr) (div_pos hρ_pos (by linarith))
  have hs_lt_r : s < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hMs_lt_ρ : M * s < ρ := by
    have h1 : s ≤ ρ / (2 * M) := min_le_right _ _
    have h2 : M * s ≤ ρ / 2 := by
      calc M * s ≤ M * (ρ / (2 * M)) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = ρ / 2 := by field_simp [(by linarith : (0 : ℝ) < M).ne']
    linarith
  have hy_mem : x₀ + s • v ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs_pos.le, hv_norm, mul_one]
    exact hs_lt_r
  obtain ⟨x, hx_cont, hx0, hx_deriv, hx_dec⟩ := hsol (x₀ + s • v) hy_mem
  let y : ℝ → E := fun t ↦ s⁻¹ • (x t - x₀)
  let z : ℝ → E := fun t ↦ exp (t • A) v
  have hy_bound : ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ M * s := fun t ht ↦ by
    have h1 := hx_dec t ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, hv_norm, mul_one] at h1
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖x t - x₀‖ ≤ M * Real.exp (-γ * t) * s := h1
      _ ≤ M * 1 * s := by gcongr
      _ = M * s := by ring
  have hy_norm : ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ M := fun t ht ↦ by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    calc s⁻¹ * ‖x t - x₀‖ ≤ s⁻¹ * (M * s) :=
          mul_le_mul_of_nonneg_left (hy_bound t ht) (by positivity)
      _ = M := by field_simp [hs_pos.ne']
  have hd_cont : ContinuousOn (fun t ↦ y t - z t) (Icc 0 T) := by
    have hyc : ContinuousOn y (Icc 0 T) :=
      continuousOn_const.smul ((hx_cont.mono Icc_subset_Ici_self).sub continuousOn_const)
    have hzc : ContinuousOn z (Icc 0 T) :=
      ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const).continuousOn
    exact hyc.sub hzc
  let d' : ℝ → E := fun t ↦ s⁻¹ • f (x t) - A (z t)
  have hd_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ y τ - z τ) (d' t) (Ici t) t := by
    intro t ht
    have hyt : HasDerivWithinAt y (s⁻¹ • f (x t)) (Ici t) t :=
      (((hx_deriv t ht.1).mono (Ici_subset_Ici.mpr ht.1)).sub_const x₀).const_smul s⁻¹
    have hzt : HasDerivWithinAt z (A (z t)) (Ici t) t := by
      have hz0 : HasDerivAt z (A (z t)) t := by
        simpa [z] using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t v)
      exact hz0.hasDerivWithinAt
    exact hyt.sub hzt
  have hd_bound : ∀ t ∈ Ico 0 T, ‖d' t‖ ≤ K * ‖y t - z t‖ + ε₀ * M := by
    intro t ht
    have hxt_lt : dist (x t) x₀ < ρ := by
      rw [dist_eq_norm]
      exact (hy_bound t ht.1).trans_lt hMs_lt_ρ
    have hrem_t : ‖f (x t) - A (x t - x₀)‖ ≤ ε₀ * ‖x t - x₀‖ := by
      simpa only [hf0, sub_zero] using hrem hxt_lt
    have hsplit : d' t = A (y t - z t) + s⁻¹ • (f (x t) - A (x t - x₀)) := by
      dsimp only [d', y]
      rw [map_sub, map_smul, smul_sub]
      abel
    have hA_bd : ‖A (y t - z t)‖ ≤ K * ‖y t - z t‖ :=
      (ContinuousLinearMap.le_opNorm A _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
    have hrem_scaled : ‖s⁻¹ • (f (x t) - A (x t - x₀))‖ ≤ ε₀ * M := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      calc s⁻¹ * ‖f (x t) - A (x t - x₀)‖
          ≤ s⁻¹ * (ε₀ * ‖x t - x₀‖) := mul_le_mul_of_nonneg_left hrem_t (by positivity)
        _ = ε₀ * (s⁻¹ * ‖x t - x₀‖) := by ring
        _ ≤ ε₀ * M := by
            have hy_eq : s⁻¹ * ‖x t - x₀‖ = ‖y t‖ := by
              dsimp only [y]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
            rw [hy_eq]
            exact mul_le_mul_of_nonneg_left (hy_norm t ht.1) hε₀_pos.le
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hA_bd hrem_scaled)
  have hd0 : ‖y 0 - z 0‖ ≤ 0 := by
    have hy0 : y 0 = v := by
      dsimp only [y]
      rw [hx0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    have hz0 : z 0 = v := by simp [z]
    rw [hy0, hz0, sub_self, norm_zero]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hd_cont hd_deriv hd0 hd_bound T
    ⟨hT_pos.le, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgr
  dsimp only at hgr
  rw [zero_mul, zero_add] at hgr
  have hgr_lt : ε₀ * M / K * (Real.exp (K * T) - 1) < 1 / 2 := by
    have hKT : 0 < K * T := mul_pos hK_pos hT_pos
    have hexp_sub : 0 < Real.exp (K * T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hKT)
    have hMpos : 0 < M := by linarith
    have hden_pos : 0 < 4 * M * (Real.exp (K * T) - 1) / K + 1 := by positivity
    have hnum : ε₀ * M / K * (Real.exp (K * T) - 1) =
        (M * (Real.exp (K * T) - 1) / K) / (4 * M * (Real.exp (K * T) - 1) / K + 1) := by
      dsimp only [ε₀]
      ring
    rw [hnum, div_lt_iff₀ hden_pos]
    have hterm_pos : 0 < M * (Real.exp (K * T) - 1) / K := by positivity
    have hmul_eq : (1 / 2 : ℝ) * (4 * M * (Real.exp (K * T) - 1) / K + 1) =
        2 * (M * (Real.exp (K * T) - 1) / K) + 1 / 2 := by ring
    linarith
  have hdiff_lt : ‖y T - z T‖ < 1 / 2 := hgr.trans_lt hgr_lt
  have hyT_ge : 1 / 2 < ‖y T‖ := by
    have htri : ‖z T‖ ≤ ‖y T‖ + ‖y T - z T‖ := by
      have := norm_sub_le (y T) (y T - z T)
      simpa [sub_sub_cancel] using this
    linarith [hv_exp]
  have hyT_le : ‖y T‖ ≤ M * Real.exp (-γ * T) := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    have h1 := hx_dec T hT_pos.le
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, hv_norm, mul_one] at h1
    calc s⁻¹ * ‖x T - x₀‖
        ≤ s⁻¹ * (M * Real.exp (-γ * T) * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * Real.exp (-γ * T) := by field_simp [hs_pos.ne']
  linarith

end ConverseHurwitz

/-! ### 2. Frozen-Jacobian Boundary-Layer Quadratic Lyapunov Function -/

section BoundaryLayerLyapunov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]

/-- **Frozen-Jacobian boundary-layer quadratic Lyapunov function**: let `F_fast : E → F → E`
vanish along the quasi-steady-state manifold `x_ss : F → E` near `ηBar` (`x_ss ηBar = xBar`,
`x_ss` continuous at `ηBar`), have partial Fréchet derivative `J x η` in `x` near `(xBar, ηBar)`
continuous at `(xBar, ηBar)`, and satisfy `(J xBar ηBar).IsHurwitzStable`. Then the quadratic form
`W = (J xBar ηBar).lyapunovQuadratic` is a local boundary-layer Lyapunov function with explicit
coercivity, quadratic upper bound, linear gradient bound, and strict negative definite drift along
`F_fast (y + x_ss η) η` on a product neighborhood `‖y‖ < r_y`, `‖η - ηBar‖ < r_η`. -/
theorem exists_boundaryLayer_lyapunov_of_isHurwitzStable
    {F_fast : E → F → E} {x_ss : F → E} {xBar : E} {ηBar : F} {J : E → F → (E →L[ℝ] E)}
    (hx_ss_eq : x_ss ηBar = xBar) (hx_ss_cont : ContinuousAt x_ss ηBar)
    (hF_zero : ∀ᶠ η in 𝓝 ηBar, F_fast (x_ss η) η = 0)
    (hF_deriv : ∀ᶠ p : E × F in 𝓝 (xBar, ηBar), HasFDerivAt (fun x ↦ F_fast x p.2) (J p.1 p.2) p.1)
    (hJ_cont : ContinuousAt (fun p : E × F ↦ J p.1 p.2) (xBar, ηBar))
    (hJ_hurwitz : (J xBar ηBar).IsHurwitzStable) :
    ∃ (r_y r_η b₁ b₂ b₃ α₂ : ℝ) (W : E → ℝ) (DW : E → (E →L[ℝ] ℝ)),
      0 < r_y ∧ 0 < r_η ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 ≤ b₃ ∧ 0 < α₂ ∧
      (∀ y : E, b₁ * ‖y‖ ^ 2 ≤ W y ∧ W y ≤ b₂ * ‖y‖ ^ 2) ∧
      (∀ y : E, HasFDerivAt W (DW y) y ∧ ‖DW y‖ ≤ b₃ * ‖y‖) ∧
      (∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
        DW y (F_fast (y + x_ss η) η) ≤ -α₂ * ‖y‖ ^ 2) := by
  classical
  let A : E →L[ℝ] E := J xBar ηBar
  let W : E → ℝ := A.lyapunovQuadratic
  let b₁ : ℝ := 1 / (2 * (‖A‖ + 1))
  have hb₁ : 0 < b₁ := by positivity
  obtain ⟨b₂, hb₂, hub⟩ := hJ_hurwitz.exists_abs_lyapunovBilinForm_le
  choose DW hDW_fderiv hDW_apply using fun y : E ↦
    hJ_hurwitz.exists_hasFDerivAt_lyapunovQuadratic y
  let b₃ : ℝ := 2 * b₂
  have hb₃ : 0 ≤ b₃ := by positivity
  have hDW_norm : ∀ y : E, ‖DW y‖ ≤ b₃ * ‖y‖ := fun y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [hDW_apply y h, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    nlinarith [hub y h]
  have hW_bounds : ∀ y : E, b₁ * ‖y‖ ^ 2 ≤ W y ∧ W y ≤ b₂ * ‖y‖ ^ 2 := fun y ↦ by
    refine ⟨hJ_hurwitz.le_lyapunovQuadratic y, ?_⟩
    calc W y ≤ |A.lyapunovBilinForm y y| := le_abs_self _
      _ ≤ b₂ * ‖y‖ * ‖y‖ := hub y y
      _ = b₂ * ‖y‖ ^ 2 := by ring
  let δJ : ℝ := 1 / (2 * (b₃ + 1))
  have hδJ : 0 < δJ := by positivity
  have hJ_ev : ∀ᶠ p : E × F in 𝓝 (xBar, ηBar), ‖J p.1 p.2 - A‖ ≤ δJ :=
    (Metric.tendsto_nhds.mp hJ_cont.tendsto δJ hδJ).mono fun p hp ↦ by
      simpa [A, dist_eq_norm] using hp.le
  obtain ⟨ρ, hρ_pos, hρ_prop⟩ := Metric.eventually_nhds_iff.mp (hF_deriv.and hJ_ev)
  obtain ⟨r₀, hr₀_pos, hr₀_zero⟩ := Metric.eventually_nhds_iff.mp hF_zero
  obtain ⟨r₁, hr₁_pos, hr₁_cont⟩ := Metric.continuousAt_iff.mp hx_ss_cont (ρ / 2) (half_pos hρ_pos)
  let r_y : ℝ := ρ / 2
  let r_η : ℝ := min (min ρ r₀) r₁
  have hr_y : 0 < r_y := half_pos hρ_pos
  have hr_η : 0 < r_η := lt_min (lt_min hρ_pos hr₀_pos) hr₁_pos
  refine ⟨r_y, r_η, b₁, b₂, b₃, 1 / 2, W, DW, hr_y, hr_η, hb₁, hb₂, hb₃, by norm_num,
    hW_bounds, fun y ↦ ⟨hDW_fderiv y, hDW_norm y⟩, fun y η hy hη ↦ ?_⟩
  have hη_ρ : dist η ηBar < ρ := by
    rw [dist_eq_norm]
    exact hη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_r₀ : dist η ηBar < r₀ := by
    rw [dist_eq_norm]
    exact hη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_r₁ : dist η ηBar < r₁ := by
    rw [dist_eq_norm]
    exact hη.trans_le (min_le_right _ _)
  have hxss_dist : ‖x_ss η - xBar‖ < ρ / 2 := by
    simpa only [hx_ss_eq, dist_eq_norm] using hr₁_cont hη_r₁
  have hF0 : F_fast (x_ss η) η = 0 := hr₀_zero hη_r₀
  let g : ℝ → E := fun t ↦ F_fast (x_ss η + t • y) η - A (t • y)
  have hseg_dist : ∀ t ∈ Icc (0 : ℝ) 1, dist (x_ss η + t • y, η) (xBar, ηBar) < ρ := fun t ht ↦ by
    have hpt_x : dist (x_ss η + t • y) xBar < ρ := by
      rw [dist_eq_norm, show x_ss η + t • y - xBar = (x_ss η - xBar) + t • y by abel]
      have hy_r : ‖y‖ < ρ / 2 := hy
      calc ‖(x_ss η - xBar) + t • y‖
          ≤ ‖x_ss η - xBar‖ + ‖t • y‖ := norm_add_le _ _
        _ = ‖x_ss η - xBar‖ + t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ ‖x_ss η - xBar‖ + 1 * ‖y‖ := by gcongr; exact ht.2
        _ < ρ / 2 + 1 * (ρ / 2) := add_lt_add_of_lt_of_le hxss_dist (by linarith)
        _ = ρ := by ring
    exact max_lt hpt_x hη_ρ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((J (x_ss η + t • y) η - A) y) (Icc 0 1) t := fun t ht ↦ by
    have hFd := (hρ_prop (hseg_dist t ht)).1
    have hline : HasDerivAt (fun s : ℝ ↦ x_ss η + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add (x_ss η)
    have h1 : HasDerivAt (fun s : ℝ ↦ F_fast (x_ss η + s • y) η) (J (x_ss η + t • y) η y) t := by
      simpa only [Function.comp_def] using hFd.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ A (s • y)) (A y) t :=
      (A.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const y)).congr_deriv
        (by simp)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(J (x_ss η + t • y) η - A) y‖ ≤ δJ * ‖y‖ := fun t ht ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hρ_prop (hseg_dist t (Ico_subset_Icc_self ht))).2
        (norm_nonneg y))
  have hmvt : ‖F_fast (y + x_ss η) η - A y‖ ≤ δJ * ‖y‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
    simpa only [g, one_smul, zero_smul, add_zero, map_zero, hF0, sub_zero, add_comm (x_ss η) y]
      using h
  have hsplit : DW y (F_fast (y + x_ss η) η) =
      DW y (A y) + DW y (F_fast (y + x_ss η) η - A y) := by
    rw [← map_add, add_sub_cancel]
  have hlyap : DW y (A y) = -(‖y‖ ^ 2) := by
    rw [hDW_apply y (A y), hJ_hurwitz.two_mul_lyapunovBilinForm_apply y]
  have hrem_bd : DW y (F_fast (y + x_ss η) η - A y) ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    have h1 : DW y (F_fast (y + x_ss η) η - A y) ≤
        ‖DW y‖ * ‖F_fast (y + x_ss η) η - A y‖ :=
      (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (DW y) (F_fast (y + x_ss η) η - A y))
    have h2 : ‖DW y‖ * ‖F_fast (y + x_ss η) η - A y‖ ≤ (b₃ * ‖y‖) * (δJ * ‖y‖) :=
      mul_le_mul (hDW_norm y) hmvt (norm_nonneg _) (by positivity)
    have h3 : b₃ * δJ ≤ 1 / 2 := by
      dsimp only [δJ]
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (b₃ + 1))]
      linarith
    have h4 : (b₃ * ‖y‖) * (δJ * ‖y‖) = (b₃ * δJ) * ‖y‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖y‖]
  linarith

end BoundaryLayerLyapunov

/-! ### 3. Local Composite-Lyapunov Singular Perturbation Stability (Khalil Lemma 11.4) -/

section LocalSingularPerturbation

/-- Explicit speed threshold for local composite-Lyapunov singular perturbation stability.
Depends only on `(α₁, β₁, α₂, b₃, L_xss, L_gred, L_gy)` and is independent of the quadratic
sandwich constants `(c₁, c₂)` of the reduced Lyapunov function `V_s`. -/
noncomputable def localSingPertThreshold (α₁ β₁ α₂ b₃ L_xss L_gred L_gy : ℝ) : ℝ :=
  let θ := β₁ ^ 2 / (α₁ * α₂) + 1
  let C_gred := b₃ * L_xss * L_gred
  let C_gy := b₃ * L_xss * L_gy
  min (α₂ / (4 * (C_gy + 1))) (min 1 (α₁ * α₂ / (4 * ((θ * C_gred) ^ 2 + 1))))

/-- Definitional unfolding of `ODE.localSingPertThreshold`. -/
theorem localSingPertThreshold_def (α₁ β₁ α₂ b₃ L_xss L_gred L_gy : ℝ) :
    localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy =
      min (α₂ / (4 * (b₃ * L_xss * L_gy + 1)))
        (min 1 (α₁ * α₂ /
          (4 * (((β₁ ^ 2 / (α₁ * α₂) + 1) * (b₃ * L_xss * L_gred)) ^ 2 + 1)))) := rfl

/-- Positivity of `ODE.localSingPertThreshold` under positive decay rates and nonnegative
coupling constants. -/
theorem localSingPertThreshold_pos {α₁ β₁ α₂ b₃ L_xss L_gred L_gy : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hb₃ : 0 ≤ b₃) (hLxss : 0 ≤ L_xss) (hLgy : 0 ≤ L_gy) :
    0 < localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy := by
  rw [localSingPertThreshold_def]
  have h1 : 0 < α₂ / (4 * (b₃ * L_xss * L_gy + 1)) := by positivity
  have h2 : 0 < α₁ * α₂ /
      (4 * (((β₁ ^ 2 / (α₁ * α₂) + 1) * (b₃ * L_xss * L_gred)) ^ 2 + 1)) := by positivity
  exact lt_min h1 (lt_min one_pos h2)

private lemma composite_quadratic_decay {α₁ β₁ α₂ b₃ L_xss L_gred L_gy ε a b : ℝ}
    (hα₁ : 0 < α₁) (_hβ₁ : 0 ≤ β₁) (hα₂ : 0 < α₂) (hb₃ : 0 ≤ b₃) (hLxss : 0 ≤ L_xss)
    (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy) (hε0 : 0 < ε)
    (hε : ε < localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    -α₁ * a ^ 2 + (β₁ + (β₁ ^ 2 / (α₁ * α₂) + 1) * (b₃ * L_xss * L_gred) * ε) * a * b -
        (β₁ ^ 2 / (α₁ * α₂) + 1) * (α₂ - (b₃ * L_xss * L_gy) * ε) * b ^ 2 ≤
      -(min (α₁ / 4) (α₂ / 2)) * (a ^ 2 + b ^ 2) := by
  let θ : ℝ := β₁ ^ 2 / (α₁ * α₂) + 1
  let C_gred : ℝ := b₃ * L_xss * L_gred
  let C_gy : ℝ := b₃ * L_xss * L_gy
  change -α₁ * a ^ 2 + (β₁ + θ * C_gred * ε) * a * b - θ * (α₂ - C_gy * ε) * b ^ 2 ≤
      -(min (α₁ / 4) (α₂ / 2)) * (a ^ 2 + b ^ 2)
  have hθ : 1 ≤ θ := by
    have hnonneg : 0 ≤ β₁ ^ 2 / (α₁ * α₂) := by positivity
    dsimp [θ]; linarith
  have hCgy : 0 ≤ C_gy := by positivity
  have hCgred : 0 ≤ C_gred := by positivity
  rw [localSingPertThreshold_def] at hε
  have hε_gy : ε ≤ α₂ / (4 * (C_gy + 1)) := (hε.trans_le (min_le_left _ _)).le
  have hε_one : ε ≤ 1 := (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε_gred : ε ≤ α₁ * α₂ / (4 * ((θ * C_gred) ^ 2 + 1)) :=
    (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hCgy_ε : C_gy * ε ≤ α₂ / 4 := by
    have hden : 0 < 4 * (C_gy + 1) := by positivity
    have h1 : ε * (4 * (C_gy + 1)) ≤ α₂ := (le_div_iff₀ hden).mp hε_gy
    nlinarith
  have hCgred_ε_sq : (θ * C_gred * ε) ^ 2 ≤ α₁ * α₂ / 4 := by
    have hden : 0 < 4 * ((θ * C_gred) ^ 2 + 1) := by positivity
    have h1 : ε * (4 * ((θ * C_gred) ^ 2 + 1)) ≤ α₁ * α₂ := (le_div_iff₀ hden).mp hε_gred
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    have h2 : (θ * C_gred * ε) ^ 2 = (θ * C_gred) ^ 2 * ε ^ 2 := by ring
    rw [h2]
    have h3 : (θ * C_gred) ^ 2 * ε ^ 2 ≤ (θ * C_gred) ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hεsq (sq_nonneg _)
    nlinarith
  have ham1 : β₁ * a * b ≤ (α₁ / 2) * a ^ 2 + (β₁ ^ 2 / (2 * α₁)) * b ^ 2 := by
    have hsq : 0 ≤ (α₁ * a - β₁ * b) ^ 2 := sq_nonneg _
    have hmul : 2 * α₁ * ((α₁ / 2) * a ^ 2 + (β₁ ^ 2 / (2 * α₁)) * b ^ 2 - β₁ * a * b) =
        (α₁ * a - β₁ * b) ^ 2 := by field_simp [hα₁.ne']; ring
    have hnonneg : 0 ≤ 2 * α₁ * ((α₁ / 2) * a ^ 2 + (β₁ ^ 2 / (2 * α₁)) * b ^ 2 - β₁ * a * b) := by
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (by positivity))
  have ham2 : (θ * C_gred * ε) * a * b ≤ (α₁ / 4) * a ^ 2 + (α₂ / 4) * b ^ 2 := by
    have hsq1 : 0 ≤ (α₁ * a - 2 * (θ * C_gred * ε) * b) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (α₁ * α₂ - 4 * (θ * C_gred * ε) ^ 2) * b ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg b)
    have hmul : 4 * α₁ * ((α₁ / 4) * a ^ 2 + (α₂ / 4) * b ^ 2 - (θ * C_gred * ε) * a * b) =
        (α₁ * a - 2 * (θ * C_gred * ε) * b) ^ 2 +
          (α₁ * α₂ - 4 * (θ * C_gred * ε) ^ 2) * b ^ 2 := by ring
    have hnonneg : 0 ≤ 4 * α₁ *
        ((α₁ / 4) * a ^ 2 + (α₂ / 4) * b ^ 2 - (θ * C_gred * ε) * a * b) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (by positivity))
  have hθ_low : β₁ ^ 2 / (2 * α₁) + (3 / 4 : ℝ) * α₂ ≤ θ * (α₂ - C_gy * ε) := by
    have h1 : (3 / 4 : ℝ) * θ * α₂ ≤ θ * (α₂ - C_gy * ε) := by nlinarith
    have h2 : (3 / 4 : ℝ) * θ * α₂ = (3 / 4 : ℝ) * (β₁ ^ 2 / α₁) + (3 / 4 : ℝ) * α₂ := by
      dsimp only [θ]; field_simp [hα₁.ne', hα₂.ne']
    have h3 : 0 ≤ β₁ ^ 2 / α₁ := by positivity
    have h4 : β₁ ^ 2 / (2 * α₁) ≤ (3 / 4 : ℝ) * (β₁ ^ 2 / α₁) := by
      rw [show β₁ ^ 2 / (2 * α₁) = (1 / 2 : ℝ) * (β₁ ^ 2 / α₁) by ring]
      linarith
    linarith
  have hmul_b : (β₁ ^ 2 / (2 * α₁) + (3 / 4 : ℝ) * α₂) * b ^ 2 ≤
      θ * (α₂ - C_gy * ε) * b ^ 2 := mul_le_mul_of_nonneg_right hθ_low (sq_nonneg b)
  have hmin1 : min (α₁ / 4) (α₂ / 2) * a ^ 2 ≤ (α₁ / 4) * a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg a)
  have hmin2 : min (α₁ / 4) (α₂ / 2) * b ^ 2 ≤ (α₂ / 2) * b ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg b)
  calc -α₁ * a ^ 2 + (β₁ + θ * C_gred * ε) * a * b - θ * (α₂ - C_gy * ε) * b ^ 2
      = -α₁ * a ^ 2 + β₁ * a * b + (θ * C_gred * ε) * a * b - θ * (α₂ - C_gy * ε) * b ^ 2 := by
          ring
    _ ≤ -α₁ * a ^ 2 + ((α₁ / 2) * a ^ 2 + (β₁ ^ 2 / (2 * α₁)) * b ^ 2) +
          ((α₁ / 4) * a ^ 2 + (α₂ / 4) * b ^ 2) -
          (β₁ ^ 2 / (2 * α₁) + (3 / 4 : ℝ) * α₂) * b ^ 2 := by linarith
    _ = -((α₁ / 4) * a ^ 2 + (α₂ / 2) * b ^ 2) := by ring
    _ ≤ -(min (α₁ / 4) (α₂ / 2) * a ^ 2 + min (α₁ / 4) (α₂ / 2) * b ^ 2) := by linarith
    _ = -(min (α₁ / 4) (α₂ / 2)) * (a ^ 2 + b ^ 2) := by ring

private lemma norm_sub_le_of_hasFDerivAt_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → E} {Dg : F → (F →L[ℝ] E)} {ηBar : F} {r L : ℝ} (_hL : 0 ≤ L)
    (hg : ∀ η ∈ Metric.ball ηBar r, HasFDerivAt g (Dg η) η ∧ ‖Dg η‖ ≤ L)
    {η : F} (hη : η ∈ Metric.ball ηBar r) :
    ‖g η - g ηBar‖ ≤ L * ‖η - ηBar‖ := by
  have hconv : Convex ℝ (Metric.ball ηBar r) := convex_ball ηBar r
  have hr : 0 < r := by
    have := Metric.mem_ball.mp hη
    exact (dist_nonneg).trans_lt this
  have hmem0 : ηBar ∈ Metric.ball ηBar r := Metric.mem_ball_self hr
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hg x hx).1.hasFDerivWithinAt) (fun x hx ↦ (hg x hx).2) hconv hmem0 hη

private lemma barrier_invariance_on_ball {F : Type*} [NormedAddCommGroup F]
    {η : ℝ → F} {ηBar : F} {r_η B μ : ℝ}
    (hr_η : 0 < r_η) (hB : 0 < B) (hμ : 0 < μ)
    (hη_cont : ContinuousOn η (Ici 0)) (hη0_lt : ‖η 0 - ηBar‖ < (3 / 4 : ℝ) * r_η)
    {u u' : ℝ → ℝ} (hu0 : u 0 ≤ B)
    (hu_cont_on : ∀ T ≥ 0, (∀ s ∈ Icc 0 T, η s ∈ Metric.ball ηBar r_η) →
      ContinuousOn u (Icc 0 T))
    (hu_deriv_on : ∀ s ∈ Ici (0 : ℝ), η s ∈ Metric.ball ηBar r_η →
      HasDerivWithinAt u (u' s) (Ici s) s)
    (hu_dec_on : ∀ s ∈ Ici (0 : ℝ), η s ∈ Metric.ball ηBar r_η → u s ≤ B → u' s ≤ -μ * u s)
    (hu_norm_half : ∀ s : ℝ, η s ∈ Metric.ball ηBar r_η → u s ≤ B → ‖η s - ηBar‖ ≤ r_η / 2) :
    ∀ t ≥ (0 : ℝ), η t ∈ Metric.ball ηBar r_η := by
  intro t ht
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc 0 t | (3 / 4 : ℝ) * r_η ≤ ‖η s - ηBar‖}
  have hS_closed : IsClosed S :=
    ((hη_cont.mono Icc_subset_Ici_self).sub continuousOn_const).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have ht_mem : t ∈ S := ⟨⟨ht, le_rfl⟩, by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot; linarith⟩
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ht_mem⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hless : ∀ s ∈ Ico 0 tstar, ‖η s - ηBar‖ < (3 / 4 : ℝ) * r_η := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
  have htstar_norm_le : ‖η tstar - ηBar‖ ≤ (3 / 4 : ℝ) * r_η := by
    have hcont : ContinuousWithinAt (fun s ↦ ‖η s - ηBar‖) (Ico 0 tstar) tstar :=
      (((hη_cont tstar hmem.1.1).sub continuousWithinAt_const).norm).mono (fun _ hs ↦ hs.1)
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hless s hs).le)
  have hall_Icc : ∀ s ∈ Icc 0 tstar, η s ∈ Metric.ball ηBar r_η := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    rcases hs.2.eq_or_lt with rfl | hlt
    · linarith
    · linarith [hless s ⟨hs.1, hlt⟩]
  let v : ℝ → ℝ := fun s ↦ if s ≤ tstar then u s else u tstar * Real.exp (-μ * (s - tstar))
  let v' : ℝ → ℝ := fun s ↦
    if s < tstar then u' s else -μ * (u tstar * Real.exp (-μ * (s - tstar)))
  have hv_cont : ContinuousOn v (Ici 0) := by
    have hv_right : ContinuousOn (fun s ↦ u tstar * Real.exp (-μ * (s - tstar))) (Ici tstar) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    have hpiece : ContinuousOn v (Icc 0 tstar ∪ Ici tstar) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
      · exact (hu_cont_on tstar htstar_pos.le hall_Icc).congr fun s hs ↦ by simp [v, hs.2]
      · refine hv_right.congr fun s hs ↦ ?_
        rcases (hs : tstar ≤ s).eq_or_lt with rfl | hgt
        · simp [v]
        · simp [v, not_le.mpr hgt]
    refine hpiece.mono fun s hs ↦ ?_
    rcases le_total s tstar with hle | hge
    · exact Or.inl ⟨hs, hle⟩
    · exact Or.inr hge
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici s) s := fun s hs ↦ by
    rcases lt_or_ge s tstar with hlt | hge
    · have hev : v =ᶠ[𝓝[Ici s] s] u := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr
        simp [v, le_of_lt hr]
      rw [show v' s = u' s by simp [v', hlt]]
      exact (hu_deriv_on s hs (hall_Icc s ⟨hs, hlt.le⟩)).congr_of_eventuallyEq hev
        (by simp [v, hlt.le])
    · have hexp_d : HasDerivAt (fun r ↦ u tstar * Real.exp (-μ * (r - tstar)))
          (-μ * (u tstar * Real.exp (-μ * (s - tstar)))) s := by
        have h1 : HasDerivAt (fun r ↦ Real.exp (-μ * (r - tstar)))
            (-μ * Real.exp (-μ * (s - tstar))) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).sub_const tstar).const_mul (-μ)).exp
        exact (h1.const_mul (u tstar)).congr_deriv (by ring)
      have hev : v =ᶠ[𝓝[Ici s] s] fun r ↦ u tstar * Real.exp (-μ * (r - tstar)) := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : s ≤ r)
        rcases (hge.trans hr).eq_or_lt with heq | hgt
        · simp [v, ← heq]
        · simp [v, not_le.mpr hgt]
      rw [show v' s = -μ * (u tstar * Real.exp (-μ * (s - tstar))) by simp [v', not_lt.mpr hge]]
      refine hexp_d.hasDerivWithinAt.congr_of_eventuallyEq hev ?_
      rcases hge.eq_or_lt with rfl | hgt
      · simp [v]
      · simp [v, not_le.mpr hgt]
  have hv_dec : ∀ s ∈ Ici (0 : ℝ), v s ≤ B → v' s ≤ -μ * v s := fun s hs hvs ↦ by
    rcases lt_or_ge s tstar with hlt | hge
    · simp only [v, hlt.le, ↓reduceIte] at hvs ⊢
      simp only [v', hlt, ↓reduceIte]
      exact hu_dec_on s hs (hall_Icc s ⟨hs, hlt.le⟩) hvs
    · simp only [v', not_lt.mpr hge, ↓reduceIte]
      rcases hge.eq_or_lt with rfl | hgt
      · simp [v]
      · simp [v, not_le.mpr hgt]
  have hv0 : v 0 ≤ B := by simpa [v, htstar_pos.le] using hu0
  have hvtstar := (le_of_hasDerivWithinAt_le_neg_below_barrier hμ hB hv_cont hv_deriv hv0 hv_dec
    htstar_pos.le).1
  simp only [v, le_rfl, ↓reduceIte] at hvtstar
  have hhalf := hu_norm_half tstar (hall_Icc tstar ⟨htstar_pos.le, le_rfl⟩) hvtstar
  linarith [hmem.2]

private lemma composite_norm_exp_bound
    {M_lo M_up μ lam L_xss at_ bt_ a0_ b0_ xt_d η0_d x0_d t : ℝ}
    (hM_lo : 0 < M_lo) (hM_up : 0 < M_up) (hLxss : 0 ≤ L_xss)
    (hlam : lam = μ / 2)
    (hut_lo : M_lo * (at_ ^ 2 + bt_ ^ 2) ≤ (M_up * (a0_ ^ 2 + b0_ ^ 2)) * Real.exp (-μ * t))
    (hat_nn : 0 ≤ at_) (hbt_nn : 0 ≤ bt_) (ha0_nn : 0 ≤ a0_) (hb0_nn : 0 ≤ b0_)
    (hx0_nn : 0 ≤ x0_d)
    (hxt_tri : xt_d ≤ bt_ + L_xss * at_)
    (hb0_tri : b0_ ≤ x0_d + L_xss * a0_)
    (hη0_eq : η0_d = a0_) :
    xt_d + at_ ≤ ((2 + L_xss) * Real.sqrt (2 * M_up / M_lo) * (1 + L_xss)) *
      Real.exp (-lam * t) * (x0_d + η0_d) := by
  have hsum_sq : (at_ + bt_) ^ 2 ≤ 2 * (at_ ^ 2 + bt_ ^ 2) := by
    have hdiff : 0 ≤ (at_ - bt_) ^ 2 := sq_nonneg _
    have hid : 2 * (at_ ^ 2 + bt_ ^ 2) - (at_ + bt_) ^ 2 = (at_ - bt_) ^ 2 := by ring
    linarith
  have hab0_sq : a0_ ^ 2 + b0_ ^ 2 ≤ (a0_ + b0_) ^ 2 := by
    have hprod : 0 ≤ 2 * a0_ * b0_ := mul_nonneg (mul_nonneg zero_le_two ha0_nn) hb0_nn
    have hid : (a0_ + b0_) ^ 2 = a0_ ^ 2 + b0_ ^ 2 + 2 * a0_ * b0_ := by ring
    linarith
  have hnorm_ab_sq : (at_ + bt_) ^ 2 ≤
      (2 * M_up / M_lo) * (a0_ + b0_) ^ 2 * Real.exp (-μ * t) := by
    have h1 : M_lo * (at_ ^ 2 + bt_ ^ 2) ≤ M_up * (a0_ + b0_) ^ 2 * Real.exp (-μ * t) :=
      hut_lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab0_sq hM_up.le)
        (Real.exp_pos _).le)
    have h2 : at_ ^ 2 + bt_ ^ 2 ≤ (M_up / M_lo) * (a0_ + b0_) ^ 2 * Real.exp (-μ * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hM_lo]
      linarith [h1]
    have h3 : 2 * (at_ ^ 2 + bt_ ^ 2) ≤
        (2 * M_up / M_lo) * (a0_ + b0_) ^ 2 * Real.exp (-μ * t) :=
      (mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring)
    exact hsum_sq.trans h3
  have hsq_exp : (Real.exp (-lam * t)) ^ 2 = Real.exp (-μ * t) := by
    rw [← Real.exp_natCast_mul]; congr 1; rw [hlam]; ring
  have hab_le : at_ + bt_ ≤ Real.sqrt (2 * M_up / M_lo) * Real.exp (-lam * t) * (a0_ + b0_) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hmul_eq : (Real.sqrt (2 * M_up / M_lo) * Real.exp (-lam * t) * (a0_ + b0_)) ^ 2 =
        (2 * M_up / M_lo) * (a0_ + b0_) ^ 2 * Real.exp (-μ * t) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsq_exp]
      ring
    exact hnorm_ab_sq.trans_eq hmul_eq.symm
  have hxt_le : xt_d + at_ ≤ (2 + L_xss) * (at_ + bt_) := by
    have hrest : 0 ≤ at_ + (1 + L_xss) * bt_ := by positivity
    linarith
  have hab0_le : a0_ + b0_ ≤ (1 + L_xss) * (x0_d + η0_d) := by
    have hrest : 0 ≤ L_xss * x0_d := mul_nonneg hLxss hx0_nn
    rw [hη0_eq]
    linarith
  calc xt_d + at_
      ≤ (2 + L_xss) * (at_ + bt_) := hxt_le
    _ ≤ (2 + L_xss) * (Real.sqrt (2 * M_up / M_lo) * Real.exp (-lam * t) * (a0_ + b0_)) :=
        mul_le_mul_of_nonneg_left hab_le (by positivity)
    _ ≤ (2 + L_xss) * (Real.sqrt (2 * M_up / M_lo) * Real.exp (-lam * t) *
          ((1 + L_xss) * (x0_d + η0_d))) := by gcongr
    _ = ((2 + L_xss) * Real.sqrt (2 * M_up / M_lo) * (1 + L_xss)) *
          Real.exp (-lam * t) * (x0_d + η0_d) := by ring

/-- **Local composite-Lyapunov singular perturbation stability (piecewise-smooth / right-derivative
quasi-steady-state form)**: extends Khalil Lemma 11.4 to locally Lipschitz quasi-steady-state maps
`x_ss` admitting right-derivatives along right-differentiable slow trajectories (covering piecewise
`C¹` actuator saturations even when the equilibrium lies on a saturation corner). -/
theorem exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_fast : E → F → E} {G_slow : E → F → F} {x_ss : F → E}
    {xBar : E} {ηBar : F} {r_y r_η : ℝ}
    {W : E → ℝ} {DW : E → (E →L[ℝ] ℝ)} {b₁ b₂ b₃ α₂ : ℝ}
    {V_s : F → ℝ} {DV_s : F → (F →L[ℝ] ℝ)} {c₁ c₂ α₁ β₁ : ℝ}
    {L_xss L_gred L_gy ε : ℝ}
    (hr_y : 0 < r_y) (hr_η : 0 < r_η)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 ≤ b₃) (hα₂ : 0 < α₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁)
    (hLxss : 0 ≤ L_xss) (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy)
    (hε0 : 0 < ε) (hε : ε < localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy)
    (hx_ss_eq : x_ss ηBar = xBar)
    (hx_ss_lip : ∀ ζ₁ ∈ Metric.ball ηBar r_η, ∀ ζ₂ ∈ Metric.ball ηBar r_η,
      ‖x_ss ζ₁ - x_ss ζ₂‖ ≤ L_xss * ‖ζ₁ - ζ₂‖)
    (hx_ss_rderiv : ∀ (η : ℝ → F) (s : ℝ) (v : F), η s ∈ Metric.ball ηBar r_η →
      HasDerivWithinAt η v (Set.Ici s) s →
      ∃ w : E, HasDerivWithinAt (fun τ ↦ x_ss (η τ)) w (Set.Ici s) s ∧ ‖w‖ ≤ L_xss * ‖v‖)
    (hW_bounds : ∀ y : E, b₁ * ‖y‖ ^ 2 ≤ W y ∧ W y ≤ b₂ * ‖y‖ ^ 2)
    (hW_deriv : ∀ y : E, HasFDerivAt W (DW y) y ∧ ‖DW y‖ ≤ b₃ * ‖y‖)
    (hW_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DW y (F_fast (y + x_ss η) η) ≤ -α₂ * ‖y‖ ^ 2)
    (hVs_bounds : ∀ η ∈ Metric.ball ηBar r_η,
      c₁ * ‖η - ηBar‖ ^ 2 ≤ V_s η ∧ V_s η ≤ c₂ * ‖η - ηBar‖ ^ 2)
    (hVs_deriv : ∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt V_s (DV_s η) η)
    (hVs_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DV_s η (G_slow (y + x_ss η) η) ≤ -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖)
    (hG_speed : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      ‖G_slow (y + x_ss η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖)) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
      ∀ (x : ℝ → E) (η : ℝ → F),
        ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) (η t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (G_slow (x t) (η t)) (Set.Ici 0) t) →
        ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖η t - ηBar‖ < r_η ∧ ‖x t - x_ss (η t)‖ < r_y ∧
          ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
            K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖) := by
  classical
  let θ : ℝ := β₁ ^ 2 / (α₁ * α₂) + 1
  have hθ_pos : 0 < θ := by positivity
  let c_dec : ℝ := min (α₁ / 4) (α₂ / 2)
  have hc_dec : 0 < c_dec := lt_min (by positivity) (by positivity)
  let M_up : ℝ := max c₂ (θ * b₂)
  have hM_up : 0 < M_up := lt_max_of_lt_left hc₂
  let M_lo : ℝ := min c₁ (θ * b₁)
  have hM_lo : 0 < M_lo := lt_min hc₁ (mul_pos hθ_pos hb₁)
  let μ : ℝ := c_dec / M_up
  have hμ : 0 < μ := div_pos hc_dec hM_up
  let lam : ℝ := μ / 2
  have hlam : 0 < lam := half_pos hμ
  let B : ℝ := min (c₁ * (r_η / 2) ^ 2) (θ * b₁ * (r_y / 2) ^ 2)
  have hB : 0 < B := lt_min (by positivity) (by positivity)
  let C_init : ℝ := c₂ + θ * b₂ * (1 + L_xss) ^ 2
  have hC_init : 0 < C_init := by positivity
  let δ : ℝ := min (r_η / 2) (Real.sqrt (B / C_init))
  have hδ : 0 < δ := lt_min (half_pos hr_η) (Real.sqrt_pos.mpr (div_pos hB hC_init))
  let C_conv : ℝ := (2 + L_xss) * Real.sqrt (2 * M_up / M_lo) * (1 + L_xss)
  let K : ℝ := max 1 C_conv
  refine ⟨δ, hδ, K, le_max_left _ _, lam, hlam,
    fun x η hx_cont hη_cont hx_deriv hη_deriv hx0 hη0 ↦ ?_⟩
  have hxss_lip : ∀ ζ ∈ Metric.ball ηBar r_η, ‖x_ss ζ - xBar‖ ≤ L_xss * ‖ζ - ηBar‖ := fun ζ hζ ↦ by
    simpa only [hx_ss_eq] using hx_ss_lip ζ hζ ηBar (Metric.mem_ball_self hr_η)
  have hxss_contOn : ContinuousOn x_ss (Metric.ball ηBar r_η) := by
    have hlipWith : LipschitzOnWith L_xss.toNNReal x_ss (Metric.ball ηBar r_η) := by
      refine LipschitzOnWith.of_dist_le_mul fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLxss]
      exact hx_ss_lip ζ₁ hζ₁ ζ₂ hζ₂
    exact hlipWith.continuousOn
  have hη0_ball : η 0 ∈ Metric.ball ηBar r_η := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hη0.trans_le ((min_le_left _ _).trans (half_lt_self hr_η).le)
  have hu0_le_B : V_s (η 0) + θ * W (x 0 - x_ss (η 0)) ≤ B := by
    have hVs0 : V_s (η 0) ≤ c₂ * ‖η 0 - ηBar‖ ^ 2 := (hVs_bounds (η 0) hη0_ball).2
    have hy0_le : ‖x 0 - x_ss (η 0)‖ ≤ (1 + L_xss) * δ := by
      have htri : ‖x 0 - x_ss (η 0)‖ ≤ ‖x 0 - xBar‖ + ‖x_ss (η 0) - xBar‖ := by
        rw [show x 0 - x_ss (η 0) = (x 0 - xBar) - (x_ss (η 0) - xBar) by abel]
        exact norm_sub_le _ _
      have hlip0 := hxss_lip (η 0) hη0_ball
      nlinarith
    have hW0 : W (x 0 - x_ss (η 0)) ≤ b₂ * ((1 + L_xss) * δ) ^ 2 :=
      (hW_bounds _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hy0_le 2) hb₂.le)
    have hδsq : δ ^ 2 ≤ B / C_init := by
      have h1 := pow_le_pow_left₀ hδ.le (min_le_right (r_η / 2) (Real.sqrt (B / C_init))) 2
      rwa [Real.sq_sqrt (div_pos hB hC_init).le] at h1
    have hη0sq : ‖η 0 - ηBar‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hη0.le 2
    have hVs0' : V_s (η 0) ≤ c₂ * δ ^ 2 :=
      hVs0.trans (mul_le_mul_of_nonneg_left hη0sq hc₂.le)
    have hW0' : θ * W (x 0 - x_ss (η 0)) ≤ θ * (b₂ * ((1 + L_xss) * δ) ^ 2) :=
      mul_le_mul_of_nonneg_left hW0 hθ_pos.le
    calc V_s (η 0) + θ * W (x 0 - x_ss (η 0))
        ≤ c₂ * δ ^ 2 + θ * (b₂ * ((1 + L_xss) * δ) ^ 2) := add_le_add hVs0' hW0'
      _ = C_init * δ ^ 2 := by dsimp [C_init]; ring
      _ ≤ C_init * (B / C_init) := mul_le_mul_of_nonneg_left hδsq hC_init.le
      _ = B := mul_div_cancel₀ B hC_init.ne'
  have hxss_ex : ∀ s : ℝ, ∃ w : E,
      (s ∈ Set.Ici (0 : ℝ) → η s ∈ Metric.ball ηBar r_η →
        HasDerivWithinAt (fun τ ↦ x_ss (η τ)) w (Set.Ici s) s) ∧
      (s ∈ Set.Ici (0 : ℝ) → η s ∈ Metric.ball ηBar r_η →
        ‖w‖ ≤ L_xss * ‖G_slow (x s) (η s)‖) := fun s ↦ by
    by_cases hcond : s ∈ Set.Ici (0 : ℝ) ∧ η s ∈ Metric.ball ηBar r_η
    · obtain ⟨w, hw_d, hw_n⟩ := hx_ss_rderiv η s (G_slow (x s) (η s)) hcond.2
        ((hη_deriv s hcond.1).mono (Ici_subset_Ici.mpr hcond.1))
      exact ⟨w, fun _ _ ↦ hw_d, fun _ _ ↦ hw_n⟩
    · exact ⟨0, fun hs hηs ↦ (hcond ⟨hs, hηs⟩).elim, fun hs hηs ↦ (hcond ⟨hs, hηs⟩).elim⟩
  choose wx hwx_deriv hwx_norm using hxss_ex
  let u : ℝ → ℝ := fun s ↦ V_s (η s) + θ * W (x s - x_ss (η s))
  let u' : ℝ → ℝ := fun s ↦
    DV_s (η s) (G_slow (x s) (η s)) +
      θ * DW (x s - x_ss (η s)) (F_fast (x s) (η s) - wx s)
  have hu_below : ∀ (s : ℝ), η s ∈ Metric.ball ηBar r_η → u s ≤ B →
      ‖η s - ηBar‖ ≤ r_η / 2 ∧ ‖x s - x_ss (η s)‖ ≤ r_y / 2 := fun s hηs hus ↦ by
    have hVs_lo : c₁ * ‖η s - ηBar‖ ^ 2 ≤ V_s (η s) := (hVs_bounds (η s) hηs).1
    have hW_lo : b₁ * ‖x s - x_ss (η s)‖ ^ 2 ≤ W (x s - x_ss (η s)) := (hW_bounds _).1
    have hW_nn : 0 ≤ W (x s - x_ss (η s)) :=
      (by positivity : 0 ≤ b₁ * ‖x s - x_ss (η s)‖ ^ 2).trans hW_lo
    have hVs_nn : 0 ≤ V_s (η s) := (by positivity : 0 ≤ c₁ * ‖η s - ηBar‖ ^ 2).trans hVs_lo
    have h1 : c₁ * ‖η s - ηBar‖ ^ 2 ≤ c₁ * (r_η / 2) ^ 2 := by
      have hVs_le_u : V_s (η s) ≤ u s := le_add_of_nonneg_right (mul_nonneg hθ_pos.le hW_nn)
      exact (hVs_lo.trans (hVs_le_u.trans hus)).trans (min_le_left _ _)
    have h2 : (θ * b₁) * ‖x s - x_ss (η s)‖ ^ 2 ≤ (θ * b₁) * (r_y / 2) ^ 2 := by
      have hW_le_u : θ * W (x s - x_ss (η s)) ≤ u s := le_add_of_nonneg_left hVs_nn
      have hW_le_B : θ * W (x s - x_ss (η s)) ≤ (θ * b₁) * (r_y / 2) ^ 2 :=
        (hW_le_u.trans hus).trans (min_le_right _ _)
      have hmul : θ * (b₁ * ‖x s - x_ss (η s)‖ ^ 2) ≤ θ * W (x s - x_ss (η s)) :=
        mul_le_mul_of_nonneg_left hW_lo hθ_pos.le
      linarith
    exact ⟨le_of_sq_le_sq (le_of_mul_le_mul_left h1 hc₁) (by positivity),
      le_of_sq_le_sq (le_of_mul_le_mul_left h2 (mul_pos hθ_pos hb₁)) (by positivity)⟩
  have hu_deriv_at : ∀ s ∈ Set.Ici (0 : ℝ), η s ∈ Metric.ball ηBar r_η →
      HasDerivWithinAt u (u' s) (Set.Ici s) s := fun s hs hηs ↦ by
    have hxs_d : HasDerivWithinAt x (F_fast (x s) (η s)) (Set.Ici s) s :=
      (hx_deriv s hs).mono (Ici_subset_Ici.mpr hs)
    have hηs_d : HasDerivWithinAt η (G_slow (x s) (η s)) (Set.Ici s) s :=
      (hη_deriv s hs).mono (Ici_subset_Ici.mpr hs)
    have hVs_d : HasDerivWithinAt (fun τ ↦ V_s (η τ)) (DV_s (η s) (G_slow (x s) (η s)))
        (Set.Ici s) s :=
      (hVs_deriv (η s) hηs).comp_hasDerivWithinAt s hηs_d
    have hxss_d : HasDerivWithinAt (fun τ ↦ x_ss (η τ)) (wx s) (Set.Ici s) s :=
      hwx_deriv s hs hηs
    have hW_d : HasDerivWithinAt (fun τ ↦ W (x τ - x_ss (η τ)))
        (DW (x s - x_ss (η s)) (F_fast (x s) (η s) - wx s))
        (Set.Ici s) s :=
      (hW_deriv (x s - x_ss (η s))).1.comp_hasDerivWithinAt s (hxs_d.sub hxss_d)
    exact hVs_d.add (hW_d.const_mul θ)
  have hu_dec_at : ∀ s ∈ Set.Ici (0 : ℝ), η s ∈ Metric.ball ηBar r_η → u s ≤ B →
      u' s ≤ -μ * u s := fun s hs hηs hus ↦ by
    obtain ⟨hη_half, hy_half⟩ := hu_below s hηs hus
    have hη_lt : ‖η s - ηBar‖ < r_η := hη_half.trans_lt (half_lt_self hr_η)
    have hy_lt : ‖x s - x_ss (η s)‖ < r_y := hy_half.trans_lt (half_lt_self hr_y)
    set a : ℝ := ‖η s - ηBar‖
    set y : E := x s - x_ss (η s)
    set b : ℝ := ‖y‖
    have hx_eq : y + x_ss (η s) = x s := sub_add_cancel _ _
    have hVs_d := hVs_decay y (η s) hy_lt hη_lt
    have hW_d := hW_decay y (η s) hy_lt hη_lt
    have hG_bd := hG_speed y (η s) hy_lt hη_lt
    rw [hx_eq] at hVs_d hW_d hG_bd
    have hcross : -(DW y (wx s)) ≤ b₃ * L_xss * ε * (L_gred * a * b + L_gy * b ^ 2) := by
      have h1 : -(DW y (wx s)) ≤ ‖DW y‖ * ‖wx s‖ :=
        (neg_le_abs _).trans (by
          simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (DW y) (wx s))
      have h2 : ‖wx s‖ ≤ L_xss * ‖G_slow (x s) (η s)‖ := hwx_norm s hs hηs
      have h3 : ‖DW y‖ * ‖wx s‖ ≤
          (b₃ * b) * (L_xss * (ε * (L_gred * a + L_gy * b))) := by
        refine mul_le_mul (hW_deriv y).2
          (h2.trans (mul_le_mul_of_nonneg_left hG_bd hLxss)) (norm_nonneg _) (by positivity)
      calc -(DW y (wx s))
          ≤ (b₃ * b) * (L_xss * (ε * (L_gred * a + L_gy * b))) := h1.trans h3
        _ = b₃ * L_xss * ε * (L_gred * a * b + L_gy * b ^ 2) := by ring
    have hu'_eq : u' s = DV_s (η s) (G_slow (x s) (η s)) +
        θ * DW y (F_fast (x s) (η s)) + θ * (-(DW y (wx s))) := by
      dsimp only [u', y]
      rw [map_sub]
      ring
    have hquad := composite_quadratic_decay hα₁ hβ₁ hα₂ hb₃ hLxss hLgred hLgy hε0 hε
      (norm_nonneg _) (norm_nonneg _) (a := a) (b := b)
    have hu'_le_ab : u' s ≤ -c_dec * (a ^ 2 + b ^ 2) := by
      have h1 : u' s ≤ -α₁ * a ^ 2 + (β₁ + θ * (b₃ * L_xss * L_gred) * ε) * a * b -
          θ * (α₂ - (b₃ * L_xss * L_gy) * ε) * b ^ 2 := by
        rw [hu'_eq]
        have h2 := mul_le_mul_of_nonneg_left hW_d hθ_pos.le
        have h3 := mul_le_mul_of_nonneg_left hcross hθ_pos.le
        linarith
      exact h1.trans (by simpa [c_dec, θ] using hquad)
    have hu_le_M : u s ≤ M_up * (a ^ 2 + b ^ 2) := by
      have h1 : V_s (η s) ≤ c₂ * a ^ 2 := (hVs_bounds (η s) hηs).2
      have h2 : W y ≤ b₂ * b ^ 2 := (hW_bounds y).2
      have hc2_le : c₂ ≤ M_up := le_max_left _ _
      have hθb2_le : θ * b₂ ≤ M_up := le_max_right _ _
      have h1' : c₂ * a ^ 2 ≤ M_up * a ^ 2 := mul_le_mul_of_nonneg_right hc2_le (sq_nonneg a)
      have h2' : θ * (b₂ * b ^ 2) ≤ M_up * b ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hθb2_le (sq_nonneg b)
      have hW_mul : θ * W y ≤ θ * (b₂ * b ^ 2) := mul_le_mul_of_nonneg_left h2 hθ_pos.le
      change V_s (η s) + θ * W y ≤ M_up * (a ^ 2 + b ^ 2)
      linarith
    have hdiv : u s / M_up ≤ a ^ 2 + b ^ 2 := (div_le_iff₀ hM_up).mpr (by linarith)
    calc u' s ≤ -c_dec * (a ^ 2 + b ^ 2) := hu'_le_ab
      _ ≤ -c_dec * (u s / M_up) := mul_le_mul_of_nonpos_left hdiv (by linarith)
      _ = -μ * u s := by dsimp [μ]; ring
  have hW_cont_glob : Continuous W :=
    continuous_iff_continuousAt.mpr fun y ↦ (hW_deriv y).1.continuousAt
  have hu_cont_on_Icc : ∀ T ≥ 0, (∀ s ∈ Icc 0 T, η s ∈ Metric.ball ηBar r_η) →
      ContinuousOn u (Icc 0 T) := by
    intro T _ hball
    have hη_Icc : ContinuousOn η (Icc 0 T) := hη_cont.mono (fun _ hr ↦ hr.1)
    have hx_Icc : ContinuousOn x (Icc 0 T) := hx_cont.mono (fun _ hr ↦ hr.1)
    have hVs_c : ContinuousOn (fun s ↦ V_s (η s)) (Icc 0 T) := fun s hs ↦
      (hVs_deriv (η s) (hball s hs)).continuousAt.comp_continuousWithinAt (hη_Icc s hs)
    have hxss_c : ContinuousOn (fun s ↦ x_ss (η s)) (Icc 0 T) :=
      hxss_contOn.comp hη_Icc hball
    have hW_c : ContinuousOn (fun s ↦ W (x s - x_ss (η s))) (Icc 0 T) :=
      hW_cont_glob.comp_continuousOn (hx_Icc.sub hxss_c)
    exact hVs_c.add (continuousOn_const.mul hW_c)
  have hη0_lt : ‖η 0 - ηBar‖ < (3 / 4 : ℝ) * r_η := by
    have h1 : δ ≤ r_η / 2 := min_le_left _ _
    linarith
  have hη_all_ball : ∀ t ≥ (0 : ℝ), η t ∈ Metric.ball ηBar r_η :=
    barrier_invariance_on_ball hr_η hB hμ hη_cont hη0_lt hu0_le_B hu_cont_on_Icc
      hu_deriv_at hu_dec_at (fun s hηs hus ↦ (hu_below s hηs hus).1)
  have hu_cont : ContinuousOn u (Ici 0) := by
    have hVs_c : ContinuousOn (fun s ↦ V_s (η s)) (Ici 0) := fun s hs ↦
      (hVs_deriv (η s) (hη_all_ball s hs)).continuousAt.comp_continuousWithinAt (hη_cont s hs)
    have hxss_c : ContinuousOn (fun s ↦ x_ss (η s)) (Ici 0) :=
      hxss_contOn.comp hη_cont hη_all_ball
    have hW_c : ContinuousOn (fun s ↦ W (x s - x_ss (η s))) (Ici 0) :=
      hW_cont_glob.comp_continuousOn (hx_cont.sub hxss_c)
    exact hVs_c.add (continuousOn_const.mul hW_c)
  intro t ht
  obtain ⟨hut_bar, hut_exp⟩ := le_of_hasDerivWithinAt_le_neg_below_barrier hμ hB hu_cont
    (fun s hs ↦ hu_deriv_at s hs (hη_all_ball s hs)) hu0_le_B
    (fun s hs hus ↦ hu_dec_at s hs (hη_all_ball s hs) hus) ht
  rw [sub_zero] at hut_exp
  obtain ⟨hηt_half, hyt_half⟩ := hu_below t (hη_all_ball t ht) hut_bar
  refine ⟨hηt_half.trans_lt (half_lt_self hr_η), hyt_half.trans_lt (half_lt_self hr_y), ?_⟩
  have hut_lo : M_lo * (‖η t - ηBar‖ ^ 2 + ‖x t - x_ss (η t)‖ ^ 2) ≤ u t := by
    have h1 := (hVs_bounds (η t) (hη_all_ball t ht)).1
    have h2 := (hW_bounds (x t - x_ss (η t))).1
    have hm1 : M_lo ≤ c₁ := min_le_left _ _
    have hm2 : M_lo ≤ θ * b₁ := min_le_right _ _
    have h1' : M_lo * ‖η t - ηBar‖ ^ 2 ≤ c₁ * ‖η t - ηBar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have h2' : M_lo * ‖x t - x_ss (η t)‖ ^ 2 ≤ θ * (b₁ * ‖x t - x_ss (η t)‖ ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have hW_mul : θ * (b₁ * ‖x t - x_ss (η t)‖ ^ 2) ≤ θ * W (x t - x_ss (η t)) :=
      mul_le_mul_of_nonneg_left h2 hθ_pos.le
    change M_lo * (‖η t - ηBar‖ ^ 2 + ‖x t - x_ss (η t)‖ ^ 2) ≤
      V_s (η t) + θ * W (x t - x_ss (η t))
    linarith
  have hu0_up : u 0 ≤ M_up * (‖η 0 - ηBar‖ ^ 2 + ‖x 0 - x_ss (η 0)‖ ^ 2) := by
    have h1 := (hVs_bounds (η 0) hη0_ball).2
    have h2 := (hW_bounds (x 0 - x_ss (η 0))).2
    have hm1 : c₂ ≤ M_up := le_max_left _ _
    have hm2 : θ * b₂ ≤ M_up := le_max_right _ _
    have h1' : c₂ * ‖η 0 - ηBar‖ ^ 2 ≤ M_up * ‖η 0 - ηBar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have h2' : θ * (b₂ * ‖x 0 - x_ss (η 0)‖ ^ 2) ≤ M_up * ‖x 0 - x_ss (η 0)‖ ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have hW_mul : θ * W (x 0 - x_ss (η 0)) ≤ θ * (b₂ * ‖x 0 - x_ss (η 0)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hθ_pos.le
    change V_s (η 0) + θ * W (x 0 - x_ss (η 0)) ≤
      M_up * (‖η 0 - ηBar‖ ^ 2 + ‖x 0 - x_ss (η 0)‖ ^ 2)
    linarith
  have hlo_up : M_lo * (‖η t - ηBar‖ ^ 2 + ‖x t - x_ss (η t)‖ ^ 2) ≤
      M_up * (‖η 0 - ηBar‖ ^ 2 + ‖x 0 - x_ss (η 0)‖ ^ 2) * Real.exp (-μ * t) :=
    hut_lo.trans (hut_exp.trans (mul_le_mul_of_nonneg_right hu0_up (Real.exp_pos _).le))
  have hxt_tri : ‖x t - xBar‖ ≤ ‖x t - x_ss (η t)‖ + L_xss * ‖η t - ηBar‖ := by
    have h1 : ‖x t - xBar‖ ≤ ‖x t - x_ss (η t)‖ + ‖x_ss (η t) - xBar‖ := by
      rw [show x t - xBar = (x t - x_ss (η t)) + (x_ss (η t) - xBar) by abel]
      exact norm_add_le _ _
    exact h1.trans (add_le_add le_rfl (hxss_lip (η t) (hη_all_ball t ht)))
  have hb0_tri : ‖x 0 - x_ss (η 0)‖ ≤ ‖x 0 - xBar‖ + L_xss * ‖η 0 - ηBar‖ := by
    have h1 : ‖x 0 - x_ss (η 0)‖ ≤ ‖x 0 - xBar‖ + ‖x_ss (η 0) - xBar‖ := by
      rw [show x 0 - x_ss (η 0) = (x 0 - xBar) - (x_ss (η 0) - xBar) by abel]
      exact norm_sub_le _ _
    exact h1.trans (add_le_add le_rfl (hxss_lip (η 0) hη0_ball))
  have hmain := composite_norm_exp_bound hM_lo hM_up hLxss rfl hlo_up (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hxt_tri hb0_tri rfl
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C_conv) (Real.exp_pos _).le) (by positivity))

/-- **Local composite-Lyapunov singular perturbation stability (Khalil Lemma 11.4,
heterogeneous-speed form)**: given a boundary-layer Lyapunov function `W` and a reduced Lyapunov
function `V_s` on `‖y‖ < r_y`, `‖η - ηBar‖ < r_η`, together with a `C¹` quasi-steady-state map
`x_ss` with derivative bound `L_xss` and a slow field `G_slow` obeying the speed bound
`‖G_slow (y + x_ss η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖)` for
`0 < ε < localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy`, there exist `δ > 0`, `K ≥ 1`, and
`λ > 0` such that every forward solution `(x, η)` starting within `δ` of `(xBar, ηBar)` remains in
the region `‖η t - ηBar‖ < r_η`, `‖x t - x_ss (η t)‖ < r_y` and decays exponentially to
`(xBar, ηBar)`. Crucially, the threshold `localSingPertThreshold` is independent of `(c₁, c₂)`. -/
theorem exists_threshold_localExpDecay_twoTimescale_of_lyapunov
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_fast : E → F → E} {G_slow : E → F → F} {x_ss : F → E} {Dx_ss : F → (F →L[ℝ] E)}
    {xBar : E} {ηBar : F} {r_y r_η : ℝ}
    {W : E → ℝ} {DW : E → (E →L[ℝ] ℝ)} {b₁ b₂ b₃ α₂ : ℝ}
    {V_s : F → ℝ} {DV_s : F → (F →L[ℝ] ℝ)} {c₁ c₂ α₁ β₁ : ℝ}
    {L_xss L_gred L_gy ε : ℝ}
    (hr_y : 0 < r_y) (hr_η : 0 < r_η)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 ≤ b₃) (hα₂ : 0 < α₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁)
    (hLxss : 0 ≤ L_xss) (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy)
    (hε0 : 0 < ε) (hε : ε < localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy)
    (hx_ss_eq : x_ss ηBar = xBar)
    (hx_ss_deriv : ∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt x_ss (Dx_ss η) η ∧ ‖Dx_ss η‖ ≤ L_xss)
    (hW_bounds : ∀ y : E, b₁ * ‖y‖ ^ 2 ≤ W y ∧ W y ≤ b₂ * ‖y‖ ^ 2)
    (hW_deriv : ∀ y : E, HasFDerivAt W (DW y) y ∧ ‖DW y‖ ≤ b₃ * ‖y‖)
    (hW_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DW y (F_fast (y + x_ss η) η) ≤ -α₂ * ‖y‖ ^ 2)
    (hVs_bounds : ∀ η ∈ Metric.ball ηBar r_η,
      c₁ * ‖η - ηBar‖ ^ 2 ≤ V_s η ∧ V_s η ≤ c₂ * ‖η - ηBar‖ ^ 2)
    (hVs_deriv : ∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt V_s (DV_s η) η)
    (hVs_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DV_s η (G_slow (y + x_ss η) η) ≤ -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖)
    (hG_speed : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      ‖G_slow (y + x_ss η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖)) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
      ∀ (x : ℝ → E) (η : ℝ → F),
        ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) (η t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (G_slow (x t) (η t)) (Set.Ici 0) t) →
        ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖η t - ηBar‖ < r_η ∧ ‖x t - x_ss (η t)‖ < r_y ∧
          ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
            K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖) :=
  exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv hr_y hr_η hb₁ hb₂ hb₃ hα₂
    hc₁ hc₂ hα₁ hβ₁ hLxss hLgred hLgy hε0 hε hx_ss_eq
    (fun _ hζ₁ _ hζ₂ ↦ Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hx_ss_deriv z hz).1.hasFDerivWithinAt) (fun z hz ↦ (hx_ss_deriv z hz).2)
      (convex_ball ηBar r_η) hζ₂ hζ₁)
    (fun η s v hηs hηd ↦ ⟨Dx_ss (η s) v,
      (hx_ss_deriv (η s) hηs).1.comp_hasDerivWithinAt s hηd,
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hx_ss_deriv (η s) hηs).2 (norm_nonneg v))⟩)
    hW_bounds hW_deriv hW_decay hVs_bounds hVs_deriv hVs_decay hG_speed

/-- **Fast-decay driven two-timescale singular perturbation stability (piecewise-smooth /
right-derivative quasi-steady-state form)**: combines `ODE.isHurwitzStable_of_localExpDecay`,
`ODE.exists_boundaryLayer_lyapunov_of_isHurwitzStable`, and
`ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv`. -/
theorem exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay_rightDeriv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_fast : E → F → E} {x_ss : F → E}
    {xBar : E} {ηBar : F} {J : E → F → (E →L[ℝ] E)}
    {r_ss L_xss α₁ β₁ L_gred L_gy : ℝ}
    (hr_ss : 0 < r_ss) (hLxss : 0 ≤ L_xss)
    (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁) (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy)
    (hx_ss_eq : x_ss ηBar = xBar)
    (hx_ss_lip : ∀ ζ₁ ∈ Metric.ball ηBar r_ss, ∀ ζ₂ ∈ Metric.ball ηBar r_ss,
      ‖x_ss ζ₁ - x_ss ζ₂‖ ≤ L_xss * ‖ζ₁ - ζ₂‖)
    (hx_ss_rderiv : ∀ (η : ℝ → F) (s : ℝ) (v : F), η s ∈ Metric.ball ηBar r_ss →
      HasDerivWithinAt η v (Set.Ici s) s →
      ∃ w : E, HasDerivWithinAt (fun τ ↦ x_ss (η τ)) w (Set.Ici s) s ∧ ‖w‖ ≤ L_xss * ‖v‖)
    (hF_zero : ∀ᶠ η in 𝓝 ηBar, F_fast (x_ss η) η = 0)
    (hF_deriv : ∀ᶠ p : E × F in 𝓝 (xBar, ηBar), HasFDerivAt (fun x ↦ F_fast x p.2) (J p.1 p.2) p.1)
    (hJ_cont : ContinuousAt (fun p : E × F ↦ J p.1 p.2) (xBar, ηBar))
    (hfast_dec : ∃ r > (0 : ℝ), ∃ M ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ y ∈ Metric.ball xBar r, ∃ x : ℝ → E,
        ContinuousOn x (Set.Ici 0) ∧ x 0 = y ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) ηBar) (Set.Ici 0) t) ∧
        ∀ t ≥ (0 : ℝ), ‖x t - xBar‖ ≤ M * Real.exp (-γ * t) * ‖y - xBar‖) :
    ∃ (r_y r_η εStar : ℝ), 0 < r_y ∧ 0 < r_η ∧ 0 < εStar ∧
      ∀ (G_slow : E → F → F) (V_s : F → ℝ) (DV_s : F → (F →L[ℝ] ℝ)) (c₁ c₂ ε : ℝ),
        0 < c₁ → 0 < c₂ → 0 < ε → ε < εStar →
        (∀ η ∈ Metric.ball ηBar r_η,
          c₁ * ‖η - ηBar‖ ^ 2 ≤ V_s η ∧ V_s η ≤ c₂ * ‖η - ηBar‖ ^ 2) →
        (∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt V_s (DV_s η) η) →
        (∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
          DV_s η (G_slow (y + x_ss η) η) ≤ -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖) →
        (∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
          ‖G_slow (y + x_ss η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖)) →
        ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          ∀ (x : ℝ → E) (η : ℝ → F),
            ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) (η t)) (Set.Ici 0) t) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (G_slow (x t) (η t)) (Set.Ici 0) t) →
            ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
            ∀ t ≥ (0 : ℝ),
              ‖η t - ηBar‖ < r_η ∧ ‖x t - x_ss (η t)‖ < r_y ∧
              ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
                K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖) := by
  have hF_eq0 : F_fast xBar ηBar = 0 := by
    rw [← hx_ss_eq]; exact hF_zero.self_of_nhds
  have hF_d0 : HasFDerivAt (fun x ↦ F_fast x ηBar) (J xBar ηBar) xBar := hF_deriv.self_of_nhds
  have hJ_hurwitz : (J xBar ηBar).IsHurwitzStable :=
    isHurwitzStable_of_localExpDecay hF_eq0 hF_d0 hfast_dec
  have hx_ss_cont : ContinuousAt x_ss ηBar := by
    have hlipWith : LipschitzOnWith L_xss.toNNReal x_ss (Metric.ball ηBar r_ss) := by
      refine LipschitzOnWith.of_dist_le_mul fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLxss]
      exact hx_ss_lip ζ₁ hζ₁ ζ₂ hζ₂
    exact hlipWith.continuousOn.continuousAt (Metric.ball_mem_nhds ηBar hr_ss)
  obtain ⟨r_y, r_η0, b₁, b₂, b₃, α₂, W, DW, hr_y, hr_η0, hb₁, hb₂, hb₃, hα₂,
    hW_bounds, hW_deriv, hW_decay⟩ :=
    exists_boundaryLayer_lyapunov_of_isHurwitzStable hx_ss_eq hx_ss_cont hF_zero hF_deriv
      hJ_cont hJ_hurwitz
  let r_η : ℝ := min r_η0 r_ss
  have hr_η : 0 < r_η := lt_min hr_η0 hr_ss
  let εStar : ℝ := localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy
  have hεStar : 0 < εStar := localSingPertThreshold_pos hα₁ hα₂ hb₃ hLxss hLgy
  refine ⟨r_y, r_η, εStar, hr_y, hr_η, hεStar,
    fun G_slow V_s DV_s c₁ c₂ ε hc₁ hc₂ hε0 hε hVs_b hVs_d hVs_dec hG_spd ↦ ?_⟩
  exact exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv hr_y hr_η hb₁ hb₂ hb₃
    hα₂ hc₁ hc₂ hα₁ hβ₁ hLxss hLgred hLgy hε0 hε hx_ss_eq
    (fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ hx_ss_lip ζ₁ (Metric.ball_subset_ball (min_le_right _ _) hζ₁) ζ₂
      (Metric.ball_subset_ball (min_le_right _ _) hζ₂))
    (fun η s v hηs hηd ↦ hx_ss_rderiv η s v (Metric.ball_subset_ball (min_le_right _ _) hηs) hηd)
    hW_bounds hW_deriv
    (fun y η hy hη ↦ hW_decay y η hy (hη.trans_le (min_le_left _ _)))
    hVs_b hVs_d hVs_dec hG_spd

/-- **Fast-decay driven two-timescale singular perturbation stability**: combines the converse
Hurwitz theorem (`ODE.isHurwitzStable_of_localExpDecay`), the frozen-Jacobian boundary-layer
Lyapunov construction (`ODE.exists_boundaryLayer_lyapunov_of_isHurwitzStable`), and the composite
Lyapunov theorem (`ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov`) to produce a
threshold `εStar > 0` independent of the reduced Lyapunov sandwich constants `(c₁, c₂)`. -/
theorem exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_fast : E → F → E} {x_ss : F → E} {Dx_ss : F → (F →L[ℝ] E)}
    {xBar : E} {ηBar : F} {J : E → F → (E →L[ℝ] E)}
    {r_ss L_xss α₁ β₁ L_gred L_gy : ℝ}
    (hr_ss : 0 < r_ss) (hLxss : 0 ≤ L_xss)
    (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁) (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy)
    (hx_ss_eq : x_ss ηBar = xBar)
    (hx_ss_deriv : ∀ η ∈ Metric.ball ηBar r_ss, HasFDerivAt x_ss (Dx_ss η) η ∧ ‖Dx_ss η‖ ≤ L_xss)
    (hF_zero : ∀ᶠ η in 𝓝 ηBar, F_fast (x_ss η) η = 0)
    (hF_deriv : ∀ᶠ p : E × F in 𝓝 (xBar, ηBar), HasFDerivAt (fun x ↦ F_fast x p.2) (J p.1 p.2) p.1)
    (hJ_cont : ContinuousAt (fun p : E × F ↦ J p.1 p.2) (xBar, ηBar))
    (hfast_dec : ∃ r > (0 : ℝ), ∃ M ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ y ∈ Metric.ball xBar r, ∃ x : ℝ → E,
        ContinuousOn x (Set.Ici 0) ∧ x 0 = y ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) ηBar) (Set.Ici 0) t) ∧
        ∀ t ≥ (0 : ℝ), ‖x t - xBar‖ ≤ M * Real.exp (-γ * t) * ‖y - xBar‖) :
    ∃ (r_y r_η εStar : ℝ), 0 < r_y ∧ 0 < r_η ∧ 0 < εStar ∧
      ∀ (G_slow : E → F → F) (V_s : F → ℝ) (DV_s : F → (F →L[ℝ] ℝ)) (c₁ c₂ ε : ℝ),
        0 < c₁ → 0 < c₂ → 0 < ε → ε < εStar →
        (∀ η ∈ Metric.ball ηBar r_η,
          c₁ * ‖η - ηBar‖ ^ 2 ≤ V_s η ∧ V_s η ≤ c₂ * ‖η - ηBar‖ ^ 2) →
        (∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt V_s (DV_s η) η) →
        (∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
          DV_s η (G_slow (y + x_ss η) η) ≤ -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖) →
        (∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
          ‖G_slow (y + x_ss η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖)) →
        ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          ∀ (x : ℝ → E) (η : ℝ → F),
            ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) (η t)) (Set.Ici 0) t) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (G_slow (x t) (η t)) (Set.Ici 0) t) →
            ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
            ∀ t ≥ (0 : ℝ),
              ‖η t - ηBar‖ < r_η ∧ ‖x t - x_ss (η t)‖ < r_y ∧
              ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
                K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖) :=
  exists_threshold_localExpDecay_twoTimescale_of_fastLocalExpDecay_rightDeriv hr_ss hLxss hα₁ hβ₁
    hLgred hLgy hx_ss_eq
    (fun _ hζ₁ _ hζ₂ ↦ Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hx_ss_deriv z hz).1.hasFDerivWithinAt) (fun z hz ↦ (hx_ss_deriv z hz).2)
      (convex_ball ηBar r_ss) hζ₂ hζ₁)
    (fun η s v hηs hηd ↦ ⟨Dx_ss (η s) v,
      (hx_ss_deriv (η s) hηs).1.comp_hasDerivWithinAt s hηd,
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hx_ss_deriv (η s) hηs).2 (norm_nonneg v))⟩)
    hF_zero hF_deriv hJ_cont hfast_dec

/-- **Single-parameter Khalil Lemma 11.4 specialization**: for the singularly perturbed system
`x' = F_fast (x t) (η t)`, `η' = ε • G_slow₀ (x t) (η t)`, there exists `εStar > 0` such that
for every `ε ∈ (0, εStar)` the joint equilibrium `(xBar, ηBar)` is locally exponentially stable. -/
theorem exists_threshold_localExpDecay_khalil
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_fast : E → F → E} {G_slow₀ : E → F → F} {x_ss : F → E} {Dx_ss : F → (F →L[ℝ] E)}
    {xBar : E} {ηBar : F} {r_y r_η : ℝ}
    {W : E → ℝ} {DW : E → (E →L[ℝ] ℝ)} {b₁ b₂ b₃ α₂ : ℝ}
    {V_s : F → ℝ} {DV_s : F → (F →L[ℝ] ℝ)} {c₁ c₂ α₁ β₁ : ℝ}
    {L_xss L_gred L_gy : ℝ}
    (hr_y : 0 < r_y) (hr_η : 0 < r_η)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 ≤ b₃) (hα₂ : 0 < α₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁)
    (hLxss : 0 ≤ L_xss) (hLgred : 0 ≤ L_gred) (hLgy : 0 ≤ L_gy)
    (hx_ss_eq : x_ss ηBar = xBar)
    (hx_ss_deriv : ∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt x_ss (Dx_ss η) η ∧ ‖Dx_ss η‖ ≤ L_xss)
    (hW_bounds : ∀ y : E, b₁ * ‖y‖ ^ 2 ≤ W y ∧ W y ≤ b₂ * ‖y‖ ^ 2)
    (hW_deriv : ∀ y : E, HasFDerivAt W (DW y) y ∧ ‖DW y‖ ≤ b₃ * ‖y‖)
    (hW_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DW y (F_fast (y + x_ss η) η) ≤ -α₂ * ‖y‖ ^ 2)
    (hVs_bounds : ∀ η ∈ Metric.ball ηBar r_η,
      c₁ * ‖η - ηBar‖ ^ 2 ≤ V_s η ∧ V_s η ≤ c₂ * ‖η - ηBar‖ ^ 2)
    (hVs_deriv : ∀ η ∈ Metric.ball ηBar r_η, HasFDerivAt V_s (DV_s η) η)
    (hVs_decay : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      DV_s η (G_slow₀ (y + x_ss η) η) ≤ -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖)
    (hG_bound : ∀ y : E, ∀ η : F, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      ‖G_slow₀ (y + x_ss η) η‖ ≤ L_gred * ‖η - ηBar‖ + L_gy * ‖y‖) :
    ∃ εStar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εStar,
      ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
        ∀ (x : ℝ → E) (η : ℝ → F),
          ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_fast (x t) (η t)) (Set.Ici 0) t) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (ε • G_slow₀ (x t) (η t)) (Set.Ici 0) t) →
          ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
          ∀ t ≥ (0 : ℝ),
            ‖η t - ηBar‖ < r_η ∧ ‖x t - x_ss (η t)‖ < r_y ∧
            ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
              K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖) := by
  refine ⟨localSingPertThreshold α₁ β₁ α₂ b₃ L_xss L_gred L_gy,
    localSingPertThreshold_pos hα₁ hα₂ hb₃ hLxss hLgy, fun ε ⟨hε0, hε⟩ ↦ ?_⟩
  exact exists_threshold_localExpDecay_twoTimescale_of_lyapunov
    (G_slow := fun x η ↦ ε • G_slow₀ x η)
    (V_s := fun η ↦ ε⁻¹ * V_s η) (DV_s := fun η ↦ ε⁻¹ • DV_s η)
    (c₁ := ε⁻¹ * c₁) (c₂ := ε⁻¹ * c₂)
    hr_y hr_η hb₁ hb₂ hb₃ hα₂ (mul_pos (inv_pos.mpr hε0) hc₁) (mul_pos (inv_pos.mpr hε0) hc₂)
    hα₁ hβ₁ hLxss hLgred hLgy hε0 hε hx_ss_eq hx_ss_deriv hW_bounds hW_deriv hW_decay
    (fun η hη ↦ ⟨by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hVs_bounds η hη).1 (inv_nonneg.mpr hε0.le),
      by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hVs_bounds η hη).2 (inv_nonneg.mpr hε0.le)⟩)
    (fun η hη ↦ (hVs_deriv η hη).const_mul ε⁻¹)
    (fun y η hy hη ↦ by
      simp only [smul_apply, map_smul, smul_eq_mul]
      rw [← mul_assoc, mul_comm ε ε⁻¹, inv_mul_cancel₀ hε0.ne', one_mul]
      exact hVs_decay y η hy hη)
    (fun y η hy hη ↦ by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_mul_of_nonneg_left (hG_bound y η hy hη) hε0.le)

end LocalSingularPerturbation

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- **Positive nonlinear planar two-timescale witness**: the coupled nonlinear ODE on `ℝ × ℝ`
`x' = -(x - η) - (x - η) ^ 3`, `η' = -ε * x` admits an explicit threshold `εStar > 0` below which
the origin `(0, 0)` is locally exponentially stable. -/
theorem twoTimescale_nonlinear_real_witness :
    ∃ εStar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εStar,
      ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
        ∀ (x η : ℝ → ℝ),
          ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (-(x t - η t) - (x t - η t) ^ 3) (Set.Ici 0) t) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (-(ε * x t)) (Set.Ici 0) t) →
          ‖x 0‖ < δ → ‖η 0‖ < δ →
          ∀ t ≥ (0 : ℝ),
            ‖x t‖ + ‖η t‖ ≤ K * Real.exp (-lam * t) * (‖x 0‖ + ‖η 0‖) := by
  let F_fast : ℝ → ℝ → ℝ := fun x η ↦ -(x - η) - (x - η) ^ 3
  let G_slow₀ : ℝ → ℝ → ℝ := fun x _ ↦ -x
  let x_ss : ℝ → ℝ := id
  let J : ℝ → ℝ → (ℝ →L[ℝ] ℝ) :=
    fun x η ↦ (-(1 + 3 * (x - η) ^ 2)) • ContinuousLinearMap.id ℝ ℝ
  have hF_deriv : ∀ p : ℝ × ℝ, HasFDerivAt (fun x : ℝ ↦ F_fast x p.2) (J p.1 p.2) p.1 := fun p ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(x - p.2) - (x - p.2) ^ 3)
        (-(1 + 3 * (p.1 - p.2) ^ 2)) p.1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - p.2) 1 p.1 := (hasDerivAt_id p.1).sub_const p.2
      have h3 : HasDerivAt (fun x : ℝ ↦ (x - p.2) ^ 3) (3 * (p.1 - p.2) ^ 2) p.1 := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (p.1 - p.2)).comp p.1 h1
      exact (h1.neg.sub h3).congr_deriv (by ring)
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (-(1 + 3 * (p.1 - p.2) ^ 2)) =
        J p.1 p.2 := by
      ext; simp [J]
    exact hd.hasFDerivAt.congr_fderiv hlin
  have hJ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ J p.1 p.2) (0, 0) :=
    ((continuous_const.add
      (continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2))).neg.smul
        continuous_const).continuousAt
  have hJ0_eq : J 0 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
    ext; simp [J]
  have hJ0_hurwitz : (J 0 0).IsHurwitzStable := by
    rw [hJ0_eq]; exact ContinuousLinearMap.isHurwitzStable_neg_id
  obtain ⟨r_y, r_η, b₁, b₂, b₃, α₂, W, DW, hr_y, hr_η, hb₁, hb₂, hb₃, hα₂,
    hW_bounds, hW_deriv, hW_decay⟩ :=
    exists_boundaryLayer_lyapunov_of_isHurwitzStable (F_fast := F_fast) (x_ss := x_ss)
      (xBar := 0) (ηBar := 0) (J := J) rfl continuous_id.continuousAt
      (Eventually.of_forall fun η ↦ by simp [F_fast, x_ss])
      (Eventually.of_forall hF_deriv) hJ_cont hJ0_hurwitz
  let V_s : ℝ → ℝ := fun η ↦ (1 / 2 : ℝ) * η ^ 2
  let DV_s : ℝ → (ℝ →L[ℝ] ℝ) := fun η ↦ η • ContinuousLinearMap.id ℝ ℝ
  have hVs_deriv : ∀ η : ℝ, HasFDerivAt V_s (DV_s η) η := fun η ↦ by
    have hd : HasDerivAt V_s η η := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
      exact (h2.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ η = DV_s η := by
      ext; simp [DV_s]
    simpa [hlin] using hd.hasFDerivAt
  obtain ⟨εStar, hεStar, hstab⟩ := exists_threshold_localExpDecay_khalil
    (F_fast := F_fast) (G_slow₀ := G_slow₀) (x_ss := x_ss)
    (Dx_ss := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (xBar := 0) (ηBar := 0) (r_y := r_y) (r_η := r_η)
    (W := W) (DW := DW) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (α₂ := α₂)
    (V_s := V_s) (DV_s := DV_s) (c₁ := 1 / 2) (c₂ := 1 / 2) (α₁ := 1) (β₁ := 1)
    (L_xss := 1) (L_gred := 1) (L_gy := 1)
    hr_y hr_η hb₁ hb₂ hb₃ hα₂ (by norm_num) (by norm_num) one_pos zero_le_one
    zero_le_one zero_le_one zero_le_one rfl
    (fun η _ ↦ ⟨hasFDerivAt_id η, by simp⟩)
    hW_bounds hW_deriv hW_decay
    (fun η _ ↦ by simp [V_s, Real.norm_eq_abs])
    (fun η _ ↦ hVs_deriv η)
    (fun y η _ _ ↦ by
      simp only [DV_s, G_slow₀, x_ss, id_eq, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, sub_zero, Real.norm_eq_abs, one_mul, neg_mul]
      have h1 : -(η * y) ≤ |η| * |y| := by
        rw [← abs_mul]; exact neg_le_abs (η * y)
      nlinarith [sq_abs η])
    (fun y η _ _ ↦ by
      simp only [G_slow₀, x_ss, id_eq, sub_zero, norm_neg, one_mul]
      exact (norm_add_le y η).trans_eq (add_comm _ _))
  refine ⟨εStar, hεStar, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, K, hK, lam, hlam, hdec⟩ := hstab ε hε
  refine ⟨δ, hδ, K, hK, lam, hlam, fun x η hxc hηc hxd hηd hx0 hη0 t ht ↦ ?_⟩
  have hηd' : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (ε • G_slow₀ (x s) (η s)) (Set.Ici 0) s :=
    fun s hs ↦ (hηd s hs).congr_deriv (by simp [G_slow₀, smul_eq_mul])
  simpa only [sub_zero] using (hdec x η hxc hηc hxd hηd' (by simpa using hx0) (by simpa using hη0)
    t ht).2.2

/-- **Negative / sharpness converse-Hurwitz witness on `ℝ`**: `ContinuousLinearMap.id ℝ ℝ` is not
Hurwitz stable, and by `ODE.isHurwitzStable_of_localExpDecay` the linear ODE `x' = x` fails local
exponential decay at `0`. -/
theorem not_localExpDecay_id_via_converse_witness :
    ¬ (ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable ∧
      ¬ (∃ r > (0 : ℝ), ∃ M ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
        ∀ y ∈ Metric.ball (0 : ℝ) r, ∃ x : ℝ → ℝ,
          ContinuousOn x (Set.Ici 0) ∧ x 0 = y ∧
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (x t) (Set.Ici 0) t) ∧
          ∀ t ≥ (0 : ℝ), ‖x t - 0‖ ≤ M * Real.exp (-γ * t) * ‖y - 0‖) := by
  have hnot : ¬ (ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable :=
    ContinuousLinearMap.not_isHurwitzStable_id
  refine ⟨hnot, fun hdec ↦ hnot ?_⟩
  exact isHurwitzStable_of_localExpDecay (f := id) (x₀ := (0 : ℝ))
    (A := ContinuousLinearMap.id ℝ ℝ) rfl (hasFDerivAt_id 0) hdec

end Witnesses

end ODE
