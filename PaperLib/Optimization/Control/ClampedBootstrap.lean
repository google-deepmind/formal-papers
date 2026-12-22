module

public import PaperLib.Optimization.Control.CaratheodoryPontryagin

import PaperLib.Analysis.ODE.PeriodicPoincare
import Mathlib.MeasureTheory.Function.Floor

/-!
# Quadratic Box Clamping, Classical `C¹` Bootstrap, and Optimal Control Benchmarks

This module completes the ODE optimal control suite with closed-form box clamping, classical `C¹`
regularity bootstrap for Pontryagin extremals, and domain-authentic positive and negative
benchmarks:

1. **Quadratic box clamping on `[0, 1]`** (`ODE.unique_min_quadratic_Icc_zero_one`,
   `ODE.unique_min_quadratic_coeff_Icc_zero_one`):
   for `w > 0` and `c ∈ ℝ`, the unique global minimizer of `(w / 2) * u ^ 2 + c * u` on `Icc 0 1`
   is `u* = min 1 (max 0 (-c / w))`, characterized by the variational inequality and quantitative
   strong convexity on `Icc 0 1` (with equivalent `A * u ^ 2 + B * u` form for `A > 0`).
2. **Classical `C¹` regularity bootstrap**
   (`ODE.hasDerivWithinAt_state_and_adjoint_of_ae_continuousOn`):
   when an admissible control `u_star` agrees almost everywhere on `Icc a b` with a continuous
   control `u_cont`, both the forward Carathéodory state `x_star` and the backward Carathéodory
   costate `p` upgrade to everywhere `HasDerivWithinAt` on `Icc a b` with continuous velocities.
3. **Domain-authentic benchmarks**:
   * **Explicitly solved clamped linear-quadratic control problem**
     (`ODE.optimal_clamped_scalar_benchmark`): minimizes
     `∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)` subject to `x' = -u`, `x 0 = 1`, and
     `u t ∈ Icc 0 1`, proving that `u*(t) = min (max 0 (2 * (1 - t))) 1` (actively clamped to `1`
     on `[0, 1 / 2]` and equal to `2 * (1 - t)` on `[1 / 2, 1]`), `x*(t) = 1 - ∫_0^t u*(s) ds`,
     and `p*(t) = 4 * (1 - t)` achieve the exact global minimum `17 / 6` across all admissible
     controls and strictly beat every admissible control not a.e. equal to `u*`.
   * **Bolza chattering non-existence counterexample**
     (`ODE.inf_zero_and_pos_cost_chattering_counterexample`): for the non-convex running cost
     `L(x, u) = x ^ 2 + u * (1 - u)` with `x' = 2 * u - 1`, `x 0 = 0`, and `u t ∈ Icc 0 1` on
     `[0, 1]`, rapid square-wave switching drives the cost arbitrarily close to `0`, yet every
     admissible control and continuous trajectory has strictly positive cost — demonstrating
     sharpness of control-cost convexity in the Filippov–Cesari existence theorem.

## Main declarations

* `ODE.unique_min_quadratic_Icc_zero_one`, `ODE.unique_min_quadratic_coeff_Icc_zero_one`.
* `ODE.hasDerivWithinAt_state_and_adjoint_of_ae_continuousOn`.
* `ODE.optimal_clamped_scalar_benchmark`,
  `ODE.inf_zero_and_pos_cost_chattering_counterexample`.

## References

* Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri,
  *Assessing the Impact of Mutations and Horizontal Gene Transfer on the AMR Control: A
  Mathematical Model*, arXiv:2302.02280 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace ODE

/-! ### 5. Quadratic Box Clamping and Classical `C¹` Regularity Bootstrap -/

section ClampingAndBootstrap

/-- **Unique box-clamped quadratic minimization on `[0, 1]`.**
For weight `w > 0` and linear coefficient `c ∈ ℝ`, the clamped value
`u_star = min 1 (max 0 (-c / w))` lies in `Icc 0 1`, satisfies the variational inequality
`0 ≤ (w * u_star + c) * (u - u_star)` for all `u ∈ Icc 0 1`, and is the **strictly unique**
minimizer of `u ↦ (w / 2) * u ^ 2 + c * u` on `Icc 0 1`. -/
theorem unique_min_quadratic_Icc_zero_one {w c : ℝ} (hw : 0 < w) :
    let u_star : ℝ := min 1 (max 0 (-c / w))
    u_star ∈ Icc (0 : ℝ) 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (w * u_star + c) * (u - u_star)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        (w / 2) * u_star ^ 2 + c * u_star + (w / 2) * (u - u_star) ^ 2 ≤
          (w / 2) * u ^ 2 + c * u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        (w / 2) * u ^ 2 + c * u ≤ (w / 2) * u_star ^ 2 + c * u_star → u = u_star) := by
  intro u_star
  have hu_mem : u_star ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hvi : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (w * u_star + c) * (u - u_star) := by
    intro u hu
    rcases le_total (-c / w) 0 with hle0 | hge0
    · have hustar0 : u_star = 0 := by
        dsimp [u_star]; rw [max_eq_left hle0, min_eq_right zero_le_one]
      have hc0 : 0 ≤ c := by
        have h1 := (div_le_iff₀ hw).mp hle0
        linarith
      rw [hustar0, mul_zero, zero_add, sub_zero]
      exact mul_nonneg hc0 hu.1
    · rcases le_total 1 (-c / w) with hge1 | hle1
      · have hustar1 : u_star = 1 := by
          dsimp [u_star]; rw [max_eq_right hge0, min_eq_left hge1]
        have hcw : w + c ≤ 0 := by
          have h1 := (le_div_iff₀ hw).mp hge1
          linarith
        rw [hustar1, mul_one]
        exact mul_nonneg_of_nonpos_of_nonpos hcw (sub_nonpos.mpr hu.2)
      · have hustar_mid : u_star = -c / w := by
          dsimp [u_star]; rw [max_eq_right hge0, min_eq_right hle1]
        have hgrad0 : w * u_star + c = 0 := by
          rw [hustar_mid]; field_simp [hw.ne']; ring
        rw [hgrad0, zero_mul]
  have hstrong : ∀ u ∈ Icc (0 : ℝ) 1,
      (w / 2) * u_star ^ 2 + c * u_star + (w / 2) * (u - u_star) ^ 2 ≤
        (w / 2) * u ^ 2 + c * u := by
    intro u hu
    have hid : ((w / 2) * u ^ 2 + c * u) -
        ((w / 2) * u_star ^ 2 + c * u_star + (w / 2) * (u - u_star) ^ 2) =
        (w * u_star + c) * (u - u_star) := by ring
    linarith [hvi u hu]
  refine ⟨hu_mem, hvi, hstrong, fun u hu hle ↦ ?_⟩
  have hsq_le : (w / 2) * (u - u_star) ^ 2 ≤ 0 := by linarith [hstrong u hu]
  have hsq_nn : 0 ≤ (u - u_star) ^ 2 := sq_nonneg _
  have hsq0 : (u - u_star) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- **Coefficient form of unique box-clamped quadratic minimization on `[0, 1]`.**
For `A > 0` and `B ∈ ℝ`, `u_opt = min (max 0 (-B / (2 * A))) 1` lies in `Icc 0 1`, satisfies the
quantitative strong-convexity bound
`A * u_opt ^ 2 + B * u_opt + A * (w - u_opt) ^ 2 ≤ A * w ^ 2 + B * w` on `Icc 0 1`, and is the
unique minimizer of `w ↦ A * w ^ 2 + B * w` over `Icc 0 1`. -/
theorem unique_min_quadratic_coeff_Icc_zero_one {A B : ℝ} (hA : 0 < A) :
    let u_opt : ℝ := min (max 0 (-B / (2 * A))) 1
    u_opt ∈ Icc (0 : ℝ) 1 ∧
      (∀ w ∈ Icc (0 : ℝ) 1,
        A * u_opt ^ 2 + B * u_opt + A * (w - u_opt) ^ 2 ≤ A * w ^ 2 + B * w) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        (∀ w ∈ Icc (0 : ℝ) 1, A * u ^ 2 + B * u ≤ A * w ^ 2 + B * w) ↔ u = u_opt) := by
  intro u_opt
  obtain ⟨hu_mem, -, hstrong, huniq⟩ :=
    unique_min_quadratic_Icc_zero_one (w := 2 * A) (c := B) (by positivity)
  have heq : min 1 (max 0 (-B / (2 * A))) = u_opt := min_comm _ _
  have hhalf : (2 * A) / 2 = A := by ring
  rw [heq] at hu_mem
  have hstr' : ∀ w ∈ Icc (0 : ℝ) 1,
      A * u_opt ^ 2 + B * u_opt + A * (w - u_opt) ^ 2 ≤ A * w ^ 2 + B * w := by
    intro w hw
    have h := hstrong w hw
    rwa [heq, hhalf] at h
  refine ⟨hu_mem, hstr', fun u hu ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have h := huniq u hu
    rw [heq, hhalf] at h
    exact h (hmin u_opt hu_mem)
  · rintro rfl w hw
    linarith [hstr' w hw, mul_nonneg hA.le (sq_nonneg (w - u_opt))]

/-- **Classical `C¹` regularity bootstrap for state and costate trajectories.**
Suppose `F : H × W → H` and `L : H × W → ℝ` are `C¹` for a finite-dimensional real Hilbert space
`H` and real normed space `W`,
`x_star` and `p` are continuous on `Icc a b` solving the forward state integral equation and
backward costate integral equation with control `u_star`, and `u_star =ᵐ[μ] u_cont` on
`Icc a b` for a control `u_cont` continuous on `Icc a b`. Then `x_star` and `p` have classical
within-interval derivatives at **every** `t ∈ Icc a b` (`a < b`):
`HasDerivWithinAt x_star (F (x_star t, u_cont t)) (Icc a b) t` and `HasDerivWithinAt p` with
velocity `-(fderiv ℝ (fun x ↦ F (x, u_cont t)) (x_star t)).adjoint (p t) -`
`gradient (fun x ↦ L (x, u_cont t)) (x_star t)`, with both derivative curves continuous on
`Icc a b`. -/
theorem hasDerivWithinAt_state_and_adjoint_of_ae_continuousOn
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b : ℝ} (hab : a < b) {F : H × W → H} (hF : ContDiff ℝ 1 F)
    {L : H × W → ℝ} (hL : ContDiff ℝ 1 L)
    {x₀ p_b : H} {x_star p : ℝ → H} {u_star u_cont : ℝ → W}
    (hx_cont : ContinuousOn x_star (Icc a b)) (hp_cont : ContinuousOn p (Icc a b))
    (hu_cont : ContinuousOn u_cont (Icc a b))
    (hu_ae : u_star =ᵐ[volume.restrict (Icc a b)] u_cont)
    (hx_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hp_sol : ∀ t ∈ Icc a b, p t = p_b + ∫ s in t..b,
      ((fderiv ℝ (fun x ↦ F (x, u_star s)) (x_star s)).adjoint (p s) +
        gradient (fun x ↦ L (x, u_star s)) (x_star s))) :
    let v_x : ℝ → H := fun t ↦ F (x_star t, u_cont t)
    let v_p : ℝ → H := fun t ↦
      -(fderiv ℝ (fun x ↦ F (x, u_cont t)) (x_star t)).adjoint (p t) -
        gradient (fun x ↦ L (x, u_cont t)) (x_star t)
    ContinuousOn v_x (Icc a b) ∧ ContinuousOn v_p (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x_star (v_x t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt p (v_p t) (Icc a b) t) := by
  intro v_x v_p
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hL_diff : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hdF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hdL_cont : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hpair_cont : ContinuousOn (fun t ↦ (x_star t, u_cont t)) (Icc a b) :=
    hx_cont.prodMk hu_cont
  have hvx_cont : ContinuousOn v_x (Icc a b) := hF.continuous.comp_continuousOn hpair_cont
  have hpartial_F_x (x : H) (w : W) :
      fderiv ℝ (fun x' ↦ F (x', w)) x =
        (fderiv ℝ F (x, w)).comp (ContinuousLinearMap.inl ℝ H W) :=
    ((hF_diff (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)).fderiv
  have hpartial_L_x (x : H) (w : W) :
      gradient (fun x' ↦ L (x', w)) x =
        (InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ L (x, w)).comp (ContinuousLinearMap.inl ℝ H W)) :=
    congrArg (InnerProductSpace.toDual ℝ H).symm
      ((hL_diff (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)).fderiv
  have hvp_cont : ContinuousOn v_p (Icc a b) := by
    let evalH : (H →L[ℝ] H) →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.id ℝ (H →L[ℝ] H)
    have hA_cont : ContinuousOn
        (fun t ↦ (fderiv ℝ (fun x ↦ F (x, u_cont t)) (x_star t)).adjoint) (Icc a b) := by
      have heq : (fun t ↦ (fderiv ℝ (fun x ↦ F (x, u_cont t)) (x_star t)).adjoint) =
          fun t ↦ ((fderiv ℝ F (x_star t, u_cont t)).comp
            (ContinuousLinearMap.inl ℝ H W)).adjoint :=
        funext fun t ↦ congrArg ContinuousLinearMap.adjoint (hpartial_F_x (x_star t) (u_cont t))
      rw [heq]
      exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ H (H × W) H).flip
          (ContinuousLinearMap.inl ℝ H W)).continuous.comp_continuousOn
          (hdF_cont.comp_continuousOn hpair_cont))
    have hAp_cont : ContinuousOn
        (fun t ↦ (fderiv ℝ (fun x ↦ F (x, u_cont t)) (x_star t)).adjoint (p t)) (Icc a b) :=
      evalH.isBoundedBilinearMap.continuous.comp_continuousOn (hA_cont.prodMk hp_cont)
    have hg_cont : ContinuousOn
        (fun t ↦ gradient (fun x ↦ L (x, u_cont t)) (x_star t)) (Icc a b) := by
      have heq : (fun t ↦ gradient (fun x ↦ L (x, u_cont t)) (x_star t)) =
          fun t ↦ (InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ L (x_star t, u_cont t)).comp (ContinuousLinearMap.inl ℝ H W)) :=
        funext fun t ↦ hpartial_L_x (x_star t) (u_cont t)
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ H).symm.continuous.comp
        ((ContinuousLinearMap.compL ℝ H (H × W) ℝ).flip
          (ContinuousLinearMap.inl ℝ H W)).continuous).comp_continuousOn
        (hdL_cont.comp_continuousOn hpair_cont)
    exact hAp_cont.neg.sub hg_cont
  have hx_sol_cont : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, v_x s := by
    intro t ht
    rw [hx_sol t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hs hsoc
    have hsI : s ∈ Icc a b := ⟨hsoc.1.le, hsoc.2.trans ht.2⟩
    dsimp only [v_x]
    rw [hs hsI]
  have hp_sol_cont : ∀ t ∈ Icc a b, p t = p_b - ∫ s in t..b, v_p s := by
    intro t ht
    rw [hp_sol t ht]
    have hneg_int : (∫ s in t..b, v_p s) = -∫ s in t..b,
        ((fderiv ℝ (fun x ↦ F (x, u_cont s)) (x_star s)).adjoint (p s) +
          gradient (fun x ↦ L (x, u_cont s)) (x_star s)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [v_p]; abel
    rw [hneg_int, sub_neg_eq_add]
    congr 1
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hs hsoc
    have hsI : s ∈ Icc a b := ⟨ht.1.trans hsoc.1.le, hsoc.2⟩
    rw [hs hsI]
  have hvx_int_all : IntervalIntegrable v_x volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hvx_cont.integrableOn_Icc
  have hvp_int_all : IntervalIntegrable v_p volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hvp_cont.integrableOn_Icc
  have hx_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt x_star (v_x t) (Icc a b) t := by
    intro t ht
    have hfact : Fact (t ∈ Icc a b) := ⟨ht⟩
    have hvx_int : IntervalIntegrable v_x volume a t :=
      hvx_int_all.mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
    have hvx_meas : StronglyMeasurableAtFilter v_x (𝓝[Icc a b] t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hvx_cont.aestronglyMeasurable measurableSet_Icc) self_mem_nhdsWithin
    have hftc : HasDerivWithinAt (fun τ ↦ ∫ s in a..τ, v_x s) (v_x t) (Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hvx_int hvx_meas (hvx_cont t ht)
    have hprim := (hasDerivWithinAt_const t (Icc a b) x₀).add hftc
    rw [zero_add] at hprim
    exact hprim.congr hx_sol_cont (hx_sol_cont t ht)
  have hp_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt p (v_p t) (Icc a b) t := by
    intro t ht
    have hfact : Fact (t ∈ Icc a b) := ⟨ht⟩
    have hvp_int : IntervalIntegrable v_p volume t b :=
      hvp_int_all.mono_set
        (by rw [uIcc_of_le ht.2, uIcc_of_le hab.le]; exact Icc_subset_Icc_left ht.1)
    have hvp_meas : StronglyMeasurableAtFilter v_p (𝓝[Icc a b] t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hvp_cont.aestronglyMeasurable measurableSet_Icc) self_mem_nhdsWithin
    have hftc : HasDerivWithinAt (fun τ ↦ ∫ s in τ..b, v_p s) (-v_p t) (Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_left hvp_int hvp_meas (hvp_cont t ht)
    have hprim := hftc.const_sub p_b
    rw [neg_neg] at hprim
    exact hprim.congr hp_sol_cont (hp_sol_cont t ht)
  exact ⟨hvx_cont, hvp_cont, hx_deriv, hp_deriv⟩

end ClampingAndBootstrap

/-! ### 6. Domain-Authentic Benchmarks and Sharpness Counterexample -/

section Benchmarks

noncomputable section ChatteringHelpers

private def tentWave (s : ℝ) : ℝ := min (Int.fract s) (1 - Int.fract s)

private def squareSign (s : ℝ) : ℝ := if Int.fract s < 1 / 2 then 1 else -1

private lemma tentWave_zero : tentWave 0 = 0 := by
  simp [tentWave]

private lemma tentWave_nonneg (s : ℝ) : 0 ≤ tentWave s :=
  le_min (Int.fract_nonneg s) (sub_nonneg.mpr (Int.fract_lt_one s).le)

private lemma tentWave_le_half (s : ℝ) : tentWave s ≤ 1 / 2 := by
  rcases le_total (Int.fract s) (1 - Int.fract s) with h | h
  · exact (min_eq_left h).trans_le (by linarith)
  · exact (min_eq_right h).trans_le (by linarith)

private lemma continuous_tentWave : Continuous tentWave := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs0 : Int.fract s = 0
  · let m : ℤ := ⌊s⌋
    have hms : (m : ℝ) = s := by
      have h := Int.fract_add_floor s
      rw [hs0, zero_add] at h
      exact h
    have hev : tentWave =ᶠ[𝓝 s] fun r ↦ |r - s| := by
      filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      rcases le_or_gt s r with hsr | hrs
      · have hr_ge : (m : ℝ) ≤ r := hms.trans_le hsr
        have hr_lt : r < (m : ℝ) + 1 := by
          have h1 : r - s < 1 / 2 := (le_abs_self _).trans_lt hr
          linarith
        have hfl : ⌊r⌋ = m := Int.floor_eq_iff.mpr ⟨hr_ge, hr_lt⟩
        have hfr : Int.fract r = r - s := by
          change r - (⌊r⌋ : ℝ) = r - s
          rw [hfl, hms]
        have hlt_half : r - s < 1 / 2 := by rwa [abs_of_nonneg (sub_nonneg.mpr hsr)] at hr
        dsimp [tentWave]
        rw [hfr, min_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr hsr)]
      · have hr_gt : (m : ℝ) - 1 < r := by
          have h1 : s - r < 1 / 2 := by
            rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hrs)] at hr
          linarith
        have hfl : ⌊r⌋ = m - 1 := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
          · push_cast; exact hr_gt.le
          · push_cast; linarith
        have hfr : Int.fract r = r - s + 1 := by
          change r - (⌊r⌋ : ℝ) = r - s + 1
          rw [hfl]; push_cast; linarith
        have hlt_half : s - r < 1 / 2 := by
          rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hrs)] at hr
        dsimp [tentWave]
        rw [hfr, min_eq_right (by linarith), abs_sub_comm, abs_of_pos (sub_pos.mpr hrs)]
        ring
    have hcont_abs : ContinuousAt (fun r : ℝ ↦ |r - s|) s :=
      (continuous_id.sub continuous_const).abs.continuousAt
    exact hcont_abs.congr_of_eventuallyEq hev
  · have hpos : 0 < Int.fract s := lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hs0)
    let m : ℤ := ⌊s⌋
    have hm_lt : (m : ℝ) < s := by
      have h : 0 < s - (m : ℝ) := hpos
      linarith
    have hs_lt : s < (m : ℝ) + 1 := Int.lt_floor_add_one s
    have hev : tentWave =ᶠ[𝓝 s] fun r ↦ min (r - (m : ℝ)) (1 - (r - (m : ℝ))) := by
      filter_upwards [Ioo_mem_nhds hm_lt hs_lt] with r hr
      have hfl : ⌊r⌋ = m := Int.floor_eq_iff.mpr ⟨hr.1.le, hr.2⟩
      dsimp [tentWave]
      have hfr : Int.fract r = r - (m : ℝ) := by
        change r - (⌊r⌋ : ℝ) = r - (m : ℝ)
        rw [hfl]
      rw [hfr]
    have hcont_loc : ContinuousAt (fun r : ℝ ↦ min (r - (m : ℝ)) (1 - (r - (m : ℝ)))) s :=
      ((continuous_id.sub continuous_const).min
        (continuous_const.sub (continuous_id.sub continuous_const))).continuousAt
    exact hcont_loc.congr_of_eventuallyEq hev

private lemma hasDerivWithinAt_tentWave_Ioi (s : ℝ) :
    HasDerivWithinAt tentWave (squareSign s) (Ioi s) s := by
  let m : ℤ := ⌊s⌋
  have hfs_eq : Int.fract s = s - (m : ℝ) := rfl
  have hfs_nn : 0 ≤ Int.fract s := Int.fract_nonneg s
  have hfs_lt1 : Int.fract s < 1 := Int.fract_lt_one s
  by_cases hlt : Int.fract s < 1 / 2
  · have hsign : squareSign s = 1 := by
      dsimp [squareSign]; exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    have hts : tentWave s = Int.fract s := min_eq_left (by linarith)
    rw [hsign]
    let δ : ℝ := 1 / 2 - Int.fract s
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hev : tentWave =ᶠ[𝓝[>] s] fun r ↦ tentWave s + (r - s) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ)] with r hr
      have hr_ge : (m : ℝ) ≤ r := by linarith [hr.1]
      have hr_lt : r < (m : ℝ) + 1 := by
        have h1 : r < s + (1 / 2 - (s - (m : ℝ))) := hr.2
        linarith
      have hfl : ⌊r⌋ = m := Int.floor_eq_iff.mpr ⟨hr_ge, hr_lt⟩
      have hfr : Int.fract r = Int.fract s + (r - s) := by
        change r - (⌊r⌋ : ℝ) = (s - (m : ℝ)) + (r - s)
        rw [hfl]; ring
      have hfr_lt : Int.fract r < 1 / 2 := by
        have h1 : r < s + (1 / 2 - Int.fract s) := hr.2
        linarith
      change min (Int.fract r) (1 - Int.fract r) = tentWave s + (r - s)
      rw [hfr, min_eq_left (by linarith [hfr_lt]), hts]
    have hlin := (hasDerivWithinAt_const s (Ioi s) (tentWave s)).add
      ((hasDerivWithinAt_id s (Ioi s)).sub_const s)
    rw [zero_add] at hlin
    exact hlin.congr_of_eventuallyEq hev (by dsimp; ring)
  · have hge : 1 / 2 ≤ Int.fract s := not_lt.mp hlt
    have hsign : squareSign s = -1 := by
      dsimp [squareSign]; exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
    have hts : tentWave s = 1 - Int.fract s := min_eq_right (by linarith)
    rw [hsign]
    let δ : ℝ := 1 - Int.fract s
    have hδ : 0 < δ := sub_pos.mpr hfs_lt1
    have hev : tentWave =ᶠ[𝓝[>] s] fun r ↦ tentWave s - (r - s) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ)] with r hr
      have hr_ge : (m : ℝ) ≤ r := by linarith [hr.1]
      have hr_lt : r < (m : ℝ) + 1 := by
        have h1 : r < s + (1 - (s - (m : ℝ))) := hr.2
        linarith
      have hfl : ⌊r⌋ = m := Int.floor_eq_iff.mpr ⟨hr_ge, hr_lt⟩
      have hfr : Int.fract r = Int.fract s + (r - s) := by
        change r - (⌊r⌋ : ℝ) = (s - (m : ℝ)) + (r - s)
        rw [hfl]; ring
      have hfr_gt : 1 / 2 < Int.fract r := by linarith [hr.1]
      change min (Int.fract r) (1 - Int.fract r) = tentWave s - (r - s)
      rw [hfr, min_eq_right (by linarith [hfr_gt]), hts]
      ring
    have hlin := ((hasDerivWithinAt_id s (Ioi s)).sub_const s).const_sub (tentWave s)
    exact hlin.congr_of_eventuallyEq hev (by dsimp; ring)

end ChatteringHelpers

/-- **Positive benchmark: explicitly solved clamped scalar linear-quadratic control problem.**
Consider minimizing `J₁(x, u) = ∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)` subject to
`x t = 1 - ∫ s in (0 : ℝ)..t, u s` (`x' = -u`, `x 0 = 1`) and `u t ∈ Icc 0 1` on `[0, 1]`.
The triple `u_star t = min (max 0 (2 * (1 - t))) 1`, `x_star t = 1 - ∫ s in (0 : ℝ)..t, u_star s`,
`p_star t = 4 * (1 - t)` satisfies:
1. `u_star` is continuous and admissible on `Icc 0 1`, actively clamped to `u_star t = 1` on
   `Icc 0 (1 / 2)` and equal to `2 * (1 - t)` on `Icc (1 / 2) 1`;
2. `x_star` has classical within-interval derivative `-u_star t` at every `t ∈ Icc 0 1` with
   `x_star 0 = 1`, `p_star` solves the Pontryagin adjoint equation `p_star' = -4` with
   `p_star 1 = 0`, and `u_star t` uniquely minimizes the Pontryagin Hamiltonian
   `w ↦ 4 * x_star t + w ^ 2 - p_star t * w` over `w ∈ Icc 0 1` at every `t ∈ Icc 0 1`;
3. the exact optimal cost is `∫ t in (0 : ℝ)..1, (4 * x_star t + (u_star t) ^ 2) = 17 / 6`;
4. for **every** admissible control `u` and continuous state trajectory `x` on `Icc 0 1` solving
   `x t = 1 - ∫ s in (0 : ℝ)..t, u s`, the quantitative strong-convexity bound holds:
   `17 / 6 + ∫ t in (0 : ℝ)..1, (u t - u_star t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)`,
   so `17 / 6` is the global minimum and is attained if and only if
   `u =ᵐ[volume.restrict (Icc 0 1)] u_star`. -/
theorem optimal_clamped_scalar_benchmark :
    let u_star : ℝ → ℝ := fun t ↦ min (max 0 (2 * (1 - t))) 1
    let x_star : ℝ → ℝ := fun t ↦ 1 - ∫ s in (0 : ℝ)..t, u_star s
    let p_star : ℝ → ℝ := fun t ↦ 4 * (1 - t)
    Continuous u_star ∧ IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u_star ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), u_star t = 1) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) 1, u_star t = 2 * (1 - t)) ∧
      x_star 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x_star (-u_star t) (Icc 0 1) t) ∧
      p_star 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, p_star t = ∫ _ in t..(1 : ℝ), (4 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p_star (-4) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        4 * x_star t + (u_star t) ^ 2 - p_star t * u_star t + (w - u_star t) ^ 2 ≤
          4 * x_star t + w ^ 2 - p_star t * w) ∧
      (∫ t in (0 : ℝ)..1, (4 * x_star t + (u_star t) ^ 2)) = 17 / 6 ∧
      (∀ (x u : ℝ → ℝ), IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u →
        ContinuousOn x (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, x t = 1 - ∫ s in (0 : ℝ)..t, u s) →
        IntervalIntegrable (fun t ↦ 4 * x t + (u t) ^ 2) volume 0 1 ∧
          17 / 6 + (∫ t in (0 : ℝ)..1, (u t - u_star t) ^ 2) ≤
            ∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2) ∧
          (17 / 6 : ℝ) ≤ ∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2) ∧
          ((∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)) ≤ 17 / 6 ↔
            u =ᵐ[volume.restrict (Icc 0 1)] u_star)) := by
  intro u_star x_star p_star
  have hu_star_cont : Continuous u_star :=
    (continuous_const.max (continuous_const.mul (continuous_const.sub continuous_id))).min
      continuous_const
  have hu_star_adm : IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u_star :=
    ⟨hu_star_cont.aemeasurable,
      fun _ _ ↦ ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩⟩
  have hu_left : ∀ t ∈ Icc (0 : ℝ) (1 / 2), u_star t = 1 := fun t ht ↦ by
    dsimp [u_star]
    rw [max_eq_right (by linarith [ht.2]), min_eq_right (by linarith [ht.2])]
  have hu_right : ∀ t ∈ Icc (1 / 2 : ℝ) 1, u_star t = 2 * (1 - t) := fun t ht ↦ by
    dsimp [u_star]
    rw [max_eq_right (by linarith [ht.2]), min_eq_left (by linarith [ht.1])]
  have hx_star0 : x_star 0 = 1 := by simp [x_star]
  have hx_star_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x_star (-u_star t) (Icc 0 1) t := by
    intro t ht
    have hfact : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    have hmeas : StronglyMeasurableAtFilter u_star (𝓝[Icc 0 1] t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hu_star_cont.continuousOn.aestronglyMeasurable measurableSet_Icc) self_mem_nhdsWithin
    have hftc : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, u_star s) (u_star t) (Icc 0 1) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hu_star_cont.intervalIntegrable 0 t) hmeas (hu_star_cont.continuousOn t ht)
    exact hftc.const_sub 1
  have hx_star_cont : ContinuousOn x_star (Icc 0 1) :=
    fun t ht ↦ (hx_star_deriv t ht).continuousWithinAt
  have hp1 : p_star 1 = 0 := by dsimp [p_star]; ring
  have hp_sol : ∀ t ∈ Icc (0 : ℝ) 1, p_star t = ∫ _ in t..(1 : ℝ), (4 : ℝ) := fun t _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [p_star]; ring
  have hp_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p_star (-4) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (4 : ℝ)
    have hval : (4 : ℝ) * (0 - 1) = -4 := by norm_num
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hham_min : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      4 * x_star t + (u_star t) ^ 2 - p_star t * u_star t + (w - u_star t) ^ 2 ≤
        4 * x_star t + w ^ 2 - p_star t * w := by
    intro t _ w hw
    obtain ⟨-, hstr, -⟩ :=
      unique_min_quadratic_coeff_Icc_zero_one (A := 1) (B := -p_star t) zero_lt_one
    have h := hstr w hw
    have harg : -(-p_star t) / (2 * 1) = 2 * (1 - t) := by dsimp [p_star]; ring
    have hu_eq : min (max 0 (-(-p_star t) / (2 * 1))) 1 = u_star t := by
      rw [harg]
    rw [hu_eq] at h
    linarith
  -- Adjoint reduction valid for every admissible control u and trajectory x:
  have hadj_red : ∀ (x u : ℝ → ℝ), IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u →
      ContinuousOn x (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, x t = 1 - ∫ s in (0 : ℝ)..t, u s) →
      IntervalIntegrable (fun t ↦ 4 * x t + (u t) ^ 2) volume 0 1 ∧
        IntervalIntegrable (fun t ↦ (u t) ^ 2 - p_star t * u t) volume 0 1 ∧
        (∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)) =
          4 + ∫ t in (0 : ℝ)..1, ((u t) ^ 2 - p_star t * u t) := by
    intro x u hu hx_cont hx_sol
    have hU_norm : ∀ w ∈ Icc (0 : ℝ) 1, ‖w‖ ≤ 1 := fun w hw ↦ by
      rw [Real.norm_of_nonneg hw.1]; exact hw.2
    have hu_int : IntegrableOn u (Icc 0 1) := hu.integrableOn hU_norm
    have hu_sq_int : IntegrableOn (fun t ↦ (u t) ^ 2) (Icc 0 1) := by
      refine (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (hu.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h01 := hu.2 t ht
      nlinarith [h01.1, h01.2]
    have hx4_iv : IntervalIntegrable (fun t ↦ 4 * x t) volume 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        hx_cont.integrableOn_Icc).const_mul 4
    have husq_iv : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu_sq_int
    have hpu_iv : IntervalIntegrable (fun t ↦ p_star t * u t) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
      have hp_meas : AEStronglyMeasurable p_star (volume.restrict (Icc 0 1)) :=
        ((continuous_const.mul
          (continuous_const.sub continuous_id)).continuousOn.aestronglyMeasurable
          measurableSet_Icc)
      refine (integrableOn_const (C := 4) (hs := measure_Icc_lt_top.ne)).mono'
        (hp_meas.mul hu.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hp_abs : |p_star t| ≤ 4 := by
        dsimp [p_star]; rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      have hu_abs : |u t| ≤ 1 := by
        have h01 := hu.2 t ht
        rw [abs_of_nonneg h01.1]; exact h01.2
      nlinarith [abs_nonneg (p_star t), abs_nonneg (u t)]
    let y : ℝ → ℝ := fun t ↦ x t - 1
    have hy0 : y 0 = 0 := by
      dsimp [y]
      rw [hx_sol 0 (left_mem_Icc.mpr zero_le_one), intervalIntegral.integral_same, sub_zero,
        sub_self]
    have hA_m : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) (volume.restrict (Icc 0 1)) :=
      aestronglyMeasurable_const
    have hAn : IntegrableOn (fun _ : ℝ ↦ ‖(0 : ℝ →L[ℝ] ℝ)‖) (Icc 0 1) := by simp
    have hg_i : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Icc 0 1) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hy_s : ∀ t ∈ Icc (0 : ℝ) 1,
        y t = y 0 + ∫ s in (0 : ℝ)..t, ((0 : ℝ →L[ℝ] ℝ) (y s) + -u s) := fun t ht ↦ by
      rw [hy0, zero_add]
      dsimp [y]
      rw [hx_sol t ht]
      simp only [zero_apply, zero_add, intervalIntegral.integral_neg]
      ring
    have hp_s : ∀ t ∈ Icc (0 : ℝ) 1,
        p_star t = p_star 1 + ∫ s in t..(1 : ℝ), ((0 : ℝ →L[ℝ] ℝ).adjoint (p_star s) + 4) :=
      fun t ht ↦ by simp [hp1, hp_sol t ht]
    have hid := inner_adjoint_sub_eq_integral zero_le_one hA_m hAn
      (show IntegrableOn (fun t ↦ -u t) (Icc 0 1) from hu_int.neg) hg_i
      (show ContinuousOn y (Icc 0 1) from hx_cont.sub continuousOn_const)
      (show ContinuousOn p_star (Icc 0 1) from
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
      hy_s hp_s
    rw [hp1, hy0] at hid
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, sub_self] at hid
    have hrew : (∫ t in (0 : ℝ)..1, (-u t * p_star t - y t * 4)) =
        -(∫ t in (0 : ℝ)..1, p_star t * u t) - ((∫ t in (0 : ℝ)..1, 4 * x t) - 4) := by
      have heq_fn : (fun t ↦ -u t * p_star t - y t * 4) =
          fun t ↦ -(p_star t * u t) - (4 * x t - 4) := by
        ext t; dsimp [y]; ring
      rw [heq_fn,
        intervalIntegral.integral_sub
          (show IntervalIntegrable (fun t ↦ -(p_star t * u t)) volume 0 1 from hpu_iv.neg)
          (show IntervalIntegrable (fun t ↦ 4 * x t - 4) volume 0 1 from
            hx4_iv.sub intervalIntegrable_const),
        intervalIntegral.integral_neg,
        intervalIntegral.integral_sub hx4_iv intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrew] at hid
    have hx4_eq : (∫ t in (0 : ℝ)..1, 4 * x t) = 4 - ∫ t in (0 : ℝ)..1, p_star t * u t := by
      linarith
    refine ⟨hx4_iv.add husq_iv, husq_iv.sub hpu_iv, ?_⟩
    rw [intervalIntegral.integral_add hx4_iv husq_iv, hx4_eq,
      intervalIntegral.integral_sub husq_iv hpu_iv]
    ring
  have hcost_star : (∫ t in (0 : ℝ)..1, (4 * x_star t + (u_star t) ^ 2)) = 17 / 6 := by
    obtain ⟨-, -, hred_star⟩ :=
      hadj_red x_star u_star hu_star_adm hx_star_cont (fun t _ ↦ rfl)
    rw [hred_star]
    let q_star : ℝ → ℝ := fun t ↦ (u_star t) ^ 2 - p_star t * u_star t
    have hq_cont : Continuous q_star :=
      (hu_star_cont.pow 2).sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul hu_star_cont)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hq_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hq_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
    change 4 + ∫ t in (0 : ℝ)..1, q_star t = 17 / 6
    rw [← hsplit]
    have hint1 : (∫ t in (0 : ℝ)..(1 / 2), q_star t) = -1 := by
      have hcongr : EqOn q_star (fun t ↦ 4 * t - 3) (uIcc 0 (1 / 2)) := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        intro t ht
        dsimp [q_star, p_star]
        rw [hu_left t ht]; ring
      rw [intervalIntegral.integral_congr hcongr]
      let P₁ : ℝ → ℝ := fun t ↦ 2 * t ^ 2 - 3 * t
      have hd₁ : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt P₁ (4 * s - 3) s := fun s _ ↦ by
        have ha := ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).sub
          ((hasDerivAt_id s).const_mul (3 : ℝ))
        have hval : (2 : ℝ) * ((2 : ℕ) * s ^ (2 - 1)) - 3 * 1 = 4 * s - 3 := by push_cast; ring
        rw [hval] at ha
        exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁
        (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable
          0 (1 / 2))]
      dsimp [P₁]; norm_num
    have hint2 : (∫ t in (1 / 2 : ℝ)..1, q_star t) = -1 / 6 := by
      have hcongr : EqOn q_star (fun t ↦ -4 * (1 - t) ^ 2) (uIcc (1 / 2) 1) := by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        intro t ht
        dsimp [q_star, p_star]
        rw [hu_right t ht]; ring
      rw [intervalIntegral.integral_congr hcongr]
      let P₂ : ℝ → ℝ := fun t ↦ (4 / 3) * (1 - t) ^ 3
      have hd₂ : ∀ s ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt P₂ (-4 * (1 - s) ^ 2) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
          have ha := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
          rw [show (0 : ℝ) - 1 = -1 by norm_num] at ha
          exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        have h2 := (h1.pow 3).const_mul (4 / 3 : ℝ)
        have hval : (4 / 3 : ℝ) * ((3 : ℕ) * (1 - s) ^ (3 - 1) * -1) = -4 * (1 - s) ^ 2 := by
          push_cast; ring
        rw [hval] at h2
        exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable
          (1 / 2) 1)]
      dsimp [P₂]; norm_num
    rw [hint1, hint2]; norm_num
  refine ⟨hu_star_cont, hu_star_adm, hu_left, hu_right, hx_star0, hx_star_deriv, hp1, hp_sol,
    hp_deriv, hham_min, hcost_star, ?_⟩
  intro x u hu hx_cont hx_sol
  obtain ⟨hJ_iv, hqu_iv, hred_u⟩ := hadj_red x u hu hx_cont hx_sol
  obtain ⟨-, hqstar_iv, hred_star⟩ :=
    hadj_red x_star u_star hu_star_adm hx_star_cont (fun t _ ↦ rfl)
  have hdiff_sq_int : IntegrableOn (fun t ↦ (u t - u_star t) ^ 2) (Icc 0 1) := by
    refine (integrableOn_const (C := 4) (hs := measure_Icc_lt_top.ne)).mono'
      ((hu.aestronglyMeasurable.sub
        (hu_star_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h01 := hu.2 t ht
    have hs01 := hu_star_adm.2 t ht
    nlinarith [h01.1, h01.2, hs01.1, hs01.2]
  have hdiff_sq_iv : IntervalIntegrable (fun t ↦ (u t - u_star t) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hdiff_sq_int
  have hptwise : ∀ t ∈ Icc (0 : ℝ) 1,
      ((u_star t) ^ 2 - p_star t * u_star t) + (u t - u_star t) ^ 2 ≤
        (u t) ^ 2 - p_star t * u t := fun t ht ↦ by
    have h := hham_min t ht (u t) (hu.2 t ht)
    linarith
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one
    (hqstar_iv.add hdiff_sq_iv) hqu_iv hptwise
  rw [intervalIntegral.integral_add hqstar_iv hdiff_sq_iv] at hint_mono
  have hstrong_cost : 17 / 6 + (∫ t in (0 : ℝ)..1, (u t - u_star t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2) := by
    linarith [hcost_star, hred_star, hred_u, hint_mono]
  have hsq_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (u t - u_star t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  refine ⟨hJ_iv, hstrong_cost, by linarith, ⟨fun hle ↦ ?_, fun hae ↦ ?_⟩⟩
  · have hsq_zero : (∫ t in (0 : ℝ)..1, (u t - u_star t) ^ 2) = 0 := by linarith
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hsq_zero
    have hae_sq0 : (fun t ↦ (u t - u_star t) ^ 2) =ᵐ[volume.restrict (Icc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_sq_int).mp hsq_zero
    filter_upwards [hae_sq0] with t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · have hx_eq : EqOn x x_star (Icc 0 1) := by
      intro t ht
      rw [hx_sol t ht]
      dsimp only [x_star]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsoc
      exact hs ⟨hsoc.1.le, hsoc.2.trans ht.2⟩
    have hcost_eq : (∫ t in (0 : ℝ)..1, (4 * x t + (u t) ^ 2)) =
        ∫ t in (0 : ℝ)..1, (4 * x_star t + (u_star t) ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsoc
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hsoc.1.le, hsoc.2⟩
      rw [hx_eq hsI, hs hsI]
    rw [hcost_eq, hcost_star]

/-- **Negative benchmark (Bolza chattering non-existence without control convexity).**
Consider on `[0, 1]` with `U = Icc 0 1` the control-affine dynamics `x' = 2 * u - 1`, `x 0 = 0`,
and non-convex running cost `L₂(x, u) = x ^ 2 + u * (1 - u)`:
1. **Zero infimum via chattering**: for every `ε > 0`, there exist a Borel-measurable admissible
   control `u` on `Icc 0 1` with values in `Icc 0 1` and a continuous trajectory `x` solving
   `x t = ∫ s in (0 : ℝ)..t, (2 * u s - 1)` on `Icc 0 1` such that
   `0 ≤ ∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t)) < ε`;
2. **Strict positivity (non-attainment)**: for every admissible control `u` on `Icc 0 1` with
   values in `Icc 0 1` and every continuous trajectory `x` on `Icc 0 1` solving
   `x t = ∫ s in (0 : ℝ)..t, (2 * u s - 1)`, the cost is integrable and **strictly positive**:
   `0 < ∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t))`. -/
theorem inf_zero_and_pos_cost_chattering_counterexample :
    (∀ ε > (0 : ℝ), ∃ (x u : ℝ → ℝ),
      Measurable u ∧ IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u ∧
        ContinuousOn x (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..t, (2 * u s - 1)) ∧
        IntervalIntegrable (fun t ↦ (x t) ^ 2 + u t * (1 - u t)) volume 0 1 ∧
        0 ≤ (∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t))) ∧
        (∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t))) < ε) ∧
      (∀ (x u : ℝ → ℝ), IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u →
        ContinuousOn x (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..t, (2 * u s - 1)) →
        IntervalIntegrable (fun t ↦ (x t) ^ 2 + u t * (1 - u t)) volume 0 1 ∧
          0 < ∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t))) := by
  refine ⟨fun ε hε ↦ ?_, fun x u hu hx_cont hx_sol ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    let N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    let S_N : Set ℝ := (fun t : ℝ ↦ Int.fract ((N : ℝ) * t)) ⁻¹' Iio (1 / 2)
    have hS_meas : MeasurableSet S_N :=
      (measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Iio
    let u_N : ℝ → ℝ := S_N.indicator (fun _ ↦ (1 : ℝ))
    let x_N : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * tentWave ((N : ℝ) * t)
    have hu_meas : Measurable u_N := measurable_const.indicator hS_meas
    have hu_mem : ∀ t : ℝ, u_N t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
      by_cases ht : t ∈ S_N <;> simp [u_N, ht]
    have hu_adm : IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 1 u_N :=
      ⟨hu_meas.aemeasurable, fun t _ ↦ hu_mem t⟩
    have hu_bin : ∀ t : ℝ, u_N t * (1 - u_N t) = 0 := fun t ↦ by
      by_cases ht : t ∈ S_N <;> simp [u_N, ht]
    have hu_vel : ∀ t : ℝ, 2 * u_N t - 1 = squareSign ((N : ℝ) * t) := fun t ↦ by
      by_cases ht : t ∈ S_N
      · have ht' : Int.fract ((N : ℝ) * t) < 1 / 2 := ht
        dsimp only [u_N]
        rw [Set.indicator_of_mem ht]
        dsimp [squareSign]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht').elim]
        norm_num
      · have ht' : ¬ Int.fract ((N : ℝ) * t) < 1 / 2 := ht
        dsimp only [u_N]
        rw [Set.indicator_of_notMem ht]
        dsimp [squareSign]
        rw [ite_eq_right_iff.mpr fun h ↦ (ht' h).elim]
        norm_num
    have hx_cont : Continuous x_N :=
      continuous_const.mul (continuous_tentWave.comp (continuous_const.mul continuous_id))
    have hx0 : x_N 0 = 0 := by simp [x_N, tentWave_zero]
    have hx_rderiv : ∀ s : ℝ, HasDerivWithinAt x_N (2 * u_N s - 1) (Ioi s) s := fun s ↦ by
      have hscale0 := ((hasDerivAt_id s).const_mul (N : ℝ)).hasDerivWithinAt (s := Ioi s)
      rw [mul_one] at hscale0
      have hscale : HasDerivWithinAt (fun r : ℝ ↦ (N : ℝ) * r) (N : ℝ) (Ioi s) s :=
        hscale0.congr (fun _ _ ↦ rfl) rfl
      have hmaps : MapsTo (fun r : ℝ ↦ (N : ℝ) * r) (Ioi s) (Ioi ((N : ℝ) * s)) :=
        fun r hr ↦ mul_lt_mul_of_pos_left hr hN_pos
      have hcomp :=
        ((hasDerivWithinAt_tentWave_Ioi ((N : ℝ) * s)).scomp s hscale hmaps).const_mul (N : ℝ)⁻¹
      have hval : (N : ℝ)⁻¹ * ((N : ℝ) • squareSign ((N : ℝ) * s)) = 2 * u_N s - 1 := by
        rw [smul_eq_mul, hu_vel s]; field_simp [hN_pos.ne']
      rw [hval] at hcomp
      exact hcomp.congr (fun _ _ ↦ rfl) rfl
    have hvel_int : ∀ t ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun s ↦ 2 * u_N s - 1) volume 0 t := by
      intro t ht
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      refine (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (((hu_meas.const_mul 2).sub measurable_const).aestronglyMeasurable) ?_
      filter_upwards with s
      rw [hu_vel s, Real.norm_eq_abs]
      dsimp [squareSign]
      split_ifs <;> norm_num
    have hx_sol : ∀ t ∈ Icc (0 : ℝ) 1, x_N t = ∫ s in (0 : ℝ)..t, (2 * u_N s - 1) := by
      intro t ht
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        hx_cont.continuousOn (fun s _ ↦ hx_rderiv s) (hvel_int t ht), hx0, sub_zero]
    have hcost_eq : (fun t ↦ (x_N t) ^ 2 + u_N t * (1 - u_N t)) = fun t ↦ (x_N t) ^ 2 := by
      ext t; rw [hu_bin t, add_zero]
    have hcost_iv :
        IntervalIntegrable (fun t ↦ (x_N t) ^ 2 + u_N t * (1 - u_N t)) volume 0 1 := by
      rw [hcost_eq]
      exact (hx_cont.pow 2).intervalIntegrable 0 1
    have hcost_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ((x_N t) ^ 2 + u_N t * (1 - u_N t)) := by
      rw [hcost_eq]
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hcost_le : (∫ t in (0 : ℝ)..1, ((x_N t) ^ 2 + u_N t * (1 - u_N t))) ≤
        1 / (4 * (N : ℝ) ^ 2) := by
      rw [hcost_eq]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (show IntervalIntegrable (fun t ↦ (x_N t) ^ 2) volume 0 1 from
          (hx_cont.pow 2).intervalIntegrable 0 1)
        (intervalIntegrable_const (c := 1 / (4 * (N : ℝ) ^ 2))) fun t _ ↦ by
          have hx_nn : 0 ≤ x_N t := mul_nonneg (inv_nonneg.mpr hN_pos.le)
            (tentWave_nonneg ((N : ℝ) * t))
          have hx_le : x_N t ≤ 1 / (2 * (N : ℝ)) := by
            calc x_N t ≤ (N : ℝ)⁻¹ * (1 / 2) :=
                  mul_le_mul_of_nonneg_left (tentWave_le_half _) (inv_nonneg.mpr hN_pos.le)
              _ = 1 / (2 * (N : ℝ)) := by ring
          have hsq : (x_N t) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hx_nn hx_le 2
          exact hsq.trans_eq (by ring)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono
    have hlt_eps : 1 / (4 * (N : ℝ) ^ 2) < ε := by
      have hN_gt : 1 / ε < (N : ℝ) := by
        dsimp [N]; push_cast; linarith
      have h4N : (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        nlinarith
      have hgt' : 1 / ε < 4 * (N : ℝ) ^ 2 := hN_gt.trans_le h4N
      have hmul : 1 < ε * (4 * (N : ℝ) ^ 2) := by
        have h1 := (div_lt_iff₀ hε).mp hgt'
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨x_N, u_N, hu_meas, hu_adm, hx_cont.continuousOn, hx_sol, hcost_iv, hcost_nn,
      hcost_le.trans_lt hlt_eps⟩
  · have hx_sq_int : IntegrableOn (fun t ↦ (x t) ^ 2) (Icc 0 1) :=
      (hx_cont.pow 2).integrableOn_Icc
    have hu_pen_int : IntegrableOn (fun t ↦ u t * (1 - u t)) (Icc 0 1) := by
      refine (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (hu.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hu.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h01 := hu.2 t ht
      rw [Real.norm_of_nonneg (mul_nonneg h01.1 (sub_nonneg.mpr h01.2))]
      nlinarith [h01.1, h01.2]
    have hJ_int : IntegrableOn (fun t ↦ (x t) ^ 2 + u t * (1 - u t)) (Icc 0 1) :=
      hx_sq_int.add hu_pen_int
    have hJ_iv : IntervalIntegrable (fun t ↦ (x t) ^ 2 + u t * (1 - u t)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hJ_int
    refine ⟨hJ_iv, ?_⟩
    by_contra hnot_pos
    push Not at hnot_pos
    have hx_sq_iv : IntervalIntegrable (fun t ↦ (x t) ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hx_sq_int
    have hsq_le_J : (∫ t in (0 : ℝ)..1, (x t) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t)) :=
      intervalIntegral.integral_mono_on zero_le_one hx_sq_iv hJ_iv fun t ht ↦ by
        have h01 := hu.2 t ht
        linarith [mul_nonneg h01.1 (sub_nonneg.mpr h01.2)]
    have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (x t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hsq_zero : (∫ t in (0 : ℝ)..1, (x t) ^ 2) = 0 := by linarith
    -- Continuity of x on [0, 1] and ∫_0^1 x^2 = 0 force x = 0 everywhere on [0, 1]:
    have hx_zero_all : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
      intro t₀ ht₀
      by_contra hne
      have habs_pos : 0 < |x t₀| := abs_pos.mpr hne
      obtain ⟨δ, hδ_pos, hδ_close⟩ := Metric.continuousWithinAt_iff.mp
        (hx_cont t₀ ht₀) (|x t₀| / 2) (half_pos habs_pos)
      set c : ℝ := max 0 (t₀ - δ / 2)
      set d : ℝ := min 1 (t₀ + δ / 2)
      have hc0 : 0 ≤ c := le_max_left _ _
      have hd1 : d ≤ 1 := min_le_left _ _
      have hct₀ : c ≤ t₀ := max_le ht₀.1 (by linarith)
      have ht₀d : t₀ ≤ d := le_min ht₀.2 (by linarith)
      have hcd_lt : c < d := by
        rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
        · have hc_eq : c = 0 := max_eq_left (by linarith)
          have hd_pos : 0 < d := lt_min zero_lt_one (by linarith)
          linarith
        · exact (max_lt ht0_pos (by linarith)).trans_le ht₀d
      have hlow_on : ∀ s ∈ Icc c d, (|x t₀| / 2) ^ 2 ≤ (x s) ^ 2 := by
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hs.1, hs.2.trans hd1⟩
        have hdist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right 0 (t₀ - δ / 2), min_le_right 1 (t₀ + δ / 2),
            hs.1, hs.2]
        have hx_d : |x s - x t₀| < |x t₀| / 2 := by
          simpa only [Real.dist_eq] using hδ_close hsI hdist
        have hx_lb : |x t₀| / 2 ≤ |x s| := by
          linarith [abs_sub_abs_le_abs_sub (x t₀) (x s), abs_sub_comm (x t₀) (x s)]
        have hsq := pow_le_pow_left₀ (by positivity) hx_lb 2
        rwa [sq_abs] at hsq
      have hx2_iv : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s → s ≤ 1 →
          IntervalIntegrable (fun t ↦ (x t) ^ 2) volume r s := fun hr hrs hs ↦
        (intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
          (((hx_cont.pow 2).mono (Icc_subset_Icc hr hs)).integrableOn_Icc (μ := volume))
      have hsub1 := intervalIntegral.integral_mono_on (μ := volume) hcd_lt.le
        (intervalIntegrable_const (c := (|x t₀| / 2) ^ 2))
        (hx2_iv hc0 hcd_lt.le hd1) hlow_on
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub1
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hx2_iv le_rfl hc0 (hct₀.trans ht₀.2)) (hx2_iv hc0 hcd_lt.le hd1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hx2_iv le_rfl (hc0.trans hcd_lt.le) hd1)
        (hx2_iv (hc0.trans hcd_lt.le) hd1 le_rfl)
      have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..c, (x t) ^ 2 :=
        intervalIntegral.integral_nonneg hc0 fun _ _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∫ t in d..1, (x t) ^ 2 :=
        intervalIntegral.integral_nonneg hd1 fun _ _ ↦ sq_nonneg _
      have hpos_mid : 0 < (d - c) * (|x t₀| / 2) ^ 2 :=
        mul_pos (sub_pos.mpr hcd_lt) (pow_pos (half_pos habs_pos) 2)
      linarith
    -- Differentiating x = 0 on (0, 1) against the Carathéodory velocity forces u = 1 / 2 a.e.:
    have hg_int : IntegrableOn (fun s ↦ 2 * u s - 1) (Icc 0 1) := by
      have hU_norm : ∀ w ∈ Icc (0 : ℝ) 1, ‖w‖ ≤ 1 := fun w hw ↦ by
        rw [Real.norm_of_nonneg hw.1]; exact hw.2
      exact ((hu.integrableOn hU_norm).const_mul 2).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hx0 : x 0 = 0 := hx_zero_all 0 (left_mem_Icc.mpr zero_le_one)
    have hae_vel : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x (2 * u t - 1) t :=
      ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hg_int).mpr fun t ht ↦ by rw [hx0, zero_add]; exact hx_sol t ht).2
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hnull0 : ({0} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
      have hnull1 : ({1} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
      filter_upwards [hnull0, hnull1] with t ht0 ht1 htIcc
      exact ⟨lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 ht1⟩
    have hae_half : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t = 1 / 2 := by
      filter_upwards [hae_vel, hae_Ioo] with t hderiv htIoo
      have hd0 : HasDerivAt x 0 t := by
        have hev0 : x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
          exact hx_zero_all s ⟨hs.1.le, hs.2.le⟩
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
      have hvel0 : 2 * u t - 1 = 0 := hderiv.unique hd0
      linarith
    have hcost_quarter : (∫ t in (0 : ℝ)..1, ((x t) ^ 2 + u t * (1 - u t))) = 1 / 4 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have heq_q : ∫ t in Ioc (0 : ℝ) 1, ((x t) ^ 2 + u t * (1 - u t)) =
          ∫ _ in Ioc (0 : ℝ) 1, (1 / 4 : ℝ) := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_half] with t ht htoc
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨htoc.1.le, htoc.2⟩
        rw [hx_zero_all t htI, ht htI]; norm_num
      rw [heq_q, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]
      norm_num
    linarith

end Benchmarks

end ODE
