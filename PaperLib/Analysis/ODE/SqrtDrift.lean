/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.OsgoodNonReachability
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Non-Lipschitz Square-Root Drift ODEs: Existence, Quadratic Escape, and Sharpness

This module establishes Peano-type existence and quadratic lower/upper escape bounds for forward
ordinary differential equations `X'(t) = V (X t) t` with `X(t) = 0` for `t ≤ T` when the drift `V`
satisfies one-sided square-root growth bounds `c * Real.sqrt x ≤ V x t ≤ C * Real.sqrt x`
(`0 < c ≤ C`):

1. **Explicit quadratic drift profile (`ODE.sqrtDriftProfile`)**:
   `ODE.sqrtDriftProfile c T t = (1 / 4 : ℝ) * c ^ 2 * (max (t - T) 0) ^ 2` with `_def`,
   `@[simp, grind =]` evaluation lemmas, nonnegativity, and everywhere differentiability solving
   `X'(t) = c * Real.sqrt (X t)` for `c ≥ 0`.
2. **Global drift existence (`ODE.exists_drift_sol_of_sqrt_bound`)**:
   for `V : ℝ → ℝ → ℝ` continuous on `[0, ∞) × ℝ` with `V 0 t = 0` and
   `c * √x ≤ V x t ≤ C * √x` (`0 < c ≤ C`), constructs an everywhere differentiable solution
   `X : ℝ → ℝ` with `X t = 0` for `t ≤ T`, `HasDerivAt X (V (X t) t) t` for all `t`, and the
   quadratic sandwich `(1 / 4) * c ^ 2 * (t - T) ^ 2 ≤ X t ≤ (1 / 4) * C ^ 2 * (t - T) ^ 2` for
   `t ≥ T`, via clamped Cauchy–Peano approximations `X_n(T) = 1 / (n + 1)` on `[T, T + n + 1]`,
   square-root differential comparison, diagonal Arzelà–Ascoli subsequence extraction, and passage
   to the limit in the Picard integral equation.
3. **Locally Lipschitz on `(0, ∞) × ℝ` (`ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz`)**:
   derives joint continuity on `[0, ∞) × ℝ` from local Lipschitz continuity on `(0, ∞) × ℝ` and
   vanishing / square-root domination at `x = 0`, deducing global drift existence.
4. **Box-restricted local existence (`ODE.exists_drift_sol_on_Icc_of_sqrt_bound`,
   `ODE.exists_local_drift_sol_of_sqrt_bound`)**:
   on a compact box `[0, R] × [T, T + δ]` (`R > 0`, `δ > 0`), extends `V` preserving the square-root
   bounds to obtain `T₁ ∈ (T, T + δ]` and a local solution staying inside `[0, R]` on `[T, T₁]`.
5. **Sharpness and non-vacuity witnesses**:
   - `ODE.eq_zero_of_local_linear_growth_drift` and `ODE.eq_zero_of_lipschitz_zero_drift`:
     if `V 0 t = 0` and `|V x t - V 0 t| ≤ L * |x|` locally near `x = 0`, any continuous
     solution starting at `X T = 0` vanishes identically on `[T, T₁]` (via
     `TauCeti.eq_zero_on_interval_of_deriv_le_mul` on `X(t)^2`);
   - `ODE.eq_zero_of_caratheodory_lipschitz_zero_drift`: `L¹`-in-time Carathéodory–Lipschitz
     zero-drift uniqueness via time reversal and `ODE.ne_zero_of_local_lipschitz_zero`;
   - `ODE.exists_nonautonomous_sqrt_drift_witness`: non-autonomous, non-Lipschitz-at-`0` witness
     jointly satisfying all hypotheses of `ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz`.

## Main declarations

* `ODE.sqrtDriftProfile`, `ODE.sqrtDriftProfile_def`, `ODE.sqrtDriftProfile_of_le`,
  `ODE.sqrtDriftProfile_of_lt`, `ODE.sqrtDriftProfile_of_ge`, `ODE.sqrtDriftProfile_self`,
  `ODE.sqrtDriftProfile_zero_left`, `ODE.sqrtDriftProfile_nonneg`,
  `ODE.hasDerivAt_sqrtDriftProfile`.
* `ODE.exists_drift_sol_of_sqrt_bound`.
* `ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz`.
* `ODE.exists_drift_sol_on_Icc_of_sqrt_bound`, `ODE.exists_local_drift_sol_of_sqrt_bound`.
* `ODE.eq_zero_of_local_linear_growth_drift`, `ODE.eq_zero_of_lipschitz_zero_drift`,
  `ODE.eq_zero_of_caratheodory_lipschitz_zero_drift`,
  `ODE.exists_nonautonomous_sqrt_drift_witness`.

## References

* Lucas Dahinden, Liang Jin, *On the causal discontinuity of Morse spacetimes*, arXiv:2402.16571
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Explicit Quadratic Drift Profile -/

section DriftProfile

/-- The canonical quadratic square-root drift profile
`t ↦ (1 / 4 : ℝ) * c ^ 2 * (max (t - T) 0) ^ 2`, which vanishes on `(-∞, T]` and solves
`X'(t) = c * Real.sqrt (X t)` everywhere on `ℝ` whenever `0 ≤ c`. -/
noncomputable def sqrtDriftProfile (c T t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * c ^ 2 * (max (t - T) 0) ^ 2

/-- Defining equality for `ODE.sqrtDriftProfile`. -/
theorem sqrtDriftProfile_def (c T t : ℝ) :
    sqrtDriftProfile c T t = (1 / 4 : ℝ) * c ^ 2 * (max (t - T) 0) ^ 2 := rfl

@[simp, grind =]
theorem sqrtDriftProfile_of_le {c T t : ℝ} (ht : t ≤ T) : sqrtDriftProfile c T t = 0 := by
  simp [sqrtDriftProfile, max_eq_right (sub_nonpos.mpr ht)]

@[simp, grind =]
theorem sqrtDriftProfile_of_lt {c T t : ℝ} (ht : T < t) :
    sqrtDriftProfile c T t = (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 := by
  simp [sqrtDriftProfile, max_eq_left (sub_nonneg.mpr ht.le)]

/-- Evaluation of `ODE.sqrtDriftProfile` for `T ≤ t`. -/
theorem sqrtDriftProfile_of_ge {c T t : ℝ} (ht : T ≤ t) :
    sqrtDriftProfile c T t = (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 := by
  simp [sqrtDriftProfile, max_eq_left (sub_nonneg.mpr ht)]

/-- `ODE.sqrtDriftProfile` vanishes at the transition time `T`. -/
theorem sqrtDriftProfile_self (c T : ℝ) : sqrtDriftProfile c T T = 0 := by simp

@[simp, grind =]
theorem sqrtDriftProfile_zero_left (T t : ℝ) : sqrtDriftProfile 0 T t = 0 := by
  simp [sqrtDriftProfile]

/-- `ODE.sqrtDriftProfile` is everywhere nonnegative. -/
theorem sqrtDriftProfile_nonneg (c T t : ℝ) : 0 ≤ sqrtDriftProfile c T t := by
  rw [sqrtDriftProfile_def]
  positivity

/-- For `c ≥ 0`, `ODE.sqrtDriftProfile c T` is everywhere differentiable and solves
`X'(t) = c * Real.sqrt (X t)`. -/
theorem hasDerivAt_sqrtDriftProfile {c : ℝ} (hc : 0 ≤ c) (T t : ℝ) :
    HasDerivAt (sqrtDriftProfile c T) (c * Real.sqrt (sqrtDriftProfile c T t)) t := by
  rcases lt_trichotomy t T with ht | rfl | ht
  · have hcongr : sqrtDriftProfile c T =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hu ↦ sqrtDriftProfile_of_le hu.le
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcongr).congr_deriv ?_
    simp [sqrtDriftProfile_of_le ht.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [sqrtDriftProfile_self, Real.sqrt_zero, mul_zero, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm (fun u ↦ ?_)
      (by simpa only [Real.norm_eq_abs, abs_zero, mul_zero] using
        ((continuous_abs.tendsto (0 : ℝ)).const_mul
          ((1 / 4 : ℝ) * c ^ 2)).mono_left nhdsWithin_le_nhds)
    by_cases hu : u = 0
    · simp [hu]
    · simp only [sqrtDriftProfile_def, add_sub_cancel_left]
      have hmax : (max u 0) ^ 2 ≤ u ^ 2 := by
        rcases le_total u 0 with hle | hge
        · rw [max_eq_right hle, zero_pow two_ne_zero]; exact sq_nonneg u
        · rw [max_eq_left hge]
      rw [Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * c ^ 2 * (max u 0) ^ 2)]
      calc |u|⁻¹ * ((1 / 4 : ℝ) * c ^ 2 * (max u 0) ^ 2)
          ≤ |u|⁻¹ * ((1 / 4 : ℝ) * c ^ 2 * u ^ 2) := by gcongr
        _ = (1 / 4 : ℝ) * c ^ 2 * |u| := by
            have hu2 : u ^ 2 = |u| * |u| := by rw [← sq_abs u, sq]
            rw [hu2]; field_simp [abs_ne_zero.mpr hu]
  · have hcongr : sqrtDriftProfile c T =ᶠ[𝓝 t] fun u ↦ (1 / 4 : ℝ) * c ^ 2 * (u - T) ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ sqrtDriftProfile_of_lt hu
    have hd := (((hasDerivAt_id t).sub_const T).fun_pow 2).const_mul ((1 / 4 : ℝ) * c ^ 2)
    refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [sqrtDriftProfile_of_lt ht]
    have hsq : (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 = ((1 / 2 : ℝ) * c * (t - T)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hc) (sub_nonneg.mpr ht.le))]
    norm_num; ring

end DriftProfile

/-! ### 2. Global Drift Existence via Clamped Peano and Diagonal Arzelà–Ascoli -/

section GlobalExistence

private lemma exists_approx_sqrt_drift_sol {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ))
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) (n : ℕ) :
    let M : ℝ := (n : ℝ) + 1
    let x₀ : ℝ := 1 / M
    ∃ α : ℝ → ℝ, Continuous α ∧ α T = x₀ ∧
      (∀ t ∈ Icc T (T + M),
        (Real.sqrt x₀ + (c / 2) * (t - T)) ^ 2 ≤ α t ∧
          α t ≤ (Real.sqrt x₀ + (C / 2) * (t - T)) ^ 2) ∧
      (∀ t ∈ Icc T (T + M), HasDerivWithinAt α (V (α t) t) (Icc T (T + M)) t) := by
  intro M x₀
  have hM_pos : 0 < M := by positivity
  have hC_pos : 0 < C := hc.trans_le hC
  let R : ℝ := (1 + (C / 2) * M) ^ 2
  have hR_nonneg : 0 ≤ R := sq_nonneg _
  let clamp : ℝ → ℝ := fun x ↦ (projIcc 0 R hR_nonneg x : ℝ)
  have hclamp_cont : Continuous clamp := continuous_subtypeVal.comp continuous_projIcc
  have hclamp_mem (x : ℝ) : clamp x ∈ Icc 0 R := (projIcc 0 R hR_nonneg x).property
  let f : ℝ → ℝ → ℝ := fun t x ↦ V (clamp x) t
  let L : ℝ := C * Real.sqrt R
  have hL_nn : 0 ≤ L := mul_nonneg hC_pos.le (Real.sqrt_nonneg R)
  have hmul : L * max (T + M - T) (T - T) ≤ L * M := by
    rw [show T + M - T = M by ring, sub_self, max_eq_left hM_pos.le]
  have hf_cont : ContinuousOn (uncurry f) (Icc T (T + M) ×ˢ closedBall x₀ (L * M)) :=
    hV_cont.comp ((hclamp_cont.comp continuous_snd).prodMk continuous_fst).continuousOn
      fun p _ ↦ ⟨(hclamp_mem p.2).1, mem_univ _⟩
  have hf_bound : ∀ t ∈ Icc T (T + M), ∀ x ∈ closedBall x₀ (L * M), ‖f t x‖ ≤ L := by
    intro t _ x _
    have hy := hclamp_mem x
    have hVb := hV_bound (clamp x) hy.1 t
    rw [Real.norm_of_nonneg ((mul_nonneg hc.le (Real.sqrt_nonneg _)).trans hVb.1)]
    exact hVb.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2) hC_pos.le)
  obtain ⟨α, hα_cont, hα_T, -, hα_deriv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := f) (tmin := T) (tmax := T + M) (t₀ := T) (a := L * M) (L := L) (x₀ := x₀)
      ⟨le_rfl, by linarith⟩ (mul_nonneg hL_nn hM_pos.le) hL_nn hmul hf_cont hf_bound
  have hα_mono : MonotoneOn α (Icc T (T + M)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T (T + M)) hα_cont.continuousOn
      (f' := fun t ↦ f t (α t)) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hα_deriv t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [interior_Icc]
      exact fun t _ ↦
        (mul_nonneg hc.le (Real.sqrt_nonneg _)).trans (hV_bound _ (hclamp_mem (α t)).1 t).1
  have hα_pos : ∀ t ∈ Icc T (T + M), 0 < α t := fun t ht ↦ by
    have hx₀_pos : 0 < x₀ := div_pos one_pos hM_pos
    exact hx₀_pos.trans_le (hα_T ▸ hα_mono ⟨le_rfl, by linarith⟩ ht ht.1)
  have hα_upper_sqrt : ∀ t ∈ Icc T (T + M), Real.sqrt (α t) ≤ Real.sqrt x₀ + (C / 2) * (t - T) := by
    let φ : ℝ → ℝ := fun t ↦ (C / 2) * (t - T) - Real.sqrt (α t)
    have hφ_cont : ContinuousOn φ (Icc T (T + M)) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).sub
        (Real.continuous_sqrt.comp hα_cont)).continuousOn
    have hφ_mono : MonotoneOn φ (Icc T (T + M)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T (T + M)) hφ_cont
        (f' := fun t ↦ C / 2 - f t (α t) / (2 * Real.sqrt (α t))) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        have hdα := (hα_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        have hdu := hdα.sqrt (hα_pos t (Ioo_subset_Icc_self ht)).ne'
        exact (((((hasDerivAt_id' t).sub_const T).const_mul (C / 2)).sub hdu).congr_deriv
          (by ring)).hasDerivWithinAt
      · rw [interior_Icc]
        intro t ht
        have hpt : 0 < α t := hα_pos t (Ioo_subset_Icc_self ht)
        have hclamp_le : clamp (α t) ≤ α t := by
          dsimp [clamp]; rw [coe_projIcc]; exact max_le hpt.le (min_le_right _ _)
        have hf_le : f t (α t) ≤ C * Real.sqrt (α t) :=
          (hV_bound _ (hclamp_mem _).1 t).2.trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hclamp_le) hC_pos.le)
        have hdiv_le : f t (α t) / (2 * Real.sqrt (α t)) ≤ C / 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc f t (α t) ≤ C * Real.sqrt (α t) := hf_le
            _ = (C / 2) * (2 * Real.sqrt (α t)) := by ring
        linarith
    intro t ht
    have hle := hφ_mono ⟨le_rfl, by linarith⟩ ht ht.1
    dsimp [φ] at hle; rw [sub_self, mul_zero, zero_sub, hα_T] at hle; linarith
  have hα_upper : ∀ t ∈ Icc T (T + M), α t ≤ (Real.sqrt x₀ + (C / 2) * (t - T)) ^ 2 := fun t ht ↦ by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hα_upper_sqrt t ht) 2
    rwa [Real.sq_sqrt (hα_pos t ht).le] at hsq
  have hα_mem_R : ∀ t ∈ Icc T (T + M), α t ∈ Icc 0 R := fun t ht ↦ by
    refine ⟨(hα_pos t ht).le, (hα_upper t ht).trans ?_⟩
    have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx₀_le : x₀ ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
    have hsqrt_le : Real.sqrt x₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hx₀_le
    have htM : t - T ≤ M := by linarith [ht.2]
    have htT : 0 ≤ t - T := sub_nonneg.mpr ht.1
    exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
  have hα_deriv_V : ∀ t ∈ Icc T (T + M), HasDerivWithinAt α (V (α t) t) (Icc T (T + M)) t := by
    intro t ht
    have hcl : clamp (α t) = α t := congrArg Subtype.val (projIcc_of_mem hR_nonneg (hα_mem_R t ht))
    simpa only [f, hcl] using hα_deriv t ht
  have hα_lower_sqrt : ∀ t ∈ Icc T (T + M), Real.sqrt x₀ + (c / 2) * (t - T) ≤ Real.sqrt (α t) := by
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (α t) - (c / 2) * (t - T)
    have hψ_cont : ContinuousOn ψ (Icc T (T + M)) :=
      ((Real.continuous_sqrt.comp hα_cont).sub
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hψ_mono : MonotoneOn ψ (Icc T (T + M)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T (T + M)) hψ_cont
        (f' := fun t ↦ V (α t) t / (2 * Real.sqrt (α t)) - c / 2) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        have hdα := (hα_deriv_V t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        have hdu := hdα.sqrt (hα_pos t (Ioo_subset_Icc_self ht)).ne'
        exact ((hdu.sub (((hasDerivAt_id' t).sub_const T).const_mul (c / 2))).congr_deriv
          (by ring)).hasDerivWithinAt
      · rw [interior_Icc]
        intro t ht
        have hpt : 0 < α t := hα_pos t (Ioo_subset_Icc_self ht)
        have hle_div : c / 2 ≤ V (α t) t / (2 * Real.sqrt (α t)) := by
          rw [le_div_iff₀ (by positivity)]
          calc (c / 2) * (2 * Real.sqrt (α t)) = c * Real.sqrt (α t) := by ring
            _ ≤ V (α t) t := (hV_bound (α t) hpt.le t).1
        linarith
    intro t ht
    have hle := hψ_mono ⟨le_rfl, by linarith⟩ ht ht.1
    dsimp [ψ] at hle; rw [sub_self, mul_zero, sub_zero, hα_T] at hle; linarith
  refine ⟨α, hα_cont, hα_T, fun t ht ↦ ⟨?_, hα_upper t ht⟩, hα_deriv_V⟩
  have htT : 0 ≤ t - T := sub_nonneg.mpr ht.1
  have hsq := pow_le_pow_left₀ (by positivity) (hα_lower_sqrt t ht) 2
  rwa [Real.sq_sqrt (hα_pos t ht).le] at hsq

private lemma exists_subseq_tendstoUniformly_Icc {a b R : ℝ} (L : ℝ≥0)
    {u : ℕ → ℝ → ℝ} (hu_cont : ∀ n, Continuous (u n))
    (hu_mem : ∀ n, ∀ t ∈ Icc a b, u n t ∈ Icc (0 : ℝ) R)
    (hu_lip : ∀ n, LipschitzOnWith L (u n) (Icc a b)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : C(Icc a b, ℝ),
      TendstoUniformly (fun k (t : Icc a b) ↦ u (ψ k) t.val) g atTop := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → C(Icc a b, ℝ) := fun n ↦ ⟨fun t ↦ u n t.val, (hu_cont n).comp continuous_subtypeVal⟩
  have hF_lip : ∀ n, LipschitzWith L (F n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦
        (hu_lip n).dist_le_mul t₁.val t₁.property t₂.val t₂.property
  have hF_equi : Equicontinuous fun n ↦ ⇑(F n) :=
    (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(F n)) L hF_lip).equicontinuous
  obtain ⟨g, -, ψ, hψ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi fun t ↦
      ⟨Icc 0 R, isCompact_Icc, fun n ↦ hu_mem n t.val t.property⟩).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  exact ⟨ψ, hψ, g, ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim⟩

private lemma exists_diag_subseq_tendstoUniformly {T : ℝ} {u : ℕ → ℝ → ℝ}
    (hstep : ∀ M : ℕ, ∀ α : ℕ → ℕ, StrictMono α →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : C(Icc T (T + ((M : ℝ) + 1)), ℝ),
        TendstoUniformly (fun k (t : Icc T (T + ((M : ℝ) + 1))) ↦ u (α (ψ k)) t.val) g atTop) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ M : ℕ, ∃ g : C(Icc T (T + ((M : ℝ) + 1)), ℝ),
      TendstoUniformly (fun k (t : Icc T (T + ((M : ℝ) + 1))) ↦ u (d k) t.val) g atTop := by
  classical
  let next (M : ℕ) (α : {f : ℕ → ℕ // StrictMono f}) : {f : ℕ → ℕ // StrictMono f} :=
    let h := hstep M α.val α.property
    ⟨α.val ∘ Classical.choose h, α.property.comp (Classical.choose_spec h).1⟩
  let seq : ℕ → {f : ℕ → ℕ // StrictMono f} := Nat.rec ⟨id, strictMono_id⟩ next
  have hseq_sub : ∀ M n, ∃ β : ℕ → ℕ, StrictMono β ∧ (seq (M + n)).val = (seq M).val ∘ β := by
    intro M n
    induction n with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ n ih =>
      obtain ⟨β, hβ, heq⟩ := ih
      let ψ := Classical.choose (hstep (M + n) (seq (M + n)).val (seq (M + n)).property)
      have hψ := (Classical.choose_spec (hstep (M + n) (seq (M + n)).val (seq (M + n)).property)).1
      have hnext : (seq (M + (n + 1))).val = (seq (M + n)).val ∘ ψ := rfl
      rw [hnext, heq, Function.comp_assoc]
      exact ⟨β ∘ ψ, hβ.comp hψ, rfl⟩
  let d : ℕ → ℕ := fun k ↦ (seq (k + 1)).val k
  have hd_mono : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let ψ := Classical.choose (hstep (k + 1) (seq (k + 1)).val (seq (k + 1)).property)
    have hψ := (Classical.choose_spec (hstep (k + 1) (seq (k + 1)).val (seq (k + 1)).property)).1
    exact (seq (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k) (hψ.id_le (k + 1)))
  refine ⟨d, hd_mono, fun M ↦ ?_⟩
  obtain ⟨g, hg⟩ := (Classical.choose_spec (hstep M (seq M).val (seq M).property)).2
  refine ⟨g, ?_⟩
  have htail : TendstoUniformly (fun k (t : Icc T (T + ((M : ℝ) + 1))) ↦ u (d (M + k)) t.val) g
      atTop := by
    have hsub_seq : ∀ k, ∃ m, k + M ≤ m ∧ d (M + k) = (seq (M + 1)).val m := by
      intro k
      obtain ⟨β, hβ, heq⟩ := hseq_sub (M + 1) k
      have heq' : d (M + k) = (seq (M + 1)).val (β (M + k)) := by
        change (seq (M + k + 1)).val (M + k) = _; rw [show M + k + 1 = M + 1 + k by omega, heq]; rfl
      have hle : M + k ≤ β (M + k) := hβ.id_le (M + k)
      exact ⟨β (M + k), by omega, heq'⟩
    choose σ hσ_ge hσ_eq using hsub_seq
    have hσ_top : Tendsto σ atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_add_right k M) (hσ_ge k)) tendsto_id
    have hseqM : (seq (M + 1)).val =
        (seq M).val ∘ Classical.choose (hstep M (seq M).val (seq M).property) := rfl
    rw [Metric.tendstoUniformly_iff] at hg ⊢
    intro ε hε
    filter_upwards [hσ_top.eventually (hg ε hε)] with k hk t
    rw [hσ_eq k, hseqM]; exact hk t
  rw [Metric.tendstoUniformly_iff] at htail ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail ε hε)
  refine eventually_atTop.mpr ⟨N + M, fun k hk t ↦ ?_⟩
  simpa only [show M + (k - M) = k by omega] using hN (k - M) (by omega) t

private lemma tendsto_one_div_succ_of_strictMono {d : ℕ → ℕ} (hd : StrictMono d) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((d k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun k ↦ by exact_mod_cast le_trans (hd.id_le k) (Nat.le_succ _))
      tendsto_natCast_atTop_atTop)

private lemma tendsto_integral_V_of_tendstoUniformly {V : ℝ → ℝ → ℝ} {T b R : ℝ}
    (hb : T ≤ b) (hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ))
    {u : ℕ → ℝ → ℝ} {X : ℝ → ℝ}
    (hu_mem : ∀ᶠ k in atTop, ∀ s ∈ Icc T b, u k s ∈ Icc 0 R)
    (hX_mem : ∀ s ∈ Icc T b, X s ∈ Icc 0 R)
    (hu_cont : ∀ᶠ k in atTop, ContinuousOn (u k) (Icc T b))
    (hX_cont : ContinuousOn X (Icc T b))
    (hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc T b, dist (X s) (u k s) < ε)
    {t : ℝ} (ht : t ∈ Icc T b) :
    Tendsto (fun k ↦ ∫ s in T..t, V (u k s) s) atTop (𝓝 (∫ s in T..t, V (X s) s)) := by
  have hK_comp : IsCompact (Icc (0 : ℝ) R ×ˢ Icc T b) := isCompact_Icc.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous
    (hV_cont.mono (prod_mono (fun _ hx ↦ hx.1) (fun _ _ ↦ mem_univ _)))
  rw [Metric.uniformContinuousOn_iff] at huc
  have hX_int : IntervalIntegrable (fun s ↦ V (X s) s) volume T t :=
    ((hV_cont.comp (hX_cont.prodMk continuousOn_id) fun s hs ↦ ⟨(hX_mem s hs).1, mem_univ _⟩).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (b - T + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨δ, hδ, huc_δ⟩ := huc ε' hε'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_mem.and (hu_cont.and (hunif δ hδ)))
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases hN k hk with ⟨hk_mem, hk_cont, hk_dist⟩
  have hk_int : IntervalIntegrable (fun s ↦ V (u k s) s) volume T t :=
    ((hV_cont.comp (hk_cont.prodMk continuousOn_id) fun s hs ↦ ⟨(hk_mem s hs).1, mem_univ _⟩).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hk_int hX_int]
  have hsub_le : |∫ s in T..t, (V (u k s) s - V (X s) s)| ≤ ε' * |t - T| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc T b := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ uIoc_subset_uIcc hs)
    have hdp : dist (u k s, s) (X s, s) < δ := by
      simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rw [dist_comm]; exact hk_dist s hs'
    rw [← dist_eq_norm]
    exact (huc_δ (u k s, s) ⟨hk_mem s hs', hs'⟩ (X s, s) ⟨hX_mem s hs', hs'⟩ hdp).le
  have ht_le : |t - T| ≤ b - T := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  calc |∫ s in T..t, (V (u k s) s - V (X s) s)|
      ≤ ε' * |t - T| := hsub_le
    _ ≤ ε' * (b - T) := mul_le_mul_of_nonneg_left ht_le hε'.le
    _ < ε' * (b - T + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma approx_mem_Icc {u : ℝ → ℝ} {T b x₀ C M : ℝ}
    (hx₀1 : x₀ ≤ 1) (hC : 0 ≤ C) (hb : b = T + M)
    (hbnd : ∀ t ∈ Icc T (T + M), u t ≤ (Real.sqrt x₀ + (C / 2) * (t - T)) ^ 2)
    (hnn : ∀ t ∈ Icc T b, 0 ≤ u t) {t : ℝ} (ht : t ∈ Icc T b) :
    u t ∈ Icc (0 : ℝ) ((1 + (C / 2) * M) ^ 2) := by
  have hsqrt : Real.sqrt x₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hx₀1
  have htM : t - T ≤ M := by linarith [ht.2, hb]
  have htT : 0 ≤ t - T := sub_nonneg.mpr ht.1
  exact ⟨hnn t ht, (hbnd t ⟨ht.1, ht.2.trans_eq hb⟩).trans
    (pow_le_pow_left₀ (by positivity) (by gcongr) 2)⟩

private lemma approx_subseq_step {V : ℝ → ℝ → ℝ} {T c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x)
    {u : ℕ → ℝ → ℝ} (hu_cont : ∀ n, Continuous (u n))
    (hu_bounds : ∀ n : ℕ, ∀ t ∈ Icc T (T + ((n : ℝ) + 1)),
      (Real.sqrt (1 / ((n : ℝ) + 1)) + (c / 2) * (t - T)) ^ 2 ≤ u n t ∧
        u n t ≤ (Real.sqrt (1 / ((n : ℝ) + 1)) + (C / 2) * (t - T)) ^ 2)
    (hu_deriv : ∀ n : ℕ, ∀ t ∈ Icc T (T + ((n : ℝ) + 1)),
      HasDerivWithinAt (u n) (V (u n t) t) (Icc T (T + ((n : ℝ) + 1))) t)
    (M : ℕ) {α : ℕ → ℕ} (hα : StrictMono α) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : C(Icc T (T + ((M : ℝ) + 1)), ℝ),
      TendstoUniformly (fun k (t : Icc T (T + ((M : ℝ) + 1))) ↦ u (α (ψ k)) t.val) g atTop := by
  have hC_pos : 0 < C := hc.trans_le hC
  let b : ℝ := T + ((M : ℝ) + 1)
  let R : ℝ := (1 + (C / 2) * ((M : ℝ) + 1)) ^ 2
  let L : ℝ := C * (1 + (C / 2) * ((M : ℝ) + 1))
  have hL_nn : 0 ≤ L := by positivity
  let v : ℕ → ℝ → ℝ := fun k ↦ u (α (k + M))
  have hsub : ∀ k, Icc T b ⊆ Icc T (T + ((α (k + M) : ℝ) + 1)) := fun k ↦ by
    have hkM : M ≤ α (k + M) := le_trans (Nat.le_add_left M k) (hα.id_le (k + M))
    dsimp [b]; exact Icc_subset_Icc_right (by gcongr)
  have hv_mem : ∀ k, ∀ t ∈ Icc T b, v k t ∈ Icc (0 : ℝ) R := fun k t ht ↦
    approx_mem_Icc
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (α (k + M))]) (by positivity))
      hC_pos.le rfl (fun s hs ↦ (hu_bounds (α (k + M)) s (hsub k hs)).2)
      (fun s hs ↦ (sq_nonneg _).trans (hu_bounds (α (k + M)) s (hsub k hs)).1) ht
  have hv_lip : ∀ k, LipschitzOnWith (Real.toNNReal L) (v k) (Icc T b) := fun k ↦ by
    refine (convex_Icc T b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ V (v k t) t)
      (fun t ht ↦ (hu_deriv (α (k + M)) t (hsub k ht)).mono (hsub k)) fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L hL_nn]
    have hm := hv_mem k t ht
    have hVb := hV_bound (v k t) hm.1 t
    rw [abs_of_nonneg ((mul_nonneg hc.le (Real.sqrt_nonneg _)).trans hVb.1)]
    calc V (v k t) t ≤ C * Real.sqrt (v k t) := hVb.2
      _ ≤ C * Real.sqrt R := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.2) hC_pos.le
      _ = L := by rw [Real.sqrt_sq (by positivity)]
  obtain ⟨ψ₀, hψ₀, g, hg⟩ := exists_subseq_tendstoUniformly_Icc (Real.toNNReal L)
    (fun k ↦ hu_cont (α (k + M))) hv_mem hv_lip
  exact ⟨fun k ↦ ψ₀ k + M, hψ₀.add_const M, g, hg⟩

private lemma exists_diag_limit_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ))
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ u : ℕ → ℝ → ℝ, ∃ d : ℕ → ℕ, ∃ X : ℝ → ℝ, StrictMono d ∧ (∀ n, Continuous (u n)) ∧
      (∀ n, u n T = 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∀ t ∈ Icc T (T + ((n : ℝ) + 1)),
        (Real.sqrt (1 / ((n : ℝ) + 1)) + (c / 2) * (t - T)) ^ 2 ≤ u n t ∧
          u n t ≤ (Real.sqrt (1 / ((n : ℝ) + 1)) + (C / 2) * (t - T)) ^ 2) ∧
      (∀ n : ℕ, ∀ t ∈ Icc T (T + ((n : ℝ) + 1)),
        HasDerivWithinAt (u n) (V (u n t) t) (Icc T (T + ((n : ℝ) + 1))) t) ∧
      (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
        X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) ∧
      (∀ M : ℕ, ContinuousOn X (Icc T (T + ((M : ℝ) + 1))) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc T (T + ((M : ℝ) + 1)), dist (X s) (u (d k) s) < ε) := by
  classical
  choose u hu_cont hu_T hu_bounds hu_deriv using
    exists_approx_sqrt_drift_sol T hc hC hV_cont hV_bound
  obtain ⟨d, hd_mono, hg_all⟩ := exists_diag_subseq_tendstoUniformly fun M _ hα ↦
    approx_subseq_step hc hC hV_bound hu_cont hu_bounds hu_deriv M hα
  choose g hg_unif using hg_all
  have hg_agree : ∀ M₁ M₂ : ℕ, ∀ t (ht₁ : t ∈ Icc T (T + ((M₁ : ℝ) + 1)))
      (ht₂ : t ∈ Icc T (T + ((M₂ : ℝ) + 1))), g M₁ ⟨t, ht₁⟩ = g M₂ ⟨t, ht₂⟩ :=
    fun M₁ M₂ t ht₁ ht₂ ↦ tendsto_nhds_unique ((hg_unif M₁).tendsto_at ⟨t, ht₁⟩)
      ((hg_unif M₂).tendsto_at ⟨t, ht₂⟩)
  let X : ℝ → ℝ := fun t ↦
    if ht : T ≤ t then
      g (Nat.floor (t - T)) ⟨t, ht, by linarith [Nat.lt_floor_add_one (t - T)]⟩
    else 0
  have hX_eq : ∀ M : ℕ, ∀ t (ht : t ∈ Icc T (T + ((M : ℝ) + 1))), X t = g M ⟨t, ht⟩ := by
    intro M t ht; dsimp only [X]; split_ifs with h
    · exact hg_agree _ M t _ ht
    · exact False.elim (h ht.1)
  have hX_T : X T = 0 := by
    have hT0 : T ∈ Icc T (T + ((0 : ℕ) + 1 : ℝ)) := ⟨le_rfl, by norm_num⟩
    rw [hX_eq 0 T hT0]
    have hlim_eps : Tendsto (fun k ↦ u (d k) T) atTop (𝓝 0) := by
      simp_rw [hu_T]; exact tendsto_one_div_succ_of_strictMono hd_mono
    exact tendsto_nhds_unique ((hg_unif 0).tendsto_at ⟨T, hT0⟩) hlim_eps
  have hX_le_T : ∀ t ≤ T, X t = 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · exact hX_T
    · simp [X, not_le.mpr hlt]
  have hX_bounds : ∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
      X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2 := by
    intro t ht
    let M : ℕ := Nat.floor (t - T)
    have htM : t ∈ Icc T (T + ((M : ℝ) + 1)) := ⟨ht, by linarith [Nat.lt_floor_add_one (t - T)]⟩
    have hlim_X : Tendsto (fun k ↦ u (d k) t) atTop (𝓝 (X t)) := by
      rw [hX_eq M t htM]; exact (hg_unif M).tendsto_at ⟨t, htM⟩
    have hlim_eps : Tendsto (fun k ↦ Real.sqrt (1 / ((d k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_one_div_succ_of_strictMono hd_mono)
    have hmem_dk : ∀ k ≥ M, t ∈ Icc T (T + ((d k : ℝ) + 1)) := fun k hk ↦
      ⟨htM.1, htM.2.trans (by have : M ≤ d k := hk.trans (hd_mono.id_le k); gcongr)⟩
    have hlim_low : Tendsto (fun k ↦ (Real.sqrt (1 / ((d k : ℝ) + 1)) + (c / 2) * (t - T)) ^ 2)
        atTop (𝓝 ((1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2)) := by
      convert (hlim_eps.add_const ((c / 2) * (t - T))).pow 2 using 2; ring
    have hlim_upp : Tendsto (fun k ↦ (Real.sqrt (1 / ((d k : ℝ) + 1)) + (C / 2) * (t - T)) ^ 2)
        atTop (𝓝 ((1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2)) := by
      convert (hlim_eps.add_const ((C / 2) * (t - T))).pow 2 using 2; ring
    exact ⟨le_of_tendsto_of_tendsto hlim_low hlim_X
        (eventually_atTop.mpr ⟨M, fun k hk ↦ (hu_bounds (d k) t (hmem_dk k hk)).1⟩),
      le_of_tendsto_of_tendsto hlim_X hlim_upp
        (eventually_atTop.mpr ⟨M, fun k hk ↦ (hu_bounds (d k) t (hmem_dk k hk)).2⟩)⟩
  have hX_nonneg : ∀ t, 0 ≤ X t := fun t ↦ by
    rcases le_total t T with ht | ht
    · rw [hX_le_T t ht]
    · exact (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2).trans (hX_bounds t ht).1
  refine ⟨u, d, X, hd_mono, hu_cont, hu_T, hu_bounds, hu_deriv, hX_nonneg, hX_le_T, hX_bounds,
    fun M ↦ ⟨?_, fun ε hε ↦ ?_⟩⟩
  · have hb_ge : T ≤ T + ((M : ℝ) + 1) := by linarith
    have hproj : Continuous (fun s ↦ g M (projIcc T (T + ((M : ℝ) + 1)) hb_ge s)) :=
      (g M).continuous.comp continuous_projIcc
    refine hproj.continuousOn.congr fun s hs ↦ ?_
    dsimp only; rw [projIcc_of_mem hb_ge hs, hX_eq M s hs]
  · filter_upwards [(Metric.tendstoUniformly_iff.mp (hg_unif M)) ε hε] with k hk s hs
    simpa only [hX_eq M s hs] using hk ⟨s, hs⟩

private lemma exists_drift_sol_picard_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ))
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ X : ℝ → ℝ, (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
        X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) ∧
      (∀ M : ℕ, ContinuousOn X (Icc T (T + ((M : ℝ) + 1))) ∧
        ∀ t ∈ Icc T (T + ((M : ℝ) + 1)), X t = ∫ s in T..t, V (X s) s) := by
  have hC_pos : 0 < C := hc.trans_le hC
  obtain ⟨u, d, X, hd_mono, hu_cont, hu_T, hu_bounds, hu_deriv,
      hX_nonneg, hX_le_T, hX_bounds, hX_lim⟩ :=
    exists_diag_limit_of_sqrt_bound T hc hC hV_cont hV_bound
  refine ⟨X, hX_nonneg, hX_le_T, hX_bounds, fun M ↦ ?_⟩
  obtain ⟨hX_cont, hunif⟩ := hX_lim M
  refine ⟨hX_cont, fun t ht ↦ ?_⟩
  let b : ℝ := T + ((M : ℝ) + 1)
  let R : ℝ := (1 + (C / 2) * ((M : ℝ) + 1)) ^ 2
  have hu_mem : ∀ᶠ k in atTop, ∀ s ∈ Icc T b, u (d k) s ∈ Icc (0 : ℝ) R := by
    refine eventually_atTop.mpr ⟨M, fun k hk s hs ↦ ?_⟩
    have hkM : M ≤ d k := hk.trans (hd_mono.id_le k)
    have hsub : Icc T b ⊆ Icc T (T + ((d k : ℝ) + 1)) := by
      dsimp [b]; exact Icc_subset_Icc_right (by gcongr)
    exact approx_mem_Icc
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (d k)]) (by positivity))
      hC_pos.le rfl (fun r hr ↦ (hu_bounds (d k) r (hsub hr)).2)
      (fun r hr ↦ (sq_nonneg _).trans (hu_bounds (d k) r (hsub hr)).1) hs
  have hX_mem : ∀ s ∈ Icc T b, X s ∈ Icc (0 : ℝ) R := fun s hs ↦ by
    refine ⟨hX_nonneg s, (hX_bounds s hs.1).2.trans ?_⟩
    have hsM : s - T ≤ (M : ℝ) + 1 := by linarith [hs.2]
    have hC2 : 0 ≤ C / 2 := by positivity
    calc (1 / 4 : ℝ) * C ^ 2 * (s - T) ^ 2 = ((C / 2) * (s - T)) ^ 2 := by ring
      _ ≤ (1 + (C / 2) * ((M : ℝ) + 1)) ^ 2 := pow_le_pow_left₀
          (mul_nonneg hC2 (sub_nonneg.mpr hs.1)) (by linarith [mul_le_mul_of_nonneg_left hsM hC2]) 2
  have hlim_int := tendsto_integral_V_of_tendstoUniformly (by dsimp [b]; linarith) hV_cont hu_mem
    hX_mem (Eventually.of_forall fun k ↦ (hu_cont (d k)).continuousOn) hX_cont hunif ht
  have hlim_lhs : Tendsto (fun k ↦ u (d k) t - u (d k) T) atTop (𝓝 (X t)) := by
    have ht_lim : Tendsto (fun k ↦ u (d k) t) atTop (𝓝 (X t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hunif ε hε] with k hk; rw [dist_comm]; exact hk t ht
    have hT_lim : Tendsto (fun k ↦ u (d k) T) atTop (𝓝 0) := by
      simp_rw [hu_T]; exact tendsto_one_div_succ_of_strictMono hd_mono
    simpa only [sub_zero] using ht_lim.sub hT_lim
  have hev_ftc : ∀ᶠ k in atTop, ∫ s in T..t, V (u (d k) s) s = u (d k) t - u (d k) T := by
    filter_upwards [hu_mem, eventually_ge_atTop M] with k hk_mem hk
    have hkM : M ≤ d k := hk.trans (hd_mono.id_le k)
    have hVk_cont : ContinuousOn (fun s ↦ V (u (d k) s) s) (Icc T b) :=
      hV_cont.comp ((hu_cont (d k)).continuousOn.prodMk continuousOn_id)
        fun s hs ↦ ⟨(hk_mem s hs).1, mem_univ _⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu_cont (d k)).continuousOn (fun s hs ↦ ?_)
      ((hVk_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
    have hs' : s ∈ Ioo T (T + ((d k : ℝ) + 1)) :=
      ⟨hs.1, hs.2.trans_le (ht.2.trans
        (by have : (M : ℝ) ≤ (d k : ℝ) := Nat.cast_le.mpr hkM; linarith))⟩
    exact (hu_deriv (d k) s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  exact tendsto_nhds_unique hlim_lhs (hlim_int.congr' hev_ftc)

/-- **Global existence and quadratic escape for square-root drift ODEs.**
If `V : ℝ → ℝ → ℝ` is jointly continuous on `[0, ∞) × ℝ`, vanishes at `x = 0`, and satisfies
`c * Real.sqrt x ≤ V x t ≤ C * Real.sqrt x` (`0 < c ≤ C`), then for any transition time `T : ℝ`
there exists an everywhere differentiable curve `X : ℝ → ℝ` satisfying `0 ≤ X t` for all `t`,
`X t = 0` for all `t ≤ T`, `HasDerivAt X (V (X t) t) t` for all `t`, and the quadratic sandwich
`(1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2` for all `t ≥ T`. -/
theorem exists_drift_sol_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ))
    (hV0 : ∀ t, V 0 t = 0)
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ X : ℝ → ℝ, (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
        X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) := by
  obtain ⟨X, hX_nonneg, hX_le_T, hX_bounds, hX_picard⟩ :=
    exists_drift_sol_picard_of_sqrt_bound T hc hC hV_cont hV_bound
  refine ⟨X, hX_nonneg, hX_le_T, fun t ↦ ?_, hX_bounds⟩
  rcases lt_trichotomy t T with ht | rfl | ht
  · have hcongr : X =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hu ↦ hX_le_T _ hu.le
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [hX_le_T t ht.le, hV0 t]
  · rw [hX_le_T t le_rfl, hV0 t, hasDerivAt_iff_tendsto_slope_zero]
    simp only [hX_le_T t le_rfl, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm (fun u ↦ ?_)
      (by simpa only [Real.norm_eq_abs, abs_zero, mul_zero] using
        ((continuous_abs.tendsto (0 : ℝ)).const_mul
          ((1 / 4 : ℝ) * C ^ 2)).mono_left nhdsWithin_le_nhds)
    by_cases hu : u = 0
    · simp [hu]
    · rcases le_total u 0 with hle | hge
      · rw [hX_le_T (t + u) (by linarith), mul_zero, norm_zero]; positivity
      · have hX_upp : X (t + u) ≤ (1 / 4 : ℝ) * C ^ 2 * u ^ 2 := by
          simpa using (hX_bounds (t + u) (by linarith)).2
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (hX_nonneg (t + u))]
        calc |u|⁻¹ * X (t + u) ≤ |u|⁻¹ * ((1 / 4 : ℝ) * C ^ 2 * u ^ 2) := by gcongr
          _ = (1 / 4 : ℝ) * C ^ 2 * |u| := by
              have hu2 : u ^ 2 = |u| * |u| := by rw [← sq_abs u, sq]
              rw [hu2]; field_simp [abs_ne_zero.mpr hu]
  · let M : ℕ := Nat.floor (t - T) + 1
    let b : ℝ := T + ((M : ℝ) + 1)
    have ht_lt : t < b := by
      have hfl := Nat.lt_floor_add_one (t - T); dsimp [b, M]; push_cast; linarith
    obtain ⟨hX_cont, hX_int⟩ := hX_picard M
    have hf_cont : ContinuousOn (fun s ↦ V (X s) s) (Icc T b) :=
      hV_cont.comp (hX_cont.prodMk continuousOn_id) fun s _ ↦ ⟨hX_nonneg s, mem_univ _⟩
    have hIoo_mem : Ioo T b ∈ 𝓝 t := Ioo_mem_nhds ht ht_lt
    have hderiv_int := intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (uIcc_of_le ht.le ▸ Icc_subset_Icc_right ht_lt.le)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf_cont.mono Ioo_subset_Icc_self)
        t ⟨ht, ht_lt⟩)
      ((hf_cont.mono Ioo_subset_Icc_self).continuousAt hIoo_mem)
    exact hderiv_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem hIoo_mem fun u hu ↦ hX_int u (Ioo_subset_Icc_self hu))

end GlobalExistence

/-! ### 3. Locally Lipschitz Drift on `(0, ∞) × ℝ` -/

section LipschitzAwayFromZero

private lemma continuousOn_of_locallyLipschitz_Ioi_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} {C : ℝ}
    (hV_lip : ∀ x > 0, ∀ t : ℝ, ∃ U ∈ 𝓝 (x, t), ∃ L : ℝ≥0,
      LipschitzOnWith L (uncurry V) U)
    (hV0 : ∀ t, V 0 t = 0)
    (hV_bound : ∀ x ≥ 0, ∀ t, 0 ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ContinuousOn (uncurry V) (Ici 0 ×ˢ univ) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, -⟩
  rcases hx₀.eq_or_lt with rfl | hx₀_pos
  · rw [ContinuousWithinAt, uncurry_apply_pair, hV0 t₀, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ C * Real.sqrt p.1) (𝓝[Ici 0 ×ˢ univ] (0, t₀)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ C * Real.sqrt p.1) :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)
      simpa only [Real.sqrt_zero, mul_zero] using
        (hc.continuousAt (x := (0, t₀))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hVb := hV_bound p.1 hp.1 p.2
    rw [uncurry_apply_pair, Real.norm_of_nonneg hVb.1]
    exact hVb.2
  · obtain ⟨U, hU, L, hlip⟩ := hV_lip x₀ hx₀_pos t₀
    exact ((LipschitzOnWith.continuousOn hlip).continuousAt hU).continuousWithinAt

/-- **Global existence for square-root drift locally Lipschitz away from `x = 0`.**
If `V : ℝ → ℝ → ℝ` is locally Lipschitz on `(0, ∞) × ℝ`, vanishes at `x = 0`, and satisfies
`c * Real.sqrt x ≤ V x t ≤ C * Real.sqrt x` (`0 < c ≤ C`), then `V` is continuous on `[0, ∞) × ℝ`
and admits an everywhere differentiable solution `X` detaching from `0` at time `T` with the
quadratic sandwich `(1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2`
for all `t ≥ T`. -/
theorem exists_drift_sol_of_sqrt_bound_of_lipschitz
    {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_lip : ∀ x > 0, ∀ t : ℝ, ∃ U ∈ 𝓝 (x, t), ∃ L : ℝ≥0,
      LipschitzOnWith L (uncurry V) U)
    (hV0 : ∀ t, V 0 t = 0)
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ X : ℝ → ℝ, (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
        X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) := by
  have hV_cont : ContinuousOn (uncurry V) (Ici 0 ×ˢ univ) :=
    continuousOn_of_locallyLipschitz_Ioi_of_sqrt_bound hV_lip hV0
      fun x hx t ↦ ⟨(mul_nonneg hc.le (Real.sqrt_nonneg x)).trans (hV_bound x hx t).1,
        (hV_bound x hx t).2⟩
  exact exists_drift_sol_of_sqrt_bound T hc hC hV_cont hV0 hV_bound

end LipschitzAwayFromZero

/-! ### 4. Box-Restricted Local Existence -/

section LocalBoxExistence

/-- **Fixed-horizon box-restricted existence for square-root drift ODEs.**
Given `V` continuous on the compact space-time box `[0, R] × [T, T + δ]` (`0 < R`, `0 < δ`)
satisfying `V 0 t = 0` and `c * Real.sqrt x ≤ V x t ≤ C * Real.sqrt x` (`0 < c ≤ C`) on that box,
for every horizon `T₁ ≤ T + δ` with `(1 / 4 : ℝ) * C ^ 2 * (T₁ - T) ^ 2 ≤ R` there exists
`X : ℝ → ℝ` vanishing on `(-∞, T]`, staying in `[0, R]` on `[T, T₁]`, differentiating to
`V (X t) t` on `[T, T₁]`, and obeying the quadratic sandwich on `[T, T₁]`. -/
theorem exists_drift_sol_on_Icc_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} {T T₁ R δ c C : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hc : 0 < c) (hC : c ≤ C) (hT₁_le : T₁ ≤ T + δ)
    (hT₁_box : (1 / 4 : ℝ) * C ^ 2 * (T₁ - T) ^ 2 ≤ R)
    (hV_cont : ContinuousOn (uncurry V) (Icc 0 R ×ˢ Icc T (T + δ)))
    (hV0 : ∀ t ∈ Icc T (T + δ), V 0 t = 0)
    (hV_bound : ∀ x ∈ Icc 0 R, ∀ t ∈ Icc T (T + δ),
      c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ X : ℝ → ℝ, (∀ t ≤ T, X t = 0) ∧
      (∀ t ∈ Icc T T₁, 0 ≤ X t ∧ X t ≤ R) ∧
      (∀ t ∈ Icc T T₁, HasDerivWithinAt X (V (X t) t) (Icc T T₁) t) ∧
      (∀ t ∈ Ioo T T₁, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ∈ Icc T T₁,
        (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
          X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) := by
  have hT_le : T ≤ T + δ := by linarith
  let τ : ℝ → ℝ := fun t ↦ (projIcc T (T + δ) hT_le t : ℝ)
  have hτ_mem (t : ℝ) : τ t ∈ Icc T (T + δ) := (projIcc T (T + δ) hT_le t).property
  let Vext : ℝ → ℝ → ℝ := fun x t ↦ V (min x R) (τ t) + c * (Real.sqrt (max x R) - Real.sqrt R)
  have hVext_cont : ContinuousOn (uncurry Vext) (Ici 0 ×ˢ univ) := by
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (min p.1 R, τ p.2))
        (Ici 0 ×ˢ univ) (Icc 0 R ×ˢ Icc T (T + δ)) := by
      rintro ⟨x, t⟩ ⟨hx, -⟩; exact ⟨⟨le_min hx hR.le, min_le_right x R⟩, hτ_mem t⟩
    have h1 := hV_cont.comp ((continuous_fst.min continuous_const).prodMk
      ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_snd)).continuousOn hmaps
    have h2 : Continuous (fun p : ℝ × ℝ ↦ c * (Real.sqrt (max p.1 R) - Real.sqrt R)) :=
      continuous_const.mul
        ((Real.continuous_sqrt.comp (continuous_fst.max continuous_const)).sub continuous_const)
    exact h1.add h2.continuousOn
  have hVext_0 : ∀ t, Vext 0 t = 0 := fun t ↦ by
    simp only [Vext, min_eq_left hR.le, max_eq_right hR.le, sub_self, mul_zero, add_zero]
    exact hV0 (τ t) (hτ_mem t)
  have hVext_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ Vext x t ∧ Vext x t ≤ C * Real.sqrt x := by
    intro x hx t
    rcases le_total x R with hxR | hRx
    · simp only [Vext, min_eq_left hxR, max_eq_right hxR, sub_self, mul_zero, add_zero]
      exact hV_bound x ⟨hx, hxR⟩ (τ t) (hτ_mem t)
    · simp only [Vext, min_eq_right hRx, max_eq_left hRx]
      have hVR := hV_bound R ⟨hR.le, le_rfl⟩ (τ t) (hτ_mem t)
      have hdiff : 0 ≤ Real.sqrt x - Real.sqrt R := sub_nonneg.mpr (Real.sqrt_le_sqrt hRx)
      refine ⟨?_, ?_⟩
      · calc c * Real.sqrt x = c * Real.sqrt R + c * (Real.sqrt x - Real.sqrt R) := by ring
          _ ≤ V R (τ t) + c * (Real.sqrt x - Real.sqrt R) := add_le_add hVR.1 le_rfl
      · calc V R (τ t) + c * (Real.sqrt x - Real.sqrt R)
            ≤ C * Real.sqrt R + C * (Real.sqrt x - Real.sqrt R) :=
              add_le_add hVR.2 (mul_le_mul_of_nonneg_right hC hdiff)
          _ = C * Real.sqrt x := by ring
  obtain ⟨X, hX_nonneg, hX_le_T, hX_deriv, hX_bounds⟩ :=
    exists_drift_sol_of_sqrt_bound T hc hC hVext_cont hVext_0 hVext_bound
  have hX_box : ∀ t ∈ Icc T T₁, 0 ≤ X t ∧ X t ≤ R := fun t ht ↦ by
    refine ⟨hX_nonneg t, (hX_bounds t ht.1).2.trans ?_⟩
    have hsq : (t - T) ^ 2 ≤ (T₁ - T) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 T) 2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 4 : ℝ) * C ^ 2)).trans hT₁_box
  have hVext_eq : ∀ t ∈ Icc T T₁, Vext (X t) t = V (X t) t := fun t ht ↦ by
    have hxb := hX_box t ht
    have hτ_eq : τ t = t := congrArg Subtype.val (projIcc_of_mem hT_le ⟨ht.1, ht.2.trans hT₁_le⟩)
    simp only [Vext, min_eq_left hxb.2, max_eq_right hxb.2, sub_self, mul_zero, add_zero, hτ_eq]
  refine ⟨X, hX_le_T, hX_box, fun t ht ↦ hVext_eq t ht ▸ (hX_deriv t).hasDerivWithinAt,
    fun t ht ↦ hVext_eq t (Ioo_subset_Icc_self ht) ▸ hX_deriv t, fun t ht ↦ hX_bounds t ht.1⟩

/-- **Box-restricted local existence for square-root drift ODEs.**
Given `V` continuous on `[0, R] × [T, T + δ]` (`0 < R`, `0 < δ`) satisfying `V 0 t = 0` and
`c * Real.sqrt x ≤ V x t ≤ C * Real.sqrt x` (`0 < c ≤ C`) on that box, there exists
`T₁ ∈ Ioc T (T + δ)` and a solution `X : ℝ → ℝ` vanishing on `(-∞, T]`, staying in `[0, R]` on
`[T, T₁]`, solving `HasDerivWithinAt X (V (X t) t) (Icc T T₁) t` on `[T, T₁]` (and `HasDerivAt`
on `Ioo T T₁`), and obeying the quadratic sandwich on `[T, T₁]`. -/
theorem exists_local_drift_sol_of_sqrt_bound
    {V : ℝ → ℝ → ℝ} {T R δ c C : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hc : 0 < c) (hC : c ≤ C)
    (hV_cont : ContinuousOn (uncurry V) (Icc 0 R ×ˢ Icc T (T + δ)))
    (hV0 : ∀ t ∈ Icc T (T + δ), V 0 t = 0)
    (hV_bound : ∀ x ∈ Icc 0 R, ∀ t ∈ Icc T (T + δ),
      c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ T₁ ∈ Ioc T (T + δ), ∃ X : ℝ → ℝ,
      (∀ t ≤ T, X t = 0) ∧
      (∀ t ∈ Icc T T₁, 0 ≤ X t ∧ X t ≤ R) ∧
      (∀ t ∈ Icc T T₁, HasDerivWithinAt X (V (X t) t) (Icc T T₁) t) ∧
      (∀ t ∈ Ioo T T₁, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ∈ Icc T T₁,
        (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
          X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) := by
  have hC_pos : 0 < C := hc.trans_le hC
  let h : ℝ := min δ (Real.sqrt R / C)
  have hh_pos : 0 < h := lt_min hδ (div_pos (Real.sqrt_pos.mpr hR) hC_pos)
  let T₁ : ℝ := T + h
  have hT₁_box : (1 / 4 : ℝ) * C ^ 2 * (T₁ - T) ^ 2 ≤ R := by
    have hh_le : h ≤ Real.sqrt R / C := min_le_right _ _
    rw [show T₁ - T = h by dsimp [T₁]; ring]
    calc (1 / 4 : ℝ) * C ^ 2 * h ^ 2 ≤ (1 / 4 : ℝ) * C ^ 2 * (Real.sqrt R / C) ^ 2 := by gcongr
      _ = (1 / 4 : ℝ) * R := by rw [div_pow, Real.sq_sqrt hR.le]; field_simp [hC_pos.ne']
      _ ≤ R := by linarith
  exact ⟨T₁, ⟨by linarith, by linarith [min_le_left δ (Real.sqrt R / C)]⟩,
    exists_drift_sol_on_Icc_of_sqrt_bound hR hδ hc hC
      (by linarith [min_le_left δ (Real.sqrt R / C)]) hT₁_box hV_cont hV0 hV_bound⟩

end LocalBoxExistence

/-! ### 5. Sharpness and Non-Autonomous Witnesses -/

section SharpnessAndWitnesses

/-- **Local linear-growth zero-drift uniqueness (sharpness).**
If `V` satisfies the local linear growth bound `|V x t| ≤ L * |x|` (`0 ≤ L`) for `|x| ≤ r` (`r > 0`)
and `t ∈ [T, T₁]`, then any curve `X` continuous on `[T, T₁]` with `X T = 0` and
`HasDerivAt X (V (X t) t) t` on `(T, T₁)` vanishes identically on `[T, T₁]`. -/
theorem eq_zero_of_local_linear_growth_drift
    {V : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {T T₁ r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hV_bound : ∀ x, |x| ≤ r → ∀ t ∈ Icc T T₁, |V x t| ≤ L * |x|)
    (hX_cont : ContinuousOn X (Icc T T₁)) (hXT : X T = 0)
    (hX_deriv : ∀ t ∈ Ioo T T₁, HasDerivAt X (V (X t) t) t) :
    ∀ t ∈ Icc T T₁, X t = 0 := by
  intro t₁ ht₁
  by_contra hne
  have hT_lt_t₁ : T < t₁ := lt_of_le_of_ne ht₁.1 (fun h ↦ hne (h ▸ hXT))
  let Z : Set ℝ := Icc T t₁ ∩ X ⁻¹' {0}
  have hZ_closed : IsClosed Z :=
    (hX_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hZ_bdd : BddAbove Z := ⟨t₁, fun _ hz ↦ hz.1.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csSup_mem ⟨T, ⟨le_rfl, hT_lt_t₁.le⟩, hXT⟩ hZ_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ hne (h ▸ ht₀_mem.2)
  have ht₀_eq : X t₀ = 0 := ht₀_mem.2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hX_cont t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩)
      (Ioo_mem_nhds (a := -r) (b := r) (by linarith [ht₀_eq, hr]) (by linarith [ht₀_eq, hr])))
  let t₂ : ℝ := min t₁ (t₀ + δ / 2)
  have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀_lt (by linarith)
  have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
  have hX_small : ∀ t ∈ Icc t₀ t₂, |X t| ≤ r := fun t ht ↦ by
    have hmem : t ∈ Icc T T₁ := ⟨ht₀_mem.1.1.trans ht.1, ht.2.trans (ht₂_le_t₁.trans ht₁.2)⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right t₁ (t₀ + δ / 2)]
    have hlt := hball ⟨hdist, hmem⟩
    exact abs_le.mpr ⟨hlt.1.le, hlt.2.le⟩
  have hE_zero : EqOn (fun t ↦ X t ^ 2) (fun _ ↦ 0) (Icc t₀ t₂) := by
    refine TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * L)
      ((hX_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (ht₂_le_t₁.trans ht₁.2))).pow 2)
      (fun t ht ↦ ((hX_deriv t ⟨ht₀_mem.1.1.trans_lt ht.1,
        ht.2.trans_le (ht₂_le_t₁.trans ht₁.2)⟩).pow 2).differentiableAt)
      (by rw [ht₀_mem.2, zero_pow two_ne_zero]) (fun t _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
    have ht_Ioo : t ∈ Ioo T T₁ :=
      ⟨ht₀_mem.1.1.trans_lt ht.1, ht.2.trans_le (ht₂_le_t₁.trans ht₁.2)⟩
    have hd : HasDerivAt (fun s ↦ X s ^ 2) (2 * X t * V (X t) t) t := by
      convert (hX_deriv t ht_Ioo).fun_pow 2 using 1; norm_num
    rw [hd.deriv]
    have hVb := hV_bound (X t) (hX_small t (Ioo_subset_Icc_self ht)) t (Ioo_subset_Icc_self ht_Ioo)
    calc 2 * X t * V (X t) t ≤ |2 * X t * V (X t) t| := le_abs_self _
      _ = 2 * |X t| * |V (X t) t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * |X t| * (L * |X t|) := by gcongr
      _ = (2 * L) * (X t ^ 2) := by nlinarith [sq_abs (X t)]
  have hXt₂ : X t₂ = 0 := sq_eq_zero_iff.mp (hE_zero ⟨ht₀_lt_t₂.le, le_rfl⟩)
  have ht₂_le_t₀ : t₂ ≤ t₀ := le_csSup hZ_bdd ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₂.le, ht₂_le_t₁⟩, hXt₂⟩
  linarith

/-- **Locally Lipschitz zero-drift uniqueness (sharpness).**
If `V 0 t = 0` on `[T, T₁]` and `|V x t - V 0 t| ≤ L * |x|` (`0 ≤ L`) for `|x| ≤ r` (`r > 0`) and
`t ∈ [T, T₁]`, then any continuous differentiable solution `X` on `[T, T₁]` with `X T = 0` and
`X'(t) = V (X t) t` satisfies `X t = 0` for all `t ∈ [T, T₁]`. -/
theorem eq_zero_of_lipschitz_zero_drift
    {V : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {T T₁ r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hV0 : ∀ t ∈ Icc T T₁, V 0 t = 0)
    (hV_lip : ∀ x, |x| ≤ r → ∀ t ∈ Icc T T₁, |V x t - V 0 t| ≤ L * |x|)
    (hX_cont : ContinuousOn X (Icc T T₁)) (hXT : X T = 0)
    (hX_deriv : ∀ t ∈ Ioo T T₁, HasDerivAt X (V (X t) t) t) :
    ∀ t ∈ Icc T T₁, X t = 0 :=
  eq_zero_of_local_linear_growth_drift hr hL
    (fun x hx t ht ↦ by simpa only [hV0 t ht, sub_zero] using hV_lip x hx t ht)
    hX_cont hXT hX_deriv

/-- **Carathéodory–Lipschitz zero-drift uniqueness via time reversal.**
If `T ≤ T₁`, `V 0 t = 0` on `[T, T₁]`, and `V` is locally Lipschitz in space with `L¹` rate on
`[T, T₁]`, then every absolutely continuous solution `X` on `[T, T₁]` with `X T = 0` and
`HasDerivAt X (V (X t) t) t` almost everywhere on `[T, T₁]` vanishes identically on `[T, T₁]`. -/
theorem eq_zero_of_caratheodory_lipschitz_zero_drift
    {V : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {T T₁ r : ℝ} {L : ℝ → ℝ}
    (hT : T ≤ T₁) (hr : 0 < r) (hL : IntegrableOn L (Icc T T₁))
    (hV0 : ∀ t ∈ Icc T T₁, V 0 t = 0)
    (hV_lip : ∀ᵐ t ∂volume.restrict (Icc T T₁),
      ∀ y ∈ closedBall (0 : ℝ) r, ∀ z ∈ closedBall (0 : ℝ) r, |V y t - V z t| ≤ L t * |y - z|)
    (hX_ac : AbsolutelyContinuousOnInterval X T T₁) (hXT : X T = 0)
    (hX_deriv : ∀ᵐ t ∂volume.restrict (Icc T T₁), HasDerivAt X (V (X t) t) t) :
    ∀ t ∈ Icc T T₁, X t = 0 := by
  intro t₁ ht₁
  by_contra hne
  have hT_lt_t₁ : T < t₁ := lt_of_le_of_ne ht₁.1 (fun h ↦ hne (h ▸ hXT))
  let Xext : ℝ → ℝ := fun t ↦ if t ≤ T then 0 else X t
  have hXext_ac : AbsolutelyContinuousOnInterval Xext (T - 1) t₁ := by
    rw [TauCeti.absolutelyContinuousOnInterval_iff_and
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hT_lt_t₁.le⟩)]
    refine ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
      fun t ht ↦ by rw [uIcc_of_le (by linarith)] at ht; simp [Xext, ht.2], ?_⟩
    have hsub : uIcc T t₁ ⊆ uIcc T T₁ := by
      rw [uIcc_of_le hT, uIcc_of_le hT_lt_t₁.le]; exact Icc_subset_Icc_right ht₁.2
    refine (hX_ac.mono hsub).congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_lt_t₁.le] at ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [Xext, hXT]
    · simp [Xext, not_le.mpr hlt]
  let S : ℝ := t₁ - T + 1
  let Y : ℝ → ℝ := fun s ↦ Xext (t₁ - s)
  let f : ℝ → ℝ → ℝ := fun s y ↦ if s < t₁ - T then -V y (t₁ - s) else 0
  have hf0 : ∀ s ∈ Ico 0 S, f s 0 = 0 := fun s hs_mem ↦ by
    by_cases hs : s < t₁ - T
    · simp [f, hs, hV0 (t₁ - s) ⟨by linarith, by linarith [hs_mem.1, ht₁.2]⟩]
    · simp [f, hs]
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) t₁
  have hlip : ∀ b ∈ Ico 0 S, ∃ r' > 0, ∃ L' : ℝ → ℝ, IntegrableOn L' (Icc 0 b) ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 b), ∀ y ∈ closedBall (0 : ℝ) r', ∀ z ∈ closedBall (0 : ℝ) r',
        ‖f s y - f s z‖ ≤ L' s * ‖y - z‖ := by
    intro b _
    let Lext : ℝ → ℝ := (Icc T T₁).indicator L
    have hLext_int : Integrable (fun s ↦ Lext (t₁ - s)) volume :=
      Integrable.comp_sub_left (hL.integrable_indicator measurableSet_Icc) t₁
    let L' : ℝ → ℝ := fun s ↦ if s < t₁ - T then Lext (t₁ - s) else 0
    have hL'_int : IntegrableOn L' (Icc 0 b) :=
      ((hLext_int.indicator (measurableSet_Iio (a := t₁ - T))).integrableOn).congr_fun
        (fun s _ ↦ by simp [L', indicator_apply]) measurableSet_Icc
    refine ⟨r, hr, L', hL'_int, ?_⟩
    have hlip_ae := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp hV_lip)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlip_ae] with s hs hs_mem y hy z hz
    by_cases hlt : s < t₁ - T
    · have hts : t₁ - s ∈ Icc T T₁ := ⟨by linarith, by linarith [hs_mem.1, ht₁.2]⟩
      have hf_eq : f s y - f s z = -(V y (t₁ - s) - V z (t₁ - s)) := by
        dsimp only [f]; split_ifs; ring
      have hL'_eq : L' s = L (t₁ - s) := by
        dsimp only [L', Lext]; split_ifs; exact indicator_of_mem hts L
      rw [hf_eq, hL'_eq, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]; exact hs hts y hy z hz
    · simp [f, L', hlt]
  have hY_ac : ∀ b ∈ Ico 0 S, AbsolutelyContinuousOnInterval Y 0 b := fun b hb ↦ by
    have hsub : uIcc (-1 * 0 + t₁) (-1 * b + t₁) ⊆ uIcc (T - 1) t₁ := by
      rw [uIcc_of_ge (by linarith [hb.1] : -1 * b + t₁ ≤ -1 * 0 + t₁), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith [hb.2]) (by linarith)
    have hXsub := hXext_ac.mono hsub
    have hscale (c d : ℝ) :
        ∫⁻ t in uIoc c d, TauCeti.metricDerivative (fun t ↦ Xext (-1 * t + t₁)) t =
          ∫⁻ t in uIoc (-1 * c + t₁) (-1 * d + t₁), TauCeti.metricDerivative Xext t := by
      simpa only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] using
        TauCeti.setLIntegral_metricDerivative_comp_mul_add_rpow 1 Xext
          (by norm_num : (-1 : ℝ) ≠ 0) t₁ c d
    refine (TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
      (γ := fun t ↦ Xext (-1 * t + t₁))
      (m := TauCeti.metricDerivative (fun t ↦ Xext (-1 * t + t₁))) ?_ ?_).congr
        fun s _ ↦ congrArg Xext (by ring)
    · rw [hscale]; exact hXsub.lintegral_metricDerivative_lt_top.ne
    · intro s hs u hu
      rw [uIcc_of_le hb.1] at hs hu
      have hmem {x : ℝ} (hx : x ∈ Icc 0 b) : -1 * x + t₁ ∈ uIcc (-1 * 0 + t₁) (-1 * b + t₁) := by
        rw [uIcc_of_ge (by linarith [hb.1])]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hscale]
      exact hXsub.edist_le_lintegral_metricDerivative (hmem hs) (hmem hu)
  have hY0 : Y 0 ≠ 0 := by simpa [Y, Xext, not_le.mpr hT_lt_t₁] using hne
  have hsol : ∀ b ∈ Ico 0 S, ∀ᵐ s ∂volume.restrict (Icc 0 b), HasDerivAt Y (f s (Y s)) s := by
    intro b _
    have hderiv_ae :=
      hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp hX_deriv)
    have hae_ne : ∀ᵐ s ∂volume, s ≠ t₁ - T := ae_iff.mpr (by simp)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hderiv_ae, hae_ne] with s hs hst hs_mem
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hts : t₁ - s ∈ Icc T T₁ := ⟨by linarith, by linarith [hs_mem.1, ht₁.2]⟩
      have hcongr : Y =ᶠ[𝓝 s] fun u ↦ X (t₁ - u) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        have hTu : ¬ t₁ - u ≤ T := by linarith [mem_Iio.mp hu]
        dsimp only [Y, Xext]; split_ifs; rfl
      have hd := (hs hts).comp s ((hasDerivAt_const s t₁).sub (hasDerivAt_id s))
      have hTs : ¬ t₁ - s ≤ T := by linarith
      have hYs : Y s = X (t₁ - s) := by dsimp only [Y, Xext]; split_ifs; rfl
      have hfs : f s (Y s) = -V (X (t₁ - s)) (t₁ - s) := by simp [f, hlt, hYs]
      rw [hfs]; simpa only [zero_sub, mul_neg_one] using hd.congr_of_eventuallyEq hcongr
    · have hcongr : Y =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        have hTu : t₁ - u ≤ T := by linarith [mem_Ioi.mp hu]
        dsimp only [Y, Xext]; split_ifs; rfl
      have hnot : ¬ s < t₁ - T := not_lt.mpr hgt.le
      have hfs : f s (Y s) = 0 := by dsimp only [f]; split_ifs; rfl
      rw [hfs]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hcongr
  have hY_ne := ne_zero_of_local_lipschitz_zero hf0 hlip hY_ac hY0 hsol (t₁ - T)
    ⟨sub_nonneg.mpr hT_lt_t₁.le, by dsimp [S]; linarith⟩
  have hY_zero : Y (t₁ - T) = 0 := by simp [Y, Xext]
  exact hY_ne hY_zero

/-- **Non-autonomous, non-Lipschitz-at-zero active witness.**
The time-dependent square-root drift `V x t := (2 + t ^ 2 / (1 + t ^ 2)) * Real.sqrt (max x 0)`
is locally Lipschitz on `(0, ∞) × ℝ`, vanishes at `x = 0`, and satisfies
`2 * Real.sqrt x ≤ V x t ≤ 3 * Real.sqrt x` for all `x ≥ 0` and `t ∈ ℝ`, witnessing joint
consistency of `ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz` for any transition time `T : ℝ`. -/
theorem exists_nonautonomous_sqrt_drift_witness (T : ℝ) :
    let V : ℝ → ℝ → ℝ := fun x t ↦ (2 + t ^ 2 / (1 + t ^ 2)) * Real.sqrt (max x 0)
    (∀ x > 0, ∀ t : ℝ, ∃ U ∈ 𝓝 (x, t), ∃ L : ℝ≥0, LipschitzOnWith L (uncurry V) U) ∧
    (∀ t, V 0 t = 0) ∧
    (∀ x ≥ 0, ∀ t, 2 * Real.sqrt x ≤ V x t ∧ V x t ≤ 3 * Real.sqrt x) ∧
    ∃ X : ℝ → ℝ, (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ≥ T, (t - T) ^ 2 ≤ X t ∧ X t ≤ (9 / 4 : ℝ) * (t - T) ^ 2) := by
  intro V
  have hV_lip : ∀ x > 0, ∀ t : ℝ, ∃ U ∈ 𝓝 (x, t), ∃ L : ℝ≥0, LipschitzOnWith L (uncurry V) U := by
    intro x hx t
    let g : ℝ × ℝ → ℝ := fun p ↦ (2 + p.2 ^ 2 / (1 + p.2 ^ 2)) * Real.sqrt p.1
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ 2 + p.2 ^ 2 / (1 + p.2 ^ 2)) (x, t) :=
      contDiffAt_const.add
        ((contDiffAt_snd.pow 2).div (contDiffAt_const.add (contDiffAt_snd.pow 2)) (by positivity))
    obtain ⟨L, U, hU, hLip⟩ :=
      (h1.mul ((Real.contDiffAt_sqrt hx.ne').comp (x, t) contDiffAt_fst)).exists_lipschitzOnWith
    refine ⟨U ∩ {p | 0 < p.1},
      inter_mem hU ((isOpen_Ioi.preimage continuous_fst).mem_nhds hx), L, fun p hp q hq ↦ ?_⟩
    have hp_eq : uncurry V p = g p := by
      dsimp only [uncurry, V, g]; rw [max_eq_left (show 0 < p.1 from hp.2).le]
    have hq_eq : uncurry V q = g q := by
      dsimp only [uncurry, V, g]; rw [max_eq_left (show 0 < q.1 from hq.2).le]
    rw [hp_eq, hq_eq]; exact hLip hp.1 hq.1
  have hV0 : ∀ t, V 0 t = 0 := fun t ↦ by simp [V]
  have hV_bound : ∀ x ≥ 0, ∀ t, 2 * Real.sqrt x ≤ V x t ∧ V x t ≤ 3 * Real.sqrt x := by
    intro x hx t
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hlow : 0 ≤ t ^ 2 / (1 + t ^ 2) := div_nonneg (sq_nonneg t) hden.le
    have hupp : t ^ 2 / (1 + t ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
    simp only [V, max_eq_left hx]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)⟩
  obtain ⟨X, hX_nn, hX_le_T, hX_deriv, hX_bnd⟩ :=
    exists_drift_sol_of_sqrt_bound_of_lipschitz T (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 3) hV_lip hV0 hV_bound
  refine ⟨hV_lip, hV0, hV_bound, X, hX_nn, hX_le_T, hX_deriv, fun t ht ↦ ?_⟩
  have hb := hX_bnd t ht; norm_num at hb; exact hb

end SharpnessAndWitnesses

end ODE
