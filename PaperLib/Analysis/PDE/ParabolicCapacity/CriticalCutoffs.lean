module

public import PaperLib.Analysis.PDE.ParabolicCapacity.Cutoffs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Critical Logarithmic Radial Cutoffs for Parabolic Capacity

Piecewise-defined smooth logarithmic radial cutoff profiles `logRadialProfile` and
`criticalLogRadialCutoff` on a finite-dimensional real inner product space `E`, together with
regularity, compact support, harmonicity outside the transition annulus, $K_0$ mass bound, and
the $K_2$ logarithmic decay estimate in dimensions $N \ge 3$ at the critical exponent
$p = N / (N - 2)$.

## Main declarations

* `TauCeti.PDE.logRadialProfile`, `TauCeti.PDE.criticalLogRadialCutoff`: critical logarithmic
  radial profile and power-cutoff test function $\bar{\theta}_R$.
* `TauCeti.PDE.contDiff_logRadialProfile`, `TauCeti.PDE.contDiff_criticalLogRadialCutoff`,
  `TauCeti.PDE.hasCompactSupport_criticalLogRadialCutoff`: smoothness and compact support.
* `TauCeti.PDE.spaceProfileCapK0_criticalLogRadialCutoff_le`: upper bound
  $K_0(\bar{\theta}_R) \le \omega_N R^N$.
* `TauCeti.PDE.exists_spaceProfileCapK2_criticalLogRadialCutoff_le`,
  `TauCeti.PDE.exists_spaceProfileCapK2_criticalLogRadialCutoff_le_of_exp_le`,
  `TauCeti.PDE.spaceProfileCapK2_criticalLogRadialCutoff_lt_top`: logarithmic decay
  estimates and finiteness for $K_2(\bar{\theta}_R)$ when $N \ge 3$, $p = N / (N - 2)$, and
  $k > N$.

## References

* Mohamed Jleli, Bessem Samet, *On the Zero-Mass Problem of Bandle, Levine, and Zhang*,
  arXiv:2609.22458 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

/-! ### Critical Logarithmic Radial Profile and Cutoff -/

section CriticalCutoff

/-- Piecewise-defined smooth radial profile for the critical logarithmic cutoff: `1` for `s ≤ R`
and `ζ (log s / log R - 1)` for `s > R`. -/
def logRadialProfile (ζ : ℝ → ℝ) (R s : ℝ) : ℝ :=
  if s ≤ R then 1 else ζ (Real.log s / Real.log R - 1)

lemma logRadialProfile_def (ζ : ℝ → ℝ) (R s : ℝ) :
    logRadialProfile ζ R s = if s ≤ R then 1 else ζ (Real.log s / Real.log R - 1) := rfl

@[simp]
theorem logRadialProfile_of_le (ζ : ℝ → ℝ) {R s : ℝ} (hs : s ≤ R) :
    logRadialProfile ζ R s = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hs h

@[simp]
theorem logRadialProfile_of_gt (ζ : ℝ → ℝ) {R s : ℝ} (hs : R < s) :
    logRadialProfile ζ R s = ζ (Real.log s / Real.log R - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hs h.not_gt

/-- On `(0, ∞)`, `logRadialProfile ζ R s` agrees globally with `ζ (Real.log s / Real.log R - 1)`
when `1 < R` and `ζ = 1` on `(-∞, 0]`. -/
theorem logRadialProfile_eq_comp_of_pos {ζ : ℝ → ℝ} (hζ_one : ∀ s ≤ 0, ζ s = 1)
    {R : ℝ} (hR : 1 < R) {s : ℝ} (hs : 0 < s) :
    logRadialProfile ζ R s = ζ (Real.log s / Real.log R - 1) := by
  by_cases hsR : s ≤ R
  · rw [logRadialProfile_of_le ζ hsR]
    exact (hζ_one _ (sub_nonpos.mpr ((div_le_one (Real.log_pos hR)).mpr
      (Real.log_le_log hs hsR)))).symm
  · exact logRadialProfile_of_gt ζ (not_le.mp hsR)

/-- `logRadialProfile ζ R` is everywhere nonnegative when `0 ≤ ζ`. -/
theorem logRadialProfile_nonneg {ζ : ℝ → ℝ} (hζ_nn : ∀ s, 0 ≤ ζ s) (R s : ℝ) :
    0 ≤ logRadialProfile ζ R s := by
  by_cases hs : s ≤ R
  · simp [hs]
  · rw [logRadialProfile_of_gt ζ (not_le.mp hs)]; exact hζ_nn _

/-- `logRadialProfile ζ R` is bounded above by `1` when `ζ ≤ 1`. -/
theorem logRadialProfile_le_one {ζ : ℝ → ℝ} (hζ_le : ∀ s, ζ s ≤ 1) (R s : ℝ) :
    logRadialProfile ζ R s ≤ 1 := by
  by_cases hs : s ≤ R
  · simp [hs]
  · rw [logRadialProfile_of_gt ζ (not_le.mp hs)]; exact hζ_le _

/-- `logRadialProfile ζ R s = 0` for `R ^ 2 ≤ s` when `1 < R` and `ζ = 0` on `[1, ∞)`. -/
theorem logRadialProfile_eq_zero_of_sq_le {ζ : ℝ → ℝ} (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0)
    {R : ℝ} (hR : 1 < R) {s : ℝ} (hs : R ^ 2 ≤ s) :
    logRadialProfile ζ R s = 0 := by
  have hgt : R < s := (by nlinarith : R < R ^ 2).trans_le hs
  rw [logRadialProfile_of_gt ζ hgt]
  have h2log : 2 * Real.log R ≤ Real.log s := by
    simpa [Real.log_pow] using Real.log_le_log (sq_pos_of_pos (zero_lt_one.trans hR)) hs
  exact hζ_zero _ (by linarith [(le_div_iff₀ (Real.log_pos hR)).mpr h2log])

/-- `logRadialProfile ζ R` inherits `ContDiff ℝ n` regularity on all of `ℝ` when `1 < R` and
`ζ = 1` on `(-∞, 0]`. -/
theorem contDiff_logRadialProfile {n : WithTop ℕ∞} {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ n ζ)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ n (logRadialProfile ζ R) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s R with hsR | hsR
  · have hev : logRadialProfile ζ R =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hsR] with t ht
      exact logRadialProfile_of_le ζ ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : 0 < s := (zero_lt_one.trans hR).trans_le hsR
    have hev : logRadialProfile ζ R =ᶠ[𝓝 s] fun t ↦ ζ (Real.log t / Real.log R - 1) := by
      filter_upwards [Ioi_mem_nhds hs0] with t ht
      exact logRadialProfile_eq_comp_of_pos hζ_one hR ht
    have hcomp : ContDiffAt ℝ n (fun t ↦ ζ (Real.log t / Real.log R - 1)) s :=
      hζ_cd.contDiffAt.comp s
        (((Real.contDiffAt_log.mpr hs0.ne').div_const (Real.log R)).sub contDiffAt_const)
    exact hcomp.congr_of_eventuallyEq hev

variable {E : Type*} [NormedAddCommGroup E]

/-- Critical logarithmic radial cutoff `θ̄_R(x) = (logRadialProfile ζ R (‖x‖ ^ 2)) ^ k`. -/
def criticalLogRadialCutoff (ζ : ℝ → ℝ) (k : ℕ) (R : ℝ) (x : E) : ℝ :=
  radialPowerProfile (logRadialProfile ζ R) k x

lemma criticalLogRadialCutoff_def (ζ : ℝ → ℝ) (k : ℕ) (R : ℝ) :
    criticalLogRadialCutoff (E := E) ζ k R = radialPowerProfile (logRadialProfile ζ R) k := rfl

@[simp, grind =]
theorem criticalLogRadialCutoff_apply (ζ : ℝ → ℝ) (k : ℕ) (R : ℝ) (x : E) :
    criticalLogRadialCutoff ζ k R x = logRadialProfile ζ R (‖x‖ ^ 2) ^ k := rfl

/-- Explicit logarithmic formula for `criticalLogRadialCutoff` on `√R < ‖x‖`. -/
theorem criticalLogRadialCutoff_of_sqrt_lt {ζ : ℝ → ℝ} {k : ℕ} {R : ℝ} (hR : 1 < R)
    {x : E} (hx : Real.sqrt R < ‖x‖) :
    criticalLogRadialCutoff ζ k R x = ζ (Real.log (‖x‖ ^ 2) / Real.log R - 1) ^ k := by
  have hsq : R < ‖x‖ ^ 2 := (Real.sq_sqrt (zero_lt_one.trans hR).le).symm.trans_lt
    (sq_lt_sq' (by linarith [Real.sqrt_nonneg R]) hx)
  rw [criticalLogRadialCutoff_apply, logRadialProfile_of_gt ζ hsq]

/-- `criticalLogRadialCutoff ζ k R` is nonnegative when `0 ≤ ζ`. -/
theorem criticalLogRadialCutoff_nonneg {ζ : ℝ → ℝ} (hζ_nn : ∀ s, 0 ≤ ζ s)
    (k : ℕ) (R : ℝ) (x : E) : 0 ≤ criticalLogRadialCutoff ζ k R x :=
  pow_nonneg (logRadialProfile_nonneg hζ_nn R _) k

/-- `criticalLogRadialCutoff ζ k R` is bounded above by `1` when `0 ≤ ζ ≤ 1`. -/
theorem criticalLogRadialCutoff_le_one {ζ : ℝ → ℝ} (hζ_nn : ∀ s, 0 ≤ ζ s)
    (hζ_le : ∀ s, ζ s ≤ 1) (k : ℕ) (R : ℝ) (x : E) :
    criticalLogRadialCutoff ζ k R x ≤ 1 :=
  pow_le_one₀ (logRadialProfile_nonneg hζ_nn R _) (logRadialProfile_le_one hζ_le R _)

/-- `criticalLogRadialCutoff ζ k R x = 1` for `‖x‖ ≤ √R`. -/
theorem criticalLogRadialCutoff_eq_one_of_norm_le_sqrt (ζ : ℝ → ℝ) (k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {x : E} (hx : ‖x‖ ≤ Real.sqrt R) :
    criticalLogRadialCutoff ζ k R x = 1 := by
  have hsq : ‖x‖ ^ 2 ≤ R :=
    (sq_le_sq' (by linarith [norm_nonneg x]) hx).trans_eq (Real.sq_sqrt hR)
  rw [criticalLogRadialCutoff_apply, logRadialProfile_of_le ζ hsq, one_pow]

/-- `criticalLogRadialCutoff ζ k R x = 0` for `R ≤ ‖x‖` when `0 < k` and `1 < R`. -/
theorem criticalLogRadialCutoff_eq_zero_of_le_norm {ζ : ℝ → ℝ} (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0)
    {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R) {x : E} (hx : R ≤ ‖x‖) :
    criticalLogRadialCutoff ζ k R x = 0 := by
  have hsq : R ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hx
  rw [criticalLogRadialCutoff_apply, logRadialProfile_eq_zero_of_sq_le hζ_zero hR hsq,
    zero_pow hk.ne']

/-- `tsupport (criticalLogRadialCutoff ζ k R) ⊆ closedBall 0 R`. -/
theorem tsupport_criticalLogRadialCutoff_subset_closedBall {ζ : ℝ → ℝ}
    (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R) :
    tsupport (criticalLogRadialCutoff (E := E) ζ k R) ⊆ Metric.closedBall (0 : E) R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun hgt ↦ hx (criticalLogRadialCutoff_eq_zero_of_le_norm hζ_zero hk hR hgt.le)

/-- `criticalLogRadialCutoff ζ k R` has compact support in a proper space. -/
theorem hasCompactSupport_criticalLogRadialCutoff [ProperSpace E] {ζ : ℝ → ℝ}
    (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R) :
    HasCompactSupport (criticalLogRadialCutoff (E := E) ζ k R) :=
  (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_criticalLogRadialCutoff_subset_closedBall hζ_zero hk hR)

end CriticalCutoff

section CriticalCutoffInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `criticalLogRadialCutoff ζ k R` inherits `ContDiff ℝ n` regularity from `ζ` for `1 < R`. -/
theorem contDiff_criticalLogRadialCutoff {n : WithTop ℕ∞} {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ n ζ)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) (k : ℕ) {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ n (criticalLogRadialCutoff (E := E) ζ k R) :=
  contDiff_radialPowerProfile (contDiff_logRadialProfile hζ_cd hζ_one hR) k

variable [FiniteDimensional ℝ E]

/-- `Δ (criticalLogRadialCutoff ζ k R) = 0` on `ball 0 √R`. -/
theorem laplacian_criticalLogRadialCutoff_eq_zero_of_norm_lt_sqrt (ζ : ℝ → ℝ) (k : ℕ) {R : ℝ}
    (hR : 0 < R) {x : E} (hx : ‖x‖ < Real.sqrt R) :
    Δ (criticalLogRadialCutoff (E := E) ζ k R) x = 0 := by
  have hev : criticalLogRadialCutoff (E := E) ζ k R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact criticalLogRadialCutoff_eq_one_of_norm_le_sqrt ζ k hR.le (mem_ball_zero_iff.mp hy).le
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

/-- `Δ (criticalLogRadialCutoff ζ k R) = 0` outside `closedBall 0 R`. -/
theorem laplacian_criticalLogRadialCutoff_eq_zero_of_lt_norm {ζ : ℝ → ℝ}
    (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R)
    {x : E} (hx : R < ‖x‖) :
    Δ (criticalLogRadialCutoff (E := E) ζ k R) x = 0 := by
  have hev : criticalLogRadialCutoff (E := E) ζ k R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact criticalLogRadialCutoff_eq_zero_of_le_norm hζ_zero hk hR (le_of_lt hy)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

private lemma logRadialProfile_deriv_eq {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) {R : ℝ} (hR : 1 < R) {s : ℝ} (hs : 0 < s) :
    deriv (logRadialProfile ζ R) s =
      deriv ζ (Real.log s / Real.log R - 1) * (s * Real.log R)⁻¹ := by
  have hev : logRadialProfile ζ R =ᶠ[𝓝 s] fun t ↦ ζ (Real.log t / Real.log R - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact logRadialProfile_eq_comp_of_pos hζ_one hR ht
  have hζ_diff : Differentiable ℝ ζ := hζ_cd.differentiable (by norm_num)
  have hlog : HasDerivAt (fun t ↦ Real.log t / Real.log R - 1) (s * Real.log R)⁻¹ s := by
    convert ((Real.hasDerivAt_log hs.ne').div_const (Real.log R)).sub_const (1 : ℝ) using 1
    ring
  simpa [hev.deriv_eq, Function.comp_def] using ((hζ_diff _).hasDerivAt.comp s hlog).deriv

private lemma logRadialProfile_deriv2_eq {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) {R : ℝ} (hR : 1 < R) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (logRadialProfile ζ R)) s =
      deriv (deriv ζ) (Real.log s / Real.log R - 1) / (s ^ 2 * Real.log R ^ 2) -
        deriv ζ (Real.log s / Real.log R - 1) / (s ^ 2 * Real.log R) := by
  have hev : deriv (logRadialProfile ζ R) =ᶠ[𝓝 s]
      fun t ↦ deriv ζ (Real.log t / Real.log R - 1) * (t * Real.log R)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact logRadialProfile_deriv_eq hζ_cd hζ_one hR ht
  have hζ'_diff : Differentiable ℝ (deriv ζ) := hζ_cd.deriv'.differentiable one_ne_zero
  have hlogR : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  have hlog : HasDerivAt (fun t ↦ Real.log t / Real.log R - 1) (s * Real.log R)⁻¹ s := by
    convert ((Real.hasDerivAt_log hs.ne').div_const (Real.log R)).sub_const (1 : ℝ) using 1
    ring
  have ha : HasDerivAt (fun t ↦ deriv ζ (Real.log t / Real.log R - 1))
      (deriv (deriv ζ) (Real.log s / Real.log R - 1) * (s * Real.log R)⁻¹) s := by
    simpa [Function.comp_def] using (hζ'_diff _).hasDerivAt.comp s hlog
  have hb : HasDerivAt (fun t : ℝ ↦ (t * Real.log R)⁻¹) (-(s ^ 2 * Real.log R)⁻¹) s := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log R) (Real.log R) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.log R)
    convert hmul.inv (mul_ne_zero hs.ne' hlogR) using 1
    field_simp [hs.ne', hlogR]
  rw [hev.deriv_eq, (ha.fun_mul hb).deriv]
  field_simp [hs.ne', hlogR]
  ring

private lemma logRadialProfile_deriv_eq_zero_of_notMem {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {R : ℝ} (hR : 1 < R)
    {s : ℝ} (hs : s ∉ Set.Ioo R (R ^ 2)) :
    deriv (logRadialProfile ζ R) s = 0 ∧ deriv (deriv (logRadialProfile ζ R)) s = 0 := by
  have hρ_cd : ContDiff ℝ 2 (logRadialProfile ζ R) := contDiff_logRadialProfile hζ_cd hζ_one hR
  have hd1_cont : Continuous (deriv (logRadialProfile ζ R)) := hρ_cd.continuous_deriv (by norm_num)
  have hd2_cont : Continuous (deriv (deriv (logRadialProfile ζ R))) :=
    hρ_cd.deriv'.continuous_deriv le_rfl
  have hlt_R : ∀ t ∈ Set.Iio R,
      deriv (logRadialProfile ζ R) t = 0 ∧ deriv (deriv (logRadialProfile ζ R)) t = 0 := by
    intro t ht
    have hev : logRadialProfile ζ R =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu; exact logRadialProfile_of_le ζ hu.le
    have hev1 : deriv (logRadialProfile ζ R) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      have hevu : logRadialProfile ζ R =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu] with v hv; exact logRadialProfile_of_le ζ hv.le
      rw [hevu.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩
  have hgt_sq : ∀ t ∈ Set.Ioi (R ^ 2),
      deriv (logRadialProfile ζ R) t = 0 ∧ deriv (deriv (logRadialProfile ζ R)) t = 0 := by
    intro t ht
    have hev : logRadialProfile ζ R =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact logRadialProfile_eq_zero_of_sq_le hζ_zero hR hu.le
    have hev1 : deriv (logRadialProfile ζ R) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hevu : logRadialProfile ζ R =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact logRadialProfile_eq_zero_of_sq_le hζ_zero hR hv.le
      rw [hevu.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩
  have hle_R : ∀ t ≤ R,
      deriv (logRadialProfile ζ R) t = 0 ∧ deriv (deriv (logRadialProfile ζ R)) t = 0 :=
    fun t ht ↦ ⟨(isClosed_eq hd1_cont continuous_const).closure_subset_iff.mpr
        (fun u hu ↦ (hlt_R u hu).1) (by simpa [closure_Iio] using ht),
      (isClosed_eq hd2_cont continuous_const).closure_subset_iff.mpr
        (fun u hu ↦ (hlt_R u hu).2) (by simpa [closure_Iio] using ht)⟩
  have hge_sq : ∀ t ≥ R ^ 2,
      deriv (logRadialProfile ζ R) t = 0 ∧ deriv (deriv (logRadialProfile ζ R)) t = 0 :=
    fun t ht ↦ ⟨(isClosed_eq hd1_cont continuous_const).closure_subset_iff.mpr
        (fun u hu ↦ (hgt_sq u hu).1) (by simpa [closure_Ioi] using ht),
      (isClosed_eq hd2_cont continuous_const).closure_subset_iff.mpr
        (fun u hu ↦ (hgt_sq u hu).2) (by simpa [closure_Ioi] using ht)⟩
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
  exact hs.elim (hle_R s) (hge_sq s)

private lemma criticalLogRadialCutoff_capDensity_le_of_mem_annulus
    {p : ℝ} (hp1 : 1 < p) (hq : Real.conjExponent p = (Module.finrank ℝ E : ℝ) / 2)
    {k : ℕ} (hkp' : 2 * Real.conjExponent p < k)
    {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1)
    (hζ_one : ∀ s ≤ 0, ζ s = 1)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖deriv ζ τ‖ ≤ M₁)
    (hM₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv ζ) τ‖ ≤ M₂)
    {R : ℝ} (hR : 1 < R) {x : E} (hx : Real.sqrt R < ‖x‖ ∧ ‖x‖ < R) :
    capDensity p (Δ (criticalLogRadialCutoff (E := E) ζ k R) x)
      (criticalLogRadialCutoff (E := E) ζ k R x) ≤
    ENNReal.ofReal (radialPowerCapConst (Module.finrank ℝ E) k p *
        (1 + 2 ^ (Real.conjExponent p - 1)) * M₁ ^ Real.conjExponent p *
          Real.log R ^ (-Real.conjExponent p) +
        radialPowerCapConst (Module.finrank ℝ E) k p *
          (M₁ ^ (2 * Real.conjExponent p) +
            2 ^ (Real.conjExponent p - 1) * M₂ ^ Real.conjExponent p) *
          Real.log R ^ (-2 * Real.conjExponent p)) *
      ENNReal.ofReal (‖x‖ ^ (-(Module.finrank ℝ E : ℝ))) := by
  set N := Module.finrank ℝ E
  set q := Real.conjExponent p
  set C₀ := radialPowerCapConst N k p
  have hk_pos : 0 < k := by
    have hq_nn : 0 ≤ q := (Real.HolderConjugate.conjExponent hp1).symm.nonneg
    have hk_real : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hkp'
    exact_mod_cast hk_real
  have hC₀_nn : 0 ≤ C₀ := (radialPowerCapConst_pos N hk_pos p).le
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp1).symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h2q : 2 * q = N := by rw [hq]; ring
  have hkq_nn : 0 ≤ (k : ℝ) - 2 * q := sub_nonneg.mpr hkp'.le
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hρ_cd : ContDiff ℝ 2 (logRadialProfile ζ R) := contDiff_logRadialProfile hζ_cd hζ_one hR
  have hρ_nn : ∀ s ≥ 0, 0 ≤ logRadialProfile ζ R s := fun s _ ↦ logRadialProfile_nonneg hζ_nn R s
  have hs_Ioo : ‖x‖ ^ 2 ∈ Set.Ioo R (R ^ 2) :=
    ⟨(Real.sq_sqrt hR_pos.le).symm.trans_lt
        (sq_lt_sq' (by linarith [Real.sqrt_nonneg R]) hx.1),
      sq_lt_sq' (by linarith [norm_nonneg x]) hx.2⟩
  have hx_pos : 0 < ‖x‖ := (Real.sqrt_pos.mpr hR_pos).trans hx.1
  have hs_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  have hτ_mem : Real.log (‖x‖ ^ 2) / Real.log R - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : Real.log R < Real.log (‖x‖ ^ 2) := Real.log_lt_log hR_pos hs_Ioo.1
    have h2 : Real.log (‖x‖ ^ 2) < 2 * Real.log R := by
      simpa [Real.log_pow] using Real.log_lt_log hs_pos hs_Ioo.2
    exact ⟨by linarith [(one_lt_div hlogR).mpr h1], by linarith [(div_lt_iff₀ hlogR).mpr h2]⟩
  have hd1_bound : |deriv (logRadialProfile ζ R) (‖x‖ ^ 2)| ≤
      M₁ / (‖x‖ ^ 2 * Real.log R) := by
    rw [logRadialProfile_deriv_eq hζ_cd hζ_one hR hs_pos, abs_mul, abs_inv,
      abs_of_pos (mul_pos hs_pos hlogR), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hM₁ _ hτ_mem) (by positivity)
  have hd2_bound : |deriv (deriv (logRadialProfile ζ R)) (‖x‖ ^ 2)| ≤
      M₂ / ((‖x‖ ^ 2) ^ 2 * Real.log R ^ 2) + M₁ / ((‖x‖ ^ 2) ^ 2 * Real.log R) := by
    rw [logRadialProfile_deriv2_eq hζ_cd hζ_one hR hs_pos]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hlogR)),
      abs_of_pos (mul_pos (sq_pos_of_pos hs_pos) hlogR)]
    exact add_le_add
      (div_le_div_of_nonneg_right (hM₂ _ hτ_mem)
        (mul_nonneg (sq_nonneg (‖x‖ ^ 2)) (sq_nonneg (Real.log R))))
      (div_le_div_of_nonneg_right (hM₁ _ hτ_mem) (mul_nonneg (sq_nonneg (‖x‖ ^ 2)) hlogR.le))
  set r := logRadialProfile ζ R (‖x‖ ^ 2)
  set d1 := deriv (logRadialProfile ζ R) (‖x‖ ^ 2)
  set d2 := deriv (deriv (logRadialProfile ζ R)) (‖x‖ ^ 2)
  have hr_le : r ≤ 1 := logRadialProfile_le_one hζ_le R _
  have hr_nn : 0 ≤ r := logRadialProfile_nonneg hζ_nn R _
  have hx2q : ‖x‖ ^ (2 * q) = (‖x‖ ^ 2) ^ q := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
  have hx_negN : (‖x‖ ^ 2) ^ (-q) = ‖x‖ ^ (-(N : ℝ)) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat,
      show 2 * (-q) = -(N : ℝ) by linarith [h2q]]
  have hlog_neg2 : ((Real.log R ^ 2)⁻¹) ^ q = Real.log R ^ (-2 * q) := by
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast (Real.log R) 2, ← Real.rpow_mul hlogR.le, Nat.cast_ofNat]
    ring_nf
  have ht1 : |r * d1| ^ q ≤ M₁ ^ q * Real.log R ^ (-q) * ‖x‖ ^ (-(N : ℝ)) := by
    have hle : |r * d1| ≤ M₁ * (Real.log R)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
      rw [abs_mul, abs_of_nonneg hr_nn]
      calc
        r * |d1| ≤ 1 * (M₁ / (‖x‖ ^ 2 * Real.log R)) :=
          mul_le_mul hr_le hd1_bound (abs_nonneg _) zero_le_one
        _ = M₁ * (Real.log R)⁻¹ * (‖x‖ ^ 2)⁻¹ := by ring
    calc
      |r * d1| ^ q ≤ (M₁ * (Real.log R)⁻¹ * (‖x‖ ^ 2)⁻¹) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) hle hq0.le
      _ = M₁ ^ q * ((Real.log R)⁻¹) ^ q * ((‖x‖ ^ 2)⁻¹) ^ q := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM₁_nn (by positivity)]
      _ = M₁ ^ q * Real.log R ^ (-q) * ‖x‖ ^ (-(N : ℝ)) := by
        rw [Real.inv_rpow hlogR.le, ← Real.rpow_neg hlogR.le,
          Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, hx_negN]
  have ht2 : ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) ≤
      M₁ ^ (2 * q) * Real.log R ^ (-2 * q) * ‖x‖ ^ (-(N : ℝ)) := by
    have hd1_sq : |d1| ^ 2 ≤ (M₁ / (‖x‖ ^ 2 * Real.log R)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg d1, div_nonneg hM₁_nn (mul_nonneg hs_pos.le hlogR.le)])
        hd1_bound
    have hle : ‖x‖ ^ 2 * |d1| ^ 2 ≤ M₁ ^ 2 * ((Real.log R) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
      calc
        ‖x‖ ^ 2 * |d1| ^ 2 ≤ ‖x‖ ^ 2 * (M₁ / (‖x‖ ^ 2 * Real.log R)) ^ 2 :=
          mul_le_mul_of_nonneg_left hd1_sq hs_pos.le
        _ = M₁ ^ 2 * ((Real.log R) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ := by field_simp [hs_pos.ne', hlogR.ne']
    have hlhs : ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) = (‖x‖ ^ 2 * |d1| ^ 2) ^ q := by
      rw [Real.mul_rpow hs_pos.le (sq_nonneg _), hx2q, ← Real.rpow_natCast |d1| 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
    calc
      ‖x‖ ^ (2 * q) * |d1| ^ (2 * q)
        ≤ (M₁ ^ 2 * ((Real.log R) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹) ^ q := by
          rw [hlhs]; exact Real.rpow_le_rpow (by positivity) hle hq0.le
      _ = (M₁ ^ 2) ^ q * (((Real.log R) ^ 2)⁻¹) ^ q * ((‖x‖ ^ 2)⁻¹) ^ q := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (sq_nonneg _) (by positivity)]
      _ = M₁ ^ (2 * q) * Real.log R ^ (-2 * q) * ‖x‖ ^ (-(N : ℝ)) := by
          rw [← Real.rpow_natCast M₁ 2, ← Real.rpow_mul hM₁_nn, Nat.cast_ofNat,
            hlog_neg2, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, hx_negN]
  have ht3 : ‖x‖ ^ (2 * q) * |r * d2| ^ q ≤
      2 ^ (q - 1) * (M₁ ^ q * Real.log R ^ (-q) + M₂ ^ q * Real.log R ^ (-2 * q)) *
        ‖x‖ ^ (-(N : ℝ)) := by
    have hle : ‖x‖ ^ 2 * |r * d2| ≤
        (M₁ * (Real.log R)⁻¹ + M₂ * ((Real.log R) ^ 2)⁻¹) * (‖x‖ ^ 2)⁻¹ := by
      rw [abs_mul, abs_of_nonneg hr_nn]
      calc
        ‖x‖ ^ 2 * (r * |d2|) ≤ ‖x‖ ^ 2 * (1 * (M₂ / ((‖x‖ ^ 2) ^ 2 * Real.log R ^ 2) +
            M₁ / ((‖x‖ ^ 2) ^ 2 * Real.log R))) := by gcongr
        _ = (M₁ * (Real.log R)⁻¹ + M₂ * ((Real.log R) ^ 2)⁻¹) * (‖x‖ ^ 2)⁻¹ := by
          field_simp [hs_pos.ne', hlogR.ne']; ring
    have hrhs2 : (M₁ * (Real.log R)⁻¹ + M₂ * ((Real.log R) ^ 2)⁻¹) ^ q ≤
        2 ^ (q - 1) * (M₁ ^ q * Real.log R ^ (-q) + M₂ ^ q * Real.log R ^ (-2 * q)) := by
      let f2 : Fin 2 → ℝ := ![M₁ * (Real.log R)⁻¹, M₂ * ((Real.log R) ^ 2)⁻¹]
      have h2sum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
        (f := f2) hq1.le fun i _ ↦ by
          fin_cases i
          · exact mul_nonneg hM₁_nn (inv_nonneg.mpr hlogR.le)
          · exact mul_nonneg hM₂_nn (inv_nonneg.mpr (sq_nonneg _))
      have hp1' : (M₁ * (Real.log R)⁻¹) ^ q = M₁ ^ q * Real.log R ^ (-q) := by
        rw [Real.mul_rpow hM₁_nn (by positivity), Real.inv_rpow hlogR.le,
          ← Real.rpow_neg hlogR.le]
      have hp2' : (M₂ * ((Real.log R) ^ 2)⁻¹) ^ q = M₂ ^ q * Real.log R ^ (-2 * q) := by
        rw [Real.mul_rpow hM₂_nn (by positivity), hlog_neg2]
      simpa [f2, Fin.sum_univ_two, hp1', hp2'] using h2sum
    rw [show ‖x‖ ^ (2 * q) * |r * d2| ^ q = (‖x‖ ^ 2 * |r * d2|) ^ q from by
      rw [Real.mul_rpow hs_pos.le (abs_nonneg _), hx2q]]
    calc
      (‖x‖ ^ 2 * |r * d2|) ^ q
        ≤ ((M₁ * (Real.log R)⁻¹ + M₂ * ((Real.log R) ^ 2)⁻¹) * (‖x‖ ^ 2)⁻¹) ^ q :=
          Real.rpow_le_rpow (by positivity) hle hq0.le
      _ = (M₁ * (Real.log R)⁻¹ + M₂ * ((Real.log R) ^ 2)⁻¹) ^ q * ((‖x‖ ^ 2)⁻¹) ^ q :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 2 ^ (q - 1) * (M₁ ^ q * Real.log R ^ (-q) + M₂ ^ q * Real.log R ^ (-2 * q)) *
            ‖x‖ ^ (-(N : ℝ)) := by
          rw [Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, hx_negN]
          exact mul_le_mul_of_nonneg_right hrhs2 (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (capDensity_radialPowerProfile_le (E := E) hp1 hρ_cd hρ_nn hkp' x).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum3 : |r * d1| ^ q + ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) + ‖x‖ ^ (2 * q) * |r * d2| ^ q ≤
      ((1 + 2 ^ (q - 1)) * M₁ ^ q * Real.log R ^ (-q) +
        (M₁ ^ (2 * q) + 2 ^ (q - 1) * M₂ ^ q) * Real.log R ^ (-2 * q)) * ‖x‖ ^ (-(N : ℝ)) := by
    linarith [ht1, ht2, ht3]
  calc
    C₀ * r ^ ((k : ℝ) - 2 * q) *
        (|r * d1| ^ q + ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) + ‖x‖ ^ (2 * q) * |r * d2| ^ q)
      ≤ C₀ * 1 *
          (|r * d1| ^ q + ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) + ‖x‖ ^ (2 * q) * |r * d2| ^ q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hr_nn hr_le hkq_nn) hC₀_nn) (by positivity)
    _ ≤ C₀ * 1 * (((1 + 2 ^ (q - 1)) * M₁ ^ q * Real.log R ^ (-q) +
          (M₁ ^ (2 * q) + 2 ^ (q - 1) * M₂ ^ q) * Real.log R ^ (-2 * q)) *
          ‖x‖ ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Spatial mass bound $K_0(\bar{\theta}_R) \le \omega_N R^N$ for `criticalLogRadialCutoff`. -/
theorem spaceProfileCapK0_criticalLogRadialCutoff_le {ζ : ℝ → ℝ} (hζ_cont : Continuous ζ)
    (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1) (hζ_one : ∀ s ≤ 0, ζ s = 1)
    (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R) :
    spaceProfileCapK0 (criticalLogRadialCutoff (E := E) ζ k R) ≤
      (volume : Measure E).real (Metric.ball (0 : E) 1) * R ^ Module.finrank ℝ E := by
  rw [spaceProfileCapK0_def]
  have hzero : ∀ x ∉ Metric.ball (0 : E) R, criticalLogRadialCutoff ζ k R x = 0 := fun x hx ↦
    criticalLogRadialCutoff_eq_zero_of_le_norm hζ_zero hk hR (by simpa [mem_ball_zero_iff] using hx)
  have hcont : Continuous (criticalLogRadialCutoff (E := E) ζ k R) :=
    (contDiff_criticalLogRadialCutoff (n := 0) (contDiff_zero.mpr hζ_cont) hζ_one k hR).continuous
  have hint_b : IntegrableOn (criticalLogRadialCutoff (E := E) ζ k R) (Metric.ball (0 : E) R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    ∫ x in Metric.ball (0 : E) R, criticalLogRadialCutoff ζ k R x
      ≤ ∫ _ in Metric.ball (0 : E) R, (1 : ℝ) :=
        setIntegral_mono_on hint_b (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
          fun x _ ↦ criticalLogRadialCutoff_le_one hζ_nn hζ_le k R x
    _ = (volume : Measure E).real (Metric.ball (0 : E) R) := by simp
    _ = (volume : Measure E).real (Metric.ball (0 : E) 1) * R ^ Module.finrank ℝ E := by
        rw [measureReal_def, measureReal_def,
          Measure.addHaar_ball_of_pos volume (0 : E) (zero_lt_one.trans hR), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (zero_lt_one.trans hR).le _), mul_comm]

private lemma lintegral_annulus_norm_rpow_neg_finrank
    [Nontrivial E] {R : ℝ} (hR : 1 < R) :
    ∫⁻ x : E, (if Real.sqrt R < ‖x‖ ∧ ‖x‖ < R
      then ENNReal.ofReal (‖x‖ ^ (-(Module.finrank ℝ E : ℝ))) else 0) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) *
        (volume : Measure E).real (Metric.ball (0 : E) 1) / 2 * Real.log R) := by
  set N := Module.finrank ℝ E
  have hN1 : 1 ≤ N := Module.finrank_pos
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hsqrt_lt : Real.sqrt R < R := (Real.sqrt_lt' hR_pos).mpr (by nlinarith)
  let g : E → ℝ := fun x ↦ if Real.sqrt R < ‖x‖ ∧ ‖x‖ < R then ‖x‖ ^ (-(N : ℝ)) else 0
  have hg_nn : ∀ x : E, 0 ≤ g x := fun x ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_pt : ∀ x : E, (if Real.sqrt R < ‖x‖ ∧ ‖x‖ < R
      then ENNReal.ofReal (‖x‖ ^ (-(N : ℝ))) else 0) = ENNReal.ofReal (g x) := fun x ↦ by
    dsimp [g]; split_ifs <;> simp
  have hg_meas : AEStronglyMeasurable g volume := by
    have hset : MeasurableSet {x : E | Real.sqrt R < ‖x‖ ∧ ‖x‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    exact ((continuous_norm.measurable.pow_const _).ite hset measurable_const).aestronglyMeasurable
  have hg_bdd : ∀ x ∈ Metric.ball (0 : E) R, ‖g x‖ ≤ (Real.sqrt R) ^ (-(N : ℝ)) := fun x _ ↦ by
    dsimp [g]
    split_ifs with hx
    · rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow_of_nonpos hsqrt_pos hx.1.le (by simp)
    · rw [abs_zero]; positivity
  have hg_int_ball : IntegrableOn g (Metric.ball (0 : E) R) :=
    IntegrableOn.of_bound measure_ball_lt_top hg_meas.restrict _
      (ae_restrict_of_forall_mem measurableSet_ball hg_bdd)
  have hg_compl : ∀ x ∉ Metric.ball (0 : E) R, g x = 0 := fun x hx ↦ by
    rw [mem_ball_zero_iff, not_lt] at hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx.not_gt
  have hg_int : Integrable g :=
    (integrableOn_iff_integrable_of_support_subset fun x hx ↦
      by_contra fun hnot ↦ hx (hg_compl x hnot)).mp hg_int_ball
  simp_rw [hg_pt]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg_compl,
    setIntegral_ball_zero_eq_integral_Ioo hg_int_ball]
  have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) R, s ^ (N - 1) •
      ∫ θ : sphere (0 : E) 1, g (s • (θ : E)) ∂(volume : Measure E).toSphere =
      (Set.Ioi (Real.sqrt R)).indicator
        (fun s ↦ s⁻¹ * (volume : Measure E).toSphere.real Set.univ) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hnorm : ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    by_cases hgt : Real.sqrt R < s
    · rw [indicator_of_mem (mem_Ioi.mpr hgt)]
      have hcongr : ∀ θ : sphere (0 : E) 1, g (s • (θ : E)) = s ^ (-(N : ℝ)) := fun θ ↦ by
        simp [g, hnorm θ, hgt, hs.2]
      simp_rw [hcongr, integral_const, smul_eq_mul]
      have hpow : s ^ (N - 1) * s ^ (-(N : ℝ)) = s⁻¹ := by
        rw [← Real.rpow_natCast s (N - 1), ← Real.rpow_add hs0, Nat.cast_sub hN1, Nat.cast_one]
        ring_nf; exact Real.rpow_neg_one s
      calc
        s ^ (N - 1) * ((volume : Measure E).toSphere.real Set.univ * s ^ (-(N : ℝ)))
          = (s ^ (N - 1) * s ^ (-(N : ℝ))) * (volume : Measure E).toSphere.real Set.univ := by ring
        _ = s⁻¹ * (volume : Measure E).toSphere.real Set.univ := by rw [hpow]
    · rw [indicator_of_notMem (by simpa using hgt)]
      have hcongr : ∀ θ : sphere (0 : E) 1, g (s • (θ : E)) = 0 := fun θ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [hnorm θ] using h.1) hgt
      simp [hcongr]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ioi,
    show Set.Ioo (0 : ℝ) R ∩ Set.Ioi (Real.sqrt R) = Set.Ioo (Real.sqrt R) R by
      ext s; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hsqrt_pos.trans h.1, h.2⟩, h.1⟩⟩,
    integral_mul_const, Measure.toSphere_real_apply_univ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hsqrt_lt.le, integral_inv_of_pos hsqrt_pos hR_pos,
    Real.log_div hR_pos.ne' hsqrt_pos.ne', Real.log_sqrt hR_pos.le]
  congr 1; ring

/-- Critical logarithmic decay estimate
$K_2(\bar{\theta}_R) \le C_1 (\ln R)^{1 - p'} + C_2 (\ln R)^{1 - 2p'}$ for all $R > 1$, when
$N \ge 3$, $p = N / (N - 2)$, and $k > N$. -/
theorem exists_spaceProfileCapK2_criticalLogRadialCutoff_le
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {k : ℕ} (hkp : (Module.finrank ℝ E : ℝ) < k)
    {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ R : ℝ, 1 < R →
      spaceProfileCapK2 p (criticalLogRadialCutoff (E := E) ζ k R) ≤
        ENNReal.ofReal (C₁ * Real.log R ^ (1 - Real.conjExponent p) +
          C₂ * Real.log R ^ (1 - 2 * Real.conjExponent p)) := by
  set N := Module.finrank ℝ E
  have hN_pos : 0 < N := by omega
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hN_pos
  have hk_pos : 0 < k := by
    rw [← Nat.cast_pos (α := ℝ)]
    linarith [(by exact_mod_cast hN : (3 : ℝ) ≤ N)]
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp1 : 1 < p := by rw [hp, one_lt_div hN2]; linarith
  have hq : Real.conjExponent p = (N : ℝ) / 2 := by
    rw [Real.conjExponent, hp]; field_simp [hN2.ne']; ring
  have hq0 : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp1).symm.pos
  have h2q : 2 * Real.conjExponent p = N := by rw [hq]; ring
  have hkp' : 2 * Real.conjExponent p < k := by rw [h2q]; exact hkp
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hζ_cd.continuous_deriv (by norm_num)).continuousOn (s := Set.Icc (0 : ℝ) 1)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hζ_cd.deriv'.continuous_deriv le_rfl).continuousOn (s := Set.Icc (0 : ℝ) 1)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, zero_le_one⟩)
  set q := Real.conjExponent p
  set C₀ := radialPowerCapConst N k p
  have hC₀_nn : 0 ≤ C₀ := (radialPowerCapConst_pos N hk_pos p).le
  set K₁ : ℝ := C₀ * (1 + 2 ^ (q - 1)) * M₁ ^ q
  set K₂ : ℝ := C₀ * (M₁ ^ (2 * q) + 2 ^ (q - 1) * M₂ ^ q)
  set ωN := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_nn : 0 ≤ ωN := ENNReal.toReal_nonneg
  refine ⟨K₁ * ((N : ℝ) * ωN / 2), by positivity, K₂ * ((N : ℝ) * ωN / 2), by positivity,
    fun R hR ↦ ?_⟩
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hρ_cd : ContDiff ℝ 2 (logRadialProfile ζ R) := contDiff_logRadialProfile hζ_cd hζ_one hR
  have hρ_nn : ∀ s ≥ 0, 0 ≤ logRadialProfile ζ R s := fun s _ ↦ logRadialProfile_nonneg hζ_nn R s
  have hpt_bound : ∀ x : E,
      capDensity p (Δ (criticalLogRadialCutoff (E := E) ζ k R) x)
        (criticalLogRadialCutoff (E := E) ζ k R x) ≤
      ENNReal.ofReal (K₁ * Real.log R ^ (-q) + K₂ * Real.log R ^ (-2 * q)) *
        (if Real.sqrt R < ‖x‖ ∧ ‖x‖ < R
          then ENNReal.ofReal (‖x‖ ^ (-(N : ℝ))) else 0) := by
    intro x
    by_cases hx : Real.sqrt R < ‖x‖ ∧ ‖x‖ < R
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      exact criticalLogRadialCutoff_capDensity_le_of_mem_annulus hp1 hq hkp' hζ_cd hζ_nn hζ_le
        hζ_one hM₁_nn hM₂_nn hM₁ hM₂ hR hx
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), mul_zero]
      have hnot_Ioo : ‖x‖ ^ 2 ∉ Set.Ioo R (R ^ 2) := fun hmem ↦ hx
        ⟨by rw [← Real.sqrt_sq (norm_nonneg x)]
            exact Real.sqrt_lt_sqrt (zero_lt_one.trans hR).le hmem.1,
          lt_of_not_ge fun hge ↦
            (sq_le_sq' (by linarith [norm_nonneg x, zero_lt_one.trans hR]) hge).not_gt hmem.2⟩
      have hd0 := logRadialProfile_deriv_eq_zero_of_notMem hζ_cd hζ_one hζ_zero hR hnot_Ioo
      rw [criticalLogRadialCutoff_def, capDensity_radialPowerProfile hp1 hρ_cd hρ_nn hkp' x,
        radialPowerQuadFactor_def, hd0.1, hd0.2]
      simp [show (0 : ℝ) ^ Real.conjExponent p = 0 from Real.zero_rpow hq0.ne']
  rw [spaceProfileCapK2_def]
  calc
    ∫⁻ x : E, capDensity p (Δ (criticalLogRadialCutoff (E := E) ζ k R) x)
        (criticalLogRadialCutoff (E := E) ζ k R x)
      ≤ ∫⁻ x : E, ENNReal.ofReal (K₁ * Real.log R ^ (-q) + K₂ * Real.log R ^ (-2 * q)) *
          (if Real.sqrt R < ‖x‖ ∧ ‖x‖ < R
            then ENNReal.ofReal (‖x‖ ^ (-(N : ℝ))) else 0) := lintegral_mono hpt_bound
    _ = ENNReal.ofReal (K₁ * Real.log R ^ (-q) + K₂ * Real.log R ^ (-2 * q)) *
          ENNReal.ofReal ((N : ℝ) * ωN / 2 * Real.log R) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_annulus_norm_rpow_neg_finrank hR]
    _ = ENNReal.ofReal (K₁ * ((N : ℝ) * ωN / 2) * Real.log R ^ (1 - q) +
          K₂ * ((N : ℝ) * ωN / 2) * Real.log R ^ (1 - 2 * q)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : Real.log R ^ (-q) * Real.log R = Real.log R ^ (1 - q) := by
          rw [← Real.rpow_add_one hlogR.ne', neg_add_eq_sub]
        have h2 : Real.log R ^ (-2 * q) * Real.log R = Real.log R ^ (1 - 2 * q) := by
          rw [← Real.rpow_add_one hlogR.ne', neg_mul, neg_add_eq_sub]
        calc
          (K₁ * Real.log R ^ (-q) + K₂ * Real.log R ^ (-2 * q)) * ((N : ℝ) * ωN / 2 * Real.log R)
            = K₁ * ((N : ℝ) * ωN / 2) * (Real.log R ^ (-q) * Real.log R) +
                K₂ * ((N : ℝ) * ωN / 2) * (Real.log R ^ (-2 * q) * Real.log R) := by ring
          _ = _ := by rw [h1, h2]

/-- Simplified logarithmic decay bound $K_2(\bar{\theta}_R) \le C (\ln R)^{1 - p'}$ for all
$R \ge e$. -/
theorem exists_spaceProfileCapK2_criticalLogRadialCutoff_le_of_exp_le
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {k : ℕ} (hkp : (Module.finrank ℝ E : ℝ) < k)
    {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      spaceProfileCapK2 p (criticalLogRadialCutoff (E := E) ζ k R) ≤
        ENNReal.ofReal (C * Real.log R ^ (1 - Real.conjExponent p)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ :=
    exists_spaceProfileCapK2_criticalLogRadialCutoff_le (E := E) hN hp hkp hζ_cd hζ_nn hζ_le
      hζ_one hζ_zero
  have hp1 : 1 < p := by
    have hN2 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by
      have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
      linarith
    rw [hp, one_lt_div hN2]; linarith
  have hq0 : 0 ≤ Real.conjExponent p := (Real.HolderConjugate.conjExponent hp1).symm.nonneg
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun R hR ↦ ?_⟩
  have h1_lt_R : 1 < R := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hR
  have h1_le_log : 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
  have hpow_le : Real.log R ^ (1 - 2 * Real.conjExponent p) ≤
      Real.log R ^ (1 - Real.conjExponent p) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_log (by linarith)
  refine (hbound R h1_lt_R).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    C₁ * Real.log R ^ (1 - Real.conjExponent p) + C₂ * Real.log R ^ (1 - 2 * Real.conjExponent p)
      ≤ C₁ * Real.log R ^ (1 - Real.conjExponent p) + C₂ * Real.log R ^ (1 - Real.conjExponent p) :=
        by gcongr
    _ = (C₁ + C₂) * Real.log R ^ (1 - Real.conjExponent p) := by ring

/-- Finiteness of $K_2(\bar{\theta}_R)$ for `criticalLogRadialCutoff` when $N \ge 3$,
$p = N / (N - 2)$, $k > N$, and $R > 1$. -/
theorem spaceProfileCapK2_criticalLogRadialCutoff_lt_top
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {k : ℕ} (hkp : (Module.finrank ℝ E : ℝ) < k)
    {ζ : ℝ → ℝ} (hζ_cd : ContDiff ℝ 2 ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1)
    (hζ_one : ∀ s ≤ 0, ζ s = 1) (hζ_zero : ∀ s, 1 ≤ s → ζ s = 0) {R : ℝ} (hR : 1 < R) :
    spaceProfileCapK2 p (criticalLogRadialCutoff (E := E) ζ k R) < ⊤ := by
  obtain ⟨C₁, _, C₂, _, hbound⟩ :=
    exists_spaceProfileCapK2_criticalLogRadialCutoff_le (E := E) hN hp hkp hζ_cd hζ_nn hζ_le
      hζ_one hζ_zero
  exact lt_of_le_of_lt (hbound R hR) ENNReal.ofReal_lt_top

end CriticalCutoffInner

end TauCeti.PDE
