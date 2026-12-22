module

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RungePeakSeries
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantitative Ill-Posedness and Conditional Stability of Analytic Continuation

This module develops the quantitative dichotomy between unconditional ill-posedness and
conditional Hölder stability for analytic continuation in the complex plane:

1. **Unbounded ill-posedness via Runge peak polynomials**:
   `Complex.exists_polynomial_norm_le_and_eval_eq` and `Complex.exists_entire_norm_le_and_gt`
   show that without a global *a priori* bound, a polynomial (hence entire function) can be
   arbitrarily small on a bounded set `E` while attaining any prescribed value or arbitrarily large
   modulus at any point outside `TauCeti.filledHull (closure E)`.
2. **Hadamard three-circles chain propagation**:
   `Complex.exists_exponent_of_ball_subset` uses a clopen argument on an open connected domain `Ω`
   and `Complex.norm_le_rpow_annulusExponent` to propagate a smallness bound `≤ ε` on a closed
   ball `closedBall w₀ r₀ ⊆ Ω` together with a global bound `≤ 1` on `Ω` to a Hölder bound
   `‖f z‖ ≤ ε ^ α` (`α ∈ (0, 1)`) at any target point `z ∈ Ω`.
   `Complex.exists_exponent_of_nonempty_interior` specializes this to any subset `E ⊆ closure Ω`
   with `(interior E).Nonempty`.
3. **Explicit holomorphic logarithmic barriers on one-sided collars and $C^1$ arcs**:
   `Complex.HasOneSidedC1Collar` packages a local rotated continuous graph `y = ψ x` in `E`
   bordered on one side (`ψ x < y < δ`) by `Ω`. On this domain, the explicit holomorphic barrier
   `H w = (Real.log (3 * δ / 4) - Complex.log (-I * (w + I * (δ / 4)))) / Real.log 6` and the
   maximum modulus principle yield a uniform ball estimate
   `Complex.exists_ball_exponent_of_hasOneSidedC1Collar`, global collar stability
   `Complex.exists_exponent_of_hasOneSidedC1Collar`, and interior/meeting $C^1$-arc stability
   `Complex.exists_exponent_of_c1_arc_subset_open` via
   `Complex.hasOneSidedC1Collar_of_c1_arc_subset_open`.
4. **Exact three-circles annulus falloff and witnesses**:
   `Complex.annulus_continuation_bound` records the sharp annulus exponent
   `1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)`, paired with positive and sharp witnesses
   `Complex.hasOneSidedC1Collar_upperHalfPlane_realLine` and
   `Complex.annulus_continuation_bound_sharp_witness`.

## Main declarations

* `Complex.exists_polynomial_norm_le_and_eval_eq`, `Complex.exists_entire_norm_le_and_gt`:
  unbounded ill-posedness of analytic continuation outside `TauCeti.filledHull (closure E)`.
* `Complex.exists_exponent_of_ball_subset`, `Complex.exists_exponent_of_nonempty_interior`:
  Hadamard three-circles chain propagation and conditional stability from nonempty-interior sets
  `E ⊆ closure Ω`.
* `Complex.HasOneSidedC1Collar`, `Complex.hasOneSidedC1Collar_def`,
  `Complex.HasOneSidedC1Collar.mono`, `Complex.hasOneSidedC1Collar_of_c1_arc_subset_open`,
  `Complex.exists_ball_exponent_of_hasOneSidedC1Collar`,
  `Complex.exists_exponent_of_hasOneSidedC1Collar`,
  `Complex.exists_exponent_of_c1_arc_subset_open`: explicit logarithmic barrier and conditional
  Hölder stability on one-sided collars and regular $C^1$ arcs.
* `Complex.annulus_continuation_bound`: exact Hadamard three-circles annulus falloff formula.
* `Complex.hasOneSidedC1Collar_upperHalfPlane_realLine`,
  `Complex.annulus_continuation_bound_sharp_witness`: boundary-arc non-vacuity and sharp
  annulus-exponent attainment witnesses.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Polynomial Set Topology

namespace Complex

private lemma rpow_le_of_le_one_and_rpow {v : ℂ} {ε α β : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hαβ : α ≤ β) (hv1 : ‖v‖ ≤ 1)
    (hvβ : ε ≤ 1 → ‖v‖ ≤ ε ^ β) : ‖v‖ ≤ ε ^ α := by
  by_cases hle : ε ≤ 1
  · exact (hvβ hle).trans (Real.rpow_le_rpow_of_exponent_ge hε hle hαβ)
  · push Not at hle
    exact hv1.trans (Real.one_le_rpow hle.le hα)

/-! ### Unbounded Ill-Posedness via Runge Peak Polynomials -/

section IllPosedness

/-- **Unbounded ill-posedness of analytic continuation (polynomial value prescription)**: for any
bounded set `E ⊆ ℂ`, any point `z ∉ TauCeti.filledHull (closure E)`, any `ε > 0`, and any target
value `c : ℂ`, there exists a complex polynomial `P : ℂ[X]` satisfying `‖P.eval w‖ ≤ ε` for all
`w ∈ E` and `P.eval z = c`. -/
theorem exists_polynomial_norm_le_and_eval_eq {E : Set ℂ} (hE : IsBounded E)
    {z : ℂ} (hz : z ∉ TauCeti.filledHull (closure E)) {ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    ∃ P : ℂ[X], (∀ w ∈ E, ‖P.eval w‖ ≤ ε) ∧ P.eval z = c := by
  classical
  by_cases hc : c = 0
  · subst hc
    refine ⟨0, fun w _ ↦ ?_, by simp⟩
    simpa using hε.le
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hK : IsCompact (closure E) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hE.closure
    obtain ⟨Q, hQ_small, hQ_large⟩ :=
      PaperLib.Complex.exists_polynomial_small_on_compact_large_at_point
        hK hz (div_pos hε hc_pos) 1
    have hQz_ne : Q.eval z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hQ_large
      linarith
    refine ⟨Polynomial.C (c / Q.eval z) * Q, fun w hw ↦ ?_, ?_⟩
    · have hQw : ‖Q.eval w‖ < ε / ‖c‖ := hQ_small w (subset_closure hw)
      have hdiv_le : ‖c‖ / ‖Q.eval z‖ ≤ ‖c‖ :=
        div_le_self hc_pos.le hQ_large.le
      calc
        ‖(Polynomial.C (c / Q.eval z) * Q).eval w‖
          = (‖c‖ / ‖Q.eval z‖) * ‖Q.eval w‖ := by
            simp [Polynomial.eval_mul, Polynomial.eval_C]
        _ ≤ ‖c‖ * (ε / ‖c‖) := by
            gcongr
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'
    · simp [Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ c hQz_ne]

/-- **Unbounded ill-posedness of analytic continuation (entire growth)**: for any bounded set
`E ⊆ ℂ`, any `z ∉ TauCeti.filledHull (closure E)`, any `ε > 0`, and any `M : ℝ`, there exists an
entire function `f : ℂ → ℂ` with `‖f w‖ ≤ ε` on `E` and `M < ‖f z‖`. -/
theorem exists_entire_norm_le_and_gt {E : Set ℂ} (hE : IsBounded E)
    {z : ℂ} (hz : z ∉ TauCeti.filledHull (closure E)) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Set.univ ∧ (∀ w ∈ E, ‖f w‖ ≤ ε) ∧ M < ‖f z‖ := by
  let c : ℂ := ((max M 0 + 1 : ℝ) : ℂ)
  obtain ⟨P, hP_small, hP_eval⟩ := exists_polynomial_norm_le_and_eval_eq hE hz hε c
  refine ⟨fun w ↦ P.eval w, fun w _ ↦ AnalyticOnNhd.eval_polynomial P w trivial, hP_small, ?_⟩
  change M < ‖P.eval z‖
  rw [hP_eval]
  have hpos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  linarith [le_max_left M 0]

end IllPosedness

/-! ### Three-Circles Chain Propagation and Nonempty-Interior Continua -/

section ChainPropagation

/-- **Hadamard three-circles chain propagation**: on an open connected domain `Ω ⊆ ℂ`, a uniform
bound `‖f w‖ ≤ 1` on `Ω` together with `‖f w‖ ≤ ε` on a closed ball `closedBall w₀ r₀ ⊆ Ω`
(`r₀ > 0`) implies `‖f z‖ ≤ ε ^ α` at any `z ∈ Ω` for an exponent `α ∈ (0, 1)` depending only on
`Ω`, `w₀`, `r₀`, and `z`. -/
theorem exists_exponent_of_ball_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {w₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall w₀ r₀ ⊆ Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ closedBall w₀ r₀, ‖f w‖ ≤ ε) →
      ‖f z‖ ≤ ε ^ α := by
  let S' : Set ℂ := {y ∈ Ω | ∃ ρ > 0, closedBall y ρ ⊆ Ω ∧
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ closedBall w₀ r₀, ‖f w‖ ≤ ε) →
      ∀ w ∈ closedBall y ρ, ‖f w‖ ≤ ε ^ α}
  have hw₀S : w₀ ∈ S' := by
    refine ⟨hball (mem_closedBall_self hr₀.le), r₀, hr₀, hball, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun f _ hf1 ε hε hfε w hw ↦ ?_⟩
    exact rpow_le_of_le_one_and_rpow (β := 1) hε (by norm_num) (by norm_num)
      (hf1 w (hball hw)) (fun _ ↦ by simpa using hfε w hw)
  have hS_open : IsOpen S' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨_, ρ, hρ_pos, hρ_sub, α, hα, hy_bound⟩
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ_pos))) ?_
    intro y' hy'
    have hsub : closedBall y' (ρ / 2) ⊆ closedBall y ρ := fun w hw ↦ by
      rw [mem_closedBall] at hw ⊢
      rw [mem_ball] at hy'
      linarith [dist_triangle w y' y]
    exact ⟨hρ_sub (hsub (mem_closedBall_self (half_pos hρ_pos).le)),
      ρ / 2, half_pos hρ_pos, hsub.trans hρ_sub, α, hα,
      fun f hf_diff hf1 ε hε hfε w hw ↦ hy_bound f hf_diff hf1 ε hε hfε w (hsub hw)⟩
  have hS_rel_closed : Ω ∩ closure S' ⊆ S' := by
    rintro ζ ⟨hζΩ, hζcl⟩
    obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ ζ hζΩ
    let R : ℝ := R₀ / 2
    have hR_pos : 0 < R := half_pos hR₀_pos
    have hR_sub : closedBall ζ R ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
    obtain ⟨y, hyS, hy_ball⟩ :=
      Metric.mem_closure_iff.mp hζcl (R / 4) (by positivity)
    rw [dist_comm] at hy_ball
    obtain ⟨_, ρ, hρ_pos, hρ_sub, β, hβ, hy_bound⟩ := hyS
    let r₁ : ℝ := min ρ (R / 4)
    let r₂ : ℝ := 3 * R / 4
    have hr₁_pos : 0 < r₁ := lt_min hρ_pos (by positivity)
    have hr₁_le_ρ : r₁ ≤ ρ := min_le_left _ _
    have hr₁_le_R4 : r₁ ≤ R / 4 := min_le_right _ _
    have hr₁_lt_R2 : r₁ < R / 2 := lt_of_le_of_lt hr₁_le_R4 (by linarith)
    have hR2_lt_r₂ : R / 2 < r₂ := by dsimp [r₂]; linarith
    have hr₁_lt_r₂ : r₁ < r₂ := hr₁_lt_R2.trans hR2_lt_r₂
    have hr₂_sub : closedBall y r₂ ⊆ closedBall ζ R := fun u hu ↦ by
      rw [mem_closedBall] at hu ⊢
      dsimp [r₂] at hu
      linarith [dist_triangle u y ζ]
    let θ₀ : ℝ := annulusExponent r₁ r₂ (R / 2)
    have hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1 := annulusExponent_mem_Ioo hr₁_pos ⟨hr₁_lt_R2, hR2_lt_r₂⟩
    let α : ℝ := β * (1 - θ₀)
    have hα_pos : 0 < α := mul_pos hβ.1 (sub_pos.mpr hθ₀.2)
    have hα_lt_β : α < β := mul_lt_of_lt_one_right hβ.1 (sub_lt_self 1 hθ₀.1)
    have hα_lt_one : α < 1 := hα_lt_β.trans hβ.2
    have hR4_sub : closedBall ζ (R / 4) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith)).trans hR_sub
    refine ⟨hζΩ, R / 4, by positivity, hR4_sub, α, ⟨hα_pos, hα_lt_one⟩,
      fun f hf_diff hf1 ε hε hfε w hw ↦ ?_⟩
    refine rpow_le_of_le_one_and_rpow hε hα_pos.le le_rfl (hf1 w (hR4_sub hw)) ?_
    intro hε_le
    have hwy_lt : ‖w - y‖ < R / 2 := by
      rw [← dist_eq_norm]
      rw [mem_closedBall] at hw
      linarith [dist_triangle w ζ y, dist_comm ζ y ▸ hy_ball]
    by_cases hwy_le : ‖w - y‖ ≤ r₁
    · have hβ_le := hy_bound f hf_diff hf1 ε hε hfε w
        (mem_closedBall.mpr ((dist_eq_norm w y).symm ▸ hwy_le.trans hr₁_le_ρ))
      exact hβ_le.trans (Real.rpow_le_rpow_of_exponent_ge hε hε_le hα_lt_β.le)
    · push Not at hwy_le
      have hc_sub : closedAnnulusAt y r₁ r₂ ⊆ Ω := fun u hu ↦
        hR_sub (hr₂_sub (mem_closedBall.mpr
          ((dist_eq_norm u y).symm ▸ (mem_closedAnnulusAt.mp hu).2)))
      have ho_sub : openAnnulusAt y r₁ r₂ ⊆ Ω :=
        (openAnnulusAt_subset_closedAnnulusAt y r₁ r₂).trans hc_sub
      have hw_ann : w ∈ closedAnnulusAt y r₁ r₂ :=
        mem_closedAnnulusAt.mpr ⟨hwy_le.le, hwy_lt.le.trans hR2_lt_r₂.le⟩
      have hinner : ∀ u ∈ sphere y r₁, ‖f u‖ ≤ ε ^ β := fun u hu ↦
        hy_bound f hf_diff hf1 ε hε hfε u
          (closedBall_subset_closedBall hr₁_le_ρ (sphere_subset_closedBall hu))
      have houter : ∀ u ∈ sphere y r₂, ‖f u‖ ≤ 1 := fun u hu ↦
        hf1 u (hc_sub (sphere_subset_closedAnnulusAt ⟨hr₁_lt_r₂.le, le_rfl⟩ hu))
      have htc := norm_le_rpow_annulusExponent hr₁_pos hr₁_lt_r₂
        (hf_diff.continuousOn.mono hc_sub) (hf_diff.mono ho_sub) hinner houter hw_ann
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul hε.le] at htc
      have hθ_le : annulusExponent r₁ r₂ ‖w - y‖ ≤ θ₀ := by
        dsimp [θ₀]
        rw [annulusExponent_def, annulusExponent_def]
        have hden : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁_pos).mpr hr₁_lt_r₂)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (hr₁_pos.trans hwy_le) hr₁_pos)
            (div_le_div_of_nonneg_right hwy_lt.le hr₁_pos.le)) hden.le
      have hexp_ge : α ≤ β * (1 - annulusExponent r₁ r₂ ‖w - y‖) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hθ_le 1) hβ.1.le
      exact htc.trans (Real.rpow_le_rpow_of_exponent_ge hε hε_le hexp_ge)
  have hΩ_sub : Ω ⊆ S' := by
    refine hΩ_conn.isPreconnected.subset_left_of_subset_union hS_open isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun y hyS hyc ↦ hyc (subset_closure hyS)) (fun y hyΩ ↦ ?_)
      ⟨w₀, hball (mem_closedBall_self hr₀.le), hw₀S⟩
    by_cases hycl : y ∈ closure S'
    · exact Or.inl (hS_rel_closed ⟨hyΩ, hycl⟩)
    · exact Or.inr hycl
  obtain ⟨_, ρ, hρ_pos, _, α, hα, hz_bound⟩ := hΩ_sub hz
  exact ⟨α, hα, fun f hf_diff hf1 ε hε hfε ↦
    hz_bound f hf_diff hf1 ε hε hfε z (mem_closedBall_self hρ_pos.le)⟩

/-- **Conditional stability from a nonempty-interior continuum**: if `Ω ⊆ ℂ` is open and
connected, `E ⊆ closure Ω` has nonempty interior, and `z ∈ Ω`, then there exists `α ∈ (0, 1)`
such that every holomorphic `f` on `Ω` bounded by `1` on `Ω` and `ε > 0` on `E` satisfies
`‖f z‖ ≤ ε ^ α`. -/
theorem exists_exponent_of_nonempty_interior {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hE : E ⊆ closure Ω) (hE_int : (interior E).Nonempty)
    {z : ℂ} (hz : z ∈ Ω) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) →
      ‖f z‖ ≤ ε ^ α := by
  obtain ⟨x, hx_int⟩ := hE_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  obtain ⟨w₀, hw₀_Ω, hw₀_ball⟩ :=
    Metric.mem_closure_iff.mp (hE (interior_subset hx_int)) r hr_pos
  rw [dist_comm] at hw₀_ball
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_ball.inter hΩ) w₀ ⟨hw₀_ball, hw₀_Ω⟩
  let r₀ : ℝ := r₁ / 2
  have hcl_sub : closedBall w₀ r₀ ⊆ ball x r ∩ Ω :=
    (closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  obtain ⟨α, hα, hbound⟩ := exists_exponent_of_ball_subset hΩ hΩ_conn (half_pos hr₁_pos)
    (hcl_sub.trans inter_subset_right) hz
  exact ⟨α, hα, fun f hf_diff hf1 ε hε hfε ↦ hbound f hf_diff hf1 ε hε
    (fun w hw ↦ hfε w (interior_subset (hr_sub (hcl_sub hw).1)))⟩

end ChainPropagation

/-! ### Explicit Holomorphic Logarithmic Barriers on One-Sided Collars and Regular Curves -/

section CollarBarrier

/-- A pair `(Ω, E)` of subsets of `ℂ` admits a one-sided continuous-graph collar
`HasOneSidedC1Collar Ω E` if in some rotated and translated coordinate frame `p + u * (x + I * y)`
(`‖u‖ = 1`), the graph `x ↦ p + u * (x + I * ψ x)` (`|x| ≤ δ`, `ψ 0 = 0`, `|ψ x| ≤ δ / 8`)
lies in `E`, while the open one-sided region `{(x, y) | x ∈ (-δ, δ), ψ x < y < δ}` lies in `Ω`.
-/
@[expose] def HasOneSidedC1Collar (Ω E : Set ℂ) : Prop :=
  ∃ (p u : ℂ) (δ : ℝ) (ψ : ℝ → ℝ),
    ‖u‖ = 1 ∧ 0 < δ ∧ ContinuousOn ψ (Icc (-δ) δ) ∧ ψ 0 = 0 ∧
      (∀ x ∈ Icc (-δ) δ, |ψ x| ≤ δ / 8) ∧
      (∀ x ∈ Icc (-δ) δ, p + u * ((x : ℂ) + I * (ψ x : ℂ)) ∈ E) ∧
      (∀ x y : ℝ, x ∈ Ioo (-δ) δ → ψ x < y → y < δ →
        p + u * ((x : ℂ) + I * (y : ℂ)) ∈ Ω)

/-- Definitional formula for `Complex.HasOneSidedC1Collar`. -/
theorem hasOneSidedC1Collar_def (Ω E : Set ℂ) :
    HasOneSidedC1Collar Ω E =
      ∃ (p u : ℂ) (δ : ℝ) (ψ : ℝ → ℝ),
        ‖u‖ = 1 ∧ 0 < δ ∧ ContinuousOn ψ (Icc (-δ) δ) ∧ ψ 0 = 0 ∧
          (∀ x ∈ Icc (-δ) δ, |ψ x| ≤ δ / 8) ∧
          (∀ x ∈ Icc (-δ) δ, p + u * ((x : ℂ) + I * (ψ x : ℂ)) ∈ E) ∧
          (∀ x y : ℝ, x ∈ Ioo (-δ) δ → ψ x < y → y < δ →
            p + u * ((x : ℂ) + I * (y : ℂ)) ∈ Ω) := rfl

/-- `HasOneSidedC1Collar` is monotone in both the open domain `Ω` and the data set `E`. -/
theorem HasOneSidedC1Collar.mono {Ω₁ Ω₂ E₁ E₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂) (hE : E₁ ⊆ E₂)
    (h : HasOneSidedC1Collar Ω₁ E₁) : HasOneSidedC1Collar Ω₂ E₂ := by
  obtain ⟨p, u, δ, ψ, hu, hδ, hψc, hψ0, hψb, hE₁, hΩ₁⟩ := h
  exact ⟨p, u, δ, ψ, hu, hδ, hψc, hψ0, hψb, fun x hx ↦ hE (hE₁ x hx),
    fun x y hx hxy hy ↦ hΩ (hΩ₁ x y hx hxy hy)⟩

private lemma hasOneSidedC1Collar_inter_of_c1_arc {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 1 γ (Ioo a b))
    (hderiv : deriv γ t₀ ≠ 0) (hγE : γ '' Ioo a b ⊆ E) (hγΩ : γ t₀ ∈ Ω) :
    HasOneSidedC1Collar Ω (E ∩ Ω) := by
  let p : ℂ := γ t₀
  let v : ℂ := deriv γ t₀
  let u : ℂ := v / (‖v‖ : ℂ)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hderiv
  have hu_norm : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, hv_pos.ne']
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm ▸ zero_lt_one)
  have hγ_c1 : ContDiffAt ℝ 1 γ t₀ := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht₀)
  have hγ_sderiv : HasStrictDerivAt γ v t₀ := hγ_c1.hasStrictDerivAt_deriv one_ne_zero
  let φ : ℝ → ℝ := fun t ↦ ((γ t - p) / u).re
  let η : ℝ → ℝ := fun t ↦ ((γ t - p) / u).im
  have hdiv_sderiv : HasStrictDerivAt (fun t ↦ (γ t - p) / u) (u⁻¹ * v) t₀ := by
    have hsmul := (hγ_sderiv.sub_const p).const_smul u⁻¹
    simpa [div_eq_inv_mul] using! hsmul
  have huv : u⁻¹ * v = (‖v‖ : ℂ) := by
    dsimp [u]
    rw [← div_eq_inv_mul, div_div_eq_mul_div, mul_div_cancel_left₀ _ hderiv]
  rw [huv] at hdiv_sderiv
  have hφ_sderiv : HasStrictDerivAt φ ‖v‖ t₀ := by
    simpa [φ] using! Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hdiv_sderiv
  have hη_sderiv : HasStrictDerivAt η 0 t₀ := by
    simpa [η] using! Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hdiv_sderiv
  have hφ_eq : HasStrictFDerivAt φ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ‖v‖ hv_pos.ne') : ℝ →L[ℝ] ℝ) t₀ :=
    hφ_sderiv.hasStrictFDerivAt_equiv hv_pos.ne'
  let H := hφ_eq.toOpenPartialHomeomorph φ
  let τ : ℝ → ℝ := H.symm
  have hφ_t₀ : φ t₀ = 0 := by simp [φ, p]
  have hη_t₀ : η t₀ = 0 := by simp [η, p]
  have h0_target : (0 : ℝ) ∈ H.target :=
    hφ_t₀ ▸ HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target hφ_eq
  have hτ_sderiv : HasStrictDerivAt τ ‖v‖⁻¹ 0 := by
    have hloc := hφ_sderiv.to_localInverse hv_pos.ne'
    rw [hφ_t₀] at hloc
    simpa only [τ, H, HasStrictDerivAt.localInverse] using! hloc
  have hτ0 : τ 0 = t₀ := by
    have hloc := HasStrictFDerivAt.localInverse_apply_image hφ_eq
    rw [hφ_t₀] at hloc
    simpa only [τ, H, HasStrictFDerivAt.localInverse] using hloc
  let ψ : ℝ → ℝ := fun x ↦ η (τ x)
  have hψ_sderiv : HasStrictDerivAt ψ 0 0 := by
    have hη_at_τ0 : HasStrictDerivAt η 0 (τ 0) := hτ0.symm ▸ hη_sderiv
    simpa [ψ] using! hη_at_τ0.comp 0 hτ_sderiv
  have hψ0 : ψ 0 = 0 := by simp [ψ, hτ0, hη_t₀]
  have hψ_bound : ∀ᶠ x in 𝓝 (0 : ℝ), |ψ x| ≤ (1 / 8 : ℝ) * |x| := by
    have ho := hψ_sderiv.hasDerivAt.isLittleO
    have hev := ho.bound (by norm_num : (0 : ℝ) < 1 / 8)
    refine hev.mono fun x hx ↦ ?_
    simpa [hψ0, Real.norm_eq_abs] using hx
  have hτ_target : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ H.target := H.open_target.mem_nhds h0_target
  have hτ_Ioo : ∀ᶠ x in 𝓝 (0 : ℝ), τ x ∈ Ioo a b :=
    hτ_sderiv.hasDerivAt.continuousAt.eventually_mem (hτ0 ▸ isOpen_Ioo.mem_nhds ht₀)
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ p hγΩ
  have hev_all : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ H.target ∧ τ x ∈ Ioo a b ∧ |ψ x| ≤ (1 / 8 : ℝ) * |x| :=
    hτ_target.and (hτ_Ioo.and hψ_bound)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev_all
  let δ : ℝ := min δ₁ (R / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hIcc_sub : Icc (-δ) δ ⊆ closedBall (0 : ℝ) δ₁ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans (min_le_left _ _)
  have hτ_cont : ContinuousOn τ (Icc (-δ) δ) :=
    H.continuousOn_symm.mono (fun x hx ↦ (hδ₁_prop (hIcc_sub hx)).1)
  have hτ_maps : MapsTo τ (Icc (-δ) δ) (Ioo a b) := fun x hx ↦ (hδ₁_prop (hIcc_sub hx)).2.1
  have hγ_cont : ContinuousOn γ (Ioo a b) := hγ.continuousOn
  have hη_cont : ContinuousOn η (Ioo a b) :=
    Complex.continuous_im.comp_continuousOn
      (((hγ_cont.sub continuousOn_const).div_const u))
  have hψ_cont : ContinuousOn ψ (Icc (-δ) δ) := hη_cont.comp hτ_cont hτ_maps
  refine ⟨p, u, δ, ψ, hu_norm, hδ_pos, hψ_cont, hψ0, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x y hx hxy hy ↦ ?_⟩
  · have hx_b := (hδ₁_prop (hIcc_sub hx)).2.2
    have hax : |x| ≤ δ := abs_le.mpr hx
    linarith
  · have hprop := hδ₁_prop (hIcc_sub hx)
    have hright : φ (τ x) = x := H.right_inv hprop.1
    have heq : p + u * ((x : ℂ) + I * (ψ x : ℂ)) = γ (τ x) := by
      have hreim : ((γ (τ x) - p) / u) = (x : ℂ) + I * (ψ x : ℂ) := by
        apply Complex.ext
        · simp [φ, hright]
        · simp [ψ, η]
      rw [← hreim, mul_div_cancel₀ _ hu_ne, add_sub_cancel]
    rw [heq]
    have hdist : dist (γ (τ x)) p < R := by
      rw [← heq, dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm, one_mul]
      have hψ_le : |ψ x| ≤ δ / 8 := by
        have hax : |x| ≤ δ := abs_le.mpr hx
        linarith [hprop.2.2]
      have hax : |x| ≤ δ := abs_le.mpr hx
      have hnorm : ‖(x : ℂ) + I * (ψ x : ℂ)‖ ≤ |x| + |ψ x| := by
        calc
          ‖(x : ℂ) + I * (ψ x : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖I * (ψ x : ℂ)‖ := norm_add_le _ _
          _ = |x| + |ψ x| := by simp [Complex.norm_real, Real.norm_eq_abs]
      have hδ_le : δ ≤ R / 4 := min_le_right _ _
      linarith
    exact ⟨hγE ⟨τ x, hprop.2.1, rfl⟩, hR_sub hdist⟩
  · have hψ_le : |ψ x| ≤ δ / 8 := by
      have hx_Icc : x ∈ Icc (-δ) δ := Ioo_subset_Icc_self hx
      have hax : |x| ≤ δ := abs_le.mpr hx_Icc
      linarith [(hδ₁_prop (hIcc_sub hx_Icc)).2.2]
    have hay : |y| < δ := abs_lt.mpr ⟨by linarith [abs_le.mp hψ_le], hy⟩
    have hax : |x| < δ := abs_lt.mpr hx
    have hdist : dist (p + u * ((x : ℂ) + I * (y : ℂ))) p < R := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm, one_mul]
      have hnorm : ‖(x : ℂ) + I * (y : ℂ)‖ ≤ |x| + |y| := by
        calc
          ‖(x : ℂ) + I * (y : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖I * (y : ℂ)‖ := norm_add_le _ _
          _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      have hδ_le : δ ≤ R / 4 := min_le_right _ _
      linarith
    exact hR_sub hdist

/-- Every $C^1$ arc `γ : (a, b) → ℂ` in `E` passing through an interior point `γ t₀ ∈ Ω` at a
regular parameter `deriv γ t₀ ≠ 0` induces a one-sided collar `HasOneSidedC1Collar Ω E`. -/
theorem hasOneSidedC1Collar_of_c1_arc_subset_open {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 1 γ (Ioo a b))
    (hderiv : deriv γ t₀ ≠ 0) (hγE : γ '' Ioo a b ⊆ E) (hγΩ : γ t₀ ∈ Ω) :
    HasOneSidedC1Collar Ω E :=
  (hasOneSidedC1Collar_inter_of_c1_arc hΩ ht₀ hγ hderiv hγE hγΩ).mono Subset.rfl inter_subset_left

private noncomputable def collarDomain (δ : ℝ) (ψ : ℝ → ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ioo (-δ) δ ∧ ψ w.re < w.im ∧ w.im < δ ∧ ‖w + I * (δ / 4)‖ < 3 * δ / 4}

private noncomputable def collarBarrier (δ : ℝ) (w : ℂ) : ℂ :=
  ((Real.log (3 * δ / 4) : ℂ) - Complex.log (-I * (w + I * (δ / 4)))) / (Real.log 6 : ℂ)

private lemma isOpen_collarDomain {δ : ℝ} {ψ : ℝ → ℝ}
    (hψc : ContinuousOn ψ (Icc (-δ) δ)) : IsOpen (collarDomain δ ψ) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have h1 : {u : ℂ | u.re ∈ Ioo (-δ) δ} ∈ 𝓝 w :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw.1
  have h3 : {u : ℂ | u.im < δ} ∈ 𝓝 w :=
    (isOpen_Iio.preimage Complex.continuous_im).mem_nhds hw.2.2.1
  have h4 : {u : ℂ | ‖u + I * (δ / 4)‖ < 3 * δ / 4} ∈ 𝓝 w :=
    ((isOpen_Iio.preimage (continuous_id.add continuous_const).norm)).mem_nhds hw.2.2.2
  have hψ_at : ContinuousAt ψ w.re :=
    hψc.continuousAt (mem_nhds_iff.mpr ⟨Ioo (-δ) δ, Ioo_subset_Icc_self, isOpen_Ioo, hw.1⟩)
  have hdiff_at : ContinuousAt (fun u : ℂ ↦ u.im - ψ u.re) w :=
    Complex.continuous_im.continuousAt.sub (hψ_at.comp Complex.continuous_re.continuousAt)
  have h2 : {u : ℂ | ψ u.re < u.im} ∈ 𝓝 w := by
    have hlt : 0 < w.im - ψ w.re := sub_pos.mpr hw.2.1
    exact (hdiff_at.eventually (isOpen_Ioi.mem_nhds hlt)).mono fun u hu ↦ sub_pos.mp hu
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
    fun u ⟨hu1, hu2, hu3, hu4⟩ ↦ ⟨hu1, hu2, hu3, hu4⟩

private lemma closure_collarDomain_props {δ : ℝ} (hδ : 0 < δ) {ψ : ℝ → ℝ}
    (hψc : ContinuousOn ψ (Icc (-δ) δ)) (hψb : ∀ x ∈ Icc (-δ) δ, |ψ x| ≤ δ / 8)
    {w : ℂ} (hw : w ∈ closure (collarDomain δ ψ)) :
    ‖w + I * (δ / 4)‖ ≤ 3 * δ / 4 ∧ w.re ∈ Ioo (-δ) δ ∧ ψ w.re ≤ w.im ∧ w.im < δ ∧
      δ / 8 ≤ (-I * (w + I * (δ / 4))).re := by
  have hcl_ball : ‖w + I * (δ / 4)‖ ≤ 3 * δ / 4 := by
    have hsub : collarDomain δ ψ ⊆ {u : ℂ | ‖u + I * (δ / 4)‖ ≤ 3 * δ / 4} :=
      fun u hu ↦ hu.2.2.2.le
    have hclosed : IsClosed {u : ℂ | ‖u + I * (δ / 4)‖ ≤ 3 * δ / 4} :=
      isClosed_le (continuous_id.add continuous_const).norm continuous_const
    exact closure_minimal hsub hclosed hw
  have hre_abs : |w.re| ≤ 3 * δ / 4 := by
    have h1 : |(w + I * (δ / 4)).re| ≤ ‖w + I * (δ / 4)‖ := Complex.abs_re_le_norm _
    have h2 : (w + I * (δ / 4)).re = w.re := by simp
    rw [h2] at h1
    linarith
  have hw_re : w.re ∈ Ioo (-δ) δ := by
    have h := abs_le.mp hre_abs
    exact ⟨by linarith, by linarith⟩
  have hw_im_lt : w.im < δ := by
    have h1 : (w + I * (δ / 4)).im ≤ |(w + I * (δ / 4)).im| := le_abs_self _
    have h2 : |(w + I * (δ / 4)).im| ≤ ‖w + I * (δ / 4)‖ := Complex.abs_im_le_norm _
    have h3 : (w + I * (δ / 4)).im = w.im + δ / 4 := by simp
    linarith
  have hw_im_ge : ψ w.re ≤ w.im := by
    have hψ_at : ContinuousAt ψ w.re :=
      hψc.continuousAt (mem_nhds_iff.mpr ⟨Ioo (-δ) δ, Ioo_subset_Icc_self, isOpen_Ioo, hw_re⟩)
    have hdiff_at : ContinuousAt (fun u : ℂ ↦ u.im - ψ u.re) w :=
      Complex.continuous_im.continuousAt.sub (hψ_at.comp Complex.continuous_re.continuousAt)
    have hne : (𝓝[collarDomain δ ψ] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
    have htend : Tendsto (fun u : ℂ ↦ u.im - ψ u.re) (𝓝[collarDomain δ ψ] w)
        (𝓝 (w.im - ψ w.re)) :=
      hdiff_at.continuousWithinAt.tendsto
    have hnonneg : ∀ᶠ u in 𝓝[collarDomain δ ψ] w, 0 ≤ u.im - ψ u.re :=
      eventually_nhdsWithin_of_forall fun u hu ↦ sub_nonneg.mpr hu.2.1.le
    exact sub_nonneg.mp (ge_of_tendsto htend hnonneg)
  have hre_slit : δ / 8 ≤ (-I * (w + I * (δ / 4))).re := by
    have hre_eq : (-I * (w + I * (δ / 4))).re = w.im + δ / 4 := by simp
    have hψ_le : |ψ w.re| ≤ δ / 8 := hψb w.re (Ioo_subset_Icc_self hw_re)
    linarith [neg_abs_le (ψ w.re)]
  exact ⟨hcl_ball, hw_re, hw_im_ge, hw_im_lt, hre_slit⟩

private lemma collarBarrier_diffContOnCl_and_bounds {δ : ℝ} (hδ : 0 < δ) {ψ : ℝ → ℝ}
    (hψc : ContinuousOn ψ (Icc (-δ) δ)) (hψb : ∀ x ∈ Icc (-δ) δ, |ψ x| ≤ δ / 8) :
    DiffContOnCl ℂ (collarBarrier δ) (collarDomain δ ψ) ∧
      ∀ w ∈ closure (collarDomain δ ψ),
        0 ≤ (collarBarrier δ w).re ∧ (collarBarrier δ w).re ≤ 1 ∧
        (‖w + I * (δ / 4)‖ = 3 * δ / 4 → (collarBarrier δ w).re = 0) := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hslit : ∀ w ∈ closure (collarDomain δ ψ), -I * (w + I * (δ / 4)) ∈ slitPlane := by
    intro w hw
    have hre := (closure_collarDomain_props hδ hψc hψb hw).2.2.2.2
    exact Or.inl (by linarith)
  have hlin_diff : Differentiable ℂ (fun w : ℂ ↦ -I * (w + I * (δ / 4))) :=
    ((differentiable_id : Differentiable ℂ id).add (differentiable_const _)).const_mul (-I)
  have hdiff : DifferentiableOn ℂ (collarBarrier δ) (collarDomain δ ψ) := by
    intro w hw
    have hs : -I * (w + I * (δ / 4)) ∈ slitPlane := hslit w (subset_closure hw)
    have h1 := ((hlin_diff w).clog hs).const_sub (Real.log (3 * δ / 4) : ℂ)
    exact (h1.div_const (Real.log 6 : ℂ)).differentiableWithinAt
  have hcont : ContinuousOn (collarBarrier δ) (closure (collarDomain δ ψ)) := by
    intro w hw
    have hs : -I * (w + I * (δ / 4)) ∈ slitPlane := hslit w hw
    have h1 := ((hlin_diff w).clog hs).const_sub (Real.log (3 * δ / 4) : ℂ)
    exact (h1.div_const (Real.log 6 : ℂ)).continuousAt.continuousWithinAt
  refine ⟨⟨hdiff, hcont⟩, fun w hw ↦ ?_⟩
  have hprops := closure_collarDomain_props hδ hψc hψb hw
  have hnorm_ge : δ / 8 ≤ ‖w + I * (δ / 4)‖ := by
    have h1 : (-I * (w + I * (δ / 4))).re ≤ ‖-I * (w + I * (δ / 4))‖ :=
      re_le_norm _
    have h2 : ‖-I * (w + I * (δ / 4))‖ = ‖w + I * (δ / 4)‖ := by simp
    linarith [hprops.2.2.2.2]
  have hnorm_pos : 0 < ‖w + I * (δ / 4)‖ := by linarith
  have hnorm_eq : ‖-I * (w + I * (δ / 4))‖ = ‖w + I * (δ / 4)‖ := by simp
  have hre_eq : (collarBarrier δ w).re =
      (Real.log (3 * δ / 4) - Real.log ‖w + I * (δ / 4)‖) / Real.log 6 := by
    simp only [collarBarrier]
    rw [div_ofReal_re, sub_re, ofReal_re, Complex.log_re, hnorm_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hnorm_pos hprops.1)) hlog6.le
  · rw [hre_eq, div_le_one hlog6]
    have h6 : Real.log (3 * δ / 4) - Real.log (δ / 8) = Real.log 6 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    linarith [Real.log_le_log (by positivity : 0 < δ / 8) hnorm_ge]
  · intro heq
    rw [hre_eq, heq, sub_self, zero_div]

/-- **Two-constants barrier estimate on a one-sided collar**: if `(Ω, E)` admits a one-sided
collar `HasOneSidedC1Collar Ω E`, then there exist `w₀ ∈ Ω`, `r₀ > 0` with `closedBall w₀ r₀ ⊆ Ω`,
and an explicit exponent `α ∈ (0, 1)` such that every `f : ℂ → ℂ` holomorphic on `Ω` and
continuous on `Ω ∪ E` with `‖f‖ ≤ 1` on `Ω` and `‖f‖ ≤ ε` on `E` (`ε > 0`) satisfies
`‖f w‖ ≤ ε ^ α` for all `w ∈ closedBall w₀ r₀`. -/
theorem exists_ball_exponent_of_hasOneSidedC1Collar {Ω E : Set ℂ}
    (hcollar : HasOneSidedC1Collar Ω E) :
    ∃ (w₀ : ℂ) (r₀ : ℝ), 0 < r₀ ∧ closedBall w₀ r₀ ⊆ Ω ∧
      ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
        ContinuousOn f (Ω ∪ E) → (∀ w ∈ Ω, ‖f w‖ ≤ 1) →
        ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) →
        ∀ w ∈ closedBall w₀ r₀, ‖f w‖ ≤ ε ^ α := by
  obtain ⟨p, u, δ, ψ, hu, hδ, hψc, hψ0, hψb, hE_sub, hΩ_sub⟩ := hcollar
  let D₀ : Set ℂ := collarDomain δ ψ
  let T : ℂ → ℂ := fun w ↦ p + u * w
  let w₁ : ℂ := I * (δ / 4)
  let w₀ : ℂ := T w₁
  let r₀ : ℝ := δ / 16
  let α : ℝ := Real.log (4 / 3) / Real.log 6
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) hlog6
  have hα_lt : α < 1 := (div_lt_one hlog6).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hball_D₀ : ∀ w ∈ closedBall w₁ r₀, w ∈ D₀ := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    dsimp [r₀] at hw
    have hre_abs : |w.re| ≤ δ / 16 := by
      have h1 : |(w - w₁).re| ≤ ‖w - w₁‖ := Complex.abs_re_le_norm _
      have h2 : (w - w₁).re = w.re := by simp [w₁]
      rw [h2] at h1
      linarith
    have him_diff : |w.im - δ / 4| ≤ δ / 16 := by
      have h1 : |(w - w₁).im| ≤ ‖w - w₁‖ := Complex.abs_im_le_norm _
      have h2 : (w - w₁).im = w.im - δ / 4 := by simp [w₁]
      rw [h2] at h1
      linarith
    have hre_Ioo : w.re ∈ Ioo (-δ) δ := by
      have h := abs_le.mp hre_abs
      exact ⟨by linarith, by linarith⟩
    have him_bounds := abs_le.mp him_diff
    have hψ_le : |ψ w.re| ≤ δ / 8 := hψb w.re (Ioo_subset_Icc_self hre_Ioo)
    have him_gt : ψ w.re < w.im := by linarith [(abs_le.mp hψ_le).2]
    have him_lt : w.im < δ := by linarith
    have hball_big : ‖w + I * (δ / 4)‖ < 3 * δ / 4 := by
      have hsplit : w + I * (δ / 4) = (w - w₁) + I * ((δ / 2 : ℝ) : ℂ) := by
        dsimp [w₁]
        push_cast
        ring
      have hnorm_half : ‖I * ((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      calc
        ‖w + I * (δ / 4)‖ ≤ ‖w - w₁‖ + ‖I * ((δ / 2 : ℝ) : ℂ)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
        _ ≤ δ / 16 + δ / 2 := by rw [hnorm_half]; linarith
        _ < 3 * δ / 4 := by linarith
    exact ⟨hre_Ioo, him_gt, him_lt, hball_big⟩
  have hT_sub_Ω : MapsTo T D₀ Ω := fun w hw ↦ by
    have heq : T w = p + u * ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [T, mul_comm I, Complex.re_add_im]
    rw [heq]
    exact hΩ_sub w.re w.im hw.1 hw.2.1 hw.2.2.1
  have hT_cl_sub : MapsTo T (closure D₀) (Ω ∪ E) := fun w hw ↦ by
    have hprops := closure_collarDomain_props hδ hψc hψb hw
    have heq : T w = p + u * ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [T, mul_comm I, Complex.re_add_im]
    rcases hprops.2.2.1.eq_or_lt with hEq | hLt
    · refine Or.inr ?_
      rw [heq, ← hEq]
      exact hE_sub w.re (Ioo_subset_Icc_self hprops.2.1)
    · refine Or.inl ?_
      rw [heq]
      exact hΩ_sub w.re w.im hprops.2.1 hLt hprops.2.2.2.1
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu ▸ zero_lt_one)
  have hT_inv : ∀ ζ : ℂ, T (u⁻¹ * (ζ - p)) = ζ := fun ζ ↦ by
    simp [T, mul_inv_cancel_left₀ hu_ne]
  have hpull : ∀ {ζ : ℂ}, ζ ∈ closedBall w₀ r₀ → u⁻¹ * (ζ - p) ∈ closedBall w₁ r₀ :=
    fun {ζ} hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ ⊢
      have hsub : u⁻¹ * (ζ - p) - w₁ = u⁻¹ * (ζ - w₀) := by
        dsimp [w₀, T]
        field_simp [hu_ne]
        ring
      rw [hsub, norm_mul, norm_inv, hu, inv_one, one_mul]
      exact hζ
  have hball_Ω : closedBall w₀ r₀ ⊆ Ω := fun ζ hζ ↦
    hT_inv ζ ▸ hT_sub_Ω (hball_D₀ _ (hpull hζ))
  refine ⟨w₀, r₀, by positivity, hball_Ω, α, ⟨hα_pos, hα_lt⟩,
    fun f hf_diff hf_cont hf1 ε hε hfε ζ hζ ↦ ?_⟩
  refine rpow_le_of_le_one_and_rpow hε hα_pos.le le_rfl (hf1 ζ (hball_Ω hζ)) ?_
  intro hε_le
  have hD₀_open : IsOpen D₀ := isOpen_collarDomain hψc
  have hD₀_bdd : IsBounded D₀ :=
    (isBounded_ball (x := -(I * (δ / 4))) (r := 3 * δ / 4)).subset (fun w hw ↦ by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
      exact hw.2.2.2)
  obtain ⟨hH_dc, hH_bounds⟩ := collarBarrier_diffContOnCl_and_bounds hδ hψc hψb
  have hT_diff : Differentiable ℂ T :=
    ((differentiable_id : Differentiable ℂ id).const_mul u).const_add p
  let F : ℂ → ℂ := fun w ↦ f (T w) * exp (((-Real.log ε : ℝ) : ℂ) * collarBarrier δ w)
  have hg_dc : DiffContOnCl ℂ (fun w ↦ f (T w)) D₀ :=
    ⟨hf_diff.comp hT_diff.differentiableOn hT_sub_Ω,
      hf_cont.comp hT_diff.continuous.continuousOn hT_cl_sub⟩
  have hExp_dc : DiffContOnCl ℂ
      (fun w ↦ exp (((-Real.log ε : ℝ) : ℂ) * collarBarrier δ w)) D₀ :=
    ⟨(hH_dc.differentiableOn.const_mul _).cexp,
      (hH_dc.continuousOn.const_mul _).cexp⟩
  have hF_dc : DiffContOnCl ℂ F D₀ :=
    ⟨hg_dc.differentiableOn.mul hExp_dc.differentiableOn,
      hg_dc.continuousOn.mul hExp_dc.continuousOn⟩
  have hF_norm : ∀ w, ‖F w‖ = ‖f (T w)‖ * Real.exp (-Real.log ε * (collarBarrier δ w).re) := by
    intro w
    dsimp [F]
    rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hF_frontier : ∀ w ∈ frontier D₀, ‖F w‖ ≤ 1 := by
    intro w hw
    have hw_cl : w ∈ closure D₀ := frontier_subset_closure hw
    have hw_not : w ∉ D₀ := by
      rw [hD₀_open.frontier_eq] at hw
      exact hw.2
    have hprops := closure_collarDomain_props hδ hψc hψb hw_cl
    have hHb := hH_bounds w hw_cl
    have hneg_log_nonneg : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε_le)
    rw [hF_norm]
    have hnot_and : ¬ (ψ w.re < w.im ∧ ‖w + I * (δ / 4)‖ < 3 * δ / 4) := fun h ↦
      hw_not ⟨hprops.2.1, h.1, hprops.2.2.2.1, h.2⟩
    rcases hprops.2.2.1.eq_or_lt with hEq | hLt
    · have hfE : ‖f (T w)‖ ≤ ε := by
        have heqT : T w = p + u * ((w.re : ℂ) + I * (ψ w.re : ℂ)) := by
          dsimp [T]
          rw [mul_comm I, hEq, Complex.re_add_im]
        rw [heqT]
        exact hfε _ (hE_sub w.re (Ioo_subset_Icc_self hprops.2.1))
      have hexp_le : Real.exp (-Real.log ε * (collarBarrier δ w).re) ≤ Real.exp (-Real.log ε) :=
        Real.exp_le_exp.mpr (by nlinarith [hHb.2.1])
      have hexp_eq : Real.exp (-Real.log ε) = ε⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hε]
      calc
        ‖f (T w)‖ * Real.exp (-Real.log ε * (collarBarrier δ w).re)
          ≤ ε * ε⁻¹ := by
            gcongr
            exact hexp_le.trans_eq hexp_eq
        _ = 1 := mul_inv_cancel₀ hε.ne'
    · have hnorm_eq : ‖w + I * (δ / 4)‖ = 3 * δ / 4 := by
        have hnot_ball : ¬ (‖w + I * (δ / 4)‖ < 3 * δ / 4) := fun h ↦ hnot_and ⟨hLt, h⟩
        exact le_antisymm hprops.1 (not_lt.mp hnot_ball)
      have hH0 : (collarBarrier δ w).re = 0 := hHb.2.2 hnorm_eq
      have hfΩ : ‖f (T w)‖ ≤ 1 := by
        have heqT : T w = p + u * ((w.re : ℂ) + I * (w.im : ℂ)) := by
          simp [T, mul_comm I, Complex.re_add_im]
        rw [heqT]
        exact hf1 _ (hΩ_sub w.re w.im hprops.2.1 hLt hprops.2.2.2.1)
      rw [hH0, mul_zero, Real.exp_zero, mul_one]
      exact hfΩ
  let w : ℂ := u⁻¹ * (ζ - p)
  have hζ_eq : ζ = T w := (hT_inv ζ).symm
  have hw_ball : w ∈ closedBall w₁ r₀ := hpull hζ
  have hw_D₀ : w ∈ D₀ := hball_D₀ w hw_ball
  have hF_le : ‖F w‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hD₀_bdd hF_dc hF_frontier (subset_closure hw_D₀)
  rw [hF_norm] at hF_le
  have hpow_le : ‖f (T w)‖ ≤ ε ^ (collarBarrier δ w).re := by
    have hpos_exp : 0 < Real.exp (-Real.log ε * (collarBarrier δ w).re) := Real.exp_pos _
    have hinv_eq : (Real.exp (-Real.log ε * (collarBarrier δ w).re))⁻¹ =
        ε ^ (collarBarrier δ w).re := by
      rw [← Real.exp_neg, neg_mul, neg_neg, Real.rpow_def_of_pos hε, mul_comm]
    calc
      ‖f (T w)‖ ≤ 1 * (Real.exp (-Real.log ε * (collarBarrier δ w).re))⁻¹ :=
        (le_mul_inv_iff₀ hpos_exp).mpr hF_le
      _ = ε ^ (collarBarrier δ w).re := by rw [one_mul, hinv_eq]
  have hre_ge : α ≤ (collarBarrier δ w).re := by
    have hnorm_le : ‖w + I * (δ / 4)‖ ≤ 9 * δ / 16 := by
      rw [mem_closedBall, dist_eq_norm] at hw_ball
      dsimp [r₀] at hw_ball
      have hsplit : w + I * (δ / 4) = (w - w₁) + I * ((δ / 2 : ℝ) : ℂ) := by
        dsimp [w₁]; push_cast; ring
      have hnorm_half : ‖I * ((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      calc
        ‖w + I * (δ / 4)‖ ≤ ‖w - w₁‖ + ‖I * ((δ / 2 : ℝ) : ℂ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
        _ ≤ δ / 16 + δ / 2 := by rw [hnorm_half]; linarith
        _ = 9 * δ / 16 := by ring
    have hnorm_pos : 0 < ‖w + I * (δ / 4)‖ := by
      have hre := (closure_collarDomain_props hδ hψc hψb (subset_closure hw_D₀)).2.2.2.2
      have h1 : (-I * (w + I * (δ / 4))).re ≤ ‖-I * (w + I * (δ / 4))‖ := re_le_norm _
      have h2 : ‖-I * (w + I * (δ / 4))‖ = ‖w + I * (δ / 4)‖ := by simp
      linarith
    have hre_eq : (collarBarrier δ w).re =
        (Real.log (3 * δ / 4) - Real.log ‖w + I * (δ / 4)‖) / Real.log 6 := by
      simp only [collarBarrier]
      have hnorm_eq : ‖-I * (w + I * (δ / 4))‖ = ‖w + I * (δ / 4)‖ := by simp
      rw [div_ofReal_re, sub_re, ofReal_re, Complex.log_re, hnorm_eq]
    have h43 : Real.log (4 / 3) = Real.log (3 * δ / 4) - Real.log (9 * δ / 16) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    rw [hre_eq]
    dsimp [α]
    refine div_le_div_of_nonneg_right ?_ hlog6.le
    linarith [Real.log_le_log hnorm_pos hnorm_le]
  rw [hζ_eq]
  exact hpow_le.trans (Real.rpow_le_rpow_of_exponent_ge hε hε_le hre_ge)

/-- **Conditional stability on a one-sided collar**: if `Ω ⊆ ℂ` is open and connected,
`HasOneSidedC1Collar Ω E`, and `z ∈ Ω`, then there exists `α ∈ (0, 1)` such that every
`f : ℂ → ℂ` holomorphic on `Ω` and continuous on `Ω ∪ E` with `‖f‖ ≤ 1` on `Ω` and `‖f‖ ≤ ε`
on `E` (`ε > 0`) satisfies `‖f z‖ ≤ ε ^ α`. -/
theorem exists_exponent_of_hasOneSidedC1Collar {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hcollar : HasOneSidedC1Collar Ω E) {z : ℂ} (hz : z ∈ Ω) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      ContinuousOn f (Ω ∪ E) → (∀ w ∈ Ω, ‖f w‖ ≤ 1) →
      ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α := by
  obtain ⟨w₀, r₀, hr₀, hball, α₁, hα₁, hlocal⟩ :=
    exists_ball_exponent_of_hasOneSidedC1Collar hcollar
  obtain ⟨α₂, hα₂, hprop⟩ := exists_exponent_of_ball_subset hΩ hΩ_conn hr₀ hball hz
  have hprod_lt : α₁ * α₂ < 1 := by
    calc
      α₁ * α₂ < 1 * α₂ := mul_lt_mul_of_pos_right hα₁.2 hα₂.1
      _ = α₂ := one_mul α₂
      _ < 1 := hα₂.2
  refine ⟨α₁ * α₂, ⟨mul_pos hα₁.1 hα₂.1, hprod_lt⟩,
    fun f hf_diff hf_cont hf1 ε hε hfε ↦ ?_⟩
  have hle := hprop f hf_diff hf1 (ε ^ α₁) (Real.rpow_pos_of_pos hε α₁)
    (hlocal f hf_diff hf_cont hf1 ε hε hfε)
  rwa [← Real.rpow_mul hε.le] at hle

/-- **Conditional stability from a regular $C^1$ arc**: if `Ω ⊆ ℂ` is open and connected,
`γ : (a, b) → ℂ` is $C^1$ on `(a, b)` with `γ '' Ioo a b ⊆ E`, `t₀ ∈ Ioo a b` satisfies
`deriv γ t₀ ≠ 0` and `γ t₀ ∈ Ω`, and `z ∈ Ω`, then there exists `α ∈ (0, 1)` such that every
holomorphic `f : ℂ → ℂ` on `Ω` with `‖f‖ ≤ 1` on `Ω` and `‖f‖ ≤ ε` on `E` (`ε > 0`) satisfies
`‖f z‖ ≤ ε ^ α`. -/
theorem exists_exponent_of_c1_arc_subset_open {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {γ : ℝ → ℂ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) (hderiv : deriv γ t₀ ≠ 0)
    (hγE : γ '' Ioo a b ⊆ E) (hγΩ : γ t₀ ∈ Ω) {z : ℂ} (hz : z ∈ Ω) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α := by
  have hcollar : HasOneSidedC1Collar Ω (E ∩ Ω) :=
    hasOneSidedC1Collar_inter_of_c1_arc hΩ ht₀ hγ hderiv hγE hγΩ
  obtain ⟨α, hα, hbound⟩ := exists_exponent_of_hasOneSidedC1Collar hΩ hΩ_conn hcollar hz
  refine ⟨α, hα, fun f hf_diff hf1 ε hε hfε ↦ ?_⟩
  have hcont : ContinuousOn f (Ω ∪ E ∩ Ω) := by
    rw [union_eq_self_of_subset_right inter_subset_right]
    exact hf_diff.continuousOn
  exact hbound f hf_diff hcont hf1 ε hε (fun w hw ↦ hfε w hw.1)

end CollarBarrier

/-! ### Exact Annulus Falloff Formula and Sharpness/Non-Vacuity Witnesses -/

section AnnulusFalloff

/-- **Exact Hadamard three-circles annulus falloff bound**: if `0 < r₁ < r₂`, `r₁ < ‖z‖ < r₂`,
`f : ℂ → ℂ` is continuous on `Complex.closedAnnulus r₁ r₂` and holomorphic on
`Complex.openAnnulusAt 0 r₁ r₂` with `‖f w‖ ≤ 1` on `Metric.sphere 0 r₂` and `‖f w‖ ≤ ε` on
`Metric.sphere 0 r₁`, then `‖f z‖ ≤ ε ^ (1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁))`. -/
theorem annulus_continuation_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (closedAnnulus r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (openAnnulusAt 0 r₁ r₂))
    (hf_outer : ∀ w ∈ sphere (0 : ℂ) r₂, ‖f w‖ ≤ 1)
    {ε : ℝ} (hf_inner : ∀ w ∈ sphere (0 : ℂ) r₁, ‖f w‖ ≤ ε) :
    ‖f z‖ ≤ ε ^ (1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)) := by
  have hz_mem : z ∈ closedAnnulusAt 0 r₁ r₂ := by
    rw [mem_closedAnnulusAt, sub_zero]
    exact ⟨hz₁.le, hz₂.le⟩
  have htc := norm_le_rpow_annulusExponent hr₁ hr
    (by simpa [closedAnnulusAt_zero] using hf_cont) hf_diff hf_inner hf_outer hz_mem
  simpa [annulusExponent_def] using htc

/-- Positive boundary-arc non-vacuity witness: the upper half-plane `{z : ℂ | 0 < z.im}` and the
real axis `{z : ℂ | z.im = 0}` satisfy `Complex.HasOneSidedC1Collar`. -/
theorem hasOneSidedC1Collar_upperHalfPlane_realLine :
    HasOneSidedC1Collar {z : ℂ | 0 < z.im} {z : ℂ | z.im = 0} := by
  refine ⟨0, 1, 1, fun _ ↦ 0, by simp, zero_lt_one, continuousOn_const, rfl,
    fun x _ ↦ by norm_num, fun x _ ↦ by simp, fun x y _ hxy _ ↦ ?_⟩
  simpa using hxy

/-- Sharpness and joint non-vacuity witness for `Complex.annulus_continuation_bound`: on
`closedAnnulus 1 4`, the entire map `f w = w / 4` satisfies all hypotheses with `ε = 1 / 4` and
attains exact equality `‖f 2‖ = (1 / 4) ^ (1 - Real.log (2 / 1) / Real.log (4 / 1)) = 1 / 2`. -/
theorem annulus_continuation_bound_sharp_witness :
    let f : ℂ → ℂ := fun w ↦ w / 4
    ContinuousOn f (closedAnnulus 1 4) ∧
      DifferentiableOn ℂ f (openAnnulusAt 0 1 4) ∧
      (∀ w ∈ sphere (0 : ℂ) 4, ‖f w‖ ≤ 1) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ (1 / 4 : ℝ)) ∧
      ‖f 2‖ = (1 / 4 : ℝ) ^ (1 - Real.log (‖(2 : ℂ)‖ / 1) / Real.log (4 / 1)) := by
  intro f
  refine ⟨(continuous_id.div_const 4).continuousOn,
    (differentiable_id.div_const 4).differentiableOn, fun w hw ↦ ?_, fun w hw ↦ ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hw
    simp [f, hw]
  · rw [mem_sphere_zero_iff_norm] at hw
    simp [f, hw]
  · have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hexp : 1 - Real.log (‖(2 : ℂ)‖ / 1) / Real.log (4 / 1) = (1 / 2 : ℝ) := by
      rw [hnorm2, div_one, div_one, hlog4]
      field_simp [hlog2_ne]
      norm_num
    rw [hexp]
    have hlhs : ‖f 2‖ = 1 / 2 := by
      dsimp [f]
      rw [norm_div]
      norm_num
    have hrhs : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hlhs, hrhs]

end AnnulusFalloff

end Complex
