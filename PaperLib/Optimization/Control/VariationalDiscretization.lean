module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Optimization.Control.BoxControl
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Linear-Quadratic Optimal Control and Hinze Variational Discretization

Hilbert-space theory of linear-quadratic tracking optimal control with general (possibly
non-self-adjoint) control-to-state operators `S : U →L[ℝ] Y`, affine state offsets `y₀ : Y`,
coercive variational state/adjoint equations, vector-valued $L^2$ box constraints, and Hinze's
variational discretization error analysis and contractive projected-adjoint fixed-point iteration.

## Main declarations

- `OptimalControl.trackingCost`, `OptimalControl.reducedTrackingCost`,
  `OptimalControl.reducedTrackingGrad`, `OptimalControl.reducedTrackingCost_add_eq`,
  `OptimalControl.reducedTrackingCost_sub_eq`, `OptimalControl.hasFDerivAt_reducedTrackingCost`,
  `OptimalControl.inner_reducedTrackingGrad_sub_eq`,
  `OptimalControl.isStronglyMonotoneOperatorOn_reducedTrackingGrad`,
  `OptimalControl.lipschitzWith_reducedTrackingGrad`, `OptimalControl.IsReducedOptimalControl`,
  `OptimalControl.isReducedOptimalControl_iff_vi`,
  `OptimalControl.existsUnique_isReducedOptimalControl`,
  `OptimalControl.isReducedOptimalControl_iff_hilbertProjection_eq`.
- `OptimalControl.coerciveStateSol`, `OptimalControl.coerciveAdjointSol`,
  `OptimalControl.coerciveControlToObs`, `OptimalControl.adjoint_coerciveControlToObs_apply`,
  `OptimalControl.IsCoupledOptimalityTriple`,
  `OptimalControl.coupledOptimality_iff_isReducedOptimalControl`,
  `OptimalControl.existsUnique_coupledOptimality`.
- `OptimalControl.vecBoxProj`, `OptimalControl.norm_vecBoxProj_sub_le`,
  `OptimalControl.inner_vecBoxProj_nonneg_iff`, `OptimalControl.lpBoxAdmissible`,
  `OptimalControl.convex_lpBoxAdmissible`, `OptimalControl.isClosed_lpBoxAdmissible`,
  `OptimalControl.nonempty_lpBoxAdmissible`,
  `OptimalControl.vi_lpBoxAdmissible_iff_ae_eq_vecBoxProj`,
  `OptimalControl.hilbertProjection_lpBoxAdmissible_ae_eq`.
- `OptimalControl.lam_mul_norm_sub_sq_add_le_inner_adjoint_diff`,
  `OptimalControl.norm_control_sub_le_of_vi`, `OptimalControl.norm_obs_sub_le_of_vi`,
  `OptimalControl.norm_control_sub_le_of_projected_vi`, `OptimalControl.projectedAdjointStep`,
  `OptimalControl.existsUnique_fixedPoint_projectedAdjointStep`.
- `OptimalControl.skewPlanarOp`, `OptimalControl.adjoint_skewPlanarOp_ne_self`,
  `OptimalControl.witness_isReducedOptimalControl_skewPlanar`,
  `OptimalControl.witness_not_isReducedOptimalControl_skewPlanar`,
  `OptimalControl.witness_coupledOptimality_planarSkewAdvection`,
  `OptimalControl.witness_lpBoxAdmissible_dirac`.

## References

* Aleš Wodecki, Pavel Strachota, Tomáš Oberhuber, Kateřina Škardová, Monika Balázsová,
  *Numerical Optimization of the Dirichlet Boundary Condition in the Phase Field Model with an
  Application to Pure Substance Solidification*, arXiv:2208.13910 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace OptimalControl

/-! ### 1. Tracking-Type Linear-Quadratic Cost Functional and Reduced Gradient -/

section TrackingCostNormed

variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y]

/-- The quadratic tracking-type cost functional
`J(y, u) = (1 / 2) * ‖y - y_d‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2` with target `y_d : Y` and
regularization weight `lam : ℝ`. -/
noncomputable def trackingCost (y_d : Y) (lam : ℝ) (y : Y) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2

lemma trackingCost_def (y_d : Y) (lam : ℝ) (y : Y) (u : U) :
    trackingCost y_d lam y u = (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2 := rfl

@[simp, grind =]
lemma trackingCost_apply (y_d : Y) (lam : ℝ) (y : Y) (u : U) :
    trackingCost y_d lam y u = (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2 := rfl

/-- For `0 ≤ lam`, `OptimalControl.trackingCost` is nonnegative everywhere. -/
theorem trackingCost_nonneg (y_d : Y) {lam : ℝ} (hlam : 0 ≤ lam) (y : Y) (u : U) :
    0 ≤ trackingCost y_d lam y u := by
  rw [trackingCost_apply]; positivity

end TrackingCostNormed

section ReducedTrackingCostNormed

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The reduced quadratic tracking cost `J_r(u) = trackingCost y_d lam (y₀ + S u) u` for the affine
control-to-state map `u ↦ y₀ + S u`. -/
noncomputable def reducedTrackingCost (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u : U) : ℝ :=
  trackingCost y_d lam (y₀ + S u) u

lemma reducedTrackingCost_def (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) :
    reducedTrackingCost S y₀ y_d lam = fun u ↦ trackingCost y_d lam (y₀ + S u) u := rfl

@[simp, grind =]
lemma reducedTrackingCost_apply (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u : U) :
    reducedTrackingCost S y₀ y_d lam u =
      (1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2 := rfl

/-- For `0 ≤ lam`, `OptimalControl.reducedTrackingCost` is nonnegative everywhere. -/
theorem reducedTrackingCost_nonneg (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : U) : 0 ≤ reducedTrackingCost S y₀ y_d lam u :=
  trackingCost_nonneg y_d hlam (y₀ + S u) u

/-- A control `u : U` is optimal for `OptimalControl.reducedTrackingCost S y₀ y_d lam` on
`U_ad : Set U` if `u ∈ U_ad` and `J_r(u) ≤ J_r(v)` for all `v ∈ U_ad`. -/
def IsReducedOptimalControl (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (U_ad : Set U) (u : U) : Prop :=
  u ∈ U_ad ∧ ∀ v ∈ U_ad, reducedTrackingCost S y₀ y_d lam u ≤ reducedTrackingCost S y₀ y_d lam v

lemma isReducedOptimalControl_def (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (U_ad : Set U) (u : U) :
    IsReducedOptimalControl S y₀ y_d lam U_ad u =
      (u ∈ U_ad ∧
        ∀ v ∈ U_ad, reducedTrackingCost S y₀ y_d lam u ≤ reducedTrackingCost S y₀ y_d lam v) := rfl

@[simp, grind =]
lemma isReducedOptimalControl_iff {S : U →L[ℝ] Y} {y₀ y_d : Y} {lam : ℝ} {U_ad : Set U} {u : U} :
    IsReducedOptimalControl S y₀ y_d lam U_ad u ↔
      u ∈ U_ad ∧
        ∀ v ∈ U_ad, reducedTrackingCost S y₀ y_d lam u ≤ reducedTrackingCost S y₀ y_d lam v :=
  Iff.rfl

lemma IsReducedOptimalControl.mem {S : U →L[ℝ] Y} {y₀ y_d : Y} {lam : ℝ} {U_ad : Set U} {u : U}
    (h : IsReducedOptimalControl S y₀ y_d lam U_ad u) : u ∈ U_ad := h.1

lemma IsReducedOptimalControl.le_cost {S : U →L[ℝ] Y} {y₀ y_d : Y} {lam : ℝ} {U_ad : Set U}
    {u v : U} (h : IsReducedOptimalControl S y₀ y_d lam U_ad u) (hv : v ∈ U_ad) :
    reducedTrackingCost S y₀ y_d lam u ≤ reducedTrackingCost S y₀ y_d lam v := h.2 v hv

end ReducedTrackingCostNormed

section ReducedGradientAndOptimality

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Riesz gradient `∇J_r(u) = S†(y₀ + S u - y_d) + lam • u` of
`OptimalControl.reducedTrackingCost S y₀ y_d lam` in the control Hilbert space `U`. -/
noncomputable def reducedTrackingGrad (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u : U) : U :=
  S.adjoint (y₀ + S u - y_d) + lam • u

lemma reducedTrackingGrad_def (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) :
    reducedTrackingGrad S y₀ y_d lam = fun u ↦ S.adjoint (y₀ + S u - y_d) + lam • u := rfl

@[simp, grind =]
lemma reducedTrackingGrad_apply (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u : U) :
    reducedTrackingGrad S y₀ y_d lam u = S.adjoint (y₀ + S u - y_d) + lam • u := rfl

/-- **Exact second-order quadratic Taylor expansion** of `OptimalControl.reducedTrackingCost`. -/
theorem reducedTrackingCost_add_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u h : U) :
    reducedTrackingCost S y₀ y_d lam (u + h) =
      reducedTrackingCost S y₀ y_d lam u + ⟪reducedTrackingGrad S y₀ y_d lam u, h⟫_ℝ +
        (1 / 2 : ℝ) * ‖S h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2 := by
  rw [reducedTrackingCost_apply, reducedTrackingCost_apply, reducedTrackingGrad_apply]
  have hstate : y₀ + S (u + h) - y_d = (y₀ + S u - y_d) + S h := by rw [map_add]; abel
  rw [hstate, norm_add_sq_real, norm_add_sq_real, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
  ring

/-- Difference form of the exact quadratic Taylor expansion of `OptimalControl.reducedTrackingCost`.
-/
theorem reducedTrackingCost_sub_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u v : U) :
    reducedTrackingCost S y₀ y_d lam v - reducedTrackingCost S y₀ y_d lam u =
      ⟪reducedTrackingGrad S y₀ y_d lam u, v - u⟫_ℝ +
        (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (lam / 2) * ‖v - u‖ ^ 2 := by
  have h := reducedTrackingCost_add_eq S y₀ y_d lam u (v - u)
  rw [add_sub_cancel] at h
  linarith

/-- Explicit Fréchet differentiability of `OptimalControl.reducedTrackingCost` at any control `u`
with derivative `h ↦ ⟪reducedTrackingGrad S y₀ y_d lam u, h⟫_ℝ`. -/
theorem hasFDerivAt_reducedTrackingCost (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u : U) :
    HasFDerivAt (reducedTrackingCost S y₀ y_d lam)
      ((innerSL ℝ) (reducedTrackingGrad S y₀ y_d lam u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℝ := (1 / 2 : ℝ) * ‖S‖ ^ 2 + |lam| / 2 + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : U) (div_pos hc hM_pos)] with h hh
  have hh_lt : ‖h‖ < c / M := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hdiff : reducedTrackingCost S y₀ y_d lam (u + h) - reducedTrackingCost S y₀ y_d lam u -
      ((innerSL ℝ) (reducedTrackingGrad S y₀ y_d lam u)) h =
      (1 / 2 : ℝ) * ‖S h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2 := by
    rw [reducedTrackingCost_add_eq, innerSL_apply_apply]; ring
  rw [hdiff, Real.norm_eq_abs]
  have hSh_sq : ‖S h‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 := S.le_opNorm h
    nlinarith [norm_nonneg (S h), norm_nonneg S, norm_nonneg h]
  have habs : |(1 / 2 : ℝ) * ‖S h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2| ≤ M * ‖h‖ ^ 2 := by
    calc |(1 / 2 : ℝ) * ‖S h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2|
        ≤ |(1 / 2 : ℝ) * ‖S h‖ ^ 2| + |(lam / 2) * ‖h‖ ^ 2| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * ‖S h‖ ^ 2 + (|lam| / 2) * ‖h‖ ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖h‖)]
      _ ≤ (1 / 2 : ℝ) * (‖S‖ ^ 2 * ‖h‖ ^ 2) + (|lam| / 2) * ‖h‖ ^ 2 := by linarith
      _ ≤ M * ‖h‖ ^ 2 := by dsimp only [M]; nlinarith [sq_nonneg ‖h‖]
  calc |(1 / 2 : ℝ) * ‖S h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2| ≤ M * ‖h‖ ^ 2 := habs
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hM_pos).mp hh_lt).le (norm_nonneg h)

/-- Differences of `OptimalControl.reducedTrackingGrad` depend linearly on `u₁ - u₂`. -/
theorem reducedTrackingGrad_sub_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u₁ u₂ : U) :
    reducedTrackingGrad S y₀ y_d lam u₁ - reducedTrackingGrad S y₀ y_d lam u₂ =
      S.adjoint (S (u₁ - u₂)) + lam • (u₁ - u₂) := by
  simp only [reducedTrackingGrad_apply]
  have harg : (y₀ + S u₁ - y_d) - (y₀ + S u₂ - y_d) = S (u₁ - u₂) := by rw [map_sub]; abel
  calc (S.adjoint (y₀ + S u₁ - y_d) + lam • u₁) - (S.adjoint (y₀ + S u₂ - y_d) + lam • u₂)
      = (S.adjoint (y₀ + S u₁ - y_d) - S.adjoint (y₀ + S u₂ - y_d)) +
          (lam • u₁ - lam • u₂) := by abel
    _ = S.adjoint (S (u₁ - u₂)) + lam • (u₁ - u₂) := by rw [← map_sub, harg, ← smul_sub]

/-- **Exact second-order coercivity identity** for `OptimalControl.reducedTrackingGrad`. -/
theorem inner_reducedTrackingGrad_sub_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u₁ u₂ : U) :
    ⟪reducedTrackingGrad S y₀ y_d lam u₁ - reducedTrackingGrad S y₀ y_d lam u₂, u₁ - u₂⟫_ℝ =
      ‖S (u₁ - u₂)‖ ^ 2 + lam * ‖u₁ - u₂‖ ^ 2 := by
  rw [reducedTrackingGrad_sub_eq, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- `OptimalControl.reducedTrackingGrad S y₀ y_d lam` is `lam`-strongly monotone on every set `K`.
-/
theorem isStronglyMonotoneOperatorOn_reducedTrackingGrad (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ)
    (K : Set U) :
    GameTheory.IsStronglyMonotoneOperatorOn K lam (reducedTrackingGrad S y₀ y_d lam) := by
  intro u₁ _ u₂ _; rw [inner_reducedTrackingGrad_sub_eq]; linarith [sq_nonneg ‖S (u₁ - u₂)‖]

/-- Pointwise `(‖S‖ ^ 2 + |lam|)`-Lipschitz bound for `OptimalControl.reducedTrackingGrad`. -/
theorem norm_reducedTrackingGrad_sub_le (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) (u₁ u₂ : U) :
    ‖reducedTrackingGrad S y₀ y_d lam u₁ - reducedTrackingGrad S y₀ y_d lam u₂‖ ≤
      (‖S‖ ^ 2 + |lam|) * ‖u₁ - u₂‖ := by
  rw [reducedTrackingGrad_sub_eq]
  calc ‖S.adjoint (S (u₁ - u₂)) + lam • (u₁ - u₂)‖
      ≤ ‖S.adjoint (S (u₁ - u₂))‖ + ‖lam • (u₁ - u₂)‖ := norm_add_le _ _
    _ ≤ ‖S.adjoint‖ * ‖S (u₁ - u₂)‖ + |lam| * ‖u₁ - u₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exact S.adjoint.le_opNorm _
    _ ≤ ‖S‖ * (‖S‖ * ‖u₁ - u₂‖) + |lam| * ‖u₁ - u₂‖ := by
          rw [LinearIsometryEquiv.norm_map]; gcongr; exact S.le_opNorm _
    _ = (‖S‖ ^ 2 + |lam|) * ‖u₁ - u₂‖ := by ring

/-- Global `(‖S‖ ^ 2 + |lam|)`-Lipschitz continuity of `OptimalControl.reducedTrackingGrad`. -/
theorem lipschitzWith_reducedTrackingGrad (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ) :
    LipschitzWith (NNReal.mk (‖S‖ ^ 2 + |lam|) (by positivity))
      (reducedTrackingGrad S y₀ y_d lam) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u₁ u₂
  simpa only [dist_eq_norm, NNReal.coe_mk] using norm_reducedTrackingGrad_sub_le S y₀ y_d lam u₁ u₂

/-! ### 2. Lions–Tröltzsch First-Order Variational Inequality, Existence, and Projection -/

/-- **Necessary and sufficient first-order variational inequality** for linear-quadratic tracking
control on a convex admissible set `U_ad` with `0 ≤ lam`. -/
theorem isReducedOptimalControl_iff_vi (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ} (hlam : 0 ≤ lam)
    {U_ad : Set U} (hconv : Convex ℝ U_ad) {u : U} :
    IsReducedOptimalControl S y₀ y_d lam U_ad u ↔
      GameTheory.IsVariationalInequalitySol U_ad (reducedTrackingGrad S y₀ y_d lam) u := by
  rw [isReducedOptimalControl_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun hu ↦ ⟨fun hmin v hv ↦ ?_, fun hvi v hv ↦ ?_⟩
  · set a : ℝ := ⟪reducedTrackingGrad S y₀ y_d lam u, v - u⟫_ℝ
    set b : ℝ := (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (lam / 2) * ‖v - u‖ ^ 2
    have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b := by
      intro t ht0 ht1
      have hmem : u + t • (v - u) ∈ U_ad := by
        rw [show u + t • (v - u) = (1 - t) • u + t • v by module]
        exact hconv hu hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hle := hmin (u + t • (v - u)) hmem
      have hexp := reducedTrackingCost_add_eq S y₀ y_d lam u (t • (v - u))
      rw [real_inner_smul_right, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
        mul_pow, mul_pow] at hexp
      exact (mul_nonneg_iff_of_pos_left ht0).mp (by dsimp only [a, b]; linarith)
    by_contra ha
    push Not at ha
    rcases eq_or_lt_of_le (by dsimp only [b]; positivity : 0 ≤ b) with hb0 | hbpos
    · linarith [hlin 1 zero_lt_one le_rfl]
    · set t : ℝ := min 1 ((-a) / (2 * b))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by linarith))
      have htb : t * b ≤ (-a) / 2 := calc
        t * b ≤ ((-a) / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hbpos.le
        _ = (-a) / 2 := by field_simp [hbpos.ne']
      linarith [hlin t ht0 (min_le_left _ _)]
  · have hexp := reducedTrackingCost_sub_eq S y₀ y_d lam u v
    have hquad : 0 ≤ (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (lam / 2) * ‖v - u‖ ^ 2 := by positivity
    linarith [hvi v hv]

/-- **Lions–Tröltzsch existence and uniqueness theorem** on any nonempty closed convex admissible
set `U_ad` with strictly positive regularization `0 < lam`. -/
theorem existsUnique_isReducedOptimalControl (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ}
    (hlam : 0 < lam) {U_ad : Set U} (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) :
    ∃! u, IsReducedOptimalControl S y₀ y_d lam U_ad u := by
  have hstrong := isStronglyMonotoneOperatorOn_reducedTrackingGrad S y₀ y_d lam U_ad
  have hL : lam ≤ ‖S‖ ^ 2 + lam := by linarith [sq_nonneg ‖S‖]
  have hlip : ∀ u₁ ∈ U_ad, ∀ u₂ ∈ U_ad,
      ‖reducedTrackingGrad S y₀ y_d lam u₁ - reducedTrackingGrad S y₀ y_d lam u₂‖ ≤
        (‖S‖ ^ 2 + lam) * ‖u₁ - u₂‖ := fun u₁ _ u₂ _ ↦ by
    simpa only [abs_of_pos hlam] using norm_reducedTrackingGrad_sub_le S y₀ y_d lam u₁ u₂
  obtain ⟨u, hu_vi, huniq⟩ := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hlam hL hstrong hlip
  exact ⟨u, (isReducedOptimalControl_iff_vi S y₀ y_d hlam.le hconv).mpr hu_vi, fun v hv ↦
    huniq v ((isReducedOptimalControl_iff_vi S y₀ y_d hlam.le hconv).mp hv)⟩

/-- **Projection fixed-point characterization** of optimal controls on a nonempty closed convex set
`U_ad` with `0 < lam`. -/
theorem isReducedOptimalControl_iff_hilbertProjection_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ}
    (hlam : 0 < lam) {U_ad : Set U} (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) {u : U} :
    IsReducedOptimalControl S y₀ y_d lam U_ad u ↔
      GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv
        (-lam⁻¹ • S.adjoint (y₀ + S u - y_d)) = u := by
  rw [isReducedOptimalControl_iff_vi S y₀ y_d hlam.le hconv,
    GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete hconv
      (inv_pos.mpr hlam)]
  rw [show u - lam⁻¹ • reducedTrackingGrad S y₀ y_d lam u =
      -lam⁻¹ • S.adjoint (y₀ + S u - y_d) by
    rw [reducedTrackingGrad_apply, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      neg_smul]; abel]

end ReducedGradientAndOptimality

/-! ### 3. Adjoint Variational Formulation for Coercive Bilinear Forms -/

section CoerciveCoupledPredicate

variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A triple `(u, ψ, ϑ) : H × Z × Z` satisfies the **coupled first-order optimality system** for a
bilinear form `O`, observation `C`, forcing `f`, target `y_d`, regularization `lam`, and admissible
set `U_ad`. -/
def IsCoupledOptimalityTriple (O : Z →L[ℝ] Z →L[ℝ] ℝ) (C : Z →L[ℝ] H) (f y_d : H) (lam : ℝ)
    (U_ad : Set H) (u : H) (ψ ϑ : Z) : Prop :=
  (∀ φ : Z, O ψ φ = ⟪f + u, C φ⟫_ℝ) ∧
    (∀ τ : Z, O τ ϑ = ⟪C ψ - y_d, C τ⟫_ℝ) ∧
    u ∈ U_ad ∧
    ∀ v ∈ U_ad, 0 ≤ ⟪C ϑ + lam • u, v - u⟫_ℝ

lemma isCoupledOptimalityTriple_def (O : Z →L[ℝ] Z →L[ℝ] ℝ) (C : Z →L[ℝ] H) (f y_d : H) (lam : ℝ)
    (U_ad : Set H) (u : H) (ψ ϑ : Z) :
    IsCoupledOptimalityTriple O C f y_d lam U_ad u ψ ϑ =
      ((∀ φ : Z, O ψ φ = ⟪f + u, C φ⟫_ℝ) ∧ (∀ τ : Z, O τ ϑ = ⟪C ψ - y_d, C τ⟫_ℝ) ∧
        u ∈ U_ad ∧ ∀ v ∈ U_ad, 0 ≤ ⟪C ϑ + lam • u, v - u⟫_ℝ) := rfl

@[simp, grind =]
lemma isCoupledOptimalityTriple_iff {O : Z →L[ℝ] Z →L[ℝ] ℝ} {C : Z →L[ℝ] H} {f y_d : H} {lam : ℝ}
    {U_ad : Set H} {u : H} {ψ ϑ : Z} :
    IsCoupledOptimalityTriple O C f y_d lam U_ad u ψ ϑ ↔
      (∀ φ : Z, O ψ φ = ⟪f + u, C φ⟫_ℝ) ∧ (∀ τ : Z, O τ ϑ = ⟪C ψ - y_d, C τ⟫_ℝ) ∧
        u ∈ U_ad ∧ ∀ v ∈ U_ad, 0 ≤ ⟪C ϑ + lam • u, v - u⟫_ℝ := Iff.rfl

end CoerciveCoupledPredicate

section CoerciveStateOperators

variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {O : Z →L[ℝ] Z →L[ℝ] ℝ}

/-- Unique state solution `ψ : Z` of `O ψ φ = ⟪f + u, C φ⟫_ℝ` for all `φ : Z`. -/
noncomputable def coerciveStateSol (hO : IsCoercive O) (C : Z →L[ℝ] H) (f u : H) : Z :=
  hO.solutionOfFunctional (C.gelfandDual (f + u))

lemma coerciveStateSol_def (hO : IsCoercive O) (C : Z →L[ℝ] H) (f u : H) :
    coerciveStateSol hO C f u = hO.solutionOfFunctional (C.gelfandDual (f + u)) := rfl

/-- Defining variational identity `O (coerciveStateSol hO C f u) φ = ⟪f + u, C φ⟫_ℝ`. -/
@[simp, grind =]
theorem apply_coerciveStateSol_eq (hO : IsCoercive O) (C : Z →L[ℝ] H) (f u : H) (φ : Z) :
    O (coerciveStateSol hO C f u) φ = ⟪f + u, C φ⟫_ℝ := by
  rw [coerciveStateSol_def, hO.apply_solutionOfFunctional_eq, ContinuousLinearMap.gelfandDual_apply]

/-- Uniqueness characterization of `OptimalControl.coerciveStateSol`. -/
theorem eq_coerciveStateSol (hO : IsCoercive O) (C : Z →L[ℝ] H) {f u : H} {ψ : Z}
    (hψ : ∀ φ : Z, O ψ φ = ⟪f + u, C φ⟫_ℝ) : ψ = coerciveStateSol hO C f u :=
  hO.eq_solutionOfFunctional fun φ ↦ by
    simpa only [ContinuousLinearMap.gelfandDual_apply] using hψ φ

/-- Affine superposition `coerciveStateSol hO C f u = ψ(f, 0) + ψ(0, u)`. -/
theorem coerciveStateSol_eq_add (hO : IsCoercive O) (C : Z →L[ℝ] H) (f u : H) :
    coerciveStateSol hO C f u = coerciveStateSol hO C f 0 + coerciveStateSol hO C 0 u := by
  simp only [coerciveStateSol_def, add_zero, zero_add, map_add]

/-- Unique adjoint state solution `ϑ : Z` of `O.flip ϑ τ = ⟪C ψ - y_d, C τ⟫_ℝ` for all `τ : Z`. -/
noncomputable def coerciveAdjointSol (hO : IsCoercive O) (C : Z →L[ℝ] H) (y_d : H) (ψ : Z) : Z :=
  hO.adjointDualSolution C (C ψ - y_d)

lemma coerciveAdjointSol_def (hO : IsCoercive O) (C : Z →L[ℝ] H) (y_d : H) (ψ : Z) :
    coerciveAdjointSol hO C y_d ψ = hO.adjointDualSolution C (C ψ - y_d) := rfl

/-- Defining variational identity `O τ (coerciveAdjointSol hO C y_d ψ) = ⟪C ψ - y_d, C τ⟫_ℝ`. -/
@[simp, grind =]
theorem apply_coerciveAdjointSol_eq (hO : IsCoercive O) (C : Z →L[ℝ] H) (y_d : H) (ψ τ : Z) :
    O τ (coerciveAdjointSol hO C y_d ψ) = ⟪C ψ - y_d, C τ⟫_ℝ :=
  hO.apply_adjointDualSolution_eq C (C ψ - y_d) τ

/-- Transposed variational identity `O.flip (coerciveAdjointSol hO C y_d ψ) τ = ⟪C ψ - y_d, C τ⟫_ℝ`.
-/
theorem flip_coerciveAdjointSol_eq (hO : IsCoercive O) (C : Z →L[ℝ] H) (y_d : H) (ψ τ : Z) :
    O.flip (coerciveAdjointSol hO C y_d ψ) τ = ⟪C ψ - y_d, C τ⟫_ℝ :=
  apply_coerciveAdjointSol_eq hO C y_d ψ τ

/-- Uniqueness characterization of `OptimalControl.coerciveAdjointSol`. -/
theorem eq_coerciveAdjointSol (hO : IsCoercive O) (C : Z →L[ℝ] H) {y_d : H} {ψ ϑ : Z}
    (hϑ : ∀ τ : Z, O τ ϑ = ⟪C ψ - y_d, C τ⟫_ℝ) : ϑ = coerciveAdjointSol hO C y_d ψ :=
  hO.eq_adjointDualSolution C hϑ

/-- Homogeneous continuous linear control-to-observation map `u ↦ C (coerciveStateSol hO C 0 u)`. -/
noncomputable def coerciveControlToObs (hO : IsCoercive O) (C : Z →L[ℝ] H) : H →L[ℝ] H :=
  C.comp (hO.solutionOfFunctional.comp C.gelfandDual)

lemma coerciveControlToObs_def (hO : IsCoercive O) (C : Z →L[ℝ] H) :
    coerciveControlToObs hO C = C.comp (hO.solutionOfFunctional.comp C.gelfandDual) := rfl

@[simp, grind =]
lemma coerciveControlToObs_apply (hO : IsCoercive O) (C : Z →L[ℝ] H) (u : H) :
    coerciveControlToObs hO C u = C (coerciveStateSol hO C 0 u) := by
  simp only [coerciveControlToObs_def, coerciveStateSol_def, ContinuousLinearMap.comp_apply,
    zero_add]

/-- Affine observation decomposition `C ψ(f, u) = C ψ(f, 0) + S u`. -/
theorem obs_coerciveStateSol_eq (hO : IsCoercive O) (C : Z →L[ℝ] H) (f u : H) :
    C (coerciveStateSol hO C f u) =
      C (coerciveStateSol hO C f 0) + coerciveControlToObs hO C u := by
  rw [coerciveStateSol_eq_add hO C f u, map_add, coerciveControlToObs_apply]

end CoerciveStateOperators

section CoerciveAdjointDuality

variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {O : Z →L[ℝ] Z →L[ℝ] ℝ}

/-- **Exact Hilbert-space adjoint identity**: for any `w : H`,
`(coerciveControlToObs hO C).adjoint w = C (hO.adjointDualSolution C w)`. -/
theorem adjoint_coerciveControlToObs_apply (hO : IsCoercive O) (C : Z →L[ℝ] H) (w : H) :
    (coerciveControlToObs hO C).adjoint w = C (hO.adjointDualSolution C w) := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, coerciveControlToObs_apply,
    ← hO.apply_adjointDualSolution_eq C w (coerciveStateSol hO C 0 u),
    apply_coerciveStateSol_eq hO C 0 u (hO.adjointDualSolution C w), zero_add, real_inner_comm]

/-- Adjoint evaluation on `C ψ(f, u) - y_d` equals `C (coerciveAdjointSol hO C y_d ψ(f, u))`. -/
theorem adjoint_coerciveControlToObs_obs_sub (hO : IsCoercive O) (C : Z →L[ℝ] H) (f y_d u : H) :
    (coerciveControlToObs hO C).adjoint (C (coerciveStateSol hO C f u) - y_d) =
      C (coerciveAdjointSol hO C y_d (coerciveStateSol hO C f u)) :=
  adjoint_coerciveControlToObs_apply hO C (C (coerciveStateSol hO C f u) - y_d)

/-- **Coupled state–adjoint–VI optimality equivalence** on any convex `U_ad` with `0 ≤ lam`. -/
theorem coupledOptimality_iff_isReducedOptimalControl (hO : IsCoercive O) (C : Z →L[ℝ] H)
    (f y_d : H) {lam : ℝ} (hlam : 0 ≤ lam) {U_ad : Set H} (hconv : Convex ℝ U_ad) {u : H}
    {ψ ϑ : Z} :
    IsCoupledOptimalityTriple O C f y_d lam U_ad u ψ ϑ ↔
      IsReducedOptimalControl (coerciveControlToObs hO C) (C (coerciveStateSol hO C f 0))
        y_d lam U_ad u ∧
        ψ = coerciveStateSol hO C f u ∧ ϑ = coerciveAdjointSol hO C y_d ψ := by
  rw [isCoupledOptimalityTriple_iff,
    isReducedOptimalControl_iff_vi (coerciveControlToObs hO C) (C (coerciveStateSol hO C f 0))
      y_d hlam hconv,
    GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hψ, hϑ, hu, hvi⟩
    have hψ_eq := eq_coerciveStateSol hO C hψ
    have hϑ_eq := eq_coerciveAdjointSol hO C hϑ
    refine ⟨⟨hu, fun v hv ↦ ?_⟩, hψ_eq, hϑ_eq⟩
    rw [reducedTrackingGrad_apply, ← obs_coerciveStateSol_eq hO C f u,
      adjoint_coerciveControlToObs_obs_sub hO C f y_d u, ← hψ_eq, ← hϑ_eq]
    exact hvi v hv
  · rintro ⟨⟨hu, hvi⟩, rfl, rfl⟩
    refine ⟨apply_coerciveStateSol_eq hO C f u,
      apply_coerciveAdjointSol_eq hO C y_d (coerciveStateSol hO C f u), hu, fun v hv ↦ ?_⟩
    have hvi_v := hvi v hv
    rwa [reducedTrackingGrad_apply, ← obs_coerciveStateSol_eq hO C f u,
      adjoint_coerciveControlToObs_obs_sub hO C f y_d u] at hvi_v

/-- **Unique solvability of the coupled optimality system** on any nonempty closed convex `U_ad`
with `0 < lam`. -/
theorem existsUnique_coupledOptimality (hO : IsCoercive O) (C : Z →L[ℝ] H) (f y_d : H) {lam : ℝ}
    (hlam : 0 < lam) {U_ad : Set H} (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) :
    ∃! p : H × Z × Z, IsCoupledOptimalityTriple O C f y_d lam U_ad p.1 p.2.1 p.2.2 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isReducedOptimalControl (coerciveControlToObs hO C)
    (C (coerciveStateSol hO C f 0)) y_d hlam hne hclosed hconv
  refine ⟨⟨u, coerciveStateSol hO C f u, coerciveAdjointSol hO C y_d (coerciveStateSol hO C f u)⟩,
    (coupledOptimality_iff_isReducedOptimalControl hO C f y_d hlam.le hconv).mpr ⟨hu, rfl, rfl⟩,
    ?_⟩
  rintro ⟨u', ψ', ϑ'⟩ h'
  obtain ⟨hu', hψ', hϑ'⟩ :=
    (coupledOptimality_iff_isReducedOptimalControl hO C f y_d hlam.le hconv).mp h'
  dsimp only at hu' hψ' hϑ'
  have hu_eq : u' = u := huniq u' hu'
  subst hu_eq hψ' hϑ'
  rfl

end CoerciveAdjointDuality

/-! ### 4. Vector-Valued $L^2$ Box Constraints and Pointwise Projection Formula -/

section VectorBoxProjection

/-- Coordinatewise Euclidean box projection onto `[u_a, u_b]` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecBoxProj {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (Set.projIcc (u_a i) (u_b i) (hab i) (v i) : ℝ)

lemma vecBoxProj_def {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i)
    (v : EuclideanSpace ℝ (Fin d)) :
    vecBoxProj hab v = WithLp.toLp 2 fun i ↦ (Set.projIcc (u_a i) (u_b i) (hab i) (v i) : ℝ) :=
  rfl

@[simp, grind =]
lemma vecBoxProj_apply {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecBoxProj hab v i = (Set.projIcc (u_a i) (u_b i) (hab i) (v i) : ℝ) := rfl

/-- Every coordinate of `OptimalControl.vecBoxProj hab v` lies in `[u_a i, u_b i]`. -/
theorem vecBoxProj_mem_box {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ i, u_a i ≤ vecBoxProj hab v i ∧ vecBoxProj hab v i ≤ u_b i :=
  fun i ↦ (Set.projIcc (u_a i) (u_b i) (hab i) (v i)).property

/-- `OptimalControl.vecBoxProj hab` is non-expansive (`1`-Lipschitz) in the Euclidean norm. -/
theorem norm_vecBoxProj_sub_le {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    ‖vecBoxProj hab v₁ - vecBoxProj hab v₂‖ ≤ ‖v₁ - v₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |vecBoxProj hab v₁ i - vecBoxProj hab v₂ i| ≤ |v₁ i - v₂ i| :=
    Set.abs_projIcc_sub_projIcc (hab i)
  simpa only [PiLp.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- `OptimalControl.vecBoxProj hab` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_one_vecBoxProj {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) : LipschitzWith 1 (vecBoxProj hab) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_vecBoxProj_sub_le hab v₁ v₂

/-- Continuity of `OptimalControl.vecBoxProj hab`. -/
theorem continuous_vecBoxProj {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) : Continuous (vecBoxProj hab) :=
  (lipschitzWith_one_vecBoxProj hab).continuous

private lemma projIcc_sub_mul_sub_nonneg_coord {a b x w : ℝ} (hab : a ≤ b) (hw : a ≤ w ∧ w ≤ b) :
    0 ≤ ((Set.projIcc a b hab x : ℝ) - x) * (w - Set.projIcc a b hab x) := by
  rcases le_total x a with hxa | hxa
  · rw [Set.projIcc_of_le_left hab hxa]; exact mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hw.1)
  · rcases le_total x b with hxb | hxb
    · rw [Set.projIcc_of_mem hab ⟨hxa, hxb⟩, sub_self, zero_mul]
    · rw [Set.projIcc_of_right_le hab hxb]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb) (sub_nonpos.mpr hw.2)

/-- Pointwise variational inequality for `OptimalControl.vecBoxProj hab v`. -/
theorem inner_vecBoxProj_sub_nonneg {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) (v : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ i, u_a i ≤ w i ∧ w i ≤ u_b i) :
    0 ≤ ⟪vecBoxProj hab v - v, w - vecBoxProj hab v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply, vecBoxProj_apply]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_comm]; exact projIcc_sub_mul_sub_nonneg_coord (hab i) (hw i)

/-- Complete variational inequality characterization of `OptimalControl.vecBoxProj hab v`. -/
theorem inner_vecBoxProj_nonneg_iff {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, u_a i ≤ u_b i) {u v : EuclideanSpace ℝ (Fin d)} :
    ((∀ i, u_a i ≤ u i ∧ u i ≤ u_b i) ∧
      ∀ w : EuclideanSpace ℝ (Fin d), (∀ i, u_a i ≤ w i ∧ w i ≤ u_b i) →
        0 ≤ ⟪u - v, w - u⟫_ℝ) ↔ u = vecBoxProj hab v := by
  constructor
  · rintro ⟨hu, hvi⟩
    set p := vecBoxProj hab v
    have h1 := hvi p (vecBoxProj_mem_box hab v)
    have h2 := inner_vecBoxProj_sub_nonneg hab v hu
    rw [show p - u = -(u - p) by abel, inner_neg_right] at h1
    have hself : ⟪u - p, u - p⟫_ℝ ≤ 0 := by
      nth_rw 1 [show u - p = (u - v) - (p - v) by abel]
      rw [inner_sub_left]; linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)
  · rintro rfl
    exact ⟨vecBoxProj_mem_box hab v, fun _ hw ↦ inner_vecBoxProj_sub_nonneg hab v hw⟩

end VectorBoxProjection

section LpBoxAdmissible

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $L^2$ box-admissible control set in `MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 μ`. -/
def lpBoxAdmissible (μ : Measure Ω) {d : ℕ} (u_a u_b : EuclideanSpace ℝ (Fin d)) :
    Set (Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :=
  {u | ∀ᵐ x ∂μ, ∀ i, u_a i ≤ (u x) i ∧ (u x) i ≤ u_b i}

lemma lpBoxAdmissible_def (μ : Measure Ω) {d : ℕ} (u_a u_b : EuclideanSpace ℝ (Fin d)) :
    lpBoxAdmissible μ u_a u_b = {u | ∀ᵐ x ∂μ, ∀ i, u_a i ≤ (u x) i ∧ (u x) i ≤ u_b i} := rfl

@[simp, grind =]
lemma mem_lpBoxAdmissible_iff {μ : Measure Ω} {d : ℕ} {u_a u_b : EuclideanSpace ℝ (Fin d)}
    {u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ} :
    u ∈ lpBoxAdmissible μ u_a u_b ↔ ∀ᵐ x ∂μ, ∀ i, u_a i ≤ (u x) i ∧ (u x) i ≤ u_b i := Iff.rfl

private lemma convex_coord_Icc {a b l r x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : l ≤ x ∧ x ≤ r) (hy : l ≤ y ∧ y ≤ r) :
    l ≤ a * x + b * y ∧ a * x + b * y ≤ r := by
  have hl : l = a * l + b * l := by rw [← add_mul, hab, one_mul]
  have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]⟩

/-- `OptimalControl.lpBoxAdmissible μ u_a u_b` is convex in `Lp (EuclideanSpace ℝ (Fin d)) 2 μ`. -/
theorem convex_lpBoxAdmissible (μ : Measure Ω) {d : ℕ} (u_a u_b : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (lpBoxAdmissible μ u_a u_b) := by
  intro u hu v hv a b ha hb hab
  rw [mem_lpBoxAdmissible_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
    Lp.coeFn_smul b v] with x hux hvx hadd hsmul_u hsmul_v i
  have hcoord : ((a • u + b • v) x) i = a * (u x) i + b * (v x) i := by
    rw [hadd, Pi.add_apply, hsmul_u, hsmul_v, Pi.smul_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hcoord]
  exact convex_coord_Icc ha hb hab (hux i) (hvx i)

/-- `OptimalControl.lpBoxAdmissible μ u_a u_b` is closed in `Lp (EuclideanSpace ℝ (Fin d)) 2 μ`. -/
theorem isClosed_lpBoxAdmissible (μ : Measure Ω) {d : ℕ} (u_a u_b : EuclideanSpace ℝ (Fin d)) :
    IsClosed (lpBoxAdmissible μ u_a u_b) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ i, u_a i ≤ (f (φ n) x) i ∧ (f (φ n) x) i ≤ u_b i :=
    ae_all_iff.mpr fun n ↦ hf (φ n)
  rw [mem_lpBoxAdmissible_iff]
  filter_upwards [hφ_ae, hmem_all] with x hx_lim hx_mem i
  have hcoord : Tendsto (fun n ↦ (f (φ n) x) i) atTop (𝓝 ((u x) i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (u x)).comp hx_lim
  exact ⟨ge_of_tendsto' hcoord fun n ↦ (hx_mem n i).1,
    le_of_tendsto' hcoord fun n ↦ (hx_mem n i).2⟩

/-- On a finite measure space, `OptimalControl.lpBoxAdmissible μ u_a u_b` is nonempty when
`∀ i, u_a i ≤ u_b i`. -/
theorem nonempty_lpBoxAdmissible (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i) :
    (lpBoxAdmissible μ u_a u_b).Nonempty := by
  refine ⟨(memLp_const u_a).toLp (fun _ ↦ u_a), ?_⟩
  rw [mem_lpBoxAdmissible_iff]
  filter_upwards [(memLp_const u_a).coeFn_toLp] with x hx i
  rw [hx]; exact ⟨le_rfl, hab i⟩

private lemma memLp_vecBoxProj_comp (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : AEStronglyMeasurable z μ) :
    MemLp (fun x ↦ vecBoxProj hab (z x)) 2 μ := by
  refine MemLp.of_bound ((continuous_vecBoxProj hab).comp_aestronglyMeasurable hz)
    (‖u_a‖ + ‖u_b - u_a‖) (Eventually.of_forall fun x ↦ ?_)
  have hbox := vecBoxProj_mem_box hab (z x)
  have hsub_le : ‖vecBoxProj hab (z x) - u_a‖ ≤ ‖u_b - u_a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hbox i).1) (sub_le_sub_right (hbox i).2 _) 2
  have htri : ‖vecBoxProj hab (z x)‖ ≤ ‖u_a‖ + ‖vecBoxProj hab (z x) - u_a‖ := by
    have h := norm_add_le u_a (vecBoxProj hab (z x) - u_a); rwa [add_sub_cancel] at h
  linarith

/-- **Pointwise almost-everywhere projection characterization of the $L^2$ box variational
inequality**: for a finite measure `μ`, `0 < lam`, and `u ∈ lpBoxAdmissible μ u_a u_b`,
`(∀ v ∈ lpBoxAdmissible μ u_a u_b, 0 ≤ ⟪p + lam • u, v - u⟫_ℝ)` holds iff
`u x = vecBoxProj hab (-lam⁻¹ • p x)` for `μ`-almost every `x`. -/
theorem vi_lpBoxAdmissible_iff_ae_eq_vecBoxProj {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ}
    {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i) {lam : ℝ} (hlam : 0 < lam)
    {p u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ} (hu : u ∈ lpBoxAdmissible μ u_a u_b) :
    (∀ v ∈ lpBoxAdmissible μ u_a u_b, 0 ≤ ⟪p + lam • u, v - u⟫_ℝ) ↔
      ∀ᵐ x ∂μ, u x = vecBoxProj hab (-lam⁻¹ • p x) := by
  constructor
  · intro hvi
    set w : Ω → EuclideanSpace ℝ (Fin d) := fun x ↦ vecBoxProj hab (-lam⁻¹ • p x)
    have hw_memLp : MemLp w 2 μ :=
      memLp_vecBoxProj_comp μ hab ((Lp.aestronglyMeasurable p).const_smul (-lam⁻¹))
    set v_proj : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := hw_memLp.toLp w
    have hv_ae : v_proj =ᵐ[μ] w := hw_memLp.coeFn_toLp
    have hv_mem : v_proj ∈ lpBoxAdmissible μ u_a u_b := by
      rw [mem_lpBoxAdmissible_iff]
      filter_upwards [hv_ae] with x hx
      rw [hx]; exact vecBoxProj_mem_box hab (-lam⁻¹ • p x)
    have hvi_v := hvi v_proj hv_mem
    have hvi_proj : ⟪p + lam • v_proj, v_proj - u⟫_ℝ ≤ 0 := by
      rw [L2.inner_def, ← neg_nonneg, ← integral_neg]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hu, hv_ae, Lp.coeFn_add p (lam • v_proj), Lp.coeFn_smul lam v_proj,
        Lp.coeFn_sub v_proj u] with x hux hvx hadd hsmul hsub
      change 0 ≤ -⟪(p + lam • v_proj) x, (v_proj - u) x⟫_ℝ
      have hpt := inner_vecBoxProj_sub_nonneg hab (-lam⁻¹ • p x) hux
      have hscale : p x + lam • w x = lam • (w x - (-lam⁻¹ • p x)) := by
        rw [smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
          sub_neg_eq_add, add_comm]
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hvx, hscale,
        real_inner_smul_left, ← mul_neg, ← inner_neg_right, show -(w x - u x) = u x - w x by abel]
      exact mul_nonneg hlam.le hpt
    have hsq_nonpos : lam * ‖v_proj - u‖ ^ 2 ≤ 0 := by
      have hid : lam * ‖v_proj - u‖ ^ 2 =
          ⟪p + lam • v_proj, v_proj - u⟫_ℝ - ⟪p + lam • u, v_proj - u⟫_ℝ := by
        rw [← inner_sub_left,
          show (p + lam • v_proj) - (p + lam • u) = lam • (v_proj - u) by module,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    have hnorm0 : ‖v_proj - u‖ = 0 :=
      by nlinarith [nonpos_of_mul_nonpos_right hsq_nonpos hlam, norm_nonneg (v_proj - u)]
    rw [(sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm]; exact hv_ae
  · intro hae v hv
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae, hv, Lp.coeFn_add p (lam • u), Lp.coeFn_smul lam u,
      Lp.coeFn_sub v u] with x hux hvx hadd hsmul hsub
    have hpt := inner_vecBoxProj_sub_nonneg hab (-lam⁻¹ • p x) hvx
    have hscale : p x + lam • u x = lam • (vecBoxProj hab (-lam⁻¹ • p x) - (-lam⁻¹ • p x)) := by
      rw [hux, smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
        sub_neg_eq_add, add_comm]
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hscale, hux,
      real_inner_smul_left]
    exact mul_nonneg hlam.le hpt

/-- On a finite measure space, the Hilbert metric projection onto
`OptimalControl.lpBoxAdmissible μ u_a u_b` agrees almost everywhere with `vecBoxProj hab`. -/
theorem hilbertProjection_lpBoxAdmissible_ae_eq {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ}
    {u_a u_b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, u_a i ≤ u_b i)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    ∀ᵐ x ∂μ,
      (GameTheory.hilbertProjection (lpBoxAdmissible μ u_a u_b)
        (nonempty_lpBoxAdmissible μ hab) (isClosed_lpBoxAdmissible μ u_a u_b).isComplete
        (convex_lpBoxAdmissible μ u_a u_b) z) x = vecBoxProj hab (z x) := by
  set u := GameTheory.hilbertProjection (lpBoxAdmissible μ u_a u_b)
    (nonempty_lpBoxAdmissible μ hab) (isClosed_lpBoxAdmissible μ u_a u_b).isComplete
    (convex_lpBoxAdmissible μ u_a u_b) z
  have hvi : ∀ v ∈ lpBoxAdmissible μ u_a u_b, 0 ≤ ⟪(-z) + (1 : ℝ) • u, v - u⟫_ℝ := by
    intro v hv
    have hle := GameTheory.inner_hilbertProjection_le_zero (nonempty_lpBoxAdmissible μ hab)
      (isClosed_lpBoxAdmissible μ u_a u_b).isComplete (convex_lpBoxAdmissible μ u_a u_b) z hv
    rw [show (-z) + (1 : ℝ) • u = -(z - u) by rw [one_smul]; abel, inner_neg_left]; linarith
  have hae := (vi_lpBoxAdmissible_iff_ae_eq_vecBoxProj hab one_pos
    (GameTheory.hilbertProjection_mem _ _ _ _ z)).mp hvi
  filter_upwards [hae, Lp.coeFn_neg z] with x hx hneg
  simpa only [inv_one, hneg, Pi.neg_apply, neg_smul, one_smul, neg_neg] using hx

end LpBoxAdmissible

/-! ### 5. Hinze Variational Discretization Error Estimate and Fixed-Point Iteration -/

section HinzeVariationalDiscretization

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Core variational discretization coercivity inequality (Hinze)**:
`lam * ‖u - u_h‖ ^ 2 + ‖S (u - u_h)‖ ^ 2 ≤ ⟪p_h - S.adjoint (y₀ + S u_h - y_d), u - u_h⟫_ℝ`. -/
theorem lam_mul_norm_sub_sq_add_le_inner_adjoint_diff (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ)
    {U_ad : Set U} {u u_h p_h : U} (hu : u ∈ U_ad) (hu_h : u_h ∈ U_ad)
    (hvi : ∀ v ∈ U_ad, 0 ≤ ⟪S.adjoint (y₀ + S u - y_d) + lam • u, v - u⟫_ℝ)
    (hvi_h : ∀ v ∈ U_ad, 0 ≤ ⟪p_h + lam • u_h, v - u_h⟫_ℝ) :
    lam * ‖u - u_h‖ ^ 2 + ‖S (u - u_h)‖ ^ 2 ≤
      ⟪p_h - S.adjoint (y₀ + S u_h - y_d), u - u_h⟫_ℝ := by
  have h1 := hvi u_h hu_h
  have h2 := hvi_h u hu
  rw [show u_h - u = -(u - u_h) by abel, inner_neg_right] at h1
  have hgrad : ⟪(S.adjoint (y₀ + S u - y_d) + lam • u) - (p_h + lam • u_h), u - u_h⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]; linarith
  have harg : (y₀ + S u - y_d) - (y₀ + S u_h - y_d) = S (u - u_h) := by rw [map_sub]; abel
  have hsplit : (S.adjoint (y₀ + S u - y_d) + lam • u) - (p_h + lam • u_h) =
      (S.adjoint (S (u - u_h)) + lam • (u - u_h)) - (p_h - S.adjoint (y₀ + S u_h - y_d)) := by
    calc (S.adjoint (y₀ + S u - y_d) + lam • u) - (p_h + lam • u_h)
        = (S.adjoint (y₀ + S u - y_d) - S.adjoint (y₀ + S u_h - y_d)) +
            (lam • u - lam • u_h) - (p_h - S.adjoint (y₀ + S u_h - y_d)) := by abel
      _ = (S.adjoint (S (u - u_h)) + lam • (u - u_h)) -
            (p_h - S.adjoint (y₀ + S u_h - y_d)) := by rw [← map_sub, harg, ← smul_sub]
  rw [hsplit, inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hgrad
  linarith

/-- **Hinze abstract variational discretization control error estimate**: for `0 < lam`,
`‖u - u_h‖ ≤ lam⁻¹ * ‖p_h - S.adjoint (y₀ + S u_h - y_d)‖`. -/
theorem norm_control_sub_le_of_vi (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ} (hlam : 0 < lam)
    {U_ad : Set U} {u u_h p_h : U} (hu : u ∈ U_ad) (hu_h : u_h ∈ U_ad)
    (hvi : ∀ v ∈ U_ad, 0 ≤ ⟪S.adjoint (y₀ + S u - y_d) + lam • u, v - u⟫_ℝ)
    (hvi_h : ∀ v ∈ U_ad, 0 ≤ ⟪p_h + lam • u_h, v - u_h⟫_ℝ) :
    ‖u - u_h‖ ≤ lam⁻¹ * ‖p_h - S.adjoint (y₀ + S u_h - y_d)‖ := by
  have hcoer := lam_mul_norm_sub_sq_add_le_inner_adjoint_diff S y₀ y_d lam hu hu_h hvi hvi_h
  set e_p := p_h - S.adjoint (y₀ + S u_h - y_d)
  have hsq : lam * ‖u - u_h‖ * ‖u - u_h‖ ≤ ‖e_p‖ * ‖u - u_h‖ := by
    nlinarith [real_inner_le_norm e_p (u - u_h), sq_nonneg ‖S (u - u_h)‖]
  rcases eq_or_lt_of_le (norm_nonneg (u - u_h)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀' hlam]
    exact le_of_mul_le_mul_right hsq hpos

/-- **Observation error estimate** accompanying Hinze's control bound: for `0 < lam`,
`‖S (u - u_h)‖ ≤ ‖p_h - S.adjoint (y₀ + S u_h - y_d)‖ / (2 * Real.sqrt lam)`. -/
theorem norm_obs_sub_le_of_vi (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ} (hlam : 0 < lam)
    {U_ad : Set U} {u u_h p_h : U} (hu : u ∈ U_ad) (hu_h : u_h ∈ U_ad)
    (hvi : ∀ v ∈ U_ad, 0 ≤ ⟪S.adjoint (y₀ + S u - y_d) + lam • u, v - u⟫_ℝ)
    (hvi_h : ∀ v ∈ U_ad, 0 ≤ ⟪p_h + lam • u_h, v - u_h⟫_ℝ) :
    ‖S (u - u_h)‖ ≤ ‖p_h - S.adjoint (y₀ + S u_h - y_d)‖ / (2 * Real.sqrt lam) := by
  have hcoer := lam_mul_norm_sub_sq_add_le_inner_adjoint_diff S y₀ y_d lam hu hu_h hvi hvi_h
  set e_p := p_h - S.adjoint (y₀ + S u_h - y_d)
  have hcs : ⟪e_p, u - u_h⟫_ℝ ≤ ‖e_p‖ * ‖u - u_h‖ := real_inner_le_norm _ _
  have h4lam : 0 < 4 * lam := by linarith
  have hyoung : ‖e_p‖ * ‖u - u_h‖ ≤ lam * ‖u - u_h‖ ^ 2 + ‖e_p‖ ^ 2 / (4 * lam) := by
    have hmul : 4 * lam * (‖e_p‖ * ‖u - u_h‖) ≤ 4 * lam * (lam * ‖u - u_h‖ ^ 2) + ‖e_p‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * lam * ‖u - u_h‖ - ‖e_p‖)]
    have hdiv : 4 * lam * (‖e_p‖ * ‖u - u_h‖) ≤
        4 * lam * (lam * ‖u - u_h‖ ^ 2 + ‖e_p‖ ^ 2 / (4 * lam)) := by
      rw [mul_add, mul_div_cancel₀ _ h4lam.ne']; exact hmul
    exact le_of_mul_le_mul_left hdiv h4lam
  have hS_sq : ‖S (u - u_h)‖ ^ 2 ≤ (‖e_p‖ / (2 * Real.sqrt lam)) ^ 2 := by
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [div_pow, mul_pow, h4, Real.sq_sqrt hlam.le]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hS_sq

/-- **Projected-adjoint variational discretization splitting bound**: if `p_h = P_h w_h` with
`‖P_h (w_h - p_aux)‖ ≤ C_π * ‖w_h - p_aux‖` (e.g., `C_π = 1` for an orthogonal projection), then
`‖u - u_h‖ ≤ lam⁻¹ * (C_π * ‖w_h - p_aux‖ + ‖P_h p_aux - p_aux‖)`. -/
theorem norm_control_sub_le_of_projected_vi (S : U →L[ℝ] Y) (y₀ y_d : Y) {lam : ℝ} (hlam : 0 < lam)
    {U_ad : Set U} {u u_h w_h : U} (P_h : U →L[ℝ] U) {C_π : ℝ} (hu : u ∈ U_ad) (hu_h : u_h ∈ U_ad)
    (hvi : ∀ v ∈ U_ad, 0 ≤ ⟪S.adjoint (y₀ + S u - y_d) + lam • u, v - u⟫_ℝ)
    (hvi_h : ∀ v ∈ U_ad, 0 ≤ ⟪P_h w_h + lam • u_h, v - u_h⟫_ℝ)
    (hP : ‖P_h (w_h - S.adjoint (y₀ + S u_h - y_d))‖ ≤
      C_π * ‖w_h - S.adjoint (y₀ + S u_h - y_d)‖) :
    ‖u - u_h‖ ≤
      lam⁻¹ * (C_π * ‖w_h - S.adjoint (y₀ + S u_h - y_d)‖ +
        ‖P_h (S.adjoint (y₀ + S u_h - y_d)) - S.adjoint (y₀ + S u_h - y_d)‖) := by
  set p_aux := S.adjoint (y₀ + S u_h - y_d)
  have hbase := norm_control_sub_le_of_vi S y₀ y_d hlam hu hu_h hvi hvi_h
  have htri : ‖P_h w_h - p_aux‖ ≤ C_π * ‖w_h - p_aux‖ + ‖P_h p_aux - p_aux‖ := by
    rw [show P_h w_h - p_aux = P_h (w_h - p_aux) + (P_h p_aux - p_aux) by rw [map_sub]; abel]
    linarith [norm_add_le (P_h (w_h - p_aux)) (P_h p_aux - p_aux)]
  exact hbase.trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hlam.le))

/-- One step of the **projected-adjoint fixed-point iteration** `u ↦ P_{U_ad}(-lam⁻¹ • p_h u)`. -/
noncomputable def projectedAdjointStep (U_ad : Set U) (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) (lam : ℝ) (p_h : U → U) (u : U) : U :=
  GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv (-lam⁻¹ • p_h u)

lemma projectedAdjointStep_def (U_ad : Set U) (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) (lam : ℝ) (p_h : U → U) :
    projectedAdjointStep U_ad hne hclosed hconv lam p_h =
      fun u ↦ GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv (-lam⁻¹ • p_h u) :=
  rfl

@[simp, grind =]
lemma projectedAdjointStep_apply (U_ad : Set U) (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) (lam : ℝ) (p_h : U → U) (u : U) :
    projectedAdjointStep U_ad hne hclosed hconv lam p_h u =
      GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv (-lam⁻¹ • p_h u) := rfl

/-- Every iterate of `OptimalControl.projectedAdjointStep` belongs to `U_ad`. -/
theorem projectedAdjointStep_mem (U_ad : Set U) (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) (lam : ℝ) (p_h : U → U) (u : U) :
    projectedAdjointStep U_ad hne hclosed hconv lam p_h u ∈ U_ad :=
  GameTheory.hilbertProjection_mem U_ad hne hclosed.isComplete hconv _

/-- Fixed points of `OptimalControl.projectedAdjointStep` coincide with solutions of the discrete
variational inequality `VI(U_ad, fun v ↦ p_h v + lam • v)` for `0 < lam`. -/
theorem projectedAdjointStep_eq_self_iff_vi {U_ad : Set U} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) {lam : ℝ} (hlam : 0 < lam) (p_h : U → U)
    {u : U} :
    projectedAdjointStep U_ad hne hclosed hconv lam p_h u = u ↔
      GameTheory.IsVariationalInequalitySol U_ad (fun v ↦ p_h v + lam • v) u := by
  rw [GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete hconv
    (inv_pos.mpr hlam), projectedAdjointStep_apply]
  rw [show u - lam⁻¹ • (p_h u + lam • u) = -lam⁻¹ • p_h u by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, neg_smul]; abel]

/-- Lipschitz contraction bound for `OptimalControl.projectedAdjointStep`. -/
theorem norm_projectedAdjointStep_sub_le {U_ad : Set U} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) {lam L_h : ℝ} (hlam : 0 < lam)
    {p_h : U → U} (hLip : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ‖p_h u - p_h v‖ ≤ L_h * ‖u - v‖)
    {u v : U} (hu : u ∈ U_ad) (hv : v ∈ U_ad) :
    ‖projectedAdjointStep U_ad hne hclosed hconv lam p_h u -
        projectedAdjointStep U_ad hne hclosed hconv lam p_h v‖ ≤ (lam⁻¹ * L_h) * ‖u - v‖ := by
  have h1 := (GameTheory.lipschitzWith_one_hilbertProjection U_ad hne hclosed.isComplete
    hconv).dist_le_mul (-lam⁻¹ • p_h u) (-lam⁻¹ • p_h v)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  rw [projectedAdjointStep_apply, projectedAdjointStep_apply]
  calc ‖GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv (-lam⁻¹ • p_h u) -
          GameTheory.hilbertProjection U_ad hne hclosed.isComplete hconv (-lam⁻¹ • p_h v)‖
      ≤ ‖-lam⁻¹ • p_h u - -lam⁻¹ • p_h v‖ := h1
    _ = lam⁻¹ * ‖p_h u - p_h v‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hlam)]
    _ ≤ lam⁻¹ * (L_h * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hLip u hu v hv) (inv_nonneg.mpr hlam.le)
    _ = (lam⁻¹ * L_h) * ‖u - v‖ := by ring

/-- **Projected-adjoint fixed-point convergence theorem**: if `p_h` is `L_h`-Lipschitz on a
nonempty closed convex set `U_ad` (`0 ≤ L_h`) and `lam⁻¹ * L_h < 1` (`0 < lam`), then
`projectedAdjointStep` has a unique fixed point `u_h ∈ U_ad` solving the discrete VI, and iterates
from every `u₀ ∈ U_ad` converge geometrically to `u_h` with rate `lam⁻¹ * L_h`. -/
theorem existsUnique_fixedPoint_projectedAdjointStep {U_ad : Set U} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) {lam L_h : ℝ} (hlam : 0 < lam)
    (hL0 : 0 ≤ L_h) {p_h : U → U}
    (hLip : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ‖p_h u - p_h v‖ ≤ L_h * ‖u - v‖)
    (hcontr : lam⁻¹ * L_h < 1) :
    let Φ := projectedAdjointStep U_ad hne hclosed hconv lam p_h
    ∃ u_h ∈ U_ad, Φ u_h = u_h ∧
      GameTheory.IsVariationalInequalitySol U_ad (fun v ↦ p_h v + lam • v) u_h ∧
      (∀ v ∈ U_ad, Φ v = v → v = u_h) ∧
      ∀ u₀ ∈ U_ad,
        (∀ n : ℕ, ‖Φ^[n] u₀ - u_h‖ ≤ (lam⁻¹ * L_h) ^ n * ‖u₀ - u_h‖) ∧
        Tendsto (fun n ↦ Φ^[n] u₀) atTop (𝓝 u_h) := by
  intro Φ
  have hMaps : MapsTo Φ U_ad U_ad := fun u _ ↦
    projectedAdjointStep_mem U_ad hne hclosed hconv lam p_h u
  have hLip_Φ : ∀ u ∈ U_ad, ∀ v ∈ U_ad, dist (Φ u) (Φ v) ≤ (lam⁻¹ * L_h) * dist u v :=
    fun u hu v hv ↦ by
      simpa only [dist_eq_norm] using
        norm_projectedAdjointStep_sub_le hne hclosed hconv hlam hLip hu hv
  have hq0 : 0 ≤ lam⁻¹ * L_h := mul_nonneg (inv_nonneg.mpr hlam.le) hL0
  obtain ⟨u_h, ⟨hu_h, hfix⟩, huniq⟩ :=
    Dynamics.existsUnique_fixedPoint_fbsm hclosed hne hMaps hLip_Φ hq0 hcontr
  refine ⟨u_h, hu_h, hfix,
    (projectedAdjointStep_eq_self_iff_vi hne hclosed hconv hlam p_h).mp hfix,
    fun v hvK hvfix ↦ huniq v ⟨hvK, hvfix⟩, fun u₀ hu₀ ↦ ⟨fun n ↦ ?_, ?_⟩⟩
  · simpa only [dist_eq_norm] using Dynamics.dist_iterate_fbsm_le hMaps hLip_Φ hq0 hu₀ hu_h hfix n
  · exact Dynamics.tendsto_iterate_fbsm hMaps hLip_Φ hq0 hcontr hu₀ hu_h hfix

end HinzeVariationalDiscretization

/-! ### 6. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` and Finite Measure Spaces -/

section NontrivialWitnesses

/-- Non-self-adjoint skew-perturbed planar operator `(x₀, x₁) ↦ (x₀ - x₁, x₀ + x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewPlanarOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma skewPlanarOp_def :
    skewPlanarOp =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl

@[simp, grind =]
lemma skewPlanarOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    skewPlanarOp x 0 = x 0 - x 1 := by simp [skewPlanarOp_def]

@[simp, grind =]
lemma skewPlanarOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    skewPlanarOp x 1 = x 0 + x 1 := by simp [skewPlanarOp_def]

private lemma adjoint_skewPlanarOp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    skewPlanarOp.adjoint y = WithLp.toLp 2 ![y 0 + y 1, -y 0 + y 1] := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, skewPlanarOp_apply_zero, skewPlanarOp_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `OptimalControl.skewPlanarOp` is genuinely non-self-adjoint. -/
theorem adjoint_skewPlanarOp_ne_self : skewPlanarOp.adjoint ≠ skewPlanarOp := by
  intro h
  have h1 := congrArg (fun T ↦ T (WithLp.toLp 2 ![0, 1]) 0) h
  rw [adjoint_skewPlanarOp_apply, skewPlanarOp_apply_zero] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1; norm_num at h1

private lemma convex_box_fin2 (u_a u_b : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u_a i ≤ u i ∧ u i ≤ u_b i} := by
  intro u hu v hv a b ha hb hab i
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  exact convex_coord_Icc ha hb hab (hu i) (hv i)

/-- Active positive witness for `OptimalControl.IsReducedOptimalControl` on
`EuclideanSpace ℝ (Fin 2)` with the non-self-adjoint operator `skewPlanarOp`, `y₀ = (1, 0)`,
`y_d = (5, 0)`, `lam = 1`, and box `[0, 1] × [-1, 1]`: `u_star = (1, -1)` is optimal with active
box constraints (`∇J_r(u_star) ≠ 0`). -/
theorem witness_isReducedOptimalControl_skewPlanar :
    let u_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let U_ad : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u_a i ≤ u i ∧ u i ≤ u_b i}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let u_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    IsReducedOptimalControl skewPlanarOp y₀ y_d 1 U_ad u_star ∧
      reducedTrackingGrad skewPlanarOp y₀ y_d 1 u_star ≠ 0 := by
  intro u_a u_b U_ad y₀ y_d u_star
  have hgrad : reducedTrackingGrad skewPlanarOp y₀ y_d 1 u_star = WithLp.toLp 2 ![-1, 1] := by
    rw [reducedTrackingGrad_apply, adjoint_skewPlanarOp_apply]
    ext i
    fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, one_smul, skewPlanarOp_apply_zero,
        skewPlanarOp_apply_one, u_star, y₀, y_d, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  refine ⟨(isReducedOptimalControl_iff_vi skewPlanarOp y₀ y_d zero_le_one
    (convex_box_fin2 u_a u_b)).mpr ⟨fun i ↦ by fin_cases i <;> simp [u_a, u_b, u_star], ?_⟩, ?_⟩
  · intro v hv
    rw [hgrad, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, u_star]
    have hv0 := (hv 0).2
    have hv1 := (hv 1).1
    simp only [u_a, u_b, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1; linarith
  · intro h0
    have hval := congrArg (fun v ↦ v 0) (hgrad.symm.trans h0)
    simp at hval

/-- Active negative witness for `OptimalControl.IsReducedOptimalControl`: for the same
`skewPlanarOp` problem on `[0, 1] × [-1, 1]`, `0` is admissible yet strictly suboptimal. -/
theorem witness_not_isReducedOptimalControl_skewPlanar :
    let u_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let U_ad : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u_a i ≤ u i ∧ u i ≤ u_b i}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ U_ad ∧
      ¬ IsReducedOptimalControl skewPlanarOp y₀ y_d 1 U_ad 0 := by
  intro u_a u_b U_ad y₀ y_d
  refine ⟨fun i ↦ by fin_cases i <;> simp [u_a, u_b], fun hopt ↦ ?_⟩
  have hvi := (isReducedOptimalControl_iff_vi skewPlanarOp y₀ y_d zero_le_one
    (convex_box_fin2 u_a u_b)).mp hopt
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have htest := hvi.2 e₀ (fun i ↦ by fin_cases i <;> simp [u_a, u_b, e₀])
  rw [reducedTrackingGrad_apply, adjoint_skewPlanarOp_apply,
    EuclideanSpace.inner_eq_star_dotProduct] at htest
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, one_smul,
    map_zero, add_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, y₀, y_d, e₀] at htest
  norm_num at htest

/-- Positive and negative witnesses for `OptimalControl.IsCoupledOptimalityTriple` on
`EuclideanSpace ℝ (Fin 2)` with `ContinuousLinearMap.planarSkewAdvectionBilin 1`. -/
theorem witness_coupledOptimality_planarSkewAdvection :
    let O := ContinuousLinearMap.planarSkewAdvectionBilin 1
    let C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let y_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∃ u ψ ϑ, IsCoupledOptimalityTriple O C 0 y_d 1 Set.univ u ψ ϑ) ∧
      ¬ IsCoupledOptimalityTriple O C 0 y_d 1 Set.univ 0 0 0 := by
  intro O C y_d
  obtain ⟨⟨u, ψ, ϑ⟩, htriple, -⟩ := existsUnique_coupledOptimality
    (ContinuousLinearMap.isCoercive_planarSkewAdvectionBilin 1) C 0 y_d one_pos
    Set.univ_nonempty isClosed_univ convex_univ
  refine ⟨⟨u, ψ, ϑ, htriple⟩, fun h0 ↦ ?_⟩
  have hadj := h0.2.1 (WithLp.toLp 2 ![1, 0])
  simp only [O, C, ContinuousLinearMap.id_apply, map_zero, zero_sub, inner_neg_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, y_d] at hadj
  norm_num at hadj

/-- Positive and negative membership witnesses for `OptimalControl.lpBoxAdmissible` on the
nontrivial finite measure space `(Fin 2, Measure.dirac 0)` with box `[0, 1] × [-1, 1]`. -/
theorem witness_lpBoxAdmissible_dirac :
    let μ : Measure (Fin 2) := Measure.dirac 0
    let u_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∃ u : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ, u ∈ lpBoxAdmissible μ u_a u_b) ∧
      (∃ u : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ, u ∉ lpBoxAdmissible μ u_a u_b) := by
  intro μ u_a u_b
  refine ⟨nonempty_lpBoxAdmissible μ (fun i ↦ by fin_cases i <;> simp [u_a, u_b]), ?_⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  refine ⟨(memLp_const c).toLp (fun (_ : Fin 2) ↦ c), fun hmem ↦ ?_⟩
  rw [mem_lpBoxAdmissible_iff] at hmem
  have hae : ∀ᵐ x ∂μ, (c 0 : ℝ) ≤ u_b 0 := by
    filter_upwards [hmem, (memLp_const (μ := μ) c).coeFn_toLp] with x hxm hx
    have hle := (hxm 0).2
    rwa [hx] at hle
  have hle : (c 0 : ℝ) ≤ u_b 0 := by
    have hne : (ae μ).NeBot := ae_neBot.mpr (Measure.dirac_ne_zero (a := (0 : Fin 2)))
    exact hae.exists.choose_spec
  simp only [c, u_b, Matrix.cons_val_zero] at hle; norm_num at hle

end NontrivialWitnesses

end OptimalControl
