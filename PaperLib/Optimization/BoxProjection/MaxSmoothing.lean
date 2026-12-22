module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothing Functions for $\max(t, 0)$ and Extended Box Projections

Clarke subdifferential of $t \mapsto \max(t, 0)$, Chen's smoothing framework, all four classical
smoothing kernels, Bian–Chen's five-piece compactly supported quadratic-spline smoothing kernel,
and the induced $C^1$ / $C^{1,1}$ smoothed extended box projections in $\mathbb{R}$ and
`EuclideanSpace ℝ ι`.
-/

@[expose] public section
open Filter Set
open scoped Topology NNReal
namespace BoxProjection
/-! ### Clarke Subdifferential of `t ↦ max t 0` -/
private lemma mem_clarkeSubdiff_max_zero_iff (t : ℝ) (ξ : ℝ →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t ↔
      ∀ x : ℝ, max t 0 + (x - t) * ξ 1 ≤ max x 0 := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max x 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  rw [VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hconv
      (continuous_id.max continuous_const).continuousAt,
    TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.flip_apply, topDualPairing_apply,
    show ξ (x - t) = (x - t) * ξ 1 by simpa [smul_eq_mul] using ξ.map_smul (x - t) (1 : ℝ)]

/-- At the kink `0`, `ξ ∈ ∂_C(max · 0)(0)` if and only if `ξ 1 ∈ [0, 1]`. -/
theorem clarkeSubdiff_max_zero_zero (ξ : ℝ →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.clarkeSubdiff (fun t : ℝ ↦ max t 0) 0 ↔ ξ 1 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_clarkeSubdiff_max_zero_iff, mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ x ↦ ?_⟩
  · have hpos := h 1; have hneg := h (-1)
    simp only [max_self, zero_add, sub_zero, one_mul, neg_mul, max_eq_left zero_le_one,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at hpos hneg
    exact ⟨by linarith, hpos⟩
  · simp only [max_self, zero_add, sub_zero]
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx]; nlinarith
    · rw [max_eq_right hx.le]; nlinarith

/-- At any `t > 0`, `ξ ∈ ∂_C(max · 0)(t)` if and only if `ξ 1 = 1`. -/
theorem clarkeSubdiff_max_zero_of_pos {t : ℝ} (ht : 0 < t) (ξ : ℝ →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t ↔ ξ 1 = 1 := by
  rw [mem_clarkeSubdiff_max_zero_iff]
  refine ⟨fun h ↦ ?_, fun h1 x ↦ ?_⟩
  · have h0 := h 0; have h2 := h (2 * t)
    rw [max_eq_left ht.le, max_self, zero_sub] at h0
    rw [max_eq_left ht.le, max_eq_left (by linarith : (0 : ℝ) ≤ 2 * t)] at h2; nlinarith
  · rw [max_eq_left ht.le, h1, mul_one, add_sub_cancel]; exact le_max_left x 0

/-- At any `t < 0`, `ξ ∈ ∂_C(max · 0)(t)` if and only if `ξ 1 = 0`. -/
theorem clarkeSubdiff_max_zero_of_neg {t : ℝ} (ht : t < 0) (ξ : ℝ →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t ↔ ξ 1 = 0 := by
  rw [mem_clarkeSubdiff_max_zero_iff]
  refine ⟨fun h ↦ ?_, fun h0 x ↦ ?_⟩
  · have h0 := h 0; have h2 := h (2 * t)
    rw [max_eq_right ht.le, max_self, zero_add, zero_sub] at h0
    rw [max_eq_right ht.le, max_eq_right (by linarith : 2 * t ≤ 0), zero_add] at h2; nlinarith
  · rw [max_eq_right ht.le, h0, mul_zero, add_zero]; exact le_max_right x 0

/-! ### Smoothing Functions for `max(t, 0)` and Classical Kernels -/

/-- Chen's smoothing predicate for `t ↦ max t 0` with uniform approximation constant `κ > 0`. -/
def IsMaxZeroSmoothingWith (ψ : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ (∀ μ > 0, ContDiff ℝ 1 (fun t ↦ ψ t μ)) ∧ (∀ t, ∀ μ > 0, |ψ t μ - max t 0| ≤ κ * μ) ∧
    (∀ t : ℝ, ∀ s μ : ℕ → ℝ, Tendsto s atTop (𝓝 t) → (∀ k, 0 < μ k) → Tendsto μ atTop (𝓝 0) →
      ∀ g : ℝ, MapClusterPt g atTop (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k)) →
        g • ContinuousLinearMap.id ℝ ℝ ∈ VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t)

@[simp, grind =] theorem isMaxZeroSmoothingWith_iff {ψ : ℝ → ℝ → ℝ} {κ : ℝ} :
    IsMaxZeroSmoothingWith ψ κ ↔
      0 < κ ∧ (∀ μ > 0, ContDiff ℝ 1 (fun t ↦ ψ t μ)) ∧
        (∀ t, ∀ μ > 0, |ψ t μ - max t 0| ≤ κ * μ) ∧
        (∀ t : ℝ, ∀ s μ : ℕ → ℝ, Tendsto s atTop (𝓝 t) → (∀ k, 0 < μ k) → Tendsto μ atTop (𝓝 0) →
          ∀ g : ℝ, MapClusterPt g atTop (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k)) →
            g • ContinuousLinearMap.id ℝ ℝ ∈
              VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t) := Iff.rfl

/-- Existence of a positive constant `κ` making `ψ` a smoothing function of `t ↦ max t 0`. -/
def IsMaxZeroSmoothing (ψ : ℝ → ℝ → ℝ) : Prop := ∃ κ, IsMaxZeroSmoothingWith ψ κ

@[simp, grind =] theorem isMaxZeroSmoothing_iff {ψ : ℝ → ℝ → ℝ} :
    IsMaxZeroSmoothing ψ ↔ ∃ κ, IsMaxZeroSmoothingWith ψ κ := Iff.rfl

theorem IsMaxZeroSmoothingWith.isMaxZeroSmoothing {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsMaxZeroSmoothingWith ψ κ) : IsMaxZeroSmoothing ψ := ⟨κ, h⟩

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {a : ℝ} (hfg : f a = g a) (hd : f' a = g' a)
    (hf : ∀ x ≤ a, HasDerivAt f (f' x) x) (hg : ∀ x, a ≤ x → HasDerivAt g (g' x) x) (t : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then f x else g x) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with hlt | hEq | hgt
  · rw [ite_eq_left hlt.le]
    exact (hf t hlt.le).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with r hr; exact ite_eq_left (le_of_lt hr))
  · subst hEq; rw [ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨((hasDerivAt_iff_tendsto_slope_left_right.mp (hf t le_rfl)).1).congr'
        (by filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
            simp [slope, ite_eq_left (le_of_lt hr)]),
      ((hasDerivAt_iff_tendsto_slope_left_right.mp ((hg t le_rfl).congr_deriv hd.symm)).2).congr'
        (by filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with r hr
            simp [slope, ite_eq_right (not_le.mpr hr), hfg])⟩
  · rw [ite_eq_right (not_le.mpr hgt)]
    exact (hg t hgt.le).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with r hr; exact ite_eq_right (not_le.mpr hr))

private lemma hasDerivAt_sq_sub (c x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r - c) ^ 2) (2 * (x - c)) x := by
  have h := ((hasDerivAt_id' x).sub_const c).pow 2
  change HasDerivAt (fun r : ℝ ↦ (r - c) ^ 2) _ x at h; exact h.congr_deriv (by ring)

private lemma contDiff_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf x).differentiableAt,
    by rwa [show deriv f = f' from funext fun x ↦ (hf x).deriv]⟩

private lemma gradient_consistency_of_profile {ψ : ℝ → ℝ → ℝ}
    (hneg : ∀ {t : ℝ} {s μ : ℕ → ℝ}, t < 0 → Tendsto s atTop (𝓝 t) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) → Tendsto (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k)) atTop (𝓝 0))
    (hpos : ∀ {t : ℝ} {s μ : ℕ → ℝ}, 0 < t → Tendsto s atTop (𝓝 t) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) → Tendsto (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k)) atTop (𝓝 1))
    (hzero : ∀ {s μ : ℕ → ℝ}, Tendsto s atTop (𝓝 0) → (∀ k, 0 < μ k) → Tendsto μ atTop (𝓝 0) →
      ∀ g : ℝ, MapClusterPt g atTop (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k)) → g ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (s μ : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 t)) (hμ_pos : ∀ k, 0 < μ k)
    (hμ_lim : Tendsto μ atTop (𝓝 0)) (g : ℝ)
    (hg : MapClusterPt g atTop (fun k ↦ deriv (fun x ↦ ψ x (μ k)) (s k))) :
    g • ContinuousLinearMap.id ℝ ℝ ∈ VariationalAnalysis.clarkeSubdiff (fun x : ℝ ↦ max x 0) t := by
  have hcl : ∀ {u : ℕ → ℝ} {a b : ℝ}, Tendsto u atTop (𝓝 a) → MapClusterPt b atTop u → b = a := by
    intro u a b ht hc; by_contra hne
    have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmem := Metric.isClosed_closedBall.mem_of_mapClusterPt hc
      (ht.eventually (Metric.closedBall_mem_nhds a (half_pos hpos)))
    rw [Metric.mem_closedBall, Real.dist_eq] at hmem; linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [clarkeSubdiff_max_zero_of_neg ht]; simpa using hcl (hneg ht hs hμ_pos hμ_lim) hg
  · rw [clarkeSubdiff_max_zero_zero]; simpa using hzero hs hμ_pos hμ_lim g hg
  · rw [clarkeSubdiff_max_zero_of_pos ht]; simpa using hcl (hpos ht hs hμ_pos hμ_lim) hg

private lemma tendsto_exp_neg_div_zero {s μ : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hs : Tendsto s atTop (𝓝 t)) (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun k ↦ Real.exp (-s k / μ k)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k ↦ s k / μ k) atTop atTop := by
    rw [tendsto_atTop]; intro M
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [hs.eventually (Ici_mem_nhds (half_lt_self ht)),
      hμ_lim.eventually (Iic_mem_nhds (div_pos (half_pos ht) hM1))] with k hsk hμk
    rw [le_div_iff₀ (hμ_pos k)]
    have hprod : max M 1 * μ k ≤ t / 2 :=
      (mul_le_mul_of_nonneg_left hμk hM1.le).trans_eq (mul_div_cancel₀ (t / 2) hM1.ne')
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1) (hμ_pos k).le).trans (hprod.trans hsk)
  rw [show (fun k ↦ Real.exp (-s k / μ k)) = fun k ↦ Real.exp (-(s k / μ k)) from
    funext fun k ↦ by rw [neg_div]]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv

/-! #### Classical Kernels: Log-Exp, CHKS, Huber, and Double-Exponential -/

/-- Log-exponential smoothing kernel `ψ₁(t, μ) = t + μ * Real.log (1 + Real.exp (-t / μ))`. -/
noncomputable def logExpMaxZeroSmoothing (t μ : ℝ) : ℝ := t + μ * Real.log (1 + Real.exp (-t / μ))

/-- Definitional unfolding of `logExpMaxZeroSmoothing`. -/
theorem logExpMaxZeroSmoothing_def (t μ : ℝ) :
    logExpMaxZeroSmoothing t μ = t + μ * Real.log (1 + Real.exp (-t / μ)) := rfl

/-- Exact derivative of `logExpMaxZeroSmoothing · μ`: `1 / (1 + Real.exp (-t / μ))`. -/
theorem hasDerivAt_logExpMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun x ↦ logExpMaxZeroSmoothing x μ) (1 / (1 + Real.exp (-t / μ))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / μ) (-(1 / μ)) t := by
    have h := (hasDerivAt_id' t).neg.div_const μ
    change HasDerivAt (fun x : ℝ ↦ -x / μ) _ t at h; exact h.congr_deriv (by ring)
  have hexp := (hasDerivAt_const t (1 : ℝ)).add hlin.exp
  change HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x / μ)) (0 + Real.exp (-t / μ) * -(1 / μ)) t at hexp
  have hall := (hasDerivAt_id' t).add ((hexp.log (by positivity)).const_mul μ)
  change HasDerivAt (fun x ↦ logExpMaxZeroSmoothing x μ) _ t at hall
  refine hall.congr_deriv ?_
  have hμne : μ ≠ 0 := hμ.ne'; have hden : 1 + Real.exp (-t / μ) ≠ 0 := by positivity
  field_simp; ring

/-- The derivative of `logExpMaxZeroSmoothing · μ` lies in `[0, 1]` for all `μ > 0` and `t`. -/
theorem deriv_logExpMaxZeroSmoothing_mem_Icc {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (fun x ↦ logExpMaxZeroSmoothing x μ) t ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_logExpMaxZeroSmoothing hμ t).deriv]
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Real.exp_pos (-t / μ)]) (by positivity)⟩

/-- Uniform `Real.log 2 * μ` error bound for `logExpMaxZeroSmoothing`. -/
theorem abs_logExpMaxZeroSmoothing_sub_max_le (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |logExpMaxZeroSmoothing t μ - max t 0| ≤ Real.log 2 * μ := by
  have hbd : ∀ u ≤ (0 : ℝ), |μ * Real.log (1 + Real.exp u)| ≤ Real.log 2 * μ := fun u hu ↦ by
    rw [abs_of_nonneg (mul_nonneg hμ.le (Real.log_nonneg (by linarith [Real.exp_pos u]))), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hu])) hμ.le
  rcases le_or_gt 0 t with ht | ht
  · rw [logExpMaxZeroSmoothing, max_eq_left ht, add_sub_cancel_left]
    exact hbd (-t / μ) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hμ.le)
  · rw [logExpMaxZeroSmoothing, max_eq_right ht.le, sub_zero]
    have hfac : Real.exp (t / μ) * (1 + Real.exp (-t / μ)) = 1 + Real.exp (t / μ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show t / μ + -t / μ = 0 by ring, Real.exp_zero]; ring
    have hlog := congrArg (fun z ↦ μ * Real.log z) hfac
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, mul_add,
      mul_div_cancel₀ t hμ.ne'] at hlog
    rw [hlog]; exact hbd (t / μ) (div_nonpos_of_nonpos_of_nonneg ht.le hμ.le)

/-- `logExpMaxZeroSmoothing` is a smoothing function of `max(t, 0)` with constant `Real.log 2`. -/
theorem isMaxZeroSmoothingWith_logExpMaxZeroSmoothing :
    IsMaxZeroSmoothingWith logExpMaxZeroSmoothing (Real.log 2) := by
  refine ⟨Real.log_pos one_lt_two, fun μ hμ ↦ contDiff_one_of_hasDerivAt
    (hasDerivAt_logExpMaxZeroSmoothing hμ) (continuous_const.div (continuous_const.add
      (Real.continuous_exp.comp (continuous_neg.div_const μ))) fun _ ↦ by positivity),
    fun t μ hμ ↦ abs_logExpMaxZeroSmoothing_sub_max_le t hμ,
    gradient_consistency_of_profile ?_ ?_ (fun _ hp _ _ hg ↦ isClosed_Icc.mem_of_mapClusterPt hg
      (Eventually.of_forall fun k ↦ deriv_logExpMaxZeroSmoothing_mem_Icc (hp k) _))⟩
  · intro t s μ ht hs hp hl
    rw [show (fun k ↦ deriv (fun x ↦ logExpMaxZeroSmoothing x (μ k)) (s k)) =
        fun k ↦ Real.exp (s k / μ k) / (Real.exp (s k / μ k) + 1) from funext fun k ↦ by
      rw [(hasDerivAt_logExpMaxZeroSmoothing (hp k) (s k)).deriv,
        div_eq_div_iff (by positivity) (by positivity)]
      have hm : Real.exp (s k / μ k) * Real.exp (-s k / μ k) = 1 := by
        rw [← Real.exp_add, show s k / μ k + -s k / μ k = 0 by ring, Real.exp_zero]
      linarith]
    have hexp : Tendsto (fun k ↦ Real.exp (s k / μ k)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_div_zero (neg_pos.mpr ht) hs.neg hp hl
    have hdiv : Tendsto (fun k ↦ Real.exp (s k / μ k) / (Real.exp (s k / μ k) + 1))
        atTop (𝓝 (0 / (0 + 1))) := hexp.div (hexp.add tendsto_const_nhds) (by norm_num)
    simpa using hdiv
  · intro t s μ ht hs hp hl
    rw [show (fun k ↦ deriv (fun x ↦ logExpMaxZeroSmoothing x (μ k)) (s k)) =
      fun k ↦ 1 / (1 + Real.exp (-s k / μ k)) from
      funext fun k ↦ (hasDerivAt_logExpMaxZeroSmoothing (hp k) (s k)).deriv]
    have hdiv : Tendsto (fun k ↦ (1 : ℝ) / (1 + Real.exp (-s k / μ k))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_exp_neg_div_zero ht hs hp hl))
        (by norm_num)
    simpa using hdiv

/-- Chen–Harker–Kanzow–Smale smoothing kernel `ψ₂(t, μ) = (t + √(t² + 4μ²)) / 2`. -/
noncomputable def chksMaxZeroSmoothing (t μ : ℝ) : ℝ := (t + √(t ^ 2 + 4 * μ ^ 2)) / 2

/-- Definitional unfolding of `chksMaxZeroSmoothing`. -/
theorem chksMaxZeroSmoothing_def (t μ : ℝ) :
    chksMaxZeroSmoothing t μ = (t + √(t ^ 2 + 4 * μ ^ 2)) / 2 := rfl

/-- Exact derivative of `chksMaxZeroSmoothing · μ`: `(1 + t / √(t² + 4μ²)) / 2`. -/
theorem hasDerivAt_chksMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun x ↦ chksMaxZeroSmoothing x μ) ((1 + t / √(t ^ 2 + 4 * μ ^ 2)) / 2) t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4 * μ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (4 * μ ^ 2)
  have hall := ((hasDerivAt_id' t).add (hsq.sqrt (by positivity))).div_const 2
  change HasDerivAt (fun x ↦ chksMaxZeroSmoothing x μ) _ t at hall
  refine hall.congr_deriv ?_
  have hsr : √(t ^ 2 + 4 * μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; field_simp

/-- The derivative of `chksMaxZeroSmoothing · μ` lies in `[0, 1]` for all `μ > 0` and `t`. -/
theorem deriv_chksMaxZeroSmoothing_mem_Icc {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (fun x ↦ chksMaxZeroSmoothing x μ) t ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_chksMaxZeroSmoothing hμ t).deriv]
  have hsr : 0 < √(t ^ 2 + 4 * μ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hq : |t / √(t ^ 2 + 4 * μ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsr, div_le_one hsr, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases abs_le.mp hq with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩

/-- Uniform `1 * μ` error bound for `chksMaxZeroSmoothing`. -/
theorem abs_chksMaxZeroSmoothing_sub_max_le (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |chksMaxZeroSmoothing t μ - max t 0| ≤ 1 * μ := by
  have hmax : max t 0 = (t + |t|) / 2 := by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht.le, abs_of_neg ht]; ring
  rw [chksMaxZeroSmoothing, one_mul, hmax, show (t + √(t ^ 2 + 4 * μ ^ 2)) / 2 - (t + |t|) / 2 =
      (√(t ^ 2 + 4 * μ ^ 2) - |t|) / 2 by ring]
  have hge : |t| ≤ √(t ^ 2 + 4 * μ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hle : √(t ^ 2 + 4 * μ ^ 2) ≤ |t| + 2 * μ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [add_sq, sq_abs]; nlinarith [abs_nonneg t]⟩
  rw [abs_of_nonneg (by linarith)]; linarith

/-- `chksMaxZeroSmoothing` is a smoothing function of `max(t, 0)` with constant `1`. -/
theorem isMaxZeroSmoothingWith_chksMaxZeroSmoothing :
    IsMaxZeroSmoothingWith chksMaxZeroSmoothing 1 := by
  have hlim : ∀ {t : ℝ} {s μ : ℕ → ℝ}, t ≠ 0 → Tendsto s atTop (𝓝 t) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) →
      Tendsto (fun k ↦ deriv (fun x ↦ chksMaxZeroSmoothing x (μ k)) (s k))
        atTop (𝓝 ((1 + t / |t|) / 2)) := by
    intro t s μ ht hs hp hl
    rw [show (fun k ↦ deriv (fun x ↦ chksMaxZeroSmoothing x (μ k)) (s k)) =
      fun k ↦ (1 + s k / √(s k ^ 2 + 4 * μ k ^ 2)) / 2 from
      funext fun k ↦ (hasDerivAt_chksMaxZeroSmoothing (hp k) (s k)).deriv]
    have hsr : Tendsto (fun k ↦ √(s k ^ 2 + 4 * μ k ^ 2)) atTop (𝓝 |t|) := by
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hs.pow 2).add ((hl.pow 2).const_mul 4))
      change Tendsto (fun k ↦ √(s k ^ 2 + 4 * μ k ^ 2)) atTop (𝓝 (√(t ^ 2 + 4 * 0 ^ 2))) at h2
      simpa [Real.sqrt_sq_eq_abs] using h2
    exact (tendsto_const_nhds.add (hs.div hsr (abs_ne_zero.mpr ht))).div_const 2
  refine ⟨zero_lt_one, fun μ hμ ↦ contDiff_one_of_hasDerivAt (hasDerivAt_chksMaxZeroSmoothing hμ)
    ((continuous_const.add (continuous_id.div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 + 4 * μ ^ 2)).ne')).div_const 2),
    fun t μ hμ ↦ abs_chksMaxZeroSmoothing_sub_max_le t hμ,
    gradient_consistency_of_profile
      (fun ht hs hp hl ↦ by
        simpa [abs_of_neg ht, div_neg, div_self ht.ne] using hlim ht.ne hs hp hl)
      (fun ht hs hp hl ↦ by
        simpa [abs_of_pos ht, div_self ht.ne', show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
          hlim ht.ne' hs hp hl)
      (fun _ hp _ _ hg ↦ isClosed_Icc.mem_of_mapClusterPt hg
        (Eventually.of_forall fun k ↦ deriv_chksMaxZeroSmoothing_mem_Icc (hp k) _))⟩

/-- Huber piecewise quadratic smoothing kernel of `t ↦ max t 0`. -/
noncomputable def huberMaxZeroSmoothing (t μ : ℝ) : ℝ :=
  if |t| > μ then max 0 t else (t + μ) ^ 2 / (4 * μ)

/-- Definitional unfolding of `huberMaxZeroSmoothing`. -/
theorem huberMaxZeroSmoothing_def (t μ : ℝ) :
    huberMaxZeroSmoothing t μ = if |t| > μ then max 0 t else (t + μ) ^ 2 / (4 * μ) := rfl

/-- Exact derivative of `huberMaxZeroSmoothing · μ`. -/
theorem hasDerivAt_huberMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun x ↦ huberMaxZeroSmoothing x μ)
      (if t ≤ -μ then 0 else if t ≤ μ then (t + μ) / (2 * μ) else 1) t := by
  rw [show (fun x ↦ huberMaxZeroSmoothing x μ) =
      fun x ↦ if x ≤ -μ then 0 else if x ≤ μ then (x + μ) ^ 2 / (4 * μ) else x from
    funext fun x ↦ by
      rw [huberMaxZeroSmoothing]; by_cases h1 : x ≤ -μ
      · rw [ite_eq_left h1]; split_ifs with hgt
        · exact max_eq_left (by linarith)
        · rw [le_antisymm h1 (abs_le.mp (not_lt.mp hgt)).1]; ring
      · rw [ite_eq_right h1]; by_cases h2 : x ≤ μ
        · rw [ite_eq_left h2, ite_eq_right (not_lt.mpr (abs_le.mpr ⟨(not_le.mp h1).le, h2⟩))]
        · rw [ite_eq_right h2, ite_eq_left (lt_of_lt_of_le (not_le.mp h2) (le_abs_self x)),
            max_eq_right (by linarith)]]
  have hmid : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ (r + μ) ^ 2 / (4 * μ)) ((x + μ) / (2 * μ)) x :=
    fun x ↦ ((by simpa [sub_neg_eq_add] using hasDerivAt_sq_sub (-μ) x :
      HasDerivAt (fun r : ℝ ↦ (r + μ) ^ 2) (2 * (x + μ)) x).div_const (4 * μ)).congr_deriv
      (by field_simp [hμ.ne']; ring)
  have hright := hasDerivAt_if_le (by field_simp [hμ.ne']; ring) (by field_simp [hμ.ne']; ring)
    (fun x _ ↦ hmid x) (fun x _ ↦ hasDerivAt_id' x)
  exact hasDerivAt_if_le (by rw [ite_eq_left (by linarith)]; ring)
    (by rw [ite_eq_left (by linarith)]; ring)
    (fun x _ ↦ hasDerivAt_const x (0 : ℝ)) (fun x _ ↦ hright x) t

/-- The derivative of `huberMaxZeroSmoothing · μ` lies in `[0, 1]` for all `μ > 0` and `t`. -/
theorem deriv_huberMaxZeroSmoothing_mem_Icc {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (fun x ↦ huberMaxZeroSmoothing x μ) t ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_huberMaxZeroSmoothing hμ t).deriv]; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Uniform `(1 / 4) * μ` error bound for `huberMaxZeroSmoothing`. -/
theorem abs_huberMaxZeroSmoothing_sub_max_le (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |huberMaxZeroSmoothing t μ - max t 0| ≤ (1 / 4 : ℝ) * μ := by
  rw [huberMaxZeroSmoothing]; split_ifs with hgt
  · rw [max_comm, sub_self, abs_zero]; positivity
  · rcases abs_le.mp (not_lt.mp hgt) with ⟨hlo, hhi⟩
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, show (t + μ) ^ 2 / (4 * μ) - t = (μ - t) ^ 2 / (4 * μ) by
          field_simp [hμ.ne']; ring,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_le_iff₀ (by positivity)]
      nlinarith
    · rw [max_eq_right ht.le, sub_zero,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_le_iff₀ (by positivity)]
      nlinarith

/-- `huberMaxZeroSmoothing` is a smoothing function of `max(t, 0)` with constant `1 / 4`. -/
theorem isMaxZeroSmoothingWith_huberMaxZeroSmoothing :
    IsMaxZeroSmoothingWith huberMaxZeroSmoothing (1 / 4) := by
  refine ⟨by norm_num, fun μ hμ ↦ contDiff_one_of_hasDerivAt (hasDerivAt_huberMaxZeroSmoothing hμ)
    (Continuous.if_le continuous_const
      (Continuous.if_le ((continuous_id.add continuous_const).div_const (2 * μ))
        continuous_const continuous_id continuous_const fun x hx ↦ by
          rw [hx]; field_simp [hμ.ne']; ring)
      continuous_id continuous_const fun x hx ↦ by simp [hx, le_of_lt (by linarith : -μ < μ)]),
    fun t μ hμ ↦ abs_huberMaxZeroSmoothing_sub_max_le t hμ,
    gradient_consistency_of_profile ?_ ?_ (fun _ hp _ _ hg ↦
      isClosed_Icc.mem_of_mapClusterPt hg (Eventually.of_forall fun k ↦
        deriv_huberMaxZeroSmoothing_mem_Icc (hp k) _))⟩
  · intro t s μ ht hs hp hl; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (Iio_mem_nhds (by linarith : t < t / 2)),
      hl.eventually (Iio_mem_nhds (by linarith : 0 < -t / 2))] with k hsk hμk
    rw [(hasDerivAt_huberMaxZeroSmoothing (hp k) (s k)).deriv,
      ite_eq_left (by linarith : s k ≤ -μ k)]
  · intro t s μ ht hs hp hl; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (Ioi_mem_nhds (by linarith : t / 2 < t)),
      hl.eventually (Iio_mem_nhds (by linarith : 0 < t / 2))] with k hsk hμk
    have := hp k
    rw [(hasDerivAt_huberMaxZeroSmoothing this (s k)).deriv,
      ite_eq_right (by linarith : ¬ s k ≤ -μ k), ite_eq_right (by linarith : ¬ s k ≤ μ k)]

/-- Double-exponential smoothing kernel of `t ↦ max t 0`. -/
noncomputable def doubleExpMaxZeroSmoothing (t μ : ℝ) : ℝ :=
  if 0 < t then t + (μ / 2) * Real.exp (-t / μ) else (μ / 2) * Real.exp (t / μ)

/-- Definitional unfolding of `doubleExpMaxZeroSmoothing`. -/
theorem doubleExpMaxZeroSmoothing_def (t μ : ℝ) :
    doubleExpMaxZeroSmoothing t μ =
      if 0 < t then t + (μ / 2) * Real.exp (-t / μ) else (μ / 2) * Real.exp (t / μ) := rfl

/-- Exact derivative of `doubleExpMaxZeroSmoothing · μ`. -/
theorem hasDerivAt_doubleExpMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun x ↦ doubleExpMaxZeroSmoothing x μ)
      (if 0 < t then 1 - Real.exp (-t / μ) / 2 else Real.exp (t / μ) / 2) t := by
  have hneg : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ (μ / 2) * Real.exp (r / μ))
      (Real.exp (x / μ) / 2) x := fun x ↦ by
    have h := (((hasDerivAt_id' x).div_const μ).exp).const_mul (μ / 2)
    change HasDerivAt (fun r : ℝ ↦ (μ / 2) * Real.exp (r / μ)) _ x at h
    exact h.congr_deriv (by field_simp [hμ.ne'])
  have hpos : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ r + (μ / 2) * Real.exp (-r / μ))
      (1 - Real.exp (-x / μ) / 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / μ) (-1 / μ) x := by
      have h := (hasDerivAt_id' x).neg.div_const μ
      change HasDerivAt (fun r : ℝ ↦ -r / μ) _ x at h; exact h
    have h2 := (hasDerivAt_id' x).add (hlin.exp.const_mul (μ / 2))
    change HasDerivAt (fun r : ℝ ↦ r + (μ / 2) * Real.exp (-r / μ)) _ x at h2
    exact h2.congr_deriv (by field_simp [hμ.ne']; ring)
  rw [show (fun x ↦ doubleExpMaxZeroSmoothing x μ) =
      fun x ↦ if x ≤ 0 then (μ / 2) * Real.exp (x / μ) else x + (μ / 2) * Real.exp (-x / μ) from
      funext fun x ↦ by rw [doubleExpMaxZeroSmoothing]; by_cases hx : 0 < x <;> simp [hx, not_le],
    show (if 0 < t then 1 - Real.exp (-t / μ) / 2 else Real.exp (t / μ) / 2) =
      if t ≤ 0 then Real.exp (t / μ) / 2 else 1 - Real.exp (-t / μ) / 2 by
      by_cases ht : 0 < t <;> simp [ht, not_le]]
  exact hasDerivAt_if_le (by simp) (by norm_num) (fun x _ ↦ hneg x) (fun x _ ↦ hpos x) t

/-- The derivative of `doubleExpMaxZeroSmoothing · μ` lies in `[0, 1]` for all `μ > 0` and `t`. -/
theorem deriv_doubleExpMaxZeroSmoothing_mem_Icc {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (fun x ↦ doubleExpMaxZeroSmoothing x μ) t ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_doubleExpMaxZeroSmoothing hμ t).deriv]; split_ifs with ht
  · have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hμ.le)
    exact ⟨by linarith [Real.exp_pos (-t / μ)], by linarith [Real.exp_pos (-t / μ)]⟩
  · have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hμ.le)
    exact ⟨by linarith [Real.exp_pos (t / μ)], by linarith [Real.exp_pos (t / μ)]⟩

/-- Uniform `(1 / 2) * μ` error bound for `doubleExpMaxZeroSmoothing`. -/
theorem abs_doubleExpMaxZeroSmoothing_sub_max_le (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |doubleExpMaxZeroSmoothing t μ - max t 0| ≤ (1 / 2 : ℝ) * μ := by
  rw [doubleExpMaxZeroSmoothing]; split_ifs with ht
  · rw [max_eq_left ht.le, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hμ.le)
    nlinarith
  · rw [max_eq_right (not_lt.mp ht), sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hμ.le)
    nlinarith

/-- `doubleExpMaxZeroSmoothing` is a smoothing function of `max(t, 0)` with constant `1 / 2`. -/
theorem isMaxZeroSmoothingWith_doubleExpMaxZeroSmoothing :
    IsMaxZeroSmoothingWith doubleExpMaxZeroSmoothing (1 / 2) := by
  refine ⟨by norm_num, fun μ hμ ↦ contDiff_one_of_hasDerivAt
    (f' := fun x ↦ if x ≤ 0 then Real.exp (x / μ) / 2 else 1 - Real.exp (-x / μ) / 2)
    (fun x ↦ (hasDerivAt_doubleExpMaxZeroSmoothing hμ x).congr_deriv
      (by by_cases hx : 0 < x <;> simp [hx, not_le]))
    (Continuous.if_le ((Real.continuous_exp.comp (continuous_id.div_const μ)).div_const 2)
      (continuous_const.sub ((Real.continuous_exp.comp (continuous_neg.div_const μ)).div_const 2))
      continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num),
    fun t μ hμ ↦ abs_doubleExpMaxZeroSmoothing_sub_max_le t hμ,
    gradient_consistency_of_profile ?_ ?_ (fun _ hp _ _ hg ↦
      isClosed_Icc.mem_of_mapClusterPt hg (Eventually.of_forall fun k ↦
        deriv_doubleExpMaxZeroSmoothing_mem_Icc (hp k) _))⟩
  · intro t s μ ht hs hp hl
    have hexp : Tendsto (fun k ↦ Real.exp (s k / μ k)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_div_zero (neg_pos.mpr ht) hs.neg hp hl
    have hlim : Tendsto (fun k ↦ Real.exp (s k / μ k) / 2) atTop (𝓝 0) := by
      simpa using hexp.div_const 2
    refine hlim.congr' ?_
    filter_upwards [hs.eventually (Iio_mem_nhds ht)] with k hsk
    rw [(hasDerivAt_doubleExpMaxZeroSmoothing (hp k) (s k)).deriv,
      ite_eq_right (not_lt.mpr hsk.le)]
  · intro t s μ ht hs hp hl
    have hlim : Tendsto (fun k ↦ 1 - Real.exp (-s k / μ k) / 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_exp_neg_div_zero ht hs hp hl).div_const 2)
    refine hlim.congr' ?_
    filter_upwards [hs.eventually (Ioi_mem_nhds ht)] with k hsk
    rw [(hasDerivAt_doubleExpMaxZeroSmoothing (hp k) (s k)).deriv, ite_eq_left hsk]

/-! ### Bian–Chen Five-Piece Quadratic Spline Smoothing -/

/-- Bian–Chen five-piece compactly supported quadratic-spline smoothing of `t ↦ max t 0`: agrees
identically with `max t 0` for `t ≤ 0` and `t ≥ μ + 2√μ`. -/
noncomputable def splineMaxZeroSmoothing (t μ : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ μ then t ^ 2 / (2 * μ)
  else if t ≤ μ + √μ then (t - μ) ^ 2 / 4 + t - μ / 2
  else if t ≤ μ + 2 * √μ then -(t - μ - 2 * √μ) ^ 2 / 4 + t else t

/-- Definitional unfolding of `splineMaxZeroSmoothing`. -/
theorem splineMaxZeroSmoothing_def (t μ : ℝ) :
    splineMaxZeroSmoothing t μ =
      if t ≤ 0 then 0 else if t ≤ μ then t ^ 2 / (2 * μ)
      else if t ≤ μ + √μ then (t - μ) ^ 2 / 4 + t - μ / 2
      else if t ≤ μ + 2 * √μ then -(t - μ - 2 * √μ) ^ 2 / 4 + t else t := rfl

/-- Explicit continuous piecewise-linear derivative of `splineMaxZeroSmoothing · μ`. -/
noncomputable def splineMaxZeroSmoothingDeriv (t μ : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ μ then t / μ else if t ≤ μ + √μ then (t - μ) / 2 + 1
  else if t ≤ μ + 2 * √μ then -(t - μ - 2 * √μ) / 2 + 1 else 1

/-- Definitional unfolding of `splineMaxZeroSmoothingDeriv`. -/
theorem splineMaxZeroSmoothingDeriv_def (t μ : ℝ) :
    splineMaxZeroSmoothingDeriv t μ =
      if t ≤ 0 then 0 else if t ≤ μ then t / μ else if t ≤ μ + √μ then (t - μ) / 2 + 1
      else if t ≤ μ + 2 * √μ then -(t - μ - 2 * √μ) / 2 + 1 else 1 := rfl

/-- Exact agreement `splineMaxZeroSmoothing t μ = max t 0` for `t ≤ 0`. -/
theorem splineMaxZeroSmoothing_eq_max_of_le_zero {t : ℝ} (ht : t ≤ 0) (μ : ℝ) :
    splineMaxZeroSmoothing t μ = max t 0 := by
  rw [splineMaxZeroSmoothing, ite_eq_left ht, max_eq_right ht]

/-- Exact agreement `splineMaxZeroSmoothing t μ = max t 0` for `t ≥ μ + 2√μ` (`μ > 0`). -/
theorem splineMaxZeroSmoothing_eq_max_of_ge {μ : ℝ} (hμ : 0 < μ) {t : ℝ}
    (ht : μ + 2 * √μ ≤ t) : splineMaxZeroSmoothing t μ = max t 0 := by
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ
  rw [splineMaxZeroSmoothing, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), max_eq_left (by linarith)]
  split_ifs with hle
  · rw [le_antisymm hle ht]; ring
  · rfl

/-- Exact pointwise derivative `HasDerivAt` of `splineMaxZeroSmoothing · μ` for all `μ > 0`. -/
theorem hasDerivAt_splineMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun x ↦ splineMaxZeroSmoothing x μ) (splineMaxZeroSmoothingDeriv t μ) t := by
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ; have hsqμ : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hp1 : ∀ x, HasDerivAt (fun r : ℝ ↦ r ^ 2 / (2 * μ)) (x / μ) x := fun x ↦
    ((hasDerivAt_pow 2 x).div_const (2 * μ)).congr_deriv (by field_simp [hμ.ne']; ring)
  have hp2 : ∀ x, HasDerivAt (fun r : ℝ ↦ (r - μ) ^ 2 / 4 + r - μ / 2) ((x - μ) / 2 + 1) x :=
    fun x ↦ by
      have h := (((hasDerivAt_sq_sub μ x).div_const 4).add (hasDerivAt_id' x)).sub_const (μ / 2)
      change HasDerivAt (fun r : ℝ ↦ (r - μ) ^ 2 / 4 + r - μ / 2) _ x at h
      exact h.congr_deriv (by ring)
  have hp3 : ∀ x, HasDerivAt (fun r : ℝ ↦ -(r - μ - 2 * √μ) ^ 2 / 4 + r)
      (-(x - μ - 2 * √μ) / 2 + 1) x := fun x ↦ by
    have hsq : HasDerivAt (fun r : ℝ ↦ (r - μ - 2 * √μ) ^ 2) (2 * (x - μ - 2 * √μ)) x := by
      simpa [sub_add_eq_sub_sub] using hasDerivAt_sq_sub (μ + 2 * √μ) x
    have h := (hsq.neg.div_const 4).add (hasDerivAt_id' x)
    change HasDerivAt (fun r : ℝ ↦ -(r - μ - 2 * √μ) ^ 2 / 4 + r) _ x at h
    exact h.congr_deriv (by ring)
  have h34 := hasDerivAt_if_le (a := μ + 2 * √μ) (by ring) (by ring)
    (fun x _ ↦ hp3 x) (fun x _ ↦ hasDerivAt_id' x)
  have h23 := hasDerivAt_if_le (a := μ + √μ)
    (by rw [ite_eq_left (by linarith)]; nlinarith [sq_nonneg √μ])
    (by rw [ite_eq_left (by linarith)]; ring) (fun x _ ↦ hp2 x) (fun x _ ↦ h34 x)
  have h12 := hasDerivAt_if_le (a := μ)
    (by rw [ite_eq_left (by linarith)]; field_simp [hμ.ne']; ring)
    (by rw [ite_eq_left (by linarith), div_self hμ.ne']; ring) (fun x _ ↦ hp1 x) (fun x _ ↦ h23 x)
  exact hasDerivAt_if_le (a := 0) (by rw [ite_eq_left hμ.le]; ring)
    (by rw [ite_eq_left hμ.le, zero_div]) (fun x _ ↦ hasDerivAt_const x (0 : ℝ))
    (fun x _ ↦ h12 x) t

theorem deriv_splineMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (fun x ↦ splineMaxZeroSmoothing x μ) t = splineMaxZeroSmoothingDeriv t μ :=
  (hasDerivAt_splineMaxZeroSmoothing hμ t).deriv

/-- Uniform `μ / 2` error bound for `splineMaxZeroSmoothing` valid for all `t : ℝ` and `μ > 0`. -/
theorem abs_splineMaxZeroSmoothing_sub_max_le (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |splineMaxZeroSmoothing t μ - max t 0| ≤ μ / 2 := by
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ; have hsq : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [splineMaxZeroSmoothing]; split_ifs with h0 h1 h2 h3
  · rw [max_eq_right h0, sub_self, abs_zero]; positivity
  · rw [max_eq_left (not_le.mp h0).le,
      show t ^ 2 / (2 * μ) - t = -(t * (2 * μ - t)) / (2 * μ) by field_simp [hμ.ne']; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * μ),
      abs_of_pos (mul_pos (not_le.mp h0) (by linarith)), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - μ)]
  · rw [max_eq_left (by linarith : 0 ≤ t),
      show (t - μ) ^ 2 / 4 + t - μ / 2 - t = (t - μ) ^ 2 / 4 - μ / 2 by ring]
    have := (pow_le_pow_left₀ (by linarith) (by linarith : t - μ ≤ √μ) 2).trans_eq hsq
    rw [abs_of_nonpos (by linarith)]; linarith [sq_nonneg (t - μ)]
  · rw [max_eq_left (by linarith : 0 ≤ t),
      show -(t - μ - 2 * √μ) ^ 2 / 4 + t - t = -((t - μ - 2 * √μ) ^ 2 / 4) by ring,
      abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
    have := (pow_le_pow_left₀ (by linarith) (by linarith : μ + 2 * √μ - t ≤ √μ) 2).trans_eq hsq
    linarith [show (t - μ - 2 * √μ) ^ 2 = (μ + 2 * √μ - t) ^ 2 by ring]
  · rw [max_eq_left (by linarith : 0 ≤ t), sub_self, abs_zero]; positivity

/-- Sharp range bound for `splineMaxZeroSmoothingDeriv t μ`: lies in `[0, 1 + √μ / 2]`. -/
theorem splineMaxZeroSmoothingDeriv_mem_Icc {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    splineMaxZeroSmoothingDeriv t μ ∈ Icc 0 (1 + √μ / 2) := by
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ
  rw [splineMaxZeroSmoothingDeriv]; split_ifs with h0 h1 h2 h3
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨div_nonneg (not_le.mp h0).le hμ.le, ((div_le_one hμ).mpr h1).trans (by linarith)⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_le_one, by linarith⟩

private lemma splineMaxZeroSmoothingDeriv_eq_ramp_add_hat {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    splineMaxZeroSmoothingDeriv t μ =
      max (min (t / μ) 1) 0 + max ((√μ - |t - μ - √μ|) / 2) 0 := by
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ
  rw [splineMaxZeroSmoothingDeriv]; split_ifs with h0 h1 h2 h3
  · have hq : t / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hμ.le
    rw [min_eq_left (hq.trans zero_le_one), max_eq_right hq,
      abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left ((div_le_one hμ).mpr h1), max_eq_left (div_nonneg (not_le.mp h0).le hμ.le),
      abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right ((one_le_div hμ).mpr (not_le.mp h1).le), max_eq_left zero_le_one,
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right ((one_le_div hμ).mpr (by linarith)), max_eq_left zero_le_one,
      abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right ((one_le_div hμ).mpr (by linarith)), max_eq_left zero_le_one,
      abs_of_pos (by linarith), max_eq_right (by linarith)]; ring

/-- Global `C¹` regularity of `splineMaxZeroSmoothing · μ` for every `μ > 0`. -/
theorem contDiff_one_splineMaxZeroSmoothing {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun t ↦ splineMaxZeroSmoothing t μ) :=
  contDiff_one_of_hasDerivAt (hasDerivAt_splineMaxZeroSmoothing hμ) <| by
    rw [show (fun x ↦ splineMaxZeroSmoothingDeriv x μ) =
        fun x ↦ max (min (x / μ) 1) 0 + max ((√μ - |x - μ - √μ|) / 2) 0 from
      funext (splineMaxZeroSmoothingDeriv_eq_ramp_add_hat hμ)]; fun_prop

/-- Sharp pointwise Lipschitz bound for `splineMaxZeroSmoothingDeriv · μ` on `ℝ` (`μ > 0`). -/
theorem abs_splineMaxZeroSmoothingDeriv_sub_le {μ : ℝ} (hμ : 0 < μ) (t₁ t₂ : ℝ) :
    |splineMaxZeroSmoothingDeriv t₁ μ - splineMaxZeroSmoothingDeriv t₂ μ| ≤
      max (1 / μ) (1 / 2) * |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · simpa [abs_sub_comm] using this t₂ t₁ (le_of_not_ge hle)
  let L := max (1 / μ) (1 / 2); let g := fun z ↦ splineMaxZeroSmoothingDeriv z μ
  have hsr : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hleft : ∀ x ≤ μ, ∀ y ≤ μ, |g x - g y| ≤ L * |x - y| := fun x hx y hy ↦ by
    have h0 : ∀ z ≤ μ, max ((√μ - |z - μ - √μ|) / 2) 0 = 0 := fun z hz ↦ by
      rw [abs_of_neg (by linarith : z - μ - √μ < 0)]; exact max_eq_right (by linarith)
    simp only [g, splineMaxZeroSmoothingDeriv_eq_ramp_add_hat hμ, h0 x hx, h0 y hy, add_zero]
    have hclip : |max (min (x / μ) 1) 0 - max (min (y / μ) 1) 0| ≤ |x / μ - y / μ| := by
      simpa only [extendedScalarBoxProj_coe_coe] using
        abs_extendedScalarBoxProj_sub_le ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) (x / μ) (y / μ)
    have hq : |x / μ - y / μ| = (1 / μ) * |x - y| := by
      rw [← sub_div, abs_div, abs_of_pos hμ, one_div_mul_eq_div]
    exact (hclip.trans_eq hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hright : ∀ x, μ ≤ x → ∀ y, μ ≤ y → |g x - g y| ≤ L * |x - y| := fun x hx y hy ↦ by
    simp only [g, splineMaxZeroSmoothingDeriv_eq_ramp_add_hat hμ,
      min_eq_right ((one_le_div hμ).mpr hx), min_eq_right ((one_le_div hμ).mpr hy),
      max_eq_left zero_le_one, add_sub_add_left_eq_sub]
    have hm : |max ((√μ - |x - μ - √μ|) / 2) 0 - max ((√μ - |y - μ - √μ|) / 2) 0| ≤
        |(√μ - |x - μ - √μ|) / 2 - (√μ - |y - μ - √μ|) / 2| := by
      simpa using
        abs_max_sub_max_le_max ((√μ - |x - μ - √μ|) / 2) 0 ((√μ - |y - μ - √μ|) / 2) 0
    have hd : |(√μ - |x - μ - √μ|) / 2 - (√μ - |y - μ - √μ|) / 2| ≤ (1 / 2) * |x - y| := by
      have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [show (√μ - |x - μ - √μ|) / 2 - (√μ - |y - μ - √μ|) / 2 =
          (|y - μ - √μ| - |x - μ - √μ|) / 2 by ring, abs_div, h2, abs_sub_comm]
      have ha := abs_abs_sub_abs_le_abs_sub (x - μ - √μ) (y - μ - √μ)
      rw [show (x - μ - √μ) - (y - μ - √μ) = x - y by ring] at ha; linarith
    exact (hm.trans hd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  rcases le_total t₂ μ with ht₂ | ht₂
  · exact hleft t₁ (hle.trans ht₂) t₂ ht₂
  · rcases le_total t₁ μ with ht₁ | ht₁
    · calc |g t₁ - g t₂| ≤ |g t₁ - g μ| + |g μ - g t₂| := abs_sub_le _ _ _
        _ ≤ L * |t₁ - μ| + L * |μ - t₂| :=
            add_le_add (hleft t₁ ht₁ μ le_rfl) (hright μ le_rfl t₂ ht₂)
        _ = L * |t₁ - t₂| := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht₁), abs_of_nonpos (sub_nonpos.mpr ht₂),
              abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · exact hright t₁ ht₁ t₂ ht₂

/-- Global `LipschitzWith (max (1 / μ) (1 / 2))` regularity of `splineMaxZeroSmoothingDeriv · μ`. -/
theorem lipschitzWith_splineMaxZeroSmoothingDeriv {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (NNReal.mk (max (1 / μ) (1 / 2)) (by positivity))
      (fun t ↦ splineMaxZeroSmoothingDeriv t μ) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    simpa [Real.dist_eq] using abs_splineMaxZeroSmoothingDeriv_sub_le hμ t₁ t₂

/-- Specialized `1 / μ`-Lipschitz bound for `splineMaxZeroSmoothingDeriv · μ` (`0 < μ ≤ 1`). -/
theorem lipschitzWith_splineMaxZeroSmoothingDeriv_of_le_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    LipschitzWith (NNReal.mk (1 / μ) (by positivity))
      (fun t ↦ splineMaxZeroSmoothingDeriv t μ) := by
  have hmax : max (1 / μ) (1 / 2 : ℝ) = 1 / μ :=
    max_eq_left (by have := (one_le_div hμ0).mpr hμ1; linarith)
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have h := abs_splineMaxZeroSmoothingDeriv_sub_le hμ0 t₁ t₂
  rw [hmax] at h; simpa [Real.dist_eq] using h

/-- `splineMaxZeroSmoothing` is a smoothing function of `max(t, 0)` with constant `1 / 2`. -/
theorem isMaxZeroSmoothingWith_splineMaxZeroSmoothing :
    IsMaxZeroSmoothingWith splineMaxZeroSmoothing (1 / 2) := by
  refine ⟨by norm_num, fun μ hμ ↦ contDiff_one_splineMaxZeroSmoothing hμ, fun t μ hμ ↦ by
      simpa [div_eq_mul_inv, mul_comm] using abs_splineMaxZeroSmoothing_sub_max_le t hμ,
    gradient_consistency_of_profile ?_ ?_ ?_⟩
  · intro t s μ ht hs hp _; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (Iio_mem_nhds ht)] with k hsk
    rw [deriv_splineMaxZeroSmoothing (hp k), splineMaxZeroSmoothingDeriv, ite_eq_left hsk.le]
  · intro t s μ ht hs hp hl
    have hsr : Tendsto (fun k ↦ μ k + 2 * √(μ k)) atTop (𝓝 0) := by
      simpa using hl.add ((Real.continuous_sqrt.tendsto 0 |>.comp hl).const_mul 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (Ioi_mem_nhds (half_lt_self ht)),
      hsr.eventually (Iio_mem_nhds (half_pos ht))] with k hsk hμk
    have := Real.sqrt_pos.mpr (hp k)
    rw [deriv_splineMaxZeroSmoothing (hp k), splineMaxZeroSmoothingDeriv,
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  · intro s μ _ hp hl g hg
    refine ⟨isClosed_Ici.mem_of_mapClusterPt hg (Eventually.of_forall fun k ↦ by
        rw [deriv_splineMaxZeroSmoothing (hp k)]
        exact (splineMaxZeroSmoothingDeriv_mem_Icc (hp k) (s k)).1),
      le_of_forall_pos_le_add fun ε hε ↦ isClosed_Iic.mem_of_mapClusterPt hg ?_⟩
    have hsr : Tendsto (fun k ↦ √(μ k) / 2) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hl).div_const 2
    filter_upwards [hsr.eventually (Iio_mem_nhds hε)] with k hk
    rw [deriv_splineMaxZeroSmoothing (hp k)]
    exact (splineMaxZeroSmoothingDeriv_mem_Icc (hp k) (s k)).2.trans (by linarith)

/-! ### Smoothed Extended Box Projections -/

/-- Smoothed scalar projection onto `[a, b]` induced by a smoothing kernel `ψ` of `max(·, 0)`. -/
def smoothedScalarBoxProj (ψ : ℝ → ℝ → ℝ) (a b : EReal) (t μ : ℝ) : ℝ :=
  match a, b with
  | ⊥, ⊤ => t | (r : ℝ), ⊤ => r + ψ (t - r) μ | ⊥, (s : ℝ) => s - ψ (s - t) μ
  | (r : ℝ), (s : ℝ) => r + ψ (t - r) μ - ψ (t - s) μ | ⊤, _ => 0 | _, ⊥ => 0

@[simp, grind =] theorem smoothedScalarBoxProj_bot_top (ψ : ℝ → ℝ → ℝ) (t μ : ℝ) :
    smoothedScalarBoxProj ψ ⊥ ⊤ t μ = t := rfl

@[simp, grind =] theorem smoothedScalarBoxProj_coe_top (ψ : ℝ → ℝ → ℝ) (r t μ : ℝ) :
    smoothedScalarBoxProj ψ (r : EReal) ⊤ t μ = r + ψ (t - r) μ := rfl

@[simp, grind =] theorem smoothedScalarBoxProj_bot_coe (ψ : ℝ → ℝ → ℝ) (s t μ : ℝ) :
    smoothedScalarBoxProj ψ ⊥ (s : EReal) t μ = s - ψ (s - t) μ := rfl

@[simp, grind =] theorem smoothedScalarBoxProj_coe_coe (ψ : ℝ → ℝ → ℝ) (r s t μ : ℝ) :
    smoothedScalarBoxProj ψ (r : EReal) (s : EReal) t μ = r + ψ (t - r) μ - ψ (t - s) μ := rfl

@[simp, grind =] theorem smoothedScalarBoxProj_top (ψ : ℝ → ℝ → ℝ) (b : EReal) (t μ : ℝ) :
    smoothedScalarBoxProj ψ ⊤ b t μ = 0 := by cases b <;> rfl

@[simp, grind =] theorem smoothedScalarBoxProj_bot (ψ : ℝ → ℝ → ℝ) (a : EReal) (t μ : ℝ) :
    smoothedScalarBoxProj ψ a ⊥ t μ = 0 := by cases a <;> rfl

/-- Coordinatewise smoothed Euclidean projection onto `extendedBox l u` induced by `ψ`. -/
def smoothedEuclideanBoxProj {ι : Type*} (ψ : ℝ → ℝ → ℝ) (l u : ι → EReal)
    (x : EuclideanSpace ℝ ι) (μ : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ smoothedScalarBoxProj ψ (l i) (u i) (x i) μ

@[simp, grind =] theorem smoothedEuclideanBoxProj_apply {ι : Type*} (ψ : ℝ → ℝ → ℝ)
    (l u : ι → EReal) (x : EuclideanSpace ℝ ι) (μ : ℝ) (i : ι) :
    smoothedEuclideanBoxProj ψ l u x μ i = smoothedScalarBoxProj ψ (l i) (u i) (x i) μ := rfl

/-- Spline-smoothed scalar projection onto `[a, b]`. -/
noncomputable def splineScalarBoxProj (a b : EReal) (t μ : ℝ) : ℝ :=
  smoothedScalarBoxProj splineMaxZeroSmoothing a b t μ

/-- Definitional unfolding of `splineScalarBoxProj`. -/
theorem splineScalarBoxProj_def (a b : EReal) (t μ : ℝ) :
    splineScalarBoxProj a b t μ = smoothedScalarBoxProj splineMaxZeroSmoothing a b t μ := rfl

/-- Spline-smoothed Euclidean projection onto `extendedBox l u`. -/
noncomputable def splineEuclideanBoxProj {ι : Type*} (l u : ι → EReal)
    (x : EuclideanSpace ℝ ι) (μ : ℝ) : EuclideanSpace ℝ ι :=
  smoothedEuclideanBoxProj splineMaxZeroSmoothing l u x μ

/-- Definitional unfolding of `splineEuclideanBoxProj`. -/
theorem splineEuclideanBoxProj_def {ι : Type*} (l u : ι → EReal)
    (x : EuclideanSpace ℝ ι) (μ : ℝ) :
    splineEuclideanBoxProj l u x μ =
      smoothedEuclideanBoxProj splineMaxZeroSmoothing l u x μ := rfl

@[simp, grind =] theorem splineEuclideanBoxProj_apply {ι : Type*} (l u : ι → EReal)
    (x : EuclideanSpace ℝ ι) (μ : ℝ) (i : ι) :
    splineEuclideanBoxProj l u x μ i = splineScalarBoxProj (l i) (u i) (x i) μ := rfl

/-- Uniform `2 * κ * μ` scalar approximation error for `smoothedScalarBoxProj`. -/
theorem abs_smoothedScalarBoxProj_sub_le {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    |smoothedScalarBoxProj ψ a b t μ - extendedScalarBoxProj a b t| ≤ 2 * κ * μ := by
  have hκ : 0 < κ := hψ.1; have herr := hψ.2.2.1
  cases a with
  | top => exact (ha rfl).elim
  | bot => cases b with
    | bot => exact (hb rfl).elim
    | top =>
      rw [smoothedScalarBoxProj_bot_top, extendedScalarBoxProj_bot_top, sub_self, abs_zero]
      positivity
    | coe s =>
      rw [smoothedScalarBoxProj_bot_coe, extendedScalarBoxProj_bot_coe_eq_sub_max,
        show s - ψ (s - t) μ - (s - max (s - t) 0) = -(ψ (s - t) μ - max (s - t) 0) by ring,
        abs_neg]; exact (herr (s - t) μ hμ).trans (by nlinarith)
  | coe r => cases b with
    | bot => exact (hb rfl).elim
    | top =>
      rw [smoothedScalarBoxProj_coe_top, extendedScalarBoxProj_coe_top_eq_add_max,
        show r + ψ (t - r) μ - (r + max (t - r) 0) = ψ (t - r) μ - max (t - r) 0 by ring]
      exact (herr (t - r) μ hμ).trans (by nlinarith)
    | coe s =>
      rw [smoothedScalarBoxProj_coe_coe,
        extendedScalarBoxProj_coe_coe_eq_add_max_sub_max (EReal.coe_le_coe_iff.mp hab),
        show r + ψ (t - r) μ - ψ (t - s) μ - (r + max (t - r) 0 - max (t - s) 0) =
          (ψ (t - r) μ - max (t - r) 0) - (ψ (t - s) μ - max (t - s) 0) by ring]
      linarith [abs_sub (ψ (t - r) μ - max (t - r) 0) (ψ (t - s) μ - max (t - s) 0),
        herr (t - r) μ hμ, herr (t - s) μ hμ]

/-- Uniform `2 * √(Fintype.card ι) * κ * μ` Euclidean approximation error. -/
theorem norm_smoothedEuclideanBoxProj_sub_le {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) {l u : ι → EReal} (hlu : IsExtendedBox l u)
    (x : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : 0 < μ) :
    ‖smoothedEuclideanBoxProj ψ l u x μ - extendedEuclideanBoxProj l u x‖ ≤
      2 * √(Fintype.card ι : ℝ) * κ * μ := by
  have hκ : 0 < κ := hψ.1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,
    show (2 * √(Fintype.card ι : ℝ) * κ * μ) ^ 2 = (Fintype.card ι : ℝ) * (2 * κ * μ) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_smoothedScalarBoxProj_sub_le hψ (hlu i).1 (hlu i).2.1 (hlu i).2.2 (x i) hμ) 2

/-- Global `C¹` regularity of `t ↦ smoothedScalarBoxProj ψ a b t μ` for every `μ > 0`. -/
theorem contDiff_one_smoothedScalarBoxProj {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) (a b : EReal) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun t ↦ smoothedScalarBoxProj ψ a b t μ) := by
  have hc := hψ.2.1 μ hμ
  cases a with
  | top => simpa using (contDiff_const (c := (0 : ℝ)))
  | bot => cases b with
    | bot => simpa using (contDiff_const (c := (0 : ℝ)))
    | top => exact contDiff_id
    | coe s => exact contDiff_const.sub (hc.comp (contDiff_const.sub contDiff_id))
  | coe r => cases b with
    | bot => simpa using (contDiff_const (c := (0 : ℝ)))
    | top => exact contDiff_const.add (hc.comp (contDiff_id.sub contDiff_const))
    | coe s =>
      exact (contDiff_const.add (hc.comp (contDiff_id.sub contDiff_const))).sub
        (hc.comp (contDiff_id.sub contDiff_const))

/-- Diagonal continuous linear operator `x ↦ (d i * x i)_i` on `EuclideanSpace ℝ ι`. -/
noncomputable def euclideanDiagCLM {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ d i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring }

@[simp, grind =] theorem euclideanDiagCLM_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) : euclideanDiagCLM d x i = d i * x i := rfl

/-- Exact diagonal Fréchet derivative of `x ↦ smoothedEuclideanBoxProj ψ l u x μ`. -/
theorem hasFDerivAt_smoothedEuclideanBoxProj {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) (l u : ι → EReal) (x : EuclideanSpace ℝ ι) {μ : ℝ}
    (hμ : 0 < μ) :
    HasFDerivAt (fun z ↦ smoothedEuclideanBoxProj ψ l u z μ)
      (euclideanDiagCLM fun i ↦ deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i))
      x := by
  have hcoord : ∀ i : ι,
      HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ smoothedScalarBoxProj ψ (l i) (u i) (z i) μ)
        (deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have hs : HasDerivAt (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ)
        (deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i)) (x i) :=
      ((contDiff_one_smoothedScalarBoxProj hψ (l i) (u i) hμ).differentiable one_ne_zero
        (x i)).hasDerivAt
    exact hs.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)
  have hclm : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm :
        (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp
      (ContinuousLinearMap.pi fun i ↦
        deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i) •
          EuclideanSpace.proj (𝕜 := ℝ) i) =
      euclideanDiagCLM fun i ↦ deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i) := by
    ext v i; rfl
  rw [hclm] at hcomp; exact hcomp

/-- Closed-form diagonal Fréchet derivative `fderiv` of `x ↦ smoothedEuclideanBoxProj ψ l u x μ`. -/
theorem fderiv_smoothedEuclideanBoxProj {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) (l u : ι → EReal) (x : EuclideanSpace ℝ ι) {μ : ℝ}
    (hμ : 0 < μ) :
    fderiv ℝ (fun z ↦ smoothedEuclideanBoxProj ψ l u z μ) x =
      euclideanDiagCLM fun i ↦ deriv (fun s ↦ smoothedScalarBoxProj ψ (l i) (u i) s μ) (x i) :=
  (hasFDerivAt_smoothedEuclideanBoxProj hψ l u x hμ).fderiv

/-- Global `C¹` regularity of `x ↦ smoothedEuclideanBoxProj ψ l u x μ` in `EuclideanSpace ℝ ι`. -/
theorem contDiff_one_smoothedEuclideanBoxProj {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ → ℝ} {κ : ℝ}
    (hψ : IsMaxZeroSmoothingWith ψ κ) (l u : ι → EReal) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ smoothedEuclideanBoxProj ψ l u x μ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.contDiff.comp <|
    contDiff_pi.mpr fun i ↦ (contDiff_one_smoothedScalarBoxProj hψ (l i) (u i) hμ).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Global `(2 / μ)`-Lipschitz regularity of the Fréchet derivative of
`splineEuclideanBoxProj l u · μ` whenever `0 < μ ≤ 1`. -/
theorem lipschitzWith_fderiv_splineEuclideanBoxProj {ι : Type*} [Fintype ι] (l u : ι → EReal)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    LipschitzWith (NNReal.mk (2 / μ) (by positivity))
      (fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ splineEuclideanBoxProj l u x μ)) := by
  let g := fun z ↦ splineMaxZeroSmoothingDeriv z μ
  have hψ := isMaxZeroSmoothingWith_splineMaxZeroSmoothing
  have hd : ∀ c t : ℝ, HasDerivAt (fun z ↦ splineMaxZeroSmoothing (z - c) μ) (g (t - c)) t :=
    fun c t ↦ by
      have h := (hasDerivAt_splineMaxZeroSmoothing hμ0 (t - c)).comp t
        ((hasDerivAt_id' t).sub_const c)
      change HasDerivAt (fun z ↦ splineMaxZeroSmoothing (z - c) μ) _ t at h
      exact h.congr_deriv (by ring)
  have h1 : ∀ u v : ℝ, |g u - g v| ≤ (1 / μ) * |u - v| := fun u v ↦ by
    simpa [Real.dist_eq] using
      (lipschitzWith_splineMaxZeroSmoothingDeriv_of_le_one hμ0 hμ1).dist_le_mul u v
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  change ‖fderiv ℝ (fun z ↦ smoothedEuclideanBoxProj splineMaxZeroSmoothing l u z μ) x -
      fderiv ℝ (fun z ↦ smoothedEuclideanBoxProj splineMaxZeroSmoothing l u z μ) y‖ ≤
    (2 / μ) * ‖x - y‖
  rw [fderiv_smoothedEuclideanBoxProj hψ l u x hμ0, fderiv_smoothedEuclideanBoxProj hψ l u y hμ0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ le_of_sq_le_sq ?_
    (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hle2 : (1 / μ) * |x i - y i| ≤ (2 / μ) * |x i - y i| :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ0.le) (abs_nonneg _)
  have hsc :
      |deriv (fun s ↦ smoothedScalarBoxProj splineMaxZeroSmoothing (l i) (u i) s μ) (x i) -
      deriv (fun s ↦ smoothedScalarBoxProj splineMaxZeroSmoothing (l i) (u i) s μ) (y i)| ≤
        (2 / μ) * |x i - y i| := by
    cases l i with
    | top => cases u i <;> simp only [smoothedScalarBoxProj_top, deriv_const, sub_self, abs_zero]
        <;> positivity
    | bot => cases u i with
      | bot => simp only [smoothedScalarBoxProj_bot, deriv_const, sub_self, abs_zero]; positivity
      | top => simp only [smoothedScalarBoxProj_bot_top, deriv_id'', sub_self, abs_zero]; positivity
      | coe s =>
        have hneg : ∀ t, deriv (fun z ↦ s - splineMaxZeroSmoothing (s - z) μ) t = g (s - t) :=
          fun t ↦ by
            have h := (hasDerivAt_const t s).sub ((hasDerivAt_splineMaxZeroSmoothing hμ0
              (s - t)).comp t ((hasDerivAt_const t s).sub (hasDerivAt_id' t)))
            change HasDerivAt (fun z ↦ s - splineMaxZeroSmoothing (s - z) μ) _ t at h
            exact (h.congr_deriv (by ring)).deriv
        simp only [smoothedScalarBoxProj_bot_coe, hneg]
        have hb := h1 (s - x i) (s - y i)
        rw [show s - x i - (s - y i) = -(x i - y i) by ring, abs_neg] at hb; exact hb.trans hle2
    | coe r => cases u i with
      | bot => simp only [smoothedScalarBoxProj_bot, deriv_const, sub_self, abs_zero]; positivity
      | top =>
        have hpos : ∀ t, deriv (fun z ↦ r + splineMaxZeroSmoothing (z - r) μ) t = g (t - r) :=
          fun t ↦ by
            have h := (hasDerivAt_const t r).add (hd r t)
            change HasDerivAt (fun z ↦ r + splineMaxZeroSmoothing (z - r) μ) _ t at h
            exact (h.congr_deriv (by ring)).deriv
        simp only [smoothedScalarBoxProj_coe_top, hpos]
        have hb := h1 (x i - r) (y i - r)
        rw [show x i - r - (y i - r) = x i - y i by ring] at hb; exact hb.trans hle2
      | coe s =>
        have hcc : ∀ t, deriv (fun z ↦ r + splineMaxZeroSmoothing (z - r) μ -
            splineMaxZeroSmoothing (z - s) μ) t = g (t - r) - g (t - s) := fun t ↦ by
          have h := ((hasDerivAt_const t r).add (hd r t)).sub (hd s t)
          change HasDerivAt (fun z ↦ r + splineMaxZeroSmoothing (z - r) μ -
            splineMaxZeroSmoothing (z - s) μ) _ t at h
          exact (h.congr_deriv (by ring)).deriv
        simp only [smoothedScalarBoxProj_coe_coe, hcc]
        have hb1 := h1 (x i - r) (y i - r); rw [show x i - r - (y i - r) = x i - y i by ring] at hb1
        have hb2 := h1 (x i - s) (y i - s); rw [show x i - s - (y i - s) = x i - y i by ring] at hb2
        rw [show g (x i - r) - g (x i - s) - (g (y i - r) - g (y i - s)) =
            (g (x i - r) - g (y i - r)) - (g (x i - s) - g (y i - s)) by ring]
        have := abs_sub (g (x i - r) - g (y i - r)) (g (x i - s) - g (y i - s))
        linarith [show (1 / μ) * |x i - y i| + (1 / μ) * |x i - y i| = (2 / μ) * |x i - y i| by
          ring]
  have hd_le := hsc.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))
  simp only [sub_apply, PiLp.sub_apply, euclideanDiagCLM_apply, ← sub_mul, mul_pow]
  rw [← mul_pow (2 / μ) ‖x - y‖ 2]
  exact mul_le_mul_of_nonneg_right
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_le 2) (sq_nonneg _)

/-- Exact coincidence of `splineScalarBoxProj a b t μ` with `extendedScalarBoxProj a b t` outside
the boundary smoothing strips of width `μ + 2√μ`. -/
theorem splineScalarBoxProj_eq_extendedScalarBoxProj_of_outside_strip {a b : EReal}
    (hab : a ≤ b) {t μ : ℝ} (hμ : 0 < μ)
    (hstrip : match a, b with
      | ⊥, ⊤ => True | (r : ℝ), ⊤ => t ≤ r ∨ r + μ + 2 * √μ ≤ t
      | ⊥, (s : ℝ) => s ≤ t ∨ t ≤ s - (μ + 2 * √μ)
      | (r : ℝ), (s : ℝ) => t ≤ r ∨ (r + μ + 2 * √μ ≤ t ∧ t ≤ s) ∨ s + μ + 2 * √μ ≤ t
      | ⊤, _ => True | _, ⊥ => True) :
    splineScalarBoxProj a b t μ = extendedScalarBoxProj a b t := by
  rw [splineScalarBoxProj]
  cases a with
  | top => rw [smoothedScalarBoxProj_top, extendedScalarBoxProj_top]
  | bot => cases b with
    | bot => rw [smoothedScalarBoxProj_bot, extendedScalarBoxProj_bot]
    | top => rw [smoothedScalarBoxProj_bot_top, extendedScalarBoxProj_bot_top]
    | coe s =>
      rw [smoothedScalarBoxProj_bot_coe, extendedScalarBoxProj_bot_coe_eq_sub_max]
      rcases hstrip with hge | hle
      · rw [splineMaxZeroSmoothing_eq_max_of_le_zero (by linarith)]
      · rw [splineMaxZeroSmoothing_eq_max_of_ge hμ (by linarith)]
  | coe r => cases b with
    | bot => rw [smoothedScalarBoxProj_bot, extendedScalarBoxProj_bot]
    | top =>
      rw [smoothedScalarBoxProj_coe_top, extendedScalarBoxProj_coe_top_eq_add_max]
      rcases hstrip with hle | hge
      · rw [splineMaxZeroSmoothing_eq_max_of_le_zero (by linarith)]
      · rw [splineMaxZeroSmoothing_eq_max_of_ge hμ (by linarith)]
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
      rw [smoothedScalarBoxProj_coe_coe, extendedScalarBoxProj_coe_coe_eq_add_max_sub_max hrs]
      rcases hstrip with hle | ⟨hmid1, hmid2⟩ | hge
      · rw [splineMaxZeroSmoothing_eq_max_of_le_zero (by linarith),
          splineMaxZeroSmoothing_eq_max_of_le_zero (by linarith)]
      · rw [splineMaxZeroSmoothing_eq_max_of_ge hμ (by linarith),
          splineMaxZeroSmoothing_eq_max_of_le_zero (by linarith)]
      · rw [splineMaxZeroSmoothing_eq_max_of_ge hμ (by linarith),
          splineMaxZeroSmoothing_eq_max_of_ge hμ (by linarith)]

/-! ### Non-Vacuity and Separation Witnesses -/

/-- Positive witness for `IsMaxZeroSmoothing` via Bian–Chen's quadratic spline kernel. -/
theorem exists_isMaxZeroSmoothing : ∃ ψ : ℝ → ℝ → ℝ, IsMaxZeroSmoothing ψ :=
  ⟨splineMaxZeroSmoothing, isMaxZeroSmoothingWith_splineMaxZeroSmoothing.isMaxZeroSmoothing⟩

/-- Negative witness for `IsMaxZeroSmoothing`: the constant zero function fails the uniform error
bound `|0 - max t 0| ≤ κ * μ` for every `κ > 0`. -/
theorem exists_not_isMaxZeroSmoothing :
    ∃ ψ : ℝ → ℝ → ℝ, (∀ μ > 0, ContDiff ℝ 1 (fun t ↦ ψ t μ)) ∧ ¬ IsMaxZeroSmoothing ψ := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ contDiff_const, ?_⟩
  rintro ⟨κ, hκ, -, herr, -⟩; have h := herr (κ + 1) 1 zero_lt_one
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ κ + 1), zero_sub, abs_neg,
    abs_of_pos (by linarith : 0 < κ + 1), mul_one] at h; linarith
end BoxProjection
end
