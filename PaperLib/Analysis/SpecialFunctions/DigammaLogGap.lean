module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Logarithmic Digamma Gap and Gamma Shape Inversion

This module develops the real-variable analytical theory of the logarithmic digamma gap
`Real.digammaLogGap k = log k - digamma k` on `(0, ∞)`, its smooth inverse
`Real.digammaLogGapInv`, and its application to the global uniqueness and existence of maximum
likelihood estimators for the two-parameter Gamma family.

## Main declarations

* `Real.digammaLogGap`, `Real.digammaLogGap_def`, `Real.digammaLogGap_one`,
  `Real.inv_sub_log_one_add_inv_le_digammaLogGap`, `Real.digammaLogGap_pos`,
  `Real.digammaLogGap_le_inv`, `Real.digammaLogGap_add_one`: definition, value `γ` at `1`,
  two-sided elementary bounds `1 / k - log (1 + 1 / k) ≤ digammaLogGap k ≤ 1 / k`, strict
  positivity on `(0, ∞)`, and unit-shift recurrence.
* `Real.hasDerivAt_digamma`, `Real.hasDerivAt_digammaLogGap`, `Real.inv_lt_polygamma_one`,
  `Real.deriv_digammaLogGap_neg`, `Real.continuousOn_digammaLogGap`,
  `Real.strictAntiOn_digammaLogGap`, `Real.tendsto_digammaLogGap_atTop`,
  `Real.tendsto_digammaLogGap_nhdsGT_zero`: derivative `1 / k - polygamma 1 k`, Hurwitz series
  comparison `1 / k < polygamma 1 k`, strict antitonicity on `(0, ∞)`, and boundary limits `+∞`
  at `0⁺` and `0` at `+∞`.
* `Real.bijOn_digammaLogGap`, `Real.existsUnique_digammaLogGap_eq`, `Real.digammaLogGapInv`,
  `Real.digammaLogGapInv_def`, `Real.digammaLogGapInv_pos`, `Real.digammaLogGap_digammaLogGapInv`,
  `Real.digammaLogGapInv_digammaLogGap`, `Real.digammaLogGapInv_eq_iff`,
  `Real.strictAntiOn_digammaLogGapInv`, `Real.continuousOn_digammaLogGapInv`,
  `Real.hasDerivAt_digammaLogGapInv`: bijection `(0, ∞) ↔ (0, ∞)` and its strictly antitone,
  differentiable inverse.
* `Real.gammaLogLik`, `Real.gammaLogLik_def`, `Real.hasDerivAt_gammaLogLik_right`,
  `Real.hasDerivAt_gammaLogLik_left`, `Real.isStrictMaxOn_gammaLogLik`,
  `Real.existsUnique_isMaxOn_gammaLogLik`: partial derivatives and unique strict global
  maximizer `(kStar, βStar)` of the Gamma log-likelihood on `(0, ∞) × (0, ∞)` whenever
  `0 < m1` and `mLog < log m1`.
* `Real.digammaLogGap_one_pos`, `Real.not_exists_pos_digammaLogGap_eq_of_nonpos`: positivity
  witness for `eulerMascheroniConstant` at `k = 1` and sharpness at nonpositive targets `c ≤ 0`.

## References

* Nuojin Cheng, Leonard Papenmeier, Stephen Becker, Luigi Nardi, *A Unified Framework for
  Entropy Search and Expected Improvement in Bayesian Optimization*, arXiv:2501.18756 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### 1. Definition and Elementary Bounds -/

/-- The logarithmic digamma gap `log k - digamma k`. -/
noncomputable def digammaLogGap (k : ℝ) : ℝ := log k - digamma k

/-- Definitional unfolding of `Real.digammaLogGap`. -/
theorem digammaLogGap_def (k : ℝ) : digammaLogGap k = log k - digamma k := rfl

/-- At `k = 1`, `digammaLogGap 1` equals the Euler–Mascheroni constant `γ`. -/
@[simp, grind =]
theorem digammaLogGap_one : digammaLogGap 1 = eulerMascheroniConstant := by
  simp [digammaLogGap_def, digamma_one]

/-- Elementary lower bound `1 / k - log (1 + 1 / k) ≤ digammaLogGap k` for `k > 0`. -/
theorem inv_sub_log_one_add_inv_le_digammaLogGap {k : ℝ} (hk : 0 < k) :
    1 / k - log (1 + 1 / k) ≤ digammaLogGap k := by
  have hk1 : 0 < k + 1 := by linarith
  have hle : digamma (k + 1) ≤ log (k + 1) := (digamma_le_log_le hk1).1
  have hrec : digamma (k + 1) = digamma k + 1 / k :=
    digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog : log (1 + 1 / k) = log (k + 1) - log k := by
    rw [show 1 + 1 / k = (k + 1) / k by field_simp, log_div hk1.ne' hk.ne']
  rw [digammaLogGap_def, hlog]
  linarith

/-- Strict positivity `0 < digammaLogGap k` on `(0, ∞)`. -/
theorem digammaLogGap_pos {k : ℝ} (hk : 0 < k) : 0 < digammaLogGap k := by
  have hpos : 0 < 1 + 1 / k := by positivity
  have hne : 1 + 1 / k ≠ 1 := by
    have : 0 < 1 / k := by positivity
    linarith
  have hlog : log (1 + 1 / k) < 1 / k := by simpa using log_lt_sub_one_of_pos hpos hne
  linarith [inv_sub_log_one_add_inv_le_digammaLogGap hk]

/-- Upper bound `digammaLogGap k ≤ 1 / k` on `(0, ∞)`. -/
theorem digammaLogGap_le_inv {k : ℝ} (hk : 0 < k) : digammaLogGap k ≤ 1 / k := by
  have habs := abs_digamma_sub_log_le hk
  rw [digammaLogGap_def]
  linarith [(abs_le.mp habs).1]

/-- Unit-shift recurrence `digammaLogGap (k + 1) = digammaLogGap k + log (1 + 1 / k) - 1 / k`
for `k > 0`. -/
theorem digammaLogGap_add_one {k : ℝ} (hk : 0 < k) :
    digammaLogGap (k + 1) = digammaLogGap k + log (1 + 1 / k) - 1 / k := by
  have hk1 : 0 < k + 1 := by linarith
  have hrec : digamma (k + 1) = digamma k + 1 / k :=
    digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog : log (1 + 1 / k) = log (k + 1) - log k := by
    rw [show 1 + 1 / k = (k + 1) / k by field_simp, log_div hk1.ne' hk.ne']
  rw [digammaLogGap_def, digammaLogGap_def, hrec, hlog]
  ring

/-! ### 2. Calculus, Strict Antitonicity, and Boundary Limits -/

/-- Derivative of `Real.digamma` on `(0, ∞)` in terms of trigamma `Real.polygamma 1`. -/
theorem hasDerivAt_digamma {k : ℝ} (hk : 0 < k) : HasDerivAt digamma (polygamma 1 k) k := by
  have hdiff : DifferentiableAt ℝ (polygamma 0) k :=
    differentiableAt_polygamma 0 fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [funext polygamma_zero, polygamma_succ] using hdiff.hasDerivAt

/-- Derivative of `Real.digammaLogGap` at `k > 0`. -/
theorem hasDerivAt_digammaLogGap {k : ℝ} (hk : 0 < k) :
    HasDerivAt digammaLogGap (1 / k - polygamma 1 k) k := by
  refine ((hasDerivAt_log hk.ne').sub (hasDerivAt_digamma hk)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  simp [one_div]

/-- Strict Hurwitz series comparison `1 / k < polygamma 1 k` for `k > 0`. -/
theorem inv_lt_polygamma_one {k : ℝ} (hk : 0 < k) : 1 / k < polygamma 1 k := by
  have hpoly : HasSum (fun n : ℕ ↦ 1 / (k + n) ^ 2) (polygamma 1 k) := by
    simpa using hasSum_polygamma_of_pos (le_refl 1) hk
  have htel : HasSum (fun n : ℕ ↦ 1 / (k + n) - 1 / (k + n + 1)) (1 / k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart (N : ℕ) :
          ∑ n ∈ Finset.range N, (1 / (k + n) - 1 / (k + n + 1)) = 1 / k - 1 / (k + N) := by
        have h := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (k + n)) N
        simpa [Nat.cast_add, add_assoc] using h
      simp_rw [hpart]
      have ht : Tendsto (fun N : ℕ ↦ 1 / (k + (N : ℝ))) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop k tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub ht
    · intro n
      have h1 : 0 < k + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by linarith))
  have hlt (n : ℕ) : 1 / (k + n) - 1 / (k + n + 1) < 1 / (k + n) ^ 2 := by
    have h1 : 0 < k + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 1 / (k + n) - 1 / (k + n + 1) = 1 / ((k + n) * (k + n + 1)) by field_simp; ring]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact hasSum_lt (fun n ↦ (hlt n).le) (hlt 0) htel hpoly

/-- Strict negativity of the derivative `1 / k - polygamma 1 k < 0` on `(0, ∞)`. -/
theorem deriv_digammaLogGap_neg {k : ℝ} (hk : 0 < k) : 1 / k - polygamma 1 k < 0 :=
  sub_neg.mpr (inv_lt_polygamma_one hk)

/-- Continuity of `Real.digammaLogGap` on `(0, ∞)`. -/
theorem continuousOn_digammaLogGap : ContinuousOn digammaLogGap (Set.Ioi 0) :=
  fun _ hk ↦ (hasDerivAt_digammaLogGap hk).continuousAt.continuousWithinAt

/-- Strict antitonicity of `Real.digammaLogGap` on `(0, ∞)`. -/
theorem strictAntiOn_digammaLogGap : StrictAntiOn digammaLogGap (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_digammaLogGap fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_digammaLogGap hx).deriv]
  exact deriv_digammaLogGap_neg hx

/-- Right-infinity limit `digammaLogGap k → 0` as `k → +∞`. -/
theorem tendsto_digammaLogGap_atTop : Tendsto digammaLogGap atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℝ ↦ 1 / k) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk using (digammaLogGap_pos hk).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk using digammaLogGap_le_inv hk

/-- Right-zero limit `digammaLogGap k → +∞` as `k → 0⁺`. -/
theorem tendsto_digammaLogGap_nhdsGT_zero : Tendsto digammaLogGap (𝓝[>] 0) atTop := by
  have hlog_le {u : ℝ} (hu : 0 ≤ u) : log (1 + u) ≤ u / 2 + 1 := by
    set s := √(1 + u)
    have hs_pos : 0 < s := sqrt_pos.mpr (by linarith)
    have hs_sq : s * s = 1 + u := mul_self_sqrt (by linarith)
    have hlog_s : log s ≤ s - 1 := log_le_sub_one_of_pos hs_pos
    have hlog_eq : log (1 + u) = log s + log s := by
      rw [← hs_sq, log_mul hs_pos.ne' hs_pos.ne']
    have hs_lin : 2 * s ≤ u / 2 + 3 := by nlinarith [sq_nonneg (u / 2 - 1)]
    linarith
  have hlow : (fun k : ℝ ↦ (1 / k) / 2 - 1) ≤ᶠ[𝓝[>] 0] digammaLogGap := by
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have h1 := inv_sub_log_one_add_inv_le_digammaLogGap hk
    have h2 := hlog_le (by positivity : 0 ≤ 1 / k)
    linarith
  have hlim : Tendsto (fun k : ℝ ↦ (1 / k) / 2 - 1) (𝓝[>] 0) atTop := by
    simpa [one_div, sub_eq_add_neg] using
      (tendsto_inv_nhdsGT_zero.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds
  exact tendsto_atTop_mono' (𝓝[>] 0) hlow hlim

/-! ### 3. Bijection `(0, ∞) ↔ (0, ∞)` and Smooth Inverse -/

/-- `Real.digammaLogGap` maps `(0, ∞)` bijectively onto `(0, ∞)`. -/
theorem bijOn_digammaLogGap : Set.BijOn digammaLogGap (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun _ hk ↦ digammaLogGap_pos hk, strictAntiOn_digammaLogGap.injOn,
    fun c (hc : 0 < c) ↦ ?_⟩
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((tendsto_digammaLogGap_nhdsGT_zero.eventually (eventually_gt_atTop c)).and
      self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := eventually_atTop.mp (tendsto_digammaLogGap_atTop.eventually (Iio_mem_nhds hc))
  let b := max (a + 1) B
  have hab : a ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hb_lt : digammaLogGap b < c := hB b (le_max_right _ _)
  have hcont : ContinuousOn (fun x ↦ -digammaLogGap x) (Icc a b) :=
    (continuousOn_digammaLogGap.mono fun _ (hx : _ ∈ Icc a b) ↦ ha_pos.trans_le hx.1).neg
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    intermediate_value_Icc hab hcont ⟨neg_le_neg ha_gt.le, neg_le_neg hb_lt.le⟩
  exact ⟨k, lt_of_lt_of_le ha_pos hk_mem.1, neg_inj.mp hk_eq⟩

/-- Unique positive preimage under `Real.digammaLogGap` for any `c > 0`. -/
theorem existsUnique_digammaLogGap_eq {c : ℝ} (hc : 0 < c) :
    ∃! k : ℝ, 0 < k ∧ digammaLogGap k = c := by
  obtain ⟨_, hinj, hsurj⟩ := bijOn_digammaLogGap
  obtain ⟨k, hk, huniq⟩ := hsurj hc
  exact ⟨k, ⟨hk, huniq⟩, fun k' ⟨hk', huniq'⟩ ↦ hinj hk' hk (huniq'.trans huniq.symm)⟩

/-- Inverse of `Real.digammaLogGap` on `(0, ∞)`, extended by `0` on `(-∞, 0]`. -/
noncomputable def digammaLogGapInv (c : ℝ) : ℝ :=
  if hc : 0 < c then Classical.choose (existsUnique_digammaLogGap_eq hc).exists else 0

/-- Definitional unfolding of `Real.digammaLogGapInv`. -/
theorem digammaLogGapInv_def (c : ℝ) :
    digammaLogGapInv c =
      if hc : 0 < c then Classical.choose (existsUnique_digammaLogGap_eq hc).exists else 0 :=
  rfl

/-- Strict positivity `0 < digammaLogGapInv c` for `c > 0`. -/
theorem digammaLogGapInv_pos {c : ℝ} (hc : 0 < c) : 0 < digammaLogGapInv c := by
  simp only [digammaLogGapInv_def, hc, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_digammaLogGap_eq hc).exists).1

/-- Right-inverse identity `digammaLogGap (digammaLogGapInv c) = c` for `c > 0`. -/
@[simp, grind =]
theorem digammaLogGap_digammaLogGapInv {c : ℝ} (hc : 0 < c) :
    digammaLogGap (digammaLogGapInv c) = c := by
  simp only [digammaLogGapInv_def, hc, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_digammaLogGap_eq hc).exists).2

/-- Left-inverse identity `digammaLogGapInv (digammaLogGap k) = k` for `k > 0`. -/
@[simp, grind =]
theorem digammaLogGapInv_digammaLogGap {k : ℝ} (hk : 0 < k) :
    digammaLogGapInv (digammaLogGap k) = k := by
  have hc := digammaLogGap_pos hk
  exact (existsUnique_digammaLogGap_eq hc).unique
    ⟨digammaLogGapInv_pos hc, digammaLogGap_digammaLogGapInv hc⟩ ⟨hk, rfl⟩

/-- Equivalence `digammaLogGapInv c = k ↔ digammaLogGap k = c` for `c > 0` and `k > 0`. -/
theorem digammaLogGapInv_eq_iff {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    digammaLogGapInv c = k ↔ digammaLogGap k = c :=
  ⟨by rintro rfl; exact digammaLogGap_digammaLogGapInv hc,
   by rintro rfl; exact digammaLogGapInv_digammaLogGap hk⟩

/-- Strict antitonicity of `Real.digammaLogGapInv` on `(0, ∞)`. -/
theorem strictAntiOn_digammaLogGapInv : StrictAntiOn digammaLogGapInv (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  by_contra hle
  push Not at hle
  have h1 := strictAntiOn_digammaLogGap.antitoneOn
    (digammaLogGapInv_pos hc₁) (digammaLogGapInv_pos hc₂) hle
  rw [digammaLogGap_digammaLogGapInv hc₁, digammaLogGap_digammaLogGapInv hc₂] at h1
  linarith

/-- Continuity of `Real.digammaLogGapInv` on `(0, ∞)`. -/
theorem continuousOn_digammaLogGapInv : ContinuousOn digammaLogGapInv (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro c (hc : 0 < c) ε hε
  set k := digammaLogGapInv c
  have hk : 0 < k := digammaLogGapInv_pos hc
  set η := min (ε / 2) (k / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hk)
  have hk_sub_pos : 0 < k - η := by linarith [min_le_right (ε / 2) (k / 2)]
  have hk_add_pos : 0 < k + η := by linarith
  have hlow_lt : digammaLogGap (k + η) < c := by
    rw [← digammaLogGap_digammaLogGapInv hc]
    exact strictAntiOn_digammaLogGap hk hk_add_pos (by linarith)
  have hhigh_gt : c < digammaLogGap (k - η) := by
    rw [← digammaLogGap_digammaLogGapInv hc]
    exact strictAntiOn_digammaLogGap hk_sub_pos hk (by linarith)
  refine ⟨min (c - digammaLogGap (k + η)) (digammaLogGap (k - η) - c),
    lt_min (sub_pos.mpr hlow_lt) (sub_pos.mpr hhigh_gt), fun y (hy : 0 < y) hyc ↦ ?_⟩
  rw [Real.dist_eq] at hyc ⊢
  have hmin1 := min_le_left (c - digammaLogGap (k + η)) (digammaLogGap (k - η) - c)
  have hmin2 := min_le_right (c - digammaLogGap (k + η)) (digammaLogGap (k - η) - c)
  have hy_low : digammaLogGap (k + η) < y := by linarith [(abs_lt.mp hyc).1]
  have hy_high : y < digammaLogGap (k - η) := by linarith [(abs_lt.mp hyc).2]
  have hinv_low : k - η < digammaLogGapInv y := by
    simpa [digammaLogGapInv_digammaLogGap hk_sub_pos] using
      strictAntiOn_digammaLogGapInv hy (digammaLogGap_pos hk_sub_pos) hy_high
  have hinv_high : digammaLogGapInv y < k + η := by
    simpa [digammaLogGapInv_digammaLogGap hk_add_pos] using
      strictAntiOn_digammaLogGapInv (digammaLogGap_pos hk_add_pos) hy hy_low
  exact abs_lt.mpr ⟨by linarith [min_le_left (ε / 2) (k / 2)],
    by linarith [min_le_left (ε / 2) (k / 2)]⟩

/-- Derivative of `Real.digammaLogGapInv` at `c > 0` via local left-inverse differentiation. -/
theorem hasDerivAt_digammaLogGapInv {c : ℝ} (hc : 0 < c) :
    HasDerivAt digammaLogGapInv
      (1 / (1 / digammaLogGapInv c - polygamma 1 (digammaLogGapInv c))) c := by
  have hk : 0 < digammaLogGapInv c := digammaLogGapInv_pos hc
  have hcont : ContinuousAt digammaLogGapInv c :=
    continuousOn_digammaLogGapInv.continuousAt (Ioi_mem_nhds hc)
  have hderiv :
      HasDerivAt digammaLogGap (1 / digammaLogGapInv c - polygamma 1 (digammaLogGapInv c))
        (digammaLogGapInv c) :=
    hasDerivAt_digammaLogGap hk
  have hne : 1 / digammaLogGapInv c - polygamma 1 (digammaLogGapInv c) ≠ 0 :=
    (deriv_digammaLogGap_neg hk).ne
  have hinv : ∀ᶠ y in 𝓝 c, digammaLogGap (digammaLogGapInv y) = y :=
    eventually_of_mem (Ioi_mem_nhds hc) fun y hy ↦ digammaLogGap_digammaLogGapInv hy
  simpa only [one_div] using hderiv.of_local_left_inverse hcont hne hinv

/-! ### 4. Gamma Log-Likelihood Maximization -/

/-- The normalized Gamma log-likelihood objective
`ℓ(k, β) = k * log β - log (Gamma k) + (k - 1) * mLog - β * m1`. -/
noncomputable def gammaLogLik (m1 mLog k β : ℝ) : ℝ :=
  k * log β - log (Gamma k) + (k - 1) * mLog - β * m1

/-- Definitional unfolding of `Real.gammaLogLik`. -/
theorem gammaLogLik_def (m1 mLog k β : ℝ) :
    gammaLogLik m1 mLog k β = k * log β - log (Gamma k) + (k - 1) * mLog - β * m1 :=
  rfl

/-- Partial derivative of `Real.gammaLogLik m1 mLog k` with respect to the rate `β > 0`. -/
theorem hasDerivAt_gammaLogLik_right (m1 mLog : ℝ) {k β : ℝ} (hβ : 0 < β) :
    HasDerivAt (gammaLogLik m1 mLog k) (k / β - m1) β := by
  have h1 := ((hasDerivAt_log hβ.ne').const_mul k).sub_const
    (log (Gamma k) - (k - 1) * mLog)
  have h2 := h1.sub ((hasDerivAt_id' β).mul_const m1)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]
    rw [gammaLogLik_def]
    ring
  · simp [div_eq_mul_inv]

/-- Partial derivative of `fun k' ↦ Real.gammaLogLik m1 mLog k' β` with respect to the shape
`k > 0`. -/
theorem hasDerivAt_gammaLogLik_left (m1 mLog : ℝ) {k β : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k' ↦ gammaLogLik m1 mLog k' β) (log β - digamma k + mLog) k := by
  have h1 := ((hasDerivAt_id' k).mul_const (log β)).sub
    (hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h2 := (h1.add (((hasDerivAt_id' k).sub_const 1).mul_const mLog)).sub_const (β * m1)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [gammaLogLik_def]
    rfl
  · simp

private theorem gammaLogLik_le_profile {m1 : ℝ} (hm1 : 0 < m1) (mLog : ℝ)
    {k β : ℝ} (hk : 0 < k) (hβ : 0 < β) :
    gammaLogLik m1 mLog k β ≤ gammaLogLik m1 mLog k (k / m1) ∧
      (β ≠ k / m1 → gammaLogLik m1 mLog k β < gammaLogLik m1 mLog k (k / m1)) := by
  have hopt_pos : 0 < k / m1 := div_pos hk hm1
  have hcont : ContinuousOn (gammaLogLik m1 mLog k) (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_gammaLogLik_right m1 mLog hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy β (k / m1) with hlt | rfl | hgt
  · have hmono : StrictMonoOn (gammaLogLik m1 mLog k) (Icc β (k / m1)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc β (k / m1))
        (hcont.mono fun _ hx ↦ hβ.trans_le hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := hβ.trans hx.1
      rw [(hasDerivAt_gammaLogLik_right m1 mLog hx_pos).deriv, sub_pos, lt_div_iff₀ hx_pos]
      linarith [(lt_div_iff₀ hm1).mp hx.2]
    have hstrict := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  · have hanti : StrictAntiOn (gammaLogLik m1 mLog k) (Icc (k / m1) β) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (k / m1) β)
        (hcont.mono fun _ hx ↦ hopt_pos.trans_le hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := hopt_pos.trans hx.1
      rw [(hasDerivAt_gammaLogLik_right m1 mLog hx_pos).deriv, sub_neg, div_lt_iff₀ hx_pos]
      linarith [(div_lt_iff₀ hm1).mp hx.1]
    have hstrict := hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

private theorem hasDerivAt_gammaLogLik_profile {m1 : ℝ} (hm1 : 0 < m1) (mLog : ℝ)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x ↦ gammaLogLik m1 mLog x (x / m1))
      (digammaLogGap k - (log m1 - mLog)) k := by
  let g : ℝ → ℝ := fun x ↦ x * log x - log (Gamma x) - x * (log m1 - mLog + 1) - mLog
  have h1 : HasDerivAt (fun x ↦ x * log x) (1 * log k + k * k⁻¹) k :=
    (hasDerivAt_id' k).mul (hasDerivAt_log hk.ne')
  have h2 : HasDerivAt (fun x ↦ log (Gamma x)) (digamma k) k :=
    hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : HasDerivAt (fun x ↦ x * (log m1 - mLog + 1)) (log m1 - mLog + 1) k := by
    simpa using (hasDerivAt_id' k).mul_const (log m1 - mLog + 1)
  have hg : HasDerivAt g (digammaLogGap k - (log m1 - mLog)) k := by
    refine ((h1.sub h2).sub h3).sub_const mLog |>.congr_deriv ?_
    rw [digammaLogGap_def, mul_inv_cancel₀ hk.ne']
    ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hk] with x (hx : 0 < x)
  dsimp [g]
  rw [gammaLogLik_def, log_div hx.ne' hm1.ne', div_mul_cancel₀ _ hm1.ne']
  ring

/-- Global strict maximization of the Gamma log-likelihood on `(0, ∞) × (0, ∞)` when `0 < m1`
and `mLog < log m1`. -/
theorem isStrictMaxOn_gammaLogLik (m1 mLog : ℝ) (hm1 : 0 < m1) (hmLog : mLog < log m1) :
    let kStar := digammaLogGapInv (log m1 - mLog)
    let βStar := kStar / m1
    0 < kStar ∧ 0 < βStar ∧ digammaLogGap kStar = log m1 - mLog ∧ kStar / βStar = m1 ∧
      ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), p ≠ (kStar, βStar) →
        gammaLogLik m1 mLog p.1 p.2 < gammaLogLik m1 mLog kStar βStar := by
  intro kStar βStar
  have hc : 0 < log m1 - mLog := sub_pos.mpr hmLog
  have hkStar : 0 < kStar := digammaLogGapInv_pos hc
  have hβStar : 0 < βStar := div_pos hkStar hm1
  have hgapStar : digammaLogGap kStar = log m1 - mLog := digammaLogGap_digammaLogGapInv hc
  have hratioStar : kStar / βStar = m1 := by
    dsimp [βStar]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hkStar.ne']
  refine ⟨hkStar, hβStar, hgapStar, hratioStar, ?_⟩
  rintro ⟨k, β⟩ ⟨hk : 0 < k, hβ : 0 < β⟩ hne
  obtain ⟨hprof_le, hprof_lt⟩ := gammaLogLik_le_profile hm1 mLog hk hβ
  have hcont_prof : ContinuousOn (fun x ↦ gammaLogLik m1 mLog x (x / m1)) (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_gammaLogLik_profile hm1 mLog hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy k kStar with hlt | rfl | hgt
  · have hmono : StrictMonoOn (fun x ↦ gammaLogLik m1 mLog x (x / m1)) (Icc k kStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc k kStar)
        (hcont_prof.mono fun _ hx ↦ hk.trans_le hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := hk.trans hx.1
      rw [(hasDerivAt_gammaLogLik_profile hm1 mLog hx_pos).deriv, ← hgapStar, sub_pos]
      exact strictAntiOn_digammaLogGap hx_pos hkStar hx.2
    exact hprof_le.trans_lt (hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt)
  · have hβ_ne : β ≠ kStar / m1 := fun h ↦ hne (Prod.ext rfl h)
    exact hprof_lt hβ_ne
  · have hanti : StrictAntiOn (fun x ↦ gammaLogLik m1 mLog x (x / m1)) (Icc kStar k) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc kStar k)
        (hcont_prof.mono fun _ hx ↦ hkStar.trans_le hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := hkStar.trans hx.1
      rw [(hasDerivAt_gammaLogLik_profile hm1 mLog hx_pos).deriv, ← hgapStar, sub_neg]
      exact strictAntiOn_digammaLogGap hkStar hx_pos hx.1
    exact hprof_le.trans_lt (hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt)

/-- Existence and uniqueness of the global maximizer of `Real.gammaLogLik` on `(0, ∞) × (0, ∞)`
when `0 < m1` and `mLog < log m1`. -/
theorem existsUnique_isMaxOn_gammaLogLik (m1 mLog : ℝ) (hm1 : 0 < m1) (hmLog : mLog < log m1) :
    ∃! p : ℝ × ℝ, p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ gammaLogLik m1 mLog q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) p := by
  obtain ⟨hkStar, hβStar, _, _, hstrict⟩ := isStrictMaxOn_gammaLogLik m1 mLog hm1 hmLog
  set kStar := digammaLogGapInv (log m1 - mLog)
  set βStar := kStar / m1
  refine ⟨(kStar, βStar), ⟨Set.mk_mem_prod hkStar hβStar, isMaxOn_iff.mpr fun q hq ↦ ?_⟩,
    fun q ⟨hq, hmax⟩ ↦ ?_⟩
  · by_cases h : q = (kStar, βStar)
    · rw [h]
    · exact (hstrict q hq h).le
  · by_contra hne
    exact absurd (hstrict q hq hne) (not_lt_of_ge (hmax (Set.mk_mem_prod hkStar hβStar)))

/-! ### 5. Concrete Witnesses and Sharpness -/

/-- Positivity witness for `Real.eulerMascheroniConstant` obtained by evaluating
`Real.digammaLogGap` at `k = 1`. -/
theorem digammaLogGap_one_pos : 0 < eulerMascheroniConstant := by
  rw [← digammaLogGap_one]
  exact digammaLogGap_pos zero_lt_one

/-- Sharpness witness: `Real.digammaLogGap k = c` admits no positive solution `k > 0` when
`c ≤ 0`. -/
theorem not_exists_pos_digammaLogGap_eq_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    ¬ ∃ k : ℝ, 0 < k ∧ digammaLogGap k = c := by
  rintro ⟨k, hk, rfl⟩
  exact absurd (digammaLogGap_pos hk) (not_lt_of_ge hc)

end Real
