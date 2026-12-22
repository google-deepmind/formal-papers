module

public import PaperLib.Analysis.ODE.AutonomousJet
public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Regularity

/-!
# Order-One Consistency, Stage Barriers, and Autonomous Taylor Asymptotics

Asymptotic consistency characterizations and quantitative $O(h)$ global convergence for general
explicit Runge–Kutta Butcher tableaus, linear-autonomous and classical stage-order barriers,
Kutta's classical 3-stage 3rd-order explicit tableau, and derivative-recovery / jet-vanishing
local-order equivalences for `ODE.autonomousJet` and `ODE.autonomousTaylorStep` on real normed and
Banach spaces.

## Main declarations

- **Explicit RK stage continuity, consistency `iff`, and $O(h)$ global convergence**:
  `ButcherTableau.continuous_explicitStages`, `ButcherTableau.tendsto_explicitStages_zero`,
  `ButcherTableau.isLittleO_smul_explicitStages_sub`,
  `ButcherTableau.norm_explicitStages_sub_self_le`,
  `ButcherTableau.isLittleO_explicitStep_sub_of_isOrderOne`,
  `ButcherTableau.isLittleO_localTruncationDefect_flowOfLipschitz_of_isOrderOne`,
  `ButcherTableau.isOrderOne_of_isLittleO_const`, `ButcherTableau.isOrderOne_iff_forall_isLittleO`,
  `ButcherTableau.isOrderOne_iff_forall_flowOfLipschitz_isLittleO`,
  `ButcherTableau.exists_isOrderOne_explicitStep_isLittleO_and_not`,
  `ButcherTableau.norm_localTruncationDefect_explicitStep_le`,
  `ButcherTableau.norm_explicitStep_iterate_sub_flowOfLipschitz_le`,
  `ButcherTableau.exists_explicitStep_iterate_sub_flowOfLipschitz_le`.
- **Stage-order barriers and Kutta's classical 3-stage RK3 tableau**:
  `ButcherTableau.not_isLinearAutonomousOrder_of_lt`,
  `ButcherTableau.not_isLittleO_explicitStep_linear_of_isExplicit`,
  `ButcherTableau.exists_not_isLittleO_explicitStep_linear_of_isExplicit`,
  `ButcherTableau.not_isOrderThree_of_two_stage`,
  `ButcherTableau.IsOrderThree.isLinearAutonomousOrder_three`,
  `ButcherTableau.kuttaRK3Tableau`, `ButcherTableau.kuttaRK3Tableau_def`,
  `ButcherTableau.kuttaRK3Tableau_matrix_apply`,
  `ButcherTableau.kuttaRK3Tableau_weights_apply`,
  `ButcherTableau.kuttaRK3Tableau_nodes_apply`, `ButcherTableau.kuttaRK3Tableau_isExplicit`,
  `ButcherTableau.kuttaRK3Tableau_isNodeConsistent`,
  `ButcherTableau.kuttaRK3Tableau_isOrderThree`,
  `ButcherTableau.kuttaRK3Tableau_isLinearAutonomousOrder_three`,
  `ButcherTableau.not_kuttaRK3Tableau_isLinearAutonomousOrder_four`,
  `ButcherTableau.kuttaRK3Tableau_rowSumNorm`,
  `ButcherTableau.kuttaRK3Tableau_weightNorm`.
- **Jet-vanishing order equivalence and asymptotic API for `ODE.autonomousJet` /
  `ODE.autonomousTaylorStep`**:
  `ODE.autonomousJet_two_of_hasFDerivAt`, `ODE.autonomousJet_succ_pi_apply`,
  `ODE.contDiff_of_hasDerivAt_autonomous`, `ODE.iteratedDeriv_flowOfLipschitz_eq_autonomousJet`,
  `ODE.contDiff_autonomousTaylorStep`, `ODE.iteratedDeriv_autonomousTaylorStep_zero_of_le`,
  `ODE.iteratedDeriv_autonomousTaylorStep_zero_of_gt`,
  `NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow`,
  `ODE.isBigO_autonomousTaylorStep_sub_of_iteratedDeriv_eq`,
  `ODE.isBigO_autonomousTaylorStep_sub_of_hasDerivAt`,
  `ODE.isBigO_autonomousTaylorStep_sub_flowOfLipschitz`, `ODE.autonomousJet_id`,
  `ODE.exists_autonomousTaylorStep_isBigO_and_not_succ`.

## References

* Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, et al.,
  *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators*,
  arXiv:2105.01303 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Asymptotics ContDiff Topology NNReal

/-! ### Shared Polynomial Asymptotic Helpers -/

section PolyLittleO

private lemma isLittleO_smul_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g r : ℝ → ℝ} (hg : g =o[𝓝 0] r) (v : E) : (fun h : ℝ ↦ g h • v) =o[𝓝 0] r := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rcases eq_or_ne v 0 with rfl | hv
  · filter_upwards with h
    simp only [smul_zero, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    filter_upwards [Asymptotics.isLittleO_iff.mp hg (div_pos hc hv_pos)] with h hh
    rw [norm_smul]
    calc ‖g h‖ * ‖v‖ ≤ (c / ‖v‖ * ‖r h‖) * ‖v‖ := mul_le_mul_of_nonneg_right hh hv_pos.le
      _ = c * ‖r h‖ := by field_simp [hv_pos.ne']

private lemma isBigO_smul_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g r : ℝ → ℝ} (hg : g =O[𝓝 0] r) (v : E) : (fun h : ℝ ↦ g h • v) =O[𝓝 0] r := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
  refine Asymptotics.isBigO_iff.mpr ⟨|C| * ‖v‖, ?_⟩
  filter_upwards [hC] with h hh
  rw [norm_smul]
  calc ‖g h‖ * ‖v‖ ≤ (C * ‖r h‖) * ‖v‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg v)
    _ ≤ (|C| * ‖r h‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)) (norm_nonneg v)
    _ = |C| * ‖v‖ * ‖r h‖ := by ring

/-- If a vector-valued polynomial `∑ k ∈ Finset.range (n + 1), h ^ k • c k` is `o(h ^ n)` as
`h → 0`, then every coefficient `c k` (`k ≤ n`) vanishes. -/
private lemma coeff_eq_zero_of_sum_pow_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {c : ℕ → E}
    (ho : (fun h : ℝ ↦ ∑ k ∈ Finset.range (n + 1), h ^ k • c k) =o[𝓝 0] fun h : ℝ ↦ h ^ n) :
    ∀ k ≤ n, c k = 0 := by
  intro m hmn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have ho_m : (fun h : ℝ ↦ ∑ k ∈ Finset.range (n + 1), h ^ k • c k) =o[𝓝 0] fun h : ℝ ↦ h ^ m :=
      hmn.eq_or_lt.elim (fun h ↦ h ▸ ho)
        fun hlt ↦ ho.trans_isBigO (Asymptotics.isLittleO_pow_pow hlt).isBigO
    have hsplit : ∀ h : ℝ, (∑ k ∈ Finset.range (n + 1), h ^ k • c k) =
        h ^ m • c m + h ^ (m + 1) • ∑ j ∈ Finset.range (n - m), h ^ j • c (m + 1 + j) := fun h ↦ by
      rw [show n + 1 = (m + 1) + (n - m) by omega, Finset.sum_range_add, Finset.sum_range_succ]
      have hzero : ∑ x ∈ Finset.range m, h ^ x • c x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hxm : x < m := Finset.mem_range.mp hx
        rw [ih x hxm (by omega), smul_zero]
      rw [hzero, zero_add, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← pow_add]
    have htail_cont : Continuous fun h : ℝ ↦
        ∑ j ∈ Finset.range (n - m), h ^ j • c (m + 1 + j) := by fun_prop
    have htail_bigO : (fun h : ℝ ↦ ∑ j ∈ Finset.range (n - m), h ^ j • c (m + 1 + j)) =O[𝓝 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      htail_cont.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
    have hrem_littleO : (fun h : ℝ ↦ h ^ (m + 1) •
        ∑ j ∈ Finset.range (n - m), h ^ j • c (m + 1 + j)) =o[𝓝 0] fun h : ℝ ↦ h ^ m := by
      simpa only [smul_eq_mul, mul_one] using
        (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self m)).smul_isBigO htail_bigO
    have hterm_littleO : (fun h : ℝ ↦ h ^ m • c m) =o[𝓝 0] fun h : ℝ ↦ h ^ m :=
      (ho_m.sub hrem_littleO).congr'
        (Eventually.of_forall fun h ↦ by dsimp only; rw [hsplit h, add_sub_cancel_right])
        EventuallyEq.rfl
    by_contra hcm
    have hpos : 0 < ‖c m‖ / 2 := half_pos (norm_pos_iff.mpr hcm)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hterm_littleO hpos)
    let h₀ : ℝ := δ / 2
    have hh₀_pos : 0 < h₀ := half_pos hδ_pos
    have hdist : dist h₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
      exact half_lt_self hδ_pos
    have hbound := hδ hdist
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hh₀_pos] at hbound
    have hle : ‖c m‖ ≤ ‖c m‖ / 2 := le_of_mul_le_mul_left (by linarith) (pow_pos hh₀_pos m)
    linarith [norm_pos_iff.mpr hcm]

end PolyLittleO

namespace ButcherTableau

/-! ### Order-One Consistency and $O(h)$ Global Convergence of Explicit RK Tableaus -/

section Consistency

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any continuous vector field `f : E → E`, every explicit stage trajectory
`h ↦ T.explicitStages f h y₀ i` is continuous on `ℝ`. -/
theorem continuous_explicitStages (T : ButcherTableau s) {f : E → E} (hf : Continuous f)
    (y₀ : E) (i : Fin s) : Continuous fun h : ℝ ↦ T.explicitStages f h y₀ i := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [funext fun h ↦ T.explicitStages_apply f h y₀ ⟨m, hm⟩]
    have hterm : ∀ j : Fin s, Continuous fun h : ℝ ↦
        if j.val < m then T.matrix ⟨m, hm⟩ j • f (T.explicitStages f h y₀ j) else 0 := fun j ↦ by
      by_cases hjm : j.val < m <;> simp only [hjm, ↓reduceIte]
      · exact continuous_const.smul (hf.comp (ih j.val hjm j.isLt))
      · exact continuous_const
    fun_prop

/-- As `h → 0`, each explicit internal stage `T.explicitStages f h y₀ i` converges to `y₀`
whenever `f` is continuous. -/
theorem tendsto_explicitStages_zero (T : ButcherTableau s) {f : E → E} (hf : Continuous f)
    (y₀ : E) (i : Fin s) :
    Tendsto (fun h : ℝ ↦ T.explicitStages f h y₀ i) (𝓝 0) (𝓝 y₀) :=
  (T.continuous_explicitStages hf y₀ i).tendsto' 0 y₀ (T.explicitStages_zero_step f y₀ i)

/-- For a continuous vector field `f`, each scaled stage slope deviation
`h • f (T.explicitStages f h y₀ i) - h • f y₀` is `o(h)` as `h → 0`. -/
theorem isLittleO_smul_explicitStages_sub (T : ButcherTableau s) {f : E → E} (hf : Continuous f)
    (y₀ : E) (i : Fin s) :
    (fun h : ℝ ↦ h • f (T.explicitStages f h y₀ i) - h • f y₀) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : Tendsto (fun h : ℝ ↦ f (T.explicitStages f h y₀ i) - f y₀) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      ((hf.tendsto y₀).comp (T.tendsto_explicitStages_zero hf y₀ i)).sub
        (tendsto_const_nhds (x := f y₀))
  filter_upwards [tendsto_zero_iff_norm_tendsto_zero.mp hcont (Iic_mem_nhds hc)] with h hh
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, id_eq, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg h)

/-- Quantitative stage departure bound for an `L`-Lipschitz vector field (`0 ≤ L`):
`‖T.explicitStages f h y₀ i - y₀‖ ≤
  |h| * T.rowSumNorm * (1 + |h| * T.rowSumNorm * L) ^ (i.1 - 1) * ‖f y₀‖`. -/
theorem norm_explicitStages_sub_self_le (T : ButcherTableau s) {f : E → E} {L : ℝ}
    (hL_nn : 0 ≤ L) (hf : ∀ u v, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (y₀ : E) (i : Fin s) :
    ‖T.explicitStages f h y₀ i - y₀‖ ≤
      |h| * T.rowSumNorm * (1 + |h| * T.rowSumNorm * L) ^ (i.val - 1) * ‖f y₀‖ := by
  let R : ℝ := |h| * T.rowSumNorm * L
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL_nn
  have h1R : 1 ≤ 1 + R := le_add_of_nonneg_right hR_nn
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · rw [T.explicitStages_apply]
      simp only [not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero, add_zero, sub_self,
        norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg)
        (pow_nonneg (by positivity) _)) (norm_nonneg _)
    · rw [T.explicitStages_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hfj_le : ∀ j : Fin s, j.val < k + 1 →
          ‖f (T.explicitStages f h y₀ j)‖ ≤ (1 + R) ^ k * ‖f y₀‖ := fun j hjk ↦ by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
        · have hj_eq : T.explicitStages f h y₀ j = y₀ := by
            rw [T.explicitStages_apply, hj0]; simp
          rw [hj_eq]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1R)
        · calc ‖f (T.explicitStages f h y₀ j)‖
              ≤ ‖f y₀‖ + ‖f (T.explicitStages f h y₀ j) - f y₀‖ := norm_le_insert' _ (f y₀)
            _ ≤ ‖f y₀‖ + L * ‖T.explicitStages f h y₀ j - y₀‖ := add_le_add le_rfl (hf _ _)
            _ ≤ ‖f y₀‖ + L * (|h| * T.rowSumNorm * (1 + R) ^ (j.val - 1) * ‖f y₀‖) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih j.val hjk j.isLt) hL_nn)
            _ = (1 + R * (1 + R) ^ (j.val - 1)) * ‖f y₀‖ := by dsimp only [R]; ring
            _ ≤ ((1 + R) ^ (j.val - 1) + R * (1 + R) ^ (j.val - 1)) * ‖f y₀‖ :=
                mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ h1R (n := j.val - 1)])
                  (norm_nonneg _)
            _ = (1 + R) ^ j.val * ‖f y₀‖ := by
                conv_rhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
                ring
            _ ≤ (1 + R) ^ k * ‖f y₀‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1R (by omega)) (norm_nonneg _)
      have hsum_le : ‖∑ j : Fin s,
          if j.val < k + 1 then T.matrix ⟨k + 1, hm⟩ j • f (T.explicitStages f h y₀ j) else 0‖ ≤
            T.rowSumNorm * ((1 + R) ^ k * ‖f y₀‖) := by
        calc ‖∑ j : Fin s,
              if j.val < k + 1 then T.matrix ⟨k + 1, hm⟩ j • f (T.explicitStages f h y₀ j) else 0‖
            ≤ ∑ j : Fin s, |T.matrix ⟨k + 1, hm⟩ j| * ((1 + R) ^ k * ‖f y₀‖) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              by_cases hjk : j.val < k + 1
              · simp only [hjk, ↓reduceIte, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hfj_le j hjk) (abs_nonneg _)
              · simp only [hjk, ↓reduceIte, norm_zero]
                exact mul_nonneg (abs_nonneg _)
                  (mul_nonneg (pow_nonneg (by positivity) k) (norm_nonneg _))
          _ = (∑ j : Fin s, |T.matrix ⟨k + 1, hm⟩ j|) * ((1 + R) ^ k * ‖f y₀‖) := by
              rw [← Finset.sum_mul]
          _ ≤ T.rowSumNorm * ((1 + R) ^ k * ‖f y₀‖) :=
              mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm ⟨k + 1, hm⟩)
                (mul_nonneg (pow_nonneg (by positivity) k) (norm_nonneg _))
      have hbound_step := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg h)
      dsimp only [R] at hbound_step
      simpa only [Nat.add_sub_cancel, mul_assoc] using hbound_step

/-- If `T` satisfies `IsOrderOne` (`∑_i b_i = 1`), `f : E → E` is continuous, and `y : ℝ → E`
satisfies `y 0 = y₀` and `HasDerivAt y (f y₀) 0`, then the one-step error
`T.explicitStep f h y₀ - y h` is `o(h)` as `h → 0`. -/
theorem isLittleO_explicitStep_sub_of_isOrderOne (T : ButcherTableau s) (hT : T.IsOrderOne)
    {f : E → E} (hf : Continuous f) {y : ℝ → E} {y₀ : E} (hy0 : y 0 = y₀)
    (hy' : HasDerivAt y (f y₀) 0) :
    (fun h : ℝ ↦ T.explicitStep f h y₀ - y h) =o[𝓝 0] id := by
  have hsum_weights : ∑ i : Fin s, T.weights i = 1 := T.isOrderOne_iff.mp hT
  have hstages_littleO :
      (fun h : ℝ ↦ ∑ i : Fin s,
        T.weights i • (h • f (T.explicitStages f h y₀ i) - h • f y₀)) =o[𝓝 0] id := by
    have hsum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦
      (T.isLittleO_smul_explicitStages_sub hf y₀ i).const_smul_left (T.weights i)
    exact hsum.congr' (Eventually.of_forall fun h ↦ by simp [Finset.sum_apply]) EventuallyEq.rfl
  have hy_littleO : (fun h : ℝ ↦ y h - y₀ - h • f y₀) =o[𝓝 0] id :=
    hy'.isLittleO.congr' (Eventually.of_forall fun h ↦ by dsimp only; rw [hy0, sub_zero])
      (Eventually.of_forall fun h ↦ sub_zero h)
  refine (hstages_littleO.sub hy_littleO).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [T.explicitStep_eq_add_smul, Finset.smul_sum]
  have hf0 : h • f y₀ = ∑ i : Fin s, T.weights i • (h • f y₀) := by
    rw [← Finset.sum_smul, hsum_weights, one_smul]
  calc (∑ i : Fin s, T.weights i • (h • f (T.explicitStages f h y₀ i) - h • f y₀)) -
        (y h - y₀ - h • f y₀)
      = (∑ i : Fin s, h • (T.weights i • f (T.explicitStages f h y₀ i))) -
          (∑ i : Fin s, T.weights i • (h • f y₀)) - (y h - y₀ - h • f y₀) := by
        simp only [smul_sub, Finset.sum_sub_distrib, smul_comm h]
    _ = y₀ + (∑ i : Fin s, h • (T.weights i • f (T.explicitStages f h y₀ i))) - y h := by
        rw [← hf0]; abel

/-- Along the exact flow `TauCeti.flowOfLipschitz f hf` on a Banach space, `T.IsOrderOne`
implies that `localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) h y₀`
is `o(h)` as `h → 0`. -/
theorem isLittleO_localTruncationDefect_flowOfLipschitz_of_isOrderOne [CompleteSpace E]
    (T : ButcherTableau s) (hT : T.IsOrderOne) {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    (y₀ : E) :
    (fun h : ℝ ↦
      localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) h y₀) =o[𝓝 0] id := by
  have hy0 : TauCeti.flowOfLipschitz f hf 0 y₀ = y₀ := Flow.map_zero_apply _ _
  have hy' : HasDerivAt (fun h : ℝ ↦ TauCeti.flowOfLipschitz f hf h y₀) (f y₀) 0 := by
    simpa only [hy0] using TauCeti.hasDerivAt_flowOfLipschitz hf y₀ 0
  exact (T.isLittleO_explicitStep_sub_of_isOrderOne hT hf.continuous hy0 hy').congr'
    (Eventually.of_forall fun h ↦ by dsimp only; rw [localTruncationDefect_apply]) EventuallyEq.rfl

/-- Converse sharpness: if `T.explicitStep` is consistent (`o(h)` local error) on a single
nonzero constant vector field `fun _ ↦ v` (`v ≠ 0`) at `y₀`, then `T.IsOrderOne` holds. -/
theorem isOrderOne_of_isLittleO_const (T : ButcherTableau s) {v : E} (hv : v ≠ 0) {y₀ : E}
    (ho : (fun h : ℝ ↦ T.explicitStep (fun _ : E ↦ v) h y₀ - (y₀ + h • v)) =o[𝓝 0] id) :
    T.IsOrderOne := by
  rw [T.isOrderOne_iff]
  let δ : ℝ := (∑ i : Fin s, T.weights i) - 1
  have hdiff : ∀ h : ℝ, T.explicitStep (fun _ : E ↦ v) h y₀ - (y₀ + h • v) = (h * δ) • v :=
    fun h ↦ by
      rw [T.explicitStep_eq_add_smul, ← Finset.sum_smul, smul_smul, show δ = _ from rfl,
        mul_sub, mul_one, sub_smul]
      abel
  have hδ0 : δ = 0 := by
    by_contra hδ
    have hc_pos : 0 < |δ| * ‖v‖ / 2 := half_pos (mul_pos (abs_pos.mpr hδ) (norm_pos_iff.mpr hv))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp ho hc_pos)
    let h₀ : ℝ := r / 2
    have hh₀_pos : 0 < h₀ := half_pos hr_pos
    have hdist : dist h₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]; exact half_lt_self hr_pos
    have hbound := hr hdist
    rw [hdiff h₀, norm_smul, Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_mul,
      abs_of_pos hh₀_pos] at hbound
    have hle : |δ| * ‖v‖ ≤ |δ| * ‖v‖ / 2 := le_of_mul_le_mul_left (by linarith) hh₀_pos
    linarith [mul_pos (abs_pos.mpr hδ) (norm_pos_iff.mpr hv)]
  linarith

/-- Necessary and sufficient condition for order-1 consistency on any nontrivial normed space:
`T.IsOrderOne` holds if and only if `T.explicitStep f h y₀ - y h = o(h)` as `h → 0` for every
continuous vector field `f : E → E` and curve `y` satisfying `y 0 = y₀` and
`HasDerivAt y (f y₀) 0`. -/
theorem isOrderOne_iff_forall_isLittleO [Nontrivial E] (T : ButcherTableau s) :
    T.IsOrderOne ↔
      ∀ (f : E → E), Continuous f → ∀ (y : ℝ → E) (y₀ : E),
        y 0 = y₀ → HasDerivAt y (f y₀) 0 →
          (fun h : ℝ ↦ T.explicitStep f h y₀ - y h) =o[𝓝 0] id := by
  refine ⟨fun hT f hf y y₀ hy0 hy' ↦ T.isLittleO_explicitStep_sub_of_isOrderOne hT hf hy0 hy',
    fun hall ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hy' : HasDerivAt (fun h : ℝ ↦ (0 : E) + h • v) v 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (0 : E)
    rwa [one_smul] at hd
  exact T.isOrderOne_of_isLittleO_const hv
    (hall (fun _ ↦ v) continuous_const (fun h ↦ 0 + h • v) 0 (by simp) hy')

/-- Necessary and sufficient condition for order-1 consistency in terms of exact Lipschitz flows
on any nontrivial Banach space. -/
theorem isOrderOne_iff_forall_flowOfLipschitz_isLittleO [CompleteSpace E] [Nontrivial E]
    (T : ButcherTableau s) :
    T.IsOrderOne ↔
      ∀ (f : E → E) {K : NNReal} (hf : LipschitzWith K f) (y₀ : E),
        (fun h : ℝ ↦
          localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) h y₀) =o[𝓝 0]
            id := by
  refine ⟨fun hT f _ hf y₀ ↦
      T.isLittleO_localTruncationDefect_flowOfLipschitz_of_isOrderOne hT hf y₀, fun hall ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hf_lip : LipschitzWith 0 (fun _ : E ↦ v) := LipschitzWith.const v
  have hflow : ∀ h : ℝ, TauCeti.flowOfLipschitz (fun _ : E ↦ v) hf_lip h 0 = 0 + h • v := fun h ↦ by
    have heq := TauCeti.eq_flowOfLipschitz hf_lip (γ := fun s : ℝ ↦ (0 : E) + s • v)
      (fun t : ℝ ↦ by
        have hd := ((hasDerivAt_id' t).smul_const v).const_add (0 : E)
        rwa [one_smul] at hd) h
    rw [zero_smul, add_zero] at heq
    exact heq.symm
  refine T.isOrderOne_of_isLittleO_const hv (y₀ := 0)
    ((hall (fun _ : E ↦ v) hf_lip 0).congr'
      (Eventually.of_forall fun h ↦ by dsimp only; rw [localTruncationDefect_apply, hflow h])
      EventuallyEq.rfl)

end Consistency

/-! ### Quantitative $O(h^2)$ Local Error and $O(h)$ Global Convergence -/

section GlobalConvergenceOne

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma gronwallBound_zero_le_exp_mul (L ε t : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    gronwallBound 0 L ε t ≤ ε * Real.exp (L * t) * t := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [gronwallBound_K0]; dsimp only; rw [zero_mul, Real.exp_zero, mul_one, zero_add]
  · rw [gronwallBound_of_K_ne_0 hL_pos.ne']; dsimp only; rw [zero_mul, zero_add]
    have hexp_neg : 1 - L * t ≤ Real.exp (-(L * t)) := by linarith [Real.add_one_le_exp (-(L * t))]
    have hprod : (1 - L * t) * Real.exp (L * t) ≤ 1 := by
      calc (1 - L * t) * Real.exp (L * t)
          ≤ Real.exp (-(L * t)) * Real.exp (L * t) :=
            mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ε / L * (Real.exp (L * t) - 1)
        ≤ ε / L * (L * t * Real.exp (L * t)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hL_pos.le)
      _ = ε * Real.exp (L * t) * t := by field_simp [hL_pos.ne']

private lemma norm_flowOfLipschitz_sub_self_le_gronwallBound {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.flowOfLipschitz f hf t x - x‖ ≤ gronwallBound 0 (K : ℝ) ‖f x‖ t := by
  let u : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz f hf τ x - x
  have hu_deriv : ∀ τ : ℝ, HasDerivAt u (f (TauCeti.flowOfLipschitz f hf τ x)) τ := fun τ ↦
    (TauCeti.hasDerivAt_flowOfLipschitz hf x τ).sub_const x
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun τ ↦ (hu_deriv τ).continuousAt).continuousOn
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont
    (fun τ _ ↦ (hu_deriv τ).hasDerivWithinAt) (δ := 0) (K := (K : ℝ)) (ε := ‖f x‖)
    (by dsimp only [u]; rw [Flow.map_zero_apply, sub_self, norm_zero])
    (fun τ _ ↦ by
      calc ‖f (TauCeti.flowOfLipschitz f hf τ x)‖
          ≤ ‖f (TauCeti.flowOfLipschitz f hf τ x) - f x‖ + ‖f x‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (f (TauCeti.flowOfLipschitz f hf τ x) - f x) (f x)
        _ ≤ (K : ℝ) * ‖u τ‖ + ‖f x‖ := add_le_add (hf.norm_sub_le _ _) le_rfl)
    t ⟨ht, le_rfl⟩
  simpa only [u, sub_zero] using hbound

private lemma norm_apply_flowOfLipschitz_le {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖f (TauCeti.flowOfLipschitz f hf t x)‖ ≤ Real.exp ((K : ℝ) * t) * ‖f x‖ := by
  have hdep := norm_flowOfLipschitz_sub_self_le_gronwallBound hf x ht
  have hlip : ‖f (TauCeti.flowOfLipschitz f hf t x)‖ ≤
      (K : ℝ) * gronwallBound 0 (K : ℝ) ‖f x‖ t + ‖f x‖ := by
    calc ‖f (TauCeti.flowOfLipschitz f hf t x)‖
        ≤ ‖f (TauCeti.flowOfLipschitz f hf t x) - f x‖ + ‖f x‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (f (TauCeti.flowOfLipschitz f hf t x) - f x) (f x)
      _ ≤ (K : ℝ) * ‖TauCeti.flowOfLipschitz f hf t x - x‖ + ‖f x‖ :=
          add_le_add (hf.norm_sub_le _ _) le_rfl
      _ ≤ (K : ℝ) * gronwallBound 0 (K : ℝ) ‖f x‖ t + ‖f x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdep K.coe_nonneg) le_rfl
  rcases K.coe_nonneg.eq_or_lt with hK0 | hK_pos
  · rw [← hK0] at hlip ⊢
    simpa only [zero_mul, zero_add, Real.exp_zero, one_mul] using hlip
  · rw [gronwallBound_of_K_ne_0 hK_pos.ne'] at hlip
    dsimp only at hlip
    rw [zero_mul, zero_add] at hlip
    refine hlip.trans_eq ?_
    field_simp [hK_pos.ne']; ring

private lemma norm_euler_sub_flowOfLipschitz_le {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (x : E) {h : ℝ} (hh : 0 ≤ h) :
    ‖(x + h • f x) - TauCeti.flowOfLipschitz f hf h x‖ ≤
      ((K : ℝ) * Real.exp ((K : ℝ) * h) / 2) * ‖f x‖ * h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  let C : ℝ := (K : ℝ) * Real.exp ((K : ℝ) * h) * ‖f x‖
  let G : ℝ → E := fun s ↦ (x + s • f x) - TauCeti.flowOfLipschitz f hf s x
  let B : ℝ → ℝ := fun s ↦ C * s ^ 2 / 2
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (f x - f (TauCeti.flowOfLipschitz f hf s x)) s := fun s ↦ by
    have hd := ((hasDerivAt_id' s).smul_const (f x)).const_add x
    rw [one_smul] at hd
    exact hd.sub (TauCeti.hasDerivAt_flowOfLipschitz hf x s)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (C * s) s := fun s ↦ by
    convert ((hasDerivAt_pow 2 s).const_mul C).div_const 2 using 1; ring
  have hG_cont : ContinuousOn G (Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt).continuousOn
  have h0_le : ‖G 0‖ ≤ B 0 := by
    dsimp only [G, B]; rw [zero_smul, add_zero, Flow.map_zero_apply, sub_self, norm_zero]; norm_num
  have hnorm_le := image_norm_le_of_norm_deriv_right_le_deriv_boundary hG_cont
    (fun s _ ↦ (hG_deriv s).hasDerivWithinAt) h0_le hB_deriv
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1
      have hdep := (norm_flowOfLipschitz_sub_self_le_gronwallBound hf x hs0).trans
        (gronwallBound_zero_le_exp_mul (K : ℝ) ‖f x‖ s K.coe_nonneg (norm_nonneg _))
      have hexp_le : Real.exp ((K : ℝ) * s) ≤ Real.exp ((K : ℝ) * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le K.coe_nonneg)
      calc ‖f x - f (TauCeti.flowOfLipschitz f hf s x)‖
          ≤ (K : ℝ) * ‖x - TauCeti.flowOfLipschitz f hf s x‖ := hf.norm_sub_le _ _
        _ = (K : ℝ) * ‖TauCeti.flowOfLipschitz f hf s x - x‖ := by rw [norm_sub_rev]
        _ ≤ (K : ℝ) * (‖f x‖ * Real.exp ((K : ℝ) * s) * s) :=
            mul_le_mul_of_nonneg_left hdep K.coe_nonneg
        _ ≤ (K : ℝ) * (‖f x‖ * Real.exp ((K : ℝ) * h) * s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) hs0) K.coe_nonneg
        _ = C * s := by dsimp only [C]; ring)
    (right_mem_Icc.mpr hh)
  refine hnorm_le.trans_eq ?_
  dsimp only [B, C]; ring

/-- Quantitative $O(h^2)$ local truncation defect bound for any `IsOrderOne` Butcher tableau `T`
and globally `K`-Lipschitz vector field `f` on `[0, h₀]`. -/
theorem norm_localTruncationDefect_explicitStep_le (T : ButcherTableau s) (hT : T.IsOrderOne)
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) {h h₀ : ℝ} (hh : h ∈ Icc 0 h₀) (x : E) :
    ‖localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) h x‖ ≤
      (T.weightNorm * T.rowSumNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) +
        (K : ℝ) * Real.exp ((K : ℝ) * h₀) / 2) * ‖f x‖ * h ^ 2 := by
  have hrow_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
  have hsum_weights : ∑ i : Fin s, T.weights i = 1 := T.isOrderOne_iff.mp hT
  have h_abs : |h| = h := abs_of_nonneg hh.1
  have hh_nn : 0 ≤ h := hh.1
  have hh₀_nn : 0 ≤ h₀ := hh.1.trans hh.2
  have hstep_diff : T.explicitStep f h x - (x + h • f x) =
      h • ∑ i : Fin s, T.weights i • (f (T.explicitStages f h x i) - f x) := by
    rw [T.explicitStep_eq_add_smul]
    have hfx : f x = ∑ i : Fin s, T.weights i • f x := by
      rw [← Finset.sum_smul, hsum_weights, one_smul]
    conv_lhs => rw [show x + h • f x = x + h • ∑ i : Fin s, T.weights i • f x by rw [← hfx]]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [smul_sub]
  have hstage_err : ‖T.explicitStep f h x - (x + h • f x)‖ ≤
      T.weightNorm * T.rowSumNorm * (K : ℝ) *
        (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖ * h ^ 2 := by
    rw [hstep_diff, norm_smul, Real.norm_eq_abs, h_abs]
    have hbase_le : 1 + h * T.rowSumNorm * (K : ℝ) ≤ 1 + h₀ * T.rowSumNorm * (K : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh.2 hrow_nn) K.coe_nonneg)
    have hbase_ge : 1 ≤ 1 + h₀ * T.rowSumNorm * (K : ℝ) := le_add_of_nonneg_right (by positivity)
    have hsum_i : ‖∑ i : Fin s, T.weights i • (f (T.explicitStages f h x i) - f x)‖ ≤
        T.weightNorm * ((K : ℝ) *
          (h * T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖)) := by
      calc ‖∑ i : Fin s, T.weights i • (f (T.explicitStages f h x i) - f x)‖
          ≤ ∑ i : Fin s, |T.weights i| * ‖f (T.explicitStages f h x i) - f x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ i : Fin s, |T.weights i| * ((K : ℝ) *
              (h * T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖)) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (hf.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
            have hst := T.norm_explicitStages_sub_self_le K.coe_nonneg
              (fun u v ↦ hf.norm_sub_le u v) h x i
            rw [h_abs] at hst
            refine hst.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh_nn hrow_nn)) (norm_nonneg _))
            exact (pow_le_pow_left₀ (by positivity) hbase_le (i.val - 1)).trans
              (pow_le_pow_right₀ hbase_ge (Nat.sub_le_sub_right i.isLt.le 1))
        _ = T.weightNorm * ((K : ℝ) *
              (h * T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖)) := by
            rw [← Finset.sum_mul, T.weightNorm_def]
    calc h * ‖∑ i : Fin s, T.weights i • (f (T.explicitStages f h x i) - f x)‖
        ≤ h * (T.weightNorm * ((K : ℝ) *
            (h * T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖))) :=
          mul_le_mul_of_nonneg_left hsum_i hh_nn
      _ = T.weightNorm * T.rowSumNorm * (K : ℝ) *
            (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f x‖ * h ^ 2 := by ring
  have heuler_err : ‖(x + h • f x) - TauCeti.flowOfLipschitz f hf h x‖ ≤
      ((K : ℝ) * Real.exp ((K : ℝ) * h₀) / 2) * ‖f x‖ * h ^ 2 :=
    (norm_euler_sub_flowOfLipschitz_le hf x hh_nn).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.2 K.coe_nonneg)) K.coe_nonneg)
            zero_le_two) (norm_nonneg _)) (sq_nonneg h)
  rw [localTruncationDefect_apply]
  calc ‖T.explicitStep f h x - TauCeti.flowOfLipschitz f hf h x‖
      ≤ ‖T.explicitStep f h x - (x + h • f x)‖ +
          ‖(x + h • f x) - TauCeti.flowOfLipschitz f hf h x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (T.weightNorm * T.rowSumNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) +
          (K : ℝ) * Real.exp ((K : ℝ) * h₀) / 2) * ‖f x‖ * h ^ 2 := by
        linarith [add_le_add hstage_err heuler_err]

/-- Explicit $O(h)$ global convergence bound for any `IsOrderOne` Butcher tableau `T` and
globally `K`-Lipschitz vector field `f` over a finite horizon `[0, T_hor]`. -/
theorem norm_explicitStep_iterate_sub_flowOfLipschitz_le (T : ButcherTableau s)
    (hT : T.IsOrderOne) {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    (T_hor : ℝ) {h h₀ : ℝ} (hh : h ∈ Ioc 0 h₀) (y₀ x₀ : E) {n : ℕ} (hn : (n : ℝ) * h ≤ T_hor) :
    let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    let C_loc : ℝ :=
      (T.weightNorm * T.rowSumNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) +
        (K : ℝ) * Real.exp ((K : ℝ) * h₀) / 2) * (Real.exp ((K : ℝ) * T_hor) * ‖f x₀‖)
    ‖(T.explicitStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h * gronwallEnvelope Λ (n * h) := by
  intro Λ C_loc
  have hrow_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
  have hw_nn : 0 ≤ T.weightNorm := T.weightNorm_nonneg
  have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hC_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  have hinc : HasLipschitzIncrement (T.explicitStep f) h₀ Λ :=
    T.hasLipschitzIncrement_explicitStep K.coe_nonneg (fun u v ↦ hf.norm_sub_le u v) h₀
  have hloc : ∀ τ ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T_hor - τ),
      ‖localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) τ
        (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ C_loc * τ ^ (1 + 1) := by
    intro τ hτ t ht
    have ht_le : t ≤ T_hor := by linarith [ht.2, hτ.1]
    have hft : ‖f (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ Real.exp ((K : ℝ) * T_hor) * ‖f x₀‖ :=
      (norm_apply_flowOfLipschitz_le hf x₀ ht.1).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le K.coe_nonneg)) (norm_nonneg _))
    refine (T.norm_localTruncationDefect_explicitStep_le hT hf ⟨hτ.1.le, hτ.2⟩ _).trans ?_
    dsimp only [C_loc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hft (by positivity)) (sq_nonneg τ)
  simpa only [pow_one] using
    norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope (p := 1) hf y₀ x₀ hinc hΛ_nn hC_nn hloc
      hh hn

/-- Uniform $O(h)$ global convergence for any `IsOrderOne` Butcher tableau `T` and globally
`K`-Lipschitz vector field `f` across `h ∈ Ioc 0 h₀` and `(n : ℝ) * h ≤ T_hor`. -/
theorem exists_explicitStep_iterate_sub_flowOfLipschitz_le (T : ButcherTableau s)
    (hT : T.IsOrderOne) {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    (h₀ T_hor : ℝ) (x₀ : E) :
    let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + max h₀ 0 * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    ∃ C_glob ≥ 0, ∀ {h : ℝ}, h ∈ Ioc 0 h₀ → ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T_hor →
      ‖(T.explicitStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
        Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_glob * h := by
  intro Λ
  have hrow_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
  have hw_nn : 0 ≤ T.weightNorm := T.weightNorm_nonneg
  let h₀' : ℝ := max h₀ 0
  let T' : ℝ := max T_hor 0
  let C_loc : ℝ :=
    (T.weightNorm * T.rowSumNorm * (K : ℝ) * (1 + h₀' * T.rowSumNorm * (K : ℝ)) ^ (s - 1) +
      (K : ℝ) * Real.exp ((K : ℝ) * h₀') / 2) * (Real.exp ((K : ℝ) * T') * ‖f x₀‖)
  have hh₀'_nn : 0 ≤ h₀' := le_max_right _ _
  have hT'_nn : 0 ≤ T' := le_max_right _ _
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hC_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  refine ⟨C_loc * gronwallEnvelope Λ T',
    mul_nonneg hC_nn (gronwallEnvelope_nonneg hΛ_nn hT'_nn), fun {h} hh y₀ {n} hn ↦ ?_⟩
  have hh' : h ∈ Ioc 0 h₀' := ⟨hh.1, hh.2.trans (le_max_left _ _)⟩
  have hn' : (n : ℝ) * h ≤ T' := hn.trans (le_max_left _ _)
  have hmain : ‖(T.explicitStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h * gronwallEnvelope Λ (n * h) :=
    T.norm_explicitStep_iterate_sub_flowOfLipschitz_le hT hf T' hh' y₀ x₀ hn'
  have henv_le : gronwallEnvelope Λ (n * h) ≤ gronwallEnvelope Λ T' := by
    rcases hΛ_nn.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0, gronwallEnvelope_zero_left, gronwallEnvelope_zero_left]; exact hn'
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn' hΛ_nn)) 1) hΛ_nn
  have hmul : C_loc * h * gronwallEnvelope Λ (n * h) ≤ C_loc * gronwallEnvelope Λ T' * h := by
    rw [mul_assoc, mul_comm h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv_le hC_nn) hh.1.le
  linarith

end GlobalConvergenceOne

/-! ### Classical Explicit Stage-Order Barriers -/

section StageBarriers

/-- Linear-autonomous stage-order barrier: no `s`-stage explicit Runge–Kutta tableau satisfies
`IsLinearAutonomousOrder p` when `s < p`. -/
theorem not_isLinearAutonomousOrder_of_lt {s p : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (hsp : s < p) : ¬ T.IsLinearAutonomousOrder p := by
  intro hord
  have hs := T.isLinearAutonomousOrder_iff.mp hord s (Finset.mem_range.mpr hsp)
  have hzero : ∑ i : Fin s, T.weights i * T.iterStageCoeff i s = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [T.iterStageCoeff_eq_zero_of_le hT le_rfl i, mul_zero]
  rw [hzero] at hs
  linarith [show (0 : ℝ) < 1 / ((s + 1).factorial : ℝ) by positivity]

/-- Analytic linear stage-order barrier: for any `s`-stage explicit tableau `T`, nonzero scalar
`a ≠ 0`, and nonzero state `y₀ ≠ 0` in a real normed space `E`, the local error on the linear
autonomous ODE `y' = a • y` cannot be `o(h ^ (s + 1))` as `h → 0`. -/
theorem not_isLittleO_explicitStep_linear_of_isExplicit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit) {a : ℝ} (ha : a ≠ 0)
    {y₀ : E} (hy₀ : y₀ ≠ 0) :
    ¬ ((fun h : ℝ ↦ T.explicitStep (fun y : E ↦ a • y) h y₀ - Real.exp (a * h) • y₀) =o[𝓝 0]
        fun h : ℝ ↦ h ^ (s + 1)) := by
  intro ho
  let A : Module.End ℝ E := a • LinearMap.id
  have hApow : ∀ m : ℕ, (A ^ m) y₀ = (a ^ m) • y₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change A ((A ^ m) y₀) = a ^ (m + 1) • y₀
      rw [ih, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, pow_succ']
  let pCoeff : ℕ → ℝ := fun k ↦
    if k = 0 then 1
    else if k - 1 < s then (∑ i : Fin s, T.weights i * T.iterStageCoeff i (k - 1)) * a ^ k
    else 0
  have hp0 : pCoeff 0 = 1 := rfl
  have hp_top : pCoeff (s + 1) = 0 := by
    dsimp only [pCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hstep_poly : ∀ h : ℝ, T.explicitStep (fun y : E ↦ a • y) h y₀ =
      (∑ k ∈ Finset.range (s + 2), pCoeff k * h ^ k) • y₀ := fun h ↦ by
    change T.explicitStep A h y₀ = _
    rw [T.explicitStep_linearMap hT A h y₀]
    simp_rw [hApow, smul_smul]
    rw [Finset.sum_range_succ, hp_top, zero_mul, add_zero, Finset.sum_range_succ',
      hp0, pow_zero, mul_one, add_smul, one_smul, add_comm, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hls : l < s := Finset.mem_range.mp hl
    dsimp only [pCoeff]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_left hls]
    congr 1; ring
  have hexp_rem : (fun h : ℝ ↦
      (Real.exp (a * h) - ∑ k ∈ Finset.range (s + 2), (a * h) ^ k / (k.factorial : ℝ)) • y₀) =o[𝓝 0]
        fun h : ℝ ↦ h ^ (s + 1) := by
    have hcomp := (Real.exp_sub_sum_range_succ_isLittleO_pow (s + 1)).comp_tendsto
      (((continuous_const (y := a)).mul continuous_id).tendsto' 0 0 (mul_zero a))
    have hscale : (fun h : ℝ ↦ (a * h) ^ (s + 1)) =O[𝓝 0] fun h : ℝ ↦ h ^ (s + 1) := by
      simpa only [mul_pow] using
        (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (s + 1)) (𝓝 0)).const_mul_left (a ^ (s + 1))
    exact isLittleO_smul_const_vec (hcomp.trans_isBigO hscale) y₀
  let c : ℕ → E := fun k ↦ (pCoeff k - a ^ k / (k.factorial : ℝ)) • y₀
  have hpoly_littleO : (fun h : ℝ ↦ ∑ k ∈ Finset.range (s + 2), h ^ k • c k) =o[𝓝 0]
      fun h : ℝ ↦ h ^ (s + 1) := by
    refine (ho.add hexp_rem).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hstep_poly h, ← sub_smul, ← add_smul, sub_add_sub_cancel, ← Finset.sum_sub_distrib,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; rw [mul_pow, smul_smul]; congr 1; ring
  have hc_top : c (s + 1) = 0 := coeff_eq_zero_of_sum_pow_isLittleO hpoly_littleO (s + 1) le_rfl
  dsimp only [c] at hc_top
  rw [hp_top, zero_sub, neg_smul, neg_eq_zero, smul_eq_zero] at hc_top
  rcases hc_top with ha0 | hy0'
  · have hfac : ((s + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact pow_ne_zero (s + 1) ha ((div_eq_zero_iff.mp ha0).resolve_right hfac)
  · exact hy₀ hy0'

/-- On any nontrivial real normed space `E`, every `s`-stage explicit tableau fails to reach
`o(h ^ (s + 1))` local truncation error on `y' = a • y` (`a ≠ 0`) for some nonzero initial state. -/
theorem exists_not_isLittleO_explicitStep_linear_of_isExplicit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ y₀ : E, y₀ ≠ 0 ∧
      ¬ ((fun h : ℝ ↦ T.explicitStep (fun y : E ↦ a • y) h y₀ - Real.exp (a * h) • y₀) =o[𝓝 0]
          fun h : ℝ ↦ h ^ (s + 1)) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  exact ⟨y₀, hy₀, not_isLittleO_explicitStep_linear_of_isExplicit hT ha hy₀⟩

/-- Classical 2-stage barrier: no 2-stage node-consistent explicit Runge–Kutta tableau satisfies
the classical order-3 Butcher conditions `IsOrderThree`. -/
theorem not_isOrderThree_of_two_stage {T : ButcherTableau 2} (hexp : T.IsExplicit)
    (hnc : T.IsNodeConsistent) : ¬ T.IsOrderThree := by
  intro h3
  have ha00 : T.matrix 0 0 = 0 := T.isExplicit_iff.mp hexp 0 0 le_rfl
  have ha01 : T.matrix 0 1 = 0 := T.isExplicit_iff.mp hexp 0 1 (by decide)
  have ha11 : T.matrix 1 1 = 0 := T.isExplicit_iff.mp hexp 1 1 le_rfl
  have hc0 : T.nodes 0 = 0 := by
    have hrow := T.isNodeConsistent_iff.mp hnc 0
    rwa [Fin.sum_univ_two, ha00, ha01, add_zero] at hrow
  have hcubic := (T.isOrderThree_iff.mp h3).2.2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ha00, ha01, ha11, hc0] at hcubic
  norm_num at hcubic

/-- Every node-consistent Butcher tableau satisfying `IsOrderThree` also satisfies
`IsLinearAutonomousOrder 3`. -/
theorem IsOrderThree.isLinearAutonomousOrder_three {s : ℕ} {T : ButcherTableau s}
    (h3 : T.IsOrderThree) (hnc : T.IsNodeConsistent) : T.IsLinearAutonomousOrder 3 := by
  obtain ⟨h12, _, h4⟩ := T.isOrderThree_iff.mp h3
  obtain ⟨h1_ord, h2⟩ := T.isOrderTwo_iff.mp h12
  have h1 := T.isOrderOne_iff.mp h1_ord
  rw [T.isLinearAutonomousOrder_iff]
  intro l hl
  have hl3 : l < 3 := Finset.mem_range.mp hl
  interval_cases l
  · simpa [Nat.factorial] using h1
  · simp_rw [T.iterStageCoeff_one_eq_nodes hnc]; simpa [Nat.factorial] using h2
  · have hd2 : ∀ i : Fin s, T.iterStageCoeff i 2 = ∑ j : Fin s, T.matrix i j * T.nodes j :=
      fun i ↦ by
        rw [T.iterStageCoeff_succ]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [T.iterStageCoeff_one_eq_nodes hnc]
    have hsum : (∑ i : Fin s, T.weights i * T.iterStageCoeff i 2) =
        ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hd2 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; simpa [Nat.factorial] using h4

end StageBarriers

/-! ### Canonical Kutta 3-Stage 3rd-Order Explicit Tableau -/

section KuttaRK3

/-- Kutta's classical 3-stage, 3rd-order explicit Runge–Kutta Butcher tableau (1901) based on
Simpson's quadrature rule:
`A = [[0, 0, 0], [1/2, 0, 0], [-1, 2, 0]]`, `b = [1/6, 2/3, 1/6]`, `c = [0, 1/2, 1]`. -/
noncomputable def kuttaRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | _ => 1

/-- Definitional unfolding of `kuttaRK3Tableau`. -/
lemma kuttaRK3Tableau_def :
    kuttaRK3Tableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩ := rfl

/-- Coefficient matrix entries of `kuttaRK3Tableau`. -/
@[simp, grind =]
lemma kuttaRK3Tableau_matrix_apply (i j : Fin 3) :
    kuttaRK3Tableau.matrix i j =
      match i.val, j.val with | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0 := rfl

/-- Quadrature weights of `kuttaRK3Tableau`. -/
@[simp, grind =]
lemma kuttaRK3Tableau_weights_apply (i : Fin 3) :
    kuttaRK3Tableau.weights i = match i.val with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6 := rfl

/-- Stage abscissae of `kuttaRK3Tableau`. -/
@[simp, grind =]
lemma kuttaRK3Tableau_nodes_apply (i : Fin 3) :
    kuttaRK3Tableau.nodes i = match i.val with | 0 => 0 | 1 => 1 / 2 | _ => 1 := rfl

/-- `kuttaRK3Tableau` is strictly lower triangular (`IsExplicit`). -/
theorem kuttaRK3Tableau_isExplicit : kuttaRK3Tableau.IsExplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `kuttaRK3Tableau` is node-consistent (`∑_j a_{ij} = c_i`). -/
theorem kuttaRK3Tableau_isNodeConsistent : kuttaRK3Tableau.IsNodeConsistent := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `kuttaRK3Tableau` satisfies all four classical order-3 Butcher conditions (`IsOrderThree`). -/
theorem kuttaRK3Tableau_isOrderThree : kuttaRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_three]

/-- `kuttaRK3Tableau` achieves linear-autonomous order `3`. -/
theorem kuttaRK3Tableau_isLinearAutonomousOrder_three :
    kuttaRK3Tableau.IsLinearAutonomousOrder 3 :=
  kuttaRK3Tableau_isOrderThree.isLinearAutonomousOrder_three kuttaRK3Tableau_isNodeConsistent

/-- `kuttaRK3Tableau` violates linear-autonomous order `4` (3-stage barrier). -/
theorem not_kuttaRK3Tableau_isLinearAutonomousOrder_four :
    ¬ kuttaRK3Tableau.IsLinearAutonomousOrder 4 :=
  ButcherTableau.not_isLinearAutonomousOrder_of_lt kuttaRK3Tableau_isExplicit (by omega)

/-- Row-sum norm of `kuttaRK3Tableau` equals `3`. -/
@[simp, grind =]
lemma kuttaRK3Tableau_rowSumNorm : kuttaRK3Tableau.rowSumNorm = 3 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖kuttaRK3Tableau.matrix i j‖₊) = 3 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe]; push_cast; fin_cases i <;> norm_num [Fin.sum_univ_three]
    · refine le_trans ?_ (Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3,
        ‖kuttaRK3Tableau.matrix i j‖₊) (Finset.mem_univ (2 : Fin 3)))
      rw [← NNReal.coe_le_coe]; push_cast; norm_num [Fin.sum_univ_three]
  rw [hsup]; norm_cast

/-- Weight `ℓ¹`-norm of `kuttaRK3Tableau` equals `1`. -/
@[simp, grind =]
lemma kuttaRK3Tableau_weightNorm : kuttaRK3Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def]; norm_num [Fin.sum_univ_three]

end KuttaRK3

/-- Positive and negative witness on `[Nontrivial E]` separating order-1 consistency:
`forwardEulerTableau` achieves `o(h)` local error on `y' = y`, whereas the zero 1-stage explicit
tableau violates `IsOrderOne` and fails `o(h)` consistency on nonzero constant fields. -/
theorem exists_isOrderOne_explicitStep_isLittleO_and_not {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    (∃ T : ButcherTableau 1, T.IsExplicit ∧ T.IsOrderOne ∧
      ∀ y₀ : E, (fun h : ℝ ↦ T.explicitStep (id : E → E) h y₀ - Real.exp h • y₀) =o[𝓝 0] id) ∧
    (∃ (T : ButcherTableau 1) (v : E), T.IsExplicit ∧ ¬ T.IsOrderOne ∧ v ≠ 0 ∧
      ¬ ((fun h : ℝ ↦ T.explicitStep (fun _ : E ↦ v) h 0 - h • v) =o[𝓝 0] id)) := by
  refine ⟨⟨forwardEulerTableau, forwardEulerTableau_isExplicit, forwardEulerTableau_isOrderOne,
    fun y₀ ↦ ?_⟩, ?_⟩
  · have hy' : HasDerivAt (fun h : ℝ ↦ Real.exp h • y₀) y₀ 0 := by
      simpa only [Real.exp_zero, one_smul] using (Real.hasDerivAt_exp 0).smul_const y₀
    exact forwardEulerTableau.isLittleO_explicitStep_sub_of_isOrderOne
      forwardEulerTableau_isOrderOne continuous_id (by simp) hy'
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let T₀ : ButcherTableau 1 := ⟨0, 0, 0⟩
    have hT₀_not1 : ¬ T₀.IsOrderOne := by rw [ButcherTableau.isOrderOne_iff]; norm_num [T₀]
    refine ⟨T₀, v, fun _ _ _ ↦ rfl, hT₀_not1, hv, fun ho ↦ hT₀_not1 ?_⟩
    exact T₀.isOrderOne_of_isLittleO_const hv (y₀ := 0) (by simpa only [zero_add] using ho)

end ButcherTableau

namespace NumericalAnalysis

section JetVanishingOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isLittleO_sub_sum_iteratedDeriv {g : ℝ → E} {n : ℕ} (hg : ContDiffAt ℝ n g 0) :
    (fun h : ℝ ↦ g h - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) •
      iteratedDeriv k g 0) =o[𝓝 0] fun h : ℝ ↦ h ^ n := by
  have hg_w : ContDiffWithinAt ℝ (n : ℕ∞) g univ 0 :=
    contDiffWithinAt_univ.mpr (by exact_mod_cast hg)
  obtain ⟨u, hu_nhds, hgu⟩ :=
    (contDiffWithinAt_iff_contDiffOn_nhds (n := (n : ℕ∞)) (by simp)).mp hg_w
  rw [insert_eq_of_mem (mem_univ (0 : ℝ)), nhdsWithin_univ] at hu_nhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let s : Set ℝ := Ioo (-δ) δ
  have hs_open : IsOpen s := isOpen_Ioo
  have h0s : (0 : ℝ) ∈ s := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hs_sub : s ⊆ u := fun x hx ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt])
  have hgs : ContDiffOn ℝ n g s := by exact_mod_cast (hgu.mono hs_sub)
  have htaylor := taylor_isLittleO (convex_Ioo (-δ) δ) h0s hgs
  rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds h0s)] at htaylor
  refine htaylor.congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun h ↦ by dsimp only; rw [sub_zero])
  dsimp only
  rw [taylor_within_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_zero, iteratedDerivWithin_of_isOpen hs_open h0s]

/-- Jet-vanishing local-order equivalence: for `g : ℝ → E` satisfying `g 0 = 0` and
`ContDiffAt ℝ (p + 1) g 0`, all derivatives `iteratedDeriv i g 0` for `1 ≤ i ≤ p` vanish if and
only if `g =O[𝓝 0] (fun h ↦ h ^ (p + 1))`. -/
theorem forall_iteratedDeriv_zero_iff_isBigO_pow {g : ℝ → E} {p : ℕ}
    (hg0 : g 0 = 0) (hg : ContDiffAt ℝ (p + 1) g 0) :
    (∀ i ∈ Finset.Icc 1 p, iteratedDeriv i g 0 = 0) ↔
      g =O[𝓝 0] fun h : ℝ ↦ h ^ (p + 1) := by
  have hg_succ : ContDiffAt ℝ ((p + 1 : ℕ)) g 0 := by exact_mod_cast hg
  refine ⟨fun hvan ↦ ?_, fun hbigO i hi ↦ ?_⟩
  · have hrem := (isLittleO_sub_sum_iteratedDeriv hg_succ).isBigO
    have hsum_eq : ∀ h : ℝ,
        (∑ k ∈ Finset.range (p + 1 + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k g 0) =
          (((p + 1).factorial : ℝ)⁻¹ * h ^ (p + 1)) • iteratedDeriv (p + 1) g 0 := fun h ↦ by
      rw [Finset.sum_range_succ]
      have hlow : ∑ k ∈ Finset.range (p + 1),
          ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k g 0 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp [hg0]
          · rw [hvan k (Finset.mem_Icc.mpr ⟨hk_pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩),
              smul_zero]
      rw [hlow, zero_add]
    have htop : (fun h : ℝ ↦
        (((p + 1).factorial : ℝ)⁻¹ * h ^ (p + 1)) • iteratedDeriv (p + 1) g 0) =O[𝓝 0]
          fun h : ℝ ↦ h ^ (p + 1) :=
      isBigO_smul_const_vec
        ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0)).const_mul_left _) _
    exact (hrem.add htop).congr'
      (Eventually.of_forall fun h ↦ by dsimp only; rw [hsum_eq h, sub_add_cancel]) EventuallyEq.rfl
  · have hg_p : ContDiffAt ℝ p g 0 := hg_succ.of_le (by exact_mod_cast Nat.le_succ p)
    have hrem_p := isLittleO_sub_sum_iteratedDeriv hg_p
    have hg_littleO_p : g =o[𝓝 0] fun h : ℝ ↦ h ^ p :=
      hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self p))
    have hpoly_littleO : (fun h : ℝ ↦ ∑ k ∈ Finset.range (p + 1),
        h ^ k • ((k.factorial : ℝ)⁻¹ • iteratedDeriv k g 0)) =o[𝓝 0] fun h : ℝ ↦ h ^ p := by
      refine (hg_littleO_p.sub hrem_p).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [sub_sub_cancel]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
    obtain ⟨_, hip⟩ := Finset.mem_Icc.mp hi
    have hcoeff := coeff_eq_zero_of_sum_pow_isLittleO hpoly_littleO i hip
    exact (smul_eq_zero.mp hcoeff).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)))

end JetVanishingOrder

end NumericalAnalysis

namespace ODE

/-! ### Derivative Recovery and Asymptotic Accuracy for `ODE.autonomousTaylorStep` -/

section AutonomousTaylorAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of `ODE.autonomousJet f 2 y` from an explicit Fréchet derivative
`HasFDerivAt f f' y`. -/
theorem autonomousJet_two_of_hasFDerivAt {f : E → E} {f' : E →L[ℝ] E} {y : E}
    (hf : HasFDerivAt f f' y) : autonomousJet f 2 y = f' (f y) := by
  rw [autonomousJet_two, hf.fderiv]

/-- Coordinate expansion of `ODE.autonomousJet f (m + 1)` on `Fin d → ℝ`: when `autonomousJet f m`
is Fréchet differentiable at `y`, its `i`-th coordinate is the contraction of
`MultiIndex.coordDeriv` partial derivatives against `f y`. -/
theorem autonomousJet_succ_pi_apply {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)} {m : ℕ}
    {y : Fin d → ℝ} (hd : DifferentiableAt ℝ (autonomousJet f m) y) (i : Fin d) :
    autonomousJet f (m + 1) y i =
      ∑ j : Fin d,
        MultiIndex.coordDeriv ℝ j (fun z : Fin d → ℝ ↦ autonomousJet f m z i) y * f y j := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : fderiv ℝ (fun z : Fin d → ℝ ↦ autonomousJet f m z i) y =
      p.comp (fderiv ℝ (autonomousJet f m) y) :=
    (p.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [autonomousJet_succ]
  change p (fderiv ℝ (autonomousJet f m) y (f y)) = _
  rw [← ContinuousLinearMap.comp_apply, ← hcomp, fderiv_apply_eq_sum_coordDeriv_real]

/-- Global regularity bootstrap for autonomous ODE trajectories on `ℝ`: if `f : E → E` is `C^n`
and `∀ t, HasDerivAt y (f (y t)) t`, then `y` is `C^{n + 1}` on `ℝ`. -/
theorem contDiff_of_hasDerivAt_autonomous {f : E → E} {y : ℝ → E} {n : ℕ}
    (hf : ContDiff ℝ n f) (hy : ∀ t : ℝ, HasDerivAt y (f (y t)) t) :
    ContDiff ℝ (n + 1) y :=
  contDiffOn_univ.mp <| TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := n)
    hf.contDiffOn (mapsTo_univ y _) fun t _ ↦ (hy t).hasDerivWithinAt

/-- Specialization of `ODE.iteratedDeriv_eq_autonomousJet` to `TauCeti.flowOfLipschitz`. -/
theorem iteratedDeriv_flowOfLipschitz_eq_autonomousJet [CompleteSpace E] {f : E → E} {K : NNReal}
    (hf_lip : LipschitzWith K f) {n m : ℕ} (hf_cd : ContDiff ℝ n f) (hm : m ≤ n + 1)
    (y₀ : E) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ TauCeti.flowOfLipschitz f hf_lip s y₀) t =
      autonomousJet f m (TauCeti.flowOfLipschitz f hf_lip t y₀) :=
  iteratedDeriv_eq_autonomousJet (TauCeti.hasDerivAt_flowOfLipschitz hf_lip y₀) hf_cd
    (by exact_mod_cast Nat.sub_le_of_le_add hm) t

/-- As a polynomial in `dt : ℝ`, `ODE.autonomousTaylorStep f p y₀` is smooth (`ContDiff ℝ r`) of
arbitrary order `r`. -/
theorem contDiff_autonomousTaylorStep (f : E → E) (p : ℕ) (y₀ : E) {r : ℕ∞ω} :
    ContDiff ℝ r (autonomousTaylorStep f p y₀) := by
  rw [funext (autonomousTaylorStep_def f p y₀)]
  exact ContDiff.sum fun m _ ↦ ((contDiff_id.pow m).div_const _).smul contDiff_const

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → E} (i : ℕ)
    (hg : ∀ m ∈ s, ContDiff ℝ i (g m)) (t : ℝ) :
    iteratedDeriv i (fun h : ℝ ↦ ∑ m ∈ s, g m h) t = ∑ m ∈ s, iteratedDeriv i (g m) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ i (g a) t := (hg a (Finset.mem_insert_self a s)).contDiffAt
    have hs_cd : ContDiffAt ℝ i (fun h : ℝ ↦ ∑ m ∈ s, g m h) t :=
      (ContDiff.sum fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)).contDiffAt
    simp_rw [Finset.sum_insert ha]
    change iteratedDeriv i (g a + fun h : ℝ ↦ ∑ m ∈ s, g m h) t = _
    rw [iteratedDeriv_add ha_cd hs_cd, ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)]

private lemma iteratedDeriv_monomial_div_smul_zero (i m : ℕ) (v : E) :
    iteratedDeriv i (fun h : ℝ ↦ (h ^ m / (m.factorial : ℝ)) • v) 0 =
      if i = m then v else 0 := by
  have hsc : ContDiffAt ℝ i (fun h : ℝ ↦ (m.factorial : ℝ)⁻¹ * h ^ m) 0 :=
    (contDiff_const.mul (contDiff_id.pow m)).contDiffAt
  have heq : (fun h : ℝ ↦ (h ^ m / (m.factorial : ℝ)) • v) =
      fun h : ℝ ↦ ((m.factorial : ℝ)⁻¹ * h ^ m) • v := by
    ext h; rw [div_eq_inv_mul]
  rw [heq, iteratedDeriv_smul_const hsc v, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  by_cases him : i = m
  · subst him
    simp [show (i.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
  · simp [him]

/-- Exact jet recovery at `h = 0`: for `i ≤ p`, the `i`-th derivative of
`ODE.autonomousTaylorStep f p y₀` at `0` equals `ODE.autonomousJet f i y₀`. -/
theorem iteratedDeriv_autonomousTaylorStep_zero_of_le (f : E → E) {p i : ℕ} (hi : i ≤ p)
    (y₀ : E) :
    iteratedDeriv i (autonomousTaylorStep f p y₀) 0 = autonomousJet f i y₀ := by
  rw [funext (autonomousTaylorStep_def f p y₀), iteratedDeriv_finset_sum (Finset.range (p + 1)) i
    (g := fun m h ↦ (h ^ m / (m.factorial : ℝ)) • autonomousJet f m y₀)
    (fun m _ ↦ ((contDiff_id.pow m).div_const _).smul contDiff_const)]
  simp_rw [iteratedDeriv_monomial_div_smul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun _ _ hmi ↦ ite_eq_right hmi.symm
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem

/-- Above the truncation degree (`p < i`), the `i`-th derivative of
`ODE.autonomousTaylorStep f p y₀` at `0` vanishes. -/
theorem iteratedDeriv_autonomousTaylorStep_zero_of_gt (f : E → E) {p i : ℕ} (hi : p < i)
    (y₀ : E) :
    iteratedDeriv i (autonomousTaylorStep f p y₀) 0 = 0 := by
  rw [funext (autonomousTaylorStep_def f p y₀), iteratedDeriv_finset_sum (Finset.range (p + 1)) i
    (g := fun m h ↦ (h ^ m / (m.factorial : ℝ)) • autonomousJet f m y₀)
    (fun m _ ↦ ((contDiff_id.pow m).div_const _).smul contDiff_const)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [iteratedDeriv_monomial_div_smul_zero, ite_eq_right (by omega)]

/-- Local order-`p` Taylor accuracy: if `y : ℝ → E` is `C^{p + 1}` and its derivatives up to
order `p` at `0` agree with `ODE.autonomousJet f m y₀`, then
`(fun h ↦ ODE.autonomousTaylorStep f p y₀ h - y h) =O[𝓝 0] (fun h ↦ h ^ (p + 1))`. -/
theorem isBigO_autonomousTaylorStep_sub_of_iteratedDeriv_eq {f : E → E} {y : ℝ → E} {p : ℕ}
    {y₀ : E} (hy : ContDiff ℝ (p + 1) y)
    (hjet : ∀ m ≤ p, iteratedDeriv m y 0 = autonomousJet f m y₀) :
    (fun h : ℝ ↦ autonomousTaylorStep f p y₀ h - y h) =O[𝓝 0] fun h : ℝ ↦ h ^ (p + 1) := by
  let g : ℝ → E := fun h ↦ autonomousTaylorStep f p y₀ h - y h
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [autonomousTaylorStep_zero_dt, show y 0 = y₀ by simpa using hjet 0 (Nat.zero_le p),
      sub_self]
  have hg_cd : ContDiffAt ℝ (p + 1) g 0 :=
    ((contDiff_autonomousTaylorStep f p y₀ (r := p + 1)).sub hy).contDiffAt
  refine (NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow hg0 hg_cd).mp fun i hi ↦ ?_
  obtain ⟨_, hip⟩ := Finset.mem_Icc.mp hi
  have ht_cd : ContDiffAt ℝ i (autonomousTaylorStep f p y₀) 0 :=
    (contDiff_autonomousTaylorStep f p y₀ (r := i)).contDiffAt
  have hy_cd : ContDiffAt ℝ i y 0 :=
    (hy.of_le (by exact_mod_cast (show i ≤ p + 1 by omega))).contDiffAt
  change iteratedDeriv i (autonomousTaylorStep f p y₀ - y) 0 = 0
  rw [iteratedDeriv_sub ht_cd hy_cd, iteratedDeriv_autonomousTaylorStep_zero_of_le f hip y₀,
    hjet i hip, sub_self]

/-- Local order-`p` Taylor accuracy along an autonomous trajectory `y'(t) = f(y(t))` (`y 0 = y₀`)
for any `C^p` vector field `f : E → E`. -/
theorem isBigO_autonomousTaylorStep_sub_of_hasDerivAt {f : E → E} {y : ℝ → E} {p : ℕ} {y₀ : E}
    (hf : ContDiff ℝ p f) (hy : ∀ t : ℝ, HasDerivAt y (f (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ autonomousTaylorStep f p y₀ h - y h) =O[𝓝 0] fun h : ℝ ↦ h ^ (p + 1) :=
  isBigO_autonomousTaylorStep_sub_of_iteratedDeriv_eq (contDiff_of_hasDerivAt_autonomous hf hy)
    fun m hm ↦ by
      have hmp : (m - 1 : ℕ) ≤ (p : ℕ∞ω) := by exact_mod_cast (Nat.sub_le m 1).trans hm
      rw [iteratedDeriv_eq_autonomousJet hy hf hmp 0, hy0]

/-- Local order-`p` Taylor accuracy along `TauCeti.flowOfLipschitz` on a Banach space whenever `f`
is globally Lipschitz and `C^p`. -/
theorem isBigO_autonomousTaylorStep_sub_flowOfLipschitz [CompleteSpace E] {f : E → E} {K : NNReal}
    {p : ℕ} (hf_lip : LipschitzWith K f) (hf_cd : ContDiff ℝ p f) (y₀ : E) :
    (fun h : ℝ ↦ autonomousTaylorStep f p y₀ h - TauCeti.flowOfLipschitz f hf_lip h y₀) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (p + 1) :=
  isBigO_autonomousTaylorStep_sub_of_hasDerivAt hf_cd
    (TauCeti.hasDerivAt_flowOfLipschitz hf_lip y₀) (Flow.map_zero_apply _ _)

/-- For the identity vector field `id : E → E`, every autonomous jet `ODE.autonomousJet id m y`
equals `y`. -/
theorem autonomousJet_id (m : ℕ) (y : E) : autonomousJet (id : E → E) m y = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [autonomousJet_succ, show autonomousJet (id : E → E) m = fun z ↦ z from funext ih,
      fderiv_fun_id, ContinuousLinearMap.id_apply]
    rfl

/-- Sharpness witness on `[Nontrivial E]` for `ODE.autonomousTaylorStep`: on `y' = y` from a
nonzero initial state `y₀ ≠ 0`, the order-`p` Taylor step achieves `O(h ^ (p + 1))` local accuracy
while strictly failing `O(h ^ (p + 2))`. -/
theorem exists_autonomousTaylorStep_isBigO_and_not_succ [Nontrivial E] (p : ℕ) :
    ∃ y₀ : E, y₀ ≠ 0 ∧
      ((fun h : ℝ ↦ autonomousTaylorStep (id : E → E) p y₀ h - Real.exp h • y₀) =O[𝓝 0]
        fun h : ℝ ↦ h ^ (p + 1)) ∧
      ¬ ((fun h : ℝ ↦ autonomousTaylorStep (id : E → E) p y₀ h - Real.exp h • y₀) =O[𝓝 0]
        fun h : ℝ ↦ h ^ (p + 2)) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have hy_ode : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp s • y₀) (id (Real.exp t • y₀)) t :=
    fun t ↦ by simpa only [id_eq] using (Real.hasDerivAt_exp t).smul_const y₀
  refine ⟨y₀, hy₀,
    isBigO_autonomousTaylorStep_sub_of_hasDerivAt contDiff_id hy_ode (by simp), fun hbad ↦ ?_⟩
  let g : ℝ → E := fun h ↦ autonomousTaylorStep (id : E → E) p y₀ h - Real.exp h • y₀
  have hy_cd : ContDiff ℝ ((p + 2 : ℕ)) fun h : ℝ ↦ Real.exp h • y₀ :=
    Real.contDiff_exp.smul contDiff_const
  have hg_cd : ContDiffAt ℝ ((p + 1) + 1) g 0 :=
    ((contDiff_autonomousTaylorStep (id : E → E) p y₀ (r := (p + 1) + 1)).sub
      (by exact_mod_cast hy_cd)).contDiffAt
  have hvan := (NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow (p := p + 1)
    (by simp [g]) hg_cd).mpr hbad (p + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ht_cd : ContDiffAt ℝ ((p + 1 : ℕ)) (autonomousTaylorStep (id : E → E) p y₀) 0 :=
    (contDiff_autonomousTaylorStep (id : E → E) p y₀ (r := (p + 1 : ℕ))).contDiffAt
  have hexp_cd : ContDiffAt ℝ ((p + 1 : ℕ)) (fun h : ℝ ↦ Real.exp h • y₀) 0 :=
    (Real.contDiff_exp.smul contDiff_const).contDiffAt
  have hdiff_eq : iteratedDeriv (p + 1) g 0 =
      iteratedDeriv (p + 1) (autonomousTaylorStep (id : E → E) p y₀) 0 -
        iteratedDeriv (p + 1) (fun h : ℝ ↦ Real.exp h • y₀) 0 := iteratedDeriv_sub ht_cd hexp_cd
  rw [hdiff_eq,
    iteratedDeriv_autonomousTaylorStep_zero_of_gt (id : E → E) (i := p + 1) (by omega) y₀,
    iteratedDeriv_eq_autonomousJet hy_ode (m := (p : ℕ∞ω)) contDiff_id (by simp) 0,
    Real.exp_zero, one_smul, autonomousJet_id, zero_sub, neg_eq_zero] at hvan
  exact hy₀ hvan

end AutonomousTaylorAsymptotics

end ODE
