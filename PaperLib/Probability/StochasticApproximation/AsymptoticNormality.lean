module

public import PaperLib.Probability.StochasticApproximation.AttractorTrap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Asymptotic Stability ODE Bridge and Gradient-Flow Equilibrium Tracking

This module establishes the restricted-domain and locally Lipschitz Benaïm–Kushner–Clark Grönwall
ODE tracking theorems, the local uniform attraction upgrade for Lyapunov-stable equilibria of
continuous flows on proper metric spaces, deterministic pathwise discrete-iterate convergence
`x n → xStar` for stochastic approximation trajectories visiting a compact subset of the basin of
attraction infinitely often, along with quadratic and quartic potential examples on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_lipschitzOn`: restricted
  Benaïm–Kushner–Clark Grönwall ODE tracking theorem on a convex forward-invariant set.
* `ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_locallyLipschitz`: locally
  Lipschitz Benaïm–Kushner–Clark Grönwall ODE tracking theorem on proper real normed spaces.
* `ProbabilityTheory.uniformlyAttracts_singleton_of_isAsymptoticallyStable`: local uniform
  attraction upgrade for Lyapunov-stable locally attractive equilibria.
* `ProbabilityTheory.tendsto_of_isAsymptoticallyStable_ode_noise`: discrete-to-ODE asymptotic
  stability convergence theorem `x k → xStar` under Kushner–Clark noise and infinite visits to a
  compact basin subset.
* `ProbabilityTheory.quadPotential`, `ProbabilityTheory.quadPotentialGrad`,
  `ProbabilityTheory.hasGradientAt_quadPotential`, `ProbabilityTheory.quarticPotential`,
  `ProbabilityTheory.hasGradientAt_quarticPotential`,
  `ProbabilityTheory.locallyLipschitz_norm_sq_smul`,
  `ProbabilityTheory.not_lipschitzWith_norm_sq_smul`,
  `ProbabilityTheory.exists_tendsto_of_isAsymptoticallyStable_ode_noise_and_not`: quadratic and
  quartic potentials, local-vs-global Lipschitz separation, and positive/negative ODE stability
  examples on `EuclideanSpace ℝ (Fin 2)`.

## References

* Shiru Li, Yong Xia, Zi Xu, *Simultaneous perturbation stochastic approximation: towards
  one-measurement per iteration*, arXiv:2203.03075 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Discrete-to-ODE Asymptotic Stability Convergence Bridge -/

section LocalGronwallTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_semiflow_sub_le_on {h : E → E} {K : Set E} {L : ℝ}
    (hh_lip : ∀ x ∈ K, ∀ y ∈ K, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    (y₁ y₂ : E) {s : ℝ} (hs : 0 ≤ s)
    (hy₁ : ∀ u ∈ Set.Icc 0 s, S u y₁ ∈ K) (hy₂ : ∀ u ∈ Set.Icc 0 s, S u y₂ ∈ K) :
    ‖S s y₁ - S s y₂‖ ≤ Real.exp (L * s) * ‖y₁ - y₂‖ := by
  let g : ℝ → E := fun u ↦ S u y₁ - S u y₂
  have hg_cont : ContinuousOn g (Set.Icc 0 s) :=
    ((hS_cont y₁).mono Set.Icc_subset_Ici_self).sub ((hS_cont y₂).mono Set.Icc_subset_Ici_self)
  have hg_bound : ∀ u ∈ Set.Ico 0 s, ‖h (S u y₁) - h (S u y₂)‖ ≤ L * ‖g u‖ + 0 := fun u hu ↦ by
    simpa only [add_zero] using
      hh_lip (S u y₁) (hy₁ u ⟨hu.1, hu.2.le⟩) (S u y₂) (hy₂ u ⟨hu.1, hu.2.le⟩)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont
    (fun u hu ↦ (hS_deriv y₁ u hu.1).sub (hS_deriv y₂ u hu.1))
    (by dsimp only [g]; rw [hS_zero, hS_zero]) hg_bound s ⟨hs, le_rfl⟩
  rwa [sub_zero, gronwallBound_ε0, mul_comm] at hgron

private noncomputable def localShiftedCellIndex (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  if stepClock a n + s ≤ 0 then 0 else stepClockIndex a (stepClock a n + s)

private lemma localShiftedCellIndex_spec {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_div : ¬ Summable a) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    n ≤ localShiftedCellIndex a n s ∧ stepClock a n + s ∈
      Ico (stepClock a (localShiftedCellIndex a n s))
        (stepClock a (localShiftedCellIndex a n s + 1)) := by
  have hmono := stepClock_strictMono ha_pos
  dsimp only [localShiftedCellIndex]; split_ifs with hle
  · have hsc_nn : 0 ≤ stepClock a n := stepClock_nonneg (fun k ↦ (ha_pos k).le) n
    have hns0 : stepClock a n + s = 0 := le_antisymm hle (add_nonneg hsc_nn hs)
    have hn0 : n = 0 := hmono.injective (by rw [stepClock_zero]; linarith)
    subst hn0; rw [hns0, stepClock_zero]
    exact ⟨le_rfl, le_rfl, stepClock_zero a ▸ hmono zero_lt_one⟩
  · have hspec := stepClockIndex_spec ha_pos ha_div (not_le.mp hle)
    exact ⟨Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp ((le_add_of_nonneg_right hs).trans_lt hspec.2)),
      hspec.1, hspec.2⟩

private lemma norm_interpolatedPath_le_max_on {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (stepClock a n) (stepClock a (n + 1))) :
    ‖interpolatedPath a x t‖ ≤ max ‖x n‖ ‖x (n + 1)‖ := by
  let θ := (t - stepClock a n) / a n
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (ha_pos n).le
  have hθ1 : θ ≤ 1 := (div_le_one (ha_pos n)).mpr (by linarith [ht.2, stepClock_succ a n])
  rw [interpolatedPath_eq_on_Icc ha_pos x ht,
    show x n + θ • (x (n + 1) - x n) = (1 - θ) • x n + θ • x (n + 1) by
      rw [sub_smul, smul_sub, one_smul]; abel]
  calc ‖(1 - θ) • x n + θ • x (n + 1)‖ ≤ (1 - θ) * ‖x n‖ + θ * ‖x (n + 1)‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1), Real.norm_of_nonneg hθ0]
          using norm_add_le ((1 - θ) • x n) (θ • x (n + 1))
    _ ≤ (1 - θ) * max ‖x n‖ ‖x (n + 1)‖ + θ * max ‖x n‖ ‖x (n + 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max ‖x n‖ ‖x (n + 1)‖ := by ring

private lemma norm_interpolatedPath_sub_semiflow_node_le_on
    {h : E → E} {K : Set E} {L M_h T' η : ℝ} (hL : 0 ≤ L) (hM_h_nn : 0 ≤ M_h)
    (hη_nn : 0 ≤ η) (hh_lip : ∀ x ∈ K, ∀ y ∈ K, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    {x ζ b : ℕ → E} (hrec : ∀ k, x (k + 1) = x k + a k • (h (x k) + ζ k + b k))
    (hx_mem : ∀ k, x k ∈ K) (hS_mem : ∀ n, ∀ s ∈ Set.Icc 0 T', S s (x n) ∈ K)
    (hh_bdd : ∀ k, ‖h (x k)‖ ≤ M_h) {n : ℕ}
    (ha_small : ∀ k ≥ n, a k ≤ 1 ∧ a k * (M_h + ‖b k‖) + ‖b k‖ ≤ η)
    (hζ_small : ∀ m ≥ n, stepClock a m ≤ stepClock a n + (T' + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • ζ j‖ ≤ η)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T') :
    ‖interpolatedPath a x (stepClock a n + u) - S u (x n)‖ ≤
      ((2 * L + 1) * T' * Real.exp (L * T') + 1) * η := by
  let W : ℕ → E := fun k ↦ if n ≤ k then ∑ j ∈ Finset.Ico n k, a j • ζ j else 0
  let Y : ℕ → E := fun k ↦ x k - W k
  have hx_split : ∀ v : ℝ, interpolatedPath a x v =
      interpolatedPath a Y v + interpolatedPath a W v := fun v ↦ by
    rw [show x = fun k ↦ Y k + W k from funext fun k ↦ (sub_add_cancel _ _).symm,
      interpolatedPath_add]
  have hY_inc : ∀ k ≥ n, Y (k + 1) - Y k = a k • (h (x k) + b k) := fun k hk ↦ by
    have hW_diff : W (k + 1) - W k = a k • ζ k := by
      dsimp only [W]; rw [ite_eq_left (hk.trans (Nat.le_succ k)), ite_eq_left hk,
        Finset.sum_Ico_succ_top hk, add_sub_cancel_left]
    rw [show Y (k + 1) - Y k = (x (k + 1) - x k) - (W (k + 1) - W k) by dsimp [Y]; abel,
      hrec k, add_sub_cancel_left, hW_diff, smul_add, smul_add, smul_add]; abel
  have hcell_bounds : ∀ s ∈ Set.Icc 0 T', ‖interpolatedPath a W (stepClock a n + s)‖ ≤ η ∧
      ‖interpolatedPath a Y (stepClock a n + s) - x (localShiftedCellIndex a n s)‖ ≤ 2 * η := by
    intro s hs; let k := localShiftedCellIndex a n s
    obtain ⟨hnk, hmem_Ico⟩ := localShiftedCellIndex_spec ha_pos ha_div n hs.1
    have hmem_Icc : stepClock a n + s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)) :=
      ⟨hmem_Ico.1, hmem_Ico.2.le⟩
    have hWk_le : ‖W k‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left hnk]; exact hζ_small k hnk (by linarith [hmem_Ico.1, hs.2])
    have hWk1_le : ‖W (k + 1)‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left (hnk.trans (Nat.le_succ k))]
      exact hζ_small (k + 1) (hnk.trans (Nat.le_succ k))
        (by linarith [(ha_small k hnk).1, stepClock_succ a k, hmem_Ico.1, hs.2])
    have htri := (norm_add_le (h (x k)) (b k)).trans (add_le_add_left (hh_bdd k) _)
    have hY_sub_Yk : ‖interpolatedPath a Y (stepClock a n + s) - Y k‖ ≤ η :=
      (norm_interpolatedPath_sub_le ha_pos Y hmem_Icc).trans (by
        rw [hY_inc k hnk, norm_smul, Real.norm_of_nonneg (ha_pos k).le]
        linarith [mul_le_mul_of_nonneg_left htri (ha_pos k).le, norm_nonneg (b k),
          (ha_small k hnk).2])
    refine ⟨(norm_interpolatedPath_le_max_on ha_pos W hmem_Icc).trans (max_le hWk_le hWk1_le), ?_⟩
    rw [show interpolatedPath a Y (stepClock a n + s) - x k =
      (interpolatedPath a Y (stepClock a n + s) - Y k) - W k by dsimp [Y]; abel]
    linarith [norm_sub_le (interpolatedPath a Y (stepClock a n + s) - Y k) (W k)]
  let f : ℝ → E := fun s ↦ interpolatedPath a Y (stepClock a n + s) - S s (x n)
  have hf_cont : ContinuousOn f (Set.Icc 0 T') :=
    ((continuous_interpolatedPath ha_pos ha_div Y).comp
      (continuous_const.add continuous_id)).continuousOn.sub
      ((hS_cont (x n)).mono Set.Icc_subset_Ici_self)
  have hf0 : ‖f 0‖ ≤ 0 := by
    dsimp only [f]; rw [add_zero, interpolatedPath_stepClock ha_pos, show Y n = x n by simp [Y, W],
      hS_zero, sub_self, norm_zero]
  let f' : ℝ → E := fun s ↦
    h (x (localShiftedCellIndex a n s)) + b (localShiftedCellIndex a n s) - h (S s (x n))
  have hf_deriv : ∀ s ∈ Set.Ico 0 T', HasDerivWithinAt f (f' s) (Set.Ici s) s := fun s hs ↦ by
    obtain ⟨hnk, hmem_Ico⟩ := localShiftedCellIndex_spec ha_pos ha_div n hs.1
    have hcomp := (hasDerivWithinAt_interpolatedPath_Ici ha_pos Y hmem_Ico).scomp s
      ((hasDerivAt_id' s).const_add (stepClock a n)).hasDerivWithinAt
      (fun _ (hv : _ ∈ Set.Ici s) ↦
        Set.mem_Ici.mpr (add_le_add_right (Set.mem_Ici.mp hv) (stepClock a n)))
    rw [one_smul, hY_inc _ hnk, inv_smul_smul₀ (ha_pos _).ne'] at hcomp
    exact hcomp.sub (hS_deriv (x n) s hs.1)
  have hf'_bound : ∀ s ∈ Set.Ico 0 T', ‖f' s‖ ≤ L * ‖f s‖ + (2 * L + 1) * η := fun s hs ↦ by
    let k := localShiftedCellIndex a n s
    obtain ⟨hnk, _⟩ := localShiftedCellIndex_spec ha_pos ha_div n hs.1
    have hbk_le : ‖b k‖ ≤ η := by
      have hnonneg : 0 ≤ a k * (M_h + ‖b k‖) :=
        mul_nonneg (ha_pos k).le (add_nonneg hM_h_nn (norm_nonneg (b k)))
      linarith [(ha_small k hnk).2]
    have hxk_S : ‖x k - S s (x n)‖ ≤ ‖f s‖ + 2 * η := by
      rw [show x k - S s (x n) = f s - (interpolatedPath a Y (stepClock a n + s) - x k) by
        dsimp [f]; abel]
      linarith [norm_sub_le (f s) (interpolatedPath a Y (stepClock a n + s) - x k),
        (hcell_bounds s ⟨hs.1, hs.2.le⟩).2]
    calc ‖f' s‖ = ‖(h (x k) - h (S s (x n))) + b k‖ := by dsimp [f', k]; congr 1; abel
      _ ≤ L * (‖f s‖ + 2 * η) + η := ((norm_add_le _ _).trans
          (add_le_add_left (hh_lip (x k) (hx_mem k) (S s (x n))
            (hS_mem n s ⟨hs.1, hs.2.le⟩)) _)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hxk_S hL) hbk_le)
      _ = L * ‖f s‖ + (2 * L + 1) * η := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hf'_bound u hu
  rw [sub_zero] at hgron; have hε_nn : 0 ≤ (2 * L + 1) * η := by positivity
  have hf_u_le := hgron.trans ((gronwallBound_mono le_rfl hε_nn hL hu.2).trans
    (TauCeti.gronwallBound_zero_le_mul_exp hL hε_nn))
  rw [show interpolatedPath a x (stepClock a n + u) - S u (x n) =
    f u + interpolatedPath a W (stepClock a n + u) by rw [hx_split]; dsimp [f]; abel]
  linarith [norm_add_le (f u) (interpolatedPath a W (stepClock a n + u)), (hcell_bounds u hu).1]

private lemma eventually_dist_interpolatedPath_sub_semiflow_lt_on
    {h : E → E} {K : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hh_lip : ∀ x ∈ K, ∀ y ∈ K, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_add : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y))
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hζ : IsKushnerClarkNoise a ζ)
    (hb : Tendsto b atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) (hx_mem : ∀ k, x k ∈ K)
    (hS_mem : ∀ n, ∀ s ∈ Set.Icc 0 (T + 1), S s (x n) ∈ K)
    (hS_interp_mem : ∀ n, ∀ r ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 T,
      S s (interpolatedPath a x (stepClock a n + r)) ∈ K) :
    ∀ ε > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s ∈ Set.Icc 0 T,
      dist (interpolatedPath a x (t + s)) (S s (interpolatedPath a x t)) < ε := by
  rw [isKushnerClarkNoise_iff] at hζ; obtain ⟨C_x, hC_x⟩ := Metric.isBounded_iff.mp hx_bdd
  let M_h : ℝ := L * max C_x 0 + ‖h (x 0)‖; have hM_h_nn : 0 ≤ M_h := by positivity
  have hh_bdd : ∀ k, ‖h (x k)‖ ≤ M_h := fun k ↦ by
    have hdist : ‖x k - x 0‖ ≤ max C_x 0 := dist_eq_norm (x k) (x 0) ▸
      (hC_x (Set.mem_range_self k) (Set.mem_range_self 0)).trans (le_max_left _ _)
    have htri : ‖h (x k)‖ ≤ ‖h (x k) - h (x 0)‖ + ‖h (x 0)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (h (x k) - h (x 0)) (h (x 0))
    exact htri.trans ((add_le_add_left (hh_lip (x k) (hx_mem k) (x 0) (hx_mem 0)) _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hdist hL) _))
  intro ε hε
  let T' : ℝ := T + 1
  let C_tot : ℝ := (1 + Real.exp (L * T)) * ((2 * L + 1) * T' * Real.exp (L * T') + 1)
  have hC_tot_pos : 0 < C_tot := by positivity
  let η : ℝ := ε / (2 * C_tot); have hη_pos : 0 < η := div_pos hε (by positivity)
  have hb_norm : Tendsto (fun j ↦ ‖b j‖) atTop (𝓝 0) := by simpa only [norm_zero] using hb.norm
  have hδ_seq_zero : Tendsto (fun j ↦ a j * (M_h + ‖b j‖) + ‖b j‖) atTop (𝓝 0) := by
    simpa using (ha_zero.mul (tendsto_const_nhds.add hb_norm)).add hb_norm
  obtain ⟨N₁, hN₁⟩ := (((ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hj ↦ hj.le).and
    ((hδ_seq_zero.eventually (gt_mem_nhds hη_pos)).mono fun _ hj ↦ hj.le)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := hζ (T' + 1) (by positivity) η hη_pos
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((tendsto_stepClockIndex_atTop ha_pos ha_div).eventually_ge_atTop (max N₁ N₂))
  refine ⟨max 1 t₁, fun t ht s hs ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  let n := stepClockIndex a t; have hnN : max N₁ N₂ ≤ n := ht₁ t ((le_max_right _ _).trans ht)
  have hspec := stepClockIndex_spec ha_pos ha_div ht_pos
  let r : ℝ := t - stepClock a n; have hr0 : 0 ≤ r := sub_nonneg.mpr hspec.1
  have hr1 : r ≤ 1 := by
    linarith [(hN₁ n ((le_max_left _ _).trans hnN)).1, hspec.2, stepClock_succ a n]
  have ha_small : ∀ k ≥ n, a k ≤ 1 ∧ a k * (M_h + ‖b k‖) + ‖b k‖ ≤ η :=
    fun k hk ↦ hN₁ k ((le_max_left _ _).trans (hnN.trans hk))
  have hζ_small : ∀ m ≥ n, stepClock a m ≤ stepClock a n + (T' + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • ζ j‖ ≤ η :=
    fun m hm hmT ↦ (hN₂ n ((le_max_right _ _).trans hnN) m hm hmT).le
  have h1 := norm_interpolatedPath_sub_semiflow_node_le_on hL hM_h_nn hη_pos.le hh_lip
    hS_zero hS_cont hS_deriv ha_pos ha_div hrec hx_mem hS_mem hh_bdd ha_small hζ_small
    ⟨add_nonneg hr0 hs.1, by linarith [hr1, hs.2, show T' = T + 1 from rfl]⟩
  have h2 := norm_interpolatedPath_sub_semiflow_node_le_on hL hM_h_nn hη_pos.le hh_lip
    hS_zero hS_cont hS_deriv ha_pos ha_div hrec hx_mem hS_mem hh_bdd ha_small hζ_small
    ⟨hr0, hr1.trans (by linarith [hT] : 1 ≤ T')⟩
  have hS_lip := norm_semiflow_sub_le_on hh_lip hS_zero hS_cont hS_deriv
    (S r (x n)) (interpolatedPath a x (stepClock a n + r)) hs.1
    (fun v (hv : v ∈ Set.Icc 0 s) ↦ by
      rw [← hS_add (x n) r hr0 v hv.1]
      exact hS_mem n (r + v) ⟨add_nonneg hr0 hv.1, by linarith [hr1, hv.2, hs.2]⟩)
    (fun v (hv : v ∈ Set.Icc 0 s) ↦ hS_interp_mem n r ⟨hr0, hr1⟩ v ⟨hv.1, hv.2.trans hs.2⟩)
  rw [norm_sub_rev (S r (x n))] at hS_lip; have hS_bound := hS_lip.trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
    h2 (norm_nonneg _) (Real.exp_pos _).le)
  rw [dist_eq_norm, show t + s = stepClock a n + (r + s) by dsimp [r]; ring,
    show t = stepClock a n + r by dsimp [r]; ring,
    show interpolatedPath a x (stepClock a n + (r + s)) -
      S s (interpolatedPath a x (stepClock a n + r)) =
      (interpolatedPath a x (stepClock a n + (r + s)) - S (r + s) (x n)) +
      (S s (S r (x n)) - S s (interpolatedPath a x (stepClock a n + r))) by
      rw [hS_add (x n) r hr0 s hs.1]; abel]
  have htot : ((2 * L + 1) * T' * Real.exp (L * T') + 1) * η +
      Real.exp (L * T) * (((2 * L + 1) * T' * Real.exp (L * T') + 1) * η) = ε / 2 := by
    calc _ = C_tot * η := by dsimp [C_tot]; ring
      _ = ε / 2 := by dsimp [η]; field_simp [hC_tot_pos.ne']
  linarith [norm_add_le (interpolatedPath a x (stepClock a n + (r + s)) - S (r + s) (x n))
    (S s (S r (x n)) - S s (interpolatedPath a x (stepClock a n + r))), half_lt_self hε]

/-- **Restricted-domain Benaïm–Kushner–Clark Grönwall ODE tracking theorem**: if `h : E → E` is
`L`-Lipschitz (`0 ≤ L`) on a convex forward-invariant subset `K ⊆ E` containing all iterates `x n`
of `x (n + 1) = x n + a n • (h (x n) + ζ n + b n)`, then `interpolatedPath a x` is an asymptotic
pseudotrajectory of `S`. -/
theorem isAsymptoticPseudotrajectory_interpolatedPath_of_lipschitzOn
    {h : E → E} {K : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hh_lip : ∀ x ∈ K, ∀ y ∈ K, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_add : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y))
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hζ : IsKushnerClarkNoise a ζ)
    (hb : Tendsto b atTop (𝓝 0)) (hK_conv : Convex ℝ K) (hx_mem : ∀ n, x n ∈ K)
    (hS_inv : ∀ y ∈ K, ∀ s ≥ 0, S s y ∈ K) :
    IsAsymptoticPseudotrajectory S (interpolatedPath a x) := by
  rw [isAsymptoticPseudotrajectory_iff]; intro _ hT
  exact eventually_dist_interpolatedPath_sub_semiflow_lt_on hL hh_lip hS_zero hS_add hS_cont
    hS_deriv ha_pos ha_div ha_zero hrec hx_bdd hζ hb hT hx_mem
    (fun n s hs ↦ hS_inv (x n) (hx_mem n) s hs.1)
    (fun n r _ s hs ↦
      hS_inv _ (interpolatedPath_mem_of_convex ha_pos ha_div hK_conv hx_mem _) s hs.1)

/-- **Locally Lipschitz Benaïm–Kushner–Clark Grönwall ODE tracking theorem**: on a proper real
normed space `E`, if `h : E → E` is locally Lipschitz on bounded balls and `S : ℝ → E → E` is a
jointly continuous semiflow on `[0, ∞) × E` solving `∂_s S s y = h (S s y)`, then any bounded
noisy Euler sequence `x (n + 1) = x n + a n • (h (x n) + ζ n + b n)` has `interpolatedPath a x`
as an asymptotic pseudotrajectory of `S`. -/
theorem isAsymptoticPseudotrajectory_interpolatedPath_of_locallyLipschitz
    [ProperSpace E] {h : E → E}
    (hh_loc : ∀ R : ℝ, ∃ L ≥ 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_add : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y))
    (hS_cont : ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ Set.univ))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hζ : IsKushnerClarkNoise a ζ)
    (hb : Tendsto b atTop (𝓝 0)) :
    IsAsymptoticPseudotrajectory S (interpolatedPath a x) := by
  rw [isAsymptoticPseudotrajectory_iff]; intro T hT
  obtain ⟨R₀, hR₀⟩ := hx_bdd.subset_closedBall (0 : E); let R_x : ℝ := max R₀ 0
  have hx_cb : ∀ k, x k ∈ Metric.closedBall (0 : E) R_x := fun k ↦
    Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (Set.mem_range_self k))
  have hinterp_cb : ∀ t : ℝ, interpolatedPath a x t ∈ Metric.closedBall (0 : E) R_x :=
    interpolatedPath_mem_of_convex ha_pos ha_div (convex_closedBall 0 R_x) hx_cb
  obtain ⟨R_S, hR_S⟩ :=
    ((isCompact_Icc.prod (isCompact_closedBall (0 : E) R_x)).image_of_continuousOn
      (hS_cont.mono (Set.prod_mono Set.Icc_subset_Ici_self
        (Set.subset_univ _)))).isBounded.subset_closedBall (0 : E)
  obtain ⟨L, hL, hh_lip_R⟩ := hh_loc (max R_x R_S)
  refine eventually_dist_interpolatedPath_sub_semiflow_lt_on hL
    (fun u hu v hv ↦ hh_lip_R u v (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv))
    hS_zero hS_add
    (fun y ↦ hS_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨hu, trivial⟩)
    hS_deriv ha_pos ha_div ha_zero hrec hx_bdd hζ hb hT
    (fun k ↦ Metric.closedBall_subset_closedBall (le_max_left _ _) (hx_cb k))
    (fun n s hs ↦ Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hR_S ⟨(s, x n), ⟨hs, hx_cb n⟩, rfl⟩))
    (fun n r _ s hs ↦ Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hR_S ⟨(s, interpolatedPath a x (stepClock a n + r)),
        ⟨⟨hs.1, hs.2.trans (by linarith)⟩, hinterp_cb _⟩, rfl⟩))

end LocalGronwallTracking

section AsymptoticStabilityBridge

/-- **Lyapunov stability plus local attraction implies local uniform attraction**: on a proper
metric space `E`, if `xStar : E` is Lyapunov stable and locally attractive under `φ : Flow ℝ E`,
then `{xStar}` uniformly attracts some positive thickening `Metric.thickening δ {xStar}`. -/
theorem uniformlyAttracts_singleton_of_isAsymptoticallyStable
    {E : Type*} [MetricSpace E] [ProperSpace E] (φ : Flow ℝ E) (xStar : E)
    (h_lyap : ∀ ε > 0, ∃ δ > 0, ∀ y, dist y xStar < δ → ∀ t ≥ 0, dist (φ t y) xStar < ε)
    (h_attr : ∃ δ₀ > 0, ∀ y, dist y xStar < δ₀ → Tendsto (fun t ↦ φ t y) atTop (𝓝 xStar)) :
    ∃ δ > 0, PaperLib.Dynamics.Semigroup.UniformlyAttracts φ ({xStar} : Set E)
      (Metric.thickening δ ({xStar} : Set E)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_attr⟩ := h_attr; refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩
  rw [PaperLib.Dynamics.Semigroup.uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
  intro ε_enn hε_enn
  obtain ⟨ε, _, hε_pos_enn, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_enn
  obtain ⟨η, hη_pos, hη_lyap⟩ := h_lyap ε (ENNReal.ofReal_pos.mp hε_pos_enn)
  obtain ⟨T, hT⟩ := Flow.exists_forall_exists_mem_Ioo_apply_mem
    φ (isCompact_closedBall xStar (δ₀ / 2)) Metric.isOpen_ball
    (fun y hy ↦ ((eventually_gt_atTop (0 : ℝ)).and
      ((hδ₀_attr y ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hδ₀_pos))).eventually
        (Metric.ball_mem_nhds xStar hη_pos))).exists)
  refine eventually_atTop.mpr ⟨max T 0, fun t ht ↦
    (Metric.hausdorffESemidist_le_iff.mpr ?_).trans hε_lt.le⟩
  rintro _ ⟨y, hy_thick, rfl⟩
  have hy_cb : y ∈ Metric.closedBall xStar (δ₀ / 2) := by
    rw [Metric.mem_closedBall]
    rcases Metric.mem_thickening_iff.mp hy_thick with ⟨z, rfl, hz⟩; exact hz.le
  obtain ⟨σ, hσ, hφσ⟩ := hT y hy_cb; have hdist : dist (φ t y) xStar < ε := by
    rw [show φ t y = φ (t - σ) (φ σ y) by rw [← φ.map_add, sub_add_cancel]]
    exact hη_lyap (φ σ y) (Metric.mem_ball.mp hφσ) (t - σ) (by linarith [hσ.2, le_max_left T 0, ht])
  rw [Metric.infEDist_singleton, edist_dist]; exact ENNReal.ofReal_le_ofReal hdist.le

/-- **Discrete-to-ODE asymptotic stability convergence theorem**: on a proper real normed space `E`,
let `h : E → E` be locally Lipschitz and generate a flow `φ : Flow ℝ E` for which `xStar` is an
asymptotically stable equilibrium. If `a : ℕ → ℝ` satisfies `0 < a k`, `¬ Summable a`, and
`a k → 0`, and `x (k + 1) = x k + a k • (h (x k) + ζ k + b k)` has bounded `(x k)`,
`IsKushnerClarkNoise a ζ`, `b k → 0`, and visits a compact subset `S ⊆ basinOfAttraction φ {xStar}`
infinitely often, then `x k → xStar` as `k → ∞`. -/
theorem tendsto_of_isAsymptoticallyStable_ode_noise
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {h : E → E}
    (hh_loc : ∀ R : ℝ, ∃ L ≥ 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖h x - h y‖ ≤ L * ‖x - y‖)
    (φ : Flow ℝ E)
    (hφ_deriv : ∀ y : E, ∀ s : ℝ, HasDerivAt (fun τ ↦ φ τ y) (h (φ s y)) s)
    (xStar : E)
    (h_lyap : ∀ ε > 0, ∃ δ > 0, ∀ y, dist y xStar < δ → ∀ t ≥ 0, dist (φ t y) xStar < ε)
    (h_attr : ∃ δ₀ > 0, ∀ y, dist y xStar < δ₀ → Tendsto (fun t ↦ φ t y) atTop (𝓝 xStar))
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E}
    (hrec : ∀ k, x (k + 1) = x k + a k • (h (x k) + ζ k + b k))
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hζ : IsKushnerClarkNoise a ζ) (hb : Tendsto b atTop (𝓝 0))
    {S : Set E} (hS_comp : IsCompact S)
    (hS_basin : S ⊆ Dynamics.Semigroup.basinOfAttraction φ ({xStar} : Set E))
    {φ_sub : ℕ → ℕ} (hφ_mono : StrictMono φ_sub) (hx_mem : ∀ j, x (φ_sub j) ∈ S) :
    Tendsto x atTop (𝓝 xStar) := by
  have hAPT : IsAsymptoticPseudotrajectory φ (interpolatedPath a x) :=
    isAsymptoticPseudotrajectory_interpolatedPath_of_locallyLipschitz hh_loc
      φ.map_zero' (fun y r _ s _ ↦ by rw [add_comm r s, φ.map_add])
      (φ.continuous continuous_fst continuous_snd).continuousOn
      (fun y s _ ↦ (hφ_deriv y s).hasDerivWithinAt)
      ha_pos ha_div ha_zero hrec hx_bdd hζ hb
  obtain ⟨δ, hδ, hU_attr⟩ := uniformlyAttracts_singleton_of_isAsymptoticallyStable φ xStar
    h_lyap h_attr
  have htend_clock : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun k ↦ (ha_pos k).le).mpr ha_div
  let τ : ℕ → ℝ := fun j ↦ stepClock a (φ_sub j)
  have hτ_top : Tendsto τ atTop atTop := htend_clock.comp hφ_mono.tendsto_atTop
  have hτ_mem : ∀ j, interpolatedPath a x (τ j) ∈ S := fun j ↦ by
    simpa only [τ, interpolatedPath_stepClock ha_pos] using hx_mem j
  obtain ⟨_, htend_infDist, _⟩ := hAPT.tendsto_infDist_of_isCompact_subset_basin
    (PaperLib.Dynamics.Semigroup.Flow.isContinuousSemigroup φ)
    isClosed_singleton hδ hU_attr hS_comp hS_basin hτ_top hτ_mem
  have htend_path : Tendsto (interpolatedPath a x) atTop (𝓝 xStar) :=
    tendsto_iff_dist_tendsto_zero.mpr (htend_infDist.congr fun t ↦ Metric.infDist_singleton)
  exact (htend_path.comp htend_clock).congr fun k ↦ interpolatedPath_stepClock ha_pos x k

end AsymptoticStabilityBridge

/-! ### 2. Potential Examples and Stability Witnesses -/

section Witnesses

/-- Anisotropic quadratic potential `f(x) = (1 / 2) * (x₀² + 2 x₁²)` on `EuclideanSpace ℝ (Fin 2)`.
-/
@[expose] noncomputable def quadPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)

/-- Evaluation formula for `ProbabilityTheory.quadPotential`. -/
lemma quadPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadPotential x = (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2) := rfl

/-- Exact gradient `∇f(x) = (x₀, 2 x₁)` of `ProbabilityTheory.quadPotential` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def quadPotentialGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 2 * x 1]

/-- Evaluation formula for `ProbabilityTheory.quadPotentialGrad`. -/
lemma quadPotentialGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadPotentialGrad x = WithLp.toLp 2 ![x 0, 2 * x 1] := rfl

/-- `ProbabilityTheory.quadPotentialGrad x` is the exact Fréchet gradient of
`ProbabilityTheory.quadPotential` at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_quadPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quadPotential (quadPotentialGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < c / 2)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hinner : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (quadPotentialGrad x)) h =
      x 0 * h 0 + 2 * x 1 * h 1 := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [quadPotentialGrad, dotProduct, Fin.sum_univ_two]; ring
  have hdiff : quadPotential (x + h) - quadPotential x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (quadPotentialGrad x)) h =
      (1 / 2 : ℝ) * h 0 ^ 2 + h 1 ^ 2 := by
    rw [hinner]; simp only [quadPotential_apply, PiLp.add_apply]; ring
  have hh0 : |h 0| ≤ ‖h‖ := PiLp.norm_apply_le h 0
  have hh1 : |h 1| ≤ ‖h‖ := PiLp.norm_apply_le h 1; rw [hdiff, Real.norm_eq_abs]
  calc |(1 / 2 : ℝ) * h 0 ^ 2 + h 1 ^ 2| ≤ |(1 / 2 : ℝ) * h 0 ^ 2| + |h 1 ^ 2| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |h 0| ^ 2 + |h 1| ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity), abs_sq, abs_sq, sq_abs, sq_abs]
    _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 + ‖h‖ ^ 2 := by gcongr
    _ = ((3 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Quartic radial potential `g(x) = (1 / 4) * ‖x‖⁴` on a normed additive commutative group `E`.
-/
@[expose] noncomputable def quarticPotential {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4

/-- Evaluation formula for `ProbabilityTheory.quarticPotential`. -/
lemma quarticPotential_apply {E : Type*} [NormedAddCommGroup E] (x : E) :
    quarticPotential x = (1 / 4 : ℝ) * ‖x‖ ^ 4 := rfl

/-- `‖x‖ ^ 2 • x` is the exact Fréchet gradient of `ProbabilityTheory.quarticPotential` at every
point `x` of a real Hilbert space `E`. -/
theorem hasGradientAt_quarticPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt quarticPotential (‖x‖ ^ 2 • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 + ‖x‖ + 1; have hK_pos : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hK_pos))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhK : K * ‖h‖ ≤ c := (le_div_iff₀' hK_pos).mp (hh.trans_le (min_le_right _ _)).le
  have hinner : (InnerProductSpace.toDual ℝ E (‖x‖ ^ 2 • x)) h = ‖x‖ ^ 2 * ⟪x, h⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  have hdiff : quarticPotential (x + h) - quarticPotential x -
      (InnerProductSpace.toDual ℝ E (‖x‖ ^ 2 • x)) h =
      ⟪x, h⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 + ⟪x, h⟫_ℝ * ‖h‖ ^ 2 +
        (1 / 4 : ℝ) * ‖h‖ ^ 4 := by
    simp only [quarticPotential_apply, hinner, show ‖x + h‖ ^ 4 = (‖x + h‖ ^ 2) ^ 2 by ring,
      norm_add_sq_real]; ring
  have hcs : |⟪x, h⟫_ℝ| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
  have hh4 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 2 := (show ‖h‖ ^ 4 = ‖h‖ ^ 2 * ‖h‖ ^ 2 by ring) ▸
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh1 2) (sq_nonneg _)).trans_eq
      (by ring)
  rw [hdiff, Real.norm_eq_abs]
  calc |⟪x, h⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 + ⟪x, h⟫_ℝ * ‖h‖ ^ 2 +
        (1 / 4 : ℝ) * ‖h‖ ^ 4|
      ≤ |⟪x, h⟫_ℝ ^ 2| + |(1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2| + |⟪x, h⟫_ℝ * ‖h‖ ^ 2| +
        |(1 / 4 : ℝ) * ‖h‖ ^ 4| := by
        linarith [abs_add_le (⟪x, h⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 +
          ⟪x, h⟫_ℝ * ‖h‖ ^ 2) ((1 / 4 : ℝ) * ‖h‖ ^ 4),
          abs_add_le (⟪x, h⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2) (⟪x, h⟫_ℝ * ‖h‖ ^ 2),
          abs_add_le (⟪x, h⟫_ℝ ^ 2) ((1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2)]
    _ = |⟪x, h⟫_ℝ| ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 + |⟪x, h⟫_ℝ| * ‖h‖ ^ 2 +
        (1 / 4 : ℝ) * ‖h‖ ^ 4 := by
        rw [abs_of_nonneg (sq_nonneg ⟪x, h⟫_ℝ),
          abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2),
          abs_mul ⟪x, h⟫_ℝ (‖h‖ ^ 2), abs_of_nonneg (sq_nonneg ‖h‖),
          abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * ‖h‖ ^ 4), sq_abs]
    _ ≤ (‖x‖ * ‖h‖) ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 + (‖x‖ * ‖h‖) * ‖h‖ ^ 2 +
        (1 / 4 : ℝ) * ‖h‖ ^ 2 := by gcongr
    _ ≤ (‖x‖ * ‖h‖) ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖h‖ ^ 2 + (‖x‖ * 1) * ‖h‖ ^ 2 +
        1 * ‖h‖ ^ 2 := by gcongr; norm_num
    _ = (K * ‖h‖) * ‖h‖ := by dsimp only [K]; ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hhK (norm_nonneg _)

/-- The cubic radial gradient `x ↦ ‖x‖ ^ 2 • x` is locally Lipschitz on bounded balls in any real
normed space `E`. -/
theorem locallyLipschitz_norm_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ R : ℝ, ∃ L ≥ 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y‖ ≤ L * ‖x - y‖ := fun R ↦ by
  let M : ℝ := max R 0; refine ⟨3 * M ^ 2, by positivity, fun x y hx hy ↦ ?_⟩
  have hxM : ‖x‖ ≤ M := hx.trans (le_max_left R 0)
  have hyM : ‖y‖ ≤ M := hy.trans (le_max_left R 0)
  have hdiff_sq : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * M * ‖x - y‖ := by
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    exact (mul_le_mul (abs_norm_sub_norm_le x y) (add_le_add hxM hyM)
      (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _)).trans_eq (by ring)
  rw [show ‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y = ‖x‖ ^ 2 • (x - y) + (‖x‖ ^ 2 - ‖y‖ ^ 2) • y by
    rw [smul_sub, sub_smul]; abel]
  calc ‖‖x‖ ^ 2 • (x - y) + (‖x‖ ^ 2 - ‖y‖ ^ 2) • y‖
      ≤ ‖‖x‖ ^ 2 • (x - y)‖ + ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • y‖ := norm_add_le _ _
    _ = ‖x‖ ^ 2 * ‖x - y‖ + |‖x‖ ^ 2 - ‖y‖ ^ 2| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    _ ≤ M ^ 2 * ‖x - y‖ + (2 * M * ‖x - y‖) * M := by gcongr
    _ = 3 * M ^ 2 * ‖x - y‖ := by ring

/-- The cubic radial gradient `x ↦ ‖x‖ ^ 2 • x` on `EuclideanSpace ℝ (Fin 2)` is not globally
Lipschitz. -/
theorem not_lipschitzWith_norm_sq_smul :
    ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2), ‖‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩; let R : ℝ := max L 0 + 1; have hR_pos : 0 < R := by positivity
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R + 1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]; have hx_norm : ‖x‖ = R + 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two, Real.sqrt_sq (by linarith : 0 ≤ R + 1)]
  have hy_norm : ‖y‖ = R := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two, Real.sqrt_sq hR_pos.le]
  have hxy_norm : ‖x - y‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x, y, Fin.sum_univ_two]
  have hdiff_norm : ‖‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y‖ = (R + 1) ^ 3 - R ^ 3 := by
    rw [hx_norm, hy_norm, EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x, y, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show ((R + 1) ^ 2 * (R + 1) - R ^ 2 * R) ^ 2 = ((R + 1) ^ 3 - R ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by nlinarith)]
  have hle := hL x y; rw [hxy_norm, mul_one, hdiff_norm] at hle
  have h1 : L ≤ R := (le_max_left L 0).trans (by linarith); nlinarith

private noncomputable def e2Basis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable def e2Basis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma toLp_fin2_eq_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a • e2Basis0 + b • e2Basis1 := by
  ext i; fin_cases i <;> simp [e2Basis0, e2Basis1]

private lemma norm_toLp_fin2_le (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; dsimp; rw [← sq_abs a, ← sq_abs b]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg a, abs_nonneg b]⟩

private lemma tendsto_toLp_fin2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) l
      (𝓝 (WithLp.toLp 2 ![a, b])) := by
  simp_rw [toLp_fin2_eq_smul]; exact (hf.smul_const e2Basis0).add (hg.smul_const e2Basis1)

private noncomputable def polyDrift (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-y 0, -2 * y 1 + y 0 ^ 2]

private noncomputable def polyFlowMap (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (-t) * y 0, Real.exp (-2 * t) * (y 1 + t * y 0 ^ 2)]

private noncomputable def polyFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := polyFlowMap
  cont' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_exp.comp continuous_fst.neg).mul
        ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).add
          (continuous_fst.mul
            (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).pow 2)))
  map_add' := fun t₁ t₂ y ↦ by
    ext i; fin_cases i
    · dsimp [polyFlowMap]; rw [neg_add, Real.exp_add, mul_assoc]
    · dsimp [polyFlowMap]
      rw [show Real.exp (-2 * (t₁ + t₂)) = Real.exp (-2 * t₁) * Real.exp (-2 * t₂) by
            rw [show -2 * (t₁ + t₂) = -2 * t₁ + -2 * t₂ by ring, Real.exp_add],
          show (Real.exp (-t₂) * y 0) ^ 2 = Real.exp (-2 * t₂) * y 0 ^ 2 by
            rw [mul_pow, sq, ← Real.exp_add]; ring_nf]; ring
  map_zero' := fun y ↦ by ext i; fin_cases i <;> simp [polyFlowMap]

private noncomputable def saddleFlowMap (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.exp t * y 0, Real.exp (-t) * y 1]

private noncomputable def saddleFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := saddleFlowMap
  cont' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_exp.comp continuous_fst).mul
        ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    · exact (Real.continuous_exp.comp continuous_fst.neg).mul
        ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  map_add' := fun t₁ t₂ y ↦ by
    ext i; fin_cases i
    · dsimp [saddleFlowMap]; rw [Real.exp_add, mul_assoc]
    · dsimp [saddleFlowMap]; rw [neg_add, Real.exp_add, mul_assoc]
  map_zero' := fun y ↦ by ext i; fin_cases i <;> simp [saddleFlowMap]

/-- **Positive and negative witnesses for `tendsto_of_isAsymptoticallyStable_ode_noise` on
`EuclideanSpace ℝ (Fin 2)`**:
1. The polynomial drift `h(y) = (-y₀, -2 y₁ + y₀²)` (whose linear part is `-∇quadPotential`) is
   locally Lipschitz yet *not* globally Lipschitz, generates a global flow `φ` with `0`
   asymptotically stable, and drives a noisy Robbins–Monro sequence with `x 0 ≠ 0` to `0`.
2. For the saddle flow `φ_s(t, y) = (e^t y₀, e^{-t} y₁)` with `0` as a fixed point, `0` is not
   Lyapunov stable, `(1, 0) ∉ basinOfAttraction φ_s {0}`, and the constant sequence `x_k ≡ (1, 0)`
   fails convergence to `0`. -/
theorem exists_tendsto_of_isAsymptoticallyStable_ode_noise_and_not :
    (∃ (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : Flow ℝ (EuclideanSpace ℝ (Fin 2)))
      (a : ℕ → ℝ) (x ζ b : ℕ → EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
      (φ_sub : ℕ → ℕ), (∀ R : ℝ, ∃ L ≥ 0, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖h u - h v‖ ≤ L * ‖u - v‖) ∧
      (¬ ∃ L : ℝ, ∀ u v, ‖h u - h v‖ ≤ L * ‖u - v‖) ∧
      (∀ y s, HasDerivAt (fun τ ↦ φ τ y) (h (φ s y)) s) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y, dist y 0 < δ → ∀ t ≥ 0, dist (φ t y) 0 < ε) ∧
      (∃ δ₀ > 0, ∀ y, dist y 0 < δ₀ → Tendsto (fun t ↦ φ t y) atTop (𝓝 0)) ∧
      (∀ k, 0 < a k) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧
      x 0 ≠ 0 ∧ (∀ k, x (k + 1) = x k + a k • (h (x k) + ζ k + b k)) ∧
      Bornology.IsBounded (Set.range x) ∧ IsKushnerClarkNoise a ζ ∧ Tendsto b atTop (𝓝 0) ∧
      IsCompact S ∧ S ⊆ Dynamics.Semigroup.basinOfAttraction φ ({0} : Set _) ∧
      StrictMono φ_sub ∧ (∀ j, x (φ_sub j) ∈ S) ∧ Tendsto x atTop (𝓝 0)) ∧
    (∃ (h_s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ_s : Flow ℝ (EuclideanSpace ℝ (Fin 2))) (x_s : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ y s, HasDerivAt (fun τ ↦ φ_s τ y) (h_s (φ_s s y)) s) ∧ (∀ t, φ_s t 0 = 0) ∧
      (¬ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y 0 < δ → ∀ t ≥ 0, dist (φ_s t y) 0 < ε) ∧
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        Dynamics.Semigroup.basinOfAttraction φ_s ({0} : Set _) ∧ ¬ Tendsto x_s atTop (𝓝 0)) := by
  have hte2 : ∀ t : ℝ, t * Real.exp (-2 * t) ≤ Real.exp (-t) := fun t ↦
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, show t + -2 * t = -t by ring])
  have hh_loc : ∀ R : ℝ, ∃ L ≥ 0, ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ≤ R → ‖v‖ ≤ R → ‖polyDrift u - polyDrift v‖ ≤ L * ‖u - v‖ := fun R ↦ by
    let M : ℝ := max R 0; refine ⟨3 + 2 * M, by positivity, fun u v hu hv ↦ ?_⟩
    have hu0 : |u 0| ≤ M := (PiLp.norm_apply_le u 0 : _).trans (hu.trans (le_max_left R 0))
    have hv0 : |v 0| ≤ M := (PiLp.norm_apply_le v 0 : _).trans (hv.trans (le_max_left R 0))
    have hd0 : |u 0 - v 0| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
    have hd1 : |u 1 - v 1| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1
    have hc1 : |(-2 * u 1 + u 0 ^ 2) - (-2 * v 1 + v 0 ^ 2)| ≤ (2 + 2 * M) * ‖u - v‖ := by
      rw [show (-2 * u 1 + u 0 ^ 2) - (-2 * v 1 + v 0 ^ 2) =
        -2 * (u 1 - v 1) + (u 0 - v 0) * (u 0 + v 0) by ring]
      calc |-2 * (u 1 - v 1) + (u 0 - v 0) * (u 0 + v 0)|
          ≤ |-2 * (u 1 - v 1)| + |(u 0 - v 0) * (u 0 + v 0)| := abs_add_le _ _
        _ = 2 * |u 1 - v 1| + |u 0 - v 0| * |u 0 + v 0| := by
            rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        _ ≤ 2 * ‖u - v‖ + ‖u - v‖ * (M + M) := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add hu0 hv0)
        _ = (2 + 2 * M) * ‖u - v‖ := by ring
    rw [show polyDrift u - polyDrift v =
        WithLp.toLp 2 ![-(u 0 - v 0), (-2 * u 1 + u 0 ^ 2) - (-2 * v 1 + v 0 ^ 2)] by
      ext i; fin_cases i <;> simp [polyDrift]; ring]
    exact (norm_toLp_fin2_le _ _).trans (by rw [abs_neg]; linarith)
  have hh_not_lip : ¬ ∃ L : ℝ, ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖polyDrift u - polyDrift v‖ ≤ L * ‖u - v‖ := by
    rintro ⟨L, hL⟩; let R : ℝ := max L 0 + 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R + 1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
    have hdiff : (R + 1) ^ 2 - R ^ 2 ≤ ‖polyDrift u - polyDrift v‖ := by
      have h1 := PiLp.norm_apply_le (polyDrift u - polyDrift v) 1
      rw [Real.norm_eq_abs, show (polyDrift u - polyDrift v) 1 = (R + 1) ^ 2 - R ^ 2 by
        simp [polyDrift, u, v], abs_of_nonneg (by nlinarith [show 0 < R by positivity])] at h1
      exact h1
    have hle := hL u v
    rw [show ‖u - v‖ = 1 by rw [EuclideanSpace.norm_eq]; simp [u, v, Fin.sum_univ_two], mul_one]
      at hle
    have h1 : L ≤ R := (le_max_left L 0).trans (by linarith); nlinarith [show 0 < R by positivity]
  have hφ_deriv : ∀ y s, HasDerivAt (fun τ ↦ polyFlow τ y) (polyDrift (polyFlow s y)) s :=
    fun y s ↦ by
      have hd0 : HasDerivAt (fun τ ↦ Real.exp (-τ) * y 0) (-(Real.exp (-s) * y 0)) s := by
        simpa [mul_comm, mul_assoc] using (((hasDerivAt_id' s).neg.exp).mul_const (y 0))
      have hd1 : HasDerivAt (fun τ ↦ Real.exp (-2 * τ) * (y 1 + τ * y 0 ^ 2))
          (-2 * (Real.exp (-2 * s) * (y 1 + s * y 0 ^ 2)) + (Real.exp (-s) * y 0) ^ 2) s := by
        convert (((hasDerivAt_id' s).const_mul (-2)).exp).mul
          (((hasDerivAt_id' s).mul_const (y 0 ^ 2)).const_add (y 1)) using 1
        rw [show (Real.exp (-s) * y 0) ^ 2 = Real.exp (-2 * s) * y 0 ^ 2 by
          rw [mul_pow, sq, ← Real.exp_add]; ring_nf]; ring
      rw [show (fun τ ↦ polyFlow τ y) = fun τ ↦ (Real.exp (-τ) * y 0) • e2Basis0 +
          (Real.exp (-2 * τ) * (y 1 + τ * y 0 ^ 2)) • e2Basis1 from funext fun τ ↦
            toLp_fin2_eq_smul _ _,
        show polyDrift (polyFlow s y) = (-(Real.exp (-s) * y 0)) • e2Basis0 +
          (-2 * (Real.exp (-2 * s) * (y 1 + s * y 0 ^ 2)) + (Real.exp (-s) * y 0) ^ 2) • e2Basis1
          from by
            ext i
            fin_cases i <;> simp [polyDrift, polyFlow, polyFlowMap, e2Basis0, e2Basis1]]
      exact (hd0.smul_const e2Basis0).add (hd1.smul_const e2Basis1)
  have h_lyap : ∀ ε > 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
      dist y 0 < δ → ∀ t ≥ 0, dist (polyFlow t y) 0 < ε := fun ε hε ↦ by
    refine ⟨min (ε / 4) 1, by positivity, fun y hy t ht ↦ ?_⟩; rw [dist_zero_right] at hy ⊢
    have hy1 : ‖y‖ < ε / 4 := hy.trans_le (min_le_left _ _); have hy0_le1 : |y 0| ≤ 1 :=
      (PiLp.norm_apply_le y 0 : _).trans (hy.trans_le (min_le_right _ _)).le
    have hc0 : |Real.exp (-t) * y 0| ≤ ‖y‖ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans (PiLp.norm_apply_le y 0)
    have hc1 : |Real.exp (-2 * t) * (y 1 + t * y 0 ^ 2)| ≤ 2 * ‖y‖ := by
      rw [show Real.exp (-2 * t) * (y 1 + t * y 0 ^ 2) =
        Real.exp (-2 * t) * y 1 + (t * Real.exp (-2 * t)) * y 0 ^ 2 by ring]
      calc |Real.exp (-2 * t) * y 1 + (t * Real.exp (-2 * t)) * y 0 ^ 2|
          ≤ |Real.exp (-2 * t) * y 1| + |(t * Real.exp (-2 * t)) * y 0 ^ 2| := abs_add_le _ _
        _ = Real.exp (-2 * t) * |y 1| + (t * Real.exp (-2 * t)) * (|y 0| * |y 0|) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le), sq, abs_mul]
        _ ≤ 1 * ‖y‖ + 1 * (1 * ‖y‖) := add_le_add
            (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (PiLp.norm_apply_le y 1)
              (abs_nonneg _) zero_le_one)
            (mul_le_mul ((hte2 t).trans (Real.exp_le_one_iff.mpr (by linarith)))
              (mul_le_mul hy0_le1 (PiLp.norm_apply_le y 0) (abs_nonneg _) zero_le_one)
              (by positivity) zero_le_one)
        _ = 2 * ‖y‖ := by ring
    exact (norm_toLp_fin2_le _ _).trans_lt (by linarith)
  have h_basin_univ : ∀ y : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t ↦ polyFlow t y) atTop (𝓝 0) := fun y ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * y 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (y 0)
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) * (y 1 + t * y 0 ^ 2)) atTop (𝓝 0) := by
      have h2t : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
        rw [show (fun t : ℝ ↦ Real.exp (-2 * t)) = (fun x ↦ Real.exp (-x)) ∘ (fun t ↦ 2 * t) from
          funext fun t ↦ by dsimp; ring_nf]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
      have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) * |y 1| + Real.exp (-t) * y 0 ^ 2)
          atTop (𝓝 (0 * |y 1| + 0 * y 0 ^ 2)) :=
        (h2t.mul_const |y 1|).add (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (y 0 ^ 2))
      rw [zero_mul, zero_mul, add_zero] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [show Real.exp (-2 * t) * (y 1 + t * y 0 ^ 2) =
        Real.exp (-2 * t) * y 1 + (t * Real.exp (-2 * t)) * y 0 ^ 2 by ring]
      calc |Real.exp (-2 * t) * y 1 + (t * Real.exp (-2 * t)) * y 0 ^ 2|
          ≤ |Real.exp (-2 * t) * y 1| + |(t * Real.exp (-2 * t)) * y 0 ^ 2| := abs_add_le _ _
        _ = Real.exp (-2 * t) * |y 1| + (t * Real.exp (-2 * t)) * y 0 ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le), abs_sq]
        _ ≤ Real.exp (-2 * t) * |y 1| + Real.exp (-t) * y 0 ^ 2 := by gcongr; exact hte2 t
    exact (show (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
      ext i; fin_cases i <;> simp) ▸ tendsto_toLp_fin2 h0 h1
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1 / ((k : ℝ) + 1), 0]
  let b : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)), -1 / ((k : ℝ) + 1) ^ 2]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have ha_rm := isRobbinsMonroStepSize_one_div_succ
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [x] at this
  have hrec : ∀ k,
      x (k + 1) = x k + a k • (polyDrift (x k) + (0 : EuclideanSpace ℝ (Fin 2)) + b k) :=
    fun k ↦ by
      ext i; fin_cases i <;> dsimp [x, a, polyDrift, b]
      · push_cast
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      · have hk1 : (1 : ℝ) + k ≠ 0 := by positivity
        have hk2 : (1 : ℝ) + k * 2 + k ^ 2 ≠ 0 := by nlinarith
        field_simp; ring
  have hx_mem : ∀ k, x k ∈ S := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [x, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isBounded.subset
      (Set.range_subset_iff.mpr hx_mem)
  have hζ : IsKushnerClarkNoise a (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
    isKushnerClarkNoise_of_tendsto (s := 0) (by simp)
  have hb : Tendsto b atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h1 : Tendsto (fun k : ℕ ↦ -1 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [neg_div, neg_zero] using (tendsto_const_nhds.div_atTop htop).neg
    exact (show (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
      ext i; fin_cases i <;> simp) ▸ tendsto_toLp_fin2 h0 h1
  have hS_basin : S ⊆ Dynamics.Semigroup.basinOfAttraction polyFlow ({0} : Set _) := fun y _ ↦ by
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0)]
    simpa only [Metric.infDist_singleton, ← tendsto_iff_dist_tendsto_zero] using h_basin_univ y
  have hx_conv := tendsto_of_isAsymptoticallyStable_ode_noise hh_loc polyFlow hφ_deriv 0
    h_lyap ⟨1, zero_lt_one, fun y _ ↦ h_basin_univ y⟩ ha_pos ha_rm.not_summable ha_rm.tendsto_zero
    hrec hx_bdd hζ hb (isCompact_closedBall 0 1) hS_basin strictMono_id hx_mem
  refine ⟨⟨polyDrift, polyFlow, a, x, fun _ ↦ 0, b, S, id, hh_loc, hh_not_lip, hφ_deriv, h_lyap,
    ⟨1, zero_lt_one, fun y _ ↦ h_basin_univ y⟩, ha_pos, ha_rm.not_summable, ha_rm.tendsto_zero,
    hx0_ne, hrec, hx_bdd, hζ, hb, isCompact_closedBall 0 1, hS_basin, strictMono_id, hx_mem,
    hx_conv⟩, ?_⟩
  let h_s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ WithLp.toLp 2 ![y 0, -y 1]
  let x_s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  refine ⟨h_s, saddleFlow, x_s, fun y s ↦ ?_,
    fun t ↦ by ext i; fin_cases i <;> simp [saddleFlow, saddleFlowMap], ?_, ?_, ?_⟩
  · have hd0 : HasDerivAt (fun τ ↦ Real.exp τ * y 0) (Real.exp s * y 0) s := by
      simpa [mul_comm] using (hasDerivAt_id' s).exp.mul_const (y 0)
    have hd1 : HasDerivAt (fun τ ↦ Real.exp (-τ) * y 1) (-(Real.exp (-s) * y 1)) s := by
      simpa [mul_comm] using (hasDerivAt_id' s).neg.exp.mul_const (y 1)
    rw [show (fun τ ↦ saddleFlow τ y) =
        fun τ ↦ (Real.exp τ * y 0) • e2Basis0 + (Real.exp (-τ) * y 1) • e2Basis1 from
          funext fun τ ↦ toLp_fin2_eq_smul _ _,
      show h_s (saddleFlow s y) =
        (Real.exp s * y 0) • e2Basis0 + (-(Real.exp (-s) * y 1)) • e2Basis1 from by
          ext i; fin_cases i <;> simp [h_s, saddleFlow, saddleFlowMap, e2Basis0, e2Basis1]]
    exact (hd0.smul_const e2Basis0).add (hd1.smul_const e2Basis1)
  · intro hlyap; obtain ⟨δ, hδ, hy_lyap⟩ := hlyap 1 zero_lt_one
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 0]
    have hy_dist : dist y 0 < δ := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp [y, Fin.sum_univ_two, Real.sqrt_sq (half_pos hδ).le]; linarith
    obtain ⟨t, ht_nn, ht_gt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (((Real.tendsto_exp_atTop.const_mul_atTop (half_pos hδ)).congr
        fun _ ↦ mul_comm _ _).eventually_gt_atTop 1)).exists
    have hlt := hy_lyap y hy_dist t ht_nn
    have h0 : |(saddleFlow t y).ofLp 0| ≤ ‖saddleFlow t y‖ := PiLp.norm_apply_le (saddleFlow t y) 0
    rw [show (saddleFlow t y).ofLp 0 = Real.exp t * (δ / 2) by simp [saddleFlow, saddleFlowMap, y],
      abs_of_pos (mul_pos (Real.exp_pos t) (half_pos hδ))] at h0
    rw [dist_zero_right] at hlt; linarith
  · intro hmem
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0)]
      at hmem
    simp only [Metric.infDist_singleton] at hmem
    have h10 := ge_of_tendsto hmem ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [dist_zero_right]; have h0 := PiLp.norm_apply_le (saddleFlow t (WithLp.toLp 2 ![1, 0])) 0
      rw [Real.norm_eq_abs, show (saddleFlow t (WithLp.toLp 2 ![1, 0])).ofLp 0 = Real.exp t from by
        simp [saddleFlow, saddleFlowMap], abs_of_pos (Real.exp_pos t)] at h0
      exact (Real.one_le_exp ht).trans h0)
    norm_num at h10
  · intro hlim
    have h0 : Tendsto (fun k ↦ (x_s k).ofLp 0) atTop (𝓝 ((0 : EuclideanSpace ℝ (Fin 2)).ofLp 0)) :=
      ((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).continuousAt.tendsto.comp hlim
    simp only [x_s, Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    exact one_ne_zero (tendsto_nhds_unique h0 tendsto_const_nhds).symm

end Witnesses

end ProbabilityTheory
