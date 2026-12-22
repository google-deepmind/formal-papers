module

public import PaperLib.Probability.StochasticApproximation.StepDescent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Probability.StochasticApproximation.LyapunovShadowing
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Expanding-Truncation Stochastic Approximation and Limit-Set Convergence

Andrieu–Moulines–Priouret limit-set distance convergence for trajectories eventually trapped in a
compact set, finite-reset stabilization and limit-set convergence for Chen's expanding-truncation
stochastic approximation under increasing compact exhaustions, and a compact-exhaustion sharpness
counterexample on `ℝ`.

## Main declarations

* `ProbabilityTheory.tendsto_infDist_of_eventually_in_compact`: convergence of `Metric.infDist` to
  the invariant set `Λ` and `Λ ∩ K_comp` for trajectories eventually in a compact set `K_comp`.
* `ProbabilityTheory.expandingTruncation_finite_resets_and_tendsto_infDist`: finite-reset
  stabilization (`expandingTruncationIndex` bounded above) and `Metric.infDist` convergence to `Λ`
  under increasing compact exhaustions `(K_q)_{q ∈ ℕ}`.
* `ProbabilityTheory.exists_unbounded_expandingTruncationIndex_not_compactExhaustion`: sharpness
  counterexample showing that an increasing compact union covering `X` without the
  compact-exhaustion property can exhibit unbounded resets.

## References

* Ashwin Verma, Soheil Mohajer, Behrouz Touri, *Multi-Agent Fact Checking*, arXiv:2503.02116
  (2025) (source licensed under CC BY 4.0).
-/

open Filter Finset Set
open scoped Topology

namespace ProbabilityTheory

section Helpers

private lemma exists_norm_le_on_compact {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : ContinuousOn g K) : ∃ M ≥ (1 : ℝ), ∀ x ∈ K, ‖g x‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, le_rfl, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hg.norm
    exact ⟨max 1 ‖g x₀‖, le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private lemma bddBelow_range_of_eventually {u : ℕ → ℝ} {T : ℕ} {m : ℝ}
    (hm : ∀ n ≥ T, m ≤ u n) : BddBelow (Set.range u) := by
  refine ⟨min m ((Finset.range (T + 1)).inf' (by simp) u), ?_⟩; rintro _ ⟨n, rfl⟩
  rcases le_or_gt T n with hn | hn
  · exact (min_le_left _ _).trans (hm n hn)
  · exact (min_le_right _ _).trans (Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)))

private lemma ico_sum_sub {M : Type*} [AddCommGroup M] (g : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp
  | succ m ih => rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]; abel

end Helpers

section ExpandingTruncationConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma tendsto_abs_sub_V_of_eventually_in_compact
    {U X : Set E} (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {K_comp : Set E} (hK : IsCompact K_comp)
    (hKX : K_comp ⊆ X) {x : ℕ → E} {a : ℕ → ℝ} {ξ : ℕ → E} {T_q : ℕ}
    (hx : ∀ k ≥ T_q, x k ∈ K_comp ∧ x (k + 1) = x k + a k • (f (x k) + ξ k))
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k)) :
    Tendsto (fun j ↦ |V (x (j + 1)) - V (x j)|) atTop (𝓝 0) := by
  have hK_U : K_comp ⊆ U := hKX.trans hXU
  obtain ⟨M_f, _, hM_f⟩ := exists_norm_le_on_compact hK (hf.mono hK_U)
  let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r_V, hr_V_pos, hr_V_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hV.continuousOn.mono hK_U)) ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_lim (r_V / (2 * M_f)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hξ_cauchy (r_V / 2) (half_pos hr_V_pos)
  refine ⟨max T_q (max N₁ N₂), fun j hj ↦ ?_⟩
  have hj_Tq : T_q ≤ j := (le_max_left _ _).trans hj; have ha_lt : a j < r_V / (2 * M_f) := by
    have h := hN₁ j (((le_max_left _ _).trans (le_max_right _ _)).trans hj)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg j)] at h
  have hS_lt : ‖S (j + 1) - S j‖ < r_V / 2 := by
    simpa [S, dist_eq_norm] using hN₂ (j + 1) (by omega) j (by omega)
  have hdist_lt : dist (x (j + 1)) (x j) < r_V := by
    rw [dist_eq_norm, (hx j hj_Tq).2, add_sub_cancel_left, smul_add,
      show a j • ξ j = S (j + 1) - S j by
        dsimp only [S]; rw [Finset.sum_range_succ, add_sub_cancel_left]]
    have h1 : ‖a j • f (x j)‖ < r_V / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (ha_nonneg j)]
      have hle : a j * ‖f (x j)‖ ≤ a j * M_f :=
        mul_le_mul_of_nonneg_left (hM_f (x j) (hx j hj_Tq).1) (ha_nonneg j)
      have hlt : a j * M_f < (r_V / (2 * M_f)) * M_f :=
        mul_lt_mul_of_pos_right ha_lt (by positivity)
      rw [show (r_V / (2 * M_f)) * M_f = r_V / 2 by field_simp] at hlt; linarith
    linarith [norm_add_le (a j • f (x j)) (S (j + 1) - S j)]
  have hV_lt := hr_V_unif (x (j + 1)) (hx (j + 1) (Nat.le_succ_of_le hj_Tq)).1
    (x j) (hx j hj_Tq).1 hdist_lt
  rwa [Real.dist_eq, sub_zero, abs_abs]

private lemma mapClusterPt_V_mem_image_of_eventually_in_compact
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {K_comp Λ : Set E} (hK : IsCompact K_comp)
    (hKX : K_comp ⊆ X) (hΛ_closed : IsClosed Λ) (hV_neg : ∀ x ∈ X \ Λ, fderiv ℝ V x (f x) < 0)
    {x : ℕ → E} {a : ℕ → ℝ} {ξ : ℕ → E} {T_q : ℕ}
    (hx : ∀ k ≥ T_q, x k ∈ K_comp ∧ x (k + 1) = x k + a k • (f (x k) + ξ k))
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0)) (ha_not_sum : ¬ Summable a)
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k))
    (m_V : ℝ) (hm_V : ∀ z ∈ V '' K_comp, m_V ≤ z)
    {y : ℝ} (hy : MapClusterPt y atTop (fun n ↦ V (x n))) : y ∈ V '' (Λ ∩ K_comp) := by
  have hK_U : K_comp ⊆ U := hKX.trans hXU; have hS_Λ_comp : IsCompact (V '' (Λ ∩ K_comp)) :=
    (hK.inter_left hΛ_closed).image_of_continuousOn
      (hV.continuousOn.mono (Set.inter_subset_right.trans hK_U))
  rw [← hS_Λ_comp.isClosed.closure_eq, Metric.mem_closure_iff]; intro r hr
  obtain ⟨t, ht_cov⟩ := hS_Λ_comp.elim_finite_subcover
    (fun s : {s : ℝ // s ∈ V '' (Λ ∩ K_comp)} ↦ Metric.ball s.val (r / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos hr)⟩
  let L_list : List {s : ℝ // s ∈ V '' (Λ ∩ K_comp)} := t.toList; let m : ℕ := L_list.length
  let c : ℕ → ℝ := fun i ↦ if hi : i < m then L_list[i].val else 0
  have hS_cov : V '' (Λ ∩ K_comp) ⊆ ⋃ i ∈ Finset.range m, Metric.ball (c i) (r / 2) := fun s hs ↦ by
    obtain ⟨s₀, hs₀_t, hs_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hs)
    have hs₀_list : s₀ ∈ L_list := Finset.mem_toList.mpr hs₀_t
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hs₀_list
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
    dsimp only [c, m, L_list]
    split_ifs with h
    · exact hi_eq ▸ hs_ball
    · exact absurd (show i < t.toList.length from hi_lt) h
  let N_nbhd : Set E := U ∩ V ⁻¹' (⋃ i ∈ Finset.range m, Metric.ball (c i) (r / 2))
  obtain ⟨xhat, δ, hδ_pos, ε, hε_pos, lam, hlam_pos, hshadow⟩ :=
    shadowing_descent_of_contDiffOn_open hU hXU hf hV hK hKX
      (hV.continuousOn.isOpen_inter_preimage hU (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball))
      (fun w ⟨hwK, hwN⟩ ↦ hV_neg w ⟨hKX hwK, fun hwΛ ↦ hwN ⟨hK_U hwK, hS_cov ⟨w, ⟨hwΛ, hwK⟩, rfl⟩⟩⟩)
      hx ha_nonneg ha_lim hξ_cauchy
  let c' : ℕ → ℝ := fun i ↦ c i - r / 2; let d : ℕ → ℝ := fun i ↦ c i + r / 2
  obtain ⟨i, hi_range, hlo, hhi⟩ := Set.mem_iUnion₂.mp
    (tendsto_finiteIcc_of_step_descent m c' d (u := fun n ↦ V (xhat n)) (a := a) (x := y)
      (by obtain ⟨T₀, hT₀, _, _, hV_diff, _⟩ :=
            hshadow δ ⟨hδ_pos, le_rfl⟩ lam ⟨hlam_pos, le_rfl⟩ 1 one_pos
          exact bddBelow_range_of_eventually (T := T₀) (m := m_V - 1) fun n hn ↦ by
            linarith [hm_V (V (x n)) ⟨x n, (hx n (hT₀.trans hn)).1, rfl⟩, abs_le.mp (hV_diff n hn)])
      ha_nonneg ha_not_sum hε_pos
      (fun η hη ↦ by
        obtain ⟨T₀, _, _, _, _, hdesc⟩ := hshadow δ ⟨hδ_pos, le_rfl⟩ lam ⟨hlam_pos, le_rfl⟩ η hη
        refine ⟨T₀, fun j hj ↦ ?_⟩
        have h1 := hdesc (j + 1) (Nat.succ_le_succ hj); simp only [Nat.add_sub_cancel] at h1
        have hind : N_nbhd.indicator (fun _ ↦ (1 : ℝ)) (xhat j) ≤
            (⋃ i ∈ Finset.range m, Set.Icc (c' i) (d i)).indicator (fun _ ↦ (1 : ℝ))
              (V (xhat j)) := by
          by_cases hjN : xhat j ∈ N_nbhd
          · rw [Set.indicator_of_mem hjN]
            have hmem_Icc : V (xhat j) ∈ ⋃ i ∈ Finset.range m, Set.Icc (c' i) (d i) := by
              obtain ⟨i', hi_range, hi_ball⟩ := Set.mem_iUnion₂.mp hjN.2
              refine Set.mem_iUnion₂.mpr ⟨i', hi_range, ?_⟩
              rw [Metric.mem_ball, Real.dist_eq] at hi_ball; obtain ⟨hlo, hhi⟩ := abs_lt.mp hi_ball
              exact ⟨by dsimp only [c']; linarith, by dsimp only [d]; linarith⟩
            rw [Set.indicator_of_mem hmem_Icc]
          · classical
            rw [Set.indicator_of_notMem hjN, Set.indicator_apply]
            split_ifs <;> norm_num
        have hcoeff : 0 ≤ η + a j * ε := add_nonneg hη.le (mul_nonneg (ha_nonneg j) hε_pos.le)
        exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hind hcoeff) _))
      (by rw [mapClusterPt_iff_frequently]; intro s hs
          obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hs; obtain ⟨T₀, _, _, _, hV_diff, _⟩ :=
            hshadow δ ⟨hδ_pos, le_rfl⟩ lam ⟨hlam_pos, le_rfl⟩ (η / 2) (half_pos hη)
          rw [frequently_atTop]; intro N; obtain ⟨j, hj_ge, hj_dist⟩ := (frequently_atTop.mp
            ((mapClusterPt_iff_frequently.mp hy) (Metric.ball y (η / 2))
              (Metric.ball_mem_nhds y (half_pos hη)))) (max N T₀)
          refine ⟨j, (le_max_left N T₀).trans hj_ge, hball ?_⟩
          have h1 : |V (xhat j) - V (x j)| ≤ η / 2 := by
            rw [abs_sub_comm]; exact hV_diff j ((le_max_right N T₀).trans hj_ge)
          rw [Metric.mem_ball, Real.dist_eq] at hj_dist ⊢; exact abs_sub_lt_iff.mpr
            ⟨by linarith [(abs_lt.mp hj_dist).2, (abs_le.mp h1).2],
             by linarith [(abs_lt.mp hj_dist).1, (abs_le.mp h1).1]⟩))
  have hi_lt : i < L_list.length := Finset.mem_range.mp hi_range
  refine ⟨c i, ?_, ?_⟩
  · dsimp only [c]; rw [dite_eq_left hi_lt]; exact L_list[i].property
  · rw [Real.dist_eq, abs_sub_lt_iff]; dsimp only [c', d] at hlo hhi
    constructor <;> linarith [half_lt_self hr]

/-- **Limit-set distance convergence for trajectories eventually in a compact set**: if `x_n`
eventually lies in a compact subset `K_comp ⊆ X` and follows `x_{n+1} = x_n + a_n • (f x_n + ξ_n)`
with `a_n ≥ 0`, `a_n → 0`, `¬ Summable a`, Cauchy noise sums `∑_{k < n} a_k • ξ_k`, a closed set
`Λ` with `fderiv ℝ V y (f y) < 0` on `X \ Λ`, and `interior (V '' Λ) = ∅`, then
`Metric.infDist (x n) (Λ ∩ K_comp) → 0` and `Metric.infDist (x n) Λ → 0`. -/
public theorem tendsto_infDist_of_eventually_in_compact
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U)
    {f : E → E} (hf : ContinuousOn f U) {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {K_comp Λ : Set E} (hK : IsCompact K_comp) (hKX : K_comp ⊆ X)
    (hΛ_closed : IsClosed Λ)
    (hV_neg : ∀ x ∈ X \ Λ, fderiv ℝ V x (f x) < 0) (hΛ_empty : interior (V '' Λ) = ∅)
    {x : ℕ → E} {a : ℕ → ℝ} {ξ : ℕ → E} {T_q : ℕ}
    (hx : ∀ k ≥ T_q, x k ∈ K_comp ∧ x (k + 1) = x k + a k • (f (x k) + ξ k))
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0)) (ha_not_sum : ¬ Summable a)
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k)) :
    Tendsto (fun n ↦ Metric.infDist (x n) (Λ ∩ K_comp)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) Λ) atTop (𝓝 0) := by
  have hK_U : K_comp ⊆ U := hKX.trans hXU
  have hVK_comp : IsCompact (V '' K_comp) := hK.image_of_continuousOn (hV.continuousOn.mono hK_U)
  obtain ⟨m_V, hm_V⟩ := hVK_comp.bddBelow; obtain ⟨M_V, hM_V⟩ := hVK_comp.bddAbove
  obtain ⟨M_f, _, hM_f⟩ := exists_norm_le_on_compact hK (hf.mono hK_U)
  have hcluster_S_Λ : ∀ y : ℝ, MapClusterPt y atTop (fun n ↦ V (x n)) → y ∈ V '' (Λ ∩ K_comp) :=
    fun y hy ↦ mapClusterPt_V_mem_image_of_eventually_in_compact
      hU hXU hf hV hK hKX hΛ_closed hV_neg hx ha_nonneg ha_lim ha_not_sum hξ_cauchy m_V hm_V hy
  obtain ⟨L, hL_lim⟩ := tendsto_of_bdd_of_step_tendsto_zero_of_interior_empty
    (bddBelow_range_of_eventually fun n hn ↦ hm_V ⟨x n, (hx n hn).1, rfl⟩)
    ⟨max M_V ((Finset.range (T_q + 1)).sup' (by simp) (fun n ↦ V (x n))), by
      rintro _ ⟨n, rfl⟩; rcases le_or_gt T_q n with hn | hn
      · exact (hM_V ⟨x n, (hx n hn).1, rfl⟩).trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun n ↦ V (x n))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)⟩
    (tendsto_abs_sub_V_of_eventually_in_compact hXU hf hV hK hKX hx ha_nonneg ha_lim hξ_cauchy)
    hcluster_S_Λ (by
      rw [← Set.subset_empty_iff, ← hΛ_empty]
      exact interior_mono (Set.image_mono Set.inter_subset_left))
  have hΛ_K_ne : (Λ ∩ K_comp).Nonempty := by
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq
      (fun j ↦ ⟨hm_V ⟨x (j + T_q), (hx (j + T_q) (Nat.le_add_left T_q j)).1, rfl⟩,
        hM_V ⟨x (j + T_q), (hx (j + T_q) (Nat.le_add_left T_q j)).1, rfl⟩⟩)
    have hcl : MapClusterPt y atTop ((fun n ↦ V (x n)) ∘ (fun k ↦ φ k + T_q)) := hφ_lim.mapClusterPt
    obtain ⟨w, hw, _⟩ := hcluster_S_Λ y
      (hcl.of_comp ((tendsto_add_atTop_nat T_q).comp hφ_mono.tendsto_atTop))
    exact ⟨w, hw⟩
  have htend_Λ_K : Tendsto (fun n ↦ Metric.infDist (x n) (Λ ∩ K_comp)) atTop (𝓝 0) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ρ₀, hρ₀_pos, hnot_ev⟩ := hnot
    choose ψ hψ_ge hψ_dist using fun k : ℕ ↦ hnot_ev (max T_q k)
    obtain ⟨x_inf, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq
      fun k ↦ (hx (ψ k) ((le_max_left T_q k).trans (hψ_ge k))).1
    have hx_inf_cl : MapClusterPt x_inf atTop x := hφ_lim.mapClusterPt.of_comp (tendsto_atTop_mono
      (fun k ↦ (le_max_right T_q (φ k)).trans (hψ_ge (φ k))) hφ_mono.tendsto_atTop)
    have hx_inf_dist : ρ₀ ≤ Metric.infDist x_inf (Λ ∩ K_comp) := by
      refine ge_of_tendsto (((Metric.continuous_infDist_pt (Λ ∩ K_comp)).tendsto x_inf).comp hφ_lim)
        (Eventually.of_forall fun k ↦ ?_)
      have h := hψ_dist (φ k)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
    let N_nbhd : Set E := U \ Metric.closedBall x_inf (ρ₀ / 2)
    obtain ⟨xhat, δ, hδ_pos, ε, hε_pos, lam, hlam_pos, hshadow⟩ :=
      shadowing_descent_of_contDiffOn_open hU hXU hf hV hK hKX
        (N_nbhd := U \ Metric.closedBall x_inf (ρ₀ / 2)) (hU.sdiff Metric.isClosed_closedBall)
        (fun w ⟨hwK, hwN⟩ ↦ hV_neg w ⟨hKX hwK, fun hwΛ ↦ hwN ⟨hK_U hwK, by
          rw [Metric.mem_closedBall, dist_comm]
          have hle : Metric.infDist x_inf (Λ ∩ K_comp) ≤ dist x_inf w :=
            Metric.infDist_le_dist_of_mem ⟨hwΛ, hwK⟩
          linarith⟩⟩)
        hx ha_nonneg ha_lim hξ_cauchy
    let δ' : ℝ := min δ (ρ₀ / 4); let c_drop : ℝ := ε * ρ₀ / M_f; let η : ℝ := c_drop / 64
    obtain ⟨T, hT_ge, hx_xhat_dist, _, hV_xhat_diff, hdesc⟩ := hshadow δ'
      ⟨lt_min hδ_pos (by positivity), min_le_left _ _⟩ lam ⟨hlam_pos, le_rfl⟩ η (by positivity)
    obtain ⟨T_c, hT_c⟩ := Metric.cauchySeq_iff.mp hξ_cauchy (ρ₀ / 16) (by positivity)
    obtain ⟨T_L, hT_L⟩ := Metric.tendsto_atTop.mp hL_lim η (by positivity)
    have hfreq_inf := (mapClusterPt_iff_frequently.mp hx_inf_cl)
      (Metric.ball x_inf (ρ₀ / 8)) (Metric.ball_mem_nhds x_inf (by positivity))
    obtain ⟨j₀, hj₀_ge, hj₀_ball⟩ := (frequently_atTop.mp hfreq_inf) (max T (max T_c T_L))
    have hj₀_T : T ≤ j₀ := (le_max_left _ _).trans hj₀_ge
    have hj₀_dist : dist (x j₀) x_inf < ρ₀ / 8 := Metric.mem_ball.mp hj₀_ball
    have hxhat_notN_of : ∀ j, j₀ ≤ j → dist (x j) x_inf < ρ₀ / 4 → xhat j ∉ N_nbhd :=
      fun j hj_ge hj_lt ⟨_, hj_ball⟩ ↦ by
        apply hj_ball; rw [Metric.mem_closedBall]
        have h1 : dist (xhat j) (x j) ≤ δ' := by
          rw [dist_comm, dist_eq_norm]; exact hx_xhat_dist j (hj₀_T.trans hj_ge)
        linarith [dist_triangle (xhat j) (x j) x_inf, (min_le_right δ (ρ₀ / 4) : δ' ≤ ρ₀ / 4)]
    have hex_exit : ∃ j₁ : ℕ, j₀ < j₁ ∧ ρ₀ / 4 ≤ dist (x j₁) x_inf := by
      by_contra! hstay
      have htele : ∀ k : ℕ,
          V (xhat (j₀ + k)) ≤ V (xhat j₀) - ε * ∑ l ∈ Finset.range k, a (l + j₀) := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih =>
          have h1 := hdesc (j₀ + m + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
          have hj_lt : dist (x (j₀ + m)) x_inf < ρ₀ / 4 := by
            rcases eq_or_lt_of_le (Nat.le_add_right j₀ m) with hm0 | hm_gt
            · rw [← hm0]; exact hj₀_dist.trans (by linarith)
            · exact hstay _ hm_gt
          rw [Set.indicator_of_notMem (hxhat_notN_of (j₀ + m) (Nat.le_add_right j₀ m) hj_lt),
            mul_zero, add_zero] at h1
          rw [← add_assoc, Finset.sum_range_succ, Nat.add_comm m j₀, mul_add]; linarith
      exact ha_not_sum ((summable_nat_add_iff j₀).mp
        (summable_of_sum_range_le (c := (V (xhat j₀) - (m_V - η)) / ε)
          (fun l ↦ ha_nonneg (l + j₀))
          (fun k ↦ (le_div_iff₀' hε_pos).mpr (by
            have hm_k : m_V ≤ V (x (j₀ + k)) := hm_V ⟨x (j₀ + k), (hx (j₀ + k) (by omega)).1, rfl⟩
            have hdiff_k := (abs_le.mp (hV_xhat_diff (j₀ + k) (by omega))).2
            have htele_k := htele k; linarith))))
    classical
    let j₁ : ℕ := Nat.find hex_exit; obtain ⟨hj₁_gt, hj₁_dist⟩ := Nat.find_spec hex_exit
    have hVhat_drop : V (xhat j₁) ≤ V (xhat j₀) - ε * ∑ j ∈ Finset.Ico j₀ j₁, a j := by
      have hsum : V (xhat j₁) - V (xhat j₀) ≤ ∑ j ∈ Finset.Ico j₀ j₁, -(a j * ε) :=
        (ico_sum_sub (fun j ↦ V (xhat j)) hj₁_gt.le).symm.trans_le
          (Finset.sum_le_sum fun j hj ↦ by
            have hj_mem := Finset.mem_Ico.mp hj
            have h1 := hdesc (j + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
            have hj_lt : dist (x j) x_inf < ρ₀ / 4 := by
              rcases eq_or_lt_of_le hj_mem.1 with rfl | hj_gt
              · linarith
              · by_contra! hle; exact Nat.find_min hex_exit hj_mem.2 ⟨hj_gt, hle⟩
            rw [Set.indicator_of_notMem (hxhat_notN_of j hj_mem.1 hj_lt), mul_zero, add_zero] at h1
            linarith)
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm] at hsum; linarith
    let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k
    have hnorm_upper : ‖x j₁ - x j₀‖ ≤ M_f * (∑ j ∈ Finset.Ico j₀ j₁, a j) + ρ₀ / 16 := by
      rw [show x j₁ - x j₀ = (∑ j ∈ Finset.Ico j₀ j₁, a j • f (x j)) + (S j₁ - S j₀) by
        rw [← ico_sum_sub x hj₁_gt.le, ← ico_sum_sub S hj₁_gt.le, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hj_mem := Finset.mem_Ico.mp hj
          dsimp only [S]; rw [(hx j (by omega)).2, smul_add, Finset.sum_range_succ]; abel]
      have h1 : ‖∑ j ∈ Finset.Ico j₀ j₁, a j • f (x j)‖ ≤ M_f * ∑ j ∈ Finset.Ico j₀ j₁, a j := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, mul_comm]))
        rw [norm_smul, Real.norm_of_nonneg (ha_nonneg j)]; exact mul_le_mul_of_nonneg_left
          (hM_f (x j) (hx j (by have := (Finset.mem_Ico.mp hj).1; omega)).1) (ha_nonneg j)
      have h2 : ‖S j₁ - S j₀‖ < ρ₀ / 16 := by
        simpa [S, dist_eq_norm] using
          hT_c j₁ (by omega) j₀ (((le_max_left _ _).trans (le_max_right _ _)).trans hj₀_ge)
      linarith [norm_add_le (∑ j ∈ Finset.Ico j₀ j₁, a j • f (x j)) (S j₁ - S j₀)]
    have hsum_lower : ρ₀ / (16 * M_f) ≤ ∑ j ∈ Finset.Ico j₀ j₁, a j := by
      rw [dist_eq_norm] at hj₁_dist hj₀_dist; exact (div_le_iff₀' (by positivity)).mpr
        (by linarith [norm_sub_le_norm_sub_add_norm_sub (x j₁) (x j₀) x_inf])
    have h0 := abs_le.mp (hV_xhat_diff j₀ hj₀_T); have h1 := abs_le.mp (hV_xhat_diff j₁ (by omega))
    have hmul : c_drop / 16 ≤ ε * ∑ j ∈ Finset.Ico j₀ j₁, a j := by
      rw [show c_drop / 16 = ε * (ρ₀ / (16 * M_f)) by dsimp only [c_drop]; ring]
      exact mul_le_mul_of_nonneg_left hsum_lower hε_pos.le
    have hL0 := abs_lt.mp (by
      simpa [Real.dist_eq] using
        hT_L j₀ (((le_max_right _ _).trans (le_max_right _ _)).trans hj₀_ge))
    have hL1 := abs_lt.mp (by simpa [Real.dist_eq] using hT_L j₁ (by omega))
    dsimp only [η] at h0 h1 hL0 hL1; linarith
  exact ⟨htend_Λ_K, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_Λ_K
    (fun _ ↦ Metric.infDist_nonneg)
    (fun n ↦ Metric.infDist_le_infDist_of_subset Set.inter_subset_left hΛ_K_ne)⟩

private noncomputable def freeEulerIter (init : E) (f : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) : ℕ → E
  | 0 => init
  | k + 1 => freeEulerIter init f a ξ k + a k • (f (freeEulerIter init f a ξ k) + ξ k)

private lemma expandingTruncationIndex_bddAbove
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) (hsub : ∀ M' : ℝ, IsCompact {x ∈ X | V x ≤ M'})
    {Λ : Set E} (hV_neg : ∀ x ∈ X \ Λ, fderiv ℝ V x (f x) < 0)
    {K : ℕ → Set E} (hK_sub : ∀ q, K q ⊆ X) (hK_mono' : Monotone K)
    (hK_exh : ∀ W ⊆ X, IsCompact W → ∃ q, W ⊆ K q) (hΛ_bdd : ∃ M₀ : ℝ, ∀ x ∈ Λ, V x < M₀)
    {init x₀ : E} (hinit_all : ∀ m : ℕ, init ∈ K (m + 1)) {a : ℕ → ℝ} {ξ : ℕ → E}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k))
    (h_mem : ∃ T_mem : ℕ, ∀ n ≥ T_mem, expandingTruncationIter K init f a ξ x₀ n +
      a n • (f (expandingTruncationIter K init f a ξ x₀ n) + ξ n) ∈ X) :
    ∃ B : ℕ, ∀ n : ℕ, expandingTruncationIndex K init f a ξ x₀ n ≤ B := by
  let x := expandingTruncationIter K init f a ξ x₀
  let q := expandingTruncationIndex K init f a ξ x₀; by_contra! hunbdd
  obtain ⟨M₀, hM₀⟩ := hΛ_bdd; let M_init : ℝ := max M₀ (V init); let M : ℝ := M_init + 1
  obtain ⟨δ₀, hδ₀_pos, lam₀, hlam₀_pos, hinv⟩ := sublevel_invariance_of_contDiffOn_open
    hU hXU hf hV (lt_add_one M_init) hsub
    (fun y hyX hyV ↦ hV_neg y ⟨hyX, fun hyΛ ↦ by linarith [hM₀ y hyΛ, le_max_left M₀ (V init)]⟩)
  obtain ⟨q_W, hq_W⟩ := hK_exh {y ∈ X | V y ≤ M} (fun _ hy ↦ hy.1) (hsub M)
  obtain ⟨T_mem, hT_mem⟩ := h_mem
  obtain ⟨N_a, hN_a⟩ := Metric.tendsto_atTop.mp ha_lim lam₀ hlam₀_pos
  obtain ⟨N_c, hN_c⟩ := Metric.cauchySeq_iff.mp hξ_cauchy δ₀ hδ₀_pos
  let N₁ : ℕ := max T_mem (max N_a N_c); let B : ℕ := max (q N₁) q_W
  have hex₁ : ∃ m : ℕ, B < q m := hunbdd B; classical
  let m₁ : ℕ := Nat.find hex₁; have hm₁_gt : B < q m₁ := Nat.find_spec hex₁
  obtain ⟨n₁, hn₁_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by
    intro heq; have h1 : q 0 ≤ B := (expandingTruncationIndex_mono K init f a ξ x₀
      (Nat.zero_le N₁)).trans (le_max_left (q N₁) q_W); rw [heq] at hm₁_gt; omega : m₁ ≠ 0)
  rw [Nat.succ_eq_add_one] at hn₁_eq; have hqn₁_eq : q n₁ = B := by
    have hn₁_le_B : q n₁ ≤ B := not_lt.mp (Nat.find_min hex₁ (by omega))
    have hle := expandingTruncationIndex_succ_le K init f a ξ x₀ n₁
    change q (n₁ + 1) ≤ q n₁ + 1 at hle; rw [← hn₁_eq] at hle; omega
  have hqm₁_eq : q m₁ = B + 1 := by
    have hle := expandingTruncationIndex_succ_le K init f a ξ x₀ n₁
    change q (n₁ + 1) ≤ q n₁ + 1 at hle; rw [← hn₁_eq, hqn₁_eq] at hle; omega
  have hn₁_ge_N₁ : N₁ ≤ n₁ := by
    by_contra! hlt; exact absurd ((expandingTruncationIndex_mono K init f a ξ x₀
      (by omega : m₁ ≤ N₁)).trans (le_max_left _ _)) (not_le.mpr hm₁_gt)
  have hx_m₁_init : x m₁ = init := by
    rw [hn₁_eq]; exact expandingTruncationIter_succ_eq_init_of_reset K init f a ξ x₀
      ((expandingTruncationReset_iff_index_succ K init f a ξ x₀ n₁).mpr
        (by change q (n₁ + 1) = q n₁ + 1; rw [← hn₁_eq, hqn₁_eq, hqm₁_eq]))
  have hex₂ : ∃ m : ℕ, B + 1 < q m := hunbdd (B + 1)
  let m₂ : ℕ := Nat.find hex₂; have hm₂_gt : B + 1 < q m₂ := Nat.find_spec hex₂
  have hm₁_lt_m₂ : m₁ < m₂ := by
    by_contra! hle; have : q m₂ ≤ q m₁ := expandingTruncationIndex_mono K init f a ξ x₀ hle; omega
  obtain ⟨n₂, hn₂_add⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
  rw [Nat.succ_eq_add_one] at hn₂_add
  have hqm₂_pred_eq : q n₂ = B + 1 := le_antisymm (not_lt.mp (Nat.find_min hex₂ (by omega)))
    (hqm₁_eq ▸ expandingTruncationIndex_mono K init f a ξ x₀ (by omega : m₁ ≤ n₂))
  have hq_mid : ∀ k : ℕ, m₁ + k < m₂ → q (m₁ + k) = B + 1 := fun k hk ↦ le_antisymm
    (not_lt.mp (Nat.find_min hex₂ hk))
    (hqm₁_eq ▸ expandingTruncationIndex_mono K init f a ξ x₀ (Nat.le_add_right m₁ k))
  let t : ℕ := m₂ - m₁; let a' : ℕ → ℝ := fun k ↦ a (m₁ + k)
  let ξ' : ℕ → E := fun k ↦ ξ (m₁ + k); let θ : ℕ → E := freeEulerIter init f a' ξ'
  have hθ_eq : ∀ k < t, θ k = x (m₁ + k) := fun k hk ↦ by
    induction k with
    | zero => exact hx_m₁_init.symm
    | succ m ihm =>
      have hno : ¬ expandingTruncationReset K init f a ξ x₀ (m₁ + m) :=
        (not_expandingTruncationReset_iff_index_succ K init f a ξ x₀ (m₁ + m)).mpr (by
          have h1 := hq_mid m (by dsimp only [t] at hk; omega)
          have h2 := hq_mid (m + 1) (by dsimp only [t] at hk; omega)
          change q (m₁ + m + 1) = q (m₁ + m); rw [show m₁ + m + 1 = m₁ + (m + 1) by omega, h2, h1])
      change θ m + a' m • (f (θ m) + ξ' m) = x (m₁ + (m + 1)); dsimp only [a', ξ']
      rw [ihm (Nat.lt_of_succ_lt hk)]
      exact (expandingTruncationIter_succ_eq_add_of_not_reset K init f a ξ x₀ hno).symm
  have hθ_t_eq : θ t = x n₂ + a n₂ • (f (x n₂) + ξ n₂) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one] at ht'; rw [ht']
    change θ t' + a' t' • (f (θ t') + ξ' t') = x n₂ + a n₂ • (f (x n₂) + ξ n₂)
    dsimp only [a', ξ']; rw [hθ_eq t' (by omega), show m₁ + t' = n₂ by omega]
  have hcand_K : x n₂ + a n₂ • (f (x n₂) + ξ n₂) ∈ K (q n₂) := by
    have hV_cand : V (θ t) ≤ M := hinv θ a' ξ' t (by dsimp only [t]; omega) (fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hk_lt
        · rw [hθ_t_eq]; exact hT_mem n₂ (by omega)
        · rw [hθ_eq k hk_lt]
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ + k ≠ 0)
          rw [Nat.succ_eq_add_one] at hm'
          have hmem := expandingTruncationIter_mem_succ K init f a ξ x₀ hinit_all m'
          change x (m' + 1) ∈ K (q (m' + 1)) at hmem
          rw [← hm', hq_mid k (by dsimp only [t] at hk_lt; omega)] at hmem
          exact hK_sub (B + 1) hmem)
      (by simp [θ, freeEulerIter, M_init]) (fun _ _ ↦ rfl)
      (fun k _ ↦ by
        have h := hN_a (m₁ + k) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos (m₁ + k))] at h
        exact ⟨(ha_pos (m₁ + k)).le, h.le⟩)
      (fun k _ ↦ by
        rw [← Finset.sum_range_add_sub_sum_range (fun l ↦ a l • ξ l) m₁ k, ← dist_eq_norm]
        exact (hN_c (m₁ + k) (by omega) m₁ (by omega)).le)
      t le_rfl
    rw [hθ_t_eq] at hV_cand; rw [hqm₂_pred_eq]
    exact hK_mono' (Nat.le_succ_of_le (le_max_right (q N₁) q_W))
      (hq_W ⟨hT_mem n₂ (by omega), hV_cand⟩)
  have hq_self := expandingTruncationIndex_succ_eq_self K init f a ξ x₀ hcand_K
  change q (n₂ + 1) = q n₂ at hq_self; rw [← hn₂_add, hqm₂_pred_eq] at hq_self; omega

/-- **Finite resets and limit-set convergence for expanding-truncation stochastic approximation**:
under an increasing compact exhaustion `(K_q)_{q ∈ ℕ}` of `X ⊆ U`, a $C^1$ Lyapunov function `V`
with compact sublevel sets `{x ∈ X | V x ≤ M'}`, strict negativity `fderiv ℝ V x (f x) < 0` on
`X \ Λ` for a closed set `Λ ⊆ X` with `V` bounded above on `Λ` and `interior (V '' Λ) = ∅`,
positive vanishing non-summable step sizes `a_n`, Cauchy cumulative noise partial sums
`∑_{k < n} a_k • ξ_k`, and eventual `X`-membership of candidate updates, the reset index `q_n` is
bounded above by some `q_star` with `Λ ⊆ K q_star`, and `Metric.infDist (x n) Λ → 0` as well as
`Metric.infDist (x n) (Λ ∩ K q_star) → 0`. -/
public theorem expandingTruncation_finite_resets_and_tendsto_infDist
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) (hsub : ∀ M' : ℝ, IsCompact {x ∈ X | V x ≤ M'})
    {Λ : Set E} (hV_neg : ∀ x ∈ X \ Λ, fderiv ℝ V x (f x) < 0)
    {K : ℕ → Set E} (hK_comp : ∀ q, IsCompact (K q)) (hK_sub : ∀ q, K q ⊆ X)
    (hK_mono : ∀ q, K q ⊆ K (q + 1)) (hK_exh : ∀ W ⊆ X, IsCompact W → ∃ q, W ⊆ K q)
    (hΛ_closed : IsClosed Λ) (hΛ_sub : Λ ⊆ X) (hΛ_bdd : ∃ M₀ : ℝ, ∀ x ∈ Λ, V x < M₀)
    (hΛ_empty : interior (V '' Λ) = ∅) {init x₀ : E} (hinit : init ∈ K 0)
    {a : ℕ → ℝ} {ξ : ℕ → E} (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0))
    (ha_not_sum : ¬ Summable a) (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k))
    (h_mem : ∃ T_mem : ℕ, ∀ n ≥ T_mem, expandingTruncationIter K init f a ξ x₀ n +
      a n • (f (expandingTruncationIter K init f a ξ x₀ n) + ξ n) ∈ X) :
    ∃ q_star : ℕ, (∀ n, expandingTruncationIndex K init f a ξ x₀ n ≤ q_star) ∧ Λ ⊆ K q_star ∧
      Tendsto (fun n ↦ Metric.infDist (expandingTruncationIter K init f a ξ x₀ n) Λ)
        atTop (𝓝 0) ∧ Tendsto (fun n ↦ Metric.infDist
          (expandingTruncationIter K init f a ξ x₀ n) (Λ ∩ K q_star)) atTop (𝓝 0) := by
  have hK_mono' : Monotone K := monotone_nat_of_le_succ hK_mono
  have hinit_all : ∀ m : ℕ, init ∈ K (m + 1) := fun m ↦ hK_mono' (Nat.zero_le (m + 1)) hinit
  obtain ⟨B, hB⟩ := expandingTruncationIndex_bddAbove hU hXU hf hV hsub hV_neg
    hK_sub hK_mono' hK_exh hΛ_bdd hinit_all ha_pos ha_lim hξ_cauchy h_mem
  obtain ⟨T_q, _, q_max, hq_le, htail⟩ :=
    expandingTruncation_eventually_const_of_bddAbove K init f a ξ x₀ hinit_all hB
  obtain ⟨M₀, hM₀⟩ := hΛ_bdd; obtain ⟨q_Λ, hq_Λ⟩ := hK_exh Λ hΛ_sub
    ((hsub M₀).of_isClosed_subset hΛ_closed fun y hy ↦ ⟨hΛ_sub hy, (hM₀ y hy).le⟩)
  let q_star : ℕ := max q_max q_Λ
  obtain ⟨htend_inter, htend_Λ⟩ := tendsto_infDist_of_eventually_in_compact
    hU hXU hf hV (hK_comp q_star) (hK_sub q_star) hΛ_closed hV_neg hΛ_empty
    (fun n hn ↦ ⟨hK_mono' (le_max_left q_max q_Λ) (htail n hn).2.1, (htail n hn).2.2⟩)
    (fun n ↦ (ha_pos n).le) ha_lim ha_not_sum hξ_cauchy
  exact ⟨q_star, fun n ↦ (hq_le n).trans (le_max_left q_max q_Λ),
    hq_Λ.trans (hK_mono' (le_max_right q_max q_Λ)), htend_Λ, htend_inter⟩

end ExpandingTruncationConvergence

/-! ### Sharpness counterexample for compact exhaustion on `ℝ` -/

section CompactExhaustionCounterexample

/-- **Compact-exhaustion sharpness counterexample on `ℝ`**: the increasing family of compact sets
`K q = Set.Icc (-1 : ℝ) (-1 / (q + 2)) ∪ Set.Icc 0 (q + 1)` has union `Set.Ici (-1 : ℝ)` and
satisfies every hypothesis of
`ProbabilityTheory.expandingTruncation_finite_resets_and_tendsto_infDist` on `X = Set.Ici (-1 : ℝ)`
except the compact-exhaustion condition (`W = Set.Icc (-1 : ℝ) 0 ⊆ X` is compact yet not
contained in any `K q`), and its reset counter `expandingTruncationIndex` diverges to `+∞`. -/
public theorem exists_unbounded_expandingTruncationIndex_not_compactExhaustion :
    let K : ℕ → Set ℝ := fun q ↦
      Set.Icc (-1 : ℝ) (-1 / ((q : ℝ) + 2)) ∪ Set.Icc 0 ((q : ℝ) + 1)
    (∀ q : ℕ, IsCompact (K q)) ∧ Monotone K ∧ (⋃ q : ℕ, K q) = Set.Ici (-1 : ℝ) ∧
      (∃ W ⊆ Set.Ici (-1 : ℝ), IsCompact W ∧ ∀ q : ℕ, ¬ W ⊆ K q) ∧
      (∀ B : ℕ, ∃ n : ℕ, B < expandingTruncationIndex K (-1 / 2) (fun x ↦ -x)
        (fun n ↦ 1 / ((n : ℝ) + 2)) 0 (-1 / 2) n) := by
  intro K; refine ⟨fun _ ↦ isCompact_Icc.union isCompact_Icc,
    monotone_nat_of_le_succ fun q ↦ Set.union_subset_union (Set.Icc_subset_Icc le_rfl (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith))
      (Set.Icc_subset_Icc le_rfl (by push_cast; linarith)),
    (by ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Icc, Set.mem_Ici, K]
        refine ⟨by rintro ⟨q, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> linarith, fun hx ↦ ?_⟩
        rcases le_or_gt 0 x with hx0 | hx0
        · exact ⟨⌈x⌉₊, Or.inr ⟨hx0, by linarith [Nat.le_ceil x]⟩⟩
        · obtain ⟨q, hq⟩ := exists_nat_one_div_lt (by linarith : 0 < -x)
          refine ⟨q, Or.inl ⟨hx, ?_⟩⟩; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 2)]
          linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 2)).mp
            ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hq.le)]),
    ⟨Set.Icc (-1 : ℝ) 0, fun _ hx ↦ hx.1, isCompact_Icc, fun q hsub ↦ by
      have hpos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
      have hy_mem : -1 / (2 * ((q : ℝ) + 2)) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by
        rw [le_div_iff₀ (by positivity)]; linarith,
        by rw [div_nonpos_iff]; exact Or.inr ⟨by norm_num, by positivity⟩⟩
      rcases hsub hy_mem with ⟨_, hy1⟩ | ⟨hy2, _⟩
      · rw [div_le_div_iff₀ (by positivity) hpos] at hy1; linarith
      · rw [le_div_iff₀ (by positivity)] at hy2; linarith⟩,
    fun B ↦ ?_⟩
  let init : ℝ := -1 / 2; let F : ℝ → ℝ := fun x ↦ -x
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2); let ξ : ℕ → ℝ := fun _ ↦ 0
  let x := expandingTruncationIter K init F a ξ init
  have hx_bounds : ∀ n : ℕ, -1 / 2 ≤ x n ∧ x n < 0 := fun n ↦ by
    induction n with
    | zero => change -1 / 2 ≤ init ∧ init < 0; norm_num [init]
    | succ m ih =>
      have ham_pos : 0 < a m := by dsimp only [a]; positivity
      have ham_le : a m ≤ 1 / 2 := by
        dsimp only [a]; rw [one_div_le_one_div (by positivity) zero_lt_two]; linarith
      dsimp only [x]; by_cases hres : expandingTruncationReset K init F a ξ init m
      · rw [expandingTruncationIter_succ_eq_init_of_reset K init F a ξ init hres]; norm_num [init]
      · rw [expandingTruncationIter_succ_eq_add_of_not_reset K init F a ξ init hres]
        change -1 / 2 ≤ x m + a m • (F (x m) + ξ m) ∧ x m + a m • (F (x m) + ξ m) < 0
        rw [show x m + a m • (F (x m) + ξ m) = (1 - a m) * x m by
          dsimp only [F, ξ]; simp only [add_zero, smul_eq_mul]; ring]
        exact ⟨by linarith [mul_le_mul_of_nonneg_left ih.1 (by linarith : 0 ≤ 1 - a m), ih.1],
          mul_neg_of_pos_of_neg (by linarith) ih.2⟩
  by_contra! hbdd
  obtain ⟨T_q, _, Q, _, htail⟩ := expandingTruncation_eventually_const_of_bddAbove K init F a ξ init
    (fun m ↦ by dsimp only [K, init]; refine Or.inl ⟨by norm_num, ?_⟩
                rw [div_le_div_iff₀ zero_lt_two (by positivity)]; push_cast; linarith) hbdd
  have hx_prod : ∀ k : ℕ, x (T_q + k) = (((T_q : ℝ) + 1) / ((T_q : ℝ) + (k : ℝ) + 1)) * x T_q :=
    fun k ↦ by induction k with
      | zero => simp only [add_zero, CharP.cast_eq_zero]; rw [div_self (by positivity), one_mul]
      | succ m ih =>
        have hrec := (htail (T_q + m) (Nat.le_add_right T_q m)).2.2
        change x (T_q + m + 1) =
          x (T_q + m) + a (T_q + m) • (F (x (T_q + m)) + ξ (T_q + m)) at hrec
        rw [← add_assoc, hrec]; dsimp only [a, F, ξ]; rw [add_zero, smul_eq_mul, ih]; push_cast
        have h1 : (T_q : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (T_q : ℝ) + (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
  let k : ℕ := (T_q + 1) * (Q + 2) + 1; have h1 : x (T_q + k) ≤ -1 / ((Q : ℝ) + 2) := by
    rcases (htail (T_q + k) (Nat.le_add_right T_q k)).2.1 with ⟨_, hle⟩ | ⟨hge, _⟩
    · exact hle
    · linarith [(hx_bounds (T_q + k)).2]
  rw [hx_prod k] at h1; have h2 := mul_le_mul_of_nonneg_left (hx_bounds T_q).1
    (by positivity : 0 ≤ ((T_q : ℝ) + 1) / ((T_q : ℝ) + (k : ℝ) + 1))
  have h3 : -1 / ((Q : ℝ) + 2) < (((T_q : ℝ) + 1) / ((T_q : ℝ) + (k : ℝ) + 1)) * (-1 / 2 : ℝ) := by
    dsimp only [k]; push_cast; have hQ : (0 : ℝ) < (Q : ℝ) + 2 := by positivity
    have hden : (0 : ℝ) < 2 * ((T_q : ℝ) + (((T_q : ℝ) + 1) * ((Q : ℝ) + 2) + 1) + 1) := by
      positivity
    have hrew : (((T_q : ℝ) + 1) / ((T_q : ℝ) + (((T_q : ℝ) + 1) * ((Q : ℝ) + 2) + 1) + 1)) *
        (-1 / 2 : ℝ) = -((T_q : ℝ) + 1) / (2 * ((T_q : ℝ) + (((T_q : ℝ) + 1) * ((Q : ℝ) + 2) +
        1) + 1)) := by field_simp
    rw [hrew, div_lt_div_iff₀ hQ hden]; nlinarith [Nat.cast_nonneg (α := ℝ) T_q,
      Nat.cast_nonneg (α := ℝ) Q]
  linarith

end CompactExhaustionCounterexample

end ProbabilityTheory
