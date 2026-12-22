module

public import PaperLib.Probability.Decision.RobustMDP.Compatibility
public import PaperLib.Probability.Decision.RobustMDP.History

import PaperLib.Optimization.GameTheory.ZeroSum

/-! # Finite-State Robust MDPs: Minimax Strong Duality, Generalized Rectangularity, and VI Bounds

Minimax strong duality, stationary and deterministic policy optimality across history-dependent
policies and adversaries, generalized rectangular weak-SSP and compact inclusion hierarchies,
operator-feasibility characterizations of simultaneous solvability, a posteriori value-iteration
error bounds, and non-degenerate `Fin 3` separation and sharpness witnesses for finite-state
discounted robust Markov decision processes.

## Main declarations

- Collapse & strong duality: `ProbabilityTheory.sSup_histPolicySet_sInf_eq_of_minimax_eq`,
  `ProbabilityTheory.sSup_histPolicySet_sInf_eq_of_strong_duality`,
  `ProbabilityTheory.sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible`,
  `ProbabilityTheory.sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isStronglySDPCompatible`,
  `ProbabilityTheory.sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible`,
  `ProbabilityTheory.sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isStronglySDPCompatible`,
  `ProbabilityTheory.exists_stationaryPolicy_optimal_of_isWeaklySDPCompatible`,
  `ProbabilityTheory.exists_detStationaryPolicy_optimal_of_isWeaklySADPCompatible`.
- Generalized rectangularity & inclusions: `ProbabilityTheory.IsGeneralizedRectangular.hasWeakSSSP`,
  `ProbabilityTheory.IsGeneralizedRRectangular.hasWeakSASSP`,
  `ProbabilityTheory.IsRRectangular.isGeneralizedRRectangular`,
  `ProbabilityTheory.IsSARectangular.isRRectangular`,
  `ProbabilityTheory.IsSRectangular.isGeneralizedRectangular`,
  `ProbabilityTheory.IsSPlusRRectangular.isGeneralizedRectangular`.
- Operator feasibility, VI bounds & `Fin 3` witnesses:
  `ProbabilityTheory.hasStrongSSSP_iff_forall_rmdpSBellmanOp_mem_range`,
  `ProbabilityTheory.hasStrongSASSP_iff_forall_rmdpSABellmanOp_mem_range`,
  `ProbabilityTheory.hasWeakSSSP_iff_forall_rmdpSBellmanOp_mem_range`,
  `ProbabilityTheory.hasWeakSASSP_iff_forall_rmdpSABellmanOp_mem_range`,
  `ContractingWith.dist_iterate_succ_fixedPoint_le`,
  `ProbabilityTheory.exists_isSPlusRRectangular_not_isSRectangular_not_isRRectangular_fin_three`,
  `ProbabilityTheory.exists_isGeneralizedRectangular_not_isSPlusRRectangular_fin_three`,
  `ProbabilityTheory.exists_strong_duality_gap_without_hasWeakSSSP_fin_three`.

## References

* Julien Grand-Clément, Nian Si, Shengbo Wang, *Dynamic Programming-Compatible Uncertainty Sets
  in Robust Markov Decision Processes*, arXiv:2411.08435 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators NNReal
open Finset

namespace ContractingWith
/-- A posteriori value-iteration error bound on any nonempty complete metric space:
`dist (F^[t + 1] x₀) x_* ≤ (K / (1 - K)) * dist (F^[t + 1] x₀) (F^[t] x₀)`. -/
theorem dist_iterate_succ_fixedPoint_le {α : Type*} [MetricSpace α] [Nonempty α] [CompleteSpace α]
    {K : ℝ≥0} {F : α → α} (hf : ContractingWith K F) (x₀ : α) (t : ℕ) :
    dist (F^[t + 1] x₀) (fixedPoint F hf) ≤
      ((K : ℝ) / (1 - (K : ℝ))) * dist (F^[t + 1] x₀) (F^[t] x₀) := by
  calc dist (F^[t + 1] x₀) (fixedPoint F hf)
      ≤ dist (F^[t + 1] x₀) (F^[t + 2] x₀) / (1 - (K : ℝ)) :=
        hf.aposteriori_dist_iterate_fixedPoint_le x₀ (t + 1)
    _ ≤ ((K : ℝ) * dist (F^[t] x₀) (F^[t + 1] x₀)) / (1 - (K : ℝ)) := by
        gcongr
        · exact hf.one_sub_K_pos.le
        · simpa only [Function.iterate_succ_apply'] using hf.dist_le_mul (F^[t] x₀) (F^[t + 1] x₀)
    _ = ((K : ℝ) / (1 - (K : ℝ))) * dist (F^[t + 1] x₀) (F^[t] x₀) := by
        rw [dist_comm (F^[t] x₀), mul_div_right_comm]
end ContractingWith

namespace ProbabilityTheory

/-! ### 1. Minimax Equality Implies History-Dependent Policy Collapse -/

section MinimaxCollapse
variable {S A : Type*} [Fintype S] [Fintype A]
private lemma bddAbove_image_sInf_stationary_on_hist {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) := by
  obtain ⟨P₀, hP₀⟩ := hPs_ne; refine ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  have hbd : BddBelow ((fun P ↦
      ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps) :=
    ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨P, hP, h⟩ ↦ h ▸ (abs_le.mp
      (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ)
        (fun _ _ ↦ hPs P hP) μ)).1⟩
  exact (csInf_le hbd ⟨P₀, hP₀, rfl⟩).trans (abs_le.mp
    (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ)
      (fun _ _ ↦ hPs P₀ hP₀) μ)).2
private lemma bddBelow_image_sum_mul_rmdpNominalOptValue [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddBelow ((fun P ↦ ∑ s, μ s * rmdpNominalOptValue r γ P s) '' Ps) := by
  refine ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), ?_⟩; rintro _ ⟨P, hP, rfl⟩
  exact (abs_le.mp <| (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (rmdpNominalOptValue r γ P) s).trans
        (norm_rmdpNominalOptValue_le r (hPs P hP) hγ₀ hγ₁)) (abs_nonneg _))).1
/-- Coincidence of minimax upper values against stationary kernels across `Π_H` and `Π_S`. -/
theorem sInf_sSup_histPolicySet_stationary_eq_sInf_sSup_stationaryPolicySet [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' histPolicySet S A)) ''
      Ps) = sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
        stationaryPolicySet S A)) '' Ps) :=
  congr_arg sInf (Set.EqOn.image_eq fun P hP ↦ by
    rw [sSup_histPolicySet_stationary_eq_sum_mul_rmdpNominalOptValue r hγ₀ hγ₁ (hPs P hP) hμ,
      sSup_stationaryPolicySet_eq_sum_mul_rmdpNominalOptValue r hγ₀ hγ₁ (hPs P hP) hμ])
/-- Without convexity or compactness of `Ps`, stationary minimax equality for `μ` collapses the
history-dependent max--min and minimax values against `Ps`. -/
theorem sSup_histPolicySet_sInf_eq_of_minimax_eq [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hMinimax : sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) = sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpNominalValue r γ π P s) '' stationaryPolicySet S A)) '' Ps)) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) = sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) '' stationaryPolicySet S A) ∧
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) = sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' histPolicySet S A)) ''
      Ps) := by
  have hlo : sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
      stationaryPolicySet S A) ≤ sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) := by
    refine csSup_le_csSup (bddAbove_image_sInf_stationary_on_hist hPs_ne hPs r hγ₀ hγ₁ μ)
      ((nonempty_stationaryPolicySet S A).image _) ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact ⟨stationaryHistPolicy π, mem_histPolicySet_iff.mpr
      (isHistPolicy_stationaryHistPolicy (mem_stationaryPolicySet_iff.mp hπ)),
      by simp_rw [rmdpHistValue_stationary]⟩
  have hup : sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) ≤ sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' histPolicySet S A)) ''
      Ps) := by
    refine csSup_le ((nonempty_histPolicySet S A).image _) ?_
    rintro _ ⟨π, hπ, rfl⟩; refine le_csInf (hPs_ne.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    have hbd : BddBelow ((fun Q ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary Q) s) '' Ps) :=
      ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨Q, hQ, h⟩ ↦ h ▸ (abs_le.mp
        (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ)
          (fun _ _ ↦ hPs Q hQ) μ)).1⟩
    exact (csInf_le hbd ⟨P, hP, rfl⟩).trans
      (le_csSup (bddAbove_image_sum_mul_rmdpHistValue_policy r hγ₀ hγ₁ (hPs P hP) μ) ⟨π, hπ, rfl⟩)
  have hmin_eq :=
    sInf_sSup_histPolicySet_stationary_eq_sInf_sSup_stationaryPolicySet hPs r hγ₀ hγ₁ hμ.nonneg
  have heq1 := le_antisymm (hup.trans (hmin_eq.trans hMinimax.symm).le) hlo
  exact ⟨heq1, heq1.trans (hMinimax.trans hmin_eq.symm)⟩
/-- Specialization of `sSup_histPolicySet_sInf_eq_of_minimax_eq` at `rmdpSOptValue`. -/
theorem sSup_histPolicySet_sInf_eq_of_strong_duality [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hMaximin : sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s)
    (hMinimax : sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
        stationaryPolicySet S A)) '' Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' histPolicySet S A)) ''
      Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s := by
  obtain ⟨h1, h2⟩ := sSup_histPolicySet_sInf_eq_of_minimax_eq hPs_ne hPs r hγ₀ hγ₁ hμ
    (hMaximin.trans hMinimax.symm)
  exact ⟨h1.trans hMaximin, h2.symm.trans (h1.trans hMaximin)⟩
end MinimaxCollapse

/-! ### 2. Minimax Strong Duality and Optimal Policies under DP-Compatibility -/

section MinimaxStrongDuality
variable {S A : Type*} [Fintype S] [Fintype A]
private lemma exists_eq_rmdpSBellmanOp_of_hasWeakSSSP {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasWeakSSSP Ps)
    (r₀ : S → A → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    ∃ Phat ∈ Ps, rmdpNominalBellmanOp (stateActionReward r₀) γ π Phat v =
      rmdpSBellmanOp Ps (stateActionReward r₀) γ π v := by
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS; obtain ⟨Phat, hPhat_i⟩ := hSSP π (fun s' ↦ γ * v s') hπ
    have hPhat : Phat ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s₀)).1
    refine ⟨Phat, hPhat, funext fun s ↦ le_antisymm ?_
      (rmdpSBellmanOp_le_nominal hPs (stateActionReward r₀) γ π v hPhat s)⟩
    have hs := mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s)
    have hfac : ∀ Q ∈ Ps, rmdpNominalBellmanOp (stateActionReward r₀) γ π Q v s =
        (∑ a, π s a * r₀ s a) + ∑ a, π s a * ∑ s', Q s a s' * (γ * v s') := fun Q hQ ↦ by
      rw [rmdpNominalBellmanOp_stateActionReward (hPs Q hQ)]
      simp only [mul_add, sum_add_distrib]; congr 1
      exact sum_congr rfl fun a _ ↦ congr_arg (π s a * ·)
        (by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring)
    rw [rmdpSBellmanOp_apply]; refine le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
    dsimp only; rw [hfac Phat hPhat, hfac Q hQ]; exact add_le_add le_rfl (hs.2 Q hQ)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne; exact ⟨P₀, hP₀, Subsingleton.elim _ _⟩
private lemma exists_eq_rmdpSBellmanOp_of_hasStrongSSSP {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasStrongSSSP Ps)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) :
    ∃ Phat ∈ Ps, rmdpNominalBellmanOp r γ π Phat v = rmdpSBellmanOp Ps r γ π v := by
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s a s' ↦ π s a * (r s a s' + γ * v s'))
    have hPhat : Phat ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s₀)).1
    refine ⟨Phat, hPhat, funext fun s ↦ le_antisymm ?_
      (rmdpSBellmanOp_le_nominal hPs r γ π v hPhat s)⟩
    have hs := mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s)
    have hsum : ∀ Q : S → A → S → ℝ, ∑ a, ∑ s', Q s a s' * (π s a * (r s a s' + γ * v s')) =
        rmdpNominalBellmanOp r γ π Q v s := fun Q ↦ by
      rw [rmdpNominalBellmanOp_apply]
      exact sum_congr rfl fun a _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    rw [rmdpSBellmanOp_apply]; refine le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
    dsimp only; rw [← hsum Phat, ← hsum Q]; exact hs.2 Q hQ
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne; exact ⟨P₀, hP₀, Subsingleton.elim _ _⟩
private lemma exists_rmdpNominalOptValue_le_rmdpSOptValue_of_op_attain
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAttain : ∀ π, IsStationaryPolicy π →
      ∃ Phat ∈ Ps, rmdpNominalBellmanOp r γ π Phat (rmdpSOptValue Ps r γ) =
        rmdpSBellmanOp Ps r γ π (rmdpSOptValue Ps r γ)) :
    ∃ Pstar ∈ Ps, rmdpNominalOptValue r γ Pstar ≤ rmdpSOptValue Ps r γ := by
  classical
  let ustar : S → ℝ := rmdpSOptValue Ps r γ
  let W : S → A → S → ℝ := fun s a s' ↦ r s a s' + γ * ustar s' - ustar s
  let Φ : (S → A → S → ℝ) → (S × A → ℝ) → ℝ :=
    fun P α ↦ ∑ p : S × A, α p * ∑ s', P p.1 p.2 s' * W p.1 p.2 s'
  have hcont : ContinuousOn (Function.uncurry Φ) (Ps ×ˢ probDistSet (S × A)) :=
    (by simp only [Φ]; fun_prop :
      Continuous (fun q : (S → A → S → ℝ) × (S × A → ℝ) ↦ Φ q.1 q.2)).continuousOn
  have hqconv : ∀ α ∈ probDistSet (S × A), QuasiconvexOn ℝ Ps (fun P ↦ Φ P α) := fun α _ ↦ by
    let L : (S → A → S → ℝ) →ₗ[ℝ] ℝ :=
      { toFun P := Φ P α
        map_add' P Q := by simp only [Φ, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
        map_smul' c P := by
          simp only [Φ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun p _ ↦ sum_congr rfl fun s' _ ↦ by ring }
    exact (L.convexOn hconv).quasiconvexOn
  have hqconc : ∀ P ∈ Ps, QuasiconcaveOn ℝ (probDistSet (S × A)) (fun α ↦ Φ P α) := fun P _ ↦ by
    let L : (S × A → ℝ) →ₗ[ℝ] ℝ :=
      { toFun α := Φ P α
        map_add' α β := by simp only [Φ, Pi.add_apply, add_mul, sum_add_distrib]
        map_smul' c α := by
          dsimp only [Φ]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_sum]; exact sum_congr rfl fun p _ ↦ mul_assoc c _ _ }
    exact (L.concaveOn (convex_probDistSet (S × A))).quasiconcaveOn
  obtain ⟨Pstar, hPstar, αstar, hαstar, hsaddle⟩ :=
    GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn hPs_ne hc
      (nonempty_probDistSet (S × A)) (isCompact_probDistSet (S × A)) hcont hqconv hqconc
  have hα_dist : IsProbDist αstar := mem_probDistSet_iff.mp hαstar
  let lam : S → ℝ := fun s ↦ ∑ a : A, αstar (s, a)
  let πα : S → A → ℝ :=
    fun s a ↦ if lam s = 0 then uniformStationaryPolicy s a else αstar (s, a) / lam s
  have hπα : IsStationaryPolicy πα := by
    rw [isStationaryPolicy_iff]; intro s; by_cases hls : lam s = 0
    · simp only [πα, hls, ↓reduceIte]; exact isStationaryPolicy_uniformStationaryPolicy S A s
    · have hls_pos : 0 < lam s := lt_of_le_of_ne
        (sum_nonneg fun a _ ↦ hα_dist.nonneg (s, a)) (Ne.symm hls)
      rw [isProbDist_iff]; refine ⟨fun a ↦ ?_, ?_⟩
      · simp only [πα, hls, ↓reduceIte]; exact div_nonneg (hα_dist.nonneg (s, a)) hls_pos.le
      · simp only [πα, hls, ↓reduceIte, ← sum_div]; exact div_self hls
  have hdecomp : ∀ (s : S) (a : A), αstar (s, a) = lam s * πα s a := fun s a ↦ by
    by_cases hls : lam s = 0
    · have ha0 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ hα_dist.nonneg (s, b)).mp hls a (mem_univ a)
      simp [hls, ha0]
    · simp [πα, hls, mul_div_cancel₀ _ hls]
  obtain ⟨Phat, hPhat, hPhat_eq⟩ := hAttain πα hπα
  have hΦ_nonpos : Φ Phat αstar ≤ 0 := by
    have hrewrite : Φ Phat αstar =
        ∑ s, lam s * (rmdpNominalBellmanOp r γ πα Phat ustar s - ustar s) := by
      dsimp only [Φ]; rw [Fintype.sum_prod_type]; refine sum_congr rfl fun s _ ↦ ?_
      have hrow : ∀ a, αstar (s, a) * ∑ s', Phat s a s' * W s a s' =
          lam s * (πα s a * ∑ s', Phat s a s' * (r s a s' + γ * ustar s') -
            πα s a * ustar s) := fun a ↦ by
        rw [hdecomp s a]
        have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs Phat hPhat) s a
        have hsumW : ∑ s', Phat s a s' * W s a s' =
            (∑ s', Phat s a s' * (r s a s' + γ * ustar s')) - ustar s := by
          simp only [W, mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_eq_one, one_mul]
        rw [hsumW]; ring
      simp_rw [hrow, ← mul_sum, sum_sub_distrib, ← sum_mul, hπα.sum_eq_one s, one_mul,
        rmdpNominalBellmanOp_apply]
    rw [hrewrite, hPhat_eq]
    refine sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (sum_nonneg fun a _ ↦ hα_dist.nonneg (s, a)) (sub_nonpos.mpr ?_)
    exact (rmdpSBellmanOp_le_rmdpSOptBellmanOp hPs_ne hPs r γ hπα ustar s).trans_eq
      (congr_fun (rmdpSOptBellmanOp_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁) s)
  have hPstar_op : rmdpNominalOptBellmanOp r γ Pstar ustar ≤ ustar := by
    rw [rmdpNominalOptBellmanOp_le_iff]; intro s a
    let δsa : S × A → ℝ := fun p ↦ if p = (s, a) then 1 else 0
    have hle := (hsaddle Phat hPhat δsa
      (mem_probDistSet_iff.mpr (isProbDist_ite_eq (s, a)))).trans hΦ_nonpos
    have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs Pstar hPstar) s a
    have hΦ_δ : Φ Pstar δsa = (∑ s', Pstar s a s' * (r s a s' + γ * ustar s')) - ustar s := by
      simp only [Φ, δsa, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, W,
        mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_eq_one]
    linarith
  obtain ⟨d, hd⟩ := exists_det_rmdpNominalValue_eq_rmdpNominalOptValue r (hPs Pstar hPstar)
    hγ₀ hγ₁
  exact ⟨Pstar, hPstar, hd ▸ rmdpNominalValue_le_of_op_le r
    (isStationaryPolicy_detStationaryPolicy d) (hPs Pstar hPstar) hγ₀ hγ₁
    ((rmdpNominalBellmanOp_le_rmdpNominalOptBellmanOp r γ
      (isStationaryPolicy_detStationaryPolicy d) Pstar ustar).trans hPstar_op)⟩
/-- Pointwise kernel domination `v^*_{Pstar} ≤ u^*` under weak `s`-DP-compatibility,
compactness, and convexity. -/
theorem exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isWeaklySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ Pstar ∈ Ps, rmdpNominalOptValue (stateActionReward r₀) γ Pstar ≤
      rmdpSOptValue Ps (stateActionReward r₀) γ := by
  have hSSP : HasWeakSSSP Ps :=
    ((tfae_isWeaklySDPCompatible hPs_ne hc hPs) _ (by simp) _ (by simp)).mp hCompat
  exact exists_rmdpNominalOptValue_le_rmdpSOptValue_of_op_attain hPs_ne hc hconv hPs
    (stateActionReward r₀) hγ₀ hγ₁ fun _ hπ ↦
      exists_eq_rmdpSBellmanOp_of_hasWeakSSSP hPs_ne hPs hSSP r₀ γ hπ _
/-- Pointwise kernel domination `v^*_{Pstar} ≤ u^*` under strong `s`-DP-compatibility,
compactness, and convexity. -/
theorem exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isStronglySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySDPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ Pstar ∈ Ps, rmdpNominalOptValue r γ Pstar ≤ rmdpSOptValue Ps r γ := by
  have hSSP : HasStrongSSSP Ps :=
    ((tfae_isStronglySDPCompatible hPs_ne hc hPs) _ (by simp) _ (by simp)).mp hCompat
  exact exists_rmdpNominalOptValue_le_rmdpSOptValue_of_op_attain hPs_ne hc hconv hPs r hγ₀ hγ₁
    fun π _ ↦ exists_eq_rmdpSBellmanOp_of_hasStrongSSSP hPs_ne hPs hSSP r γ π _
private lemma sInf_sSup_stationary_eq_of_dom [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s)
    (hDom : ∃ Pstar ∈ Ps, rmdpNominalOptValue r γ Pstar ≤ rmdpSOptValue Ps r γ) :
    sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) '' stationaryPolicySet S A) := by
  obtain ⟨Pstar, hPstar, hle⟩ := hDom
  have hmaximin := sSup_sInf_eq_sum_mul_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁ hμ.nonneg hEval
  have himg : (fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps = (fun P ↦ ∑ s, μ s * rmdpNominalOptValue r γ P s) '' Ps :=
    Set.EqOn.image_eq fun P hP ↦
      sSup_stationaryPolicySet_eq_sum_mul_rmdpNominalOptValue r hγ₀ hγ₁ (hPs P hP) hμ.nonneg
  have hminimax_le : sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps) ≤ ∑ s, μ s * rmdpSOptValue Ps r γ s := by
    rw [himg]; exact (csInf_le (bddBelow_image_sum_mul_rmdpNominalOptValue hPs r hγ₀ hγ₁ μ)
      ⟨Pstar, hPstar, rfl⟩).trans
      (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle s) (hμ.nonneg s))
  have hmaximin_le : sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      Ps)) '' stationaryPolicySet S A) ≤ sInf ((fun P ↦ sSup ((fun π ↦
      ∑ s, μ s * rmdpNominalValue r γ π P s) '' stationaryPolicySet S A)) '' Ps) := by
    refine csSup_le ((nonempty_stationaryPolicySet S A).image _) ?_
    rintro _ ⟨π, hπ, rfl⟩; refine le_csInf (hPs_ne.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    have hπs := mem_stationaryPolicySet_iff.mp hπ
    exact (csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs r hπs hγ₀ hγ₁ μ)
      ⟨P, hP, rfl⟩).trans ((sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (rmdpNominalValue_le_rmdpNominalOptValue r hπs (hPs P hP) hγ₀ hγ₁ s)
        (hμ.nonneg s)).trans_eq
        (sSup_stationaryPolicySet_eq_sum_mul_rmdpNominalOptValue r hγ₀ hγ₁ (hPs P hP)
          hμ.nonneg).symm)
  have heq := le_antisymm hminimax_le (hmaximin ▸ hmaximin_le)
  exact ⟨heq, heq.trans hmaximin.symm⟩
/-- Stationary minimax strong duality under weak `s`-DP-compatibility, compactness, and
convexity. -/
theorem sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ sSup ((fun π ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
    sInf ((fun P ↦ sSup ((fun π ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
      stationaryPolicySet S A) :=
  sInf_sSup_stationary_eq_of_dom hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hμ
    (fun π hπ ↦ hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hc hconv hPs
      hCompat r₀ hγ₀ hγ₁)
/-- Stationary minimax strong duality under strong `s`-DP-compatibility, compactness, and
convexity. -/
theorem sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isStronglySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySDPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
      stationaryPolicySet S A)) '' Ps) = sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) '' stationaryPolicySet S A) :=
  sInf_sSup_stationary_eq_of_dom hPs_ne hPs r hγ₀ hγ₁ hμ
    (fun π hπ ↦ hCompat π r γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isStronglySDPCompatible hPs_ne hc hconv hPs
      hCompat r hγ₀ hγ₁)
private lemma sSup_hist_collapse_of_dom [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s)
    (hDom : ∃ Pstar ∈ Ps, rmdpNominalOptValue r γ Pstar ≤ rmdpSOptValue Ps r γ) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
      stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
      histAdversarySet Ps)) '' stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
      histAdversarySet Ps)) '' histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s := by
  obtain ⟨hMinimax, hEq⟩ := sInf_sSup_stationary_eq_of_dom hPs_ne hPs r hγ₀ hγ₁ hμ hEval hDom
  obtain ⟨hTop, _⟩ := sSup_histPolicySet_sInf_eq_of_strong_duality hPs_ne hPs r hγ₀ hγ₁ hμ
    (hEq.symm.trans hMinimax) hMinimax
  exact sSup_hist_collapse_of_le_sOptValue hPs_ne hPs r hγ₀ hγ₁ hμ hEval hTop.le
/-- Four-way max--min collapse across `(Π_S, Π_H)` and `(Ps, P_H)` under weak `s`-DP-compatibility,
compactness, and convexity. -/
theorem sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
      stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy π) P s) ''
      histAdversarySet Ps)) '' stationaryPolicySet S A) =
      ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
      histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
      Ps)) '' histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s :=
  sSup_hist_collapse_of_dom hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hμ
    (fun π hπ ↦ hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hc hconv hPs
      hCompat r₀ hγ₀ hγ₁)
/-- Four-way max--min collapse across `(Π_S, Π_H)` and `(Ps, P_H)` under strong
`s`-DP-compatibility, compactness, and convexity. -/
theorem sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isStronglySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySDPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
      stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
      histAdversarySet Ps)) '' stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
      histAdversarySet Ps)) '' histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
    sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s :=
  sSup_hist_collapse_of_dom hPs_ne hPs r hγ₀ hγ₁ hμ
    (fun π hπ ↦ hCompat π r γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isStronglySDPCompatible hPs_ne hc hconv hPs
      hCompat r hγ₀ hγ₁)
private lemma policy_optimal_forall_probDist [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {πstar : S → A → ℝ} (hπstar : IsStationaryPolicy πstar)
    (hval : rmdpSValue Ps r γ πstar = rmdpSOptValue Ps r γ)
    (hEval : ∀ π μ, IsStationaryPolicy π → IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s)
    (hDom : ∃ Pstar ∈ Ps, rmdpNominalOptValue r γ Pstar ≤ rmdpSOptValue Ps r γ) :
    ∀ μ : S → ℝ, IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy πstar) P s) ''
        histAdversarySet Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
      sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy πstar) P s) ''
        histAdversarySet Ps) = sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π P s) '' histAdversarySet Ps)) '' histPolicySet S A) ∧
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ πstar P s) '' Ps) =
        sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
          histPolicySet S A) := fun μ hμ ↦ by
  have hcol := sSup_hist_collapse_of_dom hPs_ne hPs r hγ₀ hγ₁ hμ (fun π hπ ↦ hEval π μ hπ hμ) hDom
  have hstat : sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ πstar P s) '' Ps) =
      ∑ s, μ s * rmdpSOptValue Ps r γ s := by rw [hEval πstar μ hπstar hμ, hval]
  have hhist : sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy πstar) P s) ''
      histAdversarySet Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s := by
    rw [sInf_histAdversarySet_eq_sum_mul_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπstar hμ
      (hEval πstar μ hπstar hμ), hval]
  exact ⟨hhist, hhist.trans hcol.2.2.1.symm, hstat.trans hcol.2.2.2.symm⟩
/-- Existence of a `μ`-independent optimal stationary policy across `Π_H` and `P_H` under weak
`s`-DP-compatibility, compactness, and convexity. -/
theorem exists_stationaryPolicy_optimal_of_isWeaklySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ πstar ∈ stationaryPolicySet S A,
      rmdpSValue Ps (stateActionReward r₀) γ πstar = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy πstar) P s) ''
          histAdversarySet Ps) = ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy πstar) P s) ''
          histAdversarySet Ps) = sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
          histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) := by
  obtain ⟨πstar, hπstar, _, hval, _⟩ :=
    exists_stationary_rmdpSValue_eq_rmdpSOptValue hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁
  exact ⟨πstar, mem_stationaryPolicySet_iff.mpr hπstar, hval,
    policy_optimal_forall_probDist hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hπstar hval
      (fun π μ hπ hμ ↦ hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ)
      (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hc hconv hPs
        hCompat r₀ hγ₀ hγ₁)⟩
/-- Existence of a `μ`-independent optimal stationary policy across `Π_H` and `P_H` under strong
`s`-DP-compatibility, compactness, and convexity. -/
theorem exists_stationaryPolicy_optimal_of_isStronglySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySDPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ πstar ∈ stationaryPolicySet S A,
      rmdpSValue Ps r γ πstar = rmdpSOptValue Ps r γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy πstar) P s) ''
          histAdversarySet Ps) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy πstar) P s) ''
          histAdversarySet Ps) = sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue r γ π P s) '' histAdversarySet Ps)) '' histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ πstar P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) := by
  obtain ⟨πstar, hπstar, _, hval, _⟩ :=
    exists_stationary_rmdpSValue_eq_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁
  exact ⟨πstar, mem_stationaryPolicySet_iff.mpr hπstar, hval,
    policy_optimal_forall_probDist hPs_ne hPs r hγ₀ hγ₁ hπstar hval
      (fun π μ hπ hμ ↦ hCompat π r γ μ hπ hγ₀ hγ₁ hμ)
      (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isStronglySDPCompatible hPs_ne hc hconv hPs
        hCompat r hγ₀ hγ₁)⟩
private lemma rmdpSAOptValue_eq_rmdpSOptValue_of_eq [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    {r : S → A → S → ℝ} {γ : ℝ} (heq : ∀ π, rmdpSAValue Ps r γ π = rmdpSValue Ps r γ π) :
    rmdpSAOptValue Ps r γ = rmdpSOptValue Ps r γ := by
  classical
  by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1
  · obtain ⟨hPs_ne, hPs, hγ₀, hγ₁⟩ := h; ext s
    let μ : S → ℝ := fun s' ↦ if s' = s then 1 else 0
    have hμ : ∀ s', 0 ≤ μ s' := fun s' ↦ by simp only [μ]; split_ifs <;> norm_num
    have hsum : ∀ f : S → ℝ, ∑ s', μ s' * f s' = f s := fun f ↦ by simp [μ]
    rw [← hsum (rmdpSAOptValue Ps r γ), ← hsum (rmdpSOptValue Ps r γ),
      sum_mul_rmdpSAOptValue_eq_sSup hPs_ne hPs r hγ₀ hγ₁ hμ,
      sum_mul_rmdpSOptValue_eq_sSup hPs_ne hPs r hγ₀ hγ₁ hμ]
    exact congr_arg sSup (Set.EqOn.image_eq fun π _ ↦ by simp_rw [heq π])
  · rw [rmdpSAOptValue_of_not Ps r γ h, rmdpSOptValue_of_not Ps r γ h]
/-- Under weak `(s, a)`-DP-compatibility, `rmdpSAOptValue = rmdpSOptValue` on state-action
rewards. -/
theorem rmdpSAOptValue_eq_rmdpSOptValue_of_isWeaklySADPCompatible [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsWeaklySADPCompatible Ps)
    {r : S → A → S → ℝ} (hr : IsStateActionReward r) (γ : ℝ) :
    rmdpSAOptValue Ps r γ = rmdpSOptValue Ps r γ :=
  rmdpSAOptValue_eq_rmdpSOptValue_of_eq
    (rmdpSAValue_eq_rmdpSValue_of_isWeaklySADPCompatible hCompat hr γ)
/-- Under strong `(s, a)`-DP-compatibility, `rmdpSAOptValue = rmdpSOptValue` identically. -/
theorem rmdpSAOptValue_eq_rmdpSOptValue_of_isStronglySADPCompatible [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsStronglySADPCompatible Ps)
    (r : S → A → S → ℝ) (γ : ℝ) : rmdpSAOptValue Ps r γ = rmdpSOptValue Ps r γ :=
  rmdpSAOptValue_eq_rmdpSOptValue_of_eq
    (rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible hCompat r γ)
/-- Under weak `(s, a)`-DP-compatibility, compactness, and convexity, `rmdpSAOptValue =
rmdpSOptValue` and a `μ`-independent deterministic rule is optimal across `Π_H` and `P_H`. -/
theorem exists_detStationaryPolicy_optimal_of_isWeaklySADPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySADPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpSAOptValue Ps (stateActionReward r₀) γ = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
    ∃ dstar : S → A,
      rmdpSValue Ps (stateActionReward r₀) γ (detStationaryPolicy dstar) =
        rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
            histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpNominalValue (stateActionReward r₀) γ (detStationaryPolicy dstar) P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) := by
  have hopt_eq := rmdpSAOptValue_eq_rmdpSOptValue_of_isWeaklySADPCompatible hCompat
    (isStateActionReward_stateActionReward r₀) γ
  obtain ⟨dstar, _, hdval, _⟩ :=
    exists_det_rmdpSAValue_eq_rmdpSAOptValue hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁
  have hd_sval := (rmdpSValue_detStationaryPolicy_eq_rmdpSAValue Ps (stateActionReward r₀) γ
    dstar).trans (hdval.trans hopt_eq)
  have hCompatS := hCompat.isWeaklySDPCompatible
  exact ⟨hopt_eq, dstar, hd_sval, policy_optimal_forall_probDist hPs_ne hPs
    (stateActionReward r₀) hγ₀ hγ₁ (isStationaryPolicy_detStationaryPolicy dstar) hd_sval
    (fun π μ hπ hμ ↦ hCompatS π r₀ γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hc hconv hPs
      hCompatS r₀ hγ₀ hγ₁)⟩
/-- Under strong `(s, a)`-DP-compatibility, compactness, and convexity, `rmdpSAOptValue =
rmdpSOptValue` and a `μ`-independent deterministic rule is optimal across `Π_H` and `P_H`. -/
theorem exists_detStationaryPolicy_optimal_of_isStronglySADPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySADPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpSAOptValue Ps r γ = rmdpSOptValue Ps r γ ∧
    ∃ dstar : S → A, rmdpSValue Ps r γ (detStationaryPolicy dstar) = rmdpSOptValue Ps r γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
            histAdversarySet Ps)) '' histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpNominalValue r γ (detStationaryPolicy dstar) P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) := by
  have hopt_eq := rmdpSAOptValue_eq_rmdpSOptValue_of_isStronglySADPCompatible hCompat r γ
  obtain ⟨dstar, _, hdval, _⟩ := exists_det_rmdpSAValue_eq_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁
  have hd_sval := (rmdpSValue_detStationaryPolicy_eq_rmdpSAValue Ps r γ dstar).trans
    (hdval.trans hopt_eq)
  have hCompatS := hCompat.isStronglySDPCompatible
  exact ⟨hopt_eq, dstar, hd_sval, policy_optimal_forall_probDist hPs_ne hPs r hγ₀ hγ₁
    (isStationaryPolicy_detStationaryPolicy dstar) hd_sval
    (fun π μ hπ hμ ↦ hCompatS π r γ μ hπ hγ₀ hγ₁ hμ)
    (exists_rmdpNominalOptValue_le_rmdpSOptValue_of_isStronglySDPCompatible hPs_ne hc hconv hPs
      hCompatS r hγ₀ hγ₁)⟩
end MinimaxStrongDuality

/-! ### 3. Generalized Rectangularity, Weak SSP, and Compact Inclusion Hierarchy -/

section GeneralizedRectangularity
variable {S A : Type*}
/-- Every nonempty generalized rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem IsGeneralizedRectangular.hasWeakSSSP [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRectangular Ps) :
    HasWeakSSSP Ps := by
  obtain ⟨r, _, W, U, hW, hU, rfl⟩ := hrec; obtain ⟨_, w₀, hw₀, u₀, hu₀, _⟩ := hPs_ne
  intro π V hπ
  have hexW : ∀ i : Fin r, ∃ wi ∈ W i, ∀ q ∈ W i, ∑ s', wi s' * V s' ≤ ∑ s', q s' * V s' :=
    fun i ↦ (hW i).2.exists_isMinOn ⟨w₀ i, hw₀ i trivial⟩
      (by fun_prop : Continuous (fun q : S → ℝ ↦ ∑ s', q s' * V s')).continuousOn
  let wstar : Fin r → S → ℝ := fun i ↦ (hexW i).choose
  let c : Fin r → ℝ := fun i ↦ ∑ s', wstar i s' * V s'
  have hexU : ∀ s : S, ∃ us ∈ U s, ∀ v ∈ U s,
      ∑ a, π s a * ∑ i, us a i * c i ≤ ∑ a, π s a * ∑ i, v a i * c i := fun s ↦
    (hU s).2.exists_isMinOn ⟨u₀ s, hu₀ s trivial⟩
      (by fun_prop :
        Continuous (fun v : A → Fin r → ℝ ↦ ∑ a, π s a * ∑ i, v a i * c i)).continuousOn
  let ustar : S → A → Fin r → ℝ := fun s ↦ (hexU s).choose
  let Pstar : S → A → S → ℝ := fun s a s' ↦ ∑ i, ustar s a i * wstar i s'
  have hPstar : Pstar ∈ genRectSet r W U := mem_genRectSet_iff.mpr
    ⟨wstar, fun i _ ↦ (hexW i).choose_spec.1, ustar, fun s _ ↦ (hexU s).choose_spec.1,
      fun _ _ _ ↦ rfl⟩
  refine ⟨Pstar, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPstar, fun Q hQ ↦ ?_⟩⟩
  obtain ⟨w, hw, u, hu, hQeq⟩ := mem_genRectSet_iff.mp hQ
  have hcalc : ∀ (u' : A → Fin r → ℝ) (w' : Fin r → S → ℝ),
      ∑ a, π s a * ∑ s', (∑ i, u' a i * w' i s') * V s' =
        ∑ a, π s a * ∑ i, u' a i * ∑ s', w' i s' * V s' := fun u' w' ↦
    sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) <| by
      simp_rw [sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
  calc ∑ a, π s a * ∑ s', Pstar s a s' * V s'
      = ∑ a, π s a * ∑ i, ustar s a i * c i := hcalc (ustar s) wstar
    _ ≤ ∑ a, π s a * ∑ i, u s a i * c i := (hexU s).choose_spec.2 (u s) (hu s trivial)
    _ ≤ ∑ a, π s a * ∑ i, u s a i * ∑ s', w i s' * V s' :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hexW i).choose_spec.2 (w i) (hw i trivial))
            (((hU s).1 (hu s trivial) a).nonneg i)) (hπ.nonneg s a)
    _ = ∑ a, π s a * ∑ s', Q s a s' * V s' := by
        rw [← hcalc (u s) w]; exact sum_congr rfl fun a _ ↦ congr_arg (π s a * ·)
          (sum_congr rfl fun s' _ ↦ by rw [hQeq s a s'])
/-- Every nonempty generalized rectangular uncertainty set is weakly `s`-DP-compatible. -/
theorem IsGeneralizedRectangular.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRectangular Ps) :
    IsWeaklySDPCompatible Ps :=
  (hrec.hasWeakSSSP hPs_ne).isWeaklySDPCompatible hPs_ne hrec.isMDPKernelSet
/-- Every nonempty generalized `r`-rectangular uncertainty set satisfies weak `(s, a)`-SSP. -/
theorem IsGeneralizedRRectangular.hasWeakSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRRectangular Ps) : HasWeakSASSP Ps := by
  obtain ⟨r, _, W, U, hW, hU, rfl⟩ := hrec; obtain ⟨_, w₀, hw₀, u₀, hu₀, _⟩ := hPs_ne; intro V
  have hexW : ∀ i : Fin r, ∃ wi ∈ W i, ∀ q ∈ W i, ∑ s', wi s' * V s' ≤ ∑ s', q s' * V s' :=
    fun i ↦ (hW i).2.exists_isMinOn ⟨w₀ i, hw₀ i trivial⟩
      (by fun_prop : Continuous (fun q : S → ℝ ↦ ∑ s', q s' * V s')).continuousOn
  let wstar : Fin r → S → ℝ := fun i ↦ (hexW i).choose
  let c : Fin r → ℝ := fun i ↦ ∑ s', wstar i s' * V s'
  choose Usa hUsa hUs_eq using hU
  have hexU : ∀ (s : S) (a : A), ∃ usa ∈ Usa s a, ∀ q ∈ Usa s a,
      ∑ i, usa i * c i ≤ ∑ i, q i * c i := fun s a ↦ by
    have hm := hu₀ s trivial; rw [hUs_eq s] at hm
    exact (hUsa s a).2.exists_isMinOn ⟨u₀ s a, hm a trivial⟩
      (by fun_prop : Continuous (fun q : Fin r → ℝ ↦ ∑ i, q i * c i)).continuousOn
  let ustar : S → A → Fin r → ℝ := fun s a ↦ (hexU s a).choose
  let Pstar : S → A → S → ℝ := fun s a s' ↦ ∑ i, ustar s a i * wstar i s'
  have hPstar : Pstar ∈ genRectSet r W U := mem_genRectSet_iff.mpr
    ⟨wstar, fun i _ ↦ (hexW i).choose_spec.1,
      ustar, fun s _ ↦ by rw [hUs_eq s]; exact fun a _ ↦ (hexU s a).choose_spec.1,
      fun _ _ _ ↦ rfl⟩
  refine ⟨Pstar, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
    mem_sArgMin_iff.mpr ⟨hPstar, fun Q hQ ↦ ?_⟩⟩
  obtain ⟨w, hw, u, hu, hQeq⟩ := mem_genRectSet_iff.mp hQ
  have husa : u s a ∈ Usa s a := by have hm := hu s trivial; rw [hUs_eq s] at hm; exact hm a trivial
  have hcalc : ∀ (u' : Fin r → ℝ) (w' : Fin r → S → ℝ),
      ∑ s', (∑ i, u' i * w' i s') * V s' = ∑ i, u' i * ∑ s', w' i s' * V s' := fun u' w' ↦ by
    simp_rw [sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
  calc ∑ s', Pstar s a s' * V s'
      = ∑ i, ustar s a i * c i := hcalc (ustar s a) wstar
    _ ≤ ∑ i, u s a i * c i := (hexU s a).choose_spec.2 (u s a) husa
    _ ≤ ∑ i, u s a i * ∑ s', w i s' * V s' := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((hexW i).choose_spec.2 (w i) (hw i trivial))
        ((mem_probDistSet_iff.mp ((hUsa s a).1 husa)).nonneg i)
    _ = ∑ s', Q s a s' * V s' := by
        rw [← hcalc (u s a) w]; exact sum_congr rfl fun s' _ ↦ by rw [hQeq s a s']
/-- Every nonempty generalized `r`-rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem IsGeneralizedRRectangular.hasWeakSSSP [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRRectangular Ps) :
    HasWeakSSSP Ps := (hrec.hasWeakSASSP hPs_ne).hasWeakSSSP
/-- Every nonempty generalized `r`-rectangular uncertainty set is weakly
`(s, a)`-DP-compatible. -/
theorem IsGeneralizedRRectangular.isWeaklySADPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRRectangular Ps) :
    IsWeaklySADPCompatible Ps :=
  (hrec.hasWeakSASSP hPs_ne).isWeaklySADPCompatible hPs_ne hrec.isMDPKernelSet
/-- Every nonempty generalized `r`-rectangular uncertainty set is weakly `s`-DP-compatible. -/
theorem IsGeneralizedRRectangular.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRRectangular Ps) :
    IsWeaklySDPCompatible Ps := (hrec.isWeaklySADPCompatible hPs_ne).isWeaklySDPCompatible
/-- Every compact `r`-rectangular uncertainty set is generalized `r`-rectangular via factor
closures `closure (W i)`. -/
theorem IsRRectangular.isGeneralizedRRectangular [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hc : IsCompact Ps) (hrec : IsRRectangular Ps) : IsGeneralizedRRectangular Ps := by
  obtain ⟨r, hr, u, W, hu, hW, rfl⟩ := hrec
  let W' : Fin r → Set (S → ℝ) := fun i ↦ closure (W i)
  have hW' : ∀ i, W' i ⊆ probDistSet S ∧ IsCompact (W' i) := fun i ↦ by
    have hsub : closure (W i) ⊆ probDistSet S := closure_minimal (hW i) (isClosed_probDistSet S)
    exact ⟨hsub, (isCompact_probDistSet S).of_isClosed_subset isClosed_closure hsub⟩
  let Φ : (Fin r → S → ℝ) → (S → A → S → ℝ) := fun w s a s' ↦ ∑ i, u s a i * w i s'
  have hΦ_cont : Continuous Φ := by simp only [Φ]; fun_prop
  have himg : ∀ X : Fin r → Set (S → ℝ), rRectangularSet r u X = Φ '' Set.univ.pi X := fun X ↦ by
    ext P; simp only [mem_rRectangularSet_iff, Set.mem_image, Φ]
    exact ⟨fun ⟨w, hw, hP⟩ ↦
        ⟨w, hw, funext fun s ↦ funext fun a ↦ funext fun s' ↦ (hP s a s').symm⟩,
      fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, fun s a s' ↦ hP ▸ rfl⟩⟩
  have heq : rRectangularSet r u W = rRectangularSet r u W' := by
    rw [himg W, himg W']
    refine Set.Subset.antisymm (Set.image_mono (Set.pi_mono fun i _ ↦ subset_closure)) ?_
    have hpi_cl : Set.univ.pi W' = closure (Set.univ.pi W) := by
      simpa only [W'] using (closure_pi_set (I := Set.univ) (s := W)).symm
    rw [hpi_cl]; exact (image_closure_subset_closure_image hΦ_cont).trans
      (by rw [← himg W, hc.isClosed.closure_eq])
  rw [heq]; exact isGeneralizedRRectangular_rRectangularSet hr hu hW'
/-- Every nonempty compact `r`-rectangular uncertainty set satisfies weak `(s, a)`-SSP. -/
theorem IsRRectangular.hasWeakSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsRRectangular Ps) :
    HasWeakSASSP Ps := (hrec.isGeneralizedRRectangular hc).hasWeakSASSP hPs_ne
/-- Every nonempty compact `r`-rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem IsRRectangular.hasWeakSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsRRectangular Ps) :
    HasWeakSSSP Ps := (hrec.hasWeakSASSP hPs_ne hc).hasWeakSSSP
/-- Every nonempty compact `r`-rectangular uncertainty set is weakly `(s, a)`-DP-compatible. -/
theorem IsRRectangular.isWeaklySADPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hrec : IsRRectangular Ps) : IsWeaklySADPCompatible Ps :=
  (hrec.isGeneralizedRRectangular hc).isWeaklySADPCompatible hPs_ne
/-- Every nonempty compact `r`-rectangular uncertainty set is weakly `s`-DP-compatible. -/
theorem IsRRectangular.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hrec : IsRRectangular Ps) : IsWeaklySDPCompatible Ps :=
  (hrec.isWeaklySADPCompatible hPs_ne hc).isWeaklySDPCompatible
/-- Every nonempty compact `s`-rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem IsSRectangular.hasWeakSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsSRectangular Ps) :
    HasWeakSSSP Ps := (hrec.hasStrongSSSP hPs_ne hc).hasWeakSSSP
/-- Every nonempty compact `(s, a)`-rectangular uncertainty set satisfies weak `(s, a)`-SSP. -/
theorem IsSARectangular.hasWeakSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsSARectangular Ps) :
    HasWeakSASSP Ps := (hrec.hasStrongSASSP hPs_ne hc).hasWeakSASSP
/-- Every `(s, a)`-rectangular kernel set on nonempty finite `S` and finite `A` is
`r`-rectangular. -/
theorem IsSARectangular.isRRectangular [Fintype S] [Finite A] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (hrec : IsSARectangular Ps) :
    IsRRectangular Ps := by
  classical
  cases nonempty_fintype A
  by_cases hA : Nonempty A
  · let e : S × A ≃ Fin (Fintype.card S * Fintype.card A) :=
      (Fintype.equivFin (S × A)).trans (finCongr (Fintype.card_prod S A))
    let u : S → A → Fin (Fintype.card S * Fintype.card A) → ℝ :=
      fun s a i ↦ if i = e (s, a) then 1 else 0
    let W : Fin (Fintype.card S * Fintype.card A) → Set (S → ℝ) :=
      fun i ↦ saMarginal Ps (e.symm i).1 (e.symm i).2
    refine ⟨Fintype.card S * Fintype.card A, Nat.mul_pos Fintype.card_pos Fintype.card_pos, u, W,
      fun s a ↦ isProbDist_ite_eq (e (s, a)),
      fun i ↦ hPs.saMarginal_subset (e.symm i).1 (e.symm i).2, ?_⟩
    rw [isSARectangular_iff.mp hrec]; ext P
    simp only [mem_saRectExt_iff, mem_rRectangularSet_iff, Set.mem_univ_pi, W, u]
    refine ⟨fun hP ↦ ⟨fun i ↦ P (e.symm i).1 (e.symm i).2, fun i ↦ hP _ _,
        fun s a s' ↦ by simp [ite_mul]⟩, fun ⟨w, hw, hP⟩ s a ↦ ?_⟩
    have hrow : P s a = w (e (s, a)) := by ext s'; simp [hP s a s', ite_mul]
    simpa [hrow] using hw (e (s, a))
  · have hEmptyA : IsEmpty A := not_nonempty_iff.mp hA
    by_cases hne : Ps.Nonempty
    · obtain ⟨P₀, _⟩ := hne; obtain ⟨p₀, hp₀⟩ := nonempty_probDistSet S
      refine ⟨1, Nat.one_pos, fun _ a ↦ hEmptyA.elim a, fun _ ↦ probDistSet S,
        fun _ a ↦ hEmptyA.elim a, fun _ ↦ Set.Subset.rfl, ?_⟩
      ext P; refine ⟨fun _ ↦ mem_rRectangularSet_iff.mpr
        ⟨fun _ ↦ p₀, fun _ _ ↦ hp₀, fun _ a ↦ hEmptyA.elim a⟩, fun _ ↦ ?_⟩
      rw [Subsingleton.elim P P₀, isSARectangular_iff.mp hrec]
      exact mem_saRectExt_iff.mpr fun _ a ↦ hEmptyA.elim a
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨1, Nat.one_pos, fun _ a ↦ hEmptyA.elim a, fun _ ↦ ∅, fun _ a ↦ hEmptyA.elim a,
        fun _ ↦ Set.empty_subset _, by ext P; simp [mem_rRectangularSet_iff]⟩
/-- Every compact `(s, a)`-rectangular kernel set on nonempty finite `S` and finite `A` is
generalized `r`-rectangular. -/
theorem IsSARectangular.isGeneralizedRRectangular [Fintype S] [Finite A] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSARectangular Ps) : IsGeneralizedRRectangular Ps :=
  (hrec.isRRectangular hPs).isGeneralizedRRectangular hc
/-- Every compact `s`-rectangular kernel set on nonempty finite `S` is generalized rectangular. -/
theorem IsSRectangular.isGeneralizedRectangular [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSRectangular Ps) : IsGeneralizedRectangular Ps := by
  classical
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let δ : Fin (Fintype.card S) → S → ℝ := fun j s' ↦ if s' = e.symm j then 1 else 0
  let W : Fin (Fintype.card S) → Set (S → ℝ) := fun j ↦ {δ j}
  let Ψ : (A → S → ℝ) → (A → Fin (Fintype.card S) → ℝ) := fun p a j ↦ p a (e.symm j)
  let U : S → Set (A → Fin (Fintype.card S) → ℝ) := fun s ↦ Ψ '' sMarginal Ps s
  have hsum_δ : ∀ (p : A → S → ℝ) (a : A) (s' : S),
      ∑ j : Fin (Fintype.card S), p a (e.symm j) * δ j s' = p a s' := fun p a s' ↦ by
    rw [sum_eq_single (e s') (fun j _ hj ↦ by
        have hne : s' ≠ e.symm j := fun hs ↦ hj (by rw [hs, e.apply_symm_apply]); simp [δ, hne])
      (fun h ↦ absurd (mem_univ (e s')) h)]; simp [δ]
  refine ⟨Fintype.card S, Fintype.card_pos, W, U,
    fun j ↦ ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (isProbDist_ite_eq (e.symm j))),
      isCompact_singleton⟩,
    fun s ↦ ⟨?_, (isCompact_sMarginal hc s).image (by simp only [Ψ]; fun_prop)⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ a; have hpa : IsProbDist (p a) := hPs.sMarginal_subset s hp a
    exact isProbDist_iff.mpr ⟨fun j ↦ hpa.nonneg (e.symm j),
      by simpa only [Ψ] using (Equiv.sum_comp e.symm (p a)).trans hpa.sum_eq_one⟩
  · rw [isSRectangular_iff.mp hrec]; ext P
    simp only [mem_sRectExt_iff, mem_genRectSet_iff, Set.mem_univ_pi, W, U, Set.mem_singleton_iff,
      Set.mem_image]
    refine ⟨fun hP ↦ ⟨δ, fun _ ↦ rfl, fun s ↦ Ψ (P s), fun s ↦ ⟨P s, hP s, rfl⟩,
        fun s a s' ↦ (hsum_δ (P s) a s').symm⟩, fun ⟨w, hw, u, hu, hP⟩ s ↦ ?_⟩
    obtain ⟨p, hp, hup⟩ := hu s
    have hPs_eq : P s = p := by
      ext a s'; rw [hP s a s', ← hup]; simp_rw [hw]; exact hsum_δ p a s'
    rwa [hPs_eq]
/-- Every `(s + r)`-rectangular uncertainty set is generalized rectangular over
`Fin (Fintype.card S + r)`. -/
theorem IsSPlusRRectangular.isGeneralizedRectangular [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hrec : IsSPlusRRectangular Ps) : IsGeneralizedRectangular Ps := by
  classical
  obtain ⟨S₁, M, r, hr, u, W, hM, hu, hW, rfl⟩ := hrec
  let k := Fintype.card S; let e : S ≃ Fin k := Fintype.equivFin S
  let δ : Fin k → S → ℝ := fun j s' ↦ if s' = e.symm j then 1 else 0
  let W' : Fin (k + r) → Set (S → ℝ) := fun m ↦
    match finSumFinEquiv.symm m with | Sum.inl j => {δ j} | Sum.inr i => W i
  let ι₁ : (A → S → ℝ) → (A → Fin (k + r) → ℝ) := fun p a m ↦
    match finSumFinEquiv.symm m with | Sum.inl j => p a (e.symm j) | Sum.inr _ => 0
  let ι₂ : S → A → Fin (k + r) → ℝ := fun s a m ↦
    match finSumFinEquiv.symm m with | Sum.inl _ => 0 | Sum.inr i => u s a i
  let U' : S → Set (A → Fin (k + r) → ℝ) := fun s ↦ if s ∈ S₁ then ι₁ '' M s else {ι₂ s}
  have hsum_δ : ∀ (p : A → S → ℝ) (a : A) (s' : S),
      ∑ j : Fin k, p a (e.symm j) * δ j s' = p a s' := fun p a s' ↦ by
    rw [sum_eq_single (e s') (fun j _ hj ↦ by
        have hne : s' ≠ e.symm j := fun h ↦ hj (by rw [h, e.apply_symm_apply]); simp [δ, hne])
      (fun h ↦ absurd (mem_univ (e s')) h)]; simp [δ]
  refine ⟨k + r, Nat.add_pos_right k hr, W', U', fun m ↦ ?_, fun s ↦ ?_, ?_⟩
  · dsimp only [W']; cases finSumFinEquiv.symm m with
    | inl j => exact ⟨Set.singleton_subset_iff.mpr
        (mem_probDistSet_iff.mpr (isProbDist_ite_eq (e.symm j))), isCompact_singleton⟩
    | inr i => exact hW i
  · by_cases hs : s ∈ S₁
    · simp only [U', hs, ↓reduceIte]
      have hι₁_cont : Continuous ι₁ := continuous_pi fun a ↦ continuous_pi fun m ↦ by
        dsimp only [ι₁]; cases finSumFinEquiv.symm m with
        | inl j => exact (continuous_apply (e.symm j)).comp (continuous_apply a)
        | inr _ => exact continuous_const
      refine ⟨?_, (hM s hs).2.image hι₁_cont⟩; rintro _ ⟨p, hp, rfl⟩ a
      have hpa : IsProbDist (p a) := (hM s hs).1 hp a
      refine isProbDist_iff.mpr ⟨fun m ↦ by
        dsimp only [ι₁]; cases finSumFinEquiv.symm m with
        | inl j => exact hpa.nonneg (e.symm j) | inr _ => exact le_rfl, ?_⟩
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [ι₁, Equiv.symm_apply_apply, sum_const_zero, add_zero]
      exact (Equiv.sum_comp e.symm (p a)).trans hpa.sum_eq_one
    · simp only [U', hs, ↓reduceIte]
      refine ⟨Set.singleton_subset_iff.mpr fun a ↦ ?_, isCompact_singleton⟩
      have hua : IsProbDist (u s a) := hu s hs a
      refine isProbDist_iff.mpr ⟨fun m ↦ by
        dsimp only [ι₂]; cases finSumFinEquiv.symm m with
        | inl _ => exact le_rfl | inr i => exact hua.nonneg i, ?_⟩
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [ι₂, Equiv.symm_apply_apply, sum_const_zero, zero_add]; exact hua.sum_eq_one
  · ext P; simp only [mem_sPlusRRectSet_iff, mem_genRectSet_iff, Set.mem_univ_pi]
    refine ⟨fun ⟨hP1, w, hw, hP2⟩ ↦ ?_, fun ⟨w', hw', u', hu', hP⟩ ↦ ?_⟩
    · let w' : Fin (k + r) → S → ℝ := fun m ↦
        match finSumFinEquiv.symm m with | Sum.inl j => δ j | Sum.inr i => w i
      let u' : S → A → Fin (k + r) → ℝ := fun s ↦ if s ∈ S₁ then ι₁ (P s) else ι₂ s
      refine ⟨w', fun m ↦ by dsimp only [w', W']; cases finSumFinEquiv.symm m with
          | inl _ => exact rfl | inr i => exact hw i,
        u', fun s ↦ by
          by_cases hs : s ∈ S₁
          · simp only [u', U', hs, ↓reduceIte]; exact ⟨P s, hP1 s hs, rfl⟩
          · simp [u', U', hs],
        fun s a s' ↦ ?_⟩
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      by_cases hs : s ∈ S₁
      · simp only [u', hs, ↓reduceIte, ι₁, w', Equiv.symm_apply_apply, zero_mul, sum_const_zero,
          add_zero]; exact (hsum_δ (P s) a s').symm
      · simp only [u', hs, ↓reduceIte, ι₂, w', Equiv.symm_apply_apply, zero_mul, sum_const_zero,
          zero_add]; exact hP2 s hs a s'
    · refine ⟨fun s hs ↦ ?_, fun i ↦ w' (finSumFinEquiv (Sum.inr i)),
        fun i ↦ by simpa [W'] using hw' (finSumFinEquiv (Sum.inr i)), fun s hs a s' ↦ ?_⟩
      · have hus := hu' s; simp only [U', hs, ↓reduceIte, Set.mem_image] at hus
        obtain ⟨p, hp, hup⟩ := hus
        have hPs_eq : P s = p := by
          ext a s'
          rw [hP s a s', ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, ← hup]
          simp only [ι₁, Equiv.symm_apply_apply, zero_mul, sum_const_zero, add_zero]
          have hw_inl : ∀ j : Fin k, w' (finSumFinEquiv (Sum.inl j)) = δ j :=
            fun j ↦ by simpa [W'] using hw' (finSumFinEquiv (Sum.inl j))
          simp_rw [hw_inl]; exact hsum_δ p a s'
        rwa [hPs_eq]
      · have hus := hu' s; simp only [U', hs, ↓reduceIte, Set.mem_singleton_iff] at hus
        rw [hP s a s', hus, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [ι₂]
/-- Every nonempty `(s + r)`-rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem IsSPlusRRectangular.hasWeakSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hrec : IsSPlusRRectangular Ps) :
    HasWeakSSSP Ps := hrec.isGeneralizedRectangular.hasWeakSSSP hPs_ne
/-- Every nonempty `(s + r)`-rectangular uncertainty set is weakly `s`-DP-compatible. -/
theorem IsSPlusRRectangular.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsSPlusRRectangular Ps) :
    IsWeaklySDPCompatible Ps := hrec.isGeneralizedRectangular.isWeaklySDPCompatible hPs_ne
end GeneralizedRectangularity

/-! ### 4. Operator-Feasibility SSP Characterizations and A Posteriori VI Stopping Bounds -/

section OperatorFeasibilityAndVI
variable {S A : Type*} [Fintype S] [Fintype A]
omit [Fintype A] in
private lemma bddBelow_image_saSlice {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps)
    (W : S → ℝ) (s : S) (a : A) : BddBelow ((fun P ↦ ∑ s', P s a s' * W s') '' Ps) := by
  refine ⟨-∑ s', |W s'|, fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_⟩
  have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs P hP) s a
  exact (abs_le.mp <| (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ ↦ by
    rw [abs_mul, abs_of_nonneg (hp.nonneg s')]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp.le_one s'))).1
private lemma mem_sArgMin_sa_of_uniform_sum_eq [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) {Phat : S → A → S → ℝ} (hPhat : Phat ∈ Ps)
    (W : S → A → S → ℝ)
    (hsum : ∀ s : S, ∑ b : A, (Fintype.card A : ℝ)⁻¹ * ∑ s', Phat s b s' * W s b s' =
      ∑ b : A, (Fintype.card A : ℝ)⁻¹ * sInf ((fun P ↦ ∑ s', P s b s' * W s b s') '' Ps)) :
    Phat ∈ ⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * W s a s') := by
  refine Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
    mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩
  have hbdd : ∀ b, BddBelow ((fun P ↦ ∑ s', P s b s' * W s b s') '' Ps) :=
    fun b ↦ bddBelow_image_saSlice hPs (fun s' ↦ W s b s') s b
  have hzero : ∑ b : A, (Fintype.card A : ℝ)⁻¹ *
      (∑ s', Phat s b s' * W s b s' - sInf ((fun P ↦ ∑ s', P s b s' * W s b s') '' Ps)) = 0 := by
    have hs := hsum s; rw [← sub_eq_zero, ← sum_sub_distrib] at hs; simpa only [mul_sub] using hs
  have hterm := (sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sub_nonneg.mpr (csInf_le (hbdd b) ⟨Phat, hPhat, rfl⟩))).mp hzero
  have hne : (Fintype.card A : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have ha_eq := sub_eq_zero.mp ((mul_eq_zero.mp (hterm a (mem_univ a))).resolve_left hne)
  dsimp only at ha_eq; rw [ha_eq]; exact csInf_le (hbdd a) ⟨Q, hQ, rfl⟩
/-- Operator-feasibility characterization of strong `s`-SSP via `rmdpSBellmanOp` range. -/
theorem hasStrongSSSP_iff_forall_rmdpSBellmanOp_mem_range [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    HasStrongSSSP Ps ↔ ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        rmdpSBellmanOp Ps r γ π v ∈
          Set.range (fun P : Ps ↦ rmdpNominalBellmanOp r γ π P.val v) := by
  refine ⟨fun hSSP π r γ v _ _ _ ↦ ?_, fun hRange V ↦ ?_⟩
  · obtain ⟨Phat, hPhat, heq⟩ := exists_eq_rmdpSBellmanOp_of_hasStrongSSSP hPs_ne hPs hSSP r γ π v
    exact ⟨⟨Phat, hPhat⟩, heq⟩
  · let π : S → A → ℝ := uniformStationaryPolicy
    obtain ⟨⟨Phat, hPhat⟩, heq⟩ :=
      hRange π V 0 0 (isStationaryPolicy_uniformStationaryPolicy S A) le_rfl zero_lt_one
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hle := rmdpSBellmanOp_le_nominal hPs V 0 π 0 hQ s; dsimp only at heq; rw [← heq] at hle
    simp only [rmdpNominalBellmanOp_apply, π, uniformStationaryPolicy_apply, Pi.zero_apply,
      mul_zero, add_zero, ← mul_sum] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
/-- Operator-feasibility characterization of strong `(s, a)`-SSP via `rmdpSABellmanOp` range. -/
theorem hasStrongSASSP_iff_forall_rmdpSABellmanOp_mem_range [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    HasStrongSASSP Ps ↔ ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        rmdpSABellmanOp Ps r γ π v ∈
          Set.range (fun P : Ps ↦ rmdpNominalBellmanOp r γ π P.val v) := by
  refine ⟨fun hSSP π r γ v _ _ _ ↦ ?_, fun hRange V ↦ ?_⟩
  · by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS; obtain ⟨a₀⟩ := ‹Nonempty A›
      obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s a s' ↦ r s a s' + γ * v s')
      have hPhat := (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s₀) a₀)).1
      refine ⟨⟨Phat, hPhat⟩, funext fun s ↦ ?_⟩
      dsimp only; rw [rmdpNominalBellmanOp_apply, rmdpSABellmanOp_apply]
      refine sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) ?_
      have hsa := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s) a)
      exact le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hsa.2 Q hQ)
        (csInf_le (bddBelow_image_saSlice hPs (fun s' ↦ r s a s' + γ * v s') s a)
          ⟨Phat, hPhat, rfl⟩)
    · have : IsEmpty S := not_nonempty_iff.mp hS
      obtain ⟨P₀, hP₀⟩ := hPs_ne; exact ⟨⟨P₀, hP₀⟩, Subsingleton.elim _ _⟩
  · obtain ⟨⟨Phat, hPhat⟩, heq⟩ := hRange uniformStationaryPolicy V 0 0
      (isStationaryPolicy_uniformStationaryPolicy S A) le_rfl zero_lt_one
    exact ⟨Phat, mem_sArgMin_sa_of_uniform_sum_eq hPs hPhat V fun s ↦ by
      have hs := congr_fun heq s; dsimp only at hs
      simpa only [rmdpNominalBellmanOp_apply, rmdpSABellmanOp_apply,
        uniformStationaryPolicy_apply, Pi.zero_apply, mul_zero, add_zero] using hs⟩
/-- Operator-feasibility characterization of weak `s`-SSP via `rmdpSBellmanOp` range. -/
theorem hasWeakSSSP_iff_forall_rmdpSBellmanOp_mem_range
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    HasWeakSSSP Ps ↔ ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (v : S → ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        rmdpSBellmanOp Ps (stateActionReward r₀) γ π v ∈
          Set.range (fun P : Ps ↦ rmdpNominalBellmanOp (stateActionReward r₀) γ π P.val v) := by
  refine ⟨fun hSSP π r₀ γ v hπ _ _ ↦ ?_, fun hRange π V hπ ↦ ?_⟩
  · obtain ⟨Phat, hPhat, heq⟩ :=
      exists_eq_rmdpSBellmanOp_of_hasWeakSSSP hPs_ne hPs hSSP r₀ γ hπ v
    exact ⟨⟨Phat, hPhat⟩, heq⟩
  · obtain ⟨⟨Phat, hPhat⟩, heq⟩ :=
      hRange π 0 (1 / 2) (fun s' ↦ 2 * V s') hπ (by norm_num) (by norm_num)
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hle := rmdpSBellmanOp_le_nominal hPs (stateActionReward 0) (1 / 2) π
      (fun s' ↦ 2 * V s') hQ s
    dsimp only at heq; rw [← heq] at hle
    have hsimp : ∀ R : S → A → S → ℝ,
        rmdpNominalBellmanOp (stateActionReward 0) (1 / 2) π R (fun s' ↦ 2 * V s') s =
          ∑ a, π s a * ∑ s', R s a s' * V s' := fun R ↦ by
      rw [rmdpNominalBellmanOp_apply]; exact sum_congr rfl fun a _ ↦ congr_arg (π s a * ·)
        (sum_congr rfl fun s' _ ↦ by simp only [stateActionReward_apply, Pi.zero_apply]; ring)
    rwa [hsimp Phat, hsimp Q] at hle
/-- Operator-feasibility characterization of weak `(s, a)`-SSP via `rmdpSABellmanOp` range. -/
theorem hasWeakSASSP_iff_forall_rmdpSABellmanOp_mem_range [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    HasWeakSASSP Ps ↔ ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (v : S → ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        rmdpSABellmanOp Ps (stateActionReward r₀) γ π v ∈
          Set.range (fun P : Ps ↦ rmdpNominalBellmanOp (stateActionReward r₀) γ π P.val v) := by
  refine ⟨fun hSSP π r₀ γ v _ _ _ ↦ ?_, fun hRange V ↦ ?_⟩
  · by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS; obtain ⟨a₀⟩ := ‹Nonempty A›
      obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s' ↦ γ * v s')
      have hPhat := (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s₀) a₀)).1
      refine ⟨⟨Phat, hPhat⟩, funext fun s ↦ ?_⟩
      dsimp only; rw [rmdpNominalBellmanOp_apply, rmdpSABellmanOp_apply]
      refine sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) ?_
      have hsa := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s) a)
      have hfac : ∀ Q ∈ Ps, ∑ s', Q s a s' * (stateActionReward r₀ s a s' + γ * v s') =
          r₀ s a + ∑ s', Q s a s' * (γ * v s') := fun Q hQ ↦ by
        rw [sum_stateActionReward_add_mul
          (isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs Q hQ) s a)]
        congr 1; rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
      refine le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_)
        (csInf_le (bddBelow_image_saSlice hPs
          (fun s' ↦ stateActionReward r₀ s a s' + γ * v s') s a) ⟨Phat, hPhat, rfl⟩)
      dsimp only; rw [hfac Phat hPhat, hfac Q hQ]; exact add_le_add le_rfl (hsa.2 Q hQ)
    · have : IsEmpty S := not_nonempty_iff.mp hS
      obtain ⟨P₀, hP₀⟩ := hPs_ne; exact ⟨⟨P₀, hP₀⟩, Subsingleton.elim _ _⟩
  · obtain ⟨⟨Phat, hPhat⟩, heq⟩ := hRange uniformStationaryPolicy 0 (1 / 2) (fun s' ↦ 2 * V s')
      (isStationaryPolicy_uniformStationaryPolicy S A) (by norm_num) (by norm_num)
    have hsimp : ∀ (R : S → A → S → ℝ) (s : S) (b : A),
        ∑ s', R s b s' * (stateActionReward (0 : S → A → ℝ) s b s' + (1 / 2 : ℝ) * (2 * V s')) =
          ∑ s', R s b s' * V s' := fun R s b ↦
      sum_congr rfl fun s' _ ↦ by simp only [stateActionReward_apply, Pi.zero_apply]; ring
    exact ⟨Phat, mem_sArgMin_sa_of_uniform_sum_eq hPs hPhat (fun _ _ s' ↦ V s') fun s ↦ by
      have hs := congr_fun heq s; dsimp only at hs
      simp only [rmdpNominalBellmanOp_apply, rmdpSABellmanOp_apply,
        uniformStationaryPolicy_apply] at hs
      simpa only [hsimp] using hs⟩
/-- A posteriori value-iteration bound for `rmdpSBellmanOp` converging to `rmdpSValue`. -/
theorem norm_iterate_succ_rmdpSBellmanOp_sub_rmdpSValue_le {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v₀ : S → ℝ) (t : ℕ) :
    ‖(rmdpSBellmanOp Ps r γ π)^[t + 1] v₀ - rmdpSValue Ps r γ π‖ ≤
      (γ / (1 - γ)) * ‖(rmdpSBellmanOp Ps r γ π)^[t + 1] v₀ -
        (rmdpSBellmanOp Ps r γ π)^[t] v₀‖ := by
  have hf := contractingWith_rmdpSBellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ
  have h := hf.dist_iterate_succ_fixedPoint_le v₀ t
  rw [← hf.fixedPoint_unique (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ),
    dist_eq_norm, dist_eq_norm] at h; exact h
/-- A posteriori value-iteration bound for `rmdpSABellmanOp` converging to `rmdpSAValue`. -/
theorem norm_iterate_succ_rmdpSABellmanOp_sub_rmdpSAValue_le {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v₀ : S → ℝ) (t : ℕ) :
    ‖(rmdpSABellmanOp Ps r γ π)^[t + 1] v₀ - rmdpSAValue Ps r γ π‖ ≤
      (γ / (1 - γ)) * ‖(rmdpSABellmanOp Ps r γ π)^[t + 1] v₀ -
        (rmdpSABellmanOp Ps r γ π)^[t] v₀‖ := by
  have hf := contractingWith_rmdpSABellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ
  have h := hf.dist_iterate_succ_fixedPoint_le v₀ t
  rw [← hf.fixedPoint_unique (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hπ),
    dist_eq_norm, dist_eq_norm] at h; exact h
/-- A posteriori value-iteration bound for `rmdpSOptBellmanOp` converging to `rmdpSOptValue`. -/
theorem norm_iterate_succ_rmdpSOptBellmanOp_sub_rmdpSOptValue_le [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) (t : ℕ) :
    ‖(rmdpSOptBellmanOp Ps r γ)^[t + 1] v₀ - rmdpSOptValue Ps r γ‖ ≤
      (γ / (1 - γ)) * ‖(rmdpSOptBellmanOp Ps r γ)^[t + 1] v₀ -
        (rmdpSOptBellmanOp Ps r γ)^[t] v₀‖ := by
  have hf := contractingWith_rmdpSOptBellmanOp hPs_ne hPs r hγ₀ hγ₁
  have h := hf.dist_iterate_succ_fixedPoint_le v₀ t
  rw [← hf.fixedPoint_unique (rmdpSOptBellmanOp_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁),
    dist_eq_norm, dist_eq_norm] at h; exact h
/-- A posteriori value-iteration bound for `rmdpSAOptBellmanOp` converging to `rmdpSAOptValue`. -/
theorem norm_iterate_succ_rmdpSAOptBellmanOp_sub_rmdpSAOptValue_le [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) (t : ℕ) :
    ‖(rmdpSAOptBellmanOp Ps r γ)^[t + 1] v₀ - rmdpSAOptValue Ps r γ‖ ≤
      (γ / (1 - γ)) * ‖(rmdpSAOptBellmanOp Ps r γ)^[t + 1] v₀ -
        (rmdpSAOptBellmanOp Ps r γ)^[t] v₀‖ := by
  have hf := contractingWith_rmdpSAOptBellmanOp hPs_ne hPs r hγ₀ hγ₁
  have h := hf.dist_iterate_succ_fixedPoint_le v₀ t
  rw [← hf.fixedPoint_unique (rmdpSAOptBellmanOp_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁),
    dist_eq_norm, dist_eq_norm] at h; exact h
end OperatorFeasibilityAndVI

/-! ### 5. Non-Degenerate `Fin 3` Strict Inclusion Witnesses and Strong Duality Sharpness -/

section SeparationAndSharpness
private def fin3Dirac (i s' : Fin 3) : ℝ := if s' = i then 1 else 0
private lemma isProbDist_fin3Dirac (i : Fin 3) : IsProbDist (fin3Dirac i) := isProbDist_ite_eq i
private lemma mem_probDistSet_fin3Dirac (i : Fin 3) : fin3Dirac i ∈ probDistSet (Fin 3) :=
  mem_probDistSet_iff.mpr (isProbDist_fin3Dirac i)
/-- Strict inclusion witness on `Fin 3`: a nonempty `(s + r)`-rectangular uncertainty set that is
neither `s`-rectangular nor `r`-rectangular. -/
theorem exists_isSPlusRRectangular_not_isSRectangular_not_isRRectangular_fin_three :
    ∃ Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ),
      Ps.Nonempty ∧ IsSPlusRRectangular Ps ∧ ¬ IsSRectangular Ps ∧ ¬ IsRRectangular Ps := by
  let m₀ : Fin 3 → Fin 3 → ℝ := fun a ↦ if a = 0 then fin3Dirac 0 else fin3Dirac 1
  let m₁ : Fin 3 → Fin 3 → ℝ := fun a ↦ if a = 0 then fin3Dirac 1 else fin3Dirac 0
  let M : Fin 3 → Set (Fin 3 → Fin 3 → ℝ) := fun _ ↦ {m₀, m₁}
  let W : Fin 1 → Set (Fin 3 → ℝ) := fun _ ↦ {fin3Dirac 0, fin3Dirac 1}
  let Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ) := sPlusRRectSet {(0 : Fin 3)} M 1 (fun _ _ _ ↦ 1) W
  have hm₀ : ∀ a, IsProbDist (m₀ a) := fun a ↦ by
    dsimp only [m₀]; split_ifs <;> exact isProbDist_fin3Dirac _
  have hm₁ : ∀ a, IsProbDist (m₁ a) := fun a ↦ by
    dsimp only [m₁]; split_ifs <;> exact isProbDist_fin3Dirac _
  have hSPlusR : IsSPlusRRectangular Ps :=
    ⟨{(0 : Fin 3)}, M, 1, Nat.one_pos, fun _ _ _ ↦ 1, W,
      fun _ _ ↦ ⟨by rintro _ (rfl | h); exacts [hm₀, Set.mem_singleton_iff.mp h ▸ hm₁],
        ({m₀, m₁} : Set _).toFinite.isCompact⟩, fun _ _ _ ↦ isProbDist_const_one,
      fun _ ↦ ⟨by rintro _ (rfl | h); exacts [mem_probDistSet_fin3Dirac 0,
        Set.mem_singleton_iff.mp h ▸ mem_probDistSet_fin3Dirac 1],
        ({fin3Dirac 0, fin3Dirac 1} : Set _).toFinite.isCompact⟩, rfl⟩
  let P₀ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun s ↦ if s = 0 then m₀ else fun _ ↦ fin3Dirac 0
  let P₁ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun s ↦ if s = 0 then m₀ else fun _ ↦ fin3Dirac 1
  let P₂ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun s ↦ if s = 0 then m₁ else fun _ ↦ fin3Dirac 0
  have hP₀ : P₀ ∈ Ps := mem_sPlusRRectSet_iff.mpr
    ⟨fun s hs ↦ Set.mem_singleton_iff.mp hs ▸ Or.inl rfl, fun _ ↦ fin3Dirac 0,
      fun _ _ ↦ Or.inl rfl, fun s hs _ _ ↦ by simp [P₀, Set.mem_singleton_iff.not.mp hs]⟩
  have hP₁ : P₁ ∈ Ps := mem_sPlusRRectSet_iff.mpr
    ⟨fun s hs ↦ Set.mem_singleton_iff.mp hs ▸ Or.inl rfl, fun _ ↦ fin3Dirac 1,
      fun _ _ ↦ Or.inr rfl, fun s hs _ _ ↦ by simp [P₁, Set.mem_singleton_iff.not.mp hs]⟩
  have hP₂ : P₂ ∈ Ps := mem_sPlusRRectSet_iff.mpr
    ⟨fun s hs ↦ Set.mem_singleton_iff.mp hs ▸ Or.inr rfl, fun _ ↦ fin3Dirac 0,
      fun _ _ ↦ Or.inl rfl, fun s hs _ _ ↦ by simp [P₂, Set.mem_singleton_iff.not.mp hs]⟩
  refine ⟨Ps, ⟨P₀, hP₀⟩, hSPlusR, fun hSRec ↦ ?_, fun hRRec ↦ ?_⟩
  · let Pmix : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun s ↦ if s = 0 then m₀ else if s = 1 then (fun _ ↦ fin3Dirac 0) else (fun _ ↦ fin3Dirac 1)
    have hmix_ext : Pmix ∈ sRectExt Ps := mem_sRectExt_iff.mpr fun s ↦ by
      fin_cases s
      · exact mem_sMarginal_iff.mpr ⟨P₀, hP₀, rfl⟩
      · exact mem_sMarginal_iff.mpr ⟨P₀, hP₀, rfl⟩
      · exact mem_sMarginal_iff.mpr ⟨P₁, hP₁, rfl⟩
    obtain ⟨_, w, _, hw_eq⟩ :=
      mem_sPlusRRectSet_iff.mp ((isSRectangular_iff_subset.mp hSRec) hmix_ext)
    have h1 := hw_eq 1 (by decide) 0 0; have h2 := hw_eq 2 (by decide) 0 0
    simp [Pmix, fin3Dirac] at h1 h2; linarith
  · obtain ⟨Q, hQ_i⟩ := (hRRec.hasWeakSASSP ⟨P₀, hP₀⟩ hSPlusR.isCompact)
      (fun s' ↦ if s' = 0 then 0 else 1)
    have hQ00 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hQ_i 0) 0)
    have hQ01 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hQ_i 0) 1)
    rcases Set.mem_insert_iff.mp ((mem_sPlusRRectSet_iff.mp hQ00.1).1 0 (Set.mem_singleton 0)) with
      hQm₀ | hQm₁
    · have hle := hQ01.2 P₂ hP₂; rw [hQm₀] at hle
      simp [m₀, m₁, P₂, fin3Dirac, Fin.sum_univ_three] at hle; linarith
    · have hle := hQ00.2 P₀ hP₀; rw [Set.mem_singleton_iff.mp hQm₁] at hle
      simp [m₀, m₁, P₀, fin3Dirac, Fin.sum_univ_three] at hle; linarith
/-- Strict inclusion witness on `Fin 3`: a nonempty generalized rectangular uncertainty set that is
not `(s + r)`-rectangular. -/
theorem exists_isGeneralizedRectangular_not_isSPlusRRectangular_fin_three :
    ∃ Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ),
      Ps.Nonempty ∧ IsGeneralizedRectangular Ps ∧ ¬ IsSPlusRRectangular Ps := by
  let δ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let δ₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let v₀ : Fin 3 → Fin 2 → ℝ := fun a ↦ if a = 0 then δ₀ else δ₁
  let v₁ : Fin 3 → Fin 2 → ℝ := fun a ↦ if a = 0 then δ₁ else δ₀
  let W : Fin 2 → Set (Fin 3 → ℝ) :=
    fun i ↦ if i = 0 then {fin3Dirac 0, fin3Dirac 2} else {fin3Dirac 1}
  let U : Fin 3 → Set (Fin 3 → Fin 2 → ℝ) := fun _ ↦ {v₀, v₁}
  let Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ) := genRectSet 2 W U
  have hv₀ : ∀ a, IsProbDist (v₀ a) := fun a ↦ by
    dsimp only [v₀]; split_ifs <;> exact isProbDist_ite_eq _
  have hv₁ : ∀ a, IsProbDist (v₁ a) := fun a ↦ by
    dsimp only [v₁]; split_ifs <;> exact isProbDist_ite_eq _
  have hGenRec : IsGeneralizedRectangular Ps := by
    refine ⟨2, by decide, W, U, fun i ↦ ?_,
      fun _ ↦ ⟨by rintro _ (rfl | h); exacts [hv₀, Set.mem_singleton_iff.mp h ▸ hv₁],
        ({v₀, v₁} : Set _).toFinite.isCompact⟩, rfl⟩
    fin_cases i
    · exact ⟨by rintro _ (rfl | h); exacts [mem_probDistSet_fin3Dirac 0,
        Set.mem_singleton_iff.mp h ▸ mem_probDistSet_fin3Dirac 2],
        ({fin3Dirac 0, fin3Dirac 2} : Set _).toFinite.isCompact⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_fin3Dirac 1), isCompact_singleton⟩
  let wA : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then fin3Dirac 0 else fin3Dirac 1
  let wB : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then fin3Dirac 2 else fin3Dirac 1
  have hwA : wA ∈ Set.univ.pi W := fun i _ ↦ by fin_cases i <;> simp [wA, W]
  have hwB : wB ∈ Set.univ.pi W := fun i _ ↦ by fin_cases i <;> simp [wB, W]
  let PA₀ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ a s' ↦ ∑ i, v₀ a i * wA i s'
  let PA₁ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ a s' ↦ ∑ i, v₁ a i * wA i s'
  let PB₀ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ a s' ↦ ∑ i, v₀ a i * wB i s'
  have hPA₀ : PA₀ ∈ Ps := mem_genRectSet_iff.mpr ⟨wA, hwA, fun _ ↦ v₀, fun _ _ ↦ Or.inl rfl,
    fun _ _ _ ↦ rfl⟩
  have hPA₁ : PA₁ ∈ Ps := mem_genRectSet_iff.mpr ⟨wA, hwA, fun _ ↦ v₁, fun _ _ ↦ Or.inr rfl,
    fun _ _ _ ↦ rfl⟩
  have hPB₀ : PB₀ ∈ Ps := mem_genRectSet_iff.mpr ⟨wB, hwB, fun _ ↦ v₀, fun _ _ ↦ Or.inl rfl,
    fun _ _ _ ↦ rfl⟩
  have hinv : ∀ Q ∈ Ps, ∀ s s' : Fin 3, Q s 0 0 + Q s 1 0 = Q s' 0 0 + Q s' 1 0 := by
    intro Q hQ s s'; obtain ⟨w, hw, u, hu, hQeq⟩ := mem_genRectSet_iff.mp hQ
    have hw1 : w 1 = fin3Dirac 1 := Set.mem_singleton_iff.mp (hw 1 trivial)
    have hval : ∀ x : Fin 3, Q x 0 0 + Q x 1 0 = w 0 0 := fun x ↦ by
      rw [hQeq x 0 0, hQeq x 1 0, Fin.sum_univ_two, Fin.sum_univ_two, hw1]
      rcases Set.mem_insert_iff.mp (hu x trivial) with hux | hux
      · rw [hux]; simp [v₀, δ₀, δ₁, fin3Dirac]
      · rw [Set.mem_singleton_iff.mp hux]; simp [v₁, δ₀, δ₁, fin3Dirac]
    rw [hval s, hval s']
  refine ⟨Ps, ⟨PA₀, hPA₀⟩, hGenRec, fun hSPlusR ↦ ?_⟩
  obtain ⟨S₁, M, r, _, u, Wr, _, hu, hWr, hPs_eq⟩ := hSPlusR
  have hs_not_mem : (0 : Fin 3) ∉ S₁ := fun h0 ↦ by
    let Q : Fin 3 → Fin 3 → Fin 3 → ℝ := fun x ↦ if x = 0 then PA₀ 0 else PB₀ x
    have hPA₀_sr := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hPA₀)
    obtain ⟨hPB₀_1, w, hw, hw_eq⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hPB₀)
    have hQ : Q ∈ Ps := hPs_eq ▸ mem_sPlusRRectSet_iff.mpr ⟨fun x hx ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simpa [Q] using hPA₀_sr.1 0 h0
        · simpa [Q, hx0] using hPB₀_1 x hx,
      w, hw, fun x hx a s' ↦ by
        have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ h0); simpa [Q, hx0] using hw_eq x hx a s'⟩
    have heq01 := hinv Q hQ 0 1
    simp [Q, PA₀, PB₀, v₀, δ₀, δ₁, wA, wB, fin3Dirac, Fin.sum_univ_two] at heq01
  let V : Fin 3 → ℝ := fun s' ↦ if s' = 1 then 1 else 0
  obtain ⟨w₀, hw₀, _⟩ := (mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hPA₀)).2
  have hexW : ∀ i : Fin r, ∃ wi ∈ Wr i, ∀ q ∈ Wr i, ∑ s', wi s' * V s' ≤ ∑ s', q s' * V s' :=
    fun i ↦ (hWr i).2.exists_isMinOn ⟨w₀ i, hw₀ i trivial⟩
      (by fun_prop : Continuous (fun q : Fin 3 → ℝ ↦ ∑ s', q s' * V s')).continuousOn
  let wstar : Fin r → Fin 3 → ℝ := fun i ↦ (hexW i).choose
  classical
  let Pstar : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun x ↦ if x ∈ S₁ then PA₀ x else fun a s' ↦ ∑ i, u x a i * wstar i s'
  have hPstar : Pstar ∈ Ps := hPs_eq ▸ mem_sPlusRRectSet_iff.mpr
    ⟨fun x hx ↦ by simpa [Pstar, hx] using (mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hPA₀)).1 x hx,
      wstar, fun i _ ↦ (hexW i).choose_spec.1, fun x hx a s' ↦ by simp [Pstar, hx]⟩
  have hmin0 : ∀ Q ∈ Ps, ∀ a : Fin 3, ∑ s', Pstar 0 a s' * V s' ≤ ∑ s', Q 0 a s' * V s' := by
    intro Q hQ a; obtain ⟨_, w, hw, hw_eq⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hQ)
    have hcalc : ∀ w' : Fin r → Fin 3 → ℝ,
        ∑ s', (∑ i, u 0 a i * w' i s') * V s' = ∑ i, u 0 a i * ∑ s', w' i s' * V s' := fun w' ↦ by
      simp_rw [sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    simp only [Pstar, hs_not_mem, ↓reduceIte]
    rw [hcalc wstar, show (∑ s', Q 0 a s' * V s') = ∑ i, u 0 a i * ∑ s', w i s' * V s' by
      rw [← hcalc w]; exact sum_congr rfl fun s' _ ↦ by rw [hw_eq 0 hs_not_mem a s']]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((hexW i).choose_spec.2 (w i) (hw i trivial)) ((hu 0 hs_not_mem a).nonneg i)
  obtain ⟨wp, hwp, up, hup, hPstar_eq⟩ := mem_genRectSet_iff.mp hPstar
  have hwp1 : wp 1 = fin3Dirac 1 := Set.mem_singleton_iff.mp (hwp 1 trivial)
  rcases Set.mem_insert_iff.mp (hup 0 trivial) with hup0 | hup0
  · have hle := hmin0 PA₁ hPA₁ 1
    have hrow : ∀ s', Pstar 0 1 s' = fin3Dirac 1 s' := fun s' ↦ by
      rw [hPstar_eq 0 1 s', Fin.sum_univ_two, hup0, hwp1]; simp [v₀, δ₀, δ₁]
    simp [hrow, PA₁, v₁, δ₀, δ₁, wA, fin3Dirac, V, Fin.sum_univ_two] at hle; linarith
  · have hle := hmin0 PA₀ hPA₀ 0
    have hrow : ∀ s', Pstar 0 0 s' = fin3Dirac 1 s' := fun s' ↦ by
      rw [hPstar_eq 0 0 s', Fin.sum_univ_two, Set.mem_singleton_iff.mp hup0, hwp1]
      simp [v₁, δ₀, δ₁]
    simp [hrow, PA₀, v₀, δ₀, δ₁, wA, fin3Dirac, V, Fin.sum_univ_two] at hle; linarith
/-- Sharpness of weak `s`-SSP for minimax strong duality: on `Fin 3`, a nonempty compact convex
`IsMDPKernelSet` with a state-action reward fails `HasWeakSSSP` and has a strict duality gap. -/
theorem exists_strong_duality_gap_without_hasWeakSSSP_fin_three :
    ∃ (Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ)) (r₀ : Fin 3 → Fin 3 → ℝ) (μ : Fin 3 → ℝ),
      Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧ IsMDPKernelSet Ps ∧ IsProbDist μ ∧
      ¬ HasWeakSSSP Ps ∧
      sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) '' Ps)) ''
        stationaryPolicySet (Fin 3) (Fin 3)) <
      sInf ((fun P ↦ sSup ((fun π ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) ''
        stationaryPolicySet (Fin 3) (Fin 3))) '' Ps) := by
  let Pθ : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ := fun θ s a s' ↦
    if s = 0 then
      if a = 0 then (if s' = 0 then θ else if s' = 2 then 1 - θ else 0) else fin3Dirac 2 s'
    else if s = 1 then
      if a = 0 then (if s' = 1 then 1 - θ else if s' = 2 then θ else 0) else fin3Dirac 2 s'
    else fin3Dirac 2 s'
  let Ps : Set (Fin 3 → Fin 3 → Fin 3 → ℝ) := Pθ '' Set.Icc (0 : ℝ) 1
  let r₀ : Fin 3 → Fin 3 → ℝ := fun s a ↦ if s = 2 then 0 else if a = 0 then -2 else -3
  let μ : Fin 3 → ℝ := fun s ↦ if s = 0 then 1 / 2 else if s = 1 then 1 / 2 else 0
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hPs_ne : Ps.Nonempty := ⟨Pθ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hc : IsCompact Ps := isCompact_Icc.image <| continuous_pi fun s ↦ continuous_pi fun a ↦
    continuous_pi fun s' ↦ by simp only [Pθ, fin3Dirac]; split_ifs <;> fun_prop
  have hconv : Convex ℝ Ps := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ x y hx hy hxy
    refine ⟨x * θ₁ + y * θ₂, (convex_Icc (0 : ℝ) 1) hθ₁ hθ₂ hx hy hxy, ?_⟩
    have hy' : y = 1 - x := by linarith
    ext s a s'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pθ, fin3Dirac, hy']
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring
  have hKernel : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsMDPTransitionKernel (Pθ θ) := fun θ ⟨hθ₀, hθ₁⟩ ↦ by
    rw [isMDPTransitionKernel_iff_forall_isProbDist]; intro s a; rw [isProbDist_iff]
    exact ⟨fun s' ↦ by fin_cases s <;> fin_cases a <;> fin_cases s' <;>
      simp [Pθ, fin3Dirac] <;> linarith,
      by fin_cases s <;> fin_cases a <;> simp [Pθ, fin3Dirac, Fin.sum_univ_three]⟩
  have hPs_ker : IsMDPKernelSet Ps := by rintro _ ⟨θ, hθ, rfl⟩; exact hKernel θ hθ
  have hμ : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun s ↦ by fin_cases s <;> simp [μ], by simp [μ, Fin.sum_univ_three]; norm_num⟩
  have hval_formula : ∀ {π : Fin 3 → Fin 3 → ℝ} (hπ : IsStationaryPolicy π)
      {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
      rmdpNominalValue (stateActionReward r₀) (1 / 2) π (Pθ θ) = fun s ↦
        if s = 0 then -(3 - π 0 0) / (1 - (1 / 2) * π 0 0 * θ)
        else if s = 1 then -(3 - π 1 0) / (1 - (1 / 2) * π 1 0 * (1 - θ))
        else 0 := fun {π} hπ {θ} hθ ↦ by
    refine (eq_rmdpNominalValue_of_fixedPt (stateActionReward r₀) hπ (hKernel θ hθ)
      hγ₀ hγ₁ ?_).symm
    ext s; rw [rmdpNominalBellmanOp_stateActionReward (hKernel θ hθ)]
    have hp0_le := hπ.le_one 0 0; have hp1_le := hπ.le_one 1 0
    have hp0_nn := hπ.nonneg 0 0; have hp1_nn := hπ.nonneg 1 0
    have hp02 : π 0 2 = 1 - π 0 0 - π 0 1 := by
      have h := hπ.sum_eq_one 0; rw [Fin.sum_univ_three] at h; linarith
    have hp12 : π 1 2 = 1 - π 1 0 - π 1 1 := by
      have h := hπ.sum_eq_one 1; rw [Fin.sum_univ_three] at h; linarith
    rcases hθ with ⟨hθ₀, hθ₁⟩
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs_cases with rfl | rfl | rfl
    · have hden2 : 2 - π 0 0 * θ ≠ 0 := by nlinarith
      simp [Fin.sum_univ_three, Pθ, fin3Dirac, r₀, hp02]
      field_simp [hden2]; ring
    · have hden2 : 2 - π 1 0 * (1 - θ) ≠ 0 := by nlinarith
      simp [Fin.sum_univ_three, Pθ, fin3Dirac, r₀, hp12]
      field_simp [hden2]; ring
    · simp [Fin.sum_univ_three, Pθ, fin3Dirac, r₀]
  have hMaximin_le : sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) '' Ps)) ''
      stationaryPolicySet (Fin 3) (Fin 3)) ≤ -(23 / 8 : ℝ) := by
    refine csSup_le ((nonempty_stationaryPolicySet (Fin 3) (Fin 3)).image _) ?_
    rintro _ ⟨π, hπ_mem, rfl⟩
    have hπ := mem_stationaryPolicySet_iff.mp hπ_mem
    have hbd := bddBelow_image_sum_mul_rmdpNominalValue hPs_ker (stateActionReward r₀) hπ
      hγ₀ hγ₁ μ
    let val := sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) '' Ps)
    change val ≤ -(23 / 8 : ℝ)
    have hle0 : val ≤ (1 / 2) * (-(3 - π 0 0)) +
        (1 / 2) * (-(3 - π 1 0) / (1 - (1 / 2) * π 1 0)) := by
      refine (csInf_le hbd ⟨Pθ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩).trans_eq ?_
      dsimp only; rw [hval_formula hπ ⟨le_rfl, zero_le_one⟩]; simp [Fin.sum_univ_three, μ]
    have hle1 : val ≤ (1 / 2) * (-(3 - π 0 0) / (1 - (1 / 2) * π 0 0)) +
        (1 / 2) * (-(3 - π 1 0)) := by
      refine (csInf_le hbd ⟨Pθ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩).trans_eq ?_
      dsimp only; rw [hval_formula hπ ⟨zero_le_one, le_rfl⟩]; simp [Fin.sum_univ_three, μ]
    have h1d : ∀ p : ℝ, p ≤ 1 →
        -(3 - p) + -(3 - p) / (1 - (1 / 2) * p) ≤ -(23 / 4 : ℝ) := fun p hp1 ↦ by
      have hden : 0 < 1 - (1 / 2 : ℝ) * p := by linarith
      have hdiv : -(3 - p) / (1 - (1 / 2) * p) ≤ -(23 / 4 : ℝ) + (3 - p) :=
        (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (p - 5 / 8)])
      linarith
    linarith [h1d (π 0 0) (hπ.le_one 0 0), h1d (π 1 0) (hπ.le_one 1 0)]
  have hMinimax_ge : -(27 / 10 : ℝ) ≤ sInf ((fun P ↦ sSup ((fun π ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) ''
      stationaryPolicySet (Fin 3) (Fin 3))) '' Ps) := by
    refine le_csInf (hPs_ne.image _) ?_
    rintro _ ⟨_, ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩, rfl⟩
    have hsup_ge : ∀ d : Fin 3 → Fin 3,
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) (detStationaryPolicy d)
          (Pθ θ) s ≤ sSup ((fun π ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π (Pθ θ) s) ''
          stationaryPolicySet (Fin 3) (Fin 3)) := fun d ↦
      le_csSup ⟨∑ s, μ s * rmdpNominalOptValue (stateActionReward r₀) (1 / 2) (Pθ θ) s,
        fun _ ⟨π, hπ, h⟩ ↦ h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (rmdpNominalValue_le_rmdpNominalOptValue (stateActionReward r₀)
            (mem_stationaryPolicySet_iff.mp hπ) (hKernel θ ⟨hθ₀, hθ₁⟩) hγ₀ hγ₁ s) (hμ.nonneg s)⟩
        ⟨detStationaryPolicy d,
          mem_stationaryPolicySet_iff.mpr (isStationaryPolicy_detStationaryPolicy d), rfl⟩
    by_cases h13 : θ ≤ 1 / 3
    · let d : Fin 3 → Fin 3 := fun s ↦ if s = 0 then 0 else 1
      refine le_trans ?_ (hsup_ge d)
      rw [hval_formula (isStationaryPolicy_detStationaryPolicy d) ⟨hθ₀, hθ₁⟩]
      simp only [Fin.sum_univ_three, μ, d, detStationaryPolicy_apply, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, sub_zero, mul_one, div_one]
      have hden : 0 < 1 - (1 / 2 : ℝ) * θ := by linarith
      have hstep : -(12 / 5 : ℝ) ≤ -(3 - 1) / (1 - (1 / 2 : ℝ) * θ) := by
        rw [le_div_iff₀ hden]; linarith
      linarith
    · by_cases h23 : θ ≤ 2 / 3
      · let d : Fin 3 → Fin 3 := fun _ ↦ 0
        refine le_trans ?_ (hsup_ge d)
        rw [hval_formula (isStationaryPolicy_detStationaryPolicy d) ⟨hθ₀, hθ₁⟩]
        simp only [Fin.sum_univ_three, μ, d, detStationaryPolicy_apply_self, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, mul_zero, add_zero, mul_one]
        have hsec : ∀ x : ℝ, 1 / 3 ≤ x → x ≤ 2 / 3 →
            -(9 / 5 : ℝ) - (9 / 5) * x ≤ -(3 - 1) / (1 - (1 / 2) * x) := fun x hx0 hx1 ↦ by
          have hd : 0 < 1 - (1 / 2 : ℝ) * x := by linarith
          rw [le_div_iff₀ hd]; nlinarith
        linarith [hsec θ (by linarith) h23, hsec (1 - θ) (by linarith) (by linarith)]
      · let d : Fin 3 → Fin 3 := fun s ↦ if s = 1 then 0 else 1
        refine le_trans ?_ (hsup_ge d)
        rw [hval_formula (isStationaryPolicy_detStationaryPolicy d) ⟨hθ₀, hθ₁⟩]
        simp only [Fin.sum_univ_three, μ, d, detStationaryPolicy_apply, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          mul_zero, zero_mul, add_zero, sub_zero, mul_one, div_one]
        have hden1 : 0 < 1 - (1 / 2 : ℝ) * (1 - θ) := by linarith
        have hstep : -(12 / 5 : ℝ) ≤ -(3 - 1) / (1 - (1 / 2 : ℝ) * (1 - θ)) := by
          rw [le_div_iff₀ hden1]; linarith
        linarith
  have hgap : sSup ((fun π ↦ sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) '' Ps)) ''
      stationaryPolicySet (Fin 3) (Fin 3)) < sInf ((fun P ↦ sSup ((fun π ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) ''
      stationaryPolicySet (Fin 3) (Fin 3))) '' Ps) := by linarith
  have hnotSSP : ¬ HasWeakSSSP Ps := fun hSSP ↦
    hgap.ne (sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible
      hPs_ne hc hconv hPs_ker (hSSP.isWeaklySDPCompatible hPs_ne hPs_ker) r₀ hγ₀ hγ₁ hμ).2.symm
  exact ⟨Ps, r₀, μ, hPs_ne, hc, hconv, hPs_ker, hμ, hnotSSP, hgap⟩
end SeparationAndSharpness

end ProbabilityTheory
