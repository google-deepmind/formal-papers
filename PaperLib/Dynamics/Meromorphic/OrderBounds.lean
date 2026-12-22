module

public import PaperLib.Dynamics.Meromorphic.PoleGeometry

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pole Infinitude, Nevanlinna Order, and Bergweiler–Kotus Critical-Exponent Bounds

This module connects the pole distribution and pole-series critical exponents of meromorphic maps
$f : \mathbb{C} \to \mathbb{C}$ in the Eremenko–Lyubich class $\mathcal{B}$ to Nevanlinna value
distribution theory and Nevanlinna order of growth:

1. **Pole infinitude and transcendence**:
   - Every meromorphic function on $\mathbb{C}$ with infinitely many poles is transcendental
     (`Dynamics.isTranscendental_of_infinite_meromorphicPoles`).
   - **Iversen's pole-infinitude theorem for class $\mathcal{B}$**
     (`Dynamics.infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty`): every
     transcendental meromorphic function $f \in \mathcal{B}$ for which $\infty$ is not a
     meromorphic asymptotic value has infinitely many poles; contrapositively, any transcendental
     $f \in \mathcal{B}$ with finitely many poles — and in particular every transcendental entire
     function in class $\mathcal{B}$ — admits $\infty$ as a meromorphic asymptotic value
     (`Dynamics.isMeromorphicAsymptoticValue_infty_of_inClassB_of_finite_poles`,
     `Dynamics.isMeromorphicAsymptoticValue_infty_of_differentiable_of_inClassB`).
2. **Pole convergence exponent and dyadic-shell summability**:
   - Whenever $0 \le \rho < \sigma$ and `ValueDistribution.HasOrderLE f ρ`, both the weighted
     series $\sum_{a \in \mathcal{P}(f) \setminus \{0\}} m_f(a)\,|a|^{-\sigma}$ and the unweighted
     series $\sum_{a \in \mathcal{P}(f) \setminus \{0\}} |a|^{-\sigma}$ converge
     (`Dynamics.summable_poleMultiplicity_mul_norm_rpow_neg_of_hasOrderLE`,
     `Dynamics.summable_norm_rpow_neg_of_hasOrderLE`).
   - Conversely, divergence of $\sum_{a \in \mathcal{P}(f) \setminus \{0\}} |a|^{-\sigma}$ forces
     `ENNReal.ofReal σ ≤ ValueDistribution.nevanlinnaOrder f`
     (`Dynamics.le_nevanlinnaOrder_of_not_summable_norm_rpow_neg`), and divergence for all
     $\sigma > 0$ forces infinite Nevanlinna order
     (`Dynamics.nevanlinnaOrder_eq_top_of_forall_not_summable_norm_rpow_neg`).
3. **Bergweiler–Kotus critical-exponent inequality**:
   - Via Young/Hölder conjugation at $p = 2 / t$, $q = 2 / (2 - t)$ combining the universal class-
     $\mathcal{B}$ logarithmic area bound `Dynamics.summable_poleScale_div_norm_mul_log_sq` with
     dyadic-shell pole summability, for every $f \in \mathcal{B}$, $S \subseteq \mathcal{P}(f)$,
     $\mu \ge 1$, and `HasOrderLE f ρ` ($0 \le \rho$), `Dynamics.poleSeriesSummable f S μ t` holds
     for every $t > \frac{2 \mu \rho}{2 + \mu \rho}$ (`Dynamics.poleSeriesSummable_of_hasOrderLE`).
   - Consequently $\delta(f, S, \mu) \le \frac{2 \mu \rho}{2 + \mu \rho}$ when $S$ is infinite
     (`Dynamics.poleSeriesCriticalExponentOn_le_of_hasOrderLE`), yielding the Bergweiler–Kotus
     bounds on $\delta(f)$ and $\delta_M(f)$ both for explicit order bounds $\rho$ and for
     `(ValueDistribution.nevanlinnaOrder f).toReal` under finite Nevanlinna order.

## Main declarations

* `Dynamics.isTranscendental_of_infinite_meromorphicPoles`,
  `Dynamics.infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty`,
  `Dynamics.isMeromorphicAsymptoticValue_infty_of_inClassB_of_finite_poles`,
  `Dynamics.isMeromorphicAsymptoticValue_infty_of_differentiable_of_inClassB`
* `Dynamics.summable_poleMultiplicity_mul_norm_rpow_neg_of_hasOrderLE`,
  `Dynamics.summable_norm_rpow_neg_of_hasOrderLE`,
  `Dynamics.le_nevanlinnaOrder_of_not_summable_norm_rpow_neg`,
  `Dynamics.nevanlinnaOrder_eq_top_of_forall_not_summable_norm_rpow_neg`
* `Dynamics.poleSeriesSummable_of_hasOrderLE`,
  `Dynamics.poleSeriesCriticalExponentOn_le_of_hasOrderLE`,
  `Dynamics.poleSeriesCriticalExponent_le_of_hasOrderLE`,
  `Dynamics.poleSeriesCriticalExponent_le_of_not_asymptoticValue_infty`,
  `Dynamics.poleSeriesCriticalExponentLE_le_of_hasOrderLE`,
  `Dynamics.poleSeriesCriticalExponentLE_le_bound_of_hasOrderLE`,
  `Dynamics.poleSeriesCriticalExponent_le_of_isFiniteNevanlinnaOrder`,
  `Dynamics.poleSeriesCriticalExponent_le_of_not_asymptoticValue_infty_finiteOrder`,
  `Dynamics.poleSeriesCriticalExponentLE_le_of_isFiniteNevanlinnaOrder`,
  `Dynamics.poleSeriesCriticalExponentLE_le_bound_of_isFiniteNevanlinnaOrder`,
  `Dynamics.poleSeriesCriticalExponent_eq_zero_of_nevanlinnaOrder_eq_zero`,
  `Dynamics.poleSeriesCriticalExponentLE_eq_zero_of_nevanlinnaOrder_eq_zero`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal NNReal

/-! ### Section 3.1: Pole Infinitude and Transcendence Bridges -/

section PoleInfinitudeAndTranscendence

/-- Every globally complex-differentiable (entire) map has empty pole set. -/
@[simp]
theorem _root_.Differentiable.meromorphicPoles_eq_empty {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    meromorphicPoles f = ∅ := by
  ext z
  have han : AnalyticAt ℂ f z := hf.differentiableOn.analyticAt Filter.univ_mem
  simp [mem_meromorphicPoles_iff, poleMultiplicity_eq_zero_of_analyticAt han]

private lemma sum_poleMultiplicity_le_unintegratedCounting (f : ℂ → ℂ) (r : ℝ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ∈ Metric.closedBall (0 : ℂ) r) :
    ∑ z ∈ s, (poleMultiplicity f z : ℝ) ≤ unintegratedCounting f r := by
  classical
  have hfin : {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
    refine (finite_meromorphicPoles_inter_closedBall f r).subset fun z hz ↦ ?_
    exact ⟨mem_meromorphicPoles_iff.mpr hz.2, hz.1⟩
  let t : Finset ℂ := s ∪ hfin.toFinset
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ (t := t.filter
      (· ∈ Metric.closedBall (0 : ℂ) r))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (hfin.mem_toFinset.mpr
        ⟨hz.1, Nat.pos_of_ne_zero fun h0 ↦ hz.2 (by simp [h0])⟩), hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ hz, hs z hz⟩) (fun _ _ _ ↦ Nat.cast_nonneg _)

private lemma exists_radius_unintegratedCounting_ge_of_infinite {f : ℂ → ℂ}
    (hinf : (meromorphicPoles f).Infinite) (K : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ (K + 1 : ℝ) ≤ unintegratedCounting f R := by
  classical
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (K + 1)
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let R : ℝ := max 1 ((s.image (‖·‖)).max' (hs_ne.image _))
  have h1_le_R : 1 ≤ R := le_max_left _ _
  have hs_ball : ∀ z ∈ s, z ∈ Metric.closedBall (0 : ℂ) R := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact (Finset.le_max' (s.image (‖·‖)) ‖z‖ (Finset.mem_image_of_mem _ hz)).trans
      (le_max_right _ _)
  refine ⟨R, h1_le_R, ?_⟩
  calc (K + 1 : ℝ) = ((K + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ = ∑ _ ∈ s, (1 : ℝ) := by rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        exact Nat.one_le_cast.mpr (mem_meromorphicPoles_iff.mp (hs_sub hz))
    _ ≤ unintegratedCounting f R := sum_poleMultiplicity_le_unintegratedCounting f R s hs_ball

private lemma half_mul_unintegratedCounting_mul_log_le_characteristic (f : ℂ → ℂ) {R r : ℝ}
    (hR : 1 ≤ R) (hrR : R ^ 2 ≤ r) :
    1 / 2 * unintegratedCounting f R * Real.log r ≤ characteristic f ⊤ r := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  have hR_le_r : R ≤ r := hR_le_sq.trans hrR
  have hr_pos : 0 < r := hR_pos.trans_le hR_le_r
  have hlog_half : 1 / 2 * Real.log r ≤ Real.log (r / R) := by
    have hlog_sq : 2 * Real.log R ≤ Real.log r := by
      have h := Real.log_le_log (sq_pos_of_pos hR_pos) hrR
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    rw [Real.log_div hr_pos.ne' hR_pos.ne']
    linarith
  have hstep1 : 1 / 2 * unintegratedCounting f R * Real.log r ≤
      unintegratedCounting f R * Real.log (r / R) := by
    have hnn : 0 ≤ unintegratedCounting f R := unintegratedCounting_nonneg f R
    calc 1 / 2 * unintegratedCounting f R * Real.log r
        = unintegratedCounting f R * (1 / 2 * Real.log r) := by ring
      _ ≤ unintegratedCounting f R * Real.log (r / R) := mul_le_mul_of_nonneg_left hlog_half hnn
  have hstep2 := unintegratedCounting_mul_log_div_le_logCounting_sub f hR_pos hR_le_r
  have hN_nonneg : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR
  have hN_le_T : logCounting f ⊤ r ≤ characteristic f ⊤ r :=
    le_add_of_nonneg_left (proximity_nonneg r)
  linarith

/-- **Pole infinitude implies transcendence.** Every meromorphic function `f` on `ℂ` with infinitely
many poles is transcendental (`ValueDistribution.IsTranscendental f`). -/
theorem isTranscendental_of_infinite_meromorphicPoles {f : ℂ → ℂ} (hf : Meromorphic f)
    (hinf : (meromorphicPoles f).Infinite) :
    ValueDistribution.IsTranscendental f := by
  rw [isTranscendental_def]
  obtain ⟨R₀, hR₀_ge1, hR₀_count⟩ := exists_radius_unintegratedCounting_ge_of_infinite hinf 0
  have hev_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ r := by
    filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) (R₀ ^ 2))] with r hr
    have hlog_ge1 : 1 ≤ Real.log r := by
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      simpa using Real.log_le_log he_pos ((le_max_left _ _).trans hr)
    have hchar := half_mul_unintegratedCounting_mul_log_le_characteristic f hR₀_ge1
      ((le_max_right _ _).trans hr)
    have hcount1 : (1 : ℝ) ≤ unintegratedCounting f R₀ := by simpa using hR₀_count
    nlinarith
  refine ⟨hf, hev_pos, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  obtain ⟨R_K, hRK_ge1, hRK_count⟩ := exists_radius_unintegratedCounting_ge_of_infinite hinf K
  refine ⟨max (Real.exp 1) (R_K ^ 2), fun r hr ↦ ?_⟩
  have hr_exp : Real.exp 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := (Real.exp_pos 1).trans_le hr_exp
  have hlog_ge1 : 1 ≤ Real.log r := by
    simpa using Real.log_le_log (Real.exp_pos 1) hr_exp
  have hchar := half_mul_unintegratedCounting_mul_log_le_characteristic f hRK_ge1
    ((le_max_right _ _).trans hr)
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hlow : 1 / 2 * (K + 1 : ℝ) * Real.log r ≤ characteristic f ⊤ r := by
    have h1 : 1 / 2 * (K + 1 : ℝ) * Real.log r ≤
        1 / 2 * unintegratedCounting f R_K * Real.log r := by nlinarith
    exact h1.trans hchar
  have hT_pos : 0 < characteristic f ⊤ r := lt_of_lt_of_le (by positivity) hlow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) hT_pos.le)]
  have hquot_le : Real.log r / characteristic f ⊤ r ≤ 2 / (K + 1 : ℝ) := by
    rw [div_le_div_iff₀ hT_pos hK1_pos]
    linarith
  have h2_lt : 2 / (K + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hK1_pos]
    have h2ε : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    linarith
  exact hquot_le.trans_lt h2_lt

/-- **Iversen's pole-infinitude theorem for class $\mathcal{B}$.** Every transcendental meromorphic
function `f ∈ B` for which `∞` is not a meromorphic asymptotic value has infinitely many poles. -/
theorem infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    (hav : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    (meromorphicPoles f).Infinite := by
  by_contra hnot_inf
  have hfin : (meromorphicPoles f).Finite := Set.not_infinite.mp hnot_inf
  obtain ⟨R₀, hR₀_pos, _, hS_cl⟩ := hfB.exists_radius_finiteSingularValues_subset_ball
  let R : ℝ := max R₀ 1
  have hR₀_le_R : R₀ ≤ R := le_max_left _ _
  have h1_le_R : 1 ≤ R := le_max_right _ _
  have hexh := meroExteriorPreimage_eq_biUnion_poleTract hfB hav hR₀_pos hS_cl hR₀_le_R
  have hW_bdd : Bornology.IsBounded (meroExteriorPreimage f R) := by
    rw [hexh, Bornology.isBounded_biUnion hfin]
    exact fun a ha ↦ isBounded_poleTract hfB hR₀_pos hS_cl ha hR₀_le_R
  obtain ⟨r₀, hr₀_sub⟩ := hW_bdd.subset_closedBall (0 : ℂ)
  let r₁ : ℝ := max 1 (max r₀ 0)
  have hcod : f =ᶠ[Filter.codiscrete ℂ] meroEval f := by
    rw [meroEval_def]
    exact toMeromorphicNFOn_eqOn_codiscrete hfB.meromorphicOn
  obtain ⟨C, hC_nonneg, hC_bdd⟩ :=
    unintegratedCounting_bdd_of_finite (by simpa [meromorphicPoles_def] using hfin)
  have hprox_bdd : ∀ r : ℝ, r₁ < r → proximity (meroEval f) ⊤ r ≤ posLog R := by
    intro r hr
    have hr_pos : 0 < r := (zero_lt_one.trans_le (le_max_left _ _)).trans hr
    rw [proximity_top]
    have hm_eval : Meromorphic (meroEval f) :=
      fun z ↦ (meromorphicNFOn_meroEval f).meromorphicOn z (mem_univ z)
    have hint := hm_eval.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
    refine circleAverage_mono_on_of_le_circle hint fun z hz ↦ ?_
    have hz_norm : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
    have hz_not_W : z ∉ meroExteriorPreimage f R := fun hzW ↦ by
      have hz_le : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp (hr₀_sub hzW)
      have hr₀_le : r₀ ≤ r₁ := (le_max_left r₀ 0).trans (le_max_right 1 _)
      linarith
    have hz_le_R : ‖meroEval f z‖ ≤ R :=
      not_lt.mp (not_or.mp ((mem_meroExteriorPreimage_iff (f := f)).not.mp hz_not_W)).2
    exact posLog_le_posLog (by linarith [norm_nonneg (meroEval f z)]) hz_le_R
  let K : ℝ := |posLog R + logCounting f ⊤ 1| + C + 1
  have hK_pos : 0 < K := by positivity
  have hchar_le : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ K * Real.log r := by
    filter_upwards [Filter.eventually_ge_atTop (max (r₁ + 1) (Real.exp 1))] with r hr
    have hr_gt_r₁ : r₁ < r := by linarith [le_max_left (r₁ + 1) (Real.exp 1)]
    have hr_ge1 : 1 ≤ r := (le_max_left 1 _).trans hr_gt_r₁.le
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
    have hlog_ge1 : 1 ≤ Real.log r := by
      simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hr)
    have hchar_eq : characteristic f ⊤ r =
        proximity (meroEval f) ⊤ r + logCounting f ⊤ r := by
      rw [characteristic_congr_codiscrete hcod hr_pos.ne']
      change proximity (meroEval f) ⊤ r + logCounting (meroEval f) ⊤ r = _
      rw [logCounting_congr_codiscrete hcod]
    have hN_sub := logCounting_sub_le_unintegratedCounting_mul_log_div f one_pos hr_ge1
    rw [div_one] at hN_sub
    have hN_le : logCounting f ⊤ r ≤ logCounting f ⊤ 1 + C * Real.log r := by
      have hmul : unintegratedCounting f r * Real.log r ≤ C * Real.log r :=
        mul_le_mul_of_nonneg_right (hC_bdd r) (by linarith)
      linarith
    have hm_le := hprox_bdd r hr_gt_r₁
    have hconst_le : posLog R + logCounting f ⊤ 1 ≤
        |posLog R + logCounting f ⊤ 1| * Real.log r :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog_ge1)
    rw [hchar_eq]
    dsimp [K]
    nlinarith
  have hev_low : ∀ᶠ r : ℝ in atTop, K⁻¹ ≤ Real.log r / characteristic f ⊤ r := by
    filter_upwards [(isTranscendental_def f).mp hf_tr |>.2.1, hchar_le] with r hT_pos hT_le
    rw [inv_eq_one_div, div_le_div_iff₀ hK_pos hT_pos, one_mul, mul_comm]
    exact hT_le
  have hev_lt : ∀ᶠ r : ℝ in atTop, Real.log r / characteristic f ⊤ r < K⁻¹ :=
    ((isTranscendental_def f).mp hf_tr).2.2.eventually (gt_mem_nhds (inv_pos.mpr hK_pos))
  obtain ⟨r, hge, hlt⟩ := (hev_low.and hev_lt).exists
  exact hlt.not_ge hge

/-- Contrapositive of Iversen's pole-infinitude theorem: every transcendental meromorphic function
`f ∈ B` with finitely many poles admits `∞` as a meromorphic asymptotic value. -/
theorem isMeromorphicAsymptoticValue_infty_of_inClassB_of_finite_poles {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    (hfin : (meromorphicPoles f).Finite) :
    IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) := by
  by_contra hav
  exact infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty hf_tr hfB hav hfin

/-- **Iversen's theorem for entire functions in class $\mathcal{B}$.** Every transcendental entire
function belonging to the Eremenko–Lyubich class $\mathcal{B}$ admits `∞` as a meromorphic
asymptotic value. -/
theorem isMeromorphicAsymptoticValue_infty_of_differentiable_of_inClassB {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_tr : ValueDistribution.IsTranscendental f)
    (hfB : InClassB f) :
    IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) :=
  isMeromorphicAsymptoticValue_infty_of_inClassB_of_finite_poles hf_tr hfB
    (by simp [hf_diff.meromorphicPoles_eq_empty])

end PoleInfinitudeAndTranscendence

/-! ### Section 3.2: Pole Convergence Exponent and Dyadic-Shell Summability -/

section PoleConvergenceExponent

/-- **Multiplicity-weighted dyadic-shell pole summability.** If `0 ≤ ρ < σ` and
`ValueDistribution.HasOrderLE f ρ`, then
`∑_{a ∈ P(f) \ {0}} poleMultiplicity f a * ‖a‖ ^ (-σ)` is summable. -/
theorem summable_poleMultiplicity_mul_norm_rpow_neg_of_hasOrderLE {f : ℂ → ℂ} {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hord : ValueDistribution.HasOrderLE f ρ) (hρσ : ρ < σ) :
    Summable fun a : ↥(meromorphicPoles f \ {0}) ↦
      (poleMultiplicity f (a : ℂ) : ℝ) * ‖(a : ℂ)‖ ^ (-σ) := by
  classical
  have hσ_pos : 0 < σ := hρ.trans_lt hρσ
  let ρ' : ℝ := (ρ + σ) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt_σ : ρ' < σ := by dsimp [ρ']; linarith
  have hρ'_pos : 0 < ρ' := hρ.trans_lt hρ_lt_ρ'
  obtain ⟨M, hM_pos, hM_bound⟩ := (hasOrderLE_iff.mp hord ρ' hρ_lt_ρ').exists_pos
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hM_bound.bound
  let R₀ : ℝ := max 1 R₁
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge1
  have hchar_bound : ∀ r : ℝ, R₀ ≤ r → characteristic f ⊤ r ≤ M * r ^ ρ' := fun r hr ↦ by
    have hr1 : 1 ≤ r := hR₀_ge1.trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hb := hR₁ r ((le_max_right 1 R₁).trans hr)
    rwa [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le ρ')] at hb
  let P₀ : Set ℂ := meromorphicPoles f \ {0}
  let P_far : Set ℂ := {a ∈ P₀ | 1 ≤ ‖a‖}
  let g_term : ℂ → ℝ := fun a ↦ (poleMultiplicity f a : ℝ) * ‖a‖ ^ (-σ)
  have hg_nonneg : ∀ a : ℂ, 0 ≤ g_term a := fun a ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg a) _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let shellIdx : ↥P_far → ℕ := fun a ↦ ⌊Real.log ‖(a : ℂ)‖ / Real.log 2⌋₊
  have hshell_bounds : ∀ a : ↥P_far,
      (2 : ℝ) ^ shellIdx a ≤ ‖(a : ℂ)‖ ∧ ‖(a : ℂ)‖ < (2 : ℝ) ^ (shellIdx a + 1) := by
    intro a
    have ha1 : 1 ≤ ‖(a : ℂ)‖ := a.property.2
    have ha_pos : 0 < ‖(a : ℂ)‖ := zero_lt_one.trans_le ha1
    have hquot_nonneg : 0 ≤ Real.log ‖(a : ℂ)‖ / Real.log 2 :=
      div_nonneg (Real.log_nonneg ha1) hlog2_pos.le
    have hfl_le : (shellIdx a : ℝ) * Real.log 2 ≤ Real.log ‖(a : ℂ)‖ :=
      (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hquot_nonneg)
    have hlt_fl : Real.log ‖(a : ℂ)‖ < ((shellIdx a : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨?_, ?_⟩
    · have hexp := Real.exp_le_exp.mpr hfl_le
      rwa [Real.exp_log ha_pos, mul_comm, Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast] at hexp
    · have hexp := Real.exp_lt_exp.mpr hlt_fl
      have hcast : ((shellIdx a : ℝ) + 1) = ((shellIdx a + 1 : ℕ) : ℝ) := by push_cast; rfl
      rwa [Real.exp_log ha_pos, mul_comm, Real.exp_mul, Real.exp_log two_pos, hcast,
        Real.rpow_natCast] at hexp
  let q₁ : ℝ := (2 : ℝ) ^ (-σ)
  let q₂ : ℝ := (2 : ℝ) ^ (ρ' - σ)
  have hq₁_nonneg : 0 ≤ q₁ := Real.rpow_nonneg zero_le_two _
  have hq₂_nonneg : 0 ≤ q₂ := Real.rpow_nonneg zero_le_two _
  have hq₁_lt1 : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσ_pos)
  have hq₂_lt1 : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hρ'_lt_σ)
  let C₁ : ℝ := M / Real.log 2 * R₀ ^ ρ'
  let C₂ : ℝ := M / Real.log 2 * (2 : ℝ) ^ (2 * ρ')
  have hC₁_nonneg : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let h_maj : ℕ → ℝ := fun k ↦ C₁ * q₁ ^ k + C₂ * q₂ ^ k
  have h_maj_nonneg : ∀ k : ℕ, 0 ≤ h_maj k := fun k ↦
    add_nonneg (mul_nonneg hC₁_nonneg (pow_nonneg hq₁_nonneg k))
      (mul_nonneg hC₂_nonneg (pow_nonneg hq₂_nonneg k))
  have h_maj_sum : Summable h_maj :=
    ((summable_geometric_of_lt_one hq₁_nonneg hq₁_lt1).mul_left C₁).add
      ((summable_geometric_of_lt_one hq₂_nonneg hq₂_lt1).mul_left C₂)
  have hfiber_le : ∀ (u : Finset ↥P_far) (k : ℕ),
      ∑ a ∈ u.filter (fun x ↦ shellIdx x = k), g_term (a : ℂ) ≤ h_maj k := by
    intro u k
    let uk := u.filter (fun x ↦ shellIdx x = k)
    have hpt_le : ∀ a ∈ uk,
        g_term (a : ℂ) ≤ (poleMultiplicity f (a : ℂ) : ℝ) * ((2 : ℝ) ^ k) ^ (-σ) := by
      intro a ha
      have hk_eq : shellIdx a = k := (Finset.mem_filter.mp ha).2
      have ha_low : (2 : ℝ) ^ k ≤ ‖(a : ℂ)‖ := hk_eq ▸ (hshell_bounds a).1
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) ha_low (neg_nonpos.mpr hσ_pos.le))
        (Nat.cast_nonneg _)
    have hsum_step1 : ∑ a ∈ uk, g_term (a : ℂ) ≤
        (∑ a ∈ uk, (poleMultiplicity f (a : ℂ) : ℝ)) * ((2 : ℝ) ^ k) ^ (-σ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hpt_le
    let rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk_ge1 : 1 ≤ rk := one_le_pow₀ one_le_two
    have hrk_pos : 0 < rk := zero_lt_one.trans_le hrk_ge1
    have huk_count : ∑ a ∈ uk, (poleMultiplicity f (a : ℂ) : ℝ) ≤ unintegratedCounting f rk := by
      have himg : ∑ a ∈ uk, (poleMultiplicity f (a : ℂ) : ℝ) =
          ∑ z ∈ uk.image Subtype.val, (poleMultiplicity f z : ℝ) :=
        (Finset.sum_image (f := fun z ↦ (poleMultiplicity f z : ℝ))
          fun _ _ _ _ h ↦ Subtype.ext h).symm
      rw [himg]
      refine sum_poleMultiplicity_le_unintegratedCounting f rk _ fun z hz ↦ ?_
      obtain ⟨a, ha_uk, rfl⟩ := Finset.mem_image.mp hz
      have hk_eq : shellIdx a = k := (Finset.mem_filter.mp ha_uk).2
      exact mem_closedBall_zero_iff.mpr (hk_eq ▸ (hshell_bounds a).2).le
    let Rk : ℝ := max R₀ ((2 : ℝ) ^ (k + 2))
    have h2rk_le : 2 * rk ≤ Rk := by
      have heq : 2 * rk = (2 : ℝ) ^ (k + 2) := by dsimp [rk]; ring
      rw [heq]; exact le_max_right _ _
    have hrk_le_Rk : rk ≤ Rk := (by linarith : rk ≤ 2 * rk).trans h2rk_le
    have hlog2_le : Real.log 2 ≤ Real.log (Rk / rk) :=
      Real.log_le_log two_pos ((le_div_iff₀ hrk_pos).mpr h2rk_le)
    have hcount_log : unintegratedCounting f rk * Real.log 2 ≤ characteristic f ⊤ Rk := by
      have h1 : unintegratedCounting f rk * Real.log 2 ≤
          unintegratedCounting f rk * Real.log (Rk / rk) :=
        mul_le_mul_of_nonneg_left hlog2_le (unintegratedCounting_nonneg f rk)
      have h2 := unintegratedCounting_mul_log_div_le_logCounting_sub f hrk_pos hrk_le_Rk
      have h3 : 0 ≤ logCounting f ⊤ rk := logCounting_nonneg hrk_ge1
      have h4 : logCounting f ⊤ Rk ≤ characteristic f ⊤ Rk :=
        le_add_of_nonneg_left (proximity_nonneg Rk)
      linarith
    have hRk_rpow_le : Rk ^ ρ' ≤ R₀ ^ ρ' + ((2 : ℝ) ^ (k + 2)) ^ ρ' := by
      rcases max_cases R₀ ((2 : ℝ) ^ (k + 2)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · dsimp [Rk]; rw [hmax]; linarith [Real.rpow_pos_of_pos (by positivity :
          0 < (2 : ℝ) ^ (k + 2)) ρ']
      · dsimp [Rk]; rw [hmax]; linarith [Real.rpow_pos_of_pos hR₀_pos ρ']
    have hcount_le : unintegratedCounting f rk ≤
        M / Real.log 2 * (R₀ ^ ρ' + ((2 : ℝ) ^ (k + 2)) ^ ρ') := by
      have hT_le : unintegratedCounting f rk * Real.log 2 ≤
          M * (R₀ ^ ρ' + ((2 : ℝ) ^ (k + 2)) ^ ρ') :=
        hcount_log.trans ((hchar_bound Rk (le_max_left _ _)).trans
          (mul_le_mul_of_nonneg_left hRk_rpow_le hM_pos.le))
      have hdiv := (le_div_iff₀ hlog2_pos).mpr hT_le
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    have hq₁_pow : ((2 : ℝ) ^ k) ^ (-σ) = q₁ ^ k := by
      dsimp [q₁]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hprod_q₂ : ((2 : ℝ) ^ (k + 2)) ^ ρ' * ((2 : ℝ) ^ k) ^ (-σ) =
        (2 : ℝ) ^ (2 * ρ') * q₂ ^ k := by
      dsimp [q₂]
      rw [← Real.rpow_natCast (2 : ℝ) (k + 2), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos, ← Real.rpow_natCast (q₂),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    calc ∑ a ∈ uk, g_term (a : ℂ)
        ≤ (∑ a ∈ uk, (poleMultiplicity f (a : ℂ) : ℝ)) * ((2 : ℝ) ^ k) ^ (-σ) := hsum_step1
      _ ≤ unintegratedCounting f rk * ((2 : ℝ) ^ k) ^ (-σ) :=
          mul_le_mul_of_nonneg_right huk_count (Real.rpow_nonneg (by positivity) _)
      _ ≤ M / Real.log 2 * (R₀ ^ ρ' + ((2 : ℝ) ^ (k + 2)) ^ ρ') * ((2 : ℝ) ^ k) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hcount_le (Real.rpow_nonneg (by positivity) _)
      _ = M / Real.log 2 * R₀ ^ ρ' * (((2 : ℝ) ^ k) ^ (-σ)) +
            M / Real.log 2 * (((2 : ℝ) ^ (k + 2)) ^ ρ' * ((2 : ℝ) ^ k) ^ (-σ)) := by ring
      _ = h_maj k := by rw [hprod_q₂, hq₁_pow]; dsimp [h_maj, C₁, C₂]; ring
  have hsum_far : Summable (fun a : ↥P_far ↦ g_term (a : ℂ)) := by
    refine summable_of_sum_le (fun a ↦ hg_nonneg (a : ℂ)) (c := ∑' k : ℕ, h_maj k) fun u ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := u.image shellIdx)
      (fun a ha ↦ Finset.mem_image_of_mem shellIdx ha)]
    calc ∑ k ∈ u.image shellIdx, ∑ a ∈ u.filter (fun x ↦ shellIdx x = k), g_term (a : ℂ)
        ≤ ∑ k ∈ u.image shellIdx, h_maj k := Finset.sum_le_sum fun k _ ↦ hfiber_le u k
      _ ≤ ∑' k : ℕ, h_maj k := h_maj_sum.sum_le_tsum (u.image shellIdx) fun k _ ↦ h_maj_nonneg k
  have hfin_near : (P₀ \ P_far).Finite := by
    refine (finite_meromorphicPoles_inter_closedBall f 1).subset fun a ⟨haP₀, hnot⟩ ↦
      ⟨haP₀.1, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hgt
    exact hnot ⟨haP₀, le_of_lt (not_le.mp hgt)⟩
  have hsum_far_ind : Summable (P_far.indicator g_term) :=
    summable_subtype_iff_indicator.mp hsum_far
  have hsum_P₀_ind : Summable (P₀.indicator g_term) := by
    refine hsum_far_ind.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine hfin_near.subset fun a ha_neq ↦ ?_
    by_cases ha_P₀ : a ∈ P₀
    · refine ⟨ha_P₀, fun ha_far ↦ ha_neq ?_⟩
      simp [Set.indicator_of_mem ha_P₀, Set.indicator_of_mem ha_far]
    · exfalso; apply ha_neq
      have ha_not_far : a ∉ P_far := fun h ↦ ha_P₀ h.1
      simp [Set.indicator_of_notMem ha_P₀, Set.indicator_of_notMem ha_not_far]
  exact (summable_subtype_iff_indicator.mpr hsum_P₀_ind).congr fun _ ↦ rfl

/-- **Pole convergence-exponent summability above Nevanlinna order.** If `0 ≤ ρ < σ` and
`ValueDistribution.HasOrderLE f ρ`, then `∑_{a ∈ P(f) \ {0}} ‖a‖ ^ (-σ)` is summable. -/
theorem summable_norm_rpow_neg_of_hasOrderLE {f : ℂ → ℂ} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) (hρσ : ρ < σ) :
    Summable fun a : ↥(meromorphicPoles f \ {0}) ↦ ‖(a : ℂ)‖ ^ (-σ) := by
  refine Summable.of_nonneg_of_le (fun a ↦ Real.rpow_nonneg (norm_nonneg (a : ℂ)) _) (fun a ↦ ?_)
    (summable_poleMultiplicity_mul_norm_rpow_neg_of_hasOrderLE hρ hord hρσ)
  have hm_ge1 : (1 : ℝ) ≤ (poleMultiplicity f (a : ℂ) : ℝ) :=
    Nat.one_le_cast.mpr (mem_meromorphicPoles_iff.mp a.property.1)
  exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg (a : ℂ)) _) hm_ge1

/-- **Lower bound on Nevanlinna order from pole-series divergence.** If
`∑_{a ∈ P(f) \ {0}} ‖a‖ ^ (-σ)` is not summable, then
`ENNReal.ofReal σ ≤ ValueDistribution.nevanlinnaOrder f`. -/
theorem le_nevanlinnaOrder_of_not_summable_norm_rpow_neg {f : ℂ → ℂ} {σ : ℝ}
    (hnsum : ¬ Summable fun a : ↥(meromorphicPoles f \ {0}) ↦ ‖(a : ℂ)‖ ^ (-σ)) :
    ENNReal.ofReal σ ≤ ValueDistribution.nevanlinnaOrder f := by
  rw [nevanlinnaOrder_def]
  refine le_sInf ?_
  rintro _ ⟨τ, rfl, hτ⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  exact hnsum (summable_norm_rpow_neg_of_hasOrderLE τ.coe_nonneg hτ (not_le.mp hlt))

/-- **Infinite Nevanlinna order from pole-series divergence at all positive exponents.** If
`∑_{a ∈ P(f) \ {0}} ‖a‖ ^ (-σ)` diverges for every `σ > 0`, then
`ValueDistribution.nevanlinnaOrder f = ⊤`. -/
theorem nevanlinnaOrder_eq_top_of_forall_not_summable_norm_rpow_neg {f : ℂ → ℂ}
    (hnsum : ∀ σ : ℝ, 0 < σ → ¬ Summable fun a : ↥(meromorphicPoles f \ {0}) ↦ ‖(a : ℂ)‖ ^ (-σ)) :
    ValueDistribution.nevanlinnaOrder f = ⊤ := by
  by_contra hne
  lift ValueDistribution.nevanlinnaOrder f to ℝ≥0 using hne with τ hτ
  have hσ_pos : 0 < (τ : ℝ) + 1 := by positivity
  have hle := le_nevanlinnaOrder_of_not_summable_norm_rpow_neg (hnsum ((τ : ℝ) + 1) hσ_pos)
  rw [← hτ, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at hle
  linarith

end PoleConvergenceExponent

/-! ### Section 3.3: Bergweiler–Kotus Critical-Exponent Inequality -/

section BergweilerKotusInequality

private lemma bergweilerKotusBound_mono {ρ x y : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * x * ρ / (2 + x * ρ) ≤ 2 * y * ρ / (2 + y * ρ) := by
  have hdx : 0 < 2 + x * ρ := by positivity
  have hdy : 0 < 2 + y * ρ := by nlinarith
  rw [div_le_div_iff₀ hdx hdy]
  nlinarith

/-- **Bergweiler–Kotus pole-series summability above $\frac{2 \mu \rho}{2 + \mu \rho}$.** For any
`f ∈ B`, any subset `S ⊆ meromorphicPoles f`, any `μ ≥ 1`, any `ρ ≥ 0` with
`ValueDistribution.HasOrderLE f ρ`, and every `t > 2 * μ * ρ / (2 + μ * ρ)`,
`poleSeriesSummable f S μ t` holds. -/
theorem poleSeriesSummable_of_hasOrderLE {f : ℂ → ℂ} (hfB : InClassB f) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {μ : ℕ} (hμ : 1 ≤ μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) {t : ℝ}
    (ht : 2 * (μ : ℝ) * ρ / (2 + (μ : ℝ) * ρ) < t) :
    poleSeriesSummable f S μ t := by
  rcases le_or_gt 2 t with ht2 | ht_lt2
  · exact poleSeriesSummable_of_two_le hfB hS hμ ht2
  · refine poleSeriesSummable_mono_set ?_ hS
    rw [poleSeriesSummable_iff]
    have hμ_pos : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
    have hden_pos : 0 < 2 + (μ : ℝ) * ρ := by positivity
    have hbound_nonneg : 0 ≤ 2 * (μ : ℝ) * ρ / (2 + (μ : ℝ) * ρ) :=
      div_nonneg (by positivity) hden_pos.le
    have ht_pos : 0 < t := hbound_nonneg.trans_lt ht
    have h2_sub_pos : 0 < 2 - t := sub_pos.mpr ht_lt2
    let p : ℝ := 2 / t
    let q : ℝ := 2 / (2 - t)
    have hp_gt1 : 1 < p := (one_lt_div ht_pos).mpr ht_lt2
    have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
    have hq_pos : 0 < q := div_pos two_pos h2_sub_pos
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt1, ?_⟩
      dsimp [p, q]
      field_simp [ht_pos.ne', h2_sub_pos.ne']
      ring
    let α : ℝ := 2 * t / ((μ : ℝ) * (2 - t))
    have hρ_lt_α : ρ < α := by
      dsimp [α]
      rw [lt_div_iff₀ (mul_pos hμ_pos h2_sub_pos)]
      have hmul := (div_lt_iff₀ hden_pos).mp ht
      linarith
    have hα_pos : 0 < α := hρ.trans_lt hρ_lt_α
    let σ : ℝ := (ρ + α) / 2
    have hρ_lt_σ : ρ < σ := by dsimp [σ]; linarith
    have hσ_lt_α : σ < α := by dsimp [σ]; linarith
    let ε : ℝ := α - σ
    have hε_pos : 0 < ε := sub_pos.mpr hσ_lt_α
    let β : ℝ := t * q
    have hβ_pos : 0 < β := mul_pos ht_pos hq_pos
    have hβ_eq : β = (μ : ℝ) * α := by
      dsimp [β, q, α]
      field_simp [hμ_pos.ne', h2_sub_pos.ne']
    let P₀ : Set ℂ := meromorphicPoles f \ {0}
    let P_far : Set ℂ := {a ∈ P₀ | Real.exp 1 ≤ ‖a‖}
    have harea_far : Summable (fun a : ↥P_far ↦
        (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2 / p) :=
      (((summable_poleScale_div_norm_mul_log_sq hfB).comp_injective
        (Set.inclusion_injective (sep_subset _ _))).congr fun _ ↦ rfl).div_const p
    let C_log : ℝ := (β / ε) ^ β
    have hpole_far : Summable (fun a : ↥P_far ↦ C_log * ‖(a : ℂ)‖ ^ (-σ) / q) :=
      ((((summable_norm_rpow_neg_of_hasOrderLE hρ hord hρ_lt_σ).comp_injective
        (Set.inclusion_injective (sep_subset _ _))).congr fun _ ↦ rfl).mul_left C_log).div_const q
    let u_term : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
    have hsum_far : Summable (fun a : ↥P_far ↦ u_term (a : ℂ)) := by
      refine Summable.of_nonneg_of_le
        (fun a ↦ Real.rpow_nonneg
          (div_nonneg (poleScale_nonneg f (a : ℂ)) (Real.rpow_nonneg (norm_nonneg _) _)) _)
        (fun a ↦ ?_) (harea_far.add hpole_far)
      dsimp [u_term]
      have ha_ge_e : Real.exp 1 ≤ ‖(a : ℂ)‖ := a.property.2
      have ha_pos : 0 < ‖(a : ℂ)‖ := (Real.exp_pos 1).trans_le ha_ge_e
      have hlog_ge1 : 1 ≤ Real.log ‖(a : ℂ)‖ := (Real.le_log_iff_exp_le ha_pos).mpr ha_ge_e
      have hlog_pos : 0 < Real.log ‖(a : ℂ)‖ := zero_lt_one.trans_le hlog_ge1
      let X : ℝ := (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ t
      let Y : ℝ := (Real.log ‖(a : ℂ)‖ / ‖(a : ℂ)‖ ^ (1 / (μ : ℝ))) ^ t
      have hX_nonneg : 0 ≤ X :=
        Real.rpow_nonneg (div_nonneg (poleScale_nonneg f (a : ℂ)) (by positivity)) t
      have hY_nonneg : 0 ≤ Y :=
        Real.rpow_nonneg (div_nonneg hlog_pos.le (Real.rpow_nonneg ha_pos.le _)) t
      have hsplit : (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t = X * Y := by
        dsimp [X, Y]
        rw [← Real.mul_rpow (div_nonneg (poleScale_nonneg f (a : ℂ)) (by positivity))
          (div_nonneg hlog_pos.le (Real.rpow_nonneg ha_pos.le _))]
        congr 1
        rw [Real.rpow_add ha_pos, Real.rpow_one]
        field_simp [ha_pos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos ha_pos (1 / (μ : ℝ))).ne']
      have hXp : X ^ p = (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2 := by
        dsimp [X, p]
        rw [← Real.rpow_mul (div_nonneg (poleScale_nonneg f (a : ℂ)) (by positivity)),
          mul_div_cancel₀ _ ht_pos.ne', Real.rpow_two]
      have hYq_le : Y ^ q ≤ C_log * ‖(a : ℂ)‖ ^ (-σ) := by
        have hYq_eq : Y ^ q = (Real.log ‖(a : ℂ)‖) ^ β * ‖(a : ℂ)‖ ^ (-α) := by
          dsimp [Y]
          rw [← Real.rpow_mul (div_nonneg hlog_pos.le (Real.rpow_nonneg ha_pos.le _)),
            Real.div_rpow hlog_pos.le (Real.rpow_nonneg ha_pos.le _),
            ← Real.rpow_mul ha_pos.le, div_eq_mul_inv (Real.log ‖(a : ℂ)‖ ^ (t * q)),
            ← Real.rpow_neg ha_pos.le]
          congr 2
          dsimp [q, α]
          field_simp [hμ_pos.ne', h2_sub_pos.ne']
        have hlog_rpow_le : (Real.log ‖(a : ℂ)‖) ^ β ≤ C_log * ‖(a : ℂ)‖ ^ ε := by
          let η : ℝ := ε / β
          have hη_pos : 0 < η := div_pos hε_pos hβ_pos
          have h1 : Real.log (‖(a : ℂ)‖ ^ η) ≤ ‖(a : ℂ)‖ ^ η :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos η)).trans (by linarith)
          rw [Real.log_rpow ha_pos] at h1
          have hlog_le : Real.log ‖(a : ℂ)‖ ≤ β / ε * ‖(a : ℂ)‖ ^ η := by
            have h2 := (le_div_iff₀' hη_pos).mpr h1
            dsimp [η] at h2 ⊢
            simpa [div_div_eq_mul_div, div_eq_mul_inv, mul_comm, mul_left_comm] using h2
          calc (Real.log ‖(a : ℂ)‖) ^ β
              ≤ (β / ε * ‖(a : ℂ)‖ ^ η) ^ β :=
                Real.rpow_le_rpow hlog_pos.le hlog_le hβ_pos.le
            _ = (β / ε) ^ β * (‖(a : ℂ)‖ ^ η) ^ β :=
                Real.mul_rpow (by positivity) (Real.rpow_nonneg ha_pos.le η)
            _ = C_log * ‖(a : ℂ)‖ ^ ε := by
                rw [← Real.rpow_mul ha_pos.le]
                dsimp [C_log, η]
                rw [div_mul_cancel₀ _ hβ_pos.ne']
        rw [hYq_eq]
        calc (Real.log ‖(a : ℂ)‖) ^ β * ‖(a : ℂ)‖ ^ (-α)
            ≤ (C_log * ‖(a : ℂ)‖ ^ ε) * ‖(a : ℂ)‖ ^ (-α) :=
              mul_le_mul_of_nonneg_right hlog_rpow_le (Real.rpow_nonneg ha_pos.le _)
          _ = C_log * (‖(a : ℂ)‖ ^ ε * ‖(a : ℂ)‖ ^ (-α)) := by ring
          _ = C_log * ‖(a : ℂ)‖ ^ (-σ) := by
              rw [← Real.rpow_add ha_pos]
              congr 2; dsimp [ε]; ring
      rw [hsplit]
      calc X * Y ≤ X ^ p / p + Y ^ q / q :=
            Real.young_inequality_of_nonneg hX_nonneg hY_nonneg hpq
        _ ≤ (poleScale f (a : ℂ) / (‖(a : ℂ)‖ * Real.log ‖(a : ℂ)‖)) ^ 2 / p +
              C_log * ‖(a : ℂ)‖ ^ (-σ) / q := by
            rw [hXp]
            linarith [div_le_div_of_nonneg_right hYq_le hq_pos.le]
    have hfin_near : (P₀ \ P_far).Finite := by
      refine (finite_meromorphicPoles_inter_closedBall f (Real.exp 1)).subset
        fun a ⟨haP₀, hnot⟩ ↦ ⟨haP₀.1, mem_closedBall_zero_iff.mpr ?_⟩
      by_contra hgt
      exact hnot ⟨haP₀, le_of_lt (not_le.mp hgt)⟩
    have hsum_far_ind : Summable (P_far.indicator u_term) :=
      summable_subtype_iff_indicator.mp hsum_far
    have hsum_P₀_ind : Summable (P₀.indicator u_term) := by
      refine hsum_far_ind.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine hfin_near.subset fun a ha_neq ↦ ?_
      by_cases ha_P₀ : a ∈ P₀
      · refine ⟨ha_P₀, fun ha_far ↦ ha_neq ?_⟩
        simp [Set.indicator_of_mem ha_P₀, Set.indicator_of_mem ha_far]
      · exfalso; apply ha_neq
        have ha_not_far : a ∉ P_far := fun h ↦ ha_P₀ h.1
        simp [Set.indicator_of_notMem ha_P₀, Set.indicator_of_notMem ha_not_far]
    exact (summable_subtype_iff_indicator.mpr hsum_P₀_ind).congr fun _ ↦ rfl

/-- **Bergweiler–Kotus critical-exponent inequality on an infinite pole subset.** For any `f ∈ B`,
any infinite subset `S ⊆ meromorphicPoles f`, any `μ ≥ 1`, and any `ρ ≥ 0` with
`ValueDistribution.HasOrderLE f ρ`,
`poleSeriesCriticalExponentOn f S μ ≤ 2 * μ * ρ / (2 + μ * ρ)`. -/
theorem poleSeriesCriticalExponentOn_le_of_hasOrderLE {f : ℂ → ℂ} (hfB : InClassB f)
    {S : Set ℂ} (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hord : ValueDistribution.HasOrderLE f ρ) :
    poleSeriesCriticalExponentOn f S μ ≤ 2 * (μ : ℝ) * ρ / (2 + (μ : ℝ) * ρ) := by
  have hbdd : BddBelow {t : ℝ | poleSeriesSummable f S μ t} :=
    ⟨0, fun t ht ↦ by
      by_contra hlt
      exact hfB.not_poleSeriesSummable_of_nonpos hS_sub hS_inf hμ (le_of_lt (not_le.mp hlt)) ht⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [poleSeriesCriticalExponentOn_def]
  exact csInf_le hbdd
    (poleSeriesSummable_of_hasOrderLE hfB hS_sub hμ hρ hord (lt_add_of_pos_right _ hε))

/-- **Bergweiler–Kotus global critical-exponent inequality.** If `f ∈ B`, `meromorphicPoles f` is
infinite, `{a ∈ meromorphicPoles f | B < poleMultiplicity f a}` is finite for some `B : ℕ`, `0 ≤ ρ`,
and `ValueDistribution.HasOrderLE f ρ`, then
`poleSeriesCriticalExponent f ≤ 2 * M * ρ / (2 + M * ρ)` where
`M = maxPoleMultiplicityLimsup f`. -/
theorem poleSeriesCriticalExponent_le_of_hasOrderLE {f : ℂ → ℂ} (hfB : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) :
    poleSeriesCriticalExponent f ≤
      2 * (maxPoleMultiplicityLimsup f : ℝ) * ρ /
        (2 + (maxPoleMultiplicityLimsup f : ℝ) * ρ) := by
  rw [poleSeriesCriticalExponent_def]
  exact poleSeriesCriticalExponentOn_le_of_hasOrderLE hfB Subset.rfl hinf
    (one_le_maxPoleMultiplicityLimsup hinf hB).1 hρ hord

/-- **Bergweiler–Kotus global critical-exponent inequality for transcendental maps without `∞` as an
asymptotic value.** If `f` is transcendental, `f ∈ B`, `∞` is not a meromorphic asymptotic value of
`f`, `{a ∈ meromorphicPoles f | B < poleMultiplicity f a}` is finite, `0 ≤ ρ`, and
`ValueDistribution.HasOrderLE f ρ`, then
`poleSeriesCriticalExponent f ≤ 2 * M * ρ / (2 + M * ρ)` where `M = maxPoleMultiplicityLimsup f`. -/
theorem poleSeriesCriticalExponent_le_of_not_asymptoticValue_infty {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    (hav : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) :
    poleSeriesCriticalExponent f ≤
      2 * (maxPoleMultiplicityLimsup f : ℝ) * ρ /
        (2 + (maxPoleMultiplicityLimsup f : ℝ) * ρ) :=
  poleSeriesCriticalExponent_le_of_hasOrderLE hfB
    (infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty hf_tr hfB hav) hB hρ hord

/-- **Bergweiler–Kotus truncated critical-exponent inequality (limsup form).** If `f ∈ B`,
`meromorphicPolesLE f M` is infinite, `0 ≤ ρ`, and `ValueDistribution.HasOrderLE f ρ`, then
`poleSeriesCriticalExponentLE f M ≤ 2 * μ * ρ / (2 + μ * ρ)` where
`μ = poleMultiplicityLimsupLE f M`. -/
theorem poleSeriesCriticalExponentLE_le_of_hasOrderLE {f : ℂ → ℂ} (hfB : InClassB f) {M : ℕ}
    (hinf : (meromorphicPolesLE f M).Infinite) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) :
    poleSeriesCriticalExponentLE f M ≤
      2 * (poleMultiplicityLimsupLE f M : ℝ) * ρ /
        (2 + (poleMultiplicityLimsupLE f M : ℝ) * ρ) := by
  rw [poleSeriesCriticalExponentLE_def]
  exact poleSeriesCriticalExponentOn_le_of_hasOrderLE hfB (meromorphicPolesLE_subset f M) hinf
    (poleMultiplicityLimsupLE_spec hinf).1 hρ hord

/-- **Bergweiler–Kotus truncated critical-exponent inequality (truncation-level form).** If `f ∈ B`,
`meromorphicPolesLE f M` is infinite, `0 ≤ ρ`, and `ValueDistribution.HasOrderLE f ρ`, then
`poleSeriesCriticalExponentLE f M ≤ 2 * M * ρ / (2 + M * ρ)`. -/
theorem poleSeriesCriticalExponentLE_le_bound_of_hasOrderLE {f : ℂ → ℂ} (hfB : InClassB f) {M : ℕ}
    (hinf : (meromorphicPolesLE f M).Infinite) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : ValueDistribution.HasOrderLE f ρ) :
    poleSeriesCriticalExponentLE f M ≤ 2 * (M : ℝ) * ρ / (2 + (M : ℝ) * ρ) :=
  (poleSeriesCriticalExponentLE_le_of_hasOrderLE hfB hinf hρ hord).trans
    (bergweilerKotusBound_mono hρ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (poleMultiplicityLimsupLE_spec hinf).2.1))

private lemma hasOrderLE_toReal_nevanlinnaOrder {f : ℂ → ℂ}
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) :
    ValueDistribution.HasOrderLE f (ValueDistribution.nevanlinnaOrder f).toReal := by
  have hlt : ValueDistribution.nevanlinnaOrder f < ⊤ := nevanlinnaOrder_lt_top_iff.mpr hf_ord
  refine (nevanlinnaOrder_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal hlt.ne]

/-- **Bergweiler–Kotus global critical-exponent bound in terms of `nevanlinnaOrder`.** For `f ∈ B`
of finite Nevanlinna order with `(meromorphicPoles f).Infinite` and cofinite multiplicity bound `B`,
`poleSeriesCriticalExponent f ≤ 2 * M * ρ / (2 + M * ρ)` where `M = maxPoleMultiplicityLimsup f` and
`ρ = (ValueDistribution.nevanlinnaOrder f).toReal`. -/
theorem poleSeriesCriticalExponent_le_of_isFiniteNevanlinnaOrder {f : ℂ → ℂ} (hfB : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) :
    poleSeriesCriticalExponent f ≤
      2 * (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
        (2 + (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal) :=
  poleSeriesCriticalExponent_le_of_hasOrderLE hfB hinf hB ENNReal.toReal_nonneg
    (hasOrderLE_toReal_nevanlinnaOrder hf_ord)

/-- **Bergweiler–Kotus global critical-exponent bound for transcendental maps without `∞` as an
asymptotic value (`nevanlinnaOrder` form).** -/
theorem poleSeriesCriticalExponent_le_of_not_asymptoticValue_infty_finiteOrder
    {f : ℂ → ℂ} (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    (hav : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) :
    poleSeriesCriticalExponent f ≤
      2 * (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
        (2 + (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal) :=
  poleSeriesCriticalExponent_le_of_isFiniteNevanlinnaOrder hfB
    (infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty hf_tr hfB hav) hB hf_ord

/-- **Bergweiler–Kotus truncated critical-exponent bound in terms of `nevanlinnaOrder` (limsup
form).** -/
theorem poleSeriesCriticalExponentLE_le_of_isFiniteNevanlinnaOrder {f : ℂ → ℂ} (hfB : InClassB f)
    {M : ℕ} (hinf : (meromorphicPolesLE f M).Infinite)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) :
    poleSeriesCriticalExponentLE f M ≤
      2 * (poleMultiplicityLimsupLE f M : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
        (2 + (poleMultiplicityLimsupLE f M : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal) :=
  poleSeriesCriticalExponentLE_le_of_hasOrderLE hfB hinf ENNReal.toReal_nonneg
    (hasOrderLE_toReal_nevanlinnaOrder hf_ord)

/-- **Bergweiler–Kotus truncated critical-exponent bound in terms of `nevanlinnaOrder`
(truncation-level form).** -/
theorem poleSeriesCriticalExponentLE_le_bound_of_isFiniteNevanlinnaOrder {f : ℂ → ℂ}
    (hfB : InClassB f) {M : ℕ} (hinf : (meromorphicPolesLE f M).Infinite)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f) :
    poleSeriesCriticalExponentLE f M ≤
      2 * (M : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
        (2 + (M : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal) :=
  poleSeriesCriticalExponentLE_le_bound_of_hasOrderLE hfB hinf ENNReal.toReal_nonneg
    (hasOrderLE_toReal_nevanlinnaOrder hf_ord)

/-- Every `f ∈ B` of Nevanlinna order `0` with infinitely many poles of cofinitely bounded
multiplicity has `poleSeriesCriticalExponent f = 0`. -/
theorem poleSeriesCriticalExponent_eq_zero_of_nevanlinnaOrder_eq_zero {f : ℂ → ℂ} (hfB : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite)
    (hord0 : ValueDistribution.nevanlinnaOrder f = 0) :
    poleSeriesCriticalExponent f = 0 := by
  have h0 : ValueDistribution.HasOrderLE f 0 :=
    (nevanlinnaOrder_le_coe_iff (σ := 0)).mp (by simp [hord0])
  have hle := poleSeriesCriticalExponent_le_of_hasOrderLE hfB hinf hB le_rfl h0
  simp only [mul_zero, add_zero, zero_div] at hle
  exact le_antisymm hle (poleSeriesCriticalExponent_mem_Icc hfB hinf hB).1

/-- Every `f ∈ B` of Nevanlinna order `0` with `(meromorphicPolesLE f M).Infinite` has
`poleSeriesCriticalExponentLE f M = 0`. -/
theorem poleSeriesCriticalExponentLE_eq_zero_of_nevanlinnaOrder_eq_zero {f : ℂ → ℂ}
    (hfB : InClassB f) {M : ℕ} (hinf : (meromorphicPolesLE f M).Infinite)
    (hord0 : ValueDistribution.nevanlinnaOrder f = 0) :
    poleSeriesCriticalExponentLE f M = 0 := by
  have h0 : ValueDistribution.HasOrderLE f 0 :=
    (nevanlinnaOrder_le_coe_iff (σ := 0)).mp (by simp [hord0])
  have hle := poleSeriesCriticalExponentLE_le_bound_of_hasOrderLE hfB hinf le_rfl h0
  simp only [mul_zero, add_zero, zero_div] at hle
  exact le_antisymm hle (poleSeriesCriticalExponentLE_mem_Icc hfB hinf).1

end BergweilerKotusInequality

end Dynamics
