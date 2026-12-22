module

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.NestedChance
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.Optimization.Stochastic.ScenarioOptimization.HellySupport
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Campi--Garatti Feasibility Theorem, Epigraph Programs, and Nested Chance Constraints

Measure-theoretic measurable selection and distribution-free finite-sample feasibility guarantees
for convex scenario optimization in namespace `PaperLib.ChanceConstrained`:

- **Carathéodory joint measurability and violation probability measurability**
  (`PaperLib.ChanceConstrained.measurable_violationProb`,
  `PaperLib.ChanceConstrained.measurable_satisfiedProb`): in any finite-dimensional real normed
  Borel space `E`, if `z ↦ g z ξ` is continuous for each `ξ` and `ξ ↦ g z ξ` is measurable for
  each `z`, then `z ↦ P.real {ξ | 0 < g z ξ}` and `z ↦ P.real {ξ | g z ξ ≤ 0}` are
  Borel-measurable.
- **Measurable selection without boundedness**
  (`PaperLib.ChanceConstrained.measurable_scenarioOptimizer`): via countable dense approximation on
  compact subsets and radial convexity across sphere boundaries, the unique scenario optimizer
  `zstar : (Fin N → Ξ) → E` is measurable without requiring compactness or boundedness of `Z`.
- **Campi--Garatti distribution-free tail bound and sample complexity**
  (`PaperLib.ChanceConstrained.measureReal_violation_gt_le_scenarioBinomialTail`,
  `PaperLib.ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_satisfied_ge_of_scenarioSampleBound_le`): combining
  finite-pool hypergeometric counting with permutation invariance, Chebyshev concentration, and the
  binomial limit yields the universal bound `PaperLib.ChanceConstrained.scenarioBinomialTail`.
- **Epigraph scenario guarantees**
  (`PaperLib.ChanceConstrained.measurable_epigraphOptimizer`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_violation_gt_le_scenarioBinomialTail`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le`,
  `measureReal_epigraph_marginal_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_satisfied_ge_of_scenarioSampleBound_le`):
  lifting sample-dependent convex objectives `Jtilde : E → Ξ → ℝ` to `E × ℝ` yields
  `(d + 1)`-dimensional joint cost-and-feasibility guarantees (including `d = 0`).
- **Nested Markov-kernel scenario guarantees**
  (`PaperLib.ChanceConstrained.measureReal_nested_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_forall_nested_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_nested_satisfied_ge_of_scenarioBinomialTail_le`):
  combining scenario feasibility bounds on `P_θ ⊗ₘ κ` with Markov-kernel risk splitting yields
  finite-sample guarantees for nested epistemic--aleatoric chance constraints.

## Main results

- `PaperLib.ChanceConstrained.measurable_violationProb`,
  `PaperLib.ChanceConstrained.measurable_satisfiedProb`,
  `PaperLib.ChanceConstrained.measurable_scenarioOptimizer`,
  `PaperLib.ChanceConstrained.existsUnique_isMinOn_tuple_of_succ_le`,
  `PaperLib.ChanceConstrained.measureReal_violation_gt_le_scenarioBinomialTail`,
  `PaperLib.ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_satisfied_ge_of_scenarioSampleBound_le`,
  `PaperLib.ChanceConstrained.measurable_epigraphOptimizer`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_violation_gt_le_scenarioBinomialTail`,
  `PaperLib.ChanceConstrained.measureReal_nested_satisfied_ge_of_scenarioBinomialTail_le`,
  `PaperLib.ChanceConstrained.measureReal_epigraph_nested_satisfied_ge_of_scenarioBinomialTail_le`.

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM J. Optim. 19(3), 1211–1230 (2008), DOI: 10.1137/07069821x.
- M. C. Campi and S. Garatti, *A Sampling-and-Discarding Approach to Chance-Constrained
  Optimization: Feasibility and Optimality*, J. Optim. Theory Appl. 148, 257–280 (2010),
  DOI: 10.1007/s10957-010-9754-6.
* Francesco Micheli, John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain
  dynamics*, arXiv:2207.12517 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace PaperLib.ChanceConstrained


section MeasurableViolation

variable {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of the out-of-sample violation probability
`z ↦ P.real {ξ : Ξ | 0 < g z ξ}` on a finite-dimensional real normed Borel space `E` when `g` is
continuous in `z` and measurable in `ξ`. -/
theorem measurable_violationProb {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ)) :
    Measurable (fun z : E ↦ P.real {ξ : Ξ | 0 < g z ξ}) :=
  (measurable_measure_prodMk_left (ν := P)
    (measurableSet_Ioi.preimage
      (measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas))).ennreal_toReal

/-- Borel measurability of the out-of-sample satisfaction probability
`z ↦ P.real {ξ : Ξ | g z ξ ≤ 0}` on a finite-dimensional real normed Borel space `E` when `g` is
continuous in `z` and measurable in `ξ`. -/
theorem measurable_satisfiedProb {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ)) :
    Measurable (fun z : E ↦ P.real {ξ : Ξ | g z ξ ≤ 0}) :=
  (measurable_measure_prodMk_left (ν := P)
    (measurableSet_Iic.preimage
      (measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas))).ennreal_toReal

end MeasurableViolation

section MeasurableSelectionHelpers

/-- Density of `ℝ` inside `EReal`: any strict inequality `u < v` in `EReal` admits an intermediate
real number `b : ℝ` with `u < (b : EReal)` and `(b : EReal) < v`. -/
private lemma exists_real_btwn_ereal {u v : EReal} (huv : u < v) :
    ∃ b : ℝ, u < (b : EReal) ∧ (b : EReal) < v := by
  induction u using EReal.rec with
  | bot =>
    induction v using EReal.rec with
    | bot => exact (lt_irrefl _ huv).elim
    | coe r => exact ⟨r - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe r₁ =>
    induction v using EReal.rec with
    | bot => exact (not_lt_bot huv).elim
    | coe r₂ =>
      have hr : r₁ < r₂ := EReal.coe_lt_coe_iff.mp huv
      exact ⟨(r₁ + r₂) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨r₁ + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt huv).elim

/-- In a second-countable metric space, a function whose preimage of every open ball is measurable
is Borel-measurable. -/
private lemma measurable_of_forall_ball
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (hball : ∀ (c : E) {r : ℝ}, 0 < r → MeasurableSet (f ⁻¹' Metric.ball c r)) :
    Measurable f := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have _ : Countable D := hD_count.to_subtype
  refine measurable_of_isOpen fun U hU ↦ ?_
  let idx := {p : D × ℚ // (0 : ℚ) < p.2 ∧ Metric.ball p.1.val (p.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ p : idx, Metric.ball p.val.1.val (p.val.2 : ℝ) := by
    ext x; simp only [mem_iUnion, idx, Subtype.exists, Prod.exists]
    refine ⟨fun hx ↦ ?_, fun ⟨c, _, q, ⟨_, hsub⟩, hmem⟩ ↦ hsub hmem⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨c, hcD, hcx⟩ := Metric.mem_closure_iff.mp (hD_dense x) (q : ℝ) hq0
    have hball_sub : Metric.ball c (q : ℝ) ⊆ U := fun y hy ↦ hsub <| by
      rw [Metric.mem_ball] at hy ⊢
      exact (dist_triangle_right y x c).trans_lt
        ((add_lt_add hy hcx).trans ((add_lt_add hqε hqε).trans_eq (add_halves ε)))
    exact ⟨c, hcD, q, ⟨by exact_mod_cast hq0, hball_sub⟩,
      by simpa [Metric.mem_ball, dist_comm] using hcx⟩
  rw [hU_eq, preimage_iUnion]
  exact MeasurableSet.iUnion fun p ↦ hball p.val.1.val (by exact_mod_cast p.property.1)

/-- Single-term `EReal` penalty at sample `ω`, candidate `q`, compact set `K`, and tolerance
`1 / (m + 1)`. -/
private noncomputable def approxTerm
    {Ξ E : Type*} [MetricSpace E] {N : ℕ} (J₀ : E → ℝ) (g : E → Ξ → ℝ) (K : Set E) (m : ℕ)
    (q : E) (ω : Fin N → Ξ) : EReal := by
  classical
  exact if (∃ y ∈ K, dist q y ≤ 1 / ((m : ℝ) + 1)) ∧ ∀ i : Fin N, g q (ω i) ≤ 1 / ((m : ℝ) + 1)
    then (J₀ q : EReal) else ⊤

/-- Countable compact-set infimum functional `α_K(ω) = ⨆ m, ⨅ q : Q, approxTerm ...`. -/
private noncomputable def compactInfApprox
    {Ξ E Q : Type*} [MetricSpace E] {N : ℕ} (qVal : Q → E) (J₀ : E → ℝ) (g : E → Ξ → ℝ)
    (K : Set E) (ω : Fin N → Ξ) : EReal :=
  ⨆ m : ℕ, ⨅ q : Q, approxTerm J₀ g K m (qVal q) ω

private lemma measurable_compactInfApprox
    {Ξ E Q : Type*} [MeasurableSpace Ξ] [MetricSpace E] [Countable Q] {N : ℕ}
    (qVal : Q → E) (J₀ : E → ℝ) {g : E → Ξ → ℝ} (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    (K : Set E) : Measurable (compactInfApprox (N := N) qVal J₀ g K) := by
  refine Measurable.iSup fun m ↦ Measurable.iInf fun q ↦ ?_
  classical
  let S : Set (Fin N → Ξ) := {ω | (∃ y ∈ K, dist (qVal q) y ≤ 1 / ((m : ℝ) + 1)) ∧
    ∀ i : Fin N, g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1)}
  have hS_meas : MeasurableSet S := by
    have hall : MeasurableSet {ω : Fin N → Ξ | ∀ i : Fin N, g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1)} :=
      (show {ω : Fin N → Ξ | ∀ i : Fin N, g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1)} =
          ⋂ i : Fin N, {ω | g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1)} by ext ω; simp) ▸
        MeasurableSet.iInter fun i ↦
          measurableSet_le ((hg_meas (qVal q)).comp (measurable_pi_apply i)) measurable_const
    exact (MeasurableSet.const _).inter hall
  have hpiece : approxTerm (N := N) J₀ g K m (qVal q) =
      S.piecewise (fun _ ↦ (J₀ (qVal q) : EReal)) (fun _ ↦ ⊤) := by
    ext ω; simp [approxTerm, S, Set.piecewise]
  rw [hpiece]; exact Measurable.piecewise hS_meas measurable_const measurable_const

/-- On any compact set `K ⊆ E`, `compactInfApprox` agrees with the exact `EReal` infimum of `J₀`
over `(Z ∩ ⋂ i, {z | g z (ω i) ≤ 0}) ∩ K`. -/
private lemma compactInfApprox_eq_sInf
    {Ξ E Q : Type*} [MetricSpace E] {N : ℕ}
    {Z : Set E} (hZ_closed : IsClosed Z)
    {qVal : Q → E} (hqZ : ∀ q, qVal q ∈ Z)
    (hq_dense : ∀ z ∈ Z, ∀ δ > 0, ∃ q : Q, dist (qVal q) z < δ)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    {K : Set E} (hK : IsCompact K) (ω : Fin N → Ξ) :
    compactInfApprox qVal J₀ g K ω =
      sInf ((fun z : E ↦ (J₀ z : EReal)) '' ((Z ∩ ⋂ i : Fin N, {z : E | g z (ω i) ≤ 0}) ∩ K)) := by
  let F : Set E := Z ∩ ⋂ i : Fin N, {z : E | g z (ω i) ≤ 0}
  refine le_antisymm (le_sInf fun v hv ↦ ?_) ?_
  · rcases hv with ⟨z, ⟨hzF, hzK⟩, rfl⟩
    refine iSup_le fun m ↦ le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_real_btwn_ereal hu
    have htol_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hJ_nhds : {x : E | J₀ x < b} ∈ 𝓝 z :=
      (isOpen_lt hJ₀_cont continuous_const).mem_nhds (EReal.coe_lt_coe_iff.mp hb_gt)
    have hg_nhds : (⋂ i : Fin N, {x : E | g x (ω i) < 1 / ((m : ℝ) + 1)}) ∈ 𝓝 z :=
      Filter.iInter_mem.mpr fun i ↦ (isOpen_lt (hg_cont (ω i)) continuous_const).mem_nhds
        ((Set.mem_iInter.mp hzF.2 i).trans_lt htol_pos)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hJ_nhds hg_nhds)
    obtain ⟨q, hq_dist⟩ := hq_dense z hzF.1 (min (1 / ((m : ℝ) + 1)) δ₀) (lt_min htol_pos hδ₀_pos)
    have hq_prop := hδ₀_sub (Metric.mem_ball.mpr (hq_dist.trans_le (min_le_right _ _)))
    have hcond : (∃ y ∈ K, dist (qVal q) y ≤ 1 / ((m : ℝ) + 1)) ∧
        ∀ i : Fin N, g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1) :=
      ⟨⟨z, hzK, hq_dist.le.trans (min_le_left _ _)⟩, fun i ↦ (Set.mem_iInter.mp hq_prop.2 i).le⟩
    have hterm : approxTerm J₀ g K m (qVal q) ω = (J₀ (qVal q) : EReal) := by
      classical
      dsimp only [approxTerm]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim
    exact (iInf_le _ q).trans
      (hterm.le.trans ((EReal.coe_le_coe_iff.mpr hq_prop.1.le).trans hb_lt.le))
  · by_contra hnot_le; rw [not_le] at hnot_le
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_real_btwn_ereal hnot_le
    have hex_m : ∀ m : ℕ, ∃ q : Q, (∃ y ∈ K, dist (qVal q) y ≤ 1 / ((m : ℝ) + 1)) ∧
        (∀ i : Fin N, g (qVal q) (ω i) ≤ 1 / ((m : ℝ) + 1)) ∧ J₀ (qVal q) < b := fun m ↦ by
      obtain ⟨q, hq_lt⟩ := iInf_lt_iff.mp
        ((le_iSup (fun m ↦ ⨅ q : Q, approxTerm J₀ g K m (qVal q) ω) m).trans_lt hb_gt)
      classical
      dsimp only [approxTerm] at hq_lt
      split_ifs at hq_lt with hcond
      · exact ⟨q, hcond.1, hcond.2, EReal.coe_lt_coe_iff.mp hq_lt⟩
      · exact (not_top_lt hq_lt).elim
    choose qSeq hqSeq using hex_m
    choose ySeq hyK hy_dist using fun m ↦ (hqSeq m).1
    obtain ⟨zbar, hzbarK, φ, hφ_mono, hy_lim⟩ := hK.tendsto_subseq hyK
    have htol_zero : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
    have hq_lim : Tendsto (fun k : ℕ ↦ qVal (qSeq (φ k))) atTop (𝓝 zbar) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hy_lim) (ε / 2) (half_pos hε),
        (tendsto_order.mp htol_zero).2 (ε / 2) (half_pos hε)] with k hyk htk
      exact (dist_triangle _ (ySeq (φ k)) _).trans_lt
        ((add_lt_add_of_le_of_lt (hy_dist (φ k)) hyk).trans
          ((add_lt_add_left htk _).trans_eq (add_halves ε)))
    have hzbarZ : zbar ∈ Z :=
      hZ_closed.mem_of_tendsto hq_lim (Eventually.of_forall fun k ↦ hqZ _)
    have hzbar_g : ∀ i : Fin N, g zbar (ω i) ≤ 0 := fun i ↦
      le_of_tendsto_of_tendsto ((hg_cont (ω i)).continuousAt.tendsto.comp hq_lim) htol_zero
        (Eventually.of_forall fun k ↦ (hqSeq (φ k)).2.1 i)
    have hzbar_J : J₀ zbar ≤ b := le_of_tendsto (hJ₀_cont.continuousAt.tendsto.comp hq_lim)
      (Eventually.of_forall fun k ↦ ((hqSeq (φ k)).2.2).le)
    have hzbar_mem : zbar ∈ F ∩ K := ⟨⟨hzbarZ, Set.mem_iInter.mpr hzbar_g⟩, hzbarK⟩
    exact ((sInf_le (mem_image_of_mem _ hzbar_mem)).trans
      (EReal.coe_le_coe_iff.mpr hzbar_J)).not_gt hb_lt

end MeasurableSelectionHelpers

section MeasurableOptimizer

/-- Measurability of the unique scenario optimizer `zstar : (Fin N → Ξ) → E` on a closed convex
domain `Z` in a finite-dimensional real normed Borel space `E`, without assuming compactness or
boundedness of `Z`. -/
theorem measurable_scenarioOptimizer
    {Ξ : Type*} [MeasurableSpace Ξ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {N : ℕ}
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ))
    (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω) :
    Measurable zstar := by
  rcases isEmpty_or_nonempty (Fin N → Ξ) with hEmpty | ⟨ω₀⟩
  · intro s _
    exact Subsingleton.set_cases MeasurableSet.empty MeasurableSet.univ (zstar ⁻¹' s)
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Z
    have _ : Countable D := hD_count.to_subtype
    let qVal : D → E := fun q ↦ q.val.val
    have hqZ : ∀ q : D, qVal q ∈ Z := fun q ↦ q.val.property
    have hq_dense : ∀ z ∈ Z, ∀ δ > 0, ∃ q : D, dist (qVal q) z < δ := by
      intro z hz δ hδ
      obtain ⟨y, hyD, hyz⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨z, hz⟩) δ hδ
      exact ⟨⟨y, hyD⟩, by simpa [qVal, Subtype.dist_eq, dist_comm] using hyz⟩
    refine measurable_of_forall_ball fun c {r} hr ↦ ?_
    let idx := {p : ℕ × ℕ // 1 / ((p.1 : ℝ) + 1) < r ∧ ‖c‖ + r ≤ (p.2 : ℝ) + 1}
    let K₁ : ℕ → Set E := fun k ↦ Metric.closedBall c (r - 1 / ((k : ℝ) + 1))
    let K₂ : ℕ → Set E := fun R ↦ Metric.closedBall 0 ((R : ℝ) + 1) \ Metric.ball c r
    have hK₁_comp : ∀ k, IsCompact (K₁ k) := fun k ↦ isCompact_closedBall c _
    have hK₂_comp : ∀ R, IsCompact (K₂ R) :=
      fun R ↦ (isCompact_closedBall 0 _).inter_right Metric.isOpen_ball.isClosed_compl
    let F : (Fin N → Ξ) → Set E := fun ω ↦ Z ∩ ⋂ i : Fin N, {z : E | g z (ω i) ≤ 0}
    have hF_closed : ∀ ω, IsClosed (F ω) := fun ω ↦
      hZ_closed.inter (isClosed_iInter fun i ↦ isClosed_le (hg_cont (ω i)) continuous_const)
    have hF_conv : ∀ ω, Convex ℝ (F ω) := fun ω x hx y hy a b ha hb hab ↦
      ⟨hZ_conv hx.1 hy.1 ha hb hab, Set.mem_iInter.mpr fun i ↦
        ((hg_conv (ω i)).convex_le 0 ⟨hx.1, Set.mem_iInter.mp hx.2 i⟩
          ⟨hy.1, Set.mem_iInter.mp hy.2 i⟩ ha hb hab).2⟩
    have hpre_eq : zstar ⁻¹' Metric.ball c r = ⋃ p : idx,
        {ω : Fin N → Ξ | compactInfApprox qVal J₀ g (K₁ p.val.1) ω <
          compactInfApprox qVal J₀ g (K₂ p.val.2) ω} := by
      ext ω; simp only [mem_preimage, Metric.mem_ball, mem_iUnion, mem_ofPred_eq, idx,
        Subtype.exists, Prod.exists]
      refine ⟨fun hdist ↦ ?_, ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hdist)
        obtain ⟨R, hR⟩ := exists_nat_ge (‖c‖ + r)
        refine ⟨k, R, ⟨hk.trans_le (sub_le_self r dist_nonneg), by linarith⟩, ?_⟩
        rw [compactInfApprox_eq_sInf hZ_closed hqZ hq_dense hJ₀_cont hg_cont (hK₁_comp k) ω,
          compactInfApprox_eq_sInf hZ_closed hqZ hq_dense hJ₀_cont hg_cont (hK₂_comp R) ω]
        change sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₁ k)) <
          sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₂ R))
        have hzK₁ : zstar ω ∈ F ω ∩ K₁ k := ⟨hz_mem ω, Metric.mem_closedBall.mpr (by linarith)⟩
        have hsInf₁ : sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₁ k)) =
            (J₀ (zstar ω) : EReal) := by
          refine le_antisymm (sInf_le (mem_image_of_mem _ hzK₁)) (le_sInf ?_)
          rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hz_min ω hz.1)
        rw [hsInf₁]
        rcases (F ω ∩ K₂ R).eq_empty_or_nonempty with hempty | hne
        · rw [hempty, image_empty, sInf_empty]; exact EReal.coe_lt_top _
        · obtain ⟨w, hw, hw_min⟩ :=
            ((hK₂_comp R).inter_left (hF_closed ω)).exists_isMinOn hne hJ₀_cont.continuousOn
          have hsInf₂ : sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₂ R)) = (J₀ w : EReal) := by
            refine le_antisymm (sInf_le (mem_image_of_mem _ hw)) (le_sInf ?_)
            rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hw_min hz)
          rw [hsInf₂, EReal.coe_lt_coe_iff]
          have hw_ne : w ≠ zstar ω := fun hEq ↦ hw.2.2 (hEq ▸ Metric.mem_ball.mpr hdist)
          exact lt_of_le_of_ne (hz_min ω hw.1) fun hEqJ ↦
            hw_ne (hz_uniq ω w hw.1 fun _ hy ↦ hEqJ.symm.trans_le (hz_min ω hy))
      · rintro ⟨k, R, ⟨hkr, hR⟩, hlt⟩
        rw [compactInfApprox_eq_sInf hZ_closed hqZ hq_dense hJ₀_cont hg_cont (hK₁_comp k) ω,
          compactInfApprox_eq_sInf hZ_closed hqZ hq_dense hJ₀_cont hg_cont (hK₂_comp R) ω] at hlt
        change sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₁ k)) <
          sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₂ R)) at hlt
        by_contra hnot_ball
        have hr_le : r ≤ dist (zstar ω) c := le_of_not_gt hnot_ball
        have hFK₁_ne : (F ω ∩ K₁ k).Nonempty := by
          rcases (F ω ∩ K₁ k).eq_empty_or_nonempty with hempty | hne
          · rw [hempty, image_empty, sInf_empty] at hlt; exact (not_top_lt hlt).elim
          · exact hne
        obtain ⟨z₀, hz₀, hz₀_min⟩ :=
          ((hK₁_comp k).inter_left (hF_closed ω)).exists_isMinOn hFK₁_ne hJ₀_cont.continuousOn
        have hsInf₁ : sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₁ k)) = (J₀ z₀ : EReal) := by
          refine le_antisymm (sInf_le (mem_image_of_mem _ hz₀)) (le_sInf ?_)
          rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hz₀_min hz)
        have hz₀_dist : dist z₀ c < r := by
          have hcb := Metric.mem_closedBall.mp hz₀.2
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        let φ : ℝ → ℝ := fun t ↦ dist ((1 - t) • z₀ + t • zstar ω) c
        have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
        have hr_mem : r ∈ Icc (φ 0) (φ 1) :=
          ⟨by simp [φ, hz₀_dist.le], by simpa [φ] using hr_le⟩
        obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hr_mem
        let zt : E := (1 - t) • z₀ + t • zstar ω
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
        have hzt_F : zt ∈ F ω := (hF_conv ω) hz₀.1 (hz_mem ω) h1t ht.1 hsum_t
        have hzt_norm : ‖zt‖ ≤ (R : ℝ) + 1 := by
          have hzc : ‖zt - c‖ = r := by simpa [zt, φ, dist_eq_norm] using hφt
          calc
            ‖zt‖ = ‖(zt - c) + c‖ := by abel_nf
            _ ≤ ‖zt - c‖ + ‖c‖ := norm_add_le _ _
            _ = ‖c‖ + r := by rw [hzc, add_comm]
            _ ≤ (R : ℝ) + 1 := hR
        have hzt_FK₂ : zt ∈ F ω ∩ K₂ R :=
          ⟨hzt_F, by simpa [Metric.mem_closedBall, dist_zero_right] using hzt_norm,
            by rw [Metric.mem_ball, not_lt]; exact hφt.ge⟩
        have hJ_zt : J₀ zt ≤ J₀ z₀ := by
          have hconv := hJ₀_conv.2 hz₀.1.1 (hz_mem ω).1 h1t ht.1 hsum_t
          simp only [smul_eq_mul] at hconv
          have hmul_le : t * J₀ (zstar ω) ≤ t * J₀ z₀ :=
            mul_le_mul_of_nonneg_left (hz_min ω hz₀.1) ht.1
          linarith
        have hsInf₂_le :
            sInf ((fun z : E ↦ (J₀ z : EReal)) '' (F ω ∩ K₂ R)) ≤ (J₀ z₀ : EReal) :=
          (sInf_le (mem_image_of_mem _ hzt_FK₂)).trans (EReal.coe_le_coe_iff.mpr hJ_zt)
        rw [hsInf₁] at hlt; exact hsInf₂_le.not_gt hlt
    rw [hpre_eq]
    exact MeasurableSet.iUnion fun p ↦
      measurableSet_lt (measurable_compactInfApprox qVal J₀ hg_meas (K₁ p.val.1))
        (measurable_compactInfApprox qVal J₀ hg_meas (K₂ p.val.2))

end MeasurableOptimizer


section TailBoundHelpers

/-- Centered Bernoulli sum `∑ j : Fin m, S.indicator 1 (η j) - m * P.real S`. -/
private noncomputable def centeredBernoulliSum
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (S : Set Ξ) (m : ℕ) (η : Fin m → Ξ) : ℝ :=
  (∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j)) - (m : ℝ) * P.real S

private lemma measurable_centeredBernoulliSum
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) {S : Set Ξ} (hS : MeasurableSet S) (m : ℕ) :
    Measurable (centeredBernoulliSum P S m) := by
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).sub measurable_const
  exact (measurable_const.indicator hS).comp (measurable_pi_apply j)

private lemma norm_centeredBernoulliSum_le
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (S : Set Ξ) (m : ℕ) (η : Fin m → Ξ) :
    ‖centeredBernoulliSum P S m η‖ ≤ (m : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j) :=
    Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hsum_le : ∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j) ≤ (m : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
      by_cases h : η j ∈ S <;> simp [h]).trans_eq (by simp)
  have hp0 : 0 ≤ (m : ℝ) * P.real S := mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg
  have hp1 : (m : ℝ) * P.real S ≤ (m : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) measureReal_le_one
  dsimp only [centeredBernoulliSum]; exact ⟨by linarith, by linarith⟩

/-- Second-moment upper bound `∫ (centeredBernoulliSum P S m η)^2 ≤ m / 4` under `P^m`. -/
private lemma integral_sq_centeredBernoulliSum_le
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {S : Set Ξ} (hS : MeasurableSet S) (m : ℕ) :
    ∫ η, (centeredBernoulliSum P S m η) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ P) ≤ (m : ℝ) / 4 := by
  let u : Ξ → ℝ := fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x - P.real S
  have hu_ind_int : Integrable (S.indicator (fun _ : Ξ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS
  have hu_int : Integrable u P := hu_ind_int.sub (integrable_const _)
  have hu_mean : ∫ x, u x ∂P = 0 := by
    change ∫ x, (S.indicator (fun _ : Ξ ↦ (1 : ℝ)) x - P.real S) ∂P = 0
    rw [integral_sub hu_ind_int (integrable_const _),
      show S.indicator (fun _ : Ξ ↦ (1 : ℝ)) = S.indicator (1 : Ξ → ℝ) from rfl,
      integral_indicator_one hS, integral_const, probReal_univ, one_smul, sub_self]
  have hu_sq_eq : (fun x : Ξ ↦ (u x) ^ 2) =
      fun x ↦ (1 - 2 * P.real S) * S.indicator (fun _ ↦ (1 : ℝ)) x + (P.real S) ^ 2 := by
    ext x; by_cases hx : x ∈ S <;> simp [u, hx]; ring
  have hu_sq_int : Integrable (fun x ↦ (u x) ^ 2) P :=
    hu_sq_eq ▸ (hu_ind_int.const_mul _).add (integrable_const _)
  have hu_sq_le : ∫ x, (u x) ^ 2 ∂P ≤ 1 / 4 := by
    rw [hu_sq_eq, integral_add (hu_ind_int.const_mul _) (integrable_const _), integral_const_mul,
      show S.indicator (fun _ : Ξ ↦ (1 : ℝ)) = S.indicator (1 : Ξ → ℝ) from rfl,
      integral_indicator_one hS, integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (P.real S - 1 / 2)]
  induction m with
  | zero =>
    simp [show (fun η : Fin 0 → Ξ ↦ (centeredBernoulliSum P S 0 η) ^ 2) = fun _ ↦ 0
      by ext η; simp [centeredBernoulliSum]]
  | succ m ih =>
    let μm : Measure (Fin m → Ξ) := Measure.pi fun _ : Fin m ↦ P
    let μsucc : Measure (Fin (m + 1) → Ξ) := Measure.pi fun _ : Fin (m + 1) ↦ P
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ξ) 0
    have hmp : MeasurePreserving e.symm (P.prod μm) μsucc :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0).symm
    rw [← hmp.integral_comp' (fun η ↦ (centeredBernoulliSum P S (m + 1) η) ^ 2)]
    let g1 : Ξ × (Fin m → Ξ) → ℝ := fun p ↦ (u p.1) ^ 2
    let g2 : Ξ × (Fin m → Ξ) → ℝ := fun p ↦ (2 * u p.1) * centeredBernoulliSum P S m p.2
    let g3 : Ξ × (Fin m → Ξ) → ℝ := fun p ↦ (centeredBernoulliSum P S m p.2) ^ 2
    have hsplit : (fun p : Ξ × (Fin m → Ξ) ↦ (centeredBernoulliSum P S (m + 1) (e.symm p)) ^ 2) =
        fun p ↦ (g1 p + g2 p) + g3 p := by
      ext p
      have h0 : e.symm p 0 = p.1 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hsucc : ∀ x : Fin m, e.symm p x.succ = p.2 x :=
        fun x ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hlin : centeredBernoulliSum P S (m + 1) (e.symm p) =
          u p.1 + centeredBernoulliSum P S m p.2 := by
        simp only [centeredBernoulliSum, u, Fin.sum_univ_succ, h0, hsucc,
          Nat.cast_add, Nat.cast_one]
        change S.indicator (1 : Ξ → ℝ) p.1 + ∑ x : Fin m, S.indicator (1 : Ξ → ℝ) (p.2 x) -
            ((m : ℝ) + 1) * P.real S = (S.indicator (1 : Ξ → ℝ) p.1 - P.real S) +
            ((∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (p.2 j)) - (m : ℝ) * P.real S)
        ring
      dsimp only [g1, g2, g3]; rw [hlin]; ring
    rw [hsplit]
    have hZm_int : Integrable (centeredBernoulliSum P S m) μm :=
      Integrable.of_bound (measurable_centeredBernoulliSum P hS m).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall (norm_centeredBernoulliSum_le P S m))
    have hZm_sq_int : Integrable (fun η ↦ (centeredBernoulliSum P S m η) ^ 2) μm := by
      refine Integrable.of_bound
        ((measurable_centeredBernoulliSum P hS m).pow_const 2).aestronglyMeasurable
        ((m : ℝ) ^ 2) (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := norm_centeredBernoulliSum_le P S m η; rw [Real.norm_eq_abs] at hle
      exact sq_le_sq.mpr (hle.trans_eq (abs_of_nonneg (Nat.cast_nonneg m)).symm)
    have ht1 : Integrable g1 (P.prod μm) := hu_sq_int.comp_fst μm
    have ht2 : Integrable g2 (P.prod μm) := (hu_int.const_mul 2).mul_prod hZm_int
    have ht3 : Integrable g3 (P.prod μm) := hZm_sq_int.comp_snd P
    change ∫ p, ((g1 + g2) p + g3 p) ∂(P.prod μm) ≤ ((m + 1 : ℕ) : ℝ) / 4
    rw [integral_add (ht1.add ht2) ht3]
    change (∫ a, (g1 a + g2 a) ∂(P.prod μm)) + ∫ a, g3 a ∂(P.prod μm) ≤ ((m + 1 : ℕ) : ℝ) / 4
    rw [integral_add ht1 ht2]; dsimp only [g1, g2, g3]
    rw [integral_fun_fst (fun x ↦ (u x) ^ 2),
      integral_prod_mul (fun x ↦ 2 * u x) (centeredBernoulliSum P S m),
      integral_fun_snd (fun η ↦ (centeredBernoulliSum P S m η) ^ 2)]
    simp only [probReal_univ, one_smul, integral_const_mul, hu_mean, mul_zero, zero_mul, add_zero]
    push_cast; linarith

/-- Chebyshev lower-tail bound for the sum of `m` independent `{0, 1}` indicators under `P^m`. -/
private lemma measureReal_sum_indicator_lt_le_chebyshev
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {S : Set Ξ} (hS : MeasurableSet S) (m : ℕ) {b δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ (m : ℝ) * P.real S - b) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {η : Fin m → Ξ | ∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j) < b} ≤
      ((m : ℝ) / 4) / δ ^ 2 := by
  let μm : Measure (Fin m → Ξ) := Measure.pi fun _ : Fin m ↦ P
  let f : (Fin m → Ξ) → ℝ := fun η ↦ (centeredBernoulliSum P S m η) ^ 2
  have hf_int : Integrable f μm := by
    refine Integrable.of_bound
      ((measurable_centeredBernoulliSum P hS m).pow_const 2).aestronglyMeasurable
      ((m : ℝ) ^ 2) (Eventually.of_forall fun η ↦ ?_)
    dsimp only [f]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := norm_centeredBernoulliSum_le P S m η; rw [Real.norm_eq_abs] at hle
    exact sq_le_sq.mpr (hle.trans_eq (abs_of_nonneg (Nat.cast_nonneg m)).symm)
  have hsub : {η : Fin m → Ξ | ∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j) < b} ⊆
      {η : Fin m → Ξ | δ ^ 2 ≤ f η} := fun η hη ↦ by
    simp only [mem_ofPred_eq, f, centeredBernoulliSum] at hη ⊢
    have hneg : ∑ j : Fin m, S.indicator (1 : Ξ → ℝ) (η j) - (m : ℝ) * P.real S < -δ := by linarith
    nlinarith
  have hmarkov : δ ^ 2 * μm.real {η | δ ^ 2 ≤ f η} ≤ (m : ℝ) / 4 :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hf_int (δ ^ 2))
      |>.trans (integral_sq_centeredBernoulliSum_le P hS m)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hδ2_pos.le).trans hmarkov

/-- Index-splitting bijection `Fin N ⊕ Fin (M - N) ≃ Fin M` sending `Sum.inl` onto `A` and
`Sum.inr` onto `Aᶜ` for an `N`-element subset `A ⊆ Fin M`. -/
private noncomputable def subsetSplitEquiv
    {M N : ℕ} {A : Finset (Fin M)} (hA : #A = N) : Fin N ⊕ Fin (M - N) ≃ Fin M := by
  classical
  have hAc : #(Aᶜ : Finset (Fin M)) = M - N := by rw [Finset.card_compl, Fintype.card_fin, hA]
  let eA : Fin N ≃ A := (Finset.equivFinOfCardEq hA).symm
  let eAc : Fin (M - N) ≃ (Aᶜ : Finset (Fin M)) := (Finset.equivFinOfCardEq hAc).symm
  exact
    { toFun := Sum.elim (fun i ↦ (eA i).val) (fun j ↦ (eAc j).val)
      invFun := fun x ↦ if hx : x ∈ A then Sum.inl (eA.symm ⟨x, hx⟩)
        else Sum.inr (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp [(eA i).property]
        · simp [Finset.mem_compl.mp (eAc j).property]
      right_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx] }

private lemma subsetSplitEquiv_inl_mem
    {M N : ℕ} {A : Finset (Fin M)} (hA : #A = N) (i : Fin N) :
    subsetSplitEquiv hA (Sum.inl i) ∈ A := by
  classical
  dsimp only [subsetSplitEquiv]; exact ((Finset.equivFinOfCardEq hA).symm i).property

private lemma exists_subsetSplitEquiv_inl_eq
    {M N : ℕ} {A : Finset (Fin M)} (hA : #A = N) {x : Fin M} (hx : x ∈ A) :
    ∃ i : Fin N, subsetSplitEquiv hA (Sum.inl i) = x := by
  classical
  let s := subsetSplitEquiv hA
  have hinv := s.apply_symm_apply x
  have hsymm : s.symm x = Sum.inl ((Finset.equivFinOfCardEq hA) ⟨x, hx⟩) := by
    simp [s, subsetSplitEquiv, hx]
  exact ⟨(Finset.equivFinOfCardEq hA) ⟨x, hx⟩, by simpa [hsymm] using hinv⟩

private lemma map_subsetSplitEquiv_inr
    {M N : ℕ} {A : Finset (Fin M)} (hA : #A = N) :
    Finset.univ.map ⟨fun j : Fin (M - N) ↦ subsetSplitEquiv hA (Sum.inr j),
      fun _ _ hEq ↦ Sum.inr_injective ((subsetSplitEquiv hA).injective hEq)⟩ = Aᶜ := by
  classical
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl]
  refine ⟨fun ⟨j, h⟩ hxA ↦ ?_, fun hxNot ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_subsetSplitEquiv_inl_eq hA hxA
    exact Sum.inl_ne_inr ((subsetSplitEquiv hA).injective (hi.trans h.symm))
  · let s := subsetSplitEquiv hA
    have hinv := s.apply_symm_apply x
    have hAc : #(Aᶜ : Finset (Fin M)) = M - N := by rw [Finset.card_compl, Fintype.card_fin, hA]
    have hsymm : s.symm x =
        Sum.inr ((Finset.equivFinOfCardEq hAc) ⟨x, Finset.mem_compl.mpr hxNot⟩) := by
      simp [s, subsetSplitEquiv, hxNot]
    rw [hsymm] at hinv
    exact ⟨(Finset.equivFinOfCardEq hAc) ⟨x, Finset.mem_compl.mpr hxNot⟩, hinv⟩

/-- Permutation-invariance and Helly--hypergeometric upper bound on the hold-out empirical
violation event on `(Fin N → Ξ) × (Fin (M - N) → Ξ)`. -/
private lemma measureReal_holdout_violation_ge_le_hypergeom_div_choose
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ))
    (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Ξ,
      ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
        IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z) :
    ((Measure.pi fun _ : Fin N ↦ P).prod (Measure.pi fun _ : Fin (M - N) ↦ P)).real
        {p : (Fin N → Ξ) × (Fin (M - N) → Ξ) |
          (k : ℝ) ≤ ∑ j : Fin (M - N),
            if 0 < g (zstar p.1) (p.2 j) then (1 : ℝ) else 0} ≤
      (hypergeomScenarioTail M N d k : ℝ) / (M.choose N : ℝ) := by
  classical
  let μN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ P
  let μm : Measure (Fin (M - N) → Ξ) := Measure.pi fun _ : Fin (M - N) ↦ P
  let μM : Measure (Fin M → Ξ) := Measure.pi fun _ : Fin M ↦ P
  have hzstar_meas : Measurable zstar :=
    measurable_scenarioOptimizer hZ_closed hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas
      hz_mem hz_min hz_uniq
  have hg_joint : Measurable (Function.uncurry g) :=
    measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas
  let BadProd : Set ((Fin N → Ξ) × (Fin (M - N) → Ξ)) :=
    {p | (k : ℝ) ≤ ∑ j : Fin (M - N), if 0 < g (zstar p.1) (p.2 j) then (1 : ℝ) else 0}
  have hBadProd_meas : MeasurableSet BadProd := by
    refine measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    have hj_meas : Measurable (fun p : (Fin N → Ξ) × (Fin (M - N) → Ξ) ↦ g (zstar p.1) (p.2 j)) :=
      hg_joint.comp ((hzstar_meas.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact Measurable.ite (measurableSet_lt measurable_const hj_meas)
      measurable_const measurable_const
  let As : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard N
  let Φ : ∀ A : As, (Fin M → Ξ) ≃ᵐ (Fin N → Ξ) × (Fin (M - N) → Ξ) := fun A ↦
    let hA : #A.val = N := (Finset.mem_powersetCard.mp A.property).2
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ⊕ Fin (M - N) ↦ Ξ)
      (subsetSplitEquiv hA).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin (M - N) ↦ Ξ))
  have hΦ_mp : ∀ A : As, MeasurePreserving (Φ A) μM (μN.prod μm) := fun A ↦ by
    let hA : #A.val = N := (Finset.mem_powersetCard.mp A.property).2
    exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin (M - N) ↦ P)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin N ⊕ Fin (M - N) ↦ P)
        (subsetSplitEquiv hA).symm)
  have hpointwise : ∀ ξ : Fin M → Ξ,
      ∑ A ∈ As.attach, ((Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ) ≤
        (hypergeomScenarioTail M N d k : ℝ≥0∞) := by
    intro ξ
    let K : Fin M → Set E := fun j ↦ {z ∈ Z | g z (ξ j) ≤ 0}
    let Kset : Set (Set E) := range (fun x : Ξ ↦ {z ∈ Z | g z x ≤ 0})
    have hKset_conv : ∀ C ∈ Kset, Convex ℝ C := by rintro C ⟨x, rfl⟩; exact (hg_conv x).convex_le 0
    have htuple_Kset : ∀ C : Fin (d + 1) → Set E, (∀ r, C r ∈ Kset) →
        ∃! z, z ∈ Z ∩ (⋂ r : Fin (d + 1), C r) ∧ IsMinOn J₀ (Z ∩ ⋂ r : Fin (d + 1), C r) z := by
      intro C hC; choose ω' hω' using hC
      have hinter : Z ∩ (⋂ r : Fin (d + 1), C r) =
          Z ∩ ⋂ r : Fin (d + 1), {z : E | g z (ω' r) ≤ 0} := by
        ext z; simp only [mem_inter_iff, mem_iInter, ← hω', mem_ofPred_eq]
        exact ⟨fun ⟨hzZ, h⟩ ↦ ⟨hzZ, fun r ↦ (h r).2⟩, fun ⟨hzZ, h⟩ ↦ ⟨hzZ, fun r ↦ ⟨hzZ, h r⟩⟩⟩
      simpa only [hinter] using htuple ω'
    have hPool_ex : ∀ W : Finset (Fin M), W.Nonempty →
        ∃! z, z ∈ Z ∩ (⋂ j ∈ W, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z := fun W hW ↦
      existsUnique_isMinOn_of_forall_tuple (hdim ▸ le_rfl) hZ_conv hJ₀_conv hKset_conv
        htuple_Kset hW (fun j _ ↦ ⟨ξ j, rfl⟩)
    have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (hdN.trans hNM)
    let zDefault : E := (hPool_ex {⟨0, hM_pos⟩} (Finset.singleton_nonempty _)).choose
    let zPool : Finset (Fin M) → E := fun W ↦
      if hW : W.Nonempty then (hPool_ex W hW).choose else zDefault
    have hzPool_spec : ∀ {W : Finset (Fin M)} (hW : W.Nonempty),
        (zPool W ∈ Z ∩ (⋂ j ∈ W, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) (zPool W)) ∧
        ∀ z, z ∈ Z ∩ (⋂ j ∈ W, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z → z = zPool W :=
      fun hW ↦ by simpa only [zPool, hW, ↓reduceDIte] using (hPool_ex _ hW).choose_spec
    have hcount := ncard_violation_ge_le_hypergeomScenarioTail hd hdN hNM hk hdim hZ_conv hJ₀_conv
      (fun j ↦ (hg_conv (ξ j)).convex_le 0) (fun W hW ↦ (hzPool_spec hW).1.1)
      (fun W hW ↦ (hzPool_spec hW).1.2) (fun W hW z hz hm ↦ (hzPool_spec hW).2 z ⟨hz, hm⟩)
    let badAs : Finset (Finset (Fin M)) := As.filter fun A ↦ k ≤ {j : Fin M | zPool A ∉ K j}.ncard
    have hbadAs_le : #badAs ≤ hypergeomScenarioTail M N d k := by
      have hset : (badAs : Set (Finset (Fin M))) =
          {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zPool A ∉ K j}.ncard} := by
        ext A; simp [badAs, As, Finset.mem_powersetCard]
      rwa [← Set.ncard_coe_finset badAs, hset]
    have himp : ∀ A : As, ξ ∈ Φ A ⁻¹' BadProd → A.val ∈ badAs := by
      intro A hξBad
      have hA_card : #A.val = N := (Finset.mem_powersetCard.mp A.property).2
      have hA_ne : A.val.Nonempty := Finset.card_pos.mp (by omega)
      let s := subsetSplitEquiv hA_card
      let ωA : Fin N → Ξ := fun i ↦ ξ (s (Sum.inl i))
      have hΦ_fst : (Φ A ξ).1 = ωA := by
        ext i; simp [Φ, ωA, s, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
          MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
      have hΦ_snd : (Φ A ξ).2 = fun j : Fin (M - N) ↦ ξ (s (Sum.inr j)) := by
        ext j; simp [Φ, s, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
          MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
      have hfeas_eq : Z ∩ (⋂ i : Fin N, {z : E | g z (ωA i) ≤ 0}) = Z ∩ ⋂ j ∈ A.val, K j := by
        ext z; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, K, ωA, s]
        refine ⟨fun ⟨hzZ, hi⟩ ↦ ⟨hzZ, fun x hx ↦ ⟨hzZ, ?_⟩⟩,
          fun ⟨hzZ, hj⟩ ↦ ⟨hzZ, fun i ↦ (hj _ (subsetSplitEquiv_inl_mem hA_card i)).2⟩⟩
        obtain ⟨i, rfl⟩ := exists_subsetSplitEquiv_inl_eq hA_card hx; exact hi i
      have hz_eq : zstar ωA = zPool A.val :=
        (hzPool_spec hA_ne).2 (zstar ωA) ⟨hfeas_eq ▸ hz_mem ωA, hfeas_eq ▸ hz_min ωA⟩
      have hsum_ge : (k : ℝ) ≤ ∑ j : Fin (M - N),
          if 0 < g (zPool A.val) (ξ (s (Sum.inr j))) then (1 : ℝ) else 0 := by
        simpa only [mem_preimage, BadProd, mem_ofPred_eq, hΦ_fst, hΦ_snd, hz_eq] using hξBad
      have hsum_Ac : (∑ j : Fin (M - N),
            if 0 < g (zPool A.val) (ξ (s (Sum.inr j))) then (1 : ℝ) else 0) =
          ∑ x ∈ A.valᶜ, if 0 < g (zPool A.val) (ξ x) then (1 : ℝ) else 0 := by
        rw [← map_subsetSplitEquiv_inr hA_card, Finset.sum_map]; rfl
      have hviol_finset :
          ∑ x ∈ A.valᶜ, (if 0 < g (zPool A.val) (ξ x) then (1 : ℝ) else 0) =
            (#(Finset.univ.filter fun x : Fin M ↦ zPool A.val ∉ K x) : ℝ) := by
        have hzPool_Z : zPool A.val ∈ Z := (hzPool_spec hA_ne).1.1.1
        have hnotK_iff : ∀ x : Fin M, zPool A.val ∉ K x ↔ 0 < g (zPool A.val) (ξ x) :=
          fun x ↦ by simp [K, hzPool_Z]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
          show (∑ x : Fin M, if zPool A.val ∉ K x then ((1 : ℕ) : ℝ) else 0) =
            ∑ x : Fin M, if 0 < g (zPool A.val) (ξ x) then (1 : ℝ) else 0 from
            Finset.sum_congr rfl fun x _ ↦ by simp [hnotK_iff x],
          ← Finset.sum_add_sum_compl A.val]
        have hA_zero : ∑ x ∈ A.val, (if 0 < g (zPool A.val) (ξ x) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hpos ↦
            ((Set.mem_iInter₂.mp (hzPool_spec hA_ne).1.1.2 x hx).2.not_gt hpos).elim
        rw [hA_zero, zero_add]
      have hncard_eq : {j : Fin M | zPool A.val ∉ K j}.ncard =
          #(Finset.univ.filter fun x : Fin M ↦ zPool A.val ∉ K x) := by
        rw [show {j : Fin M | zPool A.val ∉ K j} =
          ((Finset.univ.filter fun x : Fin M ↦ zPool A.val ∉ K x) : Set (Fin M)) by ext x; simp,
          Set.ncard_coe_finset]
      rw [hsum_Ac, hviol_finset, ← hncard_eq] at hsum_ge
      exact Finset.mem_filter.mpr ⟨A.property, Nat.cast_le.mp hsum_ge⟩
    have hsum_nat :
        ∑ A ∈ As.attach, ((Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ) ≤
          (#badAs : ℝ≥0∞) := by
      have hle_filter :
          ∑ A ∈ As.attach, ((Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ) ≤
            ∑ A ∈ As.attach, (if A.val ∈ badAs then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun A _ ↦ by
          by_cases hmem : ξ ∈ Φ A ⁻¹' BadProd <;> simp [hmem, himp A]
      have hattach_eq :
          ∑ A ∈ As.attach, (if A.val ∈ badAs then (1 : ℝ≥0∞) else 0) = (#badAs : ℝ≥0∞) := by
        rw [As.sum_attach (fun A ↦ if A ∈ badAs then (1 : ℝ≥0∞) else 0), ← Finset.sum_filter]
        have hfilt_eq : As.filter (· ∈ badAs) = badAs := by ext A; simp [badAs]
        simp [hfilt_eq]
      exact hle_filter.trans_eq hattach_eq
    exact hsum_nat.trans (Nat.cast_le.mpr hbadAs_le)
  have hlint :
      (#As : ℝ≥0∞) * (μN.prod μm) BadProd ≤ (hypergeomScenarioTail M N d k : ℝ≥0∞) := by
    have hmeas_pre : ∀ A : As, MeasurableSet (Φ A ⁻¹' BadProd) :=
      fun A ↦ (Φ A).measurable hBadProd_meas
    calc
      (#As : ℝ≥0∞) * (μN.prod μm) BadProd
        = ∑ A ∈ As.attach, (μN.prod μm) BadProd := by simp
      _ = ∑ A ∈ As.attach, μM (Φ A ⁻¹' BadProd) :=
          Finset.sum_congr rfl fun A _ ↦
            ((hΦ_mp A).measure_preimage hBadProd_meas.nullMeasurableSet).symm
      _ = ∑ A ∈ As.attach,
            ∫⁻ ξ, (Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ ∂μM :=
          Finset.sum_congr rfl fun A _ ↦ (lintegral_indicator_one (hmeas_pre A)).symm
      _ = ∫⁻ ξ, ∑ A ∈ As.attach,
            (Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ ∂μM := by
          have hsum_lint : ∀ S : Finset As,
              ∑ A ∈ S, ∫⁻ ξ, (Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ ∂μM =
                ∫⁻ ξ, ∑ A ∈ S, (Φ A ⁻¹' BadProd).indicator (1 : (Fin M → Ξ) → ℝ≥0∞) ξ ∂μM := by
            intro S; induction S using Finset.cons_induction with
            | empty => simp
            | cons a T ha ih =>
              simp only [Finset.sum_cons]
              rw [ih, ← lintegral_add_left (measurable_one.indicator (hmeas_pre a))]
          exact hsum_lint As.attach
      _ ≤ ∫⁻ _ξ, (hypergeomScenarioTail M N d k : ℝ≥0∞) ∂μM := lintegral_mono hpointwise
      _ = (hypergeomScenarioTail M N d k : ℝ≥0∞) := by simp
  have hAs_card : #As = M.choose N := by simp [As]
  have hchoose_pos : (0 : ℝ) < (M.choose N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hNM)
  have htoReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hAs_card,
    ← measureReal_def] at htoReal
  rwa [le_div_iff₀ hchoose_pos, mul_comm]

end TailBoundHelpers

section TuplePropagation

/-- Automatic `(d + 1)`-tuple existence and uniqueness from `N`-sample existence and uniqueness
whenever `d + 1 ≤ N`: repeating the first coordinate embeds any `(d + 1)`-tuple into an `N`-tuple
with identical feasible region. -/
theorem existsUnique_isMinOn_tuple_of_succ_le
    {Ξ E : Type*} {d N : ℕ} (hdN : d + 1 ≤ N) {Z : Set E} {J₀ : E → ℝ} {g : E → Ξ → ℝ}
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (ω' : Fin (d + 1) → Ξ) :
    ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
      IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z := by
  let pad : Fin N → Ξ := fun i ↦ if hi : i.val < d + 1 then ω' ⟨i.val, hi⟩ else ω' 0
  have hinter : (⋂ i : Fin N, {z : E | g z (pad i) ≤ 0}) =
      ⋂ j : Fin (d + 1), {z : E | g z (ω' j) ≤ 0} := by
    ext z; simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · have hjN : j.val < N := lt_of_lt_of_le j.isLt hdN
      have hj_pad : pad ⟨j.val, hjN⟩ = ω' j := by
        dsimp only [pad]
        split_ifs with hi
        · rfl
        · exact (hi j.isLt).elim
      exact hj_pad ▸ h ⟨j.val, hjN⟩
    · dsimp only [pad]; split_ifs with hi
      · exact h ⟨i.val, hi⟩
      · exact h 0
  exact ⟨zstar pad, ⟨hinter ▸ hz_mem pad, hinter ▸ hz_min pad⟩,
    fun z ⟨hz1, hz2⟩ ↦ hz_uniq pad z (hinter.symm ▸ hz1) (hinter.symm ▸ hz2)⟩

end TuplePropagation

section CampiGarattiGuarantees

variable {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Campi--Garatti distribution-free violation tail bound: for any `d`-dimensional real normed
Borel space `E` (`1 ≤ d`), closed convex `Z ⊆ E`, continuous convex objective `J₀`, random convex
constraint `g`, unique `N`-sample optimizer `zstar` (together with `(d + 1)`-tuple uniqueness), and
any `ε ∈ [0, 1]`, the `P^N`-probability that the out-of-sample violation probability of `zstar ω`
exceeds `ε` is at most `scenarioBinomialTail N d ε`. -/
theorem measureReal_violation_gt_le_scenarioBinomialTail
    {d N : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Ξ, ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
      IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {ω : Fin N → Ξ | ε < P.real {ξ : Ξ | 0 < g (zstar ω) ξ}} ≤
      scenarioBinomialTail N d ε := by
  rcases lt_or_ge N d with hNd | hdN
  · rw [scenarioBinomialTail_eq_one_of_lt hNd ε]; exact measureReal_le_one
  · rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · rw [scenarioBinomialTail_zero_eps hd]; exact measureReal_le_one
    · rcases eq_or_lt_of_le hε1 with rfl | hε_lt_one
      · have hempty : {ω : Fin N → Ξ | (1 : ℝ) < P.real {ξ : Ξ | 0 < g (zstar ω) ξ}} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact measureReal_le_one
        rw [hempty, measureReal_empty]; exact scenarioBinomialTail_nonneg zero_le_one le_rfl
      · let μN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ P
        let Eeps : Set (Fin N → Ξ) := {ω | ε < P.real {ξ : Ξ | 0 < g (zstar ω) ξ}}
        have hzstar_meas : Measurable zstar :=
          measurable_scenarioOptimizer hZ_closed hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas
            hz_mem hz_min hz_uniq
        have hEeps_meas : MeasurableSet Eeps :=
          measurableSet_lt measurable_const ((measurable_violationProb P hg_cont hg_meas).comp
            hzstar_meas)
        have hbound_eps' : ∀ ε' : ℝ, 0 < ε' → ε' < ε →
            μN.real Eeps ≤ scenarioBinomialTail N d ε' := by
          intro ε' hε'0 hε'lt
          have hε'1 : ε' ≤ 1 := hε'lt.le.trans hε_lt_one.le
          let k : ℕ → ℕ := fun M ↦ ⌈ε' * (M : ℝ)⌉₊
          have hk1 : ∀ᶠ M in atTop, 1 ≤ k M ∧ k M ≤ M := by
            filter_upwards [eventually_gt_atTop 0] with M hM0
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
            exact ⟨Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hε'0 hM_pos)),
              Nat.ceil_le.mpr (mul_le_of_le_one_left hM_pos.le hε'1)⟩
          have hk_lim : Tendsto (fun M : ℕ ↦ (k M : ℝ) / (M : ℝ)) atTop (𝓝 ε') := by
            have hup : Tendsto (fun M : ℕ ↦ ε' + 1 / (M : ℝ)) atTop (𝓝 (ε' + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [add_zero] at hup
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
            · filter_upwards [eventually_gt_atTop 0] with M hM0
              exact (le_div_iff₀ (Nat.cast_pos.mpr hM0)).mpr (Nat.le_ceil _)
            · filter_upwards [eventually_gt_atTop 0] with M hM0
              have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
              have hlt := (Nat.ceil_lt_add_one (mul_nonneg hε'0.le hM_pos.le)).le
              exact (div_le_div_of_nonneg_right hlt hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
          have hrhs_lim :=
            tendsto_hypergeomScenarioTail_div_choose hd hdN hε'0.le hε'1 hk1 hk_lim
          let cSeq : ℕ → ℝ := fun M ↦ ((M - N : ℕ) : ℝ) / ((ε - ε') ^ 2 * (M : ℝ) ^ 2)
          have hc_lim : Tendsto cSeq atTop (𝓝 0) := by
            have hdiff_pos : 0 < (ε - ε') ^ 2 := sq_pos_of_pos (sub_pos.mpr hε'lt)
            have hmaj : Tendsto (fun M : ℕ ↦ (1 / (ε - ε') ^ 2) * (1 / (M : ℝ)))
                atTop (𝓝 ((1 / (ε - ε') ^ 2) * 0)) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [mul_zero] at hmaj
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
            · filter_upwards with M; dsimp only [cSeq]; positivity
            · filter_upwards [eventually_gt_atTop 0] with M hM0
              have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
              have hsub_le : ((M - N : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M N)
              exact (div_le_div_of_nonneg_right hsub_le (by positivity)).trans_eq
                (by field_simp [hdiff_pos.ne', hM_pos.ne'])
          have hlhs_lim :
              Tendsto (fun M : ℕ ↦ (1 - cSeq M) * μN.real Eeps) atTop (𝓝 (μN.real Eeps)) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim).mul
              (tendsto_const_nhds (x := μN.real Eeps))
          refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
          have hdiff : 0 < ε - ε' := sub_pos.mpr hε'lt
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt
            (max (N : ℝ) (max (2 * ((N : ℝ) * ε + 1) / (ε - ε')) (1 / (ε - ε') ^ 2)))
          filter_upwards [eventually_ge_atTop (M₀ + 1), hk1] with M hM_ge hMk
          have hM_gt : max (N : ℝ) (max (2 * ((N : ℝ) * ε + 1) / (ε - ε')) (1 / (ε - ε') ^ 2)) <
              (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr (by omega))
          have hNM_lt : (N : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM_gt
          have hNM : N ≤ M := Nat.cast_le.mp hNM_lt.le
          have hM_pos : (0 : ℝ) < (M : ℝ) := (Nat.cast_nonneg N).trans_lt hNM_lt
          have hM_gap_bound : 2 * ((N : ℝ) * ε + 1) / (ε - ε') < (M : ℝ) :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hM_gt
          have hM_c_bound : 1 / (ε - ε') ^ 2 < (M : ℝ) :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hM_gt
          have hc_le_one : cSeq M ≤ 1 := by
            have hsub_le : ((M - N : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M N)
            have h1 : 1 < (ε - ε') ^ 2 * (M : ℝ) :=
              (div_lt_iff₀' (sq_pos_of_pos hdiff)).mp hM_c_bound
            exact (div_le_one (by positivity)).mpr (hsub_le.trans (by nlinarith))
          let μm : Measure (Fin (M - N) → Ξ) := Measure.pi fun _ : Fin (M - N) ↦ P
          let BadProd : Set ((Fin N → Ξ) × (Fin (M - N) → Ξ)) :=
            {p | (k M : ℝ) ≤ ∑ j : Fin (M - N), if 0 < g (zstar p.1) (p.2 j) then (1 : ℝ) else 0}
          refine le_trans ?_ (measureReal_holdout_violation_ge_le_hypergeom_div_choose P hd hdN hNM
            hMk.1 hdim hZ_closed hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas
            hz_mem hz_min hz_uniq htuple)
          have hg_joint : Measurable (Function.uncurry g) :=
            measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas
          have hBadProd_meas : MeasurableSet BadProd := by
            refine measurableSet_le measurable_const
              (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
            have hj_meas :
                Measurable (fun p : (Fin N → Ξ) × (Fin (M - N) → Ξ) ↦ g (zstar p.1) (p.2 j)) :=
              hg_joint.comp ((hzstar_meas.comp measurable_fst).prodMk
                ((measurable_pi_apply j).comp measurable_snd))
            exact Measurable.ite (measurableSet_lt measurable_const hj_meas)
              measurable_const measurable_const
          let δ : ℝ := ((ε - ε') / 2) * (M : ℝ)
          have hδ_pos : 0 < δ := by positivity
          have hk_lt : (k M : ℝ) < ε' * (M : ℝ) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg hε'0.le hM_pos.le)
          have hgap_eps : δ ≤ ((M - N : ℕ) : ℝ) * ε - (k M : ℝ) := by
            have hmul := (div_lt_iff₀ hdiff).mp hM_gap_bound
            rw [Nat.cast_sub hNM]; dsimp only [δ]; nlinarith
          have hsec_ge : ∀ ω ∈ Eeps,
              ENNReal.ofReal (1 - cSeq M) ≤ μm (Prod.mk ω ⁻¹' BadProd) := by
            intro ω hω
            let Sω : Set Ξ := {ξ : Ξ | 0 < g (zstar ω) ξ}
            have hSω_meas : MeasurableSet Sω :=
              measurableSet_lt measurable_const (hg_meas (zstar ω))
            have hp_gt : ε < P.real Sω := hω
            have hgap_ω : δ ≤ ((M - N : ℕ) : ℝ) * P.real Sω - (k M : ℝ) := by
              have hm_nonneg : (0 : ℝ) ≤ ((M - N : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hcheb := measureReal_sum_indicator_lt_le_chebyshev P hSω_meas (M - N) hδ_pos hgap_ω
            have hcheb_eq : (((M - N : ℕ) : ℝ) / 4) / δ ^ 2 = cSeq M := by
              dsimp only [δ, cSeq]
              field_simp [hdiff.ne', hM_pos.ne']; ring
            rw [hcheb_eq] at hcheb
            have hsec_meas : MeasurableSet (Prod.mk ω ⁻¹' BadProd) :=
              measurable_prodMk_left hBadProd_meas
            have hcompl_eq : (Prod.mk ω ⁻¹' BadProd)ᶜ =
                {η : Fin (M - N) → Ξ |
                  ∑ j : Fin (M - N), Sω.indicator (1 : Ξ → ℝ) (η j) < (k M : ℝ)} := by
              ext η; simp only [mem_compl_iff, mem_preimage, BadProd, mem_ofPred_eq, not_le]
              refine lt_iff_lt_of_le_iff_le ?_
              have hsum_eq : (∑ j : Fin (M - N), Sω.indicator (1 : Ξ → ℝ) (η j)) =
                  ∑ j : Fin (M - N), if 0 < g (zstar ω) (η j) then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hj : 0 < g (zstar ω) (η j) <;> simp [Sω, hj]
              rw [hsum_eq]
            have hsec_real : 1 - cSeq M ≤ μm.real (Prod.mk ω ⁻¹' BadProd) := by
              have hprob := measureReal_add_measureReal_compl (μ := μm) hsec_meas
              rw [probReal_univ, hcompl_eq] at hprob; linarith
            exact (ENNReal.ofReal_le_ofReal hsec_real).trans_eq ofReal_measureReal
          have htonelli : ENNReal.ofReal (1 - cSeq M) * μN Eeps ≤ (μN.prod μm) BadProd := by
            calc
              ENNReal.ofReal (1 - cSeq M) * μN Eeps
                = ∫⁻ _ω in Eeps, ENNReal.ofReal (1 - cSeq M) ∂μN := by
                    rw [setLIntegral_const, mul_comm]
              _ ≤ ∫⁻ ω in Eeps, μm (Prod.mk ω ⁻¹' BadProd) ∂μN :=
                    setLIntegral_mono' hEeps_meas hsec_ge
              _ ≤ ∫⁻ ω, μm (Prod.mk ω ⁻¹' BadProd) ∂μN := setLIntegral_le_lintegral Eeps _
              _ = (μN.prod μm) BadProd := (Measure.prod_apply hBadProd_meas).symm
          have htoReal := ENNReal.toReal_mono (measure_ne_top (μN.prod μm) BadProd) htonelli
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hc_le_one),
            ← measureReal_def, ← measureReal_def] at htoReal
        let epsSeq : ℕ → ℝ := fun n ↦ ε * (1 - 1 / ((n : ℝ) + 2))
        have heps_lim : Tendsto epsSeq atTop (𝓝 ε) := by
          have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at h1
          have hmul := (tendsto_const_nhds (x := ε)).mul h1
          rwa [mul_one] at hmul
        refine ge_of_tendsto'
          ((continuous_scenarioBinomialTail N d).continuousAt.tendsto.comp heps_lim)
          fun n ↦ hbound_eps' (epsSeq n) ?_ ?_
        · exact mul_pos hε_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
        · have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith

/-- Convenience form of `measureReal_violation_gt_le_scenarioBinomialTail` when `d + 1 ≤ N`, where
`(d + 1)`-tuple uniqueness follows automatically from `N`-sample uniqueness. -/
theorem measureReal_violation_gt_le_scenarioBinomialTail_of_succ_le
    {d N : ℕ} (hd : 1 ≤ d) (hdN : d + 1 ≤ N) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {ω : Fin N → Ξ | ε < P.real {ξ : Ξ | 0 < g (zstar ω) ξ}} ≤
      scenarioBinomialTail N d ε :=
  measureReal_violation_gt_le_scenarioBinomialTail P hd hdim hZ_closed hZ_conv hJ₀_cont hJ₀_conv
    hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq
    (existsUnique_isMinOn_tuple_of_succ_le hdN hz_mem hz_min hz_uniq) hε0 hε1

/-- Campi--Garatti feasibility guarantee: whenever `ε ∈ [0, 1]` and
`scenarioBinomialTail N d ε ≤ β`, with `P^N`-probability at least `1 - β` the scenario optimizer
`zstar ω` satisfies `P(g(zstar ω, ξ) ≤ 0) ≥ 1 - ε`. -/
theorem measureReal_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Ξ, ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
      IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z)
    {ε β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : scenarioBinomialTail N d ε ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ | 1 - ε ≤ P.real {ξ : Ξ | g (zstar ω) ξ ≤ 0}} := by
  let μN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ P
  let Eeps : Set (Fin N → Ξ) := {ω | ε < P.real {ξ : Ξ | 0 < g (zstar ω) ξ}}
  have hzstar_meas : Measurable zstar :=
    measurable_scenarioOptimizer hZ_closed hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas
      hz_mem hz_min hz_uniq
  have hEeps_meas : MeasurableSet Eeps :=
    measurableSet_lt measurable_const
      ((measurable_violationProb P hg_cont hg_meas).comp hzstar_meas)
  have htail := measureReal_violation_gt_le_scenarioBinomialTail P hd hdim hZ_closed hZ_conv
    hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq htuple hε0 hε1
  have hgood_eq : {ω : Fin N → Ξ | 1 - ε ≤ P.real {ξ : Ξ | g (zstar ω) ξ ≤ 0}} = Eepsᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, Eeps, not_lt]
    have hsat_meas : MeasurableSet {ξ : Ξ | g (zstar ω) ξ ≤ 0} :=
      measurableSet_le (hg_meas (zstar ω)) measurable_const
    have hcompl : ({ξ : Ξ | g (zstar ω) ξ ≤ 0})ᶜ = {ξ : Ξ | 0 < g (zstar ω) ξ} := by ext ξ; simp
    have hsum := measureReal_add_measureReal_compl (μ := P) hsat_meas
    rw [probReal_univ, hcompl] at hsum
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hgood_eq]
  have hprob := measureReal_add_measureReal_compl (μ := μN) hEeps_meas
  rw [probReal_univ] at hprob
  change 1 - β ≤ μN.real Eepsᶜ; linarith

/-- Convenience form of `measureReal_satisfied_ge_of_scenarioBinomialTail_le` when `d + 1 ≤ N`. -/
theorem measureReal_satisfied_ge_of_scenarioBinomialTail_le_of_succ_le
    {d N : ℕ} (hd : 1 ≤ d) (hdN : d + 1 ≤ N) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    {ε β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : scenarioBinomialTail N d ε ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ | 1 - ε ≤ P.real {ξ : Ξ | g (zstar ω) ξ ≤ 0}} :=
  measureReal_satisfied_ge_of_scenarioBinomialTail_le P hd hdim hZ_closed hZ_conv hJ₀_cont
    hJ₀_conv hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq
    (existsUnique_isMinOn_tuple_of_succ_le hdN hz_mem hz_min hz_uniq) hε0 hε1 hB

/-- Explicit sample-complexity corollary of the Campi--Garatti theorem: whenever `ε, β ∈ (0, 1]`
and `scenarioSampleBound d ε β ≤ N`, with `P^N`-probability at least `1 - β` the scenario
optimizer `zstar ω` satisfies `P(g(zstar ω, ξ) ≤ 0) ≥ 1 - ε`. -/
theorem measureReal_satisfied_ge_of_scenarioSampleBound_le
    {d N : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Ξ → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Ξ) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Ξ, ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
      IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z)
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ | 1 - ε ≤ P.real {ξ : Ξ | g (zstar ω) ξ ≤ 0}} :=
  measureReal_satisfied_ge_of_scenarioBinomialTail_le P hd hdim hZ_closed hZ_conv hJ₀_cont
    hJ₀_conv hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq htuple hε0.le hε1
    (scenarioBinomialTail_le_of_scenarioSampleBound_le hε0 hε1 hβ0 hβ1 hN)

end CampiGarattiGuarantees


section EpigraphHelpers

private lemma continuous_epigraphConstraint
    {Ξ E : Type*} [TopologicalSpace E] {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ)) (ξ : Ξ) :
    Continuous (fun p : E × ℝ ↦ max (Jtilde p.1 ξ - p.2) (g p.1 ξ)) :=
  (((hJtilde_cont ξ).comp continuous_fst).sub continuous_snd).max
    ((hg_cont ξ).comp continuous_fst)

private lemma measurable_epigraphConstraint
    {Ξ E : Type*} [MeasurableSpace Ξ] {Jtilde g : E → Ξ → ℝ}
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ)) (p : E × ℝ) :
    Measurable (fun ξ : Ξ ↦ max (Jtilde p.1 ξ - p.2) (g p.1 ξ)) :=
  ((hJtilde_meas p.1).sub measurable_const).max (hg_meas p.1)

private lemma convexOn_epigraphConstraint
    {Ξ E : Type*} [AddCommGroup E] [Module ℝ E] {Z : Set E} (hZ_conv : Convex ℝ Z)
    {Jtilde g : E → Ξ → ℝ} (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (ξ : Ξ) :
    ConvexOn ℝ (Z ×ˢ univ) (fun p : E × ℝ ↦ max (Jtilde p.1 ξ - p.2) (g p.1 ξ)) := by
  have hdom : Convex ℝ (Z ×ˢ (univ : Set ℝ)) := hZ_conv.prod convex_univ
  have h1 : ConvexOn ℝ (Z ×ˢ (univ : Set ℝ)) (fun p : E × ℝ ↦ Jtilde p.1 ξ - p.2) := by
    refine ⟨hdom, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hJ := (hJtilde_conv ξ).2 hp.1 hq.1 ha hb hab
    simp only [smul_eq_mul] at hJ
    change Jtilde (a • p.1 + b • q.1) ξ - (a * p.2 + b * q.2) ≤
      a * (Jtilde p.1 ξ - p.2) + b * (Jtilde q.1 ξ - q.2)
    linarith
  have h2 : ConvexOn ℝ (Z ×ˢ (univ : Set ℝ)) (fun p : E × ℝ ↦ g p.1 ξ) := by
    refine ⟨hdom, fun p hp q hq a b ha hb hab ↦ ?_⟩
    change g (a • p.1 + b • q.1) ξ ≤ a * g p.1 ξ + b * g q.1 ξ
    simpa only [smul_eq_mul] using (hg_conv ξ).2 hp.1 hq.1 ha hb hab
  exact h1.sup h2

private lemma convexOn_epigraphObjective
    {E : Type*} [AddCommGroup E] [Module ℝ E] {Z : Set E} (hZ_conv : Convex ℝ Z) :
    ConvexOn ℝ (Z ×ˢ (univ : Set ℝ)) (Prod.snd : E × ℝ → ℝ) :=
  ⟨hZ_conv.prod convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩

private lemma finrank_prod_real
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hdim : Module.finrank ℝ E = d) : Module.finrank ℝ (E × ℝ) = d + 1 := by
  rw [Module.finrank_prod, hdim, Module.finrank_self]

end EpigraphHelpers

section EpigraphOptimizerMeasurable

/-- Measurability of the unique epigraph scenario optimizer `ω ↦ (zEpi ω, tEpi ω)` on
`Z ×ˢ univ ⊆ E × ℝ` for a sample-dependent continuous convex cost `Jtilde` and random convex
constraint `g` (allowing `d = 0`). -/
theorem measurable_epigraphOptimizer
    {Ξ : Type*} [MeasurableSpace Ξ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {N : ℕ}
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Ξ) → E} {tEpi : (Fin N → Ξ) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω)) :
    Measurable (fun ω ↦ (zEpi ω, tEpi ω)) :=
  measurable_scenarioOptimizer (hZ_closed.prod isClosed_univ) (hZ_conv.prod convex_univ)
    continuous_snd (convexOn_epigraphObjective hZ_conv)
    (continuous_epigraphConstraint hJtilde_cont hg_cont)
    (convexOn_epigraphConstraint hZ_conv hJtilde_conv hg_conv)
    (measurable_epigraphConstraint hJtilde_meas hg_meas) hzEpi_mem hzEpi_min hzEpi_uniq

end EpigraphOptimizerMeasurable

section EpigraphGuarantees

variable {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Epigraph scenario violation tail bound: for any `d`-dimensional real normed Borel space `E`
(allowing `d = 0`, as `dim(E × ℝ) = d + 1 ≥ 1`), sample-dependent continuous convex cost `Jtilde`,
and random convex constraint `g`, the `P^N`-probability that the joint cost-or-constraint violation
probability exceeds `ε ∈ [0, 1]` is at most `scenarioBinomialTail N (d + 1) ε`. -/
theorem measureReal_epigraph_violation_gt_le_scenarioBinomialTail
    {d N : ℕ} (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Ξ) → E} {tEpi : (Fin N → Ξ) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω))
    (htuple : ∀ ω' : Fin (d + 2) → Ξ, ∃! p : E × ℝ,
      p ∈ (Z ×ˢ univ) ∩
        (⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) ∧
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) p)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {ω : Fin N → Ξ | ε < P.real {ξ : Ξ | tEpi ω < Jtilde (zEpi ω) ξ ∨ 0 < g (zEpi ω) ξ}} ≤
      scenarioBinomialTail N (d + 1) ε := by
  have hmain := measureReal_violation_gt_le_scenarioBinomialTail P (Nat.le_add_left 1 d)
    (finrank_prod_real hdim) (hZ_closed.prod isClosed_univ) (hZ_conv.prod convex_univ)
    continuous_snd (convexOn_epigraphObjective hZ_conv)
    (continuous_epigraphConstraint hJtilde_cont hg_cont)
    (convexOn_epigraphConstraint hZ_conv hJtilde_conv hg_conv)
    (measurable_epigraphConstraint hJtilde_meas hg_meas)
    hzEpi_mem hzEpi_min hzEpi_uniq htuple hε0 hε1
  have hevent_eq : ∀ ω : Fin N → Ξ,
      {ξ : Ξ | tEpi ω < Jtilde (zEpi ω) ξ ∨ 0 < g (zEpi ω) ξ} =
        {ξ : Ξ | 0 < max (Jtilde (zEpi ω) ξ - tEpi ω) (g (zEpi ω) ξ)} :=
    fun ω ↦ by ext ξ; simp [lt_max_iff, sub_pos]
  simpa only [hevent_eq] using hmain

/-- `(d + 1)`-dimensional epigraph joint feasibility guarantee: whenever `ε ∈ [0, 1]` and
`scenarioBinomialTail N (d + 1) ε ≤ β` (allowing `d = 0`), with `P^N`-probability at least `1 - β`
the epigraph optimizer `(zEpi ω, tEpi ω)` satisfies
`P(Jtilde(zEpi ω, ξ) ≤ tEpi ω ∧ g(zEpi ω, ξ) ≤ 0) ≥ 1 - ε`. -/
theorem measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Ξ) → E} {tEpi : (Fin N → Ξ) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω))
    (htuple : ∀ ω' : Fin (d + 2) → Ξ, ∃! p : E × ℝ,
      p ∈ (Z ×ˢ univ) ∩
        (⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) ∧
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) p)
    {ε β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : scenarioBinomialTail N (d + 1) ε ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ |
        1 - ε ≤ P.real {ξ : Ξ | Jtilde (zEpi ω) ξ ≤ tEpi ω ∧ g (zEpi ω) ξ ≤ 0}} := by
  have hmain := measureReal_satisfied_ge_of_scenarioBinomialTail_le P (Nat.le_add_left 1 d)
    (finrank_prod_real hdim) (hZ_closed.prod isClosed_univ) (hZ_conv.prod convex_univ)
    continuous_snd (convexOn_epigraphObjective hZ_conv)
    (continuous_epigraphConstraint hJtilde_cont hg_cont)
    (convexOn_epigraphConstraint hZ_conv hJtilde_conv hg_conv)
    (measurable_epigraphConstraint hJtilde_meas hg_meas)
    hzEpi_mem hzEpi_min hzEpi_uniq htuple hε0 hε1 hB
  have hevent_eq : ∀ ω : Fin N → Ξ,
      {ξ : Ξ | Jtilde (zEpi ω) ξ ≤ tEpi ω ∧ g (zEpi ω) ξ ≤ 0} =
        {ξ : Ξ | max (Jtilde (zEpi ω) ξ - tEpi ω) (g (zEpi ω) ξ) ≤ 0} :=
    fun ω ↦ by ext ξ; simp [max_le_iff]
  simpa only [hevent_eq] using hmain

/-- Marginal state-constraint feasibility guarantee for the epigraph scenario optimizer: whenever
`ε ∈ [0, 1]` and `scenarioBinomialTail N (d + 1) ε ≤ β`, with `P^N`-probability at least `1 - β`
one has `P(g(zEpi ω, ξ) ≤ 0) ≥ 1 - ε`. -/
theorem measureReal_epigraph_marginal_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Ξ) → E} {tEpi : (Fin N → Ξ) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω))
    (htuple : ∀ ω' : Fin (d + 2) → Ξ, ∃! p : E × ℝ,
      p ∈ (Z ×ˢ univ) ∩
        (⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) ∧
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) p)
    {ε β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : scenarioBinomialTail N (d + 1) ε ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ | 1 - ε ≤ P.real {ξ : Ξ | g (zEpi ω) ξ ≤ 0}} := by
  refine (measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le P hdim hZ_closed hZ_conv
    hJtilde_cont hJtilde_conv hJtilde_meas hg_cont hg_conv hg_meas hzEpi_mem hzEpi_min hzEpi_uniq
    htuple hε0 hε1 hB).trans (measureReal_mono fun ω hω ↦ ?_)
  exact le_trans hω (measureReal_mono
    (s₁ := {ξ : Ξ | Jtilde (zEpi ω) ξ ≤ tEpi ω ∧ g (zEpi ω) ξ ≤ 0}) fun _ hξ ↦ hξ.2)

/-- Explicit sample-complexity corollary for epigraph scenario programs: whenever `ε, β ∈ (0, 1]`
and `scenarioSampleBound (d + 1) ε β ≤ N`, with `P^N`-probability at least `1 - β` one has
`P(Jtilde(zEpi ω, ξ) ≤ tEpi ω ∧ g(zEpi ω, ξ) ≤ 0) ≥ 1 - ε`. -/
theorem measureReal_epigraph_satisfied_ge_of_scenarioSampleBound_le
    {d N : ℕ} (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Ξ → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Ξ) → E} {tEpi : (Fin N → Ξ) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω))
    (htuple : ∀ ω' : Fin (d + 2) → Ξ, ∃! p : E × ℝ,
      p ∈ (Z ×ˢ univ) ∩
        (⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) ∧
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) p)
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hN : scenarioSampleBound (d + 1) ε β ≤ (N : ℝ)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → Ξ |
        1 - ε ≤ P.real {ξ : Ξ | Jtilde (zEpi ω) ξ ≤ tEpi ω ∧ g (zEpi ω) ξ ≤ 0}} :=
  measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le P hdim hZ_closed hZ_conv
    hJtilde_cont hJtilde_conv hJtilde_meas hg_cont hg_conv hg_meas hzEpi_mem hzEpi_min hzEpi_uniq
    htuple hε0.le hε1 (scenarioBinomialTail_le_of_scenarioSampleBound_le hε0 hε1 hβ0 hβ1 hN)

end EpigraphGuarantees


section NestedMarkovScenario

variable {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
  (P_θ : Measure Θ) [IsProbabilityMeasure P_θ] (κ : Kernel Θ H) [IsMarkovKernel κ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Nested Markov-kernel Campi--Garatti guarantee: under i.i.d. joint sampling from `P_θ ⊗ₘ κ`,
whenever `ε₁, ε₂ ∈ [0, 1]` and `scenarioBinomialTail N d (ε₁ * ε₂) ≤ β`, with `(P_θ ⊗ₘ κ)^N`-
probability at least `1 - β` the scenario optimizer `zstar ω` satisfies the nested chance
constraint `P_θ{θ | (κ θ){η | g(zstar ω, (θ, η)) ≤ 0} ≥ 1 - ε₁} ≥ 1 - ε₂`. -/
theorem measureReal_nested_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Θ × H → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Θ × H) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Θ × H,
      ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
        IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hB : scenarioBinomialTail N d (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ω : Fin N → Θ × H |
        1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η : H | g (zstar ω) (θ, η) ≤ 0}}} := by
  have hjoint := measureReal_satisfied_ge_of_scenarioBinomialTail_le (P_θ ⊗ₘ κ) hd hdim hZ_closed
    hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq htuple
    (mul_nonneg hε₁0 hε₂0) ((mul_le_of_le_one_left hε₂0 hε₁1).trans hε₂1) hB
  refine hjoint.trans (measureReal_mono fun ω hω ↦ ?_)
  exact measureReal_nested_of_compProd_ge P_θ κ
    (measurableSet_le (hg_meas (zstar ω)) measurable_const) hε₁0 hε₁1 hε₂0 hε₂1 hω

/-- Simultaneous risk-splitting nested Markov-kernel Campi--Garatti guarantee: whenever
`εbar ∈ [0, 1]` and `scenarioBinomialTail N d εbar ≤ β`, with `(P_θ ⊗ₘ κ)^N`-probability at least
`1 - β` the scenario optimizer `zstar ω` simultaneously satisfies the nested chance constraint for
all `ε₁, ε₂ ∈ [0, 1]` with `εbar ≤ ε₁ * ε₂`. -/
theorem measureReal_forall_nested_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    {J₀ : E → ℝ} (hJ₀_cont : Continuous J₀) (hJ₀_conv : ConvexOn ℝ Z J₀)
    {g : E → Θ × H → ℝ} (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zstar : (Fin N → Θ × H) → E}
    (hz_mem : ∀ ω, zstar ω ∈ Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0})
    (hz_min : ∀ ω, IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) (zstar ω))
    (hz_uniq : ∀ ω z, z ∈ Z ∩ (⋂ i : Fin N, {z | g z (ω i) ≤ 0}) →
      IsMinOn J₀ (Z ∩ ⋂ i : Fin N, {z | g z (ω i) ≤ 0}) z → z = zstar ω)
    (htuple : ∀ ω' : Fin (d + 1) → Θ × H,
      ∃! z, z ∈ Z ∩ (⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) ∧
        IsMinOn J₀ (Z ∩ ⋂ i : Fin (d + 1), {z | g z (ω' i) ≤ 0}) z)
    {εbar β : ℝ} (hε0 : 0 ≤ εbar) (hε1 : εbar ≤ 1) (hB : scenarioBinomialTail N d εbar ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ω : Fin N → Θ × H |
        ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1, εbar ≤ ε₁ * ε₂ →
          1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η : H | g (zstar ω) (θ, η) ≤ 0}}} := by
  have hjoint := measureReal_satisfied_ge_of_scenarioBinomialTail_le (P_θ ⊗ₘ κ) hd hdim hZ_closed
    hZ_conv hJ₀_cont hJ₀_conv hg_cont hg_conv hg_meas hz_mem hz_min hz_uniq htuple hε0 hε1 hB
  refine hjoint.trans (measureReal_mono fun ω hω ε₁ hε₁ ε₂ hε₂ hprod ↦ ?_)
  exact forall_measureReal_nested_of_compProd_ge P_θ κ
    (measurableSet_le (hg_meas (zstar ω)) measurable_const) hω ε₁ hε₁ ε₂ hε₂ hprod

/-- Nested Markov-kernel epigraph scenario guarantee: for any `d : ℕ` (including `d = 0`), whenever
`ε₁, ε₂ ∈ [0, 1]` and `scenarioBinomialTail N (d + 1) (ε₁ * ε₂) ≤ β`, with `(P_θ ⊗ₘ κ)^N`-
probability at least `1 - β` the epigraph optimizer `(zEpi ω, tEpi ω)` satisfies the nested joint
cost-and-constraint guarantee at levels `(ε₁, ε₂)`. -/
theorem measureReal_epigraph_nested_satisfied_ge_of_scenarioBinomialTail_le
    {d N : ℕ} (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z) {Jtilde g : E → Θ × H → ℝ}
    (hJtilde_cont : ∀ ξ, Continuous (fun z ↦ Jtilde z ξ))
    (hJtilde_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ Jtilde z ξ))
    (hJtilde_meas : ∀ z, Measurable (fun ξ ↦ Jtilde z ξ))
    (hg_cont : ∀ ξ, Continuous (fun z ↦ g z ξ))
    (hg_conv : ∀ ξ, ConvexOn ℝ Z (fun z ↦ g z ξ)) (hg_meas : ∀ z, Measurable (fun ξ ↦ g z ξ))
    {zEpi : (Fin N → Θ × H) → E} {tEpi : (Fin N → Θ × H) → ℝ}
    (hzEpi_mem : ∀ ω, (zEpi ω, tEpi ω) ∈ (Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0})
    (hzEpi_min : ∀ ω, IsMinOn Prod.snd ((Z ×ˢ univ) ∩
      ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) (zEpi ω, tEpi ω))
    (hzEpi_uniq : ∀ ω (p : E × ℝ), p ∈ (Z ×ˢ univ) ∩
      (⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) →
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin N, {p : E × ℝ | max (Jtilde p.1 (ω i) - p.2) (g p.1 (ω i)) ≤ 0}) p →
      p = (zEpi ω, tEpi ω))
    (htuple : ∀ ω' : Fin (d + 2) → Θ × H, ∃! p : E × ℝ,
      p ∈ (Z ×ˢ univ) ∩
        (⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) ∧
      IsMinOn Prod.snd ((Z ×ˢ univ) ∩
        ⋂ i : Fin (d + 2), {p : E × ℝ | max (Jtilde p.1 (ω' i) - p.2) (g p.1 (ω' i)) ≤ 0}) p)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hB : scenarioBinomialTail N (d + 1) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ω : Fin N → Θ × H |
        1 - ε₂ ≤ P_θ.real {θ : Θ |
          1 - ε₁ ≤ (κ θ).real {η : H |
            Jtilde (zEpi ω) (θ, η) ≤ tEpi ω ∧ g (zEpi ω) (θ, η) ≤ 0}}} := by
  have hjoint := measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le (P_θ ⊗ₘ κ) hdim
    hZ_closed hZ_conv hJtilde_cont hJtilde_conv hJtilde_meas hg_cont hg_conv hg_meas
    hzEpi_mem hzEpi_min hzEpi_uniq htuple (mul_nonneg hε₁0 hε₂0)
    ((mul_le_of_le_one_left hε₂0 hε₁1).trans hε₂1) hB
  refine hjoint.trans (measureReal_mono fun ω hω ↦ ?_)
  exact measureReal_nested_of_compProd_ge P_θ κ
    ((measurableSet_le (hJtilde_meas (zEpi ω)) measurable_const).inter
      (measurableSet_le (hg_meas (zEpi ω)) measurable_const)) hε₁0 hε₁1 hε₂0 hε₂1 hω

end NestedMarkovScenario

end PaperLib.ChanceConstrained
