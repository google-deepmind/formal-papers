module

public import PaperLib.Combinatorics.DenseGraphLimits.ColorBuckets
public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.CutDistance
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Probability.LargeDeviations.Dirac

/-!
# Chatterjee--Varadhan Large Deviation Principle for Binomial Random Graphs

This module proves the full Chatterjee--Varadhan large deviation principle for binomial random
graphs `G(n, p)` pushed forward to the compact cut-metric graphon space `GraphonSpaceI` at speed
`1 / n ^ 2` with good rate function `graphonRateENNReal p`, together with its `p = 1 / 2`
microcanonical cardinality corollaries and edge-density contraction witnesses:

1. **Graphon-space law of `G(n, p)`** (`binomialRandomGraphonLaw`): pushforward of
   `SimpleGraph.binomialRandom (Fin n) p` along `G ↦ SeparationQuotient.mk (finiteGraphGraphon G)`,
   probability measure instance, evaluation on measurable sets, and boundary identifications at
   `p = 0` (`dirac [W₀]`) and `p = 1` (`dirac [W_{K_n}]`, converging in cut metric at rate `≤ 1 / n`
   to `[W₁]`).
2. **Chatterjee--Varadhan LDP** (`hasLDP_binomialRandomGraphonLaw`): open-set lower bound for
   `p ∈ (0, 1)` via `sampleGraph_cutDist_tendsto_inProbability` and the finite-graph KL divergence
   bound (`RateFunction.lean`); closed-set upper bound via Frieze--Kannan weak regularity colorings
   and edge-bucket estimates (`ColorBuckets.lean`); and boundary `p ∈ {0, 1}` Dirac/exponential
   cases.
3. **Uniform `p = 1 / 2` exponential graph counts**: open lower and closed upper asymptotic bounds
   for `Real.log (Nat.card (A n)) / n ^ 2` for graph families sandwiched between open and closed
   sets in `GraphonSpaceI`, plus eventual nonemptiness on nonempty open sets.
4. **Concentration and contraction witnesses**: exponential decay outside any cut-metric ball around
   `[W_p]` for `p ∈ (0, 1)` and continuous contraction along `homDensityOnSpace H` (recovering the
   exact Bernoulli rate `bernoulliRate p q > 0` for edge density deviations `t(K₂, W_G) ≈ q ≠ p`).

## Main declarations

- `TauCeti.DenseGraphLimits.binomialRandomGraphonLaw`,
  `TauCeti.DenseGraphLimits.binomialRandomGraphonLaw_def`,
  `TauCeti.DenseGraphLimits.measurable_mk_finiteGraphGraphon`,
  `TauCeti.DenseGraphLimits.binomialRandomGraphonLaw_apply`: graphon-space law of `G(n, p)`.
- `TauCeti.DenseGraphLimits.hasLDP_binomialRandomGraphonLaw`: Chatterjee--Varadhan LDP on
  `GraphonSpaceI` at speed `1 / n ^ 2` with rate `graphonRateENNReal p` for every `p : I`.
- `TauCeti.DenseGraphLimits.eventually_card_pos_of_isOpen`,
  `TauCeti.DenseGraphLimits.le_liminf_div_sq_log_card_of_mem_isOpen`,
  `TauCeti.DenseGraphLimits.le_liminf_div_sq_log_card_of_isOpen`,
  `TauCeti.DenseGraphLimits.limsup_div_sq_log_card_le_of_isClosed`: asymptotic exponential
  growth-rate bounds at `p = 1 / 2` for sandwiched finite-graph sets.
- `TauCeti.DenseGraphLimits.exists_pos_inf_graphonRateENNReal_compl_ball`,
  `TauCeti.DenseGraphLimits.limsup_log_binomialRandom_cutDist_ge_lt_zero`,
  `TauCeti.DenseGraphLimits.hasLDP_map_homDensityOnSpace`,
  `TauCeti.DenseGraphLimits.contractedRate_homDensity_top_fin_two`: concentration outside balls
  around `[W_p]`, contraction principle along `homDensityOnSpace`, and exact edge-density
  rate witness.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-! ### 1. Graphon-space law of `G(n, p)` and boundary `p ∈ {0, 1}` geometry -/

section LawDefinition

/-- Pushforward of the binomial random graph law `SimpleGraph.binomialRandom (Fin n) p` to
`GraphonSpaceI` along `G ↦ SeparationQuotient.mk (finiteGraphGraphon G)`. -/
def binomialRandomGraphonLaw (p : I) (n : ℕ) : Measure GraphonSpaceI :=
  (SimpleGraph.binomialRandom (Fin n) p).map
    fun G : SimpleGraph (Fin n) ↦ (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)

/-- Definitional unfolding of `binomialRandomGraphonLaw`. -/
theorem binomialRandomGraphonLaw_def (p : I) (n : ℕ) :
    binomialRandomGraphonLaw p n =
      (SimpleGraph.binomialRandom (Fin n) p).map
        fun G : SimpleGraph (Fin n) ↦
          (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI) := by
  rfl

/-- Embedding finite graphs on `Fin n` into `GraphonSpaceI` is measurable since
`SimpleGraph (Fin n)` is finite and has measurable singletons. -/
theorem measurable_mk_finiteGraphGraphon (n : ℕ) :
    Measurable fun G : SimpleGraph (Fin n) ↦
      (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI) :=
  measurable_of_countable _

instance instIsProbabilityMeasure_binomialRandomGraphonLaw (p : I) (n : ℕ) :
    IsProbabilityMeasure (binomialRandomGraphonLaw p n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mk_finiteGraphGraphon n).aemeasurable).2
    inferInstance

@[simp, grind =]
theorem binomialRandomGraphonLaw_apply (p : I) (n : ℕ) {s : Set GraphonSpaceI}
    (hs : MeasurableSet s) :
    binomialRandomGraphonLaw p n s =
      SimpleGraph.binomialRandom (Fin n) p
        {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ s} := by
  rw [binomialRandomGraphonLaw_def, Measure.map_apply (measurable_mk_finiteGraphGraphon n) hs]
  rfl

private theorem mk_finiteGraphGraphon_bot (n : ℕ) :
    (SeparationQuotient.mk (finiteGraphGraphon (⊥ : SimpleGraph (Fin n))) : GraphonSpaceI) =
      SeparationQuotient.mk (Graphon.const (volume : Measure I) 0) := by
  rw [graphonSpace_mk_eq_mk_iff, cutDist_const_right]
  refine le_antisymm ?_ (cutNorm_nonneg _ _)
  refine cutNorm_le_of_forall_abs_le volume _ (C := 0) fun x y ↦ ?_
  simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, Graphon.const_apply,
    Set.Icc.coe_zero, sub_zero, finiteGraphGraphon_apply]
  split_ifs with hadj
  · rw [SimpleGraph.map_adj] at hadj
    rcases hadj with ⟨u, v, huv, _⟩
    simp at huv
  · simp

@[simp]
theorem binomialRandomGraphonLaw_zero (n : ℕ) :
    binomialRandomGraphonLaw 0 n =
      Measure.dirac (SeparationQuotient.mk (Graphon.const (volume : Measure I) 0)) := by
  rw [binomialRandomGraphonLaw_def, SimpleGraph.binomialRandom_zero,
    Measure.map_dirac' (measurable_mk_finiteGraphGraphon n), mk_finiteGraphGraphon_bot]

theorem binomialRandomGraphonLaw_one (n : ℕ) :
    binomialRandomGraphonLaw 1 n =
      Measure.dirac (SeparationQuotient.mk (finiteGraphGraphon (⊤ : SimpleGraph (Fin n)))) := by
  rw [binomialRandomGraphonLaw_def, SimpleGraph.binomialRandom_one,
    Measure.map_dirac' (measurable_mk_finiteGraphGraphon n)]

/-- On `Fin n` with `0 < n`, `[finiteGraphGraphon (⊤ : SimpleGraph (Fin n))]` lies at cut metric
distance at most `1 / n` from `[Graphon.const volume 1]`. -/
theorem dist_mk_finiteGraphGraphon_top_const_one_le {n : ℕ} (hn : 0 < n) :
    dist (SeparationQuotient.mk (finiteGraphGraphon (⊤ : SimpleGraph (Fin n))) : GraphonSpaceI)
        (SeparationQuotient.mk (Graphon.const (volume : Measure I) 1)) ≤
      1 / (n : ℝ) := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  have hconst_comap :
      Graphon.const (volume : Measure I) (1 : I) =
        (Graphon.const (uniformOn (Set.univ : Set (Fin n))) (1 : I)).comap
          (unitInterval.cellFin n) unitInterval.measurable_cellFin volume := by
    ext x y
    simp
  rw [dist_graphonSpace_mk_mk, finiteGraphGraphon_eq_comap (⊤ : SimpleGraph (Fin n)), hconst_comap,
    cutDist_comap_right _ _ unitInterval.measurePreserving_cellFin, cutDist_comm,
    cutDist_comap_right _ _ unitInterval.measurePreserving_cellFin, cutDist_comm]
  refine (cutDist_le_cutNorm_sub _ _).trans ?_
  refine cutNorm_le (uniformOn (Set.univ : Set (Fin n))) fun S _ T _ ↦ ?_
  let A : Finset (Fin n) := S.toFinite.toFinset
  let B : Finset (Fin n) := T.toFinite.toFinset
  rw [show S = (A : Set (Fin n)) from S.toFinite.coe_toFinset.symm,
    show T = (B : Set (Fin n)) from T.toFinite.coe_toFinset.symm,
    SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
  have hterm : ∀ i j : Fin n,
      ((finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin n))).toSymmKernel -
        (Graphon.const (uniformOn (Set.univ : Set (Fin n))) (1 : I)).toSymmKernel) i j =
        if i = j then (-1 : ℝ) else 0 := fun i j ↦ by
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply, SimpleGraph.top_adj, Graphon.const_apply, Set.Icc.coe_one]
    by_cases hij : i = j <;> simp [hij]
  have hsum :
      (∑ i ∈ A, ∑ j ∈ B,
        ((finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin n))).toSymmKernel -
          (Graphon.const (uniformOn (Set.univ : Set (Fin n))) (1 : I)).toSymmKernel) i j) =
        -((A ∩ B).card : ℝ) := by
    simp_rw [hterm, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcard_le : ((A ∩ B).card : ℝ) ≤ n := by
    exact_mod_cast (A ∩ B).card_le_univ.trans_eq (Fintype.card_fin n)
  rw [hsum, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _),
    div_le_div_iff₀ (sq_pos_of_pos hnpos) hnpos]
  nlinarith

end LawDefinition

/-! ### 2. Boundary cases `p ∈ {0, 1}` and open-set lower bound for `p ∈ (0, 1)` -/

section BoundaryAndOpenLower

private theorem eventually_pos_inv_sq :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n : NNReal) ^ 2)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  exact inv_pos.2 (pow_pos hn0 2)

private theorem hasLDP_binomialRandomGraphonLaw_zero :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : NNReal) ^ 2)⁻¹)
      (binomialRandomGraphonLaw 0) (graphonRateENNReal 0) := by
  classical
  let x₀ : GraphonSpaceI := SeparationQuotient.mk (Graphon.const (volume : Measure I) 0)
  have hdirac := TauCeti.Probability.hasLDP_dirac (X := GraphonSpaceI) atTop
    eventually_pos_inv_sq x₀
  have hrate : (fun x : GraphonSpaceI ↦ if x = x₀ then (0 : ℝ≥0∞) else ⊤) =
      graphonRateENNReal 0 := by
    ext x
    rw [graphonRateENNReal_def]
    simp only [Set.Icc.coe_zero, Set.mem_Ioo, lt_self_iff_false, false_and, ↓reduceIte,
      dist_eq_zero]
    rfl
  rw [← hrate]
  convert hdirac using 1
  funext n
  exact binomialRandomGraphonLaw_zero n

private theorem hasLDP_binomialRandomGraphonLaw_one :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : NNReal) ^ 2)⁻¹)
      (binomialRandomGraphonLaw 1) (graphonRateENNReal 1) := by
  classical
  let x₁ : GraphonSpaceI := SeparationQuotient.mk (Graphon.const (volume : Measure I) (1 : I))
  have htend :
      Tendsto (fun n : ℕ ↦
        (SeparationQuotient.mk (finiteGraphGraphon (⊤ : SimpleGraph (Fin n))) : GraphonSpaceI))
        atTop (𝓝 x₁) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max 1 (N + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 (N + 1)).trans hn
    have hnN : N + 1 ≤ n := (le_max_right 1 (N + 1)).trans hn
    calc dist (SeparationQuotient.mk (finiteGraphGraphon (⊤ : SimpleGraph (Fin n))) :
            GraphonSpaceI) x₁
        ≤ 1 / (n : ℝ) := dist_mk_finiteGraphGraphon_top_const_one_le hn1
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
          exact_mod_cast hnN
      _ < ε := hN
  have hrate_eq : ∀ x : GraphonSpaceI,
      graphonRateENNReal (1 : I) x = if x = x₁ then 0 else ⊤ := fun x ↦ by
    rw [graphonRateENNReal_def]
    simp only [Set.Icc.coe_one, Set.mem_Ioo, lt_self_iff_false, and_false, ↓reduceIte,
      dist_eq_zero]
    rfl
  have hinf_mem : ∀ A : Set GraphonSpaceI, x₁ ∈ A → ⨅ x ∈ A, graphonRateENNReal 1 x = 0 := by
    intro A hxA
    refine le_antisymm (iInf₂_le_of_le x₁ hxA ?_) bot_le
    rw [hrate_eq, ite_eq_left rfl]
  have hinf_notMem : ∀ A : Set GraphonSpaceI,
      x₁ ∉ A → ⨅ x ∈ A, graphonRateENNReal 1 x = ⊤ := by
    intro A hxA
    refine le_antisymm le_top (le_iInf₂ fun x hx ↦ ?_)
    have hne : x ≠ x₁ := fun h ↦ hxA (h ▸ hx)
    rw [hrate_eq, ite_eq_right hne]
  refine ⟨lowerSemicontinuous_graphonRateENNReal 1, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · by_cases hx : x₁ ∈ G
    · have hev : ∀ᶠ n : ℕ in atTop, binomialRandomGraphonLaw 1 n G = 1 := by
        filter_upwards [htend.eventually (hG.mem_nhds hx)] with n hn
        rw [binomialRandomGraphonLaw_one, Measure.dirac_apply' _ hG.measurableSet,
          Set.indicator_of_mem hn]
        rfl
      rw [hinf_mem G hx, ENNReal.toEReal_zero, neg_zero]
      exact (Eq.trans (liminf_congr (hev.mono fun n hn ↦ by
        rw [hn, ENNReal.log_one, mul_zero])) (liminf_const (0 : EReal))).ge
    · simp [hinf_notMem G hx]
  · by_cases hx : x₁ ∈ F
    · rw [hinf_mem F hx, ENNReal.toEReal_zero, neg_zero]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      have hle : ENNReal.log (binomialRandomGraphonLaw 1 n F) ≤ 0 :=
        ENNReal.log_le_zero_iff.2 prob_le_one
      exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast NNReal.coe_nonneg _) hle
    · have hev : ∀ᶠ n : ℕ in atTop,
          binomialRandomGraphonLaw 1 n F = 0 ∧ (0 : ℝ≥0) < ((n : NNReal) ^ 2)⁻¹ := by
        filter_upwards [htend.eventually (hF.isOpen_compl.mem_nhds hx),
          eventually_pos_inv_sq] with n hn hspeed
        refine ⟨?_, hspeed⟩
        rw [binomialRandomGraphonLaw_one, Measure.dirac_apply' _ hF.measurableSet,
          Set.indicator_of_notMem hn]
      rw [hinf_notMem F hx, EReal.coe_ennreal_top, EReal.neg_top]
      exact (Eq.trans (limsup_congr (hev.mono fun n ⟨hm, hspeed⟩ ↦ by
        rw [hm, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hspeed)]))
        limsup_const_bot).le

private theorem binomialRandom_ne_zero_of_mem_Ioo {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) p {G} ≠ 0 := by
  rw [SimpleGraph.binomialRandom_singleton]
  have hp1 : 0 < unitInterval.toNNReal p := by
    rw [← NNReal.coe_pos, unitInterval.coe_toNNReal]
    exact hp.1
  have hp2 : 0 < unitInterval.toNNReal (σ p) := by
    rw [← NNReal.coe_pos, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    exact sub_pos.2 hp.2
  positivity

private theorem lower_bound_at_point_of_mem_Ioo {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {G : Set GraphonSpaceI} (hG : IsOpen G) {x : GraphonSpaceI} (hx : x ∈ G) :
    -((graphonRateENNReal p x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦
        ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n G))
        atTop := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG _ hx
  let E (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {H : SimpleGraph (Fin n) | cutDist (finiteGraphGraphon H) W < r}
  have hQ_compl :
      Tendsto (fun n : ℕ ↦ (sampleGraph W n).real (E n)ᶜ) atTop (𝓝 0) := by
    simpa [E, Set.compl_ofPred, not_lt] using sampleGraph_cutDist_tendsto_inProbability W hr
  have hQ_tend : Tendsto (fun n : ℕ ↦ (sampleGraph W n).real (E n)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (sampleGraph W n).real (E n)ᶜ) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hQ_compl
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hadd := probReal_add_probReal_compl (μ := sampleGraph W n) (E n).to_countable.measurableSet
    linarith
  let lb (n : ℕ) : ℝ :=
    ((sampleGraph W n).real (E n) * Real.log ((sampleGraph W n).real (E n)) -
        Real.exp (-1) - (n : ℝ) ^ 2 * graphonRate (p : ℝ) W) /
      ((n : ℝ) ^ 2 * (sampleGraph W n).real (E n))
  have hlb_tend : Tendsto lb atTop (𝓝 (-graphonRate (p : ℝ) W)) := by
    have hnum_first :
        Tendsto (fun n : ℕ ↦
          (sampleGraph W n).real (E n) * Real.log ((sampleGraph W n).real (E n)) -
            Real.exp (-1)) atTop (𝓝 (1 * Real.log 1 - Real.exp (-1))) :=
      (hQ_tend.mul (Real.continuousAt_log one_ne_zero |>.tendsto.comp hQ_tend)).sub_const _
    have hsq_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [inv_pow] using h1.pow 2
    have hterm1 :
        Tendsto (fun n : ℕ ↦
          ((sampleGraph W n).real (E n) * Real.log ((sampleGraph W n).real (E n)) -
              Real.exp (-1)) /
            ((n : ℝ) ^ 2 * (sampleGraph W n).real (E n))) atTop (𝓝 0) := by
      have hrewrite :
          (fun n : ℕ ↦
            ((sampleGraph W n).real (E n) * Real.log ((sampleGraph W n).real (E n)) -
                Real.exp (-1)) /
              ((n : ℝ) ^ 2 * (sampleGraph W n).real (E n))) =
            fun n : ℕ ↦
              (((sampleGraph W n).real (E n) * Real.log ((sampleGraph W n).real (E n)) -
                  Real.exp (-1)) / (sampleGraph W n).real (E n)) * ((n : ℝ) ^ 2)⁻¹ := by
        funext n
        ring
      rw [hrewrite, ← mul_zero ((1 * Real.log 1 - Real.exp (-1)) / 1)]
      exact (hnum_first.div hQ_tend one_ne_zero).mul hsq_tend
    have hterm2 :
        Tendsto (fun n : ℕ ↦ graphonRate (p : ℝ) W / (sampleGraph W n).real (E n)) atTop
          (𝓝 (graphonRate (p : ℝ) W)) := by
      have h := (tendsto_const_nhds (x := graphonRate (p : ℝ) W)).div hQ_tend one_ne_zero
      rw [div_one] at h
      exact h
    have hdiff := hterm1.sub hterm2
    rw [zero_sub] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      hQ_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hQ
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hQ0 : (sampleGraph W n).real (E n) ≠ 0 := by linarith
    dsimp only [lb]
    field_simp [hn0, hQ0]
  have hlb_ereal :
      Tendsto (fun n : ℕ ↦ (lb n : EReal)) atTop (𝓝 ((-graphonRate (p : ℝ) W : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlb_tend
  have hle :
      ∀ᶠ n : ℕ in atTop,
        (lb n : EReal) ≤
          ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n G) := by
    filter_upwards [eventually_ge_atTop 1,
      hQ_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hQ
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hQ_pos : 0 < (sampleGraph W n).real (E n) := by linarith
    have hB_nonneg : 0 ≤ (n : ℝ) ^ 2 * graphonRate (p : ℝ) W :=
      mul_nonneg hn_pos.le (graphonRate_nonneg hp W)
    have hkl := measureReal_pos_and_mul_log_le_of_klDiv_le (sampleGraph W n)
      (SimpleGraph.binomialRandom (Fin n) p) (binomialRandom_ne_zero_of_mem_Ioo hp)
      (klDiv_sampleGraph_binomialRandom_le_sq hp W n) hB_nonneg hQ_pos
    have hsub :
        E n ⊆ {H : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon H) ∈ G} :=
      fun H hH ↦ hball (by simpa [Metric.mem_ball, dist_graphonSpace_mk_mk, E] using hH)
    have hP_le :
        (SimpleGraph.binomialRandom (Fin n) p).real (E n) ≤
          (binomialRandomGraphonLaw p n).real G := by
      rw [Measure.real, Measure.real, binomialRandomGraphonLaw_apply p n hG.measurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hP_pos : 0 < (binomialRandomGraphonLaw p n).real G := hkl.1.trans_le hP_le
    have hmeas_pos : 0 < binomialRandomGraphonLaw p n G := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      simp [Measure.real, h0] at hP_pos
    have hlog_le : Real.log ((SimpleGraph.binomialRandom (Fin n) p).real (E n)) ≤
        Real.log ((binomialRandomGraphonLaw p n).real G) :=
      Real.log_le_log hkl.1 hP_le
    have hdiv_le :
        lb n ≤ (((n : ℝ) ^ 2)⁻¹) * Real.log ((binomialRandomGraphonLaw p n).real G) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le hQ_pos.le
      have hdiv := (div_le_div_iff_of_pos_right (mul_pos hn_pos hQ_pos)).2 (hkl.2.trans hmul)
      refine hdiv.trans_eq ?_
      field_simp [hn_pos.ne', hQ_pos.ne']
    rw [ENNReal.log_pos_real hmeas_pos.ne' (measure_ne_top _ _)]
    simp only [NNReal.coe_natCast, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.2 hdiv_le
  have hrate_eq : -((graphonRateENNReal p (SeparationQuotient.mk W) : ℝ≥0∞) : EReal) =
      ((-graphonRate (p : ℝ) W : ℝ) : EReal) := by
    rw [graphonRateENNReal_of_mem_Ioo hp, graphonRateOnSpace_mk, EReal.coe_ennreal_ofReal,
      max_eq_left (graphonRate_nonneg hp W), EReal.coe_neg]
  rw [hrate_eq, ← hlb_ereal.liminf_eq]
  exact liminf_le_liminf hle

private theorem hasLDP_lowerBound_binomialRandomGraphonLaw_of_mem_Ioo {p : I}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {G : Set GraphonSpaceI} (hG : IsOpen G) :
    -((⨅ x ∈ G, graphonRateENNReal p x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦
        ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n G))
        atTop := by
  by_cases hne : G.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    set rENN : ℝ≥0∞ := ⨅ x ∈ G, graphonRateENNReal p x
    have hx₀_lt : graphonRateENNReal p x₀ < ⊤ := by
      rw [graphonRateENNReal_of_mem_Ioo hp]
      exact ENNReal.ofReal_lt_top
    have hr_lt : rENN < ⊤ := (iInf₂_le x₀ hx₀).trans_lt hx₀_lt
    rw [← EReal.coe_ennreal_toReal hr_lt.ne, ← EReal.coe_neg]
    by_contra hcontra
    push Not at hcontra
    obtain ⟨a, haL, ha_lt⟩ := EReal.exists_between_coe_real hcontra
    have ha_real : a < -rENN.toReal := EReal.coe_lt_coe_iff.1 ha_lt
    have hr_lt_ofReal : rENN < ENNReal.ofReal (-a) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hr_lt.ne).2 (by linarith)
    obtain ⟨x, hx⟩ := iInf_lt_iff.1 hr_lt_ofReal
    obtain ⟨hxG, hx_lt⟩ := iInf_lt_iff.1 hx
    have hx_ereal :
        ((graphonRateENNReal p x : ℝ≥0∞) : EReal) < ((-a : ℝ) : EReal) := by
      calc ((graphonRateENNReal p x : ℝ≥0∞) : EReal)
          < ((ENNReal.ofReal (-a) : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_lt_coe_ennreal_iff.2 hx_lt
        _ = ((-a : ℝ) : EReal) := by
            have hnonneg : 0 ≤ -a := by linarith [ENNReal.toReal_nonneg (a := rENN)]
            rw [EReal.coe_ennreal_ofReal, max_eq_left hnonneg]
    have hpt := lower_bound_at_point_of_mem_Ioo hp hG hxG
    have hneg_gt : (a : EReal) < -((graphonRateENNReal p x : ℝ≥0∞) : EReal) := by
      have hneg := EReal.neg_lt_neg_iff.2 hx_ereal
      rwa [EReal.coe_neg a, neg_neg] at hneg
    exact (haL.trans (hneg_gt.trans_le hpt)).false
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    simp

end BoundaryAndOpenLower

/-! ### 3. Closed-set upper bound for `p ∈ (0, 1)` -/

section ClosedUpperBound

private theorem exists_pos_forall_mem_closed_lt_graphonRateOnSpace (p : ℝ)
    {F : Set GraphonSpaceI} (hF : IsClosed F) (hne : F.Nonempty) {y : ℝ}
    (hy : ∀ z ∈ F, y < graphonRateOnSpace p z) :
    ∃ δ > 0, ∀ z ∈ F, ∀ u : GraphonSpaceI, dist u z ≤ δ → y < graphonRateOnSpace p u := by
  have hU_open : IsOpen ((graphonRateOnSpace p : GraphonSpaceI → ℝ) ⁻¹' Set.Ioi y) :=
    lowerSemicontinuous_iff_isOpen_preimage.1 (lowerSemicontinuous_graphonRateOnSpace p) y
  have hρ_ex : ∀ z : F, ∃ ρ > 0,
      Metric.ball (z : GraphonSpaceI) (2 * ρ) ⊆
        (graphonRateOnSpace p : GraphonSpaceI → ℝ) ⁻¹' Set.Ioi y := by
    intro z
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU_open z.val (hy z.val z.property)
    exact ⟨R / 2, half_pos hR, by simpa [two_mul] using hball⟩
  choose ρ hρ_pos hρ_ball using hρ_ex
  obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover
    (fun z : F ↦ Metric.ball (z : GraphonSpaceI) (ρ z)) (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have htne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx := ht hx₀
    simp [hemp] at hx
  refine ⟨t.inf' htne ρ, (Finset.lt_inf'_iff htne).2 fun z _ ↦ hρ_pos z, fun z hz u huz ↦ ?_⟩
  have hcov := ht hz
  simp only [Set.mem_iUnion, exists_prop] at hcov
  obtain ⟨z₀, hz₀t, hz₀ball⟩ := hcov
  have hdist_lt : dist u (z₀ : GraphonSpaceI) < 2 * ρ z₀ := by
    have hinf : t.inf' htne ρ ≤ ρ z₀ := Finset.inf'_le ρ hz₀t
    have hz_lt : dist z (z₀ : GraphonSpaceI) < ρ z₀ := Metric.mem_ball.1 hz₀ball
    linarith [dist_triangle u z (z₀ : GraphonSpaceI)]
  exact hρ_ball z₀ (Metric.mem_ball.2 hdist_lt)

private lemma hasLDP_upperBound_binomialRandomGraphonLaw_of_mem_Ioo {p : I}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {F : Set GraphonSpaceI} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦
        ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n F))
        atTop ≤
      -((⨅ x ∈ F, graphonRateENNReal p x : ℝ≥0∞) : EReal) := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    set rENN : ℝ≥0∞ := ⨅ x ∈ F, graphonRateENNReal p x
    have hx₀_lt : graphonRateENNReal p x₀ < ⊤ := by
      rw [graphonRateENNReal_of_mem_Ioo hp]
      exact ENNReal.ofReal_lt_top
    have hr_lt : rENN < ⊤ := (iInf₂_le x₀ hx₀).trans_lt hx₀_lt
    set rReal : ℝ := rENN.toReal
    suffices hfor : ∀ y : ℝ, y < rReal →
        limsup (fun n : ℕ ↦
          ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n F))
          atTop ≤ ((-y : ℝ) : EReal) by
      rw [← EReal.coe_ennreal_toReal hr_lt.ne, ← EReal.coe_neg]
      by_contra hcontra
      push Not at hcontra
      obtain ⟨a, ha_gt, haL⟩ := EReal.exists_between_coe_real hcontra
      have ha_real : -rReal < a := EReal.coe_lt_coe_iff.1 ha_gt
      have hbad := hfor (-a) (by linarith)
      rw [neg_neg] at hbad
      exact (haL.trans_le hbad).false
    intro y hy_lt
    by_cases hy0 : y < 0
    · refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      have hlog : ENNReal.log (binomialRandomGraphonLaw p n F) ≤ 0 :=
        ENNReal.log_le_zero_iff.2 prob_le_one
      have hmul : ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
          ENNReal.log (binomialRandomGraphonLaw p n F) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast NNReal.coe_nonneg _) hlog
      exact hmul.trans (EReal.coe_le_coe_iff.2 (by linarith))
    · have hy_nonneg : 0 ≤ y := not_lt.1 hy0
      set ε₀ : ℝ := (rReal - y) / 4
      have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
      set y₁ : ℝ := y + 2 * ε₀
      have hy₁_lt : y₁ < rReal := by dsimp [y₁, ε₀]; linarith
      have hgt : ∀ z ∈ F, y₁ < graphonRateOnSpace (p : ℝ) z := fun z hz ↦ by
        have hle : rENN ≤ graphonRateENNReal p z := iInf₂_le z hz
        rw [graphonRateENNReal_of_mem_Ioo hp] at hle
        have hto : rReal ≤ graphonRateOnSpace (p : ℝ) z := by
          have := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
          rwa [ENNReal.toReal_ofReal (graphonRateOnSpace_nonneg hp z)] at this
        linarith
      obtain ⟨δ, hδ, hclose⟩ :=
        exists_pos_forall_mem_closed_lt_graphonRateOnSpace (p : ℝ) hF ⟨x₀, hx₀⟩ hgt
      set Kmax : ℕ := 4 ^ Nat.ceil (1 / δ ^ 2)
      obtain ⟨N₀, hN₀⟩ := sum_upperColorPairs_bernoulliRate_ge hp hε₀ Kmax
      set C : ℕ := (upperColorPairs Kmax).card
      have hC_nonneg : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
      have hKmax_pos : (0 : ℝ) < Kmax := by dsimp [Kmax]; positivity
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((Real.log (Kmax : ℝ) + 2 * (C : ℝ)) / ε₀)
      have hev_le : ∀ᶠ n : ℕ in atTop,
          ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) * ENNReal.log (binomialRandomGraphonLaw p n F) ≤
            ((-y : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop (max 1 (max N₀ N₁))] with n hn
        have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
        have hnN₀ : N₀ ≤ n := ((le_max_left N₀ N₁).trans (le_max_right 1 _)).trans hn
        have hnN₁ : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_right 1 _)).trans hn
        let _ : NeZero n := ⟨Nat.ne_of_gt hn1⟩
        let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
          SimpleGraph.instMeasurableSingletonClass
        let allM := Fintype.piFinset fun _ : upperColorPairs Kmax ↦ Finset.range (n ^ 2 + 1)
        let extM (m₀ : ∀ _ : upperColorPairs Kmax, ℕ) : Fin Kmax × Fin Kmax → ℕ :=
          fun q ↦ if hq : q ∈ upperColorPairs Kmax then m₀ ⟨q, hq⟩ else 0
        let B := (Finset.univ ×ˢ allM).filter fun p₀ : (Fin n → Fin Kmax) ×
            (∀ _ : upperColorPairs Kmax, ℕ) ↦
          (∀ q ∈ upperColorPairs Kmax, extM p₀.2 q ≤ (colorBucketEdges p₀.1 q).card) ∧
          (y + ε₀) * (n : ℝ) ^ 2 ≤ ∑ q ∈ upperColorPairs Kmax,
            2 * ((colorBucketEdges p₀.1 q).card : ℝ) *
              bernoulliRate (p : ℝ) ((extM p₀.2 q : ℝ) / ((colorBucketEdges p₀.1 q).card : ℝ))
        have hF_cover :
            {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F} ⊆
              ((B.biUnion fun p₀ ↦ colorBucketGraphs p₀.1 (extM p₀.2)) :
                Set (SimpleGraph (Fin n))) := by
          intro G hG
          obtain ⟨c, hc⟩ := weak_regularity_coloring hδ G
          have hrate_gt : y₁ < graphonRate (p : ℝ) (colorStepGraphon n Kmax c G) := by
            have h1 := hclose (SeparationQuotient.mk (finiteGraphGraphon G)) hG
              (SeparationQuotient.mk ((colorStepGraphon n Kmax c G).comap
                (unitInterval.cellFin n) unitInterval.measurable_cellFin volume)) hc
            rwa [graphonRateOnSpace_mk,
              graphonRate_comap (p : ℝ) _ (unitInterval.measurePreserving_cellFin (m := n))] at h1
          have hexp_ge := hN₀ n hnN₀ c G
          have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          have hexp_ge' : (y + ε₀) * (n : ℝ) ^ 2 ≤ ∑ q ∈ upperColorPairs Kmax,
              2 * ((colorBucketEdges c q).card : ℝ) *
                bernoulliRate (p : ℝ) (((G.edgeFinset ∩ colorBucketEdges c q).card : ℝ) /
                  ((colorBucketEdges c q).card : ℝ)) := by
            have hmul := mul_lt_mul_of_pos_right hrate_gt hnpos
            have hy1_eq : y₁ * (n : ℝ) ^ 2 - ε₀ * (n : ℝ) ^ 2 = (y + ε₀) * (n : ℝ) ^ 2 := by
              dsimp only [y₁]; ring
            linarith
          let m₀ : ∀ _ : upperColorPairs Kmax, ℕ :=
            fun q ↦ (G.edgeFinset ∩ colorBucketEdges c q.val).card
          have hm₀_all : m₀ ∈ allM := by
            rw [Fintype.mem_piFinset]
            intro q
            rw [Finset.mem_range, Nat.lt_succ_iff]
            calc (G.edgeFinset ∩ colorBucketEdges c q.val).card
                ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
                  Finset.card_le_card
                    (Finset.inter_subset_right.trans (colorBucketEdges_subset_top _ _))
              _ = n.choose 2 := by
                  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
              _ ≤ n ^ 2 := by
                  rw [Nat.choose_two_right]
                  exact (Nat.div_le_self _ _).trans
                    ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)
          have hmemB : (c, m₀) ∈ B := by
            simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, hm₀_all,
              true_and, extM]
            refine ⟨fun q hq ↦ ?_, ?_⟩
            · simp only [hq, ↓reduceDIte, m₀]
              exact Finset.card_le_card Finset.inter_subset_right
            · refine hexp_ge'.trans_eq (Finset.sum_congr rfl fun q hq ↦ ?_)
              simp only [hq, ↓reduceDIte, m₀]
          rw [Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨(c, m₀), hmemB, ?_⟩
          rw [mem_colorBucketGraphs]
          intro q hq
          simp only [extM, hq, ↓reduceDIte, m₀]
        have hprob_le : (binomialRandomGraphonLaw p n).real F ≤
            ∑ p₀ ∈ B, (SimpleGraph.binomialRandom (Fin n) p).real
              (colorBucketGraphs p₀.1 (extM p₀.2) : Set (SimpleGraph (Fin n))) := by
          have hlaw : (binomialRandomGraphonLaw p n).real F =
              (SimpleGraph.binomialRandom (Fin n) p).real
                {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F} := by
            rw [Measure.real, Measure.real, binomialRandomGraphonLaw_apply p n hF.measurableSet]
          rw [hlaw]
          calc (SimpleGraph.binomialRandom (Fin n) p).real
                {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F}
              ≤ (SimpleGraph.binomialRandom (Fin n) p).real
                  (B.biUnion fun p₀ ↦ colorBucketGraphs p₀.1 (extM p₀.2) :
                    Set (SimpleGraph (Fin n))) := measureReal_mono hF_cover
            _ ≤ ∑ p₀ ∈ B, (SimpleGraph.binomialRandom (Fin n) p).real
                  (colorBucketGraphs p₀.1 (extM p₀.2) : Set (SimpleGraph (Fin n))) := by
                  simpa only [Finset.coe_biUnion, Finset.mem_coe] using
                    measureReal_biUnion_finset_le B
                      (fun p₀ ↦ (colorBucketGraphs p₀.1 (extM p₀.2) : Set (SimpleGraph (Fin n))))
        have hterm_le : ∀ p₀ ∈ B, (SimpleGraph.binomialRandom (Fin n) p).real
            (colorBucketGraphs p₀.1 (extM p₀.2) : Set (SimpleGraph (Fin n))) ≤
            Real.exp (- ((y + ε₀) * (n : ℝ) ^ 2)) := fun p₀ hp₀ ↦ by
          simp only [B, Finset.mem_filter] at hp₀
          exact (measureReal_binomialRandom_colorBucketGraphs_le hp p₀.1 (extM p₀.2) hp₀.2.1).trans
            (Real.exp_le_exp.2 (neg_le_neg hp₀.2.2))
        have hB_card : (B.card : ℝ) ≤ (Kmax : ℝ) ^ n * ((n : ℝ) ^ 2 + 1) ^ C := by
          have hsub : B.card ≤ ((Finset.univ : Finset (Fin n → Fin Kmax)) ×ˢ allM).card :=
            Finset.card_filter_le _ _
          have hall : ((Finset.univ : Finset (Fin n → Fin Kmax)) ×ˢ allM).card =
              Kmax ^ n * (n ^ 2 + 1) ^ C := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin]
            congr 1
            rw [Fintype.card_piFinset]
            simp [Finset.card_range, C]
          exact_mod_cast hsub.trans_eq hall
        have hreal_bound : (binomialRandomGraphonLaw p n).real F ≤
            Real.exp (- (y * (n : ℝ) ^ 2)) := by
          calc (binomialRandomGraphonLaw p n).real F
              ≤ ∑ _p₀ ∈ B, Real.exp (- ((y + ε₀) * (n : ℝ) ^ 2)) :=
                  hprob_le.trans (Finset.sum_le_sum hterm_le)
            _ = (B.card : ℝ) * Real.exp (- ((y + ε₀) * (n : ℝ) ^ 2)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Kmax : ℝ) ^ n * ((n : ℝ) ^ 2 + 1) ^ C *
                  Real.exp (- ((y + ε₀) * (n : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hB_card (Real.exp_pos _).le
            _ ≤ Real.exp (- (y * (n : ℝ) ^ 2)) := by
                  have hpos1 : (0 : ℝ) < (Kmax : ℝ) ^ n := pow_pos hKmax_pos n
                  have hpos2 : (0 : ℝ) < ((n : ℝ) ^ 2 + 1) ^ C := by positivity
                  rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, ← Real.exp_add, ← Real.exp_add,
                    Real.exp_le_exp, Real.log_pow, Real.log_pow]
                  have hlog_sq : Real.log ((n : ℝ) ^ 2 + 1) ≤ 2 * (n : ℝ) := by
                    have hle_sq : (n : ℝ) ^ 2 + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
                      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                      nlinarith
                    have h1 : Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
                      Real.log_le_log (by positivity) hle_sq
                    have h2 : Real.log (((n : ℝ) + 1) ^ 2) = 2 * Real.log ((n : ℝ) + 1) := by
                      rw [Real.log_pow]; norm_num
                    have h3 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
                      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
                    linarith
                  have hN₁_lt : (Real.log (Kmax : ℝ) + 2 * (C : ℝ)) / ε₀ < (n : ℝ) :=
                    hN₁.trans_le (by exact_mod_cast hnN₁)
                  have hlin : Real.log (Kmax : ℝ) + 2 * (C : ℝ) < (n : ℝ) * ε₀ :=
                    (div_lt_iff₀ hε₀).1 hN₁_lt
                  have hmul_C : (C : ℝ) * Real.log ((n : ℝ) ^ 2 + 1) ≤ (C : ℝ) * (2 * (n : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog_sq hC_nonneg
                  nlinarith
        by_cases hm0 : binomialRandomGraphonLaw p n F = 0
        · have hspeed_pos : (0 : ℝ) < ((n : NNReal) ^ 2)⁻¹ := by
            have : 0 < (n : ℝ) := by exact_mod_cast hn1
            positivity
          rw [hm0, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hspeed_pos)]
          exact bot_le
        · have hmeas_pos : 0 < (binomialRandomGraphonLaw p n).real F :=
            ENNReal.toReal_pos hm0 (measure_ne_top _ _)
          rw [ENNReal.log_pos_real hm0 (measure_ne_top _ _)]
          simp only [NNReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          have hlog_le := (Real.log_le_log hmeas_pos hreal_bound).trans_eq (Real.log_exp _)
          have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          calc (((n : ℝ) ^ 2)⁻¹) * Real.log ((binomialRandomGraphonLaw p n).real F)
              ≤ (((n : ℝ) ^ 2)⁻¹) * (-(y * (n : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hnpos.le)
            _ = -y := by field_simp [hnpos.ne']
      exact limsup_le_of_le (by isBoundedDefault) hev_le
  · have hemp : F = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hev : ∀ᶠ n : ℕ in atTop,
        ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
          ENNReal.log (binomialRandomGraphonLaw p n F) = ⊥ := by
      filter_upwards [eventually_pos_inv_sq] with n hspeed
      rw [hemp, measure_empty, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hspeed)]
    rw [limsup_congr hev, limsup_const_bot, hemp]
    simp

end ClosedUpperBound

/-! ### 4. Main Chatterjee--Varadhan LDP and uniform `p = 1 / 2` microcanonical growth bounds -/

section MainLDPAndCounting

/-- **Chatterjee--Varadhan large deviation principle**: for every edge probability `p : I`, the
graphon-space laws `binomialRandomGraphonLaw p n` of `G(n, p)` satisfy a full large deviation
principle on `GraphonSpaceI` at speed `1 / n ^ 2` with good rate function `graphonRateENNReal p`. -/
theorem hasLDP_binomialRandomGraphonLaw (p : I) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : NNReal) ^ 2)⁻¹)
      (binomialRandomGraphonLaw p) (graphonRateENNReal p) := by
  rcases eq_or_lt_of_le p.property.1 with hp0 | hp0
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    subst hp_zero
    exact hasLDP_binomialRandomGraphonLaw_zero
  rcases eq_or_lt_of_le p.property.2 with hp1 | hp1
  · have hp_one : p = 1 := Subtype.ext hp1
    subst hp_one
    exact hasLDP_binomialRandomGraphonLaw_one
  have hp : (p : ℝ) ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
  exact ⟨lowerSemicontinuous_graphonRateENNReal p,
    fun G hG ↦ hasLDP_lowerBound_binomialRandomGraphonLaw_of_mem_Ioo hp hG,
    fun F hF ↦ hasLDP_upperBound_binomialRandomGraphonLaw_of_mem_Ioo hp hF⟩

private lemma binomialRandom_half_eq_uniform (n : ℕ) (S : Set (SimpleGraph (Fin n))) :
    let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
    (SimpleGraph.binomialRandom (Fin n) halfI).real S =
      (Nat.card S : ℝ) * (2 : ℝ)⁻¹ ^ (n.choose 2) := by
  classical
  intro halfI
  have hsingle : ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) halfI).real {G} =
        (2 : ℝ)⁻¹ ^ (n.choose 2) := fun G ↦ by
    have hp_val : (halfI : ℝ) = (2 : ℝ)⁻¹ := by norm_num [halfI]
    have hsig_val : (σ halfI : ℝ) = (2 : ℝ)⁻¹ := by
      rw [unitInterval.coe_symm_eq, hp_val]
      norm_num
    have htop : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq htop
    rw [Measure.real, SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, hp_val, hsig_val, ← pow_add, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.add_sub_of_le hle]
  rw [← S.toFinite.coe_toFinset, ← MeasureTheory.sum_measureReal_singleton]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma card_simpleGraph_le_two_pow_choose_two (n : ℕ) :
    Nat.card (SimpleGraph (Fin n)) ≤ 2 ^ (n.choose 2) := by
  classical
  let f : SimpleGraph (Fin n) → Set ((⊤ : SimpleGraph (Fin n)).edgeSet) :=
    fun G ↦ {e | (e : Sym2 (Fin n)) ∈ G.edgeSet}
  have hf : Function.Injective f := by
    intro G₁ G₂ h
    apply SimpleGraph.edgeSet_injective
    ext e
    by_cases hd : e.IsDiag
    · simp [hd]
    · have htop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
        simpa [SimpleGraph.edgeSet_top] using hd
      have hmem : (⟨e, htop⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₁ ↔
          (⟨e, htop⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₂ := by
        rw [h]
      simpa [f] using hmem
  calc Nat.card (SimpleGraph (Fin n))
      ≤ Nat.card (Set ((⊤ : SimpleGraph (Fin n)).edgeSet)) := Nat.card_le_card_of_injective f hf
    _ = 2 ^ Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_set]
    _ = 2 ^ (n.choose 2) := by
        congr 1
        have hcoe :
            ((⊤ : SimpleGraph (Fin n)).edgeFinset : Set (Sym2 (Fin n))) =
              (⊤ : SimpleGraph (Fin n)).edgeSet := by
          simp
        rw [Nat.card_coe_set_eq, ← hcoe, Set.ncard_coe_finset,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma div_sq_log_card_mem_Icc (n : ℕ) (S : Set (SimpleGraph (Fin n))) :
    Real.log (Nat.card S : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc 0 (Real.log 2 / 2) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨div_nonneg ?_ (sq_nonneg _), ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      positivity
    · rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero, zero_div]
        positivity
      · rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) (by norm_num : (0 : ℝ) < 2)]
        have hS_le : Nat.card S ≤ 2 ^ (n.choose 2) := by
          have h1 : Nat.card S ≤ Nat.card (SimpleGraph (Fin n)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          exact h1.trans (card_simpleGraph_le_two_pow_choose_two n)
        have hlog_le : Real.log (Nat.card S : ℝ) ≤ (n.choose 2 : ℝ) * Real.log 2 := by
          have hcast : (Nat.card S : ℝ) ≤ (2 : ℝ) ^ (n.choose 2) := by exact_mod_cast hS_le
          simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hpos) hcast
        have hchoose : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, sq]
            exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
          exact_mod_cast h2
        nlinarith

private lemma tendsto_choose_two_div_sq :
    Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hhalf : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (1 : ℝ) / (2 * (n : ℝ))) atTop
      (𝓝 ((1 : ℝ) / 2 - 0 / 2)) := by
    refine tendsto_const_nhds.sub ((hinv.div_const 2).congr fun n ↦ ?_)
    ring
  rw [zero_div, sub_zero] at hhalf
  refine hhalf.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hn, Nat.cast_one] at hcast
  field_simp [hn0]
  linarith

/-- **Eventual positivity on open graphon sets**: if `A n` contains the graphon preimage of a
nonempty open set `U ⊆ GraphonSpaceI` for all sufficiently large `n`, then `0 < Nat.card (A n)`
eventually as `n → ∞`. -/
theorem eventually_card_pos_of_isOpen {U : Set GraphonSpaceI} (hU : IsOpen U) (hne : U.Nonempty)
    (A : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ U} ⊆ A n) :
    ∀ᶠ n : ℕ in atTop, 0 < Nat.card (A n) := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (halfI : ℝ) ∈ Set.Ioo 0 1 := by dsimp [halfI]; norm_num
  obtain ⟨x₀, hx₀⟩ := hne
  have hL := lower_bound_at_point_of_mem_Ioo hp hU hx₀
  have hgt : (((-graphonRateOnSpace (1 / 2 : ℝ) x₀ - 1 : ℝ)) : EReal) <
      liminf (fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (binomialRandomGraphonLaw halfI n U)) atTop := by
    have hrate_eq : -((graphonRateENNReal halfI x₀ : ℝ≥0∞) : EReal) =
        ((-graphonRateOnSpace (1 / 2 : ℝ) x₀ : ℝ) : EReal) := by
      rw [graphonRateENNReal_of_mem_Ioo hp, EReal.coe_ennreal_ofReal,
        max_eq_left (graphonRateOnSpace_nonneg hp x₀), EReal.coe_neg]
    have h1 : (((-graphonRateOnSpace (1 / 2 : ℝ) x₀ - 1 : ℝ)) : EReal) <
        -((graphonRateENNReal halfI x₀ : ℝ≥0∞) : EReal) := by
      rw [hrate_eq, EReal.coe_lt_coe_iff]
      linarith
    exact h1.trans_le hL
  have hev_log := eventually_lt_of_lt_liminf hgt
  filter_upwards [hev_log, hsub, eventually_ge_atTop 1] with n hn hsubn hn1
  have hne0 : binomialRandomGraphonLaw halfI n U ≠ 0 := by
    intro h0
    have hspeed : (0 : ℝ) < ((n : NNReal) ^ 2)⁻¹ := by
      have : (0 : ℝ) < n := by exact_mod_cast hn1
      positivity
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hspeed)] at hn
    exact (lt_of_lt_of_le hn bot_le).false
  rw [binomialRandomGraphonLaw_apply _ _ hU.measurableSet] at hne0
  have hne_pre : ({G : SimpleGraph (Fin n) |
      SeparationQuotient.mk (finiteGraphGraphon G) ∈ U}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, measure_empty] at hne0
    exact hne0 rfl
  obtain ⟨G, hG⟩ := hne_pre
  have : Nonempty (A n) := ⟨⟨G, hsubn hG⟩⟩
  exact Nat.card_pos

/-- **Pointwise open lower bound at `p = 1 / 2`**: if `A n` contains `{G | [W_G] ∈ U}` eventually
for an open set `U` containing `x`, then `liminf_{n→∞} log |A n| / n^2 ≥ ln 2 / 2 - I_{1/2}(x)`.
-/
theorem le_liminf_div_sq_log_card_of_mem_isOpen {U : Set GraphonSpaceI} (hU : IsOpen U)
    {x : GraphonSpaceI} (hx : x ∈ U) (A : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ U} ⊆ A n) :
    Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x ≤
      liminf (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (halfI : ℝ) ∈ Set.Ioo 0 1 := by dsimp [halfI]; norm_num
  have hcof : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) :=
    isCoboundedUnder_ge_of_le atTop fun n ↦ (div_sq_log_card_mem_Icc n (A n)).2
  have hL := lower_bound_at_point_of_mem_Ioo hp hU hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgt : (((-graphonRateOnSpace (1 / 2 : ℝ) x - ε / 2 : ℝ)) : EReal) <
      liminf (fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (binomialRandomGraphonLaw halfI n U)) atTop := by
    have hrate_eq : -((graphonRateENNReal halfI x : ℝ≥0∞) : EReal) =
        ((-graphonRateOnSpace (1 / 2 : ℝ) x : ℝ) : EReal) := by
      rw [graphonRateENNReal_of_mem_Ioo hp, EReal.coe_ennreal_ofReal,
        max_eq_left (graphonRateOnSpace_nonneg hp x), EReal.coe_neg]
    have h1 : (((-graphonRateOnSpace (1 / 2 : ℝ) x - ε / 2 : ℝ)) : EReal) <
        -((graphonRateENNReal halfI x : ℝ≥0∞) : EReal) := by
      rw [hrate_eq, EReal.coe_lt_coe_iff]
      linarith
    exact h1.trans_le hL
  have hev1 := eventually_lt_of_lt_liminf hgt
  have hchoose_lim :
      Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2) atTop
        (𝓝 (Real.log 2 / 2)) := by
    simpa only [div_mul_eq_mul_div, one_div, inv_mul_eq_div] using
      (tendsto_choose_two_div_sq.mul_const (Real.log 2))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      Real.log 2 / 2 - ε / 2 < (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2 :=
    hchoose_lim.eventually (lt_mem_nhds (by linarith))
  suffices hev_real : ∀ᶠ n : ℕ in atTop,
      Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x - ε ≤
        Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2 by
    linarith [le_liminf_of_le hcof hev_real]
  filter_upwards [hev1, hev2, hsub, eventually_ge_atTop 1] with n hn hn_choose hsubn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hne0 : binomialRandomGraphonLaw halfI n U ≠ 0 := by
    intro h0
    have hspeed : (0 : ℝ) < ((n : NNReal) ^ 2)⁻¹ := by
      have : (0 : ℝ) < n := by exact_mod_cast hn1
      positivity
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hspeed)] at hn
    exact (lt_of_lt_of_le hn bot_le).false
  rw [ENNReal.log_pos_real hne0 (measure_ne_top _ _)] at hn
  simp only [NNReal.coe_natCast, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hn
  have hlaw_le : (binomialRandomGraphonLaw halfI n).real U ≤
      (Nat.card (A n) : ℝ) * (2 : ℝ)⁻¹ ^ (n.choose 2) := by
    rw [Measure.real, binomialRandomGraphonLaw_apply _ _ hU.measurableSet]
    have hm : (SimpleGraph.binomialRandom (Fin n) halfI).real
        {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ U} ≤
        (SimpleGraph.binomialRandom (Fin n) halfI).real (A n) :=
      measureReal_mono hsubn
    rw [binomialRandom_half_eq_uniform n (A n)] at hm
    exact hm
  have hU_pos : 0 < (binomialRandomGraphonLaw halfI n).real U :=
    ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  have hA_pos : 0 < (Nat.card (A n) : ℝ) := by
    have : 0 < (Nat.card (A n) : ℝ) * (2 : ℝ)⁻¹ ^ (n.choose 2) := hU_pos.trans_le hlaw_le
    exact pos_of_mul_pos_left this (by positivity)
  have hlog_le : Real.log ((binomialRandomGraphonLaw halfI n).real U) ≤
      Real.log (Nat.card (A n) : ℝ) - (n.choose 2 : ℝ) * Real.log 2 := by
    have hl := Real.log_le_log hU_pos hlaw_le
    rw [Real.log_mul hA_pos.ne' (by positivity), Real.log_pow, Real.log_inv] at hl
    linarith
  have hdiv1 : ((n : ℝ) ^ 2)⁻¹ * Real.log ((binomialRandomGraphonLaw halfI n).real U) ≤
      Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2 -
        (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hn_pos.le)
    refine hmul.trans_eq ?_
    ring
  rw [← measureReal_def] at hn
  change -graphonRateOnSpace (1 / 2 : ℝ) x - ε / 2 < _ at hn
  linarith

/-- **Open-set exponential growth lower bound at `p = 1 / 2`**: if `A n` contains `{G | [W_G] ∈ U}`
eventually for a nonempty open set `U ⊆ GraphonSpaceI`, then
`ln 2 / 2 - (⨅ x ∈ U, graphonRateENNReal (1 / 2) x).toReal ≤ liminf_{n→∞} log |A n| / n^2`. -/
theorem le_liminf_div_sq_log_card_of_isOpen {U : Set GraphonSpaceI} (hU : IsOpen U)
    (hne : U.Nonempty) (A : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ U} ⊆ A n) :
    Real.log 2 / 2 -
        (⨅ x ∈ U, graphonRateENNReal (⟨1 / 2, by norm_num, by norm_num⟩ : I) x).toReal ≤
      liminf (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (halfI : ℝ) ∈ Set.Ioo 0 1 := by dsimp [halfI]; norm_num
  obtain ⟨x₀, hx₀⟩ := hne
  set rENN : ℝ≥0∞ := ⨅ x ∈ U, graphonRateENNReal halfI x
  have hr_lt : rENN < ⊤ := (iInf₂_le x₀ hx₀).trans_lt
    (by rw [graphonRateENNReal_of_mem_Ioo hp]; exact ENNReal.ofReal_lt_top)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr_lt_ofReal : rENN < ENNReal.ofReal (rENN.toReal + ε) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hr_lt.ne).2 (by linarith)
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 hr_lt_ofReal
  obtain ⟨hxU, hx_lt⟩ := iInf_lt_iff.1 hx
  rw [graphonRateENNReal_of_mem_Ioo hp] at hx_lt
  have hx_real : graphonRateOnSpace (1 / 2 : ℝ) x < rENN.toReal + ε := by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [ENNReal.toReal_nonneg (a := rENN)])).1 hx_lt
    simpa [halfI] using hlt
  linarith [le_liminf_div_sq_log_card_of_mem_isOpen hU hxU A hsub]

/-- **Closed-set exponential growth upper bound at `p = 1 / 2`**: if `A n` is contained in
`{G | [W_G] ∈ F}` eventually for a nonempty closed set `F ⊆ GraphonSpaceI`, then
`limsup_{n→∞} log |A n| / n^2 ≤ ln 2 / 2 - (⨅ x ∈ F, graphonRateENNReal (1 / 2) x).toReal`. -/
theorem limsup_div_sq_log_card_le_of_isClosed {F : Set GraphonSpaceI} (hF : IsClosed F)
    (hne : F.Nonempty) (A : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop,
      A n ⊆ {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F}) :
    limsup (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop ≤
      Real.log 2 / 2 -
        (⨅ x ∈ F, graphonRateENNReal (⟨1 / 2, by norm_num, by norm_num⟩ : I) x).toReal := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (halfI : ℝ) ∈ Set.Ioo 0 1 := by dsimp [halfI]; norm_num
  have hcb : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) :=
    isCoboundedUnder_le_of_le atTop fun n ↦ (div_sq_log_card_mem_Icc n (A n)).1
  obtain ⟨x₀, hx₀⟩ := hne
  set rENN : ℝ≥0∞ := ⨅ x ∈ F, graphonRateENNReal halfI x
  have hx₀_le : graphonRateENNReal halfI x₀ ≤ ENNReal.ofReal (Real.log 2 / 2) := by
    rw [graphonRateENNReal_of_mem_Ioo hp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax := graphonRateOnSpace_le_max hp x₀
    have hhalf : (halfI : ℝ) = 1 / 2 := by dsimp [halfI]
    have hsub1 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, hsub1, max_self, one_div, Real.log_inv, neg_neg] at hmax
    linarith
  have hr_le : rENN ≤ ENNReal.ofReal (Real.log 2 / 2) := (iInf₂_le x₀ hx₀).trans hx₀_le
  have hr_lt : rENN < ⊤ := hr_le.trans_lt ENNReal.ofReal_lt_top
  have hr_toReal_le : rENN.toReal ≤ Real.log 2 / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hr_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hU := hasLDP_upperBound_binomialRandomGraphonLaw_of_mem_Ioo hp hF
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : limsup (fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (binomialRandomGraphonLaw halfI n F)) atTop <
      (((-rENN.toReal + ε / 2 : ℝ)) : EReal) := by
    refine hU.trans_lt ?_
    rw [← EReal.coe_ennreal_toReal hr_lt.ne, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith
  have hev1 := eventually_lt_of_limsup_lt hlt
  have hchoose_lim :
      Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2) atTop
        (𝓝 (Real.log 2 / 2)) := by
    simpa only [div_mul_eq_mul_div, one_div, inv_mul_eq_div] using
      (tendsto_choose_two_div_sq.mul_const (Real.log 2))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2 < Real.log 2 / 2 + ε / 2 :=
    hchoose_lim.eventually (gt_mem_nhds (by linarith))
  suffices hev_real : ∀ᶠ n : ℕ in atTop,
      Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2 ≤ Real.log 2 / 2 - rENN.toReal + ε by
    exact limsup_le_of_le hcb hev_real
  filter_upwards [hev1, hev2, hsub, eventually_ge_atTop 1] with n hn hn_choose hsubn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos (Nat.card (A n)) with h0 | hA_pos_nat
  · simp only [h0, Nat.cast_zero, Real.log_zero, zero_div]
    linarith
  · have hA_pos : (0 : ℝ) < Nat.card (A n) := by exact_mod_cast hA_pos_nat
    have hlaw_ge : (Nat.card (A n) : ℝ) * (2 : ℝ)⁻¹ ^ (n.choose 2) ≤
        (binomialRandomGraphonLaw halfI n).real F := by
      rw [Measure.real, binomialRandomGraphonLaw_apply _ _ hF.measurableSet]
      have hm : (SimpleGraph.binomialRandom (Fin n) halfI).real (A n) ≤
          (SimpleGraph.binomialRandom (Fin n) halfI).real
            {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F} :=
        measureReal_mono hsubn
      rw [binomialRandom_half_eq_uniform n (A n)] at hm
      exact hm
    have hF_real_pos : 0 < (binomialRandomGraphonLaw halfI n).real F :=
      (mul_pos hA_pos (by positivity)).trans_le hlaw_ge
    have hF_ne0 : binomialRandomGraphonLaw halfI n F ≠ 0 := by
      intro h0
      simp [Measure.real, h0] at hF_real_pos
    rw [ENNReal.log_pos_real hF_ne0 (measure_ne_top _ _)] at hn
    simp only [NNReal.coe_natCast, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hn
    have hlog_ge : Real.log (Nat.card (A n) : ℝ) - (n.choose 2 : ℝ) * Real.log 2 ≤
        Real.log ((binomialRandomGraphonLaw halfI n).real F) := by
      have hl := Real.log_le_log (mul_pos hA_pos (by positivity)) hlaw_ge
      rw [Real.log_mul hA_pos.ne' (by positivity), Real.log_pow, Real.log_inv] at hl
      linarith
    have hdiv1 : Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2 -
          (n.choose 2 : ℝ) * Real.log 2 / (n : ℝ) ^ 2 ≤
        ((n : ℝ) ^ 2)⁻¹ * Real.log ((binomialRandomGraphonLaw halfI n).real F) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.2 hn_pos.le)
      exact (le_of_eq (by ring)).trans hmul
    rw [← measureReal_def] at hn
    linarith

end MainLDPAndCounting

/-! ### 5. Concentration outside balls and contraction-principle witnesses -/

section ConcentrationAndContraction

/-- **Concentration rate positivity**: for every `p : I` and radius `ε > 0`, the infimum of
`graphonRateENNReal p` outside the open cut-metric ball around `[Graphon.const volume p]` is
strictly positive. -/
theorem exists_pos_inf_graphonRateENNReal_compl_ball (p : I) {ε : ℝ} (hε : 0 < ε) :
    0 < ⨅ x ∈ (Metric.ball
      (SeparationQuotient.mk (Graphon.const (volume : Measure I) p) : GraphonSpaceI) ε)ᶜ,
      graphonRateENNReal p x := by
  let x₀ : GraphonSpaceI := SeparationQuotient.mk (Graphon.const (volume : Measure I) p)
  let F : Set GraphonSpaceI := (Metric.ball x₀ ε)ᶜ
  have hF_closed : IsClosed F := Metric.isOpen_ball.isClosed_compl
  by_cases hne : F.Nonempty
  · obtain ⟨x_min, hx_mem, hx_min⟩ :=
      ((lowerSemicontinuous_graphonRateENNReal p).lowerSemicontinuousOn F).exists_isMinOn
        hne hF_closed.isCompact
    have hx_ne : x_min ≠ x₀ := by
      intro heq
      rw [heq] at hx_mem
      exact hx_mem (Metric.mem_ball_self hε)
    have hpos : 0 < graphonRateENNReal p x_min :=
      pos_iff_ne_zero.2 ((graphonRateENNReal_eq_zero_iff p x_min).not.2 hx_ne)
    exact hpos.trans_le (le_iInf₂ fun x hx ↦ hx_min hx)
  · have hemp : (Metric.ball x₀ ε)ᶜ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    change 0 < ⨅ x ∈ (Metric.ball x₀ ε)ᶜ, graphonRateENNReal p x
    rw [hemp]
    simp

/-- **Exponential concentration of `G(n, p)`**: for every `p : I` and radius `ε > 0`, the
probability that `cutDist (finiteGraphGraphon G) (Graphon.const volume p) ≥ ε` decays
exponentially at speed `n ^ 2`. -/
theorem limsup_log_binomialRandom_cutDist_ge_lt_zero (p : I) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (SimpleGraph.binomialRandom (Fin n) p
          {G : SimpleGraph (Fin n) |
            ε ≤ cutDist (finiteGraphGraphon G) (Graphon.const (volume : Measure I) p)}))
        atTop < 0 := by
  let x₀ : GraphonSpaceI := SeparationQuotient.mk (Graphon.const (volume : Measure I) p)
  let F : Set GraphonSpaceI := (Metric.ball x₀ ε)ᶜ
  have hF_closed : IsClosed F := Metric.isOpen_ball.isClosed_compl
  have hrew : (fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (SimpleGraph.binomialRandom (Fin n) p
          {G : SimpleGraph (Fin n) |
            ε ≤ cutDist (finiteGraphGraphon G) (Graphon.const (volume : Measure I) p)})) =
      fun n : ℕ ↦ ((((n : NNReal) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (binomialRandomGraphonLaw p n F) := by
    funext n
    rw [binomialRandomGraphonLaw_apply p n hF_closed.measurableSet]
    congr 3
    ext G
    simp [F, x₀, dist_graphonSpace_mk_mk]
  rw [hrew]
  refine ((hasLDP_binomialRandomGraphonLaw p).upper_bound F hF_closed).trans_lt ?_
  have hpos := exists_pos_inf_graphonRateENNReal_compl_ball p hε
  rw [EReal.neg_lt_zero, EReal.coe_ennreal_pos]
  exact hpos

/-- **Continuous contraction principle along subgraph densities**: for every `p : I` and every
finite simple graph `H`, the pushforward of `binomialRandomGraphonLaw p n` along
`homDensityOnSpace H` satisfies a large deviation principle on `ℝ` at speed `1 / n ^ 2` with good
rate function `contractedRate (homDensityOnSpace H) (graphonRateENNReal p)`. -/
theorem hasLDP_map_homDensityOnSpace (p : I) {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : NNReal) ^ 2)⁻¹)
      (fun n ↦ (binomialRandomGraphonLaw p n).map
        (homDensityOnSpace (μ := (volume : Measure I)) H))
      (TauCeti.Probability.contractedRate
        (homDensityOnSpace (μ := (volume : Measure I)) H) (graphonRateENNReal p)) :=
  (hasLDP_binomialRandomGraphonLaw p).map (isGoodRateFunction_graphonRateENNReal p)
    (continuous_homDensityOnSpace (μ := (volume : Measure I)) H)

/-- **Exact edge-density contraction witness**: for `p ∈ (0, 1)` and `q ∈ [0, 1]`, the
contracted rate function of `homDensityOnSpace (⊤ : SimpleGraph (Fin 2))` evaluates to
`ENNReal.ofReal (bernoulliRate p q)` (which is strictly positive whenever `q ≠ p`). -/
theorem contractedRate_homDensity_top_fin_two {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.contractedRate
        (homDensityOnSpace (⊤ : SimpleGraph (Fin 2)) : GraphonSpaceI → ℝ)
        (graphonRateENNReal p) q =
      ENNReal.ofReal (bernoulliRate (p : ℝ) q) := by
  refine le_antisymm ?_ ?_
  · let qI : I := ⟨q, hq⟩
    let Wq : Graphon I (volume : Measure I) := Graphon.const volume qI
    have hhom : homDensityOnSpace (⊤ : SimpleGraph (Fin 2))
        (SeparationQuotient.mk Wq : GraphonSpaceI) = q := by
      rw [homDensityOnSpace_mk, homDensity_const,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      simp [qI]
    calc TauCeti.Probability.contractedRate
          (homDensityOnSpace (⊤ : SimpleGraph (Fin 2)) : GraphonSpaceI → ℝ)
          (graphonRateENNReal p) q
        = TauCeti.Probability.contractedRate
            (homDensityOnSpace (⊤ : SimpleGraph (Fin 2)) : GraphonSpaceI → ℝ)
            (graphonRateENNReal p)
            (homDensityOnSpace (⊤ : SimpleGraph (Fin 2))
              (SeparationQuotient.mk Wq : GraphonSpaceI)) := by rw [hhom]
      _ ≤ graphonRateENNReal p (SeparationQuotient.mk Wq) :=
            TauCeti.Probability.contractedRate_le
      _ = ENNReal.ofReal (bernoulliRate (p : ℝ) q) := by
            rw [graphonRateENNReal_of_mem_Ioo hp, graphonRateOnSpace_mk, graphonRate_const]
  · rw [TauCeti.Probability.le_contractedRate_iff]
    intro x hx
    obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
    rw [homDensityOnSpace_mk, homDensity_top_fin_two] at hx
    rw [graphonRateENNReal_of_mem_Ioo hp, graphonRateOnSpace_mk, graphonRate_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hjensen := (convexOn_bernoulliRate (p : ℝ)).map_integral_le
      (continuousOn_bernoulliRate (p : ℝ)) isClosed_Icc
      (ae_of_all _ fun z : I × I ↦ W.mem_Icc z.1 z.2)
      W.toSymmKernel.integrable_uncurry (integrable_bernoulliRate_graphon (p : ℝ) W)
    simpa only [← hx] using hjensen

end ConcentrationAndContraction

end DenseGraphLimits

end TauCeti
