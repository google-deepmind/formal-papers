module

public import PaperLib.Statistics.Survival.KaplanMeier.Stieltjes

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf

/-!
# Tie-Free Sampling, Prefix Weights, and Integrability for Stute's Representation

Tie-freeness preliminaries for independent right-censored survival data, `ℝ`-valued Kaplan–Meier
Stieltjes integrability, and the prefix-weight representation (`kaplanMeierPrefixWeightFull` and
`kaplanMeierPrefixWeight`) used in Stute's (1994) recursive expectation and finite-sample bias
analysis of the Kaplan–Meier estimator.

## Main declarations

- `ProbabilityTheory.continuousAt_cdf_or_iff_measure_singleton_eq_zero`,
  `ProbabilityTheory.prod_measure_diag_eq_zero`,
  `ProbabilityTheory.ae_pi_pairwise_ne_map`,
  `ProbabilityTheory.ae_injective_pi_min`,
  `ProbabilityTheory.ae_forall_pi_ne`,
  `ProbabilityTheory.ae_forall_min_pair_ne`,
  `ProbabilityTheory.ae_forall_delta_eq`: equivalence between disjoint CDF discontinuities and
  disjoint atom sets, diagonal nullity, and almost-sure tie-freeness under product laws.
- `ProbabilityTheory.setIntegral_one_Iic_kaplanMeierCdf`,
  `ProbabilityTheory.integrable_integral_kaplanMeierCdf`: evaluation of `(kaplanMeierCdf t δ)` on
  `(-∞, a]` and `P`-integrability of sample Kaplan–Meier Stieltjes integrals.
- `ProbabilityTheory.kaplanMeierPrefixWeightFull`,
  `ProbabilityTheory.kaplanMeierPrefixWeight`: untrimmed and truncated Stute prefix weights
  $\gamma_m(t; \mathbf{x})$ and $\gamma_m(a, t; \mathbf{x})$, together with nonnegativity,
  upper bound `m + 1`, measurability, `atBot` convergence, and the recursive jump decomposition
  (`kaplanMeierPrefixWeight_succ_eq`, `kaplanMeierJump_finCons_of_injective`).

## References

* Taiki Miyagawa, Akinori F. Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
  Non-parametric Survival Analysis*, arXiv:2605.18798 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Disjoint discontinuities, tie-freeness, and integrability preliminaries -/

section TieFreeAndIntegrability

/-- Two probability measures on `ℝ` have no common CDF discontinuities if and only if they share no
common atoms (`μX {x} = 0 ∨ μY {x} = 0` for all `x`). -/
theorem continuousAt_cdf_or_iff_measure_singleton_eq_zero (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    (∀ x, ContinuousAt (cdf μX) x ∨ ContinuousAt (cdf μY) x) ↔
      ∀ x, μX {x} = 0 ∨ μY {x} = 0 := by
  simp_rw [Measure.continuousAt_cdf_iff]

private lemma isProbabilityMeasure_map_min (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
    inferInstance

private lemma nullSingletonClass_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

/-- If two probability measures `μX, μY` on `ℝ` share no common atoms (`μX {x} = 0 ∨ μY {x} = 0`),
then the diagonal `{p : ℝ × ℝ | p.1 = p.2}` has `(μX.prod μY)`-measure zero. -/
theorem prod_measure_diag_eq_zero {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hdisj : ∀ x, μX {x} = 0 ∨ μY {x} = 0) :
    (μX.prod μY) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply_symm hdiag]
  let A : Set ℝ := {x : ℝ | μX {x} ≠ 0}
  have hA_cnt : A.Countable := (monotone_cdf μX).countable_not_continuousAt.mono
    (show A ⊆ {x | ¬ ContinuousAt (cdf μX) x} from
      fun x hx hc ↦ hx ((Measure.continuousAt_cdf_iff μX x).mp hc))
  rw [← lintegral_add_compl _ hA_cnt.measurableSet]
  have h1 : ∫⁻ y in A, μX ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) ∂μY = 0 := by
    rw [lintegral_countable _ hA_cnt, tsum_eq_zero_iff]
    intro y; simp [(hdisj y.val).resolve_left y.property]
  have h2 : ∫⁻ y in Aᶜ, μX ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) ∂μY = 0 := by
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right hdiag)]
    refine (ae_restrict_mem hA_cnt.measurableSet.compl).mono fun y hy ↦ ?_
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
    simp [hpre, not_not.mp hy]
  rw [h1, h2, zero_add]

/-- If `(ν.prod ν)` assigns measure zero to the coincidence locus `{q | f q.1 = f q.2}`, then
`f ∘ z` is injective almost surely under `Measure.pi fun _ : Fin n ↦ ν`. -/
theorem ae_pi_pairwise_ne_map {α β : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (n : ℕ) (f : α → β)
    (hdiag : (ν.prod ν) {q : α × α | f q.1 = f q.2} = 0) :
    ∀ᵐ z : Fin n → α ∂(Measure.pi fun _ : Fin n ↦ ν), Function.Injective (f ∘ z) := by
  have h1 : ∀ᵐ q : α × α ∂(ν.prod ν), f q.1 ≠ f q.2 := by rw [ae_iff]; simpa using hdiag
  have hp : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ z : Fin n → α ∂(Measure.pi fun _ ↦ ν), f (z i) ≠ f (z j) :=
    fun i j hij ↦ (TauCeti.measurePreserving_eval_pair (μ := fun _ : Fin n ↦ ν)
      hij).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.mpr fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
    hp p.val.1 p.val.2 p.property] with z hz i j hij
  by_contra hne; exact hz ⟨(i, j), hne⟩ hij

/-- Almost-sure distinctness of observed minimum times `min (z k).1 (z k).2` across `n` i.i.d.
pairs when the minimum distribution has continuous CDF. -/
theorem ae_injective_pi_min {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) (n : ℕ) :
    ∀ᵐ z : Fin n → ℝ × ℝ ∂(Measure.pi fun _ : Fin n ↦ μX.prod μY),
      Function.Injective (fun k ↦ min (z k).1 (z k).2) := by
  let ν := μX.prod μY
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ := isProbabilityMeasure_map_min μX μY
  have hZ_nsc := nullSingletonClass_of_continuous_cdf hZ
  have hmeas : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | min q.1.1 q.1.2 = min q.2.1 q.2.2} :=
    measurableSet_eq_fun (hmin.comp measurable_fst) (hmin.comp measurable_snd)
  have hnull : (ν.prod ν) {q : (ℝ × ℝ) × (ℝ × ℝ) | min q.1.1 q.1.2 = min q.2.1 q.2.2} = 0 := by
    rw [Measure.prod_apply hmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)]
    filter_upwards with p₁
    have hpre : Prod.mk p₁ ⁻¹' {q : (ℝ × ℝ) × (ℝ × ℝ) | min q.1.1 q.1.2 = min q.2.1 q.2.2} =
        (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' {min p₁.1 p₁.2} := by ext p₂; simp [eq_comm]
    rw [hpre, ← Measure.map_apply hmin (measurableSet_singleton _)]
    exact hZ_nsc.measure_singleton (min p₁.1 p₁.2)
  exact ae_pi_pairwise_ne_map ν n (fun p : ℝ × ℝ ↦ min p.1 p.2) hnull

/-- Almost-sure avoidance of any fixed threshold `t` under `Measure.pi` when
`[NullSingletonClass μ]` holds. -/
theorem ae_forall_pi_ne {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (t : ℝ) :
    ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i : Fin n, x i ≠ t :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae (Measure.ae_ne μ t)

/-- Almost-sure avoidance of a fixed time `t` by all `min (z i).1 (z i).2` under `Measure.pi`. -/
theorem ae_forall_min_pair_ne {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) (n : ℕ) (t : ℝ) :
    ∀ᵐ z : Fin n → ℝ × ℝ ∂(Measure.pi fun _ : Fin n ↦ μX.prod μY),
      ∀ i : Fin n, min (z i).1 (z i).2 ≠ t := by
  let ν := μX.prod μY
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ := isProbabilityMeasure_map_min μX μY
  have _ := nullSingletonClass_of_continuous_cdf hZ
  rw [ae_all_iff]; intro i
  have hq : QuasiMeasurePreserving (fun z : Fin n → ℝ × ℝ ↦ min (z i).1 (z i).2)
      (Measure.pi fun _ ↦ ν) (ν.map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
    (MeasurePreserving.quasiMeasurePreserving (⟨hmin, rfl⟩ :
      MeasurePreserving (fun p : ℝ × ℝ ↦ min p.1 p.2) ν _)).comp
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving
  exact hq.ae (Measure.ae_ne _ t)

/-- Lifting an almost-everywhere equality `δFn p.1 p.2 = decide (p.1 < p.2)` to all `n` coordinates
of `Measure.pi`. -/
theorem ae_forall_delta_eq {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (δFn : ℝ → ℝ → Bool) (hδ_ae : ∀ᵐ p ∂ν, δFn p.1 p.2 = decide (p.1 < p.2)) (n : ℕ) :
    ∀ᵐ z : Fin n → ℝ × ℝ ∂(Measure.pi fun _ : Fin n ↦ ν),
      ∀ i : Fin n, δFn (z i).1 (z i).2 = decide ((z i).1 < (z i).2) :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hδ_ae

/-- Evaluating `(kaplanMeierCdf t δ).measure` on `Set.Iic a` equals `kaplanMeierCdf t δ a`. -/
theorem setIntegral_one_Iic_kaplanMeierCdf {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool)
    (a : ℝ) :
    ∫ _ in Set.Iic a, (1 : ℝ) ∂(kaplanMeierCdf t δ).measure = kaplanMeierCdf t δ a := by
  rw [setIntegral_kaplanMeierCdf t δ (fun _ ↦ (1 : ℝ)) measurableSet_Iic,
    ← sum_kaplanMeierJump_Iic t δ a, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ≤ a <;> simp [hu]

private lemma norm_kaplanMeierJump_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool)
    (u : ℝ) : kaplanMeierJump t δ u ≤ 1 := by
  rw [kaplanMeierJump_def]
  have h1 : leftLim (kaplanMeier t δ) u ≤ 1 := by
    rw [leftLim_kaplanMeier]
    exact Finset.prod_le_one₀
      (fun v _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ v))
      (fun v _ ↦ sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg t δ v))
  linarith [kaplanMeier_nonneg t δ u]

/-- Integrability of the random Kaplan–Meier Stieltjes integral
`ω ↦ ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure`
for any `φ` satisfying `Integrable φ μX`. -/
theorem integrable_integral_kaplanMeierCdf {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {μX : Measure ℝ}
    {X Y : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, AEMeasurable (Y i) P)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Integrable φ μX)
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_le : ∀ x y, δFn x y = true → x ≤ y) :
    Integrable (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf
      (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) P := by
  have hXm : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have hmeas_int : AEStronglyMeasurable (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf
      (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) P := by
    let X' : ι → Ω → ℝ := fun i ↦ (hXm i).mk (X i)
    let Y' : ι → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
    have hae_eq :
        (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf
          (fun i ↦ min (X' i ω) (Y' i ω)) (fun i ↦ δFn (X' i ω) (Y' i ω))).measure) =ᵐ[P]
        (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf
          (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hXm i).ae_eq_mk,
        ae_all_iff.mpr fun i ↦ (hY i).ae_eq_mk] with ω hx hy
      have hmin_eq : (fun i ↦ min (X' i ω) (Y' i ω)) = fun i ↦ min (X i ω) (Y i ω) :=
        funext fun i ↦ congrArg₂ min (hx i).symm (hy i).symm
      have hδ_eq : (fun i ↦ δFn (X' i ω) (Y' i ω)) = fun i ↦ δFn (X i ω) (Y i ω) :=
        funext fun i ↦ congrArg₂ δFn (hx i).symm (hy i).symm
      change (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X' i ω) (Y' i ω))
        (fun i ↦ δFn (X' i ω) (Y' i ω))).measure) = _
      rw [hmin_eq, hδ_eq]
    exact (measurable_integral_kaplanMeierCdf
      (fun i ↦ (hXm i).measurable_mk.min (hY i).measurable_mk)
      (fun i ↦ hδm.comp ((hXm i).measurable_mk.prodMk (hY i).measurable_mk))
      hφm).aestronglyMeasurable.congr hae_eq
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_comp hφ.abs).mono hmeas_int
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [integral_kaplanMeierCdf]
  calc
    ‖∑ u ∈ eventTimeFinset (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω)),
        kaplanMeierJump (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω)) u * φ u‖
      ≤ ∑ u ∈ eventTimeFinset (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω)),
          |φ u| := (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kaplanMeierJump_nonneg _ _ u)]
        exact mul_le_of_le_one_left (abs_nonneg _) (norm_kaplanMeierJump_le_one _ _ u))
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ δFn (X i ω) (Y i ω) = true), |φ (X i ω)| := by
        rw [eventTimeFinset_def]
        refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ abs_nonneg _).trans_eq
          (Finset.sum_congr rfl fun i hi ↦ ?_)
        rw [min_eq_left (hδ_le _ _ (Finset.mem_filter.mp hi).2)]
    _ ≤ ‖∑ i : ι, |φ (X i ω)|‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

end TieFreeAndIntegrability

/-! ### Stute prefix weights and distinct-sample jump decomposition -/

section DistinctSampleJumpFormula

private noncomputable def obsRank {m : ℕ} (Z : Fin m → ℝ) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun j' : Fin m ↦ Z j' < Z j)).card

private lemma obsRank_lt {m : ℕ} (Z : Fin m → ℝ) (j : Fin m) : obsRank Z j < m := by
  classical
  refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩).trans_eq (by simp)
  exact lt_irrefl (Z j) (Finset.mem_filter.mp (hsub (Finset.mem_univ j))).2

/-- Stute's Kaplan–Meier prefix weight $\gamma_m(t; \mathbf{x})$ over `m` companion pairs
`x : Fin m → ℝ × ℝ`, given as the product over observations preceding `t` of inverse-censoring
inflation factors `(m + 1 - r_j) / (m - r_j)` at censored indices. -/
noncomputable def kaplanMeierPrefixWeightFull (m : ℕ) (t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ min (x j).1 (x j).2 < t),
    if δFn (x j).1 (x j).2 then 1
    else ((m + 1 : ℝ) - (obsRank (fun j' ↦ min (x j').1 (x j').2) j : ℝ)) /
         ((m : ℝ) - (obsRank (fun j' ↦ min (x j').1 (x j').2) j : ℝ))

/-- Definitional expansion of `kaplanMeierPrefixWeightFull`. -/
theorem kaplanMeierPrefixWeightFull_def (m : ℕ) (t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) :
    kaplanMeierPrefixWeightFull m t x δFn =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ min (x j).1 (x j).2 < t),
        if δFn (x j).1 (x j).2 then 1
        else
          ((m + 1 : ℝ) -
            ((Finset.univ.filter (fun j' : Fin m ↦
              min (x j').1 (x j').2 < min (x j).1 (x j).2)).card : ℝ)) /
          ((m : ℝ) -
            ((Finset.univ.filter (fun j' : Fin m ↦
              min (x j').1 (x j').2 < min (x j).1 (x j).2)).card : ℝ)) := by
  rfl

/-- Lower-truncated Stute prefix weight $\gamma_m(a, t; \mathbf{x})$, equal to
`kaplanMeierPrefixWeightFull m t x δFn` when every observation exceeds `a`, and `0` otherwise. -/
noncomputable def kaplanMeierPrefixWeight (m : ℕ) (a t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : ℝ :=
  if ∃ j : Fin m, min (x j).1 (x j).2 ≤ a then 0 else kaplanMeierPrefixWeightFull m t x δFn

/-- Definitional expansion of `kaplanMeierPrefixWeight`. -/
theorem kaplanMeierPrefixWeight_def (m : ℕ) (a t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) :
    kaplanMeierPrefixWeight m a t x δFn =
      if ∃ j : Fin m, min (x j).1 (x j).2 ≤ a then 0
      else kaplanMeierPrefixWeightFull m t x δFn := by
  rfl

/-- Nonnegativity of `kaplanMeierPrefixWeightFull`. -/
theorem kaplanMeierPrefixWeightFull_nonneg (m : ℕ) (t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : 0 ≤ kaplanMeierPrefixWeightFull m t x δFn := by
  classical
  unfold kaplanMeierPrefixWeightFull
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact zero_le_one
  · have hr : (obsRank (fun j' ↦ min (x j').1 (x j').2) j : ℝ) < m := by
      exact_mod_cast obsRank_lt _ j
    exact div_nonneg (by linarith) (by linarith)

/-- Uniform upper bound `kaplanMeierPrefixWeightFull m t x δFn ≤ m + 1`. -/
theorem kaplanMeierPrefixWeightFull_le_succ (m : ℕ) (t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : kaplanMeierPrefixWeightFull m t x δFn ≤ (m + 1 : ℝ) := by
  classical
  unfold kaplanMeierPrefixWeightFull
  let Z : Fin m → ℝ := fun j ↦ min (x j).1 (x j).2
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ Z j < t)
  have hprod_le : (∏ j ∈ S, if δFn (x j).1 (x j).2 then (1 : ℝ) else
        ((m + 1 : ℝ) - (obsRank Z j : ℝ)) / ((m : ℝ) - (obsRank Z j : ℝ))) ≤
      ∏ j ∈ S, ((m + 1 : ℝ) - (obsRank Z j : ℝ)) / ((m : ℝ) - (obsRank Z j : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · split_ifs
      · exact zero_le_one
      · have hr : (obsRank Z j : ℝ) < m := by exact_mod_cast obsRank_lt Z j
        exact div_nonneg (by linarith) (by linarith)
    · split_ifs
      · have hr : (obsRank Z j : ℝ) < m := by exact_mod_cast obsRank_lt Z j
        rw [one_le_div (by linarith)]; linarith
      · exact le_rfl
  have hgen : ∀ k : ℕ, ∀ T : Finset (Fin m), T.card = k →
      (∀ j ∈ T, ∀ j' : Fin m, Z j' < Z j → j' ∈ T) →
      (∏ j ∈ T, ((m + 1 : ℝ) - (obsRank Z j : ℝ)) / ((m : ℝ) - (obsRank Z j : ℝ))) ≤
        (m + 1 : ℝ) / ((m + 1 : ℝ) - (T.card : ℝ)) := by
    intro k; induction k with
    | zero =>
      intro T hT _; rw [Finset.card_eq_zero.mp hT]
      simp [div_self (by positivity : (m + 1 : ℝ) ≠ 0)]
    | succ k ih =>
      intro T hT hTdown
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image T Z (Finset.card_pos.mp (by omega))
      let T' := T.erase j₀
      have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hj₀, hT]; rfl
      have hr_le : (obsRank Z j₀ : ℝ) ≤ k := by
        exact_mod_cast (Finset.card_le_card fun j' hj' ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
          subst heq; exact lt_irrefl _ (Finset.mem_filter.mp hj').2,
          hTdown j₀ hj₀ j' (Finset.mem_filter.mp hj').2⟩).trans_eq hT'_card
      have hk_lt_m : (k : ℝ) < m := by
        exact_mod_cast (show k < m by have := Finset.card_le_univ T; simp at this; omega)
      have hratio_le : ((m + 1 : ℝ) - (obsRank Z j₀ : ℝ)) / ((m : ℝ) - (obsRank Z j₀ : ℝ)) ≤
          ((m + 1 : ℝ) - k) / ((m : ℝ) - k) := by
        rw [div_le_div_iff₀ (by linarith [obsRank_lt Z j₀]) (by linarith)]; nlinarith
      rw [← Finset.mul_prod_erase T _ hj₀]
      have hih := ih T' hT'_card fun j hj j' hj' ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ by subst heq; exact (hmax j (Finset.erase_subset _ _ hj)).not_gt hj',
          hTdown j (Finset.erase_subset _ _ hj) j' hj'⟩
      calc (((m + 1 : ℝ) - (obsRank Z j₀ : ℝ)) / ((m : ℝ) - (obsRank Z j₀ : ℝ))) *
            (∏ j ∈ T', ((m + 1 : ℝ) - (obsRank Z j : ℝ)) / ((m : ℝ) - (obsRank Z j : ℝ)))
          ≤ (((m + 1 : ℝ) - k) / ((m : ℝ) - k)) *
              ((m + 1 : ℝ) / ((m + 1 : ℝ) - (T'.card : ℝ))) :=
            mul_le_mul hratio_le hih (Finset.prod_nonneg fun j _ ↦ by
              have hr : (obsRank Z j : ℝ) < m := by exact_mod_cast obsRank_lt Z j
              exact div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
        _ = (m + 1 : ℝ) / ((m + 1 : ℝ) - (T.card : ℝ)) := by
            rw [hT'_card, hT, Nat.cast_succ,
              show (m + 1 : ℝ) - ((k : ℝ) + 1) = (m : ℝ) - k by ring]
            field_simp [(by linarith : (m : ℝ) - k ≠ 0), (by linarith : (m + 1 : ℝ) - k ≠ 0)]
  have hS_le : (S.card : ℝ) ≤ m := by
    exact_mod_cast (show S.card ≤ m by simpa using Finset.card_le_univ S)
  exact hprod_le.trans ((hgen S.card S rfl fun j hj j' hj' ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj'.trans (Finset.mem_filter.mp hj).2⟩).trans
    (div_le_self (by positivity) (by linarith)))

/-- Nonnegativity of `kaplanMeierPrefixWeight`. -/
theorem kaplanMeierPrefixWeight_nonneg (m : ℕ) (a t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : 0 ≤ kaplanMeierPrefixWeight m a t x δFn := by
  rw [kaplanMeierPrefixWeight_def]; split_ifs
  · exact le_rfl
  · exact kaplanMeierPrefixWeightFull_nonneg m t x δFn

/-- Uniform upper bound `kaplanMeierPrefixWeight m a t x δFn ≤ m + 1`. -/
theorem kaplanMeierPrefixWeight_le_succ (m : ℕ) (a t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) : kaplanMeierPrefixWeight m a t x δFn ≤ (m + 1 : ℝ) := by
  rw [kaplanMeierPrefixWeight_def]; split_ifs
  · positivity
  · exact kaplanMeierPrefixWeightFull_le_succ m t x δFn

/-- Joint measurability of `(t, x) ↦ kaplanMeierPrefixWeightFull m t x δFn`. -/
theorem measurable_kaplanMeierPrefixWeightFull_uncurry (m : ℕ) (δFn : ℝ → ℝ → Bool)
    (hδm : Measurable (Function.uncurry δFn)) :
    Measurable (fun p : ℝ × (Fin m → ℝ × ℝ) ↦ kaplanMeierPrefixWeightFull m p.1 p.2 δFn) := by
  classical
  let Z : Fin m → ℝ × (Fin m → ℝ × ℝ) → ℝ := fun j p ↦ min (p.2 j).1 (p.2 j).2
  have hZ : ∀ j, Measurable (Z j) := fun j ↦ by dsimp [Z]; fun_prop
  have heq : (fun p : ℝ × (Fin m → ℝ × ℝ) ↦ kaplanMeierPrefixWeightFull m p.1 p.2 δFn) =
      fun p ↦ ∏ j : Fin m, if Z j p < p.1 then
        if δFn (p.2 j).1 (p.2 j).2 then (1 : ℝ)
        else ((m + 1 : ℝ) - (∑ j' : Fin m, if Z j' p < Z j p then (1 : ℝ) else 0)) /
             ((m : ℝ) - (∑ j' : Fin m, if Z j' p < Z j p then (1 : ℝ) else 0))
      else 1 := by
    ext p
    unfold kaplanMeierPrefixWeightFull
    rw [← Finset.prod_filter (p := fun j : Fin m ↦ Z j p < p.1)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (obsRank (fun j' ↦ min (p.2 j').1 (p.2 j').2) j : ℝ) =
        ∑ j' : Fin m, if Z j' p < Z j p then (1 : ℝ) else 0 by
      rw [obsRank, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by split_ifs <;> simp]
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun j _ ↦ Measurable.ite
    (measurableSet_lt (hZ j) measurable_fst) ?_ measurable_const
  have hcard_m : Measurable fun p ↦ ∑ j' : Fin m, if Z j' p < Z j p then (1 : ℝ) else 0 :=
    Finset.measurable_sum Finset.univ fun j' _ ↦
      Measurable.ite (measurableSet_lt (hZ j') (hZ j)) measurable_const measurable_const
  exact Measurable.ite ((hδm.comp ((measurable_pi_apply j).comp measurable_snd))
      (measurableSet_singleton true)) measurable_const
    ((measurable_const.sub hcard_m).div (measurable_const.sub hcard_m))

/-- Joint measurability of `(a, x) ↦ kaplanMeierPrefixWeight m a t x δFn`. -/
theorem measurable_kaplanMeierPrefixWeight_uncurry (m : ℕ) (t : ℝ) (δFn : ℝ → ℝ → Bool)
    (hδm : Measurable (Function.uncurry δFn)) :
    Measurable (fun p : ℝ × (Fin m → ℝ × ℝ) ↦ kaplanMeierPrefixWeight m p.1 t p.2 δFn) := by
  classical
  have h1 : MeasurableSet {p : ℝ × (Fin m → ℝ × ℝ) |
      ∃ j : Fin m, min (p.2 j).1 (p.2 j).2 ≤ p.1} := by
    rw [show {p : ℝ × (Fin m → ℝ × ℝ) | ∃ j : Fin m, min (p.2 j).1 (p.2 j).2 ≤ p.1} =
        ⋃ j : Fin m, {p | min (p.2 j).1 (p.2 j).2 ≤ p.1} by ext p; simp]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_le (by fun_prop) measurable_fst
  have h_eq : (fun p : ℝ × (Fin m → ℝ × ℝ) ↦ kaplanMeierPrefixWeight m p.1 t p.2 δFn) =
      fun p ↦ if ∃ j : Fin m, min (p.2 j).1 (p.2 j).2 ≤ p.1 then 0
        else kaplanMeierPrefixWeightFull m t p.2 δFn := by
    ext p; exact kaplanMeierPrefixWeight_def m p.1 t p.2 δFn
  rw [h_eq]
  exact Measurable.ite h1 measurable_const
    ((measurable_kaplanMeierPrefixWeightFull_uncurry m δFn hδm).comp
      (measurable_const.prodMk measurable_snd))

/-- Measurability of `x ↦ kaplanMeierPrefixWeight m a t x δFn`. -/
theorem measurable_kaplanMeierPrefixWeight (m : ℕ) (a t : ℝ) (δFn : ℝ → ℝ → Bool)
    (hδm : Measurable (Function.uncurry δFn)) :
    Measurable (fun x : Fin m → ℝ × ℝ ↦ kaplanMeierPrefixWeight m a t x δFn) :=
  (measurable_kaplanMeierPrefixWeight_uncurry m t δFn hδm).comp
    (measurable_const.prodMk measurable_id)

/-- Measurability of `x ↦ kaplanMeierPrefixWeightFull m t x δFn`. -/
theorem measurable_kaplanMeierPrefixWeightFull (m : ℕ) (t : ℝ) (δFn : ℝ → ℝ → Bool)
    (hδm : Measurable (Function.uncurry δFn)) :
    Measurable (fun x : Fin m → ℝ × ℝ ↦ kaplanMeierPrefixWeightFull m t x δFn) :=
  (measurable_kaplanMeierPrefixWeightFull_uncurry m δFn hδm).comp
    (measurable_const.prodMk measurable_id)

/-- When every observation exceeds `a`, `kaplanMeierPrefixWeight` coincides with
`kaplanMeierPrefixWeightFull`. -/
theorem kaplanMeierPrefixWeight_eq_full_of_forall_lt (m : ℕ) (a t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) (ha : ∀ j : Fin m, a < min (x j).1 (x j).2) :
    kaplanMeierPrefixWeight m a t x δFn = kaplanMeierPrefixWeightFull m t x δFn := by
  rw [kaplanMeierPrefixWeight_def]
  exact ite_eq_right fun ⟨j, hj⟩ ↦ (ha j).not_ge hj

/-- Pointwise convergence of `kaplanMeierPrefixWeight m (-n) t x δFn` to
`kaplanMeierPrefixWeightFull m t x δFn` as `n → ∞`. -/
theorem tendsto_kaplanMeierPrefixWeight_atBot (m : ℕ) (t : ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) :
    Tendsto (fun n : ℕ ↦ kaplanMeierPrefixWeight m (-(n : ℝ)) t x δFn) atTop
      (𝓝 (kaplanMeierPrefixWeightFull m t x δFn)) := by
  rcases m with _ | m
  · simp_rw [fun n : ℕ ↦
      kaplanMeierPrefixWeight_eq_full_of_forall_lt 0 (-(n : ℝ)) t x δFn fun j ↦ j.elim0]
    exact tendsto_const_nhds
  · obtain ⟨N, hN⟩ := exists_nat_gt (-Finset.univ.inf' Finset.univ_nonempty
      fun j : Fin (m + 1) ↦ min (x j).1 (x j).2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    refine kaplanMeierPrefixWeight_eq_full_of_forall_lt (m + 1) (-(n : ℝ)) t x δFn fun j ↦ ?_
    have hle := Finset.inf'_le (fun j : Fin (m + 1) ↦ min (x j).1 (x j).2) (Finset.mem_univ j)
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- Recursive leave-one-out expansion of `kaplanMeierPrefixWeight (m + 1) a t x δFn` around the
minimum observation in `(a, t)`. -/
theorem kaplanMeierPrefixWeight_succ_eq (m : ℕ) (a t : ℝ) (hat : a ≤ t)
    (x : Fin (m + 1) → ℝ × ℝ) (δFn : ℝ → ℝ → Bool)
    (hinj : Function.Injective (fun i : Fin (m + 1) ↦ min (x i).1 (x i).2))
    (hne_t : ∀ i : Fin (m + 1), min (x i).1 (x i).2 ≠ t) :
    kaplanMeierPrefixWeight (m + 1) a t x δFn =
      (if ∀ i : Fin (m + 1), t < min (x i).1 (x i).2 then 1 else 0) +
      ∑ i : Fin (m + 1),
        (if a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t then
          (if δFn (x i).1 (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
            kaplanMeierPrefixWeight m (min (x i).1 (x i).2) t
              (fun j ↦ x (i.succAbove j)) δFn
         else 0) := by
  classical
  let Z : Fin (m + 1) → ℝ := fun i ↦ min (x i).1 (x i).2
  have hdrop0 : ∀ {i₀ i : Fin (m + 1)}, i₀ ≠ i → Z i₀ ≤ Z i →
      kaplanMeierPrefixWeight m (Z i) t (fun j ↦ x (i.succAbove j)) δFn = 0 := fun hne hle ↦ by
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hne
    rw [kaplanMeierPrefixWeight_def]; exact ite_eq_left ⟨j₀, by simpa [hj₀, Z] using hle⟩
  by_cases ha_le : ∃ i : Fin (m + 1), Z i ≤ a
  · obtain ⟨i₀, hi₀⟩ := ha_le
    rw [show kaplanMeierPrefixWeight (m + 1) a t x δFn = 0 by
        rw [kaplanMeierPrefixWeight_def]; exact ite_eq_left ⟨i₀, hi₀⟩,
      ite_eq_right fun h ↦ (hi₀.trans hat).not_gt (h i₀), zero_add]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : a < Z i ∧ Z i < t
    · rw [ite_eq_left h, hdrop0 (fun heq ↦ by subst heq; linarith [h.1, hi₀])
        (hi₀.trans h.1.le), mul_zero]
    · exact ite_eq_right h
  · have hall_a_lt : ∀ i : Fin (m + 1), a < Z i := fun i ↦ lt_of_not_ge fun h ↦ ha_le ⟨i, h⟩
    by_cases hall_t_lt : ∀ i : Fin (m + 1), t < Z i
    · have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ Z j < t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_lt_of_gt (hall_t_lt j)
      have hleft : kaplanMeierPrefixWeight (m + 1) a t x δFn = 1 := by
        rw [kaplanMeierPrefixWeight_def, ite_eq_right ha_le]
        unfold kaplanMeierPrefixWeightFull
        change (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ Z j < t), _) = 1
        rw [hfilt, Finset.prod_empty]
      rw [hleft, ite_eq_left hall_t_lt, Finset.sum_eq_zero fun i _ ↦
        ite_eq_right fun h ↦ (hall_t_lt i).not_gt h.2, add_zero]
    · push Not at hall_t_lt; obtain ⟨i₁, hi₁⟩ := hall_t_lt
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Z
      have hi₀_le : ∀ i, Z i₀ ≤ Z i := fun i ↦ hi₀_min ▸ Finset.inf'_le Z (Finset.mem_univ i)
      have hi₀_lt : Z i₀ < t := (hi₀_le i₁).trans_lt (lt_of_le_of_ne hi₁ (hne_t i₁))
      have hi₀_strict : ∀ j : Fin m, Z i₀ < Z (i₀.succAbove j) := fun j ↦
        lt_of_le_of_ne (hi₀_le _) fun heq ↦ Fin.succAbove_ne i₀ j (hinj heq.symm)
      have hrhs : (∑ i : Fin (m + 1),
          if a < Z i ∧ Z i < t then
            (if δFn (x i).1 (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
              kaplanMeierPrefixWeight m (Z i) t (fun j ↦ x (i.succAbove j)) δFn else 0) =
          (if δFn (x i₀).1 (x i₀).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
            kaplanMeierPrefixWeight m (Z i₀) t (fun j ↦ x (i₀.succAbove j)) δFn := by
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
            by_cases h : a < Z i ∧ Z i < t
            · rw [ite_eq_left h, hdrop0 hne.symm (hi₀_le i), mul_zero]
            · exact ite_eq_right h)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        exact ite_eq_left ⟨hall_a_lt i₀, hi₀_lt⟩
      rw [ite_eq_right fun h ↦ (h i₀).not_gt hi₀_lt, zero_add, hrhs]
      have hno_drop : ¬ ∃ j : Fin m, min (x (i₀.succAbove j)).1 (x (i₀.succAbove j)).2 ≤ Z i₀ :=
        fun ⟨j, hj⟩ ↦ (hi₀_strict j).not_ge hj
      rw [kaplanMeierPrefixWeight_def, kaplanMeierPrefixWeight_def,
        ite_eq_right ha_le, ite_eq_right hno_drop]
      unfold kaplanMeierPrefixWeightFull
      have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i < t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt⟩
      rw [← Finset.mul_prod_erase _ _ hi₀_mem, show obsRank Z i₀ = 0 from
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i' _ ↦
          not_lt_of_ge (hi₀_le i'))]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [show (if δFn (x i₀).1 (x i₀).2 then (1 : ℝ) else (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1))) =
          if δFn (x i₀).1 (x i₀).2 then 1 else ((m + 2 : ℝ) / (m + 1 : ℝ)) by split_ifs <;> ring]
      congr 1; symm
      refine Finset.prod_bij (fun (j : Fin m) _ ↦ i₀.succAbove j)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun i hi ↦ by
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hj]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩, hj⟩)
        (fun j _ ↦ ?_)
      have hrank_succ : obsRank Z (i₀.succAbove j) =
          obsRank (fun j' ↦ min (x (i₀.succAbove j')).1 (x (i₀.succAbove j')).2) j + 1 := by
        let S₁ := Finset.univ.filter (fun i' : Fin (m + 1) ↦ Z i' < Z (i₀.succAbove j))
        have hi₀_in : i₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_strict j⟩
        rw [obsRank, ← Finset.card_erase_add_one hi₀_in]; congr 1
        refine Finset.card_bij (fun i' hi' ↦
            Classical.choose (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi').1))
          (fun i' hi' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change Z (i₀.succAbove (Classical.choose _)) < Z (i₀.succAbove j)
            rw [Classical.choose_spec (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi').1)]
            exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi').2).2⟩)
          (fun a₁ ha₁ a₂ ha₂ heq ↦ by
            have h1 :=
              Classical.choose_spec (Fin.exists_succAbove_eq (Finset.mem_erase.mp ha₁).1)
            have h2 :=
              Classical.choose_spec (Fin.exists_succAbove_eq (Finset.mem_erase.mp ha₂).1)
            rw [← h1, ← h2, heq])
          (fun j' hj' ↦ ⟨i₀.succAbove j', Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩⟩,
            Fin.succAbove_right_injective
              (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i₀ j')))⟩)
      rw [hrank_succ]; split_ifs
      · rfl
      · simp only [Nat.cast_add, Nat.cast_one]; ring_nf

private lemma prod_rank_telescope {m : ℕ} {Z' : Fin m → ℝ} (hinj' : Function.Injective Z')
    (T : Finset (Fin m)) (hdown : ∀ j ∈ T, ∀ j' : Fin m, Z' j' < Z' j → j' ∈ T) :
    (∏ j ∈ T, ((m : ℝ) - (obsRank Z' j : ℝ)) / ((m + 1 : ℝ) - (obsRank Z' j : ℝ))) =
      ((m + 1 : ℝ) - (T.card : ℝ)) / (m + 1 : ℝ) := by
  have hgen : ∀ k : ℕ, ∀ T : Finset (Fin m), T.card = k →
      (∀ j ∈ T, ∀ j' : Fin m, Z' j' < Z' j → j' ∈ T) →
      (∏ j ∈ T, ((m : ℝ) - (obsRank Z' j : ℝ)) / ((m + 1 : ℝ) - (obsRank Z' j : ℝ))) =
        ((m + 1 : ℝ) - (T.card : ℝ)) / (m + 1 : ℝ) := by
    intro k; induction k with
    | zero =>
      intro T hT _
      rw [Finset.card_eq_zero.mp hT]
      simp [div_self (by positivity : (m + 1 : ℝ) ≠ 0)]
    | succ k ih =>
      intro T hT hTdown
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image T Z' (Finset.card_pos.mp (by omega))
      let T' := T.erase j₀
      have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hj₀, hT]; rfl
      have hrank : obsRank Z' j₀ = k := by
        rw [obsRank, show Finset.univ.filter (fun j' : Fin m ↦ Z' j' < Z' j₀) = T' by
          ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T', Finset.mem_erase]
          exact ⟨fun hj' ↦ ⟨fun heq ↦ by subst heq; exact lt_irrefl _ hj', hTdown j₀ hj₀ j' hj'⟩,
            fun ⟨hne, hj'T⟩ ↦ lt_of_le_of_ne (hmax j' hj'T) fun heq ↦ hne (hinj' heq)⟩, hT'_card]
      have hk_lt_m : (k : ℝ) < m := by
        exact_mod_cast (show k < m by have := Finset.card_le_univ T; simp at this; omega)
      rw [← Finset.mul_prod_erase T _ hj₀,
        ih T' hT'_card (fun j hj j' hj' ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
          subst heq; exact (hmax j (Finset.erase_subset _ _ hj)).not_gt hj',
          hTdown j (Finset.erase_subset _ _ hj) j' hj'⟩),
        hrank, hT'_card, hT, Nat.cast_succ, show (m + 1 : ℝ) - ((k : ℝ) + 1) = (m : ℝ) - k by ring]
      field_simp [(by linarith : (m + 1 : ℝ) - k ≠ 0), (by positivity : (m + 1 : ℝ) ≠ 0)]
  exact hgen T.card T rfl hdown

/-- On a tie-free `(m + 1)`-sample `Fin.cons x₀ x` where observation `x₀` is uncensored, the
Kaplan–Meier jump mass at `min x₀.1 x₀.2` equals `(m + 1)⁻¹ * kaplanMeierPrefixWeightFull`. -/
theorem kaplanMeierJump_finCons_of_injective (m : ℕ) (x₀ : ℝ × ℝ) (x : Fin m → ℝ × ℝ)
    (δFn : ℝ → ℝ → Bool) (hδ₀ : δFn x₀.1 x₀.2 = true)
    (hinj : Function.Injective (fun i : Fin (m + 1) ↦
      min ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).1
          ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).2)) :
    kaplanMeierJump
        (fun i ↦ min ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).1
                     ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).2)
        (fun i ↦ δFn ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).1
                     ((Fin.cons x₀ x : Fin (m + 1) → ℝ × ℝ) i).2)
        (min x₀.1 x₀.2) =
      ((m + 1 : ℝ)⁻¹) * kaplanMeierPrefixWeightFull m (min x₀.1 x₀.2) x δFn := by
  let y : Fin (m + 1) → ℝ × ℝ := Fin.cons x₀ x
  let Z : Fin (m + 1) → ℝ := fun i ↦ min (y i).1 (y i).2
  let Z' : Fin m → ℝ := fun j ↦ min (x j).1 (x j).2
  let δ : Fin (m + 1) → Bool := fun i ↦ δFn (y i).1 (y i).2
  let t₀ : ℝ := Z 0
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ Z' j < t₀)
  have hinj' : Function.Injective Z' := fun j₁ j₂ h ↦
    Fin.succ_injective m (hinj (by simpa [Z, Z', y] using h))
  have hevent_t₀ : eventCountAt Z δ t₀ = 1 := by
    rw [eventCountAt_def, show Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i = t₀ ∧ δ i = true) =
        {0} by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
               exact ⟨fun ⟨hZ, _⟩ ↦ hinj hZ, fun hi ↦ by subst hi; exact ⟨rfl, hδ₀⟩⟩,
      Finset.card_singleton]
  have hcard_split : ∀ u : ℝ,
      (Finset.univ.filter (fun i : Fin (m + 1) ↦ u ≤ Z i)).card +
      (Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i < u)).card = m + 1 := fun u ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
        (Finset.mem_filter.mp h2).2.not_ge (Finset.mem_filter.mp h1).2),
      show Finset.univ.filter (fun i : Fin (m + 1) ↦ u ≤ Z i) ∪
        Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i < u) = Finset.univ by ext i; simp [le_or_gt],
      Finset.card_univ, Fintype.card_fin]
  have hlt_bij : ∀ u ≤ t₀, (Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i < u)).card =
      (Finset.univ.filter (fun j : Fin m ↦ Z' j < u)).card := fun u hu ↦
    Finset.card_bij (fun (i : Fin (m + 1)) hi ↦ i.pred fun h0 ↦
        hu.not_gt (by have := (Finset.mem_filter.mp hi).2; rwa [h0] at this))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : i ≠ 0 := fun h0 ↦
          hu.not_gt (by have := (Finset.mem_filter.mp hi).2; rwa [h0] at this)
        have hlt := (Finset.mem_filter.mp hi).2; rwa [← Fin.succ_pred i h0] at hlt⟩)
      (fun _ _ _ _ heq ↦ Fin.pred_inj.mp heq)
      (fun j hj ↦ ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
        Fin.pred_succ j⟩)
  have hatRisk_eq : atRiskCount Z t₀ = m + 1 - S.card := by
    rw [atRiskCount_def]; have h1 := hcard_split t₀; have h2 := hlt_bij t₀ le_rfl
    change (Finset.univ.filter (fun i : Fin (m + 1) ↦ Z i < t₀)).card = S.card at h2; omega
  have hS_le : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hleft_eq : leftLim (kaplanMeier Z δ) t₀ =
      ∏ j ∈ S, if δFn (x j).1 (x j).2 then
        ((m : ℝ) - (obsRank Z' j : ℝ)) / ((m + 1 : ℝ) - (obsRank Z' j : ℝ)) else 1 := by
    rw [leftLim_kaplanMeier]
    let g : Fin m → ℝ := fun j ↦ if δFn (x j).1 (x j).2 then
      ((m : ℝ) - (obsRank Z' j : ℝ)) / ((m + 1 : ℝ) - (obsRank Z' j : ℝ)) else 1
    have hprod_filt : (∏ j ∈ S, g j) =
        ∏ j ∈ S.filter (fun j ↦ δFn (x j).1 (x j).2 = true), g j := by
      conv_rhs => rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun j _ ↦ by
        by_cases hδj : δFn (x j).1 (x j).2 = true <;> simp [g, hδj]
    change _ = ∏ j ∈ S, g j; rw [hprod_filt]; symm
    refine Finset.prod_bij (fun (j : Fin m) _ ↦ Z' j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr
        ⟨j.succ, (Finset.mem_filter.mp hj).2, rfl⟩,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)
      (fun _ _ _ _ heq ↦ hinj' heq)
      (fun u hu ↦ by
        obtain ⟨i, hδi, hZi⟩ := mem_eventTimeFinset_iff.mp (Finset.mem_filter.mp hu).1
        have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; exact (Finset.mem_filter.mp hu).2.ne hZi.symm
        let j : Fin m := i.pred hi0
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · have : Z' j = Z i := by rw [← Fin.succ_pred i hi0]; rfl
          rw [this, hZi]; exact (Finset.mem_filter.mp hu).2
        · have : δFn (x j).1 (x j).2 = δ i := by rw [← Fin.succ_pred i hi0]; rfl
          rwa [this]
        · have : Z' j = Z i := by rw [← Fin.succ_pred i hi0]; rfl
          rwa [this])
      (fun j hj ↦ by
        have hjS := (Finset.mem_filter.mp hj).1; have hδj := (Finset.mem_filter.mp hj).2
        rw [show g j = ((m : ℝ) - (obsRank Z' j : ℝ)) / ((m + 1 : ℝ) - (obsRank Z' j : ℝ)) by
          exact ite_eq_left hδj]
        have hev_u : eventCountAt Z δ (Z' j) = 1 := by
          rw [eventCountAt_def, show Finset.univ.filter (fun i ↦ Z i = Z' j ∧ δ i = true) =
              {j.succ} by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨hZ, _⟩ ↦ hinj (hZ.trans rfl), fun hi ↦ by subst hi; exact ⟨rfl, hδj⟩⟩,
            Finset.card_singleton]
        have hatRisk_u : atRiskCount Z (Z' j) = m + 1 - obsRank Z' j := by
          rw [atRiskCount_def]; have := hcard_split (Z' j)
          have hlt := hlt_bij (Z' j) (Finset.mem_filter.mp hjS).2.le
          change _ = m + 1 - (Finset.univ.filter (fun j' : Fin m ↦ Z' j' < Z' j)).card; omega
        have hr_le : obsRank Z' j ≤ m := (obsRank_lt Z' j).le
        rw [hev_u, hatRisk_u, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hden_ne : (m : ℝ) + 1 - (obsRank Z' j : ℝ) ≠ 0 := by
          have hr_real : (obsRank Z' j : ℝ) ≤ m := by exact_mod_cast hr_le
          linarith
        rw [one_sub_div hden_ne]; congr 1; ring)
  have hprod_S := prod_rank_telescope hinj' S fun j hj j' hj' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.trans (Finset.mem_filter.mp hj).2⟩
  have hleft_mul_weight : leftLim (kaplanMeier Z δ) t₀ =
      (((m + 1 : ℝ) - (S.card : ℝ)) / (m + 1 : ℝ)) * kaplanMeierPrefixWeightFull m t₀ x δFn := by
    rw [hleft_eq, ← hprod_S]
    unfold kaplanMeierPrefixWeightFull
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hr_lt : (obsRank Z' j : ℝ) < m := by exact_mod_cast obsRank_lt Z' j
    by_cases hδj : δFn (x j).1 (x j).2 = true
    · simp [hδj, Z']
    · simp only [hδj, Bool.false_eq_true, ↓reduceIte, Z']; change 1 = (_ / _) * (_ / _)
      rw [div_mul_div_cancel₀ (by change (m + 1 : ℝ) - (obsRank Z' j : ℝ) ≠ 0; linarith),
        div_self (by change (m : ℝ) - (obsRank Z' j : ℝ) ≠ 0; linarith)]
  rw [kaplanMeierJump_eq_mul_div]
  change leftLim (kaplanMeier Z δ) t₀ * ((eventCountAt Z δ t₀ : ℝ) / (atRiskCount Z t₀ : ℝ)) = _
  rw [hevent_t₀, hatRisk_eq, hleft_mul_weight, Nat.cast_one,
    Nat.cast_sub (by omega : S.card ≤ m + 1), Nat.cast_add, Nat.cast_one]
  have hS_ne : (m + 1 : ℝ) - (S.card : ℝ) ≠ 0 := by
    have hS_real : (S.card : ℝ) ≤ m := by exact_mod_cast hS_le
    linarith
  rw [show t₀ = min x₀.1 x₀.2 from rfl]
  field_simp [hS_ne, (by positivity : (m + 1 : ℝ) ≠ 0)]

end DistinctSampleJumpFormula

end ProbabilityTheory
