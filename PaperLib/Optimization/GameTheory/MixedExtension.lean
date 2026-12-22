module

public import PaperLib.Optimization.GameTheory.MixedDominance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Probability-Measure Mixed Extensions and Uniform Payoff Stability

This module develops probability-measure mixed extensions of strategic-form games over
arbitrary measurable action spaces `X : ι → Type*` with finite player index type `ι`:

- **Product mixed-strategy measures**: building on `MeasureTheory.ProbabilityMeasure.SupportedOn S`
  (from `PaperLib.MeasureTheory.Integral.WeakSemicontinuity`, probability measures supported on a
  possibly non-measurable feasible strategy set `S : Set α` via nullity of `Sᶜ`), defines the
  product mixed-strategy measure `prodMixedMeasure σ` and evaluates it on `Set.pi Set.univ S` and
  Dirac embeddings `diracProba`.
- **Expected payoffs and Fubini unilateral disintegration**: Bochner-integral expected payoffs
  `expectedPayoff u i σ`, integrability on `prodMixedMeasure σ` from strong measurability and
  boundedness on `Set.pi Set.univ S`, and unilateral disintegration
  `expectedPayoff_update_eq_integral` expressing `expectedPayoff u i (Function.update σ i τ)` as
  the `τ`-integral of pure-deviation expected payoffs without singleton measurability hypotheses.
- **Mixed $\varepsilon$-Nash and Nash equilibria**: `IsMixedEpsNashEquilibriumOn` extending
  `IsMixedNashEquilibriumOn` (from `PaperLib.Optimization.GameTheory.MixedDominance`) and
  bridging `GameTheory.Basic` to mixed extensions, pure-deviation reductions
  `isMixedEpsNashEquilibriumOn_iff_pure` and `isMixedNashEquilibriumOn_iff_pure`, and Dirac
  embedding equivalences `isMixedEpsNashEquilibriumOn_diracProba_iff` and
  `isMixedNashEquilibriumOn_diracProba_iff`.
- **Uniform payoff-approximation stability**: quantitative Lipschitz-style stability bounds
  `abs_expectedPayoff_sub_le`, `isMixedEpsNashEquilibriumOn_of_approx`, and
  `isMixedNashEquilibriumOn_approx` showing that a uniform payoff error `δ` on `Set.pi Set.univ S`
  inflates mixed Nash equilibrium error by at most `2 * δ`.
- **Concrete interval-game and sharpness witnesses**: continuous two-player games on `[0, 1]^2`
  exhibiting exact mixed Nash equilibria (including genuinely mixed strategies), strict
  non-equilibria, and exact sharpness of the `2 * δ` constant at `δ = 1 / 2`.

## Main declarations

- `GameTheory.prodMixedMeasure`, `GameTheory.prodMixedMeasure_pi_mem_compl_eq_zero`,
  `GameTheory.ae_mem_pi_prodMixedMeasure`, `GameTheory.prodMixedMeasure_diracProba`: product mixed
  measures over `ProbabilityMeasure.SupportedOn` and pure profile evaluation.
- `GameTheory.expectedPayoff`, `GameTheory.integrable_of_stronglyMeasurable_boundedOn_pi`,
  `GameTheory.expectedPayoff_diracProba`, `GameTheory.expectedPayoff_update_eq_integral`:
  expected payoffs, integrability, and Fubini unilateral disintegration.
- `GameTheory.IsMixedEpsNashEquilibriumOn`,
  `GameTheory.IsMixedEpsNashEquilibriumOn.le_diracProba`,
  `GameTheory.IsMixedNashEquilibriumOn.le_diracProba`,
  `GameTheory.isMixedEpsNashEquilibriumOn_iff_pure`,
  `GameTheory.isMixedNashEquilibriumOn_iff_pure`,
  `GameTheory.isMixedEpsNashEquilibriumOn_diracProba_iff`,
  `GameTheory.isMixedNashEquilibriumOn_diracProba_iff`: mixed $\varepsilon$-equilibrium
  definitions and pure/Dirac reductions extending `GameTheory.IsMixedNashEquilibriumOn`.
- `GameTheory.abs_expectedPayoff_sub_le`, `GameTheory.isMixedEpsNashEquilibriumOn_of_approx`,
  `GameTheory.isMixedNashEquilibriumOn_approx`: uniform payoff-approximation stability.
- `GameTheory.unitIntervalStrategies`, `GameTheory.intervalCenterPayoff`,
  `GameTheory.isMixedNashEquilibriumOn_intervalCenterPayoff`,
  `GameTheory.not_isMixedEpsNashEquilibriumOn_intervalCenterPayoff_zero`: non-vacuity and `2 * δ`
  sharpness witnesses on `[0, 1]^2`.

## References

* Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, Sandra Ulrich Ngueveu, *Computing
  Approximate Nash Equilibria for Integer Programming Games*, arXiv:2402.04250 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace GameTheory

open MeasureTheory

section ProductMixedMeasure

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Product measure on the strategy profile space `∀ j, X j` induced by a mixed strategy profile
`σ : ∀ j, ProbabilityMeasure (X j)`. -/
noncomputable def prodMixedMeasure (σ : ∀ j, ProbabilityMeasure (X j)) : Measure (∀ j, X j) :=
  Measure.pi fun j ↦ (σ j : Measure (X j))

/-- Definitional equality for `prodMixedMeasure`. -/
theorem prodMixedMeasure_def (σ : ∀ j, ProbabilityMeasure (X j)) :
    prodMixedMeasure σ = Measure.pi fun j ↦ (σ j : Measure (X j)) := by
  rfl

/-- `prodMixedMeasure σ` is a probability measure on `∀ j, X j`. -/
instance isProbabilityMeasure_prodMixedMeasure (σ : ∀ j, ProbabilityMeasure (X j)) :
    IsProbabilityMeasure (prodMixedMeasure σ) := by
  rw [prodMixedMeasure_def]
  infer_instance

/-- If every player's mixed strategy `σ j` lies in `ProbabilityMeasure.SupportedOn (S j)`, then
the complement of `Set.pi Set.univ S` has `prodMixedMeasure σ`-measure zero (without measurability
of `S j`). -/
theorem prodMixedMeasure_pi_mem_compl_eq_zero {S : ∀ j, Set (X j)}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)) :
    prodMixedMeasure σ (Set.pi Set.univ S)ᶜ = 0 := by
  have hcompl : (Set.pi Set.univ S)ᶜ = ⋃ j : ι, Function.eval j ⁻¹' (S j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [prodMixedMeasure_def, hcompl, measure_iUnion_null_iff]
  intro j
  exact Measure.pi_eval_preimage_null (fun k ↦ (σ k : Measure (X k)))
    (ProbabilityMeasure.mem_supportedOn_iff.mp (hσ j))

/-- Under `∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)`, almost every profile `x` under
`prodMixedMeasure σ` lies in `Set.pi Set.univ S`. -/
theorem ae_mem_pi_prodMixedMeasure {S : ∀ j, Set (X j)} {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)) :
    ∀ᵐ x ∂prodMixedMeasure σ, x ∈ Set.pi Set.univ S := by
  rw [ae_iff]
  exact prodMixedMeasure_pi_mem_compl_eq_zero hσ

/-- The product mixed measure of pure Dirac strategies `fun j ↦ diracProba (x j)` equals
`Measure.dirac x`, without requiring singleton measurability. -/
theorem prodMixedMeasure_diracProba (x : ∀ j, X j) :
    prodMixedMeasure (fun j ↦ diracProba (x j)) = Measure.dirac x := by
  rw [prodMixedMeasure_def]
  refine Measure.pi_eq (μ := fun j ↦ (diracProba (x j) : Measure (X j))) fun s hs ↦ ?_
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
  classical
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    change (diracProba (x j)).toMeasure (s j) = 1
    exact diracProba_toMeasure_apply_of_mem (hx j trivial)
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
    obtain ⟨j₀, hj₀⟩ := hx
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    change (diracProba (x j₀)).toMeasure (s j₀) = 0
    rw [diracProba_toMeasure_apply' (x j₀) (hs j₀)]
    simp [hj₀]

end ProductMixedMeasure

section ExpectedPayoffAndDisintegration

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Expected payoff of player `i` under mixed-strategy profile `σ` for real-valued payoffs
`u : ι → (∀ j, X j) → ℝ`, defined as the Bochner integral with respect to `prodMixedMeasure σ`. -/
noncomputable def expectedPayoff (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (σ : ∀ j, ProbabilityMeasure (X j)) : ℝ :=
  ∫ x, u i x ∂prodMixedMeasure σ

/-- Definitional equality for `expectedPayoff`. -/
theorem expectedPayoff_def (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (σ : ∀ j, ProbabilityMeasure (X j)) :
    expectedPayoff u i σ = ∫ x, u i x ∂prodMixedMeasure σ := by
  rfl

/-- Pointwise evaluation of `expectedPayoff`. -/
@[grind =]
theorem expectedPayoff_apply {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {σ : ∀ j, ProbabilityMeasure (X j)} :
    expectedPayoff u i σ = ∫ x, u i x ∂prodMixedMeasure σ := by
  rfl

/-- Every strongly measurable function bounded on `Set.pi Set.univ S` is integrable with respect
to `prodMixedMeasure σ` whenever `∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)`. -/
theorem integrable_of_stronglyMeasurable_boundedOn_pi {S : ∀ j, Set (X j)}
    {f : (∀ j, X j) → ℝ} (hf : StronglyMeasurable f) {C : ℝ}
    (hbdd : ∀ x ∈ Set.pi Set.univ S, |f x| ≤ C) {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)) :
    Integrable f (prodMixedMeasure σ) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_pi_prodMixedMeasure hσ] with x hx
  simpa only [Real.norm_eq_abs] using hbdd x hx

/-- Evaluation of `expectedPayoff` on a profile of Dirac probability measures when `u i` is
strongly measurable (requiring no singleton measurability). -/
theorem expectedPayoff_diracProba_of_stronglyMeasurable {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hu : StronglyMeasurable (u i)) (x : ∀ j, X j) :
    expectedPayoff u i (fun j ↦ diracProba (x j)) = u i x := by
  rw [expectedPayoff_def, prodMixedMeasure_diracProba]
  exact integral_dirac' (u i) x hu

/-- Evaluation of `expectedPayoff` on a profile of Dirac probability measures when every action
space has measurable singletons. -/
@[simp]
theorem expectedPayoff_diracProba [∀ j, MeasurableSingletonClass (X j)]
    (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) :
    expectedPayoff u i (fun j ↦ diracProba (x j)) = u i x := by
  rw [expectedPayoff_def, prodMixedMeasure_diracProba]
  exact integral_dirac (u i) x

section UnilateralDisintegration

private def splitUpdateEquiv [DecidableEq ι] (X : ι → Type*) [∀ i, MeasurableSpace (X i)]
    (i : ι) :
    (∀ j, X j) ≃ᵐ X i × (∀ j : {j : ι // j ≠ i}, X j) :=
  (MeasurableEquiv.piEquivPiSubtypeProd X (fun j ↦ j = i)).trans
    ((MeasurableEquiv.piUnique (fun j : {j : ι // j = i} ↦ X j)).prodCongr
      (MeasurableEquiv.refl _))

private lemma measurePreserving_splitUpdateEquiv [DecidableEq ι]
    (σ : ∀ j, ProbabilityMeasure (X j)) (i : ι) (ρ : ProbabilityMeasure (X i)) :
    MeasurePreserving (splitUpdateEquiv X i)
      (prodMixedMeasure (Function.update σ i ρ))
      ((ρ : Measure (X i)).prod
        (Measure.pi fun j : {j : ι // j ≠ i} ↦ (σ j : Measure (X j)))) := by
  let μ : ∀ j, Measure (X j) := fun j ↦ (Function.update σ i ρ j : Measure (X j))
  have h1 := measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j = i)
  have hpi_eq : @Measure.pi {j : ι // j = i} (fun j ↦ X j)
      (Subtype.fintype (fun j ↦ j = i)) (fun j ↦ inferInstance) (fun j ↦ μ j) =
      Measure.pi (fun j : {j : ι // j = i} ↦ μ j) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hpi_eq] at h1
  have hfst : MeasurePreserving
      (MeasurableEquiv.piUnique (fun j : {j : ι // j = i} ↦ X j))
      (Measure.pi fun j : {j : ι // j = i} ↦ μ j)
      (ρ : Measure (X i)) := by
    have hμi : (fun j : {j : ι // j = i} ↦ μ j) default = (ρ : Measure (X i)) := by
      change (Function.update σ i ρ i : Measure (X i)) = (ρ : Measure (X i))
      rw [Function.update_self]
    rw [← hμi]
    exact MeasureTheory.measurePreserving_piUnique (fun j : {j : ι // j = i} ↦ μ j)
  have hsnd : MeasurePreserving (MeasurableEquiv.refl (∀ j : {j : ι // j ≠ i}, X j))
      (Measure.pi fun j : {j : ι // ¬ (j = i)} ↦ μ j)
      (Measure.pi fun j : {j : ι // j ≠ i} ↦ (σ j : Measure (X j))) := by
    have hμeq : (fun j : {j : ι // ¬ (j = i)} ↦ μ j) =
        (fun j : {j : ι // j ≠ i} ↦ (σ j : Measure (X j))) := by
      ext1 j
      simp [μ, j.property]
    rw [hμeq]
    exact MeasurePreserving.id _
  change MeasurePreserving (splitUpdateEquiv X i) (Measure.pi μ) _
  exact (hfst.prod hsnd).comp h1

/-- Measurable-integrability helper: if `u i` is integrable under `prodMixedMeasure (update σ i τ)`,
then `y ↦ expectedPayoff u i (Function.update σ i (diracProba y))` is integrable with respect to
`(τ : Measure (X i))` and its integral equals `expectedPayoff u i (Function.update σ i τ)`. -/
private lemma unilateral_disintegration_aux [DecidableEq ι]
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)}
    {τ : ProbabilityMeasure (X i)}
    (hint : Integrable (u i) (prodMixedMeasure (Function.update σ i τ))) :
    Integrable (fun y : X i ↦ expectedPayoff u i (Function.update σ i (diracProba y)))
      (τ : Measure (X i)) ∧
    expectedPayoff u i (Function.update σ i τ) =
      ∫ y, expectedPayoff u i (Function.update σ i (diracProba y)) ∂(τ : Measure (X i)) := by
  let e := splitUpdateEquiv X i
  let ν : Measure (∀ j : {j : ι // j ≠ i}, X j) :=
    Measure.pi fun j : {j : ι // j ≠ i} ↦ (σ j : Measure (X j))
  have hmτ := measurePreserving_splitUpdateEquiv σ i τ
  let f : X i × (∀ j : {j : ι // j ≠ i}, X j) → ℝ := fun p ↦ u i (e.symm p)
  have hf_int : Integrable f ((τ : Measure (X i)).prod ν) := by
    rw [← hmτ.map_eq]
    exact (e.measurableEmbedding.integrable_map_iff).mpr
      (by simpa [Function.comp_def, f] using hint)
  have heq_lhs : expectedPayoff u i (Function.update σ i τ) =
      ∫ p, f p ∂((τ : Measure (X i)).prod ν) := by
    rw [← hmτ.map_eq, integral_map e.measurable.aemeasurable
      (by rw [hmτ.map_eq]; exact hf_int.aestronglyMeasurable)]
    simp [expectedPayoff_def, f]
  let g : X i × (∀ j : {j : ι // j ≠ i}, X j) → ℝ :=
    hf_int.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg_ae : f =ᵐ[(τ : Measure (X i)).prod ν] g :=
    hf_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ((τ : Measure (X i)).prod ν) := hf_int.congr hfg_ae
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hfg_ae)
  have hN_ae : ∀ᵐ y ∂(τ : Measure (X i)), ν (Prod.mk y ⁻¹' N) = 0 := by
    rw [Measure.prod_apply hN_meas] at hN_null
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hN_meas)] at hN_null
    exact hN_null
  have hg_slice_int : ∀ᵐ y ∂(τ : Measure (X i)), Integrable (fun z ↦ g (y, z)) ν :=
    ((integrable_prod_iff hg_int.aestronglyMeasurable).mp hg_int).1
  have h_ae_dirac :
      (fun y : X i ↦ expectedPayoff u i (Function.update σ i (diracProba y)))
        =ᵐ[(τ : Measure (X i))] fun y ↦ ∫ z, g (y, z) ∂ν := by
    filter_upwards [hN_ae, hg_slice_int] with y hyN hy_int
    have hmy := measurePreserving_splitUpdateEquiv σ i (diracProba y)
    have hN_dirac : ((diracProba y : Measure (X i)).prod ν) N = 0 := by
      rw [Measure.prod_apply hN_meas]
      change ∫⁻ y', ν (Prod.mk y' ⁻¹' N) ∂(Measure.dirac y) = 0
      rw [lintegral_dirac' _ (measurable_measure_prodMk_left hN_meas), hyN]
    have hfg_y : f =ᵐ[(diracProba y : Measure (X i)).prod ν] g := by
      change ∀ᵐ p ∂((diracProba y : Measure (X i)).prod ν), f p = g p
      rw [ae_iff]
      exact measure_mono_null hN_sub hN_dirac
    have hf_aem_y : AEStronglyMeasurable f ((diracProba y : Measure (X i)).prod ν) :=
      hg_sm.aestronglyMeasurable.congr hfg_y.symm
    have heq_y : expectedPayoff u i (Function.update σ i (diracProba y)) =
        ∫ p, f p ∂((diracProba y : Measure (X i)).prod ν) := by
      rw [← hmy.map_eq, integral_map e.measurable.aemeasurable
        (by rw [hmy.map_eq]; exact hf_aem_y)]
      simp [expectedPayoff_def, f]
    have hg_int_y : Integrable g ((diracProba y : Measure (X i)).prod ν) := by
      refine ⟨hg_sm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hg_sm.eNorm.aemeasurable]
      change ∫⁻ y', ∫⁻ z, ‖g (y', z)‖ₑ ∂ν ∂(Measure.dirac y) < ⊤
      rw [lintegral_dirac' _ hg_sm.eNorm.lintegral_prod_right']
      exact hy_int.hasFiniteIntegral
    rw [heq_y, integral_congr_ae hfg_y, integral_prod _ hg_int_y]
    change ∫ y', (∫ z, g (y', z) ∂ν) ∂(Measure.dirac y) = ∫ z, g (y, z) ∂ν
    exact integral_dirac' (fun y' ↦ ∫ z, g (y', z) ∂ν) y hg_sm.integral_prod_right'
  have hg_outer_int : Integrable (fun y : X i ↦ ∫ z, g (y, z) ∂ν) (τ : Measure (X i)) :=
    hg_int.integral_prod_left
  refine ⟨hg_outer_int.congr h_ae_dirac.symm, ?_⟩
  rw [heq_lhs, integral_congr_ae hfg_ae, integral_prod _ hg_int]
  exact integral_congr_ae h_ae_dirac.symm

/-- Fubini unilateral disintegration of `expectedPayoff`: whenever `u i` is integrable under
`prodMixedMeasure (Function.update σ i τ)`, the expected payoff of player `i` under unilateral
deviation `τ` equals the `τ`-integral of expected payoffs against pure deviations `diracProba y`
(without requiring singleton measurability on any action space). -/
theorem expectedPayoff_update_eq_integral [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {σ : ∀ j, ProbabilityMeasure (X j)} {τ : ProbabilityMeasure (X i)}
    (hint : Integrable (u i) (prodMixedMeasure (Function.update σ i τ))) :
    expectedPayoff u i (Function.update σ i τ) =
      ∫ y, expectedPayoff u i (Function.update σ i (diracProba y)) ∂(τ : Measure (X i)) :=
  (unilateral_disintegration_aux hint).2

/-- Integrability of `y ↦ expectedPayoff u i (Function.update σ i (diracProba y))` with respect
to `(τ : Measure (X i))` whenever `u i` is integrable under `prodMixedMeasure (update σ i τ)`. -/
theorem integrable_expectedPayoff_update_diracProba [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)} {τ : ProbabilityMeasure (X i)}
    (hint : Integrable (u i) (prodMixedMeasure (Function.update σ i τ))) :
    Integrable (fun y : X i ↦ expectedPayoff u i (Function.update σ i (diracProba y)))
      (τ : Measure (X i)) :=
  (unilateral_disintegration_aux hint).1

end UnilateralDisintegration

end ExpectedPayoffAndDisintegration

section MixedEquilibria

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Mixed-strategy profile `σ` is a constrained `ε`-Nash equilibrium on `S` if every `σ i`
belongs to `ProbabilityMeasure.SupportedOn (S i)` and no unilateral deviation
`τ ∈ ProbabilityMeasure.SupportedOn (S i)` increases player `i`'s expected payoff by more than
`ε`. -/
def IsMixedEpsNashEquilibriumOn (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (ε : ℝ)
    (σ : ∀ j, ProbabilityMeasure (X j)) : Prop :=
  IsEpsNashEquilibriumOn (fun i ↦ ProbabilityMeasure.SupportedOn (S i)) (expectedPayoff u) ε σ

/-- Definitional equality for `IsMixedEpsNashEquilibriumOn`. -/
theorem isMixedEpsNashEquilibriumOn_def (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (ε : ℝ)
    (σ : ∀ j, ProbabilityMeasure (X j)) :
    IsMixedEpsNashEquilibriumOn S u ε σ =
      ((∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
          expectedPayoff u i (Function.update σ i τ) ≤ expectedPayoff u i σ + ε) := by
  rw [IsMixedEpsNashEquilibriumOn, isEpsNashEquilibriumOn_def]

/-- Logical characterization of `IsMixedEpsNashEquilibriumOn`. -/
@[grind =]
theorem isMixedEpsNashEquilibriumOn_iff {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} :
    IsMixedEpsNashEquilibriumOn S u ε σ ↔
      (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
          expectedPayoff u i (Function.update σ i τ) ≤ expectedPayoff u i σ + ε := by
  rw [isMixedEpsNashEquilibriumOn_def]

/-- A mixed `0`-Nash equilibrium coincides with a mixed Nash equilibrium
(`IsMixedNashEquilibriumOn` from `PaperLib.Optimization.GameTheory.MixedDominance`). -/
@[simp]
theorem isMixedEpsNashEquilibriumOn_zero_iff {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} :
    IsMixedEpsNashEquilibriumOn S u 0 σ ↔ IsMixedNashEquilibriumOn S u σ := by
  simp only [isMixedEpsNashEquilibriumOn_iff, isMixedNashEquilibriumOn_iff,
    expectedPayoff_def, prodMixedMeasure_def, add_zero]

/-- Monotonicity of `IsMixedEpsNashEquilibriumOn` in the approximation tolerance `ε`. -/
theorem IsMixedEpsNashEquilibriumOn.mono_eps {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {ε₁ ε₂ : ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (h : IsMixedEpsNashEquilibriumOn S u ε₁ σ) (hε : ε₁ ≤ ε₂) :
    IsMixedEpsNashEquilibriumOn S u ε₂ σ :=
  IsEpsNashEquilibriumOn.mono_eps h hε

/-- Every coordinate `σ i` of a mixed `ε`-Nash equilibrium lies in
`ProbabilityMeasure.SupportedOn (S i)`. -/
theorem IsMixedEpsNashEquilibriumOn.mem {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} (h : IsMixedEpsNashEquilibriumOn S u ε σ) (i : ι) :
    σ i ∈ ProbabilityMeasure.SupportedOn (S i) :=
  (isMixedEpsNashEquilibriumOn_iff.mp h).1 i

/-- Unilateral mixed deviation bound for a mixed `ε`-Nash equilibrium. -/
theorem IsMixedEpsNashEquilibriumOn.le {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} (h : IsMixedEpsNashEquilibriumOn S u ε σ) {i : ι}
    {τ : ProbabilityMeasure (X i)} (hτ : τ ∈ ProbabilityMeasure.SupportedOn (S i)) :
    expectedPayoff u i (Function.update σ i τ) ≤ expectedPayoff u i σ + ε :=
  (isMixedEpsNashEquilibriumOn_iff.mp h).2 i τ hτ

/-- Pure-strategy deviation bound for a mixed `ε`-Nash equilibrium when `S i` is measurable. -/
theorem IsMixedEpsNashEquilibriumOn.le_diracProba_of_measurableSet {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (h : IsMixedEpsNashEquilibriumOn S u ε σ) {i : ι} (hSi : MeasurableSet (S i)) {y : X i}
    (hy : y ∈ S i) :
    expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ + ε :=
  h.le ((ProbabilityMeasure.diracProba_mem_supportedOn_iff hSi).mpr hy)

/-- Pure-strategy deviation bound for a mixed `ε`-Nash equilibrium when singletons are
measurable. -/
theorem IsMixedEpsNashEquilibriumOn.le_diracProba [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (h : IsMixedEpsNashEquilibriumOn S u ε σ) {i : ι} {y : X i} (hy : y ∈ S i) :
    expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ + ε :=
  h.le (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr hy)

/-- Pure-strategy deviation bound for a mixed Nash equilibrium when `S i` is measurable. -/
theorem IsMixedNashEquilibriumOn.le_diracProba_of_measurableSet {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (h : IsMixedNashEquilibriumOn S u σ) {i : ι} (hSi : MeasurableSet (S i)) {y : X i}
    (hy : y ∈ S i) :
    expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ := by
  simpa only [expectedPayoff_def, prodMixedMeasure_def] using
    h.le ((ProbabilityMeasure.diracProba_mem_supportedOn_iff hSi).mpr hy)

/-- Pure-strategy deviation bound for a mixed Nash equilibrium when singletons are measurable. -/
theorem IsMixedNashEquilibriumOn.le_diracProba [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (h : IsMixedNashEquilibriumOn S u σ) {i : ι} {y : X i} (hy : y ∈ S i) :
    expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ := by
  simpa only [expectedPayoff_def, prodMixedMeasure_def] using
    h.le (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr hy)

/-- Pure-deviation characterization of `IsMixedEpsNashEquilibriumOn` under explicit integrability
of all unilateral mixed deviations. -/
theorem isMixedEpsNashEquilibriumOn_iff_pure_of_integrable [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (hint : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (u i) (prodMixedMeasure (Function.update σ i τ))) :
    IsMixedEpsNashEquilibriumOn S u ε σ ↔
      (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ y ∈ S i,
          expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ + ε := by
  refine ⟨fun h ↦ ⟨h.mem, fun i y hy ↦ h.le_diracProba hy⟩, fun ⟨hmem, hpure⟩ ↦ ?_⟩
  rw [isMixedEpsNashEquilibriumOn_iff]
  refine ⟨hmem, fun i τ hτ ↦ ?_⟩
  have hint_i := hint i τ hτ
  rw [expectedPayoff_update_eq_integral hint_i]
  have h_ae : ∀ᵐ y ∂(τ : Measure (X i)),
      expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ + ε := by
    filter_upwards [ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hτ)] with y hy
    exact hpure i y hy
  have hle : ∫ y, expectedPayoff u i (Function.update σ i (diracProba y)) ∂(τ : Measure (X i)) ≤
      ∫ _ : X i, (expectedPayoff u i σ + ε) ∂(τ : Measure (X i)) :=
    integral_mono_ae (integrable_expectedPayoff_update_diracProba hint_i) (integrable_const _) h_ae
  simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] using hle

/-- Pure-deviation characterization of `IsMixedEpsNashEquilibriumOn` when every payoff `u i` is
strongly measurable and bounded on `Set.pi Set.univ S`. -/
theorem isMixedEpsNashEquilibriumOn_iff_pure [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} (hmeas : ∀ i, StronglyMeasurable (u i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ S, |u i x| ≤ C) :
    IsMixedEpsNashEquilibriumOn S u ε σ ↔
      (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ y ∈ S i,
          expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ + ε := by
  refine ⟨fun h ↦ ⟨h.mem, fun i y hy ↦ h.le_diracProba hy⟩, fun ⟨hmem, hpure⟩ ↦ ?_⟩
  refine (isMixedEpsNashEquilibriumOn_iff_pure_of_integrable ?_).mpr ⟨hmem, hpure⟩
  intro i τ hτ
  obtain ⟨C, hC⟩ := hbdd i
  refine integrable_of_stronglyMeasurable_boundedOn_pi (hmeas i) hC fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using hτ
  · simpa only [Function.update_of_ne hji] using hmem j

/-- Pure-deviation characterization of `IsMixedNashEquilibriumOn` when every payoff `u i` is
strongly measurable and bounded on `Set.pi Set.univ S`. -/
theorem isMixedNashEquilibriumOn_iff_pure [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {σ : ∀ j, ProbabilityMeasure (X j)}
    (hmeas : ∀ i, StronglyMeasurable (u i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ S, |u i x| ≤ C) :
    IsMixedNashEquilibriumOn S u σ ↔
      (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ y ∈ S i,
          expectedPayoff u i (Function.update σ i (diracProba y)) ≤ expectedPayoff u i σ := by
  simpa only [isMixedEpsNashEquilibriumOn_zero_iff, add_zero] using
    isMixedEpsNashEquilibriumOn_iff_pure (ε := 0) hmeas hbdd

/-- Any pure profile `x` whose Dirac embedding `fun j ↦ diracProba (x j)` is a mixed
`ε`-Nash equilibrium is itself a constrained `ε`-Nash equilibrium on `S`. -/
theorem isEpsNashEquilibriumOn_of_mixed_diracProba [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (h : IsMixedEpsNashEquilibriumOn S u ε (fun j ↦ diracProba (x j))) :
    IsEpsNashEquilibriumOn S u ε x := by
  rw [isEpsNashEquilibriumOn_iff]
  refine ⟨fun i ↦ ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mp (h.mem i), fun i y hy ↦ ?_⟩
  have hle := h.le_diracProba hy
  have hupd : Function.update (fun j ↦ diracProba (x j)) i (diracProba y) =
      fun j ↦ diracProba (Function.update x i y j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rwa [hupd, expectedPayoff_diracProba, expectedPayoff_diracProba] at hle

/-- Bridge between pure `IsEpsNashEquilibriumOn` and mixed `IsMixedEpsNashEquilibriumOn` at
Dirac profiles under explicit integrability of unilateral deviations. -/
theorem isMixedEpsNashEquilibriumOn_diracProba_iff_of_integrable
    [∀ j, MeasurableSingletonClass (X j)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {ε : ℝ} {x : ∀ j, X j}
    (hint : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (u i) (prodMixedMeasure (Function.update (fun j ↦ diracProba (x j)) i τ))) :
    IsMixedEpsNashEquilibriumOn S u ε (fun j ↦ diracProba (x j)) ↔
      IsEpsNashEquilibriumOn S u ε x := by
  refine ⟨isEpsNashEquilibriumOn_of_mixed_diracProba, fun hx ↦ ?_⟩
  rw [isEpsNashEquilibriumOn_iff] at hx
  rw [isMixedEpsNashEquilibriumOn_iff_pure_of_integrable hint]
  refine ⟨fun i ↦ ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hx.1 i), fun i y hy ↦ ?_⟩
  have hupd : Function.update (fun j ↦ diracProba (x j)) i (diracProba y) =
      fun j ↦ diracProba (Function.update x i y j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, expectedPayoff_diracProba, expectedPayoff_diracProba]
  exact hx.2 i y hy

/-- Bridge between pure `IsEpsNashEquilibriumOn` and mixed `IsMixedEpsNashEquilibriumOn` at
Dirac profiles when payoffs are strongly measurable and bounded on `Set.pi Set.univ S`. -/
theorem isMixedEpsNashEquilibriumOn_diracProba_iff [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (hmeas : ∀ i, StronglyMeasurable (u i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ z ∈ Set.pi Set.univ S, |u i z| ≤ C) :
    IsMixedEpsNashEquilibriumOn S u ε (fun j ↦ diracProba (x j)) ↔
      IsEpsNashEquilibriumOn S u ε x := by
  refine ⟨isEpsNashEquilibriumOn_of_mixed_diracProba, fun hx ↦ ?_⟩
  rw [isEpsNashEquilibriumOn_iff] at hx
  rw [isMixedEpsNashEquilibriumOn_iff_pure hmeas hbdd]
  refine ⟨fun i ↦ ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hx.1 i), fun i y hy ↦ ?_⟩
  have hupd : Function.update (fun j ↦ diracProba (x j)) i (diracProba y) =
      fun j ↦ diracProba (Function.update x i y j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, expectedPayoff_diracProba, expectedPayoff_diracProba]
  exact hx.2 i y hy

/-- Bridge between pure `IsNashEquilibriumOn` and mixed `IsMixedNashEquilibriumOn` at Dirac
profiles when payoffs are strongly measurable and bounded on `Set.pi Set.univ S`. -/
theorem isMixedNashEquilibriumOn_diracProba_iff [∀ j, MeasurableSingletonClass (X j)]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hmeas : ∀ i, StronglyMeasurable (u i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ z ∈ Set.pi Set.univ S, |u i z| ≤ C) :
    IsMixedNashEquilibriumOn S u (fun j ↦ diracProba (x j)) ↔
      IsNashEquilibriumOn S u x := by
  simpa only [isMixedEpsNashEquilibriumOn_zero_iff, isEpsNashEquilibriumOn_zero_iff] using
    isMixedEpsNashEquilibriumOn_diracProba_iff (ε := 0) hmeas hbdd

end MixedEquilibria

section UniformApproximationStability

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Uniform payoff approximation bound on `expectedPayoff`: if `|u i x - uHat i x| ≤ δ` for all
`x ∈ Set.pi Set.univ S` and both payoffs are integrable under `prodMixedMeasure σ` for a
supported profile `σ`, then `|expectedPayoff u i σ - expectedPayoff uHat i σ| ≤ δ`. -/
theorem abs_expectedPayoff_sub_le {S : ∀ j, Set (X j)} {u uHat : ι → (∀ j, X j) → ℝ}
    {i : ι} {δ : ℝ} (happrox : ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j))
    (hu : Integrable (u i) (prodMixedMeasure σ))
    (huHat : Integrable (uHat i) (prodMixedMeasure σ)) :
    |expectedPayoff u i σ - expectedPayoff uHat i σ| ≤ δ := by
  rw [expectedPayoff_def, expectedPayoff_def, ← integral_sub hu huHat]
  refine (abs_integral_le_integral_abs).trans ?_
  have h_ae : ∀ᵐ x ∂prodMixedMeasure σ, |u i x - uHat i x| ≤ δ := by
    filter_upwards [ae_mem_pi_prodMixedMeasure hσ] with x hx
    exact happrox x hx
  have hle : ∫ x, |u i x - uHat i x| ∂prodMixedMeasure σ ≤ ∫ _ : ∀ j, X j, δ ∂prodMixedMeasure σ :=
    integral_mono_ae (hu.sub huHat).abs (integrable_const δ) h_ae
  simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] using hle

/-- Uniform payoff approximation bound on `expectedPayoff` from strong measurability and
boundedness of `uHat i` on `Set.pi Set.univ S`. -/
theorem abs_expectedPayoff_sub_le_of_stronglyMeasurable {S : ∀ j, Set (X j)}
    {u uHat : ι → (∀ j, X j) → ℝ} {i : ι} {δ : ℝ}
    (happrox : ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    (hu_meas : StronglyMeasurable (u i)) (huHat_meas : StronglyMeasurable (uHat i))
    {C : ℝ} (hbdd : ∀ x ∈ Set.pi Set.univ S, |uHat i x| ≤ C)
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (S j)) :
    |expectedPayoff u i σ - expectedPayoff uHat i σ| ≤ δ := by
  have hbdd_u : ∀ x ∈ Set.pi Set.univ S, |u i x| ≤ C + δ := by
    intro x hx
    have h1 := happrox x hx
    have h2 := hbdd x hx
    have htri : |u i x| ≤ |u i x - uHat i x| + |uHat i x| := by
      simpa only [sub_add_cancel] using abs_add_le (u i x - uHat i x) (uHat i x)
    linarith
  exact abs_expectedPayoff_sub_le happrox hσ
    (integrable_of_stronglyMeasurable_boundedOn_pi hu_meas hbdd_u hσ)
    (integrable_of_stronglyMeasurable_boundedOn_pi huHat_meas hbdd hσ)

/-- Uniform payoff-approximation stability for mixed `ε`-Nash equilibria under explicit
integrability of unilateral deviations. -/
theorem isMixedEpsNashEquilibriumOn_of_approx_of_integrable [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ δM : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (happrox : ∀ i, ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    (hu : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (u i) (prodMixedMeasure (Function.update σ i τ)))
    (huHat : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (uHat i) (prodMixedMeasure (Function.update σ i τ)))
    (heq : IsMixedEpsNashEquilibriumOn S uHat δM σ) :
    IsMixedEpsNashEquilibriumOn S u (2 * δ + δM) σ := by
  rw [isMixedEpsNashEquilibriumOn_iff]
  refine ⟨heq.mem, fun i τ hτ ↦ ?_⟩
  have hσ_upd : ∀ j, Function.update σ i τ j ∈ ProbabilityMeasure.SupportedOn (S j) := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hτ
    · simpa only [Function.update_of_ne hji] using heq.mem j
  have hdev : |expectedPayoff u i (Function.update σ i τ) -
      expectedPayoff uHat i (Function.update σ i τ)| ≤ δ :=
    abs_expectedPayoff_sub_le (happrox i) hσ_upd (hu i τ hτ) (huHat i τ hτ)
  have hbase : |expectedPayoff u i σ - expectedPayoff uHat i σ| ≤ δ := by
    have hσ_i : Function.update σ i (σ i) = σ := Function.update_eq_self i σ
    exact abs_expectedPayoff_sub_le (happrox i) heq.mem
      (hσ_i ▸ hu i (σ i) (heq.mem i)) (hσ_i ▸ huHat i (σ i) (heq.mem i))
  have h1 : expectedPayoff u i (Function.update σ i τ) -
      expectedPayoff uHat i (Function.update σ i τ) ≤ δ := (abs_le.mp hdev).2
  have h2 : expectedPayoff uHat i σ - expectedPayoff u i σ ≤ δ := by
    linarith [(abs_le.mp hbase).1]
  have h3 := heq.le hτ
  linarith

/-- Uniform payoff-approximation stability for mixed `ε`-Nash equilibria when `u` and `uHat`
are strongly measurable and `uHat` is bounded on `Set.pi Set.univ S`. -/
theorem isMixedEpsNashEquilibriumOn_of_approx [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ δM : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (happrox : ∀ i, ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    (hu_meas : ∀ i, StronglyMeasurable (u i))
    (huHat_meas : ∀ i, StronglyMeasurable (uHat i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ S, |uHat i x| ≤ C)
    (heq : IsMixedEpsNashEquilibriumOn S uHat δM σ) :
    IsMixedEpsNashEquilibriumOn S u (2 * δ + δM) σ := by
  have hbdd_u : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ S, |u i x| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := hbdd i
    refine ⟨C + δ, fun x hx ↦ ?_⟩
    have h1 := happrox i x hx
    have h2 := hC x hx
    have htri : |u i x| ≤ |u i x - uHat i x| + |uHat i x| := by
      simpa only [sub_add_cancel] using abs_add_le (u i x - uHat i x) (uHat i x)
    linarith
  refine isMixedEpsNashEquilibriumOn_of_approx_of_integrable happrox ?_ ?_ heq
  · intro i τ hτ
    obtain ⟨C, hC⟩ := hbdd_u i
    refine integrable_of_stronglyMeasurable_boundedOn_pi (hu_meas i) hC fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hτ
    · simpa only [Function.update_of_ne hji] using heq.mem j
  · intro i τ hτ
    obtain ⟨C, hC⟩ := hbdd i
    refine integrable_of_stronglyMeasurable_boundedOn_pi (huHat_meas i) hC fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hτ
    · simpa only [Function.update_of_ne hji] using heq.mem j

/-- Uniform payoff-approximation stability for exact mixed Nash equilibria under explicit
integrability: an exact mixed Nash equilibrium of `uHat` is a `(2 * δ)`-mixed Nash equilibrium
of `u`. -/
theorem isMixedNashEquilibriumOn_approx_of_integrable [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (happrox : ∀ i, ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    (hu : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (u i) (prodMixedMeasure (Function.update σ i τ)))
    (huHat : ∀ i, ∀ τ ∈ ProbabilityMeasure.SupportedOn (S i),
      Integrable (uHat i) (prodMixedMeasure (Function.update σ i τ)))
    (heq : IsMixedNashEquilibriumOn S uHat σ) :
    IsMixedEpsNashEquilibriumOn S u (2 * δ) σ := by
  simpa only [add_zero] using
    isMixedEpsNashEquilibriumOn_of_approx_of_integrable happrox hu huHat
      (isMixedEpsNashEquilibriumOn_zero_iff.mpr heq)

/-- Uniform payoff-approximation stability for exact mixed Nash equilibria when `u` and `uHat`
are strongly measurable and `uHat` is bounded on `Set.pi Set.univ S`. -/
theorem isMixedNashEquilibriumOn_approx [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ : ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)}
    (happrox : ∀ i, ∀ x ∈ Set.pi Set.univ S, |u i x - uHat i x| ≤ δ)
    (hu_meas : ∀ i, StronglyMeasurable (u i))
    (huHat_meas : ∀ i, StronglyMeasurable (uHat i))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ S, |uHat i x| ≤ C)
    (heq : IsMixedNashEquilibriumOn S uHat σ) :
    IsMixedEpsNashEquilibriumOn S u (2 * δ) σ := by
  simpa only [add_zero] using
    isMixedEpsNashEquilibriumOn_of_approx happrox hu_meas huHat_meas hbdd
      (isMixedEpsNashEquilibriumOn_zero_iff.mpr heq)

end UniformApproximationStability

section PureApproximationStability

variable {ι : Type*} {X : ι → Type*}

/-- Pure-strategy uniform payoff-approximation stability for `IsEpsNashEquilibriumOn`. -/
theorem isEpsNashEquilibriumOn_of_approx [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ δM : ℝ} {x : ∀ j, X j}
    (happrox : ∀ i, ∀ z ∈ Set.pi Set.univ S, |u i z - uHat i z| ≤ δ)
    (heq : IsEpsNashEquilibriumOn S uHat δM x) :
    IsEpsNashEquilibriumOn S u (2 * δ + δM) x := by
  rw [isEpsNashEquilibriumOn_iff] at heq ⊢
  refine ⟨heq.1, fun i y hy ↦ ?_⟩
  have hx_mem : x ∈ Set.pi Set.univ S := fun j _ ↦ heq.1 j
  have hupd_mem : Function.update x i y ∈ Set.pi Set.univ S := by
    intro j _
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hy
    · simpa only [Function.update_of_ne hji] using heq.1 j
  have h1 : u i (Function.update x i y) - uHat i (Function.update x i y) ≤ δ :=
    (abs_le.mp (happrox i _ hupd_mem)).2
  have h2 : uHat i x - u i x ≤ δ := by
    linarith [(abs_le.mp (happrox i _ hx_mem)).1]
  have h3 := heq.2 i y hy
  linarith

/-- Pure-strategy uniform payoff-approximation stability for exact `IsNashEquilibriumOn`. -/
theorem isEpsNashEquilibriumOn_of_approx_nash [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u uHat : ι → (∀ j, X j) → ℝ} {δ : ℝ} {x : ∀ j, X j}
    (happrox : ∀ i, ∀ z ∈ Set.pi Set.univ S, |u i z - uHat i z| ≤ δ)
    (heq : IsNashEquilibriumOn S uHat x) :
    IsEpsNashEquilibriumOn S u (2 * δ) x := by
  simpa only [add_zero] using
    isEpsNashEquilibriumOn_of_approx happrox (isEpsNashEquilibriumOn_zero_iff.mpr heq)

end PureApproximationStability

section ConcreteWitnesses

/-- Compact uncountable strategy intervals `S 0 = [0, 1]` and `S 1 = [0, 1]` for a two-player
continuous game. -/
def unitIntervalStrategies : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1

/-- Continuous payoff profile on `Fin 2 → ℝ` given by `u i x = x 0 - 1 / 2`, centered on `[0, 1]`
so that `0` approximates `u` uniformly with error `1 / 2` on `[0, 1]^2`. -/
noncomputable def intervalCenterPayoff : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ x 0 - 1 / 2

/-- Zero approximating payoff profile on `Fin 2 → ℝ`. -/
def zeroPayoff : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0

/-- Genuine mixed (non-Dirac) probability measure `(1/2) δ_0 + (1/2) δ_1` supported on `[0, 1]`. -/
noncomputable def halfDirac01 : ProbabilityMeasure ℝ :=
  ⟨(2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ),
    ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      exact ENNReal.inv_two_add_inv_two⟩⟩

/-- `halfDirac01` is genuinely mixed (not equal to any Dirac point mass). -/
theorem halfDirac01_ne_diracProba (x : ℝ) : halfDirac01 ≠ diracProba x := by
  intro h
  have h0 : (halfDirac01 : Measure ℝ) {0} = (diracProba x : Measure ℝ) {0} := by rw [h]
  have h1 : (halfDirac01 : Measure ℝ) {1} = (diracProba x : Measure ℝ) {1} := by rw [h]
  by_cases hx0 : x = 0
  · subst hx0
    have h1' : (halfDirac01 : Measure ℝ) {1} = 0 := by
      simpa [diracProba_toMeasure_apply] using h1
    have h1'' : (halfDirac01 : Measure ℝ) {1} = (2⁻¹ : ENNReal) := by
      simp [halfDirac01]
    rw [h1''] at h1'
    norm_num at h1'
  · have h0' : (halfDirac01 : Measure ℝ) {0} = 0 := by
      simpa [diracProba_toMeasure_apply, hx0] using h0
    have h0'' : (halfDirac01 : Measure ℝ) {0} = (2⁻¹ : ENNReal) := by
      simp [halfDirac01]
    rw [h0''] at h0'
    norm_num at h0'

private lemma halfDirac01_mem_supportedOn :
    halfDirac01 ∈ ProbabilityMeasure.SupportedOn (Set.Icc (0 : ℝ) 1) := by
  rw [ProbabilityMeasure.mem_supportedOn_iff]
  dsimp [halfDirac01]
  simp

private lemma stronglyMeasurable_intervalCenterPayoff (i : Fin 2) :
    StronglyMeasurable (intervalCenterPayoff i) :=
  ((continuous_apply 0).sub continuous_const).measurable.stronglyMeasurable

private lemma boundedOn_intervalCenterPayoff (i : Fin 2) :
    ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ unitIntervalStrategies, |intervalCenterPayoff i x| ≤ C := by
  refine ⟨1 / 2, fun x hx ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 trivial
  rw [intervalCenterPayoff, abs_le]
  exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩

private lemma expectedPayoff_intervalCenterPayoff_update (i : Fin 2)
    (σ : Fin 2 → ProbabilityMeasure ℝ)
    (hσ : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (unitIntervalStrategies j)) :
    expectedPayoff intervalCenterPayoff i σ ≤ 1 / 2 := by
  have hint : Integrable (intervalCenterPayoff i) (prodMixedMeasure σ) :=
    integrable_of_stronglyMeasurable_boundedOn_pi
      (stronglyMeasurable_intervalCenterPayoff i) (boundedOn_intervalCenterPayoff i).choose_spec hσ
  rw [expectedPayoff_def]
  have h_ae : ∀ᵐ x ∂prodMixedMeasure σ, intervalCenterPayoff i x ≤ 1 / 2 := by
    filter_upwards [ae_mem_pi_prodMixedMeasure hσ] with x hx
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 trivial
    rw [intervalCenterPayoff]
    linarith [hx0.2]
  have hle : ∫ x, intervalCenterPayoff i x ∂prodMixedMeasure σ ≤
      ∫ _ : Fin 2 → ℝ, (1 / 2 : ℝ) ∂prodMixedMeasure σ :=
    integral_mono_ae hint (integrable_const _) h_ae
  simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] using hle

/-- Exact mixed Nash equilibrium `(diracProba 1, diracProba 1)` for `intervalCenterPayoff` on
`unitIntervalStrategies`. -/
theorem isMixedNashEquilibriumOn_intervalCenterPayoff :
    IsMixedNashEquilibriumOn unitIntervalStrategies intervalCenterPayoff
      (fun _ ↦ diracProba 1) := by
  rw [isMixedNashEquilibriumOn_iff_pure stronglyMeasurable_intervalCenterPayoff
    boundedOn_intervalCenterPayoff]
  refine ⟨fun _ ↦ ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro i y hy
  have hupd : Function.update (fun _ : Fin 2 ↦ diracProba (1 : ℝ)) i (diracProba y) =
      fun j ↦ diracProba (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) i y j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, expectedPayoff_diracProba, expectedPayoff_diracProba]
  fin_cases i
  · simp [intervalCenterPayoff, hy.2]
  · simp [intervalCenterPayoff]

/-- Genuinely mixed (non-Dirac) exact Nash equilibrium `(diracProba 1, halfDirac01)` for
`intervalCenterPayoff` on `unitIntervalStrategies`. -/
theorem isMixedNashEquilibriumOn_intervalCenterPayoff_mixed :
    IsMixedNashEquilibriumOn unitIntervalStrategies intervalCenterPayoff
      (fun j ↦ if j = 0 then diracProba 1 else halfDirac01) := by
  let σ : Fin 2 → ProbabilityMeasure ℝ := fun j ↦ if j = 0 then diracProba 1 else halfDirac01
  have hσ_mem : ∀ j, σ j ∈ ProbabilityMeasure.SupportedOn (unitIntervalStrategies j) := by
    intro j
    fin_cases j
    · simp [σ, unitIntervalStrategies]
    · simpa [σ, unitIntervalStrategies] using halfDirac01_mem_supportedOn
  rw [isMixedNashEquilibriumOn_iff]
  refine ⟨hσ_mem, fun i τ hτ ↦ ?_⟩
  have hupd_mem : ∀ j,
      Function.update σ i τ j ∈ ProbabilityMeasure.SupportedOn (unitIntervalStrategies j) := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hτ
    · simpa [hji] using hσ_mem j
  have h_le : expectedPayoff intervalCenterPayoff i (Function.update σ i τ) ≤ 1 / 2 :=
    expectedPayoff_intervalCenterPayoff_update i (Function.update σ i τ) hupd_mem
  have hσ0_ae : ∀ᵐ x ∂prodMixedMeasure σ, x 0 = 1 := by
    have hmem0 : σ 0 ∈ ProbabilityMeasure.SupportedOn ({1} : Set ℝ) := by
      simp [σ]
    have hcompl : (Function.eval 0 ⁻¹' ({1} : Set ℝ)ᶜ) = {x : Fin 2 → ℝ | ¬ x 0 = 1} := by
      ext x; simp
    rw [ae_iff, ← hcompl, prodMixedMeasure_def]
    exact Measure.pi_eval_preimage_null (fun j ↦ (σ j : Measure ℝ))
      (ProbabilityMeasure.mem_supportedOn_iff.mp hmem0)
  have h_eq : expectedPayoff intervalCenterPayoff i σ = 1 / 2 := by
    rw [expectedPayoff_def]
    have h_ae_val : ∀ᵐ x ∂prodMixedMeasure σ, intervalCenterPayoff i x = 1 / 2 := by
      filter_upwards [hσ0_ae] with x hx0
      rw [intervalCenterPayoff, hx0]
      norm_num
    rw [integral_congr_ae h_ae_val]
    simp
  rw [← prodMixedMeasure_def, ← expectedPayoff_def, ← prodMixedMeasure_def, ← expectedPayoff_def]
  linarith

/-- Sharpness and non-equilibrium witness: `fun _ ↦ diracProba 0` is NOT a mixed
`ε`-Nash equilibrium of `intervalCenterPayoff` for any `ε < 1`. -/
theorem not_isMixedEpsNashEquilibriumOn_intervalCenterPayoff_zero {ε : ℝ} (hε : ε < 1) :
    ¬ IsMixedEpsNashEquilibriumOn unitIntervalStrategies intervalCenterPayoff ε
      (fun _ ↦ diracProba 0) := by
  intro h
  have hle := h.le_diracProba (i := (0 : Fin 2)) (y := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  have hupd : Function.update (fun _ : Fin 2 ↦ diracProba (0 : ℝ)) 0 (diracProba 1) =
      fun j ↦ diracProba (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 1 j) := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  rw [hupd, expectedPayoff_diracProba, expectedPayoff_diracProba] at hle
  simp only [intervalCenterPayoff, Function.update_self] at hle
  linarith

/-- The zero profile `fun _ ↦ diracProba 0` is an exact mixed Nash equilibrium of `zeroPayoff`
on `unitIntervalStrategies`. -/
theorem isMixedNashEquilibriumOn_zeroPayoff :
    IsMixedNashEquilibriumOn unitIntervalStrategies zeroPayoff (fun _ ↦ diracProba 0) := by
  rw [isMixedNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr ⟨le_rfl, zero_le_one⟩,
    fun i τ _ ↦ ?_⟩
  simp [zeroPayoff]

/-- Uniform approximation error bound `|intervalCenterPayoff i x - zeroPayoff i x| ≤ 1 / 2`
on `Set.pi Set.univ unitIntervalStrategies`. -/
theorem abs_intervalCenterPayoff_sub_zeroPayoff_le (i : Fin 2)
    {x : Fin 2 → ℝ} (hx : x ∈ Set.pi Set.univ unitIntervalStrategies) :
    |intervalCenterPayoff i x - zeroPayoff i x| ≤ 1 / 2 := by
  have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 trivial
  rw [intervalCenterPayoff, zeroPayoff, sub_zero, abs_le]
  exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩

/-- By `isMixedNashEquilibriumOn_approx` with `δ = 1 / 2`, the exact mixed Nash equilibrium
`fun _ ↦ diracProba 0` of `zeroPayoff` is a `(2 * (1 / 2)) = 1`-mixed Nash equilibrium of
`intervalCenterPayoff` (which is sharp by
`not_isMixedEpsNashEquilibriumOn_intervalCenterPayoff_zero`). -/
theorem isMixedEpsNashEquilibriumOn_intervalCenterPayoff_approx :
    IsMixedEpsNashEquilibriumOn unitIntervalStrategies intervalCenterPayoff (2 * (1 / 2 : ℝ))
      (fun _ ↦ diracProba 0) :=
  isMixedNashEquilibriumOn_approx
    (fun i _ hx ↦ abs_intervalCenterPayoff_sub_zeroPayoff_le i hx)
    stronglyMeasurable_intervalCenterPayoff
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp [zeroPayoff]⟩)
    isMixedNashEquilibriumOn_zeroPayoff

end ConcreteWitnesses

end GameTheory
