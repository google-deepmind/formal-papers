/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Rockafellar–Wets Interchangeability, Carathéodory Minimizer Selection, and Disintegration

This module develops the Carathéodory measurable-selection and variational interchangeability
theory for parameterized stochastic optimization and statistical decision problems under standard
Lean axioms:

1. **Carathéodory measurability and the Rockafellar–Wets interchangeability principle**
   (Theorem 14.60 of Rockafellar–Wets): if `F : 𝒳 → 𝒜 → ℝ` is measurable in `x` on `𝒜₀` and
   continuous on `𝒜₀` in `a` (with `𝒜` second countable and open sets measurable), then
   `x ↦ F x (m x)` is measurable for every measurable selector `m : 𝒳 → 𝒜` valued in `𝒜₀`. Under
   integrability (or uniform boundedness on a finite measure space), a measurable selector
   `mStar : 𝒳 → 𝒜` minimizes `∫ ω, F (X ω) (m (X ω)) ∂P` over measurable selectors into `𝒜₀` if
   and only if `mStar (X ω)` minimizes `F (X ω)` on `𝒜₀` for `P`-almost every `ω`.
2. **Carathéodory measurable minimizer selection and optimal value equality**: when `𝒜₀` is a
   nonempty compact subset of a second-countable metric Borel space, the pointwise minimum value
   `x ↦ sInf ((F x) '' 𝒜₀)` is measurable, a measurable pointwise minimizer `mStar` exists via
   the Kuratowski–Ryll-Nardzewski selection theorem (`TauCeti.exists_measurable_forall_mem`), and
   for uniformly bounded Carathéodory integrands on a finite measure space the infimum of expected
   values over measurable selectors equals `∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P`.
3. **Conditional-expectation disintegration interchangeability**: for a bounded jointly strongly
   measurable loss `ℓ : 𝒴 → 𝒜 → ℝ` continuous on `𝒜₀` in the action variable and random variables
   `(X, Y)` with `𝒴` standard Borel and nonempty, `ProbabilityTheory.condDistrib Y X P` reduces
   expected-loss minimization over measurable decision rules `m : 𝒳 → 𝒜` to almost-everywhere
   pointwise minimization of the conditional risk `a ↦ ∫ y, ℓ y a ∂(condDistrib Y X P (X ω))`,
   with measurable Bayes-optimal attainment when `𝒜₀` is nonempty and compact.
4. **Positive and sharpness witnesses**: concrete `Fin 2` active optimization and
   `condDistrib` witnesses together with a cocountable-$\sigma$-algebra sharpness witness showing
   that dropping continuity in the action variable breaks interchangeability, measurable minimizer
   selection, and the optimal-value equality simultaneously.

## Main results

- `MeasureTheory.measurable_comp_of_continuousOn`,
  `MeasureTheory.measurable_comp_of_continuous`:
  measurability of Carathéodory compositions `x ↦ F x (m x)`.
- `MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn`,
  `MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn_univ`,
  `MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn_of_bounded`,
  `MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn_of_bounded_univ`:
  Rockafellar–Wets interchangeability principle on `𝒜₀` and `Set.univ`.
- `MeasureTheory.measurable_sInf_of_isCompact`,
  `MeasureTheory.exists_measurable_isMinOn_of_isCompact`,
  `MeasureTheory.exists_measurable_isMinOn_of_compactSpace`,
  `MeasureTheory.sInf_measurable_integral_eq_integral_sInf`,
  `MeasureTheory.sInf_measurable_integral_eq_integral_sInf_univ`:
  Carathéodory measurable minimizer selection and expected-value / pointwise-infimum equality.
- `MeasureTheory.integral_loss_eq_integral_condDistrib`,
  `MeasureTheory.continuousOn_integral_condDistrib`,
  `MeasureTheory.forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib`,
  `MeasureTheory.forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib_univ`,
  `MeasureTheory.exists_measurable_isMinOn_condDistrib_of_isCompact`,
  `MeasureTheory.sInf_measurable_integral_loss_eq_integral_sInf_condDistrib`:
  disintegration identity and conditional-risk interchangeability via
  `ProbabilityTheory.condDistrib`.
- `MeasureTheory.witness_interchangeability_fin2`,
  `MeasureTheory.witness_condDistrib_interchangeability_fin2`,
  `MeasureTheory.witness_interchangeability_discontinuous_sharpness`:
  `Fin 2` positive witnesses and discontinuous sharpness counterexample.

## References

- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften **317**, Springer-Verlag, Berlin–Heidelberg, 1998, Theorem 14.60,
  DOI `10.1007/978-3-642-02431-3`.
- Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  DOI `10.1007/978-3-030-61871-1`, ISBN `978-3-030-61870-4`.
* Yves Rychener, Daniel Kuhn, Tobias Sutter, *End-to-End Learning for Stochastic Optimization: A
  Bayesian Perspective*, arXiv:2306.04174 (2023) (source licensed under CC BY 4.0).

## Tags

interchangeability, Carathéodory integrand, measurable selection, Rockafellar-Wets, condDistrib
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Part 1: Carathéodory measurability and Rockafellar–Wets interchangeability -/

section RockafellarWets

variable {Ω 𝒳 𝒜 : Type*}

private lemma exists_isOpen_lt_of_continuousOn {𝒜 : Type*} [TopologicalSpace 𝒜]
    {𝒜₀ : Set 𝒜} {f : 𝒜 → ℝ} (hcont : ContinuousOn f 𝒜₀) {a : 𝒜} (ha : a ∈ 𝒜₀) {r : ℝ}
    (hlt : f a < r) :
    ∃ W : Set 𝒜, IsOpen W ∧ a ∈ W ∧ ∀ b ∈ W ∩ 𝒜₀, f b < r := by
  have hmem : {b : 𝒜 | f b < r} ∈ 𝓝[𝒜₀] a := (hcont a ha).eventually (Iio_mem_nhds hlt)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
  obtain ⟨W, hWV, hW_open, haW⟩ := mem_nhds_iff.1 hV_nhds
  exact ⟨W, hW_open, haW, fun b ⟨hbW, hb𝒜⟩ ↦ hV_sub ⟨hWV hbW, hb𝒜⟩⟩

/-- If `F : 𝒳 → 𝒜 → ℝ` is measurable in `x` for each `a ∈ 𝒜₀` and continuous on `𝒜₀` in `a`
for each `x`, and `m : 𝒳 → 𝒜` is measurable with values in `𝒜₀`, then `x ↦ F x (m x)` is
measurable. -/
theorem measurable_comp_of_continuousOn [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {𝒜₀ : Set 𝒜} {F : 𝒳 → 𝒜 → ℝ}
    (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀)
    {m : 𝒳 → 𝒜} (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    Measurable (fun x ↦ F x (m x)) := by
  refine measurable_of_Iio fun r ↦ ?_
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis 𝒜
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset 𝒜₀
  have hset : (fun x ↦ F x (m x)) ⁻¹' Iio r =
      ⋃ (q : ℚ) (_ : (q : ℝ) < r),
        ⋃ U ∈ ℬ, (m ⁻¹' U) ∩ ⋂ d ∈ D, {x : 𝒳 | d ∈ U → F x d ≤ (q : ℝ)} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hx
      obtain ⟨W, hW_open, hmW, hW_lt⟩ :=
        exists_isOpen_lt_of_continuousOn (hF_cont x) (hm_mem x) hq₁
      obtain ⟨U, hUℬ, hmU, hUW⟩ := hℬ_basis.isOpen_iff.1 hW_open (m x) hmW
      exact ⟨q, hq₂, U, hUℬ, hmU, fun d hd hdU ↦ (hW_lt d ⟨hUW hdU, hD_sub hd⟩).le⟩
    · rintro ⟨q, hqr, U, hUℬ, hmU, hU_le⟩
      refine lt_of_le_of_lt ?_ hqr
      by_contra! hlt
      obtain ⟨W, hW_open, hmW, hW_gt⟩ :=
        exists_isOpen_lt_of_continuousOn (hF_cont x).neg (hm_mem x) (neg_lt_neg hlt)
      have hWU_open : IsOpen (W ∩ U) := hW_open.inter (hℬ_basis.isOpen hUℬ)
      obtain ⟨d, ⟨hdW, hdU⟩, hdD⟩ :=
        mem_closure_iff.1 (hD_dense (hm_mem x)) (W ∩ U) hWU_open ⟨hmW, hmU⟩
      have hq_lt : (q : ℝ) < F x d := neg_lt_neg_iff.1 (hW_gt d ⟨hdW, hD_sub hdD⟩)
      exact absurd (hU_le d hdD hdU) (not_le.2 hq_lt)
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biUnion hℬ_cnt fun U hU ↦
      (hm_meas (hℬ_basis.isOpen hU).measurableSet).inter ?_
  refine MeasurableSet.biInter hD_cnt fun d hd ↦ ?_
  by_cases hdU : d ∈ U
  · simp only [hdU, true_implies]
    exact (hF_meas d (hD_sub hd)) measurableSet_Iic
  · simp [hdU]

private lemma integrable_comp_of_bounded [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {𝒜₀ : Set 𝒜} {F : 𝒳 → 𝒜 → ℝ}
    (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀)
    {B : ℝ} (hF_bound : ∀ x, ∀ a ∈ 𝒜₀, |F x a| ≤ B)
    {m : 𝒳 → 𝒜} (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    Integrable (fun ω ↦ F (X ω) (m (X ω))) P :=
  Integrable.of_bound
    ((measurable_comp_of_continuousOn hF_meas hF_cont hm_meas hm_mem).comp hX).aestronglyMeasurable
    B (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hF_bound (X ω) (m (X ω)) (hm_mem (X ω)))

/-- If `F : 𝒳 → 𝒜 → ℝ` is measurable in `x` for each `a : 𝒜` and continuous in `a` for each `x`,
and `m : 𝒳 → 𝒜` is measurable, then `x ↦ F x (m x)` is measurable. -/
theorem measurable_comp_of_continuous [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x)) {m : 𝒳 → 𝒜} (hm_meas : Measurable m) :
    Measurable (fun x ↦ F x (m x)) :=
  measurable_comp_of_continuousOn (fun a _ ↦ hF_meas a) (fun x ↦ (hF_cont x).continuousOn)
    hm_meas fun _ ↦ mem_univ _

/-- **Rockafellar–Wets interchangeability principle** on a domain `𝒜₀`: for a Carathéodory
integrand `F : 𝒳 → 𝒜 → ℝ` and a measurable selector `mStar : 𝒳 → 𝒜` valued in `𝒜₀` such that
`ω ↦ F (X ω) (mStar (X ω))` and every constant-action evaluation `ω ↦ F (X ω) a` (`a ∈ 𝒜₀`) are
`P`-integrable, `mStar` minimizes `∫ ω, F (X ω) (m (X ω)) ∂P` over all measurable selectors
`m : 𝒳 → 𝒜` into `𝒜₀` with integrable evaluation if and only if `mStar (X ω)` minimizes `F (X ω)`
on `𝒜₀` for `P`-almost every `ω`. -/
theorem forall_measurable_integral_le_iff_ae_isMinOn [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {𝒜₀ : Set 𝒜} {F : 𝒳 → 𝒜 → ℝ}
    (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀)
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀)
    (hmStar_int : Integrable (fun ω ↦ F (X ω) (mStar (X ω))) P)
    (hF_int : ∀ a ∈ 𝒜₀, Integrable (fun ω ↦ F (X ω) a) P) :
    (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        Integrable (fun ω ↦ F (X ω) (m (X ω))) P →
        ∫ ω, F (X ω) (mStar (X ω)) ∂P ≤ ∫ ω, F (X ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P, IsMinOn (F (X ω)) 𝒜₀ (mStar (X ω)) := by
  constructor
  · intro hopt
    classical
    obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset 𝒜₀
    have hmStar_comp : Measurable (fun x ↦ F x (mStar x)) :=
      measurable_comp_of_continuousOn hF_meas hF_cont hmStar_meas hmStar_mem
    have hae_dense : ∀ᵐ ω ∂P, ∀ d ∈ D, F (X ω) (mStar (X ω)) ≤ F (X ω) d := by
      refine (ae_ball_iff hD_cnt).2 fun d hd ↦ ?_
      let m_d : 𝒳 → 𝒜 := fun x ↦ if F x d < F x (mStar x) then d else mStar x
      have hS_meas : MeasurableSet {x : 𝒳 | F x d < F x (mStar x)} :=
        measurableSet_lt (hF_meas d (hD_sub hd)) hmStar_comp
      have hm_d_meas : Measurable m_d := by
        change Measurable ({x : 𝒳 | F x d < F x (mStar x)}.piecewise (fun _ ↦ d) mStar)
        exact Measurable.piecewise hS_meas measurable_const hmStar_meas
      have hm_d_mem : ∀ x, m_d x ∈ 𝒜₀ := fun x ↦ by
        dsimp [m_d]
        split_ifs
        · exact hD_sub hd
        · exact hmStar_mem x
      have hmin_eq : (fun ω ↦ F (X ω) (m_d (X ω))) =
          fun ω ↦ min (F (X ω) d) (F (X ω) (mStar (X ω))) := by
        ext ω
        dsimp [m_d]
        split_ifs with hlt
        · exact (min_eq_left hlt.le).symm
        · exact (min_eq_right (not_lt.1 hlt)).symm
      have hm_d_int : Integrable (fun ω ↦ F (X ω) (m_d (X ω))) P := by
        rw [hmin_eq]
        exact (hF_int d (hD_sub hd)).inf hmStar_int
      have hle_int := hopt m_d hm_d_meas hm_d_mem hm_d_int
      have hdiff_nonneg : 0 ≤ᵐ[P] fun ω ↦ F (X ω) (mStar (X ω)) - F (X ω) (m_d (X ω)) :=
        ae_of_all _ fun ω ↦ by
          dsimp only
          rw [congr_fun hmin_eq ω]
          exact sub_nonneg.2 (min_le_right _ _)
      have hdiff_int : Integrable (fun ω ↦ F (X ω) (mStar (X ω)) - F (X ω) (m_d (X ω))) P :=
        hmStar_int.sub hm_d_int
      have hdiff_zero : ∫ ω, F (X ω) (mStar (X ω)) - F (X ω) (m_d (X ω)) ∂P = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae hdiff_nonneg)
        rw [integral_sub hmStar_int hm_d_int]
        linarith
      have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).1 hdiff_zero
      filter_upwards [h_ae_zero] with ω hω
      have h_eq : F (X ω) (mStar (X ω)) = min (F (X ω) d) (F (X ω) (mStar (X ω))) := by
        rw [← congr_fun hmin_eq ω]
        exact sub_eq_zero.1 hω
      calc
        F (X ω) (mStar (X ω)) = min (F (X ω) d) (F (X ω) (mStar (X ω))) := h_eq
        _ ≤ F (X ω) d := min_le_left _ _
    filter_upwards [hae_dense] with ω hω
    intro a ha
    by_contra! hlt
    obtain ⟨W, hW_open, haW, hW_lt⟩ :=
      exists_isOpen_lt_of_continuousOn (hF_cont (X ω)) ha (not_le.1 hlt)
    obtain ⟨d, hdW, hdD⟩ := mem_closure_iff.1 (hD_dense ha) W hW_open haW
    exact absurd (hω d hdD) (not_le.2 (hW_lt d ⟨hdW, hD_sub hdD⟩))
  · intro hae m _ hm_mem hm_int
    refine integral_mono_ae hmStar_int hm_int ?_
    filter_upwards [hae] with ω hω
    exact hω (hm_mem (X ω))

/-- Specialization of `MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn` to
the whole action space `Set.univ`. -/
theorem forall_measurable_integral_le_iff_ae_isMinOn_univ [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {F : 𝒳 → 𝒜 → ℝ}
    (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x))
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar)
    (hmStar_int : Integrable (fun ω ↦ F (X ω) (mStar (X ω))) P)
    (hF_int : ∀ a, Integrable (fun ω ↦ F (X ω) a) P) :
    (∀ m : 𝒳 → 𝒜, Measurable m → Integrable (fun ω ↦ F (X ω) (m (X ω))) P →
        ∫ ω, F (X ω) (mStar (X ω)) ∂P ≤ ∫ ω, F (X ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P, IsMinOn (F (X ω)) Set.univ (mStar (X ω)) := by
  have h := forall_measurable_integral_le_iff_ae_isMinOn (P := P) (X := X) (𝒜₀ := Set.univ)
    (fun a _ ↦ hF_meas a) (fun x ↦ (hF_cont x).continuousOn) hmStar_meas
    (fun _ ↦ mem_univ _) hmStar_int (fun a _ ↦ hF_int a)
  simpa using h

/-- Bounded finite-measure form of the Rockafellar–Wets interchangeability principle on `𝒜₀`:
uniform boundedness `|F x a| ≤ B` on `𝒜₀` guarantees integrability for every measurable selector
`m : 𝒳 → 𝒜` valued in `𝒜₀`. -/
theorem forall_measurable_integral_le_iff_ae_isMinOn_of_bounded
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {𝒜₀ : Set 𝒜} {F : 𝒳 → 𝒜 → ℝ}
    (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀)
    {B : ℝ} (hF_bound : ∀ x, ∀ a ∈ 𝒜₀, |F x a| ≤ B)
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀) :
    (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        ∫ ω, F (X ω) (mStar (X ω)) ∂P ≤ ∫ ω, F (X ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P, IsMinOn (F (X ω)) 𝒜₀ (mStar (X ω)) := by
  have hmStar_int : Integrable (fun ω ↦ F (X ω) (mStar (X ω))) P :=
    integrable_comp_of_bounded hX hF_meas hF_cont hF_bound hmStar_meas hmStar_mem
  have hF_int : ∀ a ∈ 𝒜₀, Integrable (fun ω ↦ F (X ω) a) P := fun a ha ↦
    integrable_comp_of_bounded hX hF_meas hF_cont hF_bound measurable_const fun _ ↦ ha
  rw [← forall_measurable_integral_le_iff_ae_isMinOn hF_meas hF_cont hmStar_meas hmStar_mem
    hmStar_int hF_int]
  constructor
  · intro h m hm_meas hm_mem _
    exact h m hm_meas hm_mem
  · intro h m hm_meas hm_mem
    exact h m hm_meas hm_mem (integrable_comp_of_bounded hX hF_meas hF_cont hF_bound hm_meas hm_mem)

/-- Bounded finite-measure Rockafellar–Wets interchangeability principle on `Set.univ`. -/
theorem forall_measurable_integral_le_iff_ae_isMinOn_of_bounded_univ
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x)) {B : ℝ} (hF_bound : ∀ x a, |F x a| ≤ B)
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) :
    (∀ m : 𝒳 → 𝒜, Measurable m →
        ∫ ω, F (X ω) (mStar (X ω)) ∂P ≤ ∫ ω, F (X ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P, IsMinOn (F (X ω)) Set.univ (mStar (X ω)) := by
  have h := forall_measurable_integral_le_iff_ae_isMinOn_of_bounded (P := P) hX
    (𝒜₀ := Set.univ) (fun a _ ↦ hF_meas a) (fun x ↦ (hF_cont x).continuousOn)
    (fun x a _ ↦ hF_bound x a) hmStar_meas fun _ ↦ mem_univ _
  simpa using h

end RockafellarWets

/-! ### Part 2: Carathéodory measurable minimizer selection and optimal value equality -/

section CaratheodorySelection

variable {Ω 𝒳 𝒜 : Type*}

/-- For a Carathéodory map `F : 𝒳 → 𝒜 → ℝ` on a nonempty compact subset `𝒜₀` of a
second-countable topological space, the pointwise infimum `x ↦ sInf ((F x) '' 𝒜₀)` is
measurable. -/
theorem measurable_sInf_of_isCompact [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀) :
    Measurable (fun x ↦ sInf ((F x) '' 𝒜₀)) := by
  refine measurable_of_Iio fun r ↦ ?_
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset 𝒜₀
  have hset : (fun x ↦ sInf ((F x) '' 𝒜₀)) ⁻¹' Iio r =
      ⋃ d ∈ D, (fun x ↦ F x d) ⁻¹' Iio r := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, exists_prop]
    have hbdd : BddBelow ((F x) '' 𝒜₀) :=
      (h𝒜₀_compact.image_of_continuousOn (hF_cont x)).bddBelow
    constructor
    · intro hx
      rw [csInf_lt_iff hbdd (h𝒜₀_ne.image (F x))] at hx
      obtain ⟨y, ⟨a, ha𝒜, rfl⟩, hya⟩ := hx
      obtain ⟨W, hW_open, haW, hW_lt⟩ := exists_isOpen_lt_of_continuousOn (hF_cont x) ha𝒜 hya
      obtain ⟨d, hdW, hdD⟩ := mem_closure_iff.1 (hD_dense ha𝒜) W hW_open haW
      exact ⟨d, hdD, hW_lt d ⟨hdW, hD_sub hdD⟩⟩
    · rintro ⟨d, hdD, hdr⟩
      exact lt_of_le_of_lt (csInf_le hbdd ⟨d, hD_sub hdD, rfl⟩) hdr
  rw [hset]
  exact MeasurableSet.biUnion hD_cnt fun d hd ↦ (hF_meas d (hD_sub hd)) measurableSet_Iio

/-- **Carathéodory measurable minimizer selection**: if `𝒜₀` is a nonempty compact subset of a
second-countable metric Borel space and `F : 𝒳 → 𝒜 → ℝ` is measurable in `x` on `𝒜₀` and
continuous on `𝒜₀` in `a`, then there exists a measurable selector `mStar : 𝒳 → 𝒜` valued in
`𝒜₀` that minimizes `F x` on `𝒜₀` at every `x`. -/
theorem exists_measurable_isMinOn_of_isCompact [MeasurableSpace 𝒳]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀) :
    ∃ mStar : 𝒳 → 𝒜, Measurable mStar ∧ (∀ x, mStar x ∈ 𝒜₀) ∧
      ∀ x, IsMinOn (F x) 𝒜₀ (mStar x) := by
  have : CompactSpace ↥𝒜₀ := isCompact_iff_compactSpace.1 h𝒜₀_compact
  have : CompleteSpace ↥𝒜₀ := complete_of_compact
  let M : 𝒳 → Set ↥𝒜₀ := fun x ↦ {a : ↥𝒜₀ | IsMinOn (F x) 𝒜₀ (a : 𝒜)}
  have hM_closed : ∀ x, IsClosed (M x) := fun x ↦ by
    have h_eq : M x = ⋂ b : ↥𝒜₀, {a : ↥𝒜₀ | F x a ≤ F x b} := by
      ext a
      simp [M, IsMinOn, IsMinFilter]
    rw [h_eq]
    refine isClosed_iInter fun b ↦ ?_
    have hcont : Continuous (fun a : ↥𝒜₀ ↦ F x a) := (hF_cont x).comp_continuous
      continuous_subtypeVal fun a ↦ a.property
    exact isClosed_le hcont continuous_const
  have hM_ne : ∀ x, (M x).Nonempty := fun x ↦ by
    obtain ⟨a, ha𝒜, hmin⟩ := h𝒜₀_compact.exists_isMinOn h𝒜₀_ne (hF_cont x)
    exact ⟨⟨a, ha𝒜⟩, hmin⟩
  have hv₀_meas : Measurable (fun x ↦ sInf ((F x) '' 𝒜₀)) :=
    measurable_sInf_of_isCompact h𝒜₀_ne h𝒜₀_compact hF_meas hF_cont
  have hM_closed_hit : ∀ K : Set ↥𝒜₀, IsClosed K → MeasurableSet {x : 𝒳 | (M x ∩ K).Nonempty} := by
    intro K hK_closed
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp
    have hK_val_ne : ((Subtype.val '' K) : Set 𝒜).Nonempty := hK_ne.image Subtype.val
    have hK_val_compact : IsCompact (Subtype.val '' K) :=
      hK_closed.isCompact.image continuous_subtypeVal
    have hK_val_sub : Subtype.val '' K ⊆ 𝒜₀ := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have hvK_meas : Measurable (fun x ↦ sInf ((F x) '' (Subtype.val '' K))) :=
      measurable_sInf_of_isCompact hK_val_ne hK_val_compact
        (fun a ha ↦ hF_meas a (hK_val_sub ha))
        (fun x ↦ (hF_cont x).mono hK_val_sub)
    have hhit_eq : {x : 𝒳 | (M x ∩ K).Nonempty} =
        {x : 𝒳 | sInf ((F x) '' (Subtype.val '' K)) ≤ sInf ((F x) '' 𝒜₀)} := by
      ext x
      simp only [mem_ofPred_eq]
      have hbdd_𝒜₀ : BddBelow ((F x) '' 𝒜₀) :=
        (h𝒜₀_compact.image_of_continuousOn (hF_cont x)).bddBelow
      constructor
      · rintro ⟨a, haM, haK⟩
        have hle_K : sInf ((F x) '' (Subtype.val '' K)) ≤ F x a :=
          csInf_le (hK_val_compact.image_of_continuousOn ((hF_cont x).mono hK_val_sub)).bddBelow
            ⟨a, ⟨a, haK, rfl⟩, rfl⟩
        have hle_𝒜₀ : F x a ≤ sInf ((F x) '' 𝒜₀) :=
          le_csInf (h𝒜₀_ne.image (F x)) fun y ⟨b, hb, hy⟩ ↦ hy ▸ haM hb
        exact hle_K.trans hle_𝒜₀
      · intro hsInf
        obtain ⟨a, ⟨a', ha'K, rfl⟩, hmin⟩ :=
          hK_val_compact.exists_isMinOn hK_val_ne ((hF_cont x).mono hK_val_sub)
        refine ⟨a', ?_, ha'K⟩
        intro b hb
        have h1 : F x a' ≤ sInf ((F x) '' (Subtype.val '' K)) :=
          le_csInf (hK_val_ne.image (F x)) fun y ⟨c, hc, hy⟩ ↦ hy ▸ hmin hc
        have h2 : sInf ((F x) '' 𝒜₀) ≤ F x b := csInf_le hbdd_𝒜₀ ⟨b, hb, rfl⟩
        exact h1.trans (hsInf.trans h2)
    rw [hhit_eq]
    exact measurableSet_le hvK_meas hv₀_meas
  have hM_open_hit : ∀ U : Set ↥𝒜₀, IsOpen U → MeasurableSet {x : 𝒳 | (M x ∩ U).Nonempty} := by
    intro U hU_open
    obtain ⟨C, hC_closed, -, hCU, -⟩ := hU_open.exists_iUnion_isClosed
    have h_eq : {x : 𝒳 | (M x ∩ U).Nonempty} = ⋃ n, {x : 𝒳 | (M x ∩ C n).Nonempty} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion, ← hCU]
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦ hM_closed_hit (C n) (hC_closed n)
  obtain ⟨f, hf_meas, hf_mem⟩ := TauCeti.exists_measurable_forall_mem hM_closed hM_ne hM_open_hit
  exact ⟨fun x ↦ (f x).val, continuous_subtypeVal.measurable.comp hf_meas,
    fun x ↦ (f x).property, hf_mem⟩

/-- Compact-space specialization of
`MeasureTheory.exists_measurable_isMinOn_of_isCompact`. -/
theorem exists_measurable_isMinOn_of_compactSpace [MeasurableSpace 𝒳]
    [MetricSpace 𝒜] [CompactSpace 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x)) :
    ∃ mStar : 𝒳 → 𝒜, Measurable mStar ∧ ∀ x, IsMinOn (F x) Set.univ (mStar x) := by
  obtain ⟨mStar, hmStar_meas, -, hmStar_min⟩ :=
    exists_measurable_isMinOn_of_isCompact (𝒜₀ := Set.univ) univ_nonempty isCompact_univ
      (fun a _ ↦ hF_meas a) (fun x ↦ (hF_cont x).continuousOn)
  exact ⟨mStar, hmStar_meas, hmStar_min⟩

/-- **Optimal value equality**: under the Carathéodory and compactness hypotheses together with
a uniform bound `|F x a| ≤ B` on `𝒜₀`, the infimum of `∫ ω, F (X ω) (m (X ω)) ∂P` over all
measurable maps `m : 𝒳 → 𝒜` valued in `𝒜₀` equals the integral of the pointwise infimum
`∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P`. -/
theorem sInf_measurable_integral_eq_integral_sInf [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀)
    {B : ℝ} (hF_bound : ∀ x, ∀ a ∈ 𝒜₀, |F x a| ≤ B) :
    sInf ((fun m : 𝒳 → 𝒜 ↦ ∫ ω, F (X ω) (m (X ω)) ∂P) ''
        {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}) =
      ∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P := by
  obtain ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min⟩ :=
    exists_measurable_isMinOn_of_isCompact h𝒜₀_ne h𝒜₀_compact hF_meas hF_cont
  have hval_eq : ∀ ω, F (X ω) (mStar (X ω)) = sInf ((F (X ω)) '' 𝒜₀) := fun ω ↦ by
    have hbdd : BddBelow ((F (X ω)) '' 𝒜₀) :=
      (h𝒜₀_compact.image_of_continuousOn (hF_cont (X ω))).bddBelow
    refine le_antisymm ?_ (csInf_le hbdd ⟨mStar (X ω), hmStar_mem (X ω), rfl⟩)
    exact le_csInf (h𝒜₀_ne.image (F (X ω))) fun y ⟨a, ha, hy⟩ ↦ hy ▸ hmStar_min (X ω) ha
  have hmStar_int : Integrable (fun ω ↦ F (X ω) (mStar (X ω))) P :=
    integrable_comp_of_bounded hX hF_meas hF_cont hF_bound hmStar_meas hmStar_mem
  have hint_eq : ∫ ω, F (X ω) (mStar (X ω)) ∂P = ∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P :=
    integral_congr_ae (ae_of_all _ hval_eq)
  let S : Set ℝ := (fun m : 𝒳 → 𝒜 ↦ ∫ ω, F (X ω) (m (X ω)) ∂P) ''
    {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}
  have hmem_S : ∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P ∈ S :=
    ⟨mStar, ⟨hmStar_meas, hmStar_mem⟩, hint_eq⟩
  have hle_S : ∀ y ∈ S, ∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P ≤ y := by
    rintro y ⟨m, ⟨hm_meas, hm_mem⟩, rfl⟩
    rw [← hint_eq]
    refine integral_mono hmStar_int
      (integrable_comp_of_bounded hX hF_meas hF_cont hF_bound hm_meas hm_mem)
      fun ω ↦ hmStar_min (X ω) (hm_mem (X ω))
  exact le_antisymm (csInf_le ⟨∫ ω, sInf ((F (X ω)) '' 𝒜₀) ∂P, hle_S⟩ hmem_S)
    (le_csInf ⟨_, hmem_S⟩ hle_S)

/-- Compact-space `Set.univ` specialization of
`MeasureTheory.sInf_measurable_integral_eq_integral_sInf`. -/
theorem sInf_measurable_integral_eq_integral_sInf_univ [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MetricSpace 𝒜] [CompactSpace 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x)) {B : ℝ} (hF_bound : ∀ x a, |F x a| ≤ B) :
    sInf ((fun m : 𝒳 → 𝒜 ↦ ∫ ω, F (X ω) (m (X ω)) ∂P) '' {m : 𝒳 → 𝒜 | Measurable m}) =
      ∫ ω, sInf (range (F (X ω))) ∂P := by
  have h := sInf_measurable_integral_eq_integral_sInf (P := P) hX (𝒜₀ := Set.univ)
    univ_nonempty isCompact_univ (fun a _ ↦ hF_meas a) (fun x ↦ (hF_cont x).continuousOn)
    (fun x a _ ↦ hF_bound x a)
  simpa [image_univ] using h

end CaratheodorySelection

/-! ### Part 3: Conditional-expectation disintegration interchangeability -/

section CondDistribInterchangeability

variable {Ω 𝒳 𝒴 𝒜 : Type*}

/-- Disintegration identity for bounded jointly strongly measurable loss functions: the expected
loss `∫ ω, ℓ (Y ω) (m (X ω)) ∂P` equals the expectation of the conditional expected loss
evaluated against the regular conditional distribution `ProbabilityTheory.condDistrib Y X P`. -/
theorem integral_loss_eq_integral_condDistrib [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B)
    {m : 𝒳 → 𝒜} (hm : Measurable m) :
    ∫ ω, ℓ (Y ω) (m (X ω)) ∂P =
      ∫ ω, (∫ y, ℓ y (m (X ω)) ∂(ProbabilityTheory.condDistrib Y X P (X ω))) ∂P := by
  let f : 𝒳 × 𝒴 → ℝ := fun p ↦ ℓ p.2 (m p.1)
  have hf_meas : Measurable f :=
    hℓ_meas.measurable.comp (measurable_snd.prodMk (hm.comp measurable_fst))
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    Integrable.of_bound (hf_meas.comp (hX.prodMk hY)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by simpa [f, Real.norm_eq_abs] using hℓ_bound (Y ω) (m (X ω)))
  have hae := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    hX hY.aemeasurable hf_meas.stronglyMeasurable hf_int
  calc
    ∫ ω, ℓ (Y ω) (m (X ω)) ∂P
        = ∫ ω, P[fun ω' ↦ f (X ω', Y ω') | ‹MeasurableSpace 𝒳›.comap X] ω ∂P :=
      (integral_condExp hX.comap_le).symm
    _ = ∫ ω, (∫ y, ℓ y (m (X ω)) ∂(ProbabilityTheory.condDistrib Y X P (X ω))) ∂P :=
      integral_congr_ae hae

/-- Continuity of the conditional expected loss `a ↦ ∫ y, ℓ y a ∂(condDistrib Y X P x)` on `𝒜₀`
when `ℓ` is bounded, jointly strongly measurable, and continuous on `𝒜₀` in the action
variable. -/
theorem continuousOn_integral_condDistrib [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B)
    (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) (x : 𝒳) :
    ContinuousOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)) 𝒜₀ := by
  intro a₀ ha₀
  refine tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_
  · refine Eventually.of_forall fun a ↦ ?_
    exact (hℓ_meas.measurable.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
      |>.aestronglyMeasurable
  · exact ⟨B, Eventually.of_forall fun a ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using hℓ_bound y a⟩
  · exact ae_of_all _ fun y ↦ hℓ_cont y a₀ ha₀

private lemma measurable_integral_condDistrib_apply [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (a : 𝒜) :
    Measurable (fun x ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)) := by
  have hf : StronglyMeasurable (fun p : 𝒳 × 𝒴 ↦ ℓ p.2 a) :=
    (hℓ_meas.measurable.comp (measurable_snd.prodMk measurable_const)).stronglyMeasurable
  exact (hf.integral_condDistrib (Y := Y) (X := X) (μ := P)).measurable

private lemma abs_integral_condDistrib_le [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B) (x : 𝒳) (a : 𝒜) :
    |∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)| ≤ B := by
  calc
    |∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)|
        ≤ ∫ y, |ℓ y a| ∂(ProbabilityTheory.condDistrib Y X P x) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _y, B ∂(ProbabilityTheory.condDistrib Y X P x) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const B) (ae_of_all _ fun y ↦ hℓ_bound y a)
    _ = B := by simp

/-- **Conditional-expectation interchangeability**: a measurable decision rule `mStar : 𝒳 → 𝒜`
valued in `𝒜₀` minimizes the expected loss `∫ ω, ℓ (Y ω) (m (X ω)) ∂P` over all measurable
decision rules `m : 𝒳 → 𝒜` into `𝒜₀` if and only if `mStar (X ω)` minimizes the conditional
expected loss `a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P (X ω))` on `𝒜₀` for
`P`-almost every `ω`. -/
theorem forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀) :
    (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂P ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P,
        IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P (X ω)))
          𝒜₀ (mStar (X ω)) := by
  let F : 𝒳 → 𝒜 → ℝ := fun x a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)
  have hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ F x a) := fun a _ ↦
    measurable_integral_condDistrib_apply hℓ_meas a
  have hF_cont : ∀ x, ContinuousOn (F x) 𝒜₀ :=
    continuousOn_integral_condDistrib hℓ_meas hℓ_bound hℓ_cont
  have hF_bound : ∀ x, ∀ a ∈ 𝒜₀, |F x a| ≤ B := fun x a _ ↦
    abs_integral_condDistrib_le hℓ_bound x a
  have hiff := forall_measurable_integral_le_iff_ae_isMinOn_of_bounded (P := P) hX
    hF_meas hF_cont hF_bound hmStar_meas hmStar_mem
  rw [← hiff]
  constructor
  · intro h m hm_meas hm_mem
    rw [← integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hmStar_meas,
      ← integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hm_meas]
    exact h m hm_meas hm_mem
  · intro h m hm_meas hm_mem
    rw [integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hmStar_meas,
      integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hm_meas]
    exact h m hm_meas hm_mem

/-- Specialization of
`MeasureTheory.forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib` to
`Set.univ`. -/
theorem forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib_univ
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) :
    (∀ m : 𝒳 → 𝒜, Measurable m →
        ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂P ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P) ↔
      ∀ᵐ ω ∂P,
        IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P (X ω)))
          Set.univ (mStar (X ω)) := by
  have h := forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib (P := P) hX hY
    (𝒜₀ := Set.univ) hℓ_meas hℓ_bound (fun y ↦ (hℓ_cont y).continuousOn) hmStar_meas
    fun _ ↦ mem_univ _
  simpa using h

/-- Existence of a measurable Bayes-optimal decision rule when `𝒜₀` is nonempty and compact. -/
theorem exists_measurable_isMinOn_condDistrib_of_isCompact
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) :
    ∃ mStar : 𝒳 → 𝒜, Measurable mStar ∧ (∀ x, mStar x ∈ 𝒜₀) ∧
      (∀ x, IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P x)) 𝒜₀ (mStar x)) ∧
      (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂P ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P) := by
  obtain ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min⟩ :=
    exists_measurable_isMinOn_of_isCompact h𝒜₀_ne h𝒜₀_compact
      (fun a _ ↦ measurable_integral_condDistrib_apply (P := P) (X := X) (Y := Y) hℓ_meas a)
      (continuousOn_integral_condDistrib (P := P) (X := X) (Y := Y) hℓ_meas hℓ_bound hℓ_cont)
  have hopt := (forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib (P := P) hX hY
    hℓ_meas hℓ_bound hℓ_cont hmStar_meas hmStar_mem).2 (ae_of_all _ fun ω ↦ hmStar_min (X ω))
  exact ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min, hopt⟩

/-- Optimal expected loss equals the expectation of the pointwise minimal conditional risk on
nonempty compact `𝒜₀`. -/
theorem sInf_measurable_integral_loss_eq_integral_sInf_condDistrib
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {B : ℝ} (hℓ_bound : ∀ y a, |ℓ y a| ≤ B) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) :
    sInf ((fun m : 𝒳 → 𝒜 ↦ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P) ''
        {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}) =
      ∫ ω, sInf ((fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X P (X ω))) '' 𝒜₀) ∂P := by
  have himg : (fun m : 𝒳 → 𝒜 ↦ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P) ''
        {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀} =
      (fun m : 𝒳 → 𝒜 ↦
        ∫ ω, (∫ y, ℓ y (m (X ω)) ∂(ProbabilityTheory.condDistrib Y X P (X ω))) ∂P) ''
        {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀} := by
    ext r
    constructor <;> rintro ⟨m, hm, rfl⟩ <;> refine ⟨m, hm, ?_⟩
    · exact (integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hm.1).symm
    · exact integral_loss_eq_integral_condDistrib hX hY hℓ_meas hℓ_bound hm.1
  rw [himg]
  exact sInf_measurable_integral_eq_integral_sInf (P := P) hX h𝒜₀_ne h𝒜₀_compact
    (fun a _ ↦ measurable_integral_condDistrib_apply hℓ_meas a)
    (continuousOn_integral_condDistrib hℓ_meas hℓ_bound hℓ_cont)
    fun x a _ ↦ abs_integral_condDistrib_le hℓ_bound x a

end CondDistribInterchangeability

/-! ### Part 4: Positive and sharpness witnesses -/

section Witnesses

/-- Active `Fin 2` positive witness for Rockafellar–Wets interchangeability and the
`sInf` optimal-value equality on the compact interval `[0, 1] ⊂ ℝ`:
for `F x a = (a - target x)^2 + x` with `target 0 = 1/3`, `target 1 = 2/3` under counting measure
on `Fin 2`, `mStar = target` is pointwise optimal and attains the optimal integral value `1`,
strictly beating every constant policy `c ∈ [0, 1]`. -/
theorem witness_interchangeability_fin2 :
    let F : Fin 2 → ℝ → ℝ := fun x a ↦
      (a - if x = 0 then (1 / 3 : ℝ) else 2 / 3) ^ 2 + (x : ℝ)
    let mStar : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 / 3 else 2 / 3
    (∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
      ∫ ω, F ω (mStar ω) ∂Measure.count ≤ ∫ ω, F ω (m ω) ∂Measure.count) ∧
    sInf ((fun m : Fin 2 → ℝ ↦ ∫ ω, F ω (m ω) ∂Measure.count) ''
      {m : Fin 2 → ℝ | Measurable m ∧ ∀ x, m x ∈ Icc (0 : ℝ) 1}) = 1 ∧
    ∀ c ∈ Icc (0 : ℝ) 1, 1 < ∫ ω, F ω c ∂Measure.count := by
  intro F mStar
  have hF_meas : ∀ a ∈ Icc (0 : ℝ) 1, Measurable (fun x ↦ F x a) := fun _ _ ↦
    measurable_of_countable _
  have hF_cont : ∀ x, ContinuousOn (F x) (Icc (0 : ℝ) 1) := fun x ↦
    ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).continuousOn
  have hF_bound : ∀ x, ∀ a ∈ Icc (0 : ℝ) 1, |F x a| ≤ (2 : ℝ) := fun x a ha ↦ by
    have hnonneg : 0 ≤ F x a := by dsimp [F]; positivity
    rw [abs_of_nonneg hnonneg]
    fin_cases x <;> dsimp [F] <;> simp <;> nlinarith [ha.1, ha.2]
  have hmStar_meas : Measurable mStar := measurable_of_countable _
  have hmStar_mem : ∀ x, mStar x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    fin_cases x <;> constructor <;> norm_num [mStar]
  have hmStar_min : ∀ x, IsMinOn (F x) (Icc (0 : ℝ) 1) (mStar x) := fun x a _ ↦ by
    fin_cases x <;> dsimp [F, mStar] <;> nlinarith
  have h_opt : ∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
      ∫ ω, F ω (mStar ω) ∂Measure.count ≤ ∫ ω, F ω (m ω) ∂Measure.count :=
    (forall_measurable_integral_le_iff_ae_isMinOn_of_bounded (P := Measure.count)
      measurable_id hF_meas hF_cont hF_bound hmStar_meas hmStar_mem).2
      (ae_of_all _ hmStar_min)
  have h_sInf_pt : ∀ x : Fin 2, sInf ((F x) '' Icc (0 : ℝ) 1) = (x : ℝ) := fun x ↦ by
    have hbdd : BddBelow ((F x) '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn (hF_cont x)).bddBelow
    refine le_antisymm ?_ ?_
    · refine (csInf_le hbdd ⟨mStar x, hmStar_mem x, rfl⟩).trans ?_
      fin_cases x <;> simp [F, mStar]
    · refine le_csInf ((nonempty_Icc.2 zero_le_one).image (F x)) fun y ⟨a, _, hy⟩ ↦ ?_
      rw [← hy]
      dsimp [F]
      nlinarith [sq_nonneg (a - if x = 0 then (1 / 3 : ℝ) else 2 / 3)]
  have h_val : ∫ ω, sInf ((F ω) '' Icc (0 : ℝ) 1) ∂Measure.count = 1 := by
    simp_rw [h_sInf_pt]
    rw [integral_fintype (Integrable.of_finite)]
    simp [Fin.sum_univ_two]
  have h_sInf : sInf ((fun m : Fin 2 → ℝ ↦ ∫ ω, F ω (m ω) ∂Measure.count) ''
      {m : Fin 2 → ℝ | Measurable m ∧ ∀ x, m x ∈ Icc (0 : ℝ) 1}) = 1 := by
    have h := sInf_measurable_integral_eq_integral_sInf (P := Measure.count) (X := id)
      measurable_id (nonempty_Icc.2 zero_le_one) isCompact_Icc hF_meas hF_cont hF_bound
    simpa [h_val] using h
  refine ⟨h_opt, h_sInf, fun c _ ↦ ?_⟩
  rw [integral_fintype (Integrable.of_finite)]
  simp [measureReal_def, Fin.sum_univ_two, F]
  nlinarith [sq_nonneg (c - 1 / 2)]

/-- Active `Fin 2 × Fin 2` conditional-distribution witness: when `X = Prod.fst` and
`Y = Prod.snd` under counting measure on `Fin 2 × Fin 2` with squared-error loss
`ℓ y a = (a - y)^2`, the conditional-risk interchangeability equivalence holds on `[0, 1]` and the
constant rule `mStar ≡ 1 / 2` both minimizes expected loss over all measurable selectors into
`[0, 1]` and minimizes the conditional expected loss `∫ y, ℓ y a ∂(condDistrib Y X P (X ω))`
for `Measure.count`-almost every `ω`. -/
theorem witness_condDistrib_interchangeability_fin2 :
    let X : Fin 2 × Fin 2 → Fin 2 := Prod.fst
    let Y : Fin 2 × Fin 2 → Fin 2 := Prod.snd
    let ℓ : Fin 2 → ℝ → ℝ := fun y a ↦ (a - (y : ℝ)) ^ 2
    let mStar : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ((∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
      ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂Measure.count ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂Measure.count) ↔
      ∀ᵐ ω ∂(Measure.count : Measure (Fin 2 × Fin 2)),
        IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X Measure.count (X ω)))
          (Icc (0 : ℝ) 1) (mStar (X ω))) ∧
    (∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
      ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂Measure.count ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂Measure.count) ∧
    (∀ᵐ ω ∂(Measure.count : Measure (Fin 2 × Fin 2)),
      IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X Measure.count (X ω)))
        (Icc (0 : ℝ) 1) (mStar (X ω))) := by
  intro X Y ℓ mStar
  let ℓ' : Fin 2 → ℝ → ℝ := fun y a ↦ (max 0 (min 1 a) - (y : ℝ)) ^ 2
  have hℓ'_meas : StronglyMeasurable (Function.uncurry ℓ') := by
    have hcont : Continuous (Function.uncurry ℓ') :=
      ((continuous_const.max (continuous_const.min continuous_snd)).sub
        ((continuous_of_discreteTopology (α := Fin 2)
          (f := fun y : Fin 2 ↦ (y : ℝ))).comp continuous_fst)).pow 2
    exact hcont.stronglyMeasurable
  have hℓ'_bound : ∀ y : Fin 2, ∀ a : ℝ, |ℓ' y a| ≤ (1 : ℝ) := fun y a ↦ by
    have hnonneg : 0 ≤ ℓ' y a := sq_nonneg _
    rw [abs_of_nonneg hnonneg, sq_le_one_iff_abs_le_one, abs_le]
    have hclamp : 0 ≤ max 0 (min 1 a) ∧ max 0 (min 1 a) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    constructor <;> fin_cases y <;> dsimp [ℓ'] <;>
      simp only [CharP.cast_eq_zero, sub_zero, Nat.cast_one] <;> linarith [hclamp.1, hclamp.2]
  have hℓ'_cont : ∀ y : Fin 2, ContinuousOn (ℓ' y) (Icc (0 : ℝ) 1) := fun y ↦
    (((continuous_const.max (continuous_const.min continuous_id)).sub
      continuous_const).pow 2).continuousOn
  have hℓ'_eq : ∀ (y : Fin 2) {a : ℝ}, a ∈ Icc (0 : ℝ) 1 → ℓ' y a = ℓ y a := fun y a ha ↦ by
    simp [ℓ', ℓ, min_eq_right ha.2, max_eq_right ha.1]
  have hmStar_meas : Measurable mStar := measurable_const
  have hmStar_mem : ∀ x, mStar x ∈ Icc (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num
  have hiff' := forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib
    (P := (Measure.count : Measure (Fin 2 × Fin 2))) measurable_fst measurable_snd
    hℓ'_meas hℓ'_bound hℓ'_cont hmStar_meas hmStar_mem
  have hiff :
      (∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
        ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂Measure.count ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂Measure.count) ↔
      ∀ᵐ ω ∂(Measure.count : Measure (Fin 2 × Fin 2)),
        IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X Measure.count (X ω)))
          (Icc (0 : ℝ) 1) (mStar (X ω)) := by
    have hL :
        (∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
          ∫ ω, ℓ' (Y ω) (mStar (X ω)) ∂Measure.count ≤
            ∫ ω, ℓ' (Y ω) (m (X ω)) ∂Measure.count) ↔
        (∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
          ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂Measure.count ≤
            ∫ ω, ℓ (Y ω) (m (X ω)) ∂Measure.count) := by
      refine forall_congr' fun m ↦ forall_congr' fun _ ↦ forall_congr' fun hm_mem ↦ ?_
      have h1 : (fun ω ↦ ℓ' (Y ω) (mStar (X ω))) = fun ω ↦ ℓ (Y ω) (mStar (X ω)) :=
        funext fun ω ↦ hℓ'_eq (Y ω) (hmStar_mem (X ω))
      have h2 : (fun ω ↦ ℓ' (Y ω) (m (X ω))) = fun ω ↦ ℓ (Y ω) (m (X ω)) :=
        funext fun ω ↦ hℓ'_eq (Y ω) (hm_mem (X ω))
      rw [h1, h2]
    have hR :
        (∀ᵐ ω ∂(Measure.count : Measure (Fin 2 × Fin 2)),
          IsMinOn (fun a ↦ ∫ y, ℓ' y a ∂(ProbabilityTheory.condDistrib Y X Measure.count (X ω)))
            (Icc (0 : ℝ) 1) (mStar (X ω))) ↔
        (∀ᵐ ω ∂(Measure.count : Measure (Fin 2 × Fin 2)),
          IsMinOn (fun a ↦ ∫ y, ℓ y a ∂(ProbabilityTheory.condDistrib Y X Measure.count (X ω)))
            (Icc (0 : ℝ) 1) (mStar (X ω))) := by
      refine eventually_congr (ae_of_all _ fun ω ↦ ?_)
      constructor <;> intro hmin a ha <;> have hle := hmin ha <;>
        dsimp only [mem_ofPred_eq] at hle ⊢
      · rwa [integral_congr_ae (ae_of_all _ fun y ↦ hℓ'_eq y (hmStar_mem (X ω))),
          integral_congr_ae (ae_of_all _ fun y ↦ hℓ'_eq y ha)] at hle
      · rwa [← integral_congr_ae (ae_of_all _ fun y ↦ hℓ'_eq y (hmStar_mem (X ω))),
          ← integral_congr_ae (ae_of_all _ fun y ↦ hℓ'_eq y ha)] at hle
    exact hL.symm.trans (hiff'.trans hR)
  have hopt : ∀ m : Fin 2 → ℝ, Measurable m → (∀ x, m x ∈ Icc (0 : ℝ) 1) →
      ∫ ω, ℓ (Y ω) (mStar (X ω)) ∂Measure.count ≤ ∫ ω, ℓ (Y ω) (m (X ω)) ∂Measure.count := by
    intro m _ _
    rw [integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
    simp [measureReal_def, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, ℓ, mStar]
    nlinarith [sq_nonneg (m 0 - 1 / 2), sq_nonneg (m 1 - 1 / 2)]
  exact ⟨hiff, hopt, hiff.1 hopt⟩

@[instance_reducible]
private def countableOrComplMeasurableSpace (α : Type*) : MeasurableSpace α where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion s hs := by
    by_cases hall : ∀ n, (s n).Countable
    · exact Or.inl (countable_iUnion hall)
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hn₀c : (s n₀)ᶜ.Countable := (hs n₀).resolve_left hn₀
      exact Or.inr (hn₀c.mono (compl_subset_compl.2 (subset_iUnion s n₀)))

private def cocountableZeroOneMeasure (α : Type*) :
    @Measure α (countableOrComplMeasurableSpace α) :=
  @Measure.ofMeasurable α (countableOrComplMeasurableSpace α)
    (by classical exact fun s _ ↦ if s.Countable then 0 else 1) (by simp)
    fun s hs hdisj ↦ by
      classical
      by_cases hall : ∀ n, (s n).Countable
      · simp [hall, countable_iUnion hall]
      · push Not at hall
        obtain ⟨n₀, hn₀⟩ := hall
        have hn₀c : (s n₀)ᶜ.Countable := (hs n₀).resolve_left hn₀
        have h_union_uncount : ¬ (⋃ n, s n).Countable := fun hu ↦
          hn₀ (hu.mono (subset_iUnion s n₀))
        have h_other : ∀ n, n ≠ n₀ → (s n).Countable := fun n hne ↦
          hn₀c.mono (hdisj hne).subset_compl_right
        have hterm : (fun n ↦ if (s n).Countable then (0 : ℝ≥0∞) else 1) =
            fun n ↦ if n = n₀ then 1 else 0 := by
          ext n
          by_cases h : n = n₀
          · subst h; simp [hn₀]
          · simp [h, h_other n h]
        simp [h_union_uncount, hterm]

private lemma cocountableZeroOneMeasure_apply (α : Type*) {s : Set α}
    (hs : @MeasurableSet α (countableOrComplMeasurableSpace α) s) :
    cocountableZeroOneMeasure α s =
      by classical exact if s.Countable then 0 else 1 := by
  unfold cocountableZeroOneMeasure
  exact @Measure.ofMeasurable_apply α (countableOrComplMeasurableSpace α) _ _ _ s hs

private lemma measurable_countableOrCompl_const_ae {α : Type*}
    (h_uncount : ¬ (univ : Set α).Countable) {m : α → ℝ}
    (hm : @Measurable α ℝ (countableOrComplMeasurableSpace α) inferInstance m) :
    ∃ c : ℝ, {x : α | m x ≠ c}.Countable := by
  let _ : MeasurableSpace α := countableOrComplMeasurableSpace α
  have hcover : ∀ n : ℕ, ∃ q : ℚ, ¬ (m ⁻¹' Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1))).Countable := by
    intro n
    by_contra! hall
    have huniv : (univ : Set α) = ⋃ q : ℚ, m ⁻¹' Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_preimage, Metric.mem_ball, true_iff]
      obtain ⟨q, hq⟩ := exists_rat_near (m x) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      exact ⟨q, by simpa [Real.dist_eq, abs_sub_comm] using hq⟩
    exact h_uncount (huniv ▸ countable_iUnion hall)
  choose q hq using hcover
  let S : Set α := ⋂ n : ℕ, m ⁻¹' Metric.ball (q n : ℝ) (1 / ((n : ℝ) + 1))
  have hSc : Sᶜ.Countable := by
    rw [compl_iInter]
    refine countable_iUnion fun n ↦ ?_
    have hmeas : MeasurableSet (m ⁻¹' Metric.ball (q n : ℝ) (1 / ((n : ℝ) + 1))) :=
      hm Metric.isOpen_ball.measurableSet
    exact hmeas.resolve_left (hq n)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    have hunivc : (univ : Set α) = Sᶜ := by simp [hS]
    exact h_uncount (hunivc ▸ hSc)
  obtain ⟨x₀, hx₀⟩ := hSne
  refine ⟨m x₀, hSc.mono ?_⟩
  intro x hx hxS
  apply hx
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
  have hx_ball := mem_iInter.1 hxS n
  have hx₀_ball := mem_iInter.1 hx₀ n
  exact le_of_lt <| calc
    dist (m x) (m x₀) ≤ dist (m x) (q n : ℝ) + dist (m x₀) (q n : ℝ) := dist_triangle_right _ _ _
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hx_ball hx₀_ball
    _ ≤ ε := by linarith

/-- Discontinuous sharpness witness on `Icc (0 : ℝ) 1` equipped with the countable–cocountable
$\sigma$-algebra and its `0`–`1` probability measure `P`: defining
`F x a := if a = x then -1 else 0` gives a uniformly bounded (`|F x a| ≤ 1`), sectionwise
measurable (`∀ a ∈ Icc 0 1, Measurable (F · a)`) integrand on a nonempty compact domain `Icc 0 1`
for which:
1. `mStar ≡ 0` minimizes `∫ x, F x (m x) ∂P` over all measurable `m` into `Icc 0 1`, yet fails
   `P`-almost-everywhere pointwise minimization;
2. no measurable `m` satisfies `∀ᵐ x ∂P, IsMinOn (F x) (Icc 0 1) (m x)`; and
3. the infimum of expected costs `0` strictly exceeds the expected pointwise infimum `-1`. -/
theorem witness_interchangeability_discontinuous_sharpness :
    ∃ (mSpace : MeasurableSpace (Icc (0 : ℝ) 1)) (P : @Measure (Icc (0 : ℝ) 1) mSpace),
      @IsProbabilityMeasure (Icc (0 : ℝ) 1) mSpace P ∧
      let F : Icc (0 : ℝ) 1 → ℝ → ℝ := fun x a ↦ if a = (x : ℝ) then -1 else 0
      let mStar : Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 0
      (∀ a ∈ Icc (0 : ℝ) 1, @Measurable _ _ mSpace inferInstance (fun x ↦ F x a)) ∧
      (∀ x, ∀ a ∈ Icc (0 : ℝ) 1, |F x a| ≤ (1 : ℝ)) ∧
      @Measurable _ _ mSpace inferInstance mStar ∧
      (∀ x, mStar x ∈ Icc (0 : ℝ) 1) ∧
      (∀ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m →
        (∀ x, m x ∈ Icc (0 : ℝ) 1) →
        ∫ ω, F ω (mStar ω) ∂P ≤ ∫ ω, F ω (m ω) ∂P) ∧
      ¬ (∀ᵐ ω ∂P, IsMinOn (F ω) (Icc (0 : ℝ) 1) (mStar ω)) ∧
      ¬ (∃ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m ∧
        (∀ x, m x ∈ Icc (0 : ℝ) 1) ∧ ∀ᵐ ω ∂P, IsMinOn (F ω) (Icc (0 : ℝ) 1) (m ω)) ∧
      sInf ((fun m : Icc (0 : ℝ) 1 → ℝ ↦ ∫ ω, F ω (m ω) ∂P) ''
        {m : Icc (0 : ℝ) 1 → ℝ | @Measurable _ _ mSpace inferInstance m ∧
          ∀ x, m x ∈ Icc (0 : ℝ) 1}) ≠
        ∫ ω, sInf ((F ω) '' Icc (0 : ℝ) 1) ∂P := by
  have h_uncount : ¬ (univ : Set (Icc (0 : ℝ) 1)).Countable := by
    intro h
    have hIcc : (Icc (0 : ℝ) 1).Countable := by
      have : Icc (0 : ℝ) 1 = Subtype.val '' (univ : Set (Icc (0 : ℝ) 1)) := by ext; simp
      rw [this]
      exact h.image Subtype.val
    rw [Cardinal.Real.Icc_countable_iff] at hIcc
    norm_num at hIcc
  let mSpace := countableOrComplMeasurableSpace (Icc (0 : ℝ) 1)
  let P := cocountableZeroOneMeasure (Icc (0 : ℝ) 1)
  have hP_prob : @IsProbabilityMeasure (Icc (0 : ℝ) 1) mSpace P := by
    refine ⟨?_⟩
    change cocountableZeroOneMeasure (Icc (0 : ℝ) 1) univ = 1
    rw [cocountableZeroOneMeasure_apply _ MeasurableSet.univ]
    classical
    simp [h_uncount]
  refine ⟨mSpace, P, hP_prob, ?_⟩
  intro F mStar
  have hP_zero_of_cnt : ∀ s : Set (Icc (0 : ℝ) 1), s.Countable → P s = 0 := fun s hs ↦ by
    have hms : @MeasurableSet _ mSpace s := Or.inl hs
    change cocountableZeroOneMeasure (Icc (0 : ℝ) 1) s = 0
    rw [cocountableZeroOneMeasure_apply _ hms]
    classical
    simp [hs]
  have hF_meas : ∀ a ∈ Icc (0 : ℝ) 1, @Measurable _ _ mSpace inferInstance (fun x ↦ F x a) := by
    intro a ha
    let s : Set (Icc (0 : ℝ) 1) := {x | (x : ℝ) = a}
    have hs_cnt : s.Countable := (Set.countable_singleton (⟨a, ha⟩ : Icc (0 : ℝ) 1)).mono
      fun x hx ↦ Subtype.ext hx
    have hs_meas : @MeasurableSet _ mSpace s := Or.inl hs_cnt
    have h_eq : (fun x ↦ F x a) = s.piecewise (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 0) := by
      ext x
      by_cases hx : a = (x : ℝ)
      · have hxs : x ∈ s := hx.symm
        simp [F, Set.piecewise_eq_of_mem _ _ _ hxs, hx]
      · have hxs : x ∉ s := fun h ↦ hx h.symm
        simp [F, Set.piecewise_eq_of_notMem _ _ _ hxs, hx]
    rw [h_eq]
    exact Measurable.piecewise hs_meas measurable_const measurable_const
  have hF_bound : ∀ x, ∀ a ∈ Icc (0 : ℝ) 1, |F x a| ≤ (1 : ℝ) := fun x a _ ↦ by
    dsimp [F]
    split_ifs <;> norm_num
  have hmStar_meas : @Measurable _ _ mSpace inferInstance mStar := measurable_const
  have hmStar_mem : ∀ x, mStar x ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have h_ae_ne : ∀ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m →
      ∀ᵐ ω ∂P, ∃ c : ℝ, m ω = c ∧ (ω : ℝ) ≠ c := by
    intro m hm
    obtain ⟨c, hc⟩ := measurable_countableOrCompl_const_ae h_uncount hm
    let bad : Set (Icc (0 : ℝ) 1) := {x | m x ≠ c} ∪ {x | (x : ℝ) = c}
    have hbad_cnt : bad.Countable := hc.union <|
      (countable_iUnion fun (h : c ∈ Icc (0 : ℝ) 1) ↦
        countable_singleton (⟨c, h⟩ : Icc (0 : ℝ) 1)).mono fun x hx ↦ by
        simp only [mem_ofPred_eq] at hx
        exact mem_iUnion.2 ⟨hx ▸ x.property, Subtype.ext hx⟩
    have hbad_ae : ∀ᵐ ω ∂P, ω ∉ bad := compl_mem_ae_iff.2 (hP_zero_of_cnt bad hbad_cnt)
    filter_upwards [hbad_ae] with ω hω
    exact ⟨c, not_not.1 fun hne ↦ hω (Or.inl hne), fun heq ↦ hω (Or.inr heq)⟩
  have h_int_zero : ∀ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m →
      ∫ ω, F ω (m ω) ∂P = 0 := by
    intro m hm
    have hae : (fun ω ↦ F ω (m ω)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h_ae_ne m hm] with ω ⟨c, h1, h2⟩
      simp [F, h1, h2.symm]
    simp [integral_congr_ae hae]
  have h_opt : ∀ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m →
      (∀ x, m x ∈ Icc (0 : ℝ) 1) → ∫ ω, F ω (mStar ω) ∂P ≤ ∫ ω, F ω (m ω) ∂P := by
    intro m hm _
    rw [h_int_zero mStar hmStar_meas, h_int_zero m hm]
  have h_not_ae_min : ∀ m : Icc (0 : ℝ) 1 → ℝ, @Measurable _ _ mSpace inferInstance m →
      ¬ (∀ᵐ ω ∂P, IsMinOn (F ω) (Icc (0 : ℝ) 1) (m ω)) := by
    intro m hm hae
    obtain ⟨ω, hmin, c, h1, h2⟩ := (hae.and (h_ae_ne m hm)).exists
    have hle := hmin ω.property
    simp [F, h1, h2.symm] at hle
    norm_num at hle
  have h_sInf_eq : sInf ((fun m : Icc (0 : ℝ) 1 → ℝ ↦ ∫ ω, F ω (m ω) ∂P) ''
      {m : Icc (0 : ℝ) 1 → ℝ | @Measurable _ _ mSpace inferInstance m ∧
        ∀ x, m x ∈ Icc (0 : ℝ) 1}) = 0 := by
    have himg : ((fun m : Icc (0 : ℝ) 1 → ℝ ↦ ∫ ω, F ω (m ω) ∂P) ''
        {m : Icc (0 : ℝ) 1 → ℝ | @Measurable _ _ mSpace inferInstance m ∧
          ∀ x, m x ∈ Icc (0 : ℝ) 1}) = {0} := by
      ext r
      constructor
      · rintro ⟨m, ⟨hm, -⟩, rfl⟩
        exact h_int_zero m hm
      · rintro rfl
        exact ⟨mStar, ⟨hmStar_meas, hmStar_mem⟩, h_int_zero mStar hmStar_meas⟩
    rw [himg, csInf_singleton]
  have h_pt_sInf : ∀ ω : Icc (0 : ℝ) 1, sInf ((F ω) '' Icc (0 : ℝ) 1) = -1 := fun ω ↦ by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, fun y ⟨a, _, hy⟩ ↦ ?_⟩ ⟨ω, ω.property, by simp [F]⟩
      rw [← hy]
      dsimp [F]
      split_ifs <;> norm_num
    · refine le_csInf ⟨-1, ω, ω.property, by simp [F]⟩ fun y ⟨a, _, hy⟩ ↦ ?_
      rw [← hy]
      dsimp [F]
      split_ifs <;> norm_num
  have h_int_sInf : ∫ ω, sInf ((F ω) '' Icc (0 : ℝ) 1) ∂P = -1 := by
    simp_rw [h_pt_sInf]
    have hP1 : P.real univ = 1 := by simp [measureReal_def, hP_prob.measure_univ]
    simp [hP1]
  refine ⟨hF_meas, hF_bound, hmStar_meas, hmStar_mem, h_opt, h_not_ae_min mStar hmStar_meas,
    ?_, ?_⟩
  · rintro ⟨m, hm, -, hae⟩
    exact h_not_ae_min m hm hae
  · rw [h_sInf_eq, h_int_sInf]
    norm_num

end Witnesses

end MeasureTheory
