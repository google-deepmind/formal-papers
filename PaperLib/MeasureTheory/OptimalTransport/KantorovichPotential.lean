module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.OptimalTransport.Duality.BoundedAbove
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Attainment of $1$-Wasserstein Kantorovich Potentials on Polish Spaces

This module formalizes $1$-Wasserstein Kantorovich potentials
(`MeasureTheory.IsOneWassersteinKantorovichPotential`), proves complementary-slackness
characterizations against optimal couplings for the extended-distance cost `edist`, establishes
unconditional attainment on Polish pseudometric spaces (in particular Polish metric spaces) via the
infimal `c`-transform `z ↦ ⨅ y : B, (dist z y - ψ y)` over a full-measure set `B`, characterizes
the optimal Lipschitz seminorm `Metric.lipschitzSeminorm f = 1` when `μ ≠ ν`, proves unit-seminorm
potential attainment on nontrivial Polish real normed spaces, and provides positive and negative
witnesses on `ℝ`.

## Main declarations

- `MeasureTheory.IsOneWassersteinKantorovichPotential`,
  `MeasureTheory.isOneWassersteinKantorovichPotential_def`,
  `MeasureTheory.isOneWassersteinKantorovichPotential_iff`:
  predicate for a `1`-Lipschitz real function attaining `(TauCeti.wassersteinEDist 1 μ ν).toReal`.
- `MeasureTheory.IsOneWassersteinKantorovichPotential.integrable_left`,
  `MeasureTheory.IsOneWassersteinKantorovichPotential.integrable_right`:
  integrability of a `1`-Wasserstein Kantorovich potential against finite-first-moment marginals.
- `MeasureTheory.isOneWassersteinKantorovichPotential_iff_ae_eq_dist`:
  complementary slackness characterizing `1`-Wasserstein Kantorovich potentials by
  `f z.1 - f z.2 = dist z.1 z.2` almost everywhere under any optimal coupling.
- `TauCeti.IsCoupling.isOptimalCoupling_edist_of_ae_sub_eq_dist`:
  any coupling satisfying `f z.1 - f z.2 = dist z.1 z.2` almost everywhere for a `1`-Lipschitz
  function `f` is optimal, and `f` is a Kantorovich potential.
- `MeasureTheory.exists_isOneWassersteinKantorovichPotential_of_isOptimalCoupling`,
  `MeasureTheory.exists_isOneWassersteinKantorovichPotential`:
  Polish attainment of a `1`-Wasserstein Kantorovich potential certifying every optimal coupling.
- `MeasureTheory.IsOneWassersteinKantorovichPotential.lipschitzSeminorm_eq_one_of_ne`,
  `MeasureTheory.IsOneWassersteinKantorovichPotential.ae_abs_sub_eq_lipschitzSeminorm_mul_dist`,
  `MeasureTheory.exists_isOneWassersteinKantorovichPotential_lipschitzSeminorm_eq_one`:
  unit-seminorm characterization (`Metric.lipschitzSeminorm f = 1`) for distinct marginals,
  almost-everywhere slope equality, and unit-seminorm attainment on nontrivial normed spaces.
- `MeasureTheory.isOneWassersteinKantorovichPotential_dirac_zero_dirac_one_neg`,
  `MeasureTheory.isOneWassersteinKantorovichPotential_dirac_zero_zero`,
  `MeasureTheory.not_isOneWassersteinKantorovichPotential_dirac_zero_dirac_one_id`,
  `MeasureTheory.not_isOneWassersteinKantorovichPotential_dirac_zero_two_mul`:
  positive and negative witnesses on `ℝ`.

## References

* Ng Ze-An, *A universal support theorem for 1-Wasserstein optimal transport*, arXiv:2606.15249
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Definition and integrability -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A real-valued function `f : X → ℝ` is a *`1`-Wasserstein Kantorovich potential* from `μ` to
`ν` if it is `1`-Lipschitz and attains the Kantorovich--Rubinstein dual value
`∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
def IsOneWassersteinKantorovichPotential (μ ν : Measure X) (f : X → ℝ) : Prop :=
  LipschitzWith 1 f ∧ ∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal

/-- Explicit equational unfolding of `MeasureTheory.IsOneWassersteinKantorovichPotential`. -/
theorem isOneWassersteinKantorovichPotential_def (μ ν : Measure X) (f : X → ℝ) :
    IsOneWassersteinKantorovichPotential μ ν f =
      (LipschitzWith 1 f ∧
        ∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal) :=
  rfl

/-- Characterization of `MeasureTheory.IsOneWassersteinKantorovichPotential`. -/
@[simp, grind =]
theorem isOneWassersteinKantorovichPotential_iff {μ ν : Measure X} {f : X → ℝ} :
    IsOneWassersteinKantorovichPotential μ ν f ↔
      LipschitzWith 1 f ∧
        ∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal :=
  Iff.rfl

end Definitions

section Integrability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A `1`-Wasserstein Kantorovich potential is integrable against the left marginal whenever the
left marginal is a finite measure with finite first moment. -/
theorem IsOneWassersteinKantorovichPotential.integrable_left {μ ν : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f)
    (hμ : TauCeti.HasFiniteMoment 1 μ) : Integrable f μ :=
  hμ.integrable_of_lipschitzWith hf.1

/-- A `1`-Wasserstein Kantorovich potential is integrable against the right marginal whenever the
right marginal is a finite measure with finite first moment. -/
theorem IsOneWassersteinKantorovichPotential.integrable_right {μ ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f)
    (hν : TauCeti.HasFiniteMoment 1 ν) : Integrable f ν :=
  hν.integrable_of_lipschitzWith hf.1

end Integrability

/-! ### 2. Complementary slackness and optimality certificate -/

section Helpers

private lemma lipschitzWith_one_sub_le_dist {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : LipschitzWith 1 f) (x y : X) : f x - f y ≤ dist x y := by
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

private lemma dualFeasible_edist_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    TauCeti.DualFeasible (fun z : X × X ↦ (edist z.1 z.2 : EReal)) f (fun y ↦ -f y) := by
  refine TauCeti.dualFeasible_iff_ofReal_add_le.2 fun x y ↦ ?_
  rw [← sub_eq_add_neg, edist_dist]
  exact ENNReal.ofReal_le_ofReal (lipschitzWith_one_sub_le_dist hf x y)

private lemma mem_dualContactSet_edist_of_sub_eq_dist {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {z : X × X} (hz : f z.1 - f z.2 = dist z.1 z.2) :
    z ∈ TauCeti.dualContactSet (fun w : X × X ↦ edist w.1 w.2) f (fun y ↦ -f y) := by
  refine TauCeti.mem_dualContactSet_iff_ofReal_eq.2 ?_
  rw [← sub_eq_add_neg, hz, edist_dist]
  exact ⟨dist_nonneg, rfl⟩

end Helpers

section ComplementarySlackness

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

/-- If a coupling `π` of finite-first-moment measures (with `μ` finite) on a second-countable
pseudometric space whose open sets are measurable satisfies `f z.1 - f z.2 = dist z.1 z.2`
almost everywhere for a `1`-Lipschitz function `f`, then `π` is an optimal coupling for `edist`
and `f` is a `1`-Wasserstein Kantorovich potential from `μ` to `ν`. -/
theorem _root_.TauCeti.IsCoupling.isOptimalCoupling_edist_of_ae_sub_eq_dist
    {μ ν : Measure X} {π : Measure (X × X)} [IsFiniteMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hae : ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2) :
    TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν ∧
      IsOneWassersteinKantorovichPotential μ ν f := by
  have : IsFiniteMeasure ν := ⟨hπ.measure_univ_eq ▸ measure_lt_top μ Set.univ⟩
  have hfμ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hfν : Integrable f ν := hν.integrable_of_lipschitzWith hf
  have hcert : TauCeti.IsDualCertificate (fun z : X × X ↦ edist z.1 z.2)
      π μ ν f (fun y ↦ -f y) := {
    toIsCoupling := hπ
    dualFeasible := dualFeasible_edist_of_lipschitzWith_one hf
    integrable_left := hfμ
    integrable_right := hfν.neg
    ae_mem_dualContactSet := hae.mono fun _ hz ↦ mem_dualContactSet_edist_of_sub_eq_dist hz }
  refine ⟨hcert.isOptimalCoupling, hf, ?_⟩
  have hval := hcert.toReal_transportCost_eq
  rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    TauCeti.kantorovichDualValue_def, integral_neg, ← sub_eq_add_neg] at hval
  exact hval.symm

/-- **Complementary slackness for `1`-Wasserstein Kantorovich potentials.**
Given an optimal coupling `π` for `edist` between finite-first-moment probability measures `μ`
and `ν` on a second-countable pseudometric space whose open sets are measurable, a function
`f : X → ℝ` is a `1`-Wasserstein Kantorovich potential if and only if it is `1`-Lipschitz and
satisfies `f z.1 - f z.2 = dist z.1 z.2` `π`-almost everywhere. -/
theorem isOneWassersteinKantorovichPotential_iff_ae_eq_dist
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (X × X)} (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν)
    {f : X → ℝ} :
    IsOneWassersteinKantorovichPotential μ ν f ↔
      LipschitzWith 1 f ∧ ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2 := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    have hWtop : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).1 hν
    have hlint : ∫⁻ z : X × X, edist z.1 z.2 ∂π = TauCeti.wassersteinEDist 1 μ ν := by
      rw [hπ.lintegral_eq, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    have hlint_ne_top : ∫⁻ z : X × X, edist z.1 z.2 ∂π ≠ ∞ := hlint ▸ hWtop
    have hdist_int : Integrable (fun z : X × X ↦ dist z.1 z.2) π := by
      have h := integrable_toReal_of_lintegral_ne_top measurable_edist.aemeasurable hlint_ne_top
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
    have hdist_eq : ∫ z : X × X, dist z.1 z.2 ∂π = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      have h := integral_toReal (μ := π) measurable_edist.aemeasurable
        (.of_forall fun z : X × X ↦ edist_lt_top z.1 z.2)
      rw [hlint] at h
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
    have hfμ : Integrable f μ := hf.integrable_left hμ
    have hfν : Integrable f ν := hf.integrable_right hν
    have hsub_int : Integrable (fun z : X × X ↦ f z.1 - f z.2) π :=
      (hπ.toIsCoupling.integrable_comp_fst hfμ).sub (hπ.toIsCoupling.integrable_comp_snd hfν)
    have hsub_eq : ∫ z : X × X, (f z.1 - f z.2) ∂π = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      rw [integral_sub (hπ.toIsCoupling.integrable_comp_fst hfμ)
        (hπ.toIsCoupling.integrable_comp_snd hfν),
        hπ.toIsCoupling.integral_comp_fst hfμ.aestronglyMeasurable,
        hπ.toIsCoupling.integral_comp_snd hfν.aestronglyMeasurable, hf.2]
    have hgap_int : Integrable (fun z : X × X ↦ dist z.1 z.2 - (f z.1 - f z.2)) π :=
      hdist_int.sub hsub_int
    have hgap_nn : (0 : X × X → ℝ) ≤ᵐ[π] fun z ↦ dist z.1 z.2 - (f z.1 - f z.2) :=
      .of_forall fun z ↦ sub_nonneg.2 (lipschitzWith_one_sub_le_dist hf.1 z.1 z.2)
    have hgap_zero : ∫ z : X × X, (dist z.1 z.2 - (f z.1 - f z.2)) ∂π = 0 := by
      rw [integral_sub hdist_int hsub_int, hdist_eq, hsub_eq, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).1 hgap_zero] with z hz
    have h0 : dist z.1 z.2 - (f z.1 - f z.2) = 0 := hz
    linarith
  · rintro ⟨hf, hae⟩
    exact (hπ.toIsCoupling.isOptimalCoupling_edist_of_ae_sub_eq_dist hμ hν hf hae).2

end ComplementarySlackness

/-! ### 3. Polish attainment and unit Lipschitz seminorm characterization -/

section PolishAttainment

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Polish attainment of a `1`-Wasserstein Kantorovich potential from an optimal coupling.**
Given an optimal coupling `π` for `edist` between probability measures `μ` and `ν` with finite
first moments on a Polish pseudometric space (in particular a Polish metric space), there exists
a `1`-Wasserstein Kantorovich potential `f : X → ℝ` constructed as the infimal `c`-transform
`z ↦ ⨅ y : B, (dist z y - ψ y)` over a full-measure set `B`, and `f z.1 - f z.2 = dist z.1 z.2`
holds `π`-almost everywhere. -/
theorem exists_isOneWassersteinKantorovichPotential_of_isOptimalCoupling
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν) :
    ∃ f : X → ℝ, IsOneWassersteinKantorovichPotential μ ν f ∧
      ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hcX : Integrable (fun x : X ↦ dist x x₀) μ :=
    hμ.integrable_of_lipschitzWith (LipschitzWith.dist_left x₀)
  have hcY : Integrable (fun y : X ↦ dist x₀ y) ν :=
    hν.integrable_of_lipschitzWith (LipschitzWith.dist_right x₀)
  have hle : ∀ x y : X, edist x y ≤ ENNReal.ofReal (dist x x₀ + dist x₀ y) := fun x y ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_triangle x x₀ y)
  obtain ⟨φ, ψ, A, B, _, _, hμA, hνB, _, _, hfeas, hcontact⟩ :=
    hπ.exists_ae_mem_dualContactSet_of_le_add continuous_edist.lowerSemicontinuous hcX hcY hle
  have hfeasR : ∀ x ∈ A, ∀ y ∈ B, φ x + ψ y ≤ dist x y := fun x hx y hy ↦ by
    have hxy := hfeas x hx y hy
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hxy
    exact hxy
  have haeA : ∀ᵐ x ∂μ, x ∈ A :=
    (measure_eq_zero_iff_ae_notMem.1 hμA).mono fun _ h ↦ notMem_compl_iff.1 h
  have haeB : ∀ᵐ y ∂ν, y ∈ B :=
    (measure_eq_zero_iff_ae_notMem.1 hνB).mono fun _ h ↦ notMem_compl_iff.1 h
  obtain ⟨x₁, hx₁⟩ := haeA.exists
  obtain ⟨y₁, hy₁⟩ := haeB.exists
  have : Nonempty B := ⟨⟨y₁, hy₁⟩⟩
  have hbdd : ∀ z : X, BddBelow (range fun y : B ↦ dist z (y : X) - ψ y) := fun z ↦ by
    refine ⟨φ x₁ - dist x₁ z, forall_mem_range.2 fun y ↦ ?_⟩
    linarith [hfeasR x₁ hx₁ y.val y.property, dist_triangle x₁ z y.val]
  let f : X → ℝ := fun z ↦ ⨅ y : B, (dist z (y : X) - ψ y)
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_le_add fun z₁ z₂ ↦ by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    linarith [ciInf_le (hbdd z₁) y, dist_triangle z₁ z₂ y.val]
  have hφf : ∀ x ∈ A, φ x ≤ f x := fun x hx ↦
    le_ciInf fun y ↦ by linarith [hfeasR x hx y.val y.property]
  have hψf : ∀ y ∈ B, ψ y ≤ -f y := fun y hy ↦ by
    have h := ciInf_le (hbdd y) ⟨y, hy⟩
    rw [dist_self] at h
    linarith
  have haeAπ : ∀ᵐ z ∂π, z.1 ∈ A :=
    hπ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae haeA
  have haeBπ : ∀ᵐ z ∂π, z.2 ∈ B :=
    hπ.toIsCoupling.measurePreserving_snd.quasiMeasurePreserving.ae haeB
  have hae_sub : ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2 := by
    filter_upwards [haeAπ, haeBπ, hcontact] with z hzA hzB hzc
    have hsum : dist z.1 z.2 = φ z.1 + ψ z.2 := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        TauCeti.toReal_eq_of_mem_dualContactSet hzc
    linarith [hφf z.1 hzA, hψf z.2 hzB, lipschitzWith_one_sub_le_dist hf_lip z.1 z.2]
  exact ⟨f, (isOneWassersteinKantorovichPotential_iff_ae_eq_dist hμ hν hπ).2 ⟨hf_lip, hae_sub⟩,
    hae_sub⟩

/-- **Unconditional Polish attainment of a `1`-Wasserstein Kantorovich potential.**
Between any two probability measures `μ` and `ν` with finite first moments on a Polish
pseudometric space, there exists a `1`-Wasserstein Kantorovich potential `f : X → ℝ` such that
`f z.1 - f z.2 = dist z.1 z.2` holds almost everywhere under **every** optimal coupling `π`. -/
theorem exists_isOneWassersteinKantorovichPotential
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ f : X → ℝ, IsOneWassersteinKantorovichPotential μ ν f ∧
      ∀ π, TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν →
        ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2 := by
  obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isOptimalCoupling_edist μ ν
  obtain ⟨f, hf, _⟩ := exists_isOneWassersteinKantorovichPotential_of_isOptimalCoupling hμ hν hπ₀
  exact ⟨f, hf, fun π hπ ↦ ((isOneWassersteinKantorovichPotential_iff_ae_eq_dist hμ hν hπ).1 hf).2⟩

/-- When `μ ≠ ν`, every `1`-Wasserstein Kantorovich potential between finite-first-moment
probability measures `μ` and `ν` on a Polish Borel pseudometric space has optimal Lipschitz
seminorm `Metric.lipschitzSeminorm f = 1`. -/
theorem IsOneWassersteinKantorovichPotential.lipschitzSeminorm_eq_one_of_ne
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (hne : μ ≠ ν) :
    Metric.lipschitzSeminorm f = 1 := by
  have hW0 : TauCeti.wassersteinEDist 1 μ ν ≠ 0 :=
    mt (TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero μ ν) hne
  have hWtop : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν
  have hWpos : 0 < (TauCeti.wassersteinEDist 1 μ ν).toReal := ENNReal.toReal_pos hW0 hWtop
  have hle1 : Metric.lipschitzSeminorm f ≤ 1 := Metric.lipschitzSeminorm_le_coe hf.1
  refine le_antisymm hle1 ?_
  have hL0 : 0 ≤ Metric.lipschitzSeminorm f := Metric.lipschitzSeminorm_nonneg f
  rcases eq_or_lt_of_le hL0 with hzero | hpos
  · have hconst : ∀ x y : X, f x = f y :=
      (Metric.lipschitzSeminorm_eq_zero_iff_const hf.1.isLipschitz).1 hzero.symm
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hf_eq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
    have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = 0 := by
      rw [hf_eq, integral_const, integral_const, probReal_univ, probReal_univ, one_smul, sub_self]
    linarith [hf.2]
  · let L : ℝ := Metric.lipschitzSeminorm f
    let g : X → ℝ := fun x ↦ L⁻¹ * f x
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hpos), ← Real.dist_eq,
        NNReal.coe_one, one_mul]
      have hdist := Metric.dist_le_lipschitzSeminorm_mul_dist hf.1.isLipschitz x y
      calc L⁻¹ * dist (f x) (f y)
          ≤ L⁻¹ * (L * dist x y) := mul_le_mul_of_nonneg_left hdist (inv_pos.2 hpos).le
        _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hg_weak := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (hμ.integrable_of_lipschitzWith hg_lip) (hν.integrable_of_lipschitzWith hg_lip)
    have hgle : ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hWtop).1 hg_weak
    have hg_val : ∫ x, g x ∂μ - ∫ x, g x ∂ν = L⁻¹ * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      simp only [g, integral_const_mul, ← mul_sub, hf.2]
    rw [hg_val] at hgle
    have hinv_le : L⁻¹ ≤ 1 := le_of_mul_le_mul_right (by simpa using hgle) hWpos
    exact (inv_le_one_iff₀.1 hinv_le).resolve_left hpos.not_ge

/-- When `μ ≠ ν`, every `1`-Wasserstein Kantorovich potential between finite-first-moment
probability measures `μ` and `ν` on a Polish Borel pseudometric space satisfies the sharp slope
equality `|f z.1 - f z.2| = Metric.lipschitzSeminorm f * dist z.1 z.2` almost everywhere under
every optimal coupling `π`. -/
theorem IsOneWassersteinKantorovichPotential.ae_abs_sub_eq_lipschitzSeminorm_mul_dist
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (hne : μ ≠ ν) {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν) :
    ∀ᵐ z ∂π, |f z.1 - f z.2| = Metric.lipschitzSeminorm f * dist z.1 z.2 := by
  have hnorm : Metric.lipschitzSeminorm f = 1 := hf.lipschitzSeminorm_eq_one_of_ne hμ hν hne
  have hae := ((isOneWassersteinKantorovichPotential_iff_ae_eq_dist hμ hν hπ).1 hf).2
  filter_upwards [hae] with z hz
  rw [hnorm, one_mul, hz, abs_of_nonneg dist_nonneg]

end PolishAttainment

section NormedAttainment

/-- **Unconditional unit-seminorm potential attainment on nontrivial Polish normed spaces.**
Between any two probability measures `μ` and `ν` with finite first moments on a nontrivial Polish
real normed space, there exists a `1`-Wasserstein Kantorovich potential `f : E → ℝ` with
`Metric.lipschitzSeminorm f = 1` such that
`|f z.1 - f z.2| = Metric.lipschitzSeminorm f * dist z.1 z.2` holds almost everywhere under every
optimal coupling `π` (including when `μ = ν`, via a unit-norm continuous linear functional). -/
theorem exists_isOneWassersteinKantorovichPotential_lipschitzSeminorm_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PolishSpace E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ f : E → ℝ, IsOneWassersteinKantorovichPotential μ ν f ∧
      Metric.lipschitzSeminorm f = 1 ∧
      ∀ π, TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2) π μ ν →
        ∀ᵐ z ∂π, |f z.1 - f z.2| = Metric.lipschitzSeminorm f * dist z.1 z.2 := by
  by_cases hne : μ = ν
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨g, hg_norm, hgv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    let f : E → ℝ := g
    have hnn : ‖g‖₊ = 1 := NNReal.coe_injective (by simpa using hg_norm)
    have hf_lip : LipschitzWith 1 f := hnn ▸ g.lipschitzWith
    have hf_norm : Metric.lipschitzSeminorm f = 1 := by
      refine le_antisymm (Metric.lipschitzSeminorm_le_coe hf_lip) ?_
      refine Metric.le_lipschitzSeminorm_of_mul_dist_le hf_lip.isLipschitz (dist_pos.mpr hv) ?_
      simp [f, hgv, dist_zero_right]
    have hf_pot : IsOneWassersteinKantorovichPotential μ ν f :=
      isOneWassersteinKantorovichPotential_iff.2 ⟨hf_lip, by simp [hne]⟩
    refine ⟨f, hf_pot, hf_norm, fun π hπ ↦ ?_⟩
    have hlint : ∫⁻ z : E × E, edist z.1 z.2 ∂π = 0 := by
      rw [hπ.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, hne,
        TauCeti.wassersteinEDist_self]
    have hae_edist : ∀ᵐ z ∂π, edist z.1 z.2 = 0 :=
      (lintegral_eq_zero_iff measurable_edist).1 hlint
    filter_upwards [hae_edist] with z hz
    have hzeq : z.1 = z.2 := edist_eq_zero.1 hz
    simp [hzeq]
  · obtain ⟨f, hf, _⟩ := exists_isOneWassersteinKantorovichPotential hμ hν
    exact ⟨f, hf, hf.lipschitzSeminorm_eq_one_of_ne hμ hν hne,
      fun π hπ ↦ hf.ae_abs_sub_eq_lipschitzSeminorm_mul_dist hμ hν hne hπ⟩

end NormedAttainment

/-! ### 4. Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: `x ↦ -x` is a `1`-Wasserstein Kantorovich potential from
`Measure.dirac 0` to `Measure.dirac 1`, attains `Metric.lipschitzSeminorm` equal to `1`, and
realizes `W₁(δ₀, δ₁) = 1`. -/
theorem isOneWassersteinKantorovichPotential_dirac_zero_dirac_one_neg :
    IsOneWassersteinKantorovichPotential
        (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) (fun x : ℝ ↦ -x) ∧
      Metric.lipschitzSeminorm (fun x : ℝ ↦ -x) = 1 ∧
      (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal = 1 := by
  have hW : (TauCeti.wassersteinEDist 1
      (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) := LipschitzWith.id.neg
  have hnorm : Metric.lipschitzSeminorm (fun x : ℝ ↦ -x) = 1 := by
    change Metric.lipschitzSeminorm (-(id : ℝ → ℝ)) = 1
    rw [Metric.lipschitzSeminorm_neg, Metric.lipschitzSeminorm_id_eq_one]
  refine ⟨⟨hlip, ?_⟩, hnorm, hW⟩
  rw [hW, integral_dirac, integral_dirac]
  norm_num

/-- Sharpness witness for `μ ≠ ν` on `ℝ`: when `μ = ν = Measure.dirac 0`, the zero function is a
`1`-Wasserstein Kantorovich potential, yet its `Metric.lipschitzSeminorm` equals `0 ≠ 1`. -/
theorem isOneWassersteinKantorovichPotential_dirac_zero_zero :
    IsOneWassersteinKantorovichPotential
        (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) (0 : ℝ → ℝ) ∧
      Metric.lipschitzSeminorm (0 : ℝ → ℝ) = 0 := by
  refine ⟨⟨(LipschitzWith.const (0 : ℝ)).weaken (by norm_num), ?_⟩, Metric.lipschitzSeminorm_zero⟩
  simp

/-- Negative orientation witness on `ℝ`: the identity map is `1`-Lipschitz with
`Metric.lipschitzSeminorm` equal to `1`, yet fails to be a `1`-Wasserstein Kantorovich potential
from `Measure.dirac 0` to `Measure.dirac 1` because `∫ x, x ∂δ₀ - ∫ x, x ∂δ₁ = -1 ≠ 1`. -/
theorem not_isOneWassersteinKantorovichPotential_dirac_zero_dirac_one_id :
    LipschitzWith 1 (id : ℝ → ℝ) ∧
      Metric.lipschitzSeminorm (id : ℝ → ℝ) = 1 ∧
      ¬ IsOneWassersteinKantorovichPotential
        (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) (id : ℝ → ℝ) := by
  refine ⟨LipschitzWith.id, Metric.lipschitzSeminorm_id_eq_one, fun h ↦ ?_⟩
  have heq := h.2
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
    integral_dirac, integral_dirac] at heq
  norm_num at heq

/-- Negative Lipschitz-bound witness on `ℝ`: `x ↦ 2 * x` achieves the matching integral difference
`0` between `Measure.dirac 0` and itself, yet is not a `1`-Wasserstein Kantorovich potential
because it is not `1`-Lipschitz. -/
theorem not_isOneWassersteinKantorovichPotential_dirac_zero_two_mul :
    ∫ x, (2 * x) ∂Measure.dirac (0 : ℝ) - ∫ x, (2 * x) ∂Measure.dirac (0 : ℝ) =
        (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ))).toReal ∧
      ¬ IsOneWassersteinKantorovichPotential
        (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) (fun x : ℝ ↦ 2 * x) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have hdist := h.1.dist_le_mul 0 1
  rw [Real.dist_eq, Real.dist_eq] at hdist
  norm_num at hdist

end Witnesses

end MeasureTheory
