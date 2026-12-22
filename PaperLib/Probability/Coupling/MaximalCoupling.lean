module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Measure Lattice Overlap, Dobrushin Maximal Couplings, and Total Variation Duality

This module develops the lattice-overlap identity between the pointwise meet `μ ⊓ ν` of two finite
measures and the Jordan–Hahn decomposition of `μ.toSignedMeasure - ν.toSignedMeasure`, constructs
Dobrushin's canonical maximal coupling plan `ProbabilityTheory.dobrushinCoupling` on arbitrary
measurable spaces without topological or countability assumptions, proves universal coupling
disagreement bounds for both transport plans (`TauCeti.IsCoupling`) and random variables
(`ProbabilityTheory.HasLaw`), establishes the three-way characterization of maximal couplings
(`ProbabilityTheory.IsMaximalCoupling`) and exact infimum duality over bundled probability
couplings (`TauCeti.Coupling`), and exhibits nontrivial positive and negative coupling witnesses.

## Main declarations

* `ProbabilityTheory.dobrushinCoupling`, `ProbabilityTheory.IsMaximalCoupling`: Dobrushin's
  canonical coupling plan and the maximal-coupling predicate on `(X × X)`.
* `ProbabilityTheory.inf_add_toJordanDecomposition_posPart`,
  `ProbabilityTheory.add_toJordanDecomposition_negPart_eq`,
  `ProbabilityTheory.sub_inf_eq_toJordanDecomposition_posPart`,
  `ProbabilityTheory.mutuallySingular_sub_inf`,
  `ProbabilityTheory.two_mul_inf_univ_add_etvDist`,
  `ProbabilityTheory.etvDist_eq_two_mul_sub_inf_univ`: Jordan–Hahn overlap and total-variation
  identities for `μ ⊓ ν`, `μ - (μ ⊓ ν)`, and `ν - (μ ⊓ ν)`.
* `ProbabilityTheory.measure_le_add_measure_prod_compl`,
  `ProbabilityTheory.measure_diagonal_le_inf_univ`,
  `ProbabilityTheory.etvDist_le_two_mul_measure_compl_diagonal`,
  `ProbabilityTheory.tvDist_le_two_mul_measureReal_ne_of_hasLaw`: universal coupling and
  random-variable disagreement bounds.
* `ProbabilityTheory.isCoupling_dobrushinCoupling`,
  `ProbabilityTheory.isMaximalCoupling_dobrushinCoupling`,
  `ProbabilityTheory.isMaximalCoupling_tfae`,
  `ProbabilityTheory.dobrushinProbabilityCoupling`,
  `ProbabilityTheory.tvDist_eq_two_mul_iInf_coupling`: optimality of Dobrushin's plan, three-way
  characterization of maximal couplings, and exact infimum duality over `TauCeti.Coupling μ ν`.

## References

* Bastien Dubail, Laurent Massoulié, *Accelerating Abelian Random Walks with Hyperbolic
  Dynamics*, arXiv:2106.10079 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Dobrushin Coupling Plan and Maximal Couplings -/

section Definitions

variable {X : Type*} [MeasurableSpace X]

private lemma diagonalCoupling_zero : (0 : Measure X).diagonalCoupling = 0 := by
  rw [← (0 : Measure X).measurePreserving_diagonal.map_eq, Measure.map_zero]

/-- **Dobrushin coupling plan** of two measures `μ` and `ν` on `X`: the diagonal pushforward of
their lattice meet `μ ⊓ ν` plus the normalized product of the residual measures `μ - (μ ⊓ ν)` and
`ν - (μ ⊓ ν)`. When `(μ - (μ ⊓ ν)) Set.univ` is `0` or `∞`, the second summand vanishes. -/
def dobrushinCoupling (μ ν : Measure X) : Measure (X × X) :=
  (μ ⊓ ν).diagonalCoupling + ((μ - (μ ⊓ ν)) univ)⁻¹ • (μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))

/-- Unfolding formula for `ProbabilityTheory.dobrushinCoupling`. -/
theorem dobrushinCoupling_def (μ ν : Measure X) :
    dobrushinCoupling μ ν =
      (μ ⊓ ν).diagonalCoupling + ((μ - (μ ⊓ ν)) univ)⁻¹ • (μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν)) := by
  rfl

/-- When the residual measure `μ - (μ ⊓ ν)` has zero total mass, `dobrushinCoupling μ ν` reduces
to the diagonal coupling of `μ ⊓ ν`. -/
theorem dobrushinCoupling_of_sub_univ_eq_zero {μ ν : Measure X}
    (h : (μ - (μ ⊓ ν)) univ = 0) :
    dobrushinCoupling μ ν = (μ ⊓ ν).diagonalCoupling := by
  have h0 : μ - (μ ⊓ ν) = 0 := Measure.measure_univ_eq_zero.mp h
  simp [dobrushinCoupling, h0]

/-- When the residual measure `μ - (μ ⊓ ν)` has infinite total mass, the normalizing factor
`((μ - (μ ⊓ ν)) Set.univ)⁻¹` vanishes and `dobrushinCoupling μ ν` reduces to the diagonal coupling
of `μ ⊓ ν`. -/
@[simp]
theorem dobrushinCoupling_of_sub_univ_eq_top {μ ν : Measure X}
    (h : (μ - (μ ⊓ ν)) univ = ∞) :
    dobrushinCoupling μ ν = (μ ⊓ ν).diagonalCoupling := by
  simp [dobrushinCoupling, h]

/-- Whenever `μ ≤ ν`, the residual measure `μ - (μ ⊓ ν)` vanishes and `dobrushinCoupling μ ν` is
`μ.diagonalCoupling`. -/
theorem dobrushinCoupling_of_le {μ ν : Measure X} (h : μ ≤ ν) :
    dobrushinCoupling μ ν = μ.diagonalCoupling := by
  rw [dobrushinCoupling_of_sub_univ_eq_zero]
  · rw [inf_of_le_left h]
  · simp [inf_of_le_left h]

/-- Dobrushin's coupling plan with `0` on the left vanishes. -/
@[simp]
theorem dobrushinCoupling_zero_left (ν : Measure X) :
    dobrushinCoupling 0 ν = 0 := by
  have hinf : (0 : Measure X) ⊓ ν = 0 := bot_inf_eq ν
  rw [dobrushinCoupling, hinf, diagonalCoupling_zero]
  simp

/-- Dobrushin's coupling plan with `0` on the right vanishes. -/
@[simp]
theorem dobrushinCoupling_zero_right (μ : Measure X) :
    dobrushinCoupling μ 0 = 0 := by
  have hinf : μ ⊓ (0 : Measure X) = 0 := inf_bot_eq μ
  rw [dobrushinCoupling, hinf, diagonalCoupling_zero]
  simp

/-- Dobrushin's coupling plan with `⊤` on the right reduces to `μ.diagonalCoupling`. -/
@[simp]
theorem dobrushinCoupling_top_right (μ : Measure X) :
    dobrushinCoupling μ ⊤ = μ.diagonalCoupling :=
  dobrushinCoupling_of_le le_top

/-- Dobrushin's coupling plan of `⊤` with a finite measure `ν` reduces to `ν.diagonalCoupling`. -/
@[simp]
theorem dobrushinCoupling_top_left (ν : Measure X) [IsFiniteMeasure ν] :
    dobrushinCoupling ⊤ ν = ν.diagonalCoupling := by
  by_cases hX : Nonempty X
  · rw [dobrushinCoupling_of_sub_univ_eq_top, top_inf_eq]
    rw [top_inf_eq, Measure.sub_apply .univ le_top]
    have htop : (⊤ : Measure X) univ = ∞ := by
      change (⊤ : Measure X).toOuterMeasure univ = ∞
      rw [Measure.toOuterMeasure_top]
      exact OuterMeasure.top_apply (@univ_nonempty X hX)
    rw [htop, ENNReal.top_sub (measure_ne_top ν univ)]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have htop : (⊤ : Measure X) = 0 := by
      rw [← Measure.measure_univ_eq_zero, eq_empty_of_isEmpty (univ : Set X), measure_empty]
    have hν : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, eq_empty_of_isEmpty (univ : Set X), measure_empty]
    rw [htop, hν, dobrushinCoupling_zero_left, diagonalCoupling_zero]

/-- Dobrushin's coupling plan of any measure `μ` with itself is `μ.diagonalCoupling`. -/
@[simp]
theorem dobrushinCoupling_self (μ : Measure X) :
    dobrushinCoupling μ μ = μ.diagonalCoupling := by
  simp [dobrushinCoupling]

/-- A measure `π` on `X × X` is a **maximal coupling** of `μ` and `ν` if `π` couples `μ` and `ν`
(`TauCeti.IsCoupling π μ ν`) and assigns mass `(μ ⊓ ν) Set.univ` to the diagonal `Set.diagonal X`.
-/
def IsMaximalCoupling (π : Measure (X × X)) (μ ν : Measure X) : Prop :=
  IsCoupling π μ ν ∧ π (diagonal X) = (μ ⊓ ν) univ

/-- Unfolding formula for `ProbabilityTheory.IsMaximalCoupling`. -/
theorem isMaximalCoupling_def (π : Measure (X × X)) (μ ν : Measure X) :
    IsMaximalCoupling π μ ν = (IsCoupling π μ ν ∧ π (diagonal X) = (μ ⊓ ν) univ) := by
  rfl

/-- Defining characterization of `ProbabilityTheory.IsMaximalCoupling`. -/
@[simp, grind =]
theorem isMaximalCoupling_iff {π : Measure (X × X)} {μ ν : Measure X} :
    IsMaximalCoupling π μ ν ↔ IsCoupling π μ ν ∧ π (diagonal X) = (μ ⊓ ν) univ := by
  rfl

/-- Every maximal coupling of `μ` and `ν` is a coupling of `μ` and `ν`. -/
theorem IsMaximalCoupling.isCoupling {π : Measure (X × X)} {μ ν : Measure X}
    (h : IsMaximalCoupling π μ ν) : IsCoupling π μ ν :=
  h.1

/-- The diagonal mass of a maximal coupling of `μ` and `ν` equals `(μ ⊓ ν) Set.univ`. -/
theorem IsMaximalCoupling.measure_diagonal {π : Measure (X × X)} {μ ν : Measure X}
    (h : IsMaximalCoupling π μ ν) : π (diagonal X) = (μ ⊓ ν) univ :=
  h.2

/-- Exchanging coordinates sends a maximal coupling of `μ` and `ν` to a maximal coupling of `ν`
and `μ` whenever the diagonal is measurable. -/
theorem IsMaximalCoupling.swap [MeasurableEq X] {π : Measure (X × X)} {μ ν : Measure X}
    (h : IsMaximalCoupling π μ ν) : IsMaximalCoupling (π.map Prod.swap) ν μ := by
  refine ⟨h.isCoupling.swap, ?_⟩
  rw [Measure.map_apply measurable_swap measurableSet_diagonal, inf_comm]
  have hpre : Prod.swap ⁻¹' (diagonal X) = diagonal X := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hpre, h.measure_diagonal]

end Definitions

/-! ### Jordan–Hahn Overlap Identities and Universal Coupling Inequalities -/

section OverlapFiniteBoth

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma inf_add_jordan_parts :
    (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart = μ ∧
      (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart = ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  obtain ⟨H, hH, hpos, hneg⟩ := j.mutuallySingular
  have hbal : ∀ B, MeasurableSet B → μ B + j.negPart B = ν B + j.posPart B := by
    intro B hB
    have hjs : j.toSignedMeasure B = s B := by
      rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hB,
      Measure.toSignedMeasure_sub_apply hB] at hjs
    have hreal : μ.real B + j.negPart.real B = ν.real B + j.posPart.real B := by linarith
    have hof := congrArg ENNReal.ofReal hreal
    rwa [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal] at hof
  set σ : Measure X := μ.restrict H + ν.restrict Hᶜ
  have hσP : σ + j.posPart = μ := by
    ext A hA
    have h1 := hbal (A ∩ Hᶜ) (hA.inter hH.compl)
    rw [measure_mono_null inter_subset_right hneg, add_zero] at h1
    have h2 : j.posPart A = j.posPart (A ∩ Hᶜ) := by
      rw [← measure_inter_add_sdiff A hH, measure_mono_null inter_subset_right hpos, zero_add,
        Set.sdiff_eq]
    rw [_root_.add_apply, _root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      h2, add_assoc, ← h1, ← Set.sdiff_eq, measure_inter_add_sdiff A hH]
  have hσN : σ + j.negPart = ν := by
    ext A hA
    have h1 := hbal (A ∩ H) (hA.inter hH)
    rw [measure_mono_null inter_subset_right hpos, add_zero] at h1
    have h2 : j.negPart A = j.negPart (A ∩ H) := by
      rw [← measure_inter_add_sdiff A hH, Set.sdiff_eq, measure_mono_null inter_subset_right hneg,
        add_zero]
    rw [_root_.add_apply, _root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      h2, add_right_comm, h1, ← Set.sdiff_eq, measure_inter_add_sdiff A hH]
  have hinf : μ ⊓ ν = σ := by
    refine le_antisymm ?_ (le_inf (hσP ▸ Measure.le_add_right le_rfl)
      (hσN ▸ Measure.le_add_right le_rfl))
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [_root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, ← Set.sdiff_eq,
      ← measure_inter_add_sdiff A hH]
    exact add_le_add (Measure.measure_mono_left inf_le_left _)
      (Measure.measure_mono_left inf_le_right _)
  exact ⟨hinf ▸ hσP, hinf ▸ hσN⟩

/-- **Jordan–Hahn overlap identity (positive part)**: for finite measures `μ` and `ν`, adding the
positive part of the Jordan decomposition of `μ - ν` to the lattice meet `μ ⊓ ν` recovers `μ`. -/
theorem inf_add_toJordanDecomposition_posPart :
    (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart = μ :=
  inf_add_jordan_parts.1

/-- **Jordan–Hahn overlap identity (negative part)**: for finite measures `μ` and `ν`, adding the
negative part of the Jordan decomposition of `μ - ν` to the lattice meet `μ ⊓ ν` recovers `ν`. -/
theorem inf_add_toJordanDecomposition_negPart :
    (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart = ν :=
  inf_add_jordan_parts.2

/-- For finite measures `μ` and `ν`, adding the negative part of the Jordan decomposition of
`μ - ν` to `μ` equals adding its positive part to `ν`. -/
theorem add_toJordanDecomposition_negPart_eq :
    μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  calc μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart
      = (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart +
          (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
        rw [inf_add_toJordanDecomposition_posPart]
    _ = (μ ⊓ ν) + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart +
          (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart :=
        add_right_comm _ _ _
    _ = ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
        rw [inf_add_toJordanDecomposition_negPart]

/-- For finite measures `μ` and `ν`, the residual measure `μ - (μ ⊓ ν)` equals the positive part
of the Jordan decomposition of `μ.toSignedMeasure - ν.toSignedMeasure`. -/
theorem sub_inf_eq_toJordanDecomposition_posPart :
    μ - (μ ⊓ ν) = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  nth_rw 1 [← inf_add_toJordanDecomposition_posPart (μ := μ) (ν := ν)]
  rw [add_comm (μ ⊓ ν), Measure.add_sub_cancel]

/-- For finite measures `μ` and `ν`, the residual measure `ν - (μ ⊓ ν)` equals the negative part
of the Jordan decomposition of `μ.toSignedMeasure - ν.toSignedMeasure`. -/
theorem sub_inf_left_eq_toJordanDecomposition_negPart :
    ν - (μ ⊓ ν) = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  nth_rw 1 [← inf_add_toJordanDecomposition_negPart (μ := μ) (ν := ν)]
  rw [add_comm (μ ⊓ ν), Measure.add_sub_cancel]

/-- For finite measures `μ` and `ν`, the residual measures `μ - (μ ⊓ ν)` and `ν - (μ ⊓ ν)` are
mutually singular. -/
theorem mutuallySingular_sub_inf :
    Measure.MutuallySingular (μ - (μ ⊓ ν)) (ν - (μ ⊓ ν)) := by
  rw [sub_inf_eq_toJordanDecomposition_posPart, sub_inf_left_eq_toJordanDecomposition_negPart]
  exact (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.mutuallySingular

/-- Extended total variation distance between finite measures `μ` and `ν` as the sum of the total
masses of the residual measures `μ - (μ ⊓ ν)` and `ν - (μ ⊓ ν)`. -/
theorem etvDist_eq_sub_inf_univ_add :
    etvDist μ ν = (μ - (μ ⊓ ν)) univ + (ν - (μ ⊓ ν)) univ := by
  rw [etvDist_eq_posPart_univ_add_negPart_univ, ← sub_inf_eq_toJordanDecomposition_posPart,
    ← sub_inf_left_eq_toJordanDecomposition_negPart]

/-- Real-valued total variation distance between finite measures `μ` and `ν` as the sum of the
real total masses of `μ - (μ ⊓ ν)` and `ν - (μ ⊓ ν)`. -/
theorem tvDist_eq_sub_inf_real_univ_add :
    tvDist μ ν = (μ - (μ ⊓ ν)).real univ + (ν - (μ ⊓ ν)).real univ := by
  rw [tvDist, etvDist_eq_sub_inf_univ_add,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def, measureReal_def]

/-- Overlap–total-variation conservation law in `ℝ≥0∞`: for finite measures `μ` and `ν`,
`2 * (μ ⊓ ν) Set.univ + etvDist μ ν = μ Set.univ + ν Set.univ`. -/
theorem two_mul_inf_univ_add_etvDist :
    2 * (μ ⊓ ν) univ + etvDist μ ν = μ univ + ν univ := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hμ : (μ - (μ ⊓ ν)) univ + (μ ⊓ ν) univ = μ univ := by
    rw [← _root_.add_apply, Measure.sub_add_cancel_of_le inf_le_left]
  have hν : (ν - (μ ⊓ ν)) univ + (μ ⊓ ν) univ = ν univ := by
    rw [← _root_.add_apply, Measure.sub_add_cancel_of_le inf_le_right]
  calc
    2 * (μ ⊓ ν) univ + etvDist μ ν =
        ((μ - (μ ⊓ ν)) univ + (μ ⊓ ν) univ) + ((ν - (μ ⊓ ν)) univ + (μ ⊓ ν) univ) := by
      rw [etvDist_eq_sub_inf_univ_add, two_mul]
      ac_rfl
    _ = μ univ + ν univ := by rw [hμ, hν]

/-- Overlap–total-variation conservation law in `ℝ`: for finite measures `μ` and `ν`,
`2 * (μ ⊓ ν).real Set.univ + tvDist μ ν = μ.real Set.univ + ν.real Set.univ`. -/
theorem two_mul_inf_real_univ_add_tvDist :
    2 * (μ ⊓ ν).real univ + tvDist μ ν = μ.real univ + ν.real univ := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have h := congrArg ENNReal.toReal (two_mul_inf_univ_add_etvDist (μ := μ) (ν := ν))
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _))
      (etvDist_ne_top μ ν),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top μ univ) (measure_ne_top ν univ),
    ← measureReal_def, ← tvDist, ← measureReal_def, ← measureReal_def] at h

end OverlapFiniteBoth

section OverlapEqualMass

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]

/-- When `μ` is finite and `μ Set.univ = ν Set.univ`, the residual measures `μ - (μ ⊓ ν)` and
`ν - (μ ⊓ ν)` have equal total mass. -/
theorem sub_inf_univ_eq (h : μ univ = ν univ) :
    (μ - (μ ⊓ ν)) univ = (ν - (μ ⊓ ν)) univ := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [Measure.sub_apply .univ inf_le_left, Measure.sub_apply .univ inf_le_right, h]

/-- When `μ` is finite and `μ Set.univ = ν Set.univ`, `etvDist μ ν` equals twice the total mass of
`μ - (μ ⊓ ν)`. -/
theorem etvDist_eq_two_mul_sub_inf_univ (h : μ univ = ν univ) :
    etvDist μ ν = 2 * (μ - (μ ⊓ ν)) univ := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [etvDist_eq_sub_inf_univ_add, ← sub_inf_univ_eq h, two_mul]

/-- When `μ` is finite and `μ Set.univ = ν Set.univ`, `etvDist μ ν` equals
`2 * (μ Set.univ - (μ ⊓ ν) Set.univ)`. -/
theorem etvDist_eq_two_mul_univ_sub_inf_univ (h : μ univ = ν univ) :
    etvDist μ ν = 2 * (μ univ - (μ ⊓ ν) univ) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [etvDist_eq_two_mul_sub_inf_univ h, Measure.sub_apply .univ inf_le_left]

/-- When `μ` is finite and `μ Set.univ = ν Set.univ`, `tvDist μ ν` equals twice the real total
mass of `μ - (μ ⊓ ν)`. -/
theorem tvDist_eq_two_mul_sub_inf_real_univ (h : μ univ = ν univ) :
    tvDist μ ν = 2 * (μ - (μ ⊓ ν)).real univ := by
  rw [tvDist, etvDist_eq_two_mul_sub_inf_univ h, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    measureReal_def]

/-- When `μ` is finite and `μ Set.univ = ν Set.univ`, `tvDist μ ν` equals
`2 * (μ.real Set.univ - (μ ⊓ ν).real Set.univ)`. -/
theorem tvDist_eq_two_mul_real_univ_sub_inf_real_univ (h : μ univ = ν univ) :
    tvDist μ ν = 2 * (μ.real univ - (μ ⊓ ν).real univ) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [tvDist_eq_two_mul_sub_inf_real_univ h, measureReal_def, Measure.sub_apply .univ inf_le_left,
    ENNReal.toReal_sub_of_le (Measure.measure_mono_left inf_le_left univ) (measure_ne_top μ univ),
    ← measureReal_def, ← measureReal_def]

end OverlapEqualMass

section UniversalCouplingBounds

variable {X : Type*} [MeasurableSpace X]

/-- **Eventwise coupling disagreement bound**: for any coupling `π` of arbitrary measures `μ` and
`ν` on `X` and any measurable set `A`, `μ A ≤ ν A + π (A ×ˢ Aᶜ)`. -/
theorem measure_le_add_measure_prod_compl {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) {A : Set X} (hA : MeasurableSet A) :
    μ A ≤ ν A + π (A ×ˢ Aᶜ) := by
  calc
    μ A = π (A ×ˢ univ) := (hπ.measure_prod_univ hA).symm
    _ ≤ π ((univ ×ˢ A) ∪ (A ×ˢ Aᶜ)) := by
      refine measure_mono fun z hz ↦ ?_
      by_cases hz2 : z.2 ∈ A
      · exact Or.inl ⟨mem_univ z.1, hz2⟩
      · exact Or.inr ⟨hz.1, hz2⟩
    _ ≤ π (univ ×ˢ A) + π (A ×ˢ Aᶜ) := measure_union_le _ _
    _ = ν A + π (A ×ˢ Aᶜ) := by rw [hπ.measure_univ_prod hA]

/-- For any coupling `π` of arbitrary measures `μ` and `ν`, the first marginal of `π` restricted
to `Set.diagonal X` is dominated by `μ`. -/
theorem fst_restrict_diagonal_le_left {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) :
    (π.restrict (diagonal X)).fst ≤ μ := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA), ← hπ.measure_prod_univ hA]
  exact measure_mono fun z hz ↦ ⟨hz.1, mem_univ z.2⟩

/-- For any coupling `π` of arbitrary measures `μ` and `ν`, the first marginal of `π` restricted
to `Set.diagonal X` is dominated by `ν`. -/
theorem fst_restrict_diagonal_le_right {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) :
    (π.restrict (diagonal X)).fst ≤ ν := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA), ← hπ.measure_univ_prod hA]
  exact measure_mono fun z hz ↦ ⟨mem_univ z.1, hz.2 ▸ hz.1⟩

/-- For any coupling `π` of arbitrary measures `μ` and `ν`, the first marginal of `π` restricted
to `Set.diagonal X` is dominated by the lattice meet `μ ⊓ ν`. -/
theorem fst_restrict_diagonal_le_inf {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) :
    (π.restrict (diagonal X)).fst ≤ μ ⊓ ν :=
  le_inf (fst_restrict_diagonal_le_left hπ) (fst_restrict_diagonal_le_right hπ)

/-- **Universal diagonal upper bound**: for any coupling `π` of arbitrary measures `μ` and `ν`,
`π (Set.diagonal X) ≤ (μ ⊓ ν) Set.univ`. -/
theorem measure_diagonal_le_inf_univ {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) :
    π (diagonal X) ≤ (μ ⊓ ν) univ := by
  calc
    π (diagonal X) = (π.restrict (diagonal X)).fst univ := by
      rw [Measure.fst_univ, Measure.restrict_apply_univ]
    _ ≤ (μ ⊓ ν) univ := Measure.measure_mono_left (fst_restrict_diagonal_le_inf hπ) univ

/-- **Universal coupling total-variation bound (`ℝ≥0∞`)**: for any coupling `π` of a finite
measure `μ` and a measure `ν`, `etvDist μ ν ≤ 2 * π (Set.diagonal X)ᶜ`. -/
theorem etvDist_le_two_mul_measure_compl_diagonal {π : Measure (X × X)} {μ ν : Measure X}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    etvDist μ ν ≤ 2 * π (diagonal X)ᶜ := by
  rw [etvDist_le_two_mul_iff hπ.measure_univ_eq]
  intro A hA
  refine (measure_le_add_measure_prod_compl hπ hA).trans (add_le_add_right ?_ _)
  exact measure_mono fun z hz ↦ fun hdiag ↦ hz.2 (hdiag ▸ hz.1)

/-- **Universal coupling total-variation bound (`ℝ`)**: for any coupling `π` of a finite measure
`μ` and a measure `ν`, `tvDist μ ν ≤ 2 * π.real (Set.diagonal X)ᶜ`. -/
theorem tvDist_le_two_mul_measureReal_compl_diagonal {π : Measure (X × X)} {μ ν : Measure X}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    tvDist μ ν ≤ 2 * π.real (diagonal X)ᶜ := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top π _))
    (etvDist_le_two_mul_measure_compl_diagonal hπ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist] at hle

/-- **Random-variable coupling inequality (`ℝ≥0∞`)**: if `ξ` and `η` have laws `μ` and `ν` under
a finite measure `P` on a space `X` with measurable diagonal, then
`etvDist μ ν ≤ 2 * P {ω | ξ ω ≠ η ω}`. -/
theorem etvDist_le_two_mul_measure_ne_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq X]
    {P : Measure Ω} [IsFiniteMeasure P] {ξ η : Ω → X} {μ ν : Measure X}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) :
    etvDist μ ν ≤ 2 * P {ω | ξ ω ≠ η ω} := by
  have : IsFiniteMeasure μ := hξ.isFiniteMeasure_iff.mp ‹_›
  have hπ : IsCoupling (P.map fun ω ↦ (ξ ω, η ω)) μ ν :=
    isCoupling_map_prodMk_of_aemeasurable hξ.aemeasurable hη.aemeasurable hξ.map_eq hη.map_eq
  refine (etvDist_le_two_mul_measure_compl_diagonal hπ).trans_eq ?_
  rw [Measure.map_apply_of_aemeasurable (hξ.aemeasurable.prodMk hη.aemeasurable)
    measurableSet_diagonal.compl]
  rfl

/-- **Random-variable coupling inequality (`ℝ`)**: if `ξ` and `η` have laws `μ` and `ν` under a
finite measure `P` on a space `X` with measurable diagonal, then
`tvDist μ ν ≤ 2 * P.real {ω | ξ ω ≠ η ω}`. -/
theorem tvDist_le_two_mul_measureReal_ne_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq X]
    {P : Measure Ω} [IsFiniteMeasure P] {ξ η : Ω → X} {μ ν : Measure X}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) :
    tvDist μ ν ≤ 2 * P.real {ω | ξ ω ≠ η ω} := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P _))
    (etvDist_le_two_mul_measure_ne_of_hasLaw hξ hη)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist] at hle

end UniversalCouplingBounds

/-! ### Dobrushin Maximal Coupling Optimality and Exact Total Variation Duality -/

section DobrushinCouplingProperties

variable {X : Type*} [MeasurableSpace X]

/-- Without any measurability assumption on `Set.diagonal X`, Dobrushin's plan
`dobrushinCoupling μ ν` couples any finite measure `μ` with any measure `ν` of equal total mass. -/
theorem isCoupling_dobrushinCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    IsCoupling (dobrushinCoupling μ ν) μ ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hadd := (μ ⊓ ν).isCoupling_diagonalCoupling.add
    (isCoupling_inv_smul_prod (sub_inf_univ_eq h))
  rwa [add_comm (μ ⊓ ν), Measure.sub_add_cancel_of_le inf_le_left,
    add_comm (μ ⊓ ν), Measure.sub_add_cancel_of_le inf_le_right] at hadd

/-- **Coordinate-swap symmetry of Dobrushin's plan**: for finite measures `μ` and `ν` of equal
total mass, `dobrushinCoupling ν μ = (dobrushinCoupling μ ν).map Prod.swap`. -/
theorem dobrushinCoupling_swap {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    dobrushinCoupling ν μ = (dobrushinCoupling μ ν).map Prod.swap := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hdiag : ((μ ⊓ ν).diagonalCoupling).map Prod.swap = (μ ⊓ ν).diagonalCoupling := by
    rw [← (μ ⊓ ν).measurePreserving_diagonal.map_eq,
      Measure.map_map measurable_swap (measurable_id'.prodMk measurable_id')]
    rfl
  rw [dobrushinCoupling, dobrushinCoupling, inf_comm ν μ, ← sub_inf_univ_eq h,
    Measure.map_add _ _ measurable_swap, hdiag,
    Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]

/-- Dobrushin's coupling plan of two finite measures is a finite measure. -/
instance instIsFiniteMeasureDobrushinCoupling (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (dobrushinCoupling μ ν) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have : IsFiniteMeasure (μ ⊓ ν).diagonalCoupling := by
    rw [← (μ ⊓ ν).measurePreserving_diagonal.map_eq]
    infer_instance
  rcases eq_or_ne ((μ - (μ ⊓ ν)) univ) 0 with h0 | h0
  · rw [dobrushinCoupling_of_sub_univ_eq_zero h0]
    infer_instance
  · refine ⟨?_⟩
    rw [dobrushinCoupling, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0)) (measure_lt_top _ _)⟩

/-- Dobrushin's coupling plan of two probability measures is a probability measure. -/
instance instIsProbabilityMeasureDobrushinCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (dobrushinCoupling μ ν) :=
  (isCoupling_dobrushinCoupling (by simp)).isProbabilityMeasure

/-- On an arbitrary measurable space `X`, the product `ρ₁.prod ρ₂` of any two mutually singular
measures vanishes on `Set.diagonal X`. -/
theorem prod_diagonal_eq_zero_of_mutuallySingular {ρ₁ ρ₂ : Measure X}
    (h : Measure.MutuallySingular ρ₁ ρ₂) :
    (ρ₁.prod ρ₂) (diagonal X) = 0 := by
  obtain ⟨H, hH, h₁, h₂⟩ := h
  have hsub : diagonal X ⊆ H ×ˢ univ ∪ univ ×ˢ Hᶜ := fun z hz ↦ by
    rw [mem_diagonal_iff] at hz
    by_cases hzH : z.1 ∈ H
    · exact Or.inl ⟨hzH, mem_univ z.2⟩
    · exact Or.inr ⟨mem_univ z.1, hz ▸ hzH⟩
  have hA : (ρ₁.prod ρ₂) (H ×ˢ univ) = 0 := by
    refine nonpos_iff_eq_zero.mp ((Measure.prod_apply_le (hH.prod .univ)).trans ?_)
    have hzero : ∫⁻ x, ρ₂ (Prod.mk x ⁻¹' (H ×ˢ univ)) ∂ρ₁ = 0 := by
      have hae : (fun x ↦ ρ₂ (Prod.mk x ⁻¹' (H ×ˢ univ))) =ᵐ[ρ₁] 0 :=
        measure_mono_null (fun x hx ↦ by by_contra hxH; simp [hxH] at hx) h₁
      rw [lintegral_congr_ae hae]
      simp
    rw [hzero]
  have hB : (ρ₁.prod ρ₂) (univ ×ˢ Hᶜ) = 0 := by
    refine nonpos_iff_eq_zero.mp
      ((Measure.prod_apply_le (MeasurableSet.univ.prod hH.compl)).trans ?_)
    simp [h₂]
  exact nonpos_iff_eq_zero.mp
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hA, hB])))

/-- **Residual product vanishing on the diagonal** (requiring neither Polish/standard Borel
structure nor countability of `X`): for any finite measures `μ` and `ν` on `X`, the product of the
residual measures `μ - (μ ⊓ ν)` and `ν - (μ ⊓ ν)` assigns zero mass to `Set.diagonal X`. -/
theorem sub_inf_prod_diagonal_eq_zero {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) (diagonal X) = 0 :=
  prod_diagonal_eq_zero_of_mutuallySingular mutuallySingular_sub_inf

end DobrushinCouplingProperties

section DobrushinMaximalOptimality

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]

/-- On any measurable space with measurable diagonal, Dobrushin's plan of two finite measures
`μ` and `ν` assigns exact mass `(μ ⊓ ν) Set.univ` to `Set.diagonal X`. -/
@[simp]
theorem dobrushinCoupling_diagonal (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    dobrushinCoupling μ ν (diagonal X) = (μ ⊓ ν) univ := by
  rw [dobrushinCoupling, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    (μ ⊓ ν).diagonalCoupling_apply measurableSet_diagonal, sub_inf_prod_diagonal_eq_zero,
    mul_zero, add_zero]
  simp

/-- Diagonal mass of `dobrushinCoupling μ ν` when `μ` is finite and `μ Set.univ = ν Set.univ`. -/
theorem dobrushinCoupling_diagonal_of_univ_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    dobrushinCoupling μ ν (diagonal X) = (μ ⊓ ν) univ := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  exact dobrushinCoupling_diagonal μ ν

/-- **Dobrushin maximal coupling theorem**: on any measurable space with measurable diagonal,
`dobrushinCoupling μ ν` is a maximal coupling of any finite measures `μ` and `ν` of equal total
mass. -/
theorem isMaximalCoupling_dobrushinCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    IsMaximalCoupling (dobrushinCoupling μ ν) μ ν :=
  ⟨isCoupling_dobrushinCoupling h, dobrushinCoupling_diagonal_of_univ_eq h⟩

/-- Twice the off-diagonal mass of `dobrushinCoupling μ ν` equals `etvDist μ ν` whenever `μ` is
finite and `μ Set.univ = ν Set.univ`. -/
theorem two_mul_dobrushinCoupling_compl_diagonal {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    2 * dobrushinCoupling μ ν (diagonal X)ᶜ = etvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hπ := isCoupling_dobrushinCoupling h
  rw [measure_compl measurableSet_diagonal (measure_ne_top _ _), ← hπ.measure_univ_left,
    dobrushinCoupling_diagonal, etvDist_eq_two_mul_univ_sub_inf_univ h]

/-- Twice the real off-diagonal mass of `dobrushinCoupling μ ν` equals `tvDist μ ν` whenever `μ`
is finite and `μ Set.univ = ν Set.univ`. -/
theorem two_mul_dobrushinCoupling_real_compl_diagonal {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    2 * (dobrushinCoupling μ ν).real (diagonal X)ᶜ = tvDist μ ν := by
  have heq := congrArg ENNReal.toReal (two_mul_dobrushinCoupling_compl_diagonal h)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist] at heq

/-- For any coupling `π` of a finite measure `μ` and a measure `ν` on a space with measurable
diagonal, `π` is maximal if and only if `2 * π (Set.diagonal X)ᶜ = etvDist μ ν`. -/
theorem isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    IsMaximalCoupling π μ ν ↔ 2 * π (diagonal X)ᶜ = etvDist μ ν := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hmass : μ univ = ν univ := hπ.measure_univ_eq
  have hcompl : π (diagonal X)ᶜ = μ univ - π (diagonal X) := by
    rw [measure_compl measurableSet_diagonal (measure_ne_top π _), hπ.measure_univ_left]
  rw [isMaximalCoupling_iff, and_iff_right hπ, hcompl, etvDist_eq_two_mul_univ_sub_inf_univ hmass,
    ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hπ_le : π (diagonal X) ≤ μ univ := hπ.measure_univ_left.symm ▸ measure_mono (subset_univ _)
  have hinf_le : (μ ⊓ ν) univ ≤ μ univ := Measure.measure_mono_left inf_le_left univ
  calc
    π (diagonal X) = μ univ - (μ univ - π (diagonal X)) :=
      (ENNReal.sub_sub_cancel (measure_ne_top μ univ) hπ_le).symm
    _ = μ univ - (μ univ - (μ ⊓ ν) univ) := by rw [h]
    _ = (μ ⊓ ν) univ := ENNReal.sub_sub_cancel (measure_ne_top μ univ) hinf_le

/-- For any coupling `π` of a finite measure `μ` and a measure `ν` on a space with measurable
diagonal, `π` is maximal if and only if `2 * π.real (Set.diagonal X)ᶜ = tvDist μ ν`. -/
theorem isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    IsMaximalCoupling π μ ν ↔ 2 * π.real (diagonal X)ᶜ = tvDist μ ν := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := ⟨hπ.measure_univ_eq ▸ measure_lt_top μ univ⟩
  rw [isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist hπ, ← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top π _)) (etvDist_ne_top μ ν),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← tvDist]

/-- For any coupling `π` of a finite measure `μ` and a measure `ν` on a space with measurable
diagonal, `π` is maximal if and only if it maximizes `σ (Set.diagonal X)` among all couplings `σ`
of `μ` and `ν`. -/
theorem isMaximalCoupling_iff_forall_isCoupling_le {π : Measure (X × X)} {μ ν : Measure X}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    IsMaximalCoupling π μ ν ↔ ∀ σ, IsCoupling σ μ ν → σ (diagonal X) ≤ π (diagonal X) := by
  refine ⟨fun h σ hσ ↦ (measure_diagonal_le_inf_univ hσ).trans_eq h.measure_diagonal.symm,
    fun h ↦ ⟨hπ, le_antisymm (measure_diagonal_le_inf_univ hπ) ?_⟩⟩
  have hdob := isMaximalCoupling_dobrushinCoupling hπ.measure_univ_eq
  exact hdob.measure_diagonal ▸ h (dobrushinCoupling μ ν) hdob.isCoupling

/-- Equivalence between exact `etvDist` attainment and diagonal-mass optimality among couplings. -/
theorem two_mul_compl_diagonal_eq_etvDist_iff_forall_isCoupling_le {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    2 * π (diagonal X)ᶜ = etvDist μ ν ↔
      ∀ σ, IsCoupling σ μ ν → σ (diagonal X) ≤ π (diagonal X) :=
  (isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist hπ).symm.trans
    (isMaximalCoupling_iff_forall_isCoupling_le hπ)

/-- Equivalence between exact `tvDist` attainment and diagonal-mass optimality among couplings. -/
theorem two_mul_real_compl_diagonal_eq_tvDist_iff_forall_isCoupling_le {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    2 * π.real (diagonal X)ᶜ = tvDist μ ν ↔
      ∀ σ, IsCoupling σ μ ν → σ (diagonal X) ≤ π (diagonal X) :=
  (isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist hπ).symm.trans
    (isMaximalCoupling_iff_forall_isCoupling_le hπ)

/-- **Three-way characterization of maximal couplings (`etvDist`)**: for any coupling `π` of a
finite measure `μ` and a measure `ν` on a space with measurable diagonal, the following are
equivalent:
1. `IsMaximalCoupling π μ ν`;
2. `2 * π (Set.diagonal X)ᶜ = etvDist μ ν`;
3. `∀ σ, IsCoupling σ μ ν → σ (Set.diagonal X) ≤ π (Set.diagonal X)`. -/
theorem isMaximalCoupling_tfae {π : Measure (X × X)} {μ ν : Measure X} [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) :
    [IsMaximalCoupling π μ ν,
      2 * π (diagonal X)ᶜ = etvDist μ ν,
      ∀ σ, IsCoupling σ μ ν → σ (diagonal X) ≤ π (diagonal X)].TFAE := by
  tfae_have 1 ↔ 2 := isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist hπ
  tfae_have 1 ↔ 3 := isMaximalCoupling_iff_forall_isCoupling_le hπ
  tfae_finish

/-- **Three-way characterization of maximal couplings (`tvDist`)**: for any coupling `π` of a
finite measure `μ` and a measure `ν` on a space with measurable diagonal, the following are
equivalent:
1. `IsMaximalCoupling π μ ν`;
2. `2 * π.real (Set.diagonal X)ᶜ = tvDist μ ν`;
3. `∀ σ, IsCoupling σ μ ν → σ (Set.diagonal X) ≤ π (Set.diagonal X)`. -/
theorem isMaximalCoupling_tvDist_tfae {π : Measure (X × X)} {μ ν : Measure X} [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) :
    [IsMaximalCoupling π μ ν,
      2 * π.real (diagonal X)ᶜ = tvDist μ ν,
      ∀ σ, IsCoupling σ μ ν → σ (diagonal X) ≤ π (diagonal X)].TFAE := by
  tfae_have 1 ↔ 2 := isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist hπ
  tfae_have 1 ↔ 3 := isMaximalCoupling_iff_forall_isCoupling_le hπ
  tfae_finish

end DobrushinMaximalOptimality

/-! ### Bundled Probability Couplings, Exact Infimum Duality, and Witnesses -/

section ProbabilityDuality

variable {X : Type*} [MeasurableSpace X]

/-- **Bundled Dobrushin probability coupling** of two probability measures `μ` and `ν` on `X`,
packaged as an element of `TauCeti.Coupling μ ν`. -/
def dobrushinProbabilityCoupling (μ ν : ProbabilityMeasure X) : Coupling μ ν :=
  ⟨⟨dobrushinCoupling μ.toMeasure ν.toMeasure, inferInstance⟩,
    isCoupling_dobrushinCoupling (by simp)⟩

/-- Underlying measure coercion of `dobrushinProbabilityCoupling`. -/
@[simp]
theorem coe_dobrushinProbabilityCoupling (μ ν : ProbabilityMeasure X) :
    ((dobrushinProbabilityCoupling μ ν).val : Measure (X × X)) =
      dobrushinCoupling μ.toMeasure ν.toMeasure := by
  rfl

/-- Exchanging coordinates of the bundled Dobrushin coupling gives the bundled Dobrushin coupling
of the swapped pair. -/
@[simp]
theorem swap_dobrushinProbabilityCoupling (μ ν : ProbabilityMeasure X) :
    (dobrushinProbabilityCoupling μ ν).swap = dobrushinProbabilityCoupling ν μ := by
  apply Coupling.ext
  rw [Coupling.coe_swap, ProbabilityMeasure.toMeasure_map, coe_dobrushinProbabilityCoupling,
    coe_dobrushinProbabilityCoupling]
  exact (dobrushinCoupling_swap (by simp)).symm

section MeasurableDiagonal

variable [MeasurableEq X]

/-- The bundled Dobrushin coupling is a maximal coupling of `μ.toMeasure` and `ν.toMeasure`. -/
theorem isMaximalCoupling_dobrushinProbabilityCoupling (μ ν : ProbabilityMeasure X) :
    IsMaximalCoupling ((dobrushinProbabilityCoupling μ ν).val : Measure (X × X))
      μ.toMeasure ν.toMeasure :=
  isMaximalCoupling_dobrushinCoupling (by simp)

/-- `dobrushinProbabilityCoupling μ ν` attains the least off-diagonal `ℝ≥0∞`-mass over all
bundled probability couplings `π : TauCeti.Coupling μ ν`. -/
theorem isLeast_dobrushinProbabilityCoupling_compl_diagonal (μ ν : ProbabilityMeasure X) :
    IsLeast (range fun π : Coupling μ ν ↦ (π.val : Measure (X × X)) (diagonal X)ᶜ)
      (((dobrushinProbabilityCoupling μ ν).val : Measure (X × X)) (diagonal X)ᶜ) := by
  refine ⟨⟨dobrushinProbabilityCoupling μ ν, rfl⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    coe_dobrushinProbabilityCoupling, two_mul_dobrushinCoupling_compl_diagonal (by simp)]
  exact etvDist_le_two_mul_measure_compl_diagonal π.property

/-- `dobrushinProbabilityCoupling μ ν` attains the least off-diagonal real probability over all
bundled probability couplings `π : TauCeti.Coupling μ ν`. -/
theorem isLeast_dobrushinProbabilityCoupling_real_compl_diagonal (μ ν : ProbabilityMeasure X) :
    IsLeast (range fun π : Coupling μ ν ↦ (π.val : Measure (X × X)).real (diagonal X)ᶜ)
      (((dobrushinProbabilityCoupling μ ν).val : Measure (X × X)).real (diagonal X)ᶜ) := by
  refine ⟨⟨dobrushinProbabilityCoupling μ ν, rfl⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  have hle := tvDist_le_two_mul_measureReal_compl_diagonal π.property
  have heq : 2 * ((dobrushinProbabilityCoupling μ ν).val : Measure (X × X)).real (diagonal X)ᶜ =
      tvDist μ.toMeasure ν.toMeasure := by
    rw [coe_dobrushinProbabilityCoupling]
    exact two_mul_dobrushinCoupling_real_compl_diagonal (by simp)
  linarith

/-- **Exact total-variation coupling duality (`ℝ≥0∞`)**: for probability measures `μ` and `ν` on a
space with measurable diagonal,
`etvDist μ.toMeasure ν.toMeasure = 2 * ⨅ π : Coupling μ ν, (π.1 : Measure (X × X)) (diagonal X)ᶜ`.
-/
theorem etvDist_eq_two_mul_iInf_coupling (μ ν : ProbabilityMeasure X) :
    etvDist μ.toMeasure ν.toMeasure =
      2 * ⨅ π : Coupling μ ν, (π.val : Measure (X × X)) (diagonal X)ᶜ := by
  have hleast := isLeast_dobrushinProbabilityCoupling_compl_diagonal μ ν
  have hiInf : (⨅ π : Coupling μ ν, (π.val : Measure (X × X)) (diagonal X)ᶜ) =
      dobrushinCoupling μ.toMeasure ν.toMeasure (diagonal X)ᶜ :=
    le_antisymm (iInf_le _ (dobrushinProbabilityCoupling μ ν))
      (le_iInf fun π ↦ hleast.2 ⟨π, rfl⟩)
  rw [hiInf, two_mul_dobrushinCoupling_compl_diagonal (by simp)]

/-- **Exact total-variation coupling duality (`ℝ`)**: for probability measures `μ` and `ν` on a
space with measurable diagonal,
`tvDist μ.toMeasure ν.toMeasure` equals
`2 * ⨅ π : Coupling μ ν, (π.1 : Measure (X × X)).real (diagonal X)ᶜ`. -/
theorem tvDist_eq_two_mul_iInf_coupling (μ ν : ProbabilityMeasure X) :
    tvDist μ.toMeasure ν.toMeasure =
      2 * ⨅ π : Coupling μ ν, (π.val : Measure (X × X)).real (diagonal X)ᶜ := by
  have hleast := isLeast_dobrushinProbabilityCoupling_real_compl_diagonal μ ν
  have hiInf : (⨅ π : Coupling μ ν, (π.val : Measure (X × X)).real (diagonal X)ᶜ) =
      (dobrushinCoupling μ.toMeasure ν.toMeasure).real (diagonal X)ᶜ := by
    change sInf (range fun π : Coupling μ ν ↦ (π.val : Measure (X × X)).real (diagonal X)ᶜ) = _
    rw [← coe_dobrushinProbabilityCoupling]
    exact le_antisymm (csInf_le ⟨_, hleast.2⟩ hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2)
  rw [hiInf, two_mul_dobrushinCoupling_real_compl_diagonal (by simp)]

end MeasurableDiagonal

end ProbabilityDuality

section Witnesses

variable {X : Type*} [MeasurableSpace X]

private lemma isProbabilityMeasure_two_point (x₀ x₁ : X) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- The independent product of the two-point uniform law
`2⁻¹ • Measure.dirac x₀ + 2⁻¹ • Measure.dirac x₁` with itself is a coupling of that law with
itself. -/
theorem isCoupling_prod_two_point (x₀ x₁ : X) :
    let μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    IsCoupling (μ.prod μ) μ μ := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_two_point x₀ x₁
  exact isCoupling_prod μ μ

section MeasurableDiagonalWitnesses

variable [MeasurableEq X]

/-- For any two points `x₀, x₁ : X`, Dobrushin's coupling plan of the two-point uniform law
`2⁻¹ • Measure.dirac x₀ + 2⁻¹ • Measure.dirac x₁` with itself is maximal. -/
theorem isMaximalCoupling_dobrushinCoupling_two_point (x₀ x₁ : X) :
    let μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    IsMaximalCoupling (dobrushinCoupling μ μ) μ μ := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_two_point x₀ x₁
  exact isMaximalCoupling_dobrushinCoupling rfl

/-- On any space with measurable diagonal and two distinct points `x₀ ≠ x₁`, the independent
coupling `μ.prod μ` of `μ = 2⁻¹ • Measure.dirac x₀ + 2⁻¹ • Measure.dirac x₁` assigns diagonal mass
`2⁻¹`. -/
theorem prod_two_point_diagonal {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    (((2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁).prod
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁)) (diagonal X) = 2⁻¹ := by
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁) :=
    isProbabilityMeasure_two_point x₀ x₁
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_diagonal, mem_diagonal_iff, hne, hne.symm,
    indicator_of_mem, indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one, mul_zero,
    add_zero, zero_add]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- On any space with measurable diagonal and two distinct points `x₀ ≠ x₁`, the independent
coupling `μ.prod μ` of `μ = 2⁻¹ • Measure.dirac x₀ + 2⁻¹ • Measure.dirac x₁` is not maximal. -/
theorem not_isMaximalCoupling_prod_two_point {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    let μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    ¬ IsMaximalCoupling (μ.prod μ) μ μ := by
  intro μ hmax
  have : IsProbabilityMeasure μ := isProbabilityMeasure_two_point x₀ x₁
  have hdiag : (μ.prod μ) (diagonal X) = 2⁻¹ := prod_two_point_diagonal hne
  have hmeet : (μ ⊓ μ) univ = 1 := by simp
  have h21 : (2⁻¹ : ℝ≥0∞) = 1 := hdiag.symm.trans (hmax.measure_diagonal.trans hmeet)
  have hmul := congrArg (2 * ·) h21
  rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul
  exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hmul

/-- Every pair of finite measures of equal total mass on a space with measurable diagonal admits a
maximal coupling. -/
theorem exists_isMaximalCoupling_of_univ_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    ∃ π : Measure (X × X), IsMaximalCoupling π μ ν :=
  ⟨dobrushinCoupling μ ν, isMaximalCoupling_dobrushinCoupling h⟩

/-- On any nontrivial measurable space with measurable diagonal, there exist distinct probability
measures `μ ≠ ν` and a maximal coupling `π` of `μ` and `ν`. -/
theorem exists_isMaximalCoupling [Nontrivial X] :
    ∃ (μ ν : Measure X) (π : Measure (X × X)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧ IsMaximalCoupling π μ ν := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨Measure.dirac x₀, Measure.dirac x₁,
    dobrushinCoupling (Measure.dirac x₀) (Measure.dirac x₁), inferInstance, inferInstance, ?_,
    isMaximalCoupling_dobrushinCoupling (by simp)⟩
  intro heq
  have h1 := congrArg (fun m : Measure X ↦ m {x₀}) heq
  simp [hne.symm] at h1

/-- On any nontrivial measurable space with measurable diagonal, there exist a probability measure
`μ` and a coupling `π` of `μ` with itself that is not a maximal coupling. -/
theorem exists_isCoupling_not_isMaximalCoupling [Nontrivial X] :
    ∃ (μ : Measure X) (π : Measure (X × X)),
      IsProbabilityMeasure μ ∧ IsCoupling π μ μ ∧ ¬ IsMaximalCoupling π μ μ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let μ : Measure X := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  exact ⟨μ, μ.prod μ, isProbabilityMeasure_two_point x₀ x₁, isCoupling_prod_two_point x₀ x₁,
    not_isMaximalCoupling_prod_two_point hne⟩

end MeasurableDiagonalWitnesses

end Witnesses

section BoolWitnesses

/-- Concrete positive witness on `Bool`: Dobrushin's coupling of the uniform Bernoulli law with
itself is maximal. -/
theorem isMaximalCoupling_dobrushinCoupling_bool :
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    IsMaximalCoupling (dobrushinCoupling μ μ) μ μ :=
  isMaximalCoupling_dobrushinCoupling_two_point false true

/-- Concrete negative witness on `Bool`: the independent product coupling of the uniform Bernoulli
law with itself is not maximal. -/
theorem not_isMaximalCoupling_prod_bool :
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    ¬ IsMaximalCoupling (μ.prod μ) μ μ :=
  not_isMaximalCoupling_prod_two_point Bool.false_ne_true

end BoolWitnesses

end ProbabilityTheory
