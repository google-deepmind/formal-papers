module

public import PaperLib.Order.MobiusInversion.SubsetInclusion
public import PaperLib.Topology.Algebra.LawsonSemilattice
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Semicharacter Laplace Transforms and Inversion on Discrete and Open-Compact Semilattices

This module develops the general theory of the Laplace transform of Borel measures on monoids and
topological semilattices via bounded complex semicharacters (`Semicharacter`), together with
inversion formulas in both the discrete and open-compact hit-and-miss settings:

- **Measure Laplace transform (`measureLaplaceTransform`)**: defines
  `measureLaplaceTransform μ ψ = ∫ g, ψ g ∂μ` for a Borel measure `μ` and `ψ : Semicharacter S`,
  with integrability criteria for finite measures and indicator evaluation formulas.
- **Open-compact semicharacters and Borel measurability**: lifts support indicator semicharacters
  to `TopologicalSpace.WithHitMiss (SetSemilattice S)`, proves that every semicharacter on an
  open-compact set semilattice has an open support set and equals its support indicator
  semicharacter (`TopologicalSpace.WithHitMiss.eq_supportIndicatorSemichar`), and establishes Borel
  measurability (`TopologicalSpace.WithHitMiss.measurable_semicharacter`).
- **Discrete weighted semilattice measures and discrete Laplace inversion**: constructs the
  summable set-ring `discreteSummableRing S Φ` and atomic measure `discreteWeightMeasure S Φ`,
  evaluates the Laplace transform on finite sets, proves the discrete Laplace inversion theorem
  (`discrete_laplace_inversion`), and derives the hereditary function Laplace transform and its
  inversion (`functionLaplaceTransform_inversion`), including $C^*$-algebra-valued local
  Hamiltonians on $\mathbb{Z}^n$ (`functionLaplaceTransform_lattice_inversion`).
- **Topological hit-and-miss Laplace inversion and regular measure uniqueness**: establishes the
  iterated difference-operator inversion formula (`topological_laplace_inversion`) for finite
  Borel measures on `WithHitMiss (SetSemilattice S)` and proves that regular Borel measures are
  uniquely determined by their values on the hit-and-miss basis (`measure_eq_of_hitMissSet_eq`)
  and (when finite) by their Laplace transforms (`measure_eq_of_laplaceTransform_eq`).

## Main declarations

- `measureLaplaceTransform`, `measureLaplaceTransform_def`, `measureLaplaceTransform_apply`,
  `IntegrableSemicharacter`, `integrable_semicharacter_of_isFiniteMeasure`,
  `measureLaplaceTransform_eq_of_eq_indicator`, `integrable_indicator_one_iff`.
- `TopologicalSpace.WithHitMiss.supportIndicatorSemichar`,
  `TopologicalSpace.WithHitMiss.supportIndicatorSemichar_apply`,
  `TopologicalSpace.WithHitMiss.supportSet`, `TopologicalSpace.WithHitMiss.isOpen_supportSet`,
  `TopologicalSpace.WithHitMiss.eq_supportIndicatorSemichar`,
  `TopologicalSpace.WithHitMiss.isOpen_subset_setOf`,
  `TopologicalSpace.WithHitMiss.continuous_supportIndicatorSemichar_of_isClopen`,
  `TopologicalSpace.WithHitMiss.measurable_supportIndicatorSemichar`,
  `TopologicalSpace.WithHitMiss.measurable_semicharacter`,
  `TopologicalSpace.WithHitMiss.measureLaplaceTransform_supportIndicatorSemichar`.
- `discreteSummableRing`, `discreteWeightMeasure`, `discreteWeightMeasure_apply`,
  `discreteWeightMeasure_real_of_mem_ring`, `measureLaplaceTransform_discreteWeightMeasure`,
  `discrete_laplace_inversion`, `discrete_laplace_inversion_finset`,
  `functionLaplaceTransform`, `functionLaplaceTransform_inversion`,
  `functionLaplaceTransform_lattice_inversion`.
- `topological_laplace_inversion`, `topological_laplace_inversion_real`,
  `measure_eq_of_hitMissSet_eq`, `measure_eq_of_laplaceTransform_eq`.

## References

* A. R. Mirotin, *On Laplace transform on semitattices*, arXiv:2512.06857 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Semicharacter Laplace transform of Borel measures -/

section GeneralLaplace

variable {S : Type*} [MeasurableSpace S] [Monoid S]

/-- The *Laplace transform* of a measure `μ` on a measurable monoid `S` evaluated at a
semicharacter `ψ : Semicharacter S`, defined as the Bochner integral `∫ g, ψ g ∂μ`. -/
noncomputable def measureLaplaceTransform (μ : Measure S) (ψ : Semicharacter S) : ℂ :=
  ∫ g : S, ψ g ∂μ

/-- Definitional unfolding of `measureLaplaceTransform`. -/
theorem measureLaplaceTransform_def (μ : Measure S) (ψ : Semicharacter S) :
    measureLaplaceTransform μ ψ = ∫ g : S, ψ g ∂μ := rfl

/-- Pointwise evaluation of `measureLaplaceTransform`. -/
@[simp, grind =]
theorem measureLaplaceTransform_apply (μ : Measure S) (ψ : Semicharacter S) :
    measureLaplaceTransform μ ψ = ∫ g : S, ψ g ∂μ := rfl

/-- Admissibility predicate asserting that `ψ : Semicharacter S` is measurable and `μ`-integrable
so that its Laplace transform exists in the sense of Bochner integration. -/
def IntegrableSemicharacter (μ : Measure S) (ψ : Semicharacter S) : Prop :=
  Measurable (ψ : S → ℂ) ∧ Integrable (ψ : S → ℂ) μ

/-- Equivalence characterization of `IntegrableSemicharacter`. -/
theorem integrableSemicharacter_iff (μ : Measure S) (ψ : Semicharacter S) :
    IntegrableSemicharacter μ ψ ↔ Measurable (ψ : S → ℂ) ∧ Integrable (ψ : S → ℂ) μ :=
  Iff.rfl

/-- Every measurable semicharacter is integrable with respect to any finite measure `μ` because
semicharacters are uniformly norm-bounded. -/
theorem integrable_semicharacter_of_isFiniteMeasure (μ : Measure S) [IsFiniteMeasure μ]
    {ψ : Semicharacter S} (hψ : Measurable (ψ : S → ℂ)) :
    Integrable (ψ : S → ℂ) μ := by
  obtain ⟨C, hC⟩ := ψ.bounded
  exact Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all μ hC)

omit [Monoid S] in
/-- A measurable indicator function `E.indicator (fun _ ↦ (1 : ℂ))` is `μ`-integrable if and
only if `μ E < ⊤`. -/
theorem integrable_indicator_one_iff (μ : Measure S) {E : Set S} (hE : MeasurableSet E) :
    Integrable (E.indicator fun _ ↦ (1 : ℂ)) μ ↔ μ E < ⊤ := by
  rw [integrable_indicator_iff hE]
  simp

/-- If `(ψ : S → ℂ)` agrees with the indicator of a measurable set `E`, then
`measureLaplaceTransform μ ψ = ((μ.real E : ℝ) : ℂ)`. -/
theorem measureLaplaceTransform_eq_of_eq_indicator (μ : Measure S) {ψ : Semicharacter S}
    {E : Set S} (hE : MeasurableSet E)
    (hψ : (ψ : S → ℂ) = E.indicator fun _ ↦ (1 : ℂ)) :
    measureLaplaceTransform μ ψ = ((μ.real E : ℝ) : ℂ) := by
  rw [measureLaplaceTransform_apply, hψ, integral_indicator hE, setIntegral_const,
    Complex.real_smul, mul_one]

/-- Evaluation of `measureLaplaceTransform` at the identity semicharacter `1` on a commutative
monoid. -/
theorem measureLaplaceTransform_one {M : Type*} [MeasurableSpace M] [CommMonoid M]
    (μ : Measure M) :
    measureLaplaceTransform μ (1 : Semicharacter M) = ((μ.real Set.univ : ℝ) : ℂ) := by
  refine measureLaplaceTransform_eq_of_eq_indicator μ MeasurableSet.univ ?_
  ext x
  simp

end GeneralLaplace

/-! ### 2. Open-compact semicharacters and Borel measurability -/

namespace TopologicalSpace.WithHitMiss

section SupportSemichar

variable {M : Type*} (S : Set (Set M)) [IsUnionSemilattice S]

/-- Lift of `SetSemilattice.supportIndicatorSemichar S X` to
`TopologicalSpace.WithHitMiss (SetSemilattice S)`. -/
noncomputable def supportIndicatorSemichar (X : Set M) :
    Semicharacter (WithHitMiss (SetSemilattice S)) :=
  Semicharacter.ofIdempotentMonoidHom
    { toFun := fun A ↦ SetSemilattice.supportIndicatorSemichar S X (ofHitMiss A)
      map_one' := by
        change SetSemilattice.supportIndicatorSemichar S X (1 : SetSemilattice S) = 1
        exact Semicharacter.map_one _
      map_mul' := fun A B ↦ by
        change SetSemilattice.supportIndicatorSemichar S X (ofHitMiss A * ofHitMiss B) =
          SetSemilattice.supportIndicatorSemichar S X (ofHitMiss A) *
            SetSemilattice.supportIndicatorSemichar S X (ofHitMiss B)
        exact Semicharacter.map_mul _ _ _ }
    (fun A ↦ ofHitMiss.injective (SetSemilattice.isIdempotentElem (ofHitMiss A)))

/-- Definitional unfolding of `TopologicalSpace.WithHitMiss.supportIndicatorSemichar`. -/
theorem supportIndicatorSemichar_def (X : Set M) (A : WithHitMiss (SetSemilattice S)) :
    supportIndicatorSemichar S X A =
      SetSemilattice.supportIndicatorSemichar S X (ofHitMiss A) := rfl

/-- Pointwise evaluation of `TopologicalSpace.WithHitMiss.supportIndicatorSemichar`. -/
@[simp, grind =]
theorem supportIndicatorSemichar_apply (X : Set M) (A : WithHitMiss (SetSemilattice S))
    [Decidable ((A : Set M) ⊆ X)] :
    supportIndicatorSemichar S X A = if (A : Set M) ⊆ X then 1 else 0 := by
  rw [supportIndicatorSemichar_def, SetSemilattice.supportIndicatorSemichar_apply]

/-- Indicator-function representation of `TopologicalSpace.WithHitMiss.supportIndicatorSemichar`. -/
theorem coe_supportIndicatorSemichar_eq_indicator (X : Set M) :
    (supportIndicatorSemichar S X : WithHitMiss (SetSemilattice S) → ℂ) =
      Set.indicator {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ X}
        fun _ ↦ (1 : ℂ) := by
  classical
  ext A
  simp [Set.indicator_apply]

end SupportSemichar

section SupportSet

variable {M : Type*} {S : Set (Set M)} [IsUnionSemilattice S]

/-- The *support set* of a semicharacter `ψ` on `WithHitMiss (SetSemilattice S)`, defined as the
union of all `A ∈ S` satisfying `ψ A = 1`. -/
def supportSet (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) : Set M :=
  {x : M | ∃ A : WithHitMiss (SetSemilattice S), x ∈ (A : Set M) ∧ ψ A = 1}

/-- Definitional unfolding of `TopologicalSpace.WithHitMiss.supportSet`. -/
theorem supportSet_def (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) :
    supportSet ψ =
      {x : M | ∃ A : WithHitMiss (SetSemilattice S), x ∈ (A : Set M) ∧ ψ A = 1} := rfl

/-- Membership characterization for `TopologicalSpace.WithHitMiss.supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) (x : M) :
    x ∈ supportSet ψ ↔ ∃ A : WithHitMiss (SetSemilattice S), x ∈ (A : Set M) ∧ ψ A = 1 :=
  Iff.rfl

/-- The support set of `supportIndicatorSemichar S X` is contained in `X`. -/
theorem supportSet_supportIndicatorSemichar_subset (X : Set M) :
    supportSet (supportIndicatorSemichar S X) ⊆ X := by
  classical
  rintro x ⟨A, hxA, hψ⟩
  rw [supportIndicatorSemichar_apply] at hψ
  split_ifs at hψ with hsub
  · exact hsub hxA
  · exact False.elim (zero_ne_one hψ)

end SupportSet

section OpenCompactSemichar

variable {M : Type*} [TopologicalSpace M] {S : Set (Set M)}

/-- For any open subset `U ⊆ M`, the downward family `{A : WithHitMiss (SetSemilattice S) | A ⊆ U}`
coincides with the basic hit-and-miss set `hitMissSet S Uᶜ Fin.elim0` and is therefore open. -/
theorem isOpen_subset_setOf {U : Set M} (hU : IsOpen U) :
    IsOpen {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ U} := by
  have heq : {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ U} =
      hitMissSet S Uᶜ Fin.elim0 := by
    ext A
    simp [Set.disjoint_compl_right_iff_subset]
  rw [heq]
  exact isOpen_hitMissSet hU.isClosed_compl (fun i ↦ Fin.elim0 i)

/-- On an open-compact semilattice `S`, the support set of every semicharacter `ψ` on
`WithHitMiss (SetSemilattice S)` is open in `M`. -/
theorem isOpen_supportSet [IsOpenCompactSemilattice M S]
    (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) :
    IsOpen (supportSet ψ) := by
  have hunion : supportSet ψ =
      ⋃ A ∈ {A : WithHitMiss (SetSemilattice S) | ψ A = 1}, (A : Set M) := by
    ext x
    simp [supportSet_def, and_comm]
  rw [hunion]
  exact isOpen_biUnion fun A _ ↦ IsOpenCompactSemilattice.isOpen_of_mem A.coe_mem

/-- Every semicharacter on an open-compact semilattice `S` coincides with
`supportIndicatorSemichar S (supportSet ψ)`. -/
theorem eq_supportIndicatorSemichar [IsOpenCompactSemilattice M S]
    (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) :
    ψ = supportIndicatorSemichar S (supportSet ψ) := by
  classical
  ext A
  rw [supportIndicatorSemichar_apply]
  have hiff : (A : Set M) ⊆ supportSet ψ ↔ ψ A = 1 := by
    refine ⟨fun hsub ↦ ?_, fun hA1 x hxA ↦ ⟨A, hxA, hA1⟩⟩
    have hAcomp : IsCompact (A : Set M) := IsOpenCompactSemilattice.isCompact_of_mem A.coe_mem
    have hcov : ∀ x : (A : Set M),
        ∃ B : WithHitMiss (SetSemilattice S), x.val ∈ (B : Set M) ∧ ψ B = 1 :=
      fun x ↦ hsub x.property
    choose B hxB hψB using hcov
    obtain ⟨t, ht⟩ := hAcomp.elim_finite_subcover
      (fun x : (A : Set M) ↦ (B x : Set M))
      (fun x ↦ IsOpenCompactSemilattice.isOpen_of_mem (B x).coe_mem)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
    let Btot : WithHitMiss (SetSemilattice S) := t.sup B
    have hBtot_one : ψ Btot = 1 := by
      have hgen : ∀ u : Finset (A : Set M), ψ (u.sup B) = 1 := by
        intro u
        induction u using Finset.induction_on with
        | empty => exact ψ.map_one
        | insert a u _ ih =>
            rw [Finset.sup_insert]
            change ψ (B a * u.sup B) = 1
            rw [ψ.map_mul, hψB a, ih, mul_one]
      exact hgen t
    have hcoe_sup : ∀ u : Finset (A : Set M),
        ((u.sup B : WithHitMiss (SetSemilattice S)) : Set M) = ⋃ x ∈ u, (B x : Set M) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u _ ih =>
          rw [Finset.sup_insert, coe_sup_withHitMiss, ih]
          ext y
          simp
    have hAB : A ≤ Btot := by
      rw [← ofHitMiss_le_ofHitMiss, SetSemilattice.le_iff]
      rw [hcoe_sup t]
      exact ht
    have hmul : A * Btot = Btot := sup_eq_right.mpr hAB
    calc
      ψ A = ψ A * 1 := (mul_one (ψ A)).symm
      _ = ψ A * ψ Btot := by rw [hBtot_one]
      _ = ψ (A * Btot) := (ψ.map_mul A Btot).symm
      _ = ψ Btot := by rw [hmul]
      _ = 1 := hBtot_one
  have hidem : IsIdempotentElem A :=
    ofHitMiss.injective (SetSemilattice.isIdempotentElem (ofHitMiss A))
  rcases ψ.eq_zero_or_one_of_isIdempotentElem hidem with h0 | h1
  · have hn : ¬ ((A : Set M) ⊆ supportSet ψ) := fun hsub ↦
      zero_ne_one (h0.symm.trans (hiff.mp hsub))
    simp [h0, hn]
  · simp [h1, hiff.mpr h1]

/-- For every open subset `U ⊆ M`, `supportIndicatorSemichar S U` is Borel measurable on
`WithHitMiss (SetSemilattice S)`. -/
theorem measurable_supportIndicatorSemichar [IsUnionSemilattice S]
    [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [OpensMeasurableSpace (WithHitMiss (SetSemilattice S))]
    {U : Set M} (hU : IsOpen U) :
    Measurable (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) := by
  rw [coe_supportIndicatorSemichar_eq_indicator]
  exact measurable_const.indicator (isOpen_subset_setOf hU).measurableSet

/-- For every clopen subset `U ⊆ M`, `supportIndicatorSemichar S U` is continuous on
`WithHitMiss (SetSemilattice S)`. -/
theorem continuous_supportIndicatorSemichar_of_isClopen [IsUnionSemilattice S]
    {U : Set M} (hU : IsClopen U) :
    Continuous (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) := by
  rw [continuous_def]
  intro W _
  let U₁ : Set (WithHitMiss (SetSemilattice S)) := hitMissSet S Uᶜ Fin.elim0
  let U₀ : Set (WithHitMiss (SetSemilattice S)) := hitMissSet S ∅ ![Uᶜ]
  have hU₁ : IsOpen U₁ := isOpen_hitMissSet hU.isOpen.isClosed_compl (fun i ↦ Fin.elim0 i)
  have hU₀ : IsOpen U₀ :=
    isOpen_hitMissSet isClosed_empty
      (fun i ↦ by fin_cases i; exact ⟨hU.isOpen.isClosed_compl, hU.isClosed.isOpen_compl⟩)
  have hU₁_eq : U₁ = {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ U} := by
    ext A
    simp [U₁, Set.disjoint_compl_right_iff_subset]
  have hU₀_eq : U₀ = {A : WithHitMiss (SetSemilattice S) | ¬ ((A : Set M) ⊆ U)} := by
    ext A
    simp [U₀, Set.not_subset, Set.Nonempty]
  classical
  by_cases h1 : (1 : ℂ) ∈ W <;> by_cases h0 : (0 : ℂ) ∈ W
  · have hpre :
        (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) ⁻¹' W = Set.univ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, supportIndicatorSemichar_apply]
      split_ifs <;> assumption
    rw [hpre]
    exact isOpen_univ
  · have hpre :
        (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) ⁻¹' W = U₁ := by
      rw [hU₁_eq]
      ext A
      simp only [Set.mem_preimage, mem_ofPred_eq, supportIndicatorSemichar_apply]
      split_ifs with hsub
      · simp [h1, hsub]
      · simp [h0, hsub]
    rw [hpre]
    exact hU₁
  · have hpre :
        (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) ⁻¹' W = U₀ := by
      rw [hU₀_eq]
      ext A
      simp only [Set.mem_preimage, mem_ofPred_eq, supportIndicatorSemichar_apply]
      split_ifs with hsub
      · simp [h1, hsub]
      · simp [h0, hsub]
    rw [hpre]
    exact hU₀
  · have hpre :
        (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) ⁻¹' W = ∅ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        supportIndicatorSemichar_apply]
      split_ifs <;> assumption
    rw [hpre]
    exact isOpen_empty

/-- Every semicharacter on an open-compact semilattice `S` is Borel measurable on
`WithHitMiss (SetSemilattice S)`. -/
theorem measurable_semicharacter [IsOpenCompactSemilattice M S]
    [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [OpensMeasurableSpace (WithHitMiss (SetSemilattice S))]
    (ψ : Semicharacter (WithHitMiss (SetSemilattice S))) :
    Measurable (ψ : WithHitMiss (SetSemilattice S) → ℂ) := by
  rw [eq_supportIndicatorSemichar ψ]
  exact measurable_supportIndicatorSemichar (isOpen_supportSet ψ)

/-- Evaluation of `measureLaplaceTransform` at `supportIndicatorSemichar S U` for an open set
`U ⊆ M`. -/
theorem measureLaplaceTransform_supportIndicatorSemichar [IsUnionSemilattice S]
    [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [OpensMeasurableSpace (WithHitMiss (SetSemilattice S))]
    (μ : Measure (WithHitMiss (SetSemilattice S))) {U : Set M} (hU : IsOpen U) :
    measureLaplaceTransform μ (supportIndicatorSemichar S U) =
      ((μ.real {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ U} : ℝ) : ℂ) :=
  measureLaplaceTransform_eq_of_eq_indicator μ (isOpen_subset_setOf hU).measurableSet
    (coe_supportIndicatorSemichar_eq_indicator S U)

/-- For any finite Borel measure `μ` on `WithHitMiss (SetSemilattice S)` and any open `U ⊆ M`,
`supportIndicatorSemichar S U` is `μ`-integrable. -/
theorem integrable_supportIndicatorSemichar_of_isFiniteMeasure [IsUnionSemilattice S]
    [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [OpensMeasurableSpace (WithHitMiss (SetSemilattice S))]
    (μ : Measure (WithHitMiss (SetSemilattice S))) [IsFiniteMeasure μ]
    {U : Set M} (hU : IsOpen U) :
    Integrable (supportIndicatorSemichar S U : WithHitMiss (SetSemilattice S) → ℂ) μ :=
  integrable_semicharacter_of_isFiniteMeasure μ (measurable_supportIndicatorSemichar hU)

end OpenCompactSemichar

end TopologicalSpace.WithHitMiss

/-! ### 3. Discrete weighted semilattice measures and discrete Laplace inversion -/

section DiscreteInversion

/-- Indicator-function representation of `SetSemilattice.supportIndicatorSemichar`. -/
theorem SetSemilattice.coe_supportIndicatorSemichar_eq_indicator {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] (X : Set M) :
    (SetSemilattice.supportIndicatorSemichar S X : SetSemilattice S → ℂ) =
      Set.indicator {A : SetSemilattice S | (A : Set M) ⊆ X} fun _ ↦ (1 : ℂ) := by
  classical
  ext A
  simp [Set.indicator_apply]

/-- The ring `discreteSummableRing S Φ` of families `𝒜 ⊆ SetSemilattice S` consisting of finite
subsets of `M` on which the non-negative weight `Φ : SetSemilattice S → ℝ` is summable. -/
def discreteSummableRing {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ) :
    Set (Set (SetSemilattice S)) :=
  {𝒜 : Set (SetSemilattice S) |
    (∀ A ∈ 𝒜, (A : Set M).Finite) ∧ Summable (fun A : 𝒜 ↦ Φ A)}

/-- Definitional unfolding of `discreteSummableRing`. -/
theorem discreteSummableRing_def {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ) :
    discreteSummableRing S Φ =
      {𝒜 : Set (SetSemilattice S) |
        (∀ A ∈ 𝒜, (A : Set M).Finite) ∧ Summable (fun A : 𝒜 ↦ Φ A)} := rfl

/-- Membership characterization for `discreteSummableRing`. -/
@[simp, grind =]
theorem mem_discreteSummableRing_iff {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ)
    (𝒜 : Set (SetSemilattice S)) :
    𝒜 ∈ discreteSummableRing S Φ ↔
      (∀ A ∈ 𝒜, (A : Set M).Finite) ∧ Summable (fun A : 𝒜 ↦ Φ A) := Iff.rfl

/-- The empty family belongs to `discreteSummableRing S Φ`. -/
theorem empty_mem_discreteSummableRing {M : Type*} (S : Set (Set M))
    (Φ : SetSemilattice S → ℝ) :
    (∅ : Set (SetSemilattice S)) ∈ discreteSummableRing S Φ :=
  ⟨fun _ h ↦ False.elim h, Set.finite_empty.summable _⟩

/-- Downward monotonicity of `discreteSummableRing S Φ`. -/
theorem subset_mem_discreteSummableRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)} (hsub : 𝒜₁ ⊆ 𝒜₂)
    (h₂ : 𝒜₂ ∈ discreteSummableRing S Φ) : 𝒜₁ ∈ discreteSummableRing S Φ := by
  rw [discreteSummableRing_def] at h₂ ⊢
  exact ⟨fun A hA ↦ h₂.1 A (hsub hA), h₂.2.comp_injective (Set.inclusion_injective hsub)⟩

/-- `discreteSummableRing S Φ` is closed under set difference. -/
theorem sdiff_mem_discreteSummableRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ discreteSummableRing S Φ) : 𝒜₁ \ 𝒜₂ ∈ discreteSummableRing S Φ :=
  subset_mem_discreteSummableRing Set.sdiff_subset h₁

/-- `discreteSummableRing S Φ` is closed under binary intersection. -/
theorem inter_mem_discreteSummableRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ discreteSummableRing S Φ) : 𝒜₁ ∩ 𝒜₂ ∈ discreteSummableRing S Φ :=
  subset_mem_discreteSummableRing Set.inter_subset_left h₁

/-- When `Φ` is non-negative, `discreteSummableRing S Φ` is closed under binary union. -/
theorem union_mem_discreteSummableRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ discreteSummableRing S Φ) (h₂ : 𝒜₂ ∈ discreteSummableRing S Φ) :
    𝒜₁ ∪ 𝒜₂ ∈ discreteSummableRing S Φ := by
  classical
  rw [discreteSummableRing_def] at h₁ h₂ ⊢
  refine ⟨fun A hA ↦ hA.elim (h₁.1 A) (h₂.1 A), ?_⟩
  refine summable_of_sum_le (fun x ↦ hΦ x.val)
    (c := (∑' a : 𝒜₁, Φ a.val) + (∑' a : 𝒜₂, Φ a.val)) fun t ↦ ?_
  let t₁ := t.filter fun x ↦ x.val ∈ 𝒜₁
  let t₂ := t.filter fun x ↦ x.val ∉ 𝒜₁
  have hsplit : ∑ x ∈ t, Φ x.val = (∑ x ∈ t₁, Φ x.val) + ∑ x ∈ t₂, Φ x.val :=
    (Finset.sum_filter_add_sum_filter_not t (fun x ↦ x.val ∈ 𝒜₁) (fun x ↦ Φ x.val)).symm
  have hs₁ : ∑ x ∈ t₁, Φ x.val ≤ ∑' a : 𝒜₁, Φ a.val := by
    let g : t₁ → 𝒜₁ := fun x ↦ ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (Subtype.ext (by simpa [g] using hxy))
    rw [← Finset.sum_coe_sort t₁ (fun x ↦ Φ x.val),
      ← Finset.sum_image (f := fun a : 𝒜₁ ↦ Φ a.val) (s := Finset.univ)
        (fun x _ y _ h ↦ hg h)]
    exact h₁.2.sum_le_tsum _ fun a _ ↦ hΦ a.val
  have hs₂ : ∑ x ∈ t₂, Φ x.val ≤ ∑' a : 𝒜₂, Φ a.val := by
    let g : t₂ → 𝒜₂ := fun x ↦
      ⟨x.val.val, (x.val.property).resolve_left (Finset.mem_filter.mp x.property).2⟩
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (Subtype.ext (by simpa [g] using hxy))
    rw [← Finset.sum_coe_sort t₂ (fun x ↦ Φ x.val),
      ← Finset.sum_image (f := fun a : 𝒜₂ ↦ Φ a.val) (s := Finset.univ)
        (fun x _ y _ h ↦ hg h)]
    exact h₂.2.sum_le_tsum _ fun a _ ↦ hΦ a.val
  rw [hsplit]
  exact add_le_add hs₁ hs₂

/-- Atomic Borel measure `discreteWeightMeasure S Φ` on `SetSemilattice S` assigning mass
`ENNReal.ofReal (Φ A)` to each singleton `{A}`. -/
noncomputable def discreteWeightMeasure {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] (Φ : SetSemilattice S → ℝ) :
    Measure (SetSemilattice S) :=
  Measure.sum fun A : SetSemilattice S ↦ ENNReal.ofReal (Φ A) • Measure.dirac A

/-- Definitional unfolding of `discreteWeightMeasure`. -/
theorem discreteWeightMeasure_def {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] (Φ : SetSemilattice S → ℝ) :
    discreteWeightMeasure S Φ =
      Measure.sum fun A : SetSemilattice S ↦ ENNReal.ofReal (Φ A) • Measure.dirac A := rfl

/-- Evaluation of `discreteWeightMeasure S Φ` on any measurable family `𝒜`. -/
theorem discreteWeightMeasure_apply {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)]
    (Φ : SetSemilattice S → ℝ) {𝒜 : Set (SetSemilattice S)} (h𝒜 : MeasurableSet 𝒜) :
    discreteWeightMeasure S Φ 𝒜 = ∑' A : 𝒜, ENNReal.ofReal (Φ A.val) := by
  classical
  rw [discreteWeightMeasure_def, Measure.sum_apply _ h𝒜]
  have hterm : ∀ A : SetSemilattice S,
      (ENNReal.ofReal (Φ A) • Measure.dirac A) 𝒜 =
        𝒜.indicator (fun x ↦ ENNReal.ofReal (Φ x)) A := fun A ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ h𝒜, Set.indicator_apply,
      Set.indicator_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  exact (tsum_subtype 𝒜 (fun A ↦ ENNReal.ofReal (Φ A))).symm

/-- Any measurable family `𝒜 ∈ discreteSummableRing S Φ` has finite `discreteWeightMeasure S Φ`
measure. -/
theorem discreteWeightMeasure_ne_top_of_mem_ring {M : Type*} {S : Set (Set M)}
    [MeasurableSpace (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)}
    (h𝒜m : MeasurableSet 𝒜) (h𝒜 : 𝒜 ∈ discreteSummableRing S Φ) :
    discreteWeightMeasure S Φ 𝒜 ≠ ⊤ := by
  rw [discreteSummableRing_def] at h𝒜
  have hnonneg : ∀ A : 𝒜, 0 ≤ Φ A.val := fun A ↦ hΦ A.val
  rw [discreteWeightMeasure_apply S Φ h𝒜m, ← ENNReal.ofReal_tsum_of_nonneg hnonneg h𝒜.2]
  exact ENNReal.ofReal_ne_top

/-- Real-valued measure `(discreteWeightMeasure S Φ).real 𝒜` on any measurable family
`𝒜 ∈ discreteSummableRing S Φ`. -/
theorem discreteWeightMeasure_real_of_mem_ring {M : Type*} {S : Set (Set M)}
    [MeasurableSpace (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)}
    (h𝒜m : MeasurableSet 𝒜) (h𝒜 : 𝒜 ∈ discreteSummableRing S Φ) :
    (discreteWeightMeasure S Φ).real 𝒜 = ∑' A : 𝒜, Φ A.val := by
  rw [discreteSummableRing_def] at h𝒜
  have hnonneg : ∀ A : 𝒜, 0 ≤ Φ A.val := fun A ↦ hΦ A.val
  rw [Measure.real, discreteWeightMeasure_apply S Φ h𝒜m,
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg h𝒜.2,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

/-- For any finite subset `X : Set M`, the downward section `{A : SetSemilattice S | A ⊆ X}` is
finite. -/
theorem finite_downwardSection {M : Type*} (S : Set (Set M)) {X : Set M} (hX : X.Finite) :
    {A : SetSemilattice S | (A : Set M) ⊆ X}.Finite := by
  refine Set.Finite.of_finite_image (hX.powerset.subset ?_) SetSemilattice.coe_injective.injOn
  rintro _ ⟨A, hAX, rfl⟩
  exact hAX

/-- For any finite subset `X : Set M` and non-negative weight `Φ`, the downward section
`{A : SetSemilattice S | A ⊆ X}` belongs to `discreteSummableRing S Φ`. -/
theorem downwardSection_mem_discreteSummableRing {M : Type*} (S : Set (Set M))
    (Φ : SetSemilattice S → ℝ) {X : Set M} (hX : X.Finite) :
    {A : SetSemilattice S | (A : Set M) ⊆ X} ∈ discreteSummableRing S Φ :=
  ⟨fun _ hA ↦ hX.subset hA, (finite_downwardSection S hX).summable Φ⟩

/-- For any finite subset `X : Set M` and non-negative weight `Φ`, the support indicator
semicharacter `SetSemilattice.supportIndicatorSemichar S X` is integrable against
`discreteWeightMeasure S Φ`. -/
theorem integrable_supportIndicatorSemichar_discreteWeightMeasure {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {X : Set M} (hX : X.Finite) :
    Integrable (SetSemilattice.supportIndicatorSemichar S X : SetSemilattice S → ℂ)
      (discreteWeightMeasure S Φ) := by
  have h𝒜fin : {A : SetSemilattice S | (A : Set M) ⊆ X}.Finite := finite_downwardSection S hX
  rw [SetSemilattice.coe_supportIndicatorSemichar_eq_indicator,
    integrable_indicator_one_iff _ h𝒜fin.measurableSet]
  exact (discreteWeightMeasure_ne_top_of_mem_ring hΦ h𝒜fin.measurableSet
    (downwardSection_mem_discreteSummableRing S Φ hX)).lt_top

/-- Evaluates `measureLaplaceTransform (discreteWeightMeasure S Φ)` at
`SetSemilattice.supportIndicatorSemichar S (X : Set M)` for any `X : Finset M` as a finite sum
over `Y ∈ X.powerset` with `(Y : Set M) ∈ S`. -/
theorem measureLaplaceTransform_discreteWeightMeasure {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (X : Finset M) :
    measureLaplaceTransform (discreteWeightMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      ∑ Y ∈ X.powerset,
        @dite ℂ ((Y : Set M) ∈ S) (Classical.propDecidable _)
          (fun hY ↦ ((Φ ⟨Y, hY⟩ : ℝ) : ℂ)) (fun _ ↦ 0) := by
  classical
  let 𝒜 : Set (SetSemilattice S) := {A : SetSemilattice S | (A : Set M) ⊆ (X : Set M)}
  have h𝒜fin : 𝒜.Finite := finite_downwardSection S X.finite_toSet
  have h𝒜m : MeasurableSet 𝒜 := h𝒜fin.measurableSet
  have h𝒜ring : 𝒜 ∈ discreteSummableRing S Φ :=
    downwardSection_mem_discreteSummableRing S Φ X.finite_toSet
  rw [measureLaplaceTransform_eq_of_eq_indicator (discreteWeightMeasure S Φ) h𝒜m
      (SetSemilattice.coe_supportIndicatorSemichar_eq_indicator S (X : Set M)),
    discreteWeightMeasure_real_of_mem_ring hΦ h𝒜m h𝒜ring]
  have : Fintype 𝒜 := h𝒜fin.fintype
  rw [tsum_fintype, Complex.ofReal_sum]
  let sF : Finset (Finset M) := X.powerset.filter fun Y : Finset M ↦ (Y : Set M) ∈ S
  trans ∑ Y ∈ sF.attach, ((Φ ⟨Y.val, (Finset.mem_filter.mp Y.property).2⟩ : ℝ) : ℂ)
  · refine Finset.sum_bij
      (fun (A : 𝒜) _ ↦ ⟨(X.finite_toSet.subset A.property).toFinset,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ ?_, ?_⟩⟩)
      (fun A _ ↦ Finset.mem_attach _ _)
      (fun A₁ _ A₂ _ h ↦ ?_)
      (fun Y _ ↦ ?_)
      (fun A _ ↦ ?_)
    · exact A.property ((X.finite_toSet.subset A.property).mem_toFinset.mp hx)
    · have hset : ((X.finite_toSet.subset A.property).toFinset : Set M) = (A.val : Set M) :=
        (X.finite_toSet.subset A.property).coe_toFinset
      rw [hset]
      exact A.val.coe_mem
    · have hset : (A₁.val : Set M) = (A₂.val : Set M) := by
        rw [← (X.finite_toSet.subset A₁.property).coe_toFinset,
          ← (X.finite_toSet.subset A₂.property).coe_toFinset, Subtype.mk.inj h]
      exact Subtype.ext (SetSemilattice.coe_injective hset)
    · obtain ⟨hYX, hYS⟩ := Finset.mem_filter.mp Y.property
      refine ⟨⟨⟨Y.val, hYS⟩, Finset.mem_powerset.mp hYX⟩, Finset.mem_univ _, ?_⟩
      ext x
      simp
    · have hset : ((X.finite_toSet.subset A.property).toFinset : Set M) = (A.val : Set M) :=
        (X.finite_toSet.subset A.property).coe_toFinset
      have hAeq : (⟨_, (by rw [hset]; exact A.val.coe_mem :
          ((X.finite_toSet.subset A.property).toFinset : Set M) ∈ S)⟩ : SetSemilattice S) = A.val :=
        SetSemilattice.coe_injective hset
      rw [hAeq]
  · have hcong :
        (∑ Y ∈ sF.attach, ((Φ ⟨Y.val, (Finset.mem_filter.mp Y.property).2⟩ : ℝ) : ℂ)) =
          ∑ Y ∈ sF.attach,
            @dite ℂ ((Y.val : Set M) ∈ S) (Classical.propDecidable _)
              (fun hY ↦ ((Φ ⟨Y.val, hY⟩ : ℝ) : ℂ)) (fun _ ↦ 0) :=
      Finset.sum_congr rfl fun Y _ ↦
        (dite_eq_left (t := fun hY : (Y.val : Set M) ∈ S ↦ ((Φ ⟨Y.val, hY⟩ : ℝ) : ℂ))
          (Finset.mem_filter.mp Y.property).2).symm
    rw [hcong, Finset.sum_attach sF
      (fun Y ↦ @dite ℂ ((Y : Set M) ∈ S) (Classical.propDecidable _)
        (fun hY ↦ ((Φ ⟨Y, hY⟩ : ℝ) : ℂ)) (fun _ ↦ 0)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs <;> simp

/-- Pointwise **discrete Laplace inversion** on a union semilattice `S`: recovers `(Φ A : ℂ)` for
any finite member `A : SetSemilattice S` via alternating powerset sums of the measure Laplace
transform of `discreteWeightMeasure S Φ`. -/
theorem discrete_laplace_inversion_pointwise {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {A : SetSemilattice S} (hA : (A : Set M).Finite) :
    ∑ X ∈ hA.toFinset.powerset,
        (-1 : ℂ) ^ (hA.toFinset.card + X.card) *
          measureLaplaceTransform (discreteWeightMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      (Φ A : ℂ) := by
  classical
  let P : Finset M → Prop := fun Y ↦ (Y : Set M) ∈ S
  let Ψ : Finset M → ℂ := fun Y ↦
    if hY : (Y : Set M) ∈ S then ((Φ ⟨Y, hY⟩ : ℝ) : ℂ) else 0
  have hPA : P hA.toFinset := by
    change (hA.toFinset : Set M) ∈ S
    rw [hA.coe_toFinset]
    exact A.coe_mem
  have hmob := Finset.sum_powerset_mobius_inversion_filter (R := ℤ) P Ψ hPA
  have hAeq : (⟨(hA.toFinset : Set M), hPA⟩ : SetSemilattice S) = A :=
    SetSemilattice.coe_injective hA.coe_toFinset
  have hΨA : Ψ hA.toFinset = (Φ A : ℂ) := by
    dsimp [Ψ]
    split_ifs with h
    · rw [hAeq]
    · exact False.elim (h hPA)
  rw [hΨA] at hmob
  refine Eq.trans ?_ hmob
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [measureLaplaceTransform_discreteWeightMeasure S hΦ X, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  dsimp [Ψ, P]
  split_ifs <;> simp

/-- **Discrete Laplace Inversion Theorem**: for any non-negative weight `Φ : SetSemilattice S → ℝ`
and any measurable family `𝒜 ∈ discreteSummableRing S Φ`, recovers the complexified measure
`((discreteWeightMeasure S Φ).real 𝒜 : ℂ)` by alternating powerset summation of the Laplace
transform `X ↦ measureLaplaceTransform (discreteWeightMeasure S Φ) (supportIndicatorSemichar S X)`.
-/
theorem discrete_laplace_inversion {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)} (h𝒜m : MeasurableSet 𝒜)
    (h𝒜 : 𝒜 ∈ discreteSummableRing S Φ) :
    ((discreteWeightMeasure S Φ).real 𝒜 : ℂ) =
      ∑' A : 𝒜,
        ∑ X ∈ (((mem_discreteSummableRing_iff S Φ 𝒜).mp h𝒜).1 A.val A.property).toFinset.powerset,
          (-1 : ℂ) ^
              ((((mem_discreteSummableRing_iff S Φ 𝒜).mp h𝒜).1 A.val A.property).toFinset.card +
                  X.card) *
            measureLaplaceTransform (discreteWeightMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set M)) := by
  have hring := (mem_discreteSummableRing_iff S Φ 𝒜).mp h𝒜
  rw [discreteWeightMeasure_real_of_mem_ring hΦ h𝒜m h𝒜]
  exact (Complex.ofRealCLM.map_tsum hring.2).trans
    (tsum_congr fun A ↦ (discrete_laplace_inversion_pointwise S hΦ (hring.1 A.val A.property)).symm)

/-- Finite-family specialization of `discrete_laplace_inversion` over
`𝒜 : Finset (SetSemilattice S)`. -/
theorem discrete_laplace_inversion_finset {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (𝒜 : Finset (SetSemilattice S))
    (h𝒜 : ∀ A ∈ 𝒜, (A : Set M).Finite) :
    ((discreteWeightMeasure S Φ).real (𝒜 : Set (SetSemilattice S)) : ℂ) =
      ∑ A ∈ 𝒜.attach, ∑ X ∈ (h𝒜 A.val A.property).toFinset.powerset,
        (-1 : ℂ) ^ ((h𝒜 A.val A.property).toFinset.card + X.card) *
          measureLaplaceTransform (discreteWeightMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M)) := by
  classical
  have h𝒜m : MeasurableSet (𝒜 : Set (SetSemilattice S)) := 𝒜.finite_toSet.measurableSet
  have h𝒜ring : (𝒜 : Set (SetSemilattice S)) ∈ discreteSummableRing S Φ :=
    ⟨h𝒜, 𝒜.finite_toSet.summable Φ⟩
  rw [discrete_laplace_inversion S hΦ h𝒜m h𝒜ring]
  change (∑' A : {x : SetSemilattice S // x ∈ 𝒜},
      ∑ X ∈ (((mem_discreteSummableRing_iff S Φ (𝒜 : Set (SetSemilattice S))).mp h𝒜ring).1
        A.val A.property).toFinset.powerset,
        (-1 : ℂ) ^ ((((mem_discreteSummableRing_iff S Φ
          (𝒜 : Set (SetSemilattice S))).mp h𝒜ring).1 A.val A.property).toFinset.card + X.card) *
          measureLaplaceTransform (discreteWeightMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M))) = _
  rw [tsum_eq_sum (s := 𝒜.attach) fun A hA ↦ False.elim (hA (Finset.mem_attach 𝒜 A))]

/-- **Function Laplace transform** of `Φ : Finset M → E` on finite subsets `X : Finset M`, given by
`∑ A ∈ X.powerset, Φ A` (agreeing with the measure Laplace transform when the underlying ring is
hereditary). -/
def functionLaplaceTransform {M E : Type*} [AddCommMonoid E] (Φ : Finset M → E)
    (X : Finset M) : E :=
  ∑ A ∈ X.powerset, Φ A

/-- Definitional unfolding of `functionLaplaceTransform`. -/
theorem functionLaplaceTransform_def {M E : Type*} [AddCommMonoid E] (Φ : Finset M → E)
    (X : Finset M) :
    functionLaplaceTransform Φ X = ∑ A ∈ X.powerset, Φ A := rfl

/-- Pointwise evaluation of `functionLaplaceTransform`. -/
@[simp, grind =]
theorem functionLaplaceTransform_apply {M E : Type*} [AddCommMonoid E] (Φ : Finset M → E)
    (X : Finset M) :
    functionLaplaceTransform Φ X = ∑ A ∈ X.powerset, Φ A := rfl

/-- When `S` is hereditary (`∀ ⦃A B⦄, A ∈ S → B ⊆ A → B ∈ S`) and `(X : Set M) ∈ S`, the
measure Laplace transform of `discreteWeightMeasure S Φ` at `X` coincides with
`functionLaplaceTransform Ψ X` for any `Ψ : Finset M → ℂ` extending `Φ` on `S`. -/
theorem measureLaplaceTransform_eq_functionLaplaceTransform_of_hereditary {M : Type*}
    (S : Set (Set M)) [IsUnionSemilattice S]
    (hhered : ∀ ⦃A B : Set M⦄, A ∈ S → B ⊆ A → B ∈ S)
    [MeasurableSpace (SetSemilattice S)] [MeasurableSingletonClass (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) (Ψ : Finset M → ℂ)
    (hΨ : ∀ (Y : Finset M) (hY : (Y : Set M) ∈ S), Ψ Y = ((Φ ⟨Y, hY⟩ : ℝ) : ℂ))
    (X : Finset M) (hX : (X : Set M) ∈ S) :
    measureLaplaceTransform (discreteWeightMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      functionLaplaceTransform Ψ X := by
  classical
  rw [measureLaplaceTransform_discreteWeightMeasure S hΦ X, functionLaplaceTransform_apply]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hYS : (Y : Set M) ∈ S := hhered hX (Finset.mem_powerset.mp hY)
  rw [dite_eq_left hYS, hΨ Y hYS]

/-- **Hereditary function Laplace inversion** in any `R`-module `E`: recovers `Φ A` from
`functionLaplaceTransform Φ` via alternating powerset summation. -/
theorem functionLaplaceTransform_inversion {M E R : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] (Φ : Finset M → E) (A : Finset M) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • functionLaplaceTransform Φ X = Φ A := by
  simp_rw [functionLaplaceTransform_apply]
  exact Finset.sum_powerset_mobius_inversion (R := R) Φ A

/-- **$C^*$-algebraic local Hamiltonian inversion on $\mathbb{Z}^n$**: for an interaction
potential `Φ : Finset (Fin n → ℤ) → 𝒜` taking values in a $C^*$-algebra `𝒜`, the local
Hamiltonian `Λ ↦ functionLaplaceTransform Φ Λ` is inverted by alternating powerset summation. -/
theorem functionLaplaceTransform_lattice_inversion {n : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜]
    (Φ : Finset (Fin n → ℤ) → 𝒜) (Λ : Finset (Fin n → ℤ)) :
    ∑ X ∈ Λ.powerset, (-1 : ℤ) ^ (Λ.card + X.card) • functionLaplaceTransform Φ X = Φ Λ :=
  functionLaplaceTransform_inversion (R := ℤ) Φ Λ

end DiscreteInversion

/-! ### 4. Topological hit-and-miss Laplace inversion and regular measure uniqueness -/

section TopologicalInversion

open TopologicalSpace TopologicalSpace.WithHitMiss

/-- **Topological Hit-and-Miss Laplace Inversion Theorem**: for a finite Borel measure `μ` on
`WithHitMiss (SetSemilattice S)` (where `S` is an open-compact semilattice on `M`), let
`f U = measureLaplaceTransform μ (supportIndicatorSemichar S U)` for `U : Set M` and
`f' K = f Kᶜ`. Then for every basic hit-and-miss set `hitMissSet S F U` (`F` closed and `U i`
clopen), `((μ.real (hitMissSet S F U) : ℝ) : ℂ) = (-1 : ℂ) ^ n * Set.iterDiffOp U f' F`. -/
theorem topological_laplace_inversion {M : Type*} [TopologicalSpace M] {S : Set (Set M)}
    [IsOpenCompactSemilattice M S] [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [BorelSpace (WithHitMiss (SetSemilattice S))]
    (μ : Measure (WithHitMiss (SetSemilattice S))) [IsFiniteMeasure μ]
    {F : Set M} (hF : IsClosed F) {n : ℕ} {U : Fin n → Set M} (hU : ∀ i, IsClopen (U i)) :
    ((μ.real (hitMissSet S F U) : ℝ) : ℂ) =
      (-1 : ℂ) ^ n *
        Set.iterDiffOp U
          (fun K ↦ measureLaplaceTransform μ (supportIndicatorSemichar S Kᶜ)) F := by
  let g : WithHitMiss (SetSemilattice S) → Set M := fun A ↦ (A : Set M)
  let 𝒦 : Set (Set M) := {K : Set M | IsClosed K}
  have h𝒦_union : ∀ ⦃A B : Set M⦄, A ∈ 𝒦 → B ∈ 𝒦 → A ∪ B ∈ 𝒦 :=
    fun _ _ hA hB ↦ hA.union hB
  have h𝒦_meas : ∀ ⦃K : Set M⦄, K ∈ 𝒦 →
      MeasurableSet {A : WithHitMiss (SetSemilattice S) | Disjoint (g A) K} := by
    intro K hK
    have heq : {A : WithHitMiss (SetSemilattice S) | Disjoint (g A) K} =
        {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ Kᶜ} := by
      ext A
      dsimp [g]
      exact Set.subset_compl_iff_disjoint_right.symm
    rw [heq]
    exact (isOpen_subset_setOf hK.isOpen_compl).measurableSet
  have hhit_eq : hitMissSet S F U = Set.hitMissFilter g F U := rfl
  rw [hhit_eq, ofReal_measureReal_hitMissFilter_eq_iterDiffOp μ g 𝒦 h𝒦_union h𝒦_meas
    hF (fun i ↦ (hU i).isClosed)]
  congr 1
  rw [Set.iterDiffOp_eq_sum_powerset (R := ℂ), Set.iterDiffOp_eq_sum_powerset (R := ℂ)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 1
  have hKclosed : IsClosed (F ∪ ⋃ i ∈ J, U i) :=
    hF.union (isClosed_biUnion_finset fun i _ ↦ (hU i).isClosed)
  have hdisj_eq :
      {A : WithHitMiss (SetSemilattice S) | Disjoint (g A) (F ∪ ⋃ i ∈ J, U i)} =
        {A : WithHitMiss (SetSemilattice S) | (A : Set M) ⊆ (F ∪ ⋃ i ∈ J, U i)ᶜ} := by
    ext A
    dsimp [g]
    exact Set.subset_compl_iff_disjoint_right.symm
  rw [hdisj_eq, measureLaplaceTransform_supportIndicatorSemichar μ hKclosed.isOpen_compl]

/-- Real-valued form of `topological_laplace_inversion`. -/
theorem topological_laplace_inversion_real {M : Type*} [TopologicalSpace M] {S : Set (Set M)}
    [IsOpenCompactSemilattice M S] [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [BorelSpace (WithHitMiss (SetSemilattice S))]
    (μ : Measure (WithHitMiss (SetSemilattice S))) [IsFiniteMeasure μ]
    {F : Set M} (hF : IsClosed F) {n : ℕ} {U : Fin n → Set M} (hU : ∀ i, IsClopen (U i)) :
    μ.real (hitMissSet S F U) =
      (-1 : ℝ) ^ n *
        Set.iterDiffOp U
          (fun K ↦ (measureLaplaceTransform μ (supportIndicatorSemichar S Kᶜ)).re) F := by
  have hC := topological_laplace_inversion μ hF hU
  have hre := congrArg Complex.re hC
  have hmap :
      (Set.iterDiffOp U
          (fun K ↦ measureLaplaceTransform μ (supportIndicatorSemichar S Kᶜ)) F).re =
        Set.iterDiffOp U
          (fun K ↦ (measureLaplaceTransform μ (supportIndicatorSemichar S Kᶜ)).re) F :=
    Set.map_iterDiffOp Complex.re Complex.sub_re U _ F
  rw [Complex.ofReal_re, Complex.mul_re, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hmap] at hre
  exact hre

private lemma measure_iUnion_fin_eq_of_inter_closed {α : Type*} [MeasurableSpace α]
    (P : Set α → Prop) (hP_meas : ∀ ⦃A⦄, P A → MeasurableSet A)
    (hP_inter : ∀ ⦃A B⦄, P A → P B → P (A ∩ B))
    (μ₁ μ₂ : Measure α) (hμ : ∀ ⦃A⦄, P A → μ₁ A = μ₂ A) :
    ∀ (n : ℕ) (B : Fin n → Set α), (∀ i, P (B i)) → (∀ i, μ₁ (B i) < ⊤) →
      μ₁ (⋃ i, B i) = μ₂ (⋃ i, B i) := by
  intro n
  induction n with
  | zero =>
      intro B _ _
      simp
  | succ n ih =>
      intro B hB hfin
      have hunion : (⋃ i : Fin (n + 1), B i) = B 0 ∪ ⋃ j : Fin n, B j.succ := by
        ext x
        simp [Fin.exists_fin_succ]
      let U : Set α := ⋃ j : Fin n, B j.succ
      have hU_eq : μ₁ U = μ₂ U := ih (fun j ↦ B j.succ) (fun j ↦ hB j.succ) (fun j ↦ hfin j.succ)
      have hinter_set : B 0 ∩ U = ⋃ j : Fin n, (B 0 ∩ B j.succ) := Set.inter_iUnion _ _
      have hinter_eq : μ₁ (B 0 ∩ U) = μ₂ (B 0 ∩ U) := by
        rw [hinter_set]
        exact ih (fun j ↦ B 0 ∩ B j.succ) (fun j ↦ hP_inter (hB 0) (hB j.succ))
          (fun j ↦ (measure_mono Set.inter_subset_left).trans_lt (hfin 0))
      have hinter_lt : μ₁ (B 0 ∩ U) < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt (hfin 0)
      have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun j ↦ hP_meas (hB j.succ)
      have hadd₁ := measure_union_add_inter (μ := μ₁) (B 0) hU_meas
      have hadd₂ := measure_union_add_inter (μ := μ₂) (B 0) hU_meas
      rw [hunion]
      calc
        μ₁ (B 0 ∪ U) = μ₁ (B 0 ∪ U) + μ₁ (B 0 ∩ U) - μ₁ (B 0 ∩ U) :=
          (ENNReal.add_sub_cancel_right hinter_lt.ne).symm
        _ = μ₁ (B 0) + μ₁ U - μ₁ (B 0 ∩ U) := by rw [hadd₁]
        _ = μ₂ (B 0) + μ₂ U - μ₁ (B 0 ∩ U) := by rw [hμ (hB 0), hU_eq]
        _ = μ₂ (B 0 ∪ U) + μ₂ (B 0 ∩ U) - μ₁ (B 0 ∩ U) := by rw [hadd₂]
        _ = μ₂ (B 0 ∪ U) + μ₁ (B 0 ∩ U) - μ₁ (B 0 ∩ U) := by rw [hinter_eq]
        _ = μ₂ (B 0 ∪ U) := ENNReal.add_sub_cancel_right hinter_lt.ne

/-- **Regular Borel Measure Uniqueness from Hit-and-Miss Basis**: two regular Borel measures on
`WithHitMiss (SetSemilattice S)` that agree on all basic sets `hitMissSet S F U` (`F` closed,
`U i` clopen) are equal. -/
theorem measure_eq_of_hitMissSet_eq {M : Type*} [TopologicalSpace M] {S : Set (Set M)}
    [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [BorelSpace (WithHitMiss (SetSemilattice S))]
    (μ₁ μ₂ : Measure (WithHitMiss (SetSemilattice S)))
    [Measure.Regular μ₁] [Measure.Regular μ₂]
    (heq : ∀ (F : Set M) (n : ℕ) (U : Fin n → Set M), IsClosed F → (∀ i, IsClopen (U i)) →
      μ₁ (hitMissSet S F U) = μ₂ (hitMissSet S F U)) :
    μ₁ = μ₂ := by
  classical
  let P : Set (WithHitMiss (SetSemilattice S)) → Prop := fun B ↦ B ∈ hitMissBasis M S
  have hP_meas : ∀ ⦃B⦄, P B → MeasurableSet B := by
    rintro _ ⟨F, n, U, hF, hU, rfl⟩
    exact (isOpen_hitMissSet hF hU).measurableSet
  have hP_inter : ∀ ⦃B₁ B₂⦄, P B₁ → P B₂ → P (B₁ ∩ B₂) := by
    rintro _ _ ⟨F₁, m, U₁, hF₁, hU₁, rfl⟩ ⟨F₂, n, U₂, hF₂, hU₂, rfl⟩
    refine ⟨F₁ ∪ F₂, m + n, Fin.append U₁ U₂, hF₁.union hF₂, fun k ↦ ?_,
      hitMissSet_inter S F₁ F₂ U₁ U₂⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hU₁ i
    · simpa using hU₂ j
  have hP_eq : ∀ ⦃B⦄, P B → μ₁ B = μ₂ B := by
    rintro _ ⟨F, n, U, hF, hU, rfl⟩
    exact heq F n U hF hU
  have hcomp_le : ∀ (ν₁ ν₂ : Measure (WithHitMiss (SetSemilattice S)))
      [Measure.Regular ν₁] [Measure.Regular ν₂],
      (∀ ⦃B⦄, P B → ν₁ B = ν₂ B) →
      ∀ ⦃𝒦 : Set (WithHitMiss (SetSemilattice S))⦄, IsCompact 𝒦 → ν₂ 𝒦 ≤ ν₁ 𝒦 := by
    intro ν₁ ν₂ _ _ hν 𝒦 h𝒦
    refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨𝒰₁, h𝒦𝒰₁, h𝒰₁, hν₁𝒰₁⟩ := Set.exists_isOpen_lt_of_lt (μ := ν₁) 𝒦 r hr
    obtain ⟨𝒰₂, h𝒦𝒰₂, h𝒰₂, hν₂𝒰₂⟩ := Set.exists_isOpen_lt_of_lt (μ := ν₂) 𝒦 (ν₂ 𝒦 + 1)
      (ENNReal.lt_add_right h𝒦.measure_lt_top.ne one_ne_zero)
    let 𝒰 := 𝒰₁ ∩ 𝒰₂
    have h𝒰 : IsOpen 𝒰 := h𝒰₁.inter h𝒰₂
    have h𝒦𝒰 : 𝒦 ⊆ 𝒰 := Set.subset_inter h𝒦𝒰₁ h𝒦𝒰₂
    have hcov : ∀ x : 𝒦, ∃ B ∈ hitMissBasis M S, x.val ∈ B ∧ B ⊆ 𝒰 := fun x ↦
      (isTopologicalBasis_hitMissBasis M S).exists_subset_of_mem_open (h𝒦𝒰 x.property) h𝒰
    choose B hBP hxB hB𝒰 using hcov
    obtain ⟨t, ht⟩ := h𝒦.elim_finite_subcover (fun x : 𝒦 ↦ B x)
      (fun x ↦ (isTopologicalBasis_hitMissBasis M S).isOpen (hBP x))
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
    let e := t.equivFin
    let B' : Fin t.card → Set (WithHitMiss (SetSemilattice S)) := fun i ↦ B (e.symm i).val
    have hsub₁ : 𝒦 ⊆ ⋃ i, B' i := by
      intro x hx
      obtain ⟨y, hy, hyB⟩ := Set.mem_iUnion₂.mp (ht hx)
      refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
      simpa [B'] using hyB
    have hsub₂ : (⋃ i, B' i) ⊆ 𝒰 :=
      Set.iUnion_subset fun i ↦ hB𝒰 (e.symm i).val
    have hfin₁ : ∀ i, ν₁ (B' i) < ⊤ := fun i ↦
      (measure_mono ((hB𝒰 (e.symm i).val).trans Set.inter_subset_left)).trans_lt
        (hν₁𝒰₁.trans_le le_top)
    have hunion_eq : ν₁ (⋃ i, B' i) = ν₂ (⋃ i, B' i) :=
      measure_iUnion_fin_eq_of_inter_closed P hP_meas hP_inter ν₁ ν₂ hν t.card B'
        (fun i ↦ hBP (e.symm i).val) hfin₁
    calc
      ν₂ 𝒦 ≤ ν₂ (⋃ i, B' i) := measure_mono hsub₁
      _ = ν₁ (⋃ i, B' i) := hunion_eq.symm
      _ ≤ ν₁ 𝒰 := measure_mono hsub₂
      _ ≤ ν₁ 𝒰₁ := measure_mono Set.inter_subset_left
      _ < r := hν₁𝒰₁
  have hcomp_eq : ∀ ⦃𝒦 : Set (WithHitMiss (SetSemilattice S))⦄, IsCompact 𝒦 → μ₁ 𝒦 = μ₂ 𝒦 :=
    fun _ h𝒦 ↦ le_antisymm (hcomp_le μ₂ μ₁ (fun _ hB ↦ (hP_eq hB).symm) h𝒦)
      (hcomp_le μ₁ μ₂ hP_eq h𝒦)
  refine Measure.OuterRegular.ext_isOpen fun 𝒰 h𝒰 ↦ ?_
  rw [h𝒰.measure_eq_iSup_isCompact μ₁, h𝒰.measure_eq_iSup_isCompact μ₂]
  congr! 4 with 𝒦 _ h𝒦
  exact hcomp_eq h𝒦

/-- **Laplace Uniqueness for Finite Regular Borel Measures**: two finite regular Borel measures on
`WithHitMiss (SetSemilattice S)` (where `S` is an open-compact semilattice on `M`) whose Laplace
transforms coincide on all `supportIndicatorSemichar S V` (`V` open) are equal. -/
theorem measure_eq_of_laplaceTransform_eq {M : Type*} [TopologicalSpace M] {S : Set (Set M)}
    [IsOpenCompactSemilattice M S] [MeasurableSpace (WithHitMiss (SetSemilattice S))]
    [BorelSpace (WithHitMiss (SetSemilattice S))]
    (μ₁ μ₂ : Measure (WithHitMiss (SetSemilattice S)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [Measure.Regular μ₁] [Measure.Regular μ₂]
    (hL : ∀ V : Set M, IsOpen V →
      measureLaplaceTransform μ₁ (supportIndicatorSemichar S V) =
        measureLaplaceTransform μ₂ (supportIndicatorSemichar S V)) :
    μ₁ = μ₂ := by
  refine measure_eq_of_hitMissSet_eq μ₁ μ₂ fun F n U hF hU ↦ ?_
  have hreal : μ₁.real (hitMissSet S F U) = μ₂.real (hitMissSet S F U) := by
    rw [topological_laplace_inversion_real μ₁ hF hU, topological_laplace_inversion_real μ₂ hF hU]
    congr 1
    rw [Set.iterDiffOp_eq_sum_powerset (R := ℝ), Set.iterDiffOp_eq_sum_powerset (R := ℝ)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hKclosed : IsClosed (F ∪ ⋃ i ∈ J, U i) :=
      hF.union (isClosed_biUnion_finset fun i _ ↦ (hU i).isClosed)
    rw [hL (F ∪ ⋃ i ∈ J, U i)ᶜ hKclosed.isOpen_compl]
  rw [← ofReal_measureReal (measure_ne_top μ₁ _),
    ← ofReal_measureReal (measure_ne_top μ₂ _), hreal]

end TopologicalInversion

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `topological_laplace_inversion` on discrete `Bool` with
Dirac mass at `{true}`: the basic hit-and-miss set `hitMissSet Set.univ {false} ![{true}]` has
real measure `1`, matching the first-order difference operator formula. -/
theorem topological_laplace_inversion_bool_witness :
    let S : Set (Set Bool) := Set.univ
    let _ : IsOpenCompactSemilattice Bool S :=
      { empty_mem := trivial
        union_mem := fun _ _ _ _ ↦ trivial
        isOpen_of_mem := fun _ _ ↦ isOpen_discrete _
        isCompact_of_mem := fun A _ ↦ Set.toFinite A |>.isCompact }
    let _ : MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := borel _
    let _ : BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := ⟨rfl⟩
    let x₀ : TopologicalSpace.WithHitMiss (SetSemilattice S) :=
      TopologicalSpace.toHitMiss ⟨({true} : Set Bool), trivial⟩
    let μ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)) := Measure.dirac x₀
    let U : Fin 1 → Set Bool := ![({true} : Set Bool)]
    μ.real (TopologicalSpace.hitMissSet S ({false} : Set Bool) U) = 1 ∧
      (-1 : ℝ) ^ 1 *
        Set.iterDiffOp U
          (fun K ↦ (measureLaplaceTransform μ
            (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)).re)
          ({false} : Set Bool) = 1 := by
  intro S _ _ _ x₀ μ U
  have hmem : x₀ ∈ TopologicalSpace.hitMissSet S ({false} : Set Bool) U := by
    rw [TopologicalSpace.mem_hitMissSet_iff]
    refine ⟨by simp [x₀], fun i ↦ ?_⟩
    fin_cases i
    simp [x₀, U]
  have hmeas : μ.real (TopologicalSpace.hitMissSet S ({false} : Set Bool) U) = 1 := by
    simp [μ, Measure.real, hmem]
  have hthm := topological_laplace_inversion_real (M := Bool) (S := S) μ
    (isClosed_discrete ({false} : Set Bool)) (U := U)
    (Fin.forall_fin_one.mpr (isClopen_discrete ({true} : Set Bool)))
    (F := ({false} : Set Bool))
  exact ⟨hmeas, hthm.symm.trans hmeas⟩

/-- Concrete sharpness witness showing that `measureLaplaceTransform` does not determine an
infinite non-integrable indicator when finiteness fails: for counting measure on `ℕ`, the
indicator of `Set.univ` is non-integrable (`¬ Integrable`). -/
theorem not_integrable_indicator_univ_count :
    ¬ Integrable (Set.univ.indicator fun _ : ℕ ↦ (1 : ℂ)) Measure.count := by
  rw [integrable_indicator_one_iff Measure.count MeasurableSet.univ]
  simp

end Witnesses
