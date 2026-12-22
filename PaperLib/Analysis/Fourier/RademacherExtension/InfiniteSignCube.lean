module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Infinite Rademacher Sign Cubes, Marginal Integrals, and Square-Function Equivalence

This module develops the canonical uniform product probability measure on infinite Rademacher sign
cubes `ι → ℤˣ`, connects finite-marginal expectations to `TauCeti.rademacherMomentKhintchine`,
`PaperLib.BanachLocalTheory.khintchine_scalar_bounds`, and
`PaperLib.BanachLocalTheory.kahane_rademacherMoment_bounds`, and establishes the two-sided
`L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)` equivalence for both finite sums and countable families in
`Lp 𝕜 q ν` (`1 ≤ q < ∞`, `[RCLike 𝕜]`).

## Main declarations

- `ProbabilityTheory.measurableSet_unitsInt`,
  `ProbabilityTheory.measurable_from_finset_unitsInt`,
  `ProbabilityTheory.stronglyMeasurable_from_finset_unitsInt`: measurability and strong
  measurability of maps out of `ℤˣ` and finite Rademacher sign cubes `s → ℤˣ`.
- `ProbabilityTheory.rademacherUnitMeasure`: the uniform probability measure
  `(2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))` on `ℤˣ`.
- `ProbabilityTheory.rademacherCubeMeasure`: the infinite product probability measure
  `Measure.infinitePi (fun _ : ι ↦ rademacherUnitMeasure)` on `ι → ℤˣ`.
- `ProbabilityTheory.integral_restrict_rademacherCubeMeasure`,
  `ProbabilityTheory.integral_restrict_rademacherCubeMeasure_expect`: exact identification of the
  integral of a finite-coordinate observable on `ι → ℤˣ` with the uniform finite-cube expectation
  `((2 : ℝ) ^ s.card)⁻¹ • ∑ ε : s → ℤˣ, Φ ε` and `𝔼 ε : s → ℤˣ, Φ ε`.
- `ProbabilityTheory.integral_rademacherCubeMeasure_sign`,
  `ProbabilityTheory.integral_rademacherCubeMeasure_sign_mul_sign`: zero mean and exact
  orthogonality of coordinate Rademacher signs on `ι → ℤˣ`.
- `ProbabilityTheory.rademacherCubeMeasure_moment_eq_rademacherMoment`,
  `ProbabilityTheory.rademacherCubeMeasure_khintchine_scalar_bounds`,
  `ProbabilityTheory.rademacherCubeMeasure_kahane_bounds`: infinite-cube moment bridge, Khintchine
  scalar moment equivalence, and Kahane vector `L^1`--`L^q` moment equivalence.
- `ProbabilityTheory.rademacherSqLowerConst`, `ProbabilityTheory.rademacherSqUpperConst`:
  explicit strictly positive universal constants for the `L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)`
  square-function equivalence.
- `ProbabilityTheory.rademacherCubeMeasure_eLpNorm_sum_bounds`,
  `ProbabilityTheory.rademacherCubeMeasure_integral_norm_sum_Lp_bounds`,
  `ProbabilityTheory.rademacherCubeMeasure_iSup_eLpNorm_sum_bounds`,
  `ProbabilityTheory.rademacherCubeMeasure_iSup_integral_norm_sum_Lp_bounds`: finite-subset and
  countable `iSup` / `tsum` two-sided equivalence between expected `L^q(ν)` norms of Rademacher
  sums and the `L^q(ν)` norm of the pointwise `ℓ^2` square function (`1 ≤ q < ∞`).

## References

* Lyudmila Korobenko, Eric T. Sawyer, *Probabilistic Fourier extension and the Schrödinger
  equation*, arXiv:2610.22634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory
open PaperLib.BanachLocalTheory

/-! ### Section 1: Uniform Rademacher measure on `ℤˣ` and infinite sign cube `ι → ℤˣ` -/

/-- Every subset of `ℤˣ = {1, -1}` is measurable under the standard measurable space on `ℤˣ`. -/
@[measurability]
lemma measurableSet_unitsInt (s : Set ℤˣ) : MeasurableSet s := by
  have hs : s = Units.val ⁻¹' (Units.val '' s) := by
    ext x; simp [Units.val_inj]
  rw [hs]
  exact ⟨Units.val '' s, trivial, rfl⟩

/-- Every map out of `ℤˣ` into a measurable space is measurable. -/
private lemma measurable_from_unitsInt {β : Type*} [MeasurableSpace β] (f : ℤˣ → β) :
    Measurable f :=
  fun _ _ ↦ measurableSet_unitsInt _

/-- Every map out of `ℤˣ` into a topological space is strongly measurable. -/
private lemma stronglyMeasurable_from_unitsInt {E : Type*} [TopologicalSpace E] (f : ℤˣ → E) :
    StronglyMeasurable f := by
  have hf : f = fun u ↦ if u = 1 then f 1 else f (-1) := by
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hf]
  exact StronglyMeasurable.ite (measurableSet_unitsInt _) stronglyMeasurable_const
    stronglyMeasurable_const

/-- Every subset of the finite sign cube `s → ℤˣ` is measurable. -/
private lemma measurableSet_finset_unitsInt {ι : Type*} (s : Finset ι) (A : Set (s → ℤˣ)) :
    MeasurableSet A := by
  have hA : A = ⋃ ε ∈ A, Set.univ.pi fun i ↦ ({ε i} : Set ℤˣ) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies]
    exact ⟨fun hω ↦ ⟨ω, hω, fun _ ↦ rfl⟩, fun ⟨ε, hε, h⟩ ↦ (funext h) ▸ hε⟩
  rw [hA]
  refine MeasurableSet.biUnion (Set.to_countable A) fun ε _ ↦ ?_
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_unitsInt _

/-- Every map out of a finite sign cube `s → ℤˣ` into a measurable space is measurable. -/
@[fun_prop]
lemma measurable_from_finset_unitsInt {ι : Type*} (s : Finset ι) {β : Type*}
    [MeasurableSpace β] (f : (s → ℤˣ) → β) : Measurable f :=
  fun _ _ ↦ measurableSet_finset_unitsInt s _

/-- Every map out of a finite sign cube `s → ℤˣ` into a topological space is strongly measurable. -/
lemma stronglyMeasurable_from_finset_unitsInt {ι E : Type*} (s : Finset ι)
    [TopologicalSpace E] (f : (s → ℤˣ) → E) : StronglyMeasurable f := by
  classical
  have step : ∀ (F : Finset (s → ℤˣ)) (g : (s → ℤˣ) → E),
      StronglyMeasurable g → StronglyMeasurable fun ε ↦ if ε ∈ F then f ε else g ε := by
    intro F
    induction F using Finset.induction with
    | empty => intro g hg; simpa using hg
    | @insert a F ha ih =>
      intro g hg
      have heq : (fun ε ↦ if ε ∈ insert a F then f ε else g ε) =
          fun ε ↦ if ε = a then f a else if ε ∈ F then f ε else g ε := by
        ext ε
        by_cases hεa : ε = a <;> simp [hεa]
      rw [heq]
      exact StronglyMeasurable.ite (measurableSet_finset_unitsInt s _) stronglyMeasurable_const
        (ih g hg)
  have hfull : (fun ε : s → ℤˣ ↦ if ε ∈ (Finset.univ : Finset (s → ℤˣ)) then f ε else f default) =
      f := by
    ext ε; simp
  simpa only [hfull] using step (Finset.univ : Finset (s → ℤˣ)) (fun _ ↦ f default)
    stronglyMeasurable_const

/-- The uniform Rademacher probability measure on `ℤˣ`, assigning mass `1 / 2` to `1` and `-1`. -/
def rademacherUnitMeasure : Measure ℤˣ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ))

/-- Definitional formula for `ProbabilityTheory.rademacherUnitMeasure`. -/
theorem rademacherUnitMeasure_def :
    rademacherUnitMeasure =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ)) :=
  rfl

/-- `ProbabilityTheory.rademacherUnitMeasure` is a probability measure on `ℤˣ`. -/
instance instIsProbabilityMeasureRademacherUnitMeasure :
    IsProbabilityMeasure rademacherUnitMeasure := by
  refine ⟨?_⟩
  rw [rademacherUnitMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ .univ,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, smul_eq_mul]
  simp only [Pi.one_apply, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Singleton masses of `ProbabilityTheory.rademacherUnitMeasure` on `ℤˣ`: every `u : ℤˣ` has
measure `2⁻¹`. -/
@[grind =]
theorem rademacherUnitMeasure_singleton (u : ℤˣ) :
    rademacherUnitMeasure {u} = (2⁻¹ : ℝ≥0∞) := by
  have hmeas : MeasurableSet ({u} : Set ℤˣ) := measurableSet_unitsInt _
  rw [rademacherUnitMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ hmeas,
    Measure.dirac_apply' _ hmeas, smul_eq_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Evaluation of `ProbabilityTheory.rademacherUnitMeasure` on any subset `s : Set ℤˣ`. -/
@[simp, grind =]
theorem rademacherUnitMeasure_apply (s : Set ℤˣ) :
    rademacherUnitMeasure s =
      (let _ := Classical.propDecidable (1 ∈ s)
       let _ := Classical.propDecidable (-1 ∈ s)
       (if (1 : ℤˣ) ∈ s then (2⁻¹ : ℝ≥0∞) else 0) +
         (if (-1 : ℤˣ) ∈ s then (2⁻¹ : ℝ≥0∞) else 0)) := by
  classical
  have hmeas : MeasurableSet s := measurableSet_unitsInt s
  rw [rademacherUnitMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ hmeas,
    Measure.dirac_apply' _ hmeas, smul_eq_mul, mul_add]
  simp [Set.indicator_apply]

/-- Lebesgue integral against `ProbabilityTheory.rademacherUnitMeasure` averages at `1` and `-1`. -/
@[simp, grind =]
theorem lintegral_rademacherUnitMeasure (f : ℤˣ → ℝ≥0∞) :
    ∫⁻ u, f u ∂rademacherUnitMeasure = (f 1 + f (-1)) * 2⁻¹ := by
  have hmeas : Measurable f := measurable_from_unitsInt f
  rw [rademacherUnitMeasure_def, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas, smul_eq_mul, mul_comm]

/-- Bochner integral against `ProbabilityTheory.rademacherUnitMeasure` averages at `1` and `-1`. -/
@[simp, grind =]
theorem integral_rademacherUnitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℤˣ → E) :
    ∫ u, f u ∂rademacherUnitMeasure = (2⁻¹ : ℝ) • (f 1 + f (-1)) := by
  have hf : StronglyMeasurable f := stronglyMeasurable_from_unitsInt f
  rw [rademacherUnitMeasure_def, integral_smul_measure, integral_add_measure,
    integral_dirac' f 1 hf, integral_dirac' f (-1) hf, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  · exact integrable_dirac' hf eNorm_lt_top
  · exact integrable_dirac' hf eNorm_lt_top

/-- The canonical uniform product probability measure on the infinite Rademacher sign cube
`ι → ℤˣ`. -/
def rademacherCubeMeasure (ι : Type*) : Measure (ι → ℤˣ) :=
  Measure.infinitePi (fun _ : ι ↦ rademacherUnitMeasure)

/-- Definitional formula for `ProbabilityTheory.rademacherCubeMeasure`. -/
theorem rademacherCubeMeasure_def (ι : Type*) :
    rademacherCubeMeasure ι = Measure.infinitePi (fun _ : ι ↦ rademacherUnitMeasure) :=
  rfl

/-- `ProbabilityTheory.rademacherCubeMeasure ι` is a probability measure on `ι → ℤˣ`. -/
instance instIsProbabilityMeasureRademacherCubeMeasure (ι : Type*) :
    IsProbabilityMeasure (rademacherCubeMeasure ι) := by
  rw [rademacherCubeMeasure_def]
  infer_instance

private lemma measure_pi_rademacherUnit_singleton {ι : Type*} (s : Finset ι) (ε : s → ℤˣ) :
    Measure.pi (fun _ : s ↦ rademacherUnitMeasure) {ε} = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  classical
  have hpi : Measure.pi (fun _ : s ↦ rademacherUnitMeasure) {ε} =
      ∏ i : s, rademacherUnitMeasure {ε i} := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [hpi]
  simp_rw [rademacherUnitMeasure_singleton]
  simp

/-- Finite-marginal restriction formula for Lebesgue integrals against `rademacherCubeMeasure ι`:
integrating `Φ (s.restrict ω)` reduces to the uniform average over `s → ℤˣ`. -/
theorem lintegral_restrict_rademacherCubeMeasure {ι : Type*} (s : Finset ι)
    [DecidableEq ι] (Φ : (s → ℤˣ) → ℝ≥0∞) :
    ∫⁻ ω, Φ (s.restrict ω) ∂(rademacherCubeMeasure ι) =
      (let _ : Fintype (s → ℤˣ) := inferInstance
       (∑ ε : s → ℤˣ, Φ ε) * (2⁻¹ : ℝ≥0∞) ^ s.card) := by
  rw [rademacherCubeMeasure_def,
    lintegral_restrict_infinitePi (fun _ : ι ↦ rademacherUnitMeasure)
      (measurable_from_finset_unitsInt s Φ)]
  have huniv : (Set.univ : Set (s → ℤˣ)) =
      ⋃ ε ∈ (Finset.univ : Finset (s → ℤˣ)), ({ε} : Set (s → ℤˣ)) := by
    ext x; simp
  have hsum : ∫⁻ ε, Φ ε ∂(Measure.pi (fun _ : s ↦ rademacherUnitMeasure)) =
      ∑ ε : s → ℤˣ, Φ ε * Measure.pi (fun _ : s ↦ rademacherUnitMeasure) {ε} := by
    rw [← setLIntegral_univ, huniv,
      lintegral_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h)
        (fun ε _ ↦ measurableSet_finset_unitsInt s {ε})]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_from_finset_unitsInt s Φ), smul_eq_mul, mul_comm]
  rw [hsum]
  simp_rw [measure_pi_rademacherUnit_singleton, ← Finset.sum_mul]

/-- Finite-marginal restriction formula for Bochner integrals against `rademacherCubeMeasure ι`:
integrating `Φ (s.restrict ω)` equals the uniform finite-cube average over `s → ℤˣ`. -/
theorem integral_restrict_rademacherCubeMeasure {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι)
    (Φ : (s → ℤˣ) → E) :
    ∫ ω, Φ (s.restrict ω) ∂(rademacherCubeMeasure ι) =
      (let _ : Fintype (s → ℤˣ) := inferInstance
       ((2 : ℝ) ^ s.card)⁻¹ • ∑ ε : s → ℤˣ, Φ ε) := by
  have hsm : StronglyMeasurable Φ := stronglyMeasurable_from_finset_unitsInt s Φ
  have hint_pi : Integrable Φ (Measure.pi (fun _ : s ↦ rademacherUnitMeasure)) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlt : (∑ ε : s → ℤˣ, ‖Φ ε‖ₑ) * (2⁻¹ : ℝ≥0∞) ^ s.card < ⊤ := by
      refine ENNReal.mul_lt_top (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top) ?_
      exact ENNReal.pow_lt_top (by norm_num)
    have hl : ∫⁻ ε, ‖Φ ε‖ₑ ∂(Measure.pi (fun _ : s ↦ rademacherUnitMeasure)) =
        (∑ ε : s → ℤˣ, ‖Φ ε‖ₑ) * (2⁻¹ : ℝ≥0∞) ^ s.card := by
      have huniv : (Set.univ : Set (s → ℤˣ)) =
          ⋃ ε ∈ (Finset.univ : Finset (s → ℤˣ)), ({ε} : Set (s → ℤˣ)) := by
        ext x; simp
      rw [← setLIntegral_univ, huniv,
        lintegral_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h)
          (fun ε _ ↦ measurableSet_finset_unitsInt s {ε})]
      have hsum_enorm :
          (∑ ε : s → ℤˣ, ∫⁻ x in ({ε} : Set (s → ℤˣ)), ‖Φ x‖ₑ
            ∂(Measure.pi (fun _ : s ↦ rademacherUnitMeasure))) =
          ∑ ε : s → ℤˣ, ‖Φ ε‖ₑ * Measure.pi (fun _ : s ↦ rademacherUnitMeasure) {ε} := by
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [Measure.restrict_singleton, lintegral_smul_measure,
          lintegral_dirac' _ (measurable_from_finset_unitsInt s _), smul_eq_mul, mul_comm]
      rw [hsum_enorm]
      simp_rw [measure_pi_rademacherUnit_singleton, ← Finset.sum_mul]
    rwa [hl]
  rw [rademacherCubeMeasure_def,
    integral_restrict_infinitePi (fun _ : ι ↦ rademacherUnitMeasure) hsm.aestronglyMeasurable]
  have huniv : (Set.univ : Set (s → ℤˣ)) =
      ⋃ ε ∈ (Finset.univ : Finset (s → ℤˣ)), ({ε} : Set (s → ℤˣ)) := by
    ext x; simp
  have hset : ∫ ε, Φ ε ∂(Measure.pi (fun _ : s ↦ rademacherUnitMeasure)) =
      ∑ ε : s → ℤˣ, (Measure.pi (fun _ : s ↦ rademacherUnitMeasure)).real {ε} • Φ ε := by
    rw [← setIntegral_univ, huniv,
      integral_biUnion_finset (Finset.univ : Finset (s → ℤˣ))
        (fun ε _ ↦ measurableSet_finset_unitsInt s {ε})
        (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h)
        (fun ε _ ↦ hint_pi.integrableOn)]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Measure.restrict_singleton, integral_smul_measure,
      integral_dirac' _ _ hsm, measureReal_def]
  rw [hset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [measureReal_def, measure_pi_rademacherUnit_singleton, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]

/-- Finite-marginal restriction formula in terms of `Finset.expect` (`𝔼 ε : s → ℤˣ, Φ ε`) when
`E` carries a `Module ℚ≥0 E` structure (in particular for `E = ℝ`). -/
theorem integral_restrict_rademacherCubeMeasure_expect {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℚ≥0 E] (s : Finset ι)
    (Φ : (s → ℤˣ) → E) :
    ∫ ω, Φ (s.restrict ω) ∂(rademacherCubeMeasure ι) =
      (let _ : Fintype (s → ℤˣ) := inferInstance
       𝔼 ε : s → ℤˣ, Φ ε) := by
  rw [integral_restrict_rademacherCubeMeasure, Finset.expect_univ]
  have hcard : (Fintype.card (s → ℤˣ) : ℝ) = (2 : ℝ) ^ s.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
    have hc : Fintype.card ℤˣ = 2 := by
      rw [← Finset.card_univ, TauCeti.univ_units_int, Finset.card_pair (by decide)]
    rw [hc]
    push_cast
    rfl
  dsimp only
  have hsmul (q : ℚ≥0) (x : E) : q • x = (q : ℝ) • x := by
    rw [← one_smul ℝ x, ← smul_assoc, NNRat.smul_def, mul_one, one_smul]
  rw [hsmul, NNRat.cast_inv, NNRat.cast_natCast, hcard]

/-- Integrating a constant `c : E` against `rademacherCubeMeasure ι` yields `c`. -/
theorem integral_rademacherCubeMeasure_const {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    ∫ _ : ι → ℤˣ, c ∂(rademacherCubeMeasure ι) = c := by
  simp

/-- Each coordinate Rademacher sign `(ω i : ℝ)` has mean zero under `rademacherCubeMeasure ι`. -/
theorem integral_rademacherCubeMeasure_sign {ι : Type*} (i : ι) :
    ∫ ω : ι → ℤˣ, ((ω i : ℤ) : ℝ) ∂(rademacherCubeMeasure ι) = 0 := by
  classical
  have heq : (fun ω : ι → ℤˣ ↦ ((ω i : ℤ) : ℝ)) =
      fun ω ↦ (((({i} : Finset ι).restrict ω ⟨i, Finset.mem_singleton_self i⟩ : ℤˣ) : ℤ) : ℝ) :=
    rfl
  rw [heq, integral_restrict_rademacherCubeMeasure_expect ({i} : Finset ι)
    (fun ε ↦ ((ε ⟨i, Finset.mem_singleton_self i⟩ : ℤ) : ℝ))]
  let e : ℤˣ ≃ (({i} : Finset ι) → ℤˣ) :=
    { toFun := fun u _ ↦ u
      invFun := fun ε ↦ ε ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ε ↦ by ext ⟨j, hj⟩; simp [Finset.mem_singleton.1 hj] }
  rw [← Fintype.expect_equiv e (fun u ↦ ((u : ℤ) : ℝ)) _ (fun _ ↦ rfl)]
  rw [Fintype.expect_eq_sum_div_card, TauCeti.univ_units_int, Finset.sum_pair (by decide)]
  norm_num

/-- Distinct coordinate Rademacher signs on `ι → ℤˣ` are orthonormal under
`rademacherCubeMeasure ι`. -/
theorem integral_rademacherCubeMeasure_sign_mul_sign {ι : Type*} (i j : ι) :
    ∫ ω : ι → ℤˣ, ((ω i : ℤ) : ℝ) * ((ω j : ℤ) : ℝ) ∂(rademacherCubeMeasure ι) =
      (let _ := Classical.propDecidable (i = j)
       if i = j then 1 else 0) := by
  classical
  let s : Finset ι := {i, j}
  have hi : i ∈ s := Finset.mem_insert_self i {j}
  have hj : j ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have heq : (fun ω : ι → ℤˣ ↦ ((ω i : ℤ) : ℝ) * ((ω j : ℤ) : ℝ)) =
      fun ω ↦ ((s.restrict ω ⟨i, hi⟩ : ℤ) : ℝ) * ((s.restrict ω ⟨j, hj⟩ : ℤ) : ℝ) := rfl
  rw [heq, integral_restrict_rademacherCubeMeasure_expect s
    (fun ε ↦ ((ε ⟨i, hi⟩ : ℤ) : ℝ) * ((ε ⟨j, hj⟩ : ℤ) : ℝ))]
  rw [TauCeti.expect_units_apply_mul_apply (⟨i, hi⟩ : s) (⟨j, hj⟩ : s)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Non-vacuity and non-tautology witness on the infinite Rademacher cube `ℕ → ℤˣ`:
coordinates `0` and `1` are orthonormal with mean zero and unit variance. -/
theorem rademacherCubeMeasure_nontrivial_witness :
    (∫ ω : ℕ → ℤˣ, ((ω 0 : ℤ) : ℝ) ∂(rademacherCubeMeasure ℕ) = 0) ∧
      (∫ ω : ℕ → ℤˣ, ((ω 0 : ℤ) : ℝ) * ((ω 0 : ℤ) : ℝ) ∂(rademacherCubeMeasure ℕ) = 1) ∧
      (∫ ω : ℕ → ℤˣ, ((ω 0 : ℤ) : ℝ) * ((ω 1 : ℤ) : ℝ) ∂(rademacherCubeMeasure ℕ) = 0) :=
  ⟨integral_rademacherCubeMeasure_sign 0,
    by rw [integral_rademacherCubeMeasure_sign_mul_sign]; simp,
    by rw [integral_rademacherCubeMeasure_sign_mul_sign]; simp⟩

/-! ### Section 2: Infinite-cube Khintchine--Kahane moment bounds -/

section InfiniteCubeMoments

/-- Exact bridge between the `q`-th Rademacher moment over `rademacherCubeMeasure ι` of a finite
signed sum `∑ i ∈ s, ω i • v i` and `TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i)`. -/
theorem rademacherCubeMeasure_moment_eq_rademacherMoment {ι E : Type*} [DecidableEq ι]
    [SeminormedAddCommGroup E] (s : Finset ι) (q : ℝ) (v : ι → E) :
    (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂(rademacherCubeMeasure ι)) ^ (1 / q) =
      TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i) := by
  have hsum (ω : ι → ℤˣ) : ∑ i ∈ s, ω i • v i = ∑ i : s, (s.restrict ω i) • v i := by
    rw [← Finset.sum_attach s]
    rfl
  simp_rw [hsum]
  rw [integral_restrict_rademacherCubeMeasure_expect s
    (fun ε : s → ℤˣ ↦ ‖∑ i : s, ε i • v i‖ ^ q), one_div, ← TauCeti.rademacherMoment_def_khintchine]

/-- Raising the `rademacherCubeMeasure ι` `q`-th moment (`q ≠ 0`) to the `q`-th power recovers the
integral `∫ ω, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂rademacherCubeMeasure ι`. -/
theorem rademacherCubeMeasure_integral_norm_rpow_eq {ι E : Type*} [DecidableEq ι]
    [SeminormedAddCommGroup E] (s : Finset ι) {q : ℝ} (hq : q ≠ 0) (v : ι → E) :
    ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂(rademacherCubeMeasure ι) =
      TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i) ^ q := by
  have hsum (ω : ι → ℤˣ) : ∑ i ∈ s, ω i • v i = ∑ i : s, (s.restrict ω i) • v i := by
    rw [← Finset.sum_attach s]
    rfl
  simp_rw [hsum]
  rw [integral_restrict_rademacherCubeMeasure_expect s
    (fun ε : s → ℤˣ ↦ ‖∑ i : s, ε i • v i‖ ^ q), ← TauCeti.rademacherMoment_rpow_khintchine hq]

/-- **Two-sided scalar Khintchine inequality on the infinite Rademacher cube `ι → ℤˣ`.**
For every `q ≥ 1`, every finite subset `s : Finset ι`, and every scalar family `a : ι → 𝕜` over
`ℝ` or `ℂ` (`[RCLike 𝕜]`), the `q`-th moment of `‖∑ i ∈ s, ω i • a i‖` under
`rademacherCubeMeasure ι` is equivalent to `(∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2)` with positive universal
constants `PaperLib.BanachLocalTheory.khintchineLowerConst q` and
`PaperLib.BanachLocalTheory.khintchineUpperConst q`. -/
theorem rademacherCubeMeasure_khintchine_scalar_bounds {ι 𝕜 : Type*} [RCLike 𝕜]
    {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (a : ι → 𝕜) :
    0 < khintchineLowerConst q ∧ 0 < khintchineUpperConst q ∧
      khintchineLowerConst q * (∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • a i‖ ^ q ∂(rademacherCubeMeasure ι)) ^ (1 / q) ∧
      (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • a i‖ ^ q ∂(rademacherCubeMeasure ι)) ^ (1 / q) ≤
        khintchineUpperConst q * (∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨hlo_pos, hhi_pos, hlo, hhi⟩ :=
    khintchine_scalar_bounds hq (fun i : s ↦ a i)
  have hnorm : ‖WithLp.toLp 2 (fun i : s ↦ a i)‖ = (∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, Finset.univ_eq_attach,
      Finset.sum_attach s (fun i ↦ ‖a i‖ ^ 2)]
  rw [rademacherCubeMeasure_moment_eq_rademacherMoment]
  rw [hnorm] at hlo hhi
  exact ⟨hlo_pos, hhi_pos, hlo, hhi⟩

/-- **Vector-valued `L^1`--`L^q` Kahane moment equivalence on the infinite Rademacher cube.**
For every `q ≥ 1`, every real seminormed space `E`, every finite subset `s : Finset ι`, and every
family `v : ι → E`, the first moment `∫ ω, ‖∑ i ∈ s, ω i • v i‖ ∂rademacherCubeMeasure ι` and the
`q`-th moment `(∫ ω, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂rademacherCubeMeasure ι) ^ (1 / q)` are two-sided
equivalent up to explicit universal constants depending only on `q`. -/
theorem rademacherCubeMeasure_kahane_bounds {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (v : ι → E) :
    (1 / √2) * (√(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1)))⁻¹ *
        (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂(rademacherCubeMeasure ι)) ^ (1 / q) ≤
      ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ∂(rademacherCubeMeasure ι) ∧
      ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ∂(rademacherCubeMeasure ι) ≤
        (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ^ q ∂(rademacherCubeMeasure ι)) ^ (1 / q) := by
  classical
  have h1 : ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • v i‖ ∂(rademacherCubeMeasure ι) =
      TauCeti.rademacherMomentKhintchine 1 (fun i : s ↦ v i) := by
    have hm := rademacherCubeMeasure_moment_eq_rademacherMoment s 1 v
    simpa using hm
  rw [h1, rademacherCubeMeasure_moment_eq_rademacherMoment]
  refine ⟨?_, TauCeti.rademacherMoment_mono zero_lt_one hq (fun i : s ↦ v i)⟩
  have hlo := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
    (fun i : s ↦ v i)
  have hhi := (kahane_rademacherMoment_bounds hq (fun i : s ↦ v i)).2
  set C : ℝ := √(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1))
  have hC_pos : 0 < C := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hR2 : C⁻¹ * TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i) ≤
      TauCeti.rademacherSecondMoment (fun i : s ↦ v i) := by
    rw [inv_mul_le_iff₀ hC_pos]
    exact hhi
  calc (1 / √2) * C⁻¹ * TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i)
      = (1 / √2) * (C⁻¹ * TauCeti.rademacherMomentKhintchine q (fun i : s ↦ v i)) := by ring
    _ ≤ (1 / √2) * TauCeti.rademacherSecondMoment (fun i : s ↦ v i) :=
        mul_le_mul_of_nonneg_left hR2 (by positivity)
    _ ≤ TauCeti.rademacherMomentKhintchine 1 (fun i : s ↦ v i) := hlo

end InfiniteCubeMoments

/-! ### Section 3: Two-sided `L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)` square-function equivalence -/

section SquareFunctionEquivalence

/-- Universal lower constant `c_q = (1 / √2) * (√(max 1 (2 ⌈q / 2⌉₊ - 1)))⁻¹ * A_q` in the
`L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)` Rademacher square-function equivalence. -/
def rademacherSqLowerConst (q : ℝ) : ℝ :=
  (1 / √2) * (√(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1)))⁻¹ * khintchineLowerConst q

/-- Definitional formula for `ProbabilityTheory.rademacherSqLowerConst`. -/
theorem rademacherSqLowerConst_def (q : ℝ) :
    rademacherSqLowerConst q =
      (1 / √2) * (√(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1)))⁻¹ * khintchineLowerConst q :=
  rfl

/-- `ProbabilityTheory.rademacherSqLowerConst q` is strictly positive for every `q : ℝ`. -/
theorem rademacherSqLowerConst_pos (q : ℝ) : 0 < rademacherSqLowerConst q := by
  rw [rademacherSqLowerConst_def]
  have hmax : (0 : ℝ) < √(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1)) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hlo := khintchineLowerConst_pos q
  positivity

/-- Universal upper constant
`C_q = B_q = PaperLib.BanachLocalTheory.khintchineUpperConst q` in the
`L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)` Rademacher square-function equivalence. -/
def rademacherSqUpperConst (q : ℝ) : ℝ :=
  khintchineUpperConst q

/-- Definitional formula for `ProbabilityTheory.rademacherSqUpperConst`. -/
theorem rademacherSqUpperConst_def (q : ℝ) :
    rademacherSqUpperConst q = khintchineUpperConst q :=
  rfl

/-- `ProbabilityTheory.rademacherSqUpperConst q` is strictly positive for every `q : ℝ`. -/
theorem rademacherSqUpperConst_pos (q : ℝ) : 0 < rademacherSqUpperConst q := by
  rw [rademacherSqUpperConst_def]
  exact khintchineUpperConst_pos q

private lemma enorm_rpow_two_sum_eq_ofReal {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι)
    (a : ι → 𝕜) {q : ℝ} (hq0 : 0 ≤ q) :
    ((∑ i ∈ s, ‖a i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ q =
      ENNReal.ofReal (((∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ)) ^ q) := by
  have hsum : ∑ i ∈ s, ‖a i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ i ∈ s, ‖a i‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
  have hnn : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hq0]

private lemma pointwise_khintchine_ennreal_bounds {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (a : ι → 𝕜) :
    ENNReal.ofReal (khintchineLowerConst q ^ q) *
        ((∑ i ∈ s, ‖a i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ q ≤
      (∑ ε : s → ℤˣ, ‖∑ i : s, ε i • a i‖ₑ ^ q) * (2⁻¹ : ℝ≥0∞) ^ s.card ∧
      (∑ ε : s → ℤˣ, ‖∑ i : s, ε i • a i‖ₑ ^ q) * (2⁻¹ : ℝ≥0∞) ^ s.card ≤
      ENNReal.ofReal (khintchineUpperConst q ^ q) *
        ((∑ i ∈ s, ‖a i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hlo_pos, hhi_pos, hlo, hhi⟩ :=
    khintchine_scalar_bounds hq (fun i : s ↦ a i)
  have hnorm : ‖WithLp.toLp 2 (fun i : s ↦ a i)‖ = (∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, Finset.univ_eq_attach,
      Finset.sum_attach s (fun i ↦ ‖a i‖ ^ 2)]
  rw [hnorm] at hlo hhi
  have hsq_nn : 0 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hlo_pow := Real.rpow_le_rpow (mul_nonneg hlo_pos.le hsq_nn) hlo hq0.le
  have hhi_pow := Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine q _) hhi hq0.le
  rw [Real.mul_rpow hlo_pos.le hsq_nn, TauCeti.rademacherMoment_rpow_khintchine hq0.ne'] at hlo_pow
  rw [Real.mul_rpow hhi_pos.le hsq_nn, TauCeti.rademacherMoment_rpow_khintchine hq0.ne'] at hhi_pow
  have hcard : (Fintype.card (s → ℤˣ) : ℝ) = (2 : ℝ) ^ s.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
    have hc : Fintype.card ℤˣ = 2 := by
      rw [← Finset.card_univ, TauCeti.univ_units_int, Finset.card_pair (by decide)]
    rw [hc]; push_cast; rfl
  have hexp_eq :
      (∑ ε : s → ℤˣ, ‖∑ i : s, ε i • a i‖ₑ ^ q) * (2⁻¹ : ℝ≥0∞) ^ s.card =
        ENNReal.ofReal (𝔼 ε : s → ℤˣ, ‖∑ i : s, ε i • a i‖ ^ q) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
      ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hcard,
      ← inv_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [hexp_eq, enorm_rpow_two_sum_eq_ofReal s a hq0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hlo_pos.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hhi_pos.le _)]
  exact ⟨ENNReal.ofReal_le_ofReal hlo_pow, ENNReal.ofReal_le_ofReal hhi_pow⟩

/-- **Extended-norm `L^q` Tonelli--Khintchine bounds on finite subsets.**
For any measure `ν`, any `1 ≤ q < ∞` (`q : ℝ≥0`), any finite subset `s : Finset ι`, and any family
`F : ι → α → 𝕜` of `ν`-a.e. strongly measurable functions (`[RCLike 𝕜]`), the `q`-th Rademacher
average of `eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ q` is two-sided equivalent to the
`L^q(ν)` seminorm of the finite square function `x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ 2) ^ (1/2)`. -/
theorem rademacherCubeMeasure_eLpNorm_sum_bounds {ι α 𝕜 : Type*} [MeasurableSpace α]
    [RCLike 𝕜] {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) (s : Finset ι) {F : ι → α → 𝕜}
    (hF : ∀ i ∈ s, AEStronglyMeasurable (F i) ν) :
    ENNReal.ofReal (khintchineLowerConst (q : ℝ)) *
        eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ≤
      (∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι)) ^
        (1 / (q : ℝ)) ∧
      (∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι)) ^
        (1 / (q : ℝ)) ≤
      ENNReal.ofReal (khintchineUpperConst (q : ℝ)) *
        eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν := by
  classical
  have hqR : (1 : ℝ) ≤ (q : ℝ) := mod_cast hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqR_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hqR
  have hsm_sum (ω : ι → ℤˣ) : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, ω i • F i x) ν :=
    s.aestronglyMeasurable_fun_sum fun i hi ↦ (hF i hi).const_smul (ω i)
  have hsm_eps (ε : s → ℤˣ) : AEStronglyMeasurable (fun x ↦ ∑ i : s, ε i • F i x) ν :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ (hF i.val i.property).const_smul (ε i)
  have hsm_sq : AEMeasurable
      (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ν :=
    (s.aemeasurable_fun_sum fun i hi ↦ (hF i hi).eNorm.pow_const (2 : ℝ)).pow_const (1 / 2 : ℝ)
  have hlhs_eq :
      ∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι) =
      ∫⁻ x, ((∑ ε : s → ℤˣ, ‖∑ i : s, ε i • F i x‖ₑ ^ (q : ℝ)) * (2⁻¹ : ℝ≥0∞) ^ s.card) ∂ν := by
    have heLp (ω : ι → ℤˣ) :
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) =
          ∫⁻ x, ‖∑ i : s, (s.restrict ω i) • F i x‖ₑ ^ (q : ℝ) ∂ν := by
      rw [eLpNorm_nnreal_pow_eq_lintegral hq0 (hsm_sum ω)]
      congr 1 with x
      rw [← Finset.sum_attach s]
      rfl
    simp_rw [heLp]
    rw [lintegral_restrict_rademacherCubeMeasure s
      (fun ε : s → ℤˣ ↦ ∫⁻ x, ‖∑ i : s, ε i • F i x‖ₑ ^ (q : ℝ) ∂ν)]
    dsimp only
    rw [← lintegral_finsetSum' Finset.univ
      (fun ε _ ↦ (hsm_eps ε).eNorm.pow_const (q : ℝ)),
      ← lintegral_mul_const' _ _ (ENNReal.pow_ne_top (by simp))]
  have hsq_eq :
      eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ^ (q : ℝ) =
        ∫⁻ x, ((∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (q : ℝ) ∂ν := by
    rw [eLpNorm_nnreal_pow_eq_lintegral hq0 hsm_sq.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
  have hlo_int :
      ENNReal.ofReal (khintchineLowerConst (q : ℝ) ^ (q : ℝ)) *
        eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ^ (q : ℝ) ≤
      ∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι) := by
    rw [hsq_eq, hlhs_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ (pointwise_khintchine_ennreal_bounds hqR s (fun i ↦ F i x)).1
  have hhi_int :
      ∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι) ≤
      ENNReal.ofReal (khintchineUpperConst (q : ℝ) ^ (q : ℝ)) *
        eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ^ (q : ℝ) := by
    rw [hsq_eq, hlhs_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ (pointwise_khintchine_ennreal_bounds hqR s (fun i ↦ F i x)).2
  have hlo_pos := khintchineLowerConst_pos (q : ℝ)
  have hhi_pos := khintchineUpperConst_pos (q : ℝ)
  have hrpow_const (c : ℝ) (hc : 0 ≤ c) (z : ℝ≥0∞) :
      (ENNReal.ofReal (c ^ (q : ℝ)) * z ^ (q : ℝ)) ^ (1 / (q : ℝ)) = ENNReal.ofReal c * z := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_nonneg hc (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (khintchineLowerConst (q : ℝ)) *
          eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν
        = (ENNReal.ofReal (khintchineLowerConst (q : ℝ) ^ (q : ℝ)) *
            eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ^ (q : ℝ)) ^
            (1 / (q : ℝ)) := (hrpow_const _ hlo_pos.le _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow hlo_int (by positivity)
  · calc (∫⁻ ω : ι → ℤˣ,
          eLpNorm (fun x ↦ ∑ i ∈ s, ω i • F i x) q ν ^ (q : ℝ) ∂(rademacherCubeMeasure ι)) ^
          (1 / (q : ℝ))
        ≤ (ENNReal.ofReal (khintchineUpperConst (q : ℝ) ^ (q : ℝ)) *
            eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ^ (q : ℝ)) ^
            (1 / (q : ℝ)) := ENNReal.rpow_le_rpow hhi_int (by positivity)
      _ = ENNReal.ofReal (khintchineUpperConst (q : ℝ)) *
            eLpNorm (fun x ↦ (∑ i ∈ s, ‖F i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν :=
          hrpow_const _ hhi_pos.le _

private lemma norm_sum_toLp_rpow_eq_lintegral {ι α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) (s : Finset ι) {F : ι → Lp 𝕜 q ν}
    (ω : ι → ℤˣ) :
    let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ) =
      (eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)).toReal := by
  classical
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hcoe : ((∑ i ∈ s, ω i • F i : Lp 𝕜 q ν) : α → 𝕜) =ᵐ[ν]
      fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero 𝕜 q ν] with x hx
      exact hx
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hadd := Lp.coeFn_add (ω i • F i) (∑ j ∈ s, ω j • F j)
      have hsmul := Lp.coeFn_smul (ω i : 𝕜) (F i)
      filter_upwards [hadd, hsmul, ih] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply]
      rw [Finset.sum_insert hi]
      have hx2' : ((ω i • F i : Lp 𝕜 q ν) : α → 𝕜) x = ω i • (F i : α → 𝕜) x := by
        simpa [Units.smul_def, Int.cast_smul_eq_zsmul] using hx2
      rw [hx2', hx3]
  have hnorm : ‖∑ i ∈ s, ω i • F i‖ =
      (eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
  rw [hnorm, ENNReal.toReal_rpow]

private lemma eLpNorm_finset_sum_le_sum {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) (s : Finset ι)
    (g : ι → α → E) (hg : ∀ i, AEStronglyMeasurable (g i) ν) :
    eLpNorm (fun x ↦ ∑ i ∈ s, g i x) q ν ≤ ∑ i ∈ s, eLpNorm (g i) q ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hb : AEStronglyMeasurable (fun x ↦ ∑ j ∈ s, g j x) ν :=
      s.aestronglyMeasurable_fun_sum fun j _ ↦ hg j
    have hsum_add : (fun x ↦ ∑ j ∈ insert i s, g j x) =
        g i + fun x ↦ ∑ j ∈ s, g j x := by
      ext x; exact Finset.sum_insert hi
    rw [Finset.sum_insert hi, hsum_add]
    exact (eLpNorm_add_le (f := g i) (g := fun x ↦ ∑ j ∈ s, g j x) hq).trans
      (add_le_add_right ih _)

private lemma eLpNorm_finset_sum_sq_lt_top {ι α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) (s : Finset ι) (F : ι → Lp 𝕜 q ν) :
    eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν < ∞ := by
  classical
  have hF_meas : ∀ i ∈ s, AEStronglyMeasurable (fun x ↦ (F i : α → 𝕜) x) ν :=
    fun i _ ↦ Lp.aestronglyMeasurable (F i)
  have hsq_sm : AEStronglyMeasurable
      (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ν :=
    ((s.aemeasurable_fun_sum fun i hi ↦ (hF_meas i hi).eNorm.pow_const 2).pow_const
      (1 / 2)).aestronglyMeasurable
  have hpt : ∀ x, ((∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
      ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ := fun x ↦ by
    have hsq_le : ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ) ≤
        (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) ^ (2 : ℝ) := by
      calc ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)
          ≤ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ * (∑ j ∈ s, ‖(F j : α → 𝕜) x‖ₑ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [ENNReal.rpow_two, sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j ↦ ‖(F j : α → 𝕜) x‖ₑ) (fun _ _ ↦ bot_le) hi)
              bot_le
        _ = (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) ^ (2 : ℝ) := by
            rw [← Finset.sum_mul, ENNReal.rpow_two, sq]
    calc (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq_le (by positivity)
      _ = ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  have hmono :
      eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ≤
        eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) q ν :=
    eLpNorm_mono_eNorm_ae hsq_sm (ae_of_all ν fun x ↦ by
      simpa only [eNorm_eq_self] using hpt x)
  have hsum_lt : eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) q ν < ∞ := by
    have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
    have htri : eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) q ν ≤
        ∑ i ∈ s, eLpNorm (fun x ↦ ‖(F i : α → 𝕜) x‖ₑ) q ν := by
      have hsub : eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖) q ν ≤
          ∑ i ∈ s, eLpNorm (fun x ↦ ‖(F i : α → 𝕜) x‖) q ν :=
        eLpNorm_finset_sum_le_sum hq1 s (fun i x ↦ ‖(F i : α → 𝕜) x‖)
          (fun i ↦ (Lp.aestronglyMeasurable (F i)).norm)
      have ha : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) ν :=
        (s.aemeasurable_fun_sum fun i _ ↦
          (Lp.aestronglyMeasurable (F i)).eNorm).aestronglyMeasurable
      have hb : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖) ν :=
        s.aestronglyMeasurable_fun_sum fun i _ ↦ (Lp.aestronglyMeasurable (F i)).norm
      have heq1 : eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ) q ν =
          eLpNorm (fun x ↦ ∑ i ∈ s, ‖(F i : α → 𝕜) x‖) q ν := by
        refine le_antisymm (eLpNorm_mono_eNorm_ae ha (ae_of_all ν fun x ↦ ?_))
            (eLpNorm_mono_eNorm_ae hb (ae_of_all ν fun x ↦ ?_))
        · rw [eNorm_eq_self, Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).le
          rw [← ofReal_norm]
        · rw [eNorm_eq_self, Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).ge
          rw [← ofReal_norm]
      have heq2 : ∀ i, eLpNorm (fun x ↦ ‖(F i : α → 𝕜) x‖ₑ) q ν =
          eLpNorm (fun x ↦ ‖(F i : α → 𝕜) x‖) q ν := fun i ↦ by
        refine le_antisymm
            (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable (F i)).eNorm.aestronglyMeasurable
              (ae_of_all ν fun x ↦ ?_))
            (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable (F i)).norm
              (ae_of_all ν fun x ↦ ?_))
        · rw [eNorm_eq_self, Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]
        · rw [eNorm_eq_self, Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]
      simpa only [heq1, heq2] using hsub
    refine htri.trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ ?_)
    have hle_lp : eLpNorm (fun x ↦ ‖(F i : α → 𝕜) x‖ₑ) q ν ≤ eLpNorm (F i : α → 𝕜) q ν :=
      eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable (F i)).eNorm.aestronglyMeasurable
        (ae_of_all ν fun x ↦ by simp)
    exact hle_lp.trans_lt (Lp.eLpNorm_lt_top (F i))
  exact hmono.trans_lt hsum_lt

/-- **Bochner-integral `L^1(Ω; L^q(ν))`--`L^q(ν; ℓ^2)` square-function equivalence on finite
subsets.**
For any measure `ν`, any `1 ≤ q < ∞` (`q : ℝ≥0`), any finite subset `s : Finset ι`, and any family
`F : ι → Lp 𝕜 q ν`, the Rademacher expectation `∫ ω, ‖∑ i ∈ s, ω i • F i‖` is two-sided
equivalent (with universal constants `rademacherSqLowerConst q` and `rademacherSqUpperConst q`)
to the `L^q(ν)` norm `(eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ 2) ^ (1/2)) q ν).toReal`. -/
theorem rademacherCubeMeasure_integral_norm_sum_Lp_bounds {ι α 𝕜 : Type*} [MeasurableSpace α]
    [RCLike 𝕜] {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) (s : Finset ι) (F : ι → Lp 𝕜 q ν) :
    let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    rademacherSqLowerConst (q : ℝ) *
        (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal ≤
      ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ∂(rademacherCubeMeasure ι) ∧
      ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ∂(rademacherCubeMeasure ι) ≤
      rademacherSqUpperConst (q : ℝ) *
        (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal := by
  classical
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := mod_cast hq
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hqR_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hqR
  have hF_meas : ∀ i ∈ s, AEStronglyMeasurable (fun x ↦ (F i : α → 𝕜) x) ν :=
    fun i _ ↦ Lp.aestronglyMeasurable (F i)
  have heLp_sq_lt_top := eLpNorm_finset_sum_sq_lt_top hq s F
  obtain ⟨hlo_enn, hhi_enn⟩ := rademacherCubeMeasure_eLpNorm_sum_bounds hq s hF_meas
  have hrhs_lt_top :
      (∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)
          ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) < ∞ :=
    hhi_enn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top heLp_sq_lt_top)
  have hlhs_rpow_eq :
      (∫⁻ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)
          ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) =
        ENNReal.ofReal ((∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
          ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ))) := by
    have hfin_int :
        (∫⁻ ω : ι → ℤˣ,
          eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)
            ∂(rademacherCubeMeasure ι)) ≠ ∞ := by
      intro hinf
      have htop : (∞ : ℝ≥0∞) ^ (1 / (q : ℝ)) < ∞ := hinf ▸ hrhs_lt_top
      rw [ENNReal.top_rpow_of_pos (by positivity)] at htop
      exact lt_irrefl ∞ htop
    have hΦ_eq : ∀ ω : ι → ℤˣ,
        eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ) =
          ENNReal.ofReal (‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)) := fun ω ↦ by
      rw [norm_sum_toLp_rpow_eq_lintegral hq s ω]
      have hle : eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν < ∞ := by
        have htri : eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ≤
            ∑ i ∈ s, eLpNorm (fun x ↦ ω i • (F i : α → 𝕜) x) q ν :=
          eLpNorm_finset_sum_le_sum hq1 s (fun i x ↦ ω i • (F i : α → 𝕜) x)
            fun i ↦ (Lp.aestronglyMeasurable (F i)).const_smul _
        refine htri.trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ ?_)
        have hsm : (fun x ↦ ω i • (F i : α → 𝕜) x) =
            (ω i : 𝕜) • (F i : α → 𝕜) := by
          ext x; simp [Units.smul_def]
        rw [hsm, eLpNorm_const_smul]
        exact ENNReal.mul_lt_top (by simp) (Lp.eLpNorm_lt_top (F i))
      rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hle.ne)]
    have hsm_norm : Integrable (fun ω : ι → ℤˣ ↦ ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ))
        (rademacherCubeMeasure ι) := by
      have hmeas : StronglyMeasurable (fun ω : ι → ℤˣ ↦ ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)) := by
        have hrest : Measurable (s.restrict : (ι → ℤˣ) → (s → ℤˣ)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply i.val
        have hs' : StronglyMeasurable
            (fun ω : ι → ℤˣ ↦ ‖∑ i : s, (s.restrict ω i) • F i‖ ^ (q : ℝ)) :=
          (stronglyMeasurable_from_finset_unitsInt s
            (fun ε : s → ℤˣ ↦ ‖∑ i : s, ε i • F i‖ ^ (q : ℝ))).comp_measurable hrest
        convert hs' using 1
        ext ω
        rw [← Finset.sum_attach s (fun i ↦ ω i • F i)]
        rfl
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      simp only [hasFiniteIntegral_iff_eNorm]
      have heq : ∫⁻ ω, ‖‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)‖ₑ ∂(rademacherCubeMeasure ι) =
          ∫⁻ ω, eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)
            ∂(rademacherCubeMeasure ι) := by
        refine lintegral_congr fun ω ↦ ?_
        rw [hΦ_eq ω, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact heq ▸ hfin_int.lt_top
    have hint_eq :
        ∫⁻ ω : ι → ℤˣ,
          eLpNorm (fun x ↦ ∑ i ∈ s, ω i • (F i : α → 𝕜) x) q ν ^ (q : ℝ)
            ∂(rademacherCubeMeasure ι) =
          ENNReal.ofReal (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
            ∂(rademacherCubeMeasure ι)) := by
      simp_rw [hΦ_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hsm_norm
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
    rw [hint_eq, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
  have hmoment_bounds :
      khintchineLowerConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal ≤
        (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
          ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) ∧
        (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
          ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) ≤
        khintchineUpperConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal := by
    rw [hlhs_rpow_eq] at hlo_enn hhi_enn
    have hint_nn : 0 ≤ (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
        ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    constructor
    · have htoR := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlo_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (khintchineLowerConst_pos _).le,
        ENNReal.toReal_ofReal hint_nn] at htoR
      exact htoR
    · have htoR := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top heLp_sq_lt_top.ne) hhi_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (khintchineUpperConst_pos _).le,
        ENNReal.toReal_ofReal hint_nn] at htoR
      exact htoR
  obtain ⟨hK_lo, hK_hi⟩ :=
    rademacherCubeMeasure_kahane_bounds hqR s (fun i ↦ F i)
  have hK_lo_pos : (0 : ℝ) < (1 / √2) * (√(max 1 (2 * (⌈(q : ℝ) / 2⌉₊ : ℝ) - 1)))⁻¹ := by
    have hmax : (0 : ℝ) < √(max 1 (2 * (⌈(q : ℝ) / 2⌉₊ : ℝ) - 1)) :=
      Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    positivity
  refine ⟨?_, ?_⟩
  · calc rademacherSqLowerConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal
        = ((1 / √2) * (√(max 1 (2 * (⌈(q : ℝ) / 2⌉₊ : ℝ) - 1)))⁻¹) *
            (khintchineLowerConst (q : ℝ) *
              (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
                q ν).toReal) := by
          rw [rademacherSqLowerConst_def]; ring
      _ ≤ ((1 / √2) * (√(max 1 (2 * (⌈(q : ℝ) / 2⌉₊ : ℝ) - 1)))⁻¹) *
            (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
              ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hmoment_bounds.1 hK_lo_pos.le
      _ ≤ ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ∂(rademacherCubeMeasure ι) := hK_lo
  · calc ∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ∂(rademacherCubeMeasure ι)
        ≤ (∫ ω : ι → ℤˣ, ‖∑ i ∈ s, ω i • F i‖ ^ (q : ℝ)
              ∂(rademacherCubeMeasure ι)) ^ (1 / (q : ℝ)) := hK_hi
      _ ≤ khintchineUpperConst (q : ℝ) *
            (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
              q ν).toReal := hmoment_bounds.2
      _ = rademacherSqUpperConst (q : ℝ) *
            (eLpNorm (fun x ↦ (∑ i ∈ s, ‖(F i : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
              q ν).toReal := by
          rw [rademacherSqUpperConst_def]

/-- **Extended-norm `L^q` Tonelli--Khintchine bounds for countable families via `iSup`.**
For any measure `ν`, any `1 ≤ q < ∞` (`q : ℝ≥0`), and any sequence `F : ℕ → α → 𝕜` of `ν`-a.e.
strongly measurable functions, the supremum over finite prefixes `N` of the `q`-th Rademacher
average is two-sided equivalent to `eLpNorm (fun x ↦ (∑' j, ‖F j x‖ₑ ^ 2) ^ (1/2)) q ν`. -/
theorem rademacherCubeMeasure_iSup_eLpNorm_sum_bounds {α 𝕜 : Type*} [MeasurableSpace α]
    [RCLike 𝕜] {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) {F : ℕ → α → 𝕜}
    (hF : ∀ j : ℕ, AEStronglyMeasurable (F j) ν) :
    ENNReal.ofReal (khintchineLowerConst (q : ℝ)) *
        eLpNorm (fun x ↦ (∑' j : ℕ, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν ≤
      ⨆ N : ℕ, (∫⁻ ω : ℕ → ℤˣ,
        eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, ω j • F j x) q ν ^ (q : ℝ)
          ∂(rademacherCubeMeasure ℕ)) ^ (1 / (q : ℝ)) ∧
      ⨆ N : ℕ, (∫⁻ ω : ℕ → ℤˣ,
        eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, ω j • F j x) q ν ^ (q : ℝ)
          ∂(rademacherCubeMeasure ℕ)) ^ (1 / (q : ℝ)) ≤
      ENNReal.ofReal (khintchineUpperConst (q : ℝ)) *
        eLpNorm (fun x ↦ (∑' j : ℕ, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν := by
  let G : ℕ → α → ℝ≥0∞ := fun N x ↦
    (∑ j ∈ Finset.range N, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hG : ∀ x, (∑' j : ℕ, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ⨆ N, G N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by positivity), ENNReal.tsum_eq_iSup_nat]
  have hmeas : ∀ N, AEMeasurable (G N) ν := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hF j).eNorm.pow_const 2).pow_const (1 / 2)
  have hmono : ∀ x, Monotone fun N ↦ G N x := fun x a b hab ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) (by positivity)
  have heLp_sup :
      eLpNorm (fun x ↦ (∑' j : ℕ, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν =
        ⨆ N : ℕ, eLpNorm (G N) q ν := by
    have hfun : (fun x ↦ (∑' j : ℕ, ‖F j x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) =
        fun x ↦ ⨆ N, G N x := funext hG
    rw [hfun]
    exact eLpNorm_iSup_eq_iSup_eLpNorm hmeas (ae_of_all ν hmono)
  rw [heLp_sup, ENNReal.mul_iSup]
  refine ⟨iSup_le fun N ↦ ?_, iSup_le fun N ↦ ?_⟩
  · exact ((rademacherCubeMeasure_eLpNorm_sum_bounds hq (Finset.range N)
      fun j _ ↦ hF j).1).trans (le_iSup (fun M : ℕ ↦ (∫⁻ ω : ℕ → ℤˣ,
      eLpNorm (fun x ↦ ∑ j ∈ Finset.range M, ω j • F j x) q ν ^ (q : ℝ)
        ∂(rademacherCubeMeasure ℕ)) ^ (1 / (q : ℝ))) N)
  · have hstep : (∫⁻ ω : ℕ → ℤˣ,
        eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, ω j • F j x) q ν ^ (q : ℝ)
          ∂(rademacherCubeMeasure ℕ)) ^ (1 / (q : ℝ)) ≤
        ENNReal.ofReal (khintchineUpperConst (q : ℝ)) * eLpNorm (G N) q ν :=
      (rademacherCubeMeasure_eLpNorm_sum_bounds hq (Finset.range N) fun j _ ↦ hF j).2
    exact hstep.trans (mul_le_mul_of_nonneg_left (le_iSup (fun M : ℕ ↦ eLpNorm (G M) q ν) N)
      bot_le)

/-- **Bochner-integral `iSup` square-function equivalence for countable families in `Lp`.**
For any measure `ν`, any `1 ≤ q < ∞` (`q : ℝ≥0`), and any sequence `F : ℕ → Lp 𝕜 q ν`,
the supremum over finite prefixes `N` of the Rademacher expectation `∫ ω, ‖∑ j < N, ω j • F j‖`
is finite if and only if the full pointwise `ℓ²` square function lies in `L^q(ν)`, and in both
cases satisfies the two-sided Kahane–Khintchine equivalence. -/
theorem rademacherCubeMeasure_iSup_integral_norm_sum_Lp_bounds {α 𝕜 : Type*} [MeasurableSpace α]
    [RCLike 𝕜] {ν : Measure α} {q : ℝ≥0} (hq : 1 ≤ q) (F : ℕ → Lp 𝕜 q ν) :
    let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
    (BddAbove (Set.range fun N : ℕ ↦
      ∫ ω : ℕ → ℤˣ, ‖∑ j ∈ Finset.range N, ω j • F j‖ ∂(rademacherCubeMeasure ℕ)) ↔
      eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν < ∞) ∧
    (eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν < ∞ →
      rademacherSqLowerConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal ≤
        ⨆ N : ℕ, ∫ ω : ℕ → ℤˣ, ‖∑ j ∈ Finset.range N, ω j • F j‖ ∂(rademacherCubeMeasure ℕ) ∧
        ⨆ N : ℕ, ∫ ω : ℕ → ℤˣ, ‖∑ j ∈ Finset.range N, ω j • F j‖ ∂(rademacherCubeMeasure ℕ) ≤
        rademacherSqUpperConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
            q ν).toReal) := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  let G : ℕ → α → ℝ≥0∞ := fun N x ↦
    (∑ j ∈ Finset.range N, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let I : ℕ → ℝ := fun N ↦
    ∫ ω : ℕ → ℤˣ, ‖∑ j ∈ Finset.range N, ω j • F j‖ ∂(rademacherCubeMeasure ℕ)
  have hG : ∀ x, (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ⨆ N, G N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by positivity), ENNReal.tsum_eq_iSup_nat]
  have hmeas : ∀ N, AEMeasurable (G N) ν := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable (F j)).eNorm.pow_const 2).pow_const (1 / 2)
  have hmonoG : ∀ x, Monotone fun N ↦ G N x := fun x a b hab ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) (by positivity)
  have heLp_sup :
      eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν =
        ⨆ N : ℕ, eLpNorm (G N) q ν := by
    have hfun : (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) =
        fun x ↦ ⨆ N, G N x := funext hG
    rw [hfun]
    exact eLpNorm_iSup_eq_iSup_eLpNorm hmeas (ae_of_all ν hmonoG)
  have hfin_G : ∀ N, eLpNorm (G N) q ν < ∞ := fun N ↦
    eLpNorm_finset_sum_sq_lt_top hq (Finset.range N) F
  have hlo_pos := rademacherSqLowerConst_pos (q : ℝ)
  have hhi_pos := rademacherSqUpperConst_pos (q : ℝ)
  have hbnd : ∀ N, rademacherSqLowerConst (q : ℝ) * (eLpNorm (G N) q ν).toReal ≤ I N ∧
      I N ≤ rademacherSqUpperConst (q : ℝ) * (eLpNorm (G N) q ν).toReal :=
    fun N ↦ rademacherCubeMeasure_integral_norm_sum_Lp_bounds hq (Finset.range N) F
  have hiff : BddAbove (Set.range I) ↔
      eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν < ∞ := by
    constructor
    · rintro ⟨M, hM⟩
      have hsup_le : ⨆ N, eLpNorm (G N) q ν ≤
          ENNReal.ofReal (M / rademacherSqLowerConst (q : ℝ)) := by
        refine iSup_le fun N ↦ ?_
        have h1 := (hbnd N).1.trans (hM ⟨N, rfl⟩)
        have h2 : (eLpNorm (G N) q ν).toReal ≤ M / rademacherSqLowerConst (q : ℝ) :=
          (le_div_iff₀' hlo_pos).2 h1
        calc eLpNorm (G N) q ν = ENNReal.ofReal (eLpNorm (G N) q ν).toReal :=
              (ENNReal.ofReal_toReal (hfin_G N).ne).symm
          _ ≤ ENNReal.ofReal (M / rademacherSqLowerConst (q : ℝ)) := ENNReal.ofReal_le_ofReal h2
      rw [heLp_sup]
      exact hsup_le.trans_lt ENNReal.ofReal_lt_top
    · intro hlt
      refine ⟨rademacherSqUpperConst (q : ℝ) *
          (eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal,
        ?_⟩
      rintro _ ⟨N, rfl⟩
      refine (hbnd N).2.trans (mul_le_mul_of_nonneg_left ?_ hhi_pos.le)
      exact ENNReal.toReal_mono hlt.ne (heLp_sup ▸ le_iSup (fun M : ℕ ↦ eLpNorm (G M) q ν) N)
  refine ⟨hiff, fun hlt ↦ ⟨?_, ?_⟩⟩
  · have hbdd : BddAbove (Set.range I) := hiff.2 hlt
    have hbddG : BddAbove (Set.range fun N : ℕ ↦ (eLpNorm (G N) q ν).toReal) := by
      refine ⟨(eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
        q ν).toReal, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact ENNReal.toReal_mono hlt.ne (heLp_sup ▸ le_iSup (fun M : ℕ ↦ eLpNorm (G M) q ν) N)
    have hsup_toReal :
        (eLpNorm (fun x ↦ (∑' j : ℕ, ‖(F j : α → 𝕜) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) q ν).toReal =
          ⨆ N : ℕ, (eLpNorm (G N) q ν).toReal := by
      apply le_antisymm
      · rw [← ENNReal.ofReal_le_ofReal_iff (Real.iSup_nonneg fun N ↦ ENNReal.toReal_nonneg),
          ENNReal.ofReal_toReal hlt.ne, heLp_sup]
        refine iSup_le fun N ↦ ?_
        rw [← ENNReal.ofReal_toReal (hfin_G N).ne]
        exact ENNReal.ofReal_le_ofReal (le_ciSup hbddG N)
      · exact ciSup_le fun N ↦ ENNReal.toReal_mono hlt.ne
          (heLp_sup ▸ le_iSup (fun M : ℕ ↦ eLpNorm (G M) q ν) N)
    rw [hsup_toReal]
    have hbddMul :
        BddAbove (Set.range fun N : ℕ ↦
          rademacherSqLowerConst (q : ℝ) * (eLpNorm (G N) q ν).toReal) := by
      obtain ⟨B, hB⟩ := hbddG
      refine ⟨rademacherSqLowerConst (q : ℝ) * B, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB ⟨N, rfl⟩) hlo_pos.le
    have hmul_sup : rademacherSqLowerConst (q : ℝ) * ⨆ N : ℕ, (eLpNorm (G N) q ν).toReal =
        ⨆ N : ℕ, rademacherSqLowerConst (q : ℝ) * (eLpNorm (G N) q ν).toReal := by
      apply le_antisymm
      · by_cases hG0 : ⨆ N : ℕ, (eLpNorm (G N) q ν).toReal = 0
        · rw [hG0, mul_zero]
          exact le_ciSup_of_le hbddMul 0 (by positivity)
        · rw [← le_div_iff₀' hlo_pos]
          refine ciSup_le fun N ↦ ?_
          rw [le_div_iff₀' hlo_pos]
          exact le_ciSup hbddMul N
      · exact ciSup_le fun N ↦ mul_le_mul_of_nonneg_left (le_ciSup hbddG N) hlo_pos.le
    rw [hmul_sup]
    exact ciSup_le fun N ↦ (hbnd N).1.trans (le_ciSup hbdd N)
  · refine ciSup_le fun N ↦ (hbnd N).2.trans (mul_le_mul_of_nonneg_left ?_ hhi_pos.le)
    exact ENNReal.toReal_mono hlt.ne (heLp_sup ▸ le_iSup (fun M : ℕ ↦ eLpNorm (G M) q ν) N)

end SquareFunctionEquivalence

end ProbabilityTheory
