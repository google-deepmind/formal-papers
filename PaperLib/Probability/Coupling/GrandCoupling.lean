module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kleinberg–Tardos and Angel–Spinka Grand Coupling on Finite Spaces

This module formalizes the exponential-race / uniform-power **grand coupling** of Kleinberg–Tardos
(2002) and Angel–Spinka (2019) on finite measurable spaces with measurable singletons:

1. **Canonical product probability space and probability-scale total variation**:
   `ProbabilityTheory.grandCouplingMeasure` equips `κ → ℝ` with the finite product of Lebesgue
   measure restricted to `(0, 1)`, and `ProbabilityTheory.probTvDist_eq_half_sum_abs` characterizes
   the `[0, 1]`-valued total variation distance `ProbabilityTheory.probTvDist μ ν` (reused from
   `PaperLib.Probability.StatisticalMechanics.LocalSpecification`) as
   `(1 / 2) * ∑ k, |μ.real {k} - ν.real {k}|` for finite measures on finite spaces.
2. **Grand coupling map and marginal laws**: `ProbabilityTheory.grandCouplingMap` assigns to each
   measure `μ` on a nonempty finite space `κ` the measurable minimizer of the weighted exponential
   race `-Real.log (ω k) / μ.real {k}` (with `⊤` for zero-mass atoms and deterministic
   tie-breaking via `Fintype.truncEquivFin κ`), and `ProbabilityTheory.hasLaw_grandCouplingMap`
   proves that `grandCouplingMap μ` has exact law `μ` under `grandCouplingMeasure κ`.
3. **Universal pairwise disagreement bound and tightness**:
   `ProbabilityTheory.measureReal_ne_grandCouplingMap_le` proves the sharp bound
   `P.real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} ≤ 2 * d / (1 + d)` where
   `d = probTvDist μ ν`, `ProbabilityTheory.exists_grandCoupling` packages simultaneous coupling of
   arbitrary families of probability measures, and explicit examples on `Bool` and `Fin 3`
   establish exact tightness of the `2 * d / (1 + d)` bound.

## Main declarations

* `ProbabilityTheory.grandCouplingMeasure`, `ProbabilityTheory.grandCouplingMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureGrandCouplingMeasure`: canonical product probability
  measure on `κ → ℝ`.
* `ProbabilityTheory.probTvDist_eq_half_tvDist`, `ProbabilityTheory.probTvDist_eq_half_sum_abs`:
  finite-space singleton-sum representation of `ProbabilityTheory.probTvDist`.
* `ProbabilityTheory.grandCouplingMap`, `ProbabilityTheory.grandCouplingMap_def`,
  `ProbabilityTheory.measurable_grandCouplingMap`, `ProbabilityTheory.hasLaw_grandCouplingMap`:
  measurable grand coupling assignment and marginal law theorem.
* `ProbabilityTheory.measureReal_ne_grandCouplingMap_le`,
  `ProbabilityTheory.measureReal_ne_grandCouplingMap_le_two_mul`,
  `ProbabilityTheory.exists_grandCoupling`: sharp `2 * d / (1 + d)` and `2 * d` disagreement
  bounds and universal simultaneous grand coupling existence.
* `ProbabilityTheory.grandCoupling_bool_sharpness`,
  `ProbabilityTheory.grandCoupling_fin3_sharpness`: exact tightness of the disagreement bound
  on `Bool` and `Fin 3`.

## References

* Ron Peretz, Dean Kraizberg, *Entropy Bounds for Local Coordination and Graph Amenability*,
  arXiv:2606.01963 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Canonical Product Probability Space and Probability-Scale Total Variation -/

section MeasureAndTV

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) where
  measure_univ := by simp

/-- The canonical uniform product measure on `κ → ℝ`, defined as the finite product of Lebesgue
measure restricted to `(0, 1)` across coordinates `k : κ`. -/
@[expose]
def grandCouplingMeasure (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi (fun _ : κ ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Definitional unfolding of `ProbabilityTheory.grandCouplingMeasure`. -/
theorem grandCouplingMeasure_def (κ : Type*) [Fintype κ] :
    grandCouplingMeasure κ = Measure.pi (fun _ : κ ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  rfl

/-- `grandCouplingMeasure κ` is a probability measure on `κ → ℝ`. -/
instance instIsProbabilityMeasureGrandCouplingMeasure (κ : Type*) [Fintype κ] :
    IsProbabilityMeasure (grandCouplingMeasure κ) where
  measure_univ := by
    have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      isProbabilityMeasure_volume_Ioo
    have huniv : (Set.univ : Set (κ → ℝ)) = Set.pi Set.univ (fun _ : κ ↦ Set.univ) := by
      ext
      simp
    rw [grandCouplingMeasure_def, huniv, Measure.pi_pi]
    simp

private lemma sum_measureReal_singleton_eq_one {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (μ : Measure κ) [IsProbabilityMeasure μ] :
    ∑ k : κ, μ.real {k} = 1 := by
  have huniv : (⋃ k ∈ (Finset.univ : Finset κ), ({k} : Set κ)) = Set.univ := by
    ext k
    simp
  rw [← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun k _ ↦ measurableSet_singleton k), huniv]
  simp [Measure.real]

private lemma measureReal_eq_sum_filter {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (μ : Measure κ) [IsFiniteMeasure μ] (s : Set κ)
    [DecidablePred (· ∈ s)] :
    μ.real s = ∑ k ∈ Finset.univ.filter (· ∈ s), μ.real {k} := by
  have hs_eq : s = ⋃ k ∈ Finset.univ.filter (· ∈ s), ({k} : Set κ) := by
    ext k
    simp
  conv_lhs => rw [hs_eq]
  rw [← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun k _ ↦ measurableSet_singleton k)]

/-- `ProbabilityTheory.probTvDist μ ν` equals half of Mathlib's `MeasureTheory.tvDist μ ν`. -/
theorem probTvDist_eq_half_tvDist {κ : Type*} [MeasurableSpace κ]
    (μ ν : Measure κ) :
    probTvDist μ ν = tvDist μ ν / 2 := by
  rw [probTvDist_def]
  ring

/-- For finite measures on a finite space with measurable singletons, `probTvDist μ ν` equals
half the $\ell^1$ sum of singleton mass differences. -/
theorem probTvDist_eq_half_sum_abs {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (μ ν : Measure κ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = (1 / 2 : ℝ) * ∑ k : κ, |μ.real {k} - ν.real {k}| := by
  classical
  rw [probTvDist_def, tvDist_eq_iSup_finPartition_abs]
  have hupper : ∀ P : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ))),
      ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ ∑ k : κ, |μ.real {k} - ν.real {k}| := by
    intro P
    have h1 : ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤
        ∑ p ∈ P.parts, ∑ k ∈ Finset.univ.filter (· ∈ (p : Set κ)),
          |μ.real {k} - ν.real {k}| := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [measureReal_eq_sum_filter μ (p : Set κ), measureReal_eq_sum_filter ν (p : Set κ),
        ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs (fun k ↦ μ.real {k} - ν.real {k})
        (Finset.univ.filter (· ∈ (p : Set κ)))
    refine h1.trans_eq ?_
    rw [← Finset.sum_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hk : k ∈ (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ))).val := mem_univ k
      rw [← P.sup_parts] at hk
      change k ∈ (P.parts.sup id : Subtype (MeasurableSet (α := κ))).val at hk
      have hsup : (P.parts.sup id : Subtype (MeasurableSet (α := κ))).val =
          ⋃ p ∈ P.parts, (p : Set κ) := by
        induction P.parts using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sup_insert]
          simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
          change a.val ∪ (s.sup id).val = a.val ∪ ⋃ p ∈ s, p.val
          rw [ih]
      rw [hsup, Set.mem_iUnion₂] at hk
      obtain ⟨p, hp, hkp⟩ := hk
      exact ⟨p, hp, hkp⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint (Finset.univ.filter (· ∈ (p₁ : Set κ)))
        (Finset.univ.filter (· ∈ (p₂ : Set κ)))
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact (disjoint_iff_inf_le.mp (P.disjoint hp₁ hp₂ hne)) ⟨hk₁, hk₂⟩
  have hbdd : BddAbove (range fun P : Finpartition
      (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ))) ↦
      ∑ p ∈ P.parts, |μ.real p - ν.real p|) :=
    ⟨∑ k : κ, |μ.real {k} - ν.real {k}|, by rintro _ ⟨P, rfl⟩; exact hupper P⟩
  let f : κ → Subtype (MeasurableSet (α := κ)) := fun k ↦ ⟨{k}, measurableSet_singleton k⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Set.singleton_injective (congrArg Subtype.val h)
  let P₀ : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ))) :=
    { parts := Finset.univ.image f
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro p₁ hp₁ p₂ hp₂ hne
        rcases Finset.mem_image.mp hp₁ with ⟨k₁, -, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨k₂, -, rfl⟩
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg f h)
        change Disjoint (f k₁) (f k₂)
        rw [disjoint_iff_inf_le]
        rintro x ⟨hx₁, hx₂⟩
        exact hk (Eq.symm hx₁ ▸ hx₂)
      sup_parts := by
        ext k
        simp only [Finset.sup_image, Function.comp_def, mem_univ, iff_true]
        have hsup : (Finset.univ.sup f : Subtype (MeasurableSet (α := κ))).val =
            ⋃ j ∈ (Finset.univ : Finset κ), ({j} : Set κ) := by
          induction (Finset.univ : Finset κ) using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sup_insert]
            simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
            change ({a} : Set κ) ∪ (s.sup f).val = ({a} : Set κ) ∪ ⋃ j ∈ s, ({j} : Set κ)
            rw [ih]
        change k ∈ (Finset.univ.sup f : Subtype (MeasurableSet (α := κ))).val
        rw [hsup, Set.mem_iUnion₂]
        exact ⟨k, Finset.mem_univ k, rfl⟩
      bot_notMem := by
        intro hbot
        rcases Finset.mem_image.mp hbot with ⟨k, -, hk⟩
        have : k ∈ (⊥ : Subtype (MeasurableSet (α := κ))).val := hk ▸ mem_singleton k
        exact this }
  have hlower : ∑ k : κ, |μ.real {k} - ν.real {k}| ≤
      ⨆ (P : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ)))),
        ∑ p ∈ P.parts, |μ.real p - ν.real p| := by
    have hP₀ : ∑ p ∈ P₀.parts, |μ.real p - ν.real p| = ∑ k : κ, |μ.real {k} - ν.real {k}| :=
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)
    exact hP₀ ▸ le_ciSup hbdd P₀
  have htv : ⨆ (P : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := κ)))),
      ∑ p ∈ P.parts, |μ.real p - ν.real p| = ∑ k : κ, |μ.real {k} - ν.real {k}| :=
    le_antisymm (ciSup_le hupper) hlower
  rw [htv]

end MeasureAndTV

/-! ### 2. Grand Coupling Map and Measurability -/

section GrandCouplingMap

private lemma measurable_grandCouplingScore {κ : Type*} [MeasurableSpace κ]
    (μ : Measure κ) (k : κ) :
    Measurable (fun ω : κ → ℝ ↦
      if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) := by
  by_cases hk : μ.real {k} ≤ 0
  · simp [hk, measurable_const]
  · simp only [hk, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_pi_apply k)).neg.div_const _)

/-- **Kleinberg–Tardos / Angel–Spinka grand coupling map** for a measure `μ` on a finite nonempty
space `κ`: scores each `k : κ` by `⊤` when `μ.real {k} ≤ 0` and
`ENNReal.ofReal (-Real.log (ω k) / μ.real {k})` otherwise, selecting the minimizer with ties
broken deterministically via `Fintype.truncEquivFin κ`. -/
@[expose]
def grandCouplingMap {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    (μ : Measure κ) (ω : κ → ℝ) : κ :=
  let e := (@Fintype.truncEquivFin κ (Classical.decEq κ)).out
  let score : κ → ℝ≥0∞ := fun k ↦
    if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})
  let ord : LinearOrder κ :=
    LinearOrder.lift' (fun k : κ ↦ toLex (score k, e k))
      fun _ _ h ↦ e.injective (Prod.ext_iff.mp (ofLex.injective h)).2
  @Finset.min' κ ord Finset.univ Finset.univ_nonempty

/-- Definitional unfolding of `ProbabilityTheory.grandCouplingMap`. -/
theorem grandCouplingMap_def {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    (μ : Measure κ) (ω : κ → ℝ) :
    grandCouplingMap μ ω =
      let e := (@Fintype.truncEquivFin κ (Classical.decEq κ)).out
      let score : κ → ℝ≥0∞ := fun k ↦
        if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})
      let ord : LinearOrder κ :=
        LinearOrder.lift' (fun k : κ ↦ toLex (score k, e k))
          fun _ _ h ↦ e.injective (Prod.ext_iff.mp (ofLex.injective h)).2
      @Finset.min' κ ord Finset.univ Finset.univ_nonempty :=
  rfl

private lemma grandCouplingMap_eq_iff {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    (μ : Measure κ) (ω : κ → ℝ) (k : κ) :
    grandCouplingMap μ ω = k ↔
      ∀ j : κ,
        (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) <
          (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j})) ∨
        ((if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) =
          (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j})) ∧
          (@Fintype.truncEquivFin κ (Classical.decEq κ)).out k ≤
            (@Fintype.truncEquivFin κ (Classical.decEq κ)).out j) := by
  let e := (@Fintype.truncEquivFin κ (Classical.decEq κ)).out
  let score : κ → ℝ≥0∞ := fun j ↦
    if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j})
  let f : κ → Lex (ℝ≥0∞ × Fin (Fintype.card κ)) := fun j ↦ toLex (score j, e j)
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ e.injective (Prod.ext_iff.mp (ofLex.injective h)).2
  let ord : LinearOrder κ := LinearOrder.lift' f hf_inj
  change @Finset.min' κ ord Finset.univ Finset.univ_nonempty = k ↔
    ∀ j : κ, score k < score j ∨ (score k = score j ∧ e k ≤ e j)
  have hle_iff : ∀ a b : κ, ord.le a b ↔
      score a < score b ∨ (score a = score b ∧ e a ≤ e b) :=
    fun a b ↦ Prod.Lex.le_iff
  constructor
  · rintro rfl j
    exact (hle_iff _ j).mp
      (@Finset.min'_le κ ord Finset.univ j (Finset.mem_univ j))
  · intro hall
    have hk_le : ord.le k (@Finset.min' κ ord Finset.univ Finset.univ_nonempty) :=
      (hle_iff k _).mpr (hall _)
    have hmin_le : ord.le (@Finset.min' κ ord Finset.univ Finset.univ_nonempty) k :=
      @Finset.min'_le κ ord Finset.univ k (Finset.mem_univ k)
    exact ord.le_antisymm _ k hmin_le hk_le

private lemma grandCouplingMap_eq_of_lt {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    (μ : Measure κ) (ω : κ → ℝ) (k : κ)
    (hlt : ∀ j ≠ k,
      (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) <
        (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j}))) :
    grandCouplingMap μ ω = k := by
  rw [grandCouplingMap_eq_iff]
  intro j
  by_cases hjk : j = k
  · subst hjk; exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (hlt j hjk)

/-- Measurability of `ProbabilityTheory.grandCouplingMap`. -/
@[fun_prop]
theorem measurable_grandCouplingMap {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    (μ : Measure κ) :
    Measurable (grandCouplingMap μ) := by
  intro s _
  have hs_eq : grandCouplingMap μ ⁻¹' s =
      ⋃ k ∈ s.toFinite.toFinset, grandCouplingMap μ ⁻¹' {k} := by
    ext ω
    simp
  rw [hs_eq]
  refine Finset.measurableSet_biUnion s.toFinite.toFinset fun k _ ↦ ?_
  have hpre : grandCouplingMap μ ⁻¹' {k} =
      ⋂ j : κ,
        ({ω : κ → ℝ |
          (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) <
            (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j}))} ∪
        ({ω : κ → ℝ |
          (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) =
            (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j}))} ∩
          {ω : κ → ℝ |
            (@Fintype.truncEquivFin κ (Classical.decEq κ)).out k ≤
              (@Fintype.truncEquivFin κ (Classical.decEq κ)).out j})) := by
    ext ω
    simp [grandCouplingMap_eq_iff]
  rw [hpre]
  refine MeasurableSet.iInter fun j ↦ ?_
  refine (measurableSet_lt (measurable_grandCouplingScore μ k)
    (measurable_grandCouplingScore μ j)).union ?_
  refine (measurableSet_eq_fun (measurable_grandCouplingScore μ k)
    (measurable_grandCouplingScore μ j)).inter ?_
  exact MeasurableSet.const _

end GrandCouplingMap

/-! ### 3. Race Integral Identity and Marginal Law Theorem -/

section MarginalLaw

private lemma lintegral_Ioo_rpow {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ r) = ENNReal.ofReal (1 / (r + 1)) := by
  have hr1 : (-1 : ℝ) < r := by linarith
  have hcont : Continuous (fun x : ℝ ↦ x ^ r) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hr
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ r) (Set.Ioo (0 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ ↦ x ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Real.rpow_nonneg hx.1.le r
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl hr1), Real.one_rpow, Real.zero_rpow (by linarith)]
  ring

private lemma grandCouplingScore_lt_iff {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (if a ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log x / a)) <
      (if b ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log y / b)) ↔ y < x ^ (b / a) := by
  rw [ite_eq_right (not_le.mpr ha)]
  by_cases hb0 : b ≤ 0
  · have hbeq : b = 0 := le_antisymm hb0 hb
    rw [ite_eq_left hb0]
    simp [hbeq, hy1]
  · have hbpos : 0 < b := lt_of_not_ge hb0
    rw [ite_eq_right hb0]
    have hlogx : Real.log x < 0 := Real.log_neg hx0 hx1
    have hlogy : Real.log y < 0 := Real.log_neg hy0 hy1
    have hposy : 0 < -Real.log y / b := div_pos (neg_pos.mpr hlogy) hbpos
    rw [ENNReal.ofReal_lt_ofReal_iff hposy, div_lt_div_iff₀ ha hbpos]
    have hiff : -Real.log x * b < -Real.log y * a ↔ Real.log y < (b / a) * Real.log x := by
      constructor
      · intro h
        have h1 : Real.log y * a < b * Real.log x := by linarith
        calc
          Real.log y = (Real.log y * a) / a := (mul_div_cancel_right₀ _ ha.ne').symm
          _ < (b * Real.log x) / a := div_lt_div_of_pos_right h1 ha
          _ = (b / a) * Real.log x := by ring
      · intro h
        have h1 : Real.log y * a < ((b / a) * Real.log x) * a :=
          mul_lt_mul_of_pos_right h ha
        have h2 : ((b / a) * Real.log x) * a = b * Real.log x := by
          field_simp [ha.ne']
        linarith
    rw [hiff, ← Real.log_rpow hx0 (b / a), Real.log_lt_log_iff hy0 (Real.rpow_pos_of_pos hx0 _)]

private lemma grandCouplingScore_le_iff {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    ENNReal.ofReal (-Real.log x / a) ≤ ENNReal.ofReal (-Real.log y / b) ↔ y ≤ x ^ (b / a) := by
  have hlogx : Real.log x < 0 := Real.log_neg hx0 hx1
  have hlogy : Real.log y < 0 := Real.log_neg hy0 hy1
  have hposy : 0 ≤ -Real.log y / b := (div_pos (neg_pos.mpr hlogy) hb).le
  rw [ENNReal.ofReal_le_ofReal_iff hposy, div_le_div_iff₀ ha hb]
  have hiff : -Real.log x * b ≤ -Real.log y * a ↔ Real.log y ≤ (b / a) * Real.log x := by
    constructor
    · intro h
      have h1 : Real.log y * a ≤ b * Real.log x := by linarith
      calc
        Real.log y = (Real.log y * a) / a := (mul_div_cancel_right₀ _ ha.ne').symm
        _ ≤ (b * Real.log x) / a := div_le_div_of_nonneg_right h1 ha.le
        _ = (b / a) * Real.log x := by ring
    · intro h
      have h1 : Real.log y * a ≤ ((b / a) * Real.log x) * a :=
        mul_le_mul_of_nonneg_right h ha.le
      have h2 : ((b / a) * Real.log x) * a = b * Real.log x := by
        field_simp [ha.ne']
      linarith
  rw [hiff, ← Real.log_rpow hx0 (b / a), Real.log_le_log_iff hy0 (Real.rpow_pos_of_pos hx0 _)]

private lemma grandCouplingMeasure_raceSet_aux {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (r : κ → ℝ) (hr : ∀ j, 0 ≤ r j) (useLt : Bool) :
    grandCouplingMeasure κ
      {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧
        ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ (if useLt then ω j < (ω k) ^ r j else ω j ≤ (ω k) ^ r j)} =
      ENNReal.ofReal (1 / (1 + ∑ j ∈ Finset.univ.erase k, r j)) := by
  let u : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hu : IsProbabilityMeasure u := isProbabilityMeasure_volume_Ioo
  let S : Set (κ → ℝ) :=
    {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧
      ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ (if useLt then ω j < (ω k) ^ r j else ω j ≤ (ω k) ^ r j)}
  have hS_eq : S = ((fun ω : κ → ℝ ↦ ω k) ⁻¹' Ioo 0 1) ∩
      ⋂ j : {j : κ // j ≠ k},
        (((fun ω : κ → ℝ ↦ ω j.val) ⁻¹' Ioo 0 1) ∩
          {ω : κ → ℝ | if useLt then ω j.val < (ω k) ^ r j.val else ω j.val ≤
              (ω k) ^ r j.val}) := by
    ext ω
    simp [S]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine (measurableSet_Ioo.preimage (measurable_pi_apply k)).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    refine (measurableSet_Ioo.preimage (measurable_pi_apply j.val)).inter ?_
    cases useLt
    · exact measurableSet_le (measurable_pi_apply j.val) ((measurable_pi_apply k).pow_const
        (r j.val))
    · exact measurableSet_lt (measurable_pi_apply j.val) ((measurable_pi_apply k).pow_const
        (r j.val))
  let p : κ → Prop := fun j ↦ j ∈ ({k} : Finset κ)
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) p
  let _ : Unique {j : κ // p j} :=
    ⟨⟨k, Finset.mem_singleton_self k⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hj)⟩
  let e₂ := MeasurableEquiv.piUnique (fun _ : {j : κ // p j} ↦ ℝ)
  let e : (κ → ℝ) ≃ᵐ ℝ × ({j : κ // ¬ p j} → ℝ) :=
    e₁.trans (e₂.prodCongr (MeasurableEquiv.refl _))
  have he₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : κ ↦ u) p
  have he₂ : MeasurePreserving e₂
      (@Measure.pi {j : κ // p j} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun _ ↦ u)) u := by
    convert measurePreserving_piUnique (fun _ : {j : κ // p j} ↦ u)
  have he₃ := he₂.prod (MeasurePreserving.id (Measure.pi fun _ : {j : κ // ¬ p j} ↦ u))
  have he : MeasurePreserving e (grandCouplingMeasure κ)
      (u.prod (Measure.pi fun _ : {j : κ // ¬ p j} ↦ u)) := by
    rw [grandCouplingMeasure_def]
    exact he₃.comp he₁
  have hS_pre : S = e ⁻¹' (e.symm ⁻¹' S) := by
    ext ω
    simp
  have hmeas_eq : grandCouplingMeasure κ S =
      (u.prod (Measure.pi fun _ : {j : κ // ¬ p j} ↦ u)) (e.symm ⁻¹' S) := by
    conv_lhs => rw [hS_pre]
    exact he.measure_preimage (hS_meas.preimage e.symm.measurable).nullMeasurableSet
  rw [hmeas_eq, Measure.prod_apply (hS_meas.preimage e.symm.measurable)]
  have hsymm_k : ∀ x : ℝ, ∀ y : {j : κ // ¬ p j} → ℝ, (e.symm (x, y)) k = x := by
    intro x y
    change (Equiv.piEquivPiSubtypeProd p (fun _ : κ ↦ ℝ)).symm (e₂.symm x, y) k = x
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp [p]
    rfl
  have hsymm_ne : ∀ x : ℝ, ∀ y : {j : κ // ¬ p j} → ℝ, ∀ j : {j : κ // ¬ p j},
      (e.symm (x, y)) j.val = y j := by
    intro x y j
    change (Equiv.piEquivPiSubtypeProd p (fun _ : κ ↦ ℝ)).symm (e₂.symm x, y) j.val = y j
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp [j.property]
  have hae : (fun x : ℝ ↦ (Measure.pi fun _ : {j : κ // ¬ p j} ↦ u)
      (Prod.mk x ⁻¹' (e.symm ⁻¹' S))) =ᵐ[u]
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ ∑ j : {j : κ // ¬ p j}, r j.val)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    let seg : {j : κ // ¬ p j} → Set ℝ := fun j ↦
      if useLt then Set.Ioo (0 : ℝ) (x ^ r j.val)
      else Set.Ioc (0 : ℝ) (x ^ r j.val) ∩ Set.Ioo (0 : ℝ) 1
    have hslice : Prod.mk x ⁻¹' (e.symm ⁻¹' S) = Set.pi Set.univ seg := by
      ext y
      have he_k : (e.symm (x, y)) k = x := hsymm_k x y
      have he_ne : ∀ j : {j : κ // ¬ p j}, (e.symm (x, y)) j.val = y j := hsymm_ne x y
      simp only [mem_preimage, mem_ofPred_eq, S, he_k, hx, true_and, mem_univ_pi]
      cases useLt
      · simp only [Bool.false_eq_true, ↓reduceIte, seg, mem_inter_iff, mem_Ioc, mem_Ioo]
        constructor
        · intro hy j
          rw [← he_ne j]
          have hj_ne : j.val ≠ k := by simpa [p] using j.property
          exact ⟨⟨(hy j.val hj_ne).1.1, (hy j.val hj_ne).2⟩, (hy j.val hj_ne).1⟩
        · intro hy j hj
          have hjp : ¬ p j := by simpa [p] using hj
          have hj' := hy ⟨j, hjp⟩
          rw [he_ne ⟨j, hjp⟩]
          exact ⟨hj'.2, hj'.1.2⟩
      · simp only [↓reduceIte, seg, mem_Ioo]
        constructor
        · intro hy j
          rw [← he_ne j]
          have hj_ne : j.val ≠ k := by simpa [p] using j.property
          exact ⟨(hy j.val hj_ne).1.1, (hy j.val hj_ne).2⟩
        · intro hy j hj
          have hjp : ¬ p j := by simpa [p] using hj
          have hj' := hy ⟨j, hjp⟩
          rw [he_ne ⟨j, hjp⟩]
          exact ⟨⟨hj'.1, hj'.2.trans_le (Real.rpow_le_one hx.1.le hx.2.le (hr j))⟩, hj'.2⟩
    rw [hslice, Measure.pi_pi]
    have hfac : ∀ j : {j : κ // ¬ p j}, u (seg j) = ENNReal.ofReal (x ^ r j.val) := by
      intro j
      have hle1 : x ^ r j.val ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (hr j.val)
      cases useLt
      · simp only [seg, Bool.false_eq_true, ↓reduceIte]
        dsimp only [u]
        rw [Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioo)]
        have hsub1 : Set.Ioo (0 : ℝ) (x ^ r j.val) ⊆
            (Set.Ioc (0 : ℝ) (x ^ r j.val) ∩ Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo (0 : ℝ) 1 := by
          intro z hz
          exact ⟨⟨Ioo_subset_Ioc_self hz, Set.Ioo_subset_Ioo_right hle1 hz⟩,
            Set.Ioo_subset_Ioo_right hle1 hz⟩
        have hsub2 : (Set.Ioc (0 : ℝ) (x ^ r j.val) ∩ Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo (0 : ℝ) 1 ⊆
            Set.Ioc (0 : ℝ) (x ^ r j.val) :=
          Set.inter_subset_left.trans Set.inter_subset_left
        refine le_antisymm ((measure_mono hsub2).trans_eq (by rw [Real.volume_Ioc, sub_zero])) ?_
        have hvol : ENNReal.ofReal (x ^ r j.val) = volume (Set.Ioo (0 : ℝ) (x ^ r j.val)) := by
          rw [Real.volume_Ioo, sub_zero]
        exact hvol ▸ measure_mono hsub1
      · simp only [seg, ↓reduceIte]
        dsimp only [u]
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hle1), Real.volume_Ioo, sub_zero]
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg hx.1.le (r j.val)),
      Real.rpow_sum_of_pos hx.1]
  rw [lintegral_congr_ae hae,
    lintegral_Ioo_rpow (Finset.sum_nonneg fun j _ ↦ hr j.val)]
  congr 2
  have hsum_eq : ∑ j : {j : κ // ¬ p j}, r j.val = ∑ j ∈ Finset.univ.erase k, r j := by
    let eSub : {j : κ // ¬ p j} ≃ (Finset.univ.erase k : Finset κ) :=
      { toFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨by simpa [p] using j.property,
          Finset.mem_univ _⟩⟩
        invFun := fun j ↦ ⟨j.val, by simpa [p] using (Finset.mem_erase.mp j.property).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv eSub (fun j ↦ r j.val) (fun j ↦ r j.val) (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort (Finset.univ.erase k) r
  rw [hsum_eq, add_comm]

private lemma grandCouplingMeasure_raceSet {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (r : κ → ℝ) (hr : ∀ j, 0 ≤ r j) :
    grandCouplingMeasure κ
      {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧ ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ ω j < (ω k) ^ r j} =
      ENNReal.ofReal (1 / (1 + ∑ j ∈ Finset.univ.erase k, r j)) := by
  simpa using grandCouplingMeasure_raceSet_aux k r hr true

private lemma grandCouplingMeasure_raceSet_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (r : κ → ℝ) (hr : ∀ j, 0 ≤ r j) :
    grandCouplingMeasure κ
      {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧ ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ ω j ≤ (ω k) ^ r j} =
      ENNReal.ofReal (1 / (1 + ∑ j ∈ Finset.univ.erase k, r j)) := by
  simpa using grandCouplingMeasure_raceSet_aux k r hr false

/-- Under `grandCouplingMeasure κ`, the map `grandCouplingMap μ` has exact marginal law `μ` for
any probability measure `μ` on a finite nonempty space `κ` with measurable singletons. -/
theorem hasLaw_grandCouplingMap {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (μ : Measure κ) [IsProbabilityMeasure μ] :
    HasLaw (grandCouplingMap μ) μ (grandCouplingMeasure κ) where
  aemeasurable := (measurable_grandCouplingMap μ).aemeasurable
  map_eq := by
    classical
    have hle : ∀ k : κ, μ {k} ≤ ((grandCouplingMeasure κ).map (grandCouplingMap μ)) {k} := by
      intro k
      by_cases hk0 : μ.real {k} = 0
      · have hk_zero : μ {k} = 0 := by
          rw [← ofReal_measureReal, hk0, ENNReal.ofReal_zero]
        rw [hk_zero]
        exact bot_le
      · have hk_pos : 0 < μ.real {k} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hk0)
        let r : κ → ℝ := fun j ↦ μ.real {j} / μ.real {k}
        have hr : ∀ j, 0 ≤ r j := fun j ↦ div_nonneg measureReal_nonneg hk_pos.le
        let E : Set (κ → ℝ) :=
          {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧ ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ ω j < (ω k) ^ r j}
        have hE_sub : E ⊆ grandCouplingMap μ ⁻¹' {k} := by
          intro ω ⟨hx, hlt⟩
          rw [mem_preimage, mem_singleton_iff]
          refine grandCouplingMap_eq_of_lt μ ω k fun j hjk ↦ ?_
          have hy := (hlt j hjk).1
          have hy_lt := (hlt j hjk).2
          exact (grandCouplingScore_lt_iff hk_pos measureReal_nonneg hx.1 hx.2 hy.1 hy.2).mpr hy_lt
        have hE_meas : (grandCouplingMeasure κ) E = μ {k} := by
          rw [grandCouplingMeasure_raceSet k r hr]
          have hsum_erase : ∑ j ∈ Finset.univ.erase k, r j = (1 - μ.real {k}) / μ.real {k} := by
            simp only [r, ← Finset.sum_div]
            congr 1
            have htot := sum_measureReal_singleton_eq_one μ
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ μ.real {j}) (Finset.mem_univ k)] at htot
            linarith
          rw [hsum_erase]
          have hcalc : 1 / (1 + (1 - μ.real {k}) / μ.real {k}) = μ.real {k} := by
            field_simp [hk_pos.ne']
            ring
          rw [hcalc, ofReal_measureReal]
        rw [Measure.map_apply (measurable_grandCouplingMap μ) (measurableSet_singleton k),
          ← hE_meas]
        exact measure_mono hE_sub
    have hmap_prob : IsProbabilityMeasure ((grandCouplingMeasure κ).map (grandCouplingMap μ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_grandCouplingMap μ).aemeasurable).mpr
        inferInstance
    have heq_singletons : ∀ k : κ,
        ((grandCouplingMeasure κ).map (grandCouplingMap μ)) {k} = μ {k} := by
      intro k
      by_contra hne
      have hlt : μ {k} < ((grandCouplingMeasure κ).map (grandCouplingMap μ)) {k} :=
        lt_of_le_of_ne (hle k) (Ne.symm hne)
      have hle_real : ∀ j : κ,
          μ.real {j} ≤ ((grandCouplingMeasure κ).map (grandCouplingMap μ)).real {j} :=
        fun j ↦ ENNReal.toReal_mono (measure_ne_top _ _) (hle j)
      have hlt_real :
          μ.real {k} < ((grandCouplingMeasure κ).map (grandCouplingMap μ)).real {k} :=
        ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt
      have hsum_lt : ∑ j : κ, μ.real {j} <
          ∑ j : κ, ((grandCouplingMeasure κ).map (grandCouplingMap μ)).real {j} :=
        Finset.sum_lt_sum (fun j _ ↦ hle_real j) ⟨k, Finset.mem_univ k, hlt_real⟩
      have hsum_real_eq : ∑ j : κ, μ.real {j} =
          ∑ j : κ, ((grandCouplingMeasure κ).map (grandCouplingMap μ)).real {j} := by
        rw [sum_measureReal_singleton_eq_one μ,
          sum_measureReal_singleton_eq_one ((grandCouplingMeasure κ).map (grandCouplingMap μ))]
      exact hsum_lt.ne hsum_real_eq
    ext s hs
    have hs_eq : s = ⋃ k ∈ s.toFinite.toFinset, ({k} : Set κ) := by
      ext k
      simp
    rw [hs_eq,
      measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun k _ ↦ measurableSet_singleton k),
      measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun k _ ↦ measurableSet_singleton k)]
    refine Finset.sum_congr rfl fun k _ ↦ heq_singletons k

end MarginalLaw

/-! ### 4. Pairwise Disagreement Bounds and Universal Simultaneous Grand Coupling -/

section DisagreementBounds

private lemma rpow_max_eq_min {x u v : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ max u v = min (x ^ u) (x ^ v) := by
  refine le_antisymm ?_ ?_
  · exact le_min
      (Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (le_max_left u v))
      (Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (le_max_right u v))
  · rcases le_total u v with huv | huv
    · rw [max_eq_right huv]
      exact min_le_right _ _
    · rw [max_eq_left huv]
      exact min_le_left _ _

private lemma max_eq_add_add_abs_div_two (a b : ℝ) :
    max a b = (a + b + |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma min_eq_add_sub_abs_div_two (a b : ℝ) :
    min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- **Kleinberg–Tardos / Angel–Spinka pairwise disagreement bound**: for any two probability
measures `μ` and `ν` on a finite nonempty space `κ` with measurable singletons, the probability
that `grandCouplingMap μ ω ≠ grandCouplingMap ν ω` under `grandCouplingMeasure κ` is at most
`2 * d / (1 + d)` where `d = probTvDist μ ν`. -/
theorem measureReal_ne_grandCouplingMap_le {κ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (μ ν : Measure κ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (grandCouplingMeasure κ).real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} ≤
      2 * probTvDist μ ν / (1 + probTvDist μ ν) := by
  classical
  set P := grandCouplingMeasure κ
  set d := probTvDist μ ν
  have hd0 : 0 ≤ d := probTvDist_nonneg μ ν
  have h1d : 0 < 1 + d := by linarith
  let A : κ → Set (κ → ℝ) := fun k ↦
    {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧ ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧
      (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) <
        (if μ.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / μ.real {j})) ∧
      (if ν.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / ν.real {k})) <
        (if ν.real {j} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω j) / ν.real {j}))}
  have hA_meas : ∀ k : κ, MeasurableSet (A k) := by
    intro k
    have hA_eq : A k = ((fun ω : κ → ℝ ↦ ω k) ⁻¹' Ioo 0 1) ∩
        ⋂ j : {j : κ // j ≠ k},
          (((fun ω : κ → ℝ ↦ ω j.val) ⁻¹' Ioo 0 1) ∩
            {ω : κ → ℝ |
              (if μ.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / μ.real {k})) <
                (if μ.real {j.val} ≤ 0 then ⊤
                  else ENNReal.ofReal (-Real.log (ω j.val) / μ.real {j.val}))} ∩
            {ω : κ → ℝ |
              (if ν.real {k} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω k) / ν.real {k})) <
                (if ν.real {j.val} ≤ 0 then ⊤
                  else ENNReal.ofReal (-Real.log (ω j.val) / ν.real {j.val}))}) := by
      ext ω
      simp [A, and_assoc]
    rw [hA_eq]
    refine (measurableSet_Ioo.preimage (measurable_pi_apply k)).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    refine ((measurableSet_Ioo.preimage (measurable_pi_apply j.val)).inter ?_).inter ?_
    · exact measurableSet_lt (measurable_grandCouplingScore μ k)
        (measurable_grandCouplingScore μ j.val)
    · exact measurableSet_lt (measurable_grandCouplingScore ν k)
        (measurable_grandCouplingScore ν j.val)
  have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have hlt₁ := (h₁.2 k₂ hne.symm).2.1
    have hlt₂ := (h₂.2 k₁ hne).2.1
    exact lt_asymm hlt₁ hlt₂
  have hA_sub : (⋃ k ∈ (Finset.univ : Finset κ), A k) ⊆
      {ω | grandCouplingMap μ ω = grandCouplingMap ν ω} := by
    intro ω hω
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hω
    obtain ⟨k, hk⟩ := hω
    rw [mem_ofPred_eq] at hk
    have hμk : grandCouplingMap μ ω = k :=
      grandCouplingMap_eq_of_lt μ ω k fun j hj ↦ (hk.2 j hj).2.1
    have hνk : grandCouplingMap ν ω = k :=
      grandCouplingMap_eq_of_lt ν ω k fun j hj ↦ (hk.2 j hj).2.2
    exact hμk.trans hνk.symm
  have hsum_max : ∑ j : κ, max (μ.real {j}) (ν.real {j}) = 1 + d := by
    simp_rw [max_eq_add_add_abs_div_two, ← Finset.sum_div, Finset.sum_add_distrib,
      sum_measureReal_singleton_eq_one μ, sum_measureReal_singleton_eq_one ν]
    have hd_eq : ∑ j : κ, |μ.real {j} - ν.real {j}| = 2 * d := by
      rw [show d = probTvDist μ ν from rfl, probTvDist_eq_half_sum_abs]
      ring
    rw [hd_eq]
    ring
  have hsum_min : ∑ k : κ, min (μ.real {k}) (ν.real {k}) = 1 - d := by
    simp_rw [min_eq_add_sub_abs_div_two, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, sum_measureReal_singleton_eq_one μ,
      sum_measureReal_singleton_eq_one ν]
    have hd_eq : ∑ k : κ, |μ.real {k} - ν.real {k}| = 2 * d := by
      rw [show d = probTvDist μ ν from rfl, probTvDist_eq_half_sum_abs]
      ring
    rw [hd_eq]
    ring
  have hAk_lb : ∀ k : κ, min (μ.real {k}) (ν.real {k}) / (1 + d) ≤ P.real (A k) := by
    intro k
    by_cases hk0 : μ.real {k} = 0 ∨ ν.real {k} = 0
    · have hmin0 : min (μ.real {k}) (ν.real {k}) = 0 := by
        rcases hk0 with h | h
        · rw [h]; exact min_eq_left measureReal_nonneg
        · rw [h]; exact min_eq_right measureReal_nonneg
      rw [hmin0, zero_div]
      exact measureReal_nonneg
    · push Not at hk0
      have ha : 0 < μ.real {k} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hk0.1)
      have hb : 0 < ν.real {k} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hk0.2)
      let r : κ → ℝ := fun j ↦ max (μ.real {j} / μ.real {k}) (ν.real {j} / ν.real {k})
      have hr : ∀ j, 0 ≤ r j := fun j ↦
        le_max_of_le_left (div_nonneg measureReal_nonneg ha.le)
      have hA_race : A k =
          {ω : κ → ℝ | ω k ∈ Ioo 0 1 ∧ ∀ j ≠ k, ω j ∈ Ioo 0 1 ∧ ω j < (ω k) ^ r j} := by
        ext ω
        simp only [A, mem_ofPred_eq, and_congr_right_iff]
        intro hx
        refine forall₂_congr fun j _ ↦ and_congr_right fun hy ↦ ?_
        rw [grandCouplingScore_lt_iff ha measureReal_nonneg hx.1 hx.2 hy.1 hy.2,
          grandCouplingScore_lt_iff hb measureReal_nonneg hx.1 hx.2 hy.1 hy.2,
          rpow_max_eq_min hx.1 hx.2, lt_min_iff]
      have hPA : P (A k) = ENNReal.ofReal (1 / (1 + ∑ j ∈ Finset.univ.erase k, r j)) := by
        rw [hA_race]
        exact grandCouplingMeasure_raceSet k r hr
      have hdenom_pos : 0 < 1 + ∑ j ∈ Finset.univ.erase k, r j := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, r j :=
          Finset.sum_nonneg fun j _ ↦ hr j
        linarith
      have hPA_real : P.real (A k) = 1 / (1 + ∑ j ∈ Finset.univ.erase k, r j) := by
        rw [Measure.real, hPA, ENNReal.toReal_ofReal (div_nonneg zero_le_one hdenom_pos.le)]
      rw [hPA_real, div_le_div_iff₀ h1d hdenom_pos, one_mul]
      set m := min (μ.real {k}) (ν.real {k})
      have hm_nn : 0 ≤ m := le_min ha.le hb.le
      have hmr : ∀ j : κ, m * r j ≤ max (μ.real {j}) (ν.real {j}) := by
        intro j
        rw [mul_max_of_nonneg _ _ hm_nn]
        refine max_le ?_ ?_
        · calc
            m * (μ.real {j} / μ.real {k}) ≤ μ.real {k} * (μ.real {j} / μ.real {k}) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg measureReal_nonneg ha.le)
            _ = μ.real {j} := mul_div_cancel₀ _ ha.ne'
            _ ≤ max (μ.real {j}) (ν.real {j}) := le_max_left _ _
        · calc
            m * (ν.real {j} / ν.real {k}) ≤ ν.real {k} * (ν.real {j} / ν.real {k}) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg measureReal_nonneg hb.le)
            _ = ν.real {j} := mul_div_cancel₀ _ hb.ne'
            _ ≤ max (μ.real {j}) (ν.real {j}) := le_max_right _ _
      calc
        m * (1 + ∑ j ∈ Finset.univ.erase k, r j)
          = m + ∑ j ∈ Finset.univ.erase k, m * r j := by
            rw [mul_add, mul_one, Finset.mul_sum]
        _ ≤ max (μ.real {k}) (ν.real {k}) +
              ∑ j ∈ Finset.univ.erase k, max (μ.real {j}) (ν.real {j}) :=
            add_le_add (min_le_max : min (μ.real {k}) (ν.real {k}) ≤ max (μ.real {k}) (ν.real {k}))
              (Finset.sum_le_sum fun j _ ↦ hmr j)
        _ = ∑ j : κ, max (μ.real {j}) (ν.real {j}) :=
            Finset.add_sum_erase Finset.univ (fun j ↦ max (μ.real {j}) (ν.real {j}))
              (Finset.mem_univ k)
        _ = 1 + d := hsum_max
  have heq_meas : MeasurableSet {ω | grandCouplingMap μ ω = grandCouplingMap ν ω} :=
    measurableSet_eq_fun (measurable_grandCouplingMap μ) (measurable_grandCouplingMap ν)
  have hagree : (1 - d) / (1 + d) ≤ P.real {ω | grandCouplingMap μ ω = grandCouplingMap ν ω} := by
    calc
      (1 - d) / (1 + d)
        = (∑ k : κ, min (μ.real {k}) (ν.real {k})) / (1 + d) := by rw [hsum_min]
      _ = ∑ k : κ, min (μ.real {k}) (ν.real {k}) / (1 + d) := Finset.sum_div _ _ _
      _ ≤ ∑ k : κ, P.real (A k) := Finset.sum_le_sum fun k _ ↦ hAk_lb k
      _ = P.real (⋃ k ∈ (Finset.univ : Finset κ), A k) :=
          (measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hA_disj hne)
            (fun k _ ↦ hA_meas k)).symm
      _ ≤ P.real {ω | grandCouplingMap μ ω = grandCouplingMap ν ω} :=
          measureReal_mono hA_sub
  have hcompl : {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} =
      {ω | grandCouplingMap μ ω = grandCouplingMap ν ω}ᶜ := rfl
  have huniv : P.real univ = 1 := by simp [P]
  rw [hcompl, measureReal_compl heq_meas, huniv]
  have hcalc : 1 - (1 - d) / (1 + d) = 2 * d / (1 + d) := by
    field_simp [h1d.ne']
    ring
  rw [← hcalc]
  exact sub_le_sub_left hagree 1

/-- Coarser linear disagreement bound: under `grandCouplingMeasure κ`,
`P.real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} ≤ 2 * probTvDist μ ν`. -/
theorem measureReal_ne_grandCouplingMap_le_two_mul {κ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (μ ν : Measure κ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (grandCouplingMeasure κ).real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} ≤
      2 * probTvDist μ ν := by
  refine (measureReal_ne_grandCouplingMap_le μ ν).trans ?_
  have hd : 0 ≤ probTvDist μ ν := probTvDist_nonneg μ ν
  exact div_le_self (by positivity) (by linarith)

/-- **Universal simultaneous grand coupling**: any family `(μ : ι → Measure κ)` of probability
measures on a finite measurable space `κ` with measurable singletons can be coupled on a single
probability space `(Ω, P)` with measurable random variables `L i : Ω → κ` having law `μ i` and
pairwise disagreement probabilities bounded by
`2 * probTvDist (μ i) (μ j) / (1 + probTvDist (μ i) (μ j))` and `2 * probTvDist (μ i) (μ j)`. -/
theorem exists_grandCoupling {ι κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (μ : ι → Measure κ) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ (Ω : Type _) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L : ι → Ω → κ),
      (∀ i, Measurable (L i)) ∧
      (∀ i, HasLaw (L i) (μ i) P) ∧
      (∀ i j, P.real {ω | L i ω ≠ L j ω} ≤
        2 * probTvDist (μ i) (μ j) / (1 + probTvDist (μ i) (μ j))) ∧
      (∀ i j, P.real {ω | L i ω ≠ L j ω} ≤ 2 * probTvDist (μ i) (μ j)) := by
  have := Fintype.ofFinite κ
  let n := Fintype.card κ
  let P : Measure (PUnit × (Fin n → ℝ)) :=
    (Measure.dirac PUnit.unit).prod (grandCouplingMeasure (Fin n))
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hι : IsEmpty ι := ⟨fun i ↦ by
      have huniv : (univ : Set κ) = ∅ := Set.eq_empty_of_isEmpty univ
      have h0 : (μ i) univ = 0 := by rw [huniv, measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)⟩
    refine ⟨PUnit × (Fin n → ℝ), inferInstance, P, inferInstance,
      isEmptyElim, fun i ↦ hι.elim i, fun i ↦ hι.elim i, fun i ↦ hι.elim i, fun i ↦ hι.elim i⟩
  · have hn : 0 < n := Fintype.card_pos_iff.mpr hκ
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let e := (@Fintype.truncEquivFin κ (Classical.decEq κ)).out
    have he_meas : Measurable e := measurable_of_countable e
    have he_symm_meas : Measurable e.symm := measurable_of_countable e.symm
    let eMeas : κ ≃ᵐ Fin n := ⟨e, he_meas, he_symm_meas⟩
    let ν : ι → Measure (Fin n) := fun i ↦ (μ i).map eMeas
    have hν : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff eMeas.measurable.aemeasurable).mpr inferInstance
    let L : ι → (PUnit × (Fin n → ℝ)) → κ := fun i ω ↦ eMeas.symm (grandCouplingMap (ν i) ω.2)
    have hsnd : MeasurePreserving (Prod.snd : PUnit × (Fin n → ℝ) → Fin n → ℝ) P
        (grandCouplingMeasure (Fin n)) :=
      measurePreserving_snd
    have htv_eq : ∀ i j, probTvDist (ν i) (ν j) = probTvDist (μ i) (μ j) := by
      intro i j
      have := hν i
      have := hν j
      rw [probTvDist_eq_half_sum_abs, probTvDist_eq_half_sum_abs]
      congr 1
      have hsingle : ∀ (m : Fin n) (q : Measure κ),
          (q.map eMeas).real {m} = q.real {eMeas.symm m} := by
        intro m q
        rw [Measure.real, Measure.map_apply eMeas.measurable (measurableSet_singleton m)]
        have hpre : eMeas ⁻¹' {m} = {eMeas.symm m} := by
          ext k
          simp [Equiv.eq_symm_apply, eMeas]
        rw [hpre, Measure.real]
      simp_rw [ν, hsingle]
      exact Fintype.sum_equiv eMeas.symm.toEquiv
        (fun m ↦ |(μ i).real {eMeas.symm m} - (μ j).real {eMeas.symm m}|)
        (fun k ↦ |(μ i).real {k} - (μ j).real {k}|)
        (fun _ ↦ rfl)
    have hprob_eq : ∀ i j,
        P.real {ω | L i ω ≠ L j ω} =
          (grandCouplingMeasure (Fin n)).real
            {u | grandCouplingMap (ν i) u ≠ grandCouplingMap (ν j) u} := by
      intro i j
      have hpre : {ω : PUnit × (Fin n → ℝ) | L i ω ≠ L j ω} =
          Prod.snd ⁻¹' {u | grandCouplingMap (ν i) u ≠ grandCouplingMap (ν j) u} := by
        ext ω
        simp [L, eMeas.symm.injective.ne_iff]
      rw [hpre]
      have hmeas_ne : MeasurableSet
          {u : Fin n → ℝ | grandCouplingMap (ν i) u ≠ grandCouplingMap (ν j) u} :=
        (measurableSet_eq_fun (measurable_grandCouplingMap (ν i))
          (measurable_grandCouplingMap (ν j))).compl
      exact hsnd.measureReal_preimage hmeas_ne.nullMeasurableSet
    refine ⟨PUnit × (Fin n → ℝ), inferInstance, P, inferInstance, L, ?_, ?_, ?_, ?_⟩
    · intro i
      exact he_symm_meas.comp ((measurable_grandCouplingMap (ν i)).comp measurable_snd)
    · intro i
      have h1 : HasLaw (fun ω : PUnit × (Fin n → ℝ) ↦ grandCouplingMap (ν i) ω.2) (ν i) P :=
        (hasLaw_grandCouplingMap (ν i)).comp hsnd.hasLaw
      have h2 : HasLaw eMeas.symm (μ i) (ν i) :=
        { aemeasurable := he_symm_meas.aemeasurable
          map_eq := eMeas.map_symm_map }
      exact h2.comp h1
    · intro i j
      rw [hprob_eq i j, ← htv_eq i j]
      exact measureReal_ne_grandCouplingMap_le (ν i) (ν j)
    · intro i j
      rw [hprob_eq i j, ← htv_eq i j]
      exact measureReal_ne_grandCouplingMap_le_two_mul (ν i) (ν j)

end DisagreementBounds

/-! ### 5. Exact Tightness Examples -/

section Witnesses

/-- Exact tightness on `Bool`: for the two distinct Dirac probability measures
`Measure.dirac true` and `Measure.dirac false` on `Bool`, `grandCouplingMap` achieves exact
equality `(grandCouplingMeasure Bool).real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} =
2 * probTvDist μ ν / (1 + probTvDist μ ν)`. -/
theorem grandCoupling_bool_sharpness :
    ∃ (μ ν : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      μ ≠ ν ∧
      (grandCouplingMeasure Bool).real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} =
        2 * probTvDist μ ν / (1 + probTvDist μ ν) := by
  refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, ?_, ?_⟩
  · intro h
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) h
    simp at ht
  · have htv : probTvDist (Measure.dirac true) (Measure.dirac false) = 1 := by
      rw [probTvDist_eq_half_sum_abs, Fintype.sum_bool]
      simp [Measure.real]
      norm_num
    have hmap_true : ∀ ω : Bool → ℝ, grandCouplingMap (Measure.dirac true) ω = true := by
      intro ω
      refine grandCouplingMap_eq_of_lt (Measure.dirac true) ω true fun j hj ↦ ?_
      have hjf : j = false := by cases j <;> simp_all
      subst hjf
      have ht : (Measure.dirac true).real {true} = 1 := by simp [Measure.real]
      have hf : (Measure.dirac true).real {false} = 0 := by simp [Measure.real]
      simp only [ht, hf]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      exact ENNReal.ofReal_lt_top
    have hmap_false : ∀ ω : Bool → ℝ, grandCouplingMap (Measure.dirac false) ω = false := by
      intro ω
      refine grandCouplingMap_eq_of_lt (Measure.dirac false) ω false fun j hj ↦ ?_
      have hjt : j = true := by cases j <;> simp_all
      subst hjt
      have hf : (Measure.dirac false).real {false} = 1 := by simp [Measure.real]
      have ht : (Measure.dirac false).real {true} = 0 := by simp [Measure.real]
      simp only [hf, ht]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      exact ENNReal.ofReal_lt_top
    have huniv : {ω : Bool → ℝ |
        grandCouplingMap (Measure.dirac true) ω ≠ grandCouplingMap (Measure.dirac false) ω} =
        Set.univ := by
      ext ω
      simp [hmap_true ω, hmap_false ω]
    have huniv_meas : (grandCouplingMeasure Bool).real univ = 1 := by simp
    rw [huniv, huniv_meas, htv]
    norm_num

/-- Interior tightness on `Fin 3`: for `μ = (1 - d) δ₀ + d δ₁` and
`ν = (1 - d) δ₀ + d δ₂` with `0 < d < 1`, `probTvDist μ ν = d` and `grandCouplingMap` achieves
exact equality `(grandCouplingMeasure (Fin 3)).real
{ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} = 2 * d / (1 + d)`. -/
theorem grandCoupling_fin3_sharpness {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ (μ ν : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      μ ≠ ν ∧ probTvDist μ ν = d ∧
      (grandCouplingMeasure (Fin 3)).real {ω | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} =
        2 * d / (1 + d) := by
  let μ : Measure (Fin 3) :=
    ENNReal.ofReal (1 - d) • Measure.dirac 0 + ENNReal.ofReal d • Measure.dirac 1
  let ν : Measure (Fin 3) :=
    ENNReal.ofReal (1 - d) • Measure.dirac 0 + ENNReal.ofReal d • Measure.dirac 2
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1d.le hd0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1d.le hd0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hne : μ ≠ ν := by
    intro h
    have h1 := congrArg (fun m : Measure (Fin 3) ↦ m {1}) h
    simp [μ, ν] at h1
    linarith
  have hμ0 : μ.real {0} = 1 - d := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal h1d.le]
  have hμ1 : μ.real {1} = d := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal hd0.le]
  have hμ2 : μ.real {2} = 0 := by
    simp [μ, Measure.real]
  have hν0 : ν.real {0} = 1 - d := by
    simp [ν, Measure.real, ENNReal.toReal_ofReal h1d.le]
  have hν1 : ν.real {1} = 0 := by
    simp [ν, Measure.real]
  have hν2 : ν.real {2} = d := by
    simp [ν, Measure.real, ENNReal.toReal_ofReal hd0.le]
  have htv : probTvDist μ ν = d := by
    rw [probTvDist_eq_half_sum_abs, Fin.sum_univ_three, hμ0, hν0, hμ1, hν1, hμ2, hν2]
    simp only [sub_self, abs_zero, zero_add, sub_zero, zero_sub, abs_neg,
      abs_of_pos hd0]
    ring
  refine ⟨μ, ν, hμ, hν, hne, htv, ?_⟩
  refine le_antisymm (htv ▸ measureReal_ne_grandCouplingMap_le μ ν) ?_
  let r : Fin 3 → ℝ := ![1, d / (1 - d), d / (1 - d)]
  have hr : ∀ j : Fin 3, 0 ≤ r j := fun j ↦ by
    fin_cases j <;> simp [r, div_nonneg hd0.le h1d.le]
  let E : Set (Fin 3 → ℝ) :=
    {ω : Fin 3 → ℝ | ω 0 ∈ Ioo 0 1 ∧ ∀ j ≠ 0, ω j ∈ Ioo 0 1 ∧ ω j ≤ (ω 0) ^ r j}
  let U : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Ioo (0 : ℝ) 1)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hU_one : (grandCouplingMeasure (Fin 3)) U = 1 := by
    have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      isProbabilityMeasure_volume_Ioo
    rw [grandCouplingMeasure_def, Measure.pi_pi]
    simp
  have hsub : {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω} ⊆ E ∪ Uᶜ := by
    intro ω hω
    by_cases hωU : ω ∈ U
    · refine Or.inl ⟨hωU 0 (mem_univ 0), fun j hj ↦ ⟨hωU j (mem_univ j), ?_⟩⟩
      have hkν : grandCouplingMap ν ω = grandCouplingMap μ ω := hω.symm
      generalize hk_eq : grandCouplingMap μ ω = k at hkν
      have hk0 : k = 0 := by
        fin_cases k
        · rfl
        · exfalso
          have hle := (grandCouplingMap_eq_iff ν ω 1).mp hkν 0
          have hscore_le :
              (if ν.real {1} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 1) / ν.real {1})) ≤
                (if ν.real {0} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 0) / ν.real {0})) := by
            rcases hle with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
          simp only [hν1, hν0, le_refl, ↓reduceIte, ite_eq_right (not_le.mpr h1d),
            top_le_iff, ENNReal.ofReal_ne_top] at hscore_le
        · exfalso
          have hle := (grandCouplingMap_eq_iff μ ω 2).mp hk_eq 0
          have hscore_le :
              (if μ.real {2} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 2) / μ.real {2})) ≤
                (if μ.real {0} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 0) / μ.real {0})) := by
            rcases hle with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
          simp only [hμ2, hμ0, le_refl, ↓reduceIte, ite_eq_right (not_le.mpr h1d),
            top_le_iff, ENNReal.ofReal_ne_top] at hscore_le
      subst hk0
      fin_cases j <;> dsimp
      · exact absurd rfl hj
      · have hle := (grandCouplingMap_eq_iff μ ω 0).mp hk_eq 1
        have hscore_le :
            (if μ.real {0} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 0) / μ.real {0})) ≤
              (if μ.real {1} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 1) / μ.real {1})) := by
          rcases hle with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
        simp only [hμ0, hμ1, ite_eq_right (not_le.mpr h1d),
          ite_eq_right (not_le.mpr hd0)] at hscore_le
        exact (grandCouplingScore_le_iff h1d hd0 (hωU 0 (mem_univ 0)).1 (hωU 0 (mem_univ 0)).2
          (hωU 1 (mem_univ 1)).1 (hωU 1 (mem_univ 1)).2).mp hscore_le
      · have hle := (grandCouplingMap_eq_iff ν ω 0).mp hkν 2
        have hscore_le :
            (if ν.real {0} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 0) / ν.real {0})) ≤
              (if ν.real {2} ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (ω 2) / ν.real {2})) := by
          rcases hle with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
        simp only [hν0, hν2, ite_eq_right (not_le.mpr h1d),
          ite_eq_right (not_le.mpr hd0)] at hscore_le
        exact (grandCouplingScore_le_iff h1d hd0 (hωU 0 (mem_univ 0)).1 (hωU 0 (mem_univ 0)).2
          (hωU 2 (mem_univ 2)).1 (hωU 2 (mem_univ 2)).2).mp hscore_le
    · exact Or.inr hωU
  have hPE : (grandCouplingMeasure (Fin 3)).real E = (1 - d) / (1 + d) := by
    have hmeas : (grandCouplingMeasure (Fin 3)) E =
        ENNReal.ofReal (1 / (1 + ∑ j ∈ Finset.univ.erase (0 : Fin 3), r j)) :=
      grandCouplingMeasure_raceSet_le 0 r hr
    have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 3), r j = 2 * d / (1 - d) := by
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide)]
      simp only [r, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero]
      ring
    have hcalc : 1 / (1 + ∑ j ∈ Finset.univ.erase (0 : Fin 3), r j) = (1 - d) / (1 + d) := by
      rw [hsum]
      field_simp [h1d.ne', show (1 : ℝ) + d ≠ 0 by linarith]
      ring
    rw [Measure.real, hmeas, hcalc, ENNReal.toReal_ofReal (div_nonneg h1d.le (by linarith))]
  have heq_meas : MeasurableSet
      {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω} :=
    measurableSet_eq_fun (measurable_grandCouplingMap μ) (measurable_grandCouplingMap ν)
  have hcompl : {ω : Fin 3 → ℝ | grandCouplingMap μ ω ≠ grandCouplingMap ν ω} =
      {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω}ᶜ := rfl
  rw [hcompl, measureReal_compl heq_meas]
  have huniv : (grandCouplingMeasure (Fin 3)).real univ = 1 := by simp
  rw [huniv]
  have hle_eq : (grandCouplingMeasure (Fin 3)).real
      {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω} ≤ (1 - d) / (1 + d) := by
    have hU_compl : (grandCouplingMeasure (Fin 3)) Uᶜ = 0 := by
      rw [measure_compl hU_meas (measure_ne_top _ _), hU_one]
      simp
    have hmeas_le : (grandCouplingMeasure (Fin 3))
        {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω} ≤
        (grandCouplingMeasure (Fin 3)) E := by
      calc
        (grandCouplingMeasure (Fin 3))
            {ω : Fin 3 → ℝ | grandCouplingMap μ ω = grandCouplingMap ν ω}
          ≤ (grandCouplingMeasure (Fin 3)) (E ∪ Uᶜ) := measure_mono hsub
        _ ≤ (grandCouplingMeasure (Fin 3)) E + (grandCouplingMeasure (Fin 3)) Uᶜ :=
            measure_union_le _ _
        _ = (grandCouplingMeasure (Fin 3)) E := by rw [hU_compl, add_zero]
    exact hPE ▸ ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
  have hcalc : 1 - (1 - d) / (1 + d) = 2 * d / (1 + d) := by
    field_simp [show (1 : ℝ) + d ≠ 0 by linarith]
    ring
  rw [← hcalc]
  exact sub_le_sub_left hle_eq 1

end Witnesses

end ProbabilityTheory
