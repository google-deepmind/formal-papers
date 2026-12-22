module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Aperiodic Additive Group Actions and Local Flow Cross-Sections

This module develops aperiodic additive group actions (`MeasureTheory.IsAperiodicVAdd`), proves
intrinsic atomlessness of aperiodic finite-measure-preserving measurable $\mathbb{R}$-flows
(`MeasureTheory.IsAperiodicVAdd.isAtomless`), exhibits domain-authentic positive and negative
witnesses on `UnitAddTorus (Fin 2)` and `AddCircle (1 : ℝ)`, and establishes the local
measurable cross-section tube lemma (`MeasureTheory.exists_crossSection_tube_of_pos_invariant`)
via moving orbit averages for Lind's continuous Rokhlin tower theorem.

## Main declarations

- `MeasureTheory.IsAperiodicVAdd`, `MeasureTheory.isAperiodicVAdd_def`,
  `MeasureTheory.isAperiodicVAdd_iff`, `MeasureTheory.IsAperiodicVAdd.of_absolutelyContinuous`,
  `MeasureTheory.IsAperiodicVAdd.restrict`, `MeasureTheory.IsAperiodicVAdd.smul_measure`,
  `MeasureTheory.IsAperiodicVAdd.cond`, `MeasureTheory.instIsAperiodicVAddZero`,
  `MeasureTheory.isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq`,
  `MeasureTheory.IsAperiodicVAdd.isAperiodic_vadd`,
  `MeasureTheory.IsAperiodicVAdd.isAtomless`.
- `MeasureTheory.torusLinearVAdd`, `MeasureTheory.torusLinearAddAction`,
  `MeasureTheory.torusLinearVAdd_def`, `MeasureTheory.torusLinearAddAction_vadd`,
  `MeasureTheory.measurableVAdd₂_torusLinear`, `MeasureTheory.vaddInvariantMeasure_torusLinear`,
  `MeasureTheory.isAperiodicVAdd_torusLinear_one_sqrt_two`,
  `MeasureTheory.not_isAperiodicVAdd_addCircle_one`.
- `MeasureTheory.exists_crossSection_tube_of_pos_invariant`.

## References

* Sovanlal Mondal, *Grid method for divergence of averages*, arXiv:2207.09032 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function Topology
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Aperiodic Additive Actions and Atomlessness -/

section AperiodicVAdd

/-- An additive action `VAdd G X` is aperiodic with respect to `μ : Measure X` if the set of points
with an orbit collision (`∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x`) has `μ`-measure zero. -/
class IsAperiodicVAdd (G X : Type*) [MeasurableSpace X] [VAdd G X] (μ : Measure X) : Prop where
  /-- The set `{x : X | ∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x}` has `μ`-measure zero. -/
  measure_orbitCollision_eq_zero : μ {x : X | ∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x} = 0

/-- Definitional characterization of `MeasureTheory.IsAperiodicVAdd`. -/
lemma isAperiodicVAdd_def (G X : Type*) [MeasurableSpace X] [VAdd G X] (μ : Measure X) :
    IsAperiodicVAdd G X μ ↔ μ {x : X | ∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x} = 0 :=
  ⟨fun h ↦ h.measure_orbitCollision_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Every additive action is aperiodic with respect to the zero measure. -/
instance instIsAperiodicVAddZero (G X : Type*) [MeasurableSpace X] [VAdd G X] :
    IsAperiodicVAdd G X (0 : Measure X) :=
  ⟨by simp⟩

variable {G X : Type*} [MeasurableSpace X] [VAdd G X]

@[simp, grind =]
lemma isAperiodicVAdd_iff {μ : Measure X} :
    IsAperiodicVAdd G X μ ↔ μ {x : X | ∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x} = 0 :=
  isAperiodicVAdd_def G X μ

/-- Aperiodicity of an additive action transfers along absolute continuity `ν ≪ μ`. -/
theorem IsAperiodicVAdd.of_absolutelyContinuous {μ ν : Measure X} [h : IsAperiodicVAdd G X μ]
    (hνμ : ν ≪ μ) : IsAperiodicVAdd G X ν :=
  ⟨hνμ h.measure_orbitCollision_eq_zero⟩

/-- Restricting a measure preserves aperiodicity of an additive action. -/
theorem IsAperiodicVAdd.restrict {μ : Measure X} [IsAperiodicVAdd G X μ] (A : Set X) :
    IsAperiodicVAdd G X (μ.restrict A) :=
  IsAperiodicVAdd.of_absolutelyContinuous
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Scaling a measure by any finite scalar `c ≠ ∞` preserves `IsAperiodicVAdd`. -/
theorem IsAperiodicVAdd.smul_measure {μ : Measure X} [h : IsAperiodicVAdd G X μ]
    {c : ℝ≥0∞} (hc : c ≠ ∞) : IsAperiodicVAdd G X (c • μ) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, h.measure_orbitCollision_eq_zero]
  lift c to NNReal using hc
  exact_mod_cast mul_zero c

/-- Conditioning a measure on any subset `A` preserves `IsAperiodicVAdd`. -/
theorem IsAperiodicVAdd.cond {μ : Measure X} [IsAperiodicVAdd G X μ] (A : Set X) :
    IsAperiodicVAdd G X μ[|A] :=
  have hrest : IsAperiodicVAdd G X (μ.restrict A) := IsAperiodicVAdd.restrict A
  ⟨by change ((μ A)⁻¹ • μ.restrict A) _ = 0; simp [hrest.measure_orbitCollision_eq_zero]⟩

end AperiodicVAdd

section AperiodicVAddGroup

/-- For an `AddAction G X` of an additive group `G`, `IsAperiodicVAdd G X μ` is equivalent to
the set of points fixed by some nonzero `g : G` having `μ`-measure zero. -/
theorem isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq {G X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] {μ : Measure X} :
    IsAperiodicVAdd G X μ ↔ μ {x : X | ∃ g : G, g ≠ 0 ∧ g +ᵥ x = x} = 0 := by
  rw [isAperiodicVAdd_iff]
  have hset : {x : X | ∃ s t : G, s ≠ t ∧ s +ᵥ x = t +ᵥ x} =
      {x : X | ∃ g : G, g ≠ 0 ∧ g +ᵥ x = x} := by
    ext x
    refine ⟨?_, fun ⟨g, hg, hgx⟩ ↦ ⟨g, 0, hg, by simpa using hgx⟩⟩
    rintro ⟨s, t, hne, hst⟩
    refine ⟨-t + s, fun h0 ↦ hne (eq_of_neg_add_eq_zero h0).symm, ?_⟩
    rw [add_vadd, hst, ← add_vadd, neg_add_cancel, zero_vadd]
  rw [hset]

/-- Any nonzero time-`t` map `(t +ᵥ ·)` of an `ℝ`-action satisfying `IsAperiodicVAdd ℝ X μ` is
aperiodic in the sense of `MeasureTheory.IsAperiodic`. -/
theorem IsAperiodicVAdd.isAperiodic_vadd {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    {μ : Measure X} [h : IsAperiodicVAdd ℝ X μ] {t : ℝ} (ht : t ≠ 0) :
    IsAperiodic (t +ᵥ · : X → X) μ := by
  rw [isAperiodic_iff]
  have hnull := isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq.mp h
  refine measure_mono_null (fun x ⟨n, hn1, hnx⟩ ↦ ?_) hnull
  have hiter : ∀ k : ℕ, (t +ᵥ · : X → X)^[k] x = ((k : ℝ) * t) +ᵥ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, ← add_vadd, Nat.cast_succ]
      congr 1
      ring
  rw [hiter n] at hnx
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨(n : ℝ) * t, mul_ne_zero hn0 ht, hnx⟩

/-- Every aperiodic finite-measure-preserving measurable `ℝ`-action on `[CountablySeparated X]`
forces `IsAtomless μ`. -/
theorem IsAperiodicVAdd.isAtomless {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ] : IsAtomless μ := by
  have : IsAperiodic ((1 : ℝ) +ᵥ · : X → X) μ :=
    IsAperiodicVAdd.isAperiodic_vadd (t := 1) one_ne_zero
  exact IsAperiodic.isAtomless (measurePreserving_vadd (1 : ℝ) μ)

end AperiodicVAddGroup

/-! ### 2. Domain-Authentic Witnesses on `UnitAddTorus (Fin 2)` and `AddCircle 1` -/

section Witnesses

/-- Linear flow `VAdd` of `ℝ` on `UnitAddTorus d` with velocity vector `v : d → ℝ`. -/
@[instance_reducible]
noncomputable def torusLinearVAdd {d : Type*} (v : d → ℝ) : VAdd ℝ (UnitAddTorus d) :=
  ⟨fun t x i ↦ ((t * v i : ℝ) : UnitAddCircle) + x i⟩

/-- Linear flow action of `ℝ` on `UnitAddTorus d` with velocity vector `v : d → ℝ`, sending
`(t, x) ↦ (fun i ↦ ((t * v i : ℝ) : UnitAddCircle) + x i)`. -/
@[instance_reducible]
noncomputable def torusLinearAddAction {d : Type*} (v : d → ℝ) :
    AddAction ℝ (UnitAddTorus d) where
  toVAdd := torusLinearVAdd v
  add_vadd s t x := by
    ext i
    change (((s + t) * v i : ℝ) : UnitAddCircle) + x i =
      ((s * v i : ℝ) : UnitAddCircle) + (((t * v i : ℝ) : UnitAddCircle) + x i)
    rw [add_mul, AddCircle.coe_add]
    abel
  zero_vadd x := by
    ext i
    change ((0 * v i : ℝ) : UnitAddCircle) + x i = x i
    rw [zero_mul, AddCircle.coe_zero, zero_add]

/-- Definitional unfolding of `MeasureTheory.torusLinearVAdd`. -/
lemma torusLinearVAdd_def {d : Type*} (v : d → ℝ) :
    torusLinearVAdd v = ⟨fun t x i ↦ ((t * v i : ℝ) : UnitAddCircle) + x i⟩ :=
  rfl

/-- Evaluation formula for `MeasureTheory.torusLinearAddAction`. -/
lemma torusLinearAddAction_vadd {d : Type*} (v : d → ℝ) (t : ℝ) (x : UnitAddTorus d) (i : d) :
    @VAdd.vadd ℝ (UnitAddTorus d) (torusLinearAddAction v).toVAdd t x i =
      ((t * v i : ℝ) : UnitAddCircle) + x i :=
  rfl

/-- `torusLinearAddAction v` is jointly measurable on `ℝ × UnitAddTorus d`. -/
theorem measurableVAdd₂_torusLinear {d : Type*} [Finite d] (v : d → ℝ) :
    @MeasurableVAdd₂ ℝ (UnitAddTorus d) (torusLinearAddAction v).toVAdd _ _ := by
  refine @MeasurableVAdd₂.mk ℝ (UnitAddTorus d) (torusLinearAddAction v).toVAdd _ _ ?_
  refine Continuous.measurable (continuous_pi fun i ↦ ?_)
  exact ((AddCircle.continuous_mk' 1).comp (continuous_fst.mul continuous_const)).add
    ((continuous_apply i).comp continuous_snd)

/-- `volume` on `UnitAddTorus d` is invariant under `torusLinearAddAction v`. -/
theorem vaddInvariantMeasure_torusLinear {d : Type*} [Fintype d] (v : d → ℝ) :
    @VAddInvariantMeasure ℝ (UnitAddTorus d) (torusLinearAddAction v).toVAdd _ volume := by
  refine @VAddInvariantMeasure.mk ℝ (UnitAddTorus d) (torusLinearAddAction v).toVAdd _ volume ?_
  intro t s hs
  exact (measurePreserving_add_left (volume : Measure (UnitAddTorus d))
    (fun i ↦ ((t * v i : ℝ) : UnitAddCircle))).measure_preimage hs.nullMeasurableSet

/-- **Positive `[Nontrivial]` witness**: the irrational-slope linear flow `(1, √2)` on
`UnitAddTorus (Fin 2)` satisfies `IsAperiodicVAdd ℝ (UnitAddTorus (Fin 2)) volume`. -/
theorem isAperiodicVAdd_torusLinear_one_sqrt_two :
    @IsAperiodicVAdd ℝ (UnitAddTorus (Fin 2)) _
      (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd volume := by
  rw [@isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq ℝ (UnitAddTorus (Fin 2)) _ _
    (torusLinearAddAction ![1, Real.sqrt 2]) volume]
  have hempty : {x : UnitAddTorus (Fin 2) | ∃ g : ℝ, g ≠ 0 ∧
      @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd g x = x} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨g, hg0, hgx⟩
    have h0 := congrFun hgx 0
    have h1 := congrFun hgx 1
    rw [torusLinearAddAction_vadd, Matrix.cons_val_zero, mul_one,
      add_eq_right, AddCircle.coe_eq_zero_iff] at h0
    rw [torusLinearAddAction_vadd, Matrix.cons_val_one, Matrix.cons_val_zero,
      add_eq_right, AddCircle.coe_eq_zero_iff] at h1
    simp only [zsmul_eq_mul, mul_one] at h0 h1
    obtain ⟨m₀, hm₀⟩ := h0
    obtain ⟨m₁, hm₁⟩ := h1
    have hm₀_ne : (m₀ : ℝ) ≠ 0 := by
      intro h0'
      rw [h0'] at hm₀
      exact hg0 hm₀.symm
    have hrat : (((m₁ : ℚ) / (m₀ : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      have hmul : (m₀ : ℝ) * Real.sqrt 2 = (m₁ : ℝ) := by
        calc
          (m₀ : ℝ) * Real.sqrt 2 = g * Real.sqrt 2 := by rw [← hm₀]
          _ = (m₁ : ℝ) := hm₁.symm
      field_simp [hm₀_ne]
      linarith
    exact irrational_sqrt_two ⟨(m₁ : ℚ) / (m₀ : ℚ), hrat⟩
  exact (congrArg volume hempty).trans measure_empty

/-- **Negative `[Nontrivial]` witness**: the translation flow on `AddCircle (1 : ℝ)` is not
aperiodic with respect to `volume` (`¬ IsAperiodicVAdd ℝ (AddCircle (1 : ℝ)) volume`). -/
theorem not_isAperiodicVAdd_addCircle_one :
    ¬ IsAperiodicVAdd ℝ (AddCircle (1 : ℝ)) volume := by
  rw [isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq]
  have huniv : {x : AddCircle (1 : ℝ) | ∃ g : ℝ, g ≠ 0 ∧ g +ᵥ x = x} = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ⟨1, one_ne_zero, ?_⟩
    change ((1 : ℝ) : AddCircle (1 : ℝ)) + x = x
    simp
  rw [huniv]
  simp

end Witnesses

/-! ### 3. Anti-Collision Cross-Section Lemma via Moving Orbit Averages -/

section AntiCollisionCrossSection

private noncomputable def orbitWindowAvg {X : Type*} [AddAction ℝ X] (B : Set X) (x : X) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, B.indicator (1 : X → ℝ) (s +ᵥ x)

private lemma orbitWindowAvg_measurable {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {B : Set X} (hB : MeasurableSet B) :
    Measurable (orbitWindowAvg B) := by
  have hg : Measurable (fun p : X × ℝ ↦ B.indicator (1 : X → ℝ) (p.2 +ᵥ p.1)) :=
    (measurable_const.indicator hB).comp (measurable_snd.vadd measurable_fst)
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

private lemma orbitWindowAvg_locallyIntegrable {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {B : Set X} (hB : MeasurableSet B) (x : X) :
    LocallyIntegrable (fun s : ℝ ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)) volume := by
  have hmeas : Measurable (fun s : ℝ ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)) :=
    (measurable_const.indicator hB).comp (measurable_vadd_const x)
  refine fun y ↦ ⟨Ioo (y - 1) (y + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (y - 1) (y + 1)) volume :=
    integrableOn_const (hs := by simp) (hC := by simp)
  refine hconst.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  by_cases h : s +ᵥ x ∈ B <;> simp [h]

private lemma orbitWindowAvg_bounds {X : Type*} [AddAction ℝ X] [MeasurableSpace X]
    [MeasurableVAdd₂ ℝ X] {B : Set X} (hB : MeasurableSet B) (x : X) :
    0 ≤ orbitWindowAvg B x ∧ orbitWindowAvg B x ≤ 1 := by
  have hint : IntegrableOn (fun s : ℝ ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)) (Ioc 0 1) volume :=
    ((orbitWindowAvg_locallyIntegrable hB x).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun s _ ↦
    by by_cases h : s +ᵥ x ∈ B <;> simp [h], ?_⟩
  calc
    orbitWindowAvg B x ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on hint (integrableOn_const (hs := by simp) (hC := by simp))
        measurableSet_Ioc fun s _ ↦ by by_cases h : s +ᵥ x ∈ B <;> simp [h]
    _ = 1 := by simp

private lemma orbitWindowAvg_lipschitz {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {B : Set X} (hB : MeasurableSet B) (x : X) (t₁ t₂ : ℝ) :
    |orbitWindowAvg B (t₁ +ᵥ x) - orbitWindowAvg B (t₂ +ᵥ x)| ≤ |t₁ - t₂| := by
  wlog hle : t₂ ≤ t₁ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact this t₂ t₁ (le_of_not_ge hle)
  let g : ℝ → ℝ := fun s ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)
  have hg_loc : LocallyIntegrable g volume := orbitWindowAvg_locallyIntegrable hB x
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    intervalIntegrable_iff.mpr <|
      (hg_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hshift : ∀ t : ℝ, orbitWindowAvg B (t +ᵥ x) = ∫ s in t..(t + 1), g s := fun t ↦ by
    rw [orbitWindowAvg, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) g t
    simp only [zero_add, add_comm (1 : ℝ) t] at hcomp
    rw [← hcomp]; congr 1; ext s; simp [g, add_vadd]
  rw [hshift t₁, hshift t₂]
  have hdiff : (∫ s in t₁..(t₁ + 1), g s) - (∫ s in t₂..(t₂ + 1), g s) =
      (∫ s in (t₂ + 1)..(t₁ + 1), g s) - (∫ s in t₂..t₁, g s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hg_int t₂ t₁) (hg_int t₁ (t₁ + 1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int t₂ (t₂ + 1)) (hg_int (t₂ + 1) (t₁ + 1))
    linarith
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hbnd : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ s in a..b, g s ∧ (∫ s in a..b, g s) ≤ b - a := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      by by_cases h : s +ᵥ x ∈ B <;> simp [g, h], ?_⟩
    calc
      (∫ s in Ioc a b, g s) ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on (hg_int a b).1 (integrableOn_const (hs := by simp) (hC := by simp))
          measurableSet_Ioc fun s _ ↦ by by_cases h : s +ᵥ x ∈ B <;> simp [g, h]
      _ = b - a := by simp [sub_nonneg.mpr hab]
  have ⟨hA0, hA1⟩ := hbnd (t₂ + 1) (t₁ + 1) (by linarith)
  have ⟨hB0, hB1⟩ := hbnd t₂ t₁ hle
  rw [abs_le]; constructor <;> linarith

private lemma orbitWindowAvg_not_const_of_pos {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {B : Set X} (hB : MeasurableSet B)
    (hdisj : Disjoint B (((1 : ℝ) +ᵥ ·) '' B)) {x : X} (hpos : 0 < orbitWindowAvg B x) :
    ∃ q₁ ∈ Icc (0 : ℝ) 1, ∃ q₂ ∈ Icc (0 : ℝ) 1,
      (∃ r₁ : ℚ, (r₁ : ℝ) = q₁) ∧ (∃ r₂ : ℚ, (r₂ : ℝ) = q₂) ∧
        orbitWindowAvg B (q₁ +ᵥ x) < orbitWindowAvg B (q₂ +ᵥ x) := by
  by_contra hnot
  push Not at hnot
  have hconst_rat : ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 →
      orbitWindowAvg B ((r : ℝ) +ᵥ x) = orbitWindowAvg B x := by
    intro r hr
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hle1 := hnot (r : ℝ) hr 0 h0 ⟨r, rfl⟩ ⟨0, by simp⟩
    have hle2 := hnot 0 h0 (r : ℝ) hr ⟨0, by simp⟩ ⟨r, rfl⟩
    simp only [zero_vadd] at hle1 hle2
    linarith
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, orbitWindowAvg B (t +ᵥ x) = orbitWindowAvg B x := by
    intro t ht
    by_contra hne
    let ε := |orbitWindowAvg B (t +ᵥ x) - orbitWindowAvg B x| / 2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp at hne
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt ht0 (sub_lt_self t hε))
      have hrI : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans ht.2⟩
      have hlip := orbitWindowAvg_lipschitz hB x t (r : ℝ)
      rw [hconst_rat r hrI] at hlip
      have hdist : |t - (r : ℝ)| < ε := by
        rw [abs_of_pos (sub_pos.mpr hr2)]; linarith [le_max_right 0 (t - ε)]
      have h2ε : 2 * ε = |orbitWindowAvg B (t +ᵥ x) - orbitWindowAvg B x| := mul_div_cancel₀ _
        two_ne_zero
      linarith [hlip.trans_lt hdist]
  let g : ℝ → ℝ := fun s ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)
  have hg_loc : LocallyIntegrable g volume := orbitWindowAvg_locallyIntegrable hB x
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    intervalIntegrable_iff.mpr <|
      (hg_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hfun_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..(t + 1), g s) - (∫ s in (0 : ℝ)..t, g s) = orbitWindowAvg B x := by
    intro t ht
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t) (hg_int t (t + 1))
    have hshift : orbitWindowAvg B (t +ᵥ x) = ∫ s in t..(t + 1), g s := by
      rw [orbitWindowAvg, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) g t
      simp only [zero_add, add_comm (1 : ℝ) t] at hcomp
      rw [← hcomp]; congr 1; ext s; simp [g, add_vadd]
    linarith [hconst t ht]
  have hshift_ae : ∀ᵐ t ∂volume, ∀ c : ℝ,
      HasDerivAt (fun x ↦ ∫ s in c..x, g s) (g (t + 1)) (t + 1) :=
    (measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving.ae
      (LocallyIntegrable.ae_hasDerivAt_integral hg_loc)
  have hderiv_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → g (t + 1) - g t = 0 := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg_loc, hshift_ae] with t ht0 ht1 htI
    have hd0 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t := ht0 0
    have hd1_comp := (ht1 0).comp t ((hasDerivAt_id t).add_const (1 : ℝ))
    have hd1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..(u + 1), g s) (g (t + 1)) t := by
      convert hd1_comp using 1
      · rfl
      · exact (mul_one _).symm
    have hsub : HasDerivAt (fun u ↦ (∫ s in (0 : ℝ)..(u + 1), g s) - ∫ s in (0 : ℝ)..u, g s)
        (g (t + 1) - g t) t := hd1.sub hd0
    have hcongr : (fun u ↦ (∫ s in (0 : ℝ)..(u + 1), g s) - ∫ s in (0 : ℝ)..u, g s) =ᶠ[𝓝 t]
        fun _ ↦ orbitWindowAvg B x := by
      filter_upwards [Icc_mem_nhds htI.1 htI.2] with u hu using hfun_eq u hu
    exact hsub.unique ((hasDerivAt_const t (orbitWindowAvg B x)).congr_of_eventuallyEq hcongr)
  have hg_zero : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → g t = 0 := by
    have hsingle : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    rw [ae_iff] at hderiv_ae ⊢
    refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null hderiv_ae hsingle)
    push Not at ht
    rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
    · exact Or.inr rfl
    · refine Or.inl fun hgt ↦ ht.2 ?_
      have hd := hgt ⟨ht.1.1, hlt⟩
      by_cases hB_mem : t +ᵥ x ∈ B
      · have hnot1 : (t + 1) +ᵥ x ∉ B := by
          intro h1
          have himg : (1 : ℝ) +ᵥ (t +ᵥ x) ∈ ((1 : ℝ) +ᵥ ·) '' B := ⟨t +ᵥ x, hB_mem, rfl⟩
          rw [← add_vadd, add_comm (1 : ℝ) t] at himg
          exact Set.disjoint_left.mp hdisj h1 himg
        simp [g, hB_mem, hnot1] at hd
      · simp [g, hB_mem]
  have havg0 : orbitWindowAvg B x = 0 := setIntegral_eq_zero_of_ae_eq_zero hg_zero
  linarith

private lemma exists_rat_gap_orbitWindowAvg {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {A : Set X} (hA : MeasurableSet A) (hA_inv : ∀ t : ℝ, (t +ᵥ · : X → X) ⁻¹' A = A)
    (hA_pos : 0 < μ A) :
    ∃ (B : Set X) (a b : ℚ), MeasurableSet B ∧ B ⊆ A ∧ (a : ℝ) < (b : ℝ) ∧
      0 < μ {x ∈ A | (∃ q₁ : ℚ, (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ orbitWindowAvg B ((q₁ : ℝ) +ᵥ x) < a) ∧
        (∃ q₂ : ℚ, (q₂ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (b : ℝ) < orbitWindowAvg B ((q₂ : ℝ) +ᵥ x))} := by
  let T1 : X ≃ᵐ X := MeasurableEquiv.vadd (1 : ℝ)
  have hAper : IsAperiodic T1 μ := by
    change IsAperiodic ((1 : ℝ) +ᵥ · : X → X) μ
    exact IsAperiodicVAdd.isAperiodic_vadd one_ne_zero
  obtain ⟨B, hBm, hBA, hBpos, hBdisj_iter⟩ :=
    exists_measurable_subset_pos_disjoint_iterate_image (T := T1) 2 hA hA_pos
  have hBdisj : Disjoint B (((1 : ℝ) +ᵥ ·) '' B) := by
    simpa [T1] using hBdisj_iter 1 le_rfl (by omega)
  have hφ_pos_set : 0 < μ {x ∈ A | 0 < orbitWindowAvg B x} := by
    by_contra h0
    have hnull : μ {x ∈ A | 0 < orbitWindowAvg B x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hφ_int_zero : ∫ x, orbitWindowAvg B x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ x ∂μ, orbitWindowAvg B x = 0
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      have hx_pos : 0 < orbitWindowAvg B x :=
        lt_of_le_of_ne (orbitWindowAvg_bounds hBm x).1 (Ne.symm hx)
      refine ⟨?_, hx_pos⟩
      by_contra hxA
      have h0' : orbitWindowAvg B x = 0 := by
        rw [orbitWindowAvg]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        have hnotB : s +ᵥ x ∉ B := fun hsB ↦ hxA <| by
          have hsA : s +ᵥ x ∈ A := hBA hsB
          rwa [← mem_preimage, hA_inv s] at hsA
        simp [hnotB]
      linarith
    have hg_meas : Measurable (fun p : X × ℝ ↦ B.indicator (1 : X → ℝ) (p.2 +ᵥ p.1)) :=
      (measurable_const.indicator hBm).comp (measurable_snd.vadd measurable_fst)
    have hvol_fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]; simp⟩
    have hg_int : Integrable (fun p : X × ℝ ↦ B.indicator (1 : X → ℝ) (p.2 +ᵥ p.1))
        (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p.2 +ᵥ p.1 ∈ B <;> simp [hp]
    have hswap : ∫ x, orbitWindowAvg B x ∂μ =
        ∫ s in Ioc (0 : ℝ) 1, (∫ x, B.indicator (1 : X → ℝ) (s +ᵥ x) ∂μ) ∂volume := by
      simpa [orbitWindowAvg] using integral_integral_swap hg_int
    have hslice : ∀ s : ℝ, ∫ x, B.indicator (1 : X → ℝ) (s +ᵥ x) ∂μ = μ.real B := fun s ↦ by
      have hcomp : (fun x ↦ B.indicator (1 : X → ℝ) (s +ᵥ x)) =
          ((s +ᵥ · : X → X) ⁻¹' B).indicator (1 : X → ℝ) := by
        ext x; by_cases hx : s +ᵥ x ∈ B <;> simp [hx]
      rw [hcomp, integral_indicator_one (measurable_const_vadd s hBm), measureReal_def,
        measureReal_def, (measurePreserving_vadd s μ).measure_preimage hBm.nullMeasurableSet]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ hslice s)] at hswap
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul] at hswap
    have hpos_real : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B)
    linarith [hφ_int_zero, hswap, hpos_real]
  let cell : ℚ × ℚ × ℚ × ℚ → Set X := fun ⟨a, b, q₁, q₂⟩ ↦
    if (a : ℝ) < (b : ℝ) ∧ (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (q₂ : ℝ) ∈ Icc (0 : ℝ) 1 then
      {x ∈ A | orbitWindowAvg B ((q₁ : ℝ) +ᵥ x) < a ∧ (b : ℝ) < orbitWindowAvg B ((q₂ : ℝ) +ᵥ x)}
    else ∅
  have hcov : {x ∈ A | 0 < orbitWindowAvg B x} ⊆ ⋃ p : ℚ × ℚ × ℚ × ℚ, cell p := by
    rintro x ⟨hxA, hxpos⟩
    obtain ⟨q₁, hq₁I, q₂, hq₂I, ⟨r₁, rfl⟩, ⟨r₂, rfl⟩, hlt⟩ :=
      orbitWindowAvg_not_const_of_pos hBm hBdisj hxpos
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    refine mem_iUnion.mpr ⟨⟨a, b, r₁, r₂⟩, ?_⟩
    have hab : (a : ℝ) < (b : ℝ) := hb1
    simp only [cell, hab, hq₁I, hq₂I, and_self, ↓reduceIte, mem_ofPred_eq]
    exact ⟨hxA, ha1, hb2⟩
  have hne : ∃ p : ℚ × ℚ × ℚ × ℚ, 0 < μ (cell p) := by
    by_contra hall
    push Not at hall
    have h0 := measure_mono_null hcov (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p))
    exact hφ_pos_set.ne' h0
  obtain ⟨⟨a, b, q₁, q₂⟩, hp⟩ := hne
  by_cases hcond : (a : ℝ) < (b : ℝ) ∧ (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (q₂ : ℝ) ∈ Icc (0 : ℝ) 1
  · refine ⟨B, a, b, hBm, hBA, hcond.1, hp.trans_le (measure_mono ?_)⟩
    simp only [cell, hcond, and_self, ↓reduceIte]
    exact fun x ⟨hxA, h1, h2⟩ ↦ ⟨hxA, ⟨q₁, hcond.2.1, h1⟩, ⟨q₂, hcond.2.2, h2⟩⟩
  · have hemp : cell (a, b, q₁, q₂) = ∅ := by
      dsimp [cell]; split_ifs; rfl
    rw [hemp, measure_empty] at hp
    exact (lt_irrefl 0 hp).elim

private lemma measurable_last_nonpos_lt {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableConstVAdd ℝ X] {φ : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂|)
    (a' : ℝ) {D : Set X} (hD : MeasurableSet D) (decD : DecidablePred (· ∈ D))
    (hne : ∀ z ∈ D, ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ z) < a') :
    Measurable
      (fun z : X ↦ @ite _ (z ∈ D) (decD z) (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) 0) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hsplit :
      (fun z : X ↦ @ite _ (z ∈ D) (decD z) (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) 0) ⁻¹'
        Ioi c = (D ∩ {z | c < sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}}) ∪
          (Dᶜ ∩ if c < 0 then Set.univ else ∅) := by
    ext z; by_cases hz : z ∈ D <;> by_cases hc : c < 0 <;> simp [hz, hc]
  rw [hsplit]
  refine MeasurableSet.union ?_ (hD.compl.inter (by split_ifs <;> simp))
  by_cases hc0 : 0 ≤ c
  · convert MeasurableSet.empty
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hzD, hlt⟩
    obtain ⟨s₀, hs₀⟩ := hne z hzD
    have hlt' : c < sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'} := hlt
    linarith [csSup_le (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) ⟨s₀, hs₀⟩ fun _ hs ↦ hs.1]
  · have hc0' : c < 0 := not_le.mp hc0
    have hset : D ∩ {z | c < sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}} =
        D ∩ ⋃ (q : ℚ) (_ : c < (q : ℝ) ∧ (q : ℝ) ≤ 0), {z | φ ((q : ℝ) +ᵥ z) < a'} := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      refine and_congr_right fun hzD ↦ ?_
      obtain ⟨s₀, hs₀⟩ := hne z hzD
      rw [lt_csSup_iff (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) ⟨0, fun _ hs ↦ hs.1⟩ ⟨s₀, hs₀⟩]
      refine ⟨?_, fun ⟨q, ⟨hcq, hq0⟩, hqa⟩ ↦ ⟨(q : ℝ), ⟨hq0, hqa⟩, hcq⟩⟩
      rintro ⟨s, ⟨hs0, hsa⟩, hcs⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs_neg
      · exact ⟨0, ⟨by simpa using hcs, by simp⟩, by simpa using hsa⟩
      · let η := (a' - φ (s +ᵥ z)) / 2
        have hη : 0 < η := half_pos (sub_pos.mpr hsa)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hcs (sub_lt_self s hη))
        refine ⟨q, ⟨(le_max_left _ _).trans_lt hq1, hq2.le.trans hs0⟩, ?_⟩
        have hlip := (abs_le.mp (hφ_lip z (q : ℝ) s)).2
        have hsub_lt : s - (q : ℝ) < η := by
          linarith [(le_max_right c (s - η)).trans_lt hq1]
        have hdist : |(q : ℝ) - s| < η := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]; exact hsub_lt
        have h2η : 2 * η = a' - φ (s +ᵥ z) := mul_div_cancel₀ _ two_ne_zero
        linarith
    rw [hset]
    exact hD.inter (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      (hφ_meas.comp (measurable_const_vadd (q : ℝ))) measurableSet_Iio)

private lemma first_crossing_ge_le_iff {X : Type*} [AddAction ℝ X] {φ σ : X → ℝ}
    (hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂|)
    {b c : ℝ} (hc0 : c ≤ 0) {z : X} (hσc : σ z ≤ c) :
    (∃ v : ℝ, v ∈ Icc (σ z) c ∧ b ≤ φ (v +ᵥ z)) ↔
      ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ≤ c ∧ σ z ≤ (q : ℝ) + 1 / ((n : ℝ) + 1) ∧
        b - 1 / ((n : ℝ) + 1) < φ ((q : ℝ) +ᵥ z) := by
  have hcont : Continuous (fun s : ℝ ↦ φ (s +ᵥ z)) :=
    Metric.continuous_iff.mpr fun t ε hε ↦ ⟨ε, hε, fun s hst ↦
      by rw [Real.dist_eq] at hst ⊢; exact (hφ_lip z s t).trans_lt hst⟩
  refine ⟨fun ⟨v, hvI, hvb⟩ n ↦ ?_, fun hall ↦ ?_⟩
  · let η : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hη : 0 < η := by positivity
    have hη_lt : η < 1 / ((n : ℝ) + 1) := by
      dsimp [η]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self v hη)
    refine ⟨q, hq2.le.trans hvI.2, by linarith [hvI.1], ?_⟩
    have hlip := (abs_le.mp (hφ_lip z (q : ℝ) v)).1
    have hdist : |(q : ℝ) - v| < η := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]; linarith
    linarith
  · obtain ⟨w₀, hw₀I, hw₀max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hσc) hcont.continuousOn
    refine ⟨w₀, hw₀I, ?_⟩
    by_contra hlt
    let gap := b - φ (w₀ +ᵥ z)
    have hgap : 0 < gap := sub_pos.mpr (not_le.mp hlt)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / gap)
    have hinv_lt : 2 / ((n : ℝ) + 1) < gap := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hgap).mp (hn.trans (lt_add_one (n : ℝ)))]
    obtain ⟨q, hqc, hσq, hφq⟩ := hall n
    let q' := max (σ z) (q : ℝ)
    have hq'_dist : |q' - (q : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
      by_cases hle : σ z ≤ (q : ℝ)
      · rw [show q' = (q : ℝ) from max_eq_right hle, sub_self, abs_zero]; positivity
      · rw [not_le] at hle
        rw [show q' = σ z from max_eq_left hle.le, abs_of_pos (sub_pos.mpr hle)]; linarith
    have hlip := (abs_le.mp (hφ_lip z q' (q : ℝ))).1
    have hφ_w₀ : φ (q' +ᵥ z) ≤ φ (w₀ +ᵥ z) := hw₀max ⟨le_max_left _ _, max_le hσc hqc⟩
    have h2 : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
    have := hc0
    dsimp [gap] at hinv_lt; linarith

private lemma measurable_first_crossing_ge {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableConstVAdd ℝ X] {φ σ : X → ℝ} (hφ_meas : Measurable φ) (hσ_meas : Measurable σ)
    (hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂|)
    (b : ℝ) {E : Set X} (hE : MeasurableSet E) (decE : DecidablePred (· ∈ E))
    (hne : ∀ z ∈ E, ∃ v : ℝ, v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)) :
    Measurable (fun z : X ↦
      @ite _ (z ∈ E) (decE z) (sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)}) 0) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hsplit :
      (fun z : X ↦ @ite _ (z ∈ E) (decE z) (sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)}) 0) ⁻¹'
        Iic c = (E ∩ {z | sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)} ≤ c}) ∪
          (Eᶜ ∩ if 0 ≤ c then Set.univ else ∅) := by
    ext z; by_cases hz : z ∈ E <;> by_cases hc : 0 ≤ c <;> simp [hz, hc]
  rw [hsplit]
  refine MeasurableSet.union ?_ (hE.compl.inter (by split_ifs <;> simp))
  by_cases hc0 : 0 ≤ c
  · have hset : E ∩ {z | sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)} ≤ c} = E := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]; intro hzE
      obtain ⟨v₀, hv₀I, hv₀b⟩ := hne z hzE
      exact (csInf_le (s := {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)})
        ⟨σ z, fun _ hv ↦ hv.1.1⟩ ⟨hv₀I, hv₀b⟩).trans (hv₀I.2.trans hc0)
    rw [hset]; exact hE
  · have hc0' : c < 0 := not_le.mp hc0
    have hset : E ∩ {z | sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)} ≤ c} =
        E ∩ (σ ⁻¹' Iic c) ∩ ⋂ n : ℕ, ⋃ (q : ℚ) (_ : (q : ℝ) ≤ c),
          ((σ ⁻¹' Iic ((q : ℝ) + 1 / ((n : ℝ) + 1))) ∩
            {z | b - 1 / ((n : ℝ) + 1) < φ ((q : ℝ) +ᵥ z)}) := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, mem_iInter, mem_iUnion]
      refine ⟨fun ⟨hzE, hle_c⟩ ↦ ?_, fun ⟨⟨hzE, hσ_c⟩, hall⟩ ↦ ⟨hzE, ?_⟩⟩
      · have hcont : Continuous (fun s : ℝ ↦ φ (s +ᵥ z)) :=
          Metric.continuous_iff.mpr fun t ε hε ↦ ⟨ε, hε, fun s hst ↦
            by rw [Real.dist_eq] at hst ⊢; exact (hφ_lip z s t).trans_lt hst⟩
        have hcl : IsClosed {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)} :=
          isClosed_Icc.inter (isClosed_Ici.preimage hcont)
        obtain ⟨v₀, hv₀⟩ := hne z hzE
        have hmem := hcl.csInf_mem ⟨v₀, hv₀⟩ ⟨σ z, fun _ hv ↦ hv.1.1⟩
        have hσ_c : σ z ≤ c := hmem.1.1.trans hle_c
        exact ⟨⟨hzE, hσ_c⟩, fun n ↦ by
          obtain ⟨q, hqc, hσq, hφq⟩ := (first_crossing_ge_le_iff hφ_lip hc0'.le hσ_c).mp
            ⟨_, ⟨hmem.1.1, hle_c⟩, hmem.2⟩ n
          exact ⟨q, hqc, hσq, hφq⟩⟩
      · obtain ⟨w₀, hw₀I, hw₀_ge⟩ := (first_crossing_ge_le_iff hφ_lip hc0'.le hσ_c).mpr
          fun n ↦ by obtain ⟨q, hqc, hσq, hφq⟩ := hall n; exact ⟨q, hqc, hσq, hφq⟩
        exact (csInf_le (s := {v : ℝ | v ∈ Icc (σ z) 0 ∧ b ≤ φ (v +ᵥ z)})
          ⟨σ z, fun _ hv ↦ hv.1.1⟩ ⟨⟨hw₀I.1, hw₀I.2.trans hc0'.le⟩, hw₀_ge⟩).trans hw₀I.2
    rw [hset]
    refine (hE.inter (hσ_meas measurableSet_Iic)).inter ?_
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      (hσ_meas measurableSet_Iic).inter
        ((hφ_meas.comp (measurable_const_vadd (q : ℝ))) measurableSet_Ioi)

private lemma crossing_pullback_eq_zero {X : Type*} [AddAction ℝ X] {φ : X → ℝ}
    (hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂|)
    {a' b : ℝ} {z : X}
    (hzD : ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ z) < a')
    (hzE : ∃ v : ℝ, v ∈ Icc (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) 0 ∧ b ≤ φ (v +ᵥ z)) :
    let σz := sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}
    let vz := sInf {v : ℝ | v ∈ Icc σz 0 ∧ b ≤ φ (v +ᵥ z)}
    (∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a') ∧
      sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a'} = σz - vz ∧
      (∃ u : ℝ, u ∈ Icc (σz - vz) 0 ∧ b ≤ φ (u +ᵥ (vz +ᵥ z))) ∧
      sInf {u : ℝ | u ∈ Icc (σz - vz) 0 ∧ b ≤ φ (u +ᵥ (vz +ᵥ z))} = 0 := by
  intro σz vz; obtain ⟨s₀, hs₀0, hs₀a'⟩ := hzD; obtain ⟨v₀, hv₀I, hv₀b⟩ := hzE
  have hcont : Continuous (fun s : ℝ ↦ φ (s +ᵥ z)) :=
    Metric.continuous_iff.mpr fun t ε hε ↦ ⟨ε, hε, fun s hst ↦
      by rw [Real.dist_eq] at hst ⊢; exact (hφ_lip z s t).trans_lt hst⟩
  have hcl : IsClosed {v : ℝ | v ∈ Icc σz 0 ∧ b ≤ φ (v +ᵥ z)} :=
    isClosed_Icc.inter (isClosed_Ici.preimage hcont)
  have hmem : vz ∈ {v : ℝ | v ∈ Icc σz 0 ∧ b ≤ φ (v +ᵥ z)} :=
    hcl.csInf_mem ⟨v₀, hv₀I, hv₀b⟩ ⟨σz, fun _ hv ↦ hv.1.1⟩
  have hs₀_le_σ : s₀ ≤ σz :=
    le_csSup (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) ⟨0, fun _ hs ↦ hs.1⟩ ⟨hs₀0, hs₀a'⟩
  have hvzD : ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a' :=
    ⟨s₀ - vz, by linarith [hmem.1.1], by rwa [← add_vadd, sub_add_cancel]⟩
  have hσ_eq : sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a'} = σz - vz := by
    refine le_antisymm
      (csSup_le (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a'})
        ⟨s₀ - vz, by linarith [hmem.1.1], by rwa [← add_vadd, sub_add_cancel]⟩ ?_) ?_
    · rintro s ⟨hs0, hsa⟩; rw [← add_vadd] at hsa
      linarith [le_csSup (s := {w : ℝ | w ≤ 0 ∧ φ (w +ᵥ z) < a'})
        ⟨0, fun _ hw ↦ hw.1⟩ ⟨by linarith [hmem.1.2], hsa⟩]
    · refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨w, ⟨hw0, hwa⟩, hcw⟩ :=
        (lt_csSup_iff (s := {w : ℝ | w ≤ 0 ∧ φ (w +ᵥ z) < a'}) ⟨0, fun _ hw ↦ hw.1⟩
          ⟨s₀, hs₀0, hs₀a'⟩).mp (by linarith : c + vz < σz)
      have hw_le : w ≤ σz :=
        le_csSup (s := {u : ℝ | u ≤ 0 ∧ φ (u +ᵥ z) < a'}) ⟨0, fun _ hu ↦ hu.1⟩ ⟨hw0, hwa⟩
      exact (by linarith : c < w - vz).trans_le
        (le_csSup (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (vz +ᵥ z)) < a'}) ⟨0, fun _ hs ↦ hs.1⟩
          ⟨by linarith [hmem.1.1], by rwa [← add_vadd, sub_add_cancel]⟩)
  have h0I : (0 : ℝ) ∈ Icc (σz - vz) 0 := ⟨by linarith [hmem.1.1], le_rfl⟩
  have h0b : b ≤ φ ((0 : ℝ) +ᵥ (vz +ᵥ z)) := by simpa using hmem.2
  refine ⟨hvzD, hσ_eq, ⟨0, h0I, h0b⟩, le_antisymm
    (csInf_le (s := {u : ℝ | u ∈ Icc (σz - vz) 0 ∧ b ≤ φ (u +ᵥ (vz +ᵥ z))})
      ⟨σz - vz, fun _ hu ↦ hu.1.1⟩ ⟨h0I, h0b⟩) ?_⟩
  refine le_csInf (s := {u : ℝ | u ∈ Icc (σz - vz) 0 ∧ b ≤ φ (u +ᵥ (vz +ᵥ z))}) ⟨0, h0I, h0b⟩ ?_
  rintro u ⟨⟨hu1, hu2⟩, hub⟩
  rcases eq_or_lt_of_le hu2 with rfl | hu_neg
  · exact le_rfl
  · exfalso; rw [← add_vadd] at hub
    linarith [csInf_le (s := {v : ℝ | v ∈ Icc σz 0 ∧ b ≤ φ (v +ᵥ z)})
      ⟨σz, fun _ hv ↦ hv.1.1⟩ ⟨⟨by linarith, by linarith [hmem.1.2]⟩, hub⟩]

private lemma crossing_pushforward_eq_neg {X : Type*} [AddAction ℝ X] {φ : X → ℝ}
    (hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂|)
    {a' b : ℝ} (ha'b : a' < b) {x : X}
    (hxD : ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ x) < a')
    (hxE : ∃ v : ℝ, v ∈ Icc (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) 0 ∧ b ≤ φ (v +ᵥ x))
    (hx0 : sInf {v : ℝ | v ∈ Icc (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) 0 ∧ b ≤ φ (v +ᵥ x)} = 0)
    {t : ℝ} (ht : t ∈ Ico 0 (b - a')) :
    let σx := sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}
    (∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a') ∧
      sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a'} = σx - t ∧
      (∃ v : ℝ, v ∈ Icc (σx - t) 0 ∧ b ≤ φ (v +ᵥ (t +ᵥ x))) ∧
      sInf {v : ℝ | v ∈ Icc (σx - t) 0 ∧ b ≤ φ (v +ᵥ (t +ᵥ x))} = -t := by
  intro σx; obtain ⟨s₀, hs₀0, hs₀a'⟩ := hxD; obtain ⟨v₀, hv₀I, hv₀b⟩ := hxE
  have hσx_le0 : σx ≤ 0 :=
    csSup_le (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) ⟨s₀, hs₀0, hs₀a'⟩ fun _ hs ↦ hs.1
  have hσx_φ : φ (σx +ᵥ x) ≤ a' := by
    by_contra hgt
    let η := (φ (σx +ᵥ x) - a') / 2
    have hη : 0 < η := half_pos (sub_pos.mpr (not_le.mp hgt))
    obtain ⟨s, ⟨hs0, hsa⟩, hs_gt⟩ :=
      (lt_csSup_iff (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) ⟨0, fun _ hs ↦ hs.1⟩
        ⟨s₀, hs₀0, hs₀a'⟩).mp (sub_lt_self σx hη)
    have hlip := (abs_le.mp (hφ_lip x σx s)).2
    have hdist : |σx - s| < η := by
      rw [abs_of_nonneg (sub_nonneg.mpr
        (le_csSup (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) ⟨0, fun _ hs ↦ hs.1⟩ ⟨hs0, hsa⟩))]
      linarith
    dsimp [η] at hdist; linarith
  have hcont : Continuous (fun s : ℝ ↦ φ (s +ᵥ x)) :=
    Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun s hsu ↦
      by rw [Real.dist_eq] at hsu ⊢; exact (hφ_lip x s u).trans_lt hsu⟩
  have hcl : IsClosed {v : ℝ | v ∈ Icc σx 0 ∧ b ≤ φ (v +ᵥ x)} :=
    isClosed_Icc.inter (isClosed_Ici.preimage hcont)
  have hmem0 : (0 : ℝ) ∈ {v : ℝ | v ∈ Icc σx 0 ∧ b ≤ φ (v +ᵥ x)} := by
    simpa only [σx, hx0] using hcl.csInf_mem ⟨v₀, hv₀I, hv₀b⟩ ⟨σx, fun _ hv ↦ hv.1.1⟩
  have hσx_neg : σx < 0 := lt_of_le_of_ne hσx_le0 fun h0 ↦ by
    have hb0 : b ≤ φ x := by simpa using hmem0.2
    rw [h0, zero_vadd] at hσx_φ; linarith [ha'b]
  have hφ0_eq_b : φ x = b := by
    refine le_antisymm ?_ (by simpa using hmem0.2)
    by_contra hgt_b
    let η := min (-σx) ((φ x - b) / 2)
    have hη1 : η ≤ -σx := min_le_left _ _
    have hη2 : η ≤ (φ x - b) / 2 := min_le_right _ _
    have hη : 0 < η := lt_min (neg_pos.mpr hσx_neg) (half_pos (sub_pos.mpr (not_le.mp hgt_b)))
    let u := -(η / 2)
    have hu_lt_b : φ (u +ᵥ x) < b := by
      by_contra hge
      have hu_mem : u ∈ {v : ℝ | v ∈ Icc σx 0 ∧ b ≤ φ (v +ᵥ x)} :=
        ⟨⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩, not_lt.mp hge⟩
      have hge0 : 0 ≤ u := by
        simpa only [σx, hx0] using csInf_le (s := {v : ℝ | v ∈ Icc σx 0 ∧ b ≤ φ (v +ᵥ x)})
          ⟨σx, fun _ hv ↦ hv.1.1⟩ hu_mem
      dsimp [u] at hge0; linarith
    have hlip := (abs_le.mp (hφ_lip x 0 u)).2
    have hdist : |(0 : ℝ) - u| = η / 2 := by
      dsimp [u]; rw [zero_sub, neg_neg, abs_of_pos (half_pos hη)]
    rw [zero_vadd, hdist] at hlip; linarith
  have hgt_0t : ∀ u ∈ Icc 0 t, a' < φ (u +ᵥ x) := fun u ⟨hu0, hut⟩ ↦ by
    have hlip := (abs_le.mp (hφ_lip x 0 u)).2
    rw [zero_vadd, hφ0_eq_b, zero_sub, abs_neg, abs_of_nonneg hu0] at hlip
    linarith [hut.trans_lt ht.2]
  have htxD : ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a' :=
    ⟨s₀ - t, by linarith [ht.1], by rwa [← add_vadd, sub_add_cancel]⟩
  have hσ_shift : sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a'} = σx - t := by
    refine le_antisymm
      (csSup_le (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a'})
        ⟨s₀ - t, by linarith [ht.1], by rwa [← add_vadd, sub_add_cancel]⟩ ?_) ?_
    · rintro s ⟨hs0, hsa⟩; rw [← add_vadd] at hsa
      by_cases hst0 : s + t ≤ 0
      · linarith [le_csSup (s := {w : ℝ | w ≤ 0 ∧ φ (w +ᵥ x) < a'}) ⟨0, fun _ hw ↦ hw.1⟩
          ⟨hst0, hsa⟩]
      · linarith [hgt_0t (s + t) ⟨(not_le.mp hst0).le, by linarith⟩]
    · refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨w, ⟨hw0, hwa⟩, hcw⟩ :=
        (lt_csSup_iff (s := {w : ℝ | w ≤ 0 ∧ φ (w +ᵥ x) < a'}) ⟨0, fun _ hw ↦ hw.1⟩
          ⟨s₀, hs₀0, hs₀a'⟩).mp (by linarith : c + t < σx)
      exact (by linarith : c < w - t).trans_le
        (le_csSup (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ (t +ᵥ x)) < a'}) ⟨0, fun _ hs ↦ hs.1⟩
          ⟨by linarith [ht.1], by rwa [← add_vadd, sub_add_cancel]⟩)
  have hntI : -t ∈ Icc (σx - t) 0 := ⟨by linarith, by linarith [ht.1]⟩
  have hntb : b ≤ φ ((-t) +ᵥ (t +ᵥ x)) := by simp [hφ0_eq_b]
  refine ⟨htxD, hσ_shift, ⟨-t, hntI, hntb⟩, le_antisymm
    (csInf_le (s := {v : ℝ | v ∈ Icc (σx - t) 0 ∧ b ≤ φ (v +ᵥ (t +ᵥ x))})
      ⟨σx - t, fun _ hv ↦ hv.1.1⟩ ⟨hntI, hntb⟩) ?_⟩
  refine le_csInf (s := {v : ℝ | v ∈ Icc (σx - t) 0 ∧ b ≤ φ (v +ᵥ (t +ᵥ x))}) ⟨-t, hntI, hntb⟩ ?_
  rintro v ⟨⟨hv1, hv2⟩, hvb⟩; by_contra hlt_nt; rw [← add_vadd] at hvb
  have hvt_ge0 : 0 ≤ v + t := by
    simpa only [σx, hx0] using csInf_le (s := {u : ℝ | u ∈ Icc σx 0 ∧ b ≤ φ (u +ᵥ x)})
      ⟨σx, fun _ hu ↦ hu.1.1⟩ ⟨⟨by linarith, by linarith⟩, hvb⟩
  linarith

/-- Local measurable cross-section tube lemma for aperiodic finite-measure-preserving `ℝ`-flows:
every `ℝ`-invariant measurable set `A` of positive measure contains a measurable cross-section `S`
and a flow-tube `U = [0, δ) +ᵥ S ⊆ A` of positive measure with a measurable flow-time coordinate
`τ₀ : X → ℝ`. -/
theorem exists_crossSection_tube_of_pos_invariant {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {A : Set X} (hA : MeasurableSet A) (hA_inv : ∀ t : ℝ, (t +ᵥ · : X → X) ⁻¹' A = A)
    (hA_pos : 0 < μ A) :
    ∃ (S U : Set X) (δ : ℝ) (τ₀ : X → ℝ),
      MeasurableSet S ∧ MeasurableSet U ∧ S ⊆ A ∧ U ⊆ A ∧ 0 < δ ∧ 0 < μ U ∧ Measurable τ₀ ∧
      (∀ x ∈ S, ∀ t ∈ Ico 0 δ, t +ᵥ x ∈ U ∧ τ₀ (t +ᵥ x) = t) ∧
      (∀ y ∈ U, τ₀ y ∈ Ico 0 δ ∧ (-τ₀ y) +ᵥ y ∈ S) := by
  obtain ⟨B, a, b, hBm, _, hab, hG_pos⟩ := exists_rat_gap_orbitWindowAvg hA hA_inv hA_pos
  let φ : X → ℝ := orbitWindowAvg B
  have hφ_meas : Measurable φ := orbitWindowAvg_measurable hBm
  have hφ_lip : ∀ x t₁ t₂, |φ (t₁ +ᵥ x) - φ (t₂ +ᵥ x)| ≤ |t₁ - t₂| := orbitWindowAvg_lipschitz hBm
  let a' : ℝ := ((a : ℝ) + (b : ℝ)) / 2
  have ha_lt_a' : (a : ℝ) < a' := by dsimp [a']; linarith
  have ha'_lt_b : a' < (b : ℝ) := by dsimp [a']; linarith
  let δ : ℝ := (b : ℝ) - a'
  have hδ_pos : 0 < δ := sub_pos.mpr ha'_lt_b
  let D : Set X := ⋃ (q : ℚ) (_ : (q : ℝ) ≤ 0), {z | φ ((q : ℝ) +ᵥ z) < a'}
  have hD_meas : MeasurableSet D := MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    (hφ_meas.comp (measurable_const_vadd (q : ℝ))) measurableSet_Iio
  have hD_iff : ∀ z, z ∈ D ↔ ∃ s : ℝ, s ≤ 0 ∧ φ (s +ᵥ z) < a' := fun z ↦ by
    simp only [D, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨q, hq0, hqa⟩ ↦ ⟨(q : ℝ), hq0, hqa⟩, fun ⟨s, hs0, hsa⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_neg
    · exact ⟨0, by simp, by simpa using hsa⟩
    · let η := (a' - φ (s +ᵥ z)) / 2
      have hη : 0 < η := half_pos (sub_pos.mpr hsa)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self s hη)
      refine ⟨q, hq2.le.trans hs0, ?_⟩
      have hlip := (abs_le.mp (hφ_lip z (q : ℝ) s)).2
      have hdist : |(q : ℝ) - s| < η := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]; linarith
      dsimp [η] at hdist; linarith
  let decD : DecidablePred (· ∈ D) := Classical.decPred _
  let σ : X → ℝ := fun z ↦ @ite _ (z ∈ D) (decD z) (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) 0
  have hσ_meas : Measurable σ :=
    measurable_last_nonpos_lt hφ_meas hφ_lip a' hD_meas decD fun z hz ↦ (hD_iff z).mp hz
  have hσ_eq : ∀ z ∈ D, σ z = sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'} := fun z hz ↦ by
    dsimp [σ]; split_ifs; exact rfl
  have hσ_le0 : ∀ z ∈ D, σ z ≤ 0 := fun z hzD ↦ by
    obtain ⟨s₀, hs₀⟩ := (hD_iff z).mp hzD
    rw [hσ_eq z hzD]
    exact csSup_le (s := {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ z) < a'}) ⟨s₀, hs₀⟩ fun _ hs ↦ hs.1
  let E : Set X := D ∩ ⋂ n : ℕ, ⋃ (q : ℚ) (_ : (q : ℝ) ≤ 0),
    (σ ⁻¹' Iic ((q : ℝ) + 1 / ((n : ℝ) + 1))) ∩
      {z | (b : ℝ) - 1 / ((n : ℝ) + 1) < φ ((q : ℝ) +ᵥ z)}
  have hE_meas : MeasurableSet E := hD_meas.inter <| MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      (hσ_meas measurableSet_Iic).inter
        ((hφ_meas.comp (measurable_const_vadd (q : ℝ))) measurableSet_Ioi)
  have hE_iff : ∀ z, z ∈ E ↔ z ∈ D ∧ ∃ v : ℝ, v ∈ Icc (σ z) 0 ∧ (b : ℝ) ≤ φ (v +ᵥ z) := fun z ↦ by
    simp only [E, mem_inter_iff, mem_iInter, mem_iUnion, mem_preimage, mem_Iic, mem_ofPred_eq]
    refine and_congr_right fun hzD ↦ ?_
    rw [first_crossing_ge_le_iff hφ_lip le_rfl (hσ_le0 z hzD)]
    exact forall_congr' fun _ ↦
      ⟨fun ⟨q, hq0, hσq, hφq⟩ ↦ ⟨q, hq0, hσq, hφq⟩, fun ⟨q, hq0, hσq, hφq⟩ ↦ ⟨q, hq0, hσq, hφq⟩⟩
  let decE : DecidablePred (· ∈ E) := Classical.decPred _
  let νCross : X → ℝ :=
    fun z ↦ @ite _ (z ∈ E) (decE z) (sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ (b : ℝ) ≤ φ (v +ᵥ z)}) 0
  have hν_meas : Measurable νCross :=
    measurable_first_crossing_ge hφ_meas hσ_meas hφ_lip (b : ℝ) hE_meas decE
      fun z hz ↦ ((hE_iff z).mp hz).2
  have hν_eq : ∀ z ∈ E, νCross z = sInf {v : ℝ | v ∈ Icc (σ z) 0 ∧ (b : ℝ) ≤ φ (v +ᵥ z)} :=
    fun z hz ↦ by dsimp [νCross]; split_ifs; exact rfl
  let τ₀ : X → ℝ := fun z ↦ -νCross z
  have hτ₀_meas : Measurable τ₀ := hν_meas.neg
  let S : Set X := A ∩ E ∩ (νCross ⁻¹' {0})
  have hS_meas : MeasurableSet S := (hA.inter hE_meas).inter (hν_meas (measurableSet_singleton 0))
  let U : Set X := A ∩ E ∩ (τ₀ ⁻¹' Ico 0 δ)
  have hU_meas : MeasurableSet U := (hA.inter hE_meas).inter (hτ₀_meas measurableSet_Ico)
  have hshift_in : ∀ x ∈ S, ∀ t ∈ Ico 0 δ, t +ᵥ x ∈ U ∧ τ₀ (t +ᵥ x) = t := by
    intro x ⟨⟨hxA, hxE⟩, hxν0⟩ t ht
    obtain ⟨hxD, hxE_ex⟩ := (hE_iff x).mp hxE; rw [hσ_eq x hxD] at hxE_ex
    have hx0 :
        sInf {v : ℝ | v ∈ Icc (sSup {s : ℝ | s ≤ 0 ∧ φ (s +ᵥ x) < a'}) 0 ∧ (b : ℝ) ≤ φ (v +ᵥ x)} =
          0 := by rw [← hσ_eq x hxD, ← hν_eq x hxE]; exact hxν0
    obtain ⟨htxD', hσ_tx, htxE', hν_tx⟩ :=
      crossing_pushforward_eq_neg hφ_lip ha'_lt_b ((hD_iff x).mp hxD) hxE_ex hx0 ht
    have htxD : t +ᵥ x ∈ D := (hD_iff _).mpr htxD'
    have htxE : t +ᵥ x ∈ E := (hE_iff _).mpr ⟨htxD, by rwa [hσ_eq _ htxD, hσ_tx]⟩
    have hτ_tx : τ₀ (t +ᵥ x) = t := by
      dsimp [τ₀]; rw [hν_eq _ htxE, hσ_eq _ htxD, hσ_tx, hν_tx, neg_neg]
    have htxA : t +ᵥ x ∈ A := by have h := hxA; rwa [← hA_inv t, mem_preimage] at h
    exact ⟨⟨⟨htxA, htxE⟩, by simpa [hτ_tx] using ht⟩, hτ_tx⟩
  have hpull_mem_S : ∀ z ∈ A ∩ E, νCross z +ᵥ z ∈ S := by
    rintro z ⟨hzA, hzE⟩; obtain ⟨hzD, hzE_ex⟩ := (hE_iff z).mp hzE; rw [hσ_eq z hzD] at hzE_ex
    obtain ⟨hvzD', hσ_vz, hvzE', hν_vz⟩ :=
      crossing_pullback_eq_zero hφ_lip ((hD_iff z).mp hzD) hzE_ex
    rw [← hσ_eq z hzD, ← hν_eq z hzE] at hvzD' hσ_vz hvzE' hν_vz
    have hvzD : νCross z +ᵥ z ∈ D := (hD_iff _).mpr hvzD'
    have hvzE : νCross z +ᵥ z ∈ E := (hE_iff _).mpr ⟨hvzD, by rwa [hσ_eq _ hvzD, hσ_vz]⟩
    have hvzA : νCross z +ᵥ z ∈ A := by have h := hzA; rwa [← hA_inv (νCross z), mem_preimage] at h
    exact ⟨⟨hvzA, hvzE⟩, by
      rw [mem_preimage, mem_singleton_iff, hν_eq _ hvzE, hσ_eq _ hvzD, hσ_vz, hν_vz]⟩
  have hshift_out : ∀ y ∈ U, τ₀ y ∈ Ico 0 δ ∧ (-τ₀ y) +ᵥ y ∈ S := fun y ⟨hyAE, hyτ⟩ ↦
    ⟨hyτ, by simpa [τ₀] using hpull_mem_S y hyAE⟩
  have hU_pos : 0 < μ U := by
    let G := {x ∈ A | (∃ q₁ : ℚ, (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ φ ((q₁ : ℝ) +ᵥ x) < a) ∧
      (∃ q₂ : ℚ, (q₂ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (b : ℝ) < φ ((q₂ : ℝ) +ᵥ x))}
    have hG_eq : G = A ∩ ((⋃ (q₁ : ℚ) (_ : (q₁ : ℝ) ∈ Icc (0 : ℝ) 1),
        (fun x ↦ φ ((q₁ : ℝ) +ᵥ x)) ⁻¹' Iio (a : ℝ)) ∩
      (⋃ (q₂ : ℚ) (_ : (q₂ : ℝ) ∈ Icc (0 : ℝ) 1),
        (fun x ↦ φ ((q₂ : ℝ) +ᵥ x)) ⁻¹' Ioi (b : ℝ))) := by
      ext x
      simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, mem_Iio, mem_Ioi]
      exact ⟨fun ⟨hxA, ⟨q₁, hq₁I, hq₁⟩, ⟨q₂, hq₂I, hq₂⟩⟩ ↦
          ⟨hxA, ⟨q₁, hq₁I, hq₁⟩, ⟨q₂, hq₂I, hq₂⟩⟩,
        fun ⟨hxA, ⟨q₁, hq₁I, hq₁⟩, ⟨q₂, hq₂I, hq₂⟩⟩ ↦
          ⟨hxA, ⟨q₁, hq₁I, hq₁⟩, ⟨q₂, hq₂I, hq₂⟩⟩⟩
    have hG_meas : MeasurableSet G := hG_eq ▸ hA.inter
      ((MeasurableSet.iUnion fun q₁ : ℚ ↦ MeasurableSet.iUnion fun _ ↦
        (hφ_meas.comp (measurable_const_vadd (q₁ : ℝ))) measurableSet_Iio).inter
      (MeasurableSet.iUnion fun q₂ : ℚ ↦ MeasurableSet.iUnion fun _ ↦
        (hφ_meas.comp (measurable_const_vadd (q₂ : ℝ))) measurableSet_Ioi))
    have hiter : ∀ m : ℕ, ∀ x : X, ((1 : ℝ) +ᵥ · : X → X)^[m] x = (m : ℝ) +ᵥ x := fun m x ↦ by
      induction m with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih, ← add_vadd, Nat.cast_succ, add_comm (k : ℝ) 1]
    have hrec_sub : {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤} ⊆
        ⋃ r : ℚ, ((r : ℝ) +ᵥ · : X → X) ⁻¹' U := by
      rintro x ⟨⟨hxA, ⟨q₁, hq₁I, hq₁a⟩, _⟩, hret⟩
      obtain ⟨n, hn1, hnxG⟩ := firstReturnTime_ne_top_iff.mp hret
      rw [hiter n x] at hnxG; obtain ⟨_, _, ⟨q₂, hq₂I, hq₂b⟩⟩ := hnxG
      let t_low : ℝ := q₁; let t_high : ℝ := (n : ℝ) + q₂
      have hφ_high : (b : ℝ) < φ (t_high +ᵥ x) := by
        rwa [show t_high +ᵥ x = (q₂ : ℝ) +ᵥ ((n : ℝ) +ᵥ x) by
          dsimp [t_high]; rw [add_comm (n : ℝ), add_vadd]]
      have ht_lt : t_low < t_high := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        refine lt_of_le_of_ne (by linarith [hq₁I.2, hq₂I.1]) fun heq ↦ ?_
        have hφ_eq : φ (t_low +ᵥ x) = φ (t_high +ᵥ x) := by rw [heq]
        linarith [hq₁a, hφ_high, hab]
      let z := t_high +ᵥ x
      have hzA : z ∈ A := by have h := hxA; rwa [← hA_inv t_high, mem_preimage] at h
      have hzD : z ∈ D := (hD_iff z).mpr ⟨t_low - t_high, by linarith, by
        dsimp [z]; rw [← add_vadd, sub_add_cancel]; exact hq₁a.trans ha_lt_a'⟩
      have hzE : z ∈ E := (hE_iff z).mpr
        ⟨hzD, 0, ⟨hσ_le0 z hzD, le_rfl⟩, by simpa [z] using hφ_high.le⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (νCross z + t_high) hδ_pos)
      refine mem_iUnion.mpr ⟨r, ?_⟩
      have hrU :=
        (hshift_in _ (hpull_mem_S z ⟨hzA, hzE⟩) ((r : ℝ) - (νCross z + t_high))
          ⟨by linarith, by linarith⟩).1
      rwa [show ((r : ℝ) - (νCross z + t_high)) +ᵥ (νCross z +ᵥ z) = (r : ℝ) +ᵥ x by
        dsimp [z]; rw [← add_vadd, ← add_vadd]; congr 1; ring] at hrU
    have hrec_ae :=
      (measurePreserving_vadd (1 : ℝ) μ).ae_firstReturnTime_ne_top hG_meas.nullMeasurableSet
    have hG_diff_null : μ (G \ {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hrec_ae] with x hx hmem using hmem.2 ⟨hmem.1, hx hmem.1⟩
    have hG_rec_pos : 0 < μ {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤} := by
      have hle : μ G ≤ μ {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤} +
          μ (G \ {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤}) := by
        simpa [inter_eq_right.mpr (sep_subset _ _)] using
          measure_le_inter_add_sdiff μ G {x ∈ G | firstReturnTime ((1 : ℝ) +ᵥ ·) G x ≠ ⊤}
      rw [hG_diff_null, add_zero] at hle; exact hG_pos.trans_le hle
    by_contra hU0
    exact hG_rec_pos.ne' (measure_mono_null hrec_sub <| measure_iUnion_null fun r ↦ by
      rw [(measurePreserving_vadd (r : ℝ) μ).measure_preimage hU_meas.nullMeasurableSet,
        nonpos_iff_eq_zero.mp (not_lt.mp hU0)])
  exact ⟨S, U, δ, τ₀, hS_meas, hU_meas, fun _ hz ↦ hz.1.1, fun _ hz ↦ hz.1.1,
    hδ_pos, hU_pos, hτ₀_meas, hshift_in, hshift_out⟩

end AntiCollisionCrossSection

end MeasureTheory
