module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# D-Sequences, D'-Sequences, Local Negligibility, and Maximal Operators on Groups

This module provides the foundational definitions and basic algebraic/order API for
Hewitt–Ross D-sequences and D'-sequences on topological groups, locally null sets,
and the associated Hardy–Littlewood maximal operators for measures and functions.

## Main declarations

- `MeasureTheory.IsDSequence`: antitone sequence `{U_k}` of `μ`-measurable sets of positive
  finite measure satisfying the structural doubling condition `μ (U_k * U_k⁻¹) ≤ C * μ (U_k)`.
- `MeasureTheory.IsBorelDSequence`: a D-sequence whose members are Borel measurable.
- `MeasureTheory.IsOpenDSequence`: a D-sequence whose members are open.
- `MeasureTheory.IsDPrimeSequence`: a Borel D-sequence shrinking into every neighborhood of `1`.
- `MeasureTheory.IsSymmetricSeq`: symmetry predicate `(U_k)⁻¹ = U_k` for all `k`.
- `MeasureTheory.IsLocallyNull`: Bourbaki local `μ`-negligibility predicate, together with its
  characterization via compact subsets on locally compact spaces (`isLocallyNull_iff_isCompact`).
- `MeasureTheory.dSeqSupMaximalMeasure`, `MeasureTheory.dSeqTailMaximalMeasure`,
  `MeasureTheory.dSeqMaximalMeasure`: supremum, tail-supremum, and `limsup` maximal functions
  of a measure `ν` along a sequence `{U_k}`.
- `MeasureTheory.dSeqSupMaximal`, `MeasureTheory.dSeqTailMaximal`,
  `MeasureTheory.dSeqMaximal`: supremum, tail-supremum, and `limsup` Hardy–Littlewood maximal
  functions of a function `f` along `{U_k}`.
- Structural operations: shifting (`shift`), monotone subsequences (`subseq`), monotonicity in the
  doubling constant (`mono_const`), products (`prod`), and lower bound `1 ≤ C` for right-invariant
  measures (`one_le_const`).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### D-sequences, Borel/open D-sequences, and D'-sequences -/

section DSequenceDefs

variable {G : Type*} [AddGroup G] [MeasurableSpace G]

/-- An **additive D-sequence** (Hewitt–Ross) in an additive group `G` with respect to a measure
`μ` and structural constant `C : ℝ≥0` is a decreasing sequence `U : ℕ → Set G` of
`μ`-measurable sets of positive finite measure satisfying `μ (U k + (-U k)) ≤ C * μ (U k)`
for all `k`. -/
structure IsAddDSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop where
  /-- The sets form a decreasing chain `U 0 ⊇ U 1 ⊇ ⋯`. -/
  antitone : Antitone U
  /-- Each set in the sequence is null-measurable with respect to `μ`. -/
  nullMeasurableSet : ∀ k, NullMeasurableSet (U k) μ
  /-- Each set has strictly positive measure. -/
  measure_pos : ∀ k, 0 < μ (U k)
  /-- Each set has finite measure. -/
  measure_ne_top : ∀ k, μ (U k) ≠ ⊤
  /-- Structural doubling bound on the difference sets `U k + (-U k)`. -/
  measure_add_neg_le : ∀ k, μ (U k + (-U k)) ≤ (C : ℝ≥0∞) * μ (U k)

/-- A **Borel additive D-sequence** is an additive D-sequence whose members are measurable (Borel
when `[BorelSpace G]`). -/
structure IsAddBorelDSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop
    extends IsAddDSequence μ U C where
  /-- Each set in the sequence is measurable. -/
  measurableSet : ∀ k, MeasurableSet (U k)

section AddTopological

variable [TopologicalSpace G]

/-- An **open additive D-sequence** is a Borel additive D-sequence whose members are open sets. -/
structure IsAddOpenDSequence [OpensMeasurableSpace G] (μ : Measure G) (U : ℕ → Set G)
    (C : ℝ≥0) : Prop extends IsAddBorelDSequence μ U C where
  /-- Each set in the sequence is open. -/
  isOpen : ∀ k, IsOpen (U k)

/-- An **additive D'-sequence** (Hewitt–Ross) is a Borel additive D-sequence that eventually lies
inside every neighborhood of `0 : G`. -/
structure IsAddDPrimeSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop
    extends IsAddBorelDSequence μ U C where
  /-- Every neighborhood of `0` contains `U k` for some (hence all sufficiently large) `k`. -/
  exists_subset_nhds : ∀ V ∈ 𝓝 (0 : G), ∃ k, U k ⊆ V

end AddTopological

end DSequenceDefs

section MulDSequenceDefs

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- A **D-sequence** (Hewitt–Ross) in a group `G` with respect to a measure `μ` and structural
constant `C : ℝ≥0` is a decreasing sequence `U : ℕ → Set G` of `μ`-measurable sets of positive
finite measure satisfying the doubling condition `μ (U k * (U k)⁻¹) ≤ C * μ (U k)` for all `k`. -/
@[to_additive existing IsAddDSequence]
structure IsDSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop where
  /-- The sets form a decreasing chain `U 0 ⊇ U 1 ⊇ ⋯`. -/
  antitone : Antitone U
  /-- Each set in the sequence is null-measurable with respect to `μ`. -/
  nullMeasurableSet : ∀ k, NullMeasurableSet (U k) μ
  /-- Each set has strictly positive measure. -/
  measure_pos : ∀ k, 0 < μ (U k)
  /-- Each set has finite measure. -/
  measure_ne_top : ∀ k, μ (U k) ≠ ⊤
  /-- Structural doubling bound on the difference sets `U k * (U k)⁻¹`. -/
  measure_mul_inv_le : ∀ k, μ (U k * (U k)⁻¹) ≤ (C : ℝ≥0∞) * μ (U k)

/-- A **Borel D-sequence** is a D-sequence whose members are measurable (Borel when
`[BorelSpace G]`). -/
@[to_additive existing IsAddBorelDSequence]
structure IsBorelDSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop
    extends IsDSequence μ U C where
  /-- Each set in the sequence is measurable. -/
  measurableSet : ∀ k, MeasurableSet (U k)

/-- Constructor for `IsBorelDSequence` that derives `nullMeasurableSet` from `measurableSet`. -/
@[to_additive
/-- Constructor for `IsAddBorelDSequence` deriving `nullMeasurableSet` from
`measurableSet`. -/]
theorem IsBorelDSequence.mk' {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hant : Antitone U) (hmeas : ∀ k, MeasurableSet (U k))
    (hpos : ∀ k, 0 < μ (U k)) (hfin : ∀ k, μ (U k) ≠ ⊤)
    (hdoub : ∀ k, μ (U k * (U k)⁻¹) ≤ (C : ℝ≥0∞) * μ (U k)) :
    IsBorelDSequence μ U C where
  antitone := hant
  nullMeasurableSet k := (hmeas k).nullMeasurableSet
  measure_pos := hpos
  measure_ne_top := hfin
  measure_mul_inv_le := hdoub
  measurableSet := hmeas

section Topological

variable [TopologicalSpace G]

/-- An **open D-sequence** is a Borel D-sequence whose members are open sets. -/
@[to_additive existing IsAddOpenDSequence]
structure IsOpenDSequence [OpensMeasurableSpace G] (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) :
    Prop extends IsBorelDSequence μ U C where
  /-- Each set in the sequence is open. -/
  isOpen : ∀ k, IsOpen (U k)

/-- Constructor for `IsOpenDSequence` deriving Borel measurability from openness. -/
@[to_additive
/-- Constructor for `IsAddOpenDSequence` deriving Borel measurability from openness. -/]
theorem IsOpenDSequence.mk' [OpensMeasurableSpace G] {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hant : Antitone U) (hopen : ∀ k, IsOpen (U k))
    (hpos : ∀ k, 0 < μ (U k)) (hfin : ∀ k, μ (U k) ≠ ⊤)
    (hdoub : ∀ k, μ (U k * (U k)⁻¹) ≤ (C : ℝ≥0∞) * μ (U k)) :
    IsOpenDSequence μ U C where
  toIsBorelDSequence := IsBorelDSequence.mk' hant (fun k ↦ (hopen k).measurableSet) hpos hfin hdoub
  isOpen := hopen

/-- A **D'-sequence** (Hewitt–Ross) is a Borel D-sequence that eventually lies inside every
neighborhood of the identity element `1 : G`. -/
@[to_additive existing IsAddDPrimeSequence]
structure IsDPrimeSequence (μ : Measure G) (U : ℕ → Set G) (C : ℝ≥0) : Prop
    extends IsBorelDSequence μ U C where
  /-- Every neighborhood of `1` contains `U k` for some (hence all sufficiently large) `k`. -/
  exists_subset_nhds : ∀ V ∈ 𝓝 (1 : G), ∃ k, U k ⊆ V

/-- Constructor for `IsDPrimeSequence` deriving `nullMeasurableSet` from `measurableSet`. -/
@[to_additive
/-- Constructor for `IsAddDPrimeSequence` deriving `nullMeasurableSet` from
`measurableSet`. -/]
theorem IsDPrimeSequence.mk' {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hant : Antitone U) (hmeas : ∀ k, MeasurableSet (U k))
    (hpos : ∀ k, 0 < μ (U k)) (hfin : ∀ k, μ (U k) ≠ ⊤)
    (hdoub : ∀ k, μ (U k * (U k)⁻¹) ≤ (C : ℝ≥0∞) * μ (U k))
    (hshrink : ∀ V ∈ 𝓝 (1 : G), ∃ k, U k ⊆ V) :
    IsDPrimeSequence μ U C where
  toIsBorelDSequence := IsBorelDSequence.mk' hant hmeas hpos hfin hdoub
  exists_subset_nhds := hshrink

/-- A D'-sequence eventually enters every neighborhood of `1`. -/
@[to_additive
/-- An additive D'-sequence eventually enters every neighborhood of `0`. -/]
theorem IsDPrimeSequence.eventually_subset {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDPrimeSequence μ U C) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ k in atTop, U k ⊆ V := by
  obtain ⟨k₀, hk₀⟩ := hU.exists_subset_nhds V hV
  exact eventually_atTop.2 ⟨k₀, fun k hk ↦ (hU.antitone hk).trans hk₀⟩

/-- A D'-sequence tends to `(𝓝 1).smallSets` along `atTop`. -/
@[to_additive
/-- An additive D'-sequence tends to `(𝓝 0).smallSets` along `atTop`. -/]
theorem IsDPrimeSequence.tendsto_smallSets {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDPrimeSequence μ U C) :
    Tendsto U atTop (𝓝 (1 : G)).smallSets := by
  rw [tendsto_smallSets_iff]
  intro V hV
  exact hU.eventually_subset hV

end Topological

end MulDSequenceDefs

section SymmetricSeq

variable {G : Type*} [Group G]

/-- Symmetry predicate for a sequence of subsets of a group: `(U k)⁻¹ = U k` for every `k`. -/
@[to_additive IsAddSymmetricSeq
/-- Symmetry predicate for a sequence of subsets of an additive group: `-U k = U k` for every
`k`. -/]
def IsSymmetricSeq (U : ℕ → Set G) : Prop :=
  ∀ k, (U k)⁻¹ = U k

@[to_additive (attr := simp) isAddSymmetricSeq_iff]
theorem isSymmetricSeq_iff {U : ℕ → Set G} :
    IsSymmetricSeq U ↔ ∀ k, (U k)⁻¹ = U k := Iff.rfl

@[to_additive]
theorem IsSymmetricSeq.inv_eq {U : ℕ → Set G} (h : IsSymmetricSeq U) (k : ℕ) :
    (U k)⁻¹ = U k := h k

@[to_additive]
theorem IsSymmetricSeq.shift {U : ℕ → Set G} (h : IsSymmetricSeq U) (m : ℕ) :
    IsSymmetricSeq (fun k ↦ U (k + m)) :=
  fun k ↦ h (k + m)

@[to_additive]
theorem IsSymmetricSeq.subseq {U : ℕ → Set G} (h : IsSymmetricSeq U) (φ : ℕ → ℕ) :
    IsSymmetricSeq (U ∘ φ) :=
  fun k ↦ h (φ k)

/-- The coordinatewise product of symmetric sequences is symmetric. -/
@[to_additive IsAddSymmetricSeq.prod
/-- The coordinatewise product of symmetric sequences in additive groups is symmetric. -/]
theorem IsSymmetricSeq.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (h₁ : IsSymmetricSeq U₁) (h₂ : IsSymmetricSeq U₂) :
    IsSymmetricSeq (fun k ↦ U₁ k ×ˢ U₂ k) := by
  intro k
  ext ⟨a, b⟩
  simp only [Set.mem_inv, Prod.inv_mk, Set.mem_prod]
  have ha : a⁻¹ ∈ U₁ k ↔ a ∈ U₁ k := by
    rw [← Set.mem_inv, h₁ k]
  have hb : b⁻¹ ∈ U₂ k ↔ b ∈ U₂ k := by
    rw [← Set.mem_inv, h₂ k]
  exact and_congr ha hb

end SymmetricSeq

/-! ### Basic properties and permanence of D-sequences -/

section DSequenceAPI

variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}

/-- Every member of a D-sequence has nonzero measure. -/
@[to_additive]
theorem IsDSequence.measure_ne_zero (hU : IsDSequence μ U C) (k : ℕ) : μ (U k) ≠ 0 :=
  (hU.measure_pos k).ne'

/-- Every member of a D-sequence has strictly finite measure. -/
@[to_additive]
theorem IsDSequence.measure_lt_top (hU : IsDSequence μ U C) (k : ℕ) : μ (U k) < ⊤ :=
  (hU.measure_ne_top k).lt_top

/-- Adjacent step monotonicity `U (k + 1) ⊆ U k` of a D-sequence. -/
@[to_additive]
theorem IsDSequence.succ_subset (hU : IsDSequence μ U C) (k : ℕ) : U (k + 1) ⊆ U k :=
  hU.antitone (Nat.le_succ k)

/-- Every member of a D-sequence is nonempty. -/
@[to_additive]
theorem IsDSequence.nonempty (hU : IsDSequence μ U C) (k : ℕ) : (U k).Nonempty :=
  nonempty_of_measure_ne_zero (hU.measure_ne_zero k)

/-- Every member `U k` is contained in `U 0`. -/
@[to_additive]
theorem IsDSequence.subset_zero (hU : IsDSequence μ U C) (k : ℕ) : U k ⊆ U 0 :=
  hU.antitone (Nat.zero_le k)

/-- Monotonicity of `IsDSequence` in the doubling constant `C`. -/
@[to_additive]
theorem IsDSequence.mono_const (hU : IsDSequence μ U C) {C' : ℝ≥0} (hC : C ≤ C') :
    IsDSequence μ U C' where
  antitone := hU.antitone
  nullMeasurableSet := hU.nullMeasurableSet
  measure_pos := hU.measure_pos
  measure_ne_top := hU.measure_ne_top
  measure_mul_inv_le k := (hU.measure_mul_inv_le k).trans (by gcongr)

/-- Increasing the constant strictly yields a strict doubling inequality at every index `k`. -/
@[to_additive]
theorem IsDSequence.measure_mul_inv_lt_of_lt (hU : IsDSequence μ U C) {C' : ℝ≥0} (hC : C < C')
    (k : ℕ) : μ (U k * (U k)⁻¹) < (C' : ℝ≥0∞) * μ (U k) := by
  refine (hU.measure_mul_inv_le k).trans_lt ?_
  rw [mul_comm (C : ℝ≥0∞), mul_comm (C' : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (hU.measure_ne_zero k) (hU.measure_ne_top k)
    (ENNReal.coe_lt_coe.2 hC)

/-- Shifting a D-sequence by `m` preserves the D-sequence property and doubling constant. -/
@[to_additive]
theorem IsDSequence.shift (hU : IsDSequence μ U C) (m : ℕ) :
    IsDSequence μ (fun k ↦ U (k + m)) C where
  antitone _ _ h := hU.antitone (Nat.add_le_add_right h m)
  nullMeasurableSet k := hU.nullMeasurableSet (k + m)
  measure_pos k := hU.measure_pos (k + m)
  measure_ne_top k := hU.measure_ne_top (k + m)
  measure_mul_inv_le k := hU.measure_mul_inv_le (k + m)

/-- A monotone subsequence of a D-sequence is again a D-sequence with the same constant. -/
@[to_additive]
theorem IsDSequence.subseq (hU : IsDSequence μ U C) {φ : ℕ → ℕ} (hφ : Monotone φ) :
    IsDSequence μ (U ∘ φ) C where
  antitone _ _ h := hU.antitone (hφ h)
  nullMeasurableSet k := hU.nullMeasurableSet (φ k)
  measure_pos k := hU.measure_pos (φ k)
  measure_ne_top k := hU.measure_ne_top (φ k)
  measure_mul_inv_le k := hU.measure_mul_inv_le (φ k)

/-- Scaling a measure by a nonzero nonnegative scalar preserves `IsDSequence`. -/
@[to_additive isAddDSequence_smul_iff]
theorem isDSequence_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    IsDSequence (c • μ) U C ↔ IsDSequence μ U C := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  constructor
  · intro hU
    refine ⟨hU.antitone,
      fun k ↦ (nullMeasurableSet_smul_measure_iff hc0).mp (hU.nullMeasurableSet k),
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hU.measure_pos k
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, pos_iff_ne_zero,
        mul_ne_zero_iff] at hk
      exact pos_iff_ne_zero.mpr hk.2
    · have hk := hU.measure_lt_top k
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_lt_top_iff] at hk
      rcases hk with ⟨_, h⟩ | h | h
      · exact h.ne
      · exact absurd h hc0
      · simp [h]
    · have hk := hU.measure_mul_inv_le k
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at hk
      rw [mul_left_comm (C : ℝ≥0∞) (c : ℝ≥0∞) (μ (U k))] at hk
      exact (ENNReal.mul_le_mul_iff_right hc0 hctop).mp hk
  · intro hU
    refine ⟨hU.antitone,
      fun k ↦ (nullMeasurableSet_smul_measure_iff hc0).mpr (hU.nullMeasurableSet k),
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_pos hc0 (hU.measure_ne_zero k)
    · simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_ne_top hctop (hU.measure_ne_top k)
    · simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [mul_left_comm (C : ℝ≥0∞) (c : ℝ≥0∞) (μ (U k))]
      exact (ENNReal.mul_le_mul_iff_right hc0 hctop).mpr (hU.measure_mul_inv_le k)

/-- For a right-invariant measure (in particular any Haar measure on an abelian or unimodular
group), the doubling constant of any D-sequence satisfies `1 ≤ C`. -/
@[to_additive IsAddDSequence.one_le_const]
theorem IsDSequence.one_le_const [MeasurableMul G] [μ.IsMulRightInvariant]
    (hU : IsDSequence μ U C) : (1 : ℝ≥0) ≤ C := by
  obtain ⟨u₀, hu₀⟩ := hU.nonempty 0
  have himg : (fun x ↦ x * u₀⁻¹) '' U 0 = (· * u₀) ⁻¹' U 0 := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨x * u₀, hx, by simp⟩
  have hsub : (· * u₀) ⁻¹' U 0 ⊆ U 0 * (U 0)⁻¹ := by
    rw [← himg]
    rintro _ ⟨a, ha, rfl⟩
    exact Set.mul_mem_mul ha (Set.inv_mem_inv.2 hu₀)
  have hle : μ (U 0) ≤ (C : ℝ≥0∞) * μ (U 0) := by
    calc
      μ (U 0) = μ ((· * u₀) ⁻¹' U 0) := (measure_preimage_mul_right μ u₀ (U 0)).symm
      _ ≤ μ (U 0 * (U 0)⁻¹) := measure_mono hsub
      _ ≤ (C : ℝ≥0∞) * μ (U 0) := hU.measure_mul_inv_le 0
  by_contra hlt
  push Not at hlt
  have hstrict : (C : ℝ≥0∞) * μ (U 0) < (1 : ℝ≥0∞) * μ (U 0) := by
    rw [mul_comm (C : ℝ≥0∞), mul_comm (1 : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_right (hU.measure_ne_zero 0) (hU.measure_ne_top 0)
      (by exact_mod_cast hlt)
  rw [one_mul] at hstrict
  exact not_lt_of_ge hle hstrict

/-- For a right-invariant measure, the doubling constant of any D-sequence is strictly positive. -/
@[to_additive]
theorem IsDSequence.const_pos [MeasurableMul G] [μ.IsMulRightInvariant]
    (hU : IsDSequence μ U C) : (0 : ℝ≥0) < C :=
  zero_lt_one.trans_le hU.one_le_const

/-- Monotonicity of `IsBorelDSequence` in the doubling constant. -/
@[to_additive]
theorem IsBorelDSequence.mono_const (hU : IsBorelDSequence μ U C) {C' : ℝ≥0} (hC : C ≤ C') :
    IsBorelDSequence μ U C' where
  toIsDSequence := hU.toIsDSequence.mono_const hC
  measurableSet := hU.measurableSet

/-- Shifting a Borel D-sequence preserves `IsBorelDSequence`. -/
@[to_additive]
theorem IsBorelDSequence.shift (hU : IsBorelDSequence μ U C) (m : ℕ) :
    IsBorelDSequence μ (fun k ↦ U (k + m)) C where
  toIsDSequence := hU.toIsDSequence.shift m
  measurableSet k := hU.measurableSet (k + m)

/-- A monotone subsequence of a Borel D-sequence is a Borel D-sequence. -/
@[to_additive]
theorem IsBorelDSequence.subseq (hU : IsBorelDSequence μ U C) {φ : ℕ → ℕ} (hφ : Monotone φ) :
    IsBorelDSequence μ (U ∘ φ) C where
  toIsDSequence := hU.toIsDSequence.subseq hφ
  measurableSet k := hU.measurableSet (φ k)

/-- Shifting an open D-sequence preserves `IsOpenDSequence`. -/
@[to_additive]
theorem IsOpenDSequence.shift [TopologicalSpace G] [OpensMeasurableSpace G]
    (hU : IsOpenDSequence μ U C) (m : ℕ) :
    IsOpenDSequence μ (fun k ↦ U (k + m)) C where
  toIsBorelDSequence := hU.toIsBorelDSequence.shift m
  isOpen k := hU.isOpen (k + m)

/-- Monotonicity of `IsDPrimeSequence` in the doubling constant. -/
@[to_additive]
theorem IsDPrimeSequence.mono_const [TopologicalSpace G]
    (hU : IsDPrimeSequence μ U C) {C' : ℝ≥0} (hC : C ≤ C') :
    IsDPrimeSequence μ U C' where
  toIsBorelDSequence := hU.toIsBorelDSequence.mono_const hC
  exists_subset_nhds := hU.exists_subset_nhds

/-- Shifting a D'-sequence preserves `IsDPrimeSequence`. -/
@[to_additive]
theorem IsDPrimeSequence.shift [TopologicalSpace G]
    (hU : IsDPrimeSequence μ U C) (m : ℕ) :
    IsDPrimeSequence μ (fun k ↦ U (k + m)) C where
  toIsBorelDSequence := hU.toIsBorelDSequence.shift m
  exists_subset_nhds V hV := by
    obtain ⟨k, hk⟩ := hU.exists_subset_nhds V hV
    exact ⟨k, (hU.antitone (Nat.le_add_right k m)).trans hk⟩

/-- Any monotone unbounded subsequence of a D'-sequence is again a D'-sequence. -/
@[to_additive]
theorem IsDPrimeSequence.subseq [TopologicalSpace G]
    (hU : IsDPrimeSequence μ U C) {φ : ℕ → ℕ} (hφ : Monotone φ)
    (hφ_top : Tendsto φ atTop atTop) :
    IsDPrimeSequence μ (U ∘ φ) C where
  toIsBorelDSequence := hU.toIsBorelDSequence.subseq hφ
  exists_subset_nhds V hV := by
    obtain ⟨k₀, hk₀⟩ := hU.exists_subset_nhds V hV
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 hφ_top k₀).exists
    exact ⟨n, (hU.antitone hn).trans hk₀⟩

end DSequenceAPI

/-! ### Products of D-sequences and D'-sequences -/

section ProductDSequence

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

@[to_additive prod_add_neg_eq]
private lemma prod_mul_inv_eq (s : Set G₁) (t : Set G₂) :
    (s ×ˢ t) * (s ×ˢ t)⁻¹ = (s * s⁻¹) ×ˢ (t * t⁻¹) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, ⟨a₂, b₂⟩, h2, hmul⟩
    have ha₂ : a₂⁻¹ ∈ s := h2.1
    have hb₂ : b₂⁻¹ ∈ t := h2.2
    have hmul' : a₁ * a₂ = a ∧ b₁ * b₂ = b := Prod.mk.inj hmul
    refine ⟨⟨a₁, ha₁, a₂, ?_, hmul'.1⟩, ⟨b₁, hb₁, b₂, ?_, hmul'.2⟩⟩
    · simpa [Set.mem_inv] using ha₂
    · simpa [Set.mem_inv] using hb₂
  · rintro ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
    refine ⟨(a₁, b₁), ⟨ha₁, hb₁⟩, (a₂, b₂), ?_, rfl⟩
    exact ⟨by simpa [Set.mem_inv] using ha₂, by simpa [Set.mem_inv] using hb₂⟩

section MeasurableProd

variable [MeasurableSpace G₁] [MeasurableSpace G₂]

/-- The coordinatewise product of two D-sequences is a D-sequence for the product measure,
with doubling constant `C₁ * C₂`. -/
@[to_additive IsAddDSequence.prod
/-- The coordinatewise product of two additive D-sequences is an additive D-sequence for the
product measure, with doubling constant `C₁ * C₂`. -/]
theorem IsDSequence.prod {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂} {C₁ C₂ : ℝ≥0}
    (h₁ : IsDSequence μ₁ U₁ C₁) (h₂ : IsDSequence μ₂ U₂ C₂) :
    IsDSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) (C₁ * C₂) where
  antitone _ _ h := Set.prod_mono (h₁.antitone h) (h₂.antitone h)
  nullMeasurableSet k := (h₁.nullMeasurableSet k).prod (h₂.nullMeasurableSet k)
  measure_pos k := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (h₁.measure_ne_zero k) (h₂.measure_ne_zero k)
  measure_ne_top k := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (h₁.measure_ne_top k) (h₂.measure_ne_top k)
  measure_mul_inv_le k := by
    rw [prod_mul_inv_eq, Measure.prod_prod, Measure.prod_prod, ENNReal.coe_mul]
    calc
      μ₁ (U₁ k * (U₁ k)⁻¹) * μ₂ (U₂ k * (U₂ k)⁻¹)
          ≤ ((C₁ : ℝ≥0∞) * μ₁ (U₁ k)) * ((C₂ : ℝ≥0∞) * μ₂ (U₂ k)) :=
            mul_le_mul' (h₁.measure_mul_inv_le k) (h₂.measure_mul_inv_le k)
      _ = (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * (μ₁ (U₁ k) * μ₂ (U₂ k)) := by ring

/-- The coordinatewise product of two Borel D-sequences is a Borel D-sequence. -/
@[to_additive IsAddBorelDSequence.prod
/-- The coordinatewise product of two Borel additive D-sequences is a Borel additive
D-sequence. -/]
theorem IsBorelDSequence.prod {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂} {C₁ C₂ : ℝ≥0}
    (h₁ : IsBorelDSequence μ₁ U₁ C₁) (h₂ : IsBorelDSequence μ₂ U₂ C₂) :
    IsBorelDSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) (C₁ * C₂) where
  toIsDSequence := h₁.toIsDSequence.prod h₂.toIsDSequence
  measurableSet k := (h₁.measurableSet k).prod (h₂.measurableSet k)

/-- The coordinatewise product of two open D-sequences is an open D-sequence. -/
@[to_additive IsAddOpenDSequence.prod
/-- The coordinatewise product of two open additive D-sequences is an open additive
D-sequence. -/]
theorem IsOpenDSequence.prod [TopologicalSpace G₁] [TopologicalSpace G₂]
    [OpensMeasurableSpace G₁] [OpensMeasurableSpace G₂] [OpensMeasurableSpace (G₁ × G₂)]
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂} {C₁ C₂ : ℝ≥0}
    (h₁ : IsOpenDSequence μ₁ U₁ C₁) (h₂ : IsOpenDSequence μ₂ U₂ C₂) :
    IsOpenDSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) (C₁ * C₂) where
  toIsBorelDSequence := h₁.toIsBorelDSequence.prod h₂.toIsBorelDSequence
  isOpen k := (h₁.isOpen k).prod (h₂.isOpen k)

/-- The coordinatewise product of two D'-sequences is a D'-sequence. -/
@[to_additive IsAddDPrimeSequence.prod
/-- The coordinatewise product of two additive D'-sequences is an additive D'-sequence. -/]
theorem IsDPrimeSequence.prod [TopologicalSpace G₁] [TopologicalSpace G₂]
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂} {C₁ C₂ : ℝ≥0}
    (h₁ : IsDPrimeSequence μ₁ U₁ C₁) (h₂ : IsDPrimeSequence μ₂ U₂ C₂) :
    IsDPrimeSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) (C₁ * C₂) where
  toIsBorelDSequence := h₁.toIsBorelDSequence.prod h₂.toIsBorelDSequence
  exists_subset_nhds V hV := by
    have hV' : V ∈ 𝓝 ((1 : G₁), (1 : G₂)) := hV
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hV'
    obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hV'
    obtain ⟨k₁, hk₁⟩ := h₁.exists_subset_nhds V₁ hV₁
    obtain ⟨k₂, hk₂⟩ := h₂.exists_subset_nhds V₂ hV₂
    refine ⟨max k₁ k₂, (Set.prod_mono ((h₁.antitone (le_max_left _ _)).trans hk₁)
      ((h₂.antitone (le_max_right _ _)).trans hk₂)).trans hsub⟩

end MeasurableProd

end ProductDSequence

/-! ### Locally negligible sets -/

section LocallyNull

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A subset `A` of a topological measure space `(X, μ)` is **locally `μ`-negligible** if every
point of `X` has a neighborhood `U` with `μ (A ∩ U) = 0`. -/
def IsLocallyNull (μ : Measure X) (A : Set X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, μ (A ∩ U) = 0

theorem isLocallyNull_def (μ : Measure X) (A : Set X) :
    IsLocallyNull μ A ↔ ∀ x : X, ∃ U ∈ 𝓝 x, μ (A ∩ U) = 0 := Iff.rfl

@[simp]
theorem isLocallyNull_empty (μ : Measure X) : IsLocallyNull μ ∅ :=
  fun _ ↦ ⟨Set.univ, Filter.univ_mem, by simp⟩

/-- Every `μ`-null set is locally `μ`-negligible. -/
theorem IsLocallyNull.of_measure_zero {μ : Measure X} {A : Set X} (hA : μ A = 0) :
    IsLocallyNull μ A :=
  fun _ ↦ ⟨Set.univ, Filter.univ_mem, by simpa using hA⟩

/-- Subsets of locally `μ`-negligible sets are locally `μ`-negligible. -/
theorem IsLocallyNull.mono {μ : Measure X} {A B : Set X} (hB : IsLocallyNull μ B) (hAB : A ⊆ B) :
    IsLocallyNull μ A := fun x ↦ by
  obtain ⟨U, hU, hzero⟩ := hB x
  exact ⟨U, hU, measure_mono_null (Set.inter_subset_inter_left U hAB) hzero⟩

/-- Equivalent open-neighborhood formulation of `IsLocallyNull`. -/
theorem isLocallyNull_iff_exists_isOpen (μ : Measure X) (A : Set X) :
    IsLocallyNull μ A ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ (A ∩ U) = 0 := by
  constructor
  · intro h x
    obtain ⟨V, hV, hzero⟩ := h x
    obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hUopen, hxU, measure_mono_null (Set.inter_subset_inter_right A hUV) hzero⟩
  · intro h x
    obtain ⟨U, hUopen, hxU, hzero⟩ := h x
    exact ⟨U, hUopen.mem_nhds hxU, hzero⟩

/-- A locally `μ`-negligible set has measure zero inside every compact subset. -/
theorem IsLocallyNull.measure_inter_eq_zero_of_isCompact {μ : Measure X} {A K : Set X}
    (hA : IsLocallyNull μ A) (hK : IsCompact K) : μ (A ∩ K) = 0 := by
  have hopen := (isLocallyNull_iff_exists_isOpen μ A).1 hA
  choose U hUopen hxU hUzero using hopen
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover U (fun x _ ↦ (hUopen x).mem_nhds (hxU x))
  have hsub : A ∩ K ⊆ ⋃ x ∈ t, (A ∩ U x) := by
    intro y ⟨hyA, hyK⟩
    obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.1 (ht hyK)
    exact Set.mem_biUnion hxt ⟨hyA, hyU⟩
  refine measure_mono_null hsub ?_
  have hle : μ (⋃ x ∈ t, (A ∩ U x)) ≤ ∑ x ∈ t, μ (A ∩ U x) := measure_biUnion_finset_le t _
  have hsum : ∑ x ∈ t, μ (A ∩ U x) = 0 := Finset.sum_eq_zero fun x _ ↦ hUzero x
  exact le_antisymm (hle.trans_eq hsum) bot_le

/-- On a locally compact space, a subset is locally `μ`-negligible if and only if its intersection
with every compact set has `μ`-measure zero. -/
theorem isLocallyNull_iff_isCompact [LocallyCompactSpace X] (μ : Measure X) (A : Set X) :
    IsLocallyNull μ A ↔ ∀ K : Set X, IsCompact K → μ (A ∩ K) = 0 := by
  refine ⟨fun hA K hK ↦ hA.measure_inter_eq_zero_of_isCompact hK, fun h x ↦ ?_⟩
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds x
  exact ⟨K, hKnhds, h K hKcomp⟩

end LocallyNull

/-! ### Maximal functions along a sequence of group subsets -/

section MaximalDefs

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The **supremum measure-theoretic maximal function** of a measure `ν` with respect to a
reference measure `μ` and a sequence `U : ℕ → Set G`:
`dSeqSupMaximalMeasure μ ν U x = ⨆ k, ν (x • U k) / μ (U k)`. -/
def dSeqSupMaximalMeasure (μ ν : Measure G) (U : ℕ → Set G) (x : G) : ℝ≥0∞ :=
  ⨆ k : ℕ, ν (x • U k) / μ (U k)

/-- The **tail-supremum measure-theoretic maximal function** starting from index `m`:
`dSeqTailMaximalMeasure μ ν U m x = ⨆ k ≥ m, ν (x • U k) / μ (U k)`. -/
def dSeqTailMaximalMeasure (μ ν : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) : ℝ≥0∞ :=
  ⨆ k ≥ m, ν (x • U k) / μ (U k)

/-- The **`limsup` measure-theoretic maximal function** (upper derivative) of a measure `ν` with
respect to a reference measure `μ` and a sequence `U : ℕ → Set G`:
`dSeqMaximalMeasure μ ν U x = limsup (fun k ↦ ν (x • U k) / μ (U k)) atTop`. -/
def dSeqMaximalMeasure (μ ν : Measure G) (U : ℕ → Set G) (x : G) : ℝ≥0∞ :=
  limsup (fun k : ℕ ↦ ν (x • U k) / μ (U k)) atTop

theorem dSeqSupMaximalMeasure_def (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqSupMaximalMeasure μ ν U x = ⨆ k : ℕ, ν (x • U k) / μ (U k) := (rfl)

theorem dSeqTailMaximalMeasure_def (μ ν : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) :
    dSeqTailMaximalMeasure μ ν U m x = ⨆ k ≥ m, ν (x • U k) / μ (U k) := (rfl)

theorem dSeqMaximalMeasure_def (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqMaximalMeasure μ ν U x = limsup (fun k : ℕ ↦ ν (x • U k) / μ (U k)) atTop := (rfl)

@[simp]
theorem dSeqSupMaximalMeasure_zero (μ : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqSupMaximalMeasure μ 0 U x = 0 := by
  simp [dSeqSupMaximalMeasure]

@[simp]
theorem dSeqTailMaximalMeasure_zero (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) :
    dSeqTailMaximalMeasure μ 0 U m x = 0 := by
  simp [dSeqTailMaximalMeasure]

@[simp]
theorem dSeqMaximalMeasure_zero (μ : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqMaximalMeasure μ 0 U x = 0 := by
  simp [dSeqMaximalMeasure]

theorem dSeqTailMaximalMeasure_zero_index (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqTailMaximalMeasure μ ν U 0 x = dSeqSupMaximalMeasure μ ν U x := by
  simp [dSeqTailMaximalMeasure, dSeqSupMaximalMeasure]

theorem dSeqTailMaximalMeasure_eq_shift (μ ν : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) :
    dSeqTailMaximalMeasure μ ν U m x = dSeqSupMaximalMeasure μ ν (fun k ↦ U (k + m)) x := by
  rw [dSeqTailMaximalMeasure_def, dSeqSupMaximalMeasure_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact le_iSup (fun j ↦ ν (x • U (j + m)) / μ (U (j + m))) j
  · refine iSup_le fun j ↦ ?_
    exact le_iSup₂ (f := fun k (_ : k ≥ m) ↦ ν (x • U k) / μ (U k)) (j + m) (Nat.le_add_left m j)

theorem dSeqMaximalMeasure_eq_iInf_tail (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqMaximalMeasure μ ν U x = ⨅ m : ℕ, dSeqTailMaximalMeasure μ ν U m x := by
  rw [dSeqMaximalMeasure_def, Filter.limsup_eq_iInf_iSup_of_nat]
  rfl

theorem dSeqMaximalMeasure_le_tail (μ ν : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) :
    dSeqMaximalMeasure μ ν U x ≤ dSeqTailMaximalMeasure μ ν U m x := by
  rw [dSeqMaximalMeasure_eq_iInf_tail]
  exact iInf_le _ m

theorem dSeqMaximalMeasure_le_sup (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqMaximalMeasure μ ν U x ≤ dSeqSupMaximalMeasure μ ν U x := by
  simpa [dSeqTailMaximalMeasure_zero_index] using dSeqMaximalMeasure_le_tail μ ν U 0 x

theorem dSeqSupMaximalMeasure_mono {μ ν₁ ν₂ : Measure G} {U : ℕ → Set G} (h : ν₁ ≤ ν₂) (x : G) :
    dSeqSupMaximalMeasure μ ν₁ U x ≤ dSeqSupMaximalMeasure μ ν₂ U x := by
  rw [dSeqSupMaximalMeasure_def, dSeqSupMaximalMeasure_def]
  exact iSup_mono fun k ↦ ENNReal.div_le_div_right (h (x • U k)) _

theorem dSeqMaximalMeasure_mono {μ ν₁ ν₂ : Measure G} {U : ℕ → Set G} (h : ν₁ ≤ ν₂) (x : G) :
    dSeqMaximalMeasure μ ν₁ U x ≤ dSeqMaximalMeasure μ ν₂ U x := by
  rw [dSeqMaximalMeasure_eq_iInf_tail, dSeqMaximalMeasure_eq_iInf_tail]
  exact iInf_mono fun m ↦ iSup₂_mono fun k _ ↦ ENNReal.div_le_div_right (h (x • U k)) _

/-- Strict superlevel characterization for the supremum measure maximal function. -/
theorem lt_dSeqSupMaximalMeasure_iff {μ ν : Measure G} {U : ℕ → Set G} {x : G} {t : ℝ≥0∞} :
    t < dSeqSupMaximalMeasure μ ν U x ↔ ∃ k : ℕ, t < ν (x • U k) / μ (U k) := by
  rw [dSeqSupMaximalMeasure_def, lt_iSup_iff]

/-- If `t < dSeqMaximalMeasure μ ν U x`, then arbitrarily large indices `k ≥ m` have
`t < ν (x • U k) / μ (U k)`. -/
theorem exists_ge_lt_of_lt_dSeqMaximalMeasure {μ ν : Measure G} {U : ℕ → Set G} {x : G}
    {t : ℝ≥0∞} (ht : t < dSeqMaximalMeasure μ ν U x) (m : ℕ) :
    ∃ k ≥ m, t < ν (x • U k) / μ (U k) := by
  have htail : t < dSeqTailMaximalMeasure μ ν U m x :=
    ht.trans_le (dSeqMaximalMeasure_le_tail μ ν U m x)
  rw [dSeqTailMaximalMeasure_def] at htail
  simpa [lt_iSup_iff, exists_prop] using htail

section Functions

variable {E : Type*} [ENorm E]

/-- The **supremum Hardy–Littlewood maximal function** of `f : G → E` along a sequence `U`:
`dSeqSupMaximal μ U f x = ⨆ k, (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)`. -/
def dSeqSupMaximal (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : ℝ≥0∞ :=
  ⨆ k : ℕ, (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)

/-- The **tail-supremum Hardy–Littlewood maximal function** of `f : G → E` from index `m`. -/
def dSeqTailMaximal (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (f : G → E) (x : G) : ℝ≥0∞ :=
  ⨆ k ≥ m, (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)

/-- The **`limsup` Hardy–Littlewood maximal function** of `f : G → E` along a sequence `U`:
`dSeqMaximal μ U f x = limsup (fun k ↦ (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)) atTop`. -/
def dSeqMaximal (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : ℝ≥0∞ :=
  limsup (fun k : ℕ ↦ (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)) atTop

theorem dSeqSupMaximal_def (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqSupMaximal μ U f x = ⨆ k : ℕ, (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k) := (rfl)

theorem dSeqTailMaximal_def (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (f : G → E) (x : G) :
    dSeqTailMaximal μ U m f x = ⨆ k ≥ m, (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k) := (rfl)

theorem dSeqMaximal_def (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqMaximal μ U f x =
      limsup (fun k : ℕ ↦ (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k)) atTop := (rfl)

@[simp]
theorem dSeqSupMaximal_enorm (μ : Measure G) (U : ℕ → Set G) (f : G → E) :
    dSeqSupMaximal μ U (fun x ↦ ‖f x‖ₑ) = dSeqSupMaximal μ U f := by
  ext x
  simp [dSeqSupMaximal]

@[simp]
theorem dSeqMaximal_enorm (μ : Measure G) (U : ℕ → Set G) (f : G → E) :
    dSeqMaximal μ U (fun x ↦ ‖f x‖ₑ) = dSeqMaximal μ U f := by
  ext x
  simp [dSeqMaximal]

theorem dSeqTailMaximal_zero_index (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqTailMaximal μ U 0 f x = dSeqSupMaximal μ U f x := by
  simp [dSeqTailMaximal, dSeqSupMaximal]

theorem dSeqTailMaximal_eq_shift (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (f : G → E) (x : G) :
    dSeqTailMaximal μ U m f x = dSeqSupMaximal μ (fun k ↦ U (k + m)) f x := by
  rw [dSeqTailMaximal_def, dSeqSupMaximal_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact le_iSup (fun j ↦ (∫⁻ y in x • U (j + m), ‖f y‖ₑ ∂μ) / μ (U (j + m))) j
  · refine iSup_le fun j ↦ ?_
    exact le_iSup₂ (f := fun k (_ : k ≥ m) ↦ (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k))
      (j + m) (Nat.le_add_left m j)

theorem dSeqMaximal_eq_iInf_tail (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqMaximal μ U f x = ⨅ m : ℕ, dSeqTailMaximal μ U m f x := by
  rw [dSeqMaximal_def, Filter.limsup_eq_iInf_iSup_of_nat]
  rfl

theorem dSeqMaximal_le_tail (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (f : G → E) (x : G) :
    dSeqMaximal μ U f x ≤ dSeqTailMaximal μ U m f x := by
  rw [dSeqMaximal_eq_iInf_tail]
  exact iInf_le _ m

theorem dSeqMaximal_le_sup (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqMaximal μ U f x ≤ dSeqSupMaximal μ U f x := by
  simpa [dSeqTailMaximal_zero_index] using dSeqMaximal_le_tail μ U 0 f x

/-- Under a left-invariant measure, `dSeqSupMaximal` equals the supremum of set averages
`⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ`. -/
theorem dSeqSupMaximal_eq_iSup_setLAverage {μ : Measure G} [μ.IsMulLeftInvariant] [MeasurableMul G]
    (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqSupMaximal μ U f x = ⨆ k : ℕ, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ := by
  rw [dSeqSupMaximal_def]
  exact iSup_congr fun k ↦ by rw [setLAverage_eq, measure_smul]

/-- Under a left-invariant measure, `dSeqMaximal` equals the `limsup` of set averages
`⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ`. -/
theorem dSeqMaximal_eq_limsup_setLAverage {μ : Measure G} [μ.IsMulLeftInvariant] [MeasurableMul G]
    (U : ℕ → Set G) (f : G → E) (x : G) :
    dSeqMaximal μ U f x = limsup (fun k : ℕ ↦ ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) atTop := by
  rw [dSeqMaximal_def]
  congr 1
  funext k
  rw [setLAverage_eq, measure_smul]

/-- For a Borel sequence `{U_k}` on a group with measurable left multiplication, the function
maximal operators agree pointwise with the measure maximal operators of the density measure
`μ.withDensity (fun y ↦ ‖f y‖ₑ)`. -/
theorem dSeqSupMaximal_eq_withDensity [MeasurableMul G] {μ : Measure G} {U : ℕ → Set G}
    (hU : ∀ k, MeasurableSet (U k)) (f : G → E) (x : G) :
    dSeqSupMaximal μ U f x =
      dSeqSupMaximalMeasure μ (μ.withDensity (fun y ↦ ‖f y‖ₑ)) U x := by
  rw [dSeqSupMaximal_def, dSeqSupMaximalMeasure_def]
  refine iSup_congr fun k ↦ ?_
  rw [withDensity_apply _ ((hU k).const_smul x)]

/-- `limsup` variant of `dSeqSupMaximal_eq_withDensity`. -/
theorem dSeqMaximal_eq_withDensity [MeasurableMul G] {μ : Measure G} {U : ℕ → Set G}
    (hU : ∀ k, MeasurableSet (U k)) (f : G → E) (x : G) :
    dSeqMaximal μ U f x =
      dSeqMaximalMeasure μ (μ.withDensity (fun y ↦ ‖f y‖ₑ)) U x := by
  rw [dSeqMaximal_def, dSeqMaximalMeasure_def]
  congr 1
  funext k
  rw [withDensity_apply _ ((hU k).const_smul x)]

end Functions

section ZeroFunctions

variable {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]

@[simp]
theorem dSeqSupMaximal_zero (μ : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqSupMaximal μ U (0 : G → E) x = 0 := by
  simp [dSeqSupMaximal]

@[simp]
theorem dSeqTailMaximal_zero (μ : Measure G) (U : ℕ → Set G) (m : ℕ) (x : G) :
    dSeqTailMaximal μ U m (0 : G → E) x = 0 := by
  simp [dSeqTailMaximal]

@[simp]
theorem dSeqMaximal_zero (μ : Measure G) (U : ℕ → Set G) (x : G) :
    dSeqMaximal μ U (0 : G → E) x = 0 := by
  simp [dSeqMaximal]

end ZeroFunctions

end MaximalDefs

end MeasureTheory

end
