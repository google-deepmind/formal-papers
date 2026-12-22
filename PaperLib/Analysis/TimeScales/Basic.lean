module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Time Scales, Jump Operators, Graininess, and Dynamic Derivatives

Foundational development of time-scale calculus (`TimeScale`):
1. **Carrier & intervals**: `TimeScale` (`SetLike TimeScale ℝ`, nonempty closed subsets of `ℝ`),
   measurability, and interval restrictions `Icc`, `Ico`, `Ioc`, `Ioo`.
2. **Jump operators & graininess**: `sigma`, `rho`, `mu`, `nu`, carrier preservation, order
   bounds, jump-gap disjointness, and monotonicity.
3. **Classification & partitions**: `IsRightScattered`, `IsLeftScattered`, `IsRightDense`,
   `IsLeftDense`, countable scattered sets, jump-gap partitions `Ico_diff_carrier_eq_biUnion` and
   `Ioc_diff_carrier_eq_biUnion`, and `eq_of_b_lt_sigma` / `eq_of_rho_lt_a`.
4. **Hilger caps & dynamic derivatives**: `kappaTop`, `kappaBot`, `HasDeltaDerivAt`, `deltaDeriv`,
   `HasNablaDerivAt`, `nablaDeriv`, `HasDiamondAlphaDerivAt`, `diamondAlphaDeriv`, uniqueness,
   scattered evaluation, dense `HasDerivWithinAt` equivalence, and `diamondAlphaDeriv_eq_add`.
5. **Canonical time scales & witnesses**: `TimeScale.real`, `TimeScale.int`, `TimeScale.quantum`,
   and delta/nabla separation witnesses.

## Main declarations

`TimeScale`, `TimeScale.Icc`, `TimeScale.Ico`, `TimeScale.Ioc`, `TimeScale.Ioo`,
`TimeScale.sigma`, `TimeScale.rho`, `TimeScale.mu`, `TimeScale.nu`, `TimeScale.IsRightScattered`,
`TimeScale.IsLeftScattered`, `TimeScale.IsRightDense`, `TimeScale.IsLeftDense`,
`TimeScale.rightScatteredSet`, `TimeScale.leftScatteredSet`,
`TimeScale.countable_rightScatteredSet`, `TimeScale.countable_leftScatteredSet`,
`TimeScale.Ico_diff_carrier_eq_biUnion`, `TimeScale.Ioc_diff_carrier_eq_biUnion`,
`TimeScale.eq_of_b_lt_sigma`, `TimeScale.eq_of_rho_lt_a`, `TimeScale.kappaTop`,
`TimeScale.kappaBot`, `TimeScale.HasDeltaDerivAt`, `TimeScale.deltaDeriv`,
`TimeScale.HasNablaDerivAt`, `TimeScale.nablaDeriv`, `TimeScale.HasDiamondAlphaDerivAt`,
`TimeScale.diamondAlphaDeriv`, `TimeScale.diamondAlphaDeriv_eq_add`, `TimeScale.real`,
`TimeScale.int`, `TimeScale.quantum`, `TimeScale.exists_deltaDeriv_ne_nablaDeriv_int`.

## References

* Nimai Sarkar, Gobinda Ghosh, *Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers
  Hölder and Cauchy Schwarz Inequalities on Time Scales*, arXiv:2607.22670 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-- A time scale is a nonempty closed subset of `ℝ`. -/
@[ext]
structure TimeScale where
  /-- The underlying closed nonempty subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Nonemptiness of the carrier. -/
  nonempty' : carrier.Nonempty
  /-- Closedness of the carrier in `ℝ`. -/
  isClosed' : IsClosed carrier

namespace TimeScale

/-! ### 1. Carrier API and Interval Restrictions -/

section Carrier
/-- `SetLike` instance viewing a `TimeScale` as a subset of `ℝ`. -/
instance instSetLike : SetLike TimeScale ℝ where
  coe := TimeScale.carrier
  coe_injective s t h := by cases s; cases t; congr

@[simp] theorem mem_carrier {𝕋 : TimeScale} {t : ℝ} : t ∈ 𝕋.carrier ↔ t ∈ 𝕋 := Iff.rfl

@[simp] theorem coe_mk (s : Set ℝ) (hne : s.Nonempty) (hc : IsClosed s) :
    ((⟨s, hne, hc⟩ : TimeScale) : Set ℝ) = s := rfl

@[simp] theorem mem_mk {s : Set ℝ} {hne : s.Nonempty} {hc : IsClosed s} {t : ℝ} :
    t ∈ (⟨s, hne, hc⟩ : TimeScale) ↔ t ∈ s := Iff.rfl

/-- Definitional identification of `𝕋.carrier` with `(𝕋 : Set ℝ)`. -/
theorem carrier_eq_coe (𝕋 : TimeScale) : 𝕋.carrier = (𝕋 : Set ℝ) := rfl

/-- Every time scale is nonempty as a subset of `ℝ`. -/
theorem nonempty (𝕋 : TimeScale) : (𝕋 : Set ℝ).Nonempty := 𝕋.nonempty'

/-- Every time scale is closed in `ℝ`. -/
theorem isClosed (𝕋 : TimeScale) : IsClosed (𝕋 : Set ℝ) := 𝕋.isClosed'

/-- Every time scale is Borel measurable in `ℝ`. -/
theorem measurableSet (𝕋 : TimeScale) : MeasurableSet (𝕋 : Set ℝ) := 𝕋.isClosed.measurableSet

/-- Every time scale is nonempty as a subtype of `ℝ`. -/
theorem nonempty_type (𝕋 : TimeScale) : Nonempty 𝕋 := 𝕋.nonempty.to_subtype

/-- `Nonempty` typeclass instance on the subtype `𝕋` of a time scale. -/
instance instNonemptyCoe (𝕋 : TimeScale) : Nonempty 𝕋 := 𝕋.nonempty_type
end Carrier

section Intervals
variable (𝕋 : TimeScale) (a b : ℝ)
/-- The closed time-scale interval `[a, b] ∩ 𝕋`. -/
@[expose] def Icc : Set ℝ := Set.Icc a b ∩ 𝕋

/-- The half-open time-scale interval `[a, b) ∩ 𝕋`. -/
@[expose] def Ico : Set ℝ := Set.Ico a b ∩ 𝕋

/-- The half-open time-scale interval `(a, b] ∩ 𝕋`. -/
@[expose] def Ioc : Set ℝ := Set.Ioc a b ∩ 𝕋

/-- The open time-scale interval `(a, b) ∩ 𝕋`. -/
@[expose] def Ioo : Set ℝ := Set.Ioo a b ∩ 𝕋

theorem Icc_def : 𝕋.Icc a b = Set.Icc a b ∩ 𝕋 := rfl

theorem Ico_def : 𝕋.Ico a b = Set.Ico a b ∩ 𝕋 := rfl

theorem Ioc_def : 𝕋.Ioc a b = Set.Ioc a b ∩ 𝕋 := rfl

theorem Ioo_def : 𝕋.Ioo a b = Set.Ioo a b ∩ 𝕋 := rfl
variable {𝕋 a b}
@[simp, grind =] theorem mem_Icc {t : ℝ} :
    t ∈ 𝕋.Icc a b ↔ a ≤ t ∧ t ≤ b ∧ t ∈ 𝕋 := by simp [Icc_def, and_assoc]

@[simp, grind =] theorem mem_Ico {t : ℝ} :
    t ∈ 𝕋.Ico a b ↔ a ≤ t ∧ t < b ∧ t ∈ 𝕋 := by simp [Ico_def, and_assoc]

@[simp, grind =] theorem mem_Ioc {t : ℝ} :
    t ∈ 𝕋.Ioc a b ↔ a < t ∧ t ≤ b ∧ t ∈ 𝕋 := by simp [Ioc_def, and_assoc]

@[simp, grind =] theorem mem_Ioo {t : ℝ} :
    t ∈ 𝕋.Ioo a b ↔ a < t ∧ t < b ∧ t ∈ 𝕋 := by simp [Ioo_def, and_assoc]
variable (𝕋 a b)
/-- Closed time-scale intervals `𝕋.Icc a b` are closed in `ℝ`. -/
theorem isClosed_Icc : IsClosed (𝕋.Icc a b) := _root_.isClosed_Icc.inter 𝕋.isClosed

/-- Closed time-scale intervals `𝕋.Icc a b` are compact in `ℝ`. -/
theorem isCompact_Icc : IsCompact (𝕋.Icc a b) :=
  CompactIccSpace.isCompact_Icc.inter_right 𝕋.isClosed

/-- Closed time-scale intervals `𝕋.Icc a b` are Borel measurable. -/
theorem measurableSet_Icc : MeasurableSet (𝕋.Icc a b) := (𝕋.isClosed_Icc a b).measurableSet

/-- Half-open time-scale intervals `𝕋.Ico a b` are Borel measurable. -/
theorem measurableSet_Ico : MeasurableSet (𝕋.Ico a b) :=
  _root_.measurableSet_Ico.inter 𝕋.measurableSet

/-- Half-open time-scale intervals `𝕋.Ioc a b` are Borel measurable. -/
theorem measurableSet_Ioc : MeasurableSet (𝕋.Ioc a b) :=
  _root_.measurableSet_Ioc.inter 𝕋.measurableSet

/-- Open time-scale intervals `𝕋.Ioo a b` are Borel measurable. -/
theorem measurableSet_Ioo : MeasurableSet (𝕋.Ioo a b) :=
  _root_.measurableSet_Ioo.inter 𝕋.measurableSet

theorem Icc_subset_carrier : 𝕋.Icc a b ⊆ 𝕋 := Set.inter_subset_right

theorem Ico_subset_carrier : 𝕋.Ico a b ⊆ 𝕋 := Set.inter_subset_right

theorem Ioc_subset_carrier : 𝕋.Ioc a b ⊆ 𝕋 := Set.inter_subset_right

theorem Ioo_subset_carrier : 𝕋.Ioo a b ⊆ 𝕋 := Set.inter_subset_right
end Intervals

/-! ### 2. Jump Operators and Graininess Functions -/

section JumpAndGraininess
/-- The forward jump operator $\sigma(t) = \inf \{s \in \mathbb{T} : t < s\}$, defaulting to `t`
when `t` is an upper bound of `𝕋`. -/
@[expose] noncomputable def sigma (𝕋 : TimeScale) (t : ℝ) : ℝ :=
  @ite _ (∃ s ∈ 𝕋, t < s) (Classical.propDecidable _) (sInf {s ∈ 𝕋 | t < s}) t

/-- The backward jump operator $\rho(t) = \sup \{s \in \mathbb{T} : s < t\}$, defaulting to `t`
when `t` is a lower bound of `𝕋`. -/
@[expose] noncomputable def rho (𝕋 : TimeScale) (t : ℝ) : ℝ :=
  @ite _ (∃ s ∈ 𝕋, s < t) (Classical.propDecidable _) (sSup {s ∈ 𝕋 | s < t}) t

/-- The forward graininess function $\mu(t) = \sigma(t) - t$. -/
@[expose] noncomputable def mu (𝕋 : TimeScale) (t : ℝ) : ℝ := 𝕋.sigma t - t

/-- The backward graininess function $\nu(t) = t - \rho(t)$. -/
@[expose] noncomputable def nu (𝕋 : TimeScale) (t : ℝ) : ℝ := t - 𝕋.rho t

theorem sigma_def (𝕋 : TimeScale) (t : ℝ) :
    𝕋.sigma t =
      @ite _ (∃ s ∈ 𝕋, t < s) (Classical.propDecidable _) (sInf {s ∈ 𝕋 | t < s}) t := rfl

theorem rho_def (𝕋 : TimeScale) (t : ℝ) :
    𝕋.rho t =
      @ite _ (∃ s ∈ 𝕋, s < t) (Classical.propDecidable _) (sSup {s ∈ 𝕋 | s < t}) t := rfl

theorem mu_def (𝕋 : TimeScale) (t : ℝ) : 𝕋.mu t = 𝕋.sigma t - t := rfl

theorem nu_def (𝕋 : TimeScale) (t : ℝ) : 𝕋.nu t = t - 𝕋.rho t := rfl

theorem sigma_eq_sInf_of_exists {𝕋 : TimeScale} {t : ℝ} (h : ∃ s ∈ 𝕋, t < s) :
    𝕋.sigma t = sInf {s ∈ 𝕋 | t < s} := by rw [sigma_def, ite_eq_left h]

theorem sigma_eq_self_of_not_exists {𝕋 : TimeScale} {t : ℝ} (h : ¬ ∃ s ∈ 𝕋, t < s) :
    𝕋.sigma t = t := by rw [sigma_def, ite_eq_right h]

theorem sigma_eq_self_of_forall_le {𝕋 : TimeScale} {t : ℝ} (h : ∀ s ∈ 𝕋, s ≤ t) :
    𝕋.sigma t = t := sigma_eq_self_of_not_exists fun ⟨s, hs, hts⟩ ↦ not_le_of_gt hts (h s hs)

theorem rho_eq_sSup_of_exists {𝕋 : TimeScale} {t : ℝ} (h : ∃ s ∈ 𝕋, s < t) :
    𝕋.rho t = sSup {s ∈ 𝕋 | s < t} := by rw [rho_def, ite_eq_left h]

theorem rho_eq_self_of_not_exists {𝕋 : TimeScale} {t : ℝ} (h : ¬ ∃ s ∈ 𝕋, s < t) :
    𝕋.rho t = t := by rw [rho_def, ite_eq_right h]

theorem rho_eq_self_of_forall_le {𝕋 : TimeScale} {t : ℝ} (h : ∀ s ∈ 𝕋, t ≤ s) :
    𝕋.rho t = t := rho_eq_self_of_not_exists fun ⟨s, hs, hst⟩ ↦ not_le_of_gt hst (h s hs)

/-- If some point of `𝕋` lies strictly above `t`, then `𝕋.sigma t ∈ 𝕋`. -/
theorem sigma_mem_of_exists {𝕋 : TimeScale} {t : ℝ} (h : ∃ s ∈ 𝕋, t < s) : 𝕋.sigma t ∈ 𝕋 := by
  rw [sigma_eq_sInf_of_exists h]
  have hne : ({s | s ∈ 𝕋 ∧ t < s} : Set ℝ).Nonempty := h
  exact SetLike.mem_coe.mp <| 𝕋.isClosed.closure_eq ▸
    closure_mono (s := {s | s ∈ 𝕋 ∧ t < s}) (t := (𝕋 : Set ℝ)) (fun _ hs ↦ hs.1)
      (csInf_mem_closure hne ⟨t, fun _ hs ↦ hs.2.le⟩)

/-- If some point of `𝕋` lies strictly below `t`, then `𝕋.rho t ∈ 𝕋`. -/
theorem rho_mem_of_exists {𝕋 : TimeScale} {t : ℝ} (h : ∃ s ∈ 𝕋, s < t) : 𝕋.rho t ∈ 𝕋 := by
  rw [rho_eq_sSup_of_exists h]
  have hne : ({s | s ∈ 𝕋 ∧ s < t} : Set ℝ).Nonempty := h
  exact SetLike.mem_coe.mp <| 𝕋.isClosed.closure_eq ▸
    closure_mono (s := {s | s ∈ 𝕋 ∧ s < t}) (t := (𝕋 : Set ℝ)) (fun _ hs ↦ hs.1)
      (csSup_mem_closure hne ⟨t, fun _ hs ↦ hs.2.le⟩)

/-- The forward jump of a point in `𝕋` remains in `𝕋`. -/
theorem sigma_mem {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) : 𝕋.sigma t ∈ 𝕋 := by
  by_cases h : ∃ s ∈ 𝕋, t < s; · exact sigma_mem_of_exists h
  rwa [sigma_eq_self_of_not_exists h]

/-- The backward jump of a point in `𝕋` remains in `𝕋`. -/
theorem rho_mem {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) : 𝕋.rho t ∈ 𝕋 := by
  by_cases h : ∃ s ∈ 𝕋, s < t; · exact rho_mem_of_exists h
  rwa [rho_eq_self_of_not_exists h]

/-- Every real number satisfies `t ≤ 𝕋.sigma t`. -/
theorem le_sigma (𝕋 : TimeScale) (t : ℝ) : t ≤ 𝕋.sigma t := by
  by_cases h : ∃ s ∈ 𝕋, t < s
  · rw [sigma_eq_sInf_of_exists h]; exact le_csInf h fun _ hs ↦ hs.2.le
  · rw [sigma_eq_self_of_not_exists h]

/-- Every real number satisfies `𝕋.rho t ≤ t`. -/
theorem rho_le (𝕋 : TimeScale) (t : ℝ) : 𝕋.rho t ≤ t := by
  by_cases h : ∃ s ∈ 𝕋, s < t
  · rw [rho_eq_sSup_of_exists h]; exact csSup_le h fun _ hs ↦ hs.2.le
  · rw [rho_eq_self_of_not_exists h]

/-- Forward graininess `𝕋.mu t` is nonnegative everywhere. -/
theorem mu_nonneg (𝕋 : TimeScale) (t : ℝ) : 0 ≤ 𝕋.mu t := sub_nonneg.mpr (𝕋.le_sigma t)

/-- Backward graininess `𝕋.nu t` is nonnegative everywhere. -/
theorem nu_nonneg (𝕋 : TimeScale) (t : ℝ) : 0 ≤ 𝕋.nu t := sub_nonneg.mpr (𝕋.rho_le t)

/-- Any element `s ∈ 𝕋` with `t < s` satisfies `𝕋.sigma t ≤ s`. -/
theorem sigma_le_of_mem_of_lt {𝕋 : TimeScale} {t s : ℝ} (hs : s ∈ 𝕋) (hts : t < s) :
    𝕋.sigma t ≤ s := by
  rw [sigma_eq_sInf_of_exists ⟨s, hs, hts⟩]; exact csInf_le ⟨t, fun _ hu ↦ hu.2.le⟩ ⟨hs, hts⟩

/-- Any element `s ∈ 𝕋` with `s < t` satisfies `s ≤ 𝕋.rho t`. -/
theorem le_rho_of_mem_of_lt {𝕋 : TimeScale} {t s : ℝ} (hs : s ∈ 𝕋) (hst : s < t) :
    s ≤ 𝕋.rho t := by
  rw [rho_eq_sSup_of_exists ⟨s, hs, hst⟩]; exact le_csSup ⟨t, fun _ hu ↦ hu.2.le⟩ ⟨hs, hst⟩

theorem exists_lt_of_lt_sigma {𝕋 : TimeScale} {t : ℝ} (h : t < 𝕋.sigma t) : ∃ s ∈ 𝕋, t < s := by
  by_contra hne; exact absurd h (by rw [sigma_eq_self_of_not_exists hne]; exact lt_irrefl t)

theorem exists_lt_of_rho_lt {𝕋 : TimeScale} {t : ℝ} (h : 𝕋.rho t < t) : ∃ s ∈ 𝕋, s < t := by
  by_contra hne; exact absurd h (by rw [rho_eq_self_of_not_exists hne]; exact lt_irrefl t)

/-- The open interval `(t, 𝕋.sigma t)` is disjoint from `𝕋`. -/
theorem Ioo_self_sigma_disjoint (𝕋 : TimeScale) (t : ℝ) : Disjoint (Set.Ioo t (𝕋.sigma t)) 𝕋 :=
  Set.disjoint_left.mpr fun _ hu huT ↦ not_lt_of_ge (sigma_le_of_mem_of_lt huT hu.1) hu.2

/-- The open interval `(𝕋.rho t, t)` is disjoint from `𝕋`. -/
theorem Ioo_rho_self_disjoint (𝕋 : TimeScale) (t : ℝ) : Disjoint (Set.Ioo (𝕋.rho t) t) 𝕋 :=
  Set.disjoint_left.mpr fun _ hu huT ↦ not_lt_of_ge (le_rho_of_mem_of_lt huT hu.2) hu.1

theorem notMem_of_lt_lt_sigma {𝕋 : TimeScale} {t u : ℝ} (htu : t < u) (hus : u < 𝕋.sigma t) :
    u ∉ 𝕋 := Set.disjoint_left.mp (𝕋.Ioo_self_sigma_disjoint t) ⟨htu, hus⟩

theorem notMem_of_rho_lt_lt {𝕋 : TimeScale} {t u : ℝ} (hru : 𝕋.rho t < u) (hut : u < t) :
    u ∉ 𝕋 := Set.disjoint_left.mp (𝕋.Ioo_rho_self_disjoint t) ⟨hru, hut⟩

/-- The forward jump operator `𝕋.sigma` is monotone on `ℝ`. -/
theorem sigma_mono (𝕋 : TimeScale) : Monotone 𝕋.sigma := fun t₁ t₂ h₁₂ ↦ by
  by_cases h₂ : ∃ s ∈ 𝕋, t₂ < s
  · obtain ⟨s, hs, hts⟩ := h₂
    rw [sigma_eq_sInf_of_exists ⟨s, hs, lt_of_le_of_lt h₁₂ hts⟩,
      sigma_eq_sInf_of_exists ⟨s, hs, hts⟩]
    exact csInf_le_csInf ⟨t₁, fun _ hu ↦ hu.2.le⟩ ⟨s, hs, hts⟩
      fun _ hu ↦ ⟨hu.1, lt_of_le_of_lt h₁₂ hu.2⟩
  · rw [sigma_eq_self_of_not_exists h₂]
    by_cases h₁ : ∃ s ∈ 𝕋, t₁ < s
    · obtain ⟨s, hs, hts⟩ := h₁
      exact (sigma_le_of_mem_of_lt hs hts).trans (not_lt.mp fun hlt ↦ h₂ ⟨s, hs, hlt⟩)
    · rwa [sigma_eq_self_of_not_exists h₁]

/-- The backward jump operator `𝕋.rho` is monotone on `ℝ`. -/
theorem rho_mono (𝕋 : TimeScale) : Monotone 𝕋.rho := fun t₁ t₂ h₁₂ ↦ by
  by_cases h₁ : ∃ s ∈ 𝕋, s < t₁
  · obtain ⟨s, hs, hst⟩ := h₁
    rw [rho_eq_sSup_of_exists ⟨s, hs, hst⟩, rho_eq_sSup_of_exists ⟨s, hs, lt_of_lt_of_le hst h₁₂⟩]
    exact csSup_le_csSup ⟨t₂, fun _ hu ↦ hu.2.le⟩ ⟨s, hs, hst⟩
      fun _ hu ↦ ⟨hu.1, lt_of_lt_of_le hu.2 h₁₂⟩
  · rw [rho_eq_self_of_not_exists h₁]
    by_cases h₂ : ∃ s ∈ 𝕋, s < t₂
    · obtain ⟨s, hs, hst⟩ := h₂
      exact (not_lt.mp fun hlt ↦ h₁ ⟨s, hs, hlt⟩).trans (le_rho_of_mem_of_lt hs hst)
    · rwa [rho_eq_self_of_not_exists h₂]
end JumpAndGraininess

/-! ### 3. Point Classification, Countability, and Interval-Complement Partitions -/

section Classification
variable (𝕋 : TimeScale)
/-- A point `t ∈ 𝕋` is *right-scattered* if `t < 𝕋.sigma t`. -/
@[expose] def IsRightScattered (t : ℝ) : Prop := t ∈ 𝕋 ∧ t < 𝕋.sigma t

/-- A point `t ∈ 𝕋` is *left-scattered* if `𝕋.rho t < t`. -/
@[expose] def IsLeftScattered (t : ℝ) : Prop := t ∈ 𝕋 ∧ 𝕋.rho t < t

/-- A point `t ∈ 𝕋` is *right-dense* if `t` is not an upper bound of `𝕋` and `𝕋.sigma t = t`. -/
@[expose] def IsRightDense (t : ℝ) : Prop := t ∈ 𝕋 ∧ (∃ s ∈ 𝕋, t < s) ∧ 𝕋.sigma t = t

/-- A point `t ∈ 𝕋` is *left-dense* if `t` is not a lower bound of `𝕋` and `𝕋.rho t = t`. -/
@[expose] def IsLeftDense (t : ℝ) : Prop := t ∈ 𝕋 ∧ (∃ s ∈ 𝕋, s < t) ∧ 𝕋.rho t = t

/-- The set of all right-scattered points of `𝕋`. -/
@[expose] def rightScatteredSet : Set ℝ := {t : ℝ | 𝕋.IsRightScattered t}

/-- The set of all left-scattered points of `𝕋`. -/
@[expose] def leftScatteredSet : Set ℝ := {t : ℝ | 𝕋.IsLeftScattered t}
variable {𝕋}
@[simp, grind =] theorem isRightScattered_iff {t : ℝ} :
    𝕋.IsRightScattered t ↔ t ∈ 𝕋 ∧ t < 𝕋.sigma t := Iff.rfl

@[simp, grind =] theorem isLeftScattered_iff {t : ℝ} :
    𝕋.IsLeftScattered t ↔ t ∈ 𝕋 ∧ 𝕋.rho t < t := Iff.rfl

@[simp, grind =] theorem isRightDense_iff {t : ℝ} :
    𝕋.IsRightDense t ↔ t ∈ 𝕋 ∧ (∃ s ∈ 𝕋, t < s) ∧ 𝕋.sigma t = t := Iff.rfl

@[simp, grind =] theorem isLeftDense_iff {t : ℝ} :
    𝕋.IsLeftDense t ↔ t ∈ 𝕋 ∧ (∃ s ∈ 𝕋, s < t) ∧ 𝕋.rho t = t := Iff.rfl

@[simp, grind =] theorem mem_rightScatteredSet_iff {t : ℝ} :
    t ∈ 𝕋.rightScatteredSet ↔ 𝕋.IsRightScattered t := Iff.rfl

@[simp, grind =] theorem mem_leftScatteredSet_iff {t : ℝ} :
    t ∈ 𝕋.leftScatteredSet ↔ 𝕋.IsLeftScattered t := Iff.rfl

theorem IsRightScattered.mu_pos {t : ℝ} (ht : 𝕋.IsRightScattered t) : 0 < 𝕋.mu t := sub_pos.mpr ht.2

theorem IsLeftScattered.nu_pos {t : ℝ} (ht : 𝕋.IsLeftScattered t) : 0 < 𝕋.nu t := sub_pos.mpr ht.2

theorem IsRightDense.exists_gt {t : ℝ} (ht : 𝕋.IsRightDense t) : ∃ s ∈ 𝕋, t < s := ht.2.1

theorem IsRightDense.sigma_eq {t : ℝ} (ht : 𝕋.IsRightDense t) : 𝕋.sigma t = t := ht.2.2

theorem IsRightDense.mu_eq_zero {t : ℝ} (ht : 𝕋.IsRightDense t) : 𝕋.mu t = 0 := by
  rw [mu_def, ht.sigma_eq, sub_self]

theorem IsLeftDense.exists_lt {t : ℝ} (ht : 𝕋.IsLeftDense t) : ∃ s ∈ 𝕋, s < t := ht.2.1

theorem IsLeftDense.rho_eq {t : ℝ} (ht : 𝕋.IsLeftDense t) : 𝕋.rho t = t := ht.2.2

theorem IsLeftDense.nu_eq_zero {t : ℝ} (ht : 𝕋.IsLeftDense t) : 𝕋.nu t = 0 := by
  rw [nu_def, ht.rho_eq, sub_self]

/-- At a right-scattered point `t`, `𝕋.rho (𝕋.sigma t) = t`. -/
theorem IsRightScattered.rho_sigma {t : ℝ} (ht : 𝕋.IsRightScattered t) :
    𝕋.rho (𝕋.sigma t) = t := by
  have hex : ∃ s ∈ 𝕋, s < 𝕋.sigma t := ⟨t, ht.1, ht.2⟩
  refine le_antisymm ?_ (le_rho_of_mem_of_lt ht.1 ht.2)
  rw [rho_eq_sSup_of_exists hex]
  exact csSup_le hex fun s hs ↦ not_lt.mp fun hts ↦ 𝕋.notMem_of_lt_lt_sigma hts hs.2 hs.1

/-- The forward jump of a right-scattered point is left-scattered. -/
theorem IsRightScattered.isLeftScattered_sigma {t : ℝ} (ht : 𝕋.IsRightScattered t) :
    𝕋.IsLeftScattered (𝕋.sigma t) := ⟨sigma_mem ht.1, ht.rho_sigma.symm ▸ ht.2⟩

/-- At a left-scattered point `t`, `𝕋.sigma (𝕋.rho t) = t`. -/
theorem IsLeftScattered.sigma_rho {t : ℝ} (ht : 𝕋.IsLeftScattered t) :
    𝕋.sigma (𝕋.rho t) = t := by
  have hex : ∃ s ∈ 𝕋, 𝕋.rho t < s := ⟨t, ht.1, ht.2⟩
  refine le_antisymm (sigma_le_of_mem_of_lt ht.1 ht.2) ?_
  rw [sigma_eq_sInf_of_exists hex]
  exact le_csInf hex fun s hs ↦ not_lt.mp fun hst ↦ 𝕋.notMem_of_rho_lt_lt hs.2 hst hs.1

/-- The backward jump of a left-scattered point is right-scattered. -/
theorem IsLeftScattered.isRightScattered_rho {t : ℝ} (ht : 𝕋.IsLeftScattered t) :
    𝕋.IsRightScattered (𝕋.rho t) := ⟨rho_mem ht.1, ht.sigma_rho.symm ▸ ht.2⟩

/-- Characterization of right-density via arbitrarily close points of `𝕋` to the right of `t`. -/
theorem isRightDense_iff_forall_exists {t : ℝ} :
    𝕋.IsRightDense t ↔ t ∈ 𝕋 ∧ ∀ ε > 0, ∃ s ∈ 𝕋, t < s ∧ s < t + ε := by
  refine ⟨fun ⟨ht, hex, hsig⟩ ↦ ⟨ht, fun ε hε ↦ ?_⟩, fun ⟨ht, hfor⟩ ↦ ?_⟩
  · have hne : ({s | s ∈ 𝕋 ∧ t < s} : Set ℝ).Nonempty := hex
    obtain ⟨s, hs, hsε⟩ := exists_lt_of_csInf_lt hne <| by
      rw [← sigma_eq_sInf_of_exists hex, hsig]; exact lt_add_of_pos_right t hε
    exact ⟨s, hs.1, hs.2, hsε⟩
  · obtain ⟨s₀, hs₀, hts₀, -⟩ := hfor 1 zero_lt_one
    refine ⟨ht, ⟨s₀, hs₀, hts₀⟩, le_antisymm ?_ (𝕋.le_sigma t)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨s, hs, hts, hsε⟩ := hfor ε hε; exact lt_of_le_of_lt (sigma_le_of_mem_of_lt hs hts) hsε

/-- Characterization of left-density via arbitrarily close points of `𝕋` to the left of `t`. -/
theorem isLeftDense_iff_forall_exists {t : ℝ} :
    𝕋.IsLeftDense t ↔ t ∈ 𝕋 ∧ ∀ ε > 0, ∃ s ∈ 𝕋, t - ε < s ∧ s < t := by
  refine ⟨fun ⟨ht, hex, hrho⟩ ↦ ⟨ht, fun ε hε ↦ ?_⟩, fun ⟨ht, hfor⟩ ↦ ?_⟩
  · have hne : ({s | s ∈ 𝕋 ∧ s < t} : Set ℝ).Nonempty := hex
    obtain ⟨s, hs, hεs⟩ := exists_lt_of_lt_csSup hne <| by
      rw [← rho_eq_sSup_of_exists hex, hrho]; exact sub_lt_self t hε
    exact ⟨s, hs.1, hεs, hs.2⟩
  · obtain ⟨s₀, hs₀, -, hst₀⟩ := hfor 1 zero_lt_one
    refine ⟨ht, ⟨s₀, hs₀, hst₀⟩, le_antisymm (𝕋.rho_le t) ?_⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨s, hs, hεs, hst⟩ := hfor ε hε; linarith [le_rho_of_mem_of_lt hs hst]
end Classification

section PartitionAndCountability
/-- Forward jump-gap intervals `(t, 𝕋.sigma t)` for `t ∈ 𝕋.rightScatteredSet` are pairwise
disjoint. -/
theorem pairwiseDisjoint_Ioo_sigma (𝕋 : TimeScale) :
    𝕋.rightScatteredSet.PairwiseDisjoint fun t ↦ Set.Ioo t (𝕋.sigma t) := fun t₁ ht₁ t₂ ht₂ h ↦
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact not_lt_of_ge (sigma_le_of_mem_of_lt ht₂.1 hlt) (hx₂.1.trans hx₁.2)
    · exact h rfl
    · exact not_lt_of_ge (sigma_le_of_mem_of_lt ht₁.1 hgt) (hx₁.1.trans hx₂.2)

/-- Backward jump-gap intervals `(𝕋.rho t, t)` for `t ∈ 𝕋.leftScatteredSet` are pairwise
disjoint. -/
theorem pairwiseDisjoint_Ioo_rho (𝕋 : TimeScale) :
    𝕋.leftScatteredSet.PairwiseDisjoint fun t ↦ Set.Ioo (𝕋.rho t) t := fun t₁ ht₁ t₂ ht₂ h ↦
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact not_lt_of_ge (le_rho_of_mem_of_lt ht₁.1 hlt) (hx₂.1.trans hx₁.2)
    · exact h rfl
    · exact not_lt_of_ge (le_rho_of_mem_of_lt ht₂.1 hgt) (hx₁.1.trans hx₂.2)

private lemma countable_of_pairwiseDisjoint_Ioo {S : Set ℝ} {lo hi : ℝ → ℝ}
    (hlt : ∀ t ∈ S, lo t < hi t)
    (hdisj : S.PairwiseDisjoint fun t ↦ Set.Ioo (lo t) (hi t)) : S.Countable := by
  classical
  let q : S → ℚ := fun t ↦ Classical.choose (exists_rat_btwn (hlt t.val t.property))
  have hq_inj : Function.Injective q := fun t₁ t₂ heq ↦ by
    have h₁ : (q t₁ : ℝ) ∈ Set.Ioo (lo t₁.val) (hi t₁.val) :=
      Classical.choose_spec (exists_rat_btwn (hlt t₁.val t₁.property))
    have h₂ : (q t₂ : ℝ) ∈ Set.Ioo (lo t₂.val) (hi t₂.val) :=
      Classical.choose_spec (exists_rat_btwn (hlt t₂.val t₂.property))
    rw [heq] at h₁; by_contra hne
    exact Set.disjoint_left.mp (hdisj t₁.property t₂.property (fun h ↦ hne (Subtype.ext h))) h₁ h₂
  exact Set.countable_coe_iff.mp hq_inj.countable

/-- The set of right-scattered points of any time scale is countable. -/
theorem countable_rightScatteredSet (𝕋 : TimeScale) : 𝕋.rightScatteredSet.Countable :=
  countable_of_pairwiseDisjoint_Ioo (fun _ ht ↦ ht.2) 𝕋.pairwiseDisjoint_Ioo_sigma

/-- Typeclass `Countable` instance on `𝕋.rightScatteredSet`. -/
instance instCountableRightScatteredSet (𝕋 : TimeScale) :
    Countable 𝕋.rightScatteredSet :=
  𝕋.countable_rightScatteredSet.to_subtype

/-- The set of left-scattered points of any time scale is countable. -/
theorem countable_leftScatteredSet (𝕋 : TimeScale) : 𝕋.leftScatteredSet.Countable :=
  countable_of_pairwiseDisjoint_Ioo (fun _ ht ↦ ht.2) 𝕋.pairwiseDisjoint_Ioo_rho

/-- Typeclass `Countable` instance on `𝕋.leftScatteredSet`. -/
instance instCountableLeftScatteredSet (𝕋 : TimeScale) : Countable 𝕋.leftScatteredSet :=
  𝕋.countable_leftScatteredSet.to_subtype

/-- Each forward jump gap `(t, 𝕋.sigma t)` for `t ∈ 𝕋.rightScatteredSet ∩ [a, b)` lies in
`[a, b)` provided `b ∈ 𝕋`. -/
theorem Ioo_sigma_subset_Ico {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋)
    (ht : t ∈ 𝕋.rightScatteredSet ∩ Set.Ico a b) : Set.Ioo t (𝕋.sigma t) ⊆ Set.Ico a b :=
  fun _ hx ↦ ⟨(ht.2.1.trans_lt hx.1).le, hx.2.trans_le (sigma_le_of_mem_of_lt hb ht.2.2)⟩

/-- Each backward jump gap `(𝕋.rho t, t)` for `t ∈ 𝕋.leftScatteredSet ∩ (a, b]` lies in
`(a, b]` provided `a ∈ 𝕋`. -/
theorem Ioo_rho_subset_Ioc {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋)
    (ht : t ∈ 𝕋.leftScatteredSet ∩ Set.Ioc a b) : Set.Ioo (𝕋.rho t) t ⊆ Set.Ioc a b :=
  fun _ hx ↦ ⟨(le_rho_of_mem_of_lt ha ht.2.1).trans_lt hx.1, (hx.2.trans_le ht.2.2).le⟩

/-- Partition of `[a, b) \ 𝕋` as the union of open forward jump intervals `(t, 𝕋.sigma t)` over
`t ∈ 𝕋.rightScatteredSet ∩ [a, b)` when `a, b ∈ 𝕋`. -/
theorem Ico_diff_carrier_eq_biUnion {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    Set.Ico a b \ (𝕋 : Set ℝ) = ⋃ t ∈ 𝕋.rightScatteredSet ∩ Set.Ico a b, Set.Ioo t (𝕋.sigma t) := by
  ext x; simp only [Set.mem_sdiff, Set.mem_Ico, SetLike.mem_coe, Set.mem_iUnion,
    Set.mem_inter_iff, mem_rightScatteredSet_iff, isRightScattered_iff, Set.mem_Ioo, exists_prop]
  refine ⟨fun ⟨⟨hax, hxb⟩, hxT⟩ ↦ ?_, fun ⟨t, ⟨⟨_, _⟩, hat, htb⟩, htx, hxs⟩ ↦
    ⟨⟨(hat.trans_lt htx).le, hxs.trans_le (sigma_le_of_mem_of_lt hb htb)⟩,
      𝕋.notMem_of_lt_lt_sigma htx hxs⟩⟩
  have hax_lt : a < x := lt_of_le_of_ne hax fun h ↦ hxT (h ▸ ha)
  let t := 𝕋.rho x
  have htT : t ∈ 𝕋 := rho_mem_of_exists ⟨a, ha, hax_lt⟩
  have htx : t < x := lt_of_le_of_ne (𝕋.rho_le x) fun h ↦ hxT (h ▸ htT)
  have hxs : x < 𝕋.sigma t := by
    by_contra hle; push Not at hle
    have hex : ∃ s ∈ 𝕋, t < s := ⟨b, hb, htx.trans hxb⟩
    have hne : ({s | s ∈ 𝕋 ∧ t < s} : Set ℝ).Nonempty := hex
    rw [sigma_eq_sInf_of_exists hex] at hle
    obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne <| lt_of_le_of_ne hle fun h ↦
      hxT (h ▸ by have := sigma_mem htT; rwa [sigma_eq_sInf_of_exists hex] at this)
    exact not_lt_of_ge (le_rho_of_mem_of_lt hu.1 hux) hu.2
  exact ⟨t, ⟨⟨htT, htx.trans hxs⟩, le_rho_of_mem_of_lt ha hax_lt, htx.trans hxb⟩, htx, hxs⟩

/-- Partition of `(a, b] \ 𝕋` as the union of open backward jump intervals `(𝕋.rho t, t)` over
`t ∈ 𝕋.leftScatteredSet ∩ (a, b]` when `a, b ∈ 𝕋`. -/
theorem Ioc_diff_carrier_eq_biUnion {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    Set.Ioc a b \ (𝕋 : Set ℝ) = ⋃ t ∈ 𝕋.leftScatteredSet ∩ Set.Ioc a b, Set.Ioo (𝕋.rho t) t := by
  ext x; simp only [Set.mem_sdiff, Set.mem_Ioc, SetLike.mem_coe, Set.mem_iUnion,
    Set.mem_inter_iff, mem_leftScatteredSet_iff, isLeftScattered_iff, Set.mem_Ioo, exists_prop]
  refine ⟨fun ⟨⟨hax, hxb⟩, hxT⟩ ↦ ?_, fun ⟨t, ⟨⟨_, _⟩, hat, htb⟩, hrx, hxt⟩ ↦
    ⟨⟨(le_rho_of_mem_of_lt ha hat).trans_lt hrx, hxt.le.trans htb⟩,
      𝕋.notMem_of_rho_lt_lt hrx hxt⟩⟩
  have hxb_lt : x < b := lt_of_le_of_ne hxb fun h ↦ hxT (h ▸ hb)
  let t := 𝕋.sigma x
  have htT : t ∈ 𝕋 := sigma_mem_of_exists ⟨b, hb, hxb_lt⟩
  have hxt : x < t := lt_of_le_of_ne (𝕋.le_sigma x) fun h ↦ hxT (h.symm ▸ htT)
  have hrx : 𝕋.rho t < x := by
    by_contra hle; push Not at hle
    have hex : ∃ s ∈ 𝕋, s < t := ⟨a, ha, hax.trans hxt⟩
    have hne : ({s | s ∈ 𝕋 ∧ s < t} : Set ℝ).Nonempty := hex
    rw [rho_eq_sSup_of_exists hex] at hle
    obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hne <| lt_of_le_of_ne hle fun h ↦
      hxT (h.symm ▸ by have := rho_mem htT; rwa [rho_eq_sSup_of_exists hex] at this)
    exact not_lt_of_ge (sigma_le_of_mem_of_lt hu.1 hxu) hu.2
  exact ⟨t, ⟨⟨htT, hrx.trans hxt⟩, hax.trans hxt, sigma_le_of_mem_of_lt hb hxb_lt⟩, hrx, hxt⟩

/-- At most one right-scattered point of `𝕋` in `[a, b]` can jump strictly past `b`. -/
theorem eq_of_b_lt_sigma {𝕋 : TimeScale} {a b : ℝ} :
    ∀ {t₁ t₂}, t₁ ∈ 𝕋.rightScatteredSet ∩ Set.Icc a b →
      t₂ ∈ 𝕋.rightScatteredSet ∩ Set.Icc a b → b < 𝕋.sigma t₁ → b < 𝕋.sigma t₂ → t₁ = t₂ :=
  fun {t₁ t₂} ht₁ ht₂ hb₁ hb₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd ((sigma_le_of_mem_of_lt ht₂.1.1 hlt).trans ht₂.2.2) (not_le_of_gt hb₁)
    · rfl
    · exact absurd ((sigma_le_of_mem_of_lt ht₁.1.1 hgt).trans ht₁.2.2) (not_le_of_gt hb₂)

/-- At most one left-scattered point of `𝕋` in `[a, b]` can jump strictly below `a`. -/
theorem eq_of_rho_lt_a {𝕋 : TimeScale} {a b : ℝ} :
    ∀ {t₁ t₂}, t₁ ∈ 𝕋.leftScatteredSet ∩ Set.Icc a b →
      t₂ ∈ 𝕋.leftScatteredSet ∩ Set.Icc a b → 𝕋.rho t₁ < a → 𝕋.rho t₂ < a → t₁ = t₂ :=
  fun {t₁ t₂} ht₁ ht₂ ha₁ ha₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd (ht₁.2.1.trans (le_rho_of_mem_of_lt ht₁.1.1 hlt)) (not_le_of_gt ha₂)
    · rfl
    · exact absurd (ht₂.2.1.trans (le_rho_of_mem_of_lt ht₂.1.1 hgt)) (not_le_of_gt ha₁)
end PartitionAndCountability

/-! ### 4. Hilger Caps and Dynamic Derivatives -/

section HilgerCaps
variable (𝕋 : TimeScale)
/-- The upper Hilger cap $\mathbb{T}^\kappa$, consisting of points of `𝕋` that either are not the
maximum of `𝕋` or are left-dense. -/
@[expose] def kappaTop : Set ℝ := {t ∈ 𝕋 | (∃ s ∈ 𝕋, t < s) ∨ 𝕋.IsLeftDense t}

/-- The lower Hilger cap $\mathbb{T}_\kappa$, consisting of points of `𝕋` that either are not the
minimum of `𝕋` or are right-dense. -/
@[expose] def kappaBot : Set ℝ := {t ∈ 𝕋 | (∃ s ∈ 𝕋, s < t) ∨ 𝕋.IsRightDense t}
variable {𝕋}
@[simp, grind =] theorem mem_kappaTop_iff {t : ℝ} :
    t ∈ 𝕋.kappaTop ↔ t ∈ 𝕋 ∧ ((∃ s ∈ 𝕋, t < s) ∨ 𝕋.IsLeftDense t) := Iff.rfl

@[simp, grind =] theorem mem_kappaBot_iff {t : ℝ} :
    t ∈ 𝕋.kappaBot ↔ t ∈ 𝕋 ∧ ((∃ s ∈ 𝕋, s < t) ∨ 𝕋.IsRightDense t) := Iff.rfl

theorem kappaTop_subset_carrier : 𝕋.kappaTop ⊆ 𝕋 := fun _ h ↦ h.1

theorem kappaBot_subset_carrier : 𝕋.kappaBot ⊆ 𝕋 := fun _ h ↦ h.1

theorem IsRightScattered.mem_kappaTop {t : ℝ} (ht : 𝕋.IsRightScattered t) : t ∈ 𝕋.kappaTop :=
  ⟨ht.1, Or.inl (exists_lt_of_lt_sigma ht.2)⟩

theorem IsRightDense.mem_kappaTop {t : ℝ} (ht : 𝕋.IsRightDense t) : t ∈ 𝕋.kappaTop :=
  ⟨ht.1, Or.inl ht.2.1⟩

theorem IsLeftDense.mem_kappaTop {t : ℝ} (ht : 𝕋.IsLeftDense t) :
    t ∈ 𝕋.kappaTop := ⟨ht.1, Or.inr ht⟩

theorem IsLeftScattered.mem_kappaBot {t : ℝ} (ht : 𝕋.IsLeftScattered t) : t ∈ 𝕋.kappaBot :=
  ⟨ht.1, Or.inl (exists_lt_of_rho_lt ht.2)⟩

theorem IsLeftDense.mem_kappaBot {t : ℝ} (ht : 𝕋.IsLeftDense t) : t ∈ 𝕋.kappaBot :=
  ⟨ht.1, Or.inl ht.2.1⟩

theorem IsRightDense.mem_kappaBot {t : ℝ} (ht : 𝕋.IsRightDense t) :
    t ∈ 𝕋.kappaBot := ⟨ht.1, Or.inr ht⟩

/-- When `m` is a left-scattered maximum of `𝕋`, `𝕋.kappaTop = (𝕋 : Set ℝ) \ {m}`. -/
theorem kappaTop_eq_sdiff_singleton {m : ℝ} (hm_max : IsGreatest (𝕋 : Set ℝ) m)
    (hm_ls : 𝕋.IsLeftScattered m) : 𝕋.kappaTop = (𝕋 : Set ℝ) \ {m} := by
  ext t; simp only [mem_kappaTop_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun htm ↦ ?_⟩,
    fun ⟨ht, hne⟩ ↦ ⟨ht, Or.inl ⟨m, hm_max.1, lt_of_le_of_ne (hm_max.2 ht) hne⟩⟩⟩
  subst htm; exact h.elim (fun ⟨_, hs, hms⟩ ↦ not_lt_of_ge (hm_max.2 hs) hms)
    fun hld ↦ ne_of_lt hm_ls.2 hld.2.2

/-- When `m` is a right-scattered minimum of `𝕋`, `𝕋.kappaBot = (𝕋 : Set ℝ) \ {m}`. -/
theorem kappaBot_eq_sdiff_singleton {m : ℝ} (hm_min : IsLeast (𝕋 : Set ℝ) m)
    (hm_rs : 𝕋.IsRightScattered m) : 𝕋.kappaBot = (𝕋 : Set ℝ) \ {m} := by
  ext t; simp only [mem_kappaBot_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun htm ↦ ?_⟩,
    fun ⟨ht, hne⟩ ↦ ⟨ht, Or.inl ⟨m, hm_min.1, lt_of_le_of_ne (hm_min.2 ht) (Ne.symm hne)⟩⟩⟩
  subst htm; exact h.elim (fun ⟨_, hs, hsm⟩ ↦ not_lt_of_ge (hm_min.2 hs) hsm)
    fun hrd ↦ ne_of_gt hm_rs.2 hrd.2.2

private lemma exists_ne_of_nontrivial (𝕋 : TimeScale) [Nontrivial 𝕋] (t : ℝ) : ∃ s ∈ 𝕋, s ≠ t := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := ‹Nontrivial 𝕋›.exists_pair_ne
  exact if hut : u = t then ⟨v, hv, fun hvt ↦ huv (Subtype.ext (hut.trans hvt.symm))⟩
    else ⟨u, hu, hut⟩

/-- When `𝕋` is nontrivial and no greatest element is left-scattered, `𝕋.kappaTop = 𝕋`. -/
theorem kappaTop_eq_carrier (𝕋 : TimeScale) [Nontrivial 𝕋]
    (h : ∀ m ∈ 𝕋, IsGreatest (𝕋 : Set ℝ) m → ¬ 𝕋.IsLeftScattered m) : 𝕋.kappaTop = 𝕋 := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, ?_⟩⟩
  by_cases hex : ∃ s ∈ 𝕋, t < s; · exact Or.inl hex
  have hmax : IsGreatest (𝕋 : Set ℝ) t := ⟨ht, fun s hs ↦ not_lt.mp fun hts ↦ hex ⟨s, hs, hts⟩⟩
  obtain ⟨s, hs, hst⟩ := exists_ne_of_nontrivial 𝕋 t
  exact Or.inr ⟨ht, ⟨s, hs, lt_of_le_of_ne (hmax.2 hs) hst⟩,
    le_antisymm (𝕋.rho_le t) (not_lt.mp fun hr ↦ h t ht hmax ⟨ht, hr⟩)⟩

/-- When `𝕋` is nontrivial and no least element is right-scattered, `𝕋.kappaBot = 𝕋`. -/
theorem kappaBot_eq_carrier (𝕋 : TimeScale) [Nontrivial 𝕋]
    (h : ∀ m ∈ 𝕋, IsLeast (𝕋 : Set ℝ) m → ¬ 𝕋.IsRightScattered m) : 𝕋.kappaBot = 𝕋 := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, ?_⟩⟩
  by_cases hex : ∃ s ∈ 𝕋, s < t; · exact Or.inl hex
  have hmin : IsLeast (𝕋 : Set ℝ) t := ⟨ht, fun s hs ↦ not_lt.mp fun hst ↦ hex ⟨s, hs, hst⟩⟩
  obtain ⟨s, hs, hst⟩ := exists_ne_of_nontrivial 𝕋 t
  exact Or.inr ⟨ht, ⟨s, hs, lt_of_le_of_ne (hmin.2 hs) (Ne.symm hst)⟩,
    le_antisymm (not_lt.mp fun hs' ↦ h t ht hmin ⟨ht, hs'⟩) (𝕋.le_sigma t)⟩
end HilgerCaps

section DynamicDerivatives
/-- `f : ℝ → ℝ` has delta derivative `f'` at `t` on `𝕋` (`t ∈ 𝕋.kappaTop`). -/
@[expose] def HasDeltaDerivAt (𝕋 : TimeScale) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  t ∈ 𝕋.kappaTop ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
    |f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)| ≤ ε * |𝕋.sigma t - s|

/-- `f : ℝ → ℝ` has nabla derivative `f'` at `t` on `𝕋` (`t ∈ 𝕋.kappaBot`). -/
@[expose] def HasNablaDerivAt (𝕋 : TimeScale) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  t ∈ 𝕋.kappaBot ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
    |f (𝕋.rho t) - f s - f' * (𝕋.rho t - s)| ≤ ε * |𝕋.rho t - s|

/-- `f : ℝ → ℝ` has diamond-alpha derivative `f'` of weight `α` at `t` on `𝕋`
(`t ∈ 𝕋.kappaTop ∩ 𝕋.kappaBot`). -/
@[expose] def HasDiamondAlphaDerivAt (𝕋 : TimeScale) (α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  t ∈ 𝕋.kappaTop ∩ 𝕋.kappaBot ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
    |α * (f (𝕋.sigma t) - f s) * (𝕋.rho t - s) +
      (1 - α) * (f (𝕋.rho t) - f s) * (𝕋.sigma t - s) -
      f' * ((𝕋.sigma t - s) * (𝕋.rho t - s))| ≤ ε * |(𝕋.sigma t - s) * (𝕋.rho t - s)|

/-- The delta derivative `f^Δ(t)` of `f` at `t` on `𝕋`, defaulting to `0` if undefined. -/
@[expose] noncomputable def deltaDeriv (𝕋 : TimeScale) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  @dite _ (∃ f', 𝕋.HasDeltaDerivAt f f' t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- The nabla derivative `f^∇(t)` of `f` at `t` on `𝕋`, defaulting to `0` if undefined. -/
@[expose] noncomputable def nablaDeriv (𝕋 : TimeScale) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  @dite _ (∃ f', 𝕋.HasNablaDerivAt f f' t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- The diamond-alpha derivative `f^{⋄_α}(t)` of `f` at `t` on `𝕋`, defaulting to `0` if
undefined. -/
@[expose] noncomputable def diamondAlphaDeriv (𝕋 : TimeScale) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  @dite _ (∃ f', 𝕋.HasDiamondAlphaDerivAt α f f' t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem hasDeltaDerivAt_def (𝕋 : TimeScale) (f : ℝ → ℝ) (f' t : ℝ) :
    𝕋.HasDeltaDerivAt f f' t = (t ∈ 𝕋.kappaTop ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
      |f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)| ≤ ε * |𝕋.sigma t - s|) := rfl

theorem hasNablaDerivAt_def (𝕋 : TimeScale) (f : ℝ → ℝ) (f' t : ℝ) :
    𝕋.HasNablaDerivAt f f' t = (t ∈ 𝕋.kappaBot ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
      |f (𝕋.rho t) - f s - f' * (𝕋.rho t - s)| ≤ ε * |𝕋.rho t - s|) := rfl

theorem hasDiamondAlphaDerivAt_def (𝕋 : TimeScale) (α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) :
    𝕋.HasDiamondAlphaDerivAt α f f' t = (t ∈ 𝕋.kappaTop ∩ 𝕋.kappaBot ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
        |α * (f (𝕋.sigma t) - f s) * (𝕋.rho t - s) +
          (1 - α) * (f (𝕋.rho t) - f s) * (𝕋.sigma t - s) -
          f' * ((𝕋.sigma t - s) * (𝕋.rho t - s))| ≤
          ε * |(𝕋.sigma t - s) * (𝕋.rho t - s)|) := rfl

theorem HasDeltaDerivAt.mem_kappaTop {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDeltaDerivAt f f' t) : t ∈ 𝕋.kappaTop := h.1

theorem HasNablaDerivAt.mem_kappaBot {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasNablaDerivAt f f' t) : t ∈ 𝕋.kappaBot := h.1

theorem HasDiamondAlphaDerivAt.mem_kappaTop {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDiamondAlphaDerivAt α f f' t) : t ∈ 𝕋.kappaTop := h.1.1

theorem HasDiamondAlphaDerivAt.mem_kappaBot {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDiamondAlphaDerivAt α f f' t) : t ∈ 𝕋.kappaBot := h.1.2

private lemma exists_mem_abs_sub_lt_sigma_ne {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop)
    (δ : ℝ) (hδ : 0 < δ) : ∃ s ∈ 𝕋, |s - t| < δ ∧ 𝕋.sigma t - s ≠ 0 := by
  by_cases hrs : t < 𝕋.sigma t; · exact ⟨t, ht.1, by simp [hδ], sub_ne_zero.mpr hrs.ne'⟩
  have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)
  rcases ht.2 with hex | hld
  · obtain ⟨s, hs, hts, _⟩ := (isRightDense_iff_forall_exists.mp ⟨ht.1, hex, hsig⟩).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_pos (sub_pos.mpr hts)]; linarith,
      by rw [hsig, sub_ne_zero]; exact hts.ne⟩
  · obtain ⟨s, hs, _, hst⟩ := (isLeftDense_iff_forall_exists.mp hld).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_neg (sub_neg.mpr hst)]; linarith,
      by rw [hsig, sub_ne_zero]; exact hst.ne'⟩

private lemma exists_mem_abs_sub_lt_rho_ne {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaBot)
    (δ : ℝ) (hδ : 0 < δ) : ∃ s ∈ 𝕋, |s - t| < δ ∧ 𝕋.rho t - s ≠ 0 := by
  by_cases hls : 𝕋.rho t < t; · exact ⟨t, ht.1, by simp [hδ], sub_ne_zero.mpr hls.ne⟩
  have hrho : 𝕋.rho t = t := le_antisymm (𝕋.rho_le t) (not_lt.mp hls)
  rcases ht.2 with hex | hrd
  · obtain ⟨s, hs, _, hst⟩ := (isLeftDense_iff_forall_exists.mp ⟨ht.1, hex, hrho⟩).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_neg (sub_neg.mpr hst)]; linarith,
      by rw [hrho, sub_ne_zero]; exact hst.ne'⟩
  · obtain ⟨s, hs, hts, _⟩ := (isRightDense_iff_forall_exists.mp hrd).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_pos (sub_pos.mpr hts)]; linarith,
      by rw [hrho, sub_ne_zero]; exact hts.ne⟩

private lemma exists_mem_abs_sub_lt_sigma_rho_ne {𝕋 : TimeScale} {t : ℝ}
    (ht : t ∈ 𝕋.kappaTop ∩ 𝕋.kappaBot) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ∈ 𝕋, |s - t| < δ ∧ (𝕋.sigma t - s) * (𝕋.rho t - s) ≠ 0 := by
  by_cases hrs : t < 𝕋.sigma t
  · by_cases hls : 𝕋.rho t < t
    · exact ⟨t, ht.1.1, by simp [hδ],
        mul_ne_zero (sub_ne_zero.mpr hrs.ne') (sub_ne_zero.mpr hls.ne)⟩
    · have hrho : 𝕋.rho t = t := le_antisymm (𝕋.rho_le t) (not_lt.mp hls)
      have hex := ht.2.2.elim id fun hrd ↦ absurd hrs (not_lt_of_ge hrd.2.2.le)
      obtain ⟨s, hs, _, hst⟩ := (isLeftDense_iff_forall_exists.mp ⟨ht.1.1, hex, hrho⟩).2 δ hδ
      exact ⟨s, hs, by rw [abs_of_neg (sub_neg.mpr hst)]; linarith, mul_ne_zero
        (sub_ne_zero.mpr (hst.trans hrs).ne') (by rw [hrho, sub_ne_zero]; exact hst.ne')⟩
  · have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)
    by_cases hls : 𝕋.rho t < t
    · have hex := ht.1.2.elim id fun hld ↦ absurd hls (not_lt_of_ge hld.2.2.ge)
      obtain ⟨s, hs, hts, _⟩ := (isRightDense_iff_forall_exists.mp ⟨ht.1.1, hex, hsig⟩).2 δ hδ
      exact ⟨s, hs, by rw [abs_of_pos (sub_pos.mpr hts)]; linarith,
        mul_ne_zero (by rw [hsig, sub_ne_zero]; exact hts.ne) (sub_ne_zero.mpr (hls.trans hts).ne)⟩
    · obtain ⟨s, hs, hsδ, hne⟩ := exists_mem_abs_sub_lt_sigma_ne ht.1 δ hδ
      exact ⟨s, hs, hsδ,
        mul_ne_zero hne (by rw [le_antisymm (𝕋.rho_le t) (not_lt.mp hls), ← hsig]; exact hne)⟩

private lemma eq_of_approx_mul_le {𝕋 : TimeScale} {t f₁' f₂' : ℝ} {val diff : ℝ → ℝ}
    (hwit : ∀ δ > 0, ∃ s ∈ 𝕋, |s - t| < δ ∧ diff s ≠ 0)
    (h₁ : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → |val s - f₁' * diff s| ≤ ε * |diff s|)
    (h₂ : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → |val s - f₂' * diff s| ≤ ε * |diff s|) :
    f₁' = f₂' := by
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂ (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hsδ, hdiff⟩ := hwit (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have h1 := hb₁ s hs (lt_of_lt_of_le hsδ (min_le_left _ _))
  have h2 := hb₂ s hs (lt_of_lt_of_le hsδ (min_le_right _ _))
  refine le_of_mul_le_mul_right ?_ (abs_pos.mpr hdiff)
  rw [← abs_mul, sub_mul, show f₁' * diff s - f₂' * diff s =
    (val s - f₂' * diff s) - (val s - f₁' * diff s) from by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Uniqueness of the delta derivative on `𝕋.kappaTop`. -/
theorem HasDeltaDerivAt.eq {𝕋 : TimeScale} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : 𝕋.HasDeltaDerivAt f f₁' t) (h₂ : 𝕋.HasDeltaDerivAt f f₂' t) : f₁' = f₂' :=
  eq_of_approx_mul_le (exists_mem_abs_sub_lt_sigma_ne h₁.1) h₁.2 h₂.2

/-- Uniqueness of the nabla derivative on `𝕋.kappaBot`. -/
theorem HasNablaDerivAt.eq {𝕋 : TimeScale} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : 𝕋.HasNablaDerivAt f f₁' t) (h₂ : 𝕋.HasNablaDerivAt f f₂' t) : f₁' = f₂' :=
  eq_of_approx_mul_le (exists_mem_abs_sub_lt_rho_ne h₁.1) h₁.2 h₂.2

/-- Uniqueness of the diamond-alpha derivative on `𝕋.kappaTop ∩ 𝕋.kappaBot`. -/
theorem HasDiamondAlphaDerivAt.eq {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : 𝕋.HasDiamondAlphaDerivAt α f f₁' t) (h₂ : 𝕋.HasDiamondAlphaDerivAt α f f₂' t) :
    f₁' = f₂' := eq_of_approx_mul_le (exists_mem_abs_sub_lt_sigma_rho_ne h₁.1) h₁.2 h₂.2

private lemma choose_eq_of_unique {P : ℝ → Prop} {x : ℝ} (hx : P x)
    (huniq : ∀ y, P y → y = x) :
    @dite _ (∃ y, P y) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) =
      x := by
  have hex : ∃ y, P y := ⟨x, hx⟩; rw [dite_eq_left hex]; exact huniq _ (Classical.choose_spec hex)

/-- If `𝕋.HasDeltaDerivAt f f' t`, then `𝕋.deltaDeriv f t = f'`. -/
theorem HasDeltaDerivAt.deltaDeriv {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDeltaDerivAt f f' t) : 𝕋.deltaDeriv f t = f' :=
  choose_eq_of_unique h fun _ hg ↦ hg.eq h

/-- If `𝕋.HasNablaDerivAt f f' t`, then `𝕋.nablaDeriv f t = f'`. -/
theorem HasNablaDerivAt.nablaDeriv {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasNablaDerivAt f f' t) : 𝕋.nablaDeriv f t = f' :=
  choose_eq_of_unique h fun _ hg ↦ hg.eq h

/-- If `𝕋.HasDiamondAlphaDerivAt α f f' t`, then `𝕋.diamondAlphaDeriv α f t = f'`. -/
theorem HasDiamondAlphaDerivAt.diamondAlphaDeriv {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDiamondAlphaDerivAt α f f' t) : 𝕋.diamondAlphaDeriv α f t = f' :=
  choose_eq_of_unique h fun _ hg ↦ hg.eq h

theorem deltaDeriv_eq_zero_of_not_exists {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ ∃ f', 𝕋.HasDeltaDerivAt f f' t) : 𝕋.deltaDeriv f t = 0 := dite_eq_right h

theorem nablaDeriv_eq_zero_of_not_exists {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ ∃ f', 𝕋.HasNablaDerivAt f f' t) : 𝕋.nablaDeriv f t = 0 := dite_eq_right h

theorem diamondAlphaDeriv_eq_zero_of_not_exists {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ ∃ f', 𝕋.HasDiamondAlphaDerivAt α f f' t) :
    𝕋.diamondAlphaDeriv α f t = 0 := dite_eq_right h

theorem deltaDeriv_eq_zero_of_notMem_kappaTop {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ 𝕋.kappaTop) : 𝕋.deltaDeriv f t = 0 :=
  deltaDeriv_eq_zero_of_not_exists fun ⟨_, h⟩ ↦ ht h.1

theorem nablaDeriv_eq_zero_of_notMem_kappaBot {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ 𝕋.kappaBot) : 𝕋.nablaDeriv f t = 0 :=
  nablaDeriv_eq_zero_of_not_exists fun ⟨_, h⟩ ↦ ht h.1

private lemma jump_val_eq_of_approx {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t j : ℝ} (ht : t ∈ 𝕋)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → |f j - f s - f' * (j - s)| ≤ ε * |j - s|) :
    f j - f t = f' * (j - t) := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _)
  obtain ⟨δ, hδ, hb⟩ := h (η / (|j - t| + 1)) (div_pos hη (by positivity))
  calc |f j - f t - f' * (j - t)| ≤ η / (|j - t| + 1) * |j - t| := hb t ht (by simp [hδ])
    _ ≤ 0 + η := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg (j - t)]

private lemma continuousWithinAt_of_jump_approx {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t j : ℝ}
    (ht : t ∈ 𝕋)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → |f j - f s - f' * (j - s)| ≤ ε * |j - s|) :
    ContinuousWithinAt f (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hjt_eq := jump_val_eq_of_approx ht h
  obtain ⟨δ₁, hδ₁, hbound⟩ := h (ε / (2 * (|j - t| + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ (min 1 (ε / (2 * (|f'| + 1)))),
    lt_min hδ₁ (lt_min one_pos (div_pos hε (by positivity))), fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hs_one : |s - t| < 1 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hj_le : |j - s| < |j - t| + 1 := by linarith [abs_sub_le j t s, abs_sub_comm t s]
  calc |f s - f t| ≤ |f j - f s - f' * (j - s)| + |f'| * |s - t| := by
        rw [show f s - f t = -(f j - f s - f' * (j - s)) + f' * (s - t) by
          linear_combination hjt_eq]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul])
    _ < ε / (2 * (|j - t| + 1)) * (|j - t| + 1) + (|f'| + 1) * (ε / (2 * (|f'| + 1))) :=
        add_lt_add_of_le_of_lt ((hbound s hs (lt_of_lt_of_le hdist (min_le_left _ _))).trans
          (mul_le_mul_of_nonneg_left hj_le.le (by positivity)))
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (abs_nonneg _)) (mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist
              ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)))
    _ = ε := by field_simp; ring

/-- Delta-differentiability at `t` implies continuity within `𝕋` at `t`. -/
theorem HasDeltaDerivAt.continuousWithinAt {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasDeltaDerivAt f f' t) : ContinuousWithinAt f (𝕋 : Set ℝ) t :=
  continuousWithinAt_of_jump_approx h.1.1 h.2

/-- Nabla-differentiability at `t` implies continuity within `𝕋` at `t`. -/
theorem HasNablaDerivAt.continuousWithinAt {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (h : 𝕋.HasNablaDerivAt f f' t) : ContinuousWithinAt f (𝕋 : Set ℝ) t :=
  continuousWithinAt_of_jump_approx h.1.1 h.2

private lemma hasJumpDerivAt_iff_of_scattered {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t j : ℝ}
    (ht : t ∈ 𝕋) (hj_ne : j ≠ t) (hgap : ∀ s ∈ 𝕋, |s - t| < |j - t| → |j - t| ≤ |j - s|) :
    (∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → |f j - f s - f' * (j - s)| ≤ ε * |j - s|) ↔
      ContinuousWithinAt f (𝕋 : Set ℝ) t ∧ f' = (f j - f t) / (j - t) := by
  have hpos : 0 < |j - t| := abs_pos.mpr (sub_ne_zero.mpr hj_ne)
  refine ⟨fun h ↦ ⟨continuousWithinAt_of_jump_approx ht h,
    (eq_div_iff (sub_ne_zero.mpr hj_ne)).mpr (jump_val_eq_of_approx ht h).symm⟩, ?_⟩
  rintro ⟨hc, rfl⟩ ε hε; set q := (f j - f t) / (j - t)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.mp hc (ε * |j - t| / 2) (by positivity)
  refine ⟨min |j - t| (min δ₁ (ε * |j - t| / (2 * (|q| + 1)))),
    lt_min hpos (lt_min hδ₁ (div_pos (mul_pos hε hpos) (by positivity))), fun s hs hdist ↦ ?_⟩
  have hfc : |f t - f s| < ε * |j - t| / 2 := by
    rw [abs_sub_comm, ← Real.dist_eq]; refine hcont hs ?_
    rw [Real.dist_eq]; exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hq_id : f j - f t = q * (j - t) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hj_ne)).symm
  calc |f j - f s - q * (j - s)| ≤ |f t - f s| + |q| * |s - t| := by
        rw [show f j - f s - q * (j - s) = (f t - f s) - q * (t - s) by linear_combination hq_id]
        exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_sub_comm t s])
    _ ≤ ε * |j - t| / 2 + (|q| + 1) * (ε * |j - t| / (2 * (|q| + 1))) :=
        add_le_add hfc.le ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hdist
          ((min_le_right _ _).trans (min_le_right _ _))).le (by positivity)))
    _ ≤ ε * |j - s| := by
        rw [show ε * |j - t| / 2 + (|q| + 1) * (ε * |j - t| / (2 * (|q| + 1))) = ε * |j - t|
          by field_simp; ring]
        exact mul_le_mul_of_nonneg_left (hgap s hs (lt_of_lt_of_le hdist (min_le_left _ _))) hε.le

/-- At a right-scattered point, `HasDeltaDerivAt` is equivalent to continuity within `𝕋` at `t`
together with `f' = (f (𝕋.sigma t) - f t) / 𝕋.mu t`. -/
theorem hasDeltaDerivAt_iff_of_isRightScattered {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : 𝕋.IsRightScattered t) :
    𝕋.HasDeltaDerivAt f f' t ↔
      ContinuousWithinAt f (𝕋 : Set ℝ) t ∧ f' = (f (𝕋.sigma t) - f t) / 𝕋.mu t := by
  have hiff := hasJumpDerivAt_iff_of_scattered (f := f) (f' := f') ht.1 ht.2.ne' fun s hs hlt ↦ by
    have hs_le : s ≤ t := not_lt.mp fun hts ↦ not_lt_of_ge (sigma_le_of_mem_of_lt hs hts) <| by
      rw [abs_of_pos (sub_pos.mpr ht.2), abs_of_pos (sub_pos.mpr hts)] at hlt; linarith
    rw [abs_of_pos (sub_pos.mpr ht.2), abs_of_nonneg (by linarith [ht.2])]; linarith
  rw [hasDeltaDerivAt_def, mu_def, hiff]; exact and_iff_right ht.mem_kappaTop

/-- At a left-scattered point, `HasNablaDerivAt` is equivalent to continuity within `𝕋` at `t`
together with `f' = (f t - f (𝕋.rho t)) / 𝕋.nu t`. -/
theorem hasNablaDerivAt_iff_of_isLeftScattered {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : 𝕋.IsLeftScattered t) :
    𝕋.HasNablaDerivAt f f' t ↔
      ContinuousWithinAt f (𝕋 : Set ℝ) t ∧ f' = (f t - f (𝕋.rho t)) / 𝕋.nu t := by
  have hiff := hasJumpDerivAt_iff_of_scattered (f := f) (f' := f') ht.1 ht.2.ne fun s hs hlt ↦ by
    have hs_ge : t ≤ s := not_lt.mp fun hst ↦ not_lt_of_ge (le_rho_of_mem_of_lt hs hst) <| by
      rw [abs_of_neg (sub_neg.mpr ht.2), abs_of_neg (sub_neg.mpr hst)] at hlt; linarith
    rw [abs_of_neg (sub_neg.mpr ht.2), abs_of_nonpos (by linarith [ht.2])]; linarith
  rw [hasNablaDerivAt_def, hiff, show (f (𝕋.rho t) - f t) / (𝕋.rho t - t) =
    (f t - f (𝕋.rho t)) / 𝕋.nu t by rw [nu_def, ← neg_sub (f t), ← neg_sub t _, neg_div_neg_eq]]
  exact and_iff_right ht.mem_kappaBot

/-- Scattered evaluation of `𝕋.deltaDeriv` for functions continuous within `𝕋` at `t`. -/
theorem deltaDeriv_of_isRightScattered {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : 𝕋.IsRightScattered t) (hc : ContinuousWithinAt f (𝕋 : Set ℝ) t) :
    𝕋.deltaDeriv f t = (f (𝕋.sigma t) - f t) / 𝕋.mu t :=
  ((hasDeltaDerivAt_iff_of_isRightScattered ht).mpr ⟨hc, rfl⟩).deltaDeriv

/-- Scattered evaluation of `𝕋.nablaDeriv` for functions continuous within `𝕋` at `t`. -/
theorem nablaDeriv_of_isLeftScattered {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : 𝕋.IsLeftScattered t) (hc : ContinuousWithinAt f (𝕋 : Set ℝ) t) :
    𝕋.nablaDeriv f t = (f t - f (𝕋.rho t)) / 𝕋.nu t :=
  ((hasNablaDerivAt_iff_of_isLeftScattered ht).mpr ⟨hc, rfl⟩).nablaDeriv

private lemma continuousWithinAt_of_not_isRightDense_of_not_isLeftDense {𝕋 : TimeScale}
    {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ 𝕋) (hnr : ¬ 𝕋.IsRightDense t) (hnl : ¬ 𝕋.IsLeftDense t) :
    ContinuousWithinAt f (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δr, hδr, hr⟩ : ∃ δr > 0, ∀ s ∈ 𝕋, t < s → t + δr ≤ s := by
    by_cases hrs : t < 𝕋.sigma t
    · exact ⟨𝕋.mu t, sub_pos.mpr hrs,
        fun s hs hts ↦ by rw [mu_def]; linarith [sigma_le_of_mem_of_lt hs hts]⟩
    · exact ⟨1, zero_lt_one, fun s hs hts ↦
        absurd ⟨ht, ⟨s, hs, hts⟩, le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)⟩ hnr⟩
  obtain ⟨δl, hδl, hl⟩ : ∃ δl > 0, ∀ s ∈ 𝕋, s < t → s ≤ t - δl := by
    by_cases hls : 𝕋.rho t < t
    · exact ⟨𝕋.nu t, sub_pos.mpr hls,
        fun s hs hst ↦ by rw [nu_def]; linarith [le_rho_of_mem_of_lt hs hst]⟩
    · exact ⟨1, zero_lt_one, fun s hs hst ↦
        absurd ⟨ht, ⟨s, hs, hst⟩, le_antisymm (𝕋.rho_le t) (not_lt.mp hls)⟩ hnl⟩
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases lt_trichotomy s t with hst | rfl | hts
  · have := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [abs_of_neg (sub_neg.mpr hst), neg_sub] at this; linarith [hl s hs hst]
  · simpa using hε
  · have := lt_of_lt_of_le hdist (min_le_left _ _)
    rw [abs_of_pos (sub_pos.mpr hts)] at this; linarith [hr s hs hts]

/-- At an isolated right-scattered point, `𝕋.deltaDeriv f t` equals `(f (𝕋.sigma t) - f t) / 𝕋.mu t`
without any continuity hypothesis. -/
theorem deltaDeriv_of_isRightScattered_of_not_isLeftDense {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : 𝕋.IsRightScattered t) (hnl : ¬ 𝕋.IsLeftDense t) :
    𝕋.deltaDeriv f t = (f (𝕋.sigma t) - f t) / 𝕋.mu t :=
  deltaDeriv_of_isRightScattered ht <| continuousWithinAt_of_not_isRightDense_of_not_isLeftDense
    ht.1 (fun hrd ↦ ne_of_gt ht.2 hrd.2.2) hnl

/-- At an isolated left-scattered point, `𝕋.nablaDeriv f t` equals `(f t - f (𝕋.rho t)) / 𝕋.nu t`
without any continuity hypothesis. -/
theorem nablaDeriv_of_isLeftScattered_of_not_isRightDense {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : 𝕋.IsLeftScattered t) (hnr : ¬ 𝕋.IsRightDense t) :
    𝕋.nablaDeriv f t = (f t - f (𝕋.rho t)) / 𝕋.nu t :=
  nablaDeriv_of_isLeftScattered ht <| continuousWithinAt_of_not_isRightDense_of_not_isLeftDense
    ht.1 hnr (fun hld ↦ ne_of_lt ht.2 hld.2.2)

private lemma hasDerivWithinAt_iff_eps_delta {s : Set ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasDerivWithinAt f f' s t ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u ∈ s, |u - t| < δ → |f t - f u - f' * (t - u)| ≤ ε * |t - u| := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  refine forall₂_congr fun ε _ ↦ ?_; rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  have hnorm : ∀ u : ℝ, (‖f u - f t - (u - t) • f'‖ ≤ ε * ‖u - t‖) ↔
      |f t - f u - f' * (t - u)| ≤ ε * |t - u| := fun u ↦ by
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rw [abs_sub_comm u t, show |f u - f t - (u - t) * f'| = |f t - f u - f' * (t - u)| from by
      rw [← abs_neg]; congr 1; ring]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun u hu hlt ↦ (hnorm u).mp (h ⟨by
      rwa [Metric.mem_ball, Real.dist_eq], hu⟩)⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun u hu ↦ by
      rw [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq] at hu
      exact (hnorm u).mpr (h u hu.2 hu.1)⟩⟩

/-- Equivalence between `HasDeltaDerivAt` and `HasDerivWithinAt` on `𝕋` when `t ∈ 𝕋.kappaTop`
and `𝕋.sigma t = t`. -/
theorem hasDeltaDerivAt_iff_hasDerivWithinAt {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ 𝕋.kappaTop) (hs : 𝕋.sigma t = t) :
    𝕋.HasDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t := by
  rw [hasDeltaDerivAt_def, hs, hasDerivWithinAt_iff_eps_delta]; exact and_iff_right ht

/-- Equivalence between `HasNablaDerivAt` and `HasDerivWithinAt` on `𝕋` when `t ∈ 𝕋.kappaBot`
and `𝕋.rho t = t`. -/
theorem hasNablaDerivAt_iff_hasDerivWithinAt {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ 𝕋.kappaBot) (hr : 𝕋.rho t = t) :
    𝕋.HasNablaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t := by
  rw [hasNablaDerivAt_def, hr, hasDerivWithinAt_iff_eps_delta]; exact and_iff_right ht

private lemma derivWithin_eq_of_iff {P : ℝ → Prop} (huniq : ∀ a b, P a → P b → a = b)
    {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hiff : ∀ f', P f' ↔ HasDerivWithinAt f f' s t) :
    @dite _ (∃ f', P f') (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) =
      derivWithin f s t := by
  by_cases hd : DifferentiableWithinAt ℝ f s t
  · exact choose_eq_of_unique ((hiff _).mpr hd.hasDerivWithinAt) fun g' hg ↦
      huniq g' _ hg ((hiff _).mpr hd.hasDerivWithinAt)
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
    exact dite_eq_right fun ⟨_, h⟩ ↦ hd ((hiff _).mp h).differentiableWithinAt

/-- When `t ∈ 𝕋.kappaTop` and `𝕋.sigma t = t`, `𝕋.deltaDeriv f t = derivWithin f (𝕋 : Set ℝ) t`. -/
theorem deltaDeriv_eq_derivWithin_of_sigma_eq {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ 𝕋.kappaTop) (hs : 𝕋.sigma t = t) :
    𝕋.deltaDeriv f t = derivWithin f (𝕋 : Set ℝ) t :=
  derivWithin_eq_of_iff (fun _ _ ↦ HasDeltaDerivAt.eq)
    fun _ ↦ hasDeltaDerivAt_iff_hasDerivWithinAt ht hs

/-- When `t ∈ 𝕋.kappaBot` and `𝕋.rho t = t`, `𝕋.nablaDeriv f t = derivWithin f (𝕋 : Set ℝ) t`. -/
theorem nablaDeriv_eq_derivWithin_of_rho_eq {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ 𝕋.kappaBot) (hr : 𝕋.rho t = t) :
    𝕋.nablaDeriv f t = derivWithin f (𝕋 : Set ℝ) t :=
  derivWithin_eq_of_iff (fun _ _ ↦ HasNablaDerivAt.eq)
    fun _ ↦ hasNablaDerivAt_iff_hasDerivWithinAt ht hr

/-- At a right-dense point `t`, `HasDeltaDerivAt` coincides with `HasDerivWithinAt` on `𝕋`. -/
theorem hasDeltaDerivAt_of_isRightDense {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : 𝕋.IsRightDense t) : 𝕋.HasDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t :=
  hasDeltaDerivAt_iff_hasDerivWithinAt ht.mem_kappaTop ht.sigma_eq

/-- At a left-dense point `t`, `HasNablaDerivAt` coincides with `HasDerivWithinAt` on `𝕋`. -/
theorem hasNablaDerivAt_of_isLeftDense {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : 𝕋.IsLeftDense t) : 𝕋.HasNablaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t :=
  hasNablaDerivAt_iff_hasDerivWithinAt ht.mem_kappaBot ht.rho_eq

/-- Convex combination characterization of `HasDiamondAlphaDerivAt`. -/
theorem HasDiamondAlphaDerivAt.of_hasDeltaDerivAt_of_hasNablaDerivAt {𝕋 : TimeScale} {α : ℝ}
    {f : ℝ → ℝ} {fD fN t : ℝ} (hD : 𝕋.HasDeltaDerivAt f fD t) (hN : 𝕋.HasNablaDerivAt f fN t) :
    𝕋.HasDiamondAlphaDerivAt α f (α * fD + (1 - α) * fN) t := by
  refine ⟨⟨hD.1, hN.1⟩, fun ε hε ↦ ?_⟩
  let M : ℝ := |α| + |1 - α| + 1; have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hD.2 (ε / M) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hN.2 (ε / M) (div_pos hε hM)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hb₁ s hs (lt_of_lt_of_le hdist (min_le_left _ _))) (abs_nonneg α)) (abs_nonneg (𝕋.rho t - s))
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hb₂ s hs (lt_of_lt_of_le hdist (min_le_right _ _))) (abs_nonneg (1 - α)))
    (abs_nonneg (𝕋.sigma t - s))
  have hid : α * (f (𝕋.sigma t) - f s) * (𝕋.rho t - s) + (1 - α) * (f (𝕋.rho t) - f s) *
      (𝕋.sigma t - s) - (α * fD + (1 - α) * fN) * ((𝕋.sigma t - s) * (𝕋.rho t - s)) =
      α * (f (𝕋.sigma t) - f s - fD * (𝕋.sigma t - s)) * (𝕋.rho t - s) +
        (1 - α) * (f (𝕋.rho t) - f s - fN * (𝕋.rho t - s)) * (𝕋.sigma t - s) := by ring
  calc |α * (f (𝕋.sigma t) - f s) * (𝕋.rho t - s) + (1 - α) * (f (𝕋.rho t) - f s) *
        (𝕋.sigma t - s) - (α * fD + (1 - α) * fN) * ((𝕋.sigma t - s) * (𝕋.rho t - s))|
      ≤ |α| * |f (𝕋.sigma t) - f s - fD * (𝕋.sigma t - s)| * |𝕋.rho t - s| +
        |1 - α| * |f (𝕋.rho t) - f s - fN * (𝕋.rho t - s)| * |𝕋.sigma t - s| := by
        rw [hid]; exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
    _ ≤ M * (ε / M) * |(𝕋.sigma t - s) * (𝕋.rho t - s)| := (add_le_add ha hb).trans <| by
        rw [show |α| * (ε / M * |𝕋.sigma t - s|) * |𝕋.rho t - s| +
            |1 - α| * (ε / M * |𝕋.rho t - s|) * |𝕋.sigma t - s| =
          (|α| + |1 - α|) * (ε / M) * |(𝕋.sigma t - s) * (𝕋.rho t - s)| by rw [abs_mul]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp [M]; linarith) (by positivity)) (abs_nonneg _)
    _ = ε * |(𝕋.sigma t - s) * (𝕋.rho t - s)| := by rw [mul_div_cancel₀ _ hM.ne']

/-- When `f` is both delta- and nabla-differentiable at `t`, the diamond-alpha derivative equals
`α * 𝕋.deltaDeriv f t + (1 - α) * 𝕋.nablaDeriv f t`. -/
theorem diamondAlphaDeriv_eq_add {𝕋 : TimeScale} {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hD : ∃ fD, 𝕋.HasDeltaDerivAt f fD t) (hN : ∃ fN, 𝕋.HasNablaDerivAt f fN t) :
    𝕋.diamondAlphaDeriv α f t = α * 𝕋.deltaDeriv f t + (1 - α) * 𝕋.nablaDeriv f t := by
  rcases hD with ⟨fD, hD'⟩; rcases hN with ⟨fN, hN'⟩
  rw [hD'.deltaDeriv, hN'.nablaDeriv]
  exact (HasDiamondAlphaDerivAt.of_hasDeltaDerivAt_of_hasNablaDerivAt hD' hN').diamondAlphaDeriv
end DynamicDerivatives

/-! ### 5. Canonical Time Scales and Separation Witnesses -/

section CanonicalInstances
/-- The continuous real time scale $\mathbb{R}$. -/
@[expose] def real : TimeScale := ⟨Set.univ, Set.univ_nonempty, isClosed_univ⟩

@[simp] theorem coe_real : (TimeScale.real : Set ℝ) = Set.univ := rfl

@[simp] theorem mem_real (t : ℝ) : t ∈ TimeScale.real := trivial

@[simp] theorem real_sigma (t : ℝ) : TimeScale.real.sigma t = t := by
  rw [sigma_eq_sInf_of_exists ⟨t + 1, mem_real _, lt_add_one t⟩,
    show {s | s ∈ TimeScale.real ∧ t < s} = Set.Ioi t by ext s; simp, csInf_Ioi]

@[simp] theorem real_rho (t : ℝ) : TimeScale.real.rho t = t := by
  rw [rho_eq_sSup_of_exists ⟨t - 1, mem_real _, sub_one_lt t⟩,
    show {s | s ∈ TimeScale.real ∧ s < t} = Set.Iio t by ext s; simp, csSup_Iio]

@[simp] theorem real_mu (t : ℝ) : TimeScale.real.mu t = 0 := by rw [mu_def, real_sigma, sub_self]

@[simp] theorem real_nu (t : ℝ) : TimeScale.real.nu t = 0 := by rw [nu_def, real_rho, sub_self]

@[simp] theorem real_rightScatteredSet : TimeScale.real.rightScatteredSet = ∅ := by ext t; simp

@[simp] theorem real_leftScatteredSet : TimeScale.real.leftScatteredSet = ∅ := by ext t; simp

@[simp] theorem real_kappaTop : TimeScale.real.kappaTop = Set.univ := by
  ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, Or.inl ⟨t + 1, trivial, lt_add_one t⟩⟩⟩

@[simp] theorem real_kappaBot : TimeScale.real.kappaBot = Set.univ := by
  ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, Or.inl ⟨t - 1, trivial, sub_one_lt t⟩⟩⟩

/-- On `TimeScale.real`, `HasDeltaDerivAt` is equivalent to Mathlib's `HasDerivAt`. -/
theorem hasDeltaDerivAt_real_iff {f : ℝ → ℝ} {f' t : ℝ} :
    TimeScale.real.HasDeltaDerivAt f f' t ↔ HasDerivAt f f' t := by
  rw [hasDeltaDerivAt_iff_hasDerivWithinAt (by simp) (real_sigma t), coe_real,
    hasDerivWithinAt_univ]

/-- On `TimeScale.real`, `HasNablaDerivAt` is equivalent to Mathlib's `HasDerivAt`. -/
theorem hasNablaDerivAt_real_iff {f : ℝ → ℝ} {f' t : ℝ} :
    TimeScale.real.HasNablaDerivAt f f' t ↔ HasDerivAt f f' t := by
  rw [hasNablaDerivAt_iff_hasDerivWithinAt (by simp) (real_rho t), coe_real, hasDerivWithinAt_univ]

/-- On `TimeScale.real`, `deltaDeriv` equals Mathlib's `deriv`. -/
theorem deltaDeriv_real_eq (f : ℝ → ℝ) (t : ℝ) : TimeScale.real.deltaDeriv f t = deriv f t := by
  rw [deltaDeriv_eq_derivWithin_of_sigma_eq (by simp) (real_sigma t), coe_real, derivWithin_univ]

/-- On `TimeScale.real`, `nablaDeriv` equals Mathlib's `deriv`. -/
theorem nablaDeriv_real_eq (f : ℝ → ℝ) (t : ℝ) : TimeScale.real.nablaDeriv f t = deriv f t := by
  rw [nablaDeriv_eq_derivWithin_of_rho_eq (by simp) (real_rho t), coe_real, derivWithin_univ]

/-- The discrete integer time scale $\mathbb{Z} \subset \mathbb{R}$. -/
@[expose] def int : TimeScale := ⟨Set.range (Int.cast : ℤ → ℝ), ⟨0, 0, Int.cast_zero⟩,
  Real.isClosed_range_intCast⟩

theorem mem_int_iff {t : ℝ} : t ∈ TimeScale.int ↔ ∃ n : ℤ, (n : ℝ) = t := Iff.rfl

@[simp] theorem intCast_mem_int (n : ℤ) : (n : ℝ) ∈ TimeScale.int := ⟨n, rfl⟩

@[simp] theorem int_sigma (n : ℤ) : TimeScale.int.sigma (n : ℝ) = (n : ℝ) + 1 := by
  have hex : ∃ s ∈ TimeScale.int, (n : ℝ) < s :=
    ⟨((n + 1 : ℤ) : ℝ), intCast_mem_int _, by push_cast; linarith⟩
  refine le_antisymm (sigma_le_of_mem_of_lt (by simpa using intCast_mem_int (n + 1)) (by linarith))
    (by rw [sigma_eq_sInf_of_exists hex]; refine le_csInf hex ?_
        rintro _ ⟨⟨m, rfl⟩, hnm⟩; exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp hnm))

@[simp] theorem int_rho (n : ℤ) : TimeScale.int.rho (n : ℝ) = (n : ℝ) - 1 := by
  have hex : ∃ s ∈ TimeScale.int, s < (n : ℝ) :=
    ⟨((n - 1 : ℤ) : ℝ), intCast_mem_int _, by push_cast; linarith⟩
  refine le_antisymm ?_ (le_rho_of_mem_of_lt (by simpa using intCast_mem_int (n - 1)) (by linarith))
  rw [rho_eq_sSup_of_exists hex]; refine csSup_le hex ?_
  rintro _ ⟨⟨m, rfl⟩, hmn⟩; exact_mod_cast Int.le_sub_one_iff.mpr (Int.cast_lt.mp hmn)

@[simp] theorem int_mu (n : ℤ) : TimeScale.int.mu (n : ℝ) = 1 := by rw [mu_def, int_sigma]; ring

@[simp] theorem int_nu (n : ℤ) : TimeScale.int.nu (n : ℝ) = 1 := by rw [nu_def, int_rho]; ring

private lemma int_isRS (n : ℤ) : TimeScale.int.IsRightScattered (n : ℝ) :=
  ⟨intCast_mem_int n, by rw [int_sigma]; linarith⟩

private lemma int_isLS (n : ℤ) : TimeScale.int.IsLeftScattered (n : ℝ) :=
  ⟨intCast_mem_int n, by rw [int_rho]; linarith⟩

@[simp] theorem int_rightScatteredSet : TimeScale.int.rightScatteredSet = TimeScale.int := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases mem_int_iff.mp ht with ⟨n, rfl⟩; exact int_isRS n

@[simp] theorem int_leftScatteredSet : TimeScale.int.leftScatteredSet = TimeScale.int := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases mem_int_iff.mp ht with ⟨n, rfl⟩; exact int_isLS n

@[simp] theorem int_kappaTop : TimeScale.int.kappaTop = TimeScale.int := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases mem_int_iff.mp ht with ⟨n, rfl⟩; exact (int_isRS n).mem_kappaTop

@[simp] theorem int_kappaBot : TimeScale.int.kappaBot = TimeScale.int := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases mem_int_iff.mp ht with ⟨n, rfl⟩; exact (int_isLS n).mem_kappaBot

/-- Exact forward-difference formula for `TimeScale.int.deltaDeriv`. -/
theorem deltaDeriv_int_eq (f : ℝ → ℝ) (n : ℤ) :
    TimeScale.int.deltaDeriv f (n : ℝ) = f ((n : ℝ) + 1) - f (n : ℝ) := by
  rw [deltaDeriv_of_isRightScattered_of_not_isLeftDense (int_isRS n)
      (fun h ↦ by linarith [h.rho_eq, int_rho n]), int_sigma, int_mu, div_one]

/-- Exact backward-difference formula for `TimeScale.int.nablaDeriv`. -/
theorem nablaDeriv_int_eq (f : ℝ → ℝ) (n : ℤ) :
    TimeScale.int.nablaDeriv f (n : ℝ) = f (n : ℝ) - f ((n : ℝ) - 1) := by
  rw [nablaDeriv_of_isLeftScattered_of_not_isRightDense (int_isLS n)
      (fun h ↦ by linarith [h.sigma_eq, int_sigma n]), int_rho, int_nu, div_one]

/-- The geometric quantum time scale $q^{\mathbb{N}} = \{q^n : n \in \mathbb{N}\}$ for $1 < q$. -/
@[expose] def quantum (q : ℝ) (hq : 1 < q) : TimeScale where
  carrier := Set.range (fun n : ℕ ↦ q ^ n)
  nonempty' := ⟨1, 0, pow_zero q⟩
  isClosed' := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (x + 1)
    let F : Set ℝ := ((Finset.range N).image (fun n : ℕ ↦ q ^ n) : Finset ℝ)
    refine ⟨Set.Iio (x + 1) ∩ Fᶜ, ?_,
      isOpen_Iio.inter (Finset.finite_toSet _).isClosed.isOpen_compl, ⟨lt_add_one x, fun hm ↦ ?_⟩⟩
    · rintro y ⟨hy1, hy2⟩ ⟨n, rfl⟩
      have hn : n < N := not_le.mp fun hge ↦
        not_lt_of_ge ((hN N le_rfl).trans (pow_le_pow_right₀ hq.le hge)) hy1
      exact hy2 (by
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range]; exact ⟨n, hn, rfl⟩)
    · simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hm
      rcases hm with ⟨n, _, rfl⟩; exact hx ⟨n, rfl⟩

theorem mem_quantum_iff {q : ℝ} (hq : 1 < q) {t : ℝ} :
    t ∈ TimeScale.quantum q hq ↔ ∃ n : ℕ, q ^ n = t := Iff.rfl

@[simp] theorem pow_mem_quantum {q : ℝ} (hq : 1 < q) (n : ℕ) : q ^ n ∈ TimeScale.quantum q hq :=
  ⟨n, rfl⟩

@[simp] theorem quantum_sigma {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).sigma (q ^ n) = q ^ (n + 1) := by
  have hlt := pow_lt_pow_right₀ hq (Nat.lt_succ_self n)
  have hex : ∃ s ∈ TimeScale.quantum q hq, q ^ n < s := ⟨q ^ (n + 1), pow_mem_quantum hq _, hlt⟩
  refine le_antisymm (sigma_le_of_mem_of_lt (pow_mem_quantum hq (n + 1)) hlt) ?_
  rw [sigma_eq_sInf_of_exists hex]; refine le_csInf hex ?_; rintro _ ⟨⟨m, rfl⟩, hnm⟩
  exact pow_le_pow_right₀ hq.le (Nat.succ_le_of_lt ((pow_lt_pow_iff_right₀ hq).mp hnm))

@[simp] theorem quantum_rho_one {q : ℝ} (hq : 1 < q) : (TimeScale.quantum q hq).rho 1 = 1 :=
  rho_eq_self_of_forall_le fun _ ⟨_, hn⟩ ↦ hn ▸ one_le_pow₀ hq.le

@[simp] theorem quantum_rho_succ {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).rho (q ^ (n + 1)) = q ^ n := by
  have hlt := pow_lt_pow_right₀ hq (Nat.lt_succ_self n)
  have hex : ∃ s ∈ TimeScale.quantum q hq, s < q ^ (n + 1) := ⟨q ^ n, pow_mem_quantum hq _, hlt⟩
  refine le_antisymm ?_ (le_rho_of_mem_of_lt (pow_mem_quantum hq n) hlt)
  rw [rho_eq_sSup_of_exists hex]; refine csSup_le hex ?_; rintro _ ⟨⟨m, rfl⟩, hmn⟩
  exact pow_le_pow_right₀ hq.le (Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hq).mp hmn))

@[simp] theorem quantum_mu {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).mu (q ^ n) = (q - 1) * q ^ n := by
  rw [mu_def, quantum_sigma hq n, pow_succ']; ring

@[simp] theorem quantum_nu_one {q : ℝ} (hq : 1 < q) : (TimeScale.quantum q hq).nu 1 = 0 := by
  rw [nu_def, quantum_rho_one hq, sub_self]

@[simp] theorem quantum_nu_succ {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).nu (q ^ (n + 1)) = (q - 1) * q ^ n := by
  rw [nu_def, quantum_rho_succ hq n, pow_succ']; ring

private lemma quantum_isRS {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).IsRightScattered (q ^ n) :=
  ⟨pow_mem_quantum hq n,
    by rw [quantum_sigma hq n]; exact pow_lt_pow_right₀ hq (Nat.lt_succ_self n)⟩

private lemma quantum_isLS {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (TimeScale.quantum q hq).IsLeftScattered (q ^ (n + 1)) :=
  ⟨pow_mem_quantum hq _,
    by rw [quantum_rho_succ hq n]; exact pow_lt_pow_right₀ hq (Nat.lt_succ_self n)⟩

@[simp] theorem quantum_rightScatteredSet {q : ℝ} (hq : 1 < q) :
    (TimeScale.quantum q hq).rightScatteredSet = TimeScale.quantum q hq := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases (mem_quantum_iff hq).mp ht with ⟨n, rfl⟩; exact quantum_isRS hq n

@[simp] theorem quantum_leftScatteredSet {q : ℝ} (hq : 1 < q) :
    (TimeScale.quantum q hq).leftScatteredSet = (TimeScale.quantum q hq : Set ℝ) \ {1} := by
  ext t; simp only [mem_leftScatteredSet_iff, isLeftScattered_iff, Set.mem_sdiff,
    SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨ht, hrho⟩ ↦ ⟨ht, fun h1 ↦ ?_⟩, fun ⟨ht, hne⟩ ↦ ?_⟩
  · subst h1; rw [quantum_rho_one hq] at hrho; exact lt_irrefl _ hrho
  · rcases (mem_quantum_iff hq).mp ht with ⟨_ | k, rfl⟩
    · exact absurd (pow_zero q) hne
    · exact quantum_isLS hq k

@[simp] theorem quantum_kappaTop {q : ℝ} (hq : 1 < q) :
    (TimeScale.quantum q hq).kappaTop = TimeScale.quantum q hq := by
  ext t; refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
  rcases (mem_quantum_iff hq).mp ht with ⟨n, rfl⟩; exact (quantum_isRS hq n).mem_kappaTop

@[simp] theorem quantum_kappaBot {q : ℝ} (hq : 1 < q) :
    (TimeScale.quantum q hq).kappaBot = (TimeScale.quantum q hq : Set ℝ) \ {1} := by
  refine kappaBot_eq_sdiff_singleton ⟨by rw [← pow_zero q]; exact pow_mem_quantum hq 0,
    fun t ⟨n, hn⟩ ↦ hn ▸ one_le_pow₀ hq.le⟩ (by simpa [pow_zero] using quantum_isRS hq 0)

/-- Exact $q$-difference formula for `(TimeScale.quantum q hq).deltaDeriv`. -/
theorem deltaDeriv_quantum_eq {q : ℝ} (hq : 1 < q) (f : ℝ → ℝ) (n : ℕ) :
    (TimeScale.quantum q hq).deltaDeriv f (q ^ n) =
      (f (q ^ (n + 1)) - f (q ^ n)) / ((q - 1) * q ^ n) := by
  have hnld : ¬ (TimeScale.quantum q hq).IsLeftDense (q ^ n) := by
    intro hld; cases n with
    | zero =>
      obtain ⟨s, hs, hst⟩ := hld.exists_lt; rcases (mem_quantum_iff hq).mp hs with ⟨m, rfl⟩
      rw [pow_zero] at hst; exact not_lt_of_ge (one_le_pow₀ hq.le) hst
    | succ k =>
      have hrho := hld.rho_eq; rw [quantum_rho_succ hq k] at hrho
      exact ne_of_lt (pow_lt_pow_right₀ hq (Nat.lt_succ_self k)) hrho
  rw [deltaDeriv_of_isRightScattered_of_not_isLeftDense (quantum_isRS hq n) hnld,
    quantum_sigma hq n, quantum_mu hq n]

/-- Exact backward $q$-difference formula for `(TimeScale.quantum q hq).nablaDeriv` at
`q ^ (n + 1)`. -/
theorem nablaDeriv_quantum_succ_eq {q : ℝ} (hq : 1 < q) (f : ℝ → ℝ) (n : ℕ) :
    (TimeScale.quantum q hq).nablaDeriv f (q ^ (n + 1)) =
      (f (q ^ (n + 1)) - f (q ^ n)) / ((q - 1) * q ^ n) := by
  have hnrd : ¬ (TimeScale.quantum q hq).IsRightDense (q ^ (n + 1)) := fun hrd ↦ by
    have hsig := hrd.sigma_eq; rw [quantum_sigma hq (n + 1)] at hsig
    exact ne_of_gt (pow_lt_pow_right₀ hq (Nat.lt_succ_self (n + 1))) hsig
  rw [nablaDeriv_of_isLeftScattered_of_not_isRightDense (quantum_isLS hq n) hnrd,
    quantum_rho_succ hq n, quantum_nu_succ hq n]

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

/-- On `TimeScale.int`, the forward and backward dynamic derivatives of `t ↦ t ^ 2` at `0` are
`1` and `-1` respectively, separating `deltaDeriv` from `nablaDeriv` while `diamondAlphaDeriv`
at `α = 1 / 2` vanishes and agrees with the continuous derivative on `TimeScale.real`. -/
theorem exists_deltaDeriv_ne_nablaDeriv_int :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    TimeScale.int.deltaDeriv f 0 = 1 ∧ TimeScale.int.nablaDeriv f 0 = -1 ∧
      TimeScale.int.deltaDeriv f 0 ≠ TimeScale.int.nablaDeriv f 0 ∧
      TimeScale.int.diamondAlphaDeriv (1 / 2) f 0 = 0 ∧
      TimeScale.real.deltaDeriv f 0 = 0 ∧ TimeScale.real.nablaDeriv f 0 = 0 := by
  dsimp only
  have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := Int.cast_zero.symm
  have hd : TimeScale.int.deltaDeriv (fun t : ℝ ↦ t ^ 2) 0 = 1 := by
    rw [h0, deltaDeriv_int_eq]; norm_num
  have hn : TimeScale.int.nablaDeriv (fun t : ℝ ↦ t ^ 2) 0 = -1 := by
    rw [h0, nablaDeriv_int_eq]; norm_num
  have hda : TimeScale.int.diamondAlphaDeriv (1 / 2) (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    have hrs : TimeScale.int.IsRightScattered 0 := h0 ▸ int_isRS 0
    have hls : TimeScale.int.IsLeftScattered 0 := h0 ▸ int_isLS 0
    have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ 2) (TimeScale.int : Set ℝ) 0 :=
      continuousWithinAt_of_not_isRightDense_of_not_isLeftDense hrs.1
        (fun h ↦ by have := h.sigma_eq; rw [h0, int_sigma] at this; norm_num at this)
        (fun h ↦ by have := h.rho_eq; rw [h0, int_rho] at this; norm_num at this)
    rw [diamondAlphaDeriv_eq_add ⟨_, (hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr ⟨hc, rfl⟩⟩
      ⟨_, (hasNablaDerivAt_iff_of_isLeftScattered hls).mpr ⟨hc, rfl⟩⟩, hd, hn]; norm_num
  exact ⟨hd, hn, by rw [hd, hn]; norm_num, hda,
    by rw [deltaDeriv_real_eq, (hasDerivAt_pow 2 (0 : ℝ)).deriv]; simp,
    by rw [nablaDeriv_real_eq, (hasDerivAt_pow 2 (0 : ℝ)).deriv]; simp⟩

/- Separation witness on `TimeScale.quantum 2 one_lt_two`: `1` lies in `kappaTop` but not
`kappaBot`, while `2` lies in `kappaBot` and has delta derivative `6` for `t ↦ t ^ 2`. -/
example :
    let q2 := TimeScale.quantum 2 one_lt_two
    (1 : ℝ) ∈ q2.kappaTop ∧ (1 : ℝ) ∉ q2.kappaBot ∧ (2 : ℝ) ∈ q2.kappaBot ∧
      q2.deltaDeriv (fun t ↦ t ^ 2) 1 = 3 ∧ q2.deltaDeriv (fun t ↦ t ^ 2) 2 = 6 ∧
      q2.nablaDeriv (fun t ↦ t ^ 2) 2 = 3 := by
  dsimp only
  have h2 : (2 : ℝ) ^ 1 = 2 := pow_one 2
  have hm : (2 : ℝ) ^ 1 ∈ TimeScale.quantum 2 one_lt_two := pow_mem_quantum one_lt_two 1
  rw [h2] at hm
  exact ⟨by rw [quantum_kappaTop, ← pow_zero (2 : ℝ)]; exact pow_mem_quantum one_lt_two 0,
    by rw [quantum_kappaBot]; simp,
    by rw [quantum_kappaBot]; exact ⟨hm, by norm_num⟩,
    by rw [← pow_zero (2 : ℝ), deltaDeriv_quantum_eq one_lt_two]; norm_num,
    by simpa [h2] using (by rw [deltaDeriv_quantum_eq one_lt_two]; norm_num :
      (TimeScale.quantum 2 one_lt_two).deltaDeriv (fun t ↦ t ^ 2) ((2 : ℝ) ^ 1) = 6),
    by simpa [h2] using (by rw [nablaDeriv_quantum_succ_eq one_lt_two]; norm_num :
      (TimeScale.quantum 2 one_lt_two).nablaDeriv (fun t ↦ t ^ 2) ((2 : ℝ) ^ 1) = 3)⟩
end CanonicalInstances

end TimeScale
