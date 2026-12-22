module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# First Return Time, Kac's Lemma, and Kakutani's Induced Transformation

Given a self-map `T: X → X` and a subset `A ⊆ X`, every point `x: X` possesses an extended-natural
first return time `MeasureTheory.firstReturnTime T A x: ℕ∞`, defined as the infimum in `ℕ∞` of all
strictly positive times `n ≥ 1` at which the forward orbit `T^[n] x` enters `A` (equal to `⊤` when
no strictly positive iterate enters `A`). Stratifying the space by the orbit sweep-out set
`MeasureTheory.orbitSweep T A = ⋃ k: ℕ, T^[k] ⁻¹' A` and the finite-horizon survival sets
`MeasureTheory.avoidingUpTo T A n = {x | ∀ k < n, T^[k] x ∉ A}` yields a purely measure-preserving,
non-invertible proof of Kac's formula on any finite measure space:
`∫⁻ x in A, (firstReturnTime T A x: ℝ≥0∞) ∂μ = μ (orbitSweep T A)`.

Specializing to an ergodic map `T` gives Kac's lemma `∫⁻ x in A, firstReturnTime T A x ∂μ = μ univ`
whenever `μ A ≠ 0`, together with the converse characterization of ergodicity among
measure-preserving maps on finite measure spaces. When `T` is a measurable equivalence preserving a
finite measure `μ`, Kakutani's induced transformation `MeasureTheory.inducedMap T A` preserves the
restricted measure `μ.restrict A` and inherits ergodicity from `T`.

## Main declarations

- `MeasureTheory.orbitSweep`: the forward-preimage sweep-out set `⋃ k: ℕ, T^[k] ⁻¹' A`.
- `MeasureTheory.avoidingUpTo`: the `n`-step survival set `{x: X | ∀ k < n, T^[k] x ∉ A}`.
- `MeasureTheory.firstReturnTime`: the first return time
  `sInf ((Nat.cast: ℕ → ℕ∞) '' {n: ℕ | 1 ≤ n ∧ T^[n] x ∈ A})` valued in `ℕ∞`.
- `MeasureTheory.Conservative.ae_firstReturnTime_ne_top`,
  `MeasureTheory.MeasurePreserving.ae_firstReturnTime_ne_top`: almost-everywhere finiteness of the
  first return time on `A` for conservative and finite-measure-preserving maps.
- `MeasureTheory.MeasurePreserving.preimage_orbitSweep_ae_eq`,
  `MeasureTheory.MeasurePreserving.measure_iUnion_succ_preimage_eq_orbitSweep`,
  `Ergodic.measure_orbitSweep_eq_univ`: essential invariance and ergodic sweep-out exhaustion of
  `orbitSweep T A`.
- `MeasureTheory.MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_orbitSweep`,
  `MeasureTheory.MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_iUnion_succ`: general
  non-invertible Kac formula on finite measure spaces.
- `Ergodic.setLIntegral_firstReturnTime_eq_measure_univ`,
  `Ergodic.setLIntegral_firstReturnTime_eq_one`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_setLIntegral_firstReturnTime_eq_measure_univ`:
  ergodic Kac's lemma and its converse `iff` characterization of ergodicity.
- `MeasureTheory.inducedMap`: Kakutani's induced transformation on `X`, sending `x` to `T^[n] x`
  when `firstReturnTime T A x = n` and fixing `x` when `firstReturnTime T A x = ⊤`.
- `MeasureTheory.MeasurePreserving.inducedMap_restrict`, `Ergodic.inducedMap_restrict`: measure
  preservation and ergodicity of Kakutani's induced transformation on `μ.restrict A` for a
  measurable equivalence preserving a finite measure.
- `MeasureTheory.firstReturnTime_int_add_one_zero_two_zero`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_zero`,
  `MeasureTheory.firstReturnTime_int_add_one_zero_two_one`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_one`,
  `MeasureTheory.firstReturnTime_int_add_one_zero_two_two`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_two`,
  `MeasureTheory.exists_nontrivial_firstReturnTime_eq_nat`,
  `MeasureTheory.exists_nontrivial_firstReturnTime_eq_top`: concrete `ℤ`-shift evaluations on
  `{0, 2}` and existential non-vacuity witnesses for finite and infinite first return times.

## Source correspondence

- module overview and unified non-invertible vs. invertible
  architecture.
-: `MeasureTheory.orbitSweep`,
  `MeasureTheory.orbitSweep_def`, `MeasureTheory.mem_orbitSweep_iff`,
  `MeasureTheory.subset_orbitSweep`, `MeasureTheory.preimage_orbitSweep_subset`,
  `MeasureTheory.measurableSet_orbitSweep`, `MeasureTheory.avoidingUpTo`,
  `MeasureTheory.avoidingUpTo_def`, `MeasureTheory.mem_avoidingUpTo_iff`,
  `MeasureTheory.avoidingUpTo_zero`, `MeasureTheory.avoidingUpTo_succ`,
  `MeasureTheory.antitone_avoidingUpTo`, `MeasureTheory.iInter_avoidingUpTo_eq_compl_orbitSweep`,
  `MeasureTheory.measurableSet_avoidingUpTo`, `MeasureTheory.firstReturnTime`,
  `MeasureTheory.firstReturnTime_def`, `MeasureTheory.one_le_firstReturnTime`,
  `MeasureTheory.firstReturnTime_eq_top_iff`, `MeasureTheory.firstReturnTime_ne_top_iff`,
  `MeasureTheory.firstReturnTime_eq_nat_iff`, `MeasureTheory.natCast_lt_firstReturnTime_iff`,
  `MeasureTheory.inter_preimage_avoidingUpTo_eq`, `MeasureTheory.measurable_firstReturnTime`.
- `MeasureTheory.Conservative.ae_firstReturnTime_ne_top`,
  `MeasureTheory.MeasurePreserving.ae_firstReturnTime_ne_top`,
  `MeasureTheory.MeasurePreserving.preimage_orbitSweep_ae_eq`,
  `MeasureTheory.MeasurePreserving.measure_iUnion_succ_preimage_eq_orbitSweep`,
  `Ergodic.measure_orbitSweep_eq_univ`.
-:
  `MeasureTheory.preimage_avoidingUpTo_eq_union`,
  `MeasureTheory.disjoint_inter_preimage_avoidingUpTo_succ`,
  `MeasureTheory.MeasurePreserving.measure_avoidingUpTo_eq_add`,
  `MeasureTheory.MeasurePreserving.sum_measure_lt_firstReturnTime_add_avoidingUpTo`,
  `MeasureTheory.MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_orbitSweep`,
  `MeasureTheory.MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_iUnion_succ`,
  `Ergodic.setLIntegral_firstReturnTime_eq_measure_univ`,
  `Ergodic.setLIntegral_firstReturnTime_eq_one`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_setLIntegral_firstReturnTime_eq_measure_univ`.
- separation between non-invertible survival-set
  preimage telescoping
  (`MeasureTheory.MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_orbitSweep`) and
  invertible disjoint forward return-cell images
  (`MeasureTheory.MeasurePreserving.inducedMap_restrict`).
-:
  `MeasureTheory.inducedMap`, `MeasureTheory.inducedMap_def`,
  `MeasureTheory.inducedMap_of_firstReturnTime_eq_nat`,
  `MeasureTheory.inducedMap_of_firstReturnTime_eq_top`, `MeasureTheory.mapsTo_inducedMap`,
  `MeasureTheory.measurable_inducedMap`.
-
  `MeasureTheory.MeasurePreserving.inducedMap_restrict`, `Ergodic.inducedMap_restrict`.
-
  `MeasureTheory.firstReturnTime_int_add_one_zero_two_zero`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_zero`,
  `MeasureTheory.firstReturnTime_int_add_one_zero_two_one`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_one`,
  `MeasureTheory.firstReturnTime_int_add_one_zero_two_two`,
  `MeasureTheory.inducedMap_int_add_one_zero_two_two`,
  `MeasureTheory.exists_nontrivial_firstReturnTime_eq_nat`,
  `MeasureTheory.exists_nontrivial_firstReturnTime_eq_top`.

## References

* Behrooz Amini, Robert R. Bitmead, *LQG Control Performance with Low Bitrate Periodic Coding*,
  arXiv:2004.03648 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Orbit Sweep-Out Sets, Survival Sets, and First Return Time -/

section Defs

variable {X : Type*}

/-- The forward-preimage sweep-out set `⋃ k : ℕ, T^[k] ⁻¹' A` consisting of all points in `X` whose
nonnegative orbit under `T` visits `A`. -/
def orbitSweep (T : X → X) (A : Set X) : Set X :=
  ⋃ k : ℕ, T^[k] ⁻¹' A

/-- Definitional unfolding of `MeasureTheory.orbitSweep`. -/
lemma orbitSweep_def (T : X → X) (A : Set X) :
    orbitSweep T A = ⋃ k : ℕ, T^[k] ⁻¹' A := by rfl

/-- Membership characterization for `MeasureTheory.orbitSweep`: `x` lies in `orbitSweep T A` if and
only if some nonnegative iterate `T^[k] x` belongs to `A`. -/
@[simp, grind =]
lemma mem_orbitSweep_iff {T : X → X} {A : Set X} {x : X} :
    x ∈ orbitSweep T A ↔ ∃ k : ℕ, T^[k] x ∈ A :=
  Set.mem_iUnion

/-- Every set `A` is contained in its orbit sweep-out `orbitSweep T A` via iterate `k = 0`. -/
lemma subset_orbitSweep (T : X → X) (A : Set X) : A ⊆ orbitSweep T A :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩

/-- The preimage `T ⁻¹' orbitSweep T A` is contained in `orbitSweep T A`. -/
lemma preimage_orbitSweep_subset (T : X → X) (A : Set X) :
    T ⁻¹' orbitSweep T A ⊆ orbitSweep T A := fun _ hx ↦ by
  rcases mem_orbitSweep_iff.mp hx with ⟨k, hk⟩
  exact mem_orbitSweep_iff.mpr ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

/-- The `n`-step survival set `{x : X | ∀ k < n, T^[k] x ∉ A}` of points avoiding `A` during the
first `n` orbit steps `0, 1, ..., n - 1`. -/
def avoidingUpTo (T : X → X) (A : Set X) (n : ℕ) : Set X :=
  {x : X | ∀ k < n, T^[k] x ∉ A}

/-- Definitional unfolding of `MeasureTheory.avoidingUpTo`. -/
lemma avoidingUpTo_def (T : X → X) (A : Set X) (n : ℕ) :
    avoidingUpTo T A n = {x : X | ∀ k < n, T^[k] x ∉ A} := by rfl

/-- Membership characterization for `MeasureTheory.avoidingUpTo`: `x` lies in `avoidingUpTo T A n`
if and only if `T^[k] x ∉ A` for every `k < n`. -/
@[simp, grind =]
lemma mem_avoidingUpTo_iff {T : X → X} {A : Set X} {n : ℕ} {x : X} :
    x ∈ avoidingUpTo T A n ↔ ∀ k < n, T^[k] x ∉ A :=
  Iff.rfl

/-- At horizon `n = 0`, the survival set `avoidingUpTo T A 0` equals `Set.univ`. -/
@[simp]
lemma avoidingUpTo_zero (T : X → X) (A : Set X) : avoidingUpTo T A 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- One-step recursion for survival sets: avoiding `A` up to time `n + 1` means lying outside `A` at
time `0` and having `T x` avoid `A` up to time `n`. -/
lemma avoidingUpTo_succ (T : X → X) (A : Set X) (n : ℕ) :
    avoidingUpTo T A (n + 1) = Aᶜ ∩ T ⁻¹' avoidingUpTo T A n := by
  ext x
  simp only [mem_avoidingUpTo_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.succ_pos n), fun k hk ↦ ?_⟩, ?_⟩
  · simpa only [iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨hx0, hxn⟩ (_ | k) hk
    · exact hx0
    · simpa only [iterate_succ_apply] using hxn k (Nat.lt_of_succ_lt_succ hk)

/-- The sequence of survival sets `n ↦ avoidingUpTo T A n` is antitone. -/
lemma antitone_avoidingUpTo (T : X → X) (A : Set X) : Antitone (avoidingUpTo T A) :=
  fun _ _ hmn _ hx k hk ↦ hx k (lt_of_lt_of_le hk hmn)

/-- The countable intersection of all finite-horizon survival sets `avoidingUpTo T A n` equals the
complement of the orbit sweep-out `orbitSweep T A`. -/
lemma iInter_avoidingUpTo_eq_compl_orbitSweep (T : X → X) (A : Set X) :
    (⋂ n : ℕ, avoidingUpTo T A n) = (orbitSweep T A)ᶜ := by
  ext x
  simp only [Set.mem_iInter, mem_avoidingUpTo_iff, Set.mem_compl_iff, mem_orbitSweep_iff]
  push Not
  exact ⟨fun h k ↦ h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ ↦ h k⟩

/-- The first return time (hitting time for `x ∉ A`) of `x : X` to `A` under `T`, valued in `ℕ∞` and
defined as `sInf ((↑) '' {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A})`, taking value `⊤` when no strictly positive
iterate `T^[n] x` (`n ≥ 1`) belongs to `A`. -/
noncomputable def firstReturnTime (T : X → X) (A : Set X) (x : X) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A})

/-- Definitional unfolding of `MeasureTheory.firstReturnTime`. -/
lemma firstReturnTime_def (T : X → X) (A : Set X) (x : X) :
    firstReturnTime T A x = sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A}) := by rfl

/-- Every first return time is at least `1` in `ℕ∞`. -/
lemma one_le_firstReturnTime (T : X → X) (A : Set X) (x : X) : 1 ≤ firstReturnTime T A x := by
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, _⟩, rfl⟩
  exact_mod_cast hn

/-- The first return time equals `⊤` if and only if no strictly positive iterate `T^[n] x` (`n ≥ 1`)
belongs to `A`. -/
lemma firstReturnTime_eq_top_iff {T : X → X} {A : Set X} {x : X} :
    firstReturnTime T A x = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ A := by
  rw [firstReturnTime_def, sInf_eq_top]
  refine ⟨fun h n hn1 hnA ↦ ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, ⟨hn1, hnA⟩, rfl⟩), ?_⟩
  rintro h _ ⟨n, ⟨hn1, hnA⟩, rfl⟩
  exact (h n hn1 hnA).elim

/-- The first return time is finite (`≠ ⊤`) if and only if some strictly positive iterate `T^[n] x`
(`n ≥ 1`) belongs to `A`. -/
lemma firstReturnTime_ne_top_iff {T : X → X} {A : Set X} {x : X} :
    firstReturnTime T A x ≠ ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ T^[n] x ∈ A := by
  rw [ne_eq, firstReturnTime_eq_top_iff]
  push Not
  rfl

/-- Exact finite-value characterization: `firstReturnTime T A x = (n : ℕ∞)` holds if and only if
`1 ≤ n`, `T^[n] x ∈ A`, and `T^[m] x ∉ A` for all `1 ≤ m < n`. -/
lemma firstReturnTime_eq_nat_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    firstReturnTime T A x = (n : ℕ∞) ↔
      1 ≤ n ∧ T^[n] x ∈ A ∧ ∀ m : ℕ, 1 ≤ m → m < n → T^[m] x ∉ A := by
  constructor
  · intro h
    have hne : firstReturnTime T A x ≠ ⊤ := by simp [h]
    obtain ⟨k, hk1, hkA⟩ := firstReturnTime_ne_top_iff.mp hne
    have hmem : firstReturnTime T A x ∈ (Nat.cast : ℕ → ℕ∞) '' {m : ℕ | 1 ≤ m ∧ T^[m] x ∈ A} :=
      csInf_mem ⟨(k : ℕ∞), ⟨k, ⟨hk1, hkA⟩, rfl⟩⟩
    rw [h] at hmem
    obtain ⟨n', ⟨hn'1, hn'A⟩, hcast⟩ := hmem
    obtain rfl := Nat.cast_injective hcast
    refine ⟨hn'1, hn'A, fun m hm1 hmn hmA ↦ ?_⟩
    have hle : firstReturnTime T A x ≤ (m : ℕ∞) := sInf_le ⟨m, ⟨hm1, hmA⟩, rfl⟩
    rw [h, Nat.cast_le] at hle
    omega
  · rintro ⟨hn1, hnA, hmin⟩
    refine le_antisymm (sInf_le ⟨n, ⟨hn1, hnA⟩, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, ⟨hm1, hmA⟩, rfl⟩
    rw [Nat.cast_le]
    by_contra hlt
    exact hmin m hm1 (Nat.lt_of_not_ge hlt) hmA

/-- Strict lower-bound characterization: `(n : ℕ∞) < firstReturnTime T A x` holds if and only if
`T^[m] x ∉ A` for every `m` with `1 ≤ m ≤ n`. -/
lemma natCast_lt_firstReturnTime_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    (n : ℕ∞) < firstReturnTime T A x ↔ ∀ m : ℕ, 1 ≤ m → m ≤ n → T^[m] x ∉ A := by
  have hlt : (n : ℕ∞) < firstReturnTime T A x ↔ ((n + 1 : ℕ) : ℕ∞) ≤ firstReturnTime T A x := by
    cases firstReturnTime T A x using ENat.recTopCoe with
    | top => simp
    | coe k => exact_mod_cast Nat.lt_iff_add_one_le
  rw [hlt, firstReturnTime_def, le_sInf_iff]
  refine ⟨fun h m hm1 hmn hmA ↦ ?_, ?_⟩
  · have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := h (m : ℕ∞) ⟨m, ⟨hm1, hmA⟩, rfl⟩
    rw [Nat.cast_le] at hle
    omega
  · rintro h _ ⟨m, ⟨hm1, hmA⟩, rfl⟩
    rw [Nat.cast_le]
    by_contra hnot
    exact h m hm1 (by omega) hmA

/-- Points of `A` whose forward orbit avoids `A` for the next `n` steps are precisely those points
of `A` whose first return time strictly exceeds `n`. -/
lemma inter_preimage_avoidingUpTo_eq (T : X → X) (A : Set X) (n : ℕ) :
    A ∩ T ⁻¹' avoidingUpTo T A n = {x ∈ A | (n : ℕ∞) < firstReturnTime T A x} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_avoidingUpTo_iff, Set.mem_ofPred_eq,
    natCast_lt_firstReturnTime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm1 hmn ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simpa only [iterate_succ_apply] using h k (by omega)
  · simpa only [iterate_succ_apply] using h (k + 1) (by omega) (by omega)

/-- Telescoping partition of the pulled-back survival set `T ⁻¹' avoidingUpTo T A n` into its hit
piece inside `A` and the next survival set `avoidingUpTo T A (n + 1)`. -/
lemma preimage_avoidingUpTo_eq_union (T : X → X) (A : Set X) (n : ℕ) :
    T ⁻¹' avoidingUpTo T A n = (A ∩ T ⁻¹' avoidingUpTo T A n) ∪ avoidingUpTo T A (n + 1) := by
  rw [avoidingUpTo_succ, ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]

/-- Disjointness of the two pieces in `preimage_avoidingUpTo_eq_union`. -/
lemma disjoint_inter_preimage_avoidingUpTo_succ (T : X → X) (A : Set X) (n : ℕ) :
    Disjoint (A ∩ T ⁻¹' avoidingUpTo T A n) (avoidingUpTo T A (n + 1)) := by
  rw [avoidingUpTo_succ]
  exact disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left

end Defs

section Measurability

variable {X : Type*} [MeasurableSpace X] {T : X → X} {A : Set X}

/-- Measurability of the orbit sweep-out `orbitSweep T A` for measurable `T` and `A`. -/
lemma measurableSet_orbitSweep (hT : Measurable T) (hA : MeasurableSet A) :
    MeasurableSet (orbitSweep T A) :=
  MeasurableSet.iUnion fun k ↦ hT.iterate k hA

/-- Measurability of the `n`-step survival set `avoidingUpTo T A n` for measurable `T` and `A`. -/
lemma measurableSet_avoidingUpTo (hT : Measurable T) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (avoidingUpTo T A n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [avoidingUpTo_succ]
    exact hA.compl.inter (hT ih)

/-- Measurability of `firstReturnTime T A : X → ℕ∞` for measurable `T` and `A`. -/
lemma measurable_firstReturnTime (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable (firstReturnTime T A) := by
  refine measurable_to_countable fun y ↦ ?_
  cases firstReturnTime T A y using ENat.recTopCoe with
  | top =>
    have hEq : firstReturnTime T A ⁻¹' {⊤} = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (T^[n] ⁻¹' A)ᶜ := by
      ext
      simp [firstReturnTime_eq_top_iff]
    exact hEq ▸ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ (hT.iterate n hA).compl
  | coe n =>
    by_cases hn1 : 1 ≤ n
    · have hEq : firstReturnTime T A ⁻¹' {(n : ℕ∞)} =
          T^[n] ⁻¹' A ∩ ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), ⋂ (_ : m < n), (T^[m] ⁻¹' A)ᶜ := by
        ext
        simp [firstReturnTime_eq_nat_iff, hn1]
      exact hEq ▸ (hT.iterate n hA).inter
        (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun _ ↦ (hT.iterate m hA).compl)
    · have hEq : firstReturnTime T A ⁻¹' {(n : ℕ∞)} = ∅ := by
        ext
        simp [firstReturnTime_eq_nat_iff, hn1]
      exact hEq ▸ MeasurableSet.empty

end Measurability

/-! ### 2. Recurrence Finiteness & Sweep-Out Exhaustion -/

section Recurrence

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {A : Set X}

/-- Under a conservative self-map `T`, almost every point of a null-measurable set `A` has finite
first return time (`firstReturnTime T A x ≠ ⊤`). -/
theorem Conservative.ae_firstReturnTime_ne_top
    (hT : Conservative T μ) (hA : NullMeasurableSet A μ) :
    ∀ᵐ x ∂μ, x ∈ A → firstReturnTime T A x ≠ ⊤ := by
  filter_upwards [hT.ae_mem_imp_frequently_image_mem hA] with x hx hxA
  exact firstReturnTime_ne_top_iff.mpr ((frequently_atTop.mp (hx hxA)) 1)

/-- For a map `T` preserving a finite measure `μ`, almost every point of a null-measurable set `A`
has finite first return time (`firstReturnTime T A x ≠ ⊤`). -/
theorem MeasurePreserving.ae_firstReturnTime_ne_top [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : NullMeasurableSet A μ) :
    ∀ᵐ x ∂μ, x ∈ A → firstReturnTime T A x ≠ ⊤ :=
  hT.conservative.ae_firstReturnTime_ne_top hA

/-- For a map `T` preserving a finite measure `μ` and a measurable set `A`, the orbit sweep-out
`orbitSweep T A` is almost everywhere `T`-invariant (`T ⁻¹' orbitSweep T A =ᵐ[μ] orbitSweep T A`).
-/
theorem MeasurePreserving.preimage_orbitSweep_ae_eq [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    T ⁻¹' orbitSweep T A =ᵐ[μ] orbitSweep T A := by
  have hm : MeasurableSet (orbitSweep T A) := measurableSet_orbitSweep hT.measurable hA
  exact ae_eq_of_ae_subset_of_measure_ge (preimage_orbitSweep_subset T A).eventuallySubset
    (hT.measure_preimage hm.nullMeasurableSet).ge (hT.measurable hm).nullMeasurableSet
    (measure_ne_top μ _)

/-- For a map `T` preserving a finite measure `μ` and a measurable set `A`, the strictly positive
orbit sweep-out `⋃ k : ℕ, T^[k + 1] ⁻¹' A` has the same measure as `orbitSweep T A`. -/
theorem MeasurePreserving.measure_iUnion_succ_preimage_eq_orbitSweep [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    μ (⋃ k : ℕ, T^[k + 1] ⁻¹' A) = μ (orbitSweep T A) := by
  have hEq : (⋃ k : ℕ, T^[k + 1] ⁻¹' A) = T ⁻¹' orbitSweep T A := by
    ext
    simp [orbitSweep_def]
  exact hEq ▸ measure_congr (hT.preimage_orbitSweep_ae_eq hA)

/-- For an ergodic map `T` on a finite measure space, the orbit sweep-out of any measurable set `A`
of positive measure has full measure (`μ (orbitSweep T A) = μ Set.univ`). -/
theorem _root_.Ergodic.measure_orbitSweep_eq_univ [IsFiniteMeasure μ]
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    μ (orbitSweep T A) = μ Set.univ := by
  have hm : MeasurableSet (orbitSweep T A) := measurableSet_orbitSweep hT.measurable hA
  rcases hT.ae_empty_or_univ hm.nullMeasurableSet
      (hT.toMeasurePreserving.preimage_orbitSweep_ae_eq hA) with h0 | huniv
  · have hμ0 : μ (orbitSweep T A) = 0 := by simpa using measure_congr h0
    exact (hμA (measure_mono_null (subset_orbitSweep T A) hμ0)).elim
  · exact measure_congr huniv

end Recurrence

/-! ### 3. General Non-Invertible Kac Formula & Ergodic Kac's Lemma -/

section Kac

private lemma ennreal_cast_enat_eq_tsum_indicator (z : ℕ∞) :
    (z : ℝ≥0∞) = ∑' n : ℕ, ({n : ℕ | (n : ℕ∞) < z}).indicator 1 n := by
  cases z using ENat.recTopCoe with
  | top =>
    have hind : ({n : ℕ | (n : ℕ∞) < ⊤}).indicator (1 : ℕ → ℝ≥0∞) = fun _ ↦ 1 := by
      ext
      simp
    rw [hind]
    simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe k =>
    have hsum : ∑' n : ℕ, ({n : ℕ | (n : ℕ∞) < (k : ℕ∞)}).indicator (1 : ℕ → ℝ≥0∞) n =
        ∑ n ∈ Finset.range k, ({n : ℕ | (n : ℕ∞) < (k : ℕ∞)}).indicator (1 : ℕ → ℝ≥0∞) n :=
      tsum_eq_sum fun n hn ↦ Set.indicator_of_notMem (by simpa using hn) 1
    have hfin : ∑ n ∈ Finset.range k, ({n : ℕ | (n : ℕ∞) < (k : ℕ∞)}).indicator (1 : ℕ → ℝ≥0∞) n =
        ∑ _n ∈ Finset.range k, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by simpa using hn) 1
    rw [hsum, hfin]
    simp

private lemma firstReturnTime_eq_one_of_mem_preimage {X : Type*} {T : X → X} {A : Set X} {x : X}
    (hx : T x ∈ A) : firstReturnTime T A x = 1 :=
  le_antisymm (sInf_le ⟨1, ⟨le_rfl, hx⟩, rfl⟩) (one_le_firstReturnTime T A x)

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {A : Set X}

/-- Measure-preserving telescoping step for survival sets:
`μ (avoidingUpTo T A n) = μ {x ∈ A | n < firstReturnTime T A x} + μ (avoidingUpTo T A (n + 1))`. -/
lemma MeasurePreserving.measure_avoidingUpTo_eq_add
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (n : ℕ) :
    μ (avoidingUpTo T A n) =
      μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x} + μ (avoidingUpTo T A (n + 1)) := by
  have hm : MeasurableSet (avoidingUpTo T A n) := measurableSet_avoidingUpTo hT.measurable hA n
  rw [← hT.measure_preimage hm.nullMeasurableSet, preimage_avoidingUpTo_eq_union T A n,
    measure_union (disjoint_inter_preimage_avoidingUpTo_succ T A n)
      (measurableSet_avoidingUpTo hT.measurable hA (n + 1)),
    inter_preimage_avoidingUpTo_eq]

/-- Finite-horizon telescoping identity for a measure-preserving map `T`:
`(∑ n ∈ Finset.range N, μ {x ∈ A | n < firstReturnTime T A x}) + μ (avoidingUpTo T A N) = μ univ`.
-/
lemma MeasurePreserving.sum_measure_lt_firstReturnTime_add_avoidingUpTo
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (N : ℕ) :
    (∑ n ∈ Finset.range N, μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x}) +
      μ (avoidingUpTo T A N) = μ Set.univ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, ← hT.measure_avoidingUpTo_eq_add hA N, ih]

/-- General non-invertible Kac formula: for any map `T` preserving a finite measure `μ` and any
measurable set `A`, the Lebesgue integral of `firstReturnTime T A` over `A` equals the measure of
the orbit sweep-out `orbitSweep T A`. -/
theorem MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_orbitSweep [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = μ (orbitSweep T A) := by
  have hm_gt : ∀ n : ℕ, MeasurableSet {x : X | (n : ℕ∞) < firstReturnTime T A x} := fun n ↦ by
    have hEq : {x : X | (n : ℕ∞) < firstReturnTime T A x} =
        ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), ⋂ (_ : m ≤ n), (T^[m] ⁻¹' A)ᶜ := by
      ext
      simp [natCast_lt_firstReturnTime_iff]
    exact hEq ▸ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ (hT.measurable.iterate m hA).compl
  have hind_swap : ∀ n : ℕ,
      (fun x : X ↦ ({m : ℕ | (m : ℕ∞) < firstReturnTime T A x}).indicator (1 : ℕ → ℝ≥0∞) n) =
        {x : X | (n : ℕ∞) < firstReturnTime T A x}.indicator 1 := fun n ↦ by
    ext x
    by_cases hx : (n : ℕ∞) < firstReturnTime T A x <;> simp [hx]
  have hlayer : ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ =
      ∑' n : ℕ, μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x} := by
    simp_rw [ennreal_cast_enat_eq_tsum_indicator]
    rw [lintegral_tsum fun n ↦
      (hind_swap n ▸ measurable_const.indicator (hm_gt n)).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [hind_swap n, lintegral_indicator (hm_gt n)]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply (hm_gt n),
      Measure.restrict_apply_univ]
    congr 1
    ext
    simp [and_comm]
  rw [hlayer]
  have htend_sum : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x})
      atTop (nhds (∑' n : ℕ, μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x})) :=
    ENNReal.tendsto_nat_tsum _
  have htend_avoid : Tendsto (fun N : ℕ ↦ μ (avoidingUpTo T A N))
      atTop (nhds (μ (⋂ N : ℕ, avoidingUpTo T A N))) :=
    tendsto_measure_iInter_atTop
      (fun N ↦ (measurableSet_avoidingUpTo hT.measurable hA N).nullMeasurableSet)
      (antitone_avoidingUpTo T A) ⟨0, measure_ne_top μ _⟩
  have htend_add := htend_sum.add htend_avoid
  simp_rw [hT.sum_measure_lt_firstReturnTime_add_avoidingUpTo hA,
    iInter_avoidingUpTo_eq_compl_orbitSweep] at htend_add
  have hEq_univ : (∑' n : ℕ, μ {x ∈ A | (n : ℕ∞) < firstReturnTime T A x}) +
      μ (orbitSweep T A)ᶜ = μ Set.univ :=
    (tendsto_nhds_unique tendsto_const_nhds htend_add).symm
  have hsplit : μ (orbitSweep T A) + μ (orbitSweep T A)ᶜ = μ Set.univ :=
    measure_add_measure_compl (measurableSet_orbitSweep hT.measurable hA)
  exact (ENNReal.add_left_inj (measure_ne_top μ (orbitSweep T A)ᶜ)).mp
    (hEq_univ.trans hsplit.symm)

/-- General non-invertible Kac formula expressed via strictly positive preimages
`⋃ k : ℕ, T^[k + 1] ⁻¹' A`. -/
theorem MeasurePreserving.setLIntegral_firstReturnTime_eq_measure_iUnion_succ [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ k : ℕ, T^[k + 1] ⁻¹' A) := by
  rw [hT.setLIntegral_firstReturnTime_eq_measure_orbitSweep hA,
    hT.measure_iUnion_succ_preimage_eq_orbitSweep hA]

/-- Kac's lemma: for an ergodic map `T` on a finite measure space and any measurable set `A` of
positive measure, `∫⁻ x in A, firstReturnTime T A x ∂μ = μ Set.univ`. -/
theorem _root_.Ergodic.setLIntegral_firstReturnTime_eq_measure_univ [IsFiniteMeasure μ]
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = μ Set.univ := by
  rw [hT.toMeasurePreserving.setLIntegral_firstReturnTime_eq_measure_orbitSweep hA,
    hT.measure_orbitSweep_eq_univ hA hμA]

/-- Kac's lemma on a probability space: for an ergodic map `T` and any measurable set `A` of
positive probability, `∫⁻ x in A, firstReturnTime T A x ∂μ = 1`. -/
theorem _root_.Ergodic.setLIntegral_firstReturnTime_eq_one [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = 1 := by
  rw [hT.setLIntegral_firstReturnTime_eq_measure_univ hA hμA, measure_univ]

/-- Converse and `iff` characterization of ergodicity via Kac's lemma: a map `T` preserving a finite
measure `μ` is ergodic if and only if every measurable set `A` with `μ A ≠ 0` satisfies
`∫⁻ x in A, firstReturnTime T A x ∂μ = μ Set.univ`. -/
theorem MeasurePreserving.ergodic_iff_setLIntegral_firstReturnTime_eq_measure_univ
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔ ∀ A : Set X, MeasurableSet A → μ A ≠ 0 →
      ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = μ Set.univ := by
  refine ⟨fun hErg _ hA hμA ↦ hErg.setLIntegral_firstReturnTime_eq_measure_univ hA hμA, fun h ↦ ?_⟩
  refine Ergodic.of_preimage_eq hT fun s hs hfs ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hμs : μ s = 0
  · exact Or.inl (ae_eq_empty.mpr hμs)
  · right
    have h1 : ∀ x ∈ s, (firstReturnTime T s x : ℝ≥0∞) = 1 := fun x hx ↦ by
      have hTx : T x ∈ s := Set.mem_preimage.mp (hfs.symm ▸ hx)
      simp [firstReturnTime_eq_one_of_mem_preimage hTx]
    have hint : ∫⁻ x in s, (firstReturnTime T s x : ℝ≥0∞) ∂μ = μ s := by
      simp [setLIntegral_congr_fun hs h1]
    exact (ae_eq_univ_iff_measure_eq hs.nullMeasurableSet).mpr (hint.symm.trans (h s hs hμs))

end Kac

/-! ### 4. Kakutani's Induced Transformation -/

section InducedMap

section Basic

variable {X : Type*}

/-- Kakutani's induced transformation associated to `T : X → X` and `A : Set X`: sends `x` to
`T^[n] x` when `firstReturnTime T A x = (n : ℕ∞)` and fixes `x` when `firstReturnTime T A x = ⊤`.
-/
noncomputable def inducedMap (T : X → X) (A : Set X) (x : X) : X :=
  (firstReturnTime T A x).recTopCoe x (fun n ↦ T^[n] x)

/-- Definitional unfolding of `MeasureTheory.inducedMap`. -/
lemma inducedMap_def (T : X → X) (A : Set X) (x : X) :
    inducedMap T A x = (firstReturnTime T A x).recTopCoe x (fun n ↦ T^[n] x) := by rfl

/-- When `firstReturnTime T A x = (n : ℕ∞)` is finite, Kakutani's induced transformation evaluates
to `T^[n] x`. -/
@[simp, grind ←]
lemma inducedMap_of_firstReturnTime_eq_nat {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (h : firstReturnTime T A x = (n : ℕ∞)) : inducedMap T A x = T^[n] x := by
  rw [inducedMap_def, h]
  rfl

/-- When `firstReturnTime T A x = ⊤`, Kakutani's induced transformation fixes `x`. -/
@[simp, grind =]
lemma inducedMap_of_firstReturnTime_eq_top {T : X → X} {A : Set X} {x : X}
    (h : firstReturnTime T A x = ⊤) : inducedMap T A x = x := by
  rw [inducedMap_def, h]
  rfl

/-- Kakutani's induced transformation maps `A` into `A`. -/
lemma mapsTo_inducedMap (T : X → X) (A : Set X) : Set.MapsTo (inducedMap T A) A A := by
  intro x hx
  cases h : firstReturnTime T A x using ENat.recTopCoe with
  | top => rwa [inducedMap_of_firstReturnTime_eq_top h]
  | coe n =>
    rw [inducedMap_of_firstReturnTime_eq_nat h]
    exact (firstReturnTime_eq_nat_iff.mp h).2.1

end Basic

section MeasurableAndErgodic

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] := by
  induction n with
  | zero => exact MeasurableEmbedding.id
  | succ n ih => simpa only [iterate_succ] using ih.comp hf

private lemma pairwiseDisjoint_returnCells {X : Type*} (T : X → X) (A : Set X) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {x ∈ A | firstReturnTime T A x = (n : ℕ∞)}) :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hxm hxn ↦
    hmn (Nat.cast_injective (hxm.2.symm.trans hxn.2))

private lemma pairwiseDisjoint_image_returnCells {X : Type*} {T : X → X} (hInj : Injective T)
    (A : Set X) :
    Pairwise (Function.onFun Disjoint
      fun n : ℕ ↦ T^[n] '' {x ∈ A | firstReturnTime T A x = (n : ℕ∞)}) := by
  suffices ∀ {m n : ℕ}, m < n →
      Disjoint (T^[m] '' {x ∈ A | firstReturnTime T A x = (m : ℕ∞)})
        (T^[n] '' {x ∈ A | firstReturnTime T A x = (n : ℕ∞)}) by
    intro m n hmn
    exact (lt_or_gt_of_ne hmn).elim this fun hgt ↦ (this hgt).symm
  intro m n hlt
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  have hn_spec := firstReturnTime_eq_nat_iff.mp hx₂.2
  have hsub : n = m + (n - m) := (Nat.add_sub_of_le hlt.le).symm
  rw [hsub, iterate_add_apply] at hEq
  have hx_eq : x₁ = T^[n - m] x₂ := (hInj.iterate m) hEq.symm
  have hm1 : 1 ≤ m := (firstReturnTime_eq_nat_iff.mp hx₁.2).1
  exact hn_spec.2.2 (n - m) (by omega) (by omega) (hx_eq ▸ hx₁.1)

private lemma exists_iterate_inducedMap_eq_of_mem {X : Type*} {T : X → X} {A : Set X} (m : ℕ) :
    ∀ {y : X}, y ∈ A → (∀ j : ℕ, firstReturnTime T A ((inducedMap T A)^[j] y) ≠ ⊤) →
      T^[m] y ∈ A → ∃ j : ℕ, T^[m] y = (inducedMap T A)^[j] y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro y _hyA hy_fin hmA
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨0, rfl⟩
    · have hy0 : firstReturnTime T A y ≠ ⊤ := by simpa using hy_fin 0
      cases hret : firstReturnTime T A y using ENat.recTopCoe with
      | top => exact (hy0 hret).elim
      | coe r =>
        obtain ⟨hr1, hrA, hr_min⟩ := firstReturnTime_eq_nat_iff.mp hret
        have hrm : r ≤ m := by
          by_contra hgt
          exact hr_min m hm_pos (Nat.lt_of_not_ge hgt) hmA
        have hy'A : inducedMap T A y ∈ A := by
          rwa [inducedMap_of_firstReturnTime_eq_nat hret]
        have hy'_fin : ∀ j : ℕ,
            firstReturnTime T A ((inducedMap T A)^[j] (inducedMap T A y)) ≠ ⊤ := fun j ↦ by
          simpa only [iterate_succ_apply] using hy_fin (j + 1)
        have hm_sub : T^[m - r] (inducedMap T A y) = T^[m] y := by
          rw [inducedMap_of_firstReturnTime_eq_nat hret, ← iterate_add_apply,
            Nat.sub_add_cancel hrm]
        obtain ⟨j, hj⟩ := ih (m - r) (by omega) hy'A hy'_fin (hm_sub.symm ▸ hmA)
        exact ⟨j + 1, by rw [← hm_sub, hj, iterate_succ_apply]⟩

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of Kakutani's induced transformation `inducedMap T A` for measurable `T` and `A`.
-/
lemma measurable_inducedMap {T : X → X} {A : Set X}
    (hT : Measurable T) (hA : MeasurableSet A) : Measurable (inducedMap T A) := by
  have hmeas_ret : Measurable (firstReturnTime T A) := measurable_firstReturnTime hT hA
  intro B hB
  have hdecomp : inducedMap T A ⁻¹' B =
      (B ∩ (firstReturnTime T A ⁻¹' {⊤})) ∪
        ⋃ n : ℕ, (T^[n] ⁻¹' B ∩ (firstReturnTime T A ⁻¹' {(n : ℕ∞)})) := by
    ext x
    cases h : firstReturnTime T A x using ENat.recTopCoe with
    | top => simp [h]
    | coe n =>
      simp only [Set.mem_preimage, inducedMap_of_firstReturnTime_eq_nat h, Set.mem_union,
        Set.mem_inter_iff, Set.mem_singleton_iff, h, ENat.natCast_ne_top, and_false, false_or,
        Set.mem_iUnion, Nat.cast_inj]
      exact ⟨fun hxB ↦ ⟨n, hxB, rfl⟩, fun ⟨_, hmB, hnm⟩ ↦ hnm ▸ hmB⟩
  rw [hdecomp]
  refine (hB.inter (hmeas_ret (measurableSet_singleton ⊤))).union ?_
  exact MeasurableSet.iUnion fun n ↦
    (hT.iterate n hB).inter (hmeas_ret (measurableSet_singleton (n : ℕ∞)))

/-- For a measurable equivalence `e : X ≃ᵐ X` preserving a finite measure `μ` and any measurable
subset `A`, Kakutani's induced transformation `inducedMap e A` preserves `μ.restrict A`. -/
theorem MeasurePreserving.inducedMap_restrict {e : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ]
    (he : MeasurePreserving e μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap e A) (μ.restrict A) (μ.restrict A) := by
  have hmeas_ind : Measurable (inducedMap e A) := measurable_inducedMap e.measurable hA
  have hmeas_ret : Measurable (firstReturnTime e A) := measurable_firstReturnTime e.measurable hA
  refine ⟨hmeas_ind, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hmeas_ind hB, Measure.restrict_apply (hmeas_ind hB),
    Measure.restrict_apply hB]
  let C : ℕ → Set X := fun n ↦ {x ∈ A | firstReturnTime e A x = (n : ℕ∞)}
  let N₀ : Set X := {x ∈ A | firstReturnTime e A x = ⊤}
  have hCm : ∀ n : ℕ, MeasurableSet (C n) := fun n ↦
    hA.inter (hmeas_ret (measurableSet_singleton (n : ℕ∞)))
  have hμN₀ : μ N₀ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [he.ae_firstReturnTime_ne_top hA.nullMeasurableSet] with x hx hxN
    exact hx hxN.1 hxN.2
  have hA_decomp : A = N₀ ∪ ⋃ n : ℕ, C n := by
    ext x
    cases h : firstReturnTime e A x using ENat.recTopCoe with
    | top => simp [N₀, C, h]
    | coe n =>
      simp only [Set.mem_union, N₀, Set.mem_ofPred_eq, h, ENat.natCast_ne_top, and_false, false_or,
        Set.mem_iUnion, C, Nat.cast_inj]
      exact ⟨fun hxA ↦ ⟨n, hxA, rfl⟩, fun ⟨_, hxA, _⟩ ↦ hxA⟩
  have hdisjC : Pairwise (Function.onFun Disjoint C) := pairwiseDisjoint_returnCells e A
  have hdisjImg : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ (e : X → X)^[n] '' C n) :=
    pairwiseDisjoint_image_returnCells e.injective A
  have hImg_sub : ∀ n : ℕ, (e : X → X)^[n] '' C n ⊆ A := by
    rintro n _ ⟨x, hx, rfl⟩
    exact (firstReturnTime_eq_nat_iff.mp hx.2).2.1
  have hEmb : ∀ n : ℕ, MeasurableEmbedding (e : X → X)^[n] :=
    measurableEmbedding_iterate e.measurableEmbedding
  have hImg_meas : ∀ n : ℕ, MeasurableSet ((e : X → X)^[n] '' C n) := fun n ↦
    (hEmb n).measurableSet_image.mpr (hCm n)
  have hImg_measure : ∀ n : ℕ, μ ((e : X → X)^[n] '' C n) = μ (C n) := fun n ↦ by
    have hpre : (e : X → X)^[n] ⁻¹' ((e : X → X)^[n] '' C n) = C n :=
      Set.preimage_image_eq (C n) (e.injective.iterate n)
    rw [← (he.iterate n).measure_preimage_emb (hEmb n), hpre]
  have hμA_sum : μ A = ∑' n : ℕ, μ (C n) := by
    have hdisj_N₀ : Disjoint N₀ (⋃ n : ℕ, C n) := Set.disjoint_left.mpr fun _ hxN hxU ↦ by
      rcases Set.mem_iUnion.mp hxU with ⟨n, hxn⟩
      exact ENat.natCast_ne_top n (hxn.2.symm.trans hxN.2)
    calc
      μ A = μ (N₀ ∪ ⋃ n : ℕ, C n) := by rw [← hA_decomp]
      _ = μ N₀ + μ (⋃ n : ℕ, C n) := measure_union hdisj_N₀ (MeasurableSet.iUnion hCm)
      _ = ∑' n : ℕ, μ (C n) := by rw [hμN₀, zero_add, measure_iUnion hdisjC hCm]
  have hUnion_sub : (⋃ n : ℕ, (e : X → X)^[n] '' C n) ⊆ A := Set.iUnion_subset hImg_sub
  have hUnion_meas : MeasurableSet (⋃ n : ℕ, (e : X → X)^[n] '' C n) :=
    MeasurableSet.iUnion hImg_meas
  have hUnion_measure : μ (⋃ n : ℕ, (e : X → X)^[n] '' C n) = μ A := by
    rw [measure_iUnion hdisjImg hImg_meas]
    simp_rw [hImg_measure]
    exact hμA_sum.symm
  have hdiff_zero : μ (A \ ⋃ n : ℕ, (e : X → X)^[n] '' C n) = 0 := by
    rw [measure_sdiff hUnion_sub hUnion_meas.nullMeasurableSet (measure_ne_top μ _),
      hUnion_measure, tsub_self]
  have hpre_decomp : inducedMap e A ⁻¹' B ∩ A =
      (B ∩ N₀) ∪ ⋃ n : ℕ, (((e : X → X)^[n] ⁻¹' B) ∩ C n) := by
    ext x
    cases h : firstReturnTime e A x using ENat.recTopCoe with
    | top => simp [N₀, C, h]
    | coe n =>
      simp only [Set.mem_inter_iff, Set.mem_preimage, inducedMap_of_firstReturnTime_eq_nat h,
        Set.mem_union, N₀, Set.mem_ofPred_eq, h, ENat.natCast_ne_top, and_false, false_or,
        Set.mem_iUnion, C, Nat.cast_inj]
      exact ⟨fun ⟨hxB, hxA⟩ ↦ ⟨n, hxB, hxA, rfl⟩,
        fun ⟨_, hxB, hxA, hnm⟩ ↦ ⟨hnm ▸ hxB, hxA⟩⟩
  have hμBN₀ : μ (B ∩ N₀) = 0 := measure_mono_null Set.inter_subset_right hμN₀
  have hdisj_pre : Disjoint (B ∩ N₀) (⋃ n : ℕ, (((e : X → X)^[n] ⁻¹' B) ∩ C n)) :=
    Set.disjoint_left.mpr fun _ hxN hxU ↦ by
      rcases Set.mem_iUnion.mp hxU with ⟨n, _, hxn⟩
      exact ENat.natCast_ne_top n (hxn.2.symm.trans hxN.2.2)
  have hdisj_preC : Pairwise (Function.onFun Disjoint
      fun n : ℕ ↦ ((e : X → X)^[n] ⁻¹' B) ∩ C n) :=
    fun _ _ hmn ↦ (hdisjC hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_preC : ∀ n : ℕ, MeasurableSet (((e : X → X)^[n] ⁻¹' B) ∩ C n) := fun n ↦
    (e.measurable.iterate n hB).inter (hCm n)
  have hstep : ∀ n : ℕ, μ (((e : X → X)^[n] ⁻¹' B) ∩ C n) =
      μ (B ∩ ((e : X → X)^[n] '' C n)) := fun n ↦ by
    have hpre_eq : (e : X → X)^[n] ⁻¹' (B ∩ ((e : X → X)^[n] '' C n)) =
        ((e : X → X)^[n] ⁻¹' B) ∩ C n := by
      rw [Set.preimage_inter, Set.preimage_image_eq (C n) (e.injective.iterate n)]
    rw [← (he.iterate n).measure_preimage_emb (hEmb n) (B ∩ ((e : X → X)^[n] '' C n)), hpre_eq]
  calc
    μ (inducedMap e A ⁻¹' B ∩ A)
      = μ ((B ∩ N₀) ∪ ⋃ n : ℕ, (((e : X → X)^[n] ⁻¹' B) ∩ C n)) := by rw [hpre_decomp]
    _ = μ (B ∩ N₀) + μ (⋃ n : ℕ, (((e : X → X)^[n] ⁻¹' B) ∩ C n)) :=
        measure_union hdisj_pre (MeasurableSet.iUnion hmeas_preC)
    _ = ∑' n : ℕ, μ (((e : X → X)^[n] ⁻¹' B) ∩ C n) := by
        rw [hμBN₀, zero_add, measure_iUnion hdisj_preC hmeas_preC]
    _ = ∑' n : ℕ, μ (B ∩ ((e : X → X)^[n] '' C n)) := by simp_rw [hstep]
    _ = μ (⋃ n : ℕ, (B ∩ ((e : X → X)^[n] '' C n))) := by
        rw [measure_iUnion
          (fun _ _ hmn ↦ (hdisjImg hmn).mono Set.inter_subset_right Set.inter_subset_right)
          (fun n ↦ hB.inter (hImg_meas n))]
    _ = μ (B ∩ ⋃ n : ℕ, (e : X → X)^[n] '' C n) := by rw [Set.inter_iUnion]
    _ = μ ((B ∩ A) \ (A \ ⋃ n : ℕ, (e : X → X)^[n] '' C n)) := by
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hxB, hxU⟩ ↦ ⟨⟨hxB, hUnion_sub hxU⟩, fun ⟨_, hnotU⟩ ↦ hnotU hxU⟩,
          fun ⟨⟨hxB, hxA⟩, hnot⟩ ↦ ⟨hxB, by_contra fun hnotU ↦ hnot ⟨hxA, hnotU⟩⟩⟩
    _ = μ (B ∩ A) := measure_sdiff_null hdiff_zero

/-- Kakutani's theorem: for an ergodic measurable equivalence `e : X ≃ᵐ X` on a finite measure space
and any measurable subset `A`, the induced transformation `inducedMap e A` is ergodic with respect
to `μ.restrict A`. -/
theorem _root_.Ergodic.inducedMap_restrict {e : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ]
    (he : Ergodic e μ) {A : Set X} (hA : MeasurableSet A) :
    Ergodic (inducedMap e A) (μ.restrict A) := by
  have hmp : MeasurePreserving (inducedMap e A) (μ.restrict A) (μ.restrict A) :=
    he.toMeasurePreserving.inducedMap_restrict hA
  by_cases hμA : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr hμA]
    exact Ergodic.zero_measure hmp.measurable
  · refine Ergodic.of_preimage_eq hmp fun s hs hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    let C₁ : Set X := s ∩ A
    let C₂ : Set X := sᶜ ∩ A
    have hC₂m : MeasurableSet C₂ := hs.compl.inter hA
    by_cases hμC₂ : μ C₂ = 0
    · right
      rw [ae_eq_univ_iff_measure_eq hs.nullMeasurableSet, Measure.restrict_apply hs,
        Measure.restrict_apply_univ]
      have hsplit : μ C₁ + μ C₂ = μ A := by
        rw [← measure_union (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)
          hC₂m]
        congr 1
        change (s ∩ A) ∪ (sᶜ ∩ A) = A
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
      simpa [C₁, hμC₂] using hsplit
    · left
      rw [ae_eq_empty, Measure.restrict_apply hs]
      let N₀ : Set X := {x ∈ A | firstReturnTime e A x = ⊤}
      have hN₀m : MeasurableSet N₀ :=
        hA.inter (measurable_firstReturnTime e.measurable hA (measurableSet_singleton ⊤))
      have hμN₀ : μ N₀ = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [he.toMeasurePreserving.ae_firstReturnTime_ne_top hA.nullMeasurableSet]
          with x hx hxN
        exact hx hxN.1 hxN.2
      have hresN₀ : (μ.restrict A) N₀ = 0 := by
        rw [Measure.restrict_apply hN₀m, Set.inter_eq_left.mpr fun _ (hx : _ ∈ N₀) ↦ hx.1]
        exact hμN₀
      let N : Set X := ⋃ j : ℕ, (inducedMap e A)^[j] ⁻¹' N₀
      have hresN : (μ.restrict A) N = 0 := measure_iUnion_null_iff.mpr fun j ↦ by
        rw [(hmp.iterate j).measure_preimage hN₀m.nullMeasurableSet]
        exact hresN₀
      have hμAN : μ (N ∩ A) = 0 := by
        have hNm : MeasurableSet N :=
          MeasurableSet.iUnion fun j ↦ hmp.measurable.iterate j hN₀m
        simpa only [Measure.restrict_apply hNm] using hresN
      have hmaps_iter : ∀ j : ℕ, Set.MapsTo (inducedMap e A)^[j] A A :=
        fun j ↦ (mapsTo_inducedMap (e : X → X) A).iterate j
      have hinv_iter : ∀ k : ℕ, (inducedMap e A)^[k] ⁻¹' s = s := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [iterate_succ, Set.preimage_comp, ih, hinv]
      have hsub_compl : C₁ \ N ⊆ (orbitSweep e C₂)ᶜ := by
        intro x ⟨hxC₁, hxN⟩ hxSweep
        rcases mem_orbitSweep_iff.mp hxSweep with ⟨m, hmC₂⟩
        have hx_fin : ∀ j : ℕ, firstReturnTime e A ((inducedMap e A)^[j] x) ≠ ⊤ := fun j htop ↦
          hxN (Set.mem_iUnion.mpr ⟨j, hmaps_iter j hxC₁.2, htop⟩)
        obtain ⟨j, hj⟩ := exists_iterate_inducedMap_eq_of_mem m hxC₁.2 hx_fin hmC₂.2
        have hxj_s : (inducedMap e A)^[j] x ∈ s := by
          change x ∈ (inducedMap e A)^[j] ⁻¹' s
          rw [hinv_iter j]
          exact hxC₁.1
        exact hmC₂.1 (hj ▸ hxj_s)
      have hsweep_univ : μ (orbitSweep e C₂) = μ Set.univ :=
        he.measure_orbitSweep_eq_univ hC₂m hμC₂
      have hcompl_zero : μ (orbitSweep e C₂)ᶜ = 0 := by
        have hadd : μ (orbitSweep e C₂) + μ (orbitSweep e C₂)ᶜ = μ Set.univ :=
          measure_add_measure_compl (measurableSet_orbitSweep e.measurable hC₂m)
        rw [hsweep_univ] at hadd
        exact (ENNReal.add_right_inj (measure_ne_top μ Set.univ)).mp (by simpa using hadd)
      have hC₁_sub : C₁ ⊆ (C₁ \ N) ∪ (N ∩ A) := fun x hx ↦ by
        by_cases hxN : x ∈ N
        · exact Or.inr ⟨hxN, hx.2⟩
        · exact Or.inl ⟨hx, hxN⟩
      exact measure_mono_null hC₁_sub
        (measure_union_null (measure_mono_null hsub_compl hcompl_zero) hμAN)

end MeasurableAndErgodic

end InducedMap

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma int_add_one_iterate (n : ℕ) (x : ℤ) : ((· + 1 : ℤ → ℤ)^[n]) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    push_cast
    omega

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, `0 ∈ {0, 2}` has finite first return time `2`. -/
theorem firstReturnTime_int_add_one_zero_two_zero :
    firstReturnTime (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 0 = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, firstReturnTime_eq_nat_iff]
  refine ⟨by omega, by simp [int_add_one_iterate], fun m hm1 hm2 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  simp

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, Kakutani's induced map on `{0, 2}` sends `0` to `2`.
-/
theorem inducedMap_int_add_one_zero_two_zero :
    inducedMap (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 0 = 2 := by
  rw [inducedMap_def, firstReturnTime_int_add_one_zero_two_zero]
  rfl

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, `1 ∉ {0, 2}` has first hitting time `1`. -/
theorem firstReturnTime_int_add_one_zero_two_one :
    firstReturnTime (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 1 = 1 :=
  firstReturnTime_eq_one_of_mem_preimage (by simp)

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, Kakutani's induced map on `{0, 2}` sends `1` to `2`.
-/
theorem inducedMap_int_add_one_zero_two_one :
    inducedMap (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 1 = 2 := by
  rw [inducedMap_def, firstReturnTime_int_add_one_zero_two_one]
  rfl

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, `2 ∈ {0, 2}` never re-enters `{0, 2}` (`= ⊤`). -/
theorem firstReturnTime_int_add_one_zero_two_two :
    firstReturnTime (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 2 = ⊤ := by
  rw [firstReturnTime_eq_top_iff]
  intro n hn1
  simp only [int_add_one_iterate, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Under the unit shift `x ↦ x + 1` on `ℤ`, Kakutani's induced map on `{0, 2}` fixes `2`. -/
theorem inducedMap_int_add_one_zero_two_two :
    inducedMap (· + 1 : ℤ → ℤ) ({0, 2} : Set ℤ) 2 = 2 :=
  inducedMap_of_firstReturnTime_eq_top firstReturnTime_int_add_one_zero_two_two

/-- For every `n ≥ 1`, there exist a nontrivial type `X`, a self-map `T : X → X`, a set `A ⊆ X`,
and a point `x ∈ A` with `firstReturnTime T A x = (n : ℕ∞)`. -/
theorem exists_nontrivial_firstReturnTime_eq_nat (n : ℕ) (hn : 1 ≤ n) :
    ∃ (X : Type) (T : X → X) (A : Set X) (x : X),
      Nontrivial X ∧ x ∈ A ∧ firstReturnTime T A x = (n : ℕ∞) := by
  refine ⟨ℤ, (· + 1), {0, (n : ℤ)}, 0, inferInstance, by simp, ?_⟩
  rw [firstReturnTime_eq_nat_iff]
  refine ⟨hn, by simp [int_add_one_iterate], fun m hm1 hmn ↦ ?_⟩
  simp only [int_add_one_iterate, zero_add, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- There exist a nontrivial type `X`, a self-map `T : X → X`, a set `A ⊆ X`, and a point `x ∈ A`
with `firstReturnTime T A x = ⊤`. -/
theorem exists_nontrivial_firstReturnTime_eq_top :
    ∃ (X : Type) (T : X → X) (A : Set X) (x : X),
      Nontrivial X ∧ x ∈ A ∧ firstReturnTime T A x = ⊤ :=
  ⟨ℤ, (· + 1), {0, 2}, 2, inferInstance, by simp, firstReturnTime_int_add_one_zero_two_two⟩

end Witnesses

end MeasureTheory

end
