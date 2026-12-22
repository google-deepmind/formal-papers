module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Sups

/-!
# Set-Family Traces, Strong Shattering, and VC-Dimension Calculus

Given a finite set family `𝒜 : Finset (Finset α)` over an arbitrary (not necessarily finite) ground
type `α`, its *trace* (or restriction) onto a finite subset `X : Finset α` is the finite family
`𝒜.trace X = {X ∩ A | A ∈ 𝒜}`. Combining Pajor's inequality `#𝒜 ≤ #𝒜.shatterer` applied to
`𝒜.trace X` with the exact trace shattering characterization
`(𝒜.trace X).Shatters S ↔ S ⊆ X ∧ 𝒜.Shatters S` yields the localized Sauer–Shelah–Perles bound
`#(𝒜.trace X) ≤ ∑ k ∈ Iic 𝒜.vcDim, (#X).choose k` without requiring `[Fintype α]`, together with
sharpness on the Hamming ball `Finset.powersetCardLe d X = {T ∈ X.powerset | #T ≤ d}`.

This module also develops *strong shattering* (`Finset.StronglyShatters`, witnessing a fixed subset
`C` disjoint from `S` with `T ∪ C ∈ 𝒜` for all `T ⊆ S`), proves its equivalence with ordinary
shattering and membership on downward-closed families, separates strong shattering from ordinary
shattering via the explicit 4-set family `{∅, {x₀}, {x₁}, {x₀, x₁, x₂}}` of VC-dimension `2`, and
establishes the invariance and binary-operation calculus of shattering and VC-dimension under
symmetric-difference translation (`Finset.symmDiffFamily`), set-wise complementation (`𝒜ᶜˢ`),
family union (`𝒜 ∪ ℬ`), and pairwise intersection (`𝒜 ⊼ ℬ`).

## Main declarations

* `Finset.trace`: the trace `𝒜.image fun A ↦ X ∩ A` of `𝒜` onto `X`, together with functoriality
  (`trace_trace`, `trace_idem`, `trace_union`), shattering characterizations
  (`shatters_iff_trace_eq_powerset`, `shatters_iff_card_trace_eq`, `shatters_trace_iff`,
  `shatterer_trace`), and VC-dimension bounds (`vcDim_trace_le_min`).
* `Finset.card_trace_le_sum_vcDim`, `Finset.card_trace_le_sum_of_vcDim_le`,
  `Finset.card_le_sum_vcDim`: localized and global Sauer–Shelah–Perles bounds.
* `Finset.powersetCardLe`: the Hamming ball `{T ∈ X.powerset | #T ≤ d}` of subsets of `X` of
  cardinality at most `d`, with exact cardinality (`card_powersetCardLe`,
  `card_powersetCardLe_eq_sum_Iic`), downward-closedness (`isLowerSet_powersetCardLe`), shattering
  characterization (`shatters_powersetCardLe_iff`, `shatterer_powersetCardLe`), and exact
  VC-dimension (`vcDim_powersetCardLe`).
* `Finset.StronglyShatters`: strong shattering of `S` by `𝒜`, implication to ordinary shattering
  (`StronglyShatters.shatters`, `StronglyShatters.two_pow_le_card`), monotonicity, lower-set
  collapse (`IsLowerSet.stronglyShatters_iff_mem`, `IsLowerSet.stronglyShatters_iff_shatters`), and
  strict separation (`Finset.strongShatterSepFamily`, `Finset.exists_stronglyShatters_int`,
  `Finset.exists_shatters_not_stronglyShatters_int`).
* `Finset.vcDim_empty`, `Finset.vcDim_singleton`, `Finset.exists_shatters_card_eq_vcDim`:
  boundary evaluations and attainment of VC-dimension on nonempty families.
* `Finset.symmDiffFamily`: symmetric-difference translation `𝒜.image fun A ↦ symmDiff B A`, proving
  involutivity and invariance of cardinality, shattering, shatterers, and VC-dimension, with
  set-complement corollaries (`shatters_compls_iff`, `shatterer_compls`, `vcDim_compls`) and trace
  growth bounds for `𝒜 ∪ ℬ` and `𝒜 ⊼ ℬ` (`card_trace_union_le`, `card_trace_infs_le`,
  `card_trace_infs_le_mul_sum_vcDim`).

## References

* Zilin Jiang, Amir Yehudayoff, *An isoperimetric inequality for Hamming balls and local
  expansion in hypercubes*, arXiv:1807.00626 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily symmDiff

namespace Finset

/-! ### Hamming balls of bounded cardinality -/

section PowersetCardLe

variable {α : Type*}

/-- The Hamming ball `{T ∈ X.powerset | #T ≤ d}` of all subsets of `X` of cardinality at most
`d`. -/
def powersetCardLe (d : ℕ) (X : Finset α) : Finset (Finset α) :=
  {T ∈ X.powerset | #T ≤ d}

/-- Definitional unfolding of `Finset.powersetCardLe`. -/
theorem powersetCardLe_def (d : ℕ) (X : Finset α) :
    powersetCardLe d X = {T ∈ X.powerset | #T ≤ d} :=
  rfl

/-- Membership characterization for the Hamming ball `Finset.powersetCardLe`. -/
@[simp, grind =]
theorem mem_powersetCardLe {d : ℕ} {X T : Finset α} :
    T ∈ powersetCardLe d X ↔ T ⊆ X ∧ #T ≤ d := by
  rw [powersetCardLe, mem_filter, mem_powerset]

/-- The empty set belongs to every Hamming ball `powersetCardLe d X`. -/
theorem empty_mem_powersetCardLe (d : ℕ) (X : Finset α) : ∅ ∈ powersetCardLe d X := by
  simp

/-- Every Hamming ball `powersetCardLe d X` is nonempty. -/
theorem powersetCardLe_nonempty (d : ℕ) (X : Finset α) : (powersetCardLe d X).Nonempty :=
  ⟨∅, empty_mem_powersetCardLe d X⟩

/-- The Hamming ball of radius `0` inside `X` consists solely of the empty set. -/
@[simp]
theorem powersetCardLe_zero (X : Finset α) : powersetCardLe 0 X = {∅} := by
  ext T
  simp only [mem_powersetCardLe, Nat.le_zero, card_eq_zero, mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ empty_subset X, h⟩⟩

/-- Every Hamming ball inside the empty set consists solely of the empty set. -/
@[simp]
theorem powersetCardLe_empty (d : ℕ) : powersetCardLe d (∅ : Finset α) = {∅} := by
  ext T
  simp only [mem_powersetCardLe, subset_empty, mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Monotonicity of `powersetCardLe d X` in the radius `d`. -/
theorem powersetCardLe_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (X : Finset α) :
    powersetCardLe d₁ X ⊆ powersetCardLe d₂ X := fun _T hT ↦ by
  rw [mem_powersetCardLe] at hT ⊢
  exact ⟨hT.1, hT.2.trans hd⟩

/-- Monotonicity of `powersetCardLe d X` in the ambient set `X`. -/
theorem powersetCardLe_mono_right (d : ℕ) {X Y : Finset α} (hXY : X ⊆ Y) :
    powersetCardLe d X ⊆ powersetCardLe d Y := fun _T hT ↦ by
  rw [mem_powersetCardLe] at hT ⊢
  exact ⟨hT.1.trans hXY, hT.2⟩

/-- When `#X ≤ d`, the Hamming ball `powersetCardLe d X` equals the full powerset `X.powerset`. -/
theorem powersetCardLe_eq_powerset_of_card_le {d : ℕ} {X : Finset α} (hX : #X ≤ d) :
    powersetCardLe d X = X.powerset := by
  ext T
  simp only [mem_powersetCardLe, mem_powerset, and_iff_left_iff_imp]
  exact fun hTX ↦ (card_le_card hTX).trans hX

/-- Decomposition of the Hamming ball `powersetCardLe d X` into fixed-cardinality slices
`powersetCard k X` for `0 ≤ k < d + 1`. -/
theorem powersetCardLe_eq_biUnion [DecidableEq α] (d : ℕ) (X : Finset α) :
    powersetCardLe d X = (range (d + 1)).biUnion fun k ↦ powersetCard k X := by
  ext T
  simp only [mem_powersetCardLe, mem_biUnion, mem_range, mem_powersetCard, Nat.lt_succ_iff]
  exact ⟨fun ⟨hTX, hTd⟩ ↦ ⟨#T, hTd, hTX, rfl⟩, fun ⟨_, hk, hTX, hcard⟩ ↦ ⟨hTX, hcard ▸ hk⟩⟩

/-- Exact cardinality of the Hamming ball `powersetCardLe d X` as a sum over `range (d + 1)`. -/
theorem card_powersetCardLe (d : ℕ) (X : Finset α) :
    #(powersetCardLe d X) = ∑ k ∈ range (d + 1), (#X).choose k := by
  classical
  rw [powersetCardLe_eq_biUnion, card_biUnion]
  · simp_rw [card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.2 fun T hTi hTj ↦
      hij ((mem_powersetCard.1 hTi).2.symm.trans (mem_powersetCard.1 hTj).2)

/-- Exact cardinality of the Hamming ball `powersetCardLe d X` indexed by `Iic d`. -/
theorem card_powersetCardLe_eq_sum_Iic (d : ℕ) (X : Finset α) :
    #(powersetCardLe d X) = ∑ k ∈ Iic d, (#X).choose k := by
  rw [card_powersetCardLe, Nat.range_succ_eq_Iic]

/-- The Hamming ball `powersetCardLe d X` is a downward-closed family (lower set) of finite
subsets. -/
theorem isLowerSet_powersetCardLe (d : ℕ) (X : Finset α) :
    IsLowerSet (powersetCardLe d X : Set (Finset α)) := fun _S _T hTS hS ↦ by
  rw [mem_coe, mem_powersetCardLe] at hS ⊢
  exact ⟨hTS.trans hS.1, (card_le_card hTS).trans hS.2⟩

end PowersetCardLe

/-! ### Traces, strong shattering, and symmetric-difference shifts -/

section Defs

variable {α : Type*} [DecidableEq α]

/-- The trace (or restriction) `{X ∩ A | A ∈ 𝒜}` of a finite set family `𝒜` onto a finite subset
`X`. -/
def trace (𝒜 : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  𝒜.image fun A ↦ X ∩ A

/-- Definitional unfolding of `Finset.trace`. -/
theorem trace_def (𝒜 : Finset (Finset α)) (X : Finset α) :
    𝒜.trace X = 𝒜.image fun A ↦ X ∩ A :=
  rfl

/-- Membership characterization for `Finset.trace`. -/
@[simp, grind =]
theorem mem_trace {𝒜 : Finset (Finset α)} {X T : Finset α} :
    T ∈ 𝒜.trace X ↔ ∃ A ∈ 𝒜, X ∩ A = T :=
  mem_image

/-- Strong shattering: `𝒜` strongly shatters `S` if there exists a finite witness `C` disjoint
from `S` such that `T ∪ C ∈ 𝒜` for every subset `T ⊆ S`. -/
def StronglyShatters (𝒜 : Finset (Finset α)) (S : Finset α) : Prop :=
  ∃ C : Finset α, Disjoint S C ∧ ∀ ⦃T⦄, T ⊆ S → T ∪ C ∈ 𝒜

/-- Definitional unfolding of `Finset.StronglyShatters`. -/
theorem stronglyShatters_def (𝒜 : Finset (Finset α)) (S : Finset α) :
    𝒜.StronglyShatters S = (∃ C : Finset α, Disjoint S C ∧ ∀ ⦃T⦄, T ⊆ S → T ∪ C ∈ 𝒜) :=
  rfl

/-- Explicit existential characterization of `Finset.StronglyShatters`. -/
@[grind =]
theorem stronglyShatters_iff {𝒜 : Finset (Finset α)} {S : Finset α} :
    𝒜.StronglyShatters S ↔ ∃ C : Finset α, Disjoint S C ∧ ∀ ⦃T⦄, T ⊆ S → T ∪ C ∈ 𝒜 :=
  Iff.rfl

/-- Symmetric-difference translation `{B ∆ A | A ∈ 𝒜}` of a finite set family `𝒜` by a finite
set `B`. -/
def symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  𝒜.image fun A ↦ symmDiff B A

/-- Definitional unfolding of `Finset.symmDiffFamily`. -/
theorem symmDiffFamily_def (B : Finset α) (𝒜 : Finset (Finset α)) :
    symmDiffFamily B 𝒜 = 𝒜.image fun A ↦ symmDiff B A :=
  rfl

/-- Membership characterization for `Finset.symmDiffFamily`. -/
@[simp, grind =]
theorem mem_symmDiffFamily {B : Finset α} {𝒜 : Finset (Finset α)} {T : Finset α} :
    T ∈ symmDiffFamily B 𝒜 ↔ ∃ A ∈ 𝒜, symmDiff B A = T :=
  mem_image

end Defs

/-! ### Functoriality of traces and shattering characterizations -/

section TraceProperties

variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)} {X Y S : Finset α}

/-- Tracing the empty set family onto `X` yields the empty family. -/
@[simp]
theorem trace_empty_left (X : Finset α) : (∅ : Finset (Finset α)).trace X = ∅ :=
  image_empty _

/-- Tracing a nonempty set family onto the empty set yields `{∅}`. -/
theorem trace_empty_right_of_nonempty (h𝒜 : 𝒜.Nonempty) : 𝒜.trace ∅ = {∅} := by
  obtain ⟨A, hA⟩ := h𝒜
  ext T
  simp only [mem_trace, empty_inter, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hT ↦ ⟨A, hA, hT.symm⟩⟩

/-- Tracing `𝒜` onto `∅` yields the empty family if and only if `𝒜` is empty. -/
@[simp]
theorem trace_empty_right_eq_empty_iff : 𝒜.trace ∅ = ∅ ↔ 𝒜 = ∅ :=
  image_eq_empty

/-- Tracing `𝒜` onto `X` yields the empty family if and only if `𝒜` is empty. -/
theorem trace_eq_empty_iff : 𝒜.trace X = ∅ ↔ 𝒜 = ∅ :=
  image_eq_empty

/-- The trace `𝒜.trace X` is nonempty if and only if `𝒜` is nonempty. -/
@[simp]
theorem trace_nonempty_iff : (𝒜.trace X).Nonempty ↔ 𝒜.Nonempty :=
  image_nonempty

/-- Tracing a singleton family `{A}` onto `X` yields `{X ∩ A}`. -/
@[simp]
theorem trace_singleton_left (A X : Finset α) : ({A} : Finset (Finset α)).trace X = {X ∩ A} :=
  image_singleton _ _

/-- Tracing `𝒜` onto the ambient `univ` of a finite type returns `𝒜`. -/
@[simp]
theorem trace_univ [Fintype α] (𝒜 : Finset (Finset α)) : 𝒜.trace univ = 𝒜 := by
  simp [trace]

/-- Iterated trace functoriality: `(𝒜.trace X).trace Y = 𝒜.trace (Y ∩ X)`. -/
theorem trace_trace (𝒜 : Finset (Finset α)) (X Y : Finset α) :
    (𝒜.trace X).trace Y = 𝒜.trace (Y ∩ X) := by
  rw [trace, trace, image_image]
  simp_rw [Function.comp_def, ← inter_assoc, trace]

/-- Tracing onto the same subset `X` twice is idempotent. -/
@[simp]
theorem trace_idem (𝒜 : Finset (Finset α)) (X : Finset α) :
    (𝒜.trace X).trace X = 𝒜.trace X := by
  rw [trace_trace, inter_self]

/-- Distributivity of trace over family union. -/
theorem trace_union (𝒜 ℬ : Finset (Finset α)) (X : Finset α) :
    (𝒜 ∪ ℬ).trace X = 𝒜.trace X ∪ ℬ.trace X :=
  image_union _ _

/-- Monotonicity of trace in the set family. -/
@[gcongr]
theorem trace_mono_left (h : 𝒜 ⊆ ℬ) (X : Finset α) : 𝒜.trace X ⊆ ℬ.trace X :=
  image_subset_image h

/-- Every member of `𝒜.trace X` is a subset of `X`. -/
theorem trace_subset_powerset (𝒜 : Finset (Finset α)) (X : Finset α) :
    𝒜.trace X ⊆ X.powerset := by
  intro T hT
  obtain ⟨A, _, rfl⟩ := mem_trace.1 hT
  exact mem_powerset.2 inter_subset_left

/-- The trace onto `X` has cardinality at most `#𝒜`. -/
theorem card_trace_le_card (𝒜 : Finset (Finset α)) (X : Finset α) : #(𝒜.trace X) ≤ #𝒜 :=
  card_image_le

/-- The trace onto `X` has cardinality at most `2 ^ #X`. -/
theorem card_trace_le_two_pow (𝒜 : Finset (Finset α)) (X : Finset α) :
    #(𝒜.trace X) ≤ 2 ^ #X :=
  (card_le_card (trace_subset_powerset 𝒜 X)).trans_eq (card_powerset X)

/-- A family `𝒜` shatters `S` if and only if its trace onto `S` is `S.powerset`. -/
theorem shatters_iff_trace_eq_powerset : 𝒜.Shatters S ↔ 𝒜.trace S = S.powerset :=
  shatters_iff

/-- A family `𝒜` shatters `S` if and only if `#(𝒜.trace S) = 2 ^ #S`. -/
theorem shatters_iff_card_trace_eq : 𝒜.Shatters S ↔ #(𝒜.trace S) = 2 ^ #S := by
  rw [shatters_iff_trace_eq_powerset]
  refine ⟨fun h ↦ by rw [h, card_powerset], fun h ↦ eq_of_subset_of_card_le
    (trace_subset_powerset 𝒜 S) ?_⟩
  rw [card_powerset, h]

/-- The trace `𝒜.trace X` shatters `S` if and only if `S ⊆ X` and `𝒜` shatters `S`. -/
@[simp]
theorem shatters_trace_iff : (𝒜.trace X).Shatters S ↔ S ⊆ X ∧ 𝒜.Shatters S := by
  refine ⟨fun h ↦ ?_, fun ⟨hSX, hS⟩ T hTS ↦ ?_⟩
  · have hSX : S ⊆ X := by
      obtain ⟨U, hU, hSU⟩ := h.exists_superset
      obtain ⟨A, _, rfl⟩ := mem_trace.1 hU
      exact hSU.trans inter_subset_left
    refine ⟨hSX, fun T hTS ↦ ?_⟩
    obtain ⟨U, hU, hSU⟩ := h hTS
    obtain ⟨A, hA, rfl⟩ := mem_trace.1 hU
    refine ⟨A, hA, ?_⟩
    rw [← inter_assoc, inter_eq_left.2 hSX] at hSU
    exact hSU
  · obtain ⟨A, hA, rfl⟩ := hS hTS
    refine ⟨X ∩ A, mem_trace.2 ⟨A, hA, rfl⟩, ?_⟩
    rw [← inter_assoc, inter_eq_left.2 hSX]

/-- The shatterer of `𝒜.trace X` is the restriction of `𝒜.shatterer` to subsets of `X`. -/
theorem shatterer_trace (𝒜 : Finset (Finset α)) (X : Finset α) :
    (𝒜.trace X).shatterer = 𝒜.shatterer ∩ X.powerset := by
  ext S
  simp [mem_shatterer, and_comm]

/-- Tracing a set family onto `X` does not increase its VC-dimension. -/
theorem vcDim_trace_le (𝒜 : Finset (Finset α)) (X : Finset α) :
    (𝒜.trace X).vcDim ≤ 𝒜.vcDim := by
  rw [vcDim, vcDim, shatterer_trace]
  exact sup_mono inter_subset_left

/-- The VC-dimension of `𝒜.trace X` is bounded by `#X`. -/
theorem vcDim_trace_le_card (𝒜 : Finset (Finset α)) (X : Finset α) :
    (𝒜.trace X).vcDim ≤ #X := by
  rw [vcDim]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [shatterer_trace, mem_inter, mem_powerset] at hS
  exact card_le_card hS.2

/-- The VC-dimension of `𝒜.trace X` is at most `min 𝒜.vcDim #X`. -/
theorem vcDim_trace_le_min (𝒜 : Finset (Finset α)) (X : Finset α) :
    (𝒜.trace X).vcDim ≤ min 𝒜.vcDim #X :=
  le_min (vcDim_trace_le 𝒜 X) (vcDim_trace_le_card 𝒜 X)

end TraceProperties

/-! ### Localized Sauer–Shelah–Perles bound and Hamming-ball sharpness -/

section SauerShelah

variable {α : Type*} [DecidableEq α]

/-- **Localized Sauer–Shelah–Perles lemma**: for any ground type `α`, finite set family `𝒜`, and
finite subset `X`, the trace `𝒜.trace X` has cardinality at most
`∑ k ∈ Iic 𝒜.vcDim, (#X).choose k`. -/
theorem card_trace_le_sum_vcDim (𝒜 : Finset (Finset α)) (X : Finset α) :
    #(𝒜.trace X) ≤ ∑ k ∈ Iic 𝒜.vcDim, (#X).choose k := by
  have hsub : (𝒜.trace X).shatterer ⊆ powersetCardLe 𝒜.vcDim X := fun S hS ↦ by
    rw [mem_shatterer, shatters_trace_iff] at hS
    exact mem_powersetCardLe.2 ⟨hS.1, hS.2.card_le_vcDim⟩
  exact (card_le_card_shatterer (𝒜.trace X)).trans <|
    (card_le_card hsub).trans_eq (card_powersetCardLe_eq_sum_Iic 𝒜.vcDim X)

/-- Localized Sauer–Shelah–Perles trace bound under an explicit VC-dimension bound `𝒜.vcDim ≤ d`. -/
theorem card_trace_le_sum_of_vcDim_le {𝒜 : Finset (Finset α)} {d : ℕ} (hvc : 𝒜.vcDim ≤ d)
    (X : Finset α) : #(𝒜.trace X) ≤ ∑ k ∈ Iic d, (#X).choose k := by
  calc
    #(𝒜.trace X) ≤ ∑ k ∈ Iic 𝒜.vcDim, (#X).choose k := card_trace_le_sum_vcDim 𝒜 X
    _ = #(powersetCardLe 𝒜.vcDim X) := (card_powersetCardLe_eq_sum_Iic 𝒜.vcDim X).symm
    _ ≤ #(powersetCardLe d X) := card_le_card (powersetCardLe_mono_left hvc X)
    _ = ∑ k ∈ Iic d, (#X).choose k := card_powersetCardLe_eq_sum_Iic d X

/-- **Global Sauer–Shelah–Perles lemma**: on a finite ground type `α`, `#𝒜` is bounded by
`∑ k ∈ Iic 𝒜.vcDim, (Fintype.card α).choose k`. -/
theorem card_le_sum_vcDim [Fintype α] (𝒜 : Finset (Finset α)) :
    #𝒜 ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card α).choose k := by
  simpa only [trace_univ, card_univ] using card_trace_le_sum_vcDim 𝒜 univ

/-- The shatterer of the Hamming ball `powersetCardLe d X` equals `powersetCardLe d X` itself. -/
@[simp]
theorem shatterer_powersetCardLe (d : ℕ) (X : Finset α) :
    (powersetCardLe d X).shatterer = powersetCardLe d X :=
  shatterer_eq.2 (isLowerSet_powersetCardLe d X)

/-- The Hamming ball `powersetCardLe d X` shatters `S` if and only if `S ⊆ X` and `#S ≤ d`. -/
@[simp]
theorem shatters_powersetCardLe_iff {d : ℕ} {X S : Finset α} :
    (powersetCardLe d X).Shatters S ↔ S ⊆ X ∧ #S ≤ d := by
  rw [← mem_shatterer, shatterer_powersetCardLe, mem_powersetCardLe]

/-- The Hamming ball `powersetCardLe d X` has exact VC-dimension `min d #X` for all `d` and `X`. -/
@[simp]
theorem vcDim_powersetCardLe (d : ℕ) (X : Finset α) :
    (powersetCardLe d X).vcDim = min d #X := by
  apply le_antisymm
  · rw [vcDim, shatterer_powersetCardLe]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_powersetCardLe] at hS
    exact le_min hS.2 (card_le_card hS.1)
  · obtain ⟨S, hSX, hScard⟩ := exists_subset_card_eq (min_le_right d #X)
    have hSshat : (powersetCardLe d X).Shatters S :=
      shatters_powersetCardLe_iff.2 ⟨hSX, hScard.le.trans (min_le_left d #X)⟩
    exact hScard ▸ hSshat.card_le_vcDim

end SauerShelah

/-! ### Strong shattering hierarchy and separation -/

section StrongShattering

variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)} {S T : Finset α}

/-- Strong shattering implies ordinary shattering. -/
theorem StronglyShatters.shatters (h : 𝒜.StronglyShatters S) : 𝒜.Shatters S := by
  obtain ⟨C, hSC, hC⟩ := h
  intro U hUS
  refine ⟨U ∪ C, hC hUS, ?_⟩
  rw [inter_union_distrib_left, inter_eq_right.2 hUS, disjoint_iff_inter_eq_empty.1 hSC,
    union_empty]

/-- If `𝒜` strongly shatters `S`, then `2 ^ #S ≤ #𝒜`. -/
theorem StronglyShatters.two_pow_le_card (h : 𝒜.StronglyShatters S) : 2 ^ #S ≤ #𝒜 := by
  have htr := shatters_iff_card_trace_eq.1 h.shatters
  exact htr ▸ card_trace_le_card 𝒜 S

/-- Any set family that strongly shatters a set is nonempty. -/
protected theorem StronglyShatters.nonempty (h : 𝒜.StronglyShatters S) : 𝒜.Nonempty :=
  h.shatters.nonempty

/-- Strong shattering is covariant in the set family. -/
theorem StronglyShatters.mono_left (h𝒜ℬ : 𝒜 ⊆ ℬ) (h : 𝒜.StronglyShatters S) :
    ℬ.StronglyShatters S := by
  obtain ⟨C, hSC, hC⟩ := h
  exact ⟨C, hSC, fun _U hUS ↦ h𝒜ℬ (hC hUS)⟩

/-- Strong shattering is downward monotone in the shattered set. -/
theorem StronglyShatters.mono_right (hTS : T ⊆ S) (h : 𝒜.StronglyShatters S) :
    𝒜.StronglyShatters T := by
  obtain ⟨C, hSC, hC⟩ := h
  exact ⟨C, hSC.mono_left hTS, fun _U hUT ↦ hC (hUT.trans hTS)⟩

/-- A set family strongly shatters `∅` if and only if it is nonempty. -/
@[simp]
theorem stronglyShatters_empty : 𝒜.StronglyShatters ∅ ↔ 𝒜.Nonempty := by
  refine ⟨StronglyShatters.nonempty, fun ⟨C, hC⟩ ↦ ⟨C, disjoint_empty_left C, fun T hT ↦ ?_⟩⟩
  rw [subset_empty.1 hT, empty_union]
  exact hC

/-- For a downward-closed set family `𝒜`, `𝒜` strongly shatters `S` if and only if `S ∈ 𝒜`. -/
theorem IsLowerSet.stronglyShatters_iff_mem (h𝒜 : IsLowerSet (𝒜 : Set (Finset α))) :
    𝒜.StronglyShatters S ↔ S ∈ 𝒜 := by
  refine ⟨fun ⟨C, _, hC⟩ ↦ h𝒜 subset_union_left (hC Subset.rfl), fun hS ↦ ?_⟩
  refine ⟨∅, disjoint_empty_right S, fun T hTS ↦ ?_⟩
  rw [union_empty]
  exact h𝒜 hTS hS

/-- For a downward-closed set family `𝒜`, strong shattering coincides with ordinary shattering. -/
theorem IsLowerSet.stronglyShatters_iff_shatters (h𝒜 : IsLowerSet (𝒜 : Set (Finset α))) :
    𝒜.StronglyShatters S ↔ 𝒜.Shatters S := by
  rw [IsLowerSet.stronglyShatters_iff_mem h𝒜, ← mem_shatterer, shatterer_eq.2 h𝒜]

/-- Four-set family `{∅, {x₀}, {x₁}, {x₀, x₁, x₂}}` separating ordinary shattering from strong
shattering on `{x₀, x₁}` when `x₀, x₁, x₂` are pairwise distinct. -/
def strongShatterSepFamily (x₀ x₁ x₂ : α) : Finset (Finset α) :=
  {∅, {x₀}, {x₁}, {x₀, x₁, x₂}}

/-- Definitional unfolding of `Finset.strongShatterSepFamily`. -/
theorem strongShatterSepFamily_def (x₀ x₁ x₂ : α) :
    strongShatterSepFamily x₀ x₁ x₂ = {∅, {x₀}, {x₁}, {x₀, x₁, x₂}} :=
  rfl

/-- For any elements `x₀, x₁, x₂`, the family `strongShatterSepFamily x₀ x₁ x₂` shatters
`{x₀, x₁}`. -/
theorem shatters_strongShatterSepFamily (x₀ x₁ x₂ : α) :
    (strongShatterSepFamily x₀ x₁ x₂).Shatters {x₀, x₁} := by
  intro T hT
  by_cases h0 : x₀ ∈ T <;> by_cases h1 : x₁ ∈ T
  · refine ⟨{x₀, x₁, x₂}, by simp [strongShatterSepFamily], ?_⟩
    ext y
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hy, _⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rcases hy with rfl | rfl
      · exact h0
      · exact h1
    · have hyS := hT hy
      simp only [mem_insert, mem_singleton] at hyS
      rcases hyS with rfl | rfl <;> simp
  · refine ⟨{x₀}, by simp [strongShatterSepFamily], ?_⟩
    ext y
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ h0, fun hy ↦ ?_⟩
    have hyS := hT hy
    simp only [mem_insert, mem_singleton] at hyS
    rcases hyS with rfl | rfl
    · exact ⟨Or.inl rfl, rfl⟩
    · exact (h1 hy).elim
  · refine ⟨{x₁}, by simp [strongShatterSepFamily], ?_⟩
    ext y
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ h1, fun hy ↦ ?_⟩
    have hyS := hT hy
    simp only [mem_insert, mem_singleton] at hyS
    rcases hyS with rfl | rfl
    · exact (h0 hy).elim
    · exact ⟨Or.inr rfl, rfl⟩
  · refine ⟨∅, by simp [strongShatterSepFamily], ?_⟩
    rw [inter_empty, eq_comm, eq_empty_iff_forall_notMem]
    intro y hy
    have hyS := hT hy
    simp only [mem_insert, mem_singleton] at hyS
    rcases hyS with rfl | rfl
    · exact h0 hy
    · exact h1 hy

/-- For any `x₀ ≠ x₁` and any `x₂`, `strongShatterSepFamily x₀ x₁ x₂` has VC-dimension `2`. -/
theorem vcDim_strongShatterSepFamily {x₀ x₁ : α} (h01 : x₀ ≠ x₁) (x₂ : α) :
    (strongShatterSepFamily x₀ x₁ x₂).vcDim = 2 := by
  apply le_antisymm
  · rw [vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    have hcard𝒜 : #(strongShatterSepFamily x₀ x₁ x₂) ≤ 4 := by
      rw [strongShatterSepFamily]
      exact (card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (card_insert_le _ _).trans <| by simp
    have hpow : 2 ^ #S ≤ 4 := by
      have htr := shatters_iff_card_trace_eq.1 (mem_shatterer.1 hS)
      exact (htr ▸ card_trace_le_card _ S).trans hcard𝒜
    by_contra hgt
    push Not at hgt
    have h8 : 8 ≤ 2 ^ #S :=
      calc
        8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ #S := Nat.pow_le_pow_right (Nat.succ_pos 1) hgt
    omega
  · have hshat := shatters_strongShatterSepFamily x₀ x₁ x₂
    have hcard : #({x₀, x₁} : Finset α) = 2 := card_pair h01
    exact hcard ▸ hshat.card_le_vcDim

/-- Given pairwise distinct `x₀, x₁, x₂`, `strongShatterSepFamily x₀ x₁ x₂` does not strongly
shatter `{x₀, x₁}`. -/
theorem not_stronglyShatters_strongShatterSepFamily {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁)
    (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ¬ (strongShatterSepFamily x₀ x₁ x₂).StronglyShatters {x₀, x₁} := by
  rintro ⟨C, hSC, hC⟩
  have hCmem : C ∈ strongShatterSepFamily x₀ x₁ x₂ := by
    simpa only [empty_union] using hC (empty_subset {x₀, x₁})
  have hx₀C : x₀ ∉ C := disjoint_left.1 hSC (by simp)
  have hx₁C : x₁ ∉ C := disjoint_left.1 hSC (by simp)
  have hCempty : C = ∅ := by
    simp only [strongShatterSepFamily, mem_insert, mem_singleton] at hCmem
    rcases hCmem with rfl | rfl | rfl | rfl
    · rfl
    · exact (hx₀C (mem_singleton_self x₀)).elim
    · exact (hx₁C (mem_singleton_self x₁)).elim
    · exact (hx₀C (by simp)).elim
  subst hCempty
  have hSmem : ({x₀, x₁} : Finset α) ∈ strongShatterSepFamily x₀ x₁ x₂ := by
    simpa only [union_empty] using hC Subset.rfl
  simp only [strongShatterSepFamily, mem_insert, mem_singleton] at hSmem
  rcases hSmem with h | h | h | h
  · exact (insert_nonempty _ _).ne_empty h
  · have hx₁ : x₁ ∈ ({x₀} : Finset α) := h ▸ by simp
    exact h01 (mem_singleton.1 hx₁).symm
  · have hx₀ : x₀ ∈ ({x₁} : Finset α) := h ▸ by simp
    exact h01 (mem_singleton.1 hx₀)
  · have hx₂ : x₂ ∈ ({x₀, x₁} : Finset α) := h.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at hx₂
    rcases hx₂ with rfl | rfl
    · exact h02 rfl
    · exact h12 rfl

/-- On any `[Nontrivial α]` carrier, there exist a set family `𝒜` and a nonempty set `S` such that
`𝒜` strongly shatters `S`. -/
theorem exists_stronglyShatters [Nontrivial α] :
    ∃ (𝒜 : Finset (Finset α)) (S : Finset α), S.Nonempty ∧ 𝒜.StronglyShatters S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨({x, y} : Finset α).powerset, {x, y}, ⟨x, by simp⟩, ∅, disjoint_empty_right _,
    fun T hT ↦ ?_⟩
  simpa only [union_empty, mem_powerset] using hT

/-- On any `[Nontrivial α]` carrier, there exist a nonempty set family `𝒜` and a nonempty set `S`
such that `𝒜` does not strongly shatter `S`. -/
theorem exists_not_stronglyShatters [Nontrivial α] :
    ∃ (𝒜 : Finset (Finset α)) (S : Finset α),
      𝒜.Nonempty ∧ S.Nonempty ∧ ¬ 𝒜.StronglyShatters S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨{{x}}, {x, y}, singleton_nonempty _, ⟨x, by simp⟩, fun h ↦ ?_⟩
  have hle := h.two_pow_le_card
  rw [card_pair hxy, card_singleton] at hle
  omega

/-- Concrete positive witness on `Finset ℤ` for strong shattering. -/
theorem exists_stronglyShatters_int :
    ∃ (𝒜 : Finset (Finset ℤ)) (S : Finset ℤ), S.Nonempty ∧ 𝒜.StronglyShatters S :=
  exists_stronglyShatters

/-- Concrete negative witness on `Finset ℤ` for strong shattering. -/
theorem exists_not_stronglyShatters_int :
    ∃ (𝒜 : Finset (Finset ℤ)) (S : Finset ℤ),
      𝒜.Nonempty ∧ S.Nonempty ∧ ¬ 𝒜.StronglyShatters S :=
  exists_not_stronglyShatters

/-- Concrete separation witness on `Finset ℤ`: there exist `𝒜` and `S` such that `𝒜` shatters `S`
and `𝒜.vcDim = 2`, while `𝒜` does not strongly shatter `S`. -/
theorem exists_shatters_not_stronglyShatters_int :
    ∃ (𝒜 : Finset (Finset ℤ)) (S : Finset ℤ),
      𝒜.Shatters S ∧ 𝒜.vcDim = 2 ∧ ¬ 𝒜.StronglyShatters S :=
  ⟨strongShatterSepFamily 0 1 2, {0, 1},
    shatters_strongShatterSepFamily 0 1 2,
    vcDim_strongShatterSepFamily (by decide) 2,
    not_stronglyShatters_strongShatterSepFamily (by decide) (by decide) (by decide)⟩

end StrongShattering

/-! ### Invariance and operation calculus for shattering and VC-dimension -/

section VCDimCalculus

variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)} {A B S X : Finset α}

/-- The shatterer of the empty set family is empty. -/
@[simp]
theorem shatterer_empty : (∅ : Finset (Finset α)).shatterer = ∅ := by
  ext T
  simp only [mem_shatterer, notMem_empty, iff_false]
  exact fun h ↦ not_nonempty_empty h.nonempty

/-- The VC-dimension of the empty set family is `0`. -/
@[simp]
theorem vcDim_empty : (∅ : Finset (Finset α)).vcDim = 0 := by
  rw [vcDim, shatterer_empty, sup_empty, Nat.bot_eq_zero]

/-- A singleton set family `{A}` shatters a finite set `S` if and only if `S = ∅`. -/
@[simp]
theorem shatters_singleton_iff : ({A} : Finset (Finset α)).Shatters S ↔ S = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos : 1 ≤ #S := card_pos.2 (ne_empty_iff_nonempty.1 hne)
  have htr : #(({A} : Finset (Finset α)).trace S) = 2 ^ #S := shatters_iff_card_trace_eq.1 h
  rw [trace_singleton_left, card_singleton] at htr
  have hge : 2 ^ 1 ≤ 2 ^ #S := Nat.pow_le_pow_right (Nat.succ_pos 1) hpos
  omega

/-- The shatterer of any singleton set family `{A}` consists solely of `∅`. -/
@[simp]
theorem shatterer_singleton (A : Finset α) : ({A} : Finset (Finset α)).shatterer = {∅} := by
  ext T
  simp [mem_shatterer]

/-- The VC-dimension of any singleton set family `{A}` is `0`. -/
@[simp]
theorem vcDim_singleton (A : Finset α) : ({A} : Finset (Finset α)).vcDim = 0 := by
  rw [vcDim, shatterer_singleton, sup_singleton, card_empty]

/-- Every nonempty finite set family `𝒜` shatters at least one subset of cardinality equal to
`𝒜.vcDim`. -/
theorem exists_shatters_card_eq_vcDim (h𝒜 : 𝒜.Nonempty) :
    ∃ S : Finset α, #S = 𝒜.vcDim ∧ 𝒜.Shatters S := by
  have hsh : 𝒜.shatterer.Nonempty := ⟨∅, mem_shatterer.2 (shatters_empty.2 h𝒜)⟩
  obtain ⟨S, hS, hsup⟩ := exists_mem_eq_sup 𝒜.shatterer hsh card
  exact ⟨S, hsup.symm, mem_shatterer.1 hS⟩

/-- Symmetric-difference translation by the empty set leaves any family unchanged. -/
@[simp]
theorem symmDiffFamily_empty_left (𝒜 : Finset (Finset α)) : symmDiffFamily ∅ 𝒜 = 𝒜 := by
  rw [symmDiffFamily]
  have hfun : (fun A : Finset α ↦ (∅ : Finset α) ∆ A) = id := funext bot_symmDiff
  rw [hfun, image_id]

/-- Symmetric-difference translation of the empty family yields the empty family. -/
@[simp]
theorem symmDiffFamily_empty_right (B : Finset α) :
    symmDiffFamily B (∅ : Finset (Finset α)) = ∅ :=
  image_empty _

/-- Symmetric-difference translation preserves nonemptiness of a set family. -/
@[simp]
theorem symmDiffFamily_nonempty_iff : (symmDiffFamily B 𝒜).Nonempty ↔ 𝒜.Nonempty :=
  image_nonempty

/-- Symmetric-difference translation by `B` is an involution on set families. -/
@[simp]
theorem symmDiffFamily_symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) :
    symmDiffFamily B (symmDiffFamily B 𝒜) = 𝒜 := by
  rw [symmDiffFamily, symmDiffFamily, image_image]
  simp [Function.comp_def]

/-- Symmetric-difference translation preserves family cardinality. -/
@[simp]
theorem card_symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) :
    #(symmDiffFamily B 𝒜) = #𝒜 :=
  card_image_of_injective _ (symmDiff_right_involutive B).injective

/-- Trace commutes with symmetric-difference translation: `(symmDiffFamily B 𝒜).trace X =
symmDiffFamily (X ∩ B) (𝒜.trace X)`. -/
theorem trace_symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) (X : Finset α) :
    (symmDiffFamily B 𝒜).trace X = symmDiffFamily (X ∩ B) (𝒜.trace X) := by
  rw [trace, symmDiffFamily, symmDiffFamily, trace, image_image, image_image]
  exact congrArg (fun f ↦ 𝒜.image f) (funext fun A ↦ inf_symmDiff_distrib_left X B A)

/-- Shattering is invariant under symmetric-difference translation of the family. -/
@[simp]
theorem shatters_symmDiffFamily_iff : (symmDiffFamily B 𝒜).Shatters S ↔ 𝒜.Shatters S := by
  have imp : ∀ {𝒞 : Finset (Finset α)}, 𝒞.Shatters S → (symmDiffFamily B 𝒞).Shatters S := by
    intro 𝒞 h𝒞 T hTS
    have hsub : (S ∩ B) ∆ T ⊆ S :=
      symmDiff_subset_union.trans (union_subset inter_subset_left hTS)
    obtain ⟨A, hA, hSA⟩ := h𝒞 hsub
    refine ⟨B ∆ A, mem_symmDiffFamily.2 ⟨A, hA, rfl⟩, ?_⟩
    calc
      S ∩ (B ∆ A) = (S ∩ B) ∆ (S ∩ A) := inf_symmDiff_distrib_left S B A
      _ = (S ∩ B) ∆ ((S ∩ B) ∆ T) := by rw [hSA]
      _ = T := symmDiff_symmDiff_cancel_left (S ∩ B) T
  exact ⟨fun h ↦ symmDiffFamily_symmDiffFamily B 𝒜 ▸ imp h, imp⟩

/-- The shatterer is invariant under symmetric-difference translation. -/
@[simp]
theorem shatterer_symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) :
    (symmDiffFamily B 𝒜).shatterer = 𝒜.shatterer := by
  ext S
  simp [mem_shatterer]

/-- VC-dimension is invariant under symmetric-difference translation. -/
@[simp]
theorem vcDim_symmDiffFamily (B : Finset α) (𝒜 : Finset (Finset α)) :
    (symmDiffFamily B 𝒜).vcDim = 𝒜.vcDim := by
  rw [vcDim, vcDim, shatterer_symmDiffFamily]

/-- On a finite ground type, set-wise complementation `𝒜ᶜˢ` agrees with symmetric-difference
translation by `univ`. -/
theorem compls_eq_symmDiffFamily_univ [Fintype α] (𝒜 : Finset (Finset α)) :
    𝒜ᶜˢ = symmDiffFamily univ 𝒜 := by
  rw [← image_compl, symmDiffFamily]
  refine congrArg (fun f ↦ 𝒜.image f) (funext fun A ↦ ?_)
  ext x
  simp [mem_symmDiff]

/-- On a finite ground type, set-wise complementation preserves shattering. -/
@[simp]
theorem shatters_compls_iff [Fintype α] : 𝒜ᶜˢ.Shatters S ↔ 𝒜.Shatters S := by
  rw [compls_eq_symmDiffFamily_univ, shatters_symmDiffFamily_iff]

/-- On a finite ground type, set-wise complementation preserves the shatterer. -/
@[simp]
theorem shatterer_compls [Fintype α] (𝒜 : Finset (Finset α)) : 𝒜ᶜˢ.shatterer = 𝒜.shatterer := by
  rw [compls_eq_symmDiffFamily_univ, shatterer_symmDiffFamily]

/-- On a finite ground type, set-wise complementation preserves VC-dimension. -/
@[simp]
theorem vcDim_compls [Fintype α] (𝒜 : Finset (Finset α)) : 𝒜ᶜˢ.vcDim = 𝒜.vcDim := by
  rw [compls_eq_symmDiffFamily_univ, vcDim_symmDiffFamily]

/-- Subadditivity of trace cardinality under family union. -/
theorem card_trace_union_le (𝒜 ℬ : Finset (Finset α)) (X : Finset α) :
    #((𝒜 ∪ ℬ).trace X) ≤ #(𝒜.trace X) + #(ℬ.trace X) := by
  rw [trace_union]
  exact card_union_le _ _

/-- Trace distributes over pairwise family intersection `𝒜 ⊼ ℬ`. -/
theorem trace_infs (𝒜 ℬ : Finset (Finset α)) (X : Finset α) :
    (𝒜 ⊼ ℬ).trace X = 𝒜.trace X ⊼ ℬ.trace X := by
  rw [trace, trace, trace]
  exact image_image₂_distrib fun A B ↦ inf_inf_distrib_left X A B

/-- Submultiplicativity of trace cardinality under pairwise family intersection `𝒜 ⊼ ℬ`. -/
theorem card_trace_infs_le (𝒜 ℬ : Finset (Finset α)) (X : Finset α) :
    #((𝒜 ⊼ ℬ).trace X) ≤ #(𝒜.trace X) * #(ℬ.trace X) := by
  rw [trace_infs]
  exact card_infs_le _ _

/-- Sauer–Shelah–Perles trace growth bound for pairwise family intersections `𝒜 ⊼ ℬ`. -/
theorem card_trace_infs_le_mul_sum_vcDim (𝒜 ℬ : Finset (Finset α)) (X : Finset α) :
    #((𝒜 ⊼ ℬ).trace X) ≤
      (∑ k ∈ Iic 𝒜.vcDim, (#X).choose k) * ∑ k ∈ Iic ℬ.vcDim, (#X).choose k :=
  (card_trace_infs_le 𝒜 ℬ X).trans <|
    Nat.mul_le_mul (card_trace_le_sum_vcDim 𝒜 X) (card_trace_le_sum_vcDim ℬ X)

end VCDimCalculus

end Finset
