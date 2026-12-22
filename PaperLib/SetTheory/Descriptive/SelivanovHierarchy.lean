module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Sets.LowerPowerspace
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Selivanov's Transfinite Non-Hausdorff Borel Hierarchy and Countable Quasi-Polish Products

This module develops Selivanov's transfinite non-Hausdorff Borel hierarchy
($\boldsymbol{\Sigma}^0_\alpha$, $\boldsymbol{\Pi}^0_\alpha$, $\boldsymbol{\Delta}^0_\alpha$)
indexed by `Ordinal.{0}` on arbitrary topological spaces using set differences `A \ B` and
Heyting implications `A ⇨ B`, establishes ordinal monotonicity, cross-level inclusions, countable
and finite Boolean/difference closures, continuous preimage invariance, and `IsInducing` /
`IsEmbedding` subspace characterizations, bridges level `2` directly to
`TopologicalSpace.IsPi0Two` and `TopologicalSpace.IsQuasiPolishSpace` from
`PaperLib.Topology.Sets.LowerPowerspace` as well as to `IsGδ` and
`PaperLib.Descriptive.IsBoldfaceSigma0` on perfectly normal spaces, proves $\boldsymbol{\Pi}^0_2$
definability of the diagonal in second-countable $T_0$ spaces, establishes countable product closure
of quasi-Polish spaces (`TopologicalSpace.instIsQuasiPolishSpacePiNat`,
`TopologicalSpace.instIsQuasiPolishSpacePi`), and provides concrete separation witnesses on `Prop`
(`sierpinskiSpace`) and `ℝ`.

## Main declarations

- `Descriptive.IsSelivanovSigma0`, `Descriptive.IsSelivanovPi0`, `Descriptive.IsSelivanovDelta0`:
  Selivanov's transfinite additive, multiplicative, and ambiguous Borel pointclasses on any
  `[TopologicalSpace X]`, with characterizations at levels `0`, `1`, `2`, and `2 ≤ α`.
- `Descriptive.IsSelivanovSigma0.mono`, `Descriptive.IsSelivanovPi0.mono`,
  `Descriptive.IsSelivanovDelta0.mono`, `Descriptive.IsSelivanovPi0.isSelivanovSigma0_of_lt`,
  `Descriptive.IsSelivanovSigma0.isSelivanovPi0_of_lt`,
  `Descriptive.IsSelivanovSigma0.isSelivanovDelta0_of_lt`,
  `Descriptive.IsSelivanovPi0.isSelivanovDelta0_of_lt`: ordinal monotonicity and cross-level
  inclusions without separation hypotheses.
- `Descriptive.IsSelivanovSigma0.iUnion`, `Descriptive.IsSelivanovSigma0.inter`,
  `Descriptive.IsSelivanovPi0.iInter`, `Descriptive.IsSelivanovPi0.union`,
  `Descriptive.IsSelivanovDelta0.compl`, `Descriptive.IsSelivanovDelta0.sdiff`,
  `Descriptive.IsSelivanovSigma0.preimage`, `Topology.IsInducing.isSelivanovSigma0_iff`,
  `Topology.IsInducing.isSelivanovPi0_iff`, `Topology.IsEmbedding.isSelivanovPi0_image_iff`,
  `Descriptive.IsSelivanovSigma0.measurableSet`: countable/finite lattice closures, continuous
  preimage invariance, subspace characterizations, and Borel measurability.
- `Descriptive.isSelivanovPi0_two_iff_isPi0Two`, `Descriptive.isSelivanovPi0_two_iff_isGδ`,
  `Descriptive.IsBoldfaceSigma0.isSelivanovSigma0`,
  `Descriptive.isSelivanovSigma0_natCast_iff_isBoldfaceSigma0`,
  `TopologicalSpace.IsTopologicalBasis.eq_iff_forall_mem_iff`,
  `Descriptive.isSelivanovPi0_two_diagonal`, `TopologicalSpace.instIsQuasiPolishSpacePiNat`,
  `TopologicalSpace.instIsQuasiPolishSpacePi`: exact bridges to `IsPi0Two`, `IsGδ`, and the finite
  boldface Borel hierarchy, $\boldsymbol{\Pi}^0_2$ diagonal in second-countable $T_0$ spaces, and
  countable products of quasi-Polish spaces.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace Descriptive

open PaperLib.Descriptive

/-! ### Transfinite definition and level characterizations -/

section Defs

universe u

/-- Selivanov's transfinite non-Hausdorff additive Borel pointclass $\boldsymbol{\Sigma}^0_\alpha$
on an arbitrary topological space `X`, indexed by `α : Ordinal.{0}`.
- At level `1`, `IsSelivanovSigma0 1 s` holds iff `IsOpen s`.
- For `2 ≤ α`, `IsSelivanovSigma0 α s` holds iff `s = ⋃ i : ℕ, (A i \ B i)` where each `A i, B i`
  satisfies `IsSelivanovSigma0 (β i)` for some `β i < α`. -/
inductive IsSelivanovSigma0 {X : Type u} [TopologicalSpace X] : Ordinal.{0} → Set X → Prop where
  | one {s : Set X} (hs : IsOpen s) : IsSelivanovSigma0 1 s
  | supDiff {α : Ordinal.{0}} (hα : 2 ≤ α) (β : ℕ → Ordinal.{0}) (A B : ℕ → Set X)
      (hβ : ∀ i, β i < α)
      (hA : ∀ i, IsSelivanovSigma0 (β i) (A i))
      (hB : ∀ i, IsSelivanovSigma0 (β i) (B i))
      {s : Set X} (hs : s = ⋃ i, (A i \ B i)) :
      IsSelivanovSigma0 α s

variable {X : Type u} [TopologicalSpace X]

/-- Selivanov's transfinite non-Hausdorff multiplicative Borel pointclass
$\boldsymbol{\Pi}^0_\alpha$, defined by `IsSelivanovSigma0 α sᶜ`. -/
def IsSelivanovPi0 (α : Ordinal.{0}) (s : Set X) : Prop := IsSelivanovSigma0 α sᶜ

theorem isSelivanovPi0_def (α : Ordinal.{0}) (s : Set X) :
    IsSelivanovPi0 α s = IsSelivanovSigma0 α sᶜ := rfl

@[grind =] theorem isSelivanovPi0_iff {α : Ordinal.{0}} {s : Set X} :
    IsSelivanovPi0 α s ↔ IsSelivanovSigma0 α sᶜ := Iff.rfl

/-- Selivanov's transfinite ambiguous Borel pointclass
$\boldsymbol{\Delta}^0_\alpha = \boldsymbol{\Sigma}^0_\alpha \cap \boldsymbol{\Pi}^0_\alpha$. -/
def IsSelivanovDelta0 (α : Ordinal.{0}) (s : Set X) : Prop :=
  IsSelivanovSigma0 α s ∧ IsSelivanovPi0 α s

theorem isSelivanovDelta0_def (α : Ordinal.{0}) (s : Set X) :
    IsSelivanovDelta0 α s = (IsSelivanovSigma0 α s ∧ IsSelivanovPi0 α s) := rfl

@[grind =] theorem isSelivanovDelta0_iff {α : Ordinal.{0}} {s : Set X} :
    IsSelivanovDelta0 α s ↔ IsSelivanovSigma0 α s ∧ IsSelivanovPi0 α s := Iff.rfl

/-- First projection from `IsSelivanovDelta0` to `IsSelivanovSigma0`. -/
theorem IsSelivanovDelta0.isSelivanovSigma0 {α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovDelta0 α s) : IsSelivanovSigma0 α s := hs.1

/-- Second projection from `IsSelivanovDelta0` to `IsSelivanovPi0`. -/
theorem IsSelivanovDelta0.isSelivanovPi0 {α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovDelta0 α s) : IsSelivanovPi0 α s := hs.2

/-- Every inhabited level `α` of `IsSelivanovSigma0` satisfies `1 ≤ α`. -/
theorem IsSelivanovSigma0.one_le {α : Ordinal.{0}} {s : Set X} (h : IsSelivanovSigma0 α s) :
    1 ≤ α := by
  induction h with
  | one => exact le_rfl
  | supDiff hα => exact le_trans (by norm_num) hα

/-- Every inhabited level `α` of `IsSelivanovPi0` satisfies `1 ≤ α`. -/
theorem IsSelivanovPi0.one_le {α : Ordinal.{0}} {s : Set X} (h : IsSelivanovPi0 α s) : 1 ≤ α :=
  IsSelivanovSigma0.one_le h

/-- Every inhabited level `α` of `IsSelivanovDelta0` satisfies `1 ≤ α`. -/
theorem IsSelivanovDelta0.one_le {α : Ordinal.{0}} {s : Set X} (h : IsSelivanovDelta0 α s) :
    1 ≤ α := h.1.one_le

@[simp, grind .] theorem not_isSelivanovSigma0_zero (s : Set X) : ¬ IsSelivanovSigma0 0 s :=
  fun h ↦ by simpa using h.one_le

@[simp, grind .] theorem not_isSelivanovPi0_zero (s : Set X) : ¬ IsSelivanovPi0 0 s :=
  not_isSelivanovSigma0_zero sᶜ

@[simp, grind .] theorem not_isSelivanovDelta0_zero (s : Set X) : ¬ IsSelivanovDelta0 0 s :=
  fun h ↦ not_isSelivanovSigma0_zero s h.1

@[simp, grind =] theorem isSelivanovPi0_compl_iff {α : Ordinal.{0}} {s : Set X} :
    IsSelivanovPi0 α sᶜ ↔ IsSelivanovSigma0 α s := by rw [isSelivanovPi0_iff, compl_compl]

@[simp, grind =] theorem isSelivanovSigma0_compl_iff {α : Ordinal.{0}} {s : Set X} :
    IsSelivanovSigma0 α sᶜ ↔ IsSelivanovPi0 α s := Iff.rfl

@[simp, grind =] theorem isSelivanovDelta0_compl_iff {α : Ordinal.{0}} {s : Set X} :
    IsSelivanovDelta0 α sᶜ ↔ IsSelivanovDelta0 α s := by
  rw [isSelivanovDelta0_iff, isSelivanovDelta0_iff, isSelivanovSigma0_compl_iff,
    isSelivanovPi0_compl_iff, and_comm]

/-- If `s` satisfies `IsSelivanovDelta0 α`, then so does `sᶜ`. -/
theorem IsSelivanovDelta0.compl {α : Ordinal.{0}} {s : Set X} (hs : IsSelivanovDelta0 α s) :
    IsSelivanovDelta0 α sᶜ := isSelivanovDelta0_compl_iff.mpr hs

@[simp, grind =] theorem isSelivanovSigma0_one_iff {s : Set X} :
    IsSelivanovSigma0 1 s ↔ IsOpen s :=
  ⟨fun | .one hs => hs | .supDiff hα .. => absurd hα (by norm_num), .one⟩

@[simp, grind =] theorem isSelivanovPi0_one_iff {s : Set X} :
    IsSelivanovPi0 1 s ↔ IsClosed s := by
  rw [isSelivanovPi0_iff, isSelivanovSigma0_one_iff, isOpen_compl_iff]

@[simp, grind =] theorem isSelivanovDelta0_one_iff {s : Set X} :
    IsSelivanovDelta0 1 s ↔ IsClopen s := by
  rw [isSelivanovDelta0_iff, isSelivanovSigma0_one_iff, isSelivanovPi0_one_iff, IsClopen, and_comm]

/-- For `2 ≤ α`, `IsSelivanovSigma0 α s` holds iff `s = ⋃ i : ℕ, (A i \ B i)` for ordinals
`β i < α` and `IsSelivanovSigma0 (β i)` sets `A i, B i`. -/
theorem isSelivanovSigma0_iff_of_two_le {α : Ordinal.{0}} (hα : 2 ≤ α) {s : Set X} :
    IsSelivanovSigma0 α s ↔
      ∃ (β : ℕ → Ordinal.{0}) (A B : ℕ → Set X),
        (∀ i, β i < α) ∧ (∀ i, IsSelivanovSigma0 (β i) (A i)) ∧
        (∀ i, IsSelivanovSigma0 (β i) (B i)) ∧ s = ⋃ i, (A i \ B i) := by
  refine ⟨fun h ↦ ?_, fun ⟨β, A, B, hβ, hA, hB, hs⟩ ↦ .supDiff hα β A B hβ hA hB hs⟩
  cases h with
  | one => norm_num at hα
  | supDiff _ β A B hβ hA hB hs => exact ⟨β, A, B, hβ, hA, hB, hs⟩

/-- For `2 ≤ α`, `IsSelivanovPi0 α s` holds iff `s = ⋂ i : ℕ, (A i ⇨ B i)` for ordinals `β i < α`
and `IsSelivanovSigma0 (β i)` sets `A i, B i`. -/
theorem isSelivanovPi0_iff_of_two_le {α : Ordinal.{0}} (hα : 2 ≤ α) {s : Set X} :
    IsSelivanovPi0 α s ↔
      ∃ (β : ℕ → Ordinal.{0}) (A B : ℕ → Set X),
        (∀ i, β i < α) ∧ (∀ i, IsSelivanovSigma0 (β i) (A i)) ∧
        (∀ i, IsSelivanovSigma0 (β i) (B i)) ∧ s = ⋂ i, (A i ⇨ B i) := by
  rw [isSelivanovPi0_iff, isSelivanovSigma0_iff_of_two_le hα]
  refine exists_congr fun β ↦ exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [← compl_compl s, hs, compl_iUnion]; exact iInter_congr fun _ ↦ compl_sdiff
  · rw [hs, compl_iInter]; exact iUnion_congr fun _ ↦ compl_himp

end Defs

/-! ### Ordinal monotonicity, lattice closures, and continuous preimages -/

section Closures

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private lemma two_le_of_one_le_of_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α) : 2 ≤ α := by
  have h12 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
  exact h12 ▸ le_trans (add_le_add_left hβ 1) (Order.succ_le_of_lt hβα)

/-- The empty set belongs to `IsSelivanovSigma0 α` for every `1 ≤ α`. -/
theorem IsSelivanovSigma0.empty {α : Ordinal.{0}} (hα : 1 ≤ α) :
    IsSelivanovSigma0 α (∅ : Set X) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact .one isOpen_empty
  · exact .supDiff (two_le_of_one_le_of_lt le_rfl hlt) (fun _ ↦ 1) (fun _ ↦ ∅) (fun _ ↦ ∅)
      (fun _ ↦ hlt) (fun _ ↦ .one isOpen_empty) (fun _ ↦ .one isOpen_empty) (by simp)

/-- The whole space belongs to `IsSelivanovSigma0 α` for every `1 ≤ α`. -/
theorem IsSelivanovSigma0.univ {α : Ordinal.{0}} (hα : 1 ≤ α) :
    IsSelivanovSigma0 α (Set.univ : Set X) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact .one isOpen_univ
  · exact .supDiff (two_le_of_one_le_of_lt le_rfl hlt) (fun _ ↦ 1) (fun _ ↦ Set.univ) (fun _ ↦ ∅)
      (fun _ ↦ hlt) (fun _ ↦ .one isOpen_univ) (fun _ ↦ .one isOpen_empty) (by ext; simp)

/-- The empty set belongs to `IsSelivanovPi0 α` for every `1 ≤ α`. -/
theorem IsSelivanovPi0.empty {α : Ordinal.{0}} (hα : 1 ≤ α) : IsSelivanovPi0 α (∅ : Set X) := by
  rw [isSelivanovPi0_iff, compl_empty]; exact IsSelivanovSigma0.univ hα

/-- The whole space belongs to `IsSelivanovPi0 α` for every `1 ≤ α`. -/
theorem IsSelivanovPi0.univ {α : Ordinal.{0}} (hα : 1 ≤ α) :
    IsSelivanovPi0 α (Set.univ : Set X) := by
  rw [isSelivanovPi0_iff, compl_univ]; exact IsSelivanovSigma0.empty hα

/-- The empty set belongs to `IsSelivanovDelta0 α` for every `1 ≤ α`. -/
theorem IsSelivanovDelta0.empty {α : Ordinal.{0}} (hα : 1 ≤ α) :
    IsSelivanovDelta0 α (∅ : Set X) := ⟨IsSelivanovSigma0.empty hα, IsSelivanovPi0.empty hα⟩

/-- The whole space belongs to `IsSelivanovDelta0 α` for every `1 ≤ α`. -/
theorem IsSelivanovDelta0.univ {α : Ordinal.{0}} (hα : 1 ≤ α) :
    IsSelivanovDelta0 α (Set.univ : Set X) :=
  ⟨IsSelivanovSigma0.univ hα, IsSelivanovPi0.univ hα⟩

/-- Monotonicity of `IsSelivanovSigma0` in the ordinal level `α`. -/
theorem IsSelivanovSigma0.mono {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovSigma0 β s) (hβα : β ≤ α) : IsSelivanovSigma0 α s := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hs
  · exact .supDiff (two_le_of_one_le_of_lt hs.one_le hlt) (fun _ ↦ β) (fun _ ↦ s) (fun _ ↦ ∅)
      (fun _ ↦ hlt) (fun _ ↦ hs) (fun _ ↦ IsSelivanovSigma0.empty hs.one_le) (by ext; simp)

/-- Monotonicity of `IsSelivanovPi0` in the ordinal level `α`. -/
theorem IsSelivanovPi0.mono {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovPi0 β s) (hβα : β ≤ α) : IsSelivanovPi0 α s :=
  IsSelivanovSigma0.mono hs hβα

/-- Monotonicity of `IsSelivanovDelta0` in the ordinal level `α`. -/
theorem IsSelivanovDelta0.mono {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovDelta0 β s) (hβα : β ≤ α) : IsSelivanovDelta0 α s :=
  ⟨hs.1.mono hβα, hs.2.mono hβα⟩

/-- Differences of lower-level $\boldsymbol{\Sigma}^0$ sets lie in `IsSelivanovSigma0 α`. -/
theorem IsSelivanovSigma0.sdiff_of_lt {β₁ β₂ α : Ordinal.{0}} {A B : Set X}
    (hA : IsSelivanovSigma0 β₁ A) (hB : IsSelivanovSigma0 β₂ B)
    (h₁ : β₁ < α) (h₂ : β₂ < α) : IsSelivanovSigma0 α (A \ B) := by
  have hβ : 1 ≤ max β₁ β₂ := le_trans hA.one_le (le_max_left β₁ β₂)
  have hlt : max β₁ β₂ < α := max_lt h₁ h₂
  exact .supDiff (two_le_of_one_le_of_lt hβ hlt) (fun _ ↦ max β₁ β₂) (fun _ ↦ A) (fun _ ↦ B)
    (fun _ ↦ hlt) (fun _ ↦ hA.mono (le_max_left β₁ β₂))
    (fun _ ↦ hB.mono (le_max_right β₁ β₂)) (by ext; simp)

/-- Heyting implications `A ⇨ B` of lower-level $\boldsymbol{\Sigma}^0$ sets lie in
`IsSelivanovPi0 α`. -/
theorem IsSelivanovSigma0.himp_of_lt {β₁ β₂ α : Ordinal.{0}} {A B : Set X}
    (hA : IsSelivanovSigma0 β₁ A) (hB : IsSelivanovSigma0 β₂ B)
    (h₁ : β₁ < α) (h₂ : β₂ < α) : IsSelivanovPi0 α (A ⇨ B) := by
  rw [isSelivanovPi0_iff, compl_himp]; exact hA.sdiff_of_lt hB h₁ h₂

/-- Every `IsSelivanovPi0 β` set belongs to `IsSelivanovSigma0 α` for `β < α`. -/
theorem IsSelivanovPi0.isSelivanovSigma0_of_lt {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovPi0 β s) (hβα : β < α) : IsSelivanovSigma0 α s :=
  (show s = Set.univ \ sᶜ by ext; simp) ▸
    (IsSelivanovSigma0.univ hs.one_le).sdiff_of_lt hs hβα hβα

/-- Every `IsSelivanovSigma0 β` set belongs to `IsSelivanovPi0 α` for `β < α`. -/
theorem IsSelivanovSigma0.isSelivanovPi0_of_lt {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovSigma0 β s) (hβα : β < α) : IsSelivanovPi0 α s :=
  IsSelivanovPi0.isSelivanovSigma0_of_lt (isSelivanovPi0_compl_iff.mpr hs) hβα

/-- Every `IsSelivanovSigma0 β` set belongs to `IsSelivanovDelta0 α` for `β < α`. -/
theorem IsSelivanovSigma0.isSelivanovDelta0_of_lt {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovSigma0 β s) (hβα : β < α) : IsSelivanovDelta0 α s :=
  ⟨hs.mono (le_of_lt hβα), hs.isSelivanovPi0_of_lt hβα⟩

/-- Every `IsSelivanovPi0 β` set belongs to `IsSelivanovDelta0 α` for `β < α`. -/
theorem IsSelivanovPi0.isSelivanovDelta0_of_lt {β α : Ordinal.{0}} {s : Set X}
    (hs : IsSelivanovPi0 β s) (hβα : β < α) : IsSelivanovDelta0 α s :=
  ⟨hs.isSelivanovSigma0_of_lt hβα, hs.mono (le_of_lt hβα)⟩

/-- Closure of `IsSelivanovSigma0 α` under `ℕ`-indexed unions. -/
theorem IsSelivanovSigma0.iUnion_nat {α : Ordinal.{0}} {f : ℕ → Set X}
    (hf : ∀ n, IsSelivanovSigma0 α (f n)) : IsSelivanovSigma0 α (⋃ n, f n) := by
  rcases eq_or_lt_of_le (hf 0).one_le with rfl | hlt
  · exact isSelivanovSigma0_one_iff.mpr (isOpen_iUnion fun n ↦ isSelivanovSigma0_one_iff.mp (hf n))
  · have hα2 : 2 ≤ α := two_le_of_one_le_of_lt le_rfl hlt
    choose β A B hβ hA hB hfn using fun n ↦ (isSelivanovSigma0_iff_of_two_le hα2).mp (hf n)
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine .supDiff hα2
      (fun k ↦ β (e k).1 (e k).2) (fun k ↦ A (e k).1 (e k).2) (fun k ↦ B (e k).1 (e k).2)
      (fun k ↦ hβ (e k).1 (e k).2) (fun k ↦ hA (e k).1 (e k).2) (fun k ↦ hB (e k).1 (e k).2) ?_
    ext x; simp only [mem_iUnion, mem_sdiff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(e k).1, ?_⟩⟩
    · rw [hfn n, mem_iUnion] at hn; rcases hn with ⟨i, hi⟩
      exact ⟨e.symm (n, i), by simpa using hi⟩
    · rw [hfn (e k).1, mem_iUnion]; exact ⟨(e k).2, hk⟩

/-- Closure of `IsSelivanovSigma0 α` (`1 ≤ α`) under countable indexed unions. -/
theorem IsSelivanovSigma0.iUnion {ι : Sort*} [Countable ι] {α : Ordinal.{0}} (hα : 1 ≤ α)
    {f : ι → Set X} (hf : ∀ i, IsSelivanovSigma0 α (f i)) : IsSelivanovSigma0 α (⋃ i, f i) := by
  rcases isEmpty_or_nonempty ι with hI | hI
  · simp [IsSelivanovSigma0.empty hα]
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact hg.iUnion_comp f ▸ IsSelivanovSigma0.iUnion_nat fun n ↦ hf (g n)

/-- Closure of `IsSelivanovSigma0 α` (`1 ≤ α`) under countable bounded unions. -/
theorem IsSelivanovSigma0.biUnion {ι : Type*} {I : Set ι} (hI : I.Countable) {α : Ordinal.{0}}
    (hα : 1 ≤ α) {f : ι → Set X} (hf : ∀ i ∈ I, IsSelivanovSigma0 α (f i)) :
    IsSelivanovSigma0 α (⋃ i ∈ I, f i) := by
  rw [Set.biUnion_eq_iUnion]; have := hI.to_subtype
  exact IsSelivanovSigma0.iUnion hα fun x ↦ hf x.val x.property

/-- Closure of `IsSelivanovSigma0 α` under binary unions. -/
theorem IsSelivanovSigma0.union {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovSigma0 α s) (ht : IsSelivanovSigma0 α t) :
    IsSelivanovSigma0 α (s ∪ t) := by
  rw [union_eq_iUnion]; exact IsSelivanovSigma0.iUnion hs.one_le (Bool.forall_bool.mpr ⟨ht, hs⟩)

/-- Closure of `IsSelivanovSigma0 α` under binary intersections. -/
theorem IsSelivanovSigma0.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovSigma0 α s) (ht : IsSelivanovSigma0 α t) :
    IsSelivanovSigma0 α (s ∩ t) := by
  induction α using WellFoundedLT.induction generalizing s t with
  | ind α ih =>
    rcases eq_or_lt_of_le hs.one_le with rfl | hlt
    · exact isSelivanovSigma0_one_iff.mpr
        ((isSelivanovSigma0_one_iff.mp hs).inter (isSelivanovSigma0_one_iff.mp ht))
    · have hα2 : 2 ≤ α := two_le_of_one_le_of_lt le_rfl hlt
      obtain ⟨β₁, A₁, B₁, hβ₁, hA₁, hB₁, hs_eq⟩ := (isSelivanovSigma0_iff_of_two_le hα2).mp hs
      obtain ⟨β₂, A₂, B₂, hβ₂, hA₂, hB₂, ht_eq⟩ := (isSelivanovSigma0_iff_of_two_le hα2).mp ht
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      let γ : ℕ → Ordinal.{0} := fun k ↦ max (β₁ (e k).1) (β₂ (e k).2)
      have hγ : ∀ k, γ k < α := fun k ↦ max_lt (hβ₁ (e k).1) (hβ₂ (e k).2)
      refine .supDiff hα2 γ
        (fun k ↦ A₁ (e k).1 ∩ A₂ (e k).2) (fun k ↦ B₁ (e k).1 ∪ B₂ (e k).2) hγ
        (fun k ↦ ih (γ k) (hγ k)
          ((hA₁ (e k).1).mono (le_max_left _ _)) ((hA₂ (e k).2).mono (le_max_right _ _)))
        (fun k ↦ ((hB₁ (e k).1).mono (le_max_left _ _)).union
          ((hB₂ (e k).2).mono (le_max_right _ _))) ?_
      rw [hs_eq, ht_eq]; ext x; simp only [mem_inter_iff, mem_iUnion, mem_sdiff, mem_union]
      refine ⟨fun ⟨⟨i, hiA, hiB⟩, ⟨j, hjA, hjB⟩⟩ ↦
        ⟨e.symm (i, j), by simpa [not_or] using ⟨⟨hiA, hjA⟩, hiB, hjB⟩⟩, ?_⟩
      rintro ⟨k, ⟨hA1, hA2⟩, hB⟩; rw [not_or] at hB
      exact ⟨⟨(e k).1, hA1, hB.1⟩, ⟨(e k).2, hA2, hB.2⟩⟩

/-- Closure of `IsSelivanovSigma0 α` (`1 ≤ α`) under finite intersections over `Finset`. -/
theorem IsSelivanovSigma0.biInter_finset {ι : Type*} (I : Finset ι) {α : Ordinal.{0}}
    (hα : 1 ≤ α) {f : ι → Set X} (hf : ∀ i ∈ I, IsSelivanovSigma0 α (f i)) :
    IsSelivanovSigma0 α (⋂ i ∈ I, f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [IsSelivanovSigma0.univ hα]
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsSelivanovPi0 α` under `ℕ`-indexed intersections. -/
theorem IsSelivanovPi0.iInter_nat {α : Ordinal.{0}} {f : ℕ → Set X}
    (hf : ∀ n, IsSelivanovPi0 α (f n)) : IsSelivanovPi0 α (⋂ n, f n) := by
  rw [isSelivanovPi0_iff, compl_iInter]; exact IsSelivanovSigma0.iUnion_nat hf

/-- Closure of `IsSelivanovPi0 α` (`1 ≤ α`) under countable indexed intersections. -/
theorem IsSelivanovPi0.iInter {ι : Sort*} [Countable ι] {α : Ordinal.{0}} (hα : 1 ≤ α)
    {f : ι → Set X} (hf : ∀ i, IsSelivanovPi0 α (f i)) : IsSelivanovPi0 α (⋂ i, f i) := by
  rw [isSelivanovPi0_iff, compl_iInter]; exact IsSelivanovSigma0.iUnion hα hf

/-- Closure of `IsSelivanovPi0 α` (`1 ≤ α`) under countable bounded intersections. -/
theorem IsSelivanovPi0.biInter {ι : Type*} {I : Set ι} (hI : I.Countable) {α : Ordinal.{0}}
    (hα : 1 ≤ α) {f : ι → Set X} (hf : ∀ i ∈ I, IsSelivanovPi0 α (f i)) :
    IsSelivanovPi0 α (⋂ i ∈ I, f i) := by
  rw [isSelivanovPi0_iff, compl_iInter₂]; exact IsSelivanovSigma0.biUnion hI hα hf

/-- Closure of `IsSelivanovPi0 α` under binary intersections. -/
theorem IsSelivanovPi0.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovPi0 α s) (ht : IsSelivanovPi0 α t) : IsSelivanovPi0 α (s ∩ t) := by
  rw [isSelivanovPi0_iff, compl_inter]; exact IsSelivanovSigma0.union hs ht

/-- Closure of `IsSelivanovPi0 α` under binary unions. -/
theorem IsSelivanovPi0.union {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovPi0 α s) (ht : IsSelivanovPi0 α t) : IsSelivanovPi0 α (s ∪ t) := by
  rw [isSelivanovPi0_iff, compl_union]; exact IsSelivanovSigma0.inter hs ht

/-- Closure of `IsSelivanovDelta0 α` under binary unions. -/
theorem IsSelivanovDelta0.union {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovDelta0 α s) (ht : IsSelivanovDelta0 α t) : IsSelivanovDelta0 α (s ∪ t) :=
  ⟨hs.1.union ht.1, hs.2.union ht.2⟩

/-- Closure of `IsSelivanovDelta0 α` under binary intersections. -/
theorem IsSelivanovDelta0.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovDelta0 α s) (ht : IsSelivanovDelta0 α t) : IsSelivanovDelta0 α (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

/-- Closure of `IsSelivanovDelta0 α` under set difference `s \ t`. -/
theorem IsSelivanovDelta0.sdiff {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovDelta0 α s) (ht : IsSelivanovDelta0 α t) : IsSelivanovDelta0 α (s \ t) :=
  hs.inter ht.compl

/-- Closure of `IsSelivanovDelta0 α` under Heyting implication `s ⇨ t`. -/
theorem IsSelivanovDelta0.himp {α : Ordinal.{0}} {s t : Set X}
    (hs : IsSelivanovDelta0 α s) (ht : IsSelivanovDelta0 α t) : IsSelivanovDelta0 α (s ⇨ t) := by
  rw [← isSelivanovDelta0_compl_iff, compl_himp]; exact hs.sdiff ht

/-- Continuous preimage invariance of `IsSelivanovSigma0 α`. -/
theorem IsSelivanovSigma0.preimage {f : X → Y} (hf : Continuous f) {α : Ordinal.{0}} {s : Set Y}
    (hs : IsSelivanovSigma0 α s) : IsSelivanovSigma0 α (f ⁻¹' s) := by
  induction hs with
  | one hs_open => exact isSelivanovSigma0_one_iff.mpr (hs_open.preimage hf)
  | supDiff hα β A B hβ _ _ hs_eq ihA ihB =>
    refine .supDiff hα β (fun i ↦ f ⁻¹' A i) (fun i ↦ f ⁻¹' B i) hβ ihA ihB ?_
    rw [hs_eq, preimage_iUnion]; rfl

/-- Continuous preimage invariance of `IsSelivanovPi0 α`. -/
theorem IsSelivanovPi0.preimage {f : X → Y} (hf : Continuous f) {α : Ordinal.{0}} {s : Set Y}
    (hs : IsSelivanovPi0 α s) : IsSelivanovPi0 α (f ⁻¹' s) := IsSelivanovSigma0.preimage hf hs

/-- Continuous preimage invariance of `IsSelivanovDelta0 α`. -/
theorem IsSelivanovDelta0.preimage {f : X → Y} (hf : Continuous f) {α : Ordinal.{0}} {s : Set Y}
    (hs : IsSelivanovDelta0 α s) : IsSelivanovDelta0 α (f ⁻¹' s) :=
  ⟨hs.1.preimage hf, hs.2.preimage hf⟩

@[simp, grind =] theorem _root_.Homeomorph.isSelivanovSigma0_preimage_iff (e : X ≃ₜ Y)
    {α : Ordinal.{0}} {s : Set Y} :
    IsSelivanovSigma0 α (e ⁻¹' s) ↔ IsSelivanovSigma0 α s :=
  ⟨fun h ↦ by
      simpa [← e.image_eq_preimage_symm, e.image_preimage] using h.preimage e.symm.continuous,
    fun h ↦ h.preimage e.continuous⟩

@[simp, grind =] theorem _root_.Homeomorph.isSelivanovPi0_preimage_iff (e : X ≃ₜ Y)
    {α : Ordinal.{0}} {s : Set Y} :
    IsSelivanovPi0 α (e ⁻¹' s) ↔ IsSelivanovPi0 α s :=
  e.isSelivanovSigma0_preimage_iff (s := sᶜ)

@[simp, grind =] theorem _root_.Homeomorph.isSelivanovDelta0_preimage_iff (e : X ≃ₜ Y)
    {α : Ordinal.{0}} {s : Set Y} :
    IsSelivanovDelta0 α (e ⁻¹' s) ↔ IsSelivanovDelta0 α s := by
  rw [isSelivanovDelta0_iff, isSelivanovDelta0_iff, e.isSelivanovSigma0_preimage_iff,
    e.isSelivanovPi0_preimage_iff]

/-- Cartesian product closure of `IsSelivanovSigma0 α`. -/
theorem IsSelivanovSigma0.prod {α : Ordinal.{0}} {s : Set X} {t : Set Y}
    (hs : IsSelivanovSigma0 α s) (ht : IsSelivanovSigma0 α t) : IsSelivanovSigma0 α (s ×ˢ t) := by
  rw [Set.prod_eq]; exact (hs.preimage continuous_fst).inter (ht.preimage continuous_snd)

/-- Cartesian product closure of `IsSelivanovPi0 α`. -/
theorem IsSelivanovPi0.prod {α : Ordinal.{0}} {s : Set X} {t : Set Y}
    (hs : IsSelivanovPi0 α s) (ht : IsSelivanovPi0 α t) : IsSelivanovPi0 α (s ×ˢ t) := by
  rw [Set.prod_eq]; exact (hs.preimage continuous_fst).inter (ht.preimage continuous_snd)

/-- Cartesian product closure of `IsSelivanovDelta0 α`. -/
theorem IsSelivanovDelta0.prod {α : Ordinal.{0}} {s : Set X} {t : Set Y}
    (hs : IsSelivanovDelta0 α s) (ht : IsSelivanovDelta0 α t) : IsSelivanovDelta0 α (s ×ˢ t) :=
  ⟨hs.1.prod ht.1, hs.2.prod ht.2⟩

/-- Every `IsSelivanovSigma0 α` set is invariant under topological `Inseparable`. -/
theorem _root_.Inseparable.mem_iff_of_isSelivanovSigma0 {x y : X} (hxy : Inseparable x y)
    {α : Ordinal.{0}} {s : Set X} (hs : IsSelivanovSigma0 α s) : x ∈ s ↔ y ∈ s := by
  induction hs with
  | one hs_open => exact hxy.mem_open_iff hs_open
  | supDiff _ _ A B _ _ _ hs_eq ihA ihB =>
    subst hs_eq; simp only [mem_iUnion, mem_sdiff]
    exact exists_congr fun i ↦ and_congr (ihA i) (not_congr (ihB i))

end Closures

/-! ### Subspace characterizations, bridges to `LowerPowerspace` & `BorelHierarchy`, and diagonal -/

section SubspaceAndBridges

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Along a topologically inducing map `f : X → Y`, `IsSelivanovSigma0 α t` holds iff `t = f ⁻¹' s`
for some `s` satisfying `IsSelivanovSigma0 α s`. -/
theorem _root_.Topology.IsInducing.isSelivanovSigma0_iff {f : X → Y} (hf : IsInducing f)
    {α : Ordinal.{0}} {t : Set X} :
    IsSelivanovSigma0 α t ↔ ∃ s : Set Y, IsSelivanovSigma0 α s ∧ t = f ⁻¹' s := by
  refine ⟨fun ht ↦ ?_, fun ⟨s, hs, ht⟩ ↦ ht ▸ hs.preimage hf.continuous⟩
  induction ht with
  | one ht_open =>
    obtain ⟨s, hs_open, rfl⟩ := hf.isOpen_iff.mp ht_open
    exact ⟨s, isSelivanovSigma0_one_iff.mpr hs_open, rfl⟩
  | supDiff hα β A B hβ _ _ ht_eq ihA ihB =>
    choose A' hA' hA_eq using ihA
    choose B' hB' hB_eq using ihB
    refine ⟨⋃ i, (A' i \ B' i), .supDiff hα β A' B' hβ hA' hB' rfl, ?_⟩
    rw [ht_eq, preimage_iUnion]
    exact iUnion_congr fun i ↦ by rw [hA_eq i, hB_eq i]; rfl

/-- Along a topologically inducing map `f : X → Y`, `IsSelivanovPi0 α t` holds iff `t = f ⁻¹' s`
for some `s` satisfying `IsSelivanovPi0 α s`. -/
theorem _root_.Topology.IsInducing.isSelivanovPi0_iff {f : X → Y} (hf : IsInducing f)
    {α : Ordinal.{0}} {t : Set X} :
    IsSelivanovPi0 α t ↔ ∃ s : Set Y, IsSelivanovPi0 α s ∧ t = f ⁻¹' s := by
  rw [Descriptive.isSelivanovPi0_iff, hf.isSelivanovSigma0_iff]
  refine ⟨fun ⟨s, hs, h_eq⟩ ↦ ⟨sᶜ, ?_, ?_⟩, fun ⟨s, hs, ht⟩ ↦ ⟨sᶜ, hs, ht ▸ rfl⟩⟩
  · rwa [Descriptive.isSelivanovPi0_iff, compl_compl]
  · rw [← compl_compl t, h_eq]; rfl

/-- Along a topological embedding `f : X → Y` with `IsSelivanovSigma0 α (Set.range f)`,
`IsSelivanovSigma0 α t ↔ IsSelivanovSigma0 α (f '' t)`. -/
theorem _root_.Topology.IsEmbedding.isSelivanovSigma0_image_iff {f : X → Y} (hf : IsEmbedding f)
    {α : Ordinal.{0}} (hrange : IsSelivanovSigma0 α (range f)) {t : Set X} :
    IsSelivanovSigma0 α t ↔ IsSelivanovSigma0 α (f '' t) := by
  rw [hf.isInducing.isSelivanovSigma0_iff]
  refine ⟨fun ⟨s, hs, ht⟩ ↦ ?_, fun h_img ↦ ⟨f '' t, h_img, (hf.injective.preimage_image t).symm⟩⟩
  rw [ht, image_preimage_eq_inter_range]; exact hs.inter hrange

/-- Along a topological embedding `f : X → Y` with `IsSelivanovPi0 α (Set.range f)`,
`IsSelivanovPi0 α t ↔ IsSelivanovPi0 α (f '' t)`. -/
theorem _root_.Topology.IsEmbedding.isSelivanovPi0_image_iff {f : X → Y} (hf : IsEmbedding f)
    {α : Ordinal.{0}} (hrange : IsSelivanovPi0 α (range f)) {t : Set X} :
    IsSelivanovPi0 α t ↔ IsSelivanovPi0 α (f '' t) := by
  rw [hf.isInducing.isSelivanovPi0_iff]
  refine ⟨fun ⟨s, hs, ht⟩ ↦ ?_, fun h_img ↦ ⟨f '' t, h_img, (hf.injective.preimage_image t).symm⟩⟩
  rw [ht, image_preimage_eq_inter_range]; exact hs.inter hrange

/-- For a subspace `S : Set X` with `IsSelivanovPi0 α S`, a subset `t : Set S` satisfies
`IsSelivanovPi0 α t` iff `((↑) '' t : Set X)` satisfies `IsSelivanovPi0 α`. -/
theorem isSelivanovPi0_image_subtype_iff {S : Set X} {α : Ordinal.{0}}
    (hS : IsSelivanovPi0 α S) {t : Set S} :
    IsSelivanovPi0 α t ↔ IsSelivanovPi0 α ((↑) '' t : Set X) :=
  IsEmbedding.subtypeVal.isSelivanovPi0_image_iff (Subtype.range_coe.symm ▸ hS)

/-- Explicit characterization of `IsSelivanovSigma0 2 s` as countable unions of differences of open
sets. -/
theorem isSelivanovSigma0_two_iff {s : Set X} :
    IsSelivanovSigma0 2 s ↔
      ∃ A B : ℕ → Set X, (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (B i)) ∧ s = ⋃ i, (A i \ B i) := by
  rw [isSelivanovSigma0_iff_of_two_le le_rfl]
  refine ⟨fun ⟨β, A, B, hβ, hA, hB, hs⟩ ↦ ?_, fun ⟨A, B, hA, hB, hs⟩ ↦
    ⟨fun _ ↦ 1, A, B, fun _ ↦ by norm_num, fun i ↦ .one (hA i), fun i ↦ .one (hB i), hs⟩⟩
  have hβ1 : ∀ i, β i = 1 := fun i ↦ by
    have h2 : β i < (1 : Ordinal.{0}) + 1 := (show (2 : Ordinal.{0}) = 1 + 1 by norm_num) ▸ hβ i
    exact le_antisymm (Order.lt_succ_iff.mp h2) (hA i).one_le
  exact ⟨A, B, fun i ↦ isSelivanovSigma0_one_iff.mp (hβ1 i ▸ hA i),
    fun i ↦ isSelivanovSigma0_one_iff.mp (hβ1 i ▸ hB i), hs⟩

/-- Explicit characterization of `IsSelivanovPi0 2 s` as countable intersections of Heyting
implications `A i ⇨ B i` between open sets. -/
theorem isSelivanovPi0_two_iff {s : Set X} :
    IsSelivanovPi0 2 s ↔
      ∃ A B : ℕ → Set X, (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (B i)) ∧ s = ⋂ i, (A i ⇨ B i) := by
  rw [isSelivanovPi0_iff, isSelivanovSigma0_two_iff]
  refine exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [← compl_compl s, hs, compl_iUnion]; exact iInter_congr fun _ ↦ compl_sdiff
  · rw [hs, compl_iInter]; exact iUnion_congr fun _ ↦ compl_himp

/-- Exact equivalence between `Descriptive.IsSelivanovPi0 2` and `TopologicalSpace.IsPi0Two` from
`PaperLib.Topology.Sets.LowerPowerspace`. -/
theorem isSelivanovPi0_two_iff_isPi0Two {S : Set X} :
    IsSelivanovPi0 2 S ↔ TopologicalSpace.IsPi0Two S := by
  rw [isSelivanovPi0_two_iff, TopologicalSpace.isPi0Two_iff]

/-- Characterization of `TopologicalSpace.IsQuasiPolishSpace X` via `IsSelivanovPi0 2` embeddings
into `ℕ → Prop`. -/
theorem isQuasiPolishSpace_iff_exists_isSelivanovPi0_two (Z : Type*) [TopologicalSpace Z] :
    TopologicalSpace.IsQuasiPolishSpace Z ↔
      ∃ f : Z → (ℕ → Prop), IsEmbedding f ∧ IsSelivanovPi0 2 (range f) := by
  rw [TopologicalSpace.isQuasiPolishSpace_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ isSelivanovPi0_two_iff_isPi0Two.symm

/-- Every open set satisfies `IsSelivanovSigma0 1`. -/
theorem _root_.IsOpen.isSelivanovSigma0_one {s : Set X} (hs : IsOpen s) : IsSelivanovSigma0 1 s :=
  isSelivanovSigma0_one_iff.mpr hs

/-- Every open set satisfies `IsSelivanovPi0 2`. -/
theorem _root_.IsOpen.isSelivanovPi0_two {s : Set X} (hs : IsOpen s) : IsSelivanovPi0 2 s :=
  hs.isSelivanovSigma0_one.isSelivanovPi0_of_lt (by norm_num)

/-- For open sets `A, B : Set X`, `A ⇨ B` satisfies `IsSelivanovPi0 2`. -/
theorem _root_.IsOpen.isSelivanovPi0_two_himp {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) :
    IsSelivanovPi0 2 (A ⇨ B) :=
  hA.isSelivanovSigma0_one.himp_of_lt hB.isSelivanovSigma0_one (by norm_num) (by norm_num)

/-- Every open set satisfies `IsSelivanovDelta0 2`. -/
theorem _root_.IsOpen.isSelivanovDelta0_two {s : Set X} (hs : IsOpen s) : IsSelivanovDelta0 2 s :=
  hs.isSelivanovSigma0_one.isSelivanovDelta0_of_lt (by norm_num)

/-- Every closed set satisfies `IsSelivanovPi0 1`. -/
theorem _root_.IsClosed.isSelivanovPi0_one {s : Set X} (hs : IsClosed s) : IsSelivanovPi0 1 s :=
  isSelivanovPi0_one_iff.mpr hs

/-- Every closed set satisfies `IsSelivanovSigma0 2`. -/
theorem _root_.IsClosed.isSelivanovSigma0_two {s : Set X} (hs : IsClosed s) :
    IsSelivanovSigma0 2 s := hs.isSelivanovPi0_one.isSelivanovSigma0_of_lt (by norm_num)

/-- Every closed set satisfies `IsSelivanovPi0 2`. -/
theorem _root_.IsClosed.isSelivanovPi0_two {s : Set X} (hs : IsClosed s) : IsSelivanovPi0 2 s :=
  hs.isSelivanovPi0_one.mono (by norm_num)

/-- Every closed set satisfies `IsSelivanovDelta0 2`. -/
theorem _root_.IsClosed.isSelivanovDelta0_two {s : Set X} (hs : IsClosed s) :
    IsSelivanovDelta0 2 s := hs.isSelivanovPi0_one.isSelivanovDelta0_of_lt (by norm_num)

/-- Every `IsGδ` set in any topological space belongs to `IsSelivanovPi0 2`. -/
theorem _root_.IsGδ.isSelivanovPi0_two {s : Set X} (hs : IsGδ s) : IsSelivanovPi0 2 s := by
  obtain ⟨U, hU, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hs
  exact IsSelivanovPi0.iInter_nat fun n ↦ (hU n).isSelivanovPi0_two

/-- In a `T1Space`, every singleton `{x}` belongs to `IsSelivanovPi0 1`. -/
theorem isSelivanovPi0_one_singleton [T1Space X] (x : X) : IsSelivanovPi0 1 ({x} : Set X) :=
  isClosed_singleton.isSelivanovPi0_one

/-- In a `T1Space`, every singleton `{x}` belongs to `IsSelivanovDelta0 2`. -/
theorem isSelivanovDelta0_two_singleton [T1Space X] (x : X) : IsSelivanovDelta0 2 ({x} : Set X) :=
  isClosed_singleton.isSelivanovDelta0_two

/-- In a `T1Space`, every countable subset belongs to `IsSelivanovSigma0 2`. -/
theorem _root_.Set.Countable.isSelivanovSigma0_two [T1Space X] {s : Set X} (hs : s.Countable) :
    IsSelivanovSigma0 2 s := by
  have heq : s = ⋃ x ∈ s, ({x} : Set X) := by ext y; simp
  exact heq ▸ IsSelivanovSigma0.biUnion hs (by norm_num) fun x _ ↦
    isClosed_singleton.isSelivanovSigma0_two

/-- In a `PerfectlyNormalSpace`, `IsSelivanovPi0 2 s` coincides with `IsGδ s`. -/
theorem isSelivanovPi0_two_iff_isGδ [PerfectlyNormalSpace X] {s : Set X} :
    IsSelivanovPi0 2 s ↔ IsGδ s := by
  refine ⟨fun hs ↦ ?_, IsGδ.isSelivanovPi0_two⟩
  obtain ⟨A, B, hA, hB, rfl⟩ := isSelivanovPi0_two_iff.mp hs
  refine IsGδ.iInter fun i ↦ ?_
  have heq : A i ⇨ B i = (A i)ᶜ ∪ B i := by ext x; simp [mem_himp_iff, imp_iff_not_or]
  exact heq ▸ (hA i).isClosed_compl.isGδ.union (hB i).isGδ

/-- Every finite-level `IsBoldfaceSigma0 n` set (`1 ≤ n`) belongs to `IsSelivanovSigma0 n` in any
topological space. -/
theorem IsBoldfaceSigma0.isSelivanovSigma0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfaceSigma0 n s) : IsSelivanovSigma0 n s := by
  induction n generalizing s with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact (Nat.cast_one (R := Ordinal.{0})).symm ▸
        isSelivanovSigma0_one_iff.mpr (isBoldfaceSigma0_one_iff.mp hs)
    | succ k =>
      obtain ⟨B, hB, rfl⟩ := isBoldfaceSigma0_add_two_iff.mp hs
      refine IsSelivanovSigma0.iUnion_nat fun i ↦ ?_
      have hBi : IsSelivanovPi0 (k + 1 : ℕ) (B i) := ih (Nat.succ_pos k) (hB i)
      exact hBi.isSelivanovSigma0_of_lt (by exact_mod_cast Nat.lt_succ_self (k + 1))

/-- Every finite-level `IsBoldfacePi0 n` set (`1 ≤ n`) belongs to `IsSelivanovPi0 n`. -/
theorem IsBoldfacePi0.isSelivanovPi0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfacePi0 n s) : IsSelivanovPi0 n s :=
  IsBoldfaceSigma0.isSelivanovSigma0 hn (isBoldfacePi0_iff.mp hs)

/-- Every finite-level `IsBoldfaceDelta0 n` set (`1 ≤ n`) belongs to `IsSelivanovDelta0 n`. -/
theorem IsBoldfaceDelta0.isSelivanovDelta0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfaceDelta0 n s) : IsSelivanovDelta0 n s :=
  ⟨IsBoldfaceSigma0.isSelivanovSigma0 hn hs.isBoldfaceSigma0,
    IsBoldfacePi0.isSelivanovPi0 hn hs.isBoldfacePi0⟩

private lemma isBoldfaceSigma0_succ_of_perfectlyNormal [PerfectlyNormalSpace X] {k : ℕ}
    (hk : 1 ≤ k) {A : Set X} (hA : IsBoldfaceSigma0 k A) : IsBoldfaceSigma0 (k + 1) A := by
  induction k generalizing A with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero =>
      rw [← isBoldfacePi0_compl_iff, isBoldfacePi0_two_iff_isGδ]
      exact (isBoldfaceSigma0_one_iff.mp hA).isClosed_compl.isGδ
    | succ l =>
      obtain ⟨B, hB, rfl⟩ := isBoldfaceSigma0_add_two_iff.mp hA
      exact isBoldfaceSigma0_add_two_iff.mpr ⟨B, fun j ↦ ihm (Nat.succ_pos l) (hB j), rfl⟩

/-- On a `PerfectlyNormalSpace`, `IsSelivanovSigma0 n s ↔ IsBoldfaceSigma0 n s` (`1 ≤ n`). -/
theorem isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 [PerfectlyNormalSpace X] {n : ℕ}
    (hn : 1 ≤ n) {s : Set X} :
    IsSelivanovSigma0 n s ↔ IsBoldfaceSigma0 n s := by
  refine ⟨fun hs ↦ ?_, IsBoldfaceSigma0.isSelivanovSigma0 hn⟩
  induction n using Nat.strongRecOn generalizing s with
  | ind n ihn =>
    rcases n with _ | _ | m
    · omega
    · rw [Nat.zero_add, Nat.cast_one] at hs
      exact isBoldfaceSigma0_one_iff.mpr (isSelivanovSigma0_one_iff.mp hs)
    · have h2 : (2 : Ordinal.{0}) ≤ ((m + 2 : ℕ) : Ordinal.{0}) := by exact_mod_cast (by omega)
      obtain ⟨β, A, B, hβ, hA, hB, rfl⟩ := (isSelivanovSigma0_iff_of_two_le h2).mp hs
      refine IsBoldfaceSigma0.iUnion_nat fun i ↦ ?_
      have hbi := hβ i
      have hle : β i ≤ ((m + 1 : ℕ) : Ordinal.{0}) := Order.le_of_lt_add_one
        (by rwa [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one] at hbi)
      have hAi : IsBoldfaceSigma0 (m + 2) (A i) :=
        isBoldfaceSigma0_succ_of_perfectlyNormal (Nat.succ_pos m)
          (ihn (m + 1) (by omega) (Nat.succ_pos m) ((hA i).mono hle))
      have hBic : IsBoldfaceSigma0 (m + 2) (B i)ᶜ :=
        (isBoldfacePi0_compl_iff.mpr
          (ihn (m + 1) (by omega) (Nat.succ_pos m) ((hB i).mono hle))).isBoldfaceSigma0_succ
      rw [Set.sdiff_eq]; exact hAi.inter hBic

/-- On a `PerfectlyNormalSpace`, `IsSelivanovPi0 n s ↔ IsBoldfacePi0 n s` for every `1 ≤ n`. -/
theorem isSelivanovPi0_natCast_iff_isBoldfacePi0 [PerfectlyNormalSpace X] {n : ℕ}
    (hn : 1 ≤ n) {s : Set X} : IsSelivanovPi0 n s ↔ IsBoldfacePi0 n s := by
  rw [isSelivanovPi0_iff, isBoldfacePi0_iff, isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 hn]

/-- On a `PerfectlyNormalSpace`, `IsSelivanovDelta0 n s ↔ IsBoldfaceDelta0 n s` (`1 ≤ n`). -/
theorem isSelivanovDelta0_natCast_iff_isBoldfaceDelta0 [PerfectlyNormalSpace X] {n : ℕ}
    (hn : 1 ≤ n) {s : Set X} : IsSelivanovDelta0 n s ↔ IsBoldfaceDelta0 n s := by
  rw [isSelivanovDelta0_iff, isBoldfaceDelta0_iff,
    isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 hn,
    isSelivanovPi0_natCast_iff_isBoldfacePi0 hn]

/-- Every `IsSelivanovSigma0 α` subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsSelivanovSigma0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {α : Ordinal.{0}} {s : Set X} (hs : IsSelivanovSigma0 α s) : MeasurableSet s := by
  induction hs with
  | one hs_open => exact hs_open.measurableSet
  | supDiff _ _ _ _ _ _ _ hs_eq ihA ihB =>
    exact hs_eq ▸ MeasurableSet.iUnion fun i ↦ (ihA i).diff (ihB i)

/-- Every `IsSelivanovPi0 α` subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsSelivanovPi0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {α : Ordinal.{0}} {s : Set X} (hs : IsSelivanovPi0 α s) : MeasurableSet s :=
  (IsSelivanovSigma0.measurableSet hs).of_compl

/-- Every `IsSelivanovDelta0 α` subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsSelivanovDelta0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {α : Ordinal.{0}} {s : Set X} (hs : IsSelivanovDelta0 α s) : MeasurableSet s :=
  hs.1.measurableSet

/-- In a $T_0$ space `X` with topological basis `B`, `x = y ↔ ∀ U ∈ B, (x ∈ U ↔ y ∈ U)`. -/
theorem _root_.TopologicalSpace.IsTopologicalBasis.eq_iff_forall_mem_iff [T0Space X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) {x y : X} :
    x = y ↔ ∀ U ∈ B, (x ∈ U ↔ y ∈ U) := by
  refine ⟨by rintro rfl U _; rfl, fun h ↦ Inseparable.eq ?_⟩
  rw [inseparable_iff_forall_isOpen]; intro U hU
  rw [hB.open_eq_sUnion' hU]; simp only [mem_sUnion]
  exact ⟨fun ⟨V, ⟨hVB, hVU⟩, hxV⟩ ↦ ⟨V, ⟨hVB, hVU⟩, (h V hVB).mp hxV⟩,
    fun ⟨V, ⟨hVB, hVU⟩, hyV⟩ ↦ ⟨V, ⟨hVB, hVU⟩, (h V hVB).mpr hyV⟩⟩

/-- In a second-countable $T_0$ space `X`, the diagonal `diagonal X ⊆ X × X` satisfies
`IsSelivanovPi0 2`. -/
theorem isSelivanovPi0_two_diagonal [T0Space X] [SecondCountableTopology X] :
    IsSelivanovPi0 2 (diagonal X) := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  have _ : Countable B := (countable_countableBasis X).to_subtype
  have h_eq : diagonal X =
      ⋂ U : B, (((U.val ×ˢ Set.univ) ⇨ (Set.univ ×ˢ U.val)) ∩
        ((Set.univ ×ˢ U.val) ⇨ (U.val ×ˢ Set.univ))) := by
    ext ⟨x, y⟩
    simp only [mem_diagonal_iff, hB.eq_iff_forall_mem_iff, Subtype.forall, mem_iInter,
      mem_inter_iff, mem_himp_iff, mem_prod, mem_univ, and_true, true_and]
    exact forall₂_congr fun _ _ ↦ iff_iff_implies_and_implies
  rw [h_eq]
  refine IsSelivanovPi0.iInter (by norm_num) fun U ↦ ?_
  have h1 : IsOpen (U.val ×ˢ (Set.univ : Set X)) := (hB.isOpen U.property).prod isOpen_univ
  have h2 : IsOpen ((Set.univ : Set X) ×ˢ U.val) := isOpen_univ.prod (hB.isOpen U.property)
  exact (h1.isSelivanovPi0_two_himp h2).inter (h2.isSelivanovPi0_two_himp h1)

/-- `TopologicalSpace.IsPi0Two` form of `isSelivanovPi0_two_diagonal`. -/
theorem isPi0Two_diagonal [T0Space X] [SecondCountableTopology X] :
    TopologicalSpace.IsPi0Two (diagonal X) :=
  isSelivanovPi0_two_iff_isPi0Two.mp isSelivanovPi0_two_diagonal

end SubspaceAndBridges

/-! ### Countable product closure of quasi-Polish spaces -/

section CountableQuasiPolishProducts

/-- Embedding of an indexed product of Sierpiński cubes `ι → ℕ → Prop` into `ℕ → Prop` along a
coding map `e : ι × ℕ → ℕ`, sending coordinates outside `Set.range e` to `True`. -/
def embedPiSierpinskiCube {ι : Type*} (e : ι × ℕ → ℕ) (g : ι → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p : ι × ℕ, e p = n → g p.1 p.2

theorem embedPiSierpinskiCube_def {ι : Type*} (e : ι × ℕ → ℕ) (g : ι → ℕ → Prop) (n : ℕ) :
    embedPiSierpinskiCube e g n = (∀ p : ι × ℕ, e p = n → g p.1 p.2) := rfl

@[simp, grind =] theorem embedPiSierpinskiCube_apply {ι : Type*} {e : ι × ℕ → ℕ}
    {g : ι → ℕ → Prop} {n : ℕ} :
    embedPiSierpinskiCube e g n ↔ ∀ p : ι × ℕ, e p = n → g p.1 p.2 := Iff.rfl

/-- Along an injective coding `e`, `embedPiSierpinskiCube e g (e (i, k))` recovers `g i k`. -/
theorem embedPiSierpinskiCube_apply_eq {ι : Type*} {e : ι × ℕ → ℕ} (he : Function.Injective e)
    (g : ι → ℕ → Prop) (i : ι) (k : ℕ) :
    embedPiSierpinskiCube e g (e (i, k)) = g i k :=
  propext ⟨fun h ↦ h (i, k) rfl, fun hg _ hp ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he hp); exact hg⟩

/-- Outside `Set.range e`, `embedPiSierpinskiCube e g n` equals `True`. -/
theorem embedPiSierpinskiCube_apply_of_not_exists {ι : Type*} {e : ι × ℕ → ℕ}
    (g : ι → ℕ → Prop) {n : ℕ} (hn : ¬ ∃ p : ι × ℕ, e p = n) :
    embedPiSierpinskiCube e g n = True :=
  eq_true fun p hp ↦ False.elim (hn ⟨p, hp⟩)

private lemma isEmbedding_embedPiSierpinskiCube {ι : Type*} {e : ι × ℕ → ℕ}
    (he : Function.Injective e) : IsEmbedding (embedPiSierpinskiCube e) := by
  have hcont : Continuous (embedPiSierpinskiCube e) := continuous_pi fun n ↦ by
    rw [continuous_Prop]
    by_cases h : ∃ p : ι × ℕ, e p = n
    · obtain ⟨⟨i, k⟩, rfl⟩ := h
      have heq : {g : ι → ℕ → Prop | embedPiSierpinskiCube e g (e (i, k))} =
          {g : ι → ℕ → Prop | g i k} := by
        ext g; exact iff_of_eq (embedPiSierpinskiCube_apply_eq he g i k)
      exact heq ▸ continuous_Prop.mp ((continuous_apply k).comp (continuous_apply i))
    · have heq : {g : ι → ℕ → Prop | embedPiSierpinskiCube e g n} = Set.univ :=
        eq_univ_of_forall fun g p hp ↦ False.elim (h ⟨p, hp⟩)
      exact heq ▸ isOpen_univ
  have hleft : Function.LeftInverse (fun (z : ℕ → Prop) i k ↦ z (e (i, k)))
      (embedPiSierpinskiCube e) :=
    fun g ↦ funext fun i ↦ funext fun k ↦ embedPiSierpinskiCube_apply_eq he g i k
  exact hleft.isEmbedding
    (continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply (e (i, k))) hcont

private lemma isPi0Two_range_embedPiSierpinskiCube {ι : Type*} {e : ι × ℕ → ℕ}
    (he : Function.Injective e) :
    TopologicalSpace.IsPi0Two (range (embedPiSierpinskiCube e)) := by
  have hrange : range (embedPiSierpinskiCube e) =
      ⋂ n : ℕ, ({z : ℕ → Prop | ¬ ∃ p : ι × ℕ, e p = n} ⇨ {z : ℕ → Prop | z n}) := by
    ext z; simp only [mem_range, mem_iInter, mem_himp_iff, mem_ofPred_eq]
    refine ⟨fun ⟨g, hg⟩ n hn ↦ ?_, fun hz ↦ ⟨fun i k ↦ z (e (i, k)), funext fun n ↦ ?_⟩⟩
    · rw [← hg, embedPiSierpinskiCube_apply_of_not_exists g hn]; trivial
    · by_cases h : ∃ p : ι × ℕ, e p = n
      · obtain ⟨⟨i, k⟩, rfl⟩ := h
        exact embedPiSierpinskiCube_apply_eq he (fun i k ↦ z (e (i, k))) i k
      · rw [embedPiSierpinskiCube_apply_of_not_exists _ h, eq_true (hz n h)]
  exact hrange ▸ TopologicalSpace.IsPi0Two.iInter_nat fun n ↦
    TopologicalSpace.IsPi0Two.himp_of_isOpen isOpen_const (continuous_Prop.mp (continuous_apply n))

/-- Homeomorphisms preserve `TopologicalSpace.IsQuasiPolishSpace`. -/
theorem _root_.Homeomorph.isQuasiPolishSpace {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace.IsQuasiPolishSpace Z] (e : Z ≃ₜ W) :
    TopologicalSpace.IsQuasiPolishSpace W :=
  TopologicalSpace.IsQuasiPolishSpace.of_isEmbedding e.symm.isEmbedding
    (by rw [e.symm.surjective.range_eq]; exact isOpen_univ.isPi0Two)

/-- Countable products `∀ i : ι, Y i` (`[Countable ι]`) of quasi-Polish spaces are quasi-Polish. -/
instance _root_.TopologicalSpace.instIsQuasiPolishSpacePi {ι : Type*} [Countable ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, TopologicalSpace.IsQuasiPolishSpace (Y i)] :
    TopologicalSpace.IsQuasiPolishSpace (∀ i, Y i) := by
  choose f hf_emb hf_pi02 using fun i ↦
    (TopologicalSpace.isQuasiPolishSpace_iff (Y i)).mp inferInstance
  obtain ⟨e, he⟩ := exists_injective_nat (ι × ℕ)
  have hcube : TopologicalSpace.IsQuasiPolishSpace (ι → ℕ → Prop) :=
    TopologicalSpace.IsQuasiPolishSpace.of_isEmbedding (isEmbedding_embedPiSierpinskiCube he)
      (isPi0Two_range_embedPiSierpinskiCube he)
  let F : (∀ i, Y i) → (ι → ℕ → Prop) := fun y i ↦ f i (y i)
  have hF_emb : IsEmbedding F := .piMap hf_emb
  have hF_range : range F = ⋂ i : ι, (fun g : ι → ℕ → Prop ↦ g i) ⁻¹' range (f i) := by
    ext g; simp only [F, mem_range, mem_iInter, mem_preimage, funext_iff]
    exact ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, hy i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩
  exact TopologicalSpace.IsQuasiPolishSpace.of_isEmbedding hF_emb
    (hF_range ▸ TopologicalSpace.IsPi0Two.iInter_countable fun i ↦
      (hf_pi02 i).preimage (continuous_apply i))

/-- `ℕ`-indexed products `∀ n : ℕ, Y n` of quasi-Polish spaces are quasi-Polish, extending
`TopologicalSpace.instIsQuasiPolishSpaceProd` from `LowerPowerspace`. -/
instance _root_.TopologicalSpace.instIsQuasiPolishSpacePiNat {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, TopologicalSpace.IsQuasiPolishSpace (Y n)] :
    TopologicalSpace.IsQuasiPolishSpace (∀ n : ℕ, Y n) :=
  TopologicalSpace.instIsQuasiPolishSpacePi

end CountableQuasiPolishProducts

/-! ### Non-vacuity and separation witnesses on `Prop` (`sierpinskiSpace`) and `ℝ` -/

section SeparationWitnesses

/-- On Sierpiński space `Prop`, `{True}` belongs to `IsSelivanovSigma0 1`. -/
theorem isSelivanovSigma0_one_singleton_true : IsSelivanovSigma0 1 ({True} : Set Prop) :=
  isOpen_singleton_true.isSelivanovSigma0_one

/-- On Sierpiński space `Prop`, `{True}` does not belong to `IsSelivanovPi0 1`. -/
theorem not_isSelivanovPi0_one_singleton_true : ¬ IsSelivanovPi0 1 ({True} : Set Prop) := by
  rw [isSelivanovPi0_one_iff, ← isOpen_compl_iff]
  intro ho
  have hf : False ∈ ({True} : Set Prop)ᶜ := by simp
  have ht : True ∈ ({True} : Set Prop)ᶜ :=
    (IsUpperSet.isOpen_iff_isUpperSet.mp ho) False.elim hf
  simp at ht

/-- On Sierpiński space `Prop`, `{True}` belongs to `IsSelivanovDelta0 2` but not
`IsSelivanovDelta0 1`. -/
theorem isSelivanovDelta0_two_and_not_one_singleton_true :
    IsSelivanovDelta0 2 ({True} : Set Prop) ∧ ¬ IsSelivanovDelta0 1 ({True} : Set Prop) :=
  ⟨isOpen_singleton_true.isSelivanovDelta0_two,
    fun h ↦ not_isSelivanovPi0_one_singleton_true h.2⟩

/-- On Sierpiński space `Prop`, `{False}` is closed, hence belongs to `IsSelivanovPi0 1` and
`IsSelivanovPi0 2`. -/
theorem isSelivanovPi0_two_singleton_false : IsSelivanovPi0 2 ({False} : Set Prop) := by
  have hcl : IsClosed ({False} : Set Prop) := by
    have heq : ({False} : Set Prop) = ({True} : Set Prop)ᶜ := by
      ext p; by_cases hp : p <;> simp [hp]
    exact heq ▸ isOpen_singleton_true.isClosed_compl
  exact hcl.isSelivanovPi0_two

/-- On Sierpiński space `Prop`, `{False}` is not `IsGδ`. -/
theorem not_isGδ_singleton_false_prop : ¬ IsGδ ({False} : Set Prop) := by
  intro h
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp h
  have hf : False ∈ ⋂ n : ℕ, U n := hUeq ▸ mem_singleton False
  have ht : True ∈ ⋂ n : ℕ, U n := mem_iInter.mpr fun n ↦
    (IsUpperSet.isOpen_iff_isUpperSet.mp (hUo n)) False.elim (mem_iInter.mp hf n)
  have htf : True = False := mem_singleton_iff.mp (hUeq.symm ▸ ht)
  exact htf ▸ trivial

/-- Strict separation `IsSelivanovPi0 2 ≠ IsGδ` on the `[Nontrivial]` quasi-Polish space `Prop`
when `[PerfectlyNormalSpace]` is omitted. -/
theorem exists_isSelivanovPi0_two_and_not_isGδ_prop :
    ∃ S : Set Prop, IsSelivanovPi0 2 S ∧ ¬ IsGδ S ∧ ¬ IsBoldfacePi0 2 S :=
  ⟨{False}, isSelivanovPi0_two_singleton_false, not_isGδ_singleton_false_prop,
    fun h ↦ not_isGδ_singleton_false_prop (isBoldfacePi0_two_iff_isGδ.mp h)⟩

/-- Strict separation `IsSelivanovDelta0 1 ⊊ IsSelivanovDelta0 2` on `ℝ`. -/
theorem exists_isSelivanovDelta0_two_and_not_isSelivanovDelta0_one_real :
    ∃ s : Set ℝ, IsSelivanovDelta0 2 s ∧ ¬ IsSelivanovDelta0 1 s :=
  ⟨Set.Ioi 0, isOpen_Ioi.isSelivanovDelta0_two,
    fun h ↦ not_isBoldfaceDelta0_one_Ioi_zero
      (isBoldfaceDelta0_one_iff.mpr (isSelivanovDelta0_one_iff.mp h))⟩

/-- The uncountable Sierpiński power `Set ℕ → Prop` is not quasi-Polish (by Cantor's theorem). -/
theorem not_isQuasiPolishSpace_set_nat_prop :
    ¬ TopologicalSpace.IsQuasiPolishSpace (Set ℕ → Prop) := by
  rintro ⟨f, hf, _⟩
  refine Function.cantor_injective (fun S : Set (Set ℕ) ↦ {n : ℕ | f (· ∈ S) n}) fun S₁ S₂ h ↦ ?_
  have hf_eq : f (· ∈ S₁) = f (· ∈ S₂) := funext fun n ↦ propext (Set.ext_iff.mp h n)
  have hmem := hf.injective hf_eq
  ext A
  exact iff_of_eq (congr_fun hmem A)

end SeparationWitnesses

end Descriptive
