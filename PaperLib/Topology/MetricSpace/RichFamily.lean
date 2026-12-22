module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable

/-!
# Rich Families of Closed Separable Subspaces

This module develops the theory of rich families of closed separable subsets in topological and
pseudometric spaces, together with rich families of closed separable real linear subspaces and
countable rational linear-span approximation in real seminormed spaces. All definitions and
theorems are proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsRichFamily`, `TopologicalSpace.isRichFamily_def`,
  `TopologicalSpace.isRichFamily_iff`: rich families of closed separable subsets of a topological
  space (closedness and separability of members, cofinality over separable subsets, and
  `σ`-closedness under closures of monotone countable unions).
- `TopologicalSpace.IsRichFamily.isClosed`, `TopologicalSpace.IsRichFamily.isSeparable`,
  `TopologicalSpace.isSeparable_iff_separableSpace`,
  `TopologicalSpace.IsRichFamily.separableSpace`,
  `TopologicalSpace.IsRichFamily.exists_superset`,
  `TopologicalSpace.IsRichFamily.exists_superset_of_isClosed`,
  `TopologicalSpace.IsRichFamily.of_isClosed`,
  `TopologicalSpace.IsRichFamily.closure_iUnion_mem`,
  `TopologicalSpace.IsRichFamily.nonempty`, `TopologicalSpace.IsRichFamily.sUnion_eq_univ`,
  `TopologicalSpace.isRichFamily_closedSeparable`: structural and covering API for rich families.
- `TopologicalSpace.IsRichFamily.iInter`, `TopologicalSpace.IsRichFamily.iInter_nat`,
  `TopologicalSpace.IsRichFamily.inter`: stability of rich families under countable and binary
  intersections via diagonal pairing.
- `Submodule.IsRichSubspaceFamily`, `Submodule.isRichSubspaceFamily_def`,
  `Submodule.isRichSubspaceFamily_iff`, `Submodule.IsRichSubspaceFamily.isClosed`,
  `Submodule.IsRichSubspaceFamily.isSeparable`, `Submodule.IsRichSubspaceFamily.separableSpace`,
  `Submodule.IsRichSubspaceFamily.exists_le`,
  `Submodule.IsRichSubspaceFamily.exists_le_of_isClosed`,
  `Submodule.IsRichSubspaceFamily.of_isClosed`,
  `Submodule.IsRichSubspaceFamily.topologicalClosure_iSup_mem`,
  `Submodule.IsRichSubspaceFamily.nonempty`, `Submodule.IsRichSubspaceFamily.iSup_eq_top`,
  `Submodule.coe_topologicalClosure_iSup_of_monotone`,
  `Submodule.isRichSubspaceFamily_closedSeparable`, `Submodule.IsRichSubspaceFamily.iInter`,
  `Submodule.IsRichSubspaceFamily.iInter_nat`, `Submodule.IsRichSubspaceFamily.inter`: rich
  families of closed separable linear subspaces of a real seminormed space and their countable
  intersection permanence.
- `Submodule.qSpanSet`, `Submodule.qSpanSet_def`, `Submodule.qSpanSet_countable`,
  `Submodule.qSpanSet_mono`, `Submodule.qSpanSet_subset_span`,
  `Submodule.exists_mem_qSpanSet_norm_sub_lt`, `Submodule.closure_qSpanSet`,
  `Submodule.isSeparable_topologicalClosure_span`: countable rational linear combinations and
  density in the topological closure of the real linear span.

## References

* M. Fabian, A. Ioffe, J. P. Revalski, *A general scheme for separably reducible properties*,
  arXiv:2205.01599 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set

section DiagonalHelpers

private lemma iSup_eq_iSup_pair {α : Type*} [CompleteLattice α] {f : ℕ → α} (hf : Monotone f)
    (k : ℕ) : (⨆ n, f n) = ⨆ m, f (Nat.pair k m) :=
  le_antisymm
    (iSup_le fun n ↦ le_iSup_of_le n (hf (Nat.right_le_pair k n)))
    (iSup_le fun m ↦ le_iSup f (Nat.pair k m))

private lemma exists_monotone_nat_mem_unpair {α ι : Type*} [Preorder α] {P : α → Prop}
    {ℛ : ι → Set α} (hP : ∀ i {a}, a ∈ ℛ i → P a)
    (hex : ∀ i {a₀}, P a₀ → ∃ a ∈ ℛ i, a₀ ≤ a) (e : ℕ → ι) {a₀ : α} (ha₀ : P a₀) :
    ∃ W : ℕ → α, Monotone W ∧ a₀ ≤ W 0 ∧ ∀ n, W n ∈ ℛ (e n.unpair.1) := by
  classical
  let step : ∀ n : ℕ, { a : α // a ∈ ℛ (e n.unpair.1) } →
      { a : α // a ∈ ℛ (e (n + 1).unpair.1) } := fun n prev ↦
    let h := hex (e (n + 1).unpair.1) (hP (e n.unpair.1) prev.property)
    ⟨h.choose, h.choose_spec.1⟩
  have hstep_le : ∀ (n : ℕ) (prev : { a : α // a ∈ ℛ (e n.unpair.1) }),
      prev.val ≤ (step n prev).val := fun n prev ↦
    (hex (e (n + 1).unpair.1) (hP (e n.unpair.1) prev.property)).choose_spec.2
  let h0 := hex (e (0 : ℕ).unpair.1) ha₀
  let seq : ∀ n : ℕ, { a : α // a ∈ ℛ (e n.unpair.1) } :=
    Nat.rec ⟨h0.choose, h0.choose_spec.1⟩ step
  refine ⟨fun n ↦ (seq n).val, monotone_nat_of_le_succ fun n ↦ hstep_le n (seq n),
    h0.choose_spec.2, fun n ↦ (seq n).property⟩

end DiagonalHelpers

namespace TopologicalSpace

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A family `ℛ` of subsets of a topological space `X` is a *rich family* of closed separable
subsets if every member of `ℛ` is closed and separable, every separable subset of `X` is contained
in some member of `ℛ`, and `ℛ` is closed under closures of unions of monotone sequences in `ℛ`. -/
def IsRichFamily (ℛ : Set (Set X)) : Prop :=
  (∀ Y ∈ ℛ, IsClosed Y ∧ IsSeparable Y) ∧
  (∀ Y₀ : Set X, IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y) ∧
  (∀ Y : ℕ → Set X, Monotone Y → (∀ n, Y n ∈ ℛ) → closure (⋃ n, Y n) ∈ ℛ)

/-- Definitional equality characterizing `IsRichFamily`. -/
lemma isRichFamily_def (ℛ : Set (Set X)) :
    IsRichFamily ℛ =
      ((∀ Y ∈ ℛ, IsClosed Y ∧ IsSeparable Y) ∧
      (∀ Y₀ : Set X, IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y) ∧
      (∀ Y : ℕ → Set X, Monotone Y → (∀ n, Y n ∈ ℛ) → closure (⋃ n, Y n) ∈ ℛ)) :=
  Eq.refl _

/-- Characterization of `IsRichFamily` as an equivalence. -/
@[simp, grind =]
lemma isRichFamily_iff {ℛ : Set (Set X)} :
    IsRichFamily ℛ ↔
      (∀ Y ∈ ℛ, IsClosed Y ∧ IsSeparable Y) ∧
      (∀ Y₀ : Set X, IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y) ∧
      (∀ Y : ℕ → Set X, Monotone Y → (∀ n, Y n ∈ ℛ) → closure (⋃ n, Y n) ∈ ℛ) :=
  Iff.rfl

/-- Every member of a rich family is closed. -/
lemma IsRichFamily.isClosed {ℛ : Set (Set X)} (h : IsRichFamily ℛ) {Y : Set X} (hY : Y ∈ ℛ) :
    IsClosed Y :=
  (h.1 Y hY).1

/-- Every member of a rich family is a separable subset. -/
lemma IsRichFamily.isSeparable {ℛ : Set (Set X)} (h : IsRichFamily ℛ) {Y : Set X} (hY : Y ∈ ℛ) :
    IsSeparable Y :=
  (h.1 Y hY).2

/-- Cofinality of a rich family: every separable subset `Y₀` of `X` is contained in some member of
`ℛ`. -/
lemma IsRichFamily.exists_superset {ℛ : Set (Set X)} (h : IsRichFamily ℛ) {Y₀ : Set X}
    (hY₀ : IsSeparable Y₀) : ∃ Y ∈ ℛ, Y₀ ⊆ Y :=
  h.2.1 Y₀ hY₀

/-- If every closed separable subset of `X` is contained in some member of `ℛ`, then every
separable subset of `X` is contained in some member of `ℛ`. -/
lemma IsRichFamily.exists_superset_of_isClosed {ℛ : Set (Set X)}
    (hcof : ∀ Y₀ : Set X, IsClosed Y₀ → IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y) {Y₀ : Set X}
    (hY₀ : IsSeparable Y₀) : ∃ Y ∈ ℛ, Y₀ ⊆ Y := by
  obtain ⟨Y, hY, hsub⟩ := hcof (closure Y₀) isClosed_closure hY₀.closure
  exact ⟨Y, hY, subset_closure.trans hsub⟩

/-- Constructor for `IsRichFamily` requiring cofinality only on closed separable subsets. -/
lemma IsRichFamily.of_isClosed {ℛ : Set (Set X)}
    (hmem : ∀ Y ∈ ℛ, IsClosed Y ∧ IsSeparable Y)
    (hcof : ∀ Y₀ : Set X, IsClosed Y₀ → IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y)
    (hσ : ∀ Y : ℕ → Set X, Monotone Y → (∀ n, Y n ∈ ℛ) → closure (⋃ n, Y n) ∈ ℛ) :
    IsRichFamily ℛ :=
  ⟨hmem, fun _ hY₀ ↦ IsRichFamily.exists_superset_of_isClosed hcof hY₀, hσ⟩

/-- `σ`-closedness of a rich family: the closure of the union of any monotone sequence in `ℛ`
belongs to `ℛ`. -/
lemma IsRichFamily.closure_iUnion_mem {ℛ : Set (Set X)} (h : IsRichFamily ℛ) {Y : ℕ → Set X}
    (hmono : Monotone Y) (hY : ∀ n, Y n ∈ ℛ) : closure (⋃ n, Y n) ∈ ℛ :=
  h.2.2 Y hmono hY

/-- Every rich family of closed separable subsets is nonempty. -/
lemma IsRichFamily.nonempty {ℛ : Set (Set X)} (h : IsRichFamily ℛ) : ℛ.Nonempty := by
  obtain ⟨Y, hY, _⟩ := h.exists_superset Set.countable_empty.isSeparable
  exact ⟨Y, hY⟩

/-- Every rich family of closed separable subsets covers the ambient space `X`. -/
theorem IsRichFamily.sUnion_eq_univ {ℛ : Set (Set X)} (h : IsRichFamily ℛ) : ⋃₀ ℛ = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨Y, hY, hxY⟩ := h.exists_superset (Set.finite_singleton x).isSeparable
  exact Set.mem_sUnion.mpr ⟨Y, hY, hxY (Set.mem_singleton x)⟩

/-- The family of all closed separable subsets of a topological space is a rich family. -/
theorem isRichFamily_closedSeparable : IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y} :=
  ⟨fun _ hY ↦ hY,
    fun Y₀ hY₀ ↦ ⟨closure Y₀, ⟨isClosed_closure, hY₀.closure⟩, subset_closure⟩,
    fun _ _ hY ↦ ⟨isClosed_closure, (IsSeparable.iUnion fun n ↦ (hY n).2).closure⟩⟩

/-- The intersection of a nonempty countable collection of rich families of closed separable
subsets of `X` is again a rich family. -/
theorem IsRichFamily.iInter {ι : Type*} [Countable ι] [Nonempty ι] {ℛ : ι → Set (Set X)}
    (hℛ : ∀ i, IsRichFamily (ℛ i)) : IsRichFamily (⋂ i, ℛ i) := by
  refine ⟨fun Y hY ↦ ?_, fun Y₀ hY₀ ↦ ?_, fun Y hmono hY ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hℛ i₀).1 Y (Set.mem_iInter.mp hY i₀)
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨W, hW_mono, hY₀_sub, hW_mem⟩ :=
      exists_monotone_nat_mem_unpair (fun i _ ha ↦ (hℛ i).isSeparable ha)
        (fun i _ ha₀ ↦ (hℛ i).exists_superset ha₀) e hY₀
    refine ⟨closure (⋃ n, W n), Set.mem_iInter.mpr fun i ↦ ?_,
      hY₀_sub.trans ((Set.subset_iUnion W 0).trans subset_closure)⟩
    obtain ⟨k, rfl⟩ := he i
    have hEq : (⋃ n, W n) = ⋃ m, W (Nat.pair k m) := by
      simpa only [Set.iSup_eq_iUnion] using iSup_eq_iSup_pair hW_mono k
    rw [hEq]
    refine (hℛ (e k)).closure_iUnion_mem
      (hW_mono.comp (StrictMono.monotone fun _ _ h ↦ Nat.pair_lt_pair_right k h)) fun m ↦ ?_
    simpa only [Nat.unpair_pair] using hW_mem (Nat.pair k m)
  · exact Set.mem_iInter.mpr fun i ↦
      (hℛ i).closure_iUnion_mem hmono fun n ↦ Set.mem_iInter.mp (hY n) i

/-- The intersection of a sequence of rich families of closed separable subsets of `X` is a rich
family. -/
theorem IsRichFamily.iInter_nat {ℛ : ℕ → Set (Set X)} (hℛ : ∀ n, IsRichFamily (ℛ n)) :
    IsRichFamily (⋂ n, ℛ n) :=
  IsRichFamily.iInter hℛ

/-- The intersection of two rich families of closed separable subsets of `X` is a rich family. -/
theorem IsRichFamily.inter {ℛ₁ ℛ₂ : Set (Set X)} (h₁ : IsRichFamily ℛ₁) (h₂ : IsRichFamily ℛ₂) :
    IsRichFamily (ℛ₁ ∩ ℛ₂) := by
  rw [Set.inter_eq_iInter]
  exact IsRichFamily.iInter (Bool.rec h₂ h₁)

end Topological

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- In a pseudometric space, a subset is separable if and only if its subtype is a separable
topological space. -/
lemma isSeparable_iff_separableSpace {Y : Set X} : IsSeparable Y ↔ SeparableSpace Y :=
  ⟨IsSeparable.separableSpace, fun _ ↦ IsSeparable.of_subtype Y⟩

/-- In a pseudometric space, every member of a rich family is a separable space in the subspace
topology. -/
lemma IsRichFamily.separableSpace {ℛ : Set (Set X)} (h : IsRichFamily ℛ) {Y : Set X}
    (hY : Y ∈ ℛ) : SeparableSpace Y :=
  isSeparable_iff_separableSpace.mp (h.isSeparable hY)

end PseudoMetric

end TopologicalSpace

namespace Submodule

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `ℛ` of real linear subspaces of a real seminormed space `E` is a *rich subspace
family* if every member of `ℛ` is closed and separable, every separable linear subspace of `E` is
contained in some member of `ℛ`, and `ℛ` is closed under taking the topological closure of the
supremum of any monotone sequence in `ℛ`. -/
def IsRichSubspaceFamily (ℛ : Set (Submodule ℝ E)) : Prop :=
  (∀ W ∈ ℛ, IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)) ∧
  (∀ W₀ : Submodule ℝ E, TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W) ∧
  (∀ W : ℕ → Submodule ℝ E, Monotone W → (∀ n, W n ∈ ℛ) → (⨆ n, W n).topologicalClosure ∈ ℛ)

/-- Definitional equality characterizing `IsRichSubspaceFamily`. -/
lemma isRichSubspaceFamily_def (ℛ : Set (Submodule ℝ E)) :
    IsRichSubspaceFamily ℛ =
      ((∀ W ∈ ℛ, IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)) ∧
      (∀ W₀ : Submodule ℝ E, TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W) ∧
      (∀ W : ℕ → Submodule ℝ E, Monotone W → (∀ n, W n ∈ ℛ) →
        (⨆ n, W n).topologicalClosure ∈ ℛ)) :=
  Eq.refl _

/-- Characterization of `IsRichSubspaceFamily` as an equivalence. -/
@[simp, grind =]
lemma isRichSubspaceFamily_iff {ℛ : Set (Submodule ℝ E)} :
    IsRichSubspaceFamily ℛ ↔
      (∀ W ∈ ℛ, IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)) ∧
      (∀ W₀ : Submodule ℝ E, TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W) ∧
      (∀ W : ℕ → Submodule ℝ E, Monotone W → (∀ n, W n ∈ ℛ) →
        (⨆ n, W n).topologicalClosure ∈ ℛ) :=
  Iff.rfl

/-- Every member of a rich subspace family is closed in `E`. -/
lemma IsRichSubspaceFamily.isClosed {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ)
    {W : Submodule ℝ E} (hW : W ∈ ℛ) : IsClosed (W : Set E) :=
  (h.1 W hW).1

/-- Every member of a rich subspace family is a separable subset of `E`. -/
lemma IsRichSubspaceFamily.isSeparable {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ)
    {W : Submodule ℝ E} (hW : W ∈ ℛ) : TopologicalSpace.IsSeparable (W : Set E) :=
  (h.1 W hW).2

/-- Every member of a rich subspace family is a separable topological space in the subspace
topology. -/
lemma IsRichSubspaceFamily.separableSpace {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ)
    {W : Submodule ℝ E} (hW : W ∈ ℛ) : TopologicalSpace.SeparableSpace W :=
  TopologicalSpace.isSeparable_iff_separableSpace.mp (h.isSeparable hW)

/-- Cofinality of a rich subspace family: every separable subspace `W₀` of `E` is contained in some
member of `ℛ`. -/
lemma IsRichSubspaceFamily.exists_le {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ)
    {W₀ : Submodule ℝ E} (hW₀ : TopologicalSpace.IsSeparable (W₀ : Set E)) :
    ∃ W ∈ ℛ, W₀ ≤ W :=
  h.2.1 W₀ hW₀

/-- If every closed separable linear subspace of `E` is contained in some member of `ℛ`, then
every separable linear subspace of `E` is contained in some member of `ℛ`. -/
lemma IsRichSubspaceFamily.exists_le_of_isClosed {ℛ : Set (Submodule ℝ E)}
    (hcof : ∀ W₀ : Submodule ℝ E, IsClosed (W₀ : Set E) →
      TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W)
    {W₀ : Submodule ℝ E} (hW₀ : TopologicalSpace.IsSeparable (W₀ : Set E)) :
    ∃ W ∈ ℛ, W₀ ≤ W := by
  have hsep : TopologicalSpace.IsSeparable (W₀.topologicalClosure : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact hW₀.closure
  obtain ⟨W, hW, hle⟩ := hcof W₀.topologicalClosure W₀.isClosed_topologicalClosure hsep
  exact ⟨W, hW, W₀.le_topologicalClosure.trans hle⟩

/-- Constructor for `IsRichSubspaceFamily` requiring cofinality only on closed separable linear
subspaces. -/
lemma IsRichSubspaceFamily.of_isClosed {ℛ : Set (Submodule ℝ E)}
    (hmem : ∀ W ∈ ℛ, IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E))
    (hcof : ∀ W₀ : Submodule ℝ E, IsClosed (W₀ : Set E) →
      TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W)
    (hσ : ∀ W : ℕ → Submodule ℝ E, Monotone W → (∀ n, W n ∈ ℛ) →
      (⨆ n, W n).topologicalClosure ∈ ℛ) :
    IsRichSubspaceFamily ℛ :=
  ⟨hmem, fun _ hW₀ ↦ IsRichSubspaceFamily.exists_le_of_isClosed hcof hW₀, hσ⟩

/-- `σ`-closedness of a rich subspace family: the topological closure of the supremum of any
monotone sequence in `ℛ` belongs to `ℛ`. -/
lemma IsRichSubspaceFamily.topologicalClosure_iSup_mem {ℛ : Set (Submodule ℝ E)}
    (h : IsRichSubspaceFamily ℛ) {W : ℕ → Submodule ℝ E} (hmono : Monotone W)
    (hW : ∀ n, W n ∈ ℛ) : (⨆ n, W n).topologicalClosure ∈ ℛ :=
  h.2.2 W hmono hW

/-- Every rich subspace family is nonempty. -/
lemma IsRichSubspaceFamily.nonempty {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ) :
    ℛ.Nonempty := by
  have hbot : TopologicalSpace.IsSeparable ((⊥ : Submodule ℝ E) : Set E) := by
    rw [Submodule.bot_coe]
    exact (Set.finite_singleton (0 : E)).isSeparable
  obtain ⟨W, hW, _⟩ := h.exists_le hbot
  exact ⟨W, hW⟩

/-- Every rich subspace family spans the entire space `E`. -/
theorem IsRichSubspaceFamily.iSup_eq_top {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ) :
    ⨆ W ∈ ℛ, W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsep : TopologicalSpace.IsSeparable ((Submodule.span ℝ ({x} : Set E)) : Set E) :=
    (Set.finite_singleton x).isSeparable.span
  obtain ⟨W, hW, hle⟩ := h.exists_le hsep
  exact le_biSup id hW (hle (Submodule.subset_span (Set.mem_singleton x)))

/-- For a monotone sequence of subspaces `W`, the underlying set of the topological closure of
`⨆ n, W n` coincides with the closure of `⋃ n, (W n : Set E)`. -/
lemma coe_topologicalClosure_iSup_of_monotone {W : ℕ → Submodule ℝ E} (hW : Monotone W) :
    (((⨆ n, W n).topologicalClosure : Submodule ℝ E) : Set E) = closure (⋃ n, (W n : Set E)) := by
  rw [Submodule.topologicalClosure_coe, Submodule.coe_iSup_of_directed _ hW.directed_le]

/-- The family of all closed separable real linear subspaces of `E` is a rich subspace family. -/
theorem isRichSubspaceFamily_closedSeparable :
    IsRichSubspaceFamily
      {W : Submodule ℝ E | IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)} := by
  refine ⟨fun _ hW ↦ hW, fun W₀ hW₀ ↦ ⟨W₀.topologicalClosure, ⟨W₀.isClosed_topologicalClosure, ?_⟩,
    W₀.le_topologicalClosure⟩, fun W hmono hW ↦ ⟨(⨆ n, W n).isClosed_topologicalClosure, ?_⟩⟩
  · rw [Submodule.topologicalClosure_coe]
    exact hW₀.closure
  · rw [coe_topologicalClosure_iSup_of_monotone hmono]
    exact (TopologicalSpace.IsSeparable.iUnion fun n ↦ (hW n).2).closure

/-- The intersection of a nonempty countable collection of rich subspace families on `E` is again a
rich subspace family. -/
theorem IsRichSubspaceFamily.iInter {ι : Type*} [Countable ι] [Nonempty ι]
    {ℛ : ι → Set (Submodule ℝ E)} (hℛ : ∀ i, IsRichSubspaceFamily (ℛ i)) :
    IsRichSubspaceFamily (⋂ i, ℛ i) := by
  refine ⟨fun W hW ↦ ?_, fun W₀ hW₀ ↦ ?_, fun W hmono hW ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hℛ i₀).1 W (Set.mem_iInter.mp hW i₀)
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨W, hW_mono, hW₀_le, hW_mem⟩ :=
      exists_monotone_nat_mem_unpair (fun i _ ha ↦ (hℛ i).isSeparable ha)
        (fun i _ ha₀ ↦ (hℛ i).exists_le ha₀) e hW₀
    refine ⟨(⨆ n, W n).topologicalClosure, Set.mem_iInter.mpr fun i ↦ ?_,
      (hW₀_le.trans (le_iSup W 0)).trans (⨆ n, W n).le_topologicalClosure⟩
    obtain ⟨k, rfl⟩ := he i
    rw [iSup_eq_iSup_pair hW_mono k]
    refine (hℛ (e k)).topologicalClosure_iSup_mem
      (hW_mono.comp (StrictMono.monotone fun _ _ h ↦ Nat.pair_lt_pair_right k h)) fun m ↦ ?_
    simpa only [Nat.unpair_pair] using hW_mem (Nat.pair k m)
  · exact Set.mem_iInter.mpr fun i ↦
      (hℛ i).topologicalClosure_iSup_mem hmono fun n ↦ Set.mem_iInter.mp (hW n) i

/-- The intersection of a sequence of rich subspace families on `E` is a rich subspace family. -/
theorem IsRichSubspaceFamily.iInter_nat {ℛ : ℕ → Set (Submodule ℝ E)}
    (hℛ : ∀ n, IsRichSubspaceFamily (ℛ n)) : IsRichSubspaceFamily (⋂ n, ℛ n) :=
  IsRichSubspaceFamily.iInter hℛ

/-- The intersection of two rich subspace families on `E` is a rich subspace family. -/
theorem IsRichSubspaceFamily.inter {ℛ₁ ℛ₂ : Set (Submodule ℝ E)} (h₁ : IsRichSubspaceFamily ℛ₁)
    (h₂ : IsRichSubspaceFamily ℛ₂) : IsRichSubspaceFamily (ℛ₁ ∩ ℛ₂) := by
  rw [Set.inter_eq_iInter]
  exact IsRichSubspaceFamily.iInter (Bool.rec h₂ h₁)

/-- The set of all finite `ℚ`-linear combinations of elements of a subset `B` of a real seminormed
space `E`. -/
def qSpanSet (B : Set E) : Set E :=
  Set.range fun f : B →₀ ℚ ↦ f.sum fun x q ↦ (q : ℝ) • x.val

/-- Definitional equality for `qSpanSet`. -/
lemma qSpanSet_def (B : Set E) :
    qSpanSet B = Set.range fun f : B →₀ ℚ ↦ f.sum fun x q ↦ (q : ℝ) • x.val :=
  Eq.refl _

/-- If `B` is countable, then the set `qSpanSet B` of finite `ℚ`-linear combinations over `B` is
countable. -/
lemma qSpanSet_countable {B : Set E} (hB : B.Countable) : (qSpanSet B).Countable := by
  have : Countable B := hB.to_subtype
  exact Set.countable_range _

/-- `qSpanSet` is monotone with respect to inclusion of generating sets. -/
lemma qSpanSet_mono {B₁ B₂ : Set E} (h : B₁ ⊆ B₂) : qSpanSet B₁ ⊆ qSpanSet B₂ := by
  rintro _ ⟨f, rfl⟩
  refine ⟨f.mapDomain (Set.inclusion h), ?_⟩
  dsimp only
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]

/-- Every finite `ℚ`-linear combination of elements of `B` belongs to `Submodule.span ℝ B`. -/
lemma qSpanSet_subset_span (B : Set E) : qSpanSet B ⊆ (Submodule.span ℝ B : Set E) := by
  rintro _ ⟨f, rfl⟩
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.property)

/-- Every vector in the topological closure of `Submodule.span ℝ B` can be approximated arbitrarily
closely in seminorm by elements of `qSpanSet B`. -/
theorem exists_mem_qSpanSet_norm_sub_lt {B : Set E} {x : E}
    (hx : x ∈ (Submodule.span ℝ B).topologicalClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ qSpanSet B, ‖x - y‖ < ε := by
  classical
  obtain ⟨u, hu_span, hu_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [show Submodule.span ℝ B = Submodule.span ℝ (Set.range (Subtype.val : B → E)) by simp]
    at hu_span
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu_span
  let η : ℝ := (ε / 2) / ((c.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  choose q hq using fun i : B ↦ show ∃ q : ℚ, |((q : ℝ) - c i)| * ‖i.val‖ < η by
    by_cases hi : ‖i.val‖ = 0
    · exact ⟨0, by simp [hi, hη]⟩
    · have hpos : 0 < ‖i.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) (div_pos hη hpos))
      exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  let qf : B →₀ ℚ := Finsupp.onFinset c.support (fun i ↦ if i ∈ c.support then q i else 0)
    fun i hi ↦ by by_contra h; simp [h] at hi
  refine ⟨qf.sum fun i r ↦ (r : ℝ) • i.val, ⟨qf, rfl⟩, ?_⟩
  rw [← dist_eq_norm]
  refine (dist_triangle x (c.sum fun i r ↦ r • i.val) _).trans_lt ?_
  have hsub : (qf.sum fun i r ↦ (r : ℝ) • i.val) - (c.sum fun i r ↦ r • i.val) =
      ∑ i ∈ c.support, (((q i : ℝ) - c i) • i.val) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
      Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finsupp.onFinset_apply, hi, ↓reduceIte, sub_smul]
  have hdiff : dist (c.sum fun i r ↦ r • i.val) (qf.sum fun i r ↦ (r : ℝ) • i.val) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hsub]
    have h1 : ‖∑ i ∈ c.support, ((q i : ℝ) - c i) • i.val‖ ≤
        ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.val‖ :=
      (norm_sum_le c.support fun i ↦ ((q i : ℝ) - c i) • i.val).trans_eq
        (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.val‖ ≤ (c.support.card : ℝ) * η := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ c.support) ↦ (hq i).le
    have hlt : (c.support.card : ℝ) * η < ((c.support.card : ℝ) + 1) * η := by nlinarith
    exact (h1.trans h2).trans_lt (hlt.trans_eq (by dsimp [η]; field_simp))
  linarith

/-- The closure of `qSpanSet B` coincides with the underlying set of the topological closure of
`Submodule.span ℝ B`. -/
theorem closure_qSpanSet (B : Set E) :
    closure (qSpanSet B) = (((Submodule.span ℝ B).topologicalClosure : Submodule ℝ E) : Set E) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rw [Submodule.topologicalClosure_coe]
    exact closure_mono (qSpanSet_subset_span B)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := exists_mem_qSpanSet_norm_sub_lt hx hε
    exact ⟨y, hy, by rwa [dist_eq_norm]⟩

/-- If `B` is a countable subset of `E`, then the topological closure of `Submodule.span ℝ B` is a
separable subset of `E`. -/
theorem isSeparable_topologicalClosure_span {B : Set E} (hB : B.Countable) :
    TopologicalSpace.IsSeparable
      (((Submodule.span ℝ B).topologicalClosure : Submodule ℝ E) : Set E) := by
  rw [← closure_qSpanSet]
  exact (qSpanSet_countable hB).isSeparable.closure

end Seminormed

end Submodule

end
