module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Tactic.FinCases

/-!
# Matroid Basis Exchange Conjectures, Equitability, and Almost-Fair Representation

This module formalizes foundational definitions, open conjectures (`Prop` formulations under
standard Lean axioms), unconditional base cases, structural implications, and finite
uniform-matroid witnesses in matroid basis exchange and partitioning: Fekete–Szabó
`ℓ`-equitability, bounded multi-set equitability, equitability of base-orderable and strongly
base-orderable matroids, White's Basis Exchange Conjecture (1980), Gabow's Basis Ordering
Conjecture (1976), and the Aharoni–Berger–Kotlar–Ziv Almost-Fair Representation Conjecture (2017).

## Main declarations

- `Matroid.IsEquitableOn`, `Matroid.IsLEquitable`, `Matroid.IsEquitable`: equitability of
  complementary base partitions.
- `Matroid.HasBoundedMultiEquitability`, `Matroid.BoundedEquitabilityConjecture`,
  `Matroid.hasBoundedMultiEquitability_zero`: bounded discrepancy across `k` disjoint bases and
  `ℓ` disjoint sets.
- `Matroid.IsBaseOrderable.exists_isEquitableOn`, `Matroid.IsBaseOrderable.isEquitable`,
  `Matroid.IsStronglyBaseOrderable.isEquitable`, `Matroid.unifOn_isBaseOrderable`: base
  orderability implies equitability.
- `Matroid.IsSymmetricExchangeStep`, `Matroid.IsCompatibleBasisFamily`,
  `Matroid.WhiteBasisConjectureFor`, `Matroid.WhiteBasisConjecture`,
  `Matroid.whiteBasisConjectureFor_zero`, `Matroid.whiteBasisConjectureFor_one`,
  `Matroid.WhiteBasisConjectureFor.isEquitable`: White's basis exchange conjecture and
  consequences.
- `Matroid.IsCyclicBasisSequence`, `Matroid.GabowBasisConjectureOn`,
  `Matroid.GabowBasisConjecture`, `Matroid.gabowBasisConjectureOn_of_rank_le_one`,
  `Matroid.GabowBasisConjectureOn.isEquitable`: Gabow's cyclic basis ordering conjecture.
- `Matroid.IsAlmostFairRep`, `Matroid.AlmostFairRepConjectureFor`,
  `Matroid.AlmostFairRepConjecture`, `Matroid.almostFairRepConjectureFor_one`,
  `Matroid.IsLEquitable.exists_common_indep_dual_almostFairRep`: almost-fair representation in
  two-matroid intersections.

## References

* Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh, *Matroids are Equitable*,
  arXiv:2507.12100 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace Matroid

/-! ### 1. Fekete–Szabó Equitability -/

section Equitability

variable {α : Type*} {M : Matroid α} {S B₁ B₂ : Set α} {k ℓ : ℕ}

/-- A pair of sets `(B₁, B₂)` is *equitable on* `S` with respect to `M` if both `(B₁ ∩ S).ncard`
and `(B₂ ∩ S).ncard` lie between `⌊|S ∩ M.E| / 2⌋` and `⌈|S ∩ M.E| / 2⌉`. -/
def IsEquitableOn (M : Matroid α) (S B₁ B₂ : Set α) : Prop :=
  (S ∩ M.E).ncard / 2 ≤ (B₁ ∩ S).ncard ∧
    (B₁ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 ∧
    (S ∩ M.E).ncard / 2 ≤ (B₂ ∩ S).ncard ∧
    (B₂ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2

/-- Unfolded definition of `Matroid.IsEquitableOn`. -/
lemma isEquitableOn_def (M : Matroid α) (S B₁ B₂ : Set α) :
    M.IsEquitableOn S B₁ B₂ =
      ((S ∩ M.E).ncard / 2 ≤ (B₁ ∩ S).ncard ∧
        (B₁ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 ∧
        (S ∩ M.E).ncard / 2 ≤ (B₂ ∩ S).ncard ∧
        (B₂ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2) := by rfl

/-- Logical characterization of `Matroid.IsEquitableOn`. -/
@[simp, grind =]
lemma isEquitableOn_iff :
    M.IsEquitableOn S B₁ B₂ ↔
      (S ∩ M.E).ncard / 2 ≤ (B₁ ∩ S).ncard ∧
        (B₁ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 ∧
        (S ∩ M.E).ncard / 2 ≤ (B₂ ∩ S).ncard ∧
        (B₂ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 := Iff.rfl

/-- `Matroid.IsEquitableOn` is symmetric in the two bases `B₁` and `B₂`. -/
lemma IsEquitableOn.symm (h : M.IsEquitableOn S B₁ B₂) : M.IsEquitableOn S B₂ B₁ :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- Every pair `(B₁, B₂)` is trivially equitable on the empty set `∅`. -/
lemma isEquitableOn_empty (M : Matroid α) (B₁ B₂ : Set α) : M.IsEquitableOn ∅ B₁ B₂ := by
  simp [isEquitableOn_iff]

/-- Replacing `S` by `S ∩ M.E` preserves `IsEquitableOn` whenever `B₁, B₂ ⊆ M.E`. -/
lemma isEquitableOn_inter_ground (hB₁ : B₁ ⊆ M.E) (hB₂ : B₂ ⊆ M.E) :
    M.IsEquitableOn (S ∩ M.E) B₁ B₂ ↔ M.IsEquitableOn S B₁ B₂ := by
  have h1 : B₁ ∩ (S ∩ M.E) = B₁ ∩ S := by
    rw [inter_comm S M.E, ← inter_assoc, inter_eq_left.mpr hB₁]
  have h2 : B₂ ∩ (S ∩ M.E) = B₂ ∩ S := by
    rw [inter_comm S M.E, ← inter_assoc, inter_eq_left.mpr hB₂]
  simp only [isEquitableOn_iff, inter_assoc, inter_self, h1, h2]

private lemma ncard_inter_add_ncard_inter_eq_of_partition {S A₁ A₂ E : Set α}
    (hfin : (S ∩ E).Finite) (hdisj : Disjoint A₁ A₂) (hun : A₁ ∪ A₂ = E) :
    (A₁ ∩ S).ncard + (A₂ ∩ S).ncard = (S ∩ E).ncard := by
  have hfin₁ : (A₁ ∩ S).Finite := hfin.subset fun x ⟨hx₁, hxS⟩ ↦ ⟨hxS, hun ▸ Or.inl hx₁⟩
  have hfin₂ : (A₂ ∩ S).Finite := hfin.subset fun x ⟨hx₂, hxS⟩ ↦ ⟨hxS, hun ▸ Or.inr hx₂⟩
  rw [← ncard_union_eq (hdisj.mono inter_subset_left inter_subset_left) hfin₁ hfin₂,
    ← union_inter_distrib_right, hun, inter_comm]

/-- For a disjoint partition `B₁ ∪ B₂ = M.E` and finite `S ∩ M.E`, equitability bounds on `B₁`
alone imply `M.IsEquitableOn S B₁ B₂`. -/
lemma isEquitableOn_of_partition (hfin : (S ∩ M.E).Finite) (hdisj : Disjoint B₁ B₂)
    (hun : B₁ ∪ B₂ = M.E) (hlo : (S ∩ M.E).ncard / 2 ≤ (B₁ ∩ S).ncard)
    (hhi : (B₁ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2) :
    M.IsEquitableOn S B₁ B₂ := by
  have hsum := ncard_inter_add_ncard_inter_eq_of_partition hfin hdisj hun
  exact ⟨hlo, hhi, by omega, by omega⟩

/-- For a disjoint partition `B₁ ∪ B₂ = M.E` and finite `S ∩ M.E`, `M.IsEquitableOn S B₁ B₂`
holds if and only if `(B₁ ∩ S).ncard` and `(B₂ ∩ S).ncard` differ by at most `1`. -/
lemma isEquitableOn_iff_diff_le_one (hfin : (S ∩ M.E).Finite) (hdisj : Disjoint B₁ B₂)
    (hun : B₁ ∪ B₂ = M.E) :
    M.IsEquitableOn S B₁ B₂ ↔
      (B₁ ∩ S).ncard ≤ (B₂ ∩ S).ncard + 1 ∧ (B₂ ∩ S).ncard ≤ (B₁ ∩ S).ncard + 1 := by
  have hsum := ncard_inter_add_ncard_inter_eq_of_partition hfin hdisj hun
  rw [isEquitableOn_iff]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨by omega, by omega, by omega, by omega⟩⟩

/-- Every disjoint base partition `B₁ ∪ B₂ = M.E` of a finite matroid is equitable on `M.E`. -/
lemma isEquitableOn_ground_of_isBase_partition [M.Finite] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) :
    M.IsEquitableOn M.E B₁ B₂ := by
  have hsum := ncard_inter_add_ncard_inter_eq_of_partition
    (inter_self M.E ▸ M.ground_finite) hdisj hun
  rw [inter_self] at hsum
  rw [isEquitableOn_iff, inter_self, inter_eq_self_of_subset_left hB₁.subset_ground,
    inter_eq_self_of_subset_left hB₂.subset_ground, hB₁.ncard_eq_rank, hB₂.ncard_eq_rank] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- A matroid `M` is *`ℓ`-equitable* (Fekete–Szabó, 2011) if `M.E` can be partitioned into two
disjoint bases and every `ℓ`-tuple of pairwise disjoint sets admits a disjoint base partition
`(B₁, B₂)` of `M.E` that is equitable on each part. -/
def IsLEquitable (M : Matroid α) (ℓ : ℕ) : Prop :=
  (∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) ∧
    ∀ S : Fin ℓ → Set α, Pairwise (Disjoint on S) →
      ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
        ∀ i, M.IsEquitableOn (S i) B₁ B₂

/-- Unfolded definition of `Matroid.IsLEquitable`. -/
lemma isLEquitable_def (M : Matroid α) (ℓ : ℕ) :
    M.IsLEquitable ℓ =
      ((∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) ∧
        ∀ S : Fin ℓ → Set α, Pairwise (Disjoint on S) →
          ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
            ∀ i, M.IsEquitableOn (S i) B₁ B₂) := by rfl

/-- Logical characterization of `Matroid.IsLEquitable`. -/
@[simp, grind =]
lemma isLEquitable_iff :
    M.IsLEquitable ℓ ↔
      (∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) ∧
        ∀ S : Fin ℓ → Set α, Pairwise (Disjoint on S) →
          ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
            ∀ i, (S i ∩ M.E).ncard / 2 ≤ (B₁ ∩ S i).ncard ∧
              (B₁ ∩ S i).ncard ≤ ((S i ∩ M.E).ncard + 1) / 2 ∧
              (S i ∩ M.E).ncard / 2 ≤ (B₂ ∩ S i).ncard ∧
              (B₂ ∩ S i).ncard ≤ ((S i ∩ M.E).ncard + 1) / 2 := by
  rw [isLEquitable_def]; simp only [isEquitableOn_iff]

/-- Any `ℓ`-equitable matroid admits a partition of its ground set into two disjoint bases. -/
lemma IsLEquitable.exists_isBase_partition (h : M.IsLEquitable ℓ) :
    ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E := h.1

/-- `IsLEquitable` is antitone in `ℓ`: if `k ≤ ℓ` and `M` is `ℓ`-equitable, then `M` is
`k`-equitable. -/
lemma IsLEquitable.mono (hkℓ : k ≤ ℓ) (h : M.IsLEquitable ℓ) : M.IsLEquitable k := by
  refine ⟨h.1, fun S hS ↦ ?_⟩
  let S' : Fin ℓ → Set α := fun i ↦ if hi : i.val < k then S ⟨i.val, hi⟩ else ∅
  have hS' : Pairwise (Disjoint on S') := fun i j hij ↦ by
    dsimp [S', Function.onFun]
    split_ifs with hi hj hj <;> try first | exact disjoint_bot_right | exact disjoint_bot_left
    exact @hS ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))
  obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, heq⟩ := h.2 S' hS'
  exact ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, fun i ↦ by
    simpa [show S' (Fin.castLE hkℓ i) = S i by simp [S', i.isLt]] using heq (Fin.castLE hkℓ i)⟩

/-- `IsLEquitable` for `ℓ = 0` is equivalent to the existence of two disjoint bases partitioning
`M.E`. -/
lemma isLEquitable_zero_iff :
    M.IsLEquitable 0 ↔ ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ let ⟨B₁, B₂, hB₁, hB₂, hd, hu⟩ := h
    ⟨B₁, B₂, hB₁, hB₂, hd, hu, fun i ↦ i.elim0⟩⟩⟩

/-- If `M` is `ℓ`-equitable and `S : Fin ℓ → Set α` has pairwise disjoint intersections with
`M.E`, then `M` admits a disjoint base partition equitable on every `S i`. -/
lemma IsLEquitable.exists_isEquitableOn_of_pairwise_disjoint_inter_ground
    (h : M.IsLEquitable ℓ) (S : Fin ℓ → Set α)
    (hS : Pairwise (Disjoint on fun i ↦ S i ∩ M.E)) :
    ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
      ∀ i, M.IsEquitableOn (S i) B₁ B₂ := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, heq⟩ := h.2 (fun i ↦ S i ∩ M.E) hS
  exact ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, fun i ↦
    (isEquitableOn_inter_ground hB₁.subset_ground hB₂.subset_ground).mp (heq i)⟩

/-- A matroid `M` is *equitable* if it is `1`-equitable, i.e. for every set `S : Set α` there
exist disjoint bases `B₁, B₂` partitioning `M.E` that are equitable on `S`. -/
def IsEquitable (M : Matroid α) : Prop := M.IsLEquitable 1

/-- Unfolded definition of `Matroid.IsEquitable`. -/
lemma isEquitable_def (M : Matroid α) : M.IsEquitable = M.IsLEquitable 1 := by rfl

/-- Logical characterization of `Matroid.IsEquitable`. -/
@[simp, grind =]
lemma isEquitable_iff :
    M.IsEquitable ↔
      ∀ S : Set α, ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
        (S ∩ M.E).ncard / 2 ≤ (B₁ ∩ S).ncard ∧ (B₁ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 ∧
          (S ∩ M.E).ncard / 2 ≤ (B₂ ∩ S).ncard ∧ (B₂ ∩ S).ncard ≤ ((S ∩ M.E).ncard + 1) / 2 := by
  rw [isEquitable_def, isLEquitable_def]; constructor
  · intro ⟨_, h⟩ S
    obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, heq⟩ :=
      h (fun _ : Fin 1 ↦ S) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    exact ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, isEquitableOn_iff.mp (heq 0)⟩
  · intro h; obtain ⟨B₁₀, B₂₀, hB₁₀, hB₂₀, hdisj₀, hun₀, _⟩ := h ∅
    refine ⟨⟨B₁₀, B₂₀, hB₁₀, hB₂₀, hdisj₀, hun₀⟩, fun S _ ↦ ?_⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, heq⟩ := h (S 0)
    exact ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, fun i ↦ by rw [Fin.eq_zero i]; exact heq⟩

/-- Equivalence between `M.IsEquitable` and `IsEquitableOn` quantification over `S : Set α`. -/
lemma isEquitable_iff_exists_isEquitableOn :
    M.IsEquitable ↔
      ∀ S : Set α, ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
        M.IsEquitableOn S B₁ B₂ := by
  simp [isEquitable_iff, isEquitableOn_iff]

/-- Every `ℓ`-equitable matroid with `1 ≤ ℓ` is equitable. -/
lemma IsLEquitable.isEquitable (hℓ : 1 ≤ ℓ) (h : M.IsLEquitable ℓ) : M.IsEquitable := h.mono hℓ

/-- Any equitable matroid admits a partition of its ground set into two disjoint bases. -/
lemma IsEquitable.exists_isBase_partition (h : M.IsEquitable) :
    ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E := h.1

/-- Any matroid on an empty ground set is `ℓ`-equitable for every `ℓ : ℕ`. -/
lemma isLEquitable_of_ground_empty (hE : M.E = ∅) (ℓ : ℕ) : M.IsLEquitable ℓ := by
  have hb : M.IsBase ∅ := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBE : B = ∅ := subset_empty_iff.mp (hE ▸ hB.subset_ground)
    rwa [hBE] at hB
  refine ⟨⟨∅, ∅, hb, hb, disjoint_bot_left, by simp [hE]⟩, fun S _ ↦
    ⟨∅, ∅, hb, hb, disjoint_bot_left, by simp [hE], fun i ↦ by simp [isEquitableOn_iff, hE]⟩⟩

/-- Any matroid on an empty ground set is equitable. -/
lemma isEquitable_of_ground_empty (hE : M.E = ∅) : M.IsEquitable :=
  isLEquitable_of_ground_empty hE 1

end Equitability

/-! ### 1b. Bounded Multi-Set Equitability Conjecture -/

section BoundedMultiEquitability

universe u

variable {α : Type*}

/-- A matroid `M` satisfies `(k, ℓ, b)`-*bounded multi-set equitability* if whenever `M.E` can be
partitioned into `k` pairwise disjoint bases, every `ℓ`-tuple `S : Fin ℓ → Set α` of pairwise
disjoint subsets of `M.E` admits a partition `B : Fin k → Set α` of `M.E` into `k` pairwise
disjoint bases such that `|(B i ∩ S j).ncard - (S j).ncard / k| ≤ b` in `ℝ` for all `i, j`. -/
def HasBoundedMultiEquitability (M : Matroid α) (k ℓ b : ℕ) : Prop :=
  (∃ B₀ : Fin k → Set α, (∀ i, M.IsBase (B₀ i)) ∧ Pairwise (Disjoint on B₀) ∧
    ⋃ i, B₀ i = M.E) →
    ∀ S : Fin ℓ → Set α, (∀ j, S j ⊆ M.E) → Pairwise (Disjoint on S) →
      ∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧
        ⋃ i, B i = M.E ∧ ∀ (i : Fin k) (j : Fin ℓ),
          |((B i ∩ S j).ncard : ℝ) - ((S j).ncard : ℝ) / (k : ℝ)| ≤ (b : ℝ)

/-- Unfolded definition of `Matroid.HasBoundedMultiEquitability`. -/
lemma hasBoundedMultiEquitability_def (M : Matroid α) (k ℓ b : ℕ) :
    M.HasBoundedMultiEquitability k ℓ b =
      ((∃ B₀ : Fin k → Set α, (∀ i, M.IsBase (B₀ i)) ∧ Pairwise (Disjoint on B₀) ∧
        ⋃ i, B₀ i = M.E) →
        ∀ S : Fin ℓ → Set α, (∀ j, S j ⊆ M.E) → Pairwise (Disjoint on S) →
          ∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧
            ⋃ i, B i = M.E ∧ ∀ (i : Fin k) (j : Fin ℓ),
              |((B i ∩ S j).ncard : ℝ) - ((S j).ncard : ℝ) / (k : ℝ)| ≤ (b : ℝ)) := by rfl

/-- Logical characterization of `Matroid.HasBoundedMultiEquitability`. -/
@[simp, grind =]
lemma hasBoundedMultiEquitability_iff {M : Matroid α} {k ℓ b : ℕ} :
    M.HasBoundedMultiEquitability k ℓ b ↔
      ((∃ B₀ : Fin k → Set α, (∀ i, M.IsBase (B₀ i)) ∧ Pairwise (Disjoint on B₀) ∧
        ⋃ i, B₀ i = M.E) →
        ∀ S : Fin ℓ → Set α, (∀ j, S j ⊆ M.E) → Pairwise (Disjoint on S) →
          ∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧
            ⋃ i, B i = M.E ∧ ∀ (i : Fin k) (j : Fin ℓ),
              |((B i ∩ S j).ncard : ℝ) - ((S j).ncard : ℝ) / (k : ℝ)| ≤ (b : ℝ)) := Iff.rfl

/-- **Bounded Multi-Set Equitability Conjecture** in universe `u` (stated as a `Prop` under
standard Lean axioms): there exists a function `f : ℕ → ℕ` depending only on `ℓ` such that every
finite matroid `M` whose ground set partitions into `k > 0` disjoint bases satisfies
`M.HasBoundedMultiEquitability k ℓ (f ℓ)`. -/
def BoundedEquitabilityConjecture : Prop :=
  ∃ f : ℕ → ℕ, ∀ {α : Type u} (M : Matroid α) [M.Finite] (k ℓ : ℕ), 0 < k →
    M.HasBoundedMultiEquitability k ℓ (f ℓ)

/-- Unfolded definition of `Matroid.BoundedEquitabilityConjecture`. -/
lemma boundedEquitabilityConjecture_def :
    BoundedEquitabilityConjecture.{u} =
      (∃ f : ℕ → ℕ, ∀ {α : Type u} (M : Matroid α) [M.Finite] (k ℓ : ℕ), 0 < k →
        M.HasBoundedMultiEquitability k ℓ (f ℓ)) := by rfl

/-- Logical characterization of `Matroid.BoundedEquitabilityConjecture`. -/
@[simp, grind =]
lemma boundedEquitabilityConjecture_iff :
    BoundedEquitabilityConjecture.{u} ↔
      ∃ f : ℕ → ℕ, ∀ {α : Type u} (M : Matroid α) [M.Finite] (k ℓ : ℕ), 0 < k →
        M.HasBoundedMultiEquitability k ℓ (f ℓ) := Iff.rfl

/-- `HasBoundedMultiEquitability` holds unconditionally at `ℓ = 0` for every bound `b : ℕ`. -/
theorem hasBoundedMultiEquitability_zero (M : Matroid α) (k b : ℕ) :
    M.HasBoundedMultiEquitability k 0 b := by
  rintro ⟨B₀, hB₀, hd₀, hu₀⟩ _ _ _
  exact ⟨B₀, hB₀, hd₀, hu₀, fun _ j ↦ j.elim0⟩

end BoundedMultiEquitability

/-! ### 2. Base Orderability and Equitability -/

section BaseOrderability

variable {α : Type*} {M : Matroid α} {B₁ B₂ : Set α}

private lemma weak_exchange_step_towards_equitable [M.Finite]
    (hW : M.IsBaseOrderable) (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) (S : Set α)
    (hlt : (B₂ ∩ S).ncard < (B₁ ∩ S).ncard) :
    ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
      (B₁' ∩ S).ncard + 1 = (B₁ ∩ S).ncard ∧ (B₂ ∩ S).ncard + 1 = (B₂' ∩ S).ncard := by
  obtain ⟨f, hf⟩ := (isBaseOrderable_iff_equiv M).mp hW hB₁ hB₂
  have hex : ∃ e : B₁, e.val ∈ S ∧ (f e).val ∉ S := by
    by_contra hnot; push Not at hnot
    have hfin₁ : Finite B₁ := hB₁.finite.to_subtype
    have hfin₂ : Finite B₂ := hB₂.finite.to_subtype
    have hsub : f '' {e : B₁ | e.val ∈ S} ⊆ {y : B₂ | y.val ∈ S} :=
      fun _ ⟨e, he, hy⟩ ↦ hy ▸ hnot e he
    have hcard : ∀ B : Set α, ({e : B | e.val ∈ S}).ncard = (B ∩ S).ncard := fun B ↦ by
      rw [← show Subtype.val '' {e : B | e.val ∈ S} = B ∩ S by ext x; simp [and_comm],
        ncard_image_of_injective _ Subtype.val_injective]
    have hle := ncard_le_ncard hsub (toFinite _)
    rw [ncard_image_of_injective _ f.injective, hcard B₁, hcard B₂] at hle; omega
  obtain ⟨e, heS, hfeS⟩ := hex
  let B₁' : Set α := insert (f e).val (B₁ \ {e.val})
  let B₂' : Set α := insert e.val (B₂ \ {(f e).val})
  have hdisj' : Disjoint B₁' B₂' := disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases mem_insert_iff.mp hx₁ with rfl | ⟨hx₁B, hx₁ne⟩ <;>
      rcases mem_insert_iff.mp hx₂ with hxeq | ⟨hx₂B, hx₂ne⟩
    · exact disjoint_left.mp hdisj e.property (hxeq ▸ (f e).property)
    · exact hx₂ne rfl
    · exact hx₁ne hxeq
    · exact disjoint_left.mp hdisj hx₁B hx₂B
  have hun' : B₁' ∪ B₂' = M.E := by
    rw [← hun]; ext x; simp only [B₁', B₂', mem_union, mem_insert_iff, mem_sdiff,
      mem_singleton_iff]
    refine ⟨by rintro ((rfl | ⟨hx, _⟩) | (rfl | ⟨hx, _⟩)) <;>
      first
      | exact Or.inl hx | exact Or.inr hx | exact Or.inl e.property
      | exact Or.inr (f e).property, ?_⟩
    rintro (hx | hx)
    · exact (em (x = e.val)).elim (Or.inr ∘ Or.inl) fun h ↦ Or.inl (Or.inr ⟨hx, h⟩)
    · exact (em (x = (f e).val)).elim (Or.inl ∘ Or.inl) fun h ↦ Or.inr (Or.inr ⟨hx, h⟩)
  have h1 : B₁' ∩ S = (B₁ ∩ S) \ {e.val} := by
    ext x; simp only [B₁', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun h ↦ (hfeS (h ▸ hxS)).elim) fun ⟨hxB, hne⟩ ↦
      ⟨⟨hxB, hxS⟩, hne⟩, fun ⟨⟨hxB, hxS⟩, hne⟩ ↦ ⟨Or.inr ⟨hxB, hne⟩, hxS⟩⟩
  have h2 : B₂' ∩ S = insert e.val (B₂ ∩ S) := by
    ext x; simp only [B₂', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim Or.inl fun ⟨hxB, _⟩ ↦ Or.inr ⟨hxB, hxS⟩,
      fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ heS⟩) fun ⟨hxB, hxS⟩ ↦
        ⟨Or.inr ⟨hxB, fun hxeq ↦ hfeS (hxeq ▸ hxS)⟩, hxS⟩⟩
  have he_not_B₂ : e.val ∉ B₂ ∩ S := fun hmem ↦ disjoint_left.mp hdisj e.property hmem.1
  refine ⟨B₁', B₂', (hf e).1, (hf e).2, hdisj', hun', ?_, ?_⟩
  · rw [h1]; exact ncard_sdiff_singleton_add_one ⟨e.property, heS⟩ (hB₁.finite.inter_of_left S)
  · rw [h2, ncard_insert_of_notMem he_not_B₂ (hB₂.finite.inter_of_left S)]

private lemma exists_isEquitableOn_of_weak_gap [M.Finite]
    (hW : M.IsBaseOrderable) (S : Set α) :
    ∀ n : ℕ, ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ → Disjoint B₁ B₂ → B₁ ∪ B₂ = M.E →
      ((B₁ ∩ S).ncard - (B₂ ∩ S).ncard) + ((B₂ ∩ S).ncard - (B₁ ∩ S).ncard) = n →
      ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
        M.IsEquitableOn S B₁' B₂' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B₁ B₂ hB₁ hB₂ hdisj hun hgap
    by_cases hle : n ≤ 1
    · refine ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, ?_⟩
      rw [isEquitableOn_iff_diff_le_one (M.ground_finite.inter_of_right S) hdisj hun]; omega
    · rcases lt_trichotomy (B₂ ∩ S).ncard (B₁ ∩ S).ncard with hlt | _ | hlt
      · obtain ⟨B₁', B₂', hB₁', hB₂', hdisj', hun', hc1, hc2⟩ :=
          weak_exchange_step_towards_equitable hW hB₁ hB₂ hdisj hun S hlt
        exact ih _ (by omega) B₁' B₂' hB₁' hB₂' hdisj' hun' rfl
      · exfalso; omega
      · obtain ⟨B₂', B₁', hB₂', hB₁', hdisj', hun', hc2, hc1⟩ :=
          weak_exchange_step_towards_equitable hW hB₂ hB₁ hdisj.symm
            (union_comm B₁ B₂ ▸ hun) S hlt
        exact ih _ (by omega) B₁' B₂' hB₁' hB₂' hdisj'.symm (union_comm B₂' B₁' ▸ hun') rfl

/-- Given a disjoint base partition of `M.E` in a finite base-orderable matroid, every set
`S : Set α` admits a disjoint base partition equitable on `S`. -/
theorem IsBaseOrderable.exists_isEquitableOn [M.Finite]
    (hW : M.IsBaseOrderable) (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) (S : Set α) :
    ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
      M.IsEquitableOn S B₁' B₂' :=
  exists_isEquitableOn_of_weak_gap hW S _ B₁ B₂ hB₁ hB₂ hdisj hun rfl

/-- Every finite base-orderable matroid whose ground set partitions into two disjoint bases is
equitable. -/
theorem IsBaseOrderable.isEquitable [M.Finite]
    (hW : M.IsBaseOrderable)
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    M.IsEquitable := by
  rw [isEquitable_iff_exists_isEquitableOn]
  exact fun S ↦ let ⟨B₁, B₂, hB₁, hB₂, hd, hu⟩ := hpart; hW.exists_isEquitableOn hB₁ hB₂ hd hu S

/-- Given a disjoint base partition of `M.E` in a finite strongly base-orderable matroid, every
set `S : Set α` admits a disjoint base partition equitable on `S`. -/
theorem IsStronglyBaseOrderable.exists_isEquitableOn [M.Finite]
    (hS : M.IsStronglyBaseOrderable) (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) (S : Set α) :
    ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
      M.IsEquitableOn S B₁' B₂' :=
  hS.isBaseOrderable.exists_isEquitableOn hB₁ hB₂ hdisj hun S

/-- Every finite strongly base-orderable matroid whose ground set partitions into two disjoint
bases is equitable. -/
theorem IsStronglyBaseOrderable.isEquitable [M.Finite]
    (hS : M.IsStronglyBaseOrderable)
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    M.IsEquitable :=
  hS.isBaseOrderable.isEquitable hpart

/-- Every uniform matroid `unifOn E k` is base-orderable. -/
theorem unifOn_isBaseOrderable (E : Set α) (k : ℕ) :
    (unifOn E k).IsBaseOrderable :=
  (unifOn_isStronglyBaseOrderable E k).isBaseOrderable

/-- Every canonical uniform matroid `unif k n` is base-orderable. -/
theorem unif_isBaseOrderable (k n : ℕ) : (unif k n).IsBaseOrderable :=
  (unif_isStronglyBaseOrderable k n).isBaseOrderable

end BaseOrderability

/-! ### 3. White's Basis Exchange Conjecture (1980) -/

section WhiteConjecture

universe u

variable {α : Type*} {M : Matroid α} {k : ℕ} {X Y Z : Fin k → Set α}

/-- A single *symmetric basis exchange step* between two `k`-tuples of bases `X` and `Y` of `M`:
both `X` and `Y` are families of bases, and there exist distinct indices `i ≠ j` and elements
`x ∈ X i \ X j`, `y ∈ X j \ X i` such that `Y i = insert y (X i \ {x})`,
`Y j = insert x (X j \ {y})`, and `Y m = X m` for all `m ∉ {i, j}`. -/
def IsSymmetricExchangeStep (M : Matroid α) (k : ℕ) (X Y : Fin k → Set α) : Prop :=
  (∀ m, M.IsBase (X m)) ∧ (∀ m, M.IsBase (Y m)) ∧
    ∃ i j : Fin k, i ≠ j ∧ ∃ x ∈ X i \ X j, ∃ y ∈ X j \ X i,
      Y i = insert y (X i \ {x}) ∧ Y j = insert x (X j \ {y}) ∧
      ∀ m, m ≠ i → m ≠ j → Y m = X m

/-- Unfolded definition of `Matroid.IsSymmetricExchangeStep`. -/
lemma isSymmetricExchangeStep_def (M : Matroid α) (k : ℕ) (X Y : Fin k → Set α) :
    M.IsSymmetricExchangeStep k X Y =
      ((∀ m, M.IsBase (X m)) ∧ (∀ m, M.IsBase (Y m)) ∧
        ∃ i j : Fin k, i ≠ j ∧ ∃ x ∈ X i \ X j, ∃ y ∈ X j \ X i,
          Y i = insert y (X i \ {x}) ∧ Y j = insert x (X j \ {y}) ∧
          ∀ m, m ≠ i → m ≠ j → Y m = X m) := by rfl

/-- Logical characterization of `Matroid.IsSymmetricExchangeStep`. -/
@[simp, grind =]
lemma isSymmetricExchangeStep_iff :
    M.IsSymmetricExchangeStep k X Y ↔
      (∀ m, M.IsBase (X m)) ∧ (∀ m, M.IsBase (Y m)) ∧
        ∃ i j : Fin k, i ≠ j ∧ ∃ x ∈ X i \ X j, ∃ y ∈ X j \ X i,
          Y i = insert y (X i \ {x}) ∧ Y j = insert x (X j \ {y}) ∧
          ∀ m, m ≠ i → m ≠ j → Y m = X m := Iff.rfl

/-- Every tuple component of the source family in `IsSymmetricExchangeStep` is a base. -/
lemma IsSymmetricExchangeStep.isBase_left (h : M.IsSymmetricExchangeStep k X Y) (m : Fin k) :
    M.IsBase (X m) := h.1 m

/-- Every tuple component of the target family in `IsSymmetricExchangeStep` is a base. -/
lemma IsSymmetricExchangeStep.isBase_right (h : M.IsSymmetricExchangeStep k X Y) (m : Fin k) :
    M.IsBase (Y m) := h.2.1 m

/-- Symmetric basis exchange steps are reversible: `IsSymmetricExchangeStep M k X Y` implies
`IsSymmetricExchangeStep M k Y X`. -/
lemma IsSymmetricExchangeStep.symm (h : M.IsSymmetricExchangeStep k X Y) :
    M.IsSymmetricExchangeStep k Y X := by
  obtain ⟨hX, hY, i, j, hij, x, hx, y, hy, hYi, hYj, hother⟩ := h
  have hxy : x ≠ y := fun heq ↦ hx.2 (heq ▸ hy.1)
  have hyYi : y ∈ Y i \ Y j := by
    refine ⟨hYi ▸ mem_insert y _, fun h ↦ ?_⟩
    rw [hYj] at h
    exact (mem_insert_iff.mp h).elim (fun heq ↦ hxy heq.symm) fun h' ↦ h'.2 rfl
  have hxYj : x ∈ Y j \ Y i := by
    refine ⟨hYj ▸ mem_insert x _, fun h ↦ ?_⟩
    rw [hYi] at h
    exact (mem_insert_iff.mp h).elim hxy fun h' ↦ h'.2 rfl
  have hXi : X i = insert x (Y i \ {y}) := by
    rw [hYi]; ext z; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hz ↦ (em (z = x)).elim Or.inl fun hzx ↦
        Or.inr ⟨Or.inr ⟨hz, hzx⟩, fun hzy ↦ hy.2 (hzy ▸ hz)⟩,
      by rintro (rfl | ⟨rfl | ⟨hz, _⟩, hne⟩) <;> [exact hx.1; exact (hne rfl).elim; exact hz]⟩
  have hXj : X j = insert y (Y j \ {x}) := by
    rw [hYj]; ext z; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hz ↦ (em (z = y)).elim Or.inl fun hzy ↦
        Or.inr ⟨Or.inr ⟨hz, hzy⟩, fun hzx ↦ hx.2 (hzx ▸ hz)⟩,
      by rintro (rfl | ⟨rfl | ⟨hz, _⟩, hne⟩) <;> [exact hy.1; exact (hne rfl).elim; exact hz]⟩
  exact ⟨hY, hX, i, j, hij, y, hyYi, x, hxYj, hXi, hXj, fun m hmi hmj ↦ (hother m hmi hmj).symm⟩

/-- Two `k`-tuples of sets `X, Y : Fin k → Set α` form a *compatible basis family* for `M` if
every `X i` and `Y i` is a base of `M` and every element `e : α` appears in the same number of
`X i`'s as `Y i`'s. -/
def IsCompatibleBasisFamily (M : Matroid α) (k : ℕ) (X Y : Fin k → Set α) : Prop :=
  (∀ i, M.IsBase (X i)) ∧ (∀ i, M.IsBase (Y i)) ∧
    ∀ e : α, ({i : Fin k | e ∈ X i}).ncard = ({i : Fin k | e ∈ Y i}).ncard

/-- Unfolded definition of `Matroid.IsCompatibleBasisFamily`. -/
lemma isCompatibleBasisFamily_def (M : Matroid α) (k : ℕ) (X Y : Fin k → Set α) :
    M.IsCompatibleBasisFamily k X Y =
      ((∀ i, M.IsBase (X i)) ∧ (∀ i, M.IsBase (Y i)) ∧
        ∀ e : α, ({i : Fin k | e ∈ X i}).ncard = ({i : Fin k | e ∈ Y i}).ncard) := by rfl

/-- Logical characterization of `Matroid.IsCompatibleBasisFamily`. -/
@[simp, grind =]
lemma isCompatibleBasisFamily_iff :
    M.IsCompatibleBasisFamily k X Y ↔
      (∀ i, M.IsBase (X i)) ∧ (∀ i, M.IsBase (Y i)) ∧
        ∀ e : α, ({i : Fin k | e ∈ X i}).ncard = ({i : Fin k | e ∈ Y i}).ncard :=
  Iff.rfl

/-- Reflexivity of `Matroid.IsCompatibleBasisFamily` on any family of bases. -/
lemma IsCompatibleBasisFamily.refl (hX : ∀ i, M.IsBase (X i)) :
    M.IsCompatibleBasisFamily k X X :=
  ⟨hX, hX, fun _ ↦ rfl⟩

/-- Symmetry of `Matroid.IsCompatibleBasisFamily`. -/
lemma IsCompatibleBasisFamily.symm (h : M.IsCompatibleBasisFamily k X Y) :
    M.IsCompatibleBasisFamily k Y X :=
  ⟨h.2.1, h.1, fun e ↦ (h.2.2 e).symm⟩

/-- Transitivity of `Matroid.IsCompatibleBasisFamily`. -/
lemma IsCompatibleBasisFamily.trans (h₁ : M.IsCompatibleBasisFamily k X Y)
    (h₂ : M.IsCompatibleBasisFamily k Y Z) : M.IsCompatibleBasisFamily k X Z :=
  ⟨h₁.1, h₂.2.1, fun e ↦ (h₁.2.2 e).trans (h₂.2.2 e)⟩

/-- Any permutation of a `k`-tuple of bases is compatible with the original tuple. -/
lemma IsCompatibleBasisFamily.perm (hX : ∀ i, M.IsBase (X i)) (σ : Equiv.Perm (Fin k)) :
    M.IsCompatibleBasisFamily k X (X ∘ σ) := by
  refine ⟨hX, fun i ↦ hX (σ i), fun e ↦ ?_⟩
  have himg : σ '' {i : Fin k | e ∈ X (σ i)} = {j : Fin k | e ∈ X j} := by
    ext j; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩⟩
  rw [← himg, ncard_image_of_injective _ σ.injective]; rfl

private lemma ncard_setOf_mem_step {i j : Fin k} (hij : i ≠ j) {X Y : Fin k → Set α}
    {x y : α} (hx : x ∈ X i \ X j) (hy : y ∈ X j \ X i)
    (hYi : Y i = insert y (X i \ {x})) (hYj : Y j = insert x (X j \ {y}))
    (hother : ∀ m, m ≠ i → m ≠ j → Y m = X m) (e : α) :
    ({m : Fin k | e ∈ X m}).ncard = ({m : Fin k | e ∈ Y m}).ncard := by
  classical
  have hxy : x ≠ y := fun heq ↦ hx.2 (heq ▸ hy.1)
  let σ : Equiv.Perm (Fin k) := if e = x ∨ e = y then Equiv.swap i j else Equiv.refl _
  have hbij : ∀ m, e ∈ X m ↔ e ∈ Y (σ m) := fun m ↦ by
    dsimp [σ]
    split_ifs with hxy_e
    · rcases hxy_e with rfl | rfl <;> by_cases hmi : m = i
      · subst hmi; simp [Equiv.swap_apply_left, hx.1, hYj]
      · by_cases hmj : m = j
        · subst hmj; simp [Equiv.swap_apply_right, hx.2, hYi, hxy]
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, hother m hmi hmj]
      · subst hmi; simp [Equiv.swap_apply_left, hy.2, hYj, Ne.symm hxy]
      · by_cases hmj : m = j
        · subst hmj; simp [Equiv.swap_apply_right, hy.1, hYi]
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, hother m hmi hmj]
    · push Not at hxy_e; by_cases hmi : m = i
      · subst hmi; simp [hYi, hxy_e.1, hxy_e.2]
      · by_cases hmj : m = j
        · subst hmj; simp [hYj, hxy_e.1, hxy_e.2]
        · simp [hother m hmi hmj]
  have himg : σ '' {m : Fin k | e ∈ X m} = {m : Fin k | e ∈ Y m} := by
    ext m; simp only [mem_image, mem_ofPred_eq]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact (hbij a).mp ha,
      fun hm ↦ ⟨σ.symm m, (hbij (σ.symm m)).mpr (by simpa using hm), by simp⟩⟩
  rw [← himg, ncard_image_of_injective _ σ.injective]

/-- Every symmetric exchange step produces a compatible basis family. -/
theorem IsSymmetricExchangeStep.isCompatibleBasisFamily
    (h : M.IsSymmetricExchangeStep k X Y) : M.IsCompatibleBasisFamily k X Y := by
  obtain ⟨hX, hY, i, j, hij, x, hx, y, hy, hYi, hYj, hother⟩ := h
  exact ⟨hX, hY, ncard_setOf_mem_step hij hx hy hYi hYj hother⟩

/-- Any family reachable from a basis family `X` by symmetric exchange steps is compatible with
`X`. -/
theorem isCompatibleBasisFamily_of_reflTransGen (hX : ∀ i, M.IsBase (X i))
    (h : Relation.ReflTransGen (M.IsSymmetricExchangeStep k) X Y) :
    M.IsCompatibleBasisFamily k X Y := by
  induction h with
  | refl => exact IsCompatibleBasisFamily.refl hX
  | tail _ hstep ih => exact ih.trans hstep.isCompatibleBasisFamily

/-- **White's Basis Exchange Conjecture** (1980) for a matroid `M` and order `k`: any two
compatible `k`-tuples of bases of `M` are connected by a finite sequence of symmetric basis
exchange steps. -/
def WhiteBasisConjectureFor (M : Matroid α) (k : ℕ) : Prop :=
  ∀ X Y : Fin k → Set α, M.IsCompatibleBasisFamily k X Y →
    Relation.ReflTransGen (M.IsSymmetricExchangeStep k) X Y

/-- Unfolded definition of `Matroid.WhiteBasisConjectureFor`. -/
lemma whiteBasisConjectureFor_def (M : Matroid α) (k : ℕ) :
    M.WhiteBasisConjectureFor k =
      (∀ X Y : Fin k → Set α, M.IsCompatibleBasisFamily k X Y →
        Relation.ReflTransGen (M.IsSymmetricExchangeStep k) X Y) := by rfl

/-- Logical characterization of `Matroid.WhiteBasisConjectureFor`. -/
@[simp, grind =]
lemma whiteBasisConjectureFor_iff :
    M.WhiteBasisConjectureFor k ↔
      ∀ X Y : Fin k → Set α, M.IsCompatibleBasisFamily k X Y →
        Relation.ReflTransGen (M.IsSymmetricExchangeStep k) X Y :=
  Iff.rfl

/-- **Global White Basis Exchange Conjecture** (1980) in universe `u` (for all finite matroids
`M` and all `k : ℕ`, stated as a `Prop` under standard Lean axioms). -/
def WhiteBasisConjecture : Prop :=
  ∀ {α : Type u} (M : Matroid α) [M.Finite] (k : ℕ), M.WhiteBasisConjectureFor k

/-- Unfolded definition of `Matroid.WhiteBasisConjecture`. -/
lemma whiteBasisConjecture_def :
    WhiteBasisConjecture.{u} =
      (∀ {α : Type u} (M : Matroid α) [M.Finite] (k : ℕ), M.WhiteBasisConjectureFor k) := by rfl

/-- Logical characterization of `Matroid.WhiteBasisConjecture`. -/
@[simp, grind =]
lemma whiteBasisConjecture_iff :
    WhiteBasisConjecture.{u} ↔
      ∀ {α : Type u} (M : Matroid α) [M.Finite] (k : ℕ), M.WhiteBasisConjectureFor k :=
  Iff.rfl

/-- White's basis exchange conjecture holds unconditionally for `k = 0`. -/
theorem whiteBasisConjectureFor_zero (M : Matroid α) : M.WhiteBasisConjectureFor 0 :=
  fun X Y _ ↦ by rw [Subsingleton.elim X Y]

/-- White's basis exchange conjecture holds unconditionally for `k = 1`. -/
theorem whiteBasisConjectureFor_one (M : Matroid α) : M.WhiteBasisConjectureFor 1 := by
  intro X Y hcompat
  have h0 : X 0 = Y 0 := by
    ext e
    have hmem : ∀ (Z : Fin 1 → Set α), e ∈ Z 0 ↔ ({i : Fin 1 | e ∈ Z i}).ncard = 1 := fun Z ↦ by
      refine ⟨fun he ↦ ?_, fun hc ↦ ?_⟩
      · have hun : {i : Fin 1 | e ∈ Z i} = Set.univ := by
          ext i; simp only [mem_ofPred_eq, mem_univ, iff_true]; rwa [Fin.eq_zero i]
        rw [hun, ncard_univ, Nat.card_fin]
      · obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero (by rw [hc]; exact one_ne_zero)
        rwa [Fin.eq_zero i] at hi
    rw [hmem X, hmem Y, hcompat.2.2 e]
  rw [show X = Y from funext fun i ↦ by rw [Fin.eq_zero i, h0]]

private lemma reflTransGen_exists_eq_of_step_le_one {β : Type*} {R : β → β → Prop}
    (f : β → ℕ) (hstep : ∀ a b, R a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {x y : β} (hxy : Relation.ReflTransGen R x y) {m : ℕ}
    (hm : (f x ≤ m ∧ m ≤ f y) ∨ (f y ≤ m ∧ m ≤ f x)) :
    ∃ z, Relation.ReflTransGen R x z ∧ Relation.ReflTransGen R z y ∧ f z = m := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, by omega⟩
  | @head a b hab hby ih =>
    by_cases hfa : f a = m
    · exact ⟨a, Relation.ReflTransGen.refl, Relation.ReflTransGen.head hab hby, hfa⟩
    · have hst := hstep a b hab
      obtain ⟨z, hbz, hzy, hfz⟩ := ih (by omega)
      exact ⟨z, Relation.ReflTransGen.head hab hbz, hzy, hfz⟩

/-- Under `WhiteBasisConjectureFor M 2` for a finite matroid `M` admitting a disjoint base
partition of `M.E`, every subset `S : Set α` admits an equitable disjoint base partition. -/
theorem WhiteBasisConjectureFor.exists_isEquitableOn [M.Finite]
    (hW : M.WhiteBasisConjectureFor 2) {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) (S : Set α) :
    ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
      M.IsEquitableOn S B₁' B₂' := by
  let X : Fin 2 → Set α := ![B₁, B₂]
  let Y : Fin 2 → Set α := ![B₂, B₁]
  have hXbase : ∀ i : Fin 2, M.IsBase (X i) := fun i ↦ by fin_cases i <;> assumption
  have hcompat : M.IsCompatibleBasisFamily 2 X Y := by
    rw [show Y = X ∘ Equiv.swap (0 : Fin 2) 1 by ext i e; fin_cases i <;> simp [X, Y]]
    exact IsCompatibleBasisFamily.perm hXbase _
  let f : (Fin 2 → Set α) → ℕ := fun Z ↦ (Z 0 ∩ S).ncard
  have hstep : ∀ A B, M.IsSymmetricExchangeStep 2 A B → f B ≤ f A + 1 ∧ f A ≤ f B + 1 := by
    intro A B ⟨hA, hB, i, j, hij, _, _, _, _, hBi, hBj, _⟩
    have hswap : ∀ {U V : Set α} {u v : α}, M.IsBase U → M.IsBase V →
        V = insert v (U \ {u}) → (V ∩ S).ncard ≤ (U ∩ S).ncard + 1 ∧
          (U ∩ S).ncard ≤ (V ∩ S).ncard + 1 := fun {U V u v} hU hV hVeq ↦ by
      have h1 : V ∩ S ⊆ insert v (U ∩ S) := fun z ⟨hz, hzS⟩ ↦ by
        rw [hVeq] at hz
        rcases mem_insert_iff.mp hz with rfl | ⟨hzU, _⟩
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨hzU, hzS⟩
      have h2 : U ∩ S ⊆ insert u (V ∩ S) := fun z ⟨hzU, hzS⟩ ↦
        (em (z = u)).elim (fun h ↦ h ▸ mem_insert _ _) fun h ↦
          mem_insert_of_mem _ ⟨hVeq ▸ mem_insert_of_mem _ ⟨hzU, h⟩, hzS⟩
      exact ⟨(ncard_le_ncard h1 (hU.finite.inter_of_left S |>.insert v)).trans
          (ncard_insert_le _ _),
        (ncard_le_ncard h2 (hV.finite.inter_of_left S |>.insert u)).trans (ncard_insert_le _ _)⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hswap (hA 0) (hB 0) hBi
    · exact hswap (hA 0) (hB 0) hBj
    · exact absurd rfl hij
  have hsum := ncard_inter_add_ncard_inter_eq_of_partition
    (M.ground_finite.inter_of_right S) hdisj hun
  let m : ℕ := (S ∩ M.E).ncard / 2
  have hm : (f X ≤ m ∧ m ≤ f Y) ∨ (f Y ≤ m ∧ m ≤ f X) := by dsimp [f, X, Y, m]; omega
  obtain ⟨Z, hXZ, _, hfZ⟩ := reflTransGen_exists_eq_of_step_le_one f hstep (hW X Y hcompat) hm
  have hcompXZ := isCompatibleBasisFamily_of_reflTransGen hXbase hXZ
  have hZdisj : Disjoint (Z 0) (Z 1) := disjoint_left.mpr fun e he0 he1 ↦ by
    have hZcard : 2 ≤ ({i : Fin 2 | e ∈ Z i}).ncard := (ncard_pair (by decide)).symm.trans_le
      (ncard_le_ncard (fun i (hi : i ∈ ({0, 1} : Set (Fin 2))) ↦ by
        rcases hi with rfl | rfl <;> assumption) (toFinite _))
    have hXcard : ({i : Fin 2 | e ∈ X i}).ncard ≤ 1 := by
      by_cases heB₁ : e ∈ B₁
      · rw [show {i : Fin 2 | e ∈ X i} = {0} by
          ext i; fin_cases i <;> simp [X, heB₁, disjoint_left.mp hdisj heB₁], ncard_singleton]
      · exact (ncard_le_ncard (fun i hi ↦ by
          fin_cases i <;> [exact absurd hi heB₁; exact mem_singleton 1]) (toFinite _)).trans_eq
            (ncard_singleton 1)
    have hceq := hcompXZ.2.2 e; omega
  have hZun : Z 0 ∪ Z 1 = M.E := by
    refine Subset.antisymm
      (union_subset (hcompXZ.2.1 0).subset_ground (hcompXZ.2.1 1).subset_ground) fun e heE ↦ ?_
    have hXpos : 1 ≤ ({i : Fin 2 | e ∈ X i}).ncard := by
      rcases hun ▸ heE with he | he
      · exact Nat.succ_le_of_lt ((ncard_pos (toFinite _)).mpr ⟨0, he⟩)
      · exact Nat.succ_le_of_lt ((ncard_pos (toFinite _)).mpr ⟨1, he⟩)
    obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero (by rw [← hcompXZ.2.2 e]; omega)
    fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]
  refine ⟨Z 0, Z 1, hcompXZ.2.1 0, hcompXZ.2.1 1, hZdisj, hZun,
    isEquitableOn_of_partition (M.ground_finite.inter_of_right S) hZdisj hZun
      (le_of_eq hfZ.symm) ?_⟩
  dsimp [f, m] at hfZ; rw [hfZ]; exact Nat.div_le_div_right (Nat.le_succ _)

/-- White's basis exchange conjecture at `k = 2` implies equitability for any finite matroid
admitting a partition of `M.E` into two disjoint bases. -/
theorem WhiteBasisConjectureFor.isEquitable [M.Finite]
    (hW : M.WhiteBasisConjectureFor 2)
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    M.IsEquitable := by
  rw [isEquitable_iff_exists_isEquitableOn]
  exact fun S ↦ let ⟨B₁, B₂, hB₁, hB₂, hd, hu⟩ := hpart; hW.exists_isEquitableOn hB₁ hB₂ hd hu S

end WhiteConjecture

/-! ### 4. Gabow's Basis Ordering Conjecture (1976) -/

section GabowConjecture

universe u

variable {α : Type*} {M : Matroid α} {r : ℕ} {seq : Fin (2 * r) → α}

/-- A sequence `seq : Fin (2 * r) → α` is a *cyclic basis sequence* of rank `r` for `M` if every
cyclically contiguous window of `r` elements forms a base of `M` (and `M.IsBase ∅` when
`r = 0`). -/
def IsCyclicBasisSequence (M : Matroid α) (r : ℕ) (seq : Fin (2 * r) → α) : Prop :=
  (∀ i : Fin (2 * r),
    M.IsBase (Set.range fun j : Fin r ↦
      seq ⟨(i.val + j.val) % (2 * r), Nat.mod_lt _ (by have := i.isLt; omega)⟩)) ∧
  (r = 0 → M.IsBase ∅)

/-- Unfolded definition of `Matroid.IsCyclicBasisSequence`. -/
lemma isCyclicBasisSequence_def (M : Matroid α) (r : ℕ) (seq : Fin (2 * r) → α) :
    M.IsCyclicBasisSequence r seq =
      ((∀ i : Fin (2 * r),
        M.IsBase (Set.range fun j : Fin r ↦
          seq ⟨(i.val + j.val) % (2 * r), Nat.mod_lt _ (by have := i.isLt; omega)⟩)) ∧
      (r = 0 → M.IsBase ∅)) := by rfl

/-- Logical characterization of `Matroid.IsCyclicBasisSequence`. -/
@[simp, grind =]
lemma isCyclicBasisSequence_iff :
    M.IsCyclicBasisSequence r seq ↔
      (∀ i : Fin (2 * r),
        M.IsBase (Set.range fun j : Fin r ↦
          seq ⟨(i.val + j.val) % (2 * r), Nat.mod_lt _ (by have := i.isLt; omega)⟩)) ∧
      (r = 0 → M.IsBase ∅) := Iff.rfl

/-- **Gabow's Basis Ordering Conjecture** (1976; Oxley Conjecture 15.9.11) on a matroid `M`:
whenever `M` has finite extended rank `r : ℕ`, any two bases `B₁, B₂` of `M` can be ordered into
a cyclic basis sequence `seq : Fin (2 * r) → α` whose first `r` entries enumerate `B₁` and whose
last `r` entries enumerate `B₂`. -/
def GabowBasisConjectureOn (M : Matroid α) : Prop :=
  ∀ r : ℕ, M.eRank = (r : ℕ∞) → ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
    ∃ seq : Fin (2 * r) → α, M.IsCyclicBasisSequence r seq ∧
      (Set.range fun j : Fin r ↦ seq ⟨j.val, by omega⟩) = B₁ ∧
      (Set.range fun j : Fin r ↦ seq ⟨r + j.val, by omega⟩) = B₂

/-- Unfolded definition of `Matroid.GabowBasisConjectureOn`. -/
lemma gabowBasisConjectureOn_def (M : Matroid α) :
    M.GabowBasisConjectureOn =
      (∀ r : ℕ, M.eRank = (r : ℕ∞) → ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
        ∃ seq : Fin (2 * r) → α, M.IsCyclicBasisSequence r seq ∧
          (Set.range fun j : Fin r ↦ seq ⟨j.val, by omega⟩) = B₁ ∧
          (Set.range fun j : Fin r ↦ seq ⟨r + j.val, by omega⟩) = B₂) := by rfl

/-- Logical characterization of `Matroid.GabowBasisConjectureOn`. -/
@[simp, grind =]
lemma gabowBasisConjectureOn_iff :
    M.GabowBasisConjectureOn ↔
      ∀ r : ℕ, M.eRank = (r : ℕ∞) → ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
        ∃ seq : Fin (2 * r) → α, M.IsCyclicBasisSequence r seq ∧
          (Set.range fun j : Fin r ↦ seq ⟨j.val, by omega⟩) = B₁ ∧
          (Set.range fun j : Fin r ↦ seq ⟨r + j.val, by omega⟩) = B₂ := Iff.rfl

/-- **Global Gabow Basis Ordering Conjecture** (1976) in universe `u` (quantified over all finite
matroids `M`, stated as a `Prop` under standard Lean axioms). -/
def GabowBasisConjecture : Prop :=
  ∀ {α : Type u} (M : Matroid α) [M.Finite], M.GabowBasisConjectureOn

/-- Unfolded definition of `Matroid.GabowBasisConjecture`. -/
lemma gabowBasisConjecture_def :
    GabowBasisConjecture.{u} =
      (∀ {α : Type u} (M : Matroid α) [M.Finite], M.GabowBasisConjectureOn) := by rfl

/-- Logical characterization of `Matroid.GabowBasisConjecture`. -/
@[simp, grind =]
lemma gabowBasisConjecture_iff :
    GabowBasisConjecture.{u} ↔
      ∀ {α : Type u} (M : Matroid α) [M.Finite], M.GabowBasisConjectureOn := Iff.rfl

/-- Gabow's basis ordering conjecture holds unconditionally for matroids with `M.eRank ≤ 1`. -/
theorem gabowBasisConjectureOn_of_eRank_le_one (M : Matroid α) (hr : M.eRank ≤ 1) :
    M.GabowBasisConjectureOn := by
  intro r hr_eq B₁ B₂ hB₁ hB₂
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.cast_le.mp (hr_eq ▸ hr)) with rfl | rfl
  · have h1 : B₁ = ∅ := encard_eq_zero.mp (by rw [hB₁.encard_eq_eRank, hr_eq, Nat.cast_zero])
    have h2 : B₂ = ∅ := encard_eq_zero.mp (by rw [hB₂.encard_eq_eRank, hr_eq, Nat.cast_zero])
    subst h1 h2
    refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun _ ↦ hB₁⟩, ?_, ?_⟩ <;> ext x <;> simp
  · obtain ⟨x, hx⟩ := encard_eq_one.mp (by rw [hB₁.encard_eq_eRank, hr_eq]; rfl : B₁.encard = 1)
    obtain ⟨y, hy⟩ := encard_eq_one.mp (by rw [hB₂.encard_eq_eRank, hr_eq]; rfl : B₂.encard = 1)
    subst hx hy
    let seq : Fin 2 → α := ![x, y]
    have h0 : (Set.range fun j : Fin 1 ↦ seq ⟨j.val, by omega⟩) = {x} := by
      ext z; simp [seq, eq_comm]
    have h1 : (Set.range fun j : Fin 1 ↦ seq ⟨1 + j.val, by omega⟩) = {y} := by
      ext z; simp [seq, eq_comm]
    refine ⟨seq, ⟨fun i ↦ ?_, fun h ↦ by omega⟩, h0, h1⟩
    fin_cases i
    · simpa [seq, h0] using hB₁
    · simpa [seq, h1] using hB₂

/-- Gabow's basis ordering conjecture holds unconditionally for every finite-rank matroid of rank
at most `1`. -/
theorem gabowBasisConjectureOn_of_rank_le_one [M.RankFinite] (hr : M.rank ≤ 1) :
    M.GabowBasisConjectureOn :=
  gabowBasisConjectureOn_of_eRank_le_one M (M.cast_rank_eq ▸ Nat.cast_le.mpr hr)

private lemma injective_fin_of_range_eq_base {r : ℕ} {B : Set α} (hB : B.Finite)
    (hcard : B.ncard = r) {f : Fin r → α} (hrng : Set.range f = B) : Injective f := by
  let f' : Fin r → B := fun j ↦ ⟨f j, hrng ▸ mem_range_self j⟩
  have hsurj : Surjective f' := fun ⟨y, hy⟩ ↦ by
    obtain ⟨j, hj⟩ := hrng ▸ hy; exact ⟨j, Subtype.ext hj⟩
  have hft : Fintype B := hB.fintype
  have hc : Fintype.card (Fin r) = Fintype.card B := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  exact fun a b hab ↦ ((Fintype.bijective_iff_surjective_and_card f').mpr ⟨hsurj, hc⟩).injective
    (Subtype.ext hab)

private lemma nat_ivt_of_step_le_one (g : ℕ → ℕ)
    (hstep : ∀ i, g (i + 1) ≤ g i + 1 ∧ g i ≤ g (i + 1) + 1) :
    ∀ k m : ℕ, (g 0 ≤ m ∧ m ≤ g k) ∨ (g k ≤ m ∧ m ≤ g 0) → ∃ i ≤ k, g i = m := by
  intro k; induction k with
  | zero => intro m hm; exact ⟨0, le_rfl, by omega⟩
  | succ k ih =>
    intro m hm; by_cases heq : g (k + 1) = m
    · exact ⟨k + 1, le_rfl, heq⟩
    · have hst := hstep k; obtain ⟨i, hik, hgi⟩ := ih m (by omega)
      exact ⟨i, hik.trans (Nat.le_succ k), hgi⟩

/-- Under `GabowBasisConjectureOn M` for a finite matroid `M` admitting a disjoint base partition
of `M.E`, every subset `S : Set α` admits an equitable disjoint base partition. -/
theorem GabowBasisConjectureOn.exists_isEquitableOn [M.Finite]
    (hG : M.GabowBasisConjectureOn) {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = M.E) (S : Set α) :
    ∃ B₁' B₂', M.IsBase B₁' ∧ M.IsBase B₂' ∧ Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = M.E ∧
      M.IsEquitableOn S B₁' B₂' := by
  by_cases hr0 : M.rank = 0
  · have h1 : B₁ = ∅ := (ncard_eq_zero hB₁.finite).mp (hB₁.ncard_eq_rank ▸ hr0)
    have h2 : B₂ = ∅ := (ncard_eq_zero hB₂.finite).mp (hB₂.ncard_eq_rank ▸ hr0)
    exact ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, by
      simp [isEquitableOn_iff, show M.E = ∅ by rw [← hun, h1, h2, union_empty], h1, h2]⟩
  · have hr_pos : 0 < M.rank := Nat.pos_of_ne_zero hr0
    let r := M.rank
    obtain ⟨seq, hcyc, hfirst, hsecond⟩ := hG r M.cast_rank_eq.symm B₁ B₂ hB₁ hB₂
    have hinj₁ : Injective (fun j : Fin r ↦ seq ⟨j.val, by omega⟩) :=
      injective_fin_of_range_eq_base hB₁.finite hB₁.ncard_eq_rank hfirst
    have hinj₂ : Injective (fun j : Fin r ↦ seq ⟨r + j.val, by omega⟩) :=
      injective_fin_of_range_eq_base hB₂.finite hB₂.ncard_eq_rank hsecond
    have hmem₁ : ∀ a : Fin (2 * r), a.val < r → seq a ∈ B₁ := fun a ha ↦ by
      rw [← hfirst]; exact ⟨⟨a.val, ha⟩, rfl⟩
    have hmem₂ : ∀ a : Fin (2 * r), r ≤ a.val → seq a ∈ B₂ := fun a ha ↦ by
      rw [← hsecond]; exact ⟨⟨a.val - r, by omega⟩, congr_arg seq (Fin.ext (by dsimp; omega))⟩
    have hseq_inj : Injective seq := fun a b hab ↦ by
      by_cases ha : a.val < r <;> by_cases hb : b.val < r
      · exact Fin.ext (Fin.mk.inj (@hinj₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab))
      · exact (disjoint_left.mp hdisj (hmem₁ a ha) (hab ▸ hmem₂ b (by omega))).elim
      · exact (disjoint_left.mp hdisj (hmem₁ b hb) (hab.symm ▸ hmem₂ a (by omega))).elim
      · have ha_eq : (⟨r + (a.val - r), by omega⟩ : Fin (2 * r)) = a := Fin.ext (by dsimp; omega)
        have hb_eq : (⟨r + (b.val - r), by omega⟩ : Fin (2 * r)) = b := Fin.ext (by dsimp; omega)
        have h := Fin.mk.inj (@hinj₂ ⟨a.val - r, by omega⟩ ⟨b.val - r, by omega⟩
          (by simpa [ha_eq, hb_eq] using hab))
        exact Fin.ext (by omega)
    have hseq_range : Set.range seq = M.E := by
      rw [← hun]; ext x; simp only [mem_range, mem_union]; constructor
      · rintro ⟨a, rfl⟩
        exact (lt_or_ge a.val r).elim (fun h ↦ Or.inl (hmem₁ a h)) (fun h ↦ Or.inr (hmem₂ a h))
      · rintro (hx | hx)
        · obtain ⟨j, hj⟩ := hfirst ▸ hx; exact ⟨⟨j.val, by omega⟩, hj⟩
        · obtain ⟨j, hj⟩ := hsecond ▸ hx; exact ⟨⟨r + j.val, by omega⟩, hj⟩
    let W : ℕ → Set α := fun i ↦
      Set.range fun j : Fin r ↦ seq ⟨(i + j.val) % (2 * r), Nat.mod_lt _ (by omega)⟩
    have hW_base : ∀ i, M.IsBase (W i) := fun i ↦ by
      have hmod : W i = Set.range fun j : Fin r ↦
          seq ⟨((i % (2 * r)) + j.val) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
        ext x; simp only [W, mem_range, Nat.mod_add_mod]
      rw [hmod]; exact hcyc.1 ⟨i % (2 * r), Nat.mod_lt _ (by omega)⟩
    have hW_disj : ∀ i, Disjoint (W i) (W (i + r)) := fun i ↦ by
      rw [disjoint_left]; rintro x ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
      have hidx := congr_arg Fin.val (hseq_inj hj₂); dsimp only at hidx
      have hcancel := congr_arg (fun t ↦ (t + (2 * r - i % (2 * r))) % (2 * r)) hidx.symm
      have hdiv := Nat.div_add_mod i (2 * r)
      have hi_lt : i % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
      have h1 : ((i + j₁.val) % (2 * r) + (2 * r - i % (2 * r))) % (2 * r) = j₁.val := by
        rw [Nat.mod_add_mod, show i + j₁.val + (2 * r - i % (2 * r)) =
          2 * r * (i / (2 * r)) + (2 * r + j₁.val) by omega,
          Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j₁.val < 2 * r)]
      have h2 : ((i + r + j₂.val) % (2 * r) + (2 * r - i % (2 * r))) % (2 * r) = r + j₂.val := by
        rw [Nat.mod_add_mod, show i + r + j₂.val + (2 * r - i % (2 * r)) =
          2 * r * (i / (2 * r)) + (2 * r + (r + j₂.val)) by omega,
          Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r + j₂.val < 2 * r)]
      rw [h1, h2] at hcancel; omega
    have hW_un : ∀ i, W i ∪ W (i + r) = M.E := fun i ↦ by
      refine Subset.antisymm
        (union_subset (hW_base i).subset_ground (hW_base (i + r)).subset_ground) fun x hxE ↦ ?_
      obtain ⟨k, rfl⟩ := hseq_range ▸ hxE
      let d := (k.val + 2 * r - i % (2 * r)) % (2 * r)
      have hi_lt : i % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
      have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
      have hkd : (i + d) % (2 * r) = k.val := by
        dsimp [d]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
          show i % (2 * r) + (k.val + 2 * r - i % (2 * r)) = 2 * r + k.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
      by_cases hdr : d < r
      · exact Or.inl ⟨⟨d, hdr⟩, congr_arg seq (Fin.ext hkd)⟩
      · exact Or.inr ⟨⟨d - r, by omega⟩, congr_arg seq (Fin.ext (by
          dsimp; rw [show i + r + (d - r) = i + d by omega, hkd]))⟩
    have hW_step : ∀ i, (W (i + 1) ∩ S).ncard ≤ (W i ∩ S).ncard + 1 ∧
        (W i ∩ S).ncard ≤ (W (i + 1) ∩ S).ncard + 1 := fun i ↦ by
      have hsub1 : W (i + 1) ∩ S ⊆
          insert (seq ⟨(i + r) % (2 * r), Nat.mod_lt _ (by omega)⟩) (W i ∩ S) := by
        rintro x ⟨⟨j, rfl⟩, hxS⟩
        by_cases hj : j.val + 1 < r
        · exact mem_insert_of_mem _ ⟨⟨⟨j.val + 1, hj⟩,
            congr_arg seq (Fin.ext (congr_arg (· % (2 * r)) (by dsimp; omega)))⟩, hxS⟩
        · exact mem_insert_iff.mpr (Or.inl (congr_arg seq
            (Fin.ext (congr_arg (· % (2 * r)) (by omega)))))
      have hsub2 : W i ∩ S ⊆
          insert (seq ⟨i % (2 * r), Nat.mod_lt _ (by omega)⟩) (W (i + 1) ∩ S) := by
        rintro x ⟨⟨j, rfl⟩, hxS⟩
        by_cases hj : j.val = 0
        · exact mem_insert_iff.mpr (Or.inl (congr_arg seq (Fin.ext (by simp [hj]))))
        · exact mem_insert_of_mem _ ⟨⟨⟨j.val - 1, by omega⟩,
            congr_arg seq (Fin.ext (congr_arg (· % (2 * r)) (by dsimp; omega)))⟩, hxS⟩
      exact ⟨(ncard_le_ncard hsub1 ((hW_base i).finite.inter_of_left S |>.insert _)).trans
        (ncard_insert_le _ _),
        (ncard_le_ncard hsub2 ((hW_base (i + 1)).finite.inter_of_left S |>.insert _)).trans
          (ncard_insert_le _ _)⟩
    have hsum := ncard_inter_add_ncard_inter_eq_of_partition
      (M.ground_finite.inter_of_right S) (hW_disj 0) (hW_un 0)
    let m : ℕ := (S ∩ M.E).ncard / 2
    have hm : ((W 0 ∩ S).ncard ≤ m ∧ m ≤ (W r ∩ S).ncard) ∨
        ((W r ∩ S).ncard ≤ m ∧ m ≤ (W 0 ∩ S).ncard) := by dsimp [m]; rw [zero_add] at hsum; omega
    obtain ⟨i₀, _, hi₀⟩ := nat_ivt_of_step_le_one (fun i ↦ (W i ∩ S).ncard) hW_step r m hm
    refine ⟨W i₀, W (i₀ + r), hW_base i₀, hW_base (i₀ + r), hW_disj i₀, hW_un i₀,
      isEquitableOn_of_partition (M.ground_finite.inter_of_right S) (hW_disj i₀)
        (hW_un i₀) (le_of_eq hi₀.symm) ?_⟩
    rw [hi₀]; exact Nat.div_le_div_right (Nat.le_succ _)

/-- Gabow's basis ordering conjecture implies equitability for any finite matroid admitting a
partition of `M.E` into two disjoint bases. -/
theorem GabowBasisConjectureOn.isEquitable [M.Finite]
    (hG : M.GabowBasisConjectureOn)
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    M.IsEquitable := by
  rw [isEquitable_iff_exists_isEquitableOn]
  exact fun S ↦ let ⟨B₁, B₂, hB₁, hB₂, hd, hu⟩ := hpart; hG.exists_isEquitableOn hB₁ hB₂ hd hu S

end GabowConjecture

/-! ### 5. Aharoni–Berger–Kotlar–Ziv Almost-Fair Representation Conjecture (2017) -/

section AlmostFairRep

universe u

variable {α : Type*}

/-- A subset `X : Set α` *almost `1/k`-fairly represents* a family `P : ι → Set α` if every part
`P i` satisfies `⌊|P i| / k⌋ - 1 ≤ |P i ∩ X|` in `ℤ`. -/
def IsAlmostFairRep {ι : Type*} (P : ι → Set α) (k : ℕ) (X : Set α) : Prop :=
  ∀ i, (((P i).ncard / k : ℕ) : ℤ) - 1 ≤ ((P i ∩ X).ncard : ℤ)

/-- Unfolded definition of `Matroid.IsAlmostFairRep`. -/
lemma isAlmostFairRep_def {ι : Type*} (P : ι → Set α) (k : ℕ) (X : Set α) :
    IsAlmostFairRep P k X =
      (∀ i, (((P i).ncard / k : ℕ) : ℤ) - 1 ≤ ((P i ∩ X).ncard : ℤ)) := by rfl

/-- Logical characterization of `Matroid.IsAlmostFairRep`. -/
@[simp, grind =]
lemma isAlmostFairRep_iff {ι : Type*} {P : ι → Set α} {k : ℕ} {X : Set α} :
    IsAlmostFairRep P k X ↔
      ∀ i, (((P i).ncard / k : ℕ) : ℤ) - 1 ≤ ((P i ∩ X).ncard : ℤ) := Iff.rfl

/-- **Aharoni–Berger–Kotlar–Ziv Almost-Fair Representation Conjecture** (2017) for a pair of
matroids `(M₁, M₂)` and positive integer `k`: whenever `M₁.E = M₂.E` can be partitioned into `k`
independent sets in `M₁` and also into `k` independent sets in `M₂`, every finite partition
`P : Fin m → Set α` of `M₁.E` admits a common independent set `X` of `M₁` and `M₂` satisfying
`IsAlmostFairRep P k X`. -/
def AlmostFairRepConjectureFor (M₁ M₂ : Matroid α) (k : ℕ) : Prop :=
  0 < k → M₁.E = M₂.E →
    (∃ I₁ : Fin k → Set α, Pairwise (Disjoint on I₁) ∧ (∀ j, M₁.Indep (I₁ j)) ∧
      ⋃ j, I₁ j = M₁.E) →
    (∃ I₂ : Fin k → Set α, Pairwise (Disjoint on I₂) ∧ (∀ j, M₂.Indep (I₂ j)) ∧
      ⋃ j, I₂ j = M₂.E) →
    ∀ {m : ℕ} (P : Fin m → Set α), Pairwise (Disjoint on P) → (⋃ i, P i = M₁.E) →
      ∃ X, M₁.Indep X ∧ M₂.Indep X ∧ IsAlmostFairRep P k X

/-- Unfolded definition of `Matroid.AlmostFairRepConjectureFor`. -/
lemma almostFairRepConjectureFor_def (M₁ M₂ : Matroid α) (k : ℕ) :
    AlmostFairRepConjectureFor M₁ M₂ k =
      (0 < k → M₁.E = M₂.E →
        (∃ I₁ : Fin k → Set α, Pairwise (Disjoint on I₁) ∧ (∀ j, M₁.Indep (I₁ j)) ∧
          ⋃ j, I₁ j = M₁.E) →
        (∃ I₂ : Fin k → Set α, Pairwise (Disjoint on I₂) ∧ (∀ j, M₂.Indep (I₂ j)) ∧
          ⋃ j, I₂ j = M₂.E) →
        ∀ {m : ℕ} (P : Fin m → Set α), Pairwise (Disjoint on P) → (⋃ i, P i = M₁.E) →
          ∃ X, M₁.Indep X ∧ M₂.Indep X ∧ IsAlmostFairRep P k X) := by rfl

/-- Logical characterization of `Matroid.AlmostFairRepConjectureFor`. -/
@[simp, grind =]
lemma almostFairRepConjectureFor_iff {M₁ M₂ : Matroid α} {k : ℕ} :
    AlmostFairRepConjectureFor M₁ M₂ k ↔
      (0 < k → M₁.E = M₂.E →
        (∃ I₁ : Fin k → Set α, Pairwise (Disjoint on I₁) ∧ (∀ j, M₁.Indep (I₁ j)) ∧
          ⋃ j, I₁ j = M₁.E) →
        (∃ I₂ : Fin k → Set α, Pairwise (Disjoint on I₂) ∧ (∀ j, M₂.Indep (I₂ j)) ∧
          ⋃ j, I₂ j = M₂.E) →
        ∀ {m : ℕ} (P : Fin m → Set α), Pairwise (Disjoint on P) → (⋃ i, P i = M₁.E) →
          ∃ X, M₁.Indep X ∧ M₂.Indep X ∧
            ∀ i, (((P i).ncard / k : ℕ) : ℤ) - 1 ≤ ((P i ∩ X).ncard : ℤ)) := by
  rw [almostFairRepConjectureFor_def]; simp only [isAlmostFairRep_iff]

/-- Under `[M₁.Finite]`, `AlmostFairRepConjectureFor M₁ M₂ k` yields a common independent set
almost `1/k`-fairly representing any partition `P : ι → Set α` of `M₁.E` indexed by an arbitrary
type `ι`. -/
theorem AlmostFairRepConjectureFor.exists_common_indep_almostFairRep {M₁ M₂ : Matroid α}
    [M₁.Finite] {k : ℕ} (hC : AlmostFairRepConjectureFor M₁ M₂ k) (hk : 0 < k)
    (hE : M₁.E = M₂.E)
    (hcov₁ : ∃ I₁ : Fin k → Set α, Pairwise (Disjoint on I₁) ∧ (∀ j, M₁.Indep (I₁ j)) ∧
      ⋃ j, I₁ j = M₁.E)
    (hcov₂ : ∃ I₂ : Fin k → Set α, Pairwise (Disjoint on I₂) ∧ (∀ j, M₂.Indep (I₂ j)) ∧
      ⋃ j, I₂ j = M₂.E)
    {ι : Type*} {P : ι → Set α} (hdisj : Pairwise (Disjoint on P)) (hun : ⋃ i, P i = M₁.E) :
    ∃ X, M₁.Indep X ∧ M₂.Indep X ∧ IsAlmostFairRep P k X := by
  classical
  let S : Set ι := {i : ι | (P i).Nonempty}
  have hSfin : S.Finite := by
    let f : S → M₁.E := fun i ↦
      ⟨i.property.some, hun ▸ mem_iUnion.mpr ⟨i.val, i.property.some_mem⟩⟩
    have : Finite M₁.E := M₁.ground_finite.to_subtype
    exact Finite.of_injective f fun i₁ i₂ heq ↦ by
      by_contra hne
      have hval : i₁.property.some = i₂.property.some := congr_arg Subtype.val heq
      exact disjoint_left.mp (hdisj fun heqi ↦ hne (Subtype.ext heqi))
        i₁.property.some_mem (hval ▸ i₂.property.some_mem)
  let _ : Fintype S := hSfin.fintype
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let P' : Fin (Fintype.card S) → Set α := fun j ↦ P (e j).val
  have hP'_disj : Pairwise (Disjoint on P') := fun j₁ j₂ hne ↦
    hdisj fun heq ↦ hne (e.injective (Subtype.ext heq))
  have hP'_un : ⋃ j, P' j = M₁.E := by
    rw [← hun]; ext x; simp only [mem_iUnion, P']
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(e j).val, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm ⟨i, ⟨x, hi⟩⟩, by simpa using hi⟩⟩
  obtain ⟨X, hX₁, hX₂, hfair'⟩ := hC hk hE hcov₁ hcov₂ P' hP'_disj hP'_un
  refine ⟨X, hX₁, hX₂, fun i ↦ ?_⟩
  by_cases hiS : i ∈ S
  · rw [show P i = P' (e.symm ⟨i, hiS⟩) by simp [P']]; exact hfair' (e.symm ⟨i, hiS⟩)
  · rw [not_nonempty_iff_eq_empty.mp hiS, empty_inter, ncard_empty, Nat.zero_div]; omega

/-- **Global Aharoni–Berger–Kotlar–Ziv Almost-Fair Representation Conjecture** (2017) in
universe `u` (for all pairs of finite matroids `(M₁, M₂)` and all `k : ℕ`, stated as a `Prop`
under standard Lean axioms). -/
def AlmostFairRepConjecture : Prop :=
  ∀ {α : Type u} (M₁ M₂ : Matroid α) [M₁.Finite] (k : ℕ), AlmostFairRepConjectureFor M₁ M₂ k

/-- Unfolded definition of `Matroid.AlmostFairRepConjecture`. -/
lemma almostFairRepConjecture_def :
    AlmostFairRepConjecture.{u} =
      (∀ {α : Type u} (M₁ M₂ : Matroid α) [M₁.Finite] (k : ℕ),
        AlmostFairRepConjectureFor M₁ M₂ k) := by rfl

/-- Logical characterization of `Matroid.AlmostFairRepConjecture`. -/
@[simp, grind =]
lemma almostFairRepConjecture_iff :
    AlmostFairRepConjecture.{u} ↔
      ∀ {α : Type u} (M₁ M₂ : Matroid α) [M₁.Finite] (k : ℕ),
        AlmostFairRepConjectureFor M₁ M₂ k :=
  Iff.rfl

/-- The Aharoni–Berger–Kotlar–Ziv conjecture holds unconditionally at `k = 1`. -/
theorem almostFairRepConjectureFor_one (M₁ M₂ : Matroid α) :
    AlmostFairRepConjectureFor M₁ M₂ 1 := by
  intro _ hE ⟨I₁, _, hI₁, hun₁⟩ ⟨I₂, _, hI₂, hun₂⟩ m P _ hunP
  have hI₁0 : I₁ 0 = M₁.E := by
    rw [← hun₁]; ext x; simp only [mem_iUnion]
    exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨j, hj⟩ ↦ by rwa [Fin.eq_zero j] at hj⟩
  have hI₂0 : I₂ 0 = M₁.E := by
    rw [hE, ← hun₂]; ext x; simp only [mem_iUnion]
    exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨j, hj⟩ ↦ by rwa [Fin.eq_zero j] at hj⟩
  refine ⟨M₁.E, hI₁0 ▸ hI₁ 0, hI₂0 ▸ hI₂ 0, fun i ↦ ?_⟩
  rw [inter_eq_left.mpr (hunP ▸ subset_iUnion P i), Nat.div_one]; omega

/-- If a finite matroid `M` is `ℓ`-equitable, then any `(ℓ + 1)`-part partition of `M.E` admits a
common independent set of `M` and `M✶` representing every part almost `1/2`-fairly. -/
theorem IsLEquitable.exists_common_indep_dual_almostFairRep {M : Matroid α} [M.Finite]
    {ℓ : ℕ} (hEq : M.IsLEquitable ℓ) {P : Fin (ℓ + 1) → Set α}
    (hdisj : Pairwise (Disjoint on P)) (hun : (⋃ i, P i) = M.E) :
    ∃ X, M.Indep X ∧ M✶.Indep X ∧ IsAlmostFairRep P 2 X := by
  let S : Fin ℓ → Set α := fun i ↦ P i.castSucc
  obtain ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBun, heq⟩ :=
    hEq.2 S fun i j hij ↦ hdisj fun heq ↦ hij (Fin.castSucc_injective ℓ heq)
  have hdual : ∀ {A B : Set α}, M.IsBase A → M.IsBase B → Disjoint A B →
      A ∪ B = M.E → M✶.IsBase A := fun {A B} hA _ hd hu ↦ by
    rw [dual_isBase_iff']
    refine ⟨?_, hA.subset_ground⟩
    rwa [show M.E \ A = B by
      rw [← hu]; ext x; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hna⟩ ↦ hx.resolve_left hna,
        fun hxB ↦ ⟨Or.inr hxB, fun hxA ↦ disjoint_left.mp hd hxA hxB⟩⟩]
  have hlast_sum := ncard_inter_add_ncard_inter_eq_of_partition
    (M.ground_finite.inter_of_right (P (Fin.last ℓ))) hBdisj hBun
  rw [inter_eq_left.mpr ((subset_iUnion P (Fin.last ℓ)).trans_eq hun)] at hlast_sum
  have hchoose : (P (Fin.last ℓ)).ncard / 2 ≤ (B₁ ∩ P (Fin.last ℓ)).ncard ∨
      (P (Fin.last ℓ)).ncard / 2 ≤ (B₂ ∩ P (Fin.last ℓ)).ncard := by omega
  have hfair : ∀ {B : Set α}, M.IsBase B → M✶.IsBase B →
      (∀ i : Fin ℓ, (P i.castSucc).ncard / 2 ≤ (B ∩ P i.castSucc).ncard) →
      (P (Fin.last ℓ)).ncard / 2 ≤ (B ∩ P (Fin.last ℓ)).ncard →
      ∃ X, M.Indep X ∧ M✶.Indep X ∧ IsAlmostFairRep P 2 X :=
    fun hBM hBMd hhead htail ↦ ⟨_, hBM.indep, hBMd.indep, fun i ↦ Fin.lastCases
      (by rw [inter_comm] at htail; omega)
      (fun j ↦ by have hj := hhead j; rw [inter_comm] at hj; omega) i⟩
  rcases hchoose with h1 | h2
  · refine hfair hB₁ (hdual hB₁ hB₂ hBdisj hBun) (fun i ↦ ?_) h1
    have hi := (isEquitableOn_iff.mp (heq i)).1
    rwa [show S i = P i.castSucc from rfl,
      inter_eq_left.mpr ((subset_iUnion P i.castSucc).trans_eq hun)] at hi
  · refine hfair hB₂ (hdual hB₂ hB₁ hBdisj.symm (union_comm B₁ B₂ ▸ hBun)) (fun i ↦ ?_) h2
    have hi := (isEquitableOn_iff.mp (heq i)).2.2.1
    rwa [show S i = P i.castSucc from rfl,
      inter_eq_left.mpr ((subset_iUnion P i.castSucc).trans_eq hun)] at hi

end AlmostFairRep

/-! ### 6. Concrete Uniform-Matroid Witnesses -/

section Witnesses

private lemma unifOn_univ_fin_isBase_iff {n k : ℕ} (hk : k ≤ n) {B : Set (Fin n)} :
    (unifOn (Set.univ : Set (Fin n)) k).IsBase B ↔ B.ncard = k := by
  have hle : (k : ℕ∞) ≤ (Set.univ : Set (Fin n)).encard := by simp [hk]
  rw [unifOn_isBase_iff_of_le hle, and_iff_right (subset_univ B)]
  exact ⟨fun henc ↦ Nat.cast_injective ((toFinite B).cast_ncard_eq.trans henc),
    fun hnc ↦ by rw [← (toFinite B).cast_ncard_eq, hnc]⟩

/-- On `Fin 2`, the rank-`1` uniform matroid `unifOn Set.univ 1` is `ℓ`-equitable for every
`ℓ : ℕ`. -/
theorem isLEquitable_unifOn_fin_two (ℓ : ℕ) :
    (unifOn (Set.univ : Set (Fin 2)) 1).IsLEquitable ℓ := by
  let B₁ : Set (Fin 2) := {0}
  let B₂ : Set (Fin 2) := {1}
  have hB₁ : (unifOn (Set.univ : Set (Fin 2)) 1).IsBase B₁ :=
    (unifOn_univ_fin_isBase_iff (by decide)).mpr (ncard_singleton 0)
  have hB₂ : (unifOn (Set.univ : Set (Fin 2)) 1).IsBase B₂ :=
    (unifOn_univ_fin_isBase_iff (by decide)).mpr (ncard_singleton 1)
  have hdisj : Disjoint B₁ B₂ := disjoint_singleton.mpr (by decide)
  have hun : B₁ ∪ B₂ = (unifOn (Set.univ : Set (Fin 2)) 1).E := by
    rw [unifOn_ground]; ext i; fin_cases i <;> simp [B₁, B₂]
  refine ⟨⟨B₁, B₂, hB₁, hB₂, hdisj, hun⟩, fun S _ ↦ ⟨B₁, B₂, hB₁, hB₂, hdisj, hun, fun i ↦ ?_⟩⟩
  have hbnd : (S i ∩ (unifOn Set.univ 1).E).ncard / 2 ≤ (B₁ ∩ S i).ncard ∧
      (B₁ ∩ S i).ncard ≤ ((S i ∩ (unifOn Set.univ 1).E).ncard + 1) / 2 := by
    rw [unifOn_ground, inter_univ]
    by_cases h0 : (0 : Fin 2) ∈ S i <;> by_cases h1 : (1 : Fin 2) ∈ S i
    · rw [show B₁ ∩ S i = {0} by ext x; simp [B₁, h0],
        show S i = Set.univ by ext x; fin_cases x <;> simp [h0, h1], ncard_univ, Nat.card_fin]
      simp
    · rw [show B₁ ∩ S i = {0} by ext x; simp [B₁, h0],
        show S i = {0} by ext x; fin_cases x <;> simp [h0, h1]]; simp
    · rw [show B₁ ∩ S i = ∅ by ext x; simp [B₁, h0],
        show S i = {1} by ext x; fin_cases x <;> simp [h0, h1]]; simp
    · rw [show B₁ ∩ S i = ∅ by ext x; simp [B₁, h0],
        show S i = ∅ by ext x; fin_cases x <;> simp [h0, h1]]; simp
  exact isEquitableOn_of_partition (toFinite _) hdisj hun hbnd.1 hbnd.2

/-- On `Fin 2`, `unifOn Set.univ 1` is equitable. -/
theorem isEquitable_unifOn_fin_two : (unifOn (Set.univ : Set (Fin 2)) 1).IsEquitable :=
  isLEquitable_unifOn_fin_two 1

/-- On `Fin 3`, `unifOn Set.univ 1` is not equitable (since two disjoint bases only cover `2` of
the `3` elements). -/
theorem not_isEquitable_unifOn_fin_three :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 1).IsEquitable := by
  intro hEq; obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hun⟩ := hEq.exists_isBase_partition
  rw [unifOn_univ_fin_isBase_iff (by decide)] at hB₁ hB₂
  have hsum := ncard_union_eq hdisj (toFinite B₁) (toFinite B₂)
  rw [hun, unifOn_ground, ncard_univ, Nat.card_fin, hB₁, hB₂] at hsum; omega

/-- On `Fin 3`, `unifOn Set.univ 2` is base-orderable. -/
theorem isBaseOrderable_unifOn_fin_three :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsBaseOrderable :=
  unifOn_isBaseOrderable _ 2

/-- On `Fin 4`, `unifOn Set.univ 2` is equitable. -/
theorem isEquitable_unifOn_fin_four : (unifOn (Set.univ : Set (Fin 4)) 2).IsEquitable := by
  refine (unifOn_isBaseOrderable (Set.univ : Set (Fin 4)) 2).isEquitable ⟨{0, 1}, {2, 3},
    (unifOn_univ_fin_isBase_iff (by decide)).mpr (ncard_pair (by decide)),
    (unifOn_univ_fin_isBase_iff (by decide)).mpr (ncard_pair (by decide)), ?_, ?_⟩
  · rw [disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢
  · rw [unifOn_ground]; ext x; fin_cases x <;> simp

/-- Positive witness for `IsCompatibleBasisFamily` on `Fin 2` in `unifOn Set.univ 1`. -/
theorem isCompatibleBasisFamily_unifOn_fin_two :
    (unifOn (Set.univ : Set (Fin 2)) 1).IsCompatibleBasisFamily 2
      ![({0} : Set (Fin 2)), {1}] ![{1}, {0}] := by
  rw [show (![({1} : Set (Fin 2)), {0}] : Fin 2 → Set (Fin 2)) =
      ![{0}, {1}] ∘ Equiv.swap 0 1 by ext i x; fin_cases i <;> simp]
  exact IsCompatibleBasisFamily.perm (fun i ↦ by
    fin_cases i <;> rw [unifOn_univ_fin_isBase_iff (by decide)] <;> simp) _

/-- Positive witness for `IsCompatibleBasisFamily` on `Fin 3` in `unifOn Set.univ 2`. -/
theorem isCompatibleBasisFamily_unifOn_fin_three :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsCompatibleBasisFamily 2
      ![({0, 1} : Set (Fin 3)), {1, 2}] ![{1, 2}, {0, 1}] := by
  rw [show (![({1, 2} : Set (Fin 3)), {0, 1}] : Fin 2 → Set (Fin 3)) =
      ![{0, 1}, {1, 2}] ∘ Equiv.swap 0 1 by ext i x; fin_cases i <;> simp]
  exact IsCompatibleBasisFamily.perm (fun i ↦ by
    fin_cases i <;> rw [unifOn_univ_fin_isBase_iff (by decide)] <;>
      simp [ncard_pair (by decide : (0 : Fin 3) ≠ 1), ncard_pair (by decide : (1 : Fin 3) ≠ 2)]) _

/-- Negative witness for `IsCompatibleBasisFamily` on `Fin 2` in `unifOn Set.univ 1`: both tuples
consist of bases, yet element `1` has multiplicity `1 ≠ 0`. -/
theorem not_isCompatibleBasisFamily_unifOn_fin_two :
    ¬ (unifOn (Set.univ : Set (Fin 2)) 1).IsCompatibleBasisFamily 2
      ![({0} : Set (Fin 2)), {1}] ![{0}, {0}] := fun h ↦ by
  have h1 := h.2.2 1
  rw [show {i : Fin 2 | (1 : Fin 2) ∈ (![{0}, {1}] : Fin 2 → Set (Fin 2)) i} = {1} by
      ext i; fin_cases i <;> simp,
    show {i : Fin 2 | (1 : Fin 2) ∈ (![{0}, {0}] : Fin 2 → Set (Fin 2)) i} = ∅ by
      ext i; fin_cases i <;> simp, ncard_singleton, ncard_empty] at h1
  omega

/-- Negative witness for `IsCompatibleBasisFamily` on `Fin 3` in `unifOn Set.univ 2`: both tuples
consist of bases, yet element `1` has multiplicity `2 ≠ 1`. -/
theorem not_isCompatibleBasisFamily_unifOn_fin_three :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 2).IsCompatibleBasisFamily 2
      ![({0, 1} : Set (Fin 3)), {1, 2}] ![{0, 1}, {0, 2}] := fun h ↦ by
  have h1 := h.2.2 1
  rw [show {i : Fin 2 | (1 : Fin 3) ∈ (![{0, 1}, {1, 2}] : Fin 2 → Set (Fin 3)) i} = {0, 1} by
      ext i; fin_cases i <;> simp,
    show {i : Fin 2 | (1 : Fin 3) ∈ (![{0, 1}, {0, 2}] : Fin 2 → Set (Fin 3)) i} = {0} by
      ext i; fin_cases i <;> simp, ncard_pair (by decide), ncard_singleton] at h1
  omega

/-- Concrete cyclic basis sequence of rank `1` on `Fin 2` for `unifOn Set.univ 1`. -/
theorem isCyclicBasisSequence_unifOn_fin_two :
    (unifOn (Set.univ : Set (Fin 2)) 1).IsCyclicBasisSequence 1 ![0, 1] := by
  refine ⟨fun i ↦ ?_, fun h ↦ by omega⟩
  rw [unifOn_univ_fin_isBase_iff (by decide)]
  fin_cases i
  · rw [show (Set.range fun j : Fin 1 ↦
        (![0, 1] : Fin 2 → Fin 2) ⟨(0 + j.val) % 2, Nat.mod_lt _ (by omega)⟩) = {0} by
      ext z; simp, ncard_singleton]
  · rw [show (Set.range fun j : Fin 1 ↦
        (![0, 1] : Fin 2 → Fin 2) ⟨(1 + j.val) % 2, Nat.mod_lt _ (by omega)⟩) = {1} by
      ext z; simp, ncard_singleton]

/-- Concrete cyclic basis sequence of rank `2` on `Fin 3` for `unifOn Set.univ 2`. -/
theorem isCyclicBasisSequence_unifOn_fin_three :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsCyclicBasisSequence 2 ![0, 1, 2, 1] := by
  refine ⟨fun i ↦ ?_, fun h ↦ by omega⟩
  rw [unifOn_univ_fin_isBase_iff (by decide)]
  have hw : ∀ (k : ℕ) (a b : Fin 3), a ≠ b →
      (∀ z : Fin 3, (∃ j : Fin 2, (![0, 1, 2, 1] : Fin 4 → Fin 3)
          ⟨(k + j.val) % 4, Nat.mod_lt _ (by omega)⟩ = z) ↔ z = a ∨ z = b) →
      (Set.range fun j : Fin 2 ↦ (![0, 1, 2, 1] : Fin 4 → Fin 3)
        ⟨(k + j.val) % 4, Nat.mod_lt _ (by omega)⟩).ncard = 2 := fun k a b hab h ↦ by
    rw [show Set.range _ = {a, b} from Set.ext h, ncard_pair hab]
  fin_cases i
  · exact hw 0 0 1 (by decide) (fun z ↦ by fin_cases z <;> decide)
  · exact hw 1 1 2 (by decide) (fun z ↦ by fin_cases z <;> decide)
  · exact hw 2 2 1 (by decide) (fun z ↦ by fin_cases z <;> decide)
  · exact hw 3 1 0 (by decide) (fun z ↦ by fin_cases z <;> decide)

/-- Positive witness for `IsAlmostFairRep` on a two-part partition of `Fin 3`. -/
theorem isAlmostFairRep_fin_three_witness :
    IsAlmostFairRep ![({0, 1} : Set (Fin 3)), {2}] 2 {0} := fun i ↦ by
  have h01 : ({0, 1} : Set (Fin 3)).ncard = 2 := ncard_pair (by decide)
  have h2 : ({2} : Set (Fin 3)).ncard = 1 := ncard_singleton 2
  fin_cases i <;> simp [h01, h2]

/-- Negative witness for `IsAlmostFairRep`: the empty set fails almost `1/2`-fair representation
on a `4`-element part. -/
theorem not_isAlmostFairRep_fin_four_witness :
    ¬ IsAlmostFairRep ![({0, 1, 2, 3} : Set (Fin 4))] 2 ∅ := fun h ↦ by
  have h0 := h 0
  have hcard : ({0, 1, 2, 3} : Set (Fin 4)).ncard = 4 := by
    rw [show ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ by ext x; fin_cases x <;> simp,
      ncard_univ, Nat.card_fin]
  simp only [Matrix.cons_val_zero, hcard, inter_empty, ncard_empty] at h0; omega

end Witnesses

end Matroid
