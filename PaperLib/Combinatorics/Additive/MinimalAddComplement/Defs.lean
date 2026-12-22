/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import Mathlib.Data.Int.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Exact and Minimal Additive Complements: Definitions, Symmetries, and Residue Classes

This module develops the foundational definitions and structural properties of exact additive
complements (`PaperLib.MinimalAddComplement.IsAddComplement`), minimal additive complements
(`PaperLib.MinimalAddComplement.IsMinimalAddComplement`), and existence of minimal additive
complements (`PaperLib.MinimalAddComplement.HasMinimalAddComplement`) in additive magmas,
additive groups, commutative additive groups, and $\mathbb{Z}$, together with canonical modulo-$m$
residue projections (`PaperLib.MinimalAddComplement.modResidues`), one-sided eventual periodicity
(`PaperLib.MinimalAddComplement.IsEventuallyPeriodic`), and concrete positive and negative
benchmarks on `Set ℤ`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MinimalAddComplement.IsAddComplement`: exact additive complement `C + W = Set.univ`
  in an additive magma `G`.
* `PaperLib.MinimalAddComplement.IsMinimalAddComplement`: minimal additive complement (`C + W =
  Set.univ` with no proper subset `C' ⊂ C` satisfying `C' + W = Set.univ`).
* `PaperLib.MinimalAddComplement.HasMinimalAddComplement`: existence of a minimal additive
  complement to `W` in `G`.
* `PaperLib.MinimalAddComplement.modResidues`: canonical modulo-`m` residue representatives in
  `Set.Ico 0 (m : ℤ)` attained by `A : Set ℤ`.
* `PaperLib.MinimalAddComplement.IsEventuallyPeriodic`: one-sided eventual periodicity of `X :
  Set ℤ` with positive period `m : ℕ`.

## Main results

* `PaperLib.MinimalAddComplement.isAddComplement_iff`,
  `PaperLib.MinimalAddComplement.IsAddComplement.symm`,
  `PaperLib.MinimalAddComplement.isAddComplement_comm`,
  `PaperLib.MinimalAddComplement.IsAddComplement.mono`,
  `PaperLib.MinimalAddComplement.isAddComplement_univ_left`,
  `PaperLib.MinimalAddComplement.isAddComplement_univ_right`,
  `PaperLib.MinimalAddComplement.IsAddComplement.nonempty_left`,
  `PaperLib.MinimalAddComplement.IsAddComplement.nonempty_right`,
  `PaperLib.MinimalAddComplement.IsAddComplement.not_bddBelow_left`,
  `PaperLib.MinimalAddComplement.IsAddComplement.not_bddAbove_left`: structural, monotonicity,
  nonemptiness, and unboundedness properties of additive complements.
* `PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_forall_diff_singleton`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_forall_exists_notMem`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_forall_unique_sum`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_exists_unique`: single-element
  deletion, essential-sum, and unique-representation characterizations of minimality.
* `PaperLib.MinimalAddComplement.IsAddComplement.exists_minimalAddComplement_subset_of_finite_left`:
  extraction of a minimal additive complement inside any finite additive complement.
* `PaperLib.MinimalAddComplement.isAddComplement_neg_iff`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_neg_iff`,
  `PaperLib.MinimalAddComplement.hasMinimalAddComplement_neg_iff`,
  `PaperLib.MinimalAddComplement.isAddComplement_vadd_iff`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_vadd_iff`,
  `PaperLib.MinimalAddComplement.hasMinimalAddComplement_vadd_iff`,
  `PaperLib.MinimalAddComplement.exists_shift_subset_pos_of_bddBelow_nonempty`: sign-reversal and
  translation symmetries in commutative additive groups and canonical positive normalization on
  `Set ℤ`.
* `PaperLib.MinimalAddComplement.mem_modResidues_iff`,
  `PaperLib.MinimalAddComplement.finite_modResidues`,
  `PaperLib.MinimalAddComplement.modResidues_eq_image_emod`,
  `PaperLib.MinimalAddComplement.modResidues_add`: structural properties of canonical modulo-`m`
  residue projections.
* `PaperLib.MinimalAddComplement.isMinimalAddComplement_even_zero_one`,
  `PaperLib.MinimalAddComplement.not_hasMinimalAddComplement_nat`: concrete positive and negative
  benchmarks on `Set ℤ`.

## References

* M. B. Nathanson, *Problems in Additive Number Theory, IV: Nets in Groups and Shortest Length
  $g$-Adic Representations*, Int. J. Number Theory **7** (2011), no. 8, 1999–2017,
  doi:10.1142/s1793042111004940.
* Y.-G. Chen and Q.-H. Yang, *On a Problem of Nathanson Related to Minimal Additive Complements*,
  SIAM J. Discrete Math. **26** (2012), no. 4, 1532–1536, doi:10.1137/12087339x.
* S. Z. Kiss, C. Sándor, and Q.-H. Yang, *On minimal additive complements of integers*,
  J. Combin. Theory Ser. A **162** (2019), 344–353, doi:10.1016/j.jcta.2018.11.011.
* G. G. Lorentz, *On a problem of additive number theory*, Proc. Amer. Math. Soc. **5** (1954),
  no. 5, 838–841, doi:10.1090/s0002-9939-1954-0063389-3.
* P. Erdős, *Some Results on Additive Number Theory*, Proc. Amer. Math. Soc. **5** (1954), no. 6,
  847–853, doi:10.1090/s0002-9939-1954-0064798-9.
* M. B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Springer, 1996, doi:10.1007/978-1-4757-3845-2.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* Min Tang, Wenjing He, *On a problem of minimal additive complements for not eventually
  periodic $S$-difference sets*, arXiv:2607.27059 (2026) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, additive complement, minimal additive complement, residue classes,
eventual periodicity
-/

public section

open scoped Pointwise

namespace PaperLib.MinimalAddComplement

/-! ### 1. Exact additive complements -/

section IsAddComplement

variable {G : Type*} [Add G]

/-- A subset `C` of an additive type `G` is an additive complement to `W` if the pointwise sumset
`C + W` equals `Set.univ`. -/
@[expose] def IsAddComplement (C W : Set G) : Prop :=
  C + W = Set.univ

/-- Definitional unfolding of `IsAddComplement`. -/
theorem isAddComplement_def (C W : Set G) :
    IsAddComplement C W = (C + W = Set.univ) := rfl

/-- Sumset-equality characterization of `IsAddComplement`. -/
theorem isAddComplement_iff_add_eq_univ {C W : Set G} :
    IsAddComplement C W ↔ C + W = Set.univ := Iff.rfl

/-- Elementwise additive decomposition characterization of `IsAddComplement`. -/
@[grind =]
theorem isAddComplement_iff {C W : Set G} :
    IsAddComplement C W ↔ ∀ g : G, ∃ c ∈ C, ∃ w ∈ W, c + w = g := by
  simp only [isAddComplement_def, Set.eq_univ_iff_forall, Set.mem_add]

/-- Every element of `G` belongs to `C + W` when `IsAddComplement C W`. -/
theorem IsAddComplement.mem_add {C W : Set G} (h : IsAddComplement C W) (g : G) :
    g ∈ C + W := by
  rw [isAddComplement_iff_add_eq_univ.mp h]
  trivial

/-- Every element of `G` decomposes as `c + w` with `c ∈ C` and `w ∈ W` when
`IsAddComplement C W`. -/
theorem IsAddComplement.exists_add_eq {C W : Set G} (h : IsAddComplement C W) (g : G) :
    ∃ c ∈ C, ∃ w ∈ W, c + w = g :=
  isAddComplement_iff.mp h g

/-- Upward monotonicity of `IsAddComplement` in both set arguments. -/
theorem IsAddComplement.mono {C C' W W' : Set G} (h : IsAddComplement C W)
    (hC : C ⊆ C') (hW : W ⊆ W') : IsAddComplement C' W' := by
  rw [isAddComplement_iff] at h ⊢
  intro g
  obtain ⟨c, hc, w, hw, rfl⟩ := h g
  exact ⟨c, hC hc, w, hW hw, rfl⟩

/-- Upward monotonicity of `IsAddComplement` in the left set argument. -/
theorem IsAddComplement.mono_left {C C' W : Set G} (h : IsAddComplement C W) (hC : C ⊆ C') :
    IsAddComplement C' W :=
  h.mono hC Set.Subset.rfl

/-- Upward monotonicity of `IsAddComplement` in the right set argument. -/
theorem IsAddComplement.mono_right {C W W' : Set G} (h : IsAddComplement C W) (hW : W ⊆ W') :
    IsAddComplement C W' :=
  h.mono Set.Subset.rfl hW

/-- In a nonempty additive type, any left additive complement `C` to `W` is nonempty. -/
theorem IsAddComplement.nonempty_left [Nonempty G] {C W : Set G} (h : IsAddComplement C W) :
    C.Nonempty := by
  obtain ⟨g⟩ := ‹Nonempty G›
  obtain ⟨c, hc, -, -, -⟩ := h.exists_add_eq g
  exact ⟨c, hc⟩

/-- In a nonempty additive type, any set `W` admitting an additive complement `C` is nonempty. -/
theorem IsAddComplement.nonempty_right [Nonempty G] {C W : Set G} (h : IsAddComplement C W) :
    W.Nonempty := by
  obtain ⟨g⟩ := ‹Nonempty G›
  obtain ⟨-, -, w, hw, -⟩ := h.exists_add_eq g
  exact ⟨w, hw⟩

/-- The empty set is never a left additive complement in a nonempty additive type. -/
@[simp]
theorem not_isAddComplement_empty_left [Nonempty G] (W : Set G) :
    ¬ IsAddComplement (∅ : Set G) W :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_left

/-- No subset of a nonempty additive type admits the empty set as a right additive complement. -/
@[simp]
theorem not_isAddComplement_empty_right [Nonempty G] (C : Set G) :
    ¬ IsAddComplement C (∅ : Set G) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_right

end IsAddComplement

section AddCommMagma

variable {G : Type*} [AddCommMagma G]

/-- Symmetry of `IsAddComplement` in a commutative additive magma. -/
theorem IsAddComplement.symm {C W : Set G} (h : IsAddComplement C W) :
    IsAddComplement W C := by
  rw [isAddComplement_iff] at h ⊢
  intro n
  obtain ⟨c, hc, w, hw, hcw⟩ := h n
  exact ⟨w, hw, c, hc, (add_comm w c).trans hcw⟩

/-- Commutativity equivalence for `IsAddComplement` in a commutative additive magma. -/
theorem isAddComplement_comm (C W : Set G) :
    IsAddComplement C W ↔ IsAddComplement W C :=
  ⟨IsAddComplement.symm, IsAddComplement.symm⟩

end AddCommMagma

section AddGroup

variable {G : Type*} [AddGroup G]

/-- In an additive group, `Set.univ` is a left additive complement of any nonempty set. -/
@[simp]
theorem isAddComplement_univ_left {W : Set G} (hW : W.Nonempty) :
    IsAddComplement (Set.univ : Set G) W :=
  Set.univ_add hW

/-- In an additive group, `Set.univ` is a right additive complement of any nonempty set. -/
@[simp]
theorem isAddComplement_univ_right {C : Set G} (hC : C.Nonempty) :
    IsAddComplement C (Set.univ : Set G) :=
  Set.add_univ hC

end AddGroup

section IntBounds

/-- If `C` is an additive complement of a bounded-below set `W ⊆ ℤ`, then `C` is not bounded
below. -/
theorem IsAddComplement.not_bddBelow_left {C W : Set ℤ} (hCW : IsAddComplement C W)
    (hW : BddBelow W) : ¬ BddBelow C := by
  rintro ⟨c₀, hc₀⟩
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨c, hc, w, hw, hcw⟩ := isAddComplement_iff.mp hCW (c₀ + w₀ - 1)
  have hc_le : c₀ ≤ c := hc₀ hc
  have hw_le : w₀ ≤ w := hw₀ hw
  omega

/-- If `C` is an additive complement of a bounded-above set `W ⊆ ℤ`, then `C` is not bounded
above. -/
theorem IsAddComplement.not_bddAbove_left {C W : Set ℤ} (hCW : IsAddComplement C W)
    (hW : BddAbove W) : ¬ BddAbove C := by
  rintro ⟨c₀, hc₀⟩
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨c, hc, w, hw, hcw⟩ := isAddComplement_iff.mp hCW (c₀ + w₀ + 1)
  have hc_le : c ≤ c₀ := hc₀ hc
  have hw_le : w ≤ w₀ := hw₀ hw
  omega

end IntBounds

/-! ### 2. Minimal additive complements and essential-sum criteria -/

section IsMinimalAddComplement

variable {G : Type*} [Add G]

/-- A subset `C` of an additive type `G` is a minimal additive complement to `W` if `C` is an
additive complement to `W` and no proper subset of `C` is an additive complement to `W`. -/
@[expose] def IsMinimalAddComplement (C W : Set G) : Prop :=
  IsAddComplement C W ∧ ∀ C' : Set G, C' ⊂ C → ¬ IsAddComplement C' W

/-- Definitional unfolding of `IsMinimalAddComplement`. -/
theorem isMinimalAddComplement_def (C W : Set G) :
    IsMinimalAddComplement C W =
      (IsAddComplement C W ∧ ∀ C' : Set G, C' ⊂ C → ¬ IsAddComplement C' W) := rfl

/-- Characterization of `IsMinimalAddComplement` in terms of `IsAddComplement` and proper
subsets. -/
@[grind =]
theorem isMinimalAddComplement_iff {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧ ∀ C' : Set G, C' ⊂ C → ¬ IsAddComplement C' W := Iff.rfl

/-- Every minimal additive complement is an additive complement. -/
theorem IsMinimalAddComplement.isAddComplement {C W : Set G} (h : IsMinimalAddComplement C W) :
    IsAddComplement C W :=
  h.1

/-- No proper subset of a minimal additive complement to `W` is an additive complement to `W`. -/
theorem IsMinimalAddComplement.not_isAddComplement_of_ssubset {C C' W : Set G}
    (h : IsMinimalAddComplement C W) (hC' : C' ⊂ C) : ¬ IsAddComplement C' W :=
  h.2 C' hC'

/-- Any subset of a minimal additive complement to `W` that is still an additive complement to `W`
equals the full complement. -/
theorem IsMinimalAddComplement.eq_of_subset_of_isAddComplement {C C' W : Set G}
    (h : IsMinimalAddComplement C W) (hsub : C' ⊆ C) (hC' : IsAddComplement C' W) :
    C' = C :=
  hsub.eq_or_ssubset.resolve_right fun hss ↦ h.not_isAddComplement_of_ssubset hss hC'

/-- In a nonempty additive type, any minimal additive complement `C` to `W` is nonempty. -/
theorem IsMinimalAddComplement.nonempty_left [Nonempty G] {C W : Set G}
    (h : IsMinimalAddComplement C W) : C.Nonempty :=
  h.isAddComplement.nonempty_left

/-- In a nonempty additive type, any set `W` admitting a minimal additive complement is nonempty.
-/
theorem IsMinimalAddComplement.nonempty_right [Nonempty G] {C W : Set G}
    (h : IsMinimalAddComplement C W) : W.Nonempty :=
  h.isAddComplement.nonempty_right

/-- The empty set is never a minimal additive complement in a nonempty additive type. -/
@[simp]
theorem not_isMinimalAddComplement_empty_left [Nonempty G] (W : Set G) :
    ¬ IsMinimalAddComplement (∅ : Set G) W :=
  fun h ↦ not_isAddComplement_empty_left W h.isAddComplement

/-- No subset of a nonempty additive type admits the empty set as a minimal additive complement. -/
@[simp]
theorem not_isMinimalAddComplement_empty_right [Nonempty G] (C : Set G) :
    ¬ IsMinimalAddComplement C (∅ : Set G) :=
  fun h ↦ not_isAddComplement_empty_right C h.isAddComplement

/-- Single-element deletion criterion for minimal additive complements: `C` is a minimal additive
complement to `W` if and only if `C + W = Set.univ` and removing any single element `c ∈ C`
destroys the complement property. -/
theorem isMinimalAddComplement_iff_forall_diff_singleton {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧ ∀ c ∈ C, ¬ IsAddComplement (C \ {c}) W := by
  refine ⟨fun ⟨hCW, hmin⟩ ↦ ⟨hCW, fun c hc ↦
    hmin (C \ {c}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub hc).2 rfl⟩⟩, ?_⟩
  rintro ⟨hCW, hdiff⟩
  refine ⟨hCW, fun C' hC' hC'W ↦ ?_⟩
  obtain ⟨c, hcC, hcC'⟩ := Set.exists_of_ssubset hC'
  have hsub : C' ⊆ C \ {c} := Set.subset_sdiff_singleton hC'.subset hcC'
  exact hdiff c hcC (hC'W.mono_left hsub)

/-- Essential-sum criterion for minimal additive complements: `C` is a minimal additive complement
to `W` if and only if `C` is an additive complement to `W` and for every `c ∈ C` some `g : G`
cannot be written as a sum in `(C \ {c}) + W`. -/
theorem isMinimalAddComplement_iff_forall_exists_notMem {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧ ∀ c ∈ C, ∃ g : G, g ∉ (C \ {c}) + W := by
  rw [isMinimalAddComplement_iff_forall_diff_singleton]
  refine and_congr_right' (forall₂_congr fun c _ ↦ ?_)
  simp only [isAddComplement_def, Set.eq_univ_iff_forall, not_forall]

/-- Unique-sum criterion for minimal additive complements: `C` is a minimal additive complement to
`W` if and only if `C` is an additive complement to `W` and every `c ∈ C` admits a target element
`g : G` whose additive decompositions `c' + w = g` (`c' ∈ C`, `w ∈ W`) all have `c' = c`. -/
theorem isMinimalAddComplement_iff_forall_unique_sum {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧ ∀ c ∈ C, ∃ g : G, ∀ c' ∈ C, ∀ w ∈ W, c' + w = g → c' = c := by
  rw [isMinimalAddComplement_iff_forall_exists_notMem]
  refine and_congr_right fun _ ↦ forall₂_congr fun c _ ↦ exists_congr fun g ↦ ?_
  simp only [Set.mem_add, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hnot c' hc' w hw hsum
    by_contra hne
    exact hnot ⟨c', ⟨hc', hne⟩, w, hw, hsum⟩
  · rintro huniq ⟨c', ⟨hc', hne⟩, w, hw, hsum⟩
    exact hne (huniq c' hc' w hw hsum)

/-- Sufficient condition for `IsMinimalAddComplement C W` via a unique-representation target `g`
for each `c ∈ C`. -/
theorem IsMinimalAddComplement.of_unique_sum {C W : Set G} (hCW : IsAddComplement C W)
    (huniq : ∀ c ∈ C, ∃ g : G, ∀ c' ∈ C, ∀ w ∈ W, c' + w = g → c' = c) :
    IsMinimalAddComplement C W :=
  isMinimalAddComplement_iff_forall_unique_sum.mpr ⟨hCW, huniq⟩

/-- Unique-representation characterization of `IsMinimalAddComplement`: every `c ∈ C` participates
in at least one sum `n = c + w` with `w ∈ W` that has no representation `c' + w'` with
`c' ∈ C \ {c}` and `w' ∈ W`. -/
theorem isMinimalAddComplement_iff_exists_unique {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧
        ∀ c ∈ C, ∃ n : G, ∃ w ∈ W, n = c + w ∧ ∀ c' ∈ C, c' ≠ c → ∀ w' ∈ W, n ≠ c' + w' := by
  rw [isMinimalAddComplement_iff_forall_diff_singleton]
  refine and_congr_right fun hCW ↦ forall₂_congr fun c hc ↦ ?_
  constructor
  · intro hnot
    rw [isAddComplement_iff] at hnot
    obtain ⟨n, hn⟩ := not_forall.mp hnot
    have hnone : ∀ c' ∈ C \ {c}, ∀ w' ∈ W, c' + w' ≠ n := by
      intro c' hc' w' hw' hcw'
      exact hn ⟨c', hc', w', hw', hcw'⟩
    obtain ⟨c₀, hc₀C, w, hw, hcw⟩ := isAddComplement_iff.mp hCW n
    have hc₀ : c₀ = c := by
      by_contra hne
      exact hnone c₀ ⟨hc₀C, hne⟩ w hw hcw
    subst hc₀
    refine ⟨n, w, hw, hcw.symm, fun c' hc'C hc'ne w' hw' hncw' ↦ ?_⟩
    exact hnone c' ⟨hc'C, hc'ne⟩ w' hw' hncw'.symm
  · rintro ⟨n, -, -, -, huniq⟩ hdel
    obtain ⟨c', hc'del, w', hw', hc'w'⟩ := isAddComplement_iff.mp hdel n
    exact huniq c' hc'del.1 hc'del.2 w' hw' hc'w'.symm

/-- `HasMinimalAddComplement W` holds when `W` admits at least one minimal additive complement. -/
@[expose] def HasMinimalAddComplement (W : Set G) : Prop :=
  ∃ C : Set G, IsMinimalAddComplement C W

/-- Definitional unfolding of `HasMinimalAddComplement`. -/
theorem hasMinimalAddComplement_def (W : Set G) :
    HasMinimalAddComplement W = ∃ C : Set G, IsMinimalAddComplement C W :=
  rfl

/-- Existential characterization of `HasMinimalAddComplement`. -/
theorem hasMinimalAddComplement_iff {W : Set G} :
    HasMinimalAddComplement W ↔ ∃ C : Set G, IsMinimalAddComplement C W :=
  Iff.rfl

/-- Every finite additive complement `C` to `W` contains a minimal additive complement to `W`. -/
theorem IsAddComplement.exists_minimalAddComplement_subset_of_finite_left {C W : Set G}
    (hCW : IsAddComplement C W) (hC : C.Finite) :
    ∃ C₀ ⊆ C, IsMinimalAddComplement C₀ W := by
  classical
  suffices ∀ s : Finset G, IsAddComplement (s : Set G) W →
      ∃ C₀ ⊆ (s : Set G), IsMinimalAddComplement C₀ W by
    simpa only [Set.Finite.coe_toFinset] using this hC.toFinset (by rwa [Set.Finite.coe_toFinset])
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases hmin : IsMinimalAddComplement (s : Set G) W
    · exact ⟨s, Set.Subset.rfl, hmin⟩
    · rw [isMinimalAddComplement_iff] at hmin
      push Not at hmin
      obtain ⟨C', hC's, hC'W⟩ := hmin hs
      have hC'fin : C'.Finite := s.finite_toSet.subset hC's.subset
      have hlt : hC'fin.toFinset ⊂ s := by
        rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset]
        exact hC's
      obtain ⟨C₀, hC₀sub, hC₀min⟩ :=
        ih hC'fin.toFinset hlt (by rwa [Set.Finite.coe_toFinset])
      rw [Set.Finite.coe_toFinset] at hC₀sub
      exact ⟨C₀, hC₀sub.trans hC's.subset, hC₀min⟩

end IsMinimalAddComplement

/-! ### 3. Group symmetries and canonical positive normalization -/

section GroupSymmetries

/-- Sign reversal preserves additive complements in a commutative additive group. -/
theorem isAddComplement_neg_iff {G : Type*} [AddCommGroup G] {C W : Set G} :
    IsAddComplement (-C) (-W) ↔ IsAddComplement C W := by
  rw [isAddComplement_iff, isAddComplement_iff]
  constructor
  · intro h n
    obtain ⟨c, hc, w, hw, hcw⟩ := h (-n)
    refine ⟨-c, by simpa using hc, -w, by simpa using hw, ?_⟩
    rw [← neg_add_rev, add_comm w c, hcw, neg_neg]
  · intro h n
    obtain ⟨c, hc, w, hw, hcw⟩ := h (-n)
    refine ⟨-c, by simpa using hc, -w, by simpa using hw, ?_⟩
    rw [← neg_add_rev, add_comm w c, hcw, neg_neg]

/-- Sign reversal preserves minimal additive complements in a commutative additive group. -/
theorem isMinimalAddComplement_neg_iff {G : Type*} [AddCommGroup G] {C W : Set G} :
    IsMinimalAddComplement (-C) (-W) ↔ IsMinimalAddComplement C W := by
  rw [isMinimalAddComplement_iff, isMinimalAddComplement_iff, isAddComplement_neg_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin C' hC'C hC'W
    have hneg_ss : -C' ⊂ -C := by
      refine ⟨Set.neg_subset_neg.mpr hC'C.1, fun hsub ↦ hC'C.2 ?_⟩
      simpa using Set.neg_subset_neg.mpr hsub
    exact hmin (-C') hneg_ss (isAddComplement_neg_iff.mpr hC'W)
  · intro hmin C' hC'C hC'W
    have hneg_ss : -C' ⊂ C := by
      refine ⟨?_, fun hsub ↦ hC'C.2 ?_⟩
      · simpa using Set.neg_subset_neg.mpr hC'C.1
      · simpa using Set.neg_subset_neg.mpr hsub
    have hnegW : IsAddComplement (-C') W := by
      refine isAddComplement_neg_iff.mp ?_
      simpa using hC'W
    exact hmin (-C') hneg_ss hnegW

/-- Existence of a minimal additive complement is invariant under sign reversal. -/
@[simp]
theorem hasMinimalAddComplement_neg_iff {G : Type*} [AddCommGroup G] {W : Set G} :
    HasMinimalAddComplement (-W) ↔ HasMinimalAddComplement W := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨-C, (isMinimalAddComplement_neg_iff (C := -C) (W := W)).mp ?_⟩
    simpa using hC
  · rintro ⟨C, hC⟩
    exact ⟨-C, isMinimalAddComplement_neg_iff.mpr hC⟩

/-- Translation of both factors preserves additive complements in a commutative additive group. -/
theorem isAddComplement_vadd_iff {G : Type*} [AddCommGroup G] {a b : G} {C W : Set G} :
    IsAddComplement (a +ᵥ C) (b +ᵥ W) ↔ IsAddComplement C W := by
  rw [isAddComplement_iff, isAddComplement_iff]
  constructor
  · intro h n
    obtain ⟨c', hc', w', hw', hcw⟩ := h (a + b + n)
    rcases Set.mem_vadd_set.mp hc' with ⟨c, hc, rfl⟩
    rcases Set.mem_vadd_set.mp hw' with ⟨w, hw, rfl⟩
    refine ⟨c, hc, w, hw, ?_⟩
    simp only [vadd_eq_add] at hcw
    have heq : (a + b) + (c + w) = (a + b) + n := by
      calc
        (a + b) + (c + w) = (a + c) + (b + w) := (add_add_add_comm a c b w).symm
        _ = a + b + n := hcw
    exact add_left_cancel heq
  · intro h n
    obtain ⟨c, hc, w, hw, hcw⟩ := h (n - (a + b))
    refine ⟨a +ᵥ c, Set.vadd_mem_vadd_set hc, b +ᵥ w, Set.vadd_mem_vadd_set hw, ?_⟩
    simp only [vadd_eq_add]
    calc
      (a + c) + (b + w) = (a + b) + (c + w) := add_add_add_comm a c b w
      _ = (a + b) + (n - (a + b)) := by rw [hcw]
      _ = n := add_sub_cancel _ _

/-- Translation of both factors preserves minimal additive complements in a commutative additive
group. -/
theorem isMinimalAddComplement_vadd_iff {G : Type*} [AddCommGroup G] {a b : G} {C W : Set G} :
    IsMinimalAddComplement (a +ᵥ C) (b +ᵥ W) ↔ IsMinimalAddComplement C W := by
  rw [isMinimalAddComplement_iff, isMinimalAddComplement_iff, isAddComplement_vadd_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin C' hC'C hC'W
    have hss : a +ᵥ C' ⊂ a +ᵥ C := by
      refine ⟨Set.vadd_set_mono hC'C.1, fun hsub ↦ hC'C.2 ?_⟩
      exact Set.vadd_set_subset_vadd_set_iff.mp hsub
    exact hmin (a +ᵥ C') hss (isAddComplement_vadd_iff.mpr hC'W)
  · intro hmin C' hC'C hC'W
    have hss : (-a) +ᵥ C' ⊂ C := by
      refine ⟨?_, fun hsub ↦ hC'C.2 ?_⟩
      · simpa using Set.vadd_set_mono (a := -a) hC'C.1
      · simpa using Set.vadd_set_mono (a := a) hsub
    have hC'W' : IsAddComplement ((-a) +ᵥ C') W := by
      refine (isAddComplement_vadd_iff (a := a) (b := b)).mp ?_
      simpa using hC'W
    exact hmin ((-a) +ᵥ C') hss hC'W'

/-- Existence of a minimal additive complement is invariant under translation. -/
@[simp]
theorem hasMinimalAddComplement_vadd_iff {G : Type*} [AddCommGroup G] {b : G} {W : Set G} :
    HasMinimalAddComplement (b +ᵥ W) ↔ HasMinimalAddComplement W := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, (isMinimalAddComplement_vadd_iff (a := (0 : G)) (b := b)).mp ?_⟩
    simpa using hC
  · rintro ⟨C, hC⟩
    refine ⟨(0 : G) +ᵥ C, isMinimalAddComplement_vadd_iff.mpr hC⟩

/-- If `-W` has a minimal additive complement, then `W` has a minimal additive complement. -/
theorem HasMinimalAddComplement.of_neg {G : Type*} [AddCommGroup G] {W : Set G}
    (h : HasMinimalAddComplement (-W)) : HasMinimalAddComplement W :=
  hasMinimalAddComplement_neg_iff.mp h

/-- If a translate `b +ᵥ W` has a minimal additive complement, then `W` has a minimal additive
complement. -/
theorem HasMinimalAddComplement.of_vadd {G : Type*} [AddCommGroup G] {b : G} {W : Set G}
    (h : HasMinimalAddComplement (b +ᵥ W)) : HasMinimalAddComplement W :=
  hasMinimalAddComplement_vadd_iff.mp h

/-- Any nonempty bounded-below subset `W ⊆ ℤ` translates via `1 - sInf W` to a subset of
`{n : ℤ | 0 < n}` containing `1` with the same `HasMinimalAddComplement` status. -/
theorem exists_shift_subset_pos_of_bddBelow_nonempty {W : Set ℤ}
    (hbdd : BddBelow W) (hne : W.Nonempty) :
    (1 - sInf W) +ᵥ W ⊆ {n : ℤ | 0 < n} ∧ (1 : ℤ) ∈ (1 - sInf W) +ᵥ W ∧
      (HasMinimalAddComplement ((1 - sInf W) +ᵥ W) ↔ HasMinimalAddComplement W) := by
  have hw₀ : sInf W ∈ W := Int.csInf_mem hne hbdd
  refine ⟨?_, ?_, hasMinimalAddComplement_vadd_iff⟩
  · rintro n ⟨w, hw, rfl⟩
    have hle : sInf W ≤ w := csInf_le hbdd hw
    change 0 < (1 - sInf W) + w
    omega
  · refine ⟨sInf W, hw₀, ?_⟩
    change (1 - sInf W) + sInf W = 1
    omega

end GroupSymmetries

/-! ### 4. Modulo residues and eventual periodicity on `Set ℤ` -/

section ModResiduesAndPeriodicity

/-- Canonical representatives in `[0, m) ∩ ℤ` of the residue classes modulo `m` attained by
`A : Set ℤ`. -/
@[expose] def modResidues (m : ℕ) (A : Set ℤ) : Set ℤ :=
  {i ∈ Set.Ico 0 (m : ℤ) | ∃ a ∈ A, i ≡ a [ZMOD m]}

/-- Definitional unfolding of `modResidues`. -/
theorem modResidues_def (m : ℕ) (A : Set ℤ) :
    modResidues m A = {i ∈ Set.Ico 0 (m : ℤ) | ∃ a ∈ A, i ≡ a [ZMOD m]} :=
  rfl

/-- Membership characterization for `modResidues`. -/
@[grind =]
theorem mem_modResidues_iff {m : ℕ} {A : Set ℤ} {i : ℤ} :
    i ∈ modResidues m A ↔ 0 ≤ i ∧ i < (m : ℤ) ∧ ∃ a ∈ A, i ≡ a [ZMOD m] := by
  simp [modResidues_def, and_assoc]

/-- Every element of `modResidues m A` lies in `Set.Ico 0 (m : ℤ)`. -/
theorem modResidues_subset_Ico (m : ℕ) (A : Set ℤ) :
    modResidues m A ⊆ Set.Ico 0 (m : ℤ) := by
  intro i hi
  rcases mem_modResidues_iff.mp hi with ⟨h0, hm, _⟩
  exact ⟨h0, hm⟩

/-- `modResidues m A` is always finite. -/
theorem finite_modResidues (m : ℕ) (A : Set ℤ) : (modResidues m A).Finite :=
  (Set.finite_Ico 0 (m : ℤ)).subset (modResidues_subset_Ico m A)

/-- The residue set of the empty set is empty. -/
@[simp]
theorem modResidues_empty (m : ℕ) : modResidues m (∅ : Set ℤ) = ∅ := by
  ext i
  simp [mem_modResidues_iff]

/-- `modResidues` distributes over binary union. -/
theorem modResidues_union (m : ℕ) (A B : Set ℤ) :
    modResidues m (A ∪ B) = modResidues m A ∪ modResidues m B := by
  ext i
  simp only [mem_modResidues_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, hm, a, ha | ha, hmod⟩
    · exact Or.inl ⟨h0, hm, a, ha, hmod⟩
    · exact Or.inr ⟨h0, hm, a, ha, hmod⟩
  · rintro (⟨h0, hm, a, ha, hmod⟩ | ⟨h0, hm, a, ha, hmod⟩)
    · exact ⟨h0, hm, a, Or.inl ha, hmod⟩
    · exact ⟨h0, hm, a, Or.inr ha, hmod⟩

/-- Monotonicity of `modResidues` with respect to subset inclusion. -/
@[gcongr]
theorem modResidues_mono {m : ℕ} {A B : Set ℤ} (hAB : A ⊆ B) :
    modResidues m A ⊆ modResidues m B := by
  intro i hi
  rcases mem_modResidues_iff.mp hi with ⟨h0, hm, a, ha, hmod⟩
  exact mem_modResidues_iff.mpr ⟨h0, hm, a, hAB ha, hmod⟩

/-- For `0 < m`, `modResidues m A` equals the image of `A` under `a ↦ a % (m : ℤ)`. -/
theorem modResidues_eq_image_emod {m : ℕ} (hm : 0 < m) (A : Set ℤ) :
    modResidues m A = (fun a : ℤ ↦ a % (m : ℤ)) '' A := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  ext i
  simp only [mem_modResidues_iff, Set.mem_image]
  constructor
  · rintro ⟨h0, hi, a, ha, hmod⟩
    refine ⟨a, ha, ?_⟩
    rw [← hmod.eq, Int.emod_eq_of_lt h0 hi]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Int.emod_nonneg a hm_pos.ne', Int.emod_lt_of_pos a hm_pos, a, ha, ?_⟩
    exact Int.mod_modEq a (m : ℤ)

/-- If `A ⊆ Set.Ico 0 (m : ℤ)`, then `modResidues m A = A`. -/
theorem modResidues_self_of_subset_Ico {m : ℕ} {A : Set ℤ} (hA : A ⊆ Set.Ico 0 (m : ℤ)) :
    modResidues m A = A := by
  ext i
  simp only [mem_modResidues_iff]
  constructor
  · rintro ⟨h0, him, a, ha, hmod⟩
    obtain ⟨ha0, ham⟩ := hA ha
    have heq : i = a := by
      rw [← Int.emod_eq_of_lt h0 him, ← Int.emod_eq_of_lt ha0 ham]
      exact hmod.eq
    rwa [heq]
  · intro hi
    obtain ⟨h0, him⟩ := hA hi
    exact ⟨h0, him, i, hi, Int.ModEq.rfl⟩

/-- For `0 < m`, modulo-`m` reduction commutes with set addition after re-reducing the sum. -/
theorem modResidues_add {m : ℕ} (hm : 0 < m) (A B : Set ℤ) :
    modResidues m (A + B) = modResidues m (modResidues m A + modResidues m B) := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  ext i
  rw [mem_modResidues_iff, mem_modResidues_iff]
  simp only [Set.mem_add]
  constructor
  · rintro ⟨h0, him, c, ⟨a, ha, b, hb, rfl⟩, hmod⟩
    refine ⟨h0, him, a % (m : ℤ) + b % (m : ℤ), ⟨a % (m : ℤ), ?_, b % (m : ℤ), ?_, rfl⟩, ?_⟩
    · exact mem_modResidues_iff.mpr
        ⟨Int.emod_nonneg a hm_pos.ne', Int.emod_lt_of_pos a hm_pos, a, ha, Int.mod_modEq a _⟩
    · exact mem_modResidues_iff.mpr
        ⟨Int.emod_nonneg b hm_pos.ne', Int.emod_lt_of_pos b hm_pos, b, hb, Int.mod_modEq b _⟩
    · have ha_mod : a ≡ a % (m : ℤ) [ZMOD m] := (Int.mod_modEq a (m : ℤ)).symm
      have hb_mod : b ≡ b % (m : ℤ) [ZMOD m] := (Int.mod_modEq b (m : ℤ)).symm
      exact hmod.trans (ha_mod.add hb_mod)
  · rintro ⟨h0, him, s, ⟨x, hx, y, hy, rfl⟩, hmod⟩
    rcases mem_modResidues_iff.mp hx with ⟨_, _, a, ha, hxa⟩
    rcases mem_modResidues_iff.mp hy with ⟨_, _, b, hb, hyb⟩
    exact ⟨h0, him, a + b, ⟨a, ha, b, hb, rfl⟩, hmod.trans (hxa.add hyb)⟩

/-- `IsEventuallyPeriodic m X` asserts that `0 < m` and `X : Set ℤ` is closed under `+ m` above
some threshold `N : ℤ`. -/
@[expose] def IsEventuallyPeriodic (m : ℕ) (X : Set ℤ) : Prop :=
  0 < m ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + m ∈ X

/-- Definitional unfolding of `IsEventuallyPeriodic`. -/
theorem isEventuallyPeriodic_def (m : ℕ) (X : Set ℤ) :
    IsEventuallyPeriodic m X = (0 < m ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + m ∈ X) :=
  rfl

/-- Characterization of `IsEventuallyPeriodic`. -/
theorem isEventuallyPeriodic_iff {m : ℕ} {X : Set ℤ} :
    IsEventuallyPeriodic m X ↔ 0 < m ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + m ∈ X :=
  Iff.rfl

/-- An eventual period is positive. -/
theorem IsEventuallyPeriodic.pos {m : ℕ} {X : Set ℤ} (h : IsEventuallyPeriodic m X) :
    0 < m :=
  h.1

end ModResiduesAndPeriodicity

/-! ### 5. Positive and negative concrete benchmarks on `Set ℤ` -/

section Benchmarks

/-- The set of even integers is a minimal additive complement of `{0, 1}` in `ℤ`. -/
theorem isMinimalAddComplement_even_zero_one :
    IsMinimalAddComplement ((fun k : ℤ ↦ 2 * k) '' Set.univ) ({0, 1} : Set ℤ) := by
  rw [isMinimalAddComplement_iff_exists_unique]
  refine ⟨?_, ?_⟩
  · rw [isAddComplement_iff]
    intro n
    refine ⟨2 * (n / 2), ⟨n / 2, Set.mem_univ _, rfl⟩, n % 2, ?_, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · omega
  · rintro c ⟨k, -, rfl⟩
    refine ⟨2 * k, 0, by simp, (add_zero (2 * k)).symm, ?_⟩
    rintro c' ⟨k', -, rfl⟩ hc' w' hw' hceq
    dsimp only at hc' hceq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
    omega

/-- The nonnegative integers `((Nat.cast : ℕ → ℤ) '' Set.univ)` admit no minimal additive
complement in `ℤ`. -/
theorem not_hasMinimalAddComplement_nat :
    ¬ HasMinimalAddComplement ((Nat.cast : ℕ → ℤ) '' Set.univ) := by
  rintro ⟨C, hC⟩
  rw [isMinimalAddComplement_iff_forall_diff_singleton] at hC
  rcases hC with ⟨hCW, herase⟩
  let W : Set ℤ := (Nat.cast : ℕ → ℤ) '' Set.univ
  have hmem_W : ∀ w : ℤ, w ∈ W ↔ 0 ≤ w := fun w ↦ by
    constructor
    · rintro ⟨k, -, rfl⟩
      exact Int.natCast_nonneg k
    · intro hw
      exact ⟨w.toNat, Set.mem_univ _, Int.toNat_of_nonneg hw⟩
  have hW_bdd : BddBelow W := ⟨0, fun w hw ↦ (hmem_W w).mp hw⟩
  have hnot_bdd : ¬ BddBelow C := hCW.not_bddBelow_left hW_bdd
  obtain ⟨c₀, hc₀⟩ := hCW.nonempty_left
  have hc₁ : ∃ c₁ ∈ C, c₁ < c₀ := by
    by_contra h
    exact hnot_bdd ⟨c₀, fun c hc ↦ not_lt.mp fun hlt ↦ h ⟨c, hc, hlt⟩⟩
  obtain ⟨c₁, hc₁C, hc₁_lt⟩ := hc₁
  refine herase c₀ hc₀ ?_
  rw [isAddComplement_iff]
  intro n
  by_cases hn : c₀ ≤ n
  · refine ⟨c₁, ⟨hc₁C, hc₁_lt.ne⟩, n - c₁, (hmem_W (n - c₁)).mpr (by omega), by omega⟩
  · obtain ⟨c, hc, w, hw, hcw⟩ := isAddComplement_iff.mp hCW n
    have hw0 : 0 ≤ w := (hmem_W w).mp hw
    have hne : c ≠ c₀ := by omega
    exact ⟨c, ⟨hc, hne⟩, w, hw, hcw⟩

end Benchmarks

end PaperLib.MinimalAddComplement
