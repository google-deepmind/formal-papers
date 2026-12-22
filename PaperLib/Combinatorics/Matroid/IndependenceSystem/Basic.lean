/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Independence Systems, $p$-Systems, and $p$-Extendible Systems

This module develops finite-ground independence systems `(N, ℐ)`, their restricted bases, the
hierarchy of $p$-systems and $p$-extendible systems, Mestre's equivalence between $1$-extendible
systems and matroids, standard matroid and knapsack instances, and strict separation witnesses.
All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Combinatorics.IsIndependenceSystem`, `PaperLib.Combinatorics.isIndependenceSystem_def`,
  `PaperLib.Combinatorics.isIndependenceSystem_iff`,
  `PaperLib.Combinatorics.IsIndependenceSystem.empty_mem`,
  `PaperLib.Combinatorics.IsIndependenceSystem.subset_ground`,
  `PaperLib.Combinatorics.IsIndependenceSystem.hereditary`,
  `PaperLib.Combinatorics.IsIndependenceSystem.restrict`:
  finite-ground independence systems and their restriction to subsets.
* `PaperLib.Combinatorics.IsIndepBase`, `PaperLib.Combinatorics.isIndepBase_def`,
  `PaperLib.Combinatorics.isIndepBase_iff`,
  `PaperLib.Combinatorics.IsIndependenceSystem.exists_isIndepBase_superset`,
  `PaperLib.Combinatorics.IsIndependenceSystem.exists_isIndepBase`:
  inclusion-maximal independent subsets (bases) of any subset `S` and superset extension.
* `PaperLib.Combinatorics.IsPSystem`, `PaperLib.Combinatorics.isPSystem_def`,
  `PaperLib.Combinatorics.isPSystem_iff`, `PaperLib.Combinatorics.IsPSystem.mono`,
  `PaperLib.Combinatorics.IsPSystem.one_le_of_nonempty_mem`,
  `PaperLib.Combinatorics.IsPSystem.restrict`, `PaperLib.Combinatorics.IsPSystem.augment`:
  $p$-systems, monotonicity in `p`, restriction, lower bound `1 ≤ p`, and augmentation at `p = 1`.
* `PaperLib.Combinatorics.IsPExtendible`, `PaperLib.Combinatorics.isPExtendible_def`,
  `PaperLib.Combinatorics.isPExtendible_iff`, `PaperLib.Combinatorics.IsPExtendible.mono`,
  `PaperLib.Combinatorics.IsPExtendible.restrict`,
  `PaperLib.Combinatorics.IsPExtendible.isPSystem`:
  $p$-extendible systems, monotonicity in `p`, restriction, and inclusion into $p$-systems.
* `PaperLib.Combinatorics.matroidIndepFamily`, `PaperLib.Combinatorics.mem_matroidIndepFamily_iff`,
  `PaperLib.Matroid.isOneExtendible`, `PaperLib.Combinatorics.isOneExtendible_iff_matroid`,
  `PaperLib.Matroid.unifOn_isOneExtendible`, `PaperLib.Matroid.partitionMatroid_isOneExtendible`,
  `PaperLib.SimpleGraph.graphicMatroid_isOneExtendible`,
  `PaperLib.Combinatorics.isOneExtendible_card_le`,
  `PaperLib.Combinatorics.isOneExtendible_partition`,
  `PaperLib.Combinatorics.isOneExtendible_graphic`:
  Mestre's $1$-extendibility characterization of matroids and canonical examples.
* `PaperLib.Combinatorics.knapsackIndepFamily`,
  `PaperLib.Combinatorics.mem_knapsackIndepFamily_iff`,
  `PaperLib.Combinatorics.knapsack_isPExtendible_ceil`,
  `PaperLib.Combinatorics.knapsack_isPExtendible`,
  `PaperLib.Combinatorics.exists_isTwoExtendible_not_isOneExtendible`,
  `PaperLib.Combinatorics.twoSystemFinFive`, `PaperLib.Combinatorics.isPSystem_twoSystemFinFive`,
  `PaperLib.Combinatorics.not_isPExtendible_twoSystemFinFive`:
  knapsack extendibility, separation of $2$-extendible from $1$-extendible on `Fin 3`, and
  separation of $2$-systems from $2$-extendible systems on `Fin 5`.

## References

* Bernhard Korte and Jens Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-24488-9.
* James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI: 10.1093/acprof:oso/9780198566946.001.0001.
* Dirk Hausmann, Bernhard Korte, and Thomas A. Jenkyns, *Worst case analysis of greedy type
  algorithms for independence systems*, Mathematical Programming Studies 12 (1980), 120–131,
  DOI: 10.1007/bfb0120891.
* Julián Mestre, *Greedy in Approximation Algorithms*, in ESA 2006, Lecture Notes in Computer
  Science 4168, Springer, 2006, 528–539, DOI: 10.1007/11841036_48.
* Christopher Harshaw, Ehsan Kazemi, Moran Feldman, Amin Karbasi, *The Power of Subsampling in
  Submodular Maximization*, arXiv:2104.02772 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Function

namespace PaperLib.Combinatorics

/-! ### Independence systems and restricted bases -/

section IndependenceSystem
variable {E : Type*}

/-- A finite-ground *independence system* `(N, ℐ)` consists of a ground finset `N : Finset E`
and a family `ℐ : Set (Finset E)` containing `∅`, contained in `2^N`, and closed downward under
inclusion. -/
@[expose] def IsIndependenceSystem (N : Finset E) (ℐ : Set (Finset E)) : Prop :=
  ∅ ∈ ℐ ∧ (∀ S ∈ ℐ, S ⊆ N) ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ

/-- Definitional equality for `PaperLib.Combinatorics.IsIndependenceSystem`. -/
theorem isIndependenceSystem_def (N : Finset E) (ℐ : Set (Finset E)) :
    IsIndependenceSystem N ℐ =
      (∅ ∈ ℐ ∧ (∀ S ∈ ℐ, S ⊆ N) ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsIndependenceSystem`. -/
@[grind =] theorem isIndependenceSystem_iff {N : Finset E} {ℐ : Set (Finset E)} :
    IsIndependenceSystem N ℐ ↔
      ∅ ∈ ℐ ∧ (∀ S ∈ ℐ, S ⊆ N) ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ := Iff.rfl

/-- The empty set is independent in every independence system. -/
theorem IsIndependenceSystem.empty_mem {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) : ∅ ∈ ℐ := h.1

/-- Every independent set of an independence system is contained in the ground finset `N`. -/
theorem IsIndependenceSystem.subset_ground {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) {S : Finset E} (hS : S ∈ ℐ) : S ⊆ N := h.2.1 S hS

/-- Independence in an independence system is closed under taking subsets. -/
theorem IsIndependenceSystem.hereditary {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) {A B : Finset E} (hAB : A ⊆ B) (hB : B ∈ ℐ) : A ∈ ℐ :=
  h.2.2 hAB hB

/-- Restricting an independence system `(N, ℐ)` to any finset `S` (in particular `S ⊆ N`)
yields an independence system `(S, {A | A ⊆ S ∧ A ∈ ℐ})`. -/
theorem IsIndependenceSystem.restrict {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) (S : Finset E) :
    IsIndependenceSystem S {A : Finset E | A ⊆ S ∧ A ∈ ℐ} :=
  ⟨⟨Finset.empty_subset S, h.empty_mem⟩, fun _ hA ↦ hA.1,
    fun _ _ hAB hB ↦ ⟨hAB.trans hB.1, h.hereditary hAB hB.2⟩⟩

/-- Non-vacuity witness: on any `[Nontrivial E]`, there exists an independence system on a
two-element ground set `{a, b}` containing a nonempty independent set. -/
theorem exists_isIndependenceSystem [Nontrivial E] :
    ∃ (N : Finset E) (ℐ : Set (Finset E)) (S : Finset E),
      IsIndependenceSystem N ℐ ∧ S ∈ ℐ ∧ S.Nonempty := by
  classical
  obtain ⟨a, b, _⟩ := exists_pair_ne E
  refine ⟨{a, b}, {S | S ⊆ {a}}, {a}, ?_, Finset.Subset.rfl, Finset.singleton_nonempty a⟩
  refine ⟨Finset.empty_subset _, fun _ hS ↦ hS.trans ?_, fun _ _ hAB hB ↦ hAB.trans hB⟩
  exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})

/-- Non-tautology witness: on any `[Nontrivial E]`, there exists a ground finset `{a, b}` and a
family containing `∅` and `{a, b}` that fails the hereditary axiom and hence is not an
independence system. -/
theorem exists_not_isIndependenceSystem [Nontrivial E] :
    ∃ (N : Finset E) (ℐ : Set (Finset E)), ∅ ∈ ℐ ∧ (∀ S ∈ ℐ, S ⊆ N) ∧
      ¬ IsIndependenceSystem N ℐ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  refine ⟨{a, b}, {∅, {a, b}}, Or.inl rfl, fun S hS ↦ ?_, fun h ↦ ?_⟩
  · rcases hS with rfl | rfl
    · exact Finset.empty_subset _
    · exact Finset.Subset.rfl
  · have ha : {a} ∈ ({∅, {a, b}} : Set (Finset E)) :=
      h.hereditary (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})) (Or.inr rfl)
    rcases ha with h1 | h2
    · exact (Finset.singleton_nonempty a).ne_empty h1
    · have hb : b ∈ ({a} : Finset E) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact hab (Finset.mem_singleton.mp hb).symm

/-- A *base* of `S` in `ℐ` is an inclusion-maximal independent subset `B ⊆ S`. -/
@[expose] def IsIndepBase (ℐ : Set (Finset E)) (S B : Finset E) : Prop :=
  B ⊆ S ∧ B ∈ ℐ ∧ ∀ B' ⊆ S, B' ∈ ℐ → B ⊆ B' → B = B'

/-- Definitional equality for `PaperLib.Combinatorics.IsIndepBase`. -/
theorem isIndepBase_def (ℐ : Set (Finset E)) (S B : Finset E) :
    IsIndepBase ℐ S B = (B ⊆ S ∧ B ∈ ℐ ∧ ∀ B' ⊆ S, B' ∈ ℐ → B ⊆ B' → B = B') := rfl

/-- Characterization of `PaperLib.Combinatorics.IsIndepBase`. -/
theorem isIndepBase_iff {ℐ : Set (Finset E)} {S B : Finset E} :
    IsIndepBase ℐ S B ↔ B ⊆ S ∧ B ∈ ℐ ∧ ∀ B' ⊆ S, B' ∈ ℐ → B ⊆ B' → B = B' := Iff.rfl

/-- A base `B` of `S` is contained in `S`. -/
theorem IsIndepBase.subset {ℐ : Set (Finset E)} {S B : Finset E}
    (hB : IsIndepBase ℐ S B) : B ⊆ S := hB.1

/-- Every base `B` of `S` belongs to `ℐ`. -/
theorem IsIndepBase.mem {ℐ : Set (Finset E)} {S B : Finset E}
    (hB : IsIndepBase ℐ S B) : B ∈ ℐ := hB.2.1

/-- Maximality of a base `B` of `S` among independent subsets of `S`. -/
theorem IsIndepBase.eq_of_subset {ℐ : Set (Finset E)} {S B : Finset E}
    (hB : IsIndepBase ℐ S B) {B' : Finset E} (hB'S : B' ⊆ S) (hB' : B' ∈ ℐ)
    (hBB' : B ⊆ B') : B = B' := hB.2.2 B' hB'S hB' hBB'

/-- Every independent subset `A ⊆ S` in an independence system `(N, ℐ)` extends to a base `B` of
`S`. -/
theorem IsIndependenceSystem.exists_isIndepBase_superset {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) {S A : Finset E} (hAS : A ⊆ S) (hA : A ∈ ℐ) :
    ∃ B, A ⊆ B ∧ IsIndepBase ℐ S B := by
  classical
  let ℱ := N.powerset.filter (fun B' ↦ B' ⊆ S ∧ B' ∈ ℐ ∧ A ⊆ B')
  have hAℱ : A ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (h.subset_ground hA), hAS, hA, Finset.Subset.rfl⟩
  obtain ⟨B, hBℱ, hBmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨A, hAℱ⟩
  obtain ⟨-, hBS, hBℐ, hAB⟩ := Finset.mem_filter.mp hBℱ
  refine ⟨B, hAB, hBS, hBℐ, fun B' hB'S hB'ℐ hBB' ↦ ?_⟩
  have hB'ℱ : B' ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (h.subset_ground hB'ℐ), hB'S, hB'ℐ, hAB.trans hBB'⟩
  exact Finset.eq_of_subset_of_card_le hBB' (hBmax B' hB'ℱ)

/-- Every subset `S` has a base in any independence system `(N, ℐ)`. -/
theorem IsIndependenceSystem.exists_isIndepBase {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsIndependenceSystem N ℐ) (S : Finset E) : ∃ B, IsIndepBase ℐ S B :=
  let ⟨B, _, hB⟩ := h.exists_isIndepBase_superset (Finset.empty_subset S) h.empty_mem
  ⟨B, hB⟩

end IndependenceSystem

/-! ### $p$-Systems and $p$-extendible systems -/

section PSystemAndExtendible
variable {E : Type*}

/-- An independence system `(N, ℐ)` is a *$p$-system* if for every `S ⊆ N` and any two bases
`B₁, B₂` of `S`, `|B₁| ≤ p * |B₂|`. -/
@[expose] def IsPSystem (N : Finset E) (ℐ : Set (Finset E)) (p : ℝ) : Prop :=
  IsIndependenceSystem N ℐ ∧
    ∀ S ⊆ N, ∀ B₁ B₂, IsIndepBase ℐ S B₁ → IsIndepBase ℐ S B₂ → (B₁.card : ℝ) ≤ p * B₂.card

/-- Definitional equality for `PaperLib.Combinatorics.IsPSystem`. -/
theorem isPSystem_def (N : Finset E) (ℐ : Set (Finset E)) (p : ℝ) :
    IsPSystem N ℐ p = (IsIndependenceSystem N ℐ ∧
      ∀ S ⊆ N, ∀ B₁ B₂, IsIndepBase ℐ S B₁ → IsIndepBase ℐ S B₂ →
        (B₁.card : ℝ) ≤ p * B₂.card) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsPSystem`. -/
theorem isPSystem_iff {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ} :
    IsPSystem N ℐ p ↔ IsIndependenceSystem N ℐ ∧
      ∀ S ⊆ N, ∀ B₁ B₂, IsIndepBase ℐ S B₁ → IsIndepBase ℐ S B₂ →
        (B₁.card : ℝ) ≤ p * B₂.card := Iff.rfl

/-- Extracting the underlying `IsIndependenceSystem` from `IsPSystem`. -/
theorem IsPSystem.isIndependenceSystem {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ}
    (h : IsPSystem N ℐ p) : IsIndependenceSystem N ℐ := h.1

/-- Monotonicity of `IsPSystem` in the parameter `p`. -/
theorem IsPSystem.mono {N : Finset E} {ℐ : Set (Finset E)} {p q : ℝ}
    (h : IsPSystem N ℐ p) (hpq : p ≤ q) : IsPSystem N ℐ q :=
  ⟨h.1, fun S hS B₁ B₂ hB₁ hB₂ ↦
    (h.2 S hS B₁ B₂ hB₁ hB₂).trans (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _))⟩

/-- Any $p$-system admitting a nonempty independent set satisfies `1 ≤ p`. -/
theorem IsPSystem.one_le_of_nonempty_mem {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ}
    (h : IsPSystem N ℐ p) {S : Finset E} (hS : S ∈ ℐ) (hne : S.Nonempty) : 1 ≤ p := by
  have hBase : IsIndepBase ℐ S S :=
    ⟨Finset.Subset.rfl, hS, fun _ hB'S _ hSB' ↦ Finset.Subset.antisymm hSB' hB'S⟩
  have hle := h.2 S (h.1.subset_ground hS) S S hBase hBase
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  nlinarith

/-- Restricting a $p$-system `(N, ℐ)` to any finset `S` yields a $p$-system. -/
theorem IsPSystem.restrict {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ}
    (h : IsPSystem N ℐ p) (S : Finset E) :
    IsPSystem S {A : Finset E | A ⊆ S ∧ A ∈ ℐ} p := by
  classical
  refine ⟨h.1.restrict S, fun T hTS B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  have hBase : ∀ {B : Finset E}, IsIndepBase {A : Finset E | A ⊆ S ∧ A ∈ ℐ} T B →
      IsIndepBase ℐ (T ∩ N) B := by
    intro B hB
    refine ⟨Finset.subset_inter hB.subset (h.1.subset_ground hB.mem.2), hB.mem.2,
      fun B' hB'T hB'ℐ hBB' ↦ hB.eq_of_subset (hB'T.trans Finset.inter_subset_left)
        ⟨(hB'T.trans Finset.inter_subset_left).trans hTS, hB'ℐ⟩ hBB'⟩
  exact h.2 (T ∩ N) Finset.inter_subset_right B₁ B₂ (hBase hB₁) (hBase hB₂)

/-- An independence system `(N, ℐ)` is *$p$-extendible* if for all `A ⊆ B` in `ℐ` and `e ∉ A`
with `insert e A ∈ ℐ`, there exists `Y ⊆ B \ A` of size `|Y| ≤ p` such that
`insert e (B \ Y) ∈ ℐ`. -/
@[expose] def IsPExtendible [DecidableEq E] (N : Finset E) (ℐ : Set (Finset E)) (p : ℝ) : Prop :=
  IsIndependenceSystem N ℐ ∧
    ∀ A ∈ ℐ, ∀ B ∈ ℐ, A ⊆ B → ∀ e ∉ A, insert e A ∈ ℐ →
      ∃ Y ⊆ B \ A, (Y.card : ℝ) ≤ p ∧ insert e (B \ Y) ∈ ℐ

/-- Definitional equality for `PaperLib.Combinatorics.IsPExtendible`. -/
theorem isPExtendible_def [DecidableEq E] (N : Finset E) (ℐ : Set (Finset E)) (p : ℝ) :
    IsPExtendible N ℐ p = (IsIndependenceSystem N ℐ ∧
      ∀ A ∈ ℐ, ∀ B ∈ ℐ, A ⊆ B → ∀ e ∉ A, insert e A ∈ ℐ →
        ∃ Y ⊆ B \ A, (Y.card : ℝ) ≤ p ∧ insert e (B \ Y) ∈ ℐ) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsPExtendible`. -/
theorem isPExtendible_iff [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ} :
    IsPExtendible N ℐ p ↔ IsIndependenceSystem N ℐ ∧
      ∀ A ∈ ℐ, ∀ B ∈ ℐ, A ⊆ B → ∀ e ∉ A, insert e A ∈ ℐ →
        ∃ Y ⊆ B \ A, (Y.card : ℝ) ≤ p ∧ insert e (B \ Y) ∈ ℐ := Iff.rfl

/-- Extracting the underlying `IsIndependenceSystem` from `IsPExtendible`. -/
theorem IsPExtendible.isIndependenceSystem [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)}
    {p : ℝ} (h : IsPExtendible N ℐ p) : IsIndependenceSystem N ℐ := h.1

/-- Monotonicity of `IsPExtendible` in the parameter `p`. -/
theorem IsPExtendible.mono [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} {p q : ℝ}
    (h : IsPExtendible N ℐ p) (hpq : p ≤ q) : IsPExtendible N ℐ q := by
  refine ⟨h.1, fun A hA B hB hAB e heA heins ↦ ?_⟩
  obtain ⟨Y, hYsub, hYcard, hYins⟩ := h.2 A hA B hB hAB e heA heins
  exact ⟨Y, hYsub, hYcard.trans hpq, hYins⟩

/-- Restricting a $p$-extendible system `(N, ℐ)` to any finset `S` yields a $p$-extendible
system. -/
theorem IsPExtendible.restrict [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ}
    (h : IsPExtendible N ℐ p) (S : Finset E) :
    IsPExtendible S {A : Finset E | A ⊆ S ∧ A ∈ ℐ} p := by
  refine ⟨h.1.restrict S, fun A hA B hB hAB e heA heins ↦ ?_⟩
  obtain ⟨Y, hYsub, hYcard, hYins⟩ := h.2 A hA.2 B hB.2 hAB e heA heins.2
  refine ⟨Y, hYsub, hYcard, ?_, hYins⟩
  exact Finset.insert_subset (heins.1 (Finset.mem_insert_self e A))
    (Finset.sdiff_subset.trans hB.1)

private lemma IsPExtendible.sdiff_card_le [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)}
    {p : ℝ} (h : IsPExtendible N ℐ p) (hp : 1 ≤ p) {S B₁ B₂ : Finset E}
    (hB₁S : B₁ ⊆ S) (hB₁ : B₁ ∈ ℐ) (hB₂base : IsIndepBase ℐ S B₂) :
    ((B₁ \ B₂).card : ℝ) ≤ p * ((B₂ \ B₁).card : ℝ) := by
  have hstep : ∀ (k : ℕ) (A I : Finset E),
      (B₂ \ A).card = k → A ∈ ℐ → I ∈ ℐ → A ⊆ I → I ⊆ S → A ⊆ B₂ →
      ((I \ A).card : ℝ) ≤ p * k := by
    intro k
    induction k with
    | zero =>
      intro A I hk _ hI hAI hIS hAB₂
      have hB₂A : B₂ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
      obtain rfl : A = B₂ := Finset.Subset.antisymm hAB₂ hB₂A
      obtain rfl : A = I := hB₂base.eq_of_subset hIS hI hAI
      simp
    | succ k ih =>
      intro A I hk hA hI hAI hIS hAB₂
      have hne : (B₂ \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      obtain ⟨heB₂, heA⟩ := Finset.mem_sdiff.mp he
      let A' := insert e A
      have hA'B₂ : A' ⊆ B₂ := Finset.insert_subset heB₂ hAB₂
      have hA'ℐ : A' ∈ ℐ := h.1.hereditary hA'B₂ hB₂base.mem
      have hcard' : (B₂ \ A').card = k := by
        have hsub : B₂ \ A' = (B₂ \ A) \ {e} := by
          ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
          Finset.card_singleton, hk]
        omega
      by_cases heI : e ∈ I
      · have hA'I : A' ⊆ I := Finset.insert_subset heI hAI
        have hIH := ih A' I hcard' hA'ℐ hI hA'I hIS hA'B₂
        have hIA : I \ A = insert e (I \ A') := by
          ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxI, hxA⟩
            by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr ⟨hxI, fun h ↦ h.elim hxe hxA⟩
          · rintro (rfl | ⟨hxI, hxA'⟩)
            · exact ⟨heI, heA⟩
            · exact ⟨hxI, fun hxA ↦ hxA' (Or.inr hxA)⟩
        have heIA' : e ∉ I \ A' :=
          fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self e A)
        rw [hIA, Finset.card_insert_of_notMem heIA']
        push_cast
        linarith
      · obtain ⟨Y, hYsub, hYcard, hYins⟩ := h.2 A hA I hI hAI e heA hA'ℐ
        let I' := insert e (I \ Y)
        have hA'I' : A' ⊆ I' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨hAI hxA, fun hxY ↦ (Finset.mem_sdiff.mp (hYsub hxY)).2 hxA⟩)
        have hI'S : I' ⊆ S :=
          Finset.insert_subset (hB₂base.subset heB₂) (Finset.sdiff_subset.trans hIS)
        have hIH := ih A' I' hcard' hA'ℐ hYins hA'I' hI'S hA'B₂
        have hsubIA : I \ A ⊆ (I' \ A') ∪ Y := by
          intro x hx
          obtain ⟨hxI, hxA⟩ := Finset.mem_sdiff.mp hx
          have hxe : x ≠ e := fun hxe ↦ heI (hxe ▸ hxI)
          by_cases hxY : x ∈ Y
          · exact Finset.mem_union_right _ hxY
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxI, hxY⟩),
                fun hxA' ↦ (Finset.mem_insert.mp hxA').elim hxe hxA⟩)
        have hcard_le : ((I \ A).card : ℝ) ≤ (I' \ A').card + Y.card := by
          exact_mod_cast (Finset.card_le_card hsubIA).trans (Finset.card_union_le _ _)
        push_cast
        linarith
  have hA₀ℐ : B₁ ∩ B₂ ∈ ℐ := h.1.hereditary Finset.inter_subset_left hB₁
  have hs1 : B₁ \ (B₁ ∩ B₂) = B₁ \ B₂ := by ext x; simp
  have hs2 : B₂ \ (B₁ ∩ B₂) = B₂ \ B₁ := by ext x; simp
  simpa only [hs1, hs2] using hstep (B₂ \ (B₁ ∩ B₂)).card (B₁ ∩ B₂) B₁ rfl hA₀ℐ hB₁
    Finset.inter_subset_left hB₁S Finset.inter_subset_right

/-- Every $p$-extendible independence system with `1 ≤ p` is a $p$-system. -/
theorem IsPExtendible.isPSystem [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} {p : ℝ}
    (h : IsPExtendible N ℐ p) (hp : 1 ≤ p) : IsPSystem N ℐ p := by
  refine ⟨h.1, fun S _ B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  have hsdiff := h.sdiff_card_le hp hB₁.subset hB₁.mem hB₂
  have h1 : B₁.card = (B₁ \ B₂).card + (B₁ ∩ B₂).card :=
    (Finset.card_sdiff_add_card_inter B₁ B₂).symm
  have h2 : B₂.card = (B₂ \ B₁).card + (B₁ ∩ B₂).card := by
    rw [Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter B₂ B₁).symm
  have hle_inter : ((B₁ ∩ B₂).card : ℝ) ≤ p * (B₁ ∩ B₂).card :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hp
  rw [h1, h2]
  push_cast
  linarith

/-- Sharpness check for `IsPExtendible.isPSystem`: the free independence system on `{0}` is
`0`-extendible. -/
example :
    IsPExtendible ({0} : Finset (Fin 2)) {S : Finset (Fin 2) | S ⊆ {0}} 0 := by
  refine ⟨⟨Finset.empty_subset _, fun _ hS ↦ hS, fun _ _ hAB hB ↦ hAB.trans hB⟩, ?_⟩
  intro A _ B hB _ e _ heins
  have he0 : e = 0 := Finset.mem_singleton.mp (heins (Finset.mem_insert_self e A))
  subst he0
  refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  rw [Finset.sdiff_empty]
  exact Finset.insert_subset (Finset.mem_singleton_self 0) hB

/-- Sharpness check for `IsPExtendible.isPSystem`: the free independence system on `{0}` fails
`IsPSystem` for every `p < 1` (in particular at `p = 0`), showing `1 ≤ p` cannot be dropped. -/
example {p : ℝ} (hp : p < 1) :
    ¬ IsPSystem ({0} : Finset (Fin 2)) {S : Finset (Fin 2) | S ⊆ {0}} p := fun h ↦
  hp.not_ge (h.one_le_of_nonempty_mem Finset.Subset.rfl (Finset.singleton_nonempty 0))

end PSystemAndExtendible

/-! ### Matroid restriction families and Mestre's characterization -/

section MatroidBridge
variable {E : Type*}

/-- The family of finite independent subsets of a matroid `M : Matroid E` contained in `N`. -/
@[expose] def matroidIndepFamily (N : Finset E) (M : Matroid E) : Set (Finset E) :=
  {S : Finset E | S ⊆ N ∧ M.Indep (S : Set E)}

/-- Definitional equality for `PaperLib.Combinatorics.matroidIndepFamily`. -/
theorem matroidIndepFamily_def (N : Finset E) (M : Matroid E) :
    matroidIndepFamily N M = {S : Finset E | S ⊆ N ∧ M.Indep (S : Set E)} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.matroidIndepFamily`. -/
@[grind =] theorem mem_matroidIndepFamily_iff {N : Finset E} {M : Matroid E}
    {S : Finset E} : S ∈ matroidIndepFamily N M ↔ S ⊆ N ∧ M.Indep (S : Set E) := Iff.rfl

/-- `matroidIndepFamily N M` is an independence system on `N`. -/
theorem isIndependenceSystem_matroidIndepFamily (N : Finset E) (M : Matroid E) :
    IsIndependenceSystem N (matroidIndepFamily N M) :=
  ⟨⟨Finset.empty_subset N, by simp⟩, fun _ hS ↦ hS.1,
    fun _ _ hAB hB ↦ ⟨hAB.trans hB.1, hB.2.subset (Finset.coe_subset.mpr hAB)⟩⟩

end MatroidBridge

end PaperLib.Combinatorics

namespace PaperLib.Matroid

open PaperLib.Combinatorics

/-- Every matroid `M : Matroid E` induces a `1`-extendible system `matroidIndepFamily N M` on
any ground finset `N : Finset E` (in particular whenever `(N : Set E) ⊆ M.E`). -/
theorem isOneExtendible {E : Type*} [DecidableEq E] (M : _root_.Matroid E) (N : Finset E) :
    IsPExtendible N (matroidIndepFamily N M) 1 := by
  refine ⟨isIndependenceSystem_matroidIndepFamily N M, ?_⟩
  intro A hA B hB hAB e heA heins
  rw [mem_matroidIndepFamily_iff] at hA hB heins
  by_cases hind : M.Indep ((insert e B : Finset E) : Set E)
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [Finset.sdiff_empty, mem_matroidIndepFamily_iff]
    exact ⟨Finset.insert_subset (heins.1 (Finset.mem_insert_self e A)) hB.1, hind⟩
  · have heB : e ∉ B := fun heB ↦ hind (by simpa [Finset.insert_eq_of_mem heB] using hB.2)
    have heE : e ∈ M.E := heins.2.subset_ground (by simp)
    have hdep : M.Dep (insert e (B : Set E)) :=
      ⟨by simpa using hind, Set.insert_subset heE hB.2.subset_ground⟩
    have hecl : e ∈ M.closure (B : Set E) :=
      (hB.2.mem_closure_iff_of_notMem (by simpa using heB)).mpr hdep
    have hC : M.IsCircuit (M.fundCircuit e (B : Set E)) :=
      hB.2.fundCircuit_isCircuit hecl (by simpa using heB)
    have hnotSub : ¬ M.fundCircuit e (B : Set E) ⊆ ((insert e A : Finset E) : Set E) :=
      fun hsub ↦ hC.not_indep (heins.2.subset hsub)
    obtain ⟨y, hyC, hyA⟩ := Set.not_subset.mp hnotSub
    have hye : y ≠ e := fun h ↦ hyA (h ▸ by simp)
    have hyB : y ∈ B := by
      have hyins := M.fundCircuit_subset_insert e (B : Set E) hyC
      rcases Set.mem_insert_iff.mp hyins with h | h
      · exact (hye h).elim
      · exact Finset.mem_coe.mp h
    have hyA' : y ∉ A := fun h ↦ hyA (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
    refine ⟨{y}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hyB, hyA'⟩),
      by simp, ?_⟩
    rw [mem_matroidIndepFamily_iff]
    refine ⟨Finset.insert_subset (heins.1 (Finset.mem_insert_self e A))
      (Finset.sdiff_subset.trans hB.1), ?_⟩
    have hind_sdiff : M.Indep (insert e (B : Set E) \ {y}) :=
      (hB.2.mem_fundCircuit_iff hecl (by simpa using heB)).mp hyC
    have hset : ((insert e (B \ {y}) : Finset E) : Set E) = insert e (B : Set E) \ {y} := by
      ext z
      simp only [Finset.coe_insert, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hzB, hzy⟩)
        · exact ⟨Or.inl rfl, hye.symm⟩
        · exact ⟨Or.inr hzB, hzy⟩
      · rintro ⟨rfl | hzB, hzy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzB, hzy⟩
    rwa [hset]

end PaperLib.Matroid

namespace PaperLib.Combinatorics

section Mestre
variable {E : Type*}

/-- Every `1`-system satisfies the finite matroid augmentation property. -/
theorem IsPSystem.augment [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)}
    (h : IsPSystem N ℐ 1) {I J : Finset E} (hI : I ∈ ℐ) (hJ : J ∈ ℐ) (hlt : I.card < J.card) :
    ∃ e ∈ J \ I, insert e I ∈ ℐ := by
  by_contra! hno
  have hIbase : IsIndepBase ℐ (I ∪ J) I := by
    refine ⟨Finset.subset_union_left, hI, fun B' hB'sub hB' hIB' ↦ ?_⟩
    by_contra hne
    obtain ⟨e, heB', heI⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.Subset.antisymm hIB' hsub)
    have heJ : e ∈ J := (Finset.mem_union.mp (hB'sub heB')).resolve_left heI
    exact hno e (Finset.mem_sdiff.mpr ⟨heJ, heI⟩)
      (h.1.hereditary (Finset.insert_subset heB' hIB') hB')
  obtain ⟨B, hJB, hBbase⟩ := h.1.exists_isIndepBase_superset Finset.subset_union_right hJ
  have hIJN : I ∪ J ⊆ N := Finset.union_subset (h.1.subset_ground hI) (h.1.subset_ground hJ)
  have hcard : (B.card : ℝ) ≤ 1 * (I.card : ℝ) := h.2 (I ∪ J) hIJN B I hBbase hIbase
  have hcardNat : B.card ≤ I.card := by exact_mod_cast (by linarith : (B.card : ℝ) ≤ I.card)
  exact hlt.not_ge ((Finset.card_le_card hJB).trans hcardNat)

/-- **Mestre's Characterization (2006)**: an independence system `(N, ℐ)` is `1`-extendible if and
only if `ℐ` consists of the finite independent sets of a matroid on ground set `(N : Set E)`. -/
theorem isOneExtendible_iff_matroid [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} :
    IsPExtendible N ℐ 1 ↔
      ∃ M : Matroid E, M.E = (N : Set E) ∧ ∀ S : Finset E, M.Indep (S : Set E) ↔ S ∈ ℐ := by
  refine ⟨fun h ↦ ?_, fun ⟨M, hE, hM⟩ ↦ ?_⟩
  · have haug : ∀ ⦃I J : Finset E⦄, I ∈ ℐ → J ∈ ℐ → I.card < J.card →
        ∃ e ∈ J \ I, insert e I ∈ ℐ :=
      fun _ _ hI hJ hlt ↦ (h.isPSystem le_rfl).augment hI hJ hlt
    obtain ⟨M₀, hM₀⟩ :=
      (exists_matroid_indep_iff_augment h.1.empty_mem fun _ _ hAB hB ↦
        h.1.hereditary hAB hB).mpr haug
    refine ⟨M₀.restrict (N : Set E), Matroid.restrict_ground_eq, fun S ↦ ?_⟩
    rw [Matroid.restrict_indep_iff, hM₀ S, Finset.coe_subset]
    exact ⟨fun hS ↦ hS.1, fun hS ↦ ⟨hS, h.1.subset_ground hS⟩⟩
  · have hfam : matroidIndepFamily N M = ℐ := by
      ext S
      rw [mem_matroidIndepFamily_iff, hM S]
      exact ⟨fun hS ↦ hS.2, fun hS ↦
        ⟨Finset.coe_subset.mp (hE ▸ ((hM S).mpr hS).subset_ground), hS⟩⟩
    rw [← hfam]
    exact PaperLib.Matroid.isOneExtendible M N

end Mestre

end PaperLib.Combinatorics

/-! ### Canonical matroid examples (`unifOn`, `partitionMatroid`, `graphicMatroid`) -/

namespace PaperLib.Matroid

open PaperLib.Combinatorics

/-- Any uniform matroid `unifOn U k` restricted to a ground finset `N` is `1`-extendible. -/
theorem unifOn_isOneExtendible {E : Type*} [DecidableEq E] (U : Set E) (k : ℕ) (N : Finset E) :
    IsPExtendible N (matroidIndepFamily N (_root_.Matroid.unifOn U k)) 1 :=
  PaperLib.Matroid.isOneExtendible (_root_.Matroid.unifOn U k) N

/-- Any partition matroid `partitionMatroid U P d hP` restricted to a ground finset `N` is
`1`-extendible. -/
theorem partitionMatroid_isOneExtendible {E ι : Type*} [DecidableEq E] (U : Set E)
    (P : ι → Set E) (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) (N : Finset E) :
    IsPExtendible N (matroidIndepFamily N (_root_.Matroid.partitionMatroid U P d hP)) 1 :=
  PaperLib.Matroid.isOneExtendible (_root_.Matroid.partitionMatroid U P d hP) N

end PaperLib.Matroid

namespace PaperLib.SimpleGraph

open PaperLib.Combinatorics

/-- Any graphic matroid `G.graphicMatroid` restricted to a finset of edge pairs `N` is
`1`-extendible. -/
theorem graphicMatroid_isOneExtendible {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V)
    (N : Finset (Sym2 V)) : IsPExtendible N (matroidIndepFamily N G.graphicMatroid) 1 :=
  PaperLib.Matroid.isOneExtendible G.graphicMatroid N

end PaperLib.SimpleGraph

namespace PaperLib.Combinatorics

section ExamplesAndKnapsack
variable {E : Type*}

/-- Uniform cardinality constraint `{S ⊆ N | S.card ≤ k}` is `1`-extendible. -/
theorem isOneExtendible_card_le [DecidableEq E] (N : Finset E) (k : ℕ) :
    IsPExtendible N {S : Finset E | S ⊆ N ∧ S.card ≤ k} 1 := by
  have hfam : matroidIndepFamily N (Matroid.unifOn (N : Set E) k) =
      {S : Finset E | S ⊆ N ∧ S.card ≤ k} := by
    ext S
    rw [mem_matroidIndepFamily_iff, Matroid.unifOn_indep_iff, Set.encard_coe_eq_coe_finsetCard,
      Nat.cast_le, Finset.coe_subset]
    exact ⟨fun ⟨hSN, _, hcard⟩ ↦ ⟨hSN, hcard⟩, fun ⟨hSN, hcard⟩ ↦ ⟨hSN, hSN, hcard⟩⟩
  rw [← hfam]
  exact PaperLib.Matroid.unifOn_isOneExtendible (N : Set E) k N

/-- Partition capacity constraint `{S ⊆ N | ∀ i, (S ∩ P i).card ≤ d i}` for pairwise disjoint
finset blocks `P` covering `N` is `1`-extendible. -/
theorem isOneExtendible_partition [DecidableEq E] {ι : Type*} (N : Finset E) (P : ι → Finset E)
    (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) (hcov : ∀ x ∈ N, ∃ i, x ∈ P i) :
    IsPExtendible N {S : Finset E | S ⊆ N ∧ ∀ i, (S ∩ P i).card ≤ d i} 1 := by
  have hPset : Pairwise (Disjoint on fun i ↦ (P i : Set E)) :=
    hP.mono fun _ _ h ↦ Finset.disjoint_coe.mpr h
  have hfam : matroidIndepFamily N (Matroid.partitionMatroid (N : Set E)
      (fun i ↦ (P i : Set E)) d hPset) =
      {S : Finset E | S ⊆ N ∧ ∀ i, (S ∩ P i).card ≤ d i} := by
    ext S
    rw [mem_matroidIndepFamily_iff, Matroid.partitionMatroid_indep_iff, Finset.coe_subset]
    have hcovS : S ⊆ N → (S : Set E) ⊆ ⋃ i, (P i : Set E) := fun hSN x hx ↦ by
      obtain ⟨i, hi⟩ := hcov x (hSN (Finset.mem_coe.mp hx))
      exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hi⟩
    have hcard : ∀ i, (((S : Set E) ∩ (P i : Set E)).encard ≤ d i) ↔ (S ∩ P i).card ≤ d i := by
      intro i
      rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    simp only [hcard]
    exact ⟨fun ⟨hSN, _, _, hc⟩ ↦ ⟨hSN, hc⟩, fun ⟨hSN, hc⟩ ↦ ⟨hSN, hSN, hcovS hSN, hc⟩⟩
  rw [← hfam]
  exact PaperLib.Matroid.partitionMatroid_isOneExtendible (N : Set E)
    (fun i ↦ (P i : Set E)) d hPset N

/-- Graphic acyclic edge constraint `{F ⊆ N | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic}` is
`1`-extendible. -/
theorem isOneExtendible_graphic {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (N : Finset (Sym2 V)) :
    IsPExtendible N {F : Finset (Sym2 V) | F ⊆ N ∧ (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic} 1 := by
  have hfam : matroidIndepFamily N G.graphicMatroid =
      {F : Finset (Sym2 V) | F ⊆ N ∧ (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic} := by
    ext F
    rw [mem_matroidIndepFamily_iff, SimpleGraph.graphicMatroid_indep_iff]
    rfl
  rw [← hfam]
  exact PaperLib.SimpleGraph.graphicMatroid_isOneExtendible G N

/-- The *knapsack independence family* on `N : Finset E` with item weights `w : E → ℝ` and
capacity `cap : ℝ`. -/
@[expose] def knapsackIndepFamily (N : Finset E) (w : E → ℝ) (cap : ℝ) : Set (Finset E) :=
  {S : Finset E | S ⊆ N ∧ ∑ e ∈ S, w e ≤ cap}

/-- Definitional equality for `PaperLib.Combinatorics.knapsackIndepFamily`. -/
theorem knapsackIndepFamily_def (N : Finset E) (w : E → ℝ) (cap : ℝ) :
    knapsackIndepFamily N w cap = {S : Finset E | S ⊆ N ∧ ∑ e ∈ S, w e ≤ cap} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.knapsackIndepFamily`. -/
@[grind =] theorem mem_knapsackIndepFamily_iff {N : Finset E} {w : E → ℝ} {cap : ℝ}
    {S : Finset E} : S ∈ knapsackIndepFamily N w cap ↔ S ⊆ N ∧ ∑ e ∈ S, w e ≤ cap := Iff.rfl

/-- Any knapsack constraint with nonnegative capacity and nonnegative weights on `N` forms an
independence system. -/
theorem isIndependenceSystem_knapsackIndepFamily {N : Finset E} {w : E → ℝ} {cap : ℝ}
    (hcap : 0 ≤ cap) (hw : ∀ e ∈ N, 0 ≤ w e) :
    IsIndependenceSystem N (knapsackIndepFamily N w cap) := by
  refine ⟨⟨Finset.empty_subset N, by simpa using hcap⟩, fun _ hS ↦ hS.1, ?_⟩
  intro A B hAB hB
  refine ⟨hAB.trans hB.1, le_trans ?_ hB.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun e heB _ ↦ hw e (hB.1 heB)

/-- For any real `p`, a knapsack constraint with `0 ≤ cap` and item sizes `1 ≤ w e ≤ p` on `N`
is `⌈p⌉₊`-extendible. -/
theorem knapsack_isPExtendible_ceil [DecidableEq E] {N : Finset E} {w : E → ℝ} {cap p : ℝ}
    (hcap : 0 ≤ cap) (hw : ∀ e ∈ N, 1 ≤ w e ∧ w e ≤ p) :
    IsPExtendible N (knapsackIndepFamily N w cap) (Nat.ceil p) := by
  classical
  refine ⟨isIndependenceSystem_knapsackIndepFamily hcap
    (fun e heN ↦ zero_le_one.trans (hw e heN).1), ?_⟩
  intro A hA B hB hAB e heA heins
  rw [mem_knapsackIndepFamily_iff] at hA hB heins
  have heN : e ∈ N := heins.1 (Finset.mem_insert_self e A)
  have hwe : 1 ≤ w e ∧ w e ≤ p := hw e heN
  let ℱ := (B \ A).powerset.filter (fun Y ↦ insert e (B \ Y) ∈ knapsackIndepFamily N w cap)
  have hBAℱ : B \ A ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self hAB]
  obtain ⟨Y, hYℱ, hYmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨B \ A, hBAℱ⟩
  obtain ⟨hYpow, hYins⟩ := Finset.mem_filter.mp hYℱ
  have hYsub : Y ⊆ B \ A := Finset.mem_powerset.mp hYpow
  refine ⟨Y, hYsub, ?_, hYins⟩
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp
  · obtain ⟨y, hyY⟩ := hYne
    have heB : e ∉ B := by
      intro heB
      have h0ℱ : ∅ ∈ ℱ := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          by simpa [mem_knapsackIndepFamily_iff, Finset.insert_eq_of_mem heB] using hB⟩
      have hle0 := hYmin ∅ h0ℱ
      rw [Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hle0
      exact Finset.notMem_empty y (hle0 ▸ hyY)
    have hY'sub : Y \ {y} ⊆ B \ A := Finset.sdiff_subset.trans hYsub
    have hY'card : (Y \ {y}).card < Y.card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyY),
        Finset.card_singleton]
      exact Nat.pred_lt (Finset.card_pos.mpr ⟨y, hyY⟩).ne'
    have hY'not : Y \ {y} ∉ ℱ := fun hmem ↦ hY'card.not_ge (hYmin (Y \ {y}) hmem)
    have hsubN' : insert e (B \ (Y \ {y})) ⊆ N :=
      Finset.insert_subset heN (Finset.sdiff_subset.trans hB.1)
    have hgt : cap < ∑ x ∈ insert e (B \ (Y \ {y})), w x := by
      by_contra! hle
      exact hY'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY'sub, hsubN', hle⟩)
    have henot : e ∉ B \ (Y \ {y}) := fun h ↦ heB (Finset.mem_sdiff.mp h).1
    have hyB : y ∈ B := (Finset.mem_sdiff.mp (hYsub hyY)).1
    have hBy_eq : B \ (Y \ {y}) = insert y (B \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨hxB, hxY'⟩
        by_cases hxy : x = y
        · exact Or.inl hxy
        · exact Or.inr ⟨hxB, fun hxY ↦ hxY' ⟨hxY, hxy⟩⟩
      · rintro (rfl | ⟨hxB, hxY⟩)
        · exact ⟨hyB, fun h ↦ h.2 rfl⟩
        · exact ⟨hxB, fun h ↦ hxY h.1⟩
    have hyBY : y ∉ B \ Y := fun h ↦ (Finset.mem_sdiff.mp h).2 hyY
    rw [Finset.sum_insert henot, hBy_eq, Finset.sum_insert hyBY] at hgt
    have hsumB : ∑ x ∈ B \ Y, w x + ∑ x ∈ Y, w x = ∑ x ∈ B, w x :=
      Finset.sum_sdiff (hYsub.trans Finset.sdiff_subset)
    have hsumY : w y + ∑ x ∈ Y \ {y}, w x = ∑ x ∈ Y, w x := by
      rw [← Finset.sum_insert
        (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self y)),
        Finset.insert_sdiff_self_of_mem hyY]
    have hsum_sdiff_lt : ∑ x ∈ Y \ {y}, w x < w e := by linarith [hB.2]
    have hcard_le_sum : ((Y \ {y}).card : ℝ) ≤ ∑ x ∈ Y \ {y}, w x := by
      simpa using Finset.sum_le_sum fun x hx ↦
        (hw x (hB.1 (Finset.sdiff_subset (hYsub (Finset.sdiff_subset hx))))).1
    have hcard_lt_p : ((Y \ {y}).card : ℝ) < p :=
      (hcard_le_sum.trans_lt hsum_sdiff_lt).trans_le hwe.2
    have hcard_lt_ceil : (Y \ {y}).card < Nat.ceil p := by
      by_contra! hle
      exact hcard_lt_p.not_ge ((Nat.le_ceil p).trans (Nat.cast_le.mpr hle))
    have hY_eq : Y.card = (Y \ {y}).card + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyY), Finset.card_singleton]
      have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨y, hyY⟩
      omega
    exact_mod_cast (show Y.card ≤ Nat.ceil p by omega)

/-- For any natural number `p : ℕ`, a knapsack constraint with `0 ≤ cap` and item sizes
`1 ≤ w e ≤ p` on `N` is `p`-extendible. -/
theorem knapsack_isPExtendible [DecidableEq E] {N : Finset E} {w : E → ℝ} {cap : ℝ}
    (hcap : 0 ≤ cap) {p : ℕ} (hw : ∀ e ∈ N, 1 ≤ w e ∧ w e ≤ p) :
    IsPExtendible N (knapsackIndepFamily N w cap) p := by
  simpa only [Nat.ceil_natCast] using knapsack_isPExtendible_ceil hcap hw

end ExamplesAndKnapsack

/-! ### Separation witnesses on `Fin 3` and `Fin 5` -/

section SeparationWitnesses

private lemma knapsack_fin3_isTwoExtendible :
    IsPExtendible (Finset.univ : Finset (Fin 3))
      (knapsackIndepFamily Finset.univ (![2, 1, 1] : Fin 3 → ℝ) 2) 2 := by
  refine knapsack_isPExtendible (by norm_num) (p := 2) fun e _ ↦ ?_
  fin_cases e <;> norm_num

private lemma knapsack_fin3_not_isPExtendible {w : Fin 3 → ℝ} {p : ℝ} (e a b : Fin 3)
    (hab : a ≠ b) (hea : a ≠ e) (heb : b ≠ e) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hwB : w a + w b ≤ 2) (hwe : w e ≤ 2) (hp : p < 2) (hpa : 2 < w e + w a)
    (hpb : 2 < w e + w b) :
    ¬ IsPExtendible (Finset.univ : Finset (Fin 3))
      (knapsackIndepFamily Finset.univ w 2) p := by
  intro h
  have hA : (∅ : Finset (Fin 3)) ∈ knapsackIndepFamily Finset.univ w 2 :=
    ⟨Finset.empty_subset _, by norm_num⟩
  have hB : ({a, b} : Finset (Fin 3)) ∈ knapsackIndepFamily Finset.univ w 2 := by
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.sum_pair hab]
    exact hwB
  have he : insert e (∅ : Finset (Fin 3)) ∈ knapsackIndepFamily Finset.univ w 2 := by
    refine ⟨Finset.subset_univ _, ?_⟩
    simpa using hwe
  obtain ⟨Y, hYsub, hYcard, hYins⟩ := h.2 ∅ hA {a, b} hB (Finset.empty_subset _) e (by simp) he
  rw [Finset.sdiff_empty] at hYsub
  have hYnat : Y.card ≤ 1 := by
    by_contra! hlt
    have h2le : (2 : ℝ) ≤ Y.card := by exact_mod_cast hlt
    linarith
  have hBY : 1 ≤ (({a, b} : Finset (Fin 3)) \ Y).card := by
    have hcard_sdiff := Finset.card_sdiff_add_card_inter ({a, b} : Finset (Fin 3)) Y
    have hcard_pair : ({a, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hab
    have hle : ({a, b} ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (({a, b} : Finset (Fin 3)) \ Y).card)
  have hxab : x ∈ ({a, b} : Finset (Fin 3)) := (Finset.mem_sdiff.mp hx).1
  have hxe : x ≠ e := by
    rcases Finset.mem_insert.mp hxab with rfl | hxb
    · exact hea
    · rw [Finset.mem_singleton.mp hxb]; exact heb
  have hsub_pair : ({e, x} : Finset (Fin 3)) ⊆ insert e ({a, b} \ Y) :=
    Finset.insert_subset (Finset.mem_insert_self _ _)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hx))
  have hsum_le : ∑ i ∈ ({e, x} : Finset (Fin 3)), w i ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_pair fun i _ _ ↦ hw_nonneg i).trans
      (mem_knapsackIndepFamily_iff.mp hYins).2
  rw [Finset.sum_pair hxe.symm] at hsum_le
  rcases Finset.mem_insert.mp hxab with rfl | hxb
  · linarith
  · rw [Finset.mem_singleton.mp hxb] at hsum_le; linarith

private lemma knapsack_fin3_not_isOneExtendible :
    ¬ IsPExtendible (Finset.univ : Finset (Fin 3))
      (knapsackIndepFamily Finset.univ (![2, 1, 1] : Fin 3 → ℝ) 2) 1 :=
  knapsack_fin3_not_isPExtendible 0 1 2 (by decide) (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Strict separation between `2`-extendible and `1`-extendible independence systems on `Fin 3`,
realized by a knapsack constraint with weights `![2, 1, 1]` and capacity `2`. -/
theorem exists_isTwoExtendible_not_isOneExtendible :
    ∃ (N : Finset (Fin 3)) (ℐ : Set (Finset (Fin 3))),
      IsPExtendible N ℐ 2 ∧ ¬ IsPExtendible N ℐ 1 :=
  ⟨Finset.univ, knapsackIndepFamily Finset.univ (![2, 1, 1] : Fin 3 → ℝ) 2,
    knapsack_fin3_isTwoExtendible, knapsack_fin3_not_isOneExtendible⟩

/-- Sharpness check for fractional knapsack bounds: on `Fin 3` with weights `![1, 1, 3 / 2]`
and capacity `2`, every weight lies in `[1, 3 / 2]`, yet the system is not `(3 / 2)`-extendible. -/
example :
    ¬ IsPExtendible (Finset.univ : Finset (Fin 3))
      (knapsackIndepFamily Finset.univ (![1, 1, 3 / 2] : Fin 3 → ℝ) 2) (3 / 2) :=
  knapsack_fin3_not_isPExtendible 2 0 1 (by decide) (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete family on `Fin 5` separating `2`-systems from `2`-extendible systems:
`{S | S ⊆ {0, 1, 2, 3} ∨ ∃ i : Fin 4, S ⊆ {i.castSucc, 4}}`. -/
@[expose] def twoSystemFinFive : Set (Finset (Fin 5)) :=
  {S | S ⊆ {0, 1, 2, 3} ∨ ∃ i : Fin 4, S ⊆ {i.castSucc, 4}}

/-- Definitional equality for `PaperLib.Combinatorics.twoSystemFinFive`. -/
theorem twoSystemFinFive_def :
    twoSystemFinFive =
      {S : Finset (Fin 5) | S ⊆ {0, 1, 2, 3} ∨ ∃ i : Fin 4, S ⊆ {i.castSucc, 4}} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.twoSystemFinFive`. -/
@[grind =] theorem mem_twoSystemFinFive_iff {S : Finset (Fin 5)} :
    S ∈ twoSystemFinFive ↔ S ⊆ {0, 1, 2, 3} ∨ ∃ i : Fin 4, S ⊆ {i.castSucc, 4} := Iff.rfl

private lemma isIndependenceSystem_twoSystemFinFive :
    IsIndependenceSystem Finset.univ twoSystemFinFive := by
  refine ⟨Or.inl (Finset.empty_subset _), fun S _ ↦ Finset.subset_univ S, fun A B hAB hB ↦ ?_⟩
  rcases hB with hsub | ⟨i, hsub⟩
  · exact Or.inl (hAB.trans hsub)
  · exact Or.inr ⟨i, hAB.trans hsub⟩

private lemma fin5_mem_0123_of_ne_four {x : Fin 5} (hx : x ≠ 4) :
    x ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by
  fin_cases x <;> simp_all

private lemma fin5_exists_castSucc_of_ne_four {x : Fin 5} (hx : x ≠ 4) :
    ∃ i : Fin 4, i.castSucc = x := by
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact (hx rfl).elim

private lemma base_card_cases_twoSystemFinFive {S B : Finset (Fin 5)}
    (h4 : (4 : Fin 5) ∈ S) (hne : (S \ {4}).Nonempty)
    (hB : IsIndepBase twoSystemFinFive S B) :
    (B = S \ {4} ∧ 1 ≤ B.card ∧ B.card ≤ 4) ∨ B.card = 2 := by
  have hS0_mem : S \ {4} ∈ twoSystemFinFive := by
    refine Or.inl fun x hx ↦ ?_
    obtain ⟨_, hne4⟩ := Finset.mem_sdiff.mp hx
    exact fin5_mem_0123_of_ne_four (Finset.mem_singleton.not.mp hne4)
  rcases hB.mem with hBsub | ⟨i, hBsub⟩
  · have hB_le : B ⊆ S \ {4} := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨hB.subset hx, Finset.mem_singleton.not.mpr fun h4x ↦ by
        have hmem := hBsub (h4x ▸ hx)
        revert hmem; decide⟩
    have hBeq : B = S \ {4} := hB.eq_of_subset Finset.sdiff_subset hS0_mem hB_le
    refine Or.inl ⟨hBeq, hBeq ▸ hne.card_pos, ?_⟩
    calc
      B.card ≤ ({0, 1, 2, 3} : Finset (Fin 5)).card := Finset.card_le_card hBsub
      _ = 4 := by decide
  · by_cases hiS : i.castSucc ∈ S
    · have hpair_sub : ({i.castSucc, 4} : Finset (Fin 5)) ⊆ S :=
        Finset.insert_subset hiS (Finset.singleton_subset_iff.mpr h4)
      have hpair_mem : ({i.castSucc, 4} : Finset (Fin 5)) ∈ twoSystemFinFive :=
        Or.inr ⟨i, Finset.Subset.rfl⟩
      have hBeq : B = {i.castSucc, 4} := hB.eq_of_subset hpair_sub hpair_mem hBsub
      refine Or.inr ?_
      have hne4 : i.castSucc ≠ (4 : Fin 5) := (Fin.castSucc_lt_last i).ne
      rw [hBeq, Finset.card_pair hne4]
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨hyS, hy4⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨j, rfl⟩ := fin5_exists_castSucc_of_ne_four (Finset.mem_singleton.not.mp hy4)
      have hB4 : B ⊆ {4} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hBsub hx) with rfl | hx4
        · exact (hiS (hB.subset hx)).elim
        · exact hx4
      have hpair_sub : ({j.castSucc, 4} : Finset (Fin 5)) ⊆ S :=
        Finset.insert_subset hyS (Finset.singleton_subset_iff.mpr h4)
      have hpair_mem : ({j.castSucc, 4} : Finset (Fin 5)) ∈ twoSystemFinFive :=
        Or.inr ⟨j, Finset.Subset.rfl⟩
      have hBeq : B = {j.castSucc, 4} :=
        hB.eq_of_subset hpair_sub hpair_mem (hB4.trans (Finset.subset_insert _ _))
      exfalso
      have hj4 : j.castSucc ∈ ({4} : Finset (Fin 5)) :=
        hB4 (hBeq ▸ Finset.mem_insert_self j.castSucc {4})
      exact (Fin.castSucc_lt_last j).ne (Finset.mem_singleton.mp hj4)

/-- `twoSystemFinFive` is a `2`-system on `Finset.univ : Finset (Fin 5)`. -/
theorem isPSystem_twoSystemFinFive :
    IsPSystem Finset.univ twoSystemFinFive 2 := by
  refine ⟨isIndependenceSystem_twoSystemFinFive, fun S _ B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  by_cases h4 : (4 : Fin 5) ∈ S
  · by_cases hne : (S \ {4}).Nonempty
    · have h1 := base_card_cases_twoSystemFinFive h4 hne hB₁
      have h2 := base_card_cases_twoSystemFinFive h4 hne hB₂
      have hnat : B₁.card ≤ 2 * B₂.card := by
        rcases h1 with ⟨h1eq, h1lo, h1hi⟩ | h1eq <;> rcases h2 with ⟨h2eq, h2lo, h2hi⟩ | h2eq
        · rw [h1eq, h2eq]; omega
        · omega
        · omega
        · omega
      exact_mod_cast hnat
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hSmem : S ∈ twoSystemFinFive := Or.inr ⟨0, hne.trans (Finset.subset_insert _ _)⟩
      have h1 : B₁ = S := hB₁.eq_of_subset Finset.Subset.rfl hSmem hB₁.subset
      have h2 : B₂ = S := hB₂.eq_of_subset Finset.Subset.rfl hSmem hB₂.subset
      rw [h1, h2]
      exact_mod_cast (show S.card ≤ 2 * S.card by omega)
  · have hSmem : S ∈ twoSystemFinFive :=
      Or.inl fun x hx ↦ fin5_mem_0123_of_ne_four fun h4x ↦ h4 (h4x ▸ hx)
    have h1 : B₁ = S := hB₁.eq_of_subset Finset.Subset.rfl hSmem hB₁.subset
    have h2 : B₂ = S := hB₂.eq_of_subset Finset.Subset.rfl hSmem hB₂.subset
    rw [h1, h2]
    exact_mod_cast (show S.card ≤ 2 * S.card by omega)

/-- `twoSystemFinFive` is not `2`-extendible (`A = ∅`, `B = {0, 1, 2, 3}`, `e = 4`). -/
theorem not_isPExtendible_twoSystemFinFive :
    ¬ IsPExtendible Finset.univ twoSystemFinFive 2 := by
  intro h
  have hA : (∅ : Finset (Fin 5)) ∈ twoSystemFinFive := Or.inl (Finset.empty_subset _)
  have hB : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ twoSystemFinFive := Or.inl Finset.Subset.rfl
  have h4 : insert (4 : Fin 5) ∅ ∈ twoSystemFinFive :=
    Or.inr ⟨0, Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 4))⟩
  obtain ⟨Y, hYsub, hYcard, hYins⟩ :=
    h.2 ∅ hA {0, 1, 2, 3} hB (Finset.empty_subset _) 4 (by simp) h4
  rw [Finset.sdiff_empty] at hYsub
  have hYnat : Y.card ≤ 2 := by exact_mod_cast hYcard
  have hBYcard : 2 ≤ (({0, 1, 2, 3} : Finset (Fin 5)) \ Y).card := by
    rw [Finset.card_sdiff_of_subset hYsub]
    have h4card : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
    omega
  have h4not : (4 : Fin 5) ∉ ({0, 1, 2, 3} : Finset (Fin 5)) \ Y := by
    intro hmem
    have hmem0 := (Finset.mem_sdiff.mp hmem).1
    revert hmem0; decide
  have hins_card : 3 ≤ (insert (4 : Fin 5) ({0, 1, 2, 3} \ Y)).card := by
    rw [Finset.card_insert_of_notMem h4not]
    omega
  rcases hYins with hsub | ⟨i, hsub⟩
  · have h4in : (4 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) :=
      hsub (Finset.mem_insert_self _ _)
    revert h4in; decide
  · have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega

end SeparationWitnesses

end PaperLib.Combinatorics

end
