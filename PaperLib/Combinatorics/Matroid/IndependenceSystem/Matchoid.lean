/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Matroid.IndependenceSystem.Basic

/-!
# $p$-Matchoids, Exact Extensions, Matroid Intersection, and Separation Witnesses

This module develops $p$-matchoids over finite-ground independence systems, $p$-matroid
intersections, exact $p$-matchoids and their `Matroid.freeOn` padding lemma, $p$-extendibility
of $p$-matchoids, canonical domain models (multi-region capacity constraints and simple-graph
matchings), and strictness separation witnesses in the hierarchy
`Matroid Intersection ⊊ p-Matchoid ⊊ p-Extendible`.
All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Combinatorics.matchoidIndepSet`, `PaperLib.Combinatorics.matchoidIndepSet_def`,
  `PaperLib.Combinatorics.mem_matchoidIndepSet_iff`,
  `PaperLib.Combinatorics.isIndependenceSystem_matchoidIndepSet`,
  `PaperLib.Combinatorics.mem_matchoidIndepSet_singleton_iff`:
  matchoid independence families on a ground finset `N`.
* `PaperLib.Combinatorics.IsPMatchoid`, `PaperLib.Combinatorics.isPMatchoid_def`,
  `PaperLib.Combinatorics.isPMatchoid_iff`, `PaperLib.Combinatorics.isPMatchoid_of_card_le`,
  `PaperLib.Combinatorics.IsPMatchoid.isIndependenceSystem`,
  `PaperLib.Combinatorics.IsPMatchoid.mono`,
  `PaperLib.Combinatorics.IsPMatchoid.eq_empty_of_zero`,
  `PaperLib.Combinatorics.IsPMatchoid.isPExtendible`,
  `PaperLib.Combinatorics.IsPMatchoid.isPSystem`:
  $p$-matchoids and their inclusions into $p$-extendible systems and $p$-systems.
* `PaperLib.Combinatorics.IsMatroidIntersection`,
  `PaperLib.Combinatorics.isMatroidIntersection_def`,
  `PaperLib.Combinatorics.isMatroidIntersection_iff`,
  `PaperLib.Combinatorics.IsMatroidIntersection.isIndependenceSystem`,
  `PaperLib.Combinatorics.IsMatroidIntersection.mem_iff`,
  `PaperLib.Combinatorics.IsMatroidIntersection.isPMatchoid`,
  `PaperLib.Combinatorics.IsMatroidIntersection.isExactPMatchoid`,
  `PaperLib.Combinatorics.IsMatroidIntersection.isPExtendible`:
  $p$-matroid intersections and their inclusion into (exact) $p$-matchoids.
* `PaperLib.Combinatorics.IsExactPMatchoid`, `PaperLib.Combinatorics.isExactPMatchoid_def`,
  `PaperLib.Combinatorics.isExactPMatchoid_iff`,
  `PaperLib.Combinatorics.IsExactPMatchoid.isPMatchoid`,
  `PaperLib.Combinatorics.freeOnExtension`, `PaperLib.Combinatorics.freeOnExtension_castAdd`,
  `PaperLib.Combinatorics.freeOnExtension_natAdd`,
  `PaperLib.Combinatorics.IsPMatchoid.isExactPMatchoid_freeOnExtension`,
  `PaperLib.Combinatorics.IsPMatchoid.exists_exact_freeOn_extension`:
  exact $p$-matchoids and free-matroid padding of `Fin m`-indexed $p$-matchoids.
* `PaperLib.Combinatorics.regionCapMatroids`, `PaperLib.Combinatorics.regionCapIndepFamily`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPMatchoid`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPExtendible`,
  `PaperLib.Combinatorics.regionCapFullMatroids`,
  `PaperLib.Combinatorics.regionCapFullMatroids_def`,
  `PaperLib.Combinatorics.regionCapFullMatroids_apply`,
  `PaperLib.Combinatorics.regionCapFullMatroids_ground`,
  `PaperLib.Combinatorics.regionCapFullMatroids_indep_iff`,
  `PaperLib.Combinatorics.matchoidIndepSet_regionCapFullMatroids`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isMatroidIntersection`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isExactPMatchoid_fin`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPMatchoid_fin`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPExtendible_fin`,
  `PaperLib.Combinatorics.regionCapPaddedMatroids`,
  `PaperLib.Combinatorics.regionCapPaddedMatroids_def`,
  `PaperLib.Combinatorics.regionCapPaddedMatroids_none`,
  `PaperLib.Combinatorics.regionCapPaddedMatroids_some`,
  `PaperLib.Combinatorics.matchoidIndepSet_regionCapPaddedMatroids`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPMatchoid_of_pos`,
  `PaperLib.Combinatorics.regionCapIndepFamily_isPExtendible_of_pos`,
  `PaperLib.Combinatorics.matchingStarMatroids`, `PaperLib.Combinatorics.matchingMatchoid`,
  `PaperLib.Combinatorics.matchingMatchoid_isExactTwoMatchoid`,
  `PaperLib.Combinatorics.matchingMatchoid_isTwoMatchoid`,
  `PaperLib.Combinatorics.matchingMatchoid_isTwoExtendible`:
  multi-region capacity (covered, padded, and full-ground intersection) and simple-graph matching
  matchoids.
* `PaperLib.Combinatorics.cycleFiveMatroids`, `PaperLib.Combinatorics.cycleFiveMatchingFamily`,
  `PaperLib.Combinatorics.cycleFiveMatchingFamily_isTwoMatchoid`,
  `PaperLib.Combinatorics.cycleFiveMatchingFamily_not_isMatroidIntersection`,
  `PaperLib.Combinatorics.exists_isPExtendible_not_isPMatchoid`:
  strictness separation witnesses and `[Nontrivial E]` non-vacuity/non-tautology witnesses.

## References

* Bernhard Korte and Jens Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-24488-9.
* James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI: 10.1093/acprof:oso/9780198566946.001.0001.
* Jon Lee, Vahab S. Mirrokni, Viswanath Nagarajan, and Maxim Sviridenko, *Non-monotone submodular
  maximization under matroid and knapsack constraints*, in STOC 2009, ACM, 2009,
  DOI: 10.1145/1536414.1536459; journal version: *Maximizing Nonmonotone Submodular Functions
  under Matroid or Knapsack Constraints*, SIAM Journal on Discrete Mathematics, 2010,
  DOI: 10.1137/090750020.
* Dirk Hausmann, Bernhard Korte, and Thomas A. Jenkyns, *Worst case analysis of greedy type
  algorithms for independence systems*, Mathematical Programming Studies 12 (1980), 120–131,
  DOI: 10.1007/bfb0120891.
* Christopher Harshaw, Ehsan Kazemi, Moran Feldman, Amin Karbasi, *The Power of Subsampling in
  Submodular Maximization*, arXiv:2104.02772 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Combinatorics

/-! ### Matchoid independence families -/

section MatchoidIndepSet
variable {E : Type*}

/-- The *matchoid independence family* of an indexed collection `M : ι → Matroid E` on ground
finset `N : Finset E`: subsets `S ⊆ N` whose restriction `(S : Set E) ∩ (M i).E` is independent
in every matroid `M i`. -/
@[expose] def matchoidIndepSet (N : Finset E) {ι : Type*} (M : ι → Matroid E) : Set (Finset E) :=
  {S : Finset E | S ⊆ N ∧ ∀ i : ι, (M i).Indep ((S : Set E) ∩ (M i).E)}

/-- Definitional equality for `PaperLib.Combinatorics.matchoidIndepSet`. -/
theorem matchoidIndepSet_def (N : Finset E) {ι : Type*} (M : ι → Matroid E) :
    matchoidIndepSet N M =
      {S : Finset E | S ⊆ N ∧ ∀ i : ι, (M i).Indep ((S : Set E) ∩ (M i).E)} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.matchoidIndepSet`. -/
@[grind =] theorem mem_matchoidIndepSet_iff {N : Finset E} {ι : Type*} {M : ι → Matroid E}
    {S : Finset E} : S ∈ matchoidIndepSet N M ↔
      S ⊆ N ∧ ∀ i : ι, (M i).Indep ((S : Set E) ∩ (M i).E) := Iff.rfl

/-- `matchoidIndepSet N M` is an independence system on `N`. -/
theorem isIndependenceSystem_matchoidIndepSet (N : Finset E) {ι : Type*} (M : ι → Matroid E) :
    IsIndependenceSystem N (matchoidIndepSet N M) :=
  ⟨⟨Finset.empty_subset N, fun _ ↦ by simp⟩, fun _ hS ↦ hS.1, fun _ _ hAB hB ↦ ⟨hAB.trans hB.1,
    fun i ↦ (hB.2 i).subset (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hAB))⟩⟩

/-- A singleton `{e}` belongs to `matchoidIndepSet N M` iff `e ∈ N` and every matroid `M i` whose
ground set contains `e` makes `{e}` independent. -/
theorem mem_matchoidIndepSet_singleton_iff {N : Finset E} {ι : Type*} {M : ι → Matroid E}
    {e : E} : ({e} : Finset E) ∈ matchoidIndepSet N M ↔
      e ∈ N ∧ ∀ i : ι, e ∈ (M i).E → (M i).Indep ({e} : Set E) := by
  rw [mem_matchoidIndepSet_iff, Finset.singleton_subset_iff, Finset.coe_singleton]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦
      (Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi)) ▸ h i, fun h i ↦ ?_⟩
  by_cases hi : e ∈ (M i).E
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi)]; exact h i hi
  · rw [Set.singleton_inter_eq_empty.mpr hi]; exact (M i).empty_indep

end MatchoidIndepSet

/-! ### $p$-Matchoids and $p$-Matroid Intersection -/

section PMatchoid
variable {E : Type*}

/-- An independence system `(N, ℐ)` is a *$p$-matchoid* witnessed by a finite matroid family
`M : ι → Matroid E` if every `(M i).E` is contained in `N`, every `e ∈ N` belongs to at least
one and at most `p` ground sets `(M i).E`, and `ℐ = matchoidIndepSet N M`. -/
@[expose] def IsPMatchoid (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ) {ι : Type*} [Fintype ι]
    (M : ι → Matroid E) : Prop :=
  (∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
    (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
      (Classical.decPred _) Finset.univ).card ≤ p) ∧
    ℐ = matchoidIndepSet N M

/-- Definitional equality for `PaperLib.Combinatorics.IsPMatchoid`. -/
theorem isPMatchoid_def (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ) {ι : Type*} [Fintype ι]
    (M : ι → Matroid E) :
    IsPMatchoid N ℐ p M = ((∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
      (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
        (Classical.decPred _) Finset.univ).card ≤ p) ∧ ℐ = matchoidIndepSet N M) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsPMatchoid`. -/
theorem isPMatchoid_iff {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matroid E} :
    IsPMatchoid N ℐ p M ↔ (∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
      (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
        (Classical.decPred _) Finset.univ).card ≤ p) ∧ ℐ = matchoidIndepSet N M := Iff.rfl

/-- Constructor for `PaperLib.Combinatorics.IsPMatchoid` accepting any `Decidable` instance for
element membership in `(M i).E`. -/
theorem isPMatchoid_of_card_le {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E}
    (hsub : ∀ i, (M i).E ⊆ N) (hcov : ∀ e ∈ N, ∃ i, e ∈ (M i).E)
    [∀ e i, Decidable (e ∈ (M i).E)]
    (hdeg : ∀ e ∈ N, (Finset.univ.filter (fun i : ι ↦ e ∈ (M i).E)).card ≤ p)
    (heq : ℐ = matchoidIndepSet N M) : IsPMatchoid N ℐ p M := by
  refine ⟨hsub, hcov, fun e he ↦ ?_, heq⟩
  exact (by ext i; simp : (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
    (Classical.decPred _) Finset.univ) = Finset.univ.filter (fun i : ι ↦ e ∈ (M i).E)) ▸
      hdeg e he

/-- Every matroid ground set in a $p$-matchoid is contained in `N`. -/
theorem IsPMatchoid.ground_subset {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) (i : ι) : (M i).E ⊆ N := h.1 i

/-- Every element of `N` belongs to at least one matroid ground set in a $p$-matchoid. -/
theorem IsPMatchoid.exists_mem_ground {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) {e : E} (he : e ∈ N) :
    ∃ i, e ∈ (M i).E := h.2.1 e he

/-- Every element of `N` belongs to at most `p` matroid ground sets in a $p$-matchoid. -/
theorem IsPMatchoid.card_filter_le {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) {e : E} (he : e ∈ N) :
    (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E) (Classical.decPred _) Finset.univ).card ≤ p :=
  h.2.2.1 e he

/-- Extracting `ℐ = matchoidIndepSet N M` from `IsPMatchoid`. -/
theorem IsPMatchoid.eq_matchoidIndepSet {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {ι : Type*} [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) :
    ℐ = matchoidIndepSet N M := h.2.2.2

/-- Every $p$-matchoid is an independence system on `N`. -/
theorem IsPMatchoid.isIndependenceSystem {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {ι : Type*} [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) :
    IsIndependenceSystem N ℐ := h.2.2.2 ▸ isIndependenceSystem_matchoidIndepSet N M

/-- Monotonicity of `IsPMatchoid` in the parameter `p`. -/
theorem IsPMatchoid.mono {N : Finset E} {ℐ : Set (Finset E)} {p q : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) (hpq : p ≤ q) : IsPMatchoid N ℐ q M :=
  ⟨h.1, h.2.1, fun e he ↦ (h.2.2.1 e he).trans hpq, h.2.2.2⟩

/-- Any $0$-matchoid must have empty ground set `N = ∅`. -/
theorem IsPMatchoid.eq_empty_of_zero {N : Finset E} {ℐ : Set (Finset E)} {ι : Type*} [Fintype ι]
    {M : ι → Matroid E} (h : IsPMatchoid N ℐ 0 M) : N = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  obtain ⟨i, hi⟩ := h.exists_mem_ground he
  exact absurd (h.card_filter_le he) (Nat.not_le_of_gt (Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩))

/-- An independence system `(N, ℐ)` is a *$p$-matroid intersection* witnessed by
`M : Fin p → Matroid E` if every `M i` has ground set `(N : Set E)` and
`ℐ = matchoidIndepSet N M`. -/
@[expose] def IsMatroidIntersection (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ)
    (M : Fin p → Matroid E) : Prop :=
  (∀ i : Fin p, (M i).E = (N : Set E)) ∧ ℐ = matchoidIndepSet N M

/-- Definitional equality for `PaperLib.Combinatorics.IsMatroidIntersection`. -/
theorem isMatroidIntersection_def (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ)
    (M : Fin p → Matroid E) : IsMatroidIntersection N ℐ p M =
      ((∀ i : Fin p, (M i).E = (N : Set E)) ∧ ℐ = matchoidIndepSet N M) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsMatroidIntersection`. -/
@[grind =] theorem isMatroidIntersection_iff {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} : IsMatroidIntersection N ℐ p M ↔
      (∀ i : Fin p, (M i).E = (N : Set E)) ∧ ℐ = matchoidIndepSet N M := Iff.rfl

/-- Every matroid in a $p$-matroid intersection has ground set `(N : Set E)`. -/
theorem IsMatroidIntersection.ground_eq {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) (i : Fin p) :
    (M i).E = (N : Set E) := h.1 i

/-- Extracting `ℐ = matchoidIndepSet N M` from `IsMatroidIntersection`. -/
theorem IsMatroidIntersection.eq_matchoidIndepSet {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) :
    ℐ = matchoidIndepSet N M := h.2

/-- Every $p$-matroid intersection is an independence system on `N`. -/
theorem IsMatroidIntersection.isIndependenceSystem {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) :
    IsIndependenceSystem N ℐ := h.2 ▸ isIndependenceSystem_matchoidIndepSet N M

/-- Membership characterization for a $p$-matroid intersection: `S ∈ ℐ` iff `S ⊆ N` and `S` is
independent in every `M i`. -/
theorem IsMatroidIntersection.mem_iff {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) {S : Finset E} :
    S ∈ ℐ ↔ S ⊆ N ∧ ∀ i : Fin p, (M i).Indep (S : Set E) := by
  rw [h.2, mem_matchoidIndepSet_iff]
  exact and_congr_right fun hSN ↦ forall_congr' fun i ↦ by
    rw [h.1 i, Set.inter_eq_left.mpr (Finset.coe_subset.mpr hSN)]

/-- Every $p$-matroid intersection is a $p$-matchoid whenever `0 < p` or `N = ∅`. -/
theorem IsMatroidIntersection.isPMatchoid {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) (hp : 0 < p ∨ N = ∅) :
    IsPMatchoid N ℐ p M := by
  classical
  refine ⟨fun i ↦ (h.1 i).le, fun e he ↦ ?_,
    fun _ _ ↦ (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans (by simp), h.2⟩
  rcases hp with hp | rfl
  · exact ⟨⟨0, hp⟩, (h.1 ⟨0, hp⟩).symm ▸ Finset.mem_coe.mpr he⟩
  · exact absurd he (Finset.notMem_empty e)

end PMatchoid

/-! ### Every $p$-matchoid is $p$-extendible -/

section PExtendibleBridge
variable {E : Type*}

/-- Every $p$-matchoid is $p$-extendible. -/
theorem IsPMatchoid.isPExtendible [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {ι : Type*} [Fintype ι] {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) :
    IsPExtendible N ℐ p := by
  classical
  refine ⟨h.isIndependenceSystem, fun A _ B hB _ e _ heins ↦ ?_⟩
  have hBmem : B ∈ matchoidIndepSet N M := h.eq_matchoidIndepSet ▸ hB
  have heins_mem : insert e A ∈ matchoidIndepSet N M := h.eq_matchoidIndepSet ▸ heins
  rw [mem_matchoidIndepSet_iff] at hBmem heins_mem
  have heN : e ∈ N := heins_mem.1 (Finset.mem_insert_self e A)
  let Ie : Finset ι :=
    @Finset.filter ι (fun i : ι ↦ e ∈ (M i).E) (Classical.decPred _) Finset.univ
  let J : Finset ι := Ie.filter fun i ↦ ¬ (M i).Indep (insert e ((B : Set E) ∩ (M i).E))
  have hex_drop : ∀ i ∈ J, ∃ y : E, y ∈ B ∧ y ∉ A ∧ y ≠ e ∧ y ∈ (M i).E ∧
      (M i).Indep (insert e ((B : Set E) ∩ (M i).E) \ {y}) := by
    intro i hiJ
    have hnot : ¬ (M i).Indep (insert e ((B : Set E) ∩ (M i).E)) := (Finset.mem_filter.mp hiJ).2
    have heMi : e ∈ (M i).E := (Finset.mem_filter.mp (Finset.mem_filter.mp hiJ).1).2
    have hBi : (M i).Indep ((B : Set E) ∩ (M i).E) := hBmem.2 i
    have heB : e ∉ (B : Set E) ∩ (M i).E :=
      fun heB ↦ hnot (by simpa [Set.insert_eq_of_mem heB] using hBi)
    have hecl : e ∈ (M i).closure ((B : Set E) ∩ (M i).E) :=
      (hBi.mem_closure_iff_of_notMem heB).mpr ⟨hnot, Set.insert_subset heMi Set.inter_subset_right⟩
    have hC := hBi.fundCircuit_isCircuit hecl heB
    have hAins_ind : (M i).Indep (insert e ((A : Set E) ∩ (M i).E)) := by
      have hset : insert e ((A : Set E) ∩ (M i).E) =
          ((insert e A : Finset E) : Set E) ∩ (M i).E := by
        ext z; simp only [Finset.coe_insert, Set.mem_insert_iff, Set.mem_inter_iff, Finset.mem_coe]
        exact ⟨by rintro (rfl | ⟨hzA, hzM⟩); exacts [⟨.inl rfl, heMi⟩, ⟨.inr hzA, hzM⟩],
          fun ⟨hz, hzM⟩ ↦ hz.elim .inl fun hzA ↦ .inr ⟨hzA, hzM⟩⟩
      simpa only [hset] using heins_mem.2 i
    obtain ⟨y, hyC, hyA⟩ := Set.not_subset.mp fun hsub ↦ hC.not_indep (hAins_ind.subset hsub)
    have hye : y ≠ e := fun hye ↦ hyA (hye ▸ Set.mem_insert _ _)
    have hyBi : y ∈ (B : Set E) ∩ (M i).E :=
      ((M i).fundCircuit_subset_insert e ((B : Set E) ∩ (M i).E) hyC).elim
        (fun h ↦ (hye h).elim) id
    exact ⟨y, Finset.mem_coe.mp hyBi.1,
      fun hm ↦ hyA (Set.mem_insert_of_mem _ ⟨Finset.mem_coe.mpr hm, hyBi.2⟩),
      hye, hyBi.2, (hBi.mem_fundCircuit_iff hecl heB).mp hyC⟩
  let yChoice : ι → E := fun i ↦ if hi : i ∈ J then (hex_drop i hi).choose else e
  let Y : Finset E := J.image yChoice
  refine ⟨Y, fun y hyY ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hyY
    have hyc : yChoice i = (hex_drop i hiJ).choose := by simp only [yChoice, hiJ, ↓reduceDIte]
    exact hyc ▸ Finset.mem_sdiff.mpr
      ⟨(hex_drop i hiJ).choose_spec.1, (hex_drop i hiJ).choose_spec.2.1⟩
  · exact_mod_cast Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ Ie)).trans (h.card_filter_le heN))
  · rw [h.eq_matchoidIndepSet, mem_matchoidIndepSet_iff]
    refine ⟨Finset.insert_subset heN (Finset.sdiff_subset.trans hBmem.1), fun i ↦ ?_⟩
    by_cases heMi : e ∈ (M i).E
    · have hiIe : i ∈ Ie := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heMi⟩
      by_cases hiJ : i ∈ J
      · have hspec := (hex_drop i hiJ).choose_spec
        have hyiY : (hex_drop i hiJ).choose ∈ Y :=
          Finset.mem_image.mpr ⟨i, hiJ, by simp only [yChoice, hiJ, ↓reduceDIte]⟩
        refine hspec.2.2.2.2.subset fun z ⟨hzins, hzM⟩ ↦ ?_
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzins) with rfl | hzBY
        · exact ⟨Set.mem_insert _ _, fun hze ↦ hspec.2.2.1 (Set.mem_singleton_iff.mp hze).symm⟩
        · obtain ⟨hzB, hzY⟩ := Finset.mem_sdiff.mp hzBY
          exact ⟨Set.mem_insert_of_mem _ ⟨Finset.mem_coe.mpr hzB, hzM⟩,
            fun hzy ↦ hzY (Set.mem_singleton_iff.mp hzy ▸ hyiY)⟩
      · have hind : (M i).Indep (insert e ((B : Set E) ∩ (M i).E)) :=
          by_contra fun hnot ↦ hiJ (Finset.mem_filter.mpr ⟨hiIe, hnot⟩)
        refine hind.subset fun z ⟨hzins, hzM⟩ ↦ ?_
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzins) with rfl | hzBY
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mp hzBY).1, hzM⟩
    · refine (hBmem.2 i).subset fun z ⟨hzins, hzM⟩ ↦ ?_
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzins) with rfl | hzBY
      · exact (heMi hzM).elim
      · exact ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mp hzBY).1, hzM⟩

/-- Every $p$-matchoid is a $p$-system. -/
theorem IsPMatchoid.isPSystem {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matroid E} (h : IsPMatchoid N ℐ p M) : IsPSystem N ℐ p := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain rfl := h.eq_empty_of_zero
    refine ⟨h.isIndependenceSystem, fun S hS B₁ _ hB₁ _ ↦ ?_⟩
    have hB₁empty : B₁ = ∅ := Finset.subset_empty.mp ((Finset.subset_empty.mp hS) ▸ hB₁.subset)
    simp [hB₁empty]
  · exact h.isPExtendible.isPSystem (by exact_mod_cast hp)

/-- Every $p$-matroid intersection is $p$-extendible. -/
theorem IsMatroidIntersection.isPExtendible [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)}
    {p : ℕ} {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) : IsPExtendible N ℐ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨h.isIndependenceSystem, fun A _ B hB _ e _ heins ↦ ?_⟩
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [Finset.sdiff_empty, h.mem_iff]; rw [h.mem_iff] at hB heins
    exact ⟨Finset.insert_subset (heins.1 (Finset.mem_insert_self e A)) hB.1, fun i ↦ i.elim0⟩
  · exact (h.isPMatchoid (.inl hp)).isPExtendible

end PExtendibleBridge

/-! ### Exact $p$-matchoids and the free-extension lemma -/

section ExactPMatchoid
variable {E : Type*}

/-- An independence system `(N, ℐ)` is an *exact $p$-matchoid* witnessed by `M : ι → Matroid E`
if every `(M i).E` is contained in `N`, every `e ∈ N` belongs to at least one and *exactly* `p`
ground sets `(M i).E`, and `ℐ = matchoidIndepSet N M`. -/
@[expose] def IsExactPMatchoid (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ) {ι : Type*} [Fintype ι]
    (M : ι → Matroid E) : Prop :=
  (∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
    (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
      (Classical.decPred _) Finset.univ).card = p) ∧ ℐ = matchoidIndepSet N M

/-- Definitional equality for `PaperLib.Combinatorics.IsExactPMatchoid`. -/
theorem isExactPMatchoid_def (N : Finset E) (ℐ : Set (Finset E)) (p : ℕ) {ι : Type*} [Fintype ι]
    (M : ι → Matroid E) : IsExactPMatchoid N ℐ p M =
      ((∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
        (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
          (Classical.decPred _) Finset.univ).card = p) ∧ ℐ = matchoidIndepSet N M) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsExactPMatchoid`. -/
theorem isExactPMatchoid_iff {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matroid E} : IsExactPMatchoid N ℐ p M ↔
      (∀ i, (M i).E ⊆ N) ∧ (∀ e ∈ N, ∃ i, e ∈ (M i).E) ∧
        (∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
          (Classical.decPred _) Finset.univ).card = p) ∧ ℐ = matchoidIndepSet N M := Iff.rfl

/-- Extracting the underlying `IsPMatchoid` from `IsExactPMatchoid`. -/
theorem IsExactPMatchoid.isPMatchoid {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E} (h : IsExactPMatchoid N ℐ p M) : IsPMatchoid N ℐ p M :=
  ⟨h.1, h.2.1, fun e he ↦ (h.2.2.1 e he).le, h.2.2.2⟩

/-- Every exact $p$-matchoid is an independence system on `N`. -/
theorem IsExactPMatchoid.isIndependenceSystem {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {ι : Type*} [Fintype ι] {M : ι → Matroid E} (h : IsExactPMatchoid N ℐ p M) :
    IsIndependenceSystem N ℐ := h.isPMatchoid.isIndependenceSystem

/-- Every exact $p$-matchoid is $p$-extendible. -/
theorem IsExactPMatchoid.isPExtendible [DecidableEq E] {N : Finset E} {ℐ : Set (Finset E)}
    {p : ℕ} {ι : Type*} [Fintype ι] {M : ι → Matroid E} (h : IsExactPMatchoid N ℐ p M) :
    IsPExtendible N ℐ p := h.isPMatchoid.isPExtendible

/-- Constructor for `IsExactPMatchoid` when `0 < p` (exact degree `p` covers every `e ∈ N`). -/
theorem isExactPMatchoid_of_pos {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ} {ι : Type*}
    [Fintype ι] {M : ι → Matroid E} (hp : 0 < p) (hsub : ∀ i, (M i).E ⊆ N)
    (hdeg : ∀ e ∈ N, (@Finset.filter ι (fun i : ι ↦ e ∈ (M i).E)
      (Classical.decPred _) Finset.univ).card = p) (heq : ℐ = matchoidIndepSet N M) :
    IsExactPMatchoid N ℐ p M := by
  classical
  refine ⟨hsub, fun e he ↦ ?_, hdeg, heq⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((hdeg e he).symm ▸ hp)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Every $p$-matroid intersection is an exact $p$-matchoid whenever `0 < p` or `N = ∅`. -/
theorem IsMatroidIntersection.isExactPMatchoid {N : Finset E} {ℐ : Set (Finset E)} {p : ℕ}
    {M : Fin p → Matroid E} (h : IsMatroidIntersection N ℐ p M) (hp : 0 < p ∨ N = ∅) :
    IsExactPMatchoid N ℐ p M := by
  classical
  have hm := h.isPMatchoid hp
  refine ⟨hm.1, hm.2.1, fun e he ↦ ?_, h.2⟩
  have huniv : @Finset.filter (Fin p) (fun i ↦ e ∈ (M i).E) (Classical.decPred _) Finset.univ =
      Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (h.1 i).symm ▸ Finset.mem_coe.mpr he
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Appends `p` free matroids `Matroid.freeOn {e ∈ N | j.val < p - count e}` to `M` so that
every `e ∈ N` belongs to exactly `p` ground sets without altering `matchoidIndepSet N`. -/
@[expose] noncomputable def freeOnExtension (N : Finset E) (p : ℕ) {m : ℕ}
    (M : Fin m → Matroid E) : Fin (m + p) → Matroid E :=
  Fin.addCases M fun j : Fin p ↦ Matroid.freeOn {e : E | e ∈ N ∧ j.val <
    p - (@Finset.filter (Fin m) (fun i ↦ e ∈ (M i).E) (Classical.decPred _) Finset.univ).card}

/-- Definitional equality for `PaperLib.Combinatorics.freeOnExtension`. -/
theorem freeOnExtension_def (N : Finset E) (p : ℕ) {m : ℕ} (M : Fin m → Matroid E) :
    freeOnExtension N p M = Fin.addCases M fun j : Fin p ↦ Matroid.freeOn
      {e : E | e ∈ N ∧ j.val < p - (@Finset.filter (Fin m) (fun i ↦ e ∈ (M i).E)
        (Classical.decPred _) Finset.univ).card} := rfl

/-- On the original indices `Fin.castAdd p i`, `freeOnExtension N p M` equals `M i`. -/
@[simp] theorem freeOnExtension_castAdd (N : Finset E) (p : ℕ) {m : ℕ} (M : Fin m → Matroid E)
    (i : Fin m) : freeOnExtension N p M (Fin.castAdd p i) = M i := Fin.addCases_left i

/-- On the appended indices `Fin.natAdd m j`, `freeOnExtension N p M` is a `Matroid.freeOn`. -/
@[simp] theorem freeOnExtension_natAdd (N : Finset E) (p : ℕ) {m : ℕ} (M : Fin m → Matroid E)
    (j : Fin p) :
    freeOnExtension N p M (Fin.natAdd m j) = Matroid.freeOn {e : E | e ∈ N ∧ j.val < p -
      (@Finset.filter (Fin m) (fun i ↦ e ∈ (M i).E) (Classical.decPred _) Finset.univ).card} :=
  Fin.addCases_right j

/-- Every `freeOnExtension` matroid family has the same independent sets on `N` as `M`. -/
theorem matchoidIndepSet_freeOnExtension (N : Finset E) (p : ℕ) {m : ℕ} (M : Fin m → Matroid E) :
    matchoidIndepSet N (freeOnExtension N p M) = matchoidIndepSet N M := by
  ext S; simp only [mem_matchoidIndepSet_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h k ↦ by simpa only [freeOnExtension_castAdd] using h (Fin.castAdd p k), fun h k ↦ ?_⟩
  by_cases hk : k.val < m
  · exact (Fin.ext rfl : k = Fin.castAdd p ⟨k.val, hk⟩) ▸
      (freeOnExtension_castAdd N p M ⟨k.val, hk⟩).symm ▸ h ⟨k.val, hk⟩
  · have hkeq : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hkeq, freeOnExtension_natAdd, Matroid.freeOn_indep_iff]; exact Set.inter_subset_right

/-- `freeOnExtension N p M` turns any `Fin m`-indexed $p$-matchoid into an exact $p$-matchoid on
`Fin (m + p)`. -/
theorem IsPMatchoid.isExactPMatchoid_freeOnExtension {N : Finset E} {ℐ : Set (Finset E)}
    {p m : ℕ} {M : Fin m → Matroid E} (h : IsPMatchoid N ℐ p M) :
    IsExactPMatchoid N ℐ p (freeOnExtension N p M) := by
  classical
  refine ⟨fun k ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · by_cases hk : k.val < m
    · exact (Fin.ext rfl : k = Fin.castAdd p ⟨k.val, hk⟩) ▸
        (freeOnExtension_castAdd N p M ⟨k.val, hk⟩).symm ▸ h.ground_subset ⟨k.val, hk⟩
    · have hkeq : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hkeq, freeOnExtension_natAdd, Matroid.freeOn_ground]
      exact fun _ hemem ↦ Finset.mem_coe.mpr hemem.1
  · obtain ⟨i, hi⟩ := h.exists_mem_ground he
    exact ⟨Fin.castAdd p i, by simpa only [freeOnExtension_castAdd] using hi⟩
  · rw [Finset.card_filter, Fin.sum_univ_add]
    let c : ℕ := (@Finset.filter (Fin m) (fun i ↦ e ∈ (M i).E)
      (Classical.decPred _) Finset.univ).card
    have hc_le : c ≤ p := h.card_filter_le he
    have hleft : (∑ i : Fin m, if e ∈ (freeOnExtension N p M (Fin.castAdd p i)).E
        then 1 else 0) = c := by
      dsimp only [c]; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [freeOnExtension_castAdd]
    have hright : (∑ j : Fin p, if e ∈ (freeOnExtension N p M (Fin.natAdd m j)).E
        then 1 else 0) = p - c := by
      have hcongr : (∑ j : Fin p, if e ∈ (freeOnExtension N p M (Fin.natAdd m j)).E
          then 1 else 0) = ∑ j : Fin p, if j.val < p - c then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [freeOnExtension_natAdd, Matroid.freeOn_ground]
        by_cases hj : j.val < p - c
        · have hm : e ∈ {x : E | x ∈ N ∧ j.val < p - (@Finset.filter (Fin m)
              (fun i ↦ x ∈ (M i).E) (Classical.decPred _) Finset.univ).card} := ⟨he, hj⟩
          simp [hm, hj]
        · have hm : e ∉ {x : E | x ∈ N ∧ j.val < p - (@Finset.filter (Fin m)
              (fun i ↦ x ∈ (M i).E) (Classical.decPred _) Finset.univ).card} := fun h' ↦ hj h'.2
          simp [hm, hj]
      rw [hcongr, ← Finset.card_filter]
      let f : Fin (p - c) ≃ {j : Fin p // j.val < p - c} :=
        { toFun := fun k ↦ ⟨⟨k.val, by omega⟩, k.isLt⟩
          invFun := fun j ↦ ⟨j.val.val, j.property⟩
          left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      rw [← Fintype.card_subtype (fun j : Fin p ↦ j.val < p - c), ← Fintype.card_congr f,
        Fintype.card_fin]
    rw [hleft, hright]; omega
  · rw [matchoidIndepSet_freeOnExtension, h.eq_matchoidIndepSet]

/-- Every `Fin m`-indexed $p$-matchoid admits a `Fin (m + p)`-indexed exact $p$-matchoid extension
obtained by appending `p` free matroids `Matroid.freeOn`. -/
theorem IsPMatchoid.exists_exact_freeOn_extension {N : Finset E} {ℐ : Set (Finset E)}
    {p m : ℕ} {M : Fin m → Matroid E} (h : IsPMatchoid N ℐ p M) :
    ∃ M' : Fin (m + p) → Matroid E,
      (∀ i : Fin m, M' (Fin.castAdd p i) = M i) ∧ IsExactPMatchoid N ℐ p M' :=
  ⟨freeOnExtension N p M, freeOnExtension_castAdd N p M, h.isExactPMatchoid_freeOnExtension⟩

end ExactPMatchoid

/-! ### Domain models: multi-region capacity and simple-graph matchings -/

section DomainModels

section RegionCap
variable {E : Type*}

/-- Uniform-matroid realization `i ↦ Matroid.unifOn (R i : Set E) (cap i)` of a multi-region
capacity constraint. -/
@[expose] def regionCapMatroids {ι : Type*} (R : ι → Finset E) (cap : ι → ℕ) : ι → Matroid E :=
  fun i ↦ Matroid.unifOn (R i : Set E) (cap i)

/-- Definitional equality for `PaperLib.Combinatorics.regionCapMatroids`. -/
theorem regionCapMatroids_def {ι : Type*} (R : ι → Finset E) (cap : ι → ℕ) :
    regionCapMatroids R cap = fun i ↦ Matroid.unifOn (R i : Set E) (cap i) := rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.regionCapMatroids`. -/
theorem regionCapMatroids_apply {ι : Type*} (R : ι → Finset E) (cap : ι → ℕ) (i : ι) :
    regionCapMatroids R cap i = Matroid.unifOn (R i : Set E) (cap i) := rfl

/-- Ground set of each component of `PaperLib.Combinatorics.regionCapMatroids`. -/
@[simp] theorem regionCapMatroids_ground {ι : Type*} (R : ι → Finset E) (cap : ι → ℕ) (i : ι) :
    (regionCapMatroids R cap i).E = (R i : Set E) := rfl

/-- The multi-region capacity independence family `{S ⊆ N | ∀ i, (S ∩ R i).card ≤ cap i}`. -/
@[expose] def regionCapIndepFamily [DecidableEq E] (N : Finset E) {ι : Type*} (R : ι → Finset E)
    (cap : ι → ℕ) : Set (Finset E) :=
  {S : Finset E | S ⊆ N ∧ ∀ i : ι, (S ∩ R i).card ≤ cap i}

/-- Definitional equality for `PaperLib.Combinatorics.regionCapIndepFamily`. -/
theorem regionCapIndepFamily_def [DecidableEq E] (N : Finset E) {ι : Type*} (R : ι → Finset E)
    (cap : ι → ℕ) :
    regionCapIndepFamily N R cap = {S : Finset E | S ⊆ N ∧ ∀ i : ι, (S ∩ R i).card ≤ cap i} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.regionCapIndepFamily`. -/
@[grind =] theorem mem_regionCapIndepFamily_iff [DecidableEq E] {N : Finset E} {ι : Type*}
    {R : ι → Finset E} {cap : ι → ℕ} {S : Finset E} :
    S ∈ regionCapIndepFamily N R cap ↔ S ⊆ N ∧ ∀ i : ι, (S ∩ R i).card ≤ cap i := Iff.rfl

/-- `matchoidIndepSet N (regionCapMatroids R cap)` coincides with `regionCapIndepFamily N R cap`. -/
theorem matchoidIndepSet_regionCapMatroids [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) :
    matchoidIndepSet N (regionCapMatroids R cap) = regionCapIndepFamily N R cap := by
  ext S; simp only [mem_matchoidIndepSet_iff, mem_regionCapIndepFamily_iff, regionCapMatroids_apply,
    Matroid.unifOn_indep_iff, Matroid.unifOn_ground]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.coe_subset.mpr Finset.inter_subset_right, h⟩⟩

/-- A multi-region capacity constraint whose regions cover `N` with multiplicity at most `p` per
element is a $p$-matchoid. -/
theorem regionCapIndepFamily_isPMatchoid [DecidableEq E] {N : Finset E} {ι : Type*} [Fintype ι]
    {R : ι → Finset E} {cap : ι → ℕ} {p : ℕ} (hR : ∀ i, R i ⊆ N) (hcov : ∀ e ∈ N, ∃ i, e ∈ R i)
    (hdeg : ∀ e ∈ N, (@Finset.filter ι (fun i ↦ e ∈ R i)
      (Classical.decPred _) Finset.univ).card ≤ p) :
    IsPMatchoid N (regionCapIndepFamily N R cap) p (regionCapMatroids R cap) := by
  refine ⟨fun i ↦ Finset.coe_subset.mpr (hR i), fun e he ↦ hcov e he, fun e he ↦ ?_,
    (matchoidIndepSet_regionCapMatroids N R cap).symm⟩
  exact (by ext i; simp : (@Finset.filter ι (fun i ↦ e ∈ (regionCapMatroids R cap i).E)
    (Classical.decPred _) Finset.univ) =
    @Finset.filter ι (fun i ↦ e ∈ R i) (Classical.decPred _) Finset.univ) ▸ hdeg e he

/-- Every multi-region capacity constraint whose regions cover `N` with multiplicity at most `p` per
element is $p$-extendible. -/
theorem regionCapIndepFamily_isPExtendible [DecidableEq E] {N : Finset E} {ι : Type*} [Fintype ι]
    {R : ι → Finset E} {cap : ι → ℕ} {p : ℕ} (hR : ∀ i, R i ⊆ N) (hcov : ∀ e ∈ N, ∃ i, e ∈ R i)
    (hdeg : ∀ e ∈ N, (@Finset.filter ι (fun i ↦ e ∈ R i)
      (Classical.decPred _) Finset.univ).card ≤ p) :
    IsPExtendible N (regionCapIndepFamily N R cap) p :=
  (regionCapIndepFamily_isPMatchoid hR hcov hdeg).isPExtendible

/-- Full-ground uniform-plus-free matroid realization on `N` of a multi-region capacity
constraint: at each index `i`, `Matroid.unifOn ↑(N ∩ R i) (cap i)` is disjointly summed with
`Matroid.freeOn ↑(N \ R i)` so every matroid has exact ground set `(N : Set E)`. -/
@[expose] noncomputable def regionCapFullMatroids [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) : ι → Matroid E :=
  fun i ↦ (Matroid.unifOn ((N ∩ R i : Finset E) : Set E) (cap i)).disjointSum
    (Matroid.freeOn ((N \ R i : Finset E) : Set E))
    (by
      rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)

/-- Definitional equality for `PaperLib.Combinatorics.regionCapFullMatroids`. -/
theorem regionCapFullMatroids_def [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) :
    regionCapFullMatroids N R cap = fun i ↦
      (Matroid.unifOn ((N ∩ R i : Finset E) : Set E) (cap i)).disjointSum
        (Matroid.freeOn ((N \ R i : Finset E) : Set E))
        (by
          rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
          exact Set.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2) := rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.regionCapFullMatroids`. -/
theorem regionCapFullMatroids_apply [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) (i : ι) :
    regionCapFullMatroids N R cap i =
      (Matroid.unifOn ((N ∩ R i : Finset E) : Set E) (cap i)).disjointSum
        (Matroid.freeOn ((N \ R i : Finset E) : Set E))
        (by
          rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
          exact Set.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2) := rfl

/-- Ground set of each component of `PaperLib.Combinatorics.regionCapFullMatroids`. -/
@[simp] theorem regionCapFullMatroids_ground [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) (i : ι) :
    (regionCapFullMatroids N R cap i).E = (N : Set E) := by
  rw [regionCapFullMatroids_apply, Matroid.disjointSum_ground_eq, Matroid.unifOn_ground,
    Matroid.freeOn_ground, Finset.coe_inter, Finset.coe_sdiff, Set.inter_union_sdiff]

/-- Independence characterization of `PaperLib.Combinatorics.regionCapFullMatroids` on
finsets `S`. -/
theorem regionCapFullMatroids_indep_iff [DecidableEq E] {N : Finset E} {ι : Type*}
    {R : ι → Finset E} {cap : ι → ℕ} {i : ι} {S : Finset E} :
    (regionCapFullMatroids N R cap i).Indep (S : Set E) ↔ S ⊆ N ∧ (S ∩ R i).card ≤ cap i := by
  rw [regionCapFullMatroids_apply, Matroid.disjointSum_indep_iff, Matroid.unifOn_indep_iff,
    Matroid.unifOn_ground, Matroid.freeOn_indep_iff, Matroid.freeOn_ground,
    Finset.coe_inter, Finset.coe_sdiff, Set.inter_union_sdiff, Finset.coe_subset]
  simp only [Set.inter_subset_right, true_and]
  constructor
  · rintro ⟨hcard, hsub⟩
    have hinter : ((S : Set E) ∩ ((N : Set E) ∩ (R i : Set E))) =
        ((S ∩ R i : Finset E) : Set E) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter]
      exact ⟨fun ⟨hxS, _, hxR⟩ ↦ ⟨hxS, hxR⟩, fun ⟨hxS, hxR⟩ ↦ ⟨hxS, hsub hxS, hxR⟩⟩
    rw [hinter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hcard
    exact ⟨hsub, hcard⟩
  · rintro ⟨hsub, hcard⟩
    have hinter : ((S : Set E) ∩ ((N : Set E) ∩ (R i : Set E))) =
        ((S ∩ R i : Finset E) : Set E) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter]
      exact ⟨fun ⟨hxS, _, hxR⟩ ↦ ⟨hxS, hxR⟩, fun ⟨hxS, hxR⟩ ↦ ⟨hxS, hsub hxS, hxR⟩⟩
    refine ⟨?_, hsub⟩
    rw [hinter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact hcard

/-- `matchoidIndepSet N (regionCapFullMatroids N R cap)` coincides with
`regionCapIndepFamily N R cap`. -/
theorem matchoidIndepSet_regionCapFullMatroids [DecidableEq E] (N : Finset E) {ι : Type*}
    (R : ι → Finset E) (cap : ι → ℕ) :
    matchoidIndepSet N (regionCapFullMatroids N R cap) = regionCapIndepFamily N R cap := by
  ext S; simp only [mem_matchoidIndepSet_iff, mem_regionCapIndepFamily_iff]
  refine and_congr_right fun hSN ↦ forall_congr' fun i ↦ ?_
  rw [regionCapFullMatroids_ground, Set.inter_eq_left.mpr (Finset.coe_subset.mpr hSN),
    regionCapFullMatroids_indep_iff, and_iff_right hSN]

/-- Any `Fin p`-indexed multi-region capacity constraint on `N` (with arbitrary regions `R i`,
without covering or subset hypotheses) is a `p`-matroid intersection witnessed by
`regionCapFullMatroids N R cap`. -/
theorem regionCapIndepFamily_isMatroidIntersection [DecidableEq E] (N : Finset E) {p : ℕ}
    (R : Fin p → Finset E) (cap : Fin p → ℕ) :
    IsMatroidIntersection N (regionCapIndepFamily N R cap) p (regionCapFullMatroids N R cap) :=
  ⟨fun i ↦ regionCapFullMatroids_ground N R cap i,
    (matchoidIndepSet_regionCapFullMatroids N R cap).symm⟩

/-- Any `Fin p`-indexed multi-region capacity constraint on `N` is an exact `p`-matchoid
witnessed by `regionCapFullMatroids N R cap` whenever `0 < p ∨ N = ∅`. -/
theorem regionCapIndepFamily_isExactPMatchoid_fin [DecidableEq E] (N : Finset E) {p : ℕ}
    (R : Fin p → Finset E) (cap : Fin p → ℕ) (hp : 0 < p ∨ N = ∅) :
    IsExactPMatchoid N (regionCapIndepFamily N R cap) p (regionCapFullMatroids N R cap) :=
  (regionCapIndepFamily_isMatroidIntersection N R cap).isExactPMatchoid hp

/-- Any `Fin p`-indexed multi-region capacity constraint on `N` is a `p`-matchoid witnessed by
`regionCapFullMatroids N R cap` whenever `0 < p ∨ N = ∅`. -/
theorem regionCapIndepFamily_isPMatchoid_fin [DecidableEq E] (N : Finset E) {p : ℕ}
    (R : Fin p → Finset E) (cap : Fin p → ℕ) (hp : 0 < p ∨ N = ∅) :
    IsPMatchoid N (regionCapIndepFamily N R cap) p (regionCapFullMatroids N R cap) :=
  (regionCapIndepFamily_isMatroidIntersection N R cap).isPMatchoid hp

/-- Any `Fin p`-indexed multi-region capacity constraint on `N` is `p`-extendible (for all `p`,
with no covering or subset hypotheses on `R`). -/
theorem regionCapIndepFamily_isPExtendible_fin [DecidableEq E] (N : Finset E) {p : ℕ}
    (R : Fin p → Finset E) (cap : Fin p → ℕ) :
    IsPExtendible N (regionCapIndepFamily N R cap) p :=
  (regionCapIndepFamily_isMatroidIntersection N R cap).isPExtendible

/-- Free-matroid padding of `regionCapMatroids R cap` on `Option ι`: `none` maps to
`Matroid.freeOn ↑(N \ Finset.univ.biUnion R)` to cover uncovered ground elements, and `some i`
maps to `regionCapMatroids R cap i`. -/
@[expose] def regionCapPaddedMatroids [DecidableEq E] (N : Finset E) {ι : Type*} [Fintype ι]
    (R : ι → Finset E) (cap : ι → ℕ) : Option ι → Matroid E :=
  fun k ↦ Option.elim k
    (Matroid.freeOn ((N \ Finset.univ.biUnion R : Finset E) : Set E))
    (regionCapMatroids R cap)

/-- Definitional equality for `PaperLib.Combinatorics.regionCapPaddedMatroids`. -/
theorem regionCapPaddedMatroids_def [DecidableEq E] (N : Finset E) {ι : Type*} [Fintype ι]
    (R : ι → Finset E) (cap : ι → ℕ) :
    regionCapPaddedMatroids N R cap = fun k ↦ Option.elim k
      (Matroid.freeOn ((N \ Finset.univ.biUnion R : Finset E) : Set E))
      (regionCapMatroids R cap) := rfl

/-- Evaluation of `PaperLib.Combinatorics.regionCapPaddedMatroids` at `none`. -/
@[simp] theorem regionCapPaddedMatroids_none [DecidableEq E] (N : Finset E) {ι : Type*}
    [Fintype ι] (R : ι → Finset E) (cap : ι → ℕ) :
    regionCapPaddedMatroids N R cap none =
      Matroid.freeOn ((N \ Finset.univ.biUnion R : Finset E) : Set E) := rfl

/-- Evaluation of `PaperLib.Combinatorics.regionCapPaddedMatroids` at `some i`. -/
@[simp] theorem regionCapPaddedMatroids_some [DecidableEq E] (N : Finset E) {ι : Type*}
    [Fintype ι] (R : ι → Finset E) (cap : ι → ℕ) (i : ι) :
    regionCapPaddedMatroids N R cap (some i) = regionCapMatroids R cap i := rfl

/-- `matchoidIndepSet N (regionCapPaddedMatroids N R cap)` coincides with
`regionCapIndepFamily N R cap`. -/
theorem matchoidIndepSet_regionCapPaddedMatroids [DecidableEq E] (N : Finset E) {ι : Type*}
    [Fintype ι] (R : ι → Finset E) (cap : ι → ℕ) :
    matchoidIndepSet N (regionCapPaddedMatroids N R cap) = regionCapIndepFamily N R cap := by
  rw [← matchoidIndepSet_regionCapMatroids N R cap]
  ext S; simp only [mem_matchoidIndepSet_iff, Option.forall]
  refine and_congr_right fun _ ↦ and_iff_right ?_
  rw [regionCapPaddedMatroids_none, Matroid.freeOn_indep_iff, Matroid.freeOn_ground]
  exact Set.inter_subset_right

/-- Dropping the covering hypothesis: any multi-region capacity constraint whose regions satisfy
`R i ⊆ N` and cover each `e ∈ N` at most `p` times is a `p`-matchoid witnessed by
`regionCapPaddedMatroids N R cap`, provided `0 < p ∨ N = ∅`. -/
theorem regionCapIndepFamily_isPMatchoid_of_pos [DecidableEq E] {N : Finset E} {ι : Type*}
    [Fintype ι] {R : ι → Finset E} {cap : ι → ℕ} {p : ℕ} (hR : ∀ i, R i ⊆ N)
    (hp : 0 < p ∨ N = ∅) (hdeg : ∀ e ∈ N, (@Finset.filter ι (fun i ↦ e ∈ R i)
      (Classical.decPred _) Finset.univ).card ≤ p) :
    IsPMatchoid N (regionCapIndepFamily N R cap) p (regionCapPaddedMatroids N R cap) := by
  classical
  refine ⟨?_, fun e he ↦ ?_, fun e he ↦ ?_, (matchoidIndepSet_regionCapPaddedMatroids N R cap).symm⟩
  · rintro (_ | i)
    · rw [regionCapPaddedMatroids_none, Matroid.freeOn_ground]
      exact Finset.coe_subset.mpr Finset.sdiff_subset
    · rw [regionCapPaddedMatroids_some, regionCapMatroids_ground]
      exact Finset.coe_subset.mpr (hR i)
  · by_cases heU : e ∈ Finset.univ.biUnion R
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp heU
      exact ⟨some i, by
        simpa only [regionCapPaddedMatroids_some, regionCapMatroids_ground, Finset.mem_coe]
          using hi⟩
    · refine ⟨none, ?_⟩
      rw [regionCapPaddedMatroids_none, Matroid.freeOn_ground, Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨he, heU⟩
  · rw [Finset.card_filter, Fintype.sum_option]
    by_cases heU : e ∈ Finset.univ.biUnion R
    · have hnone : e ∉ (regionCapPaddedMatroids N R cap none).E := by
        rw [regionCapPaddedMatroids_none, Matroid.freeOn_ground, Finset.mem_coe, Finset.mem_sdiff]
        exact fun h ↦ h.2 heU
      have hsome :
          (∑ i : ι, if e ∈ (regionCapPaddedMatroids N R cap (some i)).E then 1 else 0) =
            (@Finset.filter ι (fun i ↦ e ∈ R i) (Classical.decPred _) Finset.univ).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hiR : e ∈ R i <;> simp [hiR]
      simp only [hnone, ↓reduceIte, zero_add, hsome]
      exact hdeg e he
    · have hsome0 :
          (∑ i : ι, if e ∈ (regionCapPaddedMatroids N R cap (some i)).E then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : e ∉ R i := fun hmem ↦ heU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
        simp [hi]
      rw [hsome0, add_zero]
      rcases hp with hp | rfl
      · split_ifs <;> omega
      · exact absurd he (Finset.notMem_empty e)

/-- Dropping the covering hypothesis: any multi-region capacity constraint whose regions satisfy
`R i ⊆ N` and cover each `e ∈ N` at most `p` times is `p`-extendible whenever `0 < p ∨ N = ∅`. -/
theorem regionCapIndepFamily_isPExtendible_of_pos [DecidableEq E] {N : Finset E} {ι : Type*}
    [Fintype ι] {R : ι → Finset E} {cap : ι → ℕ} {p : ℕ} (hR : ∀ i, R i ⊆ N)
    (hp : 0 < p ∨ N = ∅) (hdeg : ∀ e ∈ N, (@Finset.filter ι (fun i ↦ e ∈ R i)
      (Classical.decPred _) Finset.univ).card ≤ p) :
    IsPExtendible N (regionCapIndepFamily N R cap) p :=
  (regionCapIndepFamily_isPMatchoid_of_pos hR hp hdeg).isPExtendible

end RegionCap

section GraphMatching
variable {V : Type*}

/-- The vertex-star rank-`1` uniform matroids of a simple graph `G` on `Sym2 V`: at each vertex
`v : V`, at most one incident edge may be chosen. -/
@[expose] def matchingStarMatroids (G : SimpleGraph V) : V → Matroid (Sym2 V) :=
  fun v ↦ Matroid.unifOn (G.incidenceSet v) 1

/-- Definitional equality for `PaperLib.Combinatorics.matchingStarMatroids`. -/
theorem matchingStarMatroids_def (G : SimpleGraph V) :
    matchingStarMatroids G = fun v ↦ Matroid.unifOn (G.incidenceSet v) 1 := rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.matchingStarMatroids`. -/
theorem matchingStarMatroids_apply (G : SimpleGraph V) (v : V) :
    matchingStarMatroids G v = Matroid.unifOn (G.incidenceSet v) 1 := rfl

/-- Ground set of `PaperLib.Combinatorics.matchingStarMatroids G v`. -/
@[simp] theorem matchingStarMatroids_ground (G : SimpleGraph V) (v : V) :
    (matchingStarMatroids G v).E = G.incidenceSet v := rfl

/-- The matching independence family of a finite simple graph `G`: subsets `M ⊆ G.edgeFinset`
containing at most one edge incident to each vertex `v : V`. -/
@[expose] def matchingMatchoid (G : SimpleGraph V) [Fintype G.edgeSet] : Set (Finset (Sym2 V)) :=
  matchoidIndepSet G.edgeFinset (matchingStarMatroids G)

/-- Definitional equality for `PaperLib.Combinatorics.matchingMatchoid`. -/
theorem matchingMatchoid_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingMatchoid G = matchoidIndepSet G.edgeFinset (matchingStarMatroids G) := rfl

/-- Membership characterization for `PaperLib.Combinatorics.matchingMatchoid`. -/
@[grind =] theorem mem_matchingMatchoid_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset (Sym2 V)} : M ∈ matchingMatchoid G ↔
      M ⊆ G.edgeFinset ∧ ∀ v : V, ((M : Set (Sym2 V)) ∩ G.incidenceSet v).encard ≤ 1 := by
  rw [matchingMatchoid_def, mem_matchoidIndepSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [matchingStarMatroids_apply, Matroid.unifOn_indep_iff, Matroid.unifOn_ground,
    Nat.cast_one, and_iff_right Set.inter_subset_right]

/-- Finite-cardinality characterization of `PaperLib.Combinatorics.matchingMatchoid` using
`G.incidenceFinset`. -/
theorem mem_matchingMatchoid_iff_card [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [∀ v, Fintype (G.incidenceSet v)] {M : Finset (Sym2 V)} :
    M ∈ matchingMatchoid G ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, (M ∩ G.incidenceFinset v).card ≤ 1 := by
  rw [mem_matchingMatchoid_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun v ↦ by
    rw [← G.coe_incidenceFinset v, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
      ← Nat.cast_one, Nat.cast_le]

/-- Degree-`≤ 1` characterization of `PaperLib.Combinatorics.matchingMatchoid` via
`SimpleGraph.fromEdgeSet`. -/
theorem mem_matchingMatchoid_iff_degree_le_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset (Sym2 V)}
    [∀ v, Fintype ((SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).neighborSet v)] :
    M ∈ matchingMatchoid G ↔
      M ⊆ G.edgeFinset ∧ ∀ v : V, (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).degree v ≤ 1 := by
  rw [mem_matchingMatchoid_iff]
  refine and_congr_right fun hMG ↦ forall_congr' fun v ↦ ?_
  have hinc : (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).incidenceSet v =
      (M : Set (Sym2 V)) ∩ G.incidenceSet v := by
    ext e; simp only [SimpleGraph.incidenceSet, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨⟨heM, _⟩, hve⟩ ↦ ⟨heM, G.mem_edgeFinset.mp (hMG heM), hve⟩,
      fun ⟨heM, heG, hve⟩ ↦ ⟨⟨heM, G.not_isDiag_of_mem_edgeSet heG⟩, hve⟩⟩
  rw [← Nat.cast_one, ← Nat.cast_le (α := ℕ∞), ← SimpleGraph.encard_incidenceSet, hinc]

/-- On any finite simple graph `G`, `matchingMatchoid G` is an exact `2`-matchoid. -/
theorem matchingMatchoid_isExactTwoMatchoid [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsExactPMatchoid G.edgeFinset (matchingMatchoid G) 2 (matchingStarMatroids G) := by
  classical
  refine isExactPMatchoid_of_pos (by decide) (fun v ↦ ?_) (fun e he ↦ ?_) (matchingMatchoid_def G)
  · rw [matchingStarMatroids_ground, G.coe_edgeFinset]; exact G.incidenceSet_subset v
  · have hfilt : (@Finset.filter V (fun v ↦ e ∈ (matchingStarMatroids G v).E)
        (Classical.decPred _) Finset.univ) = e.toFinset := by
      ext v; rw [@Finset.mem_filter _ _ (Classical.decPred _), matchingStarMatroids_ground,
        SimpleGraph.incidenceSet, Set.mem_ofPred_eq, Sym2.mem_toFinset]
      exact ⟨fun ⟨_, _, hve⟩ ↦ hve, fun hve ↦ ⟨Finset.mem_univ v, G.mem_edgeFinset.mp he, hve⟩⟩
    exact hfilt ▸ G.card_toFinset_mem_edgeFinset ⟨e, he⟩

/-- On any finite simple graph `G`, `matchingMatchoid G` is a `2`-matchoid. -/
theorem matchingMatchoid_isTwoMatchoid [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsPMatchoid G.edgeFinset (matchingMatchoid G) 2 (matchingStarMatroids G) :=
  (matchingMatchoid_isExactTwoMatchoid G).isPMatchoid

/-- On any finite simple graph `G`, `matchingMatchoid G` is `2`-extendible. -/
theorem matchingMatchoid_isTwoExtendible [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : IsPExtendible G.edgeFinset (matchingMatchoid G) 2 := by
  let _ := Fintype.ofFinite V; exact (matchingMatchoid_isTwoMatchoid G).isPExtendible

end GraphMatching

end DomainModels

/-! ### Strictness separation and non-vacuity witnesses -/

section Witnesses

/-- The five rank-`1` vertex-star uniform matroids on `Fin 5` corresponding to `C₅`. -/
@[expose] def cycleFiveMatroids : Fin 5 → Matroid (Fin 5) :=
  fun i ↦ Matroid.unifOn ({i, i + 1} : Set (Fin 5)) 1

/-- Definitional equality for `PaperLib.Combinatorics.cycleFiveMatroids`. -/
theorem cycleFiveMatroids_def :
    cycleFiveMatroids = fun i : Fin 5 ↦ Matroid.unifOn ({i, i + 1} : Set (Fin 5)) 1 := rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.cycleFiveMatroids`. -/
theorem cycleFiveMatroids_apply (i : Fin 5) :
    cycleFiveMatroids i = Matroid.unifOn ({i, i + 1} : Set (Fin 5)) 1 := rfl

/-- The $C_5$ matching independence family on `Fin 5` induced by `cycleFiveMatroids`. -/
@[expose] def cycleFiveMatchingFamily : Set (Finset (Fin 5)) :=
  matchoidIndepSet Finset.univ cycleFiveMatroids

/-- Definitional equality for `PaperLib.Combinatorics.cycleFiveMatchingFamily`. -/
theorem cycleFiveMatchingFamily_def :
    cycleFiveMatchingFamily = matchoidIndepSet Finset.univ cycleFiveMatroids := rfl

/-- Membership characterization for `PaperLib.Combinatorics.cycleFiveMatchingFamily`. -/
@[grind =] theorem mem_cycleFiveMatchingFamily_iff {S : Finset (Fin 5)} :
    S ∈ cycleFiveMatchingFamily ↔ ∀ i : Fin 5, (S ∩ {i, i + 1}).card ≤ 1 := by
  rw [cycleFiveMatchingFamily_def, mem_matchoidIndepSet_iff, and_iff_right (Finset.subset_univ S)]
  refine forall_congr' fun i ↦ ?_
  rw [cycleFiveMatroids_apply, Matroid.unifOn_indep_iff, Matroid.unifOn_ground]
  have hcoe : ((S : Set (Fin 5)) ∩ ({i, i + 1} : Set (Fin 5))) =
      ((S ∩ ({i, i + 1} : Finset (Fin 5)) : Finset (Fin 5)) : Set (Fin 5)) := by ext x; simp
  rw [hcoe, Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_one, Nat.cast_le]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨(Finset.coe_subset.mpr Finset.inter_subset_right).trans (by simp), h⟩⟩

/-- `cycleFiveMatchingFamily` is an exact `2`-matchoid on `Fin 5`. -/
theorem cycleFiveMatchingFamily_isExactTwoMatchoid :
    IsExactPMatchoid Finset.univ cycleFiveMatchingFamily 2 cycleFiveMatroids := by
  classical
  refine isExactPMatchoid_of_pos (by decide) (fun i _ _ ↦ Finset.mem_univ _) (fun e _ ↦ ?_)
    cycleFiveMatchingFamily_def
  have hfilt : (@Finset.filter (Fin 5) (fun i ↦ e ∈ (cycleFiveMatroids i).E)
      (Classical.decPred _) Finset.univ) = {e, e - 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleFiveMatroids_apply,
      Matroid.unifOn_ground, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm (a := e), eq_comm (a := e) (b := i + 1), eq_sub_iff_add_eq]
  rw [hfilt, Finset.card_pair (by fin_cases e <;> decide)]

/-- `cycleFiveMatchingFamily` is a `2`-matchoid on `Fin 5`. -/
theorem cycleFiveMatchingFamily_isTwoMatchoid :
    IsPMatchoid Finset.univ cycleFiveMatchingFamily 2 cycleFiveMatroids :=
  cycleFiveMatchingFamily_isExactTwoMatchoid.isPMatchoid

private lemma pair_add_two_mem_cycleFiveMatchingFamily (i : Fin 5) :
    ({i, i + 2} : Finset (Fin 5)) ∈ cycleFiveMatchingFamily := by
  rw [mem_cycleFiveMatchingFamily_iff]; intro j
  by_contra! hgt
  have hle2 := (Finset.card_le_card (Finset.inter_subset_left (s₁ := ({i, i + 2} : Finset (Fin 5)))
    (s₂ := {j, j + 1}))).trans Finset.card_le_two
  have heq : ({i, i + 2} ∩ ({j, j + 1} : Finset (Fin 5))) = {i, i + 2} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [Finset.card_pair (by fin_cases i <;> decide)]; omega)
  have hsub : ({i, i + 2} : Finset (Fin 5)) ⊆ {j, j + 1} := heq ▸ Finset.inter_subset_right
  have hi := hsub (Finset.mem_insert_self i _)
  have hi2 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  fin_cases i <;> fin_cases j <;> simp_all

/-- `cycleFiveMatchingFamily` is NOT a `2`-matroid intersection for ANY pair of matroids
`K : Fin 2 → Matroid (Fin 5)`. -/
theorem cycleFiveMatchingFamily_not_isMatroidIntersection (K : Fin 2 → Matroid (Fin 5)) :
    ¬ IsMatroidIntersection Finset.univ cycleFiveMatchingFamily 2 K := by
  classical
  intro hK
  have hnot_succ : ∀ i : Fin 5, ({i, i + 1} : Finset (Fin 5)) ∉ cycleFiveMatchingFamily := by
    intro i hmem
    have hle := (mem_cycleFiveMatchingFamily_iff.mp hmem) i
    rw [Finset.inter_self, Finset.card_pair (by fin_cases i <;> decide)] at hle; omega
  have h01 : ∀ i : Fin 5, ¬ (K 0).Indep (({i, i + 1} : Finset (Fin 5)) : Set (Fin 5)) ∨
      ¬ (K 1).Indep (({i, i + 1} : Finset (Fin 5)) : Set (Fin 5)) := fun i ↦ by
    by_contra! hboth
    exact hnot_succ i ((hK.mem_iff).mpr ⟨Finset.subset_univ _, fun j ↦ by
      fin_cases j; exacts [hboth.1, hboth.2]⟩)
  let c : Fin 5 → Bool := fun i ↦
    if (K 0).Indep (({i, i + 1} : Finset (Fin 5)) : Set (Fin 5)) then false else true
  have hex_adj : ∃ i : Fin 5, c i = c (i + 1) := by
    by_contra! hne; have h0 := hne 0; have h1 := hne 1; have h2 := hne 2; have h3 := hne 3
    have h4 : c 4 ≠ c 0 := by simpa using hne 4
    cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
      cases hc3 : c 3 <;> cases hc4 : c 4 <;> simp_all
  obtain ⟨i, hci⟩ := hex_adj
  have hsingle : ∀ (j : Fin 2) (e : Fin 5), (K j).Indep ({e} : Set (Fin 5)) := fun j e ↦ by
    have hmem : ({e} : Finset (Fin 5)) ∈ cycleFiveMatchingFamily :=
      mem_cycleFiveMatchingFamily_iff.mpr fun _ ↦
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    simpa only [Finset.coe_singleton] using ((hK.mem_iff).mp hmem).2 j
  have hpair_bad : ∀ (j : Fin 2) (a b : Fin 5), a ≠ b →
      ¬ (K j).Indep (({a, b} : Finset (Fin 5)) : Set (Fin 5)) →
      b ∈ (K j).closure ({a} : Set (Fin 5)) := fun j a b hab hdep ↦
    ((hsingle j a).mem_closure_iff_of_notMem (Set.notMem_singleton_iff.mpr hab.symm)).mpr
      ⟨by simpa only [Finset.coe_insert, Finset.coe_singleton, Set.pair_comm] using hdep,
        by rw [hK.ground_eq j, Finset.coe_univ]; exact Set.subset_univ _⟩
  have hsame : ∃ j : Fin 2, ¬ (K j).Indep (({i, i + 1} : Finset (Fin 5)) : Set (Fin 5)) ∧
      ¬ (K j).Indep (({i + 1, i + 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    have h2eq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    by_cases h0i : (K 0).Indep (({i, i + 1} : Finset (Fin 5)) : Set (Fin 5))
    · have hci1 : c (i + 1) = false := hci.symm.trans (by simp only [c, h0i, ↓reduceIte])
      have h0i1 : (K 0).Indep (({i + 1, i + 1 + 1} : Finset (Fin 5)) : Set (Fin 5)) := by
        dsimp only [c] at hci1; split_ifs at hci1 with h; exact h
      exact ⟨1, (h01 i).resolve_left (not_not.mpr h0i),
        h2eq ▸ (h01 (i + 1)).resolve_left (not_not.mpr h0i1)⟩
    · have hci1 : c (i + 1) = true := hci.symm.trans (by simp only [c, h0i, ↓reduceIte])
      have h0i1 : ¬ (K 0).Indep (({i + 1, i + 1 + 1} : Finset (Fin 5)) : Set (Fin 5)) := by
        dsimp only [c] at hci1; split_ifs at hci1 with h; exact h
      exact ⟨0, h0i, h2eq ▸ h0i1⟩
  obtain ⟨j, hbad1, hbad2⟩ := hsame
  have h2cl' := (K j).closure_subset_closure_of_subset_closure
    (Set.singleton_subset_iff.mpr (hpair_bad j i (i + 1) (by fin_cases i <;> decide) hbad1))
    (hpair_bad j (i + 1) (i + 2) (by fin_cases i <;> decide) hbad2)
  have hind02 := ((hK.mem_iff).mp (pair_add_two_mem_cycleFiveMatchingFamily i)).2 j
  exact ((hsingle j i).notMem_closure_iff_of_notMem
    (Set.notMem_singleton_iff.mpr (by fin_cases i <;> decide : i + 2 ≠ i))).mpr (by
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.pair_comm] using hind02) h2cl'

private def knapsackWitnessFinFour : Set (Finset (Fin 4)) :=
  knapsackIndepFamily Finset.univ (![2, 1, 1, 1] : Fin 4 → ℝ) 2

private lemma mem_knapsackWitnessFinFour_iff {S : Finset (Fin 4)} :
    S ∈ knapsackWitnessFinFour ↔ ∑ e ∈ S, (![2, 1, 1, 1] : Fin 4 → ℝ) e ≤ 2 := by
  rw [knapsackWitnessFinFour, mem_knapsackIndepFamily_iff, and_iff_right (Finset.subset_univ S)]

private lemma knapsackWitnessFinFour_isTwoExtendible :
    IsPExtendible (Finset.univ : Finset (Fin 4)) knapsackWitnessFinFour 2 :=
  knapsack_isPExtendible (by norm_num) (p := 2) fun e _ ↦ by fin_cases e <;> norm_num

private lemma singleton_mem_knapsackWitnessFinFour (e : Fin 4) :
    ({e} : Finset (Fin 4)) ∈ knapsackWitnessFinFour := by
  rw [mem_knapsackWitnessFinFour_iff, Finset.sum_singleton]; fin_cases e <;> norm_num

private lemma pair_zero_notMem_knapsackWitnessFinFour {x : Fin 4} (hx : x ≠ 0) :
    ({0, x} : Finset (Fin 4)) ∉ knapsackWitnessFinFour := by
  rw [mem_knapsackWitnessFinFour_iff, Finset.sum_pair hx.symm]
  fin_cases x <;> first | exact absurd rfl hx | norm_num

private lemma pair_nonzero_mem_knapsackWitnessFinFour {x y : Fin 4} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : ({x, y} : Finset (Fin 4)) ∈ knapsackWitnessFinFour := by
  rw [mem_knapsackWitnessFinFour_iff, Finset.sum_pair hxy]
  fin_cases x <;> fin_cases y <;> first
    | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hxy | norm_num

private lemma knapsackWitnessFinFour_not_isPMatchoid {ι : Type*} [Fintype ι]
    (M : ι → Matroid (Fin 4)) :
    ¬ IsPMatchoid (Finset.univ : Finset (Fin 4)) knapsackWitnessFinFour 2 M := by
  classical
  intro hM
  obtain ⟨i₀, -⟩ := hM.exists_mem_ground (Finset.mem_univ 0)
  let I₀ : Finset ι :=
    @Finset.filter ι (fun i ↦ (0 : Fin 4) ∈ (M i).E) (Classical.decPred _) Finset.univ
  have hI₀_card : I₀.card ≤ 2 := hM.card_filter_le (Finset.mem_univ 0)
  have hex_bad : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), ∃ i : ι,
      (0 : Fin 4) ∈ (M i).E ∧ x ∈ (M i).E ∧
      ¬ (M i).Indep (({0, x} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx
    have hx0 : x ≠ 0 := by fin_cases x <;> simp_all
    have hnot : ({0, x} : Finset (Fin 4)) ∉ matchoidIndepSet Finset.univ M :=
      hM.eq_matchoidIndepSet ▸ pair_zero_notMem_knapsackWitnessFinFour hx0
    rw [mem_matchoidIndepSet_iff] at hnot
    have hnot' : ¬ ∀ i : ι, (M i).Indep ((({0, x} : Finset (Fin 4)) : Set (Fin 4)) ∩ (M i).E) :=
      fun h ↦ hnot ⟨Finset.subset_univ _, h⟩
    push Not at hnot'
    obtain ⟨i, hi⟩ := hnot'
    have h0x_ind : ∀ y : Fin 4, ({y} : Finset (Fin 4)) ∈ matchoidIndepSet Finset.univ M :=
      fun y ↦ hM.eq_matchoidIndepSet ▸ singleton_mem_knapsackWitnessFinFour y
    have hinter_drop : ∀ (a b : Fin 4), a ∉ (M i).E →
        (({a, b} : Finset (Fin 4)) : Set (Fin 4)) ∩ (M i).E =
          (({b} : Finset (Fin 4)) : Set (Fin 4)) ∩ (M i).E := fun a b ha ↦ by
      ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hzE⟩ ↦ ⟨hz.elim (fun h ↦ (ha (h ▸ hzE)).elim) id, hzE⟩,
        fun ⟨hz, hzE⟩ ↦ ⟨.inr hz, hzE⟩⟩
    have h0E : (0 : Fin 4) ∈ (M i).E := by_contra fun h0not ↦
      hi ((hinter_drop 0 x h0not) ▸ ((mem_matchoidIndepSet_iff.mp (h0x_ind x)).2 i))
    have hxE : x ∈ (M i).E := by_contra fun hxnot ↦
      hi (Finset.pair_comm 0 x ▸ (hinter_drop x 0 hxnot) ▸
        ((mem_matchoidIndepSet_iff.mp (h0x_ind 0)).2 i))
    exact ⟨i, h0E, hxE, fun hind ↦ hi (hind.subset Set.inter_subset_left)⟩
  let f : Fin 4 → ι := fun x ↦
    if hx : x ∈ ({1, 2, 3} : Finset (Fin 4)) then (hex_bad x hx).choose else i₀
  have hf_spec : ∀ x (hx : x ∈ ({1, 2, 3} : Finset (Fin 4))),
      (0 : Fin 4) ∈ (M (f x)).E ∧ x ∈ (M (f x)).E ∧
        ¬ (M (f x)).Indep (({0, x} : Finset (Fin 4)) : Set (Fin 4)) := fun x hx ↦
    (by simp only [f, hx, ↓reduceDIte] : f x = (hex_bad x hx).choose) ▸ (hex_bad x hx).choose_spec
  have hlt : I₀.card < ({1, 2, 3} : Finset (Fin 4)).card := by
    have hcard3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    omega
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_spec x hx).1⟩)
  let N : Matroid (Fin 4) := M (f x)
  have hx0 : x ≠ 0 := by fin_cases x <;> simp_all
  have hy0 : y ≠ 0 := by fin_cases y <;> simp_all
  obtain ⟨h0E, hxE, h0x_not⟩ := hf_spec x hx
  obtain ⟨-, hyE, h0y_not⟩ := hf_spec y hy
  have hyE' : y ∈ N.E := by dsimp only [N]; rw [hfxy]; exact hyE
  have h0x_not' : ¬ N.Indep ({0, x} : Set (Fin 4)) := by
    simpa only [N, Finset.coe_insert, Finset.coe_singleton] using h0x_not
  have h0y_not' : ¬ N.Indep ({0, y} : Set (Fin 4)) := by
    simpa only [N, hfxy, Finset.coe_insert, Finset.coe_singleton] using h0y_not
  have h0_ind : N.Indep ({0} : Set (Fin 4)) := by
    have hinter : (({0} : Finset (Fin 4)) : Set (Fin 4)) ∩ N.E = {0} := by
      rw [Finset.coe_singleton]; exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h0E)
    exact hinter ▸ ((mem_matchoidIndepSet_iff.mp
      (hM.eq_matchoidIndepSet ▸ singleton_mem_knapsackWitnessFinFour 0)).2 (f x))
  have hxy_ind : N.Indep ({x, y} : Set (Fin 4)) := by
    have hinter : (({x, y} : Finset (Fin 4)) : Set (Fin 4)) ∩ N.E = {x, y} := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact Set.inter_eq_left.mpr (Set.insert_subset hxE (Set.singleton_subset_iff.mpr hyE'))
    exact hinter ▸ ((mem_matchoidIndepSet_iff.mp
      (hM.eq_matchoidIndepSet ▸ pair_nonzero_mem_knapsackWitnessFinFour hx0 hy0 hxy)).2 (f x))
  have hrk_le_one : ∀ z : Fin 4, z ≠ 0 → z ∈ N.E → ¬ N.Indep ({0, z} : Set (Fin 4)) →
      N.rk ({0, z} : Set (Fin 4)) ≤ 1 := fun z hz0 hzE hnot ↦ by
    obtain ⟨B, hB⟩ := N.exists_isBasis ({0, z} : Set (Fin 4))
      (Set.insert_subset h0E (Set.singleton_subset_iff.mpr hzE))
    rw [hB.rk_eq_ncard]; by_contra! hgt
    exact hnot (Set.eq_of_subset_of_ncard_le hB.subset
      (by rw [Set.ncard_pair hz0.symm]; omega) (Set.toFinite _) ▸ hB.indep)
  have hrk0x := hrk_le_one x hx0 hxE h0x_not'
  have hrk0y := hrk_le_one y hy0 hyE' h0y_not'
  have hsubmod := Matroid.rk_inter_add_rk_union_le
    (N.isRkFinite_of_finite (Set.toFinite ({0, x} : Set (Fin 4))))
    (N.isRkFinite_of_finite (Set.toFinite ({0, y} : Set (Fin 4))))
  have hrk0 : 1 ≤ N.rk (({0, x} : Set (Fin 4)) ∩ {0, y}) :=
    (by rw [h0_ind.rk_eq_ncard, Set.ncard_singleton] : N.rk ({0} : Set (Fin 4)) = 1) ▸
      Matroid.rk_mono_of_isRkFinite (N.isRkFinite_of_finite (Set.toFinite _))
        (Set.subset_inter (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  have hrkxy : 2 ≤ N.rk (({0, x} : Set (Fin 4)) ∪ {0, y}) :=
    (by rw [hxy_ind.rk_eq_ncard, Set.ncard_pair hxy] : N.rk ({x, y} : Set (Fin 4)) = 2) ▸
      Matroid.rk_mono_of_isRkFinite (N.isRkFinite_of_finite (Set.toFinite _))
        (Set.insert_subset (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Set.singleton_subset_iff.mpr
            (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  omega

/-- Strict separation between `2`-extendible systems and `2`-matchoids: on `Fin 4`, the knapsack
system with weights `![2, 1, 1, 1]` and capacity `2` is `2`-extendible, yet is not a `2`-matchoid
for ANY finite family of matroids `M : ι → Matroid (Fin 4)`. -/
theorem exists_isPExtendible_not_isPMatchoid.{u} :
    ∃ (N : Finset (Fin 4)) (ℐ : Set (Finset (Fin 4))),
      IsPExtendible N ℐ 2 ∧
        ∀ {ι : Type u} [Fintype ι] (M : ι → Matroid (Fin 4)), ¬ IsPMatchoid N ℐ 2 M :=
  ⟨Finset.univ, knapsackWitnessFinFour, knapsackWitnessFinFour_isTwoExtendible,
    fun M ↦ knapsackWitnessFinFour_not_isPMatchoid M⟩

/-- Non-vacuity witness for `IsPMatchoid`, `IsExactPMatchoid`, and `IsMatroidIntersection`. -/
theorem exists_isPMatchoid {E : Type*} [Nontrivial E] :
    ∃ (N : Finset E) (ℐ : Set (Finset E)) (M : Fin 1 → Matroid E),
      IsMatroidIntersection N ℐ 1 M ∧ IsExactPMatchoid N ℐ 1 M ∧ IsPMatchoid N ℐ 1 M := by
  classical
  obtain ⟨a, b, _⟩ := exists_pair_ne E
  let N : Finset E := {a, b}; let M : Fin 1 → Matroid E := fun _ ↦ Matroid.freeOn (N : Set E)
  have hinter : IsMatroidIntersection N (matchoidIndepSet N M) 1 M :=
    ⟨fun _ ↦ Matroid.freeOn_ground, rfl⟩
  exact ⟨N, matchoidIndepSet N M, M, hinter, hinter.isExactPMatchoid (.inl Nat.one_pos),
    hinter.isPMatchoid (.inl Nat.one_pos)⟩

/-- Non-tautology witness for `IsPMatchoid` and `IsExactPMatchoid` on `[Nontrivial E]`. -/
theorem exists_not_isPMatchoid_and_not_isExactPMatchoid {E : Type*} [Nontrivial E] :
    ∃ (N : Finset E) (ℐ₁ : Set (Finset E)) (M₁ : Fin 2 → Matroid E)
      (ℐ₂ : Set (Finset E)) (M₂ : Fin 1 → Matroid E),
      ¬ IsPMatchoid N ℐ₁ 1 M₁ ∧ IsPMatchoid N ℐ₂ 2 M₂ ∧ ¬ IsExactPMatchoid N ℐ₂ 2 M₂ := by
  classical
  obtain ⟨a, b, _⟩ := exists_pair_ne E
  let N : Finset E := {a, b}
  let M₁ : Fin 2 → Matroid E := fun _ ↦ Matroid.freeOn (N : Set E)
  let M₂ : Fin 1 → Matroid E := fun _ ↦ Matroid.freeOn (N : Set E)
  have h1 : ¬ IsPMatchoid N (matchoidIndepSet N M₁) 1 M₁ := fun h ↦ by
    have hle := h.card_filter_le (Finset.mem_insert_self a {b})
    have hfilt : (@Finset.filter (Fin 2) (fun i ↦ a ∈ (M₁ i).E)
        (Classical.decPred _) Finset.univ) = Finset.univ := by ext i; simp [M₁, N]
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hinter₂ : IsMatroidIntersection N (matchoidIndepSet N M₂) 1 M₂ :=
    ⟨fun _ ↦ Matroid.freeOn_ground, rfl⟩
  have h2not : ¬ IsExactPMatchoid N (matchoidIndepSet N M₂) 2 M₂ := fun h ↦ by
    have heq := h.2.2.1 a (Finset.mem_insert_self a {b})
    have hle : (@Finset.filter (Fin 1) (fun i ↦ a ∈ (M₂ i).E)
        (Classical.decPred _) Finset.univ).card ≤ 1 :=
      (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans (by simp)
    omega
  exact ⟨N, matchoidIndepSet N M₁, M₁, matchoidIndepSet N M₂, M₂,
    h1, (hinter₂.isPMatchoid (.inl Nat.one_pos)).mono (by decide), h2not⟩

/-- Sharpness witness for `IsMatroidIntersection.isPMatchoid` at `p = 0` and `N ≠ ∅`. -/
theorem exists_isMatroidIntersection_zero_not_isPMatchoid {E : Type*} [Nontrivial E] :
    ∃ (N : Finset E) (M : Fin 0 → Matroid E),
      N.Nonempty ∧ IsMatroidIntersection N {S : Finset E | S ⊆ N} 0 M ∧
        ¬ IsPMatchoid N {S : Finset E | S ⊆ N} 0 M := by
  obtain ⟨a, _, _⟩ := exists_pair_ne E
  let N : Finset E := {a}; let M : Fin 0 → Matroid E := Fin.elim0
  exact ⟨N, M, Finset.singleton_nonempty a,
    ⟨fun i ↦ i.elim0, by ext S; simp [mem_matchoidIndepSet_iff]⟩,
    fun h ↦ (Finset.singleton_nonempty a).ne_empty h.eq_empty_of_zero⟩

end Witnesses

end PaperLib.Combinatorics

end
