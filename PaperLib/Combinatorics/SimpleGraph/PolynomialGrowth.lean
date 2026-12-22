module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Growth of Simple Graphs, Balanced Separations, and the Tree Product Conjecture

This module develops the canonical, universe-polymorphic theory of graph growth functions,
$\alpha$-balanced separations, greedy component partitioning, and the Tree Product Conjecture
of Campbell, Distel, Gollin, Harvey, Hendrey, Hickingbotham, Mohar, and Wood (2023):

1. **Balanced separations (`SimpleGraph.IsBalancedSeparation`)**: a separation `(A, B)` of a
   finite simple graph `G` with `|(A \ B)| ≤ α |V|` and `|(B \ A)| ≤ α |V|`, together with
   symmetry, monotonicity in `α`, isomorphism invariance, and the greedy component-binning
   lemma `SimpleGraph.exists_isBalancedSeparation_of_components_le` (producing a
   `(2 / 3)`-balanced separation with separator `S` whenever every connected component of
   `G - S` has at most `|V| / 3` vertices).
2. **Graph growth bounds (`SimpleGraph.HasGrowthBound`, `SimpleGraph.HasPolynomialGrowth`,
   `SimpleGraph.HasLinearGrowthGraph`)**: uniform upper bounds on closed ball sizes
   `|B_G(v, r)| ≤ f r` for all `v : V` and `r ≥ 1`, explicitly requiring finiteness of each
   closed ball so infinite-degree graphs cannot satisfy growth bounds vacuously via
   `Set.Infinite.ncard = 0`.
3. **Tree Product Conjecture (`SimpleGraph.TreeProductConjectureAt`,
   `SimpleGraph.TreeProductConjecture`)**: formalization of the Campbell--Distel--Gollin--Harvey--
   Hendrey--Hickingbotham--Mohar--Wood conjecture as `Prop` definitions, their equivalence, and
   universe-polymorphic elimination, alongside concrete finite and infinite linear-growth
   witnesses (`SimpleGraph.hasse ℤ`, `completeGraph (Fin 4)`).

## Main declarations

- `SimpleGraph.IsBalancedSeparation`, `SimpleGraph.isBalancedSeparation_def`,
  `SimpleGraph.isBalancedSeparation_iff`, `SimpleGraph.isBalancedSeparation_iff_fintype`,
  `SimpleGraph.IsBalancedSeparation.symm`, `SimpleGraph.IsBalancedSeparation.mono`,
  `SimpleGraph.Iso.isBalancedSeparation`, `SimpleGraph.Iso.isBalancedSeparation_iff`,
  `SimpleGraph.exists_isBalancedSeparation_of_components_le`.
- `SimpleGraph.HasGrowthBound`, `SimpleGraph.hasGrowthBound_def`,
  `SimpleGraph.hasGrowthBound_iff`, `SimpleGraph.HasGrowthBound.finite_closedBallSet`,
  `SimpleGraph.HasGrowthBound.isLocallyFinite`, `SimpleGraph.HasGrowthBound.ncard_closedBallSet_le`,
  `SimpleGraph.HasGrowthBound.mono`, `SimpleGraph.HasGrowthBound.of_iso`,
  `SimpleGraph.HasGrowthBound.of_le`, `SimpleGraph.hasGrowthBound_iff_finite`,
  `SimpleGraph.HasPolynomialGrowth`, `SimpleGraph.hasPolynomialGrowth_def`,
  `SimpleGraph.hasPolynomialGrowth_iff`, `SimpleGraph.HasLinearGrowthGraph`,
  `SimpleGraph.hasLinearGrowthGraph_def`, `SimpleGraph.hasLinearGrowthGraph_iff`,
  `SimpleGraph.hasPolynomialGrowth_one_iff_hasLinearGrowthGraph`.
- `SimpleGraph.TreeProductConjectureAt`, `SimpleGraph.treeProductConjectureAt_def`,
  `SimpleGraph.treeProductConjectureAt_iff`, `SimpleGraph.TreeProductConjecture`,
  `SimpleGraph.treeProductConjecture_def`, `SimpleGraph.treeProductConjecture_iff`,
  `SimpleGraph.treeProductConjecture_iff_forall`, `SimpleGraph.TreeProductConjectureAt.apply`.
- `SimpleGraph.hasLinearGrowthGraph_hasse_int`,
  `SimpleGraph.not_hasLinearGrowthGraph_top_nat`,
  `SimpleGraph.isBalancedSeparation_pathGraph_four`,
  `SimpleGraph.not_isBalancedSeparation_completeGraph_fin_three`.

## References

* Andrea Munaro, *Subdivided expanders and counterexamples to the Tree Product Conjecture*,
  arXiv:2608.04659 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph (piStrongProd)

/-! ### 1. Balanced Separations and Greedy Component Partitioning -/

section BalancedSeparation

variable {V W : Type*}

/-- A separation `(A, B)` of a finite simple graph `G` is *`α`-balanced* if `V` is finite,
`(A, B)` is a separation of `G`, `|A \ B| ≤ α |V|`, and `|B \ A| ≤ α |V|`. -/
@[expose] def IsBalancedSeparation (G : SimpleGraph V) (α : ℝ) (A B : Set V) : Prop :=
  Finite V ∧ G.IsSeparation A B ∧
    ((A \ B).ncard : ℝ) ≤ α * (Nat.card V : ℝ) ∧
    ((B \ A).ncard : ℝ) ≤ α * (Nat.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.IsBalancedSeparation`. -/
theorem isBalancedSeparation_def (G : SimpleGraph V) (α : ℝ) (A B : Set V) :
    G.IsBalancedSeparation α A B =
      (Finite V ∧ G.IsSeparation A B ∧
        ((A \ B).ncard : ℝ) ≤ α * (Nat.card V : ℝ) ∧
        ((B \ A).ncard : ℝ) ≤ α * (Nat.card V : ℝ)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsBalancedSeparation` when `[Finite V]`. -/
@[simp, grind =]
theorem isBalancedSeparation_iff [Finite V] {G : SimpleGraph V} {α : ℝ} {A B : Set V} :
    G.IsBalancedSeparation α A B ↔
      G.IsSeparation A B ∧
        ((A \ B).ncard : ℝ) ≤ α * (Nat.card V : ℝ) ∧
        ((B \ A).ncard : ℝ) ≤ α * (Nat.card V : ℝ) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩

/-- `Fintype.card` characterization of `SimpleGraph.IsBalancedSeparation`. -/
theorem isBalancedSeparation_iff_fintype [Fintype V] {G : SimpleGraph V} {α : ℝ} {A B : Set V} :
    G.IsBalancedSeparation α A B ↔
      G.IsSeparation A B ∧
        ((A \ B).ncard : ℝ) ≤ α * (Fintype.card V : ℝ) ∧
        ((B \ A).ncard : ℝ) ≤ α * (Fintype.card V : ℝ) := by
  simp only [isBalancedSeparation_iff, Nat.card_eq_fintype_card]

/-- Symmetry of `SimpleGraph.IsBalancedSeparation`. -/
theorem IsBalancedSeparation.symm {G : SimpleGraph V} {α : ℝ} {A B : Set V}
    (h : G.IsBalancedSeparation α A B) : G.IsBalancedSeparation α B A :=
  ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩

/-- Monotonicity of `SimpleGraph.IsBalancedSeparation` in the balance parameter `α`. -/
theorem IsBalancedSeparation.mono {G : SimpleGraph V} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {A B : Set V} (h : G.IsBalancedSeparation α₁ A B) : G.IsBalancedSeparation α₂ A B :=
  ⟨h.1, h.2.1, h.2.2.1.trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)),
    h.2.2.2.trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))⟩

/-- Transport of `SimpleGraph.IsBalancedSeparation` along a graph isomorphism. -/
theorem Iso.isBalancedSeparation {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {α : ℝ} {A B : Set V} (h : G.IsBalancedSeparation α A B) :
    H.IsBalancedSeparation α (e '' A) (e '' B) := by
  have : Finite V := h.1
  have : Finite W := Finite.of_equiv V e.toEquiv
  have hsep : H.IsSeparation (e '' A) (e '' B) := by
    refine ⟨?_, ?_⟩
    · rw [← Set.image_union, h.2.1.1, Set.image_univ_of_surjective e.surjective]
    · rintro _ ⟨⟨u, huA, rfl⟩, huB⟩ _ ⟨⟨v, hvB, rfl⟩, hvA⟩ hadj
      have huB' : u ∉ B := fun hB ↦ huB ⟨u, hB, rfl⟩
      have hvA' : v ∉ A := fun hA ↦ hvA ⟨v, hA, rfl⟩
      exact h.2.1.2 ⟨huA, huB'⟩ ⟨hvB, hvA'⟩ (e.map_rel_iff.mp hadj)
  have hdiffAB : (e '' A) \ (e '' B) = e '' (A \ B) := by
    ext y; constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hxB⟩; exact ⟨x, ⟨hxA, fun hB ↦ hxB ⟨x, hB, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, fun ⟨z, hzB, hz⟩ ↦ hxB (e.injective hz ▸ hzB)⟩
  have hdiffBA : (e '' B) \ (e '' A) = e '' (B \ A) := by
    ext y; constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hxA⟩; exact ⟨x, ⟨hxB, fun hA ↦ hxA ⟨x, hA, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, fun ⟨z, hzA, hz⟩ ↦ hxA (e.injective hz ▸ hzA)⟩
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  refine ⟨‹_›, hsep, ?_, ?_⟩
  · rw [hdiffAB, Set.ncard_image_of_injective _ e.injective, ← hcard]; exact h.2.2.1
  · rw [hdiffBA, Set.ncard_image_of_injective _ e.injective, ← hcard]; exact h.2.2.2

/-- Graph isomorphisms preserve `SimpleGraph.IsBalancedSeparation`. -/
theorem Iso.isBalancedSeparation_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {α : ℝ} {A B : Set V} :
    G.IsBalancedSeparation α A B ↔ H.IsBalancedSeparation α (e '' A) (e '' B) := by
  refine ⟨e.isBalancedSeparation, fun h ↦ ?_⟩
  have h' := e.symm.isBalancedSeparation h
  have himA : e.symm '' (e '' A) = A := by ext x; simp
  have himB : e.symm '' (e '' B) = B := by ext x; simp
  rwa [himA, himB] at h'

private lemma exists_prefix_interval_card_ge {α : Type*} [DecidableEq α] [DecidableEq V]
    (f : α → Finset V) (l : List α) (M : ℝ) (hM0 : 0 ≤ M)
    (hbound : ∀ a ∈ l, (#(f a) : ℝ) ≤ M)
    (hlow : M ≤ (#(l.toFinset.biUnion f) : ℝ)) :
    ∃ k ≤ l.length,
      M ≤ (#((l.take k).toFinset.biUnion f) : ℝ) ∧
      (#((l.take k).toFinset.biUnion f) : ℝ) ≤ 2 * M := by
  have hstep : ∀ k (hk : k < l.length), (l.take (k + 1)).toFinset.biUnion f =
      (l.take k).toFinset.biUnion f ∪ f l[k] := by
    intro k hk
    rw [List.take_succ_eq_append_getElem hk, List.toFinset_append, Finset.union_biUnion]
    simp
  have hcard_le_succ : ∀ k (_hk : k < l.length),
      (#((l.take (k + 1)).toFinset.biUnion f) : ℝ) ≤
        (#((l.take k).toFinset.biUnion f) : ℝ) + M := by
    intro k hk
    rw [hstep k hk]
    have hcu : (#((l.take k).toFinset.biUnion f ∪ f l[k]) : ℝ) ≤
        (#((l.take k).toFinset.biUnion f) : ℝ) + (#(f l[k]) : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hfk := hbound _ (List.getElem_mem hk)
    linarith
  have hP : ∃ k ≤ l.length, M ≤ (#((l.take k).toFinset.biUnion f) : ℝ) :=
    ⟨l.length, le_rfl, by simpa using hlow⟩
  have hk₀_spec := Nat.find_spec hP
  rcases eq_or_lt_of_le (Nat.zero_le (Nat.find hP)) with hk0 | hk0
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · have h2 := hk₀_spec.2
      rwa [← hk0] at h2
    · simp; linarith [hM0]
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have hlt_prev : (#((l.take k).toFinset.biUnion f) : ℝ) < M := by
      by_contra hge; push Not at hge
      exact Nat.find_min hP (by omega : k < Nat.find hP) ⟨by omega, hge⟩
    have h1 := hk₀_spec.1
    have h2 := hk₀_spec.2
    rw [hk_eq] at h1 h2
    refine ⟨k + 1, h1, h2, ?_⟩
    linarith [hcard_le_succ k (by omega)]

/-- Greedy component-binning lemma: if `S` is a vertex subset of a finite simple graph `G` such
that every connected component of `G - S` has at most `|V(G)| / 3` vertices, then there exists
a `(2 / 3)`-balanced separation `(A, B)` of `G` with `A ∩ B = S`. -/
theorem exists_isBalancedSeparation_of_components_le [Finite V] (G : SimpleGraph V) (S : Set V)
    (hcomp : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      ((Subtype.val '' C.supp).ncard : ℝ) ≤ (Nat.card V : ℝ) / 3) :
    ∃ A B : Set V, G.IsBalancedSeparation (2 / 3) A B ∧ A ∩ B = S := by
  classical
  have := Fintype.ofFinite V
  let n : ℕ := Fintype.card V
  let H := G.induce Sᶜ
  have : Fintype H.ConnectedComponent := Fintype.ofSurjective H.connectedComponentMk Quot.exists_rep
  let compFin : H.ConnectedComponent → Finset V := fun C ↦
    Finset.univ.filter fun v : V ↦ ∃ h : v ∈ Sᶜ, H.connectedComponentMk ⟨v, h⟩ = C
  have hcomp_coe : ∀ C : H.ConnectedComponent, (compFin C : Set V) = Subtype.val '' C.supp := by
    intro C; ext v; simp only [Finset.mem_coe, compFin, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_image, ConnectedComponent.mem_supp_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
  have hcomp_card : ∀ C : H.ConnectedComponent, (#(compFin C) : ℝ) ≤ (n : ℝ) / 3 := fun C ↦ by
    have hnc : #(compFin C) = (Subtype.val '' C.supp).ncard := by
      rw [← hcomp_coe C, Set.ncard_coe_finset]
    simpa [n, Nat.card_eq_fintype_card, hnc] using hcomp C
  let Scfin : Finset V := Finset.univ.filter fun v : V ↦ v ∈ Sᶜ
  have _hSc_coe : (Scfin : Set V) = Sᶜ := by ext v; simp [Scfin]
  have hunion_Sc : (Finset.univ : Finset H.ConnectedComponent).biUnion compFin = Scfin := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compFin, Finset.mem_filter,
      Scfin]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨H.connectedComponentMk ⟨v, h⟩, h, rfl⟩⟩
  have hbuild : ∃ T : Finset H.ConnectedComponent,
      (#(T.biUnion compFin) : ℝ) ≤ 2 * (n : ℝ) / 3 ∧
      (#(Scfin \ T.biUnion compFin) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    by_cases hSc_le : (#Scfin : ℝ) ≤ 2 * (n : ℝ) / 3
    · refine ⟨Finset.univ, by rwa [hunion_Sc], ?_⟩
      rw [hunion_Sc, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; positivity
    · push Not at hSc_le
      have hn3 : (n : ℝ) / 3 ≤ (#Scfin : ℝ) := by linarith
      let l := (Finset.univ : Finset H.ConnectedComponent).toList
      have hl : l.toFinset = Finset.univ := Finset.toList_toFinset _
      have hlow : (n : ℝ) / 3 ≤ (#(l.toFinset.biUnion compFin) : ℝ) := by
        rwa [hl, hunion_Sc]
      obtain ⟨k, _, hk1, hk2⟩ := exists_prefix_interval_card_ge compFin l ((n : ℝ) / 3)
        (by positivity) (fun C _ ↦ hcomp_card C) hlow
      refine ⟨(l.take k).toFinset, by linarith, ?_⟩
      have hsub : (l.take k).toFinset.biUnion compFin ⊆ Scfin := by
        intro v hv
        rw [← hunion_Sc]
        exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _) hv
      have hcard_sdiff : #(Scfin \ (l.take k).toFinset.biUnion compFin) =
          #Scfin - #((l.take k).toFinset.biUnion compFin) := Finset.card_sdiff_of_subset hsub
      have hSc_le_n : (#Scfin : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hsub_cast : (#(Scfin \ (l.take k).toFinset.biUnion compFin) : ℝ) =
          (#Scfin : ℝ) - (#((l.take k).toFinset.biUnion compFin) : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub (Finset.card_le_card hsub)]
      linarith
  obtain ⟨T, hT1, hT2⟩ := hbuild
  let A₀ : Set V := (T.biUnion compFin : Finset V)
  let B₀ : Set V := ((Scfin \ T.biUnion compFin : Finset V) : Set V)
  refine ⟨A₀ ∪ S, B₀ ∪ S, ?_, ?_⟩
  · have hA0_sub : A₀ ⊆ Sᶜ := fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_biUnion] at hv
      obtain ⟨C, _, hC⟩ := hv
      exact (Finset.mem_filter.mp hC).2.1
    have hB0_sub : B₀ ⊆ Sᶜ := fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_sdiff] at hv
      exact (Finset.mem_filter.mp hv.1).2
    have hAB0_disj : Disjoint A₀ B₀ := by
      rw [Set.disjoint_left]; intro v hvA hvB
      rw [Finset.mem_coe, Finset.mem_sdiff] at hvB
      exact hvB.2 hvA
    have hAmB : (A₀ ∪ S) \ (B₀ ∪ S) = A₀ := by
      ext v; constructor
      · rintro ⟨(hvA | hvS), hvBS⟩
        · exact hvA
        · exact (hvBS (Or.inr hvS)).elim
      · intro hvA; refine ⟨Or.inl hvA, ?_⟩
        rintro (hvB | hvS)
        · exact Set.disjoint_left.mp hAB0_disj hvA hvB
        · exact hA0_sub hvA hvS
    have hBmA : (B₀ ∪ S) \ (A₀ ∪ S) = B₀ := by
      ext v; constructor
      · rintro ⟨(hvB | hvS), hvAS⟩
        · exact hvB
        · exact (hvAS (Or.inr hvS)).elim
      · intro hvB; refine ⟨Or.inl hvB, ?_⟩
        rintro (hvA | hvS)
        · exact Set.disjoint_left.mp hAB0_disj hvA hvB
        · exact hB0_sub hvB hvS
    have hsep : G.IsSeparation (A₀ ∪ S) (B₀ ∪ S) := by
      refine ⟨?_, ?_⟩
      · ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
        by_cases hvS : v ∈ S
        · exact Or.inr (Or.inr hvS)
        · have hvSc : v ∈ Scfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
          by_cases hvT : v ∈ T.biUnion compFin
          · exact Or.inl (Or.inl hvT)
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hvSc, hvT⟩))
      · intro u hu v hv hadj
        rw [hAmB] at hu; rw [hBmA] at hv
        have huSc : u ∈ Sᶜ := hA0_sub hu
        have hvSc : v ∈ Sᶜ := hB0_sub hv
        have hcomp_eq : H.connectedComponentMk ⟨u, huSc⟩ = H.connectedComponentMk ⟨v, hvSc⟩ :=
          ConnectedComponent.eq.mpr ⟨(show H.Adj ⟨u, huSc⟩ ⟨v, hvSc⟩ from hadj).toWalk⟩
        rw [Finset.mem_coe, Finset.mem_biUnion] at hu
        obtain ⟨C, hCT, huC⟩ := hu
        obtain ⟨_, hCu⟩ := (Finset.mem_filter.mp huC).2
        have hCv : H.connectedComponentMk ⟨v, hvSc⟩ = C := hcomp_eq.symm.trans hCu
        have hvC : v ∈ compFin C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSc, hCv⟩
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv
        exact hv.2 (Finset.mem_biUnion.mpr ⟨C, hCT, hvC⟩)
    refine ⟨‹_›, hsep, ?_, ?_⟩
    · rw [hAmB, Set.ncard_coe_finset, Nat.card_eq_fintype_card]; linarith [hT1]
    · rw [hBmA, Set.ncard_coe_finset, Nat.card_eq_fintype_card]; linarith [hT2]
  · ext v; simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨(hvA | hvS), (hvB | hvS)⟩
      · rw [Finset.mem_coe, Finset.mem_sdiff] at hvB; exact (hvB.2 hvA).elim
      · exact hvS
      · exact hvS
      · exact hvS
    · intro hvS; exact ⟨Or.inr hvS, Or.inr hvS⟩

end BalancedSeparation

/-! ### 2. Graph Growth Functions and Polynomial / Linear Growth -/

section Growth

variable {V W : Type*}

/-- A simple graph `G` has *growth bound* `f : ℕ → ℝ` if for every vertex `v` and every positive
integer radius `r ≥ 1`, the closed `r`-ball `G.closedBallSet v r` is finite and has cardinality
at most `f r`. -/
@[expose] def HasGrowthBound (G : SimpleGraph V) (f : ℕ → ℝ) : Prop :=
  ∀ (v : V) (r : ℕ), 1 ≤ r →
    (G.closedBallSet v r).Finite ∧ ((G.closedBallSet v r).ncard : ℝ) ≤ f r

/-- Definitional expansion of `SimpleGraph.HasGrowthBound`. -/
theorem hasGrowthBound_def (G : SimpleGraph V) (f : ℕ → ℝ) :
    G.HasGrowthBound f =
      ∀ (v : V) (r : ℕ), 1 ≤ r →
        (G.closedBallSet v r).Finite ∧ ((G.closedBallSet v r).ncard : ℝ) ≤ f r :=
  rfl

/-- Logical characterization of `SimpleGraph.HasGrowthBound`. -/
@[simp, grind =]
theorem hasGrowthBound_iff {G : SimpleGraph V} {f : ℕ → ℝ} :
    G.HasGrowthBound f ↔
      ∀ (v : V) (r : ℕ), 1 ≤ r →
        (G.closedBallSet v r).Finite ∧ ((G.closedBallSet v r).ncard : ℝ) ≤ f r :=
  Iff.rfl

/-- Every closed `r`-ball (`r ≥ 1`) in a graph with a growth bound is finite. -/
theorem HasGrowthBound.finite_closedBallSet {G : SimpleGraph V} {f : ℕ → ℝ}
    (h : G.HasGrowthBound f) (v : V) {r : ℕ} (hr : 1 ≤ r) : (G.closedBallSet v r).Finite :=
  (h v r hr).1

/-- Any graph satisfying a growth bound is locally finite. -/
theorem HasGrowthBound.isLocallyFinite {G : SimpleGraph V} {f : ℕ → ℝ} (h : G.HasGrowthBound f) :
    G.IsLocallyFinite := fun v ↦ by
  refine (h.finite_closedBallSet v le_rfl).subset fun u hu ↦ ?_
  rw [closedBallSet_one]; exact Set.mem_insert_of_mem v hu

/-- Upper bound on closed ball cardinality from `SimpleGraph.HasGrowthBound`. -/
theorem HasGrowthBound.ncard_closedBallSet_le {G : SimpleGraph V} {f : ℕ → ℝ}
    (h : G.HasGrowthBound f) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    ((G.closedBallSet v r).ncard : ℝ) ≤ f r :=
  (h v r hr).2

/-- Monotonicity of `SimpleGraph.HasGrowthBound` in the bounding function `f`. -/
theorem HasGrowthBound.mono {G : SimpleGraph V} {f g : ℕ → ℝ} (hfg : ∀ r : ℕ, 1 ≤ r → f r ≤ g r)
    (h : G.HasGrowthBound f) : G.HasGrowthBound g := fun v r hr ↦
  ⟨h.finite_closedBallSet v hr, (h.ncard_closedBallSet_le v hr).trans (hfg r hr)⟩

/-- Monotonicity of `SimpleGraph.HasGrowthBound` under passing to a subgraph `G ≤ H`. -/
theorem HasGrowthBound.of_le {G H : SimpleGraph V} {f : ℕ → ℝ} (hle : G ≤ H)
    (h : H.HasGrowthBound f) : G.HasGrowthBound f := by
  intro v r hr
  have hsub : G.closedBallSet v r ⊆ H.closedBallSet v r := fun u hu ↦ by
    rw [mem_closedBallSet] at hu ⊢
    exact le_trans (Hom.ofLE hle |>.edist_le v u |>.trans' le_rfl) hu |> fun _ ↦
      ((Hom.ofLE hle).edist_le v u).trans hu
  have hfin : (G.closedBallSet v r).Finite := (h.finite_closedBallSet v hr).subset hsub
  refine ⟨hfin, ?_⟩
  have hle_nc : (G.closedBallSet v r).ncard ≤ (H.closedBallSet v r).ncard :=
    Set.ncard_le_ncard hsub (h.finite_closedBallSet v hr)
  exact (Nat.cast_le.mpr hle_nc).trans (h.ncard_closedBallSet_le v hr)

/-- Transport of `SimpleGraph.HasGrowthBound` backwards along a `SimpleGraph.Copy`. -/
theorem HasGrowthBound.of_copy {G : SimpleGraph V} {H : SimpleGraph W} {f : ℕ → ℝ}
    (φ : G.Copy H) (h : H.HasGrowthBound f) : G.HasGrowthBound f := by
  intro v r hr
  have him : φ '' G.closedBallSet v r ⊆ H.closedBallSet (φ v) r := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBallSet] at hu ⊢
    exact (φ.toHom.edist_le v u).trans hu
  have hHfin := h.finite_closedBallSet (φ v) hr
  have hfin : (G.closedBallSet v r).Finite :=
    Set.Finite.of_finite_image (hHfin.subset him) φ.injective.injOn
  refine ⟨hfin, ?_⟩
  have hle_nc : (G.closedBallSet v r).ncard ≤ (H.closedBallSet (φ v) r).ncard := by
    rw [← Set.ncard_image_of_injective _ φ.injective]
    exact Set.ncard_le_ncard him hHfin
  exact (Nat.cast_le.mpr hle_nc).trans (h.ncard_closedBallSet_le (φ v) hr)

/-- Graph isomorphism invariance of `SimpleGraph.HasGrowthBound`. -/
theorem Iso.hasGrowthBound_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : ℕ → ℝ} : G.HasGrowthBound f ↔ H.HasGrowthBound f :=
  ⟨fun h ↦ h.of_copy e.symm.toCopy, fun h ↦ h.of_copy e.toCopy⟩

/-- Characterization of `SimpleGraph.HasGrowthBound` on a finite vertex type (ball finiteness is
automatic). -/
theorem hasGrowthBound_iff_finite [Finite V] {G : SimpleGraph V} {f : ℕ → ℝ} :
    G.HasGrowthBound f ↔
      ∀ (v : V) (r : ℕ), 1 ≤ r → ((G.closedBallSet v r).ncard : ℝ) ≤ f r :=
  ⟨fun h v _ hr ↦ h.ncard_closedBallSet_le v hr, fun h v r hr ↦ ⟨Set.toFinite _, h v r hr⟩⟩

/-- A simple graph `G` has *degree-`d` polynomial growth with constant `c`* if
`|B_G(v, r)| ≤ c r^d` for all `v : V` and `r ≥ 1`. -/
@[expose] def HasPolynomialGrowth (G : SimpleGraph V) (d c : ℝ) : Prop :=
  G.HasGrowthBound (fun r ↦ c * (r : ℝ) ^ d)

/-- Definitional expansion of `SimpleGraph.HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_def (G : SimpleGraph V) (d c : ℝ) :
    G.HasPolynomialGrowth d c = G.HasGrowthBound (fun r ↦ c * (r : ℝ) ^ d) :=
  rfl

/-- Logical characterization of `SimpleGraph.HasPolynomialGrowth`. -/
@[simp, grind =]
theorem hasPolynomialGrowth_iff {G : SimpleGraph V} {d c : ℝ} :
    G.HasPolynomialGrowth d c ↔ G.HasGrowthBound (fun r ↦ c * (r : ℝ) ^ d) :=
  Iff.rfl

/-- A simple graph `G` has *linear growth with constant `c`* if `|B_G(v, r)| ≤ c r` for all
`v : V` and `r ≥ 1`. -/
@[expose] def HasLinearGrowthGraph (G : SimpleGraph V) (c : ℝ) : Prop :=
  G.HasGrowthBound (fun r ↦ c * (r : ℝ))

/-- Definitional expansion of `SimpleGraph.HasLinearGrowthGraph`. -/
theorem hasLinearGrowthGraph_def (G : SimpleGraph V) (c : ℝ) :
    G.HasLinearGrowthGraph c = G.HasGrowthBound (fun r ↦ c * (r : ℝ)) :=
  rfl

/-- Logical characterization of `SimpleGraph.HasLinearGrowthGraph`. -/
@[simp, grind =]
theorem hasLinearGrowthGraph_iff {G : SimpleGraph V} {c : ℝ} :
    G.HasLinearGrowthGraph c ↔ G.HasGrowthBound (fun r ↦ c * (r : ℝ)) :=
  Iff.rfl

/-- Degree-`1` polynomial growth coincides with linear growth. -/
theorem hasPolynomialGrowth_one_iff_hasLinearGrowthGraph {G : SimpleGraph V} {c : ℝ} :
    G.HasPolynomialGrowth 1 c ↔ G.HasLinearGrowthGraph c := by
  simp only [hasPolynomialGrowth_iff, hasLinearGrowthGraph_iff, Real.rpow_one]

end Growth

/-! ### 3. The Tree Product Conjecture (Campbell et al., 2023) -/

section TreeProductConjecture

/-- Fixed-dimension instance of the **Tree Product Conjecture** (Campbell et al., 2023): there
exist `g, h : ℝ → ℕ` (positive-valued for `c ≥ 1`) such that every finite graph `G` with
`γ_G(r) ≤ c r^d` (`r ≥ 1`) is isomorphic to a subgraph of `T_1 ⊠ ⋯ ⊠ T_d ⊠ K_{g(c)}` for trees
`T_i` satisfying `γ_{T_i}(r) ≤ h(c) r` (`r ≥ 1`). -/
@[expose] def TreeProductConjectureAt (d : ℕ) : Prop :=
  ∃ (g h : ℝ → ℕ),
    (∀ c : ℝ, 1 ≤ c → 1 ≤ g c ∧ 1 ≤ h c) ∧
    ∀ (c : ℝ), 1 ≤ c →
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
        G.HasPolynomialGrowth (d : ℝ) c →
        ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
          (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c : ℝ)) ∧
          G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c)))

/-- Definitional expansion of `SimpleGraph.TreeProductConjectureAt`. -/
theorem treeProductConjectureAt_def (d : ℕ) :
    TreeProductConjectureAt d =
      (∃ (g h : ℝ → ℕ),
        (∀ c : ℝ, 1 ≤ c → 1 ≤ g c ∧ 1 ≤ h c) ∧
        ∀ (c : ℝ), 1 ≤ c →
          ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
            G.HasPolynomialGrowth (d : ℝ) c →
            ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
              (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c : ℝ)) ∧
              G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c)))) :=
  rfl

/-- Logical characterization of `SimpleGraph.TreeProductConjectureAt`. -/
@[simp, grind =]
theorem treeProductConjectureAt_iff (d : ℕ) :
    TreeProductConjectureAt d ↔
      ∃ (g h : ℝ → ℕ),
        (∀ c : ℝ, 1 ≤ c → 1 ≤ g c ∧ 1 ≤ h c) ∧
        ∀ (c : ℝ), 1 ≤ c →
          ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
            G.HasPolynomialGrowth (d : ℝ) c →
            ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
              (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c : ℝ)) ∧
              G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c))) :=
  Iff.rfl

/-- Full **Tree Product Conjecture** (Campbell, Distel, Gollin, Harvey, Hendrey, Hickingbotham,
Mohar, and Wood, 2023): there exist functions `g, h : ℝ × ℕ → ℕ` (positive for `c ≥ 1`, `d ≥ 1`)
such that every finite graph `G` with degree-`d` polynomial growth `γ_G(r) ≤ c r^d` embeds as a
subgraph of `T_1 ⊠ ⋯ ⊠ T_d ⊠ K_{g(c, d)}` for linear-growth trees `T_i` with constant
`h(c, d)`. -/
@[expose] def TreeProductConjecture : Prop :=
  ∃ (g h : ℝ → ℕ → ℕ),
    (∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d → 1 ≤ g c d ∧ 1 ≤ h c d) ∧
    ∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d →
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
        G.HasPolynomialGrowth (d : ℝ) c →
        ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
          (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c d : ℝ)) ∧
          G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c d)))

/-- Definitional expansion of `SimpleGraph.TreeProductConjecture`. -/
theorem treeProductConjecture_def :
    TreeProductConjecture =
      (∃ (g h : ℝ → ℕ → ℕ),
        (∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d → 1 ≤ g c d ∧ 1 ≤ h c d) ∧
        ∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d →
          ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
            G.HasPolynomialGrowth (d : ℝ) c →
            ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
              (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c d : ℝ)) ∧
              G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c d)))) :=
  rfl

/-- Logical characterization of `SimpleGraph.TreeProductConjecture`. -/
@[simp, grind =]
theorem treeProductConjecture_iff :
    TreeProductConjecture ↔
      ∃ (g h : ℝ → ℕ → ℕ),
        (∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d → 1 ≤ g c d ∧ 1 ≤ h c d) ∧
        ∀ (c : ℝ) (d : ℕ), 1 ≤ c → 1 ≤ d →
          ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
            G.HasPolynomialGrowth (d : ℝ) c →
            ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
              (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c d : ℝ)) ∧
              G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c d))) :=
  Iff.rfl

/-- Equivalence between `SimpleGraph.TreeProductConjecture` and
`∀ d ≥ 1, TreeProductConjectureAt d`. -/
theorem treeProductConjecture_iff_forall :
    TreeProductConjecture ↔ ∀ d : ℕ, 1 ≤ d → TreeProductConjectureAt d := by
  constructor
  · rintro ⟨g, h, hpos, hspec⟩ d hd
    exact ⟨fun c ↦ g c d, fun c ↦ h c d, fun c hc ↦ hpos c d hc hd,
      fun c hc U _ G hG ↦ hspec c d hc hd U G hG⟩
  · intro hAll
    classical
    let g : ℝ → ℕ → ℕ := fun c d ↦ if hd : 1 ≤ d then (hAll d hd).choose c else 1
    let h : ℝ → ℕ → ℕ := fun c d ↦ if hd : 1 ≤ d then (hAll d hd).choose_spec.choose c else 1
    refine ⟨g, h, ?_, ?_⟩
    · intro c d hc hd
      have hspec := (hAll d hd).choose_spec.choose_spec
      have hg : g c d = (hAll d hd).choose c := dite_eq_left hd
      have hh : h c d = (hAll d hd).choose_spec.choose c := dite_eq_left hd
      rw [hg, hh]
      exact hspec.1 c hc
    · intro c d hc hd U _ G hG
      have hspec := (hAll d hd).choose_spec.choose_spec
      have hg : g c d = (hAll d hd).choose c := dite_eq_left hd
      have hh : h c d = (hAll d hd).choose_spec.choose c := dite_eq_left hd
      rw [hg, hh]
      exact hspec.2 c hc U G hG

/-- Universe-polymorphic elimination of `SimpleGraph.TreeProductConjectureAt`: applies to any
finite simple graph `G : SimpleGraph V` regardless of the universe of `V`. -/
theorem TreeProductConjectureAt.apply {d : ℕ} (hconj : TreeProductConjectureAt d) :
    ∃ (g h : ℝ → ℕ),
      (∀ c : ℝ, 1 ≤ c → 1 ≤ g c ∧ 1 ≤ h c) ∧
      ∀ {V : Type*} [Finite V] (c : ℝ), 1 ≤ c →
        ∀ (G : SimpleGraph V), G.HasPolynomialGrowth (d : ℝ) c →
          ∃ (W : Fin d → Type) (T : ∀ i : Fin d, SimpleGraph (W i)),
            (∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph (h c : ℝ)) ∧
            G ⊑ (piStrongProd T ⊠ completeGraph (Fin (g c))) := by
  obtain ⟨g, h, hpos, hspec⟩ := hconj
  refine ⟨g, h, hpos, fun {V} _ c hc G hG ↦ ?_⟩
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let G' : SimpleGraph (Fin n) := G.comap eV.symm
  let iso : G ≃g G' := ⟨eV, by simp [G']⟩
  have hG' : G'.HasPolynomialGrowth (d : ℝ) c := (iso.hasGrowthBound_iff).mp hG
  obtain ⟨W, T, hT, hsub⟩ := hspec c hc (Fin n) G' hG'
  exact ⟨W, T, hT, iso.isContained.trans hsub⟩

end TreeProductConjecture

/-! ### 4. Concrete Witnesses and Non-Vacuity Checks -/

section Witnesses

/-- Positive infinite linear-growth witness: the bi-infinite integer line graph
`SimpleGraph.hasse ℤ` is an infinite tree satisfying `HasLinearGrowthGraph 3` (each closed
`r`-ball has size `2r + 1 ≤ 3r` for `r ≥ 1`). -/
theorem hasLinearGrowthGraph_hasse_int :
    (hasse ℤ).IsTree ∧ (hasse ℤ).HasLinearGrowthGraph 3 := by
  refine ⟨isTree_hasse_int, fun v r hr ↦ ?_⟩
  have hsub : (hasse ℤ).closedBallSet v r ⊆ (Finset.Icc (v - r) (v + r) : Set ℤ) := by
    intro u hu
    rw [mem_closedBallSet, ← (isTree_hasse_int.connected v u).coe_dist_eq_edist,
      Nat.cast_le, dist_hasse_int] at hu
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hfin : (hasse ℤ).closedBallSet v r |>.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  have hnc : ((hasse ℤ).closedBallSet v r).ncard ≤ #(Finset.Icc (v - r) (v + r)) := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hcard : #(Finset.Icc (v - r) (v + r)) = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  have hle : ((hasse ℤ).closedBallSet v r).ncard ≤ 3 * r := by omega
  dsimp only
  exact_mod_cast hle

/-- Negative growth witness: the complete graph on `ℕ` does not satisfy `HasLinearGrowthGraph c`
for any `c : ℝ` because its closed `1`-ball is infinite. -/
theorem not_hasLinearGrowthGraph_top_nat (c : ℝ) :
    ¬ (⊤ : SimpleGraph ℕ).HasLinearGrowthGraph c := by
  intro h
  have hfin := h.finite_closedBallSet 0 le_rfl
  have huniv : (⊤ : SimpleGraph ℕ).closedBallSet 0 1 = Set.univ := by
    ext u; simp only [mem_closedBallSet, Set.mem_univ, iff_true, Nat.cast_one]
    by_cases hu : u = 0
    · subst hu; simp
    · exact (edist_eq_one_iff_adj.mpr (by simp [Ne.symm hu])).le
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Positive balanced-separation witness on `pathGraph 4`: `({0, 1, 2}, {1, 2, 3})` is a
`(2 / 3)`-balanced separation with separator `{1, 2}` of size `2`. -/
theorem isBalancedSeparation_pathGraph_four :
    (pathGraph 4).IsBalancedSeparation (2 / 3)
      ({0, 1, 2} : Set (Fin 4)) ({1, 2, 3} : Set (Fin 4)) ∧
      ({0, 1, 2} : Set (Fin 4)) ∩ ({1, 2, 3} : Set (Fin 4)) = {1, 2} := by
  have hsep : (pathGraph 4).IsSeparation ({0, 1, 2} : Set (Fin 4)) ({1, 2, 3} : Set (Fin 4)) := by
    refine ⟨?_, ?_⟩
    · ext x; fin_cases x <;> simp
    · intro u hu v hv hadj
      rcases hu with ⟨(rfl | rfl | rfl), huB⟩ <;> rcases hv with ⟨(rfl | rfl | rfl), hvA⟩ <;>
        simp_all [pathGraph_adj]
  have h1 : (({0, 1, 2} : Set (Fin 4)) \ ({1, 2, 3} : Set (Fin 4))).ncard = 1 := by
    have hset : ({0, 1, 2} : Set (Fin 4)) \ ({1, 2, 3} : Set (Fin 4)) = {0} := by
      ext x; fin_cases x <;> simp
    rw [hset, Set.ncard_singleton]
  have h2 : (({1, 2, 3} : Set (Fin 4)) \ ({0, 1, 2} : Set (Fin 4))).ncard = 1 := by
    have hset : ({1, 2, 3} : Set (Fin 4)) \ ({0, 1, 2} : Set (Fin 4)) = {3} := by
      ext x; fin_cases x <;> simp
    rw [hset, Set.ncard_singleton]
  refine ⟨⟨inferInstance, hsep, ?_, ?_⟩, ?_⟩
  · rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  · rw [h2, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  · ext x; fin_cases x <;> simp

/-- Negative balanced-separation witness: `({0, 1}, {1, 2})` is not a separation of
`completeGraph (Fin 3)` since `0` and `2` are adjacent. -/
theorem not_isBalancedSeparation_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).IsBalancedSeparation (2 / 3)
      ({0, 1} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) := by
  intro h
  exact h.2.1.2 (u := (0 : Fin 3)) ⟨by simp, by decide⟩ (v := (2 : Fin 3)) ⟨by simp, by decide⟩
    (by decide)

end Witnesses

end SimpleGraph
