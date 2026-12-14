/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.HyperprismReduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Minimal nonlocal sets of a hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
A set of vertices is local if it lies in one strip, or in `A₀ ∪ A₁ ∪ A₂`, or in `B₀ ∪ B₁ ∪ B₂`. This
file sets up the main step of the proof of the theorem on even prisms. It names connected sets
outside the hyperprism whose attachments are not local, takes a minimal one, and shows that it
suffices to build a strictly larger hyperprism from it.

## Main definitions

* `NonlocalConnectedSet`: a connected set outside the hyperprism with nonlocal attachments
* `MinimalNonlocalConnectedSet`: a smallest such set
* `BiggerHyperprism`: a hyperprism with more vertices

## Main results

* `MinimalNonlocalConnectedSet.local_of_ssubset`: proper connected subsets have local attachments
* `hyperprismLocalOrSkew_of_bigger`: it suffices to find a bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-! ### Three-fold unions -/

/-- Membership in `f 0 ∪ f 1 ∪ f 2`. -/
theorem mem_union3 {f : Fin 3 → Set V} {x : V} :
    x ∈ f 0 ∪ f 1 ∪ f 2 ↔ ∃ i : Fin 3, x ∈ f i := by
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

/-- A member of `f i` lies in `f 0 ∪ f 1 ∪ f 2`. -/
theorem mem_union3_of {f : Fin 3 → Set V} {x : V} (i : Fin 3) (h : x ∈ f i) :
    x ∈ f 0 ∪ f 1 ∪ f 2 := mem_union3.mpr ⟨i, h⟩

/-- A three-fold union is invariant under relabelling the index. -/
private theorem union3_perm (f : Fin 3 → Set V) (σ : Equiv.Perm (Fin 3)) :
    f (σ 0) ∪ f (σ 1) ∪ f (σ 2) = f 0 ∪ f 1 ∪ f 2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_union3 (f := fun i => f (σ i)).mp hx
    exact mem_union3_of (σ i) hi
  · intro hx
    obtain ⟨i, hi⟩ := mem_union3.mp hx
    refine mem_union3 (f := fun i => f (σ i)) |>.mpr ⟨σ.symm i, ?_⟩
    rwa [Equiv.apply_symm_apply]

/-! ### No edges between the two ends of one strip -/

/-- In a Berge graph there is no edge from `Aᵢ` to `Bᵢ` inside one strip, since it would be a rung
of length one. -/
theorem no_edge_A_B (hG : IsBerge G) (hH : IsHyperprism G A B C) (i : Fin 3) {a b : V}
    (ha : a ∈ A i) (hb : b ∈ B i) : ¬ G.Adj a b := by
  intro hadj
  have hpath : IsPathFrom G [a, b] a b :=
    ⟨isPathList_pair hadj, rfl, rfl⟩
  have hrung : IsRungFrom G A B C i [a, b] a b := by
    refine ⟨ha, hb, hpath, ?_⟩
    intro w hw
    simp only [interior, List.tail_cons, List.dropLast_singleton, List.not_mem_nil] at hw
  have := rung_even hG hH hrung
  rw [pathLength_pair] at this
  exact (Nat.not_even_iff_odd.mpr ⟨0, rfl⟩) this

/-! ### Local sets for a hyperprism -/

/-- A set is local exactly when it lies in one strip, or in the union of the `A`-sets, or in the
union of the `B`-sets. -/
theorem localForHyperprism_iff {X : Set V} :
    LocalForHyperprism A B C X ↔
      (∃ i : Fin 3, X ⊆ A i ∪ B i ∪ C i) ∨ X ⊆ A 0 ∪ A 1 ∪ A 2 ∨ X ⊆ B 0 ∪ B 1 ∪ B 2 := by
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨i, hi⟩ | h | h)
    · rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem localForHyperprism_perm {X : Set V} (σ : Equiv.Perm (Fin 3)) :
    LocalForHyperprism (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i)) X ↔
      LocalForHyperprism A B C X := by
  rw [localForHyperprism_iff, localForHyperprism_iff, union3_perm A σ, union3_perm B σ]
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inl ⟨σ i, hi⟩
    · exact Or.inr h
  · rintro (⟨i, hi⟩ | h)
    · refine Or.inl ⟨σ.symm i, ?_⟩
      rwa [Equiv.apply_symm_apply]
    · exact Or.inr h

private theorem localForHyperprism_swap {X : Set V} :
    LocalForHyperprism B A C X ↔ LocalForHyperprism A B C X := by
  have hS : ∀ i : Fin 3, B i ∪ A i ∪ C i = A i ∪ B i ∪ C i := by
    intro i
    ext x
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  rw [localForHyperprism_iff, localForHyperprism_iff]
  simp only [hS]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Exchanging the roles of `A` and `B` does not change the vertex set of a hyperprism. -/
theorem hyperVerts_swap (A B C : Fin 3 → Set V) :
    hyperVerts B A C = hyperVerts A B C := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    refine mem_hyperVerts_iff.mpr ⟨i, ?_⟩
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · intro hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    refine mem_hyperVerts_iff.mpr ⟨i, ?_⟩
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- Permuting the three strips does not change the vertex set of a hyperprism. -/
theorem hyperVerts_perm (A B C : Fin 3 → Set V) (σ : Equiv.Perm (Fin 3)) :
    hyperVerts (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i)) = hyperVerts A B C := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    exact mem_hyperVerts_iff.mpr ⟨σ i, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    refine mem_hyperVerts_iff.mpr ⟨σ.symm i, ?_⟩
    rwa [Equiv.apply_symm_apply]

/-! ### Minimal nonlocal connected sets -/

/-- `F` is a nonempty connected set outside the hyperprism whose set of attachments in the
hyperprism is not local. -/
@[expose] def NonlocalConnectedSet (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V) : Prop :=
  ConnectedSet G F ∧ F ⊆ (hyperVerts A B C)ᶜ ∧
    ¬ LocalForHyperprism A B C (attachments G F (hyperVerts A B C))

/-- `F` is a connected set outside the hyperprism with nonlocal attachments, and no such set has
fewer vertices. -/
@[expose] def MinimalNonlocalConnectedSet (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V) :
    Prop :=
  NonlocalConnectedSet G A B C F ∧ ∀ F' : Set V, NonlocalConnectedSet G A B C F' → F.ncard ≤
      F'.ncard

private theorem exists_minimalBad {F : Set V} (h : NonlocalConnectedSet G A B C F) :
    ∃ F₀ : Set V, MinimalNonlocalConnectedSet G A B C F₀ :=
  exists_min_nat (NonlocalConnectedSet G A B C) Set.ncard ⟨F, h⟩

/-- If `F` is a minimal connected set with nonlocal attachments, then every proper connected subset
of `F` has local attachments. -/
theorem MinimalNonlocalConnectedSet.local_of_ssubset [Finite V] {F F' : Set V}
    (h : MinimalNonlocalConnectedSet G A B C F)
    (hsub : F' ⊆ F) (hne : F' ≠ F) (hconn : ConnectedSet G F') :
    LocalForHyperprism A B C (attachments G F' (hyperVerts A B C)) := by
  obtain ⟨⟨_, hFsub, _⟩, hmin⟩ := h
  by_contra hnl
  have hbad : NonlocalConnectedSet G A B C F' := ⟨hconn, hsub.trans hFsub, hnl⟩
  exact hne (Set.eq_of_subset_of_ncard_le hsub (hmin F' hbad) (Set.toFinite F))

/-! ### Strictly larger hyperprisms -/

/-- There is a hyperprism of `G` with strictly more vertices than the given one. -/
@[expose] def BiggerHyperprism (G : SimpleGraph V) (A B C : Fin 3 → Set V) : Prop :=
  ∃ A' B' C' : Fin 3 → Set V,
    IsHyperprism G A' B' C' ∧ hyperVerts A B C ⊂ hyperVerts A' B' C'

/-- A bigger hyperprism for the permuted strips is a bigger hyperprism for the original ones. -/
theorem biggerHyperprism_perm {σ : Equiv.Perm (Fin 3)}
    (h : BiggerHyperprism G (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i))) :
    BiggerHyperprism G A B C := by
  obtain ⟨A', B', C', hH, hlt⟩ := h
  exact ⟨A', B', C', hH, by rwa [hyperVerts_perm] at hlt⟩

/-- A bigger hyperprism after exchanging `A` and `B` is a bigger hyperprism for the original one. -/
theorem biggerHyperprism_swap (h : BiggerHyperprism G B A C) : BiggerHyperprism G A B C := by
  obtain ⟨A', B', C', hH, hlt⟩ := h
  exact ⟨A', B', C', hH, by rwa [hyperVerts_swap] at hlt⟩

private theorem badSet_perm {F : Set V} (σ : Equiv.Perm (Fin 3)) :
    NonlocalConnectedSet G (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i)) F ↔
        NonlocalConnectedSet G A B C F := by
  unfold NonlocalConnectedSet
  rw [hyperVerts_perm, localForHyperprism_perm]

private theorem badSet_swap {F : Set V} : NonlocalConnectedSet G B A C F ↔ NonlocalConnectedSet G A
    B C F := by
  unfold NonlocalConnectedSet
  rw [hyperVerts_swap, localForHyperprism_swap]

/-- Permuting the strips keeps a minimal connected set with nonlocal attachments minimal. -/
theorem minimalNonlocalConnectedSet_perm {F : Set V} (σ : Equiv.Perm (Fin 3))
    (h : MinimalNonlocalConnectedSet G A B C F) :
    MinimalNonlocalConnectedSet G (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i)) F :=
  ⟨(badSet_perm σ).mpr h.1, fun F' hF' => h.2 F' ((badSet_perm σ).mp hF')⟩

/-- Exchanging `A` and `B` keeps a minimal connected set with nonlocal attachments minimal. -/
theorem minimalNonlocalConnectedSet_swap {F : Set V} (h : MinimalNonlocalConnectedSet G A B C F) :
    MinimalNonlocalConnectedSet G B A C F :=
  ⟨badSet_swap.mpr h.1, fun F' hF' => h.2 F' (badSet_swap.mp hF')⟩

/-! ### Reduction to a hyperprism with the most vertices -/

/-- Suppose that for every Berge graph with no nondegenerate appearance of `K₄` and no balanced skew
partition, every hyperprism and every minimal connected set with nonlocal attachments give a bigger
hyperprism. Then for a hyperprism with the most vertices, either `G` admits a balanced skew
partition or all attachments are local. -/
theorem hyperprismLocalOrSkew_of_bigger [Finite V]
    (hbig : ∀ A B C : Fin 3 → Set V, IsBerge G → NoNondegenerateK4Appearance G →
        ¬ AdmitsBalancedSkewPartition G →
      IsHyperprism G A B C → ∀ F : Set V, MinimalNonlocalConnectedSet G A B C F →
        BiggerHyperprism G A B C) :
    HyperprismLocalOrSkew G := by
  intro hG hK4 A B C hH hmax
  by_cases hbal : AdmitsBalancedSkewPartition G
  · exact Or.inl hbal
  refine Or.inr ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hFconn, hFsub, hFnl⟩ := hcon
  obtain ⟨F₀, hF₀⟩ := exists_minimalBad (F := F) ⟨hFconn, hFsub, hFnl⟩
  obtain ⟨A', B', C', hH', hlt⟩ := hbig A B C hG hK4 hbal hH F₀ hF₀
  exact absurd (hmax A' B' C' hH') (not_le.mpr (Set.ncard_lt_ncard hlt (Set.toFinite _)))

end PaperLib.PerfectGraph
