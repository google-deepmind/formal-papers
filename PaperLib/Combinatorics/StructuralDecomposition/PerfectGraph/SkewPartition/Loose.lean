/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AnticompleteComponents
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Neighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.BalancedComponentwise
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.BalancedNonComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.SingleVertexBlock
import Mathlib.Tactic.TypeStar

/-!
# Loose skew partitions

If a Berge graph has a loose skew partition, then it admits a balanced skew partition. The proof
first reduces to the case where some vertex of `B` has no neighbour in some component of `A`. It
then chooses a component and an anticomponent with an extremal size condition. This file also proves
small facts on components.

## Main results

* `balancedSkewPartition_of_anticomplete_component`: the main case
* `balancedSkewPartition_of_loose`: a loose skew partition gives a balanced one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper facts for statement 4.2 of Chudnovsky, Robertson, Seymour and Thomas (2006)

They show that a maximal connected subset of `A₁ \ {v}` is a component, that `B₂` is still an
anticomponent of `B'`, and that `(A₀, B₀)` is a skew partition. They also handle the choice that
makes `|B| - 2|B₁|` minimum. -/

variable {V : Type*}
/-- Balancedness is inherited by subsets on both sides. -/
private theorem balanced_mono {G : SimpleGraph V} {A B A' B' : Set V}
    (h : Balanced G A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Balanced G A' B' :=
  ⟨fun u v p hu hv h1 h2 h3 => h.1 u v p (hB hu) (hB hv) h1 h2 (fun x hx => hA (h3 x hx)),
   fun u v p hu hv h1 h2 h3 => h.2 u v p (hA hu) (hA hv) h1 h2 (fun x hx => hB (h3 x hx))⟩

/-- A set that is not connected is nonempty, since the empty set is connected. -/
theorem nonempty_of_not_connected {G : SimpleGraph V} {A : Set V}
    (h : ¬ ConnectedSet G A) : A.Nonempty := by
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · exact absurd (fun p _ => absurd p.2 (Set.notMem_empty _)) h
  · exact hne

/-- A component `C` of `A` is anticomplete to the rest of `A`. -/
theorem anticomplete_diff [Finite V] {G : SimpleGraph V} {A C : Set V}
    (hC : IsComponent G A C) : G.IsAntiCompleteBetween C (A \ C) := by
  have := Fintype.ofFinite V
  intro x hx y hy hadj
  obtain ⟨D, hD, hyD⟩ := exists_isComponent_mem G A hy.1
  have hne : C ≠ D := fun he => hy.2 (he ▸ hyD)
  exact anticomplete_of_isComponent G hC hD hne hx hyD hadj

/-- Any connected set is a component of itself. -/
theorem isComponent_self {G : SimpleGraph V} {C : Set V} (h : ConnectedSet G C) :
    IsComponent G C C :=
  ⟨subset_rfl, h, fun _ h1 h2 _ => Set.Subset.antisymm h2 h1⟩

/-- A component of `S` is a component of any `A = S ∪ T` with `S` anticomplete to `T`. -/
theorem isComponent_of_split {G : SimpleGraph V} {A S C T : Set V}
    (hC : IsComponent G S C) (hCne : C.Nonempty) (hA : A = S ∪ T)
    (hanti : G.IsAntiCompleteBetween S T) : IsComponent G A C := by
  refine ⟨fun x hx => hA ▸ Or.inl (hC.1 hx), hC.2.1, ?_⟩
  intro D hCD hDA hDcon
  obtain ⟨x, hx⟩ := hCne
  have hDS : D ⊆ S :=
    connectedSet_subset_of_anticomplete hanti hDcon
      (by rw [← hA]; exact hDA) (hCD hx) (hC.1 hx)
  exact hC.2.2 D hCD hDS hDcon

/-- A set that splits into two nonempty disjoint parts with no edges between them is not connected.
-/
theorem not_connectedSet_of_anticomplete_split [Finite V] {G : SimpleGraph V} {A S T : Set V}
    (hA : A = S ∪ T) (hS : S.Nonempty) (hT : T.Nonempty) (hdisj : Disjoint S T)
    (hanti : G.IsAntiCompleteBetween S T) : ¬ ConnectedSet G A := by
  have := Fintype.ofFinite V
  rw [hA]
  exact (not_connectedSet_union_and_components_of_anticomplete
    G S T hdisj hS hT hanti).1

/-- A connected subset of `A` meeting a component `C` of `A` is contained in `C`. -/
theorem subset_component {G : SimpleGraph V} {A S C : Set V}
    (hS : ConnectedSet G S) (hSA : S ⊆ A) (hC : IsComponent G A C)
    {x : V} (hxS : x ∈ S) (hxC : x ∈ C) : S ⊆ C := by
  have hcon : ConnectedSet G (C ∪ S) :=
    connectedSet_union hC.2.1 hS (Or.inl ⟨x, hxC, hxS⟩)
  have heq : C ∪ S = C :=
    hC.2.2 (C ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSA) hcon
  intro y hy
  have hy' : y ∈ C ∪ S := Or.inr hy
  rwa [heq] at hy'

/-- A set with at least two elements has an element different from any prescribed vertex. -/
private theorem exists_ne_of_two {S : Set V} (hS : S.Nonempty)
    (htwo : ∀ x ∈ S, ∃ y ∈ S, y ≠ x) (v : V) : ∃ y ∈ S, y ≠ v := by
  classical
  obtain ⟨x, hx⟩ := hS
  by_cases hxv : x = v
  · obtain ⟨y, hy, hyx⟩ := htwo x hx
    exact ⟨y, hy, by rw [← hxv]; exact hyx⟩
  · exact ⟨x, hx, hxv⟩

section Main42

variable {V : Type*}
/-- In an extremal loose skew partition with no singleton anticomponent, every vertex of `B \ B₁`
has a neighbour in `A₁`. -/
private theorem exists_adj_of_minimal_diff [Finite V] {G : SimpleGraph V}
    {A B A₁ B₁ : Set V} {b₁ : V} (hAB : IsSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    (hb₁ : b₁ ∈ B₁) (hb₁anti : VertexAnticomplete G b₁ A₁)
    (htwoB : ∀ B' : Set V, IsAnticomponent G B B' → ∀ x ∈ B', ∃ y ∈ B', y ≠ x)
    (hopt : ∀ A' B' A₁' B₁' : Set V,
      (IsSkewPartition G A' B' ∧ IsComponent G A' A₁' ∧ IsAnticomponent G B' B₁' ∧
        ∃ b ∈ B₁', VertexAnticomplete G b A₁') →
      (B \ B₁).ncard + (Nat.card V - B₁.ncard) ≤
        (B' \ B₁').ncard + (Nat.card V - B₁'.ncard)) :
    ∀ v : V, v ∈ B → v ∉ B₁ → ∃ a ∈ A₁, G.Adj v a := by
  have hAB' := hAB
  obtain ⟨hABcov, hABdisj, hAnconn, hBnanti⟩ := hAB'
  have hAne : A.Nonempty := nonempty_of_not_connected hAnconn
  have hBne : B.Nonempty := nonempty_of_not_anticonnected hBnanti
  have hnotB : ∀ x ∈ A, x ∉ B := fun _ hx => Set.disjoint_left.mp hABdisj hx
  have hA₁ne : A₁.Nonempty := nonempty_of_isComponent G hAne hA₁
  have hB₁ne : B₁.Nonempty := nonempty_of_isComponent Gᶜ hBne hB₁
  intro v hvB hvB₁
  by_contra hcon
  push Not at hcon
  obtain ⟨B₂, hB₂, hvB₂⟩ := exists_isComponent_mem Gᶜ B hvB
  have hB₂ne₁ : B₂ ≠ B₁ := fun he => hvB₁ (he ▸ hvB₂)
  obtain ⟨w, hwB₂, hwv⟩ := exists_ne_of_two (nonempty_of_isComponent Gᶜ hBne hB₂) (htwoB B₂ hB₂) v
  have hvA : v ∉ A := fun hvA => hnotB v hvA hvB
  have hwB₁ : w ∉ B₁ := fun hw =>
    (Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hB₂ hB₁ hB₂ne₁) hwB₂) hw
  have hsplitA : A ∪ {v} = A₁ ∪ ((A \ A₁) ∪ {v}) := by
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases h : x ∈ A₁
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr hx)
    · rintro (hx | hx | hx)
      · exact Or.inl (hA₁.1 hx)
      · exact Or.inl hx.1
      · exact Or.inr hx
  have hantiA : G.IsAntiCompleteBetween A₁ ((A \ A₁) ∪ {v}) := by
    intro x hx y hy
    rcases hy with hy | hy
    · exact anticomplete_diff hA₁ hx hy
    · intro hadj; exact hcon x hx ((hy : y = v) ▸ hadj.symm)
  have hAdisj : Disjoint A₁ ((A \ A₁) ∪ {v}) := Set.disjoint_left.mpr fun a ha hb =>
    hb.elim (fun h => h.2 ha) (fun h => hvA (hA₁.1 ((h : a = v) ▸ ha)))
  have hAcomp : IsComponent G (A ∪ {v}) A₁ :=
    isComponent_of_split (isComponent_self hA₁.2.1) hA₁ne hsplitA hantiA
  have hAnc : ¬ ConnectedSet G (A ∪ {v}) :=
    not_connectedSet_of_anticomplete_split hsplitA hA₁ne ⟨v, Or.inr rfl⟩ hAdisj hantiA
  have hB₁subv : B₁ ⊆ B \ {v} := fun _ hx => ⟨hB₁.1 hx, fun hxv => hvB₁ ((hxv : _ = v) ▸ hx)⟩
  have hsplitB : B \ {v} = B₁ ∪ ((B \ {v}) \ B₁) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ B₁
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx)
      · exact hB₁subv hx
      · exact hx.1
  have hantiB : Gᶜ.IsAntiCompleteBetween B₁ ((B \ {v}) \ B₁) :=
    (anticomplete_diff hB₁).mono Set.Subset.rfl (fun _ hx => ⟨hx.1.1, hx.2⟩)
  have hBdisj : Disjoint B₁ ((B \ {v}) \ B₁) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  have hBcomp : IsAnticomponent G (B \ {v}) B₁ :=
    isComponent_of_split (isComponent_self hB₁.2.1) hB₁ne hsplitB hantiB
  have hBnc : ¬ AnticonnectedSet G (B \ {v}) :=
    not_connectedSet_of_anticomplete_split hsplitB hB₁ne ⟨w, ⟨hB₂.1 hwB₂, hwv⟩, hwB₁⟩
      hBdisj hantiB
  have hskew : IsSkewPartition G (A ∪ {v}) (B \ {v}) := by
    refine ⟨Set.eq_univ_of_forall fun x => ?_,
      Set.disjoint_left.mpr fun a ha hb => ha.elim (fun h => hnotB a h hb.1) (fun h => hb.2 h),
      hAnc, hBnc⟩
    by_cases hx : x = v
    · exact Or.inl (Or.inr hx)
    · rcases (by rw [hABcov]; trivial : x ∈ A ∪ B) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨h, hx⟩
  have hdiff : (B \ {v}) \ B₁ = (B \ B₁) \ {v} := by
    ext x; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hvmem : v ∈ B \ B₁ := ⟨hvB, hvB₁⟩
  have hcard : ((B \ {v}) \ B₁).ncard = (B \ B₁).ncard - 1 := by
    rw [hdiff]; exact Set.ncard_sdiff_singleton_of_mem hvmem
  have hpos : 1 ≤ (B \ B₁).ncard := (Set.ncard_pos (s := B \ B₁) (Set.toFinite _)).mpr ⟨v, hvmem⟩
  have hle := hopt (A ∪ {v}) (B \ {v}) A₁ B₁ ⟨hskew, hAcomp, hBcomp, b₁, hb₁, hb₁anti⟩
  rw [hcard] at hle; omega

/-- Moving a vertex `v ∈ A` that is complete to `B₂ ≠ B₁` and not complete to `B₁` into `B` gives
a skew partition `(A \ {v}, B ∪ {v})` with component `A₁' ⊆ A₁` and anticomponent `B₁'' ⊇ B₁ ∪ {v}`.
-/
private theorem move_vertex_to_B_of_complete_other [Finite V] {G : SimpleGraph V}
    {A B A₁ B₁ B₂ : Set V} {v : V} (hAB : IsSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    (hB₂ : IsAnticomponent G B B₂) (hB₂ne₁ : B₂ ≠ B₁)
    (hvA : v ∈ A) (hcomp : VertexComplete G v B₂) (hncomp : ¬ VertexComplete G v B₁)
    (htwoA : ∀ A' : Set V, IsComponent G A A' → ∀ x ∈ A', ∃ y ∈ A', y ≠ x) :
    ∃ A₁' B₁'' : Set V, IsSkewPartition G (A \ {v}) (B ∪ {v}) ∧
      IsComponent G (A \ {v}) A₁' ∧ IsAnticomponent G (B ∪ {v}) B₁'' ∧
      A₁' ⊆ A₁ ∧ B₁ ⊆ B₁'' ∧ v ∈ B₁'' := by
  classical
  have hAB' := hAB
  obtain ⟨hABcov, hABdisj, hAnconn, hBnanti⟩ := hAB'
  have hAne : A.Nonempty := nonempty_of_not_connected hAnconn
  have hBne : B.Nonempty := nonempty_of_not_anticonnected hBnanti
  have hnotB : ∀ x ∈ A, x ∉ B := fun _ hx => Set.disjoint_left.mp hABdisj hx
  have hA₁ne : A₁.Nonempty := nonempty_of_isComponent G hAne hA₁
  have hB₁ne : B₁.Nonempty := nonempty_of_isComponent Gᶜ hBne hB₁
  have hB₂ne : B₂.Nonempty := nonempty_of_isComponent Gᶜ hBne hB₂
  rw [VertexComplete] at hncomp; push Not at hncomp
  obtain ⟨c, hc, hvc⟩ := hncomp
  have hvB : v ∉ B := hnotB v hvA
  obtain ⟨z, hzA₁, hzv⟩ := exists_ne_of_two hA₁ne (htwoA A₁ hA₁) v
  obtain ⟨A₁', hA₁', hzA₁'⟩ := exists_isComponent_mem G (A₁ \ {v}) ⟨hzA₁, hzv⟩
  have hsplitA : A \ {v} = (A₁ \ {v}) ∪ ((A \ A₁) \ {v}) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ A₁
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hA₁.1 hx.1, hx.2⟩
      · exact ⟨hx.1.1, hx.2⟩
  have hantiA : G.IsAntiCompleteBetween (A₁ \ {v}) ((A \ A₁) \ {v}) :=
    (anticomplete_diff hA₁).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have hAcomp : IsComponent G (A \ {v}) A₁' :=
    isComponent_of_split hA₁' ⟨z, hzA₁'⟩ hsplitA hantiA
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_isComponent G hAnconn
  obtain ⟨A₂, hA₂, hA₂ne₁⟩ : ∃ A₂ : Set V, IsComponent G A A₂ ∧ A₂ ≠ A₁ := by
    by_cases hPA : P = A₁
    · exact ⟨Q, hQ, fun he => hPQ (hPA.trans he.symm)⟩
    · exact ⟨P, hP, hPA⟩
  obtain ⟨y, hyA₂, hyv⟩ := exists_ne_of_two (nonempty_of_isComponent G hAne hA₂) (htwoA A₂ hA₂) v
  have hyT : y ∈ (A \ A₁) \ {v} :=
    ⟨⟨hA₂.1 hyA₂, fun hy₁ =>
      (Set.disjoint_left.mp (disjoint_of_isComponent G hA₂ hA₁ hA₂ne₁) hyA₂) hy₁⟩, hyv⟩
  have hAnc : ¬ ConnectedSet G (A \ {v}) :=
    not_connectedSet_of_anticomplete_split hsplitA ⟨z, ⟨hzA₁, hzv⟩⟩ ⟨y, hyT⟩
      (Set.disjoint_left.mpr fun _ ha hb => hb.1.2 ha.1) hantiA
  have hsplitB : B ∪ {v} = B₂ ∪ ((B ∪ {v}) \ B₂) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ B₂
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx)
      · exact Or.inl (hB₂.1 hx)
      · exact hx.1
  have hantiB : Gᶜ.IsAntiCompleteBetween B₂ ((B ∪ {v}) \ B₂) := by
    intro x hx y hy
    rcases hy.1 with hyB | hyv'
    · exact anticomplete_diff hB₂ hx ⟨hyB, hy.2⟩
    · intro hadj
      exact ((SimpleGraph.compl_adj G x y).mp hadj).2 (((hyv' : y = v) ▸ hcomp x hx).symm)
  obtain ⟨b, hbB₁⟩ := hB₁ne
  have hbT : b ∈ (B ∪ {v}) \ B₂ :=
    ⟨Or.inl (hB₁.1 hbB₁), fun hb =>
      (Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hB₁ hB₂ hB₂ne₁.symm) hbB₁) hb⟩
  have hBnc : ¬ AnticonnectedSet G (B ∪ {v}) :=
    not_connectedSet_of_anticomplete_split hsplitB hB₂ne ⟨b, hbT⟩
      (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) hantiB
  obtain ⟨B₁'', hB₁'', hvB₁''⟩ := exists_isComponent_mem Gᶜ (B ∪ {v}) (Or.inr rfl)
  have hconn : ConnectedSet Gᶜ (B₁ ∪ {v}) :=
    connectedSet_union_singleton hB₁.2.1 ⟨c, hc, ⟨fun he => hvB (he ▸ hB₁.1 hc), hvc⟩⟩
  have hincl : B₁ ∪ {v} ⊆ B₁'' :=
    subset_component hconn
      (Set.union_subset (fun _ hx => Or.inl (hB₁.1 hx)) (fun _ hx => Or.inr hx))
      hB₁'' (Or.inr rfl) hvB₁''
  have hskew : IsSkewPartition G (A \ {v}) (B ∪ {v}) := by
    refine ⟨Set.eq_univ_of_forall fun x => ?_,
      Set.disjoint_left.mpr fun a ha hb => hb.elim (fun h => hnotB a ha.1 h) (fun h => ha.2 h),
      hAnc, hBnc⟩
    by_cases hx : x = v
    · exact Or.inr (Or.inr hx)
    · rcases (by rw [hABcov]; trivial : x ∈ A ∪ B) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (Or.inl h)
  exact ⟨A₁', B₁'', hskew, hAcomp, hB₁'', fun _ hx => (hA₁'.1 hx).1,
    fun _ hx => hincl (Or.inl hx), hvB₁''⟩

/-- In an extremal loose skew partition with no singleton component, any vertex of `A` complete to
an anticomponent `B₂ ≠ B₁` is also `B₁`-complete. -/
private theorem vertexComplete_B₁_of_complete_other [Finite V] {G : SimpleGraph V}
    {A B A₁ B₁ : Set V} {b₁ : V} (hAB : IsSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    (hb₁ : b₁ ∈ B₁) (hb₁anti : VertexAnticomplete G b₁ A₁)
    (htwoA : ∀ A' : Set V, IsComponent G A A' → ∀ x ∈ A', ∃ y ∈ A', y ≠ x)
    (hopt : ∀ A' B' A₁' B₁' : Set V,
      (IsSkewPartition G A' B' ∧ IsComponent G A' A₁' ∧ IsAnticomponent G B' B₁' ∧
        ∃ b ∈ B₁', VertexAnticomplete G b A₁') →
      (B \ B₁).ncard + (Nat.card V - B₁.ncard) ≤
        (B' \ B₁').ncard + (Nat.card V - B₁'.ncard)) :
    ∀ v : V, v ∈ A → ∀ B₂ : Set V, IsAnticomponent G B B₂ → B₂ ≠ B₁ →
      VertexComplete G v B₂ → VertexComplete G v B₁ := by
  intro v hvA B₂ hB₂ hB₂ne₁ hcomp
  by_contra hncomp
  obtain ⟨A₁', B₁'', hskew, hAcomp, hB₁'', hA₁'sub, hB₁sub'', hvB₁''⟩ :=
    move_vertex_to_B_of_complete_other hAB hA₁ hB₁ hB₂ hB₂ne₁ hvA hcomp hncomp htwoA
  have hvB : v ∉ B := Set.disjoint_left.mp hAB.2.1 hvA
  have hvB₁ : v ∉ B₁ := fun hv => hvB (hB₁.1 hv)
  have hcard1 : B₁.ncard + 1 ≤ B₁''.ncard := by
    have h1 : (insert v B₁).ncard = B₁.ncard + 1 :=
      Set.ncard_insert_of_notMem hvB₁ (Set.toFinite _)
    have h2 : insert v B₁ ⊆ B₁'' := fun _ hx =>
      hx.elim (fun h => h ▸ hvB₁'') (fun h => hB₁sub'' h)
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    omega
  have hcard2 : ((B ∪ {v}) \ B₁'').ncard ≤ (B \ B₁).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x ⟨hx1, hx2⟩
    rcases hx1 with h | h
    · exact ⟨h, fun hb => hx2 (hB₁sub'' hb)⟩
    · exact absurd ((h : x = v) ▸ hvB₁'') hx2
  have hcard3 : B₁''.ncard ≤ Nat.card V := Set.ncard_le_card B₁''
  have hle := hopt (A \ {v}) (B ∪ {v}) A₁' B₁''
    ⟨hskew, hAcomp, hB₁'', b₁, hB₁sub'' hb₁, fun x hx => hb₁anti x (hA₁'sub hx)⟩
  omega

/-- Once every vertex of `B \ B₁` sees `A₁` and every vertex of `A` complete to another
anticomponent is `B₁`-complete, the skew partition `(A, B)` is balanced. -/
private theorem balanced_of_optimal_claims [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B A₁ B₁ : Set V} {b₁ : V} (hAB : IsSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    (hb₁ : b₁ ∈ B₁) (hb₁anti : VertexAnticomplete G b₁ A₁)
    (hseeA₁ : ∀ v : V, v ∈ B → v ∉ B₁ → ∃ a ∈ A₁, G.Adj v a)
    (hcompB₁ : ∀ v : V, v ∈ A → ∀ B₂ : Set V, IsAnticomponent G B B₂ → B₂ ≠ B₁ →
      VertexComplete G v B₂ → VertexComplete G v B₁) :
    Balanced G A B := by
  have hAB' := hAB
  obtain ⟨_, hABdisj, hAnconn, hBnanti⟩ := hAB'
  have hAne : A.Nonempty := nonempty_of_not_connected hAnconn
  have hBne : B.Nonempty := nonempty_of_not_anticonnected hBnanti
  have hnotB : ∀ x ∈ A, x ∉ B := fun _ hx => Set.disjoint_left.mp hABdisj hx
  have hnotA : ∀ x ∈ B, x ∉ A := fun x hx hxA => hnotB x hxA hx
  have hb₁B : b₁ ∈ B := hB₁.1 hb₁
  have hcompl : ∀ P Q : Set V, IsAnticomponent G B P → IsAnticomponent G B Q → P ≠ Q →
      ∀ x ∈ P, ∀ y ∈ Q, G.Adj x y := by
    intro P Q hP hQ hPQ x hx y hy
    have hxy : x ≠ y := fun he =>
      (Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hP hQ hPQ) hx) (he ▸ hy)
    by_contra hg
    exact anticomplete_of_isComponent Gᶜ hP hQ hPQ hx hy ⟨hxy, hg⟩
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_isComponent Gᶜ hBnanti
  obtain ⟨B₂, hB₂, hB₂ne₁⟩ : ∃ B₂ : Set V, IsAnticomponent G B B₂ ∧ B₂ ≠ B₁ := by
    by_cases hPB : P = B₁
    · exact ⟨Q, hQ, fun he => hPQ (hPB.trans he.symm)⟩
    · exact ⟨P, hP, hPB⟩
  have stepA : ∀ Bj : Set V, IsAnticomponent G B Bj → Bj ≠ B₁ → Balanced G A₁ Bj := by
    intro Bj hBj hBjne
    have hb₁Bj : b₁ ∉ Bj := fun hb =>
      (Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hB₁ hBj hBjne.symm) hb₁) hb
    refine balanced_of_complete_anticomplete_vertex G hG A₁ Bj b₁
      (fun h => h.elim (fun h => hnotA b₁ hb₁B (hA₁.1 h)) hb₁Bj)
      (vertexComplete_of_notMem_anticomponent hBj hb₁B hb₁Bj) hb₁anti
  have stepB : ∀ Ai Bj : Set V, IsComponent G A Ai → IsAnticomponent G B Bj → Bj ≠ B₁ →
      Balanced G Ai Bj := by
    intro Ai Bj hAi hBj hBjne
    by_cases hAiA₁ : Ai = A₁
    · exact hAiA₁ ▸ stepA Bj hBj hBjne
    have hsub : Ai ⊆ (A₁ ∪ Bj)ᶜ := fun x hx h =>
      h.elim (fun h => Set.disjoint_left.mp (disjoint_of_isComponent G hAi hA₁ hAiA₁) hx h)
        (fun h => hnotB x (hAi.1 hx) (hBj.1 h))
    refine (balanced_transfer G hG A₁ Bj (stepA Bj hBj hBjne) Ai hsub).1 hA₁.2.1
      (fun b hb => hseeA₁ b (hBj.1 hb) (fun hbB₁ =>
        Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hBj hB₁ hBjne) hb hbB₁))
      (fun _ hx => anticomplete_of_isComponent G hA₁ hAi (fun he => hAiA₁ he.symm) hx)
  have stepC : ∀ Ai : Set V, IsComponent G A Ai → Balanced G Ai B₁ := by
    intro Ai hAi
    have hbal2 : Balanced G {x : V | x ∈ Ai ∧ ¬ VertexComplete G x B₁} B₂ :=
      balanced_mono (stepB Ai B₂ hAi hB₂ hB₂ne₁) (fun _ hx => hx.1) subset_rfl
    have hsub : B₁ ⊆ ({x : V | x ∈ Ai ∧ ¬ VertexComplete G x B₁} ∪ B₂)ᶜ := fun x hx h =>
      h.elim (fun h => hnotA x (hB₁.1 hx) (hAi.1 h.1))
        (fun h => Set.disjoint_left.mp (disjoint_of_isComponent Gᶜ hB₁ hB₂ hB₂ne₁.symm) hx h)
    exact balanced_of_notComplete
      ((balanced_transfer G hG {x : V | x ∈ Ai ∧ ¬ VertexComplete G x B₁} B₂ hbal2 B₁ hsub).2
        hB₂.2.1 (fun a ha hcomp => ha.2 (hcompB₁ a (hAi.1 ha.1) B₂ hB₂ hB₂ne₁ hcomp))
        (hcompl B₂ B₁ hB₂ hB₁ hB₂ne₁))
  refine balanced_of_components hAne hBne fun A' B' hA' hB' => ?_
  by_cases hB'B₁ : B' = B₁
  · exact hB'B₁ ▸ stepC A' hA'
  · exact stepB A' B' hA' hB' hB'B₁

/-- Let `G` be Berge with a skew partition `(A₀, B₀)`. If some `b₀ ∈ B₀` has no neighbour in some
component `C₀` of `A₀`, then `G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_anticomplete_component [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G)
    (A₀ B₀ : Set V) (hAB₀ : IsSkewPartition G A₀ B₀)
    (b₀ : V) (hb₀ : b₀ ∈ B₀) (C₀ : Set V) (hC₀ : IsComponent G A₀ C₀)
    (hanti₀ : VertexAnticomplete G b₀ C₀) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hex : ∃ n : ℕ, ∃ A B A₁ B₁ : Set V,
      (IsSkewPartition G A B ∧ IsComponent G A A₁ ∧ IsAnticomponent G B B₁ ∧
        ∃ b ∈ B₁, VertexAnticomplete G b A₁) ∧
      (B \ B₁).ncard + (Nat.card V - B₁.ncard) = n := by
    obtain ⟨B₁, hB₁, hb₀B₁⟩ := exists_isComponent_mem Gᶜ B₀ hb₀
    exact ⟨_, A₀, B₀, C₀, B₁, ⟨hAB₀, hC₀, hB₁, b₀, hb₀B₁, hanti₀⟩, rfl⟩
  obtain ⟨A, B, A₁, B₁, ⟨hAB, hA₁, hB₁, b₁, hb₁, hb₁anti⟩, hmeas⟩ := Nat.find_spec hex
  have hopt : ∀ A' B' A₁' B₁' : Set V,
      (IsSkewPartition G A' B' ∧ IsComponent G A' A₁' ∧ IsAnticomponent G B' B₁' ∧
        ∃ b ∈ B₁', VertexAnticomplete G b A₁') →
      (B \ B₁).ncard + (Nat.card V - B₁.ncard) ≤
        (B' \ B₁').ncard + (Nat.card V - B₁'.ncard) := fun A' B' A₁' B₁' hP => by
    rw [hmeas]; exact Nat.find_min' hex ⟨A', B', A₁', B₁', hP, rfl⟩
  by_cases hsing : (∃ A' : Set V, IsComponent G A A' ∧ ∃ a : V, A' = {a}) ∨
      (∃ B' : Set V, IsAnticomponent G B B' ∧ ∃ b : V, B' = {b})
  · exact balancedSkewPartition_of_singleton_part G hG A B hAB hsing
  obtain ⟨hsA, hsB⟩ := not_or.mp hsing
  have htwoA : ∀ A' : Set V, IsComponent G A A' → ∀ x ∈ A', ∃ y ∈ A', y ≠ x := fun A' hA' x hx => by
    by_contra hc; push Not at hc
    exact hsA ⟨A', hA', x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hc y hy⟩⟩
  have htwoB : ∀ B' : Set V, IsAnticomponent G B B' → ∀ x ∈ B', ∃ y ∈ B', y ≠ x :=
    fun B' hB' x hx => by
      by_contra hc; push Not at hc
      exact hsB ⟨B', hB', x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hc y hy⟩⟩
  have hseeA₁ := exists_adj_of_minimal_diff hAB hA₁ hB₁ hb₁ hb₁anti htwoB hopt
  have hcompB₁ := vertexComplete_B₁_of_complete_other hAB hA₁ hB₁ hb₁ hb₁anti htwoA hopt
  exact ⟨A, B, hAB, balanced_of_optimal_claims hG hAB hA₁ hB₁ hb₁ hb₁anti hseeA₁ hcompB₁⟩

end Main42

variable {V : Type*}
/-- If a Berge graph admits a loose skew partition, then it admits a balanced skew partition. This
is statement 4.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_loose [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hloose : AdmitsLooseSkewPartition G) :
    AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, B, hAB, hcase⟩ := hloose
  rcases hcase with ⟨b, hb, A', hA', hanti⟩ | ⟨a, ha, B', hB', hcomp⟩
  · exact balancedSkewPartition_of_anticomplete_component hG A B hAB b hb A' hA' hanti
  · -- after taking complements if needed, some vertex in `B` has no neighbour in some
    -- component of `A`
    refine admitsBalancedSkewPartition_compl.mp
      (balancedSkewPartition_of_anticomplete_component hG.compl B A
        (isSkewPartition_compl.mpr hAB) a ha B' hB'
            ?_)
    intro x hx hadj
    exact ((SimpleGraph.compl_adj G a x).mp hadj).2 (hcomp x hx)

end PaperLib.PerfectGraph
