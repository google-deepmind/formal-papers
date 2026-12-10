/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.Reduction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.BothKinds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.NonneighbourInStrips
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.Separations
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.TwoJoinFromStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.TwoVertexStrips
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Disconnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import Mathlib.Tactic.TypeStar

/-!
# The outcome of a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and with at least eight vertices. Let `L = (S, T)` be a
maximal striation, and split the vertices off `L` into a set `M` of vertices whose neighbours in
`V(L)` are local and a set `N` of vertices whose neighbours in `V(L)` resolve `L`. This file proves
that `DoubleSplitOutcome` holds, in four cases. If some vertex of `N` has a nonneighbour on a strip,
the vertices complete to its anticomponent of `N` resolve `L`, and this gives a loose skew
partition. So we may assume `N` is complete to the strips, and by taking complements that `M` has no
neighbours on the antistrips. If `M` and `N` are both nonempty, a component of `M` and an
anticomponent of `N` give a skew partition. If both are empty, the striation is the whole graph, and
it gives a proper 2-join unless every strip and antistrip has two vertices, when `G` is a double
split graph. If `N` is empty and `M` is not, a component of `M` with no attachments makes `G`
disconnected, a middle vertex of an antistrip gives a balanced skew partition, and otherwise one
strip with the components attached to it is one side of a proper 2-join.

## Main definitions

* `MaximalStriationPartition`: the hypotheses on `G`, the striation and the split
* `BalancedOutsidePartition`: the reduced form of the split

## Main results

* `doubleSplitOutcome_of_nonneighbour_in_strips`: a resolving vertex misses a strip vertex
* `doubleSplitOutcome_of_both_kinds`: both kinds of vertices occur
* `doubleSplitOutcome_of_no_outside_vertices`: no vertices off the striation
* `doubleSplitOutcome_of_no_resolving_vertices`: only local vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Standing hypotheses for a maximal striation partition -/

/-- The hypotheses on `G`, a striation `(S, T)` and sets `M` and `N`. The graph `G` is Berge with no
appearance of a `K₄`-enlargement in `G` or its complement and no overshadowed appearance of `K₄` in
either, and with at least eight vertices. The striation is maximal, `M` and `N` are disjoint with
union the set of vertices off it, every vertex of `M` has local neighbours in the striation, and the
neighbours of every vertex of `N` resolve the striation. -/
@[expose] def MaximalStriationPartition (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M N : Set V) : Prop :=
  IsBerge Gx ∧
  (¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
    IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J')) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gx.induce K'),
    IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gxᶜ.induce K'),
    IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ) ∧
  8 ≤ Nat.card V ∧
  MaximalStriation Gx S T ∧
  M ∪ N = (striationVertices S T)ᶜ ∧
  Disjoint M N ∧
  (∀ v ∈ M, LocalForStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T)) ∧
  (∀ v ∈ N, ResolvesStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T))

/-- Every vertex of `N` is adjacent to every vertex of every strip, and no vertex of `M` is adjacent
to a vertex of an antistrip. -/
@[expose] def BalancedOutsidePartition (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M N : Set V) : Prop :=
  (∀ f ∈ N, ∀ u ∈ (⋃ i : Fin m, stripVertices (S i)), Gx.Adj f u) ∧
  (∀ f ∈ M, ∀ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ Gx.Adj f u)

/-! ### The complement symmetry -/

omit [Fintype V] [DecidableEq V] in
/-- The hypotheses still hold when `G` is replaced by its complement, the strips and antistrips are
exchanged, and `M` and `N` are exchanged. -/
theorem MaximalStriationPartition.compl {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (h : MaximalStriationPartition Gx S T M N) :
    MaximalStriationPartition Gxᶜ T S N M := by
  obtain ⟨hB, henl, hov, hovc, hcard, hmax, hpart, hdisj, hMloc, hNres⟩ := h
  have hcc : Gxᶜᶜ = Gx := compl_compl Gx
  have hswap : striationVertices T S = striationVertices S T :=
    striationVertices_swap S T
  -- `v ∈ M ∪ N` lies off `V(L)`.
  have hoff : ∀ v : V, v ∈ M ∪ N → v ∉ striationVertices S T := by
    intro v hv
    have : v ∈ (striationVertices S T)ᶜ := hpart ▸ hv
    exact this
  refine ⟨hB.compl, ?_, hovc, ?_, hcard,
    maximalStriation_compl hmax, ?_, hdisj.symm, ?_, ?_⟩
  · -- the `K₄`-enlargement hypothesis is a disjunction over the two orientations
    rintro ⟨k, J', hJ, hA⟩
    refine henl ⟨k, J', hJ, ?_⟩
    rcases hA with h | h
    · exact Or.inr h
    · exact Or.inl (hcc ▸ h)
  · rw [hcc]; exact hov
  · rw [hswap, ← hpart, Set.union_comm]
  · -- complement configuration's `M`.
    intro v hv
    have hvL : v ∉ striationVertices S T := hoff v (Set.mem_union_right _ hv)
    have hloc := (resolves_iff_local_compl hmax.1).mp (hNres v hv)
    rw [hswap, compl_neighborSet_inter hvL]
    exact hloc
  · intro v hv
    have hvL : v ∉ striationVertices S T := hoff v (Set.mem_union_left _ hv)
    have hres := (local_iff_resolves_compl hmax.1).mp (hMloc v hv)
    rw [hswap, compl_neighborSet_inter hvL]
    exact hres

omit [Fintype V] [DecidableEq V] in
/-- Under `MaximalStriationPartition`, the reduced form of the split still holds after passing to
the complement and exchanging strips with antistrips and `M` with `N`. -/
theorem BalancedOutsidePartition.compl {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (hs : MaximalStriationPartition Gx S T M N) (h : BalancedOutsidePartition Gx S T
        M N) :
    BalancedOutsidePartition Gxᶜ T S N M := by
  obtain ⟨-, -, -, -, -, -, hpart, -, -, -⟩ := hs
  have hoff : ∀ v : V, v ∈ M ∪ N → v ∉ striationVertices S T := by
    intro v hv
    have : v ∈ (striationVertices S T)ᶜ := hpart ▸ hv
    exact this
  constructor
  · -- Anticompleteness of `M` to the antistrips becomes completeness in `Gᶜ`.
    intro f hf u hu
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
    refine (SimpleGraph.compl_adj Gx f u).mpr ⟨?_, h.2 f hf u hu⟩
    rintro rfl
    exact hoff f (Set.mem_union_left _ hf) (stripVertices_T_subset S T j hj)
  · -- Completeness of `N` to the strips becomes anticompleteness in `Gᶜ`.
    intro f hf u hu hadj
    exact ((SimpleGraph.compl_adj Gx f u).mp hadj).2 (h.1 f hf u hu)

/-! ### A resolving vertex misses a strip vertex -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationPartition`, if some vertex of `N` is not adjacent to some vertex of a
strip, then `DoubleSplitOutcome` holds. -/
theorem doubleSplitOutcome_of_nonneighbour_in_strips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (hs : MaximalStriationPartition Gx S T M N)
    (hf : ∃ f ∈ N, ∃ u ∈ (⋃ i : Fin m, stripVertices (S i)), ¬ Gx.Adj f u) :
    DoubleSplitOutcome Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨f, hfN, u, huSs, hfu⟩ := hf
  obtain ⟨i, huS⟩ := Set.mem_iUnion.mp huSs
  have hsCompl := MaximalStriationPartition.compl hs
  obtain ⟨hG, hnoenl, hnoover, hnooverc, -, hmax, hpart, -, hMloc, -⟩ := hs
  have hL : IsStriation Gx S T := hmax.1
  obtain ⟨N₁, hN₁, hfN₁⟩ := exists_isComponent_mem Gxᶜ N hfN
  have hN₁sub : N₁ ⊆ (striationVertices S T)ᶜ :=
    fun _ hx => hpart.subset (Set.mem_union_right M (hN₁.1 hx))
  obtain ⟨hGc, hnoenlc, hnooverc', hnoovercc, -, hmaxc, -, -, hNlocal, -⟩ :=
    hsCompl
  have hres : ResolvesStriation Gx S T (verticesCompleteTo Gx N₁) :=
    verticesCompleteTo_resolves Gx S T hL hGc hnoenlc hnooverc'
      hnoovercc hmaxc N N₁ hN₁ hN₁sub (fun x hx => hNlocal x (hN₁.1 hx))
  have huL : u ∈ striationVertices S T :=
    Or.inl (Set.mem_iUnion.mpr ⟨i, huS⟩)
  have huNotX : u ∉ verticesCompleteTo Gx N₁ := by
    intro huX
    exact hfu (huX f hfN₁).symm
  have huNotN : u ∉ N := fun huN => hpart.subset (Set.mem_union_right M huN) huL
  have huW : u ∈ (verticesCompleteTo Gx N₁ ∪ N)ᶜ :=
    fun h => h.elim huNotX huNotN
  obtain ⟨U, hU, huU⟩ := exists_isComponent_mem Gx
    (verticesCompleteTo Gx N₁ ∪ N)ᶜ huW
  have hattLocal : ∀ F : Set V, IsComponent Gx M F →
      LocalForStriation Gx S T (attachments Gx F (striationVertices S T)) := by
    intro F hF
    exact localForStriation_attachments_of_connected Gx hG hnoenl hnoover
      hnooverc m n S T hmax F
      (fun _ hx => hpart.subset (Set.mem_union_left N (hF.1 hx))) hF.2.1
      (fun x hx => hMloc x (hF.1 hx))
  obtain ⟨hconf, hanti⟩ := component_confined_to_strip
    Gx S T M N (verticesCompleteTo Gx N₁) hL hpart hres
      hattLocal i u huS U hU huU
  have hNsub : N ⊆ (striationVertices S T)ᶜ :=
    fun _ hx => hpart.subset (Set.mem_union_right M hx)
  have hloose := admitsLooseSkewPartition_of_confined_component
    Gx S T N N₁ hL hNsub hN₁ f hfN₁ hres i u huS U hU huU hconf hanti
  have hbsp := balancedSkewPartition_of_loose Gx hG hloose
  exact Or.inr (Or.inl hbsp)

/-! ### Both local and resolving vertices occur -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationPartition` and `BalancedOutsidePartition`, if `M` and `N` are both
nonempty, then `DoubleSplitOutcome` holds. -/
theorem doubleSplitOutcome_of_both_kinds [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (hs : MaximalStriationPartition Gx S T M N) (hb : BalancedOutsidePartition Gx S
        T M N)
    (hM : M.Nonempty) (hN : N.Nonempty) :
    DoubleSplitOutcome Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨u₀, hu₀⟩ := id hM
  obtain ⟨M₁, hM₁, hu₀M₁⟩ := exists_isComponent_mem Gx M hu₀
  obtain ⟨f₀, hf₀⟩ := id hN
  obtain ⟨N₁, hN₁, hf₀N₁⟩ := exists_isComponent_mem Gxᶜ N hf₀
  by_cases hne : ∃ u ∈ M₁, ∃ f ∈ N₁, ¬ Gx.Adj u f
  · obtain ⟨hB, henl, hov, hovc, -, hmax, hpart, hdisj, hMloc, -⟩ := hs
    exact doubleSplitOutcome_of_component_nonedge hB henl hov hovc hmax hpart hdisj hMloc
      hb.1 hb.2 hM₁ hN₁ hne
  · -- If `M₁` is complete to `N₁` in `G`, then in `Gᶜ` they swap roles and have a nonedge.
    push Not at hne
    refine doubleSplitOutcome_of_compl ?_
    have hb' : BalancedOutsidePartition Gxᶜ T S N M := BalancedOutsidePartition.compl hs hb
    obtain ⟨hB, henl, hov, hovc, -, hmax, hpart, hdisj, hMloc, -⟩ :=
        MaximalStriationPartition.compl hs
    have hM₁' : IsAnticomponent Gxᶜ M M₁ := by
      unfold IsAnticomponent
      rw [compl_compl]; exact hM₁
    have hnonedge : ∃ u ∈ N₁, ∃ f ∈ M₁, ¬ Gxᶜ.Adj u f := by
      refine ⟨f₀, hf₀N₁, u₀, hu₀M₁, ?_⟩
      intro hadj
      exact ((SimpleGraph.compl_adj Gx f₀ u₀).mp hadj).2 (hne u₀ hu₀M₁ f₀ hf₀N₁).symm
    exact doubleSplitOutcome_of_component_nonedge hB henl hov hovc hmax hpart hdisj hMloc
      hb'.1 hb'.2 hN₁ hM₁' hnonedge

/-! ### No vertices outside the striation -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationPartition` and `BalancedOutsidePartition`, if `M` and `N` are both empty,
then `DoubleSplitOutcome` holds. -/
theorem doubleSplitOutcome_of_no_outside_vertices [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (hs : MaximalStriationPartition Gx S T M N)
    (hM : M = ∅) (hN : N = ∅) :
    DoubleSplitOutcome Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, -, -, -, -, hmax, hpart, -, -, -⟩ := hs
  have hL : IsStriation Gx S T := hmax.1
  obtain ⟨hSstrip, hTstrip, -, -, -, hSodd, hTodd, hm2, hn2, -⟩ := id hL
  have hcover : striationVertices S T = (Set.univ : Set V) := by
    apply Set.eq_univ_of_forall
    intro v
    by_contra hv
    have hvc : v ∈ (striationVertices S T)ᶜ := hv
    rw [← hpart, hM, hN] at hvc
    rcases hvc with hvc | hvc <;> exact hvc
  have hpartEmpty : (∅ : Set V) = (striationVertices S T)ᶜ := by
    rw [hcover, Set.compl_univ]
  have hassignEmpty : ∀ F : Set V, IsComponent Gx ∅ F →
      ∃ k : Fin m, attachments Gx F (striationVertices S T) ⊆ stripVertices (S k) := by
    intro F hF
    refine ⟨⟨0, by omega⟩, ?_⟩
    rintro v ⟨-, f, hfF, -⟩
    exact (hF.1 hfF).elim
  have hneEmpty : ∀ F : Set V, IsComponent Gx ∅ F → F.Nonempty →
      (attachments Gx F (striationVertices S T)).Nonempty := by
    intro F hF hFne
    exact False.elim ((hF.1 hFne.choose_spec).elim)
  have hLc : IsStriation Gxᶜ T S := isStriation_compl hL
  have hpartEmptyC : (∅ : Set V) = (striationVertices T S)ᶜ := by
    rw [striationVertices_swap, hcover, Set.compl_univ]
  have hassignEmptyC : ∀ F : Set V, IsComponent Gxᶜ ∅ F →
      ∃ k : Fin n, attachments Gxᶜ F (striationVertices T S) ⊆ stripVertices (T k) := by
    intro F hF
    refine ⟨⟨0, by omega⟩, ?_⟩
    rintro v ⟨-, f, hfF, -⟩
    exact (hF.1 hfF).elim
  have hneEmptyC : ∀ F : Set V, IsComponent Gxᶜ ∅ F → F.Nonempty →
      (attachments Gxᶜ F (striationVertices T S)).Nonempty := by
    intro F hF hFne
    exact False.elim ((hF.1 hFne.choose_spec).elim)
  have properG (hmid : ∀ j : Fin n,
      middlePart (T j) = ∅) (i : Fin m)
      (hi : 2 < (stripVertices (S i)).ncard) : DoubleSplitOutcome Gx := by
    have h2 := admitsProper2Join_of_stripSide Gx S T hL ∅ hpartEmpty
      hassignEmpty hneEmpty hmid i (Or.inl hi)
    exact Or.inr (Or.inr (Or.inl (Or.inl h2)))
  have properGc (hmid : ∀ i : Fin m,
      middlePart (S i) = ∅) (j : Fin n)
      (hj : 2 < (stripVertices (T j)).ncard) : DoubleSplitOutcome Gx := by
    have h2 := admitsProper2Join_of_stripSide Gxᶜ T S hLc ∅ hpartEmptyC
      hassignEmptyC hneEmptyC hmid j (Or.inl hj)
    exact Or.inr (Or.inr (Or.inl (Or.inr h2)))
  by_cases hTedge : ∀ (j : Fin n) (Q : List V),
      IsSRung Gxᶜ (T j) Q → pathLength Q = 1
  · have hmidT : ∀ j : Fin n, middlePart (T j) = ∅ :=
      fun j => middlePart_eq_empty_of_rungs_one (hTstrip j) (hTedge j)
    by_cases hS2 : ∀ i : Fin m, (stripVertices (S i)).ncard = 2
    · have hSedge : ∀ (i : Fin m) (P : List V),
          IsSRung Gx (S i) P → pathLength P = 1 :=
        fun i P hP => rung_one_of_strip_ncard_two (hSstrip i) (hS2 i) (hSodd i) hP
      have hmidS : ∀ i : Fin m, middlePart (S i) = ∅ :=
        fun i => middlePart_eq_empty_of_rungs_one (hSstrip i) (hSedge i)
      by_cases hT2 : ∀ j : Fin n, (stripVertices (T j)).ncard = 2
      · exact Or.inl (isDoubleSplitGraph_of_striation_two_vertices hL hcover hS2 hT2)
      · push Not at hT2
        obtain ⟨j, hj⟩ := hT2
        have htwo := two_le_strip_ncard (hTstrip j)
        exact properGc hmidS j (by omega)
    · push Not at hS2
      obtain ⟨i, hi⟩ := hS2
      have htwo := two_le_strip_ncard (hSstrip i)
      exact properG hmidT i (by omega)
  · push Not at hTedge
    obtain ⟨j₀, Q, hQ, hQlong⟩ := hTedge
    have hSedge := all_rungs_one_of_long_antirung hG hL hQ hQlong
    have hmidS : ∀ i : Fin m, middlePart (S i) = ∅ :=
      fun i => middlePart_eq_empty_of_rungs_one (hSstrip i) (hSedge i)
    have hT2false : ¬ ∀ j : Fin n, (stripVertices (T j)).ncard = 2 := fun hT2 =>
      hQlong (rung_one_of_strip_ncard_two (hTstrip j₀) (hT2 j₀) (hTodd j₀) hQ)
    push Not at hT2false
    obtain ⟨j, hj⟩ := hT2false
    have htwo := two_le_strip_ncard (hTstrip j)
    exact properGc hmidS j (by omega)

/-! ### Only local vertices outside the striation -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationPartition` and `BalancedOutsidePartition`, if `N` is empty and `M` is
nonempty, then `DoubleSplitOutcome` holds. -/
theorem doubleSplitOutcome_of_no_resolving_vertices [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V} (hs : MaximalStriationPartition Gx S T M N) (hb : BalancedOutsidePartition Gx S
        T M N)
    (hN : N = ∅) (hM : M.Nonempty) :
    DoubleSplitOutcome Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, hnoenl, hnoover, hnooverc, hcard, hmax, hpart, -, hMloc, -⟩ := hs
  have hL : IsStriation Gx S T := hmax.1
  obtain ⟨hSstrip, -, -, -, -, hSodd, -, hm2, -⟩ := id hL
  have hpartM : M = (striationVertices S T)ᶜ := by
    simpa only [hN, Set.union_empty] using hpart
  have hassign : ∀ F : Set V, IsComponent Gx M F →
      ∃ i : Fin m, attachments Gx F (striationVertices S T) ⊆ stripVertices (S i) := by
    intro F hF
    exact attachments_in_one_strip hG hnoenl hnoover hnooverc hmax
      hpart hMloc hb.2 hF
  by_cases hunattached : ∃ F : Set V, IsComponent Gx M F ∧ F.Nonempty ∧
      attachments Gx F (striationVertices S T) = ∅
  · obtain ⟨F, hF, hFne, hatt⟩ := hunattached
    have hdisc := not_connected_of_unattached_component
      Gx S T M F hL hpartM hF hFne hatt
    have hedge : ∃ u v : V, Gx.Adj u v := by
      let i : Fin m := ⟨0, by omega⟩
      obtain ⟨P, hP⟩ := exists_rung_of_isStrip (hSstrip i)
      obtain ⟨a, b, hPab, ha, hb', htail, hdrop, hint⟩ := hP
      obtain ⟨q, hq⟩ := hSodd i P ⟨a, b, hPab, ha, hb', htail, hdrop, hint⟩
      have hlen := length_eq_pathLength_add_one hPab.1
      have h1 : 1 < P.length := by omega
      exact ⟨P[0]'(by omega), P[1]'h1,
        (path_adj_iff hPab.1 (by omega) h1).mpr (Or.inl rfl)⟩
    have hbsp :=
      admitsBalancedSkewPartition_of_not_connected
        Gx hG hcard hedge hdisc
    exact Or.inr (Or.inl hbsp)
  · have hne : ∀ F : Set V, IsComponent Gx M F → F.Nonempty →
        (attachments Gx F (striationVertices S T)).Nonempty := by
      intro F hF hFne
      by_contra hnot
      exact hunattached ⟨F, hF, hFne, Set.not_nonempty_iff_eq_empty.mp hnot⟩
    obtain ⟨u, huM⟩ := hM
    obtain ⟨F, hF, huF⟩ := exists_isComponent_mem Gx M huM
    obtain ⟨i, hFatt⟩ := hassign F hF
    have hFne : F.Nonempty := ⟨u, huF⟩
    by_cases hmid : ∀ j : Fin n, middlePart (T j) = ∅
    · have huSide : u ∈ stripSide Gx S T M i :=
        Or.inr ⟨F, hF, huF, hne F hF hFne, hFatt⟩
      have huNotStrip : u ∉ stripVertices (S i) := by
        intro huS
        exact hpartM.subset huM
          (Or.inl (Set.mem_iUnion.mpr ⟨i, huS⟩))
      have h2 := admitsProper2Join_of_stripSide Gx S T hL M hpartM
        hassign hne hmid i (Or.inr ⟨u, huSide, huNotStrip⟩)
      exact Or.inr (Or.inr (Or.inl (Or.inl h2)))
    · push Not at hmid
      obtain ⟨j, hj⟩ := hmid
      obtain ⟨z, hz⟩ := hj
      have hbsp := balancedSkewPartition_of_middle_vertex
        Gx hG S T M hL hpartM hb.2 F hF hFne i hFatt j z hz
      exact Or.inr (Or.inl hbsp)

end PaperLib.PerfectGraph
