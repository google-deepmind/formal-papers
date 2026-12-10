/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.AdjacentChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.SixOutcomes
import Mathlib.Tactic.TypeStar

/-!
# Forking vertices and two adjacent choices of rungs

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `X` be
the set of neighbours of a vertex `y` outside the system. For a choice of rungs `R`, say that a
vertex `u` of `J` forks if at least two neighbours `v` of `u` have the first vertex of `R u v` in
`X`. This file first shows that, for any line graph `L(H)` formed by the choice, the number of
forking vertices equals the number of branch-vertices of `H` with at least two incident edges sent
into `X`. So this number depends only on the rungs, and it can be compared between two choices. Now
take two choices of rungs that differ only on the edge `ab`, where `X` saturates the first line
graph and not the second. Every vertex forks in the first choice, and every vertex other than `a`
and `b` still forks in the second. The theorem on edge sets with no even track, applied to the
second line graph, then shows that `J` is isomorphic to `K₄` or that some `J`-enlargement has a
nondegenerate appearance in `G`. The theorem applies because an even track whose only edges in `X`
are its two end edges would close through `y` into an odd hole.

## Main definitions

* `ForkAt`: a forking vertex

## Main results

* `ncard_forking_branchVertices_eq`: the number of forking vertices depends only on the rungs
* `enlargement_or_k4_of_adjacent_choices`: the outcome for two adjacent choices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex `u` forks for the choice of rungs `R` and the set `X`: at least two neighbours `v` of
`u` in `J` have the first vertex of `R u v` in `X`. -/
@[expose]
def ForkAt {U : Type*} (J : SimpleGraph U) (R : U → U → List V) (X : Set V) (u : U) : Prop :=
  ∃ v v' : U, J.Adj u v ∧ J.Adj u v' ∧ v ≠ v' ∧
    (∃ s : V, (R u v).head? = some s ∧ s ∈ X) ∧
    (∃ s' : V, (R u v').head? = some s' ∧ s' ∈ X)

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then the number of branch-vertices of `H` with at least two incident edges sent
into `X` by `φ` equals the number of vertices of `J` that fork for `R` and `X`. -/
theorem ncard_forking_branchVertices_eq [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    (X : Set V) :
    {b ∈ branchVertices H | (incidentEdges H b ∩
        {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}).Nontrivial}.ncard
      = {u : U | ForkAt J R X u}.ncard := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, E, hιinj, hrange, hEedge, hincid, hEinj, hEφ⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms φ
  have hφhead : ∀ (u v : U) (huv : J.Adj u v) (he : E u v ∈ H.edgeSet),
      (R u v).head? = some (↑(φ ⟨E u v, he⟩) : V) := by
    intro u v huv he
    obtain ⟨-, s, t, hp, -, -, -⟩ := hForms.1 u v huv
    rw [hEφ u v huv he s t hp]
    exact hp.2.1
  have hkey : {b ∈ branchVertices H | (incidentEdges H b ∩
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}).Nontrivial}
      = ι '' {u : U | ForkAt J R X u} := by
    ext w
    constructor
    · rintro ⟨hbr, e₁, he₁, e₂, he₂, hne⟩
      obtain ⟨u, rfl⟩ : w ∈ Set.range ι := by rw [hrange]; exact hbr
      refine ⟨u, ?_, rfl⟩
      have h1 := he₁.1
      rw [hincid u] at h1
      obtain ⟨v, huv, rfl⟩ := h1
      have h2 := he₂.1
      rw [hincid u] at h2
      obtain ⟨v', huv', rfl⟩ := h2
      obtain ⟨hx1, hxin1⟩ := he₁.2
      obtain ⟨hx2, hxin2⟩ := he₂.2
      refine ⟨v, v', huv, huv', ?_, ⟨_, hφhead u v huv hx1, hxin1⟩,
        ⟨_, hφhead u v' huv' hx2, hxin2⟩⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨u, ⟨v, v', huv, huv', hvv', ⟨s, hs, hsX⟩, ⟨s', hs', hs'X⟩⟩, rfl⟩
      have hbr : ι u ∈ branchVertices H := by rw [← hrange]; exact ⟨u, rfl⟩
      have hmem : ∀ (w : U) (hw : J.Adj u w) (z : V), (R u w).head? = some z → z ∈ X →
          E u w ∈ incidentEdges H (ι u) ∩
            {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
        intro w hw z hz hzX
        refine ⟨by rw [hincid u]; exact ⟨w, hw, rfl⟩, hEedge u w hw, ?_⟩
        have hh := hφhead u w hw (hEedge u w hw)
        rw [hz] at hh
        rw [← Option.some_injective _ hh]
        exact hzX
      refine ⟨hbr, E u v, hmem v huv s hs hsX, E u v', hmem v' huv' s' hs' hs'X, ?_⟩
      intro hcon
      exact hvv' (hEinj u v v' huv huv' hcon)
  rw [hkey, Set.ncard_image_of_injective _ hιinj]

/-- Three distinct `J`-neighbours of a vertex, from 3-connectivity. -/
theorem exists_three_neighbours {U : Type*} [Finite U] (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (u : U) :
    ∃ v₁ v₂ v₃ : U, J.Adj u v₁ ∧ J.Adj u v₂ ∧ J.Adj u v₃ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  have := Fintype.ofFinite U
  have hn : 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ u
  obtain ⟨v₁, hv₁⟩ : (J.neighborSet u).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hc1 : (J.neighborSet u \ {v₁}).ncard = (J.neighborSet u).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hv₁
  obtain ⟨v₂, hv₂⟩ : (J.neighborSet u \ {v₁}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hc2 : ((J.neighborSet u \ {v₁}) \ {v₂}).ncard = (J.neighborSet u \ {v₁}).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hv₂
  obtain ⟨v₃, hv₃⟩ : ((J.neighborSet u \ {v₁}) \ {v₂}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  exact ⟨v₁, v₂, v₃, hv₁, hv₂.1, hv₃.1.1,
    fun h => hv₂.2 h.symm, fun h => hv₃.1.2 h.symm, fun h => hv₃.2 h.symm⟩

/-- Every vertex of a 3-connected graph forks under a saturated choice of rungs. -/
private theorem forkAt_of_saturates {V : Type*} [Finite V] {U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {X : Set V} {n : ℕ} {H : SimpleGraph (Fin n)} {R : U → U → List V}
    {φ : H.lineGraph ≃g SimpleGraph.induce (⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v), {x :
      V | x ∈ R u v}) G}
    (hForms : FormsLineGraph G J S N R H)
    (hSat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), ↑(φ ⟨e, he⟩) ∈ X})
    (u : U) : ForkAt J R X u := by
  have hfam := (saturatesLineGraph_iff_rung_ends G J hJ S N hSN H R hForms φ X).mp hSat
  have hBadEq : ∀ v v' : U, J.Adj u v → J.Adj u v' →
      ¬ (∃ s : V, (R u v).head? = some s ∧ s ∈ X) →
      ¬ (∃ s : V, (R u v').head? = some s ∧ s ∈ X) → v = v' := by
    intro v v' hv hv' hb hb'
    refine hfam u v v' hv hv' ?_ ?_
    · intro s hs hxx; exact hb ⟨s, hs, hxx⟩
    · intro s hs hxx; exact hb' ⟨s, hs, hxx⟩
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := exists_three_neighbours J hJ u
  by_cases g1 : ∃ s : V, (R u v₁).head? = some s ∧ s ∈ X
  · by_cases g2 : ∃ s : V, (R u v₂).head? = some s ∧ s ∈ X
    · exact ⟨v₁, v₂, h1, h2, h12, g1, g2⟩
    · by_cases g3 : ∃ s : V, (R u v₃).head? = some s ∧ s ∈ X
      · exact ⟨v₁, v₃, h1, h3, h13, g1, g3⟩
      · exact absurd (hBadEq v₂ v₃ h2 h3 g2 g3) h23
  · by_cases g2 : ∃ s : V, (R u v₂).head? = some s ∧ s ∈ X
    · by_cases g3 : ∃ s : V, (R u v₃).head? = some s ∧ s ∈ X
      · exact ⟨v₂, v₃, h2, h3, h23, g2, g3⟩
      · exact absurd (hBadEq v₁ v₃ h1 h3 g1 g3) h13
    · exact absurd (hBadEq v₁ v₂ h1 h2 g1 g2) h12

/-- The case decided by counting forks: `J` has at most four vertices, so it is `K₄`, and one of the
three outcomes holds. -/
private theorem outcome_of_fork_count {V : Type*} [Finite V] {U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {S : U → U → Set V}
    {N : U → Set V} (hSN : IsJStripSystem G J S N) {X : Set V} {a b : U} {n : ℕ}
    {H : SimpleGraph (Fin n)} {R : U → U → List V}
    {φ : H.lineGraph ≃g SimpleGraph.induce (⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v), {x :
      V | x ∈ R u v}) G} {n' : ℕ} {H' : SimpleGraph (Fin n')} {R' : U → U → List V}
    {φ' : H'.lineGraph ≃g SimpleGraph.induce (⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v), {x :
      V | x ∈ R' u v}) G} (hForms : FormsLineGraph G J S N R H)
    (hForms' : FormsLineGraph G J S N R' H')
    (hSat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), ↑(φ ⟨e, he⟩) ∈ X})
    (hdiff : ∀ (u v : U), J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v)
    (hfork : {b : Fin n' | b ∈ branchVertices H' ∧ (incidentEdges H' b ∩ {e :
      Sym2 (Fin n') | ∃ (he : e ∈ H'.edgeSet), ↑(φ' ⟨e, he⟩) ∈ X}).Nontrivial}.ncard ≤ 2) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ ∃ (k : ℕ) (H'' :
      SimpleGraph (Fin k)) (K'' : Set V), IsAppearance G J' H'' K'' ∧
      NondegenerateAppearance J' H'') ∨ (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ ∃ (k :
      ℕ) (H'' : SimpleGraph (Fin k)) (K'' : Set V) (ψ :
      H''.lineGraph ≃g SimpleGraph.induce K'' G),
      IsAppearance G J H'' K'' ∧ IsOvershadowedAppearance G H'' K'' ψ) ∨
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  -- the fork count: `|V(J)| ≤ 4`, hence `J = K₄`
  have hforkR' : {u : U | ForkAt J R' X u}.ncard ≤ 2 := by
    rw [← ncard_forking_branchVertices_eq G J hJ S N hSN H' R' hForms' φ' X]
    exact hfork
  have hallfork : ∀ u : U, ForkAt J R X u := forkAt_of_saturates hJ hSN hForms hSat
  -- off `{a, b}` the two families agree, so their fork sets do
  have hagree : ∀ u : U, u ≠ a → u ≠ b → (ForkAt J R X u ↔ ForkAt J R' X u) := by
    intro u hua hub
    have hRR : ∀ v : U, J.Adj u v → R u v = R' u v := by
      intro v huv
      refine hdiff u v huv ?_
      intro hcon
      rcases Sym2.eq_iff.mp hcon with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hua h1
      · exact hub h1
    constructor
    · rintro ⟨v, v', hv, hv', hne, hg, hg'⟩
      exact ⟨v, v', hv, hv', hne, by rw [← hRR v hv]; exact hg,
        by rw [← hRR v' hv']; exact hg'⟩
    · rintro ⟨v, v', hv, hv', hne, hg, hg'⟩
      exact ⟨v, v', hv, hv', hne, by rw [hRR v hv]; exact hg,
        by rw [hRR v' hv']; exact hg'⟩
  have hsubset : (Set.univ : Set U) ⊆ {u : U | ForkAt J R' X u} ∪ ({a, b} : Set U) := by
    intro u _
    by_cases hua : u = a
    · exact Or.inr (by rw [hua]; exact Set.mem_insert _ _)
    · by_cases hub : u = b
      · exact Or.inr (by rw [hub]; exact Set.mem_insert_of_mem _ rfl)
      · exact Or.inl ((hagree u hua hub).mp (hallfork u))
  have hcard4 : Fintype.card U = 4 := by
    have h1 : (Set.univ : Set U).ncard
        ≤ ({u : U | ForkAt J R' X u} ∪ ({a, b} : Set U)).ncard :=
      Set.ncard_le_ncard hsubset (Set.toFinite _)
    have h2 : ({u : U | ForkAt J R' X u} ∪ ({a, b} : Set U)).ncard
        ≤ {u : U | ForkAt J R' X u}.ncard + ({a, b} : Set U).ncard :=
      Set.ncard_union_le _ _
    have h3 : ({a, b} : Set U).ncard ≤ 2 := by
      have h := Set.ncard_insert_le a ({b} : Set U)
      rw [Set.ncard_singleton] at h
      exact h
    have h4 : (Set.univ : Set U).ncard = Fintype.card U := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have h5 := hJ.1.trans_eq Nat.card_eq_fintype_card
    omega
  -- a 4-vertex graph of minimum degree `≥ 3` is `K₄`
  have hcomplete : ∀ x z : U, x ≠ z → J.Adj x z := by
    intro x z hxz
    have hdx : 3 ≤ (J.neighborSet x).ncard :=
      three_le_degree_of_three_connected J hJ x
    have hsub : J.neighborSet x ⊆ ((Set.univ : Set U) \ {x}) := by
      intro w hw
      refine ⟨Set.mem_univ w, ?_⟩
      intro hc
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact J.irrefl hw
    have hcard3 : ((Set.univ : Set U) \ {x}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard4]
    have heq : J.neighborSet x = (Set.univ : Set U) \ {x} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hz : z ∈ J.neighborSet x := by
      rw [heq]
      exact ⟨Set.mem_univ z, fun hc => hxz (Set.mem_singleton_iff.mp hc).symm⟩
    exact hz
  refine Or.inr (Or.inr ⟨⟨Fintype.equivFinOfCardEq hcard4, ?_⟩⟩)
  intro x z
  simp only [SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h => hcomplete x z h, fun h => h.ne⟩

/-- In a Berge graph, the edges mapped into the neighbourhood of a vertex outside `L(H')` have no
even track whose only edges in the neighbourhood are its two end edges. -/
private theorem noEvenTrack_of_neighborSet {V : Type*} {n' : ℕ}
    {G : SimpleGraph V} (hG : IsBerge G) {H' : SimpleGraph (Fin n')} {K' : Set V}
    (φ' : H'.lineGraph ≃g G.induce K') {y : V} (hyK' : y ∉ K')
    {X : Set V} (hX : X = G.neighborSet y) :
    ¬ ∃ (q : List (Fin n')) (_hq : 5 ≤ q.length),
      IsTrackList H' q ∧ Even (trackLength q) ∧
      s(q[0], q[1]) ∈
        {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} ∧
      s(q[q.length - 2], q[q.length - 1]) ∈
        {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} ∧
      ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
        e ≠ s(q[q.length - 2], q[q.length - 1]) →
        e ∉ {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} := by
  rintro ⟨q, hq5, hqt, hqeven, hfirst, hlast, hmid⟩
  have hnodup : q.Nodup := hqt.nodup
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.length = m + 2 := ⟨q.length - 2, by omega⟩
  have h1le : 1 ≤ trackLength q := by simp only [trackLength]; omega
  have htlq : trackLength q = m + 1 := by simp only [trackLength]; omega
  set p : List V := trackRung φ' q hqt with hpdef
  have hplenm : p.length = m + 1 := by rw [trackRung_length φ' q hqt, htlq]
  have hpl : pathLength p = m := by rw [trackRung_pathLength φ' q hqt, htlq]; omega
  obtain ⟨s, t, hpst⟩ := trackRung_exists_isPathFrom φ' q hqt h1le
  have hpget := trackRung_getElem φ' q hqt
  rw [← hpdef] at hpst hpget
  have hedgeInj : ∀ (i j : ℕ) (hi : i + 1 < q.length) (hj : j + 1 < q.length),
      s(q[i]'(by omega), q[i + 1]'hi) = s(q[j]'(by omega), q[j + 1]'hj) → i = j := by
    intro i j hi hj hcon
    rcases Sym2.eq_iff.mp hcon with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hnodup.getElem_inj_iff.mp h1
    · have ha : i = j + 1 := hnodup.getElem_inj_iff.mp h1
      have hb : i + 1 = j := hnodup.getElem_inj_iff.mp h2
      omega
  have e_a : q[q.length - 2]'(by omega) = q[m]'(by omega) :=
    getElem_eq_of_index_eq q (by omega) _ _
  have e_b : q[q.length - 1]'(by omega) = q[m + 1]'(by omega) :=
    getElem_eq_of_index_eq q (by omega) _ _
  have hlastEdge : s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega))
      = s(q[m]'(by omega), q[m + 1]'(by omega)) := by rw [e_a, e_b]
  obtain ⟨he0, hx0⟩ := hfirst
  obtain ⟨heL, hxL⟩ := hlast
  have heL' : s(q[m]'(by omega), q[m + 1]'(by omega)) ∈ H'.edgeSet := hlastEdge ▸ heL
  have hs0 : p[0]'(by omega) = s := by
    have h := hpst.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have htm : p[m]'(by omega) = t := by
    have h := hpst.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    have h2 : p[p.length - 1]'(by omega) = p[m]'(by omega) :=
      getElem_eq_of_index_eq p (by omega) _ _
    rw [h2] at h
    exact Option.some_injective _ h
  have hadjs : G.Adj y s := by
    rw [← hs0, hpget 0 (by omega) (by omega) he0]
    rw [hX] at hx0
    exact hx0
  have hadjt : G.Adj y t := by
    have hxL' : (↑(φ' ⟨s(q[m]'(by omega), q[m + 1]'(by omega)), heL'⟩) : V) ∈ X := by
      have hsub : (⟨s(q[m]'(by omega), q[m + 1]'(by omega)), heL'⟩ : H'.edgeSet)
          = ⟨s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)), heL⟩ :=
        Subtype.ext hlastEdge.symm
      rw [hsub]; exact hxL
    rw [← htm, hpget m (by omega) (by omega) heL']
    rw [hX] at hxL'
    exact hxL'
  have hintp : ∀ x ∈ interior p, ¬ G.Adj y x := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := (mem_trackInterior_iff p x).mp hx
    have hi1 : j + 1 + 1 < q.length := by omega
    have he : s(q[j + 1]'(by omega), q[j + 1 + 1]'hi1) ∈ H'.edgeSet :=
      trackEdge_mem_edgeSet hqt (j + 1) hi1
    have hne0 : s(q[j + 1]'(by omega), q[j + 1 + 1]'hi1)
        ≠ s(q[0]'(by omega), q[0 + 1]'(by omega)) := fun hcon => by
      have := hedgeInj (j + 1) 0 hi1 (by omega) hcon; omega
    have hneL : s(q[j + 1]'(by omega), q[j + 1 + 1]'hi1)
        ≠ s(q[m]'(by omega), q[m + 1]'(by omega)) := fun hcon => by
      have := hedgeInj (j + 1) m hi1 (by omega) hcon; omega
    have hnotX := hmid _ ⟨j + 1, hi1, rfl⟩ hne0 (by rw [hlastEdge]; exact hneL)
    rw [← hjx, hpget (j + 1) (by omega) hi1 he]
    intro hadj
    exact hnotX ⟨he, by rw [hX]; exact hadj⟩
  have hyp : y ∉ p := fun hmem => hyK' (trackRung_subset_K φ' q hqt y hmem)
  have hhole : IsHoleList G (y :: p) :=
    isHoleList_of_path_add_vertex hpst (by omega) hadjs hadjt hyp hintp
  have hlen : holeLength (y :: p) = pathLength p + 2 :=
    holeLength_cons y (by intro hc; rw [hc] at hplenm; simp at hplenm)
  obtain ⟨c, hc⟩ := hG.even_of_isHoleList hhole
  obtain ⟨d, hd⟩ := hqeven
  rw [hlen, hpl] at hc
  rw [htlq] at hd
  omega

omit [Fintype V] [DecidableEq V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `X`
be the set of neighbours of a vertex `y` outside the system. Let `R` and `R'` be symmetric choices
of rungs forming `L(H)` and `L(H')`, which agree on every edge of `J` other than `ab`. If `X`
saturates `L(H)` and does not saturate `L(H')`, then some `J`-enlargement has a nondegenerate
appearance in `G`, or `J` is isomorphic to `K₄` and some appearance of `J` in `G` is overshadowed,
or `J` is isomorphic to `K₄`. -/
theorem enlargement_or_k4_of_adjacent_choices [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (y : V) (hy : y ∉ stripSystemVertices J S)
    (X : Set V) (hX : X = G.neighborSet y)
    (a b : U)
    (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V)
    (φ : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}))
    (n' : ℕ) (H' : SimpleGraph (Fin n')) (R' : U → U → List V)
    (φ' : H'.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R' u v}))
    (hForms : FormsLineGraph G J S N R H)
    (hForms' : FormsLineGraph G J S N R' H')
    (hSat : SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X})
    (hUnsat : ¬ SaturatesLineGraph H'
      {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X})
    (hdiff : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (k : ℕ) (H'' : SimpleGraph (Fin k)) (K'' : Set V),
        IsAppearance G J' H'' K'' ∧ NondegenerateAppearance J' H'') ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      ∃ (k : ℕ) (H'' : SimpleGraph (Fin k)) (K'' : Set V)
        (ψ : H''.lineGraph ≃g G.induce K''),
        IsAppearance G J H'' K'' ∧ IsOvershadowedAppearance G H'' K'' ψ) ∨
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_cases hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))
  · exact Or.inr (Or.inr hK4)
  have hbip' : H'.IsBipartite := hForms'.2.1.2
  obtain ⟨J₀, ⟨eJ⟩⟩ := exists_iso_fin J
  have hc3 : CyclicallyThreeConnected H' :=
    ⟨Nat.card U, J₀, isKConnected_of_iso eJ hJ,
      isSubdivision_of_iso_base eJ hForms'.2.1.1⟩
  have hXE : {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X}
      ⊆ H'.edgeSet := by
    rintro e ⟨he, -⟩
    exact he
  have hyK' : y ∉ (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R' u v}) := by
    intro h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
    obtain ⟨u, v, huv, hmem⟩ := h
    obtain ⟨-, s, t, -, hsubs, -, -⟩ := hForms'.1 u v huv
    refine hy ?_
    simp only [stripSystemVertices, Set.mem_iUnion]
    exact ⟨u, v, huv, hsubs y hmem⟩
  have h57 := noEvenTrack_outcomes_and_count H' hbip' hc3
    {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} hXE
    (noEvenTrack_of_neighborSet hG φ' hyK' hX)
  ---------------------------------------------------------------------------
  -- The three surviving alternatives.
  ---------------------------------------------------------------------------
  rcases h57.2 with (hsat | h576) | ⟨hfork, -⟩
  · exact absurd hsat hUnsat
  · obtain ⟨c₁, c₂, -, hnb, hXeq⟩ := h576
    refine Or.inl ?_
    refine exists_enlargement_of_nonlocal_attachment_path
      G hG J hJ n' H' (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R' u v})
      hForms'.2 φ'
      (fun c => {x : V | ∃ (e : Sym2 (Fin n')) (he : e ∈ H'.edgeSet),
        e ∈ incidentEdges H' c ∧ x = (↑(φ' ⟨e, he⟩) : V)})
      (fun c => rfl) [y] y y ?_ ?_ c₁ c₂ hnb ?_ ?_ ?_ (fun h => absurd h hK4)
    · -- `[y]` is a path of `G` from `y` to `y`
      refine ⟨⟨by simp, by simp, ?_⟩, rfl, rfl⟩
      intro i j hi hj
      simp only [List.length_singleton] at hi hj
      have hii : i = 0 := by omega
      have hjj : j = 0 := by omega
      subst hii
      subst hjj
      constructor
      · intro hcon; exact (G.irrefl hcon).elim
      · intro hcon; omega
    · intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact hyK'
    · -- every vertex of `δ(c₁)` is a neighbour of `y`
      rintro x ⟨e, he, hein, rfl⟩
      have hex : e ∈ {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} := by
        rw [hXeq]; exact Or.inl hein
      obtain ⟨he', hx'⟩ := hex
      rw [hX] at hx'
      exact hx'
    · rintro x ⟨e, he, hein, rfl⟩
      have hex : e ∈ {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} := by
        rw [hXeq]; exact Or.inr hein
      obtain ⟨he', hx'⟩ := hex
      rw [hX] at hx'
      exact hx'
    · -- every neighbour of `y` inside `L(H')` lies in `δ(c₁) ∪ δ(c₂)`
      intro x hx z hz hadj
      simp only [List.mem_singleton] at hx
      subst hx
      have hzX : (↑(φ' (φ'.symm ⟨z, hz⟩)) : V) ∈ X := by
        rw [RelIso.apply_symm_apply, hX]
        exact hadj
      have hezX : ((φ'.symm ⟨z, hz⟩ : H'.edgeSet) : Sym2 (Fin n'))
          ∈ {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} :=
        ⟨(φ'.symm ⟨z, hz⟩).2, hzX⟩
      have hzeq : (↑(φ' (φ'.symm ⟨z, hz⟩)) : V) = z := by rw [RelIso.apply_symm_apply]
      rw [hXeq] at hezX
      rcases hezX with h | h
      · exact Or.inl ⟨rfl, ⟨_, (φ'.symm ⟨z, hz⟩).2, h, hzeq.symm⟩⟩
      · exact Or.inr ⟨rfl, ⟨_, (φ'.symm ⟨z, hz⟩).2, h, hzeq.symm⟩⟩
  · exact outcome_of_fork_count hJ hSN hForms hForms' hSat hdiff hfork

end PaperLib.PerfectGraph
