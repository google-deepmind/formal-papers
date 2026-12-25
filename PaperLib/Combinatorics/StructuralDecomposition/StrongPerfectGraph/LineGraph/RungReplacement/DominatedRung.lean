/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CompleteEndSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderRungChange
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EvenPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.OfRungs
import Mathlib.Tactic.TypeStar

/-!
# Dominated rungs

Let the lists `R u v` form a rung system of a 3-connected graph `J` in a Berge graph. Suppose that
the rung `R c₁ c₂` has positive even length and that `Y` is a maximal dominant set for the sets at
`c₁` and `c₂`. The `Y`-complete vertices in these two sets separate the rest of the rung `R c₁ c₂`
from the rest of the rung system. This file shows that there is no edge between the two sides, and
that `Y` stays a maximal dominant set after a change of one rung.

## Main definitions

* `IsDominatedRung`: a rung of positive even length with a maximal dominant set `Y`
* `completeEnds`: the `Y`-complete vertices in the sets at `c₁` and `c₂`

## Main results

* `IsRungSystem.isDominantFor_of_adj`: a vertex that sees both sets off the rung is dominant
* `IsDominatedRung.isAntiCompleteBetween`: there is no edge between the two sides
* `IsDominatedRung.of_eq_or_eq`: the change of a rung that keeps one of the two sets
* `IsDominatedRung.of_replaced_rung`: the change of the rung `R c₁ c₂` to a rung without
  `Y`-complete ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A vertex is dominant for the sets at `c₁` and `c₂` if it is adjacent to all vertices in these
sets off the rung `R c₁ c₂`. -/
theorem IsRungSystem.isDominantFor_of_adj {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {R : U → U → List V} (hR : IsRungSystem G J R) {c₁ c₂ : U} (hc : J.Adj c₁ c₂) {y : V}
    (h₁ : ∀ x ∈ rungHeads J R c₁, x ∉ R c₁ c₂ → G.Adj y x)
    (h₂ : ∀ x ∈ rungHeads J R c₂, x ∉ R c₁ c₂ → G.Adj y x) :
    IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y := by
  obtain ⟨r₁, r₂, -, hr₁, hr₂⟩ := hR.exists_isPathFrom hc
  refine ⟨Set.subsingleton_of_subset_singleton (a := r₁) fun x hx => ?_,
    Set.subsingleton_of_subset_singleton (a := r₂) fun x hx => ?_⟩
  · exact (hr₁ x (by_contra fun hxR => hx.2 (h₁ x hx.1 hxR))).mp hx.1
  · exact (hr₂ x (by_contra fun hxR => hx.2 (h₂ x hx.1 hxR))).mp hx.1

/-- The lists `R u v` form a rung system of `J` in `G`, the rung of the edge `c₁c₂` has positive
even length, and `Y` is a maximal dominant set for the sets at `c₁` and `c₂`. -/
structure IsDominatedRung {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (R : U → U → List V) (c₁ c₂ : U) (Y : Set V) : Prop extends IsEvenRung G J R c₁ c₂ where
  /-- The set `Y` is a maximal dominant set. -/
  maximal : Maximal (IsDominantSet G (rungHeads J R c₁) (rungHeads J R c₂)) Y

/-- The `Y`-complete vertices in the sets of the rung system at `c₁` and `c₂`. -/
@[expose] def completeEnds {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (R : U → U → List V) (c₁ c₂ : U) (Y : Set V) : Set V :=
  {x | VertexComplete G x Y} ∩ (rungHeads J R c₁ ∪ rungHeads J R c₂)

/-- If two rung systems have the same rung for the edge `ab`, then a vertex of this rung is in
`completeEnds` for both systems or for neither. -/
theorem IsRungSystem.mem_completeEnds_iff_of_eq {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {R R' : U → U → List V} (hR : IsRungSystem G J R)
    (hR' : IsRungSystem G J R') {a b c₁ c₂ : U} (hab : J.Adj a b) (h : R' a b = R a b) {x : V}
    (hx : x ∈ R a b) {Y : Set V} : x ∈ completeEnds G J R' c₁ c₂ Y ↔
    x ∈ completeEnds G J R c₁ c₂ Y :=
  and_congr_right' (or_congr (hR.mem_rungHeads_iff_of_eq hR' hab h hx)
    (hR.mem_rungHeads_iff_of_eq hR' hab h hx))

namespace IsDominatedRung

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R R' : U → U → List V}
  {c₁ c₂ : U} {Y : Set V}

/-- The two ends of a dominated rung can be exchanged. -/
theorem symm (h : IsDominatedRung G J R c₁ c₂ Y) : IsDominatedRung G J R c₂ c₁ Y where
  toIsEvenRung := h.toIsEvenRung.symm
  maximal := isDominantSet_comm (G := G) ▸ h.maximal

variable [Finite V] [Finite U]

/-- Let `G` be Berge, let `J` be 3-connected, and let `R c₁ c₂` be a dominated rung with the maximal
dominant set `Y`. Then at most one vertex in the set at `c₁` is not `Y`-complete. -/
theorem subsingleton_diff (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) :
    (rungHeads J R c₁ \ {x | VertexComplete G x Y}).Subsingleton :=
  h.subsingleton_diff_vertexComplete hG hJ h.maximal.prop.1 h.maximal.prop.2

/-- Let `G` be Berge, let `J` be 3-connected, and let `R c₁ c₂` be a dominated rung with the maximal
dominant set `Y`. Let `s` be on the rung `R c₁ c₂` and `t` on another rung, and let neither be a
`Y`-complete vertex in one of the two sets. Then no set of the rung system contains both. -/
theorem notMem_rungHeads (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) {s t : V} {w : U} (hs : s ∈ R c₁ c₂)
    (hs' : s ∉ completeEnds G J R c₁ c₂ Y) (ht : t ∉ R c₁ c₂)
    (ht' : t ∉ completeEnds G J R c₁ c₂ Y) (hsw : s ∈ rungHeads J R w) : t ∉ rungHeads J R w := by
  intro htw
  refine ht ((?_ : s = t) ▸ hs)
  rcases h.eq_or_eq_of_mem_rungHeads h.adj hs hsw with rfl | rfl
  · exact h.subsingleton_diff hG hJ ⟨hsw, fun hsY => hs' ⟨hsY, Or.inl hsw⟩⟩
      ⟨htw, fun htY => ht' ⟨htY, Or.inl htw⟩⟩
  · exact h.symm.subsingleton_diff hG hJ ⟨hsw, fun hsY => hs' ⟨hsY, Or.inr hsw⟩⟩
      ⟨htw, fun htY => ht' ⟨htY, Or.inr htw⟩⟩

/-- Let `G` be Berge, let `J` be 3-connected, and let `R c₁ c₂` be a dominated rung with the maximal
dominant set `Y`. After the `Y`-complete vertices in the sets at `c₁` and `c₂` are removed, there is
no edge between the rung `R c₁ c₂` and the rest of the rung system. -/
theorem isAntiCompleteBetween (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) :
    G.IsAntiCompleteBetween ({x | x ∈ R c₁ c₂} \ completeEnds G J R c₁ c₂ Y)
      ((rungUnion J R \ {x | x ∈ R c₁ c₂}) \ completeEnds G J R c₁ c₂ Y) := by
  rintro s ⟨hs, hs'⟩ t ⟨⟨htK, ht⟩, ht'⟩ hst
  obtain ⟨a, b, hab, htab⟩ := mem_rungUnion.mp htK
  obtain ⟨w, hsw, htw⟩ := (h.adj_iff h.adj hab
    (fun he => ht ((h.mem_congr h.adj he).mpr htab)) hs htab).mp hst
  exact h.notMem_rungHeads hG hJ hs hs' ht ht' hsw htw

omit [Finite V] in
/-- Let two rung systems of a 3-connected graph `J` in a Berge graph differ only in the rung of
`ij`, and let the set at `c₁` or the set at `c₂` be the same in both. Let the rung of `c₁c₂` have
positive even length in both. If `Y` is a maximal dominant set for the first system, then it is one
for the second system. -/
theorem of_eq_or_eq (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hR' : IsEvenRung G J R' c₁ c₂) {i j : U}
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b)
    (hN : rungHeads J R' c₁ = rungHeads J R c₁ ∨ rungHeads J R' c₂ = rungHeads J R c₂) :
    IsDominatedRung G J R' c₁ c₂ Y := by
  have hiff : ∀ y, IsDominantFor G (rungHeads J R' c₁) (rungHeads J R' c₂) y ↔
      IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y := fun y =>
    ⟨hR'.isDominantFor_of_rung_changed hG hJ h.toIsRungSystem h.one_le
      (fun a b hab hne => (hsame a b hab hne).symm) (hN.imp Eq.symm Eq.symm),
    h.isDominantFor_of_rung_changed hG hJ hR'.toIsRungSystem hR'.one_le hsame hN⟩
  refine ⟨hR', ?_⟩
  have : IsDominantSet G (rungHeads J R' c₁) (rungHeads J R' c₂) =
      IsDominantSet G (rungHeads J R c₁) (rungHeads J R c₂) :=
    funext fun Z => propext (and_congr_right' (forall₂_congr fun y _ => hiff y))
  exact this ▸ h.maximal

/-- Let `R` and `R'` be rung systems of a 3-connected graph `J` in a Berge graph that differ only in
the rung of `c₁c₂`, which has positive even length in both. Suppose that no vertex of the new rung
is `Y`-complete, and that the vertices in the set at `c₁` off the old rung are `Y`-complete. If `Y`
is a maximal dominant set for `R`, then it is one for `R'`. -/
theorem of_replaced_rung (h : IsDominatedRung G J R c₁ c₂ Y) (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hR' : IsEvenRung G J R' c₁ c₂)
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(c₁, c₂) → R' a b = R a b)
    (hends : ∀ x ∈ R' c₁ c₂, ¬ VertexComplete G x Y)
    (hN : ∀ n ∈ rungHeads J R c₁, n ∉ R c₁ c₂ → VertexComplete G n Y) :
    IsDominatedRung G J R' c₁ c₂ Y := by
  have hR := h.toIsRungSystem
  obtain ⟨p₁, p₂, hp, hp₁, hp₂⟩ := hR'.exists_isPathFrom h.adj
  obtain ⟨hp₁R, hp₂R⟩ := hp.ends_mem
  have hp₁N := (hp₁ p₁ hp₁R).mpr rfl
  have hp₂N := (hp₂ p₂ hp₂R).mpr rfl
  have hsame' : ∀ a b, J.Adj a b → s(a, b) ≠ s(c₁, c₂) → R a b = R' a b := fun a b hab hne =>
    (hsame a b hab hne).symm
  have hN₂ : ∀ n ∈ rungHeads J R c₂, n ∉ R c₁ c₂ → VertexComplete G n Y := fun n hn hnR =>
    h.symm.vertexComplete_of_replaced_rung hG hJ hR'.toIsRungSystem hR'.symm.one_le
      (fun a b hab hne => hsame a b hab fun he => hne (he.trans Sym2.eq_swap))
      h.symm.maximal.prop.1 h.symm.maximal.prop.2 ((hR'.mem_symm h.adj).mpr hp₂R) hp₂N
      (hends p₂ hp₂R) (fun n hn hnR => hN n hn fun hn' => hnR ((hR.mem_symm h.adj).mpr hn')) n hn
      fun hn' => hnR ((hR.mem_symm h.adj).mp hn')
  refine ⟨hR', ⟨h.maximal.prop.1, fun y hy => ?_⟩, fun Z hZ hYZ => ?_⟩
  · refine hR'.isDominantFor_of_adj h.adj (fun x hx hxR => ?_) fun x hx hxR => ?_ <;>
      obtain ⟨hx, hxR⟩ := hR.mem_rungHeads_of_notMem hR'.toIsRungSystem h.adj hsame hx hxR
    exacts [(hN x hx hxR y hy).symm, (hN₂ x hx hxR y hy).symm]
  -- a larger dominant set `Z` for `R'` is dominant for `R`, since only `p₁` and `p₂` in the two
  -- sets are not `Z`-complete
  have hZ' : ∀ {x p}, x ∉ R' c₁ c₂ → p ∈ R' c₁ c₂ → (¬ VertexComplete G x Z → x = p) →
      VertexComplete G x Z := fun hx hp hxp => by_contra fun hxZ => hx (hxp hxZ ▸ hp)
  have hends' : ∀ x ∈ R' c₁ c₂, ¬ VertexComplete G x Z := fun x hx hxZ =>
    hends x hx (hxZ.mono hYZ)
  refine h.maximal.le_of_ge ⟨hZ.1, fun y hy => hR.isDominantFor_of_adj h.adj (fun x hx hxR => ?_)
    fun x hx hxR => ?_⟩ hYZ <;>
    obtain ⟨hx, hxR⟩ := hR'.mem_rungHeads_of_notMem hR h.adj hsame' hx hxR
  · exact (hZ' hxR hp₁R (fun hxZ => hR'.subsingleton_diff_vertexComplete hG hJ hZ.1
      hZ.2 ⟨hx, hxZ⟩ ⟨hp₁N, hends' p₁ hp₁R⟩) y hy).symm
  · exact (hZ' hxR hp₂R (fun hxZ => hR'.symm.subsingleton_diff_vertexComplete hG hJ hZ.1
      (fun y hy => (hZ.2 y hy).symm) ⟨hx, hxZ⟩ ⟨hp₂N, hends' p₂ hp₂R⟩) y hy).symm

end IsDominatedRung

section Examples

/-- The path `0, 1, 2, 3` and a vertex `4` that is adjacent to all its vertices. -/
private def fanWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)]

private instance : DecidableRel fanWitness.Adj := fun x y => by
  unfold fanWitness; infer_instance

/-- The path `0, 1, 2`. -/
private def pathWitness : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2)]

private instance : DecidableRel pathWitness.Adj := fun x y => by
  unfold pathWitness; infer_instance

/-- The rung of `01` is the path `0, 1, 2`, and the rung of `12` is the vertex `3`. -/
private def rungWitness (u v : Fin 3) : List (Fin 5) :=
  if u = 2 ∨ v = 2 then [3] else if u = 0 then [0, 1, 2] else [2, 1, 0]

/-- The first vertices of the rungs at `0`, `1` and `2`. -/
private def headWitness : Fin 3 → List (Fin 5) := ![[0], [2, 3], [3]]

private theorem rungHeads_witness :
    rungHeads pathWitness rungWitness = fun u => {x | x ∈ headWitness u} := by
  funext u
  ext x
  have h : (∃ v, pathWitness.Adj u v ∧ (rungWitness u v).head? = some x) ↔ x ∈ headWitness u := by
    decide +revert
  exact h

private theorem isUVRung_witness {u v : Fin 3} (huv : pathWitness.Adj u v) :
    IsUVRung fanWitness pathWitness (fun u v => {x | x ∈ rungWitness u v})
      (rungHeads pathWitness rungWitness) u v (rungWitness u v) := by
  have h : IsPathFrom fanWitness [0, 1, 2] 0 2 :=
    IsPathFrom.cons_of_seesOnly (isPathFrom_pair (by decide)) ⟨by decide, by decide⟩
  refine ⟨huv, fun _ hx => hx, ?_⟩
  rw [rungHeads_witness]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h₂, hu, hv⟩ : u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 ∨
      rungWitness u v = [3] ∧ 3 ∈ headWitness u ∧ 3 ∈ headWitness v := by
    decide +revert
  · exact ⟨0, 2, h, by decide, by decide⟩
  · exact ⟨2, 0, h.reverse, by decide, by decide⟩
  · rw [h₂]
    exact ⟨3, 3, isPathFrom_singleton _ _, by simpa using hu, by simpa using hv⟩

private theorem isRungSystem_witness : IsRungSystem fanWitness pathWitness rungWitness :=
  ⟨isJStripSystem_of_rungs (fun u v => isUVRung_witness) (by decide) (by decide)
    (by rw [rungHeads_witness]; decide) (by rw [rungHeads_witness]; decide) ![false, true, false]
    (by decide), fun u v => isUVRung_witness, by decide⟩

/-- The rung of `01` has length two. The vertex `4` is adjacent to all vertices of the rung system,
and there is no other vertex, so `{4}` is a maximal dominant set. -/
example : IsDominatedRung fanWitness pathWitness rungWitness 0 1 {4} where
  toIsRungSystem := isRungSystem_witness
  adj := by decide
  even := by decide
  one_le := by decide
  maximal := by
    rw [rungHeads_witness]
    refine ⟨⟨anticonnectedSet_singleton 4, ?_⟩, fun Z hZ hYZ x hx => by_contra fun hx4 => ?_⟩
    · rintro _ rfl
      constructor <;> intro x hx y hy <;> revert x y <;> decide
    · obtain ⟨y, -, hy⟩ := hZ.1.exists_adj (hYZ rfl) hx (Ne.symm hx4)
      revert y
      decide

end Examples

end PaperLib.PerfectGraph
