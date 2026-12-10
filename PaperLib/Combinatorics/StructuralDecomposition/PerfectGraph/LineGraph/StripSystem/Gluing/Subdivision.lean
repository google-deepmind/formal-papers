/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Gluing the chosen rungs into a subdivision

Let `R` be a symmetric choice of rungs in a `J`-strip system, where `J` is 3-connected. To show that
the rungs form a line graph, this file first builds the graph `H` by hand. Fix a direction for each
edge of `J`. The vertices of `H` are the vertices of `J`, together with the vertices of the rungs
other than the first vertex of each rung in its fixed direction. For an edge `uv` in its fixed
direction with `R u v = x₀, …, xₖ`, the track of `uv` is `ι u, x₁, …, xₖ, ι v`. So the track has one
more vertex than the rung, and its `i`-th edge corresponds to the `i`-th vertex of the rung. The
file shows that these tracks form a subdivision of `J`. Tracks of different edges meet only at their
ends, because strips of different edges are disjoint.

## Main definitions

* `rungUnion`: the union of the chosen rungs
* `ChosenOrientation`: the fixed direction of an edge
* `IsChosenHead`: first vertices of rungs in the fixed direction
* `GluedVertex`: the vertex type of the glued graph
* `gluedEmb`: the glued vertex of a vertex of `G`

## Main results

* `exists_glued_subdivision`: the glued graph is a subdivision of `J`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The union of the vertex sets of the chosen rungs `R u v`, over all edges `uv` of `J`. This is
the set on which a choice of rungs forms a line graph. -/
def rungUnion {U : Type*} (J : SimpleGraph U) (R : U → U → List V) : Set V :=
  ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}

/-- The fixed direction of an edge of `J`: from the smaller end to the larger end, in the order on
`U` given by `Fintype.equivFin`. For `u ≠ v`, exactly one of `ChosenOrientation u v` and
`ChosenOrientation v u` holds. -/
@[expose] def ChosenOrientation {U : Type*} [Fintype U] (u v : U) : Prop :=
  ((Fintype.equivFin U u : Fin (Fintype.card U)) : ℕ)
    ≤ ((Fintype.equivFin U v : Fin (Fintype.card U)) : ℕ)

noncomputable instance {U : Type*} [Fintype U] : DecidableRel (ChosenOrientation (U := U)) :=
    fun u _v =>
  inferInstanceAs (Decidable (((Fintype.equivFin U u : Fin (Fintype.card U)) : ℕ) ≤ _))

/-- The vertex `x` is the first vertex of the rung on some edge of `J`, taken in its fixed
direction. These vertices are matched with branch-vertices of the glued graph, so they do not become
interior vertices of tracks. -/
def IsChosenHead {U : Type*} [Fintype U] (J : SimpleGraph U) (R : U → U → List V) (x : V) :
    Prop :=
  ∃ u v : U, J.Adj u v ∧ ChosenOrientation u v ∧ (R u v).head? = some x

/-- The vertex type of the glued subdivision: one vertex for each vertex of `J` (the
branch-vertices), and one for each vertex of `K` that is not a chosen rung head (the interior
vertices of the tracks). -/
abbrev GluedVertex {U : Type*} [Fintype U] (J : SimpleGraph U) (R : U → U → List V) : Type _ :=
  U ⊕ {x : V // x ∈ rungUnion J R ∧ ¬ IsChosenHead J R x}

/-! ## The construction -/

variable {U : Type*} [Fintype U]

/-! ### Small list facts -/

private theorem reverse_dropLast' {α : Type*}
    (l : List α) : l.reverse.dropLast = l.tail.reverse := by
  cases l with
  | nil => simp
  | cons a t => simp

private theorem reverse_tail' {α : Type*} (l : List α) : l.reverse.tail = l.dropLast.reverse := by
  have h := reverse_dropLast' l.reverse
  rw [List.reverse_reverse] at h
  rw [h, List.reverse_reverse]

private theorem head_notMem_tail {α : Type*} {l : List α} (hnd : l.Nodup) {x : α}
    (hh : l.head? = some x) : x ∉ l.tail := by
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some_inj] at hh
    subst hh
    simpa using (List.nodup_cons.mp hnd).1

private theorem getLast?_concat' {α : Type*} (l : List α) (a : α) : (l ++
    [a]).getLast? = some a := by
  rw [List.getLast?_append_cons]
  rfl

private theorem getLast_notMem_dropLast {α : Type*} {l : List α} (hnd : l.Nodup) {x : α}
    (hh : l.getLast? = some x) : x ∉ l.dropLast := by
  have hne : l ≠ [] := by rintro rfl; simp at hh
  have hx : l.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at hh
    exact Option.some_injective _ hh
  have heq : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
  rw [hx] at heq
  intro hmem
  rw [← heq, List.nodup_append] at hnd
  exact hnd.2.2 x hmem x (by simp) rfl

private theorem mem_tail_of_ne {α : Type*} {l : List α} {x y : α} (hx : x ∈ l)
    (hh : l.head? = some y) (hne : x ≠ y) : x ∈ l.tail := by
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some_inj] at hh
    rcases List.mem_cons.mp hx with h | h
    · exact absurd (h.trans hh) hne
    · exact h

private theorem mem_dropLast_of_ne {α : Type*} {l : List α} {x y : α} (hx : x ∈ l)
    (hh : l.getLast? = some y) (hne : x ≠ y) : x ∈ l.dropLast := by
  have hne' : l ≠ [] := by rintro rfl; simp at hh
  have hy : l.getLast hne' = y := by
    rw [List.getLast?_eq_some_getLast hne'] at hh
    exact Option.some_injective _ hh
  have heq : l.dropLast ++ [l.getLast hne'] = l := List.dropLast_append_getLast hne'
  rw [hy] at heq
  rw [← heq] at hx
  rcases List.mem_append.mp hx with h | h
  · exact h
  · exact absurd (List.mem_singleton.mp h) hne

/-! ### Orientation -/

private theorem orient_total (u v : U) : ChosenOrientation u v ∨ ChosenOrientation v u :=
    le_total _ _

private theorem orient_antisymm {u v : U} (h1 : ChosenOrientation u v) (h2 : ChosenOrientation v u)
    : u = v :=
  (Fintype.equivFin U).injective (Fin.ext (le_antisymm h1 h2))

/-! ### The defining data -/

/-- The glued vertex for a vertex `x` of `G`: the interior vertex for `x` when `x` lies on a rung
and is not a first vertex in the fixed direction, and the value `Sum.inl u₀` otherwise. -/
@[expose] noncomputable def gluedEmb (J : SimpleGraph U) (R : U → U → List V) (u₀ : U) (x : V) :
    GluedVertex J R :=
  @dite (GluedVertex J R) (x ∈ rungUnion J R ∧ ¬ IsChosenHead J R x) (Classical.dec _)
    (fun h => Sum.inr ⟨x, h⟩) (fun _ => Sum.inl u₀)

/-- The rung vertices that become interior vertices of the track along `uv`, listed in the
order in which the track (run from `u` to `v`) meets them. -/
private noncomputable def interiorRung (R : U → U → List V) (u v : U) : List V :=
  if ChosenOrientation u v then (R u v).tail else (R u v).dropLast

/-- The track of the glued graph along the edge `uv`, run from `u` to `v`. -/
private noncomputable def gluedTrack (J : SimpleGraph U) (R : U → U → List V) (u₀ u v : U) :
    List (GluedVertex J R) :=
  Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])

/-- The glued graph: its edges are exactly the edges of the tracks. -/
private noncomputable def gluedGraph (J : SimpleGraph U) (R : U → U → List V) (u₀ : U) :
    SimpleGraph (GluedVertex J R) :=
  SimpleGraph.fromEdgeSet
    (⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (gluedTrack J R u₀ u v))

/-- `x` is the rung vertex corresponding to the edge `e` of the glued graph. -/
private def DictPred (J : SimpleGraph U) (R : U → U → List V) (u₀ : U)
    (e : Sym2 (GluedVertex J R)) (x : V) : Prop :=
  ∃ (u v : U) (i : ℕ) (a b : GluedVertex J R), J.Adj u v ∧ ChosenOrientation u v ∧
    (gluedTrack J R u₀ u v)[i]? = some a ∧ (gluedTrack J R u₀ u v)[i + 1]? = some b ∧
    (R u v)[i]? = some x ∧ e = s(a, b)

/-- The edge dictionary. -/
private noncomputable def gluedDict (J : SimpleGraph U) (R : U → U → List V) (u₀ : U) (x₀ : V)
    (e : Sym2 (GluedVertex J R)) : V :=
  @dite V (∃ x : V, DictPred J R u₀ e x) (Classical.dec _)
    (fun h => h.choose) (fun _ => x₀)

/-! ### Basic properties -/

variable {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R : U → U → List V} {u₀ : U}

omit [Fintype V] [DecidableEq V] [Fintype U] in
private theorem mem_rungUnion {u v : U} (huv : J.Adj u v) {x : V} (hx : x ∈ R u v) :
    x ∈ rungUnion J R := by
  simp only [rungUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨u, v, huv, hx⟩

omit [Fintype V] [DecidableEq V] [Fintype U] in
private theorem rungUnion_elim {x : V}
    (hx : x ∈ rungUnion J R) : ∃ u v : U, J.Adj u v ∧ x ∈ R u v := by
  simp only [rungUnion, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
  obtain ⟨a, b, hab, hxab⟩ := hx
  exact ⟨a, b, hab, hxab⟩

omit [Fintype V] [DecidableEq V] [Fintype U] in
private theorem rung_ne_nil (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    {u v : U} (huv : J.Adj u v) : R u v ≠ [] := by
  obtain ⟨s, t, hp, -, -⟩ := rung_isPath (hR u v huv)
  exact hp.1.1

omit [Fintype V] [DecidableEq V] [Fintype U] in
private theorem rung_nodup (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    {u v : U} (huv : J.Adj u v) : (R u v).Nodup := by
  obtain ⟨s, t, hp, -, -⟩ := rung_isPath (hR u v huv)
  exact hp.1.2.1

omit [DecidableEq V] [Fintype V] [Fintype U] in
private theorem rung_length_pos (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    {u v : U} (huv : J.Adj u v) : 0 < (R u v).length :=
  List.length_pos_of_ne_nil (rung_ne_nil hR huv)

omit [Fintype V] [DecidableEq V] in
private theorem emb_eq_inr {x : V} (h : x ∈ rungUnion J R ∧ ¬ IsChosenHead J R x) :
    gluedEmb J R u₀ x = Sum.inr ⟨x, h⟩ := dite_eq_left h

omit [Fintype V] [DecidableEq V] in
private theorem interiorRung_pos {u v : U} (hor : ChosenOrientation u v) :
    interiorRung R u v = (R u v).tail := ite_eq_left hor

omit [Fintype V] [DecidableEq V] in
private theorem interiorRung_neg {u v : U} (hor : ¬ ChosenOrientation u v) :
    interiorRung R u v = (R u v).dropLast := ite_eq_right hor

omit [DecidableEq V] [Fintype V] in
private theorem interiorRung_subset [Finite V] {u v : U} {x : V} (hx : x ∈ interiorRung R u v) : x ∈
    R u v := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · rw [interiorRung_pos hor] at hx
    exact List.mem_of_mem_tail hx
  · rw [interiorRung_neg hor] at hx
    exact List.dropLast_subset _ hx

omit [DecidableEq V] [Fintype V] in
private theorem interiorRung_nodup [Finite V] (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v
    (R u v))
    {u v : U} (huv : J.Adj u v) : (interiorRung R u v).Nodup := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · rw [interiorRung_pos hor]
    exact (rung_nodup hR huv).tail
  · rw [interiorRung_neg hor]
    exact List.Sublist.nodup (List.dropLast_sublist _) (rung_nodup hR huv)

omit [DecidableEq V] [Fintype V] in
private theorem interiorRung_length [Finite V]
    {u v : U} : (interiorRung R u v).length = (R u v).length - 1 := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · rw [interiorRung_pos hor, List.length_tail]
  · rw [interiorRung_neg hor, List.length_dropLast]

omit [DecidableEq V] [Fintype V] in
/-- The key membership fact: every vertex that the track along `uv` uses in its interior really
is a legitimate interior vertex, i.e. it lies in the rung union and is not a chosen head. -/
private theorem interiorRung_mem_ok [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) {x : V} (hx : x ∈ interiorRung R u v) :
    x ∈ rungUnion J R ∧ ¬ IsChosenHead J R x := by
  classical
  have := Fintype.ofFinite V
  have hxR : x ∈ R u v := interiorRung_subset hx
  refine ⟨mem_rungUnion huv hxR, ?_⟩
  rintro ⟨u', v', hu'v', hor', hhead⟩
  have hxR' : x ∈ R u' v' := List.mem_of_mem_head? hhead
  have h1 : x ∈ S u v := rung_subset_strip (hR u v huv) x hxR
  have h2 : x ∈ S u' v' := rung_subset_strip (hR u' v' hu'v') x hxR'
  have hedge : s(u, v) = s(u', v') := by
    by_contra hne
    exact Set.disjoint_left.mp (strip_disjoint hSN huv hu'v' hne) h1 h2
  rcases Sym2.eq_iff.mp hedge with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · subst hu; subst hv
    rw [interiorRung_pos hor'] at hx
    exact head_notMem_tail (rung_nodup hR huv) hhead hx
  · subst hu; subst hv
    -- here `hor' : Orient v u`
    have hnor : ¬ ChosenOrientation (U := U) u v := by
      intro hc
      exact huv.ne (orient_antisymm hc hor')
    rw [interiorRung_neg hnor] at hx
    have hhead' : (R u v).getLast? = some x := by
      rw [hRsymm u v huv, List.head?_reverse] at hhead
      exact hhead
    exact getLast_notMem_dropLast (rung_nodup hR huv) hhead' hx

omit [DecidableEq V] [Fintype V] in
/-- Conversely: a vertex of a rung which is not a chosen head really is an interior vertex of
the track along that edge. -/
private theorem mem_interiorRung_of_not_chosenHead [Finite V]
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) {x : V} (hx : x ∈ R u v)
    (hnot : ¬ IsChosenHead J R x) : x ∈ interiorRung R u v := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · rw [interiorRung_pos hor]
    obtain ⟨y, hy⟩ : ∃ y, (R u v).head? = some y := by
      rcases hl : R u v with _ | ⟨a, t⟩
      · exact absurd hl (rung_ne_nil hR huv)
      · exact ⟨a, rfl⟩
    refine mem_tail_of_ne hx hy ?_
    rintro rfl
    exact hnot ⟨u, v, huv, hor, hy⟩
  · have hor' : ChosenOrientation (U := U) v u := (orient_total u v).resolve_left hor
    rw [interiorRung_neg hor]
    obtain ⟨y, hy⟩ : ∃ y, (R u v).getLast? = some y :=
      ⟨(R u v).getLast (rung_ne_nil hR huv), List.getLast?_eq_some_getLast _⟩
    refine mem_dropLast_of_ne hx hy ?_
    rintro rfl
    refine hnot ⟨v, u, huv.symm, hor', ?_⟩
    rw [hRsymm u v huv, List.head?_reverse]
    exact hy

omit [DecidableEq V] [Fintype V] in
private theorem emb_mem_interior [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) {x : V} (hx : x ∈ interiorRung R u v) :
    gluedEmb J R u₀ x = Sum.inr ⟨x, interiorRung_mem_ok hSN hR hRsymm huv hx⟩ :=
  emb_eq_inr _

/-! ### Structure of the tracks -/

omit [Fintype V] [DecidableEq V] in
private theorem gluedTrack_head (J : SimpleGraph U) (R : U → U → List V) (u₀ u v : U) :
    (gluedTrack J R u₀ u v).head? = some (Sum.inl u) := rfl

omit [Fintype V] [DecidableEq V] in
private theorem gluedTrack_getLast (J : SimpleGraph U) (R : U → U → List V) (u₀ u v : U) :
    (gluedTrack J R u₀ u v).getLast? = some (Sum.inl v) := by
  -- unfold the goal: the steps below need this form
  change (Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])).getLast? = _
  rw [← List.cons_append]
  exact getLast?_concat' _ _

omit [Fintype V] [DecidableEq V] in
private theorem gluedTrack_interior (J : SimpleGraph U) (R : U → U → List V) (u₀ u v : U) :
    trackInterior (gluedTrack J R u₀ u v) = (interiorRung R u v).map (gluedEmb J R u₀) := by
  -- unfold the goal: the steps below need this form
  change ((Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl
      v])).tail).dropLast = _
  simp

omit [DecidableEq V] [Fintype V] in
private theorem gluedTrack_length [Finite V] (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v
    (R u v))
    {u v : U} (huv : J.Adj u v) :
    (gluedTrack J R u₀ u v).length = (R u v).length + 1 := by
  classical
  have := Fintype.ofFinite V
  have h1 : (interiorRung R u v).length = (R u v).length - 1 := interiorRung_length
  have h2 : 0 < (R u v).length := rung_length_pos hR huv
  -- unfold the goal: the steps below need this form
  change (Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])).length = _
  simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
  omega

omit [DecidableEq V] [Fintype V] in
private theorem gluedTrack_nodup [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) : (gluedTrack J R u₀ u v).Nodup := by
  classical
  have := Fintype.ofFinite V
  have hmapinr : ∀ x ∈ interiorRung R u v, ∃ y : {z : V // z ∈ rungUnion J R ∧
      ¬ IsChosenHead J R z}, gluedEmb J R u₀ x = Sum.inr y := by
    intro x hx
    exact ⟨⟨x, interiorRung_mem_ok hSN hR hRsymm huv hx⟩, emb_mem_interior hSN hR hRsymm huv hx⟩
  have hmapnodup : ((interiorRung R u v).map (gluedEmb J R u₀)).Nodup := by
    refine List.Nodup.map_on ?_ (interiorRung_nodup hR huv)
    intro a ha b hb hab
    rw [emb_mem_interior hSN hR hRsymm huv ha, emb_mem_interior hSN hR hRsymm huv hb] at hab
    have := Sum.inr_injective hab
    exact congrArg Subtype.val this
  -- unfold the goal: the steps below need this form
  change (Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])).Nodup
  rw [List.nodup_cons]
  constructor
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
      rw [emb_mem_interior hSN hR hRsymm huv hx] at hxe
      exact absurd hxe (by simp)
    · rw [List.mem_singleton] at h
      exact huv.ne (Sum.inl_injective h)
  · rw [List.nodup_append]
    refine ⟨hmapnodup, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp ha
    rw [emb_mem_interior hSN hR hRsymm huv hx] at hxe
    rw [← hxe]
    simp

omit [DecidableEq V] [Fintype V] in
private theorem interiorRung_reverse [Finite V]
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) :
    interiorRung R v u = (interiorRung R u v).reverse := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · have hnor : ¬ ChosenOrientation (U := U) v u := by
      intro hc; exact huv.ne (orient_antisymm hor hc)
    rw [interiorRung_neg hnor, interiorRung_pos hor, hRsymm u v huv, reverse_dropLast']
  · have hor' : ChosenOrientation (U := U) v u := (orient_total u v).resolve_left hor
    rw [interiorRung_pos hor', interiorRung_neg hor, hRsymm u v huv, reverse_tail']

omit [DecidableEq V] [Fintype V] in
private theorem gluedTrack_reverse [Finite V]
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) :
    gluedTrack J R u₀ v u = (gluedTrack J R u₀ u v).reverse := by
  classical
  have := Fintype.ofFinite V
  -- unfold the goal: the steps below need this form
  change Sum.inl v :: ((interiorRung R v u).map (gluedEmb J R u₀) ++ [Sum.inl u])
      = (Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])).reverse
  rw [interiorRung_reverse hRsymm huv]
  simp

/-! ### The glued graph -/

omit [Fintype V] [DecidableEq V] in
private theorem mem_union_of_trackEdge {u v : U} (huv : J.Adj u v)
    {e : Sym2 (GluedVertex J R)} (he : e ∈ trackEdges (gluedTrack J R u₀ u v)) :
    e ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), trackEdges (gluedTrack J R u₀ a b) := by
  simp only [Set.mem_iUnion]
  exact ⟨u, v, huv, he⟩

omit [DecidableEq V] [Fintype V] in
private theorem gluedGraph_adj_of_trackEdge [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) (i : ℕ) (hi : i + 1 < (gluedTrack J R u₀ u v).length) :
    (gluedGraph J R u₀).Adj ((gluedTrack J R u₀ u v)[i]'(by omega))
      ((gluedTrack J R u₀ u v)[i + 1]'hi) := by
  classical
  have := Fintype.ofFinite V
  rw [gluedGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨mem_union_of_trackEdge huv ⟨i, hi, rfl⟩, ?_⟩
  intro hcon
  have := (List.Nodup.getElem_inj_iff (gluedTrack_nodup hSN hR hRsymm huv)).mp hcon
  omega

omit [DecidableEq V] [Fintype V] in
private theorem gluedTrack_isTrackFrom [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) :
    IsTrackFrom (gluedGraph J R u₀) (gluedTrack J R u₀ u v) (Sum.inl u) (Sum.inl v) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨⟨?_, gluedTrack_nodup hSN hR hRsymm huv, ?_⟩, gluedTrack_head J R u₀ u v,
    gluedTrack_getLast J R u₀ u v⟩
  · -- unfold the goal: the steps below need this form
    change Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v]) ≠ []
    simp
  · intro i hi
    exact gluedGraph_adj_of_trackEdge hSN hR hRsymm huv i hi

/-! ### Tracks on distinct edges of `J` meet only at their ends -/

omit [DecidableEq V] [Fintype V] in
private theorem trackInterior_mem_elim [Finite V] {u v : U} {w : GluedVertex J R}
    (hw : w ∈ trackInterior (gluedTrack J R u₀ u v)) :
    ∃ x ∈ interiorRung R u v, gluedEmb J R u₀ x = w := by
  classical
  have := Fintype.ofFinite V
  rw [gluedTrack_interior] at hw
  exact List.mem_map.mp hw

omit [Fintype V] [DecidableEq V] in
private theorem gluedTrack_mem_elim {u v : U} {w : GluedVertex J R}
    (hw : w ∈ gluedTrack J R u₀ u v) :
    w = Sum.inl u ∨ w = Sum.inl v ∨ ∃ x ∈ interiorRung R u v, gluedEmb J R u₀ x = w := by
  have hw' : w ∈ Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v]) := hw
  rcases List.mem_cons.mp hw' with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h' | h'
    · exact Or.inr (Or.inr (List.mem_map.mp h'))
    · exact Or.inr (Or.inl (List.mem_singleton.mp h'))

omit [DecidableEq V] [Fintype V] in
private theorem gluedTrack_disjoint [Finite V] (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    (u v u' v' : U) (huv : J.Adj u v) (hu'v' : J.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    (w : GluedVertex J R) (hw : w ∈ trackInterior (gluedTrack J R u₀ u v)) :
    w ∉ gluedTrack J R u₀ u' v' := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx, hxe⟩ := trackInterior_mem_elim hw
  intro hmem
  rcases gluedTrack_mem_elim hmem with h | h | ⟨y, hy, hye⟩
  · rw [← hxe, emb_mem_interior hSN hR hRsymm huv hx] at h
    exact absurd h (by simp)
  · rw [← hxe, emb_mem_interior hSN hR hRsymm huv hx] at h
    exact absurd h (by simp)
  · rw [← hxe, emb_mem_interior hSN hR hRsymm huv hx,
      emb_mem_interior hSN hR hRsymm hu'v' hy] at hye
    have hxy : y = x := by
      have h' := Sum.inr_injective hye
      simpa using h'
    subst hxy
    have h1 : y ∈ S u v := rung_subset_strip (hR u v huv) y
      (interiorRung_subset hx)
    have h2 : y ∈ S u' v' := rung_subset_strip (hR u' v' hu'v') y
      (interiorRung_subset hy)
    exact Set.disjoint_left.mp (strip_disjoint hSN huv hu'v' hne) h1 h2

/-! ### The edge dictionary -/

omit [Fintype V] [DecidableEq V] in
private theorem gluedDict_spec {x₀ : V} {e : Sym2 (GluedVertex J R)}
    (h : ∃ x : V, DictPred J R u₀ e x) : DictPred J R u₀ e (gluedDict J R u₀ x₀ e) := by
  have hd : gluedDict J R u₀ x₀ e = h.choose := dite_eq_left h
  rw [hd]
  exact h.choose_spec

omit [DecidableEq V] [Fintype V] in
private theorem dictPred_of [Finite V] (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    {u v : U} (huv : J.Adj u v) (i : ℕ) (a b : GluedVertex J R) (x : V)
    (ha : (gluedTrack J R u₀ u v)[i]? = some a)
    (hb : (gluedTrack J R u₀ u v)[i + 1]? = some b)
    (hx : (R u v)[i]? = some x) : DictPred J R u₀ s(a, b) x := by
  classical
  have := Fintype.ofFinite V
  by_cases hor : ChosenOrientation (U := U) u v
  · exact ⟨u, v, i, a, b, huv, hor, ha, hb, hx, rfl⟩
  · have hor' : ChosenOrientation (U := U) v u := (orient_total u v).resolve_left hor
    obtain ⟨hia, hqa⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hib, hqb⟩ := List.getElem?_eq_some_iff.mp hb
    set m := (R u v).length with hm
    have hqlen : (gluedTrack J R u₀ u v).length = m + 1 := gluedTrack_length hR huv
    have hrvu : R v u = (R u v).reverse := hRsymm u v huv
    have hq'len : (gluedTrack J R u₀ v u).length = m + 1 := by
      rw [gluedTrack_length hR huv.symm, hrvu, List.length_reverse]
    have hq : gluedTrack J R u₀ v u = (gluedTrack J R u₀ u v).reverse :=
      gluedTrack_reverse hRsymm huv
    have him : i < m := by omega
    refine ⟨v, u, m - 1 - i, b, a, huv.symm, hor', ?_, ?_, ?_, Sym2.eq_swap⟩
    · refine List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩
      have e1 : (gluedTrack J R u₀ v u)[m - 1 - i]'(by omega)
          = ((gluedTrack J R u₀ u v).reverse)[m - 1 - i]'(by rw [List.length_reverse]; omega) :=
        List.getElem_of_eq hq _
      rw [e1, List.getElem_reverse]
      rw [getElem_eq_of_index_eq (gluedTrack J R u₀ u v)
        (show (gluedTrack J R u₀ u v).length - 1 - (m - 1 - i) = i + 1 by omega) _ hib]
      exact hqb
    · refine List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩
      have e1 : (gluedTrack J R u₀ v u)[m - 1 - i + 1]'(by omega)
          = ((gluedTrack J R u₀ u v).reverse)[m - 1 - i + 1]'
            (by rw [List.length_reverse]; omega) :=
        List.getElem_of_eq hq _
      rw [e1, List.getElem_reverse]
      rw [getElem_eq_of_index_eq (gluedTrack J R u₀ u v)
        (show (gluedTrack J R u₀ u v).length - 1 - (m - 1 - i + 1) = i by omega) _ hia]
      exact hqa
    · obtain ⟨hix, hrx⟩ := List.getElem?_eq_some_iff.mp hx
      refine List.getElem?_eq_some_iff.mpr ⟨by rw [hrvu, List.length_reverse]; omega, ?_⟩
      have e1 : (R v u)[m - 1 - i]'(by rw [hrvu, List.length_reverse]; omega)
          = ((R u v).reverse)[m - 1 - i]'(by rw [List.length_reverse]; omega) :=
        List.getElem_of_eq hrvu _
      rw [e1, List.getElem_reverse]
      rw [getElem_eq_of_index_eq (R u v)
        (show (R u v).length - 1 - (m - 1 - i) = i by omega) _ hix]
      exact hrx

/-- The edge dictionary: the `i`-th edge of the glued track along `uv` is sent by `gluedDict` to the
`i`-th vertex of the rung `R u v`. -/
private theorem gluedDict_getElem {V : Type*} [Finite V] {U : Type*} [Fintype U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} {R : U → U → List V}
    (hR : ∀ (u v : U), J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ (u v : U), J.Adj u v → R v u = (R u v).reverse) {u₀ : U} {x₀ : V}
    (h9 : ∀ (u v : U), J.Adj u v → (gluedTrack J R u₀ u v).length = (R u v).length + 1)
    (huniq : ∀ (e : Sym2 (GluedVertex J R)) (x y : V), DictPred J R u₀ e x → DictPred J R u₀ e y →
      x = y) :
    ∀ (u v : U), J.Adj u v → ∀ (i : ℕ) (hi : i + 1 < (gluedTrack J R u₀ u v).length),
      (R u v)[i]? = some (gluedDict J R u₀ x₀ s((gluedTrack J R u₀ u v)[i],
      (gluedTrack J R u₀ u v)[i + 1])) := by
  have := Fintype.ofFinite V
  intro u v huv i hi
  have hlt : i < (R u v).length := by have := h9 u v huv; omega
  have hx : (R u v)[i]? = some ((R u v)[i]'hlt) := List.getElem?_eq_getElem hlt
  have hp : DictPred J R u₀
      s((gluedTrack J R u₀ u v)[i]'(by omega),
        (gluedTrack J R u₀ u v)[i + 1]'hi) ((R u v)[i]'hlt) :=
    dictPred_of hR hRsymm huv i _ _ _ (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem hi) hx
  have hex : ∃ z : V, DictPred J R u₀
      s((gluedTrack J R u₀ u v)[i]'(by omega),
        (gluedTrack J R u₀ u v)[i + 1]'hi) z := ⟨_, hp⟩
  have := huniq _ _ _ hp (gluedDict_spec (x₀ := x₀) hex)
  rw [hx, this]

/-- Run in its chosen direction, the glued track along `uv` is `inl u`, then the vertices of the
rung `R u v` after the first, then `inl v`. -/
private theorem gluedTrack_map_of_chosenOrientation {V : Type*} [Finite V] {U : Type*} [Fintype U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {R : U → U → List V}
    (hR : ∀ (u v : U), J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ (u v : U), J.Adj u v → R v u = (R u v).reverse) {u₀ : U} :
    ∀ (u v : U), J.Adj u v → ChosenOrientation u v →
      List.map (Sum.map id Subtype.val) (gluedTrack J R u₀ u v) = Sum.inl u :: (List.map Sum.inr (R
      u v).tail ++ [Sum.inl v]) := by
  have := Fintype.ofFinite V
  intro u v huv hor
  have key : (interiorRung R u v).map
      ((Sum.map id Subtype.val : GluedVertex J R → U ⊕ V) ∘ (gluedEmb J R u₀))
      = (R u v).tail.map (Sum.inr : V → U ⊕ V) := by
    rw [interiorRung_pos hor]
    refine List.map_congr_left ?_
    intro x hx
    have hxI : x ∈ interiorRung R u v := by rw [interiorRung_pos hor]; exact hx
    -- unfold the goal: the steps below need this form
    change Sum.map id Subtype.val (gluedEmb J R u₀ x) = _
    rw [emb_mem_interior hSN hR hRsymm huv hxI]
    rfl
  -- unfold the goal: the steps below need this form
  change ((Sum.inl u :: ((interiorRung R u v).map (gluedEmb J R u₀) ++ [Sum.inl v])).map
    (Sum.map id Subtype.val)) = _
  rw [List.map_cons, List.map_append, List.map_map, List.map_singleton, key]
  rfl

/-- The edges of the glued graph are exactly the edges of the glued tracks. -/
private theorem gluedGraph_edgeSet_eq {V : Type*} [Finite V] {U : Type*} [Fintype U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {R : U → U → List V}
    (hR : ∀ (u v : U), J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ (u v : U), J.Adj u v → R v u = (R u v).reverse) {u₀ : U} :
    (gluedGraph J R u₀).edgeSet = ⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v),
      trackEdges (gluedTrack J R u₀ u v) := by
  have := Fintype.ofFinite V
  rw [gluedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  simp only [Set.mem_iUnion] at h
  obtain ⟨u, v, huv, i, hi, rfl⟩ := h
  intro hdiag
  simp only [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  have := (List.Nodup.getElem_inj_iff (gluedTrack_nodup hSN hR hRsymm huv)).mp hdiag
  omega

/-- Every vertex of the glued graph is `inl u` for a vertex `u` of `J`, or an interior vertex of a
glued track. -/
private theorem gluedVertex_cases {V : Type*} [Finite V] {U : Type*} [Fintype U] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} {R : U → U → List V}
    (hR : ∀ (u v : U), J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ (u v : U), J.Adj u v → R v u = (R u v).reverse) {u₀ : U} :
    ∀ (w : GluedVertex J R), (∃ (u : U), w = Sum.inl u) ∨ ∃ (u : U) (v : U), J.Adj u v ∧
      w ∈ trackInterior (gluedTrack J R u₀ u v) := by
  have := Fintype.ofFinite V
  intro w
  cases w with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr y =>
    obtain ⟨u, v, huv, hmem⟩ := rungUnion_elim y.2.1
    refine Or.inr ⟨u, v, huv, ?_⟩
    have hyI : (y : V) ∈ interiorRung R u v :=
      mem_interiorRung_of_not_chosenHead hR hRsymm huv hmem y.2.2
    rw [gluedTrack_interior]
    refine List.mem_map.mpr ⟨(y : V), hyI, ?_⟩
    rw [emb_eq_inr y.2]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `R`
be a symmetric choice of rungs. Then there are a graph `Hs` on `GluedVertex J R`, tracks `T u v` and
a map `ρ` from pairs of vertices of `Hs` to `V` with these properties. The map `Sum.inl` and the
tracks satisfy the eight conditions of a subdivision of `J`. Each `T u v` has one more vertex than
`R u v`, and for an edge in its fixed direction with `R u v = x₀, …, xₖ`, the track is `ι u, x₁, …,
xₖ, ι v`. Finally, `ρ` sends the `i`-th edge of `T u v` to the `i`-th vertex of `R u v`. -/
theorem exists_glued_subdivision [Finite V] {U : Type*} [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (R : U → U → List V) (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse) :
    ∃ (Hs : SimpleGraph (GluedVertex J R)) (T : U → U → List (GluedVertex J R))
      (ρ : Sym2 (GluedVertex J R) → V),
      -- Condition 1: `ι = Sum.inl` embeds `V(J)` into `V(Hs)`
      Function.Injective (Sum.inl : U → GluedVertex J R) ∧
      -- Condition 2: each `T u v` is a track of `Hs` from `inl u` to `inl v`
      (∀ u v : U, J.Adj u v → IsTrackFrom Hs (T u v) (Sum.inl u) (Sum.inl v)) ∧
      -- Condition 3: each track has at least one edge
      (∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v)) ∧
      -- Condition 4: the family is edge-indexed
      (∀ u v : U, J.Adj u v → T v u = (T u v).reverse) ∧
      -- Condition 5: distinct edges of `J` carry vertex-disjoint tracks, except at their ends
      (∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
        ∀ w ∈ trackInterior (T u v), w ∉ T u' v') ∧
      -- Condition 6: interior vertices of a track are new
      (∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v),
        w ∉ Set.range (Sum.inl : U → GluedVertex J R)) ∧
      -- Condition 7: `Hs` has no other vertices
      (∀ w : GluedVertex J R, (∃ u : U, w = Sum.inl u) ∨
        ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v)) ∧
      -- Condition 8: `Hs` has no other edges
      (Hs.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v)) ∧
      -- the track along `uv` has one vertex more than the rung `R u v`
      (∀ u v : U, J.Adj u v → (T u v).length = (R u v).length + 1) ∧
      -- run in its chosen direction, the track is `[inl u, inr x₁, …, inr x_k, inl v]`
      (∀ u v : U, J.Adj u v → ChosenOrientation u v →
        (T u v).map (Sum.map id Subtype.val)
          = (Sum.inl u : U ⊕ V) :: ((R u v).tail.map (Sum.inr : V → U ⊕ V)
              ++ [(Sum.inl v : U ⊕ V)])) ∧
      -- the edge dictionary: the `i`-th edge of `T u v` is the `i`-th vertex of `R u v`
      (∀ u v : U, J.Adj u v → ∀ (i : ℕ) (hi : i + 1 < (T u v).length),
        (R u v)[i]? = some (ρ s((T u v)[i]'(by omega), (T u v)[i + 1]'hi))) := by
  have := Fintype.ofFinite V
  classical
  have hcard : 3 < Nat.card U := hJ.1
  obtain ⟨u₀⟩ : Nonempty U := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨v₀, hv₀⟩ := exists_adj_of_three_connected J hJ u₀
  obtain ⟨x₀, -⟩ := List.exists_mem_of_ne_nil _ (rung_ne_nil hR hv₀)
  -- Condition 2.
  have h2 : ∀ u v : U, J.Adj u v → IsTrackFrom (gluedGraph J R u₀)
      (gluedTrack J R u₀ u v) (Sum.inl u) (Sum.inl v) :=
    fun u v huv => gluedTrack_isTrackFrom hSN hR hRsymm huv
  -- Condition 9.
  have h9 : ∀ u v : U, J.Adj u v →
      (gluedTrack J R u₀ u v).length = (R u v).length + 1 :=
    fun u v huv => gluedTrack_length hR huv
  -- Condition 3.
  have h3 : ∀ u v : U, J.Adj u v → 1 ≤ trackLength (gluedTrack J R u₀ u v) := by
    intro u v huv
    have ha := h9 u v huv
    have hb := rung_length_pos hR huv
    simp only [trackLength]
    omega
  -- Condition 4.
  have h4 : ∀ u v : U, J.Adj u v →
      gluedTrack J R u₀ v u = (gluedTrack J R u₀ u v).reverse :=
    fun u v huv => gluedTrack_reverse hRsymm huv
  -- Condition 5.
  have h5 : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (gluedTrack J R u₀ u v), w ∉ gluedTrack J R u₀ u' v' :=
    fun u v u' v' huv hu'v' hne w hw =>
      gluedTrack_disjoint hSN hR hRsymm u v u' v' huv hu'v' hne w hw
  -- Condition 6.
  have h6 : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (gluedTrack J R u₀ u v),
      w ∉ Set.range (Sum.inl : U → GluedVertex J R) := by
    intro u v huv w hw
    obtain ⟨x, hx, hxe⟩ := trackInterior_mem_elim hw
    rw [emb_mem_interior hSN hR hRsymm huv hx] at hxe
    rintro ⟨a, ha⟩
    rw [← hxe] at ha
    exact absurd ha (by simp)
  -- Condition 7.
  have h7 : ∀ w : GluedVertex J R, (∃ u : U, w = Sum.inl u) ∨
      ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (gluedTrack J R u₀ u v) :=
    gluedVertex_cases hR hRsymm
  -- Condition 8.
  have h8 : (gluedGraph J R u₀).edgeSet
      = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (gluedTrack J R u₀ u v) :=
    gluedGraph_edgeSet_eq hSN hR hRsymm
  -- Condition 10.
  have h10 : ∀ u v : U, J.Adj u v → ChosenOrientation u v →
      (gluedTrack J R u₀ u v).map (Sum.map id Subtype.val)
        = (Sum.inl u : U ⊕ V) :: ((R u v).tail.map (Sum.inr : V → U ⊕ V)
            ++ [(Sum.inl v : U ⊕ V)]) :=
    gluedTrack_map_of_chosenOrientation hSN hR hRsymm
  -- Condition 11.
  have hedgedisj : ∀ (u v u' v' : U), J.Adj u v → J.Adj u' v' →
      ∀ f : Sym2 (GluedVertex J R), f ∈ trackEdges (gluedTrack J R u₀ u v) →
        f ∈ trackEdges (gluedTrack J R u₀ u' v') → s(u, v) = s(u', v') :=
    fun u v u' v' huv hu'v' f hf1 hf2 =>
      trackEdges_disjoint Sum.inl_injective h2 h3 h5 u v u' v' huv hu'v' f hf1 hf2
  have huniq : ∀ (e : Sym2 (GluedVertex J R)) (x y : V),
      DictPred J R u₀ e x → DictPred J R u₀ e y → x = y := by
    rintro e x y ⟨u, v, i, a, b, huv, hor, ha, hb, hx, rfl⟩
      ⟨u', v', i', a', b', hu'v', hor', ha', hb', hy, he⟩
    obtain ⟨hia, hqa⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hib, hqb⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨hia', hqa'⟩ := List.getElem?_eq_some_iff.mp ha'
    obtain ⟨hib', hqb'⟩ := List.getElem?_eq_some_iff.mp hb'
    have hf1 : s(a, b) ∈ trackEdges (gluedTrack J R u₀ u v) := ⟨i, hib, by rw [hqa, hqb]⟩
    have hf2 : s(a, b) ∈ trackEdges (gluedTrack J R u₀ u' v') :=
      ⟨i', hib', by rw [hqa', hqb', ← he]⟩
    have hedge := hedgedisj u v u' v' huv hu'v' _ hf1 hf2
    have huu : u = u' ∧ v = v' := by
      rcases Sym2.eq_iff.mp hedge with h | h
      · exact h
      · exfalso
        obtain ⟨h1', h2'⟩ := h
        subst h1'; subst h2'
        exact huv.ne (orient_antisymm hor hor')
    obtain ⟨hu, hv⟩ := huu
    subst hu; subst hv
    have hnd := gluedTrack_nodup hSN hR hRsymm huv (u₀ := u₀)
    have hii : i = i' := by
      rw [← hqa, ← hqb, ← hqa', ← hqb'] at he
      rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (List.Nodup.getElem_inj_iff hnd).mp e1
      · have j1 := (List.Nodup.getElem_inj_iff hnd).mp e1
        have j2 := (List.Nodup.getElem_inj_iff hnd).mp e2
        omega
    subst hii
    rw [hx] at hy
    exact Option.some_injective _ hy
  have h11 : ∀ u v : U, J.Adj u v → ∀ (i : ℕ)
      (hi : i + 1 < (gluedTrack J R u₀ u v).length),
      (R u v)[i]? = some (gluedDict J R u₀ x₀
        s((gluedTrack J R u₀ u v)[i]'(by omega),
          (gluedTrack J R u₀ u v)[i + 1]'hi)) :=
    gluedDict_getElem hR hRsymm h9 huniq
  exact ⟨gluedGraph J R u₀, gluedTrack J R u₀, gluedDict J R u₀ x₀,
    Sum.inl_injective, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end PaperLib.PerfectGraph
