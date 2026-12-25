/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.IncidenceIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdgeAt
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessSubgraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The subdivision of a choice of rungs

Let `R` be a choice of rungs in a `J`-strip system `(S, N)`. This file constructs a subdivision `H`
of `J` whose line graph is the graph induced on the vertices of the rungs.

The vertices of the rungs must become the edges of `H`. Consecutive vertices of a rung must become
edges of `H` with a common end, so we take the edges of the rungs as new vertices of `H`. The other
vertices of `H` are the vertices of `J`. The track for an edge `uv` of `J` starts in `u`, runs
through the edges of `R u v` in order, and ends in `v`. So the `i`-th vertex of `R u v` is an edge
between the `i`-th and the next vertex of the track. A vertex `x` of a rung is incident with a
vertex `u` of `J` when `x` lies in `N u`, and it is incident with an edge of a rung when it is one
of the two ends. The axioms of a strip system say that two vertices of the rungs are adjacent
exactly when they are incident with a common vertex of `H`.

## Main results

* `IsJStripSystem.exists_subdivision_of_rungs`: the subdivision and the isomorphism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

universe u v

variable {V : Type v} {U : Type u} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R : U → U → List V} {a b : U}

/-! ### The tracks -/

/-- The track for the edge `uv` of `J`: it starts in `a`, runs through the edges of the rung `R a
b`, and ends in `b`. -/
private def rungTrack (R : U → U → List V) (a b : U) : List (U ⊕ Sym2 V) :=
  Sum.inl a :: ((List.ofFn (trackEdgeAt (R a b))).map Sum.inr ++ [Sum.inl b])

private theorem getLast?_rungTrack (R : U → U → List V) (a b : U) :
    (rungTrack R a b).getLast? = some (Sum.inl b) := by
  rw [rungTrack, ← List.cons_append]
  exact List.getLast?_concat

private theorem length_rungTrack (hne : R a b ≠ []) :
    (rungTrack R a b).length = (R a b).length + 1 := by
  have := List.length_pos_of_ne_nil hne
  simp only [rungTrack, List.length_cons, List.length_append, List.length_map, List.length_ofFn,
    List.length_nil]
  omega

private theorem getElem_rungTrack_succ {j : ℕ} (hj : j + 1 < (R a b).length) :
    (rungTrack R a b)[j + 1]'(by grind [rungTrack]) =
      Sum.inr s((R a b)[j], (R a b)[j + 1]) := by
  have h : j < (List.ofFn (trackEdgeAt (R a b))).length := by rw [List.length_ofFn]; omega
  simp only [rungTrack, List.getElem_cons_succ]
  rw [List.getElem_append_left (by rwa [List.length_map]), List.getElem_map, List.getElem_ofFn]
  rfl

private theorem getElem_rungTrack_last (hne : R a b ≠ []) :
    (rungTrack R a b)[(R a b).length]'(by rw [length_rungTrack hne]; omega) = Sum.inl b := by
  have h := getElem_last_of_getLast? (getLast?_rungTrack R a b) (by simp [rungTrack])
  rw [← h]
  exact getElem_congr_idx (by rw [length_rungTrack hne]; rfl)

/-- Every entry of the track is `a`, an edge of the rung, or `b`, in this order. -/
private theorem rungTrack_cases (hne : R a b ≠ []) {k : ℕ} (hk : k < (rungTrack R a b).length) :
    k = 0 ∨ (∃ j, k = j + 1 ∧ j + 1 < (R a b).length) ∨ k = (R a b).length := by
  rw [length_rungTrack hne] at hk
  rcases k with - | j
  exacts [Or.inl rfl, Or.inr ((Nat.lt_succ_iff_lt_or_eq.mp hk).imp (fun h => ⟨j, rfl, h⟩) id)]

/-- The entries of the track that are vertices of `J` are the first one and the last one. -/
private theorem inl_eq_getElem_rungTrack (hne : R a b ≠ []) {k : ℕ}
    (hk : k < (rungTrack R a b).length) {c : U} : Sum.inl c = (rungTrack R a b)[k] ↔
      (c = a ∧ k = 0) ∨ (c = b ∧ k = (R a b).length) := by
  have hpos := List.length_pos_of_ne_nil hne
  rcases rungTrack_cases hne hk with rfl | ⟨j, rfl, hj⟩ | rfl
  · simp [rungTrack, hpos.ne]
  · simp [getElem_rungTrack_succ hj, hj.ne]
  · simp [getElem_rungTrack_last hne, hpos.ne']

/-- The other entries of the track are the edges of the rung, in order. -/
private theorem inr_eq_getElem_rungTrack (hne : R a b ≠ []) {k : ℕ}
    (hk : k < (rungTrack R a b).length) {e : Sym2 V} : Sum.inr e = (rungTrack R a b)[k] ↔
      ∃ (j : ℕ) (hj : j + 1 < (R a b).length), k = j + 1 ∧ e = s((R a b)[j], (R a b)[j + 1]) := by
  rcases rungTrack_cases hne hk with rfl | ⟨j, rfl, hj⟩ | rfl
  · simp [rungTrack]
  · rw [getElem_rungTrack_succ hj, Sum.inr_injective.eq_iff]
    exact ⟨fun h => ⟨j, hj, rfl, h⟩, by rintro ⟨i, hi, h, rfl⟩; cases h; rfl⟩
  · rw [getElem_rungTrack_last hne]
    exact ⟨fun h => (Sum.inr_ne_inl h).elim, fun ⟨j, hj, h, _⟩ => absurd h hj.ne'⟩

private theorem mem_rungTrack {w : U ⊕ Sym2 V} : w ∈ rungTrack R a b ↔
    w = Sum.inl a ∨ w = Sum.inl b ∨ ∃ e ∈ trackEdges (R a b), w = Sum.inr e := by
  simp only [rungTrack, List.mem_cons, List.mem_append, List.mem_map, List.mem_ofFn,
    List.not_mem_nil, or_false, trackEdges_eq_range, Set.mem_range, @eq_comm _ (Sum.inr _) w]
  exact or_congr_right or_comm

private theorem nodup_rungTrack (hab : a ≠ b) (hnd : (R a b).Nodup) : (rungTrack R a b).Nodup := by
  have h : ((List.ofFn (trackEdgeAt (R a b))).map (Sum.inr : _ → U ⊕ Sym2 V)).Nodup :=
    (List.nodup_ofFn.mpr (trackEdgeAt_injective _ hnd)).map Sum.inr_injective
  simp only [rungTrack, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map, h]
  simp [hab]

private theorem rungTrack_swap (h : R b a = (R a b).reverse) :
    rungTrack R b a = (rungTrack R a b).reverse := by
  have he : List.ofFn (trackEdgeAt (R b a)) = (List.ofFn (trackEdgeAt (R a b))).reverse := by
    refine List.ext_getElem (by simp [h]) fun i hi hi' => ?_
    rw [List.length_reverse, List.length_ofFn] at hi'
    simp only [List.getElem_ofFn, List.getElem_reverse, trackEdgeAt, h, List.length_ofFn,
      Fin.val_cast]
    rw [Sym2.eq_swap]
    exact congrArg₂ (fun x y => s(x, y)) (getElem_congr_idx (by omega))
      (getElem_congr_idx (by omega))
  rw [rungTrack, he, rungTrack]
  simp

/-- The rung tracks place a subdivision of `J` in the complete graph. -/
private theorem subdivWitness_rungTrack (hSN : IsJStripSystem G J S N)
    (hR : RungChoice G J S N R) :
    SubdivWitness J (⊤ : SimpleGraph (U ⊕ Sym2 V)) Sum.inl (rungTrack R) := by
  have hpath : ∀ {a b}, J.Adj a b → IsPathList G (R a b) := fun hab =>
    have ⟨_, _, h, _⟩ := (hR.isUVRung _ _ hab).exists_isPathFrom
    h.isPathList
  have hint : ∀ {a b w}, w ∈ interior (rungTrack R a b) →
      ∃ e ∈ trackEdges (R a b), w = Sum.inr e := by
    intro a b w hw
    have hw' : w ∈ (List.ofFn (trackEdgeAt (R a b))).map Sum.inr := by
      simpa [interior, rungTrack] using hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw'
    exact ⟨e, by rwa [trackEdges_eq_range, Set.mem_range, ← List.mem_ofFn], rfl⟩
  refine ⟨Sum.inl_injective, fun a b hab => ⟨⟨List.cons_ne_nil _ _,
    nodup_rungTrack hab.ne (hpath hab).nodup, fun i hi => ?_⟩, rfl, getLast?_rungTrack R a b⟩,
    fun a b hab => ?_,
    fun a b hab => rungTrack_swap (hR.reverse a b hab), fun a b c d hab hcd hne w hw hw' => ?_, ?_⟩
  · exact fun h => absurd ((nodup_rungTrack hab.ne (hpath hab).nodup).getElem_inj_iff.mp h)
      (Nat.succ_ne_self i).symm
  · rw [pathLength, length_rungTrack (hpath hab).ne_nil]
    exact List.length_pos_of_ne_nil (hpath hab).ne_nil
  · obtain ⟨e, he, rfl⟩ := hint hw
    have he' : e ∈ trackEdges (R c d) := by
      rcases mem_rungTrack.mp hw' with h | h | ⟨f, hf, h⟩
      exacts [(Sum.inr_ne_inl h).elim, (Sum.inr_ne_inl h).elim, Sum.inr_injective h ▸ hf]
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e := ⟨_, e.out_fst_mem⟩
    exact hne (hSN.edge_eq_of_mem_strips hab hcd
      ((hR.isUVRung a b hab).mem_strip x (ends_mem_of_mem_trackEdges he hx))
      ((hR.isUVRung c d hcd).mem_strip x (ends_mem_of_mem_trackEdges he' hx)))
  · rintro a b - w hw ⟨c, rfl⟩
    obtain ⟨e, -, h⟩ := hint hw
    exact Sum.inl_ne_inr h

/-! ### Incidence -/

/-- A vertex `x` of `G` is incident with a vertex `a` of `J` when `x` lies in `N a`, and it is
incident with an edge of a chosen rung when it is an end of this edge. -/
private def Incident (J : SimpleGraph U) (N : U → Set V) (R : U → U → List V) (x : V) :
    U ⊕ Sym2 V → Prop
  | Sum.inl a => x ∈ N a
  | Sum.inr e => x ∈ e ∧ ∃ a b, J.Adj a b ∧ e ∈ trackEdges (R a b)

/-- The `i`-th vertex of the rung `R a b` is incident with exactly two vertices, the `i`-th and the
next vertex of the track for `ab`. -/
private theorem incident_getElem_iff (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R)
    (hab : J.Adj a b) {i : ℕ} (hi : i < (R a b).length) (hi' : i + 1 < (rungTrack R a b).length)
    (w : U ⊕ Sym2 V) : Incident J N R (R a b)[i] w ↔
      w = (rungTrack R a b)[i] ∨ w = (rungTrack R a b)[i + 1] := by
  obtain ⟨s, t, hp, hs, ht⟩ := (hR.isUVRung a b hab).exists_isPathFrom
  have hnd := hp.nodup
  have hne := hp.ne_nil
  have hx := List.getElem_mem hi
  have hxS := (hR.isUVRung a b hab).mem_strip _ hx
  cases w with
  | inl c =>
    rw [inl_eq_getElem_rungTrack hne, inl_eq_getElem_rungTrack hne]
    have h0 : (R a b)[i] ∈ N a ↔ i = 0 := by
      rw [hs _ hx, ← getElem_zero_of_head? hp.head?_eq (by omega), hnd.getElem_inj_iff]
    have hl : (R a b)[i] ∈ N b ↔ i = (R a b).length - 1 := by
      rw [ht _ hx, ← getElem_last_of_getLast? hp.getLast?_eq (by omega), hnd.getElem_inj_iff]
    constructor
    · intro h
      rcases hSN.eq_or_eq_of_mem_strip_of_mem_N hab hxS h with rfl | rfl
      · exact Or.inl (Or.inl ⟨rfl, h0.mp h⟩)
      · have := hl.mp h
        exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [h0.mpr h, absurd h hi.ne, absurd h (Nat.succ_ne_zero i), hl.mpr (by omega)]
  | inr e =>
    rw [inr_eq_getElem_rungTrack hne, inr_eq_getElem_rungTrack hne]
    constructor
    · rintro ⟨hxe, p, q, hpq, he⟩
      -- the edge `e` of a rung has the end `(R a b)[i]`, so it is an edge of `R a b`
      have h := hSN.edge_eq_of_mem_strips hpq hab
        ((hR.isUVRung p q hpq).mem_strip _ (ends_mem_of_mem_trackEdges he hxe)) hxS
      obtain ⟨j, hj, rfl⟩ : e ∈ trackEdges (R a b) := by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [he, by rwa [hR.reverse _ _ hpq, trackEdges_reverse]]
      rcases Sym2.mem_iff.mp hxe with h | h
      exacts [Or.inr ⟨j, hj, congrArg (· + 1) (hnd.getElem_inj_iff.mp h), rfl⟩,
        Or.inl ⟨j, hj, hnd.getElem_inj_iff.mp h, rfl⟩]
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, hij, rfl⟩)
      · exact ⟨Sym2.mem_mk_right _ _, a, b, hab, j, hj, rfl⟩
      · obtain rfl := Nat.succ_injective hij
        exact ⟨Sym2.mem_mk_left _ _, a, b, hab, i, hj, rfl⟩

/-- The graph `H` is a subdivision of `J` with branch map `ι` and tracks `T`, and `I x w` is an
incidence relation between the vertices `x` of the rungs and the vertices `w` of `H`. The `i`-th
vertex of a rung is incident with the two ends of the `i`-th edge of the track. -/
private structure RungIncidence {W : Type*} (J : SimpleGraph U) (N : U → Set V)
    (R : U → U → List V) (H : SimpleGraph W) (ι : U → W) (T : U → U → List W) (I : V → W → Prop) :
    Prop where
  isSubdivisionWith : IsSubdivisionWith J H ι T
  /-- The track has one vertex more than the rung. -/
  length_eq : ∀ a b, J.Adj a b → (T a b).length = (R a b).length + 1
  /-- A vertex of `J` is incident with the vertices in `N a`. -/
  mem_N_iff : ∀ x a, I x (ι a) ↔ x ∈ N a
  /-- The vertices incident with the `i`-th vertex of a rung. -/
  getElem_iff : ∀ a b, J.Adj a b → ∀ (i : ℕ) (hi : i < (R a b).length)
    (hi' : i + 1 < (T a b).length) (w : W), I (R a b)[i] w ↔ w ∈ s((T a b)[i], (T a b)[i + 1])
  /-- A new vertex is incident only with vertices of one rung. -/
  cases : ∀ x y w, I x w → I y w → (∃ a, w = ι a) ∨ ∃ a b, J.Adj a b ∧ x ∈ R a b ∧ y ∈ R a b

/-- The rung tracks form a subdivision of `J` with such an incidence relation. -/
private theorem exists_rungIncidence (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) :
    ∃ (W : Type (max u v)) (H : SimpleGraph W) (ι : U → W) (T : U → U → List W) (I : V → W → Prop),
      RungIncidence J N R H ι T I := by
  have hS := subdivWitness_rungTrack hSN hR
  obtain ⟨P, hP, hPS⟩ := hS.exists_isSubdivisionWith_subgraph
  refine ⟨hS.subgraph.verts, hS.subgraph.coe, _, P, fun x w => Incident J N R x w, hPS,
    fun a b hab => ?_, fun _ _ => Iff.rfl, fun a b hab i hi hi' w => ?_, fun x y w hx hy => ?_⟩
  · rw [← length_rungTrack ((hR.isUVRung a b hab).ne_nil), ← hP a b hab, List.length_map]
  · have hlen : (rungTrack R a b).length = (P a b).length := by rw [← hP a b hab, List.length_map]
    have hget : ∀ {k : ℕ} (hk : k < (P a b).length),
        (rungTrack R a b)[k]'(hlen.symm ▸ hk) = ((P a b)[k] : U ⊕ Sym2 V) := fun hk => by
      simp only [← hP a b hab, List.getElem_map]
    refine (incident_getElem_iff hSN hR hab hi (hlen.symm ▸ hi') w).trans ?_
    rw [Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff, hget, hget]
  · obtain ⟨c | e, hw⟩ := w
    · exact Or.inl ⟨c, rfl⟩
    · obtain ⟨hxe, a, b, hab, he⟩ := hx
      exact Or.inr ⟨a, b, hab, ends_mem_of_mem_trackEdges he hxe,
        ends_mem_of_mem_trackEdges he hy.1⟩

/-! ### The isomorphism -/

section Incidence

variable {W : Type*} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W} {I : V → W → Prop}

private theorem RungIncidence.succ_lt (h : RungIncidence J N R H ι T I) (hab : J.Adj a b) {i : ℕ}
    (hi : i < (R a b).length) : i + 1 < (T a b).length := by
  rw [h.length_eq a b hab]
  exact Nat.succ_lt_succ hi

/-- Different vertices of the rungs are incident with different pairs of vertices. -/
private theorem RungIncidence.eq_of_forall_iff (h : RungIncidence J N R H ι T I)
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) (hab : J.Adj a b) {i : ℕ}
    (hi : i < (R a b).length) {y : V} (hy : y ∈ rungUnion J R)
    (hiff : ∀ w, I (R a b)[i] w ↔ I y w) : (R a b)[i] = y := by
  have hT := h.isSubdivisionWith
  have hiff' := fun w => (h.getElem_iff a b hab i hi (h.succ_lt hab hi) w).symm.trans (hiff w)
  have hyR : y ∈ R a b := by
    obtain ⟨c, d, hcd, hyR⟩ := mem_rungUnion.mp hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyR
    have hj' := h.succ_lt hcd hj
    have hmem := fun w hw => ends_mem_of_mem_trackEdges (q := T c d) ⟨j, hj', rfl⟩
      ((h.getElem_iff c d hcd j hj hj' w).mp ((hiff' w).mp hw))
    have he := hT.toSubdivWitness.same_original_edge_of_two_common hab hcd
      ((hT.track a b hab).adj i (h.succ_lt hab hi)).ne (List.getElem_mem _) (List.getElem_mem _)
      (hmem _ (Sym2.mem_mk_left _ _)) (hmem _ (Sym2.mem_mk_right _ _))
    refine hR.mem_of_mem_strip hSN hy hab ?_
    rw [hSN.strip_congr hab he]
    exact (hR.isUVRung c d hcd).mem_strip _ hyR
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyR
  have hnd := (hT.track a b hab).nodup
  have h₁ := (h.getElem_iff a b hab j hj (h.succ_lt hab hj) _).mp
    ((hiff' _).mp (Sym2.mem_mk_left _ _))
  have h₂ := (h.getElem_iff a b hab j hj (h.succ_lt hab hj) _).mp
    ((hiff' _).mp (Sym2.mem_mk_right _ _))
  rw [Sym2.mem_iff, hnd.getElem_inj_iff, hnd.getElem_inj_iff] at h₁ h₂
  exact getElem_congr_idx (by omega)

/-- Two vertices of the rungs are adjacent exactly when they are incident with a common vertex. On
one rung this says that they are consecutive, and on two different rungs that some `N c` contains
both. -/
private theorem RungIncidence.adj_iff (h : RungIncidence J N R H ι T I)
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) {x y : V} (hx : x ∈ rungUnion J R)
    (hy : y ∈ rungUnion J R) (hxy : x ≠ y) : G.Adj x y ↔ ∃ w, I x w ∧ I y w := by
  obtain ⟨a, b, hab, hxR⟩ := mem_rungUnion.mp hx
  by_cases hyR : y ∈ R a b
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxR
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyR
    obtain ⟨_, _, hpath, -⟩ := (hR.isUVRung a b hab).exists_isPathFrom
    have hnd := (h.isSubdivisionWith.track a b hab).nodup
    have hij : i ≠ j := fun h => hxy (getElem_congr_idx h)
    simp only [hpath.adj_iff hi hj, h.getElem_iff a b hab i hi (h.succ_lt hab hi),
      h.getElem_iff a b hab j hj (h.succ_lt hab hj)]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩,
        ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩]
    · rintro ⟨w, hw, hw'⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hw' with h | h <;>
        rw [hnd.getElem_inj_iff] at h <;> omega
  · obtain ⟨c, d, hcd, hyR'⟩ := mem_rungUnion.mp hy
    have hyS := (hR.isUVRung c d hcd).mem_strip y hyR'
    have hnot : y ∉ S a b := fun h => hyR (hR.mem_of_mem_strip hSN hy hab h)
    have hxS := (hR.isUVRung a b hab).mem_strip x hxR
    rw [hSN.adj_iff_exists_mem_N_of_ne_edges hab hcd
      (fun h => hnot (hSN.strip_congr hab h ▸ hyS)) hxS hyS]
    refine ⟨fun ⟨c, hxc, hyc⟩ => ⟨ι c, (h.mem_N_iff x c).mpr hxc, (h.mem_N_iff y c).mpr hyc⟩,
      fun ⟨w, hxw, hyw⟩ => ?_⟩
    rcases h.cases x y w hxw hyw with ⟨c, rfl⟩ | ⟨p, q, hpq, hx', hy'⟩
    · exact ⟨c, (h.mem_N_iff x c).mp hxw, (h.mem_N_iff y c).mp hyw⟩
    · have he := hSN.strip_eq_of_mem_strips hpq hab ((hR.isUVRung p q hpq).mem_strip x hx') hxS
      exact absurd (he ▸ (hR.isUVRung p q hpq).mem_strip y hy') hnot

end Incidence

/-- Let `R` be a choice of rungs in a `J`-strip system `(S, N)`. Then there is a subdivision `H` of
`J`, with branch map `ι` and tracks `T a b`, and an isomorphism `φ` from the line graph of `H` to
the graph induced on the vertices of the rungs, such that the following holds. The track `T a b` has
one vertex more than the rung `R a b`. The edges of `H` at `ι a` are the edges that `φ` sends into
`N a`. And the edges of `T a b` are the edges that `φ` sends into `R a b`. -/
theorem IsJStripSystem.exists_subdivision_of_rungs (hSN : IsJStripSystem G J S N)
    (hR : RungChoice G J S N R) : ∃ (W : Type (max u v)) (H : SimpleGraph W) (ι : U → W)
      (T : U → U → List W) (φ : H.lineGraph ≃g G.induce (rungUnion J R)),
        IsSubdivisionWith J H ι T ∧ (∀ a b, J.Adj a b → (T a b).length = (R a b).length + 1) ∧
        (∀ a (e : H.edgeSet), ι a ∈ (e : Sym2 W) ↔ (φ e : V) ∈ N a) ∧
        ∀ a b, J.Adj a b → ∀ e : H.edgeSet,
          ((e : Sym2 W) ∈ trackEdges (T a b) ↔ (φ e : V) ∈ R a b) := by
  obtain ⟨W, H, ι, T, I, h⟩ := exists_rungIncidence hSN hR
  have hT := h.isSubdivisionWith
  have hφ : ∃ φ : H.lineGraph ≃g G.induce (rungUnion J R), ∀ (e : H.edgeSet) (w : W),
      w ∈ (e : Sym2 W) ↔ I (φ e) w := by
    refine exists_lineGraph_iso_of_incidence (fun x hx => ?_) (fun c d hcd => ?_)
      (fun x hx y hy hiff => ?_) fun x hx y hy => h.adj_iff hSN hR hx hy
    · obtain ⟨a, b, hab, hxR⟩ := mem_rungUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxR
      exact ⟨_, _, (hT.track a b hab).adj i (h.succ_lt hab hi), fun w =>
        (h.getElem_iff a b hab i hi (h.succ_lt hab hi) w).trans Sym2.mem_iff⟩
    · obtain ⟨a, b, hab, i, hi, he⟩ := hT.adj_iff.mp hcd
      have hi' : i < (R a b).length := by rw [h.length_eq a b hab] at hi; omega
      refine ⟨(R a b)[i], mem_rungUnion.mpr ⟨a, b, hab, List.getElem_mem _⟩, ?_, ?_⟩ <;>
        rw [h.getElem_iff a b hab i hi' hi, ← he]
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    · obtain ⟨a, b, hab, hxR⟩ := mem_rungUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxR
      exact h.eq_of_forall_iff hSN hR hab hi hy hiff
  obtain ⟨φ, hφ⟩ := hφ
  refine ⟨W, H, ι, T, φ, hT, h.length_eq, fun a e => (hφ e _).trans (h.mem_N_iff _ a),
    fun a b hab e => ⟨?_, fun he => ?_⟩⟩
  · rintro ⟨i, hi, he⟩
    have hi' : i < (R a b).length := by rw [h.length_eq a b hab] at hi; omega
    rw [← h.eq_of_forall_iff hSN hR hab hi' (φ e).property fun w => by
      rw [h.getElem_iff a b hab i hi' hi, ← he, hφ]]
    exact List.getElem_mem _
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem he
    refine ⟨i, h.succ_lt hab hi, Sym2.ext fun w => ?_⟩
    rw [hφ, ← he, h.getElem_iff a b hab i hi (h.succ_lt hab hi)]

end PaperLib.PerfectGraph
