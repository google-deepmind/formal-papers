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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Adding a track between two vertices of a subdivision

Let `L(H)` be a line graph inside `G`, and let `P` be a path outside it whose ends are complete to
the edges of `H` at two vertices `c₁` and `c₂`. This file builds the graph `D` obtained from `H` by
adding a new track between `c₁` and `c₂` (see `IsBranchExtension`), and an isomorphism from `L(D)`
to the subgraph of `G` on `K ∪ V(P)`. The isomorphism keeps the vertex of `G` carried by each old
edge of `H`, and it sends the `i`-th edge of the new track to the `i`-th vertex of `P`. This is the
graph used to enlarge an appearance from a nonlocal attachment path.

## Main results

* `exists_branchExtension_lineGraph_iso`: the extended graph, its line graph, and where the
  isomorphism sends old and new edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-! ### Edges of a list -/

/-- The `i`-th edge of the list `q`, joining `q[i]` and `q[i + 1]`. -/
private def edgeAt (q : List W) (i : Fin (q.length - 1)) : Sym2 W :=
  s(q[i.val]'(by have := i.isLt; omega), q[i.val + 1]'(by have := i.isLt; omega))

private theorem edgeAt_injective (q : List W) (hnd : q.Nodup) :
    Function.Injective (edgeAt q) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.val_injective (hnd.getElem_inj_iff.mp h1)
  · have h1' := hnd.getElem_inj_iff.mp h1
    have h2' := hnd.getElem_inj_iff.mp h2
    exact Fin.val_injective (by omega)

private theorem trackEdges_eq_range (q : List W) :
    trackEdges q = Set.range (edgeAt q) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by have := i.isLt; omega, rfl⟩

private theorem trackEdges_disjoint_diag (q : List W) (hnd : q.Nodup) :
    Disjoint (trackEdges q) (@Sym2.diagSet W) := by
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact (by omega : i ≠ i + 1) (hnd.getElem_inj_iff.mp hdiag)

/-! ### The new track -/

/-- The new track from `c₁` to `c₂` with `l` edges. Its interior vertices are `Sum.inr i`. -/
private def newTrack (l : ℕ) (c₁ c₂ : W) : List (W ⊕ Fin (l - 1)) :=
  Sum.inl c₁ :: (List.ofFn (fun i : Fin (l - 1) => Sum.inr i) ++ [Sum.inl c₂])

private theorem newTrack_length {l : ℕ} (c₁ c₂ : W) (hl : 0 < l) :
    (newTrack l c₁ c₂).length = l + 1 := by
  simp only [newTrack, List.length_cons, List.length_append, List.length_ofFn, List.length_nil]
  omega

private theorem newTrack_getElem_inr {l i : ℕ} (c₁ c₂ : W) (h0 : 0 < i) (hi : i < l) :
    (newTrack l c₁ c₂)[i]'(by rw [newTrack_length c₁ c₂ (by omega)]; omega) =
      Sum.inr ⟨i - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [newTrack, List.getElem_cons_succ]
  rw [List.getElem_append_left (by rw [List.length_ofFn]; omega)]
  simp

private theorem newTrack_getElem_last {l : ℕ} (c₁ c₂ : W) (hl : 0 < l) :
    (newTrack l c₁ c₂)[l]'(by rw [newTrack_length c₁ c₂ hl]; omega) = Sum.inl c₂ := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  simp only [newTrack, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
  simp

private theorem newTrack_nodup (l : ℕ) {c₁ c₂ : W} (hc : c₁ ≠ c₂) :
    (newTrack l c₁ c₂).Nodup := by
  rw [newTrack, List.nodup_cons, List.nodup_append]
  refine ⟨?_, List.nodup_ofFn.mpr Sum.inr_injective, List.nodup_singleton _, ?_⟩
  · simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, Sum.inl.injEq, not_or]
    exact ⟨fun ⟨_, h⟩ => Sum.inr_ne_inl h, hc⟩
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [List.mem_singleton.mp hy]
    exact Sum.inr_ne_inl

private theorem newTrack_interior (l : ℕ) (c₁ c₂ : W) :
    trackInterior (newTrack l c₁ c₂) = List.ofFn (fun i : Fin (l - 1) => Sum.inr i) := by
  simp [newTrack, trackInterior]

private theorem newTrack_getLast? (l : ℕ) (c₁ c₂ : W) :
    (newTrack l c₁ c₂).getLast? = some (Sum.inl c₂) := by
  rw [newTrack, ← List.cons_append, List.getLast?_concat]

private theorem newTrack_cover (l : ℕ) (c₁ c₂ : W) (v : W ⊕ Fin (l - 1)) :
    v ∈ Set.range (@Sum.inl W (Fin (l - 1))) ∨ v ∈ trackInterior (newTrack l c₁ c₂) := by
  cases v with
  | inl c => exact Or.inl ⟨c, rfl⟩
  | inr i =>
      right
      rw [newTrack_interior]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- The `i`-th edge of the new track, for `i < l`. -/
private def newEdge {l : ℕ} (c₁ c₂ : W) (hl : 0 < l) (i : Fin l) : Sym2 (W ⊕ Fin (l - 1)) :=
  edgeAt (newTrack l c₁ c₂) (Fin.cast (by rw [newTrack_length c₁ c₂ hl]; omega) i)

/-- An old vertex lies on the `i`-th new edge only as the first end `c₁` of the first edge or as
the last end `c₂` of the last edge. -/
private theorem inl_mem_newEdge_iff {l : ℕ} (c₁ c₂ c : W) (hl : 0 < l) (i : Fin l) :
    Sum.inl c ∈ newEdge c₁ c₂ hl i ↔ (i.val = 0 ∧ c = c₁) ∨ (i.val + 1 = l ∧ c = c₂) := by
  have h0 : Sum.inl c = (newTrack l c₁ c₂)[i.val]'(by rw [newTrack_length c₁ c₂ hl]; omega) ↔
      i.val = 0 ∧ c = c₁ := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · simp only [h, newTrack, List.getElem_cons_zero, Sum.inl.injEq, true_and]
    · rw [newTrack_getElem_inr c₁ c₂ h i.isLt]
      simp [Nat.pos_iff_ne_zero.mp h]
  have h1 : Sum.inl c = (newTrack l c₁ c₂)[i.val + 1]'(by rw [newTrack_length c₁ c₂ hl]; omega) ↔
      i.val + 1 = l ∧ c = c₂ := by
    by_cases hil : i.val + 1 = l
    · rw [getElem_congr_idx hil, newTrack_getElem_last c₁ c₂ hl]
      simp [hil]
    · rw [newTrack_getElem_inr c₁ c₂ (by omega) (by omega)]
      simp [hil]
  rw [newEdge, edgeAt, Sym2.mem_iff]
  exact or_congr h0 h1

private theorem inl_map_ne_newEdge (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hl : 0 < l)
    (hnadj : ¬ H.Adj c₁ c₂) (e : H.edgeSet) (i : Fin l) :
    Sym2.map (@Sum.inl W (Fin (l - 1))) (e : Sym2 W) ≠ newEdge c₁ c₂ hl i := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
      intro heq
      have hx : Sum.inl x ∈ newEdge c₁ c₂ hl i := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left _ _, rfl⟩
      have hy : Sum.inl y ∈ newEdge c₁ c₂ hl i := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨y, Sym2.mem_mk_right _ _, rfl⟩
      rcases (inl_mem_newEdge_iff c₁ c₂ x hl i).mp hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        rcases (inl_mem_newEdge_iff _ _ y hl i).mp hy with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact he.ne rfl
      · exact hnadj he
      · exact hnadj he.symm
      · exact he.ne rfl

/-! ### The extended graph and its edges -/

/-- The graph `H` with a new track of `l` edges from `c₁` to `c₂`. -/
private def extGraph (H : SimpleGraph W) (l : ℕ) (c₁ c₂ : W) : SimpleGraph (W ⊕ Fin (l - 1)) :=
  H.map Function.Embedding.inl ⊔ SimpleGraph.fromEdgeSet (trackEdges (newTrack l c₁ c₂))

private theorem extGraph_edgeSet (H : SimpleGraph W) (l : ℕ) {c₁ c₂ : W} (hc : c₁ ≠ c₂) :
    (extGraph H l c₁ c₂).edgeSet =
      Sym2.map Sum.inl '' H.edgeSet ∪ trackEdges (newTrack l c₁ c₂) := by
  rw [extGraph, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map,
    SimpleGraph.edgeSet_fromEdgeSet,
    sdiff_eq_left.mpr (trackEdges_disjoint_diag _ (newTrack_nodup l hc))]
  -- The embedding `Function.Embedding.inl` is `Sum.inl` as a function, by definition.
  rfl

/-- The edges of the extended graph: the old edges of `H` and the edges of the new track. -/
private def extEdge (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hc : c₁ ≠ c₂) (hl : 0 < l) :
    H.edgeSet ⊕ Fin l → (extGraph H l c₁ c₂).edgeSet
  | Sum.inl e => ⟨Sym2.map Sum.inl (e : Sym2 W), by
      rw [extGraph_edgeSet H l hc]
      exact Or.inl ⟨e, e.property, rfl⟩⟩
  | Sum.inr i => ⟨newEdge c₁ c₂ hl i, by
      rw [extGraph_edgeSet H l hc, trackEdges_eq_range]
      exact Or.inr ⟨_, rfl⟩⟩

private theorem extEdge_bijective (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hc : c₁ ≠ c₂)
    (hl : 0 < l) (hnadj : ¬ H.Adj c₁ c₂) : Function.Bijective (extEdge H hc hl) := by
  have hq : (newTrack l c₁ c₂).length - 1 = l := by rw [newTrack_length c₁ c₂ hl]; omega
  refine ⟨?_, ?_⟩
  · rintro (e | i) (f | j) hab <;> have hv := congrArg Subtype.val hab
    · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective hv))
    · exact (inl_map_ne_newEdge H hl hnadj e j hv).elim
    · exact (inl_map_ne_newEdge H hl hnadj f i hv.symm).elim
    · have hij := congrArg Fin.val (edgeAt_injective _ (newTrack_nodup l hc) hv)
      exact congrArg Sum.inr (Fin.ext hij)
  · rintro ⟨e, he⟩
    rw [extGraph_edgeSet H l hc, trackEdges_eq_range] at he
    rcases he with ⟨e₀, he₀, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Sum.inl ⟨e₀, he₀⟩, rfl⟩
    · exact ⟨Sum.inr (Fin.cast hq j), rfl⟩

private theorem lineGraph_inl_inl_iff (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hc : c₁ ≠ c₂)
    (hl : 0 < l) (e f : H.edgeSet) :
    (extGraph H l c₁ c₂).lineGraph.Adj (extEdge H hc hl (Sum.inl e))
        (extEdge H hc hl (Sum.inl f)) ↔ H.lineGraph.Adj e f := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hve, hvf⟩
    refine ⟨fun hef => hne (by rw [hef]), ?_⟩
    obtain ⟨a, hae, rfl⟩ := Sym2.mem_map.mp hve
    obtain ⟨b, hbf, hab⟩ := Sym2.mem_map.mp hvf
    exact ⟨a, hae, Sum.inl_injective hab ▸ hbf⟩
  · rintro ⟨hne, a, hae, haf⟩
    refine ⟨fun hef => hne (Subtype.ext ?_), Sum.inl a, Sym2.mem_map.mpr ⟨a, hae, rfl⟩,
      Sym2.mem_map.mpr ⟨a, haf, rfl⟩⟩
    exact Sym2.map.injective Sum.inl_injective (congrArg Subtype.val hef)

private theorem lineGraph_inl_inr_iff (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hc : c₁ ≠ c₂)
    (hl : 0 < l) (hnadj : ¬ H.Adj c₁ c₂) (e : H.edgeSet) (i : Fin l) :
    (extGraph H l c₁ c₂).lineGraph.Adj (extEdge H hc hl (Sum.inl e))
        (extEdge H hc hl (Sum.inr i)) ↔
      (i.val = 0 ∧ c₁ ∈ (e : Sym2 W)) ∨ (i.val + 1 = l ∧ c₂ ∈ (e : Sym2 W)) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨-, v, hvold, hvnew⟩
    obtain ⟨c, hce, rfl⟩ := Sym2.mem_map.mp hvold
    rcases (inl_mem_newEdge_iff c₁ c₂ c hl i).mp hvnew with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · exact Or.inl ⟨hi, hce⟩
    · exact Or.inr ⟨hi, hce⟩
  · intro h
    refine ⟨fun heq => inl_map_ne_newEdge H hl hnadj e i (congrArg Subtype.val heq), ?_⟩
    rcases h with ⟨hi, hce⟩ | ⟨hi, hce⟩
    · exact ⟨Sum.inl c₁, Sym2.mem_map.mpr ⟨c₁, hce, rfl⟩,
        (inl_mem_newEdge_iff c₁ c₂ c₁ hl i).mpr (Or.inl ⟨hi, rfl⟩)⟩
    · exact ⟨Sum.inl c₂, Sym2.mem_map.mpr ⟨c₂, hce, rfl⟩,
        (inl_mem_newEdge_iff c₁ c₂ c₂ hl i).mpr (Or.inr ⟨hi, rfl⟩)⟩

private theorem lineGraph_inr_inr_iff (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W} (hc : c₁ ≠ c₂)
    (hl : 0 < l) (i j : Fin l) :
    (extGraph H l c₁ c₂).lineGraph.Adj (extEdge H hc hl (Sum.inr i))
        (extEdge H hc hl (Sum.inr j)) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have hnd := newTrack_nodup l hc
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hvi, hvj⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    simp only [extEdge, newEdge, edgeAt, Fin.val_cast, Sym2.mem_iff] at hvi hvj
    rcases hvi with rfl | rfl <;> rcases hvj with hvj | hvj <;>
      have := hnd.getElem_inj_iff.mp hvj <;> omega
  · intro hij
    have hne : extEdge H hc hl (Sum.inr i) ≠ extEdge H hc hl (Sum.inr j) := fun h => by
      have := congrArg Fin.val (edgeAt_injective _ hnd (congrArg Subtype.val h))
      simp only [Fin.val_cast] at this
      omega
    rcases hij with hij | hij
    · refine ⟨hne, (newTrack l c₁ c₂)[i.val + 1]'(by rw [newTrack_length c₁ c₂ hl]; omega),
        Sym2.mem_mk_right _ _, Sym2.mem_iff.mpr (Or.inl (getElem_congr_idx hij))⟩
    · refine ⟨hne, (newTrack l c₁ c₂)[j.val + 1]'(by rw [newTrack_length c₁ c₂ hl]; omega),
        Sym2.mem_iff.mpr (Or.inl (getElem_congr_idx hij)), Sym2.mem_mk_right _ _⟩

private theorem isBranchExtension_extGraph (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W}
    (hc : c₁ ≠ c₂) (hl : 0 < l) :
    IsBranchExtension H c₁ c₂ (extGraph H l c₁ c₂) Sum.inl (newTrack l c₁ c₂) where
  inj := Sum.inl_injective
  map_adj x y hxy := by
    rw [← SimpleGraph.mem_edgeSet, extGraph_edgeSet H l hc]
    exact Or.inl ⟨s(x, y), hxy, rfl⟩
  track := by
    refine ⟨⟨List.cons_ne_nil _ _, newTrack_nodup l hc, fun i hi => ?_⟩, rfl,
      newTrack_getLast? l c₁ c₂⟩
    rw [← SimpleGraph.mem_edgeSet, extGraph_edgeSet H l hc]
    exact Or.inr ⟨i, hi, rfl⟩
  length := by
    rw [newTrack_length c₁ c₂ hl]
    omega
  notMem_range x hx := by
    rw [newTrack_interior] at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rintro ⟨c, hc'⟩
    exact Sum.inl_ne_inr hc'
  cover := newTrack_cover l c₁ c₂
  edges := extGraph_edgeSet H l hc

/-! ### The vertices of `G` carried by the edges -/

/-- An old edge carries its image under `phi`, and the `i`-th new edge carries `P[i]`. -/
private def carried {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (P : List V) :
    H.edgeSet ⊕ Fin P.length → (K ∪ {x : V | x ∈ P} : Set V)
  | Sum.inl e => ⟨phi e, Or.inl (phi e).property⟩
  | Sum.inr i => ⟨P[i.val], Or.inr (List.getElem_mem _)⟩

private theorem carried_bijective {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) {P : List V} (hnd : P.Nodup) (hPK : ∀ x ∈ P, x ∉ K) :
    Function.Bijective (carried phi P) := by
  refine ⟨?_, ?_⟩
  · rintro (e | i) (f | j) hab <;> have hv := congrArg Subtype.val hab
    · exact congrArg Sum.inl (phi.injective (Subtype.ext hv))
    · exact (hPK _ (List.getElem_mem _) (hv ▸ (phi e).property)).elim
    · exact (hPK _ (List.getElem_mem _) (hv.symm ▸ (phi f).property)).elim
    · exact congrArg Sum.inr (Fin.ext (hnd.getElem_inj_iff.mp hv))
  · rintro ⟨x, hxK | hxP⟩
    · obtain ⟨e, he⟩ := phi.surjective ⟨x, hxK⟩
      have hx : (phi e : V) = x := congrArg Subtype.val he
      exact ⟨Sum.inl e, Subtype.ext hx⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxP
      exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩

/-- A vertex `P[i]` of the path is adjacent to the vertex carried by an old edge `e` exactly when
`P[i]` is the first vertex and `e` is at `c₁`, or `P[i]` is the last vertex and `e` is at `c₂`. -/
private theorem adj_getElem_phi_iff {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) {P : List V} {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂)
    {c₁ c₂ : W}
    (h₁ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), c₁ ∈ e → G.Adj p₁ (↑(phi ⟨e, he⟩) : V))
    (h₂ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), c₂ ∈ e → G.Adj p₂ (↑(phi ⟨e, he⟩) : V))
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), c₁ ∈ e ∧ y = (↑(phi ⟨e, he⟩) : V)) ∨
      (x = p₂ ∧ ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), c₂ ∈ e ∧ y = (↑(phi ⟨e, he⟩) : V)))
    (e : H.edgeSet) (i : Fin P.length) :
    G.Adj P[i.val] (↑(phi e) : V) ↔
      (i.val = 0 ∧ c₁ ∈ (e : Sym2 W)) ∨ (i.val + 1 = P.length ∧ c₂ ∈ (e : Sym2 W)) := by
  obtain ⟨⟨hne, hnd, -⟩, hhead, hlast⟩ := hP
  have hl : 0 < P.length := List.length_pos_of_ne_nil hne
  have hP0 : P[0] = p₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at hhead
    exact Option.some_injective _ hhead
  have hPL : P[P.length - 1] = p₂ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some_injective _ hlast
  -- The edge carrying a given vertex of `K` is unique, since `phi` is injective.
  have hcarry : ∀ (f : Sym2 W) (hf : f ∈ H.edgeSet), (phi e : V) = phi ⟨f, hf⟩ → f = e :=
    fun f hf hval => (congrArg Subtype.val (phi.injective (Subtype.ext hval))).symm
  constructor
  · intro hadj
    rcases hno _ (List.getElem_mem _) _ (phi e).property hadj with
      ⟨hx, f, hf, hcf, hval⟩ | ⟨hx, f, hf, hcf, hval⟩
    · exact Or.inl ⟨hnd.getElem_inj_iff.mp (hx.trans hP0.symm), hcarry f hf hval ▸ hcf⟩
    · have hii : i.val = P.length - 1 := hnd.getElem_inj_iff.mp (hx.trans hPL.symm)
      exact Or.inr ⟨by omega, hcarry f hf hval ▸ hcf⟩
  · rintro (⟨hi, hce⟩ | ⟨hi, hce⟩)
    · rw [getElem_congr_idx hi, hP0]
      exact h₁ e e.property hce
    · rw [getElem_congr_idx (show i.val = P.length - 1 by omega), hPL]
      exact h₂ e e.property hce

/-- Two bijections onto the vertex sets of two graphs that match adjacency give an isomorphism
that sends the first to the second. -/
private theorem exists_iso_of_bijective {α A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {f : α → A} {g : α → B} (hf : f.Bijective) (hg : g.Bijective)
    (hadj : ∀ a b, GA.Adj (f a) (f b) ↔ GB.Adj (g a) (g b)) :
    ∃ psi : GA ≃g GB, ∀ a, psi (f a) = g a := by
  let e := (Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg)
  have he : ∀ a, e (f a) = g a := fun a => by
    simp only [e, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]
  refine ⟨⟨e, fun {x y} => ?_⟩, he⟩
  obtain ⟨a, rfl⟩ := hf.2 x
  obtain ⟨b, rfl⟩ := hf.2 y
  rw [he, he, hadj]

/-- Let `φ` be an isomorphism from `L(H)` to the subgraph of `G` on `K`, and let `P` be a path from
`p₁` to `p₂` outside `K`. Suppose `c₁ ≠ c₂` are nonadjacent, `p₁` is adjacent to the vertices of `K`
given by the edges at `c₁`, `p₂` likewise for `c₂`, and these are the only edges between `P` and
`K`. Then there are a graph `D`, which is `H` with a new track `q` from `c₁` to `c₂`, and an
isomorphism from `L(D)` to the subgraph of `G` on `K ∪ V(P)`. It sends each old edge of `H` to its
image under `φ`, and the `i`-th edge of `q` to `P[i]`. -/
theorem exists_branchExtension_lineGraph_iso
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (phi : H.lineGraph ≃g G.induce K)
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂)
    (hPK : ∀ x ∈ P, x ∉ K) (c₁ c₂ : W) (hc : c₁ ≠ c₂)
    (hnadj : ¬ H.Adj c₁ c₂)
    (h₁ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), c₁ ∈ e →
      G.Adj p₁ (↑(phi ⟨e, he⟩) : V))
    (h₂ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), c₂ ∈ e →
      G.Adj p₂ (↑(phi ⟨e, he⟩) : V))
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), c₁ ∈ e ∧
        y = (↑(phi ⟨e, he⟩) : V)) ∨
      (x = p₂ ∧ ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), c₂ ∈ e ∧
        y = (↑(phi ⟨e, he⟩) : V))) :
    ∃ (D : SimpleGraph (W ⊕ Fin (P.length - 1)))
      (q : List (W ⊕ Fin (P.length - 1)))
      (psi : D.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ P})),
      IsBranchExtension H c₁ c₂ D Sum.inl q ∧ q.length = P.length + 1 ∧
      (∀ (e : Sym2 W) (he : e ∈ H.edgeSet)
        (he' : Sym2.map (@Sum.inl W (Fin (P.length - 1))) e ∈ D.edgeSet),
        (↑(psi ⟨Sym2.map (@Sum.inl W (Fin (P.length - 1))) e, he'⟩) : V)
          = (↑(phi ⟨e, he⟩) : V)) ∧
      (∀ (i : ℕ) (hi : i + 1 < q.length) (hiP : i < P.length)
        (he : s(q[i]'(by omega), q[i + 1]'hi) ∈ D.edgeSet),
        (↑(psi ⟨s(q[i]'(by omega), q[i + 1]'hi), he⟩) : V) = P[i]'hiP) := by
  have hadj := adj_getElem_phi_iff phi hP h₁ h₂ hno
  obtain ⟨⟨hne, hnd, hPadj⟩, -⟩ := hP
  have hl : 0 < P.length := List.length_pos_of_ne_nil hne
  have hrel : ∀ a b : H.edgeSet ⊕ Fin P.length,
      (extGraph H P.length c₁ c₂).lineGraph.Adj (extEdge H hc hl a) (extEdge H hc hl b) ↔
        (G.induce (K ∪ {x : V | x ∈ P})).Adj (carried phi P a) (carried phi P b) := by
    rintro (e | i) (f | j)
    · exact (lineGraph_inl_inl_iff H hc hl e f).trans phi.map_adj_iff.symm
    · rw [lineGraph_inl_inr_iff H hc hl hnadj, ← hadj, G.adj_comm]
      rfl
    · rw [SimpleGraph.adj_comm, lineGraph_inl_inr_iff H hc hl hnadj, ← hadj]
      rfl
    · rw [lineGraph_inr_inr_iff H hc hl, ← hPadj i.val j.val i.isLt j.isLt]
      rfl
  obtain ⟨psi, hpsi⟩ := exists_iso_of_bijective (extEdge_bijective H hc hl hnadj)
    (carried_bijective phi hnd hPK) hrel
  refine ⟨extGraph H P.length c₁ c₂, newTrack P.length c₁ c₂, psi,
    isBranchExtension_extGraph H hc hl, newTrack_length c₁ c₂ hl, ?_, ?_⟩
  · intro e he _
    exact congrArg Subtype.val (hpsi (Sum.inl ⟨e, he⟩))
  · intro i _ hiP _
    exact congrArg Subtype.val (hpsi (Sum.inr ⟨i, hiP⟩))

end PaperLib.PerfectGraph
