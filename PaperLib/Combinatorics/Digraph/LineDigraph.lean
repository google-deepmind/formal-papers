module

public import PaperLib.Combinatorics.Digraph.CycleCover
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

import Mathlib.Data.ZMod.Basic

/-!
# Line Digraphs and Euler-to-Hamilton Correspondence

This module formalizes the line digraph `Digraph.lineDigraph D` of a directed graph `D` (with
self-loops permitted), its degree and isomorphism properties, and the classical correspondence
turning a closed directed Eulerian trail in `D` into a directed Hamilton cycle in `D.lineDigraph`:

1. **Line vertices and line digraphs**: `Digraph.LineVertex D` representing directed arcs
   `(tail, head)` of `D`, projection accessors (`LineVertex.tail`, `LineVertex.head`,
   `LineVertex.adj`), canonical equivalence `Digraph.lineVertexEquivSigmaAdjHom` with
   `TauCeti`'s total arrow type `Σ u v, D.AdjHom u v`, vertex count
   `Digraph.card_lineVertex_eq_arcCount`, and the line digraph `Digraph.lineDigraph D` with
   adjacency `e₁.head = e₂.tail`.
2. **Degrees, arc counts, and isomorphism transport**: `Digraph.outDegree_lineDigraph`,
   `Digraph.inDegree_lineDigraph`, `Digraph.arcCount_lineDigraph`, and
   `Digraph.Iso.lineDigraphIso`.
3. **Euler-to-Hamilton correspondence**:
   `Digraph.IsEulerianTrail.hasDirectedHamiltonCycle_lineDigraph` showing that every closed
   directed Eulerian trail in a finite digraph `D` with at least one arc induces a cyclic ordering
   of `LineVertex D` forming a directed Hamilton cycle in `D.lineDigraph`, together with the
   balance-and-reachability form `Digraph.hasDirectedHamiltonCycle_lineDigraph_of_isBalanced`.
4. **Non-vacuity and non-tautology witnesses**: `Fin 3` witnesses on `Digraph.directedCycle 3`,
   the empty digraph `⊥`, and a single-arc non-Eulerian digraph.

## Main declarations

- `Digraph.LineVertex`, `Digraph.LineVertex.tail`, `Digraph.LineVertex.head`,
  `Digraph.LineVertex.adj`, `Digraph.LineVertex.ext`, `Digraph.lineVertexEquivSigmaAdjHom`,
  `Digraph.card_lineVertex_eq_arcCount`
- `Digraph.lineDigraph`, `Digraph.lineDigraph_def`, `Digraph.lineDigraph_adj`,
  `Digraph.outDegree_lineDigraph`, `Digraph.inDegree_lineDigraph`,
  `Digraph.arcCount_lineDigraph`, `Digraph.Iso.lineDigraphIso`
- `Digraph.IsEulerianTrail.hasDirectedHamiltonCycle_lineDigraph`,
  `Digraph.hasDirectedHamiltonCycle_lineDigraph_of_isBalanced`
- `Digraph.hasDirectedHamiltonCycle_lineDigraph_directedCycle_fin3`,
  `Digraph.not_hasDirectedHamiltonCycle_lineDigraph_bot_fin3`,
  `Digraph.not_hasDirectedHamiltonCycle_lineDigraph_singleArc_fin3`

## References

* Sergey Kitaev, Dun Qiu, *On a family of universal cycles for multi-dimensional permutations*,
  arXiv:2408.05984 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

section LineVerticesAndDigraph

variable {V W : Type*}

/-- The vertex type of the line digraph of `D`, consisting of the directed arcs `(u, v)` of `D`
(including self-loops when present). -/
def LineVertex (D : Digraph V) : Type _ := { e : V × V // D.Adj e.1 e.2 }

/-- Definitional unfolding of `Digraph.LineVertex`. -/
lemma lineVertex_def (D : Digraph V) : LineVertex D = { e : V × V // D.Adj e.1 e.2 } := rfl

/-- The tail (source vertex) of an arc viewed as a vertex of the line digraph. -/
def LineVertex.tail {D : Digraph V} (e : LineVertex D) : V := e.val.1

/-- The head (target vertex) of an arc viewed as a vertex of the line digraph. -/
def LineVertex.head {D : Digraph V} (e : LineVertex D) : V := e.val.2

/-- The tail of a line-digraph vertex constructed from a pair `p` is `p.1`. -/
@[simp] lemma LineVertex.tail_mk {D : Digraph V} (p : V × V) (h : D.Adj p.1 p.2) :
    LineVertex.tail ⟨p, h⟩ = p.1 := rfl

/-- The head of a line-digraph vertex constructed from a pair `p` is `p.2`. -/
@[simp] lemma LineVertex.head_mk {D : Digraph V} (p : V × V) (h : D.Adj p.1 p.2) :
    LineVertex.head ⟨p, h⟩ = p.2 := rfl

/-- Every vertex `e : LineVertex D` witnesses adjacency `D.Adj e.tail e.head`. -/
@[simp] lemma LineVertex.adj {D : Digraph V} (e : LineVertex D) :
    D.Adj e.tail e.head := e.property

/-- Two vertices of the line digraph are equal if and only if they have the same tail and head. -/
@[ext] lemma LineVertex.ext {D : Digraph V} {e₁ e₂ : LineVertex D}
    (ht : e₁.tail = e₂.tail) (hh : e₁.head = e₂.head) : e₁ = e₂ :=
  Subtype.ext (Prod.ext ht hh)

/-- Finiteness of `LineVertex D` when `V` is finite and `D.Adj` is decidable. -/
instance instFintypeLineVertex [Fintype V] {D : Digraph V} [DecidableRel D.Adj] :
    Fintype (LineVertex D) :=
  Subtype.fintype _

/-- Decidable equality on `LineVertex D` inherited from `V`. -/
instance instDecidableEqLineVertex [DecidableEq V] {D : Digraph V} :
    DecidableEq (LineVertex D) :=
  Subtype.instDecidableEq

/-- Canonical equivalence between `LineVertex D` and `TauCeti`'s total arrow type
`Σ u v, D.AdjHom u v`. -/
def lineVertexEquivSigmaAdjHom (D : Digraph V) : LineVertex D ≃ Σ u v, D.AdjHom u v where
  toFun e := ⟨e.tail, e.head, ⟨e.adj⟩⟩
  invFun a := ⟨(a.1, a.2.1), a.2.2.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `lineVertexEquivSigmaAdjHom D` on a line-digraph vertex `e`. -/
@[simp] theorem lineVertexEquivSigmaAdjHom_apply (D : Digraph V) (e : LineVertex D) :
    lineVertexEquivSigmaAdjHom D e = ⟨e.tail, e.head, ⟨e.adj⟩⟩ := rfl

/-- Evaluation of `(lineVertexEquivSigmaAdjHom D).symm` on a total arrow `a`. -/
@[simp] theorem lineVertexEquivSigmaAdjHom_symm_apply (D : Digraph V)
    (a : Σ u v, D.AdjHom u v) :
    (lineVertexEquivSigmaAdjHom D).symm a = ⟨(a.1, a.2.1), a.2.2.down⟩ := rfl

/-- On a finite vertex type, the number of vertices of `D.lineDigraph` equals `D.arcCount`. -/
theorem card_lineVertex_eq_arcCount [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card (LineVertex D) = D.arcCount := by
  rw [arcCount_eq_card_sigmaAdjHom, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (lineVertexEquivSigmaAdjHom D)

/-- The **line digraph** `D.lineDigraph` of a digraph `D`, whose vertices are the arcs of `D` and
where an arc `e₁` is adjacent to `e₂` whenever `e₁.head = e₂.tail`. -/
def lineDigraph (D : Digraph V) : Digraph (LineVertex D) where
  Adj e₁ e₂ := e₁.head = e₂.tail

/-- Definitional unfolding of `Digraph.lineDigraph`. -/
lemma lineDigraph_def (D : Digraph V) :
    D.lineDigraph = ⟨fun e₁ e₂ ↦ e₁.head = e₂.tail⟩ := rfl

/-- Adjacency characterization in `Digraph.lineDigraph`: `e₁` is adjacent to `e₂` if and only if
the head of `e₁` equals the tail of `e₂`. -/
@[simp, grind =] lemma lineDigraph_adj (D : Digraph V) (e₁ e₂ : LineVertex D) :
    D.lineDigraph.Adj e₁ e₂ ↔ e₁.head = e₂.tail := Iff.rfl

/-- Decidable adjacency in `D.lineDigraph` when `V` has decidable equality. -/
instance instDecidableRelLineDigraphAdj [DecidableEq V] (D : Digraph V) :
    DecidableRel D.lineDigraph.Adj :=
  fun e₁ e₂ ↦ decEq e₁.head e₂.tail

/-- The outdegree of an arc `e` in `D.lineDigraph` equals `D.outDegree e.head`. -/
theorem outDegree_lineDigraph [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (e : LineVertex D) :
    D.lineDigraph.outDegree e = D.outDegree e.head := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  refine Finset.card_bij (fun e' _ ↦ e'.head)
    (fun e' he' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at he' ⊢
      exact he' ▸ e'.adj)
    (fun e₁ he₁ e₂ he₂ (hhead : e₁.head = e₂.head) ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at he₁ he₂
      exact LineVertex.ext (he₁.symm.trans he₂) hhead)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨(e.head, w), hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- The indegree of an arc `e` in `D.lineDigraph` equals `D.inDegree e.tail`. -/
theorem inDegree_lineDigraph [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (e : LineVertex D) :
    D.lineDigraph.inDegree e = D.inDegree e.tail := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
  refine Finset.card_bij (fun e' _ ↦ e'.tail)
    (fun e' he' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at he' ⊢
      exact he' ▸ e'.adj)
    (fun e₁ he₁ e₂ he₂ (htail : e₁.tail = e₂.tail) ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at he₁ he₂
      exact LineVertex.ext htail (he₁.trans he₂.symm))
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨(u, e.tail), hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- The total number of arcs in `D.lineDigraph` equals `∑ v : V, D.inDegree v * D.outDegree v`. -/
theorem arcCount_lineDigraph [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    D.lineDigraph.arcCount = ∑ v : V, D.inDegree v * D.outDegree v := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  simp_rw [outDegree_lineDigraph]
  rw [← Finset.sum_fiberwise_of_maps_to (g := LineVertex.head)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
    Finset.sum_const, smul_eq_mul]
  congr 1
  rw [inDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.tail)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he ▸ e.adj)
    (fun e₁ he₁ e₂ he₂ (ht : e₁.tail = e₂.tail) ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact LineVertex.ext ht (he₁.trans he₂.symm))
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨(u, v), hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- An isomorphism `φ : D.Iso E` between digraphs induces an isomorphism
`D.lineDigraph.Iso E.lineDigraph` between their line digraphs. -/
def Iso.lineDigraphIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.lineDigraph.Iso E.lineDigraph where
  toFun e := ⟨(φ e.tail, φ e.head), φ.map_rel_iff.mpr e.adj⟩
  invFun e := ⟨(φ.symm e.tail, φ.symm e.head), φ.symm.map_rel_iff.mpr e.adj⟩
  left_inv e := LineVertex.ext (φ.symm_apply_apply e.tail) (φ.symm_apply_apply e.head)
  right_inv e := LineVertex.ext (φ.apply_symm_apply e.tail) (φ.apply_symm_apply e.head)
  map_rel_iff' := by
    simp only [lineDigraph_adj]
    exact φ.injective.eq_iff

/-- Evaluation of `φ.lineDigraphIso` on a vertex `e : LineVertex D`. -/
@[simp] theorem Iso.lineDigraphIso_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (e : LineVertex D) :
    φ.lineDigraphIso e = ⟨(φ e.tail, φ e.head), φ.map_rel_iff.mpr e.adj⟩ := rfl

/-- Evaluation of `φ.lineDigraphIso.symm` on a vertex `e : LineVertex E`. -/
@[simp] theorem Iso.lineDigraphIso_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (e : LineVertex E) :
    φ.lineDigraphIso.symm e = ⟨(φ.symm e.tail, φ.symm e.head), φ.symm.map_rel_iff.mpr e.adj⟩ := rfl

end LineVerticesAndDigraph

section EulerToHamilton

variable {V : Type*}

private lemma arrows_consecutive_append {U : Type*} {Q : U → U → Type*} {s : U}
    (l : List (Σ x y, Q x y)) (a : Σ x y, Q x y)
    (hemp : l = [] → s = a.1)
    (ih_cons : ∀ (i : ℕ) (hi : i + 1 < l.length), (l[i]).2.1 = (l[i + 1]).1)
    (ih_ends : ∀ (hpos : 0 < l.length), (l[0]).1 = s ∧ (l[l.length - 1]).2.1 = a.1) :
    (∀ (i : ℕ) (hi : i + 1 < (l ++ [a]).length),
      ((l ++ [a])[i]).2.1 = ((l ++ [a])[i + 1]).1) ∧
    (∀ (hpos : 0 < (l ++ [a]).length),
      ((l ++ [a])[0]).1 = s ∧ ((l ++ [a])[(l ++ [a]).length - 1]).2.1 = a.2.1) := by
  simp only [List.length_append, List.length_singleton]
  refine ⟨fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · by_cases hi' : i + 1 < l.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
      exact ih_cons i hi'
    · have hp_pos : 0 < l.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hzero : l.length - (i + 1) = 0 := by omega
      simp only [List.getElem_singleton]
      have hlast : l[i]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
      rw [hlast]
      exact (ih_ends hp_pos).2
  · refine ⟨?_, ?_⟩
    · by_cases hp0 : l.length = 0
      · have hnil : l = [] := List.length_eq_zero_iff.mp hp0
        subst hnil
        simpa using (hemp rfl).symm
      · rw [List.getElem_append_left (by omega)]
        exact (ih_ends (by omega)).1
    · rw [List.getElem_append_right
        (by simp only [List.length_append, List.length_singleton]; omega)]
      have h_last :
          ([a])[(l ++ [a]).length - 1 - l.length]'(by
            simp only [List.length_append, List.length_singleton]; omega) =
          ([a])[0]'(by simp) := by
        congr 1
        simp only [List.length_append, List.length_singleton]; omega
      rw [h_last]
      rfl

private lemma arrowWalk_arrows_consecutive {U : Type*} {Q : U → U → Type*} :
    ∀ {s t : U} (p : TauCeti.ArrowWalk Q s t),
      (∀ (i : ℕ) (hi : i + 1 < (TauCeti.ArrowWalk.arrows p).length),
        ((TauCeti.ArrowWalk.arrows p)[i]).2.1 = ((TauCeti.ArrowWalk.arrows p)[i + 1]).1) ∧
      (∀ (hpos : 0 < (TauCeti.ArrowWalk.arrows p).length),
        ((TauCeti.ArrowWalk.arrows p)[0]).1 = s ∧
          ((TauCeti.ArrowWalk.arrows p)[(TauCeti.ArrowWalk.arrows p).length - 1]).2.1 = t)
  | s, _, @Quiver.Path.nil _ .(_) _ => ⟨fun _ hi ↦ by simp at hi, fun hpos ↦ by simp at hpos⟩
  | s, t, @Quiver.Path.cons _ .(_) _ x _ p e => by
    obtain ⟨ih_cons, ih_ends⟩ := arrowWalk_arrows_consecutive p
    have hcongr : ∀ l : List (Σ u v, Q u v), l = TauCeti.ArrowWalk.arrows p ++ [⟨x, t, e⟩] →
        (∀ (i : ℕ) (hi : i + 1 < l.length), (l[i]).2.1 = (l[i + 1]).1) ∧
        (∀ (hpos : 0 < l.length), (l[0]).1 = s ∧ (l[l.length - 1]).2.1 = t) := by
      rintro _ rfl
      exact arrows_consecutive_append (TauCeti.ArrowWalk.arrows p) ⟨x, t, e⟩
        (fun hnil ↦ @Quiver.Path.eq_of_length_zero U ⟨Q⟩ s x p
          (TauCeti.ArrowWalk.arrows_eq_nil_iff.mp hnil))
        ih_cons ih_ends
    exact hcongr _ (TauCeti.ArrowWalk.arrows_cons p e)

/-- **Euler-to-Hamilton correspondence for line digraphs**: if a finite digraph `D` with at least
one arc (`1 ≤ D.arcCount`) admits a closed directed Eulerian trail `p`, then its line digraph
`D.lineDigraph` contains a directed Hamilton cycle. -/
theorem IsEulerianTrail.hasDirectedHamiltonCycle_lineDigraph [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {v : V} {p : TauCeti.ArrowWalk D.AdjHom v v}
    (hp : D.IsEulerianTrail p) (harc : 1 ≤ D.arcCount) :
    D.lineDigraph.HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_iff]
  let L : List (LineVertex D) := p.arrows.map (lineVertexEquivSigmaAdjHom D).symm
  have hp_len : p.arrows.length = D.arcCount := by
    rw [TauCeti.ArrowWalk.length_arrows, hp.length_eq_arcCount]
  have hL_len : L.length = Fintype.card (LineVertex D) := by
    rw [List.length_map, hp_len, card_lineVertex_eq_arcCount]
  have hL_nodup : L.Nodup :=
    hp.nodup_arrows.map (lineVertexEquivSigmaAdjHom D).symm.injective
  let m : ℕ := Fintype.card (LineVertex D)
  have hm_eq : m = p.arrows.length := by dsimp [m]; rw [hp_len, card_lineVertex_eq_arcCount]
  have hm_pos : 1 ≤ m := by rw [hm_eq, hp_len]; exact harc
  have : NeZero m := ⟨by omega⟩
  let f : ZMod m → LineVertex D := fun t ↦ L[t.val]'(by rw [hL_len]; exact ZMod.val_lt t)
  have hf_inj : Function.Injective f := fun t₁ t₂ hEq ↦ by
    have hval : t₁.val = t₂.val := (List.Nodup.getElem_inj_iff hL_nodup).mp hEq
    exact ZMod.val_injective m hval
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [m]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun t ↦ ?_⟩
  rw [lineDigraph_adj]
  change (L[t.val]'(by rw [hL_len]; exact ZMod.val_lt t)).head =
    (L[(t + 1).val]'(by rw [hL_len]; exact ZMod.val_lt (t + 1))).tail
  simp only [L, List.getElem_map, lineVertexEquivSigmaAdjHom_symm_apply, LineVertex.head_mk,
    LineVertex.tail_mk]
  obtain ⟨hcons, hends⟩ := arrowWalk_arrows_consecutive p
  have hp_pos : 0 < p.arrows.length := by omega
  by_cases hm1 : m = 1
  · have ht0 : t.val = 0 := by have := ZMod.val_lt t; omega
    have ht1 : (t + 1).val = 0 := by have := ZMod.val_lt (t + 1); omega
    obtain ⟨hstart, hend⟩ := hends hp_pos
    have h_eq_last : p.arrows[t.val]'(by omega) = p.arrows[p.arrows.length - 1]'(by omega) := by
      congr 1; omega
    have h_eq_zero : p.arrows[(t + 1).val]'(by omega) = p.arrows[0]'hp_pos := by
      congr 1
    rw [h_eq_last, h_eq_zero]
    exact hend.trans hstart.symm
  · have h1_val : (1 : ZMod m).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    have hadd_val : (t + 1).val = (t.val + 1) % m := by
      rw [ZMod.val_add, h1_val]
    by_cases hwrap : t.val + 1 < m
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hadd_val, Nat.mod_eq_of_lt hwrap]
      simp only [ht1]
      exact hcons t.val (by omega)
    · have ht_last : t.val = m - 1 := by have := ZMod.val_lt t; omega
      have ht1 : (t + 1).val = 0 := by
        rw [hadd_val, show t.val + 1 = m by omega, Nat.mod_self]
      obtain ⟨hstart, hend⟩ := hends hp_pos
      have h_eq_last : p.arrows[t.val]'(by omega) = p.arrows[p.arrows.length - 1]'(by omega) := by
        congr 1; omega
      have h_eq_zero : p.arrows[(t + 1).val]'(by omega) = p.arrows[0]'hp_pos := by
        congr 1
      rw [h_eq_last, h_eq_zero]
      exact hend.trans hstart.symm

/-- A balanced finite digraph `D` with at least one arc whose active vertices are all weakly
reachable from a base vertex `v` has a Hamiltonian line digraph. -/
theorem hasDirectedHamiltonCycle_lineDigraph_of_isBalanced [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (hbal : D.IsBalanced) (harc : 1 ≤ D.arcCount) (v : V)
    (hreach : ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable v u) :
    D.lineDigraph.HasDirectedHamiltonCycle := by
  obtain ⟨p, hp⟩ := (exists_closed_isEulerianTrail_iff D v).mpr ⟨hbal, hreach⟩
  exact hp.hasDirectedHamiltonCycle_lineDigraph harc

end EulerToHamilton

section LineDigraphWitnesses

/-- Positive non-vacuity witness on `Fin 3`: the line digraph of the directed `3`-cycle
`directedCycle 3` contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_lineDigraph_directedCycle_fin3 :
    (directedCycle 3).lineDigraph.HasDirectedHamiltonCycle := by
  refine hasDirectedHamiltonCycle_lineDigraph_of_isBalanced (directedCycle 3)
    (fun v ↦ ?_) ?_ 0 fun u _ ↦ ?_
  · rw [inDegree_eq_card_filter, outDegree_eq_card_filter]
    simp only [directedCycle_adj]
    fin_cases v <;> decide
  · rw [arcCount_eq_card_filter]
    simp only [directedCycle_adj]
    decide
  · have h01 : (directedCycle 3).toSimpleGraphInclusive.Reachable 0 1 :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl ((directedCycle_adj 0 1).mpr (by decide))⟩
    have h12 : (directedCycle 3).toSimpleGraphInclusive.Reachable 1 2 :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl ((directedCycle_adj 1 2).mpr (by decide))⟩
    fin_cases u
    exacts [.refl 0, h01, h01.trans h12]

/-- Negative non-tautology witness on `Fin 3`: the line digraph of the empty digraph `⊥` has
no vertices and therefore contains no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_lineDigraph_bot_fin3 :
    ¬ (⊥ : Digraph (Fin 3)).lineDigraph.HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_iff]
  rintro ⟨ψ, _⟩
  exact (ψ 0).adj

/-- Non-empty negative witness on `Fin 3`: the line digraph of the single-arc digraph `0 → 1` has
one vertex `(0, 1)` with no self-loop and therefore contains no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_lineDigraph_singleArc_fin3 :
    ¬ ({ Adj := fun u v : Fin 3 ↦ u = 0 ∧ v = 1 } :
      Digraph (Fin 3)).lineDigraph.HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_iff]
  rintro ⟨ψ, hψ⟩
  have hadj := (lineDigraph_adj _ _ _).mp (hψ 0)
  have h0 : (ψ 0).head = 1 := (ψ 0).adj.2
  have h1 : (ψ (0 + 1)).tail = 0 := (ψ (0 + 1)).adj.1
  rw [h0, h1] at hadj
  exact absurd hadj (by decide)

end LineDigraphWitnesses

end Digraph
