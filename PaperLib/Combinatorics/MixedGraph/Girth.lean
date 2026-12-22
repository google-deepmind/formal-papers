module

public import PaperLib.Combinatorics.MixedGraph.Basic
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Combinatorics.SimpleGraph.Girth

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Mixed Cycles and Mixed Girth of Mixed Graphs

This module develops mixed cycles, acyclicity, extended mixed girth (`ℕ∞`), and mixed girth (`ℕ`)
for a mixed graph `X : MixedGraph V` on an arbitrary vertex type `V : Type*`:

1. **Mixed cycles (`MixedGraph.IsMixedCycle`)**:
   closed directed walks `c : TauCeti.ArrowWalk X.toDigraph.AdjHom v v` of positive length with
   nodup tail vertices (`c.IsCycle`) and no repeated underlying edge or arc
   (`(c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup`), characterized equivalently as
   `c.IsCycle ∧ 3 ≤ c.length` (`MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length`), together
   with transport along mixed-graph isomorphisms, arc reversal, digon cycles, and underlying
   simple-graph cycles.
2. **Mixed girth and acyclicity (`MixedGraph.mixedEgirth`, `MixedGraph.mixedGirth`)**:
   infimum definitions over all mixed cycles (`⊤` / `0` when mixed-acyclic), lower-bound and
   existence characterizations, universal lower bound `3 ≤ X.mixedEgirth`, invariance under
   `MixedGraph.reverse` and `MixedGraph.Iso`, monotonicity, comparison inequalities
   `X.underlyingGraph.egirth ≤ X.mixedEgirth ≤ X.digon.egirth`, exact identifications on
   `MixedGraph.ofSimpleGraph` and `MixedGraph.ofOrientedDigraph`, and concrete finite benchmarks on
   `Fin 2` and `Fin 3`.

## Main declarations

- `MixedGraph.IsMixedCycle`, `MixedGraph.isMixedCycle_def`, `MixedGraph.isMixedCycle_iff`,
  `MixedGraph.IsMixedCycle.three_le_length`,
  `MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length`,
  `MixedGraph.Iso.mapMixedWalk`, `MixedGraph.Iso.isMixedCycle_map_iff`
- `MixedGraph.IsMixedAcyclic`, `MixedGraph.mixedEgirth`, `MixedGraph.mixedGirth`,
  `MixedGraph.le_mixedEgirth_iff`, `MixedGraph.three_le_mixedEgirth`,
  `MixedGraph.mixedEgirth_eq_top_iff_isMixedAcyclic`,
  `MixedGraph.mixedGirth_eq_zero_iff_isMixedAcyclic`, `MixedGraph.mixedEgirth_reverse`,
  `MixedGraph.Iso.mixedEgirth_eq`, `MixedGraph.underlyingGraph_egirth_le_mixedEgirth`,
  `MixedGraph.mixedEgirth_le_digon_egirth`, `MixedGraph.mixedEgirth_ofSimpleGraph`,
  `MixedGraph.mixedEgirth_ofOrientedDigraph`
- `MixedGraph.mixedEgirth_directedTriangle`, `MixedGraph.mixedEgirth_mixedTriangle`,
  `MixedGraph.isMixedAcyclic_singleArcPair`

## References

* Geoffrey Exoo, *A Mixed Graph Achieving A Moore-like Bound*, arXiv:2206.07153 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function TauCeti

namespace MixedGraph

/-! ### 1. Mixed Cycles -/

section MixedCycles

variable {V W : Type*}

/-- A mixed cycle in `X : MixedGraph V` based at `v`: a closed directed walk `c` in `X.toDigraph`
which is a simple directed cycle (`c.IsCycle`) and uses no undirected digon or oriented arc twice
(`(c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup`). -/
def IsMixedCycle (X : MixedGraph V) {v : V}
    (c : ArrowWalk X.toDigraph.AdjHom v v) : Prop :=
  c.IsCycle ∧ (c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup

/-- Definitional unfolding of `MixedGraph.IsMixedCycle`. -/
lemma isMixedCycle_def (X : MixedGraph V) {v : V}
    (c : ArrowWalk X.toDigraph.AdjHom v v) :
    X.IsMixedCycle c = (c.IsCycle ∧ (c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup) := rfl

/-- Characterization of `MixedGraph.IsMixedCycle`. -/
theorem isMixedCycle_iff {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} :
    X.IsMixedCycle c ↔ c.IsCycle ∧ (c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup := .rfl

/-- Every mixed cycle is a directed cycle in `X.toDigraph`. -/
theorem IsMixedCycle.isCycle {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) : c.IsCycle := hc.1

/-- Every mixed cycle traverses each unordered vertex pair at most once. -/
theorem IsMixedCycle.nodup_edgeSym2 {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) :
    (c.arrows.map fun a ↦ s(a.1, a.2.1)).Nodup := hc.2

/-- Every mixed cycle has positive length. -/
theorem IsMixedCycle.pos_length {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) : 0 < c.length :=
  ((ArrowWalk.isCycle_def c).mp hc.1).1

private lemma two_le_length_of_isCycle {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : c.IsCycle) : 2 ≤ c.length :=
  X.isLoopless_toDigraph.two_le_length_of_isCycle hc

private lemma arrowWalk_length_two_arrows {Q : V → V → Type*} {v : V}
    (c : ArrowWalk Q v v) (hlen : c.length = 2) :
    ∃ (u : V) (e₁ : Q v u) (e₂ : Q u v),
      c.arrows = [⟨v, u, e₁⟩, ⟨u, v, e₂⟩] := by
  cases c with
  | nil => simp [ArrowWalk.length] at hlen
  | @cons u₁ _ p e₂ =>
    cases p with
    | nil => simp [ArrowWalk.length] at hlen
    | @cons u₂ _ q e₁ =>
      cases q with
      | nil =>
        refine ⟨u₁, e₁, e₂, ?_⟩
        simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
      | cons _ _ =>
        change _ + 1 + 1 + 1 = 2 at hlen
        omega

/-- Every mixed cycle in `X : MixedGraph V` has length at least `3`. -/
theorem IsMixedCycle.three_le_length {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) : 3 ≤ c.length := by
  have h2 := two_le_length_of_isCycle hc.1
  by_contra hlt
  have hlen : c.length = 2 := by omega
  obtain ⟨u, e₁, e₂, har⟩ := arrowWalk_length_two_arrows c hlen
  have hnodup := hc.2
  rw [har, List.map_cons, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton]
    at hnodup
  exact hnodup.1 Sym2.eq_swap

private lemma map_fst_arrows {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t) :
    p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons x y q e ih =>
    rw [ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih,
      ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    exact @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s x q

private lemma arrows_getElem_snd_fst {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t)
    (i : ℕ) (hi : i < p.arrows.length) (hv : i + 1 < p.vertices.length) :
    (p.arrows[i]'hi).2.1 = p.vertices[i + 1]'hv := by
  have hmap := ArrowWalk.map_target_arrows p
  have h1 : (p.arrows.map (fun a ↦ a.2.1))[i]'(by simpa using hi) =
      (p.vertices.tail)[i]'(by rw [← hmap]; simpa using hi) := by simp_rw [hmap]
  simpa [List.getElem_tail] using h1

private lemma arrows_getElem_fst {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t)
    (i : ℕ) (hi : i < p.arrows.length) (hv : i < p.vertices.length) :
    (p.arrows[i]'hi).1 = p.vertices[i]'hv := by
  have hmap := map_fst_arrows p
  have h1 : (p.arrows.map (fun a ↦ a.1))[i]'(by simpa using hi) =
      (p.vertices.dropLast)[i]'(by rw [← hmap]; simpa using hi) := by simp_rw [hmap]
  simpa [List.getElem_dropLast] using h1

/-- In a mixed graph `X`, a closed directed walk in `X.toDigraph` is a mixed cycle if and only if
it is a simple directed cycle of length at least `3`. -/
theorem isMixedCycle_iff_isCycle_and_three_le_length {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} :
    X.IsMixedCycle c ↔ c.IsCycle ∧ 3 ≤ c.length := by
  refine ⟨fun hc ↦ ⟨hc.1, hc.three_le_length⟩, fun ⟨hc, hlen⟩ ↦ ⟨hc, ?_⟩⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map] at hij
  have harlen : c.arrows.length = c.length := ArrowWalk.length_arrows c
  have hcl_qp : (@Quiver.Path.vertices V ⟨X.toDigraph.AdjHom⟩ v v c).length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨X.toDigraph.AdjHom⟩ v v c
  have hcl : c.vertices.length = c.length + 1 := hcl_qp
  have hi : i.val < c.arrows.length := by simpa using i.isLt
  have hj : j.val < c.arrows.length := by simpa using j.isLt
  have hiv : i.val < c.length := by omega
  have hjv : j.val < c.length := by omega
  rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have har_nodup := hc.nodup_arrows
    have hidx : (⟨i.val, hi⟩ : Fin c.arrows.length) = ⟨j.val, hj⟩ := by
      apply List.nodup_iff_injective_getElem.mp har_nodup
      rcases hci : c.arrows[i.val]'hi with ⟨x₁, y₁, e₁⟩
      rcases hcj : c.arrows[j.val]'hj with ⟨x₂, y₂, e₂⟩
      rw [hci, hcj] at h1 h2
      simp only at h1 h2
      subst h1 h2
      obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
      exact hci.trans hcj.symm
    exact Fin.ext (@congrArg (Fin c.arrows.length) ℕ _ _ Fin.val hidx)
  · have htail_nodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc).2
    have h0 : c.vertices[0]'(by rw [ArrowWalk.vertices]; rw [hcl_qp]; omega) = v :=
      @Quiver.Path.getElem_vertices_zero V ⟨X.toDigraph.AdjHom⟩ v v c
    have hlast : c.vertices[c.length]'(by omega) = v := by
      have hgl := @Quiver.Path.vertices_getLast V ⟨X.toDigraph.AdjHom⟩ v v c
        (@Quiver.Path.vertices_ne_nil V ⟨X.toDigraph.AdjHom⟩ v v c)
      rw [List.getLast_eq_getElem] at hgl
      convert hgl using 2
      omega
    have htail_len : c.vertices.tail.length = c.length := by rw [List.length_tail, hcl]; omega
    have hget_tail : ∀ (k : ℕ) (hk : k < c.length),
        c.vertices.tail[k]'(by omega) = c.vertices[k + 1]'(by omega) := fun k _ ↦ by
      rw [List.getElem_tail]
    have hcyc_eq : ∀ (k : ℕ) (hk : k ≤ c.length),
        c.vertices[k]'(by omega) =
          c.vertices.tail[if k = 0 then c.length - 1 else k - 1]'(by
            split_ifs <;> omega) := by
      intro k hk
      split_ifs with hk0
      · subst hk0
        rw [hget_tail (c.length - 1) (by omega)]
        have : c.length - 1 + 1 = c.length := by omega
        simp only [this]
        exact h0.trans hlast.symm
      · rw [hget_tail (k - 1) (by omega)]
        congr 1; omega
    have h1' : c.vertices[i.val]'(by omega) = c.vertices[j.val + 1]'(by omega) := by
      rw [← arrows_getElem_fst c i.val hi (by omega),
        ← arrows_getElem_snd_fst c j.val hj (by omega)]
      exact h1
    have h2' : c.vertices[i.val + 1]'(by omega) = c.vertices[j.val]'(by omega) := by
      rw [← arrows_getElem_snd_fst c i.val hi (by omega),
        ← arrows_getElem_fst c j.val hj (by omega)]
      exact h2
    rw [hcyc_eq i.val (by omega), ← hget_tail j.val hjv] at h1'
    rw [← hget_tail i.val hiv, hcyc_eq j.val (by omega)] at h2'
    have hinj := List.nodup_iff_injective_getElem.mp htail_nodup
    let idxI : Fin c.vertices.tail.length :=
      ⟨if i.val = 0 then c.length - 1 else i.val - 1, by split_ifs <;> omega⟩
    let idxJ : Fin c.vertices.tail.length :=
      ⟨if j.val = 0 then c.length - 1 else j.val - 1, by split_ifs <;> omega⟩
    have hidx1 : idxI.val = j.val :=
      congrArg Fin.val (@hinj idxI ⟨j.val, by omega⟩ h1')
    have hidx2 : i.val = idxJ.val :=
      congrArg Fin.val (@hinj ⟨i.val, by omega⟩ idxJ h2')
    simp only [idxI, idxJ] at hidx1 hidx2
    exfalso
    split_ifs at hidx1 hidx2 <;> omega

/-- Transport a directed walk in `X.toDigraph` along a mixed-graph isomorphism `φ : X.Iso Y`. -/
def Iso.mapMixedWalk {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    ArrowWalk Y.toDigraph.AdjHom (φ u) (φ v) :=
  Digraph.Hom.mapArrowWalk
    (⟨φ, fun {a b} hab ↦ by
      rw [toDigraph_adj] at hab ⊢
      exact hab.elim (fun hd ↦ .inl (φ.map_digon_iff.mpr hd))
        (fun ha ↦ .inr (φ.map_arc_iff.mpr ha))⟩ : X.toDigraph.Hom Y.toDigraph) p

/-- Pushing a mixed walk along `φ : X.Iso Y` preserves its length. -/
@[simp] theorem Iso.length_mapMixedWalk {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y)
    {u v : V} (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (φ.mapMixedWalk p).length = p.length :=
  Digraph.Hom.length_mapArrowWalk _ p

/-- Pushing a mixed walk along `φ : X.Iso Y` maps its vertex list by `φ`. -/
@[simp] theorem Iso.vertices_mapMixedWalk {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y)
    {u v : V} (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (φ.mapMixedWalk p).vertices = p.vertices.map φ :=
  Digraph.Hom.vertices_mapArrowWalk _ p

/-- Mixed-graph isomorphisms preserve and reflect mixed cycles. -/
theorem Iso.isMixedCycle_map_iff {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) {v : V}
    (c : ArrowWalk X.toDigraph.AdjHom v v) :
    Y.IsMixedCycle (φ.mapMixedWalk c) ↔ X.IsMixedCycle c := by
  rw [isMixedCycle_iff_isCycle_and_three_le_length,
    isMixedCycle_iff_isCycle_and_three_le_length,
    ArrowWalk.isCycle_def, ArrowWalk.isCycle_def,
    φ.length_mapMixedWalk, φ.vertices_mapMixedWalk, ← List.map_tail,
    List.nodup_map_iff (f := ⇑φ) φ.injective]

/-- Lift an undirected walk in `X.digon` to a mixed walk in `X.toDigraph`. -/
def digonWalkToMixedWalk {X : MixedGraph V} {u v : V} :
    X.digon.Walk u v → ArrowWalk X.toDigraph.AdjHom u v
  | .nil => ArrowWalk.nil _
  | .cons h q => ((ArrowWalk.nil _).cons ⟨.inl h⟩).comp (digonWalkToMixedWalk q)

/-- Lifting the nil digon walk yields the nil mixed walk. -/
@[simp] theorem digonWalkToMixedWalk_nil {X : MixedGraph V} (u : V) :
    digonWalkToMixedWalk (.nil : X.digon.Walk u u) = ArrowWalk.nil u := rfl

/-- Lifting a cons digon walk prepends a digon step to the lifted tail walk. -/
@[simp] theorem digonWalkToMixedWalk_cons {X : MixedGraph V} {u v w : V}
    (h : X.digon.Adj u v) (q : X.digon.Walk v w) :
    digonWalkToMixedWalk (SimpleGraph.Walk.cons h q) =
      ((ArrowWalk.nil u).cons ⟨.inl h⟩).comp (digonWalkToMixedWalk q) := rfl

/-- Lifting a digon walk to a mixed walk preserves its length. -/
@[simp] theorem length_digonWalkToMixedWalk {X : MixedGraph V} {u v : V}
    (p : X.digon.Walk u v) : (digonWalkToMixedWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    let s : ArrowWalk X.toDigraph.AdjHom a b :=
      (ArrowWalk.nil a).cons ⟨(X.toDigraph_adj a b).mpr (.inl h)⟩
    have hcomp : (s.comp (digonWalkToMixedWalk q)).length =
        s.length + (digonWalkToMixedWalk q).length :=
      @Quiver.Path.length_comp V ⟨X.toDigraph.AdjHom⟩ a b s c (digonWalkToMixedWalk q)
    change (s.comp (digonWalkToMixedWalk q)).length = q.length + 1
    rw [hcomp, ih]
    change 1 + q.length = q.length + 1
    omega

/-- Lifting a digon walk to a mixed walk preserves its vertex list. -/
@[simp] theorem vertices_digonWalkToMixedWalk {X : MixedGraph V} {u v : V}
    (p : X.digon.Walk u v) : (digonWalkToMixedWalk p).vertices = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    rw [digonWalkToMixedWalk, ArrowWalk.vertices_nil_cons_comp, ih,
      SimpleGraph.Walk.support_cons]

/-- Every simple cycle in `X.digon` lifts to a mixed cycle in `X` of the same length. -/
theorem isMixedCycle_digonWalkToMixedWalk {X : MixedGraph V} {v : V}
    {w : X.digon.Walk v v} (hw : w.IsCycle) :
    X.IsMixedCycle (digonWalkToMixedWalk w) := by
  rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [length_digonWalkToMixedWalk]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 3) hw.three_le_length
  · rw [vertices_digonWalkToMixedWalk]
    exact hw.support_nodup
  · rw [length_digonWalkToMixedWalk]
    exact hw.three_le_length

/-- Forget edge directions to project a mixed walk in `X.toDigraph` to a walk in
`X.underlyingGraph`. -/
def mixedWalkToUnderlyingWalk {X : MixedGraph V} {u : V} :
    ∀ {v : V}, ArrowWalk X.toDigraph.AdjHom u v → X.underlyingGraph.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
    (mixedWalkToUnderlyingWalk q).concat (e.down.elim .inl (fun ha ↦ .inr (.inl ha)))

/-- Projecting a mixed walk to `X.underlyingGraph` preserves its length. -/
@[simp] theorem length_mixedWalkToUnderlyingWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (mixedWalkToUnderlyingWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    change ((mixedWalkToUnderlyingWalk _).concat _).length = ArrowWalk.length _ + 1
    rw [SimpleGraph.Walk.length_concat, ih]

/-- Projecting a mixed walk to `X.underlyingGraph` preserves its vertex support. -/
@[simp] theorem support_mixedWalkToUnderlyingWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (mixedWalkToUnderlyingWalk p).support = p.vertices := by
  induction p with
  | nil => rfl
  | cons q e ih =>
    change ((mixedWalkToUnderlyingWalk q).concat _).support = (ArrowWalk.cons q e).vertices
    rw [SimpleGraph.Walk.support_concat, ArrowWalk.vertices_cons, ih, List.concat_eq_append]

private lemma edges_mixedWalkToUnderlyingWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (mixedWalkToUnderlyingWalk p).edges = p.arrows.map fun a ↦ s(a.1, a.2.1) := by
  induction p with
  | nil => simp [mixedWalkToUnderlyingWalk, ArrowWalk.arrows_nil]
  | cons q e ih =>
    change ((mixedWalkToUnderlyingWalk q).concat _).edges =
      (ArrowWalk.cons q e).arrows.map fun a ↦ s(a.1, a.2.1)
    rw [SimpleGraph.Walk.edges_concat, ArrowWalk.arrows_cons, List.map_append,
      List.map_singleton, List.concat_eq_append, ih]

/-- Every mixed cycle in `X` projects to a simple cycle in `X.underlyingGraph` of the same
length. -/
theorem IsMixedCycle.isCycle_toUnderlyingWalk {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) :
    (mixedWalkToUnderlyingWalk c).IsCycle := by
  refine { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }
  · rw [edges_mixedWalkToUnderlyingWalk]
    exact hc.2
  · intro hnil
    have hlen := congrArg SimpleGraph.Walk.length hnil
    simp only [length_mixedWalkToUnderlyingWalk, SimpleGraph.Walk.length_nil] at hlen
    exact hc.pos_length.ne' hlen
  · rw [support_mixedWalkToUnderlyingWalk]
    exact ((ArrowWalk.isCycle_def c).mp hc.1).2

private def reverseMixedWalk {X : MixedGraph V} {u : V} :
    ∀ {v : V}, ArrowWalk X.toDigraph.AdjHom u v → ArrowWalk X.reverse.toDigraph.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
    ((ArrowWalk.nil _).cons ⟨by
      rw [toDigraph_adj, reverse_digon, reverse_arc]
      exact e.down.elim (fun hd ↦ .inl hd.symm) .inr⟩).comp (reverseMixedWalk q)

private lemma length_reverseMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (reverseMixedWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let s : ArrowWalk X.reverse.toDigraph.AdjHom y x :=
      (ArrowWalk.nil y).cons ⟨by
        rw [toDigraph_adj, reverse_digon, reverse_arc]
        exact e.down.elim (fun hd ↦ .inl hd.symm) .inr⟩
    have hcomp : (s.comp (reverseMixedWalk q)).length = s.length + (reverseMixedWalk q).length :=
      @Quiver.Path.length_comp V ⟨X.reverse.toDigraph.AdjHom⟩ y x s u (reverseMixedWalk q)
    change (s.comp (reverseMixedWalk q)).length = ArrowWalk.length q + 1
    rw [hcomp, ih]
    change 1 + ArrowWalk.length q = ArrowWalk.length q + 1
    omega

private lemma vertices_reverseMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (reverseMixedWalk p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let e' : X.reverse.toDigraph.AdjHom y x := ⟨by
      rw [toDigraph_adj, reverse_digon, reverse_arc]
      exact e.down.elim (fun hd ↦ .inl hd.symm) .inr⟩
    change ((ArrowWalk.nil y |>.cons e').comp (reverseMixedWalk q)).vertices =
      (ArrowWalk.cons q e).vertices.reverse
    rw [ArrowWalk.vertices_nil_cons_comp, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private lemma isCycle_reverseMixedWalk {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : c.IsCycle) :
    (reverseMixedWalk c).IsCycle := by
  rw [ArrowWalk.isCycle_def] at hc ⊢
  refine ⟨by rw [length_reverseMixedWalk]; exact hc.1, ?_⟩
  rw [vertices_reverseMixedWalk]
  cases c with
  | nil => exact (Nat.lt_irrefl 0 hc.1).elim
  | @cons x _ q e =>
    have hqne : ArrowWalk.vertices q ≠ [] :=
      @Quiver.Path.vertices_ne_nil V ⟨X.toDigraph.AdjHom⟩ v x q
    have hqhead : ArrowWalk.vertices q = v :: (ArrowWalk.vertices q).tail := by
      conv_lhs => rw [← List.cons_head_tail hqne]
      rw [@Quiver.Path.vertices_head_eq V ⟨X.toDigraph.AdjHom⟩ v x q hqne]
    have hcv : (ArrowWalk.cons (Q := X.toDigraph.AdjHom) q e).vertices =
        v :: ((ArrowWalk.vertices q).tail ++ [v]) := by
      conv_lhs => rw [ArrowWalk.vertices_cons, List.concat_eq_append, hqhead]
      rfl
    have htail : ((ArrowWalk.vertices q).tail ++ [v]).Nodup := by
      have h2 := hc.2
      change (ArrowWalk.cons (Q := X.toDigraph.AdjHom) q e).vertices.tail.Nodup at h2
      rw [hcv] at h2
      exact h2
    have hveq : (ArrowWalk.cons (Q := X.toDigraph.AdjHom) q e).vertices =
        v :: ((ArrowWalk.vertices q).tail ++ [v]) := hcv
    change (ArrowWalk.cons (Q := X.toDigraph.AdjHom) q e).vertices.reverse.tail.Nodup
    rw [hveq, List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append, List.tail_cons, List.nodup_append]
    rw [List.nodup_append] at htail
    exact ⟨List.nodup_reverse.mpr htail.1, List.nodup_singleton v, fun a ha b hb ↦
      htail.2.2 a (List.mem_reverse.mp ha) b hb⟩

/-- Reversing all arcs preserves the existence of a mixed cycle of any given length. -/
theorem exists_isMixedCycle_reverse_iff {X : MixedGraph V} {n : ℕ} :
    (∃ (v : V) (c : ArrowWalk X.reverse.toDigraph.AdjHom v v),
      X.reverse.IsMixedCycle c ∧ c.length = n) ↔
      (∃ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v),
        X.IsMixedCycle c ∧ c.length = n) := by
  have hstep : ∀ (Y : MixedGraph V) (v : V) (c : ArrowWalk Y.toDigraph.AdjHom v v),
      Y.IsMixedCycle c →
      ∃ c' : ArrowWalk Y.reverse.toDigraph.AdjHom v v,
        Y.reverse.IsMixedCycle c' ∧ c'.length = c.length := by
    intro Y v c hc
    refine ⟨reverseMixedWalk c, ?_, length_reverseMixedWalk c⟩
    rw [isMixedCycle_iff_isCycle_and_three_le_length]
    exact ⟨isCycle_reverseMixedWalk hc.1, by rw [length_reverseMixedWalk]; exact hc.three_le_length⟩
  constructor
  · rintro ⟨v, c, hc, rfl⟩
    obtain ⟨c', hc', hlen⟩ := hstep X.reverse v c hc
    let φ : X.reverse.reverse.Iso X := ⟨Equiv.refl V, fun {a b} ↦ .rfl, fun {a b} ↦ .rfl⟩
    exact ⟨φ v, φ.mapMixedWalk c', (φ.isMixedCycle_map_iff c').mpr hc',
      (φ.length_mapMixedWalk c').trans hlen⟩
  · rintro ⟨v, c, hc, rfl⟩
    obtain ⟨c', hc', hlen⟩ := hstep X v c hc
    exact ⟨v, c', hc', hlen⟩

end MixedCycles

/-! ### 2. Mixed Acyclicity, Extended Mixed Girth, and Mixed Girth -/

section MixedGirth

variable {V W : Type*}

/-- A mixed graph `X` is mixed-acyclic if it contains no mixed cycles. -/
def IsMixedAcyclic (X : MixedGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : ArrowWalk X.toDigraph.AdjHom v v), ¬ X.IsMixedCycle c

/-- Definitional unfolding of `MixedGraph.IsMixedAcyclic`. -/
lemma isMixedAcyclic_def (X : MixedGraph V) :
    X.IsMixedAcyclic = ∀ ⦃v : V⦄ (c : ArrowWalk X.toDigraph.AdjHom v v), ¬ X.IsMixedCycle c :=
  rfl

/-- Characterization of `MixedGraph.IsMixedAcyclic`. -/
theorem isMixedAcyclic_iff {X : MixedGraph V} :
    X.IsMixedAcyclic ↔ ∀ ⦃v : V⦄ (c : ArrowWalk X.toDigraph.AdjHom v v), ¬ X.IsMixedCycle c :=
  .rfl

/-- The extended mixed girth of a mixed graph `X`, defined as the infimum in `ℕ∞` of the lengths
of all mixed cycles in `X` (`⊤` when `X` is mixed-acyclic). -/
noncomputable def mixedEgirth (X : MixedGraph V) : ℕ∞ :=
  ⨅ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v) (_ : X.IsMixedCycle c), (c.length : ℕ∞)

/-- Definitional unfolding of `MixedGraph.mixedEgirth`. -/
lemma mixedEgirth_def (X : MixedGraph V) :
    X.mixedEgirth =
      ⨅ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v) (_ : X.IsMixedCycle c),
        (c.length : ℕ∞) := rfl

/-- The natural-number mixed girth of `X`, returning `0` when `X` is mixed-acyclic. -/
noncomputable def mixedGirth (X : MixedGraph V) : ℕ :=
  X.mixedEgirth.toNat

/-- Definitional unfolding of `MixedGraph.mixedGirth`. -/
lemma mixedGirth_def (X : MixedGraph V) : X.mixedGirth = X.mixedEgirth.toNat := rfl

/-- Lower-bound characterization of `MixedGraph.mixedEgirth`. -/
@[simp] theorem le_mixedEgirth_iff {X : MixedGraph V} {n : ℕ∞} :
    n ≤ X.mixedEgirth ↔
      ∀ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v), X.IsMixedCycle c → n ≤ c.length := by
  simp only [mixedEgirth_def, le_iInf_iff]

/-- The extended mixed girth of `X` is at most the length of any mixed cycle in `X`. -/
theorem IsMixedCycle.mixedEgirth_le_length {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) :
    X.mixedEgirth ≤ c.length :=
  le_mixedEgirth_iff.mp le_rfl v c hc

/-- The natural-number mixed girth of `X` is at most the length of any mixed cycle in `X`. -/
theorem IsMixedCycle.mixedGirth_le_length {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) :
    X.mixedGirth ≤ c.length :=
  ENat.natCast_le_natCast.mp <| X.mixedEgirth.natCast_toNat_le_self.trans hc.mixedEgirth_le_length

/-- Every mixed graph `X : MixedGraph V` has extended mixed girth at least `3`. -/
theorem three_le_mixedEgirth (X : MixedGraph V) : 3 ≤ X.mixedEgirth :=
  le_mixedEgirth_iff.mpr fun _ _ hc ↦ by exact_mod_cast hc.three_le_length

/-- A mixed graph has infinite extended mixed girth if and only if it is mixed-acyclic. -/
@[simp] theorem mixedEgirth_eq_top_iff_isMixedAcyclic {X : MixedGraph V} :
    X.mixedEgirth = ⊤ ↔ X.IsMixedAcyclic := by
  rw [eq_top_iff, le_mixedEgirth_iff, isMixedAcyclic_iff]
  simp only [top_le_iff, ENat.natCast_ne_top, imp_false]

/-- A mixed graph has finite extended mixed girth if and only if it contains a mixed cycle. -/
theorem mixedEgirth_ne_top_iff {X : MixedGraph V} :
    X.mixedEgirth ≠ ⊤ ↔ ¬ X.IsMixedAcyclic :=
  mixedEgirth_eq_top_iff_isMixedAcyclic.not

/-- Whenever `X.mixedEgirth ≠ ⊤`, there exists a mixed cycle attaining `X.mixedEgirth`. -/
theorem exists_isMixedCycle_length_eq_mixedEgirth_of_ne_top {X : MixedGraph V}
    (h : X.mixedEgirth ≠ ⊤) :
    ∃ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v),
      X.IsMixedCycle c ∧ (c.length : ℕ∞) = X.mixedEgirth := by
  let S := Σ v : V, {c : ArrowWalk X.toDigraph.AdjHom v v // X.IsMixedCycle c}
  have heg : X.mixedEgirth = ⨅ x : S, (x.2.val.length : ℕ∞) := by
    simp only [mixedEgirth_def, iInf_sigma', iInf_subtype', S]
  rw [heg] at h ⊢
  have : Nonempty S := ENat.iInf_natCast_ne_top.mp h
  obtain ⟨⟨v, c, hc⟩, hlen⟩ := ENat.exists_eq_iInf (fun x : S ↦ (x.2.val.length : ℕ∞))
  exact ⟨v, c, hc, hlen⟩

/-- For `n : ℕ`, `X.mixedEgirth ≤ n` holds if and only if `X` contains a mixed cycle of length at
most `n`. -/
theorem mixedEgirth_le_iff_exists_isMixedCycle {X : MixedGraph V} {n : ℕ} :
    X.mixedEgirth ≤ n ↔
      ∃ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v), X.IsMixedCycle c ∧ c.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨v, c, hc, hlen⟩ ↦
    hc.mixedEgirth_le_length.trans (Nat.cast_le.mpr hlen)⟩
  have hne : X.mixedEgirth ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨v, c, hc, hlen⟩ := exists_isMixedCycle_length_eq_mixedEgirth_of_ne_top hne
  exact ⟨v, c, hc, Nat.cast_le.mp (hlen.trans_le h)⟩

/-- For `n : ℕ`, `n < X.mixedEgirth` holds if and only if every mixed cycle in `X` has length
strictly greater than `n`. -/
theorem lt_mixedEgirth_iff {X : MixedGraph V} {n : ℕ} :
    (n : ℕ∞) < X.mixedEgirth ↔
      ∀ (v : V) (c : ArrowWalk X.toDigraph.AdjHom v v), X.IsMixedCycle c → n < c.length := by
  rw [← not_le, mixedEgirth_le_iff_exists_isMixedCycle]
  push Not
  rfl

/-- If `X` is not mixed-acyclic, then `3 ≤ X.mixedGirth`. -/
theorem three_le_mixedGirth {X : MixedGraph V} (h : ¬ X.IsMixedAcyclic) : 3 ≤ X.mixedGirth :=
  ENat.toNat_le_toNat X.three_le_mixedEgirth (mixedEgirth_ne_top_iff.mpr h)

/-- A mixed graph has `X.mixedGirth = 0` if and only if it is mixed-acyclic. -/
theorem mixedGirth_eq_zero_iff_isMixedAcyclic {X : MixedGraph V} :
    X.mixedGirth = 0 ↔ X.IsMixedAcyclic := by
  refine ⟨fun h ↦ not_not.mp fun hna ↦ by have := three_le_mixedGirth hna; omega, fun h ↦ ?_⟩
  simp [mixedGirth_def, mixedEgirth_eq_top_iff_isMixedAcyclic.mpr h]

/-- Cast of `X.mixedGirth` is always at most `X.mixedEgirth`. -/
theorem natCast_mixedGirth_le_mixedEgirth (X : MixedGraph V) :
    (X.mixedGirth : ℕ∞) ≤ X.mixedEgirth :=
  ENat.natCast_toNat_le_self _

/-- Whenever `X.mixedEgirth ≠ ⊤`, `(X.mixedGirth : ℕ∞) = X.mixedEgirth`. -/
theorem cast_mixedGirth_eq_mixedEgirth_of_ne_top {X : MixedGraph V} (h : X.mixedEgirth ≠ ⊤) :
    (X.mixedGirth : ℕ∞) = X.mixedEgirth :=
  ENat.natCast_toNat h

/-- The empty mixed graph `⊥` is mixed-acyclic. -/
theorem isMixedAcyclic_bot : (⊥ : MixedGraph V).IsMixedAcyclic := by
  intro v c hc
  have hpos := hc.pos_length
  cases c with
  | nil => simp [ArrowWalk.length] at hpos
  | @cons x _ _ e => exact (bot_arc x v).mp ((e.down).resolve_left (by simp))

/-- The empty mixed graph `⊥` has extended mixed girth `⊤`. -/
@[simp] theorem mixedEgirth_bot : (⊥ : MixedGraph V).mixedEgirth = ⊤ :=
  mixedEgirth_eq_top_iff_isMixedAcyclic.mpr isMixedAcyclic_bot

/-- The empty mixed graph `⊥` has natural-number mixed girth `0`. -/
@[simp] theorem mixedGirth_bot : (⊥ : MixedGraph V).mixedGirth = 0 := by
  simp [mixedGirth_def]

/-- Arc reversal preserves the extended mixed girth of a mixed graph. -/
theorem mixedEgirth_reverse (X : MixedGraph V) : X.reverse.mixedEgirth = X.mixedEgirth := by
  refine le_antisymm ?_ ?_
  · rw [le_mixedEgirth_iff]
    intro v c hc
    obtain ⟨v', c', hc', hlen⟩ :=
      (exists_isMixedCycle_reverse_iff (X := X)).mpr ⟨v, c, hc, rfl⟩
    rw [← hlen]
    exact hc'.mixedEgirth_le_length
  · rw [le_mixedEgirth_iff]
    intro v c hc
    obtain ⟨v', c', hc', hlen⟩ :=
      (exists_isMixedCycle_reverse_iff (X := X)).mp ⟨v, c, hc, rfl⟩
    rw [← hlen]
    exact hc'.mixedEgirth_le_length

/-- Arc reversal preserves the natural-number mixed girth of a mixed graph. -/
theorem mixedGirth_reverse (X : MixedGraph V) : X.reverse.mixedGirth = X.mixedGirth := by
  simp [mixedGirth_def, mixedEgirth_reverse]

/-- Mixed-graph isomorphisms preserve the extended mixed girth. -/
theorem Iso.mixedEgirth_eq {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) :
    Y.mixedEgirth = X.mixedEgirth := by
  refine le_antisymm ?_ ?_
  · rw [le_mixedEgirth_iff]
    intro v c hc
    have hc' : Y.IsMixedCycle (φ.mapMixedWalk c) := (φ.isMixedCycle_map_iff c).mpr hc
    rw [← φ.length_mapMixedWalk c]
    exact hc'.mixedEgirth_le_length
  · rw [le_mixedEgirth_iff]
    intro w c hc
    have hc' : X.IsMixedCycle (φ.symm.mapMixedWalk c) := (φ.symm.isMixedCycle_map_iff c).mpr hc
    rw [← φ.symm.length_mapMixedWalk c]
    exact hc'.mixedEgirth_le_length

/-- Mixed-graph isomorphisms preserve the natural-number mixed girth. -/
theorem Iso.mixedGirth_eq {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) :
    Y.mixedGirth = X.mixedGirth := by
  simp [mixedGirth_def, φ.mixedEgirth_eq]

/-- Adding digons or oriented arcs cannot increase the extended mixed girth. -/
theorem mixedEgirth_anti {X Y : MixedGraph V} (hdig : X.digon ≤ Y.digon)
    (harc : ∀ ⦃u v : V⦄, X.arc u v → Y.arc u v) : Y.mixedEgirth ≤ X.mixedEgirth := by
  rw [le_mixedEgirth_iff]
  intro v c hc
  let φ : X.toDigraph.Hom Y.toDigraph :=
    ⟨id, fun {a b} hab ↦ by
      rw [toDigraph_adj] at hab ⊢
      exact hab.elim (fun hd ↦ .inl (hdig hd)) (fun ha ↦ .inr (harc ha))⟩
  have hc' : Y.IsMixedCycle (Digraph.Hom.mapArrowWalk φ c) := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
    refine ⟨⟨by simpa using hc.pos_length, ?_⟩, by simpa using hc.three_le_length⟩
    rw [Digraph.Hom.vertices_mapArrowWalk, ← List.map_tail]
    simpa [φ] using ((ArrowWalk.isCycle_def c).mp hc.1).2
  simpa using hc'.mixedEgirth_le_length

/-- The extended girth of `X.underlyingGraph` is at most `X.mixedEgirth`. -/
theorem underlyingGraph_egirth_le_mixedEgirth (X : MixedGraph V) :
    X.underlyingGraph.egirth ≤ X.mixedEgirth := by
  rw [le_mixedEgirth_iff]
  intro v c hc
  rw [← length_mixedWalkToUnderlyingWalk c]
  exact hc.isCycle_toUnderlyingWalk.egirth_le_length

/-- The extended mixed girth `X.mixedEgirth` is at most the extended girth of `X.digon`. -/
theorem mixedEgirth_le_digon_egirth (X : MixedGraph V) :
    X.mixedEgirth ≤ X.digon.egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  rw [← length_digonWalkToMixedWalk w]
  exact (isMixedCycle_digonWalkToMixedWalk hw).mixedEgirth_le_length

/-- Embedding a simple graph `G` as a digon-only mixed graph preserves its extended girth. -/
theorem mixedEgirth_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).mixedEgirth = G.egirth := by
  refine le_antisymm ?_ ?_
  · simpa using (ofSimpleGraph G).mixedEgirth_le_digon_egirth
  · simpa using (ofSimpleGraph G).underlyingGraph_egirth_le_mixedEgirth

/-- Embedding a simple graph `G` preserves its natural-number girth. -/
theorem mixedGirth_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).mixedGirth = G.girth := by
  simp [mixedGirth_def, SimpleGraph.girth, mixedEgirth_ofSimpleGraph]

/-- Embedding an oriented digraph `D` preserves its extended girth (`D.egirth`). -/
theorem mixedEgirth_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).mixedEgirth = D.egirth := by
  let φ : (ofOrientedDigraph D hD).toDigraph.Hom D :=
    ⟨id, fun {a b} hab ↦ by simpa using hab⟩
  let ψ : D.Hom (ofOrientedDigraph D hD).toDigraph :=
    ⟨id, fun {a b} hab ↦ by simpa using hab⟩
  have hno2 : ∀ (v : V) (c : ArrowWalk D.AdjHom v v), c.IsCycle → 3 ≤ c.length := by
    intro v c hc
    have h2 := hD.isLoopless.two_le_length_of_isCycle hc
    by_contra hlt
    have hlen : c.length = 2 := by omega
    obtain ⟨u, e₁, e₂, _⟩ := arrowWalk_length_two_arrows c hlen
    exact hD e₁.down e₂.down
  refine le_antisymm ?_ ?_
  · rw [Digraph.le_egirth_iff]
    intro v c hc
    have hc' : (ofOrientedDigraph D hD).IsMixedCycle (Digraph.Hom.mapArrowWalk ψ c) := by
      rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
      refine ⟨⟨by simpa using ((ArrowWalk.isCycle_def c).mp hc).1, ?_⟩,
        by simpa using hno2 v c hc⟩
      rw [Digraph.Hom.vertices_mapArrowWalk, ← List.map_tail]
      simpa [ψ] using ((ArrowWalk.isCycle_def c).mp hc).2
    simpa using hc'.mixedEgirth_le_length
  · rw [le_mixedEgirth_iff]
    intro v c hc
    have hc' : (Digraph.Hom.mapArrowWalk φ c).IsCycle := by
      rw [ArrowWalk.isCycle_def]
      refine ⟨by simpa using hc.pos_length, ?_⟩
      rw [Digraph.Hom.vertices_mapArrowWalk, ← List.map_tail]
      simpa [φ] using ((ArrowWalk.isCycle_def c).mp hc.1).2
    simpa using Digraph.egirth_le_length_of_isCycle hc'

/-- Embedding an oriented digraph `D` preserves its natural-number girth. -/
theorem mixedGirth_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).mixedGirth = D.egirth.toNat := by
  simp [mixedGirth_def, mixedEgirth_ofOrientedDigraph]

end MixedGirth

/-! ### 3. Concrete Finite Witnesses -/

section Witnesses

/-- `MixedGraph.directedTriangle` on `Fin 3` has extended mixed girth `3` and mixed girth `3`. -/
theorem mixedEgirth_directedTriangle : directedTriangle.mixedEgirth = 3 := by
  refine le_antisymm ?_ directedTriangle.three_le_mixedEgirth
  let c : ArrowWalk directedTriangle.toDigraph.AdjHom (0 : Fin 3) 0 :=
    (((ArrowWalk.nil 0).cons ⟨.inr (by decide : directedTriangle.arc 0 1)⟩).cons
      ⟨.inr (by decide : directedTriangle.arc 1 2)⟩).cons
      ⟨.inr (by decide : directedTriangle.arc 2 0)⟩
  have hc : directedTriangle.IsMixedCycle c := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
    refine ⟨⟨by simp [c, ArrowWalk.length], ?_⟩, by simp [c, ArrowWalk.length]⟩
    change ([1, 2, 0] : List (Fin 3)).Nodup
    decide
  exact hc.mixedEgirth_le_length

/-- `MixedGraph.directedTriangle` has natural-number mixed girth `3`. -/
theorem mixedGirth_directedTriangle : directedTriangle.mixedGirth = 3 := by
  simp [mixedGirth_def, mixedEgirth_directedTriangle]

/-- `MixedGraph.mixedTriangle` on `Fin 3` has extended mixed girth `3` and mixed girth `3`. -/
theorem mixedEgirth_mixedTriangle : mixedTriangle.mixedEgirth = 3 := by
  refine le_antisymm ?_ mixedTriangle.three_le_mixedEgirth
  let c : ArrowWalk mixedTriangle.toDigraph.AdjHom (0 : Fin 3) 0 :=
    (((ArrowWalk.nil 0).cons ⟨.inl (by decide : mixedTriangle.digon.Adj 0 1)⟩).cons
      ⟨.inr (by decide : mixedTriangle.arc 1 2)⟩).cons
      ⟨.inr (by decide : mixedTriangle.arc 2 0)⟩
  have hc : mixedTriangle.IsMixedCycle c := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
    refine ⟨⟨by simp [c, ArrowWalk.length], ?_⟩, by simp [c, ArrowWalk.length]⟩
    change ([1, 2, 0] : List (Fin 3)).Nodup
    decide
  exact hc.mixedEgirth_le_length

/-- `MixedGraph.mixedTriangle` has natural-number mixed girth `3`. -/
theorem mixedGirth_mixedTriangle : mixedTriangle.mixedGirth = 3 := by
  simp [mixedGirth_def, mixedEgirth_mixedTriangle]

/-- Sharpness witness on `Fin 2`: a single-arc mixed graph is mixed-acyclic, with extended mixed
girth `⊤` and natural-number mixed girth `0`. -/
theorem isMixedAcyclic_singleArcPair :
    let X : MixedGraph (Fin 2) :=
      ⟨⊥, fun u v ↦ u = 0 ∧ v = 1, by decide, fun _ _ h ↦ h.elim⟩
    X.IsMixedAcyclic ∧ X.mixedEgirth = ⊤ ∧ X.mixedGirth = 0 := by
  intro X
  have hacyc : X.IsMixedAcyclic := by
    intro v c hc
    have h3 := hc.three_le_length
    have htail_len : c.vertices.tail.length = c.length := by
      have hcl : c.vertices.length = c.length + 1 :=
        @Quiver.Path.vertices_length (Fin 2) ⟨X.toDigraph.AdjHom⟩ v v c
      rw [List.length_tail, hcl]; omega
    have hnodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc.1).2
    have hcard := hnodup.length_le_card
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨hacyc, mixedEgirth_eq_top_iff_isMixedAcyclic.mpr hacyc,
    mixedGirth_eq_zero_iff_isMixedAcyclic.mpr hacyc⟩

end Witnesses

end MixedGraph
