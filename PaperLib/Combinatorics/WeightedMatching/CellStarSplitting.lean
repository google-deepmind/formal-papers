/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedMatching.Basic

/-!
# Simultaneous Cell-Star Vertex Splitting for Perfect Matchings

This module formalizes the simultaneous cell-star vertex splitting reduction for edge
clique-partitions of finite simple graphs:

* `WeightedGraph.splitCellGraph`: given a finite simple graph `G` on `V` and a family `cells` of
  subsets of `V`, the unweighted simple graph on
  `{p : cells × V // p.2 ∈ p.1.1} ⊕ {p : cells × V // p.2 ∈ p.1.1} ⊕ V` in which each cell `T`
  induces a clique on its incidence copies `(T, v)`, each `(T, v)` is joined to its subdivision
  vertex `s_{T, v}`, and each `s_{T, v}` is joined to the center vertex `g_v`.
* `WeightedGraph.perfectMatchingCount_splitCellGraph`: when every `T ∈ cells` is a clique in `G`
  and every edge of `G` belongs to a unique `T ∈ cells`,
  `(splitCellGraph G cells).perfectMatchingCount = G.perfectMatchingCount`.
* `WeightedGraph.perfectMatchingCount_splitCellGraph_top_fin_four`: concrete evaluation witness on
  `K₄` partitioned into its `6` edges (`perfectMatchingCount = 3`).

## References

* M. Ciucu, *Enumeration of perfect matchings in graphs with reflective symmetry*,
  J. Combin. Theory Ser. A 77 (1997), 67–97.
* J. Propp, *Generalized domino-shuffling*, Theoret. Comput. Sci. 303 (2003), 267–301.
* Aidan Dunkelberg, *One and Seven-Eighths Divisibility Problems of Propp*, arXiv:2609.38493
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace WeightedGraph

section CellStarSplitting

/-- Adjacency relation for `splitCellGraph G cells`. -/
@[reducible]
def splitCellAdj {V : Type*} (cells : Finset (Finset V)) :
    ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) →
    ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) → Prop
  | .inl p, .inl q => p.val.1 = q.val.1 ∧ p.val.2 ≠ q.val.2
  | .inl p, .inr (.inl q) => p = q
  | .inr (.inl q), .inl p => q = p
  | .inr (.inl p), .inr (.inr v) => p.val.2 = v
  | .inr (.inr v), .inr (.inl p) => v = p.val.2
  | _, _ => False

/-- The split unweighted simple graph `splitCellGraph G cells` on
`{p : cells × V // p.2 ∈ p.1.1} ⊕ {p : cells × V // p.2 ∈ p.1.1} ⊕ V`:
cell vertices `(c, v)` form cliques inside each cell `c`, each `(c, v)` is adjacent to its
subdivision vertex `s_{c, v}`, and each `s_{c, v}` is adjacent to the center vertex `g_v`. -/
def splitCellGraph {V : Type*} (_G : SimpleGraph V) (cells : Finset (Finset V)) :
    SimpleGraph ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) where
  Adj := splitCellAdj cells
  symm := ⟨fun x y h ↦ by
    rcases x with p | (p | u) <;> rcases y with q | (q | v) <;>
      simp_all [splitCellAdj, eq_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with p | (p | u) <;> simp_all [splitCellAdj]⟩

@[simp]
theorem splitCellGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V))
    (p q : {p : cells × V // p.2 ∈ p.1.val}) :
    (splitCellGraph G cells).Adj (.inl p) (.inl q) ↔ p.val.1 = q.val.1 ∧ p.val.2 ≠ q.val.2 :=
        Iff.rfl

@[simp]
theorem splitCellGraph_adj_inl_sub {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V))
    (p q : {p : cells × V // p.2 ∈ p.1.val}) :
    (splitCellGraph G cells).Adj (.inl p) (.inr (.inl q)) ↔ p = q := Iff.rfl

@[simp]
theorem splitCellGraph_adj_sub_inl {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V))
    (q p : {p : cells × V // p.2 ∈ p.1.val}) :
    (splitCellGraph G cells).Adj (.inr (.inl q)) (.inl p) ↔ q = p := Iff.rfl

@[simp]
theorem splitCellGraph_adj_sub_center {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V))
    (p : {p : cells × V // p.2 ∈ p.1.val}) (v : V) :
    (splitCellGraph G cells).Adj (.inr (.inl p)) (.inr (.inr v)) ↔ p.val.2 = v := Iff.rfl

@[simp]
theorem splitCellGraph_adj_center_sub {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V))
    (v : V) (p : {p : cells × V // p.2 ∈ p.1.val}) :
    (splitCellGraph G cells).Adj (.inr (.inr v)) (.inr (.inl p)) ↔ v = p.val.2 := Iff.rfl

@[simp]
theorem not_splitCellGraph_adj_inl_center {V : Type*} (G : SimpleGraph V)
    (cells : Finset (Finset V)) (p : {p : cells × V // p.2 ∈ p.1.val}) (v : V) :
    ¬ (splitCellGraph G cells).Adj (.inl p) (.inr (.inr v)) := id

@[simp]
theorem not_splitCellGraph_adj_center_inl {V : Type*} (G : SimpleGraph V)
    (cells : Finset (Finset V)) (v : V) (p : {p : cells × V // p.2 ∈ p.1.val}) :
    ¬ (splitCellGraph G cells).Adj (.inr (.inr v)) (.inl p) := id

@[simp]
theorem not_splitCellGraph_adj_sub_sub {V : Type*} (G : SimpleGraph V)
    (cells : Finset (Finset V)) (p q : {p : cells × V // p.2 ∈ p.1.val}) :
    ¬ (splitCellGraph G cells).Adj (.inr (.inl p)) (.inr (.inl q)) := id

@[simp]
theorem not_splitCellGraph_adj_center_center {V : Type*} (G : SimpleGraph V)
    (cells : Finset (Finset V)) (u v : V) :
    ¬ (splitCellGraph G cells).Adj (.inr (.inr u)) (.inr (.inr v)) := id

private noncomputable def splitCellPhi {V : Type*} {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    (v : V) : {p : cells × V // p.2 ∈ p.1.val} :=
  ⟨(⟨(huniq v (μ.val v) (hμ v)).choose, (huniq v (μ.val v) (hμ v)).choose_spec.1.1⟩, v),
    (huniq v (μ.val v) (hμ v)).choose_spec.1.2.1⟩

private lemma splitCellPhi_snd {V : Type*} {G : SimpleGraph V} {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) (v : V) :
    (splitCellPhi huniq μ hμ v).val.2 = v := rfl

private lemma splitCellPhi_cell_symm {V : Type*} {G : SimpleGraph V} {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) (v : V) :
    (splitCellPhi huniq μ hμ (μ.val v)).val.1 = (splitCellPhi huniq μ hμ v).val.1 := by
  have hmv_spec := (huniq (μ.val v) (μ.val (μ.val v)) (hμ (μ.val v))).choose_spec.1
  have hv_mem : v ∈ (huniq (μ.val v) (μ.val (μ.val v)) (hμ (μ.val v))).choose :=
    Eq.subst (motive := fun z ↦ z ∈ (huniq (μ.val v) (μ.val (μ.val v)) (hμ (μ.val v))).choose)
      (μ.apply_apply v) hmv_spec.2.2
  have h1 := (huniq v (μ.val v) (hμ v)).choose_spec.2
    (huniq (μ.val v) (μ.val (μ.val v)) (hμ (μ.val v))).choose
    ⟨hmv_spec.1, hv_mem, hmv_spec.2.1⟩
  exact Subtype.ext h1

private noncomputable def splitCellForwardFun {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) :
    ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) →
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)
  | .inr (.inr v) => .inr (.inl (splitCellPhi huniq μ hμ v))
  | .inr (.inl p) =>
      if p = splitCellPhi huniq μ hμ p.val.2 then .inr (.inr p.val.2) else .inl p
  | .inl p =>
      if p = splitCellPhi huniq μ hμ p.val.2 then
        .inl (splitCellPhi huniq μ hμ (μ.val p.val.2))
      else .inr (.inl p)

private lemma splitCellForwardFun_center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) (v : V) :
    splitCellForwardFun huniq μ hμ (.inr (.inr v)) =
      .inr (.inl (splitCellPhi huniq μ hμ v)) := rfl

private lemma splitCellForwardFun_sub_of_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    {p : {p : cells × V // p.2 ∈ p.1.val}} (hp : p = splitCellPhi huniq μ hμ p.val.2) :
    splitCellForwardFun huniq μ hμ (.inr (.inl p)) = .inr (.inr p.val.2) := by
  dsimp [splitCellForwardFun]
  split_ifs
  rfl

private lemma splitCellForwardFun_sub_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    {p : {p : cells × V // p.2 ∈ p.1.val}} (hp : p ≠ splitCellPhi huniq μ hμ p.val.2) :
    splitCellForwardFun huniq μ hμ (.inr (.inl p)) = .inl p := by
  dsimp [splitCellForwardFun]
  split_ifs with h
  · exact False.elim (hp h)
  · rfl

private lemma splitCellForwardFun_inl_of_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    {p : {p : cells × V // p.2 ∈ p.1.val}} (hp : p = splitCellPhi huniq μ hμ p.val.2) :
    splitCellForwardFun huniq μ hμ (.inl p) =
      .inl (splitCellPhi huniq μ hμ (μ.val p.val.2)) := by
  dsimp [splitCellForwardFun]
  split_ifs
  rfl

private lemma splitCellForwardFun_inl_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    {p : {p : cells × V // p.2 ∈ p.1.val}} (hp : p ≠ splitCellPhi huniq μ hμ p.val.2) :
    splitCellForwardFun huniq μ hμ (.inl p) = .inr (.inl p) := by
  dsimp [splitCellForwardFun]
  split_ifs with h
  · exact False.elim (hp h)
  · rfl

private lemma splitCell_center_partner {V : Type*} {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)}
    (hμ' : ∀ x, (splitCellGraph G cells).Adj x (μ'.val x)) (v : V) :
    ∃ p : {p : cells × V // p.2 ∈ p.1.val},
      μ'.val (.inr (.inr v)) = .inr (.inl p) ∧ p.val.2 = v := by
  have hadj := hμ' (.inr (.inr v))
  rcases hx : μ'.val (.inr (.inr v)) with p | (p | v')
  · simp [hx] at hadj
  · exact ⟨p, rfl, Eq.symm (by simpa [hx] using hadj)⟩
  · simp [hx] at hadj

private lemma splitCell_sub_ne {V : Type*} {G : SimpleGraph V} {cells : Finset (Finset V)}
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)}
    (hμ' : ∀ x, (splitCellGraph G cells).Adj x (μ'.val x))
    (φ : V → {p : cells × V // p.2 ∈ p.1.val})
    (hφ : ∀ v, μ'.val (.inr (.inr v)) = .inr (.inl (φ v)))
    (p : {p : cells × V // p.2 ∈ p.1.val}) (hp : p ≠ φ p.val.2) :
    μ'.val (.inr (.inl p)) = .inl p := by
  have hadj := hμ' (.inr (.inl p))
  rcases hx : μ'.val (.inr (.inl p)) with q | (q | v)
  · have hpq : p = q := by simpa [hx] using hadj
    exact hpq ▸ rfl
  · simp [hx] at hadj
  · have hpv : p.val.2 = v := by simpa [hx] using hadj
    subst hpv
    have hback := (μ'.apply_eq_of_apply_eq hx).symm.trans (hφ p.val.2)
    exact False.elim (hp (Sum.inl.inj (Sum.inr.inj hback)))

private lemma splitCell_cell_partner {V : Type*} {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)}
    (hμ' : ∀ x, (splitCellGraph G cells).Adj x (μ'.val x))
    (φ : V → {p : cells × V // p.2 ∈ p.1.val})
    (hφ : ∀ v, μ'.val (.inr (.inr v)) = .inr (.inl (φ v)))
    (hφ2 : ∀ v, (φ v).val.2 = v) (v : V) :
    ∃ w : V, μ'.val (.inl (φ v)) = .inl (φ w) ∧ (φ v).val.1 = (φ w).val.1 ∧ w ≠ v := by
  have hadj := hμ' (.inl (φ v))
  rcases hx : μ'.val (.inl (φ v)) with q | (q | v')
  · have hq1 : (φ v).val.1 = q.val.1 ∧ (φ v).val.2 ≠ q.val.2 := by simpa [hx] using hadj
    have hqφ : q = φ q.val.2 := by
      by_contra hnot
      have hsub := splitCell_sub_ne hμ' φ hφ q hnot
      have hback := (μ'.apply_eq_of_apply_eq hx).symm.trans
        (μ'.apply_eq_of_apply_eq (x := .inr (.inl q)) hsub)
      exact Sum.inl_ne_inr hback
    refine ⟨q.val.2, ?_, ?_, ?_⟩
    · exact congrArg Sum.inl hqφ
    · exact hq1.1.trans (congrArg (fun x : {p : cells × V // p.2 ∈ p.1.val} ↦ x.val.1) hqφ)
    · rw [hφ2 v] at hq1
      exact hq1.2.symm
  · have hqp : φ v = q := by simpa [hx] using hadj
    subst hqp
    have hback := (μ'.apply_eq_of_apply_eq hx).symm.trans (μ'.apply_eq_of_apply_eq (hφ v))
    exact False.elim (Sum.inl_ne_inr hback)
  · simp [hx] at hadj

private noncomputable def splitCellBackward {V : Type*}
    {G : SimpleGraph V} {cells : Finset (Finset V)}
    (hcells : ∀ T ∈ cells, (T : Set V).Pairwise G.Adj)
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)}
    (hμ' : ∀ x, (splitCellGraph G cells).Adj x (μ'.val x)) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} :=
  let φ : V → {p : cells × V // p.2 ∈ p.1.val} := fun v ↦ (splitCell_center_partner hμ' v).choose
  have hφ_eq : ∀ v, μ'.val (.inr (.inr v)) = .inr (.inl (φ v)) :=
    fun v ↦ (splitCell_center_partner hμ' v).choose_spec.1
  have hφ2 : ∀ v, (φ v).val.2 = v :=
    fun v ↦ (splitCell_center_partner hμ' v).choose_spec.2
  let f : V → V := fun v ↦ (splitCell_cell_partner hμ' φ hφ_eq hφ2 v).choose
  have hf_eq : ∀ v, μ'.val (.inl (φ v)) = .inl (φ (f v)) :=
    fun v ↦ (splitCell_cell_partner hμ' φ hφ_eq hφ2 v).choose_spec.1
  have hf_cell : ∀ v, (φ v).val.1 = (φ (f v)).val.1 :=
    fun v ↦ (splitCell_cell_partner hμ' φ hφ_eq hφ2 v).choose_spec.2.1
  have hf_ne : ∀ v, f v ≠ v :=
    fun v ↦ (splitCell_cell_partner hμ' φ hφ_eq hφ2 v).choose_spec.2.2
  have hf_inv : Function.Involutive f := fun v ↦ by
    have hback := μ'.apply_eq_of_apply_eq (hf_eq v)
    have heq := Sum.inl.inj (hback.symm.trans (hf_eq (f v)))
    have h2 := congrArg (fun p : {p : cells × V // p.2 ∈ p.1.val} ↦ p.val.2) heq
    rw [hφ2, hφ2] at h2
    exact h2.symm
  ⟨TauCeti.PerfectMatching.ofInvolutive hf_inv hf_ne, fun v ↦ by
    rw [TauCeti.PerfectMatching.ofInvolutive_apply]
    have hv_mem : v ∈ (φ v).val.1.val := by
      have hm := (φ v).property
      rwa [hφ2 v] at hm
    have hfv_mem : f v ∈ (φ v).val.1.val := by
      have hm := (φ (f v)).property
      rwa [← hf_cell v, hφ2 (f v)] at hm
    exact hcells (φ v).val.1.val (φ v).val.1.property hv_mem hfv_mem (hf_ne v).symm⟩

private lemma splitCellBackward_val {V : Type*}
    {G : SimpleGraph V} {cells : Finset (Finset V)}
    (hcells : ∀ T ∈ cells, (T : Set V).Pairwise G.Adj)
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V)}
    (hμ' : ∀ x, (splitCellGraph G cells).Adj x (μ'.val x)) (v : V) :
    (splitCellBackward hcells hμ').val.val v =
      (splitCell_cell_partner hμ'
        (fun u ↦ (splitCell_center_partner hμ' u).choose)
        (fun u ↦ (splitCell_center_partner hμ' u).choose_spec.1)
        (fun u ↦ (splitCell_center_partner hμ' u).choose_spec.2) v).choose :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ v

private lemma splitCellForwardFun_involutive {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) :
    Function.Involutive (splitCellForwardFun huniq μ hμ) := by
  intro x
  rcases x with p | (p | v)
  · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
    · have hp2 : splitCellPhi huniq μ hμ (μ.val p.val.2) =
          splitCellPhi huniq μ hμ (splitCellPhi huniq μ hμ (μ.val p.val.2)).val.2 := rfl
      rw [splitCellForwardFun_inl_of_eq huniq μ hμ hp,
        splitCellForwardFun_inl_of_eq huniq μ hμ hp2, splitCellPhi_snd, μ.apply_apply]
      exact congrArg Sum.inl hp.symm
    · rw [splitCellForwardFun_inl_of_ne huniq μ hμ hp,
        splitCellForwardFun_sub_of_ne huniq μ hμ hp]
  · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
    · rw [splitCellForwardFun_sub_of_eq huniq μ hμ hp, splitCellForwardFun_center]
      exact congrArg (Sum.inr ∘ Sum.inl) hp.symm
    · rw [splitCellForwardFun_sub_of_ne huniq μ hμ hp,
        splitCellForwardFun_inl_of_ne huniq μ hμ hp]
  · have hp3 : splitCellPhi huniq μ hμ v =
        splitCellPhi huniq μ hμ (splitCellPhi huniq μ hμ v).val.2 := rfl
    rw [splitCellForwardFun_center, splitCellForwardFun_sub_of_eq huniq μ hμ hp3,
      splitCellPhi_snd]

private lemma splitCellForwardFun_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    (x : {p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) :
    splitCellForwardFun huniq μ hμ x ≠ x := by
  rcases x with p | (p | v)
  · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
    · rw [splitCellForwardFun_inl_of_eq huniq μ hμ hp]
      intro heq
      exact μ.apply_ne p.val.2
        (congrArg (fun q : {p : cells × V // p.2 ∈ p.1.val} ↦ q.val.2) (Sum.inl.inj heq))
    · rw [splitCellForwardFun_inl_of_ne huniq μ hμ hp]
      exact Sum.inr_ne_inl
  · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
    · rw [splitCellForwardFun_sub_of_eq huniq μ hμ hp]
      exact fun heq ↦ Sum.inr_ne_inl (Sum.inr.inj heq)
    · rw [splitCellForwardFun_sub_of_ne huniq μ hμ hp]
      exact Sum.inl_ne_inr
  · rw [splitCellForwardFun_center]
    exact fun heq ↦ Sum.inl_ne_inr (Sum.inr.inj heq)

private noncomputable def splitCellForward {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v)) :
    {μ' : TauCeti.PerfectMatching
      ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) //
      ∀ x, (splitCellGraph G cells).Adj x (μ'.val x)} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (splitCellForwardFun_involutive huniq μ hμ)
    (splitCellForwardFun_ne huniq μ hμ), fun x ↦ by
    rw [TauCeti.PerfectMatching.ofInvolutive_apply]
    rcases x with p | (p | v)
    · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
      · rw [splitCellForwardFun_inl_of_eq huniq μ hμ hp, splitCellGraph_adj_inl_inl,
          splitCellPhi_snd]
        exact ⟨(congrArg (fun q : {p : cells × V // p.2 ∈ p.1.val} ↦ q.val.1) hp).trans
          (splitCellPhi_cell_symm huniq μ hμ p.val.2).symm, (μ.apply_ne p.val.2).symm⟩
      · rw [splitCellForwardFun_inl_of_ne huniq μ hμ hp, splitCellGraph_adj_inl_sub]
    · by_cases hp : p = splitCellPhi huniq μ hμ p.val.2
      · rw [splitCellForwardFun_sub_of_eq huniq μ hμ hp, splitCellGraph_adj_sub_center]
      · rw [splitCellForwardFun_sub_of_ne huniq μ hμ hp, splitCellGraph_adj_sub_inl]
    · rw [splitCellForwardFun_center, splitCellGraph_adj_center_sub, splitCellPhi_snd]⟩

private lemma splitCellForward_val {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {cells : Finset (Finset V)}
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)
    (μ : TauCeti.PerfectMatching V) (hμ : ∀ v, G.Adj v (μ.val v))
    (x : {p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) :
    (splitCellForward huniq μ hμ).val.val x = splitCellForwardFun huniq μ hμ x :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private noncomputable def splitCellPerfectMatchingEquiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (cells : Finset (Finset V))
    (hcells : ∀ T ∈ cells, (T : Set V).Pairwise G.Adj)
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} ≃
      {μ' : TauCeti.PerfectMatching
        ({p : cells × V // p.2 ∈ p.1.val} ⊕ {p : cells × V // p.2 ∈ p.1.val} ⊕ V) //
        ∀ x, (splitCellGraph G cells).Adj x (μ'.val x)} where
  toFun := fun ⟨μ, hμ⟩ ↦ splitCellForward huniq μ hμ
  invFun := fun ⟨_, hμ'⟩ ↦ splitCellBackward hcells hμ'
  left_inv := fun ⟨μ, hμ⟩ ↦ by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
    set res := splitCellForward huniq μ hμ
    let φ0 : V → {p : cells × V // p.2 ∈ p.1.val} :=
      fun x ↦ (splitCell_center_partner res.property x).choose
    have hφ0_eq : ∀ x : V, res.val.val (.inr (.inr x)) = .inr (.inl (φ0 x)) :=
      fun x ↦ (splitCell_center_partner res.property x).choose_spec.1
    have hφ0_snd : ∀ x : V, (φ0 x).val.2 = x :=
      fun x ↦ (splitCell_center_partner res.property x).choose_spec.2
    have hcenter_eq : ∀ x : V, φ0 x = splitCellPhi huniq μ hμ x := by
      intro x
      have hres : res.val.val (.inr (.inr x)) = .inr (.inl (splitCellPhi huniq μ hμ x)) :=
        (splitCellForward_val huniq μ hμ (.inr (.inr x))).trans
          (splitCellForwardFun_center huniq μ hμ x)
      exact Sum.inl.inj (Sum.inr.inj ((hφ0_eq x).symm.trans hres))
    set w := (splitCell_cell_partner res.property φ0 hφ0_eq hφ0_snd v).choose
    have hcell_spec : res.val.val (.inl (φ0 v)) = .inl (φ0 w) :=
      (splitCell_cell_partner res.property φ0 hφ0_eq hφ0_snd v).choose_spec.1
    rw [hcenter_eq v] at hcell_spec
    have hp1 : splitCellPhi huniq μ hμ v =
        splitCellPhi huniq μ hμ (splitCellPhi huniq μ hμ v).val.2 := rfl
    have hres_inl : res.val.val (.inl (splitCellPhi huniq μ hμ v)) =
        .inl (splitCellPhi huniq μ hμ (μ.val v)) :=
      (splitCellForward_val huniq μ hμ (.inl (splitCellPhi huniq μ hμ v))).trans
        (splitCellForwardFun_inl_of_eq huniq μ hμ hp1)
    have hφ_eq : φ0 w = splitCellPhi huniq μ hμ (μ.val v) :=
      Sum.inl.inj (hcell_spec.symm.trans hres_inl)
    have h2 := congrArg (fun p : {p : cells × V // p.2 ∈ p.1.val} ↦ p.val.2) hφ_eq
    rw [hφ0_snd w, splitCellPhi_snd] at h2
    exact (splitCellBackward_val hcells res.property v).trans h2
  right_inv := fun ⟨μ', hμ'⟩ ↦ by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
    let φ' : V → {p : cells × V // p.2 ∈ p.1.val} :=
      fun v ↦ (splitCell_center_partner hμ' v).choose
    have hφ'_eq : ∀ v, μ'.val (.inr (.inr v)) = .inr (.inl (φ' v)) :=
      fun v ↦ (splitCell_center_partner hμ' v).choose_spec.1
    have hφ'2 : ∀ v, (φ' v).val.2 = v :=
      fun v ↦ (splitCell_center_partner hμ' v).choose_spec.2
    let f : V → V := fun v ↦ (splitCell_cell_partner hμ' φ' hφ'_eq hφ'2 v).choose
    have hf_eq : ∀ v, μ'.val (.inl (φ' v)) = .inl (φ' (f v)) :=
      fun v ↦ (splitCell_cell_partner hμ' φ' hφ'_eq hφ'2 v).choose_spec.1
    have hf_cell : ∀ v, (φ' v).val.1 = (φ' (f v)).val.1 :=
      fun v ↦ (splitCell_cell_partner hμ' φ' hφ'_eq hφ'2 v).choose_spec.2.1
    have hμ_adj : ∀ v : V, G.Adj v ((splitCellBackward hcells hμ').val.val v) :=
      (splitCellBackward hcells hμ').property
    have hμ_val : ∀ v : V, (splitCellBackward hcells hμ').val.val v = f v :=
      fun v ↦ splitCellBackward_val hcells hμ' v
    have hφ_eq : ∀ v : V,
        splitCellPhi huniq (splitCellBackward hcells hμ').val hμ_adj v = φ' v := by
      intro v
      have hu_uniq := (huniq v ((splitCellBackward hcells hμ').val.val v) (hμ_adj v)).choose_spec.2
      have hv_mem : v ∈ (φ' v).val.1.val := by
        have hm := (φ' v).property
        rwa [hφ'2 v] at hm
      have hfv_mem : (splitCellBackward hcells hμ').val.val v ∈ (φ' v).val.1.val := by
        have hm := (φ' (f v)).property
        rw [← hf_cell v, hφ'2 (f v), ← hμ_val v] at hm
        exact hm
      have hT : (φ' v).val.1.val =
          (huniq v ((splitCellBackward hcells hμ').val.val v) (hμ_adj v)).choose :=
        hu_uniq (φ' v).val.1.val ⟨(φ' v).val.1.property, hv_mem, hfv_mem⟩
      exact Subtype.ext (Prod.ext (Subtype.ext hT.symm) (hφ'2 v).symm)
    rw [splitCellForward_val]
    rcases x with p | (p | v)
    · by_cases hp : p = splitCellPhi huniq (splitCellBackward hcells hμ').val hμ_adj p.val.2
      · have hp' : p = φ' p.val.2 := hp.trans (hφ_eq p.val.2)
        rw [splitCellForwardFun_inl_of_eq huniq _ hμ_adj hp, hμ_val p.val.2, hφ_eq (f p.val.2),
          ← hf_eq p.val.2, ← hp']
      · have hp' : p ≠ φ' p.val.2 := fun h ↦ hp (h.trans (hφ_eq p.val.2).symm)
        rw [splitCellForwardFun_inl_of_ne huniq _ hμ_adj hp]
        exact (μ'.apply_eq_of_apply_eq (splitCell_sub_ne hμ' φ' hφ'_eq p hp')).symm
    · by_cases hp : p = splitCellPhi huniq (splitCellBackward hcells hμ').val hμ_adj p.val.2
      · have hp' : p = φ' p.val.2 := hp.trans (hφ_eq p.val.2)
        rw [splitCellForwardFun_sub_of_eq huniq _ hμ_adj hp, hp']
        have hback := (μ'.apply_eq_of_apply_eq (hφ'_eq p.val.2)).symm
        rw [hφ'2 p.val.2]
        exact hback
      · have hp' : p ≠ φ' p.val.2 := fun h ↦ hp (h.trans (hφ_eq p.val.2).symm)
        rw [splitCellForwardFun_sub_of_ne huniq _ hμ_adj hp]
        exact (splitCell_sub_ne hμ' φ' hφ'_eq p hp').symm
    · rw [splitCellForwardFun_center, hφ_eq v, ← hφ'_eq v]

private lemma card_graphPerfectMatching_eq_perfectMatchingCount {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (dec : DecidablePred (fun μ : TauCeti.PerfectMatching V ↦ ∀ v, G.Adj v (μ.val v))) :
    @Fintype.card {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}
      (@Subtype.fintype _ _ dec inferInstance) =
      G.perfectMatchingCount := by
  classical
  let : DecidableRel G.Adj := Classical.decRel _
  have h := SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G (R := ℕ)
  rw [EdgeWeight.matchingGenFun_def] at h
  have hprod : ∀ μ : TauCeti.PerfectMatching V,
      (G.toEdgeWeight ℕ).matchingWeight μ = if ∀ v, G.Adj v (μ.val v) then 1 else 0 := by
    intro μ
    rw [EdgeWeight.matchingWeight_def]
    split_ifs with hadj
    · refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
      simp [hadj v]
    · push Not at hadj
      obtain ⟨v, hv⟩ := hadj
      exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hv])
  simp_rw [hprod, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Fintype.card_subtype]
  convert h using 2

/-- **Simultaneous Cell-Star Vertex Splitting Lemma**: if `cells` is a clique-partition of
the edges of `G` (every `T ∈ cells` is a clique in `G` and every edge of `G` lies in a unique
`T ∈ cells`), then `(splitCellGraph G cells).perfectMatchingCount = G.perfectMatchingCount`. -/
theorem perfectMatchingCount_splitCellGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cells : Finset (Finset V))
    (hcells : ∀ T ∈ cells, (T : Set V).Pairwise G.Adj)
    (huniq : ∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T) :
    (splitCellGraph G cells).perfectMatchingCount = G.perfectMatchingCount := by
  classical
  rw [← card_graphPerfectMatching_eq_perfectMatchingCount G (Classical.decPred _),
    ← card_graphPerfectMatching_eq_perfectMatchingCount (splitCellGraph G cells)
      (Classical.decPred _)]
  exact (@Fintype.card_congr _ _
    (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
    (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
    (splitCellPerfectMatchingEquiv G cells hcells huniq)).symm

/-- Concrete witness for `splitCellGraph` on `K₄` partitioned into its `6` edges: the split
graph has `3` perfect matchings, matching `K₄`. -/
theorem perfectMatchingCount_splitCellGraph_top_fin_four :
    (splitCellGraph (⊤ : SimpleGraph (Fin 4))
      ((Finset.univ : Finset (Fin 4)).powersetCard 2)).perfectMatchingCount = 3 := by
  have hcells : ∀ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (T : Set (Fin 4)).Pairwise (⊤ : SimpleGraph (Fin 4)).Adj := by
    intro T _ u _ v _ huv
    exact huv
  have huniq : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      ∃! T, T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 ∧ u ∈ T ∧ v ∈ T := by
    intro u v huv
    refine ⟨{u, v}, ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair huv⟩, by simp, by simp⟩, ?_⟩
    rintro T ⟨hT, hu, hv⟩
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hT
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
      (by rw [hcard, Finset.card_pair huv])).symm
  rw [perfectMatchingCount_splitCellGraph _ _ hcells huniq,
    SimpleGraph.perfectMatchingCount_of_even _ ⟨2, rfl⟩]
  simpa using SimpleGraph.edgeMatchingCount_two_top_fin_four

end CellStarSplitting

end WeightedGraph
