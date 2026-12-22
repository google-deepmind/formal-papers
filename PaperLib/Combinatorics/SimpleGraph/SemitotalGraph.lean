/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Semitotal Point and Line Graphs

This module defines the *semitotal point graph* `SimpleGraph.semitotalPointGraph` ($T_1(G)$) and
the *semitotal line graph* `SimpleGraph.semitotalLineGraph` ($T_2(G)$) of a simple graph `G` on
`V ⊕ G.edgeSet`, introduced by Sampathkumar and Chikkodimath (1973), together with decidability
instances, vertex-degree formulas, and edge-cardinality identities.

## Main declarations

- `SimpleGraph.semitotalPointGraph`: the semitotal point graph $T_1(G)$ on `V ⊕ G.edgeSet`.
- `SimpleGraph.semitotalPointGraph_adj_inl_inl`, `SimpleGraph.semitotalPointGraph_adj_inl_inr`,
  `SimpleGraph.semitotalPointGraph_adj_inr_inl`, `SimpleGraph.semitotalPointGraph_adj_inr_inr`:
  `@[simp]` adjacency characterization lemmas for `semitotalPointGraph G`.
- `SimpleGraph.instDecidableRelSemitotalPointGraphAdj`: decidable adjacency for
  `semitotalPointGraph G`.
- `SimpleGraph.degree_semitotalPointGraph_inl`, `SimpleGraph.degree_semitotalPointGraph_inr`,
  `SimpleGraph.card_edgeFinset_semitotalPointGraph`: vertex degrees and edge count of
  `semitotalPointGraph G`.
- `SimpleGraph.semitotalLineGraph`: the semitotal line graph $T_2(G)$ on `V ⊕ G.edgeSet`.
- `SimpleGraph.semitotalLineGraph_adj_inl_inl`, `SimpleGraph.semitotalLineGraph_adj_inl_inr`,
  `SimpleGraph.semitotalLineGraph_adj_inr_inl`, `SimpleGraph.semitotalLineGraph_adj_inr_inr`:
  `@[simp]` adjacency characterization lemmas for `semitotalLineGraph G`.
- `SimpleGraph.instDecidableRelSemitotalLineGraphAdj`: decidable adjacency for
  `semitotalLineGraph G`.
- `SimpleGraph.degree_semitotalLineGraph_inl`, `SimpleGraph.degree_semitotalLineGraph_inr`,
  `SimpleGraph.IsRegularOfDegree.degree_semitotalLineGraph_inr`,
  `SimpleGraph.card_edgeFinset_semitotalLineGraph`: vertex degrees and edge count of
  `semitotalLineGraph G`.

## References

* Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, A. N. Bhavale, *On the Characteristic
  polynomial of ABS Matrix and ABS-Energy of Some Graphs*, arXiv:2509.02155 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section SemitotalPointGraph

/-- The *semitotal point graph* `semitotalPointGraph G` ($T_1(G)$ of Sampathkumar and
Chikkodimath, 1973) on `V ⊕ G.edgeSet`: two original vertices `.inl u`, `.inl v` are adjacent iff
`G.Adj u v`; a vertex `.inl u` and an edge `.inr e` are adjacent iff `u ∈ (e : Sym2 V)`; and two
edges `.inr _` are never adjacent. -/
def semitotalPointGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V)
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | e₁) (v | e₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr _ => exact h⟩

/-- Original vertices `.inl u` and `.inl v` are adjacent in `semitotalPointGraph G` iff
`G.Adj u v`. -/
@[simp]
theorem semitotalPointGraph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (semitotalPointGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

/-- A vertex `.inl u` and an edge-node `.inr e` are adjacent in `semitotalPointGraph G` iff
`u ∈ (e : Sym2 V)`. -/
@[simp]
theorem semitotalPointGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {u : V}
    {e : G.edgeSet} :
    (semitotalPointGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- An edge-node `.inr e` and a vertex `.inl u` are adjacent in `semitotalPointGraph G` iff
`u ∈ (e : Sym2 V)`. -/
@[simp]
theorem semitotalPointGraph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {u : V} :
    (semitotalPointGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- No two edge-nodes are adjacent in `semitotalPointGraph G`. -/
@[simp]
theorem semitotalPointGraph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    (semitotalPointGraph G).Adj (.inr e₁) (.inr e₂) ↔ False := Iff.rfl

/-- Decidable adjacency for `semitotalPointGraph G`. -/
instance instDecidableRelSemitotalPointGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] :
    DecidableRel (semitotalPointGraph G).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) semitotalPointGraph_adj_inl_inl.symm
  | .inl u, .inr e =>
      decidable_of_iff (u ∈ (e : Sym2 V)) semitotalPointGraph_adj_inl_inr.symm
  | .inr e, .inl u =>
      decidable_of_iff (u ∈ (e : Sym2 V)) semitotalPointGraph_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False semitotalPointGraph_adj_inr_inr.symm

private lemma edgeSet_out_adj {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj e.val.out.1 e.val.out.2 := by
  have he := e.property
  rw [← Sym2.mk_fst_out_snd_out e.val, mem_edgeSet] at he
  exact he

private lemma edgeSet_out_ne {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    e.val.out.1 ≠ e.val.out.2 :=
  (edgeSet_out_adj e).ne

private noncomputable def semitotalPointNeighborInlEquiv {V : Type*} (G : SimpleGraph V)
    (u : V) :
    (semitotalPointGraph G).neighborSet (.inl u) ≃ G.neighborSet u ⊕ G.neighborSet u where
  toFun w := match hw : w.val with
    | .inl v => Sum.inl ⟨v, by simpa [hw] using w.property⟩
    | .inr e =>
      have hu : u ∈ (e : Sym2 V) := by simpa [hw] using w.property
      Sum.inr ⟨Sym2.Mem.other hu, by
        rw [mem_neighborSet, ← mem_edgeSet, Sym2.other_spec hu]
        exact e.property⟩
  invFun
    | .inl v => ⟨.inl v.val,
      (mem_neighborSet _ _ _).2 (semitotalPointGraph_adj_inl_inl.2 v.property)⟩
    | .inr v => ⟨.inr ⟨s(u, v.val), v.property⟩,
        (mem_neighborSet _ _ _).2 (semitotalPointGraph_adj_inl_inr.2 (Sym2.mem_mk_left u v.val))⟩
  left_inv w := by
    rcases w with ⟨v | e, hw⟩
    · rfl
    · apply Subtype.ext
      dsimp only
      congr 1
      exact Subtype.ext (Sym2.other_spec (by simpa using hw))
  right_inv x := by
    rcases x with v | v
    · rfl
    · apply congrArg Sum.inr
      apply Subtype.ext
      dsimp only
      exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left u v.val))

private noncomputable def semitotalPointNeighborInrEquiv {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (e : G.edgeSet) :
    (semitotalPointGraph G).neighborSet (.inr e) ≃ Fin 2 where
  toFun w := if w.val = .inl e.val.out.1 then 0 else 1
  invFun
    | 0 => ⟨.inl e.val.out.1,
        (mem_neighborSet _ _ _).2 (semitotalPointGraph_adj_inr_inl.2 (Sym2.out_fst_mem e.val))⟩
    | 1 => ⟨.inl e.val.out.2,
        (mem_neighborSet _ _ _).2 (semitotalPointGraph_adj_inr_inl.2 (Sym2.out_snd_mem e.val))⟩
  left_inv w := by
    rcases w with ⟨v | f, hw⟩
    · have hv : v ∈ s(e.val.out.1, e.val.out.2) := by
        rw [Sym2.mk_fst_out_snd_out]
        exact hw
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · simp
      · simp [(edgeSet_out_ne e).symm]
    · exact False.elim hw
  right_inv i := by
    fin_cases i
    · simp
    · simp [(edgeSet_out_ne e).symm]

/-- In `semitotalPointGraph G`, every original vertex `.inl u` has degree `2 * G.degree u`. -/
theorem degree_semitotalPointGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (semitotalPointGraph G).degree (.inl u) = 2 * G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (semitotalPointNeighborInlEquiv G u), Fintype.card_sum, two_mul]

/-- In `semitotalPointGraph G`, every edge-node `.inr e` has degree `2`. -/
theorem degree_semitotalPointGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    (semitotalPointGraph G).degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree,
    Fintype.card_congr (semitotalPointNeighborInrEquiv G e), Fintype.card_fin]

/-- The number of edges of `semitotalPointGraph G` equals `3 * #G.edgeFinset`. -/
theorem card_edgeFinset_semitotalPointGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(semitotalPointGraph G).edgeFinset = 3 * #G.edgeFinset := by
  have hsum := (semitotalPointGraph G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [degree_semitotalPointGraph_inl, degree_semitotalPointGraph_inr] at hsum
  have hcard : Fintype.card G.edgeSet = #G.edgeFinset := (Set.toFinset_card G.edgeSet).symm
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, hcard] at hsum
  omega

end SemitotalPointGraph

section SemitotalLineGraph

/-- The *semitotal line graph* `semitotalLineGraph G` ($T_2(G)$ of Sampathkumar and Chikkodimath,
1973) on `V ⊕ G.edgeSet`: two original vertices `.inl _` are never adjacent; a vertex `.inl u` and
an edge `.inr e` are adjacent iff `u ∈ (e : Sym2 V)`; and two edges `.inr e₁`, `.inr e₂` are
adjacent iff `G.lineGraph.Adj e₁ e₂`. -/
def semitotalLineGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl _, .inl _ => False
    | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V)
    | .inr e₁, .inr e₂ => G.lineGraph.Adj e₁ e₂
  symm := ⟨by
    rintro (u | e₁) (v | e₂) h
    · exact h
    · exact h
    · exact h
    · exact G.lineGraph.symm.symm e₁ e₂ h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl _ => exact h
    | inr e => exact G.lineGraph.loopless.irrefl e h⟩

/-- No two original vertices are adjacent in `semitotalLineGraph G`. -/
@[simp]
theorem semitotalLineGraph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (semitotalLineGraph G).Adj (.inl u) (.inl v) ↔ False := Iff.rfl

/-- A vertex `.inl u` and an edge-node `.inr e` are adjacent in `semitotalLineGraph G` iff
`u ∈ (e : Sym2 V)`. -/
@[simp]
theorem semitotalLineGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {u : V}
    {e : G.edgeSet} :
    (semitotalLineGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- An edge-node `.inr e` and a vertex `.inl u` are adjacent in `semitotalLineGraph G` iff
`u ∈ (e : Sym2 V)`. -/
@[simp]
theorem semitotalLineGraph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {u : V} :
    (semitotalLineGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- Two edge-nodes `.inr e₁` and `.inr e₂` are adjacent in `semitotalLineGraph G` iff they are
adjacent in `G.lineGraph`. -/
@[simp]
theorem semitotalLineGraph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    (semitotalLineGraph G).Adj (.inr e₁) (.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ := Iff.rfl

/-- Decidable adjacency for `semitotalLineGraph G`. -/
instance instDecidableRelSemitotalLineGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] :
    DecidableRel (semitotalLineGraph G).Adj
  | .inl _, .inl _ => decidable_of_iff False semitotalLineGraph_adj_inl_inl.symm
  | .inl u, .inr e =>
      decidable_of_iff (u ∈ (e : Sym2 V)) semitotalLineGraph_adj_inl_inr.symm
  | .inr e, .inl u =>
      decidable_of_iff (u ∈ (e : Sym2 V)) semitotalLineGraph_adj_inr_inl.symm
  | .inr e₁, .inr e₂ =>
      decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v ∈ (e₁ : Sym2 V).toFinset, v ∈ (e₂ : Sym2 V))
        ((by simp [lineGraph_adj_iff_exists] :
          G.lineGraph.Adj e₁ e₂ ↔
            e₁ ≠ e₂ ∧ ∃ v ∈ (e₁ : Sym2 V).toFinset, v ∈ (e₂ : Sym2 V)).symm.trans
          semitotalLineGraph_adj_inr_inr.symm)

private noncomputable def semitotalLineNeighborInlEquiv {V : Type*} (G : SimpleGraph V) (u : V) :
    (semitotalLineGraph G).neighborSet (.inl u) ≃ G.neighborSet u where
  toFun w := match hw : w.val with
    | .inr e =>
      have hu : u ∈ (e : Sym2 V) := by simpa [hw] using w.property
      ⟨Sym2.Mem.other hu, by
        rw [mem_neighborSet, ← mem_edgeSet, Sym2.other_spec hu]
        exact e.property⟩
    | .inl _ => False.elim (by simpa [hw] using w.property)
  invFun v := ⟨.inr ⟨s(u, v.val), v.property⟩,
    (mem_neighborSet _ _ _).2 (semitotalLineGraph_adj_inl_inr.2 (Sym2.mem_mk_left u v.val))⟩
  left_inv w := by
    rcases w with ⟨v | e, hw⟩
    · exact False.elim hw
    · apply Subtype.ext
      dsimp only
      congr 1
      exact Subtype.ext (Sym2.other_spec (by simpa using hw))
  right_inv v := by
    apply Subtype.ext
    dsimp only
    exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left u v.val))

private noncomputable def semitotalLineNeighborInrEquiv {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    G.neighborSet u ⊕ G.neighborSet v ≃
      (semitotalLineGraph G).neighborSet (.inr ⟨s(u, v), huv⟩) where
  toFun
    | .inl ⟨w, huw⟩ =>
      if hwv : w = v then
        ⟨.inl u, (mem_neighborSet _ _ _).2
          (semitotalLineGraph_adj_inr_inl.2 (Sym2.mem_mk_left u v))⟩
      else
        ⟨.inr ⟨s(u, w), huw⟩, (mem_neighborSet _ _ _).2 <|
          semitotalLineGraph_adj_inr_inr.2 <| lineGraph_adj_iff_exists.2
            ⟨fun h ↦ hwv (by
              have h' := congrArg Subtype.val h
              rw [Sym2.eq_iff] at h'
              rcases h' with ⟨_, rfl⟩ | ⟨_, hvu⟩
              · rfl
              · exact absurd hvu.symm huv.ne),
             u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩⟩
    | .inr ⟨w, hvw⟩ =>
      if hwu : w = u then
        ⟨.inl v, (mem_neighborSet _ _ _).2
          (semitotalLineGraph_adj_inr_inl.2 (Sym2.mem_mk_right u v))⟩
      else
        ⟨.inr ⟨s(v, w), hvw⟩, (mem_neighborSet _ _ _).2 <|
          semitotalLineGraph_adj_inr_inr.2 <| lineGraph_adj_iff_exists.2
            ⟨fun h ↦ hwu (by
              have h' := congrArg Subtype.val h
              rw [Sym2.eq_iff] at h'
              rcases h' with ⟨huv', _⟩ | ⟨huw, _⟩
              · exact absurd huv' huv.ne
              · exact huw.symm),
             v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩⟩
  invFun
    | ⟨.inl z, _⟩ =>
      if z = u then Sum.inl ⟨v, huv⟩
      else Sum.inr ⟨u, huv.symm⟩
    | ⟨.inr e', he'⟩ =>
      if hu : u ∈ (e' : Sym2 V) then
        Sum.inl ⟨Sym2.Mem.other hu, by
          rw [mem_neighborSet, ← mem_edgeSet, Sym2.other_spec hu]
          exact e'.property⟩
      else
        have hv : v ∈ (e' : Sym2 V) := by
          obtain ⟨_, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.1 (by simpa using he')
          rcases Sym2.mem_iff.1 hz1 with rfl | rfl
          · exact absurd hz2 hu
          · exact hz2
        Sum.inr ⟨Sym2.Mem.other hv, by
          rw [mem_neighborSet, ← mem_edgeSet, Sym2.other_spec hv]
          exact e'.property⟩
  left_inv y := by
    rcases y with ⟨w, huw⟩ | ⟨w, hvw⟩
    · dsimp only
      split_ifs with hwv
      · subst hwv; simp
      · have hu : u ∈ (s(u, w) : Sym2 V) := Sym2.mem_mk_left u w
        simp only [hu, ↓reduceDIte]
        apply congrArg Sum.inl
        apply Subtype.ext
        exact Sym2.congr_right.mp (Sym2.other_spec hu)
    · dsimp only
      split_ifs with hwu
      · subst hwu; simp [huv.ne.symm]
      · have hu : u ∉ (s(v, w) : Sym2 V) := by
          simp [Sym2.mem_iff, huv.ne, Ne.symm hwu]
        simp only [hu, ↓reduceDIte]
        apply congrArg Sum.inr
        apply Subtype.ext
        exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left v w))
  right_inv x := by
    rcases x with ⟨z | e', hx⟩
    · have hz : z ∈ s(u, v) := by simpa using hx
      dsimp only
      split_ifs with hzu
      · subst hzu; simp
      · have hzv : z = v := (Sym2.mem_iff.1 hz).resolve_left hzu
        subst hzv; simp
    · have hadj : G.lineGraph.Adj ⟨s(u, v), huv⟩ e' := by simpa using hx
      have hne : (⟨s(u, v), huv⟩ : G.edgeSet) ≠ e' := (lineGraph_adj_iff_exists.1 hadj).1
      dsimp only
      split_ifs with hu
      · have hwv : Sym2.Mem.other hu ≠ v := by
          intro hwv
          apply hne
          apply Subtype.ext
          rw [← Sym2.other_spec hu, hwv]
        simp only [hwv, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        congr 1
        exact Subtype.ext (Sym2.other_spec hu)
      · have hv : v ∈ (e' : Sym2 V) := by
          obtain ⟨_, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.1 hadj
          rcases Sym2.mem_iff.1 hz1 with rfl | rfl
          · exact absurd hz2 hu
          · exact hz2
        have hwu : Sym2.Mem.other hv ≠ u := by
          intro hwu
          apply hu
          rw [← Sym2.other_spec hv, hwu]
          exact Sym2.mem_mk_right v u
        simp only [hwu, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        congr 1
        exact Subtype.ext (Sym2.other_spec hv)

private noncomputable def semitotalLineNeighborInrSumEquiv {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (e : G.edgeSet) :
    (semitotalLineGraph G).neighborSet (.inr e) ≃ Fin 2 ⊕ G.lineGraph.neighborSet e where
  toFun w := match hw : w.val with
    | .inl u => Sum.inl (if u = e.val.out.1 then 0 else 1)
    | .inr e' => Sum.inr ⟨e', by simpa [hw] using w.property⟩
  invFun
    | .inl 0 => ⟨.inl e.val.out.1,
        (mem_neighborSet _ _ _).2 (semitotalLineGraph_adj_inr_inl.2 (Sym2.out_fst_mem e.val))⟩
    | .inl 1 => ⟨.inl e.val.out.2,
        (mem_neighborSet _ _ _).2 (semitotalLineGraph_adj_inr_inl.2 (Sym2.out_snd_mem e.val))⟩
    | .inr e' => ⟨.inr e'.val,
        (mem_neighborSet _ _ _).2 (semitotalLineGraph_adj_inr_inr.2 e'.property)⟩
  left_inv w := by
    rcases w with ⟨u | e', hw⟩
    · have hu : u ∈ s(e.val.out.1, e.val.out.2) := by
        rw [Sym2.mk_fst_out_snd_out]
        exact hw
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · simp
      · simp [(edgeSet_out_ne e).symm]
    · rfl
  right_inv x := by
    rcases x with i | e'
    · fin_cases i
      · simp
      · simp [(edgeSet_out_ne e).symm]
    · rfl

/-- In `semitotalLineGraph G`, every original vertex `.inl u` retains its degree `G.degree u`. -/
theorem degree_semitotalLineGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (semitotalLineGraph G).degree (.inl u) = G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (semitotalLineNeighborInlEquiv G u)]

/-- In `semitotalLineGraph G`, an edge-node `.inr ⟨s(u, v), huv⟩` has degree
`G.degree u + G.degree v`. -/
theorem degree_semitotalLineGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (semitotalLineGraph G).degree (.inr ⟨s(u, v), huv⟩) = G.degree u + G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    ← Fintype.card_congr (semitotalLineNeighborInrEquiv G huv), Fintype.card_sum]

/-- If `G` is `r`-regular, then every edge-node `.inr e` in `semitotalLineGraph G` has degree
`2 * r`. -/
theorem IsRegularOfDegree.degree_semitotalLineGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (e : G.edgeSet) :
    (semitotalLineGraph G).degree (.inr e) = 2 * r := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.degree_semitotalLineGraph_inr G hs, hreg u, hreg v, two_mul]

private lemma degree_semitotalLineGraph_inr_eq_two_add_lineGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ e : G.edgeSet, Fintype (G.lineGraph.neighborSet e)] (e : G.edgeSet) :
    (semitotalLineGraph G).degree (.inr e) = 2 + G.lineGraph.degree e := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (semitotalLineNeighborInrSumEquiv G e), Fintype.card_sum, Fintype.card_fin]

/-- Twice the number of edges of `semitotalLineGraph G` equals
`4 * #G.edgeFinset + ∑ e : G.edgeSet, G.lineGraph.degree e`. -/
theorem card_edgeFinset_semitotalLineGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ e : G.edgeSet, Fintype (G.lineGraph.neighborSet e)] :
    2 * #(semitotalLineGraph G).edgeFinset =
      4 * #G.edgeFinset + ∑ e : G.edgeSet, G.lineGraph.degree e := by
  have hsum := (semitotalLineGraph G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [degree_semitotalLineGraph_inl, degree_semitotalLineGraph_inr_eq_two_add_lineGraph]
    at hsum
  have hcard : Fintype.card G.edgeSet = #G.edgeFinset := (Set.toFinset_card G.edgeSet).symm
  rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, hcard] at hsum
  omega

end SemitotalLineGraph

end SimpleGraph
