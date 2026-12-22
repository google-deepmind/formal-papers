/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleQuotientGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.GroupTheory.Coxeter.ResidualFiniteness
import TauCeti.GroupTheory.TriangleGroup.Hyperbolic

/-!
# Edge-Girth-Regular Graphs with `λ = 2`: Degree-`2` Sharpness, Icosahedron, and Regular Maps

This module establishes the foundational `λ = 2` theory of edge-girth-regular graphs
`SimpleGraph.IsEdgeGirthRegular` (`egr(v, k, g, 2)`) due to Jajcay, Kiss, and Miklavič (2018),
entirely under standard Lean axioms:

1. **Degree-`2` characterization and sharpness (`k = 2`)**: every `2`-regular graph `G` with
   `egr(v, 2, g, l)` satisfies `l = 1` (`SimpleGraph.IsEdgeGirthRegular.eq_one_of_degree_two`), so
   no `egr(v, 2, g, 2)` graph exists (`SimpleGraph.not_isEdgeGirthRegular_degree_two_two`), whereas
   `cycleGraph g` for `g ≥ 3` is `egr(g, 2, g, 1)` (`SimpleGraph.isEdgeGirthRegular_cycleGraph`).
2. **Icosahedral base case (`g = 3`, `k = 5`, `λ = 2`)**: the regular icosahedron
   `SimpleGraph.icosahedronGraph` on `Fin 12` is `egr(12, 5, 3, 2)`
   (`SimpleGraph.isEdgeGirthRegular_icosahedronGraph`), giving arbitrarily large `egr(v, 5m, 3, 2)`
   and `egr(v, 3a + 4b + 5c, 3, 2)` graphs via `SimpleGraph.IsEdgeGirthRegular.boxProd`.
3. **Hyperbolic/Euclidean regular-map existence (`k ≥ 3`, `g ≥ 6`, `λ = 2`)**: the theorem of
   Jajcay, Kiss, and Miklavič (*European J. Combin.* **72** (2018), 70–82, Theorem 3.4) producing
   arbitrarily large `egr(v, k, g, 2)` graphs from finite-index normal quotients of the `(2, k, g)`
   triangle group `TauCeti.TriangleGroup 2 k g` via residual finiteness of finitely generated
   Coxeter groups and classification of short alternating words, together with universe-polymorphic
   and `[Nontrivial]` corollaries.

## Main declarations

* `SimpleGraph.IsEdgeGirthRegular.eq_one_of_degree_two`,
  `SimpleGraph.not_isEdgeGirthRegular_degree_two_two`,
  `SimpleGraph.isEdgeGirthRegular_cycleGraph`: `2`-regular edge-girth-regular graphs force `l = 1`
  (sharpness of `3 ≤ k` for `l = 2`), with `C_g` (`3 ≤ g`) realizing `egr(g, 2, g, 1)`.
* `SimpleGraph.isEdgeGirthRegular_icosahedronGraph`: `icosahedronGraph` is `egr(12, 5, 3, 2)`.
* `SimpleGraph.exists_isEdgeGirthRegular_two_of_six_le_girth`: Jajcay–Kiss–Miklavič (2018),
  Theorem 3.4 — for all `k ≥ 3`, `g ≥ 6`, and `n₀ : ℕ`, there exists `v ≥ n₀` and a finite simple
  graph on `Fin v` that is `egr(v, k, g, 2)`.
* `SimpleGraph.exists_isEdgeGirthRegular_two_of_six_le_girth_general`,
  `SimpleGraph.exists_nontrivial_isEdgeGirthRegular_two_of_six_le_girth`: universe-polymorphic and
  `[Nontrivial]` corollaries.

## References

* R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*,
  European J. Combin. **72** (2018), 70–82, Theorem 3.4.
* Robert Jajcay, Jorik Jooken, István Porupsánszki, *On vertex-girth-regular graphs:
  (Non-)existence, bounds and enumeration*, arXiv:2408.14557 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Degree-`2` Uniqueness (`l = 1`) and Sharpness of `3 ≤ k` -/

section DegreeTwoSharpness

private lemma eq_or_eq_of_degree_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {z a b x : V} (hdeg : G.degree z = 2) (hab : a ≠ b) (ha : G.Adj z a) (hb : G.Adj z b)
    (hx : G.Adj z x) : x = a ∨ x = b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset z := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (mem_neighborFinset G z w).mpr ha
    · rw [Finset.mem_singleton.mp hw]; exact (mem_neighborFinset G z b).mpr hb
  have heq : ({a, b} : Finset V) = G.neighborFinset z :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab])
  have hxmem : x ∈ ({a, b} : Finset V) := heq.symm ▸ (mem_neighborFinset G z x).mpr hx
  simpa using hxmem

private lemma isPath_unique_step_of_degree_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2) :
    ∀ {m : ℕ} {a b : V} {p₁ p₂ : G.Walk a b},
      p₁.IsPath → p₂.IsPath → p₁.length = m → p₂.length = m →
      (m = 0 ∨ p₁.snd = p₂.snd) → p₁ = p₂
  | 0, _, _, p₁, p₂, _, _, hl₁, hl₂, _ => by
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => rfl
      | cons _ _ => simp at hl₂
    | cons _ _ => simp at hl₁
  | 1, _, _, p₁, p₂, _, _, hl₁, hl₂, _ => by
    cases p₁ with
    | nil => simp at hl₁
    | cons h₁ q₁ =>
      cases q₁ with
      | nil =>
        cases p₂ with
        | nil => simp at hl₂
        | cons h₂ q₂ =>
          cases q₂ with
          | nil => rfl
          | cons _ _ => simp at hl₂
      | cons _ _ => simp at hl₁
  | m + 2, a, b, p₁, p₂, hp₁, hp₂, hl₁, hl₂, hsnd => by
    cases p₁ with
    | nil => simp at hl₁
    | @cons _ w₁ _ h₁ q₁ =>
      cases p₂ with
      | nil => simp at hl₂
      | @cons _ w₂ _ h₂ q₂ =>
        have hw : w₁ = w₂ := by simpa using hsnd.resolve_left (Nat.succ_ne_zero _)
        subst hw
        congr 1
        refine isPath_unique_step_of_degree_two hreg hp₁.of_cons hp₂.of_cons
          (by simpa using hl₁) (by simpa using hl₂) (Or.inr ?_)
        cases q₁ with
        | nil => simp at hl₁
        | @cons _ z₁ _ hq₁ r₁ =>
          cases q₂ with
          | nil => simp at hl₂
          | @cons _ z₂ _ hq₂ r₂ =>
            have haz₁ : a ≠ z₁ := fun h ↦ by
              subst h
              have hnd := hp₁.support_nodup
              simp at hnd
            rcases eq_or_eq_of_degree_two (hreg w₁) haz₁ h₁.symm hq₁ hq₂ with rfl | hzz
            · exfalso
              have hnd := hp₂.support_nodup
              simp at hnd
            · simpa using hzz.symm

private lemma simpleCycle_unique_of_mem_edges_of_degree_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    {x y : V} {γ₁ γ₂ : SimpleCycle G} (hlen : γ₁.length = γ₂.length)
    (he₁ : s(x, y) ∈ γ₁.edges) (he₂ : s(x, y) ∈ γ₂.edges) : γ₁ = γ₂ := by
  classical
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk] at hlen
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he₁ he₂
  have hx₁ : x ∈ c₁.support := c₁.fst_mem_support_of_mem_edges he₁
  have hx₂ : x ∈ c₂.support := c₂.fst_mem_support_of_mem_edges he₂
  let d₁ := c₁.rotate x hx₁
  let d₂ := c₂.rotate x hx₂
  have hd₁ : d₁.IsCycle := hc₁.rotate hx₁
  have hd₂ : d₂.IsCycle := hc₂.rotate hx₂
  have hmem₁ : s(x, y) ∈ d₁.edges := (c₁.rotate_edges x hx₁).mem_iff.mpr he₁
  have hmem₂ : s(x, y) ∈ d₂.edges := (c₂.rotate_edges x hx₂).mem_iff.mpr he₂
  have hlen₁ : d₁.length = c₁.length := Walk.length_rotate c₁ x hx₁
  have hlen₂ : d₂.length = c₂.length := Walk.length_rotate c₂ x hx₂
  rw [← SimpleCycle.ofWalk_rotate c₁ hc₁ hx₁, ← SimpleCycle.ofWalk_rotate c₂ hc₂ hx₂]
  suffices ∀ {a b : G.Walk x x} (ha : a.IsCycle) (hb : b.IsCycle),
      a.length = b.length → s(x, y) ∈ a.edges → s(x, y) ∈ b.edges →
      SimpleCycle.ofWalk a ha = SimpleCycle.ofWalk b hb from
    this hd₁ hd₂ (hlen₁.trans (hlen.trans hlen₂.symm)) hmem₁ hmem₂
  intro a b ha hb hlab hma hmb
  have orient : ∀ {w : G.Walk x x} (hw : w.IsCycle), s(x, y) ∈ w.edges →
      ∃ (w' : G.Walk x x) (hw' : w'.IsCycle),
        SimpleCycle.ofWalk w' hw' = SimpleCycle.ofWalk w hw ∧
        w'.length = w.length ∧ w'.snd = y := by
    intro w hw hmw
    cases w with
    | nil => exact (hw.ne_nil rfl).elim
    | @cons _ z _ hxz q =>
      rcases (Walk.cons_isCycle_iff q hxz).mp hw with ⟨hq, _⟩
      simp only [Walk.edges_cons, List.mem_cons] at hmw
      rcases hmw with heq | hmq
      · have hzy : z = y := (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2.symm) (fun h ↦ (hxz.ne h.1).elim)
        exact ⟨Walk.cons hxz q, hw, rfl, rfl, by simpa using hzy⟩
      · refine ⟨(Walk.cons hxz q).reverse, hw.reverse, SimpleCycle.ofWalk_reverse _ _,
          Walk.length_reverse _, ?_⟩
        have hy_rev : y = q.reverse.snd :=
          hq.reverse.eq_snd_of_mem_edges (by rwa [Walk.edges_reverse, List.mem_reverse])
        rw [Walk.reverse_cons]
        cases hqr : q.reverse with
        | nil =>
          have hql : q.length = 0 := by rw [← Walk.length_reverse, hqr]; rfl
          have hlen3 := hw.three_le_length
          simp [hql] at hlen3
        | cons _ _ =>
          rw [hqr] at hy_rev
          simpa using hy_rev.symm
  obtain ⟨a', ha', hea, hla, hsa⟩ := orient ha hma
  obtain ⟨b', hb', heb, hlb, hsb⟩ := orient hb hmb
  rw [← hea, ← heb]
  cases a' with
  | nil => exact (ha'.ne_nil rfl).elim
  | @cons _ za _ hza qa =>
    cases b' with
    | nil => exact (hb'.ne_nil rfl).elim
    | @cons _ zb _ hzb qb =>
      have hza_y : za = y := by simpa using hsa
      have hzb_y : zb = y := by simpa using hsb
      subst hza_y; subst hzb_y
      rcases (Walk.cons_isCycle_iff qa hza).mp ha' with ⟨hqa, _⟩
      rcases (Walk.cons_isCycle_iff qb hzb).mp hb' with ⟨hqb, _⟩
      have hqlen : qa.length = qb.length := by
        have h := hla.trans (hlab.trans hlb.symm)
        simpa using h
      have hqa_eq_qb : qa = qb := by
        cases qa with
        | nil =>
          have h3 := ha'.three_le_length
          simp at h3
        | @cons _ wa _ hwa ra =>
          cases qb with
          | nil =>
            have h3 := hb'.three_le_length
            simp at h3
          | @cons _ wb _ hwb rb =>
            refine isPath_unique_step_of_degree_two hreg hqa hqb rfl hqlen.symm (Or.inr ?_)
            have hxwa : x ≠ wa := fun h ↦ by
              subst h
              have h3 := ha'.three_le_length
              cases ra with
              | nil => simp at h3
              | cons _ _ =>
                have hnd := ha'.support_nodup
                simp at hnd
            rcases eq_or_eq_of_degree_two (hreg zb) hxwa hza.symm hwa hwb with rfl | hww
            · exfalso
              have h3 := hb'.three_le_length
              cases rb with
              | nil => simp at h3
              | cons _ _ =>
                have hnd := hb'.support_nodup
                simp at hnd
            · simpa using hww.symm
      subst hqa_eq_qb
      rfl

/-- Every `2`-regular edge-girth-regular graph `egr(v, 2, g, l)` necessarily has `l = 1`: in a
`2`-regular simple graph, the connected component of any girth cycle is that cycle itself, so each
edge on a `g`-cycle lies on a unique `g`-cycle. -/
theorem IsEdgeGirthRegular.eq_one_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v g l : ℕ} (h : G.IsEdgeGirthRegular v 2 g l) : l = 1 := by
  classical
  have hna : ¬ G.IsAcyclic := egirth_eq_top.not.mp (h.egirth_eq ▸ ENat.natCast_ne_top g)
  obtain ⟨u, c, hc, hclen⟩ := exists_egirth_eq_length.mpr hna
  have hlen : c.length = g := ENat.natCast_inj.mp (hclen.symm.trans h.egirth_eq)
  cases hceq : c with
  | nil => exact (hc.ne_nil hceq).elim
  | @cons _ w _ huw q =>
    have he_edge : s(u, w) ∈ G.edgeSet := huw
    have hcard := h.edgeCycleCountOfLength_eq he_edge
    let γ₀ : SimpleCycle G := SimpleCycle.ofWalk (Walk.cons huw q) (hceq ▸ hc)
    have hγ₀_mem : γ₀ ∈ G.edgeCyclesOfLength g s(u, w) := by
      rw [mem_edgeCyclesOfLength, SimpleCycle.length_ofWalk, SimpleCycle.mem_edges_ofWalk_iff]
      exact ⟨hceq ▸ hlen, List.mem_cons_self⟩
    have hsub : G.edgeCyclesOfLength g s(u, w) = {γ₀} := by
      ext γ
      simp only [Finset.mem_singleton]
      refine ⟨fun hγ ↦ ?_, fun hγ ↦ hγ ▸ hγ₀_mem⟩
      rw [mem_edgeCyclesOfLength] at hγ hγ₀_mem
      exact simpleCycle_unique_of_mem_edges_of_degree_two h.isRegularOfDegree
        (hγ.1.trans hγ₀_mem.1.symm) hγ.2 hγ₀_mem.2
    rw [edgeCycleCountOfLength_def, hsub, Finset.card_singleton] at hcard
    exact hcard.symm

/-- Sharpness of the degree threshold `3 ≤ k` for `λ = 2`: no finite simple graph is
`egr(v, 2, g, 2)` for any `v, g : ℕ`. -/
theorem not_isEdgeGirthRegular_degree_two_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v g : ℕ) : ¬ G.IsEdgeGirthRegular v 2 g 2 := fun h ↦ by
  have h1 := h.eq_one_of_degree_two
  omega

/-- Base case (`k = 2`, `λ = 1`): for every `g ≥ 3`, the cycle graph `cycleGraph g` on `Fin g` is
`egr(g, 2, g, 1)`. -/
theorem isEdgeGirthRegular_cycleGraph {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph g).IsEdgeGirthRegular g 2 g 1 := by
  have hreg : (cycleGraph g).IsRegularOfDegree 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
    exact cycleGraph_degree_three_le
  have heg : (cycleGraph g).egirth = (g : ℕ∞) := egirth_cycleGraph_of_three_le hg
  refine (isEdgeGirthRegular_iff (cycleGraph g) g 2 g 1).mpr ⟨Fintype.card_fin g, hreg, heg, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  let c₀ := cycleGraph.cycle (n := m)
  have hc₀ : c₀.IsCycle := cycleGraph.isCycle_cycle (n := m)
  have hclen : c₀.length = m + 3 := cycleGraph.length_cycle (n := m)
  let γ₀ : SimpleCycle (cycleGraph (m + 3)) := SimpleCycle.ofWalk c₀ hc₀
  have hcard_edges : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := card_edgeFinset_cycleGraph hg
  have hγ₀_edges : γ₀.edges = (cycleGraph (m + 3)).edgeFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ mem_edgeFinset.mpr (γ₀.edges_subset_edgeSet he)) ?_
    rw [hcard_edges, ← SimpleCycle.length_def, SimpleCycle.length_ofWalk, hclen]
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hγ₀_mem : γ₀ ∈ (cycleGraph (m + 3)).edgeCyclesOfLength (m + 3) s(x, y) := by
    rw [mem_edgeCyclesOfLength, SimpleCycle.length_ofWalk, hclen, hγ₀_edges, mem_edgeFinset]
    exact ⟨rfl, he⟩
  have heq : (cycleGraph (m + 3)).edgeCyclesOfLength (m + 3) s(x, y) = {γ₀} := by
    ext γ
    simp only [Finset.mem_singleton]
    refine ⟨fun hγ ↦ ?_, fun hγ ↦ hγ ▸ hγ₀_mem⟩
    rw [mem_edgeCyclesOfLength] at hγ hγ₀_mem
    exact simpleCycle_unique_of_mem_edges_of_degree_two hreg
      (hγ.1.trans hγ₀_mem.1.symm) hγ.2 hγ₀_mem.2
  rw [edgeCycleCountOfLength_def, heq, Finset.card_singleton]

end DegreeTwoSharpness

/-! ### 2. The Regular Icosahedron as an `egr(12, 5, 3, 2)` Base Case -/

section IcosahedronBaseCase

/-- Base case (`k = 5`, `g = 3`, `λ = 2`): the regular icosahedron `icosahedronGraph` on `Fin 12`
is `egr(12, 5, 3, 2)`. -/
theorem isEdgeGirthRegular_icosahedronGraph :
    icosahedronGraph.IsEdgeGirthRegular 12 5 3 2 := by
  refine (isEdgeGirthRegular_iff icosahedronGraph 12 5 3 2).mpr
    ⟨Fintype.card_fin 12, isRegularOfDegree_icosahedronGraph,
      le_antisymm ?_ three_le_egirth, ?_⟩
  · let c : icosahedronGraph.Walk 0 0 :=
      .cons (by decide : icosahedronGraph.Adj 0 1)
        (.cons (by decide : icosahedronGraph.Adj 1 10)
          (.cons (by decide : icosahedronGraph.Adj 10 0) .nil))
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      exact ⟨Walk.IsPath.mk' (by decide), by decide⟩
    simpa [c] using hc.egirth_le_length
  · have hcn : ∀ x y : Fin 12, icosahedronGraph.Adj x y →
        ((Finset.univ : Finset (Fin 12)).filter fun z ↦
          z ∈ icosahedronGraph.commonNeighbors x y).card = 2 := by decide
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rw [edgeCycleCountOfLength_three_eq_card_commonNeighbors icosahedronGraph he]
    have heq : Fintype.card (icosahedronGraph.commonNeighbors x y) =
        ((Finset.univ : Finset (Fin 12)).filter fun z ↦
          z ∈ icosahedronGraph.commonNeighbors x y).card := by
      rw [← Set.toFinset_card]
      congr 1
      ext z
      simp
    rw [heq, hcn x y he]

end IcosahedronBaseCase

/-! ### 3. Jajcay–Kiss–Miklavič Regular-Map Existence for `λ = 2`, `g ≥ 6` -/

section RegularMapExistence

open PaperLib.SimpleGraph

universe u

/-- **Jajcay–Kiss–Miklavič Regular-Map Existence Theorem (`λ = 2`, `g ≥ 6`)**
(R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*, European J. Combin. **72**
(2018), 70–82, Theorem 3.4): for every degree `k ≥ 3`, every girth `g ≥ 6`, and every lower order
threshold `n₀ : ℕ`, there exists `v ≥ n₀` and a finite simple graph `G` on `Fin v` that is
`egr(v, k, g, 2)` (`G.IsEdgeGirthRegular v k g 2`), constructed as the underlying `1`-skeleton of
finite rotary map quotients of the `(2, k, g)` triangle group via residual finiteness of finitely
generated Coxeter groups and classification of short alternating words. -/
theorem exists_isEdgeGirthRegular_two_of_six_le_girth :
    ∀ k g n₀ : ℕ, 3 ≤ k → 6 ≤ g →
      ∃ v ≥ n₀, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v k g 2 := by
  intro k g n₀ hk hg
  have hinv : ((2 : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹ + (g : ℚ)⁻¹ ≤ 1 := by
    have hk' : (k : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hk)
    have hg' : (g : ℚ)⁻¹ ≤ (6 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hg)
    norm_num at hk' hg' ⊢
    linarith
  have : Infinite (TauCeti.TriangleGroup 2 k g) :=
    TauCeti.TriangleGroup.infinite_of_inv_add_inv_add_inv_le_one
      (by decide) (by omega) (by omega) hinv
  obtain ⟨H, hH_disj, hH_idx⟩ :=
    PaperLib.TriangleGroup.exists_finiteIndexNormalSubgroup_disjoint_and_le_index
      (triangleForbiddenSet k g) (one_notMem_triangleForbiddenSet k g) (n₀ * k)
  let _instFin : Fintype (triangleQuotientVertex k g H.toSubgroup) := Fintype.ofFinite _
  have hcard_mul :
      Fintype.card (triangleQuotientVertex k g H.toSubgroup) * k = H.toSubgroup.index :=
    card_triangleQuotientVertex_mul_eq_index hk hg H.toSubgroup hH_disj
  have hv : Fintype.card (triangleQuotientVertex k g H.toSubgroup) ≥ n₀ :=
    Nat.le_of_mul_le_mul_right (hcard_mul ▸ hH_idx) (by omega)
  have hEgr := isEdgeGirthRegular_triangleQuotientGraph hk hg H.toSubgroup hH_disj
  let e := Fintype.equivFin (triangleQuotientVertex k g H.toSubgroup)
  let G' : SimpleGraph (Fin (Fintype.card (triangleQuotientVertex k g H.toSubgroup))) :=
    (triangleQuotientGraph k g H.toSubgroup).comap e.symm
  let iso : triangleQuotientGraph k g H.toSubgroup ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  exact ⟨Fintype.card (triangleQuotientVertex k g H.toSubgroup), hv, G',
    (iso.isEdgeGirthRegular_iff _ k g 2).mp hEgr⟩

/-- Universe-polymorphic form of `SimpleGraph.exists_isEdgeGirthRegular_two_of_six_le_girth`: for
every `k ≥ 3`, `g ≥ 6`, and `n₀ : ℕ`, there exist a finite vertex type `V : Type u` of cardinality
`v ≥ n₀` and a simple graph `G : SimpleGraph V` satisfying `G.IsEdgeGirthRegular v k g 2`. -/
theorem exists_isEdgeGirthRegular_two_of_six_le_girth_general (k g n₀ : ℕ)
    (hk : 3 ≤ k) (hg : 6 ≤ g) :
    ∃ (v : ℕ) (_ : n₀ ≤ v) (V : Type u) (_ : Fintype V),
      ∃ G : SimpleGraph V, G.IsEdgeGirthRegular v k g 2 := by
  obtain ⟨v, hv, G, hG⟩ := exists_isEdgeGirthRegular_two_of_six_le_girth k g n₀ hk hg
  let iso : G ≃g G.comap ULift.down :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  exact ⟨v, hv, ULift.{u} (Fin v), inferInstance, G.comap ULift.down,
    (iso.isEdgeGirthRegular_iff v k g 2).mp hG⟩

/-- Every parameters pair `(k, g)` with `k ≥ 3` and `g ≥ 6` admits arbitrarily large `[Nontrivial]`
connected-component-bearing `egr(v, k, g, 2)` graphs on `Fin v` (`v ≥ max n₀ 2`). -/
theorem exists_nontrivial_isEdgeGirthRegular_two_of_six_le_girth (k g n₀ : ℕ)
    (hk : 3 ≤ k) (hg : 6 ≤ g) :
    ∃ v ≥ max n₀ 2, ∃ (_ : Nontrivial (Fin v)) (G : SimpleGraph (Fin v)),
      G.IsEdgeGirthRegular v k g 2 := by
  obtain ⟨v, hv, G, hG⟩ := exists_isEdgeGirthRegular_two_of_six_le_girth k g (max n₀ 2) hk hg
  have hv2 : 2 ≤ v := le_trans (le_max_right n₀ 2) hv
  have hnt : Nontrivial (Fin v) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  exact ⟨v, hv, hnt, G, hG⟩

end RegularMapExistence

end SimpleGraph
