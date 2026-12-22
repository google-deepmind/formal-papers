module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal

/-!
# Complete-Graph Incidence Bipartite Graphs and Reiman's Exact Zarankiewicz Equality

This module develops the complete-graph incidence bipartite graph
$I(K_V) \subseteq K_{\binom{V}{2}, V}$ and proves Reiman's exact $K_{2, 2}$ Zarankiewicz formula,
its excess-row generalization, and part-preserving extremal uniqueness:

1. **Complete-graph incidence bipartite graphs**: the type `SimpleGraph.CompleteEdge V` of
   non-diagonal unordered pairs in `V` (of cardinality `(Fintype.card V).choose 2`), the incidence
   bipartite graph `SimpleGraph.completeIncidenceGraph V` on `CompleteEdge V ⊕ V`, functorial graph
   isomorphisms `SimpleGraph.completeIncidenceGraphCongr` along equivalences `V ≃ W`, $K_{2, 2}$-
   and $C_4$-freeness, and exact vertex degrees (`2` on the left, `Fintype.card V - 1` on the right)
   and edge count `2 * (Fintype.card V).choose 2`.
2. **Reiman's exact Zarankiewicz theorem**: the general linear-plus-binomial bound
   `#G.edgeFinset ≤ Fintype.card S + (Fintype.card W).choose 2` for $K_{2, 2}$-free bipartite
   subgraphs `G ≤ completeBipartiteGraph S W`, Reiman's exact equalities
   `zarankiewicz (n.choose 2) n 2 2 = 2 * n.choose 2` and
   `zarankiewicz ((q + 1).choose 2) (q + 1) 2 2 = q * (q + 1)`, and the exact excess-row formula
   `zarankiewicz m n 2 2 = m + n.choose 2` for `1 ≤ n` and `n.choose 2 ≤ m`.
3. **Extremal uniqueness and sharpness witnesses**: every $K_{2, 2}$-free bipartite graph
   `G ≤ completeBipartiteGraph S W` with `Fintype.card S = (Fintype.card W).choose 2` and
   `#G.edgeFinset = 2 * (Fintype.card W).choose 2` admits a bijection `eL : S ≃ CompleteEdge W`
   identifying `G`-neighborhoods with unordered pairs and inducing a part-preserving isomorphism
   `G ≃g completeIncidenceGraph W`, complemented by concrete benchmark evaluations and sharpness
   counterexamples.

## Main declarations

- `SimpleGraph.CompleteEdge`, `SimpleGraph.card_completeEdge`, `SimpleGraph.completeEdgeCongr`
- `SimpleGraph.completeIncidenceGraph`, `SimpleGraph.completeIncidenceGraph_def`,
  `SimpleGraph.instDecidableRelCompleteIncidenceGraphAdj`,
  `SimpleGraph.completeIncidenceGraph_adj_inl_inr`,
  `SimpleGraph.completeIncidenceGraph_adj_inr_inl`,
  `SimpleGraph.completeIncidenceGraph_adj_inl_inl`,
  `SimpleGraph.completeIncidenceGraph_adj_inr_inr`,
  `SimpleGraph.completeIncidenceGraph_le_completeBipartiteGraph`
- `SimpleGraph.completeIncidenceGraphCongr`,
  `SimpleGraph.completeIncidenceGraphCongr_apply_inl`,
  `SimpleGraph.completeIncidenceGraphCongr_apply_inr`,
  `SimpleGraph.completeIncidenceGraphCongr_symm_apply_inl`,
  `SimpleGraph.completeIncidenceGraphCongr_symm_apply_inr`
- `SimpleGraph.free_completeBipartiteGraph_two_two_completeIncidenceGraph`,
  `SimpleGraph.free_cycleGraph_four_completeIncidenceGraph`
- `SimpleGraph.degree_completeIncidenceGraph_inl`,
  `SimpleGraph.degree_completeIncidenceGraph_inr`,
  `SimpleGraph.card_edgeFinset_completeIncidenceGraph`
- `SimpleGraph.card_edgeFinset_le_card_add_choose_two_of_free_completeBipartiteGraph_two_two`,
  `SimpleGraph.zarankiewicz_choose_two_two_two`,
  `SimpleGraph.zarankiewicz_choose_two_succ_two_two`,
  `SimpleGraph.zarankiewicz_eq_add_choose_two`
- `SimpleGraph.exists_equiv_completeEdge_of_card_edgeFinset_eq`,
  `SimpleGraph.nonempty_iso_completeIncidenceGraph_of_card_edgeFinset_eq`
- `SimpleGraph.zarankiewicz_ten_five`, `SimpleGraph.zarankiewicz_one_three_two_two`,
  `SimpleGraph.zarankiewicz_one_three_two_two_ne`, `SimpleGraph.zarankiewicz_one_zero_two_two_ne`,
  `SimpleGraph.not_zarankiewicz_mono_left_zero`

## References

- I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. **9** (1958),
  269–273.
* Hanxin Liu, Yisheng Song, *New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks*,
  arXiv:2609.07227 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Complete-Graph Incidence Bipartite Graphs -/

section CompleteIncidenceGraph

/-- The type of $2$-element subsets (non-diagonal unordered pairs) of a vertex type `V`, modeling
the edge set $\binom{V}{2}$ of the complete graph on `V`. -/
abbrev CompleteEdge (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- On a finite type `V`, there are `(Fintype.card V).choose 2` non-diagonal unordered pairs in
`CompleteEdge V`. -/
theorem card_completeEdge (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (CompleteEdge V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- Equivalence between `CompleteEdge V` and `CompleteEdge W` induced by an equivalence `f : V ≃ W`
via `Sym2.map`. -/
@[expose] def completeEdgeCongr {V W : Type*} (f : V ≃ W) : CompleteEdge V ≃ CompleteEdge W where
  toFun e := ⟨e.val.map f, (Sym2.isDiag_map f.injective).not.mpr e.property⟩
  invFun e := ⟨e.val.map f.symm, (Sym2.isDiag_map f.symm.injective).not.mpr e.property⟩
  left_inv e := Subtype.ext <| by simp [Sym2.map_map]
  right_inv e := Subtype.ext <| by simp [Sym2.map_map]

@[simp, grind =]
theorem coe_completeEdgeCongr_apply {V W : Type*} (f : V ≃ W) (e : CompleteEdge V) :
    (completeEdgeCongr f e).val = e.val.map f :=
  rfl

@[simp, grind =]
theorem coe_completeEdgeCongr_symm_apply {V W : Type*} (f : V ≃ W) (e : CompleteEdge W) :
    ((completeEdgeCongr f).symm e).val = e.val.map f.symm :=
  rfl

/-- The complete-graph incidence bipartite graph $I(K_V)$ on `CompleteEdge V ⊕ V`, in which a left
vertex `Sum.inl e` (`e : CompleteEdge V`) and a right vertex `Sum.inr v` (`v : V`) are adjacent if
and only if `v ∈ e.1`, with no edges inside either part. -/
@[expose] def completeIncidenceGraph (V : Type*) : SimpleGraph (CompleteEdge V ⊕ V) where
  Adj x y :=
    match x, y with
    | .inl e, .inr v => v ∈ e.val
    | .inr v, .inl e => v ∈ e.val
    | _, _ => False
  symm := ⟨by rintro (e | v) (e' | v') h <;> exact h⟩
  loopless := ⟨by rintro (e | v) h <;> exact h⟩

/-- Definitional unfolding of `SimpleGraph.completeIncidenceGraph`. -/
theorem completeIncidenceGraph_def (V : Type*) :
    completeIncidenceGraph V = {
      Adj x y :=
        match x, y with
        | .inl e, .inr v => v ∈ e.val
        | .inr v, .inl e => v ∈ e.val
        | _, _ => False
      symm := ⟨by rintro (e | v) (e' | v') h <;> exact h⟩
      loopless := ⟨by rintro (e | v) h <;> exact h⟩
    } :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.completeIncidenceGraph` when `V` has decidable
equality. -/
instance instDecidableRelCompleteIncidenceGraphAdj (V : Type*) [DecidableEq V] :
    DecidableRel (completeIncidenceGraph V).Adj
  | .inl e, .inr v => inferInstanceAs (Decidable (v ∈ e.val))
  | .inr v, .inl e => inferInstanceAs (Decidable (v ∈ e.val))
  | .inl _, .inl _ => instDecidableFalse
  | .inr _, .inr _ => instDecidableFalse

@[simp, grind =]
theorem completeIncidenceGraph_adj_inl_inr {V : Type*} (e : CompleteEdge V) (v : V) :
    (completeIncidenceGraph V).Adj (Sum.inl e) (Sum.inr v) ↔ v ∈ e.val :=
  Iff.rfl

@[simp, grind =]
theorem completeIncidenceGraph_adj_inr_inl {V : Type*} (v : V) (e : CompleteEdge V) :
    (completeIncidenceGraph V).Adj (Sum.inr v) (Sum.inl e) ↔ v ∈ e.val :=
  Iff.rfl

@[simp]
theorem completeIncidenceGraph_adj_inl_inl {V : Type*} (e₁ e₂ : CompleteEdge V) :
    ¬(completeIncidenceGraph V).Adj (Sum.inl e₁) (Sum.inl e₂) :=
  not_false

@[simp]
theorem completeIncidenceGraph_adj_inr_inr {V : Type*} (v₁ v₂ : V) :
    ¬(completeIncidenceGraph V).Adj (Sum.inr v₁) (Sum.inr v₂) :=
  not_false

/-- The complete-graph incidence graph `completeIncidenceGraph V` is a bipartite subgraph of
`completeBipartiteGraph (CompleteEdge V) V`. -/
theorem completeIncidenceGraph_le_completeBipartiteGraph (V : Type*) :
    completeIncidenceGraph V ≤ completeBipartiteGraph (CompleteEdge V) V := by
  rintro (e | v) (e' | v') h <;> simp [completeBipartiteGraph_adj] at h ⊢

/-- Functorial part-preserving graph isomorphism between `completeIncidenceGraph V` and
`completeIncidenceGraph W` induced by an equivalence `f : V ≃ W`. -/
@[expose] def completeIncidenceGraphCongr {V W : Type*} (f : V ≃ W) :
    completeIncidenceGraph V ≃g completeIncidenceGraph W where
  toEquiv := (completeEdgeCongr f).sumCongr f
  map_rel_iff' {x y} := by
    cases x with
    | inl e =>
      cases y with
      | inl e' => simp
      | inr v =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          completeIncidenceGraph_adj_inl_inr, coe_completeEdgeCongr_apply, Sym2.mem_map]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ f.injective huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    | inr v =>
      cases y with
      | inl e =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          completeIncidenceGraph_adj_inr_inl, coe_completeEdgeCongr_apply, Sym2.mem_map]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ f.injective huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
      | inr v' => simp

@[simp, grind =]
theorem completeIncidenceGraphCongr_apply_inl {V W : Type*} (f : V ≃ W) (e : CompleteEdge V) :
    completeIncidenceGraphCongr f (Sum.inl e) = Sum.inl (completeEdgeCongr f e) :=
  rfl

@[simp, grind =]
theorem completeIncidenceGraphCongr_apply_inr {V W : Type*} (f : V ≃ W) (v : V) :
    completeIncidenceGraphCongr f (Sum.inr v) = Sum.inr (f v) :=
  rfl

@[simp, grind =]
theorem completeIncidenceGraphCongr_symm_apply_inl {V W : Type*} (f : V ≃ W)
    (e : CompleteEdge W) :
    (completeIncidenceGraphCongr f).symm (Sum.inl e) = Sum.inl ((completeEdgeCongr f).symm e) :=
  rfl

@[simp, grind =]
theorem completeIncidenceGraphCongr_symm_apply_inr {V W : Type*} (f : V ≃ W) (w : W) :
    (completeIncidenceGraphCongr f).symm (Sum.inr w) = Sum.inr (f.symm w) :=
  rfl

/-- For every vertex type `V`, the complete-graph incidence bipartite graph
`completeIncidenceGraph V` is $K_{2, 2}$-free. -/
theorem free_completeBipartiteGraph_two_two_completeIncidenceGraph (V : Type*) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (completeIncidenceGraph V) := by
  intro hcont
  obtain ⟨e₁, e₂, v₁, v₂, he, hv, h11, h12, h21, h22⟩ :=
    exists_rect_of_k22_isContained (completeIncidenceGraph_le_completeBipartiteGraph V) hcont
  simp only [completeIncidenceGraph_adj_inl_inr] at h11 h12 h21 h22
  exact he (Subtype.ext (Sym2.eq_of_ne_mem hv h11 h12 h21 h22))

/-- For every vertex type `V`, the complete-graph incidence bipartite graph
`completeIncidenceGraph V` is $C_4$-free. -/
theorem free_cycleGraph_four_completeIncidenceGraph (V : Type*) :
    (cycleGraph 4).Free (completeIncidenceGraph V) :=
  free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two.mpr
    (free_completeBipartiteGraph_two_two_completeIncidenceGraph V)

/-- Every left vertex `Sum.inl e` (`e : CompleteEdge V`) in `completeIncidenceGraph V` has degree
`2`. -/
theorem degree_completeIncidenceGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (e : CompleteEdge V) :
    (completeIncidenceGraph V).degree (Sum.inl e) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeIncidenceGraph V).neighborFinset (Sum.inl e) =
      e.val.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl e' => simp
    | inr v => simp
  rw [hnb, Finset.card_map]
  exact Sym2.card_toFinset_of_not_isDiag e.val e.property

/-- Every right vertex `Sum.inr v` (`v : V`) in `completeIncidenceGraph V` has degree
`Fintype.card V - 1`. -/
theorem degree_completeIncidenceGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (completeIncidenceGraph V).degree (Sum.inr v) = Fintype.card V - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeIncidenceGraph V).neighborFinset (Sum.inr v) =
      (Finset.univ.filter fun e : CompleteEdge V ↦ v ∈ e.val).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    cases x with
    | inl e => simp
    | inr v' => simp
  rw [hnb, Finset.card_map]
  have hbij : #(Finset.univ.filter fun e : CompleteEdge V ↦ v ∈ e.val) =
      #(Finset.univ.erase v) := by
    refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun u hu ↦ ?_)
    · exact Finset.mem_erase.mpr
        ⟨Sym2.other_ne e.property (Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
    · apply Subtype.ext
      rw [← Sym2.other_spec (Finset.mem_filter.mp he₁).2,
        ← Sym2.other_spec (Finset.mem_filter.mp he₂).2, h]
    · have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      let e : CompleteEdge V := ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr huv.symm⟩
      have hv : v ∈ e.val := Sym2.mem_mk_left v u
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
      have hspec : s(v, Sym2.Mem.other hv) = s(v, u) := Sym2.other_spec hv
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨rfl, _⟩
      · exact h2
      · exact absurd rfl huv
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- For any finite vertex type `V`, `completeIncidenceGraph V` has `2 * (Fintype.card V).choose 2`
edges. -/
theorem card_edgeFinset_completeIncidenceGraph (V : Type*) [Fintype V] [DecidableEq V] :
    #(completeIncidenceGraph V).edgeFinset = 2 * (Fintype.card V).choose 2 := by
  rw [← sum_degree_inl_eq_card_edgeFinset (completeIncidenceGraph_le_completeBipartiteGraph V)]
  simp_rw [degree_completeIncidenceGraph_inl]
  rw [Finset.sum_const, Finset.card_univ, card_completeEdge, smul_eq_mul, mul_comm]

end CompleteIncidenceGraph

/-! ### 2. Reiman's Exact Zarankiewicz Equality and Excess-Row Generalization -/

section ReimanExact

private lemma two_mul_choose_two (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd

private lemma le_one_add_choose_two (d : ℕ) : d ≤ 1 + d.choose 2 := by
  have h2 := two_mul_choose_two d
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel] at h2
    nlinarith

private lemma eq_one_add_choose_two_iff {d : ℕ} :
    d = 1 + d.choose 2 ↔ d = 1 ∨ d = 2 := by
  have h2 := two_mul_choose_two d
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel] at h2
    constructor
    · intro h
      have hsq : k * (k - 1) = 0 := by
        cases k with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          nlinarith
      cases k with
      | zero => left; rfl
      | succ m =>
        rw [Nat.add_sub_cancel, mul_eq_zero] at hsq
        rcases hsq with hm | hm
        · omega
        · right; omega
    · rintro (h | h)
      · obtain rfl : k = 0 := by omega
        decide
      · obtain rfl : k = 1 := by omega
        decide

/-- Linear-plus-binomial upper bound for any $K_{2, 2}$-free bipartite graph
`G ≤ completeBipartiteGraph S W`:
`#G.edgeFinset ≤ Fintype.card S + (Fintype.card W).choose 2`. -/
theorem card_edgeFinset_le_card_add_choose_two_of_free_completeBipartiteGraph_two_two
    {S W : Type*} [Fintype S] [Fintype W] {G : SimpleGraph (S ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph S W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    #G.edgeFinset ≤ Fintype.card S + (Fintype.card W).choose 2 := by
  have hstar : ∑ s : S, (G.degree (Sum.inl s)).choose 2 ≤ (Fintype.card W).choose 2 := by
    simpa using sum_choose_degree_inl_le_of_free_completeBipartiteGraph hG hfree
  calc
    #G.edgeFinset = ∑ s : S, G.degree (Sum.inl s) :=
      (sum_degree_inl_eq_card_edgeFinset hG).symm
    _ ≤ ∑ s : S, (1 + (G.degree (Sum.inl s)).choose 2) :=
      Finset.sum_le_sum fun s _ ↦ le_one_add_choose_two (G.degree (Sum.inl s))
    _ = Fintype.card S + ∑ s : S, (G.degree (Sum.inl s)).choose 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ Fintype.card S + (Fintype.card W).choose 2 :=
      Nat.add_le_add_left hstar (Fintype.card S)

/-- Reiman's exact Zarankiewicz equality at $m = \binom{n}{2}$:
`zarankiewicz (n.choose 2) n 2 2 = 2 * n.choose 2` for every `n : ℕ`. -/
theorem zarankiewicz_choose_two_two_two (n : ℕ) :
    zarankiewicz (n.choose 2) n 2 2 = 2 * n.choose 2 := by
  apply le_antisymm
  · rw [zarankiewicz_le_iff (Fintype.card_fin (n.choose 2)) (Fintype.card_fin n)
      (Fintype.card_fin 2) (Fintype.card_fin 2)]
    intro G _ hG hfree
    have hle := card_edgeFinset_le_card_add_choose_two_of_free_completeBipartiteGraph_two_two
      hG hfree
    simp only [Fintype.card_fin] at hle
    omega
  · by_cases hc : n.choose 2 = 0
    · simp [hc]
    · have hpos : 0 < 2 * n.choose 2 := by omega
      have hlt : 2 * n.choose 2 - 1 < zarankiewicz (n.choose 2) n 2 2 := by
        have hm : Fintype.card (CompleteEdge (Fin n)) = n.choose 2 := by
          simpa using card_completeEdge (Fin n)
        rw [lt_zarankiewicz_iff hm (Fintype.card_fin n) (Fintype.card_fin 2) (Fintype.card_fin 2)]
        refine ⟨completeIncidenceGraph (Fin n), inferInstance,
          completeIncidenceGraph_le_completeBipartiteGraph (Fin n),
          free_completeBipartiteGraph_two_two_completeIncidenceGraph (Fin n), ?_⟩
        rw [card_edgeFinset_completeIncidenceGraph (Fin n), Fintype.card_fin]
        omega
      omega

/-- Equivalent `q + 1` formulation of Reiman's exact Zarankiewicz equality:
`zarankiewicz ((q + 1).choose 2) (q + 1) 2 2 = q * (q + 1)` for every `q : ℕ`. -/
theorem zarankiewicz_choose_two_succ_two_two (q : ℕ) :
    zarankiewicz ((q + 1).choose 2) (q + 1) 2 2 = q * (q + 1) := by
  rw [zarankiewicz_choose_two_two_two, two_mul_choose_two, Nat.add_sub_cancel, mul_comm]

/-- Exact excess-row Zarankiewicz formula above the Reiman threshold: for all `1 ≤ n` and
`n.choose 2 ≤ m`, `zarankiewicz m n 2 2 = m + n.choose 2`. -/
theorem zarankiewicz_eq_add_choose_two {m n : ℕ} (hn : 1 ≤ n) (hm : n.choose 2 ≤ m) :
    zarankiewicz m n 2 2 = m + n.choose 2 := by
  apply le_antisymm
  · rw [zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin 2) (Fintype.card_fin 2)]
    intro G _ hG hfree
    simpa only [Fintype.card_fin] using
      card_edgeFinset_le_card_add_choose_two_of_free_completeBipartiteGraph_two_two hG hfree
  · by_cases hzero : m + n.choose 2 = 0
    · omega
    · have hlt : m + n.choose 2 - 1 < zarankiewicz m n 2 2 := by
        let L := CompleteEdge (Fin n) ⊕ Fin (m - n.choose 2)
        have hL : Fintype.card L = m := by
          simp only [L, Fintype.card_sum, card_completeEdge, Fintype.card_fin]
          omega
        rw [lt_zarankiewicz_iff hL (Fintype.card_fin n) (Fintype.card_fin 2) (Fintype.card_fin 2)]
        let v₀ : Fin n := ⟨0, hn⟩
        let H : SimpleGraph (L ⊕ Fin n) := {
          Adj x y :=
            match x, y with
            | .inl (.inl e), .inr v => v ∈ e.val
            | .inr v, .inl (.inl e) => v ∈ e.val
            | .inl (.inr _), .inr v => v = v₀
            | .inr v, .inl (.inr _) => v = v₀
            | _, _ => False
          symm := ⟨by
            rintro ((e | i) | v) ((e' | i') | v') h <;> exact h⟩
          loopless := ⟨by
            rintro ((e | i) | v) h <;> exact h⟩
        }
        let _ : DecidableRel H.Adj := fun x y ↦ by
          rcases x with (e | i) | v <;> rcases y with (e' | i') | v' <;>
            dsimp [H] <;> infer_instance
        have hH : H ≤ completeBipartiteGraph L (Fin n) := by
          rintro (x | v) (x' | v') h <;> simp [H, completeBipartiteGraph_adj] at h ⊢
        refine ⟨H, inferInstance, hH, ?_, ?_⟩
        · intro hcont
          obtain ⟨x₁, x₂, w₁, w₂, hx, hw, h11, h12, h21, h22⟩ :=
            exists_rect_of_k22_isContained hH hcont
          cases x₁ with
          | inr i =>
            dsimp [H] at h11 h12
            exact hw (h11.trans h12.symm)
          | inl e₁ =>
            cases x₂ with
            | inr j =>
              dsimp [H] at h21 h22
              exact hw (h21.trans h22.symm)
            | inl e₂ =>
              dsimp [H] at h11 h12 h21 h22
              have he : e₁ = e₂ := Subtype.ext (Sym2.eq_of_ne_mem hw h11 h12 h21 h22)
              exact hx (congrArg Sum.inl he)
        · have hdeg_e : ∀ e : CompleteEdge (Fin n), H.degree (Sum.inl (Sum.inl e)) = 2 := by
            intro e
            rw [← H.card_neighborFinset_eq_degree]
            have hnb : H.neighborFinset (Sum.inl (Sum.inl e)) =
                e.val.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext z
              rcases z with (e' | i) | v <;> simp [H]
            rw [hnb, Finset.card_map]
            exact Sym2.card_toFinset_of_not_isDiag e.val e.property
          have hdeg_i : ∀ i : Fin (m - n.choose 2), H.degree (Sum.inl (Sum.inr i)) = 1 := by
            intro i
            rw [← H.card_neighborFinset_eq_degree]
            have hnb : H.neighborFinset (Sum.inl (Sum.inr i)) = {Sum.inr v₀} := by
              ext z
              rcases z with (e' | j) | v <;> simp [H]
            rw [hnb, Finset.card_singleton]
          have hcard_H : #H.edgeFinset = m + n.choose 2 := by
            rw [← sum_degree_inl_eq_card_edgeFinset hH, Fintype.sum_sum_type]
            simp_rw [hdeg_e, hdeg_i]
            simp only [Finset.sum_const, Finset.card_univ, card_completeEdge, Fintype.card_fin,
              smul_eq_mul, mul_one]
            omega
          omega
      omega

end ReimanExact

/-! ### 3. Extremal Uniqueness of the Complete-Graph Incidence Graph -/

section ExtremalUniqueness

/-- Part-preserving extremal uniqueness for Reiman's Zarankiewicz bound: if
`Fintype.card S = (Fintype.card W).choose 2` and `G ≤ completeBipartiteGraph S W` is $K_{2, 2}$-free
with `#G.edgeFinset = 2 * (Fintype.card W).choose 2`, then there exists an equivalence
`eL : S ≃ CompleteEdge W` such that `G.Adj (Sum.inl s) (Sum.inr w) ↔ w ∈ (eL s).1` for all `s : S`
and `w : W`. -/
theorem exists_equiv_completeEdge_of_card_edgeFinset_eq
    {S W : Type*} [Fintype S] [Fintype W]
    {G : SimpleGraph (S ⊕ W)} [DecidableRel G.Adj]
    (hS : Fintype.card S = (Fintype.card W).choose 2)
    (hG : G ≤ completeBipartiteGraph S W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G)
    (hcard : #G.edgeFinset = 2 * (Fintype.card W).choose 2) :
    ∃ eL : S ≃ CompleteEdge W, ∀ (s : S) (w : W),
      G.Adj (Sum.inl s) (Sum.inr w) ↔ w ∈ (eL s).val := by
  classical
  have hsum_deg : ∑ s : S, G.degree (Sum.inl s) = 2 * (Fintype.card W).choose 2 := by
    rw [sum_degree_inl_eq_card_edgeFinset hG, hcard]
  have hstar : ∑ s : S, (G.degree (Sum.inl s)).choose 2 ≤ (Fintype.card W).choose 2 := by
    simpa using sum_choose_degree_inl_le_of_free_completeBipartiteGraph hG hfree
  have hsum_eq :
      ∑ s : S, G.degree (Sum.inl s) = ∑ s : S, (1 + (G.degree (Sum.inl s)).choose 2) := by
    apply le_antisymm
    · exact Finset.sum_le_sum fun s _ ↦ le_one_add_choose_two (G.degree (Sum.inl s))
    · calc
        ∑ s : S, (1 + (G.degree (Sum.inl s)).choose 2)
          = Fintype.card S + ∑ s : S, (G.degree (Sum.inl s)).choose 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ (Fintype.card W).choose 2 + (Fintype.card W).choose 2 :=
            Nat.add_le_add (le_of_eq hS) hstar
        _ = 2 * (Fintype.card W).choose 2 := by omega
        _ = ∑ s : S, G.degree (Sum.inl s) := hsum_deg.symm
  have hdeg_le_two : ∀ s : S, G.degree (Sum.inl s) ≤ 2 := by
    intro s
    have heq := (Finset.sum_eq_sum_iff_of_le
      (fun x _ ↦ le_one_add_choose_two (G.degree (Sum.inl x)))).mp hsum_eq s (Finset.mem_univ s)
    rcases eq_one_add_choose_two_iff.mp heq with h1 | h2 <;> omega
  have hdeg_eq_two : ∀ s : S, G.degree (Sum.inl s) = 2 := by
    have hsum_two : ∑ s : S, G.degree (Sum.inl s) = ∑ _s : S, 2 := by
      rw [hsum_deg, Finset.sum_const, Finset.card_univ, hS, smul_eq_mul, mul_comm]
    intro s
    exact (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hdeg_le_two x)).mp hsum_two s (Finset.mem_univ s)
  let N : S → Finset W := fun s ↦ Finset.univ.filter fun w : W ↦ G.Adj (Sum.inl s) (Sum.inr w)
  have hN_card : ∀ s : S, #(N s) = 2 := by
    intro s
    have hnb : G.neighborFinset (Sum.inl s) = (N s).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl s' =>
        simp only [mem_neighborFinset, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
          and_false, exists_false, iff_false]
        intro hadj
        have hcomp := hG hadj
        simp [completeBipartiteGraph_adj] at hcomp
      | inr w =>
        simp [N]
    have h := G.card_neighborFinset_eq_degree (v := Sum.inl s)
    rw [hnb, Finset.card_map, hdeg_eq_two s] at h
    exact h
  have hpair : ∀ s : S, ∃ e : CompleteEdge W, ∀ w : W,
      G.Adj (Sum.inl s) (Sum.inr w) ↔ w ∈ e.val := by
    intro s
    obtain ⟨w₁, w₂, hw, hNs⟩ := Finset.card_eq_two.mp (hN_card s)
    refine ⟨⟨s(w₁, w₂), Sym2.mk_isDiag_iff.not.mpr hw⟩, fun w ↦ ?_⟩
    have hmem : G.Adj (Sum.inl s) (Sum.inr w) ↔ w ∈ N s := by
      simp [N]
    rw [hmem, hNs, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
  choose f hf using hpair
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hs
    by_contra hne
    obtain ⟨⟨w₁, w₂⟩, hrep⟩ := Quot.exists_rep (f s₁).val
    have hw_ne : w₁ ≠ w₂ := by
      intro h
      exact (f s₁).property (hrep ▸ Sym2.mk_isDiag_iff.mpr h)
    have hm11 : w₁ ∈ (f s₁).val := by rw [← hrep]; exact Sym2.mem_mk_left w₁ w₂
    have hm12 : w₂ ∈ (f s₁).val := by rw [← hrep]; exact Sym2.mem_mk_right w₁ w₂
    have hm21 : w₁ ∈ (f s₂).val := hs ▸ hm11
    have hm22 : w₂ ∈ (f s₂).val := hs ▸ hm12
    apply hfree
    rw [completeBipartiteGraph_isContained_iff]
    refine ⟨{Sum.inl s₁, Sum.inl s₂}, {Sum.inr w₁, Sum.inr w₂}, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin, Finset.card_pair (fun h ↦ hne (Sum.inl.inj h))]
    · rw [Fintype.card_fin, Finset.card_pair (fun h ↦ hw_ne (Sum.inr.inj h))]
    · intro x hx y hy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hf s₁ w₁).mpr hm11
      · exact (hf s₁ w₂).mpr hm12
      · exact (hf s₂ w₁).mpr hm21
      · exact (hf s₂ w₂).mpr hm22
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, hS.trans (card_completeEdge W).symm⟩
  exact ⟨Equiv.ofBijective f hbij, fun s w ↦ hf s w⟩

/-- Extremal isomorphism corollary of Reiman's Zarankiewicz bound: any $K_{2, 2}$-free bipartite
graph `G ≤ completeBipartiteGraph S W` with `Fintype.card S = (Fintype.card W).choose 2` and
`#G.edgeFinset = 2 * (Fintype.card W).choose 2` is isomorphic to `completeIncidenceGraph W`. -/
theorem nonempty_iso_completeIncidenceGraph_of_card_edgeFinset_eq
    {S W : Type*} [Fintype S] [Fintype W]
    {G : SimpleGraph (S ⊕ W)} [DecidableRel G.Adj]
    (hS : Fintype.card S = (Fintype.card W).choose 2)
    (hG : G ≤ completeBipartiteGraph S W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G)
    (hcard : #G.edgeFinset = 2 * (Fintype.card W).choose 2) :
    Nonempty (G ≃g completeIncidenceGraph W) := by
  obtain ⟨eL, heL⟩ := exists_equiv_completeEdge_of_card_edgeFinset_eq hS hG hfree hcard
  refine ⟨{
    toEquiv := Equiv.sumCongr eL (Equiv.refl W)
    map_rel_iff' := fun {x y} ↦ by
      cases x with
      | inl s₁ =>
        cases y with
        | inl s₂ =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, completeIncidenceGraph_adj_inl_inl,
            false_iff]
          intro hadj
          have hcomp := hG hadj
          simp [completeBipartiteGraph_adj] at hcomp
        | inr w =>
          simpa using (heL s₁ w).symm
      | inr w₁ =>
        cases y with
        | inl s =>
          simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
            completeIncidenceGraph_adj_inr_inl, adj_comm]
          exact (heL s w₁).symm
        | inr w₂ =>
          simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr,
            completeIncidenceGraph_adj_inr_inr, false_iff]
          intro hadj
          have hcomp := hG hadj
          simp [completeBipartiteGraph_adj] at hcomp
  }⟩

end ExtremalUniqueness

/-! ### 4. Concrete Benchmarks and Hypothesis-Sharpness Witnesses -/

section Benchmarks

/-- Concrete evaluation at `n = 5`: `zarankiewicz 10 5 2 2 = 20`, attained uniquely up to
isomorphism by `completeIncidenceGraph (Fin 5)`. -/
theorem zarankiewicz_ten_five : zarankiewicz 10 5 2 2 = 20 := by
  have h10 : (10 : ℕ) = (5 : ℕ).choose 2 := by decide
  rw [h10, zarankiewicz_choose_two_two_two]
  decide

/-- Exact evaluation below the Reiman threshold at `(m, n) = (1, 3)`: `zarankiewicz 1 3 2 2 = 3`. -/
theorem zarankiewicz_one_three_two_two : zarankiewicz 1 3 2 2 = 3 := by
  rw [zarankiewicz_comm, zarankiewicz_eq_add_choose_two (by decide) (by decide)]
  decide

/-- Sharpness of the threshold hypothesis `n.choose 2 ≤ m` in `zarankiewicz_eq_add_choose_two`: at
`m = 1 < 3 = (3 : ℕ).choose 2`, `zarankiewicz 1 3 2 2 ≠ 1 + (3 : ℕ).choose 2`. -/
theorem zarankiewicz_one_three_two_two_ne :
    zarankiewicz 1 3 2 2 ≠ 1 + (3 : ℕ).choose 2 := by
  rw [zarankiewicz_one_three_two_two]
  decide

/-- Sharpness of the positivity hypothesis `1 ≤ n` in `zarankiewicz_eq_add_choose_two`: at `m = 1`
and `n = 0`, `(0 : ℕ).choose 2 ≤ 1` holds while `zarankiewicz 1 0 2 2 ≠ 1 + (0 : ℕ).choose 2`. -/
theorem zarankiewicz_one_zero_two_two_ne :
    zarankiewicz 1 0 2 2 ≠ 1 + (0 : ℕ).choose 2 := by
  have hz0 : zarankiewicz 1 0 2 2 = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [zarankiewicz_le_iff (Fintype.card_fin 1) (Fintype.card_fin 0)
      (Fintype.card_fin 2) (Fintype.card_fin 2)]
    intro G _ hG _
    rw [← sum_degree_inr_eq_card_edgeFinset hG]
    simp
  rw [hz0]
  decide

/-- Sharpness of `1 ≤ s` in `zarankiewicz_mono_left`: at `s = 0` and `t = 3`, `K_{0, 3}` is the
edgeless $3$-vertex graph, so `zarankiewicz 1 1 0 3 = 1` while `zarankiewicz 2 1 0 3 = 0`. -/
theorem not_zarankiewicz_mono_left_zero :
    ¬(zarankiewicz 1 1 0 3 ≤ zarankiewicz 2 1 0 3) := by
  have h1 : 0 < zarankiewicz 1 1 0 3 := by
    rw [lt_zarankiewicz_iff (Fintype.card_fin 1) (Fintype.card_fin 1)
      (Fintype.card_fin 0) (Fintype.card_fin 3)]
    let G : SimpleGraph (Fin 1 ⊕ Fin 1) := completeBipartiteGraph (Fin 1) (Fin 1)
    let _ : DecidableRel G.Adj := fun x y ↦ by
      cases x <;> cases y <;> simp only [G, completeBipartiteGraph_adj] <;> infer_instance
    refine ⟨G, inferInstance, le_rfl, ?_, ?_⟩
    · rintro ⟨c⟩
      have hcard := Fintype.card_le_of_injective c c.injective
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      omega
    · have hdeg : G.degree (Sum.inl 0) = 1 := by
        rw [← G.card_neighborFinset_eq_degree]
        have hnb : G.neighborFinset (Sum.inl 0) = {Sum.inr 0} := by
          ext x
          rcases x with i | i <;> fin_cases i <;> simp [G]
        rw [hnb, Finset.card_singleton]
      rw [← sum_degree_inl_eq_card_edgeFinset (le_rfl : G ≤ _), Fin.sum_univ_one, hdeg]
      omega
  have h2 : zarankiewicz 2 1 0 3 = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [zarankiewicz_le_iff (Fintype.card_fin 2) (Fintype.card_fin 1)
      (Fintype.card_fin 0) (Fintype.card_fin 3)]
    intro G _ _ hfree
    exfalso
    apply hfree
    let f : Fin 0 ⊕ Fin 3 → Fin 2 ⊕ Fin 1
      | .inl i => Fin.elim0 i
      | .inr 0 => .inl 0
      | .inr 1 => .inl 1
      | .inr 2 => .inr 0
    have hf : Function.Injective f := by
      intro x y hxy
      rcases x with i | j <;> [exact Fin.elim0 i; skip]
      rcases y with i | k <;> [exact Fin.elim0 i; skip]
      fin_cases j <;> fin_cases k <;> simp [f] at hxy ⊢
    refine ⟨⟨⟨f, fun {x y} hadj ↦ ?_⟩, hf⟩⟩
    rcases x with i | j <;> [exact Fin.elim0 i; skip]
    rcases y with i | k <;> [exact Fin.elim0 i; skip]
    simp [completeBipartiteGraph_adj] at hadj
  omega

end Benchmarks

end SimpleGraph
