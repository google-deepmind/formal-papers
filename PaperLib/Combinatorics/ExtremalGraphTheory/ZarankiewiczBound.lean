module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Asymmetric Zarankiewicz Bounds, Rectangle-Free Relations, and Sidon Subsets of Sumsets

This module develops reusable Layer 3 extremal graph theory for asymmetric bipartite
Kővári–Sós–Turán / Zarankiewicz upper bounds, rectangle-free subsets of finite Cartesian products,
and Sidon subsets of finite product sets and sumsets:

1. **Bipartite handshaking, symmetry, monotonicity, and star counting**: degree-sum identities for
   bipartite subgraphs `G ≤ completeBipartiteGraph V W`, symmetry
   `zarankiewicz m n s t = zarankiewicz n m t s`, part-size monotonicity
   `zarankiewicz_mono`, `zarankiewicz_mono_left`, `zarankiewicz_mono_right` for `1 ≤ s`, `1 ≤ t`,
   and the star-counting bound
   `∑ w : W, (G.degree (Sum.inr w)).choose s ≤ (t - 1) * (Fintype.card V).choose s` for
   $K_{s, t}$-free bipartite graphs.
2. **General asymmetric Kővári–Sós–Turán bounds**: for all `1 ≤ s`, `1 ≤ t` and every
   $K_{s, t}$-free bipartite graph `G ≤ completeBipartiteGraph V W`,
   `#G.edgeFinset ≤ (t - 1)^{1/s} |V| |W|^{1 - 1/s} + (s - 1) |W|`, together with the matching
   bound on `SimpleGraph.zarankiewicz m n s t`.
3. **Exact `s = 2` quadratic bounds and $K_{2, 2}$ / $C_4$ specializations**: the exact
   natural-number inequality `e^2 ≤ n * e + (t - 1) * n * m * (m - 1)`, the square-root bounds
   `e ≤ √(t - 1) * m * √n + n` and `e ≤ m * √n + n` (for both $K_{2, 2}$-free and $C_4$-free
   bipartite graphs), and exact small Zarankiewicz values `z(m, n, 1, 1) = 0`,
   `z(2, 2, 2, 2) = 3`, and `z(3, 3, 2, 2) = 6`.
4. **Rectangle-free subsets and Sidon subsets of product sets / sumsets**: the predicate
   `Finset.IsRectFree`, its canonical bipartite incidence graph `Finset.bipartiteGraph`, the
   quadratic and square-root cardinality bounds for rectangle-free `E ⊆ B ×ˢ C`, and their
   multiplicative/additive Sidon corollaries for `A' ⊆ B * C` (`A' ⊆ B + C`) in any cancellative
   commutative monoid.

## Main declarations

- `SimpleGraph.completeBipartiteGraphSwapIso`, `SimpleGraph.zarankiewicz_comm`,
  `SimpleGraph.zarankiewicz_mono`, `SimpleGraph.zarankiewicz_mono_left`,
  `SimpleGraph.zarankiewicz_mono_right`
- `SimpleGraph.isBipartiteWith_of_le_completeBipartiteGraph`,
  `SimpleGraph.sum_degree_inl_eq_card_edgeFinset`, `SimpleGraph.sum_degree_inr_eq_card_edgeFinset`
- `SimpleGraph.sum_choose_degree_inr_le_of_free_completeBipartiteGraph`,
  `SimpleGraph.sum_choose_degree_inl_le_of_free_completeBipartiteGraph`
- `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph`, `SimpleGraph.zarankiewicz_le`
- `SimpleGraph.card_edgeFinset_sq_le_of_free_completeBipartiteGraph_two`,
  `SimpleGraph.zarankiewicz_two_sq_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_two`,
  `SimpleGraph.zarankiewicz_two_le`,
  `SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_completeBipartiteGraph_two_two`,
  `SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four`,
  `SimpleGraph.zarankiewicz_two_two_le`, `SimpleGraph.zarankiewicz_two_two_le_swap`
- `SimpleGraph.zarankiewicz_one_one`, `SimpleGraph.exists_inl_inr_of_isCompleteBetween`,
  `SimpleGraph.exists_rect_of_k22_isContained`, `SimpleGraph.zarankiewicz_two_two_two_two`,
  `SimpleGraph.zarankiewicz_three_three_two_two`
- `Finset.IsRectFree`, `Finset.isRectFree_def`, `Finset.isRectFree_iff`,
  `Finset.IsRectFree.instDecidable`, `Finset.IsRectFree.mono`, `Finset.isRectFree_empty`,
  `Finset.isRectFree_singleton`, `Finset.IsRectFree.swap`
- `Finset.bipartiteGraph`, `Finset.bipartiteGraph_def`,
  `Finset.bipartiteGraph_adj_inl_inr`, `Finset.bipartiteGraph_adj_inr_inl`,
  `Finset.bipartiteGraph_adj_inl_inl`, `Finset.bipartiteGraph_adj_inr_inr`,
  `Finset.bipartiteGraph_le_completeBipartiteGraph`,
  `Finset.card_edgeFinset_bipartiteGraph`,
  `Finset.free_completeBipartiteGraph_two_two_bipartiteGraph_iff`
- `Finset.IsRectFree.card_sq_le`, `Finset.IsRectFree.card_le_mul_sqrt_add`,
  `Finset.IsRectFree.card_le_mul_sqrt_add_swap`
- `Finset.card_sq_le_of_isMulSidon_of_subset_mul`, `Finset.card_sq_le_of_isAddSidon_of_subset_add`,
  `Finset.card_le_of_isMulSidon_of_subset_mul`, `Finset.card_le_of_isAddSidon_of_subset_add`,
  `Finset.card_le_of_isMulSidon_of_subset_mul_swap`,
  `Finset.card_le_of_isAddSidon_of_subset_add_swap`
- `Finset.exists_isRectFree_fin_two`, `Finset.exists_not_isRectFree_fin_two`

## References

- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023), §1.4.
* Isabel McGuigan, Katherine Pan, *Bipartite and Euclidean Gallai-Ramsey Theory*,
  arXiv:2410.07634 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Bipartite Handshaking, Symmetry, and Star Counting -/

section BipartiteHandshaking

/-- Explicit graph isomorphism swapping the two vertex parts of a complete bipartite graph. -/
@[expose] def completeBipartiteGraphSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [completeBipartiteGraph_adj]

@[simp, grind =]
theorem completeBipartiteGraphSwapIso_apply_inl (V W : Type*) (v : V) :
    completeBipartiteGraphSwapIso V W (Sum.inl v) = Sum.inr v :=
  rfl

@[simp, grind =]
theorem completeBipartiteGraphSwapIso_apply_inr (V W : Type*) (w : W) :
    completeBipartiteGraphSwapIso V W (Sum.inr w) = Sum.inl w :=
  rfl

private lemma zarankiewicz_le_comm (m n s t : ℕ) :
    zarankiewicz m n s t ≤ zarankiewicz n m t s := by
  classical
  rw [zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t)]
  intro G _ hG hfree
  let e : Fin m ⊕ Fin n ≃ Fin n ⊕ Fin m := Equiv.sumComm (Fin m) (Fin n)
  let G' : SimpleGraph (Fin n ⊕ Fin m) := G.map e
  have hG' : G' ≤ completeBipartiteGraph (Fin n) (Fin m) := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    exact (completeBipartiteGraphSwapIso (Fin m) (Fin n)).map_rel_iff.mpr (hG hab)
  have hfree' : (completeBipartiteGraph (Fin t) (Fin s)).Free G' := by
    rw [← free_congr (completeBipartiteGraphSwapIso (Fin s) (Fin t)) (Iso.map e G)]
    exact hfree
  have hle := (zarankiewicz_le_iff (Fintype.card_fin n) (Fintype.card_fin m)
    (Fintype.card_fin t) (Fintype.card_fin s) (zarankiewicz n m t s)).mp le_rfl hG' hfree'
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    simpa [G'] using (Iso.map e G).card_edgeFinset_eq
  omega

/-- Symmetry of the Zarankiewicz function under swapping both vertex parts and forbidden parts:
`zarankiewicz m n s t = zarankiewicz n m t s`. -/
theorem zarankiewicz_comm (m n s t : ℕ) :
    zarankiewicz m n s t = zarankiewicz n m t s :=
  le_antisymm (zarankiewicz_le_comm m n s t) (zarankiewicz_le_comm n m t s)

/-- Monotonicity of `zarankiewicz m n s t` in the part sizes `m` and `n` whenever `1 ≤ s` and
`1 ≤ t`. (The assumption `1 ≤ s` and `1 ≤ t` is necessary: `K_{0, 3}` has no edges, so
`zarankiewicz 1 1 0 3 = 1` whereas `zarankiewicz 2 2 0 3 = 0`.) -/
theorem zarankiewicz_mono {m₁ m₂ n₁ n₂ s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    zarankiewicz m₁ n₁ s t ≤ zarankiewicz m₂ n₂ s t := by
  classical
  rw [zarankiewicz_le_iff (Fintype.card_fin m₁) (Fintype.card_fin n₁)
    (Fintype.card_fin s) (Fintype.card_fin t)]
  intro G _ hG hfree
  let f : Fin m₁ ⊕ Fin n₁ ↪ Fin m₂ ⊕ Fin n₂ :=
    Function.Embedding.sumMap (Fin.castLEEmb hm) (Fin.castLEEmb hn)
  let G' : SimpleGraph (Fin m₂ ⊕ Fin n₂) := G.map f
  have hG' : G' ≤ completeBipartiteGraph (Fin m₂) (Fin n₂) := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    have hcomp := hG hab
    cases a <;> cases b <;> simp [f, completeBipartiteGraph_adj] at hcomp ⊢
  have hfree' : (completeBipartiteGraph (Fin s) (Fin t)).Free G' := by
    rintro ⟨c⟩
    have himg : ∀ x : Fin s ⊕ Fin t, ∃ u : Fin m₁ ⊕ Fin n₁, f u = c x := by
      intro x
      cases x with
      | inl i =>
        have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl i) (.inr ⟨0, ht⟩) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
      | inr j =>
        have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inr j) (.inl ⟨0, hs⟩) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
    choose g hg using himg
    exact hfree ⟨{
      toHom := {
        toFun := g
        map_rel' := fun {x y} hadj ↦ by
          obtain ⟨_, u, v, huv, hu, hv⟩ := c.toHom.map_adj hadj
          rw [← f.injective (hu.trans (hg x).symm), ← f.injective (hv.trans (hg y).symm)]
          exact huv }
      injective' := fun x y hxy ↦ c.injective (by
        change c x = c y
        change g x = g y at hxy
        rw [← hg x, ← hg y, hxy]) }⟩
  have hle := (zarankiewicz_le_iff (Fintype.card_fin m₂) (Fintype.card_fin n₂)
    (Fintype.card_fin s) (Fintype.card_fin t) (zarankiewicz m₂ n₂ s t)).mp le_rfl hG' hfree'
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    simp [G']
  omega

/-- Monotonicity of `zarankiewicz` in the left part size for positive forbidden part sizes
`1 ≤ s` and `1 ≤ t`. -/
theorem zarankiewicz_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (n : ℕ) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    zarankiewicz m₁ n s t ≤ zarankiewicz m₂ n s t :=
  zarankiewicz_mono hs ht hm le_rfl

/-- Monotonicity of `zarankiewicz` in the right part size for positive forbidden part sizes
`1 ≤ s` and `1 ≤ t`. -/
theorem zarankiewicz_mono_right (m : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    zarankiewicz m n₁ s t ≤ zarankiewicz m n₂ s t :=
  zarankiewicz_mono hs ht le_rfl hn

/-- Any subgraph of `completeBipartiteGraph V W` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_of_le_completeBipartiteGraph {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨w, h⟩
    exact Sum.inl_ne_inr h.symm
  mem_of_adj u v huv := (IsBipartiteWith.completeBipartiteGraph V W).mem_of_adj (hG huv)

/-- Bipartite handshaking on the left part: for any subgraph `G ≤ completeBipartiteGraph V W` on
finite types `V` and `W`, the sum of degrees over `Sum.inl v` equals `#G.edgeFinset`. -/
theorem sum_degree_inl_eq_card_edgeFinset {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) :
    ∑ v : V, G.degree (Sum.inl v) = #G.edgeFinset := by
  let s : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : G.IsBipartiteWith (s : Set (V ⊕ W)) (t : Set (V ⊕ W)) := by
    simpa [s, t] using isBipartiteWith_of_le_completeBipartiteGraph hG
  simpa [s] using isBipartiteWith_sum_degrees_eq_card_edges hb

/-- Bipartite handshaking on the right part: for any subgraph `G ≤ completeBipartiteGraph V W` on
finite types `V` and `W`, the sum of degrees over `Sum.inr w` equals `#G.edgeFinset`. -/
theorem sum_degree_inr_eq_card_edgeFinset {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) :
    ∑ w : W, G.degree (Sum.inr w) = #G.edgeFinset := by
  let s : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : G.IsBipartiteWith (s : Set (V ⊕ W)) (t : Set (V ⊕ W)) := by
    simpa [s, t] using isBipartiteWith_of_le_completeBipartiteGraph hG
  simpa [t] using isBipartiteWith_sum_degrees_eq_card_edges' hb

/-- Star-counting double-counting bound for a $K_{s, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`: summing `(G.degree (Sum.inr w)).choose s` over `w : W` yields at
most `(t - 1) * (Fintype.card V).choose s`. -/
theorem sum_choose_degree_inr_le_of_free_completeBipartiteGraph {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ}
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ w : W, (G.degree (Sum.inr w)).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  classical
  have hdeg_eq : ∀ w : W,
      G.degree (Sum.inr w) = #(Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl v) (Sum.inr w)) := by
    intro w
    rw [← G.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (Sum.inr w) =
        (Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl v) (Sum.inr w)).map
          ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      cases x with
      | inl v =>
        simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, adj_comm]
      | inr w' =>
        simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
        intro hadj
        have hcomp := hG hadj
        simp [completeBipartiteGraph_adj] at hcomp
    rw [hnb, Finset.card_map]
  have hcount :
      ∑ w : W, (G.degree (Sum.inr w)).choose s =
        ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
          #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) := by
    have hrhs :
        ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
            #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) =
          ∑ w : W,
            #(((Finset.univ : Finset V).powersetCard s).filter
              fun S ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hfilt :
        ((Finset.univ : Finset V).powersetCard s).filter
            (fun S ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) =
          (Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl v) (Sum.inr w)).powersetCard s := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      rw [subset_iff]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hcard, hadj⟩ ↦ ⟨hadj, hcard⟩, fun ⟨hadj, hcard⟩ ↦ ⟨hcard, hadj⟩⟩
    rw [hfilt, Finset.card_powersetCard, hdeg_eq w]
  rw [hcount]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard s,
      #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) ≤ t - 1 := by
    intro S hS
    by_contra hlt
    have hge : t ≤ #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w)) := by
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    apply hfree
    rw [completeBipartiteGraph_isContained_iff]
    refine ⟨S.map ⟨Sum.inl, Sum.inl_injective⟩, T.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ?_, ?_⟩
    · simp [(mem_powersetCard.mp hS).2]
    · simp [hTcard]
    · intro x hx y hy
      rw [mem_coe, mem_map] at hx hy
      rcases hx with ⟨v, hv, rfl⟩
      rcases hy with ⟨w, hw, rfl⟩
      exact (mem_filter.mp (hTsub hw)).2 v hv
  calc
    ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
        #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, G.Adj (Sum.inl v) (Sum.inr w))
      ≤ ∑ _S ∈ (Finset.univ : Finset V).powersetCard s, (t - 1) := Finset.sum_le_sum hterm
    _ = (t - 1) * (Fintype.card V).choose s := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]

/-- Symmetric star-counting bound on the left part for a $K_{s, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`:
`∑ v : V, (G.degree (Sum.inl v)).choose t ≤ (s - 1) * (Fintype.card W).choose t`. -/
theorem sum_choose_degree_inl_le_of_free_completeBipartiteGraph {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ}
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v : V, (G.degree (Sum.inl v)).choose t ≤ (s - 1) * (Fintype.card W).choose t := by
  classical
  let e : V ⊕ W ≃ W ⊕ V := Equiv.sumComm V W
  let G' : SimpleGraph (W ⊕ V) := G.map e
  have hG' : G' ≤ completeBipartiteGraph W V := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    exact (completeBipartiteGraphSwapIso V W).map_rel_iff.mpr (hG hab)
  have hfree' : (completeBipartiteGraph (Fin t) (Fin s)).Free G' := by
    rw [← free_congr (completeBipartiteGraphSwapIso (Fin s) (Fin t)) (Iso.map e G)]
    exact hfree
  have hbound := sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG' hfree'
  have hdeg : ∀ v : V, G.degree (Sum.inl v) = G'.degree (Sum.inr v) := fun v ↦ by
    have h := ((Iso.map e G).degree_eq (Sum.inl v)).symm
    exact h
  simpa only [hdeg] using hbound

end BipartiteHandshaking

/-! ### 2. Asymmetric Kővári–Sós–Turán Upper Bounds -/

section KovariSosTuran

private lemma nat_pow_sub_pred_le_factorial_mul_choose {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    (d - (s - 1)) ^ s ≤ s.factorial * d.choose s := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    (d - (s - 1)) ^ s = ∏ _i ∈ Finset.range s, (d - (s - 1)) := by simp
    _ ≤ ∏ i ∈ Finset.range s, (d - i) :=
      Finset.prod_le_prod fun i hi ↦ by
        have := Finset.mem_range.mp hi
        omega

private lemma rpow_kst_algebra {s : ℕ} (hs : 1 ≤ s) {a m n X : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hn : 0 < n) (hX : 0 ≤ X)
    (hpow : n * X ^ s ≤ a * m ^ s) :
    n * X ≤ a ^ ((1 : ℝ) / (s : ℝ)) * m * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hXs_le : X ^ s ≤ a * m ^ s * n⁻¹ := by
    calc
      X ^ s = n⁻¹ * (n * X ^ s) := by field_simp
      _ ≤ n⁻¹ * (a * m ^ s) := by gcongr
      _ = a * m ^ s * n⁻¹ := by ring
  have hroot : (X ^ s) ^ ((1 : ℝ) / (s : ℝ)) ≤ (a * m ^ s * n⁻¹) ^ ((1 : ℝ) / (s : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hX s) hXs_le (by positivity)
  have hlhs : (X ^ s) ^ ((1 : ℝ) / (s : ℝ)) = X := by
    rw [← Real.rpow_natCast X s, ← Real.rpow_mul hX, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hrhs :
      (a * m ^ s * n⁻¹) ^ ((1 : ℝ) / (s : ℝ)) =
        a ^ ((1 : ℝ) / (s : ℝ)) * m * n ^ (-((1 : ℝ) / (s : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      ← Real.rpow_natCast m s, ← Real.rpow_mul hm, mul_one_div_cancel hs_pos.ne', Real.rpow_one,
      Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
  rw [hlhs, hrhs] at hroot
  have hnpow : n * n ^ (-((1 : ℝ) / (s : ℝ))) = n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn, sub_eq_add_neg]
  calc
    n * X ≤ n * (a ^ ((1 : ℝ) / (s : ℝ)) * m * n ^ (-((1 : ℝ) / (s : ℝ)))) :=
      mul_le_mul_of_nonneg_left hroot hn.le
    _ = a ^ ((1 : ℝ) / (s : ℝ)) * m * (n * n ^ (-((1 : ℝ) / (s : ℝ)))) := by ring
    _ = a ^ ((1 : ℝ) / (s : ℝ)) * m * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by rw [hnpow]

/-- General asymmetric Kővári–Sós–Turán upper bound: for any `1 ≤ s`, `1 ≤ t`, and any
$K_{s, t}$-free bipartite graph `G ≤ completeBipartiteGraph V W`,
`#G.edgeFinset ≤ (t - 1)^(1/s) * |V| * |W|^(1 - 1/s) + (s - 1) * |W|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V : ℝ) *
        (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Fintype.card W : ℝ) := by
  have hs_sub_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have ht_sub_nonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  by_cases hn : Fintype.card W = 0
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    have he0 : #G.edgeFinset = 0 := by
      rw [← sum_degree_inr_eq_card_edgeFinset hG]
      simp
    rw [he0, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (Fintype.card W : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hsmall : (#G.edgeFinset : ℝ) ≤ ((s : ℝ) - 1) * (Fintype.card W : ℝ)
    · have hterm_nonneg :
          0 ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V : ℝ) *
            (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        positivity
      linarith
    · push Not at hsmall
      set m : ℕ := Fintype.card V
      set n : ℕ := Fintype.card W
      set X : ℝ := ((#G.edgeFinset : ℝ) - ((s : ℝ) - 1) * (n : ℝ)) / (n : ℝ)
      have hX_nonneg : 0 ≤ X := div_nonneg (by linarith) hn_pos.le
      let g : W → ℝ := fun w ↦ ((G.degree (Sum.inr w) - (s - 1) : ℕ) : ℝ)
      have hdeg_le : ∀ w : W, (G.degree (Sum.inr w) : ℝ) ≤ g w + ((s : ℝ) - 1) := fun w ↦ by
        have hnat : G.degree (Sum.inr w) ≤ (G.degree (Sum.inr w) - (s - 1)) + (s - 1) := by omega
        have hcast : (G.degree (Sum.inr w) : ℝ) ≤
            ((G.degree (Sum.inr w) - (s - 1) : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hs, Nat.cast_one] at hcast
      have hsum_deg : ∑ w : W, (G.degree (Sum.inr w) : ℝ) = (#G.edgeFinset : ℝ) := by
        exact_mod_cast sum_degree_inr_eq_card_edgeFinset hG
      have hsum_le : (#G.edgeFinset : ℝ) ≤ (∑ w : W, g w) + (n : ℝ) * ((s : ℝ) - 1) := by
        rw [← hsum_deg]
        calc
          ∑ w : W, (G.degree (Sum.inr w) : ℝ)
            ≤ ∑ w : W, (g w + ((s : ℝ) - 1)) := Finset.sum_le_sum fun w _ ↦ hdeg_le w
          _ = (∑ w : W, g w) + (n : ℝ) * ((s : ℝ) - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnX : (n : ℝ) * X = (#G.edgeFinset : ℝ) - ((s : ℝ) - 1) * (n : ℝ) :=
        mul_div_cancel₀ _ hn_ne
      have hX_le_mean : X ≤ ∑ w : W, (n : ℝ)⁻¹ * g w := by
        rw [← Finset.mul_sum]
        have hle : (n : ℝ) * X ≤ ∑ w : W, g w := by linarith
        calc
          X = (n : ℝ)⁻¹ * ((n : ℝ) * X) := by field_simp
          _ ≤ (n : ℝ)⁻¹ * ∑ w : W, g w := by gcongr
      have hjensen :
          (∑ w : W, (n : ℝ)⁻¹ * g w) ^ s ≤ ∑ w : W, (n : ℝ)⁻¹ * (g w) ^ s :=
        Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (n : ℝ)⁻¹) g
          (fun _ _ ↦ by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
          (fun _ _ ↦ Nat.cast_nonneg _) s
      have hnXs : (n : ℝ) * X ^ s ≤ ∑ w : W, (g w) ^ s := by
        have hpow : X ^ s ≤ (n : ℝ)⁻¹ * ∑ w : W, (g w) ^ s := by
          rw [Finset.mul_sum]
          exact (pow_le_pow_left₀ hX_nonneg hX_le_mean s).trans hjensen
        calc
          (n : ℝ) * X ^ s ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ w : W, (g w) ^ s) := by gcongr
          _ = ∑ w : W, (g w) ^ s := by field_simp
      have hstar : ∑ w : W, (g w) ^ s ≤ ((t : ℝ) - 1) * (m : ℝ) ^ s := by
        have hterm : ∀ w : W, (g w) ^ s ≤
            (s.factorial : ℝ) * ((G.degree (Sum.inr w)).choose s : ℝ) := fun w ↦ by
          dsimp [g]
          exact_mod_cast nat_pow_sub_pred_le_factorial_mul_choose hs (G.degree (Sum.inr w))
        have hchoose :
            ∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ) ≤
              ((t : ℝ) - 1) * (m.choose s : ℝ) := by
          have hcast : (∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ)) ≤
              ((t - 1 : ℕ) : ℝ) * (m.choose s : ℝ) := by
            exact_mod_cast sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree
          rwa [Nat.cast_sub ht, Nat.cast_one] at hcast
        have hdesc : (s.factorial : ℝ) * (m.choose s : ℝ) ≤ (m : ℝ) ^ s := by
          have hnat : s.factorial * m.choose s ≤ m ^ s := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow m s
          exact_mod_cast hnat
        calc
          ∑ w : W, (g w) ^ s
            ≤ ∑ w : W, (s.factorial : ℝ) * ((G.degree (Sum.inr w)).choose s : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ hterm w
          _ = (s.factorial : ℝ) * ∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ (s.factorial : ℝ) * (((t : ℝ) - 1) * (m.choose s : ℝ)) := by gcongr
          _ = ((t : ℝ) - 1) * ((s.factorial : ℝ) * (m.choose s : ℝ)) := by ring
          _ ≤ ((t : ℝ) - 1) * (m : ℝ) ^ s := by gcongr
      have hmul := rpow_kst_algebra hs ht_sub_nonneg (Nat.cast_nonneg m) hn_pos hX_nonneg
        (hnXs.trans hstar)
      linarith

/-- Asymmetric Kővári–Sós–Turán upper bound on the Zarankiewicz function: for all natural numbers
`m, n` and all `1 ≤ s`, `1 ≤ t`,
`zarankiewicz m n s t ≤ (t - 1)^(1/s) * m * n^(1 - 1/s) + (s - 1) * n`. -/
theorem zarankiewicz_le (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (zarankiewicz m n s t : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
        ((s : ℝ) - 1) * (n : ℝ) := by
  have hs_sub : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t) (by positivity)]
  intro G _ hG hfree
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_of_free_completeBipartiteGraph hs ht hG hfree

end KovariSosTuran

/-! ### 3. Exact `s = 2` Quadratic Bounds and $K_{2, 2}$ / $C_4$ Specializations -/

section ZarankiewiczTwo

private lemma nat_sq_eq_add_two_mul_choose_two (d : ℕ) :
    d ^ 2 = d + 2 * d.choose 2 := by
  have h1 : d.choose 2 * 2 = d * (d - 1) := Nat.choose_two_right d ▸ Nat.div_mul_cancel
    (Nat.even_mul_pred_self d).two_dvd
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel] at h1
    have h2 : (k + 1) * k = 2 * (k + 1).choose 2 := by linarith
    calc
      (k + 1) ^ 2 = (k + 1) + (k + 1) * k := by ring
      _ = (k + 1) + 2 * (k + 1).choose 2 := by rw [h2]

/-- Exact natural-number quadratic inequality for a $K_{2, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`:
`(#G.edgeFinset)^2 ≤ |W| * #G.edgeFinset + (t - 1) * |W| * |V| * (|V| - 1)`. -/
theorem card_edgeFinset_sq_le_of_free_completeBipartiteGraph_two {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {t : ℕ}
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (#G.edgeFinset) ^ 2 ≤
      Fintype.card W * #G.edgeFinset +
        (t - 1) * Fintype.card W * Fintype.card V * (Fintype.card V - 1) := by
  have hsum := sum_degree_inr_eq_card_edgeFinset hG
  have hcs : (#G.edgeFinset) ^ 2 ≤ Fintype.card W * ∑ w : W, (G.degree (Sum.inr w)) ^ 2 := by
    rw [← hsum]
    have hcs_int : (∑ w : W, (G.degree (Sum.inr w) : ℤ)) ^ 2 ≤
        (Fintype.card W : ℤ) * ∑ w : W, (G.degree (Sum.inr w) : ℤ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℤ))
        (fun w ↦ (G.degree (Sum.inr w) : ℤ))
    exact_mod_cast hcs_int
  have hsq : ∑ w : W, (G.degree (Sum.inr w)) ^ 2 =
      #G.edgeFinset + 2 * ∑ w : W, (G.degree (Sum.inr w)).choose 2 := by
    calc
      ∑ w : W, (G.degree (Sum.inr w)) ^ 2
        = ∑ w : W, (G.degree (Sum.inr w) + 2 * (G.degree (Sum.inr w)).choose 2) :=
          Finset.sum_congr rfl fun w _ ↦ nat_sq_eq_add_two_mul_choose_two _
      _ = (∑ w : W, G.degree (Sum.inr w)) +
            2 * ∑ w : W, (G.degree (Sum.inr w)).choose 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = #G.edgeFinset + 2 * ∑ w : W, (G.degree (Sum.inr w)).choose 2 := by rw [hsum]
  have hstar := sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree
  have htwo_choose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  have hsum_sq_le :
      ∑ w : W, (G.degree (Sum.inr w)) ^ 2 ≤
        #G.edgeFinset + (t - 1) * (Fintype.card V * (Fintype.card V - 1)) := by
    rw [hsq]
    have h2 : 2 * ∑ w : W, (G.degree (Sum.inr w)).choose 2 ≤
        (t - 1) * (2 * (Fintype.card V).choose 2) := by
      calc
        2 * ∑ w : W, (G.degree (Sum.inr w)).choose 2
          ≤ 2 * ((t - 1) * (Fintype.card V).choose 2) := Nat.mul_le_mul_left 2 hstar
        _ = (t - 1) * (2 * (Fintype.card V).choose 2) := by ring
    rw [htwo_choose] at h2
    exact Nat.add_le_add_left h2 #G.edgeFinset
  calc
    (#G.edgeFinset) ^ 2
      ≤ Fintype.card W * ∑ w : W, (G.degree (Sum.inr w)) ^ 2 := hcs
    _ ≤ Fintype.card W * (#G.edgeFinset + (t - 1) * (Fintype.card V * (Fintype.card V - 1))) :=
        Nat.mul_le_mul_left _ hsum_sq_le
    _ = Fintype.card W * #G.edgeFinset +
          (t - 1) * Fintype.card W * Fintype.card V * (Fintype.card V - 1) := by ring

/-- Exact natural-number quadratic inequality for `zarankiewicz m n 2 t`:
`(zarankiewicz m n 2 t)^2 ≤ n * zarankiewicz m n 2 t + (t - 1) * n * m * (m - 1)`. -/
theorem zarankiewicz_two_sq_le (m n t : ℕ) :
    (zarankiewicz m n 2 t) ^ 2 ≤
      n * zarankiewicz m n 2 t + (t - 1) * n * m * (m - 1) := by
  by_cases hz : zarankiewicz m n 2 t = 0
  · simp [hz]
  · have hlt : zarankiewicz m n 2 t - 1 < zarankiewicz m n 2 t := Nat.sub_lt (Nat.pos_of_ne_zero hz)
      zero_lt_one
    obtain ⟨G, _, hG, hfree, hgt⟩ :=
      (lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin n)
        (Fintype.card_fin 2) (Fintype.card_fin t) (zarankiewicz m n 2 t - 1)).mp hlt
    have hle :=
      (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
        (Fintype.card_fin 2) (Fintype.card_fin t) (zarankiewicz m n 2 t)).mp le_rfl hG hfree
    have heq : #G.edgeFinset = zarankiewicz m n 2 t := by omega
    have hquad := card_edgeFinset_sq_le_of_free_completeBipartiteGraph_two hG hfree
    simpa only [heq, Fintype.card_fin] using hquad

/-- Square-root upper bound for a $K_{2, t}$-free bipartite graph (`1 ≤ t`):
`#G.edgeFinset ≤ √(t - 1) * |V| * √|W| + |W|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_two {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card W : ℝ) +
        (Fintype.card W : ℝ) := by
  have hk := card_edgeFinset_le_of_free_completeBipartiteGraph (by norm_num : 1 ≤ 2) ht hG hfree
  have hsub : (1 : ℝ) - (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  have htwo : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub, h12, htwo, one_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hk
  exact hk

/-- Square-root upper bound on `zarankiewicz m n 2 t` (`1 ≤ t`):
`zarankiewicz m n 2 t ≤ √(t - 1) * m * √n + n`. -/
theorem zarankiewicz_two_le (m n t : ℕ) (ht : 1 ≤ t) :
    (zarankiewicz m n 2 t : ℝ) ≤
      Real.sqrt ((t : ℝ) - 1) * (m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) := by
  have hk := zarankiewicz_le m n 2 t (by norm_num) ht
  have hsub : (1 : ℝ) - (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  have htwo : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub, h12, htwo, one_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hk
  exact hk

/-- Asymmetric Kővári–Sós–Turán square-root bound for a $K_{2, 2}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`: `#G.edgeFinset ≤ |V| * √|W| + |W|`. -/
theorem card_edgeFinset_le_mul_sqrt_add_of_free_completeBipartiteGraph_two_two {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) * Real.sqrt (Fintype.card W : ℝ) + (Fintype.card W : ℝ) := by
  have h := card_edgeFinset_le_of_free_completeBipartiteGraph_two (by norm_num : 1 ≤ 2) hG hfree
  have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rwa [h21, Real.sqrt_one, one_mul] at h

/-- Asymmetric Kővári–Sós–Turán square-root bound for a $C_4$-free bipartite graph
`G ≤ completeBipartiteGraph V W`: `#G.edgeFinset ≤ |V| * √|W| + |W|`. -/
theorem card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) (hfree : (cycleGraph 4).Free G) :
    (#G.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) * Real.sqrt (Fintype.card W : ℝ) + (Fintype.card W : ℝ) :=
  card_edgeFinset_le_mul_sqrt_add_of_free_completeBipartiteGraph_two_two hG
    (free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two.mp hfree)

/-- Square-root upper bound on `zarankiewicz m n 2 2`:
`zarankiewicz m n 2 2 ≤ m * √n + n`. -/
theorem zarankiewicz_two_two_le (m n : ℕ) :
    (zarankiewicz m n 2 2 : ℝ) ≤ (m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) := by
  have h := zarankiewicz_two_le m n 2 (by norm_num)
  have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rwa [h21, Real.sqrt_one, one_mul] at h

/-- Swapped square-root upper bound on `zarankiewicz m n 2 2`:
`zarankiewicz m n 2 2 ≤ n * √m + m`. -/
theorem zarankiewicz_two_two_le_swap (m n : ℕ) :
    (zarankiewicz m n 2 2 : ℝ) ≤ (n : ℝ) * Real.sqrt (m : ℝ) + (m : ℝ) := by
  rw [zarankiewicz_comm]
  exact zarankiewicz_two_two_le n m

end ZarankiewiczTwo

/-! ### 4. Exact Small Values of the Zarankiewicz Function -/

section SmallValues

/-- Every $K_{1, 1}$-free bipartite graph is edgeless, so `zarankiewicz m n 1 1 = 0`. -/
theorem zarankiewicz_one_one (m n : ℕ) : zarankiewicz m n 1 1 = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin 1) (Fintype.card_fin 1)]
  intro G _ hG hfree
  have hstar := sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree
  simpa [sum_degree_inr_eq_card_edgeFinset hG] using hstar

/-- In any bipartite graph `G ≤ completeBipartiteGraph V W`, two nonempty completely joined
subsets `L, R` must lie in opposite vertex parts `V` and `W`. -/
theorem exists_inl_inr_of_isCompleteBetween {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) {L R : Finset (V ⊕ W)}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcomp : G.IsCompleteBetween L R) :
    (∀ x ∈ L, ∃ v : V, x = Sum.inl v) ∧ (∀ y ∈ R, ∃ w : W, y = Sum.inr w) ∨
      (∀ x ∈ L, ∃ w : W, x = Sum.inr w) ∧ (∀ y ∈ R, ∃ v : V, y = Sum.inl v) := by
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨y₀, hy₀⟩ := hR
  cases hx₀' : x₀ with
  | inl v₀ =>
    left
    have hR_inr : ∀ y ∈ R, ∃ w : W, y = Sum.inr w := by
      intro y hy
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl v => simp [completeBipartiteGraph_adj] at hadj
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨w₀, hw₀⟩ := hR_inr y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inr⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hw₀] at hadj
    cases x with
    | inl v => exact ⟨v, rfl⟩
    | inr w => simp [completeBipartiteGraph_adj] at hadj
  | inr w₀ =>
    right
    have hR_inl : ∀ y ∈ R, ∃ v : V, y = Sum.inl v := by
      intro y hy
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl v => exact ⟨v, rfl⟩
      | inr w => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨v₀, hv₀⟩ := hR_inl y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inl⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hv₀] at hadj
    cases x with
    | inl v => simp [completeBipartiteGraph_adj] at hadj
    | inr w => exact ⟨w, rfl⟩

/-- Any copy of `K_{2, 2}` inside a bipartite graph `G ≤ completeBipartiteGraph V W` yields
distinct vertices `v₁ ≠ v₂` in `V` and `w₁ ≠ w₂` in `W` forming a complete `2 × 2` rectangle. -/
theorem exists_rect_of_k22_isContained {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W)
    (hcont : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) :
    ∃ (v₁ v₂ : V) (w₁ w₂ : W), v₁ ≠ v₂ ∧ w₁ ≠ w₂ ∧
      G.Adj (Sum.inl v₁) (Sum.inr w₁) ∧ G.Adj (Sum.inl v₁) (Sum.inr w₂) ∧
      G.Adj (Sum.inl v₂) (Sum.inr w₁) ∧ G.Adj (Sum.inl v₂) (Sum.inr w₂) := by
  classical
  rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  obtain ⟨x₁, x₂, hxne, rfl⟩ := Finset.card_eq_two.mp hLcard
  obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hRcard
  have hside := exists_inl_inr_of_isCompleteBetween hG (by simp) (by simp) hcomp
  rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · obtain ⟨v₁, rfl⟩ := hL x₁ (by simp)
    obtain ⟨v₂, rfl⟩ := hL x₂ (by simp)
    obtain ⟨w₁, rfl⟩ := hR y₁ (by simp)
    obtain ⟨w₂, rfl⟩ := hR y₂ (by simp)
    exact ⟨v₁, v₂, w₁, w₂, fun h ↦ hxne (congrArg Sum.inl h), fun h ↦ hyne (congrArg Sum.inr h),
      hcomp (by simp) (by simp), hcomp (by simp) (by simp),
      hcomp (by simp) (by simp), hcomp (by simp) (by simp)⟩
  · obtain ⟨w₁, rfl⟩ := hL x₁ (by simp)
    obtain ⟨w₂, rfl⟩ := hL x₂ (by simp)
    obtain ⟨v₁, rfl⟩ := hR y₁ (by simp)
    obtain ⟨v₂, rfl⟩ := hR y₂ (by simp)
    exact ⟨v₁, v₂, w₁, w₂, fun h ↦ hyne (congrArg Sum.inl h), fun h ↦ hxne (congrArg Sum.inr h),
      (hcomp (by simp) (by simp)).symm, (hcomp (by simp) (by simp)).symm,
      (hcomp (by simp) (by simp)).symm, (hcomp (by simp) (by simp)).symm⟩

/-- Exact Zarankiewicz value `zarankiewicz 2 2 2 2 = 3`. -/
theorem zarankiewicz_two_two_two_two : zarankiewicz 2 2 2 2 = 3 := by
  apply le_antisymm
  · have hq := zarankiewicz_two_sq_le 2 2 2
    nlinarith
  · have hlt : 2 < zarankiewicz 2 2 2 2 := by
      rw [lt_zarankiewicz_iff (Fintype.card_fin 2) (Fintype.card_fin 2)
        (Fintype.card_fin 2) (Fintype.card_fin 2)]
      let G : SimpleGraph (Fin 2 ⊕ Fin 2) := {
        Adj x y :=
          match x, y with
          | .inl i, .inr j => ¬(i = 1 ∧ j = 1)
          | .inr j, .inl i => ¬(i = 1 ∧ j = 1)
          | _, _ => False
        symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩
      }
      let _ : DecidableRel G.Adj := fun x y ↦ by
        cases x <;> cases y <;> dsimp [G] <;> infer_instance
      have hG : G ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
        rintro (i | j) (i' | j') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
      refine ⟨G, inferInstance, hG, ?_, ?_⟩
      · intro hcont
        obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩ :=
          exists_rect_of_k22_isContained hG hcont
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [G]
      · have hcard : #G.edgeFinset = 3 := by
          rw [← sum_degree_inl_eq_card_edgeFinset hG]
          decide
        omega
    omega

/-- Exact Zarankiewicz value `zarankiewicz 3 3 2 2 = 6`, attained by the $6$-cycle subgraph of
$K_{3, 3}$ obtained by deleting a perfect matching. -/
theorem zarankiewicz_three_three_two_two : zarankiewicz 3 3 2 2 = 6 := by
  apply le_antisymm
  · have hq := zarankiewicz_two_sq_le 3 3 2
    nlinarith
  · have hlt : 5 < zarankiewicz 3 3 2 2 := by
      rw [lt_zarankiewicz_iff (Fintype.card_fin 3) (Fintype.card_fin 3)
        (Fintype.card_fin 2) (Fintype.card_fin 2)]
      let G : SimpleGraph (Fin 3 ⊕ Fin 3) := {
        Adj x y :=
          match x, y with
          | .inl i, .inr j => i ≠ j
          | .inr j, .inl i => i ≠ j
          | _, _ => False
        symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩
      }
      let _ : DecidableRel G.Adj := fun x y ↦ by
        cases x <;> cases y <;> dsimp [G] <;> infer_instance
      have hG : G ≤ completeBipartiteGraph (Fin 3) (Fin 3) := by
        rintro (i | j) (i' | j') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
      refine ⟨G, inferInstance, hG, ?_, ?_⟩
      · intro hcont
        obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩ :=
          exists_rect_of_k22_isContained hG hcont
        have hdisj : Disjoint ({i₁, i₂} : Finset (Fin 3)) {j₁, j₂} := by
          rw [Finset.disjoint_left]
          intro x hx hxj
          simp only [mem_insert, mem_singleton] at hx hxj
          rcases hx with rfl | rfl <;> rcases hxj with rfl | rfl
          · exact h11 rfl
          · exact h12 rfl
          · exact h21 rfl
          · exact h22 rfl
        have hcard : #(({i₁, i₂} : Finset (Fin 3)) ∪ {j₁, j₂}) ≤ Fintype.card (Fin 3) :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hi, Finset.card_pair hj,
          Fintype.card_fin] at hcard
        omega
      · have hcard : #G.edgeFinset = 6 := by
          rw [← sum_degree_inl_eq_card_edgeFinset hG]
          decide
        omega
    omega

end SmallValues

end SimpleGraph

/-! ### 5. Rectangle-Free Subsets and Canonical Bipartite Incidence Graphs -/

namespace Finset

section RectFree

variable {α β : Type*}

/-- A finite subset `E : Finset (α × β)` is *rectangle-free* if it contains no axis-aligned
$2 \times 2$ rectangle `{(b₁, c₁), (b₁, c₂), (b₂, c₁), (b₂, c₂)}` with `b₁ ≠ b₂` and `c₁ ≠ c₂`. -/
@[expose] def IsRectFree (E : Finset (α × β)) : Prop :=
  ∀ ⦃b₁ b₂ : α⦄ ⦃c₁ c₂ : β⦄, b₁ ≠ b₂ → c₁ ≠ c₂ →
    (b₁, c₁) ∈ E → (b₁, c₂) ∈ E → (b₂, c₁) ∈ E → (b₂, c₂) ∉ E

/-- Definitional unfolding of `Finset.IsRectFree`. -/
theorem isRectFree_def (E : Finset (α × β)) :
    E.IsRectFree =
      (∀ ⦃b₁ b₂ : α⦄ ⦃c₁ c₂ : β⦄, b₁ ≠ b₂ → c₁ ≠ c₂ →
        (b₁, c₁) ∈ E → (b₁, c₂) ∈ E → (b₂, c₁) ∈ E → (b₂, c₂) ∉ E) :=
  rfl

/-- Logical characterization of `Finset.IsRectFree`. -/
@[simp, grind =]
theorem isRectFree_iff {E : Finset (α × β)} :
    E.IsRectFree ↔
      ∀ ⦃b₁ b₂ : α⦄ ⦃c₁ c₂ : β⦄, b₁ ≠ b₂ → c₁ ≠ c₂ →
        (b₁, c₁) ∈ E → (b₁, c₂) ∈ E → (b₂, c₁) ∈ E → (b₂, c₂) ∉ E :=
  Iff.rfl

/-- Decidability of `Finset.IsRectFree` when both coordinates have decidable equality. -/
instance IsRectFree.instDecidable [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) : Decidable E.IsRectFree :=
  decidable_of_iff
    (∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 → p.2 ≠ q.2 → (p.1, q.2) ∈ E → (q.1, p.2) ∉ E)
    ⟨fun h b₁ b₂ c₁ c₂ hb hc h11 h12 h21 h22 ↦
        h (b₁, c₁) h11 (b₂, c₂) h22 hb hc h12 h21,
     fun h _ hp _ hq h1 h2 h12 h21 ↦
        h h1 h2 hp h12 h21 hq⟩

/-- Every subset of a rectangle-free set is rectangle-free. -/
theorem IsRectFree.mono {E₁ E₂ : Finset (α × β)} (hsub : E₁ ⊆ E₂) (hE₂ : E₂.IsRectFree) :
    E₁.IsRectFree :=
  fun _ _ _ _ hb hc h11 h12 h21 h22 ↦
    hE₂ hb hc (hsub h11) (hsub h12) (hsub h21) (hsub h22)

/-- The empty subset of `α × β` is rectangle-free. -/
theorem isRectFree_empty : (∅ : Finset (α × β)).IsRectFree :=
  fun _ _ _ _ _ _ h ↦ absurd h (notMem_empty _)

/-- Every singleton subset of `α × β` is rectangle-free. -/
theorem isRectFree_singleton (p : α × β) : ({p} : Finset (α × β)).IsRectFree := by
  intro b₁ b₂ c₁ c₂ hb _ h11 _ h21 _
  rw [mem_singleton] at h11 h21
  exact hb ((congrArg Prod.fst h11).trans (congrArg Prod.fst h21).symm)

/-- Swapping coordinates preserves rectangle-freeness. -/
theorem IsRectFree.swap {E : Finset (α × β)} (hE : E.IsRectFree) :
    (E.map ⟨Prod.swap, Prod.swap_injective⟩).IsRectFree := by
  intro c₁ c₂ b₁ b₂ hc hb h11 h12 h21 h22
  simp only [mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq] at h11 h12 h21 h22
  rcases h11 with ⟨_, _, h11, rfl, rfl⟩
  rcases h12 with ⟨_, _, h12, rfl, rfl⟩
  rcases h21 with ⟨_, _, h21, rfl, rfl⟩
  rcases h22 with ⟨_, _, h22, rfl, rfl⟩
  exact hE hb hc h11 h21 h12 h22

/-- The canonical bipartite incidence graph on `↥B ⊕ ↥C` associated with a finite relation
`E : Finset (α × β)`, with an edge between `Sum.inl b` and `Sum.inr c` iff `(b.1, c.1) ∈ E`. -/
@[expose] def bipartiteGraph (E : Finset (α × β)) (B : Finset α) (C : Finset β) :
    SimpleGraph (↥B ⊕ ↥C) where
  Adj x y :=
    match x, y with
    | .inl b, .inr c => (b.val, c.val) ∈ E
    | .inr c, .inl b => (b.val, c.val) ∈ E
    | _, _ => False
  symm := ⟨by rintro (b | c) (b' | c') h <;> exact h⟩
  loopless := ⟨by rintro (b | c) h <;> exact h⟩

/-- Definitional unfolding of `Finset.bipartiteGraph`. -/
theorem bipartiteGraph_def (E : Finset (α × β)) (B : Finset α) (C : Finset β) :
    E.bipartiteGraph B C = {
      Adj x y :=
        match x, y with
        | .inl b, .inr c => (b.val, c.val) ∈ E
        | .inr c, .inl b => (b.val, c.val) ∈ E
        | _, _ => False
      symm := ⟨by rintro (b | c) (b' | c') h <;> exact h⟩
      loopless := ⟨by rintro (b | c) h <;> exact h⟩
    } :=
  rfl

@[simp, grind =]
theorem bipartiteGraph_adj_inl_inr (E : Finset (α × β)) (B : Finset α) (C : Finset β)
    (b : ↥B) (c : ↥C) :
    (E.bipartiteGraph B C).Adj (Sum.inl b) (Sum.inr c) ↔ (b.val, c.val) ∈ E :=
  Iff.rfl

@[simp, grind =]
theorem bipartiteGraph_adj_inr_inl (E : Finset (α × β)) (B : Finset α) (C : Finset β)
    (c : ↥C) (b : ↥B) :
    (E.bipartiteGraph B C).Adj (Sum.inr c) (Sum.inl b) ↔ (b.val, c.val) ∈ E :=
  Iff.rfl

@[simp]
theorem bipartiteGraph_adj_inl_inl (E : Finset (α × β)) (B : Finset α) (C : Finset β)
    (b₁ b₂ : ↥B) :
    ¬(E.bipartiteGraph B C).Adj (Sum.inl b₁) (Sum.inl b₂) :=
  not_false

@[simp]
theorem bipartiteGraph_adj_inr_inr (E : Finset (α × β)) (B : Finset α) (C : Finset β)
    (c₁ c₂ : ↥C) :
    ¬(E.bipartiteGraph B C).Adj (Sum.inr c₁) (Sum.inr c₂) :=
  not_false

/-- The incidence graph `E.bipartiteGraph B C` is a subgraph of `completeBipartiteGraph ↥B ↥C`. -/
theorem bipartiteGraph_le_completeBipartiteGraph (E : Finset (α × β)) (B : Finset α)
    (C : Finset β) :
    E.bipartiteGraph B C ≤ completeBipartiteGraph ↥B ↥C := by
  rintro (b | c) (b' | c') h <;> simp [completeBipartiteGraph_adj] at h ⊢

/-- When `E ⊆ B ×ˢ C`, the canonical bipartite incidence graph `E.bipartiteGraph B C` has exactly
`#E` edges. -/
theorem card_edgeFinset_bipartiteGraph {B : Finset α} {C : Finset β} {E : Finset (α × β)}
    [DecidableRel (E.bipartiteGraph B C).Adj] (hE : E ⊆ B ×ˢ C) :
    #(E.bipartiteGraph B C).edgeFinset = #E := by
  classical
  have hle := bipartiteGraph_le_completeBipartiteGraph E B C
  rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hle]
  have hdeg : ∀ b : ↥B,
      (E.bipartiteGraph B C).degree (Sum.inl b) = #(C.filter fun c ↦ (b.val, c) ∈ E) := by
    intro b
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb :
        (E.bipartiteGraph B C).neighborFinset (Sum.inl b) =
          (C.attach.filter fun c : ↥C ↦ (b.val, c.val) ∈ E).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl b' => simp
      | inr c => simp
    rw [hnb, Finset.card_map]
    refine Finset.card_bij (fun c _ ↦ c.val) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_attach, true_and] at hc
      exact mem_filter.mpr ⟨c.property, hc⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro c hc
      rw [mem_filter] at hc
      exact ⟨⟨c, hc.1⟩, mem_filter.mpr ⟨mem_attach _ _, hc.2⟩, rfl⟩
  simp_rw [hdeg]
  have hsum :
      ∑ b : ↥B, #(C.filter fun c ↦ (b.val, c) ∈ E) = #((B ×ˢ C).filter fun p ↦ p ∈ E) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach B (fun b ↦ #(C.filter fun c ↦ (b, c) ∈ E))]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product]
  rw [hsum]
  have hfilt : (B ×ˢ C).filter (fun p ↦ p ∈ E) = E := by
    ext p
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hp ↦ hE hp
  rw [hfilt]

/-- When `E ⊆ B ×ˢ C`, the bipartite incidence graph `E.bipartiteGraph B C` is $K_{2, 2}$-free if
and only if `E` is rectangle-free. -/
theorem free_completeBipartiteGraph_two_two_bipartiteGraph_iff {B : Finset α} {C : Finset β}
    {E : Finset (α × β)} (hE : E ⊆ B ×ˢ C) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (E.bipartiteGraph B C) ↔
      E.IsRectFree := by
  classical
  constructor
  · intro hfree b₁ b₂ c₁ c₂ hb hc h11 h12 h21 h22
    have hb₁ : b₁ ∈ B := (mem_product.mp (hE h11)).1
    have hb₂ : b₂ ∈ B := (mem_product.mp (hE h21)).1
    have hc₁ : c₁ ∈ C := (mem_product.mp (hE h11)).2
    have hc₂ : c₂ ∈ C := (mem_product.mp (hE h12)).2
    apply hfree
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
    refine ⟨{Sum.inl ⟨b₁, hb₁⟩, Sum.inl ⟨b₂, hb₂⟩},
      {Sum.inr ⟨c₁, hc₁⟩, Sum.inr ⟨c₂, hc₂⟩}, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin, Finset.card_pair]
      intro h
      exact hb (congrArg Subtype.val (Sum.inl.inj h))
    · rw [Fintype.card_fin, Finset.card_pair]
      intro h
      exact hc (congrArg Subtype.val (Sum.inr.inj h))
    · intro x hx y hy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simpa
  · intro hrect hcont
    obtain ⟨b₁, b₂, c₁, c₂, hb, hc, h11, h12, h21, h22⟩ :=
      SimpleGraph.exists_rect_of_k22_isContained
        (bipartiteGraph_le_completeBipartiteGraph E B C) hcont
    exact hrect (fun h ↦ hb (Subtype.ext h)) (fun h ↦ hc (Subtype.ext h)) h11 h12 h21 h22

/-- Exact natural-number quadratic upper bound for a rectangle-free subset `E ⊆ B ×ˢ C`:
`#E^2 ≤ #C * #E + #C * #B * (#B - 1)`. -/
theorem IsRectFree.card_sq_le {B : Finset α} {C : Finset β} {E : Finset (α × β)}
    (hE : E ⊆ B ×ˢ C) (hrect : E.IsRectFree) :
    #E ^ 2 ≤ #C * #E + #C * #B * (#B - 1) := by
  classical
  have hfree := (free_completeBipartiteGraph_two_two_bipartiteGraph_iff hE).mpr hrect
  have hquad := SimpleGraph.card_edgeFinset_sq_le_of_free_completeBipartiteGraph_two
    (bipartiteGraph_le_completeBipartiteGraph E B C) hfree
  simpa only [card_edgeFinset_bipartiteGraph hE, Fintype.card_coe, one_mul,
    show 2 - 1 = 1 from rfl] using hquad

/-- Square-root upper bound for a rectangle-free subset `E ⊆ B ×ˢ C`:
`#E ≤ #B * √#C + #C`. -/
theorem IsRectFree.card_le_mul_sqrt_add {B : Finset α} {C : Finset β} {E : Finset (α × β)}
    (hE : E ⊆ B ×ˢ C) (hrect : E.IsRectFree) :
    (#E : ℝ) ≤ (#B : ℝ) * Real.sqrt (#C : ℝ) + (#C : ℝ) := by
  classical
  have hfree := (free_completeBipartiteGraph_two_two_bipartiteGraph_iff hE).mpr hrect
  have hbound :=
    SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_completeBipartiteGraph_two_two
      (bipartiteGraph_le_completeBipartiteGraph E B C) hfree
  simpa only [card_edgeFinset_bipartiteGraph hE, Fintype.card_coe] using hbound

/-- Swapped square-root upper bound for a rectangle-free subset `E ⊆ B ×ˢ C`:
`#E ≤ #C * √#B + #B`. -/
theorem IsRectFree.card_le_mul_sqrt_add_swap {B : Finset α} {C : Finset β} {E : Finset (α × β)}
    (hE : E ⊆ B ×ˢ C) (hrect : E.IsRectFree) :
    (#E : ℝ) ≤ (#C : ℝ) * Real.sqrt (#B : ℝ) + (#B : ℝ) := by
  let E' : Finset (β × α) := E.map ⟨Prod.swap, Prod.swap_injective⟩
  have hE' : E' ⊆ C ×ˢ B := by
    intro p hp
    simp only [E', mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk] at hp
    rcases hp with ⟨a, b, hab, rfl⟩
    exact mem_product.mpr ⟨(mem_product.mp (hE hab)).2, (mem_product.mp (hE hab)).1⟩
  have hbound := hrect.swap.card_le_mul_sqrt_add hE'
  simpa only [E', Finset.card_map] using hbound

end RectFree

/-! ### 6. Sidon Subsets of Product Sets and Sumsets -/

section SidonSubsetProduct

open scoped Pointwise

variable {M : Type*} [CancelCommMonoid M] [DecidableEq M]

@[to_additive]
private lemma exists_rectFree_of_isMulSidon_of_subset_mul {B C A' : Finset M}
    (hA' : (A' : Set M).IsMulSidon) (hsub : A' ⊆ B * C) :
    ∃ E : Finset (M × M), E ⊆ B ×ˢ C ∧ E.IsRectFree ∧ #E = #A' := by
  classical
  have hrep : ∀ a : ↥A', ∃ p : M × M, p ∈ B ×ˢ C ∧ p.1 * p.2 = a.val := by
    intro a
    rcases mem_mul.mp (hsub a.property) with ⟨b, hb, c, hc, hbc⟩
    exact ⟨(b, c), mem_product.mpr ⟨hb, hc⟩, hbc⟩
  let f : ↥A' → M × M := fun a ↦ Classical.choose (hrep a)
  have hf_mem : ∀ a : ↥A', f a ∈ B ×ˢ C := fun a ↦ (Classical.choose_spec (hrep a)).1
  have hf_mul : ∀ a : ↥A', (f a).1 * (f a).2 = a.val := fun a ↦ (Classical.choose_spec (hrep a)).2
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h
    apply Subtype.ext
    rw [← hf_mul a₁, ← hf_mul a₂, h]
  let E : Finset (M × M) := A'.attach.map ⟨f, hf_inj⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_map.mp hp with ⟨a, _, rfl⟩
    exact hf_mem a
  · intro b₁ b₂ c₁ c₂ hb hc h11 h12 h21 h22
    rcases mem_map.mp h11 with ⟨a₁₁, _, ha₁₁⟩
    rcases mem_map.mp h12 with ⟨a₁₂, _, ha₁₂⟩
    rcases mem_map.mp h21 with ⟨a₂₁, _, ha₂₁⟩
    rcases mem_map.mp h22 with ⟨a₂₂, _, ha₂₂⟩
    simp only [Function.Embedding.coeFn_mk] at ha₁₁ ha₁₂ ha₂₁ ha₂₂
    have hm₁₁ : b₁ * c₁ = a₁₁.val := by simpa [ha₁₁] using hf_mul a₁₁
    have hm₁₂ : b₁ * c₂ = a₁₂.val := by simpa [ha₁₂] using hf_mul a₁₂
    have hm₂₁ : b₂ * c₁ = a₂₁.val := by simpa [ha₂₁] using hf_mul a₂₁
    have hm₂₂ : b₂ * c₂ = a₂₂.val := by simpa [ha₂₂] using hf_mul a₂₂
    have heq : a₁₁.val * a₂₂.val = a₁₂.val * a₂₁.val := by
      rw [← hm₁₁, ← hm₂₂, ← hm₁₂, ← hm₂₁]
      ac_rfl
    rcases hA' a₁₁.property a₂₂.property a₁₂.property a₂₁.property heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc (mul_left_cancel (hm₁₁.trans (h1.trans hm₁₂.symm)))
    · exact hb (mul_right_cancel (hm₁₁.trans (h1.trans hm₂₁.symm)))
  · simp [E]

/-- Exact natural-number quadratic upper bound for a finite multiplicative Sidon set `A' ⊆ B * C`
in a cancellative commutative monoid: `#A'^2 ≤ #C * #A' + #C * #B * (#B - 1)`. -/
@[to_additive
/-- Exact natural-number quadratic upper bound for a finite additive Sidon set `A' ⊆ B + C` in a
cancellative additive commutative monoid: `#A'^2 ≤ #C * #A' + #C * #B * (#B - 1)`. -/]
theorem card_sq_le_of_isMulSidon_of_subset_mul {B C A' : Finset M}
    (hA' : (A' : Set M).IsMulSidon) (hsub : A' ⊆ B * C) :
    #A' ^ 2 ≤ #C * #A' + #C * #B * (#B - 1) := by
  obtain ⟨E, hEsub, hErect, hEcard⟩ := exists_rectFree_of_isMulSidon_of_subset_mul hA' hsub
  simpa only [hEcard] using hErect.card_sq_le hEsub

/-- Square-root upper bound for a finite multiplicative Sidon set `A' ⊆ B * C` in a cancellative
commutative monoid: `#A' ≤ #B * √#C + #C`. -/
@[to_additive
/-- Square-root upper bound for a finite additive Sidon set `A' ⊆ B + C` in a cancellative additive
commutative monoid: `#A' ≤ #B * √#C + #C`. -/]
theorem card_le_of_isMulSidon_of_subset_mul {B C A' : Finset M}
    (hA' : (A' : Set M).IsMulSidon) (hsub : A' ⊆ B * C) :
    (#A' : ℝ) ≤ (#B : ℝ) * Real.sqrt (#C : ℝ) + (#C : ℝ) := by
  obtain ⟨E, hEsub, hErect, hEcard⟩ := exists_rectFree_of_isMulSidon_of_subset_mul hA' hsub
  simpa only [hEcard] using hErect.card_le_mul_sqrt_add hEsub

/-- Swapped square-root upper bound for a finite multiplicative Sidon set `A' ⊆ B * C` in a
cancellative commutative monoid: `#A' ≤ #C * √#B + #B`. -/
@[to_additive
/-- Swapped square-root upper bound for a finite additive Sidon set `A' ⊆ B + C` in a cancellative
additive commutative monoid: `#A' ≤ #C * √#B + #B`. -/]
theorem card_le_of_isMulSidon_of_subset_mul_swap {B C A' : Finset M}
    (hA' : (A' : Set M).IsMulSidon) (hsub : A' ⊆ B * C) :
    (#A' : ℝ) ≤ (#C : ℝ) * Real.sqrt (#B : ℝ) + (#B : ℝ) := by
  obtain ⟨E, hEsub, hErect, hEcard⟩ := exists_rectFree_of_isMulSidon_of_subset_mul hA' hsub
  simpa only [hEcard] using hErect.card_le_mul_sqrt_add_swap hEsub

end SidonSubsetProduct

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity positive witness on the nontrivial product `Fin 2 × Fin 2`: there exists a
nonempty rectangle-free subset of cardinality `3`. -/
theorem exists_isRectFree_fin_two :
    ∃ E : Finset (Fin 2 × Fin 2), #E = 3 ∧ E.IsRectFree := by
  refine ⟨{(0, 0), (0, 1), (1, 0)}, by decide, ?_⟩
  decide

/-- Non-tautology negative witness on the nontrivial product `Fin 2 × Fin 2`: the full grid is not
rectangle-free. -/
theorem exists_not_isRectFree_fin_two :
    ∃ E : Finset (Fin 2 × Fin 2), ¬E.IsRectFree := by
  refine ⟨Finset.univ, ?_⟩
  decide

end Witnesses

end Finset
