module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Supersaturation, Rademacher's Theorem, and Bipartite Thresholds

This module establishes quantitative triangle-counting theorems and chromatic thresholds for finite
simple graphs on canonical `Mathlib` carriers:

1. **Moon–Moser / Goodman finite triangle count bound**: every `n`-vertex graph with `m` edges
   contains at least `(4m / (3n)) * (m - n² / 4)` triangles, with Mantel's edge bound
   `m ≤ ⌊n² / 4⌋` for triangle-free graphs as an immediate corollary.
2. **Rademacher's triangle theorem**: every `n`-vertex graph with at least `⌊n² / 4⌋ + 1` edges
   contains at least `⌊n / 2⌋` triangles.
3. **Andrásfai–Erdős–Sós theorem**: every `n`-vertex triangle-free graph with minimum degree
   `δ(G) > 2n / 5` is bipartite.
4. **Non-bipartite triangle-free edge bound**: every `n`-vertex non-bipartite triangle-free graph
   has at most `(n - 1)² / 4 + 1` edges.
5. **Sharpness witnesses**: `cycleGraph 5` witnesses tightness of both Andrásfai–Erdős–Sós and the
   non-bipartite triangle-free edge bound.

## Main declarations

- `SimpleGraph.sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three`: double-counting
  identity equating the sum of codegrees over ordered adjacent pairs to `6` times the number of
  triangles.
- `SimpleGraph.card_cliqueFinset_three_ge_of_edges`: Moon–Moser / Goodman triangle lower bound.
- `SimpleGraph.mantel_card_edgeFinset_le`: Mantel's theorem `G.edgeFinset.card ≤ n ^ 2 / 4`.
- `SimpleGraph.rademacher_triangle_count`: Rademacher's theorem (`≥ ⌊n / 2⌋` triangles).
- `SimpleGraph.isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree`,
  `SimpleGraph.isBipartite_of_cliqueFree_three_of_minDegree_gt`: Andrásfai–Erdős–Sós theorem.
- `SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three`: non-bipartite
  triangle-free edge bound `(n - 1)^2 / 4 + 1`.
- `SimpleGraph.cycleGraph_five_cliqueFree_three`, `SimpleGraph.not_isBipartite_cycleGraph_five`,
  `SimpleGraph.minDegree_cycleGraph_five`, `SimpleGraph.card_edgeFinset_cycleGraph_five`:
  sharpness witnesses on `C₅`.

## References

* Victor Falgas-Ravry, Klas Markström, Eero Räty, *Minimum degree conditions for rainbow
  triangles*, arXiv:2305.12772 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Triangle-Counting Double-Counting Identity -/

private lemma mem_cliqueFinset_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    s ∈ G.cliqueFinset 3 ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ s = {a, b, c} := by
  rw [G.mem_cliqueFinset_iff, G.isNClique_iff, Finset.card_eq_three]
  constructor
  · rintro ⟨hcl, a, b, c, hab, hac, hbc, rfl⟩
    refine ⟨a, b, c, ?_, ?_, ?_, rfl⟩
    · exact hcl (by simp) (by simp) hab
    · exact hcl (by simp) (by simp) hbc
    · exact hcl (by simp) (by simp) hac
  · rintro ⟨a, b, c, hab, hbc, hac, rfl⟩
    refine ⟨?_, a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact (huv rfl).elim | exact hab | exact hab.symm
      | exact hbc | exact hbc.symm | exact hac | exact hac.symm

private lemma six_mul_card_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * (G.cliqueFinset 3).card =
      (Finset.univ.filter fun q : V × V × V ↦
        G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2).card := by
  let C3 := G.cliqueFinset 3
  let T3 := Finset.univ.filter fun q : V × V × V ↦
    G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2
  let f : V × V × V → Finset V := fun q ↦ {q.1, q.2.1, q.2.2}
  have hf_maps : ∀ q ∈ T3, f q ∈ C3 := by
    intro q hq
    simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact (mem_cliqueFinset_three_iff G _).mpr ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.2, hq.2.1, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hf_maps]
  have hfib : ∀ s ∈ C3, (T3.filter fun q ↦ f q = s).card = 6 := by
    intro s hs
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := (mem_cliqueFinset_three_iff G s).mp hs
    have hne_ab : a ≠ b := hab.ne
    have hne_ac : a ≠ c := hac.ne
    have hne_bc : b ≠ c := hbc.ne
    let perms : Finset (V × V × V) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hset : T3.filter (fun q ↦ f q = {a, b, c}) = perms := by
      ext ⟨x, y, z⟩
      simp only [T3, perms, f, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, heq⟩
        have hx : x ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl
        all_goals first
          | exact (hxy.ne rfl).elim | exact (hxz.ne rfl).elim | exact (hyz.ne rfl).elim
          | exact Or.inl ⟨rfl, rfl, rfl⟩
          | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hab, hac, hbc⟩, rfl⟩
        · exact ⟨⟨hac, hab, hbc.symm⟩, by ext w; simp; tauto⟩
        · exact ⟨⟨hab.symm, hbc, hac⟩, by ext w; simp; tauto⟩
        · exact ⟨⟨hbc, hab.symm, hac.symm⟩, by ext w; simp; tauto⟩
        · exact ⟨⟨hac.symm, hbc.symm, hab⟩, by ext w; simp; tauto⟩
        · exact ⟨⟨hbc.symm, hac.symm, hab.symm⟩, by ext w; simp; tauto⟩
    rw [hset]
    change ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
      Finset (V × V × V)).card = 6
    repeat rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hne_bc,
      hne_ab.symm, hne_ac.symm, hne_bc.symm])]
    rw [Finset.card_singleton]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting identity for triangles: summing the number of common neighbors over all ordered
adjacent pairs `(u, v)` yields `6` times the number of triangles in `G`. -/
theorem sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.neighborFinset u ∩ G.neighborFinset v).card =
      6 * (G.cliqueFinset 3).card := by
  rw [six_mul_card_cliqueFinset_three]
  have h1 : (Finset.univ.filter fun q : V × V × V ↦
      G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2).card =
      ∑ u : V, ∑ v : V, ∑ w : V,
        if G.Adj u v ∧ G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Fintype.sum_prod_type _
  rw [h1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  trans ∑ v : V, if G.Adj u v then (G.neighborFinset u ∩ G.neighborFinset v).card else 0
  · rw [← Finset.sum_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte, true_and]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have h_inter : G.neighborFinset u ∩ G.neighborFinset v =
          Finset.univ.filter (fun w ↦ G.Adj u w ∧ G.Adj v w) := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [h_inter, Finset.sum_filter]
    · simp [huv]

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply hG {u, v, w}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

/-! ### 2. Moon–Moser / Goodman Triangle Bound and Mantel's Theorem -/

/-- **Moon–Moser / Goodman finite triangle count lower bound.** Every finite simple graph `G` on
`n` vertices with `m` edges contains at least `(4 * m) / (3 * n) * (m - n^2 / 4)` triangles. -/
theorem card_cliqueFinset_three_ge_of_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (4 * (G.edgeFinset.card : ℝ)) / (3 * Fintype.card V) *
        (G.edgeFinset.card - (Fintype.card V : ℝ) ^ 2 / 4) ≤
      (G.cliqueFinset 3).card := by
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  have h_pair : ∀ u v : V,
      (G.degree u : ℝ) + (G.degree v : ℝ) - (Fintype.card V : ℝ) ≤
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := fun u v ↦ by
    have h_ie : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) +
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) =
        (G.degree u : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using
        Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v))
    have h_le : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
    linarith
  have hsum :
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ((G.degree u : ℝ) + (G.degree v : ℝ) - (Fintype.card V : ℝ)) ≤
        6 * ((G.cliqueFinset 3).card : ℝ) := by
    have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ G.neighborFinset u) ↦ h_pair u v
    have heq : (∑ u : V, ∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ)) =
        6 * ((G.cliqueFinset 3).card : ℝ) := by
      exact_mod_cast sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three G
    exact hle.trans_eq heq
  have hlhs :
      (∑ u : V, ∑ v ∈ G.neighborFinset u,
        ((G.degree u : ℝ) + (G.degree v : ℝ) - (Fintype.card V : ℝ))) =
      2 * (∑ u : V, (G.degree u : ℝ) ^ 2) - 2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) := by
    have h1 : ∀ u : V, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) = (G.degree u : ℝ) ^ 2 := by
      intro u
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
    have h2 : (∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) =
        ∑ v : V, (G.degree v : ℝ) ^ 2 := by
      trans ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℝ) else 0
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter]
        have hnb : Finset.univ.filter (fun u ↦ G.Adj u v) = G.neighborFinset v := by
          ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        rw [hnb, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
    have h3 : (∑ u : V, ∑ _v ∈ G.neighborFinset u, (Fintype.card V : ℝ)) =
        2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) := by
      have hdeg : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc ∑ u : V, ∑ _v ∈ G.neighborFinset u, (Fintype.card V : ℝ)
          = ∑ u : V, (G.degree u : ℝ) * (Fintype.card V : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ = (∑ u : V, (G.degree u : ℝ)) * (Fintype.card V : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) := by rw [hdeg]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
    ring
  have hcs : (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    have hdeg : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsq_nonneg : (0 : ℝ) ≤
        ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
        2 * (Fintype.card V : ℝ) * (∑ u : V, (G.degree u : ℝ) ^ 2) -
          2 * (∑ u : V, (G.degree u : ℝ)) ^ 2 := by
      have hpt : ∀ u v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
          (G.degree u : ℝ) ^ 2 - 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) +
            (G.degree v : ℝ) ^ 2 := fun _ _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hexpand, hdeg] at hsq_nonneg
    linarith
  rw [hlhs] at hsum
  have hkey : 4 * (G.edgeFinset.card : ℝ) *
      ((G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ^ 2 / 4) ≤
      3 * (Fintype.card V : ℝ) * ((G.cliqueFinset 3).card : ℝ) := by
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Mantel's theorem.** Every triangle-free finite simple graph on `n` vertices has at most
`⌊n^2 / 4⌋` edges. -/
theorem mantel_card_edgeFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  classical
  have htri : (G.cliqueFinset 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    exact hG s (G.mem_cliqueFinset_iff.mp hs)
  have hbound := card_cliqueFinset_three_ge_of_edges G
  rw [htri, Nat.cast_zero] at hbound
  by_cases hE : G.edgeFinset.card = 0
  · omega
  by_cases hV : Fintype.card V = 0
  · exfalso
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact hE (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _))
  have hE_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  have hfac : (0 : ℝ) < 4 * (G.edgeFinset.card : ℝ) / (3 * Fintype.card V) := by positivity
  have hle_real : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by nlinarith
  have hle_nat : 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    have : (4 * G.edgeFinset.card : ℝ) ≤ (Fintype.card V ^ 2 : ℝ) := by linarith
    exact_mod_cast this
  omega

/-! ### 3. Rademacher's Triangle Theorem -/

private lemma card_edgeFinset_induce_compl_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    G.edgeFinset.card + 1 =
      (G.induce ({a, b} : Set V)ᶜ).edgeFinset.card + G.degree a + G.degree b := by
  classical
  let W := ({a, b} : Set V)ᶜ
  let G' := G.induce W
  let emb : Sym2 W ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_in : Finset (Sym2 V) := G'.edgeFinset.map emb
  let E_a : Finset (Sym2 V) := (G.neighborFinset a).image fun x ↦ s(a, x)
  let E_b : Finset (Sym2 V) := (G.neighborFinset b).image fun x ↦ s(b, x)
  have hE_in_card : E_in.card = G'.edgeFinset.card := Finset.card_map emb
  have hE_a_card : E_a.card = G.degree a := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_image_of_injOn fun x _ y _ hxy ↦ by
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hE_b_card : E_b.card = G.degree b := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_image_of_injOn fun x _ y _ hxy ↦ by
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h_inter : E_a ∩ E_b = {s(a, b)} := by
    ext e
    simp only [E_a, E_b, Finset.mem_inter, Finset.mem_image, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hax, rfl⟩, ⟨y, hby, heq⟩⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hab.ne rfl).elim
      · rfl
    · rintro rfl
      exact ⟨⟨b, hab, rfl⟩, ⟨a, hab.symm, Sym2.eq_swap⟩⟩
  have h_disj : Disjoint E_in (E_a ∪ E_b) := by
    rw [Finset.disjoint_left]
    intro e he_in he_ab
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he_in
    induction e' using Sym2.ind with | _ x y =>
    have hmap : emb s(x, y) = s(x.val, y.val) := rfl
    rw [hmap] at he_ab
    simp only [E_a, E_b, Finset.mem_union, Finset.mem_image] at he_ab
    rcases he_ab with ⟨z, _, heq⟩ | ⟨z, _, heq⟩
    · have ha_mem : a ∈ s(x.val, y.val) := heq ▸ Sym2.mem_mk_left a z
      rw [Sym2.mem_iff] at ha_mem
      rcases ha_mem with h | h
      · exact x.property (h ▸ Or.inl rfl)
      · exact y.property (h ▸ Or.inl rfl)
    · have hb_mem : b ∈ s(x.val, y.val) := heq ▸ Sym2.mem_mk_left b z
      rw [Sym2.mem_iff] at hb_mem
      rcases hb_mem with h | h
      · exact x.property (h ▸ Or.inr rfl)
      · exact y.property (h ▸ Or.inr rfl)
  have h_union : E_in ∪ (E_a ∪ E_b) = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, E_in, Finset.mem_map, E_a, E_b, Finset.mem_image,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨e', he', heq⟩ | ⟨x, hax, heq⟩ | ⟨x, hbx, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
        have hmap : emb s(x, y) = s(x.val, y.val) := rfl
        rw [hmap] at heq
        rw [← heq]; exact he'
      · rw [← heq]; exact hax
      · rw [← heq]; exact hbx
    · intro huv
      by_cases hu : u = a
      · subst hu; exact Or.inr (Or.inl ⟨v, huv, rfl⟩)
      by_cases hv : v = a
      · subst hv; exact Or.inr (Or.inl ⟨u, huv.symm, Sym2.eq_swap⟩)
      by_cases hu' : u = b
      · subst hu'; exact Or.inr (Or.inr ⟨v, huv, rfl⟩)
      by_cases hv' : v = b
      · subst hv'; exact Or.inr (Or.inr ⟨u, huv.symm, Sym2.eq_swap⟩)
      have huW : u ∈ W := fun h ↦ h.elim hu hu'
      have hvW : v ∈ W := fun h ↦ h.elim hv hv'
      exact Or.inl ⟨s(⟨u, huW⟩, ⟨v, hvW⟩), huv, rfl⟩
  have hcard_union : (E_a ∪ E_b).card + 1 = G.degree a + G.degree b := by
    have h := Finset.card_union_add_card_inter E_a E_b
    rw [h_inter, Finset.card_singleton, hE_a_card, hE_b_card] at h
    exact h
  have htotal : G.edgeFinset.card = G'.edgeFinset.card + (E_a ∪ E_b).card := by
    rw [← h_union, Finset.card_union_of_disjoint h_disj, hE_in_card]
  change G.edgeFinset.card + 1 = G'.edgeFinset.card + G.degree a + G.degree b
  omega

private lemma rademacher_heavy_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (h1 : Fintype.card V < G.degree a + G.degree b)
    (h2 : Fintype.card V < G.degree b + G.degree c)
    (h3 : Fintype.card V < G.degree a + G.degree c) :
    Fintype.card V / 2 ≤ (G.cliqueFinset 3).card := by
  let T : Finset V := {a, b, c}
  let U : Finset V := Finset.univ \ T
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac.ne]
  have hU_card : U.card + 3 = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ, hT_card] at h
    exact h
  have hdeg_ext : ∀ p q r : V, T = {p, q, r} → G.Adj p q → G.Adj p r → G.Adj q r →
      (U.filter (G.Adj p)).card + 2 = G.degree p := by
    intro p q r hT_eq hpq hpr hqr
    have hfilt : U.filter (G.Adj p) = G.neighborFinset p \ {q, r} := by
      ext x
      simp only [U, hT_eq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hnot, hpx⟩
        exact ⟨hpx, fun h ↦ hnot (Or.inr h)⟩
      · rintro ⟨hpx, hnot⟩
        exact ⟨fun h ↦ h.elim (fun hxp ↦ hpx.ne hxp.symm) hnot, hpx⟩
    rw [hfilt]
    have hsub : ({q, r} : Finset V) ⊆ G.neighborFinset p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      exacts [hpq, hpr]
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hqr.ne] at hadd
    exact hadd
  have hda := hdeg_ext a b c rfl hab hac hbc
  have hdb := hdeg_ext b a c (by ext x; simp [T]; tauto) hab.symm hbc hac
  have hdc := hdeg_ext c a b (by ext x; simp [T]; tauto) hac.symm hbc.symm hab
  let U₁ := U.filter fun x ↦ G.Adj a x ∧ G.Adj b x
  let U₂ := U.filter fun x ↦ G.Adj b x ∧ G.Adj c x
  let U₃ := U.filter fun x ↦ G.Adj a x ∧ G.Adj c x
  have hpt : ∀ x ∈ U,
      (if G.Adj a x then 1 else 0) + (if G.Adj b x then 1 else 0) +
        (if G.Adj c x then 1 else 0) ≤
      (if G.Adj a x ∧ G.Adj b x then 1 else 0) + (if G.Adj b x ∧ G.Adj c x then 1 else 0) +
        (if G.Adj a x ∧ G.Adj c x then 1 else 0) + 1 := by
    intro x _
    by_cases ha : G.Adj a x <;> by_cases hb : G.Adj b x <;> by_cases hc : G.Adj c x <;>
      simp [ha, hb, hc]
  have hsum_le : (U.filter (G.Adj a)).card + (U.filter (G.Adj b)).card +
      (U.filter (G.Adj c)).card ≤ U₁.card + U₂.card + U₃.card + U.card := by
    have h := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul,
      mul_one] at h
    exact h
  let C₀ : Finset (Finset V) := {T}
  let C₁ := U₁.image fun x ↦ ({a, b, x} : Finset V)
  let C₂ := U₂.image fun x ↦ ({b, c, x} : Finset V)
  let C₃ := U₃.image fun x ↦ ({a, c, x} : Finset V)
  have hinj : ∀ p q : V, p ∈ T → q ∈ T → ∀ S : Finset V, S ⊆ U →
      (S.image fun x ↦ ({p, q, x} : Finset V)).card = S.card := by
    intro p q hp hq S hS
    refine Finset.card_image_of_injOn fun x hx y hy heq ↦ ?_
    have hxT : x ∉ T := (Finset.mem_sdiff.mp (hS hx)).2
    have hmem : x ∈ ({p, q, y} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (hxT hp).elim
    · exact (hxT hq).elim
    · rfl
  have hdisj : ∀ p₁ q₁ p₂ q₂ r : V, r ∈ ({p₁, q₁} : Finset V) → r ≠ p₂ → r ≠ q₂ → r ∈ T →
      ∀ S₁ S₂ : Finset V, S₂ ⊆ U →
      Disjoint (S₁.image fun x ↦ ({p₁, q₁, x} : Finset V))
        (S₂.image fun y ↦ ({p₂, q₂, y} : Finset V)) := by
    intro p₁ q₁ p₂ q₂ r hr₁ hr₂p hr₂q hrT S₁ S₂ hS₂
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hs₂
    have hyT : y ∉ T := (Finset.mem_sdiff.mp (hS₂ hy)).2
    have hmem : r ∈ ({p₂, q₂, y} : Finset V) := by
      rw [heq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ ⊢
      tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hr₂p rfl
    · exact hr₂q rfl
    · exact hyT hrT
  have hC₁ : C₁.card = U₁.card := hinj a b (by simp [T]) (by simp [T]) U₁ (Finset.filter_subset _ _)
  have hC₂ : C₂.card = U₂.card := hinj b c (by simp [T]) (by simp [T]) U₂ (Finset.filter_subset _ _)
  have hC₃ : C₃.card = U₃.card := hinj a c (by simp [T]) (by simp [T]) U₃ (Finset.filter_subset _ _)
  have hd12 : Disjoint C₁ C₂ :=
    hdisj a b b c a (by simp) hab.ne hac.ne (by simp [T]) U₁ U₂ (Finset.filter_subset _ _)
  have hd13 : Disjoint C₁ C₃ :=
    hdisj a b a c b (by simp) hab.ne.symm hbc.ne (by simp [T]) U₁ U₃ (Finset.filter_subset _ _)
  have hd23 : Disjoint C₂ C₃ :=
    hdisj b c a c b (by simp) hab.ne.symm hbc.ne (by simp [T]) U₂ U₃ (Finset.filter_subset _ _)
  have hd0 : Disjoint C₀ (C₁ ∪ (C₂ ∪ C₃)) := by
    rw [Finset.disjoint_left]
    intro s hs₀ hs
    rw [Finset.mem_singleton] at hs₀
    subst hs₀
    simp only [C₁, C₂, C₃, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩ <;>
      exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hx)).2 (heq ▸ by simp)
  have hsub : C₀ ∪ (C₁ ∪ (C₂ ∪ C₃)) ⊆ G.cliqueFinset 3 := by
    intro s hs
    simp only [C₀, C₁, C₂, C₃, U₁, U₂, U₃, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter] at hs
    rcases hs with rfl | ⟨x, ⟨_, hax, hbx⟩, rfl⟩ | ⟨x, ⟨_, hbx, hcx⟩, rfl⟩ |
        ⟨x, ⟨_, hax, hcx⟩, rfl⟩
    · exact (mem_cliqueFinset_three_iff G _).mpr ⟨a, b, c, hab, hbc, hac, rfl⟩
    · exact (mem_cliqueFinset_three_iff G _).mpr ⟨a, b, x, hab, hbx, hax, rfl⟩
    · exact (mem_cliqueFinset_three_iff G _).mpr ⟨b, c, x, hbc, hcx, hbx, rfl⟩
    · exact (mem_cliqueFinset_three_iff G _).mpr ⟨a, c, x, hac, hcx, hax, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd0,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
    Finset.card_union_of_disjoint hd23,
    Finset.card_singleton, hC₁, hC₂, hC₃] at hle
  omega

/-- **Rademacher's triangle theorem.** Every `n`-vertex finite simple graph with at least
`⌊n^2 / 4⌋ + 1` edges contains at least `⌊n / 2⌋` triangles. -/
theorem rademacher_triangle_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ^ 2 / 4 + 1 ≤ G.edgeFinset.card) :
    Fintype.card V / 2 ≤ (G.cliqueFinset 3).card := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · by_cases hn0 : n = 0
      · subst hn0
        exfalso
        have hle := G.card_edgeFinset_le_card_choose_two
        rw [hn] at h hle
        norm_num at h hle
        omega
      · have hnot_cf : ¬ G.CliqueFree 3 := fun hcf ↦ by
          have := mantel_card_edgeFinset_le G hcf
          omega
        have htri_pos : 0 < (G.cliqueFinset 3).card := by
          rw [Finset.card_pos]
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hnot_cf
          intro s hs
          have hmem : s ∈ G.cliqueFinset 3 := G.mem_cliqueFinset_iff.mpr hs
          rw [hemp] at hmem
          exact Finset.notMem_empty s hmem
        obtain ⟨T, hT⟩ := Finset.card_pos.mp htri_pos
        obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := (mem_cliqueFinset_three_iff G T).mp hT
        have hstep : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z →
            G.degree x + G.degree y ≤ n + 2 → (n + 2) / 2 ≤ (G.cliqueFinset 3).card := by
          intro x y z hxy hyz hxz hdeg
          let W := ({x, y} : Set V)ᶜ
          let G' := G.induce W
          have hW_card : Fintype.card W = n := by
            have hpair : Fintype.card ({x, y} : Set V) = 2 :=
              (Fintype.card_ofFinset ({x, y} : Finset V) (fun z ↦ by simp)).trans
                (Finset.card_pair hxy.ne)
            have hcompl : Fintype.card W = Fintype.card V - Fintype.card ({x, y} : Set V) :=
              Fintype.card_compl_set ({x, y} : Set V)
            omega
          have hE' : G.edgeFinset.card + 1 = G'.edgeFinset.card + G.degree x + G.degree y :=
            card_edgeFinset_induce_compl_pair G hxy
          have hdiv : (n + 2) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) := by
            have : (n + 2) ^ 2 = n ^ 2 + (n + 1) * 4 := by ring
            rw [this, Nat.add_mul_div_right _ _ (by omega)]
          have hE'_ge : Fintype.card W ^ 2 / 4 + 1 ≤ G'.edgeFinset.card := by
            rw [hW_card]; rw [hn, hdiv] at h; omega
          have hih := ih n (by omega) G' hE'_ge hW_card
          let emb : Finset W ↪ Finset V :=
            ⟨fun s ↦ s.map ⟨Subtype.val, Subtype.val_injective⟩,
              fun s₁ s₂ heq ↦ Finset.map_injective _ heq⟩
          have hsub : insert ({x, y, z} : Finset V) ((G'.cliqueFinset 3).map emb) ⊆
              G.cliqueFinset 3 := by
            intro s hs
            rw [Finset.mem_insert] at hs
            rcases hs with rfl | hs
            · exact (mem_cliqueFinset_three_iff G _).mpr ⟨x, y, z, hxy, hyz, hxz, rfl⟩
            · obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
              obtain ⟨p, q, r, hpq, hqr, hpr, rfl⟩ := (mem_cliqueFinset_three_iff G' s').mp hs'
              refine (mem_cliqueFinset_three_iff G _).mpr ⟨p.val, q.val, r.val, hpq, hqr, hpr, ?_⟩
              ext w
              change w ∈ Finset.map ⟨Subtype.val, Subtype.val_injective⟩ {p, q, r} ↔ _
              simp
          have hnotmem : ({x, y, z} : Finset V) ∉ (G'.cliqueFinset 3).map emb := by
            intro hm
            obtain ⟨s', _, heq⟩ := Finset.mem_map.mp hm
            have hx_mem : x ∈ s'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
              have : x ∈ emb s' := heq.symm ▸ by simp
              exact this
            obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hx_mem
            exact w.property (hw.symm ▸ Or.inl rfl)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map] at hle
          omega
        by_cases h1 : G.degree a + G.degree b ≤ n + 2
        · exact hstep a b c hab hbc hac h1
        by_cases h2 : G.degree b + G.degree c ≤ n + 2
        · exact hstep b c a hbc hac.symm hab.symm h2
        by_cases h3 : G.degree a + G.degree c ≤ n + 2
        · exact hstep a c b hac hbc.symm hab h3
        rw [← hn]
        exact rademacher_heavy_triangle G hab hbc hac (by omega) (by omega) (by omega)

/-! ### 4. Shortest Odd Cycle Lemma, Andrásfai–Erdős–Sós, and Non-Bipartite Edge Bound -/

private lemma exists_min_odd_cycle {V : Type*} (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    ∃ (k : ℕ) (c : ℕ → V),
      k % 2 = 1 ∧ (∀ n, c (n + k) = c n) ∧ (∀ n, G.Adj (c n) (c (n + 1))) ∧
      ∀ L : ℕ, L % 2 = 1 →
        (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L := by
  classical
  have h_odd : ∃ m : ℕ, ∃ c : ℕ → V,
      (∀ n, c (n + (2 * m + 1)) = c n) ∧ (∀ n, G.Adj (c n) (c (n + 1))) := by
    by_contra h_no
    let base : V → V := fun u ↦ Classical.choose (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_reach : ∀ u, G.Reachable u (base u) := fun u ↦
      Classical.choose_spec (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_eq : ∀ {u v : V}, G.Adj u v → base u = base v := by
      intro u v hadj
      have hpred : (fun w ↦ G.Reachable u w) = (fun w ↦ G.Reachable v w) := by
        ext w
        exact ⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩
      dsimp only [base]
      congr 1
    apply hnb
    refine ⟨⟨fun u ↦ ⟨(hbase_reach u).some.length % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
    intro u v hadj hcol
    have hlen_mod : (hbase_reach u).some.length % 2 = (hbase_reach v).some.length % 2 :=
      congrArg Fin.val hcol
    let p : G.Walk u (base u) := (hbase_reach u).some
    let q : G.Walk v (base u) := (hbase_reach v).some.copy rfl (hbase_eq hadj).symm
    have hq_len : q.length = (hbase_reach v).some.length := Walk.length_copy _ _ _
    let w : G.Walk u u := Walk.cons hadj (q.append p.reverse)
    have hw_len : w.length = 1 + (q.length + p.length) := by
      simp [w]; omega
    have hw_odd : w.length % 2 = 1 := by
      dsimp only [p] at hw_len; omega
    refine h_no ⟨w.length / 2, fun n ↦ w.getVert (n % w.length), ?_, ?_⟩
    · intro n
      dsimp only
      have hm : 2 * (w.length / 2) + 1 = w.length := by omega
      rw [hm, Nat.add_mod_right]
    · intro n
      dsimp only
      have hpos : 0 < w.length := by omega
      have hlt : n % w.length < w.length := Nat.mod_lt n hpos
      have hadj_step := w.adj_getVert_succ hlt
      by_cases hsucc : n % w.length + 1 < w.length
      · have hmod : (n + 1) % w.length = n % w.length + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsucc]
        rw [hmod]; exact hadj_step
      · have heq_len : n % w.length + 1 = w.length := by omega
        have hmod : (n + 1) % w.length = 0 := by
          rw [← Nat.mod_add_mod, heq_len, Nat.mod_self]
        rw [hmod, Walk.getVert_zero]
        rwa [heq_len, Walk.getVert_length] at hadj_step
  let m₀ := Nat.find h_odd
  obtain ⟨c, hc_per, hc_adj⟩ := Nat.find_spec h_odd
  refine ⟨2 * m₀ + 1, c, by omega, hc_per, hc_adj, fun L hL hEx ↦ ?_⟩
  have hL_eq : 2 * (L / 2) + 1 = L := by omega
  rw [← hL_eq] at hEx
  have hle : m₀ ≤ L / 2 := Nat.find_min' h_odd hEx
  omega

private lemma min_odd_cycle_props {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_tri : G.CliqueFree 3) {k : ℕ} {c : ℕ → V}
    (hk_odd : k % 2 = 1) (hk_per : ∀ n, c (n + k) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1)))
    (hk_min : ∀ L : ℕ, L % 2 = 1 →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L) :
    5 ≤ k ∧ Function.Injective (fun i : Fin k ↦ c i.val) ∧
      ∀ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card ≤ 2 := by
  have hk_ge_5 : 5 ≤ k := by
    by_contra hk_lt
    rcases (show k = 1 ∨ k = 3 by omega) with rfl | rfl
    · have h0 : c 1 = c 0 := by simpa using hk_per 0
      exact G.loopless.irrefl (c 0) (h0 ▸ hc_adj 0)
    · have h3 : c 3 = c 0 := by simpa using hk_per 0
      exact not_adj_of_cliqueFree_three h_tri (hc_adj 0) (h3 ▸ hc_adj 2).symm (hc_adj 1)
  have hshortcut : ∀ (a L : ℕ), 1 ≤ L → c (a + L) = c a →
      ∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro a L hL heq
    refine ⟨fun n ↦ c (a + n % L), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % L < L := Nat.mod_lt n (by omega)
    by_cases hs : n % L + 1 < L
    · have hmod : (n + 1) % L = n % L + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hs]
      rw [hmod, ← add_assoc]; exact hc_adj (a + n % L)
    · have heqL : n % L + 1 = L := by omega
      have hmod : (n + 1) % L = 0 := by rw [← Nat.mod_add_mod, heqL, Nat.mod_self]
      have hstep : a + n % L + 1 = a + L := by omega
      rw [hmod, add_zero, ← heq, ← hstep]
      exact hc_adj (a + n % L)
  have hinj : Function.Injective (fun i : Fin k ↦ c i.val) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    let d := j.val - i.val
    have h1 : c (i.val + d) = c i.val := by rw [show i.val + d = j.val by omega]; exact hij.symm
    have h2 : c (j.val + (k - d)) = c j.val := by
      rw [show j.val + (k - d) = i.val + k by omega, hk_per i.val]; exact hij
    by_cases hpar : d % 2 = 1
    · have := hk_min d hpar (hshortcut i.val d (by omega) h1); omega
    · have := hk_min (k - d) (by omega) (hshortcut j.val (k - d) (by omega) h2); omega
  have hchord : ∀ (u : V) (a L : ℕ), 1 ≤ L → G.Adj u (c a) → G.Adj u (c (a + L)) →
      ∃ c' : ℕ → V, (∀ n, c' (n + (L + 2)) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro u a L hL hu1 hu2
    let f : ℕ → V := fun r ↦ if r = 0 then u else c (a + r - 1)
    refine ⟨fun n ↦ f (n % (L + 2)), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
    by_cases hr0 : n % (L + 2) = 0
    · have hmod1 : (n + 1) % (L + 2) = 1 := by
        rw [← Nat.mod_add_mod, hr0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hr0, hmod1]; simpa [f] using hu1
    · by_cases hrL : n % (L + 2) = L + 1
      · have hmod0 : (n + 1) % (L + 2) = 0 := by rw [← Nat.mod_add_mod, hrL, Nat.mod_self]
        rw [hrL, hmod0]; simpa [f] using hu2.symm
      · have hmod : (n + 1) % (L + 2) = n % (L + 2) + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        simp only [f, hr0, show n % (L + 2) + 1 ≠ 0 by omega, ↓reduceIte]
        rw [show a + (n % (L + 2) + 1) - 1 = (a + n % (L + 2) - 1) + 1 by omega]
        exact hc_adj _
  have hpair : ∀ (u : V) (i j : ℕ), i < j → j < k → G.Adj u (c i) → G.Adj u (c j) →
      ((j - i) % 2 = 1 → k ≤ j - i + 2) ∧ ((j - i) % 2 = 0 → j - i ≤ 2) := by
    intro u i j hij hjk hui huj
    refine ⟨fun hodd ↦ hk_min (j - i + 2) (by omega)
      (hchord u i (j - i) (by omega) hui (by rwa [show i + (j - i) = j by omega])),
      fun heven ↦ ?_⟩
    have hmin := hk_min (k - (j - i) + 2) (by omega)
      (hchord u j (k - (j - i)) (by omega) huj
        (by rw [show j + (k - (j - i)) = i + k by omega, hk_per i]; exact hui))
    omega
  have htriple : ∀ (u : V) (x y z : ℕ), x < y → y < z → z < k →
      G.Adj u (c x) → G.Adj u (c y) → G.Adj u (c z) → False := by
    intro u x y z hxy hyz hzk hux huy huz
    have h1 := hpair u x y hxy (by omega) hux huy
    have h2 := hpair u y z hyz hzk huy huz
    have h3 := hpair u x z (by omega) hzk hux huz
    omega
  refine ⟨hk_ge_5, hinj, fun u ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  rw [Finset.two_lt_card] at hgt
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
  have hne_ab : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hne_ad : a.val ≠ d.val := fun h ↦ had (Fin.ext h)
  have hne_bd : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_ab with h1 | h1
  · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
    · exact htriple u a.val b.val d.val h1 h2 d.isLt ha hb hd
    · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
      · exact htriple u a.val d.val b.val h3 h2 b.isLt ha hd hb
      · exact htriple u d.val a.val b.val h3 h1 b.isLt hd ha hb
  · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
    · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
      · exact htriple u b.val a.val d.val h1 h3 d.isLt hb ha hd
      · exact htriple u b.val d.val a.val h2 h3 a.isLt hb hd ha
    · exact htriple u d.val b.val a.val h2 h1 a.isLt hd hb ha

/-- **Andrásfai–Erdős–Sós theorem (integer form).** Every triangle-free finite simple graph `G`
satisfying `2 * |V| < 5 * δ(G)` is bipartite. -/
theorem isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_tri : G.CliqueFree 3) (h_deg : 2 * Fintype.card V < 5 * G.minDegree) :
    G.IsBipartite := by
  classical
  by_contra hnb
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_cycle G hnb
  obtain ⟨hk_ge_5, -, hle2⟩ := min_odd_cycle_props h_tri hk_odd hk_per hc_adj hk_min
  have hsum_eq : ∑ i : Fin k, G.degree (c i.val) =
      ∑ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card := by
    have h1 : ∀ i : Fin k, G.degree (c i.val) =
        ∑ u : V, if G.Adj u (c i.val) then 1 else 0 := fun i ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    simp_rw [h1, Finset.card_filter]
    exact Finset.sum_comm
  have hlow : k * G.minDegree ≤ ∑ i : Fin k, G.degree (c i.val) := by
    calc k * G.minDegree = ∑ _i : Fin k, G.minDegree := by simp
      _ ≤ ∑ i : Fin k, G.degree (c i.val) := Finset.sum_le_sum fun i _ ↦ G.minDegree_le_degree _
  have hhigh : ∑ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card ≤
      2 * Fintype.card V := by
    calc ∑ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card
        ≤ ∑ _u : V, 2 := Finset.sum_le_sum fun u _ ↦ hle2 u
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have h5 : 5 * G.minDegree ≤ k * G.minDegree := Nat.mul_le_mul_right _ hk_ge_5
  omega

/-- **Andrásfai–Erdős–Sós theorem (real form).** Every `n`-vertex triangle-free finite simple graph
with minimum degree `δ(G) > 2n / 5` is bipartite. -/
theorem isBipartite_of_cliqueFree_three_of_minDegree_gt
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_tri : G.CliqueFree 3) (h_deg : (2 : ℝ) * Fintype.card V / 5 < G.minDegree) :
    G.IsBipartite := by
  apply isBipartite_of_cliqueFree_three_of_two_mul_lt_five_mul_minDegree G h_tri
  have hreal : ((2 * Fintype.card V : ℕ) : ℝ) < ((5 * G.minDegree : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

/-- **Non-bipartite triangle-free edge bound.** Every `n`-vertex non-bipartite triangle-free finite
simple graph has at most `(n - 1)^2 / 4 + 1` edges. -/
theorem card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_nonbip : ¬ G.IsBipartite) (h_tri : G.CliqueFree 3) :
    (G.edgeFinset.card : ℝ) ≤ ((Fintype.card V : ℝ) - 1) ^ 2 / 4 + 1 := by
  classical
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_cycle G h_nonbip
  obtain ⟨hk_ge_5, hc_inj, hle2⟩ := min_odd_cycle_props h_tri hk_odd hk_per hc_adj hk_min
  let S : Finset V := Finset.univ.image fun i : Fin k ↦ c i.val
  let R : Finset V := Finset.univ \ S
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hR_card : S.card + R.card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h
    change R.card + S.card = Fintype.card V at h
    omega
  have h_adj_S : ∀ u : V, (S.filter (G.Adj u)).card ≤ 2 := fun u ↦ by
    have heq : (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card =
        (S.filter (G.Adj u)).card := by
      refine Finset.card_bij (fun i _ ↦ c i.val) ?_ (fun _ _ _ _ h ↦ hc_inj h) ?_
      · intro i hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩
      · intro v hv
        obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvS
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
    rw [← heq]; exact hle2 u
  let A : V → V → ℕ := fun u v ↦ if G.Adj u v then 1 else 0
  have h2E : 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, A u v := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hsplit : ∑ u : V, ∑ v : V, A u v =
      (∑ u ∈ S, ∑ v ∈ S, A u v) + (∑ u ∈ S, ∑ v ∈ R, A u v) +
      (∑ u ∈ R, ∑ v ∈ S, A u v) + (∑ u ∈ R, ∑ v ∈ R, A u v) := by
    have hdisj : Disjoint S R := disjoint_sdiff_self_right
    have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have houter : ∀ f : V → ℕ, ∑ u : V, f u = ∑ u ∈ S, f u + ∑ u ∈ R, f u := fun f ↦ by
      rw [← Finset.sum_union hdisj, hunion]
    rw [houter]
    simp_rw [houter (A _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hSS : ∑ u ∈ S, ∑ v ∈ S, A u v ≤ 2 * k := by
    calc ∑ u ∈ S, ∑ v ∈ S, A u v
        = ∑ u ∈ S, (S.filter (G.Adj u)).card :=
          Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
      _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ ↦ h_adj_S u
      _ = 2 * k := by rw [Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
  have hRS : ∑ u ∈ R, ∑ v ∈ S, A u v ≤ 2 * R.card := by
    calc ∑ u ∈ R, ∑ v ∈ S, A u v
        = ∑ u ∈ R, (S.filter (G.Adj u)).card :=
          Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
      _ ≤ ∑ _u ∈ R, 2 := Finset.sum_le_sum fun u _ ↦ h_adj_S u
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hSR : ∑ u ∈ S, ∑ v ∈ R, A u v = ∑ u ∈ R, ∑ v ∈ S, A u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp [A, G.adj_comm]
  have hRR : ∑ u ∈ R, ∑ v ∈ R, A u v ≤ R.card ^ 2 / 2 := by
    let GR := G.induce (R : Set V)
    have hGR_tri : GR.CliqueFree 3 := by
      intro s hs
      refine h_tri (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simp [hs.card_eq]⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hs.isClique ha hb (fun hab ↦ hxy (congrArg Subtype.val hab))
    have hmantel := mantel_card_edgeFinset_le GR hGR_tri
    have hcardR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
    rw [hcardR] at hmantel
    have hsumR : ∑ u ∈ R, ∑ v ∈ R, A u v = 2 * GR.edgeFinset.card := by
      rw [← GR.sum_degrees_eq_twice_card_edges]
      rw [← Finset.sum_attach R]
      have h1 : ∀ u : {x // x ∈ R}, (∑ v ∈ R, A u.val v) = GR.degree u := fun u ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
        refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩)
          (fun v hv ↦ (GR.mem_neighborFinset u _).mpr (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
          (fun v hv ↦ ⟨v.val, Finset.mem_filter.mpr ⟨v.property, (GR.mem_neighborFinset u v).mp hv⟩,
            rfl⟩)
      simp_rw [h1]
      rw [← Finset.univ_eq_attach]
      rfl
    omega
  have htot : 2 * G.edgeFinset.card ≤ 2 * k + 4 * R.card + R.card ^ 2 / 2 := by omega
  have hreal : (2 * G.edgeFinset.card : ℝ) ≤
      2 * (k : ℝ) + 4 * (R.card : ℝ) + (R.card : ℝ) ^ 2 / 2 := by
    have hdiv : ((R.card ^ 2 / 2 : ℕ) : ℝ) ≤ (R.card : ℝ) ^ 2 / 2 := by
      have : (2 * (R.card ^ 2 / 2) : ℕ) ≤ R.card ^ 2 := Nat.mul_div_le _ 2
      have h2 : (2 * (R.card ^ 2 / 2 : ℕ) : ℝ) ≤ (R.card : ℝ) ^ 2 := by exact_mod_cast this
      linarith
    have htot_r : (2 * G.edgeFinset.card : ℝ) ≤
        (2 * k + 4 * R.card + R.card ^ 2 / 2 : ℕ) := by exact_mod_cast htot
    push_cast at htot_r
    linarith
  have hn_eq : (Fintype.card V : ℝ) = (k : ℝ) + (R.card : ℝ) := by
    exact_mod_cast (by omega : Fintype.card V = k + R.card)
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_5
  have hR0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  rw [hn_eq]
  nlinarith

/-! ### 5. Sharpness Witnesses on the 5-Cycle `C₅` -/

/-- The 5-cycle `cycleGraph 5` is triangle-free. -/
theorem cycleGraph_five_cliqueFree_three : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  have hmem : s ∈ (cycleGraph 5).cliqueFinset 3 := (cycleGraph 5).mem_cliqueFinset_iff.mpr hs
  have hemp : ((cycleGraph 5).cliqueFinset 3).card = 0 := by decide
  rw [Finset.card_eq_zero.mp hemp] at hmem
  exact Finset.notMem_empty s hmem

/-- The 5-cycle `cycleGraph 5` is non-bipartite, witnessing tightness of Andrásfai–Erdős–Sós
at `δ(C₅) = 2 = 2 * 5 / 5`. -/
theorem not_isBipartite_cycleGraph_five : ¬ (cycleGraph 5).IsBipartite := by
  rintro ⟨f⟩
  have h01 : (f 0).val ≠ (f 1).val := fun h ↦ f.valid (by decide) (Fin.ext h)
  have h12 : (f 1).val ≠ (f 2).val := fun h ↦ f.valid (by decide) (Fin.ext h)
  have h23 : (f 2).val ≠ (f 3).val := fun h ↦ f.valid (by decide) (Fin.ext h)
  have h34 : (f 3).val ≠ (f 4).val := fun h ↦ f.valid (by decide) (Fin.ext h)
  have h40 : (f 4).val ≠ (f 0).val := fun h ↦ f.valid (by decide) (Fin.ext h)
  omega

/-- Minimum degree of `cycleGraph 5` equals `2`. -/
theorem minDegree_cycleGraph_five : (cycleGraph 5).minDegree = 2 := by decide

/-- Edge count of `cycleGraph 5` equals `5 = (5 - 1)^2 / 4 + 1`, witnessing tightness of the
non-bipartite triangle-free edge bound. -/
theorem card_edgeFinset_cycleGraph_five : (cycleGraph 5).edgeFinset.card = 5 := by decide

end SimpleGraph
