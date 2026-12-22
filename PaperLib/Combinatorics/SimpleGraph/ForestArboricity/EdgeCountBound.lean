module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Edge-Count Arboricity Bounds (Dean–Hutchinson–Scheinerman)

This module proves the Dean–Hutchinson–Scheinerman (1991) edge-count upper bound on the forest
arboricity of a finite simple graph `G`: `arboricity G ≤ ⌈√(|E(G)| / 2)⌉₊`
(`PaperLib.SimpleGraph.arboricity_le_ceil_sqrt_half_ncard_edgeSet`), together with its
reduced-arboricity counterpart, the equivalent quadratic edge-count criterion
`|E(G)| ≤ 2 k^2 → arboricity G ≤ k`, low-edge-count corollaries (`|E(G)| ≤ 2` and `|E(G)| ≤ 8`),
exact arboricity formulas for complete and complete bipartite graphs, sharpness on every complete
graph `K_n`, and concrete `[Nontrivial]` witnesses (`K_4`, `K_5`, `K_{3,3}`, and `K_5 \ e`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main results

- **Quadratic and square-root edge-count bounds**:
  `PaperLib.SimpleGraph.arboricity_le_of_ncard_edgeSet_le_two_mul_sq`,
  `PaperLib.SimpleGraph.reducedArboricity_le_of_ncard_edgeSet_le_two_mul_sq_sub_one`,
  `PaperLib.SimpleGraph.arboricity_le_ceil_sqrt_half_ncard_edgeSet`,
  `PaperLib.SimpleGraph.reducedArboricity_le_ceil_sqrt_half_ncard_edgeSet_sub_one`.
- **Low-edge-count corollaries**:
  `PaperLib.SimpleGraph.arboricity_le_one_of_ncard_edgeSet_le_two`,
  `PaperLib.SimpleGraph.isAcyclic_of_ncard_edgeSet_le_two`,
  `PaperLib.SimpleGraph.arboricity_le_two_of_ncard_edgeSet_le_eight`,
  `PaperLib.SimpleGraph.reducedArboricity_le_one_of_ncard_edgeSet_le_eight`.
- **Complete graph sharpness and bipartite arboricity**:
  `PaperLib.SimpleGraph.arboricity_completeGraph_fin`,
  `PaperLib.SimpleGraph.arboricity_completeBipartiteGraph_fin`,
  `PaperLib.SimpleGraph.arboricity_completeGraph_eq_ceil_sqrt`.
- **Concrete `[Nontrivial]` witnesses**:
  `PaperLib.SimpleGraph.ncard_edgeSet_completeGraph_four`,
  `PaperLib.SimpleGraph.ceil_sqrt_half_ncard_edgeSet_completeGraph_four`,
  `PaperLib.SimpleGraph.arboricity_completeGraph_four`,
  `PaperLib.SimpleGraph.ncard_edgeSet_completeGraph_five`,
  `PaperLib.SimpleGraph.ceil_sqrt_half_ncard_edgeSet_completeGraph_five`,
  `PaperLib.SimpleGraph.arboricity_completeGraph_five`,
  `PaperLib.SimpleGraph.ncard_edgeSet_completeBipartiteGraph_three_three`,
  `PaperLib.SimpleGraph.ceil_sqrt_half_ncard_edgeSet_completeBipartiteGraph_three_three`,
  `PaperLib.SimpleGraph.reducedArboricity_completeBipartiteGraph_three_three`,
  `PaperLib.SimpleGraph.arboricity_completeBipartiteGraph_three_three`,
  `PaperLib.SimpleGraph.ncard_edgeSet_completeGraph_five_delete_edge`,
  `PaperLib.SimpleGraph.arboricity_completeGraph_five_delete_edge`.

## References

- A. M. Dean, J. P. Hutchinson, and E. R. Scheinerman (1991), *On the thickness and arboricity of
  a graph*, Journal of Combinatorial Theory, Series B **52**, no. 1, 147–151,
  `doi:10.1016/0095-8956(91)90100-x`.
- C. St. J. A. Nash-Williams (1964), *Decomposition of finite graphs into forests*, Journal of the
  London Mathematical Society **39**, 12, `doi:10.1112/jlms/s1-39.1.12`.
- R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
* Maria Axenovich, Michael Zheng, *Interval colorings of graphs -- coordinated and unstable
  no-wait schedules*, arXiv:2205.05947 (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, arboricity, edge count, Dean-Hutchinson-Scheinerman, Nash-Williams
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

/-! ### 1. Dean–Hutchinson–Scheinerman Edge-Count Bounds -/

section EdgeCountBounds

variable {V : Type*}

private lemma ncard_edgeSet_induce_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective
    (Copy.induce G S).mapEdgeSet (Copy.induce G S).mapEdgeSet.injective

private lemma two_mul_ncard_edgeSet_induce_le [Finite V] (G : SimpleGraph V) (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard ≤ #S * (#S - 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard ≤ (#S).choose 2 := by
    rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
    have hle := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle
  have hch : 2 * (#S).choose 2 = #S * (#S - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #S).two_dvd
  omega

private lemma ceil_sqrt_half_le_iff (m k : ℕ) :
    Nat.ceil (Real.sqrt ((m : ℝ) / 2)) ≤ k ↔ m ≤ 2 * k ^ 2 := by
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  refine ⟨fun ⟨_, _hsq⟩ ↦ ?_, fun hm ↦ ⟨Nat.cast_nonneg k, ?_⟩⟩
  · have hr : (m : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by linarith
    exact_mod_cast hr
  · have hr : (m : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hm
    linarith

/-- **Quadratic edge-count arboricity bound**: any finite simple graph with at most `2 * k ^ 2`
edges has forest arboricity at most `k`. -/
theorem arboricity_le_of_ncard_edgeSet_le_two_mul_sq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hE : G.edgeSet.ncard ≤ 2 * k ^ 2) : arboricity G ≤ k := by
  rw [arboricity_le_iff_maximalOneDensity_le, maximalOneDensity_def,
    maximalAlphaDensity_le_iff (by norm_num) (Nat.cast_nonneg k)]
  intro S hS
  have heS : (G.induce (S : Set V)).edgeSet.ncard ≤ k * (#S - 1) := by
    rcases le_or_gt #S (2 * k) with hle | hgt
    · have h2e := two_mul_ncard_edgeSet_induce_le G S
      have hmul : #S * (#S - 1) ≤ (2 * k) * (#S - 1) := Nat.mul_le_mul_right _ hle
      rw [mul_assoc] at hmul
      have h2le : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤ 2 * (k * (#S - 1)) := h2e.trans hmul
      omega
    · have hsub := (ncard_edgeSet_induce_le_ncard_edgeSet G (S : Set V)).trans hE
      have hk_sq : 2 * k ^ 2 = k * (2 * k) := by ring
      have hmul : k * (2 * k) ≤ k * (#S - 1) := Nat.mul_le_mul_left k (by omega)
      exact hsub.trans (hk_sq ▸ hmul)
  have hden : (0 : ℝ) < (#S : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    linarith
  rw [div_le_iff₀ hden]
  have heS_r : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (k : ℝ) * ((#S - 1 : ℕ) : ℝ) := by
    exact_mod_cast heS
  rwa [Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_one] at heS_r

/-- Reduced-arboricity version of
`PaperLib.SimpleGraph.arboricity_le_of_ncard_edgeSet_le_two_mul_sq`:
`|E(G)| ≤ 2 * k ^ 2` implies `reducedArboricity G ≤ k - 1`. -/
theorem reducedArboricity_le_of_ncard_edgeSet_le_two_mul_sq_sub_one [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hE : G.edgeSet.ncard ≤ 2 * k ^ 2) :
    reducedArboricity G ≤ k - 1 := by
  rw [reducedArboricity_def]
  exact Nat.sub_le_sub_right (arboricity_le_of_ncard_edgeSet_le_two_mul_sq hE) 1

/-- **Dean–Hutchinson–Scheinerman edge-count bound**: every finite simple graph `G` satisfies
`arboricity G ≤ ⌈√(|E(G)| / 2)⌉₊`. -/
theorem arboricity_le_ceil_sqrt_half_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    arboricity G ≤ Nat.ceil (Real.sqrt ((G.edgeSet.ncard : ℝ) / 2)) :=
  arboricity_le_of_ncard_edgeSet_le_two_mul_sq ((ceil_sqrt_half_le_iff _ _).mp le_rfl)

/-- **Dean–Hutchinson–Scheinerman bound for reduced arboricity**: every finite simple graph `G`
satisfies `reducedArboricity G ≤ ⌈√(|E(G)| / 2)⌉₊ - 1`. -/
theorem reducedArboricity_le_ceil_sqrt_half_ncard_edgeSet_sub_one [Finite V] (G : SimpleGraph V) :
    reducedArboricity G ≤ Nat.ceil (Real.sqrt ((G.edgeSet.ncard : ℝ) / 2)) - 1 := by
  rw [reducedArboricity_def]
  exact Nat.sub_le_sub_right (arboricity_le_ceil_sqrt_half_ncard_edgeSet G) 1

end EdgeCountBounds

/-! ### 2. Low-Edge-Count Corollaries -/

section SmallEdgeBounds

variable {V : Type*}

/-- Any finite simple graph with at most `2` edges has arboricity at most `1`. -/
theorem arboricity_le_one_of_ncard_edgeSet_le_two [Finite V] {G : SimpleGraph V}
    (hE : G.edgeSet.ncard ≤ 2) : arboricity G ≤ 1 :=
  arboricity_le_of_ncard_edgeSet_le_two_mul_sq (k := 1) (by omega)

/-- Any finite simple graph with at most `2` edges is acyclic. -/
theorem isAcyclic_of_ncard_edgeSet_le_two [Finite V] {G : SimpleGraph V}
    (hE : G.edgeSet.ncard ≤ 2) : G.IsAcyclic := by
  rw [← reducedArboricity_eq_zero_iff_isAcyclic, reducedArboricity_def]
  have hle := arboricity_le_one_of_ncard_edgeSet_le_two hE
  omega

/-- Any finite simple graph with at most `8` edges has arboricity at most `2`. -/
theorem arboricity_le_two_of_ncard_edgeSet_le_eight [Finite V] {G : SimpleGraph V}
    (hE : G.edgeSet.ncard ≤ 8) : arboricity G ≤ 2 :=
  arboricity_le_of_ncard_edgeSet_le_two_mul_sq (k := 2) (by omega)

/-- Any finite simple graph with at most `8` edges has reduced arboricity at most `1`. -/
theorem reducedArboricity_le_one_of_ncard_edgeSet_le_eight [Finite V] {G : SimpleGraph V}
    (hE : G.edgeSet.ncard ≤ 8) : reducedArboricity G ≤ 1 := by
  rw [reducedArboricity_def]
  exact Nat.sub_le_sub_right (arboricity_le_two_of_ncard_edgeSet_le_eight hE) 1

end SmallEdgeBounds

/-! ### 3. Complete Graph Sharpness and Complete Bipartite Arboricity -/

section FamilySharpness

private lemma ncard_edgeSet_completeGraph_fin (n : ℕ) :
    (completeGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [completeGraph_eq_top, ← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma ncard_edgeSet_completeBipartiteGraph_fin (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).edgeSet.ncard = m * n := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := Fin m) (W₂ := Fin n)
  rw [← (completeBipartiteGraph (Fin m) (Fin n)).edgeSet.toFinite.cast_ncard_eq,
    ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, Nat.card_fin, Nat.card_fin] at h
  exact_mod_cast h

/-- Exact forest arboricity of the complete graph `K_n` for `2 ≤ n`: `⌈n / 2⌉₊`. -/
theorem arboricity_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    arboricity (completeGraph (Fin n)) = Nat.ceil ((n : ℝ) / 2) := by
  have hne : (completeGraph (Fin n)).edgeSet.Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    rw [mem_edgeSet, completeGraph_eq_top, top_adj]
    intro h
    simp [Fin.ext_iff] at h
  have hadd := reducedArboricity_add_one_eq_arboricity hne
  rw [reducedArboricity_completeGraph_fin hn] at hadd
  have hpos : 1 ≤ Nat.ceil ((n : ℝ) / 2) := by
    rw [Nat.one_le_ceil_iff]
    have hnr : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  omega

/-- Exact forest arboricity of the complete bipartite graph `K_{m,n}` for `1 ≤ m` and `1 ≤ n`:
`⌈bipDensity m n⌉₊ = ⌈m * n / (m + n - 1)⌉₊`. -/
theorem arboricity_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    arboricity (completeBipartiteGraph (Fin m) (Fin n)) = Nat.ceil (bipDensity m n) := by
  have hne : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet.Nonempty := by
    refine ⟨s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hn⟩), ?_⟩
    simp [mem_edgeSet]
  have hadd := reducedArboricity_add_one_eq_arboricity hne
  rw [reducedArboricity_completeBipartiteGraph_fin hm hn] at hadd
  have hpos : 1 ≤ Nat.ceil (bipDensity m n) := by
    rw [Nat.one_le_ceil_iff, bipDensity_of_pos hm hn]
    have hmr : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hnr : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  omega

/-- **Universal sharpness on complete graphs**: for every `n : ℕ`, the Dean–Hutchinson–Scheinerman
bound is exact on `K_n`: `arboricity (completeGraph (Fin n)) = ⌈√(|E(K_n)| / 2)⌉₊`. -/
theorem arboricity_completeGraph_eq_ceil_sqrt (n : ℕ) :
    arboricity (completeGraph (Fin n)) =
      Nat.ceil (Real.sqrt (((completeGraph (Fin n)).edgeSet.ncard : ℝ) / 2)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : completeGraph (Fin 0) = ⊥ := by ext x; exact Fin.elim0 x
      simp [hbot]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hharb : arboricity (completeGraph (Fin (m + 1 + (m + 1)))) = m + 1 := by
        rw [arboricity_completeGraph_fin (by omega)]
        have hdiv : ((m + 1 + (m + 1) : ℕ) : ℝ) / 2 = ((m + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hdiv, Nat.ceil_natCast]
      have hceil :
          Nat.ceil (Real.sqrt (((completeGraph (Fin (m + 1 + (m + 1)))).edgeSet.ncard : ℝ) / 2)) =
            m + 1 := by
        have hch : 2 * (m + 1 + (m + 1)).choose 2 = (2 * m + 2) * (2 * m + 1) := by
          rw [Nat.choose_two_right]
          have heq : m + 1 + (m + 1) = 2 * m + 2 := by ring
          rw [heq, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * m + 2)).two_dvd
        refine le_antisymm ?_ ?_
        · rw [ceil_sqrt_half_le_iff, ncard_edgeSet_completeGraph_fin]
          nlinarith
        · by_contra! hlt
          have hle := (ceil_sqrt_half_le_iff _ _).mp (by omega :
            Nat.ceil (Real.sqrt
              (((completeGraph (Fin (m + 1 + (m + 1)))).edgeSet.ncard : ℝ) / 2)) ≤ m)
          rw [ncard_edgeSet_completeGraph_fin] at hle
          nlinarith
      exact hharb.trans hceil.symm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : completeGraph (Fin (2 * 0 + 1)) = ⊥ := by
        ext x y
        simp only [completeGraph_eq_top, top_adj, bot_adj, iff_false, not_not]
        exact Fin.ext (by have := x.isLt; have := y.isLt; omega)
      simp [hbot]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hharb : arboricity (completeGraph (Fin (2 * (m + 1) + 1))) = m + 2 := by
        rw [arboricity_completeGraph_fin (by omega)]
        refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
      have hceil :
          Nat.ceil (Real.sqrt (((completeGraph (Fin (2 * (m + 1) + 1))).edgeSet.ncard : ℝ) / 2)) =
            m + 2 := by
        have hch : 2 * (2 * (m + 1) + 1).choose 2 = (2 * m + 3) * (2 * m + 2) := by
          rw [Nat.choose_two_right]
          have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
          rw [heq, show 2 * m + 3 - 1 = 2 * m + 2 by omega]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * m + 3)).two_dvd
        refine le_antisymm ?_ ?_
        · rw [ceil_sqrt_half_le_iff, ncard_edgeSet_completeGraph_fin]
          nlinarith
        · by_contra! hlt
          have hle := (ceil_sqrt_half_le_iff _ _).mp (by omega :
            Nat.ceil (Real.sqrt
              (((completeGraph (Fin (2 * (m + 1) + 1))).edgeSet.ncard : ℝ) / 2)) ≤ m + 1)
          rw [ncard_edgeSet_completeGraph_fin] at hle
          nlinarith
      exact hharb.trans hceil.symm

end FamilySharpness

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete witness `K_4`: `(completeGraph (Fin 4)).edgeSet.ncard = 6`. -/
theorem ncard_edgeSet_completeGraph_four : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [ncard_edgeSet_completeGraph_fin]
  decide

/-- Concrete witness `K_4`: the Dean–Hutchinson–Scheinerman bound gives `⌈√(6 / 2)⌉₊ = 2`. -/
theorem ceil_sqrt_half_ncard_edgeSet_completeGraph_four :
    Nat.ceil (Real.sqrt (((completeGraph (Fin 4)).edgeSet.ncard : ℝ) / 2)) = 2 := by
  rw [ncard_edgeSet_completeGraph_four]
  refine le_antisymm ((ceil_sqrt_half_le_iff 6 2).mpr (by decide)) ?_
  by_contra! hlt
  have hle := (ceil_sqrt_half_le_iff 6 1).mp (by omega)
  omega

/-- Concrete witness `K_4`: `arboricity (completeGraph (Fin 4)) = 2`, matching `⌈√3⌉₊ = 2`. -/
theorem arboricity_completeGraph_four : arboricity (completeGraph (Fin 4)) = 2 := by
  rw [arboricity_completeGraph_fin (by decide)]
  norm_num

/-- Concrete witness `K_5`: `(completeGraph (Fin 5)).edgeSet.ncard = 10`. -/
theorem ncard_edgeSet_completeGraph_five : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
  rw [ncard_edgeSet_completeGraph_fin]
  decide

/-- Concrete witness `K_5`: the Dean–Hutchinson–Scheinerman bound gives `⌈√(10 / 2)⌉₊ = 3`. -/
theorem ceil_sqrt_half_ncard_edgeSet_completeGraph_five :
    Nat.ceil (Real.sqrt (((completeGraph (Fin 5)).edgeSet.ncard : ℝ) / 2)) = 3 := by
  rw [ncard_edgeSet_completeGraph_five]
  refine le_antisymm ((ceil_sqrt_half_le_iff 10 3).mpr (by decide)) ?_
  by_contra! hlt
  have hle := (ceil_sqrt_half_le_iff 10 2).mp (by omega)
  omega

/-- Concrete witness `K_5`: `arboricity (completeGraph (Fin 5)) = 3`, attaining equality in
`⌈√5⌉₊ = 3`. -/
theorem arboricity_completeGraph_five : arboricity (completeGraph (Fin 5)) = 3 := by
  rw [arboricity_completeGraph_fin (by decide)]
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩

/-- Concrete witness `K_{3,3}`: `(completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9`. -/
theorem ncard_edgeSet_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
  rw [ncard_edgeSet_completeBipartiteGraph_fin]

/-- Concrete witness `K_{3,3}`: the Dean–Hutchinson–Scheinerman bound gives `⌈√(9 / 2)⌉₊ = 3`. -/
theorem ceil_sqrt_half_ncard_edgeSet_completeBipartiteGraph_three_three :
    Nat.ceil
      (Real.sqrt (((completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard : ℝ) / 2)) = 3 := by
  rw [ncard_edgeSet_completeBipartiteGraph_three_three]
  refine le_antisymm ((ceil_sqrt_half_le_iff 9 3).mpr (by decide)) ?_
  by_contra! hlt
  have hle := (ceil_sqrt_half_le_iff 9 2).mp (by omega)
  omega

/-- Concrete witness `K_{3,3}`: `arboricity (completeBipartiteGraph (Fin 3) (Fin 3)) = 2`,
strictly below the Dean–Hutchinson–Scheinerman upper bound `⌈√(9 / 2)⌉₊ = 3`. -/
theorem arboricity_completeBipartiteGraph_three_three :
    arboricity (completeBipartiteGraph (Fin 3) (Fin 3)) = 2 := by
  rw [arboricity_completeBipartiteGraph_fin (by decide) (by decide),
    bipDensity_of_pos (by decide) (by decide)]
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩

/-- Concrete witness `K_{3,3}`:
`reducedArboricity (completeBipartiteGraph (Fin 3) (Fin 3)) = 1`. -/
theorem reducedArboricity_completeBipartiteGraph_three_three :
    reducedArboricity (completeBipartiteGraph (Fin 3) (Fin 3)) = 1 := by
  rw [reducedArboricity_def, arboricity_completeBipartiteGraph_three_three]

/-- Deleting one edge from `K_5` leaves `9` edges. -/
theorem ncard_edgeSet_completeGraph_five_delete_edge :
    ((completeGraph (Fin 5)).deleteEdges {s((0 : Fin 5), (1 : Fin 5))}).edgeSet.ncard = 9 := by
  classical
  let e : Sym2 (Fin 5) := s((0 : Fin 5), (1 : Fin 5))
  let G := (completeGraph (Fin 5)).deleteEdges {e}
  have he : e ∈ (completeGraph (Fin 5)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, completeGraph_eq_top, top_adj]
    decide
  have hsub : ({e} : Finset (Sym2 (Fin 5))) ⊆ (completeGraph (Fin 5)).edgeFinset :=
    Finset.singleton_subset_iff.mpr he
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hGfin : G.edgeFinset = (completeGraph (Fin 5)).edgeFinset \ {e} := by
    ext x
    simp [G, edgeSet_deleteEdges]
  have h5 : #(completeGraph (Fin 5)).edgeFinset = 10 := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_completeGraph_five]
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hGfin]
  rw [Finset.card_singleton, h5] at hsdiff
  omega

/-- Deleting one edge from `K_5` yields a `9`-edge graph with arboricity `3`, demonstrating that
the threshold `G.edgeSet.ncard ≤ 8` in
`PaperLib.SimpleGraph.arboricity_le_two_of_ncard_edgeSet_le_eight` cannot be relaxed to `9`. -/
theorem arboricity_completeGraph_five_delete_edge :
    arboricity ((completeGraph (Fin 5)).deleteEdges {s((0 : Fin 5), (1 : Fin 5))}) = 3 := by
  refine le_antisymm ?_ ?_
  · exact (arboricity_mono (deleteEdges_le _)).trans arboricity_completeGraph_five.le
  · have hbd := ncard_edgeSet_le_arboricity_mul
      ((completeGraph (Fin 5)).deleteEdges {s((0 : Fin 5), (1 : Fin 5))})
    rw [ncard_edgeSet_completeGraph_five_delete_edge, Nat.card_fin] at hbd
    omega

end Witnesses

end PaperLib.SimpleGraph
