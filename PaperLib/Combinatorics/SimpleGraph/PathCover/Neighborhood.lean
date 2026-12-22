module

public import PaperLib.Combinatorics.SimpleGraph.PathCover.Defs
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

import PaperLib.Combinatorics.SimpleGraph.PathCover.Basic
import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Clique Coronas, Exterior Neighborhood Independence Bounds, and Bounded-Diameter Independence

This module develops reusable structural bounds for induced neighborhoods and global
independence numbers under forbidden stars and clique coronas on `SimpleGraph`:

1. **Clique corona graphs and covering invariants (`def:pc_clique_corona`,
   `prop:pc_clique_corona`)**: the clique corona $K^*_m := K_m \circ K_1$ on `Fin m ⊕ Fin m`,
   induced-subgraph containment monotonicity for `cliqueCorona`, stars, and paths, connectedness,
   pendant degrees and independence number, and exact evaluations of `pathPartitionNum`,
   `pathCoverNum`, `cyclePartitionNum`, and `cycleCoverNum` on `cliqueCorona m` together with
   `pathPartitionNum_star`.
2. **Star–corona exterior neighborhood independence bound (`lem:pc_ext_neighbor_indep`)**: for
   every finite $\{K_{1,n}, K^*_n\}$-free graph `G` ($n \ge 2$) and `X : Set V` with
   `(G.induce X).indepNum ≤ α` ($\alpha \ge 1$),
   `(G.induce (extNeighborSet G X)).indepNum ≤ (n - 1) * cliqueRamsey n (α + 1) - 1`.
3. **Bounded-diameter independence bound (`thm:pc_cfkp_indep`)**: the iterated Ramsey sequence
   `PaperLib.SimpleGraph.extNeighborRamseySeq` and the Choi–Furuya–Kim–Park bound
   `G.indepNum ≤ ∑ i ∈ Finset.range (n - 1), extNeighborRamseySeq n 1 i` for finite connected
   $\{K_{1,n}, K^*_n, P_n\}$-free graphs ($n \ge 2$).
4. **Sharpness families (`prop:pc_neighborhood_witnesses`)**: infinite families of connected
   graphs (`completeBipartiteGraph Unit (Fin m)`, `cliqueCorona m`, and `pathGraph m`) showing
   that none of $K_{1,n}$, $K^*_n$, or $P_n$ can be omitted.

## Main definitions

- `PaperLib.SimpleGraph.cliqueCorona`: the clique corona graph $K^*_m := K_m \circ K_1$ on
  `Fin m ⊕ Fin m`.
- `PaperLib.SimpleGraph.cliqueCoronaTwoIsoPathGraphFour`: canonical graph isomorphism
  `cliqueCorona 2 ≃g pathGraph 4`.
- `PaperLib.SimpleGraph.extNeighborRamseySeq`: iterated exterior-neighborhood Ramsey bound
  sequence.

## Main results

- **Clique coronas and monotonicity**: `PaperLib.SimpleGraph.cliqueCorona_def`,
  `PaperLib.SimpleGraph.cliqueCorona_adj_inl_inl`,
  `PaperLib.SimpleGraph.cliqueCorona_adj_inl_inr`,
  `PaperLib.SimpleGraph.cliqueCorona_adj_inr_inl`,
  `PaperLib.SimpleGraph.cliqueCorona_adj_inr_inr`, `PaperLib.SimpleGraph.cliqueCorona_adj`,
  `PaperLib.SimpleGraph.cliqueCorona_indContained_of_le`,
  `PaperLib.SimpleGraph.star_indContained_of_le`,
  `PaperLib.SimpleGraph.pathGraph_indContained_of_le`,
  `PaperLib.SimpleGraph.connected_cliqueCorona`, `PaperLib.SimpleGraph.degree_cliqueCorona_inr`,
  `PaperLib.SimpleGraph.isIndepSet_range_inr_cliqueCorona`,
  `PaperLib.SimpleGraph.isNIndepSet_pendant_cliqueCorona`,
  `PaperLib.SimpleGraph.indepNum_cliqueCorona`.
- **Exact covering and partition evaluations**:
  `PaperLib.SimpleGraph.pathPartitionNum_cliqueCorona`,
  `PaperLib.SimpleGraph.pathCoverNum_cliqueCorona`,
  `PaperLib.SimpleGraph.cyclePartitionNum_cliqueCorona`,
  `PaperLib.SimpleGraph.cycleCoverNum_cliqueCorona`, `PaperLib.SimpleGraph.pathPartitionNum_star`.
- **Neighborhood and bounded-diameter independence bounds**:
  `PaperLib.SimpleGraph.indepNum_induce_extNeighborSet_le`,
  `PaperLib.SimpleGraph.one_le_extNeighborRamseySeq`,
  `PaperLib.SimpleGraph.indepNum_le_sum_extNeighborRamseySeq_of_connected`.
- **Sharpness components**: `PaperLib.SimpleGraph.connected_star`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_star_pathGraph_four`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_star_cliqueCorona_two`,
  `PaperLib.SimpleGraph.indepNum_star`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_cliqueCorona_star_three`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_cliqueCorona_pathGraph_five`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_pathGraph_star_three`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_cliqueCorona_three_pathGraph`,
  `PaperLib.SimpleGraph.isInducedSubgraphFree_pathGraph_cliqueCorona_two_iff`,
  `PaperLib.SimpleGraph.indepNum_pathGraph`.

## References

- I. Choi, M. Furuya, R. Kim, B. Park, *A Ramsey-type theorem for the matching number regarding
  connected graphs*, Discrete Math. 343 (2020), 111648,
  `doi:10.1016/j.disc.2019.111648`.
- S. Chiba, M. Furuya, *Ramsey-Type Results for Path Covers and Path Partitions*, Electron. J.
  Combin. 29 (2022), P1.14, `doi:10.37236/10639`.
- P. Erdős, A. Gyárfás, L. Pyber, *Vertex coverings by monochromatic cycles and trees*,
  J. Combin. Theory Ser. B 51 (1991), 90–95, `doi:10.1016/0095-8956(91)90007-7`.
- J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  London, 2008, `doi:10.1007/978-1-84628-970-5`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`.

## Tags

graph theory, clique corona, path cover, path partition, Ramsey theory, independence number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Clique Coronas, Induced Containment Monotonicity, and Covering Evaluations -/

section CliqueCorona

/-- The **clique corona** $K^*_m := K_m \circ K_1$ on `Fin m ⊕ Fin m`, where `Sum.inl i` represents
clique vertex $x_i$ and `Sum.inr i` represents its attached pendant vertex $y_i$. -/
@[expose] def cliqueCorona (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | i <;> rcases v with j | j <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u ↦ by rcases u with _i | _i <;> simp⟩

/-- Decidability of adjacency in `PaperLib.SimpleGraph.cliqueCorona`. -/
instance instDecidableRelCliqueCoronaAdj (m : ℕ) :
    DecidableRel (cliqueCorona m).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))
  | .inr _, .inr _ => isFalse id

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.cliqueCorona`. -/
lemma cliqueCorona_def (m : ℕ) :
    (cliqueCorona m).Adj = fun u v ↦
      match u, v with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma cliqueCorona_adj_inl_inl {m : ℕ} {i j : Fin m} :
    (cliqueCorona m).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =] lemma cliqueCorona_adj_inl_inr {m : ℕ} {i j : Fin m} :
    (cliqueCorona m).Adj (.inl i) (.inr j) ↔ i = j := Iff.rfl

@[simp, grind =] lemma cliqueCorona_adj_inr_inl {m : ℕ} {i j : Fin m} :
    (cliqueCorona m).Adj (.inr i) (.inl j) ↔ i = j := Iff.rfl

@[simp, grind =] lemma cliqueCorona_adj_inr_inr {m : ℕ} {i j : Fin m} :
    (cliqueCorona m).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- General adjacency characterization for `PaperLib.SimpleGraph.cliqueCorona`. -/
lemma cliqueCorona_adj {m : ℕ} {u v : Fin m ⊕ Fin m} :
    (cliqueCorona m).Adj u v ↔
      (∃ i j : Fin m, u = .inl i ∧ v = .inl j ∧ i ≠ j) ∨
      (∃ i : Fin m, (u = .inl i ∧ v = .inr i) ∨ (u = .inr i ∧ v = .inl i)) := by
  rcases u with i | i <;> rcases v with j | j <;> simp [eq_comm]

/-- Canonical graph isomorphism `cliqueCorona 2 ≃g pathGraph 4` tracing `.inr 0 - .inl 0 - .inl 1 -
.inr 1` to `0 - 1 - 2 - 3`. -/
@[expose] def cliqueCoronaTwoIsoPathGraphFour : cliqueCorona 2 ≃g pathGraph 4 where
  toFun
    | .inr ⟨0, _⟩ => 0
    | .inl ⟨0, _⟩ => 1
    | .inl ⟨1, _⟩ => 2
    | .inr ⟨1, _⟩ => 3
  invFun
    | ⟨0, _⟩ => .inr 0
    | ⟨1, _⟩ => .inl 0
    | ⟨2, _⟩ => .inl 1
    | ⟨3, _⟩ => .inr 1
  left_inv u := by rcases u with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;> decide

@[simp] lemma cliqueCoronaTwoIsoPathGraphFour_apply (u : Fin 2 ⊕ Fin 2) :
    cliqueCoronaTwoIsoPathGraphFour u =
      match u with
      | .inr ⟨0, _⟩ => 0
      | .inl ⟨0, _⟩ => 1
      | .inl ⟨1, _⟩ => 2
      | .inr ⟨1, _⟩ => 3 := rfl

@[simp] lemma cliqueCoronaTwoIsoPathGraphFour_symm_apply (k : Fin 4) :
    cliqueCoronaTwoIsoPathGraphFour.symm k =
      match k with
      | ⟨0, _⟩ => .inr 0
      | ⟨1, _⟩ => .inl 0
      | ⟨2, _⟩ => .inl 1
      | ⟨3, _⟩ => .inr 1 := rfl

/-- Monotonicity of `PaperLib.SimpleGraph.cliqueCorona` under induced subgraph containment: for
`m ≤ n`, `cliqueCorona m ⊴ cliqueCorona n`. -/
theorem cliqueCorona_indContained_of_le {m n : ℕ} (h : m ≤ n) :
    cliqueCorona m ⊴ cliqueCorona n := by
  refine ⟨⟨⟨Sum.map (Fin.castLE h) (Fin.castLE h),
    Sum.map_injective.mpr ⟨Fin.castLE_injective h, Fin.castLE_injective h⟩⟩, ?_⟩⟩
  rintro (i | i) (j | j) <;> simp [(Fin.castLE_injective h).eq_iff]

/-- Monotonicity of star graphs `completeBipartiteGraph Unit (Fin m)` under induced subgraph
containment for `m ≤ n`. -/
theorem star_indContained_of_le {m n : ℕ} (h : m ≤ n) :
    completeBipartiteGraph Unit (Fin m) ⊴ completeBipartiteGraph Unit (Fin n) := by
  refine ⟨⟨⟨Sum.map id (Fin.castLE h),
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective h⟩⟩, ?_⟩⟩
  rintro (⟨⟩ | i) (⟨⟩ | j) <;> simp

/-- Monotonicity of `SimpleGraph.pathGraph` under induced subgraph containment for `m ≤ n`. -/
theorem pathGraph_indContained_of_le {m n : ℕ} (h : m ≤ n) :
    pathGraph m ⊴ pathGraph n :=
  ⟨⟨Fin.castLEEmb h, by intro i j; simp [pathGraph_adj]⟩⟩

/-- For `1 ≤ m`, the clique corona `cliqueCorona m` is connected. -/
theorem connected_cliqueCorona {m : ℕ} (hm : 1 ≤ m) : (cliqueCorona m).Connected := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  have hreach : ∀ u : Fin m ⊕ Fin m, (cliqueCorona m).Reachable (.inl ⟨0, hm⟩) u := by
    have hinl : ∀ i : Fin m, (cliqueCorona m).Reachable (.inl ⟨0, hm⟩) (.inl i) := fun i ↦
      if hi : i = ⟨0, hm⟩ then hi ▸ Reachable.refl _
      else (cliqueCorona_adj_inl_inl.mpr (Ne.symm hi)).reachable
    rintro (i | i)
    · exact hinl i
    · exact (hinl i).trans (cliqueCorona_adj_inl_inr.mpr rfl).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The open neighborhood of pendant vertex `Sum.inr i` in `cliqueCorona m` is `{Sum.inl i}`. -/
@[simp] lemma neighborSet_cliqueCorona_inr (m : ℕ) (i : Fin m) :
    (cliqueCorona m).neighborSet (.inr i) = {.inl i} := by
  ext v; rcases v with j | j <;> simp [eq_comm]

/-- Every pendant vertex `Sum.inr i` in `cliqueCorona m` has degree `1`. -/
@[simp] theorem degree_cliqueCorona_inr (m : ℕ) (i : Fin m) :
    (cliqueCorona m).degree (.inr i) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (cliqueCorona m).neighborFinset (.inr i) = {.inl i} := by
    ext v; rcases v with j | j <;> simp [eq_comm]
  rw [hnf, Finset.card_singleton]

/-- The set `Set.range Sum.inr` of pendant vertices in `cliqueCorona m` is independent. -/
theorem isIndepSet_range_inr_cliqueCorona (m : ℕ) :
    (cliqueCorona m).IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; simp

/-- The pendant vertex finset `Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩` is an `m`-independent
set in `cliqueCorona m`. -/
theorem isNIndepSet_pendant_cliqueCorona (m : ℕ) :
    (cliqueCorona m).IsNIndepSet m (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  refine ⟨fun u hu v hv _ ↦ ?_, by simp⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  simp

/-- The independence number of `cliqueCorona m` is `m`. -/
@[simp, grind =] theorem indepNum_cliqueCorona (m : ℕ) : (cliqueCorona m).indepNum = m := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (cliqueCorona m).exists_isNIndepSet_indepNum
    let π : Fin m ⊕ Fin m → Fin m := Sum.elim id id
    have hπ_inj : Function.Injective (fun u : S ↦ π u.val) := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      by_contra hne
      have huv : u ≠ v := fun h ↦ hne (Subtype.ext h)
      have hadj : (cliqueCorona m).Adj u v := by
        rcases u with i | i <;> rcases v with j | j <;>
          simp only [π, Sum.elim_inl, Sum.elim_inr, id_eq] at heq
        · exact absurd (congrArg Sum.inl heq) huv
        · exact cliqueCorona_adj_inl_inr.mpr heq
        · exact cliqueCorona_adj_inr_inl.mpr heq
        · exact absurd (congrArg Sum.inr heq) huv
      exact hS.isIndepSet hu hv huv hadj
    calc (cliqueCorona m).indepNum = Fintype.card S :=
          hS.card_eq.symm.trans (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective _ hπ_inj
      _ = m := Fintype.card_fin m
  · calc m = (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin m ⊕ Fin m)).card :=
          (isNIndepSet_pendant_cliqueCorona m).card_eq.symm
      _ ≤ (cliqueCorona m).indepNum :=
          (isNIndepSet_pendant_cliqueCorona m).isIndepSet.card_le_indepNum

private lemma pathCoverNum_cliqueCorona_lower (m : ℕ) :
    (m + 1) / 2 ≤ pathCoverNum (cliqueCorona m) := by
  classical
  have hdeg := card_deg_le_one_le_two_mul_pathCoverNum (cliqueCorona m)
  let pend : Finset (Fin m ⊕ Fin m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hsub : pend ⊆ Finset.univ.filter fun v ↦ (cliqueCorona m).degree v ≤ 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (degree_cliqueCorona_inr m i).le⟩
  have hcard : m ≤ (Finset.univ.filter fun v ↦ (cliqueCorona m).degree v ≤ 1).card := by
    calc m = pend.card := by simp [pend]
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- For `1 ≤ m`, the clique corona `cliqueCorona m` has `pathPartitionNum = (m + 1) / 2`. -/
theorem pathPartitionNum_cliqueCorona {m : ℕ} (hm : 1 ≤ m) :
    pathPartitionNum (cliqueCorona m) = (m + 1) / 2 := by
  classical
  let G := cliqueCorona m
  refine le_antisymm ?_
    ((pathCoverNum_cliqueCorona_lower m).trans (pathCoverNum_le_pathPartitionNum G))
  let pairWalk (a b : Fin m) (hab : a ≠ b) : G.Walk (.inr a) (.inr b) :=
    Walk.cons (v := .inl a) (cliqueCorona_adj_inr_inl.mpr rfl)
      (Walk.cons (v := .inl b) (cliqueCorona_adj_inl_inl.mpr hab)
        (Walk.cons (v := .inr b) (cliqueCorona_adj_inl_inr.mpr rfl) Walk.nil))
  have hpair_path : ∀ a b : Fin m, ∀ hab : a ≠ b, (pairWalk a b hab).IsPath :=
    fun a b hab ↦ Walk.IsPath.mk' (by simp [pairWalk, hab])
  let pairSub (j : ℕ) : G.Subgraph :=
    if hj : 2 * j + 1 < m then
      (pairWalk ⟨2 * j, by omega⟩ ⟨2 * j + 1, hj⟩
        (by intro h; simp only [Fin.ext_iff] at h; omega)).toSubgraph
    else ⊥
  let pairSubs : Finset G.Subgraph := (Finset.range (m / 2)).image pairSub
  let lastAdj : G.Adj (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (.inr ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := cliqueCorona_adj_inl_inr.mpr rfl
  let lastSub : G.Subgraph := lastAdj.toWalk.toSubgraph
  let P : Finset G.Subgraph := if Odd m then insert lastSub pairSubs else pairSubs
  let idx : Fin m ⊕ Fin m → ℕ := fun w ↦ (Sum.elim id id w).val / 2
  have hidx_pair : ∀ j < m / 2, ∀ w ∈ (pairSub j).verts, idx w = j := by
    intro j hj w hw
    have hj' : 2 * j + 1 < m := by omega
    simp only [pairSub, hj', ↓reduceDIte, Walk.mem_verts_toSubgraph, pairWalk, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [idx] <;> omega
  have hidx_last : Odd m → ∀ w ∈ lastSub.verts, idx w = m / 2 := by
    intro hodd w hw
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
    simp only [lastSub, Walk.mem_verts_toSubgraph, Adj.toWalk, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [idx] <;> omega
  have hmemP_sub : ∀ H ∈ P, (Odd m ∧ H = lastSub) ∨ H ∈ pairSubs := by
    intro H hH
    dsimp only [P] at hH
    split_ifs at hH with hodd
    · exact (Finset.mem_insert.mp hH).imp (fun h ↦ ⟨hodd, h⟩) id
    · exact Or.inr hH
  have hP : IsPathSubgraphPartition G P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · let i : Fin m := Sum.elim id id v
      by_cases hlt : i.val / 2 < m / 2
      · have hi' : 2 * (i.val / 2) + 1 < m := by omega
        refine ⟨pairSub (i.val / 2), ?_, ?_⟩
        · have hmem : pairSub (i.val / 2) ∈ pairSubs :=
            Finset.mem_image_of_mem pairSub (Finset.mem_range.mpr hlt)
          dsimp only [P]; split_ifs; exacts [Finset.mem_insert_of_mem hmem, hmem]
        · simp only [pairSub, hi', ↓reduceDIte, Walk.mem_verts_toSubgraph, pairWalk,
            Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
          rcases v with k | k
          · by_cases hev : k.val % 2 = 0
            · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext (by dsimp [i] at *; omega))))
            · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inl (Fin.ext (by dsimp [i] at *; omega)))))
          · by_cases hev : k.val % 2 = 0
            · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [i] at *; omega)))
            · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Fin.ext (by dsimp [i] at *; omega)))))
      · have hodd : Odd m := by rw [Nat.odd_iff]; have := i.isLt; omega
        have hieq : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
          Fin.ext (by have := i.isLt; dsimp; omega)
        refine ⟨lastSub, by dsimp only [P]; split_ifs; exact Finset.mem_insert_self _ _, ?_⟩
        rcases v with k | k <;> simp [lastSub, ← hieq, i]
    · rcases hmemP_sub H hH with ⟨_, rfl⟩ | hH'
      · exact IsPathSubgraph.of_isPath lastAdj.isPath_toWalk
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hH'
        have hj' : 2 * j + 1 < m := by have := Finset.mem_range.mp hj; omega
        have hab : (⟨2 * j, by omega⟩ : Fin m) ≠ ⟨2 * j + 1, hj'⟩ := by
          intro h; simp only [Fin.ext_iff] at h; omega
        change IsPathSubgraph G (pairSub j)
        dsimp only [pairSub]
        split_ifs
        exact IsPathSubgraph.of_isPath (hpair_path _ _ hab)
    · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
      rcases hmemP_sub H₁ hH₁ with ⟨hodd₁, rfl⟩ | hH₁' <;>
        rcases hmemP_sub H₂ hH₂ with ⟨hodd₂, rfl⟩ | hH₂'
      · rfl
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂'
        have := hidx_last hodd₁ w hw₁; have := hidx_pair b (Finset.mem_range.mp hb) w hw₂
        have := Finset.mem_range.mp hb; omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hH₁'
        have := hidx_pair a (Finset.mem_range.mp ha) w hw₁; have := hidx_last hodd₂ w hw₂
        have := Finset.mem_range.mp ha; omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hH₁'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂'
        rw [← hidx_pair a (Finset.mem_range.mp ha) w hw₁,
          ← hidx_pair b (Finset.mem_range.mp hb) w hw₂]
  have hP_card : P.card ≤ (m + 1) / 2 := by
    have hpairs_card : pairSubs.card ≤ m / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_range (m / 2))
    dsimp only [P]
    split_ifs with hodd
    · have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      have hle := Finset.card_insert_le lastSub pairSubs
      omega
    · have hm0 : m % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
      omega
  exact (pathPartitionNum_le_of_isPathPartition hP).trans hP_card

/-- For `1 ≤ m`, the clique corona `cliqueCorona m` has `pathCoverNum = (m + 1) / 2`. -/
theorem pathCoverNum_cliqueCorona {m : ℕ} (hm : 1 ≤ m) :
    pathCoverNum (cliqueCorona m) = (m + 1) / 2 :=
  le_antisymm
    ((pathCoverNum_le_pathPartitionNum _).trans_eq (pathPartitionNum_cliqueCorona hm))
    (pathCoverNum_cliqueCorona_lower m)

private lemma cycleCoverNum_cliqueCorona_lower (m : ℕ) :
    m ≤ cycleCoverNum (cliqueCorona m) := by
  let S : Finset (Fin m ⊕ Fin m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  calc m = S.card := by simp [S]
    _ ≤ cycleCoverNum (cliqueCorona m) := by
      refine card_indep_deg_le_one_le_cycleCoverNum (isNIndepSet_pendant_cliqueCorona m).isIndepSet
        fun v hv ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
      change ((cliqueCorona m).neighborSet (.inr i)).ncard ≤ 1
      rw [neighborSet_cliqueCorona_inr, Set.ncard_singleton]

/-- Every clique corona `cliqueCorona m` has `cyclePartitionNum = m`. -/
theorem cyclePartitionNum_cliqueCorona (m : ℕ) :
    cyclePartitionNum (cliqueCorona m) = m := by
  classical
  let G := cliqueCorona m
  refine le_antisymm ?_
    ((cycleCoverNum_cliqueCorona_lower m).trans (cycleCoverNum_le_cyclePartitionNum G))
  let edgeSub (i : Fin m) : G.Subgraph :=
    G.subgraphOfAdj (cliqueCorona_adj_inl_inr.mpr rfl : G.Adj (.inl i) (.inr i))
  let P : Finset G.Subgraph := Finset.univ.image edgeSub
  have hP : IsCyclePartition G P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · rcases v with i | i <;>
        exact ⟨edgeSub i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
          by simp [edgeSub, subgraphOfAdj_verts]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH
      exact isDegenerateCycleSubgraph_subgraphOfAdj _
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH₁
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hH₂
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
      simp only [edgeSub, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with hw₂ | hw₂ <;> cases hw₂ <;> rfl
  exact (cyclePartitionNum_le_of_isCyclePartition hP).trans
    (Finset.card_image_le.trans_eq (by simp))

/-- Every clique corona `cliqueCorona m` has `cycleCoverNum = m`. -/
theorem cycleCoverNum_cliqueCorona (m : ℕ) :
    cycleCoverNum (cliqueCorona m) = m :=
  le_antisymm
    ((cycleCoverNum_le_cyclePartitionNum _).trans_eq (cyclePartitionNum_cliqueCorona m))
    (cycleCoverNum_cliqueCorona_lower m)

private lemma eq_inl_of_two_adj_star {m : ℕ} {u a b : Unit ⊕ Fin m}
    (ha : (completeBipartiteGraph Unit (Fin m)).Adj u a)
    (hb : (completeBipartiteGraph Unit (Fin m)).Adj u b) (hab : a ≠ b) :
    u = .inl () := by
  rcases u with ⟨⟩ | i
  · rfl
  · rcases a with ⟨⟩ | j <;> rcases b with ⟨⟩ | k
    · exact absurd rfl hab
    · simp at hb
    · simp at ha
    · simp at ha

private lemma pathPartitionNum_star_le {m : ℕ} (hm2 : 2 ≤ m) :
    pathPartitionNum (completeBipartiteGraph Unit (Fin m)) ≤ m - 1 := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  let p₀ : K.Walk (.inr ⟨0, by omega⟩) (.inr ⟨1, hm2⟩) :=
    Walk.cons (v := .inl ()) (by simp [K])
      (Walk.cons (v := .inr ⟨1, hm2⟩) (by simp [K]) Walk.nil)
  have hp₀ : p₀.IsPath := Walk.IsPath.mk' (by simp [p₀, Fin.ext_iff])
  let rest : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 ≤ i.val
  let singletons : Finset K.Subgraph := rest.image fun i ↦ K.singletonSubgraph (.inr i)
  let P : Finset K.Subgraph := insert p₀.toSubgraph singletons
  have hP : IsPathSubgraphPartition K P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · rcases v with ⟨⟩ | i
      · exact ⟨p₀.toSubgraph, Finset.mem_insert_self _ _,
          by rw [Walk.mem_verts_toSubgraph]; simp [p₀]⟩
      · by_cases hi2 : 2 ≤ i.val
        · exact ⟨K.singletonSubgraph (.inr i), Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩)),
            by simp [singletonSubgraph_verts]⟩
        · refine ⟨p₀.toSubgraph, Finset.mem_insert_self _ _, ?_⟩
          rw [Walk.mem_verts_toSubgraph]
          have h01 : i.val = 0 ∨ i.val = 1 := by omega
          rcases h01 with h0 | h1
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp [p₀]
          · rw [show i = ⟨1, hm2⟩ from Fin.ext h1]; simp [p₀]
    · rcases Finset.mem_insert.mp hH with rfl | hH'
      · exact IsPathSubgraph.of_isPath hp₀
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH'
        exact isPathSubgraph_singletonSubgraph _
    · rcases Finset.mem_insert.mp hH₁ with rfl | hH₁' <;>
        rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
      · exact absurd rfl hne
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH₂'
        have hi2 := (Finset.mem_filter.mp hi).2
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₂; subst hw₂
        simp only [p₀, Walk.mem_verts_toSubgraph, Walk.support_cons, Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq, false_or,
          Fin.ext_iff] at hw₁
        rcases hw₁ with hw₁ | hw₁ <;> omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH₁'
        have hi2 := (Finset.mem_filter.mp hi).2
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₁; subst hw₁
        simp only [p₀, Walk.mem_verts_toSubgraph, Walk.support_cons, Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq, false_or,
          Fin.ext_iff] at hw₂
        rcases hw₂ with hw₂ | hw₂ <;> omega
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH₁'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hH₂'
        have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
        change Disjoint (K.singletonSubgraph (.inr i)).verts (K.singletonSubgraph (.inr j)).verts
        simp [singletonSubgraph_verts, hij]
  have hrest_card : rest.card = m - 2 := by
    let embRest : Fin (m - 2) ↪ Fin m :=
      ⟨fun k ↦ ⟨k.val + 2, by omega⟩, fun {a b} h ↦ Fin.ext <| by
        have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h; omega⟩
    have hbij : rest = Finset.univ.map embRest := by
      ext i
      simp only [rest, embRest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val - 2, by have := i.isLt; omega⟩, Fin.ext (by
        change i.val - 2 + 2 = i.val; omega)⟩,
        by rintro ⟨k, rfl⟩; change 2 ≤ k.val + 2; omega⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP_card : P.card ≤ m - 1 := by
    calc P.card ≤ singletons.card + 1 := Finset.card_insert_le _ _
      _ ≤ rest.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = m - 1 := by rw [hrest_card]; omega
  exact (pathPartitionNum_le_of_isPathPartition hP).trans hP_card

private lemma le_pathPartitionNum_star {m : ℕ} (hm2 : 2 ≤ m) :
    m - 1 ≤ pathPartitionNum (completeBipartiteGraph Unit (Fin m)) := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isPathPartition K)
  have : ∀ H : K.Subgraph, DecidablePred (· ∈ H.verts) := fun _ ↦ Classical.decPred _
  obtain ⟨H₀, hH₀P, hcH₀⟩ := hP.1.1 (.inl ())
  have hH₀_le : (Finset.univ.filter (· ∈ H₀.verts)).card ≤ 3 := by
    obtain ⟨k, ⟨e⟩⟩ := hP.1.2 H₀ hH₀P
    have hk : k + 1 ≤ 3 := by
      by_contra! hlt
      let inv := e.symm
      have hadj10 : K.Adj (inv ⟨1, by omega⟩).val (inv ⟨0, by omega⟩).val :=
        H₀.adj_sub (inv.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inr rfl)))
      have hadj12 : K.Adj (inv ⟨1, by omega⟩).val (inv ⟨2, by omega⟩).val :=
        H₀.adj_sub (inv.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      have hne02 : (inv ⟨0, by omega⟩).val ≠ (inv ⟨2, by omega⟩).val := fun h ↦ by
        have := inv.injective (Subtype.ext h); simp at this
      have hadj23 : K.Adj (inv ⟨2, by omega⟩).val (inv ⟨3, by omega⟩).val :=
        H₀.adj_sub (inv.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      have hne13 : (inv ⟨1, by omega⟩).val ≠ (inv ⟨3, by omega⟩).val := fun h ↦ by
        have := inv.injective (Subtype.ext h); simp at this
      have hu1 := eq_inl_of_two_adj_star hadj10 hadj12 hne02
      have hu2 := eq_inl_of_two_adj_star hadj12.symm hadj23 hne13
      have heq := inv.injective (Subtype.ext (hu1.trans hu2.symm))
      simp at heq
    calc (Finset.univ.filter (· ∈ H₀.verts)).card
        = Fintype.card H₀.verts := (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin (k + 1)) := Fintype.card_congr e.toEquiv
      _ = k + 1 := Fintype.card_fin (k + 1)
      _ ≤ 3 := hk
  have hother_le : ∀ H ∈ P.erase H₀, (Finset.univ.filter (· ∈ H.verts)).card ≤ 1 := by
    intro H hH
    have hHP := Finset.mem_of_mem_erase hH
    have hnot_inl : (.inl () : Unit ⊕ Fin m) ∉ H.verts :=
      fun hin ↦ Set.disjoint_left.mp (hP.2 hHP hH₀P (Finset.ne_of_mem_erase hH)) hin hcH₀
    obtain ⟨k, ⟨e⟩⟩ := hP.1.2 H hHP
    have hk0 : k = 0 := by
      by_contra hk
      have hadj01 : K.Adj (e.symm ⟨0, by omega⟩).val (e.symm ⟨1, by omega⟩).val :=
        H.adj_sub (e.symm.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      rcases a_eq : (e.symm ⟨0, by omega⟩).val with ⟨⟩ | i
      · exact hnot_inl (a_eq ▸ (e.symm ⟨0, by omega⟩).property)
      · rcases b_eq : (e.symm ⟨1, by omega⟩).val with ⟨⟩ | j
        · exact hnot_inl (b_eq ▸ (e.symm ⟨1, by omega⟩).property)
        · rw [a_eq, b_eq] at hadj01; simp [K] at hadj01
    calc (Finset.univ.filter (· ∈ H.verts)).card
        = Fintype.card H.verts := (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin (k + 1)) := Fintype.card_congr e.toEquiv
      _ ≤ 1 := by simp [hk0]
  have hcov : (Finset.univ : Finset (Unit ⊕ Fin m)) ⊆
      P.biUnion fun H ↦ Finset.univ.filter (· ∈ H.verts) := fun v _ ↦
    let ⟨H, hHP, hvH⟩ := hP.1.1 v
    Finset.mem_biUnion.mpr ⟨H, hHP, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvH⟩⟩
  have htotal : m + 1 ≤ P.card + 2 := by
    calc m + 1 = Fintype.card (Unit ⊕ Fin m) := by simp [add_comm]
      _ ≤ (P.biUnion fun H ↦ Finset.univ.filter (· ∈ H.verts)).card := Finset.card_le_card hcov
      _ ≤ ∑ H ∈ P, (Finset.univ.filter (· ∈ H.verts)).card := Finset.card_biUnion_le
      _ = (Finset.univ.filter (· ∈ H₀.verts)).card +
            ∑ H ∈ P.erase H₀, (Finset.univ.filter (· ∈ H.verts)).card :=
          (Finset.add_sum_erase P _ hH₀P).symm
      _ ≤ 3 + ∑ _H ∈ P.erase H₀, 1 := Nat.add_le_add hH₀_le (Finset.sum_le_sum hother_le)
      _ = 3 + (P.card - 1) := by simp [Finset.card_erase_of_mem hH₀P]
      _ = P.card + 2 := by have := Finset.card_pos.mpr ⟨H₀, hH₀P⟩; omega
  rw [pathPartitionNum_def, ← hcard]
  omega

/-- For `1 ≤ m`, the star `completeBipartiteGraph Unit (Fin m)` has
`pathPartitionNum = max (m - 1) 1`. -/
theorem pathPartitionNum_star {m : ℕ} (hm : 1 ≤ m) :
    pathPartitionNum (completeBipartiteGraph Unit (Fin m)) = max (m - 1) 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have : Nonempty (Unit ⊕ Fin 1) := ⟨.inl ()⟩
    simpa using (pathCoverNum_eq_one_iff_pathPartitionNum_eq_one _).mp (pathCoverNum_star le_rfl)
  · rw [max_eq_left (by omega : 1 ≤ m - 1)]
    exact le_antisymm (pathPartitionNum_star_le hm2) (le_pathPartitionNum_star hm2)

end CliqueCorona

/-! ### 2. Star–Corona Exterior Neighborhood Independence Bound -/

section ExtNeighborBound

variable {V : Type*}

private lemma two_le_cliqueRamsey_of_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 2 ≤ β) :
    2 ≤ cliqueRamsey n β := by
  calc 2 = cliqueRamsey 2 2 := (cliqueRamsey_two_left (by decide)).symm
    _ ≤ cliqueRamsey n β := cliqueRamsey_mono hn hβ

private lemma exists_star_emb_of_card_lt [Finite V] {G : SimpleGraph V}
    {n R : ℕ} (hn : 2 ≤ n) {X₀ Y : Finset V}
    (hdisj : Disjoint X₀ Y) (hY_indep : G.IsIndepSet (Y : Set V))
    (hY_card : Y.card = (n - 1) * R)
    (hY_cov : ∀ y ∈ Y, ∃ x ∈ X₀, G.Adj x y) (hX₀_lt : X₀.card < R) :
    completeBipartiteGraph Unit (Fin n) ⊴ G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let NY (x : V) : Finset V := Y.filter (G.Adj x ·)
  have hcov : Y ⊆ X₀.biUnion NY := fun y hy ↦ by
    obtain ⟨x, hx, hadj⟩ := hY_cov y hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
  have hex_x : ∃ x₀ ∈ X₀, n ≤ (NY x₀).card := by
    by_contra! hle
    have hsum : (n - 1) * R ≤ X₀.card * (n - 1) := by
      calc (n - 1) * R = Y.card := hY_card.symm
        _ ≤ (X₀.biUnion NY).card := Finset.card_le_card hcov
        _ ≤ ∑ x ∈ X₀, (NY x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X₀, (n - 1) := Finset.sum_le_sum fun x hx ↦ by have := hle x hx; omega
        _ = X₀.card * (n - 1) := by simp
    have hlt_mul : X₀.card * (n - 1) < R * (n - 1) :=
      Nat.mul_lt_mul_of_pos_right hX₀_lt (by omega)
    rw [mul_comm R (n - 1)] at hlt_mul
    omega
  obtain ⟨x₀, hx₀, hnx₀⟩ := hex_x
  obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hnx₀
  let eZ : Fin n ≃ Z := (Fintype.equivFinOfCardEq (by simp [hZ_card])).symm
  let f : Unit ⊕ Fin n → V
    | .inl () => x₀
    | .inr i => (eZ i).val
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | i) (⟨⟩ | j) h <;> dsimp [f] at h
    · rfl
    · have hzY : (eZ j).val ∈ Y := (Finset.mem_filter.mp (hZ_sub (eZ j).property)).1
      exact absurd (h ▸ hx₀) (Finset.disjoint_right.mp hdisj hzY)
    · have hzY : (eZ i).val ∈ Y := (Finset.mem_filter.mp (hZ_sub (eZ i).property)).1
      exact absurd (h.symm ▸ hx₀) (Finset.disjoint_right.mp hdisj hzY)
    · exact congrArg Sum.inr (eZ.injective (Subtype.ext h))
  refine ⟨{ toFun := f, inj' := hf_inj, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (f a) (f b) ↔ (completeBipartiteGraph Unit (Fin n)).Adj a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · simp [f]
  · exact ⟨fun _ ↦ by simp, fun _ ↦ (Finset.mem_filter.mp (hZ_sub (eZ j).property)).2⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ((Finset.mem_filter.mp (hZ_sub (eZ i).property)).2).symm⟩
  · refine ⟨fun hadj ↦ ?_, fun h ↦ by simp at h⟩
    by_cases hij : i = j
    · subst hij; exact (G.loopless.irrefl _ hadj).elim
    · exact (hY_indep (Finset.mem_filter.mp (hZ_sub (eZ i).property)).1
        (Finset.mem_filter.mp (hZ_sub (eZ j).property)).1
        (fun h ↦ hij (eZ.injective (Subtype.ext h))) hadj).elim

private lemma exists_cliqueCorona_emb_of_cliqueRamsey_le [Finite V]
    {G : SimpleGraph V} {n α : ℕ} {X : Set V} (hX : (G.induce X).indepNum ≤ α)
    {X₀ Y : Finset V} (hX₀_sub : (X₀ : Set V) ⊆ X)
    (hY_notX : ∀ y ∈ Y, y ∉ X) (hY_indep : G.IsIndepSet (Y : Set V))
    (hY_ext : (Y : Set V) ⊆ extNeighborSet G (X₀ : Set V))
    (hX₀_min : ∀ A : Finset V, (A : Set V) ⊆ X → (Y : Set V) ⊆ extNeighborSet G (A : Set V) →
      X₀.card ≤ A.card)
    (hR_le : cliqueRamsey n (α + 1) ≤ X₀.card) :
    cliqueCorona n ⊴ G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let m := X₀.card
  let eX : Fin m ≃ X₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe X₀)).symm
  let C : TopEdgeLabeling (Fin m) (Fin 2) := EdgeLabeling.mk
    (fun i j _ ↦ if G.Adj (eX i).val (eX j).val then 0 else 1)
    (fun i j _ ↦ by simp only [adj_comm])
  have hram := isEdgeRamsey₂_iff.mp (cliqueRamsey_le_iff.mp hR_le) C
  rcases hram with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · let g : Fin n → V := fun i ↦ (eX (f i)).val
    have hg_mem : ∀ i, g i ∈ X₀ := fun i ↦ (eX (f i)).property
    have hg_inj : Function.Injective g :=
      fun i j h ↦ f.injective (eX.injective (Subtype.ext h))
    have hg_adj : ∀ {i j : Fin n}, i ≠ j → G.Adj (g i) (g j) := by
      intro i j hij
      have hcol := f.toHom.map_adj (by simpa [top_adj] using hij)
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp hcol
      simp only [C, EdgeLabeling.get_mk] at hget
      split_ifs at hget with hadj
      · exact hadj
      · exact absurd hget (by decide)
    have hex_priv : ∀ i : Fin n, ∃ y ∈ Y, G.Adj (g i) y ∧
        ∀ x ∈ X₀.erase (g i), ¬ G.Adj x y := by
      intro i
      let A := X₀.erase (g i)
      have hA_sub : (A : Set V) ⊆ X :=
        (Finset.coe_subset.mpr (Finset.erase_subset (g i) X₀)).trans hX₀_sub
      have hA_card : A.card < X₀.card := Finset.card_erase_lt_of_mem (hg_mem i)
      have hnot_ext : ¬ ((Y : Set V) ⊆ extNeighborSet G (A : Set V)) :=
        fun hcov ↦ (hX₀_min A hA_sub hcov).not_gt hA_card
      obtain ⟨y, hyY, hy_not⟩ := Set.not_subset.mp hnot_ext
      have hy_notA : y ∉ (A : Set V) := fun hyA ↦ hY_notX y hyY (hA_sub hyA)
      have hno_adj_A : ∀ x ∈ A, ¬ G.Adj x y := fun x hx hadj ↦
        hy_not ((mem_extNeighborSet G (A : Set V) y).mpr ⟨hy_notA, x, hx, hadj⟩)
      obtain ⟨_, x, hxX₀, hadj⟩ := (mem_extNeighborSet G (X₀ : Set V) y).mp (hY_ext hyY)
      have hxg : x = g i := by
        by_contra hne
        exact hno_adj_A x (Finset.mem_erase.mpr ⟨hne, hxX₀⟩) hadj
      exact ⟨y, hyY, hxg ▸ hadj, hno_adj_A⟩
    choose y hyY hy_adj hy_priv using hex_priv
    have hy_not_other : ∀ {i j : Fin n}, i ≠ j → ¬ G.Adj (g i) (y j) := fun {i j} hij ↦
      hy_priv j (g i) (Finset.mem_erase.mpr ⟨hg_inj.ne hij, hg_mem i⟩)
    have hy_inj : Function.Injective y := by
      intro i j hij; by_contra hne; exact hy_not_other hne (hij ▸ hy_adj i)
    let φ : Fin n ⊕ Fin n → V := Sum.elim g y
    have hφ_inj : Function.Injective φ := by
      rintro (i | i) (j | j) h <;> dsimp [φ] at h
      · exact congrArg Sum.inl (hg_inj h)
      · exact absurd (h ▸ hX₀_sub (hg_mem i)) (hY_notX (y j) (hyY j))
      · exact absurd (h.symm ▸ hX₀_sub (hg_mem j)) (hY_notX (y i) (hyY i))
      · exact congrArg Sum.inr (hy_inj h)
    refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
    intro a b
    change G.Adj (φ a) (φ b) ↔ (cliqueCorona n).Adj a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [φ, Sum.elim_inl, cliqueCorona_adj_inl_inl]
      exact ⟨fun hadj hij ↦ G.ne_of_adj hadj (congrArg g hij), fun hij ↦ hg_adj hij⟩
    · simp only [φ, Sum.elim_inl, Sum.elim_inr, cliqueCorona_adj_inl_inr]
      exact ⟨fun h ↦ by_contra fun hij ↦ hy_not_other hij h, fun h ↦ h ▸ hy_adj i⟩
    · simp only [φ, Sum.elim_inr, Sum.elim_inl, cliqueCorona_adj_inr_inl]
      exact ⟨fun h ↦ by_contra fun hij ↦ hy_not_other (Ne.symm hij) h.symm,
        fun h ↦ h ▸ (hy_adj i).symm⟩
    · simp only [φ, Sum.elim_inr, cliqueCorona_adj_inr_inr, iff_false]
      by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · exact hY_indep (hyY i) (hyY j) (hy_inj.ne hij)
  · exfalso
    let toX (t : Fin (α + 1)) : X := ⟨(eX (f t)).val, hX₀_sub (eX (f t)).property⟩
    let embX : Fin (α + 1) ↪ X :=
      ⟨toX, fun {a b} h ↦ by
        have hv : (eX (f a)).val = (eX (f b)).val := congrArg (Subtype.val : X → V) h
        exact f.injective (eX.injective (Subtype.ext hv))⟩
    let S : Finset X := Finset.univ.map embX
    have hS_card : S.card = α + 1 := by simp [S]
    have hS_indep : (G.induce X).IsIndepSet (S : Set X) := by
      intro u hu v hv huv
      obtain ⟨t₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      have ht : t₁ ≠ t₂ := fun h ↦ huv (congrArg embX h)
      have hcol := f.toHom.map_adj (by simpa [top_adj] using ht)
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f t₁) (f t₂)).mp hcol
      simp only [C, EdgeLabeling.get_mk] at hget
      split_ifs at hget with hadj
      · exact absurd hget (by decide)
      · exact hadj
    have hle := hS_indep.card_le_indepNum
    omega

/-- **Star–Corona Exterior Neighborhood Independence Bound**: for `2 ≤ n` and `1 ≤ α`, if `G` is a
finite `{K_{1, n}, cliqueCorona n}`-free simple graph and `X ⊆ V` satisfies
`(G.induce X).indepNum ≤ α`, then
`(G.induce (extNeighborSet G X)).indepNum ≤ (n - 1) * cliqueRamsey n (α + 1) - 1`. -/
theorem indepNum_induce_extNeighborSet_le [Finite V] {G : SimpleGraph V} {n α : ℕ}
    (hn : 2 ≤ n) (hα : 1 ≤ α)
    (hstar : G.IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin n)))
    (hcor : G.IsInducedSubgraphFree (cliqueCorona n))
    (X : Set V) (hX : (G.induce X).indepNum ≤ α) :
    (G.induce (extNeighborSet G X)).indepNum ≤ (n - 1) * cliqueRamsey n (α + 1) - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set R := cliqueRamsey n (α + 1)
  have hR : 2 ≤ R := two_le_cliqueRamsey_of_le hn (by omega)
  by_contra! hgt
  have hge : (n - 1) * R ≤ (G.induce (extNeighborSet G X)).indepNum := by
    have : 2 ≤ (n - 1) * R := by
      calc 2 = 1 * 2 := by decide
        _ ≤ (n - 1) * R := Nat.mul_le_mul (by omega) hR
    omega
  obtain ⟨S₀, hS₀⟩ := (G.induce (extNeighborSet G X)).exists_isNIndepSet_indepNum
  let S₁ : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₁_card : (n - 1) * R ≤ S₁.card := by simpa [S₁, hS₀.card_eq] using hge
  obtain ⟨Y, hY_sub_S₁, hY_card⟩ := Finset.exists_subset_card_eq hS₁_card
  have hY_extX : (Y : Set V) ⊆ extNeighborSet G X := by
    intro y hy
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := Finset.mem_map.mp (hY_sub_S₁ hy)
    exact hu
  have hY_notX : ∀ y ∈ Y, y ∉ X := fun y hy ↦
    ((mem_extNeighborSet G X y).mp (hY_extX hy)).1
  have hY_indep : G.IsIndepSet (Y : Set V) := by
    intro a ha b hb hab hadj
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (hY_sub_S₁ ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (hY_sub_S₁ hb)
    exact hS₀.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
  let valid (A : Finset V) : Prop :=
    (A : Set V) ⊆ X ∧ (Y : Set V) ⊆ extNeighborSet G (A : Set V)
  let A_full : Finset V := Finset.univ.filter (· ∈ X)
  have hA_full_coe : (A_full : Set V) = X := by ext v; simp [A_full]
  have hA_full : valid A_full := ⟨hA_full_coe.le, hA_full_coe ▸ hY_extX⟩
  obtain ⟨X₀, ⟨hX₀_sub, hY_ext⟩, hX₀_card⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ A : Finset V, valid A ∧ A.card = k})
      ⟨A_full.card, A_full, hA_full, rfl⟩
  have hX₀_min : ∀ A : Finset V, (A : Set V) ⊆ X →
      (Y : Set V) ⊆ extNeighborSet G (A : Set V) → X₀.card ≤ A.card := fun A h1 h2 ↦
    hX₀_card ▸ Nat.sInf_le ⟨A, ⟨h1, h2⟩, rfl⟩
  by_cases hlt : X₀.card < R
  · have hdisj : Disjoint X₀ Y :=
      Finset.disjoint_right.mpr fun y hy hx ↦ hY_notX y hy (hX₀_sub hx)
    have hcov : ∀ y ∈ Y, ∃ x ∈ X₀, G.Adj x y := fun y hy ↦
      ((mem_extNeighborSet G (X₀ : Set V) y).mp (hY_ext hy)).2
    exact hstar (exists_star_emb_of_card_lt hn hdisj hY_indep hY_card hcov hlt)
  · exact hcor (exists_cliqueCorona_emb_of_cliqueRamsey_le hX hX₀_sub hY_notX hY_indep
      hY_ext hX₀_min (not_lt.mp hlt))

end ExtNeighborBound

/-! ### 3. Bounded-Diameter Independence Bound (Choi–Furuya–Kim–Park) -/

section BoundedDiameterBound

variable {V : Type*}

/-- Iterated exterior-neighborhood Ramsey sequence given by `extNeighborRamseySeq n α₀ 0 = α₀` and
recurrence `(n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ i + 1) - 1`. -/
@[expose] noncomputable def extNeighborRamseySeq (n α₀ : ℕ) : ℕ → ℕ
  | 0 => α₀
  | i + 1 => (n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ i + 1) - 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.extNeighborRamseySeq`. -/
lemma extNeighborRamseySeq_def (n α₀ i : ℕ) :
    extNeighborRamseySeq n α₀ i =
      match i with
      | 0 => α₀
      | j + 1 => (n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ j + 1) - 1 := by
  cases i <;> rfl

@[simp, grind =]
lemma extNeighborRamseySeq_zero (n α₀ : ℕ) : extNeighborRamseySeq n α₀ 0 = α₀ := rfl

@[simp, grind =] lemma extNeighborRamseySeq_succ (n α₀ i : ℕ) :
    extNeighborRamseySeq n α₀ (i + 1) =
      (n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ i + 1) - 1 := rfl

/-- For `2 ≤ n` and `1 ≤ α₀`, every term of `extNeighborRamseySeq n α₀` is at least `1`. -/
theorem one_le_extNeighborRamseySeq {n α₀ : ℕ} (hn : 2 ≤ n) (hα₀ : 1 ≤ α₀) (i : ℕ) :
    1 ≤ extNeighborRamseySeq n α₀ i := by
  induction i with
  | zero => exact hα₀
  | succ j ih =>
    rw [extNeighborRamseySeq_succ]
    have hR : 2 ≤ cliqueRamsey n (extNeighborRamseySeq n α₀ j + 1) :=
      two_le_cliqueRamsey_of_le hn (by omega)
    have hmul : 2 ≤ (n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ j + 1) := by
      calc 2 = 1 * 2 := by decide
        _ ≤ (n - 1) * cliqueRamsey n (extNeighborRamseySeq n α₀ j + 1) :=
            Nat.mul_le_mul (by omega) hR
    omega

/-- **Bounded-Diameter Independence Bound** (Choi–Furuya–Kim–Park): for `2 ≤ n`, every finite
connected `{K_{1, n}, cliqueCorona n, pathGraph n}`-free simple graph `G` satisfies
`G.indepNum ≤ ∑ i ∈ Finset.range (n - 1), extNeighborRamseySeq n 1 i`. -/
theorem indepNum_le_sum_extNeighborRamseySeq_of_connected [Finite V] {G : SimpleGraph V}
    {n : ℕ} (hn : 2 ≤ n) (hconn : G.Connected)
    (hstar : G.IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin n)))
    (hcor : G.IsInducedSubgraphFree (cliqueCorona n))
    (hpath : G.IsInducedSubgraphFree (pathGraph n)) :
    G.indepNum ≤ ∑ i ∈ Finset.range (n - 1), extNeighborRamseySeq n 1 i := by
  obtain ⟨x₀⟩ := hconn.nonempty
  let X (i : ℕ) : Set V := {y : V | G.dist x₀ y = i}
  have hcov : (⋃ i ∈ Finset.range (n - 1), X i) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_univ, iff_true]
    refine ⟨G.dist x₀ y, ?_, rfl⟩
    obtain ⟨p, hp, hlen⟩ := hconn.exists_isInducedPath_length_eq_dist x₀ y
    by_contra! hge
    have hn_le : n ≤ p.length + 1 := by omega
    exact hpath ((pathGraph_indContained_of_le hn_le).trans hp.pathGraphEmbedding.isIndContained)
  have hstep : ∀ i : ℕ, X (i + 1) ⊆ extNeighborSet G (X i) := by
    intro i y hy
    have hdist : G.dist x₀ y = i + 1 := hy
    rw [mem_extNeighborSet]
    refine ⟨fun h0 ↦ by change G.dist x₀ y = i at h0; omega, ?_⟩
    obtain ⟨p, hp_len⟩ := (hconn x₀ y).exists_walk_length_eq_dist
    have hrev_len : p.reverse.length = i + 1 := by rw [Walk.length_reverse, hp_len, hdist]
    cases hr : p.reverse with
    | nil => rw [hr] at hrev_len; simp at hrev_len
    | @cons _ z _ hyz q =>
      rw [hr, Walk.length_cons] at hrev_len
      have hq_len : q.length = i := by omega
      have hdist_le : G.dist x₀ z ≤ i :=
        (dist_le q.reverse).trans_eq (by rw [Walk.length_reverse, hq_len])
      obtain ⟨w, hw_len⟩ := (hconn x₀ z).exists_walk_length_eq_dist
      have hdist_ge : i + 1 ≤ G.dist x₀ z + 1 := by
        calc i + 1 = G.dist x₀ y := hdist.symm
          _ ≤ (w.concat hyz.symm).length := dist_le _
          _ = G.dist x₀ z + 1 := by rw [Walk.length_concat, hw_len]
      exact ⟨z, by change G.dist x₀ z = i; omega, hyz.symm⟩
  have hbound : ∀ i : ℕ, (G.induce (X i)).indepNum ≤ extNeighborRamseySeq n 1 i := by
    intro i
    induction i with
    | zero =>
      have : Unique (X 0) :=
        ⟨⟨⟨x₀, dist_self⟩⟩, fun ⟨a, ha⟩ ↦ Subtype.ext <| by
          obtain ⟨wa, hwa⟩ := (hconn x₀ a).exists_walk_length_eq_dist
          exact (Walk.eq_of_length_eq_zero (hwa.trans ha)).symm⟩
      calc (G.induce (X 0)).indepNum ≤ (G.induce (X 0)).homogNum := indepNum_le_homogNum _
        _ ≤ Nat.card (X 0) := homogNum_le_natCard _
        _ = 1 := Nat.card_unique
    | succ j ih =>
      rw [extNeighborRamseySeq_succ]
      exact (indepNum_induce_le_of_subset (hstep j)).trans
        (indepNum_induce_extNeighborSet_le hn (one_le_extNeighborRamseySeq hn le_rfl j)
          hstar hcor (X j) ih)
  exact (indepNum_le_sum_induce G (Finset.range (n - 1)) X hcov).trans
    (Finset.sum_le_sum fun i _ ↦ hbound i)

end BoundedDiameterBound

/-! ### 4. Sharpness Witnesses -/

section SharpnessWitnesses

/-- Every star graph `completeBipartiteGraph Unit (Fin m)` is connected. -/
theorem connected_star (m : ℕ) : (completeBipartiteGraph Unit (Fin m)).Connected :=
  starGraph_inl_unitMk ▸ connected_starGraph (Sum.inl () : Unit ⊕ Fin m)

/-- Every star graph `completeBipartiteGraph Unit (Fin m)` is induced-`pathGraph 4`-free. -/
theorem isInducedSubgraphFree_star_pathGraph_four (m : ℕ) :
    (completeBipartiteGraph Unit (Fin m)).IsInducedSubgraphFree (pathGraph 4) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h10 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 0)
  have h12 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
  have h23 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
  have hu1 := eq_inl_of_two_adj_star h10 h12 (f.injective.ne (by decide))
  have hu2 := eq_inl_of_two_adj_star h12.symm h23 (f.injective.ne (by decide))
  exact absurd (f.injective (hu1.trans hu2.symm)) (by decide)

/-- Every star graph `completeBipartiteGraph Unit (Fin m)` is induced-`cliqueCorona 2`-free. -/
theorem isInducedSubgraphFree_star_cliqueCorona_two (m : ℕ) :
    (completeBipartiteGraph Unit (Fin m)).IsInducedSubgraphFree (cliqueCorona 2) :=
  (cliqueCoronaTwoIsoPathGraphFour.isInducedSubgraphFree_iff_right _).mpr
    (isInducedSubgraphFree_star_pathGraph_four m)

/-- For `1 ≤ m`, the star `completeBipartiteGraph Unit (Fin m)` has independence number `m`. -/
theorem indepNum_star {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph Unit (Fin m)).indepNum = m := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  let leaves : Finset (Unit ⊕ Fin m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hleaves_indep : K.IsIndepSet (leaves : Set (Unit ⊕ Fin m)) := by
    intro u hu v hv _
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    simp [K]
  apply le_antisymm
  · obtain ⟨S, hS⟩ := K.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hc : (.inl () : Unit ⊕ Fin m) ∈ S
    · have hsub : S ⊆ {.inl ()} := fun v hv ↦ by
        rcases v with ⟨⟩ | i
        · exact Finset.mem_singleton_self _
        · exact False.elim (hS.isIndepSet hc hv (by simp) (by simp [K]))
      exact (Finset.card_le_card hsub).trans (by simpa using hm)
    · have hsub : S ⊆ leaves := fun v hv ↦ by
        rcases v with ⟨⟩ | i
        · exact absurd hv hc
        · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp [leaves])
  · calc m = leaves.card := by simp [leaves]
      _ ≤ K.indepNum := hleaves_indep.card_le_indepNum

private theorem star_neighborhood_witness {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph Unit (Fin m)).Connected ∧
      (completeBipartiteGraph Unit (Fin m)).IsInducedSubgraphFree (cliqueCorona 2) ∧
      (completeBipartiteGraph Unit (Fin m)).IsInducedSubgraphFree (pathGraph 4) ∧
      (completeBipartiteGraph Unit (Fin m)).indepNum = m :=
  ⟨connected_star m, isInducedSubgraphFree_star_cliqueCorona_two m,
    isInducedSubgraphFree_star_pathGraph_four m, indepNum_star hm⟩

/-- Every clique corona `cliqueCorona m` is induced-`K_{1, 3}`-free. -/
theorem isInducedSubgraphFree_cliqueCorona_star_three (m : ℕ) :
    (cliqueCorona m).IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin 3)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ k : Fin 3, (cliqueCorona m).Adj (f (.inl ())) (f (.inr k)) :=
    fun k ↦ f.map_adj_iff.mpr (by simp)
  have hnonadj : ∀ a b : Fin 3, a ≠ b → ¬ (cliqueCorona m).Adj (f (.inr a)) (f (.inr b)) :=
    fun a b _ h ↦ by have := f.map_adj_iff.mp h; simp at this
  rcases hc : f (.inl ()) with i | i
  · have hcase : ∀ k : Fin 3, f (.inr k) = .inr i ∨ ∃ j : Fin m, f (.inr k) = .inl j := by
      intro k
      have hk := hadj k; rw [hc] at hk
      rcases hfk : f (.inr k) with j | j
      · exact Or.inr ⟨j, rfl⟩
      · rw [hfk, cliqueCorona_adj_inl_inr] at hk; exact Or.inl (hk ▸ rfl)
    have two_inl {a b : Fin 3} (hab : a ≠ b) (ha : f (.inr a) ≠ .inr i)
        (hb : f (.inr b) ≠ .inr i) : False := by
      obtain ⟨ja, hja⟩ := (hcase a).resolve_left ha
      obtain ⟨jb, hjb⟩ := (hcase b).resolve_left hb
      have hjne : ja ≠ jb := fun h ↦ f.injective.ne (Sum.inr_injective.ne hab)
        (hja.trans (h ▸ hjb.symm))
      exact hnonadj a b hab (hja ▸ hjb ▸ cliqueCorona_adj_inl_inl.mpr hjne)
    by_cases h0 : f (.inr 0) = .inr i
    · exact two_inl (by decide)
        (fun h ↦ f.injective.ne (by decide : (Sum.inr 0 : Unit ⊕ Fin 3) ≠ .inr 1)
          (h0.trans h.symm))
        (fun h ↦ f.injective.ne (by decide : (Sum.inr 0 : Unit ⊕ Fin 3) ≠ .inr 2)
          (h0.trans h.symm))
    · by_cases h1 : f (.inr 1) = .inr i
      · exact two_inl (by decide) h0
          (fun h ↦ f.injective.ne (by decide : (Sum.inr 1 : Unit ⊕ Fin 3) ≠ .inr 2)
            (h1.trans h.symm))
      · exact two_inl (by decide) h0 h1
  · have h0 := hadj 0; have h1 := hadj 1; rw [hc] at h0 h1
    rcases hf0 : f (.inr 0) with j₀ | j₀ <;> rw [hf0] at h0
    · rw [cliqueCorona_adj_inr_inl] at h0
      rcases hf1 : f (.inr 1) with j₁ | j₁ <;> rw [hf1] at h1
      · rw [cliqueCorona_adj_inr_inl] at h1
        exact f.injective.ne (by decide : (Sum.inr 0 : Unit ⊕ Fin 3) ≠ .inr 1)
          (hf0.trans (h0 ▸ h1 ▸ hf1.symm))
      · exact cliqueCorona_adj_inr_inr.mp h1
    · exact cliqueCorona_adj_inr_inr.mp h0

private lemma exists_inl_of_two_adj_cliqueCorona {m : ℕ} {u a b : Fin m ⊕ Fin m}
    (ha : (cliqueCorona m).Adj u a) (hb : (cliqueCorona m).Adj u b) (hab : a ≠ b) :
    ∃ i : Fin m, u = .inl i := by
  rcases u with i | i
  · exact ⟨i, rfl⟩
  · rcases a with j | j <;> rcases b with k | k
    · rw [cliqueCorona_adj_inr_inl] at ha hb
      exact absurd (congrArg Sum.inl (ha.symm.trans hb)) hab
    · exact False.elim (cliqueCorona_adj_inr_inr.mp hb)
    · exact False.elim (cliqueCorona_adj_inr_inr.mp ha)
    · exact False.elim (cliqueCorona_adj_inr_inr.mp ha)

/-- Every clique corona `cliqueCorona m` is induced-`pathGraph 5`-free. -/
theorem isInducedSubgraphFree_cliqueCorona_pathGraph_five (m : ℕ) :
    (cliqueCorona m).IsInducedSubgraphFree (pathGraph 5) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨i₁, hi₁⟩ := exists_inl_of_two_adj_cliqueCorona
    (f.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 1 0))
    (f.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 1 2))
    (f.injective.ne (by decide))
  obtain ⟨i₃, hi₃⟩ := exists_inl_of_two_adj_cliqueCorona
    (f.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 3 2))
    (f.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 3 4))
    (f.injective.ne (by decide))
  have hne : i₁ ≠ i₃ := fun h ↦
    f.injective.ne (by decide : (1 : Fin 5) ≠ 3) (hi₁.trans (h ▸ hi₃.symm))
  have hadj13 : (pathGraph 5).Adj 1 3 :=
    f.map_adj_iff.mp (hi₁ ▸ hi₃ ▸ cliqueCorona_adj_inl_inl.mpr hne)
  exact absurd hadj13 (by decide)

private theorem cliqueCorona_neighborhood_witness {m : ℕ} (hm : 1 ≤ m) :
    (cliqueCorona m).Connected ∧
      (cliqueCorona m).IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin 3)) ∧
      (cliqueCorona m).IsInducedSubgraphFree (pathGraph 5) ∧
      (cliqueCorona m).indepNum = m :=
  ⟨connected_cliqueCorona hm, isInducedSubgraphFree_cliqueCorona_star_three m,
    isInducedSubgraphFree_cliqueCorona_pathGraph_five m, indepNum_cliqueCorona m⟩

/-- Every path graph `pathGraph m` is induced-`K_{1, 3}`-free. -/
theorem isInducedSubgraphFree_pathGraph_star_three (m : ℕ) :
    (pathGraph m).IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin 3)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h0 := pathGraph_adj.mp (f.map_adj_iff.mpr (by simp :
    (completeBipartiteGraph Unit (Fin 3)).Adj (.inl ()) (.inr 0)))
  have h1 := pathGraph_adj.mp (f.map_adj_iff.mpr (by simp :
    (completeBipartiteGraph Unit (Fin 3)).Adj (.inl ()) (.inr 1)))
  have h2 := pathGraph_adj.mp (f.map_adj_iff.mpr (by simp :
    (completeBipartiteGraph Unit (Fin 3)).Adj (.inl ()) (.inr 2)))
  have hne01 : (f (.inr 0)).val ≠ (f (.inr 1)).val :=
    Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hne02 : (f (.inr 0)).val ≠ (f (.inr 2)).val :=
    Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hne12 : (f (.inr 1)).val ≠ (f (.inr 2)).val :=
    Fin.val_ne_of_ne (f.injective.ne (by decide))
  omega

/-- Every path graph `pathGraph m` is induced-`cliqueCorona 3`-free. -/
theorem isInducedSubgraphFree_cliqueCorona_three_pathGraph (m : ℕ) :
    (pathGraph m).IsInducedSubgraphFree (cliqueCorona 3) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h01 := pathGraph_adj.mp (f.map_adj_iff.mpr
    (by decide : (cliqueCorona 3).Adj (.inl 0) (.inl 1)))
  have h02 := pathGraph_adj.mp (f.map_adj_iff.mpr
    (by decide : (cliqueCorona 3).Adj (.inl 0) (.inl 2)))
  have h12 := pathGraph_adj.mp (f.map_adj_iff.mpr
    (by decide : (cliqueCorona 3).Adj (.inl 1) (.inl 2)))
  omega

/-- Because `cliqueCorona 2 ≃g pathGraph 4`, `pathGraph m` is induced-`cliqueCorona 2`-free if and
only if `m ≤ 3`. -/
theorem isInducedSubgraphFree_pathGraph_cliqueCorona_two_iff (m : ℕ) :
    (pathGraph m).IsInducedSubgraphFree (cliqueCorona 2) ↔ m ≤ 3 := by
  rw [cliqueCoronaTwoIsoPathGraphFour.isInducedSubgraphFree_iff_right]
  refine ⟨fun h ↦ by_contra fun hlt ↦ h (pathGraph_indContained_of_le (by omega)), fun hm ↦ ?_⟩
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every path graph `pathGraph m` has independence number `(m + 1) / 2`. -/
theorem indepNum_pathGraph (m : ℕ) : (pathGraph m).indepNum = (m + 1) / 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (pathGraph m).exists_isNIndepSet_indepNum
    let half : S → Fin ((m + 1) / 2) := fun u ↦ ⟨u.val.val / 2, by have := u.val.isLt; omega⟩
    have hhalf_inj : Function.Injective half := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      by_contra hne
      have huv : u ≠ v := fun h ↦ hne (Subtype.ext h)
      have hval_ne : u.val ≠ v.val := Fin.val_ne_of_ne huv
      have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val heq
      exact hS.isIndepSet hu hv huv (pathGraph_adj.mpr (by omega))
    calc (pathGraph m).indepNum = Fintype.card S :=
          hS.card_eq.symm.trans (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin ((m + 1) / 2)) := Fintype.card_le_of_injective half hhalf_inj
      _ = (m + 1) / 2 := Fintype.card_fin _
  · let evenEmb : Fin ((m + 1) / 2) ↪ Fin m :=
      ⟨fun j ↦ ⟨2 * j.val, by have := j.isLt; omega⟩, fun a b h ↦ Fin.ext <| by
        have hval : 2 * a.val = 2 * b.val := congrArg Fin.val h; omega⟩
    let evens : Finset (Fin m) := Finset.univ.map evenEmb
    have hevens_indep : (pathGraph m).IsIndepSet (evens : Set (Fin m)) := by
      intro u hu v hv _ hadj
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      rw [pathGraph_adj] at hadj
      change 2 * a.val + 1 = 2 * b.val ∨ 2 * b.val + 1 = 2 * a.val at hadj
      omega
    calc (m + 1) / 2 = evens.card := by simp [evens]
      _ ≤ (pathGraph m).indepNum := hevens_indep.card_le_indepNum

private theorem pathGraph_neighborhood_witness {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).Connected ∧
      (pathGraph m).IsInducedSubgraphFree (completeBipartiteGraph Unit (Fin 3)) ∧
      (pathGraph m).IsInducedSubgraphFree (cliqueCorona 3) ∧
      (pathGraph m).indepNum = (m + 1) / 2 :=
  ⟨connected_pathGraph.mpr (by omega), isInducedSubgraphFree_pathGraph_star_three m,
    isInducedSubgraphFree_cliqueCorona_three_pathGraph m, indepNum_pathGraph m⟩

end SharpnessWitnesses

end PaperLib.SimpleGraph
