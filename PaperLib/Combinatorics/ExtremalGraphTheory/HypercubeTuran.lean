module

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Set-Inclusion Hypercubes, Edge Layers, Cubicality, and Hypercube Turán Density

This module develops the set-inclusion hypercube $Q_n$ on `Finset (Fin n)`, its vertex layers
$V_i(Q_n)$ and edge layers $L_i(Q_n)$, complement automorphisms, cubical graphs and their closure
under box products and $1$-vertex gluing, and hypercube extremal numbers $\mathrm{ex}(Q_n, H)$ and
Turán densities $\pi_Q(H)$:

1. **Set-inclusion hypercube and bitstring isomorphism**: `SimpleGraph.setHypercubeGraph`,
   `SimpleGraph.setHypercubeGraphIsoHypercubeGraph`, bipartiteness, connectedness, regularity, edge
   count $n 2^{n - 1}$, and box-product addition law `SimpleGraph.setHypercubeGraphAddIsoBoxProd`.
2. **Vertex layers, edge layers, and complement automorphisms**: `SimpleGraph.cubeVertexLayer`,
   `SimpleGraph.cubeEdgeLayer`, `SimpleGraph.cubeComplementIso`,
   `SimpleGraph.cubeEdgeLayerComplIso`, exact layer degrees and edge count $i \binom{n}{i}$,
   edge-layer partition of $E(Q_n)$, and $C_4$-freeness of each edge layer.
3. **Cubicality and $1$-vertex gluing**: `SimpleGraph.IsCubical`, finiteness, bipartiteness,
   subgraph and isomorphism invariance, box-product closure, and $1$-vertex gluing closure.
4. **Hypercube extremal numbers and Turán density**: `SimpleGraph.hypercubeExtremalNumber`,
   `SimpleGraph.hypercubeDensityRatio`, `SimpleGraph.hypercubeTuranDensity`, and
   `SimpleGraph.HasZeroHypercubeTuranDensity`, facet double-counting antitonicity, convergence to
   $\pi_Q(H) \in [0, 1]$, zero-density equivalences, and $K_2$ / $C_4$ benchmarks.

## Main declarations
* `SimpleGraph.setHypercubeGraph`, `SimpleGraph.setHypercubeGraphIsoHypercubeGraph`,
  `SimpleGraph.setHypercubeGraphAddIsoBoxProd`, `SimpleGraph.isBipartite_setHypercubeGraph`,
  `SimpleGraph.card_edgeFinset_setHypercubeGraph`.
* `SimpleGraph.cubeVertexLayer`, `SimpleGraph.cubeEdgeLayer`, `SimpleGraph.cubeComplementIso`,
  `SimpleGraph.cubeEdgeLayerComplIso`, `SimpleGraph.isBipartiteWith_cubeEdgeLayer`,
  `SimpleGraph.degree_cubeEdgeLayer_top`, `SimpleGraph.degree_cubeEdgeLayer_bot`,
  `SimpleGraph.card_edgeFinset_cubeEdgeLayer`,
  `SimpleGraph.pairwiseDisjoint_cubeEdgeLayer_edgeFinset`,
  `SimpleGraph.iSup_cubeEdgeLayer_eq_setHypercubeGraph`,
  `SimpleGraph.cubeEdgeLayer_free_cycleGraph_four`.
* `SimpleGraph.IsCubical`, `SimpleGraph.IsCubical.finite`, `SimpleGraph.IsCubical.isBipartite`,
  `SimpleGraph.IsCubical.of_isContained`, `SimpleGraph.IsCubical.boxProd`,
  `SimpleGraph.IsCubical.glue_single_vertex`.
* `SimpleGraph.hypercubeExtremalNumber`, `SimpleGraph.hypercubeDensityRatio`,
  `SimpleGraph.hypercubeTuranDensity`, `SimpleGraph.HasZeroHypercubeTuranDensity`,
  `SimpleGraph.hypercubeDensityRatio_succ_le`, `SimpleGraph.hypercubeDensityRatio_antitone`,
  `SimpleGraph.tendsto_hypercubeDensityRatio`,
  `SimpleGraph.hasZeroHypercubeTuranDensity_iff_tendsto`,
  `SimpleGraph.hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_eq_zero`,
  `SimpleGraph.hypercubeExtremalNumber_completeGraph_two`,
  `SimpleGraph.hasZeroHypercubeTuranDensity_completeGraph_two`,
  `SimpleGraph.isCubical_cycleGraph_four`,
  `SimpleGraph.le_hypercubeExtremalNumber_cycleGraph_four`,
  `SimpleGraph.one_half_le_hypercubeTuranDensity_cycleGraph_four`,
  `SimpleGraph.not_hasZeroHypercubeTuranDensity_cycleGraph_four`.

## References

* Maria Axenovich, *A class of graphs of zero Tur\'an density in a hypercube*, arXiv:2308.11366
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Finset Filter
open scoped Topology
namespace SimpleGraph

/-! ### 1. Set-Inclusion Hypercube and Bitstring Isomorphism -/
section SetHypercube
/-- The $n$-dimensional set-inclusion hypercube graph $Q_n$ on `Finset (Fin n)`, in which two
subsets `A` and `B` are adjacent iff one is contained in the other with one fewer element. -/
def setHypercubeGraph (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj A B := (A ⊆ B ∧ #B = #A + 1) ∨ (B ⊆ A ∧ #A = #B + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega⟩

/-- Definitional expansion of `SimpleGraph.setHypercubeGraph`. -/
theorem setHypercubeGraph_def (n : ℕ) : setHypercubeGraph n =
    { Adj := fun A B ↦ (A ⊆ B ∧ #B = #A + 1) ∨ (B ⊆ A ∧ #A = #B + 1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.setHypercubeGraph`. -/
@[simp, grind =] theorem setHypercubeGraph_adj {n : ℕ} {A B : Finset (Fin n)} :
    (setHypercubeGraph n).Adj A B ↔ (A ⊆ B ∧ #B = #A + 1) ∨ (B ⊆ A ∧ #A = #B + 1) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.setHypercubeGraph`. -/
instance instDecidableRelSetHypercubeGraphAdj (n : ℕ) : DecidableRel (setHypercubeGraph n).Adj :=
  fun A B ↦ inferInstanceAs (Decidable ((A ⊆ B ∧ #B = #A + 1) ∨ (B ⊆ A ∧ #A = #B + 1)))

/-- Directed containment extraction for adjacent subsets ordered by cardinality. -/
theorem subset_and_card_of_setHypercubeGraph_adj {n : ℕ} {A B : Finset (Fin n)}
    (hadj : (setHypercubeGraph n).Adj A B) (hle : #A ≤ #B) : A ⊆ B ∧ #B = #A + 1 := by
  rcases hadj with h | ⟨_, hc⟩; exacts [h, by omega]

/-- Adjacency in `setHypercubeGraph n` in terms of containment and singleton set difference. -/
theorem setHypercubeGraph_adj_sdiff_card {n : ℕ} {A B : Finset (Fin n)} :
    (setHypercubeGraph n).Adj A B ↔ (A ⊆ B ∧ #(B \ A) = 1) ∨ (B ⊆ A ∧ #(A \ B) = 1) := by
  rw [setHypercubeGraph_adj]
  refine or_congr ⟨fun ⟨hsub, hc⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, hc⟩ ↦ ⟨hsub, ?_⟩⟩
    ⟨fun ⟨hsub, hc⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, hc⟩ ↦ ⟨hsub, ?_⟩⟩ <;>
    (have h := card_sdiff_add_card_eq_card hsub; omega)

/-- Adjacency in `setHypercubeGraph n` via inserting a single fresh element. -/
theorem setHypercubeGraph_adj_iff_exists_insert {n : ℕ} {A B : Finset (Fin n)} :
    (setHypercubeGraph n).Adj A B ↔ (∃ x ∉ A, B = insert x A) ∨ (∃ x ∉ B, A = insert x B) := by
  rw [setHypercubeGraph_adj_sdiff_card]
  have haux : ∀ X Y : Finset (Fin n), X ⊆ Y ∧ #(Y \ X) = 1 ↔ ∃ x ∉ X, Y = insert x X := by
    intro X Y; constructor
    · rintro ⟨hsub, hc⟩; obtain ⟨x, hx⟩ := card_eq_one.mp hc
      have hxmem : x ∈ Y \ X := hx ▸ mem_singleton_self x
      exact ⟨x, (mem_sdiff.mp hxmem).2, by rw [← sdiff_union_of_subset hsub, hx, singleton_union]⟩
    · rintro ⟨x, hx, rfl⟩; refine ⟨subset_insert x X, ?_⟩
      have hsdiff : insert x X \ X = {x} := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy]
      simp [hsdiff]
  rw [haux A B, haux B A]

/-- Two subsets of `Fin n` are adjacent in `SimpleGraph.setHypercubeGraph n` iff their symmetric
difference has cardinality `1`. -/
theorem setHypercubeGraph_adj_iff_symmDiff_card {n : ℕ} {A B : Finset (Fin n)} :
    (setHypercubeGraph n).Adj A B ↔ #(symmDiff A B) = 1 := by
  rw [setHypercubeGraph_adj_sdiff_card, symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hAB : A ⊆ B ↔ #(A \ B) = 0 := by rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  have hBA : B ⊆ A ↔ #(B \ A) = 0 := by rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  rw [hAB, hBA]; omega

/-- Canonical graph isomorphism between `setHypercubeGraph n` and `hypercubeGraph n` given by
characteristic indicator functions. -/
def setHypercubeGraphIsoHypercubeGraph (n : ℕ) : setHypercubeGraph n ≃g hypercubeGraph n where
  toFun A i := decide (i ∈ A)
  invFun x := univ.filter fun i ↦ x i = true
  left_inv A := by ext i; simp
  right_inv x := by ext i; simp
  map_rel_iff' {A B} := by
    dsimp only [Equiv.coe_fn_mk]
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, setHypercubeGraph_adj_iff_symmDiff_card]
    have hfilter :
        (univ.filter fun i : Fin n ↦ decide (i ∈ A) ≠ decide (i ∈ B)) = symmDiff A B := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    rw [hammingDist, hfilter]

@[simp, grind =] theorem setHypercubeGraphIsoHypercubeGraph_apply (n : ℕ) (A : Finset (Fin n))
    (i : Fin n) : setHypercubeGraphIsoHypercubeGraph n A i = decide (i ∈ A) := rfl

@[simp, grind =] theorem setHypercubeGraphIsoHypercubeGraph_symm_apply (n : ℕ)
    (x : Fin n → Bool) :
    (setHypercubeGraphIsoHypercubeGraph n).symm x = univ.filter fun i ↦ x i = true := rfl

/-- Every set-inclusion hypercube graph `setHypercubeGraph n` is bipartite. -/
theorem isBipartite_setHypercubeGraph (n : ℕ) : (setHypercubeGraph n).IsBipartite := by
  obtain ⟨c⟩ := isBipartite_hypercubeGraph n
  exact ⟨c.comp (setHypercubeGraphIsoHypercubeGraph n).toHom⟩

/-- Every set-inclusion hypercube graph `setHypercubeGraph n` is connected. -/
theorem connected_setHypercubeGraph (n : ℕ) : (setHypercubeGraph n).Connected :=
  (setHypercubeGraphIsoHypercubeGraph n).symm.connected_iff.mp (connected_hypercubeGraph n)

/-- Every vertex in `setHypercubeGraph n` has degree `n`. -/
@[simp] theorem degree_setHypercubeGraph {n : ℕ} (A : Finset (Fin n)) :
    (setHypercubeGraph n).degree A = n := by
  rw [← (setHypercubeGraphIsoHypercubeGraph n).degree_eq A, degree_hypercubeGraph]

/-- Exact edge count `#(setHypercubeGraph n).edgeFinset = n * 2 ^ (n - 1)`. -/
@[simp] theorem card_edgeFinset_setHypercubeGraph (n : ℕ) :
    #(setHypercubeGraph n).edgeFinset = n * 2 ^ (n - 1) := by
  rw [(setHypercubeGraphIsoHypercubeGraph n).card_edgeFinset_eq, card_edgeFinset_hypercubeGraph]

/-- For `1 ≤ n`, `setHypercubeGraph n` has strictly positive edge count. -/
theorem card_edgeFinset_setHypercubeGraph_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < #(setHypercubeGraph n).edgeFinset := by
  rw [card_edgeFinset_setHypercubeGraph]; exact Nat.mul_pos hn (Nat.two_pow_pos (n - 1))

/-- `setHypercubeGraph n` is edgeless if and only if `n = 0`. -/
@[simp] theorem setHypercubeGraph_eq_bot_iff {n : ℕ} : setHypercubeGraph n = ⊥ ↔ n = 0 := by
  rw [← edgeFinset_eq_empty, ← card_eq_zero, card_edgeFinset_setHypercubeGraph]
  rcases n with _ | m
  · simp
  · have hpos : 0 < (m + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos m) (Nat.two_pow_pos m)
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, iff_false]; exact hpos.ne'

/-- Cartesian box-product addition law $Q_{m + n} \simeq_g Q_m \mathbin{\square} Q_n$ for
set-inclusion hypercubes. -/
def setHypercubeGraphAddIsoBoxProd (m n : ℕ) :
    setHypercubeGraph (m + n) ≃g setHypercubeGraph m □ setHypercubeGraph n :=
  (setHypercubeGraphIsoHypercubeGraph (m + n)).trans <|
    (hypercubeGraphAddIsoBoxProd m n).trans
      { toEquiv := (setHypercubeGraphIsoHypercubeGraph m).symm.toEquiv.prodCongr
          (setHypercubeGraphIsoHypercubeGraph n).symm.toEquiv
        map_rel_iff' := by
          intro p q
          let em := (setHypercubeGraphIsoHypercubeGraph m).symm
          let en := (setHypercubeGraphIsoHypercubeGraph n).symm
          change (setHypercubeGraph m).Adj (em p.1) (em q.1) ∧ en p.2 = en q.2 ∨
            (setHypercubeGraph n).Adj (en p.2) (en q.2) ∧ em p.1 = em q.1 ↔ _
          rw [boxProd_adj, em.map_adj_iff, en.map_adj_iff, em.injective.eq_iff,
            en.injective.eq_iff] }

@[simp, grind =] theorem setHypercubeGraphAddIsoBoxProd_apply (m n : ℕ)
    (A : Finset (Fin (m + n))) : setHypercubeGraphAddIsoBoxProd m n A =
      (univ.filter fun i ↦ Fin.castAdd n i ∈ A, univ.filter fun j ↦ Fin.natAdd m j ∈ A) := by
  ext i <;> simp [setHypercubeGraphAddIsoBoxProd]

@[simp, grind =] theorem setHypercubeGraphAddIsoBoxProd_symm_apply (m n : ℕ)
    (p : Finset (Fin m) × Finset (Fin n)) :
    (setHypercubeGraphAddIsoBoxProd m n).symm p =
      (setHypercubeGraphIsoHypercubeGraph (m + n)).symm
        ((hypercubeGraphAddIsoBoxProd m n).symm
          (setHypercubeGraphIsoHypercubeGraph m p.1,
            setHypercubeGraphIsoHypercubeGraph n p.2)) := rfl
end SetHypercube

/-! ### 2. Vertex Layers, Edge Layers, and Complement Automorphisms -/
section LayersAndComplement
/-- The `i`-th vertex layer $V_i(Q_n) = \binom{[n]}{i}$ of `setHypercubeGraph n`. -/
def cubeVertexLayer (n i : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard i

/-- Definitional expansion of `SimpleGraph.cubeVertexLayer`. -/
theorem cubeVertexLayer_def (n i : ℕ) : cubeVertexLayer n i = univ.powersetCard i := rfl

/-- Membership characterization for `SimpleGraph.cubeVertexLayer`. -/
@[simp, grind =] theorem mem_cubeVertexLayer_iff {n i : ℕ} {A : Finset (Fin n)} :
    A ∈ cubeVertexLayer n i ↔ #A = i := by simp [cubeVertexLayer_def]

/-- The `i`-th vertex layer of `setHypercubeGraph n` has cardinality `n.choose i`. -/
@[simp] theorem card_cubeVertexLayer (n i : ℕ) : #(cubeVertexLayer n i) = n.choose i := by
  simp [cubeVertexLayer_def]

/-- Distinct vertex layers of `setHypercubeGraph n` are disjoint. -/
theorem disjoint_cubeVertexLayer {n i j : ℕ} (hij : i ≠ j) :
    Disjoint (cubeVertexLayer n i) (cubeVertexLayer n j) :=
  Finset.disjoint_left.mpr fun _ hAi hAj ↦
    hij ((mem_cubeVertexLayer_iff.mp hAi).symm.trans (mem_cubeVertexLayer_iff.mp hAj))

theorem cubeVertexLayer_eq_empty_of_lt {n i : ℕ} (h : n < i) : cubeVertexLayer n i = ∅ := by
  rw [← card_eq_zero, card_cubeVertexLayer, Nat.choose_eq_zero_of_lt h]

/-- The `i`-th edge layer $L_i(Q_n)$ of `setHypercubeGraph n`: the spanning subgraph retaining
precisely the edges between `cubeVertexLayer n (i - 1)` and `cubeVertexLayer n i` when `1 ≤ i`. -/
def cubeEdgeLayer (n i : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj A B :=
    (setHypercubeGraph n).Adj A B ∧ 1 ≤ i ∧ ((#A = i - 1 ∧ #B = i) ∨ (#A = i ∧ #B = i - 1))
  symm := ⟨fun _ _ ⟨hadj, hi, _⟩ ↦ ⟨hadj.symm, hi, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.cubeEdgeLayer`. -/
theorem cubeEdgeLayer_def (n i : ℕ) : cubeEdgeLayer n i =
    { Adj := fun A B ↦
        (setHypercubeGraph n).Adj A B ∧ 1 ≤ i ∧ ((#A = i - 1 ∧ #B = i) ∨ (#A = i ∧ #B = i - 1))
      symm := ⟨fun _ _ ⟨hadj, hi, _⟩ ↦ ⟨hadj.symm, hi, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.cubeEdgeLayer`. -/
@[simp, grind =] theorem cubeEdgeLayer_adj {n i : ℕ} {A B : Finset (Fin n)} :
    (cubeEdgeLayer n i).Adj A B ↔ (setHypercubeGraph n).Adj A B ∧ 1 ≤ i ∧
      ((#A = i - 1 ∧ #B = i) ∨ (#A = i ∧ #B = i - 1)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cubeEdgeLayer`. -/
instance instDecidableRelCubeEdgeLayerAdj (n i : ℕ) : DecidableRel (cubeEdgeLayer n i).Adj :=
  fun A B ↦ inferInstanceAs (Decidable
    ((setHypercubeGraph n).Adj A B ∧ 1 ≤ i ∧ ((#A = i - 1 ∧ #B = i) ∨ (#A = i ∧ #B = i - 1))))

theorem cubeEdgeLayer_le (n i : ℕ) : cubeEdgeLayer n i ≤ setHypercubeGraph n := fun _ _ h ↦ h.1

@[simp] theorem cubeEdgeLayer_zero (n : ℕ) : cubeEdgeLayer n 0 = ⊥ := by ext A B; simp

theorem cubeEdgeLayer_eq_bot_of_lt {n i : ℕ} (h : n < i) : cubeEdgeLayer n i = ⊥ := by
  ext A B; simp only [cubeEdgeLayer_adj, bot_adj, iff_false, not_and]; intro _ _ hcard
  have hA : #A ≤ n := by simpa using card_le_univ A
  have hB : #B ≤ n := by simpa using card_le_univ B
  rcases hcard with ⟨_, hBi⟩ | ⟨hAi, _⟩ <;> omega

theorem cubeEdgeLayer_adj_iff_subset {n i : ℕ} {A B : Finset (Fin n)} :
    (cubeEdgeLayer n i).Adj A B ↔
      (A ⊆ B ∧ #A + 1 = i ∧ #B = i) ∨ (B ⊆ A ∧ #B + 1 = i ∧ #A = i) := by
  rw [cubeEdgeLayer_adj, setHypercubeGraph_adj]; constructor
  · rintro ⟨(⟨hsub, hc⟩ | ⟨hsub, hc⟩), hi, (⟨hA, hB⟩ | ⟨hA, hB⟩)⟩
    exacts [Or.inl ⟨hsub, by omega, hB⟩, by omega, by omega, Or.inr ⟨hsub, by omega, hA⟩]
  · rintro (⟨hsub, hA, hB⟩ | ⟨hsub, hB, hA⟩)
    exacts [⟨Or.inl ⟨hsub, by omega⟩, by omega, Or.inl ⟨by omega, hB⟩⟩,
      ⟨Or.inr ⟨hsub, by omega⟩, by omega, Or.inr ⟨hA, by omega⟩⟩]

theorem cubeEdgeLayer_eq_between {n i : ℕ} (hi : 1 ≤ i) : cubeEdgeLayer n i =
    (setHypercubeGraph n).between (cubeVertexLayer n (i - 1)) (cubeVertexLayer n i) := by
  ext A B; simp [between_adj, hi]

/-- For `1 ≤ i`, `cubeEdgeLayer n i` is bipartite between `cubeVertexLayer n (i - 1)` and
`cubeVertexLayer n i`. -/
theorem isBipartiteWith_cubeEdgeLayer {n i : ℕ} (hi : 1 ≤ i) :
    (cubeEdgeLayer n i).IsBipartiteWith (cubeVertexLayer n (i - 1)) (cubeVertexLayer n i) := by
  rw [cubeEdgeLayer_eq_between hi]
  exact between_isBipartiteWith (disjoint_coe.mpr (disjoint_cubeVertexLayer (by omega)))

/-- On `V_{i-1}(Q_n) ∪ V_i(Q_n)` (for `1 ≤ i`), the subgraph induced by `cubeEdgeLayer n i`
coincides with the subgraph induced by `setHypercubeGraph n`. -/
theorem induce_cubeEdgeLayer_eq_induce_setHypercubeGraph {n i : ℕ} (hi : 1 ≤ i) :
    (cubeEdgeLayer n i).induce
        ((cubeVertexLayer n (i - 1) ∪ cubeVertexLayer n i : Finset _) : Set _) =
      (setHypercubeGraph n).induce
        ((cubeVertexLayer n (i - 1) ∪ cubeVertexLayer n i : Finset _) : Set _) := by
  ext ⟨A, hA⟩ ⟨B, hB⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, cubeEdgeLayer_adj, hi, true_and,
    and_iff_left_iff_imp]
  simp only [mem_coe, mem_union, mem_cubeVertexLayer_iff] at hA hB; intro hadj
  rcases hadj with ⟨_, hc⟩ | ⟨_, hc⟩ <;> rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    omega

/-- Complementation $A \mapsto A^c$ (`univ \ A`) as a graph automorphism of
`setHypercubeGraph n`. -/
def cubeComplementIso (n : ℕ) : setHypercubeGraph n ≃g setHypercubeGraph n where
  toFun := Compl.compl
  invFun := Compl.compl
  left_inv := compl_compl
  right_inv := compl_compl
  map_rel_iff' {A B} := by
    dsimp only [Equiv.coe_fn_mk]
    rw [setHypercubeGraph_adj_iff_symmDiff_card, setHypercubeGraph_adj_iff_symmDiff_card]
    have hsymm : symmDiff Aᶜ Bᶜ = symmDiff A B := by
      ext x; simp only [mem_symmDiff, mem_compl]; tauto
    rw [hsymm]

@[simp, grind =] theorem cubeComplementIso_apply (n : ℕ) (A : Finset (Fin n)) :
    cubeComplementIso n A = Aᶜ := rfl

@[simp] theorem cubeComplementIso_symm (n : ℕ) :
    (cubeComplementIso n).symm = cubeComplementIso n := rfl

theorem card_cubeComplement {n : ℕ} (A : Finset (Fin n)) :
    #(cubeComplementIso n A) = n - #A := by simp [Finset.card_compl]

/-- Complementation maps `cubeVertexLayer n i` onto `cubeVertexLayer n (n - i)` for `i ≤ n`. -/
theorem image_cubeComplementIso_cubeVertexLayer {n i : ℕ} (hi : i ≤ n) :
    (cubeVertexLayer n i).image (cubeComplementIso n) = cubeVertexLayer n (n - i) := by
  ext B; simp only [mem_image, mem_cubeVertexLayer_iff, cubeComplementIso_apply]
  refine ⟨fun ⟨A, hA, hAB⟩ ↦ by subst hA hAB; simp [Finset.card_compl], fun hB ↦ ?_⟩
  have hBle : #B ≤ n := by simpa using card_le_univ B
  exact ⟨Bᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, compl_compl B⟩

/-- Complementation induces a graph isomorphism `cubeEdgeLayer n i ≃g cubeEdgeLayer n (n + 1 - i)`
for `1 ≤ i ≤ n`, exchanging `V_i(Q_n)` with `V_{n - i}(Q_n)` and `V_{i - 1}(Q_n)` with
`V_{n + 1 - i}(Q_n)`. -/
def cubeEdgeLayerComplIso {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    cubeEdgeLayer n i ≃g cubeEdgeLayer n (n + 1 - i) where
  toFun := Compl.compl
  invFun := Compl.compl
  left_inv := compl_compl
  right_inv := compl_compl
  map_rel_iff' {A B} := by
    dsimp only [Equiv.coe_fn_mk]
    have hA : #A ≤ n := by simpa using card_le_univ A
    have hB : #B ≤ n := by simpa using card_le_univ B
    simp only [cubeEdgeLayer_adj]
    rw [show (setHypercubeGraph n).Adj Aᶜ Bᶜ ↔ (setHypercubeGraph n).Adj A B from
      (cubeComplementIso n).map_rel_iff]
    simp only [Finset.card_compl, Fintype.card_fin]
    constructor <;> rintro ⟨hadj, _, (⟨hcA, hcB⟩ | ⟨hcA, hcB⟩)⟩
    exacts [⟨hadj, hi1, Or.inr ⟨by omega, by omega⟩⟩, ⟨hadj, hi1, Or.inl ⟨by omega, by omega⟩⟩,
      ⟨hadj, by omega, Or.inr ⟨by omega, by omega⟩⟩, ⟨hadj, by omega, Or.inl ⟨by omega, by omega⟩⟩]

@[simp, grind =] theorem cubeEdgeLayerComplIso_apply {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (A : Finset (Fin n)) : cubeEdgeLayerComplIso hi1 hin A = Aᶜ := rfl

@[simp, grind =] theorem cubeEdgeLayerComplIso_symm_apply {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (A : Finset (Fin n)) : (cubeEdgeLayerComplIso hi1 hin).symm A = Aᶜ := rfl
end LayersAndComplement

/-! ### 3. Layer Degrees, Edge Counts, Edge Partition, and $C_4$-Freeness -/
section LayerStructure
/-- Every top vertex `B ∈ cubeVertexLayer n i` has degree `i` in `cubeEdgeLayer n i`. -/
theorem degree_cubeEdgeLayer_top {n i : ℕ} {B : Finset (Fin n)} (hB : B ∈ cubeVertexLayer n i) :
    (cubeEdgeLayer n i).degree B = i := by
  rw [mem_cubeVertexLayer_iff] at hB
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hnbhd : (cubeEdgeLayer n i).neighborFinset B = B.powersetCard (i - 1) := by
      ext A; simp only [mem_neighborFinset, cubeEdgeLayer_adj_iff_subset, mem_powersetCard]
      refine ⟨?_, fun ⟨hAB, hAi⟩ ↦ Or.inr ⟨hAB, by omega, hB⟩⟩
      rintro (⟨_, hAi, _⟩ | ⟨hAB, hAi, _⟩); exacts [by omega, ⟨hAB, by omega⟩]
    rw [← card_neighborFinset_eq_degree, hnbhd, card_powersetCard, hB]
    have hsub : i - (i - 1) = 1 := by omega
    rw [← Nat.choose_symm (by omega : i - 1 ≤ i), hsub, Nat.choose_one_right]

/-- For `1 ≤ i ≤ n`, every bottom vertex `A ∈ cubeVertexLayer n (i - 1)` has degree `n - i + 1`
in `cubeEdgeLayer n i`. -/
theorem degree_cubeEdgeLayer_bot {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) {A : Finset (Fin n)}
    (hA : A ∈ cubeVertexLayer n (i - 1)) : (cubeEdgeLayer n i).degree A = n - i + 1 := by
  rw [mem_cubeVertexLayer_iff] at hA; rw [← card_neighborFinset_eq_degree]
  have hbij : #((cubeEdgeLayer n i).neighborFinset A) = #(Aᶜ) := by
    refine (card_bij (fun x _ ↦ insert x A) ?_ ?_ ?_).symm
    · intro x hx; rw [mem_compl] at hx; rw [mem_neighborFinset, cubeEdgeLayer_adj_iff_subset]
      exact Or.inl ⟨subset_insert x A, by omega, by rw [card_insert_of_notMem hx]; omega⟩
    · intro x hx y _ hxy; rw [mem_compl] at hx
      rcases mem_insert.mp (hxy ▸ mem_insert_self x A) with rfl | hxA; exacts [rfl, (hx hxA).elim]
    · intro B hB; rw [mem_neighborFinset, cubeEdgeLayer_adj_iff_subset] at hB
      rcases hB with ⟨hAB, _, _⟩ | ⟨_, _, hAi⟩
      · have hsdiff : #(B \ A) = 1 := by have h := card_sdiff_add_card_eq_card hAB; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff
        have hxmem : x ∈ B \ A := hx ▸ mem_singleton_self x
        exact ⟨x, mem_compl.mpr (mem_sdiff.mp hxmem).2,
          by rw [← sdiff_union_of_subset hAB, hx, singleton_union]⟩
      · omega
  rw [hbij, Finset.card_compl, Fintype.card_fin, hA]; omega

/-- Every edge layer `cubeEdgeLayer n i` has `i * n.choose i` edges. -/
@[simp] theorem card_edgeFinset_cubeEdgeLayer (n i : ℕ) :
    #(cubeEdgeLayer n i).edgeFinset = i * n.choose i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    rw [← isBipartiteWith_sum_degrees_eq_card_edges' (isBipartiteWith_cubeEdgeLayer hi1)]
    calc
      ∑ B ∈ cubeVertexLayer n i, (cubeEdgeLayer n i).degree B =
          ∑ _B ∈ cubeVertexLayer n i, i := sum_congr rfl fun _ hB ↦ degree_cubeEdgeLayer_top hB
      _ = i * n.choose i := by simp [Nat.mul_comm]

private lemma max_card_eq_of_cubeEdgeLayer_adj {n i : ℕ} {A B : Finset (Fin n)}
    (h : (cubeEdgeLayer n i).Adj A B) : max #A #B = i := by
  rcases h with ⟨_, hi, (⟨hA, hB⟩ | ⟨hA, hB⟩)⟩ <;> omega

/-- Distinct edge layers of `setHypercubeGraph n` have pairwise disjoint edge sets. -/
theorem pairwiseDisjoint_cubeEdgeLayer_edgeFinset (n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun i ↦ (cubeEdgeLayer n i).edgeFinset := by
  intro i _ j _ hij; refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
  induction e using Sym2.ind with
  | _ A B =>
    rw [mem_edgeFinset, mem_edgeSet] at hei hej
    exact hij ((max_card_eq_of_cubeEdgeLayer_adj hei).symm.trans
      (max_card_eq_of_cubeEdgeLayer_adj hej))

/-- The spanning edge layers `cubeEdgeLayer n 1, ..., cubeEdgeLayer n n` have supremum equal to
`setHypercubeGraph n`. -/
theorem iSup_cubeEdgeLayer_eq_setHypercubeGraph (n : ℕ) :
    (⨆ i ∈ Finset.Icc 1 n, cubeEdgeLayer n i) = setHypercubeGraph n := by
  refine le_antisymm (iSup₂_le fun i _ ↦ cubeEdgeLayer_le n i) fun A B hadj ↦ ?_
  simp only [iSup_adj, mem_Icc]
  have hA : #A ≤ n := by simpa using card_le_univ A
  have hB : #B ≤ n := by simpa using card_le_univ B
  rcases hadj with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
  · exact ⟨#B, ⟨by omega, hB⟩, Or.inl ⟨hsub, hc⟩, by omega, Or.inl ⟨by omega, rfl⟩⟩
  · exact ⟨#A, ⟨by omega, hA⟩, Or.inr ⟨hsub, hc⟩, by omega, Or.inr ⟨rfl, by omega⟩⟩

/-- The edge finsets of `cubeEdgeLayer n 1, ..., cubeEdgeLayer n n` partition
`(setHypercubeGraph n).edgeFinset`. -/
theorem biUnion_cubeEdgeLayer_edgeFinset (n : ℕ) :
    (Finset.Icc 1 n).biUnion (fun i ↦ (cubeEdgeLayer n i).edgeFinset) =
      (setHypercubeGraph n).edgeFinset := by
  ext e; simp only [mem_biUnion, mem_Icc]
  induction e using Sym2.ind with
  | _ A B =>
    simp only [mem_edgeFinset, mem_edgeSet, ← iSup_cubeEdgeLayer_eq_setHypercubeGraph n, iSup_adj,
      mem_Icc, exists_prop]

private lemma not_four_adj_cubeEdgeLayer_of_card_eq {n i : ℕ} {A₁ A₂ B₁ B₂ : Finset (Fin n)}
    (hA : A₁ ≠ A₂) (hB : B₁ ≠ B₂)
    (h11 : (cubeEdgeLayer n i).Adj A₁ B₁) (h21 : (cubeEdgeLayer n i).Adj A₂ B₁)
    (h12 : (cubeEdgeLayer n i).Adj A₁ B₂) (h22 : (cubeEdgeLayer n i).Adj A₂ B₂)
    (hB1 : #B₁ = i) : False := by
  have hsub11 : A₁ ⊆ B₁ ∧ #A₁ + 1 = i := by
    rcases cubeEdgeLayer_adj_iff_subset.mp h11 with ⟨hs, ha, _⟩ | ⟨_, hb, _⟩
    exacts [⟨hs, ha⟩, by omega]
  have hsub21 : A₂ ⊆ B₁ ∧ #A₂ + 1 = i := by
    rcases cubeEdgeLayer_adj_iff_subset.mp h21 with ⟨hs, ha, _⟩ | ⟨_, hb, _⟩
    exacts [⟨hs, ha⟩, by omega]
  have hsub12 : A₁ ⊆ B₂ ∧ #B₂ = i := by
    rcases cubeEdgeLayer_adj_iff_subset.mp h12 with ⟨hs, _, hb⟩ | ⟨_, _, ha⟩
    exacts [⟨hs, hb⟩, by omega]
  have hsub22 : A₂ ⊆ B₂ := by
    rcases cubeEdgeLayer_adj_iff_subset.mp h22 with ⟨hs, _, _⟩ | ⟨_, _, ha⟩
    exacts [hs, by omega]
  have hunion_sub : A₁ ∪ A₂ ⊆ B₁ ∩ B₂ :=
    union_subset (subset_inter hsub11.1 hsub12.1) (subset_inter hsub21.1 hsub22)
  have hnotA : ¬A₂ ⊆ A₁ := fun hsub ↦ hA (eq_of_subset_of_card_le hsub (by omega)).symm
  have hssubA : A₁ ⊂ A₁ ∪ A₂ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ hnotA (heq ▸ subset_union_right)⟩
  have hnotB : ¬B₁ ⊆ B₂ := fun hsub ↦ hB (eq_of_subset_of_card_le hsub (by omega))
  have hssubB : B₁ ∩ B₂ ⊂ B₁ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦ hnotB (heq ▸ inter_subset_right)⟩
  have hltA : #A₁ < #(A₁ ∪ A₂) := card_lt_card hssubA
  have hleAB : #(A₁ ∪ A₂) ≤ #(B₁ ∩ B₂) := card_le_card hunion_sub
  have hltB : #(B₁ ∩ B₂) < #B₁ := card_lt_card hssubB
  omega

/-- Every individual edge layer `cubeEdgeLayer n i` is $C_4$-free. -/
theorem cubeEdgeLayer_free_cycleGraph_four (n i : ℕ) :
    (cycleGraph 4).Free (cubeEdgeLayer n i) := by
  rintro ⟨f⟩
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hadj01 : (cubeEdgeLayer n i).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have hadj21 : (cubeEdgeLayer n i).Adj (f 2) (f 1) := f.toHom.map_adj (by decide)
  have hadj03 : (cubeEdgeLayer n i).Adj (f 0) (f 3) := f.toHom.map_adj (by decide)
  have hadj23 : (cubeEdgeLayer n i).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  rcases hadj01.2.2 with ⟨_, hcard1⟩ | ⟨hcard0, _⟩
  · exact not_four_adj_cubeEdgeLayer_of_card_eq h02 h13 hadj01 hadj21 hadj03 hadj23 hcard1
  · exact not_four_adj_cubeEdgeLayer_of_card_eq h13 h02 hadj01.symm hadj03.symm hadj21.symm
      hadj23.symm hcard0
end LayerStructure

/-! ### 4. Cubicality and Single-Vertex Gluing -/
section Cubical
/-- A simple graph `H` is *cubical* if some hypercube `setHypercubeGraph n` contains a subgraph
copy of `H`. -/
def IsCubical {V : Type*} (H : SimpleGraph V) : Prop := ∃ n : ℕ, H ⊑ setHypercubeGraph n

/-- Definitional expansion of `SimpleGraph.IsCubical`. -/
theorem isCubical_def {V : Type*} (H : SimpleGraph V) :
    H.IsCubical ↔ ∃ n : ℕ, H ⊑ setHypercubeGraph n := Iff.rfl

theorem isCubical_iff {V : Type*} {H : SimpleGraph V} :
    H.IsCubical ↔ ∃ n : ℕ, H ⊑ setHypercubeGraph n := Iff.rfl

theorem isCubical_iff_isContained_hypercubeGraph {V : Type*} {H : SimpleGraph V} :
    H.IsCubical ↔ ∃ n : ℕ, H ⊑ hypercubeGraph n :=
  exists_congr fun n ↦ isContained_congr_right (setHypercubeGraphIsoHypercubeGraph n)

@[simp] theorem isCubical_setHypercubeGraph (n : ℕ) : (setHypercubeGraph n).IsCubical := ⟨n, .rfl⟩

@[simp] theorem isCubical_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsCubical :=
  ⟨n, (setHypercubeGraphIsoHypercubeGraph n).isContained'⟩

@[simp] theorem isCubical_cubeEdgeLayer (n i : ℕ) : (cubeEdgeLayer n i).IsCubical :=
  ⟨n, .of_le (cubeEdgeLayer_le n i)⟩

/-- Cubicality is closed downwards under subgraph copy containment `⊑`. -/
theorem IsCubical.of_isContained {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (h : H₁ ⊑ H₂) (hc : H₂.IsCubical) : H₁.IsCubical :=
  let ⟨n, hn⟩ := hc; ⟨n, h.trans hn⟩

/-- Cubicality is closed under spanning subgraphs `≤`. -/
theorem IsCubical.mono {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (hc : H₂.IsCubical) : H₁.IsCubical := hc.of_isContained (.of_le hle)

/-- Cubicality is invariant under graph isomorphism. -/
theorem IsCubical.congr {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (hc : H₁.IsCubical) : H₂.IsCubical := hc.of_isContained e.isContained'

theorem isCubical_congr {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) : H₁.IsCubical ↔ H₂.IsCubical := ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Every cubical graph has a finite vertex set. -/
theorem IsCubical.finite {V : Type*} {H : SimpleGraph V} (hc : H.IsCubical) : Finite V :=
  let ⟨_, ⟨f⟩⟩ := hc; Finite.of_injective f f.injective

/-- Every cubical graph is bipartite. -/
theorem IsCubical.isBipartite {V : Type*} {H : SimpleGraph V} (hc : H.IsCubical) :
    H.IsBipartite := by
  obtain ⟨n, ⟨f⟩⟩ := hc; obtain ⟨c⟩ := isBipartite_setHypercubeGraph n; exact ⟨c.comp f.toHom⟩

/-- Cubicality is closed under Cartesian box products `G₁ □ G₂`. -/
theorem IsCubical.boxProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsCubical) (h₂ : G₂.IsCubical) : (G₁ □ G₂).IsCubical := by
  obtain ⟨n₁, ⟨f₁⟩⟩ := h₁; obtain ⟨n₂, ⟨f₂⟩⟩ := h₂
  have hcopy : G₁ □ G₂ ⊑ setHypercubeGraph n₁ □ setHypercubeGraph n₂ :=
    ⟨⟨⟨fun p ↦ (f₁ p.1, f₂ p.2), fun hadj ↦ hadj.imp
      (fun ⟨h, he⟩ ↦ ⟨f₁.toHom.map_adj h, congrArg f₂ he⟩)
      (fun ⟨h, he⟩ ↦ ⟨f₂.toHom.map_adj h, congrArg f₁ he⟩)⟩,
      f₁.injective.prodMap f₂.injective⟩⟩
  exact ⟨n₁ + n₂, hcopy.trans (setHypercubeGraphAddIsoBoxProd n₁ n₂).isContained'⟩

/-- Gluing any two simple graphs `G₁` and `G₂` along a single vertex embeds as a copy into their
Cartesian box product `G₁ □ G₂`. -/
theorem glue_single_vertex_isContained_boxProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂}
    (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂)) : glue φ ⊑ G₁ □ G₂ := by
  let toProd : GluingVertex φ → V₁ × V₂ :=
    Quotient.lift (fun | .inl x => (x, v₂) | .inr y => (v₁, y)) (by
      rintro (x₁ | y₁) (x₂ | y₂) h
      · simp only [gluingSetoid_inl_inl] at h; rw [h]
      · obtain ⟨hx₁, hy₂, _⟩ := h; rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hy₂]
      · obtain ⟨hx₂, hy₁, _⟩ := h; rw [Set.mem_singleton_iff.mp hx₂, Set.mem_singleton_iff.mp hy₁]
      · simp only [gluingSetoid_inr_inr] at h; rw [h])
  have hinj : Function.Injective toProd := fun u w huw ↦
    Quotient.inductionOn₂ u w (fun s t hst ↦ by
      have hφ : φ ⟨v₁, rfl⟩ = ⟨v₂, rfl⟩ :=
          Subtype.ext (Set.mem_singleton_iff.mp (φ ⟨v₁, rfl⟩).property)
      rcases s with x₁ | y₁ <;> rcases t with x₂ | y₂
      · simp only [toProd, Quotient.lift_mk, Prod.mk.injEq, and_true] at hst
        exact congrArg (gluingInl φ) hst
      · simp only [toProd, Quotient.lift_mk, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, rfl⟩
        exact (gluingInl_eq_gluingInr_iff φ).mpr ⟨rfl, rfl, hφ⟩
      · simp only [toProd, Quotient.lift_mk, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, rfl⟩
        exact (gluingInr_eq_gluingInl_iff φ).mpr ⟨rfl, rfl, hφ⟩
      · simp only [toProd, Quotient.lift_mk, Prod.mk.injEq, true_and] at hst
        exact congrArg (gluingInr φ) hst) huw
  refine ⟨⟨⟨toProd, fun {u w} hadj ↦ ?_⟩, hinj⟩⟩
  rcases hadj with ⟨x₁, x₂, rfl, rfl, hG₁⟩ | ⟨y₁, y₂, rfl, rfl, hG₂⟩
  exacts [Or.inl ⟨hG₁, rfl⟩, Or.inr ⟨hG₂, rfl⟩]

/-- Gluing two cubical graphs along a single vertex produces a cubical graph. -/
theorem IsCubical.glue_single_vertex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂))
    (h₁ : G₁.IsCubical) (h₂ : G₂.IsCubical) : (glue φ).IsCubical :=
  (h₁.boxProd h₂).of_isContained (glue_single_vertex_isContained_boxProd φ)

/-- Internal $1$-vertex amalgamation criterion for cubicality: if `A` and `B` cover `V`, meet in
at most `{v}` with `v ∈ A` and `v ∈ B`, every edge of `H` has both endpoints in `A` or both in
`B`, and `H.induce A` and `H.induce B` are cubical, then `H` is cubical. -/
theorem IsCubical.of_cover_inter_subset_singleton {V : Type*} {H : SimpleGraph V} {A B : Set V}
    {v : V} (hvA : v ∈ A) (hvB : v ∈ B) (hcov : A ∪ B = Set.univ) (hinter : A ∩ B ⊆ {v})
    (hedges : ∀ ⦃x y : V⦄, H.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (hA : (H.induce A).IsCubical) (hB : (H.induce B).IsCubical) : H.IsCubical := by
  classical
  have hmemB : ∀ x : V, x ∉ A → x ∈ B := fun x hxA ↦ (hcov ▸ Set.mem_univ x).resolve_left hxA
  let f : V → A × B := fun x ↦
    if hxA : x ∈ A then (⟨x, hxA⟩, ⟨v, hvB⟩) else (⟨v, hvA⟩, ⟨x, hmemB x hxA⟩)
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
      simp only [f, hxA, hyA, ↓reduceDIte, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    exacts [hxy.1, hxy.1.trans hxy.2, hxy.2.trans hxy.1, hxy.2]
  have hhom : ∀ {x y : V}, H.Adj x y → (H.induce A □ H.induce B).Adj (f x) (f y) := by
    intro x y hadj; rcases hedges hadj with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
    · simp [f, hxA, hyA, hadj]
    · by_cases hxA : x ∈ A
      · have hxv : x = v := Set.mem_singleton_iff.mp (hinter ⟨hxA, hxB⟩); subst hxv
        have hyA : y ∉ A := fun hyA' ↦
          hadj.ne (Set.mem_singleton_iff.mp (hinter ⟨hyA', hyB⟩)).symm
        simp [f, hvA, hyA, hadj]
      · by_cases hyA : y ∈ A
        · have hyv : y = v := Set.mem_singleton_iff.mp (hinter ⟨hyA, hyB⟩)
          subst hyv; simp [f, hxA, hvA, hadj]
        · simp [f, hxA, hyA, hadj]
  exact (hA.boxProd hB).of_isContained ⟨⟨⟨f, hhom⟩, hinj⟩⟩
end Cubical

/-! ### 5. Hypercube Extremal Numbers, Edge-Density Monotonicity, and Turán Density -/
section HypercubeTuran
/-- The hypercube extremal number $\mathrm{ex}(Q_n, H)$: the maximum number of edges in an
`H`-free spanning subgraph `G ≤ setHypercubeGraph n` (`0` when none exists). -/
noncomputable def hypercubeExtremalNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ := by
  classical
  exact (univ.filter fun G : SimpleGraph (Finset (Fin n)) ↦
    G ≤ setHypercubeGraph n ∧ H.Free G).sup (#·.edgeFinset)

/-- Definitional expansion of `SimpleGraph.hypercubeExtremalNumber`. -/
theorem hypercubeExtremalNumber_def (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hypercubeExtremalNumber n H =
      (by
        classical
        exact (univ.filter fun G : SimpleGraph (Finset (Fin n)) ↦
          G ≤ setHypercubeGraph n ∧ H.Free G).sup (#·.edgeFinset)) := rfl

/-- Any `H`-free spanning subgraph `G ≤ setHypercubeGraph n` has at most
`hypercubeExtremalNumber n H` edges. -/
theorem card_edgeFinset_le_hypercubeExtremalNumber {n : ℕ} {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph (Finset (Fin n))} [inst : Fintype G.edgeSet]
    (hle : G ≤ setHypercubeGraph n) (hfree : H.Free G) :
    #G.edgeFinset ≤ hypercubeExtremalNumber n H := by
  classical
  rw [hypercubeExtremalNumber_def]
  have hmem : G ∈ univ.filter
      (fun G' : SimpleGraph (Finset (Fin n)) ↦ G' ≤ setHypercubeGraph n ∧ H.Free G') :=
    mem_filter.mpr ⟨mem_univ G, hle, hfree⟩
  have hsup := Finset.le_sup (f := fun G' : SimpleGraph (Finset (Fin n)) ↦ #G'.edgeFinset) hmem
  have hEq : @edgeFinset _ G inst = G.edgeFinset := by ext e; simp only [mem_edgeFinset]
  rw [hEq]; convert hsup

/-- Transported upper bound: for any graph `Q` isomorphic to `setHypercubeGraph n`, every `H`-free
spanning subgraph `G ≤ Q` has at most `hypercubeExtremalNumber n H` edges. -/
theorem Iso.card_edgeFinset_le_hypercubeExtremalNumber {n : ℕ} {V W : Type*}
    {Q G : SimpleGraph V} [inst : Fintype G.edgeSet] {H : SimpleGraph W}
    (e : Q ≃g setHypercubeGraph n) (hle : G ≤ Q) (hfree : H.Free G) :
    #G.edgeFinset ≤ hypercubeExtremalNumber n H := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Finset (Fin n)) e.toEquiv.symm
  have hmap_le : G.map e.toEquiv ≤ setHypercubeGraph n := by
    intro A B hadj; obtain ⟨u, v, huv, rfl, rfl⟩ := hadj.2; exact e.map_adj_iff.mpr (hle huv)
  have hmap_free : H.Free (G.map e.toEquiv) :=
    (free_congr .refl (Iso.map e.toEquiv G)).mp hfree
  have hEq : @edgeFinset _ G inst = G.edgeFinset := by ext x; simp only [mem_edgeFinset]
  rw [hEq, (Iso.map e.toEquiv G).card_edgeFinset_eq]
  exact SimpleGraph.card_edgeFinset_le_hypercubeExtremalNumber hmap_le hmap_free

theorem hypercubeExtremalNumber_le_iff {n : ℕ} {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    hypercubeExtremalNumber n H ≤ m ↔
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄ [DecidableRel G.Adj],
        G ≤ setHypercubeGraph n → H.Free G → #G.edgeFinset ≤ m := by
  refine ⟨fun hm G _ hle hfree ↦ (card_edgeFinset_le_hypercubeExtremalNumber hle hfree).trans hm,
    fun hm ↦ ?_⟩
  classical
  rw [hypercubeExtremalNumber_def, Finset.sup_le_iff]
  intro G hG; obtain ⟨_, hle, hfree⟩ := mem_filter.mp hG; exact hm hle hfree

theorem hypercubeExtremalNumber_le_card_edgeFinset (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hypercubeExtremalNumber n H ≤ #(setHypercubeGraph n).edgeFinset :=
  (hypercubeExtremalNumber_le_iff H _).mpr fun _ _ hle _ ↦ card_le_card (edgeFinset_mono hle)

theorem hypercubeExtremalNumber_le (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hypercubeExtremalNumber n H ≤ n * 2 ^ (n - 1) := by
  simpa using hypercubeExtremalNumber_le_card_edgeFinset n H

@[simp] theorem hypercubeExtremalNumber_zero {W : Type*} (H : SimpleGraph W) :
    hypercubeExtremalNumber 0 H = 0 := by have h := hypercubeExtremalNumber_le 0 H; omega

/-- Monotonicity of `hypercubeExtremalNumber` under graph containment `H' ⊑ H`. -/
theorem IsContained.hypercubeExtremalNumber_le {n : ℕ} {W W' : Type*} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : H' ⊑ H) :
    hypercubeExtremalNumber n H' ≤ hypercubeExtremalNumber n H :=
  (hypercubeExtremalNumber_le_iff H' _).mpr fun _ _ hle hfree ↦
    card_edgeFinset_le_hypercubeExtremalNumber hle fun hcont ↦ hfree (h.trans hcont)

@[congr] theorem hypercubeExtremalNumber_congr {n₁ n₂ : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hn : n₁ = n₂) (e : H₁ ≃g H₂) :
    hypercubeExtremalNumber n₁ H₁ = hypercubeExtremalNumber n₂ H₂ := by
  subst hn; exact le_antisymm e.isContained.hypercubeExtremalNumber_le
    e.isContained'.hypercubeExtremalNumber_le

theorem hypercubeExtremalNumber_congr_right {n : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    hypercubeExtremalNumber n H₁ = hypercubeExtremalNumber n H₂ :=
  hypercubeExtremalNumber_congr rfl e

private def setHypercubeFacetIso {n : ℕ} (r : Fin (n + 1)) (b : Bool) :
    (setHypercubeGraph (n + 1)).induce
        {A : Finset (Fin (n + 1)) | decide (r ∈ A) = b} ≃g setHypercubeGraph n := by
  let φ := setHypercubeGraphIsoHypercubeGraph (n + 1)
  have hbij : Set.BijOn φ {A : Finset (Fin (n + 1)) | decide (r ∈ A) = b}
      {x : Fin (n + 1) → Bool | x r = b} :=
    ⟨fun A (hA : decide (r ∈ A) = b) ↦ hA, φ.injective.injOn, fun x hx ↦
      ⟨φ.symm x, by change decide (r ∈ φ.symm x) = b; simpa [φ] using hx, φ.apply_symm_apply x⟩⟩
  exact (φ.induce hbij).trans
    ((PaperLib.Subcube.hypercubeSliceGraphIso r b).trans
      (setHypercubeGraphIsoHypercubeGraph n).symm)

private lemma card_edgeFinset_induce_facet {n : ℕ} (G : SimpleGraph (Finset (Fin (n + 1))))
    [DecidableRel G.Adj] (r : Fin (n + 1)) (b : Bool) :
    #(G.induce {A : Finset (Fin (n + 1)) | decide (r ∈ A) = b}).edgeFinset =
      #(G.edgeFinset.filter fun e ↦ ∀ A ∈ e, decide (r ∈ A) = b) := by
  refine card_bij (fun e _ ↦ e.map Subtype.val) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
  · intro e he; induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      change s(x.val, y.val) ∈ G.edgeFinset.filter fun e ↦ ∀ A ∈ e, decide (r ∈ A) = b
      rw [mem_filter, mem_edgeFinset, mem_edgeSet]
      exact ⟨he, fun A hA ↦ (Sym2.mem_iff.mp hA).elim (fun h ↦ h ▸ x.property)
          (fun h ↦ h ▸ y.property)⟩
  · intro e he; rw [mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ A B =>
      rw [mem_edgeSet] at he
      exact ⟨s(⟨A, he.2 A (Sym2.mem_mk_left A B)⟩, ⟨B, he.2 B (Sym2.mem_mk_right A B)⟩),
        mem_edgeFinset.mpr he.1, rfl⟩

private lemma count_facets_containing_edge {n : ℕ} {e : Sym2 (Finset (Fin (n + 1)))}
    (he : e ∈ (setHypercubeGraph (n + 1)).edgeFinset) :
    #((univ : Finset (Fin (n + 1) × Bool)).filter fun p ↦ ∀ A ∈ e, decide (p.1 ∈ A) = p.2) =
      n := by
  induction e using Sym2.ind with
  | _ A B =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    obtain ⟨r₀, hr₀, huniq⟩ := hypercubeGraph_adj_iff_existsUnique.mp
      ((setHypercubeGraphIsoHypercubeGraph (n + 1)).map_adj_iff.mpr he)
    have hbij :
        ((univ : Finset (Fin (n + 1) × Bool)).filter fun p ↦
          ∀ C ∈ (s(A, B) : Sym2 (Finset (Fin (n + 1)))), decide (p.1 ∈ C) = p.2) =
        (univ.erase r₀).map ⟨fun r ↦ (r, decide (r ∈ A)), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨r, b⟩; rw [mem_filter, Finset.mem_map]
      simp only [mem_univ, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_erase]
      refine ⟨fun ⟨hAr, hBr⟩ ↦ ⟨r, ⟨fun h ↦ hr₀ ((h ▸ hAr).trans (h ▸ hBr).symm), trivial⟩,
        Prod.ext rfl hAr⟩, ?_⟩
      rintro ⟨r', ⟨hner, _⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, by by_contra hne; exact hner (huniq r' fun hEq ↦ hne hEq.symm)⟩
    rw [hbij, card_map, card_erase_of_mem (mem_univ r₀), card_univ, Fintype.card_fin]; omega

/-- **Coordinate-facet double-counting bound**: for every `n : ℕ` and simple graph `H`,
`n * hypercubeExtremalNumber (n + 1) H ≤ 2 * (n + 1) * hypercubeExtremalNumber n H`. -/
theorem mul_hypercubeExtremalNumber_succ_le (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    n * hypercubeExtremalNumber (n + 1) H ≤ 2 * (n + 1) * hypercubeExtremalNumber n H := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Nat.mul_comm n, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn0),
      hypercubeExtremalNumber_le_iff]
    intro G _ hle hfree
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn0), Nat.mul_comm _ n]
    have hfacet_le : ∀ p : Fin (n + 1) × Bool,
        #(G.induce {A : Finset (Fin (n + 1)) | decide (p.1 ∈ A) = p.2}).edgeFinset ≤
          hypercubeExtremalNumber n H := fun p ↦
      Iso.card_edgeFinset_le_hypercubeExtremalNumber (setHypercubeFacetIso p.1 p.2)
        (fun _ _ h ↦ hle h) (fun hcont ↦ hfree (hcont.trans ⟨Copy.induce G _⟩))
    have hdouble :
        ∑ p : Fin (n + 1) × Bool,
            #(G.induce {A : Finset (Fin (n + 1)) | decide (p.1 ∈ A) = p.2}).edgeFinset =
          n * #G.edgeFinset := by
      simp_rw [card_edgeFinset_induce_facet, card_filter]; rw [sum_comm]
      calc
        ∑ e ∈ G.edgeFinset, ∑ p : Fin (n + 1) × Bool,
            (if ∀ A ∈ e, decide (p.1 ∈ A) = p.2 then 1 else 0) =
            ∑ e ∈ G.edgeFinset, #((univ : Finset (Fin (n + 1) × Bool)).filter fun p ↦
              ∀ A ∈ e, decide (p.1 ∈ A) = p.2) := sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
        _ = ∑ _e ∈ G.edgeFinset, n :=
          sum_congr rfl fun _ he ↦ count_facets_containing_edge (edgeFinset_mono hle he)
        _ = n * #G.edgeFinset := by simp [Nat.mul_comm]
    calc
      n * #G.edgeFinset = _ := hdouble.symm
      _ ≤ ∑ _p : Fin (n + 1) × Bool, hypercubeExtremalNumber n H := sum_le_sum fun p _ ↦ hfacet_le p
      _ = 2 * (n + 1) * hypercubeExtremalNumber n H := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          smul_eq_mul]; ring

/-- The normalized hypercube extremal edge density $\mathrm{ex}(Q_n, H) / \|Q_n\|$ in dimension
`n` (taking value `0` at `n = 0`). -/
noncomputable def hypercubeDensityRatio {W : Type*} (H : SimpleGraph W) (n : ℕ) : ℝ :=
  (hypercubeExtremalNumber n H : ℝ) / (#(setHypercubeGraph n).edgeFinset : ℝ)

theorem hypercubeDensityRatio_def {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    hypercubeDensityRatio H n =
      (hypercubeExtremalNumber n H : ℝ) / (#(setHypercubeGraph n).edgeFinset : ℝ) := rfl

@[simp] theorem hypercubeDensityRatio_zero {W : Type*} (H : SimpleGraph W) :
    hypercubeDensityRatio H 0 = 0 := by simp [hypercubeDensityRatio_def]

theorem hypercubeDensityRatio_nonneg {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    0 ≤ hypercubeDensityRatio H n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem hypercubeDensityRatio_le_one {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    hypercubeDensityRatio H n ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (hypercubeExtremalNumber_le_card_edgeFinset n H))
    (Nat.cast_nonneg _)

/-- **Stepwise monotonicity of hypercube edge density**: for every `1 ≤ n`,
`hypercubeDensityRatio H (n + 1) ≤ hypercubeDensityRatio H n`. -/
theorem hypercubeDensityRatio_succ_le {W : Type*} (H : SimpleGraph W) {n : ℕ} (hn : 1 ≤ n) :
    hypercubeDensityRatio H (n + 1) ≤ hypercubeDensityRatio H n := by
  rw [hypercubeDensityRatio_def, hypercubeDensityRatio_def,
    card_edgeFinset_setHypercubeGraph (n + 1), card_edgeFinset_setHypercubeGraph n,
    Nat.add_sub_cancel]
  have hpos_n : (0 : ℝ) < (n * 2 ^ (n - 1) : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hn (Nat.two_pow_pos (n - 1)))
  have hpos_succ : (0 : ℝ) < ((n + 1) * 2 ^ n : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos n))
  rw [div_le_div_iff₀ hpos_succ hpos_n]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases n with _ | m; exacts [by omega, by simp [pow_succ']]
  have hmul_nat : hypercubeExtremalNumber (n + 1) H * (n * 2 ^ (n - 1)) ≤
      hypercubeExtremalNumber n H * ((n + 1) * 2 ^ n) :=
    calc
      hypercubeExtremalNumber (n + 1) H * (n * 2 ^ (n - 1)) =
          (n * hypercubeExtremalNumber (n + 1) H) * 2 ^ (n - 1) := by ring
      _ ≤ (2 * (n + 1) * hypercubeExtremalNumber n H) * 2 ^ (n - 1) :=
        Nat.mul_le_mul_right _ (mul_hypercubeExtremalNumber_succ_le n H)
      _ = hypercubeExtremalNumber n H * ((n + 1) * (2 * 2 ^ (n - 1))) := by ring
      _ = hypercubeExtremalNumber n H * ((n + 1) * 2 ^ n) := by rw [← hpow]
  exact_mod_cast hmul_nat

/-- **Antitonicity of hypercube edge density**: for `1 ≤ m ≤ n`,
`hypercubeDensityRatio H n ≤ hypercubeDensityRatio H m`. -/
theorem hypercubeDensityRatio_antitone {W : Type*} (H : SimpleGraph W) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : hypercubeDensityRatio H n ≤ hypercubeDensityRatio H m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact (hypercubeDensityRatio_succ_le H (hm.trans hmk)).trans ih

/-- The hypercube Turán density $\pi_Q(H) = \inf_{n \ge 1} \mathrm{ex}(Q_n, H) / \|Q_n\|$. -/
noncomputable def hypercubeTuranDensity {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf (hypercubeDensityRatio H '' Set.Ici 1)

theorem hypercubeTuranDensity_def {W : Type*} (H : SimpleGraph W) :
    hypercubeTuranDensity H = sInf (hypercubeDensityRatio H '' Set.Ici 1) := rfl

private lemma bddBelow_image_hypercubeDensityRatio {W : Type*} (H : SimpleGraph W) :
    BddBelow (hypercubeDensityRatio H '' Set.Ici 1) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; exact hypercubeDensityRatio_nonneg H n⟩

private lemma nonempty_image_hypercubeDensityRatio {W : Type*} (H : SimpleGraph W) :
    (hypercubeDensityRatio H '' Set.Ici 1).Nonempty :=
  ⟨hypercubeDensityRatio H 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩

theorem hypercubeTuranDensity_le_hypercubeDensityRatio {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (hn : 1 ≤ n) : hypercubeTuranDensity H ≤ hypercubeDensityRatio H n :=
  csInf_le (bddBelow_image_hypercubeDensityRatio H) ⟨n, hn, rfl⟩

theorem le_hypercubeTuranDensity_iff {W : Type*} {H : SimpleGraph W} {c : ℝ} :
    c ≤ hypercubeTuranDensity H ↔ ∀ n : ℕ, 1 ≤ n → c ≤ hypercubeDensityRatio H n := by
  rw [hypercubeTuranDensity_def, le_csInf_iff (bddBelow_image_hypercubeDensityRatio H)
    (nonempty_image_hypercubeDensityRatio H)]
  exact ⟨fun hc n hn ↦ hc _ ⟨n, hn, rfl⟩, by rintro hc _ ⟨n, hn, rfl⟩; exact hc n hn⟩

/-- Every hypercube Turán density is nonnegative (`0 ≤ π_Q(H)`). -/
theorem hypercubeTuranDensity_nonneg {W : Type*} (H : SimpleGraph W) :
    0 ≤ hypercubeTuranDensity H :=
  le_hypercubeTuranDensity_iff.mpr fun n _ ↦ hypercubeDensityRatio_nonneg H n

/-- Every hypercube Turán density is at most `1` (`π_Q(H) ≤ 1`). -/
theorem hypercubeTuranDensity_le_one {W : Type*} (H : SimpleGraph W) :
    hypercubeTuranDensity H ≤ 1 :=
  (hypercubeTuranDensity_le_hypercubeDensityRatio H le_rfl).trans (hypercubeDensityRatio_le_one H 1)

/-- Monotonicity of `hypercubeTuranDensity` under graph containment `H' ⊑ H`. -/
theorem IsContained.hypercubeTuranDensity_le {W W' : Type*} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : H' ⊑ H) : hypercubeTuranDensity H' ≤ hypercubeTuranDensity H :=
  le_hypercubeTuranDensity_iff.mpr fun _ hn ↦
    (hypercubeTuranDensity_le_hypercubeDensityRatio H' hn).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.hypercubeExtremalNumber_le)
        (Nat.cast_nonneg _))

theorem hypercubeTuranDensity_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : hypercubeTuranDensity H₁ = hypercubeTuranDensity H₂ :=
  le_antisymm e.isContained.hypercubeTuranDensity_le e.isContained'.hypercubeTuranDensity_le

/-- **Convergence of hypercube edge density**: $\mathrm{ex}(Q_n, H) / \|Q_n\| \to \pi_Q(H)$ as
$n \to \infty$. -/
theorem tendsto_hypercubeDensityRatio {W : Type*} (H : SimpleGraph W) :
    Tendsto (hypercubeDensityRatio H) atTop (nhds (hypercubeTuranDensity H)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ eventually_atTop.mpr ⟨1, fun n hn ↦
      ha.trans_le (hypercubeTuranDensity_le_hypercubeDensityRatio H hn)⟩, fun b hb ↦ ?_⟩
  obtain ⟨_, ⟨N, hN, rfl⟩, hNb⟩ := exists_lt_of_csInf_lt (nonempty_image_hypercubeDensityRatio H) hb
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hypercubeDensityRatio_antitone H hN hn).trans_lt hNb⟩

/-- A simple graph `H` has *zero Turán density in a hypercube* if
$\mathrm{ex}(Q_n, H) = o(\|Q_n\|)$ as $n \to \infty$. -/
def HasZeroHypercubeTuranDensity {W : Type*} (H : SimpleGraph W) : Prop :=
  (fun n ↦ (hypercubeExtremalNumber n H : ℝ)) =o[atTop]
    (fun n ↦ (#(setHypercubeGraph n).edgeFinset : ℝ))

theorem hasZeroHypercubeTuranDensity_def {W : Type*} (H : SimpleGraph W) :
    HasZeroHypercubeTuranDensity H ↔
      (fun n ↦ (hypercubeExtremalNumber n H : ℝ)) =o[atTop]
        (fun n ↦ (#(setHypercubeGraph n).edgeFinset : ℝ)) := Iff.rfl

theorem hasZeroHypercubeTuranDensity_iff_forall_eps {W : Type*} {H : SimpleGraph W} :
    HasZeroHypercubeTuranDensity H ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (hypercubeExtremalNumber n H : ℝ) ≤ ε * (#(setHypercubeGraph n).edgeFinset : ℝ) := by
  rw [hasZeroHypercubeTuranDensity_def, Asymptotics.isLittleO_iff]
  refine forall₂_congr fun ε _ ↦ ?_; rw [eventually_atTop]
  exact exists_congr fun N ↦ forall₂_congr fun n _ ↦ by
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- `H` has zero Turán density in a hypercube iff `hypercubeDensityRatio H n → 0` as `n → ∞`. -/
theorem hasZeroHypercubeTuranDensity_iff_tendsto {W : Type*} {H : SimpleGraph W} :
    HasZeroHypercubeTuranDensity H ↔ Tendsto (hypercubeDensityRatio H) atTop (nhds 0) := by
  rw [hasZeroHypercubeTuranDensity_def, Asymptotics.isLittleO_iff_tendsto']
  · rfl
  · refine eventually_atTop.mpr ⟨1, fun n hn hzero ↦ ?_⟩
    linarith [Nat.cast_pos (α := ℝ).mpr (card_edgeFinset_setHypercubeGraph_pos hn)]

/-- `H` has zero Turán density in a hypercube iff `hypercubeTuranDensity H = 0`. -/
theorem hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_eq_zero {W : Type*}
    {H : SimpleGraph W} : HasZeroHypercubeTuranDensity H ↔ hypercubeTuranDensity H = 0 := by
  rw [hasZeroHypercubeTuranDensity_iff_tendsto]
  exact ⟨fun h ↦ tendsto_nhds_unique (tendsto_hypercubeDensityRatio H) h,
    fun h ↦ h ▸ tendsto_hypercubeDensityRatio H⟩

/-- `H` fails to have zero Turán density in a hypercube iff `0 < hypercubeTuranDensity H`. -/
theorem not_hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_pos {W : Type*}
    {H : SimpleGraph W} : ¬HasZeroHypercubeTuranDensity H ↔ 0 < hypercubeTuranDensity H := by
  rw [hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_eq_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hypercubeTuranDensity_nonneg H) (Ne.symm hne), ne_of_gt⟩

/-- Zero hypercube Turán density is closed downwards under graph containment `H' ⊑ H`. -/
theorem IsContained.hasZeroHypercubeTuranDensity {W W' : Type*} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : H' ⊑ H) (hzero : HasZeroHypercubeTuranDensity H) :
    HasZeroHypercubeTuranDensity H' := by
  rw [hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_eq_zero] at hzero ⊢
  exact le_antisymm (h.hypercubeTuranDensity_le.trans_eq hzero) (hypercubeTuranDensity_nonneg H')

theorem hasZeroHypercubeTuranDensity_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    HasZeroHypercubeTuranDensity H₁ ↔ HasZeroHypercubeTuranDensity H₂ :=
  ⟨e.isContained'.hasZeroHypercubeTuranDensity, e.isContained.hasZeroHypercubeTuranDensity⟩
end HypercubeTuran

/-! ### 6. Zero and Positive Turán-Density Benchmarks ($K_2$ and $C_4$) -/
section Benchmarks
/-- For a single edge $K_2$ (`completeGraph (Fin 2)`), $\mathrm{ex}(Q_n, K_2) = 0$ for all `n`. -/
theorem hypercubeExtremalNumber_completeGraph_two (n : ℕ) :
    hypercubeExtremalNumber n (completeGraph (Fin 2)) = 0 := by
  rw [← Nat.le_zero, hypercubeExtremalNumber_le_iff]; intro G _ _ hfree
  rw [Nat.le_zero, card_eq_zero, edgeFinset_eq_empty]
  refine eq_bot_iff_forall_not_adj.mpr fun A B hadj ↦ hfree ?_
  refine ⟨⟨⟨fun i ↦ if i = 0 then A else B, fun {i j} hij ↦ ?_⟩, fun i j hEq ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hadj | exact hadj.symm
  · fin_cases i <;> fin_cases j <;> simp_all [hadj.ne, hadj.ne.symm]

/-- The single-edge graph $K_2$ has hypercube Turán density `0`. -/
theorem hypercubeTuranDensity_completeGraph_two :
    hypercubeTuranDensity (completeGraph (Fin 2)) = 0 := by
  refine le_antisymm ?_ (hypercubeTuranDensity_nonneg _)
  have h1 := hypercubeTuranDensity_le_hypercubeDensityRatio (completeGraph (Fin 2)) le_rfl
  simpa [hypercubeDensityRatio_def, hypercubeExtremalNumber_completeGraph_two] using h1

/-- **Positive zero-density witness**: $K_2$ has zero Turán density in a hypercube. -/
theorem hasZeroHypercubeTuranDensity_completeGraph_two :
    HasZeroHypercubeTuranDensity (completeGraph (Fin 2)) :=
  hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_eq_zero.mpr
    hypercubeTuranDensity_completeGraph_two

/-- The $4$-cycle `cycleGraph 4` is cubical (realized inside `setHypercubeGraph 2`). -/
theorem isCubical_cycleGraph_four : (cycleGraph 4).IsCubical := by
  let emb : Fin 4 → Finset (Fin 2) | 0 => ∅ | 1 => {0} | 2 => {0, 1} | 3 => {1}
  refine ⟨2, ⟨⟨⟨emb, fun {u v} huv ↦ ?_⟩, fun u v hEq ↦ ?_⟩⟩⟩
  · fin_cases u <;> fin_cases v <;> simp only [cycleGraph_adj] at huv <;> revert huv <;> decide
  · fin_cases u <;> fin_cases v <;> revert hEq <;> decide

private lemma parity_union_cubeEdgeLayer_free_cycleGraph_four (n r : ℕ) :
    (cycleGraph 4).Free (⨆ i ∈ (Finset.Icc 1 n).filter (fun i ↦ i % 2 = r), cubeEdgeLayer n i) := by
  rintro ⟨f⟩
  let S := (Finset.Icc 1 n).filter fun i ↦ i % 2 = r
  let G := ⨆ i ∈ S, cubeEdgeLayer n i
  have hstep : ∀ {A B : Finset (Fin n)} {i₀ : ℕ}, i₀ ∈ S → (#A = i₀ - 1 ∨ #A = i₀) → G.Adj A B →
      (cubeEdgeLayer n i₀).Adj A B ∧ (#B = i₀ - 1 ∨ #B = i₀) := by
    intro A B i₀ hi₀S hA hadjG
    obtain ⟨j, hjS, hadj⟩ : ∃ j ∈ S, (cubeEdgeLayer n j).Adj A B := by
      simpa only [G, iSup_adj, exists_prop] using hadjG
    have hi₀_par : i₀ % 2 = r := (mem_filter.mp hi₀S).2
    have hj_par : j % 2 = r := (mem_filter.mp hjS).2
    have hi₀_ge : 1 ≤ i₀ := (mem_Icc.mp (mem_filter.mp hi₀S).1).1
    have hj_ge : 1 ≤ j := hadj.2.1
    have hji₀ : j = i₀ := by
      rcases hA with hA | hA <;> rcases hadj.2.2 with ⟨hAj, _⟩ | ⟨hAj, _⟩ <;> omega
    subst hji₀; exact ⟨hadj, by rcases hadj.2.2 with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega⟩
  obtain ⟨i₀, hi₀S, hadj01⟩ : ∃ i₀ ∈ S, (cubeEdgeLayer n i₀).Adj (f 0) (f 1) := by
    simpa only [G, S, iSup_adj, exists_prop, Copy.toHom_apply] using
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have hf0 : #(f 0) = i₀ - 1 ∨ #(f 0) = i₀ := by rcases hadj01.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hf1 : #(f 1) = i₀ - 1 ∨ #(f 1) = i₀ := by rcases hadj01.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨hadj12, hf2⟩ := hstep hi₀S hf1 (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
  obtain ⟨hadj23, _⟩ := hstep hi₀S hf2 (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
  obtain ⟨hadj03, _⟩ := hstep hi₀S hf0 (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
  refine cubeEdgeLayer_free_cycleGraph_four n i₀ ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩
  fin_cases u <;> fin_cases v <;>
    first | exact hadj01 | exact hadj01.symm | exact hadj12 | exact hadj12.symm
          | exact hadj23 | exact hadj23.symm | exact hadj03 | exact hadj03.symm
          | exact absurd huv (by decide)

private lemma card_edgeFinset_le_two_mul_hypercubeExtremalNumber_cycleGraph_four (n : ℕ) :
    #(setHypercubeGraph n).edgeFinset ≤ 2 * hypercubeExtremalNumber n (cycleGraph 4) := by
  classical
  let oddS := (Finset.Icc 1 n).filter fun i ↦ i % 2 = 1
  let evenS := (Finset.Icc 1 n).filter fun i ↦ i % 2 = 0
  let Godd : SimpleGraph (Finset (Fin n)) := ⨆ i ∈ oddS, cubeEdgeLayer n i
  let Geven : SimpleGraph (Finset (Fin n)) := ⨆ i ∈ evenS, cubeEdgeLayer n i
  have hodd_le : Godd ≤ setHypercubeGraph n := iSup₂_le fun i _ ↦ cubeEdgeLayer_le n i
  have heven_le : Geven ≤ setHypercubeGraph n := iSup₂_le fun i _ ↦ cubeEdgeLayer_le n i
  have hsup : Godd ⊔ Geven = setHypercubeGraph n := by
    rw [← iSup_cubeEdgeLayer_eq_setHypercubeGraph n]; ext A B
    simp only [sup_adj, Godd, Geven, oddS, evenS, iSup_adj, mem_filter]
    refine ⟨by rintro (⟨i, ⟨hi, _⟩, h⟩ | ⟨i, ⟨hi, _⟩, h⟩) <;> exact ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    exacts [Or.inr ⟨i, ⟨hi, h0⟩, h⟩, Or.inl ⟨i, ⟨hi, h1⟩, h⟩]
  have hodd_ex : #Godd.edgeFinset ≤ hypercubeExtremalNumber n (cycleGraph 4) :=
    card_edgeFinset_le_hypercubeExtremalNumber hodd_le
      (parity_union_cubeEdgeLayer_free_cycleGraph_four n 1)
  have heven_ex : #Geven.edgeFinset ≤ hypercubeExtremalNumber n (cycleGraph 4) :=
    card_edgeFinset_le_hypercubeExtremalNumber heven_le
      (parity_union_cubeEdgeLayer_free_cycleGraph_four n 0)
  have hunion : #(setHypercubeGraph n).edgeFinset ≤ #Godd.edgeFinset + #Geven.edgeFinset := by
    have hcard : #(setHypercubeGraph n).edgeFinset = #(Godd ⊔ Geven).edgeFinset := by
      congr! 2; exact hsup.symm
    rw [hcard, edgeFinset_sup]; exact card_union_le _ _
  omega

/-- Parity edge-layer lower bound $\mathrm{ex}(Q_n, C_4) \ge \lceil \|Q_n\| / 2 \rceil$ for every
`n : ℕ`. -/
theorem le_hypercubeExtremalNumber_cycleGraph_four (n : ℕ) :
    (#(setHypercubeGraph n).edgeFinset + 1) / 2 ≤ hypercubeExtremalNumber n (cycleGraph 4) := by
  have h := card_edgeFinset_le_two_mul_hypercubeExtremalNumber_cycleGraph_four n; omega

/-- The $4$-cycle `cycleGraph 4` has hypercube Turán density at least `1 / 2`. -/
theorem one_half_le_hypercubeTuranDensity_cycleGraph_four :
    (1 / 2 : ℝ) ≤ hypercubeTuranDensity (cycleGraph 4) := by
  refine le_hypercubeTuranDensity_iff.mpr fun n hn ↦ ?_
  rw [hypercubeDensityRatio_def]
  have hpos : (0 : ℝ) < (#(setHypercubeGraph n).edgeFinset : ℝ) :=
    Nat.cast_pos.mpr (card_edgeFinset_setHypercubeGraph_pos hn)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
  have hnat := card_edgeFinset_le_two_mul_hypercubeExtremalNumber_cycleGraph_four n
  have hreal : (#(setHypercubeGraph n).edgeFinset : ℝ) ≤
      2 * (hypercubeExtremalNumber n (cycleGraph 4) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Negative zero-density witness**: `cycleGraph 4` is cubical and does *not* have zero Turán
density in a hypercube ($\pi_Q(C_4) \ge 1 / 2 > 0$). -/
theorem not_hasZeroHypercubeTuranDensity_cycleGraph_four :
    ¬HasZeroHypercubeTuranDensity (cycleGraph 4) := by
  rw [not_hasZeroHypercubeTuranDensity_iff_hypercubeTuranDensity_pos]
  linarith [one_half_le_hypercubeTuranDensity_cycleGraph_four]
end Benchmarks

end SimpleGraph
