module

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Sym.Card

/-!
# Graph Bandwidth, Vertex Boundaries, and Subset Hypercubes

This module connects finite-graph numberings `PaperLib.SimpleGraph.numberingBandwidth` to the
canonical graph bandwidth `SimpleGraph.bandwidth`, introduces set-level closed neighborhoods
`PaperLib.SimpleGraph.setClosedNeighborFinset` and exterior vertex boundaries
`PaperLib.SimpleGraph.setVertexBoundaryFinset`, defines the subset realization
`PaperLib.SimpleGraph.subsetHypercubeGraph` on `Finset α`, and proves the fundamental
bandwidth-versus-vertex-boundary inequality
`PaperLib.SimpleGraph.card_setVertexBoundaryFinset_le_numberingBandwidth`.

## Main definitions

* `PaperLib.SimpleGraph.numberingBandwidth`, `PaperLib.SimpleGraph.numberingBandwidthIcc`:
  bandwidth of a bijection `η : V ≃ Fin (Fintype.card V)` (and `1`-based variant
  `V ≃ Set.Icc 1 (Fintype.card V)`).
* `PaperLib.SimpleGraph.setClosedNeighborFinset`, `PaperLib.SimpleGraph.setVertexBoundaryFinset`:
  set-level closed neighborhoods and exterior vertex boundaries in finite simple graphs.
* `PaperLib.SimpleGraph.subsetHypercubeGraph`, `PaperLib.SimpleGraph.subsetHypercubeGraphCongr`,
  `PaperLib.SimpleGraph.hypercubeGraphIsoSubsetHypercubeGraph`,
  `PaperLib.SimpleGraph.hypercubeGraphIsoSubsetIcc`: subset-hypercube realization and isomorphisms
  with `SimpleGraph.hypercubeGraph n`.

## Main results

* `PaperLib.SimpleGraph.hasBandwidthLe_iff_exists_numberingBandwidth_le`,
  `PaperLib.SimpleGraph.bandwidth_eq_sInf_numberingBandwidth`,
  `PaperLib.SimpleGraph.dist_le_numberingBandwidth`,
  `PaperLib.SimpleGraph.numberingBandwidth_le_iff`,
  `PaperLib.SimpleGraph.bandwidth_le_numberingBandwidth`,
  `PaperLib.SimpleGraph.exists_numbering_bandwidth_eq`,
  `PaperLib.SimpleGraph.le_bandwidth_iff_forall_numberingBandwidth`,
  `PaperLib.SimpleGraph.bandwidth_congr`: numbering-level API for graph bandwidth.
* `PaperLib.SimpleGraph.card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset`,
  `PaperLib.SimpleGraph.card_setVertexBoundaryFinset_le_numberingBandwidth`,
  `PaperLib.SimpleGraph.card_setVertexBoundaryFinset_le_bandwidth`:
  set-level vertex boundaries and bandwidth lower bound.
* `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_eq_subsetHypercubeGraph`,
  `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_one`,
  `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_two`: subset-hypercube invariance and concrete
  small-dimension evaluations.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1(3)
  (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* L. H. Harper, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge University
  Press, 2004. DOI: `10.1017/cbo9780511616679`.
* Simone Costa, Stefano Della Fiore, *A bandwidth refinement of the Erdős distinct subset sums
  bound*, arXiv:2609.27941 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section Bandwidth

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- Bandwidth of a vertex numbering `η : V ≃ Fin (Fintype.card V)` of a finite simple graph `G`:
the maximum of `|η u - η v|` over all edges `{u, v}` of `G` (and `0` when `G` has no edges). -/
noncomputable def numberingBandwidth (η : V ≃ Fin (Fintype.card V)) : ℕ := by
  classical
  exact G.edgeFinset.sup
    (Sym2.lift ⟨fun u v ↦ Nat.dist (η u).val (η v).val, fun _ _ ↦ Nat.dist_comm _ _⟩)

/-- Definitional unfolding of `PaperLib.SimpleGraph.numberingBandwidth`. -/
theorem numberingBandwidth_def (η : V ≃ Fin (Fintype.card V)) :
    numberingBandwidth G η =
      (by
        classical
        exact G.edgeFinset.sup
          (Sym2.lift ⟨fun u v ↦ Nat.dist (η u).val (η v).val, fun _ _ ↦ Nat.dist_comm _ _⟩)) := by
  rfl

/-- Along any edge `G.Adj u v`, the label distance `Nat.dist (η u).val (η v).val` is bounded by
`numberingBandwidth G η`. -/
theorem dist_le_numberingBandwidth {η : V ≃ Fin (Fintype.card V)} {u v : V} (hadj : G.Adj u v) :
    Nat.dist (η u).val (η v).val ≤ numberingBandwidth G η := by
  classical
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  simpa [numberingBandwidth_def] using Finset.le_sup
    (f := Sym2.lift ⟨fun a b ↦ Nat.dist (η a).val (η b).val, fun _ _ ↦ Nat.dist_comm _ _⟩) he

/-- Upper-bound characterization of `PaperLib.SimpleGraph.numberingBandwidth`:
`numberingBandwidth G η ≤ k` if and only if `Nat.dist (η u).val (η v).val ≤ k` for every edge
`G.Adj u v`. -/
theorem numberingBandwidth_le_iff {η : V ≃ Fin (Fintype.card V)} {k : ℕ} :
    numberingBandwidth G η ≤ k ↔ ∀ u v : V, G.Adj u v → Nat.dist (η u).val (η v).val ≤ k := by
  classical
  rw [numberingBandwidth_def, Finset.sup_le_iff]
  constructor
  · intro h u v huv
    exact h s(u, v) (G.mem_edgeFinset.mpr huv)
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
    exact h u v (G.mem_edgeFinset.mp he)

/-- Every numbering of the edgeless graph `⊥` has bandwidth `0`. -/
@[simp]
theorem numberingBandwidth_bot (η : V ≃ Fin (Fintype.card V)) :
    numberingBandwidth (⊥ : SimpleGraph V) η = 0 := by
  rw [← Nat.le_zero, numberingBandwidth_le_iff]
  intro u v huv
  simp at huv

/-- One-based variant of `PaperLib.SimpleGraph.numberingBandwidth` for a bijection
`η : V ≃ Set.Icc 1 (Fintype.card V)` matching `{1, ..., m}`. -/
noncomputable def numberingBandwidthIcc (η : V ≃ Set.Icc 1 (Fintype.card V)) : ℕ := by
  classical
  exact G.edgeFinset.sup
    (Sym2.lift ⟨fun u v ↦ Nat.dist (η u).val (η v).val, fun _ _ ↦ Nat.dist_comm _ _⟩)

/-- Definitional unfolding of `PaperLib.SimpleGraph.numberingBandwidthIcc`. -/
theorem numberingBandwidthIcc_def (η : V ≃ Set.Icc 1 (Fintype.card V)) :
    numberingBandwidthIcc G η =
      (by
        classical
        exact G.edgeFinset.sup
          (Sym2.lift ⟨fun u v ↦ Nat.dist (η u).val (η v).val, fun _ _ ↦ Nat.dist_comm _ _⟩)) := by
  rfl

/-- Shifting between `0`-based `Fin m` and `1`-based `Set.Icc 1 m` preserves numbering bandwidth. -/
theorem numberingBandwidthIcc_eq (η : V ≃ Set.Icc 1 (Fintype.card V)) :
    let e : Set.Icc 1 (Fintype.card V) ≃ Fin (Fintype.card V) :=
      { toFun := fun k ↦ ⟨k.val - 1, by
            have hk1 : 1 ≤ k.val := k.property.1
            have hk2 : k.val ≤ Fintype.card V := k.property.2
            omega⟩
        invFun := fun k ↦ ⟨k.val + 1, ⟨by omega, by omega⟩⟩
        left_inv := fun k ↦ Subtype.ext (by have hk1 : 1 ≤ k.val := k.property.1; dsimp; omega)
        right_inv := fun k ↦ Fin.ext (by simp) }
    numberingBandwidthIcc G η = numberingBandwidth G (η.trans e) := by
  classical
  intro e
  dsimp only [numberingBandwidthIcc, numberingBandwidth]
  refine Finset.sup_congr rfl fun x _ ↦ ?_
  induction x using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk, Equiv.trans_apply, e, Equiv.coe_fn_mk]
  have hu := (η u).property.1
  have hv := (η v).property.1
  rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]
  omega

private lemma natAbs_sub_eq_natDist (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = Nat.dist a b := by
  rw [Nat.dist_eq_max_sub_min]
  omega

/-- On a finite vertex type `V`, `G.HasBandwidthLe k` holds if and only if some numbering
`η : V ≃ Fin (Fintype.card V)` has `numberingBandwidth G η ≤ k`. -/
theorem hasBandwidthLe_iff_exists_numberingBandwidth_le {k : ℕ} :
    G.HasBandwidthLe k ↔ ∃ η : V ≃ Fin (Fintype.card V), numberingBandwidth G η ≤ k := by
  constructor
  · rintro ⟨n, v, hv⟩
    have hn : n = Fintype.card V := (Fintype.card_fin n).symm.trans (Fintype.card_congr v)
    subst hn
    refine ⟨v.symm, (numberingBandwidth_le_iff G).mpr fun u w huw ↦ ?_⟩
    rw [← natAbs_sub_eq_natDist]
    exact hv (by simpa using huw)
  · rintro ⟨η, hη⟩
    refine ⟨Fintype.card V, η.symm, fun i j hij ↦ ?_⟩
    rw [natAbs_sub_eq_natDist]
    simpa using (dist_le_numberingBandwidth G (η := η) hij).trans hη

/-- Every vertex numbering has bandwidth at least `G.bandwidth`. -/
theorem bandwidth_le_numberingBandwidth (η : V ≃ Fin (Fintype.card V)) :
    G.bandwidth ≤ numberingBandwidth G η :=
  bandwidth_le_iff.mpr ((hasBandwidthLe_iff_exists_numberingBandwidth_le G).mpr ⟨η, le_rfl⟩)

/-- Every finite simple graph admits an optimal numbering attaining `G.bandwidth`. -/
theorem exists_numbering_bandwidth_eq :
    ∃ η : V ≃ Fin (Fintype.card V), numberingBandwidth G η = G.bandwidth := by
  obtain ⟨η, hη⟩ :=
    (hasBandwidthLe_iff_exists_numberingBandwidth_le G).mp G.hasBandwidthLe_bandwidth
  exact ⟨η, le_antisymm hη (bandwidth_le_numberingBandwidth G η)⟩

/-- Characterization of `SimpleGraph.bandwidth` as the minimum of `numberingBandwidth G` over all
bijections `η : V ≃ Fin (Fintype.card V)`. -/
theorem bandwidth_eq_sInf_numberingBandwidth :
    G.bandwidth = sInf (Set.range (numberingBandwidth G)) := by
  refine le_antisymm
    (le_csInf ⟨_, Fintype.equivFin V, rfl⟩ fun _ ⟨η, hη⟩ ↦
      hη ▸ bandwidth_le_numberingBandwidth G η)
    ?_
  obtain ⟨η, hη⟩ := exists_numbering_bandwidth_eq G
  exact hη ▸ Nat.sInf_le ⟨η, rfl⟩

/-- Numbering-level lower-bound characterization of `SimpleGraph.bandwidth`: `k ≤ G.bandwidth` if
and only if every vertex numbering `η` has bandwidth at least `k`. -/
theorem le_bandwidth_iff_forall_numberingBandwidth {k : ℕ} :
    k ≤ G.bandwidth ↔ ∀ η : V ≃ Fin (Fintype.card V), k ≤ numberingBandwidth G η :=
  ⟨fun h η ↦ h.trans (bandwidth_le_numberingBandwidth G η), fun h ↦ by
    obtain ⟨η, hη⟩ := exists_numbering_bandwidth_eq G
    exact hη ▸ h η⟩

end Bandwidth

section BandwidthCongr

/-- Graph isomorphism invariance of numbering bandwidth. -/
theorem numberingBandwidth_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (η : W ≃ Fin (Fintype.card W)) :
    let e' : Fin (Fintype.card W) ≃ Fin (Fintype.card V) :=
      { toFun := Fin.cast (Fintype.card_congr e.toEquiv).symm
        invFun := Fin.cast (Fintype.card_congr e.toEquiv)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    numberingBandwidth G₁ ((e.toEquiv.trans η).trans e') = numberingBandwidth G₂ η := by
  intro e'
  refine le_antisymm ?_ ?_
  · rw [numberingBandwidth_le_iff]
    intro u v huv
    have heq : Nat.dist ((e.toEquiv.trans η).trans e' u).val
        ((e.toEquiv.trans η).trans e' v).val = Nat.dist (η (e u)).val (η (e v)).val := rfl
    rw [heq]
    exact dist_le_numberingBandwidth G₂ ((e.map_rel_iff).mpr huv)
  · rw [numberingBandwidth_le_iff]
    intro u' v' hu'v'
    have huv : G₁.Adj (e.symm u') (e.symm v') := (e.symm.map_rel_iff).mpr hu'v'
    have hle := dist_le_numberingBandwidth G₁ (η := (e.toEquiv.trans η).trans e') huv
    simpa only [Equiv.trans_apply, e', Equiv.coe_fn_mk, Fin.val_cast,
      RelIso.coe_fn_toEquiv, e.apply_symm_apply] using hle

/-- Graph isomorphism invariance of `SimpleGraph.bandwidth`. -/
theorem bandwidth_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.bandwidth = G₂.bandwidth :=
  e.bandwidth_eq

end BandwidthCongr

section VertexBoundary

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The closed neighborhood of a vertex subset `S : Finset V`, consisting of `S` together with all
vertices adjacent in `G` to at least one vertex in `S`. -/
noncomputable def setClosedNeighborFinset (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ v ∈ S ∨ ∃ u ∈ S, G.Adj u v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.setClosedNeighborFinset`. -/
theorem setClosedNeighborFinset_def (S : Finset V) :
    setClosedNeighborFinset G S =
      (by classical exact Finset.univ.filter (fun v ↦ v ∈ S ∨ ∃ u ∈ S, G.Adj u v)) := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.setClosedNeighborFinset`. -/
@[simp, grind =]
theorem mem_setClosedNeighborFinset {S : Finset V} {v : V} :
    v ∈ setClosedNeighborFinset G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [setClosedNeighborFinset_def]

/-- Every subset `S` is contained in its closed neighborhood `setClosedNeighborFinset G S`. -/
theorem subset_setClosedNeighborFinset (S : Finset V) :
    S ⊆ setClosedNeighborFinset G S :=
  fun _ hv ↦ (mem_setClosedNeighborFinset G).mpr (Or.inl hv)

/-- The closed neighborhood of `∅` is `∅`. -/
@[simp]
theorem setClosedNeighborFinset_empty : setClosedNeighborFinset G ∅ = ∅ := by
  ext v
  simp

/-- Monotonicity of `PaperLib.SimpleGraph.setClosedNeighborFinset` under subset inclusion. -/
theorem setClosedNeighborFinset_mono {S T : Finset V} (hST : S ⊆ T) :
    setClosedNeighborFinset G S ⊆ setClosedNeighborFinset G T := by
  intro v hv
  rw [mem_setClosedNeighborFinset] at hv ⊢
  rcases hv with hvS | ⟨u, huS, hadj⟩
  · exact Or.inl (hST hvS)
  · exact Or.inr ⟨u, hST huS, hadj⟩

/-- The exterior vertex boundary of `S : Finset V` in `G`: vertices outside `S` that are adjacent
to at least one vertex of `S`. -/
noncomputable def setVertexBoundaryFinset (S : Finset V) : Finset V := by
  classical
  exact setClosedNeighborFinset G S \ S

/-- Definitional unfolding of `PaperLib.SimpleGraph.setVertexBoundaryFinset`. -/
theorem setVertexBoundaryFinset_def (S : Finset V) :
    setVertexBoundaryFinset G S =
      (by classical exact setClosedNeighborFinset G S \ S) := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.setVertexBoundaryFinset`. -/
@[simp, grind =]
theorem mem_setVertexBoundaryFinset {S : Finset V} {v : V} :
    v ∈ setVertexBoundaryFinset G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  rw [setVertexBoundaryFinset_def, Finset.mem_sdiff, mem_setClosedNeighborFinset]
  tauto

/-- `S` and `setVertexBoundaryFinset G S` are disjoint. -/
theorem disjoint_setVertexBoundaryFinset (S : Finset V) :
    Disjoint S (setVertexBoundaryFinset G S) := by
  rw [Finset.disjoint_left]
  intro v hvS hvb
  exact ((mem_setVertexBoundaryFinset G).mp hvb).1 hvS

/-- `setClosedNeighborFinset G S` is the disjoint union of `S` and
`setVertexBoundaryFinset G S`. -/
theorem setClosedNeighborFinset_eq_union_setVertexBoundaryFinset [DecidableEq V] (S : Finset V) :
    setClosedNeighborFinset G S = S ∪ setVertexBoundaryFinset G S := by
  ext v
  simp only [Finset.mem_union, mem_setClosedNeighborFinset, mem_setVertexBoundaryFinset]
  tauto

/-- Cardinality decomposition
`#(setClosedNeighborFinset G S) = S.card + #(setVertexBoundaryFinset G S)`. -/
theorem card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset (S : Finset V) :
    #(setClosedNeighborFinset G S) = S.card + #(setVertexBoundaryFinset G S) := by
  classical
  rw [setClosedNeighborFinset_eq_union_setVertexBoundaryFinset G S,
    Finset.card_union_of_disjoint (disjoint_setVertexBoundaryFinset G S)]

/-- The exterior vertex boundary of `∅` is `∅`. -/
@[simp]
theorem setVertexBoundaryFinset_empty : setVertexBoundaryFinset G ∅ = ∅ := by
  ext v
  simp

/-- The exterior vertex boundary of `Finset.univ` is `∅`. -/
@[simp]
theorem setVertexBoundaryFinset_univ : setVertexBoundaryFinset G Finset.univ = ∅ := by
  ext v
  simp

/-- **Fundamental bandwidth lower bound**: for any numbering `η : V ≃ Fin (Fintype.card V)` and any
prefix threshold `k : ℕ`, the exterior vertex boundary of `S = {v | (η v).val < k}` has cardinality
at most `numberingBandwidth G η`. -/
theorem card_setVertexBoundaryFinset_le_numberingBandwidth
    (η : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    #(setVertexBoundaryFinset G (Finset.univ.filter (fun v ↦ (η v).val < k))) ≤
      numberingBandwidth G η := by
  rw [← Finset.card_range (numberingBandwidth G η)]
  refine Finset.card_le_card_of_injOn (fun u ↦ (η u).val - k) ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, mem_setVertexBoundaryFinset] at hu
    rcases hu with ⟨huS, v, hvS, hvu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
    have : k ≤ (η u).val := Nat.le_of_not_lt huS
    have hdist := dist_le_numberingBandwidth G (η := η) hvu
    have hlt : (η u).val - k < Nat.dist (η v).val (η u).val := by
      rw [Nat.dist_eq_max_sub_min]
      omega
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le hlt hdist))
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, mem_setVertexBoundaryFinset] at hu₁ hu₂
    have hk₁ : k ≤ (η u₁).val := by
      have h1 := hu₁.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
      omega
    have hk₂ : k ≤ (η u₂).val := by
      have h2 := hu₂.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      omega
    exact η.injective (Fin.ext (by dsimp only at heq; omega))

/-- If every `k`-element vertex subset of `G` (`k ≤ Fintype.card V`) has exterior vertex boundary
of size at least `b`, then `b ≤ G.bandwidth`. -/
theorem card_setVertexBoundaryFinset_le_bandwidth {k b : ℕ} (hk : k ≤ Fintype.card V)
    (hbd : ∀ S : Finset V, S.card = k → b ≤ #(setVertexBoundaryFinset G S)) :
    b ≤ G.bandwidth := by
  rw [le_bandwidth_iff_forall_numberingBandwidth G]
  intro η
  let S : Finset V := Finset.univ.filter (fun v ↦ (η v).val < k)
  have hScard : S.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun v _ ↦ (η v).val) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h
      exact η.injective (Fin.ext h)
    · intro j hj
      have hj_lt : j < Fintype.card V := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      exact ⟨η.symm ⟨j, hj_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hj⟩,
        by simp⟩
  exact (hbd S hScard).trans (card_setVertexBoundaryFinset_le_numberingBandwidth G η k)

end VertexBoundary

section SubsetHypercube

/-- The hypercube graph on finite subsets `Finset α`, where two subsets are adjacent if and only if
their symmetric difference has cardinality `1`. -/
def subsetHypercubeGraph (α : Type*) [DecidableEq α] : SimpleGraph (Finset α) where
  Adj S T := (symmDiff S T).card = 1
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.subsetHypercubeGraph`. -/
theorem subsetHypercubeGraph_def (α : Type*) [DecidableEq α] :
    subsetHypercubeGraph α =
      { Adj := fun S T ↦ (symmDiff S T).card = 1
        symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := by
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.subsetHypercubeGraph`. -/
@[simp, grind =]
theorem subsetHypercubeGraph_adj {α : Type*} [DecidableEq α] {S T : Finset α} :
    (subsetHypercubeGraph α).Adj S T ↔ (symmDiff S T).card = 1 := Iff.rfl

/-- Two finite subsets are adjacent in `PaperLib.SimpleGraph.subsetHypercubeGraph α` if and only if
one is obtained from the other by inserting a single new element. -/
theorem subsetHypercubeGraph_adj_iff_exists_insert {α : Type*} [DecidableEq α] {S T : Finset α} :
    (subsetHypercubeGraph α).Adj S T ↔
      (∃ i ∉ S, T = insert i S) ∨ (∃ i ∉ T, S = insert i T) := by
  rw [subsetHypercubeGraph_adj, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have him : i ∈ symmDiff S T := hi ▸ Finset.mem_singleton_self i
    rcases Finset.mem_symmDiff.mp him with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩
    · right
      refine ⟨i, hiT, ?_⟩
      ext x
      have hiff : x ∈ symmDiff S T ↔ x = i := by rw [hi, Finset.mem_singleton]
      rw [Finset.mem_symmDiff] at hiff
      rw [Finset.mem_insert]
      by_cases hx : x = i
      · subst hx
        tauto
      · tauto
    · left
      refine ⟨i, hiS, ?_⟩
      ext x
      have hiff : x ∈ symmDiff S T ↔ x = i := by rw [hi, Finset.mem_singleton]
      rw [Finset.mem_symmDiff] at hiff
      rw [Finset.mem_insert]
      by_cases hx : x = i
      · subst hx
        tauto
      · tauto
  · have hstep : ∀ {A B : Finset α} {i : α}, i ∉ A → B = insert i A → symmDiff A B = {i} := by
      intro A B i hiA hB
      subst hB
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = i
      · subst hx
        tauto
      · tauto
    rintro (⟨i, hiS, hT⟩ | ⟨i, hiT, hS⟩)
    · exact ⟨i, hstep hiS hT⟩
    · rw [symmDiff_comm]
      exact ⟨i, hstep hiT hS⟩

/-- Graph isomorphism between subset hypercubes induced by an equivalence of ground types. -/
def subsetHypercubeGraphCongr {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    subsetHypercubeGraph α ≃g subsetHypercubeGraph β where
  toEquiv := Equiv.finsetCongr e
  map_rel_iff' {S T} := by
    simp only [subsetHypercubeGraph_adj]
    have hmap : symmDiff (S.map e.toEmbedding) (T.map e.toEmbedding) =
        (symmDiff S T).map e.toEmbedding := by
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro (⟨⟨x, hxS, rfl⟩, hyT⟩ | ⟨⟨x, hxT, rfl⟩, hyS⟩)
        · exact ⟨x, Or.inl ⟨hxS, fun hxT ↦ hyT ⟨x, hxT, rfl⟩⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hxT, fun hxS ↦ hyS ⟨x, hxS, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, hxT⟩ | ⟨hxT, hxS⟩, rfl⟩
        · exact Or.inl ⟨⟨x, hxS, rfl⟩, fun ⟨x', hx', heq⟩ ↦ hxT (e.injective heq ▸ hx')⟩
        · exact Or.inr ⟨⟨x, hxT, rfl⟩, fun ⟨x', hx', heq⟩ ↦ hxS (e.injective heq ▸ hx')⟩
    simp [Equiv.finsetCongr_apply, hmap]

@[simp, grind =]
theorem subsetHypercubeGraphCongr_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (S : Finset α) :
    subsetHypercubeGraphCongr e S = S.map e.toEmbedding := by
  rfl

@[simp, grind =]
theorem subsetHypercubeGraphCongr_symm_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (T : Finset β) :
    (subsetHypercubeGraphCongr e).symm T = T.map e.symm.toEmbedding := by
  rfl

/-- Canonical graph isomorphism `hypercubeGraph n ≃g subsetHypercubeGraph (Fin n)` identifying
bitstrings `x : Fin n → Bool` with their `true`-support subsets in `Finset (Fin n)`. -/
def hypercubeGraphIsoSubsetHypercubeGraph (n : ℕ) :
    hypercubeGraph n ≃g subsetHypercubeGraph (Fin n) where
  toFun x := Finset.univ.filter (fun i ↦ x i = true)
  invFun S i := decide (i ∈ S)
  left_inv x := by
    ext i
    simp
  right_inv S := by
    ext i
    simp
  map_rel_iff' {x y} := by
    simp only [subsetHypercubeGraph_adj, hypercubeGraph_adj_iff_hammingDist_eq_one,
      hammingDist]
    dsimp only [Equiv.coe_fn_mk]
    have hset : symmDiff (Finset.univ.filter (fun i ↦ x i = true))
        (Finset.univ.filter (fun i ↦ y i = true)) =
        Finset.univ.filter (fun i ↦ x i ≠ y i) := by
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> simp
    rw [hset]

@[simp, grind =]
theorem hypercubeGraphIsoSubsetHypercubeGraph_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeGraphIsoSubsetHypercubeGraph n x = Finset.univ.filter (fun i ↦ x i = true) := by
  rfl

@[simp, grind =]
theorem hypercubeGraphIsoSubsetHypercubeGraph_symm_apply (n : ℕ) (S : Finset (Fin n))
    (i : Fin n) :
    (hypercubeGraphIsoSubsetHypercubeGraph n).symm S i = decide (i ∈ S) := by
  rfl

/-- Canonical graph isomorphism `hypercubeGraph n ≃g subsetHypercubeGraph (Finset.Icc 1 n)`
realizing `Q_n` on subsets of `{1, ..., n}`. -/
def hypercubeGraphIsoSubsetIcc (n : ℕ) :
    hypercubeGraph n ≃g subsetHypercubeGraph (Finset.Icc 1 n) :=
  (hypercubeGraphIsoSubsetHypercubeGraph n).trans
    (subsetHypercubeGraphCongr
      { toFun := fun i ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        invFun := fun j ↦ ⟨j.val - 1, by have hj := Finset.mem_Icc.mp j.property; omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun j ↦ Subtype.ext (by
          have hj := Finset.mem_Icc.mp j.property
          dsimp
          omega) })

/-- The Boolean hypercube `hypercubeGraph n` and subset hypercube `subsetHypercubeGraph (Fin n)`
have equal bandwidth. -/
theorem bandwidth_hypercubeGraph_eq_subsetHypercubeGraph (n : ℕ) :
    (hypercubeGraph n).bandwidth = (subsetHypercubeGraph (Fin n)).bandwidth :=
  bandwidth_congr (hypercubeGraphIsoSubsetHypercubeGraph n)

/-- The Boolean hypercube `hypercubeGraph n` and `1`-based subset hypercube
`subsetHypercubeGraph (Finset.Icc 1 n)` have equal bandwidth. -/
theorem bandwidth_hypercubeGraph_eq_subsetHypercubeGraph_Icc (n : ℕ) :
    (hypercubeGraph n).bandwidth = (subsetHypercubeGraph (Finset.Icc 1 n)).bandwidth :=
  bandwidth_congr (hypercubeGraphIsoSubsetIcc n)

end SubsetHypercube

section Witnesses

/-- Base case: the `0`-dimensional hypercube has a single vertex and bandwidth `0`. -/
@[simp]
theorem bandwidth_hypercubeGraph_zero : (hypercubeGraph 0).bandwidth = 0 := by
  have hbot : hypercubeGraph 0 = ⊥ := hypercubeGraph_eq_bot_iff.mpr rfl
  rw [hbot, bandwidth_bot]

/-- Base case: the `1`-dimensional hypercube `Q_1` is isomorphic to `K_2` and has bandwidth `1`. -/
@[simp]
theorem bandwidth_hypercubeGraph_one : (hypercubeGraph 1).bandwidth = 1 := by
  have htop : hypercubeGraph 1 = ⊤ := by
    ext x y
    simp only [hypercubeGraph_adj, top_adj, ne_eq]
    constructor
    · rintro ⟨i, hne, _⟩
      exact fun heq ↦ hne (congrFun heq i)
    · intro hxy
      refine ⟨0, fun h0 ↦ hxy (funext fun j ↦ ?_), fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩
      rwa [Fin.eq_zero j]
  rw [htop, bandwidth_top]
  simp

/-- Base case: the `2`-dimensional hypercube `Q_2` (the `4`-cycle) has bandwidth `2`. -/
@[simp]
theorem bandwidth_hypercubeGraph_two : (hypercubeGraph 2).bandwidth = 2 := by
  apply le_antisymm
  · let η : (Fin 2 → Bool) ≃ Fin (Fintype.card (Fin 2 → Bool)) :=
      { toFun := fun x ↦ ⟨(x 0).toNat + 2 * (x 1).toNat, by
          cases x 0 <;> cases x 1 <;> simp⟩
        invFun := fun k i ↦
          if i.val = 0 then decide (k.val % 2 = 1) else decide (k.val / 2 = 1)
        left_inv := fun x ↦ by
          ext i
          fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
        right_inv := fun k ↦ Fin.ext (by
          rcases k with ⟨k, hk⟩
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hk
          interval_cases k <;> simp) }
    refine (bandwidth_le_numberingBandwidth (hypercubeGraph 2) η).trans ?_
    rw [numberingBandwidth_le_iff]
    intro u v huv
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp huv
    fin_cases i <;> cases hu0 : u 0 <;> cases hu1 : u 1 <;>
      simp [η, Function.update, hu0, hu1, Nat.dist]
  · refine card_setVertexBoundaryFinset_le_bandwidth (hypercubeGraph 2) (k := 2)
      (by simp) fun S hScard ↦ ?_
    classical
    obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hnb_u : ((hypercubeGraph 2).neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
    have hnb_v : ((hypercubeGraph 2).neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]
    have hadj_or : (hypercubeGraph 2).Adj u v ∨ ¬(hypercubeGraph 2).Adj u v := em _
    rcases hadj_or with hadj | hnadj
    · have hbu : ∃ x ∈ (hypercubeGraph 2).neighborFinset u, x ∉ S := by
        by_contra hall
        push Not at hall
        have hsub : insert u ((hypercubeGraph 2).neighborFinset u) ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨huS, fun x hx ↦ hall x hx⟩
        have hnot : u ∉ (hypercubeGraph 2).neighborFinset u := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, hnb_u, hScard] at hcard
        omega
      have hbv : ∃ y ∈ (hypercubeGraph 2).neighborFinset v, y ∉ S := by
        by_contra hall
        push Not at hall
        have hsub : insert v ((hypercubeGraph 2).neighborFinset v) ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨hvS, fun y hy ↦ hall y hy⟩
        have hnot : v ∉ (hypercubeGraph 2).neighborFinset v := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, hnb_v, hScard] at hcard
        omega
      obtain ⟨x, hxu, hxS⟩ := hbu
      obtain ⟨y, hyv, hyS⟩ := hbv
      have hne_xy : x ≠ y := by
        rintro rfl
        have hxu' : (hypercubeGraph 2).Adj u x := (mem_neighborFinset _ _ _).mp hxu
        have hxv' : (hypercubeGraph 2).Adj v x := (mem_neighborFinset _ _ _).mp hyv
        have hbip := isBipartite_hypercubeGraph 2
        obtain ⟨c⟩ := hbip
        have h1 : (c u).val ≠ (c x).val := Fin.val_ne_of_ne (c.valid hxu')
        have h2 : (c v).val ≠ (c x).val := Fin.val_ne_of_ne (c.valid hxv')
        have h3 : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
        omega
      have hx_bd : x ∈ setVertexBoundaryFinset (hypercubeGraph 2) S :=
        (mem_setVertexBoundaryFinset (hypercubeGraph 2)).mpr
          ⟨hxS, u, huS, (mem_neighborFinset _ _ _).mp hxu⟩
      have hy_bd : y ∈ setVertexBoundaryFinset (hypercubeGraph 2) S :=
        (mem_setVertexBoundaryFinset (hypercubeGraph 2)).mpr
          ⟨hyS, v, hvS, (mem_neighborFinset _ _ _).mp hyv⟩
      exact Finset.one_lt_card.mpr ⟨x, hx_bd, y, hy_bd, hne_xy⟩
    · have hsub_bd : ((hypercubeGraph 2).neighborFinset u) ⊆
          setVertexBoundaryFinset (hypercubeGraph 2) S := by
        intro x hx
        have hxu : (hypercubeGraph 2).Adj u x := (mem_neighborFinset _ _ _).mp hx
        have hxS : x ∉ S := by
          intro hxS
          have hpair : S = {u, v} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩)
            (by rw [Finset.card_pair huv, hScard])).symm
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · exact (hypercubeGraph 2).ne_of_adj hxu rfl
          · exact hnadj hxu
        exact (mem_setVertexBoundaryFinset (hypercubeGraph 2)).mpr ⟨hxS, u, huS, hxu⟩
      have hle := Finset.card_le_card hsub_bd
      rwa [hnb_u] at hle

end Witnesses

end PaperLib.SimpleGraph
