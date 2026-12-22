module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# Neighbor Bootstrap Percolation: Closed Sets, Stabilization Time, and Closures

This module develops closed vertex subsets, stabilization time, closures, closed-induced-subgraph
restrictions, and extremal percolation time for `r`-neighbor bootstrap percolation on finite
simple graphs, building on `PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs`:

1. **Closed vertex subsets (`SimpleGraph.IsNeighborClosed`)**: subsets fixed by
   `neighborBootstrapStep r`, characterized by every outside vertex having strictly fewer than `r`
   neighbors inside, invariance of iterations, and graph-isomorphism invariance.
2. **Stabilization time (`SimpleGraph.neighborBootstrapTime`)**: the least step at which
   `neighborBootstrapSet r S` stabilizes, bounded above by `Fintype.card V`, vanishing precisely
   on closed sets, and invariant under graph isomorphisms.
3. **Bootstrap closure (`SimpleGraph.neighborBootstrapClosure`)**: the eventual fixed point
   `G.neighborBootstrapSet r S (G.neighborBootstrapTime r S)` as the least `r`-neighbor closed
   superset of `S`, characterizations of percolation in terms of closure and hitting times, and
   isomorphism equivariance.
4. **Induced-subgraph embeddings onto closed images**: commutation of `neighborBootstrapStep`,
   `neighborBootstrapSet`, `neighborBootstrapClosure`, and `neighborBootstrapTime` with graph
   embeddings `H ↪g G` whose vertex image is `r`-neighbor closed in `G`.
5. **Extremal percolation time (`SimpleGraph.maxNeighborPercolationTime`)**: the maximum
   percolation time over all `r`-neighbor percolating subsets, attainment, upper and lower
   characterizations, boundary evaluations on `⊥` and at `r = 0`, and concrete witnesses on `K_3`.

## Main declarations

- `SimpleGraph.IsNeighborClosed`, `SimpleGraph.isNeighborClosed_iff_forall`,
  `SimpleGraph.Iso.isNeighborClosed_iff`: fixed-point sets of `neighborBootstrapStep r`.
- `SimpleGraph.neighborBootstrapTime`, `SimpleGraph.neighborBootstrapTime_le_card`,
  `SimpleGraph.neighborBootstrapTime_eq_zero_iff`, `SimpleGraph.Iso.neighborBootstrapTime_eq`:
  stabilization time of `r`-neighbor bootstrap percolation.
- `SimpleGraph.neighborBootstrapClosure`,
  `SimpleGraph.isNeighborClosed_neighborBootstrapClosure`,
  `SimpleGraph.neighborBootstrapClosure_subset_of_isNeighborClosed`,
  `SimpleGraph.isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ`,
  `SimpleGraph.neighborBootstrapTime_eq_of_isNeighborPercolating`,
  `SimpleGraph.Iso.map_neighborBootstrapClosure`: eventual fixed-point closure operator.
- `SimpleGraph.Embedding.map_neighborBootstrapStep_of_isNeighborClosed`,
  `SimpleGraph.Embedding.map_neighborBootstrapSet_of_isNeighborClosed`,
  `SimpleGraph.Embedding.map_neighborBootstrapClosure_of_isNeighborClosed`,
  `SimpleGraph.Embedding.neighborBootstrapTime_map_of_isNeighborClosed`: restriction to
  `r`-neighbor closed induced subgraphs.
- `SimpleGraph.maxNeighborPercolationTime`, `SimpleGraph.maxNeighborPercolationTime_le_card`,
  `SimpleGraph.Iso.maxNeighborPercolationTime_eq`, `SimpleGraph.maxNeighborPercolationTime_bot`,
  `SimpleGraph.maxNeighborPercolationTime_zero`,
  `SimpleGraph.maxNeighborPercolationTime_completeGraph_fin_three`: extremal percolation time and
  small-graph witnesses.

## References

* Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube*, arXiv:2503.00990 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section NeighborClosed

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S` is `r`-neighbor closed in `G` if one step of `r`-neighbor bootstrap
percolation leaves `S` unchanged. -/
def IsNeighborClosed (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : Prop :=
  G.neighborBootstrapStep r S = S

/-- Definitional expansion of `SimpleGraph.IsNeighborClosed`. -/
theorem isNeighborClosed_def [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.IsNeighborClosed r S = (G.neighborBootstrapStep r S = S) := by rfl

/-- Logical characterization of `SimpleGraph.IsNeighborClosed`. -/
@[simp, grind =]
theorem isNeighborClosed_iff [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} :
    G.IsNeighborClosed r S ↔ G.neighborBootstrapStep r S = S := Iff.rfl

/-- A vertex subset `S` is `r`-neighbor closed iff every vertex outside `S` has strictly fewer
than `r` neighbors in `S`. -/
theorem isNeighborClosed_iff_forall [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {S : Finset V} :
    G.IsNeighborClosed r S ↔ ∀ v ∉ S, #{w ∈ S | G.Adj v w} < r := by
  rw [isNeighborClosed_iff]; constructor
  · intro hS v hv; by_contra! hge
    have hmem : v ∈ G.neighborBootstrapStep r S := mem_neighborBootstrapStep.mpr (.inr hge)
    exact hv (hS ▸ hmem)
  · refine fun h ↦ Finset.Subset.antisymm (fun v hv ↦ ?_) (subset_neighborBootstrapStep r S)
    rcases mem_neighborBootstrapStep.mp hv with hvS | hr
    · exact hvS
    · by_contra hv_not; exact absurd hr (not_le_of_gt (h v hv_not))

/-- The full vertex set `Finset.univ` is `r`-neighbor closed for every `r`. -/
theorem isNeighborClosed_univ [Fintype V] [DecidableEq V] (r : ℕ) :
    G.IsNeighborClosed r Finset.univ :=
  isNeighborClosed_iff.mpr (neighborBootstrapStep_univ r)

/-- For every positive threshold `r > 0`, the empty vertex set `∅` is `r`-neighbor closed. -/
theorem isNeighborClosed_empty_of_pos [Fintype V] [DecidableEq V] {r : ℕ} (hr : 0 < r) :
    G.IsNeighborClosed r ∅ := by
  classical rw [isNeighborClosed_iff_forall]; intro v _; simpa using hr

/-- Iterated `r`-neighbor bootstrap percolation started from an `r`-neighbor closed set stays
constant at `S`. -/
theorem neighborBootstrapSet_eq_of_isNeighborClosed [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} (hS : G.IsNeighborClosed r S) (t : ℕ) :
    G.neighborBootstrapSet r S t = S := by
  induction t with | zero => rfl | succ t ih =>
    rw [neighborBootstrapSet_succ, ih, isNeighborClosed_iff.mp hS]

/-- Graph isomorphisms preserve `r`-neighbor closed vertex sets. -/
theorem Iso.isNeighborClosed_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (φ : G ≃g H) {r : ℕ} {S : Finset V} :
    H.IsNeighborClosed r (S.map φ.toEquiv.toEmbedding) ↔ G.IsNeighborClosed r S := by
  rw [SimpleGraph.isNeighborClosed_iff, SimpleGraph.isNeighborClosed_iff,
    ← φ.map_neighborBootstrapStep, Finset.map_inj]

end NeighborClosed

section NeighborBootstrapTime

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The stabilization time of `r`-neighbor bootstrap percolation on `G` started from `S`: the
least step `t` at which `G.neighborBootstrapSet r S t` is `r`-neighbor closed. -/
noncomputable def neighborBootstrapTime (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : ℕ :=
  Nat.find (G.exists_neighborBootstrapStep_eq r S)

/-- Definitional expansion of `SimpleGraph.neighborBootstrapTime`. -/
theorem neighborBootstrapTime_def [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapTime r S = Nat.find (G.exists_neighborBootstrapStep_eq r S) := by rfl

/-- At time `G.neighborBootstrapTime r S`, `r`-neighbor bootstrap percolation reaches a closed
fixed point. -/
theorem neighborBootstrapStep_neighborBootstrapTime [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) :
    G.neighborBootstrapStep r (G.neighborBootstrapSet r S (G.neighborBootstrapTime r S)) =
      G.neighborBootstrapSet r S (G.neighborBootstrapTime r S) :=
  Nat.find_spec (G.exists_neighborBootstrapStep_eq r S)

/-- Stabilization at step `t` implies `G.neighborBootstrapTime r S ≤ t`. -/
theorem neighborBootstrapTime_le_of_step_eq [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} {t : ℕ}
    (ht : G.neighborBootstrapStep r (G.neighborBootstrapSet r S t) =
      G.neighborBootstrapSet r S t) : G.neighborBootstrapTime r S ≤ t :=
  Nat.find_min' (G.exists_neighborBootstrapStep_eq r S) ht

/-- At every time `t ≥ G.neighborBootstrapTime r S`, the infected vertex set equals the iterate
at `G.neighborBootstrapTime r S`. -/
theorem neighborBootstrapSet_eq_of_neighborBootstrapTime_le [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} {t : ℕ} (ht : G.neighborBootstrapTime r S ≤ t) :
    G.neighborBootstrapSet r S t = G.neighborBootstrapSet r S (G.neighborBootstrapTime r S) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, neighborBootstrapSet_succ, ih (Nat.le_add_right _ _),
      neighborBootstrapStep_neighborBootstrapTime]

/-- The stabilization time of `r`-neighbor bootstrap percolation is at most `Fintype.card V`. -/
theorem neighborBootstrapTime_le_card [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapTime r S ≤ Fintype.card V := by
  have hcard : ∀ t ≤ G.neighborBootstrapTime r S, t ≤ #(G.neighborBootstrapSet r S t) := by
    intro t ht; induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hne := Nat.find_min (G.exists_neighborBootstrapStep_eq r S) (Nat.lt_of_succ_le ht)
      have hsub : G.neighborBootstrapSet r S t ⊂ G.neighborBootstrapSet r S (t + 1) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_neighborBootstrapStep r _,
            by simpa [neighborBootstrapSet_succ] using Ne.symm hne⟩
      have := card_lt_card hsub; have := ih (Nat.le_of_succ_le ht); omega
  exact (hcard _ le_rfl).trans (card_le_univ _)

/-- The stabilization time vanishes iff the starting set `S` is `r`-neighbor closed. -/
theorem neighborBootstrapTime_eq_zero_iff [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} :
    G.neighborBootstrapTime r S = 0 ↔ G.IsNeighborClosed r S := by
  rw [isNeighborClosed_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.le_zero.mp (neighborBootstrapTime_le_of_step_eq h)⟩
  have hspec := neighborBootstrapStep_neighborBootstrapTime (G := G) r S
  rwa [h, neighborBootstrapSet_zero] at hspec

/-- Starting from `Finset.univ`, `r`-neighbor bootstrap percolation stabilizes in `0` steps. -/
@[simp]
theorem neighborBootstrapTime_univ [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborBootstrapTime r Finset.univ = 0 :=
  neighborBootstrapTime_eq_zero_iff.mpr (isNeighborClosed_univ r)

/-- At threshold `r = 0`, the stabilization time is `0` when `S = Finset.univ` and `1`
otherwise. -/
theorem neighborBootstrapTime_zero [Fintype V] [DecidableEq V] (S : Finset V) :
    G.neighborBootstrapTime 0 S = if S = Finset.univ then 0 else 1 := by
  classical split_ifs with hS
  · subst hS; exact neighborBootstrapTime_univ 0
  · refine le_antisymm
      (neighborBootstrapTime_le_of_step_eq (by simp [neighborBootstrapStep_zero])) ?_
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, neighborBootstrapTime_eq_zero_iff,
      isNeighborClosed_iff, neighborBootstrapStep_zero]
    exact Ne.symm hS

/-- Any `r`-neighbor closed set has stabilization time `0`. -/
theorem neighborBootstrapTime_eq_of_isNeighborClosed [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} (hS : G.IsNeighborClosed r S) :
    G.neighborBootstrapTime r S = 0 :=
  neighborBootstrapTime_eq_zero_iff.mpr hS

/-- Graph isomorphisms preserve `r`-neighbor bootstrap stabilization time. -/
theorem Iso.neighborBootstrapTime_eq [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) (S : Finset V) :
    H.neighborBootstrapTime r (S.map φ.toEquiv.toEmbedding) = G.neighborBootstrapTime r S := by
  refine le_antisymm ?_ ?_
  · refine neighborBootstrapTime_le_of_step_eq ?_
    rw [← φ.map_neighborBootstrapSet, ← φ.map_neighborBootstrapStep,
      neighborBootstrapStep_neighborBootstrapTime]
  · refine neighborBootstrapTime_le_of_step_eq ?_
    rw [← Finset.map_inj (f := φ.toEquiv.toEmbedding), φ.map_neighborBootstrapStep,
      φ.map_neighborBootstrapSet, neighborBootstrapStep_neighborBootstrapTime]

end NeighborBootstrapTime

section NeighborBootstrapClosure

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The `r`-neighbor bootstrap closure of `S` in `G`: the eventual fixed-point set
`G.neighborBootstrapSet r S (G.neighborBootstrapTime r S)`. -/
noncomputable def neighborBootstrapClosure (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : Finset V :=
  G.neighborBootstrapSet r S (G.neighborBootstrapTime r S)

/-- Definitional expansion of `SimpleGraph.neighborBootstrapClosure`. -/
theorem neighborBootstrapClosure_def [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapClosure r S =
      G.neighborBootstrapSet r S (G.neighborBootstrapTime r S) := by rfl

/-- Every vertex set `S` is contained in its `r`-neighbor bootstrap closure. -/
theorem subset_neighborBootstrapClosure [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    S ⊆ G.neighborBootstrapClosure r S := by
  rw [neighborBootstrapClosure_def]; exact subset_neighborBootstrapSet r S _

/-- Every `t`-step iterate of `S` is contained in `G.neighborBootstrapClosure r S`. -/
theorem neighborBootstrapSet_subset_neighborBootstrapClosure [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r S t ⊆ G.neighborBootstrapClosure r S := by
  rw [neighborBootstrapClosure_def]
  rcases le_total t (G.neighborBootstrapTime r S) with ht | ht
  · exact neighborBootstrapSet_mono_time r S ht
  · rw [neighborBootstrapSet_eq_of_neighborBootstrapTime_le ht]

/-- The `r`-neighbor bootstrap closure of `S` is `r`-neighbor closed. -/
theorem isNeighborClosed_neighborBootstrapClosure [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) :
    G.IsNeighborClosed r (G.neighborBootstrapClosure r S) := by
  rw [isNeighborClosed_iff, neighborBootstrapClosure_def]
  exact neighborBootstrapStep_neighborBootstrapTime r S

/-- Every `r`-neighbor closed superset of `S` contains `G.neighborBootstrapClosure r S`. -/
theorem neighborBootstrapClosure_subset_of_isNeighborClosed [Fintype V] [DecidableEq V]
    {r : ℕ} {S C : Finset V} (hSC : S ⊆ C) (hC : G.IsNeighborClosed r C) :
    G.neighborBootstrapClosure r S ⊆ C := by
  rw [neighborBootstrapClosure_def]
  exact (neighborBootstrapSet_mono_set r hSC _).trans
    (neighborBootstrapSet_eq_of_isNeighborClosed hC _).subset

/-- The `r`-neighbor bootstrap closure is monotone in the seed set `S`. -/
@[gcongr]
theorem neighborBootstrapClosure_mono [Fintype V] [DecidableEq V]
    (r : ℕ) {S T : Finset V} (hST : S ⊆ T) :
    G.neighborBootstrapClosure r S ⊆ G.neighborBootstrapClosure r T :=
  neighborBootstrapClosure_subset_of_isNeighborClosed
    (hST.trans (subset_neighborBootstrapClosure r T))
    (isNeighborClosed_neighborBootstrapClosure r T)

/-- Any `r`-neighbor closed set equals its own `r`-neighbor bootstrap closure. -/
theorem neighborBootstrapClosure_eq_of_isNeighborClosed [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} (hS : G.IsNeighborClosed r S) :
    G.neighborBootstrapClosure r S = S := by
  rw [neighborBootstrapClosure_def, neighborBootstrapTime_eq_of_isNeighborClosed hS,
    neighborBootstrapSet_zero]

/-- The `r`-neighbor bootstrap closure operator is idempotent. -/
@[simp]
theorem neighborBootstrapClosure_idem [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapClosure r (G.neighborBootstrapClosure r S) =
      G.neighborBootstrapClosure r S :=
  neighborBootstrapClosure_eq_of_isNeighborClosed (isNeighborClosed_neighborBootstrapClosure r S)

/-- The `r`-neighbor bootstrap closure of `Finset.univ` is `Finset.univ`. -/
@[simp]
theorem neighborBootstrapClosure_univ [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborBootstrapClosure r Finset.univ = Finset.univ :=
  neighborBootstrapClosure_eq_of_isNeighborClosed (isNeighborClosed_univ r)

/-- The `t`-step iterate at `G.neighborBootstrapTime r S` equals `G.neighborBootstrapClosure r S`.
-/
theorem neighborBootstrapSet_neighborBootstrapTime [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) :
    G.neighborBootstrapSet r S (G.neighborBootstrapTime r S) =
      G.neighborBootstrapClosure r S := by rfl

/-- The `t`-step iterate equals `G.neighborBootstrapClosure r S` iff
`G.neighborBootstrapTime r S ≤ t`. -/
theorem neighborBootstrapSet_eq_closure_iff [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} {t : ℕ} :
    G.neighborBootstrapSet r S t = G.neighborBootstrapClosure r S ↔
      G.neighborBootstrapTime r S ≤ t := by
  refine ⟨fun ht ↦ neighborBootstrapTime_le_of_step_eq ?_, fun ht ↦ ?_⟩
  · rw [ht, isNeighborClosed_iff.mp (isNeighborClosed_neighborBootstrapClosure r S)]
  · rw [neighborBootstrapSet_eq_of_neighborBootstrapTime_le ht, neighborBootstrapClosure_def]

/-- Characterization of `G.neighborBootstrapTime r S = t` as the first time the iterate reaches
`G.neighborBootstrapClosure r S`. -/
theorem neighborBootstrapTime_eq_iff [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} {t : ℕ} :
    G.neighborBootstrapTime r S = t ↔
      G.neighborBootstrapSet r S t = G.neighborBootstrapClosure r S ∧
        ∀ s < t, G.neighborBootstrapSet r S s ≠ G.neighborBootstrapClosure r S := by
  constructor
  · rintro rfl
    refine ⟨neighborBootstrapSet_neighborBootstrapTime r S, fun s hs hseq ↦ ?_⟩
    have := neighborBootstrapSet_eq_closure_iff.mp hseq; omega
  · rintro ⟨ht, hmin⟩
    refine le_antisymm (neighborBootstrapSet_eq_closure_iff.mp ht) ?_
    by_contra! hlt; exact hmin _ hlt (neighborBootstrapSet_neighborBootstrapTime r S)

/-- A vertex set `S` is `r`-neighbor percolating iff its `r`-neighbor bootstrap closure equals
`Finset.univ`. -/
theorem isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} :
    G.IsNeighborPercolating r S ↔ G.neighborBootstrapClosure r S = Finset.univ := by
  refine ⟨fun ⟨t, ht⟩ ↦ Finset.Subset.antisymm (subset_univ _) ?_,
    fun h ↦ ⟨G.neighborBootstrapTime r S, h⟩⟩
  rw [← ht]; exact neighborBootstrapSet_subset_neighborBootstrapClosure r S t

/-- At threshold `r = 0`, the `r`-neighbor bootstrap closure of every set is `Finset.univ`. -/
@[simp]
theorem neighborBootstrapClosure_zero [Fintype V] [DecidableEq V] (S : Finset V) :
    G.neighborBootstrapClosure 0 S = Finset.univ :=
  isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ.mp (isNeighborPercolating_zero S)

/-- An `r`-neighbor percolating set reaches `Finset.univ` at time
`G.neighborBootstrapTime r S`. -/
theorem neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} (hS : G.IsNeighborPercolating r S) :
    G.neighborBootstrapSet r S (G.neighborBootstrapTime r S) = Finset.univ :=
  (neighborBootstrapSet_neighborBootstrapTime r S).trans
    (isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ.mp hS)

/-- For an `r`-neighbor percolating set `S`, `G.neighborBootstrapTime r S ≤ t` iff `S` infects
all vertices within `t` steps. -/
theorem neighborBootstrapTime_le_iff_of_isNeighborPercolating
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V}
    (hS : G.IsNeighborPercolating r S) {t : ℕ} :
    G.neighborBootstrapTime r S ≤ t ↔ G.neighborBootstrapSet r S t = Finset.univ := by
  have hcl := isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ.mp hS
  rw [← neighborBootstrapSet_eq_closure_iff, hcl]

/-- For an `r`-neighbor percolating set `S`, `t < G.neighborBootstrapTime r S` iff `S` has not
yet infected all vertices at step `t`. -/
theorem lt_neighborBootstrapTime_iff_of_isNeighborPercolating
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V}
    (hS : G.IsNeighborPercolating r S) {t : ℕ} :
    t < G.neighborBootstrapTime r S ↔ G.neighborBootstrapSet r S t ≠ Finset.univ := by
  rw [← not_le, not_iff_not]; exact neighborBootstrapTime_le_iff_of_isNeighborPercolating hS

/-- For an `r`-neighbor percolating set `S`, `G.neighborBootstrapTime r S` equals the least
time `t` at which `G.neighborBootstrapSet r S t = Finset.univ`. -/
theorem neighborBootstrapTime_eq_of_isNeighborPercolating
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} (hS : G.IsNeighborPercolating r S) :
    G.neighborBootstrapTime r S =
      sInf { t : ℕ | G.neighborBootstrapSet r S t = Finset.univ } := by
  refine le_antisymm ?_ ?_
  · rw [neighborBootstrapTime_le_iff_of_isNeighborPercolating hS]
    have hne : { t : ℕ | G.neighborBootstrapSet r S t = Finset.univ }.Nonempty := by
      obtain ⟨t, ht⟩ := hS; exact ⟨t, ht⟩
    exact Nat.sInf_mem hne
  · exact Nat.sInf_le (neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hS)

/-- Characterization of `G.neighborBootstrapTime r S = t` for an `r`-neighbor percolating set
`S` as the first hitting time of `Finset.univ`. -/
theorem neighborBootstrapTime_eq_iff_of_isNeighborPercolating
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V}
    (hS : G.IsNeighborPercolating r S) {t : ℕ} :
    G.neighborBootstrapTime r S = t ↔
      G.neighborBootstrapSet r S t = Finset.univ ∧
        ∀ s < t, G.neighborBootstrapSet r S s ≠ Finset.univ := by
  rw [neighborBootstrapTime_eq_iff,
    isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ.mp hS]

/-- Graph isomorphisms commute with `r`-neighbor bootstrap closures. -/
theorem Iso.map_neighborBootstrapClosure [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) (S : Finset V) :
    (G.neighborBootstrapClosure r S).map φ.toEquiv.toEmbedding =
      H.neighborBootstrapClosure r (S.map φ.toEquiv.toEmbedding) := by
  rw [neighborBootstrapClosure_def, neighborBootstrapClosure_def,
    φ.neighborBootstrapTime_eq r S, φ.map_neighborBootstrapSet]

end NeighborBootstrapClosure

section EmbeddingClosed

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If the vertex image of a graph embedding `f : H ↪g G` is `r`-neighbor closed in `G`, then
one-step `r`-neighbor activation commutes with `f` on subsets of `W`. -/
theorem Embedding.map_neighborBootstrapStep_of_isNeighborClosed
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : H ↪g G) {r : ℕ} (hC : G.IsNeighborClosed r (Finset.univ.map f.toEmbedding))
    (S : Finset W) :
    G.neighborBootstrapStep r (S.map f.toEmbedding) =
      (H.neighborBootstrapStep r S).map f.toEmbedding := by
  classical
  ext v
  by_cases hv : v ∈ Finset.univ.map f.toEmbedding
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding] at hv
    obtain ⟨u, rfl⟩ := hv
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, mem_neighborBootstrapStep]
    refine or_congr_right ?_
    have hcard : #{w ∈ S | H.Adj u w} = #{x ∈ S.map f.toEmbedding | G.Adj (f u) x} := by
      refine Finset.card_bij (fun w _ ↦ f w) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ f.injective h) (fun x hx ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hw ⊢
        exact ⟨⟨w, hw.1, rfl⟩, f.map_adj_iff.mpr hw.2⟩
      · simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hx ⊢
        rcases hx with ⟨⟨w, hwS, rfl⟩, hadj⟩
        exact ⟨w, ⟨hwS, f.map_adj_iff.mp hadj⟩, rfl⟩
    rw [hcard]
  · have hnot_lhs : v ∉ G.neighborBootstrapStep r (S.map f.toEmbedding) := by
      intro hmem
      have hsub : G.neighborBootstrapStep r (S.map f.toEmbedding) ⊆
          G.neighborBootstrapStep r (Finset.univ.map f.toEmbedding) :=
        neighborBootstrapStep_mono_set r (Finset.map_subset_map.mpr (Finset.subset_univ S))
      have hmemC := hsub hmem
      rw [isNeighborClosed_iff.mp hC] at hmemC
      exact hv hmemC
    have hnot_rhs : v ∉ (H.neighborBootstrapStep r S).map f.toEmbedding := fun hmem ↦
      hv (Finset.map_subset_map.mpr (Finset.subset_univ _) hmem)
    simp [hnot_lhs, hnot_rhs]

/-- If the vertex image of a graph embedding `f : H ↪g G` is `r`-neighbor closed in `G`, then
every `t`-step `r`-neighbor bootstrap iterate commutes with `f`. -/
theorem Embedding.map_neighborBootstrapSet_of_isNeighborClosed
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : H ↪g G) {r : ℕ} (hC : G.IsNeighborClosed r (Finset.univ.map f.toEmbedding))
    (S : Finset W) (t : ℕ) :
    G.neighborBootstrapSet r (S.map f.toEmbedding) t =
      (H.neighborBootstrapSet r S t).map f.toEmbedding := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_succ, ih,
      Embedding.map_neighborBootstrapStep_of_isNeighborClosed f hC]

/-- If the vertex image of a graph embedding `f : H ↪g G` is `r`-neighbor closed in `G`, then
`r`-neighbor bootstrap stabilization time is preserved by mapping `S` along `f`. -/
theorem Embedding.neighborBootstrapTime_map_of_isNeighborClosed
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : H ↪g G) {r : ℕ} (hC : G.IsNeighborClosed r (Finset.univ.map f.toEmbedding))
    (S : Finset W) :
    G.neighborBootstrapTime r (S.map f.toEmbedding) = H.neighborBootstrapTime r S := by
  refine le_antisymm ?_ ?_
  · refine neighborBootstrapTime_le_of_step_eq ?_
    rw [Embedding.map_neighborBootstrapSet_of_isNeighborClosed f hC,
      Embedding.map_neighborBootstrapStep_of_isNeighborClosed f hC,
      neighborBootstrapStep_neighborBootstrapTime]
  · refine neighborBootstrapTime_le_of_step_eq ?_
    rw [← Finset.map_inj (f := f.toEmbedding),
      ← Embedding.map_neighborBootstrapStep_of_isNeighborClosed f hC,
      ← Embedding.map_neighborBootstrapSet_of_isNeighborClosed f hC,
      neighborBootstrapStep_neighborBootstrapTime]

/-- If the vertex image of a graph embedding `f : H ↪g G` is `r`-neighbor closed in `G`, then
the `r`-neighbor bootstrap closure commutes with `f`. -/
theorem Embedding.map_neighborBootstrapClosure_of_isNeighborClosed
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : H ↪g G) {r : ℕ} (hC : G.IsNeighborClosed r (Finset.univ.map f.toEmbedding))
    (S : Finset W) :
    G.neighborBootstrapClosure r (S.map f.toEmbedding) =
      (H.neighborBootstrapClosure r S).map f.toEmbedding := by
  rw [neighborBootstrapClosure_def, neighborBootstrapClosure_def,
    Embedding.neighborBootstrapTime_map_of_isNeighborClosed f hC,
    Embedding.map_neighborBootstrapSet_of_isNeighborClosed f hC]

end EmbeddingClosed

section MaxNeighborPercolationTime

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The maximum `r`-neighbor percolation time over all `r`-neighbor percolating subsets of `G`. -/
noncomputable def maxNeighborPercolationTime (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ S : Finset V, G.IsNeighborPercolating r S ∧ G.neighborBootstrapTime r S = n }

/-- Definitional expansion of `SimpleGraph.maxNeighborPercolationTime`. -/
theorem maxNeighborPercolationTime_def [Fintype V] [DecidableEq V] (r : ℕ) :
    G.maxNeighborPercolationTime r = sSup { n : ℕ |
      ∃ S : Finset V, G.IsNeighborPercolating r S ∧ G.neighborBootstrapTime r S = n } := by rfl

private lemma nonempty_neighborPercolationTimeSet (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) :
    { n : ℕ | ∃ S : Finset V, G.IsNeighborPercolating r S ∧
      G.neighborBootstrapTime r S = n }.Nonempty :=
  ⟨0, Finset.univ, isNeighborPercolating_univ r, neighborBootstrapTime_univ r⟩

private lemma bddAbove_neighborPercolationTimeSet (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) :
    BddAbove { n : ℕ | ∃ S : Finset V, G.IsNeighborPercolating r S ∧
      G.neighborBootstrapTime r S = n } :=
  ⟨Fintype.card V, by rintro _ ⟨S, _, rfl⟩; exact neighborBootstrapTime_le_card r S⟩

/-- Every `r`-neighbor percolating subset has stabilization time at most
`G.maxNeighborPercolationTime r`. -/
theorem neighborBootstrapTime_le_maxNeighborPercolationTime [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} (hS : G.IsNeighborPercolating r S) :
    G.neighborBootstrapTime r S ≤ G.maxNeighborPercolationTime r :=
  le_csSup (bddAbove_neighborPercolationTimeSet G r) ⟨S, hS, rfl⟩

/-- There exists an `r`-neighbor percolating subset attaining `G.maxNeighborPercolationTime r`. -/
theorem exists_isNeighborPercolating_neighborBootstrapTime_eq [Fintype V] [DecidableEq V]
    (r : ℕ) :
    ∃ S : Finset V, G.IsNeighborPercolating r S ∧
      G.neighborBootstrapTime r S = G.maxNeighborPercolationTime r :=
  Nat.sSup_mem (nonempty_neighborPercolationTimeSet G r)
    (bddAbove_neighborPercolationTimeSet G r)

/-- Upper-bound characterization of `SimpleGraph.maxNeighborPercolationTime`. -/
theorem maxNeighborPercolationTime_le_iff [Fintype V] [DecidableEq V] {r k : ℕ} :
    G.maxNeighborPercolationTime r ≤ k ↔
      ∀ S : Finset V, G.IsNeighborPercolating r S → G.neighborBootstrapTime r S ≤ k :=
  ⟨fun h _ hS ↦ (neighborBootstrapTime_le_maxNeighborPercolationTime hS).trans h,
   fun h ↦ csSup_le (nonempty_neighborPercolationTimeSet G r) (by
     rintro _ ⟨S, hS, rfl⟩; exact h S hS)⟩

/-- Lower-bound characterization of `SimpleGraph.maxNeighborPercolationTime`. -/
theorem le_maxNeighborPercolationTime_iff [Fintype V] [DecidableEq V] {r k : ℕ} :
    k ≤ G.maxNeighborPercolationTime r ↔
      ∃ S : Finset V, G.IsNeighborPercolating r S ∧ k ≤ G.neighborBootstrapTime r S :=
  ⟨fun h ↦ let ⟨S, hS, hT⟩ := exists_isNeighborPercolating_neighborBootstrapTime_eq (G := G) r
    ⟨S, hS, hT ▸ h⟩,
   fun ⟨_, hS, hk⟩ ↦ hk.trans (neighborBootstrapTime_le_maxNeighborPercolationTime hS)⟩

/-- The maximum `r`-neighbor percolation time is at most `Fintype.card V`. -/
theorem maxNeighborPercolationTime_le_card [Fintype V] [DecidableEq V] (r : ℕ) :
    G.maxNeighborPercolationTime r ≤ Fintype.card V :=
  maxNeighborPercolationTime_le_iff.mpr fun S _ ↦ neighborBootstrapTime_le_card r S

/-- Isomorphic finite simple graphs have equal maximum `r`-neighbor percolation times. -/
theorem Iso.maxNeighborPercolationTime_eq [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) :
    G.maxNeighborPercolationTime r = H.maxNeighborPercolationTime r := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hT⟩ := exists_isNeighborPercolating_neighborBootstrapTime_eq (G := G) r
    rw [← hT, ← φ.neighborBootstrapTime_eq r S]
    exact neighborBootstrapTime_le_maxNeighborPercolationTime (φ.isNeighborPercolating_iff.mpr hS)
  · obtain ⟨T, hT, htime⟩ := exists_isNeighborPercolating_neighborBootstrapTime_eq (G := H) r
    rw [← htime, ← φ.symm.neighborBootstrapTime_eq r T]
    exact neighborBootstrapTime_le_maxNeighborPercolationTime
      (φ.symm.isNeighborPercolating_iff.mpr hT)

/-- On the edgeless graph `⊥`, the maximum `r`-neighbor percolation time vanishes for all
`r ≥ 1`. -/
theorem maxNeighborPercolationTime_bot [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) :
    (⊥ : SimpleGraph V).maxNeighborPercolationTime r = 0 := by
  classical rw [← Nat.le_zero, maxNeighborPercolationTime_le_iff]
  intro S _; refine Nat.le_of_eq (neighborBootstrapTime_eq_of_isNeighborClosed ?_)
  rw [isNeighborClosed_iff_forall]; intro v _; simpa using Nat.pos_of_ne_zero (by omega)

/-- On an empty vertex type, the maximum `r`-neighbor percolation time is `0`. -/
@[simp]
theorem maxNeighborPercolationTime_of_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V] (r : ℕ) :
    G.maxNeighborPercolationTime r = 0 :=
  Nat.le_zero.mp (by simpa using maxNeighborPercolationTime_le_card (G := G) r)

/-- At threshold `r = 0` on a nonempty finite graph, the maximum percolation time is `1`. -/
@[simp]
theorem maxNeighborPercolationTime_zero [Fintype V] [DecidableEq V] [Nonempty V] :
    G.maxNeighborPercolationTime 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxNeighborPercolationTime_le_iff]
    intro S _; rw [neighborBootstrapTime_zero]; split_ifs <;> omega
  · rw [le_maxNeighborPercolationTime_iff]
    refine ⟨∅, isNeighborPercolating_zero ∅, ?_⟩
    have hne : (∅ : Finset V) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    simp [neighborBootstrapTime_zero, hne]

end MaxNeighborPercolationTime

section Witnesses

private lemma completeGraph_fin_three_step_pair :
    (completeGraph (Fin 3)).neighborBootstrapStep 2 ({0, 1} : Finset (Fin 3)) = Finset.univ := by
  ext v; simp only [mem_neighborBootstrapStep, Finset.mem_univ, iff_true]; fin_cases v <;> decide

/-- In `K_3` at threshold `r = 2`, the singleton `{0}` is `2`-neighbor closed. -/
theorem isNeighborClosed_completeGraph_fin_three_singleton :
    (completeGraph (Fin 3)).IsNeighborClosed 2 ({0} : Finset (Fin 3)) := by
  rw [isNeighborClosed_iff_forall]; intro v hv; fin_cases v
  · exact absurd (by decide) hv
  · decide
  · decide

/-- In `K_3` at threshold `r = 2`, the pair `{0, 1}` is not `2`-neighbor closed. -/
theorem not_isNeighborClosed_completeGraph_fin_three_pair :
    ¬ (completeGraph (Fin 3)).IsNeighborClosed 2 ({0, 1} : Finset (Fin 3)) := by
  intro h
  have hmem : (2 : Fin 3) ∈
      (completeGraph (Fin 3)).neighborBootstrapStep 2 ({0, 1} : Finset (Fin 3)) := by
    rw [completeGraph_fin_three_step_pair]; exact Finset.mem_univ 2
  rw [isNeighborClosed_iff.mp h] at hmem; exact absurd hmem (by decide)

/-- `[Nontrivial]` separation witness on `Fin 3` for `SimpleGraph.IsNeighborClosed` at threshold
`r = 2`: `{0}` is a proper nonempty `2`-neighbor closed set, whereas `{0, 1}` is not closed. -/
theorem exists_nontrivial_isNeighborClosed_and_not :
    Nontrivial (Fin 3) ∧
      (∃ S : Finset (Fin 3), S.Nonempty ∧ S ≠ Finset.univ ∧
        (completeGraph (Fin 3)).IsNeighborClosed 2 S) ∧
      (∃ T : Finset (Fin 3), ¬ (completeGraph (Fin 3)).IsNeighborClosed 2 T) :=
  ⟨inferInstance,
   ⟨{0}, ⟨0, by decide⟩, by decide, isNeighborClosed_completeGraph_fin_three_singleton⟩,
   ⟨{0, 1}, not_isNeighborClosed_completeGraph_fin_three_pair⟩⟩

/-- On the complete graph `K_3`, the maximum `2`-neighbor percolation time is `1`. -/
theorem maxNeighborPercolationTime_completeGraph_fin_three :
    (completeGraph (Fin 3)).maxNeighborPercolationTime 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxNeighborPercolationTime_le_iff]
    intro S hS; have hcard_le : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    by_cases hle1 : S.card ≤ 1
    · have hclosed : (completeGraph (Fin 3)).IsNeighborClosed 2 S := by
        rw [isNeighborClosed_iff_forall]; intro v _
        have hsub := card_filter_le S (fun w ↦ (completeGraph (Fin 3)).Adj v w); omega
      obtain ⟨t, ht⟩ := hS; rw [neighborBootstrapSet_eq_of_isNeighborClosed hclosed] at ht
      have h3 : S.card = 3 := by rw [ht]; decide
      omega
    · by_cases hcard3 : S.card = 3
      · have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard3)
        subst huniv; simp
      · have hcard2 : S.card = 2 := by omega
        have hstep : (completeGraph (Fin 3)).neighborBootstrapStep 2 S = Finset.univ := by
          refine Finset.Subset.antisymm (Finset.subset_univ _) fun v _ ↦ ?_
          by_cases hv : v ∈ S
          · exact subset_neighborBootstrapStep 2 S hv
          · refine mem_neighborBootstrapStep.mpr (Or.inr ?_)
            have hfilt : S.filter (fun w ↦ (completeGraph (Fin 3)).Adj v w) = S := by
              ext w; simp only [Finset.mem_filter, completeGraph_eq_top, top_adj,
                and_iff_left_iff_imp]; rintro hw rfl; exact hv hw
            rw [hfilt, hcard2]
        refine neighborBootstrapTime_le_of_step_eq ?_
        rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero, hstep,
          neighborBootstrapStep_univ]
  · rw [le_maxNeighborPercolationTime_iff]
    refine ⟨{0, 1}, ⟨1, completeGraph_fin_three_step_pair⟩, ?_⟩
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, neighborBootstrapTime_eq_zero_iff]
    exact not_isNeighborClosed_completeGraph_fin_three_pair

end Witnesses

end SimpleGraph
