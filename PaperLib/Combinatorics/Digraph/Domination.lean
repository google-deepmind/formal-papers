module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import PaperLib.Combinatorics.Digraph.MajorityTournament.Domination

/-!
# Digraph Neighborhoods, Domination, Acyclic Coloring, and the Domination–Cluster Theorem

This module develops set and arc neighborhoods, digraph independence number, extended dominating
and absorbing sets and numbers, acyclic coloring bounds and strongly connected component
reductions, `(k, l)`-clusters, and the domination–cluster theorem for oriented graphs and
tournaments, building on `PaperLib.Combinatorics.Digraph.Kernel` (`closedOutNeighborhood`) and
`PaperLib.Combinatorics.Digraph.MajorityTournament.Domination` (`PaperLib.Digraph.IsDominatingSet`,
`PaperLib.Digraph.dominationNumber`):

1. **Set neighborhoods, non-neighbors, and arc neighborhoods**:
   `Digraph.setOutNeighborSet`, `Digraph.setInNeighborSet`, `Digraph.setClosedOutNeighborSet`,
   `Digraph.setClosedInNeighborSet`, `Digraph.nonNeighborSet`, `Digraph.setNonNeighborSet`, and
   `Digraph.arcNeighborSet`, together with membership, converse, monotonicity, and
   induced-subdigraph APIs (reusing `Digraph.closedOutNeighborhood` and
   `Digraph.closedInNeighborhood`).
2. **Independence number, extended and out-domination, absorption, and sharp union bounds**:
   `Digraph.indepNum`, `Digraph.IsAbsorbingSet`, `Digraph.edominationNumber`,
   `Digraph.outDominationNumber`, `Digraph.eabsorbingNumber`, and `Digraph.absorbingNumber`,
   agreement of `outDominationNumber` with `dominationNumber` on `[Fintype V]`
   (`Digraph.outDominationNumber_eq_dominationNumber`), converse duality, isomorphism invariance,
   non-neighbor independence-number drop, and sharp induced domination union bounds.
3. **Acyclic coloring monotonicity, union/product bounds, and SCC reduction**:
   spanning-subdigraph monotonicity, binary and finite indexed union bounds, fiber-product
   colorability, and the exact strongly connected component characterization of digraph chromatic
   number (`Digraph.acyclicColorable_iff_forall_scc`, `Digraph.echromaticNumber_eq_iSup_scc`,
   `Digraph.exists_subset_isStronglyConnected_chromaticNumber_eq`).
4. **`(k, l)`-clusters and the domination–cluster theorem**:
   `Digraph.IsCluster`, explicit computable bounds `Digraph.domClusterK` and `Digraph.domClusterL`,
   the Harutyunyan–Le–Thomassé–Wu / Klingelhoefer–Newman theorem
   `Digraph.exists_isCluster_of_outDominationNumber_ge` (and `[Fintype V]` bridge
   `Digraph.exists_isCluster_of_dominationNumber_ge`), its two-sided dominating–absorbing corollary
   `Digraph.exists_dom_absorb_or_isCluster`, exact-size tournament specialization
   `Digraph.IsTournament.exists_subset_ncard_eq_of_outDominationNumber_ge` (and
   `Digraph.IsTournament.exists_subset_ncard_eq_of_dominationNumber_ge`), and `[Nontrivial]`
   witnesses on `Fin 3`.

## Main declarations

- `Digraph.setOutNeighborSet`, `Digraph.setInNeighborSet`, `Digraph.setClosedOutNeighborSet`,
  `Digraph.setClosedInNeighborSet`, `Digraph.nonNeighborSet`, `Digraph.setNonNeighborSet`,
  `Digraph.arcNeighborSet`
- `Digraph.indepNum`, `Digraph.IsAbsorbingSet`, `Digraph.edominationNumber`,
  `Digraph.outDominationNumber`, `Digraph.outDominationNumber_eq_dominationNumber`,
  `Digraph.eabsorbingNumber`, `Digraph.absorbingNumber`,
  `Digraph.outDominationNumber_induce_setClosedOutNeighborSet_le`,
  `Digraph.outDominationNumber_induce_union_le`
- `Digraph.echromaticNumber_mono`, `Digraph.chromaticNumber_mono`,
  `Digraph.chromaticNumber_induce_union_le`, `Digraph.chromaticNumber_induce_biUnion_le`,
  `Digraph.AcyclicColorable.of_biUnion_eq_univ`, `Digraph.acyclicColorable_iff_forall_scc`,
  `Digraph.echromaticNumber_eq_iSup_scc`,
  `Digraph.exists_subset_isStronglyConnected_chromaticNumber_eq`
- `Digraph.IsCluster`, `Digraph.domClusterK`, `Digraph.domClusterL`,
  `Digraph.exists_isCluster_of_outDominationNumber_ge`,
  `Digraph.exists_isCluster_of_dominationNumber_ge`, `Digraph.exists_dom_absorb_or_isCluster`,
  `Digraph.IsTournament.exists_subset_ncard_eq_of_outDominationNumber_ge`,
  `Digraph.IsTournament.exists_subset_ncard_eq_of_dominationNumber_ge`,
  `Digraph.IsTournament.exists_dom_absorb_or_isCluster`

## References

* Felix Klingelhoefer, Alantha Newman, *Bounding the chromatic number of dense digraphs by arc
  neighborhoods*, arXiv:2307.04446 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Set Neighborhoods, Non-Neighbors, and Arc Neighborhoods -/

section Neighborhoods
variable {V : Type*}

/-- The closed in-neighborhood of `v` in `D.reverse` equals `D.closedOutNeighborhood v`. -/
@[simp] theorem closedInNeighborhood_reverse (D : Digraph V) (v : V) :
    D.reverse.closedInNeighborhood v = D.closedOutNeighborhood v := rfl

/-- The open out-neighborhood `⋃ v ∈ S, D.outNeighborSet v` of a vertex subset `S`. -/
def setOutNeighborSet (D : Digraph V) (S : Set V) : Set V := ⋃ v ∈ S, D.outNeighborSet v
lemma setOutNeighborSet_def (D : Digraph V) (S : Set V) :
    D.setOutNeighborSet S = ⋃ v ∈ S, D.outNeighborSet v := rfl
@[simp, grind =] theorem mem_setOutNeighborSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.setOutNeighborSet S ↔ ∃ v ∈ S, D.Adj v w := by
  simp [setOutNeighborSet]

/-- The open in-neighborhood `⋃ v ∈ S, D.inNeighborSet v` of a vertex subset `S`. -/
def setInNeighborSet (D : Digraph V) (S : Set V) : Set V := ⋃ v ∈ S, D.inNeighborSet v
lemma setInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.setInNeighborSet S = ⋃ v ∈ S, D.inNeighborSet v := rfl
@[simp, grind =] theorem mem_setInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.setInNeighborSet S ↔ ∃ v ∈ S, D.Adj u v := by
  simp [setInNeighborSet]
@[simp] theorem setOutNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.setOutNeighborSet S = D.setInNeighborSet S := rfl
@[simp] theorem setInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.setInNeighborSet S = D.setOutNeighborSet S := rfl

/-- The closed out-neighborhood `S ∪ D.setOutNeighborSet S` of a vertex subset `S`. -/
def setClosedOutNeighborSet (D : Digraph V) (S : Set V) : Set V := S ∪ D.setOutNeighborSet S
lemma setClosedOutNeighborSet_def (D : Digraph V) (S : Set V) :
    D.setClosedOutNeighborSet S = S ∪ D.setOutNeighborSet S := rfl
@[simp, grind =] theorem mem_setClosedOutNeighborSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.setClosedOutNeighborSet S ↔ w ∈ S ∨ ∃ v ∈ S, D.Adj v w := by
  simp [setClosedOutNeighborSet]
theorem subset_setClosedOutNeighborSet (D : Digraph V) (S : Set V) :
    S ⊆ D.setClosedOutNeighborSet S := Set.subset_union_left

/-- The closed in-neighborhood `S ∪ D.setInNeighborSet S` of a vertex subset `S`. -/
def setClosedInNeighborSet (D : Digraph V) (S : Set V) : Set V := S ∪ D.setInNeighborSet S
lemma setClosedInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.setClosedInNeighborSet S = S ∪ D.setInNeighborSet S := rfl
@[simp, grind =] theorem mem_setClosedInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.setClosedInNeighborSet S ↔ u ∈ S ∨ ∃ v ∈ S, D.Adj u v := by
  simp [setClosedInNeighborSet]
theorem subset_setClosedInNeighborSet (D : Digraph V) (S : Set V) :
    S ⊆ D.setClosedInNeighborSet S := Set.subset_union_left
@[simp] theorem setClosedOutNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.setClosedOutNeighborSet S = D.setClosedInNeighborSet S := rfl
@[simp] theorem setClosedInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.setClosedInNeighborSet S = D.setClosedOutNeighborSet S := rfl

/-- The non-neighborhood `{w | w ≠ v ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v}` of a vertex `v`. -/
def nonNeighborSet (D : Digraph V) (v : V) : Set V := {w | w ≠ v ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v}
lemma nonNeighborSet_def (D : Digraph V) (v : V) :
    D.nonNeighborSet v = {w | w ≠ v ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v} := rfl
@[simp, grind =] theorem mem_nonNeighborSet_iff {D : Digraph V} {v w : V} :
    w ∈ D.nonNeighborSet v ↔ w ≠ v ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v := .rfl
@[simp] theorem nonNeighborSet_reverse (D : Digraph V) (v : V) :
    D.reverse.nonNeighborSet v = D.nonNeighborSet v := by
  ext w; simp [and_comm]
theorem notMem_nonNeighborSet_self (D : Digraph V) (v : V) : v ∉ D.nonNeighborSet v :=
  fun h ↦ h.1 rfl
/-- Every vertex of a tournament has empty non-neighborhood. -/
theorem IsTournament.nonNeighborSet_eq_empty {D : Digraph V} (hD : D.IsTournament) (v : V) :
    D.nonNeighborSet v = ∅ := by
  ext w; simp only [mem_nonNeighborSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hne hvw hwv ↦ (hD.adj_or_adj hne.symm).elim hvw hwv

/-- The union `⋃ v ∈ S, D.nonNeighborSet v` of non-neighborhoods of vertices in `S`. -/
def setNonNeighborSet (D : Digraph V) (S : Set V) : Set V := ⋃ v ∈ S, D.nonNeighborSet v
lemma setNonNeighborSet_def (D : Digraph V) (S : Set V) :
    D.setNonNeighborSet S = ⋃ v ∈ S, D.nonNeighborSet v := rfl
@[simp, grind =] theorem mem_setNonNeighborSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.setNonNeighborSet S ↔ ∃ v ∈ S, w ≠ v ∧ ¬ D.Adj v w ∧ ¬ D.Adj w v := by
  simp only [setNonNeighborSet, Set.mem_iUnion, mem_nonNeighborSet_iff, exists_prop]
@[simp] theorem setNonNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.setNonNeighborSet S = D.setNonNeighborSet S := by
  ext w; simp only [setNonNeighborSet, Set.mem_iUnion, nonNeighborSet_reverse]

/-- The arc-neighborhood `D.outNeighborSet v ∩ D.inNeighborSet u` of an ordered pair `(u, v)`,
consisting of vertices `w` completing a directed 3-cycle `u → v → w → u` when `D.Adj u v`. -/
def arcNeighborSet (D : Digraph V) (u v : V) : Set V := D.outNeighborSet v ∩ D.inNeighborSet u
lemma arcNeighborSet_def (D : Digraph V) (u v : V) :
    D.arcNeighborSet u v = D.outNeighborSet v ∩ D.inNeighborSet u := rfl
@[simp, grind =] theorem mem_arcNeighborSet_iff {D : Digraph V} {u v w : V} :
    w ∈ D.arcNeighborSet u v ↔ D.Adj v w ∧ D.Adj w u := .rfl
@[simp] theorem arcNeighborSet_reverse (D : Digraph V) (u v : V) :
    D.reverse.arcNeighborSet v u = D.arcNeighborSet u v := by
  ext w; simp [and_comm]
@[gcongr, mono] theorem arcNeighborSet_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (u v : V) :
    D₁.arcNeighborSet u v ⊆ D₂.arcNeighborSet u v := fun _ hw ↦ ⟨h hw.1, h hw.2⟩
/-- The arc-neighborhood in an induced subdigraph `D.induce S` is the preimage of the ambient
arc-neighborhood. -/
theorem arcNeighborSet_induce (D : Digraph V) (S : Set V) (u v : S) :
    (D.induce S).arcNeighborSet u v = Subtype.val ⁻¹' D.arcNeighborSet u.val v.val := by
  ext w; simp [induce_adj]

end Neighborhoods

/-! ### 2. Independence Number, Dominating and Absorbing Sets, and Domination Union Bounds -/

section IndependenceNumber
variable {V : Type*}

/-- The independence number of a digraph `D`, defined as `D.toSimpleGraphInclusive.indepNum`. -/
noncomputable def indepNum (D : Digraph V) : ℕ := D.toSimpleGraphInclusive.indepNum
lemma indepNum_def (D : Digraph V) : D.indepNum = D.toSimpleGraphInclusive.indepNum := rfl
@[simp] theorem indepNum_reverse (D : Digraph V) : D.reverse.indepNum = D.indepNum := by
  rw [indepNum_def, indepNum_def, toSimpleGraphInclusive_reverse]

/-- Induced subdigraph monotonicity of `Digraph.indepNum` on finite vertex types. -/
theorem indepNum_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).indepNum ≤ D.indepNum := by
  obtain ⟨s, hs⟩ := (D.induce S).toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  let t : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht : D.toSimpleGraphInclusive.IsIndepSet (t : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact hs.isIndepSet hx hy (fun h ↦ huv (congrArg Subtype.val h))
      ⟨fun h ↦ huv (congrArg Subtype.val h), hadj.2.imp induce_adj.mpr induce_adj.mpr⟩
  calc
    (D.induce S).indepNum = s.card := hs.card_eq.symm
    _ = t.card := (Finset.card_map _).symm
    _ ≤ D.indepNum := ht.card_le_indepNum

/-- `Digraph.indepNum` is antitone with respect to spanning subdigraph inclusion on finite types. -/
theorem indepNum_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₂.indepNum ≤ D₁.indepNum := by
  obtain ⟨s, hs⟩ := D₂.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  have hs₁ : D₁.toSimpleGraphInclusive.IsIndepSet (s : Set V) :=
    fun _ hu _ hv huv hadj ↦ hs.isIndepSet hu hv huv (Digraph.toSimpleGraphInclusive_mono h hadj)
  rw [indepNum_def, indepNum_def, ← hs.card_eq]; exact hs₁.card_le_indepNum

/-- A finite digraph with independence number `0` has an empty vertex type. -/
theorem isEmpty_of_indepNum_eq_zero [Finite V] {D : Digraph V} (h : D.indepNum = 0) :
    IsEmpty V := by
  refine ⟨fun v ↦ ?_⟩
  have h1 : ({v} : Finset V).card ≤ D.indepNum :=
    (show D.toSimpleGraphInclusive.IsIndepSet (({v} : Finset V) : Set V) by
      simp [SimpleGraph.IsIndepSet]).card_le_indepNum
  simp [h] at h1

/-- Every tournament on an arbitrary vertex type has independence number at most `1`. -/
theorem IsTournament.indepNum_le_one {D : Digraph V} (hD : D.IsTournament) :
    D.indepNum ≤ 1 := by
  obtain ⟨s, hs⟩ := D.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  rw [indepNum_def, ← hs.card_eq]
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra hne
  exact hs.isIndepSet hu hv hne ⟨hne, hD.adj_or_adj hne⟩

/-- A finite oriented digraph with independence number at most `1` is a tournament. -/
theorem isTournament_of_isOriented_of_indepNum_le_one [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (hα : D.indepNum ≤ 1) : D.IsTournament := by
  classical
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨hD.isLoopless, fun u v hne ↦ ⟨hD.not_adj_symm, fun hnvu ↦ ?_⟩⟩
  by_contra hnuv
  have hind : D.toSimpleGraphInclusive.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hadj.2.elim hnuv hnvu
    · exact hadj.2.elim hnvu hnuv
    · exact hxy rfl
  have hle : ({u, v} : Finset V).card ≤ D.indepNum := hind.card_le_indepNum
  rw [Finset.card_pair hne] at hle; omega

/-- Passing to the non-neighborhood of a vertex `v` in a finite digraph decreases the independence
number by at least `1` (additive form). -/
theorem indepNum_induce_nonNeighborSet_add_one_le [Finite V] (D : Digraph V) (v : V) :
    (D.induce (D.nonNeighborSet v)).indepNum + 1 ≤ D.indepNum := by
  classical
  obtain ⟨s, hs⟩ :=
    (D.induce (D.nonNeighborSet v)).toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  let t : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ t := by
    intro hv; obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hv; exact x.property.1 hx
  have hind : D.toSimpleGraphInclusive.IsIndepSet ((insert v t : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hb; exact hadj.2.elim y.property.2.1 y.property.2.2
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha; exact hadj.2.elim x.property.2.2 x.property.2.1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact hs.isIndepSet hx hy (fun h ↦ hab (congrArg Subtype.val h))
        ⟨fun h ↦ hab (congrArg Subtype.val h), hadj.2.imp induce_adj.mpr induce_adj.mpr⟩
  have hle : (insert v t).card ≤ D.indepNum := hind.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hs.card_eq] at hle
  exact hle

/-- Passing to the non-neighborhood of a vertex `v` in a finite digraph yields independence number
at most `D.indepNum - 1`. -/
theorem indepNum_induce_nonNeighborSet_le_sub_one [Finite V] (D : Digraph V) (v : V) :
    (D.induce (D.nonNeighborSet v)).indepNum ≤ D.indepNum - 1 := by
  have := indepNum_induce_nonNeighborSet_add_one_le D v; omega

end IndependenceNumber

section DominationAndAbsorption
variable {V W : Type*}

/-- A vertex subset `S` dominates `D` if and only if its closed out-neighborhood covers `Set.univ`.
-/
theorem isDominatingSet_iff_setClosedOutNeighborSet_eq_univ {D : Digraph V} {S : Set V} :
    PaperLib.Digraph.IsDominatingSet D S ↔ D.setClosedOutNeighborSet S = Set.univ := by
  rw [PaperLib.Digraph.isDominatingSet_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ (mem_setClosedOutNeighborSet_iff.mp (h v)).resolve_left hv⟩
  by_cases hv : v ∈ S
  exacts [mem_setClosedOutNeighborSet_iff.mpr (.inl hv),
    mem_setClosedOutNeighborSet_iff.mpr (.inr (h v hv))]

/-- Every dominating set of a digraph on a nonempty vertex type is nonempty. -/
theorem IsDominatingSet.nonempty_of_nonempty [Nonempty V] {D : Digraph V} {S : Set V}
    (hS : PaperLib.Digraph.IsDominatingSet D S) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact ((PaperLib.Digraph.isDominatingSet_empty_iff D).mp (h ▸ hS)).false (Classical.arbitrary V)

/-- A subset `S : Set V` is an absorbing set of `D` if every vertex outside `S` has an out-neighbor
in `S`. -/
def IsAbsorbingSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ v : V, v ∉ S → ∃ u ∈ S, D.Adj v u
lemma isAbsorbingSet_def (D : Digraph V) (S : Set V) :
    D.IsAbsorbingSet S = ∀ v : V, v ∉ S → ∃ u ∈ S, D.Adj v u := rfl
@[grind =] theorem isAbsorbingSet_iff {D : Digraph V} {S : Set V} :
    D.IsAbsorbingSet S ↔ ∀ v : V, v ∉ S → ∃ u ∈ S, D.Adj v u := .rfl
theorem isAbsorbingSet_iff_isDominatingSet_reverse {D : Digraph V} {S : Set V} :
    D.IsAbsorbingSet S ↔ PaperLib.Digraph.IsDominatingSet D.reverse S := .rfl
theorem isDominatingSet_reverse_iff_isAbsorbingSet {D : Digraph V} {S : Set V} :
    PaperLib.Digraph.IsDominatingSet D.reverse S ↔ D.IsAbsorbingSet S := .rfl
theorem isAbsorbingSet_iff_setClosedInNeighborSet_eq_univ {D : Digraph V} {S : Set V} :
    D.IsAbsorbingSet S ↔ D.setClosedInNeighborSet S = Set.univ :=
  isDominatingSet_iff_setClosedOutNeighborSet_eq_univ (D := D.reverse)
@[simp] theorem isAbsorbingSet_univ (D : Digraph V) : D.IsAbsorbingSet Set.univ :=
  PaperLib.Digraph.isDominatingSet_univ D.reverse
@[simp] theorem isAbsorbingSet_empty_iff {D : Digraph V} : D.IsAbsorbingSet ∅ ↔ IsEmpty V :=
  PaperLib.Digraph.isDominatingSet_empty_iff D.reverse
theorem IsAbsorbingSet.mono {D : Digraph V} {S T : Set V} (hS : D.IsAbsorbingSet S)
    (hST : S ⊆ T) : D.IsAbsorbingSet T :=
  PaperLib.Digraph.IsDominatingSet.mono (D := D.reverse) hS hST
theorem IsAbsorbingSet.of_le {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (hS : D₁.IsAbsorbingSet S) : D₂.IsAbsorbingSet S :=
  PaperLib.Digraph.IsDominatingSet.of_le (D := D₁.reverse) (E := D₂.reverse) hS (reverse_mono hle)
theorem Iso.isAbsorbingSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsAbsorbingSet (φ '' S) ↔ D.IsAbsorbingSet S :=
  let ψ : D.reverse.Iso E.reverse := ⟨φ.toEquiv, fun {a b} ↦ φ.map_rel_iff (a := b) (b := a)⟩
  PaperLib.Digraph.Iso.isDominatingSet_image_iff ψ S

/-- Extended (`ℕ∞`-valued) domination number of a digraph `D`. -/
noncomputable def edominationNumber (D : Digraph V) : ℕ∞ :=
  ⨅ S ∈ {S : Set V | PaperLib.Digraph.IsDominatingSet D S}, S.encard
lemma edominationNumber_def (D : Digraph V) :
    D.edominationNumber =
      ⨅ S ∈ {S : Set V | PaperLib.Digraph.IsDominatingSet D S}, S.encard := rfl
/-- The `ℕ`-valued out-domination number $\gamma^+(D)$ of a digraph `D` (without `Fintype` data),
defined as `D.edominationNumber.toNat` and agreeing with `PaperLib.Digraph.dominationNumber D` on
`[Fintype V]`. -/
noncomputable def outDominationNumber (D : Digraph V) : ℕ := D.edominationNumber.toNat
lemma outDominationNumber_def (D : Digraph V) :
    D.outDominationNumber = D.edominationNumber.toNat := rfl

theorem le_edominationNumber_iff {D : Digraph V} {k : ℕ∞} :
    k ≤ D.edominationNumber ↔ ∀ S : Set V, PaperLib.Digraph.IsDominatingSet D S → k ≤ S.encard := by
  simp [edominationNumber]
theorem edominationNumber_le_of_isDominatingSet {D : Digraph V} {S : Set V}
    (hS : PaperLib.Digraph.IsDominatingSet D S) : D.edominationNumber ≤ S.encard :=
  biInf_le (fun T : Set V ↦ T.encard) hS
theorem edominationNumber_ne_top [Finite V] (D : Digraph V) : D.edominationNumber ≠ ⊤ :=
  ((edominationNumber_le_of_isDominatingSet (PaperLib.Digraph.isDominatingSet_univ D)).trans_lt
    (Set.encard_lt_top_iff.mpr (Set.toFinite _))).ne
theorem natCast_outDominationNumber_eq_edominationNumber [Finite V] (D : Digraph V) :
    (D.outDominationNumber : ℕ∞) = D.edominationNumber :=
  ENat.natCast_toNat (edominationNumber_ne_top D)

/-- On a finite vertex type, `D` admits a dominating set of cardinality `D.outDominationNumber`. -/
theorem exists_isDominatingSet_ncard_eq_outDominationNumber [Finite V] (D : Digraph V) :
    ∃ S : Set V, PaperLib.Digraph.IsDominatingSet D S ∧ S.ncard = D.outDominationNumber := by
  have hne : {n : ℕ | ∃ S : Set V, PaperLib.Digraph.IsDominatingSet D S ∧ S.ncard = n}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, PaperLib.Digraph.isDominatingSet_univ D, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  refine ⟨S, hS, hcard.trans (Nat.cast_injective (R := ℕ∞) ?_)⟩
  rw [natCast_outDominationNumber_eq_edominationNumber]
  refine le_antisymm ?_ ?_
  · exact le_edominationNumber_iff.mpr fun T hT ↦ by
      rw [← (Set.toFinite T).cast_ncard_eq, Nat.cast_le]
      exact Nat.sInf_le ⟨T, hT, rfl⟩
  · exact (edominationNumber_le_of_isDominatingSet hS).trans_eq
      (by rw [← (Set.toFinite S).cast_ncard_eq, hcard])

/-- Every dominating set of a finite digraph `D` has cardinality at least
`D.outDominationNumber`. -/
theorem outDominationNumber_le_of_isDominatingSet [Finite V] {D : Digraph V} {S : Set V}
    (hS : PaperLib.Digraph.IsDominatingSet D S) : D.outDominationNumber ≤ S.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_outDominationNumber_eq_edominationNumber,
    (Set.toFinite S).cast_ncard_eq]
  exact edominationNumber_le_of_isDominatingSet hS

/-- On `[Fintype V]`, `D.outDominationNumber` agrees with `PaperLib.Digraph.dominationNumber D`. -/
@[simp] theorem outDominationNumber_eq_dominationNumber [Fintype V] (D : Digraph V) :
    D.outDominationNumber = PaperLib.Digraph.dominationNumber D := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hc⟩ := PaperLib.Digraph.exists_isDominatingSet_card_eq_dominationNumber D
    exact (outDominationNumber_le_of_isDominatingSet hS).trans_eq
      ((Set.ncard_coe_finset S).trans hc)
  · obtain ⟨S, hS, hc⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
    have hdom : PaperLib.Digraph.IsDominatingSet D (S.toFinset : Set V) := by
      rwa [Set.coe_toFinset]
    exact (PaperLib.Digraph.dominationNumber_le_of_isDominatingSet hdom).trans_eq
      ((Set.ncard_eq_toFinset_card' S).symm.trans hc)

theorem outDominationNumber_le_iff_exists_isDominatingSet [Finite V] {D : Digraph V} {k : ℕ} :
    D.outDominationNumber ≤ k ↔
      ∃ S : Set V, PaperLib.Digraph.IsDominatingSet D S ∧ S.ncard ≤ k :=
  ⟨fun h ↦ let ⟨S, hS, hc⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
      ⟨S, hS, hc.trans_le h⟩,
    fun ⟨_, hS, hc⟩ ↦ (outDominationNumber_le_of_isDominatingSet hS).trans hc⟩
/-- On a finite vertex type, `D.outDominationNumber ≤ Nat.card V`. -/
theorem outDominationNumber_le_card [Finite V] (D : Digraph V) :
    D.outDominationNumber ≤ Nat.card V := by
  simpa [Set.ncard_univ] using
    outDominationNumber_le_of_isDominatingSet (PaperLib.Digraph.isDominatingSet_univ D)
theorem outDominationNumber_eq_zero_iff [Finite V] (D : Digraph V) :
    D.outDominationNumber = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    obtain ⟨S, hS, hc⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
    have hE : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (hc.trans h)
    exact (PaperLib.Digraph.isDominatingSet_empty_iff D).mp (hE ▸ hS)
  · intro _
    exact Nat.eq_zero_of_le_zero <|
      (outDominationNumber_le_of_isDominatingSet
        ((PaperLib.Digraph.isDominatingSet_empty_iff D).mpr ‹_›)).trans_eq (Set.ncard_empty V)
/-- Every finite digraph on a nonempty vertex type has out-domination number at least `1`. -/
theorem one_le_outDominationNumber_of_nonempty [Finite V] [Nonempty V] (D : Digraph V) :
    1 ≤ D.outDominationNumber := by
  by_contra h
  have h0 : D.outDominationNumber = 0 := by omega
  exact ((outDominationNumber_eq_zero_iff D).mp h0).false (Classical.arbitrary V)
/-- Adding arcs cannot increase the out-domination number on a finite vertex type. -/
theorem outDominationNumber_of_le [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₂.outDominationNumber ≤ D₁.outDominationNumber := by
  obtain ⟨S, hS, hc⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D₁
  exact hc ▸ outDominationNumber_le_of_isDominatingSet (hS.of_le hle)
/-- Digraph isomorphisms preserve `edominationNumber`. -/
theorem Iso.edominationNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.edominationNumber = E.edominationNumber := by
  refine le_antisymm ?_ ?_
  · refine le_edominationNumber_iff.mpr fun T hT ↦ ?_
    have hpre : PaperLib.Digraph.IsDominatingSet D (φ ⁻¹' T) := by
      rwa [← PaperLib.Digraph.Iso.isDominatingSet_image_iff φ,
        Set.image_preimage_eq T φ.surjective]
    calc
      D.edominationNumber ≤ (φ ⁻¹' T).encard := edominationNumber_le_of_isDominatingSet hpre
      _ = (φ '' (φ ⁻¹' T)).encard := (φ.injective.encard_image _).symm
      _ = T.encard := by rw [Set.image_preimage_eq T φ.surjective]
  · refine le_edominationNumber_iff.mpr fun S hS ↦ ?_
    calc
      E.edominationNumber ≤ (φ '' S).encard :=
        edominationNumber_le_of_isDominatingSet
          ((PaperLib.Digraph.Iso.isDominatingSet_image_iff φ S).mpr hS)
      _ = S.encard := φ.injective.encard_image S
/-- Digraph isomorphisms preserve `outDominationNumber`. -/
theorem Iso.outDominationNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.outDominationNumber = E.outDominationNumber := congrArg ENat.toNat φ.edominationNumber_eq

/-- Extended (`ℕ∞`-valued) absorbing number of `D`, defined as `D.reverse.edominationNumber`. -/
noncomputable def eabsorbingNumber (D : Digraph V) : ℕ∞ := D.reverse.edominationNumber
lemma eabsorbingNumber_def (D : Digraph V) : D.eabsorbingNumber = D.reverse.edominationNumber := rfl
/-- The `ℕ`-valued absorbing number of `D`, defined as `D.eabsorbingNumber.toNat`. -/
noncomputable def absorbingNumber (D : Digraph V) : ℕ := D.eabsorbingNumber.toNat
lemma absorbingNumber_def (D : Digraph V) : D.absorbingNumber = D.eabsorbingNumber.toNat := rfl
@[simp] theorem outDominationNumber_reverse (D : Digraph V) :
    D.reverse.outDominationNumber = D.absorbingNumber := rfl
@[simp] theorem dominationNumber_reverse [Fintype V] (D : Digraph V) :
    PaperLib.Digraph.dominationNumber D.reverse = D.absorbingNumber := by
  rw [← outDominationNumber_eq_dominationNumber, outDominationNumber_reverse]
@[simp] theorem absorbingNumber_reverse (D : Digraph V) :
    D.reverse.absorbingNumber = D.outDominationNumber := rfl
theorem absorbingNumber_le_iff_exists_isAbsorbingSet [Finite V] {D : Digraph V} {k : ℕ} :
    D.absorbingNumber ≤ k ↔ ∃ S : Set V, D.IsAbsorbingSet S ∧ S.ncard ≤ k :=
  outDominationNumber_le_iff_exists_isDominatingSet (D := D.reverse)
/-- On a finite vertex type, `D` admits an absorbing set of cardinality `D.absorbingNumber`. -/
theorem exists_isAbsorbingSet_ncard_eq_absorbingNumber [Finite V] (D : Digraph V) :
    ∃ S : Set V, D.IsAbsorbingSet S ∧ S.ncard = D.absorbingNumber :=
  exists_isDominatingSet_ncard_eq_outDominationNumber D.reverse

/-- Any set `X` dominates the induced subdigraph on its closed out-neighborhood
`D.setClosedOutNeighborSet X`. -/
theorem outDominationNumber_induce_setClosedOutNeighborSet_le [Finite V] (D : Digraph V)
    (X : Set V) :
    (D.induce (D.setClosedOutNeighborSet X)).outDominationNumber ≤ X.ncard := by
  let S : Set (D.setClosedOutNeighborSet X) := Subtype.val ⁻¹' X
  have hS : PaperLib.Digraph.IsDominatingSet (D.induce (D.setClosedOutNeighborSet X)) S := by
    intro v hv
    rcases mem_setClosedOutNeighborSet_iff.mp v.property with hvX | ⟨u, huX, huv⟩
    · exact (hv hvX).elim
    · exact ⟨⟨u, subset_setClosedOutNeighborSet D X huX⟩, huX, induce_adj.mpr huv⟩
  have hcard : S.ncard = X.ncard := by
    rw [← Set.ncard_image_of_injective S Subtype.val_injective]
    congr 1; exact Set.image_preimage_eq_iff.mpr (by
      rw [Subtype.range_coe]; exact subset_setClosedOutNeighborSet D X)
  exact hcard ▸ outDominationNumber_le_of_isDominatingSet hS

/-- **Domination union bound**: the out-domination number of `D.induce (X ∪ Y)` is at most the sum
of the out-domination numbers of `D.induce X` and `D.induce Y`. -/
theorem outDominationNumber_induce_union_le [Finite V] (D : Digraph V) (X Y : Set V) :
    (D.induce (X ∪ Y)).outDominationNumber ≤
      (D.induce X).outDominationNumber + (D.induce Y).outDominationNumber := by
  obtain ⟨S₁, hS₁, hc₁⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce X)
  obtain ⟨S₂, hS₂, hc₂⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce Y)
  let T : Set (X ∪ Y : Set V) := Subtype.val ⁻¹' (Subtype.val '' S₁ ∪ Subtype.val '' S₂)
  have hT : PaperLib.Digraph.IsDominatingSet (D.induce (X ∪ Y)) T := by
    intro v hv
    rcases v.property with hvX | hvY
    · have hv1 : (⟨v.val, hvX⟩ : X) ∉ S₁ := fun h ↦ hv (.inl ⟨⟨v.val, hvX⟩, h, rfl⟩)
      obtain ⟨u, hu, huv⟩ := hS₁ ⟨v.val, hvX⟩ hv1
      exact ⟨⟨u.val, .inl u.property⟩, .inl ⟨u, hu, rfl⟩, by simpa [induce_adj] using huv⟩
    · have hv2 : (⟨v.val, hvY⟩ : Y) ∉ S₂ := fun h ↦ hv (.inr ⟨⟨v.val, hvY⟩, h, rfl⟩)
      obtain ⟨u, hu, huv⟩ := hS₂ ⟨v.val, hvY⟩ hv2
      exact ⟨⟨u.val, .inr u.property⟩, .inr ⟨u, hu, rfl⟩, by simpa [induce_adj] using huv⟩
  have hsub : Subtype.val '' S₁ ∪ Subtype.val '' S₂ ⊆ X ∪ Y :=
    Set.union_subset (fun _ ⟨u, _, h⟩ ↦ .inl (h ▸ u.property)) (fun _ ⟨u, _, h⟩ ↦ .inr
        (h ▸ u.property))
  have hcard : T.ncard ≤ S₁.ncard + S₂.ncard := by
    rw [← Set.ncard_image_of_injective T Subtype.val_injective,
      Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_image_of_injective _ Subtype.val_injective).le
        (Set.ncard_image_of_injective _ Subtype.val_injective).le)
  exact (outDominationNumber_le_of_isDominatingSet hT).trans (hcard.trans_eq (by rw [hc₁, hc₂]))

/-- Splitting `Y` along `X` bounds `(D.induce Y).outDominationNumber` by the sum on `Y ∩ X` and
`Y \ X`. -/
theorem outDominationNumber_induce_le_inter_add_sdiff [Finite V] (D : Digraph V) (X Y : Set V) :
    (D.induce Y).outDominationNumber ≤
      (D.induce (Y ∩ X)).outDominationNumber + (D.induce (Y \ X)).outDominationNumber := by
  have h := outDominationNumber_induce_union_le D (Y ∩ X) (Y \ X)
  rwa [Set.inter_union_sdiff] at h

/-- If `X ⊆ Y`, then `(D.induce Y).outDominationNumber` is at most the sum on `X` and `Y \ X`. -/
theorem outDominationNumber_induce_le_add_sdiff [Finite V] (D : Digraph V) {X Y : Set V}
    (hXY : X ⊆ Y) :
    (D.induce Y).outDominationNumber ≤
      (D.induce X).outDominationNumber + (D.induce (Y \ X)).outDominationNumber := by
  have h := outDominationNumber_induce_le_inter_add_sdiff D X Y
  rwa [Set.inter_eq_right.mpr hXY] at h

end DominationAndAbsorption

/-! ### 3. Acyclic Coloring Monotonicity, Union/Product Bounds, and SCC Reduction -/

section AcyclicColoringBounds
variable {V W : Type*}

private def isoInduceInduce (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨⟨y.val, let ⟨u, _, hu⟩ := y.property; hu ▸ u.property⟩,
    let ⟨u, hu, heq⟩ := y.property; (Subtype.ext heq : u = ⟨y.val, heq ▸ u.property⟩) ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [induce_adj]

/-- Digraph isomorphisms preserve and reflect strong connectivity. -/
theorem Iso.isStronglyConnected_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have hE : E = D.mapEquiv φ.toEquiv := by
    ext x y; obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    change E.Adj (φ u) (φ v) ↔ D.Adj (φ.symm (φ u)) (φ.symm (φ v))
    rw [φ.symm_apply_apply, φ.symm_apply_apply, φ.map_rel_iff]
  rw [hE, isStronglyConnected_mapEquiv_iff]

/-- Acyclic colorings are downward closed under spanning subdigraph inclusion. -/
theorem IsAcyclicColoring.anti {D₁ D₂ : Digraph V} {α : Type*} {c : V → α} (hle : D₁ ≤ D₂)
    (hc : D₂.IsAcyclicColoring c) : D₁.IsAcyclicColoring c :=
  fun a ↦ (hc a).anti fun _ _ h ↦ induce_adj.mpr (hle (induce_adj.mp h))

/-- `AcyclicColorable` is downward closed under spanning subdigraph inclusion. -/
theorem AcyclicColorable.anti {D₁ D₂ : Digraph V} {n : ℕ} (hle : D₁ ≤ D₂)
    (h : D₂.AcyclicColorable n) : D₁.AcyclicColorable n :=
  let ⟨c, hc⟩ := h; ⟨c, hc.anti hle⟩

/-- `Digraph.echromaticNumber` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem echromaticNumber_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₁.echromaticNumber ≤ D₂.echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ hn ↦
    echromaticNumber_le_iff_acyclicColorable.mpr (hn.anti hle)

/-- `Digraph.chromaticNumber` is monotone under spanning subdigraph inclusion for finite loopless
digraphs. -/
theorem chromaticNumber_mono [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₂ : D₂.IsLoopless) : D₁.chromaticNumber ≤ D₂.chromaticNumber := by
  have hle' := echromaticNumber_mono hle
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD₂.anti hle),
    ← natCast_chromaticNumber_eq_echromaticNumber hD₂, Nat.cast_le] at hle'

/-- Subdigraph inclusion monotonicity of `echromaticNumber` on nested subsets `X ⊆ Y`. -/
theorem echromaticNumber_induce_mono (D : Digraph V) {X Y : Set V} (hXY : X ⊆ Y) :
    (D.induce X).echromaticNumber ≤ (D.induce Y).echromaticNumber := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' X : Set Y) = X :=
    Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])
  rw [← himg, ← (isoInduceInduce D Y (Subtype.val ⁻¹' X)).echromaticNumber_eq]
  exact echromaticNumber_induce_le (D.induce Y) (Subtype.val ⁻¹' X)

/-- Subdigraph inclusion monotonicity of `chromaticNumber` on nested subsets `X ⊆ Y` in a finite
loopless digraph. -/
theorem chromaticNumber_induce_mono [Finite V] {D : Digraph V} (hD : D.IsLoopless) {X Y : Set V}
    (hXY : X ⊆ Y) : (D.induce X).chromaticNumber ≤ (D.induce Y).chromaticNumber := by
  have hle := echromaticNumber_induce_mono D hXY
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce X),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce Y), Nat.cast_le] at hle

/-- **Binary union bound for `AcyclicColorable`**: if `D.induce X` is `m`-acyclically colorable
and `D.induce Y` is `n`-acyclically colorable, then `D.induce (X ∪ Y)` is `(m + n)`-acyclically
colorable. -/
theorem AcyclicColorable.union {D : Digraph V} {X Y : Set V} {m n : ℕ}
    (hX : (D.induce X).AcyclicColorable m) (hY : (D.induce Y).AcyclicColorable n) :
    (D.induce (X ∪ Y : Set V)).AcyclicColorable (m + n) := by
  classical
  obtain ⟨c₁, hc₁⟩ := hX; obtain ⟨c₂, hc₂⟩ := hY
  let c : (X ∪ Y : Set V) → Fin (m + n) := fun v ↦
    if hv : v.val ∈ X then Fin.castAdd n (c₁ ⟨v.val, hv⟩)
    else Fin.natAdd m (c₂ ⟨v.val, v.property.resolve_left hv⟩)
  refine ⟨c, fun a ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · have hmem : ∀ v : c ⁻¹' {Fin.castAdd n i}, ∃ hv : v.val.val ∈ X, c₁ ⟨v.val.val, hv⟩ = i := by
      intro v; have hvEq : c v.val = Fin.castAdd n i := v.property
      by_cases hv : v.val.val ∈ X
      · simp only [c, hv, ↓reduceDIte] at hvEq
        exact ⟨hv, Fin.castAdd_injective m n hvEq⟩
      · simp only [c, hv, ↓reduceDIte] at hvEq
        have hval := congrArg Fin.val hvEq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
    let φ : ((D.induce (X ∪ Y)).induce (c ⁻¹' {Fin.castAdd n i})).Hom
        ((D.induce X).induce (c₁ ⁻¹' {i})) :=
      ⟨fun v ↦ ⟨⟨v.val.val, (hmem v).1⟩, (hmem v).2⟩, fun h ↦ by simpa [induce_adj] using h⟩
    exact φ.isAcyclic_of_codomain (hc₁ i)
  · have hmem : ∀ v : c ⁻¹' {Fin.natAdd m j}, ∃ hv : v.val.val ∈ Y, c₂ ⟨v.val.val, hv⟩ = j := by
      intro v; have hvEq : c v.val = Fin.natAdd m j := v.property
      by_cases hv : v.val.val ∈ X
      · simp only [c, hv, ↓reduceDIte] at hvEq
        have hval := congrArg Fin.val hvEq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
      · simp only [c, hv, ↓reduceDIte] at hvEq
        exact ⟨v.val.property.resolve_left hv, Fin.natAdd_injective n m hvEq⟩
    let φ : ((D.induce (X ∪ Y)).induce (c ⁻¹' {Fin.natAdd m j})).Hom
        ((D.induce Y).induce (c₂ ⁻¹' {j})) :=
      ⟨fun v ↦ ⟨⟨v.val.val, (hmem v).1⟩, (hmem v).2⟩, fun h ↦ by simpa [induce_adj] using h⟩
    exact φ.isAcyclic_of_codomain (hc₂ j)

/-- Binary union subadditivity of `Digraph.echromaticNumber`. -/
theorem echromaticNumber_induce_union_le (D : Digraph V) (X Y : Set V) :
    (D.induce (X ∪ Y : Set V)).echromaticNumber ≤
      (D.induce X).echromaticNumber + (D.induce Y).echromaticNumber := by
  by_cases hX : (D.induce X).echromaticNumber = ⊤
  · simp [hX]
  by_cases hY : (D.induce Y).echromaticNumber = ⊤
  · simp [hY]
  have hcol := (acyclicColorable_chromaticNumber_of_ne_top hX).union
    (acyclicColorable_chromaticNumber_of_ne_top hY)
  calc
    (D.induce (X ∪ Y : Set V)).echromaticNumber
      ≤ (((D.induce X).chromaticNumber + (D.induce Y).chromaticNumber : ℕ) : ℕ∞) :=
        hcol.echromaticNumber_le
    _ = ((D.induce X).chromaticNumber : ℕ∞) + ((D.induce Y).chromaticNumber : ℕ∞) :=
        Nat.cast_add _ _
    _ = (D.induce X).echromaticNumber + (D.induce Y).echromaticNumber := by
        rw [chromaticNumber_def, chromaticNumber_def, ENat.natCast_toNat hX, ENat.natCast_toNat hY]

/-- Binary union subadditivity of `Digraph.chromaticNumber` for finite loopless digraphs. -/
theorem chromaticNumber_induce_union_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (X Y : Set V) :
    (D.induce (X ∪ Y : Set V)).chromaticNumber ≤
      (D.induce X).chromaticNumber + (D.induce Y).chromaticNumber := by
  have hle := echromaticNumber_induce_union_le D X Y
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce _),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce X),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce Y), ← Nat.cast_add, Nat.cast_le] at hle

/-- Finite indexed union bound for `AcyclicColorable`. -/
theorem AcyclicColorable.biUnion {ι : Type*} (I : Finset ι) {D : Digraph V} {f : ι → Set V}
    {n : ι → ℕ} (h : ∀ i ∈ I, (D.induce (f i)).AcyclicColorable (n i)) :
    (D.induce (⋃ i ∈ I, f i)).AcyclicColorable (∑ i ∈ I, n i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : (⋃ i ∈ (∅ : Finset ι), f i) = ∅ := by simp
    rw [he, Finset.sum_empty]; exact AcyclicColorable.of_isEmpty _ 0
  | @insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext v; simp [Finset.mem_insert]
    rw [heq, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite indexed union subadditivity of `Digraph.chromaticNumber` for finite loopless digraphs. -/
theorem chromaticNumber_induce_biUnion_le [Finite V] {ι : Type*} (I : Finset ι) {D : Digraph V}
    (hD : D.IsLoopless) (f : ι → Set V) :
    (D.induce (⋃ i ∈ I, f i)).chromaticNumber ≤ ∑ i ∈ I, (D.induce (f i)).chromaticNumber := by
  rw [chromaticNumber_le_iff_acyclicColorable (hD.induce _)]
  exact AcyclicColorable.biUnion I fun i _ ↦
    (chromaticNumber_le_iff_acyclicColorable (hD.induce (f i))).mp le_rfl

/-- On a finite loopless digraph, `(D.induce S).chromaticNumber ≤ S.ncard`. -/
theorem chromaticNumber_induce_le_ncard [Finite V] {D : Digraph V} (hD : D.IsLoopless) (S : Set V) :
    (D.induce S).chromaticNumber ≤ S.ncard := by
  rw [chromaticNumber_le_iff_acyclicColorable (hD.induce S), ← Nat.card_coe_set_eq]
  exact acyclicColorable_of_finite (hD.induce S)

/-- **Fiber-product colorability**: if `c : V → Fin m` and every fiber `c ⁻¹' {i}` induces a
`k`-acyclically colorable subdigraph of `D`, then `D` is `(m * k)`-acyclically colorable. -/
theorem AcyclicColorable.of_biUnion_eq_univ {D : Digraph V} {m k : ℕ} (c : V → Fin m)
    (h : ∀ i : Fin m, (D.induce (c ⁻¹' {i})).AcyclicColorable k) : D.AcyclicColorable (m * k) := by
  choose col hcol using h
  let f : V → Fin (m * k) := fun v ↦ finProdFinEquiv (c v, col (c v) ⟨v, rfl⟩)
  refine ⟨f, fun a ↦ ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  have hmem : ∀ v : f ⁻¹' {finProdFinEquiv (i, j)},
      ∃ hv : c v.val = i, col i ⟨v.val, hv⟩ = j := by
    intro v
    have hp := finProdFinEquiv.injective (v.property : finProdFinEquiv _ = finProdFinEquiv (i, j))
    have hi : c v.val = i := congrArg Prod.fst hp
    have htr : ∀ (i' : Fin m) (h : c v.val = i'), col i' ⟨v.val, h⟩ =
        col (c v.val) ⟨v.val, rfl⟩ := by
      rintro _ rfl; rfl
    exact ⟨hi, (htr i hi).trans (congrArg Prod.snd hp)⟩
  let φ : (D.induce (f ⁻¹' {finProdFinEquiv (i, j)})).Hom ((D.induce (c ⁻¹' {i})).induce
      (col i ⁻¹' {j})) :=
    ⟨fun v ↦ ⟨⟨v.val, (hmem v).1⟩, (hmem v).2⟩, fun hxy ↦ by simpa [induce_adj] using hxy⟩
  exact φ.isAcyclic_of_codomain (hcol i j)

/-- **Fiber-product chromatic bound**: for a finite loopless digraph `D`, if `c : V → Fin m` and
every fiber `c ⁻¹' {i}` has chromatic number at most `k`, then `D.chromaticNumber ≤ m * k`. -/
theorem chromaticNumber_le_mul_of_acyclicColorable [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {m k : ℕ} (c : V → Fin m)
    (h : ∀ i : Fin m, (D.induce (c ⁻¹' {i})).chromaticNumber ≤ k) :
    D.chromaticNumber ≤ m * k :=
  (chromaticNumber_le_iff_acyclicColorable hD).mpr <|
    AcyclicColorable.of_biUnion_eq_univ c fun i ↦
      (chromaticNumber_le_iff_acyclicColorable (hD.induce _)).mp (h i)

/-- **SCC characterization of `n`-acyclic colorability**: on an arbitrary vertex type `V`, a
digraph `D` is `n`-acyclically colorable if and only if every strongly connected component of `D`
induces an `n`-acyclically colorable subdigraph. -/
theorem acyclicColorable_iff_forall_scc {D : Digraph V} {n : ℕ} :
    D.AcyclicColorable n ↔ ∀ C : D.SCC, (D.induce C.carrier).AcyclicColorable n := by
  refine ⟨fun h C ↦ h.induce C.carrier, fun h ↦ ?_⟩
  choose col hcol using h
  let c : V → Fin n := fun v ↦ col (D.toSCC v) ⟨v, rfl⟩
  refine ⟨c, fun a x hx ↦ ?_⟩
  let C : D.SCC := D.toSCC x.val
  have hcol_eq : ∀ (y : c ⁻¹' {a}) (hy : y.val ∈ C.carrier), col C ⟨y.val, hy⟩ = a := by
    intro y hy
    have htr : ∀ (C' : D.SCC) (h : D.toSCC y.val = C'),
        col C' ⟨y.val, h⟩ = col (D.toSCC y.val) ⟨y.val, rfl⟩ := by rintro _ rfl; rfl
    exact (htr C hy).trans y.property
  have hrt : ∀ {y z : c ⁻¹' {a}}, TransGen (D.induce (c ⁻¹' {a})).Adj y z →
      ReflTransGen D.Adj y.val z.val := by
    intro y z hyz; induction hyz with
    | single hadj => exact .single (induce_adj.mp hadj)
    | tail _ hadj ih => exact ih.tail (induce_adj.mp hadj)
  have hlift : ∀ {y z : c ⁻¹' {a}}, TransGen (D.induce (c ⁻¹' {a})).Adj y z →
      ReflTransGen D.Adj x.val y.val → ReflTransGen D.Adj z.val x.val →
      ∀ (hy : y.val ∈ C.carrier) (hz : z.val ∈ C.carrier),
        TransGen ((D.induce C.carrier).induce (col C ⁻¹' {a})).Adj
          ⟨⟨y.val, hy⟩, hcol_eq y hy⟩ ⟨⟨z.val, hz⟩, hcol_eq z hz⟩ := by
    intro y z hyz
    induction hyz with
    | @single z hadj =>
      intro _ _ hy hz; exact .single (by simpa [induce_adj] using hadj)
    | @tail w z hyw hwz ih =>
      intro hxy hzx hy hz
      have hwx : ReflTransGen D.Adj w.val x.val := ReflTransGen.head (induce_adj.mp hwz) hzx
      have hxw : ReflTransGen D.Adj x.val w.val := hxy.trans (hrt hyw)
      have hw : w.val ∈ C.carrier := SCC.mem_carrier_of_reflTransGen_between rfl rfl hxw hwx
      exact (ih hxy hwx hy hw).tail (by simpa [induce_adj] using hwz)
  exact hcol C a ⟨⟨x.val, rfl⟩, hcol_eq x rfl⟩ (hlift hx .refl .refl rfl rfl)

/-- **SCC supremum identity**: on an arbitrary vertex type `V`, `D.echromaticNumber` equals the
supremum of `(D.induce C.carrier).echromaticNumber` over all strongly connected components `C`. -/
theorem echromaticNumber_eq_iSup_scc (D : Digraph V) :
    D.echromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber := by
  refine le_antisymm ?_ (iSup_le fun C ↦ echromaticNumber_induce_le D C.carrier)
  by_cases htop : (⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber) = ⊤
  · exact htop ▸ le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn, echromaticNumber_le_iff_acyclicColorable, acyclicColorable_iff_forall_scc]
    intro C; rw [← echromaticNumber_le_iff_acyclicColorable, hn]
    exact le_iSup (fun C' : D.SCC ↦ (D.induce C'.carrier).echromaticNumber) C

/-- On a finite nonempty loopless digraph `D`, some strongly connected component achieves
`D.chromaticNumber`. -/
theorem exists_scc_chromaticNumber_eq [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ C : D.SCC, (D.induce C.carrier).chromaticNumber = D.chromaticNumber := by
  classical
  have : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hne : (Finset.univ : Finset D.SCC).Nonempty := ⟨D.toSCC (Classical.arbitrary V), by simp⟩
  obtain ⟨C₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun C : D.SCC ↦ (D.induce C.carrier).chromaticNumber) hne
  refine ⟨C₀, le_antisymm (chromaticNumber_induce_le hD C₀.carrier) ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), natCast_chromaticNumber_eq_echromaticNumber hD,
    natCast_chromaticNumber_eq_echromaticNumber (hD.induce C₀.carrier),
    echromaticNumber_eq_iSup_scc]
  refine iSup_le fun C ↦ ?_
  rw [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce C.carrier),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce C₀.carrier), Nat.cast_le]
  exact hmax C (Finset.mem_univ C)

/-- **Strongly connected chromatic core**: for any nonempty vertex subset `S` of a finite loopless
digraph `D`, there is a nonempty subset `C ⊆ S` inducing a strongly connected subdigraph with
`(D.induce C).chromaticNumber = (D.induce S).chromaticNumber`. -/
theorem exists_subset_isStronglyConnected_chromaticNumber_eq [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {S : Set V} (hS : S.Nonempty) :
    ∃ C ⊆ S, C.Nonempty ∧ (D.induce C).IsStronglyConnected ∧
      (D.induce C).chromaticNumber = (D.induce S).chromaticNumber := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨C', hC'⟩ := exists_scc_chromaticNumber_eq (hD.induce S)
  let C : Set V := Subtype.val '' C'.carrier
  let φ := isoInduceInduce D S C'.carrier
  refine ⟨C, fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.property, C'.carrier_nonempty.image Subtype.val,
    φ.isStronglyConnected_iff.mp (isStronglyConnected_induce_scc C'),
    φ.chromaticNumber_eq.symm.trans hC'⟩

end AcyclicColoringBounds

/-! ### 4. `(k, l)`-Clusters and the Domination–Cluster Theorem -/

section Clusters
variable {V W : Type*}

/-- A subset `S : Set V` is a `(k, l)`-cluster in `D` if `(D.induce S)` has extended chromatic
number at least `k`, `S` is finite of cardinality at most `l`, and `D.induce S` is strongly
connected. -/
def IsCluster (D : Digraph V) (k l : ℕ) (S : Set V) : Prop :=
  (k : ℕ∞) ≤ (D.induce S).echromaticNumber ∧ S.Finite ∧ S.ncard ≤ l ∧
    (D.induce S).IsStronglyConnected
lemma isCluster_def (D : Digraph V) (k l : ℕ) (S : Set V) :
    D.IsCluster k l S = ((k : ℕ∞) ≤ (D.induce S).echromaticNumber ∧ S.Finite ∧ S.ncard ≤ l ∧
      (D.induce S).IsStronglyConnected) := rfl
@[grind =] theorem isCluster_iff {D : Digraph V} {k l : ℕ} {S : Set V} :
    D.IsCluster k l S ↔ (k : ℕ∞) ≤ (D.induce S).echromaticNumber ∧ S.Finite ∧ S.ncard ≤ l ∧
      (D.induce S).IsStronglyConnected := .rfl

/-- On a finite loopless digraph, `IsCluster` is characterized via `ℕ`-valued `chromaticNumber`. -/
theorem isCluster_iff_chromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {k l : ℕ} {S : Set V} :
    D.IsCluster k l S ↔ k ≤ (D.induce S).chromaticNumber ∧ S.ncard ≤ l ∧
      (D.induce S).IsStronglyConnected := by
  rw [isCluster_iff, ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce S), Nat.cast_le,
    and_iff_right (Set.toFinite S)]

/-- Monotonicity of `IsCluster` (antitone in `k`, monotone in `l`). -/
theorem IsCluster.mono {D : Digraph V} {k k' l l' : ℕ} {S : Set V} (h : D.IsCluster k l S)
    (hk : k' ≤ k) (hl : l ≤ l') : D.IsCluster k' l' S :=
  ⟨(Nat.cast_le.mpr hk).trans h.1, h.2.1, h.2.2.1.trans hl, h.2.2.2⟩

/-- Lifting a cluster from an induced subdigraph `D.induce X` to `D`. -/
theorem IsCluster.induce_image {D : Digraph V} {X : Set V} {k l : ℕ} {S' : Set X}
    (h : (D.induce X).IsCluster k l S') : D.IsCluster k l (Subtype.val '' S') := by
  let φ := isoInduceInduce D X S'
  exact ⟨φ.echromaticNumber_eq ▸ h.1, h.2.1.image _,
    (Set.ncard_image_of_injective _ Subtype.val_injective).trans_le h.2.2.1,
    φ.isStronglyConnected_iff.mp h.2.2.2⟩

/-- Restricting a cluster `S ⊆ X` from `D` to `D.induce X`. -/
theorem IsCluster.induce_preimage {D : Digraph V} {X S : Set V} {k l : ℕ} (hSX : S ⊆ X)
    (h : D.IsCluster k l S) : (D.induce X).IsCluster k l (Subtype.val ⁻¹' S) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set X) = S :=
    Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])
  let φ := isoInduceInduce D X (Subtype.val ⁻¹' S)
  refine ⟨by rw [φ.echromaticNumber_eq, himg]; exact h.1,
    h.2.1.preimage Subtype.val_injective.injOn, ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]; exact h.2.2.1
  · exact φ.isStronglyConnected_iff.mpr (himg.symm ▸ h.2.2.2)

/-- Arc reversal preserves and reflects `(k, l)`-clusters. -/
@[simp] theorem isCluster_reverse_iff {D : Digraph V} {k l : ℕ} {S : Set V} :
    D.reverse.IsCluster k l S ↔ D.IsCluster k l S := by
  simp only [isCluster_iff, ← reverse_induce, echromaticNumber_reverse,
    isStronglyConnected_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `(k, l)`-clusters. -/
theorem Iso.isCluster_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k l : ℕ} {S : Set V} :
    E.IsCluster k l (φ '' S) ↔ D.IsCluster k l S := by
  let ψ : (D.induce S).Iso (E.induce (φ '' S)) :=
    { toFun := fun x ↦ ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦
        ⟨φ.symm y.val, let ⟨x, hx, hEq⟩ := y.property; hEq ▸ (φ.symm_apply_apply x).symm ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val)
      map_rel_iff' := fun {a b} ↦ by simp [induce_adj, φ.map_rel_iff] }
  simp only [Digraph.isCluster_iff, ← ψ.echromaticNumber_eq, ← ψ.isStronglyConnected_iff,
    Set.finite_image_iff φ.injective.injOn, Set.ncard_image_of_injective _ φ.injective]

/-- Every `(k, l)`-cluster with `0 < k` is nonempty. -/
theorem IsCluster.nonempty_of_pos {D : Digraph V} {k l : ℕ} {S : Set V} (hk : 0 < k)
    (h : D.IsCluster k l S) : S.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have : IsEmpty S := hne ▸ inferInstanceAs (IsEmpty (∅ : Set V))
  have hle := h.1; rw [echromaticNumber_of_isEmpty] at hle
  have hk0 : k = 0 := Nat.cast_le.mp hle |> Nat.eq_zero_of_le_zero
  omega

/-- In an oriented digraph, every `(k, l)`-cluster with `2 ≤ k` has cardinality at least `3`. -/
theorem IsCluster.three_le_ncard_of_two_le {D : Digraph V} (hD : D.IsOriented) {k l : ℕ} {S : Set V}
    (hk : 2 ≤ k) (h : D.IsCluster k l S) : 3 ≤ S.ncard := by
  have hna : ¬ (D.induce S).IsAcyclic := by
    intro ha
    have hle : (k : ℕ∞) ≤ 1 := h.1.trans (echromaticNumber_le_iff_acyclicColorable.mpr
      (acyclicColorable_one_iff.mpr ha))
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  rw [isAcyclic_iff] at hna; push Not at hna
  obtain ⟨x, hx⟩ := hna
  obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
  have hxy_ne : x ≠ y := (hD.induce S).isLoopless.ne_of_adj hxy
  have hnyx : ¬ (D.induce S).Adj y x := (hD.induce S).not_adj_symm hxy
  rcases ReflTransGen.cases_head hyx with rfl | ⟨z, hyz, -⟩
  · exact (hxy_ne rfl).elim
  · have hzy : z ≠ y := ((hD.induce S).isLoopless.ne_of_adj hyz).symm
    have hzx : z ≠ x := fun heq ↦ hnyx (heq ▸ hyz)
    have hsub : ({x.val, y.val, z.val} : Set V) ⊆ S := by
      rintro u (rfl | rfl | rfl) <;> exact Subtype.coe_prop _
    have hcard : ({x.val, y.val, z.val} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [Subtype.val_injective.ne hzy.symm]
      · simp [Subtype.val_injective.ne hxy_ne, Subtype.val_injective.ne hzx.symm]
    exact hcard ▸ Set.ncard_le_ncard hsub h.2.1

/-- Joint recursive computable bounds `(K, l)` for the oriented-graph domination–cluster theorem. -/
def domClusterBounds : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | _ + 1, 0 => (0, 0)
  | _ + 1, 1 => (1, 1)
  | α + 1, k + 2 =>
    let pPrev := domClusterBounds (α + 1) (k + 1)
    let pSub := domClusterBounds α (k + 2)
    let sSize := pPrev.1 + pPrev.2 * (pSub.1 + 1) + 1
    let wSize := (k + 2) * sSize
    (wSize * (pSub.1 + 1) + pPrev.1,
      max pSub.2 (pPrev.2 + wSize + pPrev.2 * wSize.choose sSize))
termination_by α k => (α, k)

/-- Explicit computable domination threshold `K(α, k)` for the domination–cluster theorem. -/
def domClusterK (α k : ℕ) : ℕ := (domClusterBounds α k).1
lemma domClusterK_def (α k : ℕ) : domClusterK α k = (domClusterBounds α k).1 := rfl
/-- Explicit computable cluster-size bound `l(α, k)` for the domination–cluster theorem. -/
def domClusterL (α k : ℕ) : ℕ := (domClusterBounds α k).2
lemma domClusterL_def (α k : ℕ) : domClusterL α k = (domClusterBounds α k).2 := rfl

@[simp] theorem domClusterK_zero_left (k : ℕ) : domClusterK 0 k = 1 := by
  simp [domClusterK, domClusterBounds]
@[simp] theorem domClusterL_zero_left (k : ℕ) : domClusterL 0 k = 0 := by
  simp [domClusterL, domClusterBounds]
@[simp] theorem domClusterK_succ_zero (α : ℕ) : domClusterK (α + 1) 0 = 0 := by
  simp [domClusterK, domClusterBounds]
@[simp] theorem domClusterL_succ_zero (α : ℕ) : domClusterL (α + 1) 0 = 0 := by
  simp [domClusterL, domClusterBounds]
@[simp] theorem domClusterK_succ_one (α : ℕ) : domClusterK (α + 1) 1 = 1 := by
  simp [domClusterK, domClusterBounds]
@[simp] theorem domClusterL_succ_one (α : ℕ) : domClusterL (α + 1) 1 = 1 := by
  simp [domClusterL, domClusterBounds]
theorem domClusterK_succ_add_two (α k : ℕ) :
    domClusterK (α + 1) (k + 2) =
      let kPrev := domClusterK (α + 1) (k + 1)
      let lPrev := domClusterL (α + 1) (k + 1)
      let kSub := domClusterK α (k + 2)
      let sSize := kPrev + lPrev * (kSub + 1) + 1
      ((k + 2) * sSize) * (kSub + 1) + kPrev := by
  simp [domClusterK, domClusterL, domClusterBounds]
theorem domClusterL_succ_add_two (α k : ℕ) :
    domClusterL (α + 1) (k + 2) =
      let kPrev := domClusterK (α + 1) (k + 1)
      let lPrev := domClusterL (α + 1) (k + 1)
      let kSub := domClusterK α (k + 2)
      let lSub := domClusterL α (k + 2)
      let sSize := kPrev + lPrev * (kSub + 1) + 1
      let wSize := (k + 2) * sSize
      max lSub (lPrev + wSize + lPrev * wSize.choose sSize) := by
  simp [domClusterK, domClusterL, domClusterBounds]

private lemma exists_subset_ncard_eq_of_le_ncard [Finite V] {W : Set V} {s : ℕ}
    (hs : s ≤ W.ncard) : ∃ S ⊆ W, S.ncard = s := by
  cases nonempty_fintype V; classical
  have hfin : s ≤ W.toFinset.card := by simpa [Set.ncard_eq_toFinset_card'] using hs
  obtain ⟨Sfin, hSW, hcard⟩ := Finset.exists_subset_card_eq hfin
  exact ⟨Sfin, fun v hv ↦ (Set.mem_toFinset).mp (hSW hv), by rwa [Set.ncard_coe_finset]⟩

private lemma ncard_biUnion_le_mul {ι : Type*} (I : Finset ι) (f : ι → Set V) {m : ℕ}
    (h : ∀ i ∈ I, (f i).ncard ≤ m) : (⋃ i ∈ I, f i).ncard ≤ I.card * m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext v; simp [Finset.mem_insert]
    rw [heq, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma isCompletePair_of_compl_closedOut_nonNeighbor {D : Digraph V} {A W : Set V}
    (hA : A ⊆ (D.setClosedOutNeighborSet W ∪ D.setNonNeighborSet W)ᶜ) : D.IsCompletePair A W := by
  refine ⟨Set.disjoint_left.mpr fun a ha haW ↦
      hA ha (.inl (subset_setClosedOutNeighborSet D W haW)), fun a ha w hw ↦ ?_⟩
  have hnot := hA ha
  have hne : a ≠ w := fun heq ↦ hnot (.inl (subset_setClosedOutNeighborSet D W (heq ▸ hw)))
  have hnwa : ¬ D.Adj w a := fun hwa ↦
    hnot (.inl (mem_setClosedOutNeighborSet_iff.mpr (.inr ⟨w, hw, hwa⟩)))
  have hnot_nn : ¬ (a ≠ w ∧ ¬ D.Adj w a ∧ ¬ D.Adj a w) := fun hnn ↦
    hnot (.inr (mem_setNonNeighborSet_iff.mpr ⟨w, hw, hnn⟩))
  exact ⟨by tauto, hnwa⟩

private lemma isCompletePair_of_sdiff_out_nonNeighbor {D : Digraph V} {A W S T : Set V}
    (hAW : D.IsCompletePair A W) (hSW : S ⊆ W)
    (hT : T ⊆ D.setOutNeighborSet S \ (D.setOutNeighborSet A ∪ D.setNonNeighborSet A)) :
    D.IsCompletePair T A := by
  have hdisj : Disjoint T A := Set.disjoint_left.mpr fun x hxT hxA ↦ by
    obtain ⟨s, hsS, hsx⟩ := mem_setOutNeighborSet_iff.mp (hT hxT).1
    exact (@hAW.2 x hxA s (hSW hsS)).2 hsx
  refine ⟨hdisj, fun x hxT a hxA ↦ ?_⟩
  have hne : x ≠ a := fun heq ↦ Set.disjoint_left.mp hdisj hxT (heq ▸ hxA)
  have hnot := (hT hxT).2
  have hnax : ¬ D.Adj a x := fun hax ↦ hnot (.inl (mem_setOutNeighborSet_iff.mpr ⟨a, hxA, hax⟩))
  have hnot_nn : ¬ (x ≠ a ∧ ¬ D.Adj a x ∧ ¬ D.Adj x a) := fun hnn ↦
    hnot (.inr (mem_setNonNeighborSet_iff.mpr ⟨a, hxA, hnn⟩))
  exact ⟨by tauto, hnax⟩

private lemma exists_color_mem_of_le_echromaticNumber {D : Digraph V} {A' X : Set V} (hXA : X ⊆ A')
    {k : ℕ} {c : A' → Fin (k + 1)} (hc : (D.induce A').IsAcyclicColoring c)
    (hX : ((k + 1 : ℕ) : ℕ∞) ≤ (D.induce X).echromaticNumber) (i : Fin (k + 1)) :
    ∃ x : X, c ⟨x.val, hXA x.property⟩ = i := by
  by_contra hno; push Not at hno
  have hcol : (D.induce X).AcyclicColorable k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : IsEmpty X := ⟨fun x ↦ hno x (Fin.ext (by omega))⟩
      exact AcyclicColorable.of_isEmpty _ 0
    · let g : Fin (k + 1) → Fin k := fun j ↦
        if hlt : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
      have hg_inj : ∀ j₁ j₂ : Fin (k + 1), j₁ ≠ i → j₂ ≠ i → g j₁ = g j₂ → j₁ = j₂ := by
        intro j₁ j₂ h₁ h₂ hEq
        have h₁' : j₁.val ≠ i.val := fun h ↦ h₁ (Fin.ext h)
        have h₂' : j₂.val ≠ i.val := fun h ↦ h₂ (Fin.ext h)
        have hval := congrArg Fin.val hEq
        dsimp only [g] at hval; split_ifs at hval <;> exact Fin.ext (by dsimp at hval; omega)
      let c' : X → Fin k := fun x ↦ g (c ⟨x.val, hXA x.property⟩)
      refine ⟨c', fun a ↦ ?_⟩
      by_cases hne : (c' ⁻¹' {a}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        let j₀ : Fin (k + 1) := c ⟨x₀.val, hXA x₀.property⟩
        have hsame : ∀ x : c' ⁻¹' {a}, c ⟨x.val.val, hXA x.val.property⟩ = j₀ := fun x ↦
          hg_inj _ _ (hno x.val) (hno x₀) (x.property.trans hx₀.symm)
        let φ : ((D.induce X).induce (c' ⁻¹' {a})).Hom ((D.induce A').induce (c ⁻¹' {j₀})) :=
          ⟨fun x ↦ ⟨⟨x.val.val, hXA x.val.property⟩, hsame x⟩, fun h ↦ by simpa [induce_adj] using
              h⟩
        exact φ.isAcyclic_of_codomain (hc j₀)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty (c' ⁻¹' {a}) := hne ▸ inferInstanceAs (IsEmpty (∅ : Set X))
        exact isAcyclic_of_isEmpty _
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ k := hX.trans hcol.echromaticNumber_le
  have : k + 1 ≤ k := by exact_mod_cast hle
  omega

private lemma exists_monochromatic_subset [Finite V] {A' W : Set V} (hWA : W ⊆ A')
    {k sSize : ℕ} (hs : 1 ≤ sSize) (hW : W.ncard = (k + 2) * sSize) (c : A' → Fin (k + 1)) :
    ∃ i : Fin (k + 1), ∃ (S : Set V) (hSW : S ⊆ W),
      S.ncard = sSize ∧ ∀ v (hv : v ∈ S), c ⟨v, hWA (hSW hv)⟩ = i := by
  cases nonempty_fintype V; classical
  let f : V → Fin (k + 1) := fun v ↦ if hv : v ∈ A' then c ⟨v, hv⟩ else 0
  have hsum : ∑ i : Fin (k + 1), (W.toFinset.filter fun v ↦ f v = i).card = W.toFinset.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := W.toFinset)
      (t := (Finset.univ : Finset (Fin (k + 1)))) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hex : ∃ i : Fin (k + 1), sSize ≤ (W.toFinset.filter fun v ↦ f v = i).card := by
    by_contra hlt; push Not at hlt
    have hle : W.toFinset.card ≤ (k + 1) * sSize := by
      rw [← hsum]
      calc
        ∑ i : Fin (k + 1), (W.toFinset.filter fun v ↦ f v = i).card
          ≤ ∑ _ : Fin (k + 1), sSize := Finset.sum_le_sum fun i _ ↦ (hlt i).le
        _ = (k + 1) * sSize := by simp
    rw [← Set.ncard_eq_toFinset_card', hW] at hle
    nlinarith
  obtain ⟨i, hi⟩ := hex
  obtain ⟨Sfin, hSsub, hScard⟩ := Finset.exists_subset_card_eq hi
  refine ⟨i, Sfin, fun v hv ↦ (Set.mem_toFinset).mp (Finset.mem_filter.mp (hSsub hv)).1,
    by rwa [Set.ncard_coe_finset], fun v hv ↦ ?_⟩
  have hfv := (Finset.mem_filter.mp (hSsub hv)).2
  have hvA : v ∈ A' := hWA ((Set.mem_toFinset).mp (Finset.mem_filter.mp (hSsub hv)).1)
  simpa only [f, hvA, ↓reduceDIte] using hfv

private lemma domination_compl_ge [Finite V] {D : Digraph V} {W : Set V} {R : V → Set V}
    {kSub wSize kPrev : ℕ} (hWcard : W.ncard = wSize) (hR_card : ∀ v, (R v).ncard ≤ kSub)
    (hR_dom : ∀ v w, w ∈ D.nonNeighborSet v → w ∉ R v → ∃ u ∈ R v, D.Adj u w)
    (hdom : wSize * (kSub + 1) + kPrev ≤ D.outDominationNumber) :
    kPrev ≤
      (D.induce (D.setClosedOutNeighborSet W ∪ D.setNonNeighborSet W)ᶜ).outDominationNumber := by
  cases nonempty_fintype V; classical
  let U : Set V := (D.setClosedOutNeighborSet W ∪ D.setNonNeighborSet W)ᶜ
  obtain ⟨R₀', hR₀'dom, hR₀'card⟩ :=
    exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce U)
  let R₀ : Set V := Subtype.val '' R₀'
  let T : Set V := R₀ ∪ W ∪ ⋃ w ∈ W.toFinset, R w
  have hTdom : PaperLib.Digraph.IsDominatingSet D T := by
    intro v hvT
    by_cases hvU : v ∈ U
    · have hvR₀ : (⟨v, hvU⟩ : U) ∉ R₀' := fun h ↦ hvT (.inl (.inl ⟨⟨v, hvU⟩, h, rfl⟩))
      obtain ⟨u, hu, huv⟩ := hR₀'dom ⟨v, hvU⟩ hvR₀
      exact ⟨u.val, .inl (.inl ⟨u, hu, rfl⟩), induce_adj.mp huv⟩
    · rw [Set.mem_compl_iff, not_not] at hvU
      rcases hvU with hcl | hnn
      · rcases mem_setClosedOutNeighborSet_iff.mp hcl with hvW | ⟨w, hwW, hwv⟩
        · exact (hvT (.inl (.inr hvW))).elim
        · exact ⟨w, .inl (.inr hwW), hwv⟩
      · obtain ⟨w, hwW, hwnn⟩ := Set.mem_iUnion₂.mp hnn
        have hvRw : v ∉ R w := fun h ↦
          hvT (.inr (Set.mem_iUnion₂.mpr ⟨w, (Set.mem_toFinset).mpr hwW, h⟩))
        obtain ⟨u, hu, huv⟩ := hR_dom w v hwnn hvRw
        exact ⟨u, .inr (Set.mem_iUnion₂.mpr ⟨w, (Set.mem_toFinset).mpr hwW, hu⟩), huv⟩
  have h1 := Set.ncard_union_le (R₀ ∪ W) (⋃ w ∈ W.toFinset, R w)
  have h2 := Set.ncard_union_le R₀ W
  have h3 : (⋃ w ∈ W.toFinset, R w).ncard ≤ W.toFinset.card * kSub :=
    ncard_biUnion_le_mul W.toFinset R fun w _ ↦ hR_card w
  have hR₀c : R₀.ncard = (D.induce U).outDominationNumber :=
    (Set.ncard_image_of_injective _ Subtype.val_injective).trans hR₀'card
  have hWf : W.toFinset.card = wSize := by rw [← Set.ncard_eq_toFinset_card', hWcard]
  rw [hWf] at h3
  have hDle : D.outDominationNumber ≤ (R₀ ∪ W ∪ ⋃ w ∈ W.toFinset, R w).ncard :=
    outDominationNumber_le_of_isDominatingSet hTdom
  linarith

private lemma domination_sdiff_ge [Finite V] {D : Digraph V} {B W A S : Set V} {R : V → Set V}
    {kPrev lPrev kSub : ℕ} (hBdom : PaperLib.Digraph.IsDominatingSet D B)
    (hBcard : B.ncard = D.outDominationNumber)
    (hWB : W ⊆ B) (hSW : S ⊆ W) (hAne : A.Nonempty) (hAW : D.IsCompletePair A W)
    (hAcard : A.ncard ≤ lPrev) (hR_card : ∀ v, (R v).ncard ≤ kSub)
    (hR_dom : ∀ v w, w ∈ D.nonNeighborSet v → w ∉ R v → ∃ u ∈ R v, D.Adj u w)
    (hScard : S.ncard = kPrev + lPrev * (kSub + 1) + 1) :
    kPrev ≤ (D.induce (D.setOutNeighborSet S \
      (D.setOutNeighborSet A ∪ D.setNonNeighborSet A))).outDominationNumber := by
  cases nonempty_fintype V; classical
  let N' : Set V := D.setOutNeighborSet S \ (D.setOutNeighborSet A ∪ D.setNonNeighborSet A)
  by_contra hlt
  obtain ⟨S₁', hS₁'dom, hS₁'card⟩ :=
    exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce N')
  let S₁ : Set V := Subtype.val '' S₁'
  let B' : Set V := ((B \ S) ∪ A) ∪ (⋃ a ∈ A.toFinset, R a) ∪ S₁
  have hB'dom : PaperLib.Digraph.IsDominatingSet D B' := by
    intro v hvB'
    by_cases hvB : v ∈ B
    · by_cases hvS : v ∈ S
      · obtain ⟨a, ha⟩ := hAne
        exact ⟨a, .inl (.inl (.inr ha)), (@hAW.2 a ha v (hSW hvS)).1⟩
      · exact (hvB' (.inl (.inl (.inl ⟨hvB, hvS⟩)))).elim
    · obtain ⟨b, hbB, hbv⟩ := hBdom v hvB
      by_cases hbS : b ∈ S
      · by_cases hvOA : v ∈ D.setOutNeighborSet A
        · obtain ⟨a, haA, hav⟩ := mem_setOutNeighborSet_iff.mp hvOA
          exact ⟨a, .inl (.inl (.inr haA)), hav⟩
        · by_cases hvNA : v ∈ D.setNonNeighborSet A
          · obtain ⟨a, haA, hvnn⟩ := Set.mem_iUnion₂.mp hvNA
            have hvRa : v ∉ R a := fun h ↦
              hvB' (.inl (.inr (Set.mem_iUnion₂.mpr ⟨a, (Set.mem_toFinset).mpr haA, h⟩)))
            obtain ⟨u, hu, huv⟩ := hR_dom a v hvnn hvRa
            exact ⟨u, .inl (.inr (Set.mem_iUnion₂.mpr ⟨a, (Set.mem_toFinset).mpr haA, hu⟩)), huv⟩
          · have hvN' : v ∈ N' :=
              ⟨mem_setOutNeighborSet_iff.mpr ⟨b, hbS, hbv⟩, fun h ↦ h.elim hvOA hvNA⟩
            have hvS₁ : (⟨v, hvN'⟩ : N') ∉ S₁' := fun h ↦ hvB' (.inr ⟨⟨v, hvN'⟩, h, rfl⟩)
            obtain ⟨u, hu, huv⟩ := hS₁'dom ⟨v, hvN'⟩ hvS₁
            exact ⟨u.val, .inr ⟨u, hu, rfl⟩, induce_adj.mp huv⟩
      · exact ⟨b, .inl (.inl (.inl ⟨hbB, hbS⟩)), hbv⟩
  have hdiff : (B \ S).ncard + (kPrev + lPrev * (kSub + 1) + 1) = B.ncard := by
    rw [← hScard, ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset (hSW.trans hWB)]
  have hS₁c : S₁.ncard = (D.induce N').outDominationNumber :=
    (Set.ncard_image_of_injective _ Subtype.val_injective).trans hS₁'card
  have hU_card : (⋃ a ∈ A.toFinset, R a).ncard ≤ A.toFinset.card * kSub :=
    ncard_biUnion_le_mul A.toFinset R fun a _ ↦ hR_card a
  have hAc : A.toFinset.card ≤ lPrev := by rw [← Set.ncard_eq_toFinset_card']; exact hAcard
  have h1 := Set.ncard_union_le (((B \ S) ∪ A) ∪ ⋃ a ∈ A.toFinset, R a) S₁
  have h2 := Set.ncard_union_le ((B \ S) ∪ A) (⋃ a ∈ A.toFinset, R a)
  have h3 := Set.ncard_union_le (B \ S) A
  have hmul : A.toFinset.card * kSub ≤ lPrev * kSub := Nat.mul_le_mul_right kSub hAc
  have hNlt : (D.induce N').outDominationNumber < kPrev := Nat.lt_of_not_le hlt
  have hmin : B.ncard ≤ B'.ncard := hBcard ▸ outDominationNumber_le_of_isDominatingSet hB'dom
  linarith

private lemma chromaticNumber_clusterUnion_ge [Finite V] {D : Digraph V} (hD : D.IsOriented)
    {A W A'set : Set V} {k sSize : ℕ} (hs : 1 ≤ sSize) (hWcard : W.ncard = (k + 2) * sSize)
    (hAA' : A ⊆ A'set) (hWA' : W ⊆ A'set) (hAW : D.IsCompletePair A W)
    (hAchi : ((k + 1 : ℕ) : ℕ∞) ≤ (D.induce A).echromaticNumber)
    (hAS : ∀ S ⊆ W, S.ncard = sSize → ∃ T ⊆ A'set,
      T ⊆ D.setOutNeighborSet S \ (D.setOutNeighborSet A ∪ D.setNonNeighborSet A) ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ (D.induce T).echromaticNumber) :
    k + 2 ≤ (D.induce A'set).chromaticNumber := by
  by_contra hlt
  obtain ⟨c, hc⟩ :=
    (chromaticNumber_le_iff_acyclicColorable (hD.isLoopless.induce A'set) (n := k + 1)).mp
      (by omega)
  obtain ⟨i, S, hSW, hScard, hScol⟩ := exists_monochromatic_subset hWA' hs hWcard c
  obtain ⟨T, hTA', hTsub, hTchi⟩ := hAS S hSW hScard
  obtain ⟨⟨u, huA⟩, hcu⟩ := exists_color_mem_of_le_echromaticNumber hAA' hc hAchi i
  obtain ⟨⟨w, hwT⟩, hcw⟩ := exists_color_mem_of_le_echromaticNumber hTA' hc hTchi i
  obtain ⟨v, hvS, hvw⟩ := mem_setOutNeighborSet_iff.mp (hTsub hwT).1
  have huv : D.Adj u v := (@hAW.2 u huA v (hSW hvS)).1
  have hwu : D.Adj w u :=
    (@(isCompletePair_of_sdiff_out_nonNeighbor hAW hSW hTsub).2 w hwT u huA).1
  have hcv : c ⟨v, hWA' (hSW hvS)⟩ = i := hScol v hvS
  have h1 : ((D.induce A'set).induce (c ⁻¹' {i})).Adj
      ⟨⟨u, hAA' huA⟩, hcu⟩ ⟨⟨v, hWA' (hSW hvS)⟩, hcv⟩ := by simpa [induce_adj] using huv
  have h2 : ((D.induce A'set).induce (c ⁻¹' {i})).Adj
      ⟨⟨v, hWA' (hSW hvS)⟩, hcv⟩ ⟨⟨w, hTA' hwT⟩, hcw⟩ := by simpa [induce_adj] using hvw
  have h3 : ((D.induce A'set).induce (c ⁻¹' {i})).Adj
      ⟨⟨w, hTA' hwT⟩, hcw⟩ ⟨⟨u, hAA' huA⟩, hcu⟩ := by simpa [induce_adj] using hwu
  exact hc i ⟨⟨u, hAA' huA⟩, hcu⟩ (((TransGen.single h1).tail h2).tail h3)

private lemma exists_isCluster_of_outDominationNumber_ge_aux :
    ∀ (α k : ℕ) {V : Type*} [Finite V] {D : Digraph V},
      D.IsOriented → D.indepNum ≤ α → domClusterK α k ≤ D.outDominationNumber →
      ∃ C : Set V, D.IsCluster k (domClusterL α k) C := by
  intro α
  induction α with
  | zero =>
    intro k V _ D _ hα hdom
    have : IsEmpty V := isEmpty_of_indepNum_eq_zero (Nat.eq_zero_of_le_zero hα)
    have h0 : D.outDominationNumber = 0 := (outDominationNumber_eq_zero_iff D).mpr ‹_›
    rw [domClusterK_zero_left, h0] at hdom; omega
  | succ α ihα =>
    intro k
    induction k with
    | zero =>
      intro V _ D _ _ _
      exact ⟨∅, by simp [isCluster_iff, isStronglyConnected_of_subsingleton]⟩
    | succ k ihk =>
      cases k with
      | zero =>
        intro V _ D hD _ hdom
        rw [domClusterK_succ_one] at hdom
        have hne : Nonempty V := by
          by_contra h; rw [not_nonempty_iff] at h
          have := (outDominationNumber_eq_zero_iff D).mpr h; omega
        obtain ⟨v⟩ := hne
        refine ⟨{v}, ?_⟩
        rw [domClusterL_succ_one, isCluster_iff_chromaticNumber hD.isLoopless]
        refine ⟨?_, by simp, isStronglyConnected_of_subsingleton _⟩
        have ha : (D.induce ({v} : Set V)).IsAcyclic := by
          intro x hx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
          have hx' : x.val = v := x.property; have hy' : y.val = v := y.property
          have hxy' : D.Adj x.val y.val := induce_adj.mp hxy
          rw [hx', hy'] at hxy'; exact hD.isLoopless.not_adj_self v hxy'
        have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
        rw [ha.chromaticNumber_eq_one]
      | succ k =>
        intro V _ D hD hα hdom
        cases nonempty_fintype V; classical
        let kPrev := domClusterK (α + 1) (k + 1)
        let lPrev := domClusterL (α + 1) (k + 1)
        let kSub := domClusterK α (k + 2)
        let lSub := domClusterL α (k + 2)
        let sSize := kPrev + lPrev * (kSub + 1) + 1
        let wSize := (k + 2) * sSize
        have hKeq : domClusterK (α + 1) (k + 2) = wSize * (kSub + 1) + kPrev :=
          domClusterK_succ_add_two α k
        have hLeq : domClusterL (α + 1) (k + 2) =
            max lSub (lPrev + wSize + lPrev * wSize.choose sSize) :=
          domClusterL_succ_add_two α k
        by_cases hsub : ∃ C : Set V, D.IsCluster (k + 2) lSub C
        · obtain ⟨C, hC⟩ := hsub; exact ⟨C, hC.mono le_rfl (hLeq ▸ le_max_left _ _)⟩
        · have hR_ex : ∀ v : V, ∃ R ⊆ D.nonNeighborSet v, R.ncard ≤ kSub ∧
              ∀ w ∈ D.nonNeighborSet v, w ∉ R → ∃ u ∈ R, D.Adj u w := by
            intro v
            have hαv : (D.induce (D.nonNeighborSet v)).indepNum ≤ α :=
              (indepNum_induce_nonNeighborSet_le_sub_one D v).trans (Nat.sub_le_of_le_add hα)
            have hdom_lt : (D.induce (D.nonNeighborSet v)).outDominationNumber < kSub := by
              by_contra hge
              obtain ⟨C', hC'⟩ := ihα (k + 2) (hD.induce _) hαv (Nat.le_of_not_lt hge)
              exact hsub ⟨Subtype.val '' C', hC'.induce_image⟩
            obtain ⟨R', hR'dom, hR'card⟩ :=
              exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce (D.nonNeighborSet v))
            refine ⟨Subtype.val '' R', fun _ ⟨x, _, h⟩ ↦ h ▸ x.property,
              (Set.ncard_image_of_injective _ Subtype.val_injective).trans_le
                (hR'card ▸ hdom_lt.le), fun w hw hwR ↦ ?_⟩
            obtain ⟨u, hu, huw⟩ := hR'dom ⟨w, hw⟩ fun h ↦ hwR ⟨⟨w, hw⟩, h, rfl⟩
            exact ⟨u.val, ⟨u, hu, rfl⟩, induce_adj.mp huw⟩
          choose R _ hR_card hR_dom using hR_ex
          obtain ⟨B, hBdom, hBcard⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
          have hw_le_B : wSize ≤ B.ncard := by rw [hBcard]; rw [hKeq] at hdom; nlinarith
          obtain ⟨W, hWB, hWcard⟩ := exists_subset_ncard_eq_of_le_ncard hw_le_B
          let U : Set V := (D.setClosedOutNeighborSet W ∪ D.setNonNeighborSet W)ᶜ
          have hU_dom : kPrev ≤ (D.induce U).outDominationNumber :=
            domination_compl_ge hWcard hR_card hR_dom (hKeq ▸ hdom)
          obtain ⟨A', hA'cl⟩ := ihk (hD.induce U) ((indepNum_induce_le D U).trans hα) hU_dom
          let A : Set V := Subtype.val '' A'
          have hAcl : D.IsCluster (k + 1) lPrev A := hA'cl.induce_image
          have hAne : A.Nonempty := hAcl.nonempty_of_pos (Nat.succ_pos k)
          have hAW : D.IsCompletePair A W :=
            isCompletePair_of_compl_closedOut_nonNeighbor (fun _ ⟨x, _, h⟩ ↦ h ▸ x.property)
          let Sfam : Finset (Finset V) := W.toFinset.powersetCard sSize
          have hAS_ex : ∀ S : Sfam, ∃ AS ⊆ D.setOutNeighborSet (S.val : Set V) \
              (D.setOutNeighborSet A ∪ D.setNonNeighborSet A), D.IsCluster (k + 1) lPrev AS := by
            intro S
            have hSW : (S.val : Set V) ⊆ W := fun v hv ↦
              (Set.mem_toFinset).mp ((Finset.mem_powersetCard.mp S.property).1 hv)
            have hScard : (S.val : Set V).ncard = sSize := by
              rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp S.property).2
            let N' : Set V := D.setOutNeighborSet (S.val : Set V) \
              (D.setOutNeighborSet A ∪ D.setNonNeighborSet A)
            have hN'dom : kPrev ≤ (D.induce N').outDominationNumber :=
              domination_sdiff_ge hBdom hBcard hWB hSW hAne hAW hAcl.2.2.1 hR_card hR_dom hScard
            obtain ⟨C', hC'⟩ := ihk (hD.induce N') ((indepNum_induce_le D N').trans hα) hN'dom
            exact ⟨Subtype.val '' C', fun _ ⟨x, _, h⟩ ↦ h ▸ x.property, hC'.induce_image⟩
          choose AS hAS_sub hAS_cl using hAS_ex
          let A'set : Set V := A ∪ W ∪ ⋃ S ∈ (Finset.univ : Finset Sfam), AS S
          have hA'card : A'set.ncard ≤ domClusterL (α + 1) (k + 2) := by
            have h1 := Set.ncard_union_le (A ∪ W) (⋃ S ∈ (Finset.univ : Finset Sfam), AS S)
            have h2 := Set.ncard_union_le A W
            have h3 : (⋃ S ∈ (Finset.univ : Finset Sfam), AS S).ncard ≤
                (Finset.univ : Finset Sfam).card * lPrev :=
              ncard_biUnion_le_mul Finset.univ AS fun S _ ↦ (hAS_cl S).2.2.1
            have hSf : (Finset.univ : Finset Sfam).card = wSize.choose sSize := by
              rw [Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
                ← Set.ncard_eq_toFinset_card', hWcard]
            have hA1 : A.ncard ≤ lPrev := hAcl.2.2.1
            rw [hSf, Nat.mul_comm] at h3
            exact (by linarith : A'set.ncard ≤ lPrev + wSize + lPrev * wSize.choose sSize).trans
              (hLeq ▸ le_max_right _ _)
          have hA'chi : k + 2 ≤ (D.induce A'set).chromaticNumber := by
            refine chromaticNumber_clusterUnion_ge hD (by omega) hWcard
              (Set.subset_union_left.trans Set.subset_union_left)
              (Set.subset_union_right.trans Set.subset_union_left) hAW hAcl.1 fun S hSW hSc ↦ ?_
            have hSmem : S.toFinset ∈ Sfam := Finset.mem_powersetCard.mpr
              ⟨fun v hv ↦ (Set.mem_toFinset).mpr (hSW ((Set.mem_toFinset).mp hv)),
                by rw [← Set.ncard_eq_toFinset_card', hSc]⟩
            let Skey : Sfam := ⟨S.toFinset, hSmem⟩
            exact ⟨AS Skey,
              (Set.subset_biUnion_of_mem (Finset.mem_univ Skey)).trans Set.subset_union_right,
              Set.coe_toFinset S ▸ hAS_sub Skey, (hAS_cl Skey).1⟩
          have hA'ne : A'set.Nonempty :=
            hAne.mono (Set.subset_union_left.trans Set.subset_union_left)
          obtain ⟨C, hCA', -, hCsc, hCchi⟩ :=
            exists_subset_isStronglyConnected_chromaticNumber_eq hD.isLoopless hA'ne
          refine ⟨C, (isCluster_iff_chromaticNumber hD.isLoopless).mpr
            ⟨hCchi.symm ▸ hA'chi, (Set.ncard_le_ncard hCA' (Set.toFinite _)).trans hA'card, hCsc⟩⟩

/-- **Oriented-graph domination–cluster theorem (Harutyunyan–Le–Thomassé–Wu /
Klingelhoefer–Newman)**: every finite oriented digraph `D` with independence number at most `α`
and out-domination number at least `domClusterK α k` contains a `(k, domClusterL α k)`-cluster. -/
theorem exists_isCluster_of_outDominationNumber_ge [Finite V] {D : Digraph V} {α k : ℕ}
    (hD : D.IsOriented) (hα : D.indepNum ≤ α) (hdom : domClusterK α k ≤ D.outDominationNumber) :
    ∃ C : Set V, D.IsCluster k (domClusterL α k) C :=
  exists_isCluster_of_outDominationNumber_ge_aux α k hD hα hdom

/-- **`[Fintype V]` domination–cluster theorem**: every finite oriented digraph `D` with
independence number at most `α` and `domClusterK α k ≤ PaperLib.Digraph.dominationNumber D`
contains a `(k, domClusterL α k)`-cluster. -/
theorem exists_isCluster_of_dominationNumber_ge [Fintype V] {D : Digraph V} {α k : ℕ}
    (hD : D.IsOriented) (hα : D.indepNum ≤ α)
    (hdom : domClusterK α k ≤ PaperLib.Digraph.dominationNumber D) :
    ∃ C : Set V, D.IsCluster k (domClusterL α k) C :=
  exists_isCluster_of_outDominationNumber_ge hD hα
    (by rwa [outDominationNumber_eq_dominationNumber])

/-- **Two-sided domination–absorption dichotomy for oriented graphs**: every finite oriented
digraph `D` with independence number at most `α` either admits a vertex set `U` that is both
dominating and absorbing of size `< 2 * domClusterK α k`, or contains a
`(k, domClusterL α k)`-cluster. -/
theorem exists_dom_absorb_or_isCluster [Finite V] {D : Digraph V} {α k : ℕ}
    (hD : D.IsOriented) (hα : D.indepNum ≤ α) :
    (∃ U : Set V, PaperLib.Digraph.IsDominatingSet D U ∧ D.IsAbsorbingSet U ∧
      U.ncard < 2 * domClusterK α k) ∨
      ∃ C : Set V, D.IsCluster k (domClusterL α k) C := by
  by_cases hcl : ∃ C : Set V, D.IsCluster k (domClusterL α k) C
  · exact .inr hcl
  · left
    have hdom_lt : D.outDominationNumber < domClusterK α k := by
      by_contra hge
      exact hcl (exists_isCluster_of_outDominationNumber_ge hD hα (Nat.le_of_not_lt hge))
    have habs_lt : D.absorbingNumber < domClusterK α k := by
      by_contra hge
      have hrev_cl := exists_isCluster_of_outDominationNumber_ge (isOriented_reverse_iff.mpr hD)
        (by simpa using hα) (Nat.le_of_not_lt hge)
      obtain ⟨C, hC⟩ := hrev_cl
      exact hcl ⟨C, isCluster_reverse_iff.mp hC⟩
    obtain ⟨S, hS, hSc⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
    obtain ⟨T, hT, hTc⟩ := exists_isAbsorbingSet_ncard_eq_absorbingNumber D
    refine ⟨S ∪ T, hS.mono Set.subset_union_left, hT.mono Set.subset_union_right, ?_⟩
    have hu := Set.ncard_union_le S T
    omega

/-- **Exact-size tournament domination–chromatic theorem (`[Finite V]`)**: for every `k : ℕ`, any
finite tournament `D` with out-domination number at least `max (domClusterK 1 k) (domClusterL 1 k)`
contains a vertex subset `S` of exact cardinality `domClusterL 1 k` with
`k ≤ (D.induce S).chromaticNumber`. -/
theorem IsTournament.exists_subset_ncard_eq_of_outDominationNumber_ge [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (k : ℕ)
    (hdom : max (domClusterK 1 k) (domClusterL 1 k) ≤ D.outDominationNumber) :
    ∃ S : Set V, S.ncard = domClusterL 1 k ∧ k ≤ (D.induce S).chromaticNumber := by
  classical
  obtain ⟨C, hC⟩ := exists_isCluster_of_outDominationNumber_ge hD.isOriented hD.indepNum_le_one
    ((le_max_left _ _).trans hdom)
  rw [isCluster_iff_chromaticNumber hD.isLoopless] at hC
  have hl_le : domClusterL 1 k ≤ Nat.card V :=
    ((le_max_right _ _).trans hdom).trans D.outDominationNumber_le_card
  have hrem : domClusterL 1 k - C.ncard ≤ Cᶜ.ncard := by
    have hsum : C.ncard + Cᶜ.ncard = Nat.card V := by
      rw [← Set.ncard_univ]; simpa using Set.ncard_add_ncard_compl C
    omega
  obtain ⟨P, hPC, hPcard⟩ := exists_subset_ncard_eq_of_le_ncard hrem
  have hdisj : Disjoint C P := (disjoint_compl_right : Disjoint C Cᶜ).mono_right hPC
  refine ⟨C ∪ P, ?_, hC.1.trans (chromaticNumber_induce_mono hD.isLoopless Set.subset_union_left)⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite C) (Set.toFinite P), hPcard]; omega

/-- **Exact-size tournament domination–chromatic theorem (`[Fintype V]`)**: for every `k : ℕ`, any
finite tournament `D` with `max (domClusterK 1 k) (domClusterL 1 k) ≤
PaperLib.Digraph.dominationNumber D` contains a vertex subset `S` of exact cardinality
`domClusterL 1 k` with `k ≤ (D.induce S).chromaticNumber`. -/
theorem IsTournament.exists_subset_ncard_eq_of_dominationNumber_ge [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (k : ℕ)
    (hdom : max (domClusterK 1 k) (domClusterL 1 k) ≤ PaperLib.Digraph.dominationNumber D) :
    ∃ S : Set V, S.ncard = domClusterL 1 k ∧ k ≤ (D.induce S).chromaticNumber :=
  hD.exists_subset_ncard_eq_of_outDominationNumber_ge k
    (by rwa [outDominationNumber_eq_dominationNumber])

/-- **Tournament two-sided domination–absorption dichotomy**: every finite tournament `D` either
admits a vertex set `U` that is both dominating and absorbing of size `< 2 * domClusterK 1 k`, or
contains a `(k, domClusterL 1 k)`-cluster. -/
theorem IsTournament.exists_dom_absorb_or_isCluster [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (k : ℕ) :
    (∃ U : Set V, PaperLib.Digraph.IsDominatingSet D U ∧ D.IsAbsorbingSet U ∧
      U.ncard < 2 * domClusterK 1 k) ∨
      ∃ C : Set V, D.IsCluster k (domClusterL 1 k) C :=
  Digraph.exists_dom_absorb_or_isCluster hD.isOriented hD.indepNum_le_one

end Clusters

section Witnesses

/-- Nontrivial positive and negative witnesses on `Fin 3` for dominating sets, out-domination and
absorbing numbers, and `(2, 3)`-clusters using `cycTournamentFinThree` and
`ofLinearOrder (Fin 3)`. -/
theorem exists_fin_three_domination_and_cluster_witnesses :
    cycTournamentFinThree.outDominationNumber = 2 ∧
      cycTournamentFinThree.absorbingNumber = 2 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDominationNumber = 1 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).absorbingNumber = 1 ∧
      cycTournamentFinThree.IsCluster 2 3 Set.univ ∧
      ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsCluster 2 3 Set.univ := by
  have hcyc_dom : cycTournamentFinThree.outDominationNumber = 2 := by
    rw [outDominationNumber_eq_dominationNumber,
      PaperLib.Digraph.dominationNumber_cycTournamentFinThree]
  have hrev_iso : cycTournamentFinThree.reverse.Iso cycTournamentFinThree :=
    { toFun := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
      invFun := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, reverse_adj]; fin_cases a <;> fin_cases b <;> decide }
  have hcyc_abs : cycTournamentFinThree.absorbingNumber = 2 :=
    hrev_iso.outDominationNumber_eq.trans hcyc_dom
  let L := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hL_dom : L.outDominationNumber = 1 := by
    rw [outDominationNumber_eq_dominationNumber]
    exact PaperLib.Digraph.dominationNumber_ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hL_abs : L.absorbingNumber = 1 := by
    refine le_antisymm ?_ (one_le_outDominationNumber_of_nonempty L.reverse)
    refine (outDominationNumber_le_of_isDominatingSet (D := L.reverse) (S := ({2} : Set (Fin 3)))
      ?_).trans_eq (Set.ncard_singleton 2)
    intro v hv; fin_cases v
    · exact ⟨2, rfl, by simp [L]⟩
    · exact ⟨2, rfl, by simp [L]⟩
    · exact (hv rfl).elim
  have h_univ_iso : ∀ D : Digraph (Fin 3), (D.induce Set.univ).Iso D := fun D ↦
    { toEquiv := Equiv.Set.univ (Fin 3), map_rel_iff' := by simp [induce_adj] }
  refine ⟨hcyc_dom, hcyc_abs, hL_dom, hL_abs, ?_, ?_⟩
  · rw [isCluster_iff_chromaticNumber isTournament_cycTournamentFinThree.isLoopless]
    refine ⟨by rw [(h_univ_iso _).chromaticNumber_eq, chromaticNumber_cycTournamentFinThree],
      by simp, (h_univ_iso _).isStronglyConnected_iff.mpr
        (isStronglyConnected_iff_quiver.mpr isStronglyConnected_cycTournamentFinThree)⟩
  · rw [isCluster_iff_chromaticNumber (isTournament_ofLinearOrder _).isLoopless]
    rintro ⟨hchi, -, -⟩
    rw [(h_univ_iso _).chromaticNumber_eq,
      (isTournament_ofLinearOrder _).chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]
      at hchi
    omega

end Witnesses

end Digraph
