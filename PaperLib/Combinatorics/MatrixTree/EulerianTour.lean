/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed

/-!
# Balanced Directed Multigraphs, Out-Arborescences, and Eulerian Tours

Develops arc reversal (`DirectedMultigraph.op`), rooted out-arborescences
(`DirectedMultigraph.IsOutTree`) and their duality and tree characterizations, balanced
directed multigraphs (`DirectedMultigraph.IsTGraph`), anchored Eulerian tours
(`DirectedMultigraph.IsAnchoredEulerianTour`), tour arrival and departure lists
(`DirectedMultigraph.tourArrivalList`, `DirectedMultigraph.tourDepartureList`), local arrival
assignments (`DirectedMultigraph.IsArrivalAssignment`), first-arrival edge sets
(`DirectedMultigraph.firstArrivalTreeEdges`), and the van Aardenne-Ehrenfest–de Bruijn
correspondence between anchored Eulerian tours and rooted out-arborescences equipped with local
arrival orderings (`DirectedMultigraph.isOutTree_firstArrivalTreeEdges_of_tour`,
`DirectedMultigraph.existsUnique_anchoredEulerianTour_of_isOutTree`,
`DirectedMultigraph.exists_anchoredEulerianTour_arrivalList_iff`).

## Main declarations

- `DirectedMultigraph.op`, `DirectedMultigraph.inEdges_op`,
  `DirectedMultigraph.outEdges_op`, `DirectedMultigraph.indeg_op`,
  `DirectedMultigraph.outdeg_op`, `DirectedMultigraph.restrictGraph_op`,
  `DirectedMultigraph.reachesIn_op`
- `DirectedMultigraph.IsOutTree`, `DirectedMultigraph.isOutTree_iff_op`,
  `DirectedMultigraph.isOutTree_iff_isTree_and_indeg`,
  `DirectedMultigraph.isOutTree_iff_isTree_and_reaches`,
  `DirectedMultigraph.isOutTree_iff_no_cycle`,
  `DirectedMultigraph.isOutTree_iff_card_and_reaches`,
  `DirectedMultigraph.IsOutTree.card_eq_card_sub_one`
- `DirectedMultigraph.IsTGraph`, `DirectedMultigraph.isTGraph_iff_indeg_eq_outdeg`,
  `DirectedMultigraph.IsAnchoredEulerianTour`,
  `DirectedMultigraph.IsAnchoredEulerianTour.isTGraph`,
  `DirectedMultigraph.tourArrivalList`, `DirectedMultigraph.tourDepartureList`,
  `DirectedMultigraph.IsAnchoredEulerianTour.eq_of_tourArrivalList_eq`
- `DirectedMultigraph.IsArrivalAssignment`, `DirectedMultigraph.firstArrivalTreeEdges`,
  `DirectedMultigraph.mem_firstArrivalTreeEdges`,
  `DirectedMultigraph.isOutTree_firstArrivalTreeEdges_of_tour`,
  `DirectedMultigraph.existsUnique_anchoredEulerianTour_of_isOutTree`,
  `DirectedMultigraph.isOutTree_firstArrivalTreeEdges_iff_isTree`,
  `DirectedMultigraph.exists_anchoredEulerianTour_arrivalList_iff`,
  `DirectedMultigraph.exists_anchoredEulerianTour_arrivalList_iff_isTree`

## References

* Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*, arXiv:2208.09310 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Graph

namespace DirectedMultigraph

/-! ### Arc Reversal and Rooted Out-Arborescences -/

section OutArborescence

variable {V E : Type*}

/-- The arc-reversed directed multigraph obtained by interchanging source and target maps. -/
@[expose] def op (G : DirectedMultigraph V E) : DirectedMultigraph V E := ⟨G.tgt, G.src⟩

/-- Definitional expansion of `DirectedMultigraph.op`. -/
theorem op_def (G : DirectedMultigraph V E) : G.op = ⟨G.tgt, G.src⟩ := rfl

@[simp, grind =] theorem op_src (G : DirectedMultigraph V E) : G.op.src = G.tgt := rfl

@[simp, grind =] theorem op_tgt (G : DirectedMultigraph V E) : G.op.tgt = G.src := rfl

@[simp, grind =] theorem op_op (G : DirectedMultigraph V E) : G.op.op = G := rfl

@[grind =] theorem isLoop_op (G : DirectedMultigraph V E) (e : E) :
    G.op.IsLoop e ↔ G.IsLoop e := by simp [eq_comm]

@[simp, grind =] theorem isLoopless_op (G : DirectedMultigraph V E) :
    G.op.IsLoopless ↔ G.IsLoopless := by simp only [isLoopless_iff, isLoop_op]

@[simp, grind =]
theorem inEdges_op [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.op.inEdges v = G.outEdges v := by ext e; simp

@[simp, grind =]
theorem outEdges_op [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.op.outEdges v = G.inEdges v := by ext e; simp

@[simp, grind =]
theorem indeg_op [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.op.indeg v = G.outdeg v := by rw [indeg_def, outdeg_def, inEdges_op]

@[simp, grind =]
theorem outdeg_op [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.op.outdeg v = G.indeg v := by rw [outdeg_def, indeg_def, outEdges_op]

@[simp, grind =] theorem toGraph_op (G : DirectedMultigraph V E) :
    G.op.toGraph = G.toGraph := Graph.ext (by simp) fun _ _ _ ↦ by simp [and_comm, or_comm]

@[simp, grind =] theorem restrictGraph_op (G : DirectedMultigraph V E) (T : Finset E) :
    G.op.restrictGraph T = G.restrictGraph T :=
  Graph.ext (by simp) fun _ _ _ ↦ by simp [and_comm, or_comm]

private theorem reachesIn_op_imp {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (h : G.ReachesIn T u v) : G.op.ReachesIn T v u := by
  rw [reachesIn_def] at h
  induction h with
  | refl => exact ReachesIn.refl G.op T u
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, he, hs, ht⟩
    have hstep : G.op.ReachesIn T c b := by
      simpa [hs, ht] using ReachesIn.single (G := G.op) he
    exact hstep.trans ih

@[simp, grind =] theorem reachesIn_op (G : DirectedMultigraph V E) (T : Finset E) (u v : V) :
    G.op.ReachesIn T u v ↔ G.ReachesIn T v u :=
  ⟨fun h ↦ by simpa using reachesIn_op_imp h, reachesIn_op_imp⟩

/-- An edge finset `T` is an `r`-rooted out-arborescence of `G` if `r` has no incoming edges in
`T`, every non-root vertex `v ≠ r` has a unique incoming edge in `T`, and `r` reaches every vertex
along `T`. -/
@[expose] def IsOutTree (G : DirectedMultigraph V E) (r : V) (T : Finset E) : Prop :=
  (∀ e ∈ T, G.tgt e ≠ r) ∧ (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧ ∀ v : V, G.ReachesIn T r v

/-- Definitional expansion of `DirectedMultigraph.IsOutTree`. -/
theorem isOutTree_def (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutTree r T ↔ (∀ e ∈ T, G.tgt e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧ ∀ v : V, G.ReachesIn T r v := Iff.rfl

/-- An edge finset `T` is an `r`-rooted out-arborescence of `G` if and only if it is an `r`-rooted
in-arborescence of the arc-reversed multigraph `G.op`. -/
theorem isOutTree_iff_op (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) : G.IsOutTree r T ↔ G.op.IsInArborescence r T := by
  simp only [isOutTree_def, isInArborescence_def, op_src, reachesIn_op]

/-- An edge finset `T` is an `r`-rooted out-arborescence of `G` if and only if its underlying
undirected multigraph `G.restrictGraph T` is a tree, `r` has no incoming edges in `T`, and every
vertex `v ≠ r` has a unique incoming edge in `T`. -/
theorem isOutTree_iff_isTree_and_indeg (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutTree r T ↔ (G.restrictGraph T).IsTree ∧ (∀ e ∈ T, G.tgt e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) := by
  rw [isOutTree_iff_op, isInArborescence_iff_isTree_and_outdeg,
    restrictGraph_op, op_src]

/-- An edge finset `T` is an `r`-rooted out-arborescence of `G` if and only if its underlying
undirected multigraph `G.restrictGraph T` is a tree and `r` reaches every vertex along `T`. -/
theorem isOutTree_iff_isTree_and_reaches (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutTree r T ↔ (G.restrictGraph T).IsTree ∧ ∀ v : V, G.ReachesIn T r v := by
  simp only [isOutTree_iff_op, isInArborescence_iff_isTree_and_reaches,
    restrictGraph_op, reachesIn_op]

private theorem transGen_swap_imp {R : V → V → Prop} {u v : V}
    (h : Relation.TransGen R u v) : Relation.TransGen (fun x y ↦ R y x) v u := by
  induction h with
  | single hstep => exact Relation.TransGen.single hstep
  | tail _ hbc ih => exact Relation.TransGen.head hbc ih

/-- An edge finset `T` with in-degree `0` at `r` and `1` away from `r` is an `r`-rooted
out-arborescence of `G` if and only if `T` contains no directed cycle. -/
theorem isOutTree_iff_no_cycle (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutTree r T ↔ (∀ e ∈ T, G.tgt e ≠ r) ∧ (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v v := by
  rw [isOutTree_iff_op, isInArborescence_iff_no_cycle, op_src, op_tgt]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun v ↦ not_congr ?_))
  exact ⟨fun h ↦ by simpa [and_comm] using transGen_swap_imp h,
    fun h ↦ by simpa [and_comm] using transGen_swap_imp h⟩

/-- Every `r`-rooted out-arborescence on a finite vertex type has `|V| - 1` edges. -/
theorem IsOutTree.card_eq_card_sub_one [Fintype V] {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsOutTree r T) : T.card + 1 = Fintype.card V :=
  ((G.isOutTree_iff_op r T).mp hT).card_eq_card_sub_one

/-- On a finite vertex type, `T` is an `r`-rooted out-arborescence of `G` if and only if
`T.card + 1 = Fintype.card V` and `r` reaches every vertex along `T`. -/
theorem isOutTree_iff_card_and_reaches [Fintype V] (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutTree r T ↔ T.card + 1 = Fintype.card V ∧ ∀ v : V, G.ReachesIn T r v := by
  simp only [isOutTree_iff_op, isInArborescence_iff_card_and_reaches,
    reachesIn_op]

end OutArborescence

/-! ### Balanced Directed Multigraphs, Anchored Eulerian Tours, and Tour Lists -/

section EulerianTour

variable {V E : Type*}

/-- A directed multigraph is balanced (a `T`-graph) if at every vertex the incoming and outgoing
edge fibers have equal cardinality (`Nonempty ({e // tgt e = v} ≃ {e // src e = v})`). -/
@[expose] def IsTGraph (G : DirectedMultigraph V E) : Prop :=
  ∀ v : V, Nonempty ({e : E // G.tgt e = v} ≃ {e : E // G.src e = v})

/-- Definitional expansion of `DirectedMultigraph.IsTGraph`. -/
theorem isTGraph_def (G : DirectedMultigraph V E) :
    G.IsTGraph ↔ ∀ v : V, Nonempty ({e : E // G.tgt e = v} ≃ {e : E // G.src e = v}) :=
  Iff.rfl

/-- On a finite edge type, `G` is balanced if and only if `G.indeg v = G.outdeg v` at every
vertex `v`. -/
theorem isTGraph_iff_indeg_eq_outdeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    G.IsTGraph ↔ ∀ v : V, G.indeg v = G.outdeg v := by
  rw [isTGraph_def]
  refine forall_congr' fun v ↦ ?_
  rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype, indeg_def, inEdges_def,
    outdeg_def, outEdges_def]

/-- Arc reversal preserves degree balance. -/
theorem isTGraph_op (G : DirectedMultigraph V E) : G.op.IsTGraph ↔ G.IsTGraph := by
  simp only [isTGraph_def, op_src, op_tgt]
  exact forall_congr' fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- A sequence `tour : Fin m → E` is an `r`-anchored Eulerian tour of `G` if `tour` is a bijection
onto `E`, starts and ends at `r` whenever `0 < m`, and satisfies the consecutive head-to-tail
condition `G.tgt (tour i) = G.src (tour (i + 1))`. -/
@[expose] def IsAnchoredEulerianTour (G : DirectedMultigraph V E) (r : V) {m : ℕ}
    (tour : Fin m → E) : Prop :=
  Function.Bijective tour ∧
    ((hm : 0 < m) → G.src (tour ⟨0, hm⟩) = r ∧
      G.tgt (tour ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = r) ∧
    ∀ i : ℕ, (hi : i + 1 < m) →
      G.tgt (tour ⟨i, Nat.lt_of_succ_lt hi⟩) = G.src (tour ⟨i + 1, hi⟩)

/-- Definitional expansion of `DirectedMultigraph.IsAnchoredEulerianTour`. -/
theorem isAnchoredEulerianTour_def (G : DirectedMultigraph V E) (r : V) {m : ℕ}
    (tour : Fin m → E) :
    G.IsAnchoredEulerianTour r tour ↔ Function.Bijective tour ∧
      ((hm : 0 < m) → G.src (tour ⟨0, hm⟩) = r ∧
        G.tgt (tour ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = r) ∧
      ∀ i : ℕ, (hi : i + 1 < m) →
        G.tgt (tour ⟨i, Nat.lt_of_succ_lt hi⟩) = G.src (tour ⟨i + 1, hi⟩) := Iff.rfl

/-- An anchored Eulerian tour is bijective onto `E`. -/
theorem IsAnchoredEulerianTour.bijective {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) : Function.Bijective tour := h.1

/-- The length of an anchored Eulerian tour on a finite edge type equals `Fintype.card E`. -/
theorem IsAnchoredEulerianTour.card_eq [Fintype E] {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) : m = Fintype.card E := by
  simpa using Fintype.card_of_bijective h.1

/-- A nonempty `r`-anchored Eulerian tour starts at `r`. -/
theorem IsAnchoredEulerianTour.src_zero {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) (hm : 0 < m) :
    G.src (tour ⟨0, hm⟩) = r := (h.2.1 hm).1

/-- A nonempty `r`-anchored Eulerian tour ends at `r`. -/
theorem IsAnchoredEulerianTour.tgt_last {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) (hm : 0 < m) :
    G.tgt (tour ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = r := (h.2.1 hm).2

/-- Consecutive edges in an anchored Eulerian tour satisfy `tgt (tour i) = src (tour (i + 1))`. -/
theorem IsAnchoredEulerianTour.tgt_eq_src_succ {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) {i : ℕ} (hi : i + 1 < m) :
    G.tgt (tour ⟨i, Nat.lt_of_succ_lt hi⟩) = G.src (tour ⟨i + 1, hi⟩) := h.2.2 i hi

/-- Every directed multigraph that admits an anchored Eulerian tour is balanced. -/
theorem IsAnchoredEulerianTour.isTGraph {G : DirectedMultigraph V E} {r : V} {m : ℕ}
    {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) : G.IsTGraph := by
  classical
  have : Finite E := Finite.of_surjective tour h.1.2
  let _ : Fintype E := Fintype.ofFinite E
  rw [isTGraph_iff_indeg_eq_outdeg]; intro v; rw [indeg_def, outdeg_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty E := ⟨fun e ↦ Fin.elim0 (h.1.2 e).choose⟩
    simp [Finset.eq_empty_of_isEmpty]
  · let φ : Fin m ≃ E := Equiv.ofBijective tour h.1
    let σ : Fin m ≃ Fin m :=
      { toFun := fun i ↦ if hi : i.val + 1 < m then ⟨i.val + 1, hi⟩ else ⟨0, hm⟩
        invFun := fun j ↦
          if hj : j.val = 0 then ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ else ⟨j.val - 1, by omega⟩
        left_inv := fun i ↦ by ext; by_cases hi : i.val + 1 < m <;> [simp [hi]; (simp [hi]; omega)]
        right_inv := fun j ↦ by
          ext; have hjlt := j.isLt; by_cases hj : j.val = 0
          · simp only [hj, ↓reduceDIte]; split_ifs with hlt <;> [omega; rfl]
          · simp only [hj, ↓reduceDIte]; split_ifs with hlt <;> [(dsimp; omega); omega] }
    let ψ : E ≃ E := φ.symm.trans (σ.trans φ)
    have hψ : ∀ e : E, G.src (ψ e) = G.tgt e := fun e ↦ by
      let i : Fin m := φ.symm e
      have htour_i : tour i = e := φ.apply_symm_apply e
      change G.src (tour (σ i)) = G.tgt e; rw [← htour_i]; dsimp [σ]; split_ifs with hi
      · exact (h.2.2 i.val hi).symm
      · rw [show i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ from Fin.ext (by dsimp; omega),
          (h.2.1 hm).1, (h.2.1 hm).2]
    refine Finset.card_bij (fun e _ ↦ ψ e)
      (fun e he ↦ by rwa [mem_outEdges, hψ, ← mem_inEdges])
      (fun _ _ _ _ heq ↦ ψ.injective heq) fun e he ↦ ⟨ψ.symm e, ?_, ψ.apply_symm_apply e⟩
    rwa [mem_inEdges, ← hψ, ψ.apply_symm_apply, ← mem_outEdges]

/-- Ordered list of edges arriving at `v` along `tour`, in order of traversal. -/
@[expose]
noncomputable def tourArrivalList (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E)
    (v : V) : List E :=
  ((List.finRange m).map tour).filter fun e ↦ @decide (G.tgt e = v) (Classical.propDecidable _)

/-- Definitional expansion of `DirectedMultigraph.tourArrivalList`. -/
theorem tourArrivalList_def (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E) (v : V) :
    G.tourArrivalList tour v = ((List.finRange m).map tour).filter fun e ↦
      @decide (G.tgt e = v) (Classical.propDecidable _) := rfl

/-- Ordered list of edges departing from `v` along `tour`, in order of traversal. -/
@[expose]
noncomputable def tourDepartureList (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E)
    (v : V) : List E :=
  ((List.finRange m).map tour).filter fun e ↦ @decide (G.src e = v) (Classical.propDecidable _)

/-- Definitional expansion of `DirectedMultigraph.tourDepartureList`. -/
theorem tourDepartureList_def (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E) (v : V) :
    G.tourDepartureList tour v = ((List.finRange m).map tour).filter fun e ↦
      @decide (G.src e = v) (Classical.propDecidable _) := rfl

/-- Computable filter representation of `DirectedMultigraph.tourArrivalList`. -/
theorem tourArrivalList_eq_filter [DecidableEq V] (G : DirectedMultigraph V E) {m : ℕ}
    (tour : Fin m → E) (v : V) :
    G.tourArrivalList tour v = ((List.finRange m).map tour).filter (fun e ↦ G.tgt e = v) := by
  rw [tourArrivalList_def]; congr 1; funext e; exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- Computable filter representation of `DirectedMultigraph.tourDepartureList`. -/
theorem tourDepartureList_eq_filter [DecidableEq V] (G : DirectedMultigraph V E) {m : ℕ}
    (tour : Fin m → E) (v : V) :
    G.tourDepartureList tour v = ((List.finRange m).map tour).filter (fun e ↦ G.src e = v) := by
  rw [tourDepartureList_def]; congr 1; funext e; exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- If `tour` is injective, every arrival list `G.tourArrivalList tour v` is duplicate-free. -/
theorem nodup_tourArrivalList (G : DirectedMultigraph V E) {m : ℕ} {tour : Fin m → E}
    (hinj : Function.Injective tour) (v : V) : (G.tourArrivalList tour v).Nodup :=
  ((List.nodup_finRange m).map hinj).filter _

/-- If `tour` is injective, every departure list `G.tourDepartureList tour v` is duplicate-free. -/
theorem nodup_tourDepartureList (G : DirectedMultigraph V E) {m : ℕ} {tour : Fin m → E}
    (hinj : Function.Injective tour) (v : V) : (G.tourDepartureList tour v).Nodup :=
  ((List.nodup_finRange m).map hinj).filter _

/-- Membership characterization of `DirectedMultigraph.tourArrivalList`. -/
theorem mem_tourArrivalList (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E) (v : V)
    (e : E) : e ∈ G.tourArrivalList tour v ↔ (∃ i : Fin m, tour i = e) ∧ G.tgt e = v := by
  simp [tourArrivalList_def, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- Membership characterization of `DirectedMultigraph.tourDepartureList`. -/
theorem mem_tourDepartureList (G : DirectedMultigraph V E) {m : ℕ} (tour : Fin m → E) (v : V)
    (e : E) : e ∈ G.tourDepartureList tour v ↔ (∃ i : Fin m, tour i = e) ∧ G.src e = v := by
  simp [tourDepartureList_def, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- For bijective `tour`, `e ∈ G.tourArrivalList tour v` iff `G.tgt e = v`. -/
theorem mem_tourArrivalList_iff (G : DirectedMultigraph V E) {m : ℕ} {tour : Fin m → E}
    (hbij : Function.Bijective tour) (v : V) (e : E) :
    e ∈ G.tourArrivalList tour v ↔ G.tgt e = v := by simp [mem_tourArrivalList, hbij.2 e]

/-- For bijective `tour`, `e ∈ G.tourDepartureList tour v` iff `G.src e = v`. -/
theorem mem_tourDepartureList_iff (G : DirectedMultigraph V E) {m : ℕ} {tour : Fin m → E}
    (hbij : Function.Bijective tour) (v : V) (e : E) :
    e ∈ G.tourDepartureList tour v ↔ G.src e = v := by simp [mem_tourDepartureList, hbij.2 e]

/-- For bijective `tour`, `(G.tourArrivalList tour v).length` equals `G.indeg v`. -/
theorem length_tourArrivalList [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) {m : ℕ}
    {tour : Fin m → E} (hbij : Function.Bijective tour) (v : V) :
    (G.tourArrivalList tour v).length = G.indeg v := by
  classical
  rw [← List.toFinset_card_of_nodup (G.nodup_tourArrivalList hbij.1 v), indeg_def]
  congr 1; ext e; simp [G.mem_tourArrivalList_iff hbij v e]

/-- For bijective `tour`, `(G.tourDepartureList tour v).length` equals `G.outdeg v`. -/
theorem length_tourDepartureList [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) {m : ℕ}
    {tour : Fin m → E} (hbij : Function.Bijective tour) (v : V) :
    (G.tourDepartureList tour v).length = G.outdeg v := by
  classical
  rw [← List.toFinset_card_of_nodup (G.nodup_tourDepartureList hbij.1 v), outdeg_def]
  congr 1; ext e; simp [G.mem_tourDepartureList_iff hbij v e]

/-- Any two `r`-anchored Eulerian tours with identical local arrival lists are equal. -/
theorem IsAnchoredEulerianTour.eq_of_tourArrivalList_eq {G : DirectedMultigraph V E} {r : V}
    {m : ℕ} {tour₁ tour₂ : Fin m → E}
    (h₁ : G.IsAnchoredEulerianTour r tour₁) (h₂ : G.IsAnchoredEulerianTour r tour₂)
    (harr : G.tourArrivalList tour₁ = G.tourArrivalList tour₂) : tour₁ = tour₂ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext i; exact Fin.elim0 i
  have hback : ∀ k : ℕ, (hk : k < m) →
      tour₁ ⟨m - 1 - k, by omega⟩ = tour₂ ⟨m - 1 - k, by omega⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let j : ℕ := m - 1 - k
      have hj : j < m := by omega
      have htgt_eq : G.tgt (tour₁ ⟨j, hj⟩) = G.tgt (tour₂ ⟨j, hj⟩) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hjlast : (⟨j, hj⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hjlast, h₁.tgt_last hm, h₂.tgt_last hm]
        · have hj1 : j + 1 < m := by omega
          have hidx : (⟨m - 1 - (m - 1 - (j + 1)), by omega⟩ : Fin m) = ⟨j + 1, hj1⟩ :=
            Fin.ext (by dsimp; omega)
          have hnext : tour₁ ⟨j + 1, hj1⟩ = tour₂ ⟨j + 1, hj1⟩ := by
            simpa [hidx] using ih (m - 1 - (j + 1)) (by omega) (by omega)
          rw [h₁.tgt_eq_src_succ hj1, h₂.tgt_eq_src_succ hj1, hnext]
      let v : V := G.tgt (tour₁ ⟨j, hj⟩)
      have hv₁ : G.tgt (tour₁ ⟨j, hj⟩) = v := rfl
      have hv₂ : G.tgt (tour₂ ⟨j, hj⟩) = v := htgt_eq.symm
      have hsplit : List.finRange m =
          (List.finRange m).take j ++ [⟨j, hj⟩] ++ (List.finRange m).drop (j + 1) := by
        have h1 := (List.take_append_drop (j + 1) (List.finRange m)).symm
        have h2 : (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [⟨j, hj⟩] := by
          simp [List.take_add_one, hj]
        rwa [h2] at h1
      have hsuff_map :
          ((List.finRange m).drop (j + 1)).map tour₁ =
            ((List.finRange m).drop (j + 1)).map tour₂ := by
        refine List.map_congr_left fun x hx ↦ ?_
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, hxt⟩
        have hgt : j < x.val := by
          simp only [List.getElem_drop, List.getElem_finRange] at hxt; rw [← hxt]; dsimp; omega
        have hidx : (⟨m - 1 - (m - 1 - x.val), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
        simpa [hidx] using ih (m - 1 - x.val) (by omega) (by omega)
      have heq_v : G.tourArrivalList tour₁ v = G.tourArrivalList tour₂ v := congrFun harr v
      rw [G.tourArrivalList_eq_filter tour₁ v, G.tourArrivalList_eq_filter tour₂ v, hsplit] at heq_v
      simp only [List.map_append, List.map_singleton, List.filter_append, List.filter_cons,
        List.filter_nil, hv₁, hv₂, decide_true, hsuff_map, List.append_cancel_right_eq] at heq_v
      simpa using congrArg List.getLast? heq_v
  funext i
  have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  simpa [hidx] using hback (m - 1 - i.val) (by omega)

end EulerianTour

/-! ### Local Arrival Assignments and the van Aardenne-Ehrenfest–de Bruijn Correspondence -/

section Correspondence

variable {V E : Type*}

/-- A family `arr : V → List E` is a local arrival assignment on `G` if each `arr v` is
duplicate-free and enumerates precisely the incoming edges at `v`. -/
@[expose] def IsArrivalAssignment (G : DirectedMultigraph V E) (arr : V → List E) : Prop :=
  ∀ v : V, (arr v).Nodup ∧ ∀ e : E, e ∈ arr v ↔ G.tgt e = v

/-- Definitional expansion of `DirectedMultigraph.IsArrivalAssignment`. -/
theorem isArrivalAssignment_def (G : DirectedMultigraph V E) (arr : V → List E) :
    G.IsArrivalAssignment arr ↔ ∀ v : V, (arr v).Nodup ∧ ∀ e : E, e ∈ arr v ↔ G.tgt e = v :=
  Iff.rfl

/-- The tour arrival lists of any bijective sequence `tour` form a local arrival assignment. -/
theorem isArrivalAssignment_tourArrivalList (G : DirectedMultigraph V E) {m : ℕ}
    {tour : Fin m → E} (hbij : Function.Bijective tour) :
    G.IsArrivalAssignment (G.tourArrivalList tour) :=
  fun v ↦ ⟨G.nodup_tourArrivalList hbij.1 v, G.mem_tourArrivalList_iff hbij v⟩

/-- The tour arrival lists of an anchored Eulerian tour form a local arrival assignment. -/
theorem IsAnchoredEulerianTour.isArrivalAssignment {G : DirectedMultigraph V E} {r : V}
    {m : ℕ} {tour : Fin m → E} (h : G.IsAnchoredEulerianTour r tour) :
    G.IsArrivalAssignment (G.tourArrivalList tour) := G.isArrivalAssignment_tourArrivalList h.1

/-- Under `[Fintype E] [DecidableEq V]`, each list `arr v` of a local arrival assignment has
length `G.indeg v`. -/
theorem IsArrivalAssignment.length_eq_indeg [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {arr : V → List E} (harr : G.IsArrivalAssignment arr) (v : V) :
    (arr v).length = G.indeg v := by
  classical
  rw [← List.toFinset_card_of_nodup (harr v).1, indeg_def]
  congr 1; ext e; simp [(harr v).2 e]

/-- Finset of first-arrival edges away from the root `r` associated with a local arrival family
`arr : V → List E`. -/
@[expose]
noncomputable def firstArrivalTreeEdges [Fintype V] [Fintype E] (r : V) (arr : V → List E) :
    Finset E :=
  Finset.univ.filter fun e ↦
    @decide (∃ v ∈ (Finset.univ : Finset V), v ≠ r ∧ (arr v).head? = some e)
      (Classical.propDecidable _)

/-- Definitional expansion of `DirectedMultigraph.firstArrivalTreeEdges`. -/
theorem firstArrivalTreeEdges_def [Fintype V] [Fintype E] (r : V) (arr : V → List E) :
    firstArrivalTreeEdges r arr = Finset.univ.filter fun e ↦
      @decide (∃ v ∈ (Finset.univ : Finset V), v ≠ r ∧ (arr v).head? = some e)
        (Classical.propDecidable _) := rfl

/-- Membership characterization of `DirectedMultigraph.firstArrivalTreeEdges`. -/
theorem mem_firstArrivalTreeEdges [Fintype V] [Fintype E] (r : V) (arr : V → List E) (e : E) :
    e ∈ firstArrivalTreeEdges r arr ↔ ∃ v ≠ r, (arr v).head? = some e := by
  simp [firstArrivalTreeEdges_def, @decide_eq_true_iff _ (Classical.propDecidable _)]

private theorem firstArrivalTreeEdges_indeg_props [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (harr : G.IsArrivalAssignment arr) (hne : ∀ v ≠ r, arr v ≠ []) :
    (∀ e ∈ firstArrivalTreeEdges r arr, G.tgt e ≠ r) ∧
      ∀ v, v ≠ r → ∃! e ∈ firstArrivalTreeEdges r arr, G.tgt e = v := by
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · rcases (mem_firstArrivalTreeEdges r arr e).mp he with ⟨v, hvr, hhead⟩
    exact (((harr v).2 e).mp (List.mem_of_head? hhead)).symm ▸ hvr
  · let e₀ : E := (arr v).head (hne v hv)
    have hhead₀ : (arr v).head? = some e₀ := List.head?_eq_some_head (hne v hv)
    refine ⟨e₀, ⟨(mem_firstArrivalTreeEdges r arr e₀).mpr ⟨v, hv, hhead₀⟩,
      ((harr v).2 e₀).mp (List.head_mem (hne v hv))⟩, fun e' ⟨he'T, htgt'⟩ ↦ ?_⟩
    rcases (mem_firstArrivalTreeEdges r arr e').mp he'T with ⟨w, -, hhead'⟩
    have hw : w = v := (((harr w).2 e').mp (List.mem_of_head? hhead')).symm.trans htgt'
    subst hw; exact Option.some.inj (hhead'.symm.trans hhead₀)

private theorem tourArrivalList_head_index_le {G : DirectedMultigraph V E} {m : ℕ}
    {tour : Fin m → E} (hinj : Function.Injective tour) {u : V} {i₀ j : Fin m}
    (hhead : (G.tourArrivalList tour u).head? = some (tour i₀)) (hj : G.tgt (tour j) = u) :
    i₀ ≤ j := by
  classical
  by_contra hlt
  have hij : j.val < i₀.val := not_le.mp hlt
  have hsplit := (List.take_append_drop i₀.val (List.finRange m)).symm
  have hj_mem_take : j ∈ (List.finRange m).take i₀.val := by
    have hlen : j.val < ((List.finRange m).take i₀.val).length := by simp [hij]
    have hget : ((List.finRange m).take i₀.val)[j.val] = j := by simp
    exact hget ▸ List.getElem_mem hlen
  have htourj_mem :
      tour j ∈ (((List.finRange m).take i₀.val).map tour).filter (fun e ↦ G.tgt e = u) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem hj_mem_take, by simp [hj]⟩
  obtain ⟨e₁, tl, hpref⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem htourj_mem)
  rw [G.tourArrivalList_eq_filter tour u, hsplit, List.map_append, List.filter_append,
    hpref, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
  rcases List.mem_map.mp (List.mem_filter.mp (hpref ▸ List.mem_cons_self)).1 with
    ⟨k, hk_take, hktour⟩
  have hki₀ : k = i₀ := hinj (hktour.trans hhead); subst hki₀
  rcases List.mem_iff_getElem.mp hk_take with ⟨t, ht, hget⟩
  simp only [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt k.isLt),
    List.getElem_take, List.getElem_finRange] at ht hget
  have hval : t = k.val := congrArg Fin.val hget
  omega

/-- For any `r`-anchored Eulerian tour `tour` of a finite directed multigraph `G` in which every
non-root vertex `v ≠ r` has at least one incoming edge, the first-arrival edges away from `r` form
an `r`-rooted out-arborescence of `G`. -/
theorem isOutTree_firstArrivalTreeEdges_of_tour [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {m : ℕ} {tour : Fin m → E}
    (htour : G.IsAnchoredEulerianTour r tour) (hin : ∀ v ≠ r, ∃ e : E, G.tgt e = v) :
    G.IsOutTree r (firstArrivalTreeEdges r (G.tourArrivalList tour)) := by
  let arr := G.tourArrivalList tour
  let T := firstArrivalTreeEdges r arr
  have harr : G.IsArrivalAssignment arr := htour.isArrivalAssignment
  have hne : ∀ v ≠ r, arr v ≠ [] := fun v hv ↦
    let ⟨e, he⟩ := hin v hv; List.ne_nil_of_mem (((harr v).2 e).mpr he)
  obtain ⟨h1, h2⟩ := firstArrivalTreeEdges_indeg_props harr hne
  rw [isOutTree_def]; refine ⟨h1, h2, fun v ↦ ?_⟩
  classical
  by_cases hvr : v = r
  · rw [hvr]
  have hm : 0 < m := by
    obtain ⟨e, -⟩ := hin v hvr; obtain ⟨i, -⟩ := htour.1.2 e
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  let φ : Fin m ≃ E := Equiv.ofBijective tour htour.1
  let firstEdge : {u : V // u ≠ r} → E := fun u ↦ (arr u.val).head (hne u.val u.property)
  have hfirst_head : ∀ u : {u : V // u ≠ r}, (arr u.val).head? = some (firstEdge u) :=
    fun u ↦ List.head?_eq_some_head (hne u.val u.property)
  have hfirst_mem : ∀ u : {u : V // u ≠ r}, firstEdge u ∈ T :=
    fun u ↦ (mem_firstArrivalTreeEdges r arr _).mpr ⟨u.val, u.property, hfirst_head u⟩
  have hfirst_tgt : ∀ u : {u : V // u ≠ r}, G.tgt (firstEdge u) = u.val :=
    fun u ↦ ((harr u.val).2 _).mp (List.head_mem (hne u.val u.property))
  have hreach_idx : ∀ k : ℕ, ∀ u : {u : V // u ≠ r}, (φ.symm (firstEdge u)).val = k →
      G.ReachesIn T r u.val := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk
      let i₀ : Fin m := φ.symm (firstEdge u)
      have hi₀_lt : i₀.val < m := i₀.isLt
      have htour_i₀ : tour i₀ = firstEdge u := φ.apply_symm_apply _
      let w : V := G.src (firstEdge u)
      have hstep_wu : G.ReachesIn T w u.val := by
        have hs := ReachesIn.single (G := G) (hfirst_mem u); rwa [hfirst_tgt u] at hs
      rcases Nat.eq_zero_or_pos i₀.val with hi0 | hipos
      · have hw_r : w = r := by
          change G.src (firstEdge u) = r
          rw [← htour_i₀, (Fin.ext hi0 : i₀ = ⟨0, hm⟩)]; exact htour.src_zero hm
        rwa [hw_r] at hstep_wu
      · by_cases hwr : w = r
        · rwa [hwr] at hstep_wu
        · let j : Fin m := ⟨i₀.val - 1, by omega⟩
          have hj_val : j.val = i₀.val - 1 := rfl
          have hj1 : j.val + 1 < m := by omega
          have hj_succ : (⟨j.val + 1, hj1⟩ : Fin m) = i₀ := Fin.ext (by dsimp; omega)
          have htgt_j : G.tgt (tour j) = w := by
            rw [htour.tgt_eq_src_succ hj1, hj_succ, htour_i₀]
          let wSub : {x : V // x ≠ r} := ⟨w, hwr⟩
          let iw : Fin m := φ.symm (firstEdge wSub)
          have hhead_w : (arr w).head? = some (tour iw) := by
            change (arr w).head? = some (φ (φ.symm (firstEdge wSub)))
            rw [φ.apply_symm_apply]; exact hfirst_head wSub
          have hle : iw.val ≤ j.val := tourArrivalList_head_index_le htour.1.1 hhead_w htgt_j
          have hi₀_k : i₀.val = k := hk
          exact (ih iw.val (by omega) wSub rfl).trans hstep_wu
  exact hreach_idx (φ.symm (firstEdge ⟨v, hvr⟩)).val ⟨v, hvr⟩ rfl

private structure BackState (V E : Type*) where
  curr : V
  rem : V → List E
  fwd : List E

private noncomputable def backStep [DecidableEq V] (G : DirectedMultigraph V E)
    (st : BackState V E) : BackState V E :=
  match st.rem st.curr with
  | [] => st
  | e :: tl => ⟨G.src e, Function.update st.rem st.curr tl, e :: st.fwd⟩

private noncomputable def backRun [DecidableEq V] (G : DirectedMultigraph V E) (r : V)
    (arr : V → List E) : ℕ → BackState V E
  | 0 => ⟨r, fun v ↦ (arr v).reverse, []⟩
  | n + 1 => backStep G (backRun G r arr n)

private structure BackInv [DecidableEq V] (G : DirectedMultigraph V E) (r : V)
    (arr : V → List E) (n : ℕ) (st : BackState V E) : Prop where
  part : ∀ v : V, (st.rem v).reverse ++ st.fwd.filter (fun x ↦ G.tgt x = v) = arr v
  nodup : st.fwd.Nodup
  len_le : st.fwd.length ≤ n
  ends : ∀ (hlen : 0 < st.fwd.length),
    G.src (st.fwd[0]'hlen) = st.curr ∧
      G.tgt (st.fwd[st.fwd.length - 1]'(Nat.sub_lt hlen zero_lt_one)) = r
  chain : ∀ i : ℕ, (hi : i + 1 < st.fwd.length) →
    G.tgt (st.fwd[i]'(Nat.lt_of_succ_lt hi)) = G.src (st.fwd[i + 1]'hi)
  bal_cnt : ∀ v : V,
    (st.fwd.filter (fun x ↦ G.src x = v)).length + (if v = r then 1 else 0) =
      (st.fwd.filter (fun x ↦ G.tgt x = v)).length + (if v = st.curr then 1 else 0)

private theorem length_filter_cons {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    ((a :: l).filter p).length = (if p a then 1 else 0) + (l.filter p).length := by
  simp only [List.filter_cons]; split_ifs <;> simp [Nat.add_comm]

private theorem BackInv.step [DecidableEq V] {G : DirectedMultigraph V E} {r : V}
    {arr : V → List E} {n : ℕ} {st : BackState V E}
    (harr : G.IsArrivalAssignment arr) (hinv : BackInv G r arr n st) :
    BackInv G r arr (n + 1) (G.backStep st) := by
  unfold backStep
  cases hrem : st.rem st.curr with
  | nil =>
    exact ⟨hinv.part, hinv.nodup, Nat.le_succ_of_le hinv.len_le,
      hinv.ends, hinv.chain, hinv.bal_cnt⟩
  | cons e tl =>
    dsimp only
    have he_arr : e ∈ arr st.curr := by
      have hp := hinv.part st.curr
      rw [hrem, List.reverse_cons, List.append_assoc] at hp
      exact hp ▸ List.mem_append_right _ List.mem_cons_self
    have htgt_e : G.tgt e = st.curr := ((harr st.curr).2 e).mp he_arr
    refine ⟨fun v ↦ ?_, ?_, Nat.succ_le_succ hinv.len_le, fun _ ↦ ⟨rfl, ?_⟩,
      fun i hi ↦ ?_, fun v ↦ ?_⟩
    · dsimp only; by_cases hv : v = st.curr
      · subst hv
        simp only [Function.update_self, List.filter_cons, htgt_e, decide_true, ↓reduceIte]
        have hp := hinv.part st.curr
        rwa [hrem, List.reverse_cons, List.append_assoc, List.singleton_append] at hp
      · rw [Function.update_of_ne hv, List.filter_cons_of_neg (by simp [htgt_e, Ne.symm hv])]
        exact hinv.part v
    · dsimp only; refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hinv.nodup⟩
      have hp := hinv.part st.curr; rw [hrem, List.reverse_cons] at hp
      have hnd : ((tl.reverse ++ [e]) ++ st.fwd.filter (fun x ↦ G.tgt x = st.curr)).Nodup :=
        hp.symm ▸ (harr st.curr).1
      exact (List.nodup_append.mp hnd).2.2 e (List.mem_append_right _ (by simp)) e
        (List.mem_filter.mpr ⟨hmem, decide_eq_true htgt_e⟩) rfl
    · dsimp only; rcases Nat.eq_zero_or_pos st.fwd.length with h0 | hpos
      · have hnil : st.fwd = [] := List.eq_nil_of_length_eq_zero h0
        have hbal_r := hinv.bal_cnt st.curr
        simp only [hnil, List.length_singleton, Nat.sub_self, List.getElem_cons_zero, htgt_e]
        simp only [hnil, List.filter_nil, List.length_nil, zero_add, ↓reduceIte] at hbal_r
        split_ifs at hbal_r with hcr; exact hcr
      · have hidx : (e :: st.fwd).length - 1 = (st.fwd.length - 1) + 1 := by simp; omega
        simp only [hidx, List.getElem_cons_succ]; exact (hinv.ends hpos).2
    · dsimp only at hi ⊢; rcases i with _ | i
      · have hpos : 0 < st.fwd.length := by simp at hi; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, htgt_e]
        exact (hinv.ends hpos).1.symm
      · simp only [List.getElem_cons_succ]; exact hinv.chain i (by simp at hi; omega)
    · dsimp only
      have hb := hinv.bal_cnt v
      rw [length_filter_cons, length_filter_cons]
      simp only [decide_eq_true_eq, htgt_e, @eq_comm _ v] at hb ⊢
      omega

private theorem backRun_inv [DecidableEq V] {G : DirectedMultigraph V E} {r : V}
    {arr : V → List E} (harr : G.IsArrivalAssignment arr) (n : ℕ) :
    BackInv G r arr n (G.backRun r arr n) := by
  induction n with
  | zero =>
    exact ⟨fun v ↦ by simp [backRun], List.nodup_nil, le_rfl,
      fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ rfl⟩
  | succ n ih => exact ih.step harr

private theorem filter_src_length_le_outdeg [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {l : List E} (hnodup : l.Nodup) (w : V) :
    (l.filter (fun x ↦ G.src x = w)).length ≤ G.outdeg w := by
  classical
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), outdeg_def]
  exact Finset.card_le_card fun x hx ↦
    (G.mem_outEdges w x).mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)

private theorem BackInv.curr_eq_root_of_rem_nil [Finite E] [DecidableEq V]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E} {n : ℕ} {st : BackState V E}
    (hbal : G.IsTGraph) (harr : G.IsArrivalAssignment arr)
    (hinv : BackInv G r arr n st) (hrem : st.rem st.curr = []) : st.curr = r := by
  let _ : Fintype E := Fintype.ofFinite E
  by_contra hne
  have hdeg := (G.isTGraph_iff_indeg_eq_outdeg).mp hbal st.curr
  have hp := hinv.part st.curr; rw [hrem, List.reverse_nil, List.nil_append] at hp
  have hbc := hinv.bal_cnt st.curr; simp only [hne, ↓reduceIte] at hbc
  have hin_len : (st.fwd.filter (fun x ↦ G.tgt x = st.curr)).length = G.outdeg st.curr := by
    rw [hp, harr.length_eq_indeg, hdeg]
  have hout_le := G.filter_src_length_le_outdeg hinv.nodup st.curr
  omega

private theorem BackInv.not_mem_rev_of_mem_fwd [DecidableEq V] {G : DirectedMultigraph V E}
    {r : V} {arr : V → List E} {n : ℕ} {st : BackState V E} (harr : G.IsArrivalAssignment arr)
    (hinv : BackInv G r arr n st) {v : V} {e : E} (hrev : e ∈ (st.rem v).reverse)
    (hfwd : e ∈ st.fwd) : False := by
  have hp := hinv.part v
  have htgt : G.tgt e = v := ((harr v).2 e).mp (hp ▸ List.mem_append_left _ hrev)
  exact (List.nodup_append.mp (hp.symm ▸ (harr v).1)).2.2 e hrev e
    (List.mem_filter.mpr ⟨hfwd, decide_eq_true htgt⟩) rfl

private theorem backRun_length_eq [Fintype V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (hbal : G.IsTGraph) (harr : G.IsArrivalAssignment arr)
    (hT : G.IsOutTree r (firstArrivalTreeEdges r arr)) :
    ∀ n ≤ Fintype.card E, (G.backRun r arr n).fwd.length = n := by
  classical
  have hdeg := (G.isTGraph_iff_indeg_eq_outdeg).mp hbal
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn_succ
    have hinv := backRun_inv (G := G) (r := r) harr n
    change (G.backStep (G.backRun r arr n)).fwd.length = n + 1
    set st := G.backRun r arr n
    have hlen_n : st.fwd.length = n := ih (Nat.le_of_lt (Nat.lt_of_succ_le hn_succ))
    unfold backStep
    cases hrem_curr : st.rem st.curr with
    | cons e tl => simp [hlen_n]
    | nil =>
      exfalso
      have hcurr_r : st.curr = r := hinv.curr_eq_root_of_rem_nil hbal harr hrem_curr
      have hout_mem : ∀ w : V, st.rem w = [] → ∀ e : E, G.src e = w → e ∈ st.fwd := by
        intro w hw e hsrc
        have hbc := hinv.bal_cnt w; rw [hcurr_r] at hbc
        have heq_cnt : (st.fwd.filter (fun x ↦ G.src x = w)).length =
            (st.fwd.filter (fun x ↦ G.tgt x = w)).length := by omega
        have hp := hinv.part w; rw [hw, List.reverse_nil, List.nil_append] at hp
        have hcard_eq : (st.fwd.filter (fun x ↦ G.src x = w)).toFinset.card =
            (G.outEdges w).card := by
          rw [List.toFinset_card_of_nodup (hinv.nodup.filter _), heq_cnt, hp,
            harr.length_eq_indeg, hdeg, outdeg_def]
        have hsub : (st.fwd.filter (fun x ↦ G.src x = w)).toFinset ⊆ G.outEdges w := fun x hx ↦
          (G.mem_outEdges w x).mpr
            (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
        have he_in : e ∈ (st.fwd.filter (fun x ↦ G.src x = w)).toFinset := by
          rw [Finset.eq_of_subset_of_card_le hsub hcard_eq.ge, mem_outEdges]; exact hsrc
        exact (List.mem_filter.mp (List.mem_toFinset.mp he_in)).1
      have hrem_all_nil : ∀ u : V, G.ReachesIn (firstArrivalTreeEdges r arr) r u →
          st.rem u = [] := by
        intro u hreach; rw [reachesIn_def] at hreach
        induction hreach with
        | refl => exact hcurr_r ▸ hrem_curr
        | @tail w x _ hwx ihw =>
          rcases hwx with ⟨e, heT, hsrc, htgt⟩
          rcases (mem_firstArrivalTreeEdges r arr e).mp heT with ⟨v, -, hhead⟩
          have hvx : v = x := (((harr v).2 e).mp (List.mem_of_head? hhead)).symm.trans htgt
          subst hvx; by_contra hne_nil
          obtain ⟨a, as, hrev_eq⟩ := List.exists_cons_of_ne_nil
            (by simpa using hne_nil : (st.rem v).reverse ≠ [])
          have hhead_eq := congrArg List.head? (hinv.part v)
          rw [hrev_eq, List.cons_append, List.head?_cons, hhead, Option.some.injEq] at hhead_eq
          subst hhead_eq
          exact hinv.not_mem_rev_of_mem_fwd harr (hrev_eq ▸ List.mem_cons_self)
            (hout_mem w ihw a hsrc)
      have hall_nil : ∀ u : V, st.rem u = [] :=
        fun u ↦ hrem_all_nil u (((G.isOutTree_def r _).mp hT).2.2 u)
      have huniv_sub : (Finset.univ : Finset E) ⊆ st.fwd.toFinset := fun e _ ↦ by
        have hp := hinv.part (G.tgt e)
        rw [hall_nil (G.tgt e), List.reverse_nil, List.nil_append] at hp
        have he_arr : e ∈ arr (G.tgt e) := ((harr (G.tgt e)).2 e).mpr rfl
        rw [← hp, List.mem_filter] at he_arr; exact List.mem_toFinset.mpr he_arr.1
      have hcard_le := Finset.card_le_card huniv_sub
      rw [Finset.card_univ, List.toFinset_card_of_nodup hinv.nodup, hlen_n] at hcard_le
      omega

/-- For any balanced finite directed multigraph `G`, local arrival assignment `arr`, and root `r`
whose first-arrival edges `firstArrivalTreeEdges r arr` form an `r`-rooted out-arborescence of `G`,
there exists a unique `r`-anchored Eulerian tour `tour : Fin (Fintype.card E) → E` whose tour
arrival lists equal `arr`. -/
theorem existsUnique_anchoredEulerianTour_of_isOutTree [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (hbal : G.IsTGraph) (harr : G.IsArrivalAssignment arr)
    (hT : G.IsOutTree r (firstArrivalTreeEdges r arr)) :
    ∃! tour : Fin (Fintype.card E) → E,
      G.IsAnchoredEulerianTour r tour ∧ G.tourArrivalList tour = arr := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun tour₁ tour₂ ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩ ↦
    h₁.eq_of_tourArrivalList_eq h₂ (ha₁.trans ha₂.symm)
  rcases Nat.eq_zero_or_pos (Fintype.card E) with hM0 | hMpos
  · let tour : Fin (Fintype.card E) → E := fun i ↦ (by have := i.isLt; omega : False).elim
    have hemp : IsEmpty E := Fintype.card_eq_zero_iff.mp hM0
    refine ⟨tour, ⟨⟨fun i ↦ (by have := i.isLt; omega : False).elim, fun e ↦ hemp.elim e⟩,
      fun hm ↦ (by omega : False).elim, fun _ hi ↦ (by omega : False).elim⟩, ?_⟩
    funext v
    have hfr : List.finRange (Fintype.card E) = [] := by rw [hM0]; rfl
    have h1 : G.tourArrivalList tour v = [] := by simp [tourArrivalList_def, hfr]
    exact h1.trans (List.eq_nil_iff_forall_not_mem.mpr fun e _ ↦ hemp.elim e).symm
  · have hinv := backRun_inv (G := G) (r := r) harr (Fintype.card E)
    have hlen_M := backRun_length_eq hbal harr hT (Fintype.card E) le_rfl
    set st := G.backRun r arr (Fintype.card E)
    have htoFinset : st.fwd.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hinv.nodup).trans hlen_M)
    have hmem_fwd : ∀ e : E, e ∈ st.fwd := fun e ↦
      List.mem_toFinset.mp (htoFinset.symm ▸ Finset.mem_univ e)
    have hrem_nil : ∀ v : V, st.rem v = [] := fun v ↦ by
      by_contra hne
      obtain ⟨e, es, hrev_eq⟩ := List.exists_cons_of_ne_nil
        (by simpa using hne : (st.rem v).reverse ≠ [])
      exact hinv.not_mem_rev_of_mem_fwd harr (hrev_eq ▸ List.mem_cons_self) (hmem_fwd e)
    have hcurr_r : st.curr = r := hinv.curr_eq_root_of_rem_nil hbal harr (hrem_nil st.curr)
    let tour : Fin (Fintype.card E) → E := fun i ↦ st.fwd[i.val]'(hlen_M.symm ▸ i.isLt)
    have hmap_tour : (List.finRange (Fintype.card E)).map tour = st.fwd :=
      List.ext_getElem (by simp [hlen_M]) fun i _ _ ↦ by simp [tour]
    have hsurj : Function.Surjective tour := fun e ↦ by
      have hm := hmem_fwd e; rw [← hmap_tour, List.mem_map] at hm
      rcases hm with ⟨i, -, hitour⟩; exact ⟨i, hitour⟩
    have hbij : Function.Bijective tour :=
      (Fintype.bijective_iff_surjective_and_card tour).mpr ⟨hsurj, Fintype.card_fin _⟩
    have hlen_pos : 0 < st.fwd.length := hlen_M.symm ▸ hMpos
    refine ⟨tour, ⟨hbij, fun _ ↦ ⟨?_, ?_⟩, fun i hi ↦ hinv.chain i (hlen_M.symm ▸ hi)⟩, ?_⟩
    · simpa [tour, hcurr_r] using (hinv.ends hlen_pos).1
    · simpa [tour, congrArg (· - 1) hlen_M] using (hinv.ends hlen_pos).2
    · funext v; rw [G.tourArrivalList_eq_filter tour v, hmap_tour]
      have hp := hinv.part v; rwa [hrem_nil v, List.reverse_nil, List.nil_append] at hp

/-- For a local arrival assignment `arr` that is nonempty at every non-root vertex `v ≠ r`,
`firstArrivalTreeEdges r arr` is an `r`-rooted out-arborescence of `G` if and only if its
underlying undirected multigraph `G.restrictGraph (firstArrivalTreeEdges r arr)` is a tree. -/
theorem isOutTree_firstArrivalTreeEdges_iff_isTree [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (harr : G.IsArrivalAssignment arr) (hne : ∀ v ≠ r, arr v ≠ []) :
    G.IsOutTree r (firstArrivalTreeEdges r arr) ↔
      (G.restrictGraph (firstArrivalTreeEdges r arr)).IsTree := by
  obtain ⟨h1, h2⟩ := firstArrivalTreeEdges_indeg_props harr hne
  rw [isOutTree_iff_isTree_and_indeg]
  exact ⟨fun h ↦ h.1, fun hTree ↦ ⟨hTree, h1, h2⟩⟩

/-- For a balanced finite directed multigraph `G` and a local arrival assignment `arr` with
`arr v ≠ []` for all `v ≠ r`, an `r`-anchored Eulerian tour with arrival lists `arr` exists if and
only if `firstArrivalTreeEdges r arr` is an `r`-rooted out-arborescence of `G`. -/
theorem exists_anchoredEulerianTour_arrivalList_iff [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (hbal : G.IsTGraph) (harr : G.IsArrivalAssignment arr) (hne : ∀ v ≠ r, arr v ≠ []) :
    (∃ tour : Fin (Fintype.card E) → E,
      G.IsAnchoredEulerianTour r tour ∧ G.tourArrivalList tour = arr) ↔
      G.IsOutTree r (firstArrivalTreeEdges r arr) :=
  ⟨fun ⟨_, htour, h_eq⟩ ↦ h_eq ▸ isOutTree_firstArrivalTreeEdges_of_tour htour
    fun v hv ↦ ⟨(arr v).head (hne v hv), ((harr v).2 _).mp (List.head_mem (hne v hv))⟩,
    fun hT ↦ (existsUnique_anchoredEulerianTour_of_isOutTree hbal harr hT).exists⟩

/-- For a balanced finite directed multigraph `G` and a local arrival assignment `arr` with
`arr v ≠ []` for all `v ≠ r`, an `r`-anchored Eulerian tour with arrival lists `arr` exists if and
only if `G.restrictGraph (firstArrivalTreeEdges r arr)` is a tree. -/
theorem exists_anchoredEulerianTour_arrivalList_iff_isTree [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} {r : V} {arr : V → List E}
    (hbal : G.IsTGraph) (harr : G.IsArrivalAssignment arr) (hne : ∀ v ≠ r, arr v ≠ []) :
    (∃ tour : Fin (Fintype.card E) → E,
      G.IsAnchoredEulerianTour r tour ∧ G.tourArrivalList tour = arr) ↔
      (G.restrictGraph (firstArrivalTreeEdges r arr)).IsTree :=
  (exists_anchoredEulerianTour_arrivalList_iff hbal harr hne).trans
    (isOutTree_firstArrivalTreeEdges_iff_isTree harr hne)

end Correspondence

end DirectedMultigraph
