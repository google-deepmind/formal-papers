/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Balanced Directed Multigraphs, Eulerian Tours, and the BEST Bijection

This module develops balanced directed multigraphs (`DirectedMultigraph.IsBalanced`), Eulerian
cycle permutations and rooted Eulerian tours (`DirectedMultigraph.IsEulerianCycle`,
`DirectedMultigraph.RootedEulerianTour`), vertex wirings (`DirectedMultigraph.Wiring`,
`DirectedMultigraph.wiringEquivEulerianCycle`), exit orderings and last-exit edge sets
(`DirectedMultigraph.ExitOrdering`, `DirectedMultigraph.lastExit`, `DirectedMultigraph.lastExits`),
and the explicit BEST bijection (`DirectedMultigraph.bestTourEquivLastExitArborescence`) together
with the BEST counting formulas (`DirectedMultigraph.card_rootedEulerianTour`,
`DirectedMultigraph.card_eulerianCycle`).

## Main declarations

- `DirectedMultigraph.IsBalanced`, `DirectedMultigraph.isBalanced_def`,
  `DirectedMultigraph.isBalanced_iff`: balancedness predicate `∀ v, G.indeg v = G.outdeg v`.
- `DirectedMultigraph.IsEulerianCycle`, `DirectedMultigraph.isEulerianCycle_def`,
  `DirectedMultigraph.isEulerianCycle_iff`, `DirectedMultigraph.IsEulerianCycle.isBalanced`,
  `DirectedMultigraph.RootedEulerianTour`, `DirectedMultigraph.tourEdgeEquiv`: Eulerian cycle
  permutations, rooted Eulerian tours, and cyclic edge-traversal indexing.
- `DirectedMultigraph.Wiring`, `DirectedMultigraph.permOfWiring`,
  `DirectedMultigraph.wiringEquivEulerianCycle`: local in-edge to out-edge pairings at each
  vertex and bijection with Eulerian cycle permutations.
- `DirectedMultigraph.ExitOrdering`, `DirectedMultigraph.lastExit`,
  `DirectedMultigraph.lastExits`, `DirectedMultigraph.bestTourEquivLastExitArborescence`:
  exit orderings, last-exit edge sets, and the explicit BEST bijection with last-exit spanning
  in-arborescences.
- `DirectedMultigraph.card_rootedEulerianTour`, `DirectedMultigraph.card_eulerianCycle`: BEST
  enumeration formulas for rooted Eulerian tours and Eulerian cycle permutations.
- `DirectedMultigraph.witness_two_cycle_best`,
  `DirectedMultigraph.witness_isolated_no_arborescence`: non-vacuity witness and
  positive-out-degree sharpness witness on `Fin 2`.

## References

* Holden Mui, *Coalescence Probabilities of Cycle Products*, arXiv:2409.01415 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DirectedMultigraph

section Definitions

variable {V E : Type*}

/-- A directed multigraph `G` with finitely many edges is balanced if every vertex has equal
in-degree and out-degree. -/
def IsBalanced [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Prop :=
  ∀ v : V, G.indeg v = G.outdeg v

/-- Definitional expansion of `DirectedMultigraph.IsBalanced`. -/
theorem isBalanced_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    G.IsBalanced ↔ ∀ v : V, G.indeg v = G.outdeg v :=
  Iff.rfl

/-- Characterization of `DirectedMultigraph.IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    G.IsBalanced ↔ ∀ v : V, G.indeg v = G.outdeg v :=
  Iff.rfl

/-- A permutation `σ : Equiv.Perm E` is an Eulerian cycle permutation of `G` if `σ` forms a
single cycle (`TauCeti.orbitCount σ = 1`) and follows incidence (`G.tgt e = G.src (σ e)`). -/
def IsEulerianCycle (G : DirectedMultigraph V E) (σ : Equiv.Perm E) : Prop :=
  TauCeti.orbitCount σ = 1 ∧ ∀ e : E, G.tgt e = G.src (σ e)

/-- Definitional expansion of `DirectedMultigraph.IsEulerianCycle`. -/
theorem isEulerianCycle_def (G : DirectedMultigraph V E) (σ : Equiv.Perm E) :
    G.IsEulerianCycle σ ↔ TauCeti.orbitCount σ = 1 ∧ ∀ e : E, G.tgt e = G.src (σ e) :=
  Iff.rfl

/-- Characterization of `DirectedMultigraph.IsEulerianCycle`. -/
@[simp, grind =]
theorem isEulerianCycle_iff (G : DirectedMultigraph V E) (σ : Equiv.Perm E) :
    G.IsEulerianCycle σ ↔ TauCeti.orbitCount σ = 1 ∧ ∀ e : E, G.tgt e = G.src (σ e) :=
  Iff.rfl

/-- Finite type instance for Eulerian cycle permutations of a directed multigraph with finitely
many edges. -/
noncomputable instance instFintypeIsEulerianCycle [Fintype E] (G : DirectedMultigraph V E) :
    Fintype {σ : Equiv.Perm E // G.IsEulerianCycle σ} := by
  classical
  exact Fintype.ofFinite _

/-- Every directed multigraph with finitely many edges admitting an Eulerian cycle permutation is
balanced. -/
theorem IsEulerianCycle.isBalanced [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E}
    {σ : Equiv.Perm E} (hσ : G.IsEulerianCycle σ) : G.IsBalanced := by
  intro v
  rw [indeg_def, outdeg_def]
  refine Finset.card_bij (fun e _ ↦ σ e)
    (fun e he ↦ (G.mem_outEdges v (σ e)).mpr ((hσ.2 e).symm.trans ((G.mem_inEdges v e).mp he)))
    (fun _ _ _ _ h ↦ σ.injective h) (fun e' he' ↦ ?_)
  refine ⟨σ.symm e', (G.mem_inEdges v (σ.symm e')).mpr ?_, σ.apply_symm_apply e'⟩
  have happ : σ (σ.symm e') = e' := Equiv.apply_symm_apply (σ : E ≃ E) e'
  rw [hσ.2 (σ.symm e'), happ]
  exact (G.mem_outEdges v e').mp he'

/-- An Eulerian cycle permutation forces `E` to be nonempty. -/
theorem IsEulerianCycle.nonempty_edge {G : DirectedMultigraph V E} {σ : Equiv.Perm E}
    (hσ : G.IsEulerianCycle σ) : Nonempty E := by
  by_contra hemp
  have _ : IsEmpty E := not_nonempty_iff.mp hemp
  have h0 : TauCeti.orbitCount σ = 0 := by
    rw [TauCeti.orbitCount_def]
    exact Nat.card_of_isEmpty
  exact absurd (h0.symm.trans hσ.1) zero_ne_one

/-- A rooted Eulerian tour of `G` consists of a distinguished starting edge `start : E` and an
Eulerian cycle permutation `perm : Equiv.Perm E` of `G`. -/
@[ext]
structure RootedEulerianTour (G : DirectedMultigraph V E) where
  /-- Distinguished starting edge of the Eulerian tour. -/
  start : E
  /-- Underlying single-cycle permutation on `E`. -/
  perm : Equiv.Perm E
  /-- Certificate that `perm` is an Eulerian cycle of `G`. -/
  isEulerianCycle : G.IsEulerianCycle perm

/-- Equivalence between `G.RootedEulerianTour` and `E × {σ : Equiv.Perm E // G.IsEulerianCycle
σ}`. -/
def RootedEulerianTour.equivProd (G : DirectedMultigraph V E) :
    G.RootedEulerianTour ≃ E × {σ : Equiv.Perm E // G.IsEulerianCycle σ} where
  toFun t := (t.start, ⟨t.perm, t.isEulerianCycle⟩)
  invFun p := ⟨p.1, p.2.val, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem RootedEulerianTour.equivProd_apply_fst (G : DirectedMultigraph V E)
    (t : G.RootedEulerianTour) :
    (RootedEulerianTour.equivProd G t).1 = t.start :=
  rfl

@[simp, grind =]
theorem RootedEulerianTour.equivProd_apply_snd (G : DirectedMultigraph V E)
    (t : G.RootedEulerianTour) :
    ((RootedEulerianTour.equivProd G t).2 : Equiv.Perm E) = t.perm :=
  rfl

/-- Finite type instance for rooted Eulerian tours of a directed multigraph with finitely many
edges. -/
noncomputable instance instFintypeRootedEulerianTour [Fintype E] (G : DirectedMultigraph V E) :
    Fintype G.RootedEulerianTour :=
  Fintype.ofEquiv _ (RootedEulerianTour.equivProd G).symm

/-- A vertex wiring of `G` pairs incoming edges with outgoing edges at every vertex `u : V`. -/
abbrev Wiring [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Type _ :=
  (u : V) → G.inEdges u ≃ G.outEdges u

/-- The edge permutation `Equiv.Perm E` induced by a vertex wiring `w : G.Wiring`. -/
def permOfWiring [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (w : G.Wiring) :
    Equiv.Perm E where
  toFun e := (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩).val
  invFun e' := ((w (G.src e')).symm ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩).val
  left_inv e := by
    let e' := (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩).val
    have hsrc : G.src e' = G.tgt e := (G.mem_outEdges (G.tgt e) e').mp
      (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩).property
    have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (x : G.outEdges u₁) (y : G.outEdges u₂),
        x.val = y.val → ((w u₁).symm x).val = ((w u₂).symm y).val := by
      rintro u₁ _ rfl ⟨a, _⟩ ⟨b, _⟩ hab
      dsimp only at hab; subst hab; rfl
    dsimp only
    rw [hcongr hsrc ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩
      (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩) rfl]
    exact congrArg Subtype.val ((w (G.tgt e)).symm_apply_apply _)
  right_inv e' := by
    let e := ((w (G.src e')).symm ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩).val
    have htgt : G.tgt e = G.src e' := (G.mem_inEdges (G.src e') e).mp
      ((w (G.src e')).symm ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩).property
    have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (x : G.inEdges u₁) (y : G.inEdges u₂),
        x.val = y.val → (w u₁ x).val = (w u₂ y).val := by
      rintro u₁ _ rfl ⟨a, _⟩ ⟨b, _⟩ hab
      dsimp only at hab; subst hab; rfl
    dsimp only
    rw [hcongr htgt ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩
      ((w (G.src e')).symm ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩) rfl]
    exact congrArg Subtype.val ((w (G.src e')).apply_symm_apply _)

/-- Evaluation of `DirectedMultigraph.permOfWiring`. -/
@[simp, grind =]
theorem permOfWiring_apply [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (w : G.Wiring) (e : E) :
    G.permOfWiring w e = (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩).val :=
  rfl

/-- Inverse evaluation of `DirectedMultigraph.permOfWiring`. -/
@[simp, grind =]
theorem permOfWiring_symm_apply [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (w : G.Wiring) (e' : E) :
    (G.permOfWiring w).symm e' =
      ((w (G.src e')).symm ⟨e', (G.mem_outEdges (G.src e') e').mpr rfl⟩).val :=
  rfl

/-- Every wiring permutation maps each edge `e` into an edge leaving `G.tgt e`. -/
theorem tgt_eq_src_permOfWiring [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (w : G.Wiring) (e : E) :
    G.tgt e = G.src (G.permOfWiring w e) :=
  ((G.mem_outEdges (G.tgt e) (G.permOfWiring w e)).mp
    (w (G.tgt e) ⟨e, (G.mem_inEdges (G.tgt e) e).mpr rfl⟩).property).symm

/-- Bijection between vertex wirings `G.Wiring` and incidence-respecting edge permutations
`{σ : Equiv.Perm E // ∀ e, G.tgt e = G.src (σ e)}`. -/
def wiringEquivPerm [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    G.Wiring ≃ {σ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (σ e)} where
  toFun w := ⟨G.permOfWiring w, G.tgt_eq_src_permOfWiring w⟩
  invFun σ u :=
    { toFun := fun e ↦ ⟨σ.val e.val, (G.mem_outEdges u (σ.val e.val)).mpr
        ((σ.property e.val).symm.trans ((G.mem_inEdges u e.val).mp e.property))⟩
      invFun := fun e' ↦ ⟨σ.val.symm e'.val, (G.mem_inEdges u (σ.val.symm e'.val)).mpr <| by
        have happ : σ.val (σ.val.symm e'.val) = e'.val :=
            Equiv.apply_symm_apply (σ.val : E ≃ E) e'.val
        rw [σ.property (σ.val.symm e'.val), happ]
        exact (G.mem_outEdges u e'.val).mp e'.property⟩
      left_inv := fun e ↦ Subtype.ext (σ.val.symm_apply_apply e.val)
      right_inv := fun e' ↦ Subtype.ext (σ.val.apply_symm_apply e'.val) }
  left_inv w := by
    funext u; ext e; dsimp only [Equiv.coe_fn_mk, permOfWiring_apply]
    have hu : G.tgt e.val = u := (G.mem_inEdges u e.val).mp e.property
    have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (x : G.inEdges u₁) (y : G.inEdges u₂),
        x.val = y.val → (w u₁ x).val = (w u₂ y).val := by
      rintro u₁ _ rfl ⟨a, _⟩ ⟨b, _⟩ hab
      dsimp only at hab; subst hab; rfl
    exact hcongr hu ⟨e.val, (G.mem_inEdges (G.tgt e.val) e.val).mpr rfl⟩ e rfl
  right_inv σ := by apply Subtype.ext; ext e; rfl

@[simp, grind =]
theorem wiringEquivPerm_apply_coe [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (w : G.Wiring) :
    ((G.wiringEquivPerm w : {σ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (σ e)}) : Equiv.Perm E) =
      G.permOfWiring w :=
  rfl

/-- Bijection between single-cycle vertex wirings and Eulerian cycle permutations of `G`. -/
def wiringEquivEulerianCycle [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    {w : G.Wiring // TauCeti.orbitCount (G.permOfWiring w) = 1} ≃
      {σ : Equiv.Perm E // G.IsEulerianCycle σ} where
  toFun w := ⟨G.permOfWiring w.val, w.property, G.tgt_eq_src_permOfWiring w.val⟩
  invFun σ :=
    ⟨(G.wiringEquivPerm).symm ⟨σ.val, σ.property.2⟩, by
      have hperm : ((G.wiringEquivPerm ((G.wiringEquivPerm).symm ⟨σ.val, σ.property.2⟩) :
          {τ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (τ e)}) : Equiv.Perm E) = σ.val :=
        congrArg (fun p : {τ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (τ e)} ↦ (p : Equiv.Perm E))
          ((G.wiringEquivPerm).apply_symm_apply ⟨σ.val, σ.property.2⟩)
      rw [wiringEquivPerm_apply_coe] at hperm
      rw [hperm]; exact σ.property.1⟩
  left_inv w := Subtype.ext ((G.wiringEquivPerm).left_inv w.val)
  right_inv σ := Subtype.ext <| by
    have hperm : ((G.wiringEquivPerm ((G.wiringEquivPerm).symm ⟨σ.val, σ.property.2⟩) :
        {τ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (τ e)}) : Equiv.Perm E) = σ.val :=
      congrArg (fun p : {τ : Equiv.Perm E // ∀ e : E, G.tgt e = G.src (τ e)} ↦ (p : Equiv.Perm E))
        ((G.wiringEquivPerm).apply_symm_apply ⟨σ.val, σ.property.2⟩)
    rw [wiringEquivPerm_apply_coe] at hperm
    exact hperm

@[simp, grind =]
theorem wiringEquivEulerianCycle_apply_coe [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E)
    (w : {w : G.Wiring // TauCeti.orbitCount (G.permOfWiring w) = 1}) :
    (G.wiringEquivEulerianCycle w : Equiv.Perm E) = G.permOfWiring w.val :=
  rfl

/-- An exit ordering of `G` linearly orders the outgoing edges `G.outEdges u` at every vertex
`u : V`. -/
abbrev ExitOrdering [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Type _ :=
  (u : V) → Fin (G.outdeg u) ≃ G.outEdges u

/-- The final outgoing edge in the exit ordering `π u` at a vertex `u` with positive out-degree.
-/
def lastExit [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (π : G.ExitOrdering)
    (u : V) (hu : 0 < G.outdeg u) : E :=
  (π u ⟨G.outdeg u - 1, Nat.sub_lt hu Nat.one_pos⟩).val

/-- Definitional expansion of `DirectedMultigraph.lastExit`. -/
theorem lastExit_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (π : G.ExitOrdering)
    (u : V) (hu : 0 < G.outdeg u) :
    G.lastExit π u hu = (π u ⟨G.outdeg u - 1, Nat.sub_lt hu Nat.one_pos⟩).val :=
  rfl

/-- Every `lastExit` at `u` leaves `u`. -/
@[simp, grind =]
theorem src_lastExit [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (π : G.ExitOrdering)
    (u : V) (hu : 0 < G.outdeg u) :
    G.src (G.lastExit π u hu) = u :=
  (G.mem_outEdges u (G.lastExit π u hu)).mp
    (π u ⟨G.outdeg u - 1, Nat.sub_lt hu Nat.one_pos⟩).property

/-- The last-exit edge finset away from root `v` under an exit ordering `π`. -/
def lastExits [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : DirectedMultigraph V E)
    (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering) (v : V) : Finset E :=
  (Finset.univ.erase v).image fun u ↦ G.lastExit π u (hpos u)

/-- Definitional expansion of `DirectedMultigraph.lastExits`. -/
theorem lastExits_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering) (v : V) :
    G.lastExits hpos π v = (Finset.univ.erase v).image fun u ↦ G.lastExit π u (hpos u) :=
  rfl

@[simp, grind =]
theorem mem_lastExits [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering)
    (v : V) (e : E) :
    e ∈ G.lastExits hpos π v ↔ ∃ u : V, u ≠ v ∧ G.lastExit π u (hpos u) = e := by
  simp [lastExits]

/-- Every last-exit edge away from `v` has source distinct from `v`. -/
theorem lastExit_ne_root_of_mem [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering)
    {v : V} {e : E} (he : e ∈ G.lastExits hpos π v) :
    G.src e ≠ v := by
  obtain ⟨u, huv, rfl⟩ := (G.mem_lastExits hpos π v e).mp he
  simpa using huv

/-- Each non-root vertex `u ≠ v` has a unique outgoing edge in `G.lastExits hpos π v`. -/
theorem existsUnique_lastExit_of_ne [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering)
    {v u : V} (huv : u ≠ v) :
    ∃! e ∈ G.lastExits hpos π v, G.src e = u := by
  refine ⟨G.lastExit π u (hpos u),
    ⟨(G.mem_lastExits hpos π v _).mpr ⟨u, huv, rfl⟩, G.src_lastExit π u (hpos u)⟩, ?_⟩
  rintro e ⟨he, hsrc⟩
  obtain ⟨w, _, rfl⟩ := (G.mem_lastExits hpos π v e).mp he
  rw [G.src_lastExit] at hsrc; subst hsrc; rfl

end Definitions

section TourEdge

private lemma finRotate_last_eq {m : ℕ} (hm : 0 < m) (k : Fin m) (hk : k.val = m - 1) :
    finRotate m k = ⟨0, hm⟩ := by
  have _ : NeZero m := ⟨hm.ne'⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [Fin.val_add, hk, Nat.sub_add_cancel hm]

private lemma finRotate_lt_eq {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    finRotate m k = ⟨k.val + 1, hk⟩ := by
  have _ : NeZero m := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.mod_eq_of_lt hk]

variable {V E : Type*} [Fintype E]

/-- Traversal-time bijection `Fin (Fintype.card E) ≃ E` induced by an Eulerian cycle `σ` starting
at `e₀`. -/
noncomputable def tourEdgeEquiv {G : DirectedMultigraph V E} {σ : Equiv.Perm E}
    (hσ : G.IsEulerianCycle σ) (e₀ : E) : Fin (Fintype.card E) ≃ E := by
  have hall : ∀ e : E, σ.SameCycle e₀ e := TauCeti.orbitCount_le_one_iff.mp hσ.1.le e₀
  have hper : Function.minimalPeriod σ e₀ = Fintype.card E := by
    rw [σ.minimalPeriod_eq_natCard_of_forall_sameCycle hall, Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun k : Fin (Fintype.card E) ↦ (σ ^ k.val) e₀) := by
    intro j k heq
    apply Fin.ext
    refine Function.iterate_injOn_Iio_minimalPeriod (f := (σ : E → E)) (x := e₀) ?_ ?_ ?_
    · rw [hper]; exact j.isLt
    · rw [hper]; exact k.isLt
    · simpa only [Equiv.Perm.coe_pow] using heq
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, Fintype.card_fin _⟩)

@[simp, grind =]
theorem tourEdgeEquiv_apply {G : DirectedMultigraph V E} {σ : Equiv.Perm E}
    (hσ : G.IsEulerianCycle σ) (e₀ : E) (k : Fin (Fintype.card E)) :
    tourEdgeEquiv hσ e₀ k = (σ ^ k.val) e₀ :=
  rfl

/-- At time `0`, `tourEdgeEquiv hσ e₀` evaluates to the starting edge `e₀`. -/
theorem tourEdgeEquiv_zero {G : DirectedMultigraph V E} {σ : Equiv.Perm E}
    (hσ : G.IsEulerianCycle σ) (e₀ : E) (hpos : 0 < Fintype.card E) :
    tourEdgeEquiv hσ e₀ ⟨0, hpos⟩ = e₀ := by
  simp [tourEdgeEquiv_apply]

/-- Conjugating `finRotate (Fintype.card E)` by `tourEdgeEquiv hσ e₀` recovers `σ`. -/
theorem tourEdgeEquiv_permCongr_finRotate {G : DirectedMultigraph V E} {σ : Equiv.Perm E}
    (hσ : G.IsEulerianCycle σ) (e₀ : E) :
    (tourEdgeEquiv hσ e₀).permCongr (finRotate (Fintype.card E)) = σ := by
  let φ := tourEdgeEquiv hσ e₀
  have hall : ∀ e : E, σ.SameCycle e₀ e := TauCeti.orbitCount_le_one_iff.mp hσ.1.le e₀
  have hper : Function.minimalPeriod σ e₀ = Fintype.card E := by
    rw [σ.minimalPeriod_eq_natCard_of_forall_sameCycle hall, Nat.card_eq_fintype_card]
  have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hσ.nonempty_edge
  have hpow_m : (σ ^ Fintype.card E) e₀ = e₀ := by
    have hp := Function.isPeriodicPt_minimalPeriod (σ : E → E) e₀
    rw [hper] at hp
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hp
  ext e
  obtain ⟨k, rfl⟩ := φ.surjective e
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt k.isLt) with hlast | hlt
  · rw [finRotate_last_eq hm_pos k hlast, tourEdgeEquiv_apply]
    change (σ ^ (0 : ℕ)) e₀ = σ ((σ ^ k.val) e₀)
    rw [pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hlast,
      Nat.sub_add_cancel hm_pos, hpow_m]
  · have hk1 : k.val + 1 < Fintype.card E := by omega
    rw [finRotate_lt_eq k hk1, tourEdgeEquiv_apply, tourEdgeEquiv_apply, pow_succ',
      Equiv.Perm.mul_apply]

end TourEdge

section ExitOrderingOfTour

/-- Exit ordering of `G` obtained by ordering outgoing edges at each vertex by traversal time
along a rooted Eulerian tour `t`. -/
noncomputable def exitOrderingOfTour {V E : Type*} [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (t : G.RootedEulerianTour) : G.ExitOrdering := fun u ↦
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  let s : Finset (Fin (Fintype.card E)) := (G.outEdges u).image φ.symm
  have hs : s.card = G.outdeg u := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, G.outdeg_def]
  let ord := (s.orderIsoOfFin hs).toEquiv
  let eImg : s ≃ G.outEdges u :=
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨φ k, by obtain ⟨e, he, hke⟩ := Finset.mem_image.mp hk; simpa [← hke] using he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨φ.symm e, Finset.mem_image_of_mem _ he⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (φ.symm_apply_apply k)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (φ.apply_symm_apply e) }
  ord.trans eImg

private lemma exitOrderingOfTour_lt_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (t : G.RootedEulerianTour) (u : V) (i j : Fin (G.outdeg u)) :
    (tourEdgeEquiv t.isEulerianCycle t.start).symm (exitOrderingOfTour t u i).val <
      (tourEdgeEquiv t.isEulerianCycle t.start).symm (exitOrderingOfTour t u j).val ↔ i < j := by
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  let s : Finset (Fin (Fintype.card E)) := (G.outEdges u).image φ.symm
  have hs : s.card = G.outdeg u := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, G.outdeg_def]
  have hi : φ.symm (exitOrderingOfTour t u i).val = (s.orderIsoOfFin hs i).val :=
    φ.symm_apply_apply (s.orderIsoOfFin hs i).val
  have hj : φ.symm (exitOrderingOfTour t u j).val = (s.orderIsoOfFin hs j).val :=
    φ.symm_apply_apply (s.orderIsoOfFin hs j).val
  change φ.symm (exitOrderingOfTour t u i).val < φ.symm (exitOrderingOfTour t u j).val ↔ i < j
  rw [hi, hj]
  exact (s.orderIsoOfFin hs).lt_iff_lt

/-- The last-exit edge finset induced by `exitOrderingOfTour t` forms a spanning in-arborescence
rooted at `G.src t.start`. -/
theorem isInArborescence_lastExits_exitOrderingOfTour {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : DirectedMultigraph V E}
    (hpos : ∀ u : V, 0 < G.outdeg u) (t : G.RootedEulerianTour) :
    G.IsInArborescence (G.src t.start)
      (G.lastExits hpos (exitOrderingOfTour t) (G.src t.start)) := by
  let v := G.src t.start
  let π := exitOrderingOfTour t
  let T := G.lastExits hpos π v
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  rw [G.isInArborescence_iff_no_cycle]
  refine ⟨fun e he ↦ G.lastExit_ne_root_of_mem hpos π he,
    fun u hu ↦ G.existsUnique_lastExit_of_ne hpos π hu, ?_⟩
  have hstep_lt : ∀ u w : V,
      (∃ e ∈ T, G.src e = u ∧ G.tgt e = w) → w ≠ v →
      u ≠ v ∧ (φ.symm (G.lastExit π u (hpos u))).val <
        (φ.symm (G.lastExit π w (hpos w))).val := by
    rintro u w ⟨e, he, hsrc, htgt⟩ hwv
    obtain ⟨u', hu'v, rfl⟩ := (G.mem_lastExits hpos π v e).mp he
    rw [G.src_lastExit] at hsrc; subst hsrc
    refine ⟨hu'v, ?_⟩
    let k := φ.symm (G.lastExit π u' (hpos u'))
    have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr t.isEulerianCycle.nonempty_edge
    have hperm_k : t.perm (φ k) = φ (finRotate (Fintype.card E) k) := by
      rw [← tourEdgeEquiv_permCongr_finRotate t.isEulerianCycle t.start, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
    have hk_ne_last : k.val ≠ Fintype.card E - 1 := by
      intro hlast
      rw [finRotate_last_eq hm_pos k hlast,
        tourEdgeEquiv_zero t.isEulerianCycle t.start hm_pos] at hperm_k
      have he_eq : G.lastExit π u' (hpos u') = φ k := (φ.apply_symm_apply _).symm
      rw [← htgt, t.isEulerianCycle.2, he_eq, hperm_k] at hwv
      exact hwv rfl
    have hk1_lt : k.val + 1 < Fintype.card E := by omega
    have hperm : t.perm (G.lastExit π u' (hpos u')) = φ ⟨k.val + 1, hk1_lt⟩ := by
      rw [finRotate_lt_eq k hk1_lt] at hperm_k
      rw [← hperm_k]; congr 1; exact (φ.apply_symm_apply _).symm
    have hmem_out : t.perm (G.lastExit π u' (hpos u')) ∈ G.outEdges w :=
      (G.mem_outEdges w _).mpr ((t.isEulerianCycle.2 _).symm.trans htgt)
    obtain ⟨j, hj⟩ := (π w).surjective ⟨_, hmem_out⟩
    have hj_val : (π w j).val = φ ⟨k.val + 1, hk1_lt⟩ := by
      rw [← hperm]; exact congrArg Subtype.val hj
    have hj_le : j ≤ ⟨G.outdeg w - 1, Nat.sub_lt (hpos w) Nat.one_pos⟩ :=
      Nat.le_sub_one_of_lt j.isLt
    have hle_rank : (φ.symm (π w j).val).val ≤ (φ.symm (G.lastExit π w (hpos w))).val := by
      rcases eq_or_lt_of_le hj_le with rfl | hjlt
      · exact le_rfl
      · exact ((exitOrderingOfTour_lt_iff t w j
          ⟨G.outdeg w - 1, Nat.sub_lt (hpos w) Nat.one_pos⟩).mpr hjlt).le
    rw [hj_val, φ.symm_apply_apply] at hle_rank
    exact lt_of_lt_of_le (Nat.lt_succ_self k.val) hle_rank
  have htrans_lt : ∀ a b : V,
      Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) a b →
      b ≠ v → a ≠ v ∧ (φ.symm (G.lastExit π a (hpos a))).val <
        (φ.symm (G.lastExit π b (hpos b))).val := by
    intro a b hab
    induction hab with
    | single h => exact hstep_lt _ _ h
    | @tail b c _ hbc ih =>
      intro hc; obtain ⟨hb, hbc_lt⟩ := hstep_lt b c hbc hc
      obtain ⟨ha, hab_lt⟩ := ih hb; exact ⟨ha, hab_lt.trans hbc_lt⟩
  intro x hcyc
  obtain ⟨z, ⟨e, he, hsrc, _⟩, _⟩ := Relation.TransGen.head'_iff.mp hcyc
  exact (htrans_lt x x hcyc (hsrc ▸ G.lastExit_ne_root_of_mem hpos π he)).2.ne rfl

end ExitOrderingOfTour

section GreedyWalk

/-- One greedy step along exit ordering `π`, advancing from vertex `s.1` along its least unused
outgoing edge and incrementing its exit counter. -/
def greedyStep {V E : Type*} [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (π : G.ExitOrdering) (s : V × (V → ℕ)) : V × (V → ℕ) :=
  if h : s.2 s.1 < G.outdeg s.1 then
    (G.tgt (π s.1 ⟨s.2 s.1, h⟩).val, Function.update s.2 s.1 (s.2 s.1 + 1))
  else s

/-- State `(w_k, c_k)` after `k` steps of the greedy walk starting at `v` with zero counters. -/
def greedyState {V E : Type*} [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (π : G.ExitOrdering) (v : V) (k : ℕ) : V × (V → ℕ) :=
  (greedyStep G π)^[k] (v, fun _ ↦ 0)

private lemma exitIdx_congr {V E : Type*} [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (π : G.ExitOrdering) {u₁ u₂ : V} (h : u₁ = u₂) (e₁ e₂ : E) (he : e₁ = e₂)
    (h₁ : e₁ ∈ G.outEdges u₁) (h₂ : e₂ ∈ G.outEdges u₂) :
    ((π u₁).symm ⟨e₁, h₁⟩).val = ((π u₂).symm ⟨e₂, h₂⟩).val := by
  subst h he; rfl

private def usedEdges {V E : Type*} [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (π : G.ExitOrdering) (c : V → ℕ) : Finset E :=
  Finset.univ.filter fun e ↦
    ((π (G.src e)).symm ⟨e, (G.mem_outEdges (G.src e) e).mpr rfl⟩).val < c (G.src e)

private lemma mem_usedEdges_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (c : V → ℕ) (e : E) :
    e ∈ usedEdges G π c ↔
      ((π (G.src e)).symm ⟨e, (G.mem_outEdges (G.src e) e).mpr rfl⟩).val < c (G.src e) := by
  simp [usedEdges]

private lemma usedEdges_zero {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) :
    usedEdges G π (fun _ ↦ 0) = ∅ := by
  ext e; simp [mem_usedEdges_iff]

private lemma usedEdges_update {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (c : V → ℕ)
    {u : V} (hu : c u < G.outdeg u) :
    let e₀ := (π u ⟨c u, hu⟩).val
    e₀ ∉ usedEdges G π c ∧
      usedEdges G π (Function.update c u (c u + 1)) = insert e₀ (usedEdges G π c) := by
  intro e₀
  have hsrc₀ : G.src e₀ = u := (G.mem_outEdges u e₀).mp (π u ⟨c u, hu⟩).property
  have hidx₀ :
      ((π (G.src e₀)).symm ⟨e₀, (G.mem_outEdges (G.src e₀) e₀).mpr rfl⟩).val = c u := by
    rw [exitIdx_congr G π hsrc₀ e₀ e₀ rfl _ (π u ⟨c u, hu⟩).property]
    exact congrArg Fin.val ((π u).symm_apply_apply ⟨c u, hu⟩)
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · rw [mem_usedEdges_iff, hidx₀, hsrc₀] at hmem; exact Nat.lt_irrefl _ hmem
  · ext e; rw [Finset.mem_insert, mem_usedEdges_iff, mem_usedEdges_iff]
    by_cases hsrc : G.src e = u
    · have hupd : Function.update c u (c u + 1) (G.src e) = c u + 1 := by
        rw [hsrc, Function.update_self]
      have hcu : c (G.src e) = c u := by rw [hsrc]
      rw [hupd, hcu]
      rcases eq_or_ne e e₀ with rfl | hne
      · rw [hidx₀]; simp
      · have hne_idx :
            ((π (G.src e)).symm ⟨e, (G.mem_outEdges _ _).mpr rfl⟩).val ≠ c u := fun h ↦ by
          rw [exitIdx_congr G π hsrc e e rfl _ ((G.mem_outEdges u e).mpr hsrc)] at h
          have heq := congrArg (fun x ↦ (π u x).val) (Fin.ext h :
            (π u).symm ⟨e, (G.mem_outEdges u e).mpr hsrc⟩ = ⟨c u, hu⟩)
          simp only [(π u).apply_symm_apply] at heq; exact hne heq
        exact ⟨fun hlt ↦ Or.inr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne_idx),
          fun h ↦ h.elim (fun heq ↦ absurd heq hne) Nat.lt_succ_of_lt⟩
    · rw [Function.update_of_ne hsrc]
      exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hsrc₀) hsrc) id⟩

private def usedIndeg {V E : Type*} [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (π : G.ExitOrdering) (c : V → ℕ) (x : V) : ℕ :=
  ((usedEdges G π c).filter fun e ↦ G.tgt e = x).card

private lemma usedIndeg_le_indeg {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (c : V → ℕ) (x : V) :
    usedIndeg G π c x ≤ G.indeg x := by
  rw [usedIndeg, G.indeg_def, G.inEdges_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

private lemma usedIndeg_update {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (c : V → ℕ)
    {u : V} (hu : c u < G.outdeg u) (x : V) :
    let e₀ := (π u ⟨c u, hu⟩).val
    usedIndeg G π (Function.update c u (c u + 1)) x =
      usedIndeg G π c x + (if G.tgt e₀ = x then 1 else 0) := by
  classical
  intro e₀
  obtain ⟨hnot, hins⟩ := usedEdges_update G π c hu
  dsimp only [usedIndeg]; rw [hins, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem fun h ↦ hnot (Finset.mem_filter.mp h).1
  · rfl

private lemma card_usedEdges_eq_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering)
    (c : V → ℕ) (hc : ∀ u : V, c u ≤ G.outdeg u) :
    (usedEdges G π c).card = ∑ u : V, c u := by
  rw [Finset.card_eq_sum_card_fiberwise (f := G.src) (s := usedEdges G π c)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_range (c u)]
  refine Finset.card_bij (fun e he ↦ ((π u).symm ⟨e, (G.mem_outEdges u e).mpr
      (Finset.mem_filter.mp he).2⟩).val)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ _ heq ↦ ?_) (fun j hj ↦ ?_)
  · have hm := (mem_usedEdges_iff G π c e).mp (Finset.mem_filter.mp he).1
    have hsrc : G.src e = u := (Finset.mem_filter.mp he).2
    rw [Finset.mem_range, ← exitIdx_congr G π hsrc e e rfl
      ((G.mem_outEdges (G.src e) e).mpr rfl) ((G.mem_outEdges u e).mpr hsrc)]
    rw [← hsrc]; exact hm
  · exact congrArg Subtype.val ((π u).symm.injective (Fin.ext heq))
  · rw [Finset.mem_range] at hj
    have hj_lt : j < G.outdeg u := lt_of_lt_of_le hj (hc u)
    let e := (π u ⟨j, hj_lt⟩).val
    have hsrc : G.src e = u := (G.mem_outEdges u e).mp (π u ⟨j, hj_lt⟩).property
    have hidx : ((π u).symm ⟨e, (G.mem_outEdges u e).mpr hsrc⟩).val = j :=
      congrArg Fin.val ((π u).symm_apply_apply ⟨j, hj_lt⟩)
    refine ⟨e, Finset.mem_filter.mpr ⟨?_, hsrc⟩, hidx⟩
    rw [mem_usedEdges_iff, exitIdx_congr G π hsrc e e rfl _ ((G.mem_outEdges u e).mpr hsrc),
      hidx, hsrc]
    exact hj

private lemma greedyState_invariants {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (v : V) (k : ℕ) :
    (∀ u : V, (greedyState G π v k).2 u ≤ G.outdeg u) ∧
      (usedEdges G π (greedyState G π v k).2).card ≤ k ∧
      ∀ x : V, usedIndeg G π (greedyState G π v k).2 x + (if x = v then 1 else 0) =
        (greedyState G π v k).2 x + (if x = (greedyState G π v k).1 then 1 else 0) := by
  classical
  induction k with
  | zero =>
    change (∀ u : V, (0 : ℕ) ≤ G.outdeg u) ∧ (usedEdges G π (fun _ ↦ 0)).card ≤ 0 ∧
      ∀ x : V, usedIndeg G π (fun _ ↦ 0) x + (if x = v then 1 else 0) =
        0 + (if x = v then 1 else 0)
    refine ⟨fun _ ↦ Nat.zero_le _, by rw [usedEdges_zero]; simp, fun x ↦ ?_⟩
    simp [usedIndeg, usedEdges_zero]
  | succ k ih =>
    obtain ⟨hle, hcard, hkir⟩ := ih
    have hnext : greedyState G π v (k + 1) = greedyStep G π (greedyState G π v k) := by
      dsimp only [greedyState]; rw [Function.iterate_succ_apply']
    rw [hnext]; dsimp only [greedyStep]
    split_ifs with hlt
    · obtain ⟨hnot, hins⟩ := usedEdges_update G π (greedyState G π v k).2 hlt
      dsimp only
      refine ⟨fun u ↦ ?_, ?_, fun x ↦ ?_⟩
      · by_cases hu : u = (greedyState G π v k).1
        · subst hu; rw [Function.update_self]; exact hlt
        · rw [Function.update_of_ne hu]; exact hle u
      · rw [hins, Finset.card_insert_of_notMem hnot]; omega
      · rw [usedIndeg_update G π (greedyState G π v k).2 hlt x]
        have hkx := hkir x
        by_cases htg : G.tgt (π (greedyState G π v k).1
            ⟨(greedyState G π v k).2 (greedyState G π v k).1, hlt⟩).val = x
        · simp only [htg, ↓reduceIte]
          by_cases hu : x = (greedyState G π v k).1
          · subst hu; rw [Function.update_self]; simp only [↓reduceIte] at hkx; omega
          · rw [Function.update_of_ne hu]; simp only [hu, ↓reduceIte, add_zero] at hkx; omega
        · simp only [htg, Ne.symm htg, ↓reduceIte, add_zero]
          by_cases hu : x = (greedyState G π v k).1
          · subst hu; rw [Function.update_self]; simp only [↓reduceIte] at hkx; omega
          · rw [Function.update_of_ne hu]; simp only [hu, ↓reduceIte, add_zero] at hkx; omega
    · refine ⟨hle, hcard.trans (Nat.le_succ k), hkir⟩

private lemma greedyState_no_stall_aux {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) (k : ℕ)
    (hstall : G.outdeg (greedyState G π v k).1 ≤ (greedyState G π v k).2 (greedyState G π v k).1) :
    (greedyState G π v k).1 = v ∧
      (∀ u : V, (greedyState G π v k).2 u = G.outdeg u) ∧
      Fintype.card E ≤ k := by
  obtain ⟨hle, hcard, hkir⟩ := greedyState_invariants G π v k
  have hck_eq : (greedyState G π v k).2 (greedyState G π v k).1 =
      G.outdeg (greedyState G π v k).1 :=
    le_antisymm (hle _) hstall
  have hkir_w := hkir (greedyState G π v k).1
  have hin_w := usedIndeg_le_indeg G π (greedyState G π v k).2 (greedyState G π v k).1
  rw [hbal _] at hin_w
  have hwk_v : (greedyState G π v k).1 = v := by
    by_contra hne
    simp only [hne, ite_false, add_zero, ite_true, hck_eq] at hkir_w
    omega
  have hin_eq : ∀ x : V, usedIndeg G π (greedyState G π v k).2 x = (greedyState G π v k).2 x :=
    fun x ↦ by have hx := hkir x; rw [hwk_v] at hx; omega
  have hU_false : ∀ u : V, ¬ ((greedyState G π v k).2 u < G.outdeg u) := fun u hUu ↦ by
    have hUv : ¬ ((greedyState G π v k).2 v < G.outdeg v) := by
      have h1 := congrArg (greedyState G π v k).2 hwk_v
      have h2 := congrArg G.outdeg hwk_v
      rw [← h1, ← h2]
      exact not_lt.mpr hck_eq.ge
    have hU_step : ∀ a b : V,
        (∃ e ∈ G.lastExits hpos π v, G.src e = a ∧ G.tgt e = b) →
        (greedyState G π v k).2 a < G.outdeg a → (greedyState G π v k).2 b < G.outdeg b := by
      rintro a b ⟨e, he, hsrc, htgt⟩ hUa
      obtain ⟨a', _, rfl⟩ := (G.mem_lastExits hpos π v e).mp he
      rw [G.src_lastExit] at hsrc; subst hsrc
      let e₀ := G.lastExit π a' (hpos a')
      have he₀_not : e₀ ∉ usedEdges G π (greedyState G π v k).2 := by
        intro hmem; rw [mem_usedEdges_iff] at hmem
        have hsrc₀ : G.src e₀ = a' := G.src_lastExit π a' (hpos a')
        have hidx₀ :
            ((π (G.src e₀)).symm ⟨e₀, (G.mem_outEdges (G.src e₀) e₀).mpr rfl⟩).val =
              G.outdeg a' - 1 := by
          rw [exitIdx_congr G π hsrc₀ e₀ e₀ rfl _
            (π a' ⟨G.outdeg a' - 1, Nat.sub_lt (hpos a') Nat.one_pos⟩).property]
          exact congrArg Fin.val ((π a').symm_apply_apply _)
        rw [hidx₀, hsrc₀] at hmem
        have hle_a' : (greedyState G π v k).2 a' ≤ G.outdeg a' - 1 :=
          (Nat.lt_iff_le_pred (hpos a')).mp hUa
        omega
      have he₀_in : e₀ ∈ G.inEdges b := (G.mem_inEdges b e₀).mpr htgt
      have hcard_lt : usedIndeg G π (greedyState G π v k).2 b < G.indeg b := by
        rw [usedIndeg, G.indeg_def]
        exact Finset.card_lt_card
          ⟨fun e hmem ↦ (G.mem_inEdges b e).mpr (Finset.mem_filter.mp hmem).2,
            fun hsub ↦ he₀_not (Finset.mem_filter.mp (hsub he₀_in)).1⟩
      rw [← hin_eq b, ← hbal b]; exact hcard_lt
    have hreach := harb.2.2 u
    have hU_end : (greedyState G π v k).2 v < G.outdeg v := by
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact hUu
      | @head a b hab _ ih => exact ih (hU_step a b hab hUu)
    exact hUv hU_end
  have hall_u : ∀ u : V, (greedyState G π v k).2 u = G.outdeg u :=
    fun u ↦ le_antisymm (hle u) (not_lt.mp (hU_false u))
  refine ⟨hwk_v, hall_u, ?_⟩
  have hsum_c : (usedEdges G π (greedyState G π v k).2).card = ∑ u : V, G.outdeg u := by
    rw [card_usedEdges_eq_sum G π _ hle]
    exact Finset.sum_congr rfl fun u _ ↦ hall_u u
  rw [G.sum_outdeg_eq_card] at hsum_c
  exact hsum_c ▸ hcard

/-- Before step `|E|`, the greedy walk never stalls at its current vertex. -/
theorem greedyState_lt_outdeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) {k : ℕ} (hk : k < Fintype.card E) :
    (greedyState G π v k).2 (greedyState G π v k).1 < G.outdeg (greedyState G π v k).1 := by
  by_contra hnot
  have hstall := greedyState_no_stall_aux hbal hpos harb k (not_lt.mp hnot)
  omega

private lemma greedyState_last_eq_root {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) :
    (greedyState G π v (Fintype.card E)).1 = v := by
  have hcard_eq : ∀ k ≤ Fintype.card E,
      (usedEdges G π (greedyState G π v k).2).card = k := fun k hk ↦ by
    induction k with
    | zero => exact Finset.card_eq_zero.mpr (usedEdges_zero G π)
    | succ k ih =>
      have hk_lt : k < Fintype.card E := by omega
      have hlt := greedyState_lt_outdeg hbal hpos harb hk_lt
      have hnext : greedyState G π v (k + 1) = greedyStep G π (greedyState G π v k) := by
        dsimp only [greedyState]; rw [Function.iterate_succ_apply']
      rw [hnext]; dsimp only [greedyStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
      obtain ⟨hnot, hins⟩ := usedEdges_update G π _ hlt
      rw [hins, Finset.card_insert_of_notMem hnot, ih (Nat.le_of_lt hk_lt)]
  have hle := (greedyState_invariants G π v (Fintype.card E)).1
  have hsum : ∑ u : V, (greedyState G π v (Fintype.card E)).2 u = ∑ u : V, G.outdeg u := by
    rw [← card_usedEdges_eq_sum G π _ hle, hcard_eq (Fintype.card E) le_rfl, G.sum_outdeg_eq_card]
  have hall_eq : ∀ u : V, (greedyState G π v (Fintype.card E)).2 u = G.outdeg u := by
    intro u; by_contra hne
    have hlt_u : (greedyState G π v (Fintype.card E)).2 u < G.outdeg u :=
      lt_of_le_of_ne (hle u) hne
    have hlt_sum := Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨u, Finset.mem_univ u, hlt_u⟩
    omega
  exact (greedyState_no_stall_aux hbal hpos harb (Fintype.card E) (hall_eq _).ge).1

/-- Exit counters along `greedyState` are monotone nondecreasing in the step count `k`. -/
theorem greedyState_mono {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (π : G.ExitOrdering) (v u : V) :
    Monotone (fun k ↦ (greedyState G π v k).2 u) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hnext : greedyState G π v (k + 1) = greedyStep G π (greedyState G π v k) := by
    dsimp only [greedyState]; rw [Function.iterate_succ_apply']
  rw [hnext]; dsimp only [greedyStep]
  split_ifs with hlt
  · dsimp only
    by_cases hu : u = (greedyState G π v k).1
    · subst hu; rw [Function.update_self]; exact Nat.le_succ _
    · rw [Function.update_of_ne hu]
  · exact le_rfl

/-- Traversal bijection `Fin (Fintype.card E) ≃ E` produced by the greedy walk along exit
ordering `π` starting at root `v` when `G.lastExits hpos π v` is a spanning in-arborescence. -/
noncomputable def walkEdgeEquiv {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) : Fin (Fintype.card E) ≃ E := by
  let seq : Fin (Fintype.card E) → E := fun k ↦
    (π (greedyState G π v k.val).1
      ⟨(greedyState G π v k.val).2 (greedyState G π v k.val).1,
        greedyState_lt_outdeg hbal hpos harb k.isLt⟩).val
  have hinj : Function.Injective seq := by
    intro j k heq
    wlog hjk : j.val ≤ k.val generalizing j k
    · exact (this heq.symm (le_of_not_ge hjk)).symm
    rcases eq_or_lt_of_le hjk with h | hlt
    · exact Fin.ext h
    · exfalso
      have hj_src : G.src (seq j) = (greedyState G π v j.val).1 :=
        (G.mem_outEdges _ _).mp (π _ _).property
      have hk_src : G.src (seq k) = (greedyState G π v k.val).1 :=
        (G.mem_outEdges _ _).mp (π _ _).property
      have hw : (greedyState G π v j.val).1 = (greedyState G π v k.val).1 :=
        hj_src.symm.trans ((congrArg G.src heq).trans hk_src)
      let u := (greedyState G π v j.val).1
      have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (i₁ : Fin (G.outdeg u₁))
          (i₂ : Fin (G.outdeg u₂)), (π u₁ i₁).val = (π u₂ i₂).val → i₁.val = i₂.val := by
        rintro u₁ _ rfl i₁ i₂ hpi; exact congrArg Fin.val ((π u₁).injective (Subtype.ext hpi))
      have hidx : (greedyState G π v j.val).2 u = (greedyState G π v k.val).2 u :=
        (hcongr hw ⟨(greedyState G π v j.val).2 u, greedyState_lt_outdeg hbal hpos harb j.isLt⟩
          ⟨(greedyState G π v k.val).2 (greedyState G π v k.val).1,
            greedyState_lt_outdeg hbal hpos harb k.isLt⟩ heq).trans
          (congrArg (greedyState G π v k.val).2 hw.symm)
      have hlt_j : (greedyState G π v j.val).2 u < (greedyState G π v (j.val + 1)).2 u := by
        have hnext : greedyState G π v (j.val + 1) = greedyStep G π (greedyState G π v j.val) := by
          dsimp only [greedyState]; rw [Function.iterate_succ_apply']
        rw [hnext]; dsimp only [greedyStep]
        rw [dite_eq_left_of_eq_true (eq_true (greedyState_lt_outdeg hbal hpos harb j.isLt))]
        dsimp only; rw [Function.update_self]; exact Nat.lt_succ_self _
      have hmono := greedyState_mono G π v u (by omega : j.val + 1 ≤ k.val)
      dsimp only at hmono; omega
  exact Equiv.ofBijective seq ((Fintype.bijective_iff_injective_and_card seq).mpr
    ⟨hinj, Fintype.card_fin _⟩)

private lemma walkEdgeEquiv_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) (k : Fin (Fintype.card E)) :
    walkEdgeEquiv hbal hpos harb k =
      (π (greedyState G π v k.val).1
        ⟨(greedyState G π v k.val).2 (greedyState G π v k.val).1,
          greedyState_lt_outdeg hbal hpos harb k.isLt⟩).val :=
  rfl

private lemma walkEdgeEquiv_tgt_eq_next_vert {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) {v : V} {π : G.ExitOrdering}
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) (k : Fin (Fintype.card E)) :
    G.tgt (walkEdgeEquiv hbal hpos harb k) = (greedyState G π v (k.val + 1)).1 := by
  have hnext : greedyState G π v (k.val + 1) = greedyStep G π (greedyState G π v k.val) := by
    dsimp only [greedyState]; rw [Function.iterate_succ_apply']
  rw [hnext]; dsimp only [greedyStep]
  rw [dite_eq_left_of_eq_true (eq_true (greedyState_lt_outdeg hbal hpos harb k.isLt))]
  rfl

end GreedyWalk

section BESTBijection

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private lemma orderIso_fin_eq {n : ℕ} {s : Type*} [LinearOrder s] (f₁ f₂ : Fin n ≃o s) :
    f₁ = f₂ := by
  let φ : Fin n ≃o Fin n := f₁.trans f₂.symm
  have hφ : ∀ i : Fin n, φ i = i := fun i ↦ by
    have hbij : (Finset.univ.filter (fun j : Fin n ↦ j ≤ i)).card =
        (Finset.univ.filter (fun y : Fin n ↦ y ≤ φ i)).card :=
      Finset.card_bij (fun j _ ↦ φ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          φ.monotone (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun y hy ↦ ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (φ.le_iff_le.mp (by simpa using (Finset.mem_filter.mp hy).2))⟩,
          φ.apply_symm_apply y⟩)
    have hcard : ∀ k : Fin n, (Finset.univ.filter (fun x : Fin n ↦ x ≤ k)).card = k.val + 1 := by
      intro k
      have hset : Finset.univ.filter (fun x : Fin n ↦ x ≤ k) = Finset.Iic k := by ext x; simp
      rw [hset, Fin.card_Iic]
    rw [hcard i, hcard (φ i)] at hbij
    exact Fin.ext (Nat.succ.inj hbij).symm
  exact RelIso.ext fun i ↦ (f₂.apply_symm_apply (f₁ i)).symm.trans (congrArg f₂ (hφ i))

/-- The permutation induced by `walkEdgeEquiv` and `finRotate` is an Eulerian cycle of `G`. -/
theorem tourOfLastExitArborescence_isEulerianCycle {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) [Nonempty V]
    (p : {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)}) :
    G.IsEulerianCycle ((walkEdgeEquiv hbal hpos p.property).permCongr (finRotate
        (Fintype.card E))) := by
  let v := p.val.1; let π := p.val.2; let harb := p.property; let seq :=
      walkEdgeEquiv hbal hpos harb
  have hm_pos : 0 < Fintype.card E := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [← G.sum_outdeg_eq_card]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v₀, Finset.mem_univ _, hpos v₀⟩
  refine ⟨?_, fun e ↦ ?_⟩
  · rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne'
  · obtain ⟨k, rfl⟩ := seq.surjective e
    rw [walkEdgeEquiv_tgt_eq_next_vert hbal hpos harb k, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt k.isLt) with hlast | hlt
    · have hk1_eq : k.val + 1 = Fintype.card E := by omega
      rw [finRotate_last_eq hm_pos k hlast, hk1_eq, greedyState_last_eq_root hbal hpos harb,
        walkEdgeEquiv_apply]
      exact ((G.mem_outEdges _ _).mp (π _ _).property).symm
    · have hk1 : k.val + 1 < Fintype.card E := by omega
      rw [finRotate_lt_eq k hk1, walkEdgeEquiv_apply]
      exact ((G.mem_outEdges _ _).mp (π _ _).property).symm

/-- Rooted Eulerian tour reconstructed by the greedy walk from `(v, π)` when `G.lastExits hpos π v`
is a `v`-rooted spanning in-arborescence. -/
noncomputable def tourOfLastExitArborescence {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) [Nonempty V]
    (p : {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)}) :
    G.RootedEulerianTour :=
  have hm_pos : 0 < Fintype.card E := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [← G.sum_outdeg_eq_card]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v₀, Finset.mem_univ _, hpos v₀⟩
  { start := walkEdgeEquiv hbal hpos p.property ⟨0, hm_pos⟩
    perm := (walkEdgeEquiv hbal hpos p.property).permCongr (finRotate (Fintype.card E))
    isEulerianCycle := tourOfLastExitArborescence_isEulerianCycle hbal hpos p }

/-- Left inverse theorem for `DirectedMultigraph.bestTourEquivLastExitArborescence`. -/
theorem bestTourEquivLastExitArborescence_left_inv {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) [Nonempty V]
    (t : G.RootedEulerianTour) :
    tourOfLastExitArborescence hbal hpos
      ⟨(G.src t.start, exitOrderingOfTour t),
        isInArborescence_lastExits_exitOrderingOfTour hpos t⟩ = t := by
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  let π := exitOrderingOfTour t
  let v := G.src t.start
  have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr t.isEulerianCycle.nonempty_edge
  have harb := isInArborescence_lastExits_exitOrderingOfTour hpos t
  let seq := walkEdgeEquiv hbal hpos harb
  have hwalk : ∀ k (hk : k < Fintype.card E),
      seq ⟨k, hk⟩ = φ ⟨k, hk⟩ ∧
        ∀ u : V, (greedyState G π v k).2 u =
          (Finset.univ.filter (fun j : Fin (Fintype.card E) ↦
            j.val < k ∧ G.src (φ j) = u)).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hk_state : ∀ u : V, (greedyState G π v k).2 u =
          (Finset.univ.filter (fun j : Fin (Fintype.card E) ↦
            j.val < k ∧ G.src (φ j) = u)).card := by
        rcases k with _ | k
        · intro u; simp [greedyState]
        · obtain ⟨hseq_k, hc_k⟩ := ih k (Nat.lt_succ_self k) (by omega)
          have hnext : greedyState G π v (k + 1) = greedyStep G π (greedyState G π v k) := by
            dsimp only [greedyState]; rw [Function.iterate_succ_apply']
          have hlt_k := greedyState_lt_outdeg hbal hpos harb (by omega : k < Fintype.card E)
          have hsrc_k : (greedyState G π v k).1 = G.src (φ ⟨k, by omega⟩) := by
            rw [← hseq_k, walkEdgeEquiv_apply]; exact ((G.mem_outEdges _ _).mp
                (π _ _).property).symm
          intro u
          rw [hnext]; dsimp only [greedyStep]
          rw [dite_eq_left_of_eq_true (eq_true hlt_k)]; dsimp only
          by_cases hu : u = (greedyState G π v k).1
          · subst hu; rw [Function.update_self, hc_k]
            have hsplit : Finset.univ.filter (fun j : Fin (Fintype.card E) ↦
                  j.val < k + 1 ∧ G.src (φ j) = (greedyState G π v k).1) =
                insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (Fintype.card E) ↦
                  j.val < k ∧ G.src (φ j) = (greedyState G π v k).1)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              exact ⟨fun ⟨hj_lt, hj_src⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj_lt).elim
                  (fun h ↦ Or.inr ⟨h, hj_src⟩) (fun h ↦ Or.inl (Fin.ext h)),
                fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨Nat.lt_succ_self k, hsrc_k.symm⟩)
                  fun ⟨hlt, hj_src⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hj_src⟩⟩
            rw [hsplit, Finset.card_insert_of_notMem (by simp)]
          · rw [Function.update_of_ne hu, hc_k]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_left fun hsrc_j ↦ ?_
            have hj_ne : j.val ≠ k := fun h ↦ by
              have hjk : j = ⟨k, by omega⟩ := Fin.ext h
              rw [hjk, ← hsrc_k] at hsrc_j; exact hu hsrc_j.symm
            omega
      have hvert_k : (greedyState G π v k).1 = G.src (φ ⟨k, hk⟩) := by
        rcases k with _ | k
        · rfl
        · obtain ⟨hseq_k, _⟩ := ih k (Nat.lt_succ_self k) (by omega)
          rw [← walkEdgeEquiv_tgt_eq_next_vert hbal hpos harb ⟨k, by omega⟩, hseq_k,
            t.isEulerianCycle.2]
          have hperm : t.perm (φ ⟨k, by omega⟩) = φ ⟨k + 1, hk⟩ := by simp [φ, pow_succ']
          rw [hperm]
      refine ⟨?_, hk_state⟩
      let uk := G.src (φ ⟨k, hk⟩)
      have hmem_k : φ ⟨k, hk⟩ ∈ G.outEdges uk := (G.mem_outEdges uk _).mpr rfl
      let i₀ : Fin (G.outdeg uk) := (π uk).symm ⟨φ ⟨k, hk⟩, hmem_k⟩
      have hi₀_card : (Finset.univ.filter (fun i : Fin (G.outdeg uk) ↦ i < i₀)).card = i₀.val := by
        have hfilt : Finset.univ.filter (fun i : Fin (G.outdeg uk) ↦ i < i₀) =
            (Finset.range i₀.val).attach.image fun j ↦
              ⟨j.val, lt_of_lt_of_le (Finset.mem_range.mp j.property) i₀.isLt.le⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Fin.ext_iff, Fin.lt_def]
          exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
            fun ⟨j, hj⟩ ↦ hj ▸ Finset.mem_range.mp j.property⟩
        rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      have hbij : (Finset.univ.filter (fun i : Fin (G.outdeg uk) ↦ i < i₀)).card =
          (Finset.univ.filter (fun j : Fin (Fintype.card E) ↦
            j.val < k ∧ G.src (φ j) = uk)).card := by
        refine Finset.card_bij (fun i _ ↦ φ.symm (π uk i).val)
          (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun j hj ↦ ?_)
        · have hlt_φ := (exitOrderingOfTour_lt_iff t uk i i₀).mpr (Finset.mem_filter.mp hi).2
          have hi₀_val : (π uk i₀).val = φ ⟨k, hk⟩ :=
            congrArg Subtype.val ((π uk).apply_symm_apply ⟨φ ⟨k, hk⟩, hmem_k⟩)
          change φ.symm (π uk i).val < φ.symm (π uk i₀).val at hlt_φ
          rw [hi₀_val, φ.symm_apply_apply] at hlt_φ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_φ, by
            rw [φ.apply_symm_apply]; exact (G.mem_outEdges uk _).mp (π uk i).property⟩
        · exact (π uk).injective (Subtype.ext (φ.symm.injective heq))
        · obtain ⟨_, hj_lt, hj_src⟩ := Finset.mem_filter.mp hj
          let e := φ j
          have hmem_e : e ∈ G.outEdges uk := (G.mem_outEdges uk e).mpr hj_src
          refine ⟨(π uk).symm ⟨e, hmem_e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← exitOrderingOfTour_lt_iff t uk]
            have h1 : (π uk ((π uk).symm ⟨e, hmem_e⟩)).val = e :=
              congrArg Subtype.val ((π uk).apply_symm_apply ⟨e, hmem_e⟩)
            have h2 : (π uk i₀).val = φ ⟨k, hk⟩ :=
              congrArg Subtype.val ((π uk).apply_symm_apply ⟨φ ⟨k, hk⟩, hmem_k⟩)
            change φ.symm (π uk ((π uk).symm ⟨e, hmem_e⟩)).val < φ.symm (π uk i₀).val
            rw [h1, h2, φ.symm_apply_apply, φ.symm_apply_apply]
            exact hj_lt
          · simp [e]
      have hi₀_eq : (greedyState G π v k).2 uk = i₀.val := by
        rw [hk_state uk, ← hbij, hi₀_card]
      rw [walkEdgeEquiv_apply]
      have hpi_congr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (i₁ : Fin (G.outdeg u₁))
          (i₂ : Fin (G.outdeg u₂)), i₁.val = i₂.val → (π u₁ i₁).val = (π u₂ i₂).val := by
        rintro u₁ _ rfl ⟨a, _⟩ ⟨b, _⟩ hab
        dsimp only at hab; subst hab; rfl
      have hsub : (π (greedyState G π v k).1
          ⟨(greedyState G π v k).2 (greedyState G π v k).1,
            greedyState_lt_outdeg hbal hpos harb hk⟩).val = (π uk i₀).val :=
        hpi_congr hvert_k _ i₀ ((congrArg (greedyState G π v k).2 hvert_k).trans hi₀_eq)
      rw [hsub]
      exact congrArg Subtype.val ((π uk).apply_symm_apply ⟨φ ⟨k, hk⟩, hmem_k⟩)
  have hseq_eq : seq = φ := Equiv.ext fun k ↦ (hwalk k.val k.isLt).1
  apply RootedEulerianTour.ext
  · change seq ⟨0, hm_pos⟩ = t.start
    rw [hseq_eq]; exact tourEdgeEquiv_zero t.isEulerianCycle t.start hm_pos
  · change seq.permCongr (finRotate (Fintype.card E)) = t.perm
    rw [hseq_eq]; exact tourEdgeEquiv_permCongr_finRotate t.isEulerianCycle t.start

/-- Right inverse theorem for `DirectedMultigraph.bestTourEquivLastExitArborescence`. -/
theorem bestTourEquivLastExitArborescence_right_inv {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) [Nonempty V]
    (p : {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)}) :
    (⟨(G.src (tourOfLastExitArborescence hbal hpos p).start,
        exitOrderingOfTour (tourOfLastExitArborescence hbal hpos p)),
      isInArborescence_lastExits_exitOrderingOfTour hpos
        (tourOfLastExitArborescence hbal hpos p)⟩ :
      {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)}) = p := by
  apply Subtype.ext
  let v := p.val.1; let π := p.val.2; let harb := p.property
  let seq := walkEdgeEquiv hbal hpos harb; let t := tourOfLastExitArborescence hbal hpos p
  have hm_pos : 0 < Fintype.card E := by
    rw [← G.sum_outdeg_eq_card]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v, Finset.mem_univ _, hpos v⟩
  have hφ_seq : tourEdgeEquiv t.isEulerianCycle t.start = seq := by
    ext k; rw [tourEdgeEquiv_apply]
    have hpow : ∀ j (hj : j < Fintype.card E), (t.perm ^ j) t.start = seq ⟨j, hj⟩ := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj; have hprev := ih (Nat.lt_of_succ_lt hj)
        rw [pow_succ', Equiv.Perm.mul_apply, hprev]
        change seq.permCongr (finRotate (Fintype.card E)) (seq ⟨j, by omega⟩) = seq ⟨j + 1, hj⟩
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, finRotate_lt_eq ⟨j, by omega⟩ hj]
    exact hpow k.val k.isLt
  have hsrc0 : G.src t.start = v := by
    change G.src (seq ⟨0, hm_pos⟩) = v; rw [walkEdgeEquiv_apply]
    exact (G.mem_outEdges v _).mp (π _ _).property
  refine Prod.ext hsrc0 ?_
  funext u
  have hpi_congr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (i₁ : Fin (G.outdeg u₁))
      (i₂ : Fin (G.outdeg u₂)), (π u₁ i₁).val = (π u₂ i₂).val → i₁.val = i₂.val := by
    rintro u₁ _ rfl i₁ i₂ hpi; exact congrArg Fin.val ((π u₁).injective (Subtype.ext hpi))
  have hord : ∀ i j : Fin (G.outdeg u),
      (seq.symm (π u i).val).val < (seq.symm (π u j).val).val ↔ i < j := by
    have hinc : ∀ a b : Fin (G.outdeg u), a < b →
        (seq.symm (π u a).val).val < (seq.symm (π u b).val).val := by
      intro a b hab
      let ka := seq.symm (π u a).val; let kb := seq.symm (π u b).val
      have hka : seq ka = (π u a).val := seq.apply_symm_apply _
      have hkb : seq kb = (π u b).val := seq.apply_symm_apply _
      have hwa : (greedyState G π v ka.val).1 = u := by
        have hsrc_seq : G.src (seq ka) = (greedyState G π v ka.val).1 := by
          change G.src (walkEdgeEquiv hbal hpos harb ka) = _
          rw [walkEdgeEquiv_apply]
          exact (G.mem_outEdges _ _).mp (π _ _).property
        rw [← hsrc_seq, hka]
        exact (G.mem_outEdges u _).mp (π u a).property
      have hwb : (greedyState G π v kb.val).1 = u := by
        have hsrc_seq : G.src (seq kb) = (greedyState G π v kb.val).1 := by
          change G.src (walkEdgeEquiv hbal hpos harb kb) = _
          rw [walkEdgeEquiv_apply]
          exact (G.mem_outEdges _ _).mp (π _ _).property
        rw [← hsrc_seq, hkb]
        exact (G.mem_outEdges u _).mp (π u b).property
      have hca : (greedyState G π v ka.val).2 u = a.val := by
        have h1 : (π (greedyState G π v ka.val).1
            ⟨(greedyState G π v ka.val).2 (greedyState G π v ka.val).1,
              greedyState_lt_outdeg hbal hpos harb ka.isLt⟩).val = (π u a).val := by
          rw [← walkEdgeEquiv_apply hbal hpos harb ka, hka]
        have h2 := hpi_congr hwa _ a h1; dsimp only at h2; rwa [hwa] at h2
      have hcb : (greedyState G π v kb.val).2 u = b.val := by
        have h1 : (π (greedyState G π v kb.val).1
            ⟨(greedyState G π v kb.val).2 (greedyState G π v kb.val).1,
              greedyState_lt_outdeg hbal hpos harb kb.isLt⟩).val = (π u b).val := by
          rw [← walkEdgeEquiv_apply hbal hpos harb kb, hkb]
        have h2 := hpi_congr hwb _ b h1; dsimp only at h2; rwa [hwb] at h2
      by_contra hle
      have hmono := greedyState_mono G π v u (Nat.le_of_not_lt hle)
      have hba : b.val ≤ a.val := hcb ▸ hca ▸ hmono
      exact absurd hab (not_lt.mpr hba)
    intro i j; refine ⟨fun h ↦ ?_, hinc i j⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hij
    · exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hinc j i hij)) (lt_irrefl _)
  have hsame : ∀ k : Fin (G.outdeg u),
      (tourEdgeEquiv t.isEulerianCycle t.start).symm (exitOrderingOfTour t u k).val =
        (tourEdgeEquiv t.isEulerianCycle t.start).symm (π u k).val := by
    let φ := tourEdgeEquiv t.isEulerianCycle t.start
    let s : Finset (Fin (Fintype.card E)) := (G.outEdges u).image φ.symm
    have hs : s.card = G.outdeg u := by
      rw [Finset.card_image_of_injective _ φ.symm.injective, G.outdeg_def]
    have hord' : ∀ i j : Fin (G.outdeg u),
        (φ.symm (π u i).val).val < (φ.symm (π u j).val).val ↔ i < j := by
      dsimp only [φ]; rw [hφ_seq]; exact hord
    let f₁ : Fin (G.outdeg u) ≃o s := s.orderIsoOfFin hs
    let f₂ : Fin (G.outdeg u) ≃o s :=
      { toFun := fun i ↦ ⟨φ.symm (π u i).val, Finset.mem_image_of_mem _ (π u i).property⟩
        invFun := fun y ↦ (π u).symm ⟨φ y.val, by
          obtain ⟨e, he, hye⟩ := Finset.mem_image.mp y.property; simpa [← hye] using he⟩
        left_inv := fun i ↦ by simp
        right_inv := fun y ↦ Subtype.ext (by simp)
        map_rel_iff' := fun {i j} ↦ Fin.le_def.trans (not_lt.symm.trans
          ((not_congr (hord' j i)).trans (not_lt.trans Fin.le_def.symm))) }
    have hfeq : f₁ = f₂ := orderIso_fin_eq f₁ f₂
    intro k
    have h1 : φ.symm (exitOrderingOfTour t u k).val = (f₁ k).val :=
      φ.symm_apply_apply (s.orderIsoOfFin hs k).val
    rw [h1, hfeq]; rfl
  ext k; exact (tourEdgeEquiv t.isEulerianCycle t.start).symm.injective (hsame k)

/-- **The BEST Bijection**: on any finite balanced directed multigraph `G` with every vertex having
positive out-degree, rooted Eulerian tours `(e₀, σ)` of `G` are in explicit bijection with pairs
`(v, π)` consisting of a root vertex `v` and an exit ordering `π` whose last-exit edge set away
from `v` is a `v`-rooted spanning in-arborescence of `G`. -/
noncomputable def bestTourEquivLastExitArborescence {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) :
    G.RootedEulerianTour ≃
      {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} := by
  classical
  exact if hV : Nonempty V then
    { toFun := fun t ↦
        ⟨(G.src t.start, exitOrderingOfTour t),
          isInArborescence_lastExits_exitOrderingOfTour hpos t⟩
      invFun := tourOfLastExitArborescence hbal hpos
      left_inv := bestTourEquivLastExitArborescence_left_inv hbal hpos
      right_inv := bestTourEquivLastExitArborescence_right_inv hbal hpos }
  else
    let _ : IsEmpty V := not_nonempty_iff.mp hV
    let _ : IsEmpty G.RootedEulerianTour := ⟨fun t ↦ isEmptyElim (G.src t.start)⟩
    let _ : IsEmpty {p : V × G.ExitOrdering //
        G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} :=
      ⟨fun p ↦ isEmptyElim p.val.1⟩
    Equiv.equivOfIsEmpty _ _

@[simp, grind =]
theorem bestTourEquivLastExitArborescence_apply_fst {G : DirectedMultigraph V E}
    (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) (t : G.RootedEulerianTour) :
    ((bestTourEquivLastExitArborescence hbal hpos t).val).1 = G.src t.start := by
  classical
  have hV : Nonempty V := ⟨G.src t.start⟩
  dsimp only [bestTourEquivLastExitArborescence]
  rw [dite_eq_left_of_eq_true (eq_true hV)]
  rfl

end BESTBijection

section Counting

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

private lemma card_equiv_last_eq {d : ℕ} (hd : 0 < d) {α : Type*} [Fintype α]
    (hcard : Fintype.card α = d) (x₀ : α)
    [Fintype {π : Fin d ≃ α // π ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = x₀}] :
    Fintype.card {π : Fin d ≃ α // π ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = x₀} =
      (d - 1).factorial := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← Fintype.card_fin n.succ] at hcard
  let e₀ : α ≃ Fin (n + 1) := Fintype.equivOfCardEq hcard
  let e₁ : α ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ x₀) 0)
  let s₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 ⟨n, Nat.lt_succ_self n⟩
  have he₁ : e₁ x₀ = 0 := Equiv.swap_apply_left (e₀ x₀) 0
  have hs₀ : s₀ 0 = ⟨n, Nat.lt_succ_self n⟩ := Equiv.swap_apply_left 0 _
  let φ : (Fin (n + 1) ≃ α) ≃ Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun π ↦ (s₀.trans π).trans e₁
      invFun := fun σ ↦ (s₀.symm.trans σ).trans e₁.symm
      left_inv := fun π ↦ by ext i; simp [s₀, e₁]
      right_inv := fun σ ↦ by ext i; simp [s₀, e₁] }
  have hφ_zero : ∀ π : Fin (n + 1) ≃ α,
      π ⟨n.succ - 1, Nat.sub_lt hd Nat.one_pos⟩ = x₀ ↔ φ π 0 = 0 := fun π ↦ by
    change π ⟨n, Nat.lt_succ_self n⟩ = x₀ ↔ e₁ (π (s₀ 0)) = 0
    rw [hs₀, ← he₁, e₁.apply_eq_iff_eq]
  let ψ : {σ : Equiv.Perm (Fin (n + 1)) // σ 0 = 0} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ (Equiv.Perm.decomposeFin σ.val).2
      invFun := fun τ ↦ ⟨Equiv.Perm.decomposeFin.symm (0, τ),
        Equiv.Perm.decomposeFin_symm_apply_zero 0 τ⟩
      left_inv := fun σ ↦ Subtype.ext <| by
        have h1 : (Equiv.Perm.decomposeFin σ.val).1 = 0 := by
          have h0 := congrArg (fun ρ : Equiv.Perm (Fin (n + 1)) ↦ ρ 0)
            (Equiv.Perm.decomposeFin.symm_apply_apply σ.val)
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans σ.property
        apply Equiv.Perm.decomposeFin.injective
        rw [Equiv.Perm.decomposeFin.apply_symm_apply]
        exact Prod.ext h1.symm rfl
      right_inv := fun τ ↦ by simp }
  rw [Fintype.card_congr ((Equiv.subtypeEquiv φ hφ_zero).trans ψ), Fintype.card_perm,
    Fintype.card_fin]
  simp

private lemma card_fiber_lastExits [DecidableEq E] {G : DirectedMultigraph V E}
    (hpos : ∀ u : V, 0 < G.outdeg u) (v : V) (T : Finset E) (hT : G.IsInArborescence v T) :
    Fintype.card {π : G.ExitOrdering // G.lastExits hpos π v = T} =
      (G.outdeg v).factorial * ∏ u ∈ Finset.univ.erase v, (G.outdeg u - 1).factorial := by
  classical
  let eT (u : {u : V // u ≠ v}) : G.outEdges u.val :=
    ⟨Classical.choose (hT.2.1 u.val u.property).exists,
      (G.mem_outEdges u.val _).mpr (Classical.choose_spec (hT.2.1 u.val u.property).exists).2⟩
  have heT_mem (u : {u : V // u ≠ v}) : (eT u).val ∈ T :=
    (Classical.choose_spec (hT.2.1 u.val u.property).exists).1
  have heT_uniq (u : {u : V // u ≠ v}) {e : E} (he : e ∈ T) (hs : G.src e = u.val) :
      e = (eT u).val :=
    (hT.2.1 u.val u.property).unique ⟨he, hs⟩ ⟨heT_mem u, (G.mem_outEdges u.val _).mp
        (eT u).property⟩
  have hiff : ∀ π : G.ExitOrdering, G.lastExits hpos π v = T ↔
      ∀ u : {u : V // u ≠ v}, π u.val ⟨G.outdeg u.val - 1, Nat.sub_lt (hpos u.val) Nat.one_pos⟩ =
        eT u := fun π ↦ by
    refine ⟨fun hπ u ↦ Subtype.ext ?_, fun hπ ↦ ?_⟩
    · have hmem : G.lastExit π u.val (hpos u.val) ∈ T := by
        rw [← hπ, G.mem_lastExits]; exact ⟨u.val, u.property, rfl⟩
      exact heT_uniq u hmem (G.src_lastExit π u.val (hpos u.val))
    · ext e; rw [G.mem_lastExits]; refine ⟨?_, fun heT ↦ ?_⟩
      · rintro ⟨u, hu, rfl⟩
        have h1 := congrArg Subtype.val (hπ ⟨u, hu⟩)
        rw [G.lastExit_def, h1]; exact heT_mem ⟨u, hu⟩
      · have hs : G.src e ≠ v := hT.1 e heT
        exact ⟨G.src e, hs, (congrArg Subtype.val (hπ ⟨G.src e, hs⟩)).trans
          (heT_uniq ⟨G.src e, hs⟩ heT rfl).symm⟩
  have heqv1 : {π : G.ExitOrdering // G.lastExits hpos π v = T} ≃
      (Fin (G.outdeg v) ≃ G.outEdges v) ×
        ((u : {u : V // u ≠ v}) →
          {πu : Fin (G.outdeg u.val) ≃ G.outEdges u.val //
            πu ⟨G.outdeg u.val - 1, Nat.sub_lt (hpos u.val) Nat.one_pos⟩ = eT u}) :=
    { toFun := fun ⟨π, hπ⟩ ↦ (π v, fun u ↦ ⟨π u.val, (hiff π).mp hπ u⟩)
      invFun := fun ⟨πv, rest⟩ ↦
        ⟨fun u ↦ if hu : u = v then hu ▸ πv else (rest ⟨u, hu⟩).val,
          (hiff _).mpr fun u ↦ by
            dsimp only; rw [dite_eq_right_of_eq_false (eq_false u.property)]; exact
                (rest u).property⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext <| funext fun u ↦ by
        by_cases hu : u = v
        · subst hu; dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false hu)]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl)])
        (funext fun u ↦ Subtype.ext <| by
          dsimp only; rw [dite_eq_right_of_eq_false (eq_false u.property)]) }
  have hcard_v : Fintype.card (Fin (G.outdeg v) ≃ G.outEdges v) = (G.outdeg v).factorial := by
    have hcv : Fintype.card (G.outEdges v) = Fintype.card (Fin (G.outdeg v)) := by
      rw [Fintype.card_coe, G.outdeg_def, Fintype.card_fin]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hcv)),
      Fintype.card_perm, Fintype.card_fin]
  have hfib_u : ∀ u : {u : V // u ≠ v},
      Fintype.card {πu : Fin (G.outdeg u.val) ≃ G.outEdges u.val //
        πu ⟨G.outdeg u.val - 1, Nat.sub_lt (hpos u.val) Nat.one_pos⟩ = eT u} =
        (G.outdeg u.val - 1).factorial := fun u ↦
    card_equiv_last_eq (hpos u.val)
      ((Fintype.card_coe (G.outEdges u.val)).trans (G.outdeg_def u.val).symm) (eT u)
  rw [Fintype.card_congr heqv1, Fintype.card_prod, Fintype.card_pi, hcard_v]
  congr 1
  simp_rw [hfib_u]
  refine (Fintype.prod_equiv
    (Equiv.subtypeEquivRight (p := fun u ↦ u ≠ v) (q := fun u ↦ u ∈ Finset.univ.erase v)
      fun _ ↦ by simp)
    (fun u : {u : V // u ≠ v} ↦ (G.outdeg u.val - 1).factorial)
    (fun u : {u : V // u ∈ Finset.univ.erase v} ↦ (G.outdeg u.val - 1).factorial)
    fun _ ↦ rfl).trans ?_
  exact (Finset.prod_subtype (Finset.univ.erase v) (fun _ ↦ by simp)
    (fun u ↦ (G.outdeg u - 1).factorial)).symm

/-- **The BEST Theorem (rooted Eulerian tour count)**: the number of rooted Eulerian tours of `G`
equals `∑ v : V, #{T | G.IsInArborescence v T} * (G.outdeg v)! * ∏ u ∈ Finset.univ.erase v,
(G.outdeg u - 1)!`. -/
theorem card_rootedEulerianTour (G : DirectedMultigraph V E) (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) :
    Fintype.card G.RootedEulerianTour =
      ∑ v : V,
        (@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card *
          (G.outdeg v).factorial *
          ∏ u ∈ Finset.univ.erase v, (G.outdeg u - 1).factorial := by
  classical
  rw [Fintype.card_congr (bestTourEquivLastExitArborescence hbal hpos)]
  let equivSigma :
      {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} ≃
        Σ (v : V) (T : {T : Finset E // G.IsInArborescence v T}),
          {π : G.ExitOrdering // G.lastExits hpos π v = T.val} :=
    { toFun := fun ⟨⟨v, π⟩, h⟩ ↦ ⟨v, ⟨G.lastExits hpos π v, h⟩, ⟨π, rfl⟩⟩
      invFun := fun ⟨v, T, π⟩ ↦ ⟨⟨v, π.val⟩, by rw [π.property]; exact T.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨v, ⟨T, hT⟩, ⟨π, hπ⟩⟩; dsimp only at hπ; subst hπ; rfl }
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_sigma]
  simp_rw [fun T : {T : Finset E // G.IsInArborescence v T} ↦
    card_fiber_lastExits hpos v T.val T.property, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsub : Fintype.card {T : Finset E // G.IsInArborescence v T} =
      (@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card := by
    rw [Fintype.card_subtype]
  rw [hsub]; ring

/-- **The BEST Theorem (Eulerian cycle count)**: for every root vertex `v : V`, the number of
Eulerian cycle permutations of `G` equals
`#{T | G.IsInArborescence v T} * ∏ u : V, (G.outdeg u - 1)!`. -/
theorem card_eulerianCycle (G : DirectedMultigraph V E) (hbal : G.IsBalanced)
    (hpos : ∀ u : V, 0 < G.outdeg u) (v : V) :
    Fintype.card {σ : Equiv.Perm E // G.IsEulerianCycle σ} =
      (@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card *
        ∏ u : V, (G.outdeg u - 1).factorial := by
  classical
  have hbij : {t : G.RootedEulerianTour // G.src t.start = v} ≃
      {p : G.ExitOrdering // G.IsInArborescence v (G.lastExits hpos p v)} := by
    let equiv1 : {t : G.RootedEulerianTour // G.src t.start = v} ≃
        {q : {p : V × G.ExitOrdering //
          G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} // q.val.1 = v} :=
      Equiv.subtypeEquiv (bestTourEquivLastExitArborescence hbal hpos) fun t ↦ by
        rw [bestTourEquivLastExitArborescence_apply_fst]
    refine equiv1.trans
      { toFun := by rintro ⟨⟨⟨u, π⟩, h⟩, huv⟩; dsimp only at huv; subst huv; exact ⟨π, h⟩
        invFun := fun π ↦ ⟨⟨(v, π.val), π.property⟩, rfl⟩
        left_inv := fun ⟨⟨⟨u, π⟩, h⟩, huv⟩ ↦ by subst huv; rfl
        right_inv := fun _ ↦ rfl }
  have hleft : Fintype.card {t : G.RootedEulerianTour // G.src t.start = v} =
      G.outdeg v * Fintype.card {σ : Equiv.Perm E // G.IsEulerianCycle σ} := by
    let equiv2 : {t : G.RootedEulerianTour // G.src t.start = v} ≃
        G.outEdges v × {σ : Equiv.Perm E // G.IsEulerianCycle σ} :=
      { toFun := fun ⟨t, ht⟩ ↦ (⟨t.start, (G.mem_outEdges v _).mpr ht⟩, ⟨t.perm, t.isEulerianCycle⟩)
        invFun := fun ⟨e, σ⟩ ↦ ⟨⟨e.val, σ.val, σ.property⟩, (G.mem_outEdges v _).mp e.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr equiv2, Fintype.card_prod, Fintype.card_coe, G.outdeg_def]
  have hright : Fintype.card {p : G.ExitOrdering // G.IsInArborescence v (G.lastExits hpos p v)} =
      (@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card *
        (G.outdeg v).factorial *
        ∏ u ∈ Finset.univ.erase v, (G.outdeg u - 1).factorial := by
    let equivSigma :
        {p : G.ExitOrdering // G.IsInArborescence v (G.lastExits hpos p v)} ≃
          Σ T : {T : Finset E // G.IsInArborescence v T},
            {π : G.ExitOrdering // G.lastExits hpos π v = T.val} :=
      { toFun := fun p ↦ ⟨⟨G.lastExits hpos p.val v, p.property⟩, ⟨p.val, rfl⟩⟩
        invFun := fun ⟨T, π⟩ ↦ ⟨π.val, by rw [π.property]; exact T.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨⟨T, hT⟩, ⟨π, hπ⟩⟩; dsimp only at hπ; subst hπ; rfl }
    rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
    simp_rw [fun T : {T : Finset E // G.IsInArborescence v T} ↦
      card_fiber_lastExits hpos v T.val T.property, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsub : Fintype.card {T : Finset E // G.IsInArborescence v T} =
        (@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card := by
      rw [Fintype.card_subtype]
    rw [hsub]; ring
  have hcard := Fintype.card_congr hbij
  rw [hleft, hright] at hcard
  have hprod : (G.outdeg v - 1).factorial *
      ∏ u ∈ Finset.univ.erase v, (G.outdeg u - 1).factorial =
      ∏ u : V, (G.outdeg u - 1).factorial :=
    Finset.mul_prod_erase Finset.univ (fun u ↦ (G.outdeg u - 1).factorial) (Finset.mem_univ v)
  refine Nat.eq_of_mul_eq_mul_left (hpos v) ?_
  calc G.outdeg v * Fintype.card {σ : Equiv.Perm E // G.IsEulerianCycle σ}
      = _ := hcard
    _ = G.outdeg v *
          ((@Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ).card *
            ∏ u : V, (G.outdeg u - 1).factorial) := by
        rw [← hprod, (Nat.mul_factorial_pred (hpos v).ne').symm]; ring

end Counting

section Witnesses

/-- Positive BEST witness on `Fin 2`: the balanced `2`-cycle (`0 → 1 → 0`) has `1` Eulerian cycle
permutation and `2` rooted Eulerian tours, matching the BEST count. -/
theorem witness_two_cycle_best :
    let G : DirectedMultigraph (Fin 2) (Fin 2) := ⟨id, fun e ↦ 1 - e⟩
    G.IsBalanced ∧
      (∀ u : Fin 2, 0 < G.outdeg u) ∧
      Fintype.card {σ : Equiv.Perm (Fin 2) // G.IsEulerianCycle σ} = 1 ∧
      Fintype.card G.RootedEulerianTour = 2 := by
  classical
  intro G
  have hbal : G.IsBalanced := fun v ↦ by fin_cases v <;> decide
  have hpos : ∀ u : Fin 2, 0 < G.outdeg u := fun u ↦ by fin_cases u <;> decide
  have hσ : G.IsEulerianCycle (Equiv.swap (0 : Fin 2) 1) := by
    refine ⟨?_, fun e ↦ by fin_cases e <;> decide⟩
    have htrans : ∀ x y : Fin 2, (Equiv.swap (0 : Fin 2) 1).SameCycle x y := by
      intro x y
      fin_cases x <;> fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    exact TauCeti.orbitCount_eq_one_of_forall_sameCycle htrans
  have hc_cyc : Fintype.card {σ : Equiv.Perm (Fin 2) // G.IsEulerianCycle σ} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨Equiv.swap 0 1, hσ⟩, fun ⟨σ, hσ'⟩ ↦ Subtype.ext ?_⟩
    have h1 : σ 1 = 0 := (hσ'.2 1).symm
    have h0ne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h0 : σ 0 = 1 := by rw [h1] at h0ne; exact Fin.eq_one_of_ne_zero _ h0ne
    apply Equiv.ext
    intro x
    fin_cases x
    · exact h0
    · exact h1
  refine ⟨hbal, hpos, hc_cyc, ?_⟩
  rw [Fintype.card_congr (RootedEulerianTour.equivProd G), Fintype.card_prod, hc_cyc,
    Fintype.card_fin]

/-- Sharpness witness on `Fin 2`: a balanced directed multigraph with a self-loop at `0` and an
isolated vertex `1` (`outdeg 1 = 0`) still admits a rooted Eulerian tour on `E = Fin 1`, whereas no
`0`-rooted spanning in-arborescence exists (showing `∀ v, 0 < G.outdeg v` is indispensable in BEST).
-/
theorem witness_isolated_no_arborescence :
    let G : DirectedMultigraph (Fin 2) (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
    G.IsBalanced ∧
      G.outdeg 1 = 0 ∧
      Fintype.card G.RootedEulerianTour = 1 ∧
      ¬ ∃ T : Finset (Fin 1), G.IsInArborescence 0 T := by
  intro G
  refine ⟨fun v ↦ by fin_cases v <;> decide, by decide, ?_, ?_⟩
  · have hcyc : G.IsEulerianCycle (1 : Equiv.Perm (Fin 1)) := by
      refine ⟨?_, fun e ↦ by fin_cases e; decide⟩
      simp
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨0, 1, hcyc⟩, fun t ↦ RootedEulerianTour.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  · rintro ⟨T, hT⟩
    obtain ⟨e, he, _⟩ := hT.2.1 1 (by decide)
    fin_cases e
    exact hT.1 0 he.1 rfl

end Witnesses

end DirectedMultigraph
