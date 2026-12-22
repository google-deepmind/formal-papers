/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Graph.Lattice
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group

/-!
# Oriented Gain Multigraphs, Walk Gains, Balance, Switching, and Isomorphisms

Oriented `Γ`-gain multigraphs (`Graph.GainGraph α β Γ`) built directly on Mathlib's `Graph α β`
and TauCeti's `Graph.Orientation`, bridged cleanly to `TauCeti.SerreGraph` and
`PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph`:

1. **Oriented gain multigraphs (`Graph.GainGraph`)**: bundles `graph : Graph α β`,
   `orient : graph.Orientation`, and `gain : E(graph) → Γ` with non-trivial loop gains and
   parallel-edge uniqueness under same or reversed-inverse orientation.
2. **Serre-graph bridge and walk gains**: `toSerreGraph`, `dartGain`, `isGainAssignment_dartGain`,
   `walkGain`, `nonempty_serrePath_iff_reachable`, and `connected_iff_forall_nonempty_serrePath`.
3. **Gain space, homomorphism-balance, and balance**: `gainSpace`, `IsHomBalanced`, potential and
   endpoint-invariance characterizations, and `IsBalanced`.
4. **Subgraph restriction**: `restrictSubgraph`, path lifting `liftSerrePath`, and monotonicity of
   balance and homomorphism-balance.
5. **Switching & subgroup switching**: `switchPotential`, `switchVertex`, `IsSwitchingEquiv`
   (including equivalence with `Relation.ReflTransGen` of single-vertex switching on finite vertex
   sets), and `exists_isSwitchingEquiv_mem_subgroup`.
6. **Balanced unions**: `isHomBalanced_union_of_connected_inf`,
   `isHomBalanced_union_of_disjoint`, and their `IsBalanced` specializations.
7. **Bundled gain-graph isomorphisms (`GainGraph.Iso`)**: per-edge orientation reversal with gain
   inversion, `refl`, `symm`, `trans`, `toSerreIso`, and invariance of balance.
8. **Concrete non-vacuity witnesses**: balanced two-vertex segment gain graph and unbalanced
   single-vertex loop with order-2 gain `(-1 : ℤˣ)`.

## Main declarations

* `Graph.GainGraph`, `Graph.GainGraph.toSerreGraph`, `Graph.GainGraph.dartGain`,
  `Graph.GainGraph.walkGain`, `Graph.GainGraph.nonempty_serrePath_iff_reachable`,
  `Graph.GainGraph.connected_iff_forall_nonempty_serrePath`.
* `Graph.GainGraph.gainSpace`, `Graph.GainGraph.IsHomBalanced`, `Graph.GainGraph.IsBalanced`,
  `Graph.GainGraph.isHomBalanced_iff_exists_potential`,
  `Graph.GainGraph.isHomBalanced_iff_walkGain_eq`,
  `Graph.GainGraph.isBalanced_iff_exists_potential`.
* `Graph.GainGraph.restrictSubgraph`, `Graph.GainGraph.liftSerrePath`.
* `Graph.GainGraph.switchPotential`, `Graph.GainGraph.switchVertex`,
  `Graph.GainGraph.IsSwitchingEquiv`,
  `Graph.GainGraph.isSwitchingEquiv_iff_reflTransGen_switchVertex`,
  `Graph.GainGraph.exists_isSwitchingEquiv_mem_subgroup`.
* `Graph.GainGraph.isHomBalanced_union_of_connected_inf`,
  `Graph.GainGraph.isHomBalanced_union_of_disjoint`,
  `Graph.GainGraph.isBalanced_union_of_connected_inf`,
  `Graph.GainGraph.isBalanced_union_of_disjoint`.
* `Graph.GainGraph.Iso`, `Graph.GainGraph.segmentExample`, `Graph.GainGraph.orderTwoLoopExample`.

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Graph

universe u v w

/-! ### Oriented gain multigraphs -/

/-- An oriented `Γ`-gain multigraph consists of a multigraph `graph : Graph α β`, an edge
orientation `orient : graph.Orientation`, and an edge gain map `gain : E(graph) → Γ` with
non-trivial loop gains and no duplicate parallel edges of matching (or reversed-inverse) gain. -/
structure GainGraph (α : Type u) (β : Type v) (Γ : Type w) [Group Γ] where
  /-- The underlying multigraph. -/
  graph : Graph α β
  /-- The reference orientation of the underlying multigraph. -/
  orient : graph.Orientation
  /-- The group element assigned to each oriented edge. -/
  gain : E(graph) → Γ
  /-- Every loop edge carries a non-identity gain. -/
  gain_ne_one_of_isLoop : ∀ e : E(graph), orient.tail e = orient.head e → gain e ≠ 1
  /-- Parallel edges with the same orientation and equal gains coincide. -/
  eq_of_same_orient_gain_eq :
    ∀ e₁ e₂ : E(graph),
      orient.tail e₁ = orient.tail e₂ → orient.head e₁ = orient.head e₂ →
        gain e₁ = gain e₂ → e₁ = e₂
  /-- Parallel edges with opposite orientations and inverse gains coincide. -/
  eq_of_rev_orient_gain_eq_inv :
    ∀ e₁ e₂ : E(graph),
      orient.tail e₁ = orient.head e₂ → orient.head e₁ = orient.tail e₂ →
        gain e₁ = (gain e₂)⁻¹ → e₁ = e₂

namespace GainGraph

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ]

/-- Extensionality for `Graph.GainGraph`. -/
@[ext] theorem ext {M₁ M₂ : GainGraph α β Γ}
    (hG : M₁.graph = M₂.graph) (hO : HEq M₁.orient M₂.orient) (hψ : HEq M₁.gain M₂.gain) :
    M₁ = M₂ := by
  cases M₁; cases M₂; cases hG; cases hO; cases hψ; rfl

/-- Extensionality for gain multigraphs sharing the same underlying graph and orientation. -/
theorem ext_of_same_graph_orient {M₁ M₂ : GainGraph α β Γ}
    (hG : M₁.graph = M₂.graph) (hO : HEq M₁.orient M₂.orient)
    (hψ : ∀ (e : β) (h₁ : e ∈ E(M₁.graph)) (h₂ : e ∈ E(M₂.graph)),
      M₁.gain ⟨e, h₁⟩ = M₂.gain ⟨e, h₂⟩) : M₁ = M₂ := by
  cases M₁ with
  | mk G₁ o₁ g₁ _ _ _ =>
    cases M₂ with
    | mk G₂ o₂ g₂ _ _ _ =>
      dsimp at hG hO hψ; subst hG; cases hO
      have hfun : g₁ = g₂ := funext fun ⟨e, he⟩ ↦ hψ e he he
      subst hfun; rfl

/-! ### Serre-graph bridge and walk gains -/

section SerreBridge

variable (M : GainGraph α β Γ)

/-- The `TauCeti.SerreGraph` associated to a gain multigraph `M`, orienting `(e, true)` from
`M.orient.tail e` to `M.orient.head e` and `(e, false)` in reverse. -/
@[expose, instance_reducible] def toSerreGraph : TauCeti.SerreGraph.{u, v} where
  V := V(M.graph)
  E := E(M.graph) × Bool
  src d := if d.2 then M.orient.tail d.1 else M.orient.head d.1
  rev d := (d.1, !d.2)
  rev_rev := by rintro ⟨e, b⟩; cases b <;> rfl
  rev_ne := by rintro ⟨e, b⟩; cases b <;> simp

/-- Definitional unfolding of `Graph.GainGraph.toSerreGraph`. -/
theorem toSerreGraph_def :
    M.toSerreGraph =
      { V := V(M.graph), E := E(M.graph) × Bool
        src := fun d ↦ if d.2 then M.orient.tail d.1 else M.orient.head d.1
        rev := fun d ↦ (d.1, !d.2)
        rev_rev := by rintro ⟨e, b⟩; cases b <;> rfl
        rev_ne := by rintro ⟨e, b⟩; cases b <;> simp } := rfl

@[simp, grind =] theorem toSerreGraph_rev (d : E(M.graph) × Bool) :
    M.toSerreGraph.rev d = (d.1, !d.2) := rfl

@[simp, grind =] theorem toSerreGraph_src_true (e : E(M.graph)) :
    M.toSerreGraph.src (e, true) = M.orient.tail e := rfl

@[simp, grind =] theorem toSerreGraph_src_false (e : E(M.graph)) :
    M.toSerreGraph.src (e, false) = M.orient.head e := rfl

@[simp, grind =] theorem toSerreGraph_tgt_true (e : E(M.graph)) :
    M.toSerreGraph.tgt (e, true) = M.orient.head e := rfl

@[simp, grind =] theorem toSerreGraph_tgt_false (e : E(M.graph)) :
    M.toSerreGraph.tgt (e, false) = M.orient.tail e := rfl

/-- The positive quiver arrow of an edge `e : E(M.graph)` in `M.toSerreGraph`. -/
@[expose] def posArrow (e : E(M.graph)) :
    @Quiver.Hom M.toSerreGraph.V M.toSerreGraph.toQuiver (M.orient.tail e) (M.orient.head e) :=
  ⟨(e, true), rfl, rfl⟩

/-- The negative quiver arrow of an edge `e : E(M.graph)` in `M.toSerreGraph`. -/
@[expose] def negArrow (e : E(M.graph)) :
    @Quiver.Hom M.toSerreGraph.V M.toSerreGraph.toQuiver (M.orient.head e) (M.orient.tail e) :=
  ⟨(e, false), rfl, rfl⟩

theorem posArrow_def (e : E(M.graph)) : M.posArrow e = ⟨(e, true), rfl, rfl⟩ := rfl

theorem negArrow_def (e : E(M.graph)) : M.negArrow e = ⟨(e, false), rfl, rfl⟩ := rfl

@[simp, grind =] theorem posArrow_val (e : E(M.graph)) : (M.posArrow e).val = (e, true) := rfl

@[simp, grind =] theorem negArrow_val (e : E(M.graph)) : (M.negArrow e).val = (e, false) := rfl

/-- The dart-level gain assignment on `M.toSerreGraph`, sending `(e, true)` to `M.gain e` and
`(e, false)` to `(M.gain e)⁻¹`. -/
@[expose] def dartGain : M.toSerreGraph.E → Γ :=
  fun d ↦ if d.2 then M.gain d.1 else (M.gain d.1)⁻¹

/-- Definitional unfolding of `Graph.GainGraph.dartGain`. -/
theorem dartGain_def :
    M.dartGain = fun d : E(M.graph) × Bool ↦ if d.2 then M.gain d.1 else (M.gain d.1)⁻¹ := rfl

@[simp, grind =] theorem dartGain_true (e : E(M.graph)) : M.dartGain (e, true) = M.gain e := rfl

@[simp, grind =] theorem dartGain_false (e : E(M.graph)) :
    M.dartGain (e, false) = (M.gain e)⁻¹ := rfl

/-- The dart gain `M.dartGain` is a `TauCeti.SerreGraph.IsGainAssignment`. -/
theorem isGainAssignment_dartGain : M.toSerreGraph.IsGainAssignment M.dartGain := by
  intro ⟨e, b⟩; cases b <;> simp

/-- Multiplicative gain of a directed path `p` in `M.toSerreGraph`. -/
@[expose] def walkGain {u v : V(M.graph)} (p : M.toSerreGraph.Path u v) : Γ :=
  M.toSerreGraph.pathGain M.dartGain p

/-- Definitional unfolding of `Graph.GainGraph.walkGain`. -/
theorem walkGain_def {u v : V(M.graph)} (p : M.toSerreGraph.Path u v) :
    M.walkGain p = M.toSerreGraph.pathGain M.dartGain p := rfl

@[simp, grind =] theorem walkGain_nil (u : V(M.graph)) :
    M.walkGain (Quiver.Path.nil : M.toSerreGraph.Path u u) = 1 :=
  M.toSerreGraph.pathGain_nil M.dartGain u

@[simp, grind =] theorem walkGain_cons {u v w : V(M.graph)} (p : M.toSerreGraph.Path u v)
    (e : @Quiver.Hom M.toSerreGraph.V M.toSerreGraph.toQuiver v w) :
    M.walkGain (p.cons e) = M.walkGain p * M.dartGain e.val :=
  M.toSerreGraph.pathGain_cons M.dartGain p e

@[simp, grind =] theorem walkGain_comp {u v w : V(M.graph)}
    (p : M.toSerreGraph.Path u v) (q : M.toSerreGraph.Path v w) :
    M.walkGain (p.comp q) = M.walkGain p * M.walkGain q :=
  M.toSerreGraph.pathGain_comp M.dartGain p q

@[simp, grind =] theorem walkGain_reverse {u v : V(M.graph)} (p : M.toSerreGraph.Path u v) :
    M.walkGain p.reverse = (M.walkGain p)⁻¹ :=
  M.isGainAssignment_dartGain.pathGain_reverse p

@[simp, grind =] theorem walkGain_cast {u v u' v' : V(M.graph)} (hu : u = u') (hv : v = v')
    (p : M.toSerreGraph.Path u v) : M.walkGain (p.cast hu hv) = M.walkGain p :=
  M.toSerreGraph.pathGain_cast M.dartGain hu hv p

@[simp, grind =] theorem walkGain_dart_true (e : E(M.graph)) :
    M.walkGain (M.posArrow e).toPath = M.gain e := by
  rw [walkGain_def, M.toSerreGraph.pathGain_toPath, posArrow_val, dartGain_true]

@[simp, grind =] theorem walkGain_dart_false (e : E(M.graph)) :
    M.walkGain (M.negArrow e).toPath = (M.gain e)⁻¹ := by
  rw [walkGain_def, M.toSerreGraph.pathGain_toPath, negArrow_val, dartGain_false]

/-- Applying a group homomorphism to `M.walkGain` commutes with `SerreGraph.pathGain`. -/
theorem map_walkGain {Δ : Type*} [Group Δ] (f : Γ →* Δ) {u v : V(M.graph)}
    (p : M.toSerreGraph.Path u v) :
    f (M.walkGain p) = M.toSerreGraph.pathGain (f ∘ M.dartGain) p :=
  M.toSerreGraph.map_pathGain f M.dartGain p

/-- Every dart of `M.toSerreGraph` links its source and target in `M.graph`. -/
theorem toSerreGraph_isLink (d : M.toSerreGraph.E) :
    M.graph.IsLink d.1.val (M.toSerreGraph.src d).val (M.toSerreGraph.tgt d).val := by
  rcases d with ⟨e, b⟩; cases b
  · exact (M.orient.isLink e).symm
  · exact M.orient.isLink e

/-- Forget dart orientations in a Serre path of `M.toSerreGraph` to obtain a walk in `M.graph`. -/
@[expose] def serrePathToWalk {u : V(M.graph)} :
    ∀ {v : V(M.graph)}, M.toSerreGraph.Path u v → M.graph.Walk u.val v.val
  | _, .nil => .nil
  | _, .cons p f =>
    let hlink : M.graph.IsLink f.val.1.val _ _ := by
      have h := M.toSerreGraph_isLink f.val; rwa [f.property.1, f.property.2] at h
    (serrePathToWalk p).append hlink.toWalk

@[simp, grind =] theorem serrePathToWalk_nil (u : V(M.graph)) :
    M.serrePathToWalk (Quiver.Path.nil : M.toSerreGraph.Path u u) = .nil := rfl

private theorem exists_serrePath_of_walk {x y : α} (p : M.graph.Walk x y)
    (hx : x ∈ V(M.graph)) (hy : y ∈ V(M.graph)) :
    Nonempty (M.toSerreGraph.Path ⟨x, hx⟩ ⟨y, hy⟩) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons a b c e h p ih =>
    obtain ⟨q⟩ := ih h.right_mem hy
    rcases (M.orient.isLink ⟨e, h.edge_mem⟩).eq_and_eq_or_eq_and_eq h with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · let ar : @Quiver.Hom M.toSerreGraph.V M.toSerreGraph.toQuiver ⟨a, hx⟩ ⟨b, h.right_mem⟩ :=
        ⟨(⟨e, h.edge_mem⟩, true), Subtype.ext ht, Subtype.ext hh⟩
      exact ⟨ar.toPath.comp q⟩
    · let ar : @Quiver.Hom M.toSerreGraph.V M.toSerreGraph.toQuiver ⟨a, hx⟩ ⟨b, h.right_mem⟩ :=
        ⟨(⟨e, h.edge_mem⟩, false), Subtype.ext hh, Subtype.ext ht⟩
      exact ⟨ar.toPath.comp q⟩

/-- Serre-path reachability in `M.toSerreGraph` coincides with reachability in `M.graph`. -/
theorem nonempty_serrePath_iff_reachable (u v : V(M.graph)) :
    Nonempty (M.toSerreGraph.Path u v) ↔ M.graph.Reachable u.val v.val :=
  ⟨fun ⟨p⟩ ↦ (M.serrePathToWalk p).reachable u.property, fun h ↦ by
    obtain ⟨_, ⟨p⟩⟩ :=
        Graph.reachable_def.mp h; exact M.exists_serrePath_of_walk p u.property v.property⟩

/-- Connectedness of `M.graph` is equivalent to pairwise Serre-path reachability in
`M.toSerreGraph` when `V(M.graph)` is nonempty. -/
theorem connected_iff_forall_nonempty_serrePath (hne : V(M.graph).Nonempty) :
    M.graph.Connected ↔ ∀ u v : V(M.graph), Nonempty (M.toSerreGraph.Path u v) := by
  rw [Graph.connected_iff_forall_reachable, and_iff_right hne]
  exact ⟨fun h u v ↦ (M.nonempty_serrePath_iff_reachable u v).mpr (h u.property v.property),
    fun h x y hx hy ↦ (M.nonempty_serrePath_iff_reachable ⟨x, hx⟩ ⟨y, hy⟩).mp (h _ _)⟩

end SerreBridge

/-! ### Gain space, homomorphism-balance, and balance -/

section Balance

variable (M : GainGraph α β Γ)

/-- The gain space of `M` at `v : V(M.graph)`: the subgroup of `Γ` of net gains of closed paths
based at `v`. -/
@[expose] def gainSpace (v : V(M.graph)) : Subgroup Γ where
  carrier := {g : Γ | ∃ c : M.toSerreGraph.Path v v, M.walkGain c = g}
  one_mem' := ⟨Quiver.Path.nil, M.walkGain_nil v⟩
  mul_mem' := by rintro g₁ g₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁.comp c₂, M.walkGain_comp c₁ c₂⟩
  inv_mem' := by rintro g ⟨c, rfl⟩; exact ⟨c.reverse, M.walkGain_reverse c⟩

/-- Definitional unfolding of the carrier of `Graph.GainGraph.gainSpace`. -/
theorem gainSpace_def (v : V(M.graph)) :
    (M.gainSpace v : Set Γ) = {g : Γ | ∃ c : M.toSerreGraph.Path v v, M.walkGain c = g} := rfl

@[simp, grind =] theorem mem_gainSpace_iff (v : V(M.graph)) (g : Γ) :
    g ∈ M.gainSpace v ↔ ∃ c : M.toSerreGraph.Path v v, M.walkGain c = g := Iff.rfl

/-- Changing the base vertex along a path conjugates the gain space. -/
theorem gainSpace_eq_map_conj {u v : V(M.graph)} (p : M.toSerreGraph.Path u v) :
    M.gainSpace v = (M.gainSpace u).map (MulAut.conj (M.walkGain p)⁻¹).toMonoidHom := by
  ext g
  simp only [mem_gainSpace_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨M.walkGain ((p.comp c).comp p.reverse), ⟨(p.comp c).comp p.reverse, rfl⟩, ?_⟩
    simp only [walkGain_comp, walkGain_reverse]; group
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨(p.reverse.comp c).comp p, by simp only [walkGain_comp, walkGain_reverse]⟩

/-- A gain multigraph `M` is `f`-balanced relative to `f : Γ →* Δ` if every gain space of `M`
lies inside `f.ker`. -/
@[expose] def IsHomBalanced {Δ : Type*} [Group Δ] (f : Γ →* Δ) : Prop :=
  ∀ v : V(M.graph), M.gainSpace v ≤ f.ker

/-- Definitional unfolding of `Graph.GainGraph.IsHomBalanced`. -/
theorem isHomBalanced_def {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.IsHomBalanced f = ∀ v : V(M.graph), M.gainSpace v ≤ f.ker := rfl

@[simp, grind =] theorem isHomBalanced_iff_forall_closed_path {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.IsHomBalanced f ↔
      ∀ (v : V(M.graph)) (c : M.toSerreGraph.Path v v), f (M.walkGain c) = 1 :=
  ⟨fun h v c ↦ MonoidHom.mem_ker.mp (h v ⟨c, rfl⟩),
    fun h v _ ⟨c, hc⟩ ↦ hc ▸ MonoidHom.mem_ker.mpr (h v c)⟩

/-- Homomorphism-balance of `M` along `f` agrees with Serre-graph balance of `f ∘ M.dartGain`. -/
theorem isHomBalanced_iff_serre_isBalanced {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.IsHomBalanced f ↔ M.toSerreGraph.IsBalanced (f ∘ M.dartGain) := by
  rw [isHomBalanced_iff_forall_closed_path, TauCeti.SerreGraph.isBalanced_iff_forall_closed_path]
  constructor <;> intro h v c <;> simpa only [M.map_walkGain f c] using h v c

/-- If `η : V(M.graph) → Δ` factors `f ∘ M.gain`, then `f (M.walkGain p) = η u * (η v)⁻¹` along
every path `p` from `u` to `v`. -/
theorem IsHomBalanced.potential_eq_of_path {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    (η : V(M.graph) → Δ)
    (hη : ∀ e : E(M.graph), f (M.gain e) = η (M.orient.tail e) * (η (M.orient.head e))⁻¹)
    {u v : V(M.graph)} (p : M.toSerreGraph.Path u v) :
    f (M.walkGain p) = η u * (η v)⁻¹ := by
  induction p with
  | nil => simp [M.walkGain_nil]
  | cons p a ih =>
    rcases a with ⟨⟨e, b⟩, hsrc, htgt⟩
    rw [walkGain_cons, map_mul, ih]
    cases b
    · simp only [toSerreGraph_src_false, toSerreGraph_tgt_false] at hsrc htgt
      rw [dartGain_false, map_inv, hη e, hsrc, htgt]; group
    · simp only [toSerreGraph_src_true, toSerreGraph_tgt_true] at hsrc htgt
      rw [dartGain_true, hη e, hsrc, htgt]; group

/-- Homomorphism-balance is equivalent to the existence of a vertex potential `η : V(M.graph) → Δ`
satisfying `f (M.gain e) = η (M.orient.tail e) * (η (M.orient.head e))⁻¹` on every edge. -/
theorem isHomBalanced_iff_exists_potential {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.IsHomBalanced f ↔
      ∃ η : V(M.graph) → Δ,
        ∀ e : E(M.graph), f (M.gain e) = η (M.orient.tail e) * (η (M.orient.head e))⁻¹ := by
  rw [isHomBalanced_iff_serre_isBalanced,
    (M.isGainAssignment_dartGain.comp_monoidHom f).isBalanced_iff_exists_potential]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun e ↦ hη (e, true)⟩, fun ⟨η, hη⟩ ↦ ⟨η, fun ⟨e, b⟩ ↦ ?_⟩⟩
  cases b
  · simp only [Function.comp_apply, dartGain_false, map_inv, toSerreGraph_src_false,
      toSerreGraph_tgt_false, hη e]; group
  · exact hη e

/-- Homomorphism-balance is equivalent to endpoint-only dependence of `f (M.walkGain p)`. -/
theorem isHomBalanced_iff_walkGain_eq {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.IsHomBalanced f ↔
      ∀ (u v : V(M.graph)) (p q : M.toSerreGraph.Path u v),
        f (M.walkGain p) = f (M.walkGain q) := by
  rw [isHomBalanced_iff_serre_isBalanced,
    (M.isGainAssignment_dartGain.comp_monoidHom f).isBalanced_iff_pathGain_eq]
  constructor <;> intro h u v p q <;> simpa only [M.map_walkGain f] using h u v p q

/-- A gain multigraph `M` is balanced if every gain space of `M` is trivial. -/
@[expose] def IsBalanced : Prop := ∀ v : V(M.graph), M.gainSpace v = ⊥

/-- Definitional unfolding of `Graph.GainGraph.IsBalanced`. -/
theorem isBalanced_def : M.IsBalanced = ∀ v : V(M.graph), M.gainSpace v = ⊥ := rfl

/-- Balance is equivalent to `IsHomBalanced (MonoidHom.id Γ)`. -/
theorem isBalanced_iff_isHomBalanced_id : M.IsBalanced ↔ M.IsHomBalanced (MonoidHom.id Γ) :=
  ⟨fun h v ↦ (h v).symm ▸ bot_le,
    fun h v ↦ eq_bot_iff.mpr (by simpa [MonoidHom.ker_id] using h v)⟩

@[simp, grind =] theorem isBalanced_iff_forall_closed_path :
    M.IsBalanced ↔ ∀ (v : V(M.graph)) (c : M.toSerreGraph.Path v v), M.walkGain c = 1 := by
  simpa using (M.isBalanced_iff_isHomBalanced_id.trans
    (M.isHomBalanced_iff_forall_closed_path (MonoidHom.id Γ)))

/-- Balance is equivalent to the existence of a vertex potential `η : V(M.graph) → Γ` factoring
every edge gain as `η (tail e) * (η (head e))⁻¹`. -/
theorem isBalanced_iff_exists_potential :
    M.IsBalanced ↔
      ∃ η : V(M.graph) → Γ,
        ∀ e : E(M.graph), M.gain e = η (M.orient.tail e) * (η (M.orient.head e))⁻¹ := by
  simpa using (M.isBalanced_iff_isHomBalanced_id.trans
    (M.isHomBalanced_iff_exists_potential (MonoidHom.id Γ)))

/-- Balance is equivalent to walk gains depending only on endpoints. -/
theorem isBalanced_iff_walkGain_eq :
    M.IsBalanced ↔
      ∀ (u v : V(M.graph)) (p q : M.toSerreGraph.Path u v), M.walkGain p = M.walkGain q := by
  simpa using (M.isBalanced_iff_isHomBalanced_id.trans
    (M.isHomBalanced_iff_walkGain_eq (MonoidHom.id Γ)))

variable {M} in
/-- A balanced gain multigraph is `f`-balanced for every group homomorphism `f`. -/
theorem IsBalanced.isHomBalanced {Δ : Type*} [Group Δ] (hM : M.IsBalanced) (f : Γ →* Δ) :
    M.IsHomBalanced f := fun v ↦ (hM v).symm ▸ bot_le

end Balance

/-! ### Subgraph restriction -/

section RestrictSubgraph

variable (M : GainGraph α β Γ)

/-- Restrict a gain multigraph `M` to a subgraph `H ≤ M.graph`. -/
@[expose] def restrictSubgraph {H : Graph α β} (hHG : H ≤ M.graph) : GainGraph α β Γ where
  graph := H
  orient := M.orient.restrict hHG
  gain e := M.gain (Set.inclusion hHG.edgeSet_mono e)
  gain_ne_one_of_isLoop e hloop := M.gain_ne_one_of_isLoop (Set.inclusion hHG.edgeSet_mono e)
    (Subtype.ext (by simpa using congrArg Subtype.val hloop))
  eq_of_same_orient_gain_eq e₁ e₂ ht hh hg := Set.inclusion_injective hHG.edgeSet_mono
    (M.eq_of_same_orient_gain_eq _ _ (Subtype.ext (by simpa using congrArg Subtype.val ht))
      (Subtype.ext (by simpa using congrArg Subtype.val hh)) hg)
  eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg := Set.inclusion_injective hHG.edgeSet_mono
    (M.eq_of_rev_orient_gain_eq_inv _ _ (Subtype.ext (by simpa using congrArg Subtype.val ht))
      (Subtype.ext (by simpa using congrArg Subtype.val hh)) hg)

@[simp, grind =] theorem restrictSubgraph_graph {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraph hHG).graph = H := rfl

@[simp, grind =] theorem restrictSubgraph_orient {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraph hHG).orient = M.orient.restrict hHG := rfl

@[simp, grind =] theorem restrictSubgraph_gain {H : Graph α β} (hHG : H ≤ M.graph) (e : E(H)) :
    (M.restrictSubgraph hHG).gain e = M.gain (Set.inclusion hHG.edgeSet_mono e) := rfl

theorem coe_restrictSubgraph_tail {H : Graph α β} (hHG : H ≤ M.graph)
    (e : E((M.restrictSubgraph hHG).graph)) :
    ((M.restrictSubgraph hHG).orient.tail e : α) =
      (M.orient.tail ⟨e.val, hHG.edgeSet_mono e.property⟩).val :=
  M.orient.coe_restrict_tail hHG e

theorem coe_restrictSubgraph_head {H : Graph α β} (hHG : H ≤ M.graph)
    (e : E((M.restrictSubgraph hHG).graph)) :
    ((M.restrictSubgraph hHG).orient.head e : α) =
      (M.orient.head ⟨e.val, hHG.edgeSet_mono e.property⟩).val :=
  M.orient.coe_restrict_head hHG e

@[simp, grind =] theorem restrictSubgraph_rfl : M.restrictSubgraph le_rfl = M :=
  ext_of_same_graph_orient rfl (by simp [restrictSubgraph]) fun _ _ _ ↦ rfl

@[simp, grind =] theorem restrictSubgraph_restrictSubgraph {H K : Graph α β}
    (hKG : K ≤ M.graph) (hHK : H ≤ K) :
    (M.restrictSubgraph hKG).restrictSubgraph hHK = M.restrictSubgraph (hHK.trans hKG) :=
  ext_of_same_graph_orient rfl (by simp [restrictSubgraph]) fun _ _ _ ↦ rfl

/-- Inclusion of `toSerreGraph` along a subgraph restriction `H ≤ M.graph`. -/
@[expose] def restrictSubgraphSerreHom {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraph hHG).toSerreGraph.Hom M.toSerreGraph where
  mapV := Set.inclusion hHG.vertexSet_mono
  mapE d := (Set.inclusion hHG.edgeSet_mono d.1, d.2)
  map_src := by
    rintro ⟨e, b⟩; cases b
    · exact Subtype.ext (M.orient.coe_restrict_head hHG e).symm
    · exact Subtype.ext (M.orient.coe_restrict_tail hHG e).symm
  map_rev := by rintro ⟨e, b⟩; rfl

theorem restrictSubgraphSerreHom_def {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraphSerreHom hHG).mapV = Set.inclusion hHG.vertexSet_mono ∧
      (M.restrictSubgraphSerreHom hHG).mapE = fun d ↦ (Set.inclusion hHG.edgeSet_mono d.1, d.2) :=
  ⟨rfl, rfl⟩

@[simp, grind =] theorem restrictSubgraphSerreHom_mapV {H : Graph α β} (hHG : H ≤ M.graph)
    (v : V(H)) : (M.restrictSubgraphSerreHom hHG).mapV v = Set.inclusion hHG.vertexSet_mono v := rfl

@[simp, grind =] theorem restrictSubgraphSerreHom_mapE {H : Graph α β} (hHG : H ≤ M.graph)
    (d : E(H) × Bool) :
    (M.restrictSubgraphSerreHom hHG).mapE d = (Set.inclusion hHG.edgeSet_mono d.1, d.2) := rfl

/-- Lift a Serre path in a restricted subgraph `M.restrictSubgraph hHG` to a Serre path in `M`. -/
@[expose] def liftSerrePath {H : Graph α β} (hHG : H ≤ M.graph) {u v : V(H)}
    (p : (M.restrictSubgraph hHG).toSerreGraph.Path u v) :
    M.toSerreGraph.Path (Set.inclusion hHG.vertexSet_mono u) (Set.inclusion hHG.vertexSet_mono v) :=
  (M.restrictSubgraphSerreHom hHG).toPrefunctor.mapPath p

/-- Definitional unfolding of `Graph.GainGraph.liftSerrePath`. -/
theorem liftSerrePath_def {H : Graph α β} (hHG : H ≤ M.graph) {u v : V(H)}
    (p : (M.restrictSubgraph hHG).toSerreGraph.Path u v) :
    M.liftSerrePath hHG p = (M.restrictSubgraphSerreHom hHG).toPrefunctor.mapPath p := rfl

@[simp, grind =] theorem walkGain_liftSerrePath {H : Graph α β} (hHG : H ≤ M.graph) {u v : V(H)}
    (p : (M.restrictSubgraph hHG).toSerreGraph.Path u v) :
    M.walkGain (M.liftSerrePath hHG p) = (M.restrictSubgraph hHG).walkGain p := by
  have hmap := TauCeti.SerreGraph.Hom.pathGain_mapPath (M.restrictSubgraph hHG).toSerreGraph
    (M.restrictSubgraphSerreHom hHG) M.dartGain p
  have hcomp : M.dartGain ∘ (M.restrictSubgraphSerreHom hHG).mapE =
      (M.restrictSubgraph hHG).dartGain := by ext ⟨e, b⟩; cases b <;> rfl
  rwa [hcomp] at hmap

/-- Restriction can only shrink the gain space at a vertex. -/
theorem gainSpace_restrictSubgraph_le {H : Graph α β} (hHG : H ≤ M.graph) (v : V(H)) :
    (M.restrictSubgraph hHG).gainSpace v ≤ M.gainSpace (Set.inclusion hHG.vertexSet_mono v) :=
  fun _ ⟨c, hc⟩ ↦ ⟨M.liftSerrePath hHG c, (M.walkGain_liftSerrePath hHG c).trans hc⟩

variable {M} in
/-- Homomorphism-balance is monotone under subgraph restriction. -/
theorem IsHomBalanced.restrictSubgraph {Δ : Type*} [Group Δ] {f : Γ →* Δ}
    (hM : M.IsHomBalanced f) {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraph hHG).IsHomBalanced f :=
  fun v ↦ (M.gainSpace_restrictSubgraph_le hHG v).trans (hM (Set.inclusion hHG.vertexSet_mono v))

variable {M} in
/-- Balance is monotone under subgraph restriction. -/
theorem IsBalanced.restrictSubgraph (hM : M.IsBalanced) {H : Graph α β} (hHG : H ≤ M.graph) :
    (M.restrictSubgraph hHG).IsBalanced :=
  isBalanced_iff_isHomBalanced_id _ |>.mpr
    (((isBalanced_iff_isHomBalanced_id _).mp hM).restrictSubgraph hHG)

end RestrictSubgraph

/-! ### Potential switching, single-vertex switching, and subgroup switching -/

section Switching

variable (M : GainGraph α β Γ)

/-- Switch a gain multigraph `M` by a vertex potential `η : V(M.graph) → Γ`, sending each edge
gain `M.gain e` to `η (M.orient.tail e) * M.gain e * (η (M.orient.head e))⁻¹`. -/
@[expose] def switchPotential (η : V(M.graph) → Γ) : GainGraph α β Γ where
  graph := M.graph
  orient := M.orient
  gain e := η (M.orient.tail e) * M.gain e * (η (M.orient.head e))⁻¹
  gain_ne_one_of_isLoop e hloop h1 := M.gain_ne_one_of_isLoop e hloop <| by
    rw [hloop] at h1
    calc
      M.gain e = (η (M.orient.head e))⁻¹ *
          (η (M.orient.head e) * M.gain e * (η (M.orient.head e))⁻¹) * η (M.orient.head e) := by
        group
      _ = 1 := by rw [h1]; group
  eq_of_same_orient_gain_eq e₁ e₂ ht hh hg := M.eq_of_same_orient_gain_eq e₁ e₂ ht hh <| by
    rw [ht, hh] at hg; exact mul_left_cancel (mul_right_cancel hg)
  eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg := M.eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh <| by
    rw [ht, hh] at hg
    have hinv : (η (M.orient.tail e₂) * M.gain e₂ * (η (M.orient.head e₂))⁻¹)⁻¹ =
        η (M.orient.head e₂) * (M.gain e₂)⁻¹ * (η (M.orient.tail e₂))⁻¹ := by group
    rw [hinv] at hg; exact mul_left_cancel (mul_right_cancel hg)

@[simp, grind =] theorem switchPotential_graph (η : V(M.graph) → Γ) :
    (M.switchPotential η).graph = M.graph := rfl

@[simp, grind =] theorem switchPotential_orient (η : V(M.graph) → Γ) :
    (M.switchPotential η).orient = M.orient := rfl

@[simp, grind =] theorem switchPotential_gain (η : V(M.graph) → Γ) (e : E(M.graph)) :
    (M.switchPotential η).gain e = η (M.orient.tail e) * M.gain e * (η (M.orient.head e))⁻¹ := rfl

@[simp, grind =] theorem switchPotential_toSerreGraph (η : V(M.graph) → Γ) :
    (M.switchPotential η).toSerreGraph = M.toSerreGraph := rfl

/-- The dart gain of `M.switchPotential η` equals `M.toSerreGraph.switchGain M.dartGain η⁻¹`. -/
theorem switchPotential_dartGain (η : V(M.graph) → Γ) :
    (M.switchPotential η).dartGain = M.toSerreGraph.switchGain M.dartGain η⁻¹ := by
  ext ⟨e, b⟩; cases b
  · change (η (M.orient.tail e) * M.gain e * (η (M.orient.head e))⁻¹)⁻¹ =
      ((η (M.orient.head e))⁻¹)⁻¹ * (M.gain e)⁻¹ * (η (M.orient.tail e))⁻¹; group
  · change η (M.orient.tail e) * M.gain e * (η (M.orient.head e))⁻¹ =
      ((η (M.orient.tail e))⁻¹)⁻¹ * M.gain e * (η (M.orient.head e))⁻¹; group

@[simp, grind =] theorem switchPotential_one : M.switchPotential 1 = M :=
  ext_of_same_graph_orient rfl HEq.rfl fun e h₁ _ ↦ by
    change (1 : Γ) * M.gain ⟨e, h₁⟩ * (1 : Γ)⁻¹ = M.gain ⟨e, h₁⟩; group

@[simp, grind =] theorem switchPotential_switchPotential (η₁ η₂ : V(M.graph) → Γ) :
    (M.switchPotential η₁).switchPotential η₂ = M.switchPotential (η₂ * η₁) :=
  ext_of_same_graph_orient rfl HEq.rfl fun e h₁ _ ↦ by
    change η₂ (M.orient.tail ⟨e, h₁⟩) *
        (η₁ (M.orient.tail ⟨e, h₁⟩) * M.gain ⟨e, h₁⟩ * (η₁ (M.orient.head ⟨e, h₁⟩))⁻¹) *
        (η₂ (M.orient.head ⟨e, h₁⟩))⁻¹ =
      (η₂ * η₁) (M.orient.tail ⟨e, h₁⟩) * M.gain ⟨e, h₁⟩ * ((η₂ * η₁) (M.orient.head ⟨e, h₁⟩))⁻¹
    simp only [Pi.mul_apply, mul_inv_rev, mul_assoc]

/-- Walk gains telescope under potential switching: along `p : u →* v`, the gain multiplies by
`η u` on the left and `(η v)⁻¹` on the right. -/
@[simp, grind =] theorem walkGain_switchPotential (η : V(M.graph) → Γ) {u v : V(M.graph)}
    (p : M.toSerreGraph.Path u v) :
    (M.switchPotential η).walkGain p = η u * M.walkGain p * (η v)⁻¹ := by
  change M.toSerreGraph.pathGain (M.switchPotential η).dartGain p = _
  rw [M.switchPotential_dartGain η]; simp [walkGain_def]

/-- Potential switching conjugates the gain space at each vertex `v` by `η v`. -/
theorem gainSpace_switchPotential (η : V(M.graph) → Γ) (v : V(M.graph)) :
    (M.switchPotential η).gainSpace v =
      (M.gainSpace v).map (MulAut.conj (η v)).toMonoidHom := by
  ext g
  simp only [mem_gainSpace_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨M.walkGain c, ⟨c, rfl⟩, hc ▸ (M.walkGain_switchPotential η c).symm⟩,
    fun ⟨_, ⟨c, hc⟩, hg⟩ ↦ ⟨c, (M.walkGain_switchPotential η c).trans (hc.symm ▸ hg)⟩⟩

/-- Potential switching preserves homomorphism-balance. -/
theorem isHomBalanced_switchPotential_iff {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    (η : V(M.graph) → Γ) : (M.switchPotential η).IsHomBalanced f ↔ M.IsHomBalanced f := by
  rw [isHomBalanced_iff_forall_closed_path, isHomBalanced_iff_forall_closed_path]
  refine ⟨fun h v c ↦ ?_, fun h v c ↦ ?_⟩
  · have hc : f ((M.switchPotential η).walkGain c) = 1 := h v c
    rw [M.walkGain_switchPotential η c, map_mul, map_mul, map_inv] at hc
    calc
      f (M.walkGain c) = (f (η v))⁻¹ * (f (η v) * f (M.walkGain c) * (f (η v))⁻¹) * f (η v) := by
        group
      _ = 1 := by rw [hc]; group
  · rw [M.walkGain_switchPotential η c, map_mul, map_mul, map_inv, h v c]; group

/-- Potential switching preserves global balance. -/
theorem isBalanced_switchPotential_iff (η : V(M.graph) → Γ) :
    (M.switchPotential η).IsBalanced ↔ M.IsBalanced := by
  rw [isBalanced_iff_isHomBalanced_id, isBalanced_iff_isHomBalanced_id]
  exact M.isHomBalanced_switchPotential_iff (MonoidHom.id Γ) η

/-- Single-vertex switching of `M` at `v` by `γ ∈ Γ`. -/
@[expose] noncomputable def switchVertex (v : V(M.graph)) (γ : Γ) : GainGraph α β Γ :=
  let _ := Classical.decEq V(M.graph)
  M.switchPotential (Function.update (1 : V(M.graph) → Γ) v γ)

/-- Definitional unfolding of `Graph.GainGraph.switchVertex`. -/
theorem switchVertex_def [DecidableEq V(M.graph)] (v : V(M.graph)) (γ : Γ) :
    M.switchVertex v γ = M.switchPotential (Function.update (1 : V(M.graph) → Γ) v γ) :=
  ext_of_same_graph_orient rfl HEq.rfl fun e h₁ _ ↦ by
    change (let _ := Classical.decEq V(M.graph)
      Function.update (1 : V(M.graph) → Γ) v γ (M.orient.tail ⟨e, h₁⟩) *
        M.gain ⟨e, h₁⟩ * (Function.update (1 : V(M.graph) → Γ) v γ (M.orient.head ⟨e, h₁⟩))⁻¹) =
      Function.update (1 : V(M.graph) → Γ) v γ (M.orient.tail ⟨e, h₁⟩) *
        M.gain ⟨e, h₁⟩ * (Function.update (1 : V(M.graph) → Γ) v γ (M.orient.head ⟨e, h₁⟩))⁻¹
    by_cases ht : M.orient.tail ⟨e, h₁⟩ = v <;> by_cases hh : M.orient.head ⟨e, h₁⟩ = v <;>
      simp [ht, hh]

@[simp, grind =] theorem switchVertex_graph (v : V(M.graph)) (γ : Γ) :
    (M.switchVertex v γ).graph = M.graph := rfl

@[simp, grind =] theorem switchVertex_orient (v : V(M.graph)) (γ : Γ) :
    (M.switchVertex v γ).orient = M.orient := rfl

/-- Evaluation of the edge gain of `M.switchVertex v γ`. -/
theorem switchVertex_gain [DecidableEq V(M.graph)] (v : V(M.graph)) (γ : Γ) (e : E(M.graph)) :
    (M.switchVertex v γ).gain e =
      Function.update (1 : V(M.graph) → Γ) v γ (M.orient.tail e) * M.gain e *
        (Function.update (1 : V(M.graph) → Γ) v γ (M.orient.head e))⁻¹ := by
  change (let _ := Classical.decEq V(M.graph)
    Function.update (1 : V(M.graph) → Γ) v γ (M.orient.tail e) *
      M.gain e * (Function.update (1 : V(M.graph) → Γ) v γ (M.orient.head e))⁻¹) = _
  by_cases ht : M.orient.tail e = v <;> by_cases hh : M.orient.head e = v <;> simp [ht, hh]

/-- Single-vertex switching at `v` conjugates the gain of a loop at `v` by `γ`. -/
theorem switchVertex_gain_loop (v : V(M.graph)) (γ : Γ) {e : E(M.graph)}
    (ht : M.orient.tail e = v) (hh : M.orient.head e = v) :
    (M.switchVertex v γ).gain e = γ * M.gain e * γ⁻¹ := by
  classical
  rw [M.switchVertex_gain v γ e, ht, hh, Function.update_self]

/-- Single-vertex switching at `v` left-multiplies an outgoing non-loop edge gain by `γ`. -/
theorem switchVertex_gain_out (v : V(M.graph)) (γ : Γ) {e : E(M.graph)}
    (ht : M.orient.tail e = v) (hh : M.orient.head e ≠ v) :
    (M.switchVertex v γ).gain e = γ * M.gain e := by
  classical
  rw [M.switchVertex_gain v γ e, ht, Function.update_self, Function.update_of_ne hh,
    Pi.one_apply, inv_one, mul_one]

/-- Single-vertex switching at `v` right-multiplies an incoming non-loop edge gain by `γ⁻¹`. -/
theorem switchVertex_gain_in (v : V(M.graph)) (γ : Γ) {e : E(M.graph)}
    (ht : M.orient.tail e ≠ v) (hh : M.orient.head e = v) :
    (M.switchVertex v γ).gain e = M.gain e * γ⁻¹ := by
  classical
  rw [M.switchVertex_gain v γ e, hh, Function.update_self, Function.update_of_ne ht,
    Pi.one_apply, one_mul]

/-- Single-vertex switching at `v` leaves non-incident edges unchanged. -/
theorem switchVertex_gain_not_inc (v : V(M.graph)) (γ : Γ) {e : E(M.graph)}
    (ht : M.orient.tail e ≠ v) (hh : M.orient.head e ≠ v) :
    (M.switchVertex v γ).gain e = M.gain e := by
  classical
  rw [M.switchVertex_gain v γ e, Function.update_of_ne ht, Function.update_of_ne hh,
    Pi.one_apply, Pi.one_apply, one_mul, inv_one, mul_one]

/-- Two gain multigraphs `M₁, M₂ : GainGraph α β Γ` are switching equivalent if `M₂` is obtained
from `M₁` by switching with some vertex potential `η : V(M₁.graph) → Γ`. -/
@[expose] def IsSwitchingEquiv (M₁ M₂ : GainGraph α β Γ) : Prop :=
  ∃ η : V(M₁.graph) → Γ, M₂ = M₁.switchPotential η

/-- Definitional unfolding of `Graph.GainGraph.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_def (M₁ M₂ : GainGraph α β Γ) :
    M₁.IsSwitchingEquiv M₂ = ∃ η : V(M₁.graph) → Γ, M₂ = M₁.switchPotential η := rfl

theorem isSwitchingEquiv_iff (M₁ M₂ : GainGraph α β Γ) :
    M₁.IsSwitchingEquiv M₂ ↔ ∃ η : V(M₁.graph) → Γ, M₂ = M₁.switchPotential η := Iff.rfl

@[refl] theorem IsSwitchingEquiv.refl (M : GainGraph α β Γ) : M.IsSwitchingEquiv M :=
  ⟨1, (M.switchPotential_one).symm⟩

theorem isSwitchingEquiv_switchPotential (η : V(M.graph) → Γ) :
    M.IsSwitchingEquiv (M.switchPotential η) := ⟨η, rfl⟩

theorem isSwitchingEquiv_switchVertex (v : V(M.graph)) (γ : Γ) :
    M.IsSwitchingEquiv (M.switchVertex v γ) := by
  classical
  exact ⟨Function.update 1 v γ, M.switchVertex_def v γ⟩

variable {M} in
@[symm] theorem IsSwitchingEquiv.symm {M₁ M₂ : GainGraph α β Γ} (h : M₁.IsSwitchingEquiv M₂) :
    M₂.IsSwitchingEquiv M₁ := by
  rcases h with ⟨η, rfl⟩
  exact ⟨(η⁻¹ : V(M₁.graph) → Γ), ((M₁.switchPotential_switchPotential η η⁻¹).trans
    (by rw [inv_mul_cancel, M₁.switchPotential_one])).symm⟩

variable {M} in
@[trans] theorem IsSwitchingEquiv.trans {M₁ M₂ M₃ : GainGraph α β Γ}
    (h₁₂ : M₁.IsSwitchingEquiv M₂) (h₂₃ : M₂.IsSwitchingEquiv M₃) :
    M₁.IsSwitchingEquiv M₃ := by
  rcases h₁₂ with ⟨η₁, rfl⟩; rcases h₂₃ with ⟨η₂, rfl⟩
  let η₂' : V(M₁.graph) → Γ := η₂
  exact ⟨η₂' * η₁, M₁.switchPotential_switchPotential η₁ η₂'⟩

/-- Switching equivalence is an equivalence relation on `GainGraph α β Γ`. -/
theorem isSwitchingEquiv_equivalence :
    Equivalence (IsSwitchingEquiv (α := α) (β := β) (Γ := Γ)) :=
  ⟨IsSwitchingEquiv.refl, IsSwitchingEquiv.symm, IsSwitchingEquiv.trans⟩

variable {M} in
/-- Switching equivalence preserves homomorphism-balance. -/
theorem IsSwitchingEquiv.isHomBalanced_iff {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    {M₁ M₂ : GainGraph α β Γ} (h : M₁.IsSwitchingEquiv M₂) :
    M₁.IsHomBalanced f ↔ M₂.IsHomBalanced f := by
  rcases h with ⟨η, rfl⟩; exact (M₁.isHomBalanced_switchPotential_iff f η).symm

variable {M} in
/-- Switching equivalence preserves global balance. -/
theorem IsSwitchingEquiv.isBalanced_iff {M₁ M₂ : GainGraph α β Γ} (h : M₁.IsSwitchingEquiv M₂) :
    M₁.IsBalanced ↔ M₂.IsBalanced := by
  rcases h with ⟨η, rfl⟩; exact (M₁.isBalanced_switchPotential_iff η).symm

variable {M} in
/-- Switching equivalence preserves a normal gain space verbatim. -/
theorem IsSwitchingEquiv.gainSpace_eq_of_normal {M₁ M₂ : GainGraph α β Γ}
    (h : M₁.IsSwitchingEquiv M₂) (v : V(M₁.graph)) (hN : (M₁.gainSpace v).Normal) :
    ∀ hG : M₁.graph = M₂.graph, M₂.gainSpace ⟨v.val, hG ▸ v.property⟩ = M₁.gainSpace v := by
  rcases h with ⟨η, rfl⟩; intro _
  change (M₁.switchPotential η).gainSpace v = M₁.gainSpace v
  rw [M₁.gainSpace_switchPotential η v]; ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨x, hx, hg⟩ ↦ hg ▸ hN.conj_mem x hx (η v),
    fun hg ↦ ⟨(η v)⁻¹ * g * η v, hN.conj_mem' g hg (η v), by group⟩⟩

/-- Single-step vertex-switching relation on `GainGraph α β Γ`. -/
@[expose] def SwitchVertexStep (M₁ M₂ : GainGraph α β Γ) : Prop :=
  ∃ (v : V(M₁.graph)) (γ : Γ), M₂ = M₁.switchVertex v γ

/-- Definitional unfolding of `Graph.GainGraph.SwitchVertexStep`. -/
theorem switchVertexStep_def (M₁ M₂ : GainGraph α β Γ) :
    SwitchVertexStep M₁ M₂ = ∃ (v : V(M₁.graph)) (γ : Γ), M₂ = M₁.switchVertex v γ := rfl

private theorem reflTransGen_switchVertexStep_of_support_subset (M : GainGraph α β Γ)
    (η : V(M.graph) → Γ) (s : Finset V(M.graph))
    (hsupp : ∀ v : V(M.graph), η v ≠ 1 → v ∈ s) :
    Relation.ReflTransGen SwitchVertexStep M (M.switchPotential η) := by
  classical
  induction s using Finset.induction_on generalizing η with
  | empty =>
    have hη : η = 1 := funext fun v ↦ by
      by_contra hv; exact Finset.notMem_empty v (hsupp v hv)
    rw [hη, M.switchPotential_one]
  | @insert v s hv ih =>
    let η' : V(M.graph) → Γ := Function.update η v 1
    have hsupp' : ∀ w : V(M.graph), η' w ≠ 1 → w ∈ s := fun w hw ↦ by
      have hwv : w ≠ v := by rintro rfl; exact hw (by simp [η'])
      exact (Finset.mem_insert.mp (hsupp w (by simpa [η', hwv] using hw))).resolve_left hwv
    let v' : V((M.switchPotential η').graph) := v
    have hstep : SwitchVertexStep (M.switchPotential η')
        ((M.switchPotential η').switchVertex v' (η v)) := ⟨v', η v, rfl⟩
    have heq : (M.switchPotential η').switchVertex v' (η v) = M.switchPotential η := by
      have h3 : Function.update (1 : V(M.graph) → Γ) v (η v) * η' = η := funext fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp [η']
        · simp [η', hw]
      exact ((M.switchPotential η').switchVertex_def v' (η v)).trans
        ((M.switchPotential_switchPotential η' _).trans (congrArg M.switchPotential h3))
    exact (ih η' hsupp').tail (heq ▸ hstep)

/-- On a gain multigraph with finite vertex set, potential switching equivalence agrees with the
reflexive-transitive closure of single-vertex switching. -/
theorem isSwitchingEquiv_iff_reflTransGen_switchVertex {M₁ M₂ : GainGraph α β Γ}
    (hfin : V(M₁.graph).Finite) :
    M₁.IsSwitchingEquiv M₂ ↔ Relation.ReflTransGen SwitchVertexStep M₁ M₂ := by
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hη; have _ : Fintype V(M₁.graph) := hfin.fintype
    exact reflTransGen_switchVertexStep_of_support_subset M₁ η Finset.univ fun _ _ ↦
      Finset.mem_univ _
  · induction h with
    | refl => exact IsSwitchingEquiv.refl M₁
    | tail _ hstep ih =>
      rcases hstep with ⟨v, γ, rfl⟩; exact ih.trans (isSwitchingEquiv_switchVertex _ v γ)

/-- Subgroup-containment switching theorem: if every gain space of `M` is contained in a subgroup
`Γ' ≤ Γ`, then there exists a vertex potential `η : V(M.graph) → Γ` (built by choosing one root
per connected component) such that every switched edge gain lies in `Γ'`. -/
theorem exists_switchPotential_mem_subgroup (Γ' : Subgroup Γ)
    (hΓ' : ∀ v : V(M.graph), M.gainSpace v ≤ Γ') :
    ∃ η : V(M.graph) → Γ, ∀ e : E(M.graph), (M.switchPotential η).gain e ∈ Γ' := by
  classical
  let scc : M.toSerreGraph.V → Quiver.StronglyConnectedComponent M.toSerreGraph.V :=
    Quiver.StronglyConnectedComponent.mk
  let rep : Quiver.StronglyConnectedComponent M.toSerreGraph.V → M.toSerreGraph.V := Quotient.out
  have hreach : ∀ v : M.toSerreGraph.V, Nonempty (M.toSerreGraph.Path (rep (scc v)) v) := fun v ↦
    ((Quiver.StronglyConnectedComponent.mk_eq_mk).mp (Quotient.out_eq (scc v))).1
  let chosen : ∀ v : M.toSerreGraph.V, M.toSerreGraph.Path (rep (scc v)) v :=
    fun v ↦ (hreach v).some
  let η : V(M.graph) → Γ := fun v ↦ M.walkGain (chosen v)
  refine ⟨η, fun e ↦ ?_⟩
  let u : M.toSerreGraph.V := M.orient.tail e
  let v : M.toSerreGraph.V := M.orient.head e
  have he_scc : scc u = scc v :=
    (Quiver.StronglyConnectedComponent.mk_eq_mk).mpr
      ⟨⟨(M.posArrow e).toPath⟩, ⟨(M.negArrow e).toPath⟩⟩
  let c : M.toSerreGraph.Path (rep (scc u)) (rep (scc u)) :=
    ((chosen u).cons (M.posArrow e)).comp ((chosen v).reverse.cast rfl (congrArg rep he_scc).symm)
  have hval : M.walkGain c = (M.switchPotential η).gain e := by
    simp only [c, walkGain_comp, walkGain_cons, walkGain_cast, walkGain_reverse, posArrow_val,
      dartGain_true, switchPotential_gain, η, u, v]
  exact hval ▸ hΓ' (rep (scc u)) ⟨c, rfl⟩

/-- Subgroup-containment switching theorem in switching-equivalence form: if every gain space of
`M` lies in `Γ'`, then `M` is switching equivalent to a gain multigraph all of whose edge gains
belong to `Γ'`. -/
theorem exists_isSwitchingEquiv_mem_subgroup (Γ' : Subgroup Γ)
    (hΓ' : ∀ v : V(M.graph), M.gainSpace v ≤ Γ') :
    ∃ M' : GainGraph α β Γ, M.IsSwitchingEquiv M' ∧ ∀ e : E(M'.graph), M'.gain e ∈ Γ' := by
  obtain ⟨η, hη⟩ := M.exists_switchPotential_mem_subgroup Γ' hΓ'
  exact ⟨M.switchPotential η, M.isSwitchingEquiv_switchPotential η, hη⟩

end Switching

/-! ### Unions of balanced subgraphs -/

section BalancedUnion

variable (M : GainGraph α β Γ)

private theorem isHomBalanced_union_of_compatible_potentials {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    {H₁ H₂ : Graph α β} (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (η₁ : V(H₁) → Δ) (η₂ : V(H₂) → Δ)
    (hη₁ : ∀ e : E(H₁), f ((M.restrictSubgraph hA).gain e) =
      η₁ ((M.restrictSubgraph hA).orient.tail e) * (η₁ ((M.restrictSubgraph hA).orient.head e))⁻¹)
    (hη₂ : ∀ e : E(H₂), f ((M.restrictSubgraph hB).gain e) =
      η₂ ((M.restrictSubgraph hB).orient.tail e) * (η₂ ((M.restrictSubgraph hB).orient.head e))⁻¹)
    (hagree : ∀ (x : α) (hxA : x ∈ V(H₁)) (hxB : x ∈ V(H₂)), η₁ ⟨x, hxA⟩ = η₂ ⟨x, hxB⟩) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hA hB)).IsHomBalanced f := by
  classical
  let hU : (Graph.Compatible.of_le_le hA hB).union ≤ M.graph := Graph.IsSubgraph.union_le hA hB
  rw [(M.restrictSubgraph hU).isHomBalanced_iff_exists_potential f]
  let η : V((Graph.Compatible.of_le_le hA hB).union) → Δ := fun v ↦
    if hv : v.val ∈ V(H₁) then η₁ ⟨v.val, hv⟩
    else η₂ ⟨v.val, ((Set.mem_union _ _ _).mp
      ((Graph.Compatible.vertexSet_union
          (Graph.Compatible.of_le_le hA hB)) ▸ v.property)).resolve_left hv⟩
  have hη_left : ∀ (v : V((Graph.Compatible.of_le_le hA hB).union)) (hv : v.val ∈ V(H₁)),
      η v = η₁ ⟨v.val, hv⟩ := fun v hv ↦ by simp [η, hv]
  have hη_right : ∀ (v : V((Graph.Compatible.of_le_le hA hB).union)) (hv : v.val ∈ V(H₂)),
      η v = η₂ ⟨v.val, hv⟩ := fun v hv ↦ by
    by_cases hv₁ : v.val ∈ V(H₁)
    · rw [hη_left v hv₁, hagree v.val hv₁ hv]
    · simp [η, hv₁]
  refine ⟨η, fun e ↦ ?_⟩
  let eU : E((Graph.Compatible.of_le_le hA hB).union) := e
  have heU : eU.val ∈ E(H₁) ∪ E(H₂) :=
    (Graph.Compatible.edgeSet_union (Graph.Compatible.of_le_le hA hB)) ▸ eU.property
  rcases heU with he₁ | he₂
  · let e₁ : E(H₁) := ⟨eU.val, he₁⟩
    have ht : ((M.restrictSubgraph hU).orient.tail e).val =
        ((M.restrictSubgraph hA).orient.tail e₁).val :=
      (M.orient.coe_restrict_tail hU eU).trans (M.orient.coe_restrict_tail hA e₁).symm
    have hh : ((M.restrictSubgraph hU).orient.head e).val =
        ((M.restrictSubgraph hA).orient.head e₁).val :=
      (M.orient.coe_restrict_head hU eU).trans (M.orient.coe_restrict_head hA e₁).symm
    have hηt : η ((M.restrictSubgraph hU).orient.tail e) =
        η₁ ((M.restrictSubgraph hA).orient.tail e₁) :=
      (hη_left _ (ht ▸ ((M.restrictSubgraph hA).orient.tail e₁).property)).trans
        (congrArg η₁ (Subtype.ext ht))
    have hηh : η ((M.restrictSubgraph hU).orient.head e) =
        η₁ ((M.restrictSubgraph hA).orient.head e₁) :=
      (hη_left _ (hh ▸ ((M.restrictSubgraph hA).orient.head e₁).property)).trans
        (congrArg η₁ (Subtype.ext hh))
    rw [hηt, hηh]; exact hη₁ e₁
  · let e₂ : E(H₂) := ⟨eU.val, he₂⟩
    have ht : ((M.restrictSubgraph hU).orient.tail e).val =
        ((M.restrictSubgraph hB).orient.tail e₂).val :=
      (M.orient.coe_restrict_tail hU eU).trans (M.orient.coe_restrict_tail hB e₂).symm
    have hh : ((M.restrictSubgraph hU).orient.head e).val =
        ((M.restrictSubgraph hB).orient.head e₂).val :=
      (M.orient.coe_restrict_head hU eU).trans (M.orient.coe_restrict_head hB e₂).symm
    have hηt : η ((M.restrictSubgraph hU).orient.tail e) =
        η₂ ((M.restrictSubgraph hB).orient.tail e₂) :=
      (hη_right _ (ht ▸ ((M.restrictSubgraph hB).orient.tail e₂).property)).trans
        (congrArg η₂ (Subtype.ext ht))
    have hηh : η ((M.restrictSubgraph hU).orient.head e) =
        η₂ ((M.restrictSubgraph hB).orient.head e₂) :=
      (hη_right _ (hh ▸ ((M.restrictSubgraph hB).orient.head e₂).property)).trans
        (congrArg η₂ (Subtype.ext hh))
    rw [hηt, hηh]; exact hη₂ e₂

/-- If two subgraphs `H₁, H₂ ≤ M.graph` are `f`-balanced and have disjoint vertex sets, then their
compatible union is `f`-balanced. -/
theorem isHomBalanced_union_of_disjoint {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    {H₁ H₂ : Graph α β} (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (hbalA : (M.restrictSubgraph hA).IsHomBalanced f)
    (hbalB : (M.restrictSubgraph hB).IsHomBalanced f)
    (hdisj : Disjoint V(H₁) V(H₂)) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hA hB)).IsHomBalanced f := by
  obtain ⟨η₁, hη₁⟩ := ((M.restrictSubgraph hA).isHomBalanced_iff_exists_potential f).mp hbalA
  obtain ⟨η₂, hη₂⟩ := ((M.restrictSubgraph hB).isHomBalanced_iff_exists_potential f).mp hbalB
  exact M.isHomBalanced_union_of_compatible_potentials f hA hB η₁ η₂ hη₁ hη₂
    fun _ hxA hxB ↦ False.elim (Set.disjoint_left.mp hdisj hxA hxB)

private theorem liftSerrePath_eq_of_restrict_eq {H K₁ K₂ : Graph α β}
    (hK₁ : K₁ ≤ M.graph) (hK₂ : K₂ ≤ M.graph) (hH₁ : H ≤ K₁) (hH₂ : H ≤ K₂)
    {u v : V(H)} (p : ((M.restrictSubgraph hK₁).restrictSubgraph hH₁).toSerreGraph.Path u v) :
    ∃ q : ((M.restrictSubgraph hK₂).restrictSubgraph hH₂).toSerreGraph.Path u v,
      (M.restrictSubgraph hK₂).walkGain ((M.restrictSubgraph hK₂).liftSerrePath hH₂ q) =
        (M.restrictSubgraph hK₁).walkGain ((M.restrictSubgraph hK₁).liftSerrePath hH₁ p) := by
  have hEq : (M.restrictSubgraph hK₁).restrictSubgraph hH₁ =
      (M.restrictSubgraph hK₂).restrictSubgraph hH₂ := by
    rw [M.restrictSubgraph_restrictSubgraph hK₁ hH₁, M.restrictSubgraph_restrictSubgraph hK₂ hH₂]
  have haux : ∀ {N₁ N₂ : GainGraph α β Γ} (hN : N₁ = N₂) {a b : V(N₁.graph)}
      (pa : N₁.toSerreGraph.Path a b),
      ∃ pb : N₂.toSerreGraph.Path ⟨a.val, hN ▸ a.property⟩ ⟨b.val, hN ▸ b.property⟩,
        N₂.walkGain pb = N₁.walkGain pa := by rintro N₁ N₂ rfl a b pa; exact ⟨pa, rfl⟩
  obtain ⟨q, hq⟩ := haux hEq p
  exact ⟨q, (((M.restrictSubgraph hK₂).walkGain_liftSerrePath hH₂ q).trans hq).trans
    ((M.restrictSubgraph hK₁).walkGain_liftSerrePath hH₁ p).symm⟩

/-- If two subgraphs `H₁, H₂ ≤ M.graph` are `f`-balanced and their intersection `H₁ ⊓ H₂` is
connected, then their compatible union is `f`-balanced. -/
theorem isHomBalanced_union_of_connected_inf {Δ : Type*} [Group Δ] (f : Γ →* Δ)
    {H₁ H₂ : Graph α β} (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (hbalA : (M.restrictSubgraph hA).IsHomBalanced f)
    (hbalB : (M.restrictSubgraph hB).IsHomBalanced f)
    (hconn : (H₁ ⊓ H₂).Connected) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hA hB)).IsHomBalanced f := by
  obtain ⟨η₁, hη₁⟩ := ((M.restrictSubgraph hA).isHomBalanced_iff_exists_potential f).mp hbalA
  obtain ⟨η₂, hη₂⟩ := ((M.restrictSubgraph hB).isHomBalanced_iff_exists_potential f).mp hbalB
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  let η₁' : V(H₁) → Δ := η₁
  let η₂₀ : V(H₂) → Δ := η₂
  let c : Δ := (η₂₀ ⟨v₀, hv₀.2⟩)⁻¹ * η₁' ⟨v₀, hv₀.1⟩
  let η₂' : V(H₂) → Δ := fun v ↦ η₂₀ v * c
  have hη₂' : ∀ e : E(H₂),
      f ((M.restrictSubgraph hB).gain e) =
        η₂' ((M.restrictSubgraph hB).orient.tail e) *
          (η₂' ((M.restrictSubgraph hB).orient.head e))⁻¹ := by
    intro e; simp only [η₂', η₂₀, hη₂ e]; group
  have hagree : ∀ (x : α) (hxA : x ∈ V(H₁)) (hxB : x ∈ V(H₂)),
      η₁' ⟨x, hxA⟩ = η₂' ⟨x, hxB⟩ := fun x hxA hxB ↦ by
    have hIA : H₁ ⊓ H₂ ≤ H₁ := inf_le_left
    have hIB : H₁ ⊓ H₂ ≤ H₂ := inf_le_right
    obtain ⟨p⟩ := (((M.restrictSubgraph hA).restrictSubgraph hIA).nonempty_serrePath_iff_reachable
      ⟨v₀, hv₀⟩ ⟨x, ⟨hxA, hxB⟩⟩).mpr (hconn.reachable hv₀ ⟨hxA, hxB⟩)
    obtain ⟨q, hq⟩ := M.liftSerrePath_eq_of_restrict_eq hA hB hIA hIB p
    have heqA : f ((M.restrictSubgraph hA).walkGain ((M.restrictSubgraph hA).liftSerrePath hIA p)) =
        η₁' ⟨v₀, hv₀.1⟩ * (η₁' ⟨x, hxA⟩)⁻¹ :=
      IsHomBalanced.potential_eq_of_path (M.restrictSubgraph hA) f η₁' hη₁
        ((M.restrictSubgraph hA).liftSerrePath hIA p)
    have heqB : f ((M.restrictSubgraph hB).walkGain ((M.restrictSubgraph hB).liftSerrePath hIB q)) =
        η₂' ⟨v₀, hv₀.2⟩ * (η₂' ⟨x, hxB⟩)⁻¹ :=
      IsHomBalanced.potential_eq_of_path (M.restrictSubgraph hB) f η₂' hη₂'
        ((M.restrictSubgraph hB).liftSerrePath hIB q)
    have hbase : η₂' ⟨v₀, hv₀.2⟩ = η₁' ⟨v₀, hv₀.1⟩ := by simp only [η₂', c]; group
    have hcomb : η₁' ⟨v₀, hv₀.1⟩ * (η₁' ⟨x, hxA⟩)⁻¹ = η₁' ⟨v₀, hv₀.1⟩ * (η₂' ⟨x, hxB⟩)⁻¹ :=
      heqA.symm.trans ((congrArg f hq.symm).trans (heqB.trans (by rw [hbase])))
    exact inv_injective (mul_left_cancel hcomb)
  exact M.isHomBalanced_union_of_compatible_potentials f hA hB η₁' η₂' hη₁ hη₂' hagree

/-- Specialization of `isHomBalanced_union_of_disjoint` to global balance `IsBalanced`. -/
theorem isBalanced_union_of_disjoint {H₁ H₂ : Graph α β} (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (hbalA : (M.restrictSubgraph hA).IsBalanced) (hbalB : (M.restrictSubgraph hB).IsBalanced)
    (hdisj : Disjoint V(H₁) V(H₂)) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hA hB)).IsBalanced := by
  rw [isBalanced_iff_isHomBalanced_id] at hbalA hbalB ⊢
  exact M.isHomBalanced_union_of_disjoint (MonoidHom.id Γ) hA hB hbalA hbalB hdisj

/-- Specialization of `isHomBalanced_union_of_connected_inf` to global balance `IsBalanced`. -/
theorem isBalanced_union_of_connected_inf {H₁ H₂ : Graph α β}
    (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (hbalA : (M.restrictSubgraph hA).IsBalanced) (hbalB : (M.restrictSubgraph hB).IsBalanced)
    (hconn : (H₁ ⊓ H₂).Connected) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hA hB)).IsBalanced := by
  rw [isBalanced_iff_isHomBalanced_id] at hbalA hbalB ⊢
  exact M.isHomBalanced_union_of_connected_inf (MonoidHom.id Γ) hA hB hbalA hbalB hconn

end BalancedUnion

/-! ### Bundled isomorphisms of gain multigraphs -/

section Iso

/-- A bundled isomorphism between two `Γ`-gain multigraphs, allowing per-edge orientation reversal
accompanied by gain inversion. -/
@[ext] structure Iso {α₁ β₁ α₂ β₂ : Type*} (M₁ : GainGraph α₁ β₁ Γ) (M₂ : GainGraph α₂ β₂ Γ) where
  /-- Vertex bijection. -/
  equivV : V(M₁.graph) ≃ V(M₂.graph)
  /-- Edge bijection. -/
  equivE : E(M₁.graph) ≃ E(M₂.graph)
  /-- Boolean indicator recording whether edge `e` reverses orientation under `equivE`. -/
  flip : E(M₁.graph) → Bool
  /-- Compatibility of `equivV` and `equivE` with tails (or heads when `flip e = true`). -/
  map_tail : ∀ e : E(M₁.graph),
    (if flip e then M₂.orient.head (equivE e) else M₂.orient.tail (equivE e)) =
      equivV (M₁.orient.tail e)
  /-- Compatibility of `equivV` and `equivE` with heads (or tails when `flip e = true`). -/
  map_head : ∀ e : E(M₁.graph),
    (if flip e then M₂.orient.tail (equivE e) else M₂.orient.head (equivE e)) =
      equivV (M₁.orient.head e)
  /-- Compatibility of gains, inverting when `flip e = true`. -/
  map_gain : ∀ e : E(M₁.graph),
    (if flip e then (M₂.gain (equivE e))⁻¹ else M₂.gain (equivE e)) = M₁.gain e

namespace Iso

variable {α₁ β₁ α₂ β₂ α₃ β₃ : Type*}
  {M₁ : GainGraph α₁ β₁ Γ} {M₂ : GainGraph α₂ β₂ Γ} {M₃ : GainGraph α₃ β₃ Γ}

/-- Identity isomorphism of a gain multigraph. -/
@[expose, refl] def refl (M : GainGraph α₁ β₁ Γ) : Iso M M where
  equivV := Equiv.refl V(M.graph)
  equivE := Equiv.refl E(M.graph)
  flip _ := false
  map_tail _ := rfl
  map_head _ := rfl
  map_gain _ := rfl

@[simp, grind =] theorem refl_equivV (M : GainGraph α₁ β₁ Γ) :
    (refl M).equivV = Equiv.refl V(M.graph) := rfl

@[simp, grind =] theorem refl_equivE (M : GainGraph α₁ β₁ Γ) :
    (refl M).equivE = Equiv.refl E(M.graph) := rfl

@[simp, grind =] theorem refl_flip (M : GainGraph α₁ β₁ Γ) (e : E(M.graph)) :
    (refl M).flip e = false := rfl

/-- Inverse of a gain-multigraph isomorphism. -/
@[expose, symm] def symm (φ : Iso M₁ M₂) : Iso M₂ M₁ where
  equivV := φ.equivV.symm
  equivE := φ.equivE.symm
  flip e := φ.flip (φ.equivE.symm e)
  map_tail e := by
    have ht := φ.map_tail (φ.equivE.symm e); have hh := φ.map_head (φ.equivE.symm e)
    cases hfl : φ.flip (φ.equivE.symm e) <;> simp_all
  map_head e := by
    have ht := φ.map_tail (φ.equivE.symm e); have hh := φ.map_head (φ.equivE.symm e)
    cases hfl : φ.flip (φ.equivE.symm e) <;> simp_all
  map_gain e := by
    have hg := φ.map_gain (φ.equivE.symm e)
    cases hfl : φ.flip (φ.equivE.symm e)
    · simp_all
    · simp only [hfl, ↓reduceIte, Equiv.apply_symm_apply] at hg ⊢; rw [← hg, inv_inv]

@[simp, grind =] theorem symm_equivV (φ : Iso M₁ M₂) : φ.symm.equivV = φ.equivV.symm := rfl

@[simp, grind =] theorem symm_equivE (φ : Iso M₁ M₂) : φ.symm.equivE = φ.equivE.symm := rfl

@[simp, grind =] theorem symm_flip (φ : Iso M₁ M₂) (e : E(M₂.graph)) :
    φ.symm.flip e = φ.flip (φ.equivE.symm e) := rfl

@[simp, grind =] theorem symm_symm (φ : Iso M₁ M₂) : φ.symm.symm = φ := by ext v <;> simp

/-- Composition of gain-multigraph isomorphisms (`φ` followed by `ψ`). -/
@[expose, trans] def trans (φ : Iso M₁ M₂) (ψ : Iso M₂ M₃) : Iso M₁ M₃ where
  equivV := φ.equivV.trans ψ.equivV
  equivE := φ.equivE.trans ψ.equivE
  flip e := xor (φ.flip e) (ψ.flip (φ.equivE e))
  map_tail e := by
    have ht₁ := φ.map_tail e; have hh₁ := φ.map_head e
    have ht₂ := ψ.map_tail (φ.equivE e); have hh₂ := ψ.map_head (φ.equivE e)
    cases h₁ : φ.flip e <;> cases h₂ : ψ.flip (φ.equivE e) <;> simp_all
  map_head e := by
    have ht₁ := φ.map_tail e; have hh₁ := φ.map_head e
    have ht₂ := ψ.map_tail (φ.equivE e); have hh₂ := ψ.map_head (φ.equivE e)
    cases h₁ : φ.flip e <;> cases h₂ : ψ.flip (φ.equivE e) <;> simp_all
  map_gain e := by
    have hg₁ := φ.map_gain e; have hg₂ := ψ.map_gain (φ.equivE e)
    cases h₁ : φ.flip e <;> cases h₂ : ψ.flip (φ.equivE e)
    · simp_all
    · simp_all
    · simp_all
    · simp only [h₁, h₂, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Equiv.trans_apply] at hg₁ hg₂ ⊢
      rw [← hg₁, ← hg₂, inv_inv]

@[simp, grind =] theorem trans_equivV (φ : Iso M₁ M₂) (ψ : Iso M₂ M₃) :
    (φ.trans ψ).equivV = φ.equivV.trans ψ.equivV := rfl

@[simp, grind =] theorem trans_equivE (φ : Iso M₁ M₂) (ψ : Iso M₂ M₃) :
    (φ.trans ψ).equivE = φ.equivE.trans ψ.equivE := rfl

@[simp, grind =] theorem trans_flip (φ : Iso M₁ M₂) (ψ : Iso M₂ M₃) (e : E(M₁.graph)) :
    (φ.trans ψ).flip e = xor (φ.flip e) (ψ.flip (φ.equivE e)) := rfl

/-- The induced `TauCeti.SerreGraph.Iso` between `M₁.toSerreGraph` and `M₂.toSerreGraph`. -/
@[expose] def toSerreIso (φ : Iso M₁ M₂) : M₁.toSerreGraph.Iso M₂.toSerreGraph where
  equivV := φ.equivV
  equivE :=
    { toFun := fun d ↦ (φ.equivE d.1, xor d.2 (φ.flip d.1))
      invFun := fun d ↦ (φ.equivE.symm d.1, xor d.2 (φ.flip (φ.equivE.symm d.1)))
      left_inv := fun ⟨e, b⟩ ↦ by
        simp only [Equiv.symm_apply_apply]; cases b <;> cases φ.flip e <;> rfl
      right_inv := fun ⟨e, b⟩ ↦ by
        simp only [Equiv.apply_symm_apply]; cases b <;> cases φ.flip (φ.equivE.symm e) <;> rfl }
  map_src := by
    rintro ⟨e, b⟩; have ht := φ.map_tail e; have hh := φ.map_head e
    cases b <;> cases hfl : φ.flip e <;> simp_all
  map_rev := by rintro ⟨e, b⟩; cases b <;> cases hfl : φ.flip e <;> simp [hfl]

@[simp, grind =] theorem toSerreIso_equivE_apply (φ : Iso M₁ M₂) (d : E(M₁.graph) × Bool) :
    φ.toSerreIso.equivE d = (φ.equivE d.1, xor d.2 (φ.flip d.1)) := rfl

/-- A gain-multigraph isomorphism intertwines `dartGain`. -/
@[grind =] theorem dartGain_toSerreIso (φ : Iso M₁ M₂) (d : M₁.toSerreGraph.E) :
    M₂.dartGain (φ.toSerreIso.equivE d) = M₁.dartGain d := by
  rcases d with ⟨e, b⟩; have hg := φ.map_gain e
  cases b <;> cases hfl : φ.flip e
  · simp_all
  · simp only [toSerreIso_equivE_apply, hfl, Bool.xor_true, Bool.not_false, dartGain_true,
      dartGain_false, ↓reduceIte] at hg ⊢; rw [← hg, inv_inv]
  · simp_all
  · simp_all

/-- Pushing a path forward along `φ.toSerreIso` preserves `walkGain`. -/
@[simp, grind =] theorem walkGain_mapPath (φ : Iso M₁ M₂) {u v : V(M₁.graph)}
    (p : M₁.toSerreGraph.Path u v) :
    M₂.walkGain (φ.toSerreIso.toHom.toPrefunctor.mapPath p) = M₁.walkGain p := by
  rw [walkGain_def, TauCeti.SerreGraph.Hom.pathGain_mapPath]
  have hcomp : M₂.dartGain ∘ φ.toSerreIso.toHom.mapE = M₁.dartGain :=
    funext fun d ↦ φ.dartGain_toSerreIso d
  rw [hcomp, walkGain_def]

/-- Gain-multigraph isomorphisms preserve homomorphism-balance. -/
theorem isHomBalanced_iff {Δ : Type*} [Group Δ] (f : Γ →* Δ) (φ : Iso M₁ M₂) :
    M₁.IsHomBalanced f ↔ M₂.IsHomBalanced f := by
  rw [M₁.isHomBalanced_iff_forall_closed_path, M₂.isHomBalanced_iff_forall_closed_path]
  refine ⟨fun h v c ↦ ?_, fun h v c ↦ ?_⟩
  · rw [← φ.symm.walkGain_mapPath c]
    exact h (φ.symm.equivV v) (φ.symm.toSerreIso.toHom.toPrefunctor.mapPath c)
  · rw [← φ.walkGain_mapPath c]
    exact h (φ.equivV v) (φ.toSerreIso.toHom.toPrefunctor.mapPath c)

/-- Gain-multigraph isomorphisms preserve global balance. -/
theorem isBalanced_iff (φ : Iso M₁ M₂) : M₁.IsBalanced ↔ M₂.IsBalanced := by
  simpa [isBalanced_iff_isHomBalanced_id] using φ.isHomBalanced_iff (MonoidHom.id Γ)

end Iso

end Iso

/-! ### Concrete non-vacuity witnesses -/

section Examples

/-- A balanced two-vertex segment gain multigraph on `Bool` with a single edge carrying gain `g`. -/
@[expose] def segmentExample (g : Γ) : GainGraph Bool Unit Γ where
  graph := Graph.banana false true Set.univ
  orient := { tail _ := ⟨false, by simp⟩, head _ := ⟨true, by simp⟩, isLink _ := by simp }
  gain _ := g
  gain_ne_one_of_isLoop _ h := by simp at h
  eq_of_same_orient_gain_eq _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)
  eq_of_rev_orient_gain_eq_inv _ _ ht _ _ := by simp at ht

/-- Every two-vertex single-edge segment gain multigraph is balanced. -/
theorem isBalanced_segmentExample (g : Γ) : (segmentExample g).IsBalanced := by
  rw [isBalanced_iff_exists_potential]
  exact ⟨fun v ↦ if v.val then 1 else g, fun _ ↦ by simp [segmentExample]⟩

/-- A single-vertex bouquet with one loop carrying the order-2 gain `(-1 : ℤˣ)`: witnesses that
the loop and parallel-edge axioms of `Graph.GainGraph` allow an order-2 loop. -/
@[expose] def orderTwoLoopExample : GainGraph Unit Unit ℤˣ where
  graph := Graph.bouquet () Set.univ
  orient := { tail _ := ⟨(), by simp⟩, head _ := ⟨(), by simp⟩, isLink _ := by simp }
  gain _ := -1
  gain_ne_one_of_isLoop _ _ := by decide
  eq_of_same_orient_gain_eq _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)
  eq_of_rev_orient_gain_eq_inv _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)

/-- The single-vertex order-2 loop gain multigraph is unbalanced. -/
theorem not_isBalanced_orderTwoLoopExample : ¬ orderTwoLoopExample.IsBalanced := by
  intro hbal
  rw [isBalanced_iff_forall_closed_path] at hbal
  let e : E(orderTwoLoopExample.graph) := ⟨(), by simp [orderTwoLoopExample]⟩
  have h1 := hbal ⟨(), by simp [orderTwoLoopExample]⟩ (orderTwoLoopExample.posArrow e).toPath
  rw [walkGain_dart_true] at h1
  exact (by decide : (-1 : ℤˣ) ≠ 1) h1

end Examples

end GainGraph

end Graph
