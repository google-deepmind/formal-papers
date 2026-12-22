/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.FrameCircuit
public import PaperLib.Combinatorics.Matroid.FrameRepresentation

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Group

/-!
# Dowling Gain Graphs and Dowling Geometries

This module constructs the rank-`r` Dowling geometry `Matroid.dowlingGeometry r G` over a finite
group `G` as Zaslavsky's frame matroid (`TauCeti.SerreGraph.frameMatroid`) of the Dowling gain
graph `Matroid.dowlingSerreGraph r G` with gains in `G × Multiplicative (ZMod 2)`:
unbalanced loops `(1, Multiplicative.ofAdd 1)` at each vertex `u : Fin r` and directed links
`(g, 1)` for every `u < v` and `g : G`.

We establish the edge-bijection and gain API together with basic structural invariants:
`dowlingGeometry_rank`, `dowlingGeometry_loopless`, `dowlingGeometry_simple`,
`dowlingGeometry_indep_loops`, triangle and handcuff `3`-circuits
(`dowlingGeometry_isCircuit_triangle_iff`, `dowlingGeometry_isCircuit_handcuff`), and the low-rank
identifications `dowlingGeometry_rank_one_eq_freeOn` (`r = 1`) and
`dowlingGeometry_rank_two_eq_unifOn` (`r = 2`).

## Main declarations

- **Dowling gain graph & geometry**: `Matroid.DowlingEdge`, `Matroid.DowlingEdge.src`,
  `Matroid.DowlingEdge.tgt`, `Matroid.DowlingEdge.gain`, `Matroid.dowlingSerreGraph`,
  `Matroid.dowlingLoop`, `Matroid.dowlingLink`, `Matroid.dowlingEdgeEquiv`,
  `Matroid.dowlingGain`, `Matroid.isGainAssignment_dowlingGain`, `Matroid.dowlingGeometry`.
- **Structural invariants & circuits**: `Matroid.not_isBalancedOn_dowlingGain_of_loop`,
  `Matroid.dowlingGeometry_rank`, `Matroid.dowlingGeometry_loopless`,
  `Matroid.dowlingGeometry_simple`, `Matroid.dowlingGeometry_indep_loops`,
  `Matroid.dowlingGeometry_isCircuit_triangle_iff`, `Matroid.dowlingGeometry_isCircuit_handcuff`,
  `Matroid.dowlingGeometry_rank_one_eq_freeOn`, `Matroid.dowlingGeometry_rank_two_eq_unifOn`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

open Set Function Finset TauCeti
open scoped Graph

universe u

namespace Matroid

/-! ### 1. Dowling Gain Graphs and Dowling Geometries -/

section DowlingConstruction

/-- Directed edge type of the rank-`r` Dowling gain graph over a group `G`: one unbalanced loop
`.loop u` at each `u : Fin r`, and one link `.link u v huv g` for each `u < v` and `g : G`. -/
inductive DowlingEdge (r : ℕ) (G : Type u) : Type u
  | loop (u : Fin r) : DowlingEdge r G
  | link (u v : Fin r) (huv : u < v) (g : G) : DowlingEdge r G
  deriving DecidableEq

/-- Finiteness of `DowlingEdge r G` when `G` is finite. -/
instance instFiniteDowlingEdge (r : ℕ) (G : Type u) [Finite G] :
    Finite (DowlingEdge r G) := by
  let toSum : DowlingEdge r G → Fin r ⊕ (Fin r × Fin r × G)
    | .loop u => .inl u
    | .link u v _ g => .inr (u, v, g)
  refine Finite.of_injective toSum fun e₁ e₂ h ↦ ?_
  cases e₁ <;> cases e₂ <;> simp only [toSum] at h
  · exact congrArg DowlingEdge.loop (Sum.inl.inj h)
  · cases h
  · cases h
  · have h' := Sum.inr.inj h
    have hu : _ = _ := congrArg Prod.fst h'
    have hv : _ = _ := congrArg (fun p ↦ p.2.1) h'
    have hg : _ = _ := congrArg (fun p ↦ p.2.2) h'
    subst hu hv hg; rfl

/-- Initial vertex of a `DowlingEdge r G`. -/
def DowlingEdge.src {r : ℕ} {G : Type u} : DowlingEdge r G → Fin r
  | .loop u => u
  | .link u _ _ _ => u

/-- Definitional expansion of `DowlingEdge.src`. -/
theorem DowlingEdge.src_def {r : ℕ} {G : Type u} (e : DowlingEdge r G) :
    e.src = match e with | .loop u => u | .link u _ _ _ => u := rfl

@[simp, grind =]
theorem DowlingEdge.src_loop {r : ℕ} {G : Type u} (u : Fin r) :
    (DowlingEdge.loop u : DowlingEdge r G).src = u := rfl

@[simp, grind =]
theorem DowlingEdge.src_link {r : ℕ} {G : Type u} (u v : Fin r) (huv : u < v) (g : G) :
    (DowlingEdge.link u v huv g).src = u := rfl

/-- Terminal vertex of a `DowlingEdge r G`. -/
def DowlingEdge.tgt {r : ℕ} {G : Type u} : DowlingEdge r G → Fin r
  | .loop u => u
  | .link _ v _ _ => v

/-- Definitional expansion of `DowlingEdge.tgt`. -/
theorem DowlingEdge.tgt_def {r : ℕ} {G : Type u} (e : DowlingEdge r G) :
    e.tgt = match e with | .loop u => u | .link _ v _ _ => v := rfl

@[simp, grind =]
theorem DowlingEdge.tgt_loop {r : ℕ} {G : Type u} (u : Fin r) :
    (DowlingEdge.loop u : DowlingEdge r G).tgt = u := rfl

@[simp, grind =]
theorem DowlingEdge.tgt_link {r : ℕ} {G : Type u} (u v : Fin r) (huv : u < v) (g : G) :
    (DowlingEdge.link u v huv g).tgt = v := rfl

/-- Forward gain label of a `DowlingEdge r G` in `G × Multiplicative (ZMod 2)`: loops carry
`(1, Multiplicative.ofAdd 1)` and links carry `(g, 1)`. -/
def DowlingEdge.gain {r : ℕ} {G : Type u} [Group G] :
    DowlingEdge r G → G × Multiplicative (ZMod 2)
  | .loop _ => (1, Multiplicative.ofAdd 1)
  | .link _ _ _ g => (g, 1)

/-- Definitional expansion of `DowlingEdge.gain`. -/
theorem DowlingEdge.gain_def {r : ℕ} {G : Type u} [Group G] (e : DowlingEdge r G) :
    e.gain = match e with
      | .loop _ => (1, Multiplicative.ofAdd 1)
      | .link _ _ _ g => (g, 1) := rfl

@[simp, grind =]
theorem DowlingEdge.gain_loop {r : ℕ} {G : Type u} [Group G] (u : Fin r) :
    (DowlingEdge.loop u : DowlingEdge r G).gain = (1, Multiplicative.ofAdd 1) := rfl

@[simp, grind =]
theorem DowlingEdge.gain_link {r : ℕ} {G : Type u} [Group G] (u v : Fin r) (huv : u < v)
    (g : G) :
    (DowlingEdge.link u v huv g).gain = (g, 1) := rfl

/-- The underlying `TauCeti.SerreGraph` of the rank-`r` Dowling gain graph over `G`, with
vertex type `Fin r` and directed edges `DowlingEdge r G`. -/
def dowlingSerreGraph (r : ℕ) (G : Type u) : SerreGraph.{0, u} :=
  SerreGraph.ofDirected (V := Fin r) (E := DowlingEdge r G) DowlingEdge.src DowlingEdge.tgt

/-- Definitional expansion of `Matroid.dowlingSerreGraph`. -/
theorem dowlingSerreGraph_def (r : ℕ) (G : Type u) :
    dowlingSerreGraph r G =
      SerreGraph.ofDirected (V := Fin r) (E := DowlingEdge r G)
        DowlingEdge.src DowlingEdge.tgt := rfl

/-- Vertex type finiteness for `dowlingSerreGraph r G`. -/
instance instFiniteDowlingSerreGraphV (r : ℕ) (G : Type u) :
    Finite (dowlingSerreGraph r G).V :=
  inferInstanceAs (Finite (Fin r))

/-- Dart type finiteness for `dowlingSerreGraph r G` when `G` is finite. -/
instance instFiniteDowlingSerreGraphE (r : ℕ) (G : Type u) [Finite G] :
    Finite (dowlingSerreGraph r G).E :=
  inferInstanceAs (Finite (DowlingEdge r G × Bool))

/-- Vertex type finiteness for `dowlingSerreGraph r G`. -/
theorem dowlingSerreGraph_finiteV (r : ℕ) (G : Type u) : Finite (dowlingSerreGraph r G).V :=
  instFiniteDowlingSerreGraphV r G

/-- Dart type finiteness for `dowlingSerreGraph r G` when `G` is finite. -/
theorem dowlingSerreGraph_finiteE (r : ℕ) (G : Type u) [Finite G] :
    Finite (dowlingSerreGraph r G).E :=
  instFiniteDowlingSerreGraphE r G

/-- Geometric edge type finiteness for `dowlingSerreGraph r G` when `G` is finite. -/
theorem dowlingSerreGraph_finiteEdge (r : ℕ) (G : Type u) [Finite G] :
    Finite (dowlingSerreGraph r G).Edge :=
  inferInstance

@[simp, grind =]
theorem dowlingSerreGraph_rev (r : ℕ) (G : Type u) (d : DowlingEdge r G × Bool) :
    (dowlingSerreGraph r G).rev d = (d.1, !d.2) := rfl

@[simp, grind =]
theorem dowlingSerreGraph_src_true (r : ℕ) (G : Type u) (e : DowlingEdge r G) :
    (dowlingSerreGraph r G).src (e, true) = e.src := rfl

@[simp, grind =]
theorem dowlingSerreGraph_src_false (r : ℕ) (G : Type u) (e : DowlingEdge r G) :
    (dowlingSerreGraph r G).src (e, false) = e.tgt := rfl

@[simp, grind =]
theorem dowlingSerreGraph_tgt_true (r : ℕ) (G : Type u) (e : DowlingEdge r G) :
    (dowlingSerreGraph r G).tgt (e, true) = e.tgt := rfl

@[simp, grind =]
theorem dowlingSerreGraph_tgt_false (r : ℕ) (G : Type u) (e : DowlingEdge r G) :
    (dowlingSerreGraph r G).tgt (e, false) = e.src := rfl

/-- The geometric edge of `dowlingSerreGraph r G` corresponding to the unbalanced loop at
vertex `u : Fin r`. -/
def dowlingLoop (r : ℕ) (G : Type u) (u : Fin r) : (dowlingSerreGraph r G).Edge :=
  (dowlingSerreGraph r G).edge (DowlingEdge.loop u, true)

/-- Definitional expansion of `Matroid.dowlingLoop`. -/
theorem dowlingLoop_def (r : ℕ) (G : Type u) (u : Fin r) :
    dowlingLoop r G u = (dowlingSerreGraph r G).edge (DowlingEdge.loop u, true) := rfl

/-- The geometric edge of `dowlingSerreGraph r G` corresponding to the link from `u` to `v`
(`u < v`) with label `g : G`. -/
def dowlingLink (r : ℕ) (G : Type u) (u v : Fin r) (huv : u < v) (g : G) :
    (dowlingSerreGraph r G).Edge :=
  (dowlingSerreGraph r G).edge (DowlingEdge.link u v huv g, true)

/-- Definitional expansion of `Matroid.dowlingLink`. -/
theorem dowlingLink_def (r : ℕ) (G : Type u) (u v : Fin r) (huv : u < v) (g : G) :
    dowlingLink r G u v huv g =
      (dowlingSerreGraph r G).edge (DowlingEdge.link u v huv g, true) := rfl

@[simp, grind =]
theorem dowlingSerreGraph_edge_loop (r : ℕ) (G : Type u) (u : Fin r) (b : Bool) :
    (dowlingSerreGraph r G).edge (DowlingEdge.loop u, b) = dowlingLoop r G u := by
  cases b
  · exact (dowlingSerreGraph r G).edge_rev (DowlingEdge.loop u, true)
  · rfl

@[simp, grind =]
theorem dowlingSerreGraph_edge_link (r : ℕ) (G : Type u) (u v : Fin r) (huv : u < v) (g : G)
    (b : Bool) :
    (dowlingSerreGraph r G).edge (DowlingEdge.link u v huv g, b) =
      dowlingLink r G u v huv g := by
  cases b
  · exact (dowlingSerreGraph r G).edge_rev (DowlingEdge.link u v huv g, true)
  · rfl

/-- Canonical bijection between geometric edges of `dowlingSerreGraph r G` and `DowlingEdge r G`.
-/
noncomputable def dowlingEdgeEquiv (r : ℕ) (G : Type u) :
    (dowlingSerreGraph r G).Edge ≃ DowlingEdge r G :=
  SerreGraph.ofDirectedEdgeEquiv (V := Fin r) (E := DowlingEdge r G)
    DowlingEdge.src DowlingEdge.tgt

/-- Definitional expansion of `Matroid.dowlingEdgeEquiv`. -/
theorem dowlingEdgeEquiv_def (r : ℕ) (G : Type u) :
    dowlingEdgeEquiv r G =
      SerreGraph.ofDirectedEdgeEquiv (V := Fin r) (E := DowlingEdge r G)
        DowlingEdge.src DowlingEdge.tgt := rfl

@[simp, grind =]
theorem dowlingEdgeEquiv_dowlingLoop (r : ℕ) (G : Type u) (u : Fin r) :
    dowlingEdgeEquiv r G (dowlingLoop r G u) = DowlingEdge.loop u :=
  SerreGraph.ofDirectedEdgeEquiv_apply_edge _ _ _

@[simp, grind =]
theorem dowlingEdgeEquiv_dowlingLink (r : ℕ) (G : Type u) (u v : Fin r) (huv : u < v) (g : G) :
    dowlingEdgeEquiv r G (dowlingLink r G u v huv g) = DowlingEdge.link u v huv g :=
  SerreGraph.ofDirectedEdgeEquiv_apply_edge _ _ _

@[simp, grind =]
theorem dowlingEdgeEquiv_symm_loop (r : ℕ) (G : Type u) (u : Fin r) :
    (dowlingEdgeEquiv r G).symm (DowlingEdge.loop u) = dowlingLoop r G u := rfl

@[simp, grind =]
theorem dowlingEdgeEquiv_symm_link (r : ℕ) (G : Type u) (u v : Fin r) (huv : u < v) (g : G) :
    (dowlingEdgeEquiv r G).symm (DowlingEdge.link u v huv g) = dowlingLink r G u v huv g := rfl

/-- Loops and links represent distinct geometric edges in `dowlingSerreGraph r G`. -/
theorem dowlingLoop_ne_dowlingLink {r : ℕ} {G : Type u} (u u' v' : Fin r) (huv : u' < v')
    (g : G) : dowlingLoop r G u ≠ dowlingLink r G u' v' huv g := fun h ↦ by
  have h' := congrArg (dowlingEdgeEquiv r G) h
  simp only [dowlingEdgeEquiv_dowlingLoop, dowlingEdgeEquiv_dowlingLink] at h'
  cases h'

/-- Links and loops represent distinct geometric edges in `dowlingSerreGraph r G`. -/
theorem dowlingLink_ne_dowlingLoop {r : ℕ} {G : Type u} (u' v' : Fin r) (huv : u' < v')
    (g : G) (u : Fin r) : dowlingLink r G u' v' huv g ≠ dowlingLoop r G u :=
  (dowlingLoop_ne_dowlingLink u u' v' huv g).symm

/-- `dowlingLoop r G` is injective in the vertex `u : Fin r`. -/
@[simp, grind =]
theorem dowlingLoop_inj {r : ℕ} {G : Type u} {u₁ u₂ : Fin r} :
    dowlingLoop r G u₁ = dowlingLoop r G u₂ ↔ u₁ = u₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg (dowlingEdgeEquiv r G) h
  simp only [dowlingEdgeEquiv_dowlingLoop] at h'
  exact DowlingEdge.loop.inj h'

/-- `dowlingLink r G` is injective in `(u, v, g)`. -/
@[simp, grind =]
theorem dowlingLink_inj {r : ℕ} {G : Type u} {u₁ v₁ u₂ v₂ : Fin r} {h₁ : u₁ < v₁}
    {h₂ : u₂ < v₂} {g₁ g₂ : G} :
    dowlingLink r G u₁ v₁ h₁ g₁ = dowlingLink r G u₂ v₂ h₂ g₂ ↔
      u₁ = u₂ ∧ v₁ = v₂ ∧ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' := congrArg (dowlingEdgeEquiv r G) h
    simp only [dowlingEdgeEquiv_dowlingLink] at h'
    cases h'
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Induction/case-analysis principle on geometric edges of `dowlingSerreGraph r G`. -/
@[elab_as_elim]
theorem dowlingEdge_ind {r : ℕ} {G : Type u} {motive : (dowlingSerreGraph r G).Edge → Prop}
    (hloop : ∀ u : Fin r, motive (dowlingLoop r G u))
    (hlink : ∀ (u v : Fin r) (huv : u < v) (g : G), motive (dowlingLink r G u v huv g))
    (q : (dowlingSerreGraph r G).Edge) : motive q := by
  rw [← (dowlingEdgeEquiv r G).symm_apply_apply q]
  cases dowlingEdgeEquiv r G q with
  | loop u => exact hloop u
  | link u v huv g => exact hlink u v huv g

/-- The `G × Multiplicative (ZMod 2)`-gain assignment on `dowlingSerreGraph r G`. -/
def dowlingGain (r : ℕ) (G : Type u) [Group G] :
    (dowlingSerreGraph r G).E → G × Multiplicative (ZMod 2) :=
  SerreGraph.ofDirectedGain DowlingEdge.gain

/-- Definitional expansion of `Matroid.dowlingGain`. -/
theorem dowlingGain_def (r : ℕ) (G : Type u) [Group G] :
    dowlingGain r G = SerreGraph.ofDirectedGain DowlingEdge.gain := rfl

@[simp, grind =]
theorem dowlingGain_true (r : ℕ) (G : Type u) [Group G] (e : DowlingEdge r G) :
    dowlingGain r G (e, true) = e.gain := rfl

@[simp, grind =]
theorem dowlingGain_false (r : ℕ) (G : Type u) [Group G] (e : DowlingEdge r G) :
    dowlingGain r G (e, false) = e.gain⁻¹ := rfl

/-- `dowlingGain r G` is a valid gain assignment on `dowlingSerreGraph r G`. -/
theorem isGainAssignment_dowlingGain (r : ℕ) (G : Type u) [Group G] :
    (dowlingSerreGraph r G).IsGainAssignment (dowlingGain r G) :=
  SerreGraph.isGainAssignment_ofDirectedGain DowlingEdge.src DowlingEdge.tgt DowlingEdge.gain

/-- **Rank-`r` Dowling Geometry** $Q_r(G)$ over a finite group `G`, constructed as Zaslavsky's
frame matroid on `dowlingSerreGraph r G` with gain `dowlingGain r G`. -/
noncomputable def dowlingGeometry (r : ℕ) (G : Type u) [Group G] [Finite G] :
    Matroid (dowlingSerreGraph r G).Edge :=
  (dowlingSerreGraph r G).frameMatroid (dowlingGain r G) (isGainAssignment_dowlingGain r G)

/-- Definitional expansion of `Matroid.dowlingGeometry`. -/
theorem dowlingGeometry_def (r : ℕ) (G : Type u) [Group G] [Finite G] :
    dowlingGeometry r G =
      (dowlingSerreGraph r G).frameMatroid (dowlingGain r G) (isGainAssignment_dowlingGain r G) :=
  rfl

/-- The ground set of `dowlingGeometry r G` is `Set.univ`. -/
@[simp, grind =]
theorem dowlingGeometry_ground (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).E = Set.univ := rfl

/-- Every finite-group Dowling geometry `dowlingGeometry r G` is a finite matroid. -/
instance instFiniteDowlingGeometry (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).Finite := by
  rw [dowlingGeometry_def]
  infer_instance

/-- Every finite-group Dowling geometry `dowlingGeometry r G` is a finite matroid. -/
theorem dowlingGeometry_finite (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).Finite :=
  instFiniteDowlingGeometry r G

end DowlingConstruction

/-! ### 2. Structural Invariants, Circuits, and Low-Rank Identifications -/

section DowlingGainHelpers

variable {r : ℕ} {G : Type u} [Group G]

private lemma dowlingGain_snd_of_loop {u : Fin r} {b : Bool} :
    (dowlingGain r G (DowlingEdge.loop u, b)).2 = Multiplicative.ofAdd 1 := by
  cases b
  · simp only [dowlingGain_false, DowlingEdge.gain_loop, Prod.snd_inv]
    decide
  · simp [DowlingEdge.gain]

private lemma dowlingGain_of_loop_ne_one {u : Fin r} {b : Bool} :
    dowlingGain r G (DowlingEdge.loop u, b) ≠ 1 := by
  intro h
  have h2 : (dowlingGain r G (DowlingEdge.loop u, b)).2 = 1 := congrArg Prod.snd h
  rw [dowlingGain_snd_of_loop] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

private lemma dowlingGain_snd_of_link {u v : Fin r} {huv : u < v} {g : G} {b : Bool} :
    (dowlingGain r G (DowlingEdge.link u v huv g, b)).2 = 1 := by
  cases b <;> simp [DowlingEdge.gain]

/-- Any dart subset `S` containing a loop dart `(DowlingEdge.loop u, b)` is unbalanced under
`dowlingGain r G`. -/
theorem not_isBalancedOn_dowlingGain_of_loop {S : Set (dowlingSerreGraph r G).E} {u : Fin r}
    {b : Bool} (hmem : ((DowlingEdge.loop u, b) : (dowlingSerreGraph r G).E) ∈ S) :
    ¬ (dowlingSerreGraph r G).IsBalancedOn (dowlingGain r G) S := by
  intro hbal
  let Γ := dowlingSerreGraph r G
  let u' : Γ.V := u
  let d : Γ.E := (DowlingEdge.loop u, b)
  have hsrc : Γ.src d = u' := by cases b <;> rfl
  have htgt : Γ.tgt d = u' := by cases b <;> rfl
  let a : @Quiver.Hom Γ.V Γ.toQuiver u' u' := ⟨d, hsrc, htgt⟩
  have h1 := hbal u' a.toPath fun e he ↦ by
    rw [SerreGraph.Path.darts_toPath, List.mem_singleton] at he
    exact he ▸ hmem
  rw [SerreGraph.pathGain_toPath] at h1
  exact dowlingGain_of_loop_ne_one h1

end DowlingGainHelpers

section DowlingStructure

/-- The rank of `dowlingGeometry r G` equals `r`. -/
@[simp]
theorem dowlingGeometry_rank (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).rank = r := by
  let Γ := dowlingSerreGraph r G
  have hEmpty : IsEmpty {C : (Γ.toGraph.restrict Set.univ).ConnectedComponent //
      Γ.IsBalancedComponent (dowlingGain r G) Set.univ C} := by
    refine ⟨fun ⟨C, hbal⟩ ↦ ?_⟩
    obtain ⟨u, huC⟩ := C.property.nonempty
    let u' : Fin r := u
    have hmem : ((DowlingEdge.loop u', true) : Γ.E) ∈
        {e ∈ Γ.edgePreimageDarts Set.univ | Γ.src e ∈ V(C.val)} := by
      refine ⟨mem_univ _, ?_⟩
      rw [dowlingSerreGraph_src_true, DowlingEdge.src_loop]
      exact huC
    exact not_isBalancedOn_dowlingGain_of_loop hmem hbal
  have hcnt : Γ.balancedComponentCount (dowlingGain r G) Set.univ = 0 := by
    rw [SerreGraph.balancedComponentCount_def, Nat.card_of_isEmpty]
  rw [dowlingGeometry_def, SerreGraph.frameMatroid_rank_eq, SerreGraph.frameRank_def, hcnt,
    Nat.sub_zero]
  change Nat.card (Fin r) = r
  exact Nat.card_fin r

/-- Every Dowling geometry `dowlingGeometry r G` is loopless. -/
theorem dowlingGeometry_loopless (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).Loopless := by
  rw [dowlingGeometry_def, SerreGraph.frameMatroid_loopless_iff]
  rintro ⟨e, b⟩ hsrc_tgt
  cases e with
  | loop u => exact dowlingGain_of_loop_ne_one
  | link u v huv g =>
    cases b <;> simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_src_false,
      dowlingSerreGraph_tgt_true, dowlingSerreGraph_tgt_false, DowlingEdge.src_link,
      DowlingEdge.tgt_link] at hsrc_tgt
    · exact absurd hsrc_tgt huv.ne.symm
    · exact absurd hsrc_tgt huv.ne

/-- Every Dowling geometry `dowlingGeometry r G` is simple. -/
theorem dowlingGeometry_simple (r : ℕ) (G : Type u) [Group G] [Finite G] :
    (dowlingGeometry r G).Simple := by
  rw [dowlingGeometry_def, SerreGraph.frameMatroid_simple_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, b⟩ hsrc_tgt
    cases e with
    | loop u => exact dowlingGain_of_loop_ne_one
    | link u v huv g =>
      cases b <;> simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_src_false,
        dowlingSerreGraph_tgt_true, dowlingSerreGraph_tgt_false, DowlingEdge.src_link,
        DowlingEdge.tgt_link] at hsrc_tgt
      · exact absurd hsrc_tgt huv.ne.symm
      · exact absurd hsrc_tgt huv.ne
  · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h1 h2 hsrc
    cases e₁ with
    | link u₁ v₁ huv₁ g₁ =>
      cases b₁ <;> simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_src_false,
        dowlingSerreGraph_tgt_true, dowlingSerreGraph_tgt_false, DowlingEdge.src_link,
        DowlingEdge.tgt_link] at h1
      · exact absurd h1 huv₁.ne.symm
      · exact absurd h1 huv₁.ne
    | loop u₁ =>
      cases e₂ with
      | link u₂ v₂ huv₂ g₂ =>
        cases b₂ <;> simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_src_false,
          dowlingSerreGraph_tgt_true, dowlingSerreGraph_tgt_false, DowlingEdge.src_link,
          DowlingEdge.tgt_link] at h2
        · exact absurd h2 huv₂.ne.symm
        · exact absurd h2 huv₂.ne
      | loop u₂ =>
        have hs₁ : (dowlingSerreGraph r G).src (DowlingEdge.loop u₁, b₁) = u₁ := by
          cases b₁ <;> rfl
        have hs₂ : (dowlingSerreGraph r G).src (DowlingEdge.loop u₂, b₂) = u₂ := by
          cases b₂ <;> rfl
        rw [hs₁, hs₂] at hsrc
        subst hsrc
        simp only [dowlingSerreGraph_edge_loop]
  · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ hsrc htgt hgain
    cases e₁ with
    | loop u₁ =>
      cases e₂ with
      | loop u₂ =>
        have hs₁ : (dowlingSerreGraph r G).src (DowlingEdge.loop u₁, b₁) = u₁ := by
          cases b₁ <;> rfl
        have hs₂ : (dowlingSerreGraph r G).src (DowlingEdge.loop u₂, b₂) = u₂ := by
          cases b₂ <;> rfl
        rw [hs₁, hs₂] at hsrc
        subst hsrc
        simp only [dowlingSerreGraph_edge_loop]
      | link u₂ v₂ huv₂ g₂ =>
        exfalso
        have h2 := congrArg Prod.snd hgain
        rw [dowlingGain_snd_of_loop, dowlingGain_snd_of_link] at h2
        exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
    | link u₁ v₁ huv₁ g₁ =>
      cases e₂ with
      | loop u₂ =>
        exfalso
        have h2 := congrArg Prod.snd hgain
        rw [dowlingGain_snd_of_link, dowlingGain_snd_of_loop] at h2
        exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
      | link u₂ v₂ huv₂ g₂ =>
        cases b₁ <;> cases b₂ <;>
          simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_src_false,
            dowlingSerreGraph_tgt_true, dowlingSerreGraph_tgt_false, DowlingEdge.src_link,
            DowlingEdge.tgt_link] at hsrc htgt
        · subst hsrc htgt
          have h1 : g₁⁻¹ = g₂⁻¹ := congrArg Prod.fst hgain
          rw [inv_inj] at h1
          subst h1
          simp only [dowlingSerreGraph_edge_link]
        · exact absurd (hsrc ▸ htgt ▸ huv₁ : v₂ < u₂) huv₂.not_gt
        · exact absurd (hsrc ▸ htgt ▸ huv₁ : u₂ > v₂) huv₂.not_gt
        · subst hsrc htgt
          have h1 := congrArg Prod.fst hgain
          simp only [dowlingGain_true, DowlingEdge.gain_link] at h1
          subst h1
          simp only [dowlingSerreGraph_edge_link]

section FixedGroup

variable {r : ℕ} {G : Type u} [Group G] [Finite G]

/-- Any set of distinct-vertex unbalanced loops `dowlingLoop r G '' U` is independent in
`dowlingGeometry r G`. -/
theorem dowlingGeometry_indep_loops (U : Set (Fin r)) :
    (dowlingGeometry r G).Indep (dowlingLoop r G '' U) := by
  classical
  let Γ := dowlingSerreGraph r G
  rw [dowlingGeometry_def, SerreGraph.frameMatroid_indep_iff, SerreGraph.isFrameIndep_iff,
    and_iff_right (toFinite _)]
  intro F' hF' ⟨q₀, hq₀⟩
  let f : F' → Γ.toGraph.edgeVertexSpan F' := fun ⟨q, hq⟩ ↦
    let u := Classical.choose (hF' hq)
    let d : Γ.E := (DowlingEdge.loop u, true)
    ⟨u, Γ.toGraph_edgeVertexSpan_eq F' ▸
      ⟨d, by
        rw [SerreGraph.mem_edgePreimageDarts_iff]
        change dowlingLoop r G u ∈ F'
        exact (Classical.choose_spec (hF' hq)).2 ▸ hq, Or.inl rfl⟩⟩
  have hf_inj : Function.Injective f := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h ↦ Subtype.ext <| by
    dsimp only
    have hu : Classical.choose (hF' hq₁) = Classical.choose (hF' hq₂) := congrArg Subtype.val h
    have h1 := (Classical.choose_spec (hF' hq₁)).2
    have h2 := (Classical.choose_spec (hF' hq₂)).2
    rw [← h1, ← h2, hu]
  have hle : F'.ncard ≤ (Γ.toGraph.edgeVertexSpan F').ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hf_inj
  refine ⟨hle, fun hbal ↦ ?_⟩
  obtain ⟨u₀, _, hu₀⟩ := hF' hq₀
  let d₀ : Γ.E := (DowlingEdge.loop u₀, true)
  have hd₀ : d₀ ∈ Γ.edgePreimageDarts F' := by
    rw [SerreGraph.mem_edgePreimageDarts_iff]
    change dowlingLoop r G u₀ ∈ F'
    exact hu₀ ▸ hq₀
  exact (not_isBalancedOn_dowlingGain_of_loop hd₀ hbal).elim

/-- **Triangle Circuit Characterization**: for `u < v < w` and group labels `g, h, k : G`, the
triple `{dowlingLink r G u v huv g, dowlingLink r G v w hvw h, dowlingLink r G u w _ k}` is a
circuit of `dowlingGeometry r G` if and only if `g * h = k`. -/
theorem dowlingGeometry_isCircuit_triangle_iff {u v w : Fin r} (huv : u < v) (hvw : v < w)
    (g h k : G) :
    (dowlingGeometry r G).IsCircuit
        {dowlingLink r G u v huv g, dowlingLink r G v w hvw h,
          dowlingLink r G u w (huv.trans hvw) k} ↔
      g * h = k := by
  let Γ := dowlingSerreGraph r G
  let u' : Γ.V := u
  let v' : Γ.V := v
  let w' : Γ.V := w
  let e₁ := dowlingLink r G u v huv g
  let e₂ := dowlingLink r G v w hvw h
  let e₃ := dowlingLink r G u w (huv.trans hvw) k
  have h12 : Γ.toGraph.IsLink e₁ u' v' :=
    Γ.toGraph_isLink_edge_src_tgt (DowlingEdge.link u v huv g, true)
  have h23 : Γ.toGraph.IsLink e₂ v' w' :=
    Γ.toGraph_isLink_edge_src_tgt (DowlingEdge.link v w hvw h, true)
  have h31 : Γ.toGraph.IsLink e₃ w' u' :=
    (Γ.toGraph_isLink_edge_src_tgt (DowlingEdge.link u w (huv.trans hvw) k, true)).symm
  let p : Γ.toGraph.Walk u' u' := .cons e₁ h12 (.cons e₂ h23 (.cons e₃ h31 .nil))
  have hp_edges : p.edges = [e₁, e₂, e₃] := by simp [p]
  have hne12 : e₁ ≠ e₂ := fun heq ↦ huv.ne ((dowlingLink_inj.mp heq).1)
  have hne13 : e₁ ≠ e₃ := fun heq ↦ hvw.ne ((dowlingLink_inj.mp heq).2.1)
  have hne23 : e₂ ≠ e₃ := fun heq ↦ huv.ne ((dowlingLink_inj.mp heq).1.symm)
  have hp : p.IsCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨by simp [p], ?_, ?_⟩
    · simp [hp_edges, hne12, hne13, hne23]
    · simp only [p, Graph.Walk.support_cons, Graph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true]
      exact ⟨⟨hvw.ne, huv.ne.symm⟩, ⟨(huv.trans hvw).ne.symm, not_false⟩⟩
  have hset : {e : Γ.Edge | e ∈ p.edges} = {e₁, e₂, e₃} := by
    ext x; simp [hp_edges]
  rw [dowlingGeometry_def, ← hset,
    Γ.frameMatroid_isCircuit_isCycle_iff (dowlingGain r G) (isGainAssignment_dowlingGain r G) hp,
    hset, (isGainAssignment_dowlingGain r G).isBalancedOn_iff_exists_potential
      (fun _ hd ↦ Γ.rev_mem_edgePreimageDarts hd)]
  constructor
  · rintro ⟨η, hη⟩
    have hm1 := hη (DowlingEdge.link u v huv g, true) (Or.inl rfl)
    have hm2 := hη (DowlingEdge.link v w hvw h, true) (Or.inr (Or.inl rfl))
    have hm3 := hη (DowlingEdge.link u w (huv.trans hvw) k, true) (Or.inr (Or.inr rfl))
    simp only [dowlingGain_true, DowlingEdge.gain_link, dowlingSerreGraph_src_true,
      dowlingSerreGraph_tgt_true, DowlingEdge.src_link, DowlingEdge.tgt_link] at hm1 hm2 hm3
    have hmul : (g * h, (1 : Multiplicative (ZMod 2))) = (k, 1) := by
      calc (g * h, (1 : Multiplicative (ZMod 2)))
        _ = (g, 1) * (h, 1) := by simp
        _ = (η u * (η v)⁻¹) * (η v * (η w)⁻¹) := by rw [← hm1, ← hm2]
        _ = η u * (η w)⁻¹ := by group
        _ = (k, 1) := hm3.symm
    exact congrArg Prod.fst hmul
  · intro heq
    classical
    let η : Fin r → G × Multiplicative (ZMod 2) := fun x ↦
      if x = u then 1 else if x = v then (g⁻¹, 1) else if x = w then (k⁻¹, 1) else 1
    refine ⟨η, fun d hd ↦ ?_⟩
    have h12' : u ≠ v := huv.ne
    have h13' : u ≠ w := (huv.trans hvw).ne
    have h23' : v ≠ w := hvw.ne
    have hlink_eval : ∀ (a b : Fin r) (hab : a < b) (x : G) (q : Bool),
        dowlingGain r G (DowlingEdge.link a b hab x, q) =
          η (Γ.src (DowlingEdge.link a b hab x, q)) *
            (η (Γ.tgt (DowlingEdge.link a b hab x, q)))⁻¹ →
        dowlingGain r G (DowlingEdge.link a b hab x, !q) =
          η (Γ.src (DowlingEdge.link a b hab x, !q)) *
            (η (Γ.tgt (DowlingEdge.link a b hab x, !q)))⁻¹ := by
      intro a b hab x q hq
      let d₀ : Γ.E := (DowlingEdge.link a b hab x, q)
      have hr : Γ.rev d₀ = (DowlingEdge.link a b hab x, !q) := rfl
      rw [← hr, isGainAssignment_dowlingGain r G, Γ.src_rev, Γ.tgt_rev]
      dsimp only [d₀]
      rw [hq]
      group
    have he₁ : dowlingGain r G (DowlingEdge.link u v huv g, true) = η u * (η v)⁻¹ := by
      simp [η, h12'.symm]
    have he₂ : dowlingGain r G (DowlingEdge.link v w hvw h, true) = η v * (η w)⁻¹ := by
      simp [η, h12'.symm, h13'.symm, h23'.symm, ← heq]
    have he₃ : dowlingGain r G (DowlingEdge.link u w (huv.trans hvw) k, true) = η u * (η w)⁻¹ := by
      simp [η, h13'.symm, h23'.symm]
    rcases hd with hhd | hhd | hhd
    · rcases (Γ.edge_eq_iff d _).mp hhd with rfl | hrev
      · exact he₁
      · rw [hrev]
        exact hlink_eval u v huv g true he₁
    · rcases (Γ.edge_eq_iff d _).mp hhd with rfl | hrev
      · exact he₂
      · rw [hrev]
        exact hlink_eval v w hvw h true he₂
    · rcases (Γ.edge_eq_iff d _).mp hhd with rfl | hrev
      · exact he₃
      · rw [hrev]
        exact hlink_eval u w (huv.trans hvw) k true he₃

/-- **Handcuff Circuit Theorem**: for any `u < v` and `g : G`, `{dowlingLoop r G u,
dowlingLoop r G v, dowlingLink r G u v huv g}` is a `3`-circuit of `dowlingGeometry r G`. -/
theorem dowlingGeometry_isCircuit_handcuff {u v : Fin r} (huv : u < v) (g : G) :
    (dowlingGeometry r G).IsCircuit
      {dowlingLoop r G u, dowlingLoop r G v, dowlingLink r G u v huv g} := by
  let lu := dowlingLoop r G u
  let lv := dowlingLoop r G v
  let e := dowlingLink r G u v huv g
  let S : Set (dowlingSerreGraph r G).Edge := {lu, lv, e}
  change (dowlingGeometry r G).IsCircuit S
  have hsimp := dowlingGeometry_simple r G
  have hluv : lu ≠ lv := fun h ↦ huv.ne (dowlingLoop_inj.mp h)
  have hlue : lu ≠ e := dowlingLoop_ne_dowlingLink u u v huv g
  have hlve : lv ≠ e := dowlingLoop_ne_dowlingLink v u v huv g
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep, Matroid.dep_iff,
    dowlingGeometry_ground, and_iff_left (subset_univ S)]
  refine ⟨fun hind ↦ ?_, fun q hq ↦ ?_⟩
  · have hle := ((dowlingGeometry_def r G ▸ (dowlingSerreGraph r G).frameMatroid_indep_iff
      (dowlingGain r G) (isGainAssignment_dowlingGain r G)).mp hind).ncard_le
      Subset.rfl ⟨lu, mem_insert _ _⟩
    let u' : (dowlingSerreGraph r G).V := u
    let v' : (dowlingSerreGraph r G).V := v
    have hspan_sub : (dowlingSerreGraph r G).toGraph.edgeVertexSpan S ⊆ {u', v'} := by
      intro x hx
      rw [(dowlingSerreGraph r G).toGraph_edgeVertexSpan_eq] at hx
      obtain ⟨d, hdS, hst⟩ := hx
      rw [SerreGraph.mem_edgePreimageDarts_iff] at hdS
      rcases hdS with h1 | h2 | h3
      · rcases ((dowlingSerreGraph r G).edge_eq_iff d _).mp h1 with rfl | rfl
        · simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_tgt_true, DowlingEdge.src_loop,
            DowlingEdge.tgt_loop, or_self] at hst
          exact hst ▸ mem_insert _ _
        · simp only [dowlingSerreGraph_rev, Bool.not_true, dowlingSerreGraph_src_false,
            dowlingSerreGraph_tgt_false, DowlingEdge.src_loop, DowlingEdge.tgt_loop, or_self] at hst
          exact hst ▸ mem_insert _ _
      · rcases ((dowlingSerreGraph r G).edge_eq_iff d _).mp h2 with rfl | rfl
        · simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_tgt_true, DowlingEdge.src_loop,
            DowlingEdge.tgt_loop, or_self] at hst
          exact hst ▸ mem_insert_of_mem _ (mem_singleton _)
        · simp only [dowlingSerreGraph_rev, Bool.not_true, dowlingSerreGraph_src_false,
            dowlingSerreGraph_tgt_false, DowlingEdge.src_loop, DowlingEdge.tgt_loop, or_self] at hst
          exact hst ▸ mem_insert_of_mem _ (mem_singleton _)
      · rcases ((dowlingSerreGraph r G).edge_eq_iff d _).mp h3 with rfl | rfl
        · simp only [dowlingSerreGraph_src_true, dowlingSerreGraph_tgt_true, DowlingEdge.src_link,
            DowlingEdge.tgt_link] at hst
          rcases hst with rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ (mem_singleton _)
        · simp only [dowlingSerreGraph_rev, Bool.not_true, dowlingSerreGraph_src_false,
            dowlingSerreGraph_tgt_false, DowlingEdge.src_link, DowlingEdge.tgt_link] at hst
          rcases hst with rfl | rfl
          · exact mem_insert_of_mem _ (mem_singleton _)
          · exact mem_insert _ _
    have hcardS : S.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hluv, hlue]), Set.ncard_pair hlve]
    have hcard_uv : ((dowlingSerreGraph r G).toGraph.edgeVertexSpan S).ncard ≤ 2 :=
      (Set.ncard_le_ncard hspan_sub (toFinite _)).trans (Set.ncard_pair huv.ne).le
    omega
  · have hpair_le : ∀ a b : (dowlingSerreGraph r G).Edge, ({a, b} : Set _).encard ≤ 2 :=
      fun a b ↦ (Set.encard_insert_le {b} a).trans (by rw [Set.encard_singleton]; norm_num)
    have hcard : (S \ {q}).encard ≤ 2 := by
      rcases hq with rfl | rfl | rfl
      · exact (Set.encard_mono fun x hx ↦ by
          rcases hx.1 with rfl | h
          · exact absurd rfl hx.2
          · exact h).trans (hpair_le lv e)
      · exact (Set.encard_mono fun x hx ↦ by
          rcases hx.1 with rfl | rfl | rfl
          · exact mem_insert _ _
          · exact absurd rfl hx.2
          · exact mem_insert_of_mem _ (mem_singleton _)).trans (hpair_le lu e)
      · exact (Set.encard_mono fun x hx ↦ by
          rcases hx.1 with rfl | rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ (mem_singleton _)
          · exact absurd rfl hx.2).trans (hpair_le lu lv)
    exact @Matroid.indep_of_encard_le_two _ _ hsimp (S \ {q}) (subset_univ _) hcard

end FixedGroup

/-- At rank `r = 1`, `dowlingGeometry 1 G` coincides with the free matroid `freeOn Set.univ`. -/
theorem dowlingGeometry_rank_one_eq_freeOn (G : Type u) [Group G] [Finite G] :
    dowlingGeometry 1 G = freeOn Set.univ := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [freeOn_indep_iff]
  refine iff_of_true ?_ (subset_univ I)
  have hsub : I ⊆ dowlingLoop 1 G '' Set.univ := fun q _ ↦ by
    induction q using dowlingEdge_ind with
    | hloop u => exact ⟨u, mem_univ _, rfl⟩
    | hlink u v huv _ => exact absurd huv (by omega)
  exact (dowlingGeometry_indep_loops Set.univ).subset hsub

/-- At rank `r = 2`, `dowlingGeometry 2 G` coincides with the rank-`2` uniform matroid
`unifOn Set.univ 2`. -/
theorem dowlingGeometry_rank_two_eq_unifOn (G : Type u) [Group G] [Finite G] :
    dowlingGeometry 2 G = unifOn Set.univ 2 := by
  have hsimp := dowlingGeometry_simple 2 G
  refine ext_indep rfl fun I _ ↦ ?_
  rw [unifOn_indep_iff, and_iff_right (subset_univ I)]
  refine ⟨fun hI ↦ ?_, fun hle ↦ @Matroid.indep_of_encard_le_two _ _ hsimp I (subset_univ I) hle⟩
  have hle2 : I.ncard ≤ 2 := by
    rw [← hI.rk_eq_ncard]
    exact ((dowlingGeometry 2 G).rk_le_rank I).trans_eq (dowlingGeometry_rank 2 G)
  rw [← (Set.toFinite I).cast_ncard_eq]
  exact Nat.cast_le.mpr hle2

end DowlingStructure

end Matroid
