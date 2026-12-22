module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.PolygonalComplex.Examples

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cellular Decompositions of Surfaces and the Hemi-Octahedron

This module develops vertex degrees and dart-edge double counting on finite Serre graphs,
$m$-gon face counts and corner-side decompositions on finite polygonal complexes, closed-surface
handshake and Melchior/Levi-weighted Euler--Cauchy identities on polygonal surface models,
projective arrangement cellulations of the real projective plane, and the concrete hemi-octahedral
cellulation of $\mathbb{RP}^2$ together with negative separation witnesses on standard surface
models.

## Main declarations

- `TauCeti.SerreGraph.vertexDegree`, `TauCeti.SerreGraph.instFiniteGeomEdge`,
  `TauCeti.SerreGraph.card_dart_eq_two_mul_card_geomEdge`,
  `TauCeti.SerreGraph.finsum_vertexDegree_eq_card_dart`,
  `TauCeti.SerreGraph.finsum_vertexDegree_eq_two_mul_card_geomEdge`: vertex degrees and dart/edge
  handshake identities on Serre graphs.
- `TauCeti.PolygonalComplex.faceCountOfSides`,
  `TauCeti.PolygonalComplex.card_corner_eq_finsum_sides`,
  `TauCeti.PolygonalComplex.card_face_eq_sum_faceCountOfSides`,
  `TauCeti.PolygonalComplex.finsum_sides_eq_sum_mul_faceCountOfSides`: $m$-gon counts and
  level-set decompositions of face and corner counts.
- `TauCeti.SurfaceModel.card_corner_eq_two_mul_card_geomEdge`,
  `TauCeti.SurfaceModel.card_corner_eq_card_dart`,
  `TauCeti.SurfaceModel.finsum_sides_eq_two_mul_card_geomEdge`,
  `TauCeti.SurfaceModel.finsum_vertexDegree_eq_two_mul_card_geomEdge`,
  `TauCeti.SurfaceModel.finsum_six_sub_vertexDegree_add_finsum_six_sub_two_mul_sides`,
  `TauCeti.SurfaceModel.finsum_four_sub_vertexDegree_add_finsum_four_sub_sides`: closed-surface
  handshake identities and Melchior/Levi-weighted Euler identities.
- `TauCeti.SurfaceModel.IsProjectiveArrangementCellulation`,
  `TauCeti.SurfaceModel.lineMultiplicity`,
  `TauCeti.SurfaceModel.vertexCountOfMultiplicity`,
  `TauCeti.SurfaceModel.card_geomEdge_eq_finsum_lineMultiplicity`,
  `TauCeti.SurfaceModel.card_face_eq_one_add_finsum_lineMultiplicity_sub_one`,
  `TauCeti.SurfaceModel.card_geomEdge_add_three_le_three_mul_card_vertex`,
  `TauCeti.SurfaceModel.card_geomEdge_add_three_eq_three_mul_card_vertex_iff`: projective
  arrangement cellulations, line multiplicities, cellular face counts, and simplicial triangulation
  rigidity.
- `TauCeti.SurfaceModel.hemiOctahedron`,
  `TauCeti.SurfaceModel.isProjectiveArrangementCellulation_hemiOctahedron`,
  `TauCeti.SurfaceModel.not_isProjectiveArrangementCellulation_projectivePlane`,
  `TauCeti.SurfaceModel.not_isProjectiveArrangementCellulation_sphere`,
  `TauCeti.SurfaceModel.not_isProjectiveArrangementCellulation_torus`,
  `TauCeti.SurfaceModel.not_isProjectiveArrangementCellulation_disc`: the hemi-octahedral
  cellulation of $\mathbb{RP}^2$ and separation of axioms across the minimal surface models.
-/

public section

universe u v w

private lemma card_eq_finsum_card_fiber {α : Type*} {β : Type*} [Finite α] [Finite β]
    (f : α → β) : Nat.card α = ∑ᶠ b : β, Nat.card {a : α // f a = b} := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [finsum_eq_sum_of_fintype, Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

private lemma finsum_const_nat {α : Type*} [Finite α] (c : ℕ) :
    (∑ᶠ _ : α, c) = c * Nat.card α := by
  classical
  cases nonempty_fintype α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, mul_comm]

private lemma card_eq_sum_ncard_fiber_range {α : Type*} [Finite α] (g : α → ℕ) {N : ℕ}
    (hN : ∀ a : α, g a ≤ N) :
    Nat.card α = ∑ m ∈ Finset.range (N + 1), {a : α | g a = m}.ncard := by
  classical
  cases nonempty_fintype α
  have hmaps : ∀ a ∈ (Finset.univ : Finset α), g a ∈ Finset.range (N + 1) :=
    fun a _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hN a))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

private lemma finsum_eq_sum_mul_ncard_fiber_range {α : Type*} [Finite α] (g : α → ℕ) {N : ℕ}
    (hN : ∀ a : α, g a ≤ N) :
    (∑ᶠ a : α, g a) = ∑ m ∈ Finset.range (N + 1), m * {a : α | g a = m}.ncard := by
  classical
  cases nonempty_fintype α
  have hmaps : ∀ a ∈ (Finset.univ : Finset α), g a ∈ Finset.range (N + 1) :=
    fun a _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hN a))
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let s : Finset α := Finset.univ.filter fun a ↦ g a = m
  have hconst : ∑ a ∈ s, g a = ∑ _ ∈ s, m :=
    Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset]
  congr 2
  ext a
  simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

private lemma finsum_int_linear {α : Type*} [Finite α] (a b : ℤ) (g : α → ℕ) :
    (∑ᶠ x : α, (a - b * (g x : ℤ))) =
      a * (Nat.card α : ℤ) - b * ((∑ᶠ x : α, g x : ℕ) : ℤ) := by
  classical
  cases nonempty_fintype α
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm,
    ← Finset.mul_sum, Nat.cast_sum]

namespace TauCeti.SerreGraph

section VertexDegree

variable (Γ : SerreGraph.{u, v})

/-- The degree of a vertex `v` in a Serre graph `Γ`, defined as `Nat.card` of the subtype of darts
whose source is `v` (taking value `0` when infinitely many darts start at `v`). -/
noncomputable def vertexDegree (v : Γ.V) : ℕ :=
  Nat.card {e : Γ.E // Γ.src e = v}

/-- Definitional equality for `TauCeti.SerreGraph.vertexDegree`. -/
theorem vertexDegree_def (v : Γ.V) :
    Γ.vertexDegree v = Nat.card {e : Γ.E // Γ.src e = v} :=
  (rfl)

/-- Every vertex of the edgeless point graph has degree `0`. -/
@[simp, grind =]
theorem vertexDegree_point (v : (noEdge.{u, v} PUnit).V) :
    (noEdge.{u, v} PUnit).vertexDegree v = 0 := by
  rw [vertexDegree_def]
  exact @Nat.card_of_isEmpty _ ⟨fun e ↦ e.val.elim⟩

/-- Both vertices of the one-edge segment graph have degree `1`. -/
@[simp, grind =]
theorem vertexDegree_segment (b : segment.V) : segment.vertexDegree b = 1 := by
  rw [vertexDegree_def]
  let eqv : {e : segment.E // segment.src e = b} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, he⟩ ↦ Subtype.ext he.symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_unique]

/-- The unique vertex of the rose graph on `α` has degree `2 * Nat.card α`. -/
@[simp, grind =]
theorem vertexDegree_rose (α : Type w) (v : (rose α).V) :
    (rose α).vertexDegree v = 2 * Nat.card α := by
  rw [vertexDegree_def]
  let eqv : {e : (rose α).E // (rose α).src e = v} ≃ Bool × α :=
    { toFun := fun e ↦ (e.val.2, e.val.1)
      invFun := fun p ↦ ⟨(p.2, p.1), Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- A Serre graph with finitely many darts has finitely many geometric edges. -/
instance instFiniteGeomEdge [Finite Γ.E] : Finite Γ.GeomEdge :=
  Finite.of_surjective Γ.toGeomEdge Γ.toGeomEdge_surjective

/-- In a Serre graph with finitely many darts, the number of darts is twice the number of geometric
edges, since fixed-point-free dart reversal pairs every dart with a distinct reverse dart. -/
theorem card_dart_eq_two_mul_card_geomEdge [Finite Γ.E] :
    Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge := by
  classical
  rw [card_eq_finsum_card_fiber Γ.toGeomEdge, ← finsum_const_nat 2]
  refine finsum_congr fun g ↦ ?_
  obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective g
  let eqv : {d : Γ.E // Γ.toGeomEdge d = Γ.toGeomEdge e} ≃ Bool :=
    { toFun := fun d ↦ decide (d.val = e)
      invFun := fun b ↦ cond b ⟨e, rfl⟩ ⟨Γ.rev e, Γ.toGeomEdge_rev e⟩
      left_inv := by
        rintro ⟨d, hd⟩
        rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with rfl | rfl
        · simp
        · have hne : Γ.rev e ≠ e := Γ.rev_ne e
          simp [hne]
      right_inv := by
        rintro (_ | _)
        · have hne : Γ.rev e ≠ e := Γ.rev_ne e
          simp [hne]
        · simp }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Partitioning the darts of a finite Serre graph by their source vertex shows that the sum of
vertex degrees equals the number of darts. -/
theorem finsum_vertexDegree_eq_card_dart [Finite Γ.V] [Finite Γ.E] :
    (∑ᶠ v : Γ.V, Γ.vertexDegree v) = Nat.card Γ.E := by
  simp_rw [vertexDegree_def]
  exact (card_eq_finsum_card_fiber Γ.src).symm

/-- Handshake identity on a finite Serre graph: the sum of vertex degrees equals twice the number
of geometric edges. -/
theorem finsum_vertexDegree_eq_two_mul_card_geomEdge [Finite Γ.V] [Finite Γ.E] :
    (∑ᶠ v : Γ.V, Γ.vertexDegree v) = 2 * Nat.card Γ.GeomEdge := by
  rw [Γ.finsum_vertexDegree_eq_card_dart, Γ.card_dart_eq_two_mul_card_geomEdge]

end VertexDegree

end TauCeti.SerreGraph

namespace TauCeti.PolygonalComplex

section FaceCounts

variable (C : PolygonalComplex.{u, v, w})

/-- The number of $m$-gonal faces of a polygonal complex `C`, defined via `Set.ncard` (taking
value `0` if infinitely many faces have `m` sides). -/
noncomputable def faceCountOfSides (m : ℕ) : ℕ :=
  {f : C.Face | C.sides f = m}.ncard

/-- Definitional equality for `TauCeti.PolygonalComplex.faceCountOfSides`. -/
theorem faceCountOfSides_def (m : ℕ) :
    C.faceCountOfSides m = {f : C.Face | C.sides f = m}.ncard :=
  (rfl)

/-- No face of a polygonal complex has `0` sides. -/
@[simp, grind =]
theorem faceCountOfSides_zero : C.faceCountOfSides 0 = 0 := by
  rw [faceCountOfSides_def]
  have hempty : {f : C.Face | C.sides f = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun f hf ↦ (C.sides_pos f).ne' hf
  rw [hempty, Set.ncard_empty]

/-- In a polygonal complex with finitely many faces, the total number of corners equals the sum of
the side counts across all faces. -/
theorem card_corner_eq_finsum_sides [Finite C.Face] :
    Nat.card C.Corner = ∑ᶠ f : C.Face, C.sides f := by
  classical
  cases nonempty_fintype C.Face
  let eqv : C.Corner ≃ Σ f : C.Face, Fin (C.sides f) := Equiv.refl _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma, finsum_eq_sum_of_fintype]
  simp only [Fintype.card_fin]

variable {C} in
/-- Level-set decomposition of the face count of a finite polygonal complex whose face side counts
are bounded above by `N`. -/
theorem card_face_eq_sum_faceCountOfSides [Finite C.Face] {N : ℕ}
    (hN : ∀ f : C.Face, C.sides f ≤ N) :
    Nat.card C.Face = ∑ m ∈ Finset.range (N + 1), C.faceCountOfSides m := by
  simp_rw [faceCountOfSides_def]
  exact card_eq_sum_ncard_fiber_range C.sides hN

variable {C} in
/-- Level-set decomposition of the total side sum of a finite polygonal complex whose face side
counts are bounded above by `N`. -/
theorem finsum_sides_eq_sum_mul_faceCountOfSides [Finite C.Face] {N : ℕ}
    (hN : ∀ f : C.Face, C.sides f ≤ N) :
    (∑ᶠ f : C.Face, C.sides f) = ∑ m ∈ Finset.range (N + 1), m * C.faceCountOfSides m := by
  simp_rw [faceCountOfSides_def]
  exact finsum_eq_sum_mul_ncard_fiber_range C.sides hN

end FaceCounts

end TauCeti.PolygonalComplex

namespace TauCeti.SurfaceModel

section ClosedSurfaceIdentities

/-- On a closed polygonal surface model (`S.boundaryDarts = ∅`), every geometric edge lies on
exactly two face sides, so the number of corners is twice the number of geometric edges. -/
theorem card_corner_eq_two_mul_card_geomEdge {S : SurfaceModel.{u, v, w}}
    (hbdry : S.boundaryDarts = ∅) :
    Nat.card S.Corner = 2 * Nat.card S.graph.GeomEdge := by
  classical
  rw [card_eq_finsum_card_fiber (fun c : S.Corner ↦ S.graph.toGeomEdge (S.outgoing c)),
    ← finsum_const_nat 2]
  refine finsum_congr fun g ↦ ?_
  obtain ⟨e, rfl⟩ := S.graph.toGeomEdge_surjective g
  let eqv : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge e} ≃
      {c : S.Corner // S.outgoing c = S.graph.rev e} ⊕ {c : S.Corner // S.outgoing c = e} :=
    { toFun := fun c ↦
        if h : S.outgoing c.val = e then
          .inr ⟨c.val, h⟩
        else
          .inl ⟨c.val, (S.graph.toGeomEdge_eq_toGeomEdge_iff.mp c.property.symm).resolve_left h⟩
      invFun := fun s ↦ match s with
        | .inl c => ⟨c.val, by rw [c.property, S.graph.toGeomEdge_rev]⟩
        | .inr c => ⟨c.val, by rw [c.property]⟩
      left_inv := by
        rintro ⟨c, hc⟩
        by_cases h : S.outgoing c = e <;> simp [h]
      right_inv := by
        rintro (⟨c, hc⟩ | ⟨c, hc⟩)
        · have hne : S.outgoing c ≠ e := hc ▸ S.graph.rev_ne e
          simp [hne]
        · simp [hc] }
  have hnotMem : e ∉ S.boundaryDarts := by
    rw [hbdry]
    exact Set.notMem_empty e
  rw [Nat.card_congr eqv, Nat.card_sum, ← S.sideCount_def, ← S.sideCount_def,
    S.notMem_boundaryDarts_iff.mp hnotMem]

/-- On a closed polygonal surface model (`S.boundaryDarts = ∅`), the number of corners equals the
number of darts. -/
theorem card_corner_eq_card_dart {S : SurfaceModel.{u, v, w}}
    (hbdry : S.boundaryDarts = ∅) :
    Nat.card S.Corner = Nat.card S.graph.E := by
  rw [S.card_corner_eq_two_mul_card_geomEdge hbdry, S.graph.card_dart_eq_two_mul_card_geomEdge]

/-- Face-edge handshake identity on a closed polygonal surface model (`S.boundaryDarts = ∅`): the
sum of face side counts equals twice the number of geometric edges. -/
theorem finsum_sides_eq_two_mul_card_geomEdge {S : SurfaceModel.{u, v, w}}
    (hbdry : S.boundaryDarts = ∅) :
    (∑ᶠ f : S.Face, S.sides f) = 2 * Nat.card S.graph.GeomEdge := by
  rw [← S.card_corner_eq_finsum_sides, S.card_corner_eq_two_mul_card_geomEdge hbdry]

/-- Vertex-edge handshake identity on a polygonal surface model: the sum of vertex degrees equals
twice the number of geometric edges. -/
theorem finsum_vertexDegree_eq_two_mul_card_geomEdge (S : SurfaceModel.{u, v, w}) :
    (∑ᶠ v : S.graph.V, S.graph.vertexDegree v) = 2 * Nat.card S.graph.GeomEdge :=
  S.graph.finsum_vertexDegree_eq_two_mul_card_geomEdge

/-- Melchior-weighted Euler--Cauchy identity on a closed polygonal surface model
(`S.boundaryDarts = ∅`):
$\sum_{v \in V} (6 - \deg(v)) + \sum_{f \in F} (6 - 2 s(f)) = 6 \chi(S)$. -/
theorem finsum_six_sub_vertexDegree_add_finsum_six_sub_two_mul_sides {S : SurfaceModel.{u, v, w}}
    (hbdry : S.boundaryDarts = ∅) :
    (∑ᶠ v : S.graph.V, (6 - (S.graph.vertexDegree v : ℤ))) +
      (∑ᶠ f : S.Face, (6 - 2 * (S.sides f : ℤ))) = 6 * S.eulerChar := by
  have hv : (∑ᶠ v : S.graph.V, (6 - (S.graph.vertexDegree v : ℤ))) =
      6 * (Nat.card S.graph.V : ℤ) - 1 * ((∑ᶠ v : S.graph.V, S.graph.vertexDegree v : ℕ) : ℤ) := by
    simpa only [one_mul] using finsum_int_linear 6 1 S.graph.vertexDegree
  have hf := finsum_int_linear 6 2 S.sides
  rw [hv, hf, S.finsum_vertexDegree_eq_two_mul_card_geomEdge,
    S.finsum_sides_eq_two_mul_card_geomEdge hbdry, S.eulerChar_def]
  push_cast
  ring

/-- Levi-weighted Euler--Cauchy identity on a closed polygonal surface model
(`S.boundaryDarts = ∅`):
$\sum_{v \in V} (4 - \deg(v)) + \sum_{f \in F} (4 - s(f)) = 4 \chi(S)$. -/
theorem finsum_four_sub_vertexDegree_add_finsum_four_sub_sides {S : SurfaceModel.{u, v, w}}
    (hbdry : S.boundaryDarts = ∅) :
    (∑ᶠ v : S.graph.V, (4 - (S.graph.vertexDegree v : ℤ))) +
      (∑ᶠ f : S.Face, (4 - (S.sides f : ℤ))) = 4 * S.eulerChar := by
  have hv : (∑ᶠ v : S.graph.V, (4 - (S.graph.vertexDegree v : ℤ))) =
      4 * (Nat.card S.graph.V : ℤ) - 1 * ((∑ᶠ v : S.graph.V, S.graph.vertexDegree v : ℕ) : ℤ) := by
    simpa only [one_mul] using finsum_int_linear 4 1 S.graph.vertexDegree
  have hf : (∑ᶠ f : S.Face, (4 - (S.sides f : ℤ))) =
      4 * (Nat.card S.Face : ℤ) - 1 * ((∑ᶠ f : S.Face, S.sides f : ℕ) : ℤ) := by
    simpa only [one_mul] using finsum_int_linear 4 1 S.sides
  rw [hv, hf, S.finsum_vertexDegree_eq_two_mul_card_geomEdge,
    S.finsum_sides_eq_two_mul_card_geomEdge hbdry, S.eulerChar_def]
  push_cast
  ring

end ClosedSurfaceIdentities

section ProjectiveArrangementCellulation

/-- A polygonal surface model `S` is a *projective arrangement cellulation* if it has empty
boundary, is non-orientable with Euler characteristic `1` (modeling $\mathbb{RP}^2$), every face
has at least `3` sides, and every vertex has even degree at least `4`. -/
def IsProjectiveArrangementCellulation (S : SurfaceModel.{u, v, w}) : Prop :=
  S.boundaryDarts = ∅ ∧ ¬ S.IsOrientable ∧ S.eulerChar = 1 ∧
    (∀ f : S.Face, 3 ≤ S.sides f) ∧
    ∀ v : S.graph.V, 4 ≤ S.graph.vertexDegree v ∧ Even (S.graph.vertexDegree v)

/-- Definitional equality for `TauCeti.SurfaceModel.IsProjectiveArrangementCellulation`. -/
theorem isProjectiveArrangementCellulation_def (S : SurfaceModel.{u, v, w}) :
    S.IsProjectiveArrangementCellulation =
      (S.boundaryDarts = ∅ ∧ ¬ S.IsOrientable ∧ S.eulerChar = 1 ∧
        (∀ f : S.Face, 3 ≤ S.sides f) ∧
        ∀ v : S.graph.V, 4 ≤ S.graph.vertexDegree v ∧ Even (S.graph.vertexDegree v)) :=
  (rfl)

/-- Logical characterization of `TauCeti.SurfaceModel.IsProjectiveArrangementCellulation`. -/
@[grind =]
theorem isProjectiveArrangementCellulation_iff {S : SurfaceModel.{u, v, w}} :
    S.IsProjectiveArrangementCellulation ↔
      S.boundaryDarts = ∅ ∧ ¬ S.IsOrientable ∧ S.eulerChar = 1 ∧
        (∀ f : S.Face, 3 ≤ S.sides f) ∧
        ∀ v : S.graph.V, 4 ≤ S.graph.vertexDegree v ∧ Even (S.graph.vertexDegree v) :=
  Iff.rfl

/-- A projective arrangement cellulation is a closed surface complex without boundary. -/
theorem IsProjectiveArrangementCellulation.boundaryDarts_eq_empty {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) : S.boundaryDarts = ∅ :=
  hS.1

/-- A projective arrangement cellulation is non-orientable. -/
theorem IsProjectiveArrangementCellulation.not_isOrientable {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) : ¬ S.IsOrientable :=
  hS.2.1

/-- A projective arrangement cellulation has Euler characteristic `1`. -/
theorem IsProjectiveArrangementCellulation.eulerChar_eq_one {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) : S.eulerChar = 1 :=
  hS.2.2.1

/-- Every face of a projective arrangement cellulation has at least `3` sides. -/
theorem IsProjectiveArrangementCellulation.three_le_sides {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) (f : S.Face) : 3 ≤ S.sides f :=
  hS.2.2.2.1 f

/-- Every vertex of a projective arrangement cellulation has degree at least `4`. -/
theorem IsProjectiveArrangementCellulation.four_le_vertexDegree {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) (v : S.graph.V) :
    4 ≤ S.graph.vertexDegree v :=
  (hS.2.2.2.2 v).1

/-- Every vertex of a projective arrangement cellulation has even degree. -/
theorem IsProjectiveArrangementCellulation.even_vertexDegree {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) (v : S.graph.V) :
    Even (S.graph.vertexDegree v) :=
  (hS.2.2.2.2 v).2

/-- The line multiplicity $r_S(v) = \lfloor \deg(v) / 2 \rfloor$ of a vertex `v` in a surface
model `S`. In a projective arrangement cellulation,
`2 * S.lineMultiplicity v = S.graph.vertexDegree v` counts the pairs of opposite arrangement rays
meeting at `v`. -/
noncomputable def lineMultiplicity (S : SurfaceModel.{u, v, w}) (v : S.graph.V) : ℕ :=
  S.graph.vertexDegree v / 2

/-- Definitional equality for `TauCeti.SurfaceModel.lineMultiplicity`. -/
theorem lineMultiplicity_def (S : SurfaceModel.{u, v, w}) (v : S.graph.V) :
    S.lineMultiplicity v = S.graph.vertexDegree v / 2 :=
  (rfl)

/-- In a projective arrangement cellulation, twice the line multiplicity of any vertex equals its
graph degree. -/
theorem two_mul_lineMultiplicity {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) (v : S.graph.V) :
    2 * S.lineMultiplicity v = S.graph.vertexDegree v := by
  obtain ⟨k, hk⟩ := hS.even_vertexDegree v
  rw [lineMultiplicity_def, hk]
  omega

/-- Every vertex of a projective arrangement cellulation has line multiplicity at least `2`. -/
theorem two_le_lineMultiplicity {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) (v : S.graph.V) :
    2 ≤ S.lineMultiplicity v := by
  have hdeg := hS.four_le_vertexDegree v
  rw [lineMultiplicity_def]
  omega

/-- The number $t_k(S)$ of vertices of a surface model `S` having line multiplicity `k`. -/
noncomputable def vertexCountOfMultiplicity (S : SurfaceModel.{u, v, w}) (k : ℕ) : ℕ :=
  {v : S.graph.V | S.lineMultiplicity v = k}.ncard

/-- Definitional equality for `TauCeti.SurfaceModel.vertexCountOfMultiplicity`. -/
theorem vertexCountOfMultiplicity_def (S : SurfaceModel.{u, v, w}) (k : ℕ) :
    S.vertexCountOfMultiplicity k = {v : S.graph.V | S.lineMultiplicity v = k}.ncard :=
  (rfl)

/-- Level-set decomposition of the vertex count of a surface model whose line multiplicities are
bounded above by `M`. -/
theorem card_vertex_eq_sum_vertexCountOfMultiplicity {S : SurfaceModel.{u, v, w}} {M : ℕ}
    (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    Nat.card S.graph.V = ∑ k ∈ Finset.range (M + 1), S.vertexCountOfMultiplicity k := by
  simp_rw [vertexCountOfMultiplicity_def]
  exact card_eq_sum_ncard_fiber_range S.lineMultiplicity hM

/-- Level-set decomposition of the sum of line multiplicities of a surface model whose line
multiplicities are bounded above by `M`. -/
theorem finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity {S : SurfaceModel.{u, v, w}}
    {M : ℕ} (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    (∑ᶠ v : S.graph.V, S.lineMultiplicity v) =
      ∑ k ∈ Finset.range (M + 1), k * S.vertexCountOfMultiplicity k := by
  simp_rw [vertexCountOfMultiplicity_def]
  exact finsum_eq_sum_mul_ncard_fiber_range S.lineMultiplicity hM

/-- In a projective arrangement cellulation, no vertex has line multiplicity strictly less than
`2`. -/
theorem vertexCountOfMultiplicity_eq_zero_of_lt_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {k : ℕ} (hk : k < 2) :
    S.vertexCountOfMultiplicity k = 0 := by
  rw [vertexCountOfMultiplicity_def]
  have hempty : {v : S.graph.V | S.lineMultiplicity v = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv ↦ by
      have h2 := two_le_lineMultiplicity hS v
      rw [Set.mem_ofPred_eq] at hv
      omega
  rw [hempty, Set.ncard_empty]

/-- In a projective arrangement cellulation, no face has strictly fewer than `3` sides. -/
theorem faceCountOfSides_eq_zero_of_lt_three {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {m : ℕ} (hm : m < 3) :
    S.faceCountOfSides m = 0 := by
  rw [PolygonalComplex.faceCountOfSides_def]
  have hempty : {f : S.Face | S.sides f = m} = ∅ :=
    Set.eq_empty_of_forall_notMem fun f hf ↦ by
      have h3 := hS.three_le_sides f
      rw [Set.mem_ofPred_eq] at hf
      omega
  rw [hempty, Set.ncard_empty]

/-- In a projective arrangement cellulation, the number of geometric edges equals the sum of vertex
line multiplicities. -/
theorem card_geomEdge_eq_finsum_lineMultiplicity {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.graph.GeomEdge = ∑ᶠ v : S.graph.V, S.lineMultiplicity v := by
  classical
  cases nonempty_fintype S.graph.V
  have hdeg := S.finsum_vertexDegree_eq_two_mul_card_geomEdge
  have htwo : (∑ᶠ v : S.graph.V, S.graph.vertexDegree v) =
      2 * ∑ᶠ v : S.graph.V, S.lineMultiplicity v := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ (two_mul_lineMultiplicity hS v).symm
  omega

/-- Cellular face count formula for a projective arrangement cellulation:
$|F| = 1 + \sum_{v \in V} (r_S(v) - 1)$. -/
theorem card_face_eq_one_add_finsum_lineMultiplicity_sub_one {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.Face = 1 + ∑ᶠ v : S.graph.V, (S.lineMultiplicity v - 1) := by
  classical
  cases nonempty_fintype S.graph.V
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  have hedge := card_geomEdge_eq_finsum_lineMultiplicity hS
  have hcard : Nat.card S.graph.V = ∑ _ : S.graph.V, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsub : (∑ᶠ v : S.graph.V, (S.lineMultiplicity v - 1)) + Nat.card S.graph.V =
      ∑ᶠ v : S.graph.V, S.lineMultiplicity v := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := two_le_lineMultiplicity hS v
    omega
  omega

/-- Edge-vertex inequality for a projective arrangement cellulation:
$|E_{\mathrm{geom}}| + 3 \le 3 |V|$. -/
theorem card_geomEdge_add_three_le_three_mul_card_vertex {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.graph.GeomEdge + 3 ≤ 3 * Nat.card S.graph.V := by
  classical
  cases nonempty_fintype S.Face
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  have hsides := S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty
  have h3 : 3 * Nat.card S.Face ≤ ∑ᶠ f : S.Face, S.sides f := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
      ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum Finset.univ S.sides 3 fun f _ ↦ hS.three_le_sides f
  omega

/-- Multiplicity-sum bound for a projective arrangement cellulation:
$\sum_{v \in V} r_S(v) + 3 \le 3 |V|$. -/
theorem finsum_lineMultiplicity_add_three_le_three_mul_card_vertex {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    (∑ᶠ v : S.graph.V, S.lineMultiplicity v) + 3 ≤ 3 * Nat.card S.graph.V := by
  rw [← card_geomEdge_eq_finsum_lineMultiplicity hS]
  exact card_geomEdge_add_three_le_three_mul_card_vertex hS

/-- Simplicial triangulation rigidity for a projective arrangement cellulation:
$|E_{\mathrm{geom}}| + 3 = 3 |V|$ holds if and only if every face is a triangle
(`S.sides f = 3`). -/
theorem card_geomEdge_add_three_eq_three_mul_card_vertex_iff {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.graph.GeomEdge + 3 = 3 * Nat.card S.graph.V ↔ ∀ f : S.Face, S.sides f = 3 := by
  classical
  cases nonempty_fintype S.Face
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  have hsides : ∑ f : S.Face, S.sides f = 2 * Nat.card S.graph.GeomEdge := by
    rw [← finsum_eq_sum_of_fintype]
    exact S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty
  have hconst : ∑ _ : S.Face, 3 = 3 * Nat.card S.Face := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, mul_comm]
  have hsum_iff : 3 * Nat.card S.Face = 2 * Nat.card S.graph.GeomEdge ↔
      ∀ f : S.Face, S.sides f = 3 := by
    rw [← hconst, ← hsides, Finset.sum_eq_sum_iff_of_le fun f _ ↦ hS.three_le_sides f]
    exact ⟨fun h f ↦ (h f (Finset.mem_univ f)).symm, fun h f _ ↦ (h f).symm⟩
  refine Iff.trans ?_ hsum_iff
  omega

end ProjectiveArrangementCellulation

section HemiOctahedron

/-- The one-skeleton of the hemi-octahedron: `3` vertices `Fin 3` and `12` darts
`Fin 3 × Bool × Bool`, with dart reversal flipping the third coordinate and
`src (k, s, false) = k + 1`, `src (k, s, true) = k + 2`. -/
@[expose] def hemiOctahedronGraph : SerreGraph.{0, 0} where
  V := Fin 3
  E := Fin 3 × Bool × Bool
  src e := cond e.2.2 (e.1 + 2) (e.1 + 1)
  rev e := (e.1, e.2.1, !e.2.2)
  rev_rev e := by
    rcases e with ⟨k, s, _ | _⟩ <;> rfl
  rev_ne e := by
    rcases e with ⟨k, s, _ | _⟩ <;> simp

private instance instFintypeHemiOctahedronGraphV : Fintype hemiOctahedronGraph.V :=
  inferInstanceAs (Fintype (Fin 3))

private instance instDecidableEqHemiOctahedronGraphE : DecidableEq hemiOctahedronGraph.E :=
  inferInstanceAs (DecidableEq (Fin 3 × Bool × Bool))

/-- The four antipodal octant dart triples of the hemi-octahedron. -/
@[expose] def hemiOctahedronSide (f : Fin 4) (i : Fin 3) : hemiOctahedronGraph.E :=
  match f with
  | 0 => [(2, false, false), (0, false, false), (1, false, false)][i]
  | 1 => [(2, false, false), (0, true, false), (1, true, false)][i]
  | 2 => [(2, true, false), (0, true, false), (1, false, false)][i]
  | 3 => [(2, true, false), (0, false, false), (1, true, false)][i]

/-- The polygonal complex underlying the hemi-octahedron: four triangular faces `Fin 4` attached
along the four antipodal octant dart triples. -/
abbrev hemiOctahedronComplex : PolygonalComplex.{0, 0, 0} where
  graph := hemiOctahedronGraph
  Face := Fin 4
  sides _ := 3
  sides_pos _ := by decide
  side := hemiOctahedronSide
  tgt_side f i := by
    fin_cases f <;> fin_cases i <;> rfl

private theorem sideCount_hemiOctahedronComplex (e : hemiOctahedronComplex.graph.E) :
    hemiOctahedronComplex.sideCount e =
      Fintype.card {p : Fin 4 × Fin 3 // hemiOctahedronSide p.1 p.2 = e} := by
  let eqv : {c : hemiOctahedronComplex.Corner // hemiOctahedronComplex.outgoing c = e} ≃
      {p : Fin 4 × Fin 3 // hemiOctahedronSide p.1 p.2 = e} :=
    { toFun := fun c ↦ ⟨(c.val.1, c.val.2),
      (hemiOctahedronComplex.outgoing_def c.val).symm.trans c.property⟩
      invFun := fun p ↦ ⟨⟨p.val.1, p.val.2⟩,
        (hemiOctahedronComplex.outgoing_def _).trans p.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [hemiOctahedronComplex.sideCount_def, Nat.card_congr eqv, Nat.card_eq_fintype_card]

private theorem linkDegree_hemiOctahedronComplex (e : hemiOctahedronComplex.graph.E) :
    hemiOctahedronComplex.linkDegree e = 2 := by
  rw [hemiOctahedronComplex.linkDegree_eq_sideCount_rev_add_sideCount,
    sideCount_hemiOctahedronComplex, sideCount_hemiOctahedronComplex]
  rcases e with ⟨k, s, d⟩
  fin_cases k <;> cases s <;> cases d <;> decide

private theorem nonempty_link_edge_hemiOctahedron (v : hemiOctahedronComplex.graph.V)
    (f : Fin 4) (i : Fin 3) (hv : hemiOctahedronGraph.src (hemiOctahedronSide f i) = v)
    (a b : (hemiOctahedronComplex.vertexLink v).V)
    (ha : a.val = hemiOctahedronSide f i)
    (hb : b.val = hemiOctahedronGraph.rev (hemiOctahedronSide f ((finRotate 3).symm i))) :
    Nonempty ((hemiOctahedronComplex.vertexLink v).Path a b) := by
  have hc : hemiOctahedronComplex.cornerVertex ⟨f, i⟩ = v :=
    ((hemiOctahedronComplex.src_outgoing ⟨f, i⟩).symm.trans
      (congrArg hemiOctahedronGraph.src (hemiOctahedronComplex.outgoing_def ⟨f, i⟩))).trans hv
  have ha' : a.val = hemiOctahedronComplex.outgoing ⟨f, i⟩ :=
    ha.trans (hemiOctahedronComplex.outgoing_def ⟨f, i⟩).symm
  have hb' : b.val = hemiOctahedronGraph.rev (hemiOctahedronComplex.incoming ⟨f, i⟩) :=
    hb.trans (congrArg hemiOctahedronGraph.rev (hemiOctahedronComplex.incoming_def ⟨f, i⟩).symm)
  exact hemiOctahedronComplex.nonempty_vertexLink_path ⟨⟨f, i⟩, hc⟩ ha' hb'

/-- Every vertex of `hemiOctahedronComplex` has a circular surface link of `4` germs. -/
theorem hasSurfaceLink_hemiOctahedronComplex (v : hemiOctahedronComplex.graph.V) :
    hemiOctahedronComplex.HasSurfaceLink v := by
  refine (hemiOctahedronComplex.hasSurfaceLink_iff v).2
    ⟨inferInstance, ?_, .inl fun e _ ↦ linkDegree_hemiOctahedronComplex e⟩
  let v0 : hemiOctahedronComplex.graph.V := (0 : Fin 3)
  let v1 : hemiOctahedronComplex.graph.V := (1 : Fin 3)
  let v2 : hemiOctahedronComplex.graph.V := (2 : Fin 3)
  fin_cases v
  · let a₀ : (hemiOctahedronComplex.vertexLink v0).V := ⟨(2, false, false), rfl⟩
    let b₀ : (hemiOctahedronComplex.vertexLink v0).V := ⟨(1, false, true), rfl⟩
    refine (hemiOctahedronComplex.vertexLink v0).connected_iff.2
      ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ a₀ ?_⟩
    rintro ⟨⟨k, s, d⟩, hb⟩
    fin_cases k <;> cases s <;> cases d
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v0 0 0 rfl a₀ _ rfl rfl
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v0 1 0 rfl a₀ _ rfl rfl
    · exact ⟨.nil⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
    · obtain ⟨p₁⟩ := nonempty_link_edge_hemiOctahedron v0 0 0 rfl a₀ b₀ rfl rfl
      obtain ⟨p₂⟩ := nonempty_link_edge_hemiOctahedron v0 2 0 rfl ⟨(2, true, false), hb⟩ b₀ rfl rfl
      exact ⟨p₁.comp p₂.reverse⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
  · let a₀ : (hemiOctahedronComplex.vertexLink v1).V := ⟨(0, false, false), rfl⟩
    let b₀ : (hemiOctahedronComplex.vertexLink v1).V := ⟨(2, false, true), rfl⟩
    refine (hemiOctahedronComplex.vertexLink v1).connected_iff.2
      ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ a₀ ?_⟩
    rintro ⟨⟨k, s, d⟩, hb⟩
    fin_cases k <;> cases s <;> cases d
    · exact ⟨.nil⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
    · obtain ⟨p₁⟩ := nonempty_link_edge_hemiOctahedron v1 0 1 rfl a₀ b₀ rfl rfl
      obtain ⟨p₂⟩ := nonempty_link_edge_hemiOctahedron v1 1 1 rfl ⟨(0, true, false), hb⟩ b₀ rfl rfl
      exact ⟨p₁.comp p₂.reverse⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v1 0 1 rfl a₀ _ rfl rfl
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v1 3 1 rfl a₀ _ rfl rfl
  · let a₀ : (hemiOctahedronComplex.vertexLink v2).V := ⟨(1, false, false), rfl⟩
    let b₀ : (hemiOctahedronComplex.vertexLink v2).V := ⟨(0, false, true), rfl⟩
    refine (hemiOctahedronComplex.vertexLink v2).connected_iff.2
      ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ a₀ ?_⟩
    rintro ⟨⟨k, s, d⟩, hb⟩
    fin_cases k <;> cases s <;> cases d
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v2 0 2 rfl a₀ _ rfl rfl
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact nonempty_link_edge_hemiOctahedron v2 2 2 rfl a₀ _ rfl rfl
    · exact ⟨.nil⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
    · obtain ⟨p₁⟩ := nonempty_link_edge_hemiOctahedron v2 0 2 rfl a₀ b₀ rfl rfl
      obtain ⟨p₂⟩ := nonempty_link_edge_hemiOctahedron v2 3 2 rfl ⟨(1, true, false), hb⟩ b₀ rfl rfl
      exact ⟨p₁.comp p₂.reverse⟩
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)
    · exact absurd (congrArg Fin.val hb) (by decide)

/-- The one-skeleton of the hemi-octahedron is connected. -/
theorem connected_hemiOctahedronGraph : hemiOctahedronGraph.Connected := by
  let v0 : hemiOctahedronGraph.V := (0 : Fin 3)
  let v1 : hemiOctahedronGraph.V := (1 : Fin 3)
  let v2 : hemiOctahedronGraph.V := (2 : Fin 3)
  let e01 : Quiver.Hom v0 v1 := hemiOctahedronGraph.dart (2, false, false)
  let e12 : Quiver.Hom v1 v2 := hemiOctahedronGraph.dart (0, false, false)
  refine (SerreGraph.connected_iff _).2
    ⟨⟨v0⟩, SerreGraph.preconnected_of_forall_nonempty_path hemiOctahedronGraph v0 fun v ↦ ?_⟩
  fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨e01.toPath⟩
  · exact ⟨e01.toPath.comp e12.toPath⟩

/-- The hemi-octahedron: the cellulation of $\mathbb{RP}^2$ induced by `3` non-concurrent
projective lines, having `3` vertices of degree `4`, `6` geometric edges, and `4` triangular
faces. -/
@[expose] def hemiOctahedron : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := hemiOctahedronComplex
  connected := connected_hemiOctahedronGraph
  hasSurfaceLink := hasSurfaceLink_hemiOctahedronComplex

private instance instFintypeHemiOctahedronE : Fintype hemiOctahedron.graph.E :=
  inferInstanceAs (Fintype (Fin 3 × Bool × Bool))

private instance instDecidableEqHemiOctahedronFace : DecidableEq hemiOctahedron.Face :=
  inferInstanceAs (DecidableEq (Fin 4))

/-- The hemi-octahedron has `3` vertices. -/
@[grind =]
theorem card_vertex_hemiOctahedron : Nat.card hemiOctahedron.graph.V = 3 := by
  change Nat.card (Fin 3) = 3
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The hemi-octahedron has `6` geometric edges. -/
@[simp, grind =]
theorem card_geomEdge_hemiOctahedron : Nat.card hemiOctahedron.graph.GeomEdge = 6 := by
  have hd : Nat.card hemiOctahedron.graph.E = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have h := hemiOctahedron.graph.card_dart_eq_two_mul_card_geomEdge
  omega

/-- The hemi-octahedron has `4` faces. -/
@[grind =]
theorem card_face_hemiOctahedron : Nat.card hemiOctahedron.Face = 4 := by
  change Nat.card (Fin 4) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The hemi-octahedron has Euler characteristic `1`. -/
@[simp, grind =]
theorem eulerChar_hemiOctahedron : hemiOctahedron.eulerChar = 1 := by
  rw [hemiOctahedron.eulerChar_def, card_vertex_hemiOctahedron, card_geomEdge_hemiOctahedron,
    card_face_hemiOctahedron]
  norm_num

/-- Every vertex of the hemi-octahedron has degree `4`. -/
@[simp, grind =]
theorem vertexDegree_hemiOctahedron (v : Fin 3) :
    hemiOctahedron.graph.vertexDegree v = 4 := by
  let v' : hemiOctahedron.graph.V := v
  change hemiOctahedron.graph.vertexDegree v' = 4
  rw [SerreGraph.vertexDegree_def]
  let eqv : {e : hemiOctahedron.graph.E // hemiOctahedron.graph.src e = v'} ≃
      {e : Fin 3 × Bool × Bool // cond e.2.2 (e.1 + 2) (e.1 + 1) = v} :=
    Equiv.refl _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
  fin_cases v <;> decide

/-- Every vertex of the hemi-octahedron has line multiplicity `2`. -/
@[simp, grind =]
theorem lineMultiplicity_hemiOctahedron (v : Fin 3) :
    hemiOctahedron.lineMultiplicity v = 2 := by
  let v' : hemiOctahedron.graph.V := v
  change hemiOctahedron.lineMultiplicity v' = 2
  rw [lineMultiplicity_def]
  change hemiOctahedron.graph.vertexDegree v / 2 = 2
  rw [vertexDegree_hemiOctahedron]

/-- All `3` vertices of the hemi-octahedron have line multiplicity `2`. -/
@[simp, grind =]
theorem vertexCountOfMultiplicity_hemiOctahedron_two :
    hemiOctahedron.vertexCountOfMultiplicity 2 = 3 := by
  rw [vertexCountOfMultiplicity_def]
  have huniv : {v : hemiOctahedron.graph.V | hemiOctahedron.lineMultiplicity v = 2} = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ lineMultiplicity_hemiOctahedron v
  rw [huniv, Set.ncard_univ, card_vertex_hemiOctahedron]

/-- All `4` faces of the hemi-octahedron are triangles (`3`-gons). -/
@[simp, grind =]
theorem faceCountOfSides_hemiOctahedron_three :
    hemiOctahedron.faceCountOfSides 3 = 4 := by
  rw [PolygonalComplex.faceCountOfSides_def]
  have huniv : {f : hemiOctahedron.Face | hemiOctahedron.sides f = 3} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv, Set.ncard_univ, card_face_hemiOctahedron]

/-- The hemi-octahedron has empty boundary. -/
@[simp, grind =]
theorem boundaryDarts_hemiOctahedron : hemiOctahedron.boundaryDarts = ∅ :=
  Set.eq_empty_of_forall_notMem fun e ↦
    hemiOctahedron.linkDegree_eq_two_iff_notMem_boundaryDarts.mp
      (linkDegree_hemiOctahedronComplex e)

/-- The hemi-octahedron is non-orientable: faces `0`, `1`, and `2` pairwise share darts in the
same direction along a $3$-cycle of incidences. -/
theorem not_isOrientable_hemiOctahedron : ¬ hemiOctahedron.IsOrientable := by
  rw [hemiOctahedron.isOrientable_iff]
  rintro ⟨σ, hσ⟩
  have hne : ∀ {c c' : hemiOctahedron.Corner},
      c.1 ≠ c'.1 → hemiOctahedron.side c.1 c.2 = hemiOctahedron.side c'.1 c'.2 →
        σ c.1 ≠ σ c'.1 := by
    intro c c' hcf hside hsame
    have hc : c ≠ c' := fun h ↦ hcf (congrArg Sigma.fst h)
    have hout : hemiOctahedron.outgoing c = hemiOctahedron.outgoing c' := by
      rw [hemiOctahedron.outgoing_def, hemiOctahedron.outgoing_def, hside]
    have hor := hσ c c' hc (congrArg hemiOctahedron.graph.toGeomEdge hout)
    cases hs : σ c.1
    · have hs' : σ c'.1 = false := hsame.symm.trans hs
      rw [hemiOctahedron.orientedSide_of_eq_false hs', hemiOctahedron.orientedSide_of_eq_false hs,
        hout, SerreGraph.rev_rev] at hor
      exact hemiOctahedron.graph.rev_ne _ hor
    · have hs' : σ c'.1 = true := hsame.symm.trans hs
      rw [hemiOctahedron.orientedSide_of_eq_true hs', hemiOctahedron.orientedSide_of_eq_true hs,
        hout] at hor
      exact hemiOctahedron.graph.rev_ne _ hor.symm
  let f0 : hemiOctahedron.Face := (0 : Fin 4)
  let f1 : hemiOctahedron.Face := (1 : Fin 4)
  let f2 : hemiOctahedron.Face := (2 : Fin 4)
  have h01 : σ f0 ≠ σ f1 := hne (c := ⟨f0, (0 : Fin 3)⟩) (c' := ⟨f1, (0 : Fin 3)⟩) (by decide) rfl
  have h12 : σ f1 ≠ σ f2 := hne (c := ⟨f1, (1 : Fin 3)⟩) (c' := ⟨f2, (1 : Fin 3)⟩) (by decide) rfl
  have h02 : σ f0 ≠ σ f2 := hne (c := ⟨f0, (2 : Fin 3)⟩) (c' := ⟨f2, (2 : Fin 3)⟩) (by decide) rfl
  cases hs0 : σ f0 <;> cases hs1 : σ f1 <;> cases hs2 : σ f2 <;> simp_all

/-- The hemi-octahedron is a projective arrangement cellulation. -/
theorem isProjectiveArrangementCellulation_hemiOctahedron :
    hemiOctahedron.IsProjectiveArrangementCellulation :=
  ⟨boundaryDarts_hemiOctahedron, not_isOrientable_hemiOctahedron, eulerChar_hemiOctahedron,
    fun _ ↦ Nat.le_refl 3,
    fun v ↦ by
      have hv : hemiOctahedron.graph.vertexDegree v = 4 := vertexDegree_hemiOctahedron v
      rw [hv]
      exact ⟨Nat.le_refl 4, ⟨2, rfl⟩⟩⟩

/-- The one-vertex $2$-gon model of $\mathbb{RP}^2$ is not a projective arrangement cellulation,
as its single face has only `2 < 3` sides. -/
theorem not_isProjectiveArrangementCellulation_projectivePlane :
    ¬ projectivePlane.IsProjectiveArrangementCellulation := fun h ↦ by
  have hs : ∀ f : (PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)).Face,
      3 ≤ (PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)).sides f :=
    Eq.mp (congrArg (fun C : PolygonalComplex ↦ ∀ f : C.Face, 3 ≤ C.sides f)
      projectivePlane_toPolygonalComplex) h.three_le_sides
  exact absurd (hs ()) (by decide)

/-- The $2$-sphere digon model is not a projective arrangement cellulation, as its Euler
characteristic is `2 ≠ 1`. -/
theorem not_isProjectiveArrangementCellulation_sphere :
    ¬ sphere.IsProjectiveArrangementCellulation := fun h ↦ by
  have he := h.eulerChar_eq_one
  rw [eulerChar_sphere] at he
  omega

/-- The one-vertex $4$-gon torus model is not a projective arrangement cellulation, as its Euler
characteristic is `0 ≠ 1` (and it is orientable). -/
theorem not_isProjectiveArrangementCellulation_torus :
    ¬ torus.IsProjectiveArrangementCellulation := fun h ↦
  h.not_isOrientable isOrientable_torus

/-- The one-edge disc model is not a projective arrangement cellulation, as its boundary is
nonempty. -/
theorem not_isProjectiveArrangementCellulation_disc :
    ¬ disc.IsProjectiveArrangementCellulation := fun h ↦ by
  obtain ⟨⟨v⟩, -⟩ := disc.graph.connected_iff.mp disc.connected
  obtain ⟨-, hlink, -⟩ := (disc.hasSurfaceLink_iff v).mp (disc.hasSurfaceLink v)
  obtain ⟨⟨⟨e, -⟩⟩, -⟩ := (disc.vertexLink v).connected_iff.mp hlink
  have hmem : e ∈ disc.boundaryDarts := by
    rw [boundaryDarts_disc]
    exact Set.mem_univ e
  rw [h.boundaryDarts_eq_empty] at hmem
  exact Set.notMem_empty e hmem

/-- Nontrivial positive witness for `IsProjectiveArrangementCellulation`. -/
theorem exists_nontrivial_isProjectiveArrangementCellulation :
    ∃ S : SurfaceModel.{0, 0, 0},
      Nontrivial S.graph.V ∧ Nontrivial S.Face ∧ S.IsProjectiveArrangementCellulation :=
  ⟨hemiOctahedron,
    (inferInstance : Nontrivial (Fin 3)),
    (inferInstance : Nontrivial (Fin 4)),
    isProjectiveArrangementCellulation_hemiOctahedron⟩

/-- Nontrivial negative witness for `IsProjectiveArrangementCellulation`. -/
theorem exists_nontrivial_not_isProjectiveArrangementCellulation :
    ∃ S : SurfaceModel.{0, 0, 0},
      Nontrivial S.graph.V ∧ ¬ S.IsProjectiveArrangementCellulation :=
  ⟨sphere,
    Eq.mpr (congrArg (fun C : PolygonalComplex ↦ Nontrivial C.graph.V) sphere_toPolygonalComplex)
      (inferInstance : Nontrivial Bool),
    not_isProjectiveArrangementCellulation_sphere⟩

end HemiOctahedron

end TauCeti.SurfaceModel
