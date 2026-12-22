module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.PolygonalComplex.Examples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Closed Polygonal Surface Models, Handshake Bounds, and Canonical Surface Polygons

This module develops the global combinatorics of polygonal surface models (`TauCeti.SurfaceModel`)
and constructs the canonical closed polygonal presentations realizing all compact connected surface
Euler characteristics:

1. **Closedness and boundary dart parity**: closed surface models (`SurfaceModel.IsClosed`, defined
   by `S.boundaryDarts = ∅`), their three-way equivalence with uniform link degree `2` and uniform
   two-sided edge incidence, the fixed-point-free dart-reversal involution
   `SurfaceModel.boundaryDartRevEquiv` on `S.boundaryDarts`, evenness of boundary dart cardinality,
   and evaluations on `sphere`, `torus`, `projectivePlane`, and `disc`.
2. **Corner--dart double counting and triangulation bounds**: the corner cardinality formulas
   `|Corner| = ∑ᶠ f, sides f = ∑ᶠ e, sideCount e`, the Serre-graph dart identity
   `|E| = 2 |GeomEdge|`, the boundary-weighted handshake identity
   `2 |Corner| + |boundaryDarts| = 4 |GeomEdge|`, and Euler triangulation identities and linear edge
   bounds `|GeomEdge| ≤ 3 |V| - 3 χ(S)` (and `≤ 3 |V| - 6` when `χ(S) = 2`).
3. **The Klein bottle and canonical orientable / non-orientable polygon families**: the one-vertex
   Klein bottle `a b a b⁻¹` (`SurfaceModel.kleinBottle`), the orientable genus-`g` family
   `SurfaceModel.orientableGenus g` (`χ = 2 - 2g`), the non-orientable `k`-crosscap family
   `SurfaceModel.nonorientableCrosscap k hk` (`χ = 2 - k`), and exact Euler-characteristic
   realization and injectivity theorems.

## Main declarations

- `TauCeti.SerreGraph.geomEdgeBoolEquiv`, `TauCeti.SerreGraph.natCard_dart_eq_two_mul_geomEdge`:
  noncomputable equivalence `Γ.GeomEdge × Bool ≃ Γ.E` and identity
  `Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge`.
- `TauCeti.SurfaceModel.IsClosed`, `TauCeti.SurfaceModel.isClosed_tfae`: closed polygonal surface
  models (`S.boundaryDarts = ∅`) and equivalences with link degree `2` and edge multiplicity `2`.
- `TauCeti.SurfaceModel.boundaryDartRevEquiv`, `TauCeti.SurfaceModel.even_ncard_boundaryDarts`:
  fixed-point-free reversal involution on `S.boundaryDarts` and parity of `S.boundaryDarts.ncard`.
- `TauCeti.SurfaceModel.natCard_corner_eq_finsum_sides`,
  `TauCeti.SurfaceModel.natCard_corner_eq_finsum_sideCount`,
  `TauCeti.SurfaceModel.two_mul_natCard_corner_add_ncard_boundaryDarts`: corner--dart
  double-counting identities.
- `TauCeti.SurfaceModel.IsClosed.natCard_corner_eq_two_mul_geomEdge`,
  `TauCeti.SurfaceModel.IsClosed.three_mul_natCard_face_eq_two_mul_geomEdge`,
  `TauCeti.SurfaceModel.IsClosed.natCard_geomEdge_eq_of_forall_sides_eq_three`,
  `TauCeti.SurfaceModel.IsClosed.natCard_face_eq_of_forall_sides_eq_three`,
  `TauCeti.SurfaceModel.IsClosed.three_mul_natCard_face_le_two_mul_geomEdge`,
  `TauCeti.SurfaceModel.IsClosed.natCard_geomEdge_le_of_forall_three_le_sides`,
  `TauCeti.SurfaceModel.IsClosed.natCard_geomEdge_le_three_mul_vert_sub_six`: closed handshake,
  triangulation identities, and planar/surface edge bounds.
- `TauCeti.SurfaceModel.kleinBottle`, `TauCeti.SurfaceModel.torus_and_kleinBottle_separation`:
  combinatorial Klein bottle `a b a b⁻¹` and orientability separation from `torus` at `χ = 0`.
- `TauCeti.SurfaceModel.orientableGenusWord`, `TauCeti.SurfaceModel.orientableGenus`,
  `TauCeti.SurfaceModel.nonorientableCrosscapWord`, `TauCeti.SurfaceModel.nonorientableCrosscap`:
  canonical closed orientable genus-`g` and non-orientable `k`-crosscap surface models.
- `TauCeti.SurfaceModel.exists_orientableGenus_eulerChar_iff`,
  `TauCeti.SurfaceModel.exists_nonorientableCrosscap_eulerChar_iff`,
  `TauCeti.SurfaceModel.eulerChar_orientableGenus_eq_iff`,
  `TauCeti.SurfaceModel.eulerChar_nonorientableCrosscap_eq_iff`: Euler realization and injectivity.
-/

public section

universe u v w

namespace TauCeti

namespace SerreGraph

section GeomEdgeCard

variable (Γ : SerreGraph.{u, v})

/-- Choosing a representative dart in each geometric edge identifies `Γ.GeomEdge × Bool` with the
dart type `Γ.E`, since reversal is a fixed-point-free involution. -/
noncomputable def geomEdgeBoolEquiv : Γ.GeomEdge × Bool ≃ Γ.E := by
  classical
  let s : Γ.GeomEdge → Γ.E := Function.surjInv Γ.toGeomEdge_surjective
  have hs : ∀ x : Γ.GeomEdge, Γ.toGeomEdge (s x) = x :=
    Function.surjInv_eq Γ.toGeomEdge_surjective
  exact
    { toFun := fun p ↦ cond p.2 (s p.1) (Γ.rev (s p.1))
      invFun := fun e ↦ (Γ.toGeomEdge e, decide (e = s (Γ.toGeomEdge e)))
      left_inv := by
        rintro ⟨x, _ | _⟩
        · have hne : Γ.rev (s x) ≠ s x := Γ.rev_ne (s x)
          simp [hs x, hne]
        · simp [hs x]
      right_inv := fun e ↦ by
        dsimp only
        rcases Γ.toGeomEdge_eq_toGeomEdge_iff.1 (hs (Γ.toGeomEdge e)) with he | he
        · have hdec : decide (e = s (Γ.toGeomEdge e)) = true := decide_eq_true he
          rw [hdec]
          exact he.symm
        · have hne : e ≠ s (Γ.toGeomEdge e) := by
            intro h
            exact Γ.rev_ne (s (Γ.toGeomEdge e)) (he.symm.trans h)
          have hdec : decide (e = s (Γ.toGeomEdge e)) = false := decide_eq_false hne
          rw [hdec]
          exact he.symm }

/-- In any Serre graph, the natural cardinality of darts is twice the natural cardinality of
geometric edges. -/
theorem natCard_dart_eq_two_mul_geomEdge : Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge := by
  rw [← Nat.card_congr Γ.geomEdgeBoolEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

end GeomEdgeCard

end SerreGraph

namespace PolygonalComplex

/-- A single-face polygonal complex having two distinct corners attached along the exact same dart
cannot be orientable: keeping or reversing the unique face preserves equality of the two sides
rather than making them mutually reverse. -/
theorem not_isOrientable_singleFace_of_eq {Γ : SerreGraph.{u, v}} {w : List Γ.E} {hw : w ≠ []}
    {hclosed : ∀ i, Γ.tgt w[i] = Γ.src w[finRotate w.length i]}
    {k₁ k₂ : Fin w.length} (hne : k₁ ≠ k₂) (heq : w[k₁] = w[k₂]) :
    ¬ (singleFace Γ w hw hclosed).IsOrientable := by
  rw [isOrientable_iff]
  rintro ⟨σ, hσ⟩
  have h := hσ ⟨(), k₁⟩ ⟨(), k₂⟩
    (fun hc ↦ hne (eq_of_heq (Sigma.mk.inj_iff.1 hc).2))
    (by
      rw [outgoing_singleFace, outgoing_singleFace, heq])
  cases hs : σ ()
  · rw [orientedSide_of_eq_false _ hs, orientedSide_of_eq_false _ hs, SerreGraph.rev_rev,
      outgoing_singleFace, outgoing_singleFace, heq] at h
    exact Γ.rev_ne w[k₂] h
  · rw [orientedSide_of_eq_true _ hs, orientedSide_of_eq_true _ hs,
      outgoing_singleFace, outgoing_singleFace, heq] at h
    exact Γ.rev_ne w[k₂] h.symm

/-- A one-vertex polygon having two distinct positions with the same letter is not orientable. -/
theorem not_isOrientable_polygon_of_eq {α : Type u} {w : List (α × Bool)} {hw : w ≠ []}
    {k₁ k₂ : Fin w.length} (hne : k₁ ≠ k₂) (heq : w[k₁] = w[k₂]) :
    ¬ (polygon w hw).IsOrientable :=
  not_isOrientable_singleFace_of_eq (Γ := SerreGraph.rose α) hne heq

end PolygonalComplex

open PolygonalComplex

namespace SurfaceModel

section ClosedAndParity

variable (S : SurfaceModel.{u, v, w})

/-- A polygonal surface model has finitely many geometric edges. -/
instance instFiniteGeomEdge : Finite S.graph.GeomEdge :=
  Finite.of_surjective S.graph.toGeomEdge S.graph.toGeomEdge_surjective

/-- The dart set of every polygonal surface model is nontrivial: the connected one-skeleton has at
least one vertex, its surface link is nonempty, and every dart differs from its reverse. -/
instance instNontrivialE : Nontrivial S.graph.E := by
  obtain ⟨⟨v⟩, -⟩ := S.graph.connected_iff.1 S.connected
  obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).1 (S.hasSurfaceLink v)
  obtain ⟨⟨⟨e, -⟩⟩, -⟩ := (S.vertexLink v).connected_iff.1 hconn
  exact ⟨⟨e, S.graph.rev e, (S.graph.rev_ne e).symm⟩⟩

/-- A polygonal surface model is closed if its set of boundary darts is empty. -/
protected def IsClosed : Prop :=
  S.boundaryDarts = ∅

/-- Definitional unfolding of `SurfaceModel.IsClosed`. -/
theorem isClosed_def : S.IsClosed = (S.boundaryDarts = ∅) := by
  rfl

variable {S} in
/-- A polygonal surface model is closed if and only if its boundary dart set is empty. -/
@[simp, grind =]
theorem isClosed_iff : S.IsClosed ↔ S.boundaryDarts = ∅ :=
  Iff.rfl

variable {S} in
/-- A polygonal surface model is closed if and only if every dart has link degree `2`. -/
theorem isClosed_iff_forall_linkDegree_eq_two :
    S.IsClosed ↔ ∀ e : S.graph.E, S.linkDegree e = 2 := by
  rw [isClosed_iff, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ linkDegree_eq_two_iff_notMem_boundaryDarts.symm

variable {S} in
/-- A polygonal surface model is closed if and only if every geometric edge lies on exactly two
face sides (`sideCount (rev e) + sideCount e = 2` for every dart `e`). -/
theorem isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two :
    S.IsClosed ↔ ∀ e : S.graph.E, S.sideCount (S.graph.rev e) + S.sideCount e = 2 := by
  rw [isClosed_iff, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ notMem_boundaryDarts_iff

/-- Equivalence of closedness, uniform link degree `2`, and uniform two-sided edge multiplicity on
any polygonal surface model. -/
theorem isClosed_tfae :
    List.TFAE
      [S.IsClosed,
        ∀ e : S.graph.E, S.linkDegree e = 2,
        ∀ e : S.graph.E, S.sideCount (S.graph.rev e) + S.sideCount e = 2] := by
  refine List.tfae_of_forall (b := S.IsClosed) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isClosed_iff_forall_linkDegree_eq_two.symm
  · exact isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.symm

/-- Dart reversal restricts to a self-inverse equivalence on `S.boundaryDarts`. -/
def boundaryDartRevEquiv : S.boundaryDarts ≃ S.boundaryDarts where
  toFun x := ⟨S.graph.rev x.val, rev_mem_boundaryDarts_iff.2 x.property⟩
  invFun x := ⟨S.graph.rev x.val, rev_mem_boundaryDarts_iff.2 x.property⟩
  left_inv x := Subtype.ext (S.graph.rev_rev x.val)
  right_inv x := Subtype.ext (S.graph.rev_rev x.val)

/-- Evaluation of `boundaryDartRevEquiv` on a boundary dart subtype element. -/
theorem boundaryDartRevEquiv_apply (x : S.boundaryDarts) :
    S.boundaryDartRevEquiv x = ⟨S.graph.rev x.val, rev_mem_boundaryDarts_iff.2 x.property⟩ := by
  rfl

/-- Coercion to `S.graph.E` of `boundaryDartRevEquiv` sends a boundary dart to its reverse. -/
@[simp, grind =]
theorem coe_boundaryDartRevEquiv_apply (x : S.boundaryDarts) :
    (S.boundaryDartRevEquiv x : S.graph.E) = S.graph.rev x.val := by
  rfl

/-- The boundary-dart reversal equivalence is equal to its own inverse equivalence. -/
@[simp, grind =]
theorem boundaryDartRevEquiv_symm : S.boundaryDartRevEquiv.symm = S.boundaryDartRevEquiv := by
  rfl

/-- Applying `boundaryDartRevEquiv` twice returns the original boundary dart. -/
@[simp, grind =]
theorem boundaryDartRevEquiv_apply_apply (x : S.boundaryDarts) :
    S.boundaryDartRevEquiv (S.boundaryDartRevEquiv x) = x :=
  S.boundaryDartRevEquiv.left_inv x

/-- The boundary-dart reversal equivalence is involutive. -/
theorem boundaryDartRevEquiv_involutive : Function.Involutive S.boundaryDartRevEquiv :=
  S.boundaryDartRevEquiv_apply_apply

/-- The boundary-dart reversal equivalence has no fixed points. -/
theorem boundaryDartRevEquiv_ne_self (x : S.boundaryDarts) :
    S.boundaryDartRevEquiv x ≠ x :=
  fun h ↦ S.graph.rev_ne x.val (congrArg Subtype.val h)

/-- The `Nat.card` of the boundary darts of any polygonal surface model is even. -/
theorem even_natCard_boundaryDarts : Even (Nat.card S.boundaryDarts) := by
  have h := SerreGraph.natCard_dart_eq_two_mul_geomEdge
    (S.graph.restrict S.boundaryDarts fun _ he ↦ rev_mem_boundaryDarts_iff.2 he)
  exact ⟨_, h.trans (two_mul _)⟩

/-- The set cardinality `S.boundaryDarts.ncard` of boundary darts of any polygonal surface model is
even. -/
theorem even_ncard_boundaryDarts : Even S.boundaryDarts.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact S.even_natCard_boundaryDarts

/-- The standard two-vertex digon sphere model is closed. -/
theorem isClosed_sphere : sphere.IsClosed :=
  isClosed_iff.2 boundaryDarts_sphere

/-- The standard one-vertex torus model `a b a⁻¹ b⁻¹` is closed. -/
theorem isClosed_torus : torus.IsClosed :=
  isClosed_iff.2 boundaryDarts_torus

/-- The standard one-vertex projective plane model `a a` is closed. -/
theorem isClosed_projectivePlane : projectivePlane.IsClosed :=
  isClosed_iff.2 boundaryDarts_projectivePlane

/-- The standard one-gon disc model has exactly `2` boundary darts. -/
theorem ncard_boundaryDarts_disc : disc.boundaryDarts.ncard = 2 := by
  rw [boundaryDarts_disc, Set.ncard_univ]
  refine (congrArg (fun C : PolygonalComplex ↦ Nat.card C.graph.E)
    disc_toPolygonalComplex).trans ?_
  change Nat.card (Unit × Bool) = 2
  rw [Nat.card_prod, Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_bool, one_mul]

/-- The standard one-gon disc model is not closed. -/
theorem not_isClosed_disc : ¬ disc.IsClosed := by
  rw [isClosed_iff]
  intro h
  have hc := ncard_boundaryDarts_disc
  rw [h, Set.ncard_empty] at hc
  omega

/-- The type of polygonal surface models in universe `0` is nontrivial, witnessed by `torus`
(closed) and `disc` (non-closed). -/
instance instNontrivialSurfaceModel : Nontrivial SurfaceModel.{0, 0, 0} :=
  ⟨⟨torus, disc, fun h ↦ not_isClosed_disc (h ▸ isClosed_torus)⟩⟩

/-- Non-vacuity and non-tautology witness: both closed and non-closed polygonal surface models
exist on `[Nontrivial]` dart carriers. -/
theorem exists_isClosed_and_exists_not_isClosed :
    (∃ S : SurfaceModel.{0, 0, 0}, S.IsClosed) ∧
      ∃ S : SurfaceModel.{0, 0, 0}, ¬ S.IsClosed :=
  ⟨⟨torus, isClosed_torus⟩, ⟨disc, not_isClosed_disc⟩⟩

end ClosedAndParity

section HandshakeAndTriangulation

variable (S : SurfaceModel.{u, v, w})

/-- The number of corners of a polygonal surface model equals the finite sum of face side counts
`∑ᶠ f, S.sides f`. -/
theorem natCard_corner_eq_finsum_sides :
    Nat.card S.Corner = ∑ᶠ f : S.Face, S.sides f := by
  cases nonempty_fintype S.Face
  rw [finsum_eq_sum_of_fintype, Nat.card_sigma]
  exact Finset.sum_congr rfl fun f _ ↦ Nat.card_fin (S.sides f)

/-- Partitioning corners by their outgoing dart expresses `Nat.card S.Corner` as the finite sum of
dart multiplicities `∑ᶠ e, S.sideCount e`. -/
theorem natCard_corner_eq_finsum_sideCount :
    Nat.card S.Corner = ∑ᶠ e : S.graph.E, S.sideCount e := by
  cases nonempty_fintype S.graph.E
  rw [finsum_eq_sum_of_fintype, ← Nat.card_congr (Equiv.sigmaFiberEquiv S.outgoing),
    Nat.card_sigma]
  exact Finset.sum_congr rfl fun e _ ↦ (S.sideCount_def e).symm

/-- In any polygonal surface model, the number of darts is twice the number of geometric edges. -/
theorem natCard_dart_eq_two_mul_geomEdge :
    Nat.card S.graph.E = 2 * Nat.card S.graph.GeomEdge :=
  S.graph.natCard_dart_eq_two_mul_geomEdge

/-- Corner--dart handshake identity with boundary:
`2 * Nat.card S.Corner + S.boundaryDarts.ncard = 4 * Nat.card S.graph.GeomEdge`. -/
theorem two_mul_natCard_corner_add_ncard_boundaryDarts :
    2 * Nat.card S.Corner + S.boundaryDarts.ncard = 4 * Nat.card S.graph.GeomEdge := by
  classical
  cases nonempty_fintype S.graph.E
  let revEquiv : S.graph.E ≃ S.graph.E :=
    ⟨S.graph.rev, S.graph.rev, S.graph.rev_rev, S.graph.rev_rev⟩
  have hpt : ∀ e : S.graph.E,
      (S.sideCount (S.graph.rev e) + S.sideCount e) +
        (if e ∈ S.boundaryDarts then 1 else 0) = 2 := by
    intro e
    by_cases he : e ∈ S.boundaryDarts
    · simp [he, mem_boundaryDarts_iff.1 he]
    · simp [he, notMem_boundaryDarts_iff.1 he]
  have hsum :
      (∑ e : S.graph.E, (S.sideCount (S.graph.rev e) + S.sideCount e)) +
        (∑ e : S.graph.E, if e ∈ S.boundaryDarts then 1 else 0) =
      ∑ _e : S.graph.E, 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hpt e
  rw [Finset.sum_add_distrib] at hsum
  have hrev : (∑ e : S.graph.E, S.sideCount (S.graph.rev e)) = ∑ e : S.graph.E, S.sideCount e :=
    Equiv.sum_comp revEquiv S.sideCount
  have hcorner : (∑ e : S.graph.E, S.sideCount e) = Nat.card S.Corner := by
    rw [S.natCard_corner_eq_finsum_sideCount, finsum_eq_sum_of_fintype]
  have hbdry :
      (∑ e : S.graph.E, if e ∈ S.boundaryDarts then 1 else 0) = S.boundaryDarts.ncard := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card' S.boundaryDarts]
    congr 1
    ext e
    simp
  have hrhs : (∑ _e : S.graph.E, 2) = 2 * Nat.card S.graph.E := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  rw [hrev, hcorner, hbdry, hrhs, S.natCard_dart_eq_two_mul_geomEdge] at hsum
  omega

variable {S}

/-- In a closed polygonal surface model, the number of corners is twice the number of geometric
edges: `Nat.card S.Corner = 2 * Nat.card S.graph.GeomEdge`. -/
theorem IsClosed.natCard_corner_eq_two_mul_geomEdge (hS : S.IsClosed) :
    Nat.card S.Corner = 2 * Nat.card S.graph.GeomEdge := by
  have h := S.two_mul_natCard_corner_add_ncard_boundaryDarts
  rw [isClosed_iff.1 hS, Set.ncard_empty] at h
  omega

/-- In a closed triangulated polygonal surface model (`S.sides f = 3` for every face `f`),
`3 * Nat.card S.Face = 2 * Nat.card S.graph.GeomEdge`. -/
theorem IsClosed.three_mul_natCard_face_eq_two_mul_geomEdge (hS : S.IsClosed)
    (htri : ∀ f : S.Face, S.sides f = 3) :
    3 * Nat.card S.Face = 2 * Nat.card S.graph.GeomEdge := by
  cases nonempty_fintype S.Face
  have hc := S.natCard_corner_eq_finsum_sides
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun f _ ↦ htri f, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    hS.natCard_corner_eq_two_mul_geomEdge] at hc
  omega

/-- In a closed triangulated polygonal surface model, the number of geometric edges satisfies
`|GeomEdge| = 3 |V| - 3 χ(S)` in `ℤ`. -/
theorem IsClosed.natCard_geomEdge_eq_of_forall_sides_eq_three (hS : S.IsClosed)
    (htri : ∀ f : S.Face, S.sides f = 3) :
    (Nat.card S.graph.GeomEdge : ℤ) = 3 * (Nat.card S.graph.V : ℤ) - 3 * S.eulerChar := by
  have h := hS.three_mul_natCard_face_eq_two_mul_geomEdge htri
  have hχ := S.eulerChar_def
  omega

/-- In a closed triangulated polygonal surface model, the number of faces satisfies
`|Face| = 2 |V| - 2 χ(S)` in `ℤ`. -/
theorem IsClosed.natCard_face_eq_of_forall_sides_eq_three (hS : S.IsClosed)
    (htri : ∀ f : S.Face, S.sides f = 3) :
    (Nat.card S.Face : ℤ) = 2 * (Nat.card S.graph.V : ℤ) - 2 * S.eulerChar := by
  have h := hS.three_mul_natCard_face_eq_two_mul_geomEdge htri
  have hχ := S.eulerChar_def
  omega

/-- In a closed polygonal surface model where every face has at least `3` sides,
`3 * Nat.card S.Face ≤ 2 * Nat.card S.graph.GeomEdge`. -/
theorem IsClosed.three_mul_natCard_face_le_two_mul_geomEdge (hS : S.IsClosed)
    (hge : ∀ f : S.Face, 3 ≤ S.sides f) :
    3 * Nat.card S.Face ≤ 2 * Nat.card S.graph.GeomEdge := by
  cases nonempty_fintype S.Face
  have hle : ∀ f : S.Face, 0 ≤ S.sides f - 3 := fun _ ↦ Nat.zero_le _
  have hsum : (∑ f : S.Face, S.sides f) = ∑ f : S.Face, (3 + (S.sides f - 3)) :=
    Finset.sum_congr rfl fun f _ ↦ (Nat.add_sub_of_le (hge f)).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, ← finsum_eq_sum_of_fintype, ← S.natCard_corner_eq_finsum_sides,
    hS.natCard_corner_eq_two_mul_geomEdge] at hsum
  omega

/-- In a closed polygonal surface model where every face has at least `3` sides,
`|GeomEdge| ≤ 3 |V| - 3 χ(S)` in `ℤ`. -/
theorem IsClosed.natCard_geomEdge_le_of_forall_three_le_sides (hS : S.IsClosed)
    (hge : ∀ f : S.Face, 3 ≤ S.sides f) :
    (Nat.card S.graph.GeomEdge : ℤ) ≤ 3 * (Nat.card S.graph.V : ℤ) - 3 * S.eulerChar := by
  have h := hS.three_mul_natCard_face_le_two_mul_geomEdge hge
  have hχ := S.eulerChar_def
  omega

/-- Spherical Euler edge bound: in a closed polygonal surface model with `S.eulerChar = 2` and at
least `3` sides on every face, `|GeomEdge| ≤ 3 |V| - 6` in `ℤ`. -/
theorem IsClosed.natCard_geomEdge_le_three_mul_vert_sub_six (hS : S.IsClosed)
    (hge : ∀ f : S.Face, 3 ≤ S.sides f) (hχ : S.eulerChar = 2) :
    (Nat.card S.graph.GeomEdge : ℤ) ≤ 3 * (Nat.card S.graph.V : ℤ) - 6 := by
  have h := hS.natCard_geomEdge_le_of_forall_three_le_sides hge
  omega

end HandshakeAndTriangulation

/-! ### The Klein bottle and canonical closed surface families -/

section FlatMapHelpers

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a, (f a).length = m) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons]
    ring

private lemma getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hm : 0 < m) (hf : ∀ a, (f a).length = m) (n : ℕ) (hn : n < (l.flatMap f).length) :
    (l.flatMap f)[n] =
      (f (l[n / m]'(by
        have hlen := length_flatMap_const l f m hf
        exact (Nat.div_lt_iff_lt_mul hm).2 (by rw [mul_comm]; omega))))[n % m]'(by
          rw [hf]
          exact Nat.mod_lt n hm) := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a l ih =>
    simp only [List.flatMap_cons] at hn ⊢
    by_cases hlt : n < m
    · have hlt' : n < (f a).length := by rwa [hf a]
      rw [List.getElem_append_left hlt']
      have hdiv : n / m = 0 := Nat.div_eq_of_lt hlt
      have hmod : n % m = n := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · have hle : (f a).length ≤ n := by rw [hf a]; omega
      rw [List.getElem_append_right hle]
      have hn' : n - m < (l.flatMap f).length := by
        rw [List.length_append, hf a] at hn
        omega
      have hsub : n - (f a).length = n - m := by rw [hf a]
      simp only [hsub]
      rw [ih (n - m) hn']
      have hdiv : n / m = (n - m) / m + 1 := by
        conv_lhs => rw [show n = (n - m) + m by omega]
        exact Nat.add_div_right (n - m) hm
      have hmod : n % m = (n - m) % m := by
        conv_lhs => rw [show n = (n - m) + m by omega]
        exact Nat.add_mod_right (n - m) m
      simp [hdiv, hmod]

private lemma count_flatMap_eq_of_forall_ne {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (l : List ι) (f : ι → List α) (i₀ : ι) (x : α) (h0 : ∀ i, i ≠ i₀ → (f i).count x = 0) :
    (l.flatMap f).count x = l.count i₀ * (f i₀).count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases ha : a = i₀
    · subst ha
      rw [List.count_cons_self]
      ring
    · rw [List.count_cons_of_ne ha, h0 a ha]
      ring

private lemma linkPath_symm {Γ : SerreGraph.{u, v}} {x y : Γ.V} (h : Nonempty (Γ.Path x y)) :
    Nonempty (Γ.Path y x) := by
  obtain ⟨p⟩ := h
  exact ⟨p.reverse⟩

private lemma linkPath_trans {Γ : SerreGraph.{u, v}} {x y z : Γ.V}
    (h₁ : Nonempty (Γ.Path x y)) (h₂ : Nonempty (Γ.Path y z)) :
    Nonempty (Γ.Path x z) := by
  obtain ⟨p⟩ := h₁
  obtain ⟨q⟩ := h₂
  exact ⟨p.comp q⟩

private lemma polygon_step_of_succ {α : Type*} {w : List (α × Bool)} {hw : w ≠ []}
    {n : ℕ} (hn : n + 1 < w.length) :
    Nonempty (((polygon w hw).vertexLink PUnit.unit).Path
      ⟨w[n + 1], rfl⟩ ⟨(w[n].1, !w[n].2), rfl⟩) := by
  have _ : NeZero w.length := ⟨(List.length_pos_iff.2 hw).ne'⟩
  let k : Fin w.length := ⟨n + 1, hn⟩
  let prev : Fin w.length := ⟨n, Nat.lt_of_succ_lt hn⟩
  have hk0 : k ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero n)
  have hprev : (finRotate w.length).symm k = prev := by
    ext
    rw [coe_finRotate_symm_of_ne_zero hk0]
    rfl
  refine nonempty_vertexLink_path_polygon ⟨(w[n].1, !w[n].2), rfl⟩ k rfl ?_ ⟨.nil⟩
  have hw_eq : w[(finRotate w.length).symm k] = w[prev] :=
    congrArg (fun j : Fin w.length ↦ w[j]) hprev
  exact congrArg (fun p : α × Bool ↦ (p.1, !p.2)) hw_eq.symm

end FlatMapHelpers

section KleinBottle

/-- The combinatorial Klein bottle polygonal surface model: one vertex on the two-petal rose
`Fin 2` and a single four-sided face attached along `a b a b⁻¹`
(`[(0, true), (1, true), (0, true), (1, false)]`). -/
def kleinBottle : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex :=
    polygon (α := Fin 2) [(0, true), (1, true), (0, true), (1, false)] (List.cons_ne_nil _ _)
  connected := SerreGraph.rose_connected (Fin 2)
  hasSurfaceLink := hasSurfaceLink_polygon (0, true)
    (fun ⟨i, b⟩ ↦ by
      fin_cases i <;> cases b
      · exact nonempty_vertexLink_path_polygon ⟨(1, true), rfl⟩ ⟨0, by decide⟩ rfl rfl <|
          nonempty_vertexLink_path_polygon ⟨(0, false), rfl⟩ ⟨1, by decide⟩ rfl rfl ⟨.nil⟩
      · exact ⟨.nil⟩
      · exact nonempty_vertexLink_path_polygon ⟨(1, false), rfl⟩ ⟨2, by decide⟩ rfl rfl ⟨.nil⟩
      · exact nonempty_vertexLink_path_polygon ⟨(1, true), rfl⟩ ⟨0, by decide⟩ rfl rfl ⟨.nil⟩)
    (.inl fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide)

/-- Underlying polygonal complex of the combinatorial Klein bottle model. -/
theorem kleinBottle_toPolygonalComplex :
    kleinBottle.toPolygonalComplex =
      polygon (α := Fin 2) [(0, true), (1, true), (0, true), (1, false)]
        (List.cons_ne_nil _ _) := by
  rfl

/-- The Klein bottle polygonal model has no boundary darts. -/
@[simp, grind =]
theorem boundaryDarts_kleinBottle : kleinBottle.boundaryDarts = ∅ :=
  Set.eq_empty_of_forall_notMem fun e ↦ linkDegree_eq_two_iff_notMem_boundaryDarts.1 <|
    (linkDegree_polygon (α := Fin 2) [(0, true), (1, true), (0, true), (1, false)]
      (List.cons_ne_nil _ _) e).trans <| by
      obtain ⟨i, b⟩ := e
      fin_cases i <;> cases b <;> decide

/-- The Klein bottle polygonal model is closed. -/
theorem isClosed_kleinBottle : kleinBottle.IsClosed :=
  isClosed_iff.2 boundaryDarts_kleinBottle

/-- The Klein bottle polygonal model has Euler characteristic `0`. -/
@[simp, grind =]
theorem eulerChar_kleinBottle : kleinBottle.eulerChar = 0 := by
  rw [kleinBottle_toPolygonalComplex, eulerChar_polygon, Nat.card_fin]
  norm_num

/-- The Klein bottle polygonal model is not orientable, as its single face traverses petal `0`
positively at both corner `0` and corner `2`. -/
theorem not_isOrientable_kleinBottle : ¬ kleinBottle.IsOrientable := by
  rw [kleinBottle_toPolygonalComplex]
  exact not_isOrientable_polygon_of_eq (k₁ := ⟨0, by decide⟩) (k₂ := ⟨2, by decide⟩)
    (by decide) rfl

/-- Both `torus` and `kleinBottle` are closed polygonal surface models of Euler characteristic `0`,
separated by orientability. -/
theorem torus_and_kleinBottle_separation :
    torus.IsClosed ∧ kleinBottle.IsClosed ∧
      torus.eulerChar = 0 ∧ kleinBottle.eulerChar = 0 ∧
      torus.IsOrientable ∧ ¬ kleinBottle.IsOrientable :=
  ⟨isClosed_torus, isClosed_kleinBottle, eulerChar_torus, eulerChar_kleinBottle,
    isOrientable_torus, not_isOrientable_kleinBottle⟩

end KleinBottle

section OrientableGenus

/-- The canonical commutator-product word
`a₀ b₀ a₀⁻¹ b₀⁻¹ ⋯ a_{g-1} b_{g-1} a_{g-1}⁻¹ b_{g-1}⁻¹` of length `4g` on the `2g`-petal rose
`Fin g × Fin 2`. -/
def orientableGenusWord (g : ℕ) : List ((Fin g × Fin 2) × Bool) :=
  (List.finRange g).flatMap fun i ↦
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]

/-- Definitional unfolding of `orientableGenusWord`. -/
theorem orientableGenusWord_def (g : ℕ) :
    orientableGenusWord g =
      (List.finRange g).flatMap fun i ↦
        [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)] := by
  rfl

/-- The canonical orientable genus-`g` word has length `4 * g`. -/
@[simp, grind =]
theorem length_orientableGenusWord (g : ℕ) : (orientableGenusWord g).length = 4 * g := by
  rw [orientableGenusWord_def, length_flatMap_const _ _ 4 (fun _ ↦ rfl), List.length_finRange]

/-- For `1 ≤ g`, the canonical orientable genus-`g` word is nonempty. -/
theorem orientableGenusWord_ne_nil {g : ℕ} (hg : 1 ≤ g) : orientableGenusWord g ≠ [] := by
  apply List.length_pos_iff.1
  rw [length_orientableGenusWord]
  omega

private abbrev orientableGenusBlock {g : ℕ} (i : Fin g) : List ((Fin g × Fin 2) × Bool) :=
  [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]

private lemma getElem_orientableGenusWord {g n : ℕ} (hn : n < 4 * g) :
    (orientableGenusWord g)[n]'(by rw [length_orientableGenusWord]; exact hn) =
      (orientableGenusBlock ⟨n / 4, by omega⟩)[n % 4]'(Nat.mod_lt n (by omega)) := by
  have h : (orientableGenusWord g)[n]'(by rw [length_orientableGenusWord]; exact hn) =
      (((List.finRange g).flatMap orientableGenusBlock)[n]'(by
        rw [ ← orientableGenusWord_def, length_orientableGenusWord]; exact hn)) := rfl
  rw [h, getElem_flatMap_const (List.finRange g) orientableGenusBlock 4 (by omega) (fun _ ↦ rfl)]
  simp [orientableGenusBlock]

private lemma count_orientableGenusWord {g : ℕ} (e : (Fin g × Fin 2) × Bool) :
    (orientableGenusWord g).count e = 1 := by
  rcases e with ⟨⟨i₀, p⟩, b⟩
  rw [orientableGenusWord_def,
    count_flatMap_eq_of_forall_ne (List.finRange g) _ i₀ ((i₀, p), b),
    List.count_finRange, one_mul]
  · fin_cases p <;> cases b <;> simp
  · intro i hi
    simp [hi]

private lemma orientableGenusBlock_fst_fst {g : ℕ} (i : Fin g) (r : ℕ) (hr : r < 4) :
    ((orientableGenusBlock i)[r]'hr).1.1 = i := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private lemma orientableGenusBlock_inj_mod {g : ℕ} {i₁ i₂ : Fin g} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 4)
    (heq : (orientableGenusBlock i₁)[r₁]'hr₁ = (orientableGenusBlock i₂)[r₂]'hr₂) :
    r₁ = r₂ := by
  have hsnd := congrArg (fun x ↦ (x.1.2, x.2)) heq
  have h₁ : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
  have h₂ : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 := by omega
  rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl <;>
    simp [orientableGenusBlock] at hsnd ⊢

private lemma orientableGenusWord_injective {g : ℕ} :
    Function.Injective fun k : Fin (orientableGenusWord g).length ↦ (orientableGenusWord g)[k] := by
  intro k₁ k₂ heq
  have hk₁ : (k₁ : ℕ) < 4 * g := by simpa using k₁.isLt
  have hk₂ : (k₂ : ℕ) < 4 * g := by simpa using k₂.isLt
  simp only [Fin.getElem_fin, getElem_orientableGenusWord hk₁,
    getElem_orientableGenusWord hk₂] at heq
  have hdiv : (k₁ : ℕ) / 4 = (k₂ : ℕ) / 4 := by
    have hfst := congrArg (fun x ↦ x.1.1) heq
    rw [orientableGenusBlock_fst_fst, orientableGenusBlock_fst_fst] at hfst
    exact congrArg Fin.val hfst
  have hmod : (k₁ : ℕ) % 4 = (k₂ : ℕ) % 4 :=
    orientableGenusBlock_inj_mod _ _ heq
  ext
  omega

private lemma orientableGenusWord_block_paths {g i : ℕ} (hg : 1 ≤ g) (hi : i < g) :
    let hw := orientableGenusWord_ne_nil hg
    let L := (polygon (orientableGenusWord g) hw).vertexLink PUnit.unit
    Nonempty (L.Path ⟨((⟨i, hi⟩, 1), true), rfl⟩ ⟨((⟨i, hi⟩, 0), false), rfl⟩) ∧
      Nonempty (L.Path ⟨((⟨i, hi⟩, 0), false), rfl⟩ ⟨((⟨i, hi⟩, 1), false), rfl⟩) ∧
      Nonempty (L.Path ⟨((⟨i, hi⟩, 1), false), rfl⟩ ⟨((⟨i, hi⟩, 0), true), rfl⟩) := by
  intro hw L
  have hlen : (orientableGenusWord g).length = 4 * g := length_orientableGenusWord g
  have h0 : (orientableGenusWord g)[4 * i]'(by omega) = ((⟨i, hi⟩, 0), true) := by
    rw [getElem_orientableGenusWord (n := 4 * i) (by omega)]
    have hd : (4 * i) / 4 = i := by omega
    have hm : (4 * i) % 4 = 0 := by omega
    simp [orientableGenusBlock, hd, hm]
  have h1 : (orientableGenusWord g)[4 * i + 1]'(by omega) = ((⟨i, hi⟩, 1), true) := by
    rw [getElem_orientableGenusWord (n := 4 * i + 1) (by omega)]
    have hd : (4 * i + 1) / 4 = i := by omega
    have hm : (4 * i + 1) % 4 = 1 := by omega
    simp [orientableGenusBlock, hd, hm]
  have h2 : (orientableGenusWord g)[4 * i + 2]'(by omega) = ((⟨i, hi⟩, 0), false) := by
    rw [getElem_orientableGenusWord (n := 4 * i + 2) (by omega)]
    have hd : (4 * i + 2) / 4 = i := by omega
    have hm : (4 * i + 2) % 4 = 2 := by omega
    simp [orientableGenusBlock, hd, hm]
  have h3 : (orientableGenusWord g)[4 * i + 3]'(by omega) = ((⟨i, hi⟩, 1), false) := by
    rw [getElem_orientableGenusWord (n := 4 * i + 3) (by omega)]
    have hd : (4 * i + 3) / 4 = i := by omega
    have hm : (4 * i + 3) % 4 = 3 := by omega
    simp [orientableGenusBlock, hd, hm]
  refine ⟨?_, ?_, ?_⟩
  · have hp := polygon_step_of_succ (hw := hw) (n := 4 * i) (by omega)
    simpa [h0, h1] using hp
  · have hp := polygon_step_of_succ (hw := hw) (n := 4 * i + 1) (by omega)
    simpa [h1, h2] using hp
  · have hp := polygon_step_of_succ (hw := hw) (n := 4 * i + 2) (by omega)
    simpa [h2, h3] using hp

private lemma orientableGenusWord_step_block {g i : ℕ} (hg : 1 ≤ g) (hi : i + 1 < g) :
    let hw := orientableGenusWord_ne_nil hg
    let L := (polygon (orientableGenusWord g) hw).vertexLink PUnit.unit
    Nonempty (L.Path ⟨((⟨i, Nat.lt_of_succ_lt hi⟩, 1), true), rfl⟩
      ⟨((⟨i + 1, hi⟩, 1), true), rfl⟩) := by
  intro hw L
  have hlen : (orientableGenusWord g).length = 4 * g := length_orientableGenusWord g
  have h3 : (orientableGenusWord g)[4 * i + 3]'(by omega) =
      ((⟨i, Nat.lt_of_succ_lt hi⟩, 1), false) := by
    rw [getElem_orientableGenusWord (n := 4 * i + 3) (by omega)]
    have hd : (4 * i + 3) / 4 = i := by omega
    have hm : (4 * i + 3) % 4 = 3 := by omega
    simp [orientableGenusBlock, hd, hm]
  have h4 : (orientableGenusWord g)[4 * i + 4]'(by omega) = ((⟨i + 1, hi⟩, 0), true) := by
    rw [getElem_orientableGenusWord (n := 4 * i + 4) (by omega)]
    have hd : (4 * i + 4) / 4 = i + 1 := by omega
    have hm : (4 * i + 4) % 4 = 0 := by omega
    simp [orientableGenusBlock, hd, hm]
  have hbridge : Nonempty (L.Path ⟨((⟨i, Nat.lt_of_succ_lt hi⟩, 1), true), rfl⟩
      ⟨((⟨i + 1, hi⟩, 0), true), rfl⟩) := by
    have hp := polygon_step_of_succ (hw := hw) (n := 4 * i + 3) (by omega)
    exact linkPath_symm (by simpa [h3, h4] using hp)
  obtain ⟨hb1, hb2, hb3⟩ := orientableGenusWord_block_paths hg hi
  exact linkPath_trans hbridge
    (linkPath_symm (linkPath_trans hb1 (linkPath_trans hb2 hb3)))

private lemma orientableGenusWord_path_from_base {g : ℕ} (hg : 1 ≤ g)
    (b : (Fin g × Fin 2) × Bool) :
    let hw := orientableGenusWord_ne_nil hg
    let L := (polygon (orientableGenusWord g) hw).vertexLink PUnit.unit
    Nonempty (L.Path ⟨((⟨0, hg⟩, 1), true), rfl⟩ ⟨b, rfl⟩) := by
  intro hw L
  have hspine : ∀ (i : ℕ) (hi : i < g),
      Nonempty (L.Path ⟨((⟨0, hg⟩, 1), true), rfl⟩ ⟨((⟨i, hi⟩, 1), true), rfl⟩) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨.nil⟩
    | succ i ih =>
      intro hi
      exact linkPath_trans (ih (Nat.lt_of_succ_lt hi)) (orientableGenusWord_step_block hg hi)
  rcases b with ⟨⟨⟨i, hi⟩, p⟩, s⟩
  have hbi := hspine i hi
  obtain ⟨hb1, hb2, hb3⟩ := orientableGenusWord_block_paths hg hi
  fin_cases p <;> cases s
  · exact linkPath_trans hbi hb1
  · exact linkPath_trans hbi (linkPath_trans hb1 (linkPath_trans hb2 hb3))
  · exact linkPath_trans hbi (linkPath_trans hb1 hb2)
  · exact hbi

/-- The one-vertex orientable genus-`(g + 1)` polygonal surface model on the `2(g + 1)`-petal rose
`Fin (g + 1) × Fin 2`. -/
private def orientableGenusPos (g : ℕ) : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex :=
    polygon (orientableGenusWord (g + 1)) (orientableGenusWord_ne_nil (Nat.succ_pos g))
  connected := SerreGraph.rose_connected (Fin (g + 1) × Fin 2)
  hasSurfaceLink :=
    hasSurfaceLink_polygon ((⟨0, Nat.succ_pos g⟩, 1), true)
      (orientableGenusWord_path_from_base (Nat.succ_pos g))
      (.inl fun e ↦ by
        rw [count_orientableGenusWord, count_orientableGenusWord])

/-- The canonical closed orientable genus-`g` polygonal surface model (`g : ℕ`): `sphere` for
`g = 0`, and the one-vertex `4g`-gon commutator-product model on `Fin g × Fin 2` for `g ≥ 1`. -/
def orientableGenus : ℕ → SurfaceModel.{0, 0, 0}
  | 0 => sphere
  | g + 1 => orientableGenusPos g

/-- At genus `0`, `orientableGenus 0` is the standard two-vertex digon sphere model. -/
@[simp, grind =]
theorem orientableGenus_zero : orientableGenus 0 = sphere := by
  rfl

/-- Underlying polygonal complex of `orientableGenus (g + 1)`. -/
theorem orientableGenus_succ_toPolygonalComplex (g : ℕ) :
    (orientableGenus (g + 1)).toPolygonalComplex =
      polygon (orientableGenusWord (g + 1)) (orientableGenusWord_ne_nil (Nat.succ_pos g)) := by
  rfl

/-- The two-vertex digon sphere model is orientable. -/
theorem isOrientable_sphere : sphere.IsOrientable := by
  rw [sphere_toPolygonalComplex]
  exact isOrientable_singleFace (by decide)

/-- Every canonical orientable genus-`g` polygonal surface model is closed. -/
theorem isClosed_orientableGenus (g : ℕ) : (orientableGenus g).IsClosed := by
  cases g with
  | zero => exact isClosed_sphere
  | succ g =>
    rw [isClosed_iff_forall_linkDegree_eq_two]
    intro e
    let e' : (Fin (g + 1) × Fin 2) × Bool := e
    exact (linkDegree_polygon (orientableGenusWord (g + 1))
      (orientableGenusWord_ne_nil (Nat.succ_pos g)) e').trans
      (by rw [count_orientableGenusWord, count_orientableGenusWord])

/-- Every canonical orientable genus-`g` polygonal surface model is orientable. -/
theorem isOrientable_orientableGenus (g : ℕ) : (orientableGenus g).IsOrientable := by
  cases g with
  | zero => exact isOrientable_sphere
  | succ g =>
    rw [orientableGenus_succ_toPolygonalComplex]
    refine isOrientable_polygon fun k k' hne h ↦ ?_
    rcases h with heq | hrev
    · exact absurd (orientableGenusWord_injective heq.symm) hne
    · exact hrev

/-- The canonical orientable genus-`g` polygonal surface model has Euler characteristic
`2 - 2 * (g : ℤ)`. -/
@[simp, grind =]
theorem eulerChar_orientableGenus (g : ℕ) :
    (orientableGenus g).eulerChar = 2 - 2 * (g : ℤ) := by
  cases g with
  | zero =>
    rw [orientableGenus_zero, eulerChar_sphere]
    norm_num
  | succ g =>
    rw [orientableGenus_succ_toPolygonalComplex, eulerChar_polygon, Nat.card_prod,
      Nat.card_fin, Nat.card_fin]
    omega

end OrientableGenus

section NonorientableCrosscap

/-- The canonical `k`-crosscap square-product word `c₀ c₀ c₁ c₁ ⋯ c_{k-1} c_{k-1}` of length `2k`
on the `k`-petal rose `Fin k`. -/
def nonorientableCrosscapWord (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i ↦ [(i, true), (i, true)]

/-- Definitional unfolding of `nonorientableCrosscapWord`. -/
theorem nonorientableCrosscapWord_def (k : ℕ) :
    nonorientableCrosscapWord k = (List.finRange k).flatMap fun i ↦ [(i, true), (i, true)] := by
  rfl

/-- The canonical non-orientable `k`-crosscap word has length `2 * k`. -/
@[simp, grind =]
theorem length_nonorientableCrosscapWord (k : ℕ) :
    (nonorientableCrosscapWord k).length = 2 * k := by
  rw [nonorientableCrosscapWord_def, length_flatMap_const _ _ 2 (fun _ ↦ rfl),
    List.length_finRange]

/-- For `1 ≤ k`, the canonical non-orientable `k`-crosscap word is nonempty. -/
theorem nonorientableCrosscapWord_ne_nil {k : ℕ} (hk : 1 ≤ k) :
    nonorientableCrosscapWord k ≠ [] := by
  apply List.length_pos_iff.1
  rw [length_nonorientableCrosscapWord]
  omega

private lemma getElem_nonorientableCrosscapWord {k n : ℕ} (hn : n < 2 * k) :
    (nonorientableCrosscapWord k)[n]'(by rw [length_nonorientableCrosscapWord]; exact hn) =
      (⟨n / 2, by omega⟩, true) := by
  have h : (nonorientableCrosscapWord k)[n]'(by rw [length_nonorientableCrosscapWord]; exact hn) =
      (((List.finRange k).flatMap fun i : Fin k ↦ [(i, true), (i, true)])[n]'(by
        rw [← nonorientableCrosscapWord_def, length_nonorientableCrosscapWord]; exact hn)) := rfl
  rw [h, getElem_flatMap_const _ _ 2 (by omega) (fun _ ↦ rfl)]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp [hm]

private lemma count_rev_add_count_nonorientableCrosscapWord {k : ℕ} (e : Fin k × Bool) :
    (nonorientableCrosscapWord k).count (e.1, !e.2) +
      (nonorientableCrosscapWord k).count e = 2 := by
  rcases e with ⟨i₀, b⟩
  rw [nonorientableCrosscapWord_def,
    count_flatMap_eq_of_forall_ne (List.finRange k) _ i₀ (i₀, !b),
    count_flatMap_eq_of_forall_ne (List.finRange k) _ i₀ (i₀, b),
    List.count_finRange, one_mul, one_mul]
  · cases b <;> simp
  · intro i hi
    simp [hi]
  · intro i hi
    simp [hi]

private lemma nonorientableCrosscapWord_path_from_base {k : ℕ} (hk : 1 ≤ k)
    (b : Fin k × Bool) :
    let hw := nonorientableCrosscapWord_ne_nil hk
    let L := (polygon (nonorientableCrosscapWord k) hw).vertexLink PUnit.unit
    Nonempty (L.Path ⟨(⟨0, hk⟩, true), rfl⟩ ⟨b, rfl⟩) := by
  intro hw L
  have hlen : (nonorientableCrosscapWord k).length = 2 * k := length_nonorientableCrosscapWord k
  have hpair : ∀ (i : ℕ) (hi : i < k),
      Nonempty (L.Path ⟨(⟨i, hi⟩, true), rfl⟩ ⟨(⟨i, hi⟩, false), rfl⟩) := by
    intro i hi
    have h0 : (nonorientableCrosscapWord k)[2 * i]'(by omega) = (⟨i, hi⟩, true) := by
      rw [getElem_nonorientableCrosscapWord (n := 2 * i) (by omega)]
      have hd : (2 * i) / 2 = i := by omega
      simp [hd]
    have h1 : (nonorientableCrosscapWord k)[2 * i + 1]'(by omega) = (⟨i, hi⟩, true) := by
      rw [getElem_nonorientableCrosscapWord (n := 2 * i + 1) (by omega)]
      have hd : (2 * i + 1) / 2 = i := by omega
      simp [hd]
    have hp := polygon_step_of_succ (hw := hw) (n := 2 * i) (by omega)
    simpa [h0, h1] using hp
  have hspine : ∀ (i : ℕ) (hi : i < k),
      Nonempty (L.Path ⟨(⟨0, hk⟩, true), rfl⟩ ⟨(⟨i, hi⟩, true), rfl⟩) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨.nil⟩
    | succ i ih =>
      intro hi
      have hi' : i < k := Nat.lt_of_succ_lt hi
      have h1 : (nonorientableCrosscapWord k)[2 * i + 1]'(by omega) = (⟨i, hi'⟩, true) := by
        rw [getElem_nonorientableCrosscapWord (n := 2 * i + 1) (by omega)]
        have hd : (2 * i + 1) / 2 = i := by omega
        simp [hd]
      have h2 : (nonorientableCrosscapWord k)[2 * i + 2]'(by omega) = (⟨i + 1, hi⟩, true) := by
        rw [getElem_nonorientableCrosscapWord (n := 2 * i + 2) (by omega)]
        have hd : (2 * i + 2) / 2 = i + 1 := by omega
        simp [hd]
      have hp := polygon_step_of_succ (hw := hw) (n := 2 * i + 1) (by omega)
      have hstep : Nonempty (L.Path ⟨(⟨i, hi'⟩, false), rfl⟩ ⟨(⟨i + 1, hi⟩, true), rfl⟩) :=
        linkPath_symm (by simpa [h1, h2] using hp)
      exact linkPath_trans (ih hi') (linkPath_trans (hpair i hi') hstep)
  rcases b with ⟨⟨i, hi⟩, s⟩
  cases s
  · exact linkPath_trans (hspine i hi) (hpair i hi)
  · exact hspine i hi

/-- The canonical closed non-orientable `k`-crosscap polygonal surface model (`1 ≤ k`) on the
`k`-petal rose `Fin k` attached along `c₀ c₀ ⋯ c_{k-1} c_{k-1}`. -/
def nonorientableCrosscap (k : ℕ) (hk : 1 ≤ k) : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex :=
    polygon (nonorientableCrosscapWord k) (nonorientableCrosscapWord_ne_nil hk)
  connected := SerreGraph.rose_connected (Fin k)
  hasSurfaceLink :=
    hasSurfaceLink_polygon (⟨0, hk⟩, true)
      (nonorientableCrosscapWord_path_from_base hk)
      (.inl count_rev_add_count_nonorientableCrosscapWord)

/-- Underlying polygonal complex of `nonorientableCrosscap k hk`. -/
theorem nonorientableCrosscap_toPolygonalComplex (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableCrosscap k hk).toPolygonalComplex =
      polygon (nonorientableCrosscapWord k) (nonorientableCrosscapWord_ne_nil hk) := by
  rfl

/-- Every canonical `k`-crosscap polygonal surface model (`1 ≤ k`) is closed. -/
theorem isClosed_nonorientableCrosscap (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableCrosscap k hk).IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two]
  intro e
  exact (linkDegree_polygon (nonorientableCrosscapWord k)
    (nonorientableCrosscapWord_ne_nil hk) e).trans
    (count_rev_add_count_nonorientableCrosscapWord e)

/-- Every canonical `k`-crosscap polygonal surface model (`1 ≤ k`) is non-orientable. -/
theorem not_isOrientable_nonorientableCrosscap (k : ℕ) (hk : 1 ≤ k) :
    ¬ (nonorientableCrosscap k hk).IsOrientable := by
  rw [nonorientableCrosscap_toPolygonalComplex]
  have hlen : (nonorientableCrosscapWord k).length = 2 * k := length_nonorientableCrosscapWord k
  refine not_isOrientable_polygon_of_eq
    (k₁ := ⟨0, by omega⟩) (k₂ := ⟨1, by omega⟩) (Fin.ne_of_val_ne Nat.zero_ne_one) ?_
  simp only [Fin.getElem_fin]
  rw [getElem_nonorientableCrosscapWord (n := 0) (by omega),
    getElem_nonorientableCrosscapWord (n := 1) (by omega)]

/-- The canonical `k`-crosscap polygonal surface model (`1 ≤ k`) has Euler characteristic
`2 - (k : ℤ)`. -/
@[simp, grind =]
theorem eulerChar_nonorientableCrosscap (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableCrosscap k hk).eulerChar = 2 - (k : ℤ) := by
  rw [nonorientableCrosscap_toPolygonalComplex, eulerChar_polygon, Nat.card_fin]

end NonorientableCrosscap

section RealizationAndClassification

/-- An integer `n` is the Euler characteristic of a canonical orientable genus-`g` polygonal
surface model if and only if `n` is even and `n ≤ 2`. -/
theorem exists_orientableGenus_eulerChar_iff (n : ℤ) :
    (∃ g : ℕ, (orientableGenus g).eulerChar = n) ↔ Even n ∧ n ≤ 2 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [eulerChar_orientableGenus]
    exact ⟨⟨1 - (g : ℤ), by omega⟩, by omega⟩
  · rintro ⟨⟨r, rfl⟩, hle⟩
    refine ⟨(1 - r).toNat, ?_⟩
    rw [eulerChar_orientableGenus]
    omega

/-- An integer `n` is the Euler characteristic of a canonical non-orientable `k`-crosscap polygonal
surface model (`1 ≤ k`) if and only if `n ≤ 1`. -/
theorem exists_nonorientableCrosscap_eulerChar_iff (n : ℤ) :
    (∃ (k : ℕ) (hk : 1 ≤ k), (nonorientableCrosscap k hk).eulerChar = n) ↔ n ≤ 1 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [eulerChar_nonorientableCrosscap]
    omega
  · intro hle
    refine ⟨(2 - n).toNat, by omega, ?_⟩
    rw [eulerChar_nonorientableCrosscap]
    omega

/-- Two canonical orientable polygonal surface models have the same Euler characteristic if and
only if they have the same genus. -/
@[grind =]
theorem eulerChar_orientableGenus_eq_iff (g₁ g₂ : ℕ) :
    (orientableGenus g₁).eulerChar = (orientableGenus g₂).eulerChar ↔ g₁ = g₂ := by
  rw [eulerChar_orientableGenus, eulerChar_orientableGenus]
  omega

/-- Two canonical non-orientable crosscap polygonal surface models have the same Euler
characteristic if and only if they have the same crosscap number. -/
@[grind =]
theorem eulerChar_nonorientableCrosscap_eq_iff {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (nonorientableCrosscap k₁ hk₁).eulerChar = (nonorientableCrosscap k₂ hk₂).eulerChar ↔
      k₁ = k₂ := by
  rw [eulerChar_nonorientableCrosscap, eulerChar_nonorientableCrosscap]
  omega

/-- No canonical orientable genus-`g` model is orientability-equivalent to any canonical
non-orientable `k`-crosscap model (`1 ≤ k`). -/
theorem not_isOrientable_orientableGenus_iff_nonorientableCrosscap (g : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((orientableGenus g).IsOrientable ↔ (nonorientableCrosscap k hk).IsOrientable) :=
  fun h ↦ not_isOrientable_nonorientableCrosscap k hk (h.1 (isOrientable_orientableGenus g))

/-- Propositional inequality separating orientability of `orientableGenus g` and
`nonorientableCrosscap k hk`. -/
theorem isOrientable_orientableGenus_ne_nonorientableCrosscap (g : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (orientableGenus g).IsOrientable ≠ (nonorientableCrosscap k hk).IsOrientable :=
  fun h ↦ not_isOrientable_orientableGenus_iff_nonorientableCrosscap g hk h.to_iff

end RealizationAndClassification

end SurfaceModel

end TauCeti
