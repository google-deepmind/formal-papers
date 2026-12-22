module

public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.SimplexGeometry
public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TetrahedralMesh

/-!
# Conforming Two-Dimensional Triangular Meshes, Face-Only Metrics, and Affine-Flux Exactness

Global metric assembly, dual-area conservation, and affine-flux divergence exactness for
node-centered edge-based finite-volume discretizations on conforming oriented triangular meshes
(`TriangularMesh2D`) in `EuclideanSpace ℝ (Fin 2)`:

* **Local affine-flux divergence on a triangle**: `local_affine_flux_2D` and
  `local_closed_affine_flux_2D` establish the exact decomposition of the edge-midpoint affine flux
  balance into $\frac{1}{3}(\mathrm{tr}\,A)\,V_E$ and the $\frac{1}{12}$ side-edge remainder closed
  by the asymmetric linear boundary quadrature $\frac{5}{6} F(p_j) + \frac{1}{6} F(p_a)$ against
  each half-edge outward normal $\frac{1}{2}\mathbf{n}_s^E$.
* **Conforming oriented triangular meshes**: `TriangularMesh2D` models finite vertex, element, and
  boundary-edge index sets with Euclidean coordinates, injective element incidences, non-degenerate
  boundary-edge incidences, and the shared-edge normal cancellation law.
* **Face-only lumped directed-area assembly and closure**:
  `TriangularMesh2D.lumpedNormalTrad_eq_eff` proves
  $\mathbf{n}_{jk}^{\mathrm{trad}} = \frac{1}{3}\sum_{E \ni \{j,k\}} \mathbf{n}_j^E +
  \frac{1}{6}\sum_{B \ni \{j,k\}} \mathbf{n}_B$ for all $j \neq k$, reducing to `lumpedNormalInt` on
  interior edges (`lumpedNormalTrad_eq_int_of_interior`), together with `lumpedNormalBoundary_symm`,
  `lumpedNormalTrad_rev`, `lumpedNormalEff_rev`, `sum_lumpedNormal_add_boundary_eq_zero`, and
  `sum_lumpedNormal_eq_zero_of_interior`.
* **Median-dual area equivalence and global partition**: `TriangularMesh2D.dualVolumeEdge_eq_elm`
  and `TriangularMesh2D.sum_dualVolumeEdge_eq_totalArea`.
* **Exact divergence of affine fluxes at boundary-closed and interior nodes**:
  `TriangularMesh2D.closedFluxBalance_affine_eq_trace_mul_dualVolume` (valid at every mesh vertex,
  interior or boundary) and its interior-node corollary
  `TriangularMesh2D.midpointFluxBalance_affine_eq_trace_mul_dualVolume`.
* **Double-cone 3D suspension bridge**: `TriangularMesh2D.suspension3D` lifts any conforming 2D
  triangular mesh in $\mathbb{R}^2 \times \{0\}$ to a conforming `TetrahedralMesh3D` over apexes
  $(0, 0, \pm 1)$, scaling element volumes by $\frac{1}{3}$ (`suspension3D_elemVolume`),
  preserving interior nodes (`suspension3D_isInteriorNode_iff`), bridging `IsInteriorEdge2D` to
  `TetrahedralMesh3D.IsInteriorEdge` on distinct vertex pairs (`suspension3D_isInteriorEdge_iff`),
  and exhibiting their exact diagonal divergence (`isInteriorEdge2D_self`,
  `suspension3D_isInteriorEdge_self_iff`).

## Main declarations

* `NumericalAnalysis.SimplicialDual.local_affine_flux_2D`,
  `NumericalAnalysis.SimplicialDual.local_closed_affine_flux_2D`.
* `NumericalAnalysis.SimplicialDual.TriangularMesh2D`: `TriangularMesh2D.elemCoords`,
  `TriangularMesh2D.bdryNormal`, `TriangularMesh2D.elemArea`, `TriangularMesh2D.IsInteriorEdge2D`,
  `TriangularMesh2D.IsInteriorEdge` (compatibility alias for `IsInteriorEdge2D`),
  `TriangularMesh2D.IsInteriorNode`, `TriangularMesh2D.lumpedNormalTrad`,
  `TriangularMesh2D.lumpedNormalInt`, `TriangularMesh2D.lumpedNormalBoundary`,
  `TriangularMesh2D.lumpedNormalEff`, `TriangularMesh2D.dualVolumeEdge`,
  `TriangularMesh2D.dualVolumeElm`, `TriangularMesh2D.bdryLinearQuadFlux`.
* `TriangularMesh2D.lumpedNormalBoundary_symm`, `TriangularMesh2D.lumpedNormalTrad_rev`,
  `TriangularMesh2D.lumpedNormalTrad_eq_eff`, `TriangularMesh2D.lumpedNormalEff_rev`,
  `TriangularMesh2D.lumpedNormalTrad_eq_int_of_interior`,
  `TriangularMesh2D.sum_lumpedNormal_add_boundary_eq_zero`,
  `TriangularMesh2D.sum_lumpedNormal_eq_zero_of_interior`,
  `TriangularMesh2D.dualVolumeEdge_eq_elm`, `TriangularMesh2D.sum_dualVolumeEdge_eq_totalArea`,
  `TriangularMesh2D.closedFluxBalance_affine_eq_trace_mul_dualVolume`,
  `TriangularMesh2D.midpointFluxBalance_affine_eq_trace_mul_dualVolume`.
* `TriangularMesh2D.isInteriorEdge2D_self`, `TriangularMesh2D.isInteriorEdge2D_iff_not_subset`,
  `TriangularMesh2D.suspension3D`, `TriangularMesh2D.suspension3D_elemVolume`,
  `TriangularMesh2D.suspension3D_isInteriorNode_iff`,
  `TriangularMesh2D.suspension3D_isInteriorEdge_iff`,
  `TriangularMesh2D.suspension3D_isInteriorEdge_self_iff`.

## References

* Hiroaki Nishikawa, *An Efficient Implementation of Edge-Based Discretization without Forming
  Dual Control Volumes*, arXiv:2502.00778 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace NumericalAnalysis.SimplicialDual

/-! ### 1. Local Affine-Flux Divergence Identities on a Two-Dimensional Triangle -/

section LinearFluxLocal2D

/-- **Local 2D affine-flux divergence identity**: at vertex `j` of an oriented triangle `p` with
remaining distinct vertices `k` and `r`, for any linear map $A : \mathbb{R}^2 \to \mathbb{R}^2$,
$$\frac{1}{2}\Bigl(\langle A(p_k - p_j), \mathbf{n}_{jk}^E \rangle
  + \langle A(p_r - p_j), \mathbf{n}_{jr}^E \rangle\Bigr)
  + \frac{1}{12}\Bigl(\langle A(p_k - p_j), \mathbf{n}_r^E \rangle
  + \langle A(p_r - p_j), \mathbf{n}_k^E \rangle\Bigr)
  = \frac{1}{3}(\mathrm{tr}\,A)\, V_E.$$ -/
theorem local_affine_flux_2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {j k r : Fin 3} (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ((2 : ℝ)⁻¹) * (⟪A (p k - p j), dualFaceNormal2D p j k⟫ +
        ⟪A (p r - p j), dualFaceNormal2D p j r⟫) +
      ((12 : ℝ)⁻¹) * (⟪A (p k - p j), faceNormal2D p r⟫ +
        ⟪A (p r - p j), faceNormal2D p k⟫) =
      ((3 : ℝ)⁻¹) * (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) *
        signedArea2D p := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 2),
      A v = v 0 • A (EuclideanSpace.single 0 1) + v 1 • A (EuclideanSpace.single 1 1) := fun v ↦ by
    have hv : v =
        v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext c; fin_cases c <;> simp [EuclideanSpace.single]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul]
  rw [dualFaceNormal2D_eq_faceNormal2D p hjk hjr hkr,
    dualFaceNormal2D_eq_faceNormal2D p hjr hjk hkr.symm, hlin (p k - p j), hlin (p r - p j)]
  simp only [inner_smul_right, inner_add_right, inner_add_left, real_inner_smul_left]
  fin_cases j <;> fin_cases k <;> fin_cases r <;> first
    | exact absurd rfl hjk | exact absurd rfl hjr | exact absurd rfl hkr
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.inner_apply, Fin.sum_univ_two,
         signedArea2D_def, faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two, PiLp.sub_apply,
         edgeNormal2D_apply_zero, edgeNormal2D_apply_one, RCLike.inner_apply, conj_trivial]; ring)

/-- **Local boundary-closed 2D affine-flux identity**: closing the edge-midpoint flux balance on
triangle `p` at vertex `j` with the asymmetric linear boundary quadrature
$\frac{5}{6} F(p_j) + \frac{1}{6} F(p_a)$ on each incident half-edge $\frac{1}{2}\mathbf{n}_s^E$
recovers $\frac{1}{3}(\mathrm{tr}\,A)\,V_E$ for every affine vector field $F(x) = F_0 + A x$. -/
theorem local_closed_affine_flux_2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (F₀ : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {j k r : Fin 3} (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ⟪((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p k))), dualFaceNormal2D p j k⟫ +
      ⟪((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p r))), dualFaceNormal2D p j r⟫ +
      ⟪(5 / 6 : ℝ) • (F₀ + A (p j)) + (1 / 6 : ℝ) • (F₀ + A (p k)),
        ((2 : ℝ)⁻¹) • faceNormal2D p r⟫ +
      ⟪(5 / 6 : ℝ) • (F₀ + A (p j)) + (1 / 6 : ℝ) • (F₀ + A (p r)),
        ((2 : ℝ)⁻¹) • faceNormal2D p k⟫ =
      ((3 : ℝ)⁻¹) * (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) *
        signedArea2D p := by
  let Fj : EuclideanSpace ℝ (Fin 2) := F₀ + A (p j)
  have hmid : ∀ a : Fin 3,
      ((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p a))) = Fj + ((2 : ℝ)⁻¹) • A (p a - p j) := by
    intro a; rw [map_sub]; ext c
    simp only [Fj, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hquad : ∀ a : Fin 3, (5 / 6 : ℝ) • (F₀ + A (p j)) + (1 / 6 : ℝ) • (F₀ + A (p a)) =
      Fj + ((6 : ℝ)⁻¹) • A (p a - p j) := by
    intro a; rw [map_sub]; ext c
    simp only [Fj, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hmid k, hmid r, hquad k, hquad r]
  simp only [inner_add_left, real_inner_smul_left, inner_smul_right]
  have hclosure : ⟪Fj, dualFaceNormal2D p j k⟫ + ⟪Fj, dualFaceNormal2D p j r⟫ +
      ((2 : ℝ)⁻¹) * ⟪Fj, faceNormal2D p r⟫ + ((2 : ℝ)⁻¹) * ⟪Fj, faceNormal2D p k⟫ = 0 := by
    have hnode := congrArg (fun v ↦ ⟪Fj, v⟫) (dualFaceNormal2D_node_closure p hjk hjr hkr)
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at hnode; linarith
  have haff := local_affine_flux_2D p A hjk hjr hkr
  linarith

end LinearFluxLocal2D

/-! ### 2. Conforming Two-Dimensional Triangular Meshes -/

section Mesh2D

private lemma fin3_ne_add_one (a : Fin 3) : a ≠ a + 1 := by fin_cases a <;> decide

private lemma fin3_ne_add_two (a : Fin 3) : a ≠ a + 2 := by fin_cases a <;> decide

private lemma fin3_add_one_ne_add_two (a : Fin 3) : a + 1 ≠ a + 2 := by fin_cases a <;> decide

private lemma third_vertex_unique_fin3 {a c : Fin 3} (hac : a ≠ c) :
    ∃ r : Fin 3, r ≠ a ∧ r ≠ c ∧ ∀ x : Fin 3, x = a ∨ x = c ∨ x = r := by
  fin_cases a <;> fin_cases c <;> first
    | exact absurd rfl hac
    | exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
    | exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
    | exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩

private lemma sum_erase_pair_eq {V α : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid α]
    {j u : V} (hju : u ≠ j) (f : V → α) :
    (∑ w ∈ Finset.univ.erase j, if ({j, u} : Finset V) = {j, w} then f w else 0) = f u := by
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
  · intro w _ hwu
    have hneq : ({j, u} : Finset V) ≠ {j, w} := fun hpair ↦ by
      have hm : u ∈ ({j, w} : Finset V) := by
        rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hju h1
      · exact hwu (Finset.mem_singleton.mp h2).symm
    simp only [hneq, ↓reduceIte]
  · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ u⟩) hmem

private lemma inner_ite_zero_right (P : Prop) [Decidable P] (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, if P then v else 0⟫ = if P then ⟪u, v⟫ else 0 := by split_ifs <;> simp

private lemma inner_single_one_fin2 (c : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single c (1 : ℝ), v⟫ = v c := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases c <;> simp [EuclideanSpace.single]

/-- A conforming oriented triangular mesh in $\mathbb{R}^2$.
- `V`, `E`, `B` are finite index types for vertices, triangular elements, and boundary edges.
- `coord : V → EuclideanSpace ℝ (Fin 2)` assigns Euclidean coordinates to each vertex.
- `elem : E → Fin 3 → V` gives the three counterclockwise vertices of each triangle, with
  `elem_injective` ensuring three pairwise-distinct vertices per element.
- `bdry : B → Fin 2 → V` gives the ordered endpoints of each boundary edge (oriented so that
  `edgeNormal2D (coord (bdry b 0)) (coord (bdry b 1))` is the outward boundary directed-area vector
  $\mathbf{n}_B$), with `bdry_ne` ensuring distinct endpoints.
- `conforming` encodes the shared-edge normal cancellation law: for every distinct pair `(u, w)`,
  the sum of opposite-face outward normals $\mathbf{n}_r^E$ over all triangles `e` whose edge
  opposite local vertex `r` has endpoints `{u, w}` equals the sum of outward boundary normals
  $\mathbf{n}_B$ over all boundary edges `b` with endpoints `{u, w}`. -/
structure TriangularMesh2D (V E B : Type*) [Fintype V] [Fintype E] [Fintype B]
    [DecidableEq V] where
  /-- Vertex coordinates in $\mathbb{R}^2$. -/
  coord : V → EuclideanSpace ℝ (Fin 2)
  /-- Vertex incidence of each triangular element. -/
  elem : E → Fin 3 → V
  /-- Every triangle has three pairwise distinct vertices. -/
  elem_injective : ∀ e : E, Function.Injective (elem e)
  /-- Endpoint incidence of each oriented boundary edge. -/
  bdry : B → Fin 2 → V
  /-- Every boundary edge has two distinct endpoints. -/
  bdry_ne : ∀ b : B, bdry b 0 ≠ bdry b 1
  /-- Conforming shared-edge cancellation law: interior shared edges cancel in opposite
  orientations, and boundary edges match their outward boundary directed-area vectors. -/
  conforming : ∀ u w : V, u ≠ w →
    (∑ e : E, ∑ r : Fin 3,
      if ({elem e ((r + 1) : Fin 3), elem e ((r + 2) : Fin 3)} : Finset V) = {u, w} then
        faceNormal2D (fun i ↦ coord (elem e i)) r else 0) =
    ∑ b : B,
      if ({bdry b 0, bdry b 1} : Finset V) = {u, w} then
        edgeNormal2D (coord (bdry b 0)) (coord (bdry b 1)) else 0

namespace TriangularMesh2D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]

/-- Local vertex coordinate tuple $p^E = (x_{v(E)_0}, x_{v(E)_1}, x_{v(E)_2})$ of triangle `e`. -/
noncomputable def elemCoords (M : TriangularMesh2D V E B) (e : E) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ M.coord (M.elem e i)

/-- Definitional unfolding of `elemCoords`. -/
theorem elemCoords_def (M : TriangularMesh2D V E B) (e : E) :
    M.elemCoords e = fun i ↦ M.coord (M.elem e i) := by rfl

/-- Evaluation of `elemCoords` at local vertex index `i`. -/
@[simp, grind =] theorem elemCoords_apply (M : TriangularMesh2D V E B) (e : E) (i : Fin 3) :
    M.elemCoords e i = M.coord (M.elem e i) := by rfl

/-- Outward directed-area vector $\mathbf{n}_B = \mathbf{n}(x_{b(B)_0}, x_{b(B)_1})$ of boundary
edge `b`. -/
noncomputable def bdryNormal (M : TriangularMesh2D V E B) (b : B) : EuclideanSpace ℝ (Fin 2) :=
  edgeNormal2D (M.coord (M.bdry b 0)) (M.coord (M.bdry b 1))

/-- Definitional unfolding of `bdryNormal`. -/
theorem bdryNormal_def (M : TriangularMesh2D V E B) (b : B) :
    M.bdryNormal b = edgeNormal2D (M.coord (M.bdry b 0)) (M.coord (M.bdry b 1)) := by rfl

/-- Signed area $V_E$ of triangular element `e`. -/
noncomputable def elemArea (M : TriangularMesh2D V E B) (e : E) : ℝ :=
  signedArea2D (M.elemCoords e)

/-- Definitional unfolding of `elemArea`. -/
theorem elemArea_def (M : TriangularMesh2D V E B) (e : E) :
    M.elemArea e = signedArea2D (M.elemCoords e) := by rfl

/-- Predicate stating that ordered vertex pair `(j, k)` is an interior edge of a 2D conforming
triangular mesh (not matching the two endpoints `{M.bdry b 0, M.bdry b 1}` of any 1D boundary edge).

This 2D boundary-edge predicate is mathematically distinct from `TetrahedralMesh3D.IsInteriorEdge`
(which tests non-containment `¬({j, k} ⊆ M.bdryVerts b)` in 3-vertex 2D boundary triangles): on the
diagonal `j = k`, `IsInteriorEdge2D M j j` always holds (`isInteriorEdge2D_self`), whereas
`TetrahedralMesh3D.IsInteriorEdge` reduces to `TetrahedralMesh3D.IsInteriorNode` and fails at
boundary nodes. For distinct vertices `j ≠ k`, `suspension3D_isInteriorEdge_iff` bridges
`IsInteriorEdge2D` to `TetrahedralMesh3D.IsInteriorEdge` via the double-cone suspension
`suspension3D`. -/
def IsInteriorEdge2D (M : TriangularMesh2D V E B) (j k : V) : Prop :=
  ∀ b : B, ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, k}

/-- Definitional unfolding of `IsInteriorEdge2D`. -/
theorem isInteriorEdge2D_def (M : TriangularMesh2D V E B) (j k : V) :
    M.IsInteriorEdge2D j k = ∀ b : B, ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, k} := by rfl

/-- Characterization of `IsInteriorEdge2D`. -/
@[simp, grind =] theorem isInteriorEdge2D_iff (M : TriangularMesh2D V E B) (j k : V) :
    M.IsInteriorEdge2D j k ↔ ∀ b : B, ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, k} := Iff.rfl

/-- Every diagonal pair `(j, j)` satisfies `IsInteriorEdge2D` because each 1D boundary edge has two
distinct endpoints (`M.bdry_ne`), contrasting with `TetrahedralMesh3D.IsInteriorEdge` on the
diagonal. -/
theorem isInteriorEdge2D_self (M : TriangularMesh2D V E B) (j : V) :
    M.IsInteriorEdge2D j j := by
  intro b h
  have h0 : M.bdry b 0 ∈ ({j, j} : Finset V) := h ▸ Finset.mem_insert_self _ _
  have h1 : M.bdry b 1 ∈ ({j, j} : Finset V) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.pair_eq_singleton, Finset.mem_singleton] at h0 h1
  exact M.bdry_ne b (h0.trans h1.symm)

/-- For distinct vertices `j ≠ k`, `IsInteriorEdge2D` is equivalent to non-containment of `{j, k}`
in the endpoint set of every 1D boundary edge. -/
theorem isInteriorEdge2D_iff_not_subset (M : TriangularMesh2D V E B) {j k : V} (hjk : j ≠ k) :
    M.IsInteriorEdge2D j k ↔ ∀ b : B, ¬({j, k} ⊆ ({M.bdry b 0, M.bdry b 1} : Finset V)) := by
  rw [isInteriorEdge2D_iff]
  refine forall_congr' fun b ↦ ⟨fun hne hsub ↦ hne ?_, fun hnsub heq ↦ hnsub (heq ▸ subset_rfl)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair (M.bdry_ne b), Finset.card_pair hjk])).symm

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `TriangularMesh2D.IsInteriorEdge2D`. Distinct from
`TetrahedralMesh3D.IsInteriorEdge` (which tests non-containment in 3-vertex boundary triangles
rather than non-equality with 2-vertex boundary edges). -/
abbrev IsInteriorEdge (M : TriangularMesh2D V E B) (j k : V) : Prop :=
  M.IsInteriorEdge2D j k

/-- Definitional unfolding of `IsInteriorEdge`. -/
theorem isInteriorEdge_def (M : TriangularMesh2D V E B) (j k : V) :
    M.IsInteriorEdge j k = ∀ b : B, ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, k} := by rfl

/-- Characterization of `IsInteriorEdge`. -/
theorem isInteriorEdge_iff (M : TriangularMesh2D V E B) (j k : V) :
    M.IsInteriorEdge j k ↔ ∀ b : B, ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, k} := Iff.rfl

/-- Predicate stating that vertex `j` is an interior node (not an endpoint of any boundary edge). -/
def IsInteriorNode (M : TriangularMesh2D V E B) (j : V) : Prop :=
  ∀ b : B, j ≠ M.bdry b 0 ∧ j ≠ M.bdry b 1

/-- Definitional unfolding of `IsInteriorNode`. -/
theorem isInteriorNode_def (M : TriangularMesh2D V E B) (j : V) :
    M.IsInteriorNode j = ∀ b : B, j ≠ M.bdry b 0 ∧ j ≠ M.bdry b 1 := by rfl

/-- Characterization of `IsInteriorNode`. -/
@[simp, grind =] theorem isInteriorNode_iff (M : TriangularMesh2D V E B) (j : V) :
    M.IsInteriorNode j ↔ ∀ b : B, j ≠ M.bdry b 0 ∧ j ≠ M.bdry b 1 := Iff.rfl

/-- Traditional median-dual lumped directed-area vector $\mathbf{n}_{jk}^{\mathrm{trad}}$ computed
by summing the local median-dual face vector $\mathbf{n}_{jk}^E$ over all triangles containing the
oriented pair `(j, k)`. -/
noncomputable def lumpedNormalTrad (M : TriangularMesh2D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
    if M.elem e a = j ∧ M.elem e c = k then dualFaceNormal2D (M.elemCoords e) a c else 0

/-- Definitional unfolding of `lumpedNormalTrad`. -/
theorem lumpedNormalTrad_def (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalTrad j k = ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
      if M.elem e a = j ∧ M.elem e c = k then dualFaceNormal2D (M.elemCoords e) a c else 0 := by rfl

/-- The traditional lumped directed-area vector vanishes on the diagonal `j = k`. -/
@[simp, grind =] theorem lumpedNormalTrad_self (M : TriangularMesh2D V E B) (j : V) :
    M.lumpedNormalTrad j j = 0 := by
  rw [lumpedNormalTrad_def]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases h : M.elem e a = j ∧ M.elem e c = j
  · have hac : a = c := M.elem_injective e (h.1.trans h.2.symm)
    subst hac; simp only [h, and_self, ↓reduceIte, dualFaceNormal2D_self]
  · simp only [h, ↓reduceIte]

/-- Interior face-only part of the lumped directed-area vector:
$\mathbf{n}_{jk}^{\mathrm{int}} = \frac{1}{3}\sum_{E \ni \{j, k\}} \mathbf{n}_j^E$. -/
noncomputable def lumpedNormalInt (M : TriangularMesh2D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 2) :=
  ((3 : ℝ)⁻¹) • ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
    if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then faceNormal2D (M.elemCoords e) a else 0

/-- Definitional unfolding of `lumpedNormalInt`. -/
theorem lumpedNormalInt_def (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalInt j k = ((3 : ℝ)⁻¹) • ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
      if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
        faceNormal2D (M.elemCoords e) a else 0 := by rfl

/-- The interior face-only lumped directed-area vector vanishes on the diagonal `j = k`. -/
@[simp, grind =] theorem lumpedNormalInt_self (M : TriangularMesh2D V E B) (j : V) :
    M.lumpedNormalInt j j = 0 := by
  rw [lumpedNormalInt_def]
  have hzero : (∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
      if M.elem e a = j ∧ M.elem e c = j ∧ a ≠ c then faceNormal2D (M.elemCoords e) a else 0) =
      0 := Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by
    have hnot : ¬(M.elem e a = j ∧ M.elem e c = j ∧ a ≠ c) := fun ⟨ha, hc, hne⟩ ↦
      hne (M.elem_injective e (ha.trans hc.symm))
    simp only [hnot, ↓reduceIte]
  rw [hzero, smul_zero]

/-- Orientation-independent boundary correction $\frac{1}{6}\sum_{B \ni \{j, k\}} \mathbf{n}_B$ for
edge `{j, k}`. -/
noncomputable def lumpedNormalBoundary (M : TriangularMesh2D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 2) :=
  ((6 : ℝ)⁻¹) • ∑ b : B,
    if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, k} then M.bdryNormal b else 0

/-- Definitional unfolding of `lumpedNormalBoundary`. -/
theorem lumpedNormalBoundary_def (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalBoundary j k = ((6 : ℝ)⁻¹) • ∑ b : B,
      if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, k} then M.bdryNormal b else 0 := by rfl

/-- Effective face-only lumped directed-area vector (interior face sum plus boundary correction):
$\mathbf{n}_{jk}^{\mathrm{eff}} = \mathbf{n}_{jk}^{\mathrm{int}} +
  \mathbf{n}_{jk}^{\mathrm{bdry}}$. -/
noncomputable def lumpedNormalEff (M : TriangularMesh2D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 2) := M.lumpedNormalInt j k + M.lumpedNormalBoundary j k

/-- Definitional unfolding of `lumpedNormalEff`. -/
theorem lumpedNormalEff_def (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalEff j k = M.lumpedNormalInt j k + M.lumpedNormalBoundary j k := by rfl

/-- Edge-based nodal median-dual area
$V_j^{\mathrm{edge}} = \frac{1}{4}\sum_{k \in V} (x_k - x_j) \cdot \mathbf{n}_{jk}^{\mathrm{trad}}$.
-/
noncomputable def dualVolumeEdge (M : TriangularMesh2D V E B) (j : V) : ℝ :=
  ((4 : ℝ)⁻¹) * ∑ k : V, ⟪M.coord k - M.coord j, M.lumpedNormalTrad j k⟫

/-- Definitional unfolding of `dualVolumeEdge`. -/
theorem dualVolumeEdge_def (M : TriangularMesh2D V E B) (j : V) :
    M.dualVolumeEdge j = ((4 : ℝ)⁻¹) * ∑ k : V, ⟪M.coord k - M.coord j, M.lumpedNormalTrad j k⟫ :=
  by rfl

/-- Element-based nodal median-dual area $V_j^{\mathrm{elm}} = \frac{1}{3}\sum_{E \ni j} V_E$. -/
noncomputable def dualVolumeElm (M : TriangularMesh2D V E B) (j : V) : ℝ :=
  ((3 : ℝ)⁻¹) * ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0

/-- Definitional unfolding of `dualVolumeElm`. -/
theorem dualVolumeElm_def (M : TriangularMesh2D V E B) (j : V) :
    M.dualVolumeElm j =
      ((3 : ℝ)⁻¹) * ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0 := by rfl

/-- Asymmetric linear boundary flux quadrature contribution at node `j` for a flux field
$F : \mathbb{R}^2 \to \mathbb{R}^2$, pairing $\frac{5}{6} F(x_j) + \frac{1}{6} F(x_{k_B})$ with
$\frac{1}{2}\mathbf{n}_B$ on every boundary edge $B$ incident to $j$. -/
noncomputable def bdryLinearQuadFlux (M : TriangularMesh2D V E B)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : V) : ℝ :=
  ∑ b : B,
    ((if j = M.bdry b 0 then
        ⟪(5 / 6 : ℝ) • F (M.coord (M.bdry b 0)) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 1)),
          ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0) +
     (if j = M.bdry b 1 then
        ⟪(5 / 6 : ℝ) • F (M.coord (M.bdry b 1)) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 0)),
          ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0))

/-- Definitional unfolding of `bdryLinearQuadFlux`. -/
theorem bdryLinearQuadFlux_def (M : TriangularMesh2D V E B)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : V) :
    M.bdryLinearQuadFlux F j = ∑ b : B,
      ((if j = M.bdry b 0 then
          ⟪(5 / 6 : ℝ) • F (M.coord (M.bdry b 0)) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 1)),
            ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0) +
       (if j = M.bdry b 1 then
          ⟪(5 / 6 : ℝ) • F (M.coord (M.bdry b 1)) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 0)),
            ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0)) := by rfl

/-- At an interior node `j`, no boundary edge is incident to `j`, so `bdryLinearQuadFlux` vanishes
identically. -/
theorem bdryLinearQuadFlux_eq_zero_of_interior (M : TriangularMesh2D V E B)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {j : V} (hint : M.IsInteriorNode j) :
    M.bdryLinearQuadFlux F j = 0 := by
  rw [bdryLinearQuadFlux_def]
  exact Finset.sum_eq_zero fun b _ ↦ by simp only [(hint b).1, (hint b).2, ↓reduceIte, add_zero]

/-! ### 3. Combinatorial Sum-Reindexing Helpers on `TriangularMesh2D` -/

private lemma sum_elem_ite_eq_single (M : TriangularMesh2D V E B) (e : E)
    {α : Type*} [AddCommMonoid α] {a₀ : Fin 3} {j : V} (ha₀ : M.elem e a₀ = j) (f : Fin 3 → α) :
    (∑ a : Fin 3, if M.elem e a = j then f a else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp only [ha₀, ↓reduceIte]
  · intro a _ ha
    have hne : M.elem e a ≠ j := fun h ↦ ha (M.elem_injective e (h.trans ha₀.symm))
    simp only [hne, ↓reduceIte]
  · intro hmem; exact absurd (Finset.mem_univ a₀) hmem

private lemma sum_elem_pair_ite_eq_single (M : TriangularMesh2D V E B) (e : E)
    {α : Type*} [AddCommMonoid α] {a₀ c₀ : Fin 3} {j k : V}
    (ha₀ : M.elem e a₀ = j) (hc₀ : M.elem e c₀ = k) (f : Fin 3 → Fin 3 → α) :
    (∑ a : Fin 3, ∑ c : Fin 3, if M.elem e a = j ∧ M.elem e c = k then f a c else 0) = f a₀ c₀ := by
  trans ∑ a : Fin 3, if M.elem e a = j then
      (∑ c : Fin 3, if M.elem e c = k then f a c else 0) else 0
  · refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases ha : M.elem e a = j <;> simp [ha]
  · rw [M.sum_elem_ite_eq_single e ha₀, M.sum_elem_ite_eq_single e hc₀]

private lemma pair_opposite_eq_iff_2d (M : TriangularMesh2D V E B) (e : E)
    {j k : V} (hjk : j ≠ k) (r : Fin 3) :
    (({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, k}) ↔
      ∃ a c : Fin 3, M.elem e a = j ∧ M.elem e c = k ∧ a ≠ r ∧ c ≠ r ∧ a ≠ c := by
  constructor
  · intro h
    have hj : j ∈ ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) := by
      rw [h]; exact Finset.mem_insert_self j {k}
    have hk : k ∈ ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with h1 | h1 <;> rcases hk with h2 | h2
    · exact absurd (h1.trans h2.symm) hjk
    · exact ⟨r + 1, r + 2, h1.symm, h2.symm, (fin3_ne_add_one r).symm, (fin3_ne_add_two r).symm,
        fin3_add_one_ne_add_two r⟩
    · exact ⟨r + 2, r + 1, h1.symm, h2.symm, (fin3_ne_add_two r).symm, (fin3_ne_add_one r).symm,
        (fin3_add_one_ne_add_two r).symm⟩
    · exact absurd (h1.trans h2.symm) hjk
  · rintro ⟨a, c, ha, hc, har, hcr, hac⟩
    have hset : ({a, c} : Finset (Fin 3)) = {r + 1, r + 2} := by
      fin_cases r <;> fin_cases a <;> fin_cases c <;> first
        | exact absurd rfl har | exact absurd rfl hcr | exact absurd rfl hac | decide
    calc ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V)
        = ({r + 1, r + 2} : Finset (Fin 3)).image (M.elem e) := by simp
      _ = ({a, c} : Finset (Fin 3)).image (M.elem e) := by rw [hset]
      _ = {j, k} := by simp [ha, hc]

private lemma sum_inner_lumpedNormalTrad_eq_sum_elem (M : TriangularMesh2D V E B) (j : V)
    (ψ : V → EuclideanSpace ℝ (Fin 2)) :
    (∑ k : V, ⟪ψ k, M.lumpedNormalTrad j k⟫) =
      ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then
        ⟪ψ (M.elem e (a + 1)), dualFaceNormal2D (M.elemCoords e) a (a + 1)⟫ +
          ⟪ψ (M.elem e (a + 2)), dualFaceNormal2D (M.elemCoords e) a (a + 2)⟫ else 0 := by
  simp_rw [lumpedNormalTrad_def, inner_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, true_and, ↓reduceIte]
    have hcollapse : (∑ k : V, ∑ c : Fin 3,
          ⟪ψ k, if M.elem e c = k then dualFaceNormal2D (M.elemCoords e) a c else 0⟫) =
        ∑ c : Fin 3, ⟪ψ (M.elem e c), dualFaceNormal2D (M.elemCoords e) a c⟫ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single (M.elem e c)]
      · simp only [↓reduceIte]
      · intro k _ hk; simp only [Ne.symm hk, ↓reduceIte, inner_zero_right]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcollapse]
    fin_cases a <;> rw [Fin.sum_univ_three] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        dualFaceNormal2D_self, inner_zero_right, zero_add] <;> abel
  · simp only [ha, false_and, ↓reduceIte, inner_zero_right, Finset.sum_const_zero]

private lemma elem_erase_pair_eq (M : TriangularMesh2D V E B) (e : E)
    {a₀ r s : Fin 3} {j : V} (ha₀ : M.elem e a₀ = j) (hsa : s ≠ a₀)
    (hset : ({r + 1, r + 2} : Finset (Fin 3)) = {a₀, s})
    (φ : V → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    (∑ w ∈ Finset.univ.erase j,
      ⟪φ w, if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, w} then v else 0⟫) =
      ⟪φ (M.elem e s), v⟫ := by
  have hpair : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, M.elem e s} :=
    calc ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V)
        = ({r + 1, r + 2} : Finset (Fin 3)).image (M.elem e) := by simp
      _ = ({a₀, s} : Finset (Fin 3)).image (M.elem e) := by rw [hset]
      _ = {j, M.elem e s} := by simp [ha₀]
  have hne : M.elem e s ≠ j := fun h ↦ hsa (M.elem_injective e (h.trans ha₀.symm))
  simp_rw [hpair, inner_ite_zero_right]
  exact sum_erase_pair_eq hne (fun w ↦ ⟪φ w, v⟫)

private lemma sum_bdry_inner_eq_sum_elem_faceNormal (M : TriangularMesh2D V E B) (j : V)
    (φ : V → EuclideanSpace ℝ (Fin 2)) :
    (∑ b : B,
      ((if j = M.bdry b 0 then ⟪φ (M.bdry b 1), M.bdryNormal b⟫ else 0) +
       (if j = M.bdry b 1 then ⟪φ (M.bdry b 0), M.bdryNormal b⟫ else 0))) =
      ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then
        ⟪φ (M.elem e (a + 1)), faceNormal2D (M.elemCoords e) (a + 2)⟫ +
          ⟪φ (M.elem e (a + 2)), faceNormal2D (M.elemCoords e) (a + 1)⟫ else 0 := by
  have hbdry :
      (∑ b : B, ((if j = M.bdry b 0 then ⟪φ (M.bdry b 1), M.bdryNormal b⟫ else 0) +
        (if j = M.bdry b 1 then ⟪φ (M.bdry b 0), M.bdryNormal b⟫ else 0))) =
      ∑ w ∈ Finset.univ.erase j, ⟪φ w, ∑ b : B,
        if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, w} then M.bdryNormal b else 0⟫ := by
    simp_rw [inner_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h0 : j = M.bdry b 0
    · have hne1 : M.bdry b 1 ≠ j := fun h ↦ M.bdry_ne b (h0.symm.trans h.symm)
      have hpair : ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, M.bdry b 1} := by rw [h0]
      have hlhs : (if j = M.bdry b 0 then ⟪φ (M.bdry b 1), M.bdryNormal b⟫ else 0) +
          (if j = M.bdry b 1 then ⟪φ (M.bdry b 0), M.bdryNormal b⟫ else 0) =
          ⟪φ (M.bdry b 1), M.bdryNormal b⟫ := by simp only [h0, M.bdry_ne b, ↓reduceIte, add_zero]
      rw [hlhs]; simp_rw [hpair, inner_ite_zero_right]
      exact (sum_erase_pair_eq hne1 (fun w ↦ ⟪φ w, M.bdryNormal b⟫)).symm
    · by_cases h1 : j = M.bdry b 1
      · have hne0 : M.bdry b 0 ≠ j := fun h ↦ M.bdry_ne b (h.trans h1)
        have hpair : ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, M.bdry b 0} := by
          rw [h1, Finset.pair_comm]
        have hlhs : (if j = M.bdry b 0 then ⟪φ (M.bdry b 1), M.bdryNormal b⟫ else 0) +
            (if j = M.bdry b 1 then ⟪φ (M.bdry b 0), M.bdryNormal b⟫ else 0) =
            ⟪φ (M.bdry b 0), M.bdryNormal b⟫ := by
          simp only [h1, (M.bdry_ne b).symm, ↓reduceIte, zero_add]
        rw [hlhs]; simp_rw [hpair, inner_ite_zero_right]
        exact (sum_erase_pair_eq hne0 (fun w ↦ ⟪φ w, M.bdryNormal b⟫)).symm
      · simp only [h0, h1, ↓reduceIte, add_zero]; symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hneq : ({M.bdry b 0, M.bdry b 1} : Finset V) ≠ {j, w} := fun hpair ↦ by
          have hm : j ∈ ({M.bdry b 0, M.bdry b 1} : Finset V) := by
            rw [hpair]; exact Finset.mem_insert_self j {w}
          rcases Finset.mem_insert.mp hm with hm0 | hm1
          · exact h0 hm0
          · exact h1 (Finset.mem_singleton.mp hm1)
        simp only [hneq, ↓reduceIte, inner_zero_right]
  have hconf : ∀ w ∈ Finset.univ.erase j,
      (∑ b : B, if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, w} then M.bdryNormal b else 0) =
      ∑ e : E, ∑ r : Fin 3,
        if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, w} then
          faceNormal2D (M.elemCoords e) r else 0 := fun w hw ↦ by
    simp_rw [bdryNormal_def, elemCoords_def]
    exact (M.conforming j w (Finset.mem_erase.mp hw).1.symm).symm
  have hswap :
      (∑ w ∈ Finset.univ.erase j, ⟪φ w, ∑ b : B,
        if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, w} then M.bdryNormal b else 0⟫) =
      ∑ e : E, ∑ r : Fin 3, ∑ w ∈ Finset.univ.erase j,
        ⟪φ w, if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, w} then
          faceNormal2D (M.elemCoords e) r else 0⟫ :=
    calc _ = ∑ w ∈ Finset.univ.erase j, ⟪φ w, ∑ e : E, ∑ r : Fin 3,
            if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, w} then
              faceNormal2D (M.elemCoords e) r else 0⟫ :=
            Finset.sum_congr rfl fun w hw ↦ by rw [hconf w hw]
      _ = _ := by
            simp_rw [inner_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hbdry, hswap]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hex : ∃ a₀ : Fin 3, M.elem e a₀ = j
  · rcases hex with ⟨a₀, ha₀⟩
    rw [M.sum_elem_ite_eq_single e ha₀]
    have huniv : (Finset.univ : Finset (Fin 3)) = {a₀, a₀ + 1, a₀ + 2} := by
      fin_cases a₀ <;> decide
    have hnotmem : a₀ ∉ ({a₀ + 1, a₀ + 2} : Finset (Fin 3)) := by fin_cases a₀ <;> decide
    have h0 : (∑ w ∈ Finset.univ.erase j,
        ⟪φ w, if ({M.elem e (a₀ + 1), M.elem e (a₀ + 2)} : Finset V) = {j, w} then
          faceNormal2D (M.elemCoords e) a₀ else 0⟫) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        have hneq : ({M.elem e (a₀ + 1), M.elem e (a₀ + 2)} : Finset V) ≠ {j, w} := fun hp ↦ by
          have hm : j ∈ ({M.elem e (a₀ + 1), M.elem e (a₀ + 2)} : Finset V) := by
            rw [hp]; exact Finset.mem_insert_self j {w}
          rcases Finset.mem_insert.mp hm with hm1 | hm2
          · exact fin3_ne_add_one a₀ (M.elem_injective e (ha₀.trans hm1))
          · exact fin3_ne_add_two a₀
              (M.elem_injective e (ha₀.trans (Finset.mem_singleton.mp hm2)))
        simp only [hneq, ↓reduceIte, inner_zero_right]
    have h1 := M.elem_erase_pair_eq e ha₀ (fin3_ne_add_two a₀).symm
      (by fin_cases a₀ <;> decide : ({a₀ + 1 + 1, a₀ + 1 + 2} : Finset (Fin 3)) = {a₀, a₀ + 2})
      φ (faceNormal2D (M.elemCoords e) (a₀ + 1))
    have h2 := M.elem_erase_pair_eq e ha₀ (fin3_ne_add_one a₀).symm
      (by fin_cases a₀ <;> decide : ({a₀ + 2 + 1, a₀ + 2 + 2} : Finset (Fin 3)) = {a₀, a₀ + 1})
      φ (faceNormal2D (M.elemCoords e) (a₀ + 2))
    rw [huniv, Finset.sum_insert hnotmem, Finset.sum_pair (fin3_add_one_ne_add_two a₀),
      h0, h1, h2, zero_add, add_comm]
  · push Not at hex
    have hrhs : (∑ a : Fin 3, if M.elem e a = j then
        ⟪φ (M.elem e (a + 1)), faceNormal2D (M.elemCoords e) (a + 2)⟫ +
          ⟪φ (M.elem e (a + 2)), faceNormal2D (M.elemCoords e) (a + 1)⟫ else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp only [hex a, ↓reduceIte]
    rw [hrhs]; refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    have hneq : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) ≠ {j, w} := fun hpair ↦ by
      have hm : j ∈ ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) := by
        rw [hpair]; exact Finset.mem_insert_self j {w}
      rcases Finset.mem_insert.mp hm with hm1 | hm2
      · exact hex (r + 1) hm1.symm
      · exact hex (r + 2) (Finset.mem_singleton.mp hm2).symm
    simp only [hneq, ↓reduceIte, inner_zero_right]

/-! ### 4. Main Assembly, Closure, Dual-Area, and Flux-Exactness Theorems -/

/-- **Orientation independence of the 2D boundary correction**: reversing `(j, k)` leaves
`lumpedNormalBoundary` unchanged. -/
theorem lumpedNormalBoundary_symm (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalBoundary k j = M.lumpedNormalBoundary j k := by
  simp only [lumpedNormalBoundary_def, Finset.pair_comm k j]

/-- **Antisymmetry of the traditional lumped directed-area vector**:
$\mathbf{n}_{kj}^{\mathrm{trad}} = -\mathbf{n}_{jk}^{\mathrm{trad}}$. -/
theorem lumpedNormalTrad_rev (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalTrad k j = -M.lumpedNormalTrad j k := by
  simp only [lumpedNormalTrad_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : M.elem e a = j ∧ M.elem e c = k
  · simp only [h.1, h.2, and_self, ↓reduceIte]; exact dualFaceNormal2D_rev (M.elemCoords e) a c
  · have hswap : ¬(M.elem e c = k ∧ M.elem e a = j) := fun ⟨hc, ha⟩ ↦ h ⟨ha, hc⟩
    simp only [h, hswap, ↓reduceIte, neg_zero]

/-- **Face-only equivalence for 2D lumped directed-area vectors**: for every distinct ordered pair
`(j, k)` on a conforming triangular mesh,
$$\mathbf{n}_{jk}^{\mathrm{trad}} = \frac{1}{3}\sum_{E \ni \{j, k\}} \mathbf{n}_j^E
  + \frac{1}{6}\sum_{B \ni \{j, k\}} \mathbf{n}_B = \mathbf{n}_{jk}^{\mathrm{eff}}.$$ -/
theorem lumpedNormalTrad_eq_eff (M : TriangularMesh2D V E B) {j k : V} (hjk : j ≠ k) :
    M.lumpedNormalTrad j k = M.lumpedNormalEff j k := by
  have hlocal : ∀ e : E,
      (∑ a : Fin 3, ∑ c : Fin 3,
        if M.elem e a = j ∧ M.elem e c = k then dualFaceNormal2D (M.elemCoords e) a c else 0) =
      ((3 : ℝ)⁻¹) • (∑ a : Fin 3, ∑ c : Fin 3,
        if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then faceNormal2D (M.elemCoords e) a else 0) +
      ((6 : ℝ)⁻¹) • (∑ r : Fin 3,
        if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, k} then
          faceNormal2D (M.elemCoords e) r else 0) := fun e ↦ by
    by_cases hex : ∃ a c : Fin 3, M.elem e a = j ∧ M.elem e c = k
    · rcases hex with ⟨a₀, c₀, ha₀, hc₀⟩
      have hac₀ : a₀ ≠ c₀ := fun h ↦ hjk (ha₀.symm.trans ((congrArg (M.elem e) h).trans hc₀))
      obtain ⟨r₀, hr₀a, hr₀c, hall⟩ := third_vertex_unique_fin3 hac₀
      have hlhs := M.sum_elem_pair_ite_eq_single e ha₀ hc₀
        (fun a c ↦ dualFaceNormal2D (M.elemCoords e) a c)
      have hrhs1 : (∑ a : Fin 3, ∑ c : Fin 3,
          if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
            faceNormal2D (M.elemCoords e) a else 0) = faceNormal2D (M.elemCoords e) a₀ := by
        simpa only [← and_assoc, ite_and, hac₀, ne_eq, not_false_eq_true, ↓reduceIte] using
          M.sum_elem_pair_ite_eq_single e ha₀ hc₀
            (fun a c ↦ if a ≠ c then faceNormal2D (M.elemCoords e) a else 0)
      have hrhs2 : (∑ r : Fin 3,
          if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, k} then
            faceNormal2D (M.elemCoords e) r else 0) = faceNormal2D (M.elemCoords e) r₀ := by
        rw [Finset.sum_eq_single r₀]
        · have hcond : ({M.elem e (r₀ + 1), M.elem e (r₀ + 2)} : Finset V) = {j, k} :=
            (M.pair_opposite_eq_iff_2d e hjk r₀).mpr
              ⟨a₀, c₀, ha₀, hc₀, hr₀a.symm, hr₀c.symm, hac₀⟩
          simp only [hcond, ↓reduceIte]
        · intro r _ hr
          have hnot : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) ≠ {j, k} := fun h ↦ by
            rcases (M.pair_opposite_eq_iff_2d e hjk r).mp h with ⟨a, c, ha, hc, har, hcr, _⟩
            have ha' : a = a₀ := M.elem_injective e (ha.trans ha₀.symm)
            have hc' : c = c₀ := M.elem_injective e (hc.trans hc₀.symm)
            rcases hall r with rfl | rfl | rfl
            · exact har ha'
            · exact hcr hc'
            · exact hr rfl
          simp only [hnot, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      rw [hlhs, hrhs1, hrhs2,
        dualFaceNormal2D_eq_faceNormal2D (M.elemCoords e) hac₀ hr₀a.symm hr₀c.symm,
        smul_add, smul_smul]; norm_num
    · push Not at hex
      have hlhs : (∑ a : Fin 3, ∑ c : Fin 3,
          if M.elem e a = j ∧ M.elem e c = k then
            dualFaceNormal2D (M.elemCoords e) a c else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          simp [show ¬(M.elem e a = j ∧ M.elem e c = k) from fun ⟨h1, h2⟩ ↦ hex a c h1 h2]
      have hrhs1 : (∑ a : Fin 3, ∑ c : Fin 3,
          if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
            faceNormal2D (M.elemCoords e) a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          simp [show ¬(M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c) from
            fun ⟨h1, h2, _⟩ ↦ hex a c h1 h2]
      have hrhs2 : (∑ r : Fin 3,
          if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {j, k} then
            faceNormal2D (M.elemCoords e) r else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hnot : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) ≠ {j, k} := fun h ↦ by
            rcases (M.pair_opposite_eq_iff_2d e hjk r).mp h with ⟨a, c, ha, hc, _⟩
            exact hex a c ha hc
          simp only [hnot, ↓reduceIte]
      rw [hlhs, hrhs1, hrhs2, smul_zero, smul_zero, add_zero]
  simp_rw [lumpedNormalTrad_def, hlocal, Finset.sum_add_distrib, ← Finset.smul_sum,
    lumpedNormalEff_def, lumpedNormalInt_def, lumpedNormalBoundary_def, bdryNormal_def,
    elemCoords_def, M.conforming j k hjk]

/-- **Antisymmetry of the effective face-only lumped directed-area vector** for distinct vertices
`j ≠ k`: $\mathbf{n}_{kj}^{\mathrm{eff}} = -\mathbf{n}_{jk}^{\mathrm{eff}}$. -/
theorem lumpedNormalEff_rev (M : TriangularMesh2D V E B) {j k : V} (hjk : j ≠ k) :
    M.lumpedNormalEff k j = -M.lumpedNormalEff j k := by
  rw [← M.lumpedNormalTrad_eq_eff hjk.symm, ← M.lumpedNormalTrad_eq_eff hjk, M.lumpedNormalTrad_rev]

/-- On an interior edge `(j, k)` ($j \neq k$), the boundary correction vanishes and
$\mathbf{n}_{jk}^{\mathrm{trad}} = \mathbf{n}_{jk}^{\mathrm{int}}$. -/
theorem lumpedNormalTrad_eq_int_of_interior (M : TriangularMesh2D V E B)
    {j k : V} (hjk : j ≠ k) (hint : M.IsInteriorEdge2D j k) :
    M.lumpedNormalTrad j k = M.lumpedNormalInt j k := by
  rw [M.lumpedNormalTrad_eq_eff hjk, lumpedNormalEff_def]
  have hbdry : M.lumpedNormalBoundary j k = 0 := by
    rw [lumpedNormalBoundary_def]
    have hsum : (∑ b : B,
        if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, k} then M.bdryNormal b else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp only [hint b, ↓reduceIte]
    rw [hsum, smul_zero]
  rw [hbdry, add_zero]

/-- **Global 2D node-wise metric closure**: for every node `j`, summing the lumped directed-area
vectors over all incident edges plus $\frac{1}{2}\mathbf{n}_B$ for every boundary edge incident to
`j` yields zero:
$$\sum_{k \in V} \mathbf{n}_{jk}^{\mathrm{trad}} + \frac{1}{2}\sum_{B \ni j} \mathbf{n}_B = 0.$$ -/
theorem sum_lumpedNormal_add_boundary_eq_zero (M : TriangularMesh2D V E B) (j : V) :
    (∑ k : V, M.lumpedNormalTrad j k) +
      ((2 : ℝ)⁻¹) • (∑ b : B, if j = M.bdry b 0 ∨ j = M.bdry b 1 then M.bdryNormal b else 0) =
      0 := by
  ext c; rw [PiLp.zero_apply, ← inner_single_one_fin2 c]
  let ec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single c 1
  have hbdry_split :
      ⟪ec, ((2 : ℝ)⁻¹) •
        ∑ b : B, if j = M.bdry b 0 ∨ j = M.bdry b 1 then M.bdryNormal b else 0⟫ =
      ∑ b : B, ((if j = M.bdry b 0 then ⟪((2 : ℝ)⁻¹) • ec, M.bdryNormal b⟫ else 0) +
        (if j = M.bdry b 1 then ⟪((2 : ℝ)⁻¹) • ec, M.bdryNormal b⟫ else 0)) := by
    rw [inner_smul_right, ← real_inner_smul_left, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h0 : j = M.bdry b 0
    · simp only [h0, M.bdry_ne b, true_or, ↓reduceIte, add_zero]
    · by_cases h1 : j = M.bdry b 1
      · simp only [h1, (M.bdry_ne b).symm, or_true, ↓reduceIte, zero_add]
      · simp only [h0, h1, or_self, ↓reduceIte, inner_zero_right, add_zero]
  rw [inner_add_right, inner_sum, M.sum_inner_lumpedNormalTrad_eq_sum_elem j (fun _ ↦ ec),
    hbdry_split, M.sum_bdry_inner_eq_sum_elem_faceNormal j (fun _ ↦ ((2 : ℝ)⁻¹) • ec),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte]
    have hnode := congrArg (fun v ↦ ⟪ec, v⟫) (dualFaceNormal2D_node_closure (M.elemCoords e)
      (fin3_ne_add_one a) (fin3_ne_add_two a) (fin3_add_one_ne_add_two a))
    simp only [inner_add_right, inner_smul_right, real_inner_smul_left, inner_zero_right] at hnode ⊢
    linarith
  · simp only [ha, ↓reduceIte, add_zero]

/-- At an interior node `j` of a conforming 2D triangular mesh, the lumped directed-area vectors
incident to `j` sum to zero: $\sum_{k \in V} \mathbf{n}_{jk}^{\mathrm{trad}} = 0$. -/
theorem sum_lumpedNormal_eq_zero_of_interior (M : TriangularMesh2D V E B)
    {j : V} (hint : M.IsInteriorNode j) :
    ∑ k : V, M.lumpedNormalTrad j k = 0 := by
  have hclosure := M.sum_lumpedNormal_add_boundary_eq_zero j
  have hbdry : (∑ b : B, if j = M.bdry b 0 ∨ j = M.bdry b 1 then M.bdryNormal b else 0) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp only [(hint b).1, (hint b).2, or_self, ↓reduceIte]
  rw [hbdry, smul_zero, add_zero] at hclosure; exact hclosure

/-- **Equivalence of edge-based and element-based 2D median-dual areas**: for every vertex `j`
(interior or boundary), $V_j^{\mathrm{edge}} = V_j^{\mathrm{elm}}$. -/
theorem dualVolumeEdge_eq_elm (M : TriangularMesh2D V E B) (j : V) :
    M.dualVolumeEdge j = M.dualVolumeElm j := by
  rw [dualVolumeEdge_def, dualVolumeElm_def,
    M.sum_inner_lumpedNormalTrad_eq_sum_elem j (fun k ↦ M.coord k - M.coord j),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte, elemArea_def]
    simpa only [elemCoords_apply, ha] using dualVolume2D_eq_one_third_signedArea2D (M.elemCoords e)
      (fin3_ne_add_one a) (fin3_ne_add_two a) (fin3_add_one_ne_add_two a)
  · simp only [ha, ↓reduceIte, mul_zero]

/-- **Global 2D median-dual area conservation**: the sum of all nodal median-dual areas equals the
total signed area of the mesh, $\sum_{j \in V} V_j^{\mathrm{edge}} = \sum_{E} V_E$. -/
theorem sum_dualVolumeEdge_eq_totalArea (M : TriangularMesh2D V E B) :
    ∑ j : V, M.dualVolumeEdge j = ∑ e : E, M.elemArea e := by
  simp_rw [M.dualVolumeEdge_eq_elm, dualVolumeElm_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ e : E,
      (∑ j : V, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0) = 3 * M.elemArea e :=
    fun e ↦ by
      rw [Finset.sum_comm]
      calc ∑ a : Fin 3, ∑ j : V, (if M.elem e a = j then M.elemArea e else 0)
          = ∑ _a : Fin 3, M.elemArea e := Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_ite_eq Finset.univ (M.elem e a)]
              simp only [Finset.mem_univ, ↓reduceIte]
        _ = 3 * M.elemArea e := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  simp_rw [hinner, ← Finset.mul_sum]; ring

/-- **Exact 2D affine-flux divergence at all nodes (boundary-closed)**: for every node `j`
(interior or boundary) and every affine flux field $F(x) = F_0 + A x$, the edge-midpoint flux
balance closed with the asymmetric linear boundary quadrature `bdryLinearQuadFlux` equals
$(\mathrm{tr}\,A)\, V_j^{\mathrm{edge}}$. -/
theorem closedFluxBalance_affine_eq_trace_mul_dualVolume (M : TriangularMesh2D V E B)
    (F₀ : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (j : V) :
    (∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫) +
      M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j =
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) * M.dualVolumeEdge j := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ F₀ + A x
  have hbdry_rew : M.bdryLinearQuadFlux F j = ∑ b : B,
      ((if j = M.bdry b 0 then ⟪((2 : ℝ)⁻¹) •
          ((5 / 6 : ℝ) • F (M.coord j) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 1))),
          M.bdryNormal b⟫ else 0) +
       (if j = M.bdry b 1 then ⟪((2 : ℝ)⁻¹) •
          ((5 / 6 : ℝ) • F (M.coord j) + (1 / 6 : ℝ) • F (M.coord (M.bdry b 0))),
          M.bdryNormal b⟫ else 0)) := by
    rw [bdryLinearQuadFlux_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1 <;> split_ifs with h <;> first
      | rfl
      | rw [← h, inner_smul_right, real_inner_smul_left]
  rw [M.sum_inner_lumpedNormalTrad_eq_sum_elem j
      (fun k ↦ ((2 : ℝ)⁻¹) • (F (M.coord j) + F (M.coord k))),
    hbdry_rew, M.sum_bdry_inner_eq_sum_elem_faceNormal j
      (fun w ↦ ((2 : ℝ)⁻¹) • ((5 / 6 : ℝ) • F (M.coord j) + (1 / 6 : ℝ) • F (M.coord w))),
    ← Finset.sum_add_distrib, M.dualVolumeEdge_eq_elm j, dualVolumeElm_def]
  have hrhs_rew :
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) *
        (((3 : ℝ)⁻¹) * ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0) =
      ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then
        ((3 : ℝ)⁻¹) * (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) *
          M.elemArea e else 0 := by
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
  rw [hrhs_rew]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte, elemArea_def]
    have hloc := local_closed_affine_flux_2D (M.elemCoords e) F₀ A
      (fin3_ne_add_one a) (fin3_ne_add_two a) (fin3_add_one_ne_add_two a)
    simp only [F, elemCoords_apply, ha, inner_smul_right, real_inner_smul_left] at hloc ⊢; linarith
  · simp only [ha, ↓reduceIte, add_zero]

/-- **Exactness of the 2D edge-based midpoint discretization for affine fluxes at interior nodes**:
at every interior node `j` and for every affine flux field $F(x) = F_0 + A x$, the interior
edge-midpoint flux balance alone equals $(\mathrm{tr}\,A)\, V_j^{\mathrm{edge}}$. -/
theorem midpointFluxBalance_affine_eq_trace_mul_dualVolume (M : TriangularMesh2D V E B)
    (F₀ : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {j : V} (hint : M.IsInteriorNode j) :
    ∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫ =
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1) * M.dualVolumeEdge j := by
  have hclosed := M.closedFluxBalance_affine_eq_trace_mul_dualVolume F₀ A j
  rw [M.bdryLinearQuadFlux_eq_zero_of_interior (fun x ↦ F₀ + A x) hint, add_zero] at hclosed
  exact hclosed

/-! ### 5. Double-Cone 3D Suspension Bridge to `TetrahedralMesh3D` -/

private noncomputable def embed2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, 0]

private noncomputable def apex3D (s : Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, if s then (1 : ℝ) else (-1 : ℝ)]

private noncomputable def liftNormal3D (u : EuclideanSpace ℝ (Fin 2)) (s : Bool) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun n :=
    WithLp.toLp 2
      ![n 0 / 2, n 1 / 2, (if s then (1 : ℝ) else (-1 : ℝ)) * (u 0 * n 0 + u 1 * n 1) / 2]
  map_add' m n := by
    ext c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  map_smul' r n := by
    ext c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RingHom.id_apply, smul_eq_mul] <;> ring

private lemma triNormal3D_embed2D_apex_true (a b u : EuclideanSpace ℝ (Fin 2))
    (hu : u = a ∨ u = b) :
    triNormal3D (embed2D a) (embed2D b) (apex3D true) = liftNormal3D u true (edgeNormal2D a b) := by
  rcases hu with rfl | rfl <;>
    (ext c; fin_cases c <;>
      simp [embed2D, apex3D, liftNormal3D, triNormal3D_apply_zero, triNormal3D_apply_one,
        triNormal3D_apply_two, edgeNormal2D_apply_zero, edgeNormal2D_apply_one]) <;> ring

private lemma triNormal3D_embed2D_apex_false (a b u : EuclideanSpace ℝ (Fin 2))
    (hu : u = a ∨ u = b) :
    triNormal3D (embed2D b) (embed2D a) (apex3D false) =
      liftNormal3D u false (edgeNormal2D a b) := by
  rcases hu with rfl | rfl <;>
    (ext c; fin_cases c <;>
      simp [embed2D, apex3D, liftNormal3D, triNormal3D_apply_zero, triNormal3D_apply_one,
        triNormal3D_apply_two, edgeNormal2D_apply_zero, edgeNormal2D_apply_one]) <;> ring

omit [Fintype V] in
private lemma sum_fin3_pair_eq_mem_left {u w a b : V} (h : ({a, b} : Finset V) = {u, w}) :
    u = a ∨ u = b := by
  have hu : u ∈ ({a, b} : Finset V) := h.symm ▸ Finset.mem_insert_self u {w}
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu

omit [Fintype V] in
private lemma suspension_face_eq_iff {u w a b : V} {s s₀ : Bool} :
    (({Sum.inl a, Sum.inl b, Sum.inr s} : Finset (V ⊕ Bool)) =
        {Sum.inl u, Sum.inl w, Sum.inr s₀}) ↔
      s = s₀ ∧ ({a, b} : Finset V) = {u, w} := by
  constructor
  · intro h
    have hs : Sum.inr s ∈ ({Sum.inl u, Sum.inl w, Sum.inr s₀} : Finset (V ⊕ Bool)) :=
      h ▸ by simp
    have hss : s = s₀ := by simpa using hs
    subst hss
    refine ⟨rfl, ?_⟩
    ext x
    have hx : Sum.inl x ∈ ({Sum.inl a, Sum.inl b, Sum.inr s} : Finset (V ⊕ Bool)) ↔
        Sum.inl x ∈ ({Sum.inl u, Sum.inl w, Sum.inr s} : Finset (V ⊕ Bool)) := by rw [h]
    simpa using hx
  · rintro ⟨rfl, hab⟩
    ext x
    rcases x with v | t
    · have hv : v ∈ ({a, b} : Finset V) ↔ v ∈ ({u, w} : Finset V) := by rw [hab]
      simpa using hv
    · simp

private def suspFlipIdx : Fin 3 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private def suspElem (M : TriangularMesh2D V E B) (es : E × Bool) : Fin 4 → V ⊕ Bool :=
  match es.2 with
  | true => ![Sum.inl (M.elem es.1 0), Sum.inl (M.elem es.1 1), Sum.inl (M.elem es.1 2),
      Sum.inr true]
  | false => ![Sum.inl (M.elem es.1 0), Sum.inl (M.elem es.1 2), Sum.inl (M.elem es.1 1),
      Sum.inr false]

private def suspBdry (M : TriangularMesh2D V E B) (bs : B × Bool) : Fin 3 → V ⊕ Bool :=
  match bs.2 with
  | true => ![Sum.inl (M.bdry bs.1 0), Sum.inl (M.bdry bs.1 1), Sum.inr true]
  | false => ![Sum.inl (M.bdry bs.1 1), Sum.inl (M.bdry bs.1 0), Sum.inr false]

private noncomputable def suspCoord (M : TriangularMesh2D V E B) :
    V ⊕ Bool → EuclideanSpace ℝ (Fin 3)
  | Sum.inl v => embed2D (M.coord v)
  | Sum.inr s => apex3D s

private lemma suspElem_injective (M : TriangularMesh2D V E B) (es : E × Bool) :
    Function.Injective (suspElem M es) := by
  rcases es with ⟨e, s⟩
  intro i j hij
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp only [suspElem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Sum.inl.injEq, reduceCtorEq] at hij ⊢
  all_goals exact absurd (M.elem_injective e hij) (by decide)

private lemma suspBdry_injective (M : TriangularMesh2D V E B) (bs : B × Bool) :
    Function.Injective (suspBdry M bs) := by
  rcases bs with ⟨b, s⟩
  intro i j hij
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp only [suspBdry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Sum.inl.injEq, reduceCtorEq] at hij ⊢
  all_goals first | exact absurd hij (M.bdry_ne b) | exact absurd hij.symm (M.bdry_ne b)

private lemma suspElem_opp_eq_base (M : TriangularMesh2D V E B) (e : E) (s : Bool) :
    (oppositeFaceIndices3D 3).image (suspElem M (e, s)) =
      {Sum.inl (M.elem e 0), Sum.inl (M.elem e 1), Sum.inl (M.elem e 2)} := by
  cases s <;>
    (ext x; simp [suspElem, Fin.exists_fin_succ]; tauto)

private lemma suspElem_opp_true_side (M : TriangularMesh2D V E B) (e : E) (r : Fin 3) :
    (oppositeFaceIndices3D r.castSucc).image (suspElem M (e, true)) =
      {Sum.inl (M.elem e (r + 1)), Sum.inl (M.elem e (r + 2)), Sum.inr true} := by
  fin_cases r <;>
    (ext x; simp [suspElem, Fin.exists_fin_succ]; tauto)

private lemma suspElem_opp_false_side (M : TriangularMesh2D V E B) (e : E) (r : Fin 3) :
    (oppositeFaceIndices3D (suspFlipIdx r)).image (suspElem M (e, false)) =
      {Sum.inl (M.elem e (r + 1)), Sum.inl (M.elem e (r + 2)), Sum.inr false} := by
  fin_cases r <;>
    (ext x; simp [suspFlipIdx, suspElem, Fin.exists_fin_succ]; tauto)

private lemma susp_faceNormal_base_cancel (M : TriangularMesh2D V E B) (e : E) :
    faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, true) a)) 3 +
      faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) 3 = 0 := by
  simp only [faceNormal3D_three, suspElem, suspCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [triNormal3D_swap_snd, neg_add_cancel]

private lemma susp_faceNormal_true_side (M : TriangularMesh2D V E B) (e : E) (r : Fin 3)
    {u w : V} (hpair : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w}) :
    faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, true) a)) r.castSucc =
      liftNormal3D (M.coord u) true (faceNormal2D (M.elemCoords e) r) := by
  have hu : M.coord u = M.coord (M.elem e (r + 1)) ∨ M.coord u = M.coord (M.elem e (r + 2)) :=
    (sum_fin3_pair_eq_mem_left hpair).imp (congrArg M.coord) (congrArg M.coord)
  fin_cases r
  · simp only [Fin.zero_eta, Fin.castSucc_zero, faceNormal3D_zero, suspElem, suspCoord,
      Matrix.cons_val_one, Matrix.cons_val, faceNormal2D_zero, elemCoords_apply]
    exact triNormal3D_embed2D_apex_true _ _ _ (by simpa using hu)
  · simp only [Fin.mk_one, Fin.castSucc_one, faceNormal3D_one, suspElem, suspCoord,
      Matrix.cons_val_zero, Matrix.cons_val, faceNormal2D_one, elemCoords_apply]
    rw [triNormal3D_cyclic]
    exact triNormal3D_embed2D_apex_true _ _ _ (by simpa using hu)
  · change faceNormal3D _ 2 = liftNormal3D (M.coord u) true (faceNormal2D (M.elemCoords e) 2)
    simp only [faceNormal3D_two, suspElem, suspCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, faceNormal2D_two, elemCoords_apply]
    exact triNormal3D_embed2D_apex_true _ _ _ (by simpa using hu)

private lemma susp_faceNormal_false_side (M : TriangularMesh2D V E B) (e : E) (r : Fin 3)
    {u w : V} (hpair : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w}) :
    faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) (suspFlipIdx r) =
      liftNormal3D (M.coord u) false (faceNormal2D (M.elemCoords e) r) := by
  have hu : M.coord u = M.coord (M.elem e (r + 1)) ∨ M.coord u = M.coord (M.elem e (r + 2)) :=
    (sum_fin3_pair_eq_mem_left hpair).imp (congrArg M.coord) (congrArg M.coord)
  fin_cases r
  · simp only [Fin.zero_eta, suspFlipIdx, faceNormal3D_zero, suspElem, suspCoord,
      Matrix.cons_val_one, Matrix.cons_val, faceNormal2D_zero, elemCoords_apply]
    exact triNormal3D_embed2D_apex_false _ _ _ (by simpa using hu)
  · simp only [Fin.mk_one, suspFlipIdx, faceNormal3D_two, suspElem, suspCoord,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, faceNormal2D_one,
      elemCoords_apply]
    exact triNormal3D_embed2D_apex_false _ _ _ (by simpa using hu)
  · simp only [Fin.reduceFinMk, suspFlipIdx, faceNormal3D_one, suspElem, suspCoord,
      Matrix.cons_val_zero, Matrix.cons_val, faceNormal2D_two, elemCoords_apply]
    rw [triNormal3D_cyclic]
    exact triNormal3D_embed2D_apex_false _ _ _ (by simpa using hu)

private lemma susp_conforming_of_apex (M : TriangularMesh2D V E B) {u w : V} (huw : u ≠ w)
    (s₀ : Bool) :
    (∑ es : E × Bool, ∑ i : Fin 4,
      if (oppositeFaceIndices3D i).image (suspElem M es) =
          ({Sum.inl u, Sum.inl w, Sum.inr s₀} : Finset (V ⊕ Bool)) then
        faceNormal3D (fun a ↦ suspCoord M (suspElem M es a)) i
      else 0) =
    ∑ bs : B × Bool,
      if ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) =
          {Sum.inl u, Sum.inl w, Sum.inr s₀} then
        triNormal3D (suspCoord M (suspBdry M bs 0)) (suspCoord M (suspBdry M bs 1))
          (suspCoord M (suspBdry M bs 2))
      else 0 := by
  have hlhs :
      (∑ es : E × Bool, ∑ i : Fin 4,
        if (oppositeFaceIndices3D i).image (suspElem M es) =
            ({Sum.inl u, Sum.inl w, Sum.inr s₀} : Finset (V ⊕ Bool)) then
          faceNormal3D (fun a ↦ suspCoord M (suspElem M es a)) i
        else 0) =
      liftNormal3D (M.coord u) s₀
        (∑ e : E, ∑ r : Fin 3,
          if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w} then
            faceNormal2D (M.elemCoords e) r
          else 0) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_sum, Fintype.sum_bool]
    cases s₀
    · have htrue : (∑ i : Fin 4,
          if (oppositeFaceIndices3D i).image (suspElem M (e, true)) =
              ({Sum.inl u, Sum.inl w, Sum.inr false} : Finset (V ⊕ Bool)) then
            faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, true) a)) i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (oppositeFaceIndices3D i).image (suspElem M (e, true)) ≠
            {Sum.inl u, Sum.inl w, Sum.inr false} := fun h ↦ by
          have hmem : Sum.inr false ∈ (oppositeFaceIndices3D i).image (suspElem M (e, true)) :=
            h ▸ by simp
          rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          fin_cases k <;> simp [suspElem] at hk
        simp [hne]
      rw [htrue, zero_add, Fin.sum_univ_four, Fin.sum_univ_three]
      have h3 : (oppositeFaceIndices3D 3).image (suspElem M (e, false)) ≠
          {Sum.inl u, Sum.inl w, Sum.inr false} := fun h ↦ by
        rw [suspElem_opp_eq_base] at h
        have hmem : Sum.inr false ∈
            ({Sum.inl (M.elem e 0), Sum.inl (M.elem e 1), Sum.inl (M.elem e 2)} :
              Finset (V ⊕ Bool)) := h ▸ by simp
        simp at hmem
      simp only [h3, ↓reduceIte, add_zero]
      have hterm : ∀ r : Fin 3,
          (if (oppositeFaceIndices3D (suspFlipIdx r)).image (suspElem M (e, false)) =
              ({Sum.inl u, Sum.inl w, Sum.inr false} : Finset (V ⊕ Bool)) then
            faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) (suspFlipIdx r) else 0) =
          liftNormal3D (M.coord u) false
            (if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w} then
              faceNormal2D (M.elemCoords e) r else 0) := fun r ↦ by
        simp only [suspElem_opp_false_side, suspension_face_eq_iff]
        by_cases hp : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w}
        · simp only [true_and, hp, ↓reduceIte]
          exact susp_faceNormal_false_side M e r hp
        · simp only [true_and, hp, ↓reduceIte, map_zero]
      have h0 : (if (oppositeFaceIndices3D 0).image (suspElem M (e, false)) =
            ({Sum.inl u, Sum.inl w, Sum.inr false} : Finset (V ⊕ Bool)) then
          faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) 0 else 0) = _ := hterm 0
      have h1 : (if (oppositeFaceIndices3D 2).image (suspElem M (e, false)) =
            ({Sum.inl u, Sum.inl w, Sum.inr false} : Finset (V ⊕ Bool)) then
          faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) 2 else 0) = _ := hterm 1
      have h2 : (if (oppositeFaceIndices3D 1).image (suspElem M (e, false)) =
            ({Sum.inl u, Sum.inl w, Sum.inr false} : Finset (V ⊕ Bool)) then
          faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) 1 else 0) = _ := hterm 2
      rw [h0, h1, h2]; abel
    · have hfalse : (∑ i : Fin 4,
          if (oppositeFaceIndices3D i).image (suspElem M (e, false)) =
              ({Sum.inl u, Sum.inl w, Sum.inr true} : Finset (V ⊕ Bool)) then
            faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, false) a)) i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (oppositeFaceIndices3D i).image (suspElem M (e, false)) ≠
            {Sum.inl u, Sum.inl w, Sum.inr true} := fun h ↦ by
          have hmem : Sum.inr true ∈ (oppositeFaceIndices3D i).image (suspElem M (e, false)) :=
            h ▸ by simp
          rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          fin_cases k <;> simp [suspElem] at hk
        simp [hne]
      rw [hfalse, add_zero, Fin.sum_univ_four, Fin.sum_univ_three]
      have h3 : (oppositeFaceIndices3D 3).image (suspElem M (e, true)) ≠
          {Sum.inl u, Sum.inl w, Sum.inr true} := fun h ↦ by
        rw [suspElem_opp_eq_base] at h
        have hmem : Sum.inr true ∈
            ({Sum.inl (M.elem e 0), Sum.inl (M.elem e 1), Sum.inl (M.elem e 2)} :
              Finset (V ⊕ Bool)) := h ▸ by simp
        simp at hmem
      simp only [h3, ↓reduceIte, add_zero]
      have hterm : ∀ r : Fin 3,
          (if (oppositeFaceIndices3D r.castSucc).image (suspElem M (e, true)) =
              ({Sum.inl u, Sum.inl w, Sum.inr true} : Finset (V ⊕ Bool)) then
            faceNormal3D (fun a ↦ suspCoord M (suspElem M (e, true) a)) r.castSucc else 0) =
          liftNormal3D (M.coord u) true
            (if ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w} then
              faceNormal2D (M.elemCoords e) r else 0) := fun r ↦ by
        simp only [suspElem_opp_true_side, suspension_face_eq_iff]
        by_cases hp : ({M.elem e (r + 1), M.elem e (r + 2)} : Finset V) = {u, w}
        · simp only [true_and, hp, ↓reduceIte]
          exact susp_faceNormal_true_side M e r hp
        · simp only [true_and, hp, ↓reduceIte, map_zero]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hterm 0) (hterm 1)) (hterm 2)
  have hrhs :
      (∑ bs : B × Bool,
        if ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) =
            {Sum.inl u, Sum.inl w, Sum.inr s₀} then
          triNormal3D (suspCoord M (suspBdry M bs 0)) (suspCoord M (suspBdry M bs 1))
            (suspCoord M (suspBdry M bs 2))
        else 0) =
      liftNormal3D (M.coord u) s₀
        (∑ b : B,
          if ({M.bdry b 0, M.bdry b 1} : Finset V) = {u, w} then
            edgeNormal2D (M.coord (M.bdry b 0)) (M.coord (M.bdry b 1))
          else 0) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_bool]
    cases s₀
    · simp only [suspBdry, suspCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        suspension_face_eq_iff, Finset.pair_comm (M.bdry b 1)]
      by_cases hp : ({M.bdry b 0, M.bdry b 1} : Finset V) = {u, w}
      · simp only [Bool.true_eq_false, false_and, ↓reduceIte, true_and, hp, zero_add]
        exact triNormal3D_embed2D_apex_false _ _ _
          ((sum_fin3_pair_eq_mem_left hp).imp (congrArg M.coord) (congrArg M.coord))
      · simp [hp]
    · simp only [suspBdry, suspCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        suspension_face_eq_iff, Finset.pair_comm (M.bdry b 1)]
      by_cases hp : ({M.bdry b 0, M.bdry b 1} : Finset V) = {u, w}
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and, hp, add_zero]
        exact triNormal3D_embed2D_apex_true _ _ _
          ((sum_fin3_pair_eq_mem_left hp).imp (congrArg M.coord) (congrArg M.coord))
      · simp [hp]
  rw [hlhs, hrhs]
  exact congrArg (liftNormal3D (M.coord u) s₀) (M.conforming u w huw)

/-- **Double-cone (bipyramid) 3D suspension of a conforming 2D triangular mesh**: embeds `M` into
the plane $z = 0$ of $\mathbb{R}^3$ and cones every triangle $e \in E$ to the north and south
apexes $(0, 0, \pm 1)$ (`Sum.inr true` and `Sum.inr false`), producing a conforming oriented
`TetrahedralMesh3D (V ⊕ Bool) (E × Bool) (B × Bool)` whose equatorial faces cancel pairwise and
whose boundary faces are the coned 2D boundary edges. -/
noncomputable def suspension3D (M : TriangularMesh2D V E B) :
    TetrahedralMesh3D (V ⊕ Bool) (E × Bool) (B × Bool) where
  coord := suspCoord M
  elem := suspElem M
  elem_injective := suspElem_injective M
  bdry := suspBdry M
  bdry_injective := suspBdry_injective M
  conforming F hcard := by
    by_cases ht : Sum.inr true ∈ F
    · by_cases hf : Sum.inr false ∈ F
      · have hlhs : (∑ es : E × Bool, ∑ i : Fin 4,
            if (oppositeFaceIndices3D i).image (suspElem M es) = F then
              faceNormal3D (fun a ↦ suspCoord M (suspElem M es a)) i else 0) = 0 := by
          refine Finset.sum_eq_zero fun es _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : (oppositeFaceIndices3D i).image (suspElem M es) ≠ F := fun h ↦ by
            rcases es with ⟨e, s⟩
            cases s
            · have hm : Sum.inr true ∈ (oppositeFaceIndices3D i).image (suspElem M (e, false)) :=
                h.symm ▸ ht
              rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
              fin_cases k <;> simp [suspElem] at hk
            · have hm : Sum.inr false ∈ (oppositeFaceIndices3D i).image (suspElem M (e, true)) :=
                h.symm ▸ hf
              rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
              fin_cases k <;> simp [suspElem] at hk
          simp [hne]
        have hrhs : (∑ bs : B × Bool,
            if ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) = F then
              triNormal3D (suspCoord M (suspBdry M bs 0)) (suspCoord M (suspBdry M bs 1))
                (suspCoord M (suspBdry M bs 2)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun bs _ ↦ ?_
          have hne : ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) ≠
              F := fun h ↦ by
            rcases bs with ⟨b, s⟩
            cases s
            · have hm : Sum.inr true ∈
                  ({suspBdry M (b, false) 0, suspBdry M (b, false) 1,
                    suspBdry M (b, false) 2} : Finset (V ⊕ Bool)) := h.symm ▸ ht
              simp [suspBdry] at hm
            · have hm : Sum.inr false ∈
                  ({suspBdry M (b, true) 0, suspBdry M (b, true) 1,
                    suspBdry M (b, true) 2} : Finset (V ⊕ Bool)) := h.symm ▸ hf
              simp [suspBdry] at hm
          simp [hne]
        rw [hlhs, hrhs]
      · have herase_card : (F.erase (Sum.inr true)).card = 2 := by
          rw [Finset.card_erase_of_mem ht, hcard]
        rcases Finset.card_eq_two.mp herase_card with ⟨x, y, hxy, hxy_eq⟩
        have hx_in : x ∈ F.erase (Sum.inr true) := hxy_eq ▸ Finset.mem_insert_self x {y}
        have hy_in : y ∈ F.erase (Sum.inr true) :=
          hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        rcases x with u | sx
        · rcases y with w | sy
          · have huw : u ≠ w := fun h ↦ hxy (congrArg Sum.inl h)
            have hF : F = {Sum.inl u, Sum.inl w, Sum.inr true} := by
              rw [← Finset.insert_erase ht, hxy_eq]
              ext z; simp [or_comm, or_assoc]
            rw [hF]; exact susp_conforming_of_apex M huw true
          · cases sy
            · exact absurd (Finset.mem_of_mem_erase hy_in) hf
            · exact absurd rfl (Finset.ne_of_mem_erase hy_in)
        · cases sx
          · exact absurd (Finset.mem_of_mem_erase hx_in) hf
          · exact absurd rfl (Finset.ne_of_mem_erase hx_in)
    · by_cases hf : Sum.inr false ∈ F
      · have herase_card : (F.erase (Sum.inr false)).card = 2 := by
          rw [Finset.card_erase_of_mem hf, hcard]
        rcases Finset.card_eq_two.mp herase_card with ⟨x, y, hxy, hxy_eq⟩
        have hx_in : x ∈ F.erase (Sum.inr false) := hxy_eq ▸ Finset.mem_insert_self x {y}
        have hy_in : y ∈ F.erase (Sum.inr false) :=
          hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        rcases x with u | sx
        · rcases y with w | sy
          · have huw : u ≠ w := fun h ↦ hxy (congrArg Sum.inl h)
            have hF : F = {Sum.inl u, Sum.inl w, Sum.inr false} := by
              rw [← Finset.insert_erase hf, hxy_eq]
              ext z; simp [or_comm, or_assoc]
            rw [hF]; exact susp_conforming_of_apex M huw false
          · cases sy
            · exact absurd rfl (Finset.ne_of_mem_erase hy_in)
            · exact absurd (Finset.mem_of_mem_erase hy_in) ht
        · cases sx
          · exact absurd rfl (Finset.ne_of_mem_erase hx_in)
          · exact absurd (Finset.mem_of_mem_erase hx_in) ht
      · have hlhs : (∑ es : E × Bool, ∑ i : Fin 4,
            if (oppositeFaceIndices3D i).image (suspElem M es) = F then
              faceNormal3D (fun a ↦ suspCoord M (suspElem M es a)) i else 0) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [Fintype.sum_bool]
          have hside : ∀ s : Bool, ∀ i : Fin 4, i ≠ 3 →
              (oppositeFaceIndices3D i).image (suspElem M (e, s)) ≠ F := fun s i hi h ↦ by
            have hmem : Sum.inr s ∈ (oppositeFaceIndices3D i).image (suspElem M (e, s)) :=
              Finset.mem_image.mpr ⟨3, by simp [hi.symm], by
                cases s <;> simp [suspElem]⟩
            cases s
            · exact hf (h ▸ hmem)
            · exact ht (h ▸ hmem)
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [hside true 0 (by decide), hside true 1 (by decide), hside true 2 (by decide),
            hside false 0 (by decide), hside false 1 (by decide), hside false 2 (by decide),
            ↓reduceIte, zero_add]
          rw [suspElem_opp_eq_base M e true, suspElem_opp_eq_base M e false]
          split_ifs
          · exact susp_faceNormal_base_cancel M e
          · simp
        have hrhs : (∑ bs : B × Bool,
            if ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) = F then
              triNormal3D (suspCoord M (suspBdry M bs 0)) (suspCoord M (suspBdry M bs 1))
                (suspCoord M (suspBdry M bs 2)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun bs _ ↦ ?_
          have hne : ({suspBdry M bs 0, suspBdry M bs 1, suspBdry M bs 2} : Finset (V ⊕ Bool)) ≠
              F := fun h ↦ by
            rcases bs with ⟨b, s⟩
            cases s
            · exact hf (h ▸ by simp [suspBdry])
            · exact ht (h ▸ by simp [suspBdry])
          simp [hne]
        rw [hlhs, hrhs]

/-- Each suspended tetrahedron `(e, s)` in `M.suspension3D` has signed volume equal to
$\frac{1}{3}$ of the signed area of triangle `e` (the pyramid volume formula
$\frac{1}{3}\,\mathrm{base} \times \mathrm{height}$ with height $1$). -/
theorem suspension3D_elemVolume (M : TriangularMesh2D V E B) (e : E) (s : Bool) :
    M.suspension3D.elemVolume (e, s) = M.elemArea e / 3 := by
  rw [TetrahedralMesh3D.elemVolume_def, signedVolume3D_eq_sixth_triple, elemArea_def,
    signedArea2D_def]
  cases s
  · simp only [TetrahedralMesh3D.elemCoords_apply, elemCoords_apply, suspension3D, suspCoord,
      suspElem, embed2D, apex3D, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [TetrahedralMesh3D.elemCoords_apply, elemCoords_apply, suspension3D, suspCoord,
      suspElem, embed2D, apex3D, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ↓reduceIte]
    ring

/-- An equatorial vertex `Sum.inl j` is an interior node of `M.suspension3D` if and only if `j` is
an interior node of `M`. -/
theorem suspension3D_isInteriorNode_iff (M : TriangularMesh2D V E B) (j : V) :
    M.suspension3D.IsInteriorNode (Sum.inl j) ↔ M.IsInteriorNode j := by
  rw [TetrahedralMesh3D.isInteriorNode_iff, isInteriorNode_iff]
  constructor
  · intro h b
    have hb := h (b, true)
    rw [TetrahedralMesh3D.mem_bdryVerts_iff] at hb
    simp only [suspension3D, suspBdry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Sum.inl.injEq, reduceCtorEq, or_false, not_or] at hb
    exact hb
  · intro h ⟨b, s⟩
    rw [TetrahedralMesh3D.mem_bdryVerts_iff]
    cases s <;> simp [suspension3D, suspBdry, (h b).1, (h b).2]

/-- **2D–3D interior-edge bridge**: for distinct vertices `j ≠ k`, the equatorial edge
`(Sum.inl j, Sum.inl k)` is an interior edge of `M.suspension3D`
(`TetrahedralMesh3D.IsInteriorEdge`) if and only if `(j, k)` is an interior edge of `M`
(`TriangularMesh2D.IsInteriorEdge2D`). -/
theorem suspension3D_isInteriorEdge_iff (M : TriangularMesh2D V E B) {j k : V} (hjk : j ≠ k) :
    M.suspension3D.IsInteriorEdge (Sum.inl j) (Sum.inl k) ↔ M.IsInteriorEdge2D j k := by
  rw [TetrahedralMesh3D.isInteriorEdge_iff, isInteriorEdge2D_iff_not_subset M hjk]
  constructor
  · intro h b hsub
    refine h (b, true) ?_
    intro x hx
    rw [TetrahedralMesh3D.mem_bdryVerts_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hj := hsub (Finset.mem_insert_self j {k})
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [suspension3D, suspBdry]
    · have hk := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [suspension3D, suspBdry]
  · intro h ⟨b, s⟩ hsub
    refine h b ?_
    intro x hx
    have hin : Sum.inl x ∈ M.suspension3D.bdryVerts (b, s) :=
      hsub (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
    rw [TetrahedralMesh3D.mem_bdryVerts_iff] at hin
    cases s <;> simp only [suspension3D, suspBdry, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Sum.inl.injEq, reduceCtorEq, or_false] at hin <;>
      simpa [or_comm] using hin

/-- **Diagonal distinction between 2D and 3D interior-edge predicates**: on the diagonal
`(Sum.inl j, Sum.inl j)`, `TetrahedralMesh3D.IsInteriorEdge` reduces to `M.IsInteriorNode j`
(and therefore fails at boundary nodes), whereas `M.IsInteriorEdge2D j j` always holds
(`isInteriorEdge2D_self`). -/
theorem suspension3D_isInteriorEdge_self_iff (M : TriangularMesh2D V E B) (j : V) :
    M.suspension3D.IsInteriorEdge (Sum.inl j) (Sum.inl j) ↔ M.IsInteriorNode j := by
  rw [TetrahedralMesh3D.isInteriorEdge_iff, ← suspension3D_isInteriorNode_iff,
    TetrahedralMesh3D.isInteriorNode_iff]
  simp only [Finset.pair_eq_singleton, Finset.singleton_subset_iff]

end TriangularMesh2D

end Mesh2D

end NumericalAnalysis.SimplicialDual
