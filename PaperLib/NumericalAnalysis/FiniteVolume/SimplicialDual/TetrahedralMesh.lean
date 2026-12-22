module

public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.SimplexGeometry

/-!
# Conforming Tetrahedral Meshes, Face-Only Lumped Normals, and Exact Affine-Flux Closure

Global three-dimensional theory of median-dual metrics for node-centered edge-based finite-volume
discretizations on conforming oriented tetrahedral meshes in `EuclideanSpace ℝ (Fin 3)`:

* **Local 3D affine-flux identities (`local_affine_flux_3D`, `local_closed_affine_flux_3D`)**:
  on any tetrahedron $p = (p_0, p_1, p_2, p_3)$, the edge-midpoint linear-flux sum over the three
  incident edges plus the $\frac{1}{24}$-weighted side-face pairings equals
  $\frac{1}{4}(\mathrm{tr}\,A) V_E$, and closing with the $(\frac{6}{8}, \frac{1}{8}, \frac{1}{8})$
  boundary quadrature on $\frac{1}{3}\mathbf{n}_s^E$ recovers $\frac{1}{4}(\mathrm{tr}\,A) V_E$.
* **Conforming oriented tetrahedral meshes (`TetrahedralMesh3D`)**: finite vertex, element, and
  boundary-triangle index types with coordinates, injective incidences, and the shared-face
  cancellation law matching interior opposite-face normals and exterior boundary normals.
* **Face-only lumped directed-area assembly and closure**: exact equality
  `lumpedNormalTrad_eq_eff` for all $j \ne k$, interior-edge reduction
  `lumpedNormalTrad_eq_int_of_interior`, symmetry/antisymmetry (`lumpedNormalBoundary_symm`,
  `lumpedNormalTrad_rev`, `lumpedNormalEff_rev`), and nodal closure
  (`sum_lumpedNormal_add_boundary_eq_zero`, `sum_lumpedNormal_eq_zero_of_interior`).
* **Median-dual volume equivalence, partition, and affine-flux exactness**:
  `dualVolumeEdge_eq_elm`, `sum_dualVolumeEdge_eq_totalVolume`,
  `closedFluxBalance_affine_eq_trace_mul_dualVolume`, and
  `midpointFluxBalance_affine_eq_trace_mul_dualVolume`.

## Main declarations

* `NumericalAnalysis.SimplicialDual.local_affine_flux_3D`,
  `NumericalAnalysis.SimplicialDual.local_closed_affine_flux_3D`,
  `NumericalAnalysis.SimplicialDual.oppositeFaceIndices3D`,
  `NumericalAnalysis.SimplicialDual.TetrahedralMesh3D`.
* `TetrahedralMesh3D.lumpedNormalTrad`, `TetrahedralMesh3D.lumpedNormalInt`,
  `TetrahedralMesh3D.lumpedNormalBoundary`, `TetrahedralMesh3D.lumpedNormalEff`,
  `TetrahedralMesh3D.lumpedNormalBoundary_symm`, `TetrahedralMesh3D.lumpedNormalTrad_rev`,
  `TetrahedralMesh3D.lumpedNormalTrad_eq_eff`, `TetrahedralMesh3D.lumpedNormalEff_rev`,
  `TetrahedralMesh3D.lumpedNormalTrad_eq_int_of_interior`,
  `TetrahedralMesh3D.sum_lumpedNormal_add_boundary_eq_zero`,
  `TetrahedralMesh3D.sum_lumpedNormal_eq_zero_of_interior`.
* `TetrahedralMesh3D.dualVolumeEdge`, `TetrahedralMesh3D.dualVolumeElm`,
  `TetrahedralMesh3D.dualVolumeEdge_eq_elm`, `TetrahedralMesh3D.sum_dualVolumeEdge_eq_totalVolume`,
  `TetrahedralMesh3D.bdryLinearQuadFlux`,
  `TetrahedralMesh3D.bdryLinearQuadFlux_eq_zero_of_interior`,
  `TetrahedralMesh3D.closedFluxBalance_affine_eq_trace_mul_dualVolume`,
  `TetrahedralMesh3D.midpointFluxBalance_affine_eq_trace_mul_dualVolume`.

## References

* Hiroaki Nishikawa, *An Efficient Implementation of Edge-Based Discretization without Forming
  Dual Control Volumes*, arXiv:2502.00778 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace NumericalAnalysis.SimplicialDual

/-! ### 1. Local Affine-Flux Divergence Identities on a Tetrahedron -/

section LinearFluxLocal3D

private lemma sum_inner_apply_faceNormal3D_eq_neg_three_trace_mul_volume
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ⟪A (p 0), faceNormal3D p 0⟫ + ⟪A (p 1), faceNormal3D p 1⟫ +
      ⟪A (p 2), faceNormal3D p 2⟫ + ⟪A (p 3), faceNormal3D p 3⟫ =
      -(3 * (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
          A (EuclideanSpace.single 2 1) 2) * signedVolume3D p) := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 3),
      A v = v 0 • A (EuclideanSpace.single 0 1) + v 1 • A (EuclideanSpace.single 1 1) +
        v 2 • A (EuclideanSpace.single 2 1) := fun v ↦ by
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) := by ext c; fin_cases c <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul]
  rw [hlin (p 0), hlin (p 1), hlin (p 2), hlin (p 3)]
  simp only [inner_add_left, real_inner_smul_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, signedVolume3D_eq_sixth_triple,
    faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
    triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Local three-dimensional linear-flux divergence identity at vertex `j` of a tetrahedron `p`:
for any linear map $A : \mathbb{R}^3 \to \mathbb{R}^3$ and pairwise distinct local vertices
`(j, k, ℓ, r)`, the edge-based flux sum over the three incident median-dual faces plus the
$\frac{1}{24}$-weighted side-face flux terms equals $\frac{1}{4}(\mathrm{tr}\,A)\, V_E$. -/
theorem local_affine_flux_3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {j k ℓ r : Fin 4} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    ((2 : ℝ)⁻¹) * (⟪A (p k - p j), dualFaceNormal3D p j k⟫ +
        ⟪A (p ℓ - p j), dualFaceNormal3D p j ℓ⟫ +
        ⟪A (p r - p j), dualFaceNormal3D p j r⟫) +
      ((24 : ℝ)⁻¹) * (⟪A ((p k - p j) + (p ℓ - p j)), faceNormal3D p r⟫ +
        ⟪A ((p k - p j) + (p r - p j)), faceNormal3D p ℓ⟫ +
        ⟪A ((p ℓ - p j) + (p r - p j)), faceNormal3D p k⟫) =
      ((4 : ℝ)⁻¹) *
        (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
          A (EuclideanSpace.single 2 1) 2) * signedVolume3D p := by
  have huniv : ({j, k, ℓ, r} : Finset (Fin 4)) = Finset.univ := by
    fin_cases j <;> (revert k ℓ r hjk hjℓ hjr hkℓ hkr hℓr; decide)
  have hsum_fn : faceNormal3D p j + faceNormal3D p k + faceNormal3D p ℓ + faceNormal3D p r = 0 := by
    have hs := sum_faceNormal3D_eq_zero p
    rw [← huniv] at hs
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hjk, hjℓ, hjr, hkℓ, hkr, hℓr, or_self, not_false_eq_true] at hs
    simpa [add_assoc] using hs
  have hsum_A : ⟪A (p j), faceNormal3D p j⟫ + ⟪A (p k), faceNormal3D p k⟫ +
      ⟪A (p ℓ), faceNormal3D p ℓ⟫ + ⟪A (p r), faceNormal3D p r⟫ =
      ⟪A (p 0), faceNormal3D p 0⟫ + ⟪A (p 1), faceNormal3D p 1⟫ +
        ⟪A (p 2), faceNormal3D p 2⟫ + ⟪A (p 3), faceNormal3D p 3⟫ := by
    have hs : ∑ i ∈ ({j, k, ℓ, r} : Finset (Fin 4)), ⟪A (p i), faceNormal3D p i⟫ =
        ∑ i : Fin 4, ⟪A (p i), faceNormal3D p i⟫ := by rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hjk, hjℓ, hjr, hkℓ, hkr, hℓr, or_self, not_false_eq_true, Fin.sum_univ_four] at hs
    linarith
  let Q : EuclideanSpace ℝ (Fin 3) := p k + p ℓ + p r - (2 : ℝ) • p j
  have hQ_zero : ⟪A Q, faceNormal3D p j⟫ + ⟪A Q, faceNormal3D p k⟫ +
      ⟪A Q, faceNormal3D p ℓ⟫ + ⟪A Q, faceNormal3D p r⟫ = 0 := by
    simpa [inner_add_right, add_assoc] using congrArg (fun v ↦ ⟪A Q, v⟫) hsum_fn
  have hd_two : ∀ u v w : Fin 4, p u + p v + p w = p k + p ℓ + p r →
      A ((p u - p j) + (p v - p j)) = A Q - A (p w) := fun u v w hsum ↦ by
    rw [← map_sub]; congr 1
    have hc_sum : ∀ c : Fin 3, p u c + p v c + p w c = p k c + p ℓ c + p r c := fun c ↦ by
      simpa only [PiLp.add_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x c) hsum
    ext c; simp only [Q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hc_sum c]
  have hd_r := hd_two k ℓ r rfl
  have hd_ℓ := hd_two k r ℓ (by abel)
  have hd_k := hd_two ℓ r k (by abel)
  have hd_j : A (p k - p j) + A (p ℓ - p j) + A (p r - p j) = A Q - A (p j) := by
    rw [← map_add, ← map_add, ← map_sub]; congr 1
    ext c; simp only [Q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hj_comb : ⟪A (p k - p j), faceNormal3D p j⟫ + ⟪A (p ℓ - p j), faceNormal3D p j⟫ +
      ⟪A (p r - p j), faceNormal3D p j⟫ =
      ⟪A Q, faceNormal3D p j⟫ - ⟪A (p j), faceNormal3D p j⟫ := by
    rw [← inner_add_left, ← inner_add_left, hd_j, inner_sub_left]
  have hr_comb : ⟪A (p k - p j), faceNormal3D p r⟫ + ⟪A (p ℓ - p j), faceNormal3D p r⟫ =
      ⟪A Q, faceNormal3D p r⟫ - ⟪A (p r), faceNormal3D p r⟫ := by
    rw [← inner_add_left, ← map_add, hd_r, inner_sub_left]
  have hℓ_comb : ⟪A (p k - p j), faceNormal3D p ℓ⟫ + ⟪A (p r - p j), faceNormal3D p ℓ⟫ =
      ⟪A Q, faceNormal3D p ℓ⟫ - ⟪A (p ℓ), faceNormal3D p ℓ⟫ := by
    rw [← inner_add_left, ← map_add, hd_ℓ, inner_sub_left]
  have hk_comb : ⟪A (p ℓ - p j), faceNormal3D p k⟫ + ⟪A (p r - p j), faceNormal3D p k⟫ =
      ⟪A Q, faceNormal3D p k⟫ - ⟪A (p k), faceNormal3D p k⟫ := by
    rw [← inner_add_left, ← map_add, hd_k, inner_sub_left]
  rw [dualFaceNormal3D_eq_faceNormal3D p hjk hjℓ hjr hkℓ hkr hℓr,
    dualFaceNormal3D_eq_faceNormal3D p hjℓ hjk hjr hkℓ.symm hℓr hkr,
    dualFaceNormal3D_eq_faceNormal3D p hjr hjk hjℓ hkr.symm hℓr.symm hkℓ, hd_r, hd_ℓ, hd_k]
  simp only [inner_smul_right, inner_add_right, inner_sub_left]
  linarith [sum_inner_apply_faceNormal3D_eq_neg_three_trace_mul_volume p A]

/-- Local boundary-closed affine-flux identity on a tetrahedron `p`: for any affine vector field
$F(x) = F_0 + A x$ and pairwise distinct local vertices `(j, k, ℓ, r)`, closing the three incident
edge-midpoint fluxes with the linear quadrature weights $(\frac{6}{8}, \frac{1}{8}, \frac{1}{8})$
on each incident third-face $\frac{1}{3}\mathbf{n}_s^E$ yields $\frac{1}{4}(\mathrm{tr}\,A)\, V_E$.
-/
theorem local_closed_affine_flux_3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (F₀ : EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {j k ℓ r : Fin 4} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    ⟪((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p k))), dualFaceNormal3D p j k⟫ +
      ⟪((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p ℓ))), dualFaceNormal3D p j ℓ⟫ +
      ⟪((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p r))), dualFaceNormal3D p j r⟫ +
      ⟪(6 / 8 : ℝ) • (F₀ + A (p j)) + (1 / 8 : ℝ) • (F₀ + A (p ℓ)) +
          (1 / 8 : ℝ) • (F₀ + A (p r)), ((3 : ℝ)⁻¹) • faceNormal3D p k⟫ +
      ⟪(6 / 8 : ℝ) • (F₀ + A (p j)) + (1 / 8 : ℝ) • (F₀ + A (p k)) +
          (1 / 8 : ℝ) • (F₀ + A (p r)), ((3 : ℝ)⁻¹) • faceNormal3D p ℓ⟫ +
      ⟪(6 / 8 : ℝ) • (F₀ + A (p j)) + (1 / 8 : ℝ) • (F₀ + A (p k)) +
          (1 / 8 : ℝ) • (F₀ + A (p ℓ)), ((3 : ℝ)⁻¹) • faceNormal3D p r⟫ =
      ((4 : ℝ)⁻¹) *
        (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
          A (EuclideanSpace.single 2 1) 2) * signedVolume3D p := by
  have hmid : ∀ a : Fin 4, ((2 : ℝ)⁻¹) • ((F₀ + A (p j)) + (F₀ + A (p a))) =
      (F₀ + A (p j)) + ((2 : ℝ)⁻¹) • A (p a - p j) := fun a ↦ by
    rw [map_sub]; ext c; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hquad : ∀ a b : Fin 4, (6 / 8 : ℝ) • (F₀ + A (p j)) + (1 / 8 : ℝ) • (F₀ + A (p a)) +
      (1 / 8 : ℝ) • (F₀ + A (p b)) =
      (F₀ + A (p j)) + (1 / 8 : ℝ) • A ((p a - p j) + (p b - p j)) := fun a b ↦ by
    rw [map_add, map_sub, map_sub]
    ext c; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hmid k, hmid ℓ, hmid r, hquad ℓ r, hquad k r, hquad k ℓ]
  have hclosure : ⟪F₀ + A (p j),
      dualFaceNormal3D p j k + dualFaceNormal3D p j ℓ + dualFaceNormal3D p j r +
        ((3 : ℝ)⁻¹) • (faceNormal3D p k + faceNormal3D p ℓ + faceNormal3D p r)⟫ = 0 := by
    rw [dualFaceNormal3D_node_closure p hjk hjℓ hjr hkℓ hkr hℓr, inner_zero_right]
  simp only [smul_add, inner_add_right, inner_add_left, inner_smul_right] at hclosure
  simp only [inner_add_left, real_inner_smul_left, inner_smul_right]
  linarith [local_affine_flux_3D p A hjk hjℓ hjr hkℓ hkr hℓr]

end LinearFluxLocal3D

/-! ### 2. Conforming Three-Dimensional Tetrahedral Meshes -/

section Mesh3D

/-- The three local vertex indices of a tetrahedron distinct from `i : Fin 4`. -/
@[expose] def oppositeFaceIndices3D (i : Fin 4) : Finset (Fin 4) := Finset.univ.erase i

theorem oppositeFaceIndices3D_def (i : Fin 4) :
    oppositeFaceIndices3D i = Finset.univ.erase i := by rfl

@[simp, grind =] theorem mem_oppositeFaceIndices3D {i x : Fin 4} :
    x ∈ oppositeFaceIndices3D i ↔ x ≠ i := by simp [oppositeFaceIndices3D_def]

/-- A conforming oriented tetrahedral mesh in $\mathbb{R}^3$.
- `V`, `E`, `B` are finite index types for vertices, tetrahedral elements, and boundary triangles.
- `coord : V → EuclideanSpace ℝ (Fin 3)` assigns Euclidean coordinates to each vertex.
- `elem : E → Fin 4 → V` gives the four vertices of each tetrahedron, with `elem_injective`
  ensuring four pairwise distinct vertices per element.
- `bdry : B → Fin 3 → V` gives the three outward-oriented vertices of each boundary triangle, with
  `bdry_injective` ensuring three pairwise distinct vertices per boundary face.
- `conforming` encodes the geometric face-matching law: for every $3$-element vertex subset `F`,
  the sum of opposite-face outward normals $\mathbf{n}_i^E$ over all tetrahedra `e` and local
  indices `i` whose opposite face has vertex set `F` equals the sum of outward boundary triangle
  normals $\mathbf{n}_B$ over all boundary triangles `b` with vertex set `F`. -/
structure TetrahedralMesh3D (V E B : Type*) [Fintype V] [Fintype E] [Fintype B]
    [DecidableEq V] where
  /-- Vertex coordinates in $\mathbb{R}^3$. -/
  coord : V → EuclideanSpace ℝ (Fin 3)
  /-- Vertex incidence of each tetrahedral element. -/
  elem : E → Fin 4 → V
  /-- Every tetrahedron has four pairwise distinct vertices. -/
  elem_injective : ∀ e : E, Function.Injective (elem e)
  /-- Vertex incidence of each boundary triangle. -/
  bdry : B → Fin 3 → V
  /-- Every boundary triangle has three pairwise distinct vertices. -/
  bdry_injective : ∀ b : B, Function.Injective (bdry b)
  /-- Conforming shared-face cancellation law: interior shared triangular faces cancel in opposite
  orientations, and boundary triangular faces match their outward boundary directed-area vectors. -/
  conforming : ∀ F : Finset V, F.card = 3 →
    (∑ e : E, ∑ i : Fin 4,
      if (oppositeFaceIndices3D i).image (elem e) = F then
        faceNormal3D (fun a ↦ coord (elem e a)) i
      else 0) =
    ∑ b : B,
      if ({bdry b 0, bdry b 1, bdry b 2} : Finset V) = F then
        triNormal3D (coord (bdry b 0)) (coord (bdry b 1)) (coord (bdry b 2))
      else 0

namespace TetrahedralMesh3D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]

/-! #### 2.1. Mesh Primitives and Simp API -/

/-- Local vertex coordinate tuple of tetrahedron `e`. -/
noncomputable def elemCoords (M : TetrahedralMesh3D V E B) (e : E) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ M.coord (M.elem e i)

theorem elemCoords_def (M : TetrahedralMesh3D V E B) (e : E) :
    M.elemCoords e = fun i ↦ M.coord (M.elem e i) := by rfl

@[simp, grind =] theorem elemCoords_apply (M : TetrahedralMesh3D V E B) (e : E) (i : Fin 4) :
    M.elemCoords e i = M.coord (M.elem e i) := by rfl

/-- Outward directed-area vector $\mathbf{n}_B$ of boundary triangle `b`. -/
noncomputable def bdryNormal (M : TetrahedralMesh3D V E B) (b : B) : EuclideanSpace ℝ (Fin 3) :=
  triNormal3D (M.coord (M.bdry b 0)) (M.coord (M.bdry b 1)) (M.coord (M.bdry b 2))

theorem bdryNormal_def (M : TetrahedralMesh3D V E B) (b : B) :
    M.bdryNormal b =
      triNormal3D (M.coord (M.bdry b 0)) (M.coord (M.bdry b 1)) (M.coord (M.bdry b 2)) := by rfl

/-- Signed volume $V_E$ of tetrahedron `e`. -/
noncomputable def elemVolume (M : TetrahedralMesh3D V E B) (e : E) : ℝ :=
  signedVolume3D (M.elemCoords e)

theorem elemVolume_def (M : TetrahedralMesh3D V E B) (e : E) :
    M.elemVolume e = signedVolume3D (M.elemCoords e) := by rfl

/-- Unordered $3$-element vertex set $\mathcal{V}_B$ of boundary triangle `b`. -/
def bdryVerts (M : TetrahedralMesh3D V E B) (b : B) : Finset V :=
  {M.bdry b 0, M.bdry b 1, M.bdry b 2}

theorem bdryVerts_def (M : TetrahedralMesh3D V E B) (b : B) :
    M.bdryVerts b = {M.bdry b 0, M.bdry b 1, M.bdry b 2} := by rfl

@[simp, grind =] theorem mem_bdryVerts_iff (M : TetrahedralMesh3D V E B) (b : B) {v : V} :
    v ∈ M.bdryVerts b ↔ v = M.bdry b 0 ∨ v = M.bdry b 1 ∨ v = M.bdry b 2 := by simp [bdryVerts_def]

/-- Every boundary triangle has exactly three vertices. -/
theorem bdryVerts_card (M : TetrahedralMesh3D V E B) (b : B) : (M.bdryVerts b).card = 3 := by
  have h01 : M.bdry b 0 ≠ M.bdry b 1 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  have h02 : M.bdry b 0 ≠ M.bdry b 2 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  have h12 : M.bdry b 1 ≠ M.bdry b 2 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  rw [bdryVerts_def]; simp [h01, h02, h12]

/-- Predicate stating that ordered vertex pair `(j, k)` is an interior edge (not contained in the
vertex set of any boundary triangle). -/
def IsInteriorEdge (M : TetrahedralMesh3D V E B) (j k : V) : Prop :=
  ∀ b : B, ¬({j, k} ⊆ M.bdryVerts b)

theorem isInteriorEdge_def (M : TetrahedralMesh3D V E B) (j k : V) :
    M.IsInteriorEdge j k = (∀ b : B, ¬({j, k} ⊆ M.bdryVerts b)) := by rfl

@[simp, grind =] theorem isInteriorEdge_iff (M : TetrahedralMesh3D V E B) (j k : V) :
    M.IsInteriorEdge j k ↔ ∀ b : B, ¬({j, k} ⊆ M.bdryVerts b) := Iff.rfl

/-- Predicate stating that vertex `j` is an interior node (not in any boundary triangle). -/
def IsInteriorNode (M : TetrahedralMesh3D V E B) (j : V) : Prop := ∀ b : B, j ∉ M.bdryVerts b

theorem isInteriorNode_def (M : TetrahedralMesh3D V E B) (j : V) :
    M.IsInteriorNode j = (∀ b : B, j ∉ M.bdryVerts b) := by rfl

@[simp, grind =] theorem isInteriorNode_iff (M : TetrahedralMesh3D V E B) (j : V) :
    M.IsInteriorNode j ↔ ∀ b : B, j ∉ M.bdryVerts b := Iff.rfl

/-! #### 2.2. Lumped Directed-Area Vectors, Dual Volumes, and Boundary Quadrature -/

/-- Traditional lumped directed-area vector $\mathbf{n}_{jk}^{\mathrm{trad}}$ assembled by summing
the local median-dual face vector $\mathbf{n}_{ac}^E$ over all tetrahedra containing the oriented
pair `(j, k)`. -/
noncomputable def lumpedNormalTrad (M : TetrahedralMesh3D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
    if M.elem e a = j ∧ M.elem e c = k then dualFaceNormal3D (M.elemCoords e) a c else 0

theorem lumpedNormalTrad_def (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalTrad j k =
      ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k then dualFaceNormal3D (M.elemCoords e) a c else 0 :=
        by rfl

@[simp, grind =] theorem lumpedNormalTrad_self (M : TetrahedralMesh3D V E B) (j : V) :
    M.lumpedNormalTrad j j = 0 := by
  rw [lumpedNormalTrad_def]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs with h
  · rw [M.elem_injective e (h.1.trans h.2.symm), dualFaceNormal3D_self]
  · rfl

/-- Interior face-only lumped directed-area vector
$\mathbf{n}_{jk}^{\mathrm{int}} = \frac{1}{6} \sum_{E \ni \{j, k\}} \mathbf{n}_j^E$. -/
noncomputable def lumpedNormalInt (M : TetrahedralMesh3D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 3) :=
  ((6 : ℝ)⁻¹) • ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
    if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then faceNormal3D (M.elemCoords e) a else 0

theorem lumpedNormalInt_def (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalInt j k =
      ((6 : ℝ)⁻¹) • ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
          faceNormal3D (M.elemCoords e) a else 0 := by rfl

@[simp, grind =] theorem lumpedNormalInt_self (M : TetrahedralMesh3D V E B) (j : V) :
    M.lumpedNormalInt j j = 0 := by
  rw [lumpedNormalInt_def]
  suffices h : (∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
      if M.elem e a = j ∧ M.elem e c = j ∧ a ≠ c then
        faceNormal3D (M.elemCoords e) a else 0) = 0 by rw [h, smul_zero]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs with h
  · exact absurd (M.elem_injective e (h.1.trans h.2.1.symm)) h.2.2
  · rfl

/-- Boundary directed-area correction
$\mathbf{n}_{jk}^{\mathrm{bdry}} = \frac{1}{12} \sum_{B \ni \{j, k\}} \mathbf{n}_B$. -/
noncomputable def lumpedNormalBoundary (M : TetrahedralMesh3D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 3) :=
  ((12 : ℝ)⁻¹) • ∑ b : B, if ({j, k} : Finset V) ⊆ M.bdryVerts b then M.bdryNormal b else 0

theorem lumpedNormalBoundary_def (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalBoundary j k =
      ((12 : ℝ)⁻¹) • ∑ b : B,
        if ({j, k} : Finset V) ⊆ M.bdryVerts b then M.bdryNormal b else 0 := by rfl

/-- Total face-only lumped directed-area vector
$\mathbf{n}_{jk}^{\mathrm{eff}} = \mathbf{n}_{jk}^{\mathrm{int}} + \mathbf{n}_{jk}^{\mathrm{bdry}}
  = \frac{1}{6}\sum_{E \ni \{j, k\}} \mathbf{n}_j^E
    + \frac{1}{12}\sum_{B \ni \{j, k\}} \mathbf{n}_B$. -/
noncomputable def lumpedNormalEff (M : TetrahedralMesh3D V E B) (j k : V) :
    EuclideanSpace ℝ (Fin 3) := M.lumpedNormalInt j k + M.lumpedNormalBoundary j k

theorem lumpedNormalEff_def (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalEff j k = M.lumpedNormalInt j k + M.lumpedNormalBoundary j k := by rfl

/-- Edge-based nodal median-dual volume
$V_j^{\mathrm{edge}} = \frac{1}{6}\sum_{k \in V} (x_k - x_j) \cdot \mathbf{n}_{jk}^{\mathrm{trad}}$.
-/
noncomputable def dualVolumeEdge (M : TetrahedralMesh3D V E B) (j : V) : ℝ :=
  ((6 : ℝ)⁻¹) * ∑ k : V, ⟪M.coord k - M.coord j, M.lumpedNormalTrad j k⟫

theorem dualVolumeEdge_def (M : TetrahedralMesh3D V E B) (j : V) :
    M.dualVolumeEdge j =
      ((6 : ℝ)⁻¹) * ∑ k : V, ⟪M.coord k - M.coord j, M.lumpedNormalTrad j k⟫ := by rfl

/-- Element-based nodal median-dual volume $V_j^{\mathrm{elm}} = \frac{1}{4}\sum_{E \ni j} V_E$. -/
noncomputable def dualVolumeElm (M : TetrahedralMesh3D V E B) (j : V) : ℝ :=
  ((4 : ℝ)⁻¹) * ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then M.elemVolume e else 0

theorem dualVolumeElm_def (M : TetrahedralMesh3D V E B) (j : V) :
    M.dualVolumeElm j =
      ((4 : ℝ)⁻¹) * ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then M.elemVolume e else 0 := by rfl

/-- Nodal boundary-flux quadrature contribution at vertex `j` for a flux field
$F : \mathbb{R}^3 \to \mathbb{R}^3$, using the linear boundary quadrature weights
$(\frac{6}{8}, \frac{1}{8}, \frac{1}{8})$ paired against $\frac{1}{3}\mathbf{n}_B$ on every
boundary triangle incident to `j`. -/
noncomputable def bdryLinearQuadFlux (M : TetrahedralMesh3D V E B)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : V) : ℝ :=
  ∑ b : B,
    if j ∈ M.bdryVerts b then
      ⟪(6 / 8 : ℝ) • F (M.coord j) + (1 / 8 : ℝ) • ∑ v ∈ (M.bdryVerts b).erase j, F (M.coord v),
        ((3 : ℝ)⁻¹) • M.bdryNormal b⟫
    else 0

theorem bdryLinearQuadFlux_def (M : TetrahedralMesh3D V E B)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : V) :
    M.bdryLinearQuadFlux F j =
      ∑ b : B,
        if j ∈ M.bdryVerts b then
          ⟪(6 / 8 : ℝ) • F (M.coord j) +
              (1 / 8 : ℝ) • ∑ v ∈ (M.bdryVerts b).erase j, F (M.coord v),
            ((3 : ℝ)⁻¹) • M.bdryNormal b⟫
        else 0 := by rfl

/-- At an interior node `j`, no boundary triangle contains `j`, so `bdryLinearQuadFlux` vanishes. -/
theorem bdryLinearQuadFlux_eq_zero_of_interior (M : TetrahedralMesh3D V E B)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {j : V} (hint : M.IsInteriorNode j) :
    M.bdryLinearQuadFlux F j = 0 := by
  rw [bdryLinearQuadFlux_def]
  exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (hint b)

/-! #### 2.3. Combinatorial Reindexing and Face-Matching Helpers -/

private lemma other_two_fin4 {a c : Fin 4} (hac : a ≠ c) :
    ∃ ℓ r : Fin 4, ℓ ≠ a ∧ ℓ ≠ c ∧ r ≠ a ∧ r ≠ c ∧ ℓ ≠ r ∧
      ∀ x : Fin 4, x = a ∨ x = c ∨ x = ℓ ∨ x = r := by
  fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide

private lemma sum_map_lumpedNormalTrad {G : Type*} [AddCommGroup G]
    (M : TetrahedralMesh3D V E B) (j : V)
    (φ : V → EuclideanSpace ℝ (Fin 3) →+ G) :
    ∑ k : V, φ k (M.lumpedNormalTrad j k) =
      ∑ e : E, ∑ a : Fin 4,
        if M.elem e a = j then
          ∑ c : Fin 4, φ (M.elem e c) (dualFaceNormal3D (M.elemCoords e) a c)
        else 0 := by
  simp only [lumpedNormalTrad_def, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, true_and, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (M.elem e c)]
    · rw [ite_eq_left rfl]
    · intro k _ hk; rw [ite_eq_right (Ne.symm hk), map_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [ite_eq_right (fun h ↦ ha h.1), map_zero]

private lemma sum_inner_lumpedNormalTrad (M : TetrahedralMesh3D V E B) (j : V)
    (g : V → EuclideanSpace ℝ (Fin 3)) :
    ∑ k : V, ⟪g k, M.lumpedNormalTrad j k⟫ =
      ∑ e : E, ∑ a : Fin 4,
        if M.elem e a = j then
          ∑ c : Fin 4, ⟪g (M.elem e c), dualFaceNormal3D (M.elemCoords e) a c⟫
        else 0 :=
  M.sum_map_lumpedNormalTrad (G := ℝ) j fun k ↦
    AddMonoidHom.mk' (fun v ↦ ⟪g k, v⟫) (inner_add_right _)

private lemma sum_bdry_superset_eq_elem_opp_faces {G : Type*} [AddCommGroup G]
    (M : TetrahedralMesh3D V E B) (S : Finset V)
    (Φ : Finset V → EuclideanSpace ℝ (Fin 3) →+ G) :
    (∑ b : B, if S ⊆ M.bdryVerts b then Φ (M.bdryVerts b) (M.bdryNormal b) else 0) =
      ∑ e : E, ∑ i : Fin 4,
        if S ⊆ (oppositeFaceIndices3D i).image (M.elem e) then
          Φ ((oppositeFaceIndices3D i).image (M.elem e)) (faceNormal3D (M.elemCoords e) i)
        else 0 := by
  let facesSup : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun F ↦ F.card = 3 ∧ S ⊆ F
  have hfilter : ∀ (F : Finset V) (n : EuclideanSpace ℝ (Fin 3)), F.card = 3 →
      (if S ⊆ F then Φ F n else 0) =
        ∑ F' ∈ facesSup, Φ F' (if F = F' then n else 0) := by
    intro F n hcard
    by_cases hS : S ⊆ F
    · rw [ite_eq_left hS]
      symm
      rw [Finset.sum_eq_single F]
      · rw [ite_eq_left rfl]
      · intro F' _ hF'; rw [ite_eq_right (Ne.symm hF'), map_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hS⟩) hnot
    · rw [ite_eq_right hS]
      symm
      refine Finset.sum_eq_zero fun F' hF' ↦ ?_
      rw [ite_eq_right (fun h : F = F' ↦ hS (h ▸ (Finset.mem_filter.mp hF').2.2)), map_zero]
  have hlhs :
      (∑ b : B, if S ⊆ M.bdryVerts b then Φ (M.bdryVerts b) (M.bdryNormal b) else 0) =
        ∑ F' ∈ facesSup, Φ F' (∑ b : B, if M.bdryVerts b = F' then M.bdryNormal b else 0) := by
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦
      hfilter (M.bdryVerts b) (M.bdryNormal b) (M.bdryVerts_card b)
  have hcard_opp : ∀ (e : E) (i : Fin 4),
      ((oppositeFaceIndices3D i).image (M.elem e)).card = 3 := fun e i ↦ by
    rw [Finset.card_image_of_injective _ (M.elem_injective e)]; fin_cases i <;> decide
  have hrhs :
      (∑ e : E, ∑ i : Fin 4,
        if S ⊆ (oppositeFaceIndices3D i).image (M.elem e) then
          Φ ((oppositeFaceIndices3D i).image (M.elem e)) (faceNormal3D (M.elemCoords e) i)
        else 0) =
        ∑ F' ∈ facesSup, Φ F' (∑ e : E, ∑ i : Fin 4,
          if (oppositeFaceIndices3D i).image (M.elem e) = F' then
            faceNormal3D (M.elemCoords e) i else 0) := by
    symm
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      (hfilter _ (faceNormal3D (M.elemCoords e) i) (hcard_opp e i)).symm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun F' hF' ↦ ?_
  congr 1
  exact (M.conforming F' (Finset.mem_filter.mp hF').2.1).symm

private lemma sum_bdry_incident_eq_elem_opp_faces {G : Type*} [AddCommGroup G]
    (M : TetrahedralMesh3D V E B) (j : V)
    (Φ : Finset V → EuclideanSpace ℝ (Fin 3) →+ G) :
    (∑ b : B, if j ∈ M.bdryVerts b then Φ (M.bdryVerts b) (M.bdryNormal b) else 0) =
      ∑ e : E, ∑ a : Fin 4,
        if M.elem e a = j then
          ∑ i ∈ oppositeFaceIndices3D a,
            Φ ((oppositeFaceIndices3D i).image (M.elem e)) (faceNormal3D (M.elemCoords e) i)
        else 0 := by
  have hsup := M.sum_bdry_superset_eq_elem_opp_faces {j} Φ
  simp only [Finset.singleton_subset_iff] at hsup
  rw [hsup]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hex : ∃ a₀ : Fin 4, M.elem e a₀ = j
  · rcases hex with ⟨a₀, ha₀⟩
    have ha_uniq : ∀ a : Fin 4, M.elem e a = j ↔ a = a₀ := fun a ↦
      ⟨fun h ↦ M.elem_injective e (h.trans ha₀.symm), fun h ↦ h ▸ ha₀⟩
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ ite_eq_right (mt (ha_uniq a).mp ha))
      (fun hnot ↦ absurd (Finset.mem_univ a₀) hnot), ite_eq_left ha₀,
      ← Finset.univ_inter (oppositeFaceIndices3D a₀), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem_iff : j ∈ (oppositeFaceIndices3D i).image (M.elem e) ↔ i ∈ oppositeFaceIndices3D a₀ :=
      ⟨fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨x, hx, hxj⟩
        exact mem_oppositeFaceIndices3D.mpr fun hia ↦
          mem_oppositeFaceIndices3D.mp hx (((ha_uniq x).mp hxj).trans hia.symm),
       fun hi ↦ Finset.mem_image.mpr ⟨a₀, mem_oppositeFaceIndices3D.mpr
         (Ne.symm (mem_oppositeFaceIndices3D.mp hi)), ha₀⟩⟩
    simp only [hmem_iff]
  · push Not at hex
    rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right (hex a)]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨x, _, hxj⟩
    exact hex x hxj

/-! #### 2.4. Main Global Equivalence, Closure, Volume, and Affine-Flux Theorems -/

/-- **Orientation independence of the 3D boundary correction**: reversing `(j, k)` leaves
`lumpedNormalBoundary` unchanged. -/
theorem lumpedNormalBoundary_symm (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalBoundary k j = M.lumpedNormalBoundary j k := by
  simp only [lumpedNormalBoundary_def, Finset.pair_comm k j]

/-- **Antisymmetry of the traditional 3D lumped directed-area vector**:
$\mathbf{n}_{kj}^{\mathrm{trad}} = -\mathbf{n}_{jk}^{\mathrm{trad}}$. -/
theorem lumpedNormalTrad_rev (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalTrad k j = -M.lumpedNormalTrad j k := by
  simp only [lumpedNormalTrad_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : M.elem e a = j ∧ M.elem e c = k
  · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h, dualFaceNormal3D_rev]
  · rw [ite_eq_right (fun ⟨hc, ha⟩ ↦ h ⟨ha, hc⟩), ite_eq_right h, neg_zero]

/-- **Main 3D face-only assembly theorem**: on every conforming tetrahedral mesh and for every
distinct ordered pair `(j, k)`, the traditional median-dual lumped directed-area vector equals the
face-only interior vector plus the orientation-independent $\frac{1}{12}$ boundary correction:
$$\mathbf{n}_{jk}^{\mathrm{trad}} = \frac{1}{6}\sum_{E \ni \{j, k\}} \mathbf{n}_j^E
  + \frac{1}{12}\sum_{B \ni \{j, k\}} \mathbf{n}_B.$$ -/
theorem lumpedNormalTrad_eq_eff (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j ≠ k) :
    M.lumpedNormalTrad j k = M.lumpedNormalEff j k := by
  have hface_match := M.sum_bdry_superset_eq_elem_opp_faces {j, k} fun _ ↦ AddMonoidHom.id _
  rw [lumpedNormalTrad_def, lumpedNormalEff_def, lumpedNormalInt_def, lumpedNormalBoundary_def]
  change _ = _ + ((12 : ℝ)⁻¹) • ∑ b : B,
    if ({j, k} : Finset V) ⊆ M.bdryVerts b then (AddMonoidHom.id _) (M.bdryNormal b) else 0
  rw [hface_match, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hex : ∃ a₀ c₀ : Fin 4, M.elem e a₀ = j ∧ M.elem e c₀ = k
  · rcases hex with ⟨a₀, c₀, ha₀, hc₀⟩
    have hac₀ : a₀ ≠ c₀ := fun h ↦ hjk (ha₀.symm.trans ((congrArg (M.elem e) h).trans hc₀))
    obtain ⟨ℓ₀, r₀, hℓa, hℓc, hra, hrc, hℓr, hall⟩ := other_two_fin4 hac₀
    have ha_uniq : ∀ a : Fin 4, M.elem e a = j ↔ a = a₀ := fun a ↦
      ⟨fun h ↦ M.elem_injective e (h.trans ha₀.symm), fun h ↦ h ▸ ha₀⟩
    have hc_uniq : ∀ c : Fin 4, M.elem e c = k ↔ c = c₀ := fun c ↦
      ⟨fun h ↦ M.elem_injective e (h.trans hc₀.symm), fun h ↦ h ▸ hc₀⟩
    have hpair_sum : ∀ (f : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3))
        (P : Fin 4 → Fin 4 → Prop) [DecidableRel P],
        (∀ a c, P a c ↔ a = a₀ ∧ c = c₀) →
        (∑ a : Fin 4, ∑ c : Fin 4, if P a c then f a c else 0) = f a₀ c₀ := by
      intro f P _ hP
      simp_rw [hP]
      rw [Finset.sum_eq_single a₀
        (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ ha h.1)
        (fun hnot ↦ absurd (Finset.mem_univ a₀) hnot),
        Finset.sum_eq_single c₀ (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
          (fun hnot ↦ absurd (Finset.mem_univ c₀) hnot),
        ite_eq_left ⟨rfl, rfl⟩]
    have hlhs := hpair_sum (dualFaceNormal3D (M.elemCoords e))
      (fun a c ↦ M.elem e a = j ∧ M.elem e c = k)
      (fun a c ↦ by rw [ha_uniq, hc_uniq])
    have hrhs1 := hpair_sum (fun a _ ↦ faceNormal3D (M.elemCoords e) a)
      (fun a c ↦ M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c)
      (fun a c ↦ by rw [ha_uniq, hc_uniq]; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.trans_ne (hac₀.trans_eq h2.symm)⟩⟩)
    have hrhs2 : (∑ i : Fin 4,
        if ({j, k} : Finset V) ⊆ (oppositeFaceIndices3D i).image (M.elem e) then
          (AddMonoidHom.id _) (faceNormal3D (M.elemCoords e) i) else 0) =
        faceNormal3D (M.elemCoords e) ℓ₀ + faceNormal3D (M.elemCoords e) r₀ := by
      have hsub_iff : ∀ i : Fin 4,
          ({j, k} : Finset V) ⊆ (oppositeFaceIndices3D i).image (M.elem e) ↔
            i = ℓ₀ ∨ i = r₀ := fun i ↦ by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        refine ⟨fun ⟨hj, hk⟩ ↦ ?_, ?_⟩
        · rcases Finset.mem_image.mp hj with ⟨xa, hxa, hxaj⟩
          rcases Finset.mem_image.mp hk with ⟨xc, hxc, hxck⟩
          have hia : a₀ ≠ i := (ha_uniq xa).mp hxaj ▸ mem_oppositeFaceIndices3D.mp hxa
          have hic : c₀ ≠ i := (hc_uniq xc).mp hxck ▸ mem_oppositeFaceIndices3D.mp hxc
          rcases hall i with hi | hi | hi | hi <;> tauto
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_image.mpr ⟨a₀, mem_oppositeFaceIndices3D.mpr hℓa.symm, ha₀⟩,
              Finset.mem_image.mpr ⟨c₀, mem_oppositeFaceIndices3D.mpr hℓc.symm, hc₀⟩⟩
          · exact ⟨Finset.mem_image.mpr ⟨a₀, mem_oppositeFaceIndices3D.mpr hra.symm, ha₀⟩,
              Finset.mem_image.mpr ⟨c₀, mem_oppositeFaceIndices3D.mpr hrc.symm, hc₀⟩⟩
      simp_rw [hsub_iff, AddMonoidHom.id_apply]
      have huniv : (Finset.univ : Finset (Fin 4)) = {a₀, c₀, ℓ₀, r₀} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hall x
      rw [huniv]; simp [hac₀, hℓa.symm, hra.symm, hℓc.symm, hrc.symm, hℓr]
    rw [hlhs, hrhs1, hrhs2,
      dualFaceNormal3D_eq_faceNormal3D (M.elemCoords e) hac₀ hℓa.symm hra.symm hℓc.symm hrc.symm
        hℓr,
      smul_add, smul_smul]
    norm_num
  · push Not at hex
    have hlhs : (∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k then
          dualFaceNormal3D (M.elemCoords e) a c else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦
        ite_eq_right fun ⟨h1, h2⟩ ↦ hex a c h1 h2
    have hrhs1 : (∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
          faceNormal3D (M.elemCoords e) a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦
        ite_eq_right fun ⟨h1, h2, _⟩ ↦ hex a c h1 h2
    have hrhs2 : (∑ i : Fin 4,
        if ({j, k} : Finset V) ⊆ (oppositeFaceIndices3D i).image (M.elem e) then
          (AddMonoidHom.id _) (faceNormal3D (M.elemCoords e) i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hsub ↦ by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        rcases Finset.mem_image.mp hsub.1 with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp hsub.2 with ⟨c, _, hc⟩
        exact hex a c ha hc
    rw [hlhs, hrhs1, hrhs2, smul_zero, smul_zero, add_zero]

/-- **Antisymmetry of the face-only lumped directed-area vector**: for every distinct pair
`j ≠ k`, $\mathbf{n}_{kj}^{\mathrm{eff}} = -\mathbf{n}_{jk}^{\mathrm{eff}}$. -/
theorem lumpedNormalEff_rev (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j ≠ k) :
    M.lumpedNormalEff k j = -M.lumpedNormalEff j k := by
  rw [← M.lumpedNormalTrad_eq_eff hjk.symm, ← M.lumpedNormalTrad_eq_eff hjk,
    M.lumpedNormalTrad_rev]

/-- On an interior edge `(j, k)` ($j \ne k$), the boundary correction vanishes and
$\mathbf{n}_{jk}^{\mathrm{trad}} = \mathbf{n}_{jk}^{\mathrm{int}}
  = \frac{1}{6}\sum_{E \ni \{j, k\}} \mathbf{n}_j^E$. -/
theorem lumpedNormalTrad_eq_int_of_interior (M : TetrahedralMesh3D V E B)
    {j k : V} (hjk : j ≠ k) (hint : M.IsInteriorEdge j k) :
    M.lumpedNormalTrad j k = M.lumpedNormalInt j k := by
  rw [M.lumpedNormalTrad_eq_eff hjk, lumpedNormalEff_def]
  have hb : M.lumpedNormalBoundary j k = 0 := by
    rw [lumpedNormalBoundary_def, Finset.sum_eq_zero fun b _ ↦ ite_eq_right (hint b), smul_zero]
  rw [hb, add_zero]

/-- **Global 3D node-wise metric closure**: for every node `j`, summing the lumped directed-area
vectors over all vertices plus $\frac{1}{3}\mathbf{n}_B$ over every boundary triangle incident to
`j` yields zero:
$$\sum_{k \in V} \mathbf{n}_{jk}^{\mathrm{trad}} + \frac{1}{3}\sum_{B \ni j} \mathbf{n}_B = 0.$$ -/
theorem sum_lumpedNormal_add_boundary_eq_zero (M : TetrahedralMesh3D V E B) (j : V) :
    (∑ k : V, M.lumpedNormalTrad j k) +
      ((3 : ℝ)⁻¹) • (∑ b : B, if j ∈ M.bdryVerts b then M.bdryNormal b else 0) = 0 := by
  have hsum_k : ∑ k : V, M.lumpedNormalTrad j k = ∑ e : E, ∑ a : Fin 4,
      if M.elem e a = j then ∑ c : Fin 4, dualFaceNormal3D (M.elemCoords e) a c else 0 :=
    M.sum_map_lumpedNormalTrad j fun _ ↦ AddMonoidHom.id _
  have hface_sum : (∑ b : B, if j ∈ M.bdryVerts b then M.bdryNormal b else 0) =
      ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then
        ∑ i ∈ oppositeFaceIndices3D a, faceNormal3D (M.elemCoords e) i else 0 :=
    M.sum_bdry_incident_eq_elem_opp_faces j fun _ ↦ AddMonoidHom.id _
  rw [hsum_k, hface_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte]
    fin_cases a
    · simpa [show oppositeFaceIndices3D (0 : Fin 4) = {1, 2, 3} by decide, Fin.sum_univ_four,
        dualFaceNormal3D_self, add_assoc] using
        dualFaceNormal3D_node_closure (M.elemCoords e) (j := 0) (k := 1) (ℓ := 2) (r := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [show oppositeFaceIndices3D (1 : Fin 4) = {0, 2, 3} by decide, Fin.sum_univ_four,
        dualFaceNormal3D_self, add_assoc] using
        dualFaceNormal3D_node_closure (M.elemCoords e) (j := 1) (k := 0) (ℓ := 2) (r := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [show oppositeFaceIndices3D (2 : Fin 4) = {0, 1, 3} by decide, Fin.sum_univ_four,
        dualFaceNormal3D_self, add_assoc] using
        dualFaceNormal3D_node_closure (M.elemCoords e) (j := 2) (k := 0) (ℓ := 1) (r := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [show oppositeFaceIndices3D (3 : Fin 4) = {0, 1, 2} by decide, Fin.sum_univ_four,
        dualFaceNormal3D_self, add_assoc] using
        dualFaceNormal3D_node_closure (M.elemCoords e) (j := 3) (k := 0) (ℓ := 1) (r := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [ha, ↓reduceIte, smul_zero, add_zero]

/-- At every interior node `j` of a conforming tetrahedral mesh, the lumped directed-area vectors
incident to `j` sum to zero: $\sum_{k \in V} \mathbf{n}_{jk}^{\mathrm{trad}} = 0$. -/
theorem sum_lumpedNormal_eq_zero_of_interior (M : TetrahedralMesh3D V E B)
    {j : V} (hint : M.IsInteriorNode j) : ∑ k : V, M.lumpedNormalTrad j k = 0 := by
  have h := M.sum_lumpedNormal_add_boundary_eq_zero j
  rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right (hint b), smul_zero, add_zero] at h
  exact h

/-- **Equivalence of edge-based and element-based 3D median-dual volumes**:
for every node `j` (interior or boundary), $V_j^{\mathrm{edge}} = V_j^{\mathrm{elm}}$. -/
theorem dualVolumeEdge_eq_elm (M : TetrahedralMesh3D V E B) (j : V) :
    M.dualVolumeEdge j = M.dualVolumeElm j := by
  rw [dualVolumeEdge_def, dualVolumeElm_def,
    M.sum_inner_lumpedNormalTrad j fun k ↦ M.coord k - M.coord j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte]
    simp_rw [← ha, ← elemCoords_apply]; rw [elemVolume_def]
    fin_cases a
    · simpa [Fin.sum_univ_four, dualFaceNormal3D_self, add_assoc] using
        dualVolume3D_eq_one_fourth_signedVolume3D (M.elemCoords e) (j := 0) (k := 1) (ℓ := 2)
          (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [Fin.sum_univ_four, dualFaceNormal3D_self, add_assoc] using
        dualVolume3D_eq_one_fourth_signedVolume3D (M.elemCoords e) (j := 1) (k := 0) (ℓ := 2)
          (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [Fin.sum_univ_four, dualFaceNormal3D_self, add_assoc] using
        dualVolume3D_eq_one_fourth_signedVolume3D (M.elemCoords e) (j := 2) (k := 0) (ℓ := 1)
          (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [Fin.sum_univ_four, dualFaceNormal3D_self, add_assoc] using
        dualVolume3D_eq_one_fourth_signedVolume3D (M.elemCoords e) (j := 3) (k := 0) (ℓ := 1)
          (r := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [ha, ↓reduceIte, mul_zero]

/-- **Global 3D dual-volume partition**: the sum of all nodal median-dual volumes equals the total
signed volume of the mesh, $\sum_{j \in V} V_j^{\mathrm{edge}} = \sum_{E} V_E$. -/
theorem sum_dualVolumeEdge_eq_totalVolume (M : TetrahedralMesh3D V E B) :
    ∑ j : V, M.dualVolumeEdge j = ∑ e : E, M.elemVolume e := by
  simp_rw [M.dualVolumeEdge_eq_elm, dualVolumeElm_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ e : E, (∑ j : V, ∑ a : Fin 4, if M.elem e a = j then M.elemVolume e else 0) =
      4 * M.elemVolume e := fun e ↦ by
    rw [Finset.sum_comm]
    calc ∑ a : Fin 4, ∑ j : V, (if M.elem e a = j then M.elemVolume e else 0)
        = ∑ _a : Fin 4, M.elemVolume e := Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_ite_eq Finset.univ (M.elem e a)]; simp only [Finset.mem_univ, ↓reduceIte]
      _ = 4 * M.elemVolume e := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  simp_rw [hinner, ← Finset.mul_sum]; ring

private lemma local_affine_flux_3D_sum (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    ((2 : ℝ)⁻¹) * (∑ c : Fin 4, ⟪A (p c - p a), dualFaceNormal3D p a c⟫) +
      ((24 : ℝ)⁻¹) * (∑ i ∈ oppositeFaceIndices3D a,
        ⟪A (∑ c ∈ (oppositeFaceIndices3D i).erase a, (p c - p a)), faceNormal3D p i⟫) =
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
        A (EuclideanSpace.single 2 1) 2) * (4 : ℝ)⁻¹ * signedVolume3D p := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases ha with rfl | rfl | rfl | rfl
  · have h := local_affine_flux_3D p A (j := 0) (k := 1) (ℓ := 2) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four, show oppositeFaceIndices3D (0 : Fin 4) = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, dualFaceNormal3D_self,
      inner_zero_right, show (oppositeFaceIndices3D (1 : Fin 4)).erase 0 = {2, 3} by decide,
      show (oppositeFaceIndices3D (2 : Fin 4)).erase 0 = {1, 3} by decide,
      show (oppositeFaceIndices3D (3 : Fin 4)).erase 0 = {1, 2} by decide]; linarith
  · have h := local_affine_flux_3D p A (j := 1) (k := 0) (ℓ := 2) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four, show oppositeFaceIndices3D (1 : Fin 4) = {0, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, dualFaceNormal3D_self,
      inner_zero_right, show (oppositeFaceIndices3D (0 : Fin 4)).erase 1 = {2, 3} by decide,
      show (oppositeFaceIndices3D (2 : Fin 4)).erase 1 = {0, 3} by decide,
      show (oppositeFaceIndices3D (3 : Fin 4)).erase 1 = {0, 2} by decide]; linarith
  · have h := local_affine_flux_3D p A (j := 2) (k := 0) (ℓ := 1) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four, show oppositeFaceIndices3D (2 : Fin 4) = {0, 1, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, dualFaceNormal3D_self,
      inner_zero_right, show (oppositeFaceIndices3D (0 : Fin 4)).erase 2 = {1, 3} by decide,
      show (oppositeFaceIndices3D (1 : Fin 4)).erase 2 = {0, 3} by decide,
      show (oppositeFaceIndices3D (3 : Fin 4)).erase 2 = {0, 1} by decide]; linarith
  · have h := local_affine_flux_3D p A (j := 3) (k := 0) (ℓ := 1) (r := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four, show oppositeFaceIndices3D (3 : Fin 4) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, dualFaceNormal3D_self,
      inner_zero_right, show (oppositeFaceIndices3D (0 : Fin 4)).erase 3 = {1, 2} by decide,
      show (oppositeFaceIndices3D (1 : Fin 4)).erase 3 = {0, 2} by decide,
      show (oppositeFaceIndices3D (2 : Fin 4)).erase 3 = {0, 1} by decide]; linarith

/-- **Exact affine-flux divergence on boundary-closed control volumes**: for EVERY node `j`
(interior or boundary) and every affine flux field $F(x) = F_0 + A x$, the sum of the edge-midpoint
fluxes over all incident edges plus the nodal $(\frac{6}{8}, \frac{1}{8}, \frac{1}{8})$ linear
boundary quadrature flux equals $(\mathrm{tr}\,A)\, V_j^{\mathrm{edge}}$. -/
theorem closedFluxBalance_affine_eq_trace_mul_dualVolume (M : TetrahedralMesh3D V E B)
    (F₀ : EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (j : V) :
    (∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫) + M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j =
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
        A (EuclideanSpace.single 2 1) 2) * M.dualVolumeEdge j := by
  have hedge_split : (∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫) = ⟪F₀ + A (M.coord j), ∑ k : V, M.lumpedNormalTrad j k⟫ +
      ((2 : ℝ)⁻¹) * ∑ k : V, ⟪A (M.coord k - M.coord j), M.lumpedNormalTrad j k⟫ := by
    have hpt : ∀ k : V, ((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))) =
        (F₀ + A (M.coord j)) + ((2 : ℝ)⁻¹) • A (M.coord k - M.coord j) := fun k ↦ by
      rw [map_sub]
      ext c; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
    simp_rw [hpt, inner_add_left, Finset.sum_add_distrib, ← inner_sum, real_inner_smul_left,
      ← Finset.mul_sum]
  have hbdry_split : M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j =
      ⟪F₀ + A (M.coord j),
        ((3 : ℝ)⁻¹) • ∑ b : B, if j ∈ M.bdryVerts b then M.bdryNormal b else 0⟫ +
        ((24 : ℝ)⁻¹) * ∑ b : B, if j ∈ M.bdryVerts b then
          ⟪A (∑ v ∈ (M.bdryVerts b).erase j, (M.coord v - M.coord j)), M.bdryNormal b⟫ else 0 := by
    rw [bdryLinearQuadFlux_def, Finset.smul_sum, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hj : j ∈ M.bdryVerts b
    · simp only [hj, ↓reduceIte]
      have hcard_er : ((M.bdryVerts b).erase j).card = 2 := by
        rw [Finset.card_erase_of_mem hj, M.bdryVerts_card b]
      have hpt : ∀ v : V,
          F₀ + A (M.coord v) = (F₀ + A (M.coord j)) + A (M.coord v - M.coord j) := fun v ↦ by
        rw [map_sub]; ext c; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
      have hsum_er : (∑ v ∈ (M.bdryVerts b).erase j, (F₀ + A (M.coord v))) =
          (2 : ℝ) • (F₀ + A (M.coord j)) +
            A (∑ v ∈ (M.bdryVerts b).erase j, (M.coord v - M.coord j)) := by
        rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib, Finset.sum_const,
          hcard_er, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, ← map_sum]
      have hcomb : (6 / 8 : ℝ) • (F₀ + A (M.coord j)) +
          (1 / 8 : ℝ) • ∑ v ∈ (M.bdryVerts b).erase j, (F₀ + A (M.coord v)) =
          (F₀ + A (M.coord j)) +
            (1 / 8 : ℝ) • A (∑ v ∈ (M.bdryVerts b).erase j, (M.coord v - M.coord j)) := by
        rw [hsum_er]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcomb, inner_add_left, real_inner_smul_left, inner_smul_right, inner_smul_right]; ring
    · simp only [hj, ↓reduceIte, smul_zero, inner_zero_right, mul_zero, add_zero]
  have hconst_zero : ⟪F₀ + A (M.coord j), ∑ k : V, M.lumpedNormalTrad j k⟫ +
      ⟪F₀ + A (M.coord j),
        ((3 : ℝ)⁻¹) • ∑ b : B, if j ∈ M.bdryVerts b then M.bdryNormal b else 0⟫ = 0 := by
    rw [← inner_add_right, M.sum_lumpedNormal_add_boundary_eq_zero j, inner_zero_right]
  have hcancel_const : (∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫) + M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j =
      ((2 : ℝ)⁻¹) * (∑ k : V, ⟪A (M.coord k - M.coord j), M.lumpedNormalTrad j k⟫) +
        ((24 : ℝ)⁻¹) * ∑ b : B, if j ∈ M.bdryVerts b then
          ⟪A (∑ v ∈ (M.bdryVerts b).erase j, (M.coord v - M.coord j)), M.bdryNormal b⟫
          else 0 := by rw [hedge_split, hbdry_split]; linarith
  rw [hcancel_const]
  have hside_match : (∑ b : B, if j ∈ M.bdryVerts b then
        ⟪A (∑ v ∈ (M.bdryVerts b).erase j, (M.coord v - M.coord j)), M.bdryNormal b⟫ else 0) =
      ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then ∑ i ∈ oppositeFaceIndices3D a,
        ⟪A (∑ c ∈ (oppositeFaceIndices3D i).erase a, (M.elemCoords e c - M.elemCoords e a)),
          faceNormal3D (M.elemCoords e) i⟫ else 0 := by
    let Φ : Finset V → EuclideanSpace ℝ (Fin 3) →+ ℝ := fun F ↦
      AddMonoidHom.mk' (fun n ↦ ⟪A (∑ v ∈ F.erase j, (M.coord v - M.coord j)), n⟫)
        (inner_add_right _)
    refine (M.sum_bdry_incident_eq_elem_opp_faces j Φ).trans
      (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
    by_cases ha : M.elem e a = j
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have herase : ((oppositeFaceIndices3D i).image (M.elem e)).erase j =
          ((oppositeFaceIndices3D i).erase a).image (M.elem e) := by
        ext v; simp only [Finset.mem_erase, Finset.mem_image]
        exact ⟨fun ⟨hvj, x, hx, hxv⟩ ↦ ⟨x, ⟨fun hxa ↦ hvj (hxv ▸ hxa ▸ ha), hx⟩, hxv⟩,
          fun ⟨x, ⟨hxa, hx⟩, hxv⟩ ↦
            ⟨fun h ↦ hxa (M.elem_injective e ((hxv.trans h).trans ha.symm)), x, hx, hxv⟩⟩
      change ⟪A (∑ v ∈ ((oppositeFaceIndices3D i).image (M.elem e)).erase j,
          (M.coord v - M.coord j)), faceNormal3D (M.elemCoords e) i⟫ = _
      rw [herase, Finset.sum_image (fun x _ y _ h ↦ M.elem_injective e h)]
      simp only [elemCoords_apply, ha]
    · simp only [ha, ↓reduceIte]
  rw [M.sum_inner_lumpedNormalTrad j fun k ↦ A (M.coord k - M.coord j),
    hside_match, M.dualVolumeEdge_eq_elm j, dualVolumeElm_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [← mul_assoc, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : M.elem e a = j
  · simp only [ha, ↓reduceIte]
    simp_rw [← ha, ← elemCoords_apply]
    rw [elemVolume_def]
    exact local_affine_flux_3D_sum (M.elemCoords e) A a
  · simp only [ha, ↓reduceIte, add_zero]

/-- **Exactness of the 3D edge-based midpoint discretization for affine fluxes at interior nodes**:
for any affine flux field $F(x) = F_0 + A x$, at every interior node `j` the edge-based midpoint
flux sum alone equals $(\mathrm{tr}\,A)\, V_j^{\mathrm{edge}}$. -/
theorem midpointFluxBalance_affine_eq_trace_mul_dualVolume (M : TetrahedralMesh3D V E B)
    (F₀ : EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {j : V} (hint : M.IsInteriorNode j) :
    ∑ k : V, ⟪((2 : ℝ)⁻¹) • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫ =
      (A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
        A (EuclideanSpace.single 2 1) 2) * M.dualVolumeEdge j := by
  have hclosed := M.closedFluxBalance_affine_eq_trace_mul_dualVolume F₀ A j
  rw [M.bdryLinearQuadFlux_eq_zero_of_interior _ hint, add_zero] at hclosed
  exact hclosed

end TetrahedralMesh3D

end Mesh3D

end NumericalAnalysis.SimplicialDual
