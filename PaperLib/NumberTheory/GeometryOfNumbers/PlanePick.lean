module

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.NumberTheory.GeometryOfNumbers.PlaneLattice
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Pick's Theorem for Rank-2 Lattices in Planes of `ℝ³`

This module establishes the three-dimensional rank-`2` lattice version of Pick's Theorem and the
elementary lattice triangle area formula for arbitrary rank-`2` full `ℤ`-lattices inside
two-dimensional subspaces of `EuclideanSpace ℝ (Fin 3)`, specializing to integer plane lattices
`ZLattice.planeIntLattice a b c`:

1. **Plane transport and Pick's theorem (`ZLattice.pick_theorem_plane`,
   `ZLattice.pick_theorem_plane_cross`)**: for any two-dimensional subspace
   `V ≤ EuclideanSpace ℝ (Fin 3)` (`[Fact (Module.finrank ℝ V = 2)]`), any full `ℤ`-lattice
   `Λ : Submodule ℤ V`, any orientation `o : Orientation ℝ V (Fin 2)`, and any strictly positively
   convex polygon `poly : Polygon V n` with vertices in `Λ`,
   `N = μHE[2].real (Subtype.val '' poly.hull ℝ) / ZLattice.covolume Λ + B / 2 + 1`, where `N` and
   `B` count the points of `Λ` in `poly.hull ℝ` and `frontier (poly.hull ℝ)`.
2. **Integer plane lattice specialization (`ZLattice.pick_theorem_planeIntLattice`)**: for
   `(a, b, c) ≠ (0, 0, 0)` and a strictly positively convex lattice polygon in
   `ZLattice.planeSubmodule a b c` with vertices in `ℤ³`, the formula expresses `|P ∩ ℤ³|` via
   `μHE[2].real`, `|∂P ∩ ℤ³|`, `gcd(a, b, c)`, and `√(a² + b² + c²)`.
3. **Elementary lattice triangles (`ZLattice.area_elementary_triangle_eq_half_covolume`)**: any
   affinely independent triple in `Λ` whose convex hull meets `Λ` only at its three vertices has
   area `ZLattice.covolume Λ / 2`, proved via `ZLattice.basisOfParallelepipedInter`.
4. **Sharpness witnesses (`ZLattice.interior_empty_triangle_area_ne_half`,
   `ZLattice.non_integer_lattice_pick_fails`)**: `conv{(0,0,0), (2,0,0), (0,1,0)}` has empty
   relative interior in `ℤ³` yet area `1 ≠ 1 / 2`, and on `2ℤ × 2ℤ × {0}` the square `[0,2]² × {0}`
   has `9` points in `ℤ³` while `Area / covolume + |∂P ∩ ℤ³| / 2 + 1 = 6 ≠ 9`.

## Main declarations

- `ZLattice.euclideanHausdorffMeasure_real_image_hull_eq_signedArea`.
- `ZLattice.pick_theorem_plane`, `ZLattice.pick_theorem_plane_cross`,
  `ZLattice.pick_theorem_planeIntLattice`.
- `ZLattice.area_elementary_triangle_eq_half_covolume`.
- `ZLattice.interior_empty_triangle_area_ne_half`, `ZLattice.non_integer_lattice_pick_fails`.

## References

* Max Aldrich, Daniel Gulbrandsen, Clara Keddy, *Enumerating Integral Points on Triangles in
  $\mathbb{R}^3$*, arXiv:2610.20899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Submodule Module MeasureTheory
open scoped EuclideanGeometry Pointwise Matrix ZLattice

namespace ZLattice

/-! ### Section 1: Area Transport and 3D Rank-2 Lattice Pick's Theorem -/

section PlanePick

private lemma covolume_eq_abs_areaForm {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    [Fact (Module.finrank ℝ V = 2)] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (o : Orientation ℝ V (Fin 2)) (b : Basis (Fin 2) ℤ Λ) :
    ZLattice.covolume Λ = |o.areaForm (b 0 : V) (b 1 : V)| := by
  let B : Basis (Fin 2) ℝ V := b.ofZLatticeBasis ℝ Λ
  let e₀ : OrthonormalBasis (Fin 2) ℝ V := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hvol : o.volumeForm = e₀.toBasis.det :=
    o.volumeForm_robust e₀ (o.finOrthonormalBasis_orientation Nat.two_pos Fact.out)
  have hB_eq : ![B 0, B 1] = ⇑B := by ext i; fin_cases i <;> rfl
  have harea : o.areaForm (b 0 : V) (b 1 : V) = e₀.toBasis.det B := by
    rw [← b.ofZLatticeBasis_apply ℝ Λ 0, ← b.ofZLatticeBasis_apply ℝ Λ 1,
      o.areaForm_to_volumeForm, hvol, hB_eq]
  have hfd : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain B) volume :=
    ZLattice.isAddFundamentalDomain b volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfd,
    ZSpan.measureReal_fundamentalDomain B volume e₀.toBasis,
    e₀.volume_real_fundamentalDomain, mul_one, harea]

private lemma areaForm_eq_covolume_mul_stdPlaneOrientation
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} [Fact (Module.finrank ℝ V = 2)]
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (o : Orientation ℝ V (Fin 2)) (b : Basis (Fin 2) ℤ Λ)
    (hpos : 0 < o.areaForm (b 0 : V) (b 1 : V)) (u v : V) :
    o.areaForm u v =
      ZLattice.covolume Λ *
        EuclideanGeometry.stdPlaneOrientation.areaForm
          (WithLp.toLp 2 (fun i : Fin 2 ↦ (b.ofZLatticeBasis ℝ Λ).repr u i))
          (WithLp.toLp 2 (fun i : Fin 2 ↦ (b.ofZLatticeBasis ℝ Λ).repr v i)) := by
  let B : Basis (Fin 2) ℝ V := b.ofZLatticeBasis ℝ Λ
  have hcov : ZLattice.covolume Λ = o.areaForm (b 0 : V) (b 1 : V) :=
    (covolume_eq_abs_areaForm Λ o b).trans (abs_of_pos hpos)
  have hu : u = B.repr u 0 • (b 0 : V) + B.repr u 1 • (b 1 : V) := by
    conv_lhs => rw [← B.sum_repr u, Fin.sum_univ_two]
    simp [B]
  have hv : v = B.repr v 0 • (b 0 : V) + B.repr v 1 • (b 1 : V) := by
    conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_two]
    simp [B]
  conv_lhs => rw [hu, hv]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    o.areaForm_apply_self, mul_zero, zero_add, add_zero, o.areaForm_swap (b 1 : V) (b 0)]
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, hcov]
  simp only [B]
  ring

private noncomputable def choosePosBasis {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    [Fact (Module.finrank ℝ V = 2)] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (o : Orientation ℝ V (Fin 2)) :
    {b : Basis (Fin 2) ℤ Λ // 0 < o.areaForm (b 0 : V) (b 1 : V)} := by
  classical
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  have hfin : Module.finrank ℝ V = 2 := Fact.out
  let eIdx : Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin 2 :=
    Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, hfin, Fintype.card_fin])
  let b₀ : Basis (Fin 2) ℤ Λ := (Module.Free.chooseBasis ℤ Λ).reindex eIdx
  let B₀ : Basis (Fin 2) ℝ V := b₀.ofZLatticeBasis ℝ Λ
  have hli : LinearIndependent ℝ ![((b₀ 0 : Λ) : V), ((b₀ 1 : Λ) : V)] := by
    have heq : ![((b₀ 0 : Λ) : V), ((b₀ 1 : Λ) : V)] = ⇑B₀ := by
      ext i; fin_cases i <;> simp [B₀]
    rw [heq]
    exact B₀.linearIndependent
  have hne : o.areaForm (b₀ 0 : V) (b₀ 1 : V) ≠ 0 :=
    o.areaForm_ne_zero_iff_linearIndependent.mpr hli
  exact if h : 0 < o.areaForm (b₀ 0 : V) (b₀ 1 : V) then ⟨b₀, h⟩
  else ⟨b₀.reindex (Equiv.swap 0 1), by
    have hneg : o.areaForm (b₀ 0 : V) (b₀ 1 : V) < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    simpa [o.areaForm_swap (b₀ 1 : V) (b₀ 0 : V)] using hneg⟩

/-- Two-dimensional Euclidean Hausdorff real measure of the embedded polygonal convex hull
`Subtype.val '' poly.hull ℝ` in `ℝ³` equals `poly.signedArea o`. -/
theorem euclideanHausdorffMeasure_real_image_hull_eq_signedArea
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} [Fact (Module.finrank ℝ V = 2)]
    {o : Orientation ℝ V (Fin 2)} {n : ℕ} {poly : Polygon V n} (h : poly.IsStrictlyPosConvex o) :
    μHE[2].real (Subtype.val '' poly.hull ℝ) = poly.signedArea o := by
  rw [measureReal_def, isometry_subtypeVal.euclideanHausdorffMeasure_image,
    ← measureReal_def]
  exact h.euclideanHausdorffMeasure_real_hull_eq_signedArea

/-- **3D Rank-2 Lattice Pick's Theorem**: for any two-dimensional subspace
`V ≤ EuclideanSpace ℝ (Fin 3)`, any full `ℤ`-lattice `Λ : Submodule ℤ V`, any orientation
`o : Orientation ℝ V (Fin 2)`, and any strictly positively convex polygon `poly : Polygon V n`
with vertices in `Λ`,
`|(Λ ∩ P)| = Area(P) / covolume(Λ) + |(Λ ∩ ∂P)| / 2 + 1`. -/
theorem pick_theorem_plane {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    [Fact (Module.finrank ℝ V = 2)] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (o : Orientation ℝ V (Fin 2)) {n : ℕ} {poly : Polygon V n}
    (hconv : poly.IsStrictlyPosConvex o) (hvert : ∀ i : Fin n, poly i ∈ (Λ : Set V)) :
    ((Subtype.val '' (Λ : Set V) ∩ Subtype.val '' poly.hull ℝ).ncard : ℝ) =
      μHE[2].real (Subtype.val '' poly.hull ℝ) / ZLattice.covolume Λ +
        ((Subtype.val '' (Λ : Set V) ∩ Subtype.val '' frontier (poly.hull ℝ)).ncard : ℝ) / 2 +
          1 := by
  obtain ⟨b, hb_pos⟩ := choosePosBasis Λ o
  let B : Basis (Fin 2) ℝ V := b.ofZLatticeBasis ℝ Λ
  let φ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  have hφ_apply : ∀ u : V, φ u = WithLp.toLp 2 (fun i : Fin 2 ↦ B.repr u i) := fun _ ↦ rfl
  have hφ_area : ∀ u v : V,
      o.areaForm u v =
        ZLattice.covolume Λ * EuclideanGeometry.stdPlaneOrientation.areaForm (φ u) (φ v) :=
    fun u v ↦ areaForm_eq_covolume_mul_stdPlaneOrientation Λ o b hb_pos u v
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  let poly₂ : Polygon (EuclideanSpace ℝ (Fin 2)) n := poly.map φ
  have hconv₂ : poly₂.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨hconv.three_le, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      Polygon.map_apply, Polygon.map_apply, Polygon.map_apply, ← map_sub, ← map_sub]
    have hV : 0 < o.areaForm (poly.edgeVec i) (poly k - poly i) :=
      Polygon.mem_openEdgeHalfPlane_iff.mp (hconv.vertex_mem_openEdgeHalfPlane i k hki hkr)
    rw [Polygon.edgeVec_def, vsub_eq_sub, hφ_area] at hV
    exact pos_of_mul_pos_right hV hcov_pos.le
  have hφ_mem : ∀ x : V,
      x ∈ (Λ : Set V) ↔
        φ x ∈ (PaperLib.EuclideanLattice.stdIntLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x ↦ by
      rw [SetLike.mem_coe, SetLike.mem_coe, ← b.ofZLatticeBasis_span ℝ Λ,
        B.mem_span_iff_repr_mem ℤ, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
      refine forall_congr' fun i ↦ ?_
      simp only [Set.mem_range, eq_intCast, hφ_apply, PiLp.toLp_apply]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩
  have hlat₂ : poly₂.IsLatticePolygon := by
    rw [Polygon.isLatticePolygon_iff]
    intro i
    have hmem : φ (poly i) ∈ (PaperLib.EuclideanLattice.stdIntLattice 2 : Set _) :=
      (hφ_mem (poly i)).mp (hvert i)
    rw [EuclideanLattice.coe_stdIntLattice_eq_range_intToEuclidean] at hmem
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, by rw [Polygon.map_apply, hz]⟩
  have hpick₂ := hconv₂.pick_theorem hlat₂
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hconv.three_le
  have harea_eq : μHE[2].real (Subtype.val '' poly.hull ℝ) =
      ZLattice.covolume Λ * volume.real (poly₂.hull ℝ) := by
    rw [euclideanHausdorffMeasure_real_image_hull_eq_signedArea hconv,
      hconv₂.measureReal_hull_eq_signedArea,
      poly.signedArea_eq_sum_vertex o ⟨0, hn0⟩,
      poly₂.signedArea_eq_sum_vertex EuclideanGeometry.stdPlaneOrientation ⟨0, hn0⟩,
      mul_left_comm _ 2⁻¹]
    refine congrArg ((2⁻¹ : ℝ) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [poly₂, Polygon.map_apply, vsub_eq_sub, ← map_sub]
    exact hφ_area _ _
  have hφ_hull : poly₂.hull ℝ = φ '' poly.hull ℝ := Polygon.hull_map φ.toAffineMap poly
  let φₕ : V ≃ₜ EuclideanSpace ℝ (Fin 2) := φ.toContinuousLinearEquiv.toHomeomorph
  have hφ_fr : frontier (poly₂.hull ℝ) = φ '' frontier (poly.hull ℝ) := by
    rw [hφ_hull]
    exact (φₕ.image_frontier (poly.hull ℝ)).symm
  have hcard_transport : ∀ S : Set V,
      (Subtype.val '' (Λ : Set V) ∩ Subtype.val '' S).ncard =
        (Polygon.latticePoints (φ '' S)).ncard := by
    intro S
    rw [← Set.image_inter Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    have himg : φ '' ((Λ : Set V) ∩ S) =
        (PaperLib.EuclideanLattice.stdIntLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∩ φ '' S := by
      rw [Set.image_inter φ.injective]
      congr 1
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hφ_mem x).mp hx,
        fun hy ↦ ⟨φ.symm y, (hφ_mem (φ.symm y)).mpr (by simpa using hy), φ.apply_symm_apply y⟩⟩
    rw [← Set.ncard_image_of_injective ((Λ : Set V) ∩ S) φ.injective, himg]
    have hlat_img : AlgebraicGeometry.intToEuclidean 2 '' Polygon.latticePoints (φ '' S) =
        (PaperLib.EuclideanLattice.stdIntLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∩ φ '' S := by
      ext y
      rw [EuclideanLattice.coe_stdIntLattice_eq_range_intToEuclidean]
      simp only [Set.mem_image, Polygon.mem_latticePoints, Set.mem_inter_iff, Set.mem_range]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨⟨z, hzy⟩, hzy ▸ hz⟩,
        fun ⟨⟨z, hzy⟩, hy⟩ ↦ ⟨z, hzy.symm ▸ hy, hzy⟩⟩
    rw [← hlat_img,
      Set.ncard_image_of_injective _ (AlgebraicGeometry.intToEuclidean_injective 2)]
  have hcard_hull := hφ_hull ▸ hcard_transport (poly.hull ℝ)
  have hcard_fr := hφ_fr ▸ hcard_transport (frontier (poly.hull ℝ))
  rw [hcard_hull, hcard_fr, harea_eq, mul_div_cancel_left₀ _ hcov_pos.ne', hpick₂]
  ring

/-- **Cross-product form of 3D Rank-2 Lattice Pick's Theorem**: writes `ZLattice.covolume Λ`
explicitly as the norm of the cross product `((b 0 : V) : ℝ³) × ((b 1 : V) : ℝ³)` for any
`ℤ`-basis `b : Basis (Fin 2) ℤ Λ`. -/
theorem pick_theorem_plane_cross {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    [Fact (Module.finrank ℝ V = 2)] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Basis (Fin 2) ℤ Λ) (o : Orientation ℝ V (Fin 2)) {n : ℕ} {poly : Polygon V n}
    (hconv : poly.IsStrictlyPosConvex o) (hvert : ∀ i : Fin n, poly i ∈ (Λ : Set V)) :
    ((Subtype.val '' (Λ : Set V) ∩ Subtype.val '' poly.hull ℝ).ncard : ℝ) =
      μHE[2].real (Subtype.val '' poly.hull ℝ) /
          ‖WithLp.toLp 2 (((b 0 : V) : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
            ((b 1 : V) : EuclideanSpace ℝ (Fin 3)).ofLp)‖ +
        ((Subtype.val '' (Λ : Set V) ∩ Subtype.val '' frontier (poly.hull ℝ)).ncard : ℝ) / 2 +
          1 := by
  rw [← covolume_eq_norm_cross Λ b]
  exact pick_theorem_plane Λ o hconv hvert

private lemma image_planeIntLattice_inter_eq {a b c : ℤ} (S : Set (planeSubmodule a b c)) :
    Subtype.val '' (planeIntLattice a b c : Set (planeSubmodule a b c)) ∩ Subtype.val '' S =
      (PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' S := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, mem_planeIntLattice_iff]
  refine ⟨fun ⟨⟨v, hv_int, hvx⟩, hvS⟩ ↦ ⟨hvx ▸ hv_int, hvS⟩,
    fun ⟨hx_int, v, hvS, hvx⟩ ↦ ?_⟩
  refine ⟨⟨v, ?_, hvx⟩, ⟨v, hvS, hvx⟩⟩
  rwa [hvx]

/-- **3D Lattice Pick's Theorem on an Integer Plane**: for `planeSubmodule a b c` of dimension `2`
and any strictly positively convex polygon `poly : Polygon (planeSubmodule a b c) n` with vertices
in `ℤ³`,
`|P ∩ ℤ³| = gcd(a, b, c) * Area(P) / √(a² + b² + c²) + |∂P ∩ ℤ³| / 2 + 1`. -/
theorem pick_theorem_planeIntLattice {a b c : ℤ}
    [Fact (Module.finrank ℝ (planeSubmodule a b c) = 2)]
    (o : Orientation ℝ (planeSubmodule a b c) (Fin 2)) {n : ℕ}
    {poly : Polygon (planeSubmodule a b c) n} (hconv : poly.IsStrictlyPosConvex o)
    (hvert : ∀ i : Fin n,
      (poly i : EuclideanSpace ℝ (Fin 3)) ∈ PaperLib.EuclideanLattice.stdIntLattice 3) :
    (((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' poly.hull ℝ).ncard : ℝ) =
      (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℝ) *
          μHE[2].real (Subtype.val '' poly.hull ℝ) /
          Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) +
        (((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
            Subtype.val '' frontier (poly.hull ℝ)).ncard : ℝ) / 2 + 1 := by
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := ne_zero_of_finrank_planeSubmodule_eq_two Fact.out
  have : IsZLattice ℝ (planeIntLattice a b c) := isZLattice_planeIntLattice hne
  have hvert' : ∀ i : Fin n, poly i ∈ (planeIntLattice a b c : Set (planeSubmodule a b c)) :=
    fun i ↦ mem_planeIntLattice_iff.mpr (hvert i)
  have hpick := pick_theorem_plane (planeIntLattice a b c) o hconv hvert'
  rw [image_planeIntLattice_inter_eq, image_planeIntLattice_inter_eq,
    covolume_planeIntLattice hne, div_div_eq_mul_div, mul_comm (μHE[2].real _)] at hpick
  exact hpick

end PlanePick

/-! ### Section 2: Elementary Lattice Triangles -/

section ElementaryTriangle

private lemma triangle_closedInterior_eq_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : Affine.Triangle ℝ V) :
    t.closedInterior = convexHull ℝ ({t.points 0, t.points 1, t.points 2} : Set V) := by
  rw [← t.convexHull_eq_closedInterior]
  congr 1; ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hy ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rcases hy with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **Elementary lattice triangle area theorem**: if `p₀, p₁, p₂` are affinely independent points
of a rank-`2` full `ℤ`-lattice `Λ ⊆ V` (`finrank ℝ V = 2`) such that
`convexHull ℝ {p₀, p₁, p₂} ∩ Λ = {p₀, p₁, p₂}`, then
`μHE[2].real (Subtype.val '' convexHull ℝ {p₀, p₁, p₂}) = ZLattice.covolume Λ / 2`. -/
theorem area_elementary_triangle_eq_half_covolume
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} [Fact (Module.finrank ℝ V = 2)]
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {p₀ p₁ p₂ : V} (haff : AffineIndependent ℝ ![p₀, p₁, p₂])
    (hp₀ : p₀ ∈ Λ) (hp₁ : p₁ ∈ Λ) (hp₂ : p₂ ∈ Λ)
    (hpts : convexHull ℝ ({p₀, p₁, p₂} : Set V) ∩ (Λ : Set V) = {p₀, p₁, p₂}) :
    μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) =
      ZLattice.covolume Λ / 2 := by
  let u : V := p₁ - p₀
  let v : V := p₂ - p₀
  have hu : u ∈ Λ := Λ.sub_mem hp₁ hp₀
  have hv : v ∈ Λ := Λ.sub_mem hp₂ hp₀
  have hli : LinearIndependent ℝ ![u, v] := by
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0).mp haff
    let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
      ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun ⟨i, hi⟩ ↦ i.pred hi,
        fun i ↦ Fin.pred_succ i, fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi)⟩
    have hfam : (fun i : Fin 2 ↦ ![p₀, p₁, p₂] (e i) -ᵥ ![p₀, p₁, p₂] 0) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [← hfam]
    exact h0.comp e e.injective
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v]) := by
    have hfin : Module.finrank ℝ V = 2 := Fact.out
    have htop := Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, hfin]))
    exact htop.ge
  let b : Basis (Fin 2) ℝ V := Basis.mk hli hsp
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  have hb_mem : ∀ i : Fin 2, b i ∈ Λ := fun i ↦ by
    fin_cases i
    · simpa [hb0] using hu
    · simpa [hb1] using hv
  have hinter : parallelepiped ℝ b ∩ (Λ : Set V) ⊆ parallelepipedVertices b := by
    have hsub_le_one : ∀ x ∈ parallelepiped ℝ b ∩ (Λ : Set V),
        ∀ c : Fin 2 → ℝ, (0 ≤ c 0 ∧ c 0 ≤ 1) → (0 ≤ c 1 ∧ c 1 ≤ 1) →
          c 0 + c 1 ≤ 1 → x = c 0 • u + c 1 • v →
          x = 0 ∨ x = u ∨ x = v := by
      intro x ⟨_, hx_Λ⟩ c hc0 hc1 hsum hx_eq
      have hpx_hull : p₀ + x ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) := by
        let t : Affine.Triangle ℝ V := ⟨![p₀, p₁, p₂], haff⟩
        have ht_hull : t.closedInterior = convexHull ℝ ({p₀, p₁, p₂} : Set V) :=
          triangle_closedInterior_eq_convexHull t
        rw [← ht_hull]
        let w : Fin 3 → ℝ := ![1 - c 0 - c 1, c 0, c 1]
        have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
        have hcomb : Finset.univ.affineCombination ℝ t.points w = p₀ + x := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
          change (1 - c 0 - c 1) • p₀ + c 0 • p₁ + c 1 • p₂ = p₀ + x
          rw [hx_eq]
          dsimp [u, v]
          module
        rw [← hcomb]
        refine (t.affineCombination_mem_closedInterior_iff hw_sum).mpr fun i ↦ ?_
        fin_cases i
        · dsimp [w]; constructor <;> linarith
        · dsimp [w]; constructor <;> linarith
        · dsimp [w]; constructor <;> linarith
      have hpx_mem : p₀ + x ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) ∩ (Λ : Set V) :=
        ⟨hpx_hull, Λ.add_mem hp₀ hx_Λ⟩
      rw [hpts] at hpx_mem
      rcases hpx_mem with h0 | h1 | h2
      · left; exact add_eq_left.mp h0
      · right; left; dsimp [u]; exact eq_sub_of_add_eq' h1
      · right; right; dsimp [v]; exact eq_sub_of_add_eq' h2
    rintro x ⟨hx_par, hx_Λ⟩
    rw [mem_parallelepiped_iff] at hx_par
    obtain ⟨c, ⟨hc_lo, hc_hi⟩, rfl⟩ := hx_par
    have hc0 : 0 ≤ c 0 ∧ c 0 ≤ 1 := ⟨hc_lo 0, hc_hi 0⟩
    have hc1 : 0 ≤ c 1 ∧ c 1 ≤ 1 := ⟨hc_lo 1, hc_hi 1⟩
    have hsum_eq : ∑ i : Fin 2, c i • b i = c 0 • u + c 1 • v := by
      rw [Fin.sum_univ_two, hb0, hb1]
    rw [hsum_eq]
    rw [hsum_eq] at hx_Λ
    by_cases hsum : c 0 + c 1 ≤ 1
    · rcases hsub_le_one (c 0 • u + c 1 • v)
          ⟨by rw [← hsum_eq, mem_parallelepiped_iff]; exact ⟨c, ⟨hc_lo, hc_hi⟩, rfl⟩, hx_Λ⟩ c
          hc0 hc1 hsum rfl with h0 | h1 | h2
      · rw [h0]; exact zero_mem_parallelepipedVertices b
      · rw [h1, ← hb0]; exact apply_mem_parallelepipedVertices b 0
      · rw [h2, ← hb1]; exact apply_mem_parallelepipedVertices b 1
    · push Not at hsum
      let x' : V := u + v - (c 0 • u + c 1 • v)
      let c' : Fin 2 → ℝ := ![1 - c 0, 1 - c 1]
      have hx'_par : x' ∈ parallelepiped ℝ b := by
        rw [mem_parallelepiped_iff]
        refine ⟨c', ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
        · fin_cases i <;> change (0 : ℝ) ≤ c' _ <;> dsimp [c'] <;> linarith [hc0.2, hc1.2]
        · fin_cases i <;> change c' _ ≤ (1 : ℝ) <;> dsimp [c'] <;> linarith [hc0.1, hc1.1]
        · rw [Fin.sum_univ_two, hb0, hb1]
          dsimp [x', c']
          module
      have hx'_Λ : x' ∈ (Λ : Set V) := Λ.sub_mem (Λ.add_mem hu hv) hx_Λ
      have hx'_eq : x' = c' 0 • u + c' 1 • v := by
        dsimp [x', c']
        module
      rcases hsub_le_one x' ⟨hx'_par, hx'_Λ⟩ c'
          (by dsimp [c']; constructor <;> linarith [hc0.1, hc0.2])
          (by dsimp [c']; constructor <;> linarith [hc1.1, hc1.2])
          (by dsimp [c']; linarith) hx'_eq with h0 | h1 | h2
      · have hx_uv : c 0 • u + c 1 • v = u + v := by
          dsimp [x'] at h0; exact (sub_eq_zero.mp h0).symm
        rw [hx_uv, mem_parallelepipedVertices_iff]
        refine ⟨Finset.univ, ?_⟩
        rw [Fin.sum_univ_two, hb0, hb1]
      · have hx_v : c 0 • u + c 1 • v = v := by
          calc c 0 • u + c 1 • v
              = (u + v) - (u + v - (c 0 • u + c 1 • v)) := by abel
            _ = (u + v) - u := by rw [show u + v - (c 0 • u + c 1 • v) = u from h1]
            _ = v := by abel
        rw [hx_v, ← hb1]
        exact apply_mem_parallelepipedVertices b 1
      · have hx_u : c 0 • u + c 1 • v = u := by
          calc c 0 • u + c 1 • v
              = (u + v) - (u + v - (c 0 • u + c 1 • v)) := by abel
            _ = (u + v) - v := by rw [show u + v - (c 0 • u + c 1 • v) = v from h2]
            _ = u := by abel
        rw [hx_u, ← hb0]
        exact apply_mem_parallelepipedVertices b 0
  let bℤ : Basis (Fin 2) ℤ Λ := basisOfParallelepipedInter b Λ hb_mem hinter
  let o : Orientation ℝ V (Fin 2) := b.orientation
  let t : Affine.Triangle ℝ V := ⟨![p₀, p₁, p₂], haff⟩
  have ht_hull : t.closedInterior = convexHull ℝ ({p₀, p₁, p₂} : Set V) :=
    triangle_closedInterior_eq_convexHull t
  have hvol_img : μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) = t.volume := by
    rw [measureReal_def, isometry_subtypeVal.euclideanHausdorffMeasure_image, ← measureReal_def,
      ← ht_hull, t.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
  have hcov : ZLattice.covolume Λ = |o.areaForm u v| := by
    rw [covolume_eq_abs_areaForm Λ o bℤ]
    simp [bℤ, hb0, hb1]
  rw [hvol_img, ← t.abs_signedArea_toPolygon_eq_volume o, Polygon.signedArea_three]
  change |2⁻¹ * o.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀)| = ZLattice.covolume Λ / 2
  rw [vsub_eq_sub, vsub_eq_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), ← hcov]
  ring

end ElementaryTriangle

/-! ### Section 3: Sharpness Witnesses -/

section Witnesses

private noncomputable def plane001Basis : OrthonormalBasis (Fin 2) ℝ (planeSubmodule 0 0 1) := by
  let v : Fin 2 → planeSubmodule 0 0 1 :=
    ![⟨!₂[1, 0, 0], by simp⟩, ⟨!₂[0, 1, 0], by simp⟩]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change inner ℝ (!₂[(1 : ℝ), 0, 0]) !₂[1, 0, 0] = 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · change inner ℝ (!₂[(1 : ℝ), 0, 0]) !₂[0, 1, 0] = 0
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · change inner ℝ (!₂[(0 : ℝ), 1, 0]) !₂[1, 0, 0] = 0
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · change inner ℝ (!₂[(0 : ℝ), 1, 0]) !₂[0, 1, 0] = 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hfin : Module.finrank ℝ (planeSubmodule 0 0 1) = 2 := Fact.out
    have htop := Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hv.linearIndependent).trans (by rw [Fintype.card_fin, hfin]))
    exact htop.ge
  exact OrthonormalBasis.mk hv hsp

private lemma plane001Basis_apply (i : Fin 2) :
    ((plane001Basis i : planeSubmodule 0 0 1) : EuclideanSpace ℝ (Fin 3)) =
      if i = 0 then !₂[1, 0, 0] else !₂[0, 1, 0] := by
  fin_cases i
  · simp [plane001Basis, OrthonormalBasis.coe_mk]
  · simp [plane001Basis, OrthonormalBasis.coe_mk]

private noncomputable def plane001Orientation : Orientation ℝ (planeSubmodule 0 0 1) (Fin 2) :=
  plane001Basis.toBasis.orientation

private lemma plane001Orientation_def :
    plane001Orientation = plane001Basis.toBasis.orientation := rfl

private lemma plane001Orientation_areaForm (u v : planeSubmodule 0 0 1) :
    plane001Orientation.areaForm u v =
      (u : EuclideanSpace ℝ (Fin 3)) 0 * (v : EuclideanSpace ℝ (Fin 3)) 1 -
        (u : EuclideanSpace ℝ (Fin 3)) 1 * (v : EuclideanSpace ℝ (Fin 3)) 0 := by
  rw [plane001Orientation_def, Orientation.areaForm_to_volumeForm,
    Orientation.volumeForm_robust _ plane001Basis rfl, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_three,
    plane001Basis_apply, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

/-- **Sharpness witness for the elementary triangle hypothesis**: inside `planeSubmodule 0 0 1`,
the lattice triangle `conv{(0,0,0), (2,0,0), (0,1,0)}` has empty relative interior in
`planeIntLattice 0 0 1` yet has area `1 ≠ ZLattice.covolume (planeIntLattice 0 0 1) / 2`. -/
theorem interior_empty_triangle_area_ne_half :
    let V := planeSubmodule 0 0 1
    let Λ := planeIntLattice 0 0 1
    let p₀ : V := ⟨!₂[0, 0, 0], by simp [V]⟩
    let p₁ : V := ⟨!₂[2, 0, 0], by simp [V]⟩
    let p₂ : V := ⟨!₂[0, 1, 0], by simp [V]⟩
    AffineIndependent ℝ ![p₀, p₁, p₂] ∧
      p₀ ∈ Λ ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ ∧
      interior (convexHull ℝ ({p₀, p₁, p₂} : Set V)) ∩ (Λ : Set V) = ∅ ∧
      μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) = 1 ∧
      μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) ≠
        ZLattice.covolume Λ / 2 := by
  have hne : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 ∨ (1 : ℤ) ≠ 0 := Or.inr (Or.inr one_ne_zero)
  intro V Λ p₀ p₁ p₂
  have harea_pos : 0 < plane001Orientation.areaForm (p₁ - p₀) (p₂ - p₀) := by
    rw [plane001Orientation_areaForm]
    simp [p₀, p₁, p₂]
  have haff : AffineIndependent ℝ ![p₀, p₁, p₂] :=
    (plane001Orientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp harea_pos.ne'
  have hp₀ : p₀ ∈ Λ := by
    rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    intro i; fin_cases i <;> exact ⟨0, by simp [p₀]⟩
  have hp₁ : p₁ ∈ Λ := by
    rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    intro i; fin_cases i
    exacts [⟨2, by simp [p₁]⟩, ⟨0, by simp [p₁]⟩, ⟨0, by simp [p₁]⟩]
  have hp₂ : p₂ ∈ Λ := by
    rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    intro i; fin_cases i
    exacts [⟨0, by simp [p₂]⟩, ⟨1, by simp [p₂]⟩, ⟨0, by simp [p₂]⟩]
  have hint_empty : interior (convexHull ℝ ({p₀, p₁, p₂} : Set V)) ∩ (Λ : Set V) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_int, hx_Λ⟩ ↦ ?_
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    let e₁ : V := ⟨!₂[0, 1, 0], by simp [V]⟩
    have he₁_norm : ‖e₁‖ = 1 := by
      change ‖(!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1
      rw [EuclideanSpace.norm_eq]
      norm_num [Fin.sum_univ_three]
    let d : V := (r / 2) • e₁
    have hd_norm : ‖d‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
      linarith
    have hm_mem : x - d ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using hd_norm)
    have hp_mem : x + d ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using hd_norm)
    have hy_bounds : ∀ y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V),
        0 ≤ (y : EuclideanSpace ℝ (Fin 3)) 1 ∧ (y : EuclideanSpace ℝ (Fin 3)) 1 ≤ 1 := by
      let S : Set V := {y | 0 ≤ (y : EuclideanSpace ℝ (Fin 3)) 1 ∧
        (y : EuclideanSpace ℝ (Fin 3)) 1 ≤ 1}
      have hconvS : Convex ℝ S := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [S, Set.mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul_of_tower,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        exact ⟨by nlinarith, by nlinarith⟩
      refine convexHull_min ?_ hconvS
      rintro y (rfl | rfl | rfl) <;> simp [S, p₀, p₁, p₂]
    have hd1 : (d : EuclideanSpace ℝ (Fin 3)) 1 = r / 2 := by
      change ((r / 2) • !₂[(0 : ℝ), 1, 0]) 1 = r / 2
      simp
    have hx_gt : 0 < (x : EuclideanSpace ℝ (Fin 3)) 1 := by
      have hm_lo := (hy_bounds (x - d) hm_mem).1
      simp only [Submodule.coe_sub, PiLp.sub_apply] at hm_lo
      linarith
    have hx_lt : (x : EuclideanSpace ℝ (Fin 3)) 1 < 1 := by
      have hp_hi := (hy_bounds (x + d) hp_mem).2
      simp only [Submodule.coe_add, PiLp.add_apply] at hp_hi
      linarith
    rw [SetLike.mem_coe, mem_planeIntLattice_iff,
      PaperLib.EuclideanLattice.mem_stdIntLattice_iff] at hx_Λ
    obtain ⟨z, hz⟩ := hx_Λ 1
    rw [hz] at hx_gt hx_lt
    have hz1 : 0 < z := Int.cast_pos.mp hx_gt
    have hz2 : z < 1 := by exact_mod_cast hx_lt
    omega
  have harea : μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) = 1 := by
    let t : Affine.Triangle ℝ V := ⟨![p₀, p₁, p₂], haff⟩
    have ht_hull : t.closedInterior = convexHull ℝ ({p₀, p₁, p₂} : Set V) :=
      triangle_closedInterior_eq_convexHull t
    rw [measureReal_def, isometry_subtypeVal.euclideanHausdorffMeasure_image, ← measureReal_def,
      ← ht_hull, ← t.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      ← t.abs_signedArea_toPolygon_eq_volume plane001Orientation, Polygon.signedArea_three]
    change |2⁻¹ * plane001Orientation.areaForm (p₁ - p₀) (p₂ - p₀)| = 1
    rw [plane001Orientation_areaForm]
    simp [p₀, p₁, p₂]
  have hcov : ZLattice.covolume Λ = 1 := by
    rw [show Λ = planeIntLattice 0 0 1 from rfl, covolume_planeIntLattice hne]
    norm_num
  refine ⟨haff, hp₀, hp₁, hp₂, hint_empty, harea, ?_⟩
  rw [harea, hcov]
  norm_num

/-- **Sharpness witness for the full integer lattice hypothesis**: on the sublattice
`2ℤ × 2ℤ × {0} ⊊ planeIntLattice 0 0 1`, the square `[0, 2] × [0, 2] × {0}` has lattice
vertices, area `4`, covolume `4`, `9` ambient points in `ℤ³`, and `8` boundary points in `ℤ³`,
so `9 ≠ 4 / 4 + 8 / 2 + 1 = 6`. -/
theorem non_integer_lattice_pick_fails :
    let V := planeSubmodule 0 0 1
    let Λ₂ : Submodule ℤ V := (2 : ℤ) • planeIntLattice 0 0 1
    let poly : Polygon V 4 :=
      ⟨![⟨!₂[0, 0, 0], by simp [V]⟩, ⟨!₂[2, 0, 0], by simp [V]⟩,
        ⟨!₂[2, 2, 0], by simp [V]⟩, ⟨!₂[0, 2, 0], by simp [V]⟩]⟩
    ∃ (o : Orientation ℝ V (Fin 2)) (hdisc : DiscreteTopology Λ₂),
      @IsZLattice ℝ _ V _ _ Λ₂ hdisc ∧
      poly.IsStrictlyPosConvex o ∧
      (∀ i : Fin 4, poly i ∈ (Λ₂ : Set V)) ∧
      μHE[2].real (Subtype.val '' poly.hull ℝ) = 4 ∧
      ZLattice.covolume Λ₂ = 4 ∧
      ((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' poly.hull ℝ).ncard = 9 ∧
      ((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' frontier (poly.hull ℝ)).ncard = 8 ∧
      (((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
          Subtype.val '' poly.hull ℝ).ncard : ℝ) ≠
        μHE[2].real (Subtype.val '' poly.hull ℝ) / ZLattice.covolume Λ₂ +
          (((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
              Subtype.val '' frontier (poly.hull ℝ)).ncard : ℝ) / 2 + 1 := by
  have hne : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 ∨ (1 : ℤ) ≠ 0 := Or.inr (Or.inr one_ne_zero)
  have : IsZLattice ℝ (planeIntLattice 0 0 1) := isZLattice_planeIntLattice hne
  intro V Λ₂ poly
  let B₂ : Basis (Fin 2) ℝ V :=
    plane001Basis.toBasis.isUnitSMul (fun _ ↦ two_ne_zero.isUnit)
  have hB0 : B₂ 0 = (2 : ℝ) • plane001Basis 0 := by simp [B₂, Basis.isUnitSMul_apply]
  have hB1 : B₂ 1 = (2 : ℝ) • plane001Basis 1 := by simp [B₂, Basis.isUnitSMul_apply]
  have hΛ₂_eq : Λ₂ = Submodule.span ℤ (Set.range B₂) := by
    ext x
    rw [B₂.mem_span_iff_repr_mem ℤ]
    change x ∈ (2 : ℤ) • planeIntLattice 0 0 1 ↔ _
    rw [Submodule.mem_smul_pointwise_iff_exists]
    have hx_repr : ∀ (y : V) (i : Fin 2),
        B₂.repr y i = (y : EuclideanSpace ℝ (Fin 3)) i.castSucc / 2 := by
      intro y i
      have hy_plane : (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hm := mem_planeSubmodule_iff.mp y.property
        simpa using hm
      have hy_eq : y = ((y : EuclideanSpace ℝ (Fin 3)) 0 / 2) • B₂ 0 +
          ((y : EuclideanSpace ℝ (Fin 3)) 1 / 2) • B₂ 1 := by
        ext j
        fin_cases j <;> simp [hB0, hB1, plane001Basis_apply, hy_plane]
      conv_lhs => rw [hy_eq]
      fin_cases i <;> simp
    simp only [hx_repr]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff] at hy
      obtain ⟨z, hz⟩ := hy i.castSucc
      refine ⟨z, ?_⟩
      have hcoord : (((2 : ℤ) • y : V) : EuclideanSpace ℝ (Fin 3)) i.castSucc =
          2 * (z : ℝ) := by
        simp [zsmul_eq_mul, hz]
      rw [hcoord, mul_div_cancel_left₀ _ two_ne_zero]
      simp
    · intro h
      choose z hz using h
      let y : V := ⟨!₂[(z 0 : ℝ), (z 1 : ℝ), 0], by simp [V]⟩
      have hy_lat : y ∈ planeIntLattice 0 0 1 := by
        rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
        intro i; fin_cases i
        · exact ⟨z 0, by simp [y]⟩
        · exact ⟨z 1, by simp [y]⟩
        · exact ⟨0, by simp [y]⟩
      refine ⟨y, hy_lat, ?_⟩
      ext j
      have hx2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hm := mem_planeSubmodule_iff.mp x.property
        simpa using hm
      fin_cases j
      · have h0 := hz 0
        have hx0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 2 * (z 0 : ℝ) := by
          simp only [eq_intCast, Fin.castSucc_zero] at h0
          linarith
        simp [y, hx0, zsmul_eq_mul]
      · have h1 := hz 1
        have hx1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 2 * (z 1 : ℝ) := by
          simp only [eq_intCast, Fin.castSucc_one] at h1
          linarith
        simp [y, hx1, zsmul_eq_mul]
      · simp [y, hx2]
  have hdisc₂ : DiscreteTopology Λ₂ := by
    rw [hΛ₂_eq]
    infer_instance
  have hlat₂ : IsZLattice ℝ Λ₂ :=
    ⟨by rw [hΛ₂_eq]; exact ZSpan.span_top B₂⟩
  have hconv : poly.IsStrictlyPosConvex plane001Orientation := by
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      plane001Orientation_areaForm]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
    all_goals first
      | exact (hki rfl).elim
      | exact (hkr (by decide)).elim
      | simp [poly, Fin.add_def]
  have hvert : ∀ i : Fin 4, poly i ∈ (Λ₂ : Set V) := by
    intro i; rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]; fin_cases i
    · refine ⟨⟨!₂[0, 0, 0], by simp [V]⟩, ?_, Subtype.ext (by ext j; fin_cases j <;> simp [poly])⟩
      rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
      intro j; fin_cases j <;> exact ⟨0, by simp⟩
    · refine ⟨⟨!₂[1, 0, 0], by simp [V]⟩, ?_, Subtype.ext ?_⟩
      · rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
        intro j; fin_cases j
        exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
      · ext j; change ((2 : ℤ) • !₂[(1 : ℝ), 0, 0]) j = (poly 1 : EuclideanSpace ℝ (Fin 3)) j
        fin_cases j <;> norm_num [poly, zsmul_eq_mul]
    · refine ⟨⟨!₂[1, 1, 0], by simp [V]⟩, ?_, Subtype.ext ?_⟩
      · rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
        intro j; fin_cases j
        exacts [⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
      · ext j; change ((2 : ℤ) • !₂[(1 : ℝ), 1, 0]) j = (poly 2 : EuclideanSpace ℝ (Fin 3)) j
        fin_cases j <;> norm_num [poly, zsmul_eq_mul]
    · refine ⟨⟨!₂[0, 1, 0], by simp [V]⟩, ?_, Subtype.ext ?_⟩
      · rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
        intro j; fin_cases j
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
      · ext j; change ((2 : ℤ) • !₂[(0 : ℝ), 1, 0]) j = (poly 3 : EuclideanSpace ℝ (Fin 3)) j
        fin_cases j <;> norm_num [poly, zsmul_eq_mul]
  have harea : μHE[2].real (Subtype.val '' poly.hull ℝ) = 4 := by
    rw [euclideanHausdorffMeasure_real_image_hull_eq_signedArea hconv,
      Polygon.signedArea_four_eq_diag, plane001Orientation_areaForm]
    simp [poly]; norm_num
  have hcov : ZLattice.covolume Λ₂ = 4 := by
    let b₂ℤ : Basis (Fin 2) ℤ Λ₂ :=
      (Basis.span (B₂.linearIndependent.restrict_scalars' ℤ)).map
        (LinearEquiv.ofEq _ _ hΛ₂_eq.symm)
    rw [covolume_eq_norm_cross Λ₂ b₂ℤ]
    have h0 : ((b₂ℤ 0 : V) : EuclideanSpace ℝ (Fin 3)) = !₂[2, 0, 0] := by
      simp only [b₂ℤ, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
      rw [hB0, Submodule.coe_smul, plane001Basis_apply]; ext j; fin_cases j <;> norm_num
    have h1 : ((b₂ℤ 1 : V) : EuclideanSpace ℝ (Fin 3)) = !₂[0, 2, 0] := by
      simp only [b₂ℤ, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
      rw [hB1, Submodule.coe_smul, plane001Basis_apply]; ext j; fin_cases j <;> norm_num
    rw [h0, h1]
    have hcross : (!₂[(2 : ℝ), 0, 0]).ofLp ⨯₃ (!₂[(0 : ℝ), 2, 0]).ofLp = ![(0 : ℝ), 0, 4] := by
      ext j; simp only [cross_apply]; fin_cases j <;> simp; norm_num
    rw [hcross, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    norm_num; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhull_box : ∀ x : V, x ∈ poly.hull ℝ ↔
      0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 0 ∧ (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 2 ∧
      0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 1 ∧ (x : EuclideanSpace ℝ (Fin 3)) 1 ≤ 2 := by
    intro x
    rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
    simp only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub]
    simp_rw [plane001Orientation_areaForm]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx2, hy0, hy2⟩ i ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [poly, finRotate_apply] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · fin_cases i <;> (simp only [poly, finRotate_apply]; norm_num; linarith)
  have hpts_hull : (PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
      Subtype.val '' poly.hull ℝ =
      Set.range (fun p : Fin 3 × Fin 3 ↦ !₂[(p.1.val : ℝ), (p.2.val : ℝ), 0]) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe,
      PaperLib.EuclideanLattice.mem_stdIntLattice_iff, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨hx_int, v, hv_hull, rfl⟩
      have hbox := (hhull_box v).mp hv_hull
      have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hm := mem_planeSubmodule_iff.mp v.property
        simpa using hm
      obtain ⟨z0, hz0⟩ := hx_int 0
      obtain ⟨z1, hz1⟩ := hx_int 1
      have hz0_bd : 0 ≤ z0 ∧ z0 ≤ 2 :=
        ⟨by exact_mod_cast (by linarith [hbox.1, hz0] : (0 : ℝ) ≤ z0),
         by exact_mod_cast (by linarith [hbox.2.1, hz0] : (z0 : ℝ) ≤ 2)⟩
      have hz1_bd : 0 ≤ z1 ∧ z1 ≤ 2 :=
        ⟨by exact_mod_cast (by linarith [hbox.2.2.1, hz1] : (0 : ℝ) ≤ z1),
         by exact_mod_cast (by linarith [hbox.2.2.2, hz1] : (z1 : ℝ) ≤ 2)⟩
      refine ⟨(⟨z0.toNat, by omega⟩, ⟨z1.toNat, by omega⟩), ?_⟩
      ext j; fin_cases j
      · change (z0.toNat : ℝ) = (v : EuclideanSpace ℝ (Fin 3)) 0
        rw [hz0]; exact_mod_cast Int.toNat_of_nonneg hz0_bd.1
      · change (z1.toNat : ℝ) = (v : EuclideanSpace ℝ (Fin 3)) 1
        rw [hz1]; exact_mod_cast Int.toNat_of_nonneg hz1_bd.1
      · exact hv2.symm
    · rintro ⟨⟨p1, p2⟩, rfl⟩
      refine ⟨fun i ↦ ?_, ⟨!₂[(p1.val : ℝ), (p2.val : ℝ), 0], by simp [V]⟩, ?_, rfl⟩
      · fin_cases i
        · exact ⟨(p1.val : ℤ), by simp⟩
        · exact ⟨(p2.val : ℤ), by simp⟩
        · exact ⟨0, by simp⟩
      · rw [hhull_box]
        refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_⟩
        · change (p1.val : ℝ) ≤ 2; exact_mod_cast Nat.lt_succ_iff.mp p1.isLt
        · change (p2.val : ℝ) ≤ 2; exact_mod_cast Nat.lt_succ_iff.mp p2.isLt
  have hncard_hull :
      ((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' poly.hull ℝ).ncard = 9 := by
    have hinj : Function.Injective
        (fun p : Fin 3 × Fin 3 ↦ !₂[(p.1.val : ℝ), (p.2.val : ℝ), 0]) := by
      intro p q hpq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hpq
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hpq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
      exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    rw [hpts_hull, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin]
  have hpts_fr : (PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
      Subtype.val '' frontier (poly.hull ℝ) =
      (Set.range (fun p : Fin 3 × Fin 3 ↦ !₂[(p.1.val : ℝ), (p.2.val : ℝ), 0])) \
        {!₂[(1 : ℝ), 1, 0]} := by
    have hfr_sub : frontier (poly.hull ℝ) ⊆ poly.hull ℝ :=
      poly.isCompact_hull.isClosed.frontier_subset
    have h1_int : ⟨!₂[(1 : ℝ), 1, 0], by simp [V]⟩ ∈ interior (poly.hull ℝ) := by
      rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
      intro i
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
        plane001Orientation_areaForm]
      fin_cases i <;> simp [poly, finRotate_apply] <;> norm_num
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_int, v, hv_fr, rfl⟩
      have hv_in : (v : EuclideanSpace ℝ (Fin 3)) ∈
          (PaperLib.EuclideanLattice.stdIntLattice 3 : Set _) ∩ Subtype.val '' poly.hull ℝ :=
        ⟨hx_int, v, hfr_sub hv_fr, rfl⟩
      rw [hpts_hull] at hv_in
      refine ⟨hv_in, fun heq ↦ hv_fr.2 ?_⟩
      have hv_eq : v = ⟨!₂[1, 1, 0], by simp [V]⟩ := Subtype.ext heq
      exact hv_eq ▸ h1_int
    · rintro ⟨hx_range, hx_ne⟩
      have hx_in : x ∈ (PaperLib.EuclideanLattice.stdIntLattice 3 : Set _) ∩
          Subtype.val '' poly.hull ℝ :=
        hpts_hull ▸ hx_range
      refine ⟨hx_in.1, ?_⟩
      obtain ⟨v, hv_hull, rfl⟩ := hx_in.2
      refine ⟨v, ⟨subset_closure hv_hull, fun hv_int ↦ hx_ne ?_⟩, rfl⟩
      rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter] at hv_int
      have h0 := hv_int 0; have h1 := hv_int 1; have h2 := hv_int 2; have h3 := hv_int 3
      simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub]
        at h0 h1 h2 h3
      rw [plane001Orientation_areaForm] at h0 h1 h2 h3
      simp only [poly, finRotate_apply] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      obtain ⟨⟨p1, p2⟩, hp⟩ := hx_range
      have hp0 : (v : EuclideanSpace ℝ (Fin 3)) 0 = (p1.val : ℝ) :=
        (congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) hp).symm
      have hp1 : (v : EuclideanSpace ℝ (Fin 3)) 1 = (p2.val : ℝ) :=
        (congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) hp).symm
      have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hm := mem_planeSubmodule_iff.mp v.property
        simpa using hm
      have hp1_val : p1.val = 1 := by
        have hgt0 : 0 < (p1.val : ℝ) := by linarith
        have hlt2 : (p1.val : ℝ) < 2 := by linarith
        have : 0 < p1.val := by exact_mod_cast hgt0
        have : p1.val < 2 := by exact_mod_cast hlt2
        omega
      have hp2_val : p2.val = 1 := by
        have hgt0 : 0 < (p2.val : ℝ) := by linarith
        have hlt2 : (p2.val : ℝ) < 2 := by linarith
        have : 0 < p2.val := by exact_mod_cast hgt0
        have : p2.val < 2 := by exact_mod_cast hlt2
        omega
      ext j; fin_cases j
      · simp [hp0, hp1_val]
      · simp [hp1, hp2_val]
      · simp [hv2]
  have hncard_fr :
      ((PaperLib.EuclideanLattice.stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        Subtype.val '' frontier (poly.hull ℝ)).ncard = 8 := by
    have h1_mem : !₂[(1 : ℝ), 1, 0] ∈
        Set.range (fun p : Fin 3 × Fin 3 ↦ !₂[(p.1.val : ℝ), (p.2.val : ℝ), 0]) :=
      ⟨(1, 1), by ext j; fin_cases j <;> simp⟩
    rw [hpts_fr, Set.ncard_sdiff_singleton_of_mem h1_mem, ← hpts_hull, hncard_hull]
  refine ⟨plane001Orientation, hdisc₂, hlat₂, hconv, hvert, harea, hcov, hncard_hull, hncard_fr, ?_⟩
  rw [hncard_hull, hncard_fr, harea, hcov]
  norm_num

end Witnesses

end ZLattice
