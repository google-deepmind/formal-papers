module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Convex.Body

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Closed Unit Balls, Gram–Schmidt Expansions, Babai Prefix Rounding, and Orthogonality Defect

Coordinate-free Geometry of Numbers and Gram–Schmidt lattice basis infrastructure extending
`PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski` and
`PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction`:

- **Closed unit ball convex bodies and Euclidean successive minima**: `ConvexBody.closedUnitBall E`
  and `ZLattice.euclideanSuccessiveMin L i` in any finite-dimensional real normed space `E`,
  together with isometric lattice pushforwards `ZLattice.mapLinearIsometryEquiv e L` preserving
  discreteness, full-lattice structure, Euclidean successive minima, and inner-product covolume.
- **Partial Gram–Schmidt projections, squared-norm expansions, and Babai prefix rounding**:
  `ZLattice.gsoPartialVec`, unconditional squared-norm identities in the Gram–Schmidt basis over
  any real inner product space, and top-down Babai nearest-plane integer prefix rounding bounding
  the squared norm of a prefix-reduced basis vector by `‖bᵢ*‖² + (1 / 4) ∑_{j < i} ‖bⱼ*‖²`.
- **Squared orthogonality defect and Gram/covolume bridge**: `ZLattice.orthogonalityDefect`
  (defining the squared defect `∏ᵢ (‖bᵢ‖² / ‖bᵢ*‖²)`, the square of the textbook defect
  `∏ᵢ (‖bᵢ‖ / ‖bᵢ*‖)`), positivity and Hadamard lower bound `1 ≤ orthogonalityDefect b` for
  linearly independent families, exact Gram determinant identity `∏ᵢ ‖bᵢ*‖² = det(gram ℝ b)`
  without linear independence hypotheses, covolume identities for `ℤ`-bases of full lattices, and
  planar orthonormal and sheared benchmarks.

## Main declarations

- `ConvexBody.closedUnitBall` (re-exported from `TauCeti.Analysis.Convex.Body`),
  `ConvexBody.gauge_closedUnitBall`, `ConvexBody.closedUnitBall_euclideanSpace_eq`,
  `ConvexBody.map_closedUnitBall_linearIsometryEquiv`.
- `ZLattice.euclideanSuccessiveMin`,
  `ZLattice.exists_linearIndependent_norm_eq_euclideanSuccessiveMin`,
  `ZLattice.mem_span_image_Iio_of_norm_lt_euclideanSuccessiveMin`,
  `ZLattice.euclideanSuccessiveMin_le_iff`, `ZLattice.euclideanSuccessiveMin_zero_le_norm`,
  `ZLattice.euclideanSuccessiveMin_euclideanSpace_eq`.
- `ZLattice.mapLinearIsometryEquiv`, `ZLattice.discreteTopology_mapLinearIsometryEquiv`,
  `ZLattice.isZLattice_mapLinearIsometryEquiv`,
  `ZLattice.euclideanSuccessiveMin_mapLinearIsometryEquiv`,
  `ZLattice.covolume_mapLinearIsometryEquiv`.
- `ZLattice.gsoPartialVec`, `ZLattice.gsoVec_norm_sq_le_norm_sq`,
  `ZLattice.norm_sq_sum_smul_eq_sum_gsoVec`, `ZLattice.norm_sq_sum_zsmul_eq_sum_gsoVec`,
  `ZLattice.norm_sq_sum_Iic_zsmul_eq_sum_gsoVec`,
  `ZLattice.exists_int_prefix_gso_coeff_abs_le_half`.
- `ZLattice.orthogonalityDefect`, `ZLattice.orthogonalityDefect_pos`,
  `ZLattice.one_le_orthogonalityDefect`, `ZLattice.prod_gsoVec_norm_sq_eq_det_gram`,
  `ZLattice.prod_gsoVec_norm_sq_eq_covolume_sq`,
  `ZLattice.orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq`,
  `ZLattice.orthogonalityDefect_basisFun_fin_two`,
  `ZLattice.orthogonalityDefect_sheared_fin_two`.

## References

* Christian Porter, *Strongly Reduced Lattice Bases*, arXiv:2304.12135 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

/-! ## Closed Unit Ball Convex Body in Finite-Dimensional Normed Spaces -/

namespace ConvexBody

section ClosedUnitBallExplicit

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Definitional unfolding of `ConvexBody.closedUnitBall`. -/
theorem closedUnitBall_def :
    closedUnitBall E = ⟨Metric.closedBall 0 1, convex_closedBall 0 1,
      isCompact_closedBall 0 1, Metric.nonempty_closedBall.mpr zero_le_one⟩ :=
  ConvexBody.ext (by rw [coe_closedUnitBall, coe_mk])

/-- The origin lies in the interior of `ConvexBody.closedUnitBall E`. -/
theorem zero_mem_interior_closedUnitBall :
    (0 : E) ∈ interior (closedUnitBall E : Set E) := by
  rw [coe_closedUnitBall]
  exact mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

end ClosedUnitBallExplicit

section ClosedUnitBallImplicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Membership in `ConvexBody.closedUnitBall E` is equivalent to `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem _root_.PaperLib.ConvexBody.mem_closedUnitBall {x : E} : x ∈ closedUnitBall E ↔ ‖x‖ ≤ 1 := by
  rw [← SetLike.mem_coe, coe_closedUnitBall, Metric.mem_closedBall, dist_zero_right]

/-- `ConvexBody.closedUnitBall E` is origin-symmetric. -/
theorem neg_mem_closedUnitBall {x : E} (hx : x ∈ closedUnitBall E) :
    -x ∈ closedUnitBall E := by
  rw [PaperLib.ConvexBody.mem_closedUnitBall, norm_neg]
  exact PaperLib.ConvexBody.mem_closedUnitBall.mp hx

/-- The Minkowski gauge of `ConvexBody.closedUnitBall E` equals the norm on `E`. -/
theorem gauge_closedUnitBall (x : E) :
    gauge (closedUnitBall E : Set E) x = ‖x‖ := by
  rw [coe_closedUnitBall, gauge_closedBall zero_le_one, div_one]

/-- A linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` maps `ConvexBody.closedUnitBall E` onto
`ConvexBody.closedUnitBall F`. -/
@[simp]
theorem map_closedUnitBall_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    (closedUnitBall E).map (e.toContinuousLinearEquiv : E →L[ℝ] F) = closedUnitBall F := by
  refine ConvexBody.ext <| Set.ext fun y ↦ ?_
  rw [ConvexBody.coe_map, Set.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rw [SetLike.mem_coe, PaperLib.ConvexBody.mem_closedUnitBall, ← hxy]
    exact (e.norm_map x).le.trans (PaperLib.ConvexBody.mem_closedUnitBall.mp hx)
  · rw [SetLike.mem_coe, PaperLib.ConvexBody.mem_closedUnitBall, e.symm.norm_map]
    exact PaperLib.ConvexBody.mem_closedUnitBall.mp hy

end ClosedUnitBallImplicit

/-- On `EuclideanSpace ℝ (Fin d)`, `ConvexBody.closedUnitBall` coincides with
`ConvexBody.euclideanUnitBall d`. -/
@[simp]
theorem closedUnitBall_euclideanSpace_eq (d : ℕ) :
    closedUnitBall (EuclideanSpace ℝ (Fin d)) = euclideanUnitBall d :=
  ConvexBody.ext (by rw [coe_closedUnitBall, coe_euclideanUnitBall])

end ConvexBody

/-! ## Euclidean Successive Minima and Isometric Lattice Transport -/

namespace ZLattice

section EuclideanSuccessiveMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `i`-th Euclidean (norm-ball) successive minimum `λᵢ(L) = λᵢ(L, B₁)` of a `ℤ`-submodule
`L` in a finite-dimensional real normed space `E`, indexed from `0`. -/
noncomputable def euclideanSuccessiveMin (L : Submodule ℤ E)
    (i : Fin (Module.finrank ℝ E)) : ℝ :=
  ZLattice.successiveMin L (ConvexBody.closedUnitBall E) i

/-- Definitional unfolding of `ZLattice.euclideanSuccessiveMin`. -/
theorem euclideanSuccessiveMin_def (L : Submodule ℤ E) (i : Fin (Module.finrank ℝ E)) :
    euclideanSuccessiveMin L i = successiveMin L (ConvexBody.closedUnitBall E) i := (rfl)

/-- Every Euclidean successive minimum is nonnegative. -/
theorem euclideanSuccessiveMin_nonneg (L : Submodule ℤ E) (i : Fin (Module.finrank ℝ E)) :
    0 ≤ euclideanSuccessiveMin L i :=
  successiveMin_nonneg L (ConvexBody.closedUnitBall E) i

/-- For a full discrete `ℤ`-lattice `L` in `E`, every Euclidean successive minimum is strictly
positive. -/
theorem euclideanSuccessiveMin_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    0 < euclideanSuccessiveMin L i :=
  successiveMin_pos L (ConvexBody.zero_mem_interior_closedUnitBall E) i

/-- For a full discrete `ℤ`-lattice `L` in `E`, the Euclidean successive minima form a monotone
nondecreasing sequence. -/
theorem monotone_euclideanSuccessiveMin (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    Monotone (euclideanSuccessiveMin L) :=
  monotone_successiveMin L (ConvexBody.zero_mem_interior_closedUnitBall E)

/-- Simultaneous attainment of all Euclidean successive minima: for a full discrete `ℤ`-lattice
`L` in `E`, there exist `ℝ`-linearly independent vectors `a : Fin (finrank ℝ E) → E` in `L` with
`‖a i‖ = euclideanSuccessiveMin L i` for every `i`. -/
theorem exists_linearIndependent_norm_eq_euclideanSuccessiveMin (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ a : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ a ∧
      ∀ i, a i ∈ L ∧ ‖a i‖ = euclideanSuccessiveMin L i := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L
    (ConvexBody.zero_mem_interior_closedUnitBall E)
  refine ⟨a, ha, fun i ↦ ⟨(haL i).1, ?_⟩⟩
  rw [← ConvexBody.gauge_closedUnitBall, euclideanSuccessiveMin_def, (haL i).2]

/-- If `a` is an `ℝ`-linearly independent family of lattice vectors with
`‖a i‖ ≤ euclideanSuccessiveMin L i` for all `i`, then every lattice vector `v ∈ L` of norm
strictly below `euclideanSuccessiveMin L j` lies in `span ℝ (a '' Set.Iio j)`. -/
theorem mem_span_image_Iio_of_norm_lt_euclideanSuccessiveMin {L : Submodule ℤ E}
    {a : Fin (Module.finrank ℝ E) → E} (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ L)
    (han : ∀ i, ‖a i‖ ≤ euclideanSuccessiveMin L i) {j : Fin (Module.finrank ℝ E)} {v : E}
    (hvL : v ∈ L) (hv : ‖v‖ < euclideanSuccessiveMin L j) :
    v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  refine mem_span_image_Iio_of_gauge_lt_successiveMin
    (ConvexBody.zero_mem_interior_closedUnitBall E) ha haL (fun i ↦ ?_) hvL ?_
  · rw [ConvexBody.gauge_closedUnitBall, ← euclideanSuccessiveMin_def]
    exact han i
  · rw [ConvexBody.gauge_closedUnitBall, ← euclideanSuccessiveMin_def]
    exact hv

/-- Norm threshold characterization of `ZLattice.euclideanSuccessiveMin`: for `t ≥ 0` and a full
discrete `ℤ`-lattice `L` in `E`, `euclideanSuccessiveMin L i ≤ t` if and only if `L` contains
`i + 1` `ℝ`-linearly independent vectors of norm at most `t`. -/
theorem euclideanSuccessiveMin_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {i : Fin (Module.finrank ℝ E)} {t : ℝ} (ht : 0 ≤ t) :
    euclideanSuccessiveMin L i ≤ t ↔
      ∃ v : Fin (i + 1) → E, LinearIndependent ℝ v ∧ ∀ j, v j ∈ L ∧ ‖v j‖ ≤ t := by
  rcases ht.eq_or_lt with rfl | htpos
  · exact iff_of_false (euclideanSuccessiveMin_pos L i).not_ge
      fun ⟨v, hv, hvL⟩ ↦ hv.ne_zero 0 (norm_le_zero_iff.mp (hvL 0).2)
  · rw [euclideanSuccessiveMin_def,
      successiveMin_le_iff L (ConvexBody.zero_mem_interior_closedUnitBall E) htpos.le]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦
      and_congr_right fun _ ↦ ?_
    rw [← ConvexBody.gauge_le_iff_mem_smul (ConvexBody.zero_mem_interior_closedUnitBall E) htpos,
      ConvexBody.gauge_closedUnitBall]

/-- Every nonzero vector `v` in a full discrete `ℤ`-lattice `L` in `E` (`0 < finrank ℝ E`) has
norm at least the first Euclidean successive minimum. -/
theorem euclideanSuccessiveMin_zero_le_norm (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) {v : E} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    euclideanSuccessiveMin L ⟨0, hE⟩ ≤ ‖v‖ := by
  have hmem : v ∈ ‖v‖ • (ConvexBody.closedUnitBall E : Set E) := by
    rw [← ConvexBody.gauge_le_iff_mem_smul (ConvexBody.zero_mem_interior_closedUnitBall E)
      (norm_pos_iff.mpr hv0), ConvexBody.gauge_closedUnitBall]
  exact (successiveMin_zero_le_iff L (ConvexBody.zero_mem_interior_closedUnitBall E) hE
    (norm_nonneg v)).mpr ⟨v, hvL, hv0, hmem⟩

/-- On `EuclideanSpace ℝ (Fin d)`, `ZLattice.euclideanSuccessiveMin L i` coincides with
`ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d) i`. -/
@[simp]
theorem euclideanSuccessiveMin_euclideanSpace_eq {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    euclideanSuccessiveMin L i = successiveMin L (ConvexBody.euclideanUnitBall d) i := by
  rw [euclideanSuccessiveMin_def, ConvexBody.closedUnitBall_euclideanSpace_eq]

end EuclideanSuccessiveMin

section MapLinearIsometryEquiv

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pushforward of a `ℤ`-submodule `L` of `E` along a real linear isometric equivalence
`e : E ≃ₗᵢ[ℝ] F`. -/
def mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) : Submodule ℤ F :=
  L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)

/-- Definitional unfolding of `ZLattice.mapLinearIsometryEquiv`. -/
theorem mapLinearIsometryEquiv_def (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    mapLinearIsometryEquiv e L = L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) := (rfl)

/-- Membership in `ZLattice.mapLinearIsometryEquiv e L` via `e.symm`. -/
@[simp, grind =]
theorem mem_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) {y : F} :
    y ∈ mapLinearIsometryEquiv e L ↔ e.symm y ∈ L := by
  rw [mapLinearIsometryEquiv_def, Submodule.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  change e x = y at hxy
  rwa [← hxy, e.symm_apply_apply]

/-- Existential characterization of membership in `ZLattice.mapLinearIsometryEquiv e L`. -/
theorem mem_mapLinearIsometryEquiv_iff_exists (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) {y : F} :
    y ∈ mapLinearIsometryEquiv e L ↔ ∃ x ∈ L, e x = y :=
  Submodule.mem_map

/-- `ZLattice.mapLinearIsometryEquiv e L` equals the lattice pullback `ZLattice.comap` along
`e.symm`. -/
theorem mapLinearIsometryEquiv_eq_comap (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    mapLinearIsometryEquiv e L = ZLattice.comap ℝ L e.symm.toLinearEquiv.toLinearMap := by
  ext y
  rw [mem_mapLinearIsometryEquiv, ZLattice.mem_comap]
  rfl

/-- Pushing forward along the identity linear isometric equivalence is the identity on
`ℤ`-submodules. -/
@[simp]
theorem mapLinearIsometryEquiv_refl (L : Submodule ℤ E) :
    mapLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) L = L := by
  ext x
  rw [mem_mapLinearIsometryEquiv]
  rfl

/-- Pushing forward along a composition `e₁.trans e₂` composes the lattice pushforwards. -/
theorem mapLinearIsometryEquiv_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e₁ : E ≃ₗᵢ[ℝ] F) (e₂ : F ≃ₗᵢ[ℝ] G) (L : Submodule ℤ E) :
    mapLinearIsometryEquiv (e₁.trans e₂) L =
      mapLinearIsometryEquiv e₂ (mapLinearIsometryEquiv e₁ L) := by
  ext z
  simp

/-- Pushing forward along `e` and then `e.symm` recovers `L`. -/
@[simp]
theorem mapLinearIsometryEquiv_symm_apply (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    mapLinearIsometryEquiv e.symm (mapLinearIsometryEquiv e L) = L := by
  rw [← mapLinearIsometryEquiv_trans, LinearIsometryEquiv.self_trans_symm,
    mapLinearIsometryEquiv_refl]

/-- Pushing a discrete `ℤ`-submodule forward along a real linear isometric equivalence preserves
the discrete topology. -/
theorem discreteTopology_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] : DiscreteTopology (mapLinearIsometryEquiv e L) := by
  rw [mapLinearIsometryEquiv_eq_comap]
  infer_instance

/-- Typeclass instance for discreteness of `ZLattice.mapLinearIsometryEquiv e L`. -/
instance instDiscreteTopologyMapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] : DiscreteTopology (mapLinearIsometryEquiv e L) :=
  discreteTopology_mapLinearIsometryEquiv e L

/-- Pushing a full discrete `ℤ`-lattice forward along a real linear isometric equivalence yields a
full `ℤ`-lattice. -/
theorem isZLattice_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (mapLinearIsometryEquiv e L) := by
  refine ⟨?_⟩
  rw [congrArg SetLike.coe (mapLinearIsometryEquiv_eq_comap e L)]
  exact IsZLattice.span_top

/-- Typeclass instance for `IsZLattice ℝ (ZLattice.mapLinearIsometryEquiv e L)`. -/
instance instIsZLatticeMapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (mapLinearIsometryEquiv e L) :=
  isZLattice_mapLinearIsometryEquiv e L

/-- Linear isometric equivalences preserve all Euclidean successive minima. -/
theorem euclideanSuccessiveMin_mapLinearIsometryEquiv [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    {i : Fin (Module.finrank ℝ E)} {j : Fin (Module.finrank ℝ F)} (hij : (i : ℕ) = j) :
    euclideanSuccessiveMin (mapLinearIsometryEquiv e L) j = euclideanSuccessiveMin L i := by
  rw [euclideanSuccessiveMin_def, euclideanSuccessiveMin_def,
    ← ConvexBody.map_closedUnitBall_linearIsometryEquiv e, mapLinearIsometryEquiv_def]
  exact successiveMin_map L (ConvexBody.closedUnitBall E)
    (f := (e.toContinuousLinearEquiv : E →L[ℝ] F)) e.injective hij

/-- Cast-indexed `simp` form of `ZLattice.euclideanSuccessiveMin_mapLinearIsometryEquiv`. -/
@[simp]
theorem euclideanSuccessiveMin_mapLinearIsometryEquiv_cast [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    (i : Fin (Module.finrank ℝ E)) :
    euclideanSuccessiveMin (mapLinearIsometryEquiv e L)
      (Fin.cast e.toLinearEquiv.finrank_eq i) = euclideanSuccessiveMin L i :=
  euclideanSuccessiveMin_mapLinearIsometryEquiv e L rfl

end Normed

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` between finite-dimensional real inner product
spaces preserves the canonical covolume of every full discrete `ℤ`-lattice `L`. -/
@[simp]
theorem covolume_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    covolume (mapLinearIsometryEquiv e L) volume = covolume L volume := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let eL : L ≃ₗ[ℤ] mapLinearIsometryEquiv e L :=
    { toFun := fun x ↦ ⟨e x, by simp [x.property]⟩
      invFun := fun y ↦ ⟨e.symm y, mem_mapLinearIsometryEquiv e L |>.mp y.property⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e (x₁ : E) (x₂ : E))
      map_smul' := fun r x ↦ Subtype.ext (map_zsmul e r (x : E))
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y) }
  let b' := b.map eL
  have hgram : Matrix.gram ℝ (fun i ↦ (b' i : F)) = Matrix.gram ℝ (fun i ↦ (b i : E)) := by
    ext i j
    change inner ℝ (e (b i)) (e (b j)) = inner ℝ (b i : E) (b j : E)
    exact e.inner_map_map (b i) (b j)
  have hsq : covolume (mapLinearIsometryEquiv e L) volume ^ 2 = covolume L volume ^ 2 := by
    rw [covolume_sq_eq_det_gram (mapLinearIsometryEquiv e L) b', hgram,
      covolume_sq_eq_det_gram L b]
  exact (sq_eq_sq₀ (covolume_pos (mapLinearIsometryEquiv e L) volume).le
    (covolume_pos L volume).le).mp hsq

end InnerProduct

end MapLinearIsometryEquiv

/-! ## Partial Gram–Schmidt Projections, Squared-Norm Expansions, and Babai Prefix Rounding -/

section GSOExpansionAndBabai

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The partial Gram–Schmidt projection `bᵢ - ∑_{k < j} μᵢₖ bₖ*` of `b i` orthogonal to the first
`j` Gram–Schmidt vectors of `b`. -/
noncomputable def gsoPartialVec (b : Fin d → E) (i j : Fin d) : E :=
  b i - ∑ k ∈ Finset.Iio j, gsoMu b i k • gsoVec b k

/-- Definitional unfolding of `ZLattice.gsoPartialVec`. -/
theorem gsoPartialVec_def (b : Fin d → E) (i j : Fin d) :
    gsoPartialVec b i j = b i - ∑ k ∈ Finset.Iio j, gsoMu b i k • gsoVec b k := (rfl)

/-- At `j = 0`, no Gram–Schmidt terms are subtracted: `gsoPartialVec b i 0 = b i`. -/
@[simp]
theorem gsoPartialVec_zero (b : Fin d → E) (i : Fin d) (hd : 0 < d) :
    gsoPartialVec b i ⟨0, hd⟩ = b i := by
  rw [gsoPartialVec_def, show Finset.Iio (⟨0, hd⟩ : Fin d) = ∅ by ext k; simp [Fin.lt_def]]
  simp

/-- At `j = i`, the partial Gram–Schmidt projection equals the full Gram–Schmidt vector
`gsoVec b i`. -/
@[simp]
theorem gsoPartialVec_self (b : Fin d → E) (i : Fin d) :
    gsoPartialVec b i i = gsoVec b i := by
  rw [gsoPartialVec_def, gsoVec_eq_sub_sum]

/-- Orthogonal expansion of `ZLattice.gsoPartialVec b i j` for `j ≤ i` in terms of `gsoVec b`. -/
theorem gsoPartialVec_eq_gsoVec_add_sum (b : Fin d → E) {i j : Fin d} (hji : j ≤ i) :
    gsoPartialVec b i j = gsoVec b i + ∑ k ∈ Finset.Ico j i, gsoMu b i k • gsoVec b k := by
  have hunion : Finset.Iio j ∪ Finset.Ico j i = Finset.Iio i := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico]
    exact ⟨fun h ↦ h.elim (fun hkj ↦ hkj.trans_le hji) And.right,
      fun hki ↦ lt_or_ge k j |>.imp_right fun hjk ↦ ⟨hjk, hki⟩⟩
  have hdisj : Disjoint (Finset.Iio j) (Finset.Ico j i) :=
    Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦
      (Finset.mem_Iio.mp hk₁).not_ge (Finset.mem_Ico.mp hk₂).1
  rw [gsoPartialVec_def, eq_gsoVec_add_sum b i, ← hunion, Finset.sum_union hdisj]
  abel

private lemma norm_sq_sum_smul_gsoVec_finset (b : Fin d → E) (s : Finset (Fin d))
    (c : Fin d → ℝ) :
    ‖∑ k ∈ s, c k • gsoVec b k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← sq]
  · intro l _ hlk
    rw [gsoVec_orthogonal b hlk.symm, mul_zero, mul_zero]
  · intro hnot
    exact absurd hk hnot

/-- Squared norm of `ZLattice.gsoPartialVec b i j` for `j ≤ i` (no linear-independence hypothesis
required). -/
theorem norm_sq_gsoPartialVec (b : Fin d → E) {i j : Fin d} (hji : j ≤ i) :
    ‖gsoPartialVec b i j‖ ^ 2 =
      ‖gsoVec b i‖ ^ 2 + ∑ k ∈ Finset.Ico j i, gsoMu b i k ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  let c : Fin d → ℝ := fun k ↦ if k = i then 1 else gsoMu b i k
  have hmem : i ∉ Finset.Ico j i := by simp
  have hexp : gsoPartialVec b i j = ∑ k ∈ insert i (Finset.Ico j i), c k • gsoVec b k := by
    rw [gsoPartialVec_eq_gsoVec_add_sum b hji, Finset.sum_insert hmem]
    simp only [c, ↓reduceIte, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(Finset.mem_Ico.mp hk).2.ne]
  rw [hexp, norm_sq_sum_smul_gsoVec_finset, Finset.sum_insert hmem]
  simp only [c, ↓reduceIte, one_pow, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [(Finset.mem_Ico.mp hk).2.ne]

/-- Exact Pythagorean decomposition `‖b i‖² = ‖bᵢ*‖² + ∑_{k < i} μᵢₖ² ‖bₖ*‖²` (valid for every
indexed family `b`, with no linear-independence assumption). -/
theorem norm_sq_eq_gsoVec_norm_sq_add_sum (b : Fin d → E) (i : Fin d) :
    ‖b i‖ ^ 2 = ‖gsoVec b i‖ ^ 2 + ∑ k ∈ Finset.Iio i, gsoMu b i k ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact i.elim0
  · have h := norm_sq_gsoPartialVec b (i := i) (j := ⟨0, hd⟩) (Nat.zero_le i.val)
    rw [gsoPartialVec_zero b i hd] at h
    rw [h]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp [Fin.le_def]

/-- Every Gram–Schmidt vector has squared norm at most the squared norm of the corresponding input
vector (`‖gsoVec b i‖ ^ 2 ≤ ‖b i‖ ^ 2`). -/
theorem gsoVec_norm_sq_le_norm_sq (b : Fin d → E) (i : Fin d) :
    ‖gsoVec b i‖ ^ 2 ≤ ‖b i‖ ^ 2 := by
  rw [norm_sq_eq_gsoVec_norm_sq_add_sum b i]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Exact upper-unitriangular coordinate expansion of `∑ i, x i • b i` in the Gram–Schmidt family
`gsoVec b` (requiring no linear-independence hypothesis on `b`). -/
theorem sum_smul_eq_sum_gsoVec (b : Fin d → E) (x : Fin d → ℝ) :
    ∑ i : Fin d, x i • b i =
      ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
  calc ∑ j : Fin d, x j • b j
      = ∑ j : Fin d, x j • (gsoVec b j + ∑ i ∈ Finset.Iio j, gsoMu b j i • gsoVec b i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← eq_gsoVec_add_sum b j]
    _ = ∑ i : Fin d, x i • gsoVec b i +
          ∑ j : Fin d, ∑ i ∈ Finset.Iio j, (x j * gsoMu b j i) • gsoVec b i := by
        simp_rw [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    _ = ∑ i : Fin d, x i • gsoVec b i +
          ∑ i : Fin d, (∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
        congr 1
        calc ∑ j : Fin d, ∑ i ∈ Finset.Iio j, (x j * gsoMu b j i) • gsoVec b i
            = ∑ j : Fin d, ∑ i : Fin d,
                if i < j then (x j * gsoMu b j i) • gsoVec b i else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_filter]
                congr 1; ext i; simp
          _ = ∑ i : Fin d, ∑ j : Fin d,
                if i < j then (x j * gsoMu b j i) • gsoVec b i else 0 := Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (x j * gsoMu b j i) • gsoVec b i :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.sum_filter]
                congr 1; ext j; simp
          _ = ∑ i : Fin d, (∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
    _ = ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm

/-- **Exact Gram–Schmidt squared-norm expansion (real coefficients)**: for any family
`b : Fin d → E` (not necessarily linearly independent) and `x : Fin d → ℝ`,
`‖∑ᵢ xᵢ bᵢ‖² = ∑ᵢ (xᵢ + ∑_{j > i} xⱼ μⱼᵢ)² ‖bᵢ*‖²`. -/
theorem norm_sq_sum_smul_eq_sum_gsoVec (b : Fin d → E) (x : Fin d → ℝ) :
    ‖∑ i : Fin d, x i • b i‖ ^ 2 =
      ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) ^ 2 * ‖gsoVec b i‖ ^ 2 := by
  rw [sum_smul_eq_sum_gsoVec b x, norm_sq_sum_smul_gsoVec_finset b Finset.univ]

/-- **Exact Gram–Schmidt squared-norm expansion (integer coefficients)**: for any family
`b : Fin d → E` and `z : Fin d → ℤ`,
`‖∑ᵢ zᵢ • bᵢ‖² = ∑ᵢ (zᵢ + ∑_{j > i} zⱼ μⱼᵢ)² ‖bᵢ*‖²`. -/
theorem norm_sq_sum_zsmul_eq_sum_gsoVec (b : Fin d → E) (z : Fin d → ℤ) :
    ‖∑ i : Fin d, z i • b i‖ ^ 2 =
      ∑ i : Fin d,
        ((z i : ℝ) + ∑ j ∈ Finset.Ioi i, (z j : ℝ) * gsoMu b j i) ^ 2 * ‖gsoVec b i‖ ^ 2 := by
  have hz : ∑ i : Fin d, z i • b i = ∑ i : Fin d, (z i : ℝ) • b i :=
    Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul ℝ (z i) (b i)).symm
  rw [hz, norm_sq_sum_smul_eq_sum_gsoVec]

/-- **Prefix Gram–Schmidt squared-norm expansion**: for any family `b : Fin d → E`, cutoff index
`i : Fin d`, and integer coefficients `z : Fin d → ℤ`,
`‖∑_{j ≤ i} zⱼ • bⱼ‖² = ∑_{j ≤ i} (zⱼ + ∑_{j < k ≤ i} zₖ μₖⱼ)² ‖bⱼ*‖²`. -/
theorem norm_sq_sum_Iic_zsmul_eq_sum_gsoVec (b : Fin d → E) (i : Fin d) (z : Fin d → ℤ) :
    ‖∑ j ∈ Finset.Iic i, z j • b j‖ ^ 2 =
      ∑ j ∈ Finset.Iic i,
        ((z j : ℝ) + ∑ k ∈ Finset.Ioc j i, (z k : ℝ) * gsoMu b k j) ^ 2 * ‖gsoVec b j‖ ^ 2 := by
  let z' : Fin d → ℤ := fun j ↦ if j ≤ i then z j else 0
  have hlhs : ∑ j ∈ Finset.Iic i, z j • b j = ∑ j : Fin d, z' j • b j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [z', Finset.mem_Iic.mp hj]
    · intro j _ hj
      simp [z', Finset.mem_Iic.not.mp hj]
  rw [hlhs, norm_sq_sum_zsmul_eq_sum_gsoVec b z']
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Finset.mem_Iic.mp hj
    have hz'j : z' j = z j := ite_eq_left hji
    congr 2
    rw [hz'j]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.Ioc j i) (s₂ := Finset.Ioi j)
      (fun k hk ↦ Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hk).1)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show z' k = z k from ite_eq_left (Finset.mem_Ioc.mp hk).2]
    · intro k hk₁ hk₂
      have hnot : ¬ k ≤ i := fun hle ↦ hk₂ (Finset.mem_Ioc.mpr ⟨Finset.mem_Ioi.mp hk₁, hle⟩)
      rw [show z' k = 0 from ite_eq_right hnot, Int.cast_zero, zero_mul]
  · intro j _ hj
    have hij : i < j := not_le.mp (Finset.mem_Iic.not.mp hj)
    have hz'j : z' j = 0 := ite_eq_right hij.not_ge
    have hsum0 : ∑ k ∈ Finset.Ioi j, (z' k : ℝ) * gsoMu b k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hik : i < k := hij.trans (Finset.mem_Ioi.mp hk)
        rw [show z' k = 0 from ite_eq_right hik.not_ge, Int.cast_zero, zero_mul]
    simp [hz'j, hsum0]

/-- Top-down inductive step for Babai nearest-plane prefix rounding. -/
private lemma exists_int_prefix_gso_coeff_aux (b : Fin d → E) (i : Fin d) (m : ℕ)
    (hm : m ≤ i.val) :
    ∃ x : Fin d → ℤ,
      (∀ j : Fin d, i ≤ j → x j = 0) ∧
      (∀ j : Fin d, i.val - m ≤ j.val → j < i →
        |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2) := by
  induction m with
  | zero =>
    exact ⟨0, fun _ _ ↦ rfl, fun j hj hji ↦ absurd (hj.trans_lt hji) (by omega)⟩
  | succ m ih =>
    obtain ⟨x, hx_ge, hx_mid⟩ := ih (Nat.le_of_succ_le hm)
    let j₀ : Fin d := ⟨i.val - (m + 1), by omega⟩
    have hj₀_lt : j₀ < i := by change i.val - (m + 1) < i.val; omega
    let t : ℝ := gsoMu b i j₀ + ∑ k ∈ Finset.Ioo j₀ i, (x k : ℝ) * gsoMu b k j₀
    let x' : Fin d → ℤ := Function.update x j₀ (-round t)
    refine ⟨x', fun j hij ↦ ?_, fun j hj hji ↦ ?_⟩
    · have hne : j ≠ j₀ := (hj₀_lt.trans_le hij).ne'
      simpa [x', hne] using hx_ge j hij
    · have hsum_eq : ∑ k ∈ Finset.Ioo j i, (x' k : ℝ) * gsoMu b k j =
          ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk_gt : j < k := (Finset.mem_Ioo.mp hk).1
          have hne : k ≠ j₀ :=
            Fin.ne_of_val_ne (by dsimp [j₀]; have : j.val < k.val := hk_gt; omega)
          simp [x', hne]
      rw [hsum_eq]
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp only [x', Function.update_self, Int.cast_neg]
        have heq : -(round t : ℝ) + gsoMu b i j₀ +
            ∑ k ∈ Finset.Ioo j₀ i, (x k : ℝ) * gsoMu b k j₀ = t - round t := by
          dsimp [t]; ring
        rw [heq]
        exact abs_sub_round t
      · have hj_val_ne : j.val ≠ i.val - (m + 1) := fun h ↦ hjj₀ (Fin.ext h)
        have hj' : i.val - m ≤ j.val := by omega
        simpa [x', hjj₀] using hx_mid j hj' hji

/-- **Babai nearest-plane prefix rounding**: for any indexed family `b : Fin d → E` and index
`i : Fin d`, top-down rounding produces an integer vector `x : Fin d → ℤ` supported strictly below
`i` whose shifted `b i + ∑_{j < i} xⱼ • bⱼ` has all `< i` Gram–Schmidt coefficients in
`[-1/2, 1/2]` and squared norm at most `‖bᵢ*‖² + ∑_{j < i} (1 / 4) ‖bⱼ*‖²`. -/
theorem exists_int_prefix_gso_coeff_abs_le_half (b : Fin d → E) (i : Fin d) :
    ∃ x : Fin d → ℤ,
      (∀ j, i ≤ j → x j = 0) ∧
      (∀ j < i,
        |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2) ∧
      ‖b i + ∑ j ∈ Finset.Iio i, x j • b j‖ ^ 2 ≤
        ‖gsoVec b i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖gsoVec b j‖ ^ 2 := by
  obtain ⟨x, hx_ge, hx_mid⟩ := exists_int_prefix_gso_coeff_aux b i i.val le_rfl
  have hx_le : ∀ j < i,
      |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2 :=
    fun j hji ↦ hx_mid j (by omega) hji
  refine ⟨x, hx_ge, hx_le, ?_⟩
  let z : Fin d → ℤ := Function.update x i 1
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
  have hvec : b i + ∑ j ∈ Finset.Iio i, x j • b j = ∑ j ∈ Finset.Iic i, z j • b j := by
    rw [hIic, Finset.sum_insert (by simp)]
    simp only [z, Function.update_self, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Iio.mp hj).ne]
  rw [hvec, norm_sq_sum_Iic_zsmul_eq_sum_gsoVec b i z, hIic, Finset.sum_insert (by simp)]
  have htop : ((z i : ℝ) + ∑ k ∈ Finset.Ioc i i, (z k : ℝ) * gsoMu b k i) ^ 2 *
      ‖gsoVec b i‖ ^ 2 = ‖gsoVec b i‖ ^ 2 := by
    simp [z]
  rw [htop]
  gcongr with j hj
  have hji : j < i := Finset.mem_Iio.mp hj
  have hIoc : Finset.Ioc j i = insert i (Finset.Ioo j i) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
    exact ⟨fun ⟨hjk, hki⟩ ↦ hki.eq_or_lt.imp_right fun hlt ↦ ⟨hjk, hlt⟩,
      fun h ↦ h.elim (fun hki ↦ ⟨hki ▸ hji, hki.le⟩) fun ⟨hjk, hki⟩ ↦ ⟨hjk, hki.le⟩⟩
  have hcoeff : (z j : ℝ) + ∑ k ∈ Finset.Ioc j i, (z k : ℝ) * gsoMu b k j =
      (x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j := by
    rw [hIoc, Finset.sum_insert (by simp)]
    have hzj : z j = x j := Function.update_of_ne hji.ne _ _
    have hzi : z i = 1 := Function.update_self _ _ _
    have hrest : ∑ k ∈ Finset.Ioo j i, (z k : ℝ) * gsoMu b k j =
        ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show z k = x k from Function.update_of_ne (Finset.mem_Ioo.mp hk).2.ne _ _]
    rw [hzj, hzi, hrest]
    ring
  rw [hcoeff, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hx_le j hji) 2).trans (by norm_num)

end GSOExpansionAndBabai

/-! ## Orthogonality Defect, Hadamard/Covolume Bridge, and Planar Benchmarks -/

section OrthogonalityDefect

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The squared orthogonality defect `δ(b) = ∏ᵢ (‖bᵢ‖² / ‖bᵢ*‖²)` of an indexed family
`b : Fin d → E` in a real inner product space. This equals the square of the classical textbook
orthogonality defect `∏ᵢ (‖bᵢ‖ / ‖bᵢ*‖)`. -/
noncomputable def orthogonalityDefect (b : Fin d → E) : ℝ :=
  ∏ i : Fin d, (‖b i‖ ^ 2 / ‖gsoVec b i‖ ^ 2)

/-- Definitional unfolding of `ZLattice.orthogonalityDefect`. -/
theorem orthogonalityDefect_def (b : Fin d → E) :
    orthogonalityDefect b = ∏ i : Fin d, (‖b i‖ ^ 2 / ‖gsoVec b i‖ ^ 2) := (rfl)

/-- In dimension `0`, the squared orthogonality defect of `b : Fin 0 → E` is `1`. -/
@[simp, grind =]
theorem orthogonalityDefect_zero (b : Fin 0 → E) : orthogonalityDefect b = 1 := by
  simp [orthogonalityDefect_def]

/-- Every `ℝ`-linearly independent family `b : Fin d → E` has strictly positive squared
orthogonality defect. -/
theorem orthogonalityDefect_pos {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    0 < orthogonalityDefect b := by
  rw [orthogonalityDefect_def]
  exact Finset.prod_pos fun i _ ↦
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hb.ne_zero i))) (gsoVec_norm_sq_pos hb i)

/-- **Hadamard lower bound on the squared orthogonality defect**: every `ℝ`-linearly independent
family `b : Fin d → E` satisfies `1 ≤ orthogonalityDefect b`. -/
theorem one_le_orthogonalityDefect {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    1 ≤ orthogonalityDefect b := by
  rw [orthogonalityDefect_def]
  calc (1 : ℝ) = ∏ _ : Fin d, (1 : ℝ) := by simp
    _ ≤ ∏ i : Fin d, (‖b i‖ ^ 2 / ‖gsoVec b i‖ ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦
        (one_le_div (gsoVec_norm_sq_pos hb i)).mpr (gsoVec_norm_sq_le_norm_sq b i)

/-- Every `ℝ`-linearly independent pairwise orthogonal family has `orthogonalityDefect = 1`. -/
theorem orthogonalityDefect_eq_one_of_pairwise_orthogonal {b : Fin d → E}
    (hb : LinearIndependent ℝ b) (horth : Pairwise fun i j ↦ inner ℝ (b i) (b j) = 0) :
    orthogonalityDefect b = 1 := by
  have hgso : gsoVec b = b := by
    rw [funext_iff]
    intro i
    rw [gsoVec_def]
    exact congrFun (InnerProductSpace.gramSchmidt_of_orthogonal ℝ horth) i
  rw [orthogonalityDefect_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hpos : 0 < ‖gsoVec b i‖ ^ 2 := gsoVec_norm_sq_pos hb i
  rw [congrFun hgso i] at hpos ⊢
  exact div_self hpos.ne'

/-- Every orthonormal basis indexed by `Fin d` has `orthogonalityDefect = 1`. -/
@[simp]
theorem orthogonalityDefect_orthonormalBasis (o : OrthonormalBasis (Fin d) ℝ E) :
    orthogonalityDefect (⇑o) = 1 :=
  orthogonalityDefect_eq_one_of_pairwise_orthogonal o.toBasis.linearIndependent o.orthonormal.2

/-- **Gram determinant product identity**: for any family `b : Fin d → E` in a real inner product
space (requiring neither finite-dimensionality of `E` nor linear independence of `b`),
`(∏ i : Fin d, ‖gsoVec b i‖ ^ 2) = (Matrix.gram ℝ b).det`. -/
theorem prod_gsoVec_norm_sq_eq_det_gram (b : Fin d → E) :
    (∏ i : Fin d, ‖gsoVec b i‖ ^ 2) = (Matrix.gram ℝ b).det := by
  let R : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun k j ↦ if k < j then gsoMu b j k else if k = j then 1 else 0
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun k ↦ ‖gsoVec b k‖ ^ 2
  have hcol : ∀ j : Fin d, b j = ∑ k : Fin d, R k j • gsoVec b k := fun j ↦ by
    have hIic : ∑ k : Fin d, R k j • gsoVec b k = ∑ k ∈ Finset.Iic j, R k j • gsoVec b k :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        have hgt : j < k := not_le.mp (Finset.mem_Iic.not.mp hk)
        simp [R, hgt.not_gt, hgt.ne']).symm
    have hIic_eq : Finset.Iic j = insert j (Finset.Iio j) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
    rw [hIic, hIic_eq, Finset.sum_insert (by simp), show R j j = 1 by simp [R], one_smul,
      eq_gsoVec_add_sum b j]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [R, Finset.mem_Iio.mp hk]
  have hgram : Matrix.gram ℝ b = Rᵀ * D * R := by
    ext p q
    rw [Matrix.gram_apply, hcol p, hcol q, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsum : ∑ k : Fin d, ∑ l : Fin d,
        R k p * (R l q * inner ℝ (gsoVec b k) (gsoVec b l)) =
        ∑ k : Fin d, R k p * (R k q * ‖gsoVec b k‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single k]
        · rw [real_inner_self_eq_norm_sq]
        · intro l _ hlk
          rw [gsoVec_orthogonal b hlk.symm, mul_zero, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hji ↦ by
      change j < i at hji; simp [R, hji.not_gt, hji.ne']]
    exact Finset.prod_eq_one fun i _ ↦ by simp [R]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hR_det, one_mul, mul_one,
    Matrix.det_diagonal]

/-- Ratio formula for `ZLattice.orthogonalityDefect` in terms of the Gram determinant:
`orthogonalityDefect b = (∏ᵢ ‖bᵢ‖²) / det(gram ℝ b)`. This holds unconditionally by Lean's
division-by-zero convention (`x / 0 = 0`); when `LinearIndependent ℝ b`, the denominator
`(Matrix.gram ℝ b).det` is strictly positive. -/
theorem orthogonalityDefect_eq_prod_norm_sq_div_det_gram (b : Fin d → E) :
    orthogonalityDefect b = (∏ i : Fin d, ‖b i‖ ^ 2) / (Matrix.gram ℝ b).det := by
  rw [orthogonalityDefect_def, Finset.prod_div_distrib, prod_gsoVec_norm_sq_eq_det_gram]

end GeneralInnerProduct

section CovolumeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- For any `ℤ`-basis `b : Module.Basis (Fin d) ℤ L` of a full discrete `ℤ`-lattice `L` in `E`,
the product of the squared Gram–Schmidt norms of `b` equals `covolume L volume ^ 2`. -/
theorem prod_gsoVec_norm_sq_eq_covolume_sq (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis (Fin d) ℤ L) :
    (∏ i : Fin d, ‖gsoVec (fun j ↦ (b j : E)) i‖ ^ 2) = ZLattice.covolume L volume ^ 2 := by
  rw [prod_gsoVec_norm_sq_eq_det_gram, ← ZLattice.covolume_sq_eq_det_gram L b]

/-- For any `ℤ`-basis `b : Module.Basis (Fin d) ℤ L` of a full discrete `ℤ`-lattice `L` in `E`,
the squared orthogonality defect equals `(∏ᵢ ‖bᵢ‖²) / covolume(L)²`. -/
theorem orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin d) ℤ L) :
    orthogonalityDefect (fun j ↦ (b j : E)) =
      (∏ i : Fin d, ‖(b i : E)‖ ^ 2) / ZLattice.covolume L volume ^ 2 := by
  rw [orthogonalityDefect_def, Finset.prod_div_distrib, prod_gsoVec_norm_sq_eq_covolume_sq L b]

/-- **Hadamard covolume inequality**: for any `ℤ`-basis `b` of a full discrete `ℤ`-lattice `L` in
`E`, `covolume L volume ^ 2 ≤ ∏ᵢ ‖bᵢ‖²`. -/
theorem covolume_sq_le_prod_norm_sq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin d) ℤ L) :
    ZLattice.covolume L volume ^ 2 ≤ ∏ i : Fin d, ‖(b i : E)‖ ^ 2 := by
  have hb : LinearIndependent ℝ (fun j ↦ (b j : E)) := by
    have hfn : (fun j ↦ (b j : E)) = ⇑(b.ofZLatticeBasis ℝ L) :=
      funext fun j ↦ (b.ofZLatticeBasis_apply ℝ L j).symm
    rw [hfn]
    exact (b.ofZLatticeBasis ℝ L).linearIndependent
  have h1 := one_le_orthogonalityDefect hb
  rw [orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq L b,
    one_le_div (sq_pos_of_pos (covolume_pos L volume))] at h1
  exact h1

end CovolumeBridge

/-! ### Planar Orthonormal and Sheared Benchmarks in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBenchmarks

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Orthonormal benchmark in `EuclideanSpace ℝ (Fin 2)`: the standard orthonormal basis
`EuclideanSpace.basisFun (Fin 2) ℝ` has squared orthogonality defect `1`. -/
theorem orthogonalityDefect_basisFun_fin_two :
    orthogonalityDefect (⇑(EuclideanSpace.basisFun (Fin 2) ℝ)) = 1 :=
  orthogonalityDefect_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- Sheared planar benchmark in `EuclideanSpace ℝ (Fin 2)`: the basis `(![1, 0], ![1, 1])` is
`ℝ`-linearly independent and has squared orthogonality defect `2` (unsquared defect `√2`). -/
theorem orthogonalityDefect_sheared_fin_two :
    LinearIndependent ℝ (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) ∧
      orthogonalityDefect (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) = 2 := by
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have h0 : ‖b 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]
    norm_num [b]
  have h1 : ‖b 1‖ ^ 2 = 2 := by
    rw [norm_sq_fin_two]
    norm_num [b]
  have hdet : (Matrix.gram ℝ b).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply]
    have h01 : inner ℝ (b 0) (b 1) = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      norm_num [b]
    have h10 : inner ℝ (b 1) (b 0) = 1 := by rw [real_inner_comm, h01]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0, h1, h01, h10]
    norm_num
  have hli : LinearIndependent ℝ b :=
    Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ).mp (by rw [hdet]; exact one_ne_zero)
  refine ⟨hli, ?_⟩
  rw [orthogonalityDefect_eq_prod_norm_sq_div_det_gram, Fin.prod_univ_two, h0, h1, hdet]
  norm_num

end PlanarBenchmarks

end OrthogonalityDefect

end ZLattice
