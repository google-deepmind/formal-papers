module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FixedSubmodule

/-!
# Paracontractions and Finite-Dimensional Amemiya--Ando Convergence

This module develops the operator-theoretic calculus of fixed-point submodules, linear
paracontractions, relaxed orthogonal projections, and left-accumulated operator products, and proves
the finite-dimensional Amemiya--Ando convergence theorem in both the strong and operator-norm
topologies together with its periodic and orthogonal-projection specializations, three-dimensional
non-commuting projection witnesses, and two-dimensional hypothesis-sharpness counterexamples.

## Main declarations

* `PaperLib.ContinuousLinearMap.fixedSubmodule`,
  `PaperLib.ContinuousLinearMap.mem_fixedSubmodule_iff`,
  `PaperLib.ContinuousLinearMap.fixedSubmodule_id`,
  `PaperLib.ContinuousLinearMap.fixedSubmodule_zero`,
  `PaperLib.ContinuousLinearMap.isClosed_fixedSubmodule`: fixed-point submodule $\mathrm{Fix}(T)$
  of a continuous linear endomorphism and its topological closedness.
* `PaperLib.ContinuousLinearMap.IsParacontraction`,
  `PaperLib.ContinuousLinearMap.isParacontraction_iff`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.norm_apply_le`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.norm_apply_eq_iff`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.norm_apply_lt_of_ne`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.opNorm_le_one`,
  `PaperLib.ContinuousLinearMap.isParacontraction_id`,
  `PaperLib.ContinuousLinearMap.isParacontraction_zero`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.comp`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.comp_eq_self_iff`,
  `PaperLib.ContinuousLinearMap.IsParacontraction.fixedSubmodule_comp`: linear paracontractions,
  strict norm decay off $\mathrm{Fix}(T)$, multiplicative closure, and fixed-point intersection
  $\mathrm{Fix}(S \circ T) = \mathrm{Fix}(S) \cap \mathrm{Fix}(T)$.
* `PaperLib.ContinuousLinearMap.map_mem_orthogonal_of_le_fixedSubmodule`,
  `PaperLib.Submodule.starProjection_congr`, `PaperLib.Submodule.inner_starProjection_symm`,
  `PaperLib.Submodule.fixedSubmodule_starProjection`,
  `PaperLib.Submodule.isParacontraction_starProjection`,
  `PaperLib.Submodule.relaxedProjection`, `PaperLib.Submodule.isParacontraction_relaxedProjection`:
  orthogonal-complement invariance under symmetric operators, and orthogonal and Nelson--Neumann
  relaxed projections as symmetric paracontractions.
* `PaperLib.ContinuousLinearMap.leftProd`, `PaperLib.ContinuousLinearMap.leftProd_zero`,
  `PaperLib.ContinuousLinearMap.leftProd_succ`, `PaperLib.ContinuousLinearMap.leftProd_add`,
  `PaperLib.ContinuousLinearMap.leftProd_const`,
  `PaperLib.ContinuousLinearMap.leftProd_apply_eq_self`,
  `PaperLib.ContinuousLinearMap.antitone_norm_leftProd_apply`,
  `PaperLib.ContinuousLinearMap.isParacontraction_leftProd`,
  `PaperLib.ContinuousLinearMap.fixedSubmodule_leftProd`: left-accumulated operator products
  $\Pi_n(P) = P_{n-1} \cdots P_0$, fixed-point preservation, antitone trajectory norms, and finite
  product paracontractivity.
* `PaperLib.ContinuousLinearMap.opNorm_le_sum_orthonormalBasis`,
  `PaperLib.ContinuousLinearMap.tendsto_iff_forall_apply_tendsto`,
  `PaperLib.ContinuousLinearMap.tendsto_leftProd_apply_starProjection`,
  `PaperLib.ContinuousLinearMap.tendsto_leftProd_starProjection`,
  `PaperLib.ContinuousLinearMap.tendsto_leftProd_starProjection_of_periodic`,
  `PaperLib.Submodule.tendsto_leftProd_starProjection_apply`,
  `PaperLib.Submodule.tendsto_leftProd_starProjection`: equivalence of strong and operator-norm
  convergence on finite-dimensional inner product spaces, the finite-dimensional Amemiya--Ando
  convergence theorem, and its periodic and orthogonal-projection specializations.
* `PaperLib.EuclideanSpace.coordZeroOrthogonalPlane`, `PaperLib.EuclideanSpace.diagXYPlane`,
  `PaperLib.EuclideanSpace.periodicPlaneSeq`,
  `PaperLib.EuclideanSpace.starProjection_coordZeroOrthogonalPlane_ne_comm_diagXYPlane`,
  `PaperLib.EuclideanSpace.tendsto_leftProd_periodicPlaneSeq`,
  `PaperLib.EuclideanSpace.nonRecurrentLineSeq`,
  `PaperLib.EuclideanSpace.not_tendsto_leftProd_nonRecurrentLineSeq`,
  `PaperLib.EuclideanSpace.negIdSeq`,
  `PaperLib.EuclideanSpace.not_exists_tendsto_leftProd_negIdSeq`: positive non-commuting plane
  witness in $\mathbb{R}^3$ and sharpness counterexamples in $\mathbb{R}^2$.

## References

* J. Pascal Gollin, Kevin Hendrey, Hao Huang, Tony Huynh, Bojan Mohar, et al., *Sharing tea on a
  graph*, arXiv:2405.15353 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

section FixedSubmodule

variable {𝕜 E : Type*} [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]

/-- The submodule of fixed points `{x : E | T x = x}` of a continuous linear endomorphism `T`. -/
def fixedSubmodule (T : E →L[𝕜] E) : Submodule 𝕜 E := T.toLinearMap.fixedSubmodule

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.fixedSubmodule` via
`LinearMap.fixedSubmodule`. -/
theorem fixedSubmodule_def (T : E →L[𝕜] E) :
    fixedSubmodule T = T.toLinearMap.fixedSubmodule := by rfl

@[simp, grind =]
theorem mem_fixedSubmodule_iff {T : E →L[𝕜] E} {x : E} : x ∈ fixedSubmodule T ↔ T x = x := Iff.rfl

@[simp, grind =]
theorem fixedSubmodule_id : fixedSubmodule (ContinuousLinearMap.id 𝕜 E) = ⊤ := by ext; simp

@[simp, grind =]
theorem fixedSubmodule_zero : fixedSubmodule (0 : E →L[𝕜] E) = ⊥ := by ext; simp [eq_comm]

/-- The fixed-point submodule of `T` is the whole space if and only if `T` is the identity. -/
theorem fixedSubmodule_eq_top_iff {T : E →L[𝕜] E} :
    fixedSubmodule T = ⊤ ↔ T = ContinuousLinearMap.id 𝕜 E := by
  simp [ContinuousLinearMap.ext_iff, Submodule.ext_iff]

/-- In a Hausdorff topological space, the fixed-point submodule of a continuous linear endomorphism
is topologically closed. -/
theorem isClosed_fixedSubmodule [T2Space E] (T : E →L[𝕜] E) :
    IsClosed (fixedSubmodule T : Set E) :=
  isClosed_eq T.continuous continuous_id

end FixedSubmodule

section FixedSubmoduleGroup

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]

/-- On an additive topological group, the fixed-point submodule of `T` equals `ker (T - id)`. -/
theorem fixedSubmodule_eq_ker [IsTopologicalAddGroup E] (T : E →L[𝕜] E) :
    fixedSubmodule T = (T - ContinuousLinearMap.id 𝕜 E).ker := by
  ext; simp [sub_eq_zero]

end FixedSubmoduleGroup

section Paracontraction

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A continuous linear endomorphism `T : E →L[𝕜] E` is a *paracontraction* (Amemiya--Ando 1965;
Nelson--Neumann 1987) if it is nonexpansive (`∀ x, ‖T x‖ ≤ ‖x‖`) and strictly norm-decreasing
outside its fixed-point submodule (`∀ x, ‖T x‖ = ‖x‖ ↔ T x = x`). -/
def IsParacontraction (T : E →L[𝕜] E) : Prop :=
  (∀ x : E, ‖T x‖ ≤ ‖x‖) ∧ ∀ x : E, ‖T x‖ = ‖x‖ ↔ T x = x

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsParacontraction`. -/
theorem isParacontraction_def (T : E →L[𝕜] E) :
    IsParacontraction T ↔ (∀ x : E, ‖T x‖ ≤ ‖x‖) ∧ ∀ x : E, ‖T x‖ = ‖x‖ ↔ T x = x := Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsParacontraction`. -/
theorem isParacontraction_iff {T : E →L[𝕜] E} :
    IsParacontraction T ↔ (∀ x : E, ‖T x‖ ≤ ‖x‖) ∧ ∀ x : E, ‖T x‖ = ‖x‖ ↔ T x = x := Iff.rfl

/-- A paracontraction is pointwise nonexpansive. -/
theorem IsParacontraction.norm_apply_le {T : E →L[𝕜] E} (hT : IsParacontraction T) (x : E) :
    ‖T x‖ ≤ ‖x‖ := hT.1 x

/-- A paracontraction preserves the norm of `x` if and only if `x` is a fixed point of `T`. -/
theorem IsParacontraction.norm_apply_eq_iff {T : E →L[𝕜] E} (hT : IsParacontraction T) (x : E) :
    ‖T x‖ = ‖x‖ ↔ T x = x := hT.2 x

/-- A paracontraction strictly decreases the norm of every non-fixed vector. -/
theorem IsParacontraction.norm_apply_lt_of_ne {T : E →L[𝕜] E} (hT : IsParacontraction T) {x : E}
    (hx : T x ≠ x) : ‖T x‖ < ‖x‖ :=
  lt_of_le_of_ne (hT.norm_apply_le x) (mt (hT.norm_apply_eq_iff x).mp hx)

/-- Under a paracontraction `T`, `‖T x‖ < ‖x‖` holds if and only if `T x ≠ x`. -/
theorem IsParacontraction.norm_apply_lt_iff {T : E →L[𝕜] E} (hT : IsParacontraction T) (x : E) :
    ‖T x‖ < ‖x‖ ↔ T x ≠ x :=
  ⟨fun h hx ↦ h.ne (congr_arg norm hx), hT.norm_apply_lt_of_ne⟩

/-- The identity continuous linear map is a paracontraction. -/
theorem isParacontraction_id : IsParacontraction (ContinuousLinearMap.id 𝕜 E) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- For paracontractions `S` and `T`, a vector `x` is fixed by `S.comp T` if and only if it is
fixed by both `T` and `S`. -/
theorem IsParacontraction.comp_eq_self_iff {S T : E →L[𝕜] E} (hS : IsParacontraction S)
    (hT : IsParacontraction T) (x : E) :
    (S.comp T) x = x ↔ T x = x ∧ S x = x := by
  refine ⟨fun hST ↦ ?_, fun ⟨hTx, hSx⟩ ↦ by simp [hTx, hSx]⟩
  have hTx_norm : ‖T x‖ = ‖x‖ :=
    le_antisymm (hT.norm_apply_le x) (congr_arg norm hST ▸ hS.norm_apply_le (T x))
  have hTx : T x = x := (hT.norm_apply_eq_iff x).mp hTx_norm
  exact ⟨hTx, by rwa [ContinuousLinearMap.comp_apply, hTx] at hST⟩

/-- The composition of two paracontractions is a paracontraction. -/
theorem IsParacontraction.comp {S T : E →L[𝕜] E} (hS : IsParacontraction S)
    (hT : IsParacontraction T) : IsParacontraction (S.comp T) := by
  refine ⟨fun x ↦ (hS.norm_apply_le (T x)).trans (hT.norm_apply_le x),
    fun x ↦ ⟨fun hnorm ↦ ?_, congr_arg norm⟩⟩
  have hTx : T x = x := (hT.norm_apply_eq_iff x).mp
    (le_antisymm (hT.norm_apply_le x) (hnorm ▸ hS.norm_apply_le (T x)))
  have hSx : S x = x := (hS.norm_apply_eq_iff x).mp (by simpa [hTx] using hnorm)
  simp [hTx, hSx]

/-- The fixed-point submodule of the composition of two paracontractions is the intersection of
their fixed-point submodules. -/
theorem IsParacontraction.fixedSubmodule_comp {S T : E →L[𝕜] E} (hS : IsParacontraction S)
    (hT : IsParacontraction T) :
    fixedSubmodule (S.comp T) = fixedSubmodule S ⊓ fixedSubmodule T := by
  ext x
  simp only [mem_fixedSubmodule_iff, Submodule.mem_inf, hS.comp_eq_self_iff hT x, and_comm]

end Paracontraction

section ParacontractionNormed

variable {𝕜 E : Type*}

/-- On a normed group, the zero continuous linear map is a paracontraction. -/
theorem isParacontraction_zero [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] :
    IsParacontraction (0 : E →L[𝕜] E) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp [eq_comm]⟩

/-- Every paracontraction on a seminormed space over a nontrivially normed field has operator norm
at most `1`. -/
theorem IsParacontraction.opNorm_le_one [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {T : E →L[𝕜] E} (hT : IsParacontraction T) : ‖T‖ ≤ 1 :=
  T.opNorm_le_bound zero_le_one fun x ↦ by simpa only [one_mul] using hT.norm_apply_le x

end ParacontractionNormed

section SymmetricOrthogonal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `T : E →L[𝕜] E` is symmetric with respect to the inner product and fixes a submodule `M`
pointwise, then `T` leaves the orthogonal complement `Mᗮ` invariant. -/
theorem map_mem_orthogonal_of_le_fixedSubmodule {T : E →L[𝕜] E}
    (hsym : ∀ x y : E, ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜) {M : Submodule 𝕜 E}
    (hM : M ≤ fixedSubmodule T) {z : E} (hz : z ∈ Mᗮ) : T z ∈ Mᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro u hu
  rw [← hsym u z, mem_fixedSubmodule_iff.mp (hM hu)]
  exact hz u hu

end SymmetricOrthogonal

end PaperLib.ContinuousLinearMap

namespace PaperLib.Submodule

section StarProjection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Congruence of orthogonal projections across equal submodules regardless of how their
`HasOrthogonalProjection` instances are synthesized. -/
theorem starProjection_congr {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst h; rfl

/-- Symmetry of the orthogonal projection `U.starProjection` with respect to the inner product. -/
theorem inner_starProjection_symm (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (x y : E) :
    ⟪U.starProjection x, y⟫_𝕜 = ⟪x, U.starProjection y⟫_𝕜 :=
  U.inner_starProjection_left_eq_right x y

@[simp, grind =]
theorem fixedSubmodule_starProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    ContinuousLinearMap.fixedSubmodule U.starProjection = U :=
  Submodule.ext fun _ ↦ U.starProjection_eq_self_iff

/-- Every orthogonal projection `U.starProjection` onto a submodule admitting an orthogonal
projection is a paracontraction. -/
theorem isParacontraction_starProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    ContinuousLinearMap.IsParacontraction U.starProjection := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hsq : ‖U.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [U.norm_sq_eq_add_norm_sq_starProjection x, sq_nonneg ‖Uᗮ.starProjection x‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)
  · rw [← U.mem_iff_norm_starProjection x, U.starProjection_eq_self_iff]

/-- The Nelson--Neumann relaxed orthogonal projection
`T_{U, ω} = (1 - ω) id + ω P_U` onto a submodule `U` with relaxation parameter `ω : ℝ`. -/
noncomputable def relaxedProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (ω : ℝ) :
    E →L[𝕜] E :=
  ((1 - ω : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E + (ω : 𝕜) • U.starProjection

/-- Definitional expansion of `PaperLib.Submodule.relaxedProjection`. -/
theorem relaxedProjection_def (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (ω : ℝ) :
    relaxedProjection U ω =
      ((1 - ω : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E + (ω : 𝕜) • U.starProjection := by rfl

@[simp, grind =]
theorem relaxedProjection_apply (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (ω : ℝ) (x : E) :
    relaxedProjection U ω x = ((1 - ω : ℝ) : 𝕜) • x + (ω : 𝕜) • U.starProjection x := by rfl

/-- Every relaxed orthogonal projection `PaperLib.Submodule.relaxedProjection U ω` with real
parameter `ω` is symmetric with respect to the inner product. -/
theorem inner_relaxedProjection_symm (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (ω : ℝ)
    (x y : E) : ⟪relaxedProjection U ω x, y⟫_𝕜 = ⟪x, relaxedProjection U ω y⟫_𝕜 := by
  simp only [relaxedProjection_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, inner_starProjection_symm U]

/-- Exact Pythagorean norm-drop identity
`‖x‖ ^ 2 - ‖T_{U, ω} x‖ ^ 2 = ω * (2 - ω) * ‖P_{Uᗮ} x‖ ^ 2` for a relaxed projection. -/
theorem norm_sq_sub_norm_relaxedProjection_sq (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (ω : ℝ) (x : E) :
    ‖x‖ ^ 2 - ‖relaxedProjection U ω x‖ ^ 2 = ω * (2 - ω) * ‖Uᗮ.starProjection x‖ ^ 2 := by
  have hdecomp : relaxedProjection U ω x =
      U.starProjection x + ((1 - ω : ℝ) : 𝕜) • Uᗮ.starProjection x := by
    rw [relaxedProjection_apply]
    nth_rw 1 [← U.starProjection_add_starProjection_orthogonal x]
    rw [smul_add, add_right_comm, ← add_smul, ← RCLike.ofReal_add, sub_add_cancel,
      RCLike.ofReal_one, one_smul]
  have horth : ⟪U.starProjection x, ((1 - ω : ℝ) : 𝕜) • Uᗮ.starProjection x⟫_𝕜 = 0 := by
    rw [inner_smul_right, (U.mem_orthogonal (Uᗮ.starProjection x)).mp
      (Uᗮ.starProjection_apply_mem x) (U.starProjection x) (U.starProjection_apply_mem x),
      mul_zero]
  have hnorm_rel : ‖relaxedProjection U ω x‖ ^ 2 =
      ‖U.starProjection x‖ ^ 2 + (1 - ω) ^ 2 * ‖Uᗮ.starProjection x‖ ^ 2 := by
    rw [hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  rw [U.norm_sq_eq_add_norm_sq_starProjection x, hnorm_rel]
  ring

/-- For every nonzero real relaxation parameter `ω ≠ 0`, the fixed-point submodule of
`PaperLib.Submodule.relaxedProjection U ω` is `U`. -/
theorem fixedSubmodule_relaxedProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {ω : ℝ} (hω : ω ≠ 0) : ContinuousLinearMap.fixedSubmodule (relaxedProjection U ω) = U := by
  ext x
  rw [ContinuousLinearMap.mem_fixedSubmodule_iff, relaxedProjection_apply]
  have hω' : (ω : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hω
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (ω : 𝕜) • (U.starProjection x - x) = 0 := by
      rw [smul_sub]
      calc (ω : 𝕜) • U.starProjection x - (ω : 𝕜) • x
        _ = (((1 - ω : ℝ) : 𝕜) • x + (ω : 𝕜) • U.starProjection x) - x := by
            rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]; abel
        _ = 0 := sub_eq_zero.mpr hx
    exact U.starProjection_eq_self_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hω'))
  · rw [U.starProjection_eq_self_iff.mpr hx, ← add_smul, ← RCLike.ofReal_add, sub_add_cancel,
      RCLike.ofReal_one, one_smul]

/-- Nelson--Neumann relaxed projection paracontractivity: for `0 < ω < 2`,
`PaperLib.Submodule.relaxedProjection U ω` is a paracontraction on `E`. -/
theorem isParacontraction_relaxedProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {ω : ℝ} (hω₀ : 0 < ω) (hω₂ : ω < 2) :
    ContinuousLinearMap.IsParacontraction (relaxedProjection U ω) := by
  have hpos : 0 < ω * (2 - ω) := mul_pos hω₀ (sub_pos.mpr hω₂)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hsq : ‖relaxedProjection U ω x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [norm_sq_sub_norm_relaxedProjection_sq U ω x,
        mul_nonneg hpos.le (sq_nonneg ‖Uᗮ.starProjection x‖)]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)
  · rw [← ContinuousLinearMap.mem_fixedSubmodule_iff,
      fixedSubmodule_relaxedProjection U hω₀.ne']
    have hdrop := norm_sq_sub_norm_relaxedProjection_sq U ω x
    refine ⟨fun hnorm ↦ ?_, fun hx ↦ ?_⟩
    · rw [hnorm, sub_self] at hdrop
      have horth_zero : Uᗮ.starProjection x = 0 := norm_eq_zero.mp <|
        (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hdrop.symm).resolve_left hpos.ne')
      rw [U.starProjection_orthogonal_val, sub_eq_zero] at horth_zero
      exact U.starProjection_eq_self_iff.mp horth_zero.symm
    · rw [ContinuousLinearMap.mem_fixedSubmodule_iff.mp
        ((fixedSubmodule_relaxedProjection U hω₀.ne').symm ▸ hx)]

end StarProjection

end PaperLib.Submodule

namespace PaperLib.ContinuousLinearMap

section LeftProd

variable {𝕜 E : Type*} [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]

/-- Left-accumulated operator product sequence `Π_n(P)` associated with `P : ℕ → E →L[𝕜] E`,
defined by `leftProd P 0 = id` and `leftProd P (n + 1) = (P n).comp (leftProd P n)`. -/
def leftProd (P : ℕ → E →L[𝕜] E) : ℕ → E →L[𝕜] E
  | 0 => ContinuousLinearMap.id 𝕜 E
  | n + 1 => (P n).comp (leftProd P n)

/-- Definitional recursion step for `PaperLib.ContinuousLinearMap.leftProd`. -/
theorem leftProd_def (P : ℕ → E →L[𝕜] E) (n : ℕ) :
    leftProd P n =
      match n with
      | 0 => ContinuousLinearMap.id 𝕜 E
      | m + 1 => (P m).comp (leftProd P m) := by
  cases n <;> rfl

@[simp, grind =]
theorem leftProd_zero (P : ℕ → E →L[𝕜] E) : leftProd P 0 = ContinuousLinearMap.id 𝕜 E := by rfl

@[simp, grind =]
theorem leftProd_succ (P : ℕ → E →L[𝕜] E) (n : ℕ) :
    leftProd P (n + 1) = (P n).comp (leftProd P n) := by rfl

/-- Shift-concatenation law `Π_{n + m}(P) = Π_m(fun k ↦ P (n + k)) ∘ Π_n(P)`. -/
theorem leftProd_add (P : ℕ → E →L[𝕜] E) (n m : ℕ) :
    leftProd P (n + m) = (leftProd (fun k ↦ P (n + k)) m).comp (leftProd P n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, leftProd_succ, ih, leftProd_succ, ContinuousLinearMap.comp_assoc]

/-- Left-accumulated product of a constant sequence `fun _ ↦ T` equals the operator power
`T ^ n`. -/
theorem leftProd_const (T : E →L[𝕜] E) (n : ℕ) : leftProd (fun _ ↦ T) n = T ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [leftProd_succ, ih, pow_succ', ContinuousLinearMap.mul_def]

/-- If `x` is fixed by `P k` for all `k < n`, then `leftProd P n x = x`. -/
theorem leftProd_apply_eq_self_of_forall_lt {P : ℕ → E →L[𝕜] E} {x : E} {n : ℕ}
    (hx : ∀ k < n, P k x = x) : leftProd P n x = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [leftProd_succ, ContinuousLinearMap.comp_apply, ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk),
      hx n (Nat.lt_succ_self n)]

/-- Common fixed points of `(P k)` are fixed by every finite left product `leftProd P n`. -/
theorem leftProd_apply_eq_self {P : ℕ → E →L[𝕜] E} {x : E}
    (hx : ∀ k, x ∈ fixedSubmodule (P k)) (n : ℕ) : leftProd P n x = x :=
  leftProd_apply_eq_self_of_forall_lt fun k _ ↦ mem_fixedSubmodule_iff.mp (hx k)

/-- Vectors in `⨅ k, fixedSubmodule (P k)` are fixed by `leftProd P n` for all `n`. -/
theorem leftProd_apply_of_mem_iInf_fixedSubmodule {P : ℕ → E →L[𝕜] E} {x : E}
    (hx : x ∈ ⨅ k : ℕ, fixedSubmodule (P k)) (n : ℕ) : leftProd P n x = x :=
  leftProd_apply_eq_self (Submodule.mem_iInf _ |>.mp hx) n

end LeftProd

section LeftProdNormed

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- If each `P k` is pointwise nonexpansive, the trajectory norms `n ↦ ‖leftProd P n x‖` form an
antitone sequence. -/
theorem antitone_norm_leftProd_apply {P : ℕ → E →L[𝕜] E}
    (hcontr : ∀ k x, ‖P k x‖ ≤ ‖x‖) (x : E) : Antitone (fun n ↦ ‖leftProd P n x‖) :=
  antitone_nat_of_succ_le fun n ↦ hcontr n (leftProd P n x)

/-- If each `P k` is pointwise nonexpansive, `‖leftProd P n x‖ ≤ ‖x‖` for every `n` and `x`. -/
theorem norm_leftProd_apply_le {P : ℕ → E →L[𝕜] E}
    (hcontr : ∀ k x, ‖P k x‖ ≤ ‖x‖) (n : ℕ) (x : E) : ‖leftProd P n x‖ ≤ ‖x‖ :=
  antitone_norm_leftProd_apply hcontr x (Nat.zero_le n)

/-- Every finite left product of paracontractions is a paracontraction. -/
theorem isParacontraction_leftProd {P : ℕ → E →L[𝕜] E}
    (hpar : ∀ k, IsParacontraction (P k)) (n : ℕ) : IsParacontraction (leftProd P n) := by
  induction n with
  | zero => exact isParacontraction_id
  | succ n ih => exact (hpar n).comp ih

/-- Trajectory norms under a sequence of paracontractions are antitone. -/
theorem antitone_norm_leftProd_apply_of_isParacontraction {P : ℕ → E →L[𝕜] E}
    (hpar : ∀ k, IsParacontraction (P k)) (x : E) : Antitone (fun n ↦ ‖leftProd P n x‖) :=
  antitone_norm_leftProd_apply (fun k ↦ (hpar k).norm_apply_le) x

/-- The fixed-point submodule of `leftProd P n` for paracontractions `P k` is the intersection
`⨅ k < n, fixedSubmodule (P k)`. -/
theorem fixedSubmodule_leftProd {P : ℕ → E →L[𝕜] E}
    (hpar : ∀ k, IsParacontraction (P k)) (n : ℕ) :
    fixedSubmodule (leftProd P n) = ⨅ k < n, fixedSubmodule (P k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    rw [leftProd_succ, (hpar n).fixedSubmodule_comp (isParacontraction_leftProd hpar n),
      Submodule.mem_inf, ih]
    simp only [Submodule.mem_iInf, mem_fixedSubmodule_iff]
    exact ⟨fun ⟨hn, hlt⟩ k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hlt k) (· ▸ hn),
      fun h ↦ ⟨h n (Nat.lt_succ_self n), fun k hk ↦ h k (Nat.lt_succ_of_lt hk)⟩⟩

end LeftProdNormed

section LeftProdInner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If every `P k` is symmetric and fixes `M` pointwise, then `leftProd P n` preserves `Mᗮ` for
all `n : ℕ`. -/
theorem leftProd_mem_orthogonal {P : ℕ → E →L[𝕜] E}
    (hsym : ∀ k x y, ⟪P k x, y⟫_𝕜 = ⟪x, P k y⟫_𝕜) {M : Submodule 𝕜 E}
    (hM : ∀ k, M ≤ fixedSubmodule (P k)) {z : E} (hz : z ∈ Mᗮ) (n : ℕ) :
    leftProd P n z ∈ Mᗮ := by
  induction n with
  | zero => simpa using hz
  | succ n ih => exact map_mem_orthogonal_of_le_fixedSubmodule (hsym n) (hM n) ih

end LeftProdInner

section AmemiyaAndo

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For any finite orthonormal basis `b` of `E` and any continuous linear map `A : E →L[𝕜] F`, the
operator norm is bounded by `∑ i, ‖A (b i)‖`. -/
theorem opNorm_le_sum_orthonormalBasis {ι F : Type*} [Fintype ι] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (b : OrthonormalBasis ι 𝕜 E) (A : E →L[𝕜] F) :
    ‖A‖ ≤ ∑ i : ι, ‖A (b i)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun x ↦ ?_
  calc ‖A x‖
    _ = ‖A (∑ i : ι, ⟪b i, x⟫_𝕜 • b i)‖ := by rw [b.sum_repr']
    _ = ‖∑ i : ι, ⟪b i, x⟫_𝕜 • A (b i)‖ := by simp_rw [map_sum, map_smul]
    _ ≤ ∑ i : ι, ‖⟪b i, x⟫_𝕜 • A (b i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖⟪b i, x⟫_𝕜‖ * ‖A (b i)‖ := by simp_rw [norm_smul]
    _ ≤ ∑ i : ι, (‖b i‖ * ‖x‖) * ‖A (b i)‖ := by
        gcongr with i; exact norm_inner_le_norm (b i) x
    _ = (∑ i : ι, ‖A (b i)‖) * ‖x‖ := by
        simp_rw [b.norm_eq_one, one_mul, mul_comm ‖x‖, Finset.sum_mul]

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

variable [FiniteDimensional 𝕜 E]

/-- On a finite-dimensional inner product space `E`, convergence of continuous linear maps in
operator norm is equivalent to pointwise (strong) convergence on `E`. -/
theorem tendsto_iff_forall_apply_tendsto {α F : Type*} {l : Filter α}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {T : α → E →L[𝕜] F} {S : E →L[𝕜] F} :
    Tendsto T l (𝓝 S) ↔ ∀ x : E, Tendsto (fun a ↦ T a x) l (𝓝 (S x)) := by
  refine ⟨fun h x ↦ ((ContinuousLinearMap.apply 𝕜 F x).continuous.tendsto S).comp h, fun h ↦ ?_⟩
  let b := stdOrthonormalBasis 𝕜 E
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun a ↦ opNorm_le_sum_orthonormalBasis b (T a - S)) ?_
  exact tendsto_sum_zero Finset.univ fun i _ ↦ tendsto_iff_norm_sub_tendsto_zero.mp (h (b i))

/-- **Finite-Dimensional Amemiya--Ando Theorem (Strong Convergence)**: if `P : ℕ → E →L[𝕜] E` is a
sequence of symmetric paracontractions on a finite-dimensional inner product space `E` with finite
range such that every `P k` occurs infinitely often, then for every `x : E` the left-accumulated
products `leftProd P n x` converge to the orthogonal projection of `x` onto the common fixed-point
submodule `⨅ k, fixedSubmodule (P k)`. -/
theorem tendsto_leftProd_apply_starProjection {P : ℕ → E →L[𝕜] E}
    (hpar : ∀ n, IsParacontraction (P n))
    (hsym : ∀ n x y, ⟪P n x, y⟫_𝕜 = ⟪x, P n y⟫_𝕜)
    (hfin : (Set.range P).Finite)
    (hfreq : ∀ k, ∃ᶠ n in atTop, P n = P k)
    (x : E) :
    Tendsto (fun n ↦ leftProd P n x) atTop
      (𝓝 ((⨅ k : ℕ, fixedSubmodule (P k)).starProjection x)) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  set M : Submodule 𝕜 E := ⨅ k : ℕ, fixedSubmodule (P k)
  set y : E := M.starProjection x
  set z₀ : E := x - y
  have hy_fix : ∀ n : ℕ, leftProd P n y = y :=
    leftProd_apply_of_mem_iInf_fixedSubmodule (M.starProjection_apply_mem x)
  have hx_decomp : ∀ n : ℕ, leftProd P n x = y + leftProd P n z₀ := fun n ↦ by
    rw [(add_sub_cancel y x).symm, map_add, hy_fix n]
  suffices hz_zero : Tendsto (fun n ↦ leftProd P n z₀) atTop (𝓝 0) by
    have hsum := tendsto_const_nhds (x := y).add hz_zero
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ (hx_decomp n).symm
  set z : ℕ → E := fun n ↦ leftProd P n z₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hz_orth : ∀ n : ℕ, z n ∈ Mᗮ :=
    leftProd_mem_orthogonal hsym (fun k ↦ iInf_le _ k) (M.sub_starProjection_mem_orthogonal x)
  have hanti : Antitone (fun n ↦ ‖z n‖) :=
    antitone_norm_leftProd_apply_of_isParacontraction hpar z₀
  have hbdd : BddBelow (Set.range fun n ↦ ‖z n‖) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg (z n)⟩
  set L : ℝ := ⨅ n : ℕ, ‖z n‖
  have hL_tendsto : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := Real.iInf_nonneg fun n ↦ norm_nonneg (z n)
  have hL_le : ∀ n : ℕ, L ≤ ‖z n‖ := fun n ↦ ciInf_le hbdd n
  suffices hL_eq : L = 0 from hL_eq ▸ hL_tendsto
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  obtain ⟨w, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : E) ‖z₀‖).tendsto_subseq fun n ↦
      mem_closedBall_zero_iff.mpr (hanti (Nat.zero_le n))
  have hw_norm : ‖w‖ = L :=
    tendsto_nhds_unique hφ_tendsto.norm (hL_tendsto.comp hφ_mono.tendsto_atTop)
  have hw_orth : w ∈ Mᗮ :=
    M.isClosed_orthogonal.mem_of_tendsto hφ_tendsto (Eventually.of_forall fun k ↦ hz_orth (φ k))
  have hw_not_mem : w ∉ M := fun hwM ↦ by
    have hw0 : w = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal M w).mp hw_orth w hwM)
    rw [hw0, norm_zero] at hw_norm; linarith
  have hk₀_ex : ∃ k₀ : ℕ, P k₀ w ≠ w := by
    by_contra hall; push Not at hall; exact hw_not_mem (Submodule.mem_iInf _ |>.mpr hall)
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  let I : Finset (E →L[𝕜] E) := hfin.toFinset
  have hP_mem_I : ∀ n : ℕ, P n ∈ I := fun n ↦ hfin.mem_toFinset.mpr ⟨n, rfl⟩
  let B : Finset (E →L[𝕜] E) := I.filter fun Q ↦ Q w ≠ w
  have hB_nonempty : B.Nonempty := ⟨P k₀, Finset.mem_filter.mpr ⟨hP_mem_I k₀, hk₀⟩⟩
  let δ : ℝ := B.inf' hB_nonempty fun Q ↦ L - ‖Q w‖
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hB_nonempty).mpr fun Q hQ ↦ by
    obtain ⟨hQI, hQw⟩ := Finset.mem_filter.mp hQ
    obtain ⟨k, rfl⟩ := hfin.mem_toFinset.mp hQI
    linarith [(hpar k).norm_apply_lt_of_ne hQw]
  have hB_le : ∀ Q ∈ B, ‖Q w‖ ≤ L - δ := fun Q hQ ↦ by
    linarith [Finset.inf'_le (fun R ↦ L - ‖R w‖) hQ]
  obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp hφ_tendsto (δ / 2) (half_pos hδ_pos)
  set N : ℕ := φ r₀
  have hN_close : ‖z N - w‖ < δ / 2 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hr₀ r₀ le_rfl
  obtain ⟨n₁, hn₁_ge, hn₁_eq⟩ := Filter.frequently_atTop.mp (hfreq k₀) N
  have hex_move : ∃ n : ℕ, N ≤ n ∧ P n w ≠ w := ⟨n₁, hn₁_ge, hn₁_eq ▸ hk₀⟩
  let m : ℕ := Nat.find hex_move
  obtain ⟨hm_ge, hm_ne⟩ := Nat.find_spec hex_move
  have hstay : ∀ j : ℕ, N ≤ j → j ≤ m → ‖z j - w‖ ≤ ‖z N - w‖ := by
    intro j hjN hjm
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hjN]
    | succ j ih =>
      rcases eq_or_lt_of_le hjN with hEq | hlt
      · rw [← hEq]
      · have hj_ge : N ≤ j := Nat.lt_succ_iff.mp hlt
        have hj_lt_m : j < m := Nat.lt_of_succ_le hjm
        have hPj_fix : P j w = w := by
          by_contra hne; exact Nat.find_min hex_move hj_lt_m ⟨hj_ge, hne⟩
        have hstep : z (j + 1) - w = P j (z j - w) := by
          change P j (z j) - w = P j (z j - w); rw [map_sub, hPj_fix]
        calc ‖z (j + 1) - w‖
          _ = ‖P j (z j - w)‖ := congr_arg norm hstep
          _ ≤ ‖z j - w‖ := (hpar j).norm_apply_le (z j - w)
          _ ≤ ‖z N - w‖ := ih hj_ge hj_lt_m.le
  have hzm_close : ‖z m - w‖ < δ / 2 := (hstay m hm_ge le_rfl).trans_lt hN_close
  have hPm_w : ‖P m w‖ ≤ L - δ := hB_le (P m) (Finset.mem_filter.mpr ⟨hP_mem_I m, hm_ne⟩)
  have hzm1_eq : z (m + 1) = P m w + P m (z m - w) := by
    change P m (z m) = P m w + P m (z m - w); rw [← map_add, add_sub_cancel]
  have hstep_le : ‖z (m + 1)‖ ≤ (L - δ) + ‖z m - w‖ :=
    calc ‖z (m + 1)‖
      _ = ‖P m w + P m (z m - w)‖ := congr_arg norm hzm1_eq
      _ ≤ ‖P m w‖ + ‖P m (z m - w)‖ := norm_add_le _ _
      _ ≤ (L - δ) + ‖z m - w‖ := add_le_add hPm_w ((hpar m).norm_apply_le (z m - w))
  linarith [hL_le (m + 1)]

/-- **Finite-Dimensional Amemiya--Ando Theorem (Operator-Norm Convergence)**: under the hypotheses
of `tendsto_leftProd_apply_starProjection`, the operator products `leftProd P n` converge in the
operator norm on `E →L[𝕜] E` to `(⨅ k, fixedSubmodule (P k)).starProjection`. -/
theorem tendsto_leftProd_starProjection {P : ℕ → E →L[𝕜] E}
    (hpar : ∀ n, IsParacontraction (P n))
    (hsym : ∀ n x y, ⟪P n x, y⟫_𝕜 = ⟪x, P n y⟫_𝕜)
    (hfin : (Set.range P).Finite)
    (hfreq : ∀ k, ∃ᶠ n in atTop, P n = P k) :
    Tendsto (leftProd P) atTop
      (𝓝 (⨅ k : ℕ, fixedSubmodule (P k)).starProjection) :=
  tendsto_iff_forall_apply_tendsto.mpr
    (tendsto_leftProd_apply_starProjection hpar hsym hfin hfreq)

end AmemiyaAndo

section Periodic

variable {𝕜 E : Type*}

private lemma periodic_add_mul {α : Type*} {f : ℕ → α} {m : ℕ} (hper : Function.Periodic f m)
    (q r : ℕ) : f (r + q * m) = f r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

private lemma periodic_mod_eq {α : Type*} {f : ℕ → α} {m : ℕ} (hper : Function.Periodic f m)
    (k : ℕ) : f k = f (k % m) := by
  have hk : k = k % m + (k / m) * m := by rw [Nat.mul_comm, Nat.mod_add_div]
  conv_lhs => rw [hk]
  exact periodic_add_mul hper (k / m) (k % m)

/-- For an `m`-periodic operator sequence `P` with `0 < m`, the countable intersection of fixed
submodules equals the finite intersection over `Fin m`. -/
theorem iInf_fixedSubmodule_of_periodic [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E]
    [Module 𝕜 E] {P : ℕ → E →L[𝕜] E} {m : ℕ} (hm : 0 < m) (hper : Function.Periodic P m) :
    (⨅ k : ℕ, fixedSubmodule (P k)) = ⨅ i : Fin m, fixedSubmodule (P i) := by
  refine le_antisymm (le_iInf fun i ↦ iInf_le _ i.val) (le_iInf fun k ↦ ?_)
  rw [periodic_mod_eq hper k]
  exact iInf_le (fun i : Fin m ↦ fixedSubmodule (P i)) ⟨k % m, Nat.mod_lt k hm⟩

private lemma finite_range_of_periodic {α : Type*} {f : ℕ → α} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic f m) : (Set.range f).Finite := by
  classical
  refine ((Finset.range m).image f).finite_toSet.subset ?_
  rintro _ ⟨k, rfl⟩
  rw [periodic_mod_eq hper k, Finset.mem_coe, Finset.mem_image]
  exact ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm), rfl⟩

private lemma frequently_eq_of_periodic {α : Type*} {f : ℕ → α} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic f m) (k : ℕ) : ∃ᶠ n in atTop, f n = f k := by
  rw [Filter.frequently_atTop]
  intro N
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  exact ⟨k + N * m, by omega, periodic_add_mul hper N k⟩

variable [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Operator-norm convergence of `leftProd P` for an `m`-periodic (`0 < m`) sequence of symmetric
paracontractions on a finite-dimensional inner product space. -/
theorem tendsto_leftProd_starProjection_of_periodic {P : ℕ → E →L[𝕜] E} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic P m)
    (hpar : ∀ i : Fin m, IsParacontraction (P i))
    (hsym : ∀ (i : Fin m) (x y : E), ⟪P i x, y⟫_𝕜 = ⟪x, P i y⟫_𝕜) :
    Tendsto (leftProd P) atTop (𝓝 (⨅ i : Fin m, fixedSubmodule (P i)).starProjection) := by
  have hpar_all : ∀ n : ℕ, IsParacontraction (P n) := fun n ↦
    periodic_mod_eq hper n ▸ hpar ⟨n % m, Nat.mod_lt n hm⟩
  have hsym_all : ∀ n x y, ⟪P n x, y⟫_𝕜 = ⟪x, P n y⟫_𝕜 := fun n x y ↦
    periodic_mod_eq hper n ▸ hsym ⟨n % m, Nat.mod_lt n hm⟩ x y
  rw [← iInf_fixedSubmodule_of_periodic hm hper]
  exact tendsto_leftProd_starProjection hpar_all hsym_all
    (finite_range_of_periodic hm hper) (frequently_eq_of_periodic hm hper)

/-- Pointwise convergence of `leftProd P` for an `m`-periodic (`0 < m`) sequence of symmetric
paracontractions on a finite-dimensional inner product space. -/
theorem tendsto_leftProd_apply_starProjection_of_periodic {P : ℕ → E →L[𝕜] E} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic P m)
    (hpar : ∀ i : Fin m, IsParacontraction (P i))
    (hsym : ∀ (i : Fin m) (x y : E), ⟪P i x, y⟫_𝕜 = ⟪x, P i y⟫_𝕜) (x : E) :
    Tendsto (fun n ↦ leftProd P n x) atTop
      (𝓝 ((⨅ i : Fin m, fixedSubmodule (P i)).starProjection x)) :=
  tendsto_iff_forall_apply_tendsto.mp
    (tendsto_leftProd_starProjection_of_periodic hm hper hpar hsym) x

end Periodic

end PaperLib.ContinuousLinearMap

namespace PaperLib.Submodule

section ProjectionProducts

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Amemiya--Ando Theorem for Orthogonal Projections (Operator-Norm Convergence)**: on a
finite-dimensional inner product space `E`, if `U : ℕ → Submodule 𝕜 E` has finite range and each
`U k` occurs infinitely often, then `leftProd (fun n ↦ (U n).starProjection)` converges in operator
norm to `(⨅ k, U k).starProjection`. -/
theorem tendsto_leftProd_starProjection {U : ℕ → Submodule 𝕜 E}
    (hfin : (Set.range U).Finite)
    (hfreq : ∀ k, ∃ᶠ n in atTop, U n = U k) :
    Tendsto (ContinuousLinearMap.leftProd fun n ↦ (U n).starProjection) atTop
      (𝓝 (⨅ k : ℕ, U k).starProjection) := by
  have hfinP : (Set.range fun n ↦ (U n).starProjection).Finite :=
    (hfin.image fun V : Submodule 𝕜 E ↦ V.starProjection).subset <| by
      rintro _ ⟨n, rfl⟩; exact ⟨U n, ⟨n, rfl⟩, rfl⟩
  have hfreqP : ∀ k, ∃ᶠ n in atTop, (U n).starProjection = (U k).starProjection := fun k ↦
    (hfreq k).mono fun n hn ↦ congr_arg (fun V : Submodule 𝕜 E ↦ V.starProjection) hn
  have hiInf :
      (⨅ k : ℕ, ContinuousLinearMap.fixedSubmodule (U k).starProjection) = ⨅ k : ℕ, U k := by
    simp_rw [fixedSubmodule_starProjection]
  rw [← hiInf]
  exact ContinuousLinearMap.tendsto_leftProd_starProjection
    (fun n ↦ isParacontraction_starProjection (U n))
    (fun n ↦ inner_starProjection_symm (U n)) hfinP hfreqP

/-- **Amemiya--Ando Theorem for Orthogonal Projections (Strong Convergence)**: pointwise version of
`PaperLib.Submodule.tendsto_leftProd_starProjection` at any vector `x : E`. -/
theorem tendsto_leftProd_starProjection_apply {U : ℕ → Submodule 𝕜 E}
    (hfin : (Set.range U).Finite)
    (hfreq : ∀ k, ∃ᶠ n in atTop, U n = U k) (x : E) :
    Tendsto (fun n ↦ ContinuousLinearMap.leftProd (fun m ↦ (U m).starProjection) n x) atTop
      (𝓝 ((⨅ k : ℕ, U k).starProjection x)) :=
  ContinuousLinearMap.tendsto_iff_forall_apply_tendsto.mp
    (tendsto_leftProd_starProjection hfin hfreq) x

/-- Periodic specialization of `PaperLib.Submodule.tendsto_leftProd_starProjection`: for an
`m`-periodic (`0 < m`) sequence of subspaces `U`, `leftProd (fun n ↦ (U n).starProjection)`
converges in operator norm to `(⨅ i : Fin m, U i).starProjection`. -/
theorem tendsto_leftProd_starProjection_of_periodic {U : ℕ → Submodule 𝕜 E} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic U m) :
    Tendsto (ContinuousLinearMap.leftProd fun n ↦ (U n).starProjection) atTop
      (𝓝 (⨅ i : Fin m, U i).starProjection) := by
  have hperP : Function.Periodic (fun n ↦ (U n).starProjection) m := fun n ↦
    congr_arg (fun V : Submodule 𝕜 E ↦ V.starProjection) (hper n)
  have hiInf :
      (⨅ i : Fin m, ContinuousLinearMap.fixedSubmodule (U i).starProjection) =
        ⨅ i : Fin m, U i := by
    simp_rw [fixedSubmodule_starProjection]
  rw [← hiInf]
  exact ContinuousLinearMap.tendsto_leftProd_starProjection_of_periodic hm hperP
    (fun i ↦ isParacontraction_starProjection (U i))
    (fun i ↦ inner_starProjection_symm (U i))

end ProjectionProducts

end PaperLib.Submodule

namespace PaperLib.EuclideanSpace

section Witnesses

/-- The coordinate plane `{(x₀, x₁, x₂) ∈ ℝ³ | x₀ = 0} = (ℝ ∙ e₀)ᗮ` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def coordZeroOrthogonalPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ

/-- Definitional expansion of `PaperLib.EuclideanSpace.coordZeroOrthogonalPlane`. -/
theorem coordZeroOrthogonalPlane_def :
    coordZeroOrthogonalPlane = (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ := by rfl

/-- The diagonal plane `{(x₀, x₁, x₂) ∈ ℝ³ | x₀ = x₁} = (ℝ ∙ (e₀ - e₁))ᗮ` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def diagXYPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
    EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))ᗮ

/-- Definitional expansion of `PaperLib.EuclideanSpace.diagXYPlane`. -/
theorem diagXYPlane_def :
    diagXYPlane = (ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))ᗮ := by rfl

/-- The `2`-periodic sequence of planes in `EuclideanSpace ℝ (Fin 3)` alternating between
`coordZeroOrthogonalPlane` and `diagXYPlane`. -/
noncomputable def periodicPlaneSeq (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  if n % 2 = 0 then coordZeroOrthogonalPlane else diagXYPlane

/-- Definitional expansion of `PaperLib.EuclideanSpace.periodicPlaneSeq`. -/
theorem periodicPlaneSeq_def (n : ℕ) :
    periodicPlaneSeq n = if n % 2 = 0 then coordZeroOrthogonalPlane else diagXYPlane := by rfl

@[simp, grind =]
theorem periodicPlaneSeq_zero : periodicPlaneSeq 0 = coordZeroOrthogonalPlane := by rfl

@[simp, grind =]
theorem periodicPlaneSeq_one : periodicPlaneSeq 1 = diagXYPlane := by rfl

private lemma single_fin3_ne_zero (i : Fin 3) : EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun h ↦ by
  have hi : (EuclideanSpace.single i (1 : ℝ)) i = (0 : EuclideanSpace ℝ (Fin 3)) i :=
    congr_arg (fun v ↦ v i) h
  simp at hi

private lemma single_zero_sub_one_fin3_ne_zero :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ≠ 0 := fun h ↦ by
  have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 :=
    congr_arg (fun v ↦ v 0) h
  simp at h0

/-- Both `coordZeroOrthogonalPlane` and `diagXYPlane` are two-dimensional planes in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem finrank_coordZeroOrthogonalPlane_and_diagXYPlane :
    Module.finrank ℝ coordZeroOrthogonalPlane = 2 ∧ Module.finrank ℝ diagXYPlane = 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  exact ⟨Submodule.finrank_orthogonal_span_singleton (single_fin3_ne_zero 0),
    Submodule.finrank_orthogonal_span_singleton single_zero_sub_one_fin3_ne_zero⟩

/-- The orthogonal projections onto `coordZeroOrthogonalPlane` and `diagXYPlane` do not commute. -/
theorem starProjection_coordZeroOrthogonalPlane_ne_comm_diagXYPlane :
    coordZeroOrthogonalPlane.starProjection.comp diagXYPlane.starProjection ≠
      diagXYPlane.starProjection.comp coordZeroOrthogonalPlane.starProjection := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hP0_e₀ : coordZeroOrthogonalPlane.starProjection e₀ = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero e₀
  have hP1_e₀ : diagXYPlane.starProjection e₀ = (2⁻¹ : ℝ) • (e₀ + e₁) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [diagXYPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right,
        inner_add_right, inner_sub_left, inner_sub_left]
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
    · rw [diagXYPlane_def, Submodule.orthogonal_orthogonal]
      have hsub : e₀ - (2⁻¹ : ℝ) • (e₀ + e₁) = (2⁻¹ : ℝ) • (e₀ - e₁) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hP0_P1 : coordZeroOrthogonalPlane.starProjection (diagXYPlane.starProjection e₀) =
      (2⁻¹ : ℝ) • e₁ := by
    rw [hP1_e₀, map_smul, map_add, hP0_e₀, zero_add]
    congr 1
    refine coordZeroOrthogonalPlane.starProjection_eq_self_iff.mpr ?_
    rw [coordZeroOrthogonalPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_single_left]
    simp [e₁]
  intro hcomm
  have heval := DFunLike.congr_fun hcomm e₀
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP0_P1, hP0_e₀, map_zero]
    at heval
  have hcoord1 : ((2⁻¹ : ℝ) • e₁) 1 = (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    congr_arg (fun v ↦ v 1) heval
  simp [e₁] at hcoord1

/-- The countable intersection of `periodicPlaneSeq` is the one-dimensional `z`-axis
`ℝ ∙ e₂` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem iInf_periodicPlaneSeq :
    (⨅ k : ℕ, periodicPlaneSeq k) = ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
      Module.finrank ℝ ↥(⨅ k : ℕ, periodicPlaneSeq k) = 1 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hEq : (⨅ k : ℕ, periodicPlaneSeq k) = ℝ ∙ e₂ := by
    ext x
    rw [Submodule.mem_iInf, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx0 : x ∈ coordZeroOrthogonalPlane := hx 0
      have hx1 : x ∈ diagXYPlane := hx 1
      simp only [coordZeroOrthogonalPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.inner_single_left, map_one, one_mul] at hx0
      simp only [diagXYPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul, hx0, zero_sub,
        neg_eq_zero] at hx1
      refine ⟨x 2, ?_⟩
      ext i; fin_cases i <;> simp [e₂, hx0, hx1]
    · rintro ⟨c, rfl⟩ k
      rw [periodicPlaneSeq_def]
      split_ifs
      · rw [coordZeroOrthogonalPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
          inner_smul_right, EuclideanSpace.inner_single_left]; simp [e₂]
      · rw [diagXYPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
          inner_smul_right, inner_sub_left, EuclideanSpace.inner_single_left,
          EuclideanSpace.inner_single_left]; simp [e₂]
  exact ⟨hEq, hEq ▸ finrank_span_singleton (single_fin3_ne_zero 2)⟩

/-- Positive non-commuting witness in `EuclideanSpace ℝ (Fin 3)`: `periodicPlaneSeq` has finite
range, recurs infinitely often, and its left-accumulated projection products converge in operator
norm to the rank-one line projection `(ℝ ∙ e₂).starProjection`. -/
theorem tendsto_leftProd_periodicPlaneSeq :
    (Set.range periodicPlaneSeq).Finite ∧
      (∀ k, ∃ᶠ n in atTop, periodicPlaneSeq n = periodicPlaneSeq k) ∧
      Tendsto (ContinuousLinearMap.leftProd fun n ↦ (periodicPlaneSeq n).starProjection) atTop
        (𝓝 (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).starProjection) := by
  have hfin : (Set.range periodicPlaneSeq).Finite :=
    (({coordZeroOrthogonalPlane, diagXYPlane} : Set _).toFinite).subset <| by
      rintro _ ⟨n, rfl⟩; rw [periodicPlaneSeq_def]; split_ifs <;> simp
  have hfreq : ∀ k, ∃ᶠ n in atTop, periodicPlaneSeq n = periodicPlaneSeq k := fun k ↦
    Filter.frequently_atTop.mpr fun N ↦ ⟨k + 2 * N, by omega, by simp [periodicPlaneSeq_def]⟩
  refine ⟨hfin, hfreq, ?_⟩
  rw [← Submodule.starProjection_congr iInf_periodicPlaneSeq.1]
  exact Submodule.tendsto_leftProd_starProjection hfin hfreq

/-- Sharpness witness 1 in `EuclideanSpace ℝ (Fin 2)` (dropping `hfreq`): `U 0 = ℝ ∙ (e₀ + e₁)`
and `U (n + 1) = ℝ ∙ e₀` for all `n`. -/
noncomputable def nonRecurrentLineSeq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  | _ + 1 => ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `PaperLib.EuclideanSpace.nonRecurrentLineSeq`. -/
theorem nonRecurrentLineSeq_def (n : ℕ) :
    nonRecurrentLineSeq n =
      match n with
      | 0 => ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      | _ + 1 => ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  cases n <;> rfl

@[simp, grind =]
theorem nonRecurrentLineSeq_zero :
    nonRecurrentLineSeq 0 = ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem nonRecurrentLineSeq_succ (n : ℕ) :
    nonRecurrentLineSeq (n + 1) = ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- `nonRecurrentLineSeq` has finite range `{U 0, U 1}`. -/
theorem finite_range_nonRecurrentLineSeq : (Set.range nonRecurrentLineSeq).Finite :=
  (({nonRecurrentLineSeq 0, nonRecurrentLineSeq 1} : Set _).toFinite).subset <| by
    rintro _ ⟨_ | n, rfl⟩ <;> simp

/-- The intersection `⨅ k, nonRecurrentLineSeq k` is `⊥`. -/
theorem iInf_nonRecurrentLineSeq : (⨅ k : ℕ, nonRecurrentLineSeq k) = ⊥ := by
  ext x
  rw [Submodule.mem_iInf, Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hx 0)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hx 1)
    have h1_a : (a • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 = x 1 := congr_arg (fun v ↦ v 1) ha
    have h1_b : (b • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 :=
      congr_arg (fun v ↦ v 1) hb
    simp at h1_a h1_b
    have ha0 : a = 0 := by linarith
    rw [← ha, ha0, zero_smul]
  · rintro rfl _; exact Submodule.zero_mem _

/-- For every `n ≥ 2`, the left-accumulated projection product of `nonRecurrentLineSeq` maps
`e₀ + e₁` to `e₀`. -/
theorem leftProd_nonRecurrentLineSeq_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ContinuousLinearMap.leftProd (fun k ↦ (nonRecurrentLineSeq k).starProjection) n
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      EuclideanSpace.single 0 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hstep1 : ContinuousLinearMap.leftProd (fun k ↦ (nonRecurrentLineSeq k).starProjection) 1
      (e₀ + e₁) = e₀ + e₁ := by
    rw [ContinuousLinearMap.leftProd_succ, ContinuousLinearMap.leftProd_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    exact (nonRecurrentLineSeq 0).starProjection_eq_self_iff.mpr
      (Submodule.mem_span_singleton_self _)
  have hstep2 : ContinuousLinearMap.leftProd (fun k ↦ (nonRecurrentLineSeq k).starProjection) 2
      (e₀ + e₁) = e₀ := by
    rw [ContinuousLinearMap.leftProd_succ, ContinuousLinearMap.comp_apply, hstep1,
      nonRecurrentLineSeq_succ]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_span_singleton_self e₀) fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [e₁]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hd; subst hd
  induction d with
  | zero => exact hstep2
  | succ d ih =>
    have hsucc : d + 1 + 2 = (d + 2) + 1 := by omega
    have hidx : d + 2 = (d + 1) + 1 := by omega
    rw [hsucc, ContinuousLinearMap.leftProd_succ, ContinuousLinearMap.comp_apply,
      ih (by omega), hidx, nonRecurrentLineSeq_succ]
    exact (ℝ ∙ e₀).starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)

/-- Sharpness of infinitely-often recurrence (`hfreq`): `nonRecurrentLineSeq` has finite range and
`(⨅ k, nonRecurrentLineSeq k) = ⊥`, yet its left-accumulated projection products converge neither
strongly at `e₀ + e₁` nor in operator norm to `(⨅ k, nonRecurrentLineSeq k).starProjection = 0`. -/
theorem not_tendsto_leftProd_nonRecurrentLineSeq :
    (Set.range nonRecurrentLineSeq).Finite ∧
      (⨅ k : ℕ, nonRecurrentLineSeq k) = ⊥ ∧
      ¬ Tendsto (fun n ↦ ContinuousLinearMap.leftProd
          (fun k ↦ (nonRecurrentLineSeq k).starProjection) n
          (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1))
        atTop (𝓝 ((⨅ k : ℕ, nonRecurrentLineSeq k).starProjection
          (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1))) ∧
      ¬ Tendsto (ContinuousLinearMap.leftProd fun k ↦ (nonRecurrentLineSeq k).starProjection)
        atTop (𝓝 (⨅ k : ℕ, nonRecurrentLineSeq k).starProjection) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have htendsto_e₀ : Tendsto (fun n ↦ ContinuousLinearMap.leftProd
      (fun k ↦ (nonRecurrentLineSeq k).starProjection) n (e₀ + e₁)) atTop (𝓝 e₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (leftProd_nonRecurrentLineSeq_apply_of_two_le hn).symm
  have hbot_apply : (⨅ k : ℕ, nonRecurrentLineSeq k).starProjection (e₀ + e₁) = 0 := by
    rw [Submodule.starProjection_congr iInf_nonRecurrentLineSeq]; simp
  have hnot_apply : ¬ Tendsto (fun n ↦ ContinuousLinearMap.leftProd
      (fun k ↦ (nonRecurrentLineSeq k).starProjection) n (e₀ + e₁))
      atTop (𝓝 ((⨅ k : ℕ, nonRecurrentLineSeq k).starProjection (e₀ + e₁))) := fun h0 ↦ by
    rw [hbot_apply] at h0
    have hcoord0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congr_arg (fun v ↦ v 0) (tendsto_nhds_unique htendsto_e₀ h0)
    simp [e₀] at hcoord0
  refine ⟨finite_range_nonRecurrentLineSeq, iInf_nonRecurrentLineSeq, hnot_apply, fun hop ↦ ?_⟩
  exact hnot_apply (ContinuousLinearMap.tendsto_iff_forall_apply_tendsto.mp hop (e₀ + e₁))

/-- Sharpness witness 2 in `EuclideanSpace ℝ (Fin 2)` (dropping strict paracontractivity): the
constant sequence `negIdSeq n = -id`. -/
def negIdSeq : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Definitional expansion of `PaperLib.EuclideanSpace.negIdSeq`. -/
theorem negIdSeq_def :
    negIdSeq = fun _ : ℕ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

@[simp, grind =]
theorem negIdSeq_apply (n : ℕ) :
    negIdSeq n = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

/-- `-id` on `EuclideanSpace ℝ (Fin 2)` is a symmetric linear contraction that is not a
paracontraction. -/
theorem not_isParacontraction_neg_id :
    ¬ ContinuousLinearMap.IsParacontraction
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := fun hpar ↦ by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hfix : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀ = e₀ :=
    (hpar.norm_apply_eq_iff e₀).mp (by simp)
  have hcoord0 : ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀) 0 = e₀ 0 :=
    congr_arg (fun v ↦ v 0) hfix
  simp [e₀] at hcoord0; linarith

/-- Closed form `leftProd negIdSeq n = (-1) ^ n • id` for all `n : ℕ`. -/
theorem leftProd_negIdSeq (n : ℕ) :
    ContinuousLinearMap.leftProd negIdSeq n =
      ((-1 : ℝ) ^ n) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ContinuousLinearMap.leftProd_succ, ih, negIdSeq_apply, pow_succ']
    ext x; simp [neg_mul]

/-- Sharpness of strict paracontractivity: `negIdSeq` consists of symmetric contractions with
finite range and infinitely-often recurrence, yet `leftProd negIdSeq` diverges both strongly at
`e₀` and in operator norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_tendsto_leftProd_negIdSeq :
    (∀ n x, ‖negIdSeq n x‖ ≤ ‖x‖) ∧
      (∀ n x y, ⟪negIdSeq n x, y⟫_ℝ = ⟪x, negIdSeq n y⟫_ℝ) ∧
      (Set.range negIdSeq).Finite ∧
      (∀ k, ∃ᶠ n in atTop, negIdSeq n = negIdSeq k) ∧
      (¬ ∃ v : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun n ↦ ContinuousLinearMap.leftProd negIdSeq n (EuclideanSpace.single 0 1))
          atTop (𝓝 v)) ∧
      ¬ ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        Tendsto (ContinuousLinearMap.leftProd negIdSeq) atTop (𝓝 L) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hnot_vec : ¬ ∃ v : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n ↦ ContinuousLinearMap.leftProd negIdSeq n e₀) atTop (𝓝 v) := by
    rintro ⟨v, hv⟩
    have heven_mono : StrictMono (fun r : ℕ ↦ 2 * r) := fun _ _ hab ↦ by dsimp only; omega
    have hodd_mono : StrictMono (fun r : ℕ ↦ 2 * r + 1) := fun _ _ hab ↦ by dsimp only; omega
    have heven_eq : (fun r : ℕ ↦ ContinuousLinearMap.leftProd negIdSeq (2 * r) e₀) =
        fun _ ↦ e₀ := funext fun r ↦ by simp [leftProd_negIdSeq]
    have hodd_eq : (fun r : ℕ ↦ ContinuousLinearMap.leftProd negIdSeq (2 * r + 1) e₀) =
        fun _ ↦ -e₀ := funext fun r ↦ by simp [leftProd_negIdSeq, pow_succ, pow_mul]
    have hv_pos : v = e₀ := by
      have hsub := hv.comp heven_mono.tendsto_atTop
      change Tendsto (fun r : ℕ ↦ ContinuousLinearMap.leftProd negIdSeq (2 * r) e₀) atTop (𝓝 v)
        at hsub
      exact tendsto_nhds_unique (heven_eq ▸ hsub) tendsto_const_nhds
    have hv_neg : v = -e₀ := by
      have hsub := hv.comp hodd_mono.tendsto_atTop
      change Tendsto (fun r : ℕ ↦ ContinuousLinearMap.leftProd negIdSeq (2 * r + 1) e₀) atTop
        (𝓝 v) at hsub
      exact tendsto_nhds_unique (hodd_eq ▸ hsub) tendsto_const_nhds
    have hcoord0 : e₀ 0 = (-e₀) 0 := congr_arg (fun v ↦ v 0) (hv_pos.symm.trans hv_neg)
    simp [e₀] at hcoord0; linarith
  have hfin_neg : (Set.range negIdSeq).Finite :=
    (Set.finite_singleton (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).subset <| by
      rintro _ ⟨_, rfl⟩; rfl
  refine ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp [inner_neg_left, inner_neg_right],
    hfin_neg, fun _ ↦ Filter.Eventually.frequently (Eventually.of_forall fun _ ↦ rfl),
    hnot_vec, fun ⟨L, hL⟩ ↦ ?_⟩
  exact hnot_vec ⟨L e₀, ContinuousLinearMap.tendsto_iff_forall_apply_tendsto.mp hL e₀⟩

end Witnesses

end PaperLib.EuclideanSpace
