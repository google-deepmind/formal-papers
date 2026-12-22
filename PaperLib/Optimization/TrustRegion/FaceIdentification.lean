module

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.Stationarity

/-!
# Polyhedral Active-Face Identification and Projected-Ray Face Retention

Hilbert-space and finite-dimensional theory of Burke–Moré active-face identification and
projected-ray face retention on convex polyhedra `PolyhedralRep H`, built directly on
`Optimization.PolyhedralRep`, `Optimization.normalCone`, `Optimization.normalConeOrthogonal`,
`Optimization.IsNonDegenerateCriticalPoint`, `Optimization.metricProj`, and
`Optimization.projectedGradient`:

1. **Face geometry & inactive margin**: orthogonality of active-face displacements to `normalCone`,
   intrinsic-interior and subspace-plus-inactive characterizations of `R.activeFace xStar`, positive
   radius `δ > 0` keeping inactive constraints strict, finite-dimensional Farkas/orthogonal
   identities, and local affine projection `metricProj_activeFace_eq_starProjection_near`.
2. **Normal-cone interior margin & linearization**: relative-interior balls in `normalCone Ω xStar`
   and `intrinsicInterior ℝ (normalCone Ω xStar)`, plus `-V.starProjection g` linearization of
   `projectedGradient` on `intrinsicInterior ℝ (R.activeFace xStar)` near `gStar`.
3. **Burke–Moré active-face identification**: normal-cone separation via finite powerset
   minimization over realizable proper subsets of `R.activeConstraints xStar` (no compactness or
   subsequences), uniform `ε > 0` identification, and filter/sequence corollaries.
4. **Projected-ray retention & off-face identification**: on-face retention for `t ∈ Set.Icc 0 αMax`
   (matching `metricProj (R.activeFace xStar)` and `x - t • V.starProjection g`), off-face
   identification for `t ∈ Set.Icc αMin αMax` (`0 < αMin ≤ αMax`), and filter/sequence corollaries.
5. **Witnesses** on `EuclideanSpace ℝ (Fin 2)` and `ℝ`: edge midpoint on `unitBox = [0, 1]²`,
   degeneracy counterexample on `[0, 1]` (`gStar = 0`), and `t = 0` sharpness witness (`gStar = 1`).

## Main declarations

- **Face geometry & inactive margin**: `mem_normalCone_iff_of_mem_intrinsicInterior`,
  `sub_mem_normalConeOrthogonal_of_mem_intrinsicInterior`,
  `sub_mem_normalConeOrthogonal_of_mem_activeFace`, `mem_normalCone_of_mem_activeConstraints`,
  `inner_eq_zero_of_mem_normalConeOrthogonal`, `mem_intrinsicInterior_activeFace_iff`,
  `mem_activeFace_iff_sub_mem_normalConeOrthogonal_and_inactive`,
  `mem_intrinsicInterior_activeFace_iff_sub_mem_normalConeOrthogonal`,
  `exists_pos_inactive_strict_of_norm_sub_lt`, `exists_pos_activeConstraints_subset_of_norm_sub_lt`,
  `exists_pos_mem_intrinsicInterior_activeFace_of_mem`,
  `exists_pos_mem_intrinsicInterior_activeFace_of_sub_mem`, `normalConeOrthogonal_orthogonal`,
  `span_normalCone_eq_span_activeNormals`, `normalConeOrthogonal_eq_active_orth`,
  `mem_normalConeOrthogonal_iff_forall_active`,
  `metricProj_activeFace_eq_add_starProjection_of_mem`,
  `metricProj_activeFace_eq_starProjection_near`.
- **Normal-cone interior margin & linearization**:
  `exists_pos_ball_span_subset_intrinsicInterior_normalCone`,
  `exists_pos_ball_span_subset_normalCone`, `exists_pos_starProjection_orthogonal_mem_normalCone`,
  `projectedGradient_eq_neg_starProjection_of_mem_normalCone`,
  `projectedGradient_eq_neg_starProjection_of_mem_intrinsicInterior`,
  `exists_pos_projectedGradient_eq_neg_starProjection`.
- **Active-face identification**: `exists_eps_mem_intrinsicInterior_activeFace_of_normalCone`,
  `exists_eps_mem_intrinsicInterior_activeFace_of_norm_projectedGradient_lt`,
  `eventually_mem_intrinsicInterior_activeFace_of_tendsto_projectedGradient`,
  `eventually_activeConstraints_eq_of_tendsto_projectedGradient`,
  `eventually_projectedGradient_eq_neg_starProjection_of_tendsto`.
- **Projected-ray retention & off-face identification**:
  `metricProj_sub_smul_eq_self_of_neg_mem_normalCone`,
  `exists_eps_metricProj_mem_intrinsicInterior_of_mem_activeFace`,
  `exists_eps_metricProj_mem_intrinsicInterior_of_mem_Icc`,
  `eventually_metricProj_mem_intrinsicInterior_of_mem_activeFace`,
  `eventually_metricProj_mem_intrinsicInterior_of_Icc`.
- **Witnesses**: `unitBox_edge_faceIdentification_witness`,
  `degenerate_unitInterval_fails_faceIdentification_witness`,
  `offFace_zero_step_fails_retention_witness`.
-/

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

private lemma eventually_norm_sub_lt_of_tendsto {H ι : Type*} [NormedAddCommGroup H]
    {l : Filter ι} {f : ι → H} {a : H} {ε : ℝ} (hf : Tendsto f l (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in l, ‖f i - a‖ < ε := by
  simpa [Metric.mem_ball, dist_eq_norm] using hf.eventually (Metric.ball_mem_nhds a hε)

end Optimization

public section

namespace Optimization

/-! ### Polyhedral face geometry and inactive-constraint margin -/

section FaceGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Two relative interior points of `F ⊆ Ω` share the exact same `normalCone` membership. -/
theorem mem_normalCone_iff_of_mem_intrinsicInterior {Ω F : Set H} (hsub : F ⊆ Ω) {x y v : H}
    (hx : x ∈ intrinsicInterior ℝ F) (hy : y ∈ intrinsicInterior ℝ F) :
    v ∈ normalCone Ω y ↔ v ∈ normalCone Ω x := by
  rw [normalCone_eq_of_mem_intrinsicInterior hsub hy hx]

/-- Displacements from `xStar ∈ intrinsicInterior ℝ F` to any `y ∈ F` (`F ⊆ Ω`) belong to
`normalConeOrthogonal Ω xStar`. -/
theorem sub_mem_normalConeOrthogonal_of_mem_intrinsicInterior {Ω F : Set H} (hsub : F ⊆ Ω)
    {xStar y : H} (hxStar : xStar ∈ intrinsicInterior ℝ F) (hy : y ∈ F) :
    y - xStar ∈ normalConeOrthogonal Ω xStar := by
  rw [mem_normalConeOrthogonal_iff]
  intro w hw
  have hface : w ∈ faceNormalCone Ω F := by
    rwa [← normalCone_eq_faceNormalCone_of_mem_intrinsicInterior hsub hxStar]
  have hle : ⟪w, y - xStar⟫_ℝ ≤ 0 := (mem_normalCone_iff.mp hw).2 y (hsub hy)
  have hge : ⟪w, xStar - y⟫_ℝ ≤ 0 :=
    (mem_normalCone_iff.mp (mem_faceNormalCone_iff.mp hface y hy)).2 xStar
      (hsub (intrinsicInterior_subset hxStar))
  have hneg : ⟪w, xStar - y⟫_ℝ = -⟪w, y - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- Displacements within `R.activeFace xStar` from `xStar ∈ R.carrier` belong to
`normalConeOrthogonal R.carrier xStar`. -/
theorem sub_mem_normalConeOrthogonal_of_mem_activeFace (R : PolyhedralRep H) {xStar y : H}
    (hxStar : xStar ∈ R.carrier) (hy : y ∈ R.activeFace xStar) :
    y - xStar ∈ normalConeOrthogonal R.carrier xStar :=
  sub_mem_normalConeOrthogonal_of_mem_intrinsicInterior (R.activeFace_subset_carrier xStar)
    (R.mem_intrinsicInterior_activeFace hxStar) hy

/-- Every active constraint normal at `xStar ∈ R.carrier` belongs to
`normalCone R.carrier xStar`. -/
theorem mem_normalCone_of_mem_activeConstraints (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) {c : H × ℝ} (hc : c ∈ R.activeConstraints xStar) :
    c.1 ∈ normalCone R.carrier xStar := by
  obtain ⟨hcR, hceq⟩ := R.mem_activeConstraints_iff.mp hc
  refine mem_normalCone_iff.mpr ⟨hxStar, fun y hy ↦ ?_⟩
  rw [inner_sub_right, hceq, sub_nonpos]
  exact (R.mem_carrier_iff.mp hy) c hcR

/-- Every vector in `normalConeOrthogonal R.carrier xStar` is orthogonal to every active constraint
normal at `xStar ∈ R.carrier`. -/
theorem inner_eq_zero_of_mem_normalConeOrthogonal (R : PolyhedralRep H) {xStar v : H}
    (hxStar : xStar ∈ R.carrier) (hv : v ∈ normalConeOrthogonal R.carrier xStar)
    {c : H × ℝ} (hc : c ∈ R.activeConstraints xStar) : ⟪c.1, v⟫_ℝ = 0 :=
  mem_normalConeOrthogonal_iff.mp hv c.1 (mem_normalCone_of_mem_activeConstraints R hxStar hc)

/-- A point belongs to `intrinsicInterior ℝ (R.activeFace xStar)` iff it is feasible and
activates the exact same constraints as `xStar`. -/
theorem mem_intrinsicInterior_activeFace_iff (R : PolyhedralRep H) {xStar y : H}
    (hxStar : xStar ∈ R.carrier) :
    y ∈ intrinsicInterior ℝ (R.activeFace xStar) ↔
      y ∈ R.carrier ∧ R.activeConstraints y = R.activeConstraints xStar := by
  refine ⟨fun hy ↦ ⟨R.activeFace_subset_carrier xStar (intrinsicInterior_subset hy),
    R.activeConstraints_eq_of_mem_intrinsicInterior hxStar hy⟩, fun ⟨hy, hact⟩ ↦ ?_⟩
  rw [← R.activeFace_eq_of_activeConstraints_eq hact]
  exact R.mem_intrinsicInterior_activeFace hy

/-- Exact characterization of `R.activeFace xStar`: `y ∈ R.activeFace xStar` iff
`y - xStar ∈ normalConeOrthogonal R.carrier xStar` and all inactive constraints at `xStar` remain
satisfied (`≤`) at `y`. -/
theorem mem_activeFace_iff_sub_mem_normalConeOrthogonal_and_inactive (R : PolyhedralRep H)
    {xStar y : H} (hxStar : xStar ∈ R.carrier) :
    y ∈ R.activeFace xStar ↔
      y - xStar ∈ normalConeOrthogonal R.carrier xStar ∧
        ∀ c ∈ R.constraints, c ∉ R.activeConstraints xStar → ⟪c.1, y⟫_ℝ ≤ c.2 := by
  refine ⟨fun hy ↦ ⟨sub_mem_normalConeOrthogonal_of_mem_activeFace R hxStar hy,
    fun c hc _ ↦ (R.mem_carrier_iff.mp (R.activeFace_subset_carrier xStar hy)) c hc⟩, ?_⟩
  rintro ⟨hv, hinact⟩
  have hact : ∀ c ∈ R.activeConstraints xStar, ⟪c.1, y⟫_ℝ = c.2 := fun c hc ↦ by
    have h0 := inner_eq_zero_of_mem_normalConeOrthogonal R hxStar hv hc
    rwa [inner_sub_right, sub_eq_zero, (R.mem_activeConstraints_iff.mp hc).2] at h0
  refine R.mem_activeFace_iff.mpr ⟨fun c hc ↦ ?_, hact⟩
  by_cases hca : c ∈ R.activeConstraints xStar
  · exact (hact c hca).le
  · exact hinact c hc hca

/-- Exact characterization of `intrinsicInterior ℝ (R.activeFace xStar)`: `y` lies in the
relative interior of `R.activeFace xStar` iff `y - xStar ∈ normalConeOrthogonal R.carrier xStar`
and every constraint inactive at `xStar` is strictly satisfied (`<`) at `y`. -/
theorem mem_intrinsicInterior_activeFace_iff_sub_mem_normalConeOrthogonal (R : PolyhedralRep H)
    {xStar y : H} (hxStar : xStar ∈ R.carrier) :
    y ∈ intrinsicInterior ℝ (R.activeFace xStar) ↔
      y - xStar ∈ normalConeOrthogonal R.carrier xStar ∧
        ∀ c ∈ R.constraints, c ∉ R.activeConstraints xStar → ⟪c.1, y⟫_ℝ < c.2 := by
  constructor
  · intro hy
    have hyF : y ∈ R.activeFace xStar := intrinsicInterior_subset hy
    have hact := R.activeConstraints_eq_of_mem_intrinsicInterior hxStar hy
    exact ⟨sub_mem_normalConeOrthogonal_of_mem_activeFace R hxStar hyF, fun c hc hna ↦
      R.inner_lt_of_mem_constraints_not_active (R.activeFace_subset_carrier xStar hyF) hc
        (hact ▸ hna)⟩
  · rintro ⟨hv, hinact⟩
    have hyF : y ∈ R.activeFace xStar :=
      (mem_activeFace_iff_sub_mem_normalConeOrthogonal_and_inactive R hxStar).mpr
        ⟨hv, fun c hc hna ↦ (hinact c hc hna).le⟩
    refine (mem_intrinsicInterior_activeFace_iff R hxStar).mpr
      ⟨R.activeFace_subset_carrier xStar hyF, Finset.Subset.antisymm (fun c hc ↦ ?_)
        (R.activeConstraints_subset_of_mem_activeFace hyF)⟩
    obtain ⟨hcR, hcy⟩ := R.mem_activeConstraints_iff.mp hc
    by_contra hna; exact (hinact c hcR hna).ne hcy

/-- Around any `xStar ∈ R.carrier`, there is `δ > 0` on which every inactive constraint at `xStar`
remains strictly satisfied. -/
theorem exists_pos_inactive_strict_of_norm_sub_lt (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    ∃ δ > 0, ∀ y : H, ‖y - xStar‖ < δ →
      ∀ c ∈ R.constraints, c ∉ R.activeConstraints xStar → ⟪c.1, y⟫_ℝ < c.2 := by
  classical
  let U : Set H := ⋂ c ∈ R.constraints \ R.activeConstraints xStar, {z : H | ⟪c.1, z⟫_ℝ < c.2}
  have hU_open : IsOpen U := isOpen_biInter_finset fun c _ ↦
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hxU : xStar ∈ U := Set.mem_iInter₂.mpr fun c hc ↦
    R.inner_lt_of_mem_constraints_not_active hxStar
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open xStar hxU
  exact ⟨δ, hδ_pos, fun y hy c hc hna ↦ Set.mem_iInter₂.mp
    (hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) c (Finset.mem_sdiff.mpr ⟨hc, hna⟩)⟩

/-- Around any `xStar ∈ R.carrier`, there is `δ > 0` on which active constraints can only shrink:
`R.activeConstraints y ⊆ R.activeConstraints xStar`. -/
theorem exists_pos_activeConstraints_subset_of_norm_sub_lt (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    ∃ δ > 0, ∀ y : H, ‖y - xStar‖ < δ → R.activeConstraints y ⊆ R.activeConstraints xStar := by
  obtain ⟨δ, hδ, hinact⟩ := exists_pos_inactive_strict_of_norm_sub_lt R hxStar
  refine ⟨δ, hδ, fun y hy c hc ↦ ?_⟩
  obtain ⟨hcR, hcy⟩ := R.mem_activeConstraints_iff.mp hc
  by_contra hna; exact (hinact y hy c hcR hna).ne hcy

/-- Nearby points in `R.activeFace xStar` lie in its intrinsic interior and share the exact active
constraint set of `xStar`. -/
theorem exists_pos_mem_intrinsicInterior_activeFace_of_mem (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    ∃ δ > 0, ∀ y ∈ R.activeFace xStar, ‖y - xStar‖ < δ →
      y ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        R.activeConstraints y = R.activeConstraints xStar := by
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_activeConstraints_subset_of_norm_sub_lt R hxStar
  refine ⟨δ, hδ, fun y hyF hy ↦ ?_⟩
  have hact := Finset.Subset.antisymm (hsub y hy) (R.activeConstraints_subset_of_mem_activeFace hyF)
  exact ⟨(mem_intrinsicInterior_activeFace_iff R hxStar).mpr
    ⟨R.activeFace_subset_carrier xStar hyF, hact⟩, hact⟩

/-- Nearby points of `xStar +ᵥ normalConeOrthogonal R.carrier xStar` belong to
`intrinsicInterior ℝ (R.activeFace xStar)` and activate the exact constraints of `xStar`. -/
theorem exists_pos_mem_intrinsicInterior_activeFace_of_sub_mem (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    ∃ δ > 0, ∀ y : H, y - xStar ∈ normalConeOrthogonal R.carrier xStar → ‖y - xStar‖ < δ →
      y ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        R.activeConstraints y = R.activeConstraints xStar := by
  obtain ⟨δ, hδ, hinact⟩ := exists_pos_inactive_strict_of_norm_sub_lt R hxStar
  refine ⟨δ, hδ, fun y hv hy ↦ ?_⟩
  have hint := (mem_intrinsicInterior_activeFace_iff_sub_mem_normalConeOrthogonal R hxStar).mpr
    ⟨hv, hinact y hy⟩
  exact ⟨hint, R.activeConstraints_eq_of_mem_intrinsicInterior hxStar hint⟩
end FaceGeometry

section FaceGeometryFiniteDim
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- In finite dimensions, `(normalConeOrthogonal Ω x)ᗮ = Submodule.span ℝ (normalCone Ω x)`. -/
theorem normalConeOrthogonal_orthogonal (Ω : Set H) (x : H) :
    (normalConeOrthogonal Ω x)ᗮ = Submodule.span ℝ (normalCone Ω x) := by
  rw [normalConeOrthogonal_def, Submodule.orthogonal_orthogonal]

/-- In finite dimensions, the linear span of `normalCone R.carrier xStar` coincides with the span
of the active constraint normals at `xStar ∈ R.carrier`. -/
theorem span_normalCone_eq_span_activeNormals (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    Submodule.span ℝ (normalCone R.carrier xStar) =
      Submodule.span ℝ (Prod.fst '' (R.activeConstraints xStar : Set (H × ℝ))) := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨μ, _, rfl⟩ := (R.mem_normalCone_iff_exists_nonneg_sum hxStar).mp hv
    exact Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ (μ c)
      (Submodule.subset_span ⟨c, Finset.mem_coe.mpr hc, rfl⟩)
  · rintro _ ⟨c, hc, rfl⟩
    exact Submodule.subset_span
      (mem_normalCone_of_mem_activeConstraints R hxStar (Finset.mem_coe.mp hc))

/-- In finite dimensions, `normalConeOrthogonal R.carrier xStar` is the orthogonal complement of
the span of the active constraint normals at `xStar`. -/
theorem normalConeOrthogonal_eq_active_orth (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    normalConeOrthogonal R.carrier xStar =
      (Submodule.span ℝ (Prod.fst '' (R.activeConstraints xStar : Set (H × ℝ))))ᗮ := by
  rw [normalConeOrthogonal_def, span_normalCone_eq_span_activeNormals R hxStar]

/-- In finite dimensions, `v ∈ normalConeOrthogonal R.carrier xStar` iff `v` is orthogonal to
every active constraint normal at `xStar ∈ R.carrier`. -/
theorem mem_normalConeOrthogonal_iff_forall_active (R : PolyhedralRep H) {xStar v : H}
    (hxStar : xStar ∈ R.carrier) :
    v ∈ normalConeOrthogonal R.carrier xStar ↔
      ∀ c ∈ R.activeConstraints xStar, ⟪c.1, v⟫_ℝ = 0 := by
  refine ⟨fun hv c hc ↦ inner_eq_zero_of_mem_normalConeOrthogonal R hxStar hv hc, fun h ↦ ?_⟩
  rw [mem_normalConeOrthogonal_iff]; intro w hw
  obtain ⟨μ, _, rfl⟩ := (R.mem_normalCone_iff_exists_nonneg_sum hxStar).mp hw
  rw [sum_inner]
  exact Finset.sum_eq_zero fun c hc ↦ by rw [real_inner_smul_left, h c hc, mul_zero]

/-- If the affine orthogonal projection `xStar + V.starProjection (z - xStar)` onto `xStar +ᵥ V`
(`V = normalConeOrthogonal R.carrier xStar`) lies in `R.activeFace xStar`, then it equals
`metricProj (R.activeFace xStar) z`. -/
theorem metricProj_activeFace_eq_add_starProjection_of_mem (R : PolyhedralRep H) {xStar z : H}
    (hxStar : xStar ∈ R.carrier)
    (hp : xStar + (normalConeOrthogonal R.carrier xStar).starProjection (z - xStar) ∈
      R.activeFace xStar) :
    metricProj (R.activeFace xStar) z =
      xStar + (normalConeOrthogonal R.carrier xStar).starProjection (z - xStar) := by
  set V := normalConeOrthogonal R.carrier xStar
  set p := xStar + V.starProjection (z - xStar)
  symm
  refine (eq_metricProj_iff (R.activeFace_nonempty hxStar) (R.isClosed_activeFace xStar)
    (R.convex_activeFace xStar)).mpr ⟨hp, fun y hy ↦ ?_⟩
  have hy_sub : y - p ∈ V := by
    have h2 : p - xStar ∈ V := by
      simpa [p, add_sub_cancel_left] using V.starProjection_apply_mem (z - xStar)
    simpa [sub_sub_sub_cancel_right] using
      V.sub_mem (sub_mem_normalConeOrthogonal_of_mem_activeFace R hxStar hy) h2
  rw [show z - p = (z - xStar) - V.starProjection (z - xStar) by simp [p]; abel,
    Submodule.starProjection_inner_eq_zero (z - xStar) (y - p) hy_sub]

/-- Near `xStar ∈ R.carrier` (measured in `‖V.starProjection (z - xStar)‖`),
`metricProj (R.activeFace xStar) z` equals `xStar + V.starProjection (z - xStar)` and lies in
`intrinsicInterior ℝ (R.activeFace xStar)`. -/
theorem metricProj_activeFace_eq_starProjection_near (R : PolyhedralRep H) {xStar : H}
    (hxStar : xStar ∈ R.carrier) :
    ∃ δ > 0, ∀ z : H,
      ‖(normalConeOrthogonal R.carrier xStar).starProjection (z - xStar)‖ < δ →
      metricProj (R.activeFace xStar) z =
        xStar + (normalConeOrthogonal R.carrier xStar).starProjection (z - xStar) ∧
      xStar + (normalConeOrthogonal R.carrier xStar).starProjection (z - xStar) ∈
        intrinsicInterior ℝ (R.activeFace xStar) := by
  set V := normalConeOrthogonal R.carrier xStar
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_mem_intrinsicInterior_activeFace_of_sub_mem R hxStar
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  set p := xStar + V.starProjection (z - xStar)
  have hp_sub : p - xStar = V.starProjection (z - xStar) := add_sub_cancel_left xStar _
  have hp_int :=
    (hmem p (hp_sub.symm ▸ V.starProjection_apply_mem (z - xStar)) (hp_sub.symm ▸ hz)).1
  exact ⟨metricProj_activeFace_eq_add_starProjection_of_mem R hxStar
    (intrinsicInterior_subset hp_int), hp_int⟩
end FaceGeometryFiniteDim

/-! ### Normal-cone interior separation margin and projected-gradient linearization -/

section NormalConeMargin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- At any non-degenerate critical point `xStar` for `(Ω, gStar)`, there is `ρ > 0` such that the
open ball of radius `ρ` around `-gStar` inside `Submodule.span ℝ (normalCone Ω xStar)` is
contained in `intrinsicInterior ℝ (normalCone Ω xStar)`. -/
theorem exists_pos_ball_span_subset_intrinsicInterior_normalCone {Ω : Set H} {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint Ω gStar xStar) :
    ∃ ρ > 0, ∀ v ∈ Submodule.span ℝ (normalCone Ω xStar), ‖v‖ < ρ →
      -gStar + v ∈ intrinsicInterior ℝ (normalCone Ω xStar) := by
  have hspan_eq : affineSpan ℝ (normalCone Ω xStar) =
      (Submodule.span ℝ (normalCone Ω xStar)).toAffineSubspace :=
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (zero_mem_normalCone hnd.1))
  obtain ⟨y₀, hy₀_int, hy₀_eq⟩ := mem_intrinsicInterior.mp hnd.2
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀_int
  refine ⟨ρ, hρ_pos, fun v hv hnorm ↦ ?_⟩
  have hmem_aff : -gStar + v ∈ affineSpan ℝ (normalCone Ω xStar) := by
    rw [hspan_eq]; exact Submodule.add_mem _ (Submodule.subset_span hnd.neg_mem_normalCone) hv
  refine mem_intrinsicInterior.mpr ⟨⟨-gStar + v, hmem_aff⟩, hball ?_, rfl⟩
  rw [Metric.mem_ball]; change dist (-gStar + v) y₀.val < ρ
  simpa [hy₀_eq, dist_eq_norm, add_sub_cancel_left] using hnorm

/-- At any non-degenerate critical point `xStar` for `(Ω, gStar)`, there is `ρ > 0` such that
`-gStar + v ∈ normalCone Ω xStar` for all `v ∈ Submodule.span ℝ (normalCone Ω xStar)` with
`‖v‖ < ρ`. -/
theorem exists_pos_ball_span_subset_normalCone {Ω : Set H} {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint Ω gStar xStar) :
    ∃ ρ > 0, ∀ v ∈ Submodule.span ℝ (normalCone Ω xStar), ‖v‖ < ρ →
      -gStar + v ∈ normalCone Ω xStar := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_ball_span_subset_intrinsicInterior_normalCone hnd
  exact ⟨ρ, hρ, fun v hv hnorm ↦ intrinsicInterior_subset (h v hv hnorm)⟩
end NormalConeMargin

section ProjectedGradientLinearization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- In finite dimensions, near a non-degenerate critical point `(gStar, xStar)`, the orthogonal
projection of `-g` onto `(normalConeOrthogonal Ω xStar)ᗮ` stays in
`intrinsicInterior ℝ (normalCone Ω xStar)`. -/
theorem exists_pos_starProjection_orthogonal_mem_normalCone {Ω : Set H} {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint Ω gStar xStar) :
    ∃ ρ > 0, ∀ g : H, ‖g - gStar‖ < ρ →
      (normalConeOrthogonal Ω xStar)ᗮ.starProjection (-g) ∈
        intrinsicInterior ℝ (normalCone Ω xStar) := by
  set V := normalConeOrthogonal Ω xStar
  obtain ⟨ρ, hρ, hball⟩ := exists_pos_ball_span_subset_intrinsicInterior_normalCone hnd
  have hproj_gStar : Vᗮ.starProjection (-gStar) = -gStar :=
    Submodule.starProjection_eq_self_iff.mpr
      (by rw [normalConeOrthogonal_orthogonal]; exact Submodule.subset_span hnd.neg_mem_normalCone)
  refine ⟨ρ, hρ, fun g hg ↦ ?_⟩
  rw [show -g = -gStar + (gStar - g) by abel, map_add, hproj_gStar]
  refine hball _ (by
      rw [← normalConeOrthogonal_orthogonal Ω xStar]
      exact Vᗮ.starProjection_apply_mem _)
    ((Submodule.norm_starProjection_apply_le Vᗮ (gStar - g)).trans_lt (by rwa [norm_sub_rev]))

/-- On convex `Ω`, if `V := normalConeOrthogonal Ω x` satisfies
`Vᗮ.starProjection (-g) ∈ normalCone Ω x`, then `projectedGradient Ω g x = -V.starProjection g`. -/
theorem projectedGradient_eq_neg_starProjection_of_mem_normalCone {Ω : Set H}
    (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H)
    (hmem : (normalConeOrthogonal Ω x)ᗮ.starProjection (-g) ∈ normalCone Ω x) :
    projectedGradient Ω g x = -(normalConeOrthogonal Ω x).starProjection g := by
  set V := normalConeOrthogonal Ω x
  have hmoreau := (moreau_decomp_metricProj_iff ⟨0, zero_mem_bouligandTangentCone hx⟩
    (isClosed_bouligandTangentCone Ω x) (convex_bouligandTangentCone hconv hx)
    (fun c hc _ hz ↦ smul_mem_bouligandTangentCone hconv hx hc hz)).mpr
    ⟨normalConeOrthogonal_subset_bouligandTangentCone hconv hx (V.starProjection_apply_mem (-g)),
      by rwa [polarCone_bouligandTangentCone_eq_normalCone hconv hx],
      (V.mem_orthogonal _).mp (Vᗮ.starProjection_apply_mem (-g)) _ (V.starProjection_apply_mem _),
      (Submodule.starProjection_add_starProjection_orthogonal (-g)).symm⟩
  rw [projectedGradient_def, ← hmoreau.1]; exact map_neg V.starProjection g

/-- At any `x ∈ intrinsicInterior ℝ (R.activeFace xStar)`, if
`(normalConeOrthogonal R.carrier xStar)ᗮ.starProjection (-g) ∈ normalCone R.carrier xStar`, then
`projectedGradient R.carrier g x = -(normalConeOrthogonal R.carrier xStar).starProjection g`. -/
theorem projectedGradient_eq_neg_starProjection_of_mem_intrinsicInterior (R : PolyhedralRep H)
    {xStar x : H} (hxStar : xStar ∈ R.carrier)
    (hx : x ∈ intrinsicInterior ℝ (R.activeFace xStar)) (g : H)
    (hmem : (normalConeOrthogonal R.carrier xStar)ᗮ.starProjection (-g) ∈
      normalCone R.carrier xStar) :
    projectedGradient R.carrier g x =
      -(normalConeOrthogonal R.carrier xStar).starProjection g := by
  have hN := R.normalCone_eq_of_mem_intrinsicInterior hxStar hx
  have hV : normalConeOrthogonal R.carrier x = normalConeOrthogonal R.carrier xStar := by
    simp only [normalConeOrthogonal_def, hN]
  rw [← hV]
  exact projectedGradient_eq_neg_starProjection_of_mem_normalCone R.convex_carrier
    (R.activeFace_subset_carrier xStar (intrinsicInterior_subset hx)) g
    (by simpa only [hV, hN] using hmem)

/-- At a non-degenerate critical point `xStar` of `R : PolyhedralRep H`, there is `ρ > 0` such that
for all `x ∈ intrinsicInterior ℝ (R.activeFace xStar)` and `g` with `‖g - gStar‖ < ρ`,
`projectedGradient R.carrier g x = -(normalConeOrthogonal R.carrier xStar).starProjection g`. -/
theorem exists_pos_projectedGradient_eq_neg_starProjection (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar) :
    ∃ ρ > 0, ∀ x ∈ intrinsicInterior ℝ (R.activeFace xStar), ∀ g : H, ‖g - gStar‖ < ρ →
      projectedGradient R.carrier g x =
        -(normalConeOrthogonal R.carrier xStar).starProjection g := by
  obtain ⟨ρ, hρ, hproj⟩ := exists_pos_starProjection_orthogonal_mem_normalCone hnd
  exact ⟨ρ, hρ, fun x hx g hg ↦
    projectedGradient_eq_neg_starProjection_of_mem_intrinsicInterior R hnd.1 hx g
      (intrinsicInterior_subset (hproj g hg))⟩
end ProjectedGradientLinearization

/-! ### Burke–Moré active-face identification -/

section ActiveFaceIdentification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- **Normal-cone separation lemma** (Burke–Moré): at any non-degenerate critical point
`(gStar, xStar)` of `R : PolyhedralRep H`, there exists `ε > 0` such that whenever
`x ∈ R.carrier` satisfies `‖x - xStar‖ < ε` and admits `v ∈ normalCone R.carrier x` with
`‖v - (-gStar)‖ < ε`, `x ∈ intrinsicInterior ℝ (R.activeFace xStar)`. Proved via finite
minimization over realizable proper subsets of `R.activeConstraints xStar`. -/
theorem exists_eps_mem_intrinsicInterior_activeFace_of_normalCone (R : PolyhedralRep H)
    {gStar xStar : H} (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar) :
    ∃ ε > 0, ∀ x ∈ R.carrier, ∀ v ∈ normalCone R.carrier x,
      ‖x - xStar‖ < ε → ‖v - (-gStar)‖ < ε → x ∈ intrinsicInterior ℝ (R.activeFace xStar) := by
  classical
  set Astar := R.activeConstraints xStar
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_pos_activeConstraints_subset_of_norm_sub_lt R hnd.1
  let properReal : Finset (Finset (H × ℝ)) :=
    Astar.powerset.filter fun A ↦ A ≠ Astar ∧ ∃ y ∈ R.carrier, R.activeConstraints y = A
  have hmargin : ∀ A ∈ properReal, ∃ m > 0,
      ∀ x ∈ R.carrier, R.activeConstraints x = A →
        ∀ v ∈ normalCone R.carrier x, m ≤ ‖v - (-gStar)‖ := fun A hA ↦ by
    obtain ⟨hA_pow, hA_ne, y, hyC, hy_act⟩ := Finset.mem_filter.mp hA
    have hA_sub : A ⊆ Astar := Finset.mem_powerset.mp hA_pow
    have hxStar_face : xStar ∈ R.activeFace y := R.mem_activeFace_iff.mpr
      ⟨hnd.1, fun c hc ↦ (R.mem_activeConstraints_iff.mp (hA_sub (hy_act ▸ hc))).2⟩
    have horth_y : ∀ v ∈ normalCone R.carrier y, ⟪v, y - xStar⟫_ℝ = 0 := fun v hv ↦ by
      have h0 := mem_normalConeOrthogonal_iff.mp
        (sub_mem_normalConeOrthogonal_of_mem_activeFace R hyC hxStar_face) v hv
      rw [show y - xStar = -(xStar - y) by abel, inner_neg_right, h0, neg_zero]
    have hinner_pos : 0 < ⟪gStar, y - xStar⟫_ℝ := by
      by_contra hle; push Not at hle
      have hmem_orth := sub_mem_normalConeOrthogonal_of_inner_le_zero hnd hyC hle
      refine hA_ne (Finset.Subset.antisymm hA_sub fun c hc ↦ ?_)
      rw [← hy_act]
      have h0 := inner_eq_zero_of_mem_normalConeOrthogonal R hnd.1 hmem_orth hc
      rw [inner_sub_right, sub_eq_zero, (R.mem_activeConstraints_iff.mp hc).2] at h0
      exact R.mem_activeConstraints_iff.mpr ⟨R.activeConstraints_subset xStar hc, h0⟩
    have hnorm_pos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, inner_zero_right] at hinner_pos; exact lt_irrefl 0 hinner_pos
    refine ⟨⟪gStar, y - xStar⟫_ℝ / ‖y - xStar‖, div_pos hinner_pos hnorm_pos,
      fun x hxC hx_act v hv ↦ ?_⟩
    have hv_y : v ∈ normalCone R.carrier y := by
      rwa [← R.normalCone_eq_of_activeConstraints_eq hxC hyC (hx_act.trans hy_act.symm)]
    rw [div_le_iff₀ hnorm_pos]
    calc ⟪gStar, y - xStar⟫_ℝ = ⟪v + gStar, y - xStar⟫_ℝ := by
            rw [inner_add_left, horth_y v hv_y, zero_add]
      _ = ⟪v - (-gStar), y - xStar⟫_ℝ := by rw [sub_neg_eq_add]
      _ ≤ ‖v - (-gStar)‖ * ‖y - xStar‖ := real_inner_le_norm _ _
  choose m hm_pos hm_bound using hmargin
  let margins : Finset ℝ := properReal.attach.image fun A ↦ m A.val A.property
  have hε_exists : ∃ ε > 0, ε ≤ δ ∧ ∀ A (hA : A ∈ properReal), ε ≤ m A hA := by
    by_cases hne : margins.Nonempty
    · refine ⟨min δ (margins.min' hne), lt_min hδ_pos ?_, min_le_left _ _, fun A hA ↦
        (min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩))⟩
      rw [Finset.lt_min'_iff]
      rintro r hr; obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hr; exact hm_pos B hB
    · exact ⟨δ, hδ_pos, le_rfl, fun A hA ↦
        (hne ⟨m A hA, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩⟩).elim⟩
  obtain ⟨ε, hε_pos, hε_le_δ, hε_le_m⟩ := hε_exists
  refine ⟨ε, hε_pos, fun x hxC v hv hx_lt hv_lt ↦
    (mem_intrinsicInterior_activeFace_iff R hnd.1).mpr ⟨hxC, ?_⟩⟩
  by_contra hne_act
  have hmem_p : R.activeConstraints x ∈ properReal := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hδ_sub x (hx_lt.trans_le hε_le_δ)), hne_act, x, hxC, rfl⟩
  linarith [hm_bound (R.activeConstraints x) hmem_p x hxC rfl v hv,
    hε_le_m (R.activeConstraints x) hmem_p]
end ActiveFaceIdentification

section ActiveFaceIdentificationComplete
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Burke–Moré active-face identification**: at a non-degenerate critical point `(gStar, xStar)`
of `R : PolyhedralRep H`, there exists `ε > 0` such that any `x ∈ R.carrier` and `g : H` with
`‖x - xStar‖ < ε`, `‖g - gStar‖ < ε`, and `‖projectedGradient R.carrier g x‖ < ε` satisfy
`x ∈ intrinsicInterior ℝ (R.activeFace xStar)`. -/
theorem exists_eps_mem_intrinsicInterior_activeFace_of_norm_projectedGradient_lt
    (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar) :
    ∃ ε > 0, ∀ x ∈ R.carrier, ∀ g : H,
      ‖x - xStar‖ < ε → ‖g - gStar‖ < ε → ‖projectedGradient R.carrier g x‖ < ε →
      x ∈ intrinsicInterior ℝ (R.activeFace xStar) := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_eps_mem_intrinsicInterior_activeFace_of_normalCone R hnd
  refine ⟨ε₀ / 2, half_pos hε₀, fun x hxC g hx hg hpg ↦
    hsep x hxC _ (neg_sub_projectedGradient_mem_normalCone R.convex_carrier hxC g)
      (by linarith) ?_⟩
  rw [show (-g - projectedGradient R.carrier g x) - (-gStar) =
    (gStar - g) - projectedGradient R.carrier g x by abel]
  calc ‖(gStar - g) - projectedGradient R.carrier g x‖
      ≤ ‖gStar - g‖ + ‖projectedGradient R.carrier g x‖ := norm_sub_le _ _
    _ = ‖g - gStar‖ + ‖projectedGradient R.carrier g x‖ := by rw [norm_sub_rev]
    _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hg hpg
    _ = ε₀ := add_halves ε₀

/-- Filter/sequence corollary of Burke–Moré active-face identification: if `x → xStar` in
`R.carrier`, `g → gStar`, and `projectedGradient R.carrier (g i) (x i) → 0`, then eventually
`x i ∈ intrinsicInterior ℝ (R.activeFace xStar)`. -/
theorem eventually_mem_intrinsicInterior_activeFace_of_tendsto_projectedGradient
    {ι : Type*} {l : Filter ι} (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {x g : ι → H} (hx_mem : ∀ᶠ i in l, x i ∈ R.carrier)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun i ↦ projectedGradient R.carrier (g i) (x i)) l (𝓝 0)) :
    ∀ᶠ i in l, x i ∈ intrinsicInterior ℝ (R.activeFace xStar) := by
  obtain ⟨ε, hε, hid⟩ :=
    exists_eps_mem_intrinsicInterior_activeFace_of_norm_projectedGradient_lt R hnd
  have hpg_lt : ∀ᶠ i in l, ‖projectedGradient R.carrier (g i) (x i)‖ < ε := by
    simpa [sub_zero] using eventually_norm_sub_lt_of_tendsto hpg hε
  filter_upwards [hx_mem, eventually_norm_sub_lt_of_tendsto hx hε,
    eventually_norm_sub_lt_of_tendsto hg hε, hpg_lt] with i hi_mem hi_x hi_g hi_pg
  exact hid (x i) hi_mem (g i) hi_x hi_g hi_pg

/-- Active-constraint identification along a converging filter with vanishing projected gradient. -/
theorem eventually_activeConstraints_eq_of_tendsto_projectedGradient
    {ι : Type*} {l : Filter ι} (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {x g : ι → H} (hx_mem : ∀ᶠ i in l, x i ∈ R.carrier)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun i ↦ projectedGradient R.carrier (g i) (x i)) l (𝓝 0)) :
    ∀ᶠ i in l, R.activeConstraints (x i) = R.activeConstraints xStar := by
  filter_upwards [eventually_mem_intrinsicInterior_activeFace_of_tendsto_projectedGradient
    R hnd hx_mem hx hg hpg] with i hi
  exact R.activeConstraints_eq_of_mem_intrinsicInterior hnd.1 hi
end ActiveFaceIdentificationComplete

section ActiveFaceLinearizationFilter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- Eventually along any converging filter with vanishing projected gradient, `projectedGradient`
reduces to the negated orthogonal projection onto `normalConeOrthogonal R.carrier xStar`. -/
theorem eventually_projectedGradient_eq_neg_starProjection_of_tendsto
    {ι : Type*} {l : Filter ι} (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {x g : ι → H} (hx_mem : ∀ᶠ i in l, x i ∈ R.carrier)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun i ↦ projectedGradient R.carrier (g i) (x i)) l (𝓝 0)) :
    ∀ᶠ i in l, projectedGradient R.carrier (g i) (x i) =
      -(normalConeOrthogonal R.carrier xStar).starProjection (g i) := by
  obtain ⟨ρ, hρ, hlin⟩ := exists_pos_projectedGradient_eq_neg_starProjection R hnd
  filter_upwards [eventually_mem_intrinsicInterior_activeFace_of_tendsto_projectedGradient
    R hnd hx_mem hx hg hpg, eventually_norm_sub_lt_of_tendsto hg hρ] with i hi_int hi_g
  exact hlin (x i) hi_int (g i) hi_g
end ActiveFaceLinearizationFilter

/-! ### Projected-ray active-face retention and off-face identification -/

section ProjectedRayComplete
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- If `-gStar ∈ normalCone Ω xStar` for closed convex `Ω`, then `xStar` is fixed by the
projected gradient map `metricProj Ω (xStar - t • gStar) = xStar` for every `t ≥ 0`. -/
theorem metricProj_sub_smul_eq_self_of_neg_mem_normalCone {Ω : Set H}
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {gStar xStar : H}
    (hneg : -gStar ∈ normalCone Ω xStar) {t : ℝ} (ht : 0 ≤ t) :
    metricProj Ω (xStar - t • gStar) = xStar := by
  have hx : xStar ∈ Ω := (mem_normalCone_iff.mp hneg).1
  symm
  refine (eq_metricProj_iff ⟨xStar, hx⟩ hclosed hconv).mpr ⟨hx, fun y hy ↦ ?_⟩
  rw [show (xStar - t • gStar) - xStar = t • (-gStar) by rw [sub_sub_cancel_left, smul_neg]]
  exact (mem_normalCone_iff.mp (smul_mem_normalCone ht hneg)).2 y hy

/-- **Off-face projected-ray active-face identification**: at a non-degenerate critical point
`(gStar, xStar)` of `R : PolyhedralRep H`, for step lengths in `[αMin, αMax]` (`0 < αMin ≤ αMax`),
there exists `ε > 0` such that for all `x, g : H` and `t ∈ Set.Icc αMin αMax` with
`‖x - xStar‖ < ε` and `‖g - gStar‖ < ε`, `metricProj R.carrier (x - t • g)` lies in
`intrinsicInterior ℝ (R.activeFace xStar)` and activates `R.activeConstraints xStar`. -/
theorem exists_eps_metricProj_mem_intrinsicInterior_of_mem_Icc (R : PolyhedralRep H)
    {gStar xStar : H} (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {αMin αMax : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) :
    ∃ ε > 0, ∀ x g : H, ∀ t ∈ Set.Icc αMin αMax,
      ‖x - xStar‖ < ε → ‖g - gStar‖ < ε →
      metricProj R.carrier (x - t • g) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        R.activeConstraints (metricProj R.carrier (x - t • g)) =
          R.activeConstraints xStar := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_eps_mem_intrinsicInterior_activeFace_of_normalCone R hnd
  have hαMax : 0 < αMax := hαMin.trans_le hαLe
  let C₁ : ℝ := 1 + αMax; let C₂ : ℝ := αMin⁻¹ * (2 + αMax) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let ε : ℝ := min (ε₀ / C₁) (ε₀ / C₂)
  refine ⟨ε, lt_min (div_pos hε₀ hC₁) (div_pos hε₀ hC₂), fun x g t ht hx hg ↦ ?_⟩
  have ht_pos : 0 < t := hαMin.trans_le ht.1
  set p := metricProj R.carrier (x - t • g)
  have hpC : p ∈ R.carrier := metricProj_mem ⟨xStar, hnd.1⟩ R.isClosed_carrier R.convex_carrier _
  have hfix := metricProj_sub_smul_eq_self_of_neg_mem_normalCone R.isClosed_carrier
    R.convex_carrier hnd.neg_mem_normalCone ht_pos.le
  have hdist_p : ‖p - xStar‖ ≤ ‖x - xStar‖ + αMax * ‖g - gStar‖ := by
    have hlip : ‖p - xStar‖ ≤ ‖(x - xStar) - t • (g - gStar)‖ := by
      have h := (lipschitzWith_one_metricProj R.carrier).norm_sub_le (x - t • g) (xStar - t • gStar)
      rw [show (x - t • g) - (xStar - t • gStar) = (x - xStar) - t • (g - gStar) by
        rw [smul_sub]; abel] at h
      simpa [p, hfix] using h
    calc ‖p - xStar‖ ≤ ‖x - xStar‖ + ‖t • (g - gStar)‖ := hlip.trans (norm_sub_le _ _)
      _ = ‖x - xStar‖ + t * ‖g - gStar‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ ‖x - xStar‖ + αMax * ‖g - gStar‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) _
  have hp_lt : ‖p - xStar‖ < ε₀ := by
    have hmul : C₁ * ε ≤ ε₀ := (le_div_iff₀' hC₁).mp (min_le_left _ _); nlinarith
  set v := t⁻¹ • ((x - t • g) - p)
  have hv_mem : v ∈ normalCone R.carrier p :=
    smul_mem_normalCone (inv_nonneg.mpr ht_pos.le) (mem_normalCone_iff.mpr ⟨hpC, fun y hy ↦
      inner_sub_metricProj_le_zero ⟨xStar, hnd.1⟩ R.isClosed_carrier R.convex_carrier _ hy⟩)
  have hv_eq : v = t⁻¹ • (x - p) - g := by
    simp only [v]; rw [show (x - t • g) - p = (x - p) - t • g by abel, smul_sub,
      inv_smul_smul₀ ht_pos.ne']
  have hxp : ‖x - p‖ ≤ 2 * ‖x - xStar‖ + αMax * ‖g - gStar‖ := by
    have htri : ‖x - p‖ ≤ ‖x - xStar‖ + ‖p - xStar‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - xStar) (p - xStar)
    linarith
  have hv_lt : ‖v - (-gStar)‖ < ε₀ := by
    have hmul : C₂ * ε ≤ ε₀ := (le_div_iff₀' hC₂).mp (min_le_right _ _)
    have hstep1 : ‖v - (-gStar)‖ ≤ t⁻¹ * ‖x - p‖ + ‖g - gStar‖ := by
      rw [show v - (-gStar) = t⁻¹ • (x - p) + (gStar - g) by rw [hv_eq]; abel]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_sub_rev gStar g])
    have hstep2 : t⁻¹ * ‖x - p‖ ≤ αMin⁻¹ * (2 * ‖x - xStar‖ + αMax * ‖g - gStar‖) :=
      (mul_le_mul_of_nonneg_right (inv_anti₀ hαMin ht.1) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hxp (inv_nonneg.mpr hαMin.le))
    have hstep3 := mul_lt_mul_of_pos_left (by nlinarith :
      2 * ‖x - xStar‖ + αMax * ‖g - gStar‖ < (2 + αMax) * ε) (inv_pos.mpr hαMin)
    have hlin : C₂ * ε = αMin⁻¹ * ((2 + αMax) * ε) + ε := by dsimp [C₂]; ring
    linarith
  have hp_int := hsep p hpC v hv_mem hp_lt hv_lt
  exact ⟨hp_int, R.activeConstraints_eq_of_mem_intrinsicInterior hnd.1 hp_int⟩

/-- Filter/sequence corollary of off-face projected-ray identification for `t ∈ Set.Icc αMin αMax`
(`0 < αMin ≤ αMax`). -/
theorem eventually_metricProj_mem_intrinsicInterior_of_Icc {ι : Type*} {l : Filter ι}
    (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {x g : ι → H} (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    {αMin αMax : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) :
    ∀ᶠ i in l, ∀ t ∈ Set.Icc αMin αMax,
      metricProj R.carrier (x i - t • g i) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        R.activeConstraints (metricProj R.carrier (x i - t • g i)) =
          R.activeConstraints xStar := by
  obtain ⟨ε, hε, hid⟩ := exists_eps_metricProj_mem_intrinsicInterior_of_mem_Icc R hnd hαMin hαLe
  filter_upwards [eventually_norm_sub_lt_of_tendsto hx hε,
    eventually_norm_sub_lt_of_tendsto hg hε] with i hi_x hi_g t ht
  exact hid (x i) (g i) t ht hi_x hi_g
end ProjectedRayComplete

section ProjectedRayFiniteDim
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **On-face projected-ray retention**: at a non-degenerate critical point `(gStar, xStar)` of
`R : PolyhedralRep H` in finite dimensions, given `0 ≤ αMax`, there exists `ε > 0` such that for
all `x ∈ R.activeFace xStar`, `g : H`, and `t ∈ Set.Icc 0 αMax` with `‖x - xStar‖ < ε` and
`‖g - gStar‖ < ε`, `metricProj R.carrier (x - t • g)` stays in
`intrinsicInterior ℝ (R.activeFace xStar)`, coincides with `metricProj (R.activeFace xStar)`, and
equals `x - t • (normalConeOrthogonal R.carrier xStar).starProjection g`. -/
theorem exists_eps_metricProj_mem_intrinsicInterior_of_mem_activeFace (R : PolyhedralRep H)
    {gStar xStar : H} (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {αMax : ℝ} (hα : 0 ≤ αMax) :
    ∃ ε > 0, ∀ x ∈ R.activeFace xStar, ∀ g : H, ∀ t ∈ Set.Icc (0 : ℝ) αMax,
      ‖x - xStar‖ < ε → ‖g - gStar‖ < ε →
      metricProj R.carrier (x - t • g) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        metricProj R.carrier (x - t • g) = metricProj (R.activeFace xStar) (x - t • g) ∧
        metricProj R.carrier (x - t • g) =
          x - t • (normalConeOrthogonal R.carrier xStar).starProjection g := by
  set V := normalConeOrthogonal R.carrier xStar
  obtain ⟨ρ, hρ, hproj_N⟩ := exists_pos_starProjection_orthogonal_mem_normalCone hnd
  obtain ⟨δ, hδ, hsub_int⟩ := exists_pos_mem_intrinsicInterior_activeFace_of_sub_mem R hnd.1
  have hdenom : 0 < 1 + αMax := by linarith
  let ε : ℝ := min ρ (δ / (1 + αMax))
  have hVgStar : V.starProjection gStar = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    simpa using Vᗮ.neg_mem (show -gStar ∈ Vᗮ by
      rw [normalConeOrthogonal_orthogonal]; exact Submodule.subset_span hnd.neg_mem_normalCone)
  refine ⟨ε, lt_min hρ (div_pos hδ hdenom), fun x hxF g t ht hx hg ↦ ?_⟩
  set p := x - t • V.starProjection g
  have hp_sub : p - xStar ∈ V := by
    rw [show p - xStar = (x - xStar) - t • V.starProjection g by simp [p]; abel]
    exact V.sub_mem (sub_mem_normalConeOrthogonal_of_mem_activeFace R hnd.1 hxF)
      (V.smul_mem t (V.starProjection_apply_mem g))
  have hVg_le : ‖V.starProjection g‖ ≤ ‖g - gStar‖ := by
    rw [show V.starProjection g = V.starProjection (g - gStar) by rw [map_sub, hVgStar, sub_zero]]
    exact Submodule.norm_starProjection_apply_le V (g - gStar)
  have hp_norm : ‖p - xStar‖ < δ := by
    have hmul : (1 + αMax) * ε ≤ δ := (le_div_iff₀' hdenom).mp (min_le_right _ _)
    rw [show p - xStar = (x - xStar) - t • V.starProjection g by simp [p]; abel]
    calc ‖(x - xStar) - t • V.starProjection g‖
        ≤ ‖x - xStar‖ + ‖t • V.starProjection g‖ := norm_sub_le _ _
      _ = ‖x - xStar‖ + t * ‖V.starProjection g‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ‖x - xStar‖ + αMax * ‖g - gStar‖ := by gcongr; exact ht.2
      _ < (1 + αMax) * ε := by nlinarith
      _ ≤ δ := hmul
  have hp_int := (hsub_int p hp_sub hp_norm).1
  have hpF : p ∈ R.activeFace xStar := intrinsicInterior_subset hp_int
  have hres_eq : (x - t • g) - p = t • Vᗮ.starProjection (-g) := by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := V) (-g)
    rw [map_neg] at hdecomp
    have hv_eq : V.starProjection g - g = Vᗮ.starProjection (-g) := by
      calc V.starProjection g - g = V.starProjection g + (-g) := sub_eq_add_neg _ _
        _ = V.starProjection g + (-V.starProjection g + Vᗮ.starProjection (-g)) := by rw [hdecomp]
        _ = Vᗮ.starProjection (-g) := by abel
    simp only [p]
    rw [show (x - t • g) - (x - t • V.starProjection g) = t • (V.starProjection g - g) by
      rw [smul_sub]; abel, hv_eq]
  have hres_N : (x - t • g) - p ∈ normalCone R.carrier p := by
    rw [hres_eq]; refine smul_mem_normalCone ht.1 ?_
    rw [R.normalCone_eq_of_mem_intrinsicInterior hnd.1 hp_int]
    exact intrinsicInterior_subset (hproj_N g (hg.trans_le (min_le_left _ _)))
  have hproj_car : metricProj R.carrier (x - t • g) = p := Eq.symm <|
    (eq_metricProj_iff ⟨xStar, hnd.1⟩ R.isClosed_carrier R.convex_carrier).mpr
      ⟨R.activeFace_subset_carrier xStar hpF, fun y hy ↦ (mem_normalCone_iff.mp hres_N).2 y hy⟩
  have hproj_face : metricProj (R.activeFace xStar) (x - t • g) = p := Eq.symm <|
    (eq_metricProj_iff (R.activeFace_nonempty hnd.1) (R.isClosed_activeFace xStar)
      (R.convex_activeFace xStar)).mpr
      ⟨hpF, fun y hy ↦ (mem_normalCone_iff.mp hres_N).2 y (R.activeFace_subset_carrier xStar hy)⟩
  exact ⟨hproj_car ▸ hp_int, hproj_car.trans hproj_face.symm, hproj_car⟩

/-- Filter/sequence corollary of on-face projected-ray retention for `t ∈ Set.Icc 0 αMax`. -/
theorem eventually_metricProj_mem_intrinsicInterior_of_mem_activeFace {ι : Type*} {l : Filter ι}
    (R : PolyhedralRep H) {gStar xStar : H}
    (hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar)
    {x g : ι → H} (hx_face : ∀ᶠ i in l, x i ∈ R.activeFace xStar)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    {αMax : ℝ} (hα : 0 ≤ αMax) :
    ∀ᶠ i in l, ∀ t ∈ Set.Icc (0 : ℝ) αMax,
      metricProj R.carrier (x i - t • g i) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
        metricProj R.carrier (x i - t • g i) =
          metricProj (R.activeFace xStar) (x i - t • g i) ∧
        metricProj R.carrier (x i - t • g i) =
          x i - t • (normalConeOrthogonal R.carrier xStar).starProjection (g i) := by
  obtain ⟨ε, hε, hret⟩ :=
    exists_eps_metricProj_mem_intrinsicInterior_of_mem_activeFace R hnd hα
  filter_upwards [hx_face, eventually_norm_sub_lt_of_tendsto hx hε,
    eventually_norm_sub_lt_of_tendsto hg hε] with i hi_face hi_x hi_g t ht
  exact hret (x i) hi_face (g i) t ht hi_x hi_g
end ProjectedRayFiniteDim

end Optimization
end

/-! ### Nontrivial positive and negative witnesses -/

namespace Optimization

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma normalCone_Icc_zero_one_at_zero :
    normalCone (Set.Icc (0 : ℝ) 1) 0 = Set.Iic (0 : ℝ) := by
  ext v
  simp only [mem_normalCone_iff, Set.mem_Icc, le_refl, zero_le_one, and_self, true_and,
    Set.mem_Iic, sub_zero, RCLike.inner_apply, conj_trivial]
  exact ⟨fun h ↦ by simpa using h 1 ⟨zero_le_one, le_rfl⟩,
    fun hv y hy ↦ mul_nonpos_of_nonneg_of_nonpos hy.1 hv⟩

private lemma intrinsicInterior_Iic_zero :
    intrinsicInterior ℝ (Set.Iic (0 : ℝ)) = Set.Iio (0 : ℝ) := by
  have haff : affineSpan ℝ (Set.Iic (0 : ℝ)) = ⊤ := by
    rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (le_refl (0 : ℝ)))]
    ext x; simp only [AffineSubspace.mem_top, iff_true]
    change x ∈ Submodule.span ℝ (Set.Iic (0 : ℝ))
    rw [show x = (-x) • (-1 : ℝ) by ring]
    exact Submodule.smul_mem _ (-x) (Submodule.subset_span (by norm_num : (-1 : ℝ) ≤ 0))
  ext v; rw [interior_Iic.symm, mem_intrinsicInterior]
  refine ⟨fun ⟨⟨_, _⟩, hy, hvy⟩ ↦ ?_, fun hv ↦ mem_intrinsicInterior.mp
    (interior_subset_intrinsicInterior hv)⟩
  subst hvy; rw [mem_interior_iff_mem_nhds, nhds_induced] at hy
  rw [mem_interior_iff_mem_nhds]; obtain ⟨s, hs, hsub⟩ := hy
  exact mem_of_superset hs fun z hz ↦ hsub (show (⟨z, haff.symm ▸ AffineSubspace.mem_top ℝ ℝ z⟩ :
    affineSpan ℝ (Set.Iic (0 : ℝ))) ∈ Subtype.val ⁻¹' s from hz)

private lemma exists_pos_mem_Icc_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < x ∧ ‖x - 0‖ < ε := by
  refine ⟨min (ε / 2) (1 / 2), ⟨(lt_min (half_pos hε) (by norm_num)).le,
    (min_le_right _ _).trans (by norm_num)⟩, lt_min (half_pos hε) (by norm_num), ?_⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

end Optimization

public section

namespace Optimization

section Witnesses

/-- **Positive witness on `unitBox = [0, 1]²`**: at edge midpoint `xStar = (0, 1/2)` with
`gStar = (1, 0)`, non-degeneracy, Burke–Moré projected-gradient identification, subspace
linearization, on-face retention (`αMax = 1`), and off-face identification (`αMin = 1/2`,
`αMax = 2`) all hold on positive neighborhoods, and `x₀ = (1/4, 1/2)` projects via
`metricProj R.carrier (x₀ - (1 : ℝ) • gStar)` onto
`xStar ∈ intrinsicInterior ℝ (R.activeFace xStar)`. -/
theorem unitBox_edge_faceIdentification_witness :
    let R := euclideanBoxPolyhedralRep (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ 1)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    let gStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 2]
    IsNonDegenerateCriticalPoint R.carrier gStar xStar ∧
      (∃ ε > 0, ∀ x ∈ R.carrier, ∀ g : EuclideanSpace ℝ (Fin 2),
        ‖x - xStar‖ < ε → ‖g - gStar‖ < ε → ‖projectedGradient R.carrier g x‖ < ε →
        x ∈ intrinsicInterior ℝ (R.activeFace xStar)) ∧
      (∃ ρ > 0, ∀ x ∈ intrinsicInterior ℝ (R.activeFace xStar),
        ∀ g : EuclideanSpace ℝ (Fin 2), ‖g - gStar‖ < ρ →
        projectedGradient R.carrier g x =
          -(normalConeOrthogonal R.carrier xStar).starProjection g) ∧
      (∃ ε > 0, ∀ x ∈ R.activeFace xStar, ∀ g : EuclideanSpace ℝ (Fin 2),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - xStar‖ < ε → ‖g - gStar‖ < ε →
        metricProj R.carrier (x - t • g) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
          metricProj R.carrier (x - t • g) = metricProj (R.activeFace xStar) (x - t • g) ∧
          metricProj R.carrier (x - t • g) =
            x - t • (normalConeOrthogonal R.carrier xStar).starProjection g) ∧
      (∃ ε > 0, ∀ x g : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc (1 / 2 : ℝ) 2,
        ‖x - xStar‖ < ε → ‖g - gStar‖ < ε →
        metricProj R.carrier (x - t • g) ∈ intrinsicInterior ℝ (R.activeFace xStar) ∧
          R.activeConstraints (metricProj R.carrier (x - t • g)) =
            R.activeConstraints xStar) ∧
      (x₀ ∈ R.carrier ∧ x₀ ∉ R.activeFace xStar ∧
        metricProj R.carrier (x₀ - (1 : ℝ) • gStar) = xStar ∧
        xStar ∈ intrinsicInterior ℝ (R.activeFace xStar)) := by
  intro R xStar gStar x₀
  have hR_car : R.carrier = unitBox := by
    rw [carrier_euclideanBoxPolyhedralRep]; ext x; simp [mem_euclideanBox_iff, mem_unitBox_iff]
  have hnd : IsNonDegenerateCriticalPoint R.carrier gStar xStar := by
    rw [hR_car]; exact unitBox_edge_nonDegenerate_witness.1
  have hx₀C : x₀ ∈ R.carrier := by
    rw [hR_car, mem_unitBox_iff]; intro i; fin_cases i <;> norm_num [x₀]
  have hx₀_not_face : x₀ ∉ R.activeFace xStar := fun h ↦ by
    have hface_eq := unitBox_faces_and_normalCones_witness.2.2.1
    change x₀ ∈ (euclideanBoxPolyhedralRep (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ : Fin 2 ↦ 1)).activeFace xStar at h
    rw [hface_eq] at h; have h0 : x₀ 0 = 0 := h.2; norm_num [x₀] at h0
  have hproj : metricProj R.carrier (x₀ - (1 : ℝ) • gStar) = xStar := Eq.symm <|
    (eq_metricProj_iff ⟨xStar, hnd.1⟩ R.isClosed_carrier R.convex_carrier).mpr
      ⟨hnd.1, fun y hy ↦ by
        rw [hR_car, mem_unitBox_iff] at hy; rw [inner_fin2]
        have hy0 : 0 ≤ y 0 := (hy 0).1
        have h0 : ((x₀ - (1 : ℝ) • gStar) - xStar) 0 = -(3 / 4 : ℝ) := by
          norm_num [x₀, gStar, xStar]
        have h1 : ((x₀ - (1 : ℝ) • gStar) - xStar) 1 = 0 := by norm_num [x₀, gStar, xStar]
        have hy0' : (y - xStar) 0 = y 0 := by norm_num [xStar]
        rw [h0, h1, hy0']; nlinarith⟩
  exact ⟨hnd, exists_eps_mem_intrinsicInterior_activeFace_of_norm_projectedGradient_lt R hnd,
    exists_pos_projectedGradient_eq_neg_starProjection R hnd,
    exists_eps_metricProj_mem_intrinsicInterior_of_mem_activeFace R hnd zero_le_one,
    exists_eps_metricProj_mem_intrinsicInterior_of_mem_Icc R hnd (by norm_num) (by norm_num),
    ⟨hx₀C, hx₀_not_face, hproj, R.mem_intrinsicInterior_activeFace hnd.1⟩⟩

/-- **Negative witness (sharpness of non-degeneracy)**: on `R = intervalPolyhedralRep 0 1` at
`xStar = 0`, `gStar = 0`, `0` is a degenerate critical point and `x n = 1 / (n + 2 : ℝ)` lies in
`[0, 1]`, converges to `0`, and satisfies `projectedGradient R.carrier (x n) (x n) → 0`, yet
`x n ∉ R.activeFace 0` for every `n`, and no uniform `ε > 0` identification neighborhood exists. -/
theorem degenerate_unitInterval_fails_faceIdentification_witness :
    let R := intervalPolyhedralRep (0 : ℝ) 1
    let x : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
    (-(0 : ℝ) ∈ normalCone R.carrier 0) ∧
      ¬ IsNonDegenerateCriticalPoint R.carrier 0 0 ∧
      (∀ n, x n ∈ R.carrier) ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun n ↦ projectedGradient R.carrier (x n) (x n)) atTop (𝓝 0) ∧
      (∀ n, x n ∉ R.activeFace 0) ∧
      ¬ ∃ ε > 0, ∀ y ∈ R.carrier, ∀ g : ℝ,
        ‖y - 0‖ < ε → ‖g - 0‖ < ε → ‖projectedGradient R.carrier g y‖ < ε →
        y ∈ intrinsicInterior ℝ (R.activeFace 0) := by
  intro R x
  have hcar : R.carrier = Set.Icc (0 : ℝ) 1 := carrier_intervalPolyhedralRep 0 1
  have hface0 : R.activeFace 0 = {0} := activeFace_intervalPolyhedralRep_left zero_le_one
  have hx_pos : ∀ n : ℕ, 0 < x n := fun n ↦ by positivity
  have hx_mem : ∀ n : ℕ, x n ∈ R.carrier := fun n ↦ by
    rw [hcar]
    exact ⟨(hx_pos n).le, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)⟩
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hinf : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp hinf).congr fun n ↦ by simp [x, one_div]
  refine ⟨by rw [neg_zero, hcar]; exact zero_mem_normalCone ⟨le_rfl, zero_le_one⟩, ?_, hx_mem,
    hx_tend, ?_, fun n h ↦ (hx_pos n).ne' (by rwa [hface0, Set.mem_singleton_iff] at h), ?_⟩
  · rw [hcar, isNonDegenerateCriticalPoint_iff, neg_zero, normalCone_Icc_zero_one_at_zero,
      intrinsicInterior_Iic_zero]; simp
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_projectedGradient_le_norm R.convex_carrier (hx_mem n) (x n))
      (by simpa [Real.norm_eq_abs, abs_of_pos (hx_pos _)] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hx_tend))
  · rintro ⟨ε, hε, hid⟩
    obtain ⟨y, hy_mem, hy_pos, hy_lt⟩ := exists_pos_mem_Icc_lt hε
    have hyF : y ∈ R.activeFace 0 := intrinsicInterior_subset (hid y (hcar ▸ hy_mem) 0 hy_lt
      (by simpa using hε) (by rw [projectedGradient_zero, norm_zero]; exact hε))
    rw [hface0, Set.mem_singleton_iff] at hyF; exact hy_pos.ne' hyF

/-- **Negative witness (necessity of `0 < αMin` off-face)**: on `R = intervalPolyhedralRep 0 1` at
`xStar = 0` with `gStar = 1`, non-degeneracy holds, yet at `t = 0` every `ε`-neighborhood of `0`
contains feasible points `x ∈ R.carrier` with
`metricProj R.carrier (x - (0 : ℝ) • gStar) = x ∉ R.activeFace 0`. -/
theorem offFace_zero_step_fails_retention_witness :
    let R := intervalPolyhedralRep (0 : ℝ) 1
    IsNonDegenerateCriticalPoint R.carrier (1 : ℝ) 0 ∧
      ∀ ε > 0, ∃ x ∈ R.carrier, ‖x - 0‖ < ε ∧
        metricProj R.carrier (x - (0 : ℝ) • (1 : ℝ)) ∉ R.activeFace 0 := by
  intro R
  have hcar : R.carrier = Set.Icc (0 : ℝ) 1 := carrier_intervalPolyhedralRep 0 1
  have hface0 : R.activeFace 0 = {0} := activeFace_intervalPolyhedralRep_left zero_le_one
  refine ⟨by rw [hcar, isNonDegenerateCriticalPoint_iff, normalCone_Icc_zero_one_at_zero,
      intrinsicInterior_Iic_zero]; exact ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩, fun ε hε ↦ ?_⟩
  obtain ⟨x, hx_mem, hx_pos, hx_lt⟩ := exists_pos_mem_Icc_lt hε
  refine ⟨x, hcar ▸ hx_mem, hx_lt, ?_⟩
  rw [zero_smul, sub_zero, metricProj_eq_self (hcar ▸ hx_mem), hface0, Set.mem_singleton_iff]
  exact hx_pos.ne'
end Witnesses
end Optimization
