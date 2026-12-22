module

public import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
public import PaperLib.Geometry.Convex.PseudoCone.Radial

import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Spherical Image Maps, Radial Maps, and Singular Sets of $C$-Pseudo-Cones

This module develops the spherical image maps, radial map, radial Gauss map, singular-set nullity,
and continuity theory of $C$-pseudo-cones over `Mathlib`, `TauCeti`, and `PaperLib`:

- **Spherical images & radial map**: `innerFrontier` ($\partial_i K$), `revSphericalImage`
  ($\bm{x}_K(\omega)$), `singularBoundary` ($\sigma_K$), `smoothInnerBoundary` ($\partial' K$),
  `sphericalImageMap` ($\nu_K$), `singularDualDirections` ($\omega_K$), `revSphericalImageMap`
  ($x_K$), `pseudoRadialMap` ($r_K$), `singularRadialDirs` ($\eta_K$), `radialGaussMapPC`
  ($\alpha_K$).
- **Singular-set nullity & continuity**: $\mathcal{H}^{n-1}(\sigma_K) = 0$, $\sigma(\omega_K) = 0$,
  $\sigma(\eta_K) = 0$, and continuity of $\nu_K$, $x_K$, $r_K$, and $\alpha_K$.
- **$\mathbb{R}^2$ witnesses**: singular-boundary, smooth-inner-boundary, and
  singular-dual-direction witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Images & maps**: `Convex.isPseudoOuterNormal_coe_iff_isOuterNormal`, `Convex.innerFrontier`,
  `Convex.revSphericalImage`, `Convex.mem_revSphericalImage_iff_exists_isPseudoOuterNormal`,
  `Convex.singularBoundary`, `Convex.smoothInnerBoundary`, `Convex.sphericalImageMap`,
  `Convex.isPseudoOuterNormal_sphericalImageMap`,
  `Convex.eq_sphericalImageMap_of_isPseudoOuterNormal`, `Convex.singularDualDirections`,
  `Convex.revSphericalImageMap`, `Convex.pseudoRadialMap`, `Convex.pseudoRadialMap_injOn`,
  `Convex.continuousOn_pseudoRadialMap`, `Convex.singularRadialDirs`, `Convex.radialGaussMapPC`.
- **Nullity & continuity**: `Convex.euclideanHausdorffMeasure_singularBoundary_eq_zero`,
  `Convex.continuousOn_sphericalImageMap`, `Convex.toSphere_singularDualDirections_eq_zero`,
  `Convex.euclideanHausdorffMeasure_singularDualDirections_eq_zero`,
  `Convex.continuousOn_revSphericalImageMap`, `Convex.toSphere_frontier_cone_inter_sphere_eq_zero`,
  `Convex.toSphere_singularRadialDirs_inter_omegaCone_eq_zero`,
  `Convex.toSphere_singularRadialDirs_eq_zero`, `Convex.continuousOn_radialGaussMapPC`,
  `Convex.euclideanHausdorffMeasure_singularRadialDirs_eq_zero`.
- **Witnesses**: `Convex.mem_singularBoundary_shiftedQuadrantFinTwo_diag`,
  `Convex.not_mem_singularBoundary_shiftedQuadrantFinTwo`, `Convex.truncatedQuadrantFinTwo`,
  `Convex.not_mem_singularDualDirections_shiftedQuadrantFinTwo`,
  `Convex.isCPseudoCone_truncatedQuadrantFinTwo`,
  `Convex.mem_smoothInnerBoundary_truncatedQuadrantFinTwo`,
  `Convex.mem_singularDualDirections_truncatedQuadrantFinTwo`.

## References

* Rolf Schneider, *A weighted Minkowski theorem for pseudo-cones*, arXiv:2310.19562 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma tendsto_of_dist_lt_one_div_succ {α : Type*} [PseudoMetricSpace α] {x₀ : α}
    {s : ℕ → α} (h : ∀ n : ℕ, dist (s n) x₀ < (1 : ℝ) / (n + 1 : ℕ)) :
    Tendsto s atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ (h n).trans_le <|
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans
      hN.le⟩

/-! ### Section 1: Spherical image maps, radial map, and singular sets -/

section SphericalImagesAndRadialMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bridge between `IsPseudoOuterNormal` on a `ConvexBody` carrier and
`ConvexBody.IsOuterNormal`. -/
theorem isPseudoOuterNormal_coe_iff_isOuterNormal {B : ConvexBody E} {y u : E} :
    IsPseudoOuterNormal (B : Set E) y u ↔ B.IsOuterNormal y u := by
  rw [isPseudoOuterNormal_iff, ConvexBody.isOuterNormal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h1 := h z hz; rw [inner_sub_left] at h1
    linarith [real_inner_comm z u, real_inner_comm y u]
  · have h1 := h z hz; rw [inner_sub_left]; linarith [real_inner_comm z u, real_inner_comm y u]

/-- The **inner frontier** $\partial_i K = \partial K \cap \mathrm{int}\, C$. -/
def innerFrontier (C : ProperCone ℝ E) (K : Set E) : Set E := frontier K ∩ interior (C : Set E)

/-- Definitional unfolding of `Convex.innerFrontier`. -/
theorem innerFrontier_def (C : ProperCone ℝ E) (K : Set E) :
    innerFrontier C K = frontier K ∩ interior (C : Set E) := rfl

@[simp, grind =]
theorem mem_innerFrontier {C : ProperCone ℝ E} {K : Set E} {y : E} :
    y ∈ innerFrontier C K ↔ y ∈ frontier K ∧ y ∈ interior (C : Set E) := Iff.rfl

/-- The **reverse spherical image** $\bm{x}_K(\omega) = \{y \in \partial K \mid \exists u \in
\omega,\, \langle y, u \rangle = h_K(u)\}$. -/
def revSphericalImage (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) : Set E :=
  {y ∈ frontier K | ∃ u ∈ ω, ⟪y, u.val⟫ = pseudoSupportFun K u.val}

/-- Definitional unfolding of `Convex.revSphericalImage`. -/
theorem revSphericalImage_def (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) :
    revSphericalImage K ω = {y ∈ frontier K | ∃ u ∈ ω, ⟪y, u.val⟫ = pseudoSupportFun K u.val} := rfl

@[simp, grind =]
theorem mem_revSphericalImage {K : Set E} {ω : Set (Metric.sphere (0 : E) 1)} {y : E} :
    y ∈ revSphericalImage K ω ↔ y ∈ frontier K ∧ ∃ u ∈ ω, ⟪y, u.val⟫ = pseudoSupportFun K u.val :=
  Iff.rfl

private lemma inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton {K : Set E}
    {u : Metric.sphere (0 : E) 1} {y : E} (hy : y ∈ revSphericalImage K {u}) :
    ⟪y, u.val⟫ = pseudoSupportFun K u.val := by
  obtain ⟨w, hw, heq⟩ := hy.2; rw [Set.mem_singleton_iff] at hw; rwa [hw] at heq

/-- On `ω ⊆ closure (omegaDualCone C)`, membership in `revSphericalImage K ω` is equivalent to
having an outer unit normal in `ω`. -/
theorem mem_revSphericalImage_iff_exists_isPseudoOuterNormal [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω : ω ⊆ closure (omegaDualCone C)) {y : E} :
    y ∈ revSphericalImage K ω ↔ ∃ u ∈ ω, IsPseudoOuterNormal K y u.val :=
  ⟨fun ⟨hy, u, hu, heq⟩ ↦
    ⟨u, hu, (isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hK hy (hω hu)).mpr heq⟩,
   fun ⟨u, hu, hnor⟩ ↦ ⟨hnor.mem_frontier, u, hu,
    (isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hK hnor.mem_frontier (hω hu)).mp hnor⟩⟩

/-- The **singular boundary** $\sigma_K$: boundary points of `K` where the outer unit normal is
not unique. -/
def singularBoundary (K : Set E) : Set E :=
  {y ∈ frontier K | ¬ ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val}

/-- Definitional unfolding of `Convex.singularBoundary`. -/
theorem singularBoundary_def (K : Set E) : singularBoundary K =
    {y ∈ frontier K | ¬ ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val} := rfl

@[simp, grind =]
theorem mem_singularBoundary {K : Set E} {y : E} :
    y ∈ singularBoundary K ↔
      y ∈ frontier K ∧ ¬ ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val := Iff.rfl

/-- The **smooth inner boundary** $\partial' K$: nonsingular points of $\partial_i K$ whose
outer unit normal lies in $\Omega_{C^\circ}$. -/
def smoothInnerBoundary [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E) : Set E :=
  {y ∈ innerFrontier C K \ singularBoundary K |
    ∃ u ∈ omegaDualCone C, IsPseudoOuterNormal K y u.val}

/-- Definitional unfolding of `Convex.smoothInnerBoundary`. -/
theorem smoothInnerBoundary_def [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E) :
    smoothInnerBoundary C K = {y ∈ innerFrontier C K \ singularBoundary K |
      ∃ u ∈ omegaDualCone C, IsPseudoOuterNormal K y u.val} := rfl

@[simp, grind =]
theorem mem_smoothInnerBoundary [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    {y : E} : y ∈ smoothInnerBoundary C K ↔ (y ∈ innerFrontier C K ∧ y ∉ singularBoundary K) ∧
      ∃ u ∈ omegaDualCone C, IsPseudoOuterNormal K y u.val := Iff.rfl

/-- The **spherical image map** $\nu_K : E \to S_E$, selecting an outer unit normal of `K` at `y`
when one exists, and an arbitrary unit vector otherwise. -/
noncomputable def sphericalImageMap [Nontrivial E] (K : Set E) (y : E) :
    Metric.sphere (0 : E) 1 := by
  classical exact if h : ∃ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val
    then h.choose else ⟨(exists_norm_eq E zero_le_one).choose,
      mem_sphere_zero_iff_norm.mpr (exists_norm_eq E zero_le_one).choose_spec⟩

/-- Definitional unfolding of `Convex.sphericalImageMap`. -/
theorem sphericalImageMap_def [Nontrivial E] (K : Set E) (y : E) :
    sphericalImageMap K y = by
      classical exact if h : ∃ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val
        then h.choose else ⟨(exists_norm_eq E zero_le_one).choose,
          mem_sphere_zero_iff_norm.mpr (exists_norm_eq E zero_le_one).choose_spec⟩ := rfl

/-- Whenever an outer unit normal of `K` exists at `y`, `sphericalImageMap K y` is one. -/
theorem isPseudoOuterNormal_sphericalImageMap [Nontrivial E] {K : Set E} {y : E}
    (hex : ∃ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.val) :
    IsPseudoOuterNormal K y (sphericalImageMap K y).val := by
  classical
  simp only [sphericalImageMap_def, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- At any nonsingular boundary point `y ∈ frontier K \ singularBoundary K`, any outer unit normal
equals `sphericalImageMap K y`. -/
theorem eq_sphericalImageMap_of_isPseudoOuterNormal [Nontrivial E] {K : Set E} {y : E}
    (hy : y ∈ frontier K \ singularBoundary K) {u : Metric.sphere (0 : E) 1}
    (hu : IsPseudoOuterNormal K y u.val) : u = sphericalImageMap K y :=
  (by by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩ :
    ∃! w : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y w.val).unique hu
    (isPseudoOuterNormal_sphericalImageMap ⟨u, hu⟩)

/-- For a salient cone `C` and $C$-pseudo-cone `K` with nonempty interior, `sphericalImageMap K y`
lies in `closure (omegaDualCone C)` for every `y ∈ frontier K`. -/
theorem sphericalImageMap_mem_closure_omegaDualCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {y : E} (hy : y ∈ frontier K) :
    let : Nontrivial E := let ⟨w, hw⟩ := hK.nonempty; ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
    sphericalImageMap K y ∈ closure (omegaDualCone C) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  obtain ⟨u₀, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed (hK.interior_nonempty hint)
    hy
  exact (isPseudoOuterNormal_sphericalImageMap
    ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩, hu₀⟩).mem_closure_omegaDualCone hsal hK

/-- For `y ∈ smoothInnerBoundary C K`, `sphericalImageMap K y ∈ omegaDualCone C`. -/
theorem sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary [FiniteDimensional ℝ E]
    [Nontrivial E] {C : ProperCone ℝ E} {K : Set E} {y : E} (hy : y ∈ smoothInnerBoundary C K) :
    sphericalImageMap K y ∈ omegaDualCone C := by
  obtain ⟨⟨hyi, hyn⟩, _, _, hnor⟩ := hy
  rwa [← eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hyi.1, hyn⟩ hnor]

/-- The **singular dual directions** $\omega_K \subseteq \Omega_{C^\circ}$ where
$\bm{x}_K(\{u\})$ has more than one element. -/
def singularDualDirections [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E) :
    Set (Metric.sphere (0 : E) 1) :=
  {u ∈ omegaDualCone C | ¬ Set.Subsingleton (revSphericalImage K {u})}

/-- Definitional unfolding of `Convex.singularDualDirections`. -/
theorem singularDualDirections_def [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E) :
    singularDualDirections C K =
      {u ∈ omegaDualCone C | ¬ Set.Subsingleton (revSphericalImage K {u})} := rfl

@[simp, grind =]
theorem mem_singularDualDirections [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    {u : Metric.sphere (0 : E) 1} :
    u ∈ singularDualDirections C K ↔
      u ∈ omegaDualCone C ∧ ¬ Set.Subsingleton (revSphericalImage K {u}) := Iff.rfl

/-- The **reverse spherical image map** $x_K : S_E \to E$, selecting an element of
$\bm{x}_K(\{u\})$ when nonempty and `0` otherwise. -/
noncomputable def revSphericalImageMap (K : Set E) (u : Metric.sphere (0 : E) 1) : E := by
  classical exact if h : (revSphericalImage K {u}).Nonempty then h.choose else 0

/-- Definitional unfolding of `Convex.revSphericalImageMap`. -/
theorem revSphericalImageMap_def (K : Set E) (u : Metric.sphere (0 : E) 1) :
    revSphericalImageMap K u = by
      classical exact if h : (revSphericalImage K {u}).Nonempty then h.choose else 0 := rfl

/-- For a $C$-pseudo-cone `K` and `u ∈ omegaDualCone C`, `revSphericalImageMap K u` belongs to
`revSphericalImage K {u}`. -/
theorem revSphericalImageMap_mem [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    revSphericalImageMap K u ∈ revSphericalImage K {u} := by
  classical
  have hne : (revSphericalImage K {u}).Nonempty := by
    obtain ⟨y, hyK, hy_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK hu
    refine ⟨y, ⟨subset_closure hyK, fun hy_int ↦ ?_⟩, u, rfl, by rw [real_inner_comm]; exact hy_eq⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
    have hpert : y + (r / 2) • u.val ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
      exact half_lt_self hr
    have hle := inner_le_pseudoSupportFun hK.subset (interior_subset hu) hpert
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one] at hle; linarith
  simp only [revSphericalImageMap_def, hne, ↓reduceDIte]; exact hne.choose_spec

/-- At any nonsingular dual direction `u ∈ omegaDualCone C \ singularDualDirections C K`, every
point `y ∈ revSphericalImage K {u}` equals `revSphericalImageMap K u`. -/
theorem eq_revSphericalImageMap_of_mem [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C K)
    {y : E} (hy : y ∈ revSphericalImage K {u}) : y = revSphericalImageMap K u :=
  (by by_contra hnot; exact hu.2 ⟨hu.1, hnot⟩ :
    Set.Subsingleton (revSphericalImage K {u})) hy (revSphericalImageMap_mem hK hu.1)

/-- The **radial map** $r_K(v) = \varrho_K(v) v$ on the unit sphere. -/
noncomputable def pseudoRadialMap (K : Set E) (v : Metric.sphere (0 : E) 1) : E :=
  pseudoRadialFun K v.val • v.val

/-- Definitional unfolding of `Convex.pseudoRadialMap`. -/
theorem pseudoRadialMap_def (K : Set E) (v : Metric.sphere (0 : E) 1) :
    pseudoRadialMap K v = pseudoRadialFun K v.val • v.val := rfl

@[simp, grind =]
theorem norm_pseudoRadialMap (K : Set E) (v : Metric.sphere (0 : E) 1) :
    ‖pseudoRadialMap K v‖ = pseudoRadialFun K v.val := by
  rw [pseudoRadialMap_def, norm_smul, Real.norm_of_nonneg (pseudoRadialFun_nonneg K v.val),
    norm_eq_of_mem_sphere v, mul_one]

/-- For `v ∈ omegaConeSet C K`, `pseudoRadialMap K v` lies on `frontier K`. -/
theorem pseudoRadialMap_mem_frontier {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaConeSet C K) :
    pseudoRadialMap K v ∈ frontier K :=
  (exists_smul_eq_pseudoRadialFun hK hv).2.2

/-- For `v ∈ omegaCone C`, `pseudoRadialMap K v` lies in `innerFrontier C K`. -/
theorem pseudoRadialMap_mem_innerFrontier {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoRadialMap K v ∈ innerFrontier C K :=
  ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv),
    smul_mem_interior_cone (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK hv)).1 hv⟩

/-- The radial map `pseudoRadialMap K` is injective on `omegaConeSet C K`. -/
theorem pseudoRadialMap_injOn {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K) :
    Set.InjOn (pseudoRadialMap K) (omegaConeSet C K) := fun v₁ hv₁ v₂ _ heq ↦
  Subtype.ext <| smul_right_injective E (exists_smul_eq_pseudoRadialFun hK hv₁).1.ne' <| by
    simpa [pseudoRadialMap_def, show pseudoRadialFun K v₁.val = pseudoRadialFun K v₂.val from by
      simpa [norm_pseudoRadialMap] using congrArg norm heq] using heq

/-- In finite dimensions, `pseudoRadialMap K` is continuous on `omegaCone C`. -/
theorem continuousOn_pseudoRadialMap [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) : ContinuousOn (pseudoRadialMap K) (omegaCone C) :=
  (continuousOn_pseudoRadialFun_omegaCone hK).smul continuous_subtypeVal.continuousOn

/-- The **singular radial directions** $\eta_K = r_K^{-1}(\sigma_K)$ on the unit sphere. -/
def singularRadialDirs (K : Set E) : Set (Metric.sphere (0 : E) 1) :=
  {v | pseudoRadialMap K v ∈ singularBoundary K}

/-- Definitional unfolding of `Convex.singularRadialDirs`. -/
theorem singularRadialDirs_def (K : Set E) : singularRadialDirs K =
    {v : Metric.sphere (0 : E) 1 | pseudoRadialMap K v ∈ singularBoundary K} := rfl

@[simp, grind =]
theorem mem_singularRadialDirs {K : Set E} {v : Metric.sphere (0 : E) 1} :
    v ∈ singularRadialDirs K ↔ pseudoRadialMap K v ∈ singularBoundary K := Iff.rfl

/-- The **radial Gauss map** $\alpha_K = \nu_K \circ r_K$ on the unit sphere. -/
noncomputable def radialGaussMapPC (K : Set E) (v : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 :=
  let : Nontrivial E :=
    ⟨⟨v.val, 0, fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1⟩⟩
  sphericalImageMap K (pseudoRadialMap K v)

/-- Definitional unfolding of `Convex.radialGaussMapPC`. -/
theorem radialGaussMapPC_def (K : Set E) (v : Metric.sphere (0 : E) 1) :
    radialGaussMapPC K v =
      let : Nontrivial E :=
        ⟨⟨v.val, 0, fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1⟩⟩
      sphericalImageMap K (pseudoRadialMap K v) := rfl

/-- On `omegaCone C`, `radialGaussMapPC K v` is an outer unit normal of `K` at
`pseudoRadialMap K v`. -/
theorem isPseudoOuterNormal_radialGaussMapPC [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    IsPseudoOuterNormal K (pseudoRadialMap K v) (radialGaussMapPC K v).val := by
  have : Nontrivial E :=
    ⟨⟨v.val, 0, fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1⟩⟩
  obtain ⟨u₀, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
    (hK.interior_nonempty ⟨v.val, hv⟩)
    (pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv))
  exact isPseudoOuterNormal_sphericalImageMap
    ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩, hu₀⟩

/-- On `omegaCone C`, `radialGaussMapPC K v` belongs to `closure (omegaDualCone C)`. -/
theorem radialGaussMapPC_mem_closure_omegaDualCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    radialGaussMapPC K v ∈ closure (omegaDualCone C) :=
  (isPseudoOuterNormal_radialGaussMapPC hK hv).mem_closure_omegaDualCone hsal hK

end SphericalImagesAndRadialMap

/-! ### Section 2: Nullity of singular sets and continuity of spherical image maps -/

private lemma inner_inv_smul_eq_neg_of_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E →L[ℝ] ℝ) {x₀ u : E} (hLx₀ : L x₀ = 1) (hx₀u : ⟪x₀, u⟫ < 0)
    (hcone : ∀ z : E, 0 < L z → ⟪z, u⟫ ≤ 0) (w : E) : ⟪w, (-⟪x₀, u⟫)⁻¹ • u⟫ = -L w := by
  have hker : ∀ z : E, L z = 0 → ⟪z, u⟫ = 0 := fun z hz0 ↦ by
    have hside : ∀ s : E, L s = 0 → ⟪s, u⟫ ≤ 0 := fun s hs0 ↦ by
      have htend : Tendsto (fun ε : ℝ ↦ ⟪s + ε • x₀, u⟫) (𝓝[>] 0) (𝓝 ⟪s, u⟫) :=
        (by simp : ⟪s + (0 : ℝ) • x₀, u⟫ = ⟪s, u⟫) ▸
          (((continuous_const.add (continuous_id.smul continuous_const)).inner
            continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hcone _ ?_)
      rw [map_add, map_smul, smul_eq_mul, hs0, hLx₀, zero_add, mul_one]; exact hε
    have hle0 := hside z hz0; have hge0 := hside (-z) (by rw [map_neg, hz0, neg_zero])
    rw [inner_neg_left] at hge0; linarith
  have hw_in := hker (w - L w • x₀)
    (by rw [map_sub, map_smul, smul_eq_mul, hLx₀, mul_one, sub_self])
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at hw_in
  rw [real_inner_smul_right, hw_in, inv_neg]; field_simp [hx₀u.ne]

private lemma eq_sphere_of_inv_smul_eq_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E →L[ℝ] ℝ) {u₁ u₂ : Metric.sphere (0 : E) 1} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h₁ : ∀ w : E, ⟪w, c₁⁻¹ • u₁.val⟫ = -L w)
    (h₂ : ∀ w : E, ⟪w, c₂⁻¹ • u₂.val⟫ = -L w) : u₁ = u₂ := by
  have h0 : ⟪c₁⁻¹ • u₁.val - c₂⁻¹ • u₂.val, c₁⁻¹ • u₁.val - c₂⁻¹ • u₂.val⟫ = 0 := by
    rw [inner_sub_right, h₁ _, h₂ _, sub_self]
  have hscaled : c₁⁻¹ • u₁.val = c₂⁻¹ • u₂.val := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hnorms : c₁⁻¹ = c₂⁻¹ := by
    simpa only [norm_smul, norm_eq_of_mem_sphere u₁, norm_eq_of_mem_sphere u₂, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hc₁.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hc₂.le)] using congrArg norm hscaled
  rw [hnorms] at hscaled; exact Subtype.ext (smul_right_injective E (inv_ne_zero hc₂.ne') hscaled)

section SingularSetsAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma singularBoundary_image_addLeft (c : E) (S : Set E) :
    let τ : E ≃ᵢ E := ⟨Equiv.addLeft c, fun x y ↦ by simp⟩
    singularBoundary (τ '' S) = τ '' singularBoundary S := by
  intro τ
  have hfr : frontier (τ '' S) = τ '' frontier S := (τ.toHomeomorph.image_frontier S).symm
  have hnor_iff : ∀ y u : E, IsPseudoOuterNormal (τ '' S) (τ y) u ↔
      IsPseudoOuterNormal S y u := fun y u ↦ by
    rw [isPseudoOuterNormal_iff, isPseudoOuterNormal_iff, hfr, τ.injective.mem_set_image]
    have hτ : ∀ x : E, τ x = c + x := fun _ ↦ rfl
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h z hz ↦ by
        have h1 := h (τ z) (mem_image_of_mem τ hz)
        rwa [hτ z, hτ y, add_sub_add_left_eq_sub] at h1,
       fun h _ ⟨z, hz, hzx⟩ ↦ by
        subst hzx; rw [hτ z, hτ y, add_sub_add_left_eq_sub]; exact h z hz⟩
  ext w
  refine ⟨fun ⟨hw_fr, hw_not⟩ ↦ ?_, fun ⟨y, ⟨hy_fr, hy_not⟩, hyw⟩ ↦
    ⟨hyw ▸ hfr ▸ mem_image_of_mem τ hy_fr, fun ⟨u, hu, huniq⟩ ↦ hy_not
      ⟨u, (hnor_iff y u.val).mp (hyw ▸ hu), fun z hz ↦ huniq z (hyw ▸ (hnor_iff y z.val).mpr hz)⟩⟩⟩
  have h1 := hw_fr; rw [hfr] at h1; obtain ⟨y, hy_fr, hyw⟩ := h1
  exact ⟨y, ⟨hy_fr, fun ⟨u, hu, huniq⟩ ↦ hw_not ⟨u, hyw ▸ (hnor_iff y u.val).mpr hu,
    fun z hz ↦ huniq z ((hnor_iff y z.val).mp (hyw ▸ hz))⟩⟩, hyw⟩

private lemma existsUnique_isPseudoOuterNormal_of_differentiableAt_gauge
    (B₀ : ConvexBody E) (h0 : (0 : E) ∈ interior (B₀ : Set E))
    {y : E} (hy : y ∈ frontier (B₀ : Set E))
    (hdy : DifferentiableAt ℝ (gauge (B₀ : Set E)) y) :
    ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal (B₀ : Set E) y u.val := by
  have hnhds : (B₀ : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  let g : E → ℝ := gauge (B₀ : Set E)
  have hgy : g y = 1 := (gauge_eq_one_iff_mem_frontier B₀.convex hnhds).mpr hy
  set L : E →L[ℝ] ℝ := fderiv ℝ g y
  have hconst : HasDerivAt (g ∘ fun t : ℝ ↦ t • y) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      change g (t • y) = t
      rw [show g (t • y) = t * g y from gauge_smul_of_nonneg ht.le y, hgy, mul_one]
  have hLy : L y = 1 := (HasFDerivAt.comp_hasDerivAt 1 (by simpa using hdy.hasFDerivAt)
    (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)).unique hconst
  have hpos : ∀ v : Metric.sphere (0 : E) 1, IsPseudoOuterNormal (B₀ : Set E) y v.val →
      0 < ⟪y, v.val⟫ := fun v hv ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : (r / 2) • v.val ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
        norm_eq_of_mem_sphere v, mul_one]; exact half_lt_self hr
    have hle := hv.inner_sub_le (hball hmem)
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, one_pow, mul_one] at hle; linarith
  have hdir : ∀ v : Metric.sphere (0 : E) 1, IsPseudoOuterNormal (B₀ : Set E) y v.val →
      ∀ w : E, ⟪w, ⟪y, v.val⟫⁻¹ • v.val⟫ = -((-L) w) := fun v hv w ↦ by
    have hcone : ∀ z : E, 0 < L z → ⟪z, -v.val⟫ ≤ 0 := fun z hz ↦ by
      have hmap : HasFDerivAt (fun t : ℝ ↦ y + t • (-z))
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-z)) 0 := ((hasFDerivAt_id 0).smul_const (-z)).const_add y
      have hLz_neg : ((L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (-z))) 1) < 0 := by simp [map_neg, hz]
      obtain ⟨t, ht_pos, ht_slope⟩ := (eventually_mem_nhdsWithin.and
        (((by simpa using hdy.hasFDerivAt : HasFDerivAt g L (y + (0 : ℝ) • (-z))).comp 0
          hmap).hasDerivAt.tendsto_slope_zero_right.eventually
          (gt_mem_nhds hLz_neg))).exists
      have hg_lt : g (y + t • (-z)) < 1 := by
        have := mul_neg_of_pos_of_neg ht_pos ht_slope
        dsimp only [Function.comp_apply] at this
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
        simp only [add_zero, zero_add, zero_smul, hgy] at this; linarith
      have hle := hv.inner_sub_le <|
        interior_subset <| (gauge_lt_one_iff_mem_interior B₀.convex hnhds).mp hg_lt
      rw [add_sub_cancel_left, real_inner_smul_left, inner_neg_left] at hle
      rw [inner_neg_right]; exact nonpos_of_mul_nonpos_right (by linarith) ht_pos
    simpa [neg_neg] using inner_inv_smul_eq_neg_of_fderiv L hLy
      (by rw [inner_neg_right]; exact neg_lt_zero.mpr (hpos v hv)) hcone w
  obtain ⟨v₀_vec, hv₀⟩ := B₀.exists_isOuterNormal ⟨0, h0⟩ hy
  let v₀ : Metric.sphere (0 : E) 1 := ⟨v₀_vec, mem_sphere_zero_iff_norm.mpr hv₀.norm_eq_one⟩
  have hv₀' := isPseudoOuterNormal_coe_iff_isOuterNormal.mpr hv₀
  exact ⟨v₀, hv₀', fun v hv ↦
    eq_sphere_of_inv_smul_eq_neg (-L) (hpos v hv) (hpos v₀ hv₀') (hdir v hv) (hdir v₀ hv₀')⟩

private lemma singularBoundary_convexBody_null [MeasurableSpace E] [BorelSpace E]
    (B : ConvexBody E) (hInt : (interior (B : Set E)).Nonempty) :
    μHE[Module.finrank ℝ E - 1] (singularBoundary (B : Set E)) = 0 := by
  obtain ⟨z₀, hz₀⟩ := hInt
  let τ : E ≃ᵢ E := ⟨Equiv.addLeft (-z₀), fun x y ↦ by simp⟩
  have hB₀_conv : Convex ℝ (τ '' (B : Set E)) :=
    fun _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ a b ha hb hab ↦ ⟨a • x + b • y, B.convex hx hy ha hb hab, by
      rw [← h1, ← h2]; change -z₀ + (a • x + b • y) = a • (-z₀ + x) + b • (-z₀ + y)
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]⟩
  let B₀ : ConvexBody E := ⟨τ '' (B : Set E), hB₀_conv,
    B.isCompact.image τ.continuous, B.nonempty.image τ⟩
  have h0 : (0 : E) ∈ interior (B₀ : Set E) := by
    change (0 : E) ∈ interior (τ.toHomeomorph '' (B : Set E))
    rw [← τ.toHomeomorph.image_interior]; exact ⟨z₀, hz₀, neg_add_cancel z₀⟩
  have hnhds : (B₀ : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ (B₀ : Set E) := absorbent_nhds_zero hnhds
  let g : E → ℝ := gauge (B₀ : Set E)
  have hg_hom : ∀ x ∈ (univ : Set E), ∀ t : ℝ, 0 < t → g (t • x) = t ^ (1 : ℝ) * g x :=
    fun x _ t ht ↦ by simp [g, gauge_smul_of_nonneg ht.le]
  have hg_conv : ConvexOn ℝ univ g :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (gauge_add_le B₀.convex habs _ _).trans <| by
      simp [g, gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]⟩
  have hae := ae_toSphere_differentiableAt_of_convexOn_homogeneous (μ := (volume : Measure E))
    isOpen_univ (fun _ _ _ _ ↦ mem_univ _) hg_conv hg_hom
  let N : Set (Metric.sphere (0 : E) 1) := {u | ¬ DifferentiableAt ℝ g u.val}
  have hN_haus : μHE[Module.finrank ℝ E - 1] (((↑) : Metric.sphere (0 : E) 1 → E) '' N) = 0 := by
    rw [← (MeasurableEmbedding.subtypeVal
        (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).comap_apply,
      ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, ae_iff.mp (by simpa using hae)]
  obtain ⟨Lg, hLg⟩ := B₀.convex.lipschitz_gauge hnhds
  obtain ⟨R, hR, hB₀_sub⟩ := B₀.isCompact.isBounded.subset_closedBall_lt 0 0
  have hg_lb : ∀ x ∈ Metric.sphere (0 : E) 1, R⁻¹ ≤ g x := fun x hx ↦ by
    simpa [g, mem_sphere_zero_iff_norm.mp hx, div_eq_mul_inv] using
      le_gauge_of_subset_closedBall habs hR.le hB₀_sub (x := x)
  let Rnn : NNReal := ⟨R, hR.le⟩
  let F : E → E := fun x ↦ (g x)⁻¹ • x
  have hF_lip : LipschitzOnWith (Rnn ^ 2 * Lg + Rnn) F (Metric.sphere (0 : E) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hxp : 0 < g x := (inv_pos.mpr hR).trans_le (hg_lb x hx)
    have hyp : 0 < g y := (inv_pos.mpr hR).trans_le (hg_lb y hy)
    have h1 : |(g x)⁻¹ - (g y)⁻¹| = |g y - g x| / (g x * g y) := by
      rw [inv_sub_inv hxp.ne' hyp.ne', abs_div, abs_of_pos (mul_pos hxp hyp)]
    have hdist : |g y - g x| ≤ (Lg : ℝ) * ‖x - y‖ := by
      have hxy := hLg.dist_le_mul y x; rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hxy
    have hprod : R⁻¹ ^ 2 ≤ g x * g y := by
      rw [sq]; exact mul_le_mul (hg_lb x hx) (hg_lb y hy) (inv_nonneg.mpr hR.le) hxp.le
    have hinv : (g x * g y)⁻¹ ≤ R ^ 2 := by
      have h' : (g x * g y)⁻¹ ≤ (R⁻¹ ^ 2)⁻¹ := inv_anti₀ (by positivity) hprod
      rwa [inv_pow, inv_inv] at h'
    have h2 : |g y - g x| / (g x * g y) ≤ R ^ 2 * ((Lg : ℝ) * ‖x - y‖) := by
      rw [div_eq_mul_inv, mul_comm (R ^ 2)]
      exact mul_le_mul hdist hinv (inv_nonneg.mpr (mul_pos hxp hyp).le) (by positivity)
    have h3 : (g y)⁻¹ ≤ R := by simpa using inv_anti₀ (inv_pos.mpr hR) (hg_lb y hy)
    rw [dist_eq_norm, show F x - F y = ((g x)⁻¹ - (g y)⁻¹) • x + (g y)⁻¹ • (x - y) by
      dsimp [F]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hx, mul_one, h1, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hyp.le)]
    calc |g y - g x| / (g x * g y) + (g y)⁻¹ * ‖x - y‖
        ≤ R ^ 2 * ((Lg : ℝ) * ‖x - y‖) + R * ‖x - y‖ :=
          add_le_add h2 (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ = ((Rnn ^ 2 * Lg + Rnn : NNReal) : ℝ) * dist x y := by
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, dist_eq_norm,
            show (Rnn : ℝ) = R from rfl]; ring
  have hsub₀ : singularBoundary (B₀ : Set E) ⊆
      F '' (((↑) : Metric.sphere (0 : E) 1 → E) '' N) := by
    intro y hy; have hy_ne : y ≠ 0 := fun h0_eq ↦ hy.1.2 (h0_eq ▸ h0)
    have hgy : g y = 1 := (gauge_eq_one_iff_mem_frontier B₀.convex hnhds).mpr hy.1
    let u : Metric.sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
    refine ⟨u.val, ⟨u, fun hd ↦ hy.2 ?_, rfl⟩, ?_⟩
    · exact existsUnique_isPseudoOuterNormal_of_differentiableAt_gauge B₀ h0 hy.1 <|
        differentiableAt_of_smul_pos_of_homogeneous isOpen_univ hg_hom (mem_univ _)
          (inv_pos.mpr (norm_pos_iff.mpr hy_ne)) hd
    · simp [F, g, u, gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), hgy,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  have hB₀_null : μHE[Module.finrank ℝ E - 1] (singularBoundary (B₀ : Set E)) = 0 := by
    refine measure_mono_null hsub₀ ?_
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff]
    have hN0 := MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hN_haus
    have hle := (hF_lip.mono (s := ((↑) : Metric.sphere (0 : E) 1 → E) '' N)
      (by rintro _ ⟨u, _, rfl⟩; exact u.property)).hausdorffMeasure_image_le
      (Nat.cast_nonneg (Module.finrank ℝ E - 1))
    rw [hN0, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  have hsing_img : singularBoundary (B₀ : Set E) = τ '' singularBoundary (B : Set E) :=
    singularBoundary_image_addLeft (-z₀) (B : Set E)
  rwa [hsing_img, τ.isometry.euclideanHausdorffMeasure_image] at hB₀_null

/-- **Boundary singular-set nullity**: for any salient $C$-pseudo-cone `K` with `interior C`
nonempty, `singularBoundary K` has `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure
zero. -/
theorem euclideanHausdorffMeasure_singularBoundary_eq_zero [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) :
    μHE[Module.finrank ℝ E - 1] (singularBoundary K) = 0 := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  obtain ⟨v, _, _, hv_polar⟩ := exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  obtain ⟨p, hp_int⟩ := hK.interior_nonempty hint
  let m₀ : ℕ := Nat.floor (max 0 ⟪p, v⟫) + 1
  have hm₀ : ∀ m : ℕ, ⟪p, v⟫ < ((m + m₀ : ℕ) : ℝ) := fun m ↦ by
    have hle : ((m₀ : ℕ) : ℝ) ≤ ((m + m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m₀ m
    have hlt : ⟪p, v⟫ < ((m₀ : ℕ) : ℝ) := by
      dsimp [m₀]; push_cast
      linarith [Nat.lt_floor_add_one (max 0 ⟪p, v⟫), le_max_right (0 : ℝ) ⟪p, v⟫]
    linarith
  let Km : ℕ → ConvexBody E := fun m ↦
    ⟨K ∩ coneCap C v ((m + m₀ : ℕ) : ℝ), hK.convex.inter (convex_coneCap C v _),
      (isCompact_coneCap hv_polar _).of_isClosed_subset
        (hK.isClosed.inter (isClosed_coneCap C v _)) Set.inter_subset_right,
      ⟨p, interior_subset hp_int, hK.subset (interior_subset hp_int), (hm₀ m).le⟩⟩
  have hKm_int : ∀ m : ℕ, (interior ((Km m : ConvexBody E) : Set E)).Nonempty := fun m ↦
    ⟨p, interior_maximal (by rintro _ ⟨hx_int, hx_lt⟩; exact ⟨interior_subset hx_int,
        hK.subset (interior_subset hx_int), le_of_lt (by simpa using hx_lt)⟩)
      (isOpen_interior.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const))
      ⟨hp_int, by simpa using hm₀ m⟩⟩
  refine measure_mono_null (fun y hy ↦ ?_)
    (measure_iUnion_null fun m ↦ singularBoundary_convexBody_null (Km m) (hKm_int m))
  obtain ⟨m, hm⟩ := exists_nat_gt (⟪y, v⟫ - (m₀ : ℝ)); refine mem_iUnion.mpr ⟨m, ?_⟩
  set R : ℝ := ((m + m₀ : ℕ) : ℝ); have hyR : ⟪y, v⟫ < R := by push_cast [R]; linarith
  let U : Set E := {x : E | ⟪x, v⟫ < R}
  have hU_open : IsOpen U := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hKU : K ∩ U = ((Km m : ConvexBody E) : Set E) ∩ U := by
    ext x; exact ⟨fun ⟨hxK, hxU⟩ ↦ ⟨⟨hxK, hK.subset hxK, hxU.le⟩, hxU⟩,
      fun ⟨⟨hxK, _⟩, hxU⟩ ↦ ⟨hxK, hxU⟩⟩
  have hfr_y : y ∈ frontier ((Km m : ConvexBody E) : Set E) := by
    have hy_mem : y ∈ K ↔ y ∈ ((Km m : ConvexBody E) : Set E) := by
      simpa [U, hyR] using congrArg (y ∈ ·) hKU
    have hy_int : y ∈ interior K ↔ y ∈ interior ((Km m : ConvexBody E) : Set E) := by
      have h1 : interior K ∩ U = interior (((Km m : ConvexBody E) : Set E) ∩ U) := by
        rw [← hKU, interior_inter, hU_open.interior_eq]
      rw [interior_inter, hU_open.interior_eq] at h1; simpa [U, hyR] using congrArg (y ∈ ·) h1
    have hfrK : y ∈ K \ interior K := hK.isClosed.frontier_eq ▸ hy.1
    rw [(Km m).isClosed.frontier_eq]; exact ⟨hy_mem.mp hfrK.1, fun h ↦ hfrK.2 (hy_int.mpr h)⟩
  have hnor_iff : ∀ u : E, IsPseudoOuterNormal K y u ↔
      IsPseudoOuterNormal ((Km m : ConvexBody E) : Set E) y u := fun u ↦ by
    rw [isPseudoOuterNormal_iff, isPseudoOuterNormal_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hfr_y, h1, fun z hz ↦ h2 z hz.1⟩, fun ⟨_, h1, h2⟩ ↦ ⟨hy.1, h1, ?_⟩⟩
    intro z hz
    have hcont : Continuous fun t : ℝ ↦ (1 - t) • y + t • z :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [U] using hyR)))
    set t := min (1 / 2 : ℝ) (δ / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
    have htK : (1 - t) • y + t • z ∈ K :=
      hK.convex (hK.isClosed.closure_eq ▸ frontier_subset_closure hy.1) hz
        (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) ht_pos.le (sub_add_cancel 1 t)
    have hle := h2 _ ⟨htK, hK.subset htK, (hball ⟨by linarith [min_le_right (1 / 2 : ℝ) (δ / 2)],
      by linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]⟩).le⟩
    have hsub : ((1 - t) • y + t • z) - y = t • (z - y) := by module
    rw [hsub, real_inner_smul_left] at hle; exact nonpos_of_mul_nonpos_right hle ht_pos
  exact ⟨hfr_y, fun ⟨u, hu, huniq⟩ ↦ hy.2 ⟨u, (hnor_iff u.val).mpr hu,
    fun w hw ↦ huniq w ((hnor_iff w.val).mp hw)⟩⟩

/-- **Continuity of the spherical image map**: `sphericalImageMap K` is continuous on
`frontier K \ singularBoundary K` for any closed convex set `K` with nonempty interior. -/
theorem continuousOn_sphericalImageMap [Nontrivial E] {K : Set E} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hint : (interior K).Nonempty) :
    ContinuousOn (sphericalImageMap K) (frontier K \ singularBoundary K) := by
  rw [Metric.continuousOn_iff]; intro y hy ε hε; by_contra hnot; push Not at hnot
  choose z hz_mem hz_dist hz_sep using fun n : ℕ ↦ hnot ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  have hz_tend : Tendsto z atTop (𝓝 y) := tendsto_of_dist_lt_one_div_succ hz_dist
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨u, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (sphericalImageMap K (z n)))
  have hnor_y : IsPseudoOuterNormal K y u.val :=
    ⟨hy.1, norm_eq_of_mem_sphere u, fun w hw ↦ le_of_tendsto
      ((tendsto_const_nhds.sub (hz_tend.comp hφ_mono.tendsto_atTop)).inner
        ((continuous_subtypeVal.continuousAt.tendsto).comp hφ_tend))
      (Eventually.of_forall fun k ↦ by
        obtain ⟨v, hv⟩ := exists_isPseudoOuterNormal hconv hclosed hint (hz_mem (φ k)).1
        exact (isPseudoOuterNormal_sphericalImageMap
          ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.norm_eq_one⟩, hv⟩).inner_sub_le hw)⟩
  rw [eq_sphericalImageMap_of_isPseudoOuterNormal hy hnor_y] at hφ_tend
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε; exact (hz_sep (φ k)).not_gt (hk k le_rfl)

/-- **Dual singular-set nullity (spherical measure)**: for any $C$-pseudo-cone `K`,
`singularDualDirections C K` has `(volume : Measure E).toSphere`-measure zero. -/
theorem toSphere_singularDualDirections_eq_zero [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    (volume : Measure E).toSphere (singularDualDirections C K) = 0 := by
  have hae := ae_toSphere_differentiableAt_of_convexOn_homogeneous (μ := (volume : Measure E))
    isOpen_interior (fun _ hx _ ht ↦ smul_mem_interior_cone ht hx)
    ((convexOn_pseudoSupportFun hK.nonempty hK.subset).subset interior_subset
      (polarCone C).convex.interior)
    (fun x _ t ht ↦ by rw [pseudoSupportFun_smul_right K ht x, Real.rpow_one])
  have hnull : (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 |
      u.val ∈ interior (polarCone C : Set E) ∧ ¬ DifferentiableAt ℝ (pseudoSupportFun K) u.val} =
      0 := by simpa [ae_iff, not_imp] using hae
  refine measure_mono_null ?_ hnull; intro u hu; refine ⟨hu.1, fun hdiff ↦ hu.2 ?_⟩
  intro y₁ hy₁ y₂ hy₂
  have hfderiv : ∀ y ∈ K, ⟪y, u.val⟫ = pseudoSupportFun K u.val →
      ∀ w : E, ⟪w, y⟫ = fderiv ℝ (pseudoSupportFun K) u.val w := fun y hyK hyu w ↦ by
    have hdir : ∀ z : E, ⟪z, y⟫ ≤ fderiv ℝ (pseudoSupportFun K) u.val z := fun z ↦ by
      have hmap : HasFDerivAt (fun t : ℝ ↦ u.val + t • z) ((1 : ℝ →L[ℝ] ℝ).smulRight z) 0 :=
        ((hasFDerivAt_id 0).smul_const z).const_add u.val
      obtain ⟨δ, hδ, hball⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp
        (hmap.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hu.1)))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using ((by simpa using hdiff.hasFDerivAt : HasFDerivAt (pseudoSupportFun K)
          (fderiv ℝ (pseudoSupportFun K) u.val) (u.val + (0 : ℝ) • z)).comp 0
          hmap).hasDerivAt.tendsto_slope_zero_right) ?_
      rw [zero_sub, zero_add] at hball
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hle := inner_le_pseudoSupportFun hK.subset
        (interior_subset (hball ⟨by linarith [ht.1, hδ], ht.2⟩)) hyK
      rw [inner_add_left, real_inner_smul_left, real_inner_comm, hyu] at hle
      change ⟪z, y⟫ ≤ t⁻¹ * (pseudoSupportFun K (u.val + t • z) - pseudoSupportFun K u.val)
      rw [le_inv_mul_iff₀ ht.1]
      dsimp only at hle; linarith
    exact le_antisymm (hdir w)
      (by have h1 := hdir (-w); rw [inner_neg_left, map_neg] at h1; linarith)
  exact sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ) (x := y₁ - y₂)).mp <| by
    rw [inner_sub_right (𝕜 := ℝ),
      hfderiv y₁ (hK.isClosed.closure_eq ▸ frontier_subset_closure hy₁.1)
        (inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton hy₁) (y₁ - y₂),
      hfderiv y₂ (hK.isClosed.closure_eq ▸ frontier_subset_closure hy₂.1)
        (inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton hy₂) (y₁ - y₂), sub_self]

/-- **Dual singular-set nullity (Hausdorff measure)**: for any $C$-pseudo-cone `K`,
`μHE[finrank ℝ E - 1] (coe '' singularDualDirections C K) = 0`. -/
theorem euclideanHausdorffMeasure_singularDualDirections_eq_zero [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    μHE[Module.finrank ℝ E - 1]
      (((↑) : Metric.sphere (0 : E) 1 → E) '' singularDualDirections C K) = 0 := by
  rw [← (MeasurableEmbedding.subtypeVal
      (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).comap_apply,
    ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
  exact toSphere_singularDualDirections_eq_zero hK

/-- **Continuity of the reverse spherical image map**: `revSphericalImageMap K` is continuous on
`omegaDualCone C \ singularDualDirections C K`. -/
theorem continuousOn_revSphericalImageMap {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    ContinuousOn (revSphericalImageMap K) (omegaDualCone C \ singularDualDirections C K) := by
  rw [Metric.continuousOn_iff]; intro u₀ hu₀ ε hε
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_omegaDualCone C) u₀ hu₀.1
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨a, ha, hbound⟩ := exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
    isClosed_closedBall.isCompact ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub)
  obtain ⟨y₀, hy₀⟩ := hK.nonempty; by_contra hnot; push Not at hnot
  choose u hu_mem hu_dist hu_sep using fun n : ℕ ↦
    hnot (min (r / 2) ((1 : ℝ) / (n + 1 : ℕ))) (lt_min (half_pos hr) (by positivity))
  have hu_tend : Tendsto u atTop (𝓝 u₀) :=
    tendsto_of_dist_lt_one_div_succ fun n ↦ (hu_dist n).trans_le (min_le_right _ _)
  have hy_bdd : ∀ n, revSphericalImageMap K (u n) ∈ Metric.closedBall (0 : E) (‖y₀‖ / a) := by
    intro n; have hmem := revSphericalImageMap_mem hK (hu_mem n).1
    have hmem_K : revSphericalImageMap K (u n) ∈ K := by
      have hcl := frontier_subset_closure hmem.1; rwa [hK.isClosed.closure_eq] at hcl
    have h1 := hbound (revSphericalImageMap K (u n)) (hK.subset hmem_K) (u n)
      (Metric.mem_closedBall.mpr ((hu_dist n).le.trans (min_le_left _ _)))
    have h2 := inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton hmem
    have h3 := inner_le_pseudoSupportFun hK.subset (interior_subset (hu_mem n).1) hy₀
    have h4 : -⟪(u n).val, y₀⟫ ≤ ‖y₀‖ := by
      have hcs := abs_real_inner_le_norm (u n).val y₀
      rw [norm_eq_of_mem_sphere (u n), one_mul] at hcs; linarith [(neg_le_abs _).trans hcs]
    rw [Metric.mem_closedBall, dist_zero_right]; exact (le_div_iff₀' ha).mpr (by linarith)
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E) (‖y₀‖ / a)).tendsto_subseq hy_bdd
  have hy_mem : y ∈ revSphericalImage K {u₀} := by
    refine ⟨isClosed_frontier.mem_of_tendsto hφ_tend
        (Eventually.of_forall fun k ↦ (revSphericalImageMap_mem hK (hu_mem (φ k)).1).1),
      u₀, rfl, tendsto_nhds_unique
        (hφ_tend.inner ((continuous_subtypeVal.continuousAt.tendsto).comp
          (hu_tend.comp hφ_mono.tendsto_atTop))) ?_⟩
    exact (((continuousOn_pseudoSupportFun hK.nonempty hK.subset).continuousWithinAt
        (mem_omegaDualCone.mp hu₀.1)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_subtypeVal.continuousAt.tendsto).comp (hu_tend.comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun k ↦ (hu_mem (φ k)).1))).congr fun k ↦
      (inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton
        (revSphericalImageMap_mem hK (hu_mem (φ k)).1)).symm
  rw [eq_revSphericalImageMap_of_mem hK hu₀ hy_mem] at hφ_tend
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε; exact (hu_sep (φ k)).not_gt (hk k le_rfl)

/-- For any proper cone `C`, the intersection of its boundary with the unit sphere has
`volume.toSphere`-measure zero. -/
theorem toSphere_frontier_cone_inter_sphere_eq_zero [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (C : ProperCone ℝ E) :
    (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (C : Set E)} =
      0 := by
  set S : Set (Metric.sphere (0 : E) 1) := {u | u.val ∈ frontier (C : Set E)}
  have hSm : MeasurableSet S := (isClosed_frontier.preimage continuous_subtypeVal).measurableSet
  rw [Measure.toSphere_apply' (volume : Measure E) hSm]
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' S) ⊆
      frontier (C : Set E) := by
    rintro _ ⟨t, ht, _, ⟨u, huS, rfl⟩, rfl⟩
    have huC : u.val ∈ (C : Set E) := by
      have hcl := frontier_subset_closure huS; rwa [C.isClosed.closure_eq] at hcl
    refine ⟨subset_closure (C.smul_mem huC ht.1.le), fun hint ↦ huS.2 ?_⟩
    exact (inv_smul_smul₀ ht.1.ne' u.val) ▸ smul_mem_interior_cone (inv_pos.mpr ht.1) hint
  rw [measure_mono_null hsub (C.convex.addHaar_frontier volume), mul_zero]

/-- **Radial singular-set nullity on `omegaCone C`**: for any $C$-pseudo-cone `K`,
`(volume : Measure E).toSphere (singularRadialDirs K ∩ omegaCone C) = 0`. -/
theorem toSphere_singularRadialDirs_inter_omegaCone_eq_zero [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    (volume : Measure E).toSphere (singularRadialDirs K ∩ omegaCone C) = 0 := by
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹
  have hg_conc : ConcaveOn ℝ (interior (C : Set E)) g :=
    (concaveOn_inv_pseudoRadialFun hK.isPseudoCone).subset
      (interior_cone_subset_radialConeDomain hK) (C : ProperCone ℝ E).convex.interior
  have hg_hom : ∀ x ∈ interior (C : Set E), ∀ t : ℝ, 0 < t → g (t • x) = t ^ (1 : ℝ) * g x := by
    intro x _ t ht; dsimp [g]; rw [pseudoRadialFun_smul_pos ht, mul_inv, inv_inv, Real.rpow_one]
  have hae := ae_toSphere_differentiableAt_of_concaveOn_homogeneous (μ := (volume : Measure E))
    isOpen_interior (fun _ hx _ ht ↦ smul_mem_interior_cone ht hx) hg_conc hg_hom
  have hnull : (volume : Measure E).toSphere {v : Metric.sphere (0 : E) 1 |
      v.val ∈ interior (C : Set E) ∧ ¬ DifferentiableAt ℝ g v.val} = 0 := by
    simpa [ae_iff, not_imp] using hae
  refine measure_mono_null ?_ hnull; intro v hv; refine ⟨hv.2, fun hdiff ↦ hv.1.2 ?_⟩
  set r₀ := pseudoRadialFun K v.val
  obtain ⟨hr₀_pos, _, hr₀_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv.2)
  set x₀ := pseudoRadialMap K v
  have hx₀_int : x₀ ∈ interior (C : Set E) := smul_mem_interior_cone hr₀_pos hv.2
  have hdiff_x₀ : DifferentiableAt ℝ g x₀ :=
    differentiableAt_of_smul_pos_of_homogeneous isOpen_interior hg_hom hx₀_int
      (inv_pos.mpr hr₀_pos) (by dsimp [x₀, pseudoRadialMap]; rwa [inv_smul_smul₀ hr₀_pos.ne'])
  set L : E →L[ℝ] ℝ := fderiv ℝ g x₀
  have gx₀_eq : g x₀ = 1 := by
    dsimp [g, x₀, pseudoRadialMap]
    rw [pseudoRadialFun_smul_pos hr₀_pos, mul_inv, inv_inv, mul_inv_cancel₀ hr₀_pos.ne']
  have hline : HasDerivAt (fun t : ℝ ↦ t • x₀) x₀ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x₀
  have hconst : HasDerivAt (g ∘ fun t : ℝ ↦ t • x₀) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      dsimp; rw [hg_hom x₀ hx₀_int t ht, Real.rpow_one, gx₀_eq, mul_one]
  have hLx₀ : L x₀ = 1 :=
    ((by simpa using hdiff_x₀.hasFDerivAt :
      HasFDerivAt g L ((fun t : ℝ ↦ t • x₀) 1)).comp_hasDerivAt 1 hline).unique hconst
  have hx₀_neg : ∀ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K x₀ u.val → ⟪x₀, u.val⟫ < 0 :=
    fun u hu ↦ (interior_polarCone_iff (polarCone C) x₀).mp
      (by rw [polarCone_polarCone]; exact hx₀_int) u.val (hu.mem_polarCone hK)
      (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)
  have huniq_dir : ∀ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K x₀ u.val →
      ∀ w : E, ⟪w, (-⟪x₀, u.val⟫)⁻¹ • u.val⟫ = -L w := fun u hu w ↦ by
    refine inner_inv_smul_eq_neg_of_fderiv L hLx₀ (hx₀_neg u hu) (fun z hz_pos ↦ ?_) w
    have hmap : HasFDerivAt (fun t : ℝ ↦ x₀ + t • z) ((1 : ℝ →L[ℝ] ℝ).smulRight z) 0 :=
      ((hasFDerivAt_id 0).smul_const z).const_add x₀
    obtain ⟨t, ht_pos, ht_slope, htU⟩ := (eventually_mem_nhdsWithin.and
      ((((by simpa using hdiff_x₀.hasFDerivAt : HasFDerivAt g L (x₀ + (0 : ℝ) • z)).comp 0
        hmap).hasDerivAt.tendsto_slope_zero_right.eventually
          (lt_mem_nhds (by simpa using hz_pos))).and
        (nhdsWithin_le_nhds (hmap.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hx₀_int)))))).exists
    have hg_gt : 1 < g (x₀ + t • z) := by
      have := mul_pos ht_pos ht_slope
      dsimp only [Function.comp_apply] at this
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
      simp only [add_zero, zero_add, zero_smul, gx₀_eq] at this; linarith
    have hrad_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK htU)).1
    have hmemK : x₀ + t • z ∈ K := by
      simpa using (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
        (interior_cone_subset_radialConeDomain hK htU) zero_lt_one).mpr
          ((inv_lt_inv₀ zero_lt_one hrad_pos).mp (by simpa [g] using hg_gt)).le
    have hle := hu.inner_sub_le hmemK; rw [add_sub_cancel_left, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle ht_pos
  obtain ⟨u₀_vec, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
    (hK.interior_nonempty ⟨v.val, hv.2⟩) hr₀_fr
  let u₀ : Metric.sphere (0 : E) 1 := ⟨u₀_vec, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩
  exact ⟨u₀, hu₀, fun u hu ↦ eq_sphere_of_inv_smul_eq_neg L
    (neg_pos.mpr (hx₀_neg u hu)) (neg_pos.mpr (hx₀_neg u₀ hu₀)) (huniq_dir u hu) (huniq_dir u₀ hu₀)⟩

/-- **Radial singular-set nullity (spherical measure)**: for any $C$-pseudo-cone `K`,
`(volume : Measure E).toSphere (singularRadialDirs K) = 0`. -/
theorem toSphere_singularRadialDirs_eq_zero [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) : (volume : Measure E).toSphere (singularRadialDirs K) = 0 := by
  have hsub : singularRadialDirs K ⊆ (singularRadialDirs K ∩ omegaCone C) ∪
      {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (C : Set E)} := fun v hv ↦ by
    by_cases hv_om : v ∈ omegaCone C
    · exact Or.inl ⟨hv, hv_om⟩
    · refine Or.inr ⟨subset_closure ?_, hv_om⟩; by_contra hv_notC
      have hemp : {r : ℝ | 0 < r ∧ r • v.val ∈ K} = ∅ := by
        ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hr, hrK⟩
        exact hv_notC ((inv_smul_smul₀ hr.ne' v.val) ▸
          C.smul_mem (hK.subset hrK) (inv_pos.mpr hr).le)
      have hzero : pseudoRadialMap K v = 0 := by
        rw [pseudoRadialMap_def, pseudoRadialFun_def, hemp, Real.sInf_empty, zero_smul]
      exact hK.zero_notMem (hK.isClosed.closure_eq ▸ frontier_subset_closure (hzero ▸ hv.1))
  exact measure_mono_null hsub (measure_union_null
    (toSphere_singularRadialDirs_inter_omegaCone_eq_zero hK)
    (toSphere_frontier_cone_inter_sphere_eq_zero C))

/-- **Radial singular-set nullity (Hausdorff measure)**: for any $C$-pseudo-cone `K`,
`μHE[finrank ℝ E - 1] (coe '' singularRadialDirs K) = 0`. -/
theorem euclideanHausdorffMeasure_singularRadialDirs_eq_zero [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    μHE[Module.finrank ℝ E - 1]
      (((↑) : Metric.sphere (0 : E) 1 → E) '' singularRadialDirs K) = 0 := by
  rw [← (MeasurableEmbedding.subtypeVal
      (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).comap_apply,
    ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
  exact toSphere_singularRadialDirs_eq_zero hK

/-- **Continuity of the radial Gauss map**: `radialGaussMapPC K` is continuous on
`omegaCone C \ singularRadialDirs K`. -/
theorem continuousOn_radialGaussMapPC {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty) :
    ContinuousOn (radialGaussMapPC K) (omegaCone C \ singularRadialDirs K) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  exact (continuousOn_sphericalImageMap hK.convex hK.isClosed (hK.interior_nonempty hint)).comp
    ((continuousOn_pseudoRadialMap hK).mono Set.sdiff_subset) fun v hv ↦
      ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv.1), hv.2⟩

end SingularSetsAndContinuity

/-! ### Section 3: Non-vacuity and singular witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private noncomputable def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vecFinTwo_zero (a b : ℝ) : vecFinTwo a b 0 = a := rfl

@[simp] private lemma vecFinTwo_one (a b : ℝ) : vecFinTwo a b 1 = b := rfl

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma sq_add_sq_eq_one_of_sphere (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    w.val 0 ^ 2 + w.val 1 ^ 2 = 1 := by
  have hn := norm_eq_of_mem_sphere w
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hn
  have h2 := congrArg (· ^ 2) hn
  rw [Real.sq_sqrt (by positivity), one_pow] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

private lemma inner_sub_vecFinTwo (z : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪z - vecFinTwo a b, u⟫ = (z 0 - a) * u 0 + (z 1 - b) * u 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, star_trivial, show (vecFinTwo a b).ofLp 0 = a from rfl,
    show (vecFinTwo a b).ofLp 1 = b from rfl]
  ring

private lemma inner_vecFinTwo (z : EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    ⟪z, vecFinTwo c d⟫ = z 0 * c + z 1 * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, show (vecFinTwo c d).ofLp 0 = c from rfl,
    show (vecFinTwo c d).ofLp 1 = d from rfl]
  ring

private lemma notMem_interior_of_sub_notMem {S : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ}
    (h : ∀ r : ℝ, 0 < r → vecFinTwo a b - vecFinTwo (r / 2) 0 ∉ S) :
    vecFinTwo a b ∉ interior S := fun hp_int ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp_int)
  exact h r hr <| interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo]
    norm_num; rw [Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr

private lemma notMem_interior_shiftedQuadrantFinTwo_of_eq_one {b : ℝ} :
    vecFinTwo 1 b ∉ interior shiftedQuadrantFinTwo :=
  notMem_interior_of_sub_notMem fun r _ hmem ↦ by
    have h0 : 1 ≤ (vecFinTwo 1 b - vecFinTwo (r / 2) 0) 0 := hmem.1
    change 1 ≤ 1 - r / 2 at h0; linarith

private noncomputable def diagNegUnit : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2), by
    rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, neg_div, neg_sq, div_pow, one_pow,
      Real.sq_sqrt zero_le_two]; norm_num⟩

private lemma diagNegUnit_mem_omegaDualCone : diagNegUnit ∈ omegaDualCone nonnegQuadrantFinTwo := by
  rw [mem_omegaDualCone, interior_polarCone_iff]; intro y hy hy0; rw [real_inner_comm]
  change ⟪y, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ < 0
  rw [inner_vecFinTwo, neg_div, mul_neg, mul_neg]
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hy_pos : 0 < y 0 ∨ 0 < y 1 := by
    by_contra hnot; push Not at hnot
    exact hy0 (by ext i; fin_cases i <;> simp <;> linarith [hnot.1, hnot.2, hy.1, hy.2])
  rcases hy_pos with h0 | h1
  · linarith [mul_pos h0 (div_pos zero_lt_one hsq), mul_nonneg hy.2 (div_pos zero_lt_one hsq).le]
  · linarith [mul_nonneg hy.1 (div_pos zero_lt_one hsq).le, mul_pos h1 (div_pos zero_lt_one hsq)]

/-- Positive singular-boundary witness: `(1, 1) ∈ singularBoundary shiftedQuadrantFinTwo`. -/
theorem mem_singularBoundary_shiftedQuadrantFinTwo_diag :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] ∈ singularBoundary shiftedQuadrantFinTwo := by
  have hp_fr : vecFinTwo 1 1 ∈ frontier shiftedQuadrantFinTwo :=
    ⟨subset_closure ⟨le_rfl, le_rfl⟩, notMem_interior_shiftedQuadrantFinTwo_of_eq_one⟩
  refine ⟨hp_fr, fun ⟨_, _, huniq⟩ ↦ ?_⟩
  let e₀ := vecFinTwo (-1) 0; let e₁ := vecFinTwo 0 (-1)
  have he₀ : ‖e₀‖ = 1 := by rw [norm_vecFinTwo]; norm_num
  have he₁ : ‖e₁‖ = 1 := by rw [norm_vecFinTwo]; norm_num
  have h0 := congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ w.val 0)
    ((huniq ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩ ⟨hp_fr, he₀, fun z hz ↦ by
        rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] = vecFinTwo 1 1 from rfl,
          inner_sub_vecFinTwo]; simp [e₀]; linarith [hz.1]⟩).trans
      (huniq ⟨e₁, mem_sphere_zero_iff_norm.mpr he₁⟩ ⟨hp_fr, he₁, fun z hz ↦ by
        rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] = vecFinTwo 1 1 from rfl,
          inner_sub_vecFinTwo]; simp [e₁]; linarith [hz.2]⟩).symm)
  change (-1 : ℝ) = 0 at h0; norm_num at h0

/-- Negative singular-boundary witness: `(1, 2) ∉ singularBoundary shiftedQuadrantFinTwo`. -/
theorem not_mem_singularBoundary_shiftedQuadrantFinTwo :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2] ∉ singularBoundary shiftedQuadrantFinTwo := by
  have hp_fr : vecFinTwo 1 2 ∈ frontier shiftedQuadrantFinTwo :=
    ⟨subset_closure ⟨le_rfl, show (1 : ℝ) ≤ 2 by norm_num⟩,
      notMem_interior_shiftedQuadrantFinTwo_of_eq_one⟩
  intro ⟨_, hnot⟩; apply hnot
  let e₀ := vecFinTwo (-1) 0; have he₀ : ‖e₀‖ = 1 := by rw [norm_vecFinTwo]; norm_num
  refine ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩, ⟨hp_fr, he₀, fun z hz ↦ by
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2] = vecFinTwo 1 2 from rfl,
      inner_sub_vecFinTwo]; simp [e₀]; linarith [hz.1]⟩, fun u hu ↦ Subtype.ext ?_⟩
  have h1 := hu.inner_sub_le (show vecFinTwo 1 1 ∈ shiftedQuadrantFinTwo from ⟨le_rfl, le_rfl⟩)
  have h2 := hu.inner_sub_le (show vecFinTwo 1 3 ∈ shiftedQuadrantFinTwo from
    ⟨le_rfl, show (1 : ℝ) ≤ 3 by norm_num⟩)
  have h3 := hu.inner_sub_le (show vecFinTwo 2 2 ∈ shiftedQuadrantFinTwo from
    ⟨show (1 : ℝ) ≤ 2 by norm_num, show (1 : ℝ) ≤ 2 by norm_num⟩)
  rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2] = vecFinTwo 1 2 from rfl] at h1 h2 h3
  simp only [inner_sub_vecFinTwo, vecFinTwo_zero, vecFinTwo_one] at h1 h2 h3
  have hu1 : u.val 1 = 0 := by linarith
  have hu0 : u.val 0 = -1 := by
    nlinarith [show u.val 0 ^ 2 = 1 by simpa [hu1] using sq_add_sq_eq_one_of_sphere u]
  ext i; fin_cases i <;> simp [hu0, hu1, e₀, vecFinTwo]

/-- Negative singular-dual-direction witness: `(-1/√2, -1/√2) ∉ singularDualDirections
nonnegQuadrantFinTwo shiftedQuadrantFinTwo`. -/
theorem not_mem_singularDualDirections_shiftedQuadrantFinTwo :
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1 / Real.sqrt 2, -1 / Real.sqrt 2], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, neg_div, Real.sq_sqrt zero_le_two]; norm_num⟩
    u ∉ singularDualDirections nonnegQuadrantFinTwo shiftedQuadrantFinTwo := by
  intro u hu; apply hu.2; intro y₁ hy₁ y₂ hy₂
  have hmem : ∀ y ∈ revSphericalImage shiftedQuadrantFinTwo {u}, y = vecFinTwo 1 1 := fun y hy ↦ by
    have hyK : y ∈ shiftedQuadrantFinTwo :=
      isCPseudoCone_shiftedQuadrantFinTwo.isClosed.closure_eq ▸ frontier_subset_closure hy.1
    have hle := inner_le_pseudoSupportFun isCPseudoCone_shiftedQuadrantFinTwo.subset
      (interior_subset hu.1) (show vecFinTwo 1 1 ∈ shiftedQuadrantFinTwo from ⟨le_rfl, le_rfl⟩)
    rw [← inner_eq_pseudoSupportFun_of_mem_revSphericalImage_singleton hy, real_inner_comm] at hle
    change ⟪vecFinTwo 1 1, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ ≤
      ⟪y, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ at hle
    rw [inner_vecFinTwo, inner_vecFinTwo, neg_div, mul_neg, mul_neg] at hle
    have hmul : (y 0 - 1 + (y 1 - 1)) * (1 / Real.sqrt 2) ≤ 0 := by
      simp only [vecFinTwo_zero, vecFinTwo_one] at hle; linarith
    have hsum := nonpos_of_mul_nonpos_left hmul
      (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))
    ext i; fin_cases i <;> simp [vecFinTwo] <;> linarith [hyK.1, hyK.2]
  rw [hmem y₁ hy₁, hmem y₂ hy₂]

/-- The truncated quadrant $\{x \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_1 \ge 0,\;
x_0 + x_1 \ge 1\}$. -/
def truncatedQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}

/-- Definitional unfolding of `Convex.truncatedQuadrantFinTwo`. -/
theorem truncatedQuadrantFinTwo_def : truncatedQuadrantFinTwo =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1} := rfl

@[simp, grind =]
theorem mem_truncatedQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ truncatedQuadrantFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1 := Iff.rfl

private lemma notMem_interior_truncatedQuadrantFinTwo {a b : ℝ} (hab : a + b = 1) :
    vecFinTwo a b ∉ interior truncatedQuadrantFinTwo :=
  notMem_interior_of_sub_notMem fun r _ hmem ↦ by
    have h0 : 1 ≤ (vecFinTwo a b - vecFinTwo (r / 2) 0) 0 +
        (vecFinTwo a b - vecFinTwo (r / 2) 0) 1 := hmem.2.2
    change 1 ≤ (a - r / 2) + (b - 0) at h0; linarith

private lemma inner_diagNegUnit_le_truncatedQuadrantFinTwo {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ truncatedQuadrantFinTwo) : ⟪z, diagNegUnit.val⟫ ≤ -1 / Real.sqrt 2 := by
  change ⟪z, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ ≤ _
  rw [inner_vecFinTwo, neg_div, mul_neg, mul_neg]
  linarith [mul_le_mul_of_nonneg_right hz.2.2
    (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)).le]

/-- `truncatedQuadrantFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isCPseudoCone_truncatedQuadrantFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo truncatedQuadrantFinTwo := by
  let p := vecFinTwo 1 0
  have hp : p ∈ truncatedQuadrantFinTwo := by simp [p, truncatedQuadrantFinTwo]
  have hcl : IsClosed truncatedQuadrantFinTwo :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter <|
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
          (EuclideanSpace.proj (1 : Fin 2)).continuous))
  refine ⟨⟨⟨p, hp⟩, hcl,
    fun x hx y hy a b ha hb hab ↦ ⟨by dsimp; nlinarith [hx.1, hy.1],
      by dsimp; nlinarith [hx.2.1, hy.2.1], by dsimp; nlinarith [hx.2.2, hy.2.2]⟩,
    fun h0 ↦ by linarith [show (1 : ℝ) ≤ 0 + 0 from h0.2.2],
    fun y hy r hr ↦ ⟨by dsimp; nlinarith [hy.1],
      by dsimp; nlinarith [hy.2.1], by dsimp; nlinarith [hy.2.2]⟩⟩, ?_⟩
  ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegQuadrantFinTwo]
  refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦ ⟨by dsimp; nlinarith [hx.1, hv.1],
    by dsimp; nlinarith [hx.2.1, hv.2], by dsimp; nlinarith [hx.2.2, hv.1, hv.2]⟩⟩
  · by_contra hneg; push Not at hneg
    have h0 := (hv p hp (-2 / v 0) (div_pos_of_neg_of_neg (by norm_num) hneg).le).1
    change 0 ≤ 1 + (-2 / v 0) * v 0 at h0; rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
  · by_contra hneg; push Not at hneg
    have h1 := (hv p hp 1 zero_le_one).2.1; change 0 ≤ 0 + 1 * v 1 at h1; linarith

/-- Positive smooth-inner-boundary witness: `(1/2, 1/2) ∈ smoothInnerBoundary
nonnegQuadrantFinTwo truncatedQuadrantFinTwo`. -/
theorem mem_smoothInnerBoundary_truncatedQuadrantFinTwo :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2] ∈
      smoothInnerBoundary nonnegQuadrantFinTwo truncatedQuadrantFinTwo := by
  set p := vecFinTwo (1 / 2) (1 / 2)
  have hp_fr : p ∈ frontier truncatedQuadrantFinTwo :=
    ⟨subset_closure (by simp [p, truncatedQuadrantFinTwo]; norm_num),
      notMem_interior_truncatedQuadrantFinTwo (by norm_num)⟩
  have hp_intC : p ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_interior.mpr ⟨Metric.ball p (1 / 4), fun x hx ↦ by
      have hc : ∀ i : Fin 2, |x i - p i| < 1 / 4 := fun i ↦ lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      exact ⟨by linarith [(abs_lt.mp (hc 0)).1, show p 0 = 1 / 2 from rfl],
        by linarith [(abs_lt.mp (hc 1)).1, show p 1 = 1 / 2 from rfl]⟩,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hu_nor : IsPseudoOuterNormal truncatedQuadrantFinTwo p diagNegUnit.val := by
    refine ⟨hp_fr, norm_eq_of_mem_sphere diagNegUnit, fun z hz ↦ ?_⟩
    have hz_in := inner_diagNegUnit_le_truncatedQuadrantFinTwo hz
    have hp_in : ⟪p, diagNegUnit.val⟫ = -1 / Real.sqrt 2 := by
      change ⟪vecFinTwo (1 / 2) (1 / 2), vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ = _
      rw [inner_vecFinTwo]; simp; ring
    rw [inner_sub_left]; linarith
  refine ⟨⟨⟨hp_fr, hp_intC⟩, fun hsing ↦ hsing.2 ⟨diagNegUnit, hu_nor, fun w hw ↦ Subtype.ext ?_⟩⟩,
    diagNegUnit, diagNegUnit_mem_omegaDualCone, hu_nor⟩
  have h1 := hw.inner_sub_le (show vecFinTwo (3 / 4) (1 / 4) ∈ truncatedQuadrantFinTwo by
    simp; norm_num)
  have h2 := hw.inner_sub_le (show vecFinTwo (1 / 4) (3 / 4) ∈ truncatedQuadrantFinTwo by
    simp; norm_num)
  have h3 := hw.inner_sub_le (show vecFinTwo 1 1 ∈ truncatedQuadrantFinTwo by simp)
  rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2] = vecFinTwo (1 / 2) (1 / 2)
    from rfl] at h1 h2 h3
  simp only [inner_sub_vecFinTwo, vecFinTwo_zero, vecFinTwo_one] at h1 h2 h3
  have hw_eq : w.val 0 = w.val 1 := by linarith
  have hw0_le : w.val 0 ≤ 0 := by linarith
  have hsq : w.val 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    nlinarith [sq_add_sq_eq_one_of_sphere w, hw_eq]
  have hw0 : w.val 0 = -1 / Real.sqrt 2 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (w.val 0) (1 / Real.sqrt 2) hsq with hpos | hneg
    · have : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two); linarith
    · simpa [neg_div] using hneg
  ext i; fin_cases i
  · simp [hw0, diagNegUnit, vecFinTwo]
  · simp [← hw_eq, hw0, diagNegUnit, vecFinTwo]

/-- Positive singular-dual-direction witness: `(-1/√2, -1/√2) ∈ singularDualDirections
nonnegQuadrantFinTwo truncatedQuadrantFinTwo`. -/
theorem mem_singularDualDirections_truncatedQuadrantFinTwo :
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1 / Real.sqrt 2, -1 / Real.sqrt 2], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, neg_div, Real.sq_sqrt zero_le_two]; norm_num⟩
    u ∈ singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo := by
  intro u; have hu_om : u ∈ omegaDualCone nonnegQuadrantFinTwo :=
    show u.val ∈ interior (polarCone nonnegQuadrantFinTwo : Set _) from
      diagNegUnit_mem_omegaDualCone
  have hsup : pseudoSupportFun truncatedQuadrantFinTwo u.val = -1 / Real.sqrt 2 := by
    refine le_antisymm ((pseudoSupportFun_le_iff isCPseudoCone_truncatedQuadrantFinTwo.nonempty
        isCPseudoCone_truncatedQuadrantFinTwo.subset (interior_subset hu_om)).mpr fun y hy ↦ by
      rw [real_inner_comm]; exact inner_diagNegUnit_le_truncatedQuadrantFinTwo hy) ?_
    have hle := inner_le_pseudoSupportFun isCPseudoCone_truncatedQuadrantFinTwo.subset
      (interior_subset hu_om) (show vecFinTwo 1 0 ∈ truncatedQuadrantFinTwo by simp)
    rw [real_inner_comm] at hle
    change ⟪vecFinTwo 1 0, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ ≤ _ at hle
    rw [inner_vecFinTwo] at hle; simp at hle; linarith
  have hpt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      vecFinTwo a b ∈ revSphericalImage truncatedQuadrantFinTwo {u} := fun a b ha hb hab ↦ by
    refine ⟨⟨subset_closure ⟨ha, hb, hab.ge⟩, notMem_interior_truncatedQuadrantFinTwo hab⟩,
      u, rfl, ?_⟩
    change ⟪vecFinTwo a b, vecFinTwo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)⟫ = _
    rw [inner_vecFinTwo, hsup]; simp; linear_combination -hab / Real.sqrt 2
  refine ⟨hu_om, fun hsub ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
    (hsub (hpt 1 0 zero_le_one le_rfl (add_zero 1)) (hpt 0 1 le_rfl zero_le_one (zero_add 1)))
  change (1 : ℝ) = 0 at h0; norm_num at h0

end EuclideanFinTwoWitnesses

end Convex
