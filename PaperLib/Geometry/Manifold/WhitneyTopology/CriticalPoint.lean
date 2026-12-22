module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.RegularValue.Rank
public import TauCeti.Geometry.Manifold.Submersion.Split

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Topologically Critical Points, Submersion Openness, and Nice Dimensions

This module develops topologically critical points of maps between topological spaces and
manifolds, submersion openness and its bridge to differential criticality, critical fiber
multiplicity, and Mather's nice dimensions.

## Main declarations

- `Manifold.IsTopologicallyCriticalPoint`, `Manifold.isTopologicallyCriticalPoint_def`,
  `Manifold.isTopologicallyCriticalPoint_iff`, `Manifold.not_isTopologicallyCriticalPoint_iff`,
  `Manifold.not_isTopologicallyCriticalPoint_of_isOpenMap`,
  `Manifold.IsTopologicallyCriticalPoint.congr_of_eventuallyEq`,
  `Manifold.isTopologicallyCriticalPoint_congr_of_eventuallyEq`,
  `Topology.IsOpenEmbedding.isTopologicallyCriticalPoint_comp_iff`,
  `Topology.IsOpenEmbedding.isTopologicallyCriticalPoint_comp_right_iff`,
  `Manifold.isTopologicallyCriticalPoint_restrict_iff`,
  `Homeomorph.isTopologicallyCriticalPoint_comp_iff`,
  `Homeomorph.isTopologicallyCriticalPoint_comp_right_iff`,
  `Manifold.isTopologicallyCriticalPoint_conj_homeomorph_iff`.
- `Manifold.isTopologicallyCriticalPoint_of_eventually_le_map`,
  `Manifold.isTopologicallyCriticalPoint_of_eventually_map_le`,
  `Manifold.isTopologicallyCriticalPoint_of_surjective_of_eventually_le`,
  `Manifold.isTopologicallyCriticalPoint_of_surjective_of_eventually_ge`,
  `Manifold.isTopologicallyCriticalPoint_of_eventually_le_real`,
  `Manifold.isTopologicallyCriticalPoint_of_eventually_real_le`,
  `Manifold.isTopologicallyCriticalPoint_of_eventually_le_euclidean`,
  `Manifold.isTopologicallyCriticalPoint_of_eventually_euclidean_le`,
  `Manifold.not_isTopologicallyCriticalPoint_of_discreteTopology`,
  `Manifold.not_isTopologicallyCriticalPoint_of_finrank_eq_zero`,
  `Manifold.isTopologicallyCriticalPoint_of_discreteTopology_of_not_isOpen_singleton`,
  `Manifold.isTopologicallyCriticalPoint_of_discreteTopology_of_finrank_pos`,
  `Manifold.isTopologicallyCriticalPoint_of_finrank_eq_zero_of_finrank_pos`.
- `Manifold.IsSubmersionAtOfComplement.exists_isOpenMap_restrict`,
  `Manifold.IsSubmersionAt.exists_isOpenMap_restrict`,
  `Manifold.IsSubmersionAtOfComplement.not_isTopologicallyCriticalPoint`,
  `Manifold.IsSubmersionAt.not_isTopologicallyCriticalPoint`,
  `Manifold.IsTopologicallyCriticalPoint.not_isRegularPoint`,
  `Manifold.IsTopologicallyCriticalPoint.mfderivRank_lt`.
- `Manifold.HasDistinctTopCriticalFiber`, `Manifold.HasDistinctCriticalFiber`, their `_def`,
  `_zero_iff`, `_iff_exists_finset`, `.of_le`, homeomorphism/diffeomorphism invariance, and
  `Manifold.hasDistinctCriticalFiber_of_hasDistinctTopCriticalFiber`.
- `Manifold.IsNiceDimension`, `Manifold.isNiceDimension_def`,
  `Manifold.instDecidableIsNiceDimension`, `Manifold.isNiceDimension_iff_rat`,
  `Manifold.isNiceDimension_zero_left`, `Manifold.isNiceDimension_zero_right`, and nontrivial
  boundary witnesses.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Topologically critical points: definition, locality, and invariance -/

section Topological

variable {M M' N P : Type*}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace P]

/-- A point `q : M` is a *topologically critical point* of `f : M → N` if no open neighborhood `U`
of `q` makes `U.domRestrict f : U → N` an open map. -/
def IsTopologicallyCriticalPoint (f : M → N) (q : M) : Prop :=
  ∀ U : Set M, IsOpen U → q ∈ U → ¬ IsOpenMap (U.domRestrict f)

theorem isTopologicallyCriticalPoint_def (f : M → N) (q : M) :
    IsTopologicallyCriticalPoint f q ↔
      ∀ U : Set M, IsOpen U → q ∈ U → ¬ IsOpenMap (U.domRestrict f) :=
  Iff.rfl

private theorem isOpenMap_domRestrict_iff {f : M → N} {U : Set M} (hU : IsOpen U) :
    IsOpenMap (U.domRestrict f) ↔ ∀ W : Set M, IsOpen W → W ⊆ U → IsOpen (f '' W) := by
  constructor
  · intro h W hW hWU
    have himg : U.domRestrict f '' ((Subtype.val : U → M) ⁻¹' W) = f '' W := by
      rw [image_domRestrict, inter_eq_left.mpr hWU]
    rw [← himg]; exact h _ (hW.preimage continuous_subtypeVal)
  · intro h V hV
    rw [domRestrict_eq, image_comp]
    exact h _ (hU.isOpenMap_subtypeVal _ hV) (by rintro _ ⟨x, -, rfl⟩; exact x.property)

/-- `q` is topologically critical iff every open neighborhood `U ∋ q` contains an open `W ⊆ U`
with `f '' W` not open. -/
theorem isTopologicallyCriticalPoint_iff {f : M → N} {q : M} :
    IsTopologicallyCriticalPoint f q ↔
      ∀ U : Set M, IsOpen U → q ∈ U → ∃ W : Set M, IsOpen W ∧ W ⊆ U ∧ ¬ IsOpen (f '' W) := by
  rw [isTopologicallyCriticalPoint_def]
  refine forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ ?_
  rw [isOpenMap_domRestrict_iff hU]; push Not; rfl

/-- `q` is not topologically critical iff `f` restricts to an open map on an open neighborhood. -/
theorem not_isTopologicallyCriticalPoint_iff {f : M → N} {q : M} :
    ¬ IsTopologicallyCriticalPoint f q ↔
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsOpenMap (U.domRestrict f) := by
  rw [isTopologicallyCriticalPoint_def]; push Not; rfl

/-- An open map `f : M → N` has no topologically critical points. -/
theorem not_isTopologicallyCriticalPoint_of_isOpenMap {f : M → N} (hf : IsOpenMap f) (q : M) :
    ¬ IsTopologicallyCriticalPoint f q :=
  not_isTopologicallyCriticalPoint_iff.mpr
    ⟨univ, isOpen_univ, mem_univ q, hf.comp isOpen_univ.isOpenMap_subtypeVal⟩

/-- Being a topologically critical point depends only on the germ of `f` at `q`. -/
theorem IsTopologicallyCriticalPoint.congr_of_eventuallyEq {f g : M → N} {q : M}
    (hf : IsTopologicallyCriticalPoint f q) (hfg : f =ᶠ[𝓝 q] g) :
    IsTopologicallyCriticalPoint g q := by
  rw [isTopologicallyCriticalPoint_iff] at hf ⊢
  obtain ⟨V, hV_eq, hV, hqV⟩ := eventually_nhds_iff.mp hfg
  intro U hU hqU
  obtain ⟨W, hW, hWUV, hW_notOpen⟩ := hf (U ∩ V) (hU.inter hV) ⟨hqU, hqV⟩
  exact ⟨W, hW, hWUV.trans inter_subset_left,
    by rwa [← image_congr fun x hx ↦ hV_eq x (hWUV hx).2]⟩

/-- Two maps agreeing on a neighborhood of `q` have the same topological criticality at `q`. -/
theorem isTopologicallyCriticalPoint_congr_of_eventuallyEq {f g : M → N} {q : M}
    (hfg : f =ᶠ[𝓝 q] g) :
    IsTopologicallyCriticalPoint f q ↔ IsTopologicallyCriticalPoint g q :=
  ⟨fun hf ↦ hf.congr_of_eventuallyEq hfg, fun hg ↦ hg.congr_of_eventuallyEq hfg.symm⟩

/-- Postcomposition with an open embedding preserves and reflects topologically critical points. -/
theorem _root_.Topology.IsOpenEmbedding.isTopologicallyCriticalPoint_comp_iff
    {e : N → P} (he : IsOpenEmbedding e) {f : M → N} {q : M} :
    IsTopologicallyCriticalPoint (e ∘ f) q ↔ IsTopologicallyCriticalPoint f q := by
  rw [isTopologicallyCriticalPoint_iff, isTopologicallyCriticalPoint_iff]
  refine forall_congr' fun U ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    exists_congr fun W ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [image_comp, ← he.isOpen_iff_image_isOpen]

/-- Precomposition with an open embedding preserves and reflects topologically critical points. -/
theorem _root_.Topology.IsOpenEmbedding.isTopologicallyCriticalPoint_comp_right_iff
    {e : M' → M} (he : IsOpenEmbedding e) {f : M → N} {q : M'} :
    IsTopologicallyCriticalPoint (f ∘ e) q ↔ IsTopologicallyCriticalPoint f (e q) := by
  rw [← not_iff_not, not_isTopologicallyCriticalPoint_iff, not_isTopologicallyCriticalPoint_iff]
  constructor
  · rintro ⟨U', hU', hqU', hopen⟩
    refine ⟨e '' U', he.isOpenMap _ hU', mem_image_of_mem e hqU',
      (isOpenMap_domRestrict_iff (he.isOpenMap _ hU')).mpr fun W hW hWU ↦ ?_⟩
    have hW'U' : e ⁻¹' W ⊆ U' := fun x hx ↦ by
      obtain ⟨y, hyU', hyx⟩ := hWU hx; exact he.injective hyx ▸ hyU'
    have himg : (f ∘ e) '' (e ⁻¹' W) = f '' W := by
      rw [image_comp, image_preimage_eq_inter_range,
        inter_eq_left.mpr (hWU.trans (image_subset_range e U'))]
    rw [← himg]
    exact (isOpenMap_domRestrict_iff hU').mp hopen _ (hW.preimage he.continuous) hW'U'
  · rintro ⟨U, hU, hqU, hopen⟩
    refine ⟨e ⁻¹' U, hU.preimage he.continuous, hqU,
      (isOpenMap_domRestrict_iff (hU.preimage he.continuous)).mpr fun W' hW' hW'U ↦ ?_⟩
    rw [image_comp]
    exact (isOpenMap_domRestrict_iff hU).mp hopen _ (he.isOpenMap _ hW') (image_subset_iff.mpr hW'U)

/-- Restricting to an open subset `U` preserves and reflects topological criticality at `q ∈ U`. -/
@[simp]
theorem isTopologicallyCriticalPoint_restrict_iff {U : Set M} (hU : IsOpen U) {f : M → N}
    {q : M} (hq : q ∈ U) :
    IsTopologicallyCriticalPoint (U.domRestrict f) ⟨q, hq⟩ ↔ IsTopologicallyCriticalPoint f q :=
  hU.isOpenEmbedding_subtypeVal.isTopologicallyCriticalPoint_comp_right_iff

/-- Postcomposition with a homeomorphism preserves and reflects topologically critical points. -/
@[simp]
theorem _root_.Homeomorph.isTopologicallyCriticalPoint_comp_iff
    (Ψ : N ≃ₜ P) (f : M → N) (q : M) :
    IsTopologicallyCriticalPoint (Ψ ∘ f) q ↔ IsTopologicallyCriticalPoint f q :=
  Ψ.isOpenEmbedding.isTopologicallyCriticalPoint_comp_iff

/-- Precomposition with a homeomorphism preserves and reflects topologically critical points. -/
@[simp]
theorem _root_.Homeomorph.isTopologicallyCriticalPoint_comp_right_iff
    (Φ : M' ≃ₜ M) (f : M → N) (q : M') :
    IsTopologicallyCriticalPoint (f ∘ Φ) q ↔ IsTopologicallyCriticalPoint f (Φ q) :=
  Φ.isOpenEmbedding.isTopologicallyCriticalPoint_comp_right_iff

/-- Conjugating a map by homeomorphisms preserves and reflects topologically critical points. -/
theorem isTopologicallyCriticalPoint_conj_homeomorph_iff
    (Φ : M ≃ₜ M') (Ψ : N ≃ₜ P) (f : M → N) (q : M) :
    IsTopologicallyCriticalPoint (Ψ ∘ f ∘ Φ.symm) (Φ q) ↔ IsTopologicallyCriticalPoint f q := by
  rw [Ψ.isTopologicallyCriticalPoint_comp_iff, Φ.symm.isTopologicallyCriticalPoint_comp_right_iff,
    Φ.symm_apply_apply]

end Topological

/-! ### Local-extremum and discrete / zero-dimensional criteria -/

section LocalExtremum

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local-minimum criterion.** If a nonzero `L : F →L[ℝ] ℝ` attains a local minimum along
`f : M → F` at `q`, then `q` is topologically critical. -/
theorem isTopologicallyCriticalPoint_of_eventually_le_map {f : M → F} {q : M}
    (L : F →L[ℝ] ℝ) (hL : L ≠ 0) (hmin : ∀ᶠ x in 𝓝 q, L (f q) ≤ L (f x)) :
    IsTopologicallyCriticalPoint f q := by
  have ⟨v, hv_neg⟩ : ∃ v : F, L v < 0 := by
    have ⟨w, hw⟩ : ∃ w : F, L w ≠ 0 := by
      by_contra h; push Not at h; exact hL (ContinuousLinearMap.ext h)
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact ⟨w, hlt⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hv_neg
  obtain ⟨V, hV_le, hV, hqV⟩ := eventually_nhds_iff.mp hmin
  rw [isTopologicallyCriticalPoint_iff]
  intro U hU hqU
  refine ⟨U ∩ V, hU.inter hV, inter_subset_left, fun hopen ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (f q) (mem_image_of_mem f ⟨hqU, hqV⟩)
  let t : ℝ := ε / (2 * ‖v‖)
  have ht_pos : 0 < t := by positivity
  have hmem : f q + t • v ∈ Metric.ball (f q) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖v‖ = ε / 2 := by dsimp only [t]; field_simp [hv_norm_pos.ne']
    linarith
  obtain ⟨x, hxUV, hfx⟩ := hball hmem
  have hle : L (f q) ≤ L (f x) := hV_le x hxUV.2
  rw [hfx, map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_neg_of_pos_of_neg ht_pos hv_neg]

/-- **Local-maximum criterion.** If a nonzero `L : F →L[ℝ] ℝ` attains a local maximum along
`f : M → F` at `q`, then `q` is topologically critical. -/
theorem isTopologicallyCriticalPoint_of_eventually_map_le {f : M → F} {q : M}
    (L : F →L[ℝ] ℝ) (hL : L ≠ 0) (hmax : ∀ᶠ x in 𝓝 q, L (f x) ≤ L (f q)) :
    IsTopologicallyCriticalPoint f q := by
  refine isTopologicallyCriticalPoint_of_eventually_le_map (-L) (neg_ne_zero.mpr hL) ?_
  filter_upwards [hmax] with x hx; simpa only [neg_apply, neg_le_neg_iff] using hx

private theorem ne_zero_of_surjective_real (L : F →L[ℝ] ℝ) (hL : Surjective L) : L ≠ 0 := by
  intro h0; obtain ⟨v, hv⟩ := hL 1; rw [h0, zero_apply] at hv; exact zero_ne_one hv

/-- Local minimum of `L ∘ f` for surjective `L : F →L[ℝ] ℝ` implies topological criticality. -/
theorem isTopologicallyCriticalPoint_of_surjective_of_eventually_le {f : M → F} {q : M}
    (L : F →L[ℝ] ℝ) (hL : Surjective L) (hmin : ∀ᶠ x in 𝓝 q, L (f q) ≤ L (f x)) :
    IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_eventually_le_map L (ne_zero_of_surjective_real L hL) hmin

/-- Local maximum of `L ∘ f` for surjective `L : F →L[ℝ] ℝ` implies topological criticality. -/
theorem isTopologicallyCriticalPoint_of_surjective_of_eventually_ge {f : M → F} {q : M}
    (L : F →L[ℝ] ℝ) (hL : Surjective L) (hmax : ∀ᶠ x in 𝓝 q, L (f x) ≤ L (f q)) :
    IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_eventually_map_le L (ne_zero_of_surjective_real L hL) hmax

/-- A local minimum of `f : M → ℝ` is a topologically critical point. -/
theorem isTopologicallyCriticalPoint_of_eventually_le_real {f : M → ℝ} {q : M}
    (hmin : ∀ᶠ x in 𝓝 q, f q ≤ f x) : IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_surjective_of_eventually_le
    (ContinuousLinearMap.id ℝ ℝ) surjective_id hmin

/-- A local maximum of `f : M → ℝ` is a topologically critical point. -/
theorem isTopologicallyCriticalPoint_of_eventually_real_le {f : M → ℝ} {q : M}
    (hmax : ∀ᶠ x in 𝓝 q, f x ≤ f q) : IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_surjective_of_eventually_ge
    (ContinuousLinearMap.id ℝ ℝ) surjective_id hmax

private theorem euclideanSpace_proj_ne_zero {p : ℕ} (i : Fin p) :
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) ≠ 0 := fun h0 ↦ by
  have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℝ))
  simp [EuclideanSpace.single] at h1

/-- A local minimum of coordinate `i` of `f : M → EuclideanSpace ℝ (Fin p)` is topologically
critical. -/
theorem isTopologicallyCriticalPoint_of_eventually_le_euclidean {p : ℕ}
    {f : M → EuclideanSpace ℝ (Fin p)} {q : M} (i : Fin p)
    (hmin : ∀ᶠ x in 𝓝 q, f q i ≤ f x i) : IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_eventually_le_map (EuclideanSpace.proj i)
    (euclideanSpace_proj_ne_zero i) hmin

/-- A local maximum of coordinate `i` of `f : M → EuclideanSpace ℝ (Fin p)` is topologically
critical. -/
theorem isTopologicallyCriticalPoint_of_eventually_euclidean_le {p : ℕ}
    {f : M → EuclideanSpace ℝ (Fin p)} {q : M} (i : Fin p)
    (hmax : ∀ᶠ x in 𝓝 q, f x i ≤ f q i) : IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_eventually_map_le (EuclideanSpace.proj i)
    (euclideanSpace_proj_ne_zero i) hmax

end LocalExtremum

section DiscreteAndZeroDim

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

private theorem discreteTopology_of_finrank_eq_zero
    {𝕜 F G X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G)
    [TopologicalSpace X] [ChartedSpace G X] (hdim : Module.finrank 𝕜 F = 0) :
    DiscreteTopology X := by
  have : Subsingleton F := Module.finrank_zero_iff.mp hdim
  have : Subsingleton G := J.injective.subsingleton
  exact ChartedSpace.discreteTopology G X

/-- No point is topologically critical for a map into a discrete topological space. -/
@[simp]
theorem not_isTopologicallyCriticalPoint_of_discreteTopology [DiscreteTopology N]
    (f : M → N) (q : M) : ¬ IsTopologicallyCriticalPoint f q :=
  not_isTopologicallyCriticalPoint_of_isOpenMap (fun _ _ ↦ isOpen_discrete _) q

/-- A manifold modeled on a `0`-dimensional space is discrete, so no map into it has any
topologically critical point. -/
theorem not_isTopologicallyCriticalPoint_of_finrank_eq_zero
    {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G) [ChartedSpace G N]
    (hdim : Module.finrank 𝕜 F = 0) (f : M → N) (q : M) :
    ¬ IsTopologicallyCriticalPoint f q := by
  have : DiscreteTopology N := discreteTopology_of_finrank_eq_zero J hdim
  exact not_isTopologicallyCriticalPoint_of_discreteTopology f q

/-- On a discrete source `M`, any `q` whose image `{f q}` is not open is topologically critical. -/
theorem isTopologicallyCriticalPoint_of_discreteTopology_of_not_isOpen_singleton
    [DiscreteTopology M] {f : M → N} {q : M} (h : ¬ IsOpen ({f q} : Set N)) :
    IsTopologicallyCriticalPoint f q := by
  rw [isTopologicallyCriticalPoint_iff]
  intro U _ hqU
  exact ⟨{q}, isOpen_discrete _, singleton_subset_iff.mpr hqU, by rwa [image_singleton]⟩

private theorem not_isOpen_singleton_of_finrank_pos
    {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G) [J.Boundaryless] [ChartedSpace G N]
    (hpos : 0 < Module.finrank 𝕜 F) (y : N) : ¬ IsOpen ({y} : Set N) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos hpos
  have : PerfectSpace F := perfectSpace_of_module 𝕜 F
  intro hy
  have hF := J.toHomeomorph.isOpenMap _ ((chartAt G y).isOpen_image_of_subset_source hy
    (singleton_subset_iff.mpr (mem_chart_source G y)))
  rw [image_singleton, image_singleton] at hF
  exact not_isOpen_singleton _ hF

/-- Every point of a discrete space `M` is topologically critical for every map into a
boundaryless manifold `N` of positive dimension. -/
theorem isTopologicallyCriticalPoint_of_discreteTopology_of_finrank_pos
    [DiscreteTopology M] {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
    (J : ModelWithCorners 𝕜 F G) [J.Boundaryless] [ChartedSpace G N]
    (hpos : 0 < Module.finrank 𝕜 F) (f : M → N) (q : M) :
    IsTopologicallyCriticalPoint f q :=
  isTopologicallyCriticalPoint_of_discreteTopology_of_not_isOpen_singleton
    (not_isOpen_singleton_of_finrank_pos J hpos (f q))

/-- Every point of a `0`-dimensional manifold `M` is topologically critical for every map into a
boundaryless manifold `N` of positive dimension. -/
theorem isTopologicallyCriticalPoint_of_finrank_eq_zero_of_finrank_pos
    {𝕜 E H F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
    (J : ModelWithCorners 𝕜 F G) [J.Boundaryless] [ChartedSpace G N]
    (hdimM : Module.finrank 𝕜 E = 0) (hdimN : 0 < Module.finrank 𝕜 F) (f : M → N) (q : M) :
    IsTopologicallyCriticalPoint f q := by
  have : DiscreteTopology M := discreteTopology_of_finrank_eq_zero I hdimM
  exact isTopologicallyCriticalPoint_of_discreteTopology_of_finrank_pos J hdimN f q

end DiscreteAndZeroDim

/-! ### Submersions are locally open; topologically critical points are critical -/

section SubmersionOpen

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} {f : M → N} {q : M}

/-- **Local openness of a submersion.** A submersion at `q` from a boundaryless manifold restricts
to an open map on its domain chart `h.domChart.source`. -/
theorem IsSubmersionAtOfComplement.exists_isOpenMap_restrict [I.Boundaryless]
    (h : IsSubmersionAtOfComplement F I J n f q) :
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsOpenMap (U.domRestrict f) := by
  refine ⟨h.domChart.source, h.domChart.open_source, h.mem_domChart_source,
    (isOpenMap_domRestrict_iff h.domChart.open_source).mpr fun W hW hWU ↦ ?_⟩
  have hIW : IsOpen ((h.domChart.extend I) '' W) := by
    rw [show (h.domChart.extend I) '' W = I.toHomeomorph '' (h.domChart '' W) by
      rw [← image_comp]; rfl]
    exact I.toHomeomorph.isOpenMap _ (h.domChart.isOpen_image_of_subset_source hW hWU)
  have hV_open : IsOpen ((Prod.fst ∘ h.equiv) '' ((h.domChart.extend I) '' W)) :=
    (isOpenMap_fst.comp h.equiv.toHomeomorph.isOpenMap) _ hIW
  have htarget : (h.domChart.extend I) '' W ⊆ (h.domChart.extend I).target := by
    rw [← (h.domChart.extend I).image_source_eq_target, h.domChart.extend_source]
    exact image_mono hWU
  have hV_eq : (Prod.fst ∘ h.equiv) '' ((h.domChart.extend I) '' W) =
      J '' (h.codChart '' (f '' W)) := by
    rw [← (h.writtenInCharts.mono htarget).image_eq, ← image_comp, ← image_comp, ← image_comp]
    refine image_congr fun x hxW ↦ ?_
    simp only [comp_apply,
      (h.domChart.extend I).left_inv ((h.domChart.extend_source (I := I)).symm ▸ hWU hxW)]; rfl
  rw [hV_eq] at hV_open
  have hψ_open : IsOpen (h.codChart '' (f '' W)) := by
    rw [← J.injective.preimage_image (h.codChart '' (f '' W))]
    exact hV_open.preimage J.continuous
  exact (h.codChart.isOpen_image_iff_of_subset_source
    (image_subset_iff.mpr (hWU.trans h.source_subset_preimage_source))).mp hψ_open

/-- A submersion at `q` from a boundaryless manifold restricts to an open map near `q`. -/
theorem IsSubmersionAt.exists_isOpenMap_restrict [I.Boundaryless]
    (h : IsSubmersionAt I J n f q) :
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ IsOpenMap (U.domRestrict f) :=
  h.isSubmersionAtOfComplement_complement.exists_isOpenMap_restrict

/-- A submersion at `q` with complement `F` from a boundaryless manifold is not topologically
critical at `q`. -/
theorem IsSubmersionAtOfComplement.not_isTopologicallyCriticalPoint [I.Boundaryless]
    (h : IsSubmersionAtOfComplement F I J n f q) : ¬ IsTopologicallyCriticalPoint f q :=
  not_isTopologicallyCriticalPoint_iff.mpr h.exists_isOpenMap_restrict

/-- A submersion at `q` from a boundaryless manifold is not topologically critical at `q`. -/
theorem IsSubmersionAt.not_isTopologicallyCriticalPoint [I.Boundaryless]
    (h : IsSubmersionAt I J n f q) : ¬ IsTopologicallyCriticalPoint f q :=
  not_isTopologicallyCriticalPoint_iff.mpr h.exists_isOpenMap_restrict

end SubmersionOpen

section RegularComparison

variable {𝕜 E F H G M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] {f : M → N} {q : M}

/-- **Every topologically critical point of a `C¹` map is a critical point.** For a `C^n` map
(`1 ≤ n`) between finite-dimensional real or complex manifolds with boundaryless source, every
topologically critical point fails to be a regular point. -/
theorem IsTopologicallyCriticalPoint.not_isRegularPoint
    (hq : IsTopologicallyCriticalPoint f q) (hf : ContMDiffAt I J n f q) (hn : 1 ≤ n) :
    ¬ TauCeti.IsRegularPoint I J f q := by
  intro hreg
  have : IsManifold I 1 M := .of_le hn
  have : IsManifold J 1 N := .of_le hn
  obtain ⟨U, hU_diff, hU, hqU⟩ :=
    eventually_nhds_iff.mp ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le hn))
  have hfU : ContMDiffOn I J 1 f U := fun y hy ↦ (hU_diff y hy).contMDiffWithinAt
  exact (hfU.isSubmersionAtOfComplement_of_surjective_mfderiv hU hqU le_rfl
    (TauCeti.isRegularPoint_iff.mp hreg)).not_isTopologicallyCriticalPoint hq

/-- At a topologically critical point of a `C^n` map (`1 ≤ n`) between finite-dimensional real or
complex manifolds with boundaryless source, the differential rank is strictly less than
`Module.finrank 𝕜 F`. -/
theorem IsTopologicallyCriticalPoint.mfderivRank_lt
    (hq : IsTopologicallyCriticalPoint f q) (hf : ContMDiffAt I J n f q) (hn : 1 ≤ n) :
    TauCeti.mfderivRank I J f q < Module.finrank 𝕜 F :=
  TauCeti.not_isRegularPoint_iff_mfderivRank_lt.mp (hq.not_isRegularPoint hf hn)

end RegularComparison

/-! ### Critical fiber multiplicity -/

section FiberMultiplicity

private theorem exists_fin_injective_iff_exists_finset {α : Type*} (P : α → Prop) (d : ℕ) :
    (∃ q : Fin d → α, Injective q ∧ ∀ i, P (q i)) ↔
      ∃ s : Finset α, s.card = d ∧ ∀ x ∈ s, P x := by
  classical
  constructor
  · rintro ⟨q, hq_inj, hqP⟩
    refine ⟨Finset.univ.image q, by rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin],
      fun x hx ↦ ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hqP i
  · rintro ⟨s, hs_card, hsP⟩
    let e : s ≃ Fin d := s.equivFinOfCardEq hs_card
    exact ⟨fun i ↦ (e.symm i : α), Subtype.val_injective.comp e.symm.injective,
      fun i ↦ hsP _ (e.symm i).property⟩

private theorem exists_fiber_post_equiv_iff {α β γ : Type*} (e : β ≃ γ) {f : α → β}
    {P Q : α → Prop} (hPQ : ∀ x, Q x ↔ P x) (d : ℕ) :
    (∃ z : γ, ∃ q : Fin d → α, Injective q ∧ ∀ i, Q (q i) ∧ (e ∘ f) (q i) = z) ↔
      ∃ y : β, ∃ q : Fin d → α, Injective q ∧ ∀ i, P (q i) ∧ f (q i) = y := by
  constructor
  · rintro ⟨z, q, hq_inj, hq⟩
    refine ⟨e.symm z, q, hq_inj, fun i ↦ ⟨(hPQ (q i)).mp (hq i).1, e.injective ?_⟩⟩
    simpa [comp_apply] using (hq i).2
  · rintro ⟨y, q, hq_inj, hq⟩
    exact ⟨e y, q, hq_inj, fun i ↦ ⟨(hPQ (q i)).mpr (hq i).1, congrArg e (hq i).2⟩⟩

private theorem exists_fiber_pre_equiv_iff {α α' β : Type*} (e : α' ≃ α) {f : α → β}
    {P : α → Prop} {Q : α' → Prop} (hPQ : ∀ x, Q x ↔ P (e x)) (d : ℕ) :
    (∃ y : β, ∃ q : Fin d → α', Injective q ∧ ∀ i, Q (q i) ∧ (f ∘ e) (q i) = y) ↔
      ∃ y : β, ∃ q : Fin d → α, Injective q ∧ ∀ i, P (q i) ∧ f (q i) = y := by
  constructor
  · rintro ⟨y, q, hq_inj, hq⟩
    exact ⟨y, e ∘ q, e.injective.comp hq_inj, fun i ↦ ⟨(hPQ (q i)).mp (hq i).1, (hq i).2⟩⟩
  · rintro ⟨y, q, hq_inj, hq⟩
    refine ⟨y, e.symm ∘ q, e.symm.injective.comp hq_inj, fun i ↦ ?_⟩
    refine ⟨(hPQ (e.symm (q i))).mpr ?_, ?_⟩
    · rw [e.apply_symm_apply]; exact (hq i).1
    · simp only [comp_apply, e.apply_symm_apply]; exact (hq i).2

section TopFiber

variable {M M' N P : Type*}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace P]

/-- `f : M → N` has `d` distinct topologically critical points in a common fiber. -/
def HasDistinctTopCriticalFiber (f : M → N) (d : ℕ) : Prop :=
  ∃ y : N, ∃ q : Fin d → M, Injective q ∧ ∀ i, IsTopologicallyCriticalPoint f (q i) ∧ f (q i) = y

theorem hasDistinctTopCriticalFiber_def (f : M → N) (d : ℕ) :
    HasDistinctTopCriticalFiber f d ↔
      ∃ y : N, ∃ q : Fin d → M,
        Injective q ∧ ∀ i, IsTopologicallyCriticalPoint f (q i) ∧ f (q i) = y :=
  Iff.rfl

@[simp]
theorem hasDistinctTopCriticalFiber_zero_iff (f : M → N) :
    HasDistinctTopCriticalFiber f 0 ↔ Nonempty N :=
  ⟨fun ⟨y, _⟩ ↦ ⟨y⟩, fun ⟨y⟩ ↦ ⟨y, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- `Finset`-based characterization of `HasDistinctTopCriticalFiber`. -/
theorem hasDistinctTopCriticalFiber_iff_exists_finset (f : M → N) (d : ℕ) :
    HasDistinctTopCriticalFiber f d ↔
      ∃ y : N, ∃ s : Finset M,
        s.card = d ∧ ∀ x ∈ s, IsTopologicallyCriticalPoint f x ∧ f x = y :=
  exists_congr fun y ↦
    exists_fin_injective_iff_exists_finset (fun x ↦ IsTopologicallyCriticalPoint f x ∧ f x = y) d

/-- Downward monotonicity of `HasDistinctTopCriticalFiber` in the multiplicity `d`. -/
theorem HasDistinctTopCriticalFiber.of_le {f : M → N} {d₁ d₂ : ℕ}
    (h : HasDistinctTopCriticalFiber f d₂) (hd : d₁ ≤ d₂) : HasDistinctTopCriticalFiber f d₁ := by
  obtain ⟨y, q, hq_inj, hq⟩ := h
  exact ⟨y, q ∘ Fin.castLE hd, hq_inj.comp (Fin.castLE_injective hd), fun i ↦ hq (Fin.castLE hd i)⟩

@[simp]
theorem _root_.Homeomorph.hasDistinctTopCriticalFiber_comp_iff
    (Ψ : N ≃ₜ P) (f : M → N) (d : ℕ) :
    HasDistinctTopCriticalFiber (Ψ ∘ f) d ↔ HasDistinctTopCriticalFiber f d :=
  exists_fiber_post_equiv_iff Ψ.toEquiv (fun x ↦ Ψ.isTopologicallyCriticalPoint_comp_iff f x) d

@[simp]
theorem _root_.Homeomorph.hasDistinctTopCriticalFiber_comp_right_iff
    (Φ : M' ≃ₜ M) (f : M → N) (d : ℕ) :
    HasDistinctTopCriticalFiber (f ∘ Φ) d ↔ HasDistinctTopCriticalFiber f d :=
  exists_fiber_pre_equiv_iff Φ.toEquiv (fun x ↦ Φ.isTopologicallyCriticalPoint_comp_right_iff f x) d

/-- Conjugating a map by homeomorphisms preserves and reflects `HasDistinctTopCriticalFiber`. -/
theorem hasDistinctTopCriticalFiber_conj_homeomorph_iff
    (Φ : M ≃ₜ M') (Ψ : N ≃ₜ P) (f : M → N) (d : ℕ) :
    HasDistinctTopCriticalFiber (Ψ ∘ f ∘ Φ.symm) d ↔ HasDistinctTopCriticalFiber f d := by
  rw [Ψ.hasDistinctTopCriticalFiber_comp_iff, Φ.symm.hasDistinctTopCriticalFiber_comp_right_iff]

end TopFiber

section DiffFiber

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

variable (I J) in
/-- `f : M → N` has `d` distinct differential critical points in a common fiber. -/
def HasDistinctCriticalFiber (f : M → N) (d : ℕ) : Prop :=
  ∃ y : N, ∃ q : Fin d → M, Injective q ∧ ∀ i, ¬ TauCeti.IsRegularPoint I J f (q i) ∧ f (q i) = y

variable (I J) in
theorem hasDistinctCriticalFiber_def (f : M → N) (d : ℕ) :
    HasDistinctCriticalFiber I J f d ↔
      ∃ y : N, ∃ q : Fin d → M,
        Injective q ∧ ∀ i, ¬ TauCeti.IsRegularPoint I J f (q i) ∧ f (q i) = y :=
  Iff.rfl

@[simp]
theorem hasDistinctCriticalFiber_zero_iff (f : M → N) :
    HasDistinctCriticalFiber I J f 0 ↔ Nonempty N :=
  ⟨fun ⟨y, _⟩ ↦ ⟨y⟩, fun ⟨y⟩ ↦ ⟨y, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- `Finset`-based characterization of `HasDistinctCriticalFiber`. -/
theorem hasDistinctCriticalFiber_iff_exists_finset (f : M → N) (d : ℕ) :
    HasDistinctCriticalFiber I J f d ↔
      ∃ y : N, ∃ s : Finset M,
        s.card = d ∧ ∀ x ∈ s, ¬ TauCeti.IsRegularPoint I J f x ∧ f x = y :=
  exists_congr fun y ↦
    exists_fin_injective_iff_exists_finset (fun x ↦ ¬ TauCeti.IsRegularPoint I J f x ∧ f x = y) d

/-- Downward monotonicity of `HasDistinctCriticalFiber` in the multiplicity `d`. -/
theorem HasDistinctCriticalFiber.of_le {f : M → N} {d₁ d₂ : ℕ}
    (h : HasDistinctCriticalFiber I J f d₂) (hd : d₁ ≤ d₂) : HasDistinctCriticalFiber I J f d₁ := by
  obtain ⟨y, q, hq_inj, hq⟩ := h
  exact ⟨y, q ∘ Fin.castLE hd, hq_inj.comp (Fin.castLE_injective hd), fun i ↦ hq (Fin.castLE hd i)⟩

section DiffeomorphInvariance

variable {E' F' H' G' M' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace P] [ChartedSpace G' P]
  {n : ℕ∞ω}

private theorem isRegularPoint_diffeomorph_comp_iff
    (Ψ : N ≃ₘ^n⟮J, J'⟯ P) (hn : n ≠ 0) (f : M → N) (x : M) :
    TauCeti.IsRegularPoint I J' (Ψ ∘ f) x ↔ TauCeti.IsRegularPoint I J f x := by
  rw [TauCeti.isRegularPoint_iff, TauCeti.isRegularPoint_iff, Ψ.mfderiv_diffeomorph_comp hn]
  exact Surjective.of_comp_iff' (Ψ.isInvertible_mfderiv hn).bijective _

private theorem isRegularPoint_comp_diffeomorph_iff
    (Φ : M' ≃ₘ^n⟮I', I⟯ M) (hn : n ≠ 0) (f : M → N) (x : M') :
    TauCeti.IsRegularPoint I' J (f ∘ Φ) x ↔ TauCeti.IsRegularPoint I J f (Φ x) := by
  rw [TauCeti.isRegularPoint_iff, TauCeti.isRegularPoint_iff,
    (Φ.isLocalDiffeomorph x).mfderiv_comp hn]
  exact Surjective.of_comp_iff _ (Φ.isInvertible_mfderiv hn).surjective

@[simp]
theorem _root_.Diffeomorph.hasDistinctCriticalFiber_comp_iff
    (Ψ : N ≃ₘ^n⟮J, J'⟯ P) (hn : n ≠ 0) (f : M → N) (d : ℕ) :
    HasDistinctCriticalFiber I J' (Ψ ∘ f) d ↔ HasDistinctCriticalFiber I J f d :=
  exists_fiber_post_equiv_iff Ψ.toEquiv
    (fun x ↦ (isRegularPoint_diffeomorph_comp_iff Ψ hn f x).not) d

@[simp]
theorem _root_.Diffeomorph.hasDistinctCriticalFiber_comp_right_iff
    (Φ : M' ≃ₘ^n⟮I', I⟯ M) (hn : n ≠ 0) (f : M → N) (d : ℕ) :
    HasDistinctCriticalFiber I' J (f ∘ Φ) d ↔ HasDistinctCriticalFiber I J f d :=
  exists_fiber_pre_equiv_iff Φ.toEquiv
    (P := fun x ↦ ¬ TauCeti.IsRegularPoint I J f x)
    (Q := fun x ↦ ¬ TauCeti.IsRegularPoint I' J (f ∘ Φ) x)
    (fun x ↦ (isRegularPoint_comp_diffeomorph_iff Φ hn f x).not) d

/-- Conjugating a map by `C^n` diffeomorphisms (`n ≠ 0`) preserves and reflects
`HasDistinctCriticalFiber`. -/
theorem hasDistinctCriticalFiber_conj_diffeomorph_iff
    (Φ : M ≃ₘ^n⟮I, I'⟯ M') (Ψ : N ≃ₘ^n⟮J, J'⟯ P) (hn : n ≠ 0) (f : M → N) (d : ℕ) :
    HasDistinctCriticalFiber I' J' (Ψ ∘ f ∘ Φ.symm) d ↔ HasDistinctCriticalFiber I J f d := by
  rw [Ψ.hasDistinctCriticalFiber_comp_iff hn, Φ.symm.hasDistinctCriticalFiber_comp_right_iff hn]

end DiffeomorphInvariance

end DiffFiber

section FiberBridge

variable {𝕜 E F H G M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- For a `C^n` map (`1 ≤ n`) between finite-dimensional real or complex manifolds with
boundaryless source, `d` distinct topologically critical points in a common fiber yield `d`
distinct critical points in that fiber. -/
theorem hasDistinctCriticalFiber_of_hasDistinctTopCriticalFiber {f : M → N} {d : ℕ}
    (hf : ContMDiff I J n f) (hn : 1 ≤ n) (h : HasDistinctTopCriticalFiber f d) :
    HasDistinctCriticalFiber I J f d := by
  obtain ⟨y, q, hq_inj, hq⟩ := h
  exact ⟨y, q, hq_inj, fun i ↦ ⟨(hq i).1.not_isRegularPoint (hf (q i)) hn, (hq i).2⟩⟩

end FiberBridge

end FiberMultiplicity

/-! ### Mather's nice dimensions -/

section NiceDimensions

/-- **Mather's nice dimensions.** A dimension pair `(n, p)` (source `n`, target `p`) lies in
Mather's nice dimensions if it satisfies one of his five integer inequalities. -/
def IsNiceDimension (n p : ℕ) : Prop :=
  (7 * n < 6 * p + 8 ∧ n + 4 ≤ p) ∨
  (7 * n < 6 * p + 9 ∧ n ≤ p ∧ p ≤ n + 3) ∨
  (p < 8 ∧ n = p + 1) ∨
  (p < 6 ∧ n = p + 2) ∨
  (p < 7 ∧ p + 3 ≤ n)

theorem isNiceDimension_def (n p : ℕ) :
    IsNiceDimension n p ↔
      (7 * n < 6 * p + 8 ∧ n + 4 ≤ p) ∨ (7 * n < 6 * p + 9 ∧ n ≤ p ∧ p ≤ n + 3) ∨
      (p < 8 ∧ n = p + 1) ∨ (p < 6 ∧ n = p + 2) ∨ (p < 7 ∧ p + 3 ≤ n) :=
  Iff.rfl

/-- Computable decidability of `IsNiceDimension`. -/
instance instDecidableIsNiceDimension (n p : ℕ) : Decidable (IsNiceDimension n p) :=
  decidable_of_iff' _ (isNiceDimension_def n p)

/-- Equivalence of `IsNiceDimension n p` with Mather's rational slope and signed codimension
inequalities over `ℚ` and `ℤ`. -/
theorem isNiceDimension_iff_rat (n p : ℕ) :
    IsNiceDimension n p ↔
      ((n : ℚ) < (6 : ℚ) / 7 * p + 8 / 7 ∧ (4 : ℤ) ≤ (p : ℤ) - n) ∨
      ((n : ℚ) < (6 : ℚ) / 7 * p + 9 / 7 ∧ (0 : ℤ) ≤ (p : ℤ) - n ∧ (p : ℤ) - n ≤ 3) ∨
      (p < 8 ∧ (p : ℤ) - n = -1) ∨ (p < 6 ∧ (p : ℤ) - n = -2) ∨ (p < 7 ∧ (p : ℤ) - n ≤ -3) := by
  rw [isNiceDimension_def]
  have h1 : 7 * n < 6 * p + 8 ↔ (n : ℚ) < (6 : ℚ) / 7 * p + 8 / 7 := by
    rw [← Nat.cast_lt (α := ℚ)]; push_cast; constructor <;> intro h <;> linarith
  have h2 : 7 * n < 6 * p + 9 ↔ (n : ℚ) < (6 : ℚ) / 7 * p + 9 / 7 := by
    rw [← Nat.cast_lt (α := ℚ)]; push_cast; constructor <;> intro h <;> linarith
  simp only [h1, h2]
  have h3 : n + 4 ≤ p ↔ (4 : ℤ) ≤ (p : ℤ) - n := by omega
  have h4 : n ≤ p ∧ p ≤ n + 3 ↔ (0 : ℤ) ≤ (p : ℤ) - n ∧ (p : ℤ) - n ≤ 3 := by omega
  have h5 : n = p + 1 ↔ (p : ℤ) - n = -1 := by omega
  have h6 : n = p + 2 ↔ (p : ℤ) - n = -2 := by omega
  have h7 : p + 3 ≤ n ↔ (p : ℤ) - n ≤ -3 := by omega
  simp only [h3, h4, h5, h6, h7]

/-- Every dimension pair `(0, p)` with `0`-dimensional source is nice. -/
@[simp]
theorem isNiceDimension_zero_left (p : ℕ) : IsNiceDimension 0 p := by
  rw [isNiceDimension_def]; omega

/-- Every dimension pair `(n, 0)` with `0`-dimensional target is nice. -/
@[simp]
theorem isNiceDimension_zero_right (n : ℕ) : IsNiceDimension n 0 := by
  rw [isNiceDimension_def]; omega

end NiceDimensions

/-! ### Nontriviality and boundary witnesses -/

section Witnesses

/-- The squaring map `x ↦ x ^ 2` on `ℝ` has a topologically critical point at `0`. -/
theorem isTopologicallyCriticalPoint_sq_zero :
    IsTopologicallyCriticalPoint (fun x : ℝ ↦ x ^ 2) 0 :=
  isTopologicallyCriticalPoint_of_eventually_le_real <|
    Filter.Eventually.of_forall fun x ↦ by simp [sq_nonneg x]

/-- The cubing map `x ↦ x ^ 3` on `ℝ` has a differential critical point at `0`. -/
theorem not_isRegularPoint_cube_zero :
    ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3) (0 : ℝ) 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hf : fderiv ℝ (fun x : ℝ ↦ x ^ 3) 0 = 0 := by rw [hd.hasFDerivAt.fderiv]; ext; simp
  rw [hf]; intro hsurj; obtain ⟨v, hv⟩ := hsurj 1; simp at hv

/-- The cubing map `x ↦ x ^ 3` on `ℝ` is a homeomorphism, so `0` is not topologically critical
(witnessing that differential criticality does not imply topological criticality). -/
theorem not_isTopologicallyCriticalPoint_cube_zero :
    ¬ IsTopologicallyCriticalPoint (fun x : ℝ ↦ x ^ 3) 0 := by
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3) := (by decide : Odd 3).strictMono_pow
  have hsurj : Surjective (fun x : ℝ ↦ x ^ 3) := fun y ↦ by
    let r : ℝ := max |y| 1
    have hr1 : 1 ≤ r := le_max_right _ _
    have hr_abs : |y| ≤ r := le_max_left _ _
    have hr3 : r ≤ r ^ 3 := le_self_pow₀ hr1 (by decide)
    have hy_le : y ≤ r ^ 3 := ((le_abs_self y).trans hr_abs).trans hr3
    have hneg_le : (-r) ^ 3 ≤ y := by
      have h1 : -r ≤ y := neg_le.mp ((neg_le_abs y).trans hr_abs)
      have h2 : (-r) ^ 3 = -(r ^ 3) := by ring
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -r ≤ r)
      (continuous_pow 3).continuousOn ⟨hneg_le, hy_le⟩
    exact ⟨x, hx⟩
  exact not_isTopologicallyCriticalPoint_of_isOpenMap
    (hmono.orderIsoOfSurjective _ hsurj).toHomeomorph.isOpenMap 0

/-- `x ↦ (x ^ 2 - 1) ^ 2` on `ℝ` has two distinct topologically critical points over `0`. -/
theorem hasDistinctTopCriticalFiber_doubleWell_two :
    HasDistinctTopCriticalFiber (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) 2 := by
  refine ⟨0, ![-1, 1], fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  · have hmin : ∀ a : ℝ, (a ^ 2 - 1) ^ 2 = 0 →
        IsTopologicallyCriticalPoint (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) a := fun a ha ↦
      isTopologicallyCriticalPoint_of_eventually_le_real <|
        Filter.Eventually.of_forall fun x ↦ by rw [ha]; exact sq_nonneg _
    fin_cases i
    · exact ⟨hmin (-1) (by norm_num), by norm_num⟩
    · exact ⟨hmin 1 (by norm_num), by norm_num⟩

/-- `x ↦ (x ^ 2 - 1) ^ 2` on `ℝ` has two distinct critical points over `0`. -/
theorem hasDistinctCriticalFiber_doubleWell_two :
    HasDistinctCriticalFiber 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) 2 := by
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) := by
    rw [contMDiff_iff_contDiff]; exact ((contDiff_id.pow 2).sub contDiff_const).pow 2
  exact hasDistinctCriticalFiber_of_hasDistinctTopCriticalFiber hf le_rfl
    hasDistinctTopCriticalFiber_doubleWell_two

/-- The identity map on `ℝ` has no topologically critical fiber of cardinality `1`. -/
theorem not_hasDistinctTopCriticalFiber_id_one :
    ¬ HasDistinctTopCriticalFiber (id : ℝ → ℝ) 1 := by
  rintro ⟨_, q, -, hq⟩
  exact not_isTopologicallyCriticalPoint_of_isOpenMap IsOpenMap.id (q 0) (hq 0).1

/-- The identity map on `ℝ` has no critical fiber of cardinality `1`. -/
theorem not_hasDistinctCriticalFiber_id_one :
    ¬ HasDistinctCriticalFiber 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) 1 := by
  rintro ⟨_, q, -, hq⟩
  exact (hq 0).1 (by rw [TauCeti.isRegularPoint_iff, mfderiv_id]; exact surjective_id)

/-- Regime 1 (`p - n ≥ 4`) positive boundary witness: `(31, 35)` is nice. -/
theorem isNiceDimension_31_35 : IsNiceDimension 31 35 := by rw [isNiceDimension_def]; omega

/-- Regime 1 (`p - n ≥ 4`) negative boundary witness: `(32, 36)` is not nice. -/
theorem not_isNiceDimension_32_36 : ¬ IsNiceDimension 32 36 := by rw [isNiceDimension_def]; omega

/-- Regime 2 (`0 ≤ p - n ≤ 3`) positive boundary witness: `(8, 8)` is nice. -/
theorem isNiceDimension_8_8 : IsNiceDimension 8 8 := by rw [isNiceDimension_def]; omega

/-- Regime 2 (`0 ≤ p - n ≤ 3`) negative boundary witness: `(9, 9)` is not nice. -/
theorem not_isNiceDimension_9_9 : ¬ IsNiceDimension 9 9 := by rw [isNiceDimension_def]; omega

/-- Regime 3 (`n = p + 1`) positive boundary witness: `(8, 7)` is nice. -/
theorem isNiceDimension_8_7 : IsNiceDimension 8 7 := by rw [isNiceDimension_def]; omega

/-- Regime 3 (`n = p + 1`) negative boundary witness: `(9, 8)` is not nice. -/
theorem not_isNiceDimension_9_8 : ¬ IsNiceDimension 9 8 := by rw [isNiceDimension_def]; omega

/-- Regime 4 (`n = p + 2`) positive boundary witness: `(7, 5)` is nice. -/
theorem isNiceDimension_7_5 : IsNiceDimension 7 5 := by rw [isNiceDimension_def]; omega

/-- Regime 4 (`n = p + 2`) negative boundary witness: `(8, 6)` is not nice. -/
theorem not_isNiceDimension_8_6 : ¬ IsNiceDimension 8 6 := by rw [isNiceDimension_def]; omega

/-- Regime 5 (`p + 3 ≤ n`) positive boundary witness: `(9, 6)` is nice. -/
theorem isNiceDimension_9_6 : IsNiceDimension 9 6 := by rw [isNiceDimension_def]; omega

/-- Regime 5 (`p + 3 ≤ n`) negative boundary witness: `(10, 7)` is not nice. -/
theorem not_isNiceDimension_10_7 : ¬ IsNiceDimension 10 7 := by rw [isNiceDimension_def]; omega

end Witnesses

end Manifold
