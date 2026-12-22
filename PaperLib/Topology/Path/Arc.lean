module

public import Mathlib.Topology.Subpath
public import TauCeti.Topology.JordanCurve.Path
public import TauCeti.Topology.Path.Extend.Ioo
public import TauCeti.Topology.Path.Map

import TauCeti.Topology.Homotopy.Path
public import TauCeti.Topology.Path.Basic

/-!
# Simple Arcs, Endpoint Rigidity, and Open-Interval Extensions

A path `γ : Path x y` in a topological space `X` is a *simple arc parametrization* when `γ` is
injective on the unit interval `I = [0, 1]`. In a Hausdorff space `X`, compactness of `I` upgrades
any injective path to a closed topological embedding onto its range `Set.range γ`, allowing both the
unordered pair of endpoints `{x, y}` and the parameter orientation to be recovered intrinsically
from the subspace topology of `Set.range γ`.

This module develops the point-set and homotopy-theoretic structure of injective paths and bridges
open-interval curve extensions (`TauCeti.Path.ofContinuousOnIoo`) to simple arcs and Jordan curves
(`TauCeti.IsJordanCurve`):

1. **Injectivity calculus and closed range embeddings**: preservation and reflection of path
   injectivity under reversal, nondegenerate subpaths, reparametrizations, endpoint casts, and
   maps injective on the path range; closed topological embeddings
   `Path.isClosedEmbedding_of_injective` and the range homeomorphism
   `Path.rangeHomeomorph : I ≃ₜ Set.range γ` in Hausdorff spaces.
2. **Cut-point characterization of arc endpoints**: splitting `Set.range γ \ {γ t}` at any interior
   parameter `t ∈ (0, 1)` into disjoint clopen connected pieces `γ '' [0, t)` and `γ '' (t, 1]`,
   connectedness of `Set.range γ \ {x}` and `Set.range γ \ {y}`, and the sharp characterization
   `IsConnected (Set.range γ \ {z}) ↔ z = x ∨ z = y` (equivalently with `IsPreconnected`) for
   `z ∈ Set.range γ`.
3. **Topological invariance of endpoints and monotone reparametrization rigidity**: preservation of
   endpoint pairs across arbitrary subspace homeomorphisms `Set.range γ₁ ≃ₜ Set.range γ₂`, equality
   of endpoint pairs `{x₁, y₁} = {x₂, y₂}` when `Set.range γ₁ = Set.range γ₂`, and existence and
   uniqueness of the strictly increasing reparametrization homeomorphism
   `Path.arcReparamHomeomorph : I ≃ₜ I` exhibiting path homotopy relative to `{0, 1}`.
4. **Open-interval curves, arcs, and Jordan curves**: parameter-repetition dichotomy, global
   injectivity when the endpoint limits are distinct (`u ≠ v`), range homeomorphism onto
   `closure (g '' Set.Ioo a b)`, and Jordan-curve closure when the endpoint limits coincide
   (`u = v`) for `TauCeti.Path.ofContinuousOnIoo`.
5. **Nontrivial witnesses and sharpness**: concrete injective arcs and a folded tent loop on `ℝ`
   sharing the trace `[0, 1]`, certifying non-vacuity and showing that injectivity cannot be omitted
   from endpoint rigidity.

## Main declarations

- `Path.source_ne_target_of_injective`, `Path.injective_subpath_iff`,
  `Path.injective_reparam_iff`, `Path.injective_map'_iff`, `Path.injective_map'_of_injOn`,
  `Path.injective_map_iff_of_injective`, `Path.injective_map_of_injective`: algebraic permanence of
  path injectivity.
- `Path.isClosedEmbedding_of_injective`, `Path.rangeHomeomorph`, `Path.coe_rangeHomeomorph_apply`,
  `Path.rangeHomeomorph_symm_apply_coe`: closed embedding and canonical homeomorphism
  `I ≃ₜ Set.range γ` in Hausdorff spaces.
- `Path.range_sdiff_singleton_eq_union`, `Path.not_isPreconnected_range_sdiff_of_mem_Ioo`,
  `Path.connectedComponentIn_source_ne_target_of_mem_Ioo`, `Path.isConnected_range_sdiff_source`,
  `Path.isConnected_range_sdiff_target`, `Path.isPreconnected_range_sdiff_singleton_iff`,
  `Path.isConnected_range_sdiff_singleton_iff`: cut-point characterization of arc endpoints.
- `Path.mem_endpoints_iff_of_homeomorph_range`, `Path.endpoints_eq_of_range_eq`,
  `Path.endpoints_eq_or_swap_of_range_eq`, `Path.arcReparamHomeomorph`,
  `Path.strictMono_arcReparamHomeomorph`, `Path.existsUnique_reparam_of_range_eq`,
  `Path.reparam_arcReparamHomeomorph`, `Path.homotopic_of_injective_of_range_eq`: topological
  rigidity of arc endpoints and monotone reparametrizations.
- `TauCeti.Path.eq_or_eq_endpoints_ofContinuousOnIoo`,
  `TauCeti.Path.injective_ofContinuousOnIoo`,
  `TauCeti.Path.closureImageIooHomeomorph`,
  `TauCeti.Path.isJordanCurve_closure_image_Ioo`: arc injectivity and Jordan-curve closures for
  curves defined on open real intervals.
- `Path.unitArcPath`, `Path.quadArcPath`, `Path.tentLoopPath`,
  `Path.exists_tentLoop_range_eq_unitArc_endpoints_ne`: nontrivial witnesses and sharpness on `ℝ`.

## References

* Jacob Fox, Janos Pach, Andrew Suk, *Sunflowers in set systems of bounded dimension*,
  arXiv:2103.10497 (2021) (source licensed under CC BY 4.0).
-/

public section

open Function Filter Set Topology
open scoped unitInterval

namespace Path

/-! ### Injectivity calculus for paths -/

section Injective

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- The endpoints of an injective path are distinct. -/
theorem source_ne_target_of_injective {γ : Path x y} (hγ : Injective γ) : x ≠ y := by
  rintro rfl
  exact zero_ne_one (hγ (γ.source.trans γ.target.symm))

/-- Casting the endpoints of a path preserves and reflects injectivity. -/
@[simp]
theorem injective_cast_iff (γ : Path x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    Injective (γ.cast hx hy) ↔ Injective γ :=
  Iff.rfl

/-- For an injective path `γ`, the affine subpath `γ.subpath s t` is injective if and only if
its parameter endpoints `s` and `t` are distinct. -/
theorem injective_subpath_iff {γ : Path x y} (hγ : Injective γ) (s t : I) :
    Injective (γ.subpath s t) ↔ s ≠ t := by
  rw [Path.coe_subpath, hγ.of_comp_iff]
  constructor
  · rintro h rfl
    exact zero_ne_one (h (by simp))
  · intro hne u v huv
    have hval : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) =
        (1 - (v : ℝ)) * (s : ℝ) + (v : ℝ) * (t : ℝ) := by
      simpa only [Icc.coe_convexComb, smul_eq_mul] using congrArg Subtype.val huv
    have hdiff : ((u : ℝ) - (v : ℝ)) * ((t : ℝ) - (s : ℝ)) = 0 := by linarith
    have hts : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h.symm)
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hts))

/-- Reparametrizing an injective path `γ` by an endpoint-fixing continuous map `φ : I → I` yields
an injective path if and only if `φ` is injective. -/
theorem injective_reparam_iff {γ : Path x y} (hγ : Injective γ) {φ : I → I}
    (hφ : Continuous φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) :
    Injective (γ.reparam φ hφ hφ₀ hφ₁) ↔ Injective φ := by
  rw [Path.coe_reparam, hγ.of_comp_iff]

/-- Mapping an injective path `γ` along a map `f` continuous on `Set.range γ` produces an injective
path if and only if `f` is injective on `Set.range γ`. -/
theorem injective_map'_iff {γ : Path x y} (hγ : Injective γ) {f : X → Y}
    (hf : ContinuousOn f (range γ)) :
    Injective (γ.map' hf) ↔ InjOn f (range γ) := by
  rw [Path.map'_coe]
  constructor
  · rintro hinj _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    exact congrArg γ (hinj hst)
  · intro hfinj s t hst
    exact hγ (hfinj (mem_range_self s) (mem_range_self t) hst)

/-- If `γ` is injective and `f : X → Y` is continuous and injective on `Set.range γ`, then the
mapped path `γ.map' hf` is injective. -/
theorem injective_map'_of_injOn {γ : Path x y} (hγ : Injective γ) {f : X → Y}
    (hf : ContinuousOn f (range γ)) (hfinj : InjOn f (range γ)) :
    Injective (γ.map' hf) :=
  (injective_map'_iff hγ hf).mpr hfinj

/-- Post-composing a path with a continuous injection preserves and reflects injectivity. -/
theorem injective_map_iff_of_injective (γ : Path x y) {f : X → Y} (hf : Continuous f)
    (hfinj : Injective f) :
    Injective (γ.map hf) ↔ Injective γ := by
  rw [Path.map_coe, hfinj.of_comp_iff]

/-- If `γ` is injective and `f : X → Y` is a continuous injection, then `γ.map hf` is injective. -/
theorem injective_map_of_injective {γ : Path x y} (hγ : Injective γ) {f : X → Y}
    (hf : Continuous f) (hfinj : Injective f) :
    Injective (γ.map hf) :=
  (injective_map_iff_of_injective γ hf hfinj).mpr hγ

/-- Along an injective path `γ : Path x y`, a value `γ t` belongs to `{x, y}` if and only if
`t = 0` or `t = 1`. -/
theorem apply_mem_endpoints_iff {γ : Path x y} (hγ : Injective γ) (t : I) :
    γ t ∈ ({x, y} : Set X) ↔ t = 0 ∨ t = 1 := by
  have h0 : γ t = x ↔ t = 0 := (show γ t = x ↔ γ t = γ 0 by rw [γ.source]).trans hγ.eq_iff
  have h1 : γ t = y ↔ t = 1 := (show γ t = y ↔ γ t = γ 1 by rw [γ.target]).trans hγ.eq_iff
  rw [mem_insert_iff, mem_singleton_iff, h0, h1]

/-- Removing both endpoints from the range of an injective path leaves the image of `(0, 1)`. -/
theorem range_sdiff_endpoints_eq_image_Ioo {γ : Path x y} (hγ : Injective γ) :
    range γ \ {x, y} = γ '' Ioo (0 : I) 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, hnot⟩
    rw [apply_mem_endpoints_iff hγ, not_or] at hnot
    exact ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm hnot.1), lt_of_le_of_ne t.property.2 hnot.2⟩,
      rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_range_self t, ?_⟩
    rw [apply_mem_endpoints_iff hγ]
    rintro (rfl | rfl)
    · exact lt_irrefl (0 : I) ht.1
    · exact lt_irrefl (1 : I) ht.2

end Injective

/-! ### Closed embeddings and range homeomorphisms in Hausdorff spaces -/

section RangeHomeomorph

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- In a Hausdorff space, every injective path `γ : Path x y` is a closed topological embedding of
the unit interval into `X`. -/
theorem isClosedEmbedding_of_injective {γ : Path x y} (hγ : Injective γ) :
    IsClosedEmbedding γ :=
  γ.continuous.isClosedEmbedding hγ

/-- The canonical homeomorphism `I ≃ₜ Set.range γ` induced by an injective path `γ` in a Hausdorff
space. -/
noncomputable def rangeHomeomorph (γ : Path x y) (hγ : Injective γ) : I ≃ₜ range γ :=
  (γ.isClosedEmbedding_of_injective hγ).isEmbedding.toHomeomorph

/-- Explicit unfolding of `Path.rangeHomeomorph`. -/
theorem rangeHomeomorph_def (γ : Path x y) (hγ : Injective γ) :
    γ.rangeHomeomorph hγ = (γ.isClosedEmbedding_of_injective hγ).isEmbedding.toHomeomorph :=
  (rfl)

/-- Coercing `γ.rangeHomeomorph hγ t` to `X` recovers `γ t`. -/
@[simp, grind =]
theorem coe_rangeHomeomorph_apply (γ : Path x y) (hγ : Injective γ) (t : I) :
    ((γ.rangeHomeomorph hγ t : range γ) : X) = γ t :=
  (rfl)

/-- Subtype-valued evaluation of `Path.rangeHomeomorph` at `t : I`. -/
theorem rangeHomeomorph_apply (γ : Path x y) (hγ : Injective γ) (t : I) :
    γ.rangeHomeomorph hγ t = ⟨γ t, mem_range_self t⟩ :=
  (rfl)

/-- The inverse of `γ.rangeHomeomorph hγ` sends `⟨γ t, ht⟩` back to `t`. -/
@[simp]
theorem rangeHomeomorph_symm_apply_coe (γ : Path x y) (hγ : Injective γ) (t : I)
    (ht : γ t ∈ range γ) :
    (γ.rangeHomeomorph hγ).symm ⟨γ t, ht⟩ = t :=
  (γ.rangeHomeomorph hγ).injective (Subtype.ext (by simp))

/-- Evaluating `γ` at `(γ.rangeHomeomorph hγ).symm z` recovers the underlying point `(z : X)`. -/
@[simp]
theorem apply_rangeHomeomorph_symm (γ : Path x y) (hγ : Injective γ) (z : range γ) :
    γ ((γ.rangeHomeomorph hγ).symm z) = (z : X) := by
  change ((γ.rangeHomeomorph hγ ((γ.rangeHomeomorph hγ).symm z) : range γ) : X) = (z : X)
  rw [Homeomorph.apply_symm_apply]

/-- The range homeomorphism sends `0` to the source endpoint `x`. -/
theorem rangeHomeomorph_zero (γ : Path x y) (hγ : Injective γ) :
    γ.rangeHomeomorph hγ 0 = ⟨x, γ.source_mem_range⟩ :=
  Subtype.ext (by simp)

/-- The range homeomorphism sends `1` to the target endpoint `y`. -/
theorem rangeHomeomorph_one (γ : Path x y) (hγ : Injective γ) :
    γ.rangeHomeomorph hγ 1 = ⟨y, γ.target_mem_range⟩ :=
  Subtype.ext (by simp)

/-- The inverse of `γ.rangeHomeomorph hγ` sends the source endpoint `x` to `0`. -/
@[simp]
theorem rangeHomeomorph_symm_source (γ : Path x y) (hγ : Injective γ) (hx : x ∈ range γ) :
    (γ.rangeHomeomorph hγ).symm ⟨x, hx⟩ = 0 := by
  have hx' : (⟨x, hx⟩ : range γ) = ⟨γ 0, mem_range_self 0⟩ := Subtype.ext γ.source.symm
  rw [hx', rangeHomeomorph_symm_apply_coe]

/-- The inverse of `γ.rangeHomeomorph hγ` sends the target endpoint `y` to `1`. -/
@[simp]
theorem rangeHomeomorph_symm_target (γ : Path x y) (hγ : Injective γ) (hy : y ∈ range γ) :
    (γ.rangeHomeomorph hγ).symm ⟨y, hy⟩ = 1 := by
  have hy' : (⟨y, hy⟩ : range γ) = ⟨γ 1, mem_range_self 1⟩ := Subtype.ext γ.target.symm
  rw [hy', rangeHomeomorph_symm_apply_coe]

end RangeHomeomorph

/-! ### Cut-point characterization of arc endpoints -/

section PuncturePieces

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Puncturing the range of an injective path `γ` at `γ t` decomposes `Set.range γ \ {γ t}` into
the images of `[0, t)` and `(t, 1]`. -/
theorem range_sdiff_singleton_eq_union {γ : Path x y} (hγ : Injective γ) (t : I) :
    range γ \ {γ t} = γ '' Iio t ∪ γ '' Ioi t := by
  ext z
  simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_union, mem_image, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨⟨s, rfl⟩, hne⟩
    have hst : s ≠ t := fun h ↦ hne (congrArg γ h)
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · exact Or.inl ⟨s, hlt, rfl⟩
    · exact Or.inr ⟨s, hgt, rfl⟩
  · rintro (⟨s, hlt, rfl⟩ | ⟨s, hgt, rfl⟩)
    · exact ⟨⟨s, rfl⟩, fun h ↦ hlt.ne (hγ h)⟩
    · exact ⟨⟨s, rfl⟩, fun h ↦ hgt.ne' (hγ h)⟩

/-- For an injective path `γ`, the lower and upper half-open parameter images `γ '' [0, t)` and
`γ '' (t, 1]` are disjoint. -/
theorem disjoint_image_Iio_image_Ioi {γ : Path x y} (hγ : Injective γ) (t : I) :
    Disjoint (γ '' Iio t) (γ '' Ioi t) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
  exact lt_asymm hs₁ (hγ heq ▸ hs₂)

/-- For `0 < t`, the prefix half-open image `γ '' [0, t)` is connected. -/
theorem isConnected_image_Iio_of_pos (γ : Path x y) {t : I} (ht : 0 < t) :
    IsConnected (γ '' Iio t) :=
  ⟨⟨γ 0, mem_image_of_mem γ ht⟩, isPreconnected_Iio.image γ γ.continuous.continuousOn⟩

/-- For `t < 1`, the suffix half-open image `γ '' (t, 1]` is connected. -/
theorem isConnected_image_Ioi_of_lt_one (γ : Path x y) {t : I} (ht : t < 1) :
    IsConnected (γ '' Ioi t) :=
  ⟨⟨γ 1, mem_image_of_mem γ ht⟩, isPreconnected_Ioi.image γ γ.continuous.continuousOn⟩

/-- Removing the source endpoint `x` from the range of an injective path `γ : Path x y` leaves
`γ '' (0, 1]`. -/
theorem range_sdiff_source_eq_image_Ioi {γ : Path x y} (hγ : Injective γ) :
    range γ \ {x} = γ '' Ioi (0 : I) := by
  have h0 : Iio (0 : I) = ∅ := eq_empty_of_forall_notMem fun s (hs : s < 0) ↦
    not_lt_of_ge (unitInterval.nonneg s) hs
  have hx : ({x} : Set X) = {γ 0} := by rw [γ.source]
  rw [hx, range_sdiff_singleton_eq_union hγ 0, h0, image_empty, empty_union]

/-- Removing the target endpoint `y` from the range of an injective path `γ : Path x y` leaves
`γ '' [0, 1)`. -/
theorem range_sdiff_target_eq_image_Iio {γ : Path x y} (hγ : Injective γ) :
    range γ \ {y} = γ '' Iio (1 : I) := by
  have h1 : Ioi (1 : I) = ∅ := eq_empty_of_forall_notMem fun s (hs : 1 < s) ↦
    not_lt_of_ge (unitInterval.le_one s) hs
  have hy : ({y} : Set X) = {γ 1} := by rw [γ.target]
  rw [hy, range_sdiff_singleton_eq_union hγ 1, h1, image_empty, union_empty]

/-- Puncturing the range of an injective path at its source endpoint leaves a connected set. -/
theorem isConnected_range_sdiff_source {γ : Path x y} (hγ : Injective γ) :
    IsConnected (range γ \ {x}) := by
  rw [range_sdiff_source_eq_image_Ioi hγ]
  exact γ.isConnected_image_Ioi_of_lt_one zero_lt_one

/-- Puncturing the range of an injective path at its target endpoint leaves a connected set. -/
theorem isConnected_range_sdiff_target {γ : Path x y} (hγ : Injective γ) :
    IsConnected (range γ \ {y}) := by
  rw [range_sdiff_target_eq_image_Iio hγ]
  exact γ.isConnected_image_Iio_of_pos zero_lt_one

end PuncturePieces

section CutPoints

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- In a Hausdorff space, the prefix piece `γ '' [0, t)` is open in the subspace
`↥(Set.range γ \ {γ t})`. -/
theorem isOpen_preimage_image_Iio_range_sdiff {γ : Path x y} (hγ : Injective γ) (t : I) :
    IsOpen (((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Iio t)) := by
  let h := γ.rangeHomeomorph hγ
  have hpre : ((↑) : range γ → X) ⁻¹' (γ '' Iio t) = h.symm ⁻¹' Iio t := by
    ext z
    constructor
    · rintro ⟨s, hs, hsz⟩
      have hsymm : h.symm z = s := by
        have hz : z = ⟨γ s, mem_range_self s⟩ := Subtype.ext hsz.symm
        rw [hz, rangeHomeomorph_symm_apply_coe]
      change h.symm z ∈ Iio t
      rwa [hsymm]
    · intro hs
      exact ⟨h.symm z, hs, γ.apply_rangeHomeomorph_symm hγ z⟩
  have hopen_range : IsOpen (((↑) : range γ → X) ⁻¹' (γ '' Iio t)) := by
    rw [hpre]
    exact isOpen_Iio.preimage h.symm.continuous
  exact hopen_range.preimage (continuous_inclusion sdiff_subset)

/-- In a Hausdorff space, the suffix piece `γ '' (t, 1]` is open in the subspace
`↥(Set.range γ \ {γ t})`. -/
theorem isOpen_preimage_image_Ioi_range_sdiff {γ : Path x y} (hγ : Injective γ) (t : I) :
    IsOpen (((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Ioi t)) := by
  have hsymm : γ '' Ioi t = γ.symm '' Iio (σ t) := by
    ext z
    simp only [mem_image, Path.symm_apply]
    constructor
    · rintro ⟨s, hts, rfl⟩
      exact ⟨σ s, unitInterval.strictAnti_symm hts, by simp⟩
    · rintro ⟨s, hst, rfl⟩
      exact ⟨σ s, by simpa using unitInterval.strictAnti_symm hst, rfl⟩
  have hsub : range γ \ {γ t} = range γ.symm \ {γ.symm (σ t)} := by
    simp [Path.symm_range, Path.symm_apply]
  let e : ↥(range γ \ {γ t}) ≃ₜ ↥(range γ.symm \ {γ.symm (σ t)}) := Homeomorph.setCongr hsub
  have heq : ((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Ioi t) =
      e ⁻¹' (((↑) : ↥(range γ.symm \ {γ.symm (σ t)}) → X) ⁻¹' (γ.symm '' Iio (σ t))) := by
    ext p
    change (p : X) ∈ γ '' Ioi t ↔ (e p : X) ∈ γ.symm '' Iio (σ t)
    have hp : (e p : X) = (p : X) := rfl
    rw [hp, hsymm]
  rw [heq]
  exact (isOpen_preimage_image_Iio_range_sdiff (injective_symm_iff.mpr hγ) (σ t)).preimage
    e.continuous

/-- In a Hausdorff space, the prefix piece `γ '' [0, t)` is clopen in the punctured subspace
`↥(Set.range γ \ {γ t})`. -/
theorem isClopen_preimage_image_Iio_range_sdiff {γ : Path x y} (hγ : Injective γ) (t : I) :
    IsClopen (((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Iio t)) := by
  refine ⟨?_, isOpen_preimage_image_Iio_range_sdiff hγ t⟩
  rw [← isOpen_compl_iff]
  have hcompl : (((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Iio t))ᶜ =
      ((↑) : ↥(range γ \ {γ t}) → X) ⁻¹' (γ '' Ioi t) := by
    ext ⟨z, hz⟩
    have hunion := range_sdiff_singleton_eq_union hγ t
    have hdisj := disjoint_left.mp (disjoint_image_Iio_image_Ioi hγ t)
    simp only [mem_compl_iff, mem_preimage]
    constructor
    · intro hnot
      rcases (hunion ▸ hz : z ∈ γ '' Iio t ∪ γ '' Ioi t) with h1 | h2
      · exact (hnot h1).elim
      · exact h2
    · exact fun h2 h1 ↦ hdisj h1 h2
  rw [hcompl]
  exact isOpen_preimage_image_Ioi_range_sdiff hγ t

/-- For an interior parameter `t ∈ (0, 1)` of an injective path `γ : Path x y` in a Hausdorff
space, the connected component of `x` inside `Set.range γ \ {γ t}` is `γ '' [0, t)`. -/
theorem connectedComponentIn_source_eq_image_Iio_of_mem_Ioo {γ : Path x y} (hγ : Injective γ)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    connectedComponentIn (range γ \ {γ t}) x = γ '' Iio t := by
  have hx_mem : x ∈ γ '' Iio t := ⟨0, ht.1, γ.source⟩
  have hsub : γ '' Iio t ⊆ range γ \ {γ t} := by
    rw [range_sdiff_singleton_eq_union hγ t]
    exact subset_union_left
  refine Subset.antisymm ?_
    ((γ.isConnected_image_Iio_of_pos ht.1).isPreconnected.subset_connectedComponentIn hx_mem hsub)
  intro z hz
  have hxS : x ∈ range γ \ {γ t} := hsub hx_mem
  rw [connectedComponentIn_eq_image hxS] at hz
  rcases hz with ⟨w, hw, rfl⟩
  have hsub_clopen := (isClopen_preimage_image_Iio_range_sdiff hγ t).connectedComponent_subset
    (show (⟨x, hxS⟩ : ↥(range γ \ {γ t})) ∈ ((↑) ⁻¹' (γ '' Iio t)) from hx_mem)
  exact hsub_clopen hw

/-- For an interior parameter `t ∈ (0, 1)` of an injective path `γ : Path x y` in a Hausdorff
space, the connected component of `y` inside `Set.range γ \ {γ t}` is `γ '' (t, 1]`. -/
theorem connectedComponentIn_target_eq_image_Ioi_of_mem_Ioo {γ : Path x y} (hγ : Injective γ)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    connectedComponentIn (range γ \ {γ t}) y = γ '' Ioi t := by
  have hσt : σ t ∈ Ioo (0 : I) 1 :=
    ⟨by simpa using unitInterval.strictAnti_symm ht.2,
      by simpa using unitInterval.strictAnti_symm ht.1⟩
  have h := connectedComponentIn_source_eq_image_Iio_of_mem_Ioo (injective_symm_iff.mpr hγ) hσt
  have hset : range γ.symm \ {γ.symm (σ t)} = range γ \ {γ t} := by
    simp [Path.symm_range, Path.symm_apply]
  have himg : γ.symm '' Iio (σ t) = γ '' Ioi t := by
    ext z
    simp only [mem_image, Path.symm_apply]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨σ s, by simpa using unitInterval.strictAnti_symm hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨σ s, unitInterval.strictAnti_symm hs, by simp⟩
  rwa [hset, himg] at h

/-- Removing an interior point `γ t` (`t ∈ (0, 1)`) of an injective path `γ : Path x y` in a
Hausdorff space places `x` and `y` in distinct connected components of `Set.range γ \ {γ t}`. -/
theorem connectedComponentIn_source_ne_target_of_mem_Ioo {γ : Path x y} (hγ : Injective γ)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    connectedComponentIn (range γ \ {γ t}) x ≠ connectedComponentIn (range γ \ {γ t}) y := by
  rw [connectedComponentIn_source_eq_image_Iio_of_mem_Ioo hγ ht,
    connectedComponentIn_target_eq_image_Ioi_of_mem_Ioo hγ ht]
  intro heq
  have hy : y ∈ γ '' Ioi t := ⟨1, ht.2, γ.target⟩
  exact disjoint_left.mp (disjoint_image_Iio_image_Ioi hγ t) (heq.symm ▸ hy) hy

/-- Removing an interior point `γ t` (`t ∈ (0, 1)`) from the range of an injective path in a
Hausdorff space destroys preconnectedness. -/
theorem not_isPreconnected_range_sdiff_of_mem_Ioo {γ : Path x y} (hγ : Injective γ)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    ¬ IsPreconnected (range γ \ {γ t}) := by
  intro hpre
  have hx : x ∈ range γ \ {γ t} := by
    rw [range_sdiff_singleton_eq_union hγ t]
    exact Or.inl ⟨0, ht.1, γ.source⟩
  have hy : y ∈ range γ \ {γ t} := by
    rw [range_sdiff_singleton_eq_union hγ t]
    exact Or.inr ⟨1, ht.2, γ.target⟩
  exact connectedComponentIn_source_ne_target_of_mem_Ioo hγ ht
    ((hpre.connectedComponentIn hx).trans (hpre.connectedComponentIn hy).symm)

/-- **Cut-point characterization of arc endpoints (`IsPreconnected` form).** For any point `z` on
the range of an injective path `γ : Path x y` in a Hausdorff space, `Set.range γ \ {z}` is
preconnected if and only if `z` is one of the endpoints `x` or `y`. -/
theorem isPreconnected_range_sdiff_singleton_iff {γ : Path x y} (hγ : Injective γ)
    {z : X} (hz : z ∈ range γ) :
    IsPreconnected (range γ \ {z}) ↔ z = x ∨ z = y := by
  obtain ⟨t, rfl⟩ := hz
  constructor
  · intro hpre
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · exact Or.inl γ.source
    · exact Or.inr γ.target
    · exact (not_isPreconnected_range_sdiff_of_mem_Ioo hγ ht hpre).elim
  · rintro (hx | hy)
    · rw [hx]
      exact (isConnected_range_sdiff_source hγ).isPreconnected
    · rw [hy]
      exact (isConnected_range_sdiff_target hγ).isPreconnected

/-- **Cut-point characterization of arc endpoints (`IsConnected` form).** For any point `z` on the
range of an injective path `γ : Path x y` in a Hausdorff space, `Set.range γ \ {z}` is connected
if and only if `z` is one of the endpoints `x` or `y`. -/
theorem isConnected_range_sdiff_singleton_iff {γ : Path x y} (hγ : Injective γ)
    {z : X} (hz : z ∈ range γ) :
    IsConnected (range γ \ {z}) ↔ z = x ∨ z = y := by
  constructor
  · exact fun hc ↦ (isPreconnected_range_sdiff_singleton_iff hγ hz).mp hc.isPreconnected
  · rintro (rfl | rfl)
    · exact isConnected_range_sdiff_source hγ
    · exact isConnected_range_sdiff_target hγ

end CutPoints

/-! ### Topological invariance of arc endpoints and monotone reparametrization rigidity -/

section EndpointRigidity

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- **Topological invariance of arc endpoints.** Any homeomorphism
`e : Set.range γ₁ ≃ₜ Set.range γ₂` between the traces of two injective paths in Hausdorff spaces
carries the endpoint pair `{x₁, y₁}` onto `{x₂, y₂}`. -/
theorem mem_endpoints_iff_of_homeomorph_range {x₁ y₁ : X} {x₂ y₂ : Y}
    {γ₁ : Path x₁ y₁} {γ₂ : Path x₂ y₂}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂)
    (e : range γ₁ ≃ₜ range γ₂) (z : range γ₁) :
    (z : X) ∈ ({x₁, y₁} : Set X) ↔ (e z : Y) ∈ ({x₂, y₂} : Set Y) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  rw [← isPreconnected_range_sdiff_singleton_iff hγ₁ z.property,
    ← isPreconnected_range_sdiff_singleton_iff hγ₂ (e z).property]
  have himg₁ : ((↑) : range γ₁ → X) '' ({z}ᶜ : Set (range γ₁)) = range γ₁ \ {(z : X)} := by
    ext p
    constructor
    · rintro ⟨q, hqz, rfl⟩
      exact ⟨q.property, fun h ↦ hqz (Subtype.ext h)⟩
    · rintro ⟨hp, hpz⟩
      exact ⟨⟨p, hp⟩, fun h ↦ hpz (congrArg Subtype.val h), rfl⟩
  have himg₂ : ((↑) : range γ₂ → Y) '' ({e z}ᶜ : Set (range γ₂)) = range γ₂ \ {(e z : Y)} := by
    ext p
    constructor
    · rintro ⟨q, hqz, rfl⟩
      exact ⟨q.property, fun h ↦ hqz (Subtype.ext h)⟩
    · rintro ⟨hp, hpz⟩
      exact ⟨⟨p, hp⟩, fun h ↦ hpz (congrArg Subtype.val h), rfl⟩
  have he : e '' ({z}ᶜ : Set (range γ₁)) = ({e z}ᶜ : Set (range γ₂)) := by
    ext w
    constructor
    · rintro ⟨q, hqz, rfl⟩
      exact fun h ↦ hqz (e.injective h)
    · intro hw
      refine ⟨e.symm w, fun h ↦ hw ?_, Homeomorph.apply_symm_apply e w⟩
      rw [mem_singleton_iff] at h ⊢
      rw [← h, Homeomorph.apply_symm_apply]
  rw [← himg₁, ← himg₂, IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
    IsEmbedding.subtypeVal.isInducing.isPreconnected_image, ← he, e.isInducing.isPreconnected_image]

/-- Two injective paths in a Hausdorff space with equal ranges have equal unordered endpoint
sets. -/
theorem endpoints_eq_of_range_eq {x₁ y₁ x₂ y₂ : X} {γ₁ : Path x₁ y₁} {γ₂ : Path x₂ y₂}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    ({x₁, y₁} : Set X) = {x₂, y₂} := by
  let e : range γ₁ ≃ₜ range γ₂ := Homeomorph.setCongr hrange
  ext p
  constructor
  · intro hp
    have hp_range : p ∈ range γ₁ := by
      rcases hp with rfl | rfl
      · exact γ₁.source_mem_range
      · exact γ₁.target_mem_range
    exact (mem_endpoints_iff_of_homeomorph_range hγ₁ hγ₂ e ⟨p, hp_range⟩).mp hp
  · intro hp
    have hp_range : p ∈ range γ₁ := by
      rw [hrange]
      rcases hp with rfl | rfl
      · exact γ₂.source_mem_range
      · exact γ₂.target_mem_range
    exact (mem_endpoints_iff_of_homeomorph_range hγ₁ hγ₂ e ⟨p, hp_range⟩).mpr hp

/-- Two injective paths in a Hausdorff space with equal ranges either share both endpoints in the
same order or share them in reversed order. -/
theorem endpoints_eq_or_swap_of_range_eq {x₁ y₁ x₂ y₂ : X} {γ₁ : Path x₁ y₁} {γ₂ : Path x₂ y₂}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  have hset := endpoints_eq_of_range_eq hγ₁ hγ₂ hrange
  have hne₁ : x₁ ≠ y₁ := source_ne_target_of_injective hγ₁
  have hx₁ : x₁ = x₂ ∨ x₁ = y₂ := by
    simpa only [mem_insert_iff, mem_singleton_iff] using
      (hset ▸ (mem_insert x₁ {y₁}) : x₁ ∈ ({x₂, y₂} : Set X))
  have hy₁ : y₁ = x₂ ∨ y₁ = y₂ := by
    simpa only [mem_insert_iff, mem_singleton_iff] using
      (hset ▸ (mem_insert_of_mem x₁ (mem_singleton y₁)) : y₁ ∈ ({x₂, y₂} : Set X))
  rcases hx₁ with rfl | rfl <;> rcases hy₁ with h1 | h2
  · exact (hne₁ h1.symm).elim
  · exact Or.inl ⟨rfl, h2⟩
  · exact Or.inr ⟨rfl, h1⟩
  · exact (hne₁ h2.symm).elim

end EndpointRigidity

section ReparamRigidity

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- The unique reparametrization homeomorphism `I ≃ₜ I` carrying an injective path `γ₁` onto
another injective path `γ₂` with the same endpoints and the same range in a Hausdorff space, given
by `(γ₁.rangeHomeomorph hγ₁)⁻¹ ∘ (γ₂.rangeHomeomorph hγ₂)`. -/
noncomputable def arcReparamHomeomorph {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) : I ≃ₜ I :=
  ((γ₂.rangeHomeomorph hγ₂).trans (Homeomorph.setCongr hrange.symm)).trans
    (γ₁.rangeHomeomorph hγ₁).symm

/-- Explicit unfolding of `Path.arcReparamHomeomorph`. -/
theorem arcReparamHomeomorph_def {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    arcReparamHomeomorph hγ₁ hγ₂ hrange =
      ((γ₂.rangeHomeomorph hγ₂).trans (Homeomorph.setCongr hrange.symm)).trans
        (γ₁.rangeHomeomorph hγ₁).symm :=
  (rfl)

/-- Evaluating `γ₁` at `arcReparamHomeomorph hγ₁ hγ₂ hrange t` equals `γ₂ t`. -/
@[simp, grind =]
theorem apply_arcReparamHomeomorph {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) (t : I) :
    γ₁ (arcReparamHomeomorph hγ₁ hγ₂ hrange t) = γ₂ t := by
  rw [arcReparamHomeomorph_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
    apply_rangeHomeomorph_symm]
  exact coe_rangeHomeomorph_apply γ₂ hγ₂ t

/-- Composing `γ₁` with `Path.arcReparamHomeomorph` yields `γ₂` as a map on `I`. -/
theorem comp_arcReparamHomeomorph {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    γ₁ ∘ arcReparamHomeomorph hγ₁ hγ₂ hrange = ⇑γ₂ :=
  funext (apply_arcReparamHomeomorph hγ₁ hγ₂ hrange)

/-- `Path.arcReparamHomeomorph` fixes `0`. -/
@[simp]
theorem arcReparamHomeomorph_zero {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    arcReparamHomeomorph hγ₁ hγ₂ hrange 0 = 0 :=
  hγ₁ (by rw [apply_arcReparamHomeomorph, γ₂.source, γ₁.source])

/-- `Path.arcReparamHomeomorph` fixes `1`. -/
@[simp]
theorem arcReparamHomeomorph_one {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    arcReparamHomeomorph hγ₁ hγ₂ hrange 1 = 1 :=
  hγ₁ (by rw [apply_arcReparamHomeomorph, γ₂.target, γ₁.target])

/-- The arc reparametrization homeomorphism from an injective path to itself is
`Homeomorph.refl I`. -/
@[simp]
theorem arcReparamHomeomorph_refl {γ : Path x y} (hγ : Injective γ) :
    arcReparamHomeomorph hγ hγ rfl = Homeomorph.refl I := by
  ext t
  exact congrArg Subtype.val (hγ (by simp))

/-- Inverting `arcReparamHomeomorph hγ₁ hγ₂ hrange` yields
`arcReparamHomeomorph hγ₂ hγ₁ hrange.symm`. -/
@[simp]
theorem arcReparamHomeomorph_symm {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    (arcReparamHomeomorph hγ₁ hγ₂ hrange).symm = arcReparamHomeomorph hγ₂ hγ₁ hrange.symm := by
  ext t
  refine congrArg Subtype.val (hγ₂ ?_)
  have h1 :=
    apply_arcReparamHomeomorph hγ₁ hγ₂ hrange ((arcReparamHomeomorph hγ₁ hγ₂ hrange).symm t)
  rw [Homeomorph.apply_symm_apply] at h1
  rw [apply_arcReparamHomeomorph, h1]

/-- Any reparametrization homeomorphism between two injective paths sharing endpoints `x, y` and
range in a Hausdorff space is strictly increasing on `I`. -/
theorem strictMono_arcReparamHomeomorph {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    StrictMono (arcReparamHomeomorph hγ₁ hγ₂ hrange) := by
  let φ := arcReparamHomeomorph hγ₁ hγ₂ hrange
  have hle : φ ⊥ ≤ φ ⊤ := by
    change φ 0 ≤ φ 1
    simp [φ]
  exact φ.continuous.strictMono_of_inj_boundedOrder hle φ.injective

/-- Any map `φ : I → I` satisfying `⇑γ₂ = γ₁ ∘ φ` for injective paths `γ₁, γ₂ : Path x y` with
equal ranges coincides with `arcReparamHomeomorph hγ₁ hγ₂ hrange`. -/
theorem eq_arcReparamHomeomorph_of_comp_eq {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂)
    {φ : I → I} (hφ : ⇑γ₂ = γ₁ ∘ φ) :
    φ = ⇑(arcReparamHomeomorph hγ₁ hγ₂ hrange) := by
  funext t
  apply hγ₁
  rw [apply_arcReparamHomeomorph]
  exact (congrFun hφ t).symm

/-- For two injective paths `γ₁, γ₂ : Path x y` in a Hausdorff space with
`Set.range γ₁ = Set.range γ₂`, there exists a unique map `φ : I → I` such that `⇑γ₂ = γ₁ ∘ φ`. -/
theorem existsUnique_reparam_of_range_eq {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    ∃! φ : I → I, ⇑γ₂ = γ₁ ∘ φ :=
  ⟨arcReparamHomeomorph hγ₁ hγ₂ hrange, (comp_arcReparamHomeomorph hγ₁ hγ₂ hrange).symm,
    fun _ hφ ↦ eq_arcReparamHomeomorph_of_comp_eq hγ₁ hγ₂ hrange hφ⟩

/-- Reparametrizing `γ₁` by `arcReparamHomeomorph hγ₁ hγ₂ hrange` recovers `γ₂` as a bundled
`Path x y`. -/
theorem reparam_arcReparamHomeomorph {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    γ₁.reparam (arcReparamHomeomorph hγ₁ hγ₂ hrange)
      (arcReparamHomeomorph hγ₁ hγ₂ hrange).continuous
      (arcReparamHomeomorph_zero hγ₁ hγ₂ hrange)
      (arcReparamHomeomorph_one hγ₁ hγ₂ hrange) = γ₂ := by
  ext t
  simp

/-- Two injective paths `γ₁, γ₂ : Path x y` in a Hausdorff space with `Set.range γ₁ = Set.range γ₂`
are path-homotopic relative to `{0, 1}`. -/
theorem homotopic_of_injective_of_range_eq {γ₁ γ₂ : Path x y}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    γ₁.Homotopic γ₂ := by
  rw [← reparam_arcReparamHomeomorph hγ₁ hγ₂ hrange]
  exact ⟨Path.Homotopy.reparam γ₁ _ _ _ _⟩

/-- Two oppositely oriented injective paths `γ₁ : Path x y` and `γ₂ : Path y x` in a Hausdorff
space with `Set.range γ₁ = Set.range γ₂` satisfy `γ₁.Homotopic γ₂.symm`. -/
theorem homotopic_symm_of_injective_of_range_eq {γ₁ : Path x y} {γ₂ : Path y x}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hrange : range γ₁ = range γ₂) :
    γ₁.Homotopic γ₂.symm :=
  homotopic_of_injective_of_range_eq hγ₁ (injective_symm_iff.mpr hγ₂)
    (hrange.trans γ₂.symm_range.symm)

end ReparamRigidity

end Path

/-! ### Open-interval curves, arc injectivity, and Jordan-curve closures -/

namespace TauCeti.Path

section OpenIntervalGeneral

variable {X : Type*} [TopologicalSpace X] {a b : ℝ} {u v : X} {g : ℝ → X}

/-- If `g : ℝ → X` is continuous and injective on `Set.Ioo a b` (`a < b`) and converges to `u` at
`a⁺` and `v` at `b⁻` with neither `u` nor `v` belonging to `g '' Set.Ioo a b`, then the canonical
endpoint-extended path `TauCeti.Path.ofContinuousOnIoo` repeats values at most at `{0, 1}`. -/
theorem eq_or_eq_endpoints_ofContinuousOnIoo (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v))
    (hu_notMem : u ∉ g '' Ioo a b) (hv_notMem : v ∉ g '' Ioo a b)
    ⦃s t : I⦄
    (hst : _root_.Path.ofContinuousOnIoo hab hg hu hv s =
      _root_.Path.ofContinuousOnIoo hab hg hu hv t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  let γ := _root_.Path.ofContinuousOnIoo hab hg hu hv
  have hline_mem : ∀ r ∈ Ioo (0 : I) 1, AffineMap.lineMap a b (r : ℝ) ∈ Ioo a b := by
    intro r hr
    rw [← openSegment_eq_Ioo hab]
    exact lineMap_mem_openSegment ℝ a b (by simpa using hr)
  have hmem : ∀ r ∈ Ioo (0 : I) 1, γ r ∈ g '' Ioo a b := by
    intro r hr
    dsimp only [γ]
    rw [_root_.Path.ofContinuousOnIoo_apply_of_mem_Ioo hab hg hu hv hr]
    exact mem_image_of_mem g (hline_mem r hr)
  have hinj : ∀ r₁ ∈ Ioo (0 : I) 1, ∀ r₂ ∈ Ioo (0 : I) 1, γ r₁ = γ r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only [γ] at heq
    rw [_root_.Path.ofContinuousOnIoo_apply_of_mem_Ioo hab hg hu hv hr₁,
      _root_.Path.ofContinuousOnIoo_apply_of_mem_Ioo hab hg hu hv hr₂] at heq
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hab.ne
      (hginj (hline_mem r₁ hr₁) (hline_mem r₂ hr₂) heq))
  have htrich : ∀ r : I, r = 0 ∨ r = 1 ∨ r ∈ Ioo (0 : I) 1 := fun r ↦ by
    rcases eq_or_lt_of_le r.property.1 with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    · rcases eq_or_lt_of_le r.property.2 with h1 | h1
      · exact Or.inr (Or.inl (Subtype.ext h1))
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  change γ s = γ t at hst
  rcases htrich s with rfl | rfl | hs
  · rcases htrich t with rfl | rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact (hu_notMem (γ.source ▸ hst ▸ hmem t ht)).elim
  · rcases htrich t with rfl | rfl | ht
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact (hv_notMem (γ.target ▸ hst ▸ hmem t ht)).elim
  · rcases htrich t with rfl | rfl | ht
    · exact (hu_notMem (γ.source ▸ hst.symm ▸ hmem s hs)).elim
    · exact (hv_notMem (γ.target ▸ hst.symm ▸ hmem s hs)).elim
    · exact Or.inl (hinj s hs t ht hst)

/-- Under the hypotheses of `eq_or_eq_endpoints_ofContinuousOnIoo`, if the endpoint limits `u` and
`v` are distinct, then `TauCeti.Path.ofContinuousOnIoo` is globally injective on `I`. -/
theorem injective_ofContinuousOnIoo (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v))
    (hu_notMem : u ∉ g '' Ioo a b) (hv_notMem : v ∉ g '' Ioo a b) (huv : u ≠ v) :
    Injective (_root_.Path.ofContinuousOnIoo hab hg hu hv) := by
  intro s t hst
  rcases eq_or_eq_endpoints_ofContinuousOnIoo hab hg hginj hu hv hu_notMem hv_notMem hst with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (huv (by simpa using hst)).elim
  · exact (huv.symm (by simpa using hst)).elim

end OpenIntervalGeneral

section OpenIntervalHausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ} {g : ℝ → X}

/-- In a Hausdorff space, if `g : ℝ → X` is continuous and injective on `Set.Ioo a b` (`a < b`) and
converges to distinct limits `u ≠ v` at `a⁺` and `b⁻` outside `g '' Set.Ioo a b`, then the unit
interval `I` is canonically homeomorphic to `closure (g '' Set.Ioo a b)` via a homeomorphism
sending `0` to `u` and `1` to `v`. -/
noncomputable def closureImageIooHomeomorph {u v : X} (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v))
    (hu_notMem : u ∉ g '' Ioo a b) (hv_notMem : v ∉ g '' Ioo a b) (huv : u ≠ v) :
    I ≃ₜ closure (g '' Ioo a b) :=
  ((_root_.Path.ofContinuousOnIoo hab hg hu hv).rangeHomeomorph
    (injective_ofContinuousOnIoo hab hg hginj hu hv hu_notMem hv_notMem huv)).trans
    (Homeomorph.setCongr (_root_.Path.range_ofContinuousOnIoo hab hg hu hv))

/-- Explicit unfolding of `TauCeti.Path.closureImageIooHomeomorph`. -/
theorem closureImageIooHomeomorph_def {u v : X} (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v))
    (hu_notMem : u ∉ g '' Ioo a b) (hv_notMem : v ∉ g '' Ioo a b) (huv : u ≠ v) :
    closureImageIooHomeomorph hab hg hginj hu hv hu_notMem hv_notMem huv =
      ((_root_.Path.ofContinuousOnIoo hab hg hu hv).rangeHomeomorph
        (injective_ofContinuousOnIoo hab hg hginj hu hv hu_notMem hv_notMem huv)).trans
        (Homeomorph.setCongr (_root_.Path.range_ofContinuousOnIoo hab hg hu hv)) :=
  (rfl)

/-- Coercion of `TauCeti.Path.closureImageIooHomeomorph` to `X` coincides with
`TauCeti.Path.ofContinuousOnIoo`. -/
@[simp]
theorem coe_closureImageIooHomeomorph_apply {u v : X} (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 v))
    (hu_notMem : u ∉ g '' Ioo a b) (hv_notMem : v ∉ g '' Ioo a b) (huv : u ≠ v) (t : I) :
    ((closureImageIooHomeomorph hab hg hginj hu hv hu_notMem hv_notMem huv t :
      closure (g '' Ioo a b)) : X) = _root_.Path.ofContinuousOnIoo hab hg hu hv t :=
  (rfl)

/-- If `g : ℝ → X` is continuous and injective on `Set.Ioo a b` (`a < b`) in a Hausdorff space and
tends to the same point `u ∉ g '' Set.Ioo a b` at both `a⁺` and `b⁻`, then
`closure (g '' Set.Ioo a b)` is a Jordan curve. -/
theorem isJordanCurve_closure_image_Ioo {u : X} (hab : a < b)
    (hg : ContinuousOn g (Ioo a b)) (hginj : InjOn g (Ioo a b))
    (hu : Tendsto g (𝓝[>] a) (𝓝 u)) (hv : Tendsto g (𝓝[<] b) (𝓝 u))
    (hu_notMem : u ∉ g '' Ioo a b) :
    IsJordanCurve (closure (g '' Ioo a b)) := by
  rw [← _root_.Path.range_ofContinuousOnIoo hab hg hu hv]
  exact TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints
    (_root_.Path.ofContinuousOnIoo hab hg hu hv)
    (eq_or_eq_endpoints_ofContinuousOnIoo hab hg hginj hu hv hu_notMem hu_notMem)

end OpenIntervalHausdorff

end TauCeti.Path

/-! ### Nontrivial witnesses and sharpness on `ℝ` -/

namespace Path

/-- The standard injective linear arc `t ↦ (t : ℝ)` on `ℝ` from `0` to `1`. -/
def unitArcPath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtypeVal
  source' := rfl
  target' := rfl

/-- Pointwise evaluation of `Path.unitArcPath` at `t : I`. -/
@[simp, grind =]
theorem unitArcPath_apply (t : I) : unitArcPath t = (t : ℝ) :=
  (rfl)

/-- `Path.unitArcPath` is injective on `I`. -/
theorem injective_unitArcPath : Injective unitArcPath :=
  Subtype.val_injective

/-- The trace of `Path.unitArcPath` is the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
@[simp]
theorem range_unitArcPath : range unitArcPath = Icc (0 : ℝ) 1 :=
  Subtype.range_coe

/-- The injective quadratic arc `t ↦ (t : ℝ) ^ 2` on `ℝ` from `0` to `1`. -/
def quadArcPath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ) ^ 2
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Pointwise evaluation of `Path.quadArcPath` at `t : I`. -/
@[simp, grind =]
theorem quadArcPath_apply (t : I) : quadArcPath t = (t : ℝ) ^ 2 :=
  (rfl)

/-- `Path.quadArcPath` is injective on `I`. -/
theorem injective_quadArcPath : Injective quadArcPath := by
  intro s t hst
  exact Subtype.ext ((sq_eq_sq₀ s.property.1 t.property.1).mp hst)

/-- The trace of `Path.quadArcPath` is the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
@[simp]
theorem range_quadArcPath : range quadArcPath = Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    rw [quadArcPath_apply]
    exact ⟨sq_nonneg (t : ℝ), by nlinarith [t.property.1, t.property.2]⟩
  · intro r hr
    refine ⟨⟨Real.sqrt r, Real.sqrt_nonneg r, Real.sqrt_le_one.mpr hr.2⟩, ?_⟩
    rw [quadArcPath_apply]
    exact Real.sq_sqrt hr.1

/-- Positive nontrivial witness for `arcReparamHomeomorph`: `unitArcPath` and `quadArcPath` are
distinct injective paths on `ℝ` sharing endpoints `0, 1` and trace `[0, 1]`, hence related by a
unique strictly increasing homeomorphism of `I` and path-homotopic relative to `{0, 1}`. -/
theorem unitArcPath_ne_quadArcPath_and_homotopic :
    unitArcPath ≠ quadArcPath ∧
      range unitArcPath = range quadArcPath ∧
        unitArcPath.Homotopic quadArcPath := by
  refine ⟨?_, by rw [range_unitArcPath, range_quadArcPath],
    homotopic_of_injective_of_range_eq injective_unitArcPath injective_quadArcPath
      (by rw [range_unitArcPath, range_quadArcPath])⟩
  intro heq
  have hhalf := congrArg (fun p : Path (0 : ℝ) 1 ↦ p ⟨1 / 2, by norm_num⟩) heq
  norm_num [unitArcPath_apply, quadArcPath_apply] at hhalf

/-- The folded tent loop `t ↦ 1 - |2 * (t : ℝ) - 1|` on `ℝ` from `0` to `0`, which traces the same
interval `[0, 1]` as `unitArcPath` while collapsing both endpoints to `0`. -/
def tentLoopPath : Path (0 : ℝ) 0 where
  toFun t := 1 - |2 * (t : ℝ) - 1|
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Pointwise evaluation of `Path.tentLoopPath` at `t : I`. -/
@[simp, grind =]
theorem tentLoopPath_apply (t : I) : tentLoopPath t = 1 - |2 * (t : ℝ) - 1| :=
  (rfl)

/-- `Path.tentLoopPath` is not injective on `I`. -/
theorem not_injective_tentLoopPath : ¬ Injective tentLoopPath := by
  intro hinj
  exact zero_ne_one (hinj (tentLoopPath.source.trans tentLoopPath.target.symm))

/-- The trace of `Path.tentLoopPath` is the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
@[simp]
theorem range_tentLoopPath : range tentLoopPath = Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    rw [tentLoopPath_apply]
    have habs : |2 * (t : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * (t : ℝ) - 1)]⟩
  · intro r hr
    refine ⟨⟨r / 2, by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    simp only [tentLoopPath_apply]
    have hnonpos : 2 * (r / 2) - 1 ≤ 0 := by linarith [hr.2]
    rw [abs_of_nonpos hnonpos]
    ring

/-- **Sharpness of injectivity in `endpoints_eq_of_range_eq`.** On the nontrivial Hausdorff space
`ℝ`, the folded loop `tentLoopPath : Path 0 0` and the simple arc `unitArcPath : Path 0 1` have the
exact same range `[0, 1]`, yet their endpoint sets `{0}` and `{0, 1}` are distinct. -/
theorem exists_tentLoop_range_eq_unitArc_endpoints_ne :
    range tentLoopPath = range unitArcPath ∧
      Injective unitArcPath ∧
      ¬ Injective tentLoopPath ∧
      ({(0 : ℝ), 0} : Set ℝ) ≠ {(0 : ℝ), 1} := by
  refine ⟨by rw [range_tentLoopPath, range_unitArcPath], injective_unitArcPath,
    not_injective_tentLoopPath, ?_⟩
  intro hset
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ), 0} : Set ℝ) := hset.symm ▸ by simp
  norm_num at h1

end Path

end
