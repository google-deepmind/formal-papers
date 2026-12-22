module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Topology.Compactification.Basic

import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Straight Metric Spaces, Geodesic Rays, and Visual Compactification

Uniquely geodesic spaces, Busemann straight spaces, the compact-open space of geodesic rays from a
basepoint, and the visual compactification of proper straight metric spaces.

## Main declarations

- `Metric.IsUniquelyGeodesicSpace`, `Metric.IsStraightSpace`,
  `Metric.IsStraightSpace.existsUnique_isIsometricLine`, `Metric.IsStraightSpace.geodesicLine`,
  `Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq`,
  `Metric.instIsStraightSpaceOfStrictConvex`, `Metric.not_isUniquelyGeodesicSpace_l1Prod`,
  `Metric.isUniquelyGeodesicSpace_Icc_zero_one`, `Metric.not_isStraightSpace_Icc_zero_one`.
- `Metric.GeodesicRay`, `Metric.GeodesicRay.line`, `Metric.GeodesicRay.isIsometricRay_line`,
  `Metric.GeodesicRay.ext_line`, `Metric.GeodesicRay.ext_one`, `Metric.GeodesicRay.ofPoint`,
  `Metric.GeodesicRay.ofSphere`, `Metric.GeodesicRay.evalOneHomeomorph`,
  `Metric.continuous_line_eval`.
- `Metric.VisualCompactification`, `Metric.visualEmb`, `Metric.visualBoundaryEmb`,
  `Metric.isHausdorffCompactification_visualEmb`, `Metric.visualCompactification`,
  `Metric.isClosedEmbedding_visualBoundaryEmb`, `Metric.range_visualBoundaryEmb`,
  `Metric.visualBoundaryHomeomorph`, `Metric.tendsto_visualEmb_boundary_iff`,
  `Metric.tendsto_visualEmb_line`, `Metric.openConeSetoid`, `Metric.closedConeSetoid`,
  `Metric.visualOpenConeHomeomorph`, `Metric.visualClosedConeHomeomorph`.

## References

* Aitor Azemar, *A qualitative description of the horoboundary of the Teichm\"uller metric*,
  arXiv:2108.11698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Metric

/-! ### Uniquely geodesic spaces and Busemann straight spaces -/

/-- A geodesic metric space in which any two geodesic segments with the same endpoints agree on
$[0, 1]$. -/
class IsUniquelyGeodesicSpace (X : Type*) [MetricSpace X] : Prop
    extends TauCeti.IsGeodesicSpace X where
  /-- Any two geodesic segments with the same endpoints agree on $[0, 1]$. -/
  unique_geodesic : ∀ {x y : X} {γ₁ γ₂ : ℝ → X},
    TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
    ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t

/-- A Busemann straight space: a uniquely geodesic metric space in which every pair of distinct
points lies on a unique unit-speed bi-infinite isometric line passing through `x` at `0` and `y`
at `dist x y`. -/
class IsStraightSpace (X : Type*) [MetricSpace X] : Prop extends IsUniquelyGeodesicSpace X where
  /-- Every pair of distinct points extends to a bi-infinite isometric line. -/
  exists_isIsometricLine : ∀ {x y : X}, x ≠ y →
    ∃ γ : ℝ → X, IsIsometricLine γ ∧ γ 0 = x ∧ γ (dist x y) = y
  /-- The bi-infinite isometric line through two distinct points is unique. -/
  unique_isIsometricLine : ∀ {x y : X} {γ₁ γ₂ : ℝ → X}, x ≠ y →
    IsIsometricLine γ₁ → IsIsometricLine γ₂ →
    γ₁ 0 = x → γ₁ (dist x y) = y → γ₂ 0 = x → γ₂ (dist x y) = y → γ₁ = γ₂

section StraightBasic
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

/-- In a straight space, any two distinct points determine a unique bi-infinite isometric line. -/
theorem IsStraightSpace.existsUnique_isIsometricLine {x y : X} (hxy : x ≠ y) :
    ∃! γ : ℝ → X, IsIsometricLine γ ∧ γ 0 = x ∧ γ (dist x y) = y :=
  let ⟨γ, hγ, h0, hd⟩ := IsStraightSpace.exists_isIsometricLine hxy
  ⟨γ, ⟨hγ, h0, hd⟩, fun _ ⟨hγ', h0', hd'⟩ ↦
    IsStraightSpace.unique_isIsometricLine hxy hγ' hγ h0' hd' h0 hd⟩

/-- The unique bi-infinite isometric line through `x` at `0` and `y` at `dist x y`. -/
noncomputable def IsStraightSpace.geodesicLine (x y : X) (hxy : x ≠ y) : ℝ → X :=
  (IsStraightSpace.exists_isIsometricLine hxy).choose

/-- `IsStraightSpace.geodesicLine x y hxy` is an isometric line. -/
theorem IsStraightSpace.isIsometricLine_geodesicLine (x y : X) (hxy : x ≠ y) :
    IsIsometricLine (IsStraightSpace.geodesicLine x y hxy) :=
  (IsStraightSpace.exists_isIsometricLine hxy).choose_spec.1

@[simp] theorem IsStraightSpace.geodesicLine_zero (x y : X) (hxy : x ≠ y) :
    IsStraightSpace.geodesicLine x y hxy 0 = x :=
  (IsStraightSpace.exists_isIsometricLine hxy).choose_spec.2.1

@[simp] theorem IsStraightSpace.geodesicLine_dist (x y : X) (hxy : x ≠ y) :
    IsStraightSpace.geodesicLine x y hxy (dist x y) = y :=
  (IsStraightSpace.exists_isIsometricLine hxy).choose_spec.2.2

@[simp] theorem IsStraightSpace.dist_geodesicLine (x y : X) (hxy : x ≠ y) (s t : ℝ) :
    dist (IsStraightSpace.geodesicLine x y hxy s) (IsStraightSpace.geodesicLine x y hxy t) =
      |s - t| :=
  isIsometricLine_iff.mp (IsStraightSpace.isIsometricLine_geodesicLine x y hxy) s t

/-- Uniqueness characterization of `IsStraightSpace.geodesicLine`. -/
theorem IsStraightSpace.eq_geodesicLine {x y : X} (hxy : x ≠ y) {γ : ℝ → X}
    (hγ : IsIsometricLine γ) (h0 : γ 0 = x) (hd : γ (dist x y) = y) :
    γ = IsStraightSpace.geodesicLine x y hxy :=
  IsStraightSpace.unique_isIsometricLine hxy hγ
    (IsStraightSpace.isIsometricLine_geodesicLine x y hxy) h0 hd
    (IsStraightSpace.geodesicLine_zero x y hxy) (IsStraightSpace.geodesicLine_dist x y hxy)

/-- Two isometric lines in a straight space agreeing at two distinct parameters are equal. -/
theorem IsStraightSpace.isIsometricLine_unique_of_eq_of_eq {γ₁ γ₂ : ℝ → X} {s t : ℝ} (hst : s ≠ t)
    (hγ₁ : IsIsometricLine γ₁) (hγ₂ : IsIsometricLine γ₂)
    (hs : γ₁ s = γ₂ s) (ht : γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  wlog hlt : s < t generalizing s t
  · exact this hst.symm ht hs (lt_of_le_of_ne (not_lt.mp hlt) hst.symm)
  have hne : γ₁ s ≠ γ₁ t := fun heq ↦ by
    have hd := isIsometricLine_iff.mp hγ₁ s t; rw [heq, dist_self] at hd
    exact hst (sub_eq_zero.mp (abs_eq_zero.mp hd.symm))
  have hts : dist (γ₁ s) (γ₁ t) + s = t := by
    rw [isIsometricLine_iff.mp hγ₁ s t, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), sub_add_cancel]
  have hshift : ∀ {γ : ℝ → X}, IsIsometricLine γ → IsIsometricLine (fun u ↦ γ (u + s)) :=
    fun hγ ↦ isIsometricLine_iff.mpr fun u v ↦ by
      rw [isIsometricLine_iff.mp hγ (u + s) (v + s), add_sub_add_right_eq_sub]
  have heq := IsStraightSpace.unique_isIsometricLine hne (hshift hγ₁) (hshift hγ₂)
    (by simp) (by rw [hts]) (by simp [hs]) (by rw [hts, ht])
  funext r; simpa [sub_add_cancel] using congrFun heq (r - s)
end StraightBasic

/-! ### Concrete straight space instance and separation witnesses -/

/-- Every strictly convex real normed space is a Busemann straight space. -/
instance instIsStraightSpaceOfStrictConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] : IsStraightSpace E where
  unique_geodesic h₁ h₂ t ht := (h₁.eq_lineMap ht).trans (h₂.eq_lineMap ht).symm
  exists_isIsometricLine {x y} hxy := by
    set d : ℝ := dist x y; have hd : 0 < d := dist_pos.mpr hxy
    refine ⟨fun t ↦ x + (t / d) • (y - x), isIsometricLine_iff.mpr fun s t ↦ ?_, by simp,
      by simp [div_self hd.ne']⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← sub_div, abs_div, abs_of_pos hd, ← dist_eq_norm', div_mul_cancel₀ _ hd.ne']
  unique_isIsometricLine {x y γ₁ γ₂} hxy hγ₁ hγ₂ h₁0 h₁d h₂0 h₂d := by
    set d : ℝ := dist x y; have hd : 0 < d := dist_pos.mpr hxy
    have hform : ∀ {γ : ℝ → E}, IsIsometricLine γ → γ 0 = x → γ d = y →
        ∀ t : ℝ, γ t = x + (t / d) • (y - x) := fun {γ} hγ h0 hgd t ↦ by
      set a : ℝ := min 0 t; set b : ℝ := max d t
      have hab : 0 < b - a := by linarith [min_le_left 0 t, le_max_left d t]
      have hev : ∀ r, a ≤ r → r ≤ b → γ r = γ a + ((r - a) / (b - a)) • (γ b - γ a) :=
        fun r har hrb ↦ by
          have hlm : AffineMap.lineMap a b ((r - a) / (b - a)) = r := by
            rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
            field_simp [hab.ne']; ring
          have hseg := (hγ.isGeodesicSegment_comp_lineMap a b).eq_lineMap
            ⟨div_nonneg (sub_nonneg.mpr har) hab.le, (div_le_one hab).mpr (sub_le_sub_right hrb a)⟩
          rwa [hlm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at hseg
      have hdiff : ∀ r, a ≤ r → r ≤ b → γ r - x = (r / (b - a)) • (γ b - γ a) := fun r har hrb ↦ by
        rw [← h0, hev r har hrb, hev 0 (min_le_left 0 t) (by linarith [le_max_left d t]),
          add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      have hdd := hgd ▸ hdiff d (by linarith [min_le_left 0 t]) (le_max_left d t)
      have hdt := hdiff t (min_le_right 0 t) (le_max_right d t)
      exact eq_add_of_sub_eq' (by rw [hdd, hdt, smul_smul]; congr 1; field_simp [hd.ne', hab.ne'])
    funext t; rw [hform hγ₁ h₁0 h₁d t, hform hγ₂ h₂0 h₂d t]

/-- The $\ell^1$ plane `WithLp 1 (ℝ × ℝ)` is not uniquely geodesic. -/
theorem not_isUniquelyGeodesicSpace_l1Prod : ¬ IsUniquelyGeodesicSpace (WithLp 1 (ℝ × ℝ)) := by
  intro huniq
  let x : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 ((0 : ℝ), (0 : ℝ))
  let y : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 ((1 : ℝ), (1 : ℝ))
  have hxy : dist x y = 2 := by
    rw [WithLp.prod_dist_eq_add (by norm_num)]; norm_num [x, y, Real.dist_eq]
  let γ₂ : ℝ → WithLp 1 (ℝ × ℝ) := fun t ↦ WithLp.toLp 1 (min (2 * t) 1, max (2 * t - 1) 0)
  have hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y := by
    refine ⟨WithLp.ofLp_injective 1 (by norm_num [γ₂, x]),
      WithLp.ofLp_injective 1 (by norm_num [γ₂, y]), fun s hs t ht ↦ ?_⟩
    wlog h : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge h)
    have hsimp : dist (γ₂ s) (γ₂ t) =
        |min (2 * s) 1 - min (2 * t) 1| + |max (2 * s - 1) 0 - max (2 * t - 1) 0| := by
      rw [WithLp.prod_dist_eq_add (by norm_num)]; norm_num [γ₂, Real.dist_eq]
    have hsum : ∀ u : ℝ, min (2 * u) 1 + max (2 * u - 1) 0 = 2 * u := fun u ↦ by
      rcases le_total (2 * u) 1 with hu | hu
      · rw [min_eq_left hu, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hu, max_eq_left (by linarith)]; ring
    rw [hxy, hsimp, abs_of_nonpos (sub_nonpos.mpr (min_le_min_right (1 : ℝ) (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max_right (0 : ℝ) (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hsum s, hsum t]
  have hfst := congrArg (fun p : WithLp 1 (ℝ × ℝ) ↦ (WithLp.ofLp p).1)
    (huniq.unique_geodesic (TauCeti.isGeodesicSegment_lineMap x y) hγ₂ (1 / 2) (by norm_num))
  norm_num [γ₂, x, y, AffineMap.lineMap_apply_module] at hfst

/-- Every closed interval `Set.Icc a b` in `ℝ` is a uniquely geodesic metric space. -/
theorem isUniquelyGeodesicSpace_Icc {a b : ℝ} : IsUniquelyGeodesicSpace (Icc a b) where
  exists_isGeodesicSegment x y := by
    have hab : a ≤ b := x.property.1.trans x.property.2
    refine ⟨fun t ↦ projIcc a b hab (AffineMap.lineMap (x : ℝ) (y : ℝ) t),
      by simp [AffineMap.lineMap_apply_zero, projIcc_of_mem hab x.property],
      by simp [AffineMap.lineMap_apply_one, projIcc_of_mem hab y.property], fun s hs t ht ↦ ?_⟩
    rw [projIcc_of_mem hab ((convex_Icc a b).lineMap_mem x.property y.property hs),
      projIcc_of_mem hab ((convex_Icc a b).lineMap_mem x.property y.property ht),
      Subtype.dist_eq, Subtype.dist_eq, dist_lineMap_lineMap, Real.dist_eq]
  unique_geodesic h₁ h₂ t ht :=
    TauCeti.IsGeodesicSegment.eqOn_of_isometry
      (isometry_subtypeVal : Isometry (Subtype.val : Icc a b → ℝ)) h₁ h₂ ht

/-- The unit interval `Set.Icc (0 : ℝ) 1` is uniquely geodesic. -/
theorem isUniquelyGeodesicSpace_Icc_zero_one : IsUniquelyGeodesicSpace (Icc (0 : ℝ) 1) :=
  isUniquelyGeodesicSpace_Icc

/-- The unit interval `Set.Icc (0 : ℝ) 1` is not a Busemann straight space. -/
theorem not_isStraightSpace_Icc_zero_one : ¬ IsStraightSpace (Icc (0 : ℝ) 1) := fun hst ↦ by
  obtain ⟨γ, hγ, -, -⟩ := hst.exists_isIsometricLine (x := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (y := ⟨1, right_mem_Icc.mpr zero_le_one⟩) (fun h ↦ zero_ne_one (congrArg Subtype.val h))
  have h2 : dist (γ 0) (γ 2) = 2 := by simpa using isIsometricLine_iff.mp hγ 0 2
  have hle : dist (γ 0) (γ 2) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(γ 0).property.1, (γ 2).property.2], by linarith [(γ 0).property.2,
        (γ 2).property.1]⟩
  linarith

/-! ### Space of geodesic rays from a basepoint -/

section GeodesicRayDefs
variable {X : Type*} [MetricSpace X]

/-- Unit-speed geodesic rays in `X` starting at `b`, with the compact-open subtype topology from
`C(Set.Ici (0 : ℝ), X)`. -/
def GeodesicRay (b : X) : Type _ :=
  { γ : C(Ici (0 : ℝ), X) //
    γ ⟨0, le_rfl⟩ = b ∧ ∀ s t : Ici (0 : ℝ), dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| }

/-- Subtype topology on `Metric.GeodesicRay b`. -/
instance instTopologicalSpaceGeodesicRay (b : X) : TopologicalSpace (GeodesicRay b) :=
  instTopologicalSpaceSubtype

/-- `Metric.GeodesicRay b` is Hausdorff. -/
instance instT2SpaceGeodesicRay (b : X) : T2Space (GeodesicRay b) :=
  inferInstanceAs (T2Space (Subtype _))

/-- `FunLike` instance applying `γ : GeodesicRay b` to nonnegative times `t : Set.Ici (0 : ℝ)`. -/
instance instFunLikeGeodesicRay (b : X) : FunLike (GeodesicRay b) (Ici (0 : ℝ)) X where
  coe γ := γ.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

namespace GeodesicRay
variable {b : X}
/-- The underlying continuous map `C(Set.Ici (0 : ℝ), X)` of a geodesic ray. -/
def toContinuousMap (γ : GeodesicRay b) : C(Ici (0 : ℝ), X) := γ.val

theorem toContinuousMap_def (γ : GeodesicRay b) : γ.toContinuousMap = γ.val := rfl

@[simp] theorem coe_toContinuousMap (γ : GeodesicRay b) (t : Ici (0 : ℝ)) :
    γ.toContinuousMap t = γ t := rfl

@[ext] theorem ext {γ₁ γ₂ : GeodesicRay b} (h : ∀ t : Ici (0 : ℝ), γ₁ t = γ₂ t) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

@[simp] theorem apply_zero (γ : GeodesicRay b) : γ ⟨0, le_rfl⟩ = b := γ.property.1

@[simp] theorem dist_apply (γ : GeodesicRay b) (s t : Ici (0 : ℝ)) :
    dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| := γ.property.2 s t

@[simp] theorem dist_base_apply (γ : GeodesicRay b) (t : Ici (0 : ℝ)) : dist b (γ t) = (t : ℝ) := by
  simpa [abs_of_nonneg t.property] using γ.dist_apply ⟨0, le_rfl⟩ t

@[simp] theorem dist_apply_base (γ : GeodesicRay b) (t : Ici (0 : ℝ)) : dist (γ t) b = (t : ℝ) := by
  rw [dist_comm, γ.dist_base_apply]

/-- Every geodesic ray starting at `b` evaluates at time `1` to `Metric.sphere b 1`. -/
theorem apply_one_mem_sphere (γ : GeodesicRay b) : γ ⟨1, zero_le_one⟩ ∈ sphere b 1 := by
  simp [mem_sphere]

/-- The point `γ 1` of a geodesic ray starting at `b` is distinct from `b`. -/
theorem base_ne_apply_one (γ : GeodesicRay b) : b ≠ γ ⟨1, zero_le_one⟩ := fun h ↦ by
  have h1 := γ.dist_base_apply ⟨1, zero_le_one⟩; rw [← h, dist_self] at h1; exact zero_ne_one h1

/-- Inclusion of `GeodesicRay b` into `C(Set.Ici (0 : ℝ), X)` is a topological embedding. -/
theorem isEmbedding_toContinuousMap (b : X) :
    IsEmbedding (toContinuousMap : GeodesicRay b → C(Ici (0 : ℝ), X)) := IsEmbedding.subtypeVal

@[continuity, fun_prop] theorem continuous_toContinuousMap (b : X) :
    Continuous (toContinuousMap : GeodesicRay b → C(Ici (0 : ℝ), X)) := continuous_subtypeVal

@[continuity, fun_prop] theorem continuous_eval_const (b : X) (t : Ici (0 : ℝ)) :
    Continuous (fun γ : GeodesicRay b ↦ γ t) := (continuous_toContinuousMap b).eval_const t

/-- Joint evaluation `(γ, t) ↦ γ t` on `GeodesicRay b × Set.Ici (0 : ℝ)` is continuous. -/
@[continuity, fun_prop] theorem continuous_eval (b : X) :
    Continuous (fun p : GeodesicRay b × Ici (0 : ℝ) ↦ p.1 p.2) := by
  have : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  exact ((continuous_toContinuousMap b).comp continuous_fst).eval continuous_snd

/-- Restrict an isometric line passing through `b` at `0` to a `GeodesicRay b`. -/
def ofLine {ℓ : ℝ → X} (hℓ : IsIsometricLine ℓ) (h0 : ℓ 0 = b) : GeodesicRay b :=
  ⟨⟨fun t : Ici (0 : ℝ) ↦ ℓ t,
      (isIsometricLine_iff_isometry.mp hℓ).continuous.comp continuous_subtypeVal⟩,
    h0, fun s t ↦ isIsometricLine_iff.mp hℓ s t⟩

@[simp] theorem ofLine_apply {ℓ : ℝ → X} (hℓ : IsIsometricLine ℓ) (h0 : ℓ 0 = b)
    (t : Ici (0 : ℝ)) : ofLine hℓ h0 t = ℓ t := rfl
end GeodesicRay
end GeodesicRayDefs

/-! ### Bi-infinite line extensions in straight spaces -/

section GeodesicRayStraight
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

namespace GeodesicRay
variable {b : X}
/-- The unique bi-infinite isometric line extending a geodesic ray `γ` in a straight space. -/
noncomputable def line (γ : GeodesicRay b) : ℝ → X :=
  IsStraightSpace.geodesicLine b (γ ⟨1, zero_le_one⟩) γ.base_ne_apply_one

/-- `GeodesicRay.line γ` is a bi-infinite isometric line. -/
theorem isIsometricLine_line (γ : GeodesicRay b) : IsIsometricLine γ.line :=
  IsStraightSpace.isIsometricLine_geodesicLine b (γ ⟨1, zero_le_one⟩) γ.base_ne_apply_one

/-- `GeodesicRay.line γ` restricts on $[0, \infty)$ to an isometric ray. -/
theorem isIsometricRay_line (γ : GeodesicRay b) : IsIsometricRay γ.line :=
  γ.isIsometricLine_line.isIsometricRay

@[simp] theorem line_zero (γ : GeodesicRay b) : γ.line 0 = b :=
  IsStraightSpace.geodesicLine_zero b (γ ⟨1, zero_le_one⟩) γ.base_ne_apply_one

@[simp] theorem line_one (γ : GeodesicRay b) : γ.line 1 = γ ⟨1, zero_le_one⟩ := by
  have hd := IsStraightSpace.geodesicLine_dist b (γ ⟨1, zero_le_one⟩) γ.base_ne_apply_one
  rwa [γ.dist_base_apply ⟨1, zero_le_one⟩] at hd

theorem line_of_nonneg (γ : GeodesicRay b) {t : ℝ} (ht : 0 ≤ t) :
    γ.line t = γ.val ⟨t, ht⟩ := by
  set M : ℝ := max 1 t; have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 t)
  have hne : b ≠ γ ⟨M, hM.le⟩ := fun h ↦ by
    have hd := γ.dist_base_apply ⟨M, hM.le⟩; rw [← h, dist_self] at hd; linarith
  let ℓ : ℝ → X := IsStraightSpace.geodesicLine b (γ ⟨M, hM.le⟩) hne
  have hℓ : IsIsometricLine ℓ := IsStraightSpace.isIsometricLine_geodesicLine b _ hne
  have hℓ0 : ℓ 0 = b := IsStraightSpace.geodesicLine_zero b _ hne
  have hℓM : ℓ M = γ ⟨M, hM.le⟩ := by
    have hd := IsStraightSpace.geodesicLine_dist b (γ ⟨M, hM.le⟩) hne
    rwa [γ.dist_base_apply ⟨M, hM.le⟩] at hd
  have hseg₁ : TauCeti.IsGeodesicSegment (fun u ↦ ℓ (u * M)) b (γ ⟨M, hM.le⟩) := by
    simpa [AffineMap.lineMap_apply_module, hℓ0, hℓM] using hℓ.isGeodesicSegment_comp_lineMap 0 M
  have hseg₂ : TauCeti.IsGeodesicSegment (fun u ↦ γ ⟨max 0 (u * M), le_max_left _ _⟩)
      b (γ ⟨M, hM.le⟩) := by
    refine ⟨by simp, by simp [max_eq_right hM.le], fun s hs t' ht' ↦ ?_⟩
    rw [γ.dist_apply, γ.dist_base_apply]
    simp only [max_eq_right (mul_nonneg hs.1 hM.le), max_eq_right (mul_nonneg ht'.1 hM.le),
      ← sub_mul, abs_mul, abs_of_pos hM]
  have hagree : ∀ (r : ℝ) (hr0 : 0 ≤ r), r ≤ M → ℓ r = γ ⟨r, hr0⟩ := fun r hr0 hrM ↦ by
    simpa [div_mul_cancel₀ _ hM.ne', max_eq_right hr0] using
      IsUniquelyGeodesicSpace.unique_geodesic hseg₁ hseg₂ (r / M)
        ⟨div_nonneg hr0 hM.le, (div_le_one hM).mpr hrM⟩
  have hlines := IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
    γ.isIsometricLine_line hℓ (γ.line_zero.trans hℓ0.symm)
    (γ.line_one.trans (hagree 1 zero_le_one (le_max_left 1 t)).symm)
  rw [hlines]; exact hagree t ht (le_max_right 1 t)

/-- Two geodesic rays from `b` with the same bi-infinite line extension are equal. -/
theorem ext_line {γ₁ γ₂ : GeodesicRay b} (h : γ₁.line = γ₂.line) : γ₁ = γ₂ := by
  ext t; change γ₁.val ⟨t.val, t.property⟩ = γ₂.val ⟨t.val, t.property⟩
  rw [← γ₁.line_of_nonneg t.property, ← γ₂.line_of_nonneg t.property, h]

/-- In a straight space, two geodesic rays from `b` agreeing at time `1` are equal. -/
theorem ext_one {γ₁ γ₂ : GeodesicRay b} (h : γ₁ ⟨1, zero_le_one⟩ = γ₂ ⟨1, zero_le_one⟩) :
    γ₁ = γ₂ :=
  ext_line <| IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
    γ₁.isIsometricLine_line γ₂.isIsometricLine_line
    (γ₁.line_zero.trans γ₂.line_zero.symm) (γ₁.line_one.trans (h.trans γ₂.line_one.symm))

/-- The unique geodesic ray from `b` passing through a point `x ≠ b`. -/
noncomputable def ofPoint (b x : X) (hxb : x ≠ b) : GeodesicRay b :=
  ofLine (IsStraightSpace.isIsometricLine_geodesicLine b x hxb.symm)
    (IsStraightSpace.geodesicLine_zero b x hxb.symm)

@[simp] theorem ofPoint_line (b x : X) (hxb : x ≠ b) :
    (ofPoint b x hxb).line = IsStraightSpace.geodesicLine b x hxb.symm :=
  IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
    (ofPoint b x hxb).isIsometricLine_line
    (IsStraightSpace.isIsometricLine_geodesicLine b x hxb.symm)
    (by rw [line_zero, IsStraightSpace.geodesicLine_zero]) (by rw [line_one]; rfl)

@[simp] theorem ofPoint_apply_dist (b x : X) (hxb : x ≠ b) :
    ofPoint b x hxb ⟨dist b x, dist_nonneg⟩ = x :=
  IsStraightSpace.geodesicLine_dist b x hxb.symm

/-- If a ray `γ` from `b` hits `x ≠ b` at time `dist b x`, then `γ = ofPoint b x hxb`. -/
theorem ofPoint_eq_of_apply {γ : GeodesicRay b} {x : X} (hxb : x ≠ b)
    (hγ : γ ⟨dist b x, dist_nonneg⟩ = x) : ofPoint b x hxb = γ :=
  ext_line <| by
    rw [ofPoint_line]
    exact (IsStraightSpace.eq_geodesicLine hxb.symm γ.isIsometricLine_line γ.line_zero
      (by rw [γ.line_of_nonneg dist_nonneg]; exact hγ)).symm

/-- For any ray `γ` from `b` and `t > 0`, `ofPoint b (γ t)` recovers `γ`. -/
theorem ofPoint_apply_ray (γ : GeodesicRay b) {t : ℝ} (ht : 0 < t)
    (hne : γ ⟨t, ht.le⟩ ≠ b) : ofPoint b (γ ⟨t, ht.le⟩) hne = γ :=
  ofPoint_eq_of_apply hne (by congr 1; exact Subtype.ext (γ.dist_base_apply ⟨t, ht.le⟩))

/-- The unique geodesic ray from `b` passing through a point of `Metric.sphere b 1`. -/
noncomputable def ofSphere (b : X) (s : sphere b 1) : GeodesicRay b :=
  ofPoint b s.val fun h ↦ by
    have hs := mem_sphere.mp s.property; rw [h, dist_self] at hs; exact zero_ne_one hs

@[simp] theorem ofSphere_apply_one (b : X) (s : sphere b 1) :
    ofSphere b s ⟨1, zero_le_one⟩ = s.val := by
  have hd : dist b s.val = 1 := by rw [dist_comm]; exact mem_sphere.mp s.property
  change ofPoint b s.val _ ⟨1, zero_le_one⟩ = s.val
  rw [show (⟨1, zero_le_one⟩ : Ici (0 : ℝ)) = ⟨dist b s.val, dist_nonneg⟩ from Subtype.ext hd.symm]
  exact ofPoint_apply_dist b s.val _

@[simp] theorem ofSphere_evalOne (γ : GeodesicRay b) :
    ofSphere b ⟨γ ⟨1, zero_le_one⟩, γ.apply_one_mem_sphere⟩ = γ :=
  ext_one (ofSphere_apply_one b ⟨γ ⟨1, zero_le_one⟩, γ.apply_one_mem_sphere⟩)
end GeodesicRay

/-- In a nontrivial straight space, `GeodesicRay b` is nonempty. -/
instance instNonemptyGeodesicRay [Nontrivial X] (b : X) : Nonempty (GeodesicRay b) :=
  let ⟨x, hxb⟩ := exists_ne b; ⟨GeodesicRay.ofPoint b x hxb⟩
end GeodesicRayStraight

/-! ### Arzelà–Ascoli compactness and unit-sphere homeomorphism -/

section GeodesicRayTopology
variable {X : Type*} [MetricSpace X]

private lemma isCompact_isometricMaps {D : Type*} [MetricSpace D] [ProperSpace X]
    (d₀ : D) (b : X) :
    CompactSpace { f : C(D, X) // f d₀ = b ∧ ∀ s t : D, dist (f s) (f t) = dist s t } := by
  let S := { f : C(D, X) // f d₀ = b ∧ ∀ s t : D, dist (f s) (f t) = dist s t }
  rw [← isCompact_univ_iff]
  have hcl : IsClosed (range (Subtype.val : S → C(D, X))) := by
    rw [show range (Subtype.val : S → C(D, X)) = {f : C(D, X) | f d₀ = b} ∩
        ⋂ s : D, ⋂ t : D, {f : C(D, X) | dist (f s) (f t) = dist s t} from by
      ext f; simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.property, fun ⟨h0, hd⟩ ↦ ⟨⟨f, h0, hd⟩, rfl⟩⟩]
    exact (isClosed_eq (continuous_id.eval_const d₀) continuous_const).inter <|
      isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_eq ((continuous_id.eval_const s).dist (continuous_id.eval_const t))
          continuous_const
  have hequi : Equicontinuous (fun f : S ↦ (f.val : D → X)) := fun x₀ ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x hx f ↦ by
      rw [f.property.2 x₀ x, dist_comm]; exact hx⟩
  rw [IsEmbedding.subtypeVal.isInducing.isCompact_iff, image_univ, ← hcl.closure_eq]
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
    ⟨closedBall b (dist t d₀), isCompact_closedBall b (dist t d₀), fun f ↦ ?_⟩
  have hd := f.property.2 t d₀; rw [f.property.1] at hd; exact mem_closedBall.mpr hd.le

/-- In a proper metric space, `Metric.GeodesicRay b` is compact in the compact-open topology. -/
instance instCompactSpaceGeodesicRay [ProperSpace X] (b : X) : CompactSpace (GeodesicRay b) := by
  have := isCompact_isometricMaps (⟨0, le_rfl⟩ : Ici (0 : ℝ)) b
  have heq : { f : C(Ici (0 : ℝ), X) |
      f ⟨0, le_rfl⟩ = b ∧ ∀ s t : Ici (0 : ℝ), dist (f s) (f t) = dist s t } =
    { f : C(Ici (0 : ℝ), X) |
      f ⟨0, le_rfl⟩ = b ∧ ∀ s t : Ici (0 : ℝ), dist (f s) (f t) = |(s : ℝ) - (t : ℝ)| } := by
    ext f; simp [Subtype.dist_eq, Real.dist_eq]
  exact (Homeomorph.setCongr heq).compactSpace

/-- Evaluation at time `1` is a homeomorphism `GeodesicRay b ≃ₜ Metric.sphere b 1` in any proper
straight space. -/
noncomputable def GeodesicRay.evalOneHomeomorph [ProperSpace X] [IsStraightSpace X] (b : X) :
    GeodesicRay b ≃ₜ sphere b 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun γ ↦ ⟨γ ⟨1, zero_le_one⟩, γ.apply_one_mem_sphere⟩
            invFun := GeodesicRay.ofSphere b, left_inv := GeodesicRay.ofSphere_evalOne
            right_inv := fun s ↦ Subtype.ext (GeodesicRay.ofSphere_apply_one b s) })
    ((GeodesicRay.continuous_eval_const b ⟨1, zero_le_one⟩).subtype_mk _)

@[simp] theorem GeodesicRay.evalOneHomeomorph_apply [ProperSpace X] [IsStraightSpace X] (b : X)
    (γ : GeodesicRay b) : (GeodesicRay.evalOneHomeomorph b γ : X) = γ ⟨1, zero_le_one⟩ := rfl

@[simp] theorem GeodesicRay.evalOneHomeomorph_symm_apply [ProperSpace X] [IsStraightSpace X]
    (b : X) (s : sphere b 1) :
    (GeodesicRay.evalOneHomeomorph b).symm s = GeodesicRay.ofSphere b s := rfl

/-- In a proper straight space, `Metric.GeodesicRay b` is second countable. -/
instance instSecondCountableTopologyGeodesicRay [ProperSpace X] [IsStraightSpace X] (b : X) :
    SecondCountableTopology (GeodesicRay b) :=
  (GeodesicRay.evalOneHomeomorph b).secondCountableTopology

/-- In a proper straight space, `(γ, t) ↦ γ.line t` is jointly continuous on `GeodesicRay b × ℝ`. -/
theorem continuous_line_eval [ProperSpace X] [IsStraightSpace X] (b : X) :
    Continuous (fun p : GeodesicRay b × ℝ ↦ p.1.line p.2) := by
  let L := { ℓ : C(ℝ, X) // ℓ 0 = b ∧ ∀ s t : ℝ, dist (ℓ s) (ℓ t) = dist s t }
  have : CompactSpace L := isCompact_isometricMaps (0 : ℝ) b
  have hL : ∀ ℓ : L, IsIsometricLine ℓ.val := fun ℓ ↦
    isIsometricLine_iff.mpr fun s t ↦ by simpa [Real.dist_eq] using ℓ.property.2 s t
  let he : L ≃ₜ GeodesicRay b := Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun ℓ ↦ GeodesicRay.ofLine (hL ℓ) ℓ.property.1
            invFun := fun γ ↦
              ⟨⟨γ.line, (isIsometricLine_iff_isometry.mp γ.isIsometricLine_line).continuous⟩,
                γ.line_zero, fun s t ↦ by
                  simpa [Real.dist_eq] using isIsometricLine_iff.mp γ.isIsometricLine_line s t⟩
            left_inv := fun ℓ ↦ by
              ext t
              exact congrFun (IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
                (GeodesicRay.ofLine (hL ℓ) ℓ.property.1).isIsometricLine_line (hL ℓ)
                (by rw [GeodesicRay.line_zero, ℓ.property.1])
                (by rw [GeodesicRay.line_one, GeodesicRay.ofLine_apply])) t
            right_inv := fun γ ↦ by ext t; exact γ.line_of_nonneg t.property }) <| by
      rw [(GeodesicRay.isEmbedding_toContinuousMap b).continuous_iff]
      exact (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtypeVal⟩).comp
        continuous_subtypeVal
  exact ((continuous_subtypeVal.comp he.symm.continuous).comp continuous_fst).eval continuous_snd
end GeodesicRayTopology

/-! ### Visual compactification definitions and separation -/

section VisualCompactificationDefs
variable {X : Type*} [MetricSpace X]

/-- Equivalence relation collapsing a subset `P` to a single equivalence class. -/
theorem equivalence_collapseRel {α : Type*} (P : α → Prop) :
    Equivalence (fun p q : α ↦ p = q ∨ (P p ∧ P q)) :=
  ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩,
    fun h₁ h₂ ↦ h₁.elim (fun h ↦ h ▸ h₂) fun ⟨hp, hq⟩ ↦
      h₂.elim (fun h ↦ Or.inr ⟨hp, h ▸ hq⟩) fun ⟨_, hr⟩ ↦ Or.inr ⟨hp, hr⟩⟩

/-- Equivalence relation collapsing `{Sum.inl ()} ∪ (GeodesicRay b × {0})` to a single basepoint. -/
def visualCompactificationSetoid (b : X) : Setoid (Unit ⊕ (GeodesicRay b × Icc (0 : ℝ) 1)) where
  r p q := p = q ∨
    ((match p with | Sum.inl () => True | Sum.inr (_, r) => (r : ℝ) = 0) ∧
      (match q with | Sum.inl () => True | Sum.inr (_, r) => (r : ℝ) = 0))
  iseqv := equivalence_collapseRel _

/-- The visual compactification of `X` centered at `b`, as the quotient of
`Unit ⊕ (GeodesicRay b × Set.Icc (0 : ℝ) 1)` collapsing `{Sum.inl ()} ∪ (GeodesicRay b × {0})`. -/
def VisualCompactification (b : X) : Type _ := Quotient (visualCompactificationSetoid b)

/-- Quotient topology on `Metric.VisualCompactification b`. -/
instance instTopologicalSpaceVisualCompactification (b : X) :
    TopologicalSpace (VisualCompactification b) :=
  inferInstanceAs (TopologicalSpace (Quotient (visualCompactificationSetoid b)))

/-- The collapsed basepoint in `Metric.VisualCompactification b`. -/
def visualBase (b : X) : VisualCompactification b :=
  Quotient.mk (visualCompactificationSetoid b) (Sum.inl ())

/-- The quotient class of `(γ, r)` in `Metric.VisualCompactification b`. -/
def visualMk (b : X) (γ : GeodesicRay b) (r : Icc (0 : ℝ) 1) : VisualCompactification b :=
  Quotient.mk (visualCompactificationSetoid b) (Sum.inr (γ, r))

@[simp] theorem visualMk_zero (b : X) (γ : GeodesicRay b) :
    visualMk b γ 0 = visualBase b :=
  Quotient.sound (s := visualCompactificationSetoid b) (Or.inr ⟨rfl, trivial⟩)

theorem visualMk_eq_visualBase_iff {b : X} {γ : GeodesicRay b} {r : Icc (0 : ℝ) 1} :
    visualMk b γ r = visualBase b ↔ (r : ℝ) = 0 :=
  ⟨fun h ↦ (Quotient.exact (s := visualCompactificationSetoid b) h).elim (fun h ↦ by cases h)
      And.left,
    fun hr ↦ Quotient.sound (s := visualCompactificationSetoid b) (Or.inr ⟨hr, trivial⟩)⟩

theorem visualMk_eq_visualMk_iff {b : X} {γ₁ γ₂ : GeodesicRay b} {r₁ r₂ : Icc (0 : ℝ) 1} :
    visualMk b γ₁ r₁ = visualMk b γ₂ r₂ ↔
      (γ₁ = γ₂ ∧ r₁ = r₂) ∨ ((r₁ : ℝ) = 0 ∧ (r₂ : ℝ) = 0) :=
  ⟨fun h ↦ (Quotient.exact (s := visualCompactificationSetoid b) h).elim
      (fun h ↦ by cases h; exact Or.inl ⟨rfl, rfl⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl)
      (fun h ↦ Quotient.sound (s := visualCompactificationSetoid b) (Or.inr h))⟩

@[continuity, fun_prop] theorem continuous_visualMk (b : X) :
    Continuous (fun p : GeodesicRay b × Icc (0 : ℝ) 1 ↦ visualMk b p.1 p.2) :=
  (@continuous_quotient_mk' _ _ (visualCompactificationSetoid b)).comp continuous_inr

/-- The continuous radial coordinate `VisualCompactification b → Set.Icc (0 : ℝ) 1`. -/
def visualRadius (b : X) : VisualCompactification b → Icc (0 : ℝ) 1 :=
  Quotient.lift (Sum.elim (fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩) Prod.snd) fun p q h ↦
    h.elim (fun h ↦ h ▸ rfl) fun ⟨hp, hq⟩ ↦ by
      cases p <;> cases q
      · rfl
      · exact Subtype.ext hq.symm
      · exact Subtype.ext hp
      · exact Subtype.ext (hp.trans hq.symm)

@[simp] theorem visualRadius_base (b : X) :
    visualRadius b (visualBase b) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := rfl

@[simp] theorem visualRadius_visualMk (b : X) (γ : GeodesicRay b) (r : Icc (0 : ℝ) 1) :
    visualRadius b (visualMk b γ r) = r := rfl

@[continuity, fun_prop] theorem continuous_visualRadius (b : X) : Continuous (visualRadius b) :=
  Continuous.quotient_lift (continuous_const.sumElim continuous_snd) _

private lemma exists_visualMk_pos_of_ne_base {b : X} {z : VisualCompactification b}
    (hz : z ≠ visualBase b) :
    ∃ (γ : GeodesicRay b) (r : Icc (0 : ℝ) 1), 0 < (r : ℝ) ∧ z = visualMk b γ r := by
  induction z using Quotient.ind with
  | _ p => cases p with
    | inl u => cases u; exact absurd rfl hz
    | inr w => exact ⟨w.1, w.2, lt_of_le_of_ne w.2.property.1 fun h0 ↦
        hz (visualMk_eq_visualBase_iff.mpr h0.symm), rfl⟩

private lemma isOpen_visualMk_image {b : X} {U : Set (GeodesicRay b)} {c : ℝ}
    (hU : IsOpen U) (hc : 0 ≤ c) :
    IsOpen ((fun p : GeodesicRay b × Icc (0 : ℝ) 1 ↦ visualMk b p.1 p.2) ''
      (U ×ˢ {r : Icc (0 : ℝ) 1 | c < (r : ℝ)})) := by
  let s := visualCompactificationSetoid b
  let q : Unit ⊕ (GeodesicRay b × Icc (0 : ℝ) 1) → VisualCompactification b := Quotient.mk s
  let V : Set (GeodesicRay b × Icc (0 : ℝ) 1) := U ×ˢ {r : Icc (0 : ℝ) 1 | c < (r : ℝ)}
  refine (@isQuotientMap_quotient_mk' _ _ s).isOpen_preimage.mp ?_
  change IsOpen (q ⁻¹' _)
  rw [show q ⁻¹' ((fun p : GeodesicRay b × Icc (0 : ℝ) 1 ↦ visualMk b p.1 p.2) '' V) =
      Sum.inr '' V from Set.ext fun p ↦ ⟨fun ⟨z, ⟨hzU, hzc⟩, heq⟩ ↦
        (Quotient.exact (s := s) heq).elim (fun h ↦ h ▸ ⟨z, ⟨hzU, hzc⟩, rfl⟩) fun ⟨hz0, _⟩ ↦
          absurd hz0 (lt_of_le_of_lt hc hzc).ne', fun ⟨z, hzV, hp⟩ ↦ hp ▸ ⟨z, hzV, rfl⟩⟩,
    isOpen_sum_iff]
  refine ⟨by simp, ?_⟩
  simpa [preimage_image_eq _ Sum.inr_injective] using
    hU.prod (isOpen_lt continuous_const continuous_subtypeVal)

/-- For any metric space `X`, `Metric.VisualCompactification b` is Hausdorff (`T2Space`). -/
instance instT2SpaceVisualCompactification (b : X) : T2Space (VisualCompactification b) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hrad : visualRadius b x ≠ visualRadius b y
  · obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hrad
    exact ⟨_, _, hU.preimage (continuous_visualRadius b), hV.preimage (continuous_visualRadius b),
      hxU, hyV, hdisj.preimage _⟩
  · push Not at hrad
    have hxb : x ≠ visualBase b := fun hx ↦ by
      subst hx; obtain ⟨_, _, hr, rfl⟩ := exists_visualMk_pos_of_ne_base hxy.symm
      exact hr.ne' (congrArg Subtype.val hrad.symm)
    obtain ⟨γ₁, r₁, hr₁, rfl⟩ := exists_visualMk_pos_of_ne_base hxb
    obtain ⟨γ₂, r₂, hr₂, rfl⟩ := exists_visualMk_pos_of_ne_base (z := y) fun hy ↦
      hr₁.ne' (by subst hy; exact congrArg Subtype.val hrad)
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hdisj⟩ :=
      t2_separation (show γ₁ ≠ γ₂ from fun h ↦ hxy (by rw [h, show r₁ = r₂ from hrad]))
    refine ⟨_, _, isOpen_visualMk_image hW₁ le_rfl, isOpen_visualMk_image hW₂ le_rfl,
      ⟨(γ₁, r₁), ⟨h1, hr₁⟩, rfl⟩, ⟨(γ₂, r₂), ⟨h2, hr₂⟩, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨z₁, ⟨hz₁, hpos₁⟩, rfl⟩ ⟨z₂, ⟨hz₂, _⟩, heq⟩
    exact (visualMk_eq_visualMk_iff.mp heq).elim
      (fun ⟨hγeq, _⟩ ↦ Set.disjoint_left.mp hdisj hz₁ (hγeq ▸ hz₂))
      fun ⟨_, h0⟩ ↦ (hpos₁ : 0 < (z₁.2 : ℝ)).ne' h0

/-- In a proper metric space, `Metric.VisualCompactification b` is compact. -/
instance instCompactSpaceVisualCompactification [ProperSpace X] (b : X) :
    CompactSpace (VisualCompactification b) := Quotient.compactSpace

/-- The canonical boundary embedding `GeodesicRay b → VisualCompactification b`. -/
def visualBoundaryEmb (b : X) (γ : GeodesicRay b) : VisualCompactification b :=
  visualMk b γ ⟨1, right_mem_Icc.mpr zero_le_one⟩

theorem visualBoundaryEmb_def (b : X) (γ : GeodesicRay b) :
    visualBoundaryEmb b γ = visualMk b γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl

@[continuity, fun_prop] theorem continuous_visualBoundaryEmb (b : X) :
    Continuous (visualBoundaryEmb b) :=
  (continuous_visualMk b).comp (continuous_id.prodMk continuous_const)

/-- `Metric.visualBoundaryEmb b` is injective. -/
theorem injective_visualBoundaryEmb (b : X) : Function.Injective (visualBoundaryEmb b) :=
  fun _ _ h ↦ (visualMk_eq_visualMk_iff.mp h).elim And.left (fun h ↦ absurd h.1 one_ne_zero)

theorem visualBoundaryEmb_ne_visualBase (b : X) (γ : GeodesicRay b) :
    visualBoundaryEmb b γ ≠ visualBase b := fun h ↦ one_ne_zero (visualMk_eq_visualBase_iff.mp h)

/-- Radial compactification parameter $t \mapsto t / (1 + t) \in [0, 1]$ for $t \ge 0$. -/
noncomputable def visualRadialParam (t : ℝ) (ht : 0 ≤ t) : Icc (0 : ℝ) 1 :=
  ⟨t / (1 + t), div_nonneg ht (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

@[simp] theorem visualRadialParam_val (t : ℝ) (ht : 0 ≤ t) :
    (visualRadialParam t ht : ℝ) = t / (1 + t) := rfl

theorem visualRadialParam_lt_one (t : ℝ) (ht : 0 ≤ t) : (visualRadialParam t ht : ℝ) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Canonical interior embedding `X → VisualCompactification b` of a straight space. -/
noncomputable def visualEmb (b : X) [IsStraightSpace X] (x : X) : VisualCompactification b := by
  classical exact if h : x = b then visualBase b
    else visualMk b (GeodesicRay.ofPoint b x h) (visualRadialParam (dist b x) dist_nonneg)

@[simp] theorem visualEmb_base (b : X) [IsStraightSpace X] : visualEmb b b = visualBase b := by
  classical simp [visualEmb]

theorem visualEmb_of_ne (b : X) [IsStraightSpace X] {x : X} (hxb : x ≠ b) :
    visualEmb b x =
      visualMk b (GeodesicRay.ofPoint b x hxb) (visualRadialParam (dist b x) dist_nonneg) := by
  classical simp [visualEmb, hxb]

@[simp] theorem visualRadius_visualEmb (b : X) [IsStraightSpace X] (x : X) :
    visualRadius b (visualEmb b x) = visualRadialParam (dist b x) dist_nonneg := by
  by_cases hxb : x = b
  · subst hxb; exact Subtype.ext (by simp)
  · rw [visualEmb_of_ne b hxb, visualRadius_visualMk]

/-- Evaluation of `Metric.visualEmb b` along any geodesic ray starting at `b`. -/
theorem visualEmb_apply_ray (b : X) [IsStraightSpace X] (γ : GeodesicRay b) (t : Ici (0 : ℝ)) :
    visualEmb b (γ t) = visualMk b γ (visualRadialParam (t : ℝ) t.property) := by
  by_cases ht : (t : ℝ) = 0
  · obtain rfl : t = ⟨0, le_rfl⟩ := Subtype.ext ht; rw [γ.apply_zero, visualEmb_base]
    exact (visualMk_eq_visualBase_iff.mpr (by change (0 : ℝ) / (1 + 0) = 0; norm_num)).symm
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm ht)
    have hne : γ t ≠ b := fun h ↦ htpos.ne (by simpa [h] using γ.dist_apply_base t)
    rw [visualEmb_of_ne b hne, GeodesicRay.ofPoint_apply_ray γ htpos hne]
    congr 1; exact Subtype.ext (by simp [visualRadialParam, γ.dist_base_apply t])

/-- Evaluation of `Metric.visualEmb b` along the nonnegative half of `γ.line`. -/
theorem visualEmb_line_of_nonneg (b : X) [IsStraightSpace X] (γ : GeodesicRay b) {t : ℝ}
    (ht : 0 ≤ t) : visualEmb b (γ.line t) = visualMk b γ (visualRadialParam t ht) := by
  rw [γ.line_of_nonneg ht]; exact visualEmb_apply_ray b γ ⟨t, ht⟩

/-- `Metric.visualEmb b : X → VisualCompactification b` is injective. -/
theorem injective_visualEmb (b : X) [IsStraightSpace X] : Function.Injective (visualEmb b) := by
  intro x y hxy
  have hrad : dist b x / (1 + dist b x) = dist b y / (1 + dist b y) := by
    simpa using congrArg (fun z ↦ (visualRadius b z : ℝ)) hxy
  have hdist : dist b x = dist b y := by
    rw [div_eq_div_iff (by linarith [dist_nonneg (x := b) (y := x)])
      (by linarith [dist_nonneg (x := b) (y := y)])] at hrad; linarith
  by_cases hx : x = b
  · subst hx; rw [dist_self] at hdist; exact dist_eq_zero.mp hdist.symm
  · have hy : y ≠ b := fun h ↦ hx (dist_eq_zero.mp (by simpa [h] using hdist)).symm
    rw [visualEmb_of_ne b hx, visualEmb_of_ne b hy] at hxy
    exact (visualMk_eq_visualMk_iff.mp hxy).elim
      (fun ⟨hray, _⟩ ↦ by
        rw [← GeodesicRay.ofPoint_apply_dist b x hx, ← GeodesicRay.ofPoint_apply_dist b y hy, hray]
        congr 1; exact Subtype.ext hdist)
      fun ⟨h0, _⟩ ↦ absurd h0
        (div_pos (dist_pos.mpr (Ne.symm hx)) (by linarith [dist_nonneg (x := b) (y := x)])).ne'

/-- The range of `Metric.visualBoundaryEmb b` is the complement of `range (visualEmb b)`. -/
theorem range_visualBoundaryEmb_eq_compl_range_visualEmb (b : X) [IsStraightSpace X] :
    range (visualBoundaryEmb b) = (range (visualEmb b))ᶜ := by
  ext z; simp only [mem_range, mem_compl_iff, not_exists]
  refine ⟨fun ⟨γ, hγ⟩ x hx ↦ ?_, fun hz ↦ ?_⟩
  · subst hγ; exact (visualRadialParam_lt_one (dist b x) dist_nonneg).ne
      (by simpa [visualBoundaryEmb_def] using congrArg (fun w ↦ (visualRadius b w : ℝ)) hx)
  · by_cases hzb : z = visualBase b
    · exact absurd (hzb ▸ visualEmb_base b) (hz b)
    · obtain ⟨γ, r, _, rfl⟩ := exists_visualMk_pos_of_ne_base hzb
      rcases eq_or_lt_of_le r.property.2 with h1 | hlt
      · exact ⟨γ, by rw [visualBoundaryEmb_def]; congr 1; exact Subtype.ext h1.symm⟩
      · have h1mr : 0 < 1 - (r : ℝ) := sub_pos.mpr hlt
        set t : ℝ := (r : ℝ) / (1 - (r : ℝ)); have ht0 : 0 ≤ t := div_nonneg r.property.1 h1mr.le
        have htr : t / (1 + t) = (r : ℝ) := by dsimp [t]; field_simp [h1mr.ne']; ring
        exact absurd (by rw [visualEmb_apply_ray b γ ⟨t, ht0⟩]; congr 1; exact Subtype.ext htr)
          (hz (γ ⟨t, ht0⟩))
end VisualCompactificationDefs

/-! ### Open/closed cones, Hausdorff compactification, and boundary convergence -/

section VisualCompactificationMain
variable {X : Type*} [MetricSpace X]

/-- Open-cone equivalence relation on `Y × Set.Ici (0 : ℝ)` collapsing `Y × {0}` to a point. -/
def openConeSetoid (Y : Type*) : Setoid (Y × Ici (0 : ℝ)) where
  r p q := p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)
  iseqv := equivalence_collapseRel _

/-- Closed-cone equivalence relation on `Y × Set.Icc (0 : ℝ) 1` collapsing `Y × {0}` to a point. -/
def closedConeSetoid (Y : Type*) : Setoid (Y × Icc (0 : ℝ) 1) where
  r p q := p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)
  iseqv := equivalence_collapseRel _

/-- Closed-cone homeomorphism `VisualCompactification b ≃ₜ Quotient (closedConeSetoid _)` in any
nontrivial straight space. -/
noncomputable def visualClosedConeHomeomorph [Nontrivial X] [IsStraightSpace X] (b : X) :
    VisualCompactification b ≃ₜ Quotient (closedConeSetoid (GeodesicRay b)) :=
  let γ₀ : GeodesicRay b := Classical.arbitrary (GeodesicRay b)
  let sC := closedConeSetoid (GeodesicRay b)
  { toFun := Quotient.lift
      (Sum.elim (fun _ ↦ Quotient.mk sC (γ₀, (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)))
        (Quotient.mk sC)) fun p q h ↦ h.elim (fun h ↦ h ▸ rfl) fun ⟨hp, hq⟩ ↦ by
        cases p <;> cases q
        · rfl
        · exact Quotient.sound (s := sC) (Or.inr ⟨rfl, hq⟩)
        · exact Quotient.sound (s := sC) (Or.inr ⟨hp, rfl⟩)
        · exact Quotient.sound (s := sC) (Or.inr ⟨hp, hq⟩)
    invFun := Quotient.lift (fun z ↦ visualMk b z.1 z.2) fun _ _ h ↦
      h.elim (fun h ↦ h ▸ rfl) fun h ↦ visualMk_eq_visualMk_iff.mpr (Or.inr h)
    left_inv := fun x ↦ by
      induction x using Quotient.ind with
      | _ p => cases p with | inl u => cases u; exact visualMk_zero b γ₀ | inr _ => rfl
    right_inv := fun y ↦ by induction y using Quotient.ind with | _ _ => rfl
    continuous_toFun := Continuous.quotient_lift
      (continuous_const.sumElim (@continuous_quotient_mk' _ _ sC)) _
    continuous_invFun := Continuous.quotient_lift (continuous_visualMk b) _ }

@[simp] theorem visualClosedConeHomeomorph_symm_mk [Nontrivial X] [IsStraightSpace X] (b : X)
    (z : GeodesicRay b × Icc (0 : ℝ) 1) :
    (visualClosedConeHomeomorph b).symm (Quotient.mk (closedConeSetoid (GeodesicRay b)) z) =
      visualMk b z.1 z.2 := rfl

@[simp] theorem visualClosedConeHomeomorph_visualMk [Nontrivial X] [IsStraightSpace X] (b : X)
    (γ : GeodesicRay b) (r : Icc (0 : ℝ) 1) :
    visualClosedConeHomeomorph b (visualMk b γ r) =
      Quotient.mk (closedConeSetoid (GeodesicRay b)) (γ, r) := rfl

/-- Open-cone homeomorphism `X ≃ₜ Quotient (openConeSetoid (GeodesicRay b))` in any nontrivial
proper straight space. -/
noncomputable def visualOpenConeHomeomorph [Nontrivial X] [ProperSpace X] [IsStraightSpace X]
    (b : X) : X ≃ₜ Quotient (openConeSetoid (GeodesicRay b)) :=
  let γ₀ : GeodesicRay b := Classical.arbitrary (GeodesicRay b)
  let sO := openConeSetoid (GeodesicRay b)
  let invFun : Quotient sO → X :=
    Quotient.lift (fun z : GeodesicRay b × Ici (0 : ℝ) ↦ z.1 z.2) fun z₁ z₂ h ↦
      h.elim (fun h ↦ h ▸ rfl) fun ⟨h1, h2⟩ ↦ by
        rw [show z₁.2 = ⟨0, le_rfl⟩ from Subtype.ext h1,
          show z₂.2 = ⟨0, le_rfl⟩ from Subtype.ext h2, z₁.1.apply_zero, z₂.1.apply_zero]
  let toFun : X → Quotient sO := fun x ↦ by
    classical exact if h : x = b then Quotient.mk sO (γ₀, ⟨0, le_rfl⟩)
      else Quotient.mk sO (GeodesicRay.ofPoint b x h, ⟨dist b x, dist_nonneg⟩)
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    classical by_cases h : x = b <;> simp [toFun, invFun, h]
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    classical induction y using Quotient.ind with
    | _ z =>
      change toFun (z.1 z.2) = Quotient.mk sO z
      by_cases ht : (z.2 : ℝ) = 0
      · rw [show z.2 = ⟨0, le_rfl⟩ from Subtype.ext ht, z.1.apply_zero,
          show toFun b = Quotient.mk sO (γ₀, ⟨0, le_rfl⟩) by simp [toFun]]
        exact Quotient.sound (s := sO) (Or.inr ⟨rfl, ht⟩)
      · have htpos : 0 < (z.2 : ℝ) := lt_of_le_of_ne z.2.property (Ne.symm ht)
        have hne : z.1 z.2 ≠ b := fun h ↦ by
          have hd := z.1.dist_apply_base z.2; rw [h, dist_self] at hd; exact htpos.ne hd
        rw [show toFun (z.1 z.2) = Quotient.mk sO
          (GeodesicRay.ofPoint b (z.1 z.2) hne, ⟨dist b (z.1 z.2), dist_nonneg⟩) by
            simp [toFun, hne]]
        exact congrArg (Quotient.mk sO) (Prod.ext (GeodesicRay.ofPoint_apply_ray z.1 htpos hne)
          (Subtype.ext (z.1.dist_base_apply z.2)))
  have hto_cont : Continuous toFun := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    classical
    set R : ℝ := dist b x₀ + 1; have hR : 0 < R := by linarith [dist_nonneg (x := b) (y := x₀)]
    let K : Set (GeodesicRay b × Ici (0 : ℝ)) := univ ×ˢ {t : Ici (0 : ℝ) | (t : ℝ) ≤ R}
    have hK : IsCompact K := isCompact_univ.prod <| by
      rw [show {t : Ici (0 : ℝ) | (t : ℝ) ≤ R} = Subtype.val ⁻¹' Icc 0 R from
          Set.ext fun t ↦ ⟨fun h ↦ ⟨t.property, h⟩, fun h ↦ h.2⟩,
        IsEmbedding.subtypeVal.isInducing.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr Icc_subset_Ici_self]; exact isCompact_Icc
    let D : Set (Quotient sO) := Quotient.mk sO '' K
    have : CompactSpace D :=
      isCompact_iff_compactSpace.mp (hK.image (@continuous_quotient_mk' _ _ sO))
    have hD_maps : ∀ y : D, invFun y.val ∈ closedBall b R := by
      rintro ⟨_, ⟨z, ⟨_, hzR⟩, rfl⟩⟩; simpa [invFun, mem_closedBall] using hzR
    let eR : D ≃ₜ closedBall b R := Continuous.homeoOfEquivCompactToT2
      (f := { toFun := fun y ↦ ⟨invFun y.val, hD_maps y⟩
              invFun := fun x ↦ ⟨toFun x.val, by
                have hdx : dist b x.val ≤ R := by rw [dist_comm]; exact mem_closedBall.mp x.property
                by_cases h : x.val = b
                · exact ⟨(γ₀, ⟨0, le_rfl⟩), ⟨trivial, hR.le⟩, by simp [toFun, h]⟩
                · exact ⟨(GeodesicRay.ofPoint b x.val h, ⟨dist b x.val, dist_nonneg⟩),
                    ⟨trivial, hdx⟩, by simp [toFun, h]⟩⟩
              left_inv := fun y ↦ Subtype.ext (hright y.val)
              right_inv := fun x ↦ Subtype.ext (hleft x.val) })
      (((Continuous.quotient_lift (GeodesicRay.continuous_eval b) _).comp
        continuous_subtypeVal).subtype_mk hD_maps)
    refine (continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp
      eR.symm.continuous) : ContinuousOn toFun (closedBall b R)).continuousAt <|
      mem_of_superset (ball_mem_nhds x₀ one_pos) fun x hx ↦ by
        rw [mem_closedBall]; linarith [mem_ball.mp hx, dist_triangle x x₀ b, dist_comm x₀ b]
  ⟨⟨toFun, invFun, hleft, hright⟩, hto_cont,
    Continuous.quotient_lift (GeodesicRay.continuous_eval b) _⟩

@[simp] theorem visualOpenConeHomeomorph_symm_mk [Nontrivial X] [ProperSpace X] [IsStraightSpace X]
    (b : X) (z : GeodesicRay b × Ici (0 : ℝ)) :
    (visualOpenConeHomeomorph b).symm (Quotient.mk (openConeSetoid (GeodesicRay b)) z) =
      z.1 z.2 := rfl

@[simp] theorem visualOpenConeHomeomorph_apply_ray [Nontrivial X] [ProperSpace X]
    [IsStraightSpace X] (b : X) (γ : GeodesicRay b) (t : Ici (0 : ℝ)) :
    visualOpenConeHomeomorph b (γ t) = Quotient.mk (openConeSetoid (GeodesicRay b)) (γ, t) := by
  apply (visualOpenConeHomeomorph b).symm.injective; simp

/-- Convergence criterion to `visualBoundaryEmb b γ`: `visualEmb b (f i)` converges to
`visualBoundaryEmb b γ` iff `dist b (f i) → ∞` and `GeodesicRay.ofPoint b (f i)` converges to
`γ`. -/
theorem tendsto_visualEmb_boundary_iff [IsStraightSpace X] {b : X}
    {ι : Type*} {l : Filter ι} {f : ι → X} {γ : GeodesicRay b} :
    Tendsto (fun i ↦ visualEmb b (f i)) l (𝓝 (visualBoundaryEmb b γ)) ↔
      Tendsto (fun i ↦ dist b (f i)) l atTop ∧
        ∀ U ∈ 𝓝 γ, ∀ᶠ i in l, ∃ h : f i ≠ b, GeodesicRay.ofPoint b (f i) h ∈ U := by
  refine ⟨fun hlim ↦ ⟨Filter.tendsto_atTop.mpr fun M ↦ ?_, fun U hU ↦ ?_⟩, fun ⟨hdist, hdir⟩ ↦ ?_⟩
  · have hrad : Tendsto (fun i ↦ dist b (f i) / (1 + dist b (f i))) l (𝓝 (1 : ℝ)) := by
      simpa [Function.comp_def, visualBoundaryEmb_def] using
        (continuous_subtypeVal.comp (continuous_visualRadius b)).continuousAt.tendsto.comp hlim
    set M' : ℝ := max 1 M; have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_left 1 M)
    filter_upwards [hrad (Ioi_mem_nhds (visualRadialParam_lt_one M' hM'.le))] with i hi
    linarith [(div_lt_div_iff₀ (by linarith)
      (by linarith [dist_nonneg (x := b) (y := f i)] : (0 : ℝ) < 1 + dist b (f i))).mp hi,
      le_max_right (1 : ℝ) M]
  · obtain ⟨V, hVU, hVopen, hγV⟩ := _root_.mem_nhds_iff.mp hU
    have hO : (fun p : GeodesicRay b × Icc (0 : ℝ) 1 ↦ visualMk b p.1 p.2) ''
        (V ×ˢ {r : Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < (r : ℝ)}) ∈ 𝓝 (visualBoundaryEmb b γ) :=
      (isOpen_visualMk_image hVopen (by norm_num)).mem_nhds
        ⟨(γ, ⟨1, right_mem_Icc.mpr zero_le_one⟩), ⟨hγV, by norm_num⟩, rfl⟩
    filter_upwards [hlim hO] with i ⟨z, ⟨hzV, hzhalf⟩, hpeq⟩
    dsimp only at hpeq; have hzhalf' : (1 / 2 : ℝ) < (z.2 : ℝ) := hzhalf
    have hfb : f i ≠ b := fun h ↦ by
      rw [h, visualEmb_base] at hpeq; linarith [visualMk_eq_visualBase_iff.mp hpeq]
    rw [visualEmb_of_ne b hfb] at hpeq
    exact (visualMk_eq_visualMk_iff.mp hpeq).elim
      (fun ⟨hray, _⟩ ↦ ⟨hfb, hVU (hray ▸ hzV)⟩) fun ⟨h0, _⟩ ↦ by linarith
  · rw [_root_.tendsto_nhds]; intro O hO hγO
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
      ((hO.preimage (continuous_visualMk b)).mem_nhds
        (show (γ, (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)) ∈ _ from hγO))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    set c : ℝ := max (1 / 2) (1 - ε / 2)
    have h1mc : 0 < 1 - c := sub_pos.mpr (max_lt (by norm_num) (by linarith))
    filter_upwards [hdist (Ioi_mem_atTop (c / (1 - c))), hdir U hU] with i hdi ⟨hfb, hrayU⟩
    change visualEmb b (f i) ∈ O; rw [visualEmb_of_ne b hfb]
    refine hUV (show (GeodesicRay.ofPoint b (f i) hfb,
        visualRadialParam (dist b (f i)) dist_nonneg) ∈ U ×ˢ V from ⟨hrayU, hball ?_⟩)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hgt : c < dist b (f i) / (1 + dist b (f i)) :=
      (lt_div_iff₀ (by linarith [dist_nonneg (x := b) (y := f i)])).mpr
        (by linarith [(div_lt_iff₀ h1mc).mp hdi])
    have hlt1 : dist b (f i) / (1 + dist b (f i)) < 1 :=
      visualRadialParam_lt_one (dist b (f i)) dist_nonneg
    change |dist b (f i) / (1 + dist b (f i)) - 1| < ε
    rw [abs_of_neg (sub_neg.mpr hlt1)]; linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

/-- Along any ray `γ` from `b`, `visualEmb b (γ.line t)` converges to `visualBoundaryEmb b γ`. -/
theorem tendsto_visualEmb_line [IsStraightSpace X] (b : X) (γ : GeodesicRay b) :
    Tendsto (fun t : ℝ ↦ visualEmb b (γ.line t)) atTop (𝓝 (visualBoundaryEmb b γ)) := by
  rw [tendsto_visualEmb_boundary_iff]
  refine ⟨tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp; rw [show γ.line t = γ ⟨t, ht⟩ from γ.line_of_nonneg ht]
      exact (γ.dist_base_apply ⟨t, ht⟩).symm),
    fun U hU ↦ (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_⟩
  have hline : γ.line t = γ ⟨t, ht.le⟩ := γ.line_of_nonneg ht.le
  have hne : γ.line t ≠ b := fun h ↦
    ht.ne (by simpa [← hline, h] using γ.dist_base_apply ⟨t, ht.le⟩)
  exact ⟨hne, by rw [show GeodesicRay.ofPoint b (γ.line t) hne = γ by
    simpa [hline] using GeodesicRay.ofPoint_apply_ray γ ht (hline ▸ hne)]; exact mem_of_mem_nhds hU⟩

/-- `Metric.visualBoundaryEmb b` is a closed embedding in any proper metric space. -/
theorem isClosedEmbedding_visualBoundaryEmb [ProperSpace X] (b : X) :
    IsClosedEmbedding (visualBoundaryEmb b) :=
  (continuous_visualBoundaryEmb b).isClosedEmbedding (injective_visualBoundaryEmb b)

/-- In a proper straight space, `Metric.visualEmb b : X → VisualCompactification b` is a
Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_visualEmb [ProperSpace X] [IsStraightSpace X] (b : X) :
    TopologicalSpace.IsHausdorffCompactification (visualEmb b) := by
  have hcont : Continuous (visualEmb b) := by
    by_cases hnt : Nontrivial X
    · let φ : Ici (0 : ℝ) → Icc (0 : ℝ) 1 := fun t ↦ visualRadialParam t.val t.property
      have hφ : Continuous φ := (Continuous.div continuous_subtypeVal
        (continuous_const.add continuous_subtypeVal) fun t ↦ by
          have ht : 0 ≤ (t : ℝ) := t.property; change (1 : ℝ) + t.val ≠ 0; linarith).subtype_mk _
      let j : Quotient (openConeSetoid (GeodesicRay b)) → VisualCompactification b :=
        Quotient.lift (fun z ↦ visualMk b z.1 (φ z.2)) fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl)
          fun ⟨h1, h2⟩ ↦ visualMk_eq_visualMk_iff.mpr (Or.inr ⟨by simp [φ, h1], by simp [φ, h2]⟩)
      rw [show visualEmb b = j ∘ visualOpenConeHomeomorph b from funext fun x ↦ by
        obtain ⟨y, rfl⟩ := (visualOpenConeHomeomorph b).symm.surjective x
        induction y using Quotient.ind with
        | _ z => simp [visualEmb_apply_ray]; rfl]
      exact (Continuous.quotient_lift
        ((continuous_visualMk b).comp (continuous_id.prodMap hφ)) _).comp
        (visualOpenConeHomeomorph b).continuous
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      exact continuous_of_discreteTopology
  have hemb := (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont (injective_visualEmb b)
    fun U hU ↦ isOpen_iff_forall_mem_open.mpr <| by
      rintro _ ⟨x₀, hx₀, rfl⟩
      set R : ℝ := dist b x₀ + 1; have hR : 0 < R := by linarith [dist_nonneg (x := b) (y := x₀)]
      let C := visualEmb b '' (closedBall b R \ (U ∩ ball b R))
      have hC : IsClosed C :=
        (((isCompact_closedBall b R).diff (hU.inter isOpen_ball)).image hcont).isClosed
      refine ⟨(visualRadius b ⁻¹' {r : Icc (0 : ℝ) 1 | (r : ℝ) < R / (1 + R)}) \ C, ?_,
        ((isOpen_lt continuous_subtypeVal continuous_const).preimage
          (continuous_visualRadius b)).sdiff hC, ?_, ?_⟩
      · rintro z ⟨hzr, hzC⟩
        have hzr1 : (visualRadius b z : ℝ) < 1 :=
          lt_trans hzr ((div_lt_one (by linarith)).mpr (by linarith))
        obtain ⟨x, rfl⟩ : z ∈ range (visualEmb b) := by
          by_contra hnot
          rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hnot with ⟨γ, rfl⟩
          exact hzr1.ne rfl
        have hdx : dist b x < R := by
          linarith [(div_lt_div_iff₀ (by linarith [dist_nonneg (x := b) (y := x)])
            (by linarith)).mp (by simpa using hzr : dist b x / (1 + dist b x) < R / (1 + R))]
        by_contra hnotU
        exact hzC ⟨x, ⟨mem_closedBall.mpr (by rw [dist_comm]; exact hdx.le),
          fun h ↦ hnotU ⟨x, h.1, rfl⟩⟩, rfl⟩
      · simp only [mem_preimage, mem_ofPred_eq, visualRadius_visualEmb, visualRadialParam_val]
        exact (div_lt_div_iff₀ (by linarith [dist_nonneg (x := b) (y := x₀)])
          (by linarith)).mpr (by linarith)
      · rintro ⟨x, ⟨_, hxnot⟩, heq⟩; obtain rfl := injective_visualEmb b heq
        exact hxnot ⟨hx₀, mem_ball.mpr (by rw [dist_comm]; linarith)⟩).isEmbedding
  exact ⟨inferInstance, inferInstance,
    { toIsInducing := hemb.isInducing, injective := hemb.injective, dense := fun z ↦ by
        by_cases hz : z ∈ range (visualEmb b)
        · exact subset_closure hz
        · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz with ⟨γ, rfl⟩
          exact mem_closure_of_tendsto (tendsto_visualEmb_line b γ)
            (Eventually.of_forall fun _ ↦ mem_range_self _) }⟩

/-- Bundled visual Hausdorff compactification of a proper straight space centered at `b`. -/
noncomputable def visualCompactification [ProperSpace X] [IsStraightSpace X] (b : X) :
    TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_visualEmb b)

@[simp] theorem visualCompactification_emb [ProperSpace X] [IsStraightSpace X] (b : X) :
    (visualCompactification b).emb = visualEmb b := rfl

/-- The range of `Metric.visualBoundaryEmb b` equals `(visualCompactification b).remainder`. -/
theorem range_visualBoundaryEmb [ProperSpace X] [IsStraightSpace X] (b : X) :
    range (visualBoundaryEmb b) = (visualCompactification b).remainder :=
  range_visualBoundaryEmb_eq_compl_range_visualEmb b

/-- Homeomorphism between `Metric.GeodesicRay b` and `(visualCompactification b).remainder`. -/
noncomputable def visualBoundaryHomeomorph [ProperSpace X] [IsStraightSpace X] (b : X) :
    GeodesicRay b ≃ₜ (visualCompactification b).remainder :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun γ ↦ ⟨visualBoundaryEmb b γ, (range_visualBoundaryEmb b).subset ⟨γ, rfl⟩⟩)
      ⟨fun _ _ h ↦ injective_visualBoundaryEmb b (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ let ⟨γ, hγ⟩ := (range_visualBoundaryEmb b).symm.subset hy
          ⟨γ, Subtype.ext hγ⟩⟩)
    ((continuous_visualBoundaryEmb b).subtype_mk _)

@[simp] theorem visualBoundaryHomeomorph_apply [ProperSpace X] [IsStraightSpace X] (b : X)
    (γ : GeodesicRay b) :
    ((visualBoundaryHomeomorph b γ).val : VisualCompactification b) = visualBoundaryEmb b γ := rfl
end VisualCompactificationMain
end Metric
