module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Geometry.Manifold.SMulGroupoid
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Local Metric Isometries, Lipschitz Path Lifting, and Complete Uniformization

This module develops local metric isometries, uniform local isometry radii, unique Lipschitz path
lifting on complete metric spaces, the covering and global isometry theorems into locally
Lipschitz-star-shaped spaces, and Kleinian uniformization of complete metric `(G, X)`-manifolds.

## Main declarations

- `Metric.IsLocalMetricIsometry`, `Metric.HasUniformLocalIsometryRadius`,
  `Metric.IsLocalMetricIsometry.localBallIsometryEquiv`,
  `Metric.IsLocalMetricIsometry.localBallOpenPartialHomeomorph`
- `Metric.IsLocalMetricIsometry.lipschitzWith_of_lift`, `Metric.IsLocalMetricIsometry.eq_of_lift`,
  `Metric.IsLocalMetricIsometry.existsUnique_continuous_lift_Icc`,
  `Metric.IsLocalMetricIsometry.lipschitzLift`
- `Metric.IsLocallyLipschitzStarShaped`, `Metric.IsLocalMetricIsometry.isCoveringMap`,
  `Metric.IsLocalMetricIsometry.isHomeomorph`, `Metric.IsLocalMetricIsometry.exists_isometryEquiv`
- `TauCeti.devHomeomorph`, `TauCeti.holonomy_injective_of_complete`,
  `TauCeti.isQuotientCoveringMap_holonomyQuotient`, `TauCeti.uniformizationHomeomorph`,
  `TauCeti.exists_chartedSpace_hasGroupoid_smulGroupoid_of_complete`
-/

public section
open Function Set Filter Topology
open scoped NNReal ENNReal

namespace Metric
/-! ### 1. Local metric isometries and uniform local isometry radius -/
section LocalMetricIsometry
variable {E Y Z : Type*} [MetricSpace E] [MetricSpace Y] [MetricSpace Z]
/-- `f : E → Y` is a *local metric isometry* if around every `e : E` some `r > 0` maps `ball e r`
onto `ball (f e) r` while preserving pairwise distances. -/
@[expose] def IsLocalMetricIsometry (f : E → Y) : Prop :=
  ∀ e : E, ∃ r > 0, f '' ball e r = ball (f e) r ∧
    ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b

/-- Definitional characterization of `IsLocalMetricIsometry`. -/
@[grind =] theorem isLocalMetricIsometry_iff {f : E → Y} : IsLocalMetricIsometry f ↔
    ∀ e : E, ∃ r > 0, f '' ball e r = ball (f e) r ∧
      ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b := Iff.rfl

private lemma ball_image_and_dist_of_le {f : E → Y} {e : E} {r r' : ℝ} (hr' : 0 < r')
    (hle : r' ≤ r) (himg : f '' ball e r = ball (f e) r)
    (hdist : ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b) :
    f '' ball e r' = ball (f e) r' ∧
      ∀ a ∈ ball e r', ∀ b ∈ ball e r', dist (f a) (f b) = dist a b := by
  have hdist' : ∀ a ∈ ball e r', ∀ b ∈ ball e r', dist (f a) (f b) = dist a b :=
    fun a ha b hb ↦ hdist a (ball_subset_ball hle ha) b (ball_subset_ball hle hb)
  refine ⟨Subset.antisymm ?_ fun y hy ↦ ?_, hdist'⟩
  · rintro _ ⟨a, ha, rfl⟩; rwa [mem_ball, hdist' a ha e (mem_ball_self hr')]
  · obtain ⟨a, ha, rfl⟩ : y ∈ f '' ball e r := himg.symm ▸ ball_subset_ball hle hy
    exact ⟨a, by rwa [mem_ball, ← hdist a ha e (mem_ball_self (hr'.trans_le hle))], rfl⟩

private noncomputable def ballIsometryEquivOf {f : E → Y} {e : E} {r : ℝ}
    (himg : f '' ball e r = ball (f e) r)
    (hdist : ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b) :
    ball e r ≃ᵢ ball (f e) r :=
  have hmaps : MapsTo f (ball e r) (ball (f e) r) := fun _ ha ↦ himg ▸ mem_image_of_mem f ha
  have hiso : Isometry (hmaps.restrict f _ _) :=
    Isometry.of_dist_eq fun a b ↦ hdist a.val a.property b.val b.property
  ⟨Equiv.ofBijective (hmaps.restrict f _ _) ⟨hiso.injective, fun y ↦ by
    obtain ⟨a, ha, hfa⟩ : y.val ∈ f '' ball e r := himg.symm ▸ y.property
    exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩, hiso⟩

/-- The identity map on any metric space is a local metric isometry. -/
protected theorem IsLocalMetricIsometry.id : IsLocalMetricIsometry (id : E → E) :=
  fun _ ↦ ⟨1, one_pos, image_id _, fun _ _ _ _ ↦ rfl⟩

/-- Every global isometric equivalence is a local metric isometry. -/
theorem _root_.IsometryEquiv.isLocalMetricIsometry (Φ : E ≃ᵢ Y) : IsLocalMetricIsometry Φ :=
  fun e ↦ ⟨1, one_pos, Φ.image_ball e 1, fun a _ b _ ↦ Φ.dist_eq a b⟩

/-- Local metric isometries are closed under composition. -/
theorem IsLocalMetricIsometry.comp {g : Y → Z} {f : E → Y} (hg : IsLocalMetricIsometry g)
    (hf : IsLocalMetricIsometry f) : IsLocalMetricIsometry (g ∘ f) := fun e ↦ by
  obtain ⟨r₁, hr₁, himg₁, hdist₁⟩ := hf e; obtain ⟨r₂, hr₂, himg₂, hdist₂⟩ := hg (f e)
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  obtain ⟨himg₁', hdist₁'⟩ := ball_image_and_dist_of_le hr (min_le_left _ _) himg₁ hdist₁
  obtain ⟨himg₂', hdist₂'⟩ := ball_image_and_dist_of_le hr (min_le_right _ _) himg₂ hdist₂
  refine ⟨min r₁ r₂, hr, by rw [image_comp, himg₁', himg₂']; rfl, fun a ha b hb ↦ ?_⟩
  simp only [Function.comp_apply, hdist₂' (f a) (himg₁' ▸ mem_image_of_mem f ha)
    (f b) (himg₁' ▸ mem_image_of_mem f hb), hdist₁' a ha b hb]

/-- Open-subspace inclusions `Subtype.val : U → E` (`U : Opens E`) are local metric isometries. -/
theorem _root_.TopologicalSpace.Opens.isLocalMetricIsometry_subtypeVal
    (U : TopologicalSpace.Opens E) : IsLocalMetricIsometry (Subtype.val : U → E) := fun u ↦ by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp U.isOpen u.val u.property
  exact ⟨r, hr, Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha)
    (fun x hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩), fun _ _ _ _ ↦ rfl⟩

/-- Chosen radius `r > 0` around `e` mapping `ball e r` isometrically onto `ball (f e) r`. -/
noncomputable def IsLocalMetricIsometry.localBallRadius {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) : ℝ := (hf e).choose

/-- The chosen local isometry radius `hf.localBallRadius e` is strictly positive. -/
theorem IsLocalMetricIsometry.localBallRadius_pos {f : E → Y} (hf : IsLocalMetricIsometry f)
    (e : E) : 0 < hf.localBallRadius e := (hf e).choose_spec.1

/-- `f` maps `ball e (hf.localBallRadius e)` onto `ball (f e) (hf.localBallRadius e)`. -/
theorem IsLocalMetricIsometry.image_ball_localBallRadius {f : E → Y} (hf : IsLocalMetricIsometry f)
    (e : E) : f '' ball e (hf.localBallRadius e) = ball (f e) (hf.localBallRadius e) :=
  (hf e).choose_spec.2.1

/-- `f` preserves pairwise distances on `ball e (hf.localBallRadius e)`. -/
theorem IsLocalMetricIsometry.dist_eq_on_localBallRadius {f : E → Y} (hf : IsLocalMetricIsometry f)
    (e : E) {a b : E} (ha : a ∈ ball e (hf.localBallRadius e))
    (hb : b ∈ ball e (hf.localBallRadius e)) : dist (f a) (f b) = dist a b :=
  (hf e).choose_spec.2.2 a ha b hb

/-- Around each `e : E`, a local metric isometry restricts to an isometric equivalence
`Metric.ball e r ≃ᵢ Metric.ball (f e) r` (`r = hf.localBallRadius e`). -/
noncomputable def IsLocalMetricIsometry.localBallIsometryEquiv {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) :
    ball e (hf.localBallRadius e) ≃ᵢ ball (f e) (hf.localBallRadius e) :=
  ballIsometryEquivOf (hf.image_ball_localBallRadius e)
    (fun _ ha _ hb ↦ hf.dist_eq_on_localBallRadius e ha hb)

/-- Coercion of `hf.localBallIsometryEquiv e a` to `Y` is `f a.1`. -/
@[simp] theorem IsLocalMetricIsometry.coe_localBallIsometryEquiv_apply {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) (a : ball e (hf.localBallRadius e)) :
    ((hf.localBallIsometryEquiv e a : ball (f e) (hf.localBallRadius e)) : Y) = f a.val := by
  rw [localBallIsometryEquiv, ballIsometryEquivOf]; rfl

/-- Applying `f` to the inverse `(hf.localBallIsometryEquiv e).symm y` recovers `y.1`. -/
theorem IsLocalMetricIsometry.apply_coe_localBallIsometryEquiv_symm {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) (y : ball (f e) (hf.localBallRadius e)) :
    f ((hf.localBallIsometryEquiv e).symm y : E) = y.val :=
  congrArg Subtype.val ((hf.localBallIsometryEquiv e).apply_symm_apply y)

/-- The inverse `localBallIsometryEquiv` sends the ball center `f e` back to `e`. -/
@[simp] theorem IsLocalMetricIsometry.coe_localBallIsometryEquiv_symm_self {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) : ((hf.localBallIsometryEquiv e).symm
      ⟨f e, mem_ball_self (hf.localBallRadius_pos e)⟩ : E) = e := by
  have h : hf.localBallIsometryEquiv e ⟨e, mem_ball_self (hf.localBallRadius_pos e)⟩ = _ :=
    Subtype.ext rfl
  exact congrArg Subtype.val ((hf.localBallIsometryEquiv e).symm_apply_eq.mpr h.symm)

/-- Around each `e : E`, a local metric isometry yields an explicit `OpenPartialHomeomorph E Y`
with source `Metric.ball e r` and target `Metric.ball (f e) r` (`r = hf.localBallRadius e`). -/
@[expose] noncomputable def IsLocalMetricIsometry.localBallOpenPartialHomeomorph {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) : OpenPartialHomeomorph E Y where
  toFun := f; source := ball e (hf.localBallRadius e); target := ball (f e) (hf.localBallRadius e)
  invFun y := let _ := Classical.propDecidable (y ∈ ball (f e) (hf.localBallRadius e))
    if hy : y ∈ ball (f e) (hf.localBallRadius e) then
      ((hf.localBallIsometryEquiv e).symm ⟨y, hy⟩ : E) else e
  map_source' _ ha := hf.image_ball_localBallRadius e ▸ mem_image_of_mem f ha
  map_target' y hy := by
    dsimp only; rw [dite_eq_left hy]; exact ((hf.localBallIsometryEquiv e).symm ⟨y, hy⟩).property
  left_inv' a ha := by
    have hfa : f a ∈ ball (f e) (hf.localBallRadius e) :=
      hf.image_ball_localBallRadius e ▸ mem_image_of_mem f ha
    dsimp only; rw [dite_eq_left hfa]
    have hΦ : hf.localBallIsometryEquiv e ⟨a, ha⟩ = ⟨f a, hfa⟩ :=
      Subtype.ext (hf.coe_localBallIsometryEquiv_apply e ⟨a, ha⟩)
    exact congrArg Subtype.val ((hf.localBallIsometryEquiv e).symm_apply_eq.mpr hΦ.symm)
  right_inv' y hy := by
    dsimp only; rw [dite_eq_left hy]; exact hf.apply_coe_localBallIsometryEquiv_symm e ⟨y, hy⟩
  open_source := isOpen_ball; open_target := isOpen_ball
  continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtypeVal.comp (hf.localBallIsometryEquiv e).continuous).congr fun a ↦
      hf.coe_localBallIsometryEquiv_apply e a
  continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtypeVal.comp (hf.localBallIsometryEquiv e).symm.continuous).congr fun y ↦ by
      change ((hf.localBallIsometryEquiv e).symm y : E) = _
      dsimp only [domRestrict_apply]; rw [dite_eq_left y.property]

/-- The underlying function of `hf.localBallOpenPartialHomeomorph e` is `f`. -/
@[simp] theorem IsLocalMetricIsometry.coe_localBallOpenPartialHomeomorph {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) : ⇑(hf.localBallOpenPartialHomeomorph e) = f := rfl

/-- The source of `hf.localBallOpenPartialHomeomorph e` is `ball e (hf.localBallRadius e)`. -/
@[simp] theorem IsLocalMetricIsometry.localBallOpenPartialHomeomorph_source {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) :
    (hf.localBallOpenPartialHomeomorph e).source = ball e (hf.localBallRadius e) := rfl

/-- The target of `hf.localBallOpenPartialHomeomorph e` is `ball (f e) (hf.localBallRadius e)`. -/
@[simp] theorem IsLocalMetricIsometry.localBallOpenPartialHomeomorph_target {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) :
    (hf.localBallOpenPartialHomeomorph e).target = ball (f e) (hf.localBallRadius e) := rfl

/-- Every point `e : E` belongs to the source of `hf.localBallOpenPartialHomeomorph e`. -/
theorem IsLocalMetricIsometry.mem_localBallOpenPartialHomeomorph_source {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) : e ∈ (hf.localBallOpenPartialHomeomorph e).source :=
  mem_ball_self (hf.localBallRadius_pos e)

/-- The inverse of `hf.localBallOpenPartialHomeomorph e` sends `f e` back to `e`. -/
@[simp] theorem IsLocalMetricIsometry.localBallOpenPartialHomeomorph_symm_self {f : E → Y}
    (hf : IsLocalMetricIsometry f) (e : E) :
    (hf.localBallOpenPartialHomeomorph e).symm (f e) = e :=
  (hf.localBallOpenPartialHomeomorph e).left_inv (hf.mem_localBallOpenPartialHomeomorph_source e)

/-- Every local metric isometry is a local homeomorphism. -/
theorem IsLocalMetricIsometry.isLocalHomeomorph {f : E → Y} (hf : IsLocalMetricIsometry f) :
    IsLocalHomeomorph f :=
  fun e ↦ ⟨hf.localBallOpenPartialHomeomorph e, hf.mem_localBallOpenPartialHomeomorph_source e, rfl⟩

/-- Every local metric isometry is continuous. -/
theorem IsLocalMetricIsometry.continuous {f : E → Y} (hf : IsLocalMetricIsometry f) :
    Continuous f := hf.isLocalHomeomorph.continuous

/-- Every local metric isometry is an open map. -/
theorem IsLocalMetricIsometry.isOpenMap {f : E → Y} (hf : IsLocalMetricIsometry f) :
    IsOpenMap f := hf.isLocalHomeomorph.isOpenMap

/-- `f : E → Y` has *uniform local isometry radius* `r` if `0 < r` and every `ball e r` maps
isometrically onto `ball (f e) r`. -/
@[expose] def HasUniformLocalIsometryRadius (f : E → Y) (r : ℝ) : Prop :=
  0 < r ∧ ∀ e : E, f '' ball e r = ball (f e) r ∧
    ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b

/-- Definitional characterization of `HasUniformLocalIsometryRadius`. -/
@[grind =] theorem hasUniformLocalIsometryRadius_iff {f : E → Y} {r : ℝ} :
    HasUniformLocalIsometryRadius f r ↔ 0 < r ∧ ∀ e : E, f '' ball e r = ball (f e) r ∧
      ∀ a ∈ ball e r, ∀ b ∈ ball e r, dist (f a) (f b) = dist a b := Iff.rfl

/-- Any map with a uniform local isometry radius is a local metric isometry. -/
theorem HasUniformLocalIsometryRadius.isLocalMetricIsometry {f : E → Y} {r : ℝ}
    (hf : HasUniformLocalIsometryRadius f r) : IsLocalMetricIsometry f :=
  fun e ↦ ⟨r, hf.1, (hf.2 e).1, (hf.2 e).2⟩

/-- Shrinking a uniform local isometry radius `r` to any `0 < r' ≤ r` preserves the property. -/
theorem HasUniformLocalIsometryRadius.of_le {f : E → Y} {r r' : ℝ}
    (hf : HasUniformLocalIsometryRadius f r) (hr' : 0 < r') (hle : r' ≤ r) :
    HasUniformLocalIsometryRadius f r' :=
  ⟨hr', fun e ↦ ball_image_and_dist_of_le hr' hle (hf.2 e).1 (hf.2 e).2⟩

/-- Isometric equivalence `ball e r ≃ᵢ ball (f e) r` for uniform local isometry radius `r`. -/
noncomputable def HasUniformLocalIsometryRadius.ballIsometryEquiv {f : E → Y} {r : ℝ}
    (hf : HasUniformLocalIsometryRadius f r) (e : E) : ball e r ≃ᵢ ball (f e) r :=
  ballIsometryEquivOf (hf.2 e).1 (hf.2 e).2

/-- **Uniform-radius local metric isometries are covering maps** over open balls of radius `r / 2`
(without any local connectedness hypothesis on `Y`). -/
theorem HasUniformLocalIsometryRadius.isCoveringMap
    {f : E → Y} {r : ℝ} (hf : HasUniformLocalIsometryRadius f r) : IsCoveringMap f := fun y₀ ↦ by
  have hr2 : 0 < r / 2 := half_pos hf.1
  have hf2 : HasUniformLocalIsometryRadius f (r / 2) := hf.of_le hr2 (half_lt_self hf.1).le
  have hinj : IsLocallyInjective f := hf.isLocalMetricIsometry.isLocalHomeomorph.isLocallyInjective
  have : DiscreteTopology (f ⁻¹' {y₀}) := (hinj.isDiscrete_preimage_singleton y₀).to_subtype
  have hex (x : E) (hx : f x ∈ ball y₀ (r / 2)) : ∃ e₀ : f ⁻¹' {y₀}, x ∈ ball e₀.val (r / 2) := by
    obtain ⟨e, he_ball, hfe⟩ : y₀ ∈ f '' ball x (r / 2) :=
      (hf2.2 x).1.symm ▸ by rwa [mem_ball, dist_comm]
    exact ⟨⟨e, hfe⟩, by rwa [mem_ball, dist_comm]⟩
  by_cases hF : (f ⁻¹' {y₀}).Nonempty
  · have : Nonempty (Y → E) := ⟨fun _ ↦ hF.some⟩; have : Nonempty (f ⁻¹' {y₀}) := hF.to_subtype
    refine (IsEvenlyCovered.of_trivialization
      (t := isOpen_ball.trivializationDiscrete (fun e₀ : f ⁻¹' {y₀} ↦ ball e₀.val (r / 2))
        (ball y₀ (r / 2))
        (fun e₀ W hWU ↦ ⟨fun hW ↦ (hf.isLocalMetricIsometry.continuous.isOpen_preimage W hW).inter
            isOpen_ball, fun hW ↦ ?_⟩)
        (fun e₀ a ha b hb hfab ↦ dist_eq_zero.mp
          (((hf2.2 e₀.val).2 a ha b hb).symm.trans (dist_eq_zero.mpr hfab)))
        (fun e₀ y hy ↦ (hf2.2 e₀.val).1.symm ▸ ((mem_singleton_iff.mp e₀.property).symm ▸ hy))
        (fun e₁ e₂ hne ↦ disjoint_left.mpr fun x hx1 hx2 ↦ hne <| Subtype.ext <| by
          have he2 : e₂.val ∈ ball e₁.val r := by
            rw [mem_ball] at hx1 hx2 ⊢; linarith [dist_triangle_left e₂.val e₁.val x]
          refine dist_eq_zero.mp (((hf.2 e₁.val).2 e₁.val
            (mem_ball_self hf.1) e₂.val he2).symm.trans ?_)
          rw [mem_singleton_iff.mp e₁.property, mem_singleton_iff.mp e₂.property, dist_self])
        (fun x hx ↦ let ⟨e₀, he₀⟩ := hex x hx; mem_iUnion.mpr ⟨e₀, he₀⟩))
      (mem_ball_self hr2)).to_isEvenlyCovered_preimage
    · convert hf.isLocalMetricIsometry.isOpenMap _ hW
      ext y; refine ⟨fun hyW ↦ ?_, by rintro ⟨a, ⟨haW, _⟩, rfl⟩; exact haW⟩
      obtain ⟨a, ha, rfl⟩ : y ∈ f '' ball e₀.val (r / 2) :=
        (hf2.2 e₀.val).1.symm ▸ ((mem_singleton_iff.mp e₀.property).symm ▸ hWU hyW)
      exact ⟨a, ⟨hyW, ha⟩, rfl⟩
  · have : IsEmpty (f ⁻¹' {y₀}) := isEmpty_coe_sort.mpr (not_nonempty_iff_eq_empty.mp hF)
    exact IsEvenlyCovered.of_preimage_eq_empty _ (isOpen_ball.mem_nhds (mem_ball_self hr2))
      (eq_empty_of_forall_notMem fun x hx ↦ let ⟨e₀, _⟩ := hex x hx; hF ⟨e₀.val, e₀.property⟩)

/-- Over any connected open neighborhood `U ⊆ ball y₀ (r / 2)` of `y₀`, each sheet
`ball e r ∩ f ⁻¹' U` (`f e = y₀`) coincides with `connectedComponentIn (f ⁻¹' U) e`. -/
theorem HasUniformLocalIsometryRadius.ball_inter_preimage_eq_connectedComponentIn
    {f : E → Y} {r : ℝ} (hf : HasUniformLocalIsometryRadius f r) {y₀ : Y} {U : Set Y}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hy₀ : y₀ ∈ U) (hU_sub : U ⊆ ball y₀ (r / 2))
    {e : E} (he : f e = y₀) : ball e r ∩ f ⁻¹' U = connectedComponentIn (f ⁻¹' U) e := by
  have hr2 : 0 < r / 2 := half_pos hf.1
  have hf2 : HasUniformLocalIsometryRadius f (r / 2) := hf.of_le hr2 (half_lt_self hf.1).le
  have hhalf : ball e r ∩ f ⁻¹' U = ball e (r / 2) ∩ f ⁻¹' U := Subset.antisymm
    (fun x ⟨hxr, hxU⟩ ↦ ⟨by
      rw [mem_ball, ← (hf.2 e).2 x hxr e (mem_ball_self hf.1), he]; exact hU_sub hxU, hxU⟩)
    (inter_subset_inter_left _ (ball_subset_ball (half_lt_self hf.1).le))
  let Φ := hf.ballIsometryEquiv e
  have hU_in_ball : U ⊆ ball (f e) r :=
    he.symm ▸ hU_sub.trans (ball_subset_ball (half_lt_self hf.1).le)
  let U' : Set (ball (f e) r) := Subtype.val ⁻¹' U
  have hU'_pre : IsPreconnected U' := isOpen_ball.isOpenEmbedding_subtypeVal.isInducing
    |>.isPreconnected_image.mp (by
      rw [Subset.antisymm (image_preimage_subset _ _) fun y hy ↦ ⟨⟨y, hU_in_ball hy⟩, hy, rfl⟩]
      exact hU_conn.isPreconnected)
  have h_img_eq : Subtype.val '' (Φ.symm '' U') = ball e r ∩ f ⁻¹' U := by
    ext x; refine ⟨?_, fun ⟨hxr, hxU⟩ ↦
      ⟨⟨x, hxr⟩, ⟨⟨f x, hU_in_ball hxU⟩, hxU, Φ.symm_apply_eq.mpr (Subtype.ext rfl)⟩, rfl⟩⟩
    rintro ⟨_, ⟨w, hwU, rfl⟩, rfl⟩; refine ⟨(Φ.symm w).property, ?_⟩
    have hfw : f (Φ.symm w).val = w.val := congrArg Subtype.val (Φ.apply_symm_apply w)
    simpa [U', hfw] using hwU
  have he_U : e ∈ f ⁻¹' U := by change f e ∈ U; rwa [he]
  refine Subset.antisymm ((h_img_eq ▸ (hU'_pre.image _ Φ.symm.continuous.continuousOn).image _
    continuous_subtypeVal.continuousOn).subset_connectedComponentIn ⟨mem_ball_self hf.1, he_U⟩
    inter_subset_right) ?_
  let A : Set E := ball e (r / 2) ∩ f ⁻¹' U
  let B : Set E := ⋃ (e' : E) (_ : f e' = y₀ ∧ e' ≠ e), ball e' (r / 2) ∩ f ⁻¹' U
  have hUpre := hU_open.preimage hf.isLocalMetricIsometry.continuous
  have hAB_disj : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨e', ⟨he'y, he'ne⟩, hxB'⟩ := mem_iUnion₂.mp hxB
    have he'_in : e' ∈ ball e r := by
      rw [mem_ball]; linarith [dist_triangle_left e' e x, mem_ball.mp hxA.1, mem_ball.mp hxB'.1]
    refine he'ne (dist_eq_zero.mp (((hf.2 e).2 e' he'_in e (mem_ball_self hf.1)).symm.trans ?_))
    rw [he'y, he, dist_self]
  have hcov : connectedComponentIn (f ⁻¹' U) e ⊆ A ∪ B := fun x hx ↦ by
    have hxU : f x ∈ U := connectedComponentIn_subset (f ⁻¹' U) e hx
    obtain ⟨e', he'_ball, hfe'⟩ : y₀ ∈ f '' ball x (r / 2) := (hf2.2 x).1.symm ▸
      mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp (hU_sub hxU))
    have hxe' : x ∈ ball e' (r / 2) ∩ f ⁻¹' U := ⟨by rwa [mem_ball, dist_comm], hxU⟩
    by_cases h_eq : e' = e
    · exact Or.inl (by dsimp only [A]; rwa [← h_eq])
    · exact Or.inr (mem_iUnion₂.mpr ⟨e', ⟨hfe', h_eq⟩, hxe'⟩)
  rw [hhalf]
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_ball.inter hUpre)
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball.inter hUpre) hAB_disj
    hcov ⟨e, mem_connectedComponentIn he_U, mem_ball_self hr2, he_U⟩

/-- Every connected component of `f ⁻¹' U` over a connected open neighborhood `U ⊆ ball y₀ (r / 2)`
of `y₀` equals a unique sheet `ball e r ∩ f ⁻¹' U` (`f e = y₀`). -/
theorem HasUniformLocalIsometryRadius.existsUnique_sheet_eq_connectedComponentIn
    {f : E → Y} {r : ℝ} (hf : HasUniformLocalIsometryRadius f r) {y₀ : Y} {U : Set Y}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hy₀ : y₀ ∈ U) (hU_sub : U ⊆ ball y₀ (r / 2))
    {x : E} (hx : x ∈ f ⁻¹' U) :
    ∃! e : E, f e = y₀ ∧ connectedComponentIn (f ⁻¹' U) x = ball e r ∩ f ⁻¹' U := by
  have hf2 : HasUniformLocalIsometryRadius f (r / 2) :=
    hf.of_le (half_pos hf.1) (half_lt_self hf.1).le
  obtain ⟨e₀, he₀_ball, hfe₀⟩ : y₀ ∈ f '' ball x (r / 2) := (hf2.2 x).1.symm ▸
    mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp (hU_sub hx))
  have hcomp₀ := hf.ball_inter_preimage_eq_connectedComponentIn hU_open hU_conn hy₀ hU_sub hfe₀
  have hx_in : x ∈ connectedComponentIn (f ⁻¹' U) e₀ := hcomp₀ ▸ ⟨ball_subset_ball
    (half_lt_self hf.1).le (by rwa [mem_ball, dist_comm]), hx⟩
  have hceq : connectedComponentIn (f ⁻¹' U) x = ball e₀ r ∩ f ⁻¹' U :=
    (connectedComponentIn_eq hx_in).symm.trans hcomp₀.symm
  refine ⟨e₀, ⟨hfe₀, hceq⟩, fun e' ⟨hfe', hce'⟩ ↦ ?_⟩
  have he'_in : e' ∈ ball e₀ r := by
    have : e' ∈ ball e' r ∩ f ⁻¹' U := ⟨mem_ball_self hf.1, by change f e' ∈ U; rwa [hfe']⟩
    exact (hceq.symm.trans hce' ▸ this).1
  refine dist_eq_zero.mp (((hf.2 e₀).2 e' he'_in e₀ (mem_ball_self hf.1)).symm.trans ?_)
  rw [hfe', hfe₀, dist_self]

end LocalMetricIsometry

/-! ### 2. Unique Lipschitz path lifting along local metric isometries -/
section LipschitzPathLifting
variable {E Y : Type*} [MetricSpace E] [MetricSpace Y] {f : E → Y}
private lemma exists_uniform_subdivision_localBall (hf : IsLocalMetricIsometry f) {T : ℝ}
    (hT : 0 ≤ T) {g : Icc (0 : ℝ) T → E} (hg : Continuous g) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hab : a < b) : ∃ N : ℕ, 0 < N ∧ ∀ k < N, ∃ c : Icc (0 : ℝ) T, ∀ s : Icc (0 : ℝ) T,
      s.val ∈ Icc (a + (k : ℝ) / N * (b - a)) (a + ((k + 1 : ℕ) : ℝ) / N * (b - a)) →
      g s ∈ ball (g c) (hf.localBallRadius (g c)) := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨η, hη_pos, hη⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds
    (c := fun t : Icc (0 : ℝ) T ↦ g ⁻¹' ball (g t) (hf.localBallRadius (g t)))
    isCompact_univ fun t _ ↦ ⟨t, hg.continuousAt.preimage_mem_nhds <|
      isOpen_ball.mem_nhds (mem_ball_self (hf.localBallRadius_pos (g t)))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos (sub_pos.mpr hab) hη_pos).trans hN)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  refine ⟨N, hN_pos, fun k hk ↦ ?_⟩
  have hk_le : (k : ℝ) / N ≤ 1 := (div_le_one hN_posR).mpr (Nat.cast_le.mpr hk.le)
  let tk : Icc (0 : ℝ) T := ⟨a + (k : ℝ) / N * (b - a),
    ⟨by nlinarith [show 0 ≤ (k : ℝ) / N by positivity], by nlinarith⟩⟩
  obtain ⟨c, hc⟩ := hη tk (mem_univ _)
  refine ⟨c, fun s hs ↦ hc ?_⟩
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith [hs.2, show a + ((k + 1 : ℕ) : ℝ) / N * (b - a) - tk.val = (b - a) / N by
    simp only [tk]; push_cast; ring,
    (div_lt_iff₀ hN_posR).mpr (by linarith [(div_lt_iff₀ hη_pos).mp hN] : b - a < η * N)]

/-- **Automatic Lipschitz regularity of continuous lifts.** Any continuous lift on `Icc (0 : ℝ) T`
(`0 ≤ T`) of a `K`-Lipschitz curve along a local metric isometry is `K`-Lipschitz. -/
theorem IsLocalMetricIsometry.lipschitzWith_of_lift (hf : IsLocalMetricIsometry f)
    {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0} {γ : Icc (0 : ℝ) T → Y} (hγ : LipschitzWith K γ)
    {γ_lift : Icc (0 : ℝ) T → E} (hcont : Continuous γ_lift)
    (hlift : ∀ t : Icc (0 : ℝ) T, f (γ_lift t) = γ t) : LipschitzWith K γ_lift := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  wlog hab : a.val ≤ b.val generalizing a b
  · rw [dist_comm (γ_lift a), dist_comm a]; exact this b a (le_of_not_ge hab)
  rcases hab.eq_or_lt with h_eq | h_lt
  · simp [Subtype.ext h_eq]
  obtain ⟨N, hN_pos, hsub⟩ :=
    exists_uniform_subdivision_localBall hf hT hcont a.property.1 b.property.2 h_lt
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hba_pos : 0 < b.val - a.val := sub_pos.mpr h_lt
  let τ : ℕ → Icc (0 : ℝ) T := fun k ↦ ⟨a.val + min 1 ((k : ℝ) / N) * (b.val - a.val),
    ⟨by nlinarith [a.property.1, show 0 ≤ min 1 ((k : ℝ) / N) by positivity],
      by nlinarith [b.property.2, min_le_left 1 ((k : ℝ) / N)]⟩⟩
  have hstep_dist : ∀ k < N, dist (γ_lift (τ k)) (γ_lift (τ (k + 1))) ≤ K * ((b.val - a.val) / N) :=
    fun k hk ↦ by
      obtain ⟨c, hc⟩ := hsub k hk
      have hτk : (τ k).val = a.val + (k : ℝ) / N * (b.val - a.val) := by
        simp only [τ, min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr hk.le))]
      have hτk1 : (τ (k + 1)).val = a.val + ((k + 1 : ℕ) : ℝ) / N * (b.val - a.val) := by
        simp only [τ, min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr hk))]
      have hle : (τ k).val ≤ (τ (k + 1)).val := by rw [hτk, hτk1]; gcongr; exact Nat.le_succ k
      rw [← hf.dist_eq_on_localBallRadius (γ_lift c) (hc _ ⟨hτk.symm.le, hτk1 ▸ hle⟩)
        (hc _ ⟨hτk ▸ hle, hτk1.le⟩), hlift, hlift]
      refine (hγ.dist_le_mul (τ k) (τ (k + 1))).trans ?_
      rw [dist_comm (τ k), Subtype.dist_eq, Real.dist_eq,
        show (τ (k + 1)).val - (τ k).val = (b.val - a.val) / N by rw [hτk1, hτk]; push_cast; ring,
        abs_of_pos (div_pos hba_pos hN_posR)]
  have htel : ∀ k ≤ N, dist (γ_lift (τ 0)) (γ_lift (τ k)) ≤
    K * ((k : ℝ) * ((b.val - a.val) / N)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      exact (dist_triangle _ (γ_lift (τ k)) _).trans
        ((add_le_add (ih (Nat.le_of_succ_le hk)) (hstep_dist k hk)).trans_eq (by push_cast; ring))
  have hfin := htel N le_rfl
  rw [show τ 0 = a from Subtype.ext (by simp [τ]),
    show τ N = b from Subtype.ext (by simp [τ, div_self hN_posR.ne']),
    mul_div_cancel₀ _ hN_posR.ne'] at hfin
  rwa [dist_comm a, Subtype.dist_eq, Real.dist_eq, abs_of_pos hba_pos]

/-- **Uniqueness of continuous path lifts.** Any two continuous lifts along a local metric isometry
`f : E → Y` on `Set.Icc (0 : ℝ) T` (`0 ≤ T`) that agree at `0` coincide everywhere. -/
theorem IsLocalMetricIsometry.eq_of_lift (hf : IsLocalMetricIsometry f)
    {T : ℝ} (hT : 0 ≤ T) {g₁ g₂ : Icc (0 : ℝ) T → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ t : Icc (0 : ℝ) T, f (g₁ t) = f (g₂ t))
    (h0 : g₁ ⟨0, left_mem_Icc.mpr hT⟩ = g₂ ⟨0, left_mem_Icc.mpr hT⟩) : g₁ = g₂ := by
  have : PreconnectedSpace (Icc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocalHomeomorph.isLocallyInjective
    hg₁ hg₂ (funext heq) ⟨0, left_mem_Icc.mpr hT⟩ h0

/-- **Global existence and uniqueness of Lipschitz path lifts on `[0, 1]`.** Every `K`-Lipschitz
curve `γ : Icc (0 : ℝ) 1 → Y` with `f e₀ = γ 0` lifts uniquely to a continuous curve in a complete
metric space `E` along a local metric isometry `f : E → Y`. -/
theorem IsLocalMetricIsometry.existsUnique_continuous_lift_Icc [CompleteSpace E]
    (hf : IsLocalMetricIsometry f) {K : ℝ≥0} {γ : Icc (0 : ℝ) 1 → Y} (hγ : LipschitzWith K γ)
    {e₀ : E} (he₀ : f e₀ = γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) :
    ∃! γ_lift : Icc (0 : ℝ) 1 → E, Continuous γ_lift ∧
      γ_lift ⟨0, left_mem_Icc.mpr zero_le_one⟩ = e₀ ∧ ∀ t : Icc (0 : ℝ) 1, f (γ_lift t) = γ t := by
  classical
  let S : Set ℝ := {T | ∃ hT : T ∈ Icc (0 : ℝ) 1, ∃ g : Icc (0 : ℝ) T → E, Continuous g ∧
    g ⟨0, left_mem_Icc.mpr hT.1⟩ = e₀ ∧ ∀ t : Icc (0 : ℝ) T,
      f (g t) = γ ⟨t.val, ⟨t.property.1, t.property.2.trans hT.2⟩⟩}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun _ ↦ e₀, continuous_const, rfl,
    fun t ↦ he₀.trans (congrArg γ (Subtype.ext (le_antisymm t.property.2 t.property.1)).symm)⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ⟨hT, _⟩ ↦ hT.2⟩
  let T_star : ℝ := sSup S
  have hT01 : T_star ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ⟨hT, _⟩ ↦ hT.2⟩
  have hT_in_S : T_star ∈ S := by
    rcases hT01.1.eq_or_lt with hT0 | hT_pos
    · rwa [← hT0]
    choose T_of hT_of_S hs_le_T using fun s : Ico (0 : ℝ) T_star ↦ show ∃ T ∈ S, s.val ≤ T by
      by_contra! h_all; exact s.property.2.not_ge (csSup_le ⟨0, h0S⟩ fun T hTS ↦ (h_all T hTS).le)
    choose hT_of_Icc g_of hg_cont hg_zero hg_proj using fun s ↦ hT_of_S s
    have hg_compat (s₁ s₂ : Ico (0 : ℝ) T_star) (u : ℝ) (hu1 : u ∈ Icc 0 (T_of s₁))
        (hu2 : u ∈ Icc 0 (T_of s₂)) : g_of s₁ ⟨u, hu1⟩ = g_of s₂ ⟨u, hu2⟩ :=
      congrFun (hf.eq_of_lift (le_min (hT_of_Icc s₁).1 (hT_of_Icc s₂).1)
        ((hg_cont s₁).comp (continuous_subtypeVal.subtype_mk _))
        ((hg_cont s₂).comp (continuous_subtypeVal.subtype_mk _))
        (fun v ↦ (hg_proj s₁ ⟨v.val, ⟨v.property.1, v.property.2.trans (min_le_left _ _)⟩⟩).trans
          (hg_proj s₂ ⟨v.val, ⟨v.property.1, v.property.2.trans (min_le_right _ _)⟩⟩).symm)
        ((hg_zero s₁).trans (hg_zero s₂).symm)) ⟨u, ⟨hu1.1, le_min hu1.2 hu2.2⟩⟩
    let g_open : Ico (0 : ℝ) T_star → E := fun s ↦ g_of s ⟨s.val, ⟨s.property.1, hs_le_T s⟩⟩
    have hg_open_lip : LipschitzWith K g_open := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      wlog hs12 : s₁.val ≤ s₂.val generalizing s₁ s₂
      · rw [dist_comm (g_open s₁), dist_comm s₁]; exact this s₂ s₁ (le_of_not_ge hs12)
      have hs1_in2 : s₁.val ∈ Icc (0 : ℝ) (T_of s₂) := ⟨s₁.property.1, hs12.trans (hs_le_T s₂)⟩
      dsimp only [g_open]; rw [hg_compat s₁ s₂ s₁.val ⟨s₁.property.1, hs_le_T s₁⟩ hs1_in2]
      exact (hf.lipschitzWith_of_lift (hT_of_Icc s₂).1
        (LipschitzWith.of_dist_le_mul fun a b ↦
          hγ.dist_le_mul ⟨a.val, ⟨a.property.1, a.property.2.trans (hT_of_Icc s₂).2⟩⟩
            ⟨b.val, ⟨b.property.1, b.property.2.trans (hT_of_Icc s₂).2⟩⟩)
        (hg_cont s₂) (hg_proj s₂)).dist_le_mul ⟨s₁.val, hs1_in2⟩ ⟨s₂.val, ⟨s₂.property.1,
          hs_le_T s₂⟩⟩
    let ι : Ico (0 : ℝ) T_star → Icc (0 : ℝ) T_star := Set.inclusion Ico_subset_Icc_self
    have hι_dense : DenseRange ι :=
      (denseRange_inclusion_iff _).mpr (closure_Ico hT_pos.ne).symm.subset
    have hui : IsUniformInducing ι :=
      (Isometry.isUniformEmbedding (f := ι) fun _ _ ↦ rfl).isUniformInducing
    let di := hui.isDenseInducing hι_dense
    have hg_ext_cont : Continuous (di.extend g_open) := di.continuous_extend_of_cauchy fun b ↦ by
      have := di.comap_nhds_neBot b
      exact (cauchy_nhds.comap hui.comap_uniformity.le).map hg_open_lip.uniformContinuous
    refine ⟨hT01, di.extend g_open, hg_ext_cont,
      (di.extend_eq hg_open_lip.continuous ⟨0, ⟨le_rfl, hT_pos⟩⟩).trans
        (hg_zero ⟨0, ⟨le_rfl, hT_pos⟩⟩),
      congrFun <| hι_dense.equalizer (hf.continuous.comp hg_ext_cont)
        (hγ.continuous.comp (continuous_subtypeVal.subtype_mk _)) <| funext fun s ↦ by
          simp only [Function.comp_apply, di.extend_eq hg_open_lip.continuous s, g_open, hg_proj s]
          rfl⟩
  obtain ⟨_, g_star, hg_star_cont, hg_star_zero, hg_star_proj⟩ := hT_in_S
  have hT_eq_one : T_star = 1 := by
    by_contra hne
    let t_end : Icc (0 : ℝ) T_star := ⟨T_star, ⟨hT01.1, le_rfl⟩⟩
    let t_end1 : Icc (0 : ℝ) 1 := ⟨T_star, hT01⟩
    let φ := hf.localBallOpenPartialHomeomorph (g_star t_end)
    have h_tar : γ t_end1 ∈ φ.target :=
      hg_star_proj t_end ▸ φ.map_source (hf.mem_localBallOpenPartialHomeomorph_source _)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (hγ.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds h_tar))
    let T_next : ℝ := min 1 (T_star + δ / 2)
    have hT_next_gt : T_star < T_next := lt_min (lt_of_le_of_ne hT01.2 hne) (by linarith)
    have hT_next_Icc : T_next ∈ Icc (0 : ℝ) 1 := ⟨hT01.1.trans hT_next_gt.le, min_le_left _ _⟩
    have h_right_tar (s : Icc (0 : ℝ) T_next) (hs : T_star ≤ s.val) :
        γ ⟨s.val, ⟨s.property.1, s.property.2.trans hT_next_Icc.2⟩⟩ ∈ φ.target := hδ_ball <| by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs)]
      linarith [s.property.2.trans (min_le_right _ _)]
    let g_glued : Icc (0 : ℝ) T_next → E := fun s ↦
      if s.val ≤ T_star then g_star ⟨min s.val T_star, ⟨le_min s.property.1 hT01.1,
        min_le_right _ _⟩⟩
      else φ.symm (γ ⟨s.val, ⟨s.property.1, s.property.2.trans hT_next_Icc.2⟩⟩)
    refine hT_next_gt.not_ge (le_csSup hS_bdd ⟨hT_next_Icc, g_glued, ?_, ?_, fun s ↦ ?_⟩)
    · exact continuous_if_le continuous_subtypeVal continuous_const
        (hg_star_cont.comp
          ((continuous_subtypeVal.min continuous_const).subtype_mk _)).continuousOn
        (φ.continuousOn_symm.comp
          (hγ.continuous.comp (continuous_subtypeVal.subtype_mk _)).continuousOn h_right_tar)
        fun s hs ↦ by
          rw [show (⟨min s.val T_star, ⟨le_min s.property.1 hT01.1, min_le_right _ _⟩⟩ :
              Icc (0 : ℝ) T_star) = t_end from Subtype.ext (by simp [hs, t_end]),
            show (⟨s.val, ⟨s.property.1, s.property.2.trans hT_next_Icc.2⟩⟩ : Icc (0 : ℝ) 1) =
              t_end1 from
              Subtype.ext hs, ← hg_star_proj t_end]
          exact (hf.localBallOpenPartialHomeomorph_symm_self (g_star t_end)).symm
    · simp only [g_glued, hT01.1, ↓reduceIte, min_eq_left hT01.1]; exact hg_star_zero
    · by_cases hs : s.val ≤ T_star
      · simp only [g_glued, hs, ↓reduceIte, min_eq_left hs]; exact hg_star_proj ⟨s.val,
        ⟨s.property.1, hs⟩⟩
      · simp only [g_glued, hs, ↓reduceIte]; exact φ.right_inv (h_right_tar s (le_of_not_ge hs))
  let γ_lift : Icc (0 : ℝ) 1 → E :=
    fun t ↦ g_star ⟨t.val, ⟨t.property.1, hT_eq_one.symm ▸ t.property.2⟩⟩
  have hlift_cont : Continuous γ_lift := hg_star_cont.comp (continuous_subtypeVal.subtype_mk _)
  have hlift_proj (t : Icc (0 : ℝ) 1) : f (γ_lift t) = γ t :=
    hg_star_proj ⟨t.val, ⟨t.property.1, hT_eq_one.symm ▸ t.property.2⟩⟩
  exact ⟨γ_lift, ⟨hlift_cont, hg_star_zero, hlift_proj⟩, fun g ⟨hg_c, hg_0, hg_p⟩ ↦
    hf.eq_of_lift zero_le_one hg_c hlift_cont
      (fun t ↦ (hg_p t).trans (hlift_proj t).symm) (hg_0.trans hg_star_zero.symm)⟩
section
variable [CompleteSpace E] (hf : IsLocalMetricIsometry f) {K : ℝ≥0} {γ : Icc (0 : ℝ) 1 → Y}
  (hγ : LipschitzWith K γ) {e₀ : E} (he₀ : f e₀ = γ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
/-- The unique continuous lift on `Set.Icc (0 : ℝ) 1` of a `K`-Lipschitz curve `γ` starting at
`e₀` (`f e₀ = γ 0`) along a local metric isometry `f : E → Y` with `E` complete. -/
noncomputable def IsLocalMetricIsometry.lipschitzLift : Icc (0 : ℝ) 1 → E :=
  (hf.existsUnique_continuous_lift_Icc hγ he₀).choose

/-- The lifted curve `hf.lipschitzLift hγ he₀` is continuous. -/
theorem IsLocalMetricIsometry.continuous_lipschitzLift : Continuous (hf.lipschitzLift hγ he₀) :=
  (hf.existsUnique_continuous_lift_Icc hγ he₀).choose_spec.1.1

/-- The lifted curve `hf.lipschitzLift hγ he₀` starts at `e₀`. -/
@[simp] theorem IsLocalMetricIsometry.lipschitzLift_zero : hf.lipschitzLift hγ he₀ 0 = e₀ :=
  (hf.existsUnique_continuous_lift_Icc hγ he₀).choose_spec.1.2.1

/-- Composing `hf.lipschitzLift hγ he₀` with `f` recovers `γ`. -/
theorem IsLocalMetricIsometry.apply_lipschitzLift (t : Icc (0 : ℝ) 1) :
    f (hf.lipschitzLift hγ he₀ t) = γ t :=
  (hf.existsUnique_continuous_lift_Icc hγ he₀).choose_spec.1.2.2 t

/-- The lifted curve `hf.lipschitzLift hγ he₀` is `K`-Lipschitz. -/
theorem IsLocalMetricIsometry.lipschitzWith_lipschitzLift :
    LipschitzWith K (hf.lipschitzLift hγ he₀) :=
  hf.lipschitzWith_of_lift zero_le_one hγ (hf.continuous_lipschitzLift hγ he₀)
    (hf.apply_lipschitzLift hγ he₀)
end

end LipschitzPathLifting

/-! ### 3. Locally Lipschitz-star-shaped spaces and the main covering theorem -/
section LocallyLipschitzStarShaped

/-- A metric space `Y` is *locally Lipschitz-star-shaped* if every `y₀ : Y` admits a neighborhood
basis of open connected sets `U` carrying continuous radially Lipschitz contractions from `y₀`. -/
class IsLocallyLipschitzStarShaped (Y : Type*) [MetricSpace Y] : Prop where
  /-- Every neighborhood of `y₀` contains an open connected neighborhood `U` with a radially
  Lipschitz contraction from `y₀` to `id`. -/
  exists_nhds_contraction (y₀ : Y) :
    ∀ W ∈ 𝓝 y₀, ∃ (U : Set Y) (hU : U ⊆ W ∧ IsOpen U ∧ y₀ ∈ U ∧ IsConnected U)
      (H : U × Icc (0 : ℝ) 1 → U), Continuous H ∧
      (∀ y : U, H (y, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = ⟨y₀, hU.2.2.1⟩) ∧
      (∀ y : U, H (y, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = y) ∧
      (∀ y : U, ∃ K : ℝ≥0, LipschitzWith K (fun t : Icc (0 : ℝ) 1 ↦ (H (y, t) : Y)))

/-- Every `y₀ : Y` admits an open connected neighborhood with a radially Lipschitz contraction. -/
theorem IsLocallyLipschitzStarShaped.exists_open_connected_contraction {Y : Type*} [MetricSpace Y]
    [IsLocallyLipschitzStarShaped Y] (y₀ : Y) :
    ∃ (U : Set Y) (hU : IsOpen U ∧ y₀ ∈ U ∧ IsConnected U) (H : U × Icc (0 : ℝ) 1 → U),
      Continuous H ∧ (∀ y : U, H (y, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = ⟨y₀, hU.2.1⟩) ∧
      (∀ y : U, H (y, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = y) ∧
      (∀ y : U, ∃ K : ℝ≥0, LipschitzWith K (fun t : Icc (0 : ℝ) 1 ↦ (H (y, t) : Y))) :=
  let ⟨U, ⟨_, hU⟩, H, hH⟩ := exists_nhds_contraction y₀ univ univ_mem; ⟨U, hU, H, hH⟩

/-- Every locally Lipschitz-star-shaped metric space is locally path-connected. -/
theorem IsLocallyLipschitzStarShaped.locallyPathConnectedSpace {Y : Type*} [MetricSpace Y]
    [IsLocallyLipschitzStarShaped Y] : LocallyPathConnectedSpace Y :=
  ⟨fun y₀ ↦ hasBasis_self.mpr fun W hW ↦ by
    obtain ⟨U, ⟨hUW, hU_open, hy₀U, _⟩, H, hH_cont, hH0, hH1, _⟩ := exists_nhds_contraction y₀ W hW
    exact ⟨U, hU_open.mem_nhds hy₀U, ⟨y₀, hy₀U, fun y hy ↦
      ⟨⟨⟨fun t ↦ (H (⟨y, hy⟩, t) : Y),
         continuous_subtypeVal.comp (hH_cont.comp (Continuous.prodMk_right _))⟩,
        congrArg Subtype.val (hH0 ⟨y, hy⟩), congrArg Subtype.val (hH1 ⟨y, hy⟩)⟩,
        fun t ↦ (H (⟨y, hy⟩, t)).property⟩⟩, hUW⟩⟩

/-- Every locally Lipschitz-star-shaped metric space is locally connected. -/
theorem IsLocallyLipschitzStarShaped.locallyConnectedSpace {Y : Type*} [MetricSpace Y]
    [IsLocallyLipschitzStarShaped Y] : LocallyConnectedSpace Y := by
  have := IsLocallyLipschitzStarShaped.locallyPathConnectedSpace (Y := Y); infer_instance

private lemma lipschitzWith_affineRay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ y : V) : LipschitzWith (nnDist y v₀) (fun t : Icc (0 : ℝ) 1 ↦ (1 - t.val) • v₀ +
      t.val • y) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, show ((1 - s.val) • v₀ + s.val • y) -
      ((1 - t.val) • v₀ + t.val • y) = (s.val - t.val) • (y - v₀) by module,
      norm_smul, Real.norm_eq_abs, coe_nnDist, dist_eq_norm, mul_comm]

/-- Open subsets `Ω : Opens V` of a real normed vector space are locally Lipschitz-star-shaped. -/
instance instIsLocallyLipschitzStarShapedOpens {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : TopologicalSpace.Opens V) : IsLocallyLipschitzStarShaped Ω where
  exists_nhds_contraction x₀ W hW := by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀.val x₀.property
    let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
    let H : ball x₀ r × Icc (0 : ℝ) 1 → ball x₀ r := fun p ↦
      have hm :=
        convex_ball x₀.val r (mem_ball_self hr) p.1.property
        (sub_nonneg.mpr p.2.property.2) p.2.property.1
        (sub_add_cancel 1 p.2.val)
      ⟨⟨(1 - p.2.val) • x₀.val +
        p.2.val • p.1.val.val, hball₂ (ball_subset_ball (min_le_right _ _) hm)⟩, hm⟩
    have hHc : Continuous H := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hH0 (z : ball x₀ r) : H (z, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = ⟨x₀, hx₀⟩ := by
      ext1; ext1; simp [H]
    have hH1 (y : ball x₀ r) : H (y, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = y := by
      ext1; ext1; simp [H]
    exact ⟨ball x₀ r, ⟨(ball_subset_ball (min_le_left _ _)).trans hball₁, isOpen_ball, hx₀,
      IsPathConnected.isConnected ⟨x₀, hx₀, fun y hy ↦
        ⟨⟨⟨fun t ↦ (H (⟨y, hy⟩, t)).val,
           continuous_subtypeVal.comp (hHc.comp (Continuous.prodMk_right _))⟩,
          congrArg Subtype.val (hH0 ⟨y, hy⟩), congrArg Subtype.val (hH1 ⟨y, hy⟩)⟩,
          fun t ↦ (H (⟨y, hy⟩, t)).property⟩⟩⟩,
      H, hHc, hH0, hH1, fun y ↦ ⟨nnDist y.val.val x₀.val, lipschitzWith_affineRay x₀.val y.val.val⟩⟩

/-- Real normed vector spaces are locally Lipschitz-star-shaped via open balls and affine rays. -/
instance instIsLocallyLipschitzStarShapedOfNormedSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : IsLocallyLipschitzStarShaped V where
  exists_nhds_contraction v₀ W hW := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    have hv₀ : v₀ ∈ ball v₀ r := mem_ball_self hr
    let H : ball v₀ r × Icc (0 : ℝ) 1 → ball v₀ r :=
      fun p ↦ ⟨(1 - p.2.val) • v₀ + p.2.val • p.1.val,
      convex_ball v₀ r hv₀ p.1.property (sub_nonneg.mpr p.2.property.2) p.2.property.1
        (sub_add_cancel 1 p.2.val)⟩
    exact ⟨ball v₀ r, ⟨hball, isOpen_ball, hv₀, (convex_ball v₀ r).isConnected ⟨v₀, hv₀⟩⟩,
      H, Continuous.subtype_mk (by fun_prop) _, fun _ ↦ by ext1; simp [H],
      fun y ↦ by ext1; simp [H], fun y ↦ ⟨nnDist y.val v₀, lipschitzWith_affineRay v₀ y.val⟩⟩

private lemma isPreconnected_subIcc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsPreconnected {s : Icc (0 : ℝ) 1 | s.val ∈ Icc a b} := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  convert isPreconnected_univ.image
    (fun x : Icc a b ↦ (⟨x.val, ⟨ha.trans x.property.1, x.property.2.trans hb⟩⟩ : Icc (0 : ℝ) 1))
    (continuous_subtypeVal.subtype_mk _).continuousOn using 1
  ext s; simp only [Set.mem_ofPred_eq, image_univ, mem_range, Subtype.ext_iff]
  exact ⟨fun hs ↦ ⟨⟨s.val, hs⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩

private lemma eventually_liftAt_one_eq_localBallSymm {E Y U : Type*} [MetricSpace E]
    [MetricSpace Y] [TopologicalSpace U] {f : E → Y} (hf : IsLocalMetricIsometry f)
    (H : U × Icc (0 : ℝ) 1 → Y) (hH : Continuous H) {e₀ : E} {y₀ : Y} (he₀ : f e₀ = y₀)
    (hH0 : ∀ y : U, H (y, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = y₀) (liftAt : U → Icc (0 : ℝ) 1 → E)
    (hlift_cont : ∀ y, Continuous (liftAt y))
    (hlift_zero : ∀ y, liftAt y ⟨0, left_mem_Icc.mpr zero_le_one⟩ = e₀)
    (hlift_proj : ∀ y t, f (liftAt y t) = H (y, t)) (y₁ : U) : ∀ᶠ y in 𝓝 y₁,
      liftAt y ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (hf.localBallOpenPartialHomeomorph
        (liftAt y₁ ⟨1, right_mem_Icc.mpr zero_le_one⟩)).symm
        (H (y, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by
  let φ := hf.localBallOpenPartialHomeomorph
  have hinj : IsLocallyInjective f := hf.isLocalHomeomorph.isLocallyInjective
  obtain ⟨N, hN_pos, hsub⟩ := exists_uniform_subdivision_localBall hf zero_le_one (hlift_cont y₁)
    le_rfl le_rfl zero_lt_one
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let τ : ℕ → Icc (0 : ℝ) 1 := fun k ↦ ⟨min 1 ((k : ℝ) / N), ⟨by positivity, min_le_left _ _⟩⟩
  choose c hc_src using fun k : Fin N ↦ show ∃ c : Icc (0 : ℝ) 1, ∀ s : Icc (0 : ℝ) 1,
      s.val ∈ Icc (τ k.val).val (τ (k.val + 1)).val → liftAt y₁ s ∈ (φ (liftAt y₁ c)).source by
    obtain ⟨c, hc⟩ := hsub k.val k.isLt
    refine ⟨c, fun s hs ↦ hc s ?_⟩
    simpa only [τ, min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr k.isLt.le)),
      min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr k.isLt)), zero_add, sub_zero, mul_one]
      using hs
  have h_slab (k : Fin N) : ∃ W ∈ 𝓝 y₁, ∀ y ∈ W, ∀ s : Icc (0 : ℝ) 1,
      s.val ∈ Icc (τ k.val).val (τ (k.val + 1)).val → H (y, s) ∈ (φ (liftAt y₁ (c k))).target := by
    let Kset : Set (Icc (0 : ℝ) 1) := {s | s.val ∈ Icc (τ k.val).val (τ (k.val + 1)).val}
    have h_sub : {y₁} ×ˢ Kset ⊆ H ⁻¹' (φ (liftAt y₁ (c k))).target := by
      rintro ⟨y, s⟩ ⟨hy, hs⟩; obtain rfl : y = y₁ := hy
      rw [mem_preimage, ← hlift_proj y s]; exact (φ (liftAt y (c k))).map_source (hc_src k s hs)
    obtain ⟨W, _, hWo, _, hy₁W, hKV, hWV⟩ := generalized_tube_lemma isCompact_singleton
      (isClosed_Icc.preimage continuous_subtypeVal).isCompact
      ((φ (liftAt y₁ (c k))).open_target.preimage hH) h_sub
    exact ⟨W, hWo.mem_nhds (hy₁W rfl), fun y hy s hs ↦ hWV ⟨hy, hKV hs⟩⟩
  have h_match (t : Icc (0 : ℝ) 1) (e₁ e₂ : E) (hs1 : liftAt y₁ t ∈ (φ e₁).source)
      (hs2 : liftAt y₁ t ∈ (φ e₂).source) :
      ∀ᶠ y in 𝓝 y₁, (φ e₁).symm (H (y, t)) = (φ e₂).symm (H (y, t)) := by
    obtain ⟨O, hO_open, htO, hO_inj⟩ := hinj (liftAt y₁ t)
    have ht1 : H (y₁, t) ∈ (φ e₁).target := hlift_proj y₁ t ▸ (φ e₁).map_source hs1
    have ht2 : H (y₁, t) ∈ (φ e₂).target := hlift_proj y₁ t ▸ (φ e₂).map_source hs2
    have hv1 : (φ e₁).symm (H (y₁, t)) = liftAt y₁ t := hlift_proj y₁ t ▸ (φ e₁).left_inv hs1
    have hv2 : (φ e₂).symm (H (y₁, t)) = liftAt y₁ t := hlift_proj y₁ t ▸ (φ e₂).left_inv hs2
    have hHt : ContinuousAt (fun y : U ↦ H (y, t)) y₁ :=
      (hH.comp (Continuous.prodMk_left t)).continuousAt
    filter_upwards [hHt.preimage_mem_nhds ((φ e₁).open_target.mem_nhds ht1),
      hHt.preimage_mem_nhds ((φ e₂).open_target.mem_nhds ht2),
      (((φ e₁).continuousAt_symm ht1).comp (f := fun y : U ↦ H (y, t)) hHt).preimage_mem_nhds
        (hO_open.mem_nhds (by simpa only [Function.comp_apply, hv1] using htO)),
      (((φ e₂).continuousAt_symm ht2).comp (f := fun y : U ↦ H (y, t)) hHt).preimage_mem_nhds
        (hO_open.mem_nhds (by simpa only [Function.comp_apply, hv2] using htO))]
      with y hy1 hy2 ho1 ho2
    exact hO_inj ho1 ho2 (((φ e₁).right_inv hy1).trans ((φ e₂).right_inv hy2).symm)
  have hind : ∀ k ≤ N, ∀ᶠ y in 𝓝 y₁,
      liftAt y (τ k) = (φ (liftAt y₁ (τ k))).symm (H (y, τ k)) := fun k hk ↦ by
    induction k with
    | zero =>
      filter_upwards with y
      rw [show τ 0 = ⟨0, left_mem_Icc.mpr zero_le_one⟩ from Subtype.ext (by simp [τ])]
      change liftAt y _ = (hf.localBallOpenPartialHomeomorph (liftAt y₁ _)).symm (H (y, _))
      rw [hlift_zero y, hlift_zero y₁, hH0 y, ← he₀, hf.localBallOpenPartialHomeomorph_symm_self]
    | succ k ih =>
      let fk : Fin N := ⟨k, hk⟩; obtain ⟨W, hW, hW_prop⟩ := h_slab fk
      have h_tau_k : (τ k).val ∈ Icc (τ fk.val).val (τ (fk.val + 1)).val :=
        ⟨le_rfl, min_le_min_left 1
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (Nat.cast_nonneg N))⟩
      have h_tau_k1 : (τ (k + 1)).val ∈ Icc (τ fk.val).val (τ (fk.val + 1)).val :=
        ⟨h_tau_k.2, le_rfl⟩
      filter_upwards [ih (Nat.le_of_succ_le hk), hW,
        h_match (τ k) (liftAt y₁ (τ k)) (liftAt y₁ (c fk))
          (hf.mem_localBallOpenPartialHomeomorph_source _) (hc_src fk (τ k) h_tau_k),
        h_match (τ (k + 1)) (liftAt y₁ (c fk)) (liftAt y₁ (τ (k + 1)))
          (hc_src fk (τ (k + 1)) h_tau_k1) (hf.mem_localBallOpenPartialHomeomorph_source _)]
        with y hy_ih hyW hm1 hm2
      exact ((T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hinj
        (isPreconnected_subIcc (τ k).property.1 (τ (k + 1)).property.2) (hlift_cont y).continuousOn
        ((φ (liftAt y₁ (c fk))).continuousOn_symm.comp
          (hH.comp (Continuous.prodMk_right y)).continuousOn fun s hs ↦ hW_prop y hyW s hs)
        (fun s hs ↦ (hlift_proj y s).trans
          ((φ (liftAt y₁ (c fk))).right_inv (hW_prop y hyW s hs)).symm)
        h_tau_k (hy_ih.trans hm1) h_tau_k1).trans hm2
  simpa only [φ, show τ N = ⟨1, right_mem_Icc.mpr zero_le_one⟩ from
    Subtype.ext (by simp [τ, div_self hN_posR.ne'])] using hind N le_rfl

open scoped unitInterval in
/-- **Main Covering Theorem for Local Metric Isometries.** Every local metric isometry from a
complete metric space into a locally Lipschitz-star-shaped space is a covering map. -/
theorem IsLocalMetricIsometry.isCoveringMap {E Y : Type*}
    [MetricSpace E] [CompleteSpace E] [MetricSpace Y] [IsLocallyLipschitzStarShaped Y]
    {f : E → Y} (hf : IsLocalMetricIsometry f) : IsCoveringMap f := fun y₀ ↦ by
  obtain ⟨U, ⟨hU_open, hy₀U, _⟩, H, hH_cont, hH0, hH1, hH_lip⟩ :=
    IsLocallyLipschitzStarShaped.exists_open_connected_contraction y₀
  have hinj : IsLocallyInjective f := hf.isLocalHomeomorph.isLocallyInjective
  have : DiscreteTopology (f ⁻¹' {y₀}) := (hinj.isDiscrete_preimage_singleton y₀).to_subtype
  choose K hK using hH_lip
  have h_init_y (e₀ : f ⁻¹' {y₀}) (y : U) : f e₀.val = (H (y, 0) : Y) :=
    (mem_singleton_iff.mp e₀.property).trans (congrArg Subtype.val (hH0 y)).symm
  have hex_fiber (e : E) (he : f e ∈ U) : ∃ e₀ : f ⁻¹' {y₀},
      hf.lipschitzLift (hK ⟨f e, he⟩) (h_init_y e₀ ⟨f e, he⟩) 1 = e := by
    have hγ_rev_lip : LipschitzWith (K ⟨f e, he⟩)
        ((fun t ↦ (H (⟨f e, he⟩, t) : Y)) ∘ unitInterval.symm) := by
      simpa only [mul_one] using (hK ⟨f e, he⟩).comp (LipschitzWith.mk_one fun s t ↦ by
        simp only [Subtype.dist_eq, unitInterval.coe_symm_eq, Real.dist_eq]
        rw [show (1 - (s : ℝ)) - (1 - t) = -(s - t) by ring, abs_neg])
    have he_init : f e = ((fun t ↦ (H (⟨f e, he⟩, t) : Y)) ∘ unitInterval.symm) 0 := by
      change f e = (H (⟨f e, he⟩, unitInterval.symm 0) : Y)
      rw [unitInterval.symm_zero]; exact (congrArg Subtype.val (hH1 ⟨f e, he⟩)).symm
    let L_back := hf.lipschitzLift hγ_rev_lip he_init
    have he₀_mem : L_back 1 ∈ f ⁻¹' {y₀} :=
      (hf.apply_lipschitzLift hγ_rev_lip he_init 1).trans <| by
        change (H (⟨f e, he⟩, unitInterval.symm 1) : Y) = y₀
        rw [unitInterval.symm_one]; exact congrArg Subtype.val (hH0 _)
    refine ⟨⟨L_back 1, he₀_mem⟩, ?_⟩
    have h_eq : hf.lipschitzLift (hK ⟨f e, he⟩) (h_init_y ⟨L_back 1, he₀_mem⟩ ⟨f e, he⟩) =
        fun t ↦ L_back (unitInterval.symm t) :=
      hf.eq_of_lift zero_le_one (hf.continuous_lipschitzLift _ _)
        ((hf.continuous_lipschitzLift hγ_rev_lip he_init).comp unitInterval.continuous_symm)
        (fun t ↦ (hf.apply_lipschitzLift _ _ t).trans
          ((congrArg (fun u ↦ (H (⟨f e, he⟩, u) : Y)) (unitInterval.symm_symm t)).symm.trans
            (hf.apply_lipschitzLift hγ_rev_lip he_init (unitInterval.symm t)).symm))
        ((hf.lipschitzLift_zero _ _).trans (congrArg L_back unitInterval.symm_zero.symm))
    simpa only [unitInterval.symm_one, L_back, hf.lipschitzLift_zero] using congrFun h_eq 1
  by_cases hF : (f ⁻¹' {y₀}).Nonempty
  · have : Nonempty (Y → E) := ⟨fun _ ↦ hF.some⟩; have : Nonempty (f ⁻¹' {y₀}) := hF.to_subtype
    let liftAt (e₀ : f ⁻¹' {y₀}) (y : U) := hf.lipschitzLift (hK y) (h_init_y e₀ y)
    let sec (e₀ : f ⁻¹' {y₀}) (y : U) : E := liftAt e₀ y 1
    have hsec_f (e₀ : f ⁻¹' {y₀}) (y : U) : f (sec e₀ y) = y.val :=
      (hf.apply_lipschitzLift _ _ 1).trans (congrArg Subtype.val (hH1 y))
    have hsec_local (e₀ : f ⁻¹' {y₀}) (y₁ : U) : ∀ᶠ y in 𝓝 y₁,
        sec e₀ y = (hf.localBallOpenPartialHomeomorph (sec e₀ y₁)).symm y.val := by
      filter_upwards [eventually_liftAt_one_eq_localBallSymm hf
        (fun p : U × Icc (0 : ℝ) 1 ↦ (H p : Y)) (continuous_subtypeVal.comp hH_cont)
        (mem_singleton_iff.mp e₀.property) (fun y ↦ congrArg Subtype.val (hH0 y))
        (liftAt e₀) (fun _ ↦ hf.continuous_lipschitzLift _ _)
        (fun _ ↦ hf.lipschitzLift_zero _ _) (fun y t ↦ hf.apply_lipschitzLift _ _ t) y₁]
        with y hy
      exact hy.trans (congrArg _ (congrArg Subtype.val (hH1 y)))
    have hsec_cont (e₀ : f ⁻¹' {y₀}) : Continuous (sec e₀) :=
      continuous_iff_continuousAt.mpr fun y₁ ↦ by
      let φ₁ := hf.localBallOpenPartialHomeomorph (sec e₀ y₁)
      exact ((φ₁.continuousAt_symm
        (hsec_f e₀ y₁ ▸ φ₁.map_source (hf.mem_localBallOpenPartialHomeomorph_source _))).comp
        continuous_subtypeVal.continuousAt).congr (EventuallyEq.symm (hsec_local e₀ y₁))
    have hsec_open_range (e₀ : f ⁻¹' {y₀}) : IsOpen (range (sec e₀)) := by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨y₁, rfl⟩
      let φ₁ := hf.localBallOpenPartialHomeomorph (sec e₀ y₁)
      obtain ⟨W, hW_nhds, hW_eq⟩ := (hsec_local e₀ y₁).exists_mem
      obtain ⟨W', hW'W, hW'_open, hy₁W'⟩ := _root_.mem_nhds_iff.mp hW_nhds
      refine mem_of_superset ((φ₁.isOpen_image_symm_of_subset_target
        ((hU_open.isOpenMap_subtypeVal W' hW'_open).inter φ₁.open_target) inter_subset_right
        ).mem_nhds ⟨y₁.val, ⟨⟨y₁, hy₁W', rfl⟩,
          hsec_f e₀ y₁ ▸ φ₁.map_source (hf.mem_localBallOpenPartialHomeomorph_source _)⟩,
          (hW_eq y₁ (hW'W hy₁W')).symm⟩) ?_
      rintro _ ⟨_, ⟨⟨y, hyW', rfl⟩, _⟩, rfl⟩; exact ⟨y, hW_eq y (hW'W hyW')⟩
    refine (IsEvenlyCovered.of_trivialization
      (t := hU_open.trivializationDiscrete (fun e₀ : f ⁻¹' {y₀} ↦ range (sec e₀)) U
        (fun e₀ W hWU ↦ ⟨fun hW ↦ (hf.continuous.isOpen_preimage W hW).inter (hsec_open_range e₀),
          fun hW ↦ ?_⟩)
        (fun e₀ ↦ ?_) (fun e₀ y hy ↦ ⟨sec e₀ ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hsec_f e₀ ⟨y, hy⟩⟩)
        (fun e₁ e₂ hne ↦ disjoint_left.mpr ?_)
        (fun e he ↦ by
          obtain ⟨e₀, he₀⟩ := hex_fiber e he; exact mem_iUnion.mpr ⟨e₀, ⟨f e, he⟩, he₀⟩))
      hy₀U).to_isEvenlyCovered_preimage
    · convert hU_open.isOpenMap_subtypeVal _ (hW.preimage (hsec_cont e₀))
      ext y; exact ⟨fun hyW ↦ ⟨⟨y, hWU hyW⟩, ⟨by simpa [hsec_f e₀] using hyW, ⟨_, rfl⟩⟩, rfl⟩,
        by rintro ⟨z, ⟨hzW, _⟩, rfl⟩; rwa [mem_preimage, hsec_f e₀ z] at hzW⟩
    · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hfeq
      rw [Subtype.ext ((hsec_f e₀ y₁).symm.trans (hfeq.trans (hsec_f e₀ y₂)))]
    · rintro _ ⟨y₁, rfl⟩ ⟨y₂, h_eq⟩
      obtain rfl : y₁ = y₂ := Subtype.ext ((hsec_f e₁ y₁).symm.trans (h_eq ▸ hsec_f e₂ y₂))
      have h_rev_eq : (fun t ↦ liftAt e₁ y₁ (unitInterval.symm t)) =
          (fun t ↦ liftAt e₂ y₁ (unitInterval.symm t)) :=
        hf.eq_of_lift zero_le_one
          ((hf.continuous_lipschitzLift _ _).comp unitInterval.continuous_symm)
          ((hf.continuous_lipschitzLift _ _).comp unitInterval.continuous_symm)
          (fun t ↦ (hf.apply_lipschitzLift (hK y₁) (h_init_y e₁ y₁) (unitInterval.symm t)).trans
            (hf.apply_lipschitzLift (hK y₁) (h_init_y e₂ y₁) (unitInterval.symm t)).symm)
          (by simpa only [Set.Icc.mk_zero, unitInterval.symm_zero, sec] using h_eq.symm)
      exact hne (Subtype.ext (by
        simpa only [unitInterval.symm_one, liftAt, hf.lipschitzLift_zero]
          using congrFun h_rev_eq 1))
  · have : IsEmpty (f ⁻¹' {y₀}) := isEmpty_coe_sort.mpr (not_nonempty_iff_eq_empty.mp hF)
    exact IsEvenlyCovered.of_preimage_eq_empty _ (hU_open.mem_nhds hy₀U)
      (eq_empty_of_forall_notMem fun e he ↦ let ⟨e₀, _⟩ := hex_fiber e he; hF ⟨e₀.val, e₀.property⟩)

/-- **Surjectivity onto preconnected locally Lipschitz-star-shaped spaces.** -/
theorem IsLocalMetricIsometry.surjective {E Y : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] [MetricSpace Y] [PreconnectedSpace Y] [IsLocallyLipschitzStarShaped Y]
    {f : E → Y} (hf : IsLocalMetricIsometry f) : Surjective f :=
  hf.isCoveringMap.surjective

/-- **Global homeomorphism onto simply connected locally Lipschitz-star-shaped spaces.** -/
theorem IsLocalMetricIsometry.isHomeomorph {E Y : Type*} [MetricSpace E] [CompleteSpace E]
    [PathConnectedSpace E] [MetricSpace Y] [SimplyConnectedSpace Y]
    [IsLocallyLipschitzStarShaped Y] {f : E → Y} (hf : IsLocalMetricIsometry f) : IsHomeomorph f :=
  isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hf.isOpenMap.isQuotientMap hf.continuous hf.surjective, hf.isCoveringMap.injective⟩

/-- Every local metric isometry preserves the extended total variation (`eVariationOn`) of any
continuous curve on `[0, 1]`. -/
theorem IsLocalMetricIsometry.eVariationOn_comp {E Y : Type*} [MetricSpace E] [MetricSpace Y]
    {f : E → Y} (hf : IsLocalMetricIsometry f) {γ : ℝ → E} (hγ : ContinuousOn γ (Icc 0 1)) :
    eVariationOn (f ∘ γ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
  obtain ⟨N, hN_pos, hsub⟩ := exists_uniform_subdivision_localBall hf zero_le_one
    (continuousOn_iff_continuous_domRestrict.mp hγ) le_rfl le_rfl zero_lt_one
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let I : ℕ → ℝ := fun k ↦ min 1 ((k : ℝ) / N)
  have hI_mono : Monotone I := fun a b hab ↦
    min_le_min_left 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg N))
  rw [← (by simp [I] : I 0 = 0), ← (by simp [I, div_self hN_posR.ne'] : I N = 1),
    ← eVariationOn.sum' (f ∘ γ) hI_mono, ← eVariationOn.sum' γ hI_mono]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; obtain ⟨t₀, ht₀⟩ := hsub k hk
  have hIk : I k = (k : ℝ) / N := min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr hk.le))
  have hIk1 : I (k + 1) = ((k + 1 : ℕ) : ℝ) / N :=
    min_eq_right ((div_le_one hN_posR).mpr (Nat.cast_le.mpr hk))
  have hball : ∀ s ∈ Icc (I k) (I (k + 1)), γ s ∈ ball (γ t₀.val) (hf.localBallRadius (γ t₀.val)) :=
    fun s hs ↦ ht₀ ⟨s, ⟨(by rw [hIk]; positivity : 0 ≤ I k).trans hs.1,
      hs.2.trans (min_le_left _ _)⟩⟩ (by simpa [hIk, hIk1] using hs)
  dsimp only [eVariationOn]; congr 1 with p : 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Function.comp_apply, edist_dist,
      hf.dist_eq_on_localBallRadius (γ t₀.val) (hball _ (p.2.property.2 (i +
        1))) (hball _ (p.2.property.2 i))]

/-- **Global isometric equivalence on length spaces.** Between `TauCeti.IsLengthSpace`s, a local
metric isometry from a nonempty complete space into a simply connected locally
Lipschitz-star-shaped space upgrades to a global `IsometryEquiv`. -/
theorem IsLocalMetricIsometry.exists_isometryEquiv {E Y : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] [TauCeti.IsLengthSpace E] [MetricSpace Y]
    [SimplyConnectedSpace Y] [IsLocallyLipschitzStarShaped Y] [TauCeti.IsLengthSpace Y]
    {f : E → Y} (hf : IsLocalMetricIsometry f) : ∃ Φ : E ≃ᵢ Y, ⇑Φ = f := by
  have : PathConnectedSpace E := TauCeti.IsLengthSpace.pathConnectedSpace
  let hhomeo : E ≃ₜ Y := hf.isHomeomorph.homeomorph f
  have hiso : Isometry f := fun a b ↦ by
    rw [TauCeti.IsLengthSpace.edist_eq_iInf (f a) (f b), TauCeti.IsLengthSpace.edist_eq_iInf a b]
    refine le_antisymm (le_iInf₂ fun γ hγ ↦ ?_) (le_iInf₂ fun δ hδ ↦ ?_)
    · exact (iInf₂_le (f ∘ γ) ⟨hf.continuous.comp_continuousOn hγ.continuousOn,
        by simp [hγ.source], by simp [hγ.target]⟩).trans_eq (hf.eVariationOn_comp hγ.continuousOn)
    · have hγc := hhomeo.symm.continuous.comp_continuousOn hδ.continuousOn
      exact (iInf₂_le (hhomeo.symm ∘ δ) ⟨hγc,
        by change hhomeo.symm (δ 0) = a; rw [hδ.source]; exact hhomeo.symm_apply_apply a,
        by change hhomeo.symm (δ 1) = b; rw [hδ.target]; exact hhomeo.symm_apply_apply b⟩).trans_eq
        ((hf.eVariationOn_comp hγc).symm.trans
          (congrArg (eVariationOn · (Icc 0 1)) (funext fun t ↦ hhomeo.apply_symm_apply (δ t))))
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective, hf.surjective⟩, hiso⟩, rfl⟩

/-! ### Non-vacuity and sharpness witnesses -/
/-- **Positive `[Nontrivial]` witness (`ℝ → AddCircle (1 : ℝ)`):** uniform radius `1 / 4`. -/
theorem hasUniformLocalIsometryRadius_addCircleMk :
    HasUniformLocalIsometryRadius (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (1 / 4 : ℝ) := by
  refine ⟨by norm_num, fun e ↦ ?_⟩
  have hdist : ∀ a ∈ ball e (1 / 4 : ℝ), ∀ b ∈ ball e (1 / 4 : ℝ),
      dist (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) (QuotientAddGroup.mk b) = dist a b := by
    intro a ha b hb; rw [mem_ball, Real.dist_eq] at ha hb
    have hab : |a - b| ≤ |(1 : ℝ)| / 2 := by
      rw [show |(1 : ℝ)| / 2 = 1 / 2 by norm_num, show a - b = (a - e) - (b - e) by ring]
      linarith [abs_sub (a - e) (b - e), ha, hb]
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hab, Real.dist_eq]
  refine ⟨Subset.antisymm ?_ fun y hy ↦ ?_, hdist⟩
  · rintro _ ⟨a, ha, rfl⟩; rwa [mem_ball, hdist a ha e (mem_ball_self (by norm_num))]
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨e + (x - e - round (x - e)), ?_, QuotientAddGroup.eq.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨round (x - e), by simp; ring⟩)⟩
    rw [mem_ball, Real.dist_eq, show e + (x - e - round (x - e)) - e = x - e - round (x - e) by
      ring, ← UnitAddCircle.norm_eq]
    simpa [dist_eq_norm, ← QuotientAddGroup.mk_sub] using hy

/-- **Sharpness witness (part 1):** `Subtype.val : Ioo (0 : ℝ) 1 → ℝ` is a local metric isometry. -/
theorem isLocalMetricIsometry_subtypeVal_Ioo :
    IsLocalMetricIsometry (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
  TopologicalSpace.Opens.isLocalMetricIsometry_subtypeVal ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- **Sharpness witness (part 2):** `Subtype.val : Ioo (0 : ℝ) 1 → ℝ` is *not* a covering map,
showing `[CompleteSpace E]` is indispensable in `Metric.IsLocalMetricIsometry.isCoveringMap`. -/
theorem not_isCoveringMap_subtypeVal_Ioo :
    ¬ IsCoveringMap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := fun hcov ↦ by
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨⟨_, h0, _⟩, h⟩ := hcov.surjective 0; exact h0.ne' h

/-- **Negative `[Nontrivial]` witness for `IsLocalMetricIsometry`:** the doubling map `x ↦ 2 * x`
on `ℝ` is not a local metric isometry. -/
theorem not_isLocalMetricIsometry_two_mul :
    ¬ IsLocalMetricIsometry (fun x : ℝ ↦ 2 * x) := by
  rintro h
  obtain ⟨r, hr, _, hdist⟩ := h 0
  have h1 := hdist 0 (mem_ball_self hr) (r / 2)
    (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  rw [Real.dist_eq, Real.dist_eq] at h1
  have hr2 : 0 < r / 2 := half_pos hr
  have h0 : |2 * (0 : ℝ) - 2 * (r / 2)| = r := by
    rw [mul_zero, zero_sub, abs_neg, show (2 : ℝ) * (r / 2) = r by ring, abs_of_pos hr]
  have h0' : |(0 : ℝ) - r / 2| = r / 2 := by
    rw [zero_sub, abs_neg, abs_of_pos hr2]
  linarith [h1, h0, h0']

/-- **Negative `[Nontrivial]` witness for `HasUniformLocalIsometryRadius`:** the doubling map
`x ↦ 2 * x` on `ℝ` has no uniform local isometry radius. -/
theorem not_hasUniformLocalIsometryRadius_two_mul :
    ∀ r : ℝ, ¬ HasUniformLocalIsometryRadius (fun x : ℝ ↦ 2 * x) r :=
  fun _ hr ↦ not_isLocalMetricIsometry_two_mul hr.isLocalMetricIsometry

/-- **Separation witness (`IsLocalMetricIsometry` vs. `HasUniformLocalIsometryRadius`):** the open
interval inclusion `Subtype.val : Ioo (0 : ℝ) 1 → ℝ` is a local metric isometry yet admits no
uniform local isometry radius. -/
theorem not_hasUniformLocalIsometryRadius_coe_Ioo :
    ∀ r : ℝ, ¬ HasUniformLocalIsometryRadius (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) r :=
  fun _ hr ↦ not_isCoveringMap_subtypeVal_Ioo hr.isCoveringMap

/-- **Negative `[Nontrivial]` witness for `IsLocallyLipschitzStarShaped`:** the metric space `ℚ` is
totally disconnected with no isolated points, so no open neighborhood of `0 : ℚ` is connected. -/
theorem not_isLocallyLipschitzStarShaped_rat : ¬ IsLocallyLipschitzStarShaped ℚ := by
  intro h
  obtain ⟨U, ⟨hU_open, h0U, hU_conn⟩, _⟩ :=
    IsLocallyLipschitzStarShaped.exists_open_connected_contraction (0 : ℚ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have hnpos : (0 : ℝ) < n := (div_pos two_pos hr).trans hn
  have hq_mem : ((1 : ℚ) / n) ∈ U := hball <| by
    rw [mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
    have hq_real : (((1 : ℚ) / n : ℚ) : ℝ) = 1 / n := by push_cast; rfl
    rw [hq_real, abs_of_pos (div_pos one_pos hnpos)]
    have := (div_lt_iff₀ hr).mp hn
    exact (div_lt_iff₀ hnpos).mpr (by linarith)
  let c : ℝ := Real.sqrt 2 / (2 * n)
  have hc_irr : ∀ q : ℚ, (q : ℝ) ≠ c := fun q hq ↦ by
    have hsq : ((2 * n * q : ℚ) : ℝ) ^ 2 = 2 := by
      have hmul : ((2 * n * q : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast; rw [hq]; dsimp only [c]; field_simp [hnpos.ne']
      rw [hmul, Real.sq_sqrt zero_le_two]
    have hsqQ : (2 * n * q) ^ 2 = (2 : ℚ) := by exact_mod_cast hsq
    set x : ℚ := 2 * n * q
    have h2 : (x.num : ℤ) ^ 2 = 2 * (x.den : ℤ) ^ 2 := by
      have hx : (x : ℚ) = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx, div_pow] at hsqQ
      have hd0 : (x.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr x.pos.ne')
      have hmulQ : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := (div_eq_iff hd0).mp hsqQ
      exact_mod_cast hmulQ
    have h2nat : x.num.natAbs ^ 2 = 2 * x.den ^ 2 := by
      have hcast : ((x.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * x.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact h2
      exact Int.ofNat.inj hcast
    have hdvd_num : 2 ∣ x.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨x.den ^ 2, h2nat⟩
    obtain ⟨k, hk⟩ := hdvd_num
    have hden2 : x.den ^ 2 = 2 * k ^ 2 := by nlinarith [h2nat, hk]
    have hdvd_den : 2 ∣ x.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden2⟩
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have h2dvd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
    omega
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by positivity)
  have hc_lt : c < (((1 : ℚ) / n : ℚ) : ℝ) := by
    have hq_real : (((1 : ℚ) / n : ℚ) : ℝ) = 1 / n := by push_cast; rfl
    rw [hq_real, div_lt_div_iff₀ (by positivity) hnpos]
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' zero_lt_two]; norm_num
    nlinarith
  have hcont_cast : Continuous (Rat.cast : ℚ → ℝ) := continuous_iff_continuousAt.mpr fun q ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun q' hq' ↦ by
      rw [Real.dist_eq, ← Rat.dist_eq]; exact hq'⟩
  have hne := hU_conn.isPreconnected {q : ℚ | (q : ℝ) < c} {q : ℚ | c < (q : ℝ)}
    (isOpen_Iio.preimage hcont_cast) (isOpen_Ioi.preimage hcont_cast)
    (fun q _ ↦ (lt_or_gt_of_ne (hc_irr q)).imp id id)
    ⟨0, h0U, by simpa using hc_pos⟩ ⟨(1 : ℚ) / n, hq_mem, hc_lt⟩
  obtain ⟨q, _, hlt, hgt⟩ := hne
  exact lt_asymm (show (q : ℝ) < c from hlt) (show c < (q : ℝ) from hgt)

end LocallyLipschitzStarShaped
end Metric

/-! ### 4. Uniformization of complete metric `(G, X)`-manifolds -/
namespace TauCeti
section CompleteUniformization
variable {E X M Γ G : Type*} [MetricSpace E] [CompleteSpace E] [PathConnectedSpace E]
  [MetricSpace X] [SimplyConnectedSpace X] [Metric.IsLocallyLipschitzStarShaped X]
  [TopologicalSpace M] [Group Γ] [MulAction Γ E] {p : E → M} [Group G] [MulAction G X] {D : E → X}
/-- **Developing homeomorphism (`E ≃ₜ X`).** A local metric isometry from a path-connected
complete space into a simply connected locally Lipschitz-star-shaped space is a homeomorphism. -/
@[expose] noncomputable def devHomeomorph (hD : Metric.IsLocalMetricIsometry D) : E ≃ₜ X :=
  hD.isHomeomorph.homeomorph D

/-- The underlying function of `devHomeomorph hD` is `D`. -/
@[simp] theorem coe_devHomeomorph (hD : Metric.IsLocalMetricIsometry D) :
    ⇑(devHomeomorph hD) = D := rfl

/-- Applying `D` to `(devHomeomorph hD).symm x` recovers `x`. -/
theorem apply_devHomeomorph_symm (hD : Metric.IsLocalMetricIsometry D) (x : X) :
    D ((devHomeomorph hD).symm x) = x := (devHomeomorph hD).apply_symm_apply x

/-- The inverse `(devHomeomorph hD).symm` cancels `D` on the left. -/
@[simp] theorem devHomeomorph_symm_apply (hD : Metric.IsLocalMetricIsometry D) (e : E) :
    (devHomeomorph hD).symm (D e) = e := (devHomeomorph hD).symm_apply_apply e

/-- **Holonomy injectivity.** For a quotient covering `p : E → M` by `Γ` and `ρ`-equivariant local
metric isometry `D : E → X` on complete `E`, `ρ : Γ →* G` is injective. -/
theorem holonomy_injective_of_complete (hp : IsQuotientCoveringMap p Γ)
    (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G) (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e) :
    Injective ρ := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro γ hγ
  obtain ⟨e⟩ := (inferInstance : Nonempty E); have := hp.isCancelSMul
  exact isCancelSMul_iff_eq_one_of_smul_eq.mp this γ e <| (devHomeomorph hD).injective <| by
    simp only [coe_devHomeomorph, hequiv, MonoidHom.mem_ker.mp hγ, one_smul]

/-- **Holonomy quotient covering.** Conjugating the deck action of `Γ` along `devHomeomorph hD`
makes `X → X / ρ(Γ)` an `IsQuotientCoveringMap` for `ρ.range`. -/
theorem isQuotientCoveringMap_holonomyQuotient [ContinuousConstSMul G X]
    (hp : IsQuotientCoveringMap p Γ) (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G)
    (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel ρ.range X)) ρ.range := by
  let _ := Subgroup.continuousConstSMul (X := X) ρ.range
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x ↦ ?_
  let Φ := devHomeomorph hD
  obtain ⟨e, rfl⟩ := Φ.surjective x; obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
  refine ⟨Φ '' U, Φ.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro g ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ⟨b, hb, hba⟩⟩
  obtain ⟨γ, hgγ⟩ := MonoidHom.mem_range.mp g.property; ext; simp only [OneMemClass.coe_one]
  have hγ1 : γ = 1 := hdisj γ ⟨b, ⟨a, ha, Φ.injective <| by
    simpa only [Φ, coe_devHomeomorph, hequiv, hgγ, ← Subgroup.smul_def] using hba.symm⟩, hb⟩
  rw [← hgγ, hγ1, map_one]

private lemma devHomeomorph_symm_smul (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G)
    (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e) (γ : Γ) (y : X) :
    (devHomeomorph hD).symm (ρ γ • y) = γ • (devHomeomorph hD).symm y :=
  (devHomeomorph hD).injective (by simp [apply_devHomeomorph_symm, hequiv])

/-- **Kleinian uniformization (`M ≃ₜ X / ρ(Γ)`).** An equivariant local metric isometry `D : E → X`
on a complete cover `p : E → M` descends to `M ≃ₜ MulAction.orbitRel.Quotient ρ.range X`. -/
noncomputable def uniformizationHomeomorph (hp : IsQuotientCoveringMap p Γ)
    (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G) (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e) :
    M ≃ₜ MulAction.orbitRel.Quotient ρ.range X := by
  let Φ := devHomeomorph hD
  let f_inv : MulAction.orbitRel.Quotient ρ.range X → M := Quotient.lift (p ∘ Φ.symm) fun x y h ↦ by
    obtain ⟨⟨_, γ, rfl⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (h : x ∈ MulAction.orbit ρ.range y)
    simp [Subgroup.smul_def, Φ, devHomeomorph_symm_smul hD ρ hequiv, hp.map_smul]
  have hf_comp : f_inv ∘ (Quotient.mk (MulAction.orbitRel ρ.range X) ∘ D) = p := by
    ext e; simp [f_inv, Φ]
  have hq_comp : IsQuotientMap (Quotient.mk (MulAction.orbitRel ρ.range X) ∘ D) :=
    coe_devHomeomorph hD ▸ isQuotientMap_quot_mk.comp Φ.isQuotientMap
  refine ((isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hq_comp.of_comp_isQuotientMap (hf_comp ▸ hp.toIsQuotientMap), fun z₁ z₂ hz ↦ ?_⟩).homeomorph
      f_inv).symm
  obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective z₁; obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective z₂
  simp only [f_inv, Quotient.lift_mk, Function.comp_apply] at hz
  rw [hp.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff] at hz; obtain ⟨γ, hγ⟩ := hz
  refine Quotient.sound
    (MulAction.mem_orbit_iff.mpr ⟨⟨ρ γ, MonoidHom.mem_range.mpr ⟨γ, rfl⟩⟩, ?_⟩)
  rw [Subgroup.smul_def, Subgroup.coe_mk,
    ← apply_devHomeomorph_symm hD x₁, ← hγ, hequiv, apply_devHomeomorph_symm hD x₂]

/-- Evaluation of `uniformizationHomeomorph` on a projected point `p e`. -/
@[simp] theorem uniformizationHomeomorph_apply_proj (hp : IsQuotientCoveringMap p Γ)
    (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G) (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e)
    (e : E) : uniformizationHomeomorph hp hD ρ hequiv (p e) =
      Quotient.mk (MulAction.orbitRel ρ.range X) (D e) := by
  let ψ := (uniformizationHomeomorph hp hD ρ hequiv).symm
  exact ψ.injective <| ((uniformizationHomeomorph hp hD ρ hequiv).symm_apply_apply (p e)).trans
    (by simp [ψ, uniformizationHomeomorph])

/-- Evaluation of `(uniformizationHomeomorph ...).symm` on the orbit class of `D e`. -/
@[simp] theorem uniformizationHomeomorph_symm_mk (hp : IsQuotientCoveringMap p Γ)
    (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G) (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e)
    (e : E) : (uniformizationHomeomorph hp hD ρ hequiv).symm
      (Quotient.mk (MulAction.orbitRel ρ.range X) (D e)) = p e :=
  (uniformizationHomeomorph hp hD ρ hequiv).symm_apply_eq.mpr
    (uniformizationHomeomorph_apply_proj hp hD ρ hequiv e).symm

/-- **Induced `(G, X)`-atlas on `M`.** Pushing charts forward along `p ∘ (devHomeomorph hD).symm`
equips `M` with a `ChartedSpace X M` satisfying `HasGroupoid M (TauCeti.smulGroupoid G X)`. -/
theorem exists_chartedSpace_hasGroupoid_smulGroupoid_of_complete [ContinuousConstSMul G X]
    (hp : IsQuotientCoveringMap p Γ) (hD : Metric.IsLocalMetricIsometry D) (ρ : Γ →* G)
    (hequiv : ∀ γ e, D (γ • e) = ρ γ • D e) :
    ∃ _ : ChartedSpace X M, HasGroupoid M (TauCeti.smulGroupoid G X) := by
  let Φ := devHomeomorph hD
  have hf_loc := hp.isLocalHomeomorph.comp Φ.symm.isLocalHomeomorph
  obtain ⟨s, hs⟩ := (hp.surjective.comp Φ.symm.surjective).hasRightInverse
  refine ⟨hf_loc.chartedSpaceOfRightInverse hs,
    hf_loc.hasGroupoid_smulGroupoid_chartedSpaceOfRightInverse hs fun z w hzw ↦ ?_⟩
  simp only [Function.comp_apply] at hzw
  rw [eq_comm, hp.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff] at hzw; obtain ⟨γ, hγ⟩ := hzw
  refine ⟨ρ γ, ?_, Eventually.of_forall fun y ↦ ?_⟩
  · rw [← apply_devHomeomorph_symm hD w, ← hγ, hequiv, apply_devHomeomorph_symm hD z]
  · simp only [Function.comp_apply, Φ, devHomeomorph_symm_smul hD ρ hequiv, hp.map_smul]

end CompleteUniformization
end TauCeti
