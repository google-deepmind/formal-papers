module

public import TauCeti.Topology.MetricSpace.Length
import Mathlib.NumberTheory.Real.Irrational

/-!
# Menger Metric Convexity, External Convexity, and the Geodesic Segment Theorem

This module develops Karl Menger's intrinsic theory of metric convexity, metric segments between
distinct points, proportional $\lambda$-convexity, external convexity, and strong external
convexity on pseudometric and metric spaces, culminating in a proof under standard Lean axioms of
Menger's fundamental theorem of metric convexity: every complete Menger-convex metric space is a
geodesic space (`TauCeti.IsGeodesicSpace`), so every pair of distinct points is joined by a compact
isometric copy of $[0, d(x, y)]$. We also establish sharpness and separation witnesses on `ℚ`,
`Set.Icc (0 : ℝ) 1`, `Set.Ioo (0 : ℝ) 1`, and `({0, 1} : Set ℝ)`.

## Main declarations

- `Metric.IsMetricSegmentBetween`, `Metric.isMetricSegmentBetween_def`,
  `Metric.isMetricSegmentBetween_iff`: subset-form metric segments joining distinct points `x` and
  `y` via an `Isometry` from `Set.Icc a b` (`a ≤ b`) onto `S`, with
  `Metric.IsMetricSegmentBetween.ne`, `Metric.IsMetricSegmentBetween.dist_pos`,
  `Metric.IsMetricSegmentBetween.left_mem`, `Metric.IsMetricSegmentBetween.right_mem`,
  `Metric.IsMetricSegmentBetween.nonempty`, `Metric.IsMetricSegmentBetween.isCompact`,
  `Metric.IsMetricSegmentBetween.isClosed`, `Metric.IsMetricSegmentBetween.symm`,
  `Metric.IsMetricSegmentBetween.image_isometry`, `IsometryEquiv.isMetricSegmentBetween_image_iff`,
  `Metric.exists_isMetricSegmentBetween_iff_dist_pos`, `Metric.exists_isMetricSegmentBetween_iff`,
  and `Metric.forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace`.
- `Metric.IsMengerConvex`, `Metric.isMengerConvex_iff`, `Metric.exists_strict_between`: Menger's
  strict metric betweenness, with `IsometryEquiv.isMengerConvex_iff`,
  `Metric.instIsMengerConvexOfSubsingleton`,
  `Metric.isMengerConvex_of_forall_exists_isMetricSegmentBetween`,
  `Metric.instIsMengerConvexOfIsGeodesicSpace`, `Metric.instIsMengerConvexOfNormedSpace`, and
  `Convex.isMengerConvex`.
- `Metric.IsLambdaConvexWith`, `Metric.isLambdaConvexWith_def`, `Metric.isLambdaConvexWith_iff`,
  `Metric.IsLambdaConvex`, `Metric.isLambdaConvex_def`, `Metric.isLambdaConvex_iff`: proportional
  $\lambda$-convexity, with `IsometryEquiv.isLambdaConvexWith_iff`,
  `IsometryEquiv.isLambdaConvex_iff`, `Metric.isLambdaConvexWith_of_isGeodesicSpace`,
  `Metric.isLambdaConvex_of_isGeodesicSpace`, `Metric.IsLambdaConvexWith.isMengerConvex`, and
  `Metric.IsLambdaConvex.isMengerConvex`.
- `Metric.IsExternallyConvex`, `Metric.isExternallyConvex_iff`, `Metric.exists_external`,
  `Metric.IsStronglyExternallyConvex`, `Metric.isStronglyExternallyConvex_iff`,
  `Metric.exists_external_of_lt`: external and strong external convexity, with
  `IsometryEquiv.isExternallyConvex_iff`, `IsometryEquiv.isStronglyExternallyConvex_iff`,
  `Metric.instIsStronglyExternallyConvexOfSubsingleton`,
  `Metric.instIsExternallyConvexOfIsStronglyExternallyConvex`, and
  `Metric.instIsStronglyExternallyConvexOfNormedSpace`.
- `Metric.exists_isMetricSegmentBetween_of_complete_isMengerConvex`,
  `Metric.menger_isGeodesicSpace`: Menger's fundamental theorem of metric convexity for complete
  Menger-convex metric spaces.
- `Metric.instIsMengerConvexRat`, `Metric.instIsExternallyConvexRat`,
  `Metric.not_isGeodesicSpace_rat`, `Metric.not_forall_exists_isMetricSegmentBetween_rat`,
  `Metric.not_isStronglyExternallyConvex_rat`, `Metric.instIsMengerConvexIcc`,
  `Metric.not_isExternallyConvex_Icc_zero_one`, `Metric.separation_Icc_zero_one`,
  `Metric.instIsMengerConvexIoo`, `Metric.instIsExternallyConvexIoo`,
  `Metric.not_completeSpace_Ioo_zero_one`, `Metric.not_isStronglyExternallyConvex_Ioo_zero_one`,
  `Metric.separation_Ioo_zero_one`, `Metric.not_isMengerConvex_pair_zero_one`,
  `Metric.separation_pair_zero_one`: sharpness and separation witnesses.

## References

* Jitender Singh, T. D. Narang, *Metrically Round and Sleek Metric Spaces*, arXiv:2108.11203
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Metric segments between distinct points -/

section MetricSegmentPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S` of a pseudometric space `X` is a *metric segment* joining distinct points `x` and
`y` if `x ≠ y` and there exist real numbers `a ≤ b` and an isometry `γ : Set.Icc a b → X` with
range `S` sending `a` to `x` and `b` to `y`. -/
def IsMetricSegmentBetween (S : Set X) (x y : X) : Prop :=
  x ≠ y ∧ ∃ (a b : ℝ) (hab : a ≤ b) (γ : Set.Icc a b → X),
    Isometry γ ∧ Set.range γ = S ∧
      γ ⟨a, Set.left_mem_Icc.2 hab⟩ = x ∧ γ ⟨b, Set.right_mem_Icc.2 hab⟩ = y

/-- Definitional unfolding of `Metric.IsMetricSegmentBetween`. -/
theorem isMetricSegmentBetween_def (S : Set X) (x y : X) :
    IsMetricSegmentBetween S x y =
      (x ≠ y ∧ ∃ (a b : ℝ) (hab : a ≤ b) (γ : Set.Icc a b → X),
        Isometry γ ∧ Set.range γ = S ∧
          γ ⟨a, Set.left_mem_Icc.2 hab⟩ = x ∧ γ ⟨b, Set.right_mem_Icc.2 hab⟩ = y) :=
  rfl

/-- Logical characterization of `Metric.IsMetricSegmentBetween`. -/
@[grind =]
theorem isMetricSegmentBetween_iff {S : Set X} {x y : X} :
    IsMetricSegmentBetween S x y ↔
      x ≠ y ∧ ∃ (a b : ℝ) (hab : a ≤ b) (γ : Set.Icc a b → X),
        Isometry γ ∧ Set.range γ = S ∧
          γ ⟨a, Set.left_mem_Icc.2 hab⟩ = x ∧ γ ⟨b, Set.right_mem_Icc.2 hab⟩ = y :=
  Iff.rfl

/-- The endpoints of a metric segment are distinct. -/
theorem IsMetricSegmentBetween.ne {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : x ≠ y := h.1

/-- In any pseudometric space, the endpoints of a metric segment lie at strictly positive distance
from each other. -/
theorem IsMetricSegmentBetween.dist_pos {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : 0 < dist x y := by
  obtain ⟨hxy, a, b, hab, γ, hγ, -, hxa, hyb⟩ := h
  have hlt : a < b := hab.lt_of_ne fun heq ↦ by subst heq; exact hxy (hxa.symm.trans hyb)
  rw [← hxa, ← hyb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  linarith

/-- The left endpoint `x` belongs to any metric segment joining `x` and `y`. -/
theorem IsMetricSegmentBetween.left_mem {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : x ∈ S := by
  obtain ⟨-, a, b, hab, γ, -, rfl, rfl, -⟩ := h
  exact mem_range_self (f := γ) ⟨a, left_mem_Icc.2 hab⟩

/-- The right endpoint `y` belongs to any metric segment joining `x` and `y`. -/
theorem IsMetricSegmentBetween.right_mem {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : y ∈ S := by
  obtain ⟨-, a, b, hab, γ, -, rfl, -, rfl⟩ := h
  exact mem_range_self (f := γ) ⟨b, right_mem_Icc.2 hab⟩

/-- Every metric segment is nonempty. -/
theorem IsMetricSegmentBetween.nonempty {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : S.Nonempty := ⟨x, h.left_mem⟩

/-- Every metric segment in a pseudometric space is compact. -/
theorem IsMetricSegmentBetween.isCompact {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : IsCompact S := by
  obtain ⟨-, a, b, -, γ, hγ, rfl, -, -⟩ := h
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact isCompact_range hγ.continuous

/-- Reversing the interval parametrization shows that `IsMetricSegmentBetween` is symmetric in its
endpoints. -/
theorem IsMetricSegmentBetween.symm {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : IsMetricSegmentBetween S y x := by
  obtain ⟨hxy, a, b, hab, γ, hγ, hrng, hxa, hyb⟩ := h
  let ρ : Icc a b → Icc a b :=
    fun t ↦ ⟨a + b - t.val, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  have hρ_isom : Isometry ρ := Isometry.of_dist_eq fun s t ↦ by
    simp only [ρ, Subtype.dist_eq, Real.dist_eq]
    rw [show a + b - s.val - (a + b - t.val) = t.val - s.val by ring, abs_sub_comm]
  have hρ_surj : Function.Surjective ρ := fun t ↦ ⟨ρ t, Subtype.ext (by simp [ρ])⟩
  refine ⟨hxy.symm, a, b, hab, γ ∘ ρ, hγ.comp hρ_isom, ?_, ?_, ?_⟩
  · rw [range_comp, hρ_surj.range_eq, image_univ, hrng]
  · simp only [Function.comp_apply, ρ, add_sub_cancel_left, hyb]
  · simp only [Function.comp_apply, ρ, add_sub_cancel_right, hxa]

/-- Pushing a metric segment forward along an isometry yields a metric segment between the image
endpoints. -/
theorem IsMetricSegmentBetween.image_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    {S : Set X} {x y : X} (h : IsMetricSegmentBetween S x y) (hf : Isometry f) :
    IsMetricSegmentBetween (f '' S) (f x) (f y) := by
  have hdist : 0 < dist (f x) (f y) := (hf.dist_eq x y).symm ▸ h.dist_pos
  have hfxy : f x ≠ f y := fun heq ↦ by rw [heq, dist_self] at hdist; exact lt_irrefl 0 hdist
  obtain ⟨-, a, b, hab, γ, hγ, rfl, hxa, hyb⟩ := h
  exact ⟨hfxy, a, b, hab, f ∘ γ, hf.comp hγ, range_comp f γ, by simp [hxa], by simp [hyb]⟩

/-- Isometric equivalences preserve `IsMetricSegmentBetween` under set image. -/
@[simp, grind =]
theorem _root_.IsometryEquiv.isMetricSegmentBetween_image_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {S : Set X} {x y : X} :
    IsMetricSegmentBetween (e '' S) (e x) (e y) ↔ IsMetricSegmentBetween S x y :=
  ⟨fun h ↦ by simpa [image_image] using h.image_isometry e.symm.isometry,
    fun h ↦ h.image_isometry e.isometry⟩

/-- In a pseudometric space, a metric segment joining `x` and `y` exists if and only if
`0 < dist x y` and there exists a unit-interval geodesic segment from `x` to `y`. -/
theorem exists_isMetricSegmentBetween_iff_dist_pos {x y : X} :
    (∃ S : Set X, IsMetricSegmentBetween S x y) ↔
      0 < dist x y ∧ ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y := by
  constructor
  · rintro ⟨S, hS⟩
    have hpos : 0 < dist x y := hS.dist_pos
    obtain ⟨-, a, b, hab, γ, hγ, -, hxa, hyb⟩ := hS
    have hba : b - a = dist x y := by
      rw [← hxa, ← hyb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    let η : ℝ → X := fun u ↦ γ (projIcc a b hab (a + u * (b - a)))
    have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → a + u * (b - a) ∈ Icc a b := fun hu ↦
      ⟨by nlinarith [hu.1, sub_nonneg.2 hab], by nlinarith [hu.2, sub_nonneg.2 hab]⟩
    refine ⟨hpos, η, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · simp only [η, zero_mul, add_zero]; rw [projIcc_of_mem hab (left_mem_Icc.2 hab), hxa]
    · simp only [η, one_mul, add_sub_cancel]; rw [projIcc_of_mem hab (right_mem_Icc.2 hab), hyb]
    · simp only [η, projIcc_of_mem hab (hmem hs), projIcc_of_mem hab (hmem ht)]
      rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
        show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.2 hab), hba]
  · rintro ⟨hpos, η, hη⟩
    have hxy : x ≠ y := fun heq ↦ by rw [heq, dist_self] at hpos; exact lt_irrefl 0 hpos
    let L : ℝ := dist x y
    have hdiv : ∀ t : Icc (0 : ℝ) L, t.val / L ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨div_nonneg t.property.1 hpos.le, (div_le_one hpos).2 t.property.2⟩
    let γ : Icc (0 : ℝ) L → X := fun t ↦ η (t.val / L)
    have hγ_isom : Isometry γ := Isometry.of_dist_eq fun s t ↦ by
      simp only [γ]; rw [hη.dist_eq _ (hdiv s) _ (hdiv t), ← sub_div, abs_div, abs_of_pos hpos,
        div_mul_cancel₀ _ hpos.ne', Subtype.dist_eq, Real.dist_eq]
    refine ⟨range γ, hxy, 0, L, hpos.le, γ, hγ_isom, rfl, by simp [γ, hη.source], ?_⟩
    change η (L / L) = y; rw [div_self hpos.ne', hη.target]

end MetricSegmentPseudo

section MetricSegmentMetric

variable {X : Type*} [MetricSpace X]

/-- Every metric segment in a metric space is closed. -/
theorem IsMetricSegmentBetween.isClosed {S : Set X} {x y : X}
    (h : IsMetricSegmentBetween S x y) : IsClosed S := h.isCompact.isClosed

/-- In a metric space, a metric segment joining `x` and `y` exists if and only if `x ≠ y` and there
exists a geodesic segment from `x` to `y`. -/
theorem exists_isMetricSegmentBetween_iff {x y : X} :
    (∃ S : Set X, IsMetricSegmentBetween S x y) ↔
      x ≠ y ∧ ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y := by
  rw [exists_isMetricSegmentBetween_iff_dist_pos, dist_pos]

/-- A metric space admits a metric segment between every pair of distinct points if and only if it
is a geodesic space. -/
theorem forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace :
    (∀ x y : X, x ≠ y → ∃ S : Set X, IsMetricSegmentBetween S x y) ↔
      TauCeti.IsGeodesicSpace X := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h x y hxy ↦
    exists_isMetricSegmentBetween_iff.2 ⟨hxy, h.exists_isGeodesicSegment x y⟩⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun _ ↦ x, TauCeti.isGeodesicSegment_const x⟩
  · exact (exists_isMetricSegmentBetween_iff.1 (h x y hxy)).2

end MetricSegmentMetric

/-! ### Menger metric convexity -/

/-- A pseudometric space `X` is *Menger-convex* if between any two distinct points `x ≠ y` there
exists a point `z` distinct from both `x` and `y` satisfying `dist x z + dist z y = dist x y`. -/
class IsMengerConvex (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Between any two distinct points there is a strict metric intermediate point. -/
  exists_strict_between :
    ∀ ⦃x y : X⦄, x ≠ y → ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y

section MengerConvexPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsMengerConvex`. -/
@[grind =]
theorem isMengerConvex_iff :
    IsMengerConvex X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y :=
  ⟨fun h ↦ h.exists_strict_between, fun h ↦ ⟨h⟩⟩

/-- In a Menger-convex pseudometric space, any two distinct points admit a strict metric
intermediate point. -/
theorem exists_strict_between [IsMengerConvex X] {x y : X} (hxy : x ≠ y) :
    ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y :=
  IsMengerConvex.exists_strict_between hxy

private lemma isMengerConvex_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (hX : IsMengerConvex X) : IsMengerConvex Y where
  exists_strict_between x y hxy := by
    obtain ⟨z, hzx, hzy, hdist⟩ := hX.exists_strict_between
      (x := e.symm x) (y := e.symm y) (fun heq ↦ hxy (by simpa using congrArg e heq))
    refine ⟨e z, fun h ↦ hzx (by simpa using congrArg e.symm h),
      fun h ↦ hzy (by simpa using congrArg e.symm h), ?_⟩
    rwa [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq, e.dist_eq, e.dist_eq]

/-- Menger metric convexity is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isMengerConvex_iff {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsMengerConvex X ↔ IsMengerConvex Y :=
  ⟨isMengerConvex_of_isometryEquiv e, isMengerConvex_of_isometryEquiv e.symm⟩

/-- Every subsingleton pseudometric space is vacuously Menger-convex. -/
instance instIsMengerConvexOfSubsingleton [Subsingleton X] : IsMengerConvex X where
  exists_strict_between _ _ hxy := (hxy (Subsingleton.elim _ _)).elim

/-- If every pair of distinct points in a pseudometric space can be joined by a metric segment,
then the space is Menger-convex. -/
theorem isMengerConvex_of_forall_exists_isMetricSegmentBetween
    (h : ∀ x y : X, x ≠ y → ∃ S : Set X, IsMetricSegmentBetween S x y) :
    IsMengerConvex X where
  exists_strict_between x y hxy := by
    obtain ⟨S, hS⟩ := h x y hxy
    have hpos : 0 < dist x y := hS.dist_pos
    obtain ⟨-, a, b, hab, γ, hγ, -, hxa, hyb⟩ := hS
    have hba : b - a = dist x y := by
      rw [← hxa, ← hyb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    let m : Icc a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
    have hdxm : dist x (γ m) = (b - a) / 2 := by
      rw [← hxa, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
        show a - (a + b) / 2 = -((b - a) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith [sub_nonneg.2 hab])]
    have hdmy : dist (γ m) y = (b - a) / 2 := by
      rw [← hyb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
        show (a + b) / 2 - b = -((b - a) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith [sub_nonneg.2 hab])]
    exact ⟨γ m, fun hzx ↦ by rw [hzx, dist_self] at hdxm; linarith,
      fun hzy ↦ by rw [hzy, dist_self] at hdmy; linarith, by linarith⟩

end MengerConvexPseudo

section MengerConvexMetric

variable {X : Type*} [MetricSpace X]

/-- Every geodesic metric space is Menger-convex. -/
instance instIsMengerConvexOfIsGeodesicSpace [TauCeti.IsGeodesicSpace X] : IsMengerConvex X :=
  isMengerConvex_of_forall_exists_isMetricSegmentBetween
    (forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace.2 ‹_›)

end MengerConvexMetric

section MengerConvexNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every real normed vector space is Menger-convex. -/
instance instIsMengerConvexOfNormedSpace : IsMengerConvex E := inferInstance

/-- Any real-convex subset of a real normed vector space is Menger-convex in the induced subspace
metric. -/
theorem _root_.Convex.isMengerConvex {s : Set E} (hs : Convex ℝ s) : IsMengerConvex s where
  exists_strict_between x y hxy := by
    have hnorm_pos : 0 < ‖(x : E) - (y : E)‖ := norm_sub_pos_iff.2 (Subtype.coe_ne_coe.2 hxy)
    let z : s := ⟨(1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (y : E),
      hs x.property y.property (by norm_num) (by norm_num) (by norm_num)⟩
    have hxz : dist x z = (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm,
        show (x : E) - ((1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (y : E)) =
          (1 / 2 : ℝ) • ((x : E) - (y : E)) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hzy : dist z y = (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm,
        show (1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (y : E) - (y : E) =
          (1 / 2 : ℝ) • ((x : E) - (y : E)) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact ⟨z, fun hzx ↦ by rw [hzx, dist_self] at hxz; linarith,
      fun hzy' ↦ by rw [hzy', dist_self] at hzy; linarith,
      by rw [hxz, hzy, Subtype.dist_eq, dist_eq_norm]; ring⟩

end MengerConvexNormed

/-! ### Proportional $\lambda$-convexity -/

/-- A pseudometric space `X` is `λ`-convex (`IsLambdaConvexWith X lam`) if `0 < lam < 1` and for
every pair of points `x, y : X` there exists `z : X` with `dist z x = (1 - lam) * dist x y` and
`dist z y = lam * dist x y`. -/
def IsLambdaConvexWith (X : Type*) [PseudoMetricSpace X] (lam : ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧
    ∀ x y : X, ∃ z : X, dist z x = (1 - lam) * dist x y ∧ dist z y = lam * dist x y

/-- Definitional unfolding of `Metric.IsLambdaConvexWith`. -/
theorem isLambdaConvexWith_def (X : Type*) [PseudoMetricSpace X] (lam : ℝ) :
    IsLambdaConvexWith X lam =
      (0 < lam ∧ lam < 1 ∧
        ∀ x y : X, ∃ z : X, dist z x = (1 - lam) * dist x y ∧ dist z y = lam * dist x y) :=
  rfl

/-- A pseudometric space `X` is proportionally $\lambda$-convex (`IsLambdaConvex X`) if there
exists `lam : ℝ` such that `IsLambdaConvexWith X lam`. -/
def IsLambdaConvex (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ lam : ℝ, IsLambdaConvexWith X lam

/-- Definitional unfolding of `Metric.IsLambdaConvex`. -/
theorem isLambdaConvex_def (X : Type*) [PseudoMetricSpace X] :
    IsLambdaConvex X = ∃ lam : ℝ, IsLambdaConvexWith X lam :=
  rfl

section LambdaConvexPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsLambdaConvexWith`. -/
@[grind =]
theorem isLambdaConvexWith_iff {lam : ℝ} :
    IsLambdaConvexWith X lam ↔
      0 < lam ∧ lam < 1 ∧
        ∀ x y : X, ∃ z : X, dist z x = (1 - lam) * dist x y ∧ dist z y = lam * dist x y :=
  Iff.rfl

/-- Logical characterization of `Metric.IsLambdaConvex`. -/
@[grind =]
theorem isLambdaConvex_iff :
    IsLambdaConvex X ↔ ∃ lam : ℝ, IsLambdaConvexWith X lam :=
  Iff.rfl

/-- Every space satisfying `IsLambdaConvexWith X lam` satisfies `IsLambdaConvex X`. -/
theorem IsLambdaConvexWith.isLambdaConvex {lam : ℝ} (h : IsLambdaConvexWith X lam) :
    IsLambdaConvex X :=
  ⟨lam, h⟩

private lemma isLambdaConvexWith_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {lam : ℝ} (hX : IsLambdaConvexWith X lam) : IsLambdaConvexWith Y lam := by
  obtain ⟨h0, h1, hpt⟩ := hX
  refine ⟨h0, h1, fun x y ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := hpt (e.symm x) (e.symm y)
  exact ⟨e z, by rwa [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq, e.dist_eq],
    by rwa [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq, e.dist_eq]⟩

/-- `IsLambdaConvexWith` is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isLambdaConvexWith_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {lam : ℝ} :
    IsLambdaConvexWith X lam ↔ IsLambdaConvexWith Y lam :=
  ⟨isLambdaConvexWith_of_isometryEquiv e, isLambdaConvexWith_of_isometryEquiv e.symm⟩

/-- `IsLambdaConvex` is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isLambdaConvex_iff {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsLambdaConvex X ↔ IsLambdaConvex Y :=
  exists_congr fun _ ↦ e.isLambdaConvexWith_iff

/-- Every geodesic pseudometric space satisfies `IsLambdaConvexWith X lam` for every
`lam ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isLambdaConvexWith_of_isGeodesicSpace [TauCeti.IsGeodesicSpace X] {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) : IsLambdaConvexWith X lam := by
  refine ⟨hlam.1, hlam.2, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have ht : 1 - lam ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
  exact ⟨γ (1 - lam), by rw [dist_comm, hγ.dist_source_apply ht],
    by simpa [sub_sub_cancel] using hγ.dist_apply_target ht⟩

end LambdaConvexPseudo

/-- Every geodesic pseudometric space is proportionally $\lambda$-convex. -/
theorem isLambdaConvex_of_isGeodesicSpace (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : IsLambdaConvex X :=
  ⟨1 / 2, isLambdaConvexWith_of_isGeodesicSpace ⟨by norm_num, by norm_num⟩⟩

section LambdaConvexMetric

variable {X : Type*} [MetricSpace X]

/-- Any metric space satisfying `IsLambdaConvexWith X lam` is Menger-convex. -/
theorem IsLambdaConvexWith.isMengerConvex {lam : ℝ} (h : IsLambdaConvexWith X lam) :
    IsMengerConvex X where
  exists_strict_between x y hxy := by
    obtain ⟨h0, h1, hpt⟩ := h
    obtain ⟨z, hzx, hzy⟩ := hpt x y
    have hpos : 0 < dist x y := dist_pos.2 hxy
    exact ⟨z, dist_pos.1 (hzx ▸ mul_pos (sub_pos.2 h1) hpos),
      dist_pos.1 (hzy ▸ mul_pos h0 hpos), by rw [dist_comm x z, hzx, hzy]; ring⟩

/-- Any proportionally $\lambda$-convex metric space is Menger-convex. -/
theorem IsLambdaConvex.isMengerConvex (h : IsLambdaConvex X) : IsMengerConvex X :=
  let ⟨_, hlam⟩ := h; hlam.isMengerConvex

end LambdaConvexMetric

/-! ### External convexity and strong external convexity -/

/-- A pseudometric space `X` is *externally convex* if for every pair of distinct points `x ≠ y`
there exists `z` distinct from both `x` and `y` satisfying `dist x y + dist y z = dist x z`. -/
class IsExternallyConvex (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Every ordered pair of distinct points admits a strict external prolongation point. -/
  exists_external :
    ∀ ⦃x y : X⦄, x ≠ y → ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z

/-- A pseudometric space `X` is *strongly externally convex* if for every pair of distinct points
`x ≠ y` and every `s > dist x y` there exists `z : X` satisfying `dist x y + dist y z = s` and
`dist x z = s`. -/
class IsStronglyExternallyConvex (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Every ordered pair of distinct points can be prolonged externally to any target distance
  `s > dist x y`. -/
  exists_external_of_lt :
    ∀ ⦃x y : X⦄, x ≠ y → ∀ ⦃s : ℝ⦄, dist x y < s →
      ∃ z : X, dist x y + dist y z = s ∧ dist x z = s

section ExternalConvexPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsExternallyConvex`. -/
@[grind =]
theorem isExternallyConvex_iff :
    IsExternallyConvex X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z :=
  ⟨fun h ↦ h.exists_external, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Metric.IsStronglyExternallyConvex`. -/
@[grind =]
theorem isStronglyExternallyConvex_iff :
    IsStronglyExternallyConvex X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∀ ⦃s : ℝ⦄, dist x y < s →
        ∃ z : X, dist x y + dist y z = s ∧ dist x z = s :=
  ⟨fun h ↦ h.exists_external_of_lt, fun h ↦ ⟨h⟩⟩

/-- In an externally convex pseudometric space, any two distinct points admit a strict external
prolongation point. -/
theorem exists_external [IsExternallyConvex X] {x y : X} (hxy : x ≠ y) :
    ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z :=
  IsExternallyConvex.exists_external hxy

/-- In a strongly externally convex pseudometric space, any two distinct points can be prolonged to
any prescribed distance `s > dist x y`. -/
theorem exists_external_of_lt [IsStronglyExternallyConvex X] {x y : X} (hxy : x ≠ y) {s : ℝ}
    (hs : dist x y < s) : ∃ z : X, dist x y + dist y z = s ∧ dist x z = s :=
  IsStronglyExternallyConvex.exists_external_of_lt hxy hs

private lemma isExternallyConvex_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (hX : IsExternallyConvex X) : IsExternallyConvex Y where
  exists_external x y hxy := by
    obtain ⟨z, hzx, hzy, hdist⟩ := hX.exists_external
      (x := e.symm x) (y := e.symm y) (fun heq ↦ hxy (by simpa using congrArg e heq))
    refine ⟨e z, fun h ↦ hzx (by simpa using congrArg e.symm h),
      fun h ↦ hzy (by simpa using congrArg e.symm h), ?_⟩
    rwa [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq, e.dist_eq, e.dist_eq]

/-- External convexity is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isExternallyConvex_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : IsExternallyConvex X ↔ IsExternallyConvex Y :=
  ⟨isExternallyConvex_of_isometryEquiv e, isExternallyConvex_of_isometryEquiv e.symm⟩

private lemma isStronglyExternallyConvex_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (hX : IsStronglyExternallyConvex X) : IsStronglyExternallyConvex Y where
  exists_external_of_lt x y hxy s hs := by
    obtain ⟨z, hsum, hxz⟩ := hX.exists_external_of_lt (x := e.symm x) (y := e.symm y)
      (fun heq ↦ hxy (by simpa using congrArg e heq)) (by simpa [e.symm.dist_eq] using hs)
    exact ⟨e z, by rwa [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq, e.dist_eq],
      by rwa [← e.apply_symm_apply x, e.dist_eq]⟩

/-- Strong external convexity is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isStronglyExternallyConvex_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : IsStronglyExternallyConvex X ↔ IsStronglyExternallyConvex Y :=
  ⟨isStronglyExternallyConvex_of_isometryEquiv e,
    isStronglyExternallyConvex_of_isometryEquiv e.symm⟩

/-- Every subsingleton pseudometric space is vacuously strongly externally convex. -/
instance instIsStronglyExternallyConvexOfSubsingleton [Subsingleton X] :
    IsStronglyExternallyConvex X where
  exists_external_of_lt _ _ hxy _ _ := (hxy (Subsingleton.elim _ _)).elim

/-- Every strongly externally convex pseudometric space is externally convex. -/
instance instIsExternallyConvexOfIsStronglyExternallyConvex [IsStronglyExternallyConvex X] :
    IsExternallyConvex X where
  exists_external x y hxy := by
    obtain ⟨z, hsum, hxz⟩ := exists_external_of_lt hxy (lt_add_one (dist x y))
    exact ⟨z, fun hzx ↦ by rw [hzx, dist_self] at hxz; linarith [dist_nonneg (x := x) (y := y)],
      fun hzy ↦ by rw [hzy, dist_self] at hsum; linarith, hsum.trans hxz.symm⟩

end ExternalConvexPseudo

section ExternalConvexNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every real normed vector space is strongly externally convex: for `x ≠ y` and `dist x y < s`,
the affine ray point `x + (s / ‖y - x‖) • (y - x)` satisfies `dist x z = s` and
`dist x y + dist y z = s`. -/
instance instIsStronglyExternallyConvexOfNormedSpace : IsStronglyExternallyConvex E where
  exists_external_of_lt x y hxy s hs := by
    have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hxy.symm
    have hdist_eq : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
    have hs_pos : 0 < s := by linarith
    have hratio_gt : 1 < s / ‖y - x‖ := (one_lt_div hnorm_pos).2 (hdist_eq ▸ hs)
    let z : E := x + (s / ‖y - x‖) • (y - x)
    have hxz : dist x z = s := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hs_pos.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hyz : dist y z = s - ‖y - x‖ := by
      rw [dist_comm, dist_eq_norm,
        show x + (s / ‖y - x‖) • (y - x) - y = (s / ‖y - x‖ - 1) • (y - x) by module,
        norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
        div_mul_cancel₀ _ hnorm_pos.ne']
    exact ⟨z, by linarith, hxz⟩

end ExternalConvexNormed

/-! ### Menger's fundamental theorem of metric convexity -/

section MengerFundamentalTheorem

@[ext]
private structure PartialClosedSegment {X : Type*} [PseudoMetricSpace X] (x y : X) where
  dom : Set ℝ
  toFun : ℝ → X
  dom_subset : dom ⊆ Icc 0 (dist x y)
  isClosed_dom : IsClosed dom
  zero_mem : 0 ∈ dom
  dist_mem : dist x y ∈ dom
  map_zero : toFun 0 = x
  map_dist : toFun (dist x y) = y
  map_outside : ∀ t, t ∉ dom → toFun t = x
  dist_eq : ∀ s ∈ dom, ∀ t ∈ dom, dist (toFun s) (toFun t) = |s - t|

private instance instPartialOrderPartialClosedSegment {X : Type*} [PseudoMetricSpace X]
    (x y : X) : PartialOrder (PartialClosedSegment x y) where
  le p₁ p₂ := p₁.dom ⊆ p₂.dom ∧ EqOn p₁.toFun p₂.toFun p₁.dom
  le_refl _ := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun _ ht ↦ (h₁₂.2 ht).trans (h₂₃.2 (h₁₂.1 ht))⟩
  le_antisymm p₁ p₂ h₁₂ h₂₁ := by
    have hdom : p₁.dom = p₂.dom := Subset.antisymm h₁₂.1 h₂₁.1
    ext t
    · rw [hdom]
    · by_cases ht : t ∈ p₁.dom
      · exact h₁₂.2 ht
      · rw [p₁.map_outside t ht, p₂.map_outside t (hdom ▸ ht)]

private noncomputable def basePartialSegment {X : Type*} [MetricSpace X] {x y : X}
    (hxy : x ≠ y) : PartialClosedSegment x y := by
  classical
  have hpos : 0 < dist x y := dist_pos.2 hxy
  refine
    { dom := {0, dist x y}
      toFun := fun t ↦ if t = dist x y then y else x
      dom_subset := fun t ht ↦ by
        rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      isClosed_dom := insert_eq (0 : ℝ) {dist x y} ▸ isClosed_singleton.union isClosed_singleton
      zero_mem := mem_insert 0 _
      dist_mem := mem_insert_of_mem 0 rfl
      map_zero := by split_ifs with h0; exacts [(hpos.ne h0).elim, rfl]
      map_dist := by simp
      map_outside := fun t ht ↦ by
        split_ifs with hteq; exacts [(ht (mem_insert_of_mem 0 hteq)).elim, rfl]
      dist_eq := fun s hs t ht ↦ ?_ }
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp
  · simp only [↓reduceIte]; split_ifs with h0
    · exact (hpos.ne h0).elim
    · rw [zero_sub, abs_neg, abs_of_pos hpos]
  · simp only [↓reduceIte]; split_ifs with h0
    · exact (hpos.ne h0).elim
    · rw [sub_zero, abs_of_pos hpos, dist_comm]
  · simp

private lemma bddAbove_chain_partialClosedSegment {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x y : X} (hxy : x ≠ y) {c : Set (PartialClosedSegment x y)} (hc : IsChain (· ≤ ·) c) :
    BddAbove c := by
  classical
  by_cases hne : c.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let U : Set ℝ := ⋃ p ∈ c, p.dom
    have hcl_sub : closure U ⊆ Icc 0 (dist x y) :=
      closure_minimal (iUnion₂_subset fun p _ ↦ p.dom_subset) isClosed_Icc
    have h0U : (0 : ℝ) ∈ U := mem_iUnion₂.2 ⟨p₀, hp₀, p₀.zero_mem⟩
    have hLU : dist x y ∈ U := mem_iUnion₂.2 ⟨p₀, hp₀, p₀.dist_mem⟩
    let pick : U → PartialClosedSegment x y := fun u ↦ (mem_iUnion₂.1 u.property).choose
    have hpick_c : ∀ u : U, pick u ∈ c := fun u ↦ (mem_iUnion₂.1 u.property).choose_spec.1
    have hpick_dom : ∀ u : U, u.val ∈ (pick u).dom :=
      fun u ↦ (mem_iUnion₂.1 u.property).choose_spec.2
    let γU : U → X := fun u ↦ (pick u).toFun u.val
    have hγU_eq : ∀ {p : PartialClosedSegment x y}, p ∈ c → ∀ u : U, u.val ∈ p.dom →
        γU u = p.toFun u.val := fun hp u hu ↦
      (hc.total (hpick_c u) hp).elim (fun hle ↦ hle.2 (hpick_dom u)) (fun hle ↦ (hle.2 hu).symm)
    have hγU_isom : Isometry γU := Isometry.of_dist_eq fun u v ↦ by
      rcases hc.total (hpick_c u) (hpick_c v) with hle | hle
      · rw [hγU_eq (hpick_c v) u (hle.1 (hpick_dom u)), hγU_eq (hpick_c v) v (hpick_dom v),
          (pick v).dist_eq u.val (hle.1 (hpick_dom u)) v.val (hpick_dom v),
          Subtype.dist_eq, Real.dist_eq]
      · rw [hγU_eq (hpick_c u) u (hpick_dom u), hγU_eq (hpick_c u) v (hle.1 (hpick_dom v)),
          (pick u).dist_eq u.val (hpick_dom u) v.val (hle.1 (hpick_dom v)),
          Subtype.dist_eq, Real.dist_eq]
    let inc : U → closure U := inclusion subset_closure
    have hinc_ui : IsUniformInducing inc :=
      (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
    have hinc_dense : DenseRange inc := (denseRange_inclusion_iff subset_closure).2 Subset.rfl
    let γBar : closure U → X := (hinc_ui.isDenseInducing hinc_dense).extend γU
    have hγBar_cont : Continuous γBar :=
      (uniformContinuous_uniformly_extend hinc_ui hinc_dense hγU_isom.uniformContinuous).continuous
    have hγBar_inc : ∀ u : U, γBar (inc u) = γU u :=
      uniformly_extend_of_ind hinc_ui hinc_dense hγU_isom.uniformContinuous
    have hγBar_dist : ∀ a b : closure U, dist (γBar a) (γBar b) = |a.val - b.val| := by
      let f₁ : closure U × closure U → ℝ := fun q ↦ dist (γBar q.1) (γBar q.2)
      let f₂ : closure U × closure U → ℝ := fun q ↦ |q.1.val - q.2.val|
      have heq : f₁ = f₂ := by
        refine (hinc_dense.prodMap hinc_dense).equalizer (by fun_prop) (by fun_prop) ?_
        ext ⟨u, v⟩
        simp only [Function.comp_apply, Prod.map_apply, f₁, f₂, hγBar_inc, inc, inclusion]
        rw [hγU_isom.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact fun a b ↦ congrFun heq (a, b)
    have h0cl : (0 : ℝ) ∈ closure U := subset_closure h0U
    have hLcl : dist x y ∈ closure U := subset_closure hLU
    let ub : PartialClosedSegment x y :=
      { dom := closure U
        toFun := fun t ↦ if ht : t ∈ closure U then γBar ⟨t, ht⟩ else x
        dom_subset := hcl_sub
        isClosed_dom := isClosed_closure
        zero_mem := h0cl
        dist_mem := hLcl
        map_zero := by
          simp only [h0cl, ↓reduceDIte]
          exact (hγBar_inc ⟨0, h0U⟩).trans ((hγU_eq hp₀ ⟨0, h0U⟩ p₀.zero_mem).trans p₀.map_zero)
        map_dist := by
          simp only [hLcl, ↓reduceDIte]
          exact (hγBar_inc ⟨dist x y, hLU⟩).trans
            ((hγU_eq hp₀ ⟨dist x y, hLU⟩ p₀.dist_mem).trans p₀.map_dist)
        map_outside := fun t ht ↦ by simp [ht]
        dist_eq := fun s hs t ht ↦ by simp only [hs, ht, ↓reduceDIte]; exact hγBar_dist ⟨s, hs⟩ _ }
    refine ⟨ub, fun p hp ↦ ⟨fun t ht ↦ subset_closure (mem_iUnion₂.2 ⟨p, hp, ht⟩), fun t ht ↦ ?_⟩⟩
    have htU : t ∈ U := mem_iUnion₂.2 ⟨p, hp, ht⟩
    have htcl : t ∈ closure U := subset_closure htU
    change p.toFun t = if hcl : t ∈ closure U then γBar ⟨t, hcl⟩ else x
    simp only [htcl, ↓reduceDIte]
    exact ((hγBar_inc ⟨t, htU⟩).trans (hγU_eq hp ⟨t, htU⟩ ht)).symm
  · exact ⟨basePartialSegment hxy, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩

private lemma dom_eq_Icc_of_isMax_partialClosedSegment {X : Type*} [MetricSpace X]
    [IsMengerConvex X] {x y : X} {p : PartialClosedSegment x y} (hp : IsMax p) :
    p.dom = Icc 0 (dist x y) := by
  classical
  refine Subset.antisymm p.dom_subset fun t₀ ht₀ ↦ ?_
  by_contra ht₀_notMem
  let A : Set ℝ := p.dom ∩ Icc 0 t₀
  let B : Set ℝ := p.dom ∩ Icc t₀ (dist x y)
  have hA_bdd : BddAbove A := ⟨t₀, fun _ hs ↦ hs.2.2⟩
  have hB_bdd : BddBelow B := ⟨t₀, fun _ hs ↦ hs.2.1⟩
  let a : ℝ := sSup A
  let b : ℝ := sInf B
  have ha_mem : a ∈ A :=
    (p.isClosed_dom.inter isClosed_Icc).csSup_mem ⟨0, p.zero_mem, le_rfl, ht₀.1⟩ hA_bdd
  have hb_mem : b ∈ B :=
    (p.isClosed_dom.inter isClosed_Icc).csInf_mem ⟨dist x y, p.dist_mem, ht₀.2, le_rfl⟩ hB_bdd
  have ha_lt : a < t₀ := ha_mem.2.2.lt_of_ne fun heq ↦ ht₀_notMem (heq ▸ ha_mem.1)
  have hb_gt : t₀ < b := hb_mem.2.1.lt_of_ne' fun heq ↦ ht₀_notMem (heq ▸ hb_mem.1)
  have hab : a < b := ha_lt.trans hb_gt
  have hdisj : ∀ s ∈ p.dom, s ≤ a ∨ b ≤ s := fun s hs ↦ by
    obtain ⟨hs0, hsL⟩ := p.dom_subset hs
    exact (le_total s t₀).imp (fun hst ↦ le_csSup hA_bdd ⟨hs, hs0, hst⟩)
      (fun hts ↦ csInf_le hB_bdd ⟨hs, hts, hsL⟩)
  have hdist_ab : dist (p.toFun a) (p.toFun b) = b - a := by
    rw [p.dist_eq a ha_mem.1 b hb_mem.1, abs_of_neg (sub_neg.2 hab), neg_sub]
  obtain ⟨z, hza, hzb, hsum⟩ := exists_strict_between
    (x := p.toFun a) (y := p.toFun b) (fun heq ↦ by rw [heq, dist_self] at hdist_ab; linarith)
  rw [hdist_ab] at hsum
  have hdaz_pos : 0 < dist (p.toFun a) z := dist_pos.2 hza.symm
  have hdzb_pos : 0 < dist z (p.toFun b) := dist_pos.2 hzb
  let t₁ : ℝ := a + dist (p.toFun a) z
  have hat₁ : a < t₁ := by dsimp [t₁]; linarith
  have ht₁b : t₁ < b := by dsimp [t₁]; linarith
  have ht₁_Icc : t₁ ∈ Icc 0 (dist x y) := ⟨by linarith [ha_mem.2.1], by linarith [hb_mem.2.2]⟩
  have ht₁_notMem : t₁ ∉ p.dom := fun ht₁_dom ↦ by rcases hdisj t₁ ht₁_dom with h | h <;> linarith
  have hdist_s_z : ∀ s ∈ p.dom, dist (p.toFun s) z = |s - t₁| := fun s hs ↦ by
    rcases hdisj s hs with hsa | hbs
    · have hdsa : dist (p.toFun s) (p.toFun a) = a - s := by
        rw [p.dist_eq s hs a ha_mem.1, abs_of_nonpos (sub_nonpos.2 hsa), neg_sub]
      have hdsb : dist (p.toFun s) (p.toFun b) = b - s := by
        rw [p.dist_eq s hs b hb_mem.1, abs_of_neg (by linarith), neg_sub]
      have htri₁ := dist_triangle (p.toFun s) (p.toFun a) z
      have htri₂ := dist_triangle (p.toFun s) z (p.toFun b)
      rw [abs_of_neg (by linarith), neg_sub]; dsimp [t₁] at *; linarith
    · have hdbs : dist (p.toFun b) (p.toFun s) = s - b := by
        rw [p.dist_eq b hb_mem.1 s hs, abs_of_nonpos (sub_nonpos.2 hbs), neg_sub]
      have hdas : dist (p.toFun a) (p.toFun s) = s - a := by
        rw [p.dist_eq a ha_mem.1 s hs, abs_of_neg (by linarith), neg_sub]
      have htri₁ := dist_triangle (p.toFun s) (p.toFun b) z
      have htri₂ := dist_triangle (p.toFun a) z (p.toFun s)
      rw [dist_comm (p.toFun s) (p.toFun b), dist_comm (p.toFun b) z] at htri₁
      rw [dist_comm z (p.toFun s)] at htri₂
      rw [abs_of_pos (by linarith)]; dsimp [t₁] at *; linarith
  have hne_of_dom : ∀ {t : ℝ}, t ∈ p.dom → t ≠ t₁ := fun ht heq ↦ ht₁_notMem (heq ▸ ht)
  let p' : PartialClosedSegment x y :=
    { dom := insert t₁ p.dom
      toFun := fun t ↦ if t = t₁ then z else p.toFun t
      dom_subset := insert_subset ht₁_Icc p.dom_subset
      isClosed_dom := insert_eq t₁ p.dom ▸ isClosed_singleton.union p.isClosed_dom
      zero_mem := mem_insert_of_mem t₁ p.zero_mem
      dist_mem := mem_insert_of_mem t₁ p.dist_mem
      map_zero := by simp [hne_of_dom p.zero_mem, p.map_zero]
      map_dist := by simp [hne_of_dom p.dist_mem, p.map_dist]
      map_outside := fun t ht ↦ by
        simp [show t ≠ t₁ from fun h ↦ ht (mem_insert_iff.2 (Or.inl h)),
          p.map_outside t fun h ↦ ht (mem_insert_of_mem t₁ h)]
      dist_eq := fun s hs t ht ↦ by
        rcases mem_insert_iff.1 hs with rfl | hs_dom <;>
          rcases mem_insert_iff.1 ht with rfl | ht_dom
        · simp
        · simp only [↓reduceIte, hne_of_dom ht_dom]
          rw [dist_comm, hdist_s_z t ht_dom, abs_sub_comm]
        · simp only [hne_of_dom hs_dom, ↓reduceIte]; exact hdist_s_z s hs_dom
        · simp only [hne_of_dom hs_dom, hne_of_dom ht_dom, ↓reduceIte]
          exact p.dist_eq s hs_dom t ht_dom }
  have hle : p ≤ p' := ⟨subset_insert t₁ p.dom, fun t ht ↦ by
    change p.toFun t = if t = t₁ then z else p.toFun t; simp [hne_of_dom ht]⟩
  exact ht₁_notMem (le_antisymm (hp hle) hle ▸ mem_insert t₁ p.dom)

/-- **Menger's fundamental theorem of metric convexity (segment form).** In a complete
Menger-convex metric space, every pair of distinct points is joined by a metric segment. -/
theorem exists_isMetricSegmentBetween_of_complete_isMengerConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsMengerConvex X] {x y : X} (hxy : x ≠ y) :
    ∃ S : Set X, IsMetricSegmentBetween S x y := by
  obtain ⟨m, hm⟩ := zorn_le fun c hc ↦ bddAbove_chain_partialClosedSegment hxy hc
  have hdom : m.dom = Icc 0 (dist x y) := dom_eq_Icc_of_isMax_partialClosedSegment hm
  have hL : 0 ≤ dist x y := dist_nonneg
  let γ : Icc 0 (dist x y) → X := fun t ↦ m.toFun t.val
  have hγ : Isometry γ := Isometry.of_dist_eq fun s t ↦ by
    simp only [γ]
    rw [m.dist_eq s.val (hdom.symm ▸ s.property) t.val (hdom.symm ▸ t.property), Subtype.dist_eq,
      Real.dist_eq]
  exact ⟨range γ, hxy, 0, dist x y, hL, γ, hγ, rfl, m.map_zero, m.map_dist⟩

/-- **Menger's fundamental theorem of metric convexity (geodesic-space form).** Every complete
Menger-convex metric space is a geodesic space. -/
theorem menger_isGeodesicSpace (X : Type*) [MetricSpace X] [CompleteSpace X] [IsMengerConvex X] :
    TauCeti.IsGeodesicSpace X :=
  forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace.1
    fun _ _ hxy ↦ exists_isMetricSegmentBetween_of_complete_isMengerConvex hxy

end MengerFundamentalTheorem

/-! ### Sharpness and separation counterexamples -/

section Counterexamples

/-- The rational line `ℚ` is Menger-convex under the Euclidean metric `|p - q|`. -/
instance instIsMengerConvexRat : IsMengerConvex ℚ where
  exists_strict_between p q hpq := by
    have hpos : (0 : ℝ) < |(p : ℝ) - (q : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 (Rat.cast_injective.ne hpq))
    let r : ℚ := (p + q) / 2
    have hpr : dist p r = |(p : ℝ) - (q : ℝ)| / 2 := by
      rw [Rat.dist_eq, show (p : ℝ) - (r : ℝ) = ((p : ℝ) - (q : ℝ)) / 2 by push_cast [r]; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrq : dist r q = |(p : ℝ) - (q : ℝ)| / 2 := by
      rw [Rat.dist_eq, show (r : ℝ) - (q : ℝ) = ((p : ℝ) - (q : ℝ)) / 2 by push_cast [r]; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨r, fun h ↦ by rw [h, dist_self] at hpr; linarith,
      fun h ↦ by rw [h, dist_self] at hrq; linarith, by rw [hpr, hrq, Rat.dist_eq]; ring⟩

/-- The rational line `ℚ` is externally convex under the Euclidean metric `|p - q|`. -/
instance instIsExternallyConvexRat : IsExternallyConvex ℚ where
  exists_external p q hpq := by
    have hpos : (0 : ℝ) < |(p : ℝ) - (q : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 (Rat.cast_injective.ne hpq))
    let w : ℚ := 2 * q - p
    have hqw : dist q w = |(p : ℝ) - (q : ℝ)| := by
      rw [Rat.dist_eq, show (q : ℝ) - (w : ℝ) = (p : ℝ) - (q : ℝ) by push_cast [w]; ring]
    have hpw : dist p w = 2 * |(p : ℝ) - (q : ℝ)| := by
      rw [Rat.dist_eq,
        show (p : ℝ) - (w : ℝ) = 2 * ((p : ℝ) - (q : ℝ)) by push_cast [w]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨w, fun h ↦ by rw [h, dist_self] at hpw; linarith,
      fun h ↦ by rw [h, dist_self] at hqw; linarith, by rw [Rat.dist_eq, hqw, hpw]; ring⟩

/-- The rational line `ℚ` is not a geodesic space, showing that `CompleteSpace` cannot be omitted
in `Metric.menger_isGeodesicSpace`. -/
theorem not_isGeodesicSpace_rat : ¬ TauCeti.IsGeodesicSpace ℚ := by
  intro hgeo
  obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment (0 : ℚ) (2 : ℚ)
  have hsqrt_lt : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdist := hγ.dist_source_apply (t := √2 / 2) ⟨by positivity, by linarith⟩
  rw [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg, Rat.dist_eq, Rat.cast_zero, Rat.cast_ofNat,
    zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hdist
  let q : ℚ := γ (√2 / 2)
  change |(q : ℝ)| = √2 at hdist
  rcases le_or_gt (0 : ℝ) (q : ℝ) with hnonneg | hneg
  · exact irrational_sqrt_two ⟨q, by rwa [abs_of_nonneg hnonneg] at hdist⟩
  · exact irrational_sqrt_two ⟨-q, by rw [Rat.cast_neg]; rwa [abs_of_neg hneg] at hdist⟩

/-- Not every pair of distinct rationals can be joined by a metric segment in `ℚ`, showing that
`CompleteSpace` cannot be omitted in
`Metric.exists_isMetricSegmentBetween_of_complete_isMengerConvex`. -/
theorem not_forall_exists_isMetricSegmentBetween_rat :
    ¬ ∀ x y : ℚ, x ≠ y → ∃ S : Set ℚ, IsMetricSegmentBetween S x y := by
  rw [forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace]
  exact not_isGeodesicSpace_rat

/-- The rational line `ℚ` is not strongly externally convex, separating `IsExternallyConvex` from
`IsStronglyExternallyConvex`. -/
theorem not_isStronglyExternallyConvex_rat : ¬ IsStronglyExternallyConvex ℚ := by
  intro hsec
  have hs : dist (0 : ℚ) 1 < √2 := by
    rw [Rat.dist_eq, Rat.cast_zero, Rat.cast_one, zero_sub, abs_neg, abs_one, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨z, -, h0z⟩ := hsec.exists_external_of_lt (zero_ne_one (α := ℚ)) hs
  rw [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg] at h0z
  rcases le_or_gt (0 : ℝ) (z : ℝ) with hnonneg | hneg
  · exact irrational_sqrt_two ⟨z, by rwa [abs_of_nonneg hnonneg] at h0z⟩
  · exact irrational_sqrt_two ⟨-z, by rw [Rat.cast_neg]; rwa [abs_of_neg hneg] at h0z⟩

/-- Every closed real interval `Set.Icc a b` is Menger-convex. -/
instance instIsMengerConvexIcc {a b : ℝ} : IsMengerConvex (Icc a b) :=
  (convex_Icc a b).isMengerConvex

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` is not externally convex. -/
theorem not_isExternallyConvex_Icc_zero_one : ¬ IsExternallyConvex (Icc (0 : ℝ) 1) := by
  intro hext
  obtain ⟨z, -, hzy, hdist⟩ := hext.exists_external
    (x := (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1))
    (y := (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
    (fun h ↦ zero_ne_one (congrArg Subtype.val h))
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.dist_eq] at hdist
  change |0 - 1| + |1 - z.val| = |0 - z.val| at hdist
  rw [zero_sub, abs_neg, abs_one, zero_sub, abs_neg, abs_of_nonneg z.property.1,
    abs_of_nonneg (sub_nonneg.2 z.property.2)] at hdist
  exact hzy (Subtype.ext (by linarith))

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` is nontrivial, complete, and Menger-convex, yet
not externally convex. -/
theorem separation_Icc_zero_one :
    Nontrivial (Icc (0 : ℝ) 1) ∧ CompleteSpace (Icc (0 : ℝ) 1) ∧
      IsMengerConvex (Icc (0 : ℝ) 1) ∧ ¬ IsExternallyConvex (Icc (0 : ℝ) 1) :=
  ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    isClosed_Icc.completeSpace_coe, inferInstance, not_isExternallyConvex_Icc_zero_one⟩

/-- Every open real interval `Set.Ioo a b` is Menger-convex. -/
instance instIsMengerConvexIoo {a b : ℝ} : IsMengerConvex (Ioo a b) :=
  (convex_Ioo a b).isMengerConvex

/-- Every open real interval `Set.Ioo a b` is externally convex. -/
instance instIsExternallyConvexIoo {a b : ℝ} : IsExternallyConvex (Ioo a b) where
  exists_external x y hxy := by
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hxy) with hlt | hgt
    · let z : Ioo a b :=
      ⟨(y.val + b) / 2, ⟨by linarith [x.property.1, y.property.2], by linarith [y.property.2]⟩⟩
      refine ⟨z, Subtype.coe_ne_coe.1 (by dsimp [z]; linarith [y.property.2]),
        Subtype.coe_ne_coe.1 (by dsimp [z]; linarith [y.property.2]), ?_⟩
      simp only [Subtype.dist_eq, Real.dist_eq, z]
      rw [abs_of_neg (sub_neg.2 hlt), abs_of_neg (by linarith [y.property.2]),
        abs_of_neg (by linarith [y.property.2])]; ring
    · let z : Ioo a b :=
      ⟨(a + y.val) / 2, ⟨by linarith [y.property.1], by linarith [y.property.1, x.property.2]⟩⟩
      refine ⟨z, Subtype.coe_ne_coe.1 (by dsimp [z]; linarith [y.property.1]),
        Subtype.coe_ne_coe.1 (by dsimp [z]; linarith [y.property.1]), ?_⟩
      simp only [Subtype.dist_eq, Real.dist_eq, z]
      rw [abs_of_pos (sub_pos.2 hgt), abs_of_pos (by linarith [y.property.1]),
        abs_of_pos (by linarith [y.property.1])]; ring

/-- The open unit interval `Set.Ioo (0 : ℝ) 1` is not complete. -/
theorem not_completeSpace_Ioo_zero_one : ¬ CompleteSpace (Ioo (0 : ℝ) 1) := fun hcomp ↦ by
  have hclosed : IsClosed (Ioo (0 : ℝ) 1) := (completeSpace_coe_iff_isComplete.1 hcomp).isClosed
  have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) :=
    closure_Ioo (zero_ne_one (α := ℝ)) ▸ ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) ((hclosed.closure_eq ▸ h0_mem).1)

/-- The open unit interval `Set.Ioo (0 : ℝ) 1` is not strongly externally convex. -/
theorem not_isStronglyExternallyConvex_Ioo_zero_one :
    ¬ IsStronglyExternallyConvex (Ioo (0 : ℝ) 1) := fun hsec ↦ by
  let x₀ : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let y₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hxy : x₀ ≠ y₀ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [x₀, y₀] at hv
  have hs : dist x₀ y₀ < 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |1 / 4 - 1 / 2| < (2 : ℝ); norm_num
  obtain ⟨z, -, hxz⟩ := hsec.exists_external_of_lt hxy hs
  rw [Subtype.dist_eq, Real.dist_eq] at hxz; change |1 / 4 - z.val| = 2 at hxz
  have hlt : |1 / 4 - z.val| < 2 :=
    abs_lt.2 ⟨by linarith [z.property.2], by linarith [z.property.1]⟩
  linarith

/-- The open unit interval `Set.Ioo (0 : ℝ) 1` is nontrivial, Menger-convex, and externally convex,
yet neither complete nor strongly externally convex. -/
theorem separation_Ioo_zero_one :
    Nontrivial (Ioo (0 : ℝ) 1) ∧ IsMengerConvex (Ioo (0 : ℝ) 1) ∧
      IsExternallyConvex (Ioo (0 : ℝ) 1) ∧ ¬ CompleteSpace (Ioo (0 : ℝ) 1) ∧
      ¬ IsStronglyExternallyConvex (Ioo (0 : ℝ) 1) :=
  ⟨⟨⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩,
      fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv⟩,
    inferInstance, inferInstance, not_completeSpace_Ioo_zero_one,
    not_isStronglyExternallyConvex_Ioo_zero_one⟩

/-- The discrete two-point subspace `({0, 1} : Set ℝ)` is not Menger-convex. -/
theorem not_isMengerConvex_pair_zero_one : ¬ IsMengerConvex ({0, 1} : Set ℝ) := fun hm ↦ by
  obtain ⟨z, hzx, hzy, -⟩ := hm.exists_strict_between
    (x := (⟨0, mem_insert 0 _⟩ : ({0, 1} : Set ℝ)))
    (y := (⟨1, mem_insert_of_mem 0 rfl⟩ : ({0, 1} : Set ℝ)))
    (fun h ↦ zero_ne_one (congrArg Subtype.val h))
  exact z.property.elim (fun hz0 ↦ hzx (Subtype.ext hz0)) (fun hz1 ↦ hzy (Subtype.ext hz1))

/-- The two-point subspace `({0, 1} : Set ℝ)` is nontrivial and complete, yet not Menger-convex. -/
theorem separation_pair_zero_one :
    Nontrivial ({0, 1} : Set ℝ) ∧ CompleteSpace ({0, 1} : Set ℝ) ∧
      ¬ IsMengerConvex ({0, 1} : Set ℝ) := by
  have hclosed : IsClosed ({0, 1} : Set ℝ) :=
    insert_eq (0 : ℝ) {1} ▸ isClosed_singleton.union isClosed_singleton
  exact ⟨⟨⟨0, mem_insert 0 _⟩, ⟨1, mem_insert_of_mem 0 rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    hclosed.completeSpace_coe, not_isMengerConvex_pair_zero_one⟩

end Counterexamples

end Metric
