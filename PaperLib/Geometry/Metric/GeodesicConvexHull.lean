module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import TauCeti.MeasureTheory.Covering.PackingNumber

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Geodesic Convex Hulls, $\mathrm{CAT}(0)$ Shell Retraction, and Hyperbolic Union Containment

Geodesic convex hull closure operator and constructive iterated geodesic join representation in
pseudometric and metric spaces, $\mathrm{CAT}(0)$ closed-ball invariance and diameter preservation,
Borbély's uniform $\mathrm{arsinh}(1)$-neighborhood containment (and curvature-$-k^2$ metric
rescaling) for unions of geodesically convex subsets sharing a basepoint in `KleinBall E`
and `HyperboloidSpace E`, $s$-step iterated geodesic join containment in Gromov
$\delta$-hyperbolic geodesic spaces and variable-curvature $\mathrm{CAT}(-1)$ spaces, the
$\mathrm{CAT}(0)$ geodesic-ray sphere-retraction property of `Metric.catZeroProj` together with the
resulting covering-number tubular shell measure bound and annular sphere-covering bound, and
strictly non-convex intersecting-union witnesses on `PaperLib.Geometry.Hyperbolic.KleinBall` and
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace`.

## Main declarations

- `Metric.geodesicConvexHull`, `Metric.geodesicConvexHull_def`,
  `Metric.mem_geodesicConvexHull_iff`, `Metric.subset_geodesicConvexHull`,
  `Metric.isGeodesicallyConvex_geodesicConvexHull`, `Metric.geodesicConvexHull_min`,
  `Metric.geodesicConvexHull_mono`, `Metric.geodesicConvexHull_idempotent`,
  `Metric.IsGeodesicallyConvex.geodesicConvexHull_eq`, `Metric.geodesicConvexHull_empty`,
  `Metric.geodesicConvexHull_singleton`, `Metric.geodesicConvexHull_univ`:
  closure operator API for the geodesic convex hull of a subset.
- `Metric.geodesicJoin`, `Metric.geodesicJoin_def`, `Metric.mem_geodesicJoin_iff`,
  `Metric.geodesicJoinIter`, `Metric.geodesicConvexHull_eq_iUnion_geodesicJoinIter`:
  constructive iterated geodesic join representation of the geodesic convex hull.
- `Metric.geodesicConvexHull_subset_closedBall_of_subset`,
  `Metric.ediam_geodesicConvexHull_eq`, `Metric.diam_geodesicConvexHull_eq`,
  `Metric.isBounded_geodesicConvexHull_iff`:
  closed-ball invariance, extended and real diameter preservation, and boundedness invariance
  for geodesic convex hulls in $\mathrm{CAT}(0)$ pseudometric spaces.
- `Metric.isGeodesicallyConvex_preimage_toBall_of_convex`,
  `Metric.kleinBall_radial_mem_of_isGeodesicallyConvex`,
  `Metric.kleinBall_geodesicConvexHull_iUnion_near`,
  `Metric.kleinBall_geodesicConvexHull_iUnion_subset_cthickening`,
  `Metric.hyperboloidSpace_geodesicConvexHull_iUnion_near`,
  `Metric.hyperboloidSpace_geodesicConvexHull_iUnion_subset_cthickening`,
  `Metric.geodesicConvexHull_iUnion_subset_cthickening_of_dist_eq_div`:
  Klein-ball Euclidean convexity bridge, Borbély's $\mathrm{arsinh}(1)$-neighborhood containment
  in `KleinBall E` and `HyperboloidSpace E`, and constant-curvature $-k^2$
  metric rescaling to radius $\mathrm{arsinh}(1) / k$.
- `Metric.IsGromovHyperbolicWith.dist_union_le_of_isGeodesicallyConvex`,
  `Metric.IsGromovHyperbolicWith.geodesicSegment_subset_cthickening_union`,
  `Metric.IsGromovHyperbolicWith.geodesicJoin_cthickening_subset_cthickening_iUnion`,
  `Metric.IsGromovHyperbolicWith.geodesicJoinIter_iUnion_subset_cthickening`,
  `Metric.IsCATNegOneSpace.geodesicSegment_subset_cthickening_union`,
  `Metric.IsCATNegOneSpace.geodesicJoinIter_iUnion_subset_cthickening`:
  binary and $s$-step iterated geodesic join neighborhood containment in Gromov $\delta$-hyperbolic
  geodesic spaces and variable-curvature $\mathrm{CAT}(-1)$ spaces.
- `Metric.HasGeodesicRayExtension`, `Metric.hasGeodesicRayExtension_def`,
  `Metric.hasGeodesicRayExtension_iff`, `Metric.hasGeodesicRayExtension_normedSpace`,
  `Metric.hasGeodesicRayExtension_hyperboloidSpace`, `Metric.not_hasGeodesicRayExtension_int`,
  `Metric.exists_sphere_catZeroProj_eq`,
  `Metric.cthickening_inter_closedBall_sdiff_subset_iUnion_catZeroProj`,
  `MeasureTheory.measure_cthickening_inter_closedBall_sdiff_le`,
  `MeasureTheory.coveringNumber_sphere_le_annulus_div_ball`:
  geodesic ray extension, $\mathrm{CAT}(0)$ sphere retraction of `Metric.catZeroProj`, tubular
  shell measure bound for arbitrary closed geodesically convex sets inside a closed ball, and
  annular sphere-covering bound.
- `Metric.geodesicConvexHull_pair_zero_two_real`, `Metric.ediam_geodesicConvexHull_pair_zero_two`,
  `Metric.kleinBall_nonconvex_union_containment_witness`,
  `Metric.hyperboloidSpace_nonconvex_union_containment_witness`,
  `Metric.hyperboloidSpace_real_geodesicConvexHull_union_near_witness`:
  nontrivial witnesses on $\mathbb{R}$, `KleinBall (EuclideanSpace ℝ (Fin 2))`,
  `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`, and `HyperboloidSpace ℝ`.

## References

* Shih-Yu Chang, *Geometric Approach For Majorizing Measures on Hadamard Manifolds*,
  arXiv:2208.03400 (2022) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic

open Set
open scoped ENNReal InnerProductSpace NNReal

namespace Metric

/-! ### Geodesic Convex Hull Closure Operator and Iterated Geodesic Join -/

section GeodesicConvexHull
variable {X : Type*} [PseudoMetricSpace X]

/-- The **geodesic convex hull** of $S \subseteq X$ is the intersection of all geodesically convex
subsets of $X$ containing $S$. -/
def geodesicConvexHull (S : Set X) : Set X :=
  ⋂₀ {C : Set X | IsGeodesicallyConvex C ∧ S ⊆ C}

/-- Equational unfolding of `Metric.geodesicConvexHull`. -/
theorem geodesicConvexHull_def (S : Set X) :
    geodesicConvexHull S = ⋂₀ {C : Set X | IsGeodesicallyConvex C ∧ S ⊆ C} := by rfl

/-- Membership characterization of `Metric.geodesicConvexHull`. -/
@[grind =]
theorem mem_geodesicConvexHull_iff {S : Set X} {x : X} :
    x ∈ geodesicConvexHull S ↔
      ∀ C : Set X, IsGeodesicallyConvex C → S ⊆ C → x ∈ C := by
  simp only [geodesicConvexHull_def, mem_sInter, mem_ofPred_eq, and_imp]

/-- Every subset $S \subseteq X$ is contained in its geodesic convex hull. -/
theorem subset_geodesicConvexHull (S : Set X) : S ⊆ geodesicConvexHull S :=
  fun _ hx ↦ mem_geodesicConvexHull_iff.mpr fun _ _ hSC ↦ hSC hx

/-- The geodesic convex hull of any subset $S \subseteq X$ is geodesically convex. -/
theorem isGeodesicallyConvex_geodesicConvexHull (S : Set X) :
    IsGeodesicallyConvex (geodesicConvexHull S) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_geodesicConvexHull_iff] at hx hy ⊢
  intro C hC hSC
  exact isGeodesicallyConvex_iff.mp hC hγ (hx C hC hSC) (hy C hC hSC) t ht

/-- Minimality of `Metric.geodesicConvexHull`: any geodesically convex set containing $S$ contains
`geodesicConvexHull S`. -/
theorem geodesicConvexHull_min {S C : Set X} (hSC : S ⊆ C) (hC : IsGeodesicallyConvex C) :
    geodesicConvexHull S ⊆ C :=
  fun _ hx ↦ mem_geodesicConvexHull_iff.mp hx C hC hSC

/-- Monotonicity of `Metric.geodesicConvexHull`. -/
theorem geodesicConvexHull_mono {S T : Set X} (hST : S ⊆ T) :
    geodesicConvexHull S ⊆ geodesicConvexHull T :=
  geodesicConvexHull_min (hST.trans (subset_geodesicConvexHull T))
    (isGeodesicallyConvex_geodesicConvexHull T)

/-- Idempotence of `Metric.geodesicConvexHull`. -/
@[simp, grind =]
theorem geodesicConvexHull_idempotent (S : Set X) :
    geodesicConvexHull (geodesicConvexHull S) = geodesicConvexHull S :=
  Subset.antisymm
    (geodesicConvexHull_min Subset.rfl (isGeodesicallyConvex_geodesicConvexHull S))
    (subset_geodesicConvexHull _)

/-- A geodesically convex set equals its own geodesic convex hull. -/
theorem IsGeodesicallyConvex.geodesicConvexHull_eq {C : Set X} (hC : IsGeodesicallyConvex C) :
    geodesicConvexHull C = C :=
  Subset.antisymm (geodesicConvexHull_min Subset.rfl hC) (subset_geodesicConvexHull C)

/-- The geodesic convex hull of the empty set is empty. -/
@[simp, grind =]
theorem geodesicConvexHull_empty : geodesicConvexHull (∅ : Set X) = ∅ :=
  isGeodesicallyConvex_empty.geodesicConvexHull_eq

/-- The geodesic convex hull of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem geodesicConvexHull_univ : geodesicConvexHull (univ : Set X) = univ :=
  isGeodesicallyConvex_univ.geodesicConvexHull_eq

/-- A subset of a pseudometric space is geodesically convex iff it equals its geodesic hull. -/
theorem geodesicConvexHull_eq_self {S : Set X} :
    geodesicConvexHull S = S ↔ IsGeodesicallyConvex S :=
  ⟨fun h ↦ h ▸ isGeodesicallyConvex_geodesicConvexHull S,
    IsGeodesicallyConvex.geodesicConvexHull_eq⟩

/-- The single-step **geodesic join** of $S \subseteq X$: the union of images of all constant-speed
minimizing geodesic segments with endpoints in $S$. -/
def geodesicJoin (S : Set X) : Set X :=
  {z : X | ∃ (x y : X) (γ : ℝ → X) (t : ℝ),
    x ∈ S ∧ y ∈ S ∧ TauCeti.IsGeodesicSegment γ x y ∧ t ∈ Icc (0 : ℝ) 1 ∧ γ t = z}

/-- Equational unfolding of `Metric.geodesicJoin`. -/
theorem geodesicJoin_def (S : Set X) :
    geodesicJoin S =
      {z : X | ∃ (x y : X) (γ : ℝ → X) (t : ℝ),
        x ∈ S ∧ y ∈ S ∧ TauCeti.IsGeodesicSegment γ x y ∧
          t ∈ Icc (0 : ℝ) 1 ∧ γ t = z} := by rfl

/-- Membership characterization of `Metric.geodesicJoin`. -/
@[grind =]
theorem mem_geodesicJoin_iff {S : Set X} {z : X} :
    z ∈ geodesicJoin S ↔
      ∃ (x y : X) (γ : ℝ → X) (t : ℝ),
        x ∈ S ∧ y ∈ S ∧ TauCeti.IsGeodesicSegment γ x y ∧
          t ∈ Icc (0 : ℝ) 1 ∧ γ t = z := Iff.rfl

/-- Every subset $S \subseteq X$ is contained in its geodesic join `geodesicJoin S`. -/
theorem subset_geodesicJoin (S : Set X) : S ⊆ geodesicJoin S :=
  fun x hx ↦ ⟨x, x, fun _ ↦ x, 0, hx, hx, TauCeti.isGeodesicSegment_const x,
    left_mem_Icc.mpr zero_le_one, rfl⟩

/-- Monotonicity of `Metric.geodesicJoin`. -/
theorem geodesicJoin_mono {S T : Set X} (hST : S ⊆ T) : geodesicJoin S ⊆ geodesicJoin T := by
  rintro z ⟨x, y, γ, t, hx, hy, hγ, ht, rfl⟩
  exact ⟨x, y, γ, t, hST hx, hST hy, hγ, ht, rfl⟩

/-- The $n$-fold **iterated geodesic join** $J^n(S)$ of $S \subseteq X$. -/
def geodesicJoinIter : ℕ → Set X → Set X
  | 0, S => S
  | n + 1, S => geodesicJoin (geodesicJoinIter n S)

/-- Base step of `Metric.geodesicJoinIter`. -/
@[simp, grind =]
theorem geodesicJoinIter_zero (S : Set X) : geodesicJoinIter 0 S = S := by rfl

/-- Inductive step of `Metric.geodesicJoinIter`. -/
@[simp, grind =]
theorem geodesicJoinIter_succ (n : ℕ) (S : Set X) :
    geodesicJoinIter (n + 1) S = geodesicJoin (geodesicJoinIter n S) := by rfl

/-- The sequence $n \mapsto J^n(S)$ of iterated geodesic joins is monotone in $n$. -/
theorem geodesicJoinIter_mono (S : Set X) : Monotone (fun n ↦ geodesicJoinIter n S) :=
  monotone_nat_of_le_succ fun n ↦ subset_geodesicJoin (geodesicJoinIter n S)

/-- **Constructive characterization of the geodesic convex hull**: `geodesicConvexHull S` equals
the ascending union $\bigcup_{n \in \mathbb{N}} J^n(S)$ of its iterated geodesic joins. -/
theorem geodesicConvexHull_eq_iUnion_geodesicJoinIter (S : Set X) :
    geodesicConvexHull S = ⋃ n : ℕ, geodesicJoinIter n S := by
  apply Subset.antisymm
  · refine geodesicConvexHull_min (subset_iUnion_of_subset 0 Subset.rfl) ?_
    rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
    rcases mem_iUnion.mp hx with ⟨m, hxm⟩; rcases mem_iUnion.mp hy with ⟨n, hyn⟩
    exact mem_iUnion.mpr ⟨max m n + 1, x, y, γ, t,
      geodesicJoinIter_mono S (le_max_left m n) hxm,
      geodesicJoinIter_mono S (le_max_right m n) hyn, hγ, ht, rfl⟩
  · refine iUnion_subset fun n ↦ ?_
    induction n with
    | zero => exact subset_geodesicConvexHull S
    | succ n ih =>
      rintro z ⟨x, y, γ, t, hx, hy, hγ, ht, rfl⟩
      exact isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_geodesicConvexHull S)
        hγ (ih hx) (ih hy) t ht

/-- Isometric equivalences preserve geodesic convexity of subsets. -/
theorem _root_.IsometryEquiv.isGeodesicallyConvex_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {C : Set X} (hC : IsGeodesicallyConvex C) :
    IsGeodesicallyConvex (e '' C) := by
  rw [isGeodesicallyConvex_iff]
  rintro γ x y hγ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ t ht
  have hγ' : TauCeti.IsGeodesicSegment (e.symm ∘ γ) a b := by
    simpa only [IsometryEquiv.symm_apply_apply] using hγ.comp_isometry e.symm.isometry
  refine ⟨e.symm (γ t), isGeodesicallyConvex_iff.mp hC hγ' ha hb t ht, ?_⟩
  exact e.apply_symm_apply (γ t)

/-- Isometric equivalences commute with `Metric.geodesicConvexHull`. -/
theorem _root_.IsometryEquiv.image_geodesicConvexHull {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (S : Set X) :
    e '' geodesicConvexHull S = geodesicConvexHull (e '' S) := by
  apply Subset.antisymm
  · rw [image_subset_iff]
    refine geodesicConvexHull_min
      (fun x hx ↦ subset_geodesicConvexHull _ (mem_image_of_mem e hx)) ?_
    have hpre : e ⁻¹' geodesicConvexHull (e '' S) = e.symm '' geodesicConvexHull (e '' S) := by
      ext x; simp only [mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e.apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact e.symm.isGeodesicallyConvex_image (isGeodesicallyConvex_geodesicConvexHull (e '' S))
  · exact geodesicConvexHull_min (image_mono (subset_geodesicConvexHull S))
      (e.isGeodesicallyConvex_image (isGeodesicallyConvex_geodesicConvexHull S))
end GeodesicConvexHull

section SingletonMetric
variable {X : Type*} [MetricSpace X]

/-- Every singleton subset of a metric space is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_singleton (x : X) : IsGeodesicallyConvex ({x} : Set X) := by
  rw [isGeodesicallyConvex_iff]
  rintro γ a b hγ ha hb t ht
  rw [mem_singleton_iff] at ha hb ⊢
  rw [ha, hb] at hγ
  have hdist : dist x (γ t) = 0 := by
    simpa only [dist_self, mul_zero] using hγ.dist_source_apply ht
  exact (dist_eq_zero.mp hdist).symm

/-- The geodesic convex hull of a singleton $\{x\}$ in a metric space is $\{x\}$. -/
@[simp, grind =]
theorem geodesicConvexHull_singleton (x : X) : geodesicConvexHull ({x} : Set X) = {x} :=
  (isGeodesicallyConvex_singleton x).geodesicConvexHull_eq
end SingletonMetric

/-! ### $\mathrm{CAT}(0)$ Closed-Ball Invariance and Diameter Preservation -/

section CATZeroDiameter
variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a $\mathrm{CAT}(0)$ pseudometric space, if $S \subseteq \overline{B}(x, r)$, then
`geodesicConvexHull S ⊆ closedBall x r`. -/
theorem geodesicConvexHull_subset_closedBall_of_subset {S : Set X} {x : X} {r : ℝ}
    (hS : S ⊆ closedBall x r) : geodesicConvexHull S ⊆ closedBall x r :=
  geodesicConvexHull_min hS (isGeodesicallyConvex_closedBall x r)

/-- In a $\mathrm{CAT}(0)$ pseudometric space, taking the geodesic convex hull preserves extended
diameter `Metric.ediam`. -/
@[simp, grind =]
theorem ediam_geodesicConvexHull_eq (S : Set X) : ediam (geodesicConvexHull S) = ediam S := by
  apply le_antisymm
  · rw [ediam_le_iff]; intro p hp q hq
    by_cases htop : ediam S = ⊤
    · rw [htop]; exact le_top
    · set r : ℝ := (ediam S).toReal
      have hr : ENNReal.ofReal r = ediam S := ENNReal.ofReal_toReal htop
      have hsub_s : ∀ y ∈ S, geodesicConvexHull S ⊆ closedBall y r := fun y hy ↦
        geodesicConvexHull_subset_closedBall_of_subset fun z hz ↦ by
          rw [mem_closedBall, dist_comm]
          have hed : edist y z ≤ ENNReal.ofReal r := hr ▸ edist_le_ediam_of_mem hy hz
          rw [edist_dist] at hed
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hed
      have hsub_p : S ⊆ closedBall p r := fun y hy ↦ by
        have hp_mem : p ∈ closedBall y r := hsub_s y hy hp
        rw [mem_closedBall, dist_comm] at hp_mem; rwa [mem_closedBall]
      have hq_mem : q ∈ closedBall p r := geodesicConvexHull_subset_closedBall_of_subset hsub_p hq
      rw [mem_closedBall, dist_comm] at hq_mem
      rw [edist_dist, ← hr]; exact ENNReal.ofReal_le_ofReal hq_mem
  · exact ediam_mono (subset_geodesicConvexHull S)

/-- In a $\mathrm{CAT}(0)$ pseudometric space, taking the geodesic convex hull preserves diameter
`Metric.diam`. -/
@[simp, grind =]
theorem diam_geodesicConvexHull_eq (S : Set X) : diam (geodesicConvexHull S) = diam S := by
  simp only [diam, ediam_geodesicConvexHull_eq]

/-- In a $\mathrm{CAT}(0)$ pseudometric space, the geodesic convex hull of $S$ is bounded if and
only if $S$ is bounded. -/
@[simp, grind =]
theorem isBounded_geodesicConvexHull_iff (S : Set X) :
    Bornology.IsBounded (geodesicConvexHull S) ↔ Bornology.IsBounded S := by
  simp only [isBounded_iff_ediam_ne_top, ediam_geodesicConvexHull_eq]
end CATZeroDiameter

/-! ### Borbély's $\mathrm{arsinh}(1)$-Neighborhood Containment in Hyperbolic Space -/

section HyperbolicBorbely
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hyperboloidSpace_geodesicSegment_eq_pos_comb {x y : HyperboloidSpace E}
    {γ : ℝ → HyperboloidSpace E} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ((γ t).toHyperboloid : ℝ × E) =
        a • (x.toHyperboloid : ℝ × E) + b • (y.toHyperboloid : ℝ × E) := by
  by_cases hxy : x = y
  · subst hxy
    have hd : dist x (γ t) = 0 := by simpa [dist_self] using hγ.dist_source_apply ht
    exact ⟨1, 0, zero_le_one, le_rfl, by simp [(dist_eq_zero.mp hd).symm]⟩
  set L := dist x y
  have hL : 0 < L := dist_pos.mpr hxy; have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hlxy : TauCeti.lorentzForm (x.toHyperboloid : ℝ × E) y.toHyperboloid = -Real.cosh L := by
    linarith [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist x y]
  let w := TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid
  have hw_sq : TauCeti.lorentzForm (w : ℝ × E) w = Real.sinh L ^ 2 := by
    have h1 := TauCeti.Hyperboloid.lorentzForm_tangentProjection_self x.toHyperboloid
      y.toHyperboloid
    rw [TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hlxy, neg_sq] at h1
    change TauCeti.lorentzForm
      (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid : ℝ × E)
      (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid) = _
    linarith [Real.cosh_sq_sub_sinh_sq L]
  let v : TauCeti.Hyperboloid.tangent x.toHyperboloid := (Real.sinh L)⁻¹ • w
  have hv : TauCeti.lorentzForm (v : ℝ × E) v = 1 := by
    change TauCeti.lorentzForm ((Real.sinh L)⁻¹ • (w : ℝ × E))
      ((Real.sinh L)⁻¹ • (w : ℝ × E)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
  let σ : ℝ → PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    fun s ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine x v hv (s * L)
  have hσ : TauCeti.IsGeodesicSegment σ x y := by
    refine ⟨by simp only [σ, zero_mul, HyperboloidSpace.geodesicLine_zero], ?_,
      fun s _ r _ ↦ by
        simp only [σ, HyperboloidSpace.dist_geodesicLine, ← sub_mul, abs_mul,
          abs_of_pos hL, L]⟩
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    simp only [σ, one_mul, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine]
    change Real.cosh L • (x.toHyperboloid : ℝ × E) +
        Real.sinh L • ((Real.sinh L)⁻¹ • (w : ℝ × E)) = (y.toHyperboloid : ℝ × E)
    rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul,
      show (w : ℝ × E) = _ from TauCeti.Hyperboloid.coe_tangentProjection _ _, hlxy, neg_smul]
    abel
  let _ : TauCeti.IsCATZeroSpace (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :=
    (inferInstance : IsCATNegOneSpace (HyperboloidSpace E)).toIsCATZeroSpace
  have hgt : γ t = σ t := hγ.eqOn hσ ht
  refine ⟨Real.sinh ((1 - t) * L) / Real.sinh L, Real.sinh (t * L) / Real.sinh L,
    div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hL.le)) hsh.le,
    div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hL.le)) hsh.le, ?_⟩
  rw [hgt]; simp only [σ, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine]
  change Real.cosh (t * L) • (x.toHyperboloid : ℝ × E) +
      Real.sinh (t * L) • ((Real.sinh L)⁻¹ • (w : ℝ × E)) = _
  rw [smul_smul, show (w : ℝ × E) = _ from TauCeti.Hyperboloid.coe_tangentProjection _ _, hlxy,
    neg_smul, smul_add, smul_neg, smul_smul, ← add_assoc, ← sub_eq_add_neg, add_sub_right_comm,
    ← sub_smul]
  have hcoeff : Real.cosh (t * L) - Real.sinh (t * L) * (Real.sinh L)⁻¹ * Real.cosh L =
      Real.sinh ((1 - t) * L) / Real.sinh L := by
    rw [show (1 - t) * L = L - t * L by ring, Real.sinh_sub]; field_simp [hsh.ne']
  rw [hcoeff, ← div_eq_mul_inv]

/-- **Klein-ball Euclidean convexity bridge**: if $W \subseteq E$ is Euclidean convex, then its
preimage $\{p \in \mathrm{KleinBall}(E) \mid p.\mathrm{toBall}.1 \in W\}$ is geodesically convex
in `PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
theorem isGeodesicallyConvex_preimage_toBall_of_convex {W : Set E} (hW : Convex ℝ W) :
    IsGeodesicallyConvex {p : PaperLib.Geometry.Hyperbolic.KleinBall E | p.toBall.val ∈ W} := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  set e := PaperLib.Geometry.Hyperbolic.hyperboloidToKlein (E := E)
  obtain ⟨a, b, ha, hb, hcomb⟩ :=
    hyperboloidSpace_geodesicSegment_eq_pos_comb (hγ.comp_isometry e.symm.isometry) ht
  set px := e.symm x; set py := e.symm y; set pt := e.symm (γ t)
  have ht_pos := pt.time_pos; have hx_pos := px.time_pos; have hy_pos := py.time_pos
  have hfst : (pt.toHyperboloid : ℝ × E).1 =
      a * (px.toHyperboloid : ℝ × E).1 + b * (py.toHyperboloid : ℝ × E).1 := by
    simpa only [Function.comp_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using
      congrArg Prod.fst hcomb
  have hsnd : (pt.toHyperboloid : ℝ × E).2 =
      a • (px.toHyperboloid : ℝ × E).2 + b • (py.toHyperboloid : ℝ × E).2 := by
    simpa only [Function.comp_apply, Prod.snd_add, Prod.smul_snd] using congrArg Prod.snd hcomb
  have hspatial (z : PaperLib.Geometry.Hyperbolic.KleinBall E) :
      ((e.symm z).toHyperboloid : ℝ × E).2 =
        ((e.symm z).toHyperboloid : ℝ × E).1 • z.toBall.val := by
    have h := val_hyperboloidToKlein (e.symm z); rw [e.apply_symm_apply] at h
    rw [h, smul_smul, mul_inv_cancel₀ (e.symm z).time_pos.ne', one_smul]
  have hpt_val : (γ t).toBall.val =
      ((pt.toHyperboloid : ℝ × E).1)⁻¹ • (pt.toHyperboloid : ℝ × E).2 := by
    have h := val_hyperboloidToKlein pt; rwa [e.apply_symm_apply] at h
  set α := a * (px.toHyperboloid : ℝ × E).1 / (pt.toHyperboloid : ℝ × E).1
  set β := b * (py.toHyperboloid : ℝ × E).1 / (pt.toHyperboloid : ℝ × E).1
  have hαβ : α + β = 1 := by simp only [α, β]; rw [← add_div, ← hfst, div_self ht_pos.ne']
  have hval : (γ t).toBall.val = α • x.toBall.val + β • y.toBall.val := by
    rw [hpt_val, hsnd, hspatial x, hspatial y, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul]
    congr 2 <;> simp only [α, β] <;> ring
  change (γ t).toBall.val ∈ W; rw [hval]
  exact hW hx hy (div_nonneg (mul_nonneg ha hx_pos.le) ht_pos.le)
    (div_nonneg (mul_nonneg hb hy_pos.le) ht_pos.le) hαβ

/-- **Radial segment membership in `KleinBall E`**: if $C \subseteq \mathrm{KleinBall}(E)$
is geodesically convex and contains `KleinBall.origin` and $p$, then for every $t \in [0, 1]$ the
radially scaled point $t \cdot p$ lies in $C$. -/
theorem kleinBall_radial_mem_of_isGeodesicallyConvex {C : Set (KleinBall E)}
    (hC : IsGeodesicallyConvex C) (h0 : PaperLib.Geometry.Hyperbolic.KleinBall.origin ∈ C)
    {p : PaperLib.Geometry.Hyperbolic.KleinBall E} (hp : p ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (htp : t • p.toBall.val ∈ ball (0 : E) 1) :
    PaperLib.Geometry.Hyperbolic.KleinBall.ofBall ⟨t • p.toBall.val, htp⟩ ∈ C := by
  by_cases hp0 : p.toBall.val = 0
  · have hEq : PaperLib.Geometry.Hyperbolic.KleinBall.ofBall ⟨t • p.toBall.val, htp⟩ =
        KleinBall.origin := by apply KleinBall.ext; simp [hp0]
    rwa [hEq]
  set r := ‖p.toBall.val‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hp0; have hr_lt : r < 1 := p.norm_lt_one
  set e : E := r⁻¹ • p.toBall.val
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
    exact inv_mul_cancel₀ hr_pos.ne'
  set L : ℝ := Real.artanh r; have hL_pos : 0 < L := Real.artanh_pos ⟨hr_pos, hr_lt⟩
  let γ : ℝ → PaperLib.Geometry.Hyperbolic.KleinBall E :=
    fun s ↦ PaperLib.Geometry.Hyperbolic.KleinBall.radialLine he (AffineMap.lineMap (0 : ℝ) L s)
  have hγ_seg : TauCeti.IsGeodesicSegment γ PaperLib.Geometry.Hyperbolic.KleinBall.origin p := by
    have hseg := (KleinBall.isIsometricLine_radialLine he).isGeodesicSegment_comp_lineMap
      0 L
    have htgt : PaperLib.Geometry.Hyperbolic.KleinBall.radialLine he L = p := by
      apply PaperLib.Geometry.Hyperbolic.KleinBall.ext
      rw [KleinBall.val_radialLine, Real.tanh_artanh ⟨by linarith, hr_lt⟩]
      simp [e, smul_smul, hr_pos.ne']
    rwa [PaperLib.Geometry.Hyperbolic.KleinBall.radialLine_zero he, htgt] at hseg
  set s : ℝ := Real.artanh (t * r) / L
  have htr_mem : t * r ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, hr_pos], by nlinarith [ht.2, hr_lt, hr_pos]⟩
  have hle_L : Real.artanh (t * r) ≤ L :=
    Real.artanh_le_artanh htr_mem.1 hr_lt (by nlinarith [ht.2, hr_pos])
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.artanh_nonneg (mul_nonneg ht.1 hr_pos.le)) hL_pos.le,
      (div_le_one hL_pos).mpr hle_L⟩
  have hγs_eq : γ s = PaperLib.Geometry.Hyperbolic.KleinBall.ofBall ⟨t • p.toBall.val, htp⟩ := by
    apply PaperLib.Geometry.Hyperbolic.KleinBall.ext
    have hlm : AffineMap.lineMap (0 : ℝ) L s = Real.artanh (t * r) := by
      rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero]
      simp only [s, div_mul_cancel₀ _ hL_pos.ne']
    rw [show γ s = KleinBall.radialLine he (AffineMap.lineMap (0 : ℝ) L s) from rfl,
      hlm, PaperLib.Geometry.Hyperbolic.KleinBall.val_radialLine, Real.tanh_artanh htr_mem,
      PaperLib.Geometry.Hyperbolic.KleinBall.val_toBall_ofBall]
    simp only [e, smul_smul]; congr 1; field_simp [hr_pos.ne']
  rw [← hγs_eq]
  exact isGeodesicallyConvex_iff.mp hC hγ_seg h0 hp s hs

private lemma borbely_klein_cosh_le_sqrt_two {q v : E} (hq : ‖q‖ < 1) (hv : ‖v‖ < 1)
    (hv0 : v ≠ 0) (hinner : ‖q‖ ^ 2 ≤ ⟪q, v⟫_ℝ) :
    let t : ℝ := min 1 (⟪q, v⟫_ℝ / ‖v‖ ^ 2)
    (1 - ⟪q, t • v⟫_ℝ) / Real.sqrt ((1 - ‖q‖ ^ 2) * (1 - ‖t • v‖ ^ 2)) ≤
      Real.sqrt 2 := by
  intro t
  have hq1 : 0 < 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  have hv1 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have ht0 : 0 ≤ t :=
    le_min zero_le_one (div_nonneg ((sq_nonneg ‖q‖).trans hinner) hv_sq_pos.le)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hw_norm_sq : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, mul_pow]
  have hw1 : 0 < 1 - ‖t • v‖ ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    rw [hw_norm_sq]; nlinarith [sq_nonneg ‖v‖]
  have hden_pos : 0 < Real.sqrt ((1 - ‖q‖ ^ 2) * (1 - ‖t • v‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos hq1 hw1)
  have hinner_w : ⟪q, t • v⟫_ℝ = t * ⟪q, v⟫_ℝ := real_inner_smul_right q v t
  have hnum_nn : 0 ≤ 1 - ⟪q, t • v⟫_ℝ := by
    have hcs := abs_real_inner_le_norm q (t • v)
    have hw_lt : ‖t • v‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; nlinarith [norm_nonneg v]
    nlinarith [le_abs_self ⟪q, t • v⟫_ℝ, norm_nonneg q, norm_nonneg (t • v)]
  rw [div_le_iff₀ hden_pos, ← Real.sqrt_mul zero_le_two]
  apply Real.le_sqrt_of_sq_le; rw [hinner_w, hw_norm_sq]
  rcases le_total 1 (⟪q, v⟫_ℝ / ‖v‖ ^ 2) with hcase | hcase
  · have ht_eq : t = 1 := min_eq_left hcase
    have hqv_ge_v2 : ‖v‖ ^ 2 ≤ ⟪q, v⟫_ℝ := by
      rwa [le_div_iff₀ hv_sq_pos, one_mul] at hcase
    rw [ht_eq, one_mul, one_pow, one_mul]
    set a := 1 - ‖q‖ ^ 2; set b := 1 - ‖v‖ ^ 2; set c := 1 - ⟪q, v⟫_ℝ
    have hca : c ≤ a := by simp only [a, c]; linarith
    have hcb : c ≤ b := by simp only [b, c]; linarith
    have hc0 : 0 ≤ c := by simpa [ht_eq, c] using hnum_nn
    nlinarith [mul_pos hq1 hv1]
  · have ht_eq : t = ⟪q, v⟫_ℝ / ‖v‖ ^ 2 := min_eq_right hcase
    set p := t * ⟪q, v⟫_ℝ
    have hw2_eq : t ^ 2 * ‖v‖ ^ 2 = p := by
      simp only [p, ht_eq]; field_simp [hv_sq_pos.ne']
    have hp1 : 0 < 1 - p := by rwa [hw_norm_sq, hw2_eq] at hw1
    have hp_ge : ‖q‖ ^ 4 ≤ p := by
      have hqv_nn : 0 ≤ ⟪q, v⟫_ℝ := (sq_nonneg ‖q‖).trans hinner
      have hq4 : ‖q‖ ^ 4 ≤ ⟪q, v⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ‖q‖]
      have hv_sq_lt : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
      have hdiv : ⟪q, v⟫_ℝ ^ 2 ≤ ⟪q, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
        rw [le_div_iff₀ hv_sq_pos]; nlinarith [sq_nonneg ⟪q, v⟫_ℝ]
      have hp_eq : p = ⟪q, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by simp only [p, ht_eq]; ring
      linarith
    have h1p_le : 1 - p ≤ 2 * (1 - ‖q‖ ^ 2) := by
      have h2 : 1 - ‖q‖ ^ 4 = (1 - ‖q‖ ^ 2) * (1 + ‖q‖ ^ 2) := by ring
      have h3 : 1 + ‖q‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg q]
      nlinarith
    rw [hw2_eq]; nlinarith

/-- **Borbély's Lemma in `KleinBall E`**: let $(V_i)_{i \in \iota}$ be an arbitrary
family of geodesically convex subsets of the Beltrami–Klein ball sharing the origin. Then every
point $q \in \mathrm{geodesicConvexHull}(\bigcup_i V_i)$ lies at distance at most
$\mathrm{arsinh}(1)$ from some point $w \in \bigcup_i V_i$. -/
theorem kleinBall_geodesicConvexHull_iUnion_near {ι : Sort*}
    {V : ι → Set (PaperLib.Geometry.Hyperbolic.KleinBall E)} (hV : ∀ i, IsGeodesicallyConvex (V i))
    (h0 : KleinBall.origin ∈ ⋂ i, V i) {q : KleinBall E}
    (hq : q ∈ geodesicConvexHull (⋃ i, V i)) :
    ∃ w ∈ ⋃ i, V i, dist q w ≤ Real.arsinh 1 := by
  have hne_U : (⋃ i, V i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h; rw [h, geodesicConvexHull_empty] at hq; exact hq
  obtain ⟨_, hmem⟩ := hne_U; obtain ⟨i₀, _⟩ := mem_iUnion.mp hmem
  by_cases hq0 : q.toBall.val = 0
  · refine ⟨KleinBall.origin, mem_iUnion.mpr ⟨i₀, mem_iInter.mp h0 i₀⟩, ?_⟩
    have hqe : q = KleinBall.origin := KleinBall.ext hq0
    rw [hqe, dist_self]; exact Real.arsinh_nonneg_iff.mpr zero_le_one
  let toE : PaperLib.Geometry.Hyperbolic.KleinBall E → E := fun p ↦ p.toBall.val
  have hW_hull : geodesicConvexHull (⋃ i, V i) ⊆
      {p : KleinBall E | p.toBall.val ∈ convexHull ℝ (toE '' (⋃ i, V i))} :=
    geodesicConvexHull_min
      (fun p hp ↦ subset_convexHull ℝ _ (mem_image_of_mem toE hp))
      (isGeodesicallyConvex_preimage_toBall_of_convex (convex_convexHull ℝ _))
  have hqW : q.toBall.val ∈ convexHull ℝ (toE '' (⋃ i, V i)) := hW_hull hq
  rw [_root_.convexHull_eq] at hqW
  obtain ⟨κ, s, lam, z, hlam_nn, hlam_sum, hz_mem, hcm⟩ := hqW
  have hcm_eq : ∑ j ∈ s, lam j • z j = q.toBall.val := by
    simpa only [Finset.centerMass, hlam_sum, inv_one, one_smul] using hcm
  have hsum_inner : ∑ j ∈ s, lam j * ⟪q.toBall.val, z j⟫_ℝ = ‖q.toBall.val‖ ^ 2 := by
    calc ∑ j ∈ s, lam j * ⟪q.toBall.val, z j⟫_ℝ
        = ∑ j ∈ s, ⟪q.toBall.val, lam j • z j⟫_ℝ :=
          Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_right _ _ _).symm
      _ = ⟪q.toBall.val, ∑ j ∈ s, lam j • z j⟫_ℝ := (inner_sum _ _ _).symm
      _ = ‖q.toBall.val‖ ^ 2 := by rw [hcm_eq, real_inner_self_eq_norm_sq]
  have hex : ∃ j ∈ s, ‖q.toBall.val‖ ^ 2 ≤ ⟪q.toBall.val, z j⟫_ℝ := by
    by_contra hall; push Not at hall
    have hs_pos : ∃ j ∈ s, 0 < lam j := by
      by_contra hnone; push Not at hnone
      have hzero : ∑ j ∈ s, lam j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (hlam_nn j hj)
      linarith
    obtain ⟨j₀, hj₀, hlam₀⟩ := hs_pos
    have hlt_sum : ∑ j ∈ s, lam j * ⟪q.toBall.val, z j⟫_ℝ <
        ∑ j ∈ s, lam j * ‖q.toBall.val‖ ^ 2 :=
      Finset.sum_lt_sum
        (fun j hj ↦ mul_le_mul_of_nonneg_left (hall j hj).le (hlam_nn j hj))
        ⟨j₀, hj₀, mul_lt_mul_of_pos_left (hall j₀ hj₀) hlam₀⟩
    rw [← Finset.sum_mul, hlam_sum, one_mul] at hlt_sum; linarith
  obtain ⟨j, hj, hinner⟩ := hex
  obtain ⟨p, hpU, hpz⟩ := hz_mem j hj; obtain ⟨i, hpi⟩ := mem_iUnion.mp hpU
  rw [show z j = p.toBall.val from hpz.symm] at hinner
  have hp0 : p.toBall.val ≠ 0 := by
    intro h0p; rw [h0p, inner_zero_right] at hinner
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hq0)]
  set t : ℝ := min 1 (⟪q.toBall.val, p.toBall.val⟫_ℝ / ‖p.toBall.val‖ ^ 2)
  have ht0 : 0 ≤ t := le_min zero_le_one
    (div_nonneg ((sq_nonneg ‖q.toBall.val‖).trans hinner) (sq_nonneg _))
  have htp_ball : t • p.toBall.val ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [p.norm_lt_one, norm_nonneg p.toBall.val, min_le_left (1 : ℝ)
      (⟪q.toBall.val, p.toBall.val⟫_ℝ / ‖p.toBall.val‖ ^ 2)]
  let w : KleinBall E := KleinBall.ofBall ⟨t • p.toBall.val, htp_ball⟩
  have hw_mem : w ∈ V i :=
    kleinBall_radial_mem_of_isGeodesicallyConvex (hV i) (mem_iInter.mp h0 i) hpi
      ⟨ht0, min_le_left _ _⟩ htp_ball
  refine ⟨w, mem_iUnion.mpr ⟨i, hw_mem⟩, ?_⟩
  have hcosh : Real.cosh (dist q w) ≤ Real.cosh (Real.arsinh 1) := by
    rw [KleinBall.cosh_dist, Real.cosh_arsinh, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    exact borbely_klein_cosh_le_sqrt_two q.norm_lt_one p.norm_lt_one hp0 hinner
  rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
    abs_of_nonneg (Real.arsinh_nonneg_iff.mpr zero_le_one)] at hcosh

/-- **Borbély's Lemma in `KleinBall E` (thickening form)**: the geodesic convex hull of a
union of geodesically convex sets sharing `KleinBall.origin` is contained in the closed
$\mathrm{arsinh}(1)$-thickening of that union. -/
theorem kleinBall_geodesicConvexHull_iUnion_subset_cthickening {ι : Sort*}
    {V : ι → Set (PaperLib.Geometry.Hyperbolic.KleinBall E)} (hV : ∀ i, IsGeodesicallyConvex (V i))
    (h0 : PaperLib.Geometry.Hyperbolic.KleinBall.origin ∈ ⋂ i, V i) :
    geodesicConvexHull (⋃ i, V i) ⊆ cthickening (Real.arsinh 1) (⋃ i, V i) := fun q hq ↦
  let ⟨w, hw, hd⟩ := kleinBall_geodesicConvexHull_iUnion_near hV h0 hq
  mem_cthickening_of_dist_le q w (Real.arsinh 1) (⋃ i, V i) hw hd

private noncomputable def hyperboloidBoostCLM (t₀ : ℝ) (x₀ : E) :
    (ℝ × E) →L[ℝ] ℝ × E :=
  let fstCLM : (ℝ × E) →L[ℝ] ℝ :=
    t₀ • ContinuousLinearMap.fst ℝ ℝ E -
      (innerSL ℝ x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let coeffCLM : (ℝ × E) →L[ℝ] ℝ :=
    (t₀ + 1)⁻¹ • ((innerSL ℝ x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) -
      ContinuousLinearMap.fst ℝ ℝ E
  fstCLM.prod (ContinuousLinearMap.snd ℝ ℝ E + coeffCLM.smulRight x₀)

private lemma hyperboloidBoostCLM_apply (t₀ : ℝ) (x₀ : E) (v : ℝ × E) :
    hyperboloidBoostCLM t₀ x₀ v =
      (t₀ * v.1 - ⟪x₀, v.2⟫_ℝ,
        v.2 + ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) • x₀) := by
  simp [hyperboloidBoostCLM]

private lemma hyperboloidBoostCLM_minkowskiNormSq {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) (v : ℝ × E) :
    TauCeti.minkowskiNormSq (hyperboloidBoostCLM t₀ x₀ v) = TauCeti.minkowskiNormSq v := by
  rw [hyperboloidBoostCLM_apply, TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def]
  set α := ⟪x₀, v.2⟫_ℝ; set c := (t₀ + 1)⁻¹ * α - v.1
  have ht1 : t₀ + 1 ≠ 0 := by linarith
  have hnorm : ‖v.2 + c • x₀‖ ^ 2 =
      ‖v.2‖ ^ 2 + 2 * c * α + c ^ 2 * ‖x₀‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm x₀ v.2, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [α]; ring
  rw [hnorm, show ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 by linarith]; simp only [c]; field_simp [ht1]; ring

private lemma hyperboloidBoostCLM_futureCone {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) :
    MapsTo (hyperboloidBoostCLM t₀ x₀) (TauCeti.futureCone E) (TauCeti.futureCone E) := by
  intro v hv
  have hmink : 0 < TauCeti.minkowskiNormSq (hyperboloidBoostCLM t₀ x₀ v) := by
    rw [hyperboloidBoostCLM_minkowskiNormSq ht₀ hsq v]; exact TauCeti.minkowskiNormSq_pos hv
  rw [TauCeti.mem_futureCone] at hv ⊢
  have hx0_lt : ‖x₀‖ < t₀ := (sq_lt_sq₀ (norm_nonneg x₀) ht₀.le).mp (by linarith)
  have hfst_pos : 0 < (hyperboloidBoostCLM t₀ x₀ v).1 := by
    rw [hyperboloidBoostCLM_apply]
    have hcs := abs_real_inner_le_norm x₀ v.2
    have hprod := mul_lt_mul'' hx0_lt hv (norm_nonneg x₀) (norm_nonneg v.2)
    linarith [le_abs_self ⟪x₀, v.2⟫_ℝ]
  rw [TauCeti.minkowskiNormSq_def, sub_pos] at hmink
  exact (sq_lt_sq₀ (norm_nonneg _) hfst_pos.le).mp hmink

private lemma hyperboloidBoostCLM_comp_neg {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) (v : ℝ × E) :
    hyperboloidBoostCLM t₀ (-x₀) (hyperboloidBoostCLM t₀ x₀ v) = v := by
  rw [hyperboloidBoostCLM_apply, hyperboloidBoostCLM_apply]
  have ht1 : t₀ + 1 ≠ 0 := by linarith
  have hx0_sq : ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 := by linarith
  have hinner_eval : ⟪-x₀, v.2 + ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) • x₀⟫_ℝ =
      -t₀ * ⟪x₀, v.2⟫_ℝ + (t₀ ^ 2 - 1) * v.1 := by
    rw [inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx0_sq]
    field_simp [ht1]; ring
  apply Prod.ext
  · simp only [hinner_eval]; ring
  · simp only [hinner_eval, smul_neg, ← sub_eq_add_neg]; rw [add_sub_assoc, ← sub_smul]
    have hzero : ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) -
        ((t₀ + 1)⁻¹ * (-t₀ * ⟪x₀, v.2⟫_ℝ + (t₀ ^ 2 - 1) * v.1) -
          (t₀ * v.1 - ⟪x₀, v.2⟫_ℝ)) = 0 := by field_simp [ht1]; ring
    rw [hzero, zero_smul, add_zero]

private noncomputable def hyperboloidBoostToOrigin (p₀ : HyperboloidSpace E) :
    HyperboloidSpace E ≃ᵢ HyperboloidSpace E := by
  set t₀ := (p₀.toHyperboloid : ℝ × E).1; set x₀ := (p₀.toHyperboloid : ℝ × E).2
  have ht₀ := p₀.time_pos; have hsq := p₀.time_sq
  have hsq_neg : t₀ ^ 2 = 1 + ‖-x₀‖ ^ 2 := by simpa only [norm_neg] using hsq
  refine
    { toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
        (hyperboloidBoostCLM_minkowskiNormSq ht₀ hsq) (hyperboloidBoostCLM_futureCone ht₀ hsq)
      invFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
        (hyperboloidBoostCLM_minkowskiNormSq ht₀ hsq_neg)
        (hyperboloidBoostCLM_futureCone ht₀ hsq_neg)
      left_inv := fun p ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
        rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
          PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]
        exact hyperboloidBoostCLM_comp_neg ht₀ hsq _
      right_inv := fun p ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
        rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
          PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]
        simpa only [neg_neg] using hyperboloidBoostCLM_comp_neg ht₀ hsq_neg _
      isometry_toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_lorentzIsometry
        (hyperboloidBoostCLM_minkowskiNormSq ht₀ hsq) (hyperboloidBoostCLM_futureCone ht₀ hsq) }

private lemma hyperboloidBoostToOrigin_apply_self (p₀ : HyperboloidSpace E) :
    hyperboloidBoostToOrigin p₀ p₀ = PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  change ((PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (hyperboloidBoostCLM_minkowskiNormSq p₀.time_pos p₀.time_sq)
    (hyperboloidBoostCLM_futureCone p₀.time_pos p₀.time_sq) p₀).toHyperboloid : ℝ × E) = _
  rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry, hyperboloidBoostCLM_apply,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin, real_inner_self_eq_norm_sq]
  set t₀ := (p₀.toHyperboloid : ℝ × E).1; set x₀ := (p₀.toHyperboloid : ℝ × E).2
  have ht1 : t₀ + 1 ≠ 0 := by linarith [p₀.time_pos]
  have hx0_sq : ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 := by linarith [p₀.time_sq]
  apply Prod.ext
  · dsimp only; linarith [p₀.time_sq]
  · dsimp only
    have h1 : (t₀ + 1)⁻¹ * ‖x₀‖ ^ 2 - t₀ = -1 := by rw [hx0_sq]; field_simp [ht1]; ring
    rw [h1, neg_one_smul, add_neg_cancel]

/-- **Borbély's Lemma in `HyperboloidSpace E`**: let $(V_i)_{i \in \iota}$ be an arbitrary
family of geodesically convex subsets of the Lorentzian hyperboloid model sharing a common point
$p_0 \in \bigcap_i V_i$. Then every point $q \in \mathrm{geodesicConvexHull}(\bigcup_i V_i)$ lies
at distance at most $\mathrm{arsinh}(1)$ from some point $w \in \bigcup_i V_i$. -/
theorem hyperboloidSpace_geodesicConvexHull_iUnion_near {ι : Sort*}
    {V : ι → Set (HyperboloidSpace E)} (hV : ∀ i, IsGeodesicallyConvex (V i))
    {p₀ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (hp₀ : p₀ ∈ ⋂ i, V i)
    {q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (hq : q ∈ geodesicConvexHull (⋃ i, V i)) :
    ∃ w ∈ ⋃ i, V i, dist q w ≤ Real.arsinh 1 := by
  let Φ : HyperboloidSpace E ≃ᵢ KleinBall E :=
    (hyperboloidBoostToOrigin p₀).trans PaperLib.Geometry.Hyperbolic.hyperboloidToKlein
  have hΦp₀ : Φ p₀ = PaperLib.Geometry.Hyperbolic.KleinBall.origin := by
    simp only [Φ, IsometryEquiv.trans_apply, hyperboloidBoostToOrigin_apply_self,
      hyperboloidToKlein_origin]
  let W : ι → Set (PaperLib.Geometry.Hyperbolic.KleinBall E) := fun i ↦ Φ '' V i
  have hW : ∀ i, IsGeodesicallyConvex (W i) := fun i ↦ Φ.isGeodesicallyConvex_image (hV i)
  have h0W : PaperLib.Geometry.Hyperbolic.KleinBall.origin ∈ ⋂ i, W i :=
    mem_iInter.mpr fun i ↦ ⟨p₀, mem_iInter.mp hp₀ i, hΦp₀⟩
  have hqW : Φ q ∈ geodesicConvexHull (⋃ i, W i) := by
    have himg : (⋃ i, W i) = Φ '' (⋃ i, V i) := image_iUnion.symm
    rw [himg, ← Φ.image_geodesicConvexHull]; exact mem_image_of_mem Φ hq
  obtain ⟨u, hu, hdist⟩ := kleinBall_geodesicConvexHull_iUnion_near hW h0W hqW
  obtain ⟨i, ⟨w, hwi, rfl⟩⟩ := mem_iUnion.mp hu
  refine ⟨w, mem_iUnion.mpr ⟨i, hwi⟩, ?_⟩; rwa [Φ.dist_eq] at hdist

/-- **Borbély's Lemma in `HyperboloidSpace E` (thickening form)**: the geodesic convex hull
of a union of geodesically convex sets sharing a common point $p_0 \in \bigcap_i V_i$ is contained
in the closed $\mathrm{arsinh}(1)$-thickening of that union. -/
theorem hyperboloidSpace_geodesicConvexHull_iUnion_subset_cthickening {ι : Sort*}
    {V : ι → Set (HyperboloidSpace E)} (hV : ∀ i, IsGeodesicallyConvex (V i))
    {p₀ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (hp₀ : p₀ ∈ ⋂ i, V i) :
    geodesicConvexHull (⋃ i, V i) ⊆ cthickening (Real.arsinh 1) (⋃ i, V i) := fun q hq ↦
  let ⟨w, hw, hd⟩ := hyperboloidSpace_geodesicConvexHull_iUnion_near hV hp₀ hq
  mem_cthickening_of_dist_le q w (Real.arsinh 1) (⋃ i, V i) hw hd

/-- **Constant-curvature $-k^2$ rescaling of Borbély's Lemma**: if $X$ carries a pseudometric whose
distances equal $k^{-1}$ ($k > 0$) times those of `HyperboloidSpace E` via a bijection
$f : X \simeq \mathrm{HyperboloidSpace}(E)$ (modeling constant sectional curvature $-k^2$, such as
`TauCeti.poincareToKlein` or `TauCeti.hyperboloidToPoincare` at $k = 2$), then the geodesic convex
hull of any family of geodesically convex sets sharing a basepoint $p_0 \in \bigcap_i V_i$ lies in
`cthickening (Real.arsinh 1 / k) (⋃ i, V i)`. -/
theorem geodesicConvexHull_iUnion_subset_cthickening_of_dist_eq_div {X : Type*}
    [PseudoMetricSpace X] {k : ℝ} (hk : 0 < k) (f : X ≃ HyperboloidSpace E)
    (hdist : ∀ x y : X, dist x y = dist (f x) (f y) / k) {ι : Sort*} {V : ι → Set X}
    (hV : ∀ i, IsGeodesicallyConvex (V i)) {p₀ : X} (hp₀ : p₀ ∈ ⋂ i, V i) :
    geodesicConvexHull (⋃ i, V i) ⊆ cthickening (Real.arsinh 1 / k) (⋃ i, V i) := by
  have hseg_inv {γ : ℝ → HyperboloidSpace E} {a b : HyperboloidSpace E}
      (hγ : TauCeti.IsGeodesicSegment γ a b) :
      TauCeti.IsGeodesicSegment (f.symm ∘ γ) (f.symm a) (f.symm b) :=
    ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht ↦ by
      simp only [Function.comp_apply, hdist, Equiv.apply_symm_apply, hγ.dist_eq s hs t ht,
        mul_div_assoc]⟩
  have hconv_img (C : Set X) (hC : IsGeodesicallyConvex C) : IsGeodesicallyConvex (f '' C) := by
    rw [isGeodesicallyConvex_iff]; rintro γ _ _ hγ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ t ht
    refine ⟨f.symm (γ t), ?_, f.apply_symm_apply _⟩
    have hγ' := hseg_inv hγ; simp only [Equiv.symm_apply_apply] at hγ'
    exact isGeodesicallyConvex_iff.mp hC hγ' ha hb t ht
  have hconv_pre (D : Set (HyperboloidSpace E)) (hD : IsGeodesicallyConvex D) :
      IsGeodesicallyConvex (f ⁻¹' D) := by
    rw [isGeodesicallyConvex_iff]; intro γ a b hγ ha hb t ht
    have hγ' : TauCeti.IsGeodesicSegment (f ∘ γ) (f a) (f b) :=
      ⟨by simp [hγ.source], by simp [hγ.target], fun s hs r hr ↦ by
        have h := hγ.dist_eq s hs r hr
        rw [hdist (γ s) (γ r), hdist a b, ← mul_div_assoc, div_left_inj₀ hk.ne'] at h
        exact h⟩
    exact isGeodesicallyConvex_iff.mp hD hγ' ha hb t ht
  let W : ι → Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) := fun i ↦ f '' V i
  have h0W : f p₀ ∈ ⋂ i, W i := mem_iInter.mpr fun i ↦ ⟨p₀, mem_iInter.mp hp₀ i, rfl⟩
  have hhull : geodesicConvexHull (⋃ i, V i) ⊆ f ⁻¹' geodesicConvexHull (⋃ i, W i) :=
    geodesicConvexHull_min
      (fun x hx ↦ subset_geodesicConvexHull _ <| by
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩; exact mem_iUnion.mpr ⟨i, x, hxi, rfl⟩)
      (hconv_pre _ (isGeodesicallyConvex_geodesicConvexHull _))
  intro q hq
  obtain ⟨u, hu, hdu⟩ := hyperboloidSpace_geodesicConvexHull_iUnion_near
    (fun i ↦ hconv_img (V i) (hV i)) h0W (hhull hq)
  rcases mem_iUnion.mp hu with ⟨i, w, hwi, rfl⟩
  refine mem_cthickening_of_dist_le q w (Real.arsinh 1 / k) (⋃ i, V i)
    (mem_iUnion.mpr ⟨i, hwi⟩) ?_
  rw [hdist q w]; exact div_le_div_of_nonneg_right hdu hk.le
end HyperbolicBorbely

/-! ### Iterated Join Containment in Gromov $\delta$-Hyperbolic and $\mathrm{CAT}(-1)$ Spaces -/

section GromovHyperbolicJoin
variable {δ : ℝ} {X : Type*} [PseudoMetricSpace X]

private lemma exists_on_segment_dist_le_three_mul (hδ : IsGromovHyperbolicWith δ X)
    {p x p₀ : X} {σ : ℝ → X} (hσ : TauCeti.IsGeodesicSegment σ x p₀)
    (hgp : gromovProduct p x p₀ ≤ δ) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist p (σ s) ≤ 3 * δ := by
  set r := gromovProduct x p p₀
  have hr0 : 0 ≤ r := gromovProduct_nonneg x p p₀
  have hr_le : r ≤ dist x p₀ := gromovProduct_le_dist_right x p p₀
  have hchoose : ∃ s ∈ Icc (0 : ℝ) 1,
      dist x (σ s) = r ∧ dist (σ s) p₀ = dist x p₀ - r := by
    rcases (dist_nonneg (x := x) (y := p₀)).eq_or_lt with hd0 | hdpos
    · have hr_eq0 : r = 0 := le_antisymm (hr_le.trans hd0.symm.le) hr0
      refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_, ?_⟩
      · rw [hσ.source, dist_self, hr_eq0]
      · rw [hσ.source, ← hd0, hr_eq0, sub_zero]
    · set s := r / dist x p₀
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0 hdpos.le, (div_le_one hdpos).mpr hr_le⟩
      refine ⟨s, hs, ?_, ?_⟩
      · rw [hσ.dist_source_apply hs, div_mul_cancel₀ _ hdpos.ne']
      · rw [hσ.dist_apply_target hs, sub_mul, one_mul, div_mul_cancel₀ _ hdpos.ne']
  obtain ⟨s, hs, hxq, hqp₀⟩ := hchoose; refine ⟨s, hs, ?_⟩
  have hfp := hδ.dist_add_dist_le p (σ s) x p₀
  have hr_eq : r = (dist x p + dist x p₀ - dist p p₀) / 2 := gromovProduct_eq x p p₀
  have hgp_eq : gromovProduct p x p₀ = (dist p x + dist p p₀ - dist x p₀) / 2 :=
    gromovProduct_eq p x p₀
  have h1 : dist p x + dist (σ s) p₀ ≤ dist x p₀ + δ := by
    rw [hqp₀, hr_eq, dist_comm x p]; linarith
  have h2 : dist p p₀ + dist (σ s) x ≤ dist x p₀ + δ := by
    rw [dist_comm (σ s) x, hxq, hr_eq, dist_comm x p]; linarith
  have hmax :
      max (dist p x + dist (σ s) p₀) (dist p p₀ + dist (σ s) x) ≤ dist x p₀ + δ :=
    max_le h1 h2
  linarith

/-- **Binary join neighborhood containment in Gromov $\delta$-hyperbolic geodesic spaces**: if
$V_1, V_2 \subseteq X$ are geodesically convex subsets sharing a point $p_0 \in V_1 \cap V_2$,
then every point on any constant-speed minimizing geodesic segment between $x \in V_1$ and
$y \in V_2$ lies within distance $3\delta$ of $V_1 \cup V_2$. -/
theorem IsGromovHyperbolicWith.dist_union_le_of_isGeodesicallyConvex
    [TauCeti.IsGeodesicSpace X] (hδ : IsGromovHyperbolicWith δ X)
    {V₁ V₂ : Set X} (hV₁ : IsGeodesicallyConvex V₁) (hV₂ : IsGeodesicallyConvex V₂)
    {p₀ : X} (hp₀ : p₀ ∈ V₁ ∩ V₂) {x y : X} (hx : x ∈ V₁) (hy : y ∈ V₂)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w ∈ V₁ ∪ V₂, dist (γ t) w ≤ 3 * δ := by
  have hgp_xy : gromovProduct (γ t) x y = 0 := by
    rw [gromovProduct_eq, dist_comm (γ t) x, hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  have hmin := hδ.le_gromovProduct (γ t) x p₀ y
  rw [hgp_xy, sub_le_iff_le_add, zero_add, min_le_iff] at hmin
  rcases hmin with hle₁ | hle₂
  · obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x p₀
    obtain ⟨s, hs, hdist⟩ := exists_on_segment_dist_le_three_mul hδ hσ hle₁
    exact ⟨σ s, Or.inl (isGeodesicallyConvex_iff.mp hV₁ hσ hx hp₀.1 s hs), hdist⟩
  · obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y p₀
    rw [gromovProduct_comm] at hle₂
    obtain ⟨s, hs, hdist⟩ := exists_on_segment_dist_le_three_mul hδ hσ hle₂
    exact ⟨σ s, Or.inr (isGeodesicallyConvex_iff.mp hV₂ hσ hy hp₀.2 s hs), hdist⟩

/-- Thickening form of binary join neighborhood containment in a Gromov $\delta$-hyperbolic
geodesic space: any geodesic segment between $x \in V_1$ and $y \in V_2$ (with $V_1, V_2$
geodesically convex and intersecting) stays inside `cthickening (3 * δ) (V₁ ∪ V₂)`. -/
theorem IsGromovHyperbolicWith.geodesicSegment_subset_cthickening_union
    [TauCeti.IsGeodesicSpace X] (hδ : IsGromovHyperbolicWith δ X)
    {V₁ V₂ : Set X} (hV₁ : IsGeodesicallyConvex V₁) (hV₂ : IsGeodesicallyConvex V₂)
    {p₀ : X} (hp₀ : p₀ ∈ V₁ ∩ V₂) {x y : X} (hx : x ∈ V₁) (hy : y ∈ V₂)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    γ '' Icc (0 : ℝ) 1 ⊆ cthickening (3 * δ) (V₁ ∪ V₂) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨w, hw, hdist⟩ :=
    hδ.dist_union_le_of_isGeodesicallyConvex hV₁ hV₂ hp₀ hx hy hγ ht
  exact mem_cthickening_of_dist_le (γ t) w (3 * δ) (V₁ ∪ V₂) hw hdist

private lemma triangle_slim_three_mul [TauCeti.IsGeodesicSpace X]
    (hδ : IsGromovHyperbolicWith δ X) {x y z : X} {γ : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ σ : ℝ → X, TauCeti.IsGeodesicSegment σ x z ∧ ∃ s ∈ Icc (0 : ℝ) 1, dist (γ t) (σ s) ≤ 3 * δ) ∨
      ∃ τ : ℝ → X, TauCeti.IsGeodesicSegment τ y z ∧
        ∃ s ∈ Icc (0 : ℝ) 1, dist (γ t) (τ s) ≤ 3 * δ := by
  have hgp_xy : gromovProduct (γ t) x y = 0 := by
    rw [gromovProduct_eq, dist_comm (γ t) x, hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
  have hmin := hδ.le_gromovProduct (γ t) x z y
  rw [hgp_xy, sub_le_iff_le_add, zero_add, min_le_iff] at hmin
  rcases hmin with hle₁ | hle₂
  · obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
    exact Or.inl ⟨σ, hσ, exists_on_segment_dist_le_three_mul hδ hσ hle₁⟩
  · obtain ⟨τ, hτ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
    rw [gromovProduct_comm] at hle₂
    exact Or.inr ⟨τ, hτ, exists_on_segment_dist_le_three_mul hδ hτ hle₂⟩

private lemma dist_iUnion_le_of_segment_near [TauCeti.IsGeodesicSpace X]
    (hδ : IsGromovHyperbolicWith δ X) {ι : Sort*} {V : ι → Set X}
    (hV : ∀ i, IsGeodesicallyConvex (V i)) {p₀ : X} (hp₀ : p₀ ∈ ⋂ i, V i)
    {a b a' b' : X} {i j : ι} (ha' : a' ∈ V i) (hb' : b' ∈ V j) {R : ℝ} (hR : 0 ≤ R)
    (haa' : dist a a' ≤ R) (hbb' : dist b b' ≤ R) {γ : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w ∈ ⋃ k, V k, dist (γ t) w ≤ R + 9 * δ := by
  have hδ0 : 0 ≤ δ := hδ.nonneg
  rcases triangle_slim_three_mul hδ hγ ht with ⟨σ, hσ, s, hs, hd⟩ | ⟨τ, hτ, s, hs, hd⟩
  · refine ⟨a', mem_iUnion.mpr ⟨i, ha'⟩, ?_⟩
    have hwa' : dist (σ s) a' ≤ R := by
      rw [hσ.dist_apply_target hs]; nlinarith [hs.1, hs.2, dist_nonneg (x := a) (y := a')]
    linarith [dist_triangle (γ t) (σ s) a']
  · rcases triangle_slim_three_mul hδ hτ hs with ⟨η, hη, u, hu, hd₂⟩ | ⟨ξ, hξ, u, hu, hd₂⟩
    · refine ⟨b', mem_iUnion.mpr ⟨j, hb'⟩, ?_⟩
      have hub' : dist (η u) b' ≤ R := by
        rw [hη.dist_apply_target hu]; nlinarith [hu.1, hu.2, dist_nonneg (x := b) (y := b')]
      linarith [dist_triangle (γ t) (τ s) b', dist_triangle (τ s) (η u) b']
    · obtain ⟨w, hw, hdw⟩ := hδ.dist_union_le_of_isGeodesicallyConvex (hV i) (hV j)
        ⟨mem_iInter.mp hp₀ i, mem_iInter.mp hp₀ j⟩ ha' hb' hξ hu
      refine ⟨w, ?_, ?_⟩
      · rcases hw with hwi | hwj
        · exact mem_iUnion.mpr ⟨i, hwi⟩
        · exact mem_iUnion.mpr ⟨j, hwj⟩
      · linarith [dist_triangle (γ t) (τ s) w, dist_triangle (τ s) (ξ u) w]

/-- **Inductive geodesic-join step on closed thickenings in Gromov $\delta$-hyperbolic spaces**:
if $(V_i)_{i \in \iota}$ are geodesically convex subsets sharing $p_0 \in \bigcap_i V_i$ and
$r \ge 0$, then `geodesicJoin (cthickening r (⋃ i, V i)) ⊆ cthickening (r + 9 * δ) (⋃ i, V i)`. -/
theorem IsGromovHyperbolicWith.geodesicJoin_cthickening_subset_cthickening_iUnion
    [TauCeti.IsGeodesicSpace X] (hδ : IsGromovHyperbolicWith δ X) {ι : Sort*} {V : ι → Set X}
    (hV : ∀ i, IsGeodesicallyConvex (V i)) {p₀ : X} (hp₀ : p₀ ∈ ⋂ i, V i) {r : ℝ} (hr : 0 ≤ r) :
    geodesicJoin (cthickening r (⋃ i, V i)) ⊆ cthickening (r + 9 * δ) (⋃ i, V i) := by
  rintro z ⟨a, b, γ, t, ha, hb, hγ, ht, rfl⟩
  rw [mem_cthickening_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hrε : 0 < r + (ε : ℝ) := add_pos_of_nonneg_of_pos hr (NNReal.coe_pos.mpr hε)
  have hlt (u : X) (hu : u ∈ cthickening r (⋃ i, V i)) :
      ∃ i, ∃ u' ∈ V i, dist u u' ≤ r + (ε : ℝ) := by
    rw [mem_cthickening_iff] at hu
    have hlt_e : infEDist u (⋃ i, V i) < ENNReal.ofReal (r + (ε : ℝ)) :=
      hu.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrε).mpr (by linarith [NNReal.coe_pos.mpr hε]))
    obtain ⟨u', hu'U, hdu'⟩ := infEDist_lt_iff.mp hlt_e
    obtain ⟨i, hu'i⟩ := mem_iUnion.mp hu'U
    rw [edist_dist] at hdu'
    exact ⟨i, u', hu'i, ((ENNReal.ofReal_lt_ofReal_iff hrε).mp hdu').le⟩
  obtain ⟨i, a', ha', haa'⟩ := hlt a ha
  obtain ⟨j, b', hb', hbb'⟩ := hlt b hb
  obtain ⟨w, hw, hdw⟩ := dist_iUnion_le_of_segment_near hδ hV hp₀ ha' hb' hrε.le haa' hbb' hγ ht
  calc infEDist (γ t) (⋃ k, V k) ≤ edist (γ t) w := infEDist_le_edist_of_mem hw
    _ = ENNReal.ofReal (dist (γ t) w) := edist_dist _ _
    _ ≤ ENNReal.ofReal ((r + 9 * δ) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (r + 9 * δ) + ε := by
        rw [ENNReal.ofReal_add (by linarith [hδ.nonneg]) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]

/-- **$s$-step iterated join containment in Gromov $\delta$-hyperbolic geodesic spaces**: for any
family $(V_i)_{i \in \iota}$ of geodesically convex sets sharing $p_0 \in \bigcap_i V_i$ and any
$s \in \mathbb{N}$, the $s$-fold iterated geodesic join satisfies
`geodesicJoinIter s (⋃ i, V i) ⊆ cthickening (9 * s * δ) (⋃ i, V i)`. -/
theorem IsGromovHyperbolicWith.geodesicJoinIter_iUnion_subset_cthickening
    [TauCeti.IsGeodesicSpace X] (hδ : IsGromovHyperbolicWith δ X) {ι : Sort*} {V : ι → Set X}
    (hV : ∀ i, IsGeodesicallyConvex (V i)) {p₀ : X} (hp₀ : p₀ ∈ ⋂ i, V i) (s : ℕ) :
    geodesicJoinIter s (⋃ i, V i) ⊆ cthickening (9 * (s : ℝ) * δ) (⋃ i, V i) := by
  induction s with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact self_subset_cthickening _
  | succ s ih =>
    rw [geodesicJoinIter_succ]
    refine (geodesicJoin_mono ih).trans ?_
    have hr : 0 ≤ 9 * (s : ℝ) * δ := mul_nonneg (by positivity) hδ.nonneg
    refine (hδ.geodesicJoin_cthickening_subset_cthickening_iUnion hV hp₀ hr).trans_eq ?_
    congr 1; push_cast; ring
end GromovHyperbolicJoin

section CATNegOneJoin
variable {X : Type*} [MetricSpace X] [IsCATNegOneSpace X]

/-- **Binary join neighborhood containment in variable-curvature $\mathrm{CAT}(-1)$ spaces**:
if $V_1, V_2 \subseteq X$ are geodesically convex subsets sharing $p_0 \in V_1 \cap V_2$, then
every minimizing geodesic segment between $x \in V_1$ and $y \in V_2$ stays inside
`cthickening (3 * Real.arcosh (3 / 2)) (V₁ ∪ V₂)`. -/
theorem IsCATNegOneSpace.geodesicSegment_subset_cthickening_union
    {V₁ V₂ : Set X} (hV₁ : IsGeodesicallyConvex V₁) (hV₂ : IsGeodesicallyConvex V₂)
    {p₀ : X} (hp₀ : p₀ ∈ V₁ ∩ V₂) {x y : X} (hx : x ∈ V₁) (hy : y ∈ V₂)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    γ '' Icc (0 : ℝ) 1 ⊆ cthickening (3 * Real.arcosh (3 / 2)) (V₁ ∪ V₂) :=
  IsCATNegOneSpace.isGromovHyperbolicWith.geodesicSegment_subset_cthickening_union
    hV₁ hV₂ hp₀ hx hy hγ

/-- **$s$-step iterated join containment in variable-curvature $\mathrm{CAT}(-1)$ spaces**: for any
family $(V_i)_{i \in \iota}$ of geodesically convex sets sharing $p_0 \in \bigcap_i V_i$ and any
$s \in \mathbb{N}$, `geodesicJoinIter s (⋃ i, V i)` lies inside
`cthickening (9 * s * Real.arcosh (3 / 2)) (⋃ i, V i)`. -/
theorem IsCATNegOneSpace.geodesicJoinIter_iUnion_subset_cthickening
    {ι : Sort*} {V : ι → Set X} (hV : ∀ i, IsGeodesicallyConvex (V i))
    {p₀ : X} (hp₀ : p₀ ∈ ⋂ i, V i) (s : ℕ) :
    geodesicJoinIter s (⋃ i, V i) ⊆
      cthickening (9 * (s : ℝ) * Real.arcosh (3 / 2)) (⋃ i, V i) :=
  IsCATNegOneSpace.isGromovHyperbolicWith.geodesicJoinIter_iUnion_subset_cthickening hV hp₀ s
end CATNegOneJoin

/-! ### Geodesic Ray Extension and $\mathrm{CAT}(0)$ Sphere Retraction for Tubular Shells -/

section SphereRetraction
/-- A pseudometric space $X$ satisfies `Metric.HasGeodesicRayExtension` if every pair of distinct
points $x \ne q$ lies on a unit-speed isometric ray $\gamma : [0, \infty) \to X$ starting at
$\gamma(0) = x$ and passing through $\gamma(d(x, q)) = q$. -/
def HasGeodesicRayExtension (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ⦃x q : X⦄, x ≠ q →
    ∃ γ : ℝ → X, (∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) ∧
      γ 0 = x ∧ γ (dist x q) = q

/-- Definitional unfolding of `Metric.HasGeodesicRayExtension`. -/
theorem hasGeodesicRayExtension_def (X : Type*) [PseudoMetricSpace X] :
    HasGeodesicRayExtension X =
      (∀ ⦃x q : X⦄, x ≠ q →
        ∃ γ : ℝ → X, (∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) ∧
          γ 0 = x ∧ γ (dist x q) = q) := by rfl

/-- Logical characterization of `Metric.HasGeodesicRayExtension`. -/
@[grind =]
theorem hasGeodesicRayExtension_iff {X : Type*} [PseudoMetricSpace X] :
    HasGeodesicRayExtension X ↔
      ∀ ⦃x q : X⦄, x ≠ q →
        ∃ γ : ℝ → X, (∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) ∧
          γ 0 = x ∧ γ (dist x q) = q := Iff.rfl

/-- Every real normed vector space satisfies `Metric.HasGeodesicRayExtension`. -/
theorem hasGeodesicRayExtension_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasGeodesicRayExtension E := by
  intro x q hxq
  have hd : 0 < dist x q := dist_pos.mpr hxq
  have hnorm : ‖q - x‖ = dist x q := by rw [dist_eq_norm, norm_sub_rev]
  refine ⟨fun t ↦ x + (t / dist x q) • (q - x), fun s t _ _ ↦ ?_, by simp, ?_⟩
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hnorm,
      ← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
  · dsimp only; rw [div_self hd.ne', one_smul, add_sub_cancel]

/-- For every real inner product space $E$, `HyperboloidSpace E` satisfies
`Metric.HasGeodesicRayExtension`. -/
theorem hasGeodesicRayExtension_hyperboloidSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasGeodesicRayExtension (HyperboloidSpace E) := by
  intro x q hxq
  set L := dist x q
  have hL : 0 < L := dist_pos.mpr hxq; have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hlxq : TauCeti.lorentzForm (x.toHyperboloid : ℝ × E) q.toHyperboloid = -Real.cosh L := by
    linarith [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist x q]
  let w := TauCeti.Hyperboloid.tangentProjection x.toHyperboloid q.toHyperboloid
  have hw_sq : TauCeti.lorentzForm (w : ℝ × E) w = Real.sinh L ^ 2 := by
    have h1 := TauCeti.Hyperboloid.lorentzForm_tangentProjection_self x.toHyperboloid
      q.toHyperboloid
    rw [TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hlxq, neg_sq] at h1
    change TauCeti.lorentzForm
      (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid q.toHyperboloid : ℝ × E)
      (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid q.toHyperboloid) = _
    linarith [Real.cosh_sq_sub_sinh_sq L]
  let v : TauCeti.Hyperboloid.tangent x.toHyperboloid := (Real.sinh L)⁻¹ • w
  have hv : TauCeti.lorentzForm (v : ℝ × E) v = 1 := by
    change TauCeti.lorentzForm ((Real.sinh L)⁻¹ • (w : ℝ × E))
      ((Real.sinh L)⁻¹ • (w : ℝ × E)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
  refine ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine x v hv,
    fun s t _ _ ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_geodesicLine x v hv s t,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine_zero x v hv, ?_⟩
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine]
  change Real.cosh L • (x.toHyperboloid : ℝ × E) +
      Real.sinh L • ((Real.sinh L)⁻¹ • (w : ℝ × E)) = (q.toHyperboloid : ℝ × E)
  rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul,
    show (w : ℝ × E) = _ from TauCeti.Hyperboloid.coe_tangentProjection _ _, hlxq, neg_smul]
  abel

/-- The integer metric space $\mathbb{Z}$ fails `Metric.HasGeodesicRayExtension`. -/
theorem not_hasGeodesicRayExtension_int : ¬ HasGeodesicRayExtension ℤ := fun h ↦ by
  obtain ⟨γ, hγ, _, _⟩ := h (zero_ne_one' ℤ)
  have h1 := hγ 0 (1 / 2) le_rfl (by norm_num); rw [Int.dist_eq] at h1; norm_num [abs_neg] at h1
  rcases le_or_gt |(γ 0 - γ (1 / 2) : ℤ)| 0 with hle | hgt
  · have hc : ((|(γ 0 - γ (1 / 2) : ℤ)| : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    push_cast at hc; linarith
  · have hc : (1 : ℝ) ≤ ((|(γ 0 - γ (1 / 2) : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hgt
    push_cast at hc; linarith

/-- **$\mathrm{CAT}(0)$ sphere-retraction property of `Metric.catZeroProj`**: in a complete
$\mathrm{CAT}(0)$ metric space with geodesic ray extension, if $G \subseteq \overline{B}(p, r)$ is
nonempty, closed, and geodesically convex, then for every $q \in \overline{B}(p, r) \setminus G$
there exists $z \in S(p, r)$ whose nearest-point projection onto $G$ equals that of $q$. -/
theorem exists_sphere_catZeroProj_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {G : Set X}
    (hG_ne : G.Nonempty) (hG_closed : IsClosed G) (hG_conv : IsGeodesicallyConvex G)
    {p : X} {r : ℝ} (hG_sub : G ⊆ closedBall p r) {q : X} (hq : q ∈ closedBall p r \ G) :
    ∃ z ∈ sphere p r,
      catZeroProj hG_ne hG_closed.isComplete hG_conv z =
        catZeroProj hG_ne hG_closed.isComplete hG_conv q := by
  set x := catZeroProj hG_ne hG_closed.isComplete hG_conv q
  have hxG : x ∈ G := catZeroProj_mem hG_ne hG_closed.isComplete hG_conv q
  have hxq : x ≠ q := fun h ↦ hq.2 (h ▸ hxG)
  obtain ⟨γ, hγ_dist, hγ0, hγq⟩ := hray hxq
  set t₀ := dist x q
  have ht₀ : 0 < t₀ := dist_pos.mpr hxq
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hG_sub hxG))
  set B := r + dist x p + t₀
  have ht₀B : t₀ ≤ B := by linarith [dist_nonneg (x := x) (y := p)]
  have hcont : ContinuousOn (fun t : ℝ ↦ dist (γ t) p) (Icc t₀ B) := by
    refine (continuous_id.dist continuous_const).comp_continuousOn ?_
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    refine ⟨ε, hε, fun t ht hst ↦ ?_⟩
    rwa [hγ_dist t s (ht₀.le.trans ht.1) (ht₀.le.trans hs.1), ← Real.dist_eq]
  have hlo : dist (γ t₀) p ≤ r := by rw [hγq]; exact mem_closedBall.mp hq.1
  have hhi : r ≤ dist (γ B) p := by
    have hdB : dist x (γ B) = B := by
      rw [← hγ0, hγ_dist 0 B le_rfl (ht₀.le.trans ht₀B), zero_sub, abs_neg,
        abs_of_nonneg (ht₀.le.trans ht₀B)]
    have htri := dist_triangle x p (γ B); rw [dist_comm p (γ B), hdB] at htri; linarith
  obtain ⟨T, hTB, hTr⟩ := intermediate_value_Icc ht₀B hcont ⟨hlo, hhi⟩
  have hT_pos : 0 < T := ht₀.trans_le hTB.1
  set z := γ T
  refine ⟨z, mem_sphere.mpr hTr, (eq_catZeroProj_of_dist_le hG_ne hG_closed.isComplete hG_conv
    hxG fun y hyG ↦ ?_).symm⟩
  set α := t₀ / T
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₀.le hT_pos.le, (div_le_one hT_pos).mpr hTB.1⟩
  have hα_pos : 0 < α := div_pos ht₀ hT_pos
  have hdxz : dist x z = T := by
    rw [← hγ0, hγ_dist 0 T le_rfl hT_pos.le, zero_sub, abs_neg, abs_of_pos hT_pos]
  have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (u * T)) x z :=
    ⟨by simp [hγ0], by simp [z], fun u hu v hv ↦ by
      rw [hγ_dist _ _ (mul_nonneg hu.1 hT_pos.le) (mul_nonneg hv.1 hT_pos.le), ← sub_mul,
        abs_mul, abs_of_pos hT_pos, hdxz]⟩
  have hγ_α : γ (α * T) = q := by rw [div_mul_cancel₀ _ hT_pos.ne', hγq]
  have hcat := hseg.dist_sq_le y hα
  rw [hγ_α, hdxz, dist_comm y q, dist_comm y x, dist_comm y z] at hcat
  have hproj := dist_catZeroProj_sq_add_dist_sq_le hG_ne hG_closed.isComplete hG_conv q hyG
  have hdqx : dist q x = α * T := by rw [dist_comm, div_mul_cancel₀ _ hT_pos.ne']
  rw [show catZeroProj hG_ne hG_closed.isComplete hG_conv q = x from rfl, hdqx] at hproj
  have hmul : α * (dist z x ^ 2 + dist x y ^ 2) ≤ α * dist z y ^ 2 := by
    rw [dist_comm z x, hdxz]; nlinarith [hα.2]
  have hsum := le_of_mul_le_mul_left hmul hα_pos
  nlinarith [sq_nonneg (dist x y), dist_nonneg (x := z) (y := x), dist_nonneg (x := z) (y := y)]

/-- **Projected sphere-net covering of bounded tubular shells**: under the hypotheses of
`Metric.exists_sphere_catZeroProj_eq`, for any $\delta \ge 0$ and any set $F \subseteq X$ covering
`sphere p r` within distance $\delta$, the bounded shell `(cthickening δ G ∩ closedBall p r) \ G`
is covered by the closed $(2\delta)$-balls centered at `catZeroProj ... '' F`. -/
theorem cthickening_inter_closedBall_sdiff_subset_iUnion_catZeroProj {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {G : Set X}
    (hG_ne : G.Nonempty) (hG_closed : IsClosed G) (hG_conv : IsGeodesicallyConvex G)
    {p : X} {r : ℝ} (hG_sub : G ⊆ closedBall p r) {δ : ℝ} (hδ : 0 ≤ δ) {F : Set X}
    (hF : ∀ z ∈ sphere p r, ∃ s ∈ F, dist z s ≤ δ) :
    (cthickening δ G ∩ closedBall p r) \ G ⊆
      ⋃ s ∈ F, closedBall (catZeroProj hG_ne hG_closed.isComplete hG_conv s) (2 * δ) := by
  rintro q ⟨⟨hq_th, hq_ball⟩, hq_notG⟩
  obtain ⟨z, hz_sph, hz_proj⟩ :=
    exists_sphere_catZeroProj_eq hray hG_ne hG_closed hG_conv hG_sub ⟨hq_ball, hq_notG⟩
  obtain ⟨s, hsF, hzs⟩ := hF z hz_sph
  set π := catZeroProj hG_ne hG_closed.isComplete hG_conv
  have hqx : dist q (π z) ≤ δ := by
    rw [hz_proj, dist_catZeroProj_eq_infDist, Metric.infDist]
    rw [mem_cthickening_iff] at hq_th
    exact ENNReal.toReal_le_of_le_ofReal hδ hq_th
  have hlip : dist (π z) (π s) ≤ dist z s := by
    have h := (lipschitzWith_one_catZeroProj hG_ne hG_closed.isComplete hG_conv).dist_le_mul z s
    simpa only [NNReal.coe_one, one_mul] using h
  refine mem_biUnion hsF (mem_closedBall.mpr ?_)
  linarith [dist_triangle q (π z) (π s)]
end SphereRetraction

end Metric

namespace MeasureTheory

section ShellAndSphereMeasure
/-- **Tubular shell measure bound via `Metric.catZeroProj` sphere retraction (Borbély's
Proposition 1)**: in a complete $\mathrm{CAT}(0)$ metric measure space with geodesic ray extension,
for any nonempty closed geodesically convex subset $G \subseteq \overline{B}(p, r)$, any radius
$\delta > 0$, and any uniform bound $B$ on the measure of closed $(2\delta)$-balls centered in $G$
(with $B \ne 0$ or finite sphere covering number),
$\mu((\overline{N}_\delta(G) \cap \overline{B}(p, r)) \setminus G) \le N(\delta, S(p, r)) \cdot B$.
-/
theorem measure_cthickening_inter_closedBall_sdiff_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] (μ : Measure X)
    (hray : Metric.HasGeodesicRayExtension X) {G : Set X} (hG_ne : G.Nonempty)
    (hG_closed : IsClosed G) (hG_conv : Metric.IsGeodesicallyConvex G) {p : X} {r : ℝ}
    (hG_sub : G ⊆ Metric.closedBall p r) {δ : ℝ≥0} {B : ℝ≥0∞}
    (hB : ∀ y ∈ G, μ (Metric.closedBall y (2 * (δ : ℝ))) ≤ B)
    (hB₀ : B ≠ 0 ∨ Metric.coveringNumber δ (Metric.sphere p r) ≠ ⊤) :
    μ ((Metric.cthickening (δ : ℝ) G ∩ Metric.closedBall p r) \ G) ≤
      (Metric.coveringNumber δ (Metric.sphere p r) : ℝ≥0∞) * B := by
  rcases eq_or_ne (Metric.coveringNumber δ (Metric.sphere p r)) ⊤ with htop | hfin
  · rw [htop, ENat.toENNReal_top, ENNReal.top_mul (hB₀.resolve_right (not_not.mpr htop))]
    exact le_top
  obtain ⟨F, _, hFfin, hFcov, hFcard⟩ := Metric.exists_set_encard_eq_coveringNumber hfin
  have hF_dist : ∀ z ∈ Metric.sphere p r, ∃ s ∈ F, dist z s ≤ (δ : ℝ) := fun z hz ↦ by
    obtain ⟨s, hsF, hzs⟩ := Set.mem_iUnion₂.mp (hFcov.subset_iUnion_closedBall hz)
    exact ⟨s, hsF, Metric.mem_closedBall.mp hzs⟩
  set π := Metric.catZeroProj hG_ne hG_closed.isComplete hG_conv
  have hsub := Metric.cthickening_inter_closedBall_sdiff_subset_iUnion_catZeroProj hray hG_ne
    hG_closed hG_conv hG_sub (NNReal.coe_nonneg δ) hF_dist
  calc μ ((Metric.cthickening (δ : ℝ) G ∩ Metric.closedBall p r) \ G)
      ≤ μ (⋃ s ∈ F, Metric.closedBall (π s) (2 * (δ : ℝ))) := measure_mono hsub
    _ ≤ ∑ s ∈ hFfin.toFinset, μ (Metric.closedBall (π s) (2 * (δ : ℝ))) := by
        simpa only [Finite.mem_toFinset] using
          measure_biUnion_finset_le hFfin.toFinset (fun s ↦ Metric.closedBall (π s) (2 * (δ : ℝ)))
    _ ≤ ∑ _s ∈ hFfin.toFinset, B := Finset.sum_le_sum fun s _ ↦
        hB (π s) (Metric.catZeroProj_mem hG_ne hG_closed.isComplete hG_conv s)
    _ = (hFfin.toFinset.card : ℝ≥0∞) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Metric.coveringNumber δ (Metric.sphere p r) : ℝ≥0∞) * B := by
        rw [← hFcard, hFfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]

/-- **Annular volumetric upper bound on sphere covering numbers**: in any pseudometric measure space
with `[OpensMeasurableSpace X]`, if every closed $(\delta / 2)$-ball centered on `sphere p r` has
measure at least $v_{\mathrm{lo}}$, then
`coveringNumber δ (sphere p r) * v_lo ≤ μ (closedBall p (r + δ / 2) \ ball p (r - δ / 2))`. -/
theorem coveringNumber_sphere_le_annulus_div_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (p : X) (r : ℝ) (δ : ℝ≥0)
    {v_lo : ℝ≥0∞}
    (hv : ∀ s ∈ Metric.sphere p r, v_lo ≤ μ (Metric.closedBall s ((δ : ℝ) / 2))) :
    (Metric.coveringNumber δ (Metric.sphere p r) : ℝ≥0∞) * v_lo ≤
      μ (Metric.closedBall p (r + (δ : ℝ) / 2) \ Metric.ball p (r - (δ : ℝ) / 2)) := by
  calc (Metric.coveringNumber δ (Metric.sphere p r) : ℝ≥0∞) * v_lo
      ≤ μ (Metric.cthickening ((δ : ℝ) / 2) (Metric.sphere p r)) :=
        TauCeti.coveringNumber_mul_le_measure_cthickening hv
    _ ≤ μ (Metric.closedBall p (r + (δ : ℝ) / 2) \ Metric.ball p (r - (δ : ℝ) / 2)) := by
        refine measure_mono fun y hy ↦ ?_
        rw [Metric.mem_cthickening_iff] at hy
        refine ⟨Metric.mem_closedBall.mpr ?_, fun hball ↦ ?_⟩
        · by_contra! hgt
          set η := dist y p - (r + (δ : ℝ) / 2) with hηeq; have hη : 0 < η := sub_pos.mpr hgt
          have hlt := hy.trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) :
              _ < ENNReal.ofReal ((δ : ℝ) / 2 + η))
          obtain ⟨s, hs, hys⟩ := Metric.infEDist_lt_iff.mp hlt; rw [edist_dist] at hys
          linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hys,
            Metric.mem_sphere.mp hs, dist_triangle y s p, hηeq]
        · rw [Metric.mem_ball] at hball
          set η := r - (δ : ℝ) / 2 - dist y p with hηeq; have hη : 0 < η := sub_pos.mpr hball
          have hlt := hy.trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) :
              _ < ENNReal.ofReal ((δ : ℝ) / 2 + η))
          obtain ⟨s, hs, hys⟩ := Metric.infEDist_lt_iff.mp hlt; rw [edist_dist] at hys
          have htri := dist_triangle s y p; rw [dist_comm s y] at htri
          linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hys,
            Metric.mem_sphere.mp hs, htri, hηeq]
end ShellAndSphereMeasure

end MeasureTheory

namespace Metric

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness on $\mathbb{R}$: the geodesic convex hull of $\{0, 2\}$ is $[0, 2]$. -/
theorem geodesicConvexHull_pair_zero_two_real :
    geodesicConvexHull ({0, 2} : Set ℝ) = Icc (0 : ℝ) 2 := by
  apply Subset.antisymm
  · refine geodesicConvexHull_min (by rintro x (rfl | rfl) <;> simp) ?_
    rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
    exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩
  · intro z hz
    have hseg := TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 2
    have ht : z / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hval : AffineMap.lineMap (0 : ℝ) 2 (z / 2) = z := by
      rw [AffineMap.lineMap_apply_ring']; ring
    rw [← hval]
    exact isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_geodesicConvexHull _) hseg
      (subset_geodesicConvexHull _ (Or.inl rfl))
      (subset_geodesicConvexHull _ (Or.inr rfl)) (z / 2) ht

/-- Concrete witness on $\mathbb{R}$: `ediam` of `geodesicConvexHull {0, 2}` equals
`ediam {0, 2}`. -/
theorem ediam_geodesicConvexHull_pair_zero_two :
    ediam (geodesicConvexHull ({0, 2} : Set ℝ)) = ediam ({0, 2} : Set ℝ) :=
  ediam_geodesicConvexHull_eq ({0, 2} : Set ℝ)

private def kleinOrthogAxis : Fin 2 → Set (KleinBall (EuclideanSpace ℝ (Fin 2)))
  | 0 => {u | u.toBall.val 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ u.toBall.val 1 = 0}
  | 1 => {u | u.toBall.val 0 = 0 ∧ u.toBall.val 1 ∈ Icc (0 : ℝ) (1 / 2)}

private lemma norm_toLp_fin_two_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isGeodesicallyConvex_kleinOrthogAxis (i : Fin 2) :
    IsGeodesicallyConvex (kleinOrthogAxis i) := by
  fin_cases i
  · change IsGeodesicallyConvex
      {u : PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) |
        u.toBall.val ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ x 1 = 0}}
    refine isGeodesicallyConvex_preimage_toBall_of_convex fun x hx y hy a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩, by simp [hx.2, hy.2]⟩
  · change IsGeodesicallyConvex
      {u : PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) |
        u.toBall.val ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) (1 / 2)}}
    refine isGeodesicallyConvex_preimage_toBall_of_convex fun x hx y hy a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by simp [hx.1, hy.1], ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

/-- **Strictly non-convex intersecting-union witness in `KleinBall (EuclideanSpace ℝ (Fin 2))`**:
there exist two geodesically convex orthogonal segments $S_0, S_1$ sharing `KleinBall.origin` whose
union is strictly non-convex ($\exists q \in \mathrm{geodesicConvexHull}(S_0 \cup S_1) \setminus
(S_0 \cup S_1)$) and satisfies `geodesicConvexHull (⋃ i, S i) ⊆ cthickening (arsinh 1) (⋃ i, S i)`.
-/
theorem kleinBall_nonconvex_union_containment_witness :
    ∃ S : Fin 2 → Set (PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsGeodesicallyConvex (S i)) ∧
      PaperLib.Geometry.Hyperbolic.KleinBall.origin ∈ ⋂ i, S i ∧
      (∃ q ∈ geodesicConvexHull (⋃ i, S i), q ∉ ⋃ i, S i) ∧
      geodesicConvexHull (⋃ i, S i) ⊆ cthickening (Real.arsinh 1) (⋃ i, S i) := by
  have h0 : PaperLib.Geometry.Hyperbolic.KleinBall.origin ∈ ⋂ i, kleinOrthogAxis i := by
    refine mem_iInter.mpr fun i ↦ ?_
    fin_cases i <;> simp [kleinOrthogAxis, PaperLib.Geometry.Hyperbolic.KleinBall.val_origin]
  refine ⟨kleinOrthogAxis, isGeodesicallyConvex_kleinOrthogAxis, h0, ?_,
    kleinBall_geodesicConvexHull_iUnion_subset_cthickening isGeodesicallyConvex_kleinOrthogAxis h0⟩
  have hb₀ : (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]; have h := norm_toLp_fin_two_sq (1 / 2) 0
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hb₁ : (WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]; have h := norm_toLp_fin_two_sq 0 (1 / 2)
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  let u₀ : KleinBall (EuclideanSpace ℝ (Fin 2)) := KleinBall.ofBall ⟨_, hb₀⟩
  let u₁ : KleinBall (EuclideanSpace ℝ (Fin 2)) := KleinBall.ofBall ⟨_, hb₁⟩
  have hu₀ : u₀ ∈ ⋃ i, kleinOrthogAxis i := mem_iUnion.mpr ⟨0, by simp [u₀, kleinOrthogAxis]⟩
  have hu₁ : u₁ ∈ ⋃ i, kleinOrthogAxis i := mem_iUnion.mpr ⟨1, by simp [u₁, kleinOrthogAxis]⟩
  let _ : TauCeti.IsGeodesicSpace (KleinBall (EuclideanSpace ℝ (Fin 2))) :=
    TauCeti.IsGeodesicSpace.of_isometryEquiv PaperLib.Geometry.Hyperbolic.hyperboloidToKlein
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₀ u₁
  set q := γ (1 / 2); have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_hull : q ∈ geodesicConvexHull (⋃ i, kleinOrthogAxis i) :=
    isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_geodesicConvexHull _) hγ
      (subset_geodesicConvexHull _ hu₀) (subset_geodesicConvexHull _ hu₁) (1 / 2) hmid
  refine ⟨q, hq_hull, fun hqU ↦ ?_⟩
  set e := PaperLib.Geometry.Hyperbolic.hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 2))
  have htu₀ : ((e.symm u₀).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 =
      (Real.sqrt (3 / 4))⁻¹ := by
    rw [val_hyperboloidToKlein_symm]; dsimp only [u₀, KleinBall.val_toBall_ofBall]
    rw [norm_toLp_fin_two_sq]; norm_num
  have htu₁ : ((e.symm u₁).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 =
      (Real.sqrt (3 / 4))⁻¹ := by
    rw [val_hyperboloidToKlein_symm]; dsimp only [u₁, KleinBall.val_toBall_ofBall]
    rw [norm_toLp_fin_two_sq]; norm_num
  have hseg_h := hγ.comp_isometry e.symm.isometry
  have hmid_h : (e.symm ∘ γ) (1 / 2) =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.midpoint (e.symm u₀) (e.symm u₁) := by
    let _ : TauCeti.IsCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :=
      (inferInstance : IsCATNegOneSpace _).toIsCATZeroSpace
    have hd1 := hseg_h.dist_source_apply hmid; have hd2 := hseg_h.dist_apply_target hmid
    have hm1 := HyperboloidSpace.dist_midpoint_left (e.symm u₀) (e.symm u₁)
    have hm2 := HyperboloidSpace.dist_midpoint_right (e.symm u₀) (e.symm u₁)
    have hcat := IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half
      (x := e.symm u₀) (y := e.symm u₁) (m := (e.symm ∘ γ) (1 / 2))
      (by linarith) (by linarith) (HyperboloidSpace.midpoint (e.symm u₀) (e.symm u₁))
    rw [dist_comm (HyperboloidSpace.midpoint _ _) (e.symm u₀), hm1, hm2] at hcat
    have hle1 : Real.cosh (dist (HyperboloidSpace.midpoint (e.symm u₀) (e.symm u₁))
        ((e.symm ∘ γ) (1 / 2))) ≤ 1 := by
      have : 0 < 2 * Real.cosh (dist (e.symm u₀) (e.symm u₁) / 2) := by positivity
      nlinarith
    exact (dist_eq_zero.mp <| Real.cosh_injOn dist_nonneg le_rfl <|
      le_antisymm (by rwa [Real.cosh_zero]) (by rw [Real.cosh_zero]; exact Real.one_le_cosh _)).symm
  have hq_eq : q = e (HyperboloidSpace.midpoint (e.symm u₀) (e.symm u₁)) := by
    simpa [q, Function.comp_apply] using congrArg e hmid_h
  have hval_q : q.toBall.val =
      (WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4] : EuclideanSpace ℝ (Fin 2)) := by
    rw [hq_eq, val_hyperboloidToKlein, HyperboloidSpace.val_midpoint,
      TauCeti.hyperboloidNormalize_def]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, smul_add]
    set s := (Real.sqrt (TauCeti.minkowskiNormSq
      (((e.symm u₀).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) +
        ((e.symm u₁).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)))))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr
      (TauCeti.minkowskiNormSq_pos (HyperboloidSpace.add_mem_futureCone _ _)))
    have hv₀ : ((e.symm u₀).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2 =
        (Real.sqrt (3 / 4))⁻¹ • (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
      rw [val_hyperboloidToKlein_symm]; dsimp only [u₀, KleinBall.val_toBall_ofBall]
      rw [norm_toLp_fin_two_sq]; congr 1; norm_num
    have hv₁ : ((e.symm u₁).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2 =
        (Real.sqrt (3 / 4))⁻¹ • (WithLp.toLp 2 ![(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [val_hyperboloidToKlein_symm]; dsimp only [u₁, KleinBall.val_toBall_ofBall]
      rw [norm_toLp_fin_two_sq]; congr 1; norm_num
    rw [htu₀, htu₁, hv₀, hv₁]
    have hrt : (Real.sqrt (3 / 4))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext j; fin_cases j <;>
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp [hs_pos.ne', hrt] <;> ring
  rcases mem_iUnion.mp hqU with ⟨i, hqi⟩
  fin_cases i
  · have h1 := hqi.2; rw [hval_q] at h1; simp at h1
  · have h0' := hqi.1; rw [hval_q] at h0'; simp at h0'

/-- **Strictly non-convex intersecting-union witness in
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`**: two geodesically convex sets sharing
`HyperboloidSpace.origin` whose union is strictly non-convex and whose geodesic convex hull lies in
`cthickening (arsinh 1) (⋃ i, V i)`. -/
theorem hyperboloidSpace_nonconvex_union_containment_witness :
    ∃ V : Fin 2 → Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsGeodesicallyConvex (V i)) ∧
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin ∈ ⋂ i, V i ∧
      (∃ q ∈ geodesicConvexHull (⋃ i, V i), q ∉ ⋃ i, V i) ∧
      geodesicConvexHull (⋃ i, V i) ⊆ cthickening (Real.arsinh 1) (⋃ i, V i) := by
  obtain ⟨S, hS_conv, hS_0, ⟨qK, hqK_hull, hqK_not⟩, _⟩ :=
    kleinBall_nonconvex_union_containment_witness
  set e := (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 2))).symm
  let V : Fin 2 → Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) := fun i ↦ e '' S i
  have hV_conv : ∀ i, IsGeodesicallyConvex (V i) := fun i ↦ e.isGeodesicallyConvex_image (hS_conv i)
  have hV_0 : PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin ∈ ⋂ i, V i := by
    refine mem_iInter.mpr fun i ↦ ⟨KleinBall.origin, mem_iInter.mp hS_0 i, ?_⟩
    exact (hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 2))).symm_apply_eq.mpr
      hyperboloidToKlein_origin.symm
  have himg_U : (⋃ i, V i) = e '' (⋃ i, S i) := image_iUnion.symm
  refine ⟨V, hV_conv, hV_0, ⟨e qK, ?_, ?_⟩,
    hyperboloidSpace_geodesicConvexHull_iUnion_subset_cthickening hV_conv hV_0⟩
  · rw [himg_U, ← e.image_geodesicConvexHull]; exact mem_image_of_mem e hqK_hull
  · rw [himg_U]; rintro ⟨u, hu, heq⟩; exact hqK_not (e.injective heq ▸ hu)

/-- Concrete witness on `HyperboloidSpace ℝ`: for two closed balls centered at the origin,
the geodesic convex hull of their union is contained in the closed $\mathrm{arsinh}(1)$-thickening
of their union. -/
theorem hyperboloidSpace_real_geodesicConvexHull_union_near_witness :
    let V : Fin 2 → Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ) :=
      fun i ↦ closedBall PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (i.val + 1 : ℝ)
    geodesicConvexHull (⋃ i, V i) ⊆ cthickening (Real.arsinh 1) (⋃ i, V i) := by
  intro V
  let _ : TauCeti.IsCATZeroSpace (PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ) :=
    (inferInstance : IsCATNegOneSpace (HyperboloidSpace ℝ)).toIsCATZeroSpace
  refine hyperboloidSpace_geodesicConvexHull_iUnion_subset_cthickening
    (p₀ := HyperboloidSpace.origin) (fun i ↦ isGeodesicallyConvex_closedBall _ _)
    (mem_iInter.mpr fun i ↦ by rw [mem_closedBall, dist_self]; positivity)

end Witnesses

end Metric

