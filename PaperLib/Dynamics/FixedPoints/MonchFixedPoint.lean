module

public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure
public import PaperLib.Dynamics.FixedPoints.ANRIndex

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Mönch's Fixed Point Theorem in Banach Spaces

Convex-hull invariance of the Kuratowski measure of noncompactness $\alpha(\mathrm{co}(S)) =
\alpha(S)$ in real seminormed spaces, the minimal closed convex $T$-invariant hull containing a
base point $x_0$, and Mönch's fixed point theorem (1980) for continuous self-maps of closed bounded
convex subsets of real Banach spaces, deduced via the Granas–Leray–Schauder local fixed-point index
on metrizable ANRs (`Dynamics.anrFixedPointIndex`), together with Sadovskii's condensing fixed point
theorem as a direct corollary and infinite-dimensional witnesses on $\ell^\infty(\mathbb{N}) =
(\mathbb{N} \to_b \mathbb{R})$.

## Main declarations

- `Dynamics.isBounded_convexHull`, `Dynamics.diam_convexHull`,
  `Dynamics.kuratowskiMeasure_convexHull`: boundedness, metric diameter preservation, and
  Kuratowski measure invariance `kuratowskiMeasure (convexHull ℝ s) = kuratowskiMeasure s` in real
  seminormed spaces.
- `Dynamics.minimalInvariantClosedConvex`, `Dynamics.minimalInvariantClosedConvex_def`,
  `Dynamics.minimalInvariantClosedConvex_subset`, `Dynamics.mem_minimalInvariantClosedConvex`,
  `Dynamics.isClosed_minimalInvariantClosedConvex`, `Dynamics.convex_minimalInvariantClosedConvex`,
  `Dynamics.mapsTo_minimalInvariantClosedConvex`,
  `Dynamics.minimalInvariantClosedConvex_eq_closure_convexHull_insert`:
  the minimal closed convex $T$-invariant subset of `B` containing `x₀` and its fixed-point identity
  $K_0 = \overline{\mathrm{co}}(\{x_0\} \cup T(K_0))$.
- `Dynamics.exists_fixedPoint_of_monch`, `Dynamics.exists_fixedPoint_of_monch_subset`,
  `Dynamics.exists_fixedPoint_of_monch_disj`,
  `Dynamics.exists_fixedPoint_of_isCondensingOn_closed_convex`:
  Mönch's fixed point theorem on closed bounded convex subsets of real Banach spaces and its
  inclusion, disjunctive, and Sadovskii condensing corollaries under standard Lean axioms.
- `Dynamics.exists_fixedPoint_of_monch_convex`, `Dynamics.kakutaniDoublingShift`,
  `Dynamics.not_exists_fixedPoint_of_monch_noncompact`:
  positive condensing fixed-point witness and negative fixed-point-free continuous self-map on the
  closed unit ball of `ℕ →ᵇ ℝ`.

## References

* Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, Sandeep P. Bhairat, *Existence of
  solution for Hilfer fractional differential problem with nonlocal boundary condition*,
  arXiv:1909.13679 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set Filter Topology Metric BoundedContinuousFunction
open scoped Pointwise

/-! ### 1. Convex-Hull Invariance of the Kuratowski Measure of Noncompactness -/

section ConvexHullInvariance

/-- The convex hull of a bounded subset of a real seminormed space is bounded. -/
theorem isBounded_convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (convexHull ℝ s) := by
  rcases isBounded_iff_forall_norm_le.mp hs with ⟨R, hR⟩
  have hsub : s ⊆ Metric.closedBall (0 : E) (max R 0) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x hx).trans (le_max_left R 0)
  have hconv : convexHull ℝ s ⊆ Metric.closedBall (0 : E) (max R 0) :=
    (convex_closedBall (0 : E) (max R 0)).convexHull_eq ▸ convexHull_mono hsub
  exact Metric.isBounded_closedBall.subset hconv

private lemma convex_dist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) (r : ℝ) : Convex ℝ {z : E | dist z y ≤ r} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change dist (a • z₁ + b • z₂) y ≤ r
  have hsub : a • z₁ + b • z₂ - y = a • (z₁ - y) + b • (z₂ - y) := by
    calc a • z₁ + b • z₂ - y
      _ = a • z₁ + b • z₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • z₁ + b • z₂ - (a • y + b • y) := by rw [add_smul]
      _ = a • (z₁ - y) + b • (z₂ - y) := by module
  calc dist (a • z₁ + b • z₂) y
    _ = ‖a • z₁ + b • z₂ - y‖ := dist_eq_norm _ _
    _ = ‖a • (z₁ - y) + b • (z₂ - y)‖ := by rw [hsub]
    _ ≤ ‖a • (z₁ - y)‖ + ‖b • (z₂ - y)‖ := norm_add_le _ _
    _ = a * dist z₁ y + b * dist z₂ y := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        dist_eq_norm, dist_eq_norm]
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = (a + b) * r := (add_mul a b r).symm
    _ = r := by rw [hab, one_mul]

/-- Taking the convex hull of a bounded subset in a real seminormed space preserves metric
diameter: `Metric.diam (convexHull ℝ s) = Metric.diam s`. -/
theorem diam_convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Bornology.IsBounded s) :
    Metric.diam (convexHull ℝ s) = Metric.diam s := by
  refine le_antisymm ?_ (Metric.diam_mono (subset_convexHull ℝ s) (isBounded_convexHull hs))
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ ?_
  have h1 : ∀ z ∈ s, convexHull ℝ s ⊆ {w : E | dist w z ≤ Metric.diam s} := fun z hz ↦
    convexHull_min (fun w hw ↦ Metric.dist_le_diam_of_mem hs hw hz)
      (convex_dist_le z (Metric.diam s))
  have h2 : s ⊆ {w : E | dist w x ≤ Metric.diam s} := fun z hz ↦ by
    change dist z x ≤ Metric.diam s
    rw [dist_comm]
    exact h1 z hz hx
  have h3 : convexHull ℝ s ⊆ {w : E | dist w x ≤ Metric.diam s} :=
    convexHull_min h2 (convex_dist_le x (Metric.diam s))
  rw [dist_comm]
  exact h3 hy

/-- **Convex-hull invariance of the Kuratowski measure of noncompactness**: for every bounded
subset `s` of a real seminormed space,
`kuratowskiMeasure (convexHull ℝ s) = kuratowskiMeasure s`. -/
theorem kuratowskiMeasure_convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure (convexHull ℝ s) = kuratowskiMeasure s :=
  le_antisymm (Metric.kuratowskiMeasure_convexHull s).le
    (kuratowskiMeasure_mono (subset_convexHull ℝ s) (isBounded_convexHull hs))

end ConvexHullInvariance

/-! ### 2. Minimal Closed Convex Invariant Hull -/

section MinimalInvariantHull

/-- The minimal closed convex $T$-invariant subset of `B` containing `x₀`, defined as the
intersection of all closed convex subsets `K ⊆ B` such that `x₀ ∈ K` and `MapsTo T K K`. -/
@[expose] def minimalInvariantClosedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) : Set E :=
  ⋂₀ {K : Set E | K ⊆ B ∧ IsClosed K ∧ Convex ℝ K ∧ x₀ ∈ K ∧ MapsTo T K K}

/-- Definitional equality for `Dynamics.minimalInvariantClosedConvex`. -/
theorem minimalInvariantClosedConvex_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) :
    minimalInvariantClosedConvex B x₀ T =
      ⋂₀ {K : Set E | K ⊆ B ∧ IsClosed K ∧ Convex ℝ K ∧ x₀ ∈ K ∧ MapsTo T K K} := rfl

/-- When `B` is closed, convex, contains `x₀`, and is $T$-invariant,
`minimalInvariantClosedConvex B x₀ T` is contained in `B`. -/
theorem minimalInvariantClosedConvex_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {B : Set E} (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    {x₀ : E} (hx₀ : x₀ ∈ B) {T : E → E} (hT_maps : MapsTo T B B) :
    minimalInvariantClosedConvex B x₀ T ⊆ B :=
  sInter_subset_of_mem ⟨Subset.rfl, hB_closed, hB_conv, hx₀, hT_maps⟩

/-- The base point `x₀` belongs to `minimalInvariantClosedConvex B x₀ T`. -/
theorem mem_minimalInvariantClosedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) :
    x₀ ∈ minimalInvariantClosedConvex B x₀ T :=
  mem_sInter.mpr fun _ hK ↦ hK.2.2.2.1

/-- `minimalInvariantClosedConvex B x₀ T` is closed. -/
theorem isClosed_minimalInvariantClosedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) :
    IsClosed (minimalInvariantClosedConvex B x₀ T) :=
  isClosed_sInter fun _ hK ↦ hK.2.1

/-- `minimalInvariantClosedConvex B x₀ T` is convex. -/
theorem convex_minimalInvariantClosedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) :
    Convex ℝ (minimalInvariantClosedConvex B x₀ T) :=
  convex_sInter fun _ hK ↦ hK.2.2.1

/-- `minimalInvariantClosedConvex B x₀ T` is $T$-invariant. -/
theorem mapsTo_minimalInvariantClosedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) (x₀ : E) (T : E → E) :
    MapsTo T (minimalInvariantClosedConvex B x₀ T) (minimalInvariantClosedConvex B x₀ T) :=
  fun _ hx ↦ mem_sInter.mpr fun K hK ↦ hK.2.2.2.2 (mem_sInter.mp hx K hK)

/-- Fixed-set identity for the minimal closed convex $T$-invariant hull: when `B` is closed,
convex, contains `x₀`, and is $T$-invariant in a real topological vector space,
`minimalInvariantClosedConvex B x₀ T = closure (convexHull ℝ (insert x₀ (T '' ...)))`. -/
theorem minimalInvariantClosedConvex_eq_closure_convexHull_insert {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {B : Set E} (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    {x₀ : E} (hx₀ : x₀ ∈ B) {T : E → E} (hT_maps : MapsTo T B B) :
    minimalInvariantClosedConvex B x₀ T =
      closure (convexHull ℝ (insert x₀ (T '' minimalInvariantClosedConvex B x₀ T))) := by
  set K₀ := minimalInvariantClosedConvex B x₀ T
  set K₁ := closure (convexHull ℝ (insert x₀ (T '' K₀)))
  have hK₀_sub : K₀ ⊆ B := minimalInvariantClosedConvex_subset hB_closed hB_conv hx₀ hT_maps
  have hK₀_closed : IsClosed K₀ := isClosed_minimalInvariantClosedConvex B x₀ T
  have hK₀_conv : Convex ℝ K₀ := convex_minimalInvariantClosedConvex B x₀ T
  have hK₀_maps : MapsTo T K₀ K₀ := mapsTo_minimalInvariantClosedConvex B x₀ T
  have hK₁_sub_K₀ : K₁ ⊆ K₀ := by
    refine closure_minimal (convexHull_min ?_ hK₀_conv) hK₀_closed
    exact insert_subset (mem_minimalInvariantClosedConvex B x₀ T) (image_subset_iff.mpr hK₀_maps)
  have hK₁_mem : K₁ ∈ {K : Set E | K ⊆ B ∧ IsClosed K ∧ Convex ℝ K ∧ x₀ ∈ K ∧ MapsTo T K K} := by
    refine ⟨hK₁_sub_K₀.trans hK₀_sub, isClosed_closure, (convex_convexHull ℝ _).closure,
      subset_closure (subset_convexHull ℝ _ (mem_insert x₀ _)), fun x hx ↦ ?_⟩
    exact subset_closure (subset_convexHull ℝ _
      (mem_insert_of_mem x₀ (mem_image_of_mem T (hK₁_sub_K₀ hx))))
  exact le_antisymm (sInter_subset_of_mem hK₁_mem) hK₁_sub_K₀

end MinimalInvariantHull

/-! ### 3. Mönch's Fixed Point Theorem and Condensing Corollary -/

section MonchTheorem

/-- **Mönch's Fixed Point Theorem** (1980): let `B` be a closed, bounded, convex subset of a real
Banach space `E`, let `x₀ ∈ B`, and let `T : E → E` be continuous on `B` with `MapsTo T B B`. If
every subset `V ⊆ B` satisfying `V = closure (convexHull ℝ (insert x₀ (T '' V)))` has
`kuratowskiMeasure V = 0`, then `T` has a fixed point in `B`. -/
theorem exists_fixedPoint_of_monch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : Set E} (hB_closed : IsClosed B) (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) {x₀ : E} (hx₀ : x₀ ∈ B) {T : E → E}
    (hT_cont : ContinuousOn T B) (hT_maps : MapsTo T B B)
    (hmonch : ∀ V ⊆ B, V = closure (convexHull ℝ (insert x₀ (T '' V))) →
      kuratowskiMeasure V = 0) :
    ∃ x ∈ B, T x = x := by
  set K₀ := minimalInvariantClosedConvex B x₀ T
  have hK₀_sub : K₀ ⊆ B := minimalInvariantClosedConvex_subset hB_closed hB_conv hx₀ hT_maps
  have hK₀_closed : IsClosed K₀ := isClosed_minimalInvariantClosedConvex B x₀ T
  have hK₀_conv : Convex ℝ K₀ := convex_minimalInvariantClosedConvex B x₀ T
  have hK₀_ne : K₀.Nonempty := ⟨x₀, mem_minimalInvariantClosedConvex B x₀ T⟩
  have hK₀_maps : MapsTo T K₀ K₀ := mapsTo_minimalInvariantClosedConvex B x₀ T
  have hK₀_eq : K₀ = closure (convexHull ℝ (insert x₀ (T '' K₀))) :=
    minimalInvariantClosedConvex_eq_closure_convexHull_insert hB_closed hB_conv hx₀ hT_maps
  have hα0 : kuratowskiMeasure K₀ = 0 := hmonch K₀ hK₀_sub hK₀_eq
  have hK₀_bdd : Bornology.IsBounded K₀ := hB_bdd.subset hK₀_sub
  have hK₀_comp : IsCompact K₀ := by
    rw [← hK₀_closed.closure_eq]
    exact (kuratowskiMeasure_eq_zero_iff_isCompact_closure hK₀_bdd).mp hα0
  let TK : ↥K₀ → ↥K₀ := fun x ↦ ⟨T x.val, hK₀_maps x.property⟩
  have hTK_cont : Continuous TK :=
    ((hT_cont.mono hK₀_sub).comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  have hind : anrFixedPointIndex TK Set.univ = 1 :=
    (anrFixedPointIndex_univ_eq_one_of_convex (E := E) hK₀_ne hK₀_comp hK₀_conv hTK_cont).2
  obtain ⟨y, _, hy⟩ := exists_fixedPoint_of_anrFixedPointIndex_ne_zero (hind ▸ one_ne_zero)
  exact ⟨y.val, hK₀_sub y.property, congrArg Subtype.val hy⟩

/-- Subset formulation of Mönch's fixed point theorem: it suffices that every `V ⊆ B` with
`V ⊆ closure (convexHull ℝ (insert x₀ (T '' V)))` satisfies `kuratowskiMeasure V = 0`. -/
theorem exists_fixedPoint_of_monch_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : Set E} (hB_closed : IsClosed B) (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) {x₀ : E} (hx₀ : x₀ ∈ B) {T : E → E}
    (hT_cont : ContinuousOn T B) (hT_maps : MapsTo T B B)
    (hmonch : ∀ V ⊆ B, V ⊆ closure (convexHull ℝ (insert x₀ (T '' V))) →
      kuratowskiMeasure V = 0) :
    ∃ x ∈ B, T x = x :=
  exists_fixedPoint_of_monch hB_closed hB_bdd hB_conv hx₀ hT_cont hT_maps
    fun V hVB hVeq ↦ hmonch V hVB hVeq.subset

/-- Classical disjunctive formulation of Mönch's fixed point theorem: if every `V ⊆ B` satisfying
`V = closure (convexHull ℝ (insert x₀ (T '' V)))` or `V = insert x₀ (T '' V)` has
`kuratowskiMeasure V = 0`, then `T` has a fixed point in `B`. -/
theorem exists_fixedPoint_of_monch_disj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : Set E} (hB_closed : IsClosed B) (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) {x₀ : E} (hx₀ : x₀ ∈ B) {T : E → E}
    (hT_cont : ContinuousOn T B) (hT_maps : MapsTo T B B)
    (hmonch : ∀ V ⊆ B,
      V = closure (convexHull ℝ (insert x₀ (T '' V))) ∨ V = insert x₀ (T '' V) →
      kuratowskiMeasure V = 0) :
    ∃ x ∈ B, T x = x :=
  exists_fixedPoint_of_monch hB_closed hB_bdd hB_conv hx₀ hT_cont hT_maps
    fun V hVB hVeq ↦ hmonch V hVB (Or.inl hVeq)

/-- **Sadovskii's Fixed Point Theorem** deduced from Mönch's theorem: every continuous condensing
self-map `T` of a nonempty closed bounded convex subset `B` of a real Banach space has a fixed
point in `B`. -/
theorem exists_fixedPoint_of_isCondensingOn_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {B : Set E} (hB_ne : B.Nonempty)
    (hB_closed : IsClosed B) (hB_bdd : Bornology.IsBounded B) (hB_conv : Convex ℝ B)
    {T : E → E} (hT_cont : ContinuousOn T B) (hT_maps : MapsTo T B B)
    (hT_cond : IsCondensingOn T B) :
    ∃ x ∈ B, T x = x := by
  obtain ⟨x₀, hx₀⟩ := hB_ne
  refine exists_fixedPoint_of_monch hB_closed hB_bdd hB_conv hx₀ hT_cont hT_maps fun V hVB hV ↦ ?_
  have hV_bdd : Bornology.IsBounded V := hB_bdd.subset hVB
  have hTV_bdd : Bornology.IsBounded (T '' V) := (hT_cond V hVB hV_bdd).1
  have hins_bdd : Bornology.IsBounded (insert x₀ (T '' V)) := hTV_bdd.insert x₀
  have hle : kuratowskiMeasure V ≤ kuratowskiMeasure (T '' V) := by
    exact (calc kuratowskiMeasure V
      _ = kuratowskiMeasure (closure (convexHull ℝ (insert x₀ (T '' V)))) := by rw [← hV]
      _ = kuratowskiMeasure (convexHull ℝ (insert x₀ (T '' V))) :=
        kuratowskiMeasure_closure (isBounded_convexHull hins_bdd)
      _ = kuratowskiMeasure (insert x₀ (T '' V)) := kuratowskiMeasure_convexHull hins_bdd
      _ = kuratowskiMeasure ({x₀} ∪ T '' V) := by rw [Set.insert_eq]
      _ = max (kuratowskiMeasure ({x₀} : Set E)) (kuratowskiMeasure (T '' V)) :=
        kuratowskiMeasure_union Bornology.isBounded_singleton hTV_bdd
      _ = kuratowskiMeasure (T '' V) := by
        rw [kuratowskiMeasure_singleton, max_eq_right (kuratowskiMeasure_nonneg hTV_bdd)]).le
  exact hT_cond.kuratowskiMeasure_eq_zero_of_le hVB hV_bdd hle

end MonchTheorem

/-! ### 4. Infinite-Dimensional Witnesses on `ℕ →ᵇ ℝ` -/

section Witnesses

/-- Positive infinite-dimensional witness for Mönch's fixed point theorem on the closed unit ball
of `ℕ →ᵇ ℝ`: the $(1/2)$-contraction `x ↦ (1 / 2) • x` has a fixed point in
`Metric.closedBall (0 : ℕ →ᵇ ℝ) 1`. -/
theorem exists_fixedPoint_of_monch_convex :
    ∃ x ∈ Metric.closedBall (0 : ℕ →ᵇ ℝ) 1, (1 / 2 : ℝ) • x = x := by
  refine exists_fixedPoint_of_monch Metric.isClosed_closedBall Metric.isBounded_closedBall
    (convex_closedBall (0 : ℕ →ᵇ ℝ) 1) (Metric.mem_closedBall_self zero_le_one)
    (continuous_const_smul (1 / 2 : ℝ)).continuousOn (fun x hx ↦ ?_) (fun V hVB hV ↦ ?_)
  · rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · have hV_bdd : Bornology.IsBounded V := Metric.isBounded_closedBall.subset hVB
    have hTV : ((fun x : ℕ →ᵇ ℝ ↦ (1 / 2 : ℝ) • x) '' V) = (1 / 2 : ℝ) • V := Set.image_smul
    have hTV_bdd : Bornology.IsBounded ((1 / 2 : ℝ) • V) := isBounded_smul_set (1 / 2 : ℝ) hV_bdd
    have hins_bdd : Bornology.IsBounded (insert (0 : ℕ →ᵇ ℝ) ((1 / 2 : ℝ) • V)) :=
      hTV_bdd.insert 0
    have hle : kuratowskiMeasure V ≤ (1 / 2 : ℝ) * kuratowskiMeasure V := by
      exact (calc kuratowskiMeasure V
        _ = kuratowskiMeasure
              (closure (convexHull ℝ (insert (0 : ℕ →ᵇ ℝ) ((1 / 2 : ℝ) • V)))) := by
          rw [← hTV, ← hV]
        _ = kuratowskiMeasure (convexHull ℝ (insert (0 : ℕ →ᵇ ℝ) ((1 / 2 : ℝ) • V))) :=
          kuratowskiMeasure_closure (isBounded_convexHull hins_bdd)
        _ = kuratowskiMeasure (insert (0 : ℕ →ᵇ ℝ) ((1 / 2 : ℝ) • V)) :=
          kuratowskiMeasure_convexHull hins_bdd
        _ = kuratowskiMeasure ({(0 : ℕ →ᵇ ℝ)} ∪ (1 / 2 : ℝ) • V) := by rw [Set.insert_eq]
        _ = max (kuratowskiMeasure ({(0 : ℕ →ᵇ ℝ)} : Set (ℕ →ᵇ ℝ)))
              (kuratowskiMeasure ((1 / 2 : ℝ) • V)) :=
          kuratowskiMeasure_union Bornology.isBounded_singleton hTV_bdd
        _ = (1 / 2 : ℝ) * kuratowskiMeasure V := by
          rw [kuratowskiMeasure_singleton, kuratowskiMeasure_smul (1 / 2 : ℝ) hV_bdd,
            abs_of_nonneg (by norm_num), max_eq_right (mul_nonneg (by norm_num)
              (kuratowskiMeasure_nonneg hV_bdd))]).le
    exact le_antisymm (by linarith) (kuratowskiMeasure_nonneg hV_bdd)

/-- A continuous self-map of the closed unit ball of `ℕ →ᵇ ℝ` (`(T x) 0 = 1 - ‖x‖` and
`(T x) (n + 1) = max 0 (min 1 (2 * x n))`) with no fixed points, showing that Mönch's
compactness condition cannot be dropped in infinite dimensions. -/
@[expose] noncomputable def kakutaniDoublingShift (x : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ if n = 0 then 1 - ‖x‖ else max 0 (min 1 (2 * x (n - 1))))
    (2 + ‖x‖)
    (fun n ↦ by
      split_ifs with hn
      · rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [norm_nonneg x], by linarith [norm_nonneg x]⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        have h1 : max (0 : ℝ) (min 1 (2 * x (n - 1))) ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        linarith [norm_nonneg x])

/-- Definitional equality for `Dynamics.kakutaniDoublingShift`. -/
theorem kakutaniDoublingShift_def (x : ℕ →ᵇ ℝ) :
    kakutaniDoublingShift x = ofNormedAddCommGroupDiscrete
      (fun n : ℕ ↦ if n = 0 then 1 - ‖x‖ else max 0 (min 1 (2 * x (n - 1))))
      (2 + ‖x‖)
      (fun n ↦ by
        split_ifs with hn
        · rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [norm_nonneg x], by linarith [norm_nonneg x]⟩
        · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          have h1 : max (0 : ℝ) (min 1 (2 * x (n - 1))) ≤ 1 :=
            max_le zero_le_one (min_le_left _ _)
          linarith [norm_nonneg x]) := rfl

/-- Pointwise coordinate evaluation of `Dynamics.kakutaniDoublingShift`. -/
@[simp, grind =]
theorem kakutaniDoublingShift_apply (x : ℕ →ᵇ ℝ) (n : ℕ) :
    kakutaniDoublingShift x n =
      if n = 0 then 1 - ‖x‖ else max 0 (min 1 (2 * x (n - 1))) := rfl

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, max 0 a ≤ max 0 b + |a - b| := fun a b ↦
    max_le (add_nonneg (le_max_left 0 b) (abs_nonneg _))
      (by linarith [le_max_right (0 : ℝ) b, le_abs_self (a - b)])
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := hle v u
    rw [abs_sub_comm] at h
    linarith
  · linarith [hle u v]

private lemma abs_min_one_sub_le (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, min 1 a ≤ min 1 b + |a - b| := fun a b ↦ by
    rcases le_total 1 b with hb | hb
    · rw [min_eq_left hb]
      linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)]
    · rw [min_eq_right hb]
      linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := hle v u
    rw [abs_sub_comm] at h
    linarith
  · linarith [hle u v]

/-- `Dynamics.kakutaniDoublingShift` is globally `2`-Lipschitz (hence continuous) on `ℕ →ᵇ ℝ`. -/
theorem lipschitzWith_kakutaniDoublingShift : LipschitzWith 2 kakutaniDoublingShift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  refine (norm_le (mul_nonneg zero_le_two (norm_nonneg _))).mpr fun n ↦ ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, kakutaniDoublingShift_apply, Real.norm_eq_abs]
  split_ifs with hn
  · calc |(1 - ‖x‖) - (1 - ‖y‖)| = |‖x‖ - ‖y‖| := by
          rw [show (1 - ‖x‖) - (1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      _ ≤ 2 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  · have hcoord : |x (n - 1) - y (n - 1)| ≤ ‖x - y‖ := norm_coe_le_norm (x - y) (n - 1)
    calc |max (0 : ℝ) (min 1 (2 * x (n - 1))) - max 0 (min 1 (2 * y (n - 1)))|
      _ ≤ |min (1 : ℝ) (2 * x (n - 1)) - min 1 (2 * y (n - 1))| := abs_max_zero_sub_le _ _
      _ ≤ |2 * x (n - 1) - 2 * y (n - 1)| := abs_min_one_sub_le _ _
      _ = 2 * |x (n - 1) - y (n - 1)| := by
        rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord zero_le_two

/-- `Dynamics.kakutaniDoublingShift` maps the closed unit ball of `ℕ →ᵇ ℝ` into itself. -/
theorem mapsTo_kakutaniDoublingShift_closedBall :
    MapsTo kakutaniDoublingShift (Metric.closedBall (0 : ℕ →ᵇ ℝ) 1)
      (Metric.closedBall (0 : ℕ →ᵇ ℝ) 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  refine (norm_le zero_le_one).mpr fun n ↦ ?_
  simp only [kakutaniDoublingShift_apply, Real.norm_eq_abs]
  split_ifs with hn
  · exact abs_le.mpr ⟨by linarith, by linarith [norm_nonneg x]⟩
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

/-- Negative non-tautology witness on `ℕ →ᵇ ℝ`: the closed unit ball is nonempty, closed,
bounded, and convex, and `kakutaniDoublingShift` is a continuous self-map of it with no fixed
points. -/
theorem not_exists_fixedPoint_of_monch_noncompact :
    ∃ (B : Set (ℕ →ᵇ ℝ)) (T : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)),
      B.Nonempty ∧ IsClosed B ∧ Bornology.IsBounded B ∧ Convex ℝ B ∧
        ContinuousOn T B ∧ MapsTo T B B ∧ ¬ ∃ x ∈ B, T x = x := by
  refine ⟨Metric.closedBall (0 : ℕ →ᵇ ℝ) 1, kakutaniDoublingShift,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, convex_closedBall (0 : ℕ →ᵇ ℝ) 1,
    lipschitzWith_kakutaniDoublingShift.continuous.continuousOn,
    mapsTo_kakutaniDoublingShift_closedBall, ?_⟩
  rintro ⟨x, _, hfix⟩
  have h0 : x 0 = 1 - ‖x‖ := by
    have h := DFunLike.congr_fun hfix 0
    simpa [kakutaniDoublingShift_apply] using h.symm
  have hsucc : ∀ n : ℕ, x (n + 1) = max 0 (min 1 (2 * x n)) := fun n ↦ by
    have h := DFunLike.congr_fun hfix (n + 1)
    simpa [kakutaniDoublingShift_apply] using h.symm
  by_cases hx0 : x 0 ≤ 0
  · have hzero : ∀ n : ℕ, x (n + 1) = 0 := by
      intro n
      induction n with
      | zero =>
        rw [hsucc 0]
        have hle : min (1 : ℝ) (2 * x 0) ≤ 0 := (min_le_right _ _).trans (by linarith)
        exact max_eq_left hle
      | succ n ih =>
        rw [hsucc (n + 1), ih]
        norm_num
    have hnorm_le : ‖x‖ ≤ -x 0 := by
      refine (norm_le (by linarith)).mpr fun n ↦ ?_
      cases n with
      | zero =>
        rw [Real.norm_eq_abs, abs_of_nonpos hx0]
      | succ n =>
        rw [hzero n, norm_zero]
        linarith
    linarith
  · push Not at hx0
    have hpow : ∀ n : ℕ, x n = min 1 ((2 : ℝ) ^ n * x 0) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, one_mul, min_eq_right]
        linarith [norm_nonneg x]
      | succ n ih =>
        rw [hsucc n, ih]
        have hnonneg : 0 ≤ (2 : ℝ) ^ n * x 0 := mul_nonneg (by positivity) hx0.le
        have hmin_nonneg : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ (n + 1) * x 0) :=
          le_min zero_le_one (by positivity)
        have hmul : 2 * min (1 : ℝ) ((2 : ℝ) ^ n * x 0) =
            min 2 ((2 : ℝ) ^ (n + 1) * x 0) := by
          rw [pow_succ']
          rcases le_total (1 : ℝ) ((2 : ℝ) ^ n * x 0) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]
            norm_num
          · rw [min_eq_right h, min_eq_right (by linarith)]
            ring
        have hmin2 : min (1 : ℝ) (min 2 ((2 : ℝ) ^ (n + 1) * x 0)) =
            min 1 ((2 : ℝ) ^ (n + 1) * x 0) := by
          rcases le_total (2 : ℝ) ((2 : ℝ) ^ (n + 1) * x 0) with h | h
          · rw [min_eq_left h, min_eq_left (by norm_num : (1 : ℝ) ≤ 2), min_eq_left (by linarith)]
          · rw [min_eq_right h]
        rw [hmul, hmin2, max_eq_right hmin_nonneg]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x 0) one_lt_two
    have h1_le : 1 ≤ (2 : ℝ) ^ n * x 0 := ((div_lt_iff₀ hx0).mp hn).le
    have hxn1 : x n = 1 := by rw [hpow n, min_eq_left h1_le]
    have h1_norm : 1 ≤ ‖x‖ := by
      calc (1 : ℝ) = ‖x n‖ := by rw [hxn1, Real.norm_eq_abs, abs_one]
        _ ≤ ‖x‖ := norm_coe_le_norm x n
    linarith

end Witnesses

end Dynamics
