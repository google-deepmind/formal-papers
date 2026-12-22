module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphSimonsIdentity
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Graphical Translating Solitons, Induced Completeness, and Graphical Mean Curvature Flow

Foundational definitions and analytical bridges under standard Lean axioms for graphical
translating solitons of mean curvature flow in `ℝ^{n+1}` (`namespace TranslatingSoliton`),
extending `PaperLib.Geometry.MeanCurvatureBernstein`:

1. Horizontal/vertical ambient velocity decomposition (`horizontalProj`, `IsNonVerticalDirection`),
   graphical translating soliton predicates (`IsGraphicalTranslatorOn`,
   `IsEntireGraphicalTranslator`), equivalence with the divergence-form quasilinear elliptic PDE,
   strict upward mean-convexity for vertical translators, affine hyperplane characterization, and
   nonnegative mean curvature of smooth convex entire graphs.
2. Canonical `TauCeti` induced Riemannian metric `graphInducedMetric` on open domains
   `Ω : Opens (EuclideanSpace ℝ (Fin n))`, intrinsic Riemannian completeness
   `IsIntrinsicCompleteGraphOn`, extrinsic completeness / properness (`IsComplete` / `IsClosed` /
   `IsProperMap` of `graphImmersion u`), automatic extrinsic and intrinsic completeness of entire
   smooth graphs, and restriction of intrinsic completeness to connected components.
3. Graphical mean curvature flow `IsGraphicalMCFOn` and the time-translating height family
   `translatorMCFFlow` associated to an entire graphical translating soliton.

## Main declarations
- `TranslatingSoliton.horizontalProj`, `TranslatingSoliton.IsNonVerticalDirection`,
  `TranslatingSoliton.isNonVerticalDirection_iff_horizontalProj_ne_zero`,
  `TranslatingSoliton.isNonVerticalDirection_iff_ne_pm_single_last`.
- `TranslatingSoliton.IsGraphicalTranslatorOn`,
  `TranslatingSoliton.IsEntireGraphicalTranslator`,
  `TranslatingSoliton.isGraphicalTranslatorOn_iff_divergencePDE`,
  `TranslatingSoliton.graphMeanCurvature_pos_of_isGraphicalTranslatorOn_vertical`,
  `TranslatingSoliton.isAffineGraphFun_isEntireGraphicalTranslator_iff`,
  `TranslatingSoliton.graphMeanCurvature_nonneg_of_convexOn`.
- `TranslatingSoliton.graphInducedMetric`, `TranslatingSoliton.graphRiemannianEMetricSpace`,
  `TranslatingSoliton.IsIntrinsicCompleteGraphOn`,
  `TranslatingSoliton.isComplete_image_graphImmersion_iff_isClosed`,
  `TranslatingSoliton.isProperMap_graphImmersion_iff_isClosed`,
  `TranslatingSoliton.isClosed_range_graphImmersion`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_of_isClosed_image`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_univ`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_connectedComponentIn`.
- `TranslatingSoliton.IsGraphicalMCFOn`, `TranslatingSoliton.translatorMCFFlow`,
  `TranslatingSoliton.isGraphicalMCFOn_translatorMCFFlow`,
  `TranslatingSoliton.range_graphImmersion_translatorMCFFlow`,
  `TranslatingSoliton.gradient_translatorMCFFlow`,
  `TranslatingSoliton.graphAreaElement_translatorMCFFlow`,
  `TranslatingSoliton.graphSecondFFNormSq_translatorMCFFlow`.

## References

* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function InnerProductSpace Manifold Metric Module Set TauCeti
  TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Ambient velocity projections and non-vertical directions -/

section AmbientVelocity

variable {n : ℕ}

/-- Orthogonal projection `π_h : ℝ^{n+1} →L[ℝ] ℝⁿ` onto the first `n` horizontal coordinates. -/
noncomputable def horizontalProj :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, (EuclideanSpace.proj i.castSucc).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- Unfolding identity for `TranslatingSoliton.horizontalProj`. -/
theorem horizontalProj_def :
    (horizontalProj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, (EuclideanSpace.proj i.castSucc).smulRight (EuclideanSpace.single i (1 : ℝ)) :=
  by rfl

@[simp, grind =]
theorem horizontalProj_apply_coord (T : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    horizontalProj T i = T i.castSucc := by
  simp [horizontalProj, Pi.single_apply]

@[simp, grind =]
theorem horizontalProj_graphImmersion (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    horizontalProj (graphImmersion u x) = x := by
  ext i; simp

@[simp, grind =]
theorem horizontalProj_single_last (c : ℝ) :
    horizontalProj (EuclideanSpace.single (Fin.last n) c) = 0 := by
  ext i; simp [Fin.castSucc_ne_last]

/-- Orthogonal norm-square decomposition `‖T‖² = ‖horizontalProj T‖² + (T (Fin.last n))²`. -/
theorem norm_sq_eq_norm_sq_horizontalProj_add_sq_last (T : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖T‖ ^ 2 = ‖horizontalProj T‖ ^ 2 + (T (Fin.last n)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- The horizontal projection is norm-nonincreasing: `‖horizontalProj T‖ ≤ ‖T‖`. -/
theorem norm_horizontalProj_le (T : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖horizontalProj T‖ ≤ ‖T‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg T) ?_
  have h := norm_sq_eq_norm_sq_horizontalProj_add_sq_last T
  nlinarith [sq_nonneg (T (Fin.last n))]

/-- An ambient direction `T ∈ ℝ^{n+1}` is **non-vertical** if it is not parallel to `e_{n+1}`. -/
def IsNonVerticalDirection (T : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ¬ ∃ c : ℝ, T = c • EuclideanSpace.single (Fin.last n) (1 : ℝ)

@[simp, grind =]
theorem isNonVerticalDirection_iff {T : EuclideanSpace ℝ (Fin (n + 1))} :
    IsNonVerticalDirection T ↔
      ¬ ∃ c : ℝ, T = c • EuclideanSpace.single (Fin.last n) (1 : ℝ) := Iff.rfl

/-- `T ∈ ℝ^{n+1}` is non-vertical iff its horizontal projection `horizontalProj T` is nonzero. -/
theorem isNonVerticalDirection_iff_horizontalProj_ne_zero {T : EuclideanSpace ℝ (Fin (n + 1))} :
    IsNonVerticalDirection T ↔ horizontalProj T ≠ 0 := by
  rw [isNonVerticalDirection_iff, not_iff_not]
  refine ⟨fun ⟨c, hc⟩ ↦ by rw [hc, map_smul, horizontalProj_single_last, smul_zero], fun h0 ↦ ?_⟩
  refine ⟨T (Fin.last n), ?_⟩
  ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
  have hi : horizontalProj T i = 0 := by rw [h0]; simp
  rw [horizontalProj_apply_coord] at hi
  simp [hi, Fin.castSucc_ne_last]

/-- For a unit vector `T ∈ ℝ^{n+1}`, non-verticality is equivalent to `T ≠ ± e_{n+1}`. -/
theorem isNonVerticalDirection_iff_ne_pm_single_last {T : EuclideanSpace ℝ (Fin (n + 1))}
    (hT : ‖T‖ = 1) :
    IsNonVerticalDirection T ↔
      T ≠ EuclideanSpace.single (Fin.last n) (1 : ℝ) ∧
        T ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  rw [isNonVerticalDirection_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ h ⟨1, by simpa using h1⟩, fun h2 ↦ h ⟨-1, by simpa using h2⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨c, rfl⟩
  have he1 : ‖(EuclideanSpace.single (Fin.last n) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hc : |c| = 1 := by
    have hnorm : ‖c • (EuclideanSpace.single (Fin.last n) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := hT
    rwa [norm_smul, he1, Real.norm_eq_abs, mul_one] at hnorm
  rcases abs_eq (zero_le_one' ℝ) |>.mp hc with rfl | rfl
  · exact h1 (one_smul _ _)
  · exact h2 (neg_one_smul _ _)

/-- Explicit evaluation of `⟪ν_u(x), T⟫_ℝ` in terms of `∇ u(x)` and `T = (T', T_{n+1})`. -/
theorem inner_graphUpwardNormal_eq_div_graphAreaElement (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪graphUpwardNormal u x, T⟫_ℝ =
      (-⟪∇ u x, horizontalProj T⟫_ℝ + T (Fin.last n)) / graphAreaElement u x := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [graphUpwardNormal_castSucc, graphUpwardNormal_last, horizontalProj_apply_coord,
    RCLike.inner_apply, conj_trivial]
  have hsum : (∑ i : Fin n, T i.castSucc * (-(graphAreaElement u x)⁻¹ * (∇ u x) i)) =
      -(graphAreaElement u x)⁻¹ * ∑ i : Fin n, T i.castSucc * (∇ u x) i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, div_eq_mul_inv]; ring

end AmbientVelocity

/-! ### Part 2: Graphical translating solitons, PDE equivalence, affine & convex properties -/

section TranslatorDefs

variable {n : ℕ}

/-- `u : ℝⁿ → ℝ` defines a **graphical translating soliton** on `Ω ⊆ ℝⁿ` with velocity `T` if
`Ω` is nonempty and open, `‖T‖ = 1`, `u` is `C^∞` on `Ω`, and `H_u(x) = ⟪ν_u(x), T⟫_ℝ` on `Ω`. -/
def IsGraphicalTranslatorOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ ‖T‖ = 1 ∧ ContDiffOn ℝ ∞ u Ω ∧
    ∀ x ∈ Ω, graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ

@[simp, grind =]
theorem isGraphicalTranslatorOn_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGraphicalTranslatorOn Ω T u ↔
      Ω.Nonempty ∧ IsOpen Ω ∧ ‖T‖ = 1 ∧ ContDiffOn ℝ ∞ u Ω ∧
        ∀ x ∈ Ω, graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ := Iff.rfl

/-- `u : ℝⁿ → ℝ` defines an **entire graphical translating soliton** with velocity `T` if
`‖T‖ = 1`, `u ∈ C^∞(ℝⁿ)`, and `H_u(x) = ⟪ν_u(x), T⟫_ℝ` for all `x ∈ ℝⁿ`. -/
def IsEntireGraphicalTranslator (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ‖T‖ = 1 ∧ ContDiff ℝ ∞ u ∧
    ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ

@[simp, grind =]
theorem isEntireGraphicalTranslator_iff {T : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEntireGraphicalTranslator T u ↔
      ‖T‖ = 1 ∧ ContDiff ℝ ∞ u ∧
        ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ :=
  Iff.rfl

/-- `IsEntireGraphicalTranslator T u` is equivalent to `IsGraphicalTranslatorOn Set.univ T u`. -/
theorem isEntireGraphicalTranslator_iff_on_univ {T : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEntireGraphicalTranslator T u ↔ IsGraphicalTranslatorOn Set.univ T u := by
  simp [contDiffOn_univ]

/-- Restriction of `IsGraphicalTranslatorOn` to a nonempty open subset `Ω₁ ⊆ Ω₂`. -/
theorem IsGraphicalTranslatorOn.mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω₂ T u) (hsub : Ω₁ ⊆ Ω₂) (hne : Ω₁.Nonempty)
    (hop : IsOpen Ω₁) : IsGraphicalTranslatorOn Ω₁ T u :=
  ⟨hne, hop, hu.2.2.1, hu.2.2.2.1.mono hsub, fun x hx ↦ hu.2.2.2.2 x (hsub hx)⟩

/-- Equivalence between `IsGraphicalTranslatorOn Ω T u` and the divergence-form quasilinear
elliptic translator PDE on `Ω`. -/
theorem isGraphicalTranslatorOn_iff_divergencePDE {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGraphicalTranslatorOn Ω T u ↔
      Ω.Nonempty ∧ IsOpen Ω ∧ ‖T‖ = 1 ∧ ContDiffOn ℝ (∞ : ℕ∞ω) u Ω ∧
        ∀ x ∈ Ω,
          (∑ i : Fin n,
            fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) /
              graphAreaElement u y) x (EuclideanSpace.single i (1 : ℝ))) =
            (-⟪∇ u x, horizontalProj T⟫_ℝ + T (Fin.last n)) / graphAreaElement u x := by
  rw [isGraphicalTranslatorOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hop ↦ and_congr_right fun _ ↦
    and_congr_right fun hcd ↦ forall₂_congr fun x hx ↦ ?_
  have h2 : ContDiffAt ℝ 2 u x := (hcd.contDiffAt (hop.mem_nhds hx)).of_le (by simp)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement h2,
    inner_graphUpwardNormal_eq_div_graphAreaElement]
  simp_rw [gradient_euclidean_apply]

/-- Every upward vertical graphical translator (`T = e_{n+1}`) is strictly mean-convex (`H_u > 0`)
everywhere on its domain. -/
theorem graphMeanCurvature_pos_of_isGraphicalTranslatorOn_vertical
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω (EuclideanSpace.single (Fin.last n) (1 : ℝ)) u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < graphMeanCurvature u x := by
  rw [hu.2.2.2.2 x hx, inner_graphUpwardNormal_eq_div_graphAreaElement,
    horizontalProj_single_last, inner_zero_right, neg_zero, zero_add]
  have hlast : (EuclideanSpace.single (Fin.last n) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 1 := by simp
  rw [hlast]
  exact div_pos zero_lt_one (graphAreaElement_pos u x)

/-- An affine height function `u` on `ℝⁿ` is an entire graphical translator with unit velocity `T`
iff `⟪ν_u(0), T⟫_ℝ = 0` (i.e. its hyperplane is parallel to `T`). -/
theorem isAffineGraphFun_isEntireGraphicalTranslator_iff {T : EuclideanSpace ℝ (Fin (n + 1))}
    (hT : ‖T‖ = 1) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAffineGraphFun u) :
    IsEntireGraphicalTranslator T u ↔ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
  rw [isEntireGraphicalTranslator_iff]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ⟨hT, hu.contDiff, fun x ↦ ?_⟩⟩
  · have hEq := h.2.2 0
    rwa [hu.graphMeanCurvature_eq_zero 0, eq_comm] at hEq
  · rw [hu.graphMeanCurvature_eq_zero x, hu.graphUpwardNormal_eq_origin x, h0]

/-- No affine height function on `ℝⁿ` is an entire graphical translator in a vertical direction
`T = ± e_{n+1}`. -/
theorem not_isEntireGraphicalTranslator_vertical_of_isAffineGraphFun
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAffineGraphFun u) :
    ¬ IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last n) (1 : ℝ)) u ∧
      ¬ IsEntireGraphicalTranslator (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) u := by
  have hnorm : ‖(EuclideanSpace.single (Fin.last n) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hpos : 0 < (graphAreaElement u 0)⁻¹ := inv_pos.mpr (graphAreaElement_pos u 0)
  constructor
  · rw [isAffineGraphFun_isEntireGraphicalTranslator_iff hnorm hu,
      EuclideanSpace.inner_single_right, graphUpwardNormal_last, one_mul]
    exact hpos.ne'
  · rw [isAffineGraphFun_isEntireGraphicalTranslator_iff (by simp) hu,
      inner_neg_right, EuclideanSpace.inner_single_right, graphUpwardNormal_last, one_mul]
    exact (neg_neg_of_pos hpos).ne

/-- Every globally convex `C²` height function `u : ℝⁿ → ℝ` has nonnegative graphical mean
curvature `0 ≤ H_u(x)` everywhere on `ℝⁿ`. -/
theorem graphMeanCurvature_nonneg_of_convexOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hconv : ConvexOn ℝ Set.univ u) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ graphMeanCurvature u x := by
  have hhess_nonneg (v : EuclideanSpace ℝ (Fin n)) :
      0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
    let g : ℝ → ℝ := fun s ↦ u (x + s • v)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
      dsimp [g]
      have hlin : x + (α * a + β * b) • v = α • (x + a • v) + β • (x + b • v) := by
        calc x + (α * a + β * b) • v
            = (α + β) • x + (α • (a • v) + β • (b • v)) := by
              rw [hαβ, one_smul, add_smul, mul_smul, mul_smul]
          _ = α • (x + a • v) + β • (x + b • v) := by rw [add_smul, smul_add, smul_add]; abel
      rw [hlin]
      exact hconv.2 trivial trivial hα hβ hαβ
    have hg_cd : ContDiff ℝ 2 g :=
      hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hderiv1 (s : ℝ) : deriv g s = fderiv ℝ u (x + s • v) v := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v |>.const_add x
      exact ((hu.differentiable (by decide) (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1).deriv
    have hderiv2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
      rw [funext hderiv1]
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hf2 : DifferentiableAt ℝ (fderiv ℝ u) (x + (0 : ℝ) • v) :=
        (hu.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (hf2.hasFDerivAt.comp_hasDerivAt 0 h1)
      have hcomp' : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • v) v)
          (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
        simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_smul, add_zero]
          using hcomp
      exact hcomp'.deriv
    rw [← hderiv2]
    have hmono : Monotone (deriv g) :=
      monotoneOn_univ.mp (hg_conv.monotoneOn_deriv fun s _ ↦ hg_cd.differentiable (by decide) s)
    exact hmono.deriv_nonneg
  rw [graphMeanCurvature_eq_nonDivergenceOp hu.contDiffAt, PDE.nonDivergenceOp_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  refine mul_nonneg (inv_nonneg.mpr (graphAreaElement_pos u x).le) ?_
  set R := sqrtInvGraphMetricMatrix (∇ u x) with hR_def
  have hR_symm : R.IsSymm := sqrtInvGraphMetricMatrix_isSymm (∇ u x)
  have hdecomp (i j : Fin n) :
      invGraphMetricMatrix (∇ u x) i j = ∑ k : Fin n, R k i * R k j := by
    rw [← sqrtInvGraphMetricMatrix_mul_self (∇ u x), ← hR_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hki : R i k = R k i := congrFun (congrFun hR_symm.eq k) i
    rw [hki]
  have hquad (w : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ u) x w w := by
    have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    have h2 (z : EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ (fderiv ℝ u) x z w =
          ∑ j : Fin n, w j * fderiv ℝ (fderiv ℝ u) x z (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
    have h1 :
        fderiv ℝ (fderiv ℝ u) x w w =
          ∑ i : Fin n, w i * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) w := by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)
      have hLw : L w = ∑ i : Fin n, w i * L (EuclideanSpace.single i 1) := by
        conv_lhs => rw [hw]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
      exact hLw
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (R k i * R k j) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        simp_rw [hdecomp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (R k i * R k j) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_comm
      _ = ∑ k : Fin n, fderiv ℝ (fderiv ℝ u) x (WithLp.toLp 2 (R k)) (WithLp.toLp 2 (R k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact hquad (WithLp.toLp 2 (R k))
      _ ≥ 0 := Finset.sum_nonneg fun k _ ↦ hhess_nonneg (WithLp.toLp 2 (R k))

end TranslatorDefs

/-! ### Part 3: Induced Riemannian metric, intrinsic completeness, and properness -/

section Completeness

variable {n : ℕ}

private noncomputable def openTangentEquiv {Ω : Opens (EuclideanSpace ℝ (Fin n))} (p : Ω) :
    TangentSpace (𝓡 n) p ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val)

private lemma mvfderiv_comp_open_val {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : EuclideanSpace ℝ (Fin n) → W) (p : Ω) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (g ∘ Subtype.val) p X = fderiv ℝ g p.val (openTangentEquiv p X) := by
  calc mvfderiv (𝓡 n) (g ∘ Subtype.val) p X
      = NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.val)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) (g ∘ Subtype.val) p X) := rfl
    _ = NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.val)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) g p.val
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p X)) := by
        rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply
          (I := 𝓘(ℝ, W)) (J := 𝓡 n) X, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    _ = mvfderiv (𝓡 n) g p.val (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p X) := rfl
    _ = fderiv ℝ g p.val (openTangentEquiv p X) := by rw [mvfderiv_eq_fderiv]; rfl

private lemma contMDiff_graphImmersion_open {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((∞ : ℕ∞ω) + 1)
      (graphImmersion u ∘ (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))) := fun x ↦ by
  have hbase : ContDiff ℝ (∞ : ℕ∞ω)
      (∑ i : Fin n, (EuclideanSpace.proj i).smulRight
        (EuclideanSpace.single i.castSucc (1 : ℝ)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    ContinuousLinearMap.contDiff _
  have hgi : ContDiffAt ℝ (∞ : ℕ∞ω) (graphImmersion u) x.val := by
    have heq : graphImmersion u = fun y ↦
        (∑ i : Fin n, (EuclideanSpace.proj i).smulRight
          (EuclideanSpace.single i.castSucc (1 : ℝ))) y +
          u y • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext y k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
        simp [Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj]
    rw [heq]
    exact hbase.contDiffAt.add
      ((hu.contDiffAt (Ω.isOpen.mem_nhds x.property)).smul contDiffAt_const)
  have hinf : (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := rfl
  rw [hinf]
  exact hgi.contMDiffAt.comp x contMDiff_subtypeVal.contMDiffAt

private lemma injective_mvfderiv_graphImmersion_open {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier) (x : Ω) :
    Function.Injective
      (mvfderiv (𝓡 n) (graphImmersion u ∘ (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))) x) := by
  intro v w hvw
  rw [mvfderiv_comp_open_val, mvfderiv_comp_open_val] at hvw
  have hdiff : DifferentiableAt ℝ u x.val :=
    (hu.contDiffAt (Ω.isOpen.mem_nhds x.property)).differentiableAt (by simp)
  exact (openTangentEquiv x).injective (injective_fderiv_graphImmersion hdiff hvw)

/-- The smooth first fundamental form `g_u` pulled back to `Ω : Opens ℝⁿ` along `graphImmersion u`
via `TauCeti.inducedRiemannianMetric`. -/
noncomputable def graphInducedMetric (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier) :
    ContMDiffRiemannianMetric (𝓡 n) (∞ : ℕ∞ω) (EuclideanSpace ℝ (Fin n))
      (fun x : Ω ↦ TangentSpace (𝓡 n) x) :=
  inducedRiemannianMetric (graphImmersion u ∘ Subtype.val)
    (contMDiff_graphImmersion_open hu) (injective_mvfderiv_graphImmersion_open hu)

@[simp, grind =]
theorem graphInducedMetric_inner (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier)
    (x : Ω) (v w : TangentSpace (𝓡 n) x) :
    (graphInducedMetric Ω u hu).inner x v w =
      ⟪mvfderiv (𝓡 n) (graphImmersion u ∘ Subtype.val) x v,
        mvfderiv (𝓡 n) (graphImmersion u ∘ Subtype.val) x w⟫_ℝ :=
  inducedRiemannianMetric_inner _ _ _ x v w

/-- Induced Riemannian `EMetricSpace` structure on `WithMetric (graphInducedMetric Ω u hu)`. -/
@[reducible] noncomputable def graphRiemannianEMetricSpace (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier) :
    EMetricSpace (WithMetric (graphInducedMetric Ω u hu)) := by
  let M := WithMetric (graphInducedMetric Ω u hu)
  have : RegularSpace M := (WithMetric.homeomorph _).isInducing.regularSpace
  have : T0Space M := (WithMetric.homeomorph _).isEmbedding.t0Space
  have : T3Space M := inferInstance
  exact EMetricSpace.ofRiemannianMetric (𝓡 n) M

/-- Intrinsic Riemannian metric completeness of the graphical hypersurface `(Ω, g_u)`. -/
def IsIntrinsicCompleteGraphOn (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier) : Prop :=
  @CompleteSpace (WithMetric (graphInducedMetric Ω u hu))
    (graphRiemannianEMetricSpace Ω u hu).toUniformSpace

@[simp, grind =]
theorem isIntrinsicCompleteGraphOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier} :
    IsIntrinsicCompleteGraphOn Ω u hu ↔
      @CompleteSpace (WithMetric (graphInducedMetric Ω u hu))
        (graphRiemannianEMetricSpace Ω u hu).toUniformSpace := Iff.rfl

/-- Extrinsic metric completeness of `graphImmersion u '' s` in `ℝ^{n+1}` is equivalent to
topological closedness in `ℝ^{n+1}`. -/
theorem isComplete_image_graphImmersion_iff_isClosed {s : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsComplete (graphImmersion u '' s) ↔ IsClosed (graphImmersion u '' s) :=
  ⟨IsComplete.isClosed, IsClosed.isComplete⟩

/-- For a continuous height function `u` on `s ⊆ ℝⁿ`, the graph embedding
`s → ℝ^{n+1}`, `x ↦ (x, u(x))` is a proper map iff its image `graphImmersion u '' s` is closed
in `ℝ^{n+1}`. -/
theorem isProperMap_graphImmersion_iff_isClosed {s : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u s) :
    IsProperMap (fun x : s ↦ graphImmersion u x.val) ↔ IsClosed (graphImmersion u '' s) := by
  have hcont : Continuous (fun x : s ↦ graphImmersion u x.val) := by
    have heq : (fun x : s ↦ graphImmersion u x.val) = fun x : s ↦
        (∑ i : Fin n, (EuclideanSpace.proj i).smulRight
          (EuclideanSpace.single i.castSucc (1 : ℝ))) x.val +
          u x.val • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext x k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
        simp [Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj]
    rw [heq]
    exact ((ContinuousLinearMap.continuous _).comp continuous_subtypeVal).add
      ((hu.comp_continuous continuous_subtypeVal fun x ↦ x.property).smul continuous_const)
  have hrange : Set.range (fun x : s ↦ graphImmersion u x.val) = graphImmersion u '' s := by
    ext p; simp
  constructor
  · intro hprop
    rw [← hrange]
    exact hprop.isClosedMap.isClosed_range
  · intro hclosed
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ ?_⟩
    have hK_inter : IsCompact (K ∩ graphImmersion u '' s) := hK.inter_right hclosed
    have hproj_cpt : IsCompact (horizontalProj '' (K ∩ graphImmersion u '' s)) :=
      hK_inter.image horizontalProj.continuous
    have himg : Subtype.val '' ((fun x : s ↦ graphImmersion u x.val) ⁻¹' K) =
        horizontalProj '' (K ∩ graphImmersion u '' s) := by
      ext y; constructor
      · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
        exact ⟨graphImmersion u x, ⟨hmem, ⟨x, hx, rfl⟩⟩, horizontalProj_graphImmersion u x⟩
      · rintro ⟨p, ⟨hpK, ⟨x, hx, rfl⟩⟩, rfl⟩
        rw [horizontalProj_graphImmersion]
        exact ⟨⟨x, hx⟩, hpK, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hproj_cpt)

/-- For every continuous height function `u : ℝⁿ → ℝ`, its entire graph `range (graphImmersion u)`
is closed in `ℝ^{n+1}`. -/
theorem isClosed_range_graphImmersion {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u) :
    IsClosed (Set.range (graphImmersion u)) := by
  have heq : Set.range (graphImmersion u) =
      {p : EuclideanSpace ℝ (Fin (n + 1)) | p (Fin.last n) = u (horizontalProj p)} := by
    ext p; refine ⟨?_, fun hp ↦ ⟨horizontalProj p, ?_⟩⟩
    · rintro ⟨x, rfl⟩; simp
    · ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [graphImmersion_last]; exact hp.symm
      · simp
  rw [heq]
  exact isClosed_eq (EuclideanSpace.proj (Fin.last n)).continuous
    (hu.comp horizontalProj.continuous)

/-- Every smooth graph `X_u(Ω)` that is closed in `ℝ^{n+1}` is intrinsically complete with respect
to its induced Riemannian metric `graphInducedMetric Ω u hu`. -/
theorem isIntrinsicCompleteGraphOn_of_isClosed_image {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier)
    (hclosed : IsClosed (graphImmersion u '' Ω.carrier)) :
    IsIntrinsicCompleteGraphOn Ω u hu := by
  rw [isIntrinsicCompleteGraphOn_iff]
  let g := graphInducedMetric Ω u hu
  let M := WithMetric g
  let instEM : EMetricSpace M := graphRiemannianEMetricSpace Ω u hu
  let F : M → EuclideanSpace ℝ (Fin (n + 1)) :=
    (graphImmersion u ∘ Subtype.val) ∘ WithMetric.ofWithMetric
  have hF_cmd : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 F :=
    ((contMDiff_graphImmersion_open hu).of_le (by simp)).comp
      (WithMetric.contMDiff_ofWithMetric (g := g))
  have hF_norm (p : M) (v : TangentSpace (𝓡 n) p) :
      ‖mvfderiv (𝓡 n) F p v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
    have hmv : mvfderiv (𝓡 n) F p v =
        mvfderiv (𝓡 n) (graphImmersion u ∘ Subtype.val) p.ofWithMetric
          (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p v) :=
      WithMetric.mvfderiv_comp_ofWithMetric_apply (graphImmersion u ∘ Subtype.val) p v
    have hsq : ‖v‖ ^ 2 = ‖mvfderiv (𝓡 n) F p v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        graphInducedMetric_inner, ← hmv, real_inner_self_eq_norm_sq]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp hsq.symm).le
  have hF_edist (p q : M) : edist (F p) (F q) ≤ instEM.edist p q := by
    have h :=
      TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓡 n) hF_cmd one_ne_zero hF_norm p q
    rw [ENNReal.coe_one, one_mul] at h
    exact h
  have hF_uc : @UniformContinuous M (EuclideanSpace ℝ (Fin (n + 1))) instEM.toUniformSpace _ F := by
    rw [@EMetric.uniformContinuous_iff M (EuclideanSpace ℝ (Fin (n + 1)))
      instEM.toPseudoEMetricSpace _]
    exact fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ (hF_edist p q).trans_lt hpq⟩
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have hℱ_map : Cauchy (ℱ.map F) := hℱ.map hF_uc
  have hmem : ℱ.map F ≤ 𝓟 (graphImmersion u '' Ω.carrier) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun p ↦ ⟨p.ofWithMetric.val, p.ofWithMetric.property, rfl⟩
  obtain ⟨y₀, ⟨x₀, hx₀, rfl⟩, hy₀⟩ := hclosed.isComplete (ℱ.map F) hℱ_map hmem
  let p₀ : M := WithMetric.toWithMetric g ⟨x₀, hx₀⟩
  refine ⟨p₀, ?_⟩
  have hproj : Tendsto (fun p : M ↦ p.ofWithMetric.val) ℱ (𝓝 x₀) := by
    have hcomp : (fun p : M ↦ p.ofWithMetric.val) = horizontalProj ∘ F := by
      ext p; simp [F]
    rw [hcomp]
    have hx₀_eq : horizontalProj (graphImmersion u x₀) = x₀ := horizontalProj_graphImmersion u x₀
    rw [← hx₀_eq]
    exact (horizontalProj.continuous.tendsto _).comp hy₀
  have hsub : Tendsto (WithMetric.ofWithMetric : M → Ω) ℱ (𝓝 ⟨x₀, hx₀⟩) :=
    Topology.IsInducing.tendsto_nhds_iff Topology.IsInducing.subtypeVal |>.mpr hproj
  change Tendsto (id : M → M) ℱ (𝓝 p₀)
  have hid : (id : M → M) = WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric := by
    ext p; simp
  rw [hid]
  exact ((WithMetric.continuous_toWithMetric (g := g)).tendsto _).comp hsub

/-- Every smooth entire graph `u ∈ C^∞(ℝⁿ)` is automatically intrinsically complete on `ℝⁿ`. -/
theorem isIntrinsicCompleteGraphOn_univ {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u (⊤ : Opens (EuclideanSpace ℝ (Fin n))).carrier) :
    IsIntrinsicCompleteGraphOn (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u hu := by
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u := contDiffOn_univ.mp hu
  refine isIntrinsicCompleteGraphOn_of_isClosed_image hu ?_
  simpa using isClosed_range_graphImmersion hcd.continuous

/-- Restricting an intrinsically complete smooth graph on `Ω` to any connected component
`connectedComponentIn Ω.1 x₀` (`x₀ ∈ Ω.1`) preserves intrinsic completeness. -/
theorem isIntrinsicCompleteGraphOn_connectedComponentIn {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω.carrier)
    (hcomp : IsIntrinsicCompleteGraphOn Ω u hu) {x₀ : EuclideanSpace ℝ (Fin n)}
        (hx₀ : x₀ ∈ Ω.carrier) :
    let Ω₀ : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨connectedComponentIn Ω.carrier x₀, Ω.isOpen.connectedComponentIn⟩
    IsIntrinsicCompleteGraphOn Ω₀ u (hu.mono (connectedComponentIn_subset Ω.carrier x₀)) := by
  intro Ω₀
  rw [isIntrinsicCompleteGraphOn_iff] at hcomp ⊢
  have hsub_le : Ω₀ ≤ Ω := connectedComponentIn_subset Ω.carrier x₀
  let g := graphInducedMetric Ω u hu
  let g₀ := graphInducedMetric Ω₀ u (hu.mono hsub_le)
  let M := WithMetric g
  let M₀ := WithMetric g₀
  let instEM : EMetricSpace M := graphRiemannianEMetricSpace Ω u hu
  let instEM₀ : EMetricSpace M₀ := graphRiemannianEMetricSpace Ω₀ u (hu.mono hsub_le)
  let ι : M₀ → M := WithMetric.toWithMetric g ∘ Opens.inclusion hsub_le ∘ WithMetric.ofWithMetric
  have hι_cmd : ContMDiff (𝓡 n) (𝓡 n) (∞ : ℕ∞ω) ι :=
    (WithMetric.contMDiff_toWithMetric (g := g)).comp
      ((contMDiff_inclusion hsub_le).comp (WithMetric.contMDiff_ofWithMetric (g := g₀)))
  have hι_tannorm (p : M₀) (v : TangentSpace (𝓡 n) p) :
      ‖mfderiv (𝓡 n) (𝓡 n) ι p v‖ₑ = ‖v‖ₑ := by
    let F : M → EuclideanSpace ℝ (Fin (n + 1)) :=
      (graphImmersion u ∘ Subtype.val) ∘ WithMetric.ofWithMetric
    let F₀ : M₀ → EuclideanSpace ℝ (Fin (n + 1)) :=
      (graphImmersion u ∘ Subtype.val) ∘ WithMetric.ofWithMetric
    have hF_eq : F ∘ ι = F₀ := rfl
    have hmv : mvfderiv (𝓡 n) F₀ p v =
        mvfderiv (𝓡 n) F (ι p) (mfderiv (𝓡 n) (𝓡 n) ι p v) := by
      rw [← hF_eq]
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) _
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (F ∘ ι) p v) = _
      rw [mfderiv_comp p (((contMDiff_graphImmersion_open hu).comp
        (WithMetric.contMDiff_ofWithMetric (g := g))) (ι p) |>.mdifferentiableAt (by simp))
        ((hι_cmd p).mdifferentiableAt (by simp))]
      rfl
    have hsq : ‖mfderiv (𝓡 n) (𝓡 n) ι p v‖ ^ 2 = ‖v‖ ^ 2 := by
      have lhs_eq : ‖mfderiv (𝓡 n) (𝓡 n) ι p v‖ ^ 2 =
          ‖mvfderiv (𝓡 n) F (ι p) (mfderiv (𝓡 n) (𝓡 n) ι p v)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
          graphInducedMetric_inner,
          ← WithMetric.mvfderiv_comp_ofWithMetric_apply (graphImmersion u ∘ Subtype.val) (ι p) _,
          real_inner_self_eq_norm_sq]
      have rhs_eq : ‖v‖ ^ 2 = ‖mvfderiv (𝓡 n) F₀ p v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
          graphInducedMetric_inner,
          ← WithMetric.mvfderiv_comp_ofWithMetric_apply (graphImmersion u ∘ Subtype.val) p v,
          real_inner_self_eq_norm_sq]
      rw [lhs_eq, rhs_eq, hmv]
    have hnorm : ‖mfderiv (𝓡 n) (𝓡 n) ι p v‖ = ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    exact congrArg ENNReal.ofNNReal (NNReal.eq hnorm)
  have hι_edist (p q : M₀) : instEM.edist (ι p) (ι q) ≤ instEM₀.edist p q := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (M := M₀) (I := 𝓡 n)
      fun γ h0 h1 hγ ↦ ?_
    have hlen : Manifold.pathELength (𝓡 n) (ι ∘ γ) 0 1 ≤ Manifold.pathELength (𝓡 n) γ 0 1 := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
        Manifold.pathELength_eq_lintegral_mfderiv_Icc,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
        ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
          (Icc_mem_nhds ht.1 ht.2)
      have hιd : MDifferentiableAt (𝓡 n) (𝓡 n) ι (γ t) :=
        (hι_cmd (γ t)).mdifferentiableAt (by simp)
      rw [(HasMFDerivAt.comp t hιd.hasMFDerivAt hd.hasMFDerivAt).mfderiv]
      exact (hι_tannorm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)).le
    exact (Manifold.riemannianEDist_le_pathELength
      ((hι_cmd.of_le (by simp)).comp_contMDiffOn hγ) (congrArg ι h0) (congrArg ι h1)
      zero_le_one).trans hlen
  have hι_uc : @UniformContinuous M₀ M instEM₀.toUniformSpace instEM.toUniformSpace ι := by
    rw [@EMetric.uniformContinuous_iff M₀ M
      instEM₀.toPseudoEMetricSpace instEM.toPseudoEMetricSpace]
    exact fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ (hι_edist p q).trans_lt hpq⟩
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := @CompleteSpace.complete M instEM.toUniformSpace hcomp _ (hℱ.map hι_uc)
  have hsub_tendsto : Tendsto (fun p : M₀ ↦ (ι p).ofWithMetric) ℱ (𝓝 q₀.ofWithMetric) :=
    ((WithMetric.continuous_ofWithMetric (g := g)).tendsto q₀).comp hq₀
  have hval_tendsto : Tendsto (fun p : M₀ ↦ p.ofWithMetric.val) ℱ (𝓝 q₀.ofWithMetric.val) :=
    (continuous_subtypeVal.tendsto q₀.ofWithMetric).comp hsub_tendsto
  have hcl : IsClosed {y : Ω | y.val ∈ Ω₀.carrier} := by
    have heq : {y : Ω | y.val ∈ Ω₀.carrier} = connectedComponent (⟨x₀, hx₀⟩ : Ω) := by
      ext y
      simp only [Ω₀, Set.mem_ofPred_eq, connectedComponentIn_eq_image hx₀,
        Subtype.val_injective.mem_set_image]
    rw [heq]; exact isClosed_connectedComponent
  have hmem_Ω₀ : q₀.ofWithMetric.val ∈ Ω₀.carrier := by
    have hev : ∀ᶠ p in ℱ, (ι p).ofWithMetric ∈ {y : Ω | y.val ∈ Ω₀.carrier} :=
      Filter.Eventually.of_forall fun p ↦ p.ofWithMetric.property
    have : Filter.NeBot ℱ := hℱ.1
    exact hcl.mem_of_tendsto hsub_tendsto hev
  let p₀ : M₀ := WithMetric.toWithMetric g₀ ⟨q₀.ofWithMetric.val, hmem_Ω₀⟩
  refine ⟨p₀, ?_⟩
  have hsub₀ : Tendsto (WithMetric.ofWithMetric : M₀ → Ω₀) ℱ (𝓝 ⟨q₀.ofWithMetric.val, hmem_Ω₀⟩) :=
    Topology.IsInducing.tendsto_nhds_iff Topology.IsInducing.subtypeVal |>.mpr hval_tendsto
  change Tendsto (id : M₀ → M₀) ℱ (𝓝 p₀)
  have hid : (id : M₀ → M₀) = WithMetric.toWithMetric g₀ ∘ WithMetric.ofWithMetric := by
    ext p; simp
  rw [hid]
  exact ((WithMetric.continuous_toWithMetric (g := g₀)).tendsto _).comp hsub₀

end Completeness

/-! ### Part 4: Graphical mean curvature flow and translating height families -/

section GraphicalMCF

variable {n : ℕ}

/-- A time-dependent height function `w : ℝ → ℝⁿ → ℝ` solves the **graphical mean curvature flow**
on `I × U` if `w` is `C^∞` on an open product neighborhood `I' × U' ⊇ I × U` and satisfies
`∂_t w(t, x) = v_{w(t, ·)}(x) * H_{w(t, ·)}(x)` for all `(t, x) ∈ I × U`. -/
def IsGraphicalMCFOn (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∃ I' U', IsOpen I' ∧ IsOpen U' ∧ I ⊆ I' ∧ U ⊆ U' ∧
    ContDiffOn ℝ (∞ : ℕ∞ω) (Function.uncurry w) (I' ×ˢ U')) ∧
    ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s ↦ w s x) t = graphAreaElement (w t) x * graphMeanCurvature (w t) x

@[simp, grind =]
theorem isGraphicalMCFOn_iff {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGraphicalMCFOn I U w ↔
      (∃ I' U', IsOpen I' ∧ IsOpen U' ∧ I ⊆ I' ∧ U ⊆ U' ∧
        ContDiffOn ℝ (∞ : ℕ∞ω) (Function.uncurry w) (I' ×ˢ U')) ∧
        ∀ t ∈ I, ∀ x ∈ U,
          deriv (fun s ↦ w s x) t = graphAreaElement (w t) x * graphMeanCurvature (w t) x :=
  Iff.rfl

/-- Time-translating height family `w(t, x) = u(x - t • T') + t * T_{n+1}` associated to `u` and
ambient velocity `T = (T', T_{n+1})`. -/
noncomputable def translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u (x - t • horizontalProj T) + t * T (Fin.last n)

/-- Unfolding identity for `TranslatingSoliton.translatorMCFFlow`. -/
theorem translatorMCFFlow_def (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    translatorMCFFlow T u = fun t x ↦ u (x - t • horizontalProj T) + t * T (Fin.last n) := by rfl

@[simp, grind =]
theorem translatorMCFFlow_apply (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    translatorMCFFlow T u t x = u (x - t • horizontalProj T) + t * T (Fin.last n) := by rfl

@[simp, grind =]
theorem translatorMCFFlow_zero (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    translatorMCFFlow T u 0 = u := by
  ext x; simp

/-- The graph of `translatorMCFFlow T u t` at time `t` is the ambient translate
`range (graphImmersion u) + t • T`. -/
theorem range_graphImmersion_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set.range (graphImmersion (translatorMCFFlow T u t)) =
      (fun p ↦ p + t • T) '' Set.range (graphImmersion u) := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨graphImmersion u (x - t • horizontalProj T), ⟨x - t • horizontalProj T, rfl⟩, ?_⟩
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simp [sub_add_cancel]
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨y + t • horizontalProj T, ?_⟩
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp

/-- Spatial gradient of `translatorMCFFlow T u t` shifts by `-t • horizontalProj T`. -/
theorem gradient_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (translatorMCFFlow T u t) x = ∇ u (x - t • horizontalProj T) := by
  ext i
  rw [gradient_euclidean_apply, gradient_euclidean_apply]
  have hf : fderiv ℝ (translatorMCFFlow T u t) x = fderiv ℝ u (x - t • horizontalProj T) := by
    have heq : translatorMCFFlow T u t =
        fun z ↦ u (z - t • horizontalProj T) + t * T (Fin.last n) := by rfl
    rw [heq, fderiv_add_const, fderiv_comp_sub]
  rw [hf]

/-- Spatial area element of `translatorMCFFlow T u t` shifts by `-t • horizontalProj T`. -/
theorem graphAreaElement_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphAreaElement (translatorMCFFlow T u t) x =
      graphAreaElement u (x - t • horizontalProj T) := by
  simp [graphAreaElement_apply, gradient_translatorMCFFlow T u t x]

private theorem second_fderiv_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (translatorMCFFlow T u t)) x =
      fderiv ℝ (fderiv ℝ u) (x - t • horizontalProj T) := by
  have hf1 : fderiv ℝ (translatorMCFFlow T u t) =
      fun z ↦ fderiv ℝ u (z - t • horizontalProj T) := by
    ext z v
    have heq : translatorMCFFlow T u t =
        fun y ↦ u (y - t • horizontalProj T) + t * T (Fin.last n) := by rfl
    rw [heq, fderiv_add_const, fderiv_comp_sub]
  rw [hf1, fderiv_comp_sub]

/-- Graphical mean curvature of `translatorMCFFlow T u t` shifts by `-t • horizontalProj T`. -/
theorem graphMeanCurvature_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvature (translatorMCFFlow T u t) x =
      graphMeanCurvature u (x - t • horizontalProj T) := by
  have hw2 : ContDiff ℝ 2 (translatorMCFFlow T u t) := by
    have heq : translatorMCFFlow T u t =
        fun z ↦ u (z - t • horizontalProj T) + t * T (Fin.last n) := by rfl
    rw [heq]
    exact (hu.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  rw [graphMeanCurvature_eq_nonDivergenceOp hw2.contDiffAt,
    graphMeanCurvature_eq_nonDivergenceOp hu.contDiffAt, PDE.nonDivergenceOp_apply,
    PDE.nonDivergenceOp_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero,
    graphAreaElement_translatorMCFFlow T u t x, gradient_translatorMCFFlow T u t x,
    second_fderiv_translatorMCFFlow T u t x]

/-- Squared second fundamental form norm of `translatorMCFFlow T u t` shifts by
`-t • horizontalProj T`. -/
theorem graphSecondFFNormSq_translatorMCFFlow (T : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphSecondFFNormSq (translatorMCFFlow T u t) x =
      graphSecondFFNormSq u (x - t • horizontalProj T) := by
  have hhess : graphHessianMatrix (translatorMCFFlow T u t) x =
      graphHessianMatrix u (x - t • horizontalProj T) := by
    ext i j
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
      second_fderiv_translatorMCFFlow T u t x]
  rw [graphSecondFFNormSq_apply, graphSecondFFNormSq_apply,
    graphAreaElement_translatorMCFFlow T u t x, gradient_translatorMCFFlow T u t x, hhess]

/-- Whenever `u` is an entire graphical translating soliton with velocity `T`,
`translatorMCFFlow T u` solves `IsGraphicalMCFOn I U` for all subsets `I ⊆ ℝ` and `U ⊆ ℝⁿ`. -/
theorem isGraphicalMCFOn_translatorMCFFlow {T : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsGraphicalMCFOn I U (translatorMCFFlow T u) := by
  rcases hu with ⟨_, hcd, hpde⟩
  refine ⟨⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, subset_univ I, subset_univ U, ?_⟩,
    fun t _ x _ ↦ ?_⟩
  · rw [Set.univ_prod_univ, contDiffOn_univ]
    have heq : Function.uncurry (translatorMCFFlow T u) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u (p.2 - p.1 • horizontalProj T) +
          p.1 * T (Fin.last n) := by ext ⟨s, y⟩; simp
    rw [heq]
    exact (hcd.comp (contDiff_snd.sub (contDiff_fst.smul contDiff_const))).add
      (contDiff_fst.mul contDiff_const)
  · have hcd2 : ContDiff ℝ 2 u := hcd.of_le (by simp)
    have hd : Differentiable ℝ u := hcd.differentiable (by simp)
    let z := x - t • horizontalProj T
    have hshift : HasDerivAt (fun s : ℝ ↦ x - s • horizontalProj T) (-horizontalProj T) t := by
      simpa using ((hasDerivAt_id t).smul_const (horizontalProj T)).const_sub x
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ u (x - s • horizontalProj T))
        (-⟪∇ u z, horizontalProj T⟫_ℝ) t := by
      have h1 := (hd z).hasFDerivAt.comp_hasDerivAt t hshift
      rw [map_neg, ← inner_gradient_left] at h1
      exact h1
    have hlin : HasDerivAt (fun s : ℝ ↦ s * T (Fin.last n)) (T (Fin.last n)) t := by
      simpa using (hasDerivAt_id t).mul_const (T (Fin.last n))
    have ht_deriv : HasDerivAt (fun s : ℝ ↦ translatorMCFFlow T u s x)
        (-⟪∇ u z, horizontalProj T⟫_ℝ + T (Fin.last n)) t :=
      hu_deriv.add hlin
    rw [ht_deriv.deriv, graphAreaElement_translatorMCFFlow T u t x,
      graphMeanCurvature_translatorMCFFlow T hcd2 t x, hpde z,
      inner_graphUpwardNormal_eq_div_graphAreaElement,
      mul_div_cancel₀ _ (graphAreaElement_ne_zero u z)]

end GraphicalMCF

end TranslatingSoliton
