module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Regular and Singular Normal Vectors via Rademacher Differentiability

This module proves Schneider's theorem on the Lebesgue nullity of singular normal vectors
(`Schneider, Convex Bodies: The Brunn–Minkowski Theory`) for nonempty compact sets and convex
bodies in finite-dimensional real inner product spaces via Rademacher's theorem, together with
countable closed-set exhaustion for sequential uniqueness of linear optimization:

1. **Inner support functions, argmax, and argmin faces**: `Convex.innerSupportSetFun`,
   `Convex.innerSupportArgmax`, and `Convex.innerSupportArgmin` for arbitrary subsets `S : Set E`
   in real inner product spaces, together with attainment, compactness, convexity, and Lipschitz
   bounds on nonempty compact sets.
2. **Derivative uniqueness and Rademacher nullity**: at any differentiability point `v` of
   `Convex.innerSupportSetFun S`, every maximizer `x ∈ Convex.innerSupportArgmax S v` equals
   `(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.innerSupportSetFun S) v)`. Hence, for
   every Haar measure `μ`, the singular normal directions (`Convex.singularNormals S`,
   `ConvexBody.singularNormals K`, and the minimizing variant `Convex.singularMinNormals S`) have
   `μ`-measure zero (`measure_singularNormals_eq_zero`, `measure_singularMinNormals_eq_zero`, and
   `ConvexBody.measure_singularNormals_eq_zero`).
3. **Countable closed-set exhaustion**: for any closed subset `Z` of a second-countable space `F`,
   the set of isolated points of `Z` is countable (`Convex.countable_isolatedPointsWithin`), and for
   any continuous map `φ : F → E` and compact family `B : ℕ → Set F`, `μ`-almost every direction
   `v : E` uniquely minimizes `⟪v, φ ·⟫` simultaneously on every nonempty slice
   `(Z ∩ B R) \ F₀` obtained by removing a finite set `F₀` of isolated points
   (`Convex.ae_subsingleton_innerSupportArgmin_exhaust`).
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: the closed unit ball has only `0` as a
   singular normal, whereas `(1, 0)` is a singular normal of `[-1, 1]^2` supporting both `(1, 1)`
   and `(1, -1)`.

## Main declarations

- `Convex.innerSupportSetFun`, `Convex.innerSupportArgmax`, `Convex.innerSupportArgmin`,
  `Convex.singularNormals`, `Convex.singularMinNormals`, `ConvexBody.singularNormals`.
- `Convex.lipschitzWith_innerSupportSetFun`,
  `Convex.eq_toDual_symm_fderiv_of_mem_innerSupportArgmax`,
  `Convex.subsingleton_innerSupportArgmax_of_differentiableAt`,
  `Convex.measure_singularNormals_eq_zero`, `Convex.ae_subsingleton_innerSupportArgmax`,
  `Convex.measure_singularMinNormals_eq_zero`, `Convex.ae_subsingleton_innerSupportArgmin`,
  `ConvexBody.measure_singularNormals_eq_zero`, `ConvexBody.ae_subsingleton_supportFace_toDual`.
- `Convex.isolatedPointsWithin`, `Convex.countable_isolatedPointsWithin`,
  `Convex.isCompact_diff_finite_isolatedPointsWithin`,
  `Convex.ae_subsingleton_innerSupportArgmin_exhaust`.
- `ConvexBody.singularNormals_closedBall_zero_euclideanFinTwo`,
  `Convex.mem_singularNormals_unitBox_euclideanFinTwo`.

## References

* Jiyoung Choi, Jiawang Nie, Xindong Tang, Suhan Zhong, *Generalized Nash equilibrium problems
  with quasi-linear constraints*, arXiv:2405.03926 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Convex

section BasicDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional supremum `h_S(v) = sup { ⟪v, x⟫ | x ∈ S }` of a subset `S` in a real inner
product space `E`. -/
noncomputable def innerSupportSetFun (S : Set E) (v : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪v, x⟫) '' S)

/-- Definitional unfolding of `Convex.innerSupportSetFun`. -/
theorem innerSupportSetFun_def (S : Set E) (v : E) :
    innerSupportSetFun S v = sSup ((fun x : E ↦ ⟪v, x⟫) '' S) := by rfl

/-- The maximizing face `{x ∈ S | ⟪v, x⟫ = innerSupportSetFun S v}` of `S` along direction `v`. -/
def innerSupportArgmax (S : Set E) (v : E) : Set E :=
  {x ∈ S | ⟪v, x⟫ = innerSupportSetFun S v}

/-- Definitional unfolding of `Convex.innerSupportArgmax`. -/
theorem innerSupportArgmax_def (S : Set E) (v : E) :
    innerSupportArgmax S v = {x ∈ S | ⟪v, x⟫ = innerSupportSetFun S v} := by rfl

/-- Membership criterion for `Convex.innerSupportArgmax`. -/
@[simp, grind =]
theorem mem_innerSupportArgmax_iff {S : Set E} {v x : E} :
    x ∈ innerSupportArgmax S v ↔ x ∈ S ∧ ⟪v, x⟫ = innerSupportSetFun S v := by rfl

/-- The minimizing face `{x ∈ S | ⟪v, x⟫ = sInf ((fun y ↦ ⟪v, y⟫) '' S)}` of `S` along `v`. -/
def innerSupportArgmin (S : Set E) (v : E) : Set E :=
  {x ∈ S | ⟪v, x⟫ = sInf ((fun y : E ↦ ⟪v, y⟫) '' S)}

/-- Definitional unfolding of `Convex.innerSupportArgmin`. -/
theorem innerSupportArgmin_def (S : Set E) (v : E) :
    innerSupportArgmin S v = {x ∈ S | ⟪v, x⟫ = sInf ((fun y : E ↦ ⟪v, y⟫) '' S)} := by rfl

/-- Membership criterion for `Convex.innerSupportArgmin`. -/
@[simp, grind =]
theorem mem_innerSupportArgmin_iff {S : Set E} {v x : E} :
    x ∈ innerSupportArgmin S v ↔ x ∈ S ∧ ⟪v, x⟫ = sInf ((fun y : E ↦ ⟪v, y⟫) '' S) := by rfl

/-- The set of singular normal vectors of `S` for maximization: directions `v` where
`innerSupportArgmax S v` is not a subsingleton (contains at least two distinct maximizers). -/
def singularNormals (S : Set E) : Set E :=
  {v : E | ¬ (innerSupportArgmax S v).Subsingleton}

/-- Definitional unfolding of `Convex.singularNormals`. -/
theorem singularNormals_def (S : Set E) :
    singularNormals S = {v : E | ¬ (innerSupportArgmax S v).Subsingleton} := by rfl

/-- Membership criterion for `Convex.singularNormals`. -/
@[simp, grind =]
theorem mem_singularNormals_iff {S : Set E} {v : E} :
    v ∈ singularNormals S ↔ ¬ (innerSupportArgmax S v).Subsingleton := by rfl

/-- The set of singular normal vectors of `S` for minimization: directions `v` where
`innerSupportArgmin S v` is not a subsingleton. -/
def singularMinNormals (S : Set E) : Set E :=
  {v : E | ¬ (innerSupportArgmin S v).Subsingleton}

/-- Definitional unfolding of `Convex.singularMinNormals`. -/
theorem singularMinNormals_def (S : Set E) :
    singularMinNormals S = {v : E | ¬ (innerSupportArgmin S v).Subsingleton} := by rfl

/-- Membership criterion for `Convex.singularMinNormals`. -/
@[simp, grind =]
theorem mem_singularMinNormals_iff {S : Set E} {v : E} :
    v ∈ singularMinNormals S ↔ ¬ (innerSupportArgmin S v).Subsingleton := by rfl

private lemma continuous_inner_const_left (v : E) : Continuous (fun x : E ↦ ⟪v, x⟫) :=
  Continuous.inner (𝕜 := ℝ) continuous_const continuous_id

private lemma bddAbove_inner_image {S : Set E} (hS : IsCompact S) (v : E) :
    BddAbove ((fun x : E ↦ ⟪v, x⟫) '' S) :=
  (hS.image (continuous_inner_const_left v)).bddAbove

private lemma bddBelow_inner_image {S : Set E} (hS : IsCompact S) (v : E) :
    BddBelow ((fun x : E ↦ ⟪v, x⟫) '' S) :=
  (hS.image (continuous_inner_const_left v)).bddBelow

/-- Every point `x ∈ S` of a compact set satisfies `⟪v, x⟫ ≤ innerSupportSetFun S v`. -/
theorem inner_le_innerSupportSetFun {S : Set E} (hS : IsCompact S) (v : E) {x : E} (hx : x ∈ S) :
    ⟪v, x⟫ ≤ innerSupportSetFun S v :=
  le_csSup (bddAbove_inner_image hS v) ⟨x, hx, rfl⟩

/-- For a nonempty compact set `S`, `innerSupportArgmax S v` is nonempty. -/
theorem exists_mem_innerSupportArgmax {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (v : E) : ∃ x, x ∈ innerSupportArgmax S v := by
  obtain ⟨x, hx, hmax⟩ :=
    hS_cpt.exists_isMaxOn hS_ne (continuous_inner_const_left v).continuousOn
  refine ⟨x, hx, le_antisymm (inner_le_innerSupportSetFun hS_cpt v hx) ?_⟩
  exact csSup_le (hS_ne.image _) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmax hy

/-- For a nonempty compact set `S`, `innerSupportArgmin S v` is nonempty. -/
theorem exists_mem_innerSupportArgmin {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (v : E) : ∃ x, x ∈ innerSupportArgmin S v := by
  obtain ⟨x, hx, hmin⟩ :=
    hS_cpt.exists_isMinOn hS_ne (continuous_inner_const_left v).continuousOn
  refine ⟨x, hx, le_antisymm ?_ (csInf_le (bddBelow_inner_image hS_cpt v) ⟨x, hx, rfl⟩)⟩
  exact le_csInf (hS_ne.image _) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmin hy

/-- Relation between minimizing along `v` and maximizing along `-v`:
`innerSupportArgmin S v = innerSupportArgmax S (-v)`. -/
theorem innerSupportArgmin_eq_innerSupportArgmax_neg {S : Set E} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) (v : E) :
    innerSupportArgmin S v = innerSupportArgmax S (-v) := by
  have hb_neg : BddAbove ((fun y : E ↦ ⟪-v, y⟫) '' S) := bddAbove_inner_image hS_cpt (-v)
  have hb_inf : BddBelow ((fun y : E ↦ ⟪v, y⟫) '' S) := bddBelow_inner_image hS_cpt v
  have hsup : innerSupportSetFun S (-v) = - sInf ((fun y : E ↦ ⟪v, y⟫) '' S) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle := csInf_le hb_inf ⟨x, hx, rfl⟩
      dsimp only
      rw [inner_neg_left]
      linarith
    · rw [neg_le]
      refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle : ⟪-v, x⟫ ≤ innerSupportSetFun S (-v) := inner_le_innerSupportSetFun hS_cpt (-v) hx
      rw [inner_neg_left] at hle
      linarith
  ext x
  simp only [mem_innerSupportArgmin_iff, mem_innerSupportArgmax_iff, inner_neg_left, hsup, neg_inj]

/-- For a nonempty compact set `S`, `innerSupportSetFun S` is convex on `E`. -/
theorem convexOn_innerSupportSetFun {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) :
    ConvexOn ℝ univ (innerSupportSetFun S) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb _ ↦ csSup_le (hS_ne.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (inner_le_innerSupportSetFun hS_cpt v hx) ha)
    (mul_le_mul_of_nonneg_left (inner_le_innerSupportSetFun hS_cpt w hx) hb)

/-- For a nonempty compact set `S`, `innerSupportSetFun S` is Lipschitz with constant
`sSup ((‖·‖) '' S)`. -/
theorem lipschitzWith_innerSupportSetFun {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) :
    ∃ C : NNReal, LipschitzWith C (innerSupportSetFun S) := by
  have hnorm_bdd : BddAbove ((‖·‖) '' S) := (hS_cpt.image continuous_norm).bddAbove
  let R : ℝ := sSup ((‖·‖) '' S)
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact (norm_nonneg x₀).trans (le_csSup hnorm_bdd ⟨x₀, hx₀, rfl⟩)
  refine ⟨Real.toNNReal R, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  have hstep : ∀ a b : E, innerSupportSetFun S a - innerSupportSetFun S b ≤ R * ‖a - b‖ := by
    intro a b
    rw [sub_le_iff_le_add']
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [show ⟪a, x⟫ = ⟪b, x⟫ + ⟪a - b, x⟫ by rw [inner_sub_left]; ring]
    refine add_le_add (inner_le_innerSupportSetFun hS_cpt b hx) ?_
    calc ⟪a - b, x⟫ ≤ |⟪a - b, x⟫| := le_abs_self _
      _ ≤ ‖a - b‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖a - b‖ * R := mul_le_mul_of_nonneg_left (le_csSup hnorm_bdd ⟨x, hx, rfl⟩) (norm_nonneg _)
      _ = R * ‖a - b‖ := mul_comm _ _
  rw [Real.dist_eq, Real.coe_toNNReal R hR_nonneg, dist_eq_norm, abs_sub_le_iff]
  exact ⟨hstep v w, by rw [norm_sub_rev]; exact hstep w v⟩

end BasicDefinitions

section DerivativeAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Regular normal characterization**: if `S` is compact and `innerSupportSetFun S` is
differentiable at `v`, then every maximizer `x ∈ innerSupportArgmax S v` equals
`(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (innerSupportSetFun S) v)`. -/
theorem eq_toDual_symm_fderiv_of_mem_innerSupportArgmax {S : Set E} (hS_cpt : IsCompact S)
    {v x : E} (hd : DifferentiableAt ℝ (innerSupportSetFun S) v) (hx : x ∈ innerSupportArgmax S v) :
    x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (innerSupportSetFun S) v) := by
  let L : StrongDual ℝ E := fderiv ℝ (innerSupportSetFun S) v
  have hle_slope : ∀ u : E, ⟪u, x⟫ ≤ L u := by
    intro u
    let φ : ℝ → E := fun t ↦ v + t • u
    have hφ : HasDerivAt φ u 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ v + t • u) ((0 : E) + (1 : ℝ) • u) 0 :=
        (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      simpa only [zero_add, one_smul] using h0
    have hcomp : HasDerivAt ((innerSupportSetFun S) ∘ φ) (L u) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hφ (by simp [φ])
    have htend : Tendsto (slope (fun t ↦ innerSupportSetFun S (φ t)) 0) (𝓝[>] (0 : ℝ))
        (𝓝 (L u)) :=
      (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
    have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ⟪u, x⟫ ≤ slope (fun s ↦ innerSupportSetFun S (φ s)) 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
      rw [slope_def_field, sub_zero]
      have h0 : innerSupportSetFun S (φ 0) = ⟪v, x⟫ := by simp [φ, hx.2]
      have hge : ⟪φ t, x⟫ ≤ innerSupportSetFun S (φ t) :=
        inner_le_innerSupportSetFun hS_cpt (φ t) hx.1
      have hcalc : ⟪φ t, x⟫ - ⟪v, x⟫ = t * ⟪u, x⟫ := by
        simp only [φ, inner_add_left, real_inner_smul_left]; ring
      rw [h0, le_div_iff₀ ht, mul_comm]
      linarith
    exact ge_of_tendsto htend hevent
  have hL : L = InnerProductSpace.toDual ℝ E x := by
    ext u
    have h1 := hle_slope u
    have h2 := hle_slope (-u)
    rw [map_neg, inner_neg_left] at h2
    simp only [InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm]
    linarith
  simp only [L] at hL
  rw [hL, LinearIsometryEquiv.symm_apply_apply]

/-- At any differentiability point `v` of `innerSupportSetFun S` (for compact `S`), the maximizing
face `innerSupportArgmax S v` is a subsingleton. -/
theorem subsingleton_innerSupportArgmax_of_differentiableAt {S : Set E} (hS_cpt : IsCompact S)
    {v : E} (hd : DifferentiableAt ℝ (innerSupportSetFun S) v) :
    (innerSupportArgmax S v).Subsingleton := by
  intro x hx y hy
  rw [eq_toDual_symm_fderiv_of_mem_innerSupportArgmax hS_cpt hd hx,
    eq_toDual_symm_fderiv_of_mem_innerSupportArgmax hS_cpt hd hy]

/-- At any differentiability point `v` of `fun w ↦ innerSupportSetFun S (-w)` (for nonempty
compact `S`), the minimizing face `innerSupportArgmin S v` is a subsingleton. -/
theorem subsingleton_innerSupportArgmin_of_differentiableAt {S : Set E} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) {v : E}
    (hd : DifferentiableAt ℝ (fun w : E ↦ innerSupportSetFun S (-w)) v) :
    (innerSupportArgmin S v).Subsingleton := by
  have hd_neg : DifferentiableAt ℝ (innerSupportSetFun S) (-v) := by
    have heq : innerSupportSetFun S = (fun w ↦ innerSupportSetFun S (-w)) ∘ Neg.neg := by
      ext w; simp
    rw [heq]
    have hd' : DifferentiableAt ℝ (fun w : E ↦ innerSupportSetFun S (-w)) (-(-v)) := by
      simpa only [neg_neg] using hd
    exact hd'.comp (-v) differentiableAt_id.neg
  rw [innerSupportArgmin_eq_innerSupportArgmax_neg hS_cpt hS_ne v]
  exact subsingleton_innerSupportArgmax_of_differentiableAt hS_cpt hd_neg

end DerivativeAndMeasure

section HaarMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Schneider's singular-normal theorem**: for any nonempty compact subset `S ⊆ E` of a
finite-dimensional real inner product space, `innerSupportArgmax S v` is a subsingleton for
`μ`-almost every `v : E`. -/
theorem ae_subsingleton_innerSupportArgmax {S : Set E} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) : ∀ᵐ v ∂μ, (innerSupportArgmax S v).Subsingleton := by
  obtain ⟨C, hlip⟩ := lipschitzWith_innerSupportSetFun hS_cpt hS_ne
  filter_upwards [hlip.ae_differentiableAt (μ := μ)] with v hv
  exact subsingleton_innerSupportArgmax_of_differentiableAt hS_cpt hv

/-- The set of singular normal vectors `Convex.singularNormals S` of any nonempty compact subset
`S ⊆ E` has Haar measure zero. -/
theorem measure_singularNormals_eq_zero {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) :
    μ (singularNormals S) = 0 :=
  ae_iff.mp (ae_subsingleton_innerSupportArgmax μ hS_cpt hS_ne)

/-- For any nonempty compact subset `S ⊆ E` of a finite-dimensional real inner product space,
`innerSupportArgmin S v` is a subsingleton for `μ`-almost every `v : E`. -/
theorem ae_subsingleton_innerSupportArgmin {S : Set E} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) : ∀ᵐ v ∂μ, (innerSupportArgmin S v).Subsingleton := by
  obtain ⟨C, hlip⟩ := lipschitzWith_innerSupportSetFun hS_cpt hS_ne
  have hlip_neg : LipschitzWith C (fun w : E ↦ innerSupportSetFun S (-w)) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    simpa only [dist_neg_neg] using hlip.dist_le_mul (-v) (-w)
  filter_upwards [hlip_neg.ae_differentiableAt (μ := μ)] with v hv
  exact subsingleton_innerSupportArgmin_of_differentiableAt hS_cpt hS_ne hv

/-- The set of singular minimizing normal vectors `Convex.singularMinNormals S` of any nonempty
compact subset `S ⊆ E` has Haar measure zero. -/
theorem measure_singularMinNormals_eq_zero {S : Set E} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) : μ (singularMinNormals S) = 0 :=
  ae_iff.mp (ae_subsingleton_innerSupportArgmin μ hS_cpt hS_ne)

end HaarMeasure

section Exhaustion

/-- The set of points in `Z` that are isolated within `Z`. -/
def isolatedPointsWithin {F : Type*} [TopologicalSpace F] (Z : Set F) : Set F :=
  {x ∈ Z | ∃ U : Set F, IsOpen U ∧ U ∩ Z = {x}}

/-- Definitional unfolding of `Convex.isolatedPointsWithin`. -/
theorem isolatedPointsWithin_def {F : Type*} [TopologicalSpace F] (Z : Set F) :
    isolatedPointsWithin Z = {x ∈ Z | ∃ U : Set F, IsOpen U ∧ U ∩ Z = {x}} := by rfl

/-- Membership criterion for `Convex.isolatedPointsWithin`. -/
@[simp, grind =]
theorem mem_isolatedPointsWithin_iff {F : Type*} [TopologicalSpace F] {Z : Set F} {x : F} :
    x ∈ isolatedPointsWithin Z ↔ x ∈ Z ∧ ∃ U : Set F, IsOpen U ∧ U ∩ Z = {x} := by rfl

/-- In a second-countable topological space, every subset `Z` has at most countably many isolated
points. -/
theorem countable_isolatedPointsWithin {F : Type*} [TopologicalSpace F] [SecondCountableTopology F]
    (Z : Set F) : (isolatedPointsWithin Z).Countable := by
  classical
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis F
  have hsub : isolatedPointsWithin Z ⊆
      ⋃ b ∈ {b ∈ B | (b ∩ Z).Subsingleton}, b ∩ Z := by
    intro x ⟨hxZ, U, hU_open, hU_eq⟩
    have hxU : x ∈ U := by
      have hx1 : x ∈ ({x} : Set F) := rfl
      rw [← hU_eq] at hx1
      exact hx1.1
    obtain ⟨b, hbB, hxb, hbU⟩ := hB_basis.isOpen_iff.mp hU_open x hxU
    have hbz_sub : (b ∩ Z).Subsingleton := by
      intro y hy z hz
      have hyU : y ∈ ({x} : Set F) := hU_eq ▸ ⟨hbU hy.1, hy.2⟩
      have hzU : z ∈ ({x} : Set F) := hU_eq ▸ ⟨hbU hz.1, hz.2⟩
      rw [mem_singleton_iff.mp hyU, mem_singleton_iff.mp hzU]
    exact mem_iUnion₂.mpr ⟨b, ⟨hbB, hbz_sub⟩, ⟨hxb, hxZ⟩⟩
  refine Set.Countable.mono hsub ?_
  exact (hB_count.mono fun _ h ↦ (Set.mem_sep_iff.mp h).1).biUnion
    fun _ h ↦ (Set.mem_sep_iff.mp h).2.countable

/-- Removing a finite set `F₀` of isolated points of `Z` from a compact subset `Z ∩ K` preserves
compactness. -/
theorem isCompact_diff_finite_isolatedPointsWithin {F : Type*} [TopologicalSpace F]
    {Z K : Set F} (hZ_closed : IsClosed Z) (hK_cpt : IsCompact K) {F₀ : Finset F}
    (hF₀ : (F₀ : Set F) ⊆ isolatedPointsWithin Z) :
    IsCompact ((Z ∩ K) \ (F₀ : Set F)) := by
  classical
  have hdiff_closed : ∀ S : Finset F, (S : Set F) ⊆ isolatedPointsWithin Z →
      IsClosed (Z \ (S : Set F)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hZ_closed
    | @insert a S ha ih =>
      intro hSub
      have hS_closed : IsClosed (Z \ (S : Set F)) :=
        ih fun y hy ↦ hSub (Finset.coe_subset.mpr (Finset.subset_insert a S) hy)
      obtain ⟨-, U, hU_open, hU_eq⟩ := hSub (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
      have heq : Z \ ((insert a S : Finset F) : Set F) = (Z \ (S : Set F)) ∩ Uᶜ := by
        ext y
        simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, not_or, Set.mem_inter_iff,
          Set.mem_compl_iff]
        constructor
        · rintro ⟨hyZ, hya, hyS⟩
          refine ⟨⟨hyZ, hyS⟩, fun hyU ↦ ?_⟩
          have hy1 : y ∈ ({a} : Set F) := hU_eq ▸ ⟨hyU, hyZ⟩
          exact hya (mem_singleton_iff.mp hy1)
        · rintro ⟨⟨hyZ, hyS⟩, hyUc⟩
          refine ⟨hyZ, ⟨fun hya ↦ ?_, hyS⟩⟩
          apply hyUc
          have ha1 : a ∈ ({a} : Set F) := rfl
          rw [← hU_eq] at ha1
          exact hya ▸ ha1.1
      rw [heq]
      exact hS_closed.inter hU_open.isClosed_compl
  have heq : (Z ∩ K) \ (F₀ : Set F) = (Z \ (F₀ : Set F)) ∩ K := by
    ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [heq]
  exact hK_cpt.inter_left (hdiff_closed F₀ hF₀)

/-- **Countable isolated-point exhaustion**: for a closed set `Z` in a second-countable space `F`,
a compact family `B : ℕ → Set F`, a continuous map `φ : F → E` into a finite-dimensional real inner
product space `E`, and any Haar measure `μ`, for `μ`-almost every `v : E`, `innerSupportArgmin` on
`φ '' ((Z ∩ B R) \ F₀)` is a subsingleton for every `R : ℕ` and every finite subset `F₀` of
isolated points of `Z`. -/
theorem ae_subsingleton_innerSupportArgmin_exhaust {F E : Type*} [TopologicalSpace F]
    [SecondCountableTopology F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {Z : Set F} (hZ_closed : IsClosed Z) {B : ℕ → Set F}
    (hB_cpt : ∀ R : ℕ, IsCompact (B R)) (φ : F → E) (hφ : Continuous φ) :
    ∀ᵐ v ∂μ, ∀ (R : ℕ) (F₀ : Finset F), (F₀ : Set F) ⊆ isolatedPointsWithin Z →
      (φ '' ((Z ∩ B R) \ (F₀ : Set F))).Nonempty →
        (innerSupportArgmin (φ '' ((Z ∩ B R) \ (F₀ : Set F))) v).Subsingleton := by
  let Iso : Set F := isolatedPointsWithin Z
  have hIso_count : Countable Iso := (countable_isolatedPointsWithin Z).to_subtype
  let subSet := Finset Iso
  let mapIso : subSet → {F₀ : Finset F // (F₀ : Set F) ⊆ Iso} := fun S ↦
    ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact y.property⟩
  have hmap_surj : Function.Surjective mapIso := by
    rintro ⟨F₀, hF₀⟩
    let emb : {x // x ∈ F₀} ↪ Iso :=
      ⟨fun x ↦ ⟨x.val, hF₀ (Finset.mem_coe.mpr x.property)⟩, fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : Iso → F) h)⟩
    refine ⟨F₀.attach.map emb, Subtype.ext ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
      exact z.property
    · intro hx
      refine Finset.mem_map.mpr ⟨emb ⟨x, hx⟩, ?_, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  have hae : ∀ p : ℕ × subSet, ∀ᵐ v ∂μ,
      (φ '' ((Z ∩ B p.1) \ ((mapIso p.2).val : Set F))).Nonempty →
        (innerSupportArgmin (φ '' ((Z ∩ B p.1) \ ((mapIso p.2).val : Set F))) v).Subsingleton := by
    rintro ⟨R, S⟩
    by_cases hne : (φ '' ((Z ∩ B R) \ ((mapIso S).val : Set F))).Nonempty
    · have hcpt : IsCompact (φ '' ((Z ∩ B R) \ ((mapIso S).val : Set F))) :=
        (isCompact_diff_finite_isolatedPointsWithin hZ_closed (hB_cpt R)
            (mapIso S).property).image hφ
      exact (ae_subsingleton_innerSupportArgmin μ hcpt hne).mono fun v hv _ ↦ hv
    · exact Filter.Eventually.of_forall fun v hne' ↦ False.elim (hne hne')
  filter_upwards [ae_all_iff.mpr hae] with v hv R F₀ hF₀ hne
  obtain ⟨S, hS⟩ := hmap_surj ⟨F₀, hF₀⟩
  have hF₀_eq : (mapIso S).val = F₀ := congrArg Subtype.val hS
  rw [← hF₀_eq] at hne ⊢
  exact hv (R, S) hne

end Exhaustion

end Convex

namespace ConvexBody

section SingularNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The set of singular normal vectors of a convex body `K`: directions `v : E` whose supporting
face `K.supportFace (InnerProductSpace.toDual ℝ E v)` has at least two distinct points. -/
def singularNormals (K : ConvexBody E) : Set E :=
  {v : E | ¬ (K.supportFace (InnerProductSpace.toDual ℝ E v)).Subsingleton}

/-- Definitional unfolding of `ConvexBody.singularNormals`. -/
theorem singularNormals_def (K : ConvexBody E) :
    K.singularNormals = {v : E | ¬ (K.supportFace (InnerProductSpace.toDual ℝ E v)).Subsingleton} :=
  by rfl

/-- Membership criterion for `ConvexBody.singularNormals`. -/
@[simp, grind =]
theorem mem_singularNormals_iff {K : ConvexBody E} {v : E} :
    v ∈ K.singularNormals ↔ ¬ (K.supportFace (InnerProductSpace.toDual ℝ E v)).Subsingleton := by
  rfl

/-- Equivalence between `K.supportFace (toDual ℝ E v)` and `Convex.innerSupportArgmax K v`. -/
theorem supportFace_toDual_eq_innerSupportArgmax (K : ConvexBody E) (v : E) :
    K.supportFace (InnerProductSpace.toDual ℝ E v) = Convex.innerSupportArgmax (K : Set E) v := by
  have hfun : K.supportFun (InnerProductSpace.toDual ℝ E v) =
      Convex.innerSupportSetFun (K : Set E) v := by
    rw [supportFun_def, Convex.innerSupportSetFun_def]
    congr 1
  ext x
  simp only [mem_supportFace, SetLike.mem_coe, InnerProductSpace.toDual_apply_apply, hfun,
    Convex.mem_innerSupportArgmax_iff]

/-- Every convex body `K` satisfies `K.singularNormals = Convex.singularNormals (K : Set E)`. -/
theorem singularNormals_eq (K : ConvexBody E) :
    K.singularNormals = Convex.singularNormals (K : Set E) := by
  ext v
  simp only [mem_singularNormals_iff, Convex.mem_singularNormals_iff,
    supportFace_toDual_eq_innerSupportArgmax]

end SingularNormals

section HaarMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- For every convex body `K` in a finite-dimensional real inner product space,
`K.supportFace (InnerProductSpace.toDual ℝ E v)` is a subsingleton for `μ`-almost every `v`. -/
theorem ae_subsingleton_supportFace_toDual (K : ConvexBody E) :
    ∀ᵐ v ∂μ, (K.supportFace (InnerProductSpace.toDual ℝ E v)).Subsingleton := by
  simpa only [supportFace_toDual_eq_innerSupportArgmax] using
    Convex.ae_subsingleton_innerSupportArgmax μ K.isCompact K.nonempty

/-- **Schneider's theorem for convex bodies**: `K.singularNormals` has Haar measure zero. -/
theorem measure_singularNormals_eq_zero (K : ConvexBody E) :
    μ K.singularNormals = 0 := by
  rw [singularNormals_eq]
  exact Convex.measure_singularNormals_eq_zero μ K.isCompact K.nonempty

end HaarMeasure

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the closed unit ball `closedBall 0 1` has
only `0` as a singular normal vector (`singularNormals = {0}`). -/
theorem singularNormals_closedBall_zero_euclideanFinTwo :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).singularNormals = {0} := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  ext v
  simp only [mem_singularNormals_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_contra hv0
    apply hv
    intro x hx y hy
    rw [mem_supportFace] at hx hy
    have hx_mem : x ∈ K := hx.1
    have hy_mem : y ∈ K := hy.1
    have hnorm_v : ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v‖ = ‖v‖ := by simp
    have hx_eq : ⟪v, x⟫ = ‖v‖ := by
      have h1 := hx.2
      rw [supportFun_closedBall, map_zero, zero_add, one_mul, hnorm_v] at h1
      simpa only [InnerProductSpace.toDual_apply_apply] using h1
    have hy_eq : ⟪v, y⟫ = ‖v‖ := by
      have h1 := hy.2
      rw [supportFun_closedBall, map_zero, zero_add, one_mul, hnorm_v] at h1
      simpa only [InnerProductSpace.toDual_apply_apply] using h1
    have hx_norm : ‖x‖ ≤ 1 := by simpa [K, dist_zero_right] using hx_mem
    have hy_norm : ‖y‖ ≤ 1 := by simpa [K, dist_zero_right] using hy_mem
    have hsol : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 → ⟪v, z⟫ = ‖v‖ →
        z = (‖v‖⁻¹) • v := by
      intro z hz hzv
      have hsq : ‖‖v‖ • z - v‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg v),
          real_inner_smul_left, real_inner_comm v z, hzv]
        have hmul : ‖v‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖z‖, show ‖z‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg z]]
        linarith
      have hzero : ‖‖v‖ • z - v‖ = 0 := by nlinarith [norm_nonneg (‖v‖ • z - v)]
      have hsmul : ‖v‖ • z = v := sub_eq_zero.mp (norm_eq_zero.mp hzero)
      have hv_pos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      calc z = (‖v‖⁻¹ * ‖v‖) • z := by rw [inv_mul_cancel₀ hv_pos, one_smul]
        _ = ‖v‖⁻¹ • (‖v‖ • z) := mul_smul _ _ _
        _ = ‖v‖⁻¹ • v := by rw [hsmul]
    rw [hsol x hx_norm hx_eq, hsol y hy_norm hy_eq]
  · rintro rfl hsub
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hp_mem : e0 ∈ K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) :=
      mem_supportFace.mpr ⟨by simp [K, dist_zero_right, he0_norm], by simp⟩
    have hm_mem : (-e0) ∈ K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) :=
      mem_supportFace.mpr ⟨by simp [K, dist_zero_right, norm_neg, he0_norm], by simp⟩
    have heq := hsub hp_mem hm_mem
    have h0 : (e0 0 : ℝ) = (-e0) 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [e0] at h0
    norm_num at h0

end Witnesses

end ConvexBody

namespace Convex

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the axis vector `(1, 0)` is a singular normal
of the unit box `[-1, 1]^2`, supporting both `(1, 1)` and `(1, -1)`. -/
theorem mem_singularNormals_unitBox_euclideanFinTwo :
    let box : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ singularNormals box := by
  intro box hsub
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hp₁ : p₁ ∈ box := fun i ↦ by fin_cases i <;> simp [p₁]
  have hp₂ : p₂ ∈ box := fun i ↦ by fin_cases i <;> simp [p₂]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪v, x⟫ = x 0 := fun x ↦ by
    simp [v, EuclideanSpace.inner_single_left]
  have hsup : innerSupportSetFun box v = 1 := by
    refine le_antisymm (csSup_le ⟨1, p₁, hp₁, by simp [hinner, p₁]⟩ ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hinner]
      exact (hx 0).2
    · refine le_csSup ⟨1, ?_⟩ ⟨p₁, hp₁, by simp [hinner, p₁]⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hinner]
      exact (hx 0).2
  have hm₁ : p₁ ∈ innerSupportArgmax box v := ⟨hp₁, by simp [hinner, p₁, hsup]⟩
  have hm₂ : p₂ ∈ innerSupportArgmax box v := ⟨hp₂, by simp [hinner, p₂, hsup]⟩
  have heq := hsub hm₁ hm₂
  have h1 : p₁ 1 = p₂ 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
  simp [p₁, p₂] at h1
  norm_num at h1

end Convex
