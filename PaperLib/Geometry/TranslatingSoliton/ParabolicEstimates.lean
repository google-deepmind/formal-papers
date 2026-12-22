module

public import PaperLib.Geometry.TranslatingSoliton.Entropy
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Geometry.GeometricFlow.GraphicalMCFCurvature
import PaperLib.Geometry.GeometricFlow.GraphicalMCFGradient

/-!
# Parabolic Estimates and Small-Entropy Blowdown for Graphical Mean Curvature Flow

Foundational shrinker-cylinder geometry, pure-standard-axioms base-case and sharpness theorems for
graphical mean curvature flow, pure-standard-axioms Evans–Spruck gradient and Ecker–Huisken
curvature estimates, the published small-entropy blowdown `megatheorem`, and pure-standard-axioms
bounded-gradient Bernstein rigidity for entire graphical translating solitons
(`namespace TranslatingSoliton`):

1. **Shrinker cylinder normal-graph geometry (standard Lean axioms)**: the round shrinking cylinder
   `shrinkerCylinder2D v = {p ∈ ℝ³ | ‖p - ⟪p, v⟫_ℝ • v‖² = 2}` along a unit axis `v`, its outward
   unit normal `shrinkerCylinder2DNormal v p`, coincidence along `e₃` with
   `MeasureTheory.standardShrinkerCylinder 2 1`, normal-graph convergence
   `IsNormalGraphConvergingToCylinder2D`, and global affine rigidity
   `isAffineGraphFun_of_graphSecondFFNormSq_eq_zero` from vanishing second fundamental form.
2. **Base-case and sharpness theorems for graphical MCF (standard Lean axioms)**: stationary affine
   solutions (`stationaryAffineFlow_isGraphicalMCFOn`,
   `evans_spruck_gradient_bound_stationaryAffine`,
   `ecker_huisken_curvature_bound_stationaryAffine`), the exact shrinking-sphere upper hemisphere
   solution `shrinkingSphereCap n r₀` proving that the area-element factor `V⁴` in the
   Ecker–Huisken curvature estimate cannot be replaced by `‖∇ w‖⁴`
   (`exists_shrinkingSphereCap_isGraphicalMCFOn_violating_grad4_bound`), and an oscillatory
   counterexample showing the graphical MCF PDE hypothesis is essential in the Evans–Spruck
   gradient estimate (`not_evans_spruck_without_mcf_pde`).
3. **Published blowdown `megatheorem` and proved parabolic estimates**:
   - `ilmanen_white_brendle_small_entropy_blowdown_2d` (published `megatheorem`: Huisken 1990;
     Ilmanen 1994; White 2003, 2005; Colding–Minicozzi 2012; Brendle 2016, Thm. 1.1).
   - `evans_spruck_graphical_mcf_gradient_estimate` (Evans–Spruck 1992, Cor. 5.3; proved under
     standard Lean axioms in `PaperLib.Geometry.GeometricFlow.GraphicalMCFGradient`).
   - `ecker_huisken_graphical_mcf_curvature_estimate` (Ecker–Huisken 1991, Cor. 3.2(ii); proved
     under standard Lean axioms in `PaperLib.Geometry.GeometricFlow.GraphicalMCFCurvature`).
4. **Bounded-gradient entire translator rigidity (standard Lean axioms)**: every entire graphical
   translating soliton with globally bounded gradient is an affine hyperplane
   (`isAffineGraphFun_of_entire_bounded_gradient_translator`).

## Main declarations
- `TranslatingSoliton.shrinkerCylinder2D`, `TranslatingSoliton.shrinkerCylinder2DNormal`,
  `TranslatingSoliton.norm_shrinkerCylinder2DNormal`,
  `TranslatingSoliton.inner_shrinkerCylinder2DNormal_axis`,
  `TranslatingSoliton.shrinkerCylinder2D_e3_eq`,
  `TranslatingSoliton.IsNormalGraphConvergingToCylinder2D`,
  `TranslatingSoliton.isNormalGraphConvergingToCylinder2D_const`.
- `TranslatingSoliton.isAffineGraphFun_of_graphSecondFFNormSq_eq_zero`,
  `TranslatingSoliton.stationaryAffineFlow_isGraphicalMCFOn`,
  `TranslatingSoliton.evans_spruck_gradient_bound_stationaryAffine`,
  `TranslatingSoliton.ecker_huisken_curvature_bound_stationaryAffine`.
- `TranslatingSoliton.shrinkingSphereCap`,
  `TranslatingSoliton.contDiffOn_shrinkingSphereCap`,
  `TranslatingSoliton.gradient_shrinkingSphereCap`,
  `TranslatingSoliton.graphAreaElement_shrinkingSphereCap`,
  `TranslatingSoliton.graphMeanCurvature_shrinkingSphereCap`,
  `TranslatingSoliton.isGraphicalMCFOn_shrinkingSphereCap`,
  `TranslatingSoliton.graphSecondFFNormSq_shrinkingSphereCap_zero`,
  `TranslatingSoliton.exists_shrinkingSphereCap_isGraphicalMCFOn_violating_grad4_bound`,
  `TranslatingSoliton.not_evans_spruck_without_mcf_pde`.
- `TranslatingSoliton.ilmanen_white_brendle_small_entropy_blowdown_2d`,
  `TranslatingSoliton.evans_spruck_graphical_mcf_gradient_estimate`,
  `TranslatingSoliton.ecker_huisken_graphical_mcf_curvature_estimate`.
- `TranslatingSoliton.isAffineGraphFun_of_entire_bounded_gradient_translator`.

## References
- G. Huisken, *Asymptotic behavior for singularities of the mean curvature flow*,
  *J. Differential Geom.* 31 (1990), no. 1, 285–299.
- K. Ecker and G. Huisken, *Interior estimates for hypersurfaces moving by mean curvature*,
  *Invent. Math.* 105 (1991), no. 3, 547–569, Corollary 3.2(ii).
- L. C. Evans and J. Spruck, *Motion of level sets by mean curvature. III*,
  *J. Geom. Anal.* 2 (1992), no. 2, 121–150, Corollary 5.3.
- T. Ilmanen, *Elliptic regularization and partial regularity for motion by mean curvature*,
  *Mem. Amer. Math. Soc.* 520 (1994), Section 7.1.
- B. White, *The nature of singularities in mean curvature flow of mean-convex sets*,
  *J. Amer. Math. Soc.* 16 (2003), no. 1, 123–138.
- B. White, *A local regularity theorem for mean curvature flow*,
  *Ann. of Math.* 161 (2005), no. 3, 1487–1519.
- T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  *Ann. of Math.* 175 (2012), no. 2, 755–833.
- S. Brendle, *Embedded self-similar shrinkers of genus 0*,
  *Ann. of Math.* 183 (2016), no. 2, 715–728, Theorem 1.1.
* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Shrinker cylinder geometry and normal-graph convergence -/

section ShrinkerCylinder2D

/-- Round shrinking cylinder `S¹(√2) × ℝ` in `ℝ³` with axis along `v`, defined as
`{p ∈ ℝ³ | ‖p - ⟪p, v⟫_ℝ • v‖² = 2}`. -/
def shrinkerCylinder2D (v : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p : EuclideanSpace ℝ (Fin 3) | ‖p - ⟪p, v⟫_ℝ • v‖ ^ 2 = 2}

/-- Unfolding identity for `TranslatingSoliton.shrinkerCylinder2D`. -/
theorem shrinkerCylinder2D_def (v : EuclideanSpace ℝ (Fin 3)) :
    shrinkerCylinder2D v = {p : EuclideanSpace ℝ (Fin 3) | ‖p - ⟪p, v⟫_ℝ • v‖ ^ 2 = 2} := by
  rfl

/-- Membership characterization for `TranslatingSoliton.shrinkerCylinder2D`. -/
@[simp, grind =]
theorem mem_shrinkerCylinder2D_iff {v p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ shrinkerCylinder2D v ↔ ‖p - ⟪p, v⟫_ℝ • v‖ ^ 2 = 2 :=
  Iff.rfl

/-- Outward radial unit normal vector `(√2)⁻¹ • (p - ⟪p, v⟫_ℝ • v)` to `shrinkerCylinder2D v`. -/
noncomputable def shrinkerCylinder2DNormal (v p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 2)⁻¹ • (p - ⟪p, v⟫_ℝ • v)

/-- Unfolding identity for `TranslatingSoliton.shrinkerCylinder2DNormal`. -/
theorem shrinkerCylinder2DNormal_def (v : EuclideanSpace ℝ (Fin 3)) :
    shrinkerCylinder2DNormal v = fun p ↦ (Real.sqrt 2)⁻¹ • (p - ⟪p, v⟫_ℝ • v) := by
  rfl

/-- Pointwise evaluation for `TranslatingSoliton.shrinkerCylinder2DNormal`. -/
@[simp, grind =]
theorem shrinkerCylinder2DNormal_apply (v p : EuclideanSpace ℝ (Fin 3)) :
    shrinkerCylinder2DNormal v p = (Real.sqrt 2)⁻¹ • (p - ⟪p, v⟫_ℝ • v) := by
  rfl

/-- At every point `p ∈ shrinkerCylinder2D v`, `shrinkerCylinder2DNormal v p` has unit norm. -/
theorem norm_shrinkerCylinder2DNormal {v p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ shrinkerCylinder2D v) :
    ‖shrinkerCylinder2DNormal v p‖ = 1 := by
  rw [mem_shrinkerCylinder2D_iff] at hp
  have hrad : ‖p - ⟪p, v⟫_ℝ • v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (p - ⟪p, v⟫_ℝ • v)), hp]
  rw [shrinkerCylinder2DNormal_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hrad,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]

/-- When `‖v‖ = 1`, `shrinkerCylinder2DNormal v p` is orthogonal to the cylinder axis `v`. -/
theorem inner_shrinkerCylinder2DNormal_axis {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪shrinkerCylinder2DNormal v p, v⟫_ℝ = 0 := by
  rw [shrinkerCylinder2DNormal_apply, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self, mul_zero]

/-- Along `e₃ = EuclideanSpace.single (Fin.last 2) 1`, `shrinkerCylinder2D` coincides with
`MeasureTheory.standardShrinkerCylinder 2 1`. -/
theorem shrinkerCylinder2D_e3_eq :
    shrinkerCylinder2D (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) =
      MeasureTheory.standardShrinkerCylinder 2 1 := by
  ext p
  rw [mem_shrinkerCylinder2D_iff, MeasureTheory.mem_standardShrinkerCylinder_iff]
  have hinner : ⟪p, (EuclideanSpace.single (Fin.last 2) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))⟫_ℝ = p (Fin.last 2) := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [hinner, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, Fin.last, Nat.cast_one, mul_one]
  change (p 0 - p 2 * 0) ^ 2 + (p 1 - p 2 * 0) ^ 2 + (p 2 - p 2 * 1) ^ 2 = 2 ↔
    (∑ i : Fin 3, if i.val ≤ 1 then p i ^ 2 else 0) = 2
  rw [Fin.sum_univ_three]
  norm_num

/-- Normal-graph `C⁰` convergence on compact balls of a sequence of subsets `S i ⊆ ℝ³` to the
round shrinking cylinder `shrinkerCylinder2D v`. -/
def IsNormalGraphConvergingToCylinder2D (v : EuclideanSpace ℝ (Fin 3))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i ≥ N,
      (∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (shrinkerCylinder2D v ∩ Metric.closedBall 0 R) ∧
        (∀ p ∈ shrinkerCylinder2D v ∩ Metric.closedBall 0 R, |φ p| < ε) ∧
        (∀ p ∈ shrinkerCylinder2D v ∩ Metric.closedBall 0 R,
          p + φ p • shrinkerCylinder2DNormal v p ∈ S i)) ∧
      ∀ q ∈ S i ∩ Metric.closedBall 0 R, |‖q - ⟪q, v⟫_ℝ • v‖ - Real.sqrt 2| < ε

/-- Characterization of `TranslatingSoliton.IsNormalGraphConvergingToCylinder2D`. -/
@[grind =]
theorem isNormalGraphConvergingToCylinder2D_iff {v : EuclideanSpace ℝ (Fin 3)}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 3))} :
    IsNormalGraphConvergingToCylinder2D v S ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ i ≥ N,
          (∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
            ContinuousOn φ (shrinkerCylinder2D v ∩ Metric.closedBall 0 R) ∧
            (∀ p ∈ shrinkerCylinder2D v ∩ Metric.closedBall 0 R, |φ p| < ε) ∧
            (∀ p ∈ shrinkerCylinder2D v ∩ Metric.closedBall 0 R,
              p + φ p • shrinkerCylinder2DNormal v p ∈ S i)) ∧
          ∀ q ∈ S i ∩ Metric.closedBall 0 R, |‖q - ⟪q, v⟫_ℝ • v‖ - Real.sqrt 2| < ε :=
  Iff.rfl

/-- The constant cylinder sequence `i ↦ shrinkerCylinder2D v` satisfies
`IsNormalGraphConvergingToCylinder2D v`. -/
theorem isNormalGraphConvergingToCylinder2D_const (v : EuclideanSpace ℝ (Fin 3)) :
    IsNormalGraphConvergingToCylinder2D v (fun _ ↦ shrinkerCylinder2D v) := by
  intro R _ ε hε
  refine ⟨0, fun _ _ ↦ ⟨⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ by simpa using hε,
    fun p hp ↦ by simpa using hp.1⟩, fun q hq ↦ ?_⟩⟩
  have hrad : ‖q - ⟪q, v⟫_ℝ • v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), mem_shrinkerCylinder2D_iff.mp hq.1]
  simpa [hrad] using hε

end ShrinkerCylinder2D

/-! ### Part 2: Pure-standard-axioms base cases and affine flatness -/

section BaseCases

variable {n : ℕ}

/-- Every `C²` entire graph `u : ℝⁿ → ℝ` whose second fundamental form vanishes identically is an
affine function. -/
theorem isAffineGraphFun_of_graphSecondFFNormSq_eq_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), graphSecondFFNormSq u x = 0) :
    IsAffineGraphFun u := by
  have hf2 : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ u) x = 0 := fun x ↦
    (graphSecondFFNormSq_eq_zero_iff hu.contDiffAt).mp (hA x)
  have hdf1 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiable (by simp)
  have hf1_const : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ u x = fderiv ℝ u 0 := fun x ↦
    is_const_of_fderiv_eq_zero hdf1 hf2 x 0
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - fderiv ℝ u 0 x
  have hdu : Differentiable ℝ u := hu.differentiable (by decide)
  have hdg : Differentiable ℝ g := fun x ↦ (hdu x).sub (fderiv ℝ u 0).differentiableAt
  have hfg0 : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ g x = 0 := fun x ↦ by
    have hsub : HasFDerivAt g (fderiv ℝ u x - fderiv ℝ u 0) x :=
      (hdu x).hasFDerivAt.sub (fderiv ℝ u 0).hasFDerivAt
    rw [hsub.fderiv, hf1_const x, sub_self]
  have hg_const : ∀ x : EuclideanSpace ℝ (Fin n), g x = g 0 := fun x ↦
    is_const_of_fderiv_eq_zero hdg hfg0 x 0
  rw [isAffineGraphFun_iff]
  refine ⟨u 0, ∇ u 0, fun x ↦ ?_⟩
  have hx := hg_const x
  dsimp [g] at hx
  rw [map_zero, sub_zero] at hx
  rw [inner_gradient_left]
  linarith

/-- Every stationary affine height function `w(t, x) = ⟪a, x⟫_ℝ + c` solves the graphical mean
curvature flow `IsGraphicalMCFOn I U w` for all subsets `I ⊆ ℝ` and `U ⊆ ℝⁿ`. -/
theorem stationaryAffineFlow_isGraphicalMCFOn (a : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsGraphicalMCFOn I U (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ ⟪a, x⟫_ℝ + c) := by
  rw [isGraphicalMCFOn_iff]
  refine ⟨⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, subset_univ I, subset_univ U, ?_⟩,
    fun t _ x _ ↦ ?_⟩
  · rw [Set.univ_prod_univ, contDiffOn_univ]
    have heq : Function.uncurry (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ ⟪a, x⟫_ℝ + c) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪a, p.2⟫_ℝ + c := rfl
    rw [heq]
    exact (contDiff_const.inner ℝ contDiff_snd).add contDiff_const
  · have haff : IsAffineGraphFun (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫_ℝ + c) :=
      isAffineGraphFun_iff.mpr ⟨c, a, fun y ↦ add_comm _ _⟩
    rw [deriv_const, haff.graphMeanCurvature_eq_zero x, mul_zero]

private lemma gradient_inner_add_const (a x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪a, y⟫_ℝ + c) x = a := by
  ext i
  rw [gradient_euclidean_apply]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪a, y⟫_ℝ + c)
      (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt.add_const c
  rw [hf.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- Pure-standard-axioms base case of the Evans–Spruck gradient bound on stationary affine
graphical mean curvature flows: if `|⟪a, x⟫_ℝ + c| ≤ M` on `[t₀ - T, t₀] × closedBall x₀ R`
with `R > 0`, `T > 0`, `M ≥ 0`, then `‖∇ (w t₀) x₀‖ ≤ 2 * (1 + M / R) * exp (2 * M² (R⁻² + T⁻¹))`
(in fact `‖a‖ ≤ M / R`). -/
theorem evans_spruck_gradient_bound_stationaryAffine (a x₀ : EuclideanSpace ℝ (Fin n))
    {c t₀ R T M : ℝ} (hR : 0 < R) (hT : 0 < T) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (t₀ - T) t₀, ∀ x ∈ Metric.closedBall x₀ R,
      |(fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin n)) ↦ ⟪a, y⟫_ℝ + c) t x| ≤ M) :
    ‖∇ ((fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin n)) ↦ ⟪a, y⟫_ℝ + c) t₀) x₀‖ ≤
      2 * (1 + M / R) * Real.exp (2 * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) := by
  rw [gradient_inner_add_const]
  have ha_le : ‖a‖ ≤ M / R := by
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero]; exact div_nonneg hM hR.le
    · have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let u : EuclideanSpace ℝ (Fin n) := (R / ‖a‖) • a
      have hnu : ‖u‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hna_pos),
          div_mul_cancel₀ R hna_pos.ne']
      have ht₀ : t₀ ∈ Set.Icc (t₀ - T) t₀ := ⟨by linarith, le_rfl⟩
      have hmem_add : x₀ + u ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnu]
      have hmem_sub : x₀ - u ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnu]
      have h1 : |⟪a, x₀ + u⟫_ℝ + c| ≤ M := hbound t₀ ht₀ (x₀ + u) hmem_add
      have h2 : |⟪a, x₀ - u⟫_ℝ + c| ≤ M := hbound t₀ ht₀ (x₀ - u) hmem_sub
      have hdiff : (⟪a, x₀ + u⟫_ℝ + c) - (⟪a, x₀ - u⟫_ℝ + c) = 2 * R * ‖a‖ := by
        rw [inner_add_right, inner_sub_right]
        have hau : ⟪a, u⟫_ℝ = R * ‖a‖ := by
          dsimp [u]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hna_pos.ne']
        linarith
      have h2Ra : 2 * R * ‖a‖ ≤ 2 * M := by
        have habs : |(⟪a, x₀ + u⟫_ℝ + c) - (⟪a, x₀ - u⟫_ℝ + c)| ≤ 2 * M := by
          calc |(⟪a, x₀ + u⟫_ℝ + c) - (⟪a, x₀ - u⟫_ℝ + c)|
              ≤ |⟪a, x₀ + u⟫_ℝ + c| + |⟪a, x₀ - u⟫_ℝ + c| := abs_sub _ _
            _ ≤ M + M := add_le_add h1 h2
            _ = 2 * M := by ring
        rw [hdiff, abs_of_pos (by positivity)] at habs
        exact habs
      rw [le_div_iff₀ hR]
      linarith
  have hexp_ge : 1 ≤ Real.exp (2 * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) :=
    Real.one_le_exp (by positivity)
  have hpre : M / R ≤ 2 * (1 + M / R) := by
    have hMR : 0 ≤ M / R := div_nonneg hM hR.le
    linarith
  calc ‖a‖ ≤ M / R := ha_le
    _ ≤ 2 * (1 + M / R) := hpre
    _ = 2 * (1 + M / R) * 1 := (mul_one _).symm
    _ ≤ 2 * (1 + M / R) * Real.exp (2 * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) := by gcongr

/-- Pure-standard-axioms base case of the Ecker–Huisken curvature bound: every stationary affine
graphical mean curvature flow has vanishing second fundamental form everywhere. -/
theorem ecker_huisken_curvature_bound_stationaryAffine (a z : EuclideanSpace ℝ (Fin n))
    (c t₀ T : ℝ) :
    graphSecondFFNormSq
      ((fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ ⟪a, x⟫_ℝ + c) (t₀ + T)) z = 0 := by
  have haff : IsAffineGraphFun (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫_ℝ + c) :=
    isAffineGraphFun_iff.mpr ⟨c, a, fun y ↦ add_comm _ _⟩
  exact (graphSecondFFNormSq_eq_zero_iff haff.contDiff.contDiffAt).mpr
    (haff.fderiv_fderiv_eq_zero z)

end BaseCases

/-! ### Part 3: Exact shrinking-sphere graphical MCF and sharpness counterexamples -/

section SharpnessCounterexamples

/-- Exact shrinking-sphere upper hemisphere height function
`w(t, x) = √(r₀² - 2 n t - ‖x‖²)` solving graphical mean curvature flow on
`{(t, x) ∈ ℝ × ℝⁿ | 2 n t + ‖x‖² < r₀²}`. -/
noncomputable def shrinkingSphereCap (n : ℕ) (r₀ : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2)

/-- Unfolding identity for `TranslatingSoliton.shrinkingSphereCap`. -/
theorem shrinkingSphereCap_def (n : ℕ) (r₀ : ℝ) :
    shrinkingSphereCap n r₀ =
      fun t x ↦ Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2) := by
  rfl

/-- Pointwise evaluation for `TranslatingSoliton.shrinkingSphereCap`. -/
@[simp, grind =]
theorem shrinkingSphereCap_apply (n : ℕ) (r₀ : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    shrinkingSphereCap n r₀ t x = Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2) := by
  rfl

private lemma contDiffAt_real_sqrt {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ (∞ : ℕ∞ω) Real.sqrt y := by
  have hrpow : ContDiffAt ℝ (∞ : ℕ∞ω) (fun z : ℝ ↦ z ^ ((1 : ℝ) / 2)) y :=
    contDiffAt_infty.mpr fun m : ℕ ↦ Real.contDiffAt_rpow_const (n := m) (Or.inl hy.ne')
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z _
  exact Real.sqrt_eq_rpow z

/-- Smoothness of `shrinkingSphereCap n r₀` on any product `I' × U'` where
`2 n t + ‖x‖² < r₀²`. -/
theorem contDiffOn_shrinkingSphereCap {n : ℕ} {r₀ : ℝ} {I' : Set ℝ}
    {U' : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : ∀ t ∈ I', ∀ x ∈ U', 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (Function.uncurry (shrinkingSphereCap n r₀)) (I' ×ˢ U') := by
  intro ⟨t, x⟩ ⟨ht, hx⟩
  have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by linarith [hdom t ht x hx]
  have hQ_cd : ContDiff ℝ (∞ : ℕ∞ω)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ r₀ ^ 2 - 2 * (n : ℝ) * p.1 - ‖p.2‖ ^ 2) := by
    have hnorm : ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ ^ 2) := by
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ ^ 2) =
          fun p ↦ ⟪p.2, p.2⟫_ℝ := funext fun p ↦ (real_inner_self_eq_norm_sq p.2).symm
      rw [heq]
      exact contDiff_snd.inner ℝ contDiff_snd
    exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub hnorm
  have hcomp : ContDiffAt ℝ (∞ : ℕ∞ω) (Function.uncurry (shrinkingSphereCap n r₀)) (t, x) := by
    change ContDiffAt ℝ (∞ : ℕ∞ω)
      (Real.sqrt ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        r₀ ^ 2 - 2 * (n : ℝ) * p.1 - ‖p.2‖ ^ 2) (t, x)
    exact (contDiffAt_real_sqrt hQ_pos).comp (t, x) hQ_cd.contDiffAt
  exact hcomp.contDiffWithinAt

private lemma contDiffAt_shrinkingSphereCap_space {n : ℕ} {r₀ t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hdom : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (shrinkingSphereCap n r₀ t) x := by
  have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by linarith
  have hQ_cd : ContDiff ℝ (∞ : ℕ∞ω)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ r₀ ^ 2 - 2 * (n : ℝ) * t - ‖y‖ ^ 2) := by
    have hnorm : ContDiff ℝ (∞ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
          fun y ↦ ⟪y, y⟫_ℝ := funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
      rw [heq]
      exact contDiff_id.inner ℝ contDiff_id
    exact contDiff_const.sub hnorm
  change ContDiffAt ℝ (∞ : ℕ∞ω)
    (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ r₀ ^ 2 - 2 * (n : ℝ) * t - ‖y‖ ^ 2) x
  exact (contDiffAt_real_sqrt hQ_pos).comp x hQ_cd.contDiffAt

private lemma hasFDerivAt_shrinkingSphereCap_space {n : ℕ} {r₀ t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hdom : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    HasFDerivAt (shrinkingSphereCap n r₀ t)
      (-(shrinkingSphereCap n r₀ t x)⁻¹ • innerSL ℝ x) x := by
  have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by linarith
  have hw_pos : 0 < shrinkingSphereCap n r₀ t x := Real.sqrt_pos.mpr hQ_pos
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h1.congr_fderiv ?_
    ext v
    simp [two_mul, real_inner_comm]
  have hQ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r₀ ^ 2 - 2 * (n : ℝ) * t - ‖y‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ x)) x :=
    hnorm.const_sub (r₀ ^ 2 - 2 * (n : ℝ) * t)
  have hsqrt := Real.hasDerivAt_sqrt hQ_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hQ
  change HasFDerivAt (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦
    r₀ ^ 2 - 2 * (n : ℝ) * t - ‖y‖ ^ 2) _ x
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, neg_apply, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, shrinkingSphereCap_apply]
  field_simp [hw_pos.ne']

/-- Exact spatial gradient `∇ (shrinkingSphereCap n r₀ t) x = -(shrinkingSphereCap n r₀ t x)⁻¹ • x`
whenever `2 n t + ‖x‖² < r₀²`. -/
theorem gradient_shrinkingSphereCap {n : ℕ} {r₀ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdom : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    ∇ (shrinkingSphereCap n r₀ t) x = -(shrinkingSphereCap n r₀ t x)⁻¹ • x := by
  ext i
  rw [gradient_euclidean_apply, (hasFDerivAt_shrinkingSphereCap_space hdom).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- Exact area element `v_w(t, x) = √(r₀² - 2 n t) / w(t, x)` for `shrinkingSphereCap n r₀`. -/
theorem graphAreaElement_shrinkingSphereCap {n : ℕ} {r₀ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdom : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    graphAreaElement (shrinkingSphereCap n r₀ t) x =
      Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t) / shrinkingSphereCap n r₀ t x := by
  have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by linarith
  have hw_pos : 0 < shrinkingSphereCap n r₀ t x := Real.sqrt_pos.mpr hQ_pos
  have hw_sq : shrinkingSphereCap n r₀ t x ^ 2 = r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 :=
    Real.sq_sqrt hQ_pos.le
  rw [graphAreaElement_apply, gradient_shrinkingSphereCap hdom, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos (inv_pos.mpr hw_pos), mul_pow, inv_pow]
  have hsum : 1 + (shrinkingSphereCap n r₀ t x ^ 2)⁻¹ * ‖x‖ ^ 2 =
      (r₀ ^ 2 - 2 * (n : ℝ) * t) / shrinkingSphereCap n r₀ t x ^ 2 := by
    field_simp [hw_pos.ne']
    linarith [hw_sq]
  rw [hsum, Real.sqrt_div (by nlinarith [sq_nonneg ‖x‖]), Real.sqrt_sq hw_pos.le]

/-- Exact mean curvature `H_w(t, x) = -n / √(r₀² - 2 n t)` for `shrinkingSphereCap n r₀`. -/
theorem graphMeanCurvature_shrinkingSphereCap {n : ℕ} {r₀ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdom : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    graphMeanCurvature (shrinkingSphereCap n r₀ t) x =
      -(n : ℝ) / Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t) := by
  have hcd2 : ContDiffAt ℝ 2 (shrinkingSphereCap n r₀ t) x :=
    (contDiffAt_shrinkingSphereCap_space hdom).of_le (by simp)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hcd2]
  have hR_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t := by nlinarith [sq_nonneg ‖x‖]
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) * t + ‖y‖ ^ 2 < r₀ ^ 2} :=
    isOpen_lt (continuous_const.add (continuous_norm.pow 2)) continuous_const
  have hU_mem : {y : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) * t + ‖y‖ ^ 2 < r₀ ^ 2} ∈ 𝓝 x :=
    hU_open.mem_nhds hdom
  have hterm (i : Fin n) :
      fderiv ℝ (fun y ↦ (∇ (shrinkingSphereCap n r₀ t) y) i /
        graphAreaElement (shrinkingSphereCap n r₀ t) y) x (EuclideanSpace.single i 1) =
      -(Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t))⁻¹ := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (-(Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t))⁻¹) • EuclideanSpace.proj i
    have heq : (fun y ↦ (∇ (shrinkingSphereCap n r₀ t) y) i /
        graphAreaElement (shrinkingSphereCap n r₀ t) y) =ᶠ[𝓝 x] L := by
      filter_upwards [hU_mem] with y hy
      have hy' : 2 * (n : ℝ) * t + ‖y‖ ^ 2 < r₀ ^ 2 := hy
      have hQy_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖y‖ ^ 2 := by linarith
      have hwy_pos : 0 < shrinkingSphereCap n r₀ t y := Real.sqrt_pos.mpr hQy_pos
      rw [gradient_shrinkingSphereCap hy', graphAreaElement_shrinkingSphereCap hy']
      simp only [L, PiLp.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
      change -(shrinkingSphereCap n r₀ t y)⁻¹ * y i /
          (Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t) / shrinkingSphereCap n r₀ t y) =
        -(Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t))⁻¹ * y i
      field_simp [hwy_pos.ne', (Real.sqrt_pos.mpr hR_pos).ne']
    rw [heq.fderiv_eq, L.fderiv]
    simp [L]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]; ring

/-- `shrinkingSphereCap n r₀` solves `IsGraphicalMCFOn I U` whenever `I × U` is contained in an
open product `I' × U'` with `2 n t + ‖x‖² < r₀²`. -/
theorem isGraphicalMCFOn_shrinkingSphereCap {n : ℕ} {r₀ : ℝ} {I I' : Set ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin n))} (hI' : IsOpen I') (hU' : IsOpen U')
    (hII' : I ⊆ I') (hUU' : U ⊆ U')
    (hdom : ∀ t ∈ I', ∀ x ∈ U', 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2) :
    IsGraphicalMCFOn I U (shrinkingSphereCap n r₀) := by
  rw [isGraphicalMCFOn_iff]
  refine ⟨⟨I', U', hI', hU', hII', hUU', contDiffOn_shrinkingSphereCap hdom⟩,
    fun t ht x hx ↦ ?_⟩
  have htx : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2 := hdom t (hII' ht) x (hUU' hx)
  have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by linarith
  have hw_pos : 0 < shrinkingSphereCap n r₀ t x := Real.sqrt_pos.mpr hQ_pos
  have hR_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t := by nlinarith [sq_nonneg ‖x‖]
  have hQt : HasDerivAt (fun s : ℝ ↦ r₀ ^ 2 - 2 * (n : ℝ) * s - ‖x‖ ^ 2) (-2 * (n : ℝ)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (2 * (n : ℝ))).const_sub (r₀ ^ 2) |>.sub_const (‖x‖ ^ 2)
    exact h1.congr_deriv (by ring)
  have hdt : HasDerivAt (fun s : ℝ ↦ shrinkingSphereCap n r₀ s x)
      (-(n : ℝ) / shrinkingSphereCap n r₀ t x) t := by
    have hcomp := (Real.hasDerivAt_sqrt hQ_pos.ne').comp t hQt
    change HasDerivAt ((fun y ↦ Real.sqrt y) ∘ fun s : ℝ ↦ r₀ ^ 2 - 2 * (n : ℝ) * s - ‖x‖ ^ 2) _ t
    exact hcomp.congr_deriv (by simp only [shrinkingSphereCap_apply]; field_simp [hw_pos.ne'])
  have hsqrt_ne : Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t) ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
  rw [hdt.deriv, graphAreaElement_shrinkingSphereCap htx,
    graphMeanCurvature_shrinkingSphereCap htx, div_mul_div_comm, mul_comm (Real.sqrt _),
    mul_div_mul_right _ _ hsqrt_ne]

/-- Exact squared second fundamental form norm at the apex `x = 0` of `shrinkingSphereCap n r₀`:
`graphSecondFFNormSq (shrinkingSphereCap n r₀ t) 0 = n / (r₀² - 2 n t)`. -/
theorem graphSecondFFNormSq_shrinkingSphereCap_zero {n : ℕ} {r₀ t : ℝ}
    (ht : 2 * (n : ℝ) * t < r₀ ^ 2) :
    graphSecondFFNormSq (shrinkingSphereCap n r₀ t) 0 = (n : ℝ) / (r₀ ^ 2 - 2 * (n : ℝ) * t) := by
  have hdom0 : 2 * (n : ℝ) * t + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 < r₀ ^ 2 := by simpa using ht
  have hR_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t := by linarith
  have hw0 : shrinkingSphereCap n r₀ t 0 = Real.sqrt (r₀ ^ 2 - 2 * (n : ℝ) * t) := by
    simp [shrinkingSphereCap_apply]
  have hw0_pos : 0 < shrinkingSphereCap n r₀ t 0 := by rw [hw0]; exact Real.sqrt_pos.mpr hR_pos
  have hcd2 : ContDiffAt ℝ 2 (shrinkingSphereCap n r₀ t) 0 :=
    (contDiffAt_shrinkingSphereCap_space hdom0).of_le (by simp)
  have hgrad0 : ∇ (shrinkingSphereCap n r₀ t) 0 = 0 := by
    rw [gradient_shrinkingSphereCap hdom0, smul_zero]
  rw [graphSecondFFNormSq_at_grad_zero hcd2 hgrad0]
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) * t + ‖y‖ ^ 2 < r₀ ^ 2} :=
    isOpen_lt (continuous_const.add (continuous_norm.pow 2)) continuous_const
  have hf1_eq : fderiv ℝ (shrinkingSphereCap n r₀ t) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ -(shrinkingSphereCap n r₀ t y)⁻¹ • innerSL ℝ y := by
    filter_upwards [hU_open.mem_nhds hdom0] with y hy
    exact (hasFDerivAt_shrinkingSphereCap_space hy).fderiv
  have hdiff_s : DifferentiableAt ℝ (fun y ↦ -(shrinkingSphereCap n r₀ t y)⁻¹) 0 :=
    (((contDiffAt_shrinkingSphereCap_space hdom0).differentiableAt (by simp)).inv
      hw0_pos.ne').neg
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      -(shrinkingSphereCap n r₀ t y)⁻¹ • innerSL ℝ y)
      (-(shrinkingSphereCap n r₀ t 0)⁻¹ • innerSL ℝ) 0 := by
    have hsm := hdiff_s.hasFDerivAt.smul (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt
    refine hsm.congr_fderiv ?_
    ext v w
    simp
  have hf2 : fderiv ℝ (fderiv ℝ (shrinkingSphereCap n r₀ t)) 0 =
      -(shrinkingSphereCap n r₀ t 0)⁻¹ • innerSL ℝ := by
    rw [hf1_eq.fderiv_eq, hprod.fderiv]
  have hentry (i j : Fin n) :
      graphHessianMatrix (shrinkingSphereCap n r₀ t) 0 i j =
        if i = j then -(shrinkingSphereCap n r₀ t 0)⁻¹ else 0 := by
    rw [graphHessianMatrix_apply, hf2]
    change -(shrinkingSphereCap n r₀ t 0)⁻¹ *
        ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then -(shrinkingSphereCap n r₀ t 0)⁻¹ else 0
    rw [EuclideanSpace.inner_single_right, PiLp.single_apply, conj_trivial]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hentry]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      (if i = j then -(shrinkingSphereCap n r₀ t 0)⁻¹ else 0) ^ 2) =
      (n : ℝ) * (shrinkingSphereCap n r₀ t 0 ^ 2)⁻¹ := by
    trans ∑ i : Fin n, (-(shrinkingSphereCap n r₀ t 0)⁻¹) ^ 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp [Finset.sum_const, nsmul_eq_mul, inv_pow]
  rw [hsum, hw0, Real.sq_sqrt hR_pos.le, div_eq_mul_inv]

/-- **Sharpness of the area-element factor `V⁴ = (1 + ‖∇ w‖²)²` in Ecker–Huisken**: for every
dimension `n ≥ 1`, constant `C > 0`, and radius `R > 0`, there exists `r₀ > 0` such that the exact
shrinking-sphere upper hemisphere `w = shrinkingSphereCap n r₀` solves graphical mean curvature
flow on `[0, R²] × closedBall 0 R`, yet violates the weakened bound
`|A|²(R², 0) ≤ C R⁻² sup ‖∇ w‖⁴`. -/
theorem exists_shrinkingSphereCap_isGraphicalMCFOn_violating_grad4_bound
    {n : ℕ} (hn : 1 ≤ n) {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      IsGraphicalMCFOn (Set.Icc 0 (R ^ 2)) (Metric.closedBall 0 R) (shrinkingSphereCap n r₀) ∧
      (∃ M_g : ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) (R ^ 2),
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
            ‖∇ (shrinkingSphereCap n r₀ t) x‖ ^ 4 ≤ M_g) ∧
        C * R⁻¹ ^ 2 * M_g < graphSecondFFNormSq (shrinkingSphereCap n r₀ (R ^ 2)) 0) ∧
      C * R⁻¹ ^ 2 *
        (⨆ p : Set.Icc (0 : ℝ) (R ^ 2) ×
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖∇ (shrinkingSphereCap n r₀ p.1.val) p.2.val‖ ^ 4) <
        graphSecondFFNormSq (shrinkingSphereCap n r₀ (R ^ 2)) 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let r₀ : ℝ := Real.sqrt ((2 * (n : ℝ) + C + 3) * R ^ 2)
  have hr0_sq : r₀ ^ 2 = (2 * (n : ℝ) + C + 3) * R ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  let I' : Set ℝ := Set.Iio (R ^ 2 + R ^ 2 / (2 * (n : ℝ)))
  let U' : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (Real.sqrt 2 * R)
  have hII' : Set.Icc (0 : ℝ) (R ^ 2) ⊆ I' := fun t ht ↦ by
    have hstep : 0 < R ^ 2 / (2 * (n : ℝ)) := by positivity
    exact lt_of_le_of_lt ht.2 (by linarith)
  have hUU' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ U' := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith
  have hdom : ∀ t ∈ I', ∀ x ∈ U', 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2 := fun t ht x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hnx : ‖x‖ ^ 2 < 2 * R ^ 2 := by
      have hsq : ‖x‖ ^ 2 < (Real.sqrt 2 * R) ^ 2 :=
        pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    have h2nt : 2 * (n : ℝ) * t < (2 * (n : ℝ) + 1) * R ^ 2 := by
      have hmul : 2 * (n : ℝ) * t < 2 * (n : ℝ) * (R ^ 2 + R ^ 2 / (2 * (n : ℝ))) :=
        mul_lt_mul_of_pos_left ht (by positivity)
      have hsimp : 2 * (n : ℝ) * (R ^ 2 + R ^ 2 / (2 * (n : ℝ))) =
          (2 * (n : ℝ) + 1) * R ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    have hCR : 0 < C * R ^ 2 := by positivity
    linarith [hr0_sq]
  have hmcf : IsGraphicalMCFOn (Set.Icc 0 (R ^ 2)) (Metric.closedBall 0 R)
      (shrinkingSphereCap n r₀) :=
    isGraphicalMCFOn_shrinkingSphereCap isOpen_Iio Metric.isOpen_ball hII' hUU' hdom
  let M_g : ℝ := (C + 2)⁻¹ ^ 2
  have hgrad4 : ∀ t ∈ Set.Icc (0 : ℝ) (R ^ 2),
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖∇ (shrinkingSphereCap n r₀ t) x‖ ^ 4 ≤ M_g := fun t ht x hx ↦ by
    have htx : 2 * (n : ℝ) * t + ‖x‖ ^ 2 < r₀ ^ 2 := hdom t (hII' ht) x (hUU' hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hQ_ge : (C + 2) * R ^ 2 ≤ r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 := by
      have h2nt : 2 * (n : ℝ) * t ≤ 2 * (n : ℝ) * R ^ 2 :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      linarith [hr0_sq]
    have hQ_pos : 0 < r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 :=
      lt_of_lt_of_le (by positivity) hQ_ge
    have hw_pos : 0 < shrinkingSphereCap n r₀ t x := Real.sqrt_pos.mpr hQ_pos
    have hw_sq : shrinkingSphereCap n r₀ t x ^ 2 = r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2 :=
      Real.sq_sqrt hQ_pos.le
    have hgrad_sq : ‖∇ (shrinkingSphereCap n r₀ t) x‖ ^ 2 ≤ (C + 2)⁻¹ := by
      rw [gradient_shrinkingSphereCap htx, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr hw_pos), mul_pow, inv_pow, hw_sq, ← div_eq_inv_mul]
      rw [div_le_iff₀ hQ_pos]
      have hinv : (C + 2)⁻¹ * ((C + 2) * R ^ 2) = R ^ 2 := by
        field_simp [(show (0 : ℝ) < C + 2 by linarith).ne']
      calc ‖x‖ ^ 2 ≤ R ^ 2 := hnx_sq
        _ = (C + 2)⁻¹ * ((C + 2) * R ^ 2) := hinv.symm
        _ ≤ (C + 2)⁻¹ * (r₀ ^ 2 - 2 * (n : ℝ) * t - ‖x‖ ^ 2) := by gcongr
    have hpow4 : ‖∇ (shrinkingSphereCap n r₀ t) x‖ ^ 4 =
        (‖∇ (shrinkingSphereCap n r₀ t) x‖ ^ 2) ^ 2 := by ring
    rw [hpow4]
    exact pow_le_pow_left₀ (sq_nonneg _) hgrad_sq 2
  have hcurv : graphSecondFFNormSq (shrinkingSphereCap n r₀ (R ^ 2)) 0 =
      (n : ℝ) / ((C + 3) * R ^ 2) := by
    have ht_lt : 2 * (n : ℝ) * R ^ 2 < r₀ ^ 2 := by
      have : 0 < (C + 3) * R ^ 2 := by positivity
      linarith [hr0_sq]
    rw [graphSecondFFNormSq_shrinkingSphereCap_zero ht_lt, hr0_sq]
    congr 1; ring
  have hstrict : C * R⁻¹ ^ 2 * M_g < graphSecondFFNormSq (shrinkingSphereCap n r₀ (R ^ 2)) 0 := by
    rw [hcurv]
    dsimp [M_g]
    have h1 : C * R⁻¹ ^ 2 * (C + 2)⁻¹ ^ 2 = C / ((C + 2) ^ 2 * R ^ 2) := by
      field_simp [hR.ne', (show (0 : ℝ) < C + 2 by linarith).ne']
    rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
    have hpoly : C * (C + 3) < (C + 2) ^ 2 := by nlinarith
    have hpoly_n : C * (C + 3) < (n : ℝ) * (C + 2) ^ 2 := by
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < C + 2 by linarith)]
    nlinarith
  have hiSup_le :
      (⨆ p : Set.Icc (0 : ℝ) (R ^ 2) ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖∇ (shrinkingSphereCap n r₀ p.1.val) p.2.val‖ ^ 4) ≤ M_g := by
    have : Nonempty (Set.Icc (0 : ℝ) (R ^ 2) ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      ⟨⟨⟨0, le_rfl, sq_nonneg R⟩, ⟨0, Metric.mem_closedBall_self hR.le⟩⟩⟩
    exact ciSup_le fun p ↦ hgrad4 p.1.val p.1.property p.2.val p.2.property
  have hstrict_iSup :
      C * R⁻¹ ^ 2 *
        (⨆ p : Set.Icc (0 : ℝ) (R ^ 2) ×
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖∇ (shrinkingSphereCap n r₀ p.1.val) p.2.val‖ ^ 4) <
        graphSecondFFNormSq (shrinkingSphereCap n r₀ (R ^ 2)) 0 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hiSup_le (by positivity)) hstrict
  exact ⟨r₀, hr0_pos, hmcf, ⟨M_g, hgrad4, hstrict⟩, hstrict_iSup⟩

/-- **Necessity of the graphical MCF PDE in Evans–Spruck**: for every `n ≥ 1`, `C, R > 0`, and
`T ∈ ℝ`, there exists a smooth time-independent function `w(t, x) = sin(k x₀)` uniformly bounded
by `1` whose spatial gradient norm at `(0, 0)` strictly exceeds the Evans–Spruck bound. -/
theorem not_evans_spruck_without_mcf_pde {n : ℕ} (hn : 1 ≤ n)
    {C R T : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) (Function.uncurry w) ∧
      (∀ t x, |w t x| ≤ 1) ∧
      C * (1 + 1 / R) * Real.exp (C * 1 ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) < ‖∇ (w 0) 0‖ := by
  let B : ℝ := C * (1 + 1 / R) * Real.exp (C * 1 ^ 2 * (R⁻¹ ^ 2 + T⁻¹))
  have hB_pos : 0 < B := by positivity
  let k : ℝ := B + 1
  have hk_pos : 0 < k := by linarith
  let i₀ : Fin n := ⟨0, hn⟩
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun _ x ↦ Real.sin (k * x i₀)
  let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  refine ⟨w, ?_, fun _ x ↦ Real.abs_sin_le_one _, ?_⟩
  · have hproj : ContDiff ℝ (∞ : ℕ∞ω)
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p₀ p.2) :=
      (p₀.comp (ContinuousLinearMap.snd ℝ ℝ _)).contDiff
    have heq : Function.uncurry w =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Real.sin (k * p₀ p.2) := rfl
    rw [heq]
    exact Real.contDiff_sin.comp (contDiff_const.mul hproj)
  · have hf : HasFDerivAt (w 0) (k • p₀) 0 := by
      have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ k * x i₀) (k • p₀) 0 := by
        simpa [p₀] using p₀.hasFDerivAt.const_mul k
      have hsin := (Real.hasDerivAt_sin (k * (0 : EuclideanSpace ℝ (Fin n)) i₀)).comp_hasFDerivAt
        0 hlin
      change HasFDerivAt (Real.sin ∘ fun x : EuclideanSpace ℝ (Fin n) ↦ k * x i₀) (k • p₀) 0
      exact hsin.congr_fderiv (by simp)
    have hgrad : ∇ (w 0) 0 = EuclideanSpace.single i₀ k := by
      ext j
      rw [gradient_euclidean_apply, hf.fderiv]
      simp [p₀, PiLp.single_apply, eq_comm]
    rw [hgrad]
    have hnorm : ‖(EuclideanSpace.single i₀ k : EuclideanSpace ℝ (Fin n))‖ = k := by
      simp [abs_of_pos hk_pos]
    rw [hnorm]
    dsimp [k, B]
    linarith

end SharpnessCounterexamples

/-! ### Part 4: Atomic published external `megatheorem`s -/

section PublishedMegatheorems

/-- **Small-Entropy Blowdown Dichotomy for Complete 2D Graphical Translators**
(Huisken 1990, *J. Differential Geom.* 31(1), 285–299; Ilmanen 1994, *Mem. Amer. Math. Soc.* 520,
Sec. 7.1; White 2003, *J. Amer. Math. Soc.* 16(1), 123–138; White 2005, *Ann. of Math.* 161(3),
1487–1519; Colding & Minicozzi 2012, *Ann. of Math.* 175(2), 755–833; Brendle 2016,
*Ann. of Math.* 183(2), 715–728, Thm. 1.1):
every properly embedded (closed-graph, hence intrinsically complete) connected graphical translating
soliton in `ℝ³` with Colding–Minicozzi entropy strictly less than `2` is either an entire affine
plane or admits a sequence of parabolically rescaled slices converging as normal graphs on compact
balls to a round shrinking cylinder `S¹(√2) × ℝ` along some unit axis `v ∈ ℝ³`. -/
megatheorem ilmanen_white_brendle_small_entropy_blowdown_2d
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.carrier.Nonempty)
    (hΩ_conn : IsConnected Ω.carrier) {T : EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω.carrier T u)
    (hclosed : IsClosed (graphImmersion u '' Ω.carrier))
    (hcomp : IsIntrinsicCompleteGraphOn Ω u (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1)
    (hent : hypersurfaceEntropy (graphImmersion u '' Ω.carrier) < 2) :
    (Ω.carrier = Set.univ ∧ IsAffineGraphFun u) ∨
      ∃ (v : EuclideanSpace ℝ (Fin 3)) (δ τ : ℕ → ℝ),
        ‖v‖ = 1 ∧ (∀ i, 0 < δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ i, τ i < 0) ∧ Tendsto τ atTop (𝓝 (-1)) ∧
        IsNormalGraphConvergingToCylinder2D v
          (fun i ↦ parabolicRescaledTranslatorSlice (graphImmersion u '' Ω.carrier) T (δ i) (τ i))

/-- **Evans–Spruck Interior Gradient Estimate for Graphical Mean Curvature Flow**
(Evans & Spruck 1992, *J. Geom. Anal.* 2(2), 121–150, Cor. 5.3): for every dimension `n`, there
exists `C > 0` such that any smooth solution `w` of graphical mean curvature flow on
`[t₀ - T, t₀] × closedBall x₀ R` (`R > 0`, `T > 0`) with `|w| ≤ M` (`M ≥ 0`) satisfies
`‖∇ (w t₀) x₀‖ ≤ C * (1 + M / R) * exp (C * M² * (R⁻² + T⁻¹))`. -/
theorem evans_spruck_graphical_mcf_gradient_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ R T M : ℝ),
        0 < R → 0 < T → 0 ≤ M →
        ∀ (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
          IsGraphicalMCFOn (Set.Icc (t₀ - T) t₀) (Metric.closedBall x₀ R) w →
          (∀ t ∈ Set.Icc (t₀ - T) t₀, ∀ x ∈ Metric.closedBall x₀ R, |w t x| ≤ M) →
          ‖∇ (w t₀) x₀‖ ≤
            C * (1 + M / R) * Real.exp (C * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) :=
  PaperLib.GeometricFlow.evansSpruck_gradient_estimate n

/-- **Ecker–Huisken Interior Curvature Estimate for Graphical Mean Curvature Flow**
(Ecker & Huisken 1991, *Invent. Math.* 105(3), 547–569, Cor. 3.2(ii)): for every dimension `n`,
there exists `C > 0` such that any smooth solution `w` of graphical mean curvature flow on
`[t₀, t₀ + T] × closedBall y R` (`R > 0`, `T > 0`) whose area element satisfies `v_w ≤ V` (`1 ≤ V`)
obeys `|A_{w(t₀ + T)}(z)|² ≤ C * (R⁻² + T⁻¹) * V⁴` for every `z ∈ closedBall y (R / 2)`. -/
theorem ecker_huisken_graphical_mcf_curvature_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y : EuclideanSpace ℝ (Fin n)) (t₀ R T V : ℝ),
        0 < R → 0 < T → 1 ≤ V →
        ∀ (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
          IsGraphicalMCFOn (Set.Icc t₀ (t₀ + T)) (Metric.closedBall y R) w →
          (∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ x ∈ Metric.closedBall y R,
            graphAreaElement (w t) x ≤ V) →
          ∀ z ∈ Metric.closedBall y (R / 2),
            graphSecondFFNormSq (w (t₀ + T)) z ≤ C * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 :=
  ⟨8 * (n : ℝ) + 98, by positivity, fun y t₀ R T V hR hT hV w hw harea ↦
    PaperLib.GeometricFlow.eckerHuisken_curvature_estimate n y t₀ R T V hR hT hV w hw harea⟩

end PublishedMegatheorems

/-! ### Part 5: Bounded-gradient rigidity for entire graphical translating solitons -/

section BoundedGradientRigidity

/-- **Bounded-gradient Bernstein rigidity for entire graphical translating solitons**: every entire
graphical translating soliton `u : ℝⁿ → ℝ` with globally bounded gradient is an affine function. -/
theorem isAffineGraphFun_of_entire_bounded_gradient_translator {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hgrad : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖∇ u x‖ ≤ M) :
    IsAffineGraphFun u := by
  obtain ⟨M, hM⟩ := hgrad
  obtain ⟨C, hC_pos, hEH⟩ := ecker_huisken_graphical_mcf_curvature_estimate n
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u := (isEntireGraphicalTranslator_iff.mp hu).2.1
  let V : ℝ := Real.sqrt (1 + (max M 0) ^ 2)
  have hV_ge : 1 ≤ V := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (max M 0)])
  have hV_bound : ∀ y : EuclideanSpace ℝ (Fin n), graphAreaElement u y ≤ V := fun y ↦ by
    rw [graphAreaElement_apply]
    refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) ((hM y).trans (le_max_left M 0)) 2
  refine isAffineGraphFun_of_graphSecondFFNormSq_eq_zero (hcd.of_le (by simp)) fun x ↦ ?_
  have hA_nonneg : 0 ≤ graphSecondFFNormSq u x :=
    graphSecondFFNormSq_nonneg (hcd.contDiffAt.of_le (by simp))
  have hA_le (R : ℝ) (hR : 0 < R) :
      graphSecondFFNormSq u x ≤ 2 * C * V ^ 4 / R ^ 2 := by
    let w := translatorMCFFlow T u
    have hmcf := isGraphicalMCFOn_translatorMCFFlow hu
      (Set.Icc (-(R ^ 2)) (-(R ^ 2) + R ^ 2)) (Metric.closedBall x R)
    have harea : ∀ t ∈ Set.Icc (-(R ^ 2)) (-(R ^ 2) + R ^ 2),
        ∀ y ∈ Metric.closedBall x R, graphAreaElement (w t) y ≤ V := fun t _ y _ ↦ by
      rw [graphAreaElement_translatorMCFFlow]
      exact hV_bound _
    have hbound := hEH x (-(R ^ 2)) R (R ^ 2) V hR (sq_pos_of_pos hR) hV_ge w hmcf harea x
      (Metric.mem_closedBall_self (half_pos hR).le)
    dsimp [w] at hbound
    rw [neg_add_cancel, translatorMCFFlow_zero] at hbound
    have hrhs : C * (R⁻¹ ^ 2 + (R ^ 2)⁻¹) * V ^ 4 = 2 * C * V ^ 4 / R ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]; ring
    rwa [hrhs] at hbound
  by_contra hne
  have hA_pos : 0 < graphSecondFFNormSq u x := lt_of_le_of_ne hA_nonneg (Ne.symm hne)
  let R : ℝ := Real.sqrt (2 * C * V ^ 4 / graphSecondFFNormSq u x) + 1
  have hR_pos : 0 < R := by positivity
  have hle := hA_le R hR_pos
  have hsq_gt : 2 * C * V ^ 4 / graphSecondFFNormSq u x < R ^ 2 := by
    have hrad : Real.sqrt (2 * C * V ^ 4 / graphSecondFFNormSq u x) < R := by dsimp [R]; linarith
    have hsq := pow_lt_pow_left₀ hrad (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hlt : 2 * C * V ^ 4 / R ^ 2 < graphSecondFFNormSq u x := by
    rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    have hmul := (div_lt_iff₀ hA_pos).mp hsq_gt
    linarith
  linarith

end BoundedGradientRigidity

/- Non-degenerate joint-hypothesis witness (under standard Lean axioms) for
`ilmanen_white_brendle_small_entropy_blowdown_2d`: the non-horizontal tilted hyperplane
`u(x) = x₀` over `Ω = ℝ²` moving in the oblique unit direction `T = (e₁ + e₃) / √2` is a nonempty,
connected, closed-graph, intrinsically complete graphical translator with entropy `λ(Σ) = 1 < 2`,
satisfying the first branch of the blowdown dichotomy. -/
example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⊤
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let T : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    ∃ (hu : IsGraphicalTranslatorOn Ω.carrier T u),
      Ω.carrier.Nonempty ∧
      IsConnected Ω.carrier ∧
      IsClosed (graphImmersion u '' Ω.carrier) ∧
      IsIntrinsicCompleteGraphOn Ω u (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1 ∧
      hypersurfaceEntropy (graphImmersion u '' Ω.carrier) < 2 ∧
      (Ω.carrier = Set.univ ∧ IsAffineGraphFun u) := by
  intro Ω u T
  have haff : IsAffineGraphFun u := by
    rw [isAffineGraphFun_iff]
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun x ↦ ?_⟩
    simp [u, EuclideanSpace.inner_single_left]
  have hT_norm : ‖T‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg T) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have h00 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
    have h20 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    have h01 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have h21 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have h02 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
    have h22 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
    rw [h00, h20, h01, h21, h02, h22]
    ring_nf
    rw [inv_pow, hsq]
    norm_num
  have hgrad0 : ∇ u 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hfderiv : fderiv ℝ u 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    ext i
    rw [gradient_euclidean_apply, hfderiv]
    fin_cases i <;> simp
  have horth : ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
    rw [inner_graphUpwardNormal_eq_div_graphAreaElement, hgrad0,
      EuclideanSpace.inner_single_left, horizontalProj_apply_coord]
    simp only [conj_trivial, one_mul]
    have hcancel : -(T (0 : Fin 2).castSucc) + T (Fin.last 2) = 0 := by
      simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 1 := by simp
      have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 0 := by simp
      have h3 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Fin.last 2) = 0 := by simp
      have h4 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (Fin.last 2) = 1 := by simp
      rw [h1, h2, h3, h4]
      ring
    rw [hcancel, zero_div]
  have htrans : IsEntireGraphicalTranslator T u :=
    (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm haff).mpr horth
  have hu : IsGraphicalTranslatorOn Ω.carrier T u :=
    isEntireGraphicalTranslator_iff_on_univ.mp htrans
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u := (isEntireGraphicalTranslator_iff.mp htrans).2.1
  have hclosed : IsClosed (graphImmersion u '' Ω.carrier) := by
    change IsClosed (graphImmersion u '' Set.univ)
    rw [Set.image_univ]
    exact isClosed_range_graphImmersion hcd.continuous
  have hcomp : IsIntrinsicCompleteGraphOn Ω u (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1 :=
    isIntrinsicCompleteGraphOn_of_isClosed_image (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1 hclosed
  have hent : hypersurfaceEntropy (graphImmersion u '' Ω.carrier) < 2 := by
    change hypersurfaceEntropy (graphImmersion u '' Set.univ) < 2
    rw [Set.image_univ, hypersurfaceEntropy_range_graphImmersion_of_isAffineGraphFun haff]
    norm_num
  exact ⟨hu, Set.univ_nonempty, isConnected_univ, hclosed, hcomp, hent, rfl, haff⟩

end TranslatingSoliton
