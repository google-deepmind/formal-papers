module

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Weighted Directional Caccioppoli Inequalities, Radial Cutoffs, and Planar Affine Reduction

Weighted directional Caccioppoli estimates, scaled radial bump cutoffs, global integrability and
annulus decay criteria, and planar Bernstein-type affine reduction for classical `C²` solutions of
divergence-form variational equations `variationalDivOp f u = 0` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `DirectionalCaccioppoli.directionalWeight`, `DirectionalCaccioppoli.directionalWeight_def`,
  `DirectionalCaccioppoli.directionalWeight_apply`,
  `DirectionalCaccioppoli.one_le_directionalWeight`,
  `DirectionalCaccioppoli.directionalWeight_pos`: coordinate directional slope weight
  `1 + (∇ u x i)² ≥ 1`.
* `DirectionalCaccioppoli.directionalWeightVec`,
  `DirectionalCaccioppoli.directionalWeightVec_def`,
  `DirectionalCaccioppoli.directionalWeightVec_apply`,
  `DirectionalCaccioppoli.one_le_directionalWeightVec`,
  `DirectionalCaccioppoli.directionalWeightVec_pos`,
  `DirectionalCaccioppoli.directionalWeightVec_single`: arbitrary-direction slope weight
  `1 + (∂_v u x)² ≥ 1`.
* `DirectionalCaccioppoli.hessian_symm`, `DirectionalCaccioppoli.hessian_cauchy_schwarz`,
  `DirectionalCaccioppoli.abs_hessian_le_sqrt_mul_sqrt`,
  `DirectionalCaccioppoli.two_mul_abs_hessian_le_young`: symmetry, Cauchy–Schwarz, and Young
  inequalities for the positive semidefinite Hessian `D²f(p)`.
* `DirectionalCaccioppoli.gradient_directionalWeight_mul_sq_cutoff`,
  `DirectionalCaccioppoli.caccioppoli_directional_bilinear_le`,
  `DirectionalCaccioppoli.caccioppoli_directional_cauchy_schwarz_le`,
  `DirectionalCaccioppoli.caccioppoli_directional_quadratic_le`,
  `DirectionalCaccioppoli.caccioppoli_directional_rpow_le`: weighted directional test-function
  gradient identity and bilinear, Cauchy–Schwarz, absorbed quadratic, and power-weight directional
  Caccioppoli inequalities.
* `DirectionalCaccioppoli.radialBumpCutoff`, `DirectionalCaccioppoli.radialBumpCutoff_def`,
  `DirectionalCaccioppoli.radialBumpCutoff_apply`,
  `DirectionalCaccioppoli.contDiff_radialBumpCutoff`,
  `DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff`,
  `DirectionalCaccioppoli.radialBumpCutoff_nonneg`,
  `DirectionalCaccioppoli.radialBumpCutoff_le_one`,
  `DirectionalCaccioppoli.radialBumpCutoff_eq_one_of_norm_lt`,
  `DirectionalCaccioppoli.radialBumpCutoff_eq_zero_of_two_mul_le_norm`,
  `DirectionalCaccioppoli.gradient_radialBumpCutoff_eq_zero_of_norm_lt`,
  `DirectionalCaccioppoli.gradient_radialBumpCutoff_eq_zero_of_two_mul_lt_norm`,
  `DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset`,
  `DirectionalCaccioppoli.exists_bound_norm_gradient_radialBumpCutoff`: scaled `C^∞_c` radial bump
  cutoff family on `B_{2R}(0)` equal to `1` on `B_R(0)` with `O(R⁻¹)` gradient bound.
* `DirectionalCaccioppoli.integrable_of_ball_integral_le`,
  `DirectionalCaccioppoli.integral_le_of_ball_integral_le`,
  `DirectionalCaccioppoli.tendsto_annulus_integral_zero_of_integrable`: global `L¹` integrability
  from uniform ball bounds and dyadic annulus integral decay.
* `DirectionalCaccioppoli.IsAffinePlanarFun`, `DirectionalCaccioppoli.isAffinePlanarFun_def`,
  `DirectionalCaccioppoli.isAffinePlanarFun_iff`,
  `DirectionalCaccioppoli.isAffinePlanarFun_iff_exists_add_inner`,
  `DirectionalCaccioppoli.exists_add_inner_of_gradient_partial_eq_zero`,
  `DirectionalCaccioppoli.isAffinePlanarFun_of_gradient_partial_eq_zero`: planar Bernstein-type
  affine reduction from vanishing of one directional Hessian for strictly convex planar variational
  solutions.

## Source correspondence

Corresponds to `sec:pde-dc-weighted-caccioppoli` (`def:pde-dc-wc-directional-weight`,
`lem:pde-dc-wc-hessian-ineq`, `thm:pde-dc-wc-caccioppoli`, `prop:pde-dc-wc-scaled-cutoff`,
`thm:pde-dc-wc-integrability-decay`, `def:pde-dc-wc-affine-planar`, and
`thm:pde-dc-wc-affine-reduction`) of the companion topic outline.

## References

* Michael Bildhauer, Martin Fuchs, *Variants of Bernstein's theorem for variational integrals
  with linear and nearly linear growth*, arXiv:2402.11225 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

namespace DirectionalCaccioppoli

open TauCeti

/-! ### Part 1: Directional slope weights -/

section DirectionalWeight

variable {n : ℕ}

/-- Coordinate directional slope weight `1 + (∇ u x i)²` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def directionalWeight (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (∇ u x i) ^ 2

/-- Function-level unfolding identity for `DirectionalCaccioppoli.directionalWeight`. -/
theorem directionalWeight_def (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    directionalWeight u i = fun x ↦ 1 + (∇ u x i) ^ 2 := by
  ext x; rw [directionalWeight]

/-- Pointwise evaluation formula for `DirectionalCaccioppoli.directionalWeight`. -/
@[simp, grind =]
theorem directionalWeight_apply (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    directionalWeight u i x = 1 + (∇ u x i) ^ 2 := by
  rw [directionalWeight]

/-- `DirectionalCaccioppoli.directionalWeight` is at least `1` everywhere. -/
theorem one_le_directionalWeight (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ directionalWeight u i x := by
  rw [directionalWeight_apply]; linarith [sq_nonneg (∇ u x i)]

/-- `DirectionalCaccioppoli.directionalWeight` is strictly positive everywhere. -/
theorem directionalWeight_pos (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < directionalWeight u i x :=
  lt_of_lt_of_le zero_lt_one (one_le_directionalWeight u i x)

/-- Arbitrary-direction slope weight `1 + (∂_v u x)²` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def directionalWeightVec (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (directionalDerivative u v x) ^ 2

/-- Function-level unfolding identity for `DirectionalCaccioppoli.directionalWeightVec`. -/
theorem directionalWeightVec_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    directionalWeightVec u v = fun x ↦ 1 + (directionalDerivative u v x) ^ 2 := by
  ext x; rw [directionalWeightVec]

/-- Pointwise evaluation formula for `DirectionalCaccioppoli.directionalWeightVec`. -/
@[simp, grind =]
theorem directionalWeightVec_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    directionalWeightVec u v x = 1 + (directionalDerivative u v x) ^ 2 := by
  rw [directionalWeightVec]

/-- `DirectionalCaccioppoli.directionalWeightVec` is at least `1` everywhere. -/
theorem one_le_directionalWeightVec (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ directionalWeightVec u v x := by
  rw [directionalWeightVec_apply]; linarith [sq_nonneg (directionalDerivative u v x)]

/-- `DirectionalCaccioppoli.directionalWeightVec` is strictly positive everywhere. -/
theorem directionalWeightVec_pos (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    0 < directionalWeightVec u v x :=
  lt_of_lt_of_le zero_lt_one (one_le_directionalWeightVec u v x)

/-- Coordinate specialization of `DirectionalCaccioppoli.directionalWeightVec` along
`EuclideanSpace.single i 1`. -/
theorem directionalWeightVec_single (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    directionalWeightVec u (EuclideanSpace.single i 1) x = directionalWeight u i x := by
  rw [directionalWeightVec_apply, directionalWeight_apply, directionalDerivative_single]

end DirectionalWeight

/-! ### Part 2: Hessian symmetry, Cauchy–Schwarz, and Young inequalities -/

section HessianInequalities

variable {n : ℕ}

private lemma sq_le_mul_of_quadratic_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_cases hb : b = 0
    · simp [hb]
    · have ht := hquad (-(a + 1) / (2 * b))
      have hcalc :
          a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [hb]; ring
      linarith
  · have ht := hquad (-b / c)
    have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp [hc_pos.ne']; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hc_pos] at ht
    exact ht

/-- Symmetry of the second Fréchet derivative of a `C²` function on `EuclideanSpace ℝ (Fin n)`. -/
theorem hessian_symm {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (p v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) p v w = fderiv ℝ (fderiv ℝ f) p w v :=
  (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

/-- Cauchy–Schwarz inequality for a positive semidefinite Hessian `D²f(p)`:
`(D²f(p)(v, w))² ≤ D²f(p)(v, v) * D²f(p)(w, w)`. -/
theorem hessian_cauchy_schwarz {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (p v w : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fderiv ℝ f) p v w) ^ 2 ≤
      fderiv ℝ (fderiv ℝ f) p v v * fderiv ℝ (fderiv ℝ f) p w w := by
  refine sq_le_mul_of_quadratic_nonneg (hnonneg p w) fun t ↦ ?_
  have h0 := hnonneg p (v + t • w)
  have hexp : fderiv ℝ (fderiv ℝ f) p (v + t • w) (v + t • w) =
      fderiv ℝ (fderiv ℝ f) p v v + 2 * t * fderiv ℝ (fderiv ℝ f) p v w +
        t ^ 2 * fderiv ℝ (fderiv ℝ f) p w w := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hessian_symm hf p w v]
    ring
  linarith

/-- Square-root Cauchy–Schwarz bound for a positive semidefinite Hessian `D²f(p)`:
`|D²f(p)(v, w)| ≤ √(D²f(p)(v, v)) * √(D²f(p)(w, w))`. -/
theorem abs_hessian_le_sqrt_mul_sqrt {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (p v w : EuclideanSpace ℝ (Fin n)) :
    |fderiv ℝ (fderiv ℝ f) p v w| ≤
      Real.sqrt (fderiv ℝ (fderiv ℝ f) p v v) * Real.sqrt (fderiv ℝ (fderiv ℝ f) p w w) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hnonneg p v)]
  exact Real.sqrt_le_sqrt (hessian_cauchy_schwarz hf hnonneg p v w)

/-- Young's inequality for a positive semidefinite Hessian `D²f(p)`:
`2 * |D²f(p)(v, w)| ≤ D²f(p)(v, v) + D²f(p)(w, w)`. -/
theorem two_mul_abs_hessian_le_young {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (p v w : EuclideanSpace ℝ (Fin n)) :
    2 * |fderiv ℝ (fderiv ℝ f) p v w| ≤
      fderiv ℝ (fderiv ℝ f) p v v + fderiv ℝ (fderiv ℝ f) p w w := by
  have hcs := abs_hessian_le_sqrt_mul_sqrt hf hnonneg p v w
  have hy := two_mul_le_add_sq
    (Real.sqrt (fderiv ℝ (fderiv ℝ f) p v v)) (Real.sqrt (fderiv ℝ (fderiv ℝ f) p w w))
  rw [Real.sq_sqrt (hnonneg p v), Real.sq_sqrt (hnonneg p w)] at hy
  linarith

end HessianInequalities

/-! ### Part 3: Weighted directional Caccioppoli inequalities -/

section WeightedDirectionalCaccioppoli

variable {n : ℕ}

private lemma hasGradientAt_mul_real {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {g' h' x : EuclideanSpace ℝ (Fin n)}
    (hg : HasGradientAt g g' x) (hh : HasGradientAt h h' x) :
    HasGradientAt (fun y ↦ g y * h y) (g x • h' + h x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg hh ⊢
  refine (hg.mul hh).congr_fderiv ?_
  ext v; simp [add_comm]

private lemma hasGradientAt_sq_real {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {g' x : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ g y ^ 2) ((2 * g x) • g') x := by
  have hm := hasGradientAt_mul_real hg hg
  have hvec : g x • g' + g x • g' = (2 * g x) • g' := by module
  simpa only [sq, hvec] using hm

private lemma contDiff_one_partial_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin n) :
    ContDiff ℝ 1 (fun x ↦ ∇ u x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
    (hu.gradient_right (m := 1) le_rfl)

private lemma contDiff_one_comp_directionalWeight {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1)) :
    ContDiff ℝ 1 (fun x ↦ Φ (directionalWeight u i x)) := by
  have hw_cd : ContDiff ℝ 1 (fun x ↦ ∇ u x i) := contDiff_one_partial_gradient hu i
  have hg_cd : ContDiff ℝ 1 (directionalWeight u i) := by
    rw [directionalWeight_def]; exact contDiff_const.add (hw_cd.pow 2)
  have hfd : ∀ x, HasFDerivAt (fun y ↦ Φ (directionalWeight u i y))
      (Φ' (directionalWeight u i x) • fderiv ℝ (directionalWeight u i) x) x := fun x ↦
    (hΦ _ (one_le_directionalWeight u i x)).comp_hasFDerivAt x
      (hg_cd.differentiable one_ne_zero x).hasFDerivAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hfd x).differentiableAt, ?_⟩
  have hfd_eq : fderiv ℝ (fun y ↦ Φ (directionalWeight u i y)) =
      fun x ↦ Φ' (directionalWeight u i x) • fderiv ℝ (directionalWeight u i) x :=
    funext fun x ↦ (hfd x).fderiv
  rw [hfd_eq]
  exact (hΦ'.comp_continuous hg_cd.continuous (one_le_directionalWeight u i)).smul
    (hg_cd.continuous_fderiv one_ne_zero)

/-- Exact gradient formula for the weighted directional test function
`ψ x = η x ^ 2 * ∇ u x i * Φ (directionalWeight u i x)`. -/
theorem gradient_directionalWeight_mul_sq_cutoff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ 1 η)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ η y ^ 2 * ∇ u y i * Φ (directionalWeight u i y)) x =
      (η x ^ 2 * (Φ (directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x))) • ∇ (fun y ↦ ∇ u y i) x +
      (2 * η x * ∇ u x i * Φ (directionalWeight u i x)) • ∇ η x := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∇ u y i
  have hw_cd : ContDiff ℝ 1 w := contDiff_one_partial_gradient hu i
  have hη_grad : HasGradientAt η (∇ η x) x := (hη.differentiable one_ne_zero x).hasGradientAt
  have hη2_grad : HasGradientAt (fun y ↦ η y ^ 2) ((2 * η x) • ∇ η x) x :=
    hasGradientAt_sq_real hη_grad
  have hw_grad : HasGradientAt w (∇ w x) x := (hw_cd.differentiable one_ne_zero x).hasGradientAt
  have hw2_grad : HasGradientAt (fun y ↦ w y ^ 2) ((2 * w x) • ∇ w x) x :=
    hasGradientAt_sq_real hw_grad
  have hΓ_grad : HasGradientAt (directionalWeight u i) ((2 * w x) • ∇ w x) x := by
    rw [directionalWeight_def, hasGradientAt_iff_hasFDerivAt]
    simpa using hw2_grad.hasFDerivAt
  have hΦΓ_grad : HasGradientAt (fun y ↦ Φ (directionalWeight u i y))
      ((2 * w x * Φ' (directionalWeight u i x)) • ∇ w x) x := by
    have hc := (hΦ _ (one_le_directionalWeight u i x)).comp_hasGradientAt hΓ_grad
    simpa only [comp_def, smul_smul, mul_comm (Φ' _) (2 * w x)] using hc
  have hprod1 : HasGradientAt (fun y ↦ w y * Φ (directionalWeight u i y))
      ((Φ (directionalWeight u i x) + 2 * w x ^ 2 * Φ' (directionalWeight u i x)) • ∇ w x) x := by
    have hm := hasGradientAt_mul_real hw_grad hΦΓ_grad
    have hvec : w x • ((2 * w x * Φ' (directionalWeight u i x)) • ∇ w x) +
        Φ (directionalWeight u i x) • ∇ w x =
        (Φ (directionalWeight u i x) + 2 * w x ^ 2 * Φ' (directionalWeight u i x)) • ∇ w x := by
      module
    rwa [hvec] at hm
  have hprod2 : HasGradientAt (fun y ↦ η y ^ 2 * (w y * Φ (directionalWeight u i y)))
      ((η x ^ 2 * (Φ (directionalWeight u i x) +
        2 * w x ^ 2 * Φ' (directionalWeight u i x))) • ∇ w x +
        (2 * η x * w x * Φ (directionalWeight u i x)) • ∇ η x) x := by
    have hm := hasGradientAt_mul_real hη2_grad hprod1
    have hvec : η x ^ 2 • ((Φ (directionalWeight u i x) +
          2 * w x ^ 2 * Φ' (directionalWeight u i x)) • ∇ w x) +
        (w x * Φ (directionalWeight u i x)) • ((2 * η x) • ∇ η x) =
        (η x ^ 2 * (Φ (directionalWeight u i x) +
          2 * w x ^ 2 * Φ' (directionalWeight u i x))) • ∇ w x +
        (2 * η x * w x * Φ (directionalWeight u i x)) • ∇ η x := by
      module
    rwa [hvec] at hm
  simpa only [mul_assoc] using hprod2.gradient

private lemma continuous_hessian_pair {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (v₁ x) (v₂ x)) := by
  have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  exact ((hfd2.comp (hu.continuous_gradient two_ne_zero)).clm_apply hv₁).clm_apply hv₂

private lemma hasCompactSupport_sq {α : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : HasCompactSupport α) : HasCompactSupport (fun x ↦ α x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hα.isCompact fun x hx ↦
    subset_tsupport α fun h0 ↦ hx (by simp [h0])

private lemma integrable_of_continuous_mul_hasCompactSupport
    {α β : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (hsupp : HasCompactSupport α) :
    Integrable (fun x ↦ α x * β x) :=
  (hα.mul hβ).integrable_of_hasCompactSupport hsupp.mul_right

private lemma integrable_of_continuous_mul_gradient_hasCompactSupport
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη_supp : HasCompactSupport η)
    {α : EuclideanSpace ℝ (Fin n) → ℝ} (hα : Continuous α)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : Continuous (fun x ↦ β x (∇ η x))) (hβ0 : ∀ x, β x 0 = 0) :
    Integrable (fun x ↦ α x * β x (∇ η x)) := by
  refine (hα.mul hβ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hη_supp.gradient.isCompact fun x hx ↦ ?_)
  exact subset_tsupport (∇ η) fun h0 ↦ hx (by simp [h0, hβ0 x])

private lemma integrable_weighted_hessian_self
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    Integrable (fun x ↦ η x ^ 2 * (Φ (directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) := by
  have hw_cd : ContDiff ℝ 1 (fun y ↦ ∇ u y i) := contDiff_one_partial_gradient hu i
  have hΦ_cd : ContDiff ℝ 1 (fun y ↦ Φ (directionalWeight u i y)) :=
    contDiff_one_comp_directionalWeight hu i hΦ hΦ'
  have hΓ_cont : Continuous (directionalWeight u i) := by
    rw [directionalWeight_def]; exact continuous_const.add (hw_cd.continuous.pow 2)
  have hΦ'_cont : Continuous (fun x ↦ Φ' (directionalWeight u i x)) :=
    hΦ'.comp_continuous hΓ_cont (one_le_directionalWeight u i)
  have hhess_ww : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x)
      (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) :=
    continuous_hessian_pair hf hu (hw_cd.continuous_gradient one_ne_zero)
      (hw_cd.continuous_gradient one_ne_zero)
  have hmul : (fun x ↦ η x ^ 2 * (Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) =
      fun x ↦ η x ^ 2 * ((Φ (directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) := by
    ext x; ring
  rw [hmul]
  exact integrable_of_continuous_mul_hasCompactSupport (hη.continuous.pow 2)
    ((hΦ_cd.continuous.add ((continuous_const.mul (hw_cd.continuous.pow 2)).mul hΦ'_cont)).mul
      hhess_ww)
    (hasCompactSupport_sq hη_supp)

private lemma integrable_weighted_hessian_of_le
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω_meas : AEStronglyMeasurable ω volume)
    (hω_nonneg : ∀ x, 0 ≤ ω x)
    (hω_le : ∀ x, ω x ≤ Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) :
    Integrable (fun x ↦ η x ^ 2 * ω x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) := by
  have hw_cd : ContDiff ℝ 1 (fun y ↦ ∇ u y i) := contDiff_one_partial_gradient hu i
  have hhess_ww : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x)
      (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) :=
    continuous_hessian_pair hf hu (hw_cd.continuous_gradient one_ne_zero)
      (hw_cd.continuous_gradient one_ne_zero)
  have hmeas : AEStronglyMeasurable (fun x ↦ η x ^ 2 * ω x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) volume :=
    ((hη.continuous.pow 2).aestronglyMeasurable.mul hω_meas).mul hhess_ww.aestronglyMeasurable
  refine (integrable_weighted_hessian_self hf hu i hΦ hΦ' hη hη_supp).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ η x ^ 2 * ω x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hω_nonneg x)) (hnonneg _ _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hω_le x) (sq_nonneg _)) (hnonneg _ _)

private lemma integrable_abs_weighted_hessian_cutoff
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    Integrable (fun x ↦ |η x| * |∇ u x i| * |Φ (directionalWeight u i x)| *
        |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ η x)|) := by
  have hw_cd : ContDiff ℝ 1 (fun y ↦ ∇ u y i) := contDiff_one_partial_gradient hu i
  have hΦ_cd : ContDiff ℝ 1 (fun y ↦ Φ (directionalWeight u i y)) :=
    contDiff_one_comp_directionalWeight hu i hΦ hΦ'
  have hhess_wη : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x)
      (∇ (fun y ↦ ∇ u y i) x) (∇ η x)) :=
    continuous_hessian_pair hf hu (hw_cd.continuous_gradient one_ne_zero)
      (hη.continuous_gradient one_ne_zero)
  exact integrable_of_continuous_mul_gradient_hasCompactSupport
    (β := fun x v ↦ |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) v|)
    hη_supp ((hη.continuous.abs.mul hw_cd.continuous.abs).mul hΦ_cd.continuous.abs)
    hhess_wη.abs (fun x ↦ by rw [map_zero, abs_zero])

private lemma integrable_cutoff_grad_hessian
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω_cont : Continuous ω) (hω_pos : ∀ x, 0 < ω x) :
    Integrable (fun x ↦ (∇ u x i) ^ 2 * (Φ (directionalWeight u i x) ^ 2 / ω x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := by
  have hw_cd : ContDiff ℝ 1 (fun y ↦ ∇ u y i) := contDiff_one_partial_gradient hu i
  have hΦ_cd : ContDiff ℝ 1 (fun y ↦ Φ (directionalWeight u i y)) :=
    contDiff_one_comp_directionalWeight hu i hΦ hΦ'
  have hhess_ηη : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) :=
    continuous_hessian_pair hf hu (hη.continuous_gradient one_ne_zero)
      (hη.continuous_gradient one_ne_zero)
  exact integrable_of_continuous_mul_gradient_hasCompactSupport hη_supp
    ((hw_cd.continuous.pow 2).mul
      ((hΦ_cd.continuous.pow 2).div hω_cont fun x ↦ (hω_pos x).ne'))
    hhess_ηη (fun x ↦ by simp)

private lemma caccioppoli_directional_bilinear_aux {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∫ x, η x ^ 2 * (Φ (directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) =
      - (2 * ∫ x, η x * ∇ u x i * Φ (directionalWeight u i x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ η x)) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∇ u y i
  have hw_cd : ContDiff ℝ 1 w := contDiff_one_partial_gradient hu i
  have hΦ_cd : ContDiff ℝ 1 (fun y ↦ Φ (directionalWeight u i y)) :=
    contDiff_one_comp_directionalWeight hu i hΦ hΦ'
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η y ^ 2 * w y * Φ (directionalWeight u i y)
  have hψ_cd : ContDiff ℝ 1 ψ := ((hη.pow 2).mul hw_cd).mul hΦ_cd
  have hψ_supp : HasCompactSupport ψ := (hasCompactSupport_sq hη_supp).mul_right.mul_right
  have hel := integral_hessian_gradient_partial_eq_zero hf hu hsol i hψ_cd hψ_supp
  have hgrad_ψ := gradient_directionalWeight_mul_sq_cutoff hu i hΦ hη
  have hsplit : ∀ x,
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ ψ x) =
        η x ^ 2 * (Φ (directionalWeight u i x) +
          2 * w x ^ 2 * Φ' (directionalWeight u i x)) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x) +
        2 * (η x * w x * Φ (directionalWeight u i x) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)) := fun x ↦ by
    rw [hgrad_ψ x, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  change (∫ x, fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ ψ x)) = 0 at hel
  simp_rw [hsplit] at hel
  have hint1 := integrable_weighted_hessian_self hf hu i hΦ hΦ' hη hη_supp
  have hhess_wη : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)) :=
    continuous_hessian_pair hf hu (hw_cd.continuous_gradient one_ne_zero)
      (hη.continuous_gradient one_ne_zero)
  have hint2 : Integrable (fun x ↦ 2 * (η x * w x * Φ (directionalWeight u i x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x))) :=
    (integrable_of_continuous_mul_gradient_hasCompactSupport
      (β := fun x v ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) v) hη_supp
      ((hη.continuous.mul hw_cd.continuous).mul hΦ_cd.continuous)
      hhess_wη (fun x ↦ map_zero _)).const_mul 2
  rw [integral_add hint1 hint2, integral_const_mul] at hel
  exact eq_neg_of_add_eq_zero_left hel

/-- Bilinear weighted directional Caccioppoli inequality: for `C²` convex `f` and a `C²` solution
`u` of `variationalDivOp f u = 0`, any admissible weight `0 ≤ ω ≤ Φ(Γᵢ) + 2 (∂ᵢ u)² Φ'(Γᵢ)`
satisfies
`∫ η² ω D²f(∇ u)(∇ ∂ᵢ u, ∇ ∂ᵢ u) ≤ 2 ∫ |η| |∂ᵢ u| |Φ(Γᵢ)| |D²f(∇ u)(∇ ∂ᵢ u, ∇ η)|`. -/
theorem caccioppoli_directional_bilinear_le {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω_nonneg : ∀ x, 0 ≤ ω x)
    (hω_le : ∀ x, ω x ≤ Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) :
    ∫ x, η x ^ 2 * ω x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) ≤
      2 * ∫ x, |η x| * |∇ u x i| * |Φ (directionalWeight u i x)| *
        |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ η x)| := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∇ u y i
  let gFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    η x ^ 2 * ω x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  let majFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    η x ^ 2 * (Φ (directionalWeight u i x) + 2 * w x ^ 2 * Φ' (directionalWeight u i x)) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  let rhsFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |η x| * |w x| * |Φ (directionalWeight u i x)| *
      |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)|
  have hrhs_nn : 0 ≤ 2 * ∫ x, rhsFn x :=
    mul_nonneg zero_le_two (integral_nonneg fun x ↦ by dsimp [rhsFn]; positivity)
  by_cases hmeas : AEStronglyMeasurable gFn volume
  · have hmaj_int := integrable_weighted_hessian_self hf hu i hΦ hΦ' hη hη_supp
    have hlhs_int : Integrable gFn volume := hmaj_int.mono' hmeas (ae_of_all _ fun x ↦ by
      have hnn : 0 ≤ gFn x := mul_nonneg (mul_nonneg (sq_nonneg _) (hω_nonneg x)) (hnonneg _ _)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hω_le x) (sq_nonneg _)) (hnonneg _ _))
    have hle_maj : ∀ x, gFn x ≤ majFn x := fun x ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hω_le x) (sq_nonneg (η x)))
        (hnonneg (∇ u x) (∇ w x))
    have h1 : (∫ x, gFn x) ≤ ∫ x, majFn x := integral_mono hlhs_int hmaj_int hle_maj
    have hid := caccioppoli_directional_bilinear_aux hf hu hsol i hΦ hΦ' hη hη_supp
    change (∫ x, majFn x) = - (2 * ∫ x, η x * w x * Φ (directionalWeight u i x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)) at hid
    have hneg : - (2 * ∫ x, η x * w x * Φ (directionalWeight u i x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)) ≤
        |2 * ∫ x, η x * w x * Φ (directionalWeight u i x) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)| := neg_le_abs _
    rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hneg
    have h2 : (∫ x, majFn x) ≤
        2 * |∫ x, η x * w x * Φ (directionalWeight u i x) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)| := by linarith
    have h3 : |∫ x, η x * w x * Φ (directionalWeight u i x) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)| ≤
        ∫ x, rhsFn x := by
      refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp [rhsFn]; simp only [abs_mul]
    linarith
  · rw [integral_undef (fun hi ↦ hmeas hi.aestronglyMeasurable)]; exact hrhs_nn

private lemma quadratic_integral_cauchy_schwarz {s : Set (EuclideanSpace ℝ (Fin n))}
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF2 : IntegrableOn (fun x ↦ F x ^ 2) s) (hG2 : IntegrableOn (fun x ↦ G x ^ 2) s)
    (hFG : IntegrableOn (fun x ↦ F x * G x) s) :
    (∫ x in s, F x * G x) ^ 2 ≤ (∫ x in s, F x ^ 2) * (∫ x in s, G x ^ 2) := by
  refine sq_le_mul_of_quadratic_nonneg (integral_nonneg fun x ↦ sq_nonneg (G x)) fun t ↦ ?_
  have h1 : IntegrableOn (fun x ↦ 2 * t * (F x * G x)) s := hFG.const_mul (2 * t)
  have h2 : IntegrableOn (fun x ↦ t ^ 2 * G x ^ 2) s := hG2.const_mul (t ^ 2)
  have h12 : IntegrableOn (fun x ↦ F x ^ 2 + 2 * t * (F x * G x)) s := hF2.add h1
  have h0 : (0 : ℝ) ≤ ∫ x in s, (F x ^ 2 + 2 * t * (F x * G x)) + t ^ 2 * G x ^ 2 :=
    integral_nonneg fun x ↦ by rw [Pi.zero_apply]; nlinarith [sq_nonneg (F x + t * G x)]
  rw [integral_add h12 h2, integral_add hF2 h1, integral_const_mul, integral_const_mul] at h0
  linarith

/-- Cauchy–Schwarz weighted directional Caccioppoli inequality on `Function.support (∇ η)`
for continuous strictly positive weights `ω ≤ Φ(Γᵢ) + 2 (∂ᵢ u)² Φ'(Γᵢ)` when `Φ(Γᵢ) ≥ 0`. -/
theorem caccioppoli_directional_cauchy_schwarz_le {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    (hΦ_nonneg : ∀ x, 0 ≤ Φ (directionalWeight u i x))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x)
    (hω_le : ∀ x, ω x ≤ Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) :
    (∫ x, η x ^ 2 * ω x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) ^ 2 ≤
      4 * (∫ x in Function.support (∇ η), η x ^ 2 * ω x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) *
      (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
        (Φ (directionalWeight u i x) ^ 2 / ω x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∇ u y i
  have hw_cd : ContDiff ℝ 1 w := contDiff_one_partial_gradient hu i
  have hΦ_cd : ContDiff ℝ 1 (fun y ↦ Φ (directionalWeight u i y)) :=
    contDiff_one_comp_directionalWeight hu i hΦ hΦ'
  have hhess_ww : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) :=
    continuous_hessian_pair hf hu (hw_cd.continuous_gradient one_ne_zero)
      (hw_cd.continuous_gradient one_ne_zero)
  have hhess_ηη : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) :=
    continuous_hessian_pair hf hu (hη.continuous_gradient one_ne_zero)
      (hη.continuous_gradient one_ne_zero)
  let s : Set (EuclideanSpace ℝ (Fin n)) := Function.support (∇ η)
  let gFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    η x ^ 2 * ω x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  let kFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    w x ^ 2 * (Φ (directionalWeight u i x) ^ 2 / ω x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  let rhsFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |η x| * |w x| * |Φ (directionalWeight u i x)| *
      |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)|
  have hg_int : Integrable gFn := integrable_weighted_hessian_of_le hf hu hnonneg i hΦ hΦ' hη
    hη_supp hω_cont.aestronglyMeasurable (fun x ↦ (hω_pos x).le) hω_le
  have hk_int : Integrable kFn :=
    integrable_cutoff_grad_hessian hf hu i hΦ hΦ' hη hη_supp hω_cont hω_pos
  have hrhs_int := integrable_abs_weighted_hessian_cutoff hf hu i hΦ hΦ' hη hη_supp
  have hrhs_supp : (∫ x, rhsFn x) = ∫ x in s, rhsFn x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    dsimp [rhsFn]; simp [notMem_support.mp hx]
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |η x| * Real.sqrt (ω x) * Real.sqrt (fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x))
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |w x| * (Φ (directionalWeight u i x) / Real.sqrt (ω x)) *
      Real.sqrt (fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x))
  have hF2_eq : (fun x ↦ F x ^ 2) = gFn := by
    ext x; dsimp [F, gFn]
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hω_pos x).le,
      Real.sq_sqrt (hnonneg (∇ u x) (∇ w x))]
  have hG2_eq : (fun x ↦ G x ^ 2) = kFn := by
    ext x; dsimp [G, kFn]
    rw [mul_pow, mul_pow, sq_abs, div_pow, Real.sq_sqrt (hω_pos x).le,
      Real.sq_sqrt (hnonneg (∇ u x) (∇ η x))]
  have hFG_meas : AEStronglyMeasurable (fun x ↦ F x * G x) (volume.restrict s) :=
    (((hη.continuous.abs.mul hω_cont.sqrt).mul hhess_ww.sqrt).mul
      ((hw_cd.continuous.abs.mul (hΦ_cd.continuous.div hω_cont.sqrt fun x ↦
        (Real.sqrt_pos.mpr (hω_pos x)).ne')).mul hhess_ηη.sqrt)).aestronglyMeasurable.restrict
  have hF2_int : IntegrableOn (fun x ↦ F x ^ 2) s := by rw [hF2_eq]; exact hg_int.integrableOn
  have hG2_int : IntegrableOn (fun x ↦ G x ^ 2) s := by
    rw [hG2_eq]; exact hk_int.integrableOn
  have hFG_int : IntegrableOn (fun x ↦ F x * G x) s := by
    refine (hF2_int.add hG2_int).mono' hFG_meas (ae_of_all _ fun x ↦ ?_)
    have hFG_nn : 0 ≤ F x * G x :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (hΦ_nonneg x) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg hFG_nn]
    change F x * G x ≤ F x ^ 2 + G x ^ 2
    nlinarith [sq_nonneg (F x - G x), sq_nonneg (F x), sq_nonneg (G x)]
  have hrhs_le_FG : ∀ x, rhsFn x ≤ F x * G x := fun x ↦ by
    dsimp [rhsFn, F, G]
    have hcs := abs_hessian_le_sqrt_mul_sqrt hf hnonneg (∇ u x) (∇ w x) (∇ η x)
    have hsqrt_pos : 0 < Real.sqrt (ω x) := Real.sqrt_pos.mpr (hω_pos x)
    have hmul_le : |η x| * |w x| * |Φ (directionalWeight u i x)| *
        |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)| ≤
        |η x| * |w x| * Φ (directionalWeight u i x) *
          (Real.sqrt (fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) *
            Real.sqrt (fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x))) := by
      rw [abs_of_nonneg (hΦ_nonneg x)]
      exact mul_le_mul_of_nonneg_left hcs
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hΦ_nonneg x))
    refine hmul_le.trans_eq ?_
    field_simp [hsqrt_pos.ne']
  have hbilin := caccioppoli_directional_bilinear_le hf hu hnonneg hsol i hΦ hΦ' hη hη_supp
    (fun x ↦ (hω_pos x).le) hω_le
  change (∫ x, gFn x) ≤ 2 * ∫ x, rhsFn x at hbilin
  rw [hrhs_supp] at hbilin
  have hint_FG : (∫ x in s, rhsFn x) ≤ ∫ x in s, F x * G x :=
    integral_mono hrhs_int.integrableOn hFG_int hrhs_le_FG
  have hIg_nn : 0 ≤ ∫ x, gFn x :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hω_pos x).le) (hnonneg _ _)
  have hsq1 : (∫ x, gFn x) ^ 2 ≤ (2 * ∫ x in s, F x * G x) ^ 2 :=
    pow_le_pow_left₀ hIg_nn (hbilin.trans (mul_le_mul_of_nonneg_left hint_FG zero_le_two)) 2
  have hcs_int := quadratic_integral_cauchy_schwarz hF2_int hG2_int hFG_int
  rw [hF2_eq, hG2_eq] at hcs_int
  calc (∫ x, gFn x) ^ 2
      ≤ (2 * ∫ x in s, F x * G x) ^ 2 := hsq1
    _ = 4 * (∫ x in s, F x * G x) ^ 2 := by ring
    _ ≤ 4 * ((∫ x in s, gFn x) * (∫ x in s, kFn x)) :=
        mul_le_mul_of_nonneg_left hcs_int (by norm_num)
    _ = 4 * (∫ x in s, gFn x) * (∫ x in s, kFn x) := by ring

/-- Absorbed quadratic weighted directional Caccioppoli inequality for continuous strictly
positive weights `ω ≤ Φ(Γᵢ) + 2 (∂ᵢ u)² Φ'(Γᵢ)`. -/
theorem caccioppoli_directional_quadratic_le {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (i : Fin n) {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t) (hΦ' : ContinuousOn Φ' (Set.Ici 1))
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x)
    (hω_le : ∀ x, ω x ≤ Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x)) :
    ∫ x, η x ^ 2 * ω x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) ≤
      4 * ∫ x, (∇ u x i) ^ 2 * (Φ (directionalWeight u i x) ^ 2 / ω x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∇ u y i
  let gFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    η x ^ 2 * ω x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  let kFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    w x ^ 2 * (Φ (directionalWeight u i x) ^ 2 / ω x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  let rhsFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |η x| * |w x| * |Φ (directionalWeight u i x)| *
      |fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x)|
  have hg_int : Integrable gFn := integrable_weighted_hessian_of_le hf hu hnonneg i hΦ hΦ' hη
    hη_supp hω_cont.aestronglyMeasurable (fun x ↦ (hω_pos x).le) hω_le
  have hk_int : Integrable kFn :=
    integrable_cutoff_grad_hessian hf hu i hΦ hΦ' hη hη_supp hω_cont hω_pos
  have hrhs_int := integrable_abs_weighted_hessian_cutoff hf hu i hΦ hΦ' hη hη_supp
  have hpt : ∀ x, 2 * rhsFn x ≤ (1 / 2 : ℝ) * gFn x + 2 * kFn x := fun x ↦ by
    let a : ℝ := (1 / Real.sqrt 2) * |η x| * Real.sqrt (ω x)
    let b : ℝ := Real.sqrt 2 * |w x| * (|Φ (directionalWeight u i x)| / Real.sqrt (ω x))
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hy := two_mul_abs_hessian_le_young hf hnonneg (∇ u x) (a • ∇ w x) (b • ∇ η x)
    simp only [map_smul, smul_apply, smul_eq_mul] at hy
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrtω : (Real.sqrt (ω x)) ^ 2 = ω x := Real.sq_sqrt (hω_pos x).le
    have hab_eq : |b * (a * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ η x))| = rhsFn x := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hb_nn ha_nn)]
      dsimp [a, b, rhsFn]
      have hne : Real.sqrt (ω x) ≠ 0 := (Real.sqrt_pos.mpr (hω_pos x)).ne'
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne, hne2]
    have ha2_eq : a * (a * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) =
        (1 / 2 : ℝ) * gFn x := by
      have hring : a * (a * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) =
          (1 / (Real.sqrt 2) ^ 2) * (|η x| ^ 2 * (Real.sqrt (ω x)) ^ 2 *
            fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) := by dsimp [a]; ring
      rw [hring, hsqrt2, hsqrtω, sq_abs]
    have hb2_eq : b * (b * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) =
        2 * kFn x := by
      have hring : b * (b * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) =
          (Real.sqrt 2) ^ 2 * (|w x| ^ 2 * (|Φ (directionalWeight u i x)| ^ 2 /
            (Real.sqrt (ω x)) ^ 2) *
            fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := by dsimp [b]; ring
      rw [hring, hsqrt2, hsqrtω, sq_abs, sq_abs]
    rw [hab_eq, ha2_eq, hb2_eq] at hy
    exact hy
  have hbilin := caccioppoli_directional_bilinear_le hf hu hnonneg hsol i hΦ hΦ' hη hη_supp
    (fun x ↦ (hω_pos x).le) hω_le
  change (∫ x, gFn x) ≤ 2 * ∫ x, rhsFn x at hbilin
  have hsum_int : Integrable (fun x ↦ (1 / 2 : ℝ) * gFn x + 2 * kFn x) volume :=
    (hg_int.const_mul (1 / 2 : ℝ)).add (hk_int.const_mul 2)
  have hint_pt : (2 * ∫ x, rhsFn x) ≤ ∫ x, (1 / 2 : ℝ) * gFn x + 2 * kFn x := by
    rw [← integral_const_mul]
    exact integral_mono (hrhs_int.const_mul 2) hsum_int hpt
  rw [integral_add (hg_int.const_mul (1 / 2 : ℝ)) (hk_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hint_pt
  linarith

/-- Power-weight specialization of the absorbed quadratic directional Caccioppoli inequality for
`Φ(s) = s^α` with `α > -1/2`:
`∫ η² Γᵢ^α D²f(∇ u)(∇ ∂ᵢ u, ∇ ∂ᵢ u) ≤ (4 / min 1 (1 + 2α)²) ∫ Γᵢ^(α + 1) D²f(∇ u)(∇ η, ∇ η)`. -/
theorem caccioppoli_directional_rpow_le {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (i : Fin n) {α : ℝ} (hα : -(1 / 2 : ℝ) < α)
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∫ x, η x ^ 2 * directionalWeight u i x ^ α *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) ≤
      (4 / min 1 (1 + 2 * α) ^ 2) *
        ∫ x, directionalWeight u i x ^ (α + 1) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) := by
  let cα : ℝ := min 1 (1 + 2 * α)
  have hcα_pos : 0 < cα := lt_min zero_lt_one (by linarith)
  let Φ : ℝ → ℝ := fun s ↦ s ^ α
  let Φ' : ℝ → ℝ := fun s ↦ α * s ^ (α - 1)
  have hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))
  have hΦ' : ContinuousOn Φ' (Set.Ici 1) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0))
  have hw_cd : ContDiff ℝ 1 (fun y ↦ ∇ u y i) := contDiff_one_partial_gradient hu i
  have hΓ_cont : Continuous (directionalWeight u i) := by
    rw [directionalWeight_def]; exact continuous_const.add (hw_cd.continuous.pow 2)
  have hΓ_pos : ∀ x, 0 < directionalWeight u i x := directionalWeight_pos u i
  let ω : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ cα * directionalWeight u i x ^ α
  have hω_cont : Continuous ω :=
    continuous_const.mul (hΓ_cont.rpow_const fun x ↦ Or.inl (hΓ_pos x).ne')
  have hω_pos : ∀ x, 0 < ω x := fun x ↦
    mul_pos hcα_pos (Real.rpow_pos_of_pos (hΓ_pos x) α)
  have hω_le : ∀ x, ω x ≤ Φ (directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (directionalWeight u i x) := fun x ↦ by
    set s := directionalWeight u i x
    have hs1 : 1 ≤ s := one_le_directionalWeight u i x
    have hs_pos : 0 < s := hΓ_pos x
    have hw2_eq : (∇ u x i) ^ 2 = s - 1 := by dsimp [s]; rw [directionalWeight_apply]; ring
    have hrpow_eq : s ^ α = s * s ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hlin : cα * s ≤ s + 2 * (s - 1) * α := by
      by_cases hα0 : 0 ≤ α
      · nlinarith [min_le_left 1 (1 + 2 * α)]
      · push Not at hα0; nlinarith [min_le_right 1 (1 + 2 * α)]
    dsimp [ω, Φ, Φ']; rw [hw2_eq, hrpow_eq]
    linarith [mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hs_pos.le (α - 1))]
  have hquad := caccioppoli_directional_quadratic_le hf hu hnonneg hsol i hΦ hΦ'
    hη hη_supp hω_cont hω_pos hω_le
  have hlhs_eq : (∫ x, η x ^ 2 * ω x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) =
      cα * ∫ x, η x ^ 2 * directionalWeight u i x ^ α *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp [ω]; ring
  have hk_int := integrable_cutoff_grad_hessian hf hu i hΦ hΦ' hη hη_supp hω_cont hω_pos
  have hhess_ηη : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) :=
    continuous_hessian_pair hf hu (hη.continuous_gradient one_ne_zero)
      (hη.continuous_gradient one_ne_zero)
  have hmaj_int : Integrable (fun x ↦ cα⁻¹ * (directionalWeight u i x ^ (α + 1) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x))) :=
    (integrable_of_continuous_mul_gradient_hasCompactSupport hη_supp
      (hΓ_cont.rpow_const fun x ↦ Or.inl (hΓ_pos x).ne') hhess_ηη (fun x ↦ by simp)).const_mul
      cα⁻¹
  have hrhs_pt : ∀ x, (∇ u x i) ^ 2 * (Φ (directionalWeight u i x) ^ 2 / ω x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) ≤
      cα⁻¹ * (directionalWeight u i x ^ (α + 1) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := fun x ↦ by
    set s := directionalWeight u i x
    have hs_pos : 0 < s := hΓ_pos x
    have hw2_le : (∇ u x i) ^ 2 ≤ s := by dsimp [s]; rw [directionalWeight_apply]; linarith
    have hs_ne : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
    have hdiv_eq : (s ^ α) ^ 2 / (cα * s ^ α) = cα⁻¹ * s ^ α := by
      field_simp [hcα_pos.ne', hs_ne]
    have hpow_eq : s * (cα⁻¹ * s ^ α) = cα⁻¹ * s ^ (α + 1) := by
      rw [Real.rpow_add hs_pos, Real.rpow_one]; ring
    have hle_cα_mul : (∇ u x i) ^ 2 * (cα⁻¹ * s ^ α) ≤ cα⁻¹ * s ^ (α + 1) :=
      (mul_le_mul_of_nonneg_right hw2_le (by positivity)).trans_eq hpow_eq
    rw [← mul_assoc] at hle_cα_mul
    dsimp [Φ, ω]; rw [hdiv_eq]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle_cα_mul (hnonneg (∇ u x) (∇ η x))
  have hrhs_int := integral_mono hk_int hmaj_int hrhs_pt
  rw [integral_const_mul] at hrhs_int
  rw [hlhs_eq] at hquad
  have hle_cα : cα * ∫ x, η x ^ 2 * directionalWeight u i x ^ α *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x) ≤
      (4 * cα⁻¹) * ∫ x, directionalWeight u i x ^ (α + 1) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) := by linarith
  rw [← le_div_iff₀' hcα_pos] at hle_cα
  refine hle_cα.trans_eq ?_
  dsimp [cα]; field_simp [hcα_pos.ne']

end WeightedDirectionalCaccioppoli

/-! ### Part 4: Scaled radial bump cutoff family -/

section RadialBumpCutoff

variable {n : ℕ}

private noncomputable def unitRadialBump (n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private lemma unitRadialBump_rIn : (unitRadialBump n).rIn = 1 := rfl

private lemma unitRadialBump_rOut : (unitRadialBump n).rOut = 2 := rfl

/-- Smooth radial cutoff `η_R(x) = χ(R⁻¹ • x)` on `EuclideanSpace ℝ (Fin n)` equal to `1`
on `B_R(0)` and supported in `B_{2R}(0)` for `R > 0`. -/
noncomputable def radialBumpCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  unitRadialBump n (R⁻¹ • x)

/-- Function-level unfolding identity for `DirectionalCaccioppoli.radialBumpCutoff`. -/
theorem radialBumpCutoff_def (R : ℝ) :
    radialBumpCutoff (n := n) R = fun x ↦
      (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (R⁻¹ • x) := by
  ext x; rw [radialBumpCutoff, unitRadialBump]

/-- Pointwise evaluation formula for `DirectionalCaccioppoli.radialBumpCutoff`. -/
@[simp, grind =]
theorem radialBumpCutoff_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialBumpCutoff R x =
      (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (R⁻¹ • x) := by
  rw [radialBumpCutoff, unitRadialBump]

/-- Smoothness of `DirectionalCaccioppoli.radialBumpCutoff R` of any order `m : ℕ∞`. -/
theorem contDiff_radialBumpCutoff {m : ℕ∞} (R : ℝ) :
    ContDiff ℝ m (radialBumpCutoff (n := n) R) := by
  rw [radialBumpCutoff_def]
  exact (unitRadialBump n).contDiff.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)

/-- Compact support of `DirectionalCaccioppoli.radialBumpCutoff R` for `R > 0`. -/
theorem hasCompactSupport_radialBumpCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBumpCutoff (n := n) R) := by
  rw [radialBumpCutoff_def]
  exact (unitRadialBump n).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

/-- Nonnegativity `0 ≤ radialBumpCutoff R x`. -/
theorem radialBumpCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialBumpCutoff R x := by
  rw [radialBumpCutoff_apply]; exact (unitRadialBump n).nonneg

/-- Upper bound `radialBumpCutoff R x ≤ 1`. -/
theorem radialBumpCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialBumpCutoff R x ≤ 1 := by
  rw [radialBumpCutoff_apply]; exact (unitRadialBump n).le_one

/-- `radialBumpCutoff R x = 1` on `B_R(0)`. -/
theorem radialBumpCutoff_eq_one_of_norm_lt {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < R) :
    radialBumpCutoff R x = 1 := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  rw [radialBumpCutoff_apply]
  refine (unitRadialBump n).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    inv_mul_le_iff₀ hR, unitRadialBump_rIn, mul_one]
  exact hx.le

/-- `radialBumpCutoff R x = 0` outside `B_{2R}(0)` for `R > 0`. -/
theorem radialBumpCutoff_eq_zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 2 * R ≤ ‖x‖) :
    radialBumpCutoff R x = 0 := by
  rw [radialBumpCutoff_apply]
  refine (unitRadialBump n).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    le_inv_mul_iff₀ hR, unitRadialBump_rOut]
  linarith

/-- Vanishing of `∇ (radialBumpCutoff R) x` on `B_R(0)`. -/
theorem gradient_radialBumpCutoff_eq_zero_of_norm_lt {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < R) :
    ∇ (radialBumpCutoff R) x = 0 := by
  have hev : radialBumpCutoff R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact radialBumpCutoff_eq_one_of_norm_lt (mem_ball_zero_iff.mp hy)
  rw [hev.gradient_eq, gradient_fun_const]

/-- Vanishing of `∇ (radialBumpCutoff R) x` outside `closedBall 0 (2 * R)` for `R > 0`. -/
theorem gradient_radialBumpCutoff_eq_zero_of_two_mul_lt_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 2 * R < ‖x‖) :
    ∇ (radialBumpCutoff R) x = 0 := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 2 * R < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hev : radialBumpCutoff R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y (hy : 2 * R < ‖y‖)
    exact radialBumpCutoff_eq_zero_of_two_mul_le_norm hR hy.le
  rw [hev.gradient_eq, gradient_fun_const]

/-- Support inclusion `Function.support (∇ (radialBumpCutoff R)) ⊆ closedBall 0 (2 * R) \ ball 0 R`
for `R > 0`. -/
theorem support_gradient_radialBumpCutoff_subset {R : ℝ} (hR : 0 < R) :
    Function.support (∇ (radialBumpCutoff (n := n) R)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R := by
  intro x hx
  refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hball ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    exact hx (gradient_radialBumpCutoff_eq_zero_of_two_mul_lt_norm hR hgt)
  · exact hx (gradient_radialBumpCutoff_eq_zero_of_norm_lt (mem_ball_zero_iff.mp hball))

/-- Uniform `O(R⁻¹)` gradient norm bound `‖∇ (radialBumpCutoff R) x‖ ≤ C / R` for all `R > 0`. -/
theorem exists_bound_norm_gradient_radialBumpCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖∇ (radialBumpCutoff R) x‖ ≤ C / R := by
  have hχ_cd : ContDiff ℝ 1 (unitRadialBump n : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (unitRadialBump n).contDiff
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖∇ (unitRadialBump n : _ → ℝ) x‖) :=
    (hχ_cd.continuous_gradient one_ne_zero).norm
  obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
  refine ⟨‖∇ (unitRadialBump n : _ → ℝ) x₀‖, norm_nonneg _, fun R hR x ↦ ?_⟩
  have hfd : fderiv ℝ (radialBumpCutoff (n := n) R) x =
      R⁻¹ • fderiv ℝ (unitRadialBump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) := by
    rw [radialBumpCutoff_def]
    exact fderiv_comp_smul (f := (unitRadialBump n : EuclideanSpace ℝ (Fin n) → ℝ)) R⁻¹
  rw [norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    ← norm_gradient_eq_norm_fderiv, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hR.le
  by_cases hxK : R⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
  · exact hx₀_max hxK
  · have hnot_supp : R⁻¹ • x ∉ tsupport (unitRadialBump n : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [(unitRadialBump n).tsupport_eq]; exact hxK
    rw [gradient_of_notMem_tsupport hnot_supp, norm_zero]
    exact norm_nonneg _

end RadialBumpCutoff

/-! ### Part 5: Global integrability and annulus decay -/

section IntegrabilityAndDecay

variable {n : ℕ}

private lemma lintegral_ofReal_le_of_ball_integral_le {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_nonneg : ∀ x, 0 ≤ g x)
    {R₀ C : ℝ} (hbound : ∀ R : ℝ, R₀ ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g x) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal C := by
  let r : ℕ → ℝ := fun k ↦ max R₀ 1 + (k : ℝ)
  have hr_ge : ∀ k : ℕ, R₀ ≤ r k := fun k ↦ by
    dsimp [r]; linarith [le_max_left R₀ 1, Nat.cast_nonneg (α := ℝ) k]
  have hr_mono : Monotone r := fun j k hjk ↦ by dsimp [r]; gcongr
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ENNReal := fun k ↦
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r k)).indicator (fun x ↦ ENNReal.ofReal (g x))
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) volume := fun k ↦
    hg_loc.aestronglyMeasurable.aemeasurable.ennreal_ofReal.indicator measurableSet_ball
  have hF_mono : ∀ x, Monotone (fun k ↦ F k x) := fun x j k hjk ↦
    indicator_le_indicator_of_subset (Metric.ball_subset_ball (hr_mono hjk))
      (fun _ ↦ bot_le) x
  have hF_sup : ∀ x, (⨆ k : ℕ, F k x) = ENNReal.ofReal (g x) := fun x ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r k) := by
      rw [mem_ball_zero_iff]
      have h1 : 0 ≤ max R₀ 1 := le_trans zero_le_one (le_max_right R₀ 1)
      dsimp [r]; linarith
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · by_cases hj : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r j)
      · simp [F, hj]
      · simp [F, hj]
    · exact le_trans (le_of_eq (indicator_of_mem hx_mem (fun y ↦ ENNReal.ofReal (g y))).symm)
        (le_iSup (fun j ↦ F j x) k)
  have hlin_eq : (∫⁻ x, ENNReal.ofReal (g x)) = ∫⁻ x, ⨆ k : ℕ, F k x :=
    lintegral_congr fun x ↦ (hF_sup x).symm
  rw [hlin_eq, lintegral_iSup' hF_meas (ae_of_all _ hF_mono)]
  refine iSup_le fun k ↦ ?_
  rw [lintegral_indicator measurableSet_ball]
  have hint_ball : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r k)) :=
    (hg_loc.integrableOn_isCompact (isCompact_closedBall 0 (r k))).mono_set
      Metric.ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ball (ae_of_all _ hg_nonneg)]
  exact ENNReal.ofReal_le_ofReal (hbound (r k) (hr_ge k))

/-- Global `L¹` integrability on `EuclideanSpace ℝ (Fin n)` for a locally integrable nonnegative
function whose ball integrals are uniformly bounded for `R ≥ R₀`. -/
theorem integrable_of_ball_integral_le {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_nonneg : ∀ x, 0 ≤ g x)
    {R₀ C : ℝ} (hbound : ∀ R : ℝ, R₀ ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g x) ≤ C) :
    Integrable g volume := by
  refine ⟨hg_loc.aestronglyMeasurable, ?_⟩
  have hlin : (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal C :=
    lintegral_ofReal_le_of_ball_integral_le hg_loc hg_nonneg hbound
  have heq : (∫⁻ x, ‖g x‖ₑ) = ∫⁻ x, ENNReal.ofReal (g x) := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg x)]
  rw [HasFiniteIntegral, heq]
  exact hlin.trans_lt ENNReal.ofReal_lt_top

/-- Global integral bound `∫ x, g x ≤ C` on `EuclideanSpace ℝ (Fin n)` under uniform ball bounds
for `R ≥ R₀`. -/
theorem integral_le_of_ball_integral_le {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_nonneg : ∀ x, 0 ≤ g x)
    {R₀ C : ℝ} (hbound : ∀ R : ℝ, R₀ ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g x) ≤ C) :
    (∫ x, g x) ≤ C := by
  have hg_int := integrable_of_ball_integral_le hg_loc hg_nonneg hbound
  have hlin := lintegral_ofReal_le_of_ball_integral_le hg_loc hg_nonneg hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)] at hlin
  have hC : 0 ≤ C := (integral_nonneg hg_nonneg).trans (hbound R₀ le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlin

/-- Dyadic annulus integral decay: for any `Integrable` function `g` on `EuclideanSpace ℝ (Fin n)`,
`∫ x in closedBall 0 (2 * R) \ ball 0 R, g x → 0` as `R → ∞`. -/
theorem tendsto_annulus_integral_zero_of_integrable {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R, g x)
      atTop (𝓝 0) := by
  have hA_meas : ∀ R : ℝ,
      MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R) :=
    fun _ ↦ measurableSet_closedBall.diff measurableSet_ball
  have hint_eq : ∀ R : ℝ,
      (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R, g x) =
        ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \
          Metric.ball 0 R).indicator g x :=
    fun R ↦ (integral_indicator (hA_meas R)).symm
  simp_rw [hint_eq]
  have htend : Tendsto (fun R : ℝ ↦ ∫ x,
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R).indicator g x)
      atTop (𝓝 (∫ _, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun R ↦ hg.aestronglyMeasurable.indicator (hA_meas R))
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R
        · simp [hx]
        · simp [hx])
      hg.norm
      (Eventually.of_forall fun x ↦ ?_)
  · rw [integral_zero] at htend; exact htend
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (‖x‖ + 1)] with R hR
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff]; linarith
    exact (indicator_of_notMem
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R)
      (fun h ↦ h.2 hx_ball) g).symm

end IntegrabilityAndDecay

/-! ### Part 6: Planar Bernstein-type affine reduction -/

section PlanarBernsteinReduction

/-- Predicate asserting that `u : EuclideanSpace ℝ (Fin 2) → ℝ` is an affine planar function
`u(x) = a x₀ + b x₁ + c`. -/
def IsAffinePlanarFun (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = a * x 0 + b * x 1 + c

/-- Definitional unfolding equality for `DirectionalCaccioppoli.IsAffinePlanarFun`. -/
theorem isAffinePlanarFun_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAffinePlanarFun u =
      (∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = a * x 0 + b * x 1 + c) := by
  rw [IsAffinePlanarFun]

/-- Characterization of `DirectionalCaccioppoli.IsAffinePlanarFun`. -/
@[simp]
theorem isAffinePlanarFun_iff (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAffinePlanarFun u ↔
      ∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = a * x 0 + b * x 1 + c := by
  rw [IsAffinePlanarFun]

/-- Inner-product characterization of `DirectionalCaccioppoli.IsAffinePlanarFun`:
`IsAffinePlanarFun u ↔ ∃ a : ℝ, ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, u x = a + ⟪c, x⟫_ℝ`. -/
theorem isAffinePlanarFun_iff_exists_add_inner (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAffinePlanarFun u ↔
      ∃ a : ℝ, ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, u x = a + ⟪c, x⟫_ℝ := by
  constructor
  · rintro ⟨a, b, c₀, hu⟩
    refine ⟨c₀, WithLp.toLp 2 ![a, b], fun x ↦ ?_⟩
    rw [hu x, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial]; ring
  · rintro ⟨a, c, hu⟩
    refine ⟨c 0, c 1, a, fun x ↦ ?_⟩
    rw [hu x, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial]; ring

private lemma hessian_basis_eq_gradient_partial {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      (∇ (fun y ↦ ∇ u y k) x) j := by
  have hu_grad_diff : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hproj : HasFDerivAt (fun y ↦ ∇ u y k)
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (∇ u) x)) x :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
      hu_grad_diff.hasFDerivAt
  have h1 : (∇ (fun y ↦ ∇ u y k) x) j =
      fderiv ℝ (fun y ↦ ∇ u y k) x (EuclideanSpace.single j 1) := by
    rw [← inner_gradient_left (f := fun y ↦ ∇ u y k) (x := x) (y := EuclideanSpace.single j 1),
      EuclideanSpace.inner_single_right]; simp
  have h2 : (fun y ↦ ∇ u y k) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1) :=
    funext fun y ↦ by
      rw [← inner_gradient_left (f := u) (x := y) (y := EuclideanSpace.single k 1),
        EuclideanSpace.inner_single_right]; simp
  rw [h1, h2, (hu.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single k 1)).fderiv]
  simp

/-- Planar Bernstein-type affine reduction (inner-product form): if
`f, u : EuclideanSpace ℝ (Fin 2) → ℝ` are `C²`, `f` is strictly convex (`D²f(p)(q, q) > 0` for
`q ≠ 0`), `u` solves `variationalDivOp f u = 0`, and `∇ (∂ᵢ u) = 0` everywhere for at least one
coordinate `i : Fin 2`, then `u(x) = a + ⟪c, x⟫_ℝ` is affine on `ℝ²`. -/
theorem exists_add_inner_of_gradient_partial_eq_zero
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin 2), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (hgrad : ∃ i : Fin 2, ∀ x, ∇ (fun y ↦ ∇ u y i) x = 0) :
    ∃ a : ℝ, ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, u x = a + ⟪c, x⟫_ℝ := by
  obtain ⟨i, hi⟩ := hgrad
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have he_ne : ∀ k : Fin 2, e k ≠ 0 := fun k hk ↦ by
    have h1 : (e k) k = 1 := by simp [e]
    rw [hk] at h1; simp at h1
  have hrow_i : ∀ x (j : Fin 2), fderiv ℝ (fderiv ℝ u) x (e j) (e i) = 0 := fun x j ↦ by
    rw [hessian_basis_eq_gradient_partial hu x j i, hi x]; simp
  have hcol_i : ∀ x (j : Fin 2), fderiv ℝ (fderiv ℝ u) x (e i) (e j) = 0 := fun x j ↦ by
    rw [hessian_symm hu x (e i) (e j), hrow_i x j]
  have hu_hess_basis : ∀ x (j k : Fin 2), fderiv ℝ (fderiv ℝ u) x (e j) (e k) = 0 := by
    intro x j k
    have hel : (∑ a : Fin 2, ∑ b : Fin 2,
        fderiv ℝ (fderiv ℝ f) (∇ u x) (e a) (e b) *
          fderiv ℝ (fderiv ℝ u) x (e a) (e b)) = 0 := by
      have h := variationalDivOp_eq_sum_hessian hf hu x
      rw [hsol x] at h; exact h.symm
    fin_cases i
    · have h00 : fderiv ℝ (fderiv ℝ u) x (e 0) (e 0) = 0 := hcol_i x 0
      have h01 : fderiv ℝ (fderiv ℝ u) x (e 0) (e 1) = 0 := hcol_i x 1
      have h10 : fderiv ℝ (fderiv ℝ u) x (e 1) (e 0) = 0 := hrow_i x 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hel
      rw [h00, h01, h10] at hel
      simp only [mul_zero, add_zero, zero_add] at hel
      have h11 : fderiv ℝ (fderiv ℝ u) x (e 1) (e 1) = 0 :=
        (mul_eq_zero.mp hel).resolve_left (hpos (∇ u x) (e 1) (he_ne 1)).ne'
      fin_cases j <;> fin_cases k <;> assumption
    · have h10 : fderiv ℝ (fderiv ℝ u) x (e 1) (e 0) = 0 := hcol_i x 0
      have h11 : fderiv ℝ (fderiv ℝ u) x (e 1) (e 1) = 0 := hcol_i x 1
      have h01 : fderiv ℝ (fderiv ℝ u) x (e 0) (e 1) = 0 := hrow_i x 0
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hel
      rw [h10, h11, h01] at hel
      simp only [mul_zero, add_zero] at hel
      have h00 : fderiv ℝ (fderiv ℝ u) x (e 0) (e 0) = 0 :=
        (mul_eq_zero.mp hel).resolve_left (hpos (∇ u x) (e 0) (he_ne 0)).ne'
      fin_cases j <;> fin_cases k <;> assumption
  have hu_hess_zero : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fderiv ℝ u) x = 0 := by
    intro x; ext v w
    have hv : v = v 0 • e 0 + v 1 • e 1 := by ext m; fin_cases m <;> simp [e]
    have hw : w = w 0 • e 0 + w 1 • e 1 := by ext m; fin_cases m <;> simp [e]
    conv_lhs => rw [hv, hw]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hu_hess_basis x,
      mul_zero, add_zero, zero_apply]
  have hfd_const : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ u x = fderiv ℝ u 0 := fun x ↦
    is_const_of_fderiv_eq_zero
      ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
      hu_hess_zero x 0
  let c : EuclideanSpace ℝ (Fin 2) := ∇ u 0
  have hgrad_const : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ u x = c := fun x ↦ by
    rw [gradient, hfd_const x]; rfl
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x - ⟪c, x⟫_ℝ
  have hg_zero : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ g x = 0 := fun x ↦ by
    have hdu : HasFDerivAt u (toDual ℝ (EuclideanSpace ℝ (Fin 2)) c) x := by
      rw [← hgrad_const x, toDual_gradient]; exact (hu.differentiable two_ne_zero x).hasFDerivAt
    have hdc : HasFDerivAt (fun y ↦ ⟪c, y⟫_ℝ) (toDual ℝ (EuclideanSpace ℝ (Fin 2)) c) x :=
      (innerSL ℝ c).hasFDerivAt
    have hdsub := hdu.sub hdc; rw [sub_self] at hdsub; exact hdsub.fderiv
  have hg_const : ∀ x : EuclideanSpace ℝ (Fin 2), g x = g 0 := fun x ↦
    is_const_of_fderiv_eq_zero
      (fun y ↦ (hu.differentiable two_ne_zero y).sub (innerSL ℝ c).differentiableAt)
      hg_zero x 0
  refine ⟨u 0, c, fun x ↦ ?_⟩
  have hx := hg_const x; dsimp [g] at hx; rw [inner_zero_right, sub_zero] at hx; linarith

/-- Planar Bernstein-type affine reduction: if `f, u : EuclideanSpace ℝ (Fin 2) → ℝ` are `C²`,
`f` is strictly convex (`D²f(p)(q, q) > 0` for `q ≠ 0`), `u` solves `variationalDivOp f u = 0`,
and `∇ (∂ᵢ u) = 0` everywhere for at least one coordinate `i : Fin 2`, then
`IsAffinePlanarFun u`. -/
theorem isAffinePlanarFun_of_gradient_partial_eq_zero
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : ∀ p q : EuclideanSpace ℝ (Fin 2), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, variationalDivOp f u x = 0)
    (hgrad : ∃ i : Fin 2, ∀ x, ∇ (fun y ↦ ∇ u y i) x = 0) :
    IsAffinePlanarFun u :=
  (isAffinePlanarFun_iff_exists_add_inner u).mpr
    (exists_add_inner_of_gradient_partial_eq_zero hf hu hpos hsol hgrad)

end PlanarBernsteinReduction

end DirectionalCaccioppoli
