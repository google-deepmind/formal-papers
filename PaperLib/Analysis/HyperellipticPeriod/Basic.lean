module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Geometry.ComplexGeometricAnalysis.Pluripotential
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Hyperelliptic Curves, Canonical $L^2$ Gram Matrices, and Bergman Kernels

This module establishes the foundational analytic and algebraic infrastructure for hyperelliptic
Riemann surfaces $X_f : y^2 = f(x)$ with odd-degree defining polynomial
$f(x) = c \prod_{k=0}^{2g} (x - r_k)$ over $\mathbb{C}$:

1. **Hyperelliptic polynomial and affine curve carriers**: defines `Hyperelliptic.polyOfRoots`,
   `Hyperelliptic.evalPoly`, `Hyperelliptic.AffineCurve`, and the hyperelliptic involution
   `Hyperelliptic.involution` (with bundled equivalences `Hyperelliptic.involutionEquiv` and
   `Hyperelliptic.affineCurveInvolutionEquiv`), proving degree, vanishing, scaling, shift, and
   branch-point fixed-locus characterizations.
2. **Canonical $L^2$ Gram matrix on $H^0(X_f, K_{X_f})$**: for the basis of holomorphic Abelian
   differentials $\omega_i = x^i \, dx / y$ ($i \in \mathrm{Fin}\, g$), defines
   `Hyperelliptic.gramIntegrand` and `Hyperelliptic.gramMatrix`, proves global planar Lebesgue
   integrability (`Hyperelliptic.integrable_gramIntegrand`) via polar-coordinate decomposition
   around each branch point and at infinity, establishes Hermitian symmetry, evaluates the
   Hermitian quadratic form (`Hyperelliptic.dotProduct_star_gramMatrix_mulVec`), proves strict
   positive definiteness (`Hyperelliptic.posDef_gramMatrix`), invertibility, positive definiteness
   of the inverse, scaling equivariance, and exact congruence under branch-point translation via
   the binomial shift matrix `Hyperelliptic.shiftMatrix` (`Hyperelliptic.gramMatrix_shift`).
3. **Bergman kernels in global $x$ and local $z = \sqrt{x}$ coordinates**: defines
   `Hyperelliptic.monomialVec`, `Hyperelliptic.bergmanKernelX`, and
   `Hyperelliptic.bergmanKernelZ`, proves the orthonormal-basis sum-of-squares representation
   (`Hyperelliptic.bergmanKernelX_eq_sum_orthonormalBasis`), strict positivity off the branch
   locus, scaling invariance, and translation invariance.
4. **$L^2$ removable singularity on a punctured disk**: proves
   `Hyperelliptic.exists_analyticOnNhd_of_memLp_puncturedBall`, extending any holomorphic $L^2$
   function on a punctured disk to an analytic function on the full disk via disk mean-value
   estimates and Riemann's removable singularity criterion.
5. **Nontrivial genus-$1$ witnesses**: verifies positive definiteness of the Gram matrix, strict
   positivity of both Bergman kernels, and affine curve points on the concrete curve
   $y^2 = x(x - 1)(x - 2)$.

## Main declarations

- `Hyperelliptic.polyOfRoots`, `Hyperelliptic.evalPoly`, `Hyperelliptic.eval_polyOfRoots`,
  `Hyperelliptic.evalPoly_eq_zero_iff`, `Hyperelliptic.natDegree_polyOfRoots`,
  `Hyperelliptic.evalPoly_smul`, `Hyperelliptic.evalPoly_shift`.
- `Hyperelliptic.AffineCurve`, `Hyperelliptic.involution`, `Hyperelliptic.involutionEquiv`,
  `Hyperelliptic.affineCurveInvolutionEquiv`, `Hyperelliptic.mem_affineCurve_iff`,
  `Hyperelliptic.involution_mem_affineCurve_iff`.
- `Hyperelliptic.gramIntegrand`, `Hyperelliptic.integrable_gramIntegrand`,
  `Hyperelliptic.gramMatrix`, `Hyperelliptic.isHermitian_gramMatrix`,
  `Hyperelliptic.dotProduct_star_gramMatrix_mulVec`, `Hyperelliptic.posDef_gramMatrix`,
  `Hyperelliptic.isUnit_det_gramMatrix`, `Hyperelliptic.posDef_inv_gramMatrix`,
  `Hyperelliptic.gramMatrix_smul`, `Hyperelliptic.shiftMatrix`, `Hyperelliptic.gramMatrix_shift`.
- `Hyperelliptic.monomialVec`, `Hyperelliptic.bergmanKernelX`, `Hyperelliptic.bergmanKernelZ`,
  `Hyperelliptic.bergmanKernelX_eq_sum_orthonormalBasis`, `Hyperelliptic.bergmanKernelX_pos`,
  `Hyperelliptic.bergmanKernelZ_pos`, `Hyperelliptic.bergmanKernelX_smul`,
  `Hyperelliptic.bergmanKernelZ_smul`, `Hyperelliptic.bergmanKernelX_shift`.
- `Hyperelliptic.exists_analyticOnNhd_of_memLp_puncturedBall`.
- `Hyperelliptic.posDef_gramMatrix_genusOne_witness`,
  `Hyperelliptic.bergmanKernelX_pos_genusOne_witness`,
  `Hyperelliptic.bergmanKernelX_pos_genusOne_three`,
  `Hyperelliptic.bergmanKernelZ_pos_genusOne_two`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set
open scoped ComplexOrder ENNReal Topology

namespace Hyperelliptic

noncomputable section

/-! ### 1. Hyperelliptic polynomial and affine curve carriers -/

/-- The odd-degree complex polynomial `c * ∏ k, (X - r k)` defining a genus-`g` hyperelliptic
curve `y² = f(x)`. -/
def polyOfRoots {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) : Polynomial ℂ :=
  Polynomial.C c * ∏ k : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (r k))

lemma polyOfRoots_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    polyOfRoots c r =
      Polynomial.C c * ∏ k : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (r k)) := rfl

/-- Pointwise evaluation `c * ∏ k, (x - r k)` of the defining polynomial of a genus-`g`
hyperelliptic curve. -/
def evalPoly {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) : ℂ :=
  c * ∏ k : Fin (2 * g + 1), (x - r k)

lemma evalPoly_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    evalPoly c r x = c * ∏ k : Fin (2 * g + 1), (x - r k) := rfl

@[simp, grind =]
lemma eval_polyOfRoots {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    (polyOfRoots c r).eval x = evalPoly c r x := by
  simp [polyOfRoots, evalPoly, Polynomial.eval_prod]

/-- Vanishing characterization of `evalPoly c r x`: it vanishes if and only if `c = 0` or `x`
equals one of the branch points `r k`. -/
theorem evalPoly_eq_zero_iff {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    evalPoly c r x = 0 ↔ c = 0 ∨ ∃ k : Fin (2 * g + 1), x = r k := by
  simp [evalPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma evalPoly_ne_zero_iff {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    evalPoly c r x ≠ 0 ↔ c ≠ 0 ∧ ∀ k : Fin (2 * g + 1), x ≠ r k := by
  rw [ne_eq, evalPoly_eq_zero_iff]
  push Not
  rfl

@[simp]
lemma evalPoly_at_root {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (k : Fin (2 * g + 1)) :
    evalPoly c r (r k) = 0 :=
  (evalPoly_eq_zero_iff c r (r k)).2 (Or.inr ⟨k, rfl⟩)

/-- For `c ≠ 0`, `polyOfRoots c r` has degree `2 * g + 1`. -/
theorem natDegree_polyOfRoots {g : ℕ} {c : ℂ} (hc : c ≠ 0) (r : Fin (2 * g + 1) → ℂ) :
    (polyOfRoots c r).natDegree = 2 * g + 1 := by
  have hmonic : ∀ k ∈ (Finset.univ : Finset (Fin (2 * g + 1))),
      (Polynomial.X - Polynomial.C (r k)).Monic := fun k _ ↦ Polynomial.monic_X_sub_C (r k)
  rw [polyOfRoots, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_prod_of_monic _ _ hmonic]
  simp

/-- For `c ≠ 0`, `polyOfRoots c r` is nonzero. -/
theorem polyOfRoots_ne_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0) (r : Fin (2 * g + 1) → ℂ) :
    polyOfRoots c r ≠ 0 := fun h0 ↦ by
  have hdeg := natDegree_polyOfRoots hc r
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

@[simp]
lemma polyOfRoots_smul {g : ℕ} (α c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    polyOfRoots (α * c) r = Polynomial.C α * polyOfRoots c r := by
  simp [polyOfRoots, map_mul, mul_assoc]

@[simp]
lemma evalPoly_smul {g : ℕ} (α c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    evalPoly (α * c) r x = α * evalPoly c r x := by
  simp [evalPoly, mul_assoc]

@[simp]
lemma evalPoly_shift {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (s x : ℂ) :
    evalPoly c (fun k ↦ r k - s) (x - s) = evalPoly c r x := by
  simp only [evalPoly]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma norm_evalPoly {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    ‖evalPoly c r x‖ = ‖c‖ * ∏ k : Fin (2 * g + 1), ‖x - r k‖ := by
  simp [evalPoly]

/-- The polynomial evaluation `x ↦ evalPoly c r x` is continuous on `ℂ`. -/
theorem continuous_evalPoly {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    Continuous (evalPoly c r) :=
  continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ continuous_id.sub continuous_const)

/-- The affine hyperelliptic curve `{(x, y) ∈ ℂ² | y² = f(x)}` associated to `f : Polynomial ℂ`. -/
def AffineCurve (f : Polynomial ℂ) : Set (ℂ × ℂ) := {p | p.2 ^ 2 = f.eval p.1}

lemma affineCurve_def (f : Polynomial ℂ) :
    AffineCurve f = {p | p.2 ^ 2 = f.eval p.1} := rfl

@[simp, grind =]
lemma mem_affineCurve_iff {f : Polynomial ℂ} {p : ℂ × ℂ} :
    p ∈ AffineCurve f ↔ p.2 ^ 2 = f.eval p.1 := Iff.rfl

/-- The hyperelliptic involution `(x, y) ↦ (x, -y)` on `ℂ × ℂ`. -/
def involution (p : ℂ × ℂ) : ℂ × ℂ := (p.1, -p.2)

lemma involution_def (p : ℂ × ℂ) : involution p = (p.1, -p.2) := rfl

@[simp, grind =]
lemma involution_apply (x y : ℂ) : involution (x, y) = (x, -y) := rfl

lemma involution_involutive : Function.Involutive involution := fun ⟨_, _⟩ ↦ by
  simp [involution]

@[simp]
lemma involution_involution (p : ℂ × ℂ) : involution (involution p) = p :=
  involution_involutive p

/-- The hyperelliptic involution `(x, y) ↦ (x, -y)` bundled as a self-inverse equivalence of
`ℂ × ℂ`. -/
def involutionEquiv : (ℂ × ℂ) ≃ (ℂ × ℂ) where
  toFun := involution
  invFun := involution
  left_inv := involution_involutive
  right_inv := involution_involutive

@[simp]
lemma involutionEquiv_apply (p : ℂ × ℂ) : involutionEquiv p = involution p := rfl

@[simp]
lemma involutionEquiv_symm : involutionEquiv.symm = involutionEquiv := rfl

lemma involution_mem_affineCurve_iff {f : Polynomial ℂ} {p : ℂ × ℂ} :
    involution p ∈ AffineCurve f ↔ p ∈ AffineCurve f := by
  simp [AffineCurve, involution]

/-- Restriction of the hyperelliptic involution `(x, y) ↦ (x, -y)` to an equivalence of
`AffineCurve f`. -/
def affineCurveInvolutionEquiv (f : Polynomial ℂ) : AffineCurve f ≃ AffineCurve f where
  toFun p := ⟨involution p.val, involution_mem_affineCurve_iff.2 p.property⟩
  invFun p := ⟨involution p.val, involution_mem_affineCurve_iff.2 p.property⟩
  left_inv p := Subtype.ext (involution_involution p.val)
  right_inv p := Subtype.ext (involution_involution p.val)

@[simp]
lemma affineCurveInvolutionEquiv_apply (f : Polynomial ℂ) (p : AffineCurve f) :
    (affineCurveInvolutionEquiv f p : ℂ × ℂ) = involution p.val := rfl

@[simp]
lemma affineCurveInvolutionEquiv_symm (f : Polynomial ℂ) :
    (affineCurveInvolutionEquiv f).symm = affineCurveInvolutionEquiv f := rfl

/-- Fixed-point characterization of the hyperelliptic involution `(x, y) ↦ (x, -y)`. -/
theorem involution_fixed_iff {p : ℂ × ℂ} : involution p = p ↔ p.2 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [involution_apply, Prod.mk.injEq, true_and]
  exact ⟨fun h ↦ (mul_eq_zero.1 (by linear_combination -h : (2 : ℂ) * y = 0)).resolve_left
    two_ne_zero, fun h ↦ by simp [h]⟩

/-- On `AffineCurve (polyOfRoots c r)` with `c ≠ 0`, the fixed points of the hyperelliptic
involution are precisely the affine branch points `(r k, 0)`. -/
theorem mem_affineCurve_polyOfRoots_and_involution_fixed_iff {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    (r : Fin (2 * g + 1) → ℂ) {p : ℂ × ℂ} :
    p ∈ AffineCurve (polyOfRoots c r) ∧ involution p = p ↔
      p.2 = 0 ∧ ∃ k : Fin (2 * g + 1), p.1 = r k := by
  rw [mem_affineCurve_iff, involution_fixed_iff, eval_polyOfRoots]
  refine ⟨fun ⟨hp, hy⟩ ↦ ?_, fun ⟨hy, k, hx⟩ ↦ ⟨by simp [hy, hx], hy⟩⟩
  rw [hy, zero_pow two_ne_zero, eq_comm, evalPoly_eq_zero_iff] at hp
  exact ⟨hy, hp.resolve_left hc⟩

/-! ### 2. Canonical $L^2$ Gram matrix on $H^0(X_f, K_{X_f})$ -/

/-- The planar integrand `x^i * conj(x^j) / ‖f(x)‖` whose Lebesgue integral (times `2`) gives the
`(i, j)` entry of the canonical $L^2$ Gram matrix on $H^0(X_f, K_{X_f})$. -/
def gramIntegrand {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) (x : ℂ) : ℂ :=
  x ^ i.val * starRingEnd ℂ (x ^ j.val) / (‖evalPoly c r x‖ : ℂ)

lemma gramIntegrand_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) :
    gramIntegrand c r i j =
      fun x ↦ x ^ i.val * starRingEnd ℂ (x ^ j.val) / (‖evalPoly c r x‖ : ℂ) := rfl

@[simp, grind =]
lemma gramIntegrand_apply {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) (x : ℂ) :
    gramIntegrand c r i j x =
      x ^ i.val * starRingEnd ℂ (x ^ j.val) / (‖evalPoly c r x‖ : ℂ) := rfl

lemma gramIntegrand_conj {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) (x : ℂ) :
    starRingEnd ℂ (gramIntegrand c r i j x) = gramIntegrand c r j i x := by
  simp [gramIntegrand, mul_comm]

lemma norm_gramIntegrand {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) (x : ℂ) :
    ‖gramIntegrand c r i j x‖ = ‖x‖ ^ (i.val + j.val) / ‖evalPoly c r x‖ := by
  simp [gramIntegrand, pow_add]

lemma gramIntegrand_smul {g : ℕ} {α : ℂ} (hα : α ≠ 0) (c : ℂ) (r : Fin (2 * g + 1) → ℂ)
    (i j : Fin g) (x : ℂ) :
    gramIntegrand (α * c) r i j x = ((‖α‖⁻¹ : ℝ) : ℂ) * gramIntegrand c r i j x := by
  have hαn : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hα)
  simp only [gramIntegrand, evalPoly_smul, norm_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [hαn]

/-- Measurability of `gramIntegrand c r i j`. -/
theorem measurable_gramIntegrand {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) :
    Measurable (gramIntegrand c r i j) :=
  ((continuous_id.pow i.val).measurable.mul
    (Complex.conjCLE.continuous.comp (continuous_id.pow j.val)).measurable).div
    (Complex.continuous_ofReal.comp (continuous_evalPoly c r).norm).measurable

/-- Polar-coordinate Lebesgue integral of a radial function on the exterior `(closedBall 0 R)ᶜ`. -/
private lemma setLIntegral_compl_closedBall_norm_fn {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ z in (closedBall (0 : ℂ) R)ᶜ, g ‖z‖) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi R, ENNReal.ofReal r * g r := by
  let f : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) R)ᶜ.indicator fun z ↦ g ‖z‖
  rw [← lintegral_indicator measurableSet_closedBall.compl,
    ← Complex.lintegral_comp_polarCoord_symm f]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  let F : ℝ → ℝ≥0∞ := (Ioi R).indicator fun r ↦ ENNReal.ofReal r * g r
  let G : ℝ → ℝ≥0∞ := (Ioo (-Real.pi) Real.pi).indicator fun _ ↦ (1 : ℝ≥0∞)
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p) = F p.1 * G p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have hmem : Complex.polarCoord.symm (r, θ) ∈ (closedBall (0 : ℂ) R)ᶜ ↔ R < r := by
      simp [abs_of_pos hr]
    by_cases hrR : R < r
    · have hr_ioi : r ∈ Ioi R := hrR
      simp only [f, F, G, smul_eq_mul, indicator_of_mem (hmem.2 hrR), indicator_of_mem hr_ioi,
        indicator_of_mem hθ, Complex.norm_polarCoord_symm, abs_of_pos hr, mul_one]
    · have hr_not : r ∉ Ioi R := hrR
      simp only [f, F, G, smul_eq_mul, indicator_of_notMem (mt hmem.1 hrR),
        indicator_of_notMem hr_not, mul_zero, zero_mul]
  have hind_eq : polarCoord.target.indicator (fun p : ℝ × ℝ ↦ F p.1 * G p.2) =
      fun p : ℝ × ℝ ↦ F p.1 * G p.2 := by
    funext ⟨r, θ⟩
    by_cases hp : (r, θ) ∈ polarCoord.target
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      rw [htarget, mem_prod] at hp
      by_cases hr : r ∈ Ioi R
      · simp only [G, indicator_of_notMem (fun h ↦ hp ⟨hR.trans hr, h⟩), mul_zero]
      · simp only [F, indicator_of_notMem hr, zero_mul]
  have hF_meas : Measurable F :=
    (measurable_id.ennreal_ofReal.mul hg).indicator measurableSet_Ioi
  have hG_meas : Measurable G := measurable_const.indicator measurableSet_Ioo
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    ← lintegral_indicator polarCoord.open_target.measurableSet, hind_eq, Measure.volume_eq_prod,
    lintegral_prod_mul hF_meas.aemeasurable hG_meas.aemeasurable,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioo,
    setLIntegral_one, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

/-- Exterior integrability of `z ↦ ‖z‖ ^ (-3 : ℝ)` on `(closedBall (0 : ℂ) R)ᶜ` for `0 < R`. -/
private lemma integrableOn_compl_closedBall_norm_rpow_neg_three {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ)) (closedBall (0 : ℂ) R)ᶜ := by
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ))
      (volume.restrict (closedBall (0 : ℂ) R)ᶜ) :=
    (measurable_norm.pow_const (-3 : ℝ)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : ℂ) R)ᶜ] fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ) :=
    Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg z) _
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm hnn]
  have hg : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-3 : ℝ)) :=
    (measurable_id.pow_const (-3 : ℝ)).ennreal_ofReal
  rw [setLIntegral_compl_closedBall_norm_fn hR (g := fun r ↦ ENNReal.ofReal (r ^ (-3 : ℝ))) hg]
  have hpoint : ∀ r ∈ Ioi R,
      ENNReal.ofReal r * ENNReal.ofReal (r ^ (-3 : ℝ)) = ENNReal.ofReal (r ^ (-2 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    rw [← ENNReal.ofReal_mul hr0.le, ← Real.rpow_one_add' hr0.le (by norm_num)]
    norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Local integrability of `x ↦ ‖x - a‖⁻¹` on `ball a δ` for `0 < δ`. -/
private lemma integrableOn_ball_norm_sub_inv (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℂ ↦ ‖x - a‖⁻¹) (ball a δ) := by
  have hm : AEStronglyMeasurable (fun x : ℂ ↦ ‖x - a‖⁻¹) (volume.restrict (ball a δ)) :=
    (measurable_id.sub_const a).norm.inv.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (ball a δ)] fun x : ℂ ↦ ‖x - a‖⁻¹ :=
    Eventually.of_forall fun x ↦ inv_nonneg.2 (norm_nonneg _)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm hnn,
    ← lintegral_indicator measurableSet_ball]
  have hind : (ball a δ).indicator (fun x : ℂ ↦ ENNReal.ofReal ‖x - a‖⁻¹) =
      fun x : ℂ ↦ (ball (0 : ℂ) δ).indicator (fun z : ℂ ↦ ENNReal.ofReal ‖z‖⁻¹) (x - a) := by
    funext x
    by_cases hx : x ∈ ball a δ
    · have hx0 : x - a ∈ ball (0 : ℂ) δ := by simpa [mem_ball, dist_eq_norm] using hx
      simp [indicator_of_mem hx, indicator_of_mem hx0]
    · have hx0 : x - a ∉ ball (0 : ℂ) δ := by simpa [mem_ball, dist_eq_norm] using hx
      simp [indicator_of_notMem hx, indicator_of_notMem hx0]
  rw [hind, (measurePreserving_sub_right volume a).lintegral_comp_emb
    (MeasurableEquiv.subRight a).measurableEmbedding, lintegral_indicator measurableSet_ball]
  have heq : (fun z : ℂ ↦ ENNReal.ofReal ‖z‖⁻¹) =
      fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ (-2 * (1 / 2 : ℝ))) := funext fun z ↦ by
    rw [show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [heq]
  exact (Complex.setLIntegral_ball_norm_rpow_neg_two_mul_lt_top hδ (β := (1 / 2 : ℝ))
    (by norm_num)).ne

/-- Existence of a positive separation half-distance between distinct branch points. -/
private lemma exists_half_min_root_dist {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : Function.Injective r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k m : Fin (2 * g + 1), k ≠ m → 2 * δ ≤ ‖r k - r m‖ := by
  classical
  let S : Finset (Fin (2 * g + 1) × Fin (2 * g + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · let d : ℝ := S.inf' hS fun p ↦ ‖r p.1 - r p.2‖
    have hd : 0 < d := (Finset.lt_inf'_iff hS).2 fun p hp ↦
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ (Finset.mem_filter.1 hp).2 (hr h))
    refine ⟨d / 2, half_pos hd, fun k m hkm ↦ ?_⟩
    have hmem : (k, m) ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hkm⟩
    have hle : d ≤ ‖r k - r m‖ := Finset.inf'_le (fun p ↦ ‖r p.1 - r p.2‖) hmem
    linarith
  · exact ⟨1, zero_lt_one, fun k m hkm ↦ (hS ⟨(k, m), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hkm⟩⟩).elim⟩

/-- **Global planar Lebesgue integrability of the canonical hyperelliptic Gram integrand.**
For `c ≠ 0`, injective branch points `r : Fin (2 * g + 1) → ℂ`, and `i j : Fin g`, the integrand
`x ↦ x^i * conj(x^j) / ‖f(x)‖` is Lebesgue integrable on `ℂ`. -/
theorem integrable_gramIntegrand {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (i j : Fin g) :
    Integrable (gramIntegrand c r i j) volume := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hdeg : i.val + j.val + 3 ≤ 2 * g + 1 := by omega
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := exists_half_min_root_dist hr
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * g + 1) ↦ ‖r k‖
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (r ⟨0, Nat.succ_pos _⟩)).trans
      (Finset.le_sup' (fun k : Fin (2 * g + 1) ↦ ‖r k‖) (Finset.mem_univ _))
  let R : ℝ := 2 * (1 + M)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hmeas : AEStronglyMeasurable (gramIntegrand c r i j) volume :=
    (measurable_gramIntegrand c r i j).aestronglyMeasurable
  -- 1. Exterior region `(closedBall 0 R)ᶜ`: `‖integrand x‖ ≤ C_ext * ‖x‖^(-3)`.
  have hint_ext : IntegrableOn (gramIntegrand c r i j) (closedBall (0 : ℂ) R)ᶜ := by
    let C_ext : ℝ := (2 : ℝ) ^ (2 * g + 1) / ‖c‖
    refine ((integrableOn_compl_closedBall_norm_rpow_neg_three hR_pos).const_mul C_ext).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hx_pos : 0 < ‖x‖ := hR_pos.trans hx
    have hfac : ∀ k : Fin (2 * g + 1), ‖x‖ / 2 ≤ ‖x - r k‖ := fun k ↦ by
      have hrk : ‖r k‖ ≤ M := Finset.le_sup' (fun m ↦ ‖r m‖) (Finset.mem_univ k)
      have htri := norm_sub_norm_le x (r k)
      dsimp [R] at hx; linarith
    have hprod_lb : (‖x‖ / 2) ^ (2 * g + 1) ≤ ∏ k : Fin (2 * g + 1), ‖x - r k‖ := by
      calc
        (‖x‖ / 2) ^ (2 * g + 1) = ∏ _k : Fin (2 * g + 1), (‖x‖ / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ k : Fin (2 * g + 1), ‖x - r k‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun k _ ↦ hfac k)
    have hpoly_lb : ‖c‖ * (‖x‖ / 2) ^ (2 * g + 1) ≤ ‖evalPoly c r x‖ := by
      rw [norm_evalPoly]; exact mul_le_mul_of_nonneg_left hprod_lb hc_pos.le
    rw [norm_gramIntegrand]
    calc
      ‖x‖ ^ (i.val + j.val) / ‖evalPoly c r x‖
          ≤ ‖x‖ ^ (i.val + j.val) / (‖c‖ * (‖x‖ / 2) ^ (2 * g + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpoly_lb
      _ = C_ext * (‖x‖ ^ (i.val + j.val) / ‖x‖ ^ (2 * g + 1)) := by
        dsimp [C_ext]; rw [div_pow]; field_simp [hc_pos.ne', hx_pos.ne']
      _ ≤ C_ext * ‖x‖ ^ (-3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 : (‖x‖ ^ (-3 : ℝ)) = (‖x‖ ^ (3 : ℕ))⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
            Real.rpow_natCast]
        rw [h3, div_le_iff₀ (pow_pos hx_pos _), inv_mul_eq_div, le_div_iff₀ (pow_pos hx_pos _),
          ← pow_add]
        exact pow_le_pow_right₀ (by dsimp [R] at hx; linarith) hdeg
  -- 2. Local balls `ball (r k) δ` around each root `r k`.
  have hint_ball : ∀ k : Fin (2 * g + 1),
      IntegrableOn (gramIntegrand c r i j) (ball (r k) δ) := fun k ↦ by
    let C_k : ℝ := (‖r k‖ + δ) ^ (i.val + j.val) / (‖c‖ * δ ^ (2 * g))
    refine ((integrableOn_ball_norm_sub_inv (r k) hδ_pos).const_mul C_k).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [norm_gramIntegrand]
    by_cases hxk : x = r k
    · simp [hxk]
    · have hxk_pos : 0 < ‖x - r k‖ := norm_pos_iff.2 (sub_ne_zero.2 hxk)
      have hx_norm : ‖x‖ ≤ ‖r k‖ + δ := by
        have := norm_add_le (x - r k) (r k)
        simp only [sub_add_cancel] at this; linarith
      have hother : ∀ m ∈ Finset.univ.erase k, δ ≤ ‖x - r m‖ := fun m hm ↦ by
        have hsep := hδ_sep k m (Finset.ne_of_mem_erase hm).symm
        have htri := norm_sub_le (x - r m) (x - r k)
        have heq : (x - r m) - (x - r k) = r k - r m := by ring
        rw [heq] at htri; linarith
      have hprod_other : δ ^ (2 * g) ≤ ∏ m ∈ Finset.univ.erase k, ‖x - r m‖ := by
        have hcard : (Finset.univ.erase k).card = 2 * g := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        calc
          δ ^ (2 * g) = ∏ _m ∈ Finset.univ.erase k, δ := by rw [Finset.prod_const, hcard]
          _ ≤ ∏ m ∈ Finset.univ.erase k, ‖x - r m‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) hother
      have hpoly_lb : ‖c‖ * δ ^ (2 * g) * ‖x - r k‖ ≤ ‖evalPoly c r x‖ := by
        rw [norm_evalPoly, ← Finset.mul_prod_erase Finset.univ (fun m ↦ ‖x - r m‖)
          (Finset.mem_univ k)]
        calc
          ‖c‖ * δ ^ (2 * g) * ‖x - r k‖ = ‖c‖ * (‖x - r k‖ * δ ^ (2 * g)) := by ring
          _ ≤ ‖c‖ * (‖x - r k‖ * ∏ m ∈ Finset.univ.erase k, ‖x - r m‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_other hxk_pos.le) hc_pos.le
      calc
        ‖x‖ ^ (i.val + j.val) / ‖evalPoly c r x‖
            ≤ (‖r k‖ + δ) ^ (i.val + j.val) / (‖c‖ * δ ^ (2 * g) * ‖x - r k‖) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg x) hx_norm _)
            (by positivity) hpoly_lb
        _ = C_k * ‖x - r k‖⁻¹ := by dsimp [C_k]; rw [div_mul_eq_div_div, div_eq_mul_inv]
  -- 3. Compact middle region `K := closedBall 0 R \ ⋃ k, ball (r k) δ`.
  let U : Set ℂ := ⋃ k : Fin (2 * g + 1), ball (r k) δ
  let K : Set ℂ := closedBall (0 : ℂ) R \ U
  have hcont_K : ContinuousOn (gramIntegrand c r i j) K := by
    refine (((continuous_id.pow i.val).mul
      (Complex.conjCLE.continuous.comp (continuous_id.pow j.val))).continuousOn).div
      (Complex.continuous_ofReal.comp (continuous_evalPoly c r).norm).continuousOn fun x hx ↦ ?_
    refine Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((evalPoly_ne_zero_iff c r x).2 ⟨hc, ?_⟩))
    exact fun k hxk ↦ hx.2 (mem_iUnion.2 ⟨k, by simp [hxk, hδ_pos]⟩)
  have hint_K : IntegrableOn (gramIntegrand c r i j) K :=
    hcont_K.integrableOn_compact ((isCompact_closedBall (0 : ℂ) R).diff
      (isOpen_iUnion fun _ ↦ isOpen_ball))
  -- 4. Combine the three regions to cover `Set.univ`.
  have hint_U : IntegrableOn (gramIntegrand c r i j) U := by
    rw [show U = ⋃ k ∈ (Finset.univ : Finset (Fin (2 * g + 1))), ball (r k) δ by simp [U]]
    exact integrableOn_finset_iUnion.2 fun k _ ↦ hint_ball k
  exact integrableOn_univ.1 ((hint_ext.union (hint_K.union hint_U)).mono_set fun x _ ↦ by
    by_cases hxR : x ∈ closedBall (0 : ℂ) R
    · by_cases hxU : x ∈ U
      · exact Or.inr (Or.inr hxU)
      · exact Or.inr (Or.inl ⟨hxR, hxU⟩)
    · exact Or.inl hxR)

/-- The canonical $L^2$ Gram matrix on $H^0(X_f, K_{X_f})$ in the standard basis
`ω_i = x^i dx / y` (`i : Fin g`), with `(i, j)` entry
`2 * ∫ x : ℂ, x^i * conj(x^j) / ‖f(x)‖ dvol(x)`. -/
def gramMatrix {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j ↦ 2 * ∫ x : ℂ, gramIntegrand c r i j x

lemma gramMatrix_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    gramMatrix c r = Matrix.of fun i j ↦ 2 * ∫ x : ℂ, gramIntegrand c r i j x := rfl

@[simp, grind =]
lemma gramMatrix_apply {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i j : Fin g) :
    gramMatrix c r i j = 2 * ∫ x : ℂ, gramIntegrand c r i j x := rfl

/-- The canonical $L^2$ Gram matrix is Hermitian for arbitrary `c` and `r`. -/
theorem isHermitian_gramMatrix {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    (gramMatrix c r).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, gramMatrix_apply, Complex.star_def, map_mul, map_ofNat]
  rw [← integral_conj]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ gramIntegrand_conj c r j i x)

/-- Pointwise quadratic-form identity for `gramIntegrand`. -/
private lemma sum_gramIntegrand_quad {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (v : Fin g → ℂ)
    (x : ℂ) :
    (∑ i : Fin g, ∑ j : Fin g, starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j) =
      ((‖∑ i : Fin g, starRingEnd ℂ (v i) * x ^ i.val‖ ^ 2 / ‖evalPoly c r x‖ : ℝ) : ℂ) := by
  let w : ℂ := ∑ i : Fin g, starRingEnd ℂ (v i) * x ^ i.val
  have hconj : starRingEnd ℂ w = ∑ j : Fin g, v j * starRingEnd ℂ (x ^ j.val) := by
    simp [w, map_sum, map_mul]
  have hnum : (∑ i : Fin g, ∑ j : Fin g,
      starRingEnd ℂ (v i) * (x ^ i.val * starRingEnd ℂ (x ^ j.val)) * v j) =
      w * starRingEnd ℂ w := by
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [gramIntegrand_apply]
  calc
    (∑ i : Fin g, ∑ j : Fin g,
        starRingEnd ℂ (v i) * (x ^ i.val * starRingEnd ℂ (x ^ j.val) / (‖evalPoly c r x‖ : ℂ)) *
          v j)
        = (∑ i : Fin g, ∑ j : Fin g,
            starRingEnd ℂ (v i) * (x ^ i.val * starRingEnd ℂ (x ^ j.val)) * v j) /
            (‖evalPoly c r x‖ : ℂ) := by
          simp only [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((‖w‖ ^ 2 : ℝ) : ℂ) / (‖evalPoly c r x‖ : ℂ) := by
          rw [hnum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((‖w‖ ^ 2 / ‖evalPoly c r x‖ : ℝ) : ℂ) := by rw [Complex.ofReal_div]

/-- Exact quadratic-form formula for `gramMatrix c r`: for `c ≠ 0`, injective `r`, and
`v : Fin g → ℂ`, `vᴴ G v = 2 * ∫ x : ℂ, ‖∑ i, conj(v i) * x^i‖^2 / ‖f(x)‖`. -/
theorem dotProduct_star_gramMatrix_mulVec {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (v : Fin g → ℂ) :
    (star v ⬝ᵥ gramMatrix c r *ᵥ v) =
      ((2 * ∫ x : ℂ,
          ‖∑ i : Fin g, starRingEnd ℂ (v i) * x ^ i.val‖ ^ 2 / ‖evalPoly c r x‖ : ℝ) : ℂ) := by
  have hint : ∀ i j : Fin g, Integrable (gramIntegrand c r i j) volume :=
    fun i j ↦ integrable_gramIntegrand hc hr i j
  have h1 : (star v ⬝ᵥ gramMatrix c r *ᵥ v) =
      2 * ∑ i : Fin g, ∑ j : Fin g,
        ∫ x : ℂ, starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, gramMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]; ring
  have hsum :
      (∑ i : Fin g, ∑ j : Fin g,
          ∫ x : ℂ, starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j) =
        ∫ x : ℂ, ∑ i : Fin g, ∑ j : Fin g,
          starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j := by
    have hinner : ∀ i : Fin g,
        (∑ j : Fin g, ∫ x : ℂ, starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j) =
          ∫ x : ℂ, ∑ j : Fin g, starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ ((hint i j).const_mul _).mul_const _).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hint i j).const_mul _).mul_const _).symm
  rw [h1, hsum]
  simp_rw [sum_gramIntegrand_quad c r v]
  rw [integral_complex_ofReal]
  push_cast
  rfl

/-- **Strict positive definiteness of the canonical hyperelliptic $L^2$ Gram matrix.**
For `c ≠ 0` and injective branch points `r : Fin (2 * g + 1) → ℂ`, `gramMatrix c r` is positive
definite. -/
theorem posDef_gramMatrix {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) :
    (gramMatrix c r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_gramMatrix c r) fun v hv ↦ ?_
  rw [dotProduct_star_gramMatrix_mulVec hc hr v, Complex.zero_lt_real]
  let F : ℂ → ℝ :=
    fun x ↦ ‖∑ i : Fin g, starRingEnd ℂ (v i) * x ^ i.val‖ ^ 2 / ‖evalPoly c r x‖
  suffices hpos : 0 < ∫ x : ℂ, F x by linarith
  have hF_int : Integrable F volume := by
    have hsum_int : Integrable
        (fun x : ℂ ↦ ∑ i : Fin g, ∑ j : Fin g,
          starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((integrable_gramIntegrand hc hr i j).const_mul _).mul_const _
    have hre : (fun x : ℂ ↦ RCLike.re (∑ i : Fin g, ∑ j : Fin g,
        starRingEnd ℂ (v i) * gramIntegrand c r i j x * v j)) = F := funext fun x ↦ by
      rw [sum_gramIntegrand_quad c r v x, RCLike.re_to_complex, Complex.ofReal_re]
    simpa only [hre] using hsum_int.re
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)) hF_int]
  let P : Polynomial ℂ :=
    ∑ i : Fin g, Polynomial.C (starRingEnd ℂ (v i)) * Polynomial.X ^ i.val
  have hP_eval : ∀ x : ℂ, P.eval x = ∑ i : Fin g, starRingEnd ℂ (v i) * x ^ i.val := fun x ↦ by
    simp [P, Polynomial.eval_finsetSum]
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin g, v i₀ ≠ 0 := Function.ne_iff.1 hv
    intro hP0
    have hcoeff : P.coeff i₀.val = starRingEnd ℂ (v i₀) := by
      classical
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hne : j.val ≠ i₀.val := fun h ↦ hji (Fin.ext h)
        simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hi₀ ((map_eq_zero (starRingEnd ℂ)).1 hcoeff.symm)
  have hprod_ne : P * polyOfRoots c r ≠ 0 := mul_ne_zero hP_ne (polyOfRoots_ne_zero hc r)
  have ⟨x₀, hx₀⟩ : ∃ x₀ : ℂ, (P * polyOfRoots c r).eval x₀ ≠ 0 := by
    classical
    obtain ⟨x₀, -, hx₀⟩ :=
      Set.infinite_univ.exists_notMem_finset (P * polyOfRoots c r).roots.toFinset
    exact ⟨x₀, fun h ↦ hx₀ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hprod_ne).2 h))⟩
  rw [Polynomial.eval_mul, eval_polyOfRoots, mul_ne_zero_iff] at hx₀
  have hF_pos : 0 < F x₀ := by
    dsimp [F]; rw [← hP_eval]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.2 hx₀.1)) (norm_pos_iff.2 hx₀.2)
  have hF_cont : ContinuousAt F x₀ :=
    (((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_id.pow i.val)).norm.pow
      2).continuousAt).div (continuous_evalPoly c r).norm.continuousAt (norm_ne_zero_iff.2 hx₀.2)
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ :=
    _root_.mem_nhds_iff.1 (hF_cont.eventually (lt_mem_nhds hF_pos))
  exact (hU_open.measure_pos volume ⟨x₀, hx₀_U⟩).trans_le (measure_mono fun x hx ↦ (hU_sub hx).ne')

/-- For `c ≠ 0` and injective branch points `r`, the determinant of `gramMatrix c r` is a unit. -/
theorem isUnit_det_gramMatrix {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) :
    IsUnit (gramMatrix c r).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (posDef_gramMatrix hc hr).isUnit

/-- For `c ≠ 0` and injective branch points `r`, the inverse Gram matrix `(gramMatrix c r)⁻¹` is
positive definite. -/
theorem posDef_inv_gramMatrix {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) :
    (gramMatrix c r)⁻¹.PosDef :=
  (posDef_gramMatrix hc hr).inv

/-- Scaling the leading coefficient `c ↦ α * c` (`α ≠ 0`) scales the Gram matrix by `‖α‖⁻¹`. -/
theorem gramMatrix_smul {g : ℕ} {α : ℂ} (hα : α ≠ 0) (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    gramMatrix (α * c) r = ((‖α‖⁻¹ : ℝ) : ℂ) • gramMatrix c r := by
  ext i j
  simp only [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hcongr : (fun x : ℂ ↦ gramIntegrand (α * c) r i j x) =
      fun x : ℂ ↦ ((‖α‖⁻¹ : ℝ) : ℂ) * gramIntegrand c r i j x :=
    funext fun x ↦ gramIntegrand_smul hα c r i j x
  rw [hcongr, integral_const_mul]; ring

/-- The lower-triangular binomial shift matrix translating the monomial basis
`x ↦ (1, x, …, x^(g - 1))` to `(x - s) ↦ (1, x - s, …, (x - s)^(g - 1))`. -/
def shiftMatrix (g : ℕ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i a ↦
    if a.val ≤ i.val then (Nat.choose i.val a.val : ℂ) * (-s) ^ (i.val - a.val) else 0

lemma shiftMatrix_def (g : ℕ) (s : ℂ) :
    shiftMatrix g s = Matrix.of fun i a ↦
      if a.val ≤ i.val then (Nat.choose i.val a.val : ℂ) * (-s) ^ (i.val - a.val) else 0 := rfl

@[simp, grind =]
lemma shiftMatrix_apply (g : ℕ) (s : ℂ) (i a : Fin g) :
    shiftMatrix g s i a =
      if a.val ≤ i.val then (Nat.choose i.val a.val : ℂ) * (-s) ^ (i.val - a.val) else 0 := rfl

@[simp]
lemma shiftMatrix_zero (g : ℕ) : shiftMatrix g 0 = 1 := by
  ext i a
  simp only [shiftMatrix_apply, Matrix.one_apply, neg_zero]
  by_cases hia : i = a
  · subst hia; simp
  · simp only [hia, ↓reduceIte]
    by_cases hle : a.val ≤ i.val
    · have hne : i.val - a.val ≠ 0 := by
        have hlt : a.val < i.val := lt_of_le_of_ne hle fun h ↦ hia (Fin.ext h.symm)
        omega
      simp [hle, zero_pow hne]
    · simp [hle]

/-- Binomial action of `shiftMatrix g s` on monomials `x ^ a.val`. -/
private lemma sum_shiftMatrix_mul_pow (g : ℕ) (s x : ℂ) (i : Fin g) :
    (∑ a : Fin g, shiftMatrix g s i a * x ^ a.val) = (x - s) ^ i.val := by
  classical
  calc
    (∑ a : Fin g, shiftMatrix g s i a * x ^ a.val)
        = ∑ a ∈ Finset.univ.filter (fun a : Fin g ↦ a.val ≤ i.val),
            x ^ a.val * (-s) ^ (i.val - a.val) * (Nat.choose i.val a.val : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hle : a.val ≤ i.val
          · simp [shiftMatrix_apply, hle]; ring
          · simp [shiftMatrix_apply, hle]
    _ = ∑ k ∈ Finset.range (i.val + 1),
          x ^ k * (-s) ^ (i.val - k) * (Nat.choose i.val k : ℂ) := by
          refine Finset.sum_nbij (fun a : Fin g ↦ a.val)
            (fun a ha ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ha).2))
            (fun _ _ _ _ hab ↦ Fin.ext hab)
            (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) i.isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.1 hk)⟩,
              rfl⟩) (fun _ _ ↦ rfl)
    _ = (x + (-s)) ^ i.val := (add_pow x (-s) i.val).symm
    _ = (x - s) ^ i.val := by ring

/-- Group law `shiftMatrix g s₁ * shiftMatrix g s₂ = shiftMatrix g (s₁ + s₂)`. -/
theorem shiftMatrix_mul (g : ℕ) (s₁ s₂ : ℂ) :
    shiftMatrix g s₁ * shiftMatrix g s₂ = shiftMatrix g (s₁ + s₂) := by
  classical
  ext i k
  simp only [Matrix.mul_apply, shiftMatrix_apply]
  by_cases hki : k.val ≤ i.val
  · simp only [hki, ↓reduceIte]
    have hsum :
        (∑ a : Fin g,
            (if a.val ≤ i.val then
                (Nat.choose i.val a.val : ℂ) * (-s₁) ^ (i.val - a.val) else 0) *
              (if k.val ≤ a.val then
                (Nat.choose a.val k.val : ℂ) * (-s₂) ^ (a.val - k.val) else 0)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin g ↦ k.val ≤ a.val ∧ a.val ≤ i.val),
            (Nat.choose i.val k.val : ℂ) *
              ((-s₂) ^ (a.val - k.val) * (-s₁) ^ ((i.val - k.val) - (a.val - k.val)) *
                (Nat.choose (i.val - k.val) (a.val - k.val) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h1 : k.val ≤ a.val ∧ a.val ≤ i.val
      · simp only [h1, and_self, ↓reduceIte]
        have hch : (Nat.choose i.val a.val : ℂ) * (Nat.choose a.val k.val : ℂ) =
            (Nat.choose i.val k.val : ℂ) * (Nat.choose (i.val - k.val) (a.val - k.val) : ℂ) := by
          exact_mod_cast Nat.choose_mul h1.1
        rw [show i.val - a.val = (i.val - k.val) - (a.val - k.val) by omega]
        linear_combination
          ((-s₂) ^ (a.val - k.val) * (-s₁) ^ (i.val - k.val - (a.val - k.val))) * hch
      · simp only [h1, ↓reduceIte]
        by_cases ha : a.val ≤ i.val
        · have hka : ¬ k.val ≤ a.val := fun h ↦ h1 ⟨h, ha⟩
          simp [ha, hka]
        · simp [ha]
    rw [hsum, ← Finset.mul_sum]
    have hbij :
        (∑ a ∈ Finset.univ.filter (fun a : Fin g ↦ k.val ≤ a.val ∧ a.val ≤ i.val),
            (-s₂) ^ (a.val - k.val) * (-s₁) ^ ((i.val - k.val) - (a.val - k.val)) *
              (Nat.choose (i.val - k.val) (a.val - k.val) : ℂ)) =
          ∑ m ∈ Finset.range (i.val - k.val + 1),
            (-s₂) ^ m * (-s₁) ^ ((i.val - k.val) - m) * (Nat.choose (i.val - k.val) m : ℂ) := by
      refine Finset.sum_nbij (fun a : Fin g ↦ a.val - k.val)
        (fun a ha ↦ Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega))
        (fun a ha b hb hab ↦ by
          have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
          have hab' : a.val - k.val = b.val - k.val := hab
          exact Fin.ext (by omega))
        (fun m hm ↦ by
          have hm' : m ≤ i.val - k.val := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
          refine ⟨⟨k.val + m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · dsimp; omega
          · dsimp; omega) (fun _ _ ↦ rfl)
    rw [hbij, ← add_pow (-s₂) (-s₁) (i.val - k.val)]
    congr 1; ring
  · simp only [hki, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.val ≤ i.val
    · simp [ha, show ¬ k.val ≤ a.val from fun h ↦ hki (h.trans ha)]
    · simp [ha]

/-- `shiftMatrix g s` is invertible, with inverse `shiftMatrix g (-s)`. -/
theorem isUnit_shiftMatrix (g : ℕ) (s : ℂ) : IsUnit (shiftMatrix g s) :=
  ⟨⟨shiftMatrix g s, shiftMatrix g (-s),
    by rw [shiftMatrix_mul, add_neg_cancel, shiftMatrix_zero],
    by rw [shiftMatrix_mul, neg_add_cancel, shiftMatrix_zero]⟩, rfl⟩

@[simp]
lemma inv_shiftMatrix (g : ℕ) (s : ℂ) : (shiftMatrix g s)⁻¹ = shiftMatrix g (-s) :=
  Matrix.inv_eq_right_inv (by rw [shiftMatrix_mul, add_neg_cancel, shiftMatrix_zero])

/-- **Translation congruence of the canonical $L^2$ Gram matrix.**
Translating all branch points `r k ↦ r k - s` acts on `gramMatrix c r` by congruence with
`shiftMatrix g s`. -/
theorem gramMatrix_shift {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (s : ℂ) :
    gramMatrix c (fun k ↦ r k - s) =
      shiftMatrix g s * gramMatrix c r * (shiftMatrix g s)ᴴ := by
  have hint : ∀ a b : Fin g, Integrable (gramIntegrand c r a b) volume :=
    fun a b ↦ integrable_gramIntegrand hc hr a b
  ext i j
  rw [gramMatrix_apply,
    ← integral_sub_right_eq_self (gramIntegrand c (fun k ↦ r k - s) i j) s]
  have hpoint : ∀ x : ℂ,
      gramIntegrand c (fun k ↦ r k - s) i j (x - s) =
        ∑ a : Fin g, ∑ b : Fin g,
          shiftMatrix g s i a * gramIntegrand c r a b x *
            starRingEnd ℂ (shiftMatrix g s j b) := fun x ↦ by
    simp only [gramIntegrand_apply, evalPoly_shift]
    have hj : starRingEnd ℂ ((x - s) ^ j.val) =
        ∑ b : Fin g, starRingEnd ℂ (shiftMatrix g s j b) * starRingEnd ℂ (x ^ b.val) := by
      rw [← sum_shiftMatrix_mul_pow g s x j, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ map_mul _ _ _
    rw [← sum_shiftMatrix_mul_pow g s x i, hj, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ ((hint a b).const_mul _).mul_const _]
  have hinner : ∀ a : Fin g,
      (∫ x : ℂ, ∑ b : Fin g,
          shiftMatrix g s i a * gramIntegrand c r a b x *
            starRingEnd ℂ (shiftMatrix g s j b)) =
        ∑ b : Fin g,
          shiftMatrix g s i a * (∫ x : ℂ, gramIntegrand c r a b x) *
            starRingEnd ℂ (shiftMatrix g s j b) := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦ ((hint a b).const_mul _).mul_const _]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_mul_const, integral_const_mul]
  simp_rw [hinner]
  simp only [Matrix.mul_apply, conjTranspose_apply, gramMatrix_apply, Complex.star_def]
  calc
    2 * ∑ a : Fin g, ∑ b : Fin g,
        shiftMatrix g s i a * (∫ x : ℂ, gramIntegrand c r a b x) *
          starRingEnd ℂ (shiftMatrix g s j b)
        = ∑ a : Fin g, ∑ b : Fin g,
            shiftMatrix g s i a * (2 * ∫ x : ℂ, gramIntegrand c r a b x) *
              starRingEnd ℂ (shiftMatrix g s j b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : Fin g, ∑ a : Fin g,
          shiftMatrix g s i a * (2 * ∫ x : ℂ, gramIntegrand c r a b x) *
            starRingEnd ℂ (shiftMatrix g s j b) := Finset.sum_comm
    _ = ∑ b : Fin g,
          (∑ a : Fin g, shiftMatrix g s i a * (2 * ∫ x : ℂ, gramIntegrand c r a b x)) *
            starRingEnd ℂ (shiftMatrix g s j b) :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm

/-! ### 3. Genuine Bergman kernel in $x$-coordinate and local $z = \sqrt{x}$ coordinate -/

/-- The monomial evaluation vector `(1, x, …, x^(g - 1)) : Fin g → ℂ`. -/
def monomialVec (g : ℕ) (x : ℂ) : Fin g → ℂ := fun i ↦ x ^ i.val

lemma monomialVec_def (g : ℕ) (x : ℂ) : monomialVec g x = fun i ↦ x ^ i.val := rfl

@[simp, grind =]
lemma monomialVec_apply (g : ℕ) (x : ℂ) (i : Fin g) : monomialVec g x i = x ^ i.val := rfl

/-- For `1 ≤ g`, the monomial vector `monomialVec g x` is nonzero for every `x : ℂ`. -/
theorem monomialVec_ne_zero {g : ℕ} (hg : 1 ≤ g) (x : ℂ) : monomialVec g x ≠ 0 := fun h ↦ by
  have h0 := congr_fun h ⟨0, hg⟩
  simp [monomialVec] at h0

/-- The binomial shift matrix maps `monomialVec g x` to `monomialVec g (x - s)`. -/
theorem shiftMatrix_mulVec_monomialVec (g : ℕ) (s x : ℂ) :
    shiftMatrix g s *ᵥ monomialVec g x = monomialVec g (x - s) :=
  funext fun i ↦ sum_shiftMatrix_mul_pow g s x i

/-- The Bergman kernel density in the global `x`-coordinate on the hyperelliptic curve
`y² = c ∏ (x - r_k)`: `B_X(x) = Re(m(x)ᴴ G⁻¹ m(x)) / ‖f(x)‖`. -/
def bergmanKernelX {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) : ℝ :=
  ((star (monomialVec g x)) ⬝ᵥ (gramMatrix c r)⁻¹ *ᵥ (monomialVec g x)).re / ‖evalPoly c r x‖

lemma bergmanKernelX_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    bergmanKernelX c r x =
      ((star (monomialVec g x)) ⬝ᵥ (gramMatrix c r)⁻¹ *ᵥ (monomialVec g x)).re /
        ‖evalPoly c r x‖ := rfl

/-- The Bergman kernel density in the local branched coordinate `z = √x` (`x = z²`, `dx = 2z dz`):
`B_Z(z) = 4 ‖z‖² B_X(z²)`. -/
def bergmanKernelZ {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (z : ℂ) : ℝ :=
  4 * ‖z‖ ^ 2 * bergmanKernelX c r (z ^ 2)

lemma bergmanKernelZ_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (z : ℂ) :
    bergmanKernelZ c r z = 4 * ‖z‖ ^ 2 * bergmanKernelX c r (z ^ 2) := rfl

/-- **Orthonormal-basis formula for the Bergman kernel.**
For any change-of-basis matrix `C` orthonormalizing the Gram matrix (`C * G * Cᴴ = 1`),
`bergmanKernelX c r x = (∑ k, ‖(C *ᵥ monomialVec g x) k‖ ^ 2) / ‖evalPoly c r x‖`. -/
theorem bergmanKernelX_eq_sum_orthonormalBasis {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    {C : Matrix (Fin g) (Fin g) ℂ} (hC : C * gramMatrix c r * Cᴴ = 1) (x : ℂ) :
    bergmanKernelX c r x =
      (∑ k : Fin g, ‖(C *ᵥ monomialVec g x) k‖ ^ 2) / ‖evalPoly c r x‖ := by
  have hmul : gramMatrix c r * (Cᴴ * C) = 1 := by
    have h1 : C * (gramMatrix c r * Cᴴ) = 1 := by simpa only [Matrix.mul_assoc] using hC
    simpa only [Matrix.mul_assoc] using _root_.mul_eq_one_comm.1 h1
  rw [bergmanKernelX_def, Matrix.inv_eq_right_inv hmul]
  congr 1
  let v : Fin g → ℂ := monomialVec g x
  have hquad : (star v ⬝ᵥ (Cᴴ * C) *ᵥ v) = ((∑ k : Fin g, ‖(C *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (star v ⬝ᵥ (Cᴴ * C) *ᵥ v) = star v ⬝ᵥ (Cᴴ *ᵥ (C *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = (star v ᵥ* Cᴴ) ⬝ᵥ (C *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
      _ = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = ∑ k : Fin g, ((‖(C *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              change starRingEnd ℂ ((C *ᵥ v) k) * (C *ᵥ v) k = _
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((∑ k : Fin g, ‖(C *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
  rw [hquad, Complex.ofReal_re]

/-- Nonnegativity of `bergmanKernelX c r x` for `c ≠ 0` and injective `r`. -/
theorem bergmanKernelX_nonneg {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (x : ℂ) :
    0 ≤ bergmanKernelX c r x :=
  div_nonneg ((posDef_inv_gramMatrix hc hr).posSemidef.re_dotProduct_nonneg (monomialVec g x))
    (norm_nonneg _)

/-- **Strict positivity of `bergmanKernelX`** off the branch locus for `1 ≤ g`, `c ≠ 0`, and
injective `r`. -/
theorem bergmanKernelX_pos {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ} {x : ℂ}
    (hg : 1 ≤ g) (hc : c ≠ 0) (hr : Function.Injective r) (hx : evalPoly c r x ≠ 0) :
    0 < bergmanKernelX c r x :=
  div_pos ((posDef_inv_gramMatrix hc hr).re_dotProduct_pos (monomialVec_ne_zero hg x))
    (norm_pos_iff.2 hx)

/-- Nonnegativity of `bergmanKernelZ c r z` for `c ≠ 0` and injective `r`. -/
theorem bergmanKernelZ_nonneg {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (z : ℂ) :
    0 ≤ bergmanKernelZ c r z :=
  mul_nonneg (by positivity) (bergmanKernelX_nonneg hc hr (z ^ 2))

/-- **Strict positivity of `bergmanKernelZ`** at `z ≠ 0` off the branch locus
(`evalPoly c r (z^2) ≠ 0`) for `1 ≤ g`, `c ≠ 0`, and injective `r`. -/
theorem bergmanKernelZ_pos {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ} {z : ℂ}
    (hg : 1 ≤ g) (hc : c ≠ 0) (hr : Function.Injective r) (hz : z ≠ 0)
    (hf : evalPoly c r (z ^ 2) ≠ 0) :
    0 < bergmanKernelZ c r z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  exact mul_pos (by positivity) (bergmanKernelX_pos hg hc hr hf)

/-- **Scaling invariance of `bergmanKernelX`** under `c ↦ α * c` (`α ≠ 0`). -/
theorem bergmanKernelX_smul {g : ℕ} {α c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hα : α ≠ 0) (hc : c ≠ 0) (hr : Function.Injective r) (x : ℂ) :
    bergmanKernelX (α * c) r x = bergmanKernelX c r x := by
  have hαn : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
  have hαnC : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hαn
  have hG_inv : (gramMatrix (α * c) r)⁻¹ = (‖α‖ : ℂ) • (gramMatrix c r)⁻¹ := by
    rw [gramMatrix_smul hα c r]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hαnC, one_smul]
    exact Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hc hr)
  rw [bergmanKernelX_def, bergmanKernelX_def, hG_inv, evalPoly_smul, norm_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_div_mul_left _ _ hαn

/-- **Scaling invariance of `bergmanKernelZ`** under `c ↦ α * c` (`α ≠ 0`). -/
theorem bergmanKernelZ_smul {g : ℕ} {α c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hα : α ≠ 0) (hc : c ≠ 0) (hr : Function.Injective r) (z : ℂ) :
    bergmanKernelZ (α * c) r z = bergmanKernelZ c r z := by
  rw [bergmanKernelZ_def, bergmanKernelZ_def, bergmanKernelX_smul hα hc hr]

/-- **Translation invariance of `bergmanKernelX`** under simultaneous shift `r k ↦ r k - s` and
`x ↦ x - s`. -/
theorem bergmanKernelX_shift {g : ℕ} {c : ℂ} {r : Fin (2 * g + 1) → ℂ}
    (hc : c ≠ 0) (hr : Function.Injective r) (s x : ℂ) :
    bergmanKernelX c (fun k ↦ r k - s) (x - s) = bergmanKernelX c r x := by
  let S : Matrix (Fin g) (Fin g) ℂ := shiftMatrix g s
  let G : Matrix (Fin g) (Fin g) ℂ := gramMatrix c r
  have hS_inv : S⁻¹ * S = 1 := by
    dsimp [S]; rw [inv_shiftMatrix, shiftMatrix_mul, neg_add_cancel, shiftMatrix_zero]
  have hSH_inv : Sᴴ * (Sᴴ)⁻¹ = 1 := by
    rw [← Matrix.conjTranspose_nonsing_inv, ← Matrix.conjTranspose_mul, hS_inv,
      Matrix.conjTranspose_one]
  have hG_shift_inv : (gramMatrix c (fun k ↦ r k - s))⁻¹ = (Sᴴ)⁻¹ * G⁻¹ * S⁻¹ := by
    rw [gramMatrix_shift hc hr s, Matrix.mul_inv_rev (S * G) Sᴴ, Matrix.mul_inv_rev S G,
      Matrix.mul_assoc]
  rw [bergmanKernelX_def, bergmanKernelX_def, hG_shift_inv, evalPoly_shift,
    ← shiftMatrix_mulVec_monomialVec g s x]
  congr 2
  let v : Fin g → ℂ := monomialVec g x
  have hmat : Sᴴ * (((Sᴴ)⁻¹ * G⁻¹ * S⁻¹) * S) = G⁻¹ := by
    calc
      Sᴴ * (((Sᴴ)⁻¹ * G⁻¹ * S⁻¹) * S) = (Sᴴ * (Sᴴ)⁻¹) * G⁻¹ * (S⁻¹ * S) := by
        simp only [Matrix.mul_assoc]
      _ = G⁻¹ := by rw [hSH_inv, hS_inv]; simp
  calc
    star (S *ᵥ v) ⬝ᵥ ((Sᴴ)⁻¹ * G⁻¹ * S⁻¹) *ᵥ (S *ᵥ v)
        = (star v ᵥ* Sᴴ) ⬝ᵥ (((Sᴴ)⁻¹ * G⁻¹ * S⁻¹) * S) *ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
    _ = star v ⬝ᵥ (Sᴴ * (((Sᴴ)⁻¹ * G⁻¹ * S⁻¹) * S)) *ᵥ v := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star v ⬝ᵥ G⁻¹ *ᵥ v := by rw [hmat]

/-! ### 4. $L^2$ removable singularity theorem on a punctured disk -/

/-- Circle mean-value inequality on a circle of radius `r ∈ (0, ρ)` inside a holomorphic closed
disk `closedBall z ρ`. -/
private lemma circle_norm_le_lintegral {f : ℂ → ℂ} {z : ℂ} {ρ r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall z ρ)) (hr0 : 0 < r) (hrρ : r < ρ) :
    ENNReal.ofReal (2 * Real.pi * ‖f z‖) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖f (z + Complex.polarCoord.symm (r, θ))‖ := by
  have hsub_cl : closedBall z r ⊆ closedBall z ρ := closedBall_subset_closedBall hrρ.le
  have hdiff_cl : DiffContOnCl ℂ f (ball z |r|) := by
    rw [abs_of_pos hr0]
    exact ⟨hf.mono (ball_subset_closedBall.trans hsub_cl),
      (hf.mono hsub_cl).continuousOn.mono closure_ball_subset_closedBall⟩
  have hper : Function.Periodic (fun θ : ℝ ↦ f (circleMap z r θ)) (2 * Real.pi) := fun θ ↦ by
    simp only [circleMap]; congr 2
    rw [show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
  have hint_shift :
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap z r θ)) =
        ∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  have hpolar_eq : ∀ θ : ℝ, circleMap z r θ = z + Complex.polarCoord.symm (r, θ) := fun θ ↦ by
    rw [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]; push_cast; ring
  have hnorm_le : 2 * Real.pi * ‖f z‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖f (z + Complex.polarCoord.symm (r, θ))‖ := by
    have h1 : ‖f z‖ = (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ)‖ := by
      rw [← hdiff_cl.circleAverage, Real.circleAverage_def, hint_shift, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 Real.two_pi_pos)]
    have h2 : ‖∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ)‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap z r θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
    have h3 : 2 * Real.pi * ‖f z‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap z r θ)‖ := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]; exact h2
    simpa only [hpolar_eq] using h3
  have hcont_θ : ContinuousOn (fun θ : ℝ ↦ ‖f (z + Complex.polarCoord.symm (r, θ))‖)
      (Icc (-Real.pi) Real.pi) := by
    have hpc : Continuous fun θ : ℝ ↦ z + Complex.polarCoord.symm (r, θ) := by
      have heq : (fun θ : ℝ ↦ z + Complex.polarCoord.symm (r, θ)) =
          fun θ ↦ z + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) :=
        funext fun θ ↦ by rw [Complex.polarCoord_symm_apply]
      rw [heq]
      fun_prop
    refine hf.continuousOn.norm.comp hpc.continuousOn fun θ _ ↦ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
      abs_of_pos hr0]
    exact hrρ.le
  have hint_θ : IntegrableOn (fun θ : ℝ ↦ ‖f (z + Complex.polarCoord.symm (r, θ))‖)
      (Ioo (-Real.pi) Real.pi) :=
    (hcont_θ.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hnorm_le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- Area mean-value norm bound on a holomorphic disk: if `f` is complex differentiable on
`closedBall z ρ` (`0 < ρ`), then `π ρ² ‖f z‖² ≤ ∫ w in ball z ρ, ‖f w‖²`. -/
private lemma pi_mul_sq_mul_norm_sq_le_setIntegral_ball {f : ℂ → ℂ} {z : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (closedBall z ρ)) :
    Real.pi * ρ ^ 2 * ‖f z‖ ^ 2 ≤ ∫ w in ball z ρ, ‖f w‖ ^ 2 := by
  have hnorm_int : IntegrableOn (fun w : ℂ ↦ ‖f w‖) (ball z ρ) :=
    (hf.continuousOn.norm.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall
  have hsq_int : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ 2) (ball z ρ) :=
    ((hf.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall
  -- Step 1: Integrate the circle mean-value inequality radially via polar coordinates.
  have hL1_enn : ENNReal.ofReal (Real.pi * ρ ^ 2 * ‖f z‖) ≤
      ∫⁻ w in ball z ρ, ENNReal.ofReal ‖f w‖ := by
    have hpc_cont : Continuous Complex.polarCoord.symm := by
      have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [heq]; fun_prop
    let f0 : ℂ → ℝ≥0∞ := (ball (0 : ℂ) ρ).indicator fun u ↦ ENNReal.ofReal ‖f (z + u)‖
    have hf0_meas : Measurable f0 := by
      classical
      have hcont_ball : ContinuousOn (fun u : ℂ ↦ ENNReal.ofReal ‖f (z + u)‖) (ball (0 : ℂ) ρ) :=
        ENNReal.continuous_ofReal.comp_continuousOn <|
          hf.continuousOn.norm.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦ by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            exact (mem_ball_zero_iff.1 hu).le
      have hpw : f0 = (ball (0 : ℂ) ρ).piecewise (fun u ↦ ENNReal.ofReal ‖f (z + u)‖) 0 := by
        funext u; simp [f0, Set.piecewise, Set.indicator]
      rw [hpw]
      exact hcont_ball.measurable_piecewise continuous_zero.continuousOn measurableSet_ball
    have hshift_vol : (∫⁻ w in ball z ρ, ENNReal.ofReal ‖f w‖) = ∫⁻ u : ℂ, f0 u := by
      rw [← lintegral_indicator measurableSet_ball]
      have hind : (fun u : ℂ ↦ (ball z ρ).indicator (fun w ↦ ENNReal.ofReal ‖f w‖) (z + u)) =
          f0 := funext fun u ↦ by
        by_cases hu : u ∈ ball (0 : ℂ) ρ
        · have hzu : z + u ∈ ball z ρ := by simpa [mem_ball, dist_eq_norm] using hu
          simp [f0, indicator_of_mem hu, indicator_of_mem hzu]
        · have hzu : z + u ∉ ball z ρ := by simpa [mem_ball, dist_eq_norm] using hu
          simp [f0, indicator_of_notMem hu, indicator_of_notMem hzu]
      rw [← (measurePreserving_add_left volume z).lintegral_comp_emb
        (MeasurableEquiv.addLeft z).measurableEmbedding]
      exact lintegral_congr (congr_fun hind)
    rw [hshift_vol, ← Complex.lintegral_comp_polarCoord_symm f0]
    let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1 * f0 (Complex.polarCoord.symm p)
    have hH_meas : Measurable H :=
      measurable_fst.ennreal_ofReal.mul (hf0_meas.comp hpc_cont.measurable)
    have hH_ton :
        (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • f0 (Complex.polarCoord.symm p)) =
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (r, θ) := by
      have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
      rw [htarget]
      change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hH_meas.aemeasurable]
    rw [hH_ton]
    have hle_ioo :
        (∫⁻ r in Ioo (0 : ℝ) ρ, ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (r, θ)) ≤
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (r, θ) :=
      lintegral_mono_set fun _ hr ↦ hr.1
    refine le_trans ?_ hle_ioo
    have hlhs :
        ENNReal.ofReal (Real.pi * ρ ^ 2 * ‖f z‖) =
          ∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi * ‖f z‖) := by
      have hm_r : Measurable fun r : ℝ ↦ ENNReal.ofReal r := measurable_id.ennreal_ofReal
      rw [lintegral_mul_const _ hm_r]
      have hr1 : (∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal r) = ENNReal.ofReal (ρ ^ 2 / 2) := by
        have h := TauCeti.lintegral_ofReal_pow_Ioo (k := 1) hρ.le
        norm_num at h
        exact h
      rw [hr1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hlhs]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hinner_eq :
        (∫⁻ θ in Ioo (-Real.pi) Real.pi, H (r, θ)) =
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ‖f (z + Complex.polarCoord.symm (r, θ))‖ := by
      have hmeas_θ : Measurable fun θ : ℝ ↦ f0 (Complex.polarCoord.symm (r, θ)) :=
        hf0_meas.comp (hpc_cont.measurable.comp (measurable_const.prodMk measurable_id))
      change (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * f0 (Complex.polarCoord.symm (r, θ))) = _
      rw [lintegral_const_mul _ hmeas_θ]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]; exact hr.2
      exact indicator_of_mem hmem _
    rw [hinner_eq]
    exact mul_le_mul_right (circle_norm_le_lintegral hf hr.1 hr.2) _
  -- Step 2: Pass from `L¹` to `L²` on `ball z ρ` via `0 ≤ ∫ (‖f w‖ - c₀)²`.
  have hL1 : Real.pi * ρ ^ 2 * ‖f z‖ ≤ ∫ w in ball z ρ, ‖f w‖ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int
      (Eventually.of_forall fun _ ↦ norm_nonneg _)] at hL1_enn
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 hL1_enn
  have hvol : (volume.restrict (ball z ρ)).real Set.univ = Real.pi * ρ ^ 2 := by
    rw [measureReal_def, Measure.restrict_apply_univ, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have hV_pos : 0 < Real.pi * ρ ^ 2 := by positivity
  let A : ℝ := ∫ w in ball z ρ, ‖f w‖
  let B : ℝ := ∫ w in ball z ρ, ‖f w‖ ^ 2
  let c0 : ℝ := A / (Real.pi * ρ ^ 2)
  have hconst_int : IntegrableOn (fun _ : ℂ ↦ c0 ^ 2) (ball z ρ) := by
    refine integrableOn_const ?_
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hcs_nonneg : 0 ≤ B - 2 * c0 * A + c0 ^ 2 * (Real.pi * ρ ^ 2) := by
    have h0 : 0 ≤ ∫ w in ball z ρ, (‖f w‖ - c0) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hfun : (fun w : ℂ ↦ (‖f w‖ - c0) ^ 2) =
        fun w ↦ (‖f w‖ ^ 2 - (2 * c0) * ‖f w‖) + c0 ^ 2 := funext fun _ ↦ by ring
    have hsub_int : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ 2 - (2 * c0) * ‖f w‖) (ball z ρ) :=
      hsq_int.sub (hnorm_int.const_mul (2 * c0))
    rw [hfun, integral_add hsub_int hconst_int, integral_sub hsq_int (hnorm_int.const_mul (2 * c0)),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← measureReal_restrict_apply_univ,
      hvol] at h0
    linarith
  have hA_sq : A ^ 2 ≤ (Real.pi * ρ ^ 2) * B := by
    have hcalc : B - 2 * c0 * A + c0 ^ 2 * (Real.pi * ρ ^ 2) =
        (Real.pi * ρ ^ 2 * B - A ^ 2) / (Real.pi * ρ ^ 2) := by
      dsimp [c0]; field_simp [hV_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hcs_nonneg
    rcases hcs_nonneg with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hcomb : (Real.pi * ρ ^ 2) * (Real.pi * ρ ^ 2 * ‖f z‖ ^ 2) ≤ (Real.pi * ρ ^ 2) * B :=
    calc
      (Real.pi * ρ ^ 2) * (Real.pi * ρ ^ 2 * ‖f z‖ ^ 2) = (Real.pi * ρ ^ 2 * ‖f z‖) ^ 2 := by ring
      _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hL1 2
      _ ≤ (Real.pi * ρ ^ 2) * B := hA_sq
  exact le_of_mul_le_mul_left hcomb hV_pos

/-- **$L^2$ removable singularity theorem on a punctured disk.**
If `f : ℂ → ℂ` is complex differentiable on `Metric.ball z₀ R \ {z₀}` (`0 < R`) and belongs to
`L²(Metric.ball z₀ R)`, then `f` extends to a function `g : ℂ → ℂ` analytic on the full open disk
`Metric.ball z₀ R` agreeing with `f` on `Metric.ball z₀ R \ {z₀}`. -/
theorem exists_analyticOnNhd_of_memLp_puncturedBall {z₀ : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball z₀ R \ {z₀}))
    (hf : MemLp f 2 (volume.restrict (ball z₀ R))) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z₀ R) ∧ EqOn f g (ball z₀ R \ {z₀}) := by
  have hsq_int : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ 2) (ball z₀ R) := by
    simpa [IntegrableOn] using hf.integrable_norm_pow two_ne_zero
  -- Step 1: Dominated convergence gives `∫ w in ball z₀ (R / (n + 1)), ‖f w‖² → 0`.
  have hshrink : Tendsto (fun n : ℕ ↦ ∫ w in ball z₀ (R / (n + 1 : ℝ)), ‖f w‖ ^ 2)
      atTop (𝓝 0) := by
    let F : ℕ → ℂ → ℝ := fun n ↦ (ball z₀ (R / (n + 1 : ℝ))).indicator fun w ↦ ‖f w‖ ^ 2
    let bound : ℂ → ℝ := (ball z₀ R).indicator fun w ↦ ‖f w‖ ^ 2
    have hbound_int : Integrable bound volume :=
      (integrable_indicator_iff measurableSet_ball).2 hsq_int
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
      have hrad : R / (n + 1 : ℝ) ≤ R := div_le_self hR.le (by linarith)
      have heq : F n = (ball z₀ (R / (n + 1 : ℝ))).indicator bound := funext fun w ↦ by
        by_cases hw : w ∈ ball z₀ (R / (n + 1 : ℝ))
        · simp [F, bound, indicator_of_mem hw, indicator_of_mem (ball_subset_ball hrad hw)]
        · simp [F, indicator_of_notMem hw]
      rw [heq]; exact hbound_int.aestronglyMeasurable.indicator measurableSet_ball
    have hF_bound : ∀ n : ℕ, ∀ᵐ w ∂volume, ‖F n w‖ ≤ bound w := fun n ↦
      Eventually.of_forall fun w ↦ by
        have hrad : R / (n + 1 : ℝ) ≤ R := div_le_self hR.le (by linarith)
        by_cases hw : w ∈ ball z₀ (R / (n + 1 : ℝ))
        · simp [F, bound, indicator_of_mem hw, indicator_of_mem (ball_subset_ball hrad hw)]
        · simp only [F, bound, indicator_of_notMem hw, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) w
    have hF_lim : ∀ᵐ w ∂volume, Tendsto (fun n : ℕ ↦ F n w) atTop (𝓝 0) := by
      have hne : ∀ᵐ w ∂volume, w ≠ z₀ := by
        rw [ae_iff, show {w : ℂ | ¬ w ≠ z₀} = {z₀} by ext; simp]
        exact measure_singleton z₀
      filter_upwards [hne] with w hw
      have hdist : 0 < dist w z₀ := dist_pos.2 hw
      obtain ⟨N, hN⟩ := exists_nat_gt (R / dist w z₀)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hle : R / (n + 1 : ℝ) ≤ dist w z₀ := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        have h1 : R / dist w z₀ < (n + 1 : ℝ) := by
          have : (N : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
        linarith [(div_lt_iff₀ hdist).1 h1]
      exact (indicator_of_notMem (by rw [mem_ball, not_lt]; exact hle) _).symm
    simpa [F, integral_indicator measurableSet_ball] using
      tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  -- Step 2: Area mean-value gives `f z - f z₀ = o((z - z₀)⁻¹)` as `z → z₀`, `z ≠ z₀`.
  have ho : (fun z : ℂ ↦ f z - f z₀) =o[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hshrink).2 _
      (by positivity : 0 < (Real.pi / 4) * (ε / 2) ^ 2)).exists
    let rN : ℝ := R / (N + 1 : ℝ)
    have hrN_pos : 0 < rN := div_pos hR (by positivity)
    let δ1 : ℝ := min (R / 2) (min (2 * rN / 3) (ε / (2 * (‖f z₀‖ + 1))))
    have hδ1_pos : 0 < δ1 := lt_min (half_pos hR) (lt_min (by positivity) (by positivity))
    have hmem : ball z₀ δ1 \ {z₀} ∈ 𝓝[≠] z₀ := by
      rw [Set.sdiff_eq, inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds z₀ hδ1_pos)
    filter_upwards [hmem] with z ⟨hz_ball, hz_ne⟩
    rw [mem_ball, dist_eq_norm] at hz_ball
    have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz_ne)
    let ρ : ℝ := ‖z - z₀‖ / 2
    have hρ_pos : 0 < ρ := half_pos hz_pos
    have hcl_sub : closedBall z ρ ⊆ ball z₀ R \ {z₀} := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      refine ⟨?_, fun hw0 ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hR2 : ‖z - z₀‖ < R / 2 := hz_ball.trans_le (min_le_left _ _)
        have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - z₀)
        dsimp [ρ] at hw; linarith
      · rw [hw0, norm_sub_rev] at hw; dsimp [ρ] at hw; linarith
    have hball_sub_rN : ball z ρ ⊆ ball z₀ rN := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have hrN_bd : ‖z - z₀‖ < 2 * rN / 3 :=
        hz_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - z₀)
      dsimp [ρ] at hw; linarith
    have hmv := pi_mul_sq_mul_norm_sq_le_setIntegral_ball hρ_pos (hd.mono hcl_sub)
    have hmono : (∫ w in ball z ρ, ‖f w‖ ^ 2) ≤ ∫ w in ball z₀ rN, ‖f w‖ ^ 2 :=
      setIntegral_mono_set (hsq_int.mono_set (ball_subset_ball (div_le_self hR.le (by linarith))))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hball_sub_rN.eventuallySubset
    have hsq_lt : (‖z - z₀‖ * ‖f z‖) ^ 2 < (ε / 2) ^ 2 := by
      have h1 : (Real.pi / 4) * (‖z - z₀‖ * ‖f z‖) ^ 2 < (Real.pi / 4) * (ε / 2) ^ 2 :=
        calc
          (Real.pi / 4) * (‖z - z₀‖ * ‖f z‖) ^ 2 = Real.pi * ρ ^ 2 * ‖f z‖ ^ 2 := by
            dsimp [ρ]; ring
          _ ≤ ∫ w in ball z ρ, ‖f w‖ ^ 2 := hmv
          _ ≤ ∫ w in ball z₀ rN, ‖f w‖ ^ 2 := hmono
          _ < (Real.pi / 4) * (ε / 2) ^ 2 := hN
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hprod_le : ‖z - z₀‖ * ‖f z‖ ≤ ε / 2 := by
      nlinarith [mul_nonneg hz_pos.le (norm_nonneg (f z))]
    have hconst_le : ‖z - z₀‖ * ‖f z₀‖ ≤ ε / 2 := by
      have hbd : ‖z - z₀‖ < ε / (2 * (‖f z₀‖ + 1)) :=
        hz_ball.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hmul : ‖z - z₀‖ * (2 * (‖f z₀‖ + 1)) < ε :=
        (lt_div_iff₀ (by positivity)).1 hbd
      nlinarith [norm_nonneg (f z₀)]
    have htot : ‖z - z₀‖ * ‖f z - f z₀‖ ≤ ε :=
      calc
        ‖z - z₀‖ * ‖f z - f z₀‖ ≤ ‖z - z₀‖ * (‖f z‖ + ‖f z₀‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hz_pos.le
        _ ≤ ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ hz_pos, mul_comm]
    exact htot
  -- Step 3: Apply Riemann's removable singularity theorem and pass to `AnalyticOnNhd`.
  let g : ℂ → ℂ := Function.update f z₀ (limUnder (𝓝[≠] z₀) f)
  exact ⟨g, (Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds z₀ hR) hd
    ho).analyticOnNhd isOpen_ball, fun z hz ↦ by simp [g, Function.update_of_ne hz.2]⟩

/-! ### 5. Nontrivial genus-$1$ witnesses -/

/-- The three branch points `![0, 1, 2] : Fin 3 → ℂ` are pairwise distinct. -/
private lemma injective_zero_one_two : Function.Injective (![0, 1, 2] : Fin 3 → ℂ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Nontrivial genus-$1$ witness: the canonical $L^2$ Gram matrix for `y² = x(x - 1)(x - 2)` is
positive definite. -/
theorem posDef_gramMatrix_genusOne_witness :
    (gramMatrix (g := 1) 1 ![0, 1, 2]).PosDef :=
  posDef_gramMatrix one_ne_zero injective_zero_one_two

/-- Nontrivial genus-$1$ witness: the Bergman kernel `bergmanKernelX` for `y² = x(x - 1)(x - 2)`
is strictly positive at every point away from `{0, 1, 2}`. -/
theorem bergmanKernelX_pos_genusOne_witness {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ 2) :
    0 < bergmanKernelX (g := 1) 1 ![0, 1, 2] x := by
  refine bergmanKernelX_pos le_rfl one_ne_zero injective_zero_one_two ?_
  rw [evalPoly_ne_zero_iff]
  refine ⟨one_ne_zero, fun k ↦ ?_⟩
  fin_cases k <;> simpa

/-- Concrete numerical evaluation: `0 < bergmanKernelX` at `x = 3` on `y² = x(x - 1)(x - 2)`. -/
theorem bergmanKernelX_pos_genusOne_three :
    0 < bergmanKernelX (g := 1) 1 ![0, 1, 2] 3 :=
  bergmanKernelX_pos_genusOne_witness (by norm_num) (by norm_num) (by norm_num)

/-- Concrete numerical evaluation: `0 < bergmanKernelZ` at `z = 2` on `y² = x(x - 1)(x - 2)`. -/
theorem bergmanKernelZ_pos_genusOne_two :
    0 < bergmanKernelZ (g := 1) 1 ![0, 1, 2] 2 := by
  refine bergmanKernelZ_pos le_rfl one_ne_zero injective_zero_one_two (by norm_num) ?_
  rw [evalPoly_ne_zero_iff]
  refine ⟨one_ne_zero, fun k ↦ ?_⟩
  fin_cases k <;> norm_num

/-- Concrete affine curve witnesses on `y² = x(x - 1)(x - 2)`: `(2, 0)` is a branch point fixed by
the hyperelliptic involution, and `(3, √6)` lies on the curve. -/
theorem affineCurve_genusOne_witness :
    ((2 : ℂ), (0 : ℂ)) ∈ AffineCurve (polyOfRoots (g := 1) 1 ![0, 1, 2]) ∧
      involution ((2 : ℂ), (0 : ℂ)) = ((2 : ℂ), (0 : ℂ)) ∧
      ((3 : ℂ), (Real.sqrt 6 : ℂ)) ∈ AffineCurve (polyOfRoots (g := 1) 1 ![0, 1, 2]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_affineCurve_iff, eval_polyOfRoots]
    simpa using (evalPoly_at_root (g := 1) 1 ![0, 1, 2] 2).symm
  · rw [involution_fixed_iff]
  · rw [mem_affineCurve_iff, eval_polyOfRoots, evalPoly_def]
    have hsq : ((Real.sqrt 6 : ℂ)) ^ 2 = (6 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    rw [hsq, Fin.prod_univ_three]
    norm_num

end

end Hyperelliptic

end
