module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolvent
public import PaperLib.Probability.RandomMatrixUniversality.JointLocalLaw
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Smooth Edge Observables and Two-Sided Poisson Counting Sandwich

This module constructs smooth cutoff functionals `edgeObs` of the Poisson-smoothed eigenvalue
counting function `edgeCountSmooth` and proves the deterministic and probabilistic Erdős--Yau--Yin
two-sided upper-edge sandwich bounds for standard real symmetric Wigner ensembles.

## Main declarations

* `ProbabilityTheory.bumpBase`, `ProbabilityTheory.chiBase`, `ProbabilityTheory.chiCutoff`,
  `ProbabilityTheory.edgeObs`: `C^∞` antitone `[0, 1]`-valued cutoffs equal to `1` on
  `(-∞, r + 1/3]` and `0` on `[r + 2/3, ∞)`, with uniformly bounded derivatives of all orders.
* `ProbabilityTheory.edgeCountSmooth`: normalized integral of `Im Tr (A - (y + i η) • 1)⁻¹` over
  `[a, b]`, together with its exact arctangent representation `edgeCountSmooth_eq_sum_arctan`,
  monotonicity in the lower endpoint, and deterministic upper/lower sandwich bounds.
* `ProbabilityTheory.edge_poisson_sandwich`: probabilistic two-sided sandwich bounding the joint
  `k`-point Airy-rescaled upper-edge probability of any standard real symmetric Wigner family
  `(ν, c₂)` with moment envelope `μ` between the expectations of `edgeSmoothObs` at `±edgeShift N`
  up to `O(N^{-D})`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Smooth Edge Cutoffs -/

section SmoothCutoffs

/-- Smooth compactly supported bump centered at `1/2`, supported in `(1/3, 2/3)`. -/
def bumpBase : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 12, 1 / 6, by norm_num, by norm_num⟩

/-- Definitional expansion of `bumpBase`. -/
theorem bumpBase_def :
    bumpBase = (⟨1 / 12, 1 / 6, by norm_num, by norm_num⟩ : ContDiffBump (1 / 2 : ℝ)) := by rfl

/-- Normalization integral `∫ t, bumpBase t` is strictly positive. -/
theorem integral_bumpBase_pos : 0 < ∫ t : ℝ, bumpBase t :=
  bumpBase.integral_pos

private lemma bumpBase_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 3) : bumpBase t = 0 := by
  refine bumpBase.zero_of_le_dist ?_
  rw [Real.dist_eq, bumpBase_def]
  change (1 / 6 : ℝ) ≤ |t - 1 / 2|
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma bumpBase_eq_zero_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : bumpBase t = 0 := by
  refine bumpBase.zero_of_le_dist ?_
  rw [Real.dist_eq, bumpBase_def]
  change (1 / 6 : ℝ) ≤ |t - 1 / 2|
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma support_bumpBase_subset :
    Function.support bumpBase ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  intro t ht
  constructor
  · by_contra hle
    exact ht (bumpBase_eq_zero_of_le (not_lt.mp hle))
  · by_contra hge
    exact ht (bumpBase_eq_zero_of_ge (not_lt.mp hge))

/-- Smooth antitone base cutoff transitioning from `1` on `(-∞, 1/3]` to `0` on `[2/3, ∞)`. -/
def chiBase (x : ℝ) : ℝ :=
  1 - (∫ t : ℝ, bumpBase t)⁻¹ * ∫ t in (0 : ℝ)..x, bumpBase t

/-- Definitional expansion of `chiBase`. -/
theorem chiBase_def (x : ℝ) :
    chiBase x = 1 - (∫ t : ℝ, bumpBase t)⁻¹ * ∫ t in (0 : ℝ)..x, bumpBase t := by rfl

/-- `chiBase x = 1` whenever `x ≤ 1 / 3`. -/
theorem chiBase_eq_one_of_le {x : ℝ} (hx : x ≤ 1 / 3) : chiBase x = 1 := by
  rw [chiBase_def]
  have hint : ∫ t in (0 : ℝ)..x, bumpBase t = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..x, bumpBase t = ∫ _t in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have htle : t ≤ 1 / 3 := by
        rcases le_total (0 : ℝ) x with h0x | hx0
        · rw [Set.uIoc_of_le h0x] at ht; linarith [ht.2]
        · rw [Set.uIoc_of_ge hx0] at ht; linarith [ht.2]
      exact bumpBase_eq_zero_of_le htle
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint, mul_zero, sub_zero]

/-- `chiBase x = 0` whenever `2 / 3 ≤ x`. -/
theorem chiBase_eq_zero_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : chiBase x = 0 := by
  rw [chiBase_def]
  have hsub : Function.support bumpBase ⊆ Set.Ioc (0 : ℝ) x := fun t ht ↦ by
    have hmem := support_bumpBase_subset ht
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hint : ∫ t in (0 : ℝ)..x, bumpBase t = ∫ t : ℝ, bumpBase t :=
    intervalIntegral.integral_eq_integral_of_support_subset hsub
  rw [hint, inv_mul_cancel₀ integral_bumpBase_pos.ne', sub_self]

/-- `chiBase` is antitone on `ℝ`. -/
theorem chiBase_antitone : Antitone chiBase := by
  intro x y hxy
  rw [chiBase_def, chiBase_def]
  have hcont : Continuous bumpBase := bumpBase.continuous
  have hadd : (∫ t in (0 : ℝ)..x, bumpBase t) + ∫ t in x..y, bumpBase t =
      ∫ t in (0 : ℝ)..y, bumpBase t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x y)
  have hnn : 0 ≤ ∫ t in x..y, bumpBase t :=
    intervalIntegral.integral_nonneg hxy fun t _ ↦ bumpBase.nonneg
  have hinv_nn : 0 ≤ (∫ t : ℝ, bumpBase t)⁻¹ := inv_nonneg.mpr integral_bumpBase_pos.le
  have hle : ∫ t in (0 : ℝ)..x, bumpBase t ≤ ∫ t in (0 : ℝ)..y, bumpBase t := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hinv_nn
  linarith

/-- `0 ≤ chiBase x` for all `x : ℝ`. -/
theorem chiBase_nonneg (x : ℝ) : 0 ≤ chiBase x := by
  have h := chiBase_antitone (le_max_left x (2 / 3 : ℝ))
  rwa [chiBase_eq_zero_of_ge (le_max_right x (2 / 3 : ℝ))] at h

/-- `chiBase x ≤ 1` for all `x : ℝ`. -/
theorem chiBase_le_one (x : ℝ) : chiBase x ≤ 1 := by
  have h := chiBase_antitone (min_le_left x (1 / 3 : ℝ))
  rwa [chiBase_eq_one_of_le (min_le_right x (1 / 3 : ℝ))] at h

/-- Exact first derivative of `chiBase`. -/
theorem hasDerivAt_chiBase (x : ℝ) :
    HasDerivAt chiBase (-(∫ t : ℝ, bumpBase t)⁻¹ * bumpBase x) x := by
  have hcont : Continuous bumpBase := bumpBase.continuous
  have hint : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, bumpBase t) (bumpBase x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 x)
      (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
  have hmul := hint.const_mul (∫ t : ℝ, bumpBase t)⁻¹
  have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hmul
  exact hsub.congr_deriv (by ring)

/-- `chiBase` is `C^∞` on `ℝ`. -/
theorem contDiff_chiBase : ContDiff ℝ ∞ chiBase := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_chiBase x).differentiableAt, ?_⟩
  have hderiv : deriv chiBase = fun x ↦ -(∫ t : ℝ, bumpBase t)⁻¹ * bumpBase x :=
    funext fun x ↦ (hasDerivAt_chiBase x).deriv
  rw [hderiv]
  exact contDiff_const.mul bumpBase.contDiff

private lemma hasCompactSupport_iteratedDeriv_bumpBase :
    ∀ m : ℕ, HasCompactSupport (iteratedDeriv m bumpBase)
  | 0 => by simpa using bumpBase.hasCompactSupport
  | m + 1 => by
      rw [iteratedDeriv_succ]
      exact (hasCompactSupport_iteratedDeriv_bumpBase m).deriv

/-- Every iterated derivative of `chiBase` is globally bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_chiBase (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv m chiBase x| ≤ C := by
  cases m with
  | zero =>
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (chiBase_nonneg x)]
    exact chiBase_le_one x
  | succ m =>
    have hderiv : deriv chiBase = fun x ↦ -(∫ t : ℝ, bumpBase t)⁻¹ * bumpBase x :=
      funext fun x ↦ (hasDerivAt_chiBase x).deriv
    have hcs : HasCompactSupport (iteratedDeriv (m + 1) chiBase) := by
      rw [iteratedDeriv_succ', hderiv]
      have hconst : iteratedDeriv m (fun x ↦ -(∫ t : ℝ, bumpBase t)⁻¹ * bumpBase x) =
          fun x ↦ -(∫ t : ℝ, bumpBase t)⁻¹ * iteratedDeriv m bumpBase x := by
        funext x
        exact iteratedDeriv_const_mul_field _ _
      rw [hconst]
      exact (hasCompactSupport_iteratedDeriv_bumpBase m).mul_left
    have hcont : Continuous (iteratedDeriv (m + 1) chiBase) :=
      contDiff_chiBase.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
    exact ⟨max C 0, le_max_right _ _, fun x ↦
      le_trans (by simpa [Real.norm_eq_abs] using hC x) (le_max_left _ _)⟩

/-- Shifted smooth cutoff for eigenvalue rank `r`: equals `1` for `x ≤ r + 1/3` and `0` for
`r + 2/3 ≤ x`. -/
def chiCutoff (r : ℕ) (x : ℝ) : ℝ :=
  chiBase (x - (r : ℝ))

/-- Definitional expansion of `chiCutoff`. -/
theorem chiCutoff_def (r : ℕ) (x : ℝ) : chiCutoff r x = chiBase (x - (r : ℝ)) := by rfl

/-- At rank `0`, `chiCutoff 0` coincides with `chiBase`. -/
@[simp] theorem chiCutoff_zero (x : ℝ) : chiCutoff 0 x = chiBase x := by
  simp [chiCutoff_def]

/-- `chiCutoff r x = 1` whenever `x ≤ r + 1 / 3`. -/
theorem chiCutoff_eq_one_of_le (r : ℕ) {x : ℝ} (hx : x ≤ (r : ℝ) + 1 / 3) :
    chiCutoff r x = 1 :=
  chiBase_eq_one_of_le (by linarith)

/-- `chiCutoff r x = 0` whenever `r + 2 / 3 ≤ x`. -/
theorem chiCutoff_eq_zero_of_ge (r : ℕ) {x : ℝ} (hx : (r : ℝ) + 2 / 3 ≤ x) :
    chiCutoff r x = 0 :=
  chiBase_eq_zero_of_ge (by linarith)

/-- `chiCutoff r` is antitone on `ℝ`. -/
theorem chiCutoff_antitone (r : ℕ) : Antitone (chiCutoff r) := fun _ _ hxy ↦
  chiBase_antitone (sub_le_sub_right hxy _)

/-- `0 ≤ chiCutoff r x` for all `r` and `x`. -/
theorem chiCutoff_nonneg (r : ℕ) (x : ℝ) : 0 ≤ chiCutoff r x :=
  chiBase_nonneg _

/-- `chiCutoff r x ≤ 1` for all `r` and `x`. -/
theorem chiCutoff_le_one (r : ℕ) (x : ℝ) : chiCutoff r x ≤ 1 :=
  chiBase_le_one _

/-- `chiCutoff r` is `C^∞` on `ℝ`. -/
theorem contDiff_chiCutoff (r : ℕ) : ContDiff ℝ ∞ (chiCutoff r) :=
  contDiff_chiBase.comp (contDiff_id.sub contDiff_const)

/-- Shifting `chiBase` commutes with `iteratedDeriv`. -/
theorem iteratedDeriv_chiCutoff (r m : ℕ) (x : ℝ) :
    iteratedDeriv m (chiCutoff r) x = iteratedDeriv m chiBase (x - (r : ℝ)) := by
  have h : chiCutoff r = fun u ↦ chiBase (u - (r : ℝ)) := funext (chiCutoff_def r)
  rw [h]
  exact congrFun (iteratedDeriv_comp_sub_const m chiBase (r : ℝ)) x

/-- Uniform derivative bound on `chiCutoff r`, independent of `r` and `x`. -/
theorem exists_bound_iteratedDeriv_chiCutoff (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (x : ℝ), |iteratedDeriv m (chiCutoff r) x| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_iteratedDeriv_chiBase m
  exact ⟨C, hC_nn, fun r x ↦ by rw [iteratedDeriv_chiCutoff]; exact hC (x - (r : ℝ))⟩

/-- Product smooth edge observable `∏_{r < k} chiCutoff r (v r)`. -/
def edgeObs (k : ℕ) (v : Fin k → ℝ) : ℝ :=
  cutoffProduct chiBase k v

/-- Definitional expansion of `edgeObs`. -/
theorem edgeObs_def (k : ℕ) (v : Fin k → ℝ) :
    edgeObs k v = ∏ r : Fin k, chiCutoff r.val (v r) := by
  simp [edgeObs, cutoffProduct_def, chiCutoff_def]

/-- For `k = 0`, `edgeObs 0` is identically `1`. -/
@[simp] theorem edgeObs_zero (v : Fin 0 → ℝ) : edgeObs 0 v = 1 := by
  simp [edgeObs_def]

/-- `0 ≤ edgeObs k v` for all `k` and `v`. -/
theorem edgeObs_nonneg (k : ℕ) (v : Fin k → ℝ) : 0 ≤ edgeObs k v :=
  cutoffProduct_nonneg chiBase_nonneg k v

/-- `edgeObs k v ≤ 1` for all `k` and `v`. -/
theorem edgeObs_le_one (k : ℕ) (v : Fin k → ℝ) : edgeObs k v ≤ 1 :=
  cutoffProduct_le_one chiBase_nonneg chiBase_le_one k v

/-- `edgeObs k` is coordinatewise antitone. -/
theorem edgeObs_antitone (k : ℕ) {v w : Fin k → ℝ} (hvw : ∀ r, v r ≤ w r) :
    edgeObs k w ≤ edgeObs k v :=
  cutoffProduct_antitone chiBase_nonneg chiBase_antitone k hvw

/-- `edgeObs k` is continuous. -/
theorem continuous_edgeObs (k : ℕ) : Continuous (edgeObs k) :=
  continuous_cutoffProduct contDiff_chiBase.continuous k

end SmoothCutoffs

/-! ### Section 2: Semicircle Edge Bound and Smoothed Eigenvalue Counter -/

section SmoothedCounter

/-- Upper-edge semicircle stability bound: `‖m_sc(z) + 1‖ ≤ √(|z.re - 2| + z.im)` for `z.im > 0`. -/
theorem norm_resolventTransform_semicircleReal_add_one_le {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z + 1‖ ≤ Real.sqrt (|z.re - 2| + z.im) := by
  set m : ℂ := resolventTransform (semicircleReal 0 1) z
  have hquad : m ^ 2 + z * m + 1 = 0 := by
    have hnot : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → (x : ℂ) ≠ z := fun x _ _ h ↦ by
      have him := congrArg Complex.im h
      simp at him
      linarith
    have hq := resolventTransform_semicircleReal_quadratic_eq_zero (a := 0) (v := 1) (z := z)
    simpa [m, sq] using hq (by simpa using hnot)
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hid : (m + 1) ^ 2 = (2 - z) * m := by
    calc (m + 1) ^ 2 = (m ^ 2 + z * m + 1) + (2 - z) * m := by ring
      _ = (2 - z) * m := by rw [hquad, zero_add]
  have h2z : ‖(2 : ℂ) - z‖ ≤ |z.re - 2| + z.im := by
    have hsub : (2 : ℂ) - z = -(((z.re - 2 : ℝ) : ℂ) + (z.im : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hsub, norm_neg]
    calc ‖((z.re - 2 : ℝ) : ℂ) + (z.im : ℂ) * I‖
        ≤ ‖((z.re - 2 : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re - 2| + |z.im| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          simp [Real.norm_eq_abs]
      _ = |z.re - 2| + z.im := by rw [abs_of_pos hz]
  have hsq : ‖m + 1‖ ^ 2 ≤ |z.re - 2| + z.im := by
    calc ‖m + 1‖ ^ 2 = ‖(m + 1) ^ 2‖ := (norm_pow (m + 1) 2).symm
      _ = ‖(2 - z) * m‖ := by rw [hid]
      _ = ‖(2 : ℂ) - z‖ * ‖m‖ := norm_mul _ _
      _ ≤ (|z.re - 2| + z.im) * 1 :=
          mul_le_mul h2z hm_le1 (norm_nonneg _) (by positivity)
      _ = |z.re - 2| + z.im := mul_one _
  calc ‖m + 1‖ = Real.sqrt (‖m + 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (|z.re - 2| + z.im) := Real.sqrt_le_sqrt hsq

/-- Square-root upper-edge bound on `Im m_sc(z)` for `z.im > 0`. -/
theorem je_im_resTrans_semi_le_sqrt {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ Real.sqrt (|z.re - 2| + z.im) := by
  have him : (resolventTransform (semicircleReal 0 1) z).im =
      (resolventTransform (semicircleReal 0 1) z + 1).im := by simp
  rw [him]
  exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
    (norm_resolventTransform_semicircleReal_add_one_le hz)

/-- Poisson-smoothed eigenvalue counting function on `[a, b]` at resolution `η`:
`edgeCountSmooth A a b η = π⁻¹ ∫_a^b Im Tr (A - (y + i η) • 1)⁻¹ dy`. -/
def edgeCountSmooth {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (a b η : ℝ) : ℝ :=
  smoothedCount A a b η

/-- Definitional expansion of `edgeCountSmooth`. -/
theorem edgeCountSmooth_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (a b η : ℝ) :
    edgeCountSmooth A a b η =
      Real.pi⁻¹ * ∫ y in a..b, ((A - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im :=
  smoothedCount_def A a b η

/-- On a degenerate interval `[a, a]`, `edgeCountSmooth` vanishes. -/
@[simp] theorem edgeCountSmooth_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (a η : ℝ) :
    edgeCountSmooth A a a η = 0 :=
  smoothedCount_self A a η

/-- Spectral expansion of `Im Tr (A - (y + i η) • 1)⁻¹` as a sum of Poisson kernels over
`hA.eigenvalues₀`. -/
theorem im_trace_inv_sub_eq_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {y η : ℝ} (hη : η ≠ 0) :
    ((A - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im =
      ∑ j : Fin (Fintype.card (Fin N)), η / ((hA.eigenvalues₀ j - y) ^ 2 + η ^ 2) :=
  im_trace_inv_sub_eq_sum_eigenvalues₀ hA hη

/-- Exact arctangent formula for `edgeCountSmooth A a b η` for any Hermitian matrix `A` and
`η > 0`. -/
theorem edgeCountSmooth_eq_sum_arctan {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {a b η : ℝ} (hη : 0 < η) :
    edgeCountSmooth A a b η =
      ∑ j : Fin (Fintype.card (Fin N)),
        Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
          Real.arctan ((a - hA.eigenvalues₀ j) / η)) :=
  smoothedCount_eq_sum_arctan_eigenvalues₀ hA a b hη.ne'

/-- `edgeCountSmooth (symmMatrixOfUpper N ·) a b η` is continuous for `η > 0`. -/
theorem continuous_edgeCountSmooth_symmMatrixOfUpper (N : ℕ) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : UpperTri N → ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N x) a b η) :=
  (continuous_smoothedCount_hermitian a b hη).comp
    (Continuous.subtype_mk (continuous_symmMatrixOfUpper N) (isHermitian_symmMatrixOfUpper N))

/-- `edgeCountSmooth` is antitone in its lower endpoint `a` when `η > 0`. -/
theorem edgeCountSmooth_antitone_left {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {a₁ a₂ b η : ℝ} (ha : a₁ ≤ a₂) (hη : 0 < η) :
    edgeCountSmooth A a₂ b η ≤ edgeCountSmooth A a₁ b η :=
  smoothedCount_antitone_left hA ha hη

private lemma theta_bounds {a b t η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    0 ≤ Real.pi⁻¹ * (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η)) ∧
    Real.pi⁻¹ * (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η)) ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · refine mul_nonneg (inv_nonneg.mpr hpi.le) (sub_nonneg.mpr ?_)
    exact Real.arctan_mono (div_le_div_of_nonneg_right (sub_le_sub_right hab t) hη.le)
  · have hlt : Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η) ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two ((b - t) / η),
        Real.neg_pi_div_two_lt_arctan ((a - t) / η)]
    calc Real.pi⁻¹ * (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η))
        ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hpi.le)
      _ = 1 := inv_mul_cancel₀ hpi.ne'

private lemma theta_ge_interior {a b t η ℓ : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ)
    (hlo : a + ℓ ≤ t) (hhi : t ≤ b - ℓ) :
    1 - η / ℓ ≤ Real.pi⁻¹ * (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η)) := by
  have hu1_pos : 0 < (b - t) / η := div_pos (by linarith) hη
  have hu1_inv_le : ((b - t) / η)⁻¹ ≤ η / ℓ := by
    rw [inv_div]; exact div_le_div_of_nonneg_left hη.le hℓ (by linarith)
  have hb_lb : Real.pi / 2 - η / ℓ ≤ Real.arctan ((b - t) / η) := by
    have hinv := Real.arctan_inv_of_pos (inv_pos.mpr hu1_pos)
    rw [inv_inv] at hinv
    rw [hinv]
    linarith [(Real.arctan_le_self (inv_nonneg.mpr hu1_pos.le)).trans hu1_inv_le]
  have hu2_pos : 0 < (t - a) / η := div_pos (by linarith) hη
  have hu2_inv_le : ((t - a) / η)⁻¹ ≤ η / ℓ := by
    rw [inv_div]; exact div_le_div_of_nonneg_left hη.le hℓ (by linarith)
  have ha_ub : Real.arctan ((a - t) / η) ≤ -(Real.pi / 2) + η / ℓ := by
    have hneg : (a - t) / η = -((t - a) / η) := by ring
    rw [hneg, Real.arctan_neg]
    have hinv := Real.arctan_inv_of_pos (inv_pos.mpr hu2_pos)
    rw [inv_inv] at hinv
    rw [hinv]
    linarith [(Real.arctan_le_self (inv_nonneg.mpr hu2_pos.le)).trans hu2_inv_le]
  have hdiff : Real.pi - 2 * (η / ℓ) ≤
      Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 2 * Real.pi⁻¹ ≤ 1 := by
    rw [mul_comm, ← div_eq_inv_mul]; exact (div_le_one hpi).mpr Real.two_le_pi
  calc 1 - η / ℓ
      ≤ 1 - (2 * Real.pi⁻¹) * (η / ℓ) := by
        linarith [mul_le_mul_of_nonneg_right h2pi (by positivity : 0 ≤ η / ℓ)]
    _ = Real.pi⁻¹ * (Real.pi - 2 * (η / ℓ)) := by field_simp [hpi.ne']
    _ ≤ Real.pi⁻¹ * (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hpi.le)

/-- Deterministic upper bound on `edgeCountSmooth A a b η` in terms of the sharp eigenvalue count
above `a - ℓ` plus a Poisson tail controlled by `Im Tr (A - (a + i ℓ) • 1)⁻¹`. -/
theorem edgeCountSmooth_le_card_add_im_trace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {a b η ℓ : ℝ} (hab : a ≤ b) (hη : 0 < η) (hℓ : 0 < ℓ) :
    edgeCountSmooth A a b η ≤
      ((Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
        a - ℓ < hA.eigenvalues₀ j)).card : ℝ) +
      (2 / Real.pi) * (b - a) * (η / ℓ) *
        ((A - ((a : ℂ) + (ℓ : ℂ) * I) • 1)⁻¹.trace).im :=
  smoothedCount_le_card_add_im_trace hA hab hη hℓ

/-- Deterministic lower sandwich: if all eigenvalues satisfy `λ_j ≤ b - ℓ` and `k (η / ℓ) ≤ 1/3`,
then `edgeObs k (X(E_r - ℓ, b, η))` is bounded above by the indicator of `∀ r, λ_r ≤ E_r`. -/
theorem edgeObs_le_indicator_eigenvalues₀ {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E : Fin k → ℝ} {b η ℓ : ℝ}
    (hη : 0 < η) (hℓ : 0 < ℓ) (hE_le : ∀ r : Fin k, E r - ℓ ≤ b)
    (heig_ub : ∀ j : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ j ≤ b - ℓ)
    (herr : (k : ℝ) * (η / ℓ) ≤ 1 / 3) :
    edgeObs k (fun r ↦ edgeCountSmooth A (E r - ℓ) b η) ≤
      Set.indicator
        {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
          hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r}
        (fun _ ↦ (1 : ℝ)) A := by
  by_cases hmem : ∀ r : Fin k,
      hA.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r
  · have hA_mem : A ∈ {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
        hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r} :=
      fun _ r ↦ hmem r
    rw [Set.indicator_of_mem hA_mem]
    exact edgeObs_le_one k _
  · have hA_nmem : A ∉ {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
        hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r} :=
      fun h ↦ hmem (h hA)
    rw [Set.indicator_of_notMem hA_nmem]
    push Not at hmem
    obtain ⟨r₀, hr₀⟩ := hmem
    set T : Finset (Fin (Fintype.card (Fin N))) :=
      Finset.univ.filter (fun j ↦ j.val ≤ r₀.val)
    have hT_card : T.card = r₀.val + 1 := by
      have hcard_lt : r₀.val + 1 ≤ Fintype.card (Fin N) := by
        simpa using Nat.succ_le_of_lt (lt_of_lt_of_le r₀.isLt hkN)
      have hbij : T = (Finset.range (r₀.val + 1)).attach.image
          (fun m ↦ (⟨m.val, lt_of_lt_of_le (Finset.mem_range.mp m.property) hcard_lt⟩ :
            Fin (Fintype.card (Fin N)))) := by
        ext j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.val, Nat.lt_succ_of_le hj, rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact Nat.lt_succ_iff.mp hm
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    have hX_lb : (r₀.val : ℝ) + 2 / 3 ≤ edgeCountSmooth A (E r₀ - ℓ) b η := by
      rw [edgeCountSmooth_eq_sum_arctan hA hη]
      have hsub : ∑ j ∈ T, (1 - η / ℓ) ≤
          ∑ j : Fin (Fintype.card (Fin N)),
            Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
              Real.arctan (((E r₀ - ℓ) - hA.eigenvalues₀ j) / η)) := by
        calc ∑ j ∈ T, (1 - η / ℓ)
            ≤ ∑ j ∈ T, Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
                Real.arctan (((E r₀ - ℓ) - hA.eigenvalues₀ j) / η)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ ⟨r₀.val, by simpa using lt_of_lt_of_le r₀.isLt hkN⟩ :=
                (Finset.mem_filter.mp hj).2
              have hlam_ge : (E r₀ - ℓ) + ℓ ≤ hA.eigenvalues₀ j := by
                have hant := hA.eigenvalues₀_antitone hjle
                linarith
              exact theta_ge_interior hη hℓ hlam_ge (heig_ub j)
          _ ≤ ∑ j : Fin (Fintype.card (Fin N)),
                Real.pi⁻¹ * (Real.arctan ((b - hA.eigenvalues₀ j) / η) -
                  Real.arctan (((E r₀ - ℓ) - hA.eigenvalues₀ j) / η)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun j _ _ ↦
                (theta_bounds (hE_le r₀) hη).1
      have hT_val : ∑ _j ∈ T, (1 - η / ℓ) = ((r₀.val : ℝ) + 1) * (1 - η / ℓ) := by
        rw [Finset.sum_const, hT_card, nsmul_eq_mul]; push_cast; ring
      have hr0_le : ((r₀.val : ℝ) + 1) * (η / ℓ) ≤ (k : ℝ) * (η / ℓ) := by
        have hnat : (r₀.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r₀.isLt
        exact mul_le_mul_of_nonneg_right hnat (by positivity)
      linarith
    have hchi0 : chiCutoff r₀.val (edgeCountSmooth A (E r₀ - ℓ) b η) = 0 :=
      chiCutoff_eq_zero_of_ge r₀.val hX_lb
    have hprod0 : edgeObs k (fun r ↦ edgeCountSmooth A (E r - ℓ) b η) = 0 := by
      rw [edgeObs_def]
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) hchi0
    linarith

/-- Deterministic upper sandwich: if the Poisson tail at each `E_r + ℓ + i ℓ` is at most `1/3`,
then the indicator of `∀ r, λ_r ≤ E_r` is bounded above by `edgeObs k (X(E_r + ℓ, b, η))`. -/
theorem indicator_eigenvalues₀_le_edgeObs {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E : Fin k → ℝ} {b η ℓ : ℝ}
    (hη : 0 < η) (hℓ : 0 < ℓ) (hE_le : ∀ r : Fin k, E r + ℓ ≤ b)
    (herr : ∀ r : Fin k, (2 / Real.pi) * (b - (E r + ℓ)) * (η / ℓ) *
      ((A - (((E r + ℓ : ℝ) : ℂ) + (ℓ : ℂ) * I) • 1)⁻¹.trace).im ≤ 1 / 3) :
    Set.indicator
        {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
          hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r}
        (fun _ ↦ (1 : ℝ)) A ≤
      edgeObs k (fun r ↦ edgeCountSmooth A (E r + ℓ) b η) := by
  by_cases hmem : ∀ r : Fin k,
      hA.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r
  · have hA_mem : A ∈ {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
        hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r} :=
      fun _ r ↦ hmem r
    rw [Set.indicator_of_mem hA_mem]
    have hprod1 : edgeObs k (fun r ↦ edgeCountSmooth A (E r + ℓ) b η) = 1 := by
      rw [edgeObs_def]
      refine Finset.prod_eq_one fun r _ ↦ chiCutoff_eq_one_of_le r.val ?_
      have hub := edgeCountSmooth_le_card_add_im_trace hA (hE_le r) hη hℓ
      have hcard_le : ((Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
          (E r + ℓ) - ℓ < hA.eigenvalues₀ j)).card : ℝ) ≤ (r.val : ℝ) := by
        have hsub : Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
              (E r + ℓ) - ℓ < hA.eigenvalues₀ j) ⊆
            Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦ j.val < r.val) := by
          intro j hj
          have hgt : E r < hA.eigenvalues₀ j := by linarith [(Finset.mem_filter.mp hj).2]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          by_contra hge
          have hle : (⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ :
              Fin (Fintype.card (Fin N))) ≤ j := not_lt.mp hge
          linarith [hA.eigenvalues₀_antitone hle, hmem r]
        have hlt_card : (Finset.univ.filter
            (fun j : Fin (Fintype.card (Fin N)) ↦ j.val < r.val)).card = r.val := by
          have hrN : r.val ≤ Fintype.card (Fin N) := by
            simpa using le_of_lt (lt_of_lt_of_le r.isLt hkN)
          have hbij : Finset.univ.filter
              (fun j : Fin (Fintype.card (Fin N)) ↦ j.val < r.val) =
            (Finset.range r.val).attach.image
              (fun m ↦ (⟨m.val, lt_of_lt_of_le (Finset.mem_range.mp m.property) hrN⟩ :
                Fin (Fintype.card (Fin N)))) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            constructor
            · intro hj; exact ⟨j.val, hj, rfl⟩
            · rintro ⟨m, hm, rfl⟩; exact hm
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hnat : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
            (E r + ℓ) - ℓ < hA.eigenvalues₀ j)).card ≤ r.val :=
          (Finset.card_le_card hsub).trans_eq hlt_card
        exact_mod_cast hnat
      linarith [herr r]
    linarith
  · have hA_nmem : A ∉ {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
        hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ E r} :=
      fun h ↦ hmem (h hA)
    rw [Set.indicator_of_notMem hA_nmem]
    exact edgeObs_nonneg k _

end SmoothedCounter

/-! ### Section 3: Canonical Edge Scales and Probabilistic Two-Sided Sandwich -/

section ProbabilisticSandwich

/-- Rigidity exponent `ε₀ = 1/300` for the upper cutoff `E_+ = 2 + N^{-2/3 + ε₀}`. -/
def edgeEps0 : ℝ := 1 / 300

/-- Definitional expansion of `edgeEps0`. -/
theorem edgeEps0_def : edgeEps0 = 1 / 300 := by rfl

/-- Shift exponent `δ_s = 1/300` for `ℓ = N^{-2/3 - δ_s}`. -/
def edgeDelta : ℝ := 1 / 300

/-- Definitional expansion of `edgeDelta`. -/
theorem edgeDelta_def : edgeDelta = 1 / 300 := by rfl

/-- Smoothing exponent `ε₁ = 1/50` for `η = N^{-2/3 - ε₁}`. -/
def edgeEtaExp : ℝ := 1 / 50

/-- Definitional expansion of `edgeEtaExp`. -/
theorem edgeEtaExp_def : edgeEtaExp = 1 / 50 := by rfl

/-- Threshold shift `ℓ = N^{-2/3 - 1/300}`. -/
def edgeShift (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - edgeDelta)

/-- Definitional expansion of `edgeShift`. -/
theorem edgeShift_def (N : ℕ) : edgeShift N = (N : ℝ) ^ (-(2 : ℝ) / 3 - edgeDelta) := by rfl

/-- Upper integration endpoint `b = 2 + N^{-2/3 + 1/300} + N^{-2/3 - 1/300}`. -/
def edgeUpper (N : ℕ) : ℝ :=
  2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) + edgeShift N

/-- Definitional expansion of `edgeUpper`. -/
theorem edgeUpper_def (N : ℕ) :
    edgeUpper N = 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) + edgeShift N := by rfl

/-- Poisson smoothing scale `η = N^{-2/3 - 1/50}`. -/
def edgeEta (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - edgeEtaExp)

/-- Definitional expansion of `edgeEta`. -/
theorem edgeEta_def (N : ℕ) : edgeEta N = (N : ℝ) ^ (-(2 : ℝ) / 3 - edgeEtaExp) := by rfl

/-- Airy-rescaled upper-edge threshold `E(t) = 2 + t * N^{-2/3}`. -/
def edgeThresh (N : ℕ) (t : ℝ) : ℝ := 2 + t * (N : ℝ) ^ (-(2 : ℝ) / 3)

/-- Definitional expansion of `edgeThresh`. -/
theorem edgeThresh_def (N : ℕ) (t : ℝ) :
    edgeThresh N t = 2 + t * (N : ℝ) ^ (-(2 : ℝ) / 3) := by rfl

/-- Smooth upper-edge observable evaluated on `symmMatrixOfUpper N x`. -/
def edgeSmoothObs {N k : ℕ} (a : Fin k → ℝ) (b η : ℝ) (x : UpperTri N → ℝ) : ℝ :=
  edgeObs k (fun r ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a r) b η)

/-- Definitional expansion of `edgeSmoothObs`. -/
theorem edgeSmoothObs_def {N k : ℕ} (a : Fin k → ℝ) (b η : ℝ) (x : UpperTri N → ℝ) :
    edgeSmoothObs a b η x =
      edgeObs k (fun r ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a r) b η) := by rfl

/-- `edgeSmoothObs` takes values in `[0, 1]`. -/
theorem edgeSmoothObs_nonneg {N k : ℕ} (a : Fin k → ℝ) (b η : ℝ) (x : UpperTri N → ℝ) :
    0 ≤ edgeSmoothObs a b η x :=
  edgeObs_nonneg k _

/-- `edgeSmoothObs` is bounded above by `1`. -/
theorem edgeSmoothObs_le_one {N k : ℕ} (a : Fin k → ℝ) (b η : ℝ) (x : UpperTri N → ℝ) :
    edgeSmoothObs a b η x ≤ 1 :=
  edgeObs_le_one k _

/-- `edgeSmoothObs` is monotone in its lower endpoint tuple `a` when `η > 0`. -/
theorem edgeSmoothObs_mono_left {N k : ℕ} {a₁ a₂ : Fin k → ℝ} {b η : ℝ}
    (ha : ∀ r, a₁ r ≤ a₂ r) (hη : 0 < η) (x : UpperTri N → ℝ) :
    edgeSmoothObs a₁ b η x ≤ edgeSmoothObs a₂ b η x :=
  edgeObs_antitone k fun r ↦
    edgeCountSmooth_antitone_left (isHermitian_symmMatrixOfUpper N x) (ha r) hη

/-- `edgeSmoothObs` is continuous on `UpperTri N → ℝ` when `η > 0`. -/
theorem continuous_edgeSmoothObs {N k : ℕ} (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous (edgeSmoothObs (N := N) a b η) := by
  unfold edgeSmoothObs
  exact (continuous_edgeObs k).comp
    (continuous_pi fun r ↦ continuous_edgeCountSmooth_symmMatrixOfUpper N (a r) b hη)

/-- `edgeSmoothObs` is integrable against any finite measure when `η > 0`. -/
theorem integrable_edgeSmoothObs {N k : ℕ} (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η)
    {P : Measure (UpperTri N → ℝ)} [IsFiniteMeasure P] :
    Integrable (edgeSmoothObs (N := N) a b η) P :=
  Integrable.of_bound (continuous_edgeSmoothObs a b hη).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (edgeSmoothObs_nonneg a b η x)]
      exact edgeSmoothObs_le_one a b η x)

private lemma measurableSet_jointEdgeEvent {N k : ℕ} (hkN : k ≤ N) (s : Fin k → ℝ) :
    MeasurableSet {x : UpperTri N → ℝ | ∀ r : Fin k,
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_symmMatrixOfUpper N x).eigenvalues₀
          ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r} := by
  have heq : {x : UpperTri N → ℝ | ∀ r : Fin k,
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_symmMatrixOfUpper N x).eigenvalues₀
          ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r} =
      ⋂ r : Fin k, {x : UpperTri N → ℝ | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_symmMatrixOfUpper N x).eigenvalues₀
          ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r} := by
    ext x; simp
  rw [heq]
  have heig : Continuous (fun x : UpperTri N → ℝ ↦
      (isHermitian_symmMatrixOfUpper N x).eigenvalues₀) := by
    have hsub : Continuous (fun x : UpperTri N → ℝ ↦
        (⟨symmMatrixOfUpper N x, isHermitian_symmMatrixOfUpper N x⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
      Continuous.subtype_mk (continuous_symmMatrixOfUpper N) _
    exact (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp hsub
  refine MeasurableSet.iInter fun r ↦ ?_
  have hcont : Continuous (fun x : UpperTri N → ℝ ↦
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_symmMatrixOfUpper N x).eigenvalues₀
          ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ - 2)) :=
    continuous_const.mul (((continuous_apply _).comp heig).sub continuous_const)
  exact measurableSet_le hcont.measurable measurable_const

private lemma integral_le_add_compl {α : Type*} [MeasurableSpace α] {P : Measure α}
    (hP : IsFiniteMeasure P) {f g : α → ℝ} {Ω : Set α} (hΩ : MeasurableSet Ω)
    (hf : Integrable f P) (hg : Integrable g P)
    (hf_le : ∀ x, f x ≤ 1) (hg_nn : ∀ x, 0 ≤ g x)
    (hfg : ∀ x ∈ Ω, f x ≤ g x) :
    ∫ x, f x ∂P ≤ (∫ x, g x ∂P) + P.real Ωᶜ := by
  have hpoint : ∀ x, f x ≤ g x + Ωᶜ.indicator (1 : α → ℝ) x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
      exact hfg x hx
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      linarith [hf_le x, hg_nn x]
  have hind : Integrable (Ωᶜ.indicator (1 : α → ℝ)) P :=
    (integrable_const_iff.mpr (Or.inr hP)).indicator hΩ.compl
  calc ∫ x, f x ∂P
      ≤ ∫ x, (g x + Ωᶜ.indicator (1 : α → ℝ) x) ∂P :=
        integral_mono hf (hg.add hind) hpoint
    _ = (∫ x, g x ∂P) + ∫ x, Ωᶜ.indicator (1 : α → ℝ) x ∂P :=
        integral_add hg hind
    _ = (∫ x, g x ∂P) + P.real Ωᶜ := by
        rw [integral_indicator_one hΩ.compl]

private lemma isFiniteMeasure_pi_of_prob {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] : IsFiniteMeasure (Measure.pi ν) :=
  inferInstance

/-- **Probabilistic two-sided Poisson sandwich at the upper edge**: for every moment envelope `μ`,
dimension `k`, threshold tuple `s : Fin k → ℝ`, and decay exponent `D : ℕ`, there exist uniform
`N₀ ≥ max 1024 k` and `C_prob ≥ 0` such that for all `N ≥ N₀` and every standard real symmetric
Wigner family `(ν, c₂)` with moment envelope `μ`, the joint `k`-point Airy-rescaled upper-edge
probability is sandwiched between the expectations of `edgeSmoothObs` at `edgeThresh N (s r) ∓
edgeShift N` up to `C_prob / N^D`. -/
theorem edge_poisson_sandwich (μ : ℕ → ℝ) {k : ℕ} (s : Fin k → ℝ) (D : ℕ) :
    ∃ (N₀ : ℕ) (C_prob : ℝ), max 1024 k ≤ N₀ ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ),
        IsStandardRealWignerFamily N ν c₂ μ →
        let p : ℝ := (Measure.pi ν).real {x : UpperTri N → ℝ | ∀ r : Fin k,
          (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((if hr : r.val < N then
              (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ ⟨r.val, by simpa using hr⟩
            else 0) - 2) ≤ s r}
        (∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s r) - edgeShift N)
            (edgeUpper N) (edgeEta N) x ∂Measure.pi ν) - C_prob / (N : ℝ) ^ D ≤ p ∧
        p ≤ (∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s r) + edgeShift N)
            (edgeUpper N) (edgeEta N) x ∂Measure.pi ν) + C_prob / (N : ℝ) ^ D := by
  obtain ⟨N_s, C_s, hNs_1024, hCs_nn, hstrong⟩ :=
    strong_local_semicircle_law_real_wigner μ (ε := (1 : ℝ) / 300) (by norm_num) D
  obtain ⟨N_r, C_r, hNr_1024, hCr_nn, hrig⟩ :=
    measureReal_exists_eigenvalue_gt_le μ (ε₀ := edgeEps0) (by rw [edgeEps0_def]; norm_num) D
  set S_max : ℝ := Finset.univ.sup' ⟨0, by simp⟩
    (fun r : Fin (k + 1) ↦ if hr : r.val < k then |s ⟨r.val, hr⟩| else 0) + 1
  have hS_max_ge : ∀ r : Fin k, |s r| ≤ S_max := by
    intro r
    have hmem : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (k + 1)) ∈ Finset.univ := Finset.mem_univ _
    have hsup := Finset.le_sup'
      (f := fun j : Fin (k + 1) ↦ if hj : j.val < k then |s ⟨j.val, hj⟩| else 0) hmem
    simp only [r.isLt, ↓reduceDIte, Fin.eta] at hsup
    linarith
  have hS_max_pos : 0 < S_max := by
    have h0 := Finset.le_sup'
      (f := fun j : Fin (k + 1) ↦ if hj : j.val < k then |s ⟨j.val, hj⟩| else 0)
      (Finset.mem_univ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))
    simp only [lt_irrefl, ↓reduceDIte] at h0
    linarith
  obtain ⟨N_1, _, hN_1⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := (k : ℝ)) (α := (1 : ℝ) / 60) (ε := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨N_2, _, hN_2⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := S_max + 2) (α := (1 : ℝ) / 300) (ε := 1) (by norm_num) (by norm_num)
  obtain ⟨N_3, _, hN_3⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 12) (α := (1 : ℝ) / 150) (ε := 1 / 3) (by norm_num) (by norm_num)
  set N₀ : ℕ := max (max 1024 k) (max N_s (max N_r (max N_1 (max N_2 N_3))))
  set C_prob : ℝ := C_s + C_r
  refine ⟨N₀, C_prob, le_max_left _ _, add_nonneg hCs_nn hCr_nn, fun N hN ν c₂ hW ↦ ?_⟩
  have hN1024 : 1024 ≤ N := ((le_max_left 1024 k).trans (le_max_left _ _)).trans hN
  have hkN : k ≤ N := ((le_max_right 1024 k).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_s : N_s ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_r : N_r ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have h1_N := hN_1 N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have h2_N := hN_2 N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
  have h3_N := hN_3 N ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
  obtain ⟨Ω_s, hΩs_meas, hΩs_good, hΩs_prob⟩ := hstrong N hN_s
  obtain ⟨Ω_r, hΩr_meas, hΩr_good, hΩr_prob⟩ := hrig N hN_r
  have hfin : IsFiniteMeasure (Measure.pi ν) :=
    @isFiniteMeasure_pi_of_prob N ν ((isStandardRealWignerFamily_def N ν c₂ μ).mp hW).1
  have hη_pos : 0 < edgeEta N := Real.rpow_pos_of_pos hNpos _
  have hℓ_pos : 0 < edgeShift N := Real.rpow_pos_of_pos hNpos _
  have hSmax_N : (S_max + 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤
      (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
    have hmul := mul_le_mul_of_nonneg_right h2_N
      (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + edgeEps0)).le
    rw [one_mul, mul_assoc, ← Real.rpow_add hNpos] at hmul
    have hexp : -((1 : ℝ) / 300) + (-(2 : ℝ) / 3 + edgeEps0) = -(2 : ℝ) / 3 := by
      rw [edgeEps0_def]; ring
    rwa [hexp] at hmul
  have hℓ_le_m23 : edgeShift N ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [edgeShift_def]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [edgeDelta_def]; norm_num)
  have hE_add_le : ∀ r : Fin k, edgeThresh N (s r) + edgeShift N ≤ edgeUpper N := by
    intro r
    rw [edgeThresh_def, edgeUpper_def]
    have hsr : s r * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ (S_max + 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      have : s r ≤ S_max + 2 := by linarith [(le_abs_self (s r)).trans (hS_max_ge r)]
      exact mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hNpos _).le
    linarith
  have hE_sub_le : ∀ r : Fin k, edgeThresh N (s r) - edgeShift N ≤ edgeUpper N := fun r ↦ by
    linarith [hE_add_le r, hℓ_pos]
  have hk_err : (k : ℝ) * (edgeEta N / edgeShift N) ≤ 1 / 3 := by
    have hdiv : edgeEta N / edgeShift N = (N : ℝ) ^ (-((1 : ℝ) / 60)) := by
      rw [edgeEta_def, edgeShift_def, ← Real.rpow_sub hNpos]
      congr 1; rw [edgeEtaExp_def, edgeDelta_def]; ring
    rw [hdiv]; exact h1_N
  set A_ev : Set (UpperTri N → ℝ) := {x : UpperTri N → ℝ | ∀ r : Fin k,
    (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((isHermitian_symmMatrixOfUpper N x).eigenvalues₀
        ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r}
  have hA_eq_if : {x : UpperTri N → ℝ | ∀ r : Fin k,
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((if hr : r.val < N then
          (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ ⟨r.val, by simpa using hr⟩
        else 0) - 2) ≤ s r} = A_ev := by
    ext x
    simp only [Set.mem_ofPred_eq, A_ev]
    refine forall_congr' fun r ↦ ?_
    have hr : r.val < N := lt_of_lt_of_le r.isLt hkN
    simp only [hr, ↓reduceDIte]
  have hA_meas : MeasurableSet A_ev := measurableSet_jointEdgeEvent hkN s
  have hA_iff : ∀ x : UpperTri N → ℝ, x ∈ A_ev ↔ ∀ r : Fin k,
      (isHermitian_symmMatrixOfUpper N x).eigenvalues₀
        ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤ edgeThresh N (s r) := by
    intro x
    refine forall_congr' fun r ↦ ?_
    rw [edgeThresh_def]
    have hmul_inv : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hpos23 : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hposm23 : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    set lam_r : ℝ := (isHermitian_symmMatrixOfUpper N x).eigenvalues₀
      ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_right h hposm23.le
      have h2 : (N : ℝ) ^ ((2 : ℝ) / 3) * (lam_r - 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) = lam_r - 2 := by
        calc (N : ℝ) ^ ((2 : ℝ) / 3) * (lam_r - 2) * (N : ℝ) ^ (-(2 : ℝ) / 3)
            = ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3)) * (lam_r - 2) := by ring
          _ = lam_r - 2 := by rw [hmul_inv, one_mul]
      linarith
    · intro h
      have h1 : lam_r - 2 ≤ s r * (N : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hpos23.le
      have h3 : (N : ℝ) ^ ((2 : ℝ) / 3) * (s r * (N : ℝ) ^ (-(2 : ℝ) / 3)) = s r := by
        calc (N : ℝ) ^ ((2 : ℝ) / 3) * (s r * (N : ℝ) ^ (-(2 : ℝ) / 3))
            = s r * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
          _ = s r := by rw [hmul_inv, mul_one]
      linarith
  have hind_eq : ∀ x : UpperTri N → ℝ,
      Set.indicator
          {M : Matrix (Fin N) (Fin N) ℂ | ∀ (hM : M.IsHermitian) (r : Fin k),
            hM.eigenvalues₀ ⟨r.val, by simpa using lt_of_lt_of_le r.isLt hkN⟩ ≤
              edgeThresh N (s r)}
          (fun _ ↦ (1 : ℝ)) (symmMatrixOfUpper N x) =
        A_ev.indicator (1 : (UpperTri N → ℝ) → ℝ) x := by
    intro x
    by_cases hxA : x ∈ A_ev
    · rw [Set.indicator_of_mem hxA, Pi.one_apply, Set.indicator_of_mem]
      intro _ r; exact (hA_iff x).mp hxA r
    · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem]
      intro hM; exact hxA ((hA_iff x).mpr (hM (isHermitian_symmMatrixOfUpper N x)))
  have hind_int : Integrable (A_ev.indicator (1 : (UpperTri N → ℝ) → ℝ)) (Measure.pi ν) :=
    (integrable_const_iff.mpr (Or.inr hfin)).indicator hA_meas
  have hp_eq : (Measure.pi ν).real A_ev =
      ∫ x, A_ev.indicator (1 : (UpperTri N → ℝ) → ℝ) x ∂Measure.pi ν :=
    (integral_indicator_one hA_meas).symm
  have hΩr_p : (Measure.pi ν).real Ω_rᶜ ≤ C_prob / (N : ℝ) ^ D := by
    have h1 := hΩr_prob ν c₂ hW
    have h2 : C_r / (N : ℝ) ^ D ≤ (C_s + C_r) / (N : ℝ) ^ D :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  have hΩs_p : (Measure.pi ν).real Ω_sᶜ ≤ C_prob / (N : ℝ) ^ D := by
    have h1 := hΩs_prob ν c₂ hW
    have h2 : C_s / (N : ℝ) ^ D ≤ (C_s + C_r) / (N : ℝ) ^ D :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  dsimp only
  rw [hA_eq_if]
  constructor
  · -- Lower sandwich via upper-edge rigidity event `Ω_r`
    have hpoint : ∀ x ∈ Ω_r,
        edgeSmoothObs (fun r ↦ edgeThresh N (s r) - edgeShift N) (edgeUpper N) (edgeEta N) x ≤
          A_ev.indicator (1 : (UpperTri N → ℝ) → ℝ) x := by
      intro x hx
      have heig_ub : ∀ j : Fin (Fintype.card (Fin N)),
          (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ j ≤ edgeUpper N - edgeShift N := by
        intro j
        rw [edgeUpper_def, add_sub_cancel_right]
        exact hΩr_good x hx j
      have hdet := edgeObs_le_indicator_eigenvalues₀ hkN (isHermitian_symmMatrixOfUpper N x)
        hη_pos hℓ_pos hE_sub_le heig_ub hk_err
      rwa [← edgeSmoothObs_def, hind_eq x] at hdet
    have hint_le := integral_le_add_compl hfin hΩr_meas
      (@integrable_edgeSmoothObs N k _ _ _ hη_pos (Measure.pi ν) hfin) hind_int
      (edgeSmoothObs_le_one _ _ _) (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hpoint
    linarith [hp_eq, hΩr_p]
  · -- Upper sandwich via strong local semicircle law event `Ω_s`
    have hpoint : ∀ x ∈ Ω_s,
        A_ev.indicator (1 : (UpperTri N → ℝ) → ℝ) x ≤
          edgeSmoothObs (fun r ↦ edgeThresh N (s r) + edgeShift N) (edgeUpper N) (edgeEta N) x := by
      intro x hx
      have herr_r : ∀ r : Fin k,
          (2 / Real.pi) * (edgeUpper N - (edgeThresh N (s r) + edgeShift N)) *
            (edgeEta N / edgeShift N) *
            ((symmMatrixOfUpper N x -
              (((edgeThresh N (s r) + edgeShift N : ℝ) : ℂ) +
                (edgeShift N : ℂ) * I) • 1)⁻¹.trace).im ≤ 1 / 3 := by
        intro r
        set a : ℝ := edgeThresh N (s r) + edgeShift N
        set z : ℂ := (a : ℂ) + (edgeShift N : ℂ) * I
        have hz_re : z.re = a := by simp [z]
        have hz_im : z.im = edgeShift N := by simp [z]
        have ha_diff : |a - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
          have h1 : a - 2 = s r * (N : ℝ) ^ (-(2 : ℝ) / 3) + edgeShift N := by
            dsimp only [a]; rw [edgeThresh_def]; ring
          rw [h1]
          calc |s r * (N : ℝ) ^ (-(2 : ℝ) / 3) + edgeShift N|
              ≤ |s r * (N : ℝ) ^ (-(2 : ℝ) / 3)| + |edgeShift N| := abs_add_le _ _
            _ = |s r| * (N : ℝ) ^ (-(2 : ℝ) / 3) + edgeShift N := by
                rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _), abs_of_pos hℓ_pos]
            _ ≤ S_max * (N : ℝ) ^ (-(2 : ℝ) / 3) + (N : ℝ) ^ (-(2 : ℝ) / 3) :=
                add_le_add (mul_le_mul_of_nonneg_right (hS_max_ge r)
                  (Real.rpow_pos_of_pos hNpos _).le) hℓ_le_m23
            _ ≤ (S_max + 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
                have hnn : 0 ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := (Real.rpow_pos_of_pos hNpos _).le
                linarith
            _ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := hSmax_N
        have hN_eps0_le1 : (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by rw [edgeEps0_def]; norm_num)
        have hz_re_le : |z.re| ≤ (N : ℝ) := by
          rw [hz_re]
          have h3 : |a| ≤ 3 := by
            have := abs_add_le (a - 2) 2
            simp only [sub_add_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
            linarith
          have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
          linarith
        have hz_im_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z.im := by
          rw [hz_im, edgeShift_def]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [edgeDelta_def]; norm_num)
        have hz_im_hi : z.im ≤ 10 := by
          rw [hz_im, edgeShift_def]
          exact (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1
            (by rw [edgeDelta_def]; norm_num)).trans (by norm_num)
        have hloc := (hΩs_good x hx z hz_re_le hz_im_lo hz_im_hi).1
        have hm_im_le : (resolventTransform (semicircleReal 0 1) z).im ≤
            2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 600) := by
          have hsq := je_im_resTrans_semi_le_sqrt (hz_im ▸ hℓ_pos)
          rw [hz_re, hz_im] at hsq
          have hℓ_le_e0 : edgeShift N ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
            rw [edgeShift_def]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1
              (by rw [edgeDelta_def, edgeEps0_def]; norm_num)
          have hsum : |a - 2| + edgeShift N ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
            linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + edgeEps0)]
          calc (resolventTransform (semicircleReal 0 1) z).im
              ≤ Real.sqrt (|a - 2| + edgeShift N) := hsq
            _ ≤ Real.sqrt (4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0)) := Real.sqrt_le_sqrt hsum
            _ = Real.sqrt 4 * Real.sqrt ((N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0)) :=
                Real.sqrt_mul (by norm_num) _
            _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 600) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
                congr 2; rw [edgeEps0_def]; ring
        have htr_im_le : ((symmMatrixOfUpper N x - z • 1)⁻¹.trace).im ≤
            3 * (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300) := by
          have hnorm_im : (((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace).im ≤
              (resolventTransform (semicircleReal 0 1) z).im +
                (N : ℝ) ^ ((1 : ℝ) / 300) / ((N : ℝ) * edgeShift N) := by
            set w : ℂ := ((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace -
              resolventTransform (semicircleReal 0 1) z
            have h1 : (((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace).im -
                (resolventTransform (semicircleReal 0 1) z).im ≤ ‖w‖ := by
              have hsub : w.im = (((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace).im -
                  (resolventTransform (semicircleReal 0 1) z).im := Complex.sub_im _ _
              rw [← hsub]
              exact (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
            rw [hz_im] at hloc
            linarith
          have hscale : ((symmMatrixOfUpper N x - z • 1)⁻¹.trace).im =
              (N : ℝ) * (((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace).im := by
            have hrew : ((N : ℂ)⁻¹) * (symmMatrixOfUpper N x - z • 1)⁻¹.trace =
                ((N : ℝ)⁻¹ : ℝ) • (symmMatrixOfUpper N x - z • 1)⁻¹.trace := by
              rw [Complex.real_smul]; simp
            rw [hrew, Complex.smul_im, smul_eq_mul]
            field_simp [hNpos.ne']
          rw [hscale]
          have hterm1 : (N : ℝ) * (resolventTransform (semicircleReal 0 1) z).im ≤
              2 * (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300) := by
            calc (N : ℝ) * (resolventTransform (semicircleReal 0 1) z).im
                ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 600)) :=
                  mul_le_mul_of_nonneg_left hm_im_le hNpos.le
              _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 600)) := by
                  rw [Real.rpow_one]; ring
              _ = 2 * (N : ℝ) ^ ((2 : ℝ) / 3 + (1 : ℝ) / 600) := by
                  rw [← Real.rpow_add hNpos]; congr 2; ring
              _ ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
          have hterm2 : (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 300) / ((N : ℝ) * edgeShift N)) =
              (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300) := by
            have hcancel : (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 300) / ((N : ℝ) * edgeShift N)) =
                (N : ℝ) ^ ((1 : ℝ) / 300) / edgeShift N := by
              field_simp [hNpos.ne', hℓ_pos.ne']
            rw [hcancel, edgeShift_def, ← Real.rpow_sub hNpos]
            congr 1; rw [edgeDelta_def]; ring
          have hmul := mul_le_mul_of_nonneg_left hnorm_im hNpos.le
          rw [mul_add, hterm2] at hmul
          linarith
        have hba_le : edgeUpper N - a ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
          have h1 : edgeUpper N - a =
              (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) - s r * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
            dsimp only [a]; rw [edgeUpper_def, edgeThresh_def]; ring
          have h2 : -(s r * (N : ℝ) ^ (-(2 : ℝ) / 3)) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
            have hsr : -s r ≤ S_max + 2 := by
              linarith [(neg_le_abs (s r)).trans (hS_max_ge r)]
            have hm := mul_le_mul_of_nonneg_right hsr
              (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)).le
            linarith
          linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + edgeEps0)]
        have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
        have hba_nn : 0 ≤ edgeUpper N - a := sub_nonneg.mpr (hE_add_le r)
        have him_nn : 0 ≤ ((symmMatrixOfUpper N x - z • 1)⁻¹.trace).im := by
          rw [im_trace_inv_sub_eq_sum (isHermitian_symmMatrixOfUpper N x) hℓ_pos.ne']
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
        have hdiv_eta : edgeEta N / edgeShift N = (N : ℝ) ^ (-(1 : ℝ) / 60) := by
          rw [edgeEta_def, edgeShift_def, ← Real.rpow_sub hNpos]
          congr 1; rw [edgeEtaExp_def, edgeDelta_def]; ring
        calc (2 / Real.pi) * (edgeUpper N - a) * (edgeEta N / edgeShift N) *
                ((symmMatrixOfUpper N x - z • 1)⁻¹.trace).im
            ≤ 1 * (4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0)) * (N : ℝ) ^ (-(1 : ℝ) / 60) *
                (3 * (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300)) := by
              rw [hdiv_eta]
              gcongr
          _ = 12 * ((N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) * (N : ℝ) ^ (-(1 : ℝ) / 60) *
                (N : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 300)) := by ring
          _ = 12 * (N : ℝ) ^ (-((1 : ℝ) / 150)) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
              congr 2; rw [edgeEps0_def]; ring
          _ ≤ 1 / 3 := h3_N
      have hdet := indicator_eigenvalues₀_le_edgeObs hkN (isHermitian_symmMatrixOfUpper N x)
        hη_pos hℓ_pos hE_add_le herr_r
      rwa [← edgeSmoothObs_def, hind_eq x] at hdet
    have hint_le := integral_le_add_compl hfin hΩs_meas hind_int
      (@integrable_edgeSmoothObs N k _ _ _ hη_pos (Measure.pi ν) hfin)
      (fun x ↦ by by_cases hx : x ∈ A_ev <;> simp [hx])
      (edgeSmoothObs_nonneg _ _ _) hpoint
    linarith [hp_eq, hΩs_p]

end ProbabilisticSandwich

end ProbabilityTheory
