module

public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.Symmetrization.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Support Functions and Convex-Hull Circumference in the Complex Plane

This module develops the planar support function `Complex.expSupportFun`, the convex-body bridge
`Complex.finsetConvexHullBody`, and the convex-hull circumference `Complex.convexHullCircumference`
for finite subsets $W \subset \mathbb{C}$, forming the geometric foundation for Steinmetz's value
distribution theory of complex exponential polynomials:

- **Planar exponential support function**: `Complex.expSupportFun W θ`, defined as
  $\max_{w \in W} \mathrm{re}(\overline{w}\,e^{i\theta})$ for nonempty $W$ and $0$ for
  $W = \emptyset$, with continuity, $2\pi$-periodicity, union/singleton/zero-insertion formulas,
  convex-hull monotonicity, and conjugation-reflection identities (`Complex.expSupportFun_neg_eq`).
- **Convex-body bridge and Hahn--Banach separation**: `Complex.finsetConvexHullBody W hW`
  identifies $\mathrm{co}(W) \subset \mathbb{C}$ with a compact convex body in
  `EuclideanSpace ℝ (Fin 2)` via `Complex.orthonormalBasisOneI.repr`, recovering
  `Complex.expSupportFun` as its `ConvexBody.innerSupportFun` along `ConvexBody.planarUnitVec`
  and characterizing membership in $\mathrm{co}(W)$ via support-function inequalities
  (`Complex.mem_convexHull_iff_forall_le_expSupportFun`).
- **Convex-hull circumference**: `Complex.convexHullCircumference W`, equal to $2\pi$ times the
  mean radius of `Complex.finsetConvexHullBody W hW`, satisfying nonnegativity, exact
  characterization of vanishing (`|W| ≤ 1`), exact segment perimeter `2 * ‖a - b‖`, monotonicity,
  strict gap outside $\mathrm{co}(W)$, and the union-hull equality criterion
  `Complex.convexHullCircumference_union_eq_iff`.
- **q-fold periodic integration**: `Complex.intervalIntegral_comp_nat_mul_periodic`,
  `Complex.intervalIntegral_comp_neg_periodic`, `Complex.intervalIntegral_expSupportFun_mul`, and
  `Complex.intervalIntegral_expSupportFun_neg_mul`.

## Main declarations

- `Complex.expSupportFun`, `Complex.expSupportFun_def`, `Complex.expSupportFun_of_nonempty`,
  `Complex.expSupportFun_empty`, `Complex.expSupportFun_singleton`,
  `Complex.re_star_mul_cexp_le_expSupportFun`,
  `Complex.re_star_mul_cexp_le_expSupportFun_of_mem_convexHull`,
  `Complex.expSupportFun_le_iff`, `Complex.exists_mem_expSupportFun_eq`,
  `Complex.continuous_expSupportFun`, `Complex.expSupportFun_periodic`,
  `Complex.expSupportFun_union`, `Complex.expSupportFun_insert_zero`,
  `Complex.expSupportFun_mono_of_subset_convexHull`, `Complex.expSupportFun_mono`,
  `Complex.re_star_mul_cexp_eq_re_mul_cexp_neg`, `Complex.re_mul_cexp_eq_re_star_mul_cexp_neg`,
  `Complex.expSupportFun_neg_eq`, `Complex.expSupportFun_image_star_of_nonempty`
- `Complex.finsetConvexHullBody`, `Complex.finsetConvexHullBody_def`,
  `Complex.coe_finsetConvexHullBody`, `Complex.mem_finsetConvexHullBody`,
  `Complex.coe_finsetConvexHullBody_eq_image`,
  `Complex.innerSupportFun_finsetConvexHullBody_planarUnitVec`,
  `Complex.mem_convexHull_iff_forall_le_expSupportFun`
- `Complex.convexHullCircumference`, `Complex.convexHullCircumference_def`,
  `Complex.convexHullCircumference_of_nonempty`, `Complex.convexHullCircumference_empty`,
  `Complex.convexHullCircumference_singleton`, `Complex.convexHullCircumference_nonneg`,
  `Complex.convexHullCircumference_pair`,
  `Complex.convexHullCircumference_mono_of_subset_convexHull`,
  `Complex.convexHullCircumference_mono`, `Complex.convexHullCircumference_eq_zero_iff`,
  `Complex.convexHullCircumference_pos_iff`, `Complex.convexHullCircumference_pos_iff_exists_ne`,
  `Complex.convexHullCircumference_insert_zero_pos`,
  `Complex.convexHullCircumference_eq_two_pi_mul_meanRadius`,
  `Complex.convexHullCircumference_lt_of_notMem_convexHull`,
  `Complex.convexHullCircumference_union_eq_iff`, `Complex.convexHullCircumference_insert_eq_iff`,
  `Complex.convexHullCircumference_image_star`
- `Complex.intervalIntegral_comp_nat_mul_periodic`,
  `Complex.intervalIntegral_comp_neg_periodic`, `Complex.intervalIntegral_expSupportFun_mul`,
  `Complex.intervalIntegral_expSupportFun_neg_mul`
- `Complex.convexHullCircumference_unitSquare`,
  `Complex.convexHullCircumference_unitTriangle_insert_quarter`,
  `Complex.convexHullCircumference_unitTriangle_lt_insert_one_add_I`

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Complex

/-! ### Private analytic and Euclidean-identification helpers -/

private lemma re_star_mul_cexp_eq (w : ℂ) (θ : ℝ) :
    (star w * Complex.exp (θ * Complex.I)).re = w.re * Real.cos θ + w.im * Real.sin θ := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private lemma intervalIntegral_re_star_mul_cexp (w : ℂ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (star w * Complex.exp (θ * Complex.I)).re = 0 := by
  simp_rw [re_star_mul_cexp_eq]
  rw [intervalIntegral.integral_add (f := fun θ : ℝ ↦ w.re * Real.cos θ)
      (g := fun θ : ℝ ↦ w.im * Real.sin θ)
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul w.re Real.cos,
    intervalIntegral.integral_const_mul w.im Real.sin,
    integral_cos, integral_sin]
  simp

private lemma inner_orthonormalBasisOneI_repr_planarUnitVec (w : ℂ) (θ : ℝ) :
    inner ℝ (Complex.orthonormalBasisOneI.repr w) (ConvexBody.planarUnitVec θ) =
      (star w * Complex.exp (θ * Complex.I)).re := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Complex.orthonormalBasisOneI_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
    re_star_mul_cexp_eq]
  ring

private lemma exists_planarUnitVec_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) : ∃ θ : ℝ, ConvexBody.planarUnitVec θ = v := by
  have hv_norm : ‖Complex.orthonormalBasisOneI.repr.symm v‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hv]
  let zc : Circle :=
    ⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  have hzc : Complex.exp (((zc : ℂ).arg : ℝ) * Complex.I) =
      Complex.orthonormalBasisOneI.repr.symm v :=
    congrArg Subtype.val (Circle.exp_arg zc)
  refine ⟨(zc : ℂ).arg, ?_⟩
  have hrepr : Complex.orthonormalBasisOneI.repr (Complex.exp (((zc : ℂ).arg : ℝ) * Complex.I)) =
      v := by
    rw [hzc, LinearIsometryEquiv.apply_symm_apply]
  rw [← hrepr]
  ext i
  fin_cases i
  · simp [ConvexBody.planarUnitVec_zero_coord, Complex.exp_ofReal_mul_I_re]
  · simp [ConvexBody.planarUnitVec_one_coord, Complex.exp_ofReal_mul_I_im]

private lemma intervalIntegral_max_cos_sub_zero (φ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, max (Real.cos (θ - φ₀)) 0 = 2 := by
  let g : ℝ → ℝ := fun θ ↦ max (Real.cos θ) 0
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, Real.cos_add_two_pi]
  have hg_cont : Continuous g := Real.continuous_cos.max continuous_const
  rw [show (fun θ : ℝ ↦ max (Real.cos (θ - φ₀)) 0) = fun θ ↦ g (θ - φ₀) from rfl,
    intervalIntegral.integral_comp_sub_right g φ₀,
    show (2 * Real.pi - φ₀ : ℝ) = (0 - φ₀) + 2 * Real.pi by ring]
  have hper : ∫ θ in (0 - φ₀)..((0 - φ₀) + 2 * Real.pi), g θ =
      ∫ θ in (-Real.pi)..Real.pi, g θ := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring]
      using hg_per.intervalIntegral_add_eq (0 - φ₀) (-Real.pi)
  rw [hper]
  have h1 : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ = 0 := by
    have hcongr : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ =
        ∫ _ in (-Real.pi)..(-(Real.pi / 2)), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos : Real.cos θ ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2])
          (by linarith [hθ.1, Real.pi_pos])
      exact max_eq_right hcos
    rw [hcongr, intervalIntegral.integral_zero]
  have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ = 2 := by
    have hcongr : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact max_eq_left (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hθ.1 hθ.2)
    rw [hcongr, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ θ in (Real.pi / 2)..Real.pi, g θ = 0 := by
    have hcongr : ∫ θ in (Real.pi / 2)..Real.pi, g θ =
        ∫ _ in (Real.pi / 2)..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
      exact max_eq_right hcos
    rw [hcongr, intervalIntegral.integral_zero]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-(Real.pi / 2)))
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(Real.pi / 2)) Real.pi)
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(Real.pi / 2)) (Real.pi / 2))
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
  linarith

/-! ### 1. Planar exponential support function -/

/-- The planar support function of a finite subset $W \subset \mathbb{C}$ at angle
$\theta \in \mathbb{R}$, given by $\max_{w \in W} \mathrm{re}(\overline{w}\,e^{i\theta})$ when
$W$ is nonempty and $0$ when $W = \emptyset$. -/
noncomputable def expSupportFun (W : Finset ℂ) (θ : ℝ) : ℝ :=
  if hW : W.Nonempty then W.sup' hW fun w ↦ (star w * Complex.exp (θ * Complex.I)).re else 0

/-- Definitional unfolding of `Complex.expSupportFun`. -/
theorem expSupportFun_def (W : Finset ℂ) (θ : ℝ) :
    expSupportFun W θ =
      if hW : W.Nonempty then W.sup' hW fun w ↦ (star w * Complex.exp (θ * Complex.I)).re
      else 0 := (rfl)

/-- On a nonempty finite set $W \subset \mathbb{C}$, `Complex.expSupportFun` reduces to the finite
supremum over $W$. -/
theorem expSupportFun_of_nonempty {W : Finset ℂ} (hW : W.Nonempty) (θ : ℝ) :
    expSupportFun W θ = W.sup' hW fun w ↦ (star w * Complex.exp (θ * Complex.I)).re :=
  dite_eq_left hW

/-- The planar exponential support function of the empty set is identically `0`. -/
@[simp, grind =]
theorem expSupportFun_empty (θ : ℝ) : expSupportFun ∅ θ = 0 :=
  dite_eq_right Finset.not_nonempty_empty

/-- Evaluation of `Complex.expSupportFun` on a singleton `{w}`. -/
@[simp, grind =]
theorem expSupportFun_singleton (w : ℂ) (θ : ℝ) :
    expSupportFun {w} θ = (star w * Complex.exp (θ * Complex.I)).re := by
  rw [expSupportFun_of_nonempty (Finset.singleton_nonempty w), Finset.sup'_singleton]

/-- Every member $w \in W$ satisfies $\mathrm{re}(\overline{w}\,e^{i\theta}) \le h_W(\theta)$. -/
theorem re_star_mul_cexp_le_expSupportFun {W : Finset ℂ} {w : ℂ} (hw : w ∈ W) (θ : ℝ) :
    (star w * Complex.exp (θ * Complex.I)).re ≤ expSupportFun W θ := by
  rw [expSupportFun_of_nonempty ⟨w, hw⟩]
  exact Finset.le_sup' (fun u ↦ (star u * Complex.exp (θ * Complex.I)).re) hw

/-- Every point $w$ in the real convex hull of $W$ satisfies
$\mathrm{re}(\overline{w}\,e^{i\theta}) \le h_W(\theta)$. -/
theorem re_star_mul_cexp_le_expSupportFun_of_mem_convexHull {W : Finset ℂ} {w : ℂ}
    (hw : w ∈ convexHull ℝ (W : Set ℂ)) (θ : ℝ) :
    (star w * Complex.exp (θ * Complex.I)).re ≤ expSupportFun W θ := by
  have hconv : Convex ℝ
      {u : ℂ | (star u * Complex.exp (θ * Complex.I)).re ≤ expSupportFun W θ} := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hu₁ hu₂ ⊢
    have hre : (star (a • u₁ + b • u₂) * Complex.exp (θ * Complex.I)).re =
        a * (star u₁ * Complex.exp (θ * Complex.I)).re +
          b * (star u₂ * Complex.exp (θ * Complex.I)).re := by
      rw [re_star_mul_cexp_eq, re_star_mul_cexp_eq, re_star_mul_cexp_eq,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hre]
    calc a * (star u₁ * Complex.exp (θ * Complex.I)).re +
          b * (star u₂ * Complex.exp (θ * Complex.I)).re
        ≤ a * expSupportFun W θ + b * expSupportFun W θ :=
          add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
      _ = expSupportFun W θ := by linear_combination (expSupportFun W θ) * hab
  exact convexHull_min (fun u hu ↦ re_star_mul_cexp_le_expSupportFun hu θ) hconv hw

/-- For nonempty $W \subset \mathbb{C}$, $h_W(\theta) \le c$ if and only if
$\mathrm{re}(\overline{w}\,e^{i\theta}) \le c$ for all $w \in W$. -/
theorem expSupportFun_le_iff {W : Finset ℂ} (hW : W.Nonempty) {θ c : ℝ} :
    expSupportFun W θ ≤ c ↔ ∀ w ∈ W, (star w * Complex.exp (θ * Complex.I)).re ≤ c := by
  rw [expSupportFun_of_nonempty hW, Finset.sup'_le_iff]

/-- For nonempty $W \subset \mathbb{C}$, the support function $h_W(\theta)$ is attained at some
$w \in W$. -/
theorem exists_mem_expSupportFun_eq {W : Finset ℂ} (hW : W.Nonempty) (θ : ℝ) :
    ∃ w ∈ W, expSupportFun W θ = (star w * Complex.exp (θ * Complex.I)).re := by
  rw [expSupportFun_of_nonempty hW]
  exact Finset.exists_mem_eq_sup' hW fun w ↦ (star w * Complex.exp (θ * Complex.I)).re

/-- The planar support function `Complex.expSupportFun W` is continuous on $\mathbb{R}$. -/
theorem continuous_expSupportFun (W : Finset ℂ) : Continuous (expSupportFun W) := by
  by_cases hW : W.Nonempty
  · have hcont : ∀ {s : Finset ℂ} (hs : s.Nonempty),
        Continuous fun θ : ℝ ↦
          s.sup' hs fun w ↦ (star w * Complex.exp ((θ : ℂ) * Complex.I)).re := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.sup'_singleton]
        fun_prop
      | cons a s has hs ih =>
        simp_rw [Finset.sup'_cons hs]
        exact Continuous.sup (by fun_prop) ih
    rw [show expSupportFun W =
        fun θ : ℝ ↦ W.sup' hW fun w ↦ (star w * Complex.exp ((θ : ℂ) * Complex.I)).re from
      funext fun θ ↦ expSupportFun_of_nonempty hW θ]
    exact hcont hW
  · have heq : expSupportFun W = fun _ ↦ 0 :=
      funext fun θ ↦ dite_eq_right hW
    rw [heq]
    exact continuous_const

/-- The planar support function `Complex.expSupportFun W` is $2\pi$-periodic. -/
theorem expSupportFun_periodic (W : Finset ℂ) :
    Function.Periodic (expSupportFun W) (2 * Real.pi) := by
  intro θ
  have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [expSupportFun_def, hexp]

/-- Support function of a union of two nonempty finite sets:
$h_{W_1 \cup W_2}(\theta) = \max(h_{W_1}(\theta), h_{W_2}(\theta))$. -/
theorem expSupportFun_union {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty) (h₂ : W₂.Nonempty)
    (θ : ℝ) :
    expSupportFun (W₁ ∪ W₂) θ = max (expSupportFun W₁ θ) (expSupportFun W₂ θ) := by
  rw [expSupportFun_of_nonempty (h₁.mono Finset.subset_union_left),
    expSupportFun_of_nonempty h₁, expSupportFun_of_nonempty h₂]
  exact Finset.sup'_union h₁ h₂ _

/-- Adjoining $0$ to a nonempty finite set $W \subset \mathbb{C}$ takes the positive part of its
support function: $h_{\{0\} \cup W}(\theta) = \max(0, h_W(\theta))$. -/
theorem expSupportFun_insert_zero {W : Finset ℂ} (hW : W.Nonempty) (θ : ℝ) :
    expSupportFun (insert 0 W) θ = max 0 (expSupportFun W θ) := by
  rw [← Finset.singleton_union, expSupportFun_union (Finset.singleton_nonempty 0) hW,
    expSupportFun_singleton]
  simp

/-- Monotonicity of `Complex.expSupportFun` under convex-hull inclusion for nonempty $W_1$. -/
theorem expSupportFun_mono_of_subset_convexHull {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty)
    (hsub : convexHull ℝ (W₁ : Set ℂ) ⊆ convexHull ℝ (W₂ : Set ℂ)) (θ : ℝ) :
    expSupportFun W₁ θ ≤ expSupportFun W₂ θ :=
  (expSupportFun_le_iff h₁).mpr fun _ hw ↦
    re_star_mul_cexp_le_expSupportFun_of_mem_convexHull (hsub (subset_convexHull ℝ _ hw)) θ

/-- Monotonicity of `Complex.expSupportFun` under finset inclusion for nonempty $W_1$. -/
theorem expSupportFun_mono {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty) (hsub : W₁ ⊆ W₂) (θ : ℝ) :
    expSupportFun W₁ θ ≤ expSupportFun W₂ θ :=
  expSupportFun_mono_of_subset_convexHull h₁ (convexHull_mono (Finset.coe_subset.mpr hsub)) θ

/-- Conjugation identity:
$\mathrm{re}(\overline{w}\,e^{i\theta}) = \mathrm{re}(w\,e^{-i\theta})$. -/
theorem re_star_mul_cexp_eq_re_mul_cexp_neg (w : ℂ) (θ : ℝ) :
    (star w * Complex.exp (θ * Complex.I)).re = (w * Complex.exp ((-θ : ℝ) * Complex.I)).re := by
  rw [re_star_mul_cexp_eq]
  simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Dual conjugation identity:
$\mathrm{re}(w\,e^{i\theta}) = \mathrm{re}(\overline{w}\,e^{-i\theta})$. -/
theorem re_mul_cexp_eq_re_star_mul_cexp_neg (w : ℂ) (θ : ℝ) :
    (w * Complex.exp (θ * Complex.I)).re = (star w * Complex.exp ((-θ : ℝ) * Complex.I)).re := by
  simpa only [star_star] using re_star_mul_cexp_eq_re_mul_cexp_neg (star w) θ

/-- Angle negation corresponds to complex conjugation of the frequency set:
$h_W(-\theta) = h_{\overline{W}}(\theta)$. -/
theorem expSupportFun_neg_eq (W : Finset ℂ) (θ : ℝ) :
    expSupportFun W (-θ) = expSupportFun (W.image star) θ := by
  by_cases hW : W.Nonempty
  · rw [expSupportFun_of_nonempty hW, expSupportFun_of_nonempty (hW.image star), Finset.sup'_image]
    refine Finset.sup'_congr hW rfl fun w _ ↦ ?_
    simp only [Function.comp_apply, star_star]
    simpa only [neg_neg] using re_star_mul_cexp_eq_re_mul_cexp_neg w (-θ)
  · have hW' : ¬ (W.image star).Nonempty := fun ⟨u, hu⟩ ↦ by
      rcases Finset.mem_image.mp hu with ⟨w, hw, _⟩
      exact hW ⟨w, hw⟩
    rw [expSupportFun_def, dite_eq_right hW, expSupportFun_def, dite_eq_right hW']

/-- On a nonempty finite set $W \subset \mathbb{C}$, $h_{\overline{W}}(\theta) =
\max_{w \in W} \mathrm{re}(w\,e^{i\theta})$. -/
theorem expSupportFun_image_star_of_nonempty {W : Finset ℂ} (hW : W.Nonempty) (θ : ℝ) :
    expSupportFun (W.image star) θ =
      W.sup' hW fun w ↦ (w * Complex.exp (θ * Complex.I)).re := by
  rw [expSupportFun_of_nonempty (hW.image star), Finset.sup'_image]
  refine Finset.sup'_congr hW rfl fun w _ ↦ ?_
  simp only [Function.comp_apply, star_star]

/-! ### 2. Convex-body bridge in `EuclideanSpace ℝ (Fin 2)` -/

/-- The compact convex hull of a nonempty finite subset $W \subset \mathbb{C}$, transported to
`EuclideanSpace ℝ (Fin 2)` via `Complex.orthonormalBasisOneI.repr` and bundled as a
`ConvexBody`. -/
noncomputable def finsetConvexHullBody (W : Finset ℂ) (hW : W.Nonempty) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ (Complex.orthonormalBasisOneI.repr '' (W : Set ℂ))
  convex' := convex_convexHull ℝ _
  isCompact' := ((W.finite_toSet).image _).isCompact_convexHull ℝ
  nonempty' := (hW.to_set.image _).convexHull

/-- Definitional unfolding of `Complex.finsetConvexHullBody`. -/
theorem finsetConvexHullBody_def (W : Finset ℂ) (hW : W.Nonempty) :
    finsetConvexHullBody W hW =
      ⟨convexHull ℝ (Complex.orthonormalBasisOneI.repr '' (W : Set ℂ)),
        convex_convexHull ℝ _, ((W.finite_toSet).image _).isCompact_convexHull ℝ,
        (hW.to_set.image _).convexHull⟩ := (rfl)

/-- Underlying carrier set of `Complex.finsetConvexHullBody`. -/
@[simp, grind =]
theorem coe_finsetConvexHullBody (W : Finset ℂ) (hW : W.Nonempty) :
    (finsetConvexHullBody W hW : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (Complex.orthonormalBasisOneI.repr '' (W : Set ℂ)) := (rfl)

/-- Membership criterion for `Complex.finsetConvexHullBody`. -/
@[simp, grind =]
theorem mem_finsetConvexHullBody {W : Finset ℂ} {hW : W.Nonempty}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ finsetConvexHullBody W hW ↔
      x ∈ convexHull ℝ (Complex.orthonormalBasisOneI.repr '' (W : Set ℂ)) := Iff.rfl

/-- The carrier of `Complex.finsetConvexHullBody W hW` is the image of `convexHull ℝ (W : Set ℂ)`
under `Complex.orthonormalBasisOneI.repr`. -/
theorem coe_finsetConvexHullBody_eq_image (W : Finset ℂ) (hW : W.Nonempty) :
    (finsetConvexHullBody W hW : Set (EuclideanSpace ℝ (Fin 2))) =
      Complex.orthonormalBasisOneI.repr '' convexHull ℝ (W : Set ℂ) := by
  rw [coe_finsetConvexHullBody]
  exact (Complex.orthonormalBasisOneI.repr.toLinearMap.image_convexHull (W : Set ℂ)).symm

/-- Evaluating the `ConvexBody.innerSupportFun` of `Complex.finsetConvexHullBody W hW` at the
planar unit vector `ConvexBody.planarUnitVec θ` recovers `Complex.expSupportFun W θ`. -/
theorem innerSupportFun_finsetConvexHullBody_planarUnitVec (W : Finset ℂ) (hW : W.Nonempty)
    (θ : ℝ) :
    (finsetConvexHullBody W hW).innerSupportFun (ConvexBody.planarUnitVec θ) =
      expSupportFun W θ := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx
    have hconv : Convex ℝ
        {y : EuclideanSpace ℝ (Fin 2) |
          inner ℝ y (ConvexBody.planarUnitVec θ) ≤ expSupportFun W θ} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [mem_ofPred_eq] at hy₁ hy₂ ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * inner ℝ y₁ (ConvexBody.planarUnitVec θ) +
            b * inner ℝ y₂ (ConvexBody.planarUnitVec θ)
          ≤ a * expSupportFun W θ + b * expSupportFun W θ :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
        _ = expSupportFun W θ := by linear_combination (expSupportFun W θ) * hab
    refine convexHull_min ?_ hconv (mem_finsetConvexHullBody.mp hx)
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, inner_orthonormalBasisOneI_repr_planarUnitVec]
    exact re_star_mul_cexp_le_expSupportFun hw θ
  · rw [expSupportFun_le_iff hW]
    intro w hw
    rw [← inner_orthonormalBasisOneI_repr_planarUnitVec w θ]
    exact (finsetConvexHullBody W hW).inner_le_innerSupportFun (ConvexBody.planarUnitVec θ)
      (mem_finsetConvexHullBody.mpr (subset_convexHull ℝ _ ⟨w, hw, rfl⟩))

/-- A point $w \in \mathbb{C}$ lies in the real convex hull of a nonempty finite set
$W \subset \mathbb{C}$ if and only if $\mathrm{re}(\overline{w}\,e^{i\theta}) \le h_W(\theta)$
for every angle $\theta \in \mathbb{R}$. -/
theorem mem_convexHull_iff_forall_le_expSupportFun {W : Finset ℂ} (hW : W.Nonempty) {w : ℂ} :
    w ∈ convexHull ℝ (W : Set ℂ) ↔
      ∀ θ : ℝ, (star w * Complex.exp (θ * Complex.I)).re ≤ expSupportFun W θ := by
  refine ⟨fun hw θ ↦ re_star_mul_cexp_le_expSupportFun_of_mem_convexHull hw θ, fun hle ↦ ?_⟩
  by_contra hnot
  let K := finsetConvexHullBody W hW
  let x₀ : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr w
  have hx₀not : x₀ ∉ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_finsetConvexHullBody_eq_image]
    rintro ⟨u, hu, hu_eq⟩
    exact hnot (Complex.orthonormalBasisOneI.repr.injective hu_eq ▸ hu)
  obtain ⟨f, u, hfu_K, hfu_x₀⟩ :=
    geometric_hahn_banach_closed_point K.convex K.isClosed hx₀not
  let y : EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hy_eq : ∀ x : EuclideanSpace ℝ (Fin 2), f x = inner ℝ x y := fun x ↦ by
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y = f :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply f
    calc f x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y) x := by rw [hdual]
      _ = inner ℝ y x := InnerProductSpace.toDual_apply_apply
      _ = inner ℝ x y := real_inner_comm _ _
  have hy_ne : y ≠ 0 := by
    intro hy0
    obtain ⟨a₀, ha₀⟩ := K.nonempty
    have hlt := (hfu_K a₀ ha₀).trans hfu_x₀
    simp [hy_eq, hy0] at hlt
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let v : EuclideanSpace ℝ (Fin 2) := ‖y‖⁻¹ • y
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  obtain ⟨θ₀, hθ₀⟩ := exists_planarUnitVec_of_norm_eq_one hv_norm
  have hw_lt : expSupportFun W θ₀ < (star w * Complex.exp (θ₀ * Complex.I)).re := by
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := exists_mem_expSupportFun_eq hW θ₀
    have hw₁_mem : Complex.orthonormalBasisOneI.repr w₁ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      mem_finsetConvexHullBody.mpr (subset_convexHull ℝ _ ⟨w₁, hw₁, rfl⟩)
    have h1 : (star w₁ * Complex.exp (θ₀ * Complex.I)).re =
        ‖y‖⁻¹ * f (Complex.orthonormalBasisOneI.repr w₁) := by
      rw [← inner_orthonormalBasisOneI_repr_planarUnitVec, hθ₀, hy_eq, real_inner_smul_right]
    have h2 : (star w * Complex.exp (θ₀ * Complex.I)).re = ‖y‖⁻¹ * f x₀ := by
      rw [← inner_orthonormalBasisOneI_repr_planarUnitVec, hθ₀, hy_eq, real_inner_smul_right]
    rw [hw₁_eq, h1, h2]
    exact mul_lt_mul_of_pos_left ((hfu_K _ hw₁_mem).trans hfu_x₀) (inv_pos.mpr hy_pos)
  exact hw_lt.not_ge (hle θ₀)

/-! ### 3. Convex-hull circumference and mean-radius bridge -/

/-- The convex-hull circumference $C(\mathrm{co}(W))$ of a finite set $W \subset \mathbb{C}$,
defined as $\int_0^{2\pi} h_W(\theta)\,d\theta$ when $W$ is nonempty and $0$ when $W = \emptyset$.
For two distinct points $\{a, b\}$, this equals $2 |a - b|$ (perimeter of the segment counted
twice), matching $2\pi$ times the planar mean radius. -/
noncomputable def convexHullCircumference (W : Finset ℂ) : ℝ :=
  if W.Nonempty then ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W θ else 0

/-- Definitional unfolding of `Complex.convexHullCircumference`. -/
theorem convexHullCircumference_def (W : Finset ℂ) :
    convexHullCircumference W =
      if W.Nonempty then ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W θ else 0 := (rfl)

/-- For nonempty $W \subset \mathbb{C}$, `Complex.convexHullCircumference W` equals the interval
integral of `Complex.expSupportFun W` over `[0, 2 * π]`. -/
theorem convexHullCircumference_of_nonempty {W : Finset ℂ} (hW : W.Nonempty) :
    convexHullCircumference W = ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W θ :=
  ite_eq_left hW

/-- The convex-hull circumference of the empty set is `0`. -/
@[simp, grind =]
theorem convexHullCircumference_empty : convexHullCircumference ∅ = 0 :=
  ite_eq_right Finset.not_nonempty_empty

/-- The convex-hull circumference of a singleton `{w}` is `0`. -/
@[simp, grind =]
theorem convexHullCircumference_singleton (w : ℂ) : convexHullCircumference {w} = 0 := by
  rw [convexHullCircumference_of_nonempty (Finset.singleton_nonempty w)]
  simp_rw [expSupportFun_singleton]
  exact intervalIntegral_re_star_mul_cexp w

/-- The convex-hull circumference of any finite set $W \subset \mathbb{C}$ is nonnegative. -/
theorem convexHullCircumference_nonneg (W : Finset ℂ) : 0 ≤ convexHullCircumference W := by
  by_cases hW : W.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hW
    rw [convexHullCircumference_of_nonempty ⟨w₀, hw₀⟩]
    have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W θ =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (expSupportFun W θ - (star w₀ * Complex.exp (θ * Complex.I)).re) := by
      rw [intervalIntegral.integral_sub
        ((continuous_expSupportFun W).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          (star w₀ * Complex.exp (θ * Complex.I)).re).intervalIntegrable _ _),
        intervalIntegral_re_star_mul_cexp w₀, sub_zero]
    rw [hshift]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      sub_nonneg.mpr (re_star_mul_cexp_le_expSupportFun hw₀ θ)
  · rw [convexHullCircumference_def, ite_eq_right hW]

/-- Exact segment circumference formula: for any $a, b \in \mathbb{C}$,
$C(\mathrm{co}(\{a, b\})) = 2 \|a - b\|$. -/
theorem convexHullCircumference_pair (a b : ℂ) :
    convexHullCircumference ({a, b} : Finset ℂ) = 2 * ‖a - b‖ := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hne : ({a, b} : Finset ℂ).Nonempty := ⟨a, Finset.mem_insert_self a {b}⟩
    rw [convexHullCircumference_of_nonempty hne]
    have hsub : ∀ θ : ℝ,
        expSupportFun ({a, b} : Finset ℂ) θ - (star b * Complex.exp (θ * Complex.I)).re =
          max ((star (a - b) * Complex.exp (θ * Complex.I)).re) 0 := fun θ ↦ by
      rw [expSupportFun_of_nonempty hne, Finset.sup'_insert (Finset.singleton_nonempty b),
        Finset.sup'_singleton]
      change max (star a * Complex.exp (θ * Complex.I)).re
          (star b * Complex.exp (θ * Complex.I)).re -
          (star b * Complex.exp (θ * Complex.I)).re =
        max ((star (a - b) * Complex.exp (θ * Complex.I)).re) 0
      rw [← max_sub_sub_right, sub_self,
        show (star a * Complex.exp (θ * Complex.I)).re -
            (star b * Complex.exp (θ * Complex.I)).re =
          (star (a - b) * Complex.exp (θ * Complex.I)).re by
          simp only [star_sub, sub_mul, Complex.sub_re]]
    have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun ({a, b} : Finset ℂ) θ =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          max ((star (a - b) * Complex.exp (θ * Complex.I)).re) 0 := by
      have hint1 : IntervalIntegrable (expSupportFun ({a, b} : Finset ℂ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_expSupportFun _).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun θ : ℝ ↦ (star b * Complex.exp (θ * Complex.I)).re)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          (star b * Complex.exp (θ * Complex.I)).re).intervalIntegrable _ _
      simp_rw [← hsub]
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral_re_star_mul_cexp b, sub_zero]
    rw [hshift]
    let φ₀ : ℝ := (a - b).arg
    have hd_polar : a - b = (‖a - b‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (a - b)).symm
    have hcos_eq : ∀ θ : ℝ,
        (star (a - b) * Complex.exp (θ * Complex.I)).re = ‖a - b‖ * Real.cos (θ - φ₀) :=
      fun θ ↦ by
        have hstar : star (a - b) = (‖a - b‖ : ℂ) * Complex.exp ((-φ₀ : ℝ) * Complex.I) := by
          calc star (a - b) = conj ((‖a - b‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I)) := by
                rw [← hd_polar, Complex.star_def]
            _ = (‖a - b‖ : ℂ) * Complex.exp ((-(φ₀ : ℂ)) * Complex.I) := by
                rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
                simp
            _ = (‖a - b‖ : ℂ) * Complex.exp ((-φ₀ : ℝ) * Complex.I) := by simp
        have hmul : star (a - b) * Complex.exp (θ * Complex.I) =
            (‖a - b‖ : ℂ) * Complex.exp (((θ - φ₀ : ℝ) : ℂ) * Complex.I) := by
          rw [hstar, mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        ring
    have hmax_eq : ∀ θ : ℝ,
        max ((star (a - b) * Complex.exp (θ * Complex.I)).re) 0 =
          ‖a - b‖ * max (Real.cos (θ - φ₀)) 0 := fun θ ↦ by
      rw [hcos_eq, ← mul_zero ‖a - b‖, ← mul_max_of_nonneg _ _ (norm_nonneg (a - b)), mul_zero]
    simp_rw [hmax_eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_max_cos_sub_zero φ₀]
    ring

/-- Monotonicity of convex-hull circumference under convex-hull inclusion for nonempty $W_1$. -/
theorem convexHullCircumference_mono_of_subset_convexHull {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty)
    (hsub : convexHull ℝ (W₁ : Set ℂ) ⊆ convexHull ℝ (W₂ : Set ℂ)) :
    convexHullCircumference W₁ ≤ convexHullCircumference W₂ := by
  have h₂ : W₂.Nonempty := by
    obtain ⟨w, hw⟩ := h₁
    have hmem : w ∈ convexHull ℝ (W₂ : Set ℂ) := hsub (subset_convexHull ℝ _ hw)
    by_contra h2e
    rw [Finset.not_nonempty_iff_eq_empty.mp h2e, Finset.coe_empty, convexHull_empty] at hmem
    exact hmem
  rw [convexHullCircumference_of_nonempty h₁, convexHullCircumference_of_nonempty h₂]
  exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((continuous_expSupportFun W₁).intervalIntegrable _ _)
    ((continuous_expSupportFun W₂).intervalIntegrable _ _)
    fun θ _ ↦ expSupportFun_mono_of_subset_convexHull h₁ hsub θ

/-- Monotonicity of convex-hull circumference under finset inclusion for nonempty $W_1$. -/
theorem convexHullCircumference_mono {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty) (hsub : W₁ ⊆ W₂) :
    convexHullCircumference W₁ ≤ convexHullCircumference W₂ :=
  convexHullCircumference_mono_of_subset_convexHull h₁
    (convexHull_mono (Finset.coe_subset.mpr hsub))

/-- Characterization of vanishing circumference: $C(\mathrm{co}(W)) = 0$ if and only if
$|W| \le 1$. -/
theorem convexHullCircumference_eq_zero_iff (W : Finset ℂ) :
    convexHullCircumference W = 0 ↔ W.card ≤ 1 := by
  constructor
  · intro h0
    by_contra hnot
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hnot)
    have hpair_sub : ({a, b} : Finset ℂ) ⊆ W :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    have hle : 2 * ‖a - b‖ ≤ convexHullCircumference W := by
      rw [← convexHullCircumference_pair a b]
      exact convexHullCircumference_mono ⟨a, Finset.mem_insert_self a {b}⟩ hpair_sub
    have hpos : 0 < 2 * ‖a - b‖ := by
      have : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      linarith
    linarith
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, convexHullCircumference_empty]
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc1
      exact convexHullCircumference_singleton w

/-- Positivity characterization: $0 < C(\mathrm{co}(W))$ if and only if $1 < |W|$. -/
theorem convexHullCircumference_pos_iff (W : Finset ℂ) :
    0 < convexHullCircumference W ↔ 1 < W.card := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [convexHullCircumference_nonneg W, true_and, ne_eq,
    convexHullCircumference_eq_zero_iff, not_le]

/-- Equivalent positivity characterization: $0 < C(\mathrm{co}(W))$ if and only if $W$ contains
two distinct complex numbers. -/
theorem convexHullCircumference_pos_iff_exists_ne (W : Finset ℂ) :
    0 < convexHullCircumference W ↔ ∃ a ∈ W, ∃ b ∈ W, a ≠ b := by
  rw [convexHullCircumference_pos_iff, Finset.one_lt_card]

/-- Adjoining $0$ to a finite set containing a nonzero element produces strictly positive
convex-hull circumference. -/
theorem convexHullCircumference_insert_zero_pos {W : Finset ℂ} {w : ℂ} (hw : w ∈ W)
    (hw0 : w ≠ 0) :
    0 < convexHullCircumference (insert 0 W) :=
  (convexHullCircumference_pos_iff_exists_ne _).mpr
    ⟨0, Finset.mem_insert_self 0 W, w, Finset.mem_insert_of_mem hw, hw0.symm⟩

/-- Mean-radius bridge: for every nonempty finite set $W \subset \mathbb{C}$,
$C(\mathrm{co}(W)) = 2\pi\,\bar{r}(\mathrm{finsetConvexHullBody}\ W\ hW)$. -/
theorem convexHullCircumference_eq_two_pi_mul_meanRadius (W : Finset ℂ) (hW : W.Nonempty) :
    convexHullCircumference W = 2 * Real.pi * (finsetConvexHullBody W hW).meanRadius := by
  have hpi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let K := finsetConvexHullBody W hW
  have hmean : K.meanRadius =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W θ := by
    rw [K.meanRadius_def, ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]
    rw [MeasureTheory.integral_map
      TauCeti.circleSphereHomeomorph.measurable.aemeasurable
      K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable]
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
    congr 1
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
    simp only [zero_add]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hvec : (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) = ConvexBody.planarUnitVec θ := by
      rw [TauCeti.circleSphereHomeomorph_coe]
      ext i
      fin_cases i
      · simp [ConvexBody.planarUnitVec_zero_coord]
      · simp [ConvexBody.planarUnitVec_one_coord]
    rw [hvec, innerSupportFun_finsetConvexHullBody_planarUnitVec]
  rw [convexHullCircumference_of_nonempty hW, hmean, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Strict gap outside the convex hull: if $W_1 \neq \emptyset$,
$\mathrm{co}(W_1) \subseteq \mathrm{co}(W_2)$, and some $w_0 \in W_2$ lies outside
$\mathrm{co}(W_1)$, then $C(\mathrm{co}(W_1)) < C(\mathrm{co}(W_2))$. -/
theorem convexHullCircumference_lt_of_notMem_convexHull {W₁ W₂ : Finset ℂ} (h₁ : W₁.Nonempty)
    (hsub : convexHull ℝ (W₁ : Set ℂ) ⊆ convexHull ℝ (W₂ : Set ℂ))
    (hex : ∃ w ∈ W₂, w ∉ convexHull ℝ (W₁ : Set ℂ)) :
    convexHullCircumference W₁ < convexHullCircumference W₂ := by
  obtain ⟨w₀, hw₀, hw₀not⟩ := hex
  have h₂ : W₂.Nonempty := ⟨w₀, hw₀⟩
  have hnot_forall : ¬ ∀ θ : ℝ, (star w₀ * Complex.exp (θ * Complex.I)).re ≤
      expSupportFun W₁ θ :=
    fun h ↦ hw₀not ((mem_convexHull_iff_forall_le_expSupportFun h₁).mpr h)
  push Not at hnot_forall
  obtain ⟨θ₀, hθ₀⟩ := hnot_forall
  have hlt_at : expSupportFun W₁ θ₀ < expSupportFun W₂ θ₀ :=
    hθ₀.trans_le (re_star_mul_cexp_le_expSupportFun hw₀ θ₀)
  rw [convexHullCircumference_of_nonempty h₁, convexHullCircumference_of_nonempty h₂]
  have hshift₁ : ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W₁ θ =
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), expSupportFun W₁ θ := by
    simpa [sub_add_eq_add_sub, add_sub_right_comm, show θ₀ - Real.pi + 2 * Real.pi =
        θ₀ + Real.pi by ring] using
      (expSupportFun_periodic W₁).intervalIntegral_add_eq 0 (θ₀ - Real.pi)
  have hshift₂ : ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W₂ θ =
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), expSupportFun W₂ θ := by
    simpa [show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] using
      (expSupportFun_periodic W₂).intervalIntegral_add_eq 0 (θ₀ - Real.pi)
  rw [hshift₁, hshift₂]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos])
    (continuous_expSupportFun W₁).continuousOn
    (continuous_expSupportFun W₂).continuousOn
    (fun θ _ ↦ expSupportFun_mono_of_subset_convexHull h₁ hsub θ)
    ⟨θ₀, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hlt_at⟩

/-- Union-hull equality criterion: for nonempty $W_1 \subset \mathbb{C}$ and any finite
$W_2 \subset \mathbb{C}$, $C(\mathrm{co}(W_1 \cup W_2)) = C(\mathrm{co}(W_1))$ if and only if
$W_2 \subseteq \mathrm{co}(W_1)$. -/
theorem convexHullCircumference_union_eq_iff {W₁ : Finset ℂ} (h₁ : W₁.Nonempty) (W₂ : Finset ℂ) :
    convexHullCircumference (W₁ ∪ W₂) = convexHullCircumference W₁ ↔
      (W₂ : Set ℂ) ⊆ convexHull ℝ (W₁ : Set ℂ) := by
  constructor
  · intro heq
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨w₀, hw₀W₂, hw₀not⟩ := hnot
    have hsub : convexHull ℝ (W₁ : Set ℂ) ⊆ convexHull ℝ ((W₁ ∪ W₂ : Finset ℂ) : Set ℂ) :=
      convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hlt := convexHullCircumference_lt_of_notMem_convexHull h₁ hsub
      ⟨w₀, Finset.mem_union_right W₁ hw₀W₂, hw₀not⟩
    linarith
  · intro hsub
    have hco_sub : convexHull ℝ ((W₁ ∪ W₂ : Finset ℂ) : Set ℂ) ⊆ convexHull ℝ (W₁ : Set ℂ) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rw [Finset.coe_union]
      exact Set.union_subset (subset_convexHull ℝ _) hsub
    have hco_sup : convexHull ℝ (W₁ : Set ℂ) ⊆ convexHull ℝ ((W₁ ∪ W₂ : Finset ℂ) : Set ℂ) :=
      convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    exact le_antisymm
      (convexHullCircumference_mono_of_subset_convexHull (h₁.mono Finset.subset_union_left) hco_sub)
      (convexHullCircumference_mono_of_subset_convexHull h₁ hco_sup)

/-- Inserting a point $w \in \mathbb{C}$ into a nonempty finite set $W$ leaves the convex-hull
circumference unchanged if and only if $w \in \mathrm{co}(W)$. -/
theorem convexHullCircumference_insert_eq_iff {W : Finset ℂ} (hW : W.Nonempty) (w : ℂ) :
    convexHullCircumference (insert w W) = convexHullCircumference W ↔
      w ∈ convexHull ℝ (W : Set ℂ) := by
  rw [← Finset.singleton_union, Finset.union_comm, convexHullCircumference_union_eq_iff hW]
  simp

/-! ### 4. Periodic q-fold rescaling and negation integrals -/

/-- For every $2\pi$-periodic integrable function $\psi \colon \mathbb{R} \to \mathbb{R}$ and every
positive natural number $q \ge 1$, $\int_0^{2\pi} \psi(q\theta)\,d\theta =
\int_0^{2\pi} \psi(\varphi)\,d\varphi$. -/
theorem intervalIntegral_comp_nat_mul_periodic {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ (2 * Real.pi))
    (hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 (2 * Real.pi))
    {q : ℕ} (hq : 1 ≤ q) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ψ ((q : ℝ) * θ) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ψ φ := by
  have hq_pos : (0 : ℝ) < q := by positivity
  rw [intervalIntegral.integral_comp_mul_left ψ hq_pos.ne', mul_zero,
    show (q : ℝ) * (2 * Real.pi) = 0 + (q : ℤ) • (2 * Real.pi) by simp]
  rw [hψ_per.intervalIntegral_add_zsmul_eq (q : ℤ) 0
    (hψ_per.intervalIntegrable₀ Real.two_pi_pos.ne' hψ_int)]
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
  exact inv_mul_cancel_left₀ hq_pos.ne' _

/-- For every $2\pi$-periodic integrable function $\psi \colon \mathbb{R} \to \mathbb{R}$,
$\int_0^{2\pi} \psi(-\theta)\,d\theta = \int_0^{2\pi} \psi(\varphi)\,d\varphi$. -/
theorem intervalIntegral_comp_neg_periodic {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ψ (-θ) = ∫ φ in (0 : ℝ)..2 * Real.pi, ψ φ := by
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  simpa only [neg_add_cancel, zero_add] using
    hψ_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0

/-- Complex conjugation preserves convex-hull circumference:
$C(\mathrm{co}(\overline{W})) = C(\mathrm{co}(W))$. -/
theorem convexHullCircumference_image_star (W : Finset ℂ) :
    convexHullCircumference (W.image star) = convexHullCircumference W := by
  by_cases hW : W.Nonempty
  · rw [convexHullCircumference_of_nonempty (hW.image star), convexHullCircumference_of_nonempty hW]
    have hfun : (fun θ : ℝ ↦ expSupportFun (W.image star) θ) =
        fun θ : ℝ ↦ expSupportFun W (-θ) :=
      funext fun θ ↦ (expSupportFun_neg_eq W θ).symm
    rw [hfun]
    exact intervalIntegral_comp_neg_periodic (expSupportFun_periodic W)
  · have hW' : ¬ (W.image star).Nonempty := fun ⟨u, hu⟩ ↦ by
      rcases Finset.mem_image.mp hu with ⟨w, hw, _⟩
      exact hW ⟨w, hw⟩
    rw [convexHullCircumference_def, ite_eq_right hW',
      convexHullCircumference_def, ite_eq_right hW]

/-- Scaling by $q \ge 1$ preserves the circle integral of `Complex.expSupportFun W`:
$\int_0^{2\pi} h_W(q\theta)\,d\theta = C(\mathrm{co}(W))$. -/
theorem intervalIntegral_expSupportFun_mul (W : Finset ℂ) {q : ℕ} (hq : 1 ≤ q) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W ((q : ℝ) * θ) =
      convexHullCircumference W := by
  by_cases hW : W.Nonempty
  · rw [convexHullCircumference_of_nonempty hW]
    exact intervalIntegral_comp_nat_mul_periodic (expSupportFun_periodic W)
      ((continuous_expSupportFun W).intervalIntegrable _ _) hq
  · have hzero : ∀ θ : ℝ, expSupportFun W θ = 0 :=
      fun θ ↦ dite_eq_right hW
    simp [hzero, convexHullCircumference_def, hW]

/-- Signed scaling by $-q$ ($q \ge 1$) preserves the circle integral of `Complex.expSupportFun W`:
$\int_0^{2\pi} h_W(-q\theta)\,d\theta = C(\mathrm{co}(W))$. -/
theorem intervalIntegral_expSupportFun_neg_mul (W : Finset ℂ) {q : ℕ} (hq : 1 ≤ q) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, expSupportFun W (-(q : ℝ) * θ) =
      convexHullCircumference W := by
  have heq : (fun θ : ℝ ↦ expSupportFun W (-(q : ℝ) * θ)) =
      fun θ : ℝ ↦ expSupportFun (W.image star) ((q : ℝ) * θ) :=
    funext fun θ ↦ by
      rw [neg_mul]
      exact expSupportFun_neg_eq W ((q : ℝ) * θ)
  rw [heq, intervalIntegral_expSupportFun_mul (W.image star) hq,
    convexHullCircumference_image_star]

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive non-degenerate 2D witness: the unit square $\{0, 1, 1 + i, i\}$ has convex-hull
circumference $4$. -/
theorem convexHullCircumference_unitSquare :
    convexHullCircumference ({0, 1, 1 + Complex.I, Complex.I} : Finset ℂ) = 4 := by
  have hne : ({0, 1, 1 + Complex.I, Complex.I} : Finset ℂ).Nonempty := ⟨0, by simp⟩
  rw [convexHullCircumference_of_nonempty hne]
  have hfun : ∀ θ : ℝ,
      expSupportFun ({0, 1, 1 + Complex.I, Complex.I} : Finset ℂ) θ =
        max (Real.cos θ) 0 + max (Real.sin θ) 0 := fun θ ↦ by
    have h0 : (star (0 : ℂ) * Complex.exp (θ * Complex.I)).re = 0 := by simp
    have h1 : (star (1 : ℂ) * Complex.exp (θ * Complex.I)).re = Real.cos θ := by
      rw [re_star_mul_cexp_eq]
      simp
    have hI : (star Complex.I * Complex.exp (θ * Complex.I)).re = Real.sin θ := by
      rw [re_star_mul_cexp_eq]
      simp
    have h1I : (star (1 + Complex.I) * Complex.exp (θ * Complex.I)).re =
        Real.cos θ + Real.sin θ := by
      rw [re_star_mul_cexp_eq]
      simp
    refine le_antisymm ?_ ?_
    · rw [expSupportFun_le_iff hne]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [h0]; positivity
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [h1]; exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · rw [h1I]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
          · rw [Finset.mem_singleton.mp hw, hI]
            exact le_add_of_nonneg_of_le (le_max_right _ _) (le_max_left _ _)
    · rcases le_total 0 (Real.cos θ) with hc | hc <;>
        rcases le_total 0 (Real.sin θ) with hs | hs
      · rw [max_eq_left hc, max_eq_left hs, ← h1I]
        exact re_star_mul_cexp_le_expSupportFun (by simp) θ
      · rw [max_eq_left hc, max_eq_right hs, add_zero, ← h1]
        exact re_star_mul_cexp_le_expSupportFun (by simp) θ
      · rw [max_eq_right hc, max_eq_left hs, zero_add, ← hI]
        exact re_star_mul_cexp_le_expSupportFun (by simp) θ
      · rw [max_eq_right hc, max_eq_right hs, add_zero, ← h0]
        exact re_star_mul_cexp_le_expSupportFun (by simp) θ
  simp_rw [hfun]
  have hc_int : IntervalIntegrable (fun θ : ℝ ↦ max (Real.cos θ) 0)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.max continuous_const).intervalIntegrable _ _
  have hs_int : IntervalIntegrable (fun θ : ℝ ↦ max (Real.sin θ) 0)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.max continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc_int hs_int]
  have hcos_val : ∫ θ in (0 : ℝ)..2 * Real.pi, max (Real.cos θ) 0 = 2 := by
    simpa using intervalIntegral_max_cos_sub_zero 0
  have hsin_val : ∫ θ in (0 : ℝ)..2 * Real.pi, max (Real.sin θ) 0 = 2 := by
    have hcos_shift : ∀ θ : ℝ, Real.sin θ = Real.cos (θ - Real.pi / 2) := fun θ ↦ by
      rw [Real.cos_sub_pi_div_two]
    simp_rw [hcos_shift]
    exact intervalIntegral_max_cos_sub_zero (Real.pi / 2)
  rw [hcos_val, hsin_val]
  norm_num

/-- Sharpness equality witness: adjoining the interior point $\frac{1}{4} + \frac{1}{4} i$ to the
unit triangle $\{0, 1, i\}$ leaves the convex-hull circumference unchanged. -/
theorem convexHullCircumference_unitTriangle_insert_quarter :
    convexHullCircumference
        (insert ((1 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.I) {0, 1, Complex.I}) =
      convexHullCircumference ({0, 1, Complex.I} : Finset ℂ) := by
  have hne : ({0, 1, Complex.I} : Finset ℂ).Nonempty := ⟨0, by simp⟩
  rw [convexHullCircumference_insert_eq_iff hne]
  have h0 : (0 : ℂ) ∈ convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have h1 : (1 : ℂ) ∈ convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have hI : Complex.I ∈ convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have hmid₁ : (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I ∈
      convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) :=
    (convex_convexHull ℝ _) h1 hI (by norm_num) (by norm_num) (by norm_num)
  have hmid₂ : (1 / 2 : ℝ) • (0 : ℂ) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I) ∈
      convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) :=
    (convex_convexHull ℝ _) h0 hmid₁ (by norm_num) (by norm_num) (by norm_num)
  convert hmid₂ using 1
  apply Complex.ext <;> simp <;> norm_num

/-- Sharpness strict-gap witness: adjoining $1 + i$ outside $\mathrm{co}(\{0, 1, i\})$ strictly
increases the convex-hull circumference. -/
theorem convexHullCircumference_unitTriangle_lt_insert_one_add_I :
    convexHullCircumference ({0, 1, Complex.I} : Finset ℂ) <
      convexHullCircumference (insert (1 + Complex.I) ({0, 1, Complex.I} : Finset ℂ)) := by
  have hne : ({0, 1, Complex.I} : Finset ℂ).Nonempty := ⟨0, by simp⟩
  refine convexHullCircumference_lt_of_notMem_convexHull hne
    (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
    ⟨1 + Complex.I, Finset.mem_insert_self _ _, fun hmem ↦ ?_⟩
  have hconv : Convex ℝ {z : ℂ | z.re + z.im ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hz₁ hz₂ ⊢
    nlinarith
  have hsub : convexHull ℝ (({0, 1, Complex.I} : Finset ℂ) : Set ℂ) ⊆
      {z : ℂ | z.re + z.im ≤ 1} := by
    refine convexHull_min ?_ hconv
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  have hle := hsub hmem
  simp only [mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.one_im, Complex.I_im, zero_add] at hle
  linarith

end Complex
