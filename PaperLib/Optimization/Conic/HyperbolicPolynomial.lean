/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Hyperbolic Polynomials, Radial Nuij–Renegar Smoothing, and Gårding's Convexity Theorem

Develops the univariate differential smoothing theory and multivariate cone geometry underlying
hyperbolic programming under standard Lean axioms.

## Main declarations

- Rolle inheritance and radial Nuij–Renegar smoothing:
  `Polynomial.splits_derivative_of_splits`, `Polynomial.hasInterlacingRoots_derivative_of_splits`,
  `Polynomial.radialSmooth`, `Polynomial.splits_radialSmooth`,
  `Polynomial.rootMultiplicity_radialSmooth_of_isRoot`,
  `Polynomial.rootMultiplicity_radialSmooth_le_one_of_not_isRoot`,
  `Polynomial.exists_pos_isRoot_radialSmooth`, `Polynomial.not_isRoot_radialSmooth_of_gt_one`.
- Line polynomials, hyperbolicity, and hyperbolicity cones: `MvPolynomial.linePoly`,
  `MvPolynomial.IsHyperbolic`, `MvPolynomial.openHyperbolicityCone`,
  `MvPolynomial.hyperbolicityCone`, `MvPolynomial.mem_openHyperbolicityCone_iff_eval_ne_zero`,
  `MvPolynomial.mem_hyperbolicityCone_iff_eval_ne_zero`.
- Gårding's hyperbolicity and convexity theorems: `MvPolynomial.isOpen_openHyperbolicityCone`,
  `MvPolynomial.isClosed_hyperbolicityCone`,
  `MvPolynomial.openHyperbolicityCone_eq_connectedComponentIn`,
  `MvPolynomial.isHyperbolic_of_mem_openHyperbolicityCone`,
  `MvPolynomial.convex_openHyperbolicityCone`, `MvPolynomial.convex_hyperbolicityCone`.
- Elementary symmetric chain and witnesses: `MvPolynomial.isHyperbolic_esymm`,
  `MvPolynomial.hyperbolicityCone_esymm_subset`, `MvPolynomial.isHyperbolic_X_zero_sq_sub_X_one_sq`,
  `MvPolynomial.not_isHyperbolic_X_zero_sq_add_X_one_sq`,
  `Polynomial.nodup_roots_radialSmooth_X_sub_one_sq`.

## References

- L. Gårding, *An inequality for hyperbolic polynomials*, J. Math. Mech. **8** (1959), 957–965,
  `doi:10.1512/iumj.1959.8.58061`.
- W. Nuij, *A note on hyperbolic polynomials*, Math. Scand. **23** (1968), 69–72,
  `doi:10.7146/math.scand.a-10898`.
- J. Renegar, *Hyperbolic programs, and their derivative relaxations*, Found. Comput. Math. **6**
  (2006), no. 1, 59–79, `doi:10.1007/s10208-004-0136-z`.
-/

public section

namespace Polynomial

/-! ### Univariate Rolle inheritance and root interlacing -/

private lemma rootMultiplicity_eq_of_eq_pow_mul {p w : ℝ[X]} {r : ℝ} {m : ℕ}
    (hp : p = (X - C r) ^ m * w) (hw : w.eval r ≠ 0) : rootMultiplicity r p = m := by
  have hp0 : p ≠ 0 :=
    hp ▸ mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero r)) fun h0 ↦ hw (by simp [h0])
  refine le_antisymm ((rootMultiplicity_le_iff hp0 r m).mpr fun hdvd ↦ hw ?_)
    ((le_rootMultiplicity_iff hp0).mpr ⟨w, hp⟩)
  rw [hp, pow_succ] at hdvd
  exact dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (pow_ne_zero m (X_sub_C_ne_zero r))).mp hdvd)

private lemma aeval_prod_linear_ne_zero (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    aeval z (s.map fun a : ℝ ↦ X - C a).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]; refine mul_ne_zero (fun h0 ↦ ?_) ih
    simp only [map_sub, aeval_X, aeval_C] at h0
    have him := congrArg Complex.im h0; simp at him; linarith

private lemma aeval_derivative_div_prod_linear (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    aeval z (s.map fun a : ℝ ↦ X - C a).prod.derivative /
      aeval z (s.map fun a : ℝ ↦ X - C a).prod = (s.map fun a : ℝ ↦ (z - (a : ℂ))⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    let P := (t.map fun b : ℝ ↦ X - C b).prod; change aeval z P.derivative / aeval z P = _ at ih
    have hza : z - (a : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hPz : aeval z P ≠ 0 := aeval_prod_linear_ne_zero t hz
    rw [Multiset.map_cons, Multiset.prod_cons, show (t.map fun b : ℝ ↦ X - C b).prod = P from rfl,
      derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, map_add,
      map_mul, map_mul, map_sub, aeval_X, aeval_C, Multiset.map_cons, Multiset.sum_cons, ← ih,
      show (algebraMap ℝ ℂ) a = (a : ℂ) from rfl]; field_simp [hza, hPz]

private lemma aeval_derivative_div_of_splits {f : ℝ[X]} (hf0 : f ≠ 0) (hf : f.Splits)
    {z : ℂ} (hz : 0 < z.im) :
    aeval z f.derivative / aeval z f = (f.roots.map fun a : ℝ ↦ (z - (a : ℂ))⁻¹).sum := by
  have hc0 : (f.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)
  conv_lhs => rw [hf.eq_prod_roots, derivative_C_mul]
  rw [map_mul, map_mul, aeval_C, show (algebraMap ℝ ℂ) f.leadingCoeff = ↑f.leadingCoeff from rfl,
    mul_div_mul_left _ _ hc0]; exact aeval_derivative_div_prod_linear f.roots hz

private lemma im_sum_inv_sub_nonpos (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    ((s.map fun a : ℝ ↦ (z - (a : ℂ))⁻¹).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, Complex.inv_im]
    linarith [div_nonpos_of_nonpos_of_nonneg
      (show -(z - (a : ℂ)).im ≤ 0 by simp; linarith) (Complex.normSq_nonneg (z - (a : ℂ)))]

private lemma im_inv_sub_neg (a : ℝ) {z : ℂ} (hz : 0 < z.im) : ((z - (a : ℂ))⁻¹).im < 0 := by
  have hza : z - (a : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (by simp; linarith) (Complex.normSq_pos.2 hza)

private lemma eval_derivative_div_prod_linear (s : Multiset ℝ) {x : ℝ} (hx : ∀ a ∈ s, x ≠ a) :
    (s.map fun a : ℝ ↦ X - C a).prod.derivative.eval x /
      (s.map fun a : ℝ ↦ X - C a).prod.eval x = (s.map fun a : ℝ ↦ (x - a)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    let P := (t.map fun b : ℝ ↦ X - C b).prod
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (hx a (Multiset.mem_cons_self a t))
    have hxt : ∀ b ∈ t, x ≠ b := fun b hb ↦ hx b (Multiset.mem_cons_of_mem hb)
    have hih : P.derivative.eval x / P.eval x = (t.map fun b : ℝ ↦ (x - b)⁻¹).sum := ih hxt
    have hPx : P.eval x ≠ 0 := by
      rw [eval_multiset_prod]; refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rcases Multiset.mem_map.mp h0 with ⟨q, hq, hq0⟩
      rcases Multiset.mem_map.mp hq with ⟨b, hb, rfl⟩
      simp only [eval_sub, eval_X, eval_C] at hq0; exact sub_ne_zero.mpr (hxt b hb) hq0
    rw [Multiset.map_cons, Multiset.prod_cons, show (t.map fun b : ℝ ↦ X - C b).prod = P from rfl,
      derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons, ← hih]
    field_simp [hxa, hPx]

private lemma eval_derivative_div_of_splits {f : ℝ[X]} (hf0 : f ≠ 0) (hf : f.Splits)
    {x : ℝ} (hfx : f.eval x ≠ 0) :
    f.derivative.eval x / f.eval x = (f.roots.map fun a : ℝ ↦ (x - a)⁻¹).sum := by
  conv_lhs => rw [hf.eq_prod_roots, derivative_C_mul]
  rw [eval_mul, eval_mul, eval_C, mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hf0)]
  exact eval_derivative_div_prod_linear f.roots fun a ha hxa ↦ hfx (hxa ▸ (mem_roots hf0).mp ha)

/-- If `f : ℝ[X]` splits over `ℝ`, then its derivative `f.derivative` splits over `ℝ`. -/
theorem splits_derivative_of_splits {f : ℝ[X]} (hf : f.Splits) : f.derivative.Splits := by
  by_cases hfd0 : f.derivative = 0
  · rw [hfd0]; exact Splits.zero
  have hf0 : f ≠ 0 := fun h0 ↦ hfd0 (by simp [h0])
  have hcard : 0 < f.roots.card := by
    rw [← hf.natDegree_eq_card_roots]; exact Nat.pos_of_ne_zero (derivative_ne_zero.mp hfd0)
  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard) with ⟨a, ha⟩
  rcases Multiset.exists_cons_of_mem ha with ⟨t, hroots⟩
  refine splits_of_aeval_complex_ne_zero hfd0 fun z hz hzero ↦ ?_
  have hdiv := aeval_derivative_div_of_splits hf0 hf hz
  rw [hzero, zero_div, hroots, Multiset.map_cons, Multiset.sum_cons] at hdiv
  have him := congrArg Complex.im hdiv; simp only [Complex.zero_im, Complex.add_im] at him
  linarith [im_inv_sub_neg a hz, im_sum_inv_sub_nonpos t hz]

/-- Every real root `r` of `f` has multiplicity `rootMultiplicity r f - 1` in `f.derivative`. -/
theorem rootMultiplicity_derivative_of_isRoot {f : ℝ[X]} {r : ℝ} (hr : f.IsRoot r) :
    rootMultiplicity r f.derivative = rootMultiplicity r f - 1 := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  obtain ⟨m, hm⟩ : ∃ m, rootMultiplicity r f = m + 1 :=
    ⟨rootMultiplicity r f - 1, (Nat.sub_add_cancel ((rootMultiplicity_pos hf0).mpr hr)).symm⟩
  rcases exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 r with ⟨u, hfu, hnotdvd⟩
  rw [hm] at hfu ⊢; simp only [Nat.add_sub_cancel]
  refine rootMultiplicity_eq_of_eq_pow_mul
    (w := C (m + 1 : ℝ) * u + (X - C r) * u.derivative) ?_ ?_
  · conv_lhs => rw [hfu]
    rw [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]; ring
  · simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (by positivity) fun h0 ↦ hnotdvd (dvd_iff_isRoot.mpr h0)

/-- If `f : ℝ[X]` splits over `ℝ` and has degree at least `1`, then the roots of `f.derivative`
interlace the roots of `f`. -/
theorem hasInterlacingRoots_derivative_of_splits {f : ℝ[X]} (hf : f.Splits)
    (hd : 1 ≤ f.natDegree) : f.derivative.HasInterlacingRoots f := by
  have hc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hd
  set g : ℝ[X] := C f.leadingCoeff⁻¹ * f
  have hg_lead : 0 < g.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc0]; exact zero_lt_one
  have hg_pos : g.IsPosLeadRealRooted := ⟨(Splits.C _).mul hf, hg_lead⟩
  have hgd_deg : 1 ≤ g.natDegree := by rwa [natDegree_C_mul (inv_ne_zero hc0)]
  have hgd_pos : g.derivative.IsPosLeadRealRooted := ⟨splits_derivative_of_splits hg_pos.splits,
    by rw [leadingCoeff_derivative]; exact mul_pos hg_lead (Nat.cast_pos.mpr hgd_deg)⟩
  have hbr : g.derivative.BrandenInterlaces g :=
    brandenInterlaces_of_im_div_nonpos hgd_pos hg_pos fun z hz ↦ by
      rw [aeval_derivative_div_of_splits hg_pos.ne_zero hg_pos.splits hz]
      exact im_sum_inv_sub_nonpos g.roots hz
  have hint := hbr.hasInterlacingRoots hgd_pos.ne_zero hg_pos.ne_zero
  rwa [derivative_C_mul, hasInterlacingRoots_C_mul_left (inv_ne_zero hc0),
    hasInterlacingRoots_C_mul_right (inv_ne_zero hc0)] at hint

private lemma sum_inv_sub_nonpos_of_forall_le (t : Multiset ℝ) {x : ℝ} (hle : ∀ b ∈ t, x ≤ b) :
    (t.map fun b : ℝ ↦ (x - b)⁻¹).sum ≤ 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith [inv_nonpos.mpr (sub_nonpos.mpr (hle b (Multiset.mem_cons_self b s))),
      ih fun c hc ↦ hle c (Multiset.mem_cons_of_mem hc)]

private lemma not_mem_roots_derivative_of_forall_lt {f : ℝ[X]} (hf : f.Splits) {r : ℝ}
    (hlt : ∀ a ∈ f.roots, r < a) : r ∉ f.derivative.roots := fun hr ↦ by
  have hfd0 : f.derivative ≠ 0 := ne_zero_of_mem_roots hr
  have hf0 : f ≠ 0 := fun h0 ↦ hfd0 (by simp [h0])
  have hcard : 0 < f.roots.card := by
    rw [← hf.natDegree_eq_card_roots]; exact Nat.pos_of_ne_zero (derivative_ne_zero.mp hfd0)
  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard) with ⟨a, ha⟩
  rcases Multiset.exists_cons_of_mem ha with ⟨t, hroots⟩
  have hfr : f.eval r ≠ 0 := fun h0 ↦ (hlt r ((mem_roots hf0).mpr h0)).false
  have hdiv := eval_derivative_div_of_splits hf0 hf hfr
  rw [((mem_roots hfd0).mp hr).eq_zero, zero_div, hroots, Multiset.map_cons,
    Multiset.sum_cons] at hdiv
  linarith [inv_lt_zero.mpr (sub_neg.mpr (hlt a ha)), sum_inv_sub_nonpos_of_forall_le t
    fun b hb ↦ (hlt b (hroots ▸ Multiset.mem_cons_of_mem hb)).le]

/-- If `f : ℝ[X]` splits over `ℝ` and all roots of `f` are nonnegative, then all roots of
`f.derivative` are nonnegative. -/
theorem roots_derivative_nonneg_of_splits {f : ℝ[X]} (hf : f.Splits)
    (hroots : ∀ r ∈ f.roots, 0 ≤ r) : ∀ r ∈ f.derivative.roots, 0 ≤ r := fun r hr ↦ by
  by_contra hneg; push Not at hneg
  exact not_mem_roots_derivative_of_forall_lt hf (fun a ha ↦ lt_of_lt_of_le hneg (hroots a ha)) hr

/-- If `f : ℝ[X]` splits over `ℝ` and all roots of `f` are strictly positive, then all roots of
`f.derivative` are strictly positive. -/
theorem roots_derivative_pos_of_splits {f : ℝ[X]} (hf : f.Splits)
    (hroots : ∀ r ∈ f.roots, 0 < r) : ∀ r ∈ f.derivative.roots, 0 < r := fun r hr ↦ by
  by_contra hle; push Not at hle
  exact not_mem_roots_derivative_of_forall_lt hf (fun a ha ↦ lt_of_le_of_lt hle (hroots a ha)) hr

/-! ### Homogeneous radial Nuij–Renegar smoothing -/

/-- Homogeneous radial Nuij–Renegar smoothing `f + ε X f'` of a univariate real polynomial `f`. -/
noncomputable def radialSmooth (ε : ℝ) (f : ℝ[X]) : ℝ[X] := f + C ε * X * f.derivative

/-- Unfolded formula for `radialSmooth`. -/
theorem radialSmooth_def (ε : ℝ) (f : ℝ[X]) :
    radialSmooth ε f = f + C ε * X * f.derivative := by rfl

/-- Pointwise evaluation of `radialSmooth ε f`. -/
@[simp, grind =] theorem eval_radialSmooth (ε : ℝ) (f : ℝ[X]) (t : ℝ) :
    (radialSmooth ε f).eval t = f.eval t + ε * t * f.derivative.eval t := by simp [radialSmooth]

/-- Radial smoothing with parameter `0` is the identity. -/
@[simp, grind =] theorem radialSmooth_zero_left (f : ℝ[X]) : radialSmooth 0 f = f := by
  simp [radialSmooth]

/-- Radial smoothing maps the zero polynomial to `0`. -/
@[simp, grind =] theorem radialSmooth_zero_right (ε : ℝ) : radialSmooth ε 0 = 0 := by
  simp [radialSmooth]

/-- The `k`-th coefficient of `radialSmooth ε f` equals `(1 + ε * k) * f.coeff k`. -/
theorem coeff_radialSmooth (ε : ℝ) (f : ℝ[X]) (k : ℕ) :
    (radialSmooth ε f).coeff k = (1 + ε * (k : ℝ)) * f.coeff k := by
  rw [radialSmooth, mul_assoc, coeff_add, coeff_C_mul]
  rcases k with _ | m; · simp
  rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma support_radialSmooth {ε : ℝ} (hε : 0 < ε) (f : ℝ[X]) :
    (radialSmooth ε f).support = f.support := by
  ext k; simp only [mem_support_iff, coeff_radialSmooth, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩

/-- For `0 < ε` and `f ≠ 0`, `radialSmooth ε f` is nonzero. -/
theorem radialSmooth_ne_zero {ε : ℝ} {f : ℝ[X]} (hε : 0 < ε) (hf0 : f ≠ 0) :
    radialSmooth ε f ≠ 0 := by
  rwa [← support_nonempty, support_radialSmooth hε, support_nonempty]

/-- For `0 < ε`, `radialSmooth ε f` has the same `natDegree` as `f`. -/
theorem natDegree_radialSmooth {ε : ℝ} {f : ℝ[X]} (hε : 0 < ε) :
    (radialSmooth ε f).natDegree = f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_radialSmooth, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · rw [coeff_radialSmooth]; exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hf0)

/-- For `0 < ε`, `(radialSmooth ε f).leadingCoeff = (1 + ε * f.natDegree) * f.leadingCoeff`. -/
theorem leadingCoeff_radialSmooth {ε : ℝ} {f : ℝ[X]} (hε : 0 < ε) :
    (radialSmooth ε f).leadingCoeff = (1 + ε * (f.natDegree : ℝ)) * f.leadingCoeff := by
  rw [leadingCoeff, natDegree_radialSmooth hε, coeff_radialSmooth, ← leadingCoeff]

/-- Radial Nuij–Renegar smoothing preserves splitting over `ℝ` for every `ε > 0`. -/
theorem splits_radialSmooth {ε : ℝ} {f : ℝ[X]} (hf : f.Splits) (hε : 0 < ε) :
    (radialSmooth ε f).Splits := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp [Splits.zero]
  refine splits_of_aeval_complex_ne_zero (radialSmooth_ne_zero hε hf0) fun z hz hzero ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hfz : aeval z f ≠ 0 := by
    rw [hf.eq_prod_roots, map_mul, aeval_C]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0))
      (aeval_prod_linear_ne_zero f.roots hz)
  have hεz : (ε : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') hz0
  have heq : aeval z f.derivative / aeval z f = -1 / ((ε : ℂ) * z) := by
    rw [radialSmooth, map_add, map_mul, map_mul, aeval_C, aeval_X,
      show (algebraMap ℝ ℂ) ε = (ε : ℂ) by rfl] at hzero
    rw [div_eq_div_iff hfz hεz]; linear_combination hzero
  have him_le : (aeval z f.derivative / aeval z f).im ≤ 0 := by
    rw [aeval_derivative_div_of_splits hf0 hf hz]; exact im_sum_inv_sub_nonpos f.roots hz
  have him_pos : 0 < (-1 / ((ε : ℂ) * z)).im := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos (by simpa using mul_pos hε hz) (Complex.normSq_pos.mpr hεz)
  rw [heq] at him_le; linarith

/-- For `0 < ε`, the root multiplicity of `0` in `radialSmooth ε f` equals that in `f`. -/
theorem rootMultiplicity_zero_radialSmooth {ε : ℝ} (hε : 0 < ε) (f : ℝ[X]) :
    rootMultiplicity 0 (radialSmooth ε f) = rootMultiplicity 0 f := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  have hq0 := radialSmooth_ne_zero hε hf0
  refine le_antisymm ?_ ?_
  · rw [rootMultiplicity_le_iff hq0, C_0, sub_zero, X_pow_dvd_iff]; intro hall
    refine (pow_rootMultiplicity_not_dvd hf0 0) ?_; rw [C_0, sub_zero, X_pow_dvd_iff]; intro j hj
    exact (mul_eq_zero.mp (coeff_radialSmooth ε f j ▸ hall j hj)).resolve_left (by positivity)
  · rw [le_rootMultiplicity_iff hq0, C_0, sub_zero, X_pow_dvd_iff]
    have hdvd := pow_rootMultiplicity_dvd f 0; rw [C_0, sub_zero, X_pow_dvd_iff] at hdvd
    intro j hj; rw [coeff_radialSmooth, hdvd j hj, mul_zero]

/-- For `0 < ε` and `r ≠ 0` with `f.IsRoot r`, `radialSmooth` reduces root multiplicity by `1`. -/
theorem rootMultiplicity_radialSmooth_of_isRoot {ε : ℝ} {f : ℝ[X]} (hε : 0 < ε) {r : ℝ}
    (hr0 : r ≠ 0) (hr : f.IsRoot r) :
    rootMultiplicity r (radialSmooth ε f) = rootMultiplicity r f - 1 := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  obtain ⟨m, hm⟩ : ∃ m, rootMultiplicity r f = m + 1 :=
    ⟨rootMultiplicity r f - 1, (Nat.sub_add_cancel ((rootMultiplicity_pos hf0).mpr hr)).symm⟩
  rcases exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 r with ⟨u, hfu, hnotdvd⟩
  rw [hm] at hfu ⊢; simp only [Nat.add_sub_cancel]
  refine rootMultiplicity_eq_of_eq_pow_mul
    (w := (X - C r + C ε * X * C (m + 1 : ℝ)) * u + C ε * X * (X - C r) * u.derivative) ?_ ?_
  · rw [radialSmooth]; conv_lhs => rw [hfu]
    rw [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]; ring
  · simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_add, mul_zero,
      zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε.ne' hr0) (by positivity))
      fun h0 ↦ hnotdvd (dvd_iff_isRoot.mpr h0)

private lemma laguerre_prod_linear_nonpos (s : Multiset ℝ) (r : ℝ) :
    (s.map fun a : ℝ ↦ X - C a).prod.derivative.derivative.eval r *
      (s.map fun a : ℝ ↦ X - C a).prod.eval r -
      ((s.map fun a : ℝ ↦ X - C a).prod.derivative.eval r) ^ 2 ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    let P := (t.map fun b : ℝ ↦ X - C b).prod
    have h1 : ((X - C a) * P).derivative = P + (X - C a) * P.derivative := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have h2 : ((X - C a) * P).derivative.derivative =
        C 2 * P.derivative + (X - C a) * P.derivative.derivative := by
      rw [h1, derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul]; exact Polynomial.funext fun x ↦ by simp; ring
    rw [Multiset.map_cons, Multiset.prod_cons, show (t.map fun b : ℝ ↦ X - C b).prod = P from rfl,
      h2, h1]; simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    have hid : (2 * P.derivative.eval r + (r - a) * P.derivative.derivative.eval r) *
        ((r - a) * P.eval r) - (P.eval r + (r - a) * P.derivative.eval r) ^ 2 =
        -(P.eval r) ^ 2 + (r - a) ^ 2 *
          (P.derivative.derivative.eval r * P.eval r - (P.derivative.eval r) ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg (P.eval r), sq_nonneg (r - a), ih]

private lemma laguerre_nonpos_of_splits {f : ℝ[X]} (hf : f.Splits) (r : ℝ) :
    f.derivative.derivative.eval r * f.eval r - (f.derivative.eval r) ^ 2 ≤ 0 := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  conv_lhs => rw [hf.eq_prod_roots]
  rw [derivative_C_mul, derivative_C_mul, eval_mul, eval_mul, eval_mul, eval_C]
  set P := (f.roots.map fun a : ℝ ↦ X - C a).prod
  have hid : f.leadingCoeff * P.derivative.derivative.eval r * (f.leadingCoeff * P.eval r) -
      (f.leadingCoeff * P.derivative.eval r) ^ 2 = f.leadingCoeff ^ 2 *
        (P.derivative.derivative.eval r * P.eval r - (P.derivative.eval r) ^ 2) := by ring
  rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (laguerre_prod_linear_nonpos _ r)

/-- Every newly created nonzero root `r ≠ 0` (`¬ f.IsRoot r`) of `radialSmooth ε f` for splitting
`f` and `0 < ε` is simple (`rootMultiplicity r (radialSmooth ε f) ≤ 1`). -/
theorem rootMultiplicity_radialSmooth_le_one_of_not_isRoot {ε : ℝ} {f : ℝ[X]} (hf : f.Splits)
    (hε : 0 < ε) {r : ℝ} (hr0 : r ≠ 0) (hr : ¬ f.IsRoot r) :
    rootMultiplicity r (radialSmooth ε f) ≤ 1 := by
  have hf0 : f ≠ 0 := fun h0 ↦ hr (by simp [h0])
  have hεr : ε * r ≠ 0 := mul_ne_zero hε.ne' hr0
  rw [rootMultiplicity_le_iff (radialSmooth_ne_zero hε hf0) r 1]; rintro ⟨w, hw⟩
  have hqr : f.eval r + ε * r * f.derivative.eval r = 0 := by simpa using congrArg (eval r) hw
  have hqdr : (radialSmooth ε f).derivative.eval r = 0 := by
    have hd := congrArg derivative hw
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one] at hd; simpa using congrArg (eval r) hd
  have hqd_eq : (radialSmooth ε f).derivative =
      C (1 + ε) * f.derivative + C ε * X * f.derivative.derivative := by
    rw [radialSmooth, derivative_add, mul_assoc, derivative_C_mul, derivative_mul, derivative_X,
      one_mul]; exact Polynomial.funext fun x ↦ by simp; ring
  rw [hqd_eq] at hqdr; simp only [eval_add, eval_mul, eval_C, eval_X] at hqdr
  have hfdr : f.derivative.eval r = -f.eval r / (ε * r) := by
    rw [eq_div_iff hεr]; linear_combination hqr
  have hfddr : f.derivative.derivative.eval r = -(1 + ε) * f.derivative.eval r / (ε * r) := by
    rw [eq_div_iff hεr]; linear_combination hqdr
  have hlag := laguerre_nonpos_of_splits hf r
  have hid : f.derivative.derivative.eval r * f.eval r - (f.derivative.eval r) ^ 2 =
      ε * (f.eval r / (ε * r)) ^ 2 := by rw [hfddr, hfdr]; field_simp [hεr]; ring
  rw [hid] at hlag; linarith [mul_pos hε (sq_pos_of_ne_zero (div_ne_zero hr hεr))]

private lemma deriv_nonpos_of_pos_on_Ico {u : ℝ[X]} {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Set.Ico 0 b, 0 < u.eval t) (hub : u.eval b = 0) :
    u.derivative.eval b ≤ 0 := by
  rcases dvd_iff_isRoot.mpr hub with ⟨q, huq⟩
  have hqd : u.derivative.eval b = q.eval b := by
    rw [huq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]; simp
  rw [hqd]; refine le_of_tendsto
    (q.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))) ?_
  filter_upwards [mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hb, fun _ hx ↦ hx⟩] with t ht
  by_contra hq_pos; push Not at hq_pos; have hut := hpos t ⟨ht.1.le, ht.2⟩
  rw [huq, eval_mul, eval_sub, eval_X, eval_C] at hut; nlinarith [Set.mem_Iio.mp ht.2]

private lemma radialSmooth_X_pow_mul (ε : ℝ) (k : ℕ) (u : ℝ[X]) :
    radialSmooth ε (X ^ k * u) = X ^ k * (C (1 + ε * (k : ℝ)) * u + C ε * X * u.derivative) := by
  rw [radialSmooth]; refine Polynomial.funext fun x ↦ ?_
  rcases k with _ | m; · simp
  rw [derivative_mul, derivative_X_pow_succ]; simp; ring

/-- If `f : ℝ[X]` has at least one strictly positive real root and `0 < ε`, then
`radialSmooth ε f` also has at least one strictly positive real root. -/
theorem exists_pos_isRoot_radialSmooth {ε : ℝ} {f : ℝ[X]} (hε : 0 < ε) :
    (∃ r > 0, f.IsRoot r) → ∃ r > 0, (radialSmooth ε f).IsRoot r := by
  rintro ⟨r₀, hr₀_pos, hr₀⟩
  rcases eq_or_ne f 0 with rfl | hf0; · exact ⟨1, zero_lt_one, by simp⟩
  classical
  let k₀ := rootMultiplicity 0 f
  rcases exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0 with ⟨u₀, hfu₀, hnotdvd₀⟩
  rw [C_0, sub_zero] at hfu₀ hnotdvd₀
  have hu₀_zero : u₀.eval 0 ≠ 0 := fun h0 ↦ hnotdvd₀ (by simpa using dvd_iff_isRoot.mpr h0)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_zero (by simp [h0])
  have hu₀_root : u₀.IsRoot r₀ := by
    have hev := congrArg (eval r₀) hfu₀
    simp only [eval_mul, eval_pow, eval_X, hr₀.eq_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero k₀ hr₀_pos.ne')
  set S := u₀.roots.toFinset.filter (0 < ·)
  have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hu₀_ne).mpr hu₀_root), hr₀_pos⟩⟩
  set b := S.min' hS_ne
  have hb_mem : b ∈ S := Finset.min'_mem S hS_ne
  have hb_pos : 0 < b := (Finset.mem_filter.mp hb_mem).2
  have hub : u₀.eval b = 0 :=
    (mem_roots hu₀_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1)
  have hno_root : ∀ t ∈ Set.Ico 0 b, u₀.eval t ≠ 0 := fun t ⟨ht0, _⟩ ht_zero ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos; · exact hu₀_zero ht_zero
    linarith [Finset.min'_le S t (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hu₀_ne).mpr ht_zero), ht_pos⟩)]
  set σ : ℝ := if 0 < u₀.eval 0 then 1 else -1
  have hσ_ne : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
  set u : ℝ[X] := C σ * u₀
  have hu0_pos : 0 < u.eval 0 := by
    simp only [u, eval_mul, eval_C, σ]; split_ifs with hpos; · linarith
    linarith [lt_of_le_of_ne (not_lt.mp hpos) hu₀_zero]
  have hub' : u.eval b = 0 := by simp [u, hub]
  have hu_pos_Ico : ∀ t ∈ Set.Ico 0 b, 0 < u.eval t := fun t ht ↦ by
    by_contra hle; push Not at hle
    have hne : u.eval t ≠ 0 := by simp [u, hσ_ne, hno_root t ht]
    rcases intermediate_value_Icc' ht.1 u.continuous.continuousOn
      ⟨(lt_of_le_of_ne hle hne).le, hu0_pos.le⟩ with ⟨c, hc, hc0⟩
    exact hno_root c ⟨hc.1, lt_of_le_of_lt hc.2 ht.2⟩ (by simpa [u, hσ_ne] using hc0)
  let v : ℝ[X] := C (1 + ε * (k₀ : ℝ)) * u + C ε * X * u.derivative
  have hrad_eq : C σ * radialSmooth ε f = X ^ k₀ * v := by
    have hlin : C σ * radialSmooth ε f = radialSmooth ε (C σ * f) := by
      rw [radialSmooth, radialSmooth, derivative_C_mul]; ring
    rw [hlin, show C σ * f = X ^ k₀ * u by rw [hfu₀]; simp only [u, k₀]; ring,
      radialSmooth_X_pow_mul]
  have hmk : ∀ {s : ℝ}, 0 < s → v.eval s = 0 → ∃ r > 0, (radialSmooth ε f).IsRoot r :=
    fun {s} hs hvs ↦ ⟨s, hs, by
      have hev := congrArg (eval s) hrad_eq
      simp only [eval_mul, eval_C, eval_pow, eval_X, hvs, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hσ_ne⟩
  rcases eq_or_lt_of_le (deriv_nonpos_of_pos_on_Ico hb_pos hu_pos_Ico hub') with hud_eq | hud_neg
  · exact hmk hb_pos (by simp [v, hub', hud_eq])
  · have hv0_pos : 0 < v.eval 0 := by
      simp only [v, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero]
      exact mul_pos (by positivity) hu0_pos
    have hvb_neg : v.eval b < 0 := by
      simp only [v, eval_add, eval_mul, eval_C, eval_X, hub', mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg (mul_pos hε hb_pos) hud_neg
    rcases intermediate_value_Icc' hb_pos.le v.continuous.continuousOn
      ⟨hvb_neg.le, hv0_pos.le⟩ with ⟨s, hs, hvs⟩
    exact hmk (lt_of_le_of_ne hs.1 fun hs0 ↦ by rw [← hs0] at hvs; linarith) hvs

/-- If `f : ℝ[X]` splits over `ℝ`, `0 < ε`, and `f` has no roots in `(1, ∞)`, then
`radialSmooth ε f` has no roots in `(1, ∞)`. -/
theorem not_isRoot_radialSmooth_of_gt_one {ε : ℝ} {f : ℝ[X]} (hf : f.Splits) (hε : 0 < ε)
    (h1 : ∀ r > 1, ¬ f.IsRoot r) : ∀ r > 1, ¬ (radialSmooth ε f).IsRoot r := by
  have hf0 : f ≠ 0 := fun h0 ↦ h1 2 one_lt_two (by simp [h0])
  intro r hr hroot; have hfr : f.eval r ≠ 0 := h1 r hr
  have hnonneg : 0 ≤ f.derivative.eval r / f.eval r := by
    rw [eval_derivative_div_of_splits hf0 hf hfr]; refine Multiset.sum_nonneg fun y hy ↦ ?_
    rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
    have ha_le : a ≤ 1 := le_of_not_gt fun ha1 ↦ h1 a ha1 ((mem_roots hf0).mp ha)
    exact inv_nonneg.mpr (by linarith)
  have hpos : 0 < 1 + ε * r * (f.derivative.eval r / f.eval r) := by
    linarith [mul_nonneg (mul_pos hε (lt_trans zero_lt_one hr)).le hnonneg]
  have heq : (radialSmooth ε f).eval r =
      f.eval r * (1 + ε * r * (f.derivative.eval r / f.eval r)) := by
    rw [eval_radialSmooth]; field_simp [hfr]
  exact mul_ne_zero hfr hpos.ne' (heq ▸ hroot.eq_zero)

/-! ### Concrete univariate smoothing witnesses -/

/-- Explicit formula for radial smoothing of `(X - 1) ^ 2`:
`radialSmooth ε ((X - 1) ^ 2) = (X - 1) * (C (1 + 2 * ε) * X - 1)`. -/
theorem radialSmooth_X_sub_one_sq (ε : ℝ) :
    radialSmooth ε ((X - 1) ^ 2) = (X - 1) * (C (1 + 2 * ε) * X - 1) :=
  Polynomial.funext fun t ↦ by
    rw [eval_radialSmooth, derivative_sq, derivative_sub, derivative_X, derivative_one,
      sub_zero, mul_one]; simp; ring

/-- For `0 < ε`, `radialSmooth` reduces the root multiplicity of `1` in `(X - 1) ^ 2` to `1`. -/
theorem rootMultiplicity_one_radialSmooth_X_sub_one_sq {ε : ℝ} (hε : 0 < ε) :
    rootMultiplicity 1 (radialSmooth ε ((X - 1) ^ 2)) = 1 :=
  rootMultiplicity_eq_of_eq_pow_mul (w := C (1 + 2 * ε) * X - 1)
    (by rw [pow_one, C_1, radialSmooth_X_sub_one_sq]) (by simp; linarith)

/-- For `0 < ε`, `radialSmooth ε ((X - 1) ^ 2)` has simple roots (`Nodup`). -/
theorem nodup_roots_radialSmooth_X_sub_one_sq {ε : ℝ} (hε : 0 < ε) :
    (radialSmooth ε ((X - 1) ^ 2)).roots.Nodup := by
  let u : ℝˣ := Units.mk0 (1 + 2 * ε) (by linarith)
  have hlin_ne : C (1 + 2 * ε) * X - (1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (eval 0) h0; simp at this
  have hroots : (radialSmooth ε ((X - 1) ^ 2)).roots = 1 ::ₘ {(1 + 2 * ε)⁻¹} := by
    rw [radialSmooth_X_sub_one_sq,
      roots_mul (mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ)) hlin_ne),
      show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_X_sub_C,
      show C (1 + 2 * ε) * X - (1 : ℝ[X]) = C (u : ℝ) * X - C 1 by simp [u],
      roots_C_mul_X_sub_C_of_IsUnit 1 u]; simp [u]
  rw [hroots, Multiset.nodup_cons, Multiset.mem_singleton]
  exact ⟨fun h1 ↦ by linarith [inv_eq_one.mp h1.symm], Multiset.nodup_singleton _⟩

end Polynomial

namespace MvPolynomial

/-! ### Line polynomials, hyperbolic polynomials, and hyperbolicity cones -/

private noncomputable def ringLinePoly {R ι : Type*} [CommRing R] [Algebra ℝ R]
    (h : MvPolynomial ι ℝ) (a b : ι → R) : Polynomial R :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i)) h

private lemma eval_ringLinePoly {R ι : Type*} [CommRing R] [Algebra ℝ R]
    (h : MvPolynomial ι ℝ) (a b : ι → R) (z : R) :
    Polynomial.eval z (ringLinePoly h a b) = MvPolynomial.aeval (fun i ↦ a i * z - b i) h := by
  induction h using MvPolynomial.induction_on with
  | C r => simp [ringLinePoly, Polynomial.eval_C]
  | add p q hp hq =>
    simp only [ringLinePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [ringLinePoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X] at hp ⊢; rw [hp]

/-- Univariate polynomial `t ↦ h(t • e - x)` restricting `h` to the line `t ↦ t • e - x`. -/
noncomputable def linePoly {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) h

/-- Unfolded formula for `linePoly`. -/
theorem linePoly_def {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    linePoly h e x = MvPolynomial.aeval
      (fun i ↦ Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) h := by rfl

/-- Real evaluation of `linePoly h e x` at `t` equals `eval (t • e - x) h`. -/
@[simp, grind =] theorem eval_linePoly {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    Polynomial.eval t (linePoly h e x) = eval (t • e - x) h := by
  rw [show linePoly h e x = ringLinePoly h e x from rfl, eval_ringLinePoly, aeval_eq_eval]
  congr 2; ext i; simp [mul_comm]

/-- Complex evaluation of `linePoly h e x` at `z : ℂ`. -/
@[simp] theorem aeval_complex_linePoly {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePoly h e x) =
      MvPolynomial.aeval (fun i ↦ (e i : ℂ) * z - (x i : ℂ)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp only [linePoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [linePoly, map_mul, aeval_X, map_sub, Polynomial.aeval_C,
      Polynomial.aeval_X] at hp ⊢; rw [hp]; rfl

private lemma coeff_mul_of_natDegree_le {R : Type*} [Semiring R] {P Q : Polynomial R} {a b : ℕ}
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b) (fun kl hkl hne ↦ ?_) (fun habs ↦ ?_)]
  · have hsum : kl.1 + kl.2 = a + b := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : a < kl.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1), zero_mul]
    · have h2 : b < kl.2 := by
        rcases eq_or_lt_of_le (not_lt.mp h1) with heq | hlt
        · exact (hne (Prod.ext heq (by omega))).elim
        · omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
  · exact (habs (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma natDegree_linear_factor_le {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le)
      (by simp))

private lemma coeff_one_linear_factor {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X - Polynomial.C b).coeff 1 = a := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_succ, sub_zero]

private lemma pow_linear_deg_coeff {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ m).natDegree ≤ m ∧
      ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ m).coeff m = a ^ m := by
  refine ⟨Polynomial.natDegree_pow_le.trans
    (by simpa using Nat.mul_le_mul_left m (natDegree_linear_factor_le a b)), ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, coeff_mul_of_natDegree_le (Polynomial.natDegree_pow_le.trans
      (by simpa using Nat.mul_le_mul_left m (natDegree_linear_factor_le a b)))
      (natDegree_linear_factor_le a b), ih, coeff_one_linear_factor, pow_succ]

private lemma prod_linear_deg_coeff {R ι : Type*} [CommRing R] (t : Finset ι) (s : ι → ℕ)
    (e x : ι → R) :
    (∏ i ∈ t, (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) ^ s i).natDegree ≤
      ∑ i ∈ t, s i ∧
    (∏ i ∈ t, (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) ^ s i).coeff
      (∑ i ∈ t, s i) = ∏ i ∈ t, e i ^ s i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.sum_insert hit, Finset.prod_insert hit]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (pow_linear_deg_coeff _ _ _).1 ih.1),
      by rw [coeff_mul_of_natDegree_le (pow_linear_deg_coeff _ _ _).1 ih.1,
        (pow_linear_deg_coeff _ _ _).2, ih.2]⟩

private lemma natDegree_ringLinePoly_le {R ι : Type*} [CommRing R] [Algebra ℝ R]
    {h : MvPolynomial ι ℝ} {d : ℕ} (hh : h.IsHomogeneous d) (a b : ι → R) :
    (ringLinePoly h a b).natDegree ≤ d := by
  rw [ringLinePoly, h.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [aeval_monomial, show (algebraMap ℝ (Polynomial R)) (h.coeff s) =
    Polynomial.C (algebraMap ℝ R (h.coeff s)) from rfl]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod, hh.degree_eq_sum_deg_support hs]; exact (prod_linear_deg_coeff _ s a b).1

private lemma coeff_ringLinePoly_eq_aeval {R ι : Type*} [CommRing R] [Algebra ℝ R]
    {h : MvPolynomial ι ℝ} {d : ℕ} (hh : h.IsHomogeneous d) (a b : ι → R) :
    (ringLinePoly h a b).coeff d = MvPolynomial.aeval a h := by
  conv_lhs => rw [ringLinePoly, h.as_sum, map_sum]
  conv_rhs => rw [h.as_sum, map_sum]
  rw [← Polynomial.lcoeff_apply, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Polynomial.lcoeff_apply, aeval_monomial, show (algebraMap ℝ (Polynomial R)) (h.coeff s) =
    Polynomial.C (algebraMap ℝ R (h.coeff s)) from rfl, Polynomial.coeff_C_mul, aeval_monomial,
    Finsupp.prod, Finsupp.prod, hh.degree_eq_sum_deg_support hs,
    (prod_linear_deg_coeff s.support s a b).2]

/-- If `h` is homogeneous of degree `d`, then `(linePoly h e x).natDegree ≤ d`. -/
theorem natDegree_linePoly_le {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e x : ι → ℝ) : (linePoly h e x).natDegree ≤ d :=
  natDegree_ringLinePoly_le hh e x

/-- For `h` homogeneous of degree `d`, `(linePoly h e x).coeff d = eval e h`. -/
theorem coeff_linePoly_eq_eval {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e x : ι → ℝ) : (linePoly h e x).coeff d = eval e h := by
  rw [show linePoly h e x = ringLinePoly h e x from rfl, coeff_ringLinePoly_eq_aeval hh e x,
    aeval_eq_eval]

/-- If `h` is homogeneous of degree `d` and `eval e h ≠ 0`, `(linePoly h e x).natDegree = d`. -/
theorem natDegree_linePoly {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : eval e h ≠ 0) (x : ι → ℝ) :
    (linePoly h e x).natDegree = d :=
  le_antisymm (natDegree_linePoly_le hh e x)
    (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_linePoly_eq_eval hh e x]))

/-- If `h` is homogeneous of degree `d` and `eval e h ≠ 0`,
`(linePoly h e x).leadingCoeff = eval e h`. -/
theorem leadingCoeff_linePoly {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : eval e h ≠ 0) (x : ι → ℝ) :
    (linePoly h e x).leadingCoeff = eval e h := by
  rw [Polynomial.leadingCoeff, natDegree_linePoly hh he x, coeff_linePoly_eq_eval hh e x]

/-- If `h` is homogeneous of degree `d` and `eval e h ≠ 0`, then `linePoly h e x ≠ 0`. -/
theorem linePoly_ne_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : eval e h ≠ 0) (x : ι → ℝ) :
    linePoly h e x ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (by rw [leadingCoeff_linePoly hh he x]; exact he)

private lemma aeval_smul_of_isHomogeneous {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {h : MvPolynomial ι R} {d : ℕ} (hh : h.IsHomogeneous d) (c : S) (v : ι → S) :
    MvPolynomial.aeval (fun i ↦ c * v i) h = c ^ d * MvPolynomial.aeval v h := by
  conv_lhs => rw [h.as_sum, map_sum]
  conv_rhs => rw [h.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    (hh.degree_eq_sum_deg_support hs).symm]; ring

private lemma eval_smul_of_isHomogeneous {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (c : ℝ) (v : ι → ℝ) : eval (c • v) h = c ^ d * eval v h := by
  change eval (fun i ↦ c * v i) h = c ^ d * eval v h
  rw [← aeval_eq_eval, ← aeval_eq_eval]; exact aeval_smul_of_isHomogeneous hh c v

/-- Multivariate polynomial `h` is hyperbolic of degree `d` in direction `e` if `h` is homogeneous
of degree `d`, `eval e h ≠ 0`, and `linePoly h e x` splits over `ℝ` for every `x : ι → ℝ`. -/
def IsHyperbolic {ι : Type*} (h : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) : Prop :=
  h.IsHomogeneous d ∧ eval e h ≠ 0 ∧ ∀ x : ι → ℝ, (linePoly h e x).Splits

/-- Unfolded formula for `IsHyperbolic`. -/
theorem isHyperbolic_def {ι : Type*} (h : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) :
    h.IsHyperbolic d e =
      (h.IsHomogeneous d ∧ eval e h ≠ 0 ∧ ∀ x : ι → ℝ, (linePoly h e x).Splits) := by rfl

/-- Characterization of `IsHyperbolic`. -/
@[simp, grind =] theorem isHyperbolic_iff {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ} :
    h.IsHyperbolic d e ↔
      h.IsHomogeneous d ∧ eval e h ≠ 0 ∧ ∀ x : ι → ℝ, (linePoly h e x).Splits := by rfl

/-- Open hyperbolicity cone `{x | ∀ r ∈ (linePoly h e x).roots, 0 < r}` of `h` along `e`. -/
def openHyperbolicityCone {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ r ∈ (linePoly h e x).roots, 0 < r}

/-- Unfolded formula for `openHyperbolicityCone`. -/
theorem openHyperbolicityCone_def {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) :
    openHyperbolicityCone h e = {x | ∀ r ∈ (linePoly h e x).roots, 0 < r} := by rfl

/-- Membership in `openHyperbolicityCone h e`. -/
@[simp, grind =] theorem mem_openHyperbolicityCone_iff {ι : Type*} {h : MvPolynomial ι ℝ}
    {e x : ι → ℝ} :
    x ∈ openHyperbolicityCone h e ↔ ∀ r ∈ (linePoly h e x).roots, 0 < r := by rfl

/-- Closed hyperbolicity cone `{x | ∀ r ∈ (linePoly h e x).roots, 0 ≤ r}` of `h` along `e`. -/
def hyperbolicityCone {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ r ∈ (linePoly h e x).roots, 0 ≤ r}

/-- Unfolded formula for `hyperbolicityCone`. -/
theorem hyperbolicityCone_def {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicityCone h e = {x | ∀ r ∈ (linePoly h e x).roots, 0 ≤ r} := by rfl

/-- Membership in `hyperbolicityCone h e`. -/
@[simp, grind =] theorem mem_hyperbolicityCone_iff {ι : Type*} {h : MvPolynomial ι ℝ}
    {e x : ι → ℝ} : x ∈ hyperbolicityCone h e ↔ ∀ r ∈ (linePoly h e x).roots, 0 ≤ r := by rfl

/-- The open hyperbolicity cone is contained in the closed hyperbolicity cone. -/
theorem openHyperbolicityCone_subset_hyperbolicityCone {ι : Type*} (h : MvPolynomial ι ℝ)
    (e : ι → ℝ) : openHyperbolicityCone h e ⊆ hyperbolicityCone h e :=
  fun _ hx r hr ↦ (hx r hr).le

private lemma linePoly_self {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e : ι → ℝ) :
    linePoly h e e = Polynomial.C (eval e h) * (Polynomial.X - 1) ^ d :=
  Polynomial.funext fun t ↦ by
    rw [eval_linePoly, show t • e - e = (t - 1) • e by ext i; simp [sub_mul],
      eval_smul_of_isHomogeneous hh]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]; ring

private lemma linePoly_zero_right {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e : ι → ℝ) :
    linePoly h e 0 = Polynomial.C (eval e h) * Polynomial.X ^ d :=
  Polynomial.funext fun t ↦ by
    rw [eval_linePoly, sub_zero, eval_smul_of_isHomogeneous hh]; simp; ring

/-- The hyperbolicity direction `e` belongs to `openHyperbolicityCone h e`. -/
theorem self_mem_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : e ∈ openHyperbolicityCone h e := fun r hr ↦ by
  rw [linePoly_self hh.1 e, Polynomial.roots_C_mul _ hh.2.1, Polynomial.roots_pow,
    show (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_X_sub_C, Multiset.mem_nsmul, Multiset.mem_singleton] at hr
  linarith [hr.2]

/-- The origin `0` belongs to `hyperbolicityCone h e` whenever `h.IsHyperbolic d e`. -/
theorem zero_mem_hyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : (0 : ι → ℝ) ∈ hyperbolicityCone h e := fun r hr ↦ by
  rw [linePoly_zero_right hh.1 e, Polynomial.roots_C_mul _ hh.2.1, Polynomial.roots_X_pow,
    Multiset.mem_nsmul, Multiset.mem_singleton] at hr
  linarith [hr.2]

private lemma eval_add_smul_eq_zero_iff {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e x : ι → ℝ} (hh : h.IsHyperbolic d e) (s : ℝ) :
    eval (x + s • e) h = 0 ↔ -s ∈ (linePoly h e x).roots := by
  have heq : eval (x + s • e) h = (-1 : ℝ) ^ d * Polynomial.eval (-s) (linePoly h e x) := by
    rw [eval_linePoly, show x + s • e = (-1 : ℝ) • ((-s) • e - x) by ext i; simp,
      eval_smul_of_isHomogeneous hh.1]
  rw [heq, mul_eq_zero_iff_left (pow_ne_zero d (by norm_num)),
    Polynomial.mem_roots (linePoly_ne_zero hh.1 hh.2.1 x), Polynomial.IsRoot.def]

/-- Root-free ray characterization of `openHyperbolicityCone h e`: `x ∈ openHyperbolicityCone h e`
if and only if `eval (x + s • e) h ≠ 0` for all `s ≥ 0`. -/
theorem mem_openHyperbolicityCone_iff_eval_ne_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e x : ι → ℝ} (hh : h.IsHyperbolic d e) :
    x ∈ openHyperbolicityCone h e ↔ ∀ s : ℝ, 0 ≤ s → eval (x + s • e) h ≠ 0 :=
  ⟨fun hx s hs h0 ↦ by linarith [hx (-s) ((eval_add_smul_eq_zero_iff hh s).mp h0)],
    fun hray r hr ↦ by
      by_contra hle; push Not at hle
      exact hray (-r) (by linarith) ((eval_add_smul_eq_zero_iff hh (-r)).mpr (by simpa using hr))⟩

/-- Root-free ray characterization of `hyperbolicityCone h e`: `x ∈ hyperbolicityCone h e` if and
only if `eval (x + s • e) h ≠ 0` for all `s > 0`. -/
theorem mem_hyperbolicityCone_iff_eval_ne_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e x : ι → ℝ} (hh : h.IsHyperbolic d e) :
    x ∈ hyperbolicityCone h e ↔ ∀ s : ℝ, 0 < s → eval (x + s • e) h ≠ 0 :=
  ⟨fun hx s hs h0 ↦ by linarith [hx (-s) ((eval_add_smul_eq_zero_iff hh s).mp h0)],
    fun hray r hr ↦ by
      by_contra hlt; push Not at hlt
      exact hray (-r) (by linarith) ((eval_add_smul_eq_zero_iff hh (-r)).mpr (by simpa using hr))⟩

/-- Every point `x` in `openHyperbolicityCone h e` satisfies `eval x h ≠ 0`. -/
theorem eval_ne_zero_of_mem_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e x : ι → ℝ} (hh : h.IsHyperbolic d e) (hx : x ∈ openHyperbolicityCone h e) :
    eval x h ≠ 0 := by
  simpa using (mem_openHyperbolicityCone_iff_eval_ne_zero hh).mp hx 0 le_rfl

/-! ### Gårding's hyperbolicity and convexity theorems -/

private lemma aeval_ofReal {ι : Type*} (h : MvPolynomial ι ℝ) (v : ι → ℝ) :
    MvPolynomial.aeval (fun i ↦ (v i : ℂ)) h = (eval v h : ℂ) := by
  induction h using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma ringLinePoly_ofReal {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    ringLinePoly h (fun i ↦ (e i : ℂ)) (fun i ↦ (x i : ℂ)) =
      (linePoly h e x).map (algebraMap ℝ ℂ) := by
  induction h using MvPolynomial.induction_on with
  | C r => simp [ringLinePoly, linePoly]
  | add p q hp hq =>
    simp only [ringLinePoly, linePoly, map_add, Polynomial.map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [ringLinePoly, linePoly, map_mul, aeval_X] at hp ⊢
    rw [Polynomial.map_mul, hp, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_C]; rfl

private lemma continuous_sum_finset {T α : Type*} [TopologicalSpace T] {s : Finset α}
    {f : α → T → ℂ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_coeff_ringLinePoly {T ι : Type*} [TopologicalSpace T]
    (h : MvPolynomial ι ℝ) (a : ι → ℂ) {b : T → ι → ℂ} (hb : ∀ i, Continuous fun p ↦ b p i) :
    ∀ k : ℕ, Continuous fun p : T ↦ (ringLinePoly h a (b p)).coeff k := by
  induction h using MvPolynomial.induction_on with
  | C r => intro k; simp_rw [ringLinePoly, algHom_C]; exact continuous_const
  | add p q hp hq =>
    intro k; simp_rw [ringLinePoly, map_add, Polynomial.coeff_add]; exact (hp k).add (hq k)
  | mul_X p i hp =>
    intro k; simp_rw [ringLinePoly, map_mul, aeval_X, Polynomial.coeff_mul]
    refine continuous_sum_finset fun kl _ ↦ (hp kl.1).mul ?_
    rcases kl.2 with _ | _ | m
    · have h0 : (fun x : T ↦ (Polynomial.C (a i) * Polynomial.X -
          Polynomial.C (b x i)).coeff 0) = fun x ↦ -(b x i) := funext fun _ ↦ by simp
      rw [h0]; exact (hb i).neg
    · have h1 : (fun x : T ↦ (Polynomial.C (a i) * Polynomial.X -
          Polynomial.C (b x i)).coeff 1) = fun _ ↦ a i :=
        funext fun _ ↦ coeff_one_linear_factor _ _
      rw [h1]; exact continuous_const
    · have h2 : (fun x : T ↦ (Polynomial.C (a i) * Polynomial.X -
          Polynomial.C (b x i)).coeff (m + 1 + 1)) = fun _ ↦ 0 := funext fun _ ↦ by simp
      rw [h2]; exact continuous_const

private lemma continuous_eval_of_natDegree_le {T : Type*} [TopologicalSpace T]
    {P : T → Polynomial ℂ} {d : ℕ} (hdeg : ∀ t, (P t).natDegree ≤ d)
    (hcoeff : ∀ k, Continuous fun t ↦ (P t).coeff k) :
    Continuous fun q : T × ℂ ↦ Polynomial.eval q.2 (P q.1) := by
  have heq : (fun q : T × ℂ ↦ Polynomial.eval q.2 (P q.1)) =
      fun q ↦ ∑ k ∈ Finset.range (d + 1), (P q.1).coeff k * q.2 ^ k :=
    funext fun q ↦
      Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hdeg q.1) (Nat.lt_succ_self d)) q.2
  rw [heq]; exact continuous_sum_finset fun k _ ↦
    ((hcoeff k).comp continuous_fst).mul (continuous_snd.pow k)

private lemma eventually_forall_mem_compact_of_continuous {T Y : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {g : T × Y → ℝ} (hg : Continuous g)
    {x₀ : T} (hpos : ∀ y ∈ K, 0 < g (x₀, y)) : ∀ᶠ x in nhds x₀, ∀ y ∈ K, 0 < g (x, y) := by
  refine hK.induction_on (Filter.Eventually.of_forall fun _ _ h ↦ h.elim)
    (fun _ _ hst hs ↦ hs.mono fun x hx y hy ↦ hx y (hst hy))
    (fun _ _ hs ht ↦ (hs.and ht).mono fun x ⟨hxs, hxt⟩ y hy ↦ hy.elim (hxs y) (hxt y))
    fun y hyK ↦ ?_
  rcases mem_nhds_prod_iff.mp ((isOpen_lt continuous_const hg).mem_nhds (hpos y hyK)) with
    ⟨U, hU, V, hV, hsub⟩
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, Filter.eventually_of_mem hU fun x hx y' hy' ↦
    hsub ⟨hx, hy'⟩⟩

private lemma eval_ne_zero_of_coeff_bound {p : Polynomial ℂ} {d : ℕ} {c : ℂ} (hc0 : c ≠ 0)
    (hdeg : p.natDegree ≤ d) (hcd : p.coeff d = c) {B : ℕ → ℝ}
    (hB : ∀ k ∈ Finset.range d, ‖p.coeff k‖ ≤ B k) (hB0 : ∀ k ∈ Finset.range d, 0 ≤ B k)
    {z : ℂ} (hz : 1 + (∑ k ∈ Finset.range d, B k) / ‖c‖ < ‖z‖) : Polynomial.eval z p ≠ 0 := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hcd,
      Polynomial.eval_C]; exact hc0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hz1 : 1 < ‖z‖ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg hB0) hc_pos.le)) hz
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self d)),
    Finset.sum_range_succ, hcd]
  set S := ∑ k ∈ Finset.range d, p.coeff k * z ^ k
  have hS_le : ‖S‖ ≤ (∑ k ∈ Finset.range d, B k) * ‖z‖ ^ (d - 1) :=
    calc ‖S‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d, B k * ‖z‖ ^ (d - 1) := Finset.sum_le_sum fun k hk ↦ by
        rw [norm_mul, norm_pow]
        have hk_le : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
        exact mul_le_mul (hB k hk) (pow_le_pow_right₀ hz1.le hk_le) (by positivity) (hB0 k hk)
      _ = (∑ k ∈ Finset.range d, B k) * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hdiv_lt : (∑ k ∈ Finset.range d, B k) < ‖c‖ * ‖z‖ := by
    have h1 : (∑ k ∈ Finset.range d, B k) / ‖c‖ < ‖z‖ := by linarith
    rwa [div_lt_iff₀ hc_pos, mul_comm] at h1
  have hlt : ‖S‖ < ‖c * z ^ d‖ :=
    calc ‖S‖ ≤ (∑ k ∈ Finset.range d, B k) * ‖z‖ ^ (d - 1) := hS_le
      _ < (‖c‖ * ‖z‖) * ‖z‖ ^ (d - 1) :=
        mul_lt_mul_of_pos_right hdiv_lt (pow_pos (lt_trans zero_lt_one hz1) _)
      _ = ‖c‖ * ‖z‖ ^ d := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]
      _ = ‖c * z ^ d‖ := by rw [norm_mul, norm_pow]
  intro hzero; rw [eq_neg_of_add_eq_zero_right hzero, norm_neg] at hlt; exact hlt.false

private lemma eventually_forall_eval_ne_zero_of_isClosed {T : Type*} [TopologicalSpace T]
    {P : T → Polynomial ℂ} {d : ℕ} {c : ℂ} (hc0 : c ≠ 0)
    (hdeg : ∀ t, (P t).natDegree ≤ d) (hcd : ∀ t, (P t).coeff d = c)
    (hcoeff : ∀ k, Continuous fun t ↦ (P t).coeff k)
    {S : Set ℂ} (hS : IsClosed S) {t₀ : T} (hne : ∀ z ∈ S, Polynomial.eval z (P t₀) ≠ 0) :
    ∀ᶠ t in nhds t₀, ∀ z ∈ S, Polynomial.eval z (P t) ≠ 0 := by
  let B : ℕ → ℝ := fun k ↦ ‖(P t₀).coeff k‖ + 1
  let M : ℝ := 1 + (∑ k ∈ Finset.range d, B k) / ‖c‖
  have hU₁ : ∀ᶠ t in nhds t₀, ∀ k ∈ Finset.range d, ‖(P t).coeff k‖ ≤ B k := by
    rw [Filter.eventually_all_finset]
    exact fun k _ ↦ Filter.eventually_of_mem
      ((isOpen_lt (hcoeff k).norm continuous_const).mem_nhds (by dsimp [B]; linarith))
      fun _ ht ↦ ht.le
  have hU₂ := eventually_forall_mem_compact_of_continuous
    ((isCompact_closedBall (0 : ℂ) M).inter_right hS)
    (continuous_eval_of_natDegree_le hdeg hcoeff).norm (x₀ := t₀)
    fun z hz ↦ norm_pos_iff.mpr (hne z hz.2)
  refine (hU₁.and hU₂).mono fun t ⟨ht₁, ht₂⟩ z hzS ↦ ?_
  by_cases hzM : z ∈ Metric.closedBall (0 : ℂ) M
  · exact norm_pos_iff.mp (ht₂ z ⟨hzM, hzS⟩)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzM
    exact eval_ne_zero_of_coeff_bound hc0 (hdeg t) (hcd t) ht₁
      (fun k _ ↦ by dsimp [B]; positivity) hzM

private lemma eventually_exists_root_ball {T : Type*} [TopologicalSpace T]
    {P : T → Polynomial ℂ} (hcont : Continuous fun q : T × ℂ ↦ Polynomial.eval q.2 (P q.1))
    {x₀ : T} (hp0 : P x₀ ≠ 0) {w₀ : ℂ} (hw₀ : Polynomial.eval w₀ (P x₀) = 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in nhds x₀, ∃ w ∈ Metric.ball w₀ ε, Polynomial.eval w (P x) = 0 := by
  classical
  set bad : Finset ℝ := ((P x₀).roots.map fun z ↦ ‖z - w₀‖).toFinset
  rcases ((Set.Ioo_infinite hε).sdiff bad.finite_toSet).nonempty with ⟨r, hr_Ioo, hr_notMem⟩
  have hsphere : ∀ z ∈ Metric.sphere w₀ r, Polynomial.eval z (P x₀) ≠ 0 := fun z hz hzero ↦
    hr_notMem <| Multiset.mem_toFinset.mpr <| Multiset.mem_map.mpr
      ⟨z, (Polynomial.mem_roots hp0).mpr hzero, by simpa [dist_eq_norm] using hz⟩
  let g : T × ℂ → ℝ := fun q ↦
    ‖Polynomial.eval q.2 (P x₀)‖ - ‖Polynomial.eval q.2 (P x₀) - Polynomial.eval q.2 (P q.1)‖
  have hg_cont : Continuous g :=
    ((P x₀).continuous.comp continuous_snd).norm.sub
      (((P x₀).continuous.comp continuous_snd).sub hcont).norm
  refine (eventually_forall_mem_compact_of_continuous (isCompact_sphere w₀ r) hg_cont (x₀ := x₀)
    fun z hz ↦ by simp [g, norm_pos_iff.mpr (hsphere z hz)]).mono fun x hx ↦ ?_
  rcases (TauCeti.rouche_exists_eq_zero_iff
    ((AnalyticOnNhd.eval_polynomial (P x₀)).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (P x)).mono (Set.subset_univ _)) fun z hz ↦ by
      have := hx z hz; dsimp only [g] at this; linarith).mp
      ⟨w₀, Metric.mem_ball_self hr_Ioo.1, hw₀⟩ with ⟨w, hw, hw0⟩
  exact ⟨w, Metric.ball_subset_ball hr_Ioo.2.le hw, hw0⟩

private lemma aeval_complex_ofReal (p : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = ((Polynomial.eval r p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma eval_ringLinePoly_ofReal {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) (r : ℝ) :
    Polynomial.eval (r : ℂ) (ringLinePoly h (fun i ↦ (e i : ℂ)) (fun i ↦ (x i : ℂ))) =
      ((Polynomial.eval r (linePoly h e x) : ℝ) : ℂ) := by
  rw [eval_ringLinePoly, ← aeval_complex_linePoly, aeval_complex_ofReal]

private lemma mem_of_aeval_prod_linear_eq_zero (s : Multiset ℝ) {z : ℂ}
    (hz : Polynomial.aeval z (s.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod = 0) :
    z.im = 0 ∧ z.re ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp at hz
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at hz
    rcases mul_eq_zero.mp hz with hhead | htail
    · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hhead
      rw [sub_eq_zero.mp hhead]; exact ⟨Complex.ofReal_im a, by simp⟩
    · exact ⟨(ih htail).1, Multiset.mem_cons_of_mem (ih htail).2⟩

private lemma complex_root_real_of_splits {p : Polynomial ℝ} (hp0 : p ≠ 0) (hp : p.Splits)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) : z.im = 0 ∧ z.re ∈ p.roots := by
  rw [hp.eq_prod_roots, map_mul, Polynomial.aeval_C] at hz
  have hc0 : ((algebraMap ℝ ℂ) p.leadingCoeff) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  exact mem_of_aeval_prod_linear_eq_zero p.roots ((mul_eq_zero.mp hz).resolve_left hc0)

/-- Gårding's openness theorem: if `h` is hyperbolic of degree `d` in direction `e`, then
`openHyperbolicityCone h e` is open in `ι → ℝ`. -/
theorem isOpen_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : IsOpen (openHyperbolicityCone h e) := by
  rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
  let P : (ι → ℝ) → Polynomial ℂ :=
    fun x ↦ ringLinePoly h (fun i ↦ (e i : ℂ)) (fun i ↦ (x i : ℂ))
  have hP_coeff := continuous_coeff_ringLinePoly h (fun i ↦ (e i : ℂ))
    (b := fun (x : ι → ℝ) i ↦ (x i : ℂ))
    (fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))
  set S : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re ≤ 0}
  have hS : IsClosed S := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hne : ∀ z ∈ S, Polynomial.eval z (P x₀) ≠ 0 := fun z ⟨hz_im, _⟩ hzero ↦ by
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl hz_im.symm
    rw [← hz_eq, eval_ringLinePoly_ofReal, Complex.ofReal_eq_zero] at hzero
    linarith [hx₀ z.re ((Polynomial.mem_roots (linePoly_ne_zero hh.1 hh.2.1 x₀)).mpr hzero)]
  refine (eventually_forall_eval_ne_zero_of_isClosed (Complex.ofReal_ne_zero.mpr hh.2.1)
    (fun _ ↦ natDegree_ringLinePoly_le hh.1 _ _)
    (fun _ ↦ (coeff_ringLinePoly_eq_aeval hh.1 _ _).trans (aeval_ofReal h e))
    hP_coeff hS hne).mono fun x hx r hr ↦ ?_
  by_contra hle; push Not at hle
  refine hx (r : ℂ) ⟨Complex.ofReal_im r, by simpa using hle⟩ ?_
  rw [eval_ringLinePoly_ofReal,
    ((Polynomial.mem_roots (linePoly_ne_zero hh.1 hh.2.1 x)).mp hr).eq_zero, Complex.ofReal_zero]

/-- Gårding's closedness theorem: if `h` is hyperbolic of degree `d` in direction `e`, then
`hyperbolicityCone h e` is closed in `ι → ℝ`. -/
theorem isClosed_hyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : IsClosed (hyperbolicityCone h e) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x₀ hx₀
  simp only [Set.mem_compl_iff, mem_hyperbolicityCone_iff, not_forall, not_le] at hx₀
  rcases hx₀ with ⟨r₀, hr₀_mem, hr₀_neg⟩
  let P : (ι → ℝ) → Polynomial ℂ :=
    fun x ↦ ringLinePoly h (fun i ↦ (e i : ℂ)) (fun i ↦ (x i : ℂ))
  have hcont := continuous_eval_of_natDegree_le (fun _ ↦ natDegree_ringLinePoly_le hh.1 _ _)
    (continuous_coeff_ringLinePoly h (fun i ↦ (e i : ℂ)) (b := fun (x : ι → ℝ) i ↦ (x i : ℂ))
      (fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)))
  have hp0 : P x₀ ≠ 0 := by
    rw [show P x₀ = _ from ringLinePoly_ofReal h e x₀]
    exact Polynomial.map_ne_zero (linePoly_ne_zero hh.1 hh.2.1 x₀)
  have hw₀ : Polynomial.eval (r₀ : ℂ) (P x₀) = 0 := by
    rw [eval_ringLinePoly_ofReal,
      ((Polynomial.mem_roots (linePoly_ne_zero hh.1 hh.2.1 x₀)).mp hr₀_mem).eq_zero,
      Complex.ofReal_zero]
  refine (eventually_exists_root_ball hcont hp0 hw₀ (neg_pos.mpr hr₀_neg)).mono
    fun x ⟨w, hw, hw0⟩ hx_cone ↦ ?_
  have hw_aev : Polynomial.aeval w (linePoly h e x) = 0 := by
    rwa [aeval_complex_linePoly, ← eval_ringLinePoly]
  rcases complex_root_real_of_splits (linePoly_ne_zero hh.1 hh.2.1 x) (hh.2.2 x) hw_aev with
    ⟨_, hw_re_mem⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |w.re - r₀| < -r₀ :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - (r₀ : ℂ))) hw
  linarith [hx_cone w.re hw_re_mem, (abs_lt.mp hre).2]

/-- Gårding's connected-component theorem: `openHyperbolicityCone h e` equals the connected
component of `{x | eval x h ≠ 0}` containing `e`. -/
theorem openHyperbolicityCone_eq_connectedComponentIn {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (hh : h.IsHyperbolic d e) :
    openHyperbolicityCone h e = connectedComponentIn {x | eval x h ≠ 0} e := by
  set U : Set (ι → ℝ) := {x | eval x h ≠ 0}
  set C : Set (ι → ℝ) := openHyperbolicityCone h e
  have hCU : C ⊆ U := fun x hx ↦ eval_ne_zero_of_mem_openHyperbolicityCone hh hx
  have heC : e ∈ C := self_mem_openHyperbolicityCone hh
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · let γ : ℝ → ι → ℝ := fun θ ↦ (1 - θ) • e + θ • x
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγC : γ '' Set.Icc 0 1 ⊆ C := by
      rintro _ ⟨θ, ⟨hθ0, _⟩, rfl⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos; · simpa [γ] using heC
      rw [mem_openHyperbolicityCone_iff_eval_ne_zero hh]; intro s hs
      rw [show (1 - θ) • e + θ • x + s • e = θ • (x + ((1 - θ + s) / θ) • e) by
        ext i; simp; field_simp [hθ_pos.ne']; ring, eval_smul_of_isHomogeneous hh.1]
      exact mul_ne_zero (pow_ne_zero d hθ_pos.ne')
        ((mem_openHyperbolicityCone_iff_eval_ne_zero hh).mp hx _
          (div_nonneg (by linarith) hθ_pos.le))
    exact ((isPreconnected_Icc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩ (hγC.trans hCU))
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_openHyperbolicityCone hh) ⟨e, mem_connectedComponentIn (hCU heC), heC⟩ ?_
    rintro x ⟨hx_cl, hx_comp⟩
    have hx_closed : x ∈ hyperbolicityCone h e :=
      (isClosed_hyperbolicityCone hh).closure_subset_iff.mpr
        (openHyperbolicityCone_subset_hyperbolicityCone h e) hx_cl
    intro r hr
    refine lt_of_le_of_ne (hx_closed r hr) fun hr0 ↦ connectedComponentIn_subset U e hx_comp ?_
    rw [← hr0] at hr
    simpa using (eval_add_smul_eq_zero_iff hh (x := x) 0).mpr (by simpa using hr)

private lemma im_pos_of_mem_ball {w w₀ : ℂ} (hb : w ∈ Metric.ball w₀ w₀.im) : 0 < w.im := by
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have him : |w.im - w₀.im| < w₀.im :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - w₀)) hb
  linarith [(abs_lt.mp him).1]

/-- Gårding's hyperbolicity theorem: if `h` is hyperbolic of degree `d` in direction `e`, then `h`
is hyperbolic of degree `d` in every direction `v ∈ openHyperbolicityCone h e`. -/
theorem isHyperbolic_of_mem_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e v : ι → ℝ} (hh : h.IsHyperbolic d e) (hv : v ∈ openHyperbolicityCone h e) :
    h.IsHyperbolic d v := by
  have hv_ne : eval v h ≠ 0 := eval_ne_zero_of_mem_openHyperbolicityCone hh hv
  have hv_cpx : (eval v h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_ne
  refine ⟨hh.1, hv_ne, fun x ↦ Polynomial.splits_of_aeval_complex_ne_zero
    (linePoly_ne_zero hh.1 hv_ne x) fun w₀ hw₀_im hw₀_zero ↦ ?_⟩
  let P : ℝ → Polynomial ℂ := fun s ↦
    ringLinePoly h (fun i ↦ (v i : ℂ)) (fun i ↦ (x i : ℂ) - (s : ℂ) * Complex.I * (e i : ℂ))
  have hP_eval : ∀ (s : ℝ) (z : ℂ), Polynomial.eval z (P s) = MvPolynomial.aeval
      (fun i ↦ (s : ℂ) * Complex.I * (e i : ℂ) + (v i : ℂ) * z - (x i : ℂ)) h :=
    fun s z ↦ by dsimp only [P]; rw [eval_ringLinePoly]; congr 2; ext i; ring
  have hP_deg : ∀ s : ℝ, (P s).natDegree ≤ d := fun _ ↦ natDegree_ringLinePoly_le hh.1 _ _
  have hP_cd : ∀ s : ℝ, (P s).coeff d = (eval v h : ℂ) := fun _ ↦
    (coeff_ringLinePoly_eq_aeval hh.1 _ _).trans (aeval_ofReal h v)
  have hP_coeff := continuous_coeff_ringLinePoly h (fun i ↦ (v i : ℂ))
    (b := fun (s : ℝ) i ↦ (x i : ℂ) - (s : ℂ) * Complex.I * (e i : ℂ))
    (fun _ ↦ continuous_const.sub
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  have hP_cont := continuous_eval_of_natDegree_le hP_deg hP_coeff
  have hP_ne : ∀ s, P s ≠ 0 := fun s h0 ↦ hv_cpx (by rw [← hP_cd s, h0, Polynomial.coeff_zero])
  have hP0_zero : Polynomial.eval w₀ (P 0) = 0 := by
    rw [hP_eval]; rw [aeval_complex_linePoly] at hw₀_zero; convert hw₀_zero using 2; ext i; simp
  rcases (((eventually_exists_root_ball hP_cont (hP_ne 0) hP0_zero hw₀_im).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists with
    ⟨δ, ⟨w₁, hw₁_ball, hw₁_zero⟩, hδ⟩
  have hδ_pos : (0 : ℝ) < δ := hδ
  have hP_real_ne : ∀ {s : ℝ}, 0 < s → ∀ t : ℝ, Polynomial.eval (t : ℂ) (P s) ≠ 0 :=
    fun {s} hs t hzero ↦ by
      rw [hP_eval] at hzero
      have haev : Polynomial.aeval ((s : ℂ) * Complex.I) (linePoly h e (x - t • v)) = 0 := by
        rw [aeval_complex_linePoly]
        convert hzero using 2; ext i; simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
      rcases complex_root_real_of_splits (linePoly_ne_zero hh.1 hh.2.1 (x - t • v))
        (hh.2.2 (x - t • v)) haev with ⟨him0, _⟩
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at him0; exact hs.ne' him0
  set S_open : Set ℝ := {s | ∃ w : ℂ, 0 < w.im ∧ Polynomial.eval w (P s) = 0}
  have hS_open : IsOpen S_open := isOpen_iff_mem_nhds.mpr fun s ⟨w, hw_im, hw_zero⟩ ↦
    (eventually_exists_root_ball hP_cont (hP_ne s) hw_zero hw_im).mono
      fun _ ⟨w', hw'_ball, hw'_zero⟩ ↦ ⟨w', im_pos_of_mem_ball hw'_ball, hw'_zero⟩
  have hUHP_closed : IsClosed {w : ℂ | 0 ≤ w.im} :=
    isClosed_le continuous_const Complex.continuous_im
  set F_cl : Set ℝ := {s : ℝ | ∀ w ∈ {w : ℂ | 0 ≤ w.im}, Polynomial.eval w (P s) ≠ 0}ᶜ
  have hF_closed : IsClosed F_cl := isClosed_compl_iff.mpr <| isOpen_iff_mem_nhds.mpr fun s₀ hs₀ ↦
    eventually_forall_eval_ne_zero_of_isClosed hv_cpx hP_deg hP_cd hP_coeff hUHP_closed hs₀
  have hall_R : ∀ R : ℝ, δ ≤ R → R ∈ S_open := fun R hδR ↦ by
    refine isPreconnected_Icc.subset_of_closure_inter_subset hS_open
      ⟨δ, ⟨le_rfl, hδR⟩, ⟨w₁, im_pos_of_mem_ball hw₁_ball, hw₁_zero⟩⟩
      (fun s ⟨hs_cl, hs_Icc⟩ ↦ ?_) ⟨hδR, le_rfl⟩
    have hsF : s ∈ F_cl := hF_closed.closure_subset_iff.mpr
      (show S_open ⊆ F_cl from fun _ ⟨w, hw_im, hw_zero⟩ hall ↦ hall w hw_im.le hw_zero) hs_cl
    simp only [F_cl, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hsF
    rcases hsF with ⟨w, hw_im_ge, hw_zero⟩
    refine ⟨w, lt_of_le_of_ne hw_im_ge fun him0 ↦ ?_, hw_zero⟩
    have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    exact hP_real_ne (lt_of_lt_of_le hδ_pos hs_Icc.1) w.re (hw_real ▸ hw_zero)
  let Q : (ι → ℝ) → Polynomial ℂ :=
    fun y ↦ ringLinePoly h (fun i ↦ (v i : ℂ)) (fun i ↦ (y i : ℂ) - Complex.I * (e i : ℂ))
  have hQ0_no_root : ∀ u ∈ {u : ℂ | 0 ≤ u.im}, Polynomial.eval u (Q 0) ≠ 0 :=
    fun u hu_im hzero ↦ by
      rw [eval_ringLinePoly] at hzero
      have hu_ne : u ≠ 0 := fun hu0 ↦ by
        rw [hu0] at hzero
        simp only [mul_zero, Pi.zero_apply, Complex.ofReal_zero, zero_sub, sub_neg_eq_add,
          zero_add] at hzero
        rw [aeval_smul_of_isHomogeneous hh.1 Complex.I (fun i : ι ↦ (e i : ℂ)),
          aeval_ofReal] at hzero
        exact mul_ne_zero (pow_ne_zero d Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hh.2.1) hzero
      have hrel : MvPolynomial.aeval
          (fun i ↦ (v i : ℂ) * u - (((0 : ι → ℝ) i : ℂ) - Complex.I * (e i : ℂ))) h =
          (-u) ^ d * Polynomial.aeval (-Complex.I / u) (linePoly h e v) := by
        rw [aeval_complex_linePoly, ← aeval_smul_of_isHomogeneous hh.1 (-u)]
        congr 2; ext i; simp only [Pi.zero_apply, Complex.ofReal_zero, zero_sub]
        field_simp [hu_ne]; ring
      rw [hrel] at hzero
      have haev0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero d (neg_ne_zero.mpr hu_ne))
      rcases complex_root_real_of_splits (linePoly_ne_zero hh.1 hh.2.1 v) (hh.2.2 v) haev0 with
        ⟨him0, hre_mem⟩
      set lam : ℝ := (-Complex.I / u).re
      have hlam_pos : 0 < lam := hv lam hre_mem
      have hlam_c0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      have hlam_eq : -Complex.I / u = (lam : ℂ) := Complex.ext rfl (by simp [him0])
      have hu_eq : u = -(Complex.I / (lam : ℂ)) := by
        rw [div_eq_iff hu_ne] at hlam_eq; rw [← neg_div, eq_div_iff hlam_c0]
        linear_combination -hlam_eq
      have hu_im_neg : u.im < 0 := by
        rw [hu_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.neg_im, Complex.mul_im,
          Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re, zero_add]
        linarith [inv_pos.mpr hlam_pos]
      exact (not_le_of_gt hu_im_neg) hu_im
  have hQ_ev := eventually_forall_eval_ne_zero_of_isClosed hv_cpx
    (fun _ ↦ natDegree_ringLinePoly_le hh.1 _ _)
    (fun _ ↦ (coeff_ringLinePoly_eq_aeval hh.1 _ _).trans (aeval_ofReal h v))
    (continuous_coeff_ringLinePoly h (fun i ↦ (v i : ℂ))
      (b := fun (y : ι → ℝ) i ↦ (y i : ℂ) - Complex.I * (e i : ℂ))
      (fun i ↦ (Complex.continuous_ofReal.comp (continuous_apply i)).sub continuous_const))
    hUHP_closed hQ0_no_root
  have htend : Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • x) Filter.atTop (nhds (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa using tendsto_inv_atTop_zero.mul_const (x i)
  rcases ((htend.eventually hQ_ev).and (Filter.eventually_ge_atTop δ)).exists with ⟨R, hy_ne, hδR⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos hδR
  rcases hall_R R hδR with ⟨w, hw_im, hw_zero⟩
  let u : ℂ := w / (R : ℂ)
  have hu_im : 0 < u.im := by
    dsimp only [u]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]; exact mul_pos hw_im (inv_pos.mpr hR_pos)
  refine hy_ne u hu_im.le ?_
  have hscale : Polynomial.eval w (P R) = (R : ℂ) ^ d * Polynomial.eval u (Q (R⁻¹ • x)) := by
    rw [hP_eval, eval_ringLinePoly, ← aeval_smul_of_isHomogeneous hh.1 (R : ℂ)]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    congr 2; ext i; dsimp only [u, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp [hRc]; ring
  rw [hscale] at hw_zero
  exact (mul_eq_zero.mp hw_zero).resolve_left
    (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hR_pos.ne'))

/-- Open hyperbolicity cone is invariant under changing direction within the open cone. -/
theorem openHyperbolicityCone_eq_of_mem {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e v : ι → ℝ}
    (hh : h.IsHyperbolic d e) (hv : v ∈ openHyperbolicityCone h e) :
    openHyperbolicityCone h v = openHyperbolicityCone h e := by
  have hhv := isHyperbolic_of_mem_openHyperbolicityCone hh hv
  have hv_comp : v ∈ connectedComponentIn {x | eval x h ≠ 0} e := by
    rwa [← openHyperbolicityCone_eq_connectedComponentIn hh]
  rw [openHyperbolicityCone_eq_connectedComponentIn hhv,
    openHyperbolicityCone_eq_connectedComponentIn hh]
  exact (connectedComponentIn_eq hv_comp).symm

/-- The closure of `openHyperbolicityCone h e` equals `hyperbolicityCone h e`. -/
theorem closure_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : closure (openHyperbolicityCone h e) = hyperbolicityCone h e := by
  refine Set.Subset.antisymm ((isClosed_hyperbolicityCone hh).closure_subset_iff.mpr
    (openHyperbolicityCone_subset_hyperbolicityCone h e)) fun x hx ↦ ?_
  have hcont : Continuous fun ε : ℝ ↦ x + ε • e :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht0 := hcont.tendsto 0; simp only [zero_smul, add_zero] at ht0
  refine mem_closure_of_tendsto (ht0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : (0 : ℝ) < ε := hε
  rw [mem_openHyperbolicityCone_iff_eval_ne_zero hh]; intro s hs; rw [add_assoc, ← add_smul]
  exact (mem_hyperbolicityCone_iff_eval_ne_zero hh).mp hx (ε + s) (by linarith)

/-- Closed hyperbolicity cone is invariant under changing direction within the open cone. -/
theorem hyperbolicityCone_eq_of_mem {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e v : ι → ℝ}
    (hh : h.IsHyperbolic d e) (hv : v ∈ openHyperbolicityCone h e) :
    hyperbolicityCone h v = hyperbolicityCone h e := by
  rw [← closure_openHyperbolicityCone (isHyperbolic_of_mem_openHyperbolicityCone hh hv),
    openHyperbolicityCone_eq_of_mem hh hv, closure_openHyperbolicityCone hh]

/-- The interior of `hyperbolicityCone h e` equals `openHyperbolicityCone h e`. -/
theorem interior_hyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : interior (hyperbolicityCone h e) = openHyperbolicityCone h e := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (openHyperbolicityCone_subset_hyperbolicityCone h e)
      (isOpen_openHyperbolicityCone hh))
  have hcont : Continuous fun δ : ℝ ↦ x - δ • e :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have ht0 := hcont.tendsto 0; simp only [zero_smul, sub_zero] at ht0
  rcases (((ht0.eventually (isOpen_interior.mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists with ⟨δ, hδ_int, hδ_pos⟩
  have hδ : (0 : ℝ) < δ := hδ_pos
  rw [mem_openHyperbolicityCone_iff_eval_ne_zero hh]; intro s hs
  rw [show x + s • e = (x - δ • e) + (δ + s) • e by ext i; simp; ring]
  exact (mem_hyperbolicityCone_iff_eval_ne_zero hh).mp (interior_subset hδ_int) (δ + s)
    (by linarith)

/-- Gårding's convexity theorem for `openHyperbolicityCone`: if `h` is hyperbolic of degree `d` in
direction `e`, then `openHyperbolicityCone h e` is convex. -/
theorem convex_openHyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : Convex ℝ (openHyperbolicityCone h e) := by
  have hsmul : ∀ {x : ι → ℝ}, x ∈ openHyperbolicityCone h e → ∀ {a : ℝ}, 0 < a →
      a • x ∈ openHyperbolicityCone h e := fun {x} hx {a} ha ↦ by
    rw [mem_openHyperbolicityCone_iff_eval_ne_zero hh]; intro s hs
    rw [show a • x + s • e = a • (x + (s / a) • e) by ext i; simp; field_simp [ha.ne'],
      eval_smul_of_isHomogeneous hh.1]
    exact mul_ne_zero (pow_ne_zero d ha.ne')
      ((mem_openHyperbolicityCone_iff_eval_ne_zero hh).mp hx (s / a) (div_nonneg hs ha.le))
  have hadd : ∀ {x y : ι → ℝ}, x ∈ openHyperbolicityCone h e → y ∈ openHyperbolicityCone h e →
      x + y ∈ openHyperbolicityCone h e := fun {x y} hx hy ↦ by
    have hhy := isHyperbolic_of_mem_openHyperbolicityCone hh hy
    have hxy : x ∈ openHyperbolicityCone h y := by rwa [openHyperbolicityCone_eq_of_mem hh hy]
    set U : Set (ι → ℝ) := {z | eval z h ≠ 0}
    have hx_comp : x ∈ connectedComponentIn U e := by
      rwa [← openHyperbolicityCone_eq_connectedComponentIn hh]
    let γ : ℝ → ι → ℝ := fun s ↦ x + s • y
    have hsub : γ '' Set.Ici 0 ⊆ connectedComponentIn U x :=
      (isPreconnected_Ici.image γ
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      ).subset_connectedComponentIn ⟨0, Set.mem_Ici.mpr le_rfl, by simp [γ]⟩ fun _ ⟨s, hs, hγ⟩ ↦
        hγ ▸ (mem_openHyperbolicityCone_iff_eval_ne_zero hhy).mp hxy s hs
    rw [openHyperbolicityCone_eq_connectedComponentIn hh, connectedComponentIn_eq hx_comp]
    exact hsub ⟨1, zero_le_one, by simp [γ]⟩
  rw [convex_iff_forall_pos]; intro _ hx _ hy _ _ ha hb _; exact hadd (hsmul hx ha) (hsmul hy hb)

/-- Gårding's convexity theorem for `hyperbolicityCone`: if `h` is hyperbolic of degree `d` in
direction `e`, then `hyperbolicityCone h e` is convex. -/
theorem convex_hyperbolicityCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : h.IsHyperbolic d e) : Convex ℝ (hyperbolicityCone h e) := by
  rw [← closure_openHyperbolicityCone hh]; exact (convex_openHyperbolicityCone hh).closure

/-! ### Elementary symmetric hyperbolicity cone chain -/

/-- Evaluating `esymm ι ℝ k` at the all-ones vector gives `(Fintype.card ι).choose k`. -/
theorem eval_one_esymm {ι : Type*} [Fintype ι] (k : ℕ) :
    eval (fun _ : ι ↦ (1 : ℝ)) (esymm ι ℝ k) = ((Fintype.card ι).choose k : ℝ) := by
  rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
  simp [Finset.card_powersetCard]

private lemma linePoly_esymm_eq_sum_powersetCard {ι : Type*} [Fintype ι] (k : ℕ) (y : ι → ℝ) :
    linePoly (esymm ι ℝ k) (fun _ ↦ 1) y =
      ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
        ∏ i ∈ t, (Polynomial.X - Polynomial.C (y i)) := by
  rw [linePoly, aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]; simp

private lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (t : Finset ι) (y : ι → ℝ) :
    (∏ i ∈ t, (Polynomial.X - Polynomial.C (y i))).derivative =
      ∑ i ∈ t, ∏ j ∈ t.erase i, (Polynomial.X - Polynomial.C (y j)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih, Finset.mul_sum,
      Finset.sum_insert has, Finset.erase_insert has]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : a = i ↦ has (h ▸ hi)),
      Finset.prod_insert (fun hmem ↦ has (Finset.mem_of_mem_erase hmem))]

/-- Derivative recursion for the univariate line polynomials of `esymm` in direction `fun _ ↦ 1`:
`(linePoly (esymm ι ℝ (k + 1)) (fun _ ↦ 1) y).derivative =
  C (card ι - k) * linePoly (esymm ι ℝ k) (fun _ ↦ 1) y`. -/
theorem derivative_linePoly_esymm {ι : Type*} [Fintype ι] (k : ℕ) (y : ι → ℝ) :
    (linePoly (esymm ι ℝ (k + 1)) (fun _ ↦ 1) y).derivative =
      Polynomial.C ((Fintype.card ι - k : ℕ) : ℝ) * linePoly (esymm ι ℝ k) (fun _ ↦ 1) y := by
  classical
  rw [linePoly_esymm_eq_sum_powersetCard, linePoly_esymm_eq_sum_powersetCard,
    Polynomial.derivative_sum, Finset.mul_sum]; simp_rw [derivative_prod_X_sub_C]
  set P1 := ((Finset.univ : Finset ι).powersetCard (k + 1) ×ˢ (Finset.univ : Finset ι)).filter
    fun p ↦ p.2 ∈ p.1
  set P2 := ((Finset.univ : Finset ι).powersetCard k ×ˢ (Finset.univ : Finset ι)).filter
    fun q ↦ q.2 ∉ q.1
  have hlhs : (∑ t ∈ (Finset.univ : Finset ι).powersetCard (k + 1),
      ∑ i ∈ t, ∏ j ∈ t.erase i, (Polynomial.X - Polynomial.C (y j))) =
      ∑ p ∈ P1, ∏ j ∈ p.1.erase p.2, (Polynomial.X - Polynomial.C (y j)) := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hrhs : (∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
      Polynomial.C ((Fintype.card ι - k : ℕ) : ℝ) *
        ∏ j ∈ s, (Polynomial.X - Polynomial.C (y j))) =
      ∑ q ∈ P2, ∏ j ∈ q.1, (Polynomial.X - Polynomial.C (y j)) := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.sum_filter]
    have hfeq : (Finset.univ.filter fun i : ι ↦ i ∉ s) = Finset.univ \ s := by ext i; simp
    have hsdiff : (Finset.univ \ s).card = Fintype.card ι - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        (Finset.mem_powersetCard.mp hs).2]
    simp only [hfeq, Finset.sum_const, hsdiff, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
  rw [hlhs, hrhs]
  refine Finset.sum_bij' (fun p _ ↦ (p.1.erase p.2, p.2)) (fun q _ ↦ (insert q.2 q.1, q.2))
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [P1, P2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_erase_of_mem hp.2, (Finset.mem_powersetCard.mp hp.1).2,
        Nat.add_sub_cancel]⟩, Finset.notMem_erase _ _⟩
  · simp only [P1, P2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq ⊢
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hq.2, (Finset.mem_powersetCard.mp hq.1).2]⟩,
      Finset.mem_insert_self _ _⟩
  · simp only [P1, Finset.mem_filter] at hp; exact Prod.ext (Finset.insert_erase hp.2) rfl
  · simp only [P2, Finset.mem_filter] at hq; exact Prod.ext (Finset.erase_insert hq.2) rfl

private lemma linePoly_esymm_card {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    linePoly (esymm ι ℝ (Fintype.card ι)) (fun _ ↦ 1) y =
      ∏ i : ι, (Polynomial.X - Polynomial.C (y i)) := by
  rw [linePoly_esymm_eq_sum_powersetCard, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton]

private lemma splits_prod_X_sub_C {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | insert _ _ hat ih => rw [Finset.prod_insert hat]; exact (Polynomial.Splits.X_sub_C _).mul ih

/-- Every elementary symmetric polynomial `esymm ι ℝ k` with `k ≤ Fintype.card ι` is hyperbolic of
degree `k` in direction `fun _ ↦ 1`. -/
theorem isHyperbolic_esymm {ι : Type*} [Fintype ι] {k : ℕ} (hkn : k ≤ Fintype.card ι) :
    (esymm ι ℝ k).IsHyperbolic k (fun _ ↦ 1) := by
  have hsp : ∀ (m j : ℕ), j + m = Fintype.card ι →
      ∀ y : ι → ℝ, (linePoly (esymm ι ℝ j) (fun _ ↦ 1) y).Splits := by
    intro m; induction m with
    | zero =>
      intro j hj y; have hj_eq : j = Fintype.card ι := by omega
      subst hj_eq; rw [linePoly_esymm_card]; exact splits_prod_X_sub_C Finset.univ y
    | succ m ih =>
      intro j hj y
      have hder := Polynomial.splits_derivative_of_splits (ih (j + 1) (by omega) y)
      rw [derivative_linePoly_esymm] at hder
      have hc0 : ((Fintype.card ι - j : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (show 0 < Fintype.card ι - j by omega).ne'
      have hev_j : eval (fun _ : ι ↦ (1 : ℝ)) (esymm ι ℝ j) ≠ 0 := by
        rw [eval_one_esymm]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      exact hder.of_dvd (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0)
        (linePoly_ne_zero (isHomogeneous_esymm j) hev_j y)) (dvd_mul_left _ _)
  have hev : eval (fun _ : ι ↦ (1 : ℝ)) (esymm ι ℝ k) ≠ 0 := by
    rw [eval_one_esymm]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  exact ⟨isHomogeneous_esymm k, hev, hsp (Fintype.card ι - k) k (Nat.add_sub_of_le hkn)⟩

/-- Inclusion of closed hyperbolicity cones of consecutive elementary symmetric polynomials:
`hyperbolicityCone (esymm ι ℝ (k + 1)) 1 ⊆ hyperbolicityCone (esymm ι ℝ k) 1` for
`k + 1 ≤ Fintype.card ι`. -/
theorem hyperbolicityCone_esymm_subset {ι : Type*} [Fintype ι] {k : ℕ}
    (hkn : k + 1 ≤ Fintype.card ι) :
    hyperbolicityCone (esymm ι ℝ (k + 1)) (fun _ ↦ 1) ⊆
      hyperbolicityCone (esymm ι ℝ k) (fun _ ↦ 1) := fun y hy r hr ↦ by
  have hder := Polynomial.roots_derivative_nonneg_of_splits ((isHyperbolic_esymm hkn).2.2 y) hy
  have hc0 : ((Fintype.card ι - k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Fintype.card ι - k by omega).ne'
  rw [derivative_linePoly_esymm, Polynomial.roots_C_mul _ hc0] at hder; exact hder r hr

/-- Inclusion of open hyperbolicity cones of consecutive elementary symmetric polynomials:
`openHyperbolicityCone (esymm ι ℝ (k + 1)) 1 ⊆ openHyperbolicityCone (esymm ι ℝ k) 1` for
`k + 1 ≤ Fintype.card ι`. -/
theorem openHyperbolicityCone_esymm_subset {ι : Type*} [Fintype ι] {k : ℕ}
    (hkn : k + 1 ≤ Fintype.card ι) :
    openHyperbolicityCone (esymm ι ℝ (k + 1)) (fun _ ↦ 1) ⊆
      openHyperbolicityCone (esymm ι ℝ k) (fun _ ↦ 1) := fun y hy r hr ↦ by
  have hder := Polynomial.roots_derivative_pos_of_splits ((isHyperbolic_esymm hkn).2.2 y) hy
  have hc0 : ((Fintype.card ι - k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Fintype.card ι - k by omega).ne'
  rw [derivative_linePoly_esymm, Polynomial.roots_C_mul _ hc0] at hder; exact hder r hr

/-- At top degree `k = Fintype.card ι`, `hyperbolicityCone (esymm ι ℝ (Fintype.card ι)) 1` equals
the nonnegative orthant `{y | ∀ i, 0 ≤ y i}`. -/
theorem hyperbolicityCone_esymm_card {ι : Type*} [Fintype ι] :
    hyperbolicityCone (esymm ι ℝ (Fintype.card ι)) (fun _ ↦ 1) = {y | ∀ i, 0 ≤ y i} := by
  ext y
  have hprod_ne : (∏ i : ι, (Polynomial.X - Polynomial.C (y i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (y i)
  simp only [mem_hyperbolicityCone_iff, Set.mem_ofPred_eq, linePoly_esymm_card,
    Polynomial.roots_prod _ _ hprod_ne, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
    true_and, Polynomial.roots_X_sub_C, Multiset.mem_singleton]
  exact ⟨fun h i ↦ h (y i) ⟨i, rfl⟩, fun h _ ⟨i, hr⟩ ↦ hr ▸ h i⟩

/-- For `1 ≤ Fintype.card ι`, `hyperbolicityCone (esymm ι ℝ 1) 1` equals the closed half-space
`{y | 0 ≤ ∑ i, y i}`. -/
theorem hyperbolicityCone_esymm_one {ι : Type*} [Fintype ι] (hn : 1 ≤ Fintype.card ι) :
    hyperbolicityCone (esymm ι ℝ 1) (fun _ ↦ 1) = {y | 0 ≤ ∑ i, y i} := by
  ext y; have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
  let u : ℝˣ := Units.mk0 (Fintype.card ι : ℝ) hn_pos.ne'
  have hline : linePoly (esymm ι ℝ 1) (fun _ ↦ 1) y =
      Polynomial.C (u : ℝ) * Polynomial.X - Polynomial.C (∑ i, y i) := by
    rw [linePoly, esymm_one, map_sum]; simp [Finset.sum_sub_distrib, u]
  simp only [mem_hyperbolicityCone_iff, Set.mem_ofPred_eq, hline,
    Polynomial.roots_C_mul_X_sub_C_of_IsUnit _ u, Multiset.mem_singleton, forall_eq]
  change 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, y i ↔ 0 ≤ ∑ i, y i
  exact ⟨fun h ↦ by
      have := mul_nonneg hn_pos.le h
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this,
    fun h ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) h⟩

/-! ### Concrete multivariate witnesses -/

/-- Positive witness: the Lorentz quadratic form `X 0 ^ 2 - X 1 ^ 2` on `Fin 2 → ℝ` is hyperbolic
of degree `2` in direction `![1, 0]`. -/
theorem isHyperbolic_X_zero_sq_sub_X_one_sq :
    IsHyperbolic ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2) 2 ![1, 0] := by
  refine ⟨(isHomogeneous_X_pow (0 : Fin 2) 2).sub (isHomogeneous_X_pow (1 : Fin 2) 2),
    by simp [Matrix.cons_val_zero, Matrix.cons_val_one], fun x ↦ ?_⟩
  have hfac : linePoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2) ![1, 0] x =
      (Polynomial.X - Polynomial.C (x 0 + x 1)) * (Polynomial.X - Polynomial.C (x 0 - x 1)) :=
    Polynomial.funext fun t ↦ by
      rw [eval_linePoly]; simp only [map_sub, map_pow, eval_X, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hfac]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)

/-- Negative witness: the positive-definite quadratic form `X 0 ^ 2 + X 1 ^ 2` on `Fin 2 → ℝ` is
homogeneous of degree `2` and nonzero at `![1, 0]`, yet not hyperbolic in direction `![1, 0]`. -/
theorem not_isHyperbolic_X_zero_sq_add_X_one_sq :
    ¬ IsHyperbolic ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) 2 ![1, 0] := by
  intro hh; have hsp := hh.2.2 ![0, 1]
  have hline : linePoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ![1, 0] ![0, 1] =
      Polynomial.X ^ 2 + 1 := Polynomial.funext fun t ↦ by
    rw [eval_linePoly]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hline] at hsp
  exact Polynomial.not_isPosLeadRealRooted_X_sq_add_one ⟨hsp, by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]; norm_num⟩

end MvPolynomial
