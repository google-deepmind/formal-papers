module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Truncated Powers, Smoothing Cofactors, and Line Syzygy-Freeness

This module develops the analytic and algebraic foundations of bivariate cross-cut splines:
univariate truncated powers `posPow`, the finite-dimensional space `polyFun2 d` of bivariate
polynomial functions on `EuclideanSpace ℝ (Fin 2)`, affine polynomial coordinate changes
`affineAlgEquiv2`, the Wang--Chui--Wang smoothing cofactor theorem across a planar line, and
syzygy-freeness for 2 and 3 concurrent planar lines.

## Main declarations

* `SimplexSpline.posPow`, `SimplexSpline.hasDerivAt_posPow_succ`,
  `SimplexSpline.contDiff_posPow_succ`, and `SimplexSpline.contDiff_mul_posPow_affine`:
  univariate truncated powers `(t)_+^k`, their explicit derivatives, and global `C^r` smoothness
  of `x ↦ p x * posPow (r + 1) (ℓ x)`.
* `SimplexSpline.polyEval2`, `SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open`,
  `SimplexSpline.polyEval2_injective`, `SimplexSpline.polyFun2`, `SimplexSpline.polyEval2Equiv`,
  `SimplexSpline.finrank_polyFun2`, and `SimplexSpline.contDiff_of_mem_polyFun2`: bivariate
  polynomial evaluation, the bivariate identity theorem on nonempty open sets, and exact dimension
  `(d + 2).choose 2`.
* `SimplexSpline.affineToMvPoly`, `SimplexSpline.euclidean2_basis_expand`,
  `SimplexSpline.affineToMvPoly_ne_zero`, `SimplexSpline.affineAlgEquiv2`,
  `SimplexSpline.eval_affineAlgEquiv2`, `SimplexSpline.totalDegree_affineAlgEquiv2`,
  `SimplexSpline.translate_affineToMvPoly`, and `SimplexSpline.totalDegree_mul_affineToMvPoly_pow`:
  polynomial representation of planar affine functionals and degree-preserving affine coordinate
  changes on `MvPolynomial (Fin 2) ℝ`.
* `SimplexSpline.dvd_pow_of_contDiffOn_piecewise_line`,
  `SimplexSpline.eq_zero_of_contDiffOn_piecewise_line_of_le`, and
  `SimplexSpline.existsUnique_cofactor_of_contDiffOn_piecewise_line`: the Wang--Chui--Wang
  smoothing cofactor theorem across a line `ℓ = 0`.
* `SimplexSpline.eq_zero_of_mul_add_one_pow_middle_zero`,
  `SimplexSpline.linearIndependent_pair_iff_det_ne_zero`, `SimplexSpline.syzygy_free_two_lines`,
  `SimplexSpline.syzygy_free_three_lines`, `SimplexSpline.syzygy_free_concurrent_two`, and
  `SimplexSpline.syzygy_free_concurrent_three`: 2-line (`d ≤ 2 * r + 1`) and 3-line
  (`0 < r`, `2 * d ≤ 3 * r + 1`) syzygy-freeness for concurrent planar lines.
* `SimplexSpline.posPow_two_witness`, `SimplexSpline.smoothing_cofactor_witness`, and
  `SimplexSpline.syzygy_two_lines_sharpness_witness`: concrete positive and negative witnesses.

## References

* Xin Li, *On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality
  method*, arXiv:1210.5312 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimplexSpline

open scoped Polynomial

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev Mv2 := MvPolynomial (Fin 2) ℝ

private noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 1

private noncomputable abbrev e1 : E2 := EuclideanSpace.single 1 1

/-! ### 1. Truncated Powers `posPow` and Global `C^r` Smoothness -/

/-- The truncated power `(t)_+^k`, equal to `t ^ k` for `0 ≤ t` and `0` for `t < 0`. -/
noncomputable def posPow (k : ℕ) (t : ℝ) : ℝ := if 0 ≤ t then t ^ k else 0

theorem posPow_def (k : ℕ) (t : ℝ) : posPow k t = if 0 ≤ t then t ^ k else 0 := rfl

@[simp, grind =] theorem posPow_of_nonneg {k : ℕ} {t : ℝ} (ht : 0 ≤ t) : posPow k t = t ^ k := by
  simp [posPow_def, ht]

@[simp, grind =] theorem posPow_of_neg {k : ℕ} {t : ℝ} (ht : t < 0) : posPow k t = 0 := by
  simp [posPow_def, not_le.mpr ht]

@[grind =] theorem posPow_succ_zero (k : ℕ) : posPow (k + 1) 0 = 0 := by
  rw [posPow_of_nonneg le_rfl, zero_pow (Nat.succ_ne_zero k)]

/-- Every truncated power `posPow k t` is nonnegative. -/
theorem posPow_nonneg (k : ℕ) (t : ℝ) : 0 ≤ posPow k t := by
  by_cases ht : 0 ≤ t
  · rw [posPow_of_nonneg ht]; exact pow_nonneg ht k
  · rw [posPow_of_neg (not_le.mp ht)]

/-- For positive exponent `k + 1`, `posPow (k + 1) t = (max t 0) ^ (k + 1)`. -/
@[grind =] theorem posPow_succ_eq_max_pow (k : ℕ) (t : ℝ) :
    posPow (k + 1) t = max t 0 ^ (k + 1) := by
  by_cases ht : 0 ≤ t
  · rw [posPow_of_nonneg ht, max_eq_left ht]
  · rw [posPow_of_neg (not_le.mp ht), max_eq_right (le_of_not_ge ht),
      zero_pow (Nat.succ_ne_zero k)]

/-- Every positive-exponent truncated power `posPow (k + 1)` is continuous on `ℝ`. -/
theorem continuous_posPow_succ (k : ℕ) : Continuous (posPow (k + 1)) := by
  rw [show posPow (k + 1) = fun t ↦ max t 0 ^ (k + 1) from funext (posPow_succ_eq_max_pow k)]
  exact (continuous_id.max continuous_const).pow (k + 1)

/-- For `k : ℕ`, `posPow (k + 2)` has derivative `(k + 2) * posPow (k + 1) t` at every `t`. -/
theorem hasDerivAt_posPow_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (posPow (k + 2)) ((k + 2 : ℝ) * posPow (k + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPow_of_neg ht, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with s hs; exact posPow_of_neg hs)
  · rw [posPow_succ_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (posPow (k + 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      conv_rhs => rw [← posPow_succ_zero k]
      exact (continuous_posPow_succ k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    rw [zero_add, posPow_succ_zero, sub_zero, smul_eq_mul]
    by_cases h0 : 0 ≤ s
    · rw [posPow_of_nonneg h0, posPow_of_nonneg h0, pow_succ' s (k + 1), ← mul_assoc,
        inv_mul_cancel₀ hs, one_mul]
    · rw [posPow_of_neg (not_le.mp h0), posPow_of_neg (not_le.mp h0), mul_zero]
  · rw [posPow_of_nonneg ht.le]
    refine (by simpa [Nat.cast_add, Nat.cast_ofNat] using hasDerivAt_pow (k + 2) t :
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 2)) ((k + 2 : ℝ) * t ^ (k + 1)) t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact posPow_of_nonneg hs.le

/-- **Global `C^r` regularity of truncated powers**: `posPow (r + 1)` is `C^r` on `ℝ`. -/
theorem contDiff_posPow_succ (r : ℕ) : ContDiff ℝ r (posPow (r + 1)) := by
  induction r with
  | zero => exact contDiff_zero.mpr (continuous_posPow_succ 0)
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_posPow_succ r t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (posPow (r + 2)) = fun t ↦ (r + 2 : ℝ) * posPow (r + 1) t from
      funext fun t ↦ (hasDerivAt_posPow_succ r t).deriv]
    exact contDiff_const.mul ih

/-- Every affine functional `ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ` is `C^⊤` smooth. -/
theorem contDiff_affineMap (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) ℓ := by
  rw [show (ℓ : E2 → ℝ) = fun x ↦ ℓ.linear.toContinuousLinearMap x + ℓ 0 from funext fun x ↦ by
    simpa [vadd_eq_add] using ℓ.map_vadd (0 : E2) x]
  exact ℓ.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- Product of a `C^r` function on `ℝ²` with a truncated power `(ℓ x)_+^(r + 1)` is `C^r`. -/
theorem contDiff_mul_posPow_affine {r : ℕ} {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : ContDiff ℝ r p) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ContDiff ℝ r (fun x ↦ p x * posPow (r + 1) (ℓ x)) :=
  hp.mul ((contDiff_posPow_succ r).comp ((contDiff_affineMap ℓ).of_le le_top))

/-! ### 2. Bivariate Polynomial Functions on `EuclideanSpace ℝ (Fin 2)` -/

/-- Evaluation linear map sending `P : MvPolynomial (Fin 2) ℝ` to
`x ↦ MvPolynomial.eval (fun i ↦ x i) P` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polyEval2 : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun P x := MvPolynomial.eval (fun i ↦ x i) P
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp [MvPolynomial.smul_eq_C_mul]

theorem polyEval2_def (P : MvPolynomial (Fin 2) ℝ) :
    polyEval2 P = fun x ↦ MvPolynomial.eval (fun i ↦ x i) P := rfl

@[simp, grind =] theorem polyEval2_apply (P : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : polyEval2 P x = MvPolynomial.eval (fun i ↦ x i) P := rfl

@[grind =] theorem polyEval2_mul (P Q : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : polyEval2 (P * Q) x = polyEval2 P x * polyEval2 Q x := by
  simp [polyEval2_apply]

@[grind =] theorem polyEval2_pow (P : MvPolynomial (Fin 2) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : polyEval2 (P ^ n) x = polyEval2 P x ^ n := by
  simp [polyEval2_apply]

private lemma monomial_fin2_eq (s : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.monomial s c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private noncomputable def toPoly0 : Mv2 →+* (ℝ[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]

private lemma eval_map_toPoly0 (P : Mv2) (u t : ℝ) :
    ((toPoly0 P).map (Polynomial.evalRingHom t)).eval u = MvPolynomial.eval ![u, t] P := by
  have h :
      ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))).comp
        toPoly0 = MvPolynomial.eval ![u, t] := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [toPoly0]) (fun i ↦ ?_)
    fin_cases i <;> simp [toPoly0]
  exact congrArg (fun f : Mv2 →+* ℝ ↦ f P) h

private lemma coeff_toPoly0 (P : Mv2) (k l : ℕ) :
    ((toPoly0 P).coeff k).coeff l = P.coeff (Finsupp.single 0 k + Finsupp.single 1 l) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm := monomial_fin2_eq d c
    rw [hm, map_mul, map_mul, map_pow, map_pow]
    simp only [toPoly0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
    rw [← map_pow, mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk
      simp only [Polynomial.coeff_C_mul_X_pow, ← hm, MvPolynomial.coeff_monomial]
      split_ifs with hl heq heq
      · rfl
      · subst hl; exact (heq (by ext i; fin_cases i <;> simp)).elim
      · exact (hl (by simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) heq)).elim
      · rfl
    · simp only [Polynomial.coeff_zero, ← hm, MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]
      intro h; exact (hk (by simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) h)).elim
  | add p q hp hq => simp [map_add, hp, hq]

/-- **Bivariate polynomial identity theorem**: a polynomial in `MvPolynomial (Fin 2) ℝ` vanishing
on a nonempty open subset of `EuclideanSpace ℝ (Fin 2)` is zero. -/
theorem polyEval2_eq_zero_of_eq_zero_on_nonempty_open {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hne : U.Nonempty) {P : MvPolynomial (Fin 2) ℝ}
    (hzero : ∀ x ∈ U, polyEval2 P x = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hmap0 : ∀ t ∈ Set.Ioo (x₀ 1 - ε / 2) (x₀ 1 + ε / 2),
      (toPoly0 P).map (Polynomial.evalRingHom t) = 0 := fun t ht ↦
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by linarith : x₀ 0 - ε / 2 < x₀ 0 + ε / 2)).mono fun u hu ↦ by
        change ((toPoly0 P).map (Polynomial.evalRingHom t)).eval u = 0; rw [eval_map_toPoly0]
        have hmem : WithLp.toLp 2 ![u, t] ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_two]
          have h0 : |u - x₀ 0| < ε / 2 :=
            abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have h1 : |t - x₀ 1| < ε / 2 :=
            abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [abs_nonneg (u - x₀ 0), abs_nonneg (t - x₀ 1)]
        have hz := hzero (WithLp.toLp 2 ![u, t]) (hball hmem)
        simpa [polyEval2_apply] using hz)
  ext m
  rw [show m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) by ext i; fin_cases i <;> simp,
    ← coeff_toPoly0, show (toPoly0 P).coeff (m 0) = 0 from Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by linarith : x₀ 1 - ε / 2 < x₀ 1 + ε / 2)).mono fun t ht ↦ by
        change ((toPoly0 P).coeff (m 0)).eval t = 0
        simpa [Polynomial.coeff_map] using congrArg (fun q : ℝ[X] ↦ q.coeff (m 0)) (hmap0 t ht))]
  simp

/-- `polyEval2` is injective on `MvPolynomial (Fin 2) ℝ`. -/
theorem polyEval2_injective : Function.Injective polyEval2 := fun P Q h ↦
  sub_eq_zero.mp <| polyEval2_eq_zero_of_eq_zero_on_nonempty_open isOpen_univ Set.univ_nonempty
    fun x _ ↦ by rw [map_sub, Pi.sub_apply, sub_eq_zero]; exact congrFun h x

/-- Submodule of bivariate polynomial functions on `EuclideanSpace ℝ (Fin 2)` of degree `≤ d`. -/
noncomputable def polyFun2 (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d).map polyEval2

theorem polyFun2_def (d : ℕ) :
    polyFun2 d = (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d).map polyEval2 := rfl

@[simp, grind =] theorem mem_polyFun2_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} :
    p ∈ polyFun2 d ↔ ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d, polyEval2 P = p :=
  Submodule.mem_map

/-- Linear equivalence between `MvPolynomial.restrictTotalDegree (Fin 2) ℝ d` and `polyFun2 d`. -/
noncomputable def polyEval2Equiv (d : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ d ≃ₗ[ℝ] polyFun2 d :=
  (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d).equivMapOfInjective polyEval2 polyEval2_injective

theorem polyEval2Equiv_def (d : ℕ) :
    polyEval2Equiv d = (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d).equivMapOfInjective
      polyEval2 polyEval2_injective := rfl

@[simp, grind =] theorem polyEval2Equiv_apply (d : ℕ)
    (P : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    (polyEval2Equiv d P : EuclideanSpace ℝ (Fin 2) → ℝ) = polyEval2 P.val := rfl

/-- `polyFun2 d` is finite-dimensional over `ℝ`. -/
instance instModuleFinitePolyFun2 (d : ℕ) : Module.Finite ℝ (polyFun2 d) :=
  Module.Finite.equiv (polyEval2Equiv d)

/-- Exact dimension `Module.finrank ℝ (polyFun2 d) = (d + 2).choose 2`. -/
theorem finrank_polyFun2 (d : ℕ) : Module.finrank ℝ (polyFun2 d) = (d + 2).choose 2 := by
  rw [← (polyEval2Equiv d).finrank_eq, MvPolynomial.finrank_restrictTotalDegree, add_comm,
    Nat.choose_symm_add]

/-- Every bivariate polynomial function `polyEval2 P` is `C^⊤` smooth. -/
theorem contDiff_polyEval2 (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (polyEval2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show polyEval2 (MvPolynomial.C a) = fun _ ↦ a by ext; simp]; exact contDiff_const
  | add p q hp hq =>
    rw [show polyEval2 (p + q) = fun x ↦ polyEval2 p x + polyEval2 q x by ext; simp]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show polyEval2 (p * MvPolynomial.X i) = fun x ↦ polyEval2 p x *
      (EuclideanSpace.proj (𝕜 := ℝ) i) x by ext; simp]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Every polynomial function `p ∈ polyFun2 d` is `C^⊤` smooth. -/
theorem contDiff_of_mem_polyFun2 {d : ℕ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ polyFun2 d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) p := by
  obtain ⟨P, _, rfl⟩ := mem_polyFun2_iff.mp hp; exact contDiff_polyEval2 P

/-! ### 3. Affine Coordinate Changes and Smoothing Cofactor Theorem Across a Line -/

/-- The bivariate degree-`≤ 1` polynomial representing an affine functional
`ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ`. -/
noncomputable def affineToMvPoly (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (ℓ 0) +
    MvPolynomial.C (ℓ.linear (EuclideanSpace.single 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (ℓ.linear (EuclideanSpace.single 1 1)) * MvPolynomial.X 1

theorem affineToMvPoly_def (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineToMvPoly ℓ = MvPolynomial.C (ℓ 0) +
      MvPolynomial.C (ℓ.linear (EuclideanSpace.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (ℓ.linear (EuclideanSpace.single 1 1)) * MvPolynomial.X 1 := rfl

/-- Standard coordinate basis expansion of a vector `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidean2_basis_expand (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

@[grind =] theorem polyEval2_affineToMvPoly (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : polyEval2 (affineToMvPoly ℓ) x = ℓ x := by
  have hℓ : ℓ x = ℓ.linear x + ℓ 0 := by simpa [vadd_eq_add] using ℓ.map_vadd (0 : E2) x
  rw [polyEval2_apply, affineToMvPoly]; simp only [map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  conv_rhs => rw [hℓ, euclidean2_basis_expand x]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- If an affine functional `ℓ` has nonzero linear part, then `affineToMvPoly ℓ ≠ 0`. -/
theorem affineToMvPoly_ne_zero {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) :
    affineToMvPoly ℓ ≠ 0 := fun h ↦ hℓ <| LinearMap.ext fun x ↦ by
  have hev : ∀ y, ℓ y = 0 := fun y ↦ by
    rw [← polyEval2_affineToMvPoly, h, map_zero, Pi.zero_apply]
  have h0 := ℓ.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x
  simp [hev, vadd_eq_add] at h0; exact h0.symm

private lemma totalDegree_linear_form_le (r₀ r₁ r₂ : ℝ) :
    (MvPolynomial.C r₀ + MvPolynomial.C r₁ * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C r₂ * MvPolynomial.X 1).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))))
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])))

/-- `affineToMvPoly ℓ` has total degree at most `1`. -/
theorem totalDegree_affineToMvPoly_le (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    (affineToMvPoly ℓ).totalDegree ≤ 1 := totalDegree_linear_form_le _ _ _

private lemma linear_ne_zero_sq_add_sq_pos {L : E2 →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    0 < L e0 ^ 2 + L e1 ^ 2 := by
  have hne : L e0 ≠ 0 ∨ L e1 ≠ 0 := by
    by_contra! h; apply hL; ext x
    rw [euclidean2_basis_expand x, map_add, map_smul, map_smul, h.1, h.2]; simp
  rcases hne with h0 | h1 <;> positivity

/-- Invertible affine change-of-variables `ℝ`-algebra automorphism of `MvPolynomial (Fin 2) ℝ`
sending `X 0 ↦ c₀ + a₀₀ X 0 + a₀₁ X 1` and `X 1 ↦ c₁ + a₁₀ X 0 + a₁₁ X 1`. -/
noncomputable def affineAlgEquiv2 (c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ : ℝ)
    (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ := by
  let D := a₀₀ * a₁₁ - a₀₁ * a₁₀
  let fwd : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.C c₀ + MvPolynomial.C a₀₀ * MvPolynomial.X 0 +
        MvPolynomial.C a₀₁ * MvPolynomial.X 1,
      MvPolynomial.C c₁ + MvPolynomial.C a₁₀ * MvPolynomial.X 0 +
        MvPolynomial.C a₁₁ * MvPolynomial.X 1]
  let bwd : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.C (-(a₁₁ * c₀ - a₀₁ * c₁) / D) +
        MvPolynomial.C (a₁₁ / D) * MvPolynomial.X 0 +
        MvPolynomial.C (-a₀₁ / D) * MvPolynomial.X 1,
      MvPolynomial.C (-(-a₁₀ * c₀ + a₀₀ * c₁) / D) +
        MvPolynomial.C (-a₁₀ / D) * MvPolynomial.X 0 +
        MvPolynomial.C (a₀₀ / D) * MvPolynomial.X 1]
  refine AlgEquiv.ofAlgHom (MvPolynomial.aeval fwd) (MvPolynomial.aeval bwd) ?_ ?_ <;>
    (apply MvPolynomial.algHom_ext; intro i; apply MvPolynomial.funext; intro x;
      fin_cases i <;> simp [fwd, bwd] <;> field_simp [D, hdet] <;> ring)

/-- Evaluation formula for `affineAlgEquiv2` at a point `![u, t]`. -/
theorem eval_affineAlgEquiv2 (c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ : ℝ)
    (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) (P : MvPolynomial (Fin 2) ℝ) (u t : ℝ) :
    MvPolynomial.eval ![u, t] (affineAlgEquiv2 c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ hdet P) =
      MvPolynomial.eval ![c₀ + a₀₀ * u + a₀₁ * t, c₁ + a₁₀ * u + a₁₁ * t] P := by
  have h :
      (MvPolynomial.eval ![u, t]).comp
          (affineAlgEquiv2 c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ hdet).toAlgHom.toRingHom =
        MvPolynomial.eval ![c₀ + a₀₀ * u + a₀₁ * t, c₁ + a₁₀ * u + a₁₁ * t] := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [affineAlgEquiv2]) (fun i ↦ ?_)
    fin_cases i <;> simp [affineAlgEquiv2]
  exact congrArg (fun f : Mv2 →+* ℝ ↦ f P) h

/-- Every invertible affine change of variables `affineAlgEquiv2` preserves `totalDegree`. -/
theorem totalDegree_affineAlgEquiv2 (c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ : ℝ)
    (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) (P : MvPolynomial (Fin 2) ℝ) :
    (affineAlgEquiv2 c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ hdet P).totalDegree = P.totalDegree := by
  have hdeg : ∀ (f : Fin 2 → Mv2), (∀ i, (f i).totalDegree ≤ 1) →
      ∀ Q : Mv2, (MvPolynomial.aeval f Q).totalDegree ≤ Q.totalDegree := fun f hf Q ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) Q.totalDegree _).mp
      (MvPolynomial.aeval_mem_restrictTotalDegree Q (fun i _ ↦ hf i)
        ((MvPolynomial.mem_restrictTotalDegree (Fin 2) Q.totalDegree Q).mpr le_rfl))
  refine le_antisymm
    (hdeg _ (fun i ↦ by fin_cases i <;> exact totalDegree_linear_form_le _ _ _) P) ?_
  conv_lhs => rw [← (affineAlgEquiv2 c₀ c₁ a₀₀ a₀₁ a₁₀ a₁₁ hdet).symm_apply_apply P]
  exact hdeg _ (fun i ↦ by fin_cases i <;> exact totalDegree_linear_form_le _ _ _) _

/-- Translating coordinates to a point `v` on the line `ℓ v = 0` sends `affineToMvPoly ℓ` to
the homogeneous linear form `affineToMvPoly ℓ.linear.toAffineMap`. -/
theorem translate_affineToMvPoly {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ℓ v = 0) :
    affineAlgEquiv2 (v 0) (v 1) 1 0 0 1 (by norm_num) (affineToMvPoly ℓ) =
      affineToMvPoly ℓ.linear.toAffineMap := by
  have h0 := polyEval2_affineToMvPoly ℓ v
  rw [hv, polyEval2_apply, affineToMvPoly_def] at h0
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0
  apply MvPolynomial.funext; intro u
  rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly_def,
    affineToMvPoly_def]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero, LinearMap.coe_toAffineMap,
    LinearMap.toAffineMap_linear, map_zero, zero_add]
  linear_combination h0

private lemma coeff_eq_zero_of_contDiffOn_piecewise_zero {r : ℕ} {g : ℝ[X]} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ r (fun u : ℝ ↦ if 0 ≤ u then g.eval u else 0) (Set.Ioo (-δ) δ)) :
    ∀ k ≤ r, g.coeff k = 0 := fun k hk ↦ by
  set h : ℝ → ℝ := fun u ↦ if 0 ≤ u then g.eval u else 0
  have hcontAt : ContinuousAt (iteratedDerivWithin k h (Set.Ioo (-δ) δ)) 0 :=
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      isOpen_Ioo.uniqueDiffOn).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  have hleft : Filter.Tendsto (iteratedDerivWithin k h (Set.Ioo (-δ) δ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -δ < 0)] with u hu
    have heq : h =ᶠ[nhds u] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv; simp [h, not_le.mpr hv.2]
    have huI : u ∈ Set.Ioo (-δ) δ := ⟨hu.1, hu.2.trans hδ⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hf.contDiffAt (isOpen_Ioo.mem_nhds huI)).of_le (by exact_mod_cast hk)) huI,
        heq.iteratedDeriv_eq k, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero])
  have hright : Filter.Tendsto (iteratedDerivWithin k h (Set.Ioo (-δ) δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k.factorial : ℝ) * g.coeff k)) := by
    have hval : (Polynomial.derivative^[k] g).eval 0 = (k.factorial : ℝ) * g.coeff k := by
      simpa [Polynomial.iteratedDeriv] using Polynomial.iteratedDeriv_eval_zero g k
    refine (hval ▸ (Polynomial.derivative^[k] g).differentiable.continuous.continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
    have heq : h =ᶠ[nhds u] fun v ↦ g.eval v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv; simp [h, hv.1.le]
    have huI : u ∈ Set.Ioo (-δ) δ := ⟨by linarith [hu.1], hu.2⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hf.contDiffAt (isOpen_Ioo.mem_nhds huI)).of_le (by exact_mod_cast hk)) huI,
        heq.iteratedDeriv_eq k, Polynomial.iteratedDeriv]
  exact (mul_eq_zero.mp ((tendsto_nhds_unique (hcontAt.tendsto.mono_left nhdsWithin_le_nhds)
    hright).symm.trans (tendsto_nhds_unique (hcontAt.tendsto.mono_left nhdsWithin_le_nhds)
    hleft))).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma X_zero_pow_dvd_of_coeff_eq_zero {r : ℕ} {Q : Mv2}
    (hcoeff : ∀ m : Fin 2 →₀ ℕ, m 0 ≤ r → Q.coeff m = 0) :
    (MvPolynomial.X 0 : Mv2) ^ (r + 1) ∣ Q :=
  ⟨∑ m ∈ Q.support, MvPolynomial.monomial (m - Finsupp.single 0 (r + 1)) (Q.coeff m), by
    rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : r < m 0 := by by_contra! h; exact (MvPolynomial.mem_support_iff.mp hm) (hcoeff m h)
    have hexp : Finsupp.single (0 : Fin 2) (r + 1) + (m - Finsupp.single 0 (r + 1)) = m := by
      ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i <;> simp; omega
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hexp]⟩

private lemma totalDegree_mul_X_zero_pow {R : Mv2} (hR : R ≠ 0) (n : ℕ) :
    (R * (MvPolynomial.X 0 : Mv2) ^ n).totalDegree = R.totalDegree + n := by
  refine le_antisymm ((MvPolynomial.totalDegree_mul _ _).trans <| Nat.add_le_add_left
    ((MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])) _) ?_
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image R.support (fun s ↦ s.sum fun _ e ↦ e)
    (MvPolynomial.support_nonempty.mpr hR)
  have hm_deg : m.sum (fun _ e ↦ e) = R.totalDegree :=
    le_antisymm (MvPolynomial.le_totalDegree hm) (Finset.sup_le fun s hs ↦ hmax s hs)
  have hm' : m + Finsupp.single 0 n ∈ (R * (MvPolynomial.X 0 : Mv2) ^ n).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, mul_comm,
      MvPolynomial.coeff_monomial_mul', one_mul]; simpa using MvPolynomial.mem_support_iff.mp hm
  rw [← show (m + Finsupp.single 0 n).sum (fun _ e ↦ e) = R.totalDegree + n by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hm_deg,
      Finsupp.sum_single_index rfl]]
  exact MvPolynomial.le_totalDegree hm'

private lemma line_coord_det_ne_zero {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) :
    let a := ℓ.linear e0; let b := ℓ.linear e1
    (a / (a ^ 2 + b ^ 2)) * a - (-b) * (b / (a ^ 2 + b ^ 2)) ≠ 0 := by
  intro a b; have hs : a ^ 2 + b ^ 2 ≠ 0 := (linear_ne_zero_sq_add_sq_pos hℓ).ne'
  rw [show (a / (a ^ 2 + b ^ 2)) * a - (-b) * (b / (a ^ 2 + b ^ 2)) =
    (a ^ 2 + b ^ 2) / (a ^ 2 + b ^ 2) by ring, div_self hs]; exact one_ne_zero

private lemma line_coord_affine_eq {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) {x₀ : E2}
    (hx₀ : ℓ x₀ = 0) :
    let a := ℓ.linear e0; let b := ℓ.linear e1
    affineAlgEquiv2 (x₀ 0) (x₀ 1) (a / (a ^ 2 + b ^ 2)) (-b) (b / (a ^ 2 + b ^ 2)) a
      (line_coord_det_ne_zero hℓ) (affineToMvPoly ℓ) = MvPolynomial.X 0 := by
  intro a b; have hs : a ^ 2 + b ^ 2 ≠ 0 := (linear_ne_zero_sq_add_sq_pos hℓ).ne'
  have h0 := polyEval2_affineToMvPoly ℓ x₀
  rw [hx₀, polyEval2_apply, affineToMvPoly] at h0
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0
  apply MvPolynomial.funext; intro v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : a * (a / (a ^ 2 + b ^ 2)) + b * (b / (a ^ 2 + b ^ 2)) = 1 := by field_simp [hs]
  change ℓ 0 + a * (x₀ 0 + a / (a ^ 2 + b ^ 2) * v 0 + -b * v 1) +
    b * (x₀ 1 + b / (a ^ 2 + b ^ 2) * v 0 + a * v 1) = v 0
  linear_combination h0 + v 0 * h2

/-- **Smoothing Cofactor Theorem across a line (Wang / Chui--Wang)**: if a piecewise polynomial
`f x = if 0 ≤ ℓ x then polyEval2 P x else 0` is `C^r` on an open set `U` intersecting the line
`ℓ = 0`, where `ℓ.linear ≠ 0`, then `(affineToMvPoly ℓ) ^ (r + 1)` divides `P`. -/
theorem dvd_pow_of_contDiffOn_piecewise_line {r : ℕ} {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hℓ : ℓ.linear ≠ 0) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hx₀ : ∃ x₀ ∈ U, ℓ x₀ = 0) {P : MvPolynomial (Fin 2) ℝ}
    (hf : ContDiffOn ℝ r (fun x ↦ if 0 ≤ ℓ x then polyEval2 P x else 0) U) :
    (affineToMvPoly ℓ) ^ (r + 1) ∣ P := by
  obtain ⟨x₀, hx₀U, hx₀0⟩ := hx₀
  let a := ℓ.linear e0; let b := ℓ.linear e1; let s := a ^ 2 + b ^ 2
  let e := affineAlgEquiv2 (x₀ 0) (x₀ 1) (a / s) (-b) (b / s) a (line_coord_det_ne_zero hℓ)
  let φ : ℝ → ℝ → E2 :=
    fun u t ↦ x₀ + u • WithLp.toLp 2 ![a / s, b / s] + t • WithLp.toLp 2 ![-b, a]
  have hlin_eq : e (affineToMvPoly ℓ) = MvPolynomial.X 0 := line_coord_affine_eq hℓ hx₀0
  have heval : ∀ (Q : Mv2) (u t : ℝ), MvPolynomial.eval ![u, t] (e Q) = polyEval2 Q (φ u t) :=
    fun Q u t ↦ by
      rw [eval_affineAlgEquiv2, polyEval2_apply]
      refine congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun i ↦ ?_)
      fin_cases i <;> simp [φ] <;> ring
  have hℓφ : ∀ u t : ℝ, ℓ (φ u t) = u := fun u t ↦ by
    rw [← polyEval2_affineToMvPoly, ← heval, hlin_eq]; simp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const) : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (0, 0) (by simpa [φ] using hx₀U)
  have hQ_dvd : (MvPolynomial.X 0 : Mv2) ^ (r + 1) ∣ e P := by
    apply X_zero_pow_dvd_of_coeff_eq_zero; intro m hm
    rw [show m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) by ext i; fin_cases i <;> simp,
      ← coeff_toPoly0, show (toPoly0 (e P)).coeff (m 0) = 0 from
      Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.Ioo_infinite (by linarith : -δ < δ)).mono fun t ht ↦ by
          change ((toPoly0 (e P)).coeff (m 0)).eval t = 0
          have hφt : ContDiff ℝ r (fun u : ℝ ↦ φ u t) :=
            (contDiff_const.add (contDiff_id.smul contDiff_const)).add contDiff_const
          have hgt : ContDiffOn ℝ r (fun u ↦ if 0 ≤ u then
              ((toPoly0 (e P)).map (Polynomial.evalRingHom t)).eval u else 0) (Set.Ioo (-δ) δ) :=
            (hf.comp hφt.contDiffOn fun u hu ↦ @hball (u, t) (by
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by simpa [Real.dist_eq, abs_lt] using hu,
                by simpa [Real.dist_eq, abs_lt] using ht⟩)).congr fun u _ ↦ by
              dsimp only [Function.comp_apply]; rw [hℓφ u t, ← heval P u t, ← eval_map_toPoly0]
          simpa [Polynomial.coeff_map] using
            coeff_eq_zero_of_contDiffOn_piecewise_zero hδ hgt (m 0) hm), Polynomial.coeff_zero]
  rw [← hlin_eq, ← map_pow] at hQ_dvd; obtain ⟨Q, hQ⟩ := hQ_dvd
  exact ⟨e.symm Q, e.injective (by rw [map_mul, e.apply_symm_apply, hQ])⟩

/-- Multiplying a nonzero bivariate polynomial `Q` by `(affineToMvPoly ℓ) ^ n` raises `totalDegree`
by exactly `n` whenever `ℓ.linear ≠ 0` and `ℓ` vanishes at some point `x₀`. -/
theorem totalDegree_mul_affineToMvPoly_pow {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hℓ : ℓ.linear ≠ 0) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ℓ x₀ = 0)
    {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q ≠ 0) (n : ℕ) :
    (Q * (affineToMvPoly ℓ) ^ n).totalDegree = Q.totalDegree + n := by
  let a := ℓ.linear e0; let b := ℓ.linear e1
  let e := affineAlgEquiv2 (x₀ 0) (x₀ 1) (a / (a ^ 2 + b ^ 2)) (-b) (b / (a ^ 2 + b ^ 2)) a
    (line_coord_det_ne_zero hℓ)
  rw [← totalDegree_affineAlgEquiv2 _ _ _ _ _ _ (line_coord_det_ne_zero hℓ)
        (Q * (affineToMvPoly ℓ) ^ n), map_mul, map_pow, line_coord_affine_eq hℓ hx₀,
    totalDegree_mul_X_zero_pow (fun h ↦ hQ (e.injective (by simpa using h))),
    totalDegree_affineAlgEquiv2]

/-- If `f x = if 0 ≤ ℓ x then polyEval2 P x else 0` is `C^r` on an open set `U` crossing `ℓ = 0`,
with `P` of total degree `≤ d ≤ r`, then `P = 0`. -/
theorem eq_zero_of_contDiffOn_piecewise_line_of_le {d r : ℕ} (hdr : d ≤ r)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hx₀ : ∃ x₀ ∈ U, ℓ x₀ = 0)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hf : ContDiffOn ℝ r (fun x ↦ if 0 ≤ ℓ x then polyEval2 P x else 0) U) : P = 0 := by
  obtain ⟨x₀, hx₀U, hx₀0⟩ := hx₀
  obtain ⟨Q, hQ⟩ := dvd_pow_of_contDiffOn_piecewise_line hℓ hU ⟨x₀, hx₀U, hx₀0⟩ hf
  by_contra hP0
  have hdeg : P.totalDegree = Q.totalDegree + (r + 1) := by
    rw [hQ, mul_comm, totalDegree_mul_affineToMvPoly_pow hℓ hx₀0 (fun h ↦ hP0 (by simp [hQ, h]))]
  have := (MvPolynomial.mem_restrictTotalDegree (Fin 2) d P).mp hP; omega

/-- **Unique smoothing cofactor**: for `r < d`, if `f x = if 0 ≤ ℓ x then polyEval2 P x else 0`
is `C^r` on an open set `U` crossing `ℓ = 0` (`ℓ.linear ≠ 0`) with `P` of degree `≤ d`, then there
exists a unique `Q` of total degree `≤ d - r - 1` such that `P = Q * (affineToMvPoly ℓ) ^ (r + 1)`
and `f x = polyEval2 Q x * posPow (r + 1) (ℓ x)` everywhere. -/
theorem existsUnique_cofactor_of_contDiffOn_piecewise_line {d r : ℕ} (hdr : r < d)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hx₀ : ∃ x₀ ∈ U, ℓ x₀ = 0)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hf : ContDiffOn ℝ r (fun x ↦ if 0 ≤ ℓ x then polyEval2 P x else 0) U) :
    ∃! Q : MvPolynomial (Fin 2) ℝ,
      Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1) ∧
      P = Q * (affineToMvPoly ℓ) ^ (r + 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (if 0 ≤ ℓ x then polyEval2 P x else 0) = polyEval2 Q x * posPow (r + 1) (ℓ x) := by
  obtain ⟨x₀, hx₀U, hx₀0⟩ := hx₀
  obtain ⟨Q, hQ⟩ := dvd_pow_of_contDiffOn_piecewise_line hℓ hU ⟨x₀, hx₀U, hx₀0⟩ hf
  have hℓ_ne : (affineToMvPoly ℓ) ^ (r + 1) ≠ 0 := fun h ↦ by
    have := totalDegree_mul_affineToMvPoly_pow hℓ hx₀0 (one_ne_zero (α := Mv2)) (r + 1)
    rw [one_mul, h, MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one] at this; omega
  have hQmem : Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1) := by
    rw [MvPolynomial.mem_restrictTotalDegree]; by_cases hQ0 : Q = 0; · simp [hQ0]
    · have : P.totalDegree = Q.totalDegree + (r + 1) := by
        rw [hQ, mul_comm, totalDegree_mul_affineToMvPoly_pow hℓ hx₀0 hQ0]
      have := (MvPolynomial.mem_restrictTotalDegree (Fin 2) d P).mp hP; omega
  refine ⟨Q, ⟨hQmem, by rw [hQ, mul_comm], fun x ↦ ?_⟩, fun Q' ⟨_, hQ', _⟩ ↦
    mul_right_cancel₀ hℓ_ne (hQ'.symm.trans (by rw [hQ, mul_comm]))⟩
  by_cases hx : 0 ≤ ℓ x
  · simp only [hx, ↓reduceIte, posPow_of_nonneg hx, hQ, polyEval2_mul, polyEval2_pow,
      polyEval2_affineToMvPoly, mul_comm]
  · simp only [hx, ↓reduceIte, posPow_of_neg (not_le.mp hx), mul_zero]

/-! ### 4. Syzygy-Freeness for 2 and 3 Concurrent Lines -/

private lemma pow_dvd_iterate_derivative {q f : ℝ[X]} {n m : ℕ} (h : q ^ n ∣ f) :
    q ^ (n - m) ∣ Polynomial.derivative^[m] f := by
  induction m generalizing f n with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply']; obtain ⟨R, hR⟩ := ih h
    cases hnm : n - m with
    | zero => rw [Nat.sub_succ, hnm, Nat.pred_zero, pow_zero]; exact one_dvd _
    | succ k =>
      rw [Nat.sub_succ, hnm, Nat.pred_succ]; rw [hnm] at hR
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
      exact ⟨((k + 1 : ℕ) : ℝ[X]) * Polynomial.derivative q * R + q * Polynomial.derivative R, by
        simp only [Polynomial.C_eq_natCast, Nat.add_sub_cancel]; ring⟩

/-- **Univariate middle-coefficient syzygy-freeness lemma**: if `g : ℝ[X]` has `g.natDegree ≤ p`,
`2 * p < r`, and `(g * (X + 1) ^ (r + 1)).coeff j = 0` for all `p < j ≤ r`, then `g = 0`. -/
theorem eq_zero_of_mul_add_one_pow_middle_zero {p r : ℕ} {g : ℝ[X]}
    (hg : g.natDegree ≤ p) (hpr : 2 * p < r)
    (hmid : ∀ j : ℕ, p < j → j ≤ r → (g * (Polynomial.X + 1) ^ (r + 1)).coeff j = 0) :
    g = 0 := by
  by_contra hg0
  set h : ℝ[X] := g * (Polynomial.X + 1) ^ (r + 1)
  set D : ℝ[X] := Polynomial.derivative^[p + 1] h
  have hX1e : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  have hX1 : ((Polynomial.X + 1 : ℝ[X]) ^ (r + 1)) ≠ 0 :=
    pow_ne_zero (r + 1) (hX1e ▸ Polynomial.X_add_C_ne_zero 1)
  have hh0 : h ≠ 0 := mul_ne_zero hg0 hX1
  have hdegX1 : ((Polynomial.X + 1 : ℝ[X]) ^ (r + 1)).natDegree = r + 1 := by
    rw [Polynomial.natDegree_pow, hX1e, Polynomial.natDegree_X_add_C, mul_one]
  have hhdeg : h.natDegree ≤ p + (r + 1) := by rw [Polynomial.natDegree_mul hg0 hX1, hdegX1]; omega
  have hXdvd : Polynomial.X ^ (r - p) ∣ D := Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ by
    rw [Polynomial.coeff_iterate_derivative, hmid (k + (p + 1)) (by omega) (by omega), smul_zero]
  have hX1dvd : (Polynomial.X + 1) ^ (r - p) ∣ D := by
    simpa [D, h, Nat.add_sub_add_right] using
      pow_dvd_iterate_derivative (q := Polynomial.X + 1) (n := r + 1) (m := p + 1)
        (dvd_mul_left _ g)
  have hcop : IsCoprime (Polynomial.X : ℝ[X]) (Polynomial.X + 1) := ⟨-1, 1, by ring⟩
  have hDdeg : D.natDegree ≤ r := by
    have hle : ∀ (m : ℕ) (f : ℝ[X]),
        (Polynomial.derivative^[m] f).natDegree ≤ f.natDegree - m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        intro f; rw [Function.iterate_succ_apply']
        have := Polynomial.natDegree_derivative_le (Polynomial.derivative^[m] f)
        have := ih f; omega
    exact (hle (p + 1) h).trans (by omega)
  have hD0 : D = 0 := by
    by_contra hDne
    have hle := Polynomial.natDegree_le_of_dvd (hcop.pow_left.pow_right.mul_dvd hXdvd hX1dvd) hDne
    have hpd : ((Polynomial.X : ℝ[X]) ^ (r - p) * (Polynomial.X + 1) ^ (r - p)).natDegree =
        2 * (r - p) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
          (pow_ne_zero _ (hX1e ▸ Polynomial.X_add_C_ne_zero 1)), Polynomial.natDegree_X_pow,
        Polynomial.natDegree_pow, hX1e, Polynomial.natDegree_X_add_C, mul_one]; omega
    omega
  have hdeg_le : h.natDegree ≤ p := by
    by_contra! hgt
    have hc : D.coeff (h.natDegree - (p + 1)) = 0 := by rw [hD0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega), nsmul_eq_mul] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hh0) ((mul_eq_zero.mp hc).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'))
  have := Polynomial.natDegree_le_of_dvd
    (show (Polynomial.X + 1) ^ (r + 1) ∣ h from dvd_mul_left _ g) hh0
  omega

/-- Two planar linear functionals `L₁, L₂` are linearly independent iff their `2 × 2` determinant
on the standard basis `EuclideanSpace.single 0 1`, `EuclideanSpace.single 1 1` is nonzero. -/
theorem linearIndependent_pair_iff_det_ne_zero
    (L₁ L₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
    LinearIndependent ℝ ![L₁, L₂] ↔
      L₁ (EuclideanSpace.single 0 1) * L₂ (EuclideanSpace.single 1 1) -
        L₁ (EuclideanSpace.single 1 1) * L₂ (EuclideanSpace.single 0 1) ≠ 0 := by
  let a₁ := L₁ e0; let b₁ := L₁ e1; let a₂ := L₂ e0; let b₂ := L₂ e1
  rw [Fintype.linearIndependent_iff]; constructor
  · intro hli hdet; by_cases h2 : a₂ = 0 ∧ b₂ = 0
    · exact one_ne_zero (hli ![0, 1] (by
        ext x; rw [Fin.sum_univ_two, euclidean2_basis_expand x]; simp [a₂, b₂, h2.1, h2.2]) 1)
    · have hc : ∀ c₁ c₂ : ℝ, c₁ * a₁ + c₂ * a₂ = 0 → c₁ * b₁ + c₂ * b₂ = 0 → c₁ = 0 :=
        fun c₁ c₂ h0 h1 ↦ hli ![c₁, c₂] (by
          ext x; rw [Fin.sum_univ_two, euclidean2_basis_expand x]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
            LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, LinearMap.zero_apply]
          linear_combination x 0 * h0 + x 1 * h1) 0
      exact h2 ⟨hc a₂ (-a₁) (by ring) (by linear_combination -hdet),
        hc b₂ (-b₁) (by linear_combination hdet) (by ring)⟩
  · intro hdet g hg i
    have h0 := congrArg (fun f : E2 →ₗ[ℝ] ℝ ↦ f e0) hg
    have h1 := congrArg (fun f : E2 →ₗ[ℝ] ℝ ↦ f e1) hg
    rw [Fin.sum_univ_two] at h0 h1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i
    · exact (mul_eq_zero.mp (show (a₁ * b₂ - b₁ * a₂) * g 0 = 0 by
        linear_combination b₂ * h0 - a₂ * h1)).resolve_left hdet
    · exact (mul_eq_zero.mp (show (a₁ * b₂ - b₁ * a₂) * g 1 = 0 by
        linear_combination -b₁ * h0 + a₁ * h1)).resolve_left hdet

/-- **2-line syzygy-freeness**: if `L₁, L₂` are linearly independent planar linear forms,
`d ≤ 2 * r + 1`, and `q₁ * L₁ ^ (r + 1) + q₂ * L₂ ^ (r + 1) = 0` with `deg q₁ ≤ d - r - 1`,
then `q₁ = 0` and `q₂ = 0`. -/
theorem syzygy_free_two_lines {d r : ℕ} (hbound : d ≤ 2 * r + 1)
    {L₁ L₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} (hli : LinearIndependent ℝ ![L₁, L₂])
    {q₁ q₂ : MvPolynomial (Fin 2) ℝ}
    (hq₁ : q₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hsum : q₁ * affineToMvPoly L₁.toAffineMap ^ (r + 1) +
      q₂ * affineToMvPoly L₂.toAffineMap ^ (r + 1) = 0) :
    q₁ = 0 ∧ q₂ = 0 := by
  let a₁ := L₁ e0; let b₁ := L₁ e1; let a₂ := L₂ e0; let b₂ := L₂ e1; let D := a₁ * b₂ - b₁ * a₂
  have hD : D ≠ 0 := (linearIndependent_pair_iff_det_ne_zero L₁ L₂).mp hli
  have hdet : (b₂ / D) * (a₁ / D) - (-b₁ / D) * (-a₂ / D) ≠ 0 := by
    rw [show (b₂ / D) * (a₁ / D) - (-b₁ / D) * (-a₂ / D) = D⁻¹ by field_simp [D, hD]; ring]
    exact inv_ne_zero hD
  let e := affineAlgEquiv2 0 0 (b₂ / D) (-b₁ / D) (-a₂ / D) (a₁ / D) hdet
  have heL1 : e (affineToMvPoly L₁.toAffineMap) = MvPolynomial.X 0 := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, map_zero,
      zero_add]
    field_simp [D, hD]; ring
  have heL2 : e (affineToMvPoly L₂.toAffineMap) = MvPolynomial.X 1 := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, map_zero,
      zero_add]
    field_simp [D, hD]; ring
  have hsum' : e q₁ * MvPolynomial.X 0 ^ (r + 1) + e q₂ * MvPolynomial.X 1 ^ (r + 1) = 0 := by
    simpa [map_add, map_mul, map_pow, map_zero, heL1, heL2] using congrArg e hsum
  have hdeg1 : (e q₁).totalDegree ≤ r := by
    rw [totalDegree_affineAlgEquiv2]
    exact ((MvPolynomial.mem_restrictTotalDegree (Fin 2) _ _).mp hq₁).trans (by omega)
  have hQ1 : e q₁ = 0 := by
    ext m; simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hm1 : m 1 ≤ r
    · have h0 := congrArg (fun f : Mv2 ↦ f.coeff (m + Finsupp.single 0 (r + 1))) hsum'
      simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
        AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply] at h0
      have hc1 : (e q₁ * MvPolynomial.X 0 ^ (r + 1)).coeff (m + Finsupp.single 0 (r + 1)) =
          (e q₁).coeff m := by
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        simp
      have hc2 : (e q₂ * MvPolynomial.X 1 ^ (r + 1)).coeff (m + Finsupp.single 0 (r + 1)) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul',
          ite_eq_right_iff]; intro hle; have := hle 1; simp at this; omega
      rw [hc1, hc2, add_zero] at h0; exact h0
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have : m 1 ≤ ∑ i ∈ m.support, m i := if h1 : (1 : Fin 2) ∈ m.support then
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1
        else by simp [Finsupp.notMem_support_iff.mp h1]
      omega
  have hQ2 : e q₂ = 0 := by
    rw [hQ1, zero_mul, zero_add] at hsum'
    exact (mul_eq_zero.mp hsum').resolve_right
      (pow_ne_zero (r + 1) (MvPolynomial.X_ne_zero (R := ℝ) (1 : Fin 2)))
  exact ⟨e.injective (by simpa using hQ1), e.injective (by simpa using hQ2)⟩

private lemma homogeneousComponent_mul_homogeneous {f g : Mv2} {k m : ℕ} (hg : g.IsHomogeneous m) :
    MvPolynomial.homogeneousComponent (k + m) (f * g) =
      MvPolynomial.homogeneousComponent k f * g := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdeg2 : ∀ p : Fin 2 →₀ ℕ, g.coeff p ≠ 0 → p.degree = m := fun p hp ↦ by
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hg (by simpa using hp)
  split_ifs with hs
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hgp : g.coeff p.2 = 0; · simp [hgp]
    · have hp1 : p.1.degree = k := by
        have := congrArg Finsupp.degree hp; rw [map_add, hdeg2 p.2 hgp, hs] at this; omega
      simp [hp1]
  · symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hp1 : p.1.degree = k
    · by_cases hgp : g.coeff p.2 = 0; · simp [hgp]
      · exact (hs (by rw [← hp, map_add, hp1, hdeg2 p.2 hgp])).elim
    · simp [hp1]

/-- **3-line syzygy-freeness**: if `L₁, L₂, L₃` are pairwise linearly independent planar linear
forms, `0 < r`, `2 * d ≤ 3 * r + 1`, and `q₁ * L₁ ^ (r + 1) + q₂ * L₂ ^ (r + 1) +
q₃ * L₃ ^ (r + 1) = 0` with `deg q₁, deg q₃ ≤ d - r - 1`, then `q₁ = q₂ = q₃ = 0`. -/
theorem syzygy_free_three_lines {d r : ℕ} (hr : 0 < r) (hbound : 2 * d ≤ 3 * r + 1)
    {L₁ L₂ L₃ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (h₁₂ : LinearIndependent ℝ ![L₁, L₂]) (h₁₃ : LinearIndependent ℝ ![L₁, L₃])
    (h₂₃ : LinearIndependent ℝ ![L₂, L₃])
    {q₁ q₂ q₃ : MvPolynomial (Fin 2) ℝ}
    (hq₁ : q₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hq₃ : q₃ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hsum : q₁ * affineToMvPoly L₁.toAffineMap ^ (r + 1) +
      q₂ * affineToMvPoly L₂.toAffineMap ^ (r + 1) +
      q₃ * affineToMvPoly L₃.toAffineMap ^ (r + 1) = 0) :
    q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 := by
  let a₁ := L₁ e0; let b₁ := L₁ e1; let a₂ := L₂ e0; let b₂ := L₂ e1
  let a₃ := L₃ e0; let b₃ := L₃ e1; let D := a₁ * b₂ - b₁ * a₂
  have hD : D ≠ 0 := (linearIndependent_pair_iff_det_ne_zero L₁ L₂).mp h₁₂
  let α := (a₃ * b₂ - b₃ * a₂) / D; let β := (a₁ * b₃ - b₁ * a₃) / D
  have hα : α ≠ 0 := div_ne_zero (fun h ↦ (linearIndependent_pair_iff_det_ne_zero L₂ L₃).mp h₂₃
    (by linear_combination -h)) hD
  have hβ : β ≠ 0 := div_ne_zero ((linearIndependent_pair_iff_det_ne_zero L₁ L₃).mp h₁₃) hD
  have hdet : (b₂ / (α * D)) * (a₁ / (β * D)) - (-b₁ / (β * D)) * (-a₂ / (α * D)) ≠ 0 := by
    rw [show (b₂ / (α * D)) * (a₁ / (β * D)) - (-b₁ / (β * D)) * (-a₂ / (α * D)) =
      (α * β * D)⁻¹ by field_simp [D, hD, hα, hβ]; ring]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hD)
  let e := affineAlgEquiv2 0 0 (b₂ / (α * D)) (-b₁ / (β * D)) (-a₂ / (α * D)) (a₁ / (β * D)) hdet
  have heL1 : e (affineToMvPoly L₁.toAffineMap) = MvPolynomial.C α⁻¹ * MvPolynomial.X 0 := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, map_zero,
      zero_add]
    field_simp [D, hD, hα, hβ]; ring
  have heL2 : e (affineToMvPoly L₂.toAffineMap) = MvPolynomial.C β⁻¹ * MvPolynomial.X 1 := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, map_zero,
      zero_add]
    field_simp [D, hD, hα, hβ]; ring
  have heL3 : e (affineToMvPoly L₃.toAffineMap) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, eval_affineAlgEquiv2, affineToMvPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, map_zero,
      zero_add]
    have hα' : a₃ * b₂ - b₃ * a₂ = α * D := (div_mul_cancel₀ _ hD).symm
    have hβ' : a₁ * b₃ - b₁ * a₃ = β * D := (div_mul_cancel₀ _ hD).symm
    change a₃ * (b₂ / (α * D) * v 0 + -b₁ / (β * D) * v 1) +
      b₃ * (-a₂ / (α * D) * v 0 + a₁ / (β * D) * v 1) = v 0 + v 1
    field_simp [D, hD, hα, hβ]; linear_combination v 0 * β * hα' + v 1 * α * hβ'
  set p := d - r - 1; have hpr : 2 * p < r := by omega
  let Q₁ := e q₁ * MvPolynomial.C (α⁻¹ ^ (r + 1))
  let Q₂ := e q₂ * MvPolynomial.C (β⁻¹ ^ (r + 1)); let Q₃ := e q₃
  have hQsum : Q₁ * MvPolynomial.X 0 ^ (r + 1) + Q₂ * MvPolynomial.X 1 ^ (r + 1) +
      Q₃ * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r + 1) = 0 := by
    have h := congrArg e hsum
    rw [map_zero, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      heL1, heL2, heL3, mul_pow, mul_pow, ← map_pow, ← map_pow] at h
    linear_combination h
  have hQ₃_deg : Q₃.totalDegree ≤ p := by
    rw [totalDegree_affineAlgEquiv2]
    exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) p _).mp hq₃
  let ev1 : Mv2 →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval ![Polynomial.X, 1]
  have hev1_mon : ∀ s c, ev1 (MvPolynomial.monomial s c) =
      Polynomial.C c * Polynomial.X ^ (s 0) := fun s c ↦ by
    rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow]; simp [ev1, Polynomial.algebraMap_eq]
  have hdeg_s : ∀ (H : Mv2) k, H.IsHomogeneous k → ∀ s, H.coeff s ≠ 0 → s 0 + s 1 = k :=
    fun H k hH s hs ↦ by
      have : s.degree = k := by
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hH hs
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
  have hev1_deg : ∀ (H : Mv2) k, H.IsHomogeneous k → (ev1 H).natDegree ≤ k := fun H k hH ↦ by
    rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hev1_mon]
    have := hdeg_s H k hH s (MvPolynomial.mem_support_iff.mp hs)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hev1_inj : ∀ (H : Mv2) k, H.IsHomogeneous k → ev1 H = 0 → H = 0 := fun H k hH hev ↦ by
    ext s; simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hs : s 0 + s 1 = k
    · have hcoeff : (ev1 H).coeff (s 0) = H.coeff s := by
        conv_lhs => rw [H.as_sum, map_sum]
        rw [show (∑ x ∈ H.support, ev1 ((MvPolynomial.monomial x) (H.coeff x))).coeff (s 0) =
            ∑ x ∈ H.support, (ev1 ((MvPolynomial.monomial x) (H.coeff x))).coeff (s 0) from
              map_sum (Polynomial.lcoeff ℝ (s 0)) _ _, Finset.sum_eq_single s]
        · rw [hev1_mon, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · intro t ht hts; have := hdeg_s H k hH t (MvPolynomial.mem_support_iff.mp ht)
          have ht0 : t 0 ≠ s 0 := fun h0 ↦ hts (by
            ext i; fin_cases i; · exact h0
            · change t 1 = s 1; omega)
          rw [hev1_mon, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr fun h ↦ (ht0 h.symm).elim]
        · intro hns; simp [MvPolynomial.notMem_support_iff.mp hns]
      rw [← hcoeff, hev, Polynomial.coeff_zero]
    · by_contra hne; exact hs (hdeg_s H k hH s hne)
  have hQ3_zero : Q₃ = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent Q₃]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ p := by rw [Finset.mem_range] at hk; omega
    have hcomp := congrArg (MvPolynomial.homogeneousComponent (k + (r + 1))) hQsum
    rw [map_zero, map_add, map_add,
      homogeneousComponent_mul_homogeneous (by simpa using
        (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow (r + 1)),
      homogeneousComponent_mul_homogeneous (by simpa using
        (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow (r + 1)),
      homogeneousComponent_mul_homogeneous (by simpa using
        ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).add
          (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))).pow (r + 1))] at hcomp
    have hev_eq := congrArg ev1 hcomp
    simp only [map_zero, map_add, map_mul, map_pow, ev1, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at hev_eq
    refine hev1_inj _ k (MvPolynomial.homogeneousComponent_isHomogeneous k Q₃) <|
      eq_zero_of_mul_add_one_pow_middle_zero (p := p)
        ((hev1_deg _ k (MvPolynomial.homogeneousComponent_isHomogeneous k Q₃)).trans hk_le)
        hpr fun j hj1 hj2 ↦ ?_
    rw [eq_neg_of_add_eq_zero_right hev_eq, Polynomial.coeff_neg, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ by omega,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (((hev1_deg _ k (MvPolynomial.homogeneousComponent_isHomogeneous k Q₂)).trans
          hk_le).trans_lt hj1)]
    simp
  have hq30 : q₃ = 0 := e.injective (by simpa [Q₃] using hQ3_zero)
  rw [hq30, zero_mul, add_zero] at hsum
  have ⟨hq10, hq20⟩ := syzygy_free_two_lines (by omega) h₁₂ hq₁ hsum
  exact ⟨hq10, hq20, hq30⟩

/-- **Affine 2-line syzygy-freeness**: for two affine lines `ℓ₁, ℓ₂` concurrent at `v` with
linearly independent linear parts, `d ≤ 2 * r + 1`, and `deg q₁ ≤ d - r - 1`, any syzygy
`q₁ * (affineToMvPoly ℓ₁) ^ (r + 1) + q₂ * (affineToMvPoly ℓ₂) ^ (r + 1) = 0` is trivial. -/
theorem syzygy_free_concurrent_two {d r : ℕ} (hbound : d ≤ 2 * r + 1)
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hli : LinearIndependent ℝ ![ℓ₁.linear, ℓ₂.linear])
    {v : EuclideanSpace ℝ (Fin 2)} (hv₁ : ℓ₁ v = 0) (hv₂ : ℓ₂ v = 0)
    {q₁ q₂ : MvPolynomial (Fin 2) ℝ}
    (hq₁ : q₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hsum : q₁ * affineToMvPoly ℓ₁ ^ (r + 1) + q₂ * affineToMvPoly ℓ₂ ^ (r + 1) = 0) :
    q₁ = 0 ∧ q₂ = 0 := by
  let T := affineAlgEquiv2 (v 0) (v 1) 1 0 0 1 (by norm_num)
  have hT := congrArg T hsum
  rw [map_zero, map_add, map_mul, map_mul, map_pow, map_pow, translate_affineToMvPoly hv₁,
    translate_affineToMvPoly hv₂] at hT
  have ⟨h1, h2⟩ := syzygy_free_two_lines hbound hli (by
    rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_affineAlgEquiv2]
    exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) _ _).mp hq₁) hT
  exact ⟨T.injective (by simpa using h1), T.injective (by simpa using h2)⟩

/-- **Affine 3-line syzygy-freeness**: for three affine lines `ℓ₁, ℓ₂, ℓ₃` concurrent at `v` with
pairwise linearly independent linear parts, `0 < r`, `2 * d ≤ 3 * r + 1`, and
`deg q₁, deg q₃ ≤ d - r - 1`, any syzygy `∑ᵢ qᵢ * (affineToMvPoly ℓᵢ) ^ (r + 1) = 0` is trivial. -/
theorem syzygy_free_concurrent_three {d r : ℕ} (hr : 0 < r) (hbound : 2 * d ≤ 3 * r + 1)
    {ℓ₁ ℓ₂ ℓ₃ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h₁₂ : LinearIndependent ℝ ![ℓ₁.linear, ℓ₂.linear])
    (h₁₃ : LinearIndependent ℝ ![ℓ₁.linear, ℓ₃.linear])
    (h₂₃ : LinearIndependent ℝ ![ℓ₂.linear, ℓ₃.linear])
    {v : EuclideanSpace ℝ (Fin 2)} (hv₁ : ℓ₁ v = 0) (hv₂ : ℓ₂ v = 0) (hv₃ : ℓ₃ v = 0)
    {q₁ q₂ q₃ : MvPolynomial (Fin 2) ℝ}
    (hq₁ : q₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hq₃ : q₃ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1))
    (hsum : q₁ * affineToMvPoly ℓ₁ ^ (r + 1) + q₂ * affineToMvPoly ℓ₂ ^ (r + 1) +
      q₃ * affineToMvPoly ℓ₃ ^ (r + 1) = 0) :
    q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 := by
  let T := affineAlgEquiv2 (v 0) (v 1) 1 0 0 1 (by norm_num)
  have hT := congrArg T hsum
  rw [map_zero, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    translate_affineToMvPoly hv₁, translate_affineToMvPoly hv₂, translate_affineToMvPoly hv₃] at hT
  have hdeg : ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1),
      T q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1) := fun q hq ↦ by
    rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_affineAlgEquiv2]
    exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) _ _).mp hq
  have ⟨h1, h2, h3⟩ := syzygy_free_three_lines hr hbound h₁₂ h₁₃ h₂₃ (hdeg q₁ hq₁) (hdeg q₃ hq₃) hT
  exact ⟨T.injective (by simpa using h1), T.injective (by simpa using h2),
    T.injective (by simpa using h3)⟩

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

/-- Concrete truncated-power witness: `posPow 2` is globally `C^1`, equals `1` at `1`, and equals
`0` at `-1`. -/
theorem posPow_two_witness :
    ContDiff ℝ 1 (posPow 2) ∧ posPow 2 1 = 1 ∧ posPow 2 (-1) = 0 := by
  refine ⟨contDiff_posPow_succ 1, ?_, ?_⟩
  · rw [posPow_of_nonneg zero_le_one]; norm_num
  · rw [posPow_of_neg (by norm_num)]

/-- Concrete positive and negative smoothing-cofactor witness across the coordinate line `x 0 = 0`:
for `P = (X 0 + X 1) * X 0 ^ 2`, the piecewise function `if 0 ≤ x 0 then P(x) else 0` is `C^1` on
`ℝ²` with unique smoothing cofactor `X 0 + X 1`; in contrast, for `P = X 0`, it is not `C^1`. -/
theorem smoothing_cofactor_witness :
    let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.toAffineMap
    let Q₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.X 1
    let P₁ : MvPolynomial (Fin 2) ℝ := Q₀ * (MvPolynomial.X 0) ^ 2
    ContDiffOn ℝ 1 (fun x ↦ if 0 ≤ ℓ x then polyEval2 P₁ x else 0) Set.univ ∧
    (∀ Q : MvPolynomial (Fin 2) ℝ,
      (Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 ∧
        P₁ = Q * (affineToMvPoly ℓ) ^ 2 ∧
        ∀ x, (if 0 ≤ ℓ x then polyEval2 P₁ x else 0) = polyEval2 Q x * posPow 2 (ℓ x)) ↔
      Q = Q₀) ∧
    ¬ ContDiffOn ℝ 1 (fun x ↦ if 0 ≤ ℓ x then polyEval2 (MvPolynomial.X 0) x else 0) Set.univ := by
  intro ℓ Q₀ P₁
  have hℓX : affineToMvPoly ℓ = MvPolynomial.X 0 := by
    rw [affineToMvPoly_def]; simp [ℓ]
  have hℓ_ne : ℓ.linear ≠ 0 := fun h ↦ by
    have := congrArg (fun L : E2 →ₗ[ℝ] ℝ ↦ L e0) h
    simp [ℓ, e0] at this
  have hQ₀eval : ∀ x, (if 0 ≤ ℓ x then polyEval2 P₁ x else 0) =
      polyEval2 Q₀ x * posPow 2 (ℓ x) := fun x ↦ by
    by_cases hx : 0 ≤ ℓ x
    · simp only [hx, ↓reduceIte, posPow_of_nonneg hx]; simp [P₁, ℓ]
    · simp [hx, posPow_of_neg (not_le.mp hx)]
  have hC1 : ContDiffOn ℝ 1 (fun x ↦ if 0 ≤ ℓ x then polyEval2 P₁ x else 0) Set.univ := by
    rw [funext hQ₀eval]
    exact (contDiff_mul_posPow_affine ((contDiff_polyEval2 Q₀).of_le le_top) ℓ).contDiffOn
  have hQ₀deg : Q₀ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X])
      (by simp [MvPolynomial.totalDegree_X]))
  have hP₁deg : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hQ := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 Q₀).mp hQ₀deg
    have hX2 : ((MvPolynomial.X (0 : Fin 2) : Mv2) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have huniq := existsUnique_cofactor_of_contDiffOn_piecewise_line (d := 3) (r := 1) (by omega)
    hℓ_ne isOpen_univ ⟨0, trivial, by simp [ℓ]⟩ hP₁deg hC1
  have hQ₀spec : Q₀ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 ∧
      P₁ = Q₀ * (affineToMvPoly ℓ) ^ 2 ∧
      ∀ x, (if 0 ≤ ℓ x then polyEval2 P₁ x else 0) = polyEval2 Q₀ x * posPow 2 (ℓ x) :=
    ⟨hQ₀deg, by rw [hℓX], hQ₀eval⟩
  refine ⟨hC1, fun Q ↦ ⟨fun hQ ↦ ?_, fun hQ ↦ hQ ▸ hQ₀spec⟩, fun hbad ↦ ?_⟩
  · obtain ⟨Q', _, hQ'⟩ := huniq
    exact (hQ' Q hQ).trans (hQ' Q₀ hQ₀spec).symm
  · have hXdeg : (MvPolynomial.X (0 : Fin 2) : Mv2) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
      rw [MvPolynomial.mem_restrictTotalDegree]; simp [MvPolynomial.totalDegree_X]
    exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 2)
      (eq_zero_of_contDiffOn_piecewise_line_of_le (d := 1) (r := 1) le_rfl hℓ_ne isOpen_univ
        ⟨0, trivial, by simp [ℓ]⟩ hXdeg hbad)

/-- Sharpness witness for `syzygy_free_two_lines`: at the threshold `d = 2 * r + 2` (`d = 2`,
`r = 0`), the linearly independent coordinate forms `X 0` and `X 1` admit the nontrivial syzygy
`X 1 * X 0 + (-X 0) * X 1 = 0` of degree `d - r - 1 = 1`. -/
theorem syzygy_two_lines_sharpness_witness :
    let L₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    let L₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    LinearIndependent ℝ ![L₁, L₂] ∧
    ∃ q₁ q₂ : MvPolynomial (Fin 2) ℝ, q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      q₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 ∧
      q₁ * affineToMvPoly L₁.toAffineMap ^ 1 + q₂ * affineToMvPoly L₂.toAffineMap ^ 1 = 0 := by
  intro L₁ L₂
  refine ⟨(linearIndependent_pair_iff_det_ne_zero L₁ L₂).mpr (by simp [L₁, L₂]),
    MvPolynomial.X 1, -MvPolynomial.X 0, MvPolynomial.X_ne_zero (R := ℝ) (1 : Fin 2),
    neg_ne_zero.mpr (MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 2)),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp [MvPolynomial.totalDegree_X]), ?_⟩
  have h1 : affineToMvPoly L₁.toAffineMap = MvPolynomial.X 0 := by
    rw [affineToMvPoly_def]; simp [L₁]
  have h2 : affineToMvPoly L₂.toAffineMap = MvPolynomial.X 1 := by
    rw [affineToMvPoly_def]; simp [L₂]
  rw [h1, h2]; ring

end SimplexSpline

end
