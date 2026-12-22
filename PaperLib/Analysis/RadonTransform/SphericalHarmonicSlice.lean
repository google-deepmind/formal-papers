module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Harmonic Radon Slice Formula and Unified Rodrigues Identity

This module defines the dimension-uniform normalized Gegenbauer/Chebyshev polynomial family
$P_l^{(n)}$, proves its unified Rodrigues identity across all dimensions $n \ge 2$, establishes
Natterer's spherical harmonic slice identity for the hyperplane Radon transform, and proves the
spherical harmonic completeness vanishing criterion on $\mathbb{R}^n$ ($n \ge 2$).

## Main declarations

* `Polynomial.normalizedGegenbauerPoly` (`_def`, `_of_three_le`, `_of_le_two`, `_zero`),
  `Polynomial.eval_one_normalizedGegenbauerPoly`,
  `Polynomial.eval_normalizedGegenbauerPoly_two_cos`,
  `Polynomial.exists_rodrigues_normalizedGegenbauerPoly`.
* `MeasureTheory.sphericalRadialCoeff` (`_def`, `_apply`),
  `MeasureTheory.integral_radonTransform_mul_sphericalHarmonic`,
  `MeasureTheory.eq_zero_of_forall_sphericalRadialCoeff_eq_zero`.

## References

* Divyansh Agrawal, Nisha Singhal, *d-plane transform: unique and non-unique continuation*,
  arXiv:2502.07249 (2025) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open scoped RealInnerProductSpace Topology

/-! ### Section 1: Normalized Gegenbauer polynomials and unified Rodrigues identity -/

namespace Polynomial
section NormalizedGegenbauer

/-- Dimension-uniform normalized Gegenbauer polynomial $P_l^{(n)} \in \mathbb{R}[X]$:
coincides with $P_l^n = C_l^{(n-2)/2} / C_l^{(n-2)/2}(1)$ for $n \ge 3$, and with the Chebyshev
polynomial of the first kind $T_l$ for $n \le 2$. -/
@[expose]
def normalizedGegenbauerPoly (n l : ℕ) : ℝ[X] :=
  if 3 ≤ n then MvPolynomial.sphericalLegendrePoly n l else Chebyshev.T ℝ l

/-- Definitional unfolding of `Polynomial.normalizedGegenbauerPoly`. -/
theorem normalizedGegenbauerPoly_def (n l : ℕ) : normalizedGegenbauerPoly n l =
    if 3 ≤ n then MvPolynomial.sphericalLegendrePoly n l else Chebyshev.T ℝ l := rfl

/-- In dimensions `3 ≤ n`, `normalizedGegenbauerPoly n l` equals
`MvPolynomial.sphericalLegendrePoly n l`. -/
theorem normalizedGegenbauerPoly_of_three_le {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    normalizedGegenbauerPoly n l = MvPolynomial.sphericalLegendrePoly n l :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- In dimensions `n ≤ 2`, `normalizedGegenbauerPoly n l` equals `Polynomial.Chebyshev.T ℝ l`. -/
theorem normalizedGegenbauerPoly_of_le_two {n : ℕ} (hn : n ≤ 2) (l : ℕ) :
    normalizedGegenbauerPoly n l = Chebyshev.T ℝ l := ite_eq_right_iff.mpr fun h ↦ by omega

/-- Degree-zero normalized Gegenbauer polynomial is identically `1`. -/
@[simp, grind =]
theorem normalizedGegenbauerPoly_zero (n : ℕ) : normalizedGegenbauerPoly n 0 = 1 := by
  by_cases hn : 3 ≤ n
  · rw [normalizedGegenbauerPoly_of_three_le hn, MvPolynomial.sphericalLegendrePoly_zero]
  · rw [normalizedGegenbauerPoly_of_le_two (by omega), Nat.cast_zero, Chebyshev.T_zero]

/-- Endpoint normalization $P_l^{(n)}(1) = 1$ for every `2 ≤ n` and `l : ℕ`. -/
@[simp, grind =]
theorem eval_one_normalizedGegenbauerPoly {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (normalizedGegenbauerPoly n l).eval 1 = 1 := by
  by_cases hn3 : 3 ≤ n
  · rw [normalizedGegenbauerPoly_of_three_le hn3, MvPolynomial.eval_sphericalLegendrePoly_one hn3 l]
  · rw [normalizedGegenbauerPoly_of_le_two (by omega), Chebyshev.T_eval_one]

/-- Trigonometric evaluation $P_l^{(2)}(\cos \theta) = \cos(l \theta)$ in dimension `2`. -/
@[simp, grind =]
theorem eval_normalizedGegenbauerPoly_two_cos (l : ℕ) (θ : ℝ) :
    (normalizedGegenbauerPoly 2 l).eval (Real.cos θ) = Real.cos ((l : ℝ) * θ) := by
  rw [normalizedGegenbauerPoly_of_le_two le_rfl, Chebyshev.T_real_cos, Int.cast_natCast]

private lemma chebyshevT_ode (l : ℕ) :
    (1 - X ^ 2) * (Chebyshev.T ℝ l).derivative.derivative -
      X * (Chebyshev.T ℝ l).derivative + C ((l : ℝ) ^ 2) * Chebyshev.T ℝ l = 0 := by
  rcases l with _ | m
  · simp
  · have h1 := Chebyshev.one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℝ) m
    have h0 := Chebyshev.one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℝ) ((m : ℤ) - 1)
    rw [sub_add_cancel] at h0; have hrec := Chebyshev.T_add_one ℝ m
    have dh1 := congrArg derivative h1
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_pow, derivative_X,
      derivative_add, derivative_intCast] at dh1
    have hmul : (1 - X ^ 2) * ((1 - X ^ 2) * (Chebyshev.T ℝ (m + 1)).derivative.derivative -
        X * (Chebyshev.T ℝ (m + 1)).derivative +
        C (((m + 1 : ℕ) : ℝ) ^ 2) * Chebyshev.T ℝ (m + 1)) = 0 := by
      simp only [C_pow, map_natCast] at dh1 h1 h0 ⊢; push_cast at dh1 h1 h0 hrec ⊢
      linear_combination (norm := ring_nf) (1 - X ^ 2) * dh1 + ((m : ℝ[X]) + 1) * h0 -
        (m : ℝ[X]) * X * h1 + ((m : ℝ[X]) + 1) * (m : ℝ[X]) * hrec
    have hne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (eval 0) h0; simp at hv
    exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma exists_chebyshevT_eq_C_mul_jacobiPoly (l : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ Chebyshev.T ℝ l = C c * jacobiPoly ℝ (-1 / 2) (-1 / 2) l := by
  have hreg : ∀ k < l, (k : ℝ) + (l : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1 ≠ 0 := fun k _ ↦ by
    have := Nat.cast_nonneg (α := ℝ) k; have : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    linarith
  have hdeg : (Chebyshev.T ℝ l).natDegree ≤ l := by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hode : (1 - X ^ 2) * (Chebyshev.T ℝ l).derivative.derivative +
      (C ((-1 / 2 : ℝ) - (-1 / 2 : ℝ)) - C ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2) * X) *
        (Chebyshev.T ℝ l).derivative +
      C ((l : ℝ) * ((l : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1)) * Chebyshev.T ℝ l = 0 := by
    have hT := chebyshevT_ode l
    have hc1 : C ((-1 / 2 : ℝ) - (-1 / 2 : ℝ)) - C ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2) * X = -X := by
      norm_num
    have hc2 : (l : ℝ) * ((l : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1) = (l : ℝ) ^ 2 := by ring
    rw [hc1, hc2]; linear_combination hT
  refine ⟨(Chebyshev.T ℝ l).coeff l / (jacobiPoly ℝ (-1 / 2) (-1 / 2) l).coeff l, ?_,
    eq_C_mul_jacobiPoly_of_ode (-1 / 2) (-1 / 2) l hreg hdeg hode⟩
  have hTcoeff : (Chebyshev.T ℝ l).coeff l = (2 : ℝ) ^ (l - 1) := by
    have hnd : (Chebyshev.T ℝ l).natDegree = l := by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    rw [← Int.natAbs_natCast l, ← Chebyshev.leadingCoeff_T ℝ l, ← coeff_natDegree, hnd]
    simp only [Int.natAbs_natCast]
  rw [hTcoeff]; exact div_ne_zero (pow_ne_zero _ two_ne_zero)
    (coeff_jacobiPoly_self_ne_zero (-1 / 2) (-1 / 2) l hreg)

/-- **Unified weighted Rodrigues formula** for normalized Gegenbauer polynomials on `(-1, 1)`
across all dimensions `2 ≤ n`: there exists `K ≠ 0` such that
`(1 - x^2)^((n - 3)/2) * P_l^{(n)}(x) = K * d^l/dx^l [(1 - x^2)^(l + (n - 3)/2)]`
for every `x ∈ (-1, 1)`. -/
theorem exists_rodrigues_normalizedGegenbauerPoly {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    ∃ K : ℝ, K ≠ 0 ∧ ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) * (normalizedGegenbauerPoly n l).eval x =
        K * iteratedDeriv l
          (fun t : ℝ ↦ (1 - t ^ 2) ^ ((l : ℝ) + ((n : ℝ) - 3) / 2)) x := by
  by_cases hn3 : 3 ≤ n
  · set lam : ℝ := ((n : ℝ) - 2) / 2
    have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlam : 0 < lam := by dsimp only [lam]; linarith
    set c₁ : ℝ := ((gegenbauerPoly ℝ lam l).eval 1)⁻¹
    set c₂ : ℝ := ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
      (Real.Gamma (lam + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * lam) /
        (Real.Gamma (2 * lam) * Real.Gamma (lam + (l : ℝ) + 1 / 2)))
    refine ⟨c₁ * c₂, mul_ne_zero (inv_ne_zero (eval_one_gegenbauerPoly_pos hlam l).ne') ?_, ?_⟩
    · dsimp only [c₂]; have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have := Real.Gamma_pos_of_pos (show 0 < lam + 1 / 2 by linarith)
      have := Real.Gamma_pos_of_pos (show 0 < (l : ℝ) + 2 * lam by linarith)
      have := Real.Gamma_pos_of_pos (show 0 < 2 * lam by linarith)
      have := Real.Gamma_pos_of_pos (show 0 < lam + (l : ℝ) + 1 / 2 by linarith)
      exact mul_ne_zero (div_ne_zero (pow_ne_zero l (by norm_num)) (by positivity)) (by positivity)
    · intro x hx
      rw [normalizedGegenbauerPoly_of_three_le hn3, MvPolynomial.eval_sphericalLegendrePoly_eq_div,
        show ((n : ℝ) - 3) / 2 = lam - 1 / 2 by dsimp only [lam]; ring,
        show (l : ℝ) + (lam - 1 / 2) = (l : ℝ) + lam - 1 / 2 by ring]
      have hrod := one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv hlam l hx
      change (1 - x ^ 2) ^ (lam - 1 / 2) *
          ((gegenbauerPoly ℝ lam l).eval x / (gegenbauerPoly ℝ lam l).eval 1) =
        c₁ * c₂ * iteratedDeriv l (fun t : ℝ ↦ (1 - t ^ 2) ^ ((l : ℝ) + lam - 1 / 2)) x
      conv_lhs => rhs; rw [div_eq_inv_mul]
      change (1 - x ^ 2) ^ (lam - 1 / 2) * (c₁ * (gegenbauerPoly ℝ lam l).eval x) = _
      linear_combination c₁ * hrod
  · have hn2 : n = 2 := by omega
    subst hn2; obtain ⟨c, hc0, hTc⟩ := exists_chebyshevT_eq_C_mul_jacobiPoly l
    refine ⟨c * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))),
      mul_ne_zero hc0 (div_ne_zero (pow_ne_zero l (by norm_num)) (by positivity)), ?_⟩
    intro x hx; rw [normalizedGegenbauerPoly_of_le_two le_rfl, hTc, eval_mul, eval_C]
    have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (-1 / 2) (-1 / 2) l hx
    have hw : (1 - x ^ 2) ^ (((2 : ℝ) - 3) / 2) = jacobiWeight (-1 / 2) (-1 / 2) x := by
      rw [jacobiWeight_def, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
        Real.mul_rpow (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]),
        show ((2 : ℝ) - 3) / 2 = -1 / 2 by norm_num]
    have hfun_eq : (fun t : ℝ ↦ (1 - t) ^ (-1 / 2 + (l : ℝ)) * (1 + t) ^ (-1 / 2 + (l : ℝ))) =ᶠ[𝓝 x]
        (fun t : ℝ ↦ (1 - t ^ 2) ^ ((l : ℝ) + ((2 : ℝ) - 3) / 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
        Real.mul_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]),
        show (l : ℝ) + ((2 : ℝ) - 3) / 2 = -1 / 2 + (l : ℝ) by ring]
    rw [← hw, hfun_eq.iteratedDeriv_eq l] at hrod; norm_num at hrod ⊢; linear_combination c * hrod

end NormalizedGegenbauer
end Polynomial

/-! ### Section 2: Spherical harmonic Radon slice formula and completeness -/

namespace MeasureTheory
section SphericalHarmonicRadon
open Metric Set

/-- Spherical harmonic radial projection coefficient
$f_{l, Y}(r) = \int_{\mathbb{S}^{n-1}} f(r \theta)\,Y(\theta)\,d\sigma(\theta)$. -/
@[expose]
def sphericalRadialCoeff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (r : ℝ) : ℝ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (r • θ.val) * Y θ ∂Measure.toSphere volume

/-- Definitional unfolding of `MeasureTheory.sphericalRadialCoeff`. -/
theorem sphericalRadialCoeff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (r : ℝ) :
    sphericalRadialCoeff f Y r =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (r • θ.val) * Y θ ∂Measure.toSphere volume :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.sphericalRadialCoeff`. -/
theorem sphericalRadialCoeff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (r : ℝ) :
    sphericalRadialCoeff f Y r =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (r • θ.val) * Y θ ∂Measure.toSphere volume :=
  rfl

private lemma exists_norm_le_of_continuous_hasCompactSupport {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : α, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

private lemma finrank_orthogonalHyperplane_of_mem_sphere {n : ℕ}
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Module.finrank ℝ ↥(orthogonalHyperplane ω.val) = n - 1 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ω.val)
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : Module.finrank ℝ (ℝ ∙ ω.val) = 1 := finrank_span_singleton fun h0 ↦ by
    have hn := norm_eq_of_mem_sphere ω; simp [h0] at hn
  change Module.finrank ℝ (ℝ ∙ ω.val) + Module.finrank ℝ ↥(orthogonalHyperplane ω.val) =
      n at h1; omega

private lemma isometry_add_orthogonalHyperplane {n : ℕ} (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Isometry (fun y : ↥(orthogonalHyperplane ω) ↦ s • ω + y.val) :=
  Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
      dist_eq_norm]

private lemma integrable_slice_of_continuous_hasCompactSupport {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Integrable (fun y : ↥(orthogonalHyperplane ω) ↦ f (s • ω + y.val)) volume :=
  (hf_cont.comp (by fun_prop)).integrable_of_hasCompactSupport
    (hf_supp.comp_isClosedEmbedding (isometry_add_orthogonalHyperplane ω s).isClosedEmbedding)

private lemma re_radonTransform_ofReal_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (radonTransform (fun x ↦ (f x : ℂ)) ω s).re =
      ∫ y : ↥(orthogonalHyperplane ω), f (s • ω + y.val) := by
  rw [radonTransform_apply, ← RCLike.ofReal_eq_complex_ofReal, integral_ofReal]; rfl

private lemma sq_lt_sq_of_abs_lt {a b : ℝ} (h : |a| < b) : a ^ 2 < b ^ 2 := by
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg a) h; rw [← sq_abs a]; nlinarith [abs_nonneg a]

private lemma hasCompactSupport_of_abs_gt {F : ℝ → ℝ} (B : ℝ) (hB : ∀ r : ℝ, B < |r| → F r = 0) :
    HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max B 0)) (b := max B 0)) fun r hr ↦ ?_
  rw [Function.mem_support] at hr; by_contra hnot; rw [Set.mem_Icc, not_and_or] at hnot
  refine hr (hB r (lt_of_le_of_lt (le_max_left B 0) ?_))
  rcases hnot with h1 | h2
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl (by linarith))

private lemma ae_snd_mem_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : Set ℝ} (hS : MeasurableSet S) : ∀ᵐ p ∂(μ.prod (volume.restrict S)), p.2 ∈ S := by
  rw [ae_iff, show {a : α × ℝ | a.2 ∉ S} = (Set.univ ×ˢ S)ᶜ by ext ⟨_, _⟩; simp,
    Measure.prod_apply (MeasurableSet.univ.prod hS).compl]
  simp [Measure.restrict_apply' hS]

private lemma div_mem_Ioo_of_abs_lt {s r : ℝ} (hr : |s| < r) : s / r ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg s) hr
  exact abs_lt.mp (by rw [abs_div, abs_of_pos hr0, div_lt_one hr0]; exact hr)

private lemma one_sub_div_sq_pos_of_abs_lt {s r : ℝ} (hr : |s| < r) : 0 < 1 - s ^ 2 / r ^ 2 := by
  have hsr := div_mem_Ioo_of_abs_lt hr; have hsq : (s / r) ^ 2 < 1 := by nlinarith [hsr.1, hsr.2]
  rw [div_pow] at hsq; linarith

private lemma one_sub_sq_rpow_mul_eq_pow {n : ℕ} (hn : 2 ≤ n) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2) * s = s ^ (n - 2) := by
  have h1c : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [h1c, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (n - 2),
    Nat.cast_sub hn]
  conv_lhs => rhs; rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs]; congr 1; ring

private lemma norm_sq_smul_add_sqrt_orth {n : ℕ}
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖s • ω.val + Real.sqrt t • η.val‖ ^ 2 = s ^ 2 + t := by
  have horth : ⟪s • ω.val, Real.sqrt t • η.val⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm,
      (mem_orthogonalHyperplane_iff ω.val η.val.val).mp η.val.property, mul_zero, mul_zero]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
    norm_eq_of_mem_sphere ω, Submodule.norm_coe, norm_eq_of_mem_sphere η, mul_one, mul_one,
    Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

private lemma integral_Ioi_rpow_mul_sqrt_sq_add_sq_eq {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_supp : HasCompactSupport F) :
    IntegrableOn (fun r : ℝ ↦ r ^ (n - 2) * F r *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Ioi |s|) volume ∧
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 2) * F (Real.sqrt (s ^ 2 + ρ ^ 2)) =
        ∫ r in Set.Ioi |s|, r ^ (n - 2) * F r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  let φ : ℝ → ℝ := fun ρ ↦ Real.sqrt (s ^ 2 + ρ ^ 2)
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi |s| := by
    ext r; simp only [Set.mem_image, Set.mem_Ioi, φ]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨ρ, hρ, rfl⟩; rw [← Real.sqrt_sq (abs_nonneg s)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; nlinarith)
    · have hsq := sq_lt_sq_of_abs_lt hr
      refine ⟨Real.sqrt (r ^ 2 - s ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq (by linarith [abs_nonneg s])]
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun ρ₁ h₁ ρ₂ h₂ hφ ↦ by
    have hsq := congrArg (· ^ 2) hφ; dsimp only [φ] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith [Set.mem_Ioi.mp h₁, Set.mem_Ioi.mp h₂]
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (ρ / Real.sqrt (s ^ 2 + ρ ^ 2)) (Set.Ioi (0 : ℝ)) ρ := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hρ
    have hd : HasDerivAt (fun x : ℝ ↦ s ^ 2 + x ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_id ρ).pow 2).const_add (s ^ 2)
    exact (hd.sqrt (by positivity)).hasDerivWithinAt.congr_deriv (by ring)
  let G : ℝ → ℝ := fun r ↦ r ^ (n - 2) * F r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hcongr : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      |ρ / Real.sqrt (s ^ 2 + ρ ^ 2)| • G (φ ρ) = ρ ^ (n - 2) * F (φ ρ) := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hρ
    set r : ℝ := Real.sqrt (s ^ 2 + ρ ^ 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hrsq : r ^ 2 = s ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : (s / r) ^ 2 + (ρ / r) ^ 2 = 1 := by field_simp [hr0.ne']; linarith
    rw [abs_of_pos (div_pos hρ0 hr0), smul_eq_mul]; dsimp only [G, φ]
    change (ρ / r) * (r ^ (n - 2) * F r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) =
      ρ ^ (n - 2) * F r
    have hpow := one_sub_sq_rpow_mul_eq_pow hn hcs (div_pos hρ0 hr0)
    rw [div_pow] at hpow
    calc (ρ / r) * (r ^ (n - 2) * F r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2))
        = ((1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) * (ρ / r)) * (r ^ (n - 2) * F r) := by ring
      _ = (ρ ^ (n - 2) / r ^ (n - 2)) * (r ^ (n - 2) * F r) := by rw [hpow, div_pow]
      _ = ρ ^ (n - 2) * F r := by
          rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')]
  have hsupp_ρ : HasCompactSupport (fun ρ : ℝ ↦ ρ ^ (n - 2) * F (φ ρ)) := by
    obtain ⟨R, hR⟩ := hF_supp.isCompact.isBounded.subset_closedBall 0
    refine hasCompactSupport_of_abs_gt R fun ρ habs ↦ ?_
    have hφR : R < ‖φ ρ‖ := by
      have hle : |ρ| ≤ φ ρ := by
        rw [← Real.sqrt_sq_eq_abs ρ]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
    have hF0 : F (φ ρ) = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport F (Function.mem_support.mpr hne))
      rw [mem_closedBall, dist_zero_right] at hmem; linarith
    simp [hF0]
  have hint_ρ' : IntegrableOn (fun ρ : ℝ ↦ |ρ / Real.sqrt (s ^ 2 + ρ ^ 2)| • G (φ ρ))
      (Set.Ioi (0 : ℝ)) volume :=
    ((by fun_prop : Continuous fun ρ : ℝ ↦ ρ ^ (n - 2) * F (φ ρ)).integrable_of_hasCompactSupport
      hsupp_ρ).integrableOn.congr_fun (fun ρ hρ ↦ (hcongr ρ hρ).symm) measurableSet_Ioi
  have hint_img : IntegrableOn G (φ '' Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (g := G)).mpr hint_ρ'
  refine ⟨himg ▸ hint_img, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj (g := G)]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ (hcongr ρ hρ).symm

private def orthoSphereMean {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s r : ℝ) : ℝ :=
  ∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
    f (s • ω.val + Real.sqrt (r ^ 2 - s ^ 2) • η.val) ∂Measure.toSphere volume

private lemma orthoSphereMean_eq_zero_of_gt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_supp : HasCompactSupport f)
    {R s r : ℝ} (hR : tsupport f ⊆ closedBall 0 R)
    (hr : max (|s| + 1) (max R 0 + 1) < |r|)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthoSphereMean f ω s r = 0 := by
  have _ := hf_supp
  have hsub_pos : 0 ≤ r ^ 2 - s ^ 2 := by
    have hsr : |s| < |r| := lt_of_lt_of_le (lt_add_one |s|) ((le_max_left _ _).trans hr.le)
    have := sq_lt_sq_of_abs_lt hsr; rw [sq_abs] at this; linarith
  have hzero : ∀ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
      f (s • ω.val + Real.sqrt (r ^ 2 - s ^ 2) • η.val) = 0 := fun η ↦ by
    have hnsq := norm_sq_smul_add_sqrt_orth ω η s hsub_pos; rw [add_sub_cancel] at hnsq
    have hnorm_eq : ‖s • ω.val + Real.sqrt (r ^ 2 - s ^ 2) • η.val‖ = |r| := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnsq, Real.sqrt_sq_eq_abs]
    by_contra hne
    have hmem := hR (subset_tsupport f (Function.mem_support.mpr hne))
    rw [mem_closedBall, dist_zero_right, hnorm_eq] at hmem
    have : max R 0 < |r| :=
      lt_of_le_of_lt (by linarith [le_max_right (|s| + 1) (max R 0 + 1)]) hr
    linarith [le_max_left R 0]
  simp [orthoSphereMean, hzero]

private lemma integral_orthogonalHyperplane_eq_Ioi {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    ∫ y : ↥(orthogonalHyperplane ω.val), f (s • ω.val + y.val) =
      ∫ r in Set.Ioi |s|, r ^ (n - 2) * orthoSphereMean f ω s r *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have hfin : Module.finrank ℝ ↥(orthogonalHyperplane ω.val) = n - 1 :=
    finrank_orthogonalHyperplane_of_mem_sphere ω
  have : Nontrivial ↥(orthogonalHyperplane ω.val) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (integrable_slice_of_continuous_hasCompactSupport hf_cont hf_supp ω.val s),
    hfin, show n - 1 - 1 = n - 2 by omega]
  simp_rw [smul_eq_mul, Submodule.coe_smul_of_tower]
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_continuous_hasCompactSupport hf_cont hf_supp
  let F : ℝ → ℝ := fun r ↦
    ∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
      f (s • ω.val + Real.sqrt (max 0 (r ^ 2 - s ^ 2)) • η.val) ∂Measure.toSphere volume
  have hF_cont : Continuous F :=
    continuous_of_dominated (bound := fun _ ↦ M)
      (fun _ ↦ (hf_cont.comp (by fun_prop)).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun η ↦ hM _) (integrable_const _) (ae_of_all _ fun _ ↦ by fun_prop)
  have hF_supp : HasCompactSupport F := by
    obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
    refine hasCompactSupport_of_abs_gt (max (|s| + 1) (max R 0 + 1)) fun r habs ↦ ?_
    have hsub : 0 ≤ r ^ 2 - s ^ 2 := by
      have hsr : |s| < |r| := lt_of_lt_of_le (lt_add_one |s|) ((le_max_left _ _).trans habs.le)
      have := sq_lt_sq_of_abs_lt hsr; rw [sq_abs] at this; linarith
    simpa only [F, orthoSphereMean, max_eq_right hsub] using
      orthoSphereMean_eq_zero_of_gt hf_supp hR habs ω
  have h_eq1 : (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 2) *
        ∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
          f (s • ω.val + ρ • η.val) ∂Measure.toSphere volume) =
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 2) * F (Real.sqrt (s ^ 2 + ρ ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
      dsimp only [F]; rw [Real.sq_sqrt (by positivity), add_sub_cancel_left,
        max_eq_right (by positivity), Real.sqrt_sq hρ.le]
  have h_eq2 : (∫ r in Set.Ioi |s|, r ^ (n - 2) * F r *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) =
      ∫ r in Set.Ioi |s|, r ^ (n - 2) * orthoSphereMean f ω s r *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : |s| < r) ↦ by
      simp only [F, orthoSphereMean, max_eq_right (sub_nonneg.mpr (sq_lt_sq_of_abs_lt hr).le)]
  rw [h_eq1, (integral_Ioi_rpow_mul_sqrt_sq_add_sq_eq hn s hF_cont hF_supp).2, h_eq2]

/-! #### Planar ($n = 2$) circle parametrization and harmonic slice average -/

private def unitCirclePt (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]⟩

private lemma continuous_unitCirclePt : Continuous unitCirclePt := by
  refine Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma unitCirclePt_add_two_pi (θ : ℝ) :
    unitCirclePt (θ + 2 * Real.pi) = unitCirclePt θ := by
  apply Subtype.ext; apply (WithLp.ofLp_injective 2); ext i; fin_cases i <;>
    simp [unitCirclePt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma linComb_unitCirclePt (θ α : ℝ) :
    Real.cos α • (unitCirclePt θ).val + Real.sin α • perpUnit2 (unitCirclePt θ).val =
      (unitCirclePt (θ + α)).val := by
  apply (WithLp.ofLp_injective 2); ext i; fin_cases i <;>
    simp [unitCirclePt, Real.cos_add, Real.sin_add] <;> ring

private lemma sub_linComb_unitCirclePt (θ α : ℝ) :
    Real.cos α • (unitCirclePt θ).val - Real.sin α • perpUnit2 (unitCirclePt θ).val =
      (unitCirclePt (θ - α)).val := by
  apply (WithLp.ofLp_injective 2); ext i; fin_cases i <;>
    simp [unitCirclePt, Real.cos_sub, Real.sin_sub] <;> ring

private lemma integral_toSphere_fin_one (h : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, h η ∂Measure.toSphere volume =
      h ⟨EuclideanSpace.single 0 1, by simp⟩ + h ⟨EuclideanSpace.single 0 (-1), by simp⟩ := by
  let pPos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pNeg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 (-1), by simp⟩
  have hne : pPos ≠ pNeg := fun heq ↦ by
    have hv := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ x.val 0) heq
    simp [pPos, pNeg] at hv; linarith
  have huniv : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = {pPos, pNeg} := by
    ext η; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, one_pow] at hnorm
    simp only [Real.norm_eq_abs, sq_abs, sq_eq_one_iff] at hnorm
    rcases hnorm with h1 | hm1
    · left; apply Subtype.ext; ext i; fin_cases i; simp [pPos, h1]
    · right; apply Subtype.ext; ext i; fin_cases i; simp [pNeg, hm1]
  let negIso := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 1))
  have hmap := negIso.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin 1)))
  rw [negIso.measurePreserving.map_eq] at hmap
  have hswap : (Subtype.map negIso (fun _ hx ↦ by simpa [negIso] using hx)) pPos = pNeg := by
    apply Subtype.ext; ext i; fin_cases i; simp [pPos, pNeg, negIso]
  let μ1 := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 1)))
  have hmeas_pos : (μ1 {pPos}).toReal = (μ1 {pNeg}).toReal := by
    dsimp only [μ1]; congr 1; nth_rw 2 [← hmap]
    rw [Measure.map_apply (negIso.continuous.measurable.subtype_map _)
      (measurableSet_singleton pNeg)]
    congr 1; ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h1 ↦ by rw [← hswap]; exact congrArg _ h1, fun h2 ↦ ?_⟩
    rw [← hswap] at h2; exact Subtype.ext (negIso.injective (congrArg Subtype.val h2))
  have hsum_meas : (μ1 Set.univ).toReal = (μ1 {pPos}).toReal + (μ1 {pNeg}).toReal := by
    rw [huniv, ← Set.singleton_union,
      measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton pNeg),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hm_pos : (μ1 {pPos}).toReal = 1 := by
    have htot : (μ1 Set.univ).toReal = 2 := toSphere_real_univ_fin_one; linarith
  rw [← setIntegral_univ, huniv, ← Set.singleton_union,
    setIntegral_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton pNeg)
      (integrableOn_singleton (μ := μ1)) (integrableOn_singleton (μ := μ1)),
    integral_singleton, integral_singleton, Measure.real_def, Measure.real_def]
  change (μ1 {pPos}).toReal • h pPos + (μ1 {pNeg}).toReal • h pNeg = _
  rw [← hmeas_pos, hm_pos, one_smul, one_smul]

private lemma integral_two_pi_shift {F : ℝ → ℝ} (hF : Continuous F)
    (hper : ∀ φ, F (φ + 2 * Real.pi) = F φ) (c : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), F φ = ∫ θ in (0 : ℝ)..(2 * Real.pi), F (θ - c) := by
  have hsh := intervalIntegral.integral_comp_sub_right F c (a := 0) (b := 2 * Real.pi)
  rw [zero_sub] at hsh; rw [hsh]
  have h0 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-c) 0)
    (hF.intervalIntegrable (μ := volume) 0 (2 * Real.pi - c))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 (2 * Real.pi - c))
    (hF.intervalIntegrable (μ := volume) (2 * Real.pi - c) (2 * Real.pi))
  have h2 := intervalIntegral.integral_comp_add_right F (2 * Real.pi) (a := -c) (b := 0)
  rw [zero_add, show -c + 2 * Real.pi = 2 * Real.pi - c by ring] at h2
  simp_rw [hper] at h2; linarith

private lemma integral_toSphere_fin_two {g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (hg : Continuous g) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g ω ∂Measure.toSphere volume =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (unitCirclePt θ) := by
  rw [integral_toSphere_fin_succ_of_continuous (0 : ℕ) hg]; simp only [Nat.reduceAdd]
  simp_rw [pow_zero, one_smul, integral_toSphere_fin_one]
  have hpos (s : ℝ) : sphereSlice ⟨EuclideanSpace.single 0 1, by simp⟩ s = unitCirclePt s := by
    apply Subtype.ext; ext i; fin_cases i
    · change (sphereSlice _ s).val (0 : Fin 1).castSucc =
        Real.cos s; rw [sphereSlice_castSucc]; simp
    · change (sphereSlice _ s).val (Fin.last 1) = Real.sin s; rw [sphereSlice_last]
  have hneg (s : ℝ) : sphereSlice ⟨EuclideanSpace.single 0 (-1), by simp⟩ s =
      unitCirclePt (Real.pi - s) := by
    apply Subtype.ext; ext i; fin_cases i
    · change (sphereSlice _ s).val (0 : Fin 1).castSucc = Real.cos (Real.pi - s)
      rw [sphereSlice_castSucc, Real.cos_pi_sub]; simp
    · change (sphereSlice _ s).val (Fin.last 1) = Real.sin (Real.pi - s)
      rw [sphereSlice_last, Real.sin_pi_sub]
  simp_rw [hpos, hneg]
  have hc : Continuous (fun θ : ℝ ↦ g (unitCirclePt θ)) := hg.comp continuous_unitCirclePt
  have hc2 : Continuous (fun θ : ℝ ↦ g (unitCirclePt (Real.pi - θ))) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ g (unitCirclePt θ)) Real.pi
    (a := -Real.pi / 2) (b := Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi - -Real.pi / 2 = 3 * Real.pi / 2 by ring] at hsub
  rw [hsub, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -Real.pi / 2) (b := 0)
      (c := 3 * Real.pi / 2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 3 * Real.pi / 2)
      (c := 2 * Real.pi) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), add_comm]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right (fun θ ↦ g (unitCirclePt θ))
    (2 * Real.pi) (a := -Real.pi / 2) (b := 0)
  rw [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring, zero_add] at hshift
  simp_rw [unitCirclePt_add_two_pi] at hshift; exact hshift

private def euclFinOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := EuclideanSpace.single 0 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; simp
  right_inv r := by simp
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma orthoSphereMean_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s r : ℝ) :
    orthoSphereMean f ω s r =
      f (s • ω.val + Real.sqrt (r ^ 2 - s ^ 2) • perpUnit2 ω.val) +
        f (s • ω.val - Real.sqrt (r ^ 2 - s ^ 2) • perpUnit2 ω.val) := by
  let e0 := orthogonalHyperplaneEquivReal ω.val (norm_eq_of_mem_sphere ω)
  let e := euclFinOneEquivReal.trans e0
  have hmp := e.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin 1)))
  rw [e.measurePreserving.map_eq] at hmp; dsimp only [orthoSphereMean]
  let g : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1 → ℝ :=
    fun η ↦ f (s • ω.val + Real.sqrt (r ^ 2 - s ^ 2) • η.val)
  have hg_cont : Continuous g := hf_cont.comp (by fun_prop)
  change ∫ η, g η ∂Measure.toSphere volume = _
  rw [← hmp, integral_map (e.continuous.measurable.subtype_map _).aemeasurable
    hg_cont.aestronglyMeasurable]
  have h1 := integral_toSphere_fin_one
    (fun x ↦ g (Subtype.map e (fun _ hx ↦ by simpa [e] using hx) x))
  have he1 : (e (EuclideanSpace.single 0 1)).val = perpUnit2 ω.val := by
    change ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0) • perpUnit2 ω.val = _; simp
  have hem1 : (e (EuclideanSpace.single 0 (-1))).val = -perpUnit2 ω.val := by
    change ((EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) 0) • perpUnit2 ω.val = _; simp
  dsimp only [g] at h1 ⊢; rw [h1]; congr 1
  · congr 1; simp [he1]
  · congr 1; simp [hem1, sub_eq_add_neg]

private lemma hasDerivAt_eval_cos_sin_mul_X {P : MvPolynomial (Fin 2) ℝ} {t : ℝ}
    (ih : HasDerivAt (fun u : ℝ ↦ MvPolynomial.eval ![Real.cos u, Real.sin u] P)
      (-Real.sin t * MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 0 P) +
        Real.cos t * MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 1 P)) t)
    (i : Fin 2) :
    HasDerivAt (fun u : ℝ ↦ MvPolynomial.eval ![Real.cos u, Real.sin u] (P * MvPolynomial.X i))
      (-Real.sin t * MvPolynomial.eval ![Real.cos t, Real.sin t]
          (MvPolynomial.pderiv 0 (P * MvPolynomial.X i)) +
        Real.cos t * MvPolynomial.eval ![Real.cos t, Real.sin t]
          (MvPolynomial.pderiv 1 (P * MvPolynomial.X i))) t := by
  fin_cases i
  · simp only [Fin.zero_eta, map_add, map_mul, map_one, MvPolynomial.eval_X,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, Matrix.cons_val_zero]
    have h01 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    rw [h01, map_zero, mul_one, mul_zero, add_zero]
    refine (ih.mul (Real.hasDerivAt_cos t)).congr_deriv ?_; ring
  · simp only [Fin.mk_one, map_add, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h10 : MvPolynomial.pderiv 0 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    rw [h10, map_zero, mul_one, mul_zero, add_zero]
    refine (ih.mul (Real.hasDerivAt_sin t)).congr_deriv ?_; ring

private lemma hasDerivAt_eval_cos_sin (Q : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ MvPolynomial.eval ![Real.cos u, Real.sin u] Q)
      (-Real.sin t * MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 0 Q) +
        Real.cos t * MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 1 Q)) t := by
  induction Q using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add]; refine (ihp.add ihq).congr_deriv ?_; ring
  | monomial n a =>
    induction n using Finsupp.induction with
    | zero =>
      simp only [MvPolynomial.monomial_zero', MvPolynomial.eval_C, MvPolynomial.pderiv_C,
        map_zero, mul_zero, add_zero]
      exact hasDerivAt_const t a
    | single_add i k s _ _ ih =>
      have hm : MvPolynomial.monomial (Finsupp.single i k + s) a =
          MvPolynomial.monomial s a * MvPolynomial.X i ^ k := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : MvPolynomial (Fin 2) ℝ) ^ e)
            (pow_zero _)]; ring
      rw [hm]; clear * - ih
      induction k with
      | zero => simpa using ih
      | succ k ihk => rw [pow_succ, ← mul_assoc]; exact hasDerivAt_eval_cos_sin_mul_X ihk i

private lemma harmonic_fin_two_trig_identity {l : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) l) (θ α : ℝ) :
    Y (unitCirclePt (θ - α)) + Y (unitCirclePt (θ + α)) =
      2 * Real.cos ((l : ℝ) * α) * Y (unitCirclePt θ) := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, rfl⟩
  obtain ⟨hPhom, hPlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  let h : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![Real.cos t, Real.sin t] P
  have heval (t : ℝ) : MvPolynomial.sphereEval P (unitCirclePt t) = h t := by
    rw [MvPolynomial.sphereEval_apply]; simp only [h, unitCirclePt, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [heval, heval, heval]
  rcases eq_or_ne l 0 with rfl | hl0
  · have hP0 : P = MvPolynomial.C (P.coeff 0) := by
      ext d; rcases eq_or_ne d 0 with rfl | hd
      · simp
      · rw [MvPolynomial.coeff_C, ite_eq_right hd]
        refine hPhom.coeff_eq_zero fun hdeg ↦ hd (Finsupp.ext fun i ↦ ?_)
        by_cases hi : i ∈ d.support
        · have hle : d i ≤ ∑ j ∈ d.support, d j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          change ∑ j ∈ d.support, d j = 0 at hdeg; simp; omega
        · simp [Finsupp.notMem_support_iff.mp hi]
    have hconst (t : ℝ) : h t = P.coeff 0 := by
      dsimp only [h]; rw [hP0, MvPolynomial.eval_C, MvPolynomial.coeff_C]; simp
    simp [hconst]; ring
  · let P0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.pderiv 0 P
    let P1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.pderiv 1 P
    let h' : ℝ → ℝ := fun t ↦
      -Real.sin t * MvPolynomial.eval ![Real.cos t, Real.sin t] P0 +
        Real.cos t * MvPolynomial.eval ![Real.cos t, Real.sin t] P1
    have hh' : ∀ t, HasDerivAt h (h' t) t := fun t ↦ hasDerivAt_eval_cos_sin P t
    have hh'' : ∀ t, HasDerivAt h' (-((l : ℝ) ^ 2) * h t) t := fun t ↦ by
      refine (((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos_sin P0 t)).add
        ((Real.hasDerivAt_cos t).mul (hasDerivAt_eval_cos_sin P1 t))).congr_deriv ?_
      have heuler1 := congrArg (MvPolynomial.eval ![Real.cos t, Real.sin t]) hPhom.sum_X_mul_pderiv
      rw [Fin.sum_univ_two, map_add, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
        nsmul_eq_mul, map_mul, map_natCast] at heuler1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heuler1
      have heuler2 := congrArg (fun R : MvPolynomial (Fin 2) ℝ ↦
        MvPolynomial.eval ![Real.cos t, Real.sin t]
          (MvPolynomial.X 0 * MvPolynomial.pderiv 0 R + MvPolynomial.X 1 * MvPolynomial.pderiv 1 R))
        hPhom.sum_X_mul_pderiv
      have hp0 : MvPolynomial.pderiv 0 (l : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C]
      have hp1 : MvPolynomial.pderiv 1 (l : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C]
      simp only [Fin.sum_univ_two, map_add, map_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        MvPolynomial.eval_X, nsmul_eq_mul, hp0, hp1, map_natCast,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add] at heuler2
      have hlap := congrArg (MvPolynomial.eval ![Real.cos t, Real.sin t]) hPlap
      rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two, map_add, map_zero] at hlap
      have hcomm : MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 1 P0) =
          MvPolynomial.eval ![Real.cos t, Real.sin t] (MvPolynomial.pderiv 0 P1) := by
        dsimp only [P0, P1]; rw [MvPolynomial.pderiv_comm]
      dsimp only [h, P0, P1] at hcomm hlap heuler2 heuler1 ⊢
      simp only [Pi.neg_apply]
      linear_combination -heuler2 - (l : ℝ) * heuler1 + (Real.cos t ^ 2 + Real.sin t ^ 2) * hlap
    let a : ℝ := h 0; let b : ℝ := h' 0 / (l : ℝ)
    let g : ℝ → ℝ := fun t ↦ a * Real.cos ((l : ℝ) * t) + b * Real.sin ((l : ℝ) * t)
    let g' : ℝ → ℝ := fun t ↦
      -(l : ℝ) * a * Real.sin ((l : ℝ) * t) + (l : ℝ) * b * Real.cos ((l : ℝ) * t)
    have hlin (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (l : ℝ) * u) (l : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (l : ℝ)
    have hg' : ∀ t, HasDerivAt g (g' t) t := fun t ↦
      ((((Real.hasDerivAt_cos ((l : ℝ) * t)).comp t (hlin t)).const_mul a).add
        (((Real.hasDerivAt_sin ((l : ℝ) * t)).comp t (hlin t)).const_mul b)).congr_deriv
        (by dsimp only [g']; ring)
    have hg'' : ∀ t, HasDerivAt g' (-((l : ℝ) ^ 2) * g t) t := fun t ↦
      ((((Real.hasDerivAt_sin ((l : ℝ) * t)).comp t (hlin t)).const_mul (-(l : ℝ) * a)).add
        (((Real.hasDerivAt_cos ((l : ℝ) * t)).comp t (hlin t)).const_mul ((l : ℝ) * b))).congr_deriv
        (by dsimp only [g]; ring)
    let E : ℝ → ℝ := fun t ↦ (l : ℝ) ^ 2 * (h t - g t) ^ 2 + (h' t - g' t) ^ 2
    have hE0 : ∀ t, HasDerivAt E 0 t := fun t ↦
      (((((hh' t).sub (hg' t)).pow 2).const_mul ((l : ℝ) ^ 2)).add
        (((hh'' t).sub (hg'' t)).pow 2)).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    have hEconst : ∀ t, E t = 0 := fun t ↦ by
      have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
      have hEzero : E 0 = 0 := by dsimp only [E, g, g', a, b]; simp [mul_div_cancel₀ _ hlR]
      exact (is_const_of_deriv_eq_zero (fun u ↦ (hE0 u).differentiableAt)
        (fun u ↦ (hE0 u).deriv) t 0).trans hEzero
    have h_eq_g (t : ℝ) : h t = g t := by
      have he := hEconst t; dsimp only [E] at he
      have hlpos : 0 < (l : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h' t - g' t)]))
    rw [h_eq_g (θ - α), h_eq_g (θ + α), h_eq_g θ]; dsimp only [g]
    rw [show (l : ℝ) * (θ - α) = (l : ℝ) * θ - (l : ℝ) * α by ring,
      show (l : ℝ) * (θ + α) = (l : ℝ) * θ + (l : ℝ) * α by ring,
      Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring

private lemma integral_orthoSphereMean_mul_sphericalHarmonic_fin_two (l : ℕ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) l)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f)
    {s r : ℝ} (hr : |s| < r) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      orthoSphereMean f ω s r * Y ω ∂Measure.toSphere volume =
      MvPolynomial.sphereSurfaceArea 1 * sphericalRadialCoeff f Y r *
        (Polynomial.normalizedGegenbauerPoly 2 l).eval (s / r) := by
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hr
  have hsr_mem := Set.Ioo_subset_Icc_self (div_mem_Ioo_of_abs_lt hr)
  set α : ℝ := Real.arccos (s / r)
  have hcosα : Real.cos α = s / r := Real.cos_arccos hsr_mem.1 hsr_mem.2
  have hs_eq : s = r * Real.cos α := by rw [hcosα, mul_div_cancel₀ _ hrpos.ne']
  have hsq_eq : Real.sqrt (r ^ 2 - s ^ 2) = r * Real.sin α := by
    have h1 : r ^ 2 - s ^ 2 = r ^ 2 * (1 - (s / r) ^ 2) := by field_simp [hrpos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hrpos.le, ← Real.sin_arccos (s / r)]
  have hmean_cont : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      orthoSphereMean f ω s r) := by
    simp_rw [orthoSphereMean_fin_two hf_cont]
    have hp : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ perpUnit2 ω.val) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact ((EuclideanSpace.proj 1).continuous.comp continuous_subtypeVal).neg
      · exact (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal
    exact (hf_cont.comp (((continuous_const (y := s)).smul continuous_subtypeVal).add
      ((continuous_const (y := Real.sqrt (r ^ 2 - s ^ 2))).smul hp))).add
      (hf_cont.comp (((continuous_const (y := s)).smul continuous_subtypeVal).sub
        ((continuous_const (y := Real.sqrt (r ^ 2 - s ^ 2))).smul hp)))
  let fr : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun ω ↦ f (r • ω.val)
  have hfr : Continuous fr := hf_cont.comp ((continuous_const (y := r)).smul continuous_subtypeVal)
  have h_lhs := integral_toSphere_fin_two (hmean_cont.mul Y.continuous)
  have h_rhs := integral_toSphere_fin_two (hfr.mul Y.continuous)
  dsimp only [Pi.mul_apply, fr] at h_lhs h_rhs
  rw [h_lhs, sphericalRadialCoeff_apply, h_rhs]
  have hpt (φ : ℝ) : orthoSphereMean f (unitCirclePt φ) s r * Y (unitCirclePt φ) =
      f (r • (unitCirclePt (φ + α)).val) * Y (unitCirclePt φ) +
        f (r • (unitCirclePt (φ - α)).val) * Y (unitCirclePt φ) := by
    rw [orthoSphereMean_fin_two hf_cont, hsq_eq, hs_eq, mul_smul, mul_smul, ← smul_add,
      ← smul_sub, linComb_unitCirclePt, sub_linComb_unitCirclePt]; ring
  simp_rw [hpt]
  have hF_per (δ φ : ℝ) :
      f (r • (unitCirclePt (φ + 2 * Real.pi + δ)).val) * Y (unitCirclePt (φ + 2 * Real.pi)) =
        f (r • (unitCirclePt (φ + δ)).val) * Y (unitCirclePt φ) := by
    rw [show φ + 2 * Real.pi + δ = (φ + δ) + 2 * Real.pi by ring,
      unitCirclePt_add_two_pi, unitCirclePt_add_two_pi]
  have hcont_shift (δ : ℝ) :
      Continuous (fun φ : ℝ ↦ f (r • (unitCirclePt (φ + δ)).val) * Y (unitCirclePt φ)) :=
    (hfr.comp (continuous_unitCirclePt.comp (continuous_id.add (continuous_const (y := δ))))).mul
      (Y.continuous.comp continuous_unitCirclePt)
  have hshift1 : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (r • (unitCirclePt (φ + α)).val) * Y (unitCirclePt φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ - α)) := by
    rw [integral_two_pi_shift (hcont_shift α) (hF_per α) α]; simp_rw [sub_add_cancel]
  have hshift2 : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (r • (unitCirclePt (φ - α)).val) * Y (unitCirclePt φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ + α)) := by
    have hs := integral_two_pi_shift (hcont_shift (-α))
      (fun φ ↦ by simpa [← sub_eq_add_neg] using hF_per (-α) φ) (-α)
    simp_rw [← sub_eq_add_neg, sub_neg_eq_add, add_sub_cancel_right] at hs; exact hs
  have hc_sub : Continuous (fun θ : ℝ ↦ f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ - α))) :=
    (hfr.comp continuous_unitCirclePt).mul (Y.continuous.comp
      (continuous_unitCirclePt.comp (continuous_id.sub (continuous_const (y := α)))))
  have hc_add : Continuous (fun θ : ℝ ↦ f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ + α))) :=
    (hfr.comp continuous_unitCirclePt).mul (Y.continuous.comp
      (continuous_unitCirclePt.comp (continuous_id.add (continuous_const (y := α)))))
  have hint2 : IntervalIntegrable (fun φ : ℝ ↦
      f (r • (unitCirclePt (φ - α)).val) * Y (unitCirclePt φ)) volume 0 (2 * Real.pi) := by
    simpa only [← sub_eq_add_neg] using (hcont_shift (-α)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add ((hcont_shift α).intervalIntegrable _ _) hint2,
    hshift1, hshift2,
    ← intervalIntegral.integral_add (hc_sub.intervalIntegrable _ _) (hc_add.intervalIntegrable _ _)]
  have hcomb : (fun θ : ℝ ↦ f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ - α)) +
        f (r • (unitCirclePt θ).val) * Y (unitCirclePt (θ + α))) =
      fun θ : ℝ ↦ (2 * Real.cos ((l : ℝ) * α)) *
        (f (r • (unitCirclePt θ).val) * Y (unitCirclePt θ)) := by
    ext θ; rw [← mul_add, harmonic_fin_two_trig_identity hY θ α]; ring
  rw [hcomb, intervalIntegral.integral_const_mul, MvPolynomial.sphereSurfaceArea_one,
    ← hcosα, Polynomial.eval_normalizedGegenbauerPoly_two_cos]; ring

/-! #### Higher-dimensional ($n \ge 3$) Funk–Hecke slice average -/

private def hyperplaneSwapLinearIsometryEquiv {n : ℕ}
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    WithLp 2 (↥(orthogonalHyperplane ω.val) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := (WithLp.ofLp p).2 • ω.val + (WithLp.ofLp p).1.val
  invFun x := WithLp.toLp 2
    (⟨x - ⟪x, ω.val⟫ • ω.val, sub_inner_smul_mem_orthogonalHyperplane ω.val
      (norm_eq_of_mem_sphere ω) x⟩, ⟪x, ω.val⟫)
  map_add' _ _ := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' _ _ := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Submodule.coe_smul_of_tower, mul_smul, RingHom.id_apply, smul_add]
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subtype.ext ?_) (inner_smul_add_orthogonalHyperplane ω.val
      (norm_eq_of_mem_sphere ω) _ _)
    dsimp only; rw [inner_smul_add_orthogonalHyperplane ω.val (norm_eq_of_mem_sphere ω),
      add_sub_cancel_left]
  right_inv _ := by simp
  norm_map' p := by
    have h_orth : ⟪(WithLp.ofLp p).2 • ω.val, (WithLp.ofLp p).1.val⟫ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        (mem_orthogonalHyperplane_iff ω.val _).mp (WithLp.ofLp p).1.property, mul_zero]
    have h1 : ‖(WithLp.ofLp p).2 • ω.val + (WithLp.ofLp p).1.val‖ ^ 2 =
        ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
      rw [norm_add_sq_real, h_orth, mul_zero, add_zero, norm_smul,
        norm_eq_of_mem_sphere ω, mul_one, Submodule.norm_coe]; ring
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
      (h1.trans (by simpa using (WithLp.prod_norm_sq_eq_of_L2 (x := p)).symm))

private def orthoLatSpherePt {n : ℕ} (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1) (u : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨(max (-1) (min 1 u)) • ω.val + Real.sqrt (max 0 (1 - (max (-1) (min 1 u)) ^ 2)) • η.val, by
    set v : ℝ := max (-1) (min 1 u)
    have hv : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hv2 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_smul_add_sqrt_orth ω η v (le_max_of_le_right hv2), max_eq_right hv2]; ring⟩

private lemma orthoLatSpherePt_of_mem_Icc {n : ℕ} (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (orthoLatSpherePt ω η u).val = u • ω.val + Real.sqrt (1 - u ^ 2) • η.val := by
  have hmax : max (-1) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  dsimp only [orthoLatSpherePt]; rw [hmax, max_eq_right hu2]

private lemma inner_orthoLatSpherePt_of_mem_Icc {n : ℕ}
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ⟪ω.val, (orthoLatSpherePt ω η u).val⟫ = u := by
  rw [orthoLatSpherePt_of_mem_Icc ω η hu, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω, one_pow, mul_one, real_inner_comm,
    (mem_orthogonalHyperplane_iff ω.val η.val.val).mp η.val.property, mul_zero, add_zero]

private lemma integral_toSphere_hyperplane_slice {n : ℕ} (hn : 3 ≤ n)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hF : Continuous F) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F θ ∂Measure.toSphere volume =
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) *
        ∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
          F (orthoLatSpherePt ω η u) ∂Measure.toSphere volume := by
  have hfin : Module.finrank ℝ ↥(orthogonalHyperplane ω.val) = n - 1 :=
    finrank_orthogonalHyperplane_of_mem_sphere ω
  have : Nontrivial ↥(orthogonalHyperplane ω.val) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let e := hyperplaneSwapLinearIsometryEquiv ω
  have hmp := e.map_toSphere (volume : Measure (WithLp 2 (↥(orthogonalHyperplane ω.val) × ℝ)))
  rw [e.measurePreserving.map_eq] at hmp
  rw [← hmp, integral_map (e.continuous.measurable.subtype_map _).aemeasurable
    hF.aestronglyMeasurable]
  change ∫ x, (F ∘ Subtype.map e _) x ∂Measure.toSphere volume = _
  rw [integral_toSphere_withLp_prod_of_continuous (hF.comp (e.continuous.subtype_map _)), hfin,
    show n - 1 - 1 = n - 2 by omega]
  simp_rw [smul_eq_mul]
  let Φ : ℝ → ℝ := fun u ↦
    ∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
      F (orthoLatSpherePt ω η u) ∂Measure.toSphere volume
  have hΦ_cont : Continuous Φ := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine continuous_of_dominated (bound := fun _ ↦ max M 0)
      (fun u ↦ (hF.comp (Continuous.subtype_mk (by fun_prop) _)).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun η ↦ (hM _ (mem_univ _)).trans (le_max_left _ _))
      (integrable_const _) (ae_of_all _ fun η ↦ hF.comp (Continuous.subtype_mk (by fun_prop) _))
  have h_exp : (0 : ℝ) ≤ ((n : ℝ) - 3) / 2 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hw_cont : Continuous (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * Φ u) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2).rpow_const fun _ ↦ Or.inr h_exp).mul hΦ_cont
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := -Real.pi / 2) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos)
    (g := fun u ↦ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * Φ u)
    (fun φ _ ↦ Real.hasDerivAt_sin φ) Real.continuous_cos.continuousOn hw_cont
  rw [neg_div, Real.sin_neg, Real.sin_pi_div_two] at hsub; rw [← neg_div] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  have hae1 : ∀ᵐ φ ∂volume, φ ≠ -Real.pi / 2 := ae_iff.mpr (by simp)
  have hae2 : ∀ᵐ φ ∂volume, φ ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  filter_upwards [hae1, hae2] with φ hφ1 hφ2 hφ
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)] at hφ
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨lt_of_le_of_ne (by linarith [hφ.1]) (by intro h; exact hφ1 (by linarith)),
     lt_of_le_of_ne hφ.2 hφ2⟩
  have hpt_eq (η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1) :
      (F ∘ Subtype.map e (fun _ hx ↦ by simpa [e] using hx)) (sphereSliceProd η φ) =
        F (orthoLatSpherePt ω η (Real.sin φ)) := by
    dsimp only [Function.comp_apply]; congr 1; apply Subtype.ext
    rw [orthoLatSpherePt_of_mem_Icc ω η ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩]
    have hsq : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ := by
      rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith [Real.cos_sq_add_sin_sq φ],
        Real.sqrt_sq hcos_pos.le]
    simp [e, hyperplaneSwapLinearIsometryEquiv, hsq]
  simp_rw [hpt_eq]; dsimp only [Φ, Function.comp_apply]
  have hpow := one_sub_sq_rpow_mul_eq_pow (by omega : 2 ≤ n) (Real.sin_sq_add_cos_sq φ) hcos_pos
  rw [← hpow]; ring

private def orthoReflection {n : ℕ} (ω₀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((ℝ ∙ (ω.val + ω₀.val))ᗮ.reflection).trans (LinearIsometryEquiv.neg ℝ)

private lemma orthoReflection_self {n : ℕ} (ω₀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthoReflection ω₀ ω ω₀.val = ω.val := by
  have h1 : ω₀.val - (-ω.val) = ω.val + ω₀.val := by abel
  have h2 : ‖ω₀.val‖ = ‖-ω.val‖ := by
    rw [norm_neg, norm_eq_of_mem_sphere ω₀, norm_eq_of_mem_sphere ω]
  change -(((ℝ ∙ (ω.val + ω₀.val))ᗮ.reflection) ω₀.val) = ω.val
  rw [← h1, Submodule.reflection_sub h2, neg_neg]

private def orthoHyperplaneIso {n : ℕ} (ω₀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ↥(orthogonalHyperplane ω₀.val) ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane ω.val) where
  toFun y := ⟨orthoReflection ω₀ ω y.val, by
    rw [mem_orthogonalHyperplane_iff, ← orthoReflection_self ω₀ ω,
      (orthoReflection ω₀ ω).inner_map_map]
    exact (mem_orthogonalHyperplane_iff ω₀.val y.val).mp y.property⟩
  invFun y := ⟨(orthoReflection ω₀ ω).symm y.val, by
    rw [mem_orthogonalHyperplane_iff, ← (orthoReflection ω₀ ω).symm_apply_apply ω₀.val,
      orthoReflection_self ω₀ ω, (orthoReflection ω₀ ω).symm.inner_map_map]
    exact (mem_orthogonalHyperplane_iff ω.val y.val).mp y.property⟩
  map_add' _ _ := Subtype.ext ((orthoReflection ω₀ ω).map_add _ _)
  map_smul' _ _ := Subtype.ext ((orthoReflection ω₀ ω).map_smul _ _)
  left_inv y := Subtype.ext ((orthoReflection ω₀ ω).symm_apply_apply y.val)
  right_inv y := Subtype.ext ((orthoReflection ω₀ ω).apply_symm_apply y.val)
  norm_map' y := (orthoReflection ω₀ ω).norm_map y.val

private lemma orthoReflection_eq_sub {n : ℕ} (ω₀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    orthoReflection ω₀ ω v =
        (2 * ⟪v, ω.val + ω₀.val⟫ / ‖ω.val + ω₀.val‖ ^ 2) • (ω.val + ω₀.val) - v := by
  change -(((ℝ ∙ (ω.val + ω₀.val))ᗮ.reflection) v) = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, neg_neg,
    two_nsmul, ← add_smul, ← two_mul, real_inner_comm (ω.val + ω₀.val) v]
  module

private lemma continuousOn_orthoReflection_apply {n : ℕ}
    (ω₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ orthoReflection ω₀ ω v)
      {ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | -1 < ⟪ω.val, ω₀.val⟫} := by
  simp_rw [orthoReflection_eq_sub]
  intro ω (hω : -1 < ⟪ω.val, ω₀.val⟫)
  have hsum_ne : ω.val + ω₀.val ≠ 0 := fun h0 ↦ by
    have hin : ⟪ω.val + ω₀.val, ω₀.val⟫ = 0 := by simp [h0]
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω₀, one_pow] at hin
    linarith
  have hnsq_ne : ‖ω.val + ω₀.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hsum_ne)
  let hc1 : Continuous (fun ω' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ω'.val + ω₀.val) :=
    continuous_subtypeVal.add continuous_const
  exact ContinuousAt.continuousWithinAt <| (((continuous_const (y := (2 : ℝ))).mul
    ((continuous_const (y := v)).inner hc1)).continuousAt.div
    (hc1.norm.pow 2).continuousAt hnsq_ne).smul hc1.continuousAt |>.sub
    (continuous_const (y := v)).continuousAt

private lemma continuousOn_orthoLatIntegral {n : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ}
    {F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ} (hF_cont : Continuous F)
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ)} (hS_open : IsOpen S)
    (hu_cont : ContinuousOn u S)
    {C : ℝ} (hC : ∀ p ∈ S, ∀ η : sphere (0 : ↥(orthogonalHyperplane p.1.val)) 1,
      ‖F (orthoLatSpherePt p.1 η (u p), p.2)‖ ≤ C) :
    ContinuousOn (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      ∫ η : sphere (0 : ↥(orthogonalHyperplane p.1.val)) 1,
        F (orthoLatSpherePt p.1 η (u p), p.2) ∂Measure.toSphere volume) S := by
  rintro ⟨ω₀, r₀⟩ hmem
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := {ω | -1 < ⟪ω.val, ω₀.val⟫}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hω₀_mem : ω₀ ∈ U := by simp [U, norm_eq_of_mem_sphere ω₀]
  let V : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) := (U ×ˢ Set.univ) ∩ S
  have hV_open : IsOpen V := (hU_open.prod isOpen_univ).inter hS_open
  have hV_mem : (ω₀, r₀) ∈ V := ⟨⟨hω₀_mem, mem_univ _⟩, hmem⟩
  let ptVec (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ)
      (η₀ : sphere (0 : ↥(orthogonalHyperplane ω₀.val)) 1) : EuclideanSpace ℝ (Fin n) :=
    (max (-1) (min 1 (u q))) • q.1.val +
      Real.sqrt (max 0 (1 - (max (-1) (min 1 (u q))) ^ 2)) • orthoReflection ω₀ q.1 η₀.val
  let pt (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ)
      (η₀ : sphere (0 : ↥(orthogonalHyperplane ω₀.val)) 1) :
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨ptVec q η₀, by
      dsimp only [ptVec]; set v : ℝ := max (-1) (min 1 (u q))
      have hv : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hv2 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      have horth :
          ⟪v • q.1.val, Real.sqrt (max 0 (1 - v ^ 2)) • orthoReflection ω₀ q.1 η₀.val⟫ = 0 := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← orthoReflection_self ω₀ q.1,
          (orthoReflection ω₀ q.1).inner_map_map, real_inner_comm,
          (mem_orthogonalHyperplane_iff ω₀.val η₀.val.val).mp η₀.val.property]; ring
      have hnR : ‖orthoReflection ω₀ q.1 η₀.val‖ = 1 := by
        rw [(orthoReflection ω₀ q.1).norm_map, Submodule.norm_coe, norm_eq_of_mem_sphere η₀]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
        norm_eq_of_mem_sphere q.1, hnR, mul_one, mul_one, Real.norm_eq_abs, sq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_of_le_right hv2),
        max_eq_right hv2]; ring⟩
  let G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun q ↦
    ∫ η₀ : sphere (0 : ↥(orthogonalHyperplane ω₀.val)) 1, F (pt q η₀, q.2) ∂Measure.toSphere volume
  have hcongr : ∀ q ∈ V, G q =
      ∫ η : sphere (0 : ↥(orthogonalHyperplane q.1.val)) 1,
        F (orthoLatSpherePt q.1 η (u q), q.2) ∂Measure.toSphere volume := by
    rintro ⟨ω, r⟩ ⟨⟨hω, _⟩, _⟩
    let e := orthoHyperplaneIso ω₀ ω
    have hmp := e.map_toSphere (volume : Measure ↥(orthogonalHyperplane ω₀.val))
    rw [e.measurePreserving.map_eq] at hmp
    have hcont_η : Continuous (fun η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1 ↦
        F (orthoLatSpherePt ω η (u (ω, r)), r)) :=
      hF_cont.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)
    rw [← hmp, integral_map (e.continuous.measurable.subtype_map _).aemeasurable
      hcont_η.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
  have hG_cont : ContinuousOn G V := by
    refine continuousOn_of_dominated (bound := fun _ ↦ max C 0) ?_ ?_ (integrable_const _) ?_
    · intro q _
      have hpt_η : Continuous (fun η₀ : sphere (0 : ↥(orthogonalHyperplane ω₀.val)) 1 ↦ pt q η₀) :=
        continuous_induced_rng.mpr (by fun_prop)
      exact (hF_cont.comp (hpt_η.prodMk continuous_const)).aestronglyMeasurable
    · intro q hq; refine ae_of_all _ fun η₀ ↦ ?_
      have hpt_eq : pt q η₀ = orthoLatSpherePt q.1
          (Subtype.map (orthoHyperplaneIso ω₀ q.1)
            (fun _ hx ↦ by simpa [orthoHyperplaneIso] using hx) η₀) (u q) := Subtype.ext rfl
      rw [hpt_eq]; exact (hC q hq.2 _).trans (le_max_left _ _)
    · refine ae_of_all _ fun η₀ ↦ ?_
      have hR_η : ContinuousOn (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          orthoReflection ω₀ q.1 η₀.val) V :=
        (continuousOn_orthoReflection_apply ω₀ η₀.val).comp continuousOn_fst fun q hq ↦ hq.1.1
      have hu_V : ContinuousOn u V := hu_cont.mono fun _ hq ↦ hq.2
      have hcl : ContinuousOn (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          max (-1) (min 1 (u q))) V :=
        (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hu_V
      have hsq : ContinuousOn (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          Real.sqrt (max 0 (1 - (max (-1) (min 1 (u q))) ^ 2))) V :=
        ((continuous_const.max (continuous_const.sub (continuous_pow 2))).sqrt).comp_continuousOn
          hcl
      have hvec : ContinuousOn (fun q ↦ ptVec q η₀) V :=
        (hcl.smul (continuous_subtypeVal.comp continuous_fst).continuousOn).add (hsq.smul hR_η)
      have hpt_on : ContinuousOn (fun q ↦ pt q η₀) V :=
        continuousOn_iff_continuous_domRestrict.mpr
          ((continuousOn_iff_continuous_domRestrict.mp hvec).subtype_mk _)
      exact hF_cont.comp_continuousOn (hpt_on.prodMk continuousOn_snd)
  exact ((hG_cont.continuousAt (hV_open.mem_nhds hV_mem)).congr
    (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hV_mem) hcongr)).continuousWithinAt

private lemma continuous_orthoLatMean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (r : ℝ) :
    Continuous (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      ∫ η : sphere (0 : ↥(orthogonalHyperplane q.1.val)) 1,
        f (r • (orthoLatSpherePt q.1 η q.2).val) ∂Measure.toSphere volume) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    |r|).exists_bound_of_continuousOn hf_cont.continuousOn
  rw [← continuousOn_univ]
  refine continuousOn_orthoLatIntegral (u := Prod.snd) (F := fun p ↦ f (r • p.1.val))
    (hf_cont.comp (by fun_prop)) isOpen_univ continuousOn_snd (C := max M 0) fun p _ η ↦ ?_
  refine (hM _ ?_).trans (le_max_left _ _)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]

private lemma orthoLatMean_div_eq_orthoSphereMean {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {s r : ℝ} (hr : |s| < r) :
    (∫ η : sphere (0 : ↥(orthogonalHyperplane ω.val)) 1,
      f (r • (orthoLatSpherePt ω η (s / r)).val) ∂Measure.toSphere volume) =
      orthoSphereMean f ω s r := by
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hr
  dsimp only [orthoSphereMean]; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only; congr 1
  rw [orthoLatSpherePt_of_mem_Icc ω η (Set.Ioo_subset_Icc_self (div_mem_Ioo_of_abs_lt hr)),
    smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hrpos.ne']
  congr 2
  have h1 : r ^ 2 - s ^ 2 = r ^ 2 * (1 - (s / r) ^ 2) := by field_simp [hrpos.ne']
  rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hrpos.le]

private lemma continuous_rpow_one_sub_sq {n : ℕ} (hn : 3 ≤ n) :
    Continuous (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma integral_sphericalHarmonic_inner_mul_eq {n : ℕ} (hn : 3 ≤ n) (l : ℕ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) l)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (r : ℝ) (g : C(ℝ, ℝ)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟪ω.val, θ.val⟫ * f (r • θ.val) ∂Measure.toSphere volume) * Y ω
      ∂Measure.toSphere volume =
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u *
      (MvPolynomial.sphereSurfaceArea (n - 1) * sphericalRadialCoeff f Y r *
        (Polynomial.normalizedGegenbauerPoly n l).eval u) := by
  simp_rw [← integral_mul_const]
  have hint_prod : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g ⟪p.1.val, p.2.val⟫ * f (r • p.2.val) * Y p.1)
      ((Measure.toSphere volume).prod (Measure.toSphere volume)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have h_inner (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟪ω.val, θ.val⟫ * f (r • θ.val) * Y ω ∂Measure.toSphere volume) =
      f (r • θ.val) * (MvPolynomial.sphereSurfaceArea (n - 1) *
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u *
          (Polynomial.normalizedGegenbauerPoly n l).eval u) * Y θ := by
    have h_rearr : (fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g ⟪ω.val, θ.val⟫ * f (r • θ.val) * Y ω) =
            fun ω ↦ f (r • θ.val) * (g ⟪θ.val, ω.val⟫ * Y ω) :=
      funext fun ω ↦ by rw [real_inner_comm ω.val θ.val]; ring
    rw [h_rearr, integral_const_mul,
      MvPolynomial.integral_toSphere_funkHecke hn θ g.continuous.continuousOn ⟨Y, hY⟩]
    have h_cos : ∫ φ in (0 : ℝ)..Real.pi,
        g (Real.cos φ) * (MvPolynomial.sphericalLegendrePoly n l).eval (Real.cos φ) *
          (Real.sin φ) ^ (n - 2) =
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u *
          (Polynomial.normalizedGegenbauerPoly n l).eval u := by
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun φ ↦ -Real.sin φ)
        (g := fun u ↦ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u *
          (Polynomial.normalizedGegenbauerPoly n l).eval u)
        (fun φ _ ↦ Real.hasDerivAt_cos φ) Real.continuous_sin.neg.continuousOn
        (((continuous_rpow_one_sub_sq hn).mul g.continuous).mul (by fun_prop))
      dsimp only [Function.comp_apply] at hsub
      rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
      have h_neg : (∫ φ in (0 : ℝ)..Real.pi,
          ((1 - Real.cos φ ^ 2) ^ (((n : ℝ) - 3) / 2) * g (Real.cos φ) *
            (Polynomial.normalizedGegenbauerPoly n l).eval (Real.cos φ)) * (-Real.sin φ)) =
          -(∫ φ in (0 : ℝ)..Real.pi,
            g (Real.cos φ) * (MvPolynomial.sphericalLegendrePoly n l).eval (Real.cos φ) *
              (Real.sin φ) ^ (n - 2)) := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr_ae ?_
        have hae0 : ∀ᵐ φ ∂volume, φ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
        have haepi : ∀ᵐ φ ∂volume, φ ≠ Real.pi := ae_iff.mpr (by simp)
        filter_upwards [hae0, haepi] with φ _ hφ2 hφ
        rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_ne hφ.2 hφ2)
        have hpow :=
          one_sub_sq_rpow_mul_eq_pow (by omega : 2 ≤ n) (Real.cos_sq_add_sin_sq φ) hsin_pos
        rw [Polynomial.normalizedGegenbauerPoly_of_three_le hn]
        calc ((1 - Real.cos φ ^ 2) ^ (((n : ℝ) - 3) / 2) * g (Real.cos φ) *
                (MvPolynomial.sphericalLegendrePoly n l).eval (Real.cos φ)) * -Real.sin φ
            = -(((1 - Real.cos φ ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.sin φ) * g (Real.cos φ) *
                (MvPolynomial.sphericalLegendrePoly n l).eval (Real.cos φ)) := by ring
          _ = -(g (Real.cos φ) * (MvPolynomial.sphericalLegendrePoly n l).eval (Real.cos φ) *
                Real.sin φ ^ (n - 2)) := by rw [hpow]; ring
      exact (neg_inj.mp (hsub.symm.trans h_neg)).symm
    rw [h_cos]; ring
  rw [integral_congr_ae (ae_of_all _ h_inner)]; dsimp only [sphericalRadialCoeff]
  let I_u : ℝ := MvPolynomial.sphereSurfaceArea (n - 1) * ∫ u in (-1 : ℝ)..1,
    (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * (Polynomial.normalizedGegenbauerPoly n l).eval u
  have h_lhs_pull : (∫ a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (r • a.val) * I_u * Y a ∂Measure.toSphere volume) =
      I_u * ∫ a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (r • a.val) * Y a ∂Measure.toSphere volume := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)
  rw [h_lhs_pull]; dsimp only [I_u]
  rw [mul_comm (MvPolynomial.sphereSurfaceArea (n - 1)), mul_assoc,
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

private lemma integral_orthoLatMean_mul_eq {n : ℕ} (hn : 3 ≤ n)
    {M : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ} (hM_cont : Continuous M)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (g : C(ℝ, ℝ)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * M (ω, u)) * Y ω
      ∂Measure.toSphere volume =
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u *
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        M (ω, u) * Y ω ∂Measure.toSphere volume) := by
  simp_rw [← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let μ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let ν := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hint_prod : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      (1 - p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) * g p.2 * M p * Y p.1) (μ.prod ν) := by
    have hcont_p : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        (1 - p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) * g p.2 * M p * Y p.1) :=
      ((((continuous_rpow_one_sub_sq hn).comp continuous_snd).mul
        (g.continuous.comp continuous_snd)).mul hM_cont).mul (Y.continuous.comp continuous_fst)
    obtain ⟨B, hB⟩ := (isCompact_univ.prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcont_p.continuousOn
    have : Fact (volume (Set.Ioc (-1 : ℝ) 1) < ⊤) := ⟨by simp⟩
    refine (integrable_const (max B 0)).mono' hcont_p.aestronglyMeasurable ?_
    filter_upwards [ae_snd_mem_restrict μ measurableSet_Ioc] with p hp
    exact (hB p ⟨mem_univ _, Set.Ioc_subset_Icc_self hp⟩).trans (le_max_left _ _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  simp_rw [mul_assoc, integral_const_mul]

private lemma integral_orthoSphereMean_mul_sphericalHarmonic_of_three_le {n : ℕ}
    (hn : 3 ≤ n) (l : ℕ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) l)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    {s r : ℝ} (hr : |s| < r) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      orthoSphereMean f ω s r * Y ω ∂Measure.toSphere volume =
      MvPolynomial.sphereSurfaceArea (n - 1) * sphericalRadialCoeff f Y r *
        (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) := by
  let M : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun q ↦
    ∫ η : sphere (0 : ↥(orthogonalHyperplane q.1.val)) 1,
      f (r • (orthoLatSpherePt q.1 η q.2).val) ∂Measure.toSphere volume
  have hM_cont : Continuous M := continuous_orthoLatMean hf_cont r
  have hMY : Continuous (fun u : ℝ ↦ ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      M (ω, u) * Y ω ∂Measure.toSphere volume) := by
    have hcont_prod : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        M p * Y p.1) := hM_cont.mul (Y.continuous.comp continuous_fst)
    refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
    obtain ⟨B, hB⟩ := (isCompact_univ.prod
      (isCompact_Icc (a := u₀ - 1) (b := u₀ + 1))).exists_bound_of_continuousOn
      hcont_prod.continuousOn
    refine (continuousOn_of_dominated (bound := fun _ ↦ max B 0) (s := Set.Ioo (u₀ - 1) (u₀ + 1))
      (fun u _ ↦ (hcont_prod.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun u hu ↦ ae_of_all _ fun ω ↦
        (hB (ω, u) ⟨mem_univ _, Set.Ioo_subset_Icc_self hu⟩).trans (le_max_left _ _))
      (integrable_const _) (ae_of_all _ fun ω ↦ (hcont_prod.comp
        (continuous_const.prodMk continuous_id)).continuousOn)).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let L_lhs : ℝ → ℝ := fun u ↦
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, M (ω, u) * Y ω ∂Measure.toSphere volume
  let R_rhs : ℝ → ℝ := fun u ↦ MvPolynomial.sphereSurfaceArea (n - 1) *
    sphericalRadialCoeff f Y r * (Polynomial.normalizedGegenbauerPoly n l).eval u
  let D : ℝ → ℝ := fun u ↦ L_lhs u - R_rhs u
  have hD_cont : Continuous D := hMY.sub (by fun_prop)
  have hD_sq : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * (D u) ^ 2 = 0 := by
    let g : C(ℝ, ℝ) := ⟨D, hD_cont⟩
    have h_slice (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g ⟪ω.val, θ.val⟫ * f (r • θ.val) ∂Measure.toSphere volume =
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * M (ω, u) := by
      rw [integral_toSphere_hyperplane_slice hn ω (by fun_prop)]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu; dsimp only [M]
      simp_rw [inner_orthoLatSpherePt_of_mem_Icc ω _ hu, integral_const_mul, mul_assoc]
    have h_eq : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * R_rhs u) =
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * L_lhs u := by
      dsimp only [L_lhs, R_rhs]
      rw [← integral_sphericalHarmonic_inner_mul_eq hn l hY hf_cont r g,
        ← integral_orthoLatMean_mul_eq hn hM_cont Y g]; simp_rw [h_slice]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦
        (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * L_lhs u) volume (-1) 1 :=
      (((continuous_rpow_one_sub_sq hn).mul g.continuous).mul hMY).intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun u : ℝ ↦
        (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * R_rhs u) volume (-1) 1 :=
      (((continuous_rpow_one_sub_sq hn).mul g.continuous).mul
        (by fun_prop : Continuous R_rhs)).intervalIntegrable (-1) 1
    have h_rew : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * (D u) ^ 2) =
        ∫ u in (-1 : ℝ)..1, ((1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * L_lhs u -
          (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * g u * R_rhs u) :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp only [D, g, ContinuousMap.coe_mk]; ring
    linarith [h_eq, h_rew.trans (intervalIntegral.integral_sub hi1 hi2)]
  let Q : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) * (D u) ^ 2
  have hQ_cont : Continuous Q := (continuous_rpow_one_sub_sq hn).mul (hD_cont.pow 2)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hD_sq
  have hae0 : ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), Q u = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) (sq_nonneg _))
      hQ_cont.integrableOn_Ioc).mp hD_sq
  have hD_sr : D (s / r) = 0 := by
    have hsr_ioo := div_mem_Ioo_of_abs_lt hr
    have hz : Q (s / r) = 0 := by
      by_contra hne
      have hpos_m : 0 < volume (Set.Ioo (-1 : ℝ) 1 ∩ {u : ℝ | Q u ≠ 0}) :=
        (isOpen_Ioo.inter (isOpen_ne.preimage hQ_cont)).measure_pos volume ⟨s / r, hsr_ioo, hne⟩
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae0
      have hsub_m : volume (Set.Ioo (-1 : ℝ) 1 ∩ {u : ℝ | Q u ≠ 0}) ≤
          volume ({u : ℝ | Q u ≠ 0} ∩ Set.Ioc (-1 : ℝ) 1) :=
        measure_mono fun u hu ↦ ⟨hu.2, Set.Ioo_subset_Ioc_self hu.1⟩
      exact absurd (hpos_m.trans_le (hsub_m.trans_eq hae0)) (lt_irrefl 0)
    have hw_pos : 0 < (1 - (s / r) ^ 2) ^ (((n : ℝ) - 3) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith [hsr_ioo.1, hsr_ioo.2]) _
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hw_pos.ne')
  dsimp only [D, L_lhs, R_rhs, M] at hD_sr
  simp_rw [orthoLatMean_div_eq_orthoSphereMean f _ hr] at hD_sr
  exact sub_eq_zero.mp hD_sr

/-- **Natterer's spherical harmonic Radon slice formula** (`2 ≤ n`): for every degree-`l` spherical
harmonic `Y` on $\mathbb{S}^{n-1}$, every continuous compactly supported function
`f : EuclideanSpace ℝ (Fin n) → ℝ`, and every offset `s : ℝ`,
$\int_{\mathbb{S}^{n-1}} (\mathcal{R} f)(\omega, s)\,Y(\omega)\,d\sigma(\omega) =
  |\mathbb{S}^{n-2}| \int_{|s|}^\infty r^{n-2}\,f_{l,Y}(r)\,P_l^{(n)}(s/r)\,
    (1 - s^2/r^2)^{(n-3)/2}\,dr$. -/
theorem integral_radonTransform_mul_sphericalHarmonic {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) l)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (s : ℝ) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (radonTransform (fun x ↦ (f x : ℂ)) ω.val s).re * Y ω ∂Measure.toSphere volume =
      MvPolynomial.sphereSurfaceArea (n - 1) *
        ∫ r in Set.Ioi |s|, r ^ (n - 2) * sphericalRadialCoeff f Y r *
          (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
          (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  simp_rw [re_radonTransform_ofReal_eq,
    integral_orthogonalHyperplane_eq_Ioi hn hf_cont hf_supp _ s, ← integral_mul_const]
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M_f, hM_f_nn, hM_f⟩ := exists_norm_le_of_continuous_hasCompactSupport hf_cont hf_supp
  let B : ℝ := max (|s| + 1) (max R 0 + 1)
  let F_cut : ℝ → ℝ := fun r ↦ max 0 (min 1 (B + 1 - |r|))
  have hF_supp : HasCompactSupport F_cut :=
    hasCompactSupport_of_abs_gt (B + 1) fun r habs ↦ max_eq_left (min_le_of_right_le (by linarith))
  obtain ⟨C_vol, hC_vol⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_orthoLatMean (continuous_const (y := (1 : ℝ))) 1).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
  obtain ⟨C_Y, hC_Y⟩ := isCompact_univ.exists_bound_of_continuousOn Y.continuous.continuousOn
  let C_tot : ℝ := M_f * max C_vol 0 * max C_Y 0
  have hC_tot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  let μ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let ν := volume.restrict (Set.Ioi |s|)
  let H : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun p ↦
    p.2 ^ (n - 2) * orthoSphereMean f p.1 s p.2 *
      (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) * Y p.1
  have hH_cont_on : ContinuousOn H (Set.univ ×ˢ Set.Ioi |s|) := by
    have h2 : ContinuousOn (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        orthoSphereMean f p.1 s p.2) (Set.univ ×ˢ Set.Ioi |s|) := by
      have hlat := continuousOn_orthoLatIntegral
        (u := fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ s / p.2)
        (F := fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ f (q.2 • q.1.val))
        (hf_cont.comp (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)))
        (isOpen_univ.prod isOpen_Ioi)
        (continuousOn_const.div continuousOn_snd
          fun p (hp : p ∈ Set.univ ×ˢ Set.Ioi |s|) ↦ (lt_of_le_of_lt (abs_nonneg s) hp.2).ne')
        (C := M_f) fun _ _ _ ↦ by simpa only [Real.norm_eq_abs] using hM_f _
      exact hlat.congr fun p (hp : p ∈ Set.univ ×ˢ Set.Ioi |s|) ↦
        (orthoLatMean_div_eq_orthoSphereMean f p.1 hp.2).symm
    have h3 : ContinuousOn (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.univ ×ˢ Set.Ioi |s|) :=
      ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.div (by fun_prop)
        fun p hp ↦ pow_ne_zero 2 (lt_of_le_of_lt (abs_nonneg s) hp.2).ne'))
        fun p hp ↦ Or.inl (one_sub_div_sq_pos_of_abs_lt hp.2).ne'
    exact (((by fun_prop : ContinuousOn (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      p.2 ^ (n - 2)) (Set.univ ×ˢ Set.Ioi |s|)).mul h2).mul h3).mul
      (Y.continuous.comp continuous_fst).continuousOn
  have hae_mem : ∀ᵐ p ∂(μ.prod ν),
      p ∈ (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ×ˢ Set.Ioi |s| :=
    (ae_snd_mem_restrict μ measurableSet_Ioi).mono fun _ hp ↦ ⟨mem_univ _, hp⟩
  let g_rad : ℝ → ℝ := fun r ↦
    C_tot * r ^ (n - 2) * F_cut r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hg_int : Integrable g_rad ν := by
    simpa only [g_rad, mul_assoc] using
      ((integral_Ioi_rpow_mul_sqrt_sq_add_sq_eq hn s (by fun_prop) hF_supp).1).const_mul C_tot
  have hint_prod : Integrable H (μ.prod ν) := by
    refine (hg_int.comp_snd (μ := μ)).mono' (by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_mem]
      exact hH_cont_on.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)) ?_
    filter_upwards [hae_mem] with p hp
    have hr : |s| < p.2 := hp.2; have hr0 : 0 < p.2 := lt_of_le_of_lt (abs_nonneg s) hr
    have hw_nn : 0 ≤ (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) :=
      Real.rpow_nonneg (one_sub_div_sq_pos_of_abs_lt hr).le _
    by_cases hrB : p.2 ≤ B
    · have hF1 : F_cut p.2 = 1 := by
        dsimp only [F_cut]; rw [abs_of_pos hr0, min_eq_left (by linarith), max_eq_right zero_le_one]
      have hmean_le : |orthoSphereMean f p.1 s p.2| ≤ M_f * max C_vol 0 := by
        dsimp only [orthoSphereMean]
        refine abs_integral_le_integral_abs.trans ((integral_mono
          ((hf_cont.comp (by fun_prop)).abs.integrable_toSphere) (integrable_const M_f)
          fun η ↦ by
            dsimp only [Function.comp_apply]; simpa [Real.norm_eq_abs] using hM_f _).trans ?_)
        rw [integral_const, smul_eq_mul, mul_comm]
        have hvol : (Measure.toSphere (volume : Measure ↥(orthogonalHyperplane p.1.val))
            Set.univ).toReal ≤ max C_vol 0 := by
          have hv := hC_vol p.1 (mem_univ _)
          simp only [Function.comp_apply, integral_const, smul_eq_mul, mul_one,
            Real.norm_eq_abs] at hv
          exact (le_abs_self _).trans (hv.trans (le_max_left _ _))
        exact mul_le_mul_of_nonneg_left hvol hM_f_nn
      have hY_le : |Y p.1| ≤ max C_Y 0 :=
        (by simpa [Real.norm_eq_abs] using hC_Y p.1 (mem_univ _) : |Y p.1| ≤ C_Y).trans
          (le_max_left _ _)
      dsimp only [H, g_rad]; rw [hF1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hr0.le _), abs_of_nonneg hw_nn]
      have hprod : |orthoSphereMean f p.1 s p.2| * |Y p.1| ≤ C_tot :=
        mul_le_mul hmean_le hY_le (abs_nonneg _) (by positivity)
      calc p.2 ^ (n - 2) * |orthoSphereMean f p.1 s p.2| *
              (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) * |Y p.1|
          = (|orthoSphereMean f p.1 s p.2| * |Y p.1|) * p.2 ^ (n - 2) *
              (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) := by ring
        _ ≤ C_tot * p.2 ^ (n - 2) * (1 - s ^ 2 / p.2 ^ 2) ^ (((n : ℝ) - 3) / 2) := by gcongr
    · push Not at hrB
      have hmean0 := orthoSphereMean_eq_zero_of_gt hf_supp hR
        (by dsimp only [B] at hrB; rw [← abs_of_pos hr0] at hrB; exact hrB) p.1
      dsimp only [H, g_rad]; rw [hmean0, mul_zero, zero_mul, zero_mul, norm_zero]; positivity
  rw [MeasureTheory.integral_integral_swap hint_prod, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : |s| < r) ↦ ?_
  have h_rearr : (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r ^ (n - 2) *
        orthoSphereMean f ω s r * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) * Y ω
        ∂Measure.toSphere volume) =
      (∫ ω, orthoSphereMean f ω s r * Y ω ∂Measure.toSphere volume) *
        (r ^ (n - 2) * (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
    rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [h_rearr]; by_cases hn3 : 3 ≤ n
  · rw [integral_orthoSphereMean_mul_sphericalHarmonic_of_three_le hn3 l hY hf_cont hr]; ring
  · have hn2 : n = 2 := by omega
    subst hn2; rw [integral_orthoSphereMean_mul_sphericalHarmonic_fin_two l hY hf_cont hr]; ring

/-- **Spherical harmonic completeness vanishing criterion** (`2 ≤ n`): a continuous function on
$\mathbb{R}^n$ whose spherical harmonic radial coefficients $f_{l, Y}(r)$ vanish for all degrees
`l : ℕ`, all spherical harmonics $Y \in \mathcal{Y}_l(\mathbb{R}^n)$, and all radii `r > 0` is
identically zero. -/
theorem eq_zero_of_forall_sphericalRadialCoeff_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    (hcoeff : ∀ (l : ℕ) (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) l →
      ∀ r : ℝ, 0 < r → sphericalRadialCoeff f Y r = 0) : f = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have := MvPolynomial.instIsOpenPosMeasureToSphereVolume (σ := Fin n)
  have h_sphere (r : ℝ) (hr : 0 < r) (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      f (r • θ.val) = 0 := by
    let fr : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun θ' ↦ f (r • θ'.val)
    have hfr_cont : Continuous fr := hf_cont.comp (by fun_prop)
    let Φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ θ', fr θ' * h θ' ∂Measure.toSphere volume
        map_add' := fun h₁ h₂ ↦ by
          simp only [add_apply, mul_add]
          exact integral_add (hfr_cont.mul h₁.continuous).integrable_toSphere
            (hfr_cont.mul h₂.continuous).integrable_toSphere
        map_smul' := fun c h ↦ by
          simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [show (fun θ' ↦ fr θ' * (c * h θ')) = fun θ' ↦ c * (fr θ' * h θ') by
            funext _; ring, integral_const_mul] }
      (∫ θ', |fr θ'| ∂Measure.toSphere volume) fun h ↦ by
        refine abs_integral_le_integral_abs.trans ?_; rw [← integral_mul_const]
        exact integral_mono (hfr_cont.mul h.continuous).abs.integrable_toSphere
          (hfr_cont.abs.mul continuous_const).integrable_toSphere fun θ' ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm θ') (abs_nonneg _)
    have hm : (⟨fr, hfr_cont⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ∈
        LinearMap.ker (Φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →ₗ[ℝ] ℝ) := by
      have htop : LinearMap.ker (Φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →ₗ[ℝ] ℝ) = ⊤ :=
        eq_top_iff.mpr <| by
          rw [← MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule (σ := Fin n)]
          exact Submodule.topologicalClosure_minimal _
            (iSup_le fun l Y hY ↦ hcoeff l Y hY r hr) (isClosed_singleton.preimage Φ.continuous)
      exact htop ▸ Submodule.mem_top
    have hae : (fun u ↦ fr u * fr u) =ᵐ[Measure.toSphere volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _)
        (hfr_cont.mul hfr_cont).integrable_toSphere).mp hm
    exact mul_self_eq_zero.mp (congrFun
      (((hfr_cont.mul hfr_cont).ae_eq_iff_eq (Measure.toSphere volume) continuous_zero).mp hae) θ)
  ext x; simp only [Pi.zero_apply]; by_cases hx0 : x = 0
  · subst hx0; let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hfu_lim := (hf_cont.tendsto 0).comp
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀)
    have hfu_zero : (fun k : ℕ ↦ f ((((k : ℝ) + 1)⁻¹) • e₀)) = fun _ ↦ 0 :=
      funext fun k ↦ h_sphere _ (by positivity) ⟨e₀, by simp [e₀]⟩
    change Filter.Tendsto (fun k : ℕ ↦ f ((((k : ℝ) + 1)⁻¹) • e₀)) Filter.atTop (𝓝 (f 0)) at hfu_lim
    rw [hfu_zero] at hfu_lim; exact tendsto_nhds_unique hfu_lim tendsto_const_nhds
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']
    simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using
      h_sphere ‖x‖ hr ⟨‖x‖⁻¹ • x, hunit⟩

end SphericalHarmonicRadon
end MeasureTheory
end
