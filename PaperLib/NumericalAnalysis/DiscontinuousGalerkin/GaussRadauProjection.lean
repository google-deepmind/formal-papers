module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomials

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Gauss–Radau Polynomial Projections

Reusable mathematical infrastructure for the Cockburn–Shu left and right Gauss–Radau
polynomial projections on 1D interval cells and broken polynomial spaces: modal `L^2` projection,
left/right Gauss–Radau polynomial definitions, degree bounds, exact endpoint interpolation,
`L^2([a, b])`-orthogonality against `Polynomial.degreeLE ℝ (k - 1)`, uniqueness, polynomial
reproduction, linearity, uniform `L^∞` stability, optimal `O((b - a)^{k+1})` approximation error
bounds for `C^{k+1}` functions, explicit `k = 1` unit-interval formulas, and degree-`(k + 1)`
sharpness witnesses.

## Main declarations

* **Modal `L^2` and Gauss–Radau projection operators**:
  `polyL2Proj`, `gaussRadauLeftPoly`, `gaussRadauLeftProj`, `gaussRadauRightPoly`,
  `gaussRadauRightProj`, `brokenGaussRadauLeftProj`, `brokenGaussRadauRightProj`.
* **Characterization, uniqueness, reproduction, and broken-space traces**:
  `gaussRadauLeftPoly_mem_degreeLE`, `gaussRadauLeftProj_mem_degreeLE`,
  `natDegree_gaussRadauLeftPoly_le`, `natDegree_gaussRadauLeftProj_le`,
  `eval_left_gaussRadauLeftPoly`, `eval_left_gaussRadauLeftProj`,
  `integral_gaussRadauLeftPoly_mul_eq`, `integral_gaussRadauLeftProj_mul_eq`,
  `eq_gaussRadauLeftPoly_of_ortho_of_eval_left`, `gaussRadauLeftProj_poly_eq`,
  `gaussRadauRightPoly_mem_degreeLE`, `gaussRadauRightProj_mem_degreeLE`,
  `natDegree_gaussRadauRightPoly_le`, `natDegree_gaussRadauRightProj_le`,
  `eval_right_gaussRadauRightPoly`, `eval_right_gaussRadauRightProj`,
  `integral_gaussRadauRightPoly_mul_eq`, `integral_gaussRadauRightProj_mul_eq`,
  `eq_gaussRadauRightPoly_of_ortho_of_eval_right`, `gaussRadauRightProj_poly_eq`,
  `isBrokenPoly_brokenGaussRadauLeftProj`, `isBrokenPoly_brokenGaussRadauRightProj`,
  `cellLeftTrace_brokenGaussRadauLeftProj`, `cellRightTrace_brokenGaussRadauRightProj`.
* **Uniform `L^∞` stability and optimal `O((b - a)^{k+1})` error bounds**:
  `shiftedLegendreBound`, `gaussRadauConst`, `gaussRadauConst_pos`,
  `abs_eval_gaussRadauLeftProj_le`, `abs_eval_gaussRadauRightProj_le`,
  `abs_eval_gaussRadauLeftProj_sub_le`, `abs_eval_gaussRadauRightProj_sub_le`,
  `abs_eval_brokenGaussRadauLeftProj_sub_le`, `abs_eval_brokenGaussRadauRightProj_sub_le`.
* **Explicit `k = 1` formulas and degree-`(k + 1)` sharpness**:
  `gaussRadauLeftPoly_one_unit_eq`, `gaussRadauLeftProj_one_unit_sq`,
  `gaussRadauRightProj_one_unit_sq`, `gaussRadauLeftProj_pow_succ_ne`,
  `gaussRadauRightProj_pow_succ_ne`, `exists_eval_gaussRadauLeftProj_pow_succ_ne`.

## References

* Weijie Zhang, Yulong Xing, Eirik Endeve, *Energy conserving and well-balanced discontinuous
  Galerkin methods for the Euler-Poisson equations in spherical symmetry*, arXiv:2205.04448
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

private theorem poly_eval_continuous' (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

/-! ### Cockburn–Shu 1D left and right Gauss–Radau polynomial projections -/

section GaussRadauProj

/-- Modal `L^2([a, b])` polynomial projection onto the first `k` shifted Legendre modes
`{L_{0,[a,b]}, …, L_{k-1,[a,b]}}` (`Polynomial.degreeLE ℝ (k - 1)` when `1 ≤ k`). -/
@[expose]
noncomputable def polyL2Proj (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range k,
    Polynomial.C (((2 * (m : ℝ) + 1) / (b - a)) *
      ∫ r in a..b, u r * (scaledShiftedLegendre m a b).eval r) *
      scaledShiftedLegendre m a b

theorem polyL2Proj_def (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    polyL2Proj k a b u =
      ∑ m ∈ Finset.range k,
        Polynomial.C (((2 * (m : ℝ) + 1) / (b - a)) *
          ∫ r in a..b, u r * (scaledShiftedLegendre m a b).eval r) *
          scaledShiftedLegendre m a b := rfl

private theorem polyL2Proj_mem_degreeLE_pred (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    polyL2Proj k a b u ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ) := by
  rw [polyL2Proj_def]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (scaledShiftedLegendre_mem_degreeLE (by have := Finset.mem_range.mp hm; omega) a b)

/-- `polyL2Proj k a b u` has degree at most `k`. -/
theorem polyL2Proj_mem_degreeLE (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    polyL2Proj k a b u ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr
    ((Polynomial.mem_degreeLE.mp (polyL2Proj_mem_degreeLE_pred k a b u)).trans
      (WithBot.coe_le_coe.mpr (Nat.sub_le k 1)))

private theorem span_scaledShiftedLegendre {a b : ℝ} (hab : a < b) :
    ∀ (d : ℕ) (ψ : ℝ[X]), ψ.natDegree ≤ d →
      ∃ c : ℕ → ℝ, ψ = ∑ m ∈ Finset.range (d + 1), Polynomial.C (c m) * scaledShiftedLegendre m a b
  | 0, ψ, hψ => by
    refine ⟨fun _ ↦ ψ.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, scaledShiftedLegendre_def,
      Quadrature.shiftedLegendreReal_def]
    have h0 : Polynomial.shiftedLegendre 0 = 1 := by simp [Polynomial.shiftedLegendre]
    rw [h0, Polynomial.map_one, Polynomial.one_comp, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hψ)
  | d + 1, ψ, hψ => by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    let L := scaledShiftedLegendre (d + 1) a b
    have hL_deg : L.natDegree = d + 1 := by
      have hlin_deg : (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).natDegree = 1 := by
        rw [show Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) =
            Polynomial.C (b - a)⁻¹ * Polynomial.X + Polynomial.C (-(b - a)⁻¹ * a) by
          simp only [map_neg, map_mul]; ring]
        exact Polynomial.natDegree_linear (inv_ne_zero hba)
      dsimp only [L]
      rw [scaledShiftedLegendre_def, Polynomial.natDegree_comp,
        Quadrature.natDegree_shiftedLegendreReal, hlin_deg, mul_one]
    have hL_lc : L.coeff (d + 1) ≠ 0 := by
      rw [← hL_deg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hL_deg; omega
    let α : ℝ := ψ.coeff (d + 1) / L.coeff (d + 1)
    let r : ℝ[X] := ψ - Polynomial.C α * L
    have hr_deg : r.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjeq | hjlt
      · subst hjeq
        simp [r, α, div_mul_cancel₀ _ hL_lc]
      · have h1 : ψ.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : L.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [r, h1, h2]
    obtain ⟨c₀, hc₀⟩ := span_scaledShiftedLegendre hab d r hr_deg
    refine ⟨fun m ↦ if m = d + 1 then α else c₀ m, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hsum : (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (if m = d + 1 then α else c₀ m) * scaledShiftedLegendre m a b) = r := by
      rw [hc₀]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ d + 1 := by have := Finset.mem_range.mp hm; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rw [hsum]
    simp [r, L]

private theorem integral_polyL2Proj_mul_scaledShiftedLegendre {k m : ℕ} (hm : m < k)
    {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) :
    (∫ r in a..b, (polyL2Proj k a b u).eval r * (scaledShiftedLegendre m a b).eval r) =
      ∫ r in a..b, u r * (scaledShiftedLegendre m a b).eval r := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hfun : ∀ r : ℝ,
      (polyL2Proj k a b u).eval r * (scaledShiftedLegendre m a b).eval r =
        ∑ n ∈ Finset.range k,
          (((2 * (n : ℝ) + 1) / (b - a)) *
            ∫ τ in a..b, u τ * (scaledShiftedLegendre n a b).eval τ) *
            ((scaledShiftedLegendre n a b).eval r * (scaledShiftedLegendre m a b).eval r) :=
    fun r ↦ by simp [polyL2Proj_def, Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single m]
    · simp_rw [← sq]
      rw [integral_scaledShiftedLegendre_sq m hab]
      field_simp [hba, h2m1]
    · intro n _ hnm
      rw [integral_scaledShiftedLegendre_mul_eq_zero_of_ne hnm hab, mul_zero]
    · intro hm_not
      exact absurd (Finset.mem_range.mpr hm) hm_not
  · intro n _
    exact (((poly_eval_continuous' _).mul (poly_eval_continuous' _)).const_mul _).intervalIntegrable
      a b

/-- **`L^2([a, b])`-orthogonality of `polyL2Proj` against `Polynomial.degreeLE ℝ (k - 1)`**. -/
theorem integral_polyL2Proj_mul_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b)
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in a..b, (polyL2Proj k a b u).eval r * ψ.eval r) = ∫ r in a..b, u r * ψ.eval r := by
  have hψ_deg : ψ.natDegree ≤ k - 1 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hψ)
  obtain ⟨c, rfl⟩ := span_scaledShiftedLegendre hab (k - 1) ψ hψ_deg
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq]
  have hLHS : ∀ r : ℝ,
      (polyL2Proj k a b u).eval r *
          (∑ m ∈ Finset.range k, Polynomial.C (c m) * scaledShiftedLegendre m a b).eval r =
        ∑ m ∈ Finset.range k,
          c m * ((polyL2Proj k a b u).eval r * (scaledShiftedLegendre m a b).eval r) := fun r ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : ∀ r : ℝ,
      u r * (∑ m ∈ Finset.range k, Polynomial.C (c m) * scaledShiftedLegendre m a b).eval r =
        ∑ m ∈ Finset.range k, c m * (u r * (scaledShiftedLegendre m a b).eval r) := fun r ↦ by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hLHS, hRHS]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_polyL2Proj_mul_scaledShiftedLegendre (Finset.mem_range.mp hm) hab u]
  · intro m _
    exact (hu.mul_continuousOn
      (poly_eval_continuous' (scaledShiftedLegendre m a b)).continuousOn).const_mul (c m)
  · intro m _
    exact (((poly_eval_continuous' _).mul (poly_eval_continuous' _)).const_mul _).intervalIntegrable
      a b

/-- **Cockburn–Shu left Gauss–Radau polynomial** of degree at most `k` on `[a, b]` with prescribed
left endpoint value `ua`:
`Π_{k-1} u + (ua - (Π_{k-1} u)(a)) L_{k,[a,b]}`. -/
@[expose]
noncomputable def gaussRadauLeftPoly (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) : ℝ[X] :=
  polyL2Proj k a b u +
    Polynomial.C (ua - (polyL2Proj k a b u).eval a) * scaledShiftedLegendre k a b

theorem gaussRadauLeftPoly_def (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    gaussRadauLeftPoly k a b u ua =
      polyL2Proj k a b u +
        Polynomial.C (ua - (polyL2Proj k a b u).eval a) * scaledShiftedLegendre k a b := rfl

/-- **Cockburn–Shu left Gauss–Radau projection** `P_h^+ u` of degree at most `k` on `[a, b]`,
interpolating `u a` at the left endpoint `a`. -/
@[expose]
noncomputable def gaussRadauLeftProj (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) : ℝ[X] :=
  gaussRadauLeftPoly k a b u (u a)

theorem gaussRadauLeftProj_def (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauLeftProj k a b u = gaussRadauLeftPoly k a b u (u a) := rfl

/-- **Cockburn–Shu right Gauss–Radau polynomial** of degree at most `k` on `[a, b]` with prescribed
right endpoint value `ub`:
`Π_{k-1} u + (-1)^k (ub - (Π_{k-1} u)(b)) L_{k,[a,b]}`. -/
@[expose]
noncomputable def gaussRadauRightPoly (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ub : ℝ) : ℝ[X] :=
  polyL2Proj k a b u +
    Polynomial.C ((-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b)) * scaledShiftedLegendre k a b

theorem gaussRadauRightPoly_def (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ub : ℝ) :
    gaussRadauRightPoly k a b u ub =
      polyL2Proj k a b u +
        Polynomial.C ((-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b)) *
          scaledShiftedLegendre k a b := rfl

/-- **Cockburn–Shu right Gauss–Radau projection** `P_h^- u` of degree at most `k` on `[a, b]`,
interpolating `u b` at the right endpoint `b`. -/
@[expose]
noncomputable def gaussRadauRightProj (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) : ℝ[X] :=
  gaussRadauRightPoly k a b u (u b)

theorem gaussRadauRightProj_def (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauRightProj k a b u = gaussRadauRightPoly k a b u (u b) := rfl

/-- `gaussRadauLeftPoly k a b u ua` has degree at most `k`. -/
theorem gaussRadauLeftPoly_mem_degreeLE (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    gaussRadauLeftPoly k a b u ua ∈ Polynomial.degreeLE ℝ k := by
  rw [gaussRadauLeftPoly_def, ← Polynomial.smul_eq_C_mul]
  exact Submodule.add_mem _ (polyL2Proj_mem_degreeLE k a b u)
    (Submodule.smul_mem _ _ (scaledShiftedLegendre_mem_degreeLE le_rfl a b))

/-- `gaussRadauLeftProj k a b u` has degree at most `k`. -/
theorem gaussRadauLeftProj_mem_degreeLE (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauLeftProj k a b u ∈ Polynomial.degreeLE ℝ k :=
  gaussRadauLeftPoly_mem_degreeLE k a b u (u a)

/-- `natDegree` bound for `gaussRadauLeftPoly`. -/
theorem natDegree_gaussRadauLeftPoly_le (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    (gaussRadauLeftPoly k a b u ua).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (gaussRadauLeftPoly_mem_degreeLE k a b u ua))

/-- `natDegree` bound for `gaussRadauLeftProj`. -/
theorem natDegree_gaussRadauLeftProj_le (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    (gaussRadauLeftProj k a b u).natDegree ≤ k :=
  natDegree_gaussRadauLeftPoly_le k a b u (u a)

/-- `gaussRadauRightPoly k a b u ub` has degree at most `k`. -/
theorem gaussRadauRightPoly_mem_degreeLE (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ub : ℝ) :
    gaussRadauRightPoly k a b u ub ∈ Polynomial.degreeLE ℝ k := by
  rw [gaussRadauRightPoly_def, ← Polynomial.smul_eq_C_mul]
  exact Submodule.add_mem _ (polyL2Proj_mem_degreeLE k a b u)
    (Submodule.smul_mem _ _ (scaledShiftedLegendre_mem_degreeLE le_rfl a b))

/-- `gaussRadauRightProj k a b u` has degree at most `k`. -/
theorem gaussRadauRightProj_mem_degreeLE (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauRightProj k a b u ∈ Polynomial.degreeLE ℝ k :=
  gaussRadauRightPoly_mem_degreeLE k a b u (u b)

/-- `natDegree` bound for `gaussRadauRightPoly`. -/
theorem natDegree_gaussRadauRightPoly_le (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ub : ℝ) :
    (gaussRadauRightPoly k a b u ub).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (gaussRadauRightPoly_mem_degreeLE k a b u ub))

/-- `natDegree` bound for `gaussRadauRightProj`. -/
theorem natDegree_gaussRadauRightProj_le (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    (gaussRadauRightProj k a b u).natDegree ≤ k :=
  natDegree_gaussRadauRightPoly_le k a b u (u b)

/-- **Exact left endpoint interpolation** for `gaussRadauLeftPoly`. -/
@[simp, grind =]
theorem eval_left_gaussRadauLeftPoly (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    (gaussRadauLeftPoly k a b u ua).eval a = ua := by
  simp [gaussRadauLeftPoly_def]

/-- **Exact left endpoint interpolation** for `gaussRadauLeftProj`: `(P_h^+ u)(a) = u(a)`. -/
@[simp, grind =]
theorem eval_left_gaussRadauLeftProj (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    (gaussRadauLeftProj k a b u).eval a = u a :=
  eval_left_gaussRadauLeftPoly k a b u (u a)

/-- **Exact right endpoint interpolation** for `gaussRadauRightPoly` when `a < b`. -/
theorem eval_right_gaussRadauRightPoly (k : ℕ) {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) (ub : ℝ) :
    (gaussRadauRightPoly k a b u ub).eval b = ub := by
  rw [gaussRadauRightPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_right_scaledShiftedLegendre k hab.ne]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (polyL2Proj k a b u).eval b +
          (-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b) * (-1 : ℝ) ^ k
      = (polyL2Proj k a b u).eval b +
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (ub - (polyL2Proj k a b u).eval b) := by ring
    _ = ub := by rw [hsign, one_mul, add_sub_cancel]

/-- **Exact right endpoint interpolation** for `gaussRadauRightProj` when `a < b`:
`(P_h^- u)(b) = u(b)`. -/
theorem eval_right_gaussRadauRightProj (k : ℕ) {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) :
    (gaussRadauRightProj k a b u).eval b = u b :=
  eval_right_gaussRadauRightPoly k hab u (u b)

/-- **`L^2([a, b])`-orthogonality of `gaussRadauLeftPoly` against `Polynomial.degreeLE ℝ (k - 1)`**:
for `1 ≤ k`, `a < b`, and interval integrable `u`,
`∫ r in a..b, (gaussRadauLeftPoly k a b u ua).eval r * ψ.eval r = ∫ r in a..b, u r * ψ.eval r`. -/
theorem integral_gaussRadauLeftPoly_mul_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b) (ua : ℝ)
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in a..b, (gaussRadauLeftPoly k a b u ua).eval r * ψ.eval r) =
      ∫ r in a..b, u r * ψ.eval r := by
  have hfun : ∀ r : ℝ,
      (gaussRadauLeftPoly k a b u ua).eval r * ψ.eval r =
        (polyL2Proj k a b u).eval r * ψ.eval r +
          (ua - (polyL2Proj k a b u).eval a) * ((scaledShiftedLegendre k a b).eval r * ψ.eval r) :=
    fun r ↦ by simp only [gaussRadauLeftPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]; ring
  simp_rw [hfun]
  have h1 : IntervalIntegrable (fun r ↦ (polyL2Proj k a b u).eval r * ψ.eval r)
      MeasureTheory.volume a b :=
    ((poly_eval_continuous' _).mul (poly_eval_continuous' _)).intervalIntegrable a b
  have h2 : IntervalIntegrable
      (fun r ↦ (ua - (polyL2Proj k a b u).eval a) *
        ((scaledShiftedLegendre k a b).eval r * ψ.eval r))
      MeasureTheory.volume a b :=
    (((poly_eval_continuous' _).mul (poly_eval_continuous' _)).const_mul _).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE (by omega) hab hψ, mul_zero,
    add_zero, integral_polyL2Proj_mul_eq hk hab hu hψ]

/-- **`L^2([a, b])`-orthogonality of `gaussRadauLeftProj` against
`Polynomial.degreeLE ℝ (k - 1)`**. -/
theorem integral_gaussRadauLeftProj_mul_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b)
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in a..b, (gaussRadauLeftProj k a b u).eval r * ψ.eval r) =
      ∫ r in a..b, u r * ψ.eval r :=
  integral_gaussRadauLeftPoly_mul_eq hk hab hu (u a) hψ

/-- **`L^2([a, b])`-orthogonality of `gaussRadauRightPoly` against
`Polynomial.degreeLE ℝ (k - 1)`**. -/
theorem integral_gaussRadauRightPoly_mul_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b) (ub : ℝ)
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in a..b, (gaussRadauRightPoly k a b u ub).eval r * ψ.eval r) =
      ∫ r in a..b, u r * ψ.eval r := by
  have hfun : ∀ r : ℝ,
      (gaussRadauRightPoly k a b u ub).eval r * ψ.eval r =
        (polyL2Proj k a b u).eval r * ψ.eval r +
          ((-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b)) *
            ((scaledShiftedLegendre k a b).eval r * ψ.eval r) :=
    fun r ↦ by simp only [gaussRadauRightPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]; ring
  simp_rw [hfun]
  have h1 : IntervalIntegrable (fun r ↦ (polyL2Proj k a b u).eval r * ψ.eval r)
      MeasureTheory.volume a b :=
    ((poly_eval_continuous' _).mul (poly_eval_continuous' _)).intervalIntegrable a b
  have h2 : IntervalIntegrable
      (fun r ↦ ((-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b)) *
        ((scaledShiftedLegendre k a b).eval r * ψ.eval r))
      MeasureTheory.volume a b :=
    (((poly_eval_continuous' _).mul (poly_eval_continuous' _)).const_mul _).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE (by omega) hab hψ, mul_zero,
    add_zero, integral_polyL2Proj_mul_eq hk hab hu hψ]

/-- **`L^2([a, b])`-orthogonality of `gaussRadauRightProj` against
`Polynomial.degreeLE ℝ (k - 1)`**. -/
theorem integral_gaussRadauRightProj_mul_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b)
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in a..b, (gaussRadauRightProj k a b u).eval r * ψ.eval r) =
      ∫ r in a..b, u r * ψ.eval r :=
  integral_gaussRadauRightPoly_mul_eq hk hab hu (u b) hψ

/-- **Uniqueness of the left Gauss–Radau polynomial**: for `1 ≤ k`, `a < b`, and interval integrable
`u`, any `p ∈ Polynomial.degreeLE ℝ k` satisfying `p.eval a = ua` and orthogonality against
`Polynomial.degreeLE ℝ (k - 1)` coincides with `gaussRadauLeftPoly k a b u ua`. -/
theorem eq_gaussRadauLeftPoly_of_ortho_of_eval_left {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b) {ua : ℝ} {p : ℝ[X]}
    (hp_deg : p ∈ Polynomial.degreeLE ℝ k) (hp_left : p.eval a = ua)
    (hp_ortho : ∀ ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ),
      (∫ r in a..b, p.eval r * ψ.eval r) = ∫ r in a..b, u r * ψ.eval r) :
    p = gaussRadauLeftPoly k a b u ua := by
  let q := gaussRadauLeftPoly k a b u ua
  let d := p - q
  have hd_deg : d ∈ Polynomial.degreeLE ℝ k :=
    Submodule.sub_mem _ hp_deg (gaussRadauLeftPoly_mem_degreeLE k a b u ua)
  have hd_root : Polynomial.IsRoot d a := by
    simp [Polynomial.IsRoot, d, q, hp_left]
  obtain ⟨w, hd_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hd_root
  have hw_deg : w ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ) := by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Submodule.zero_mem _
    · have hX_ne : (Polynomial.X - Polynomial.C a) ≠ 0 :=
        (Polynomial.monic_X_sub_C a).ne_zero
      have hd_nat : d.natDegree ≤ k :=
        Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hd_deg)
      have hmul_deg : ((Polynomial.X - Polynomial.C a) * w).natDegree =
          (Polynomial.X - Polynomial.C a).natDegree + w.natDegree :=
        Polynomial.natDegree_mul hX_ne hw0
      rw [← hd_eq, Polynomial.natDegree_X_sub_C] at hmul_deg
      exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le (by omega))
  have hint_eq : (∫ r in a..b, p.eval r * w.eval r) = ∫ r in a..b, q.eval r * w.eval r :=
    (hp_ortho w hw_deg).trans (integral_gaussRadauLeftPoly_mul_eq hk hab hu ua hw_deg).symm
  have hint_sub : (∫ r in a..b, w.eval r ^ 2 * (r - a)) = 0 := by
    have hfun : ∀ r : ℝ, w.eval r ^ 2 * (r - a) = p.eval r * w.eval r - q.eval r * w.eval r :=
      fun r ↦ by
        have hdr := congrArg (Polynomial.eval r) hd_eq
        simp only [d, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C] at hdr
        linear_combination -(hdr * w.eval r)
    simp_rw [hfun]
    have hp_int : IntervalIntegrable (fun r ↦ p.eval r * w.eval r) MeasureTheory.volume a b :=
      ((poly_eval_continuous' p).mul (poly_eval_continuous' w)).intervalIntegrable a b
    have hq_int : IntervalIntegrable (fun r ↦ q.eval r * w.eval r) MeasureTheory.volume a b :=
      ((poly_eval_continuous' q).mul (poly_eval_continuous' w)).intervalIntegrable a b
    rw [intervalIntegral.integral_sub hp_int hq_int, hint_eq, sub_self]
  have hw0 : w = 0 :=
    eq_zero_of_integral_sq_mul_weight_eq_zero hab (continuousOn_id.sub continuousOn_const)
      (fun r hr ↦ sub_pos.mpr hr.1) hint_sub
  have hd0 : d = 0 := by rw [hd_eq, hw0, mul_zero]
  exact sub_eq_zero.mp hd0

/-- **Uniqueness of the right Gauss–Radau polynomial**: for `1 ≤ k`, `a < b`, and interval
integrable `u`, any `p ∈ Polynomial.degreeLE ℝ k` satisfying `p.eval b = ub` and orthogonality
against `Polynomial.degreeLE ℝ (k - 1)` coincides with `gaussRadauRightPoly k a b u ub`. -/
theorem eq_gaussRadauRightPoly_of_ortho_of_eval_right {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume a b) {ub : ℝ} {p : ℝ[X]}
    (hp_deg : p ∈ Polynomial.degreeLE ℝ k) (hp_right : p.eval b = ub)
    (hp_ortho : ∀ ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ),
      (∫ r in a..b, p.eval r * ψ.eval r) = ∫ r in a..b, u r * ψ.eval r) :
    p = gaussRadauRightPoly k a b u ub := by
  let q := gaussRadauRightPoly k a b u ub
  let d := p - q
  have hd_deg : d ∈ Polynomial.degreeLE ℝ k :=
    Submodule.sub_mem _ hp_deg (gaussRadauRightPoly_mem_degreeLE k a b u ub)
  have hd_root : Polynomial.IsRoot d b := by
    simp [Polynomial.IsRoot, d, q, hp_right, eval_right_gaussRadauRightPoly k hab u ub]
  obtain ⟨w, hd_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hd_root
  have hw_deg : w ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ) := by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Submodule.zero_mem _
    · have hX_ne : (Polynomial.X - Polynomial.C b) ≠ 0 :=
        (Polynomial.monic_X_sub_C b).ne_zero
      have hd_nat : d.natDegree ≤ k :=
        Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hd_deg)
      have hmul_deg : ((Polynomial.X - Polynomial.C b) * w).natDegree =
          (Polynomial.X - Polynomial.C b).natDegree + w.natDegree :=
        Polynomial.natDegree_mul hX_ne hw0
      rw [← hd_eq, Polynomial.natDegree_X_sub_C] at hmul_deg
      exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le (by omega))
  have hint_eq : (∫ r in a..b, p.eval r * w.eval r) = ∫ r in a..b, q.eval r * w.eval r :=
    (hp_ortho w hw_deg).trans (integral_gaussRadauRightPoly_mul_eq hk hab hu ub hw_deg).symm
  have hint_sub : (∫ r in a..b, w.eval r ^ 2 * (b - r)) = 0 := by
    have hfun : ∀ r : ℝ, w.eval r ^ 2 * (b - r) = q.eval r * w.eval r - p.eval r * w.eval r :=
      fun r ↦ by
        have hdr := congrArg (Polynomial.eval r) hd_eq
        simp only [d, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C] at hdr
        linear_combination hdr * w.eval r
    simp_rw [hfun]
    have hq_int : IntervalIntegrable (fun r ↦ q.eval r * w.eval r) MeasureTheory.volume a b :=
      ((poly_eval_continuous' q).mul (poly_eval_continuous' w)).intervalIntegrable a b
    have hp_int : IntervalIntegrable (fun r ↦ p.eval r * w.eval r) MeasureTheory.volume a b :=
      ((poly_eval_continuous' p).mul (poly_eval_continuous' w)).intervalIntegrable a b
    rw [intervalIntegral.integral_sub hq_int hp_int, hint_eq, sub_self]
  have hw0 : w = 0 :=
    eq_zero_of_integral_sq_mul_weight_eq_zero hab (continuousOn_const.sub continuousOn_id)
      (fun r hr ↦ sub_pos.mpr hr.2) hint_sub
  have hd0 : d = 0 := by rw [hd_eq, hw0, mul_zero]
  exact sub_eq_zero.mp hd0

/-- **Polynomial reproduction for `gaussRadauLeftProj`**: for `1 ≤ k`, `a < b`, and every polynomial
`p ∈ Polynomial.degreeLE ℝ k`, `gaussRadauLeftProj k a b p.eval = p`. -/
theorem gaussRadauLeftProj_poly_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) :
    gaussRadauLeftProj k a b (fun r ↦ p.eval r) = p :=
  (eq_gaussRadauLeftPoly_of_ortho_of_eval_left hk hab
    ((poly_eval_continuous' p).intervalIntegrable a b) hp rfl fun _ _ ↦ rfl).symm

/-- **Polynomial reproduction for `gaussRadauRightProj`**: for `1 ≤ k`, `a < b`, and every
polynomial `p ∈ Polynomial.degreeLE ℝ k`, `gaussRadauRightProj k a b p.eval = p`. -/
theorem gaussRadauRightProj_poly_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) :
    gaussRadauRightProj k a b (fun r ↦ p.eval r) = p :=
  (eq_gaussRadauRightPoly_of_ortho_of_eval_right hk hab
    ((poly_eval_continuous' p).intervalIntegrable a b) hp rfl fun _ _ ↦ rfl).symm

/-- The modal `L^2` projection of the zero function is `0`. -/
theorem polyL2Proj_zero (k : ℕ) (a b : ℝ) :
    polyL2Proj k a b 0 = 0 := by
  simp [polyL2Proj_def]

/-- Scalar homogeneity of `polyL2Proj` for `c : ℝ` and `u : ℝ → ℝ`. -/
theorem polyL2Proj_smul (k : ℕ) (a b c : ℝ) (u : ℝ → ℝ) :
    polyL2Proj k a b (c • u) = c • polyL2Proj k a b u := by
  rw [polyL2Proj_def, polyL2Proj_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfun : ∀ r : ℝ, (c • u) r * (scaledShiftedLegendre m a b).eval r =
      c * (u r * (scaledShiftedLegendre m a b).eval r) := fun r ↦ by
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, smul_smul]
  congr 1
  ring

/-- Additivity of `polyL2Proj` for functions `u`, `v` interval integrable on `a..b`. -/
theorem polyL2Proj_add (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) :
    polyL2Proj k a b (u + v) = polyL2Proj k a b u + polyL2Proj k a b v := by
  rw [polyL2Proj_def, polyL2Proj_def, polyL2Proj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hL : ContinuousOn (fun r ↦ (scaledShiftedLegendre m a b).eval r) (Set.uIcc a b) :=
    (poly_eval_continuous' _).continuousOn
  have hfun : ∀ r : ℝ, (u + v) r * (scaledShiftedLegendre m a b).eval r =
      u r * (scaledShiftedLegendre m a b).eval r +
        v r * (scaledShiftedLegendre m a b).eval r := fun r ↦ by simp [add_mul]
  simp_rw [hfun]
  rw [intervalIntegral.integral_add (hu.mul_continuousOn hL) (hv.mul_continuousOn hL),
    mul_add, Polynomial.C_add, add_mul]

/-- The left Gauss–Radau polynomial of `0` with left value `0` is `0`. -/
@[simp, grind =]
theorem gaussRadauLeftPoly_zero (k : ℕ) (a b : ℝ) :
    gaussRadauLeftPoly k a b 0 0 = 0 := by
  simp [gaussRadauLeftPoly_def, polyL2Proj_zero]

/-- The left Gauss–Radau projection of the zero function is `0`. -/
@[simp, grind =]
theorem gaussRadauLeftProj_zero (k : ℕ) (a b : ℝ) :
    gaussRadauLeftProj k a b 0 = 0 :=
  gaussRadauLeftPoly_zero k a b

/-- Scalar homogeneity of `gaussRadauLeftPoly` in `(u, ua)`:
`gaussRadauLeftPoly k a b (c • u) (c * ua) = c • gaussRadauLeftPoly k a b u ua`. -/
theorem gaussRadauLeftPoly_smul (k : ℕ) (a b c : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    gaussRadauLeftPoly k a b (c • u) (c * ua) = c • gaussRadauLeftPoly k a b u ua := by
  rw [gaussRadauLeftPoly_def, gaussRadauLeftPoly_def, polyL2Proj_smul, smul_add,
    Polynomial.eval_smul, smul_eq_mul, ← mul_sub, ← Polynomial.smul_eq_C_mul,
    ← Polynomial.smul_eq_C_mul, smul_smul]

/-- Scalar homogeneity of `gaussRadauLeftProj` for `c : ℝ` and `u : ℝ → ℝ`:
`gaussRadauLeftProj k a b (c • u) = c • gaussRadauLeftProj k a b u`. -/
theorem gaussRadauLeftProj_smul (k : ℕ) (a b c : ℝ) (u : ℝ → ℝ) :
    gaussRadauLeftProj k a b (c • u) = c • gaussRadauLeftProj k a b u :=
  gaussRadauLeftPoly_smul k a b c u (u a)

/-- Negation compatibility of `gaussRadauLeftPoly`:
`gaussRadauLeftPoly k a b (-u) (-ua) = -gaussRadauLeftPoly k a b u ua`. -/
theorem gaussRadauLeftPoly_neg (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ua : ℝ) :
    gaussRadauLeftPoly k a b (-u) (-ua) = -gaussRadauLeftPoly k a b u ua := by
  simpa using gaussRadauLeftPoly_smul k a b (-1) u ua

/-- Negation compatibility of `gaussRadauLeftProj`:
`gaussRadauLeftProj k a b (-u) = -gaussRadauLeftProj k a b u`. -/
theorem gaussRadauLeftProj_neg (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauLeftProj k a b (-u) = -gaussRadauLeftProj k a b u :=
  gaussRadauLeftPoly_neg k a b u (u a)

/-- Additivity of `gaussRadauLeftPoly` in `(u, ua)` for functions `u`, `v` interval integrable
on `a..b`. -/
theorem gaussRadauLeftPoly_add (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) (ua va : ℝ) :
    gaussRadauLeftPoly k a b (u + v) (ua + va) =
      gaussRadauLeftPoly k a b u ua + gaussRadauLeftPoly k a b v va := by
  rw [gaussRadauLeftPoly_def, gaussRadauLeftPoly_def, gaussRadauLeftPoly_def,
    polyL2Proj_add k a b hu hv, Polynomial.eval_add]
  have hsub : ua + va - ((polyL2Proj k a b u).eval a + (polyL2Proj k a b v).eval a) =
      (ua - (polyL2Proj k a b u).eval a) + (va - (polyL2Proj k a b v).eval a) := by ring
  rw [hsub, Polynomial.C_add, add_mul]
  ring

/-- Additivity of `gaussRadauLeftProj` for functions `u`, `v` interval integrable on `a..b`. -/
theorem gaussRadauLeftProj_add (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) :
    gaussRadauLeftProj k a b (u + v) =
      gaussRadauLeftProj k a b u + gaussRadauLeftProj k a b v :=
  gaussRadauLeftPoly_add k a b hu hv (u a) (v a)

/-- Subtraction compatibility of `gaussRadauLeftPoly` in `(u, ua)` for functions `u`, `v`
interval integrable on `a..b`. -/
theorem gaussRadauLeftPoly_sub (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) (ua va : ℝ) :
    gaussRadauLeftPoly k a b (u - v) (ua - va) =
      gaussRadauLeftPoly k a b u ua - gaussRadauLeftPoly k a b v va := by
  rw [sub_eq_add_neg u v, sub_eq_add_neg ua va, gaussRadauLeftPoly_add k a b hu hv.neg,
    gaussRadauLeftPoly_neg, ← sub_eq_add_neg]

/-- Subtraction compatibility of `gaussRadauLeftProj` for functions `u`, `v` interval integrable
on `a..b`. -/
theorem gaussRadauLeftProj_sub (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) :
    gaussRadauLeftProj k a b (u - v) =
      gaussRadauLeftProj k a b u - gaussRadauLeftProj k a b v :=
  gaussRadauLeftPoly_sub k a b hu hv (u a) (v a)

/-- The right Gauss–Radau polynomial of `0` with right value `0` is `0`. -/
@[simp, grind =]
theorem gaussRadauRightPoly_zero (k : ℕ) (a b : ℝ) :
    gaussRadauRightPoly k a b 0 0 = 0 := by
  simp [gaussRadauRightPoly_def, polyL2Proj_zero]

/-- The right Gauss–Radau projection of the zero function is `0`. -/
@[simp, grind =]
theorem gaussRadauRightProj_zero (k : ℕ) (a b : ℝ) :
    gaussRadauRightProj k a b 0 = 0 :=
  gaussRadauRightPoly_zero k a b

/-- Scalar homogeneity of `gaussRadauRightPoly` in `(u, ub)`:
`gaussRadauRightPoly k a b (c • u) (c * ub) = c • gaussRadauRightPoly k a b u ub`. -/
theorem gaussRadauRightPoly_smul (k : ℕ) (a b c : ℝ) (u : ℝ → ℝ) (ub : ℝ) :
    gaussRadauRightPoly k a b (c • u) (c * ub) = c • gaussRadauRightPoly k a b u ub := by
  rw [gaussRadauRightPoly_def, gaussRadauRightPoly_def, polyL2Proj_smul, smul_add,
    Polynomial.eval_smul, smul_eq_mul]
  have hcoef : (-1 : ℝ) ^ k * (c * ub - c * (polyL2Proj k a b u).eval b) =
      c * ((-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b)) := by ring
  rw [hcoef, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, smul_smul]

/-- Scalar homogeneity of `gaussRadauRightProj` for `c : ℝ` and `u : ℝ → ℝ`:
`gaussRadauRightProj k a b (c • u) = c • gaussRadauRightProj k a b u`. -/
theorem gaussRadauRightProj_smul (k : ℕ) (a b c : ℝ) (u : ℝ → ℝ) :
    gaussRadauRightProj k a b (c • u) = c • gaussRadauRightProj k a b u :=
  gaussRadauRightPoly_smul k a b c u (u b)

/-- Negation compatibility of `gaussRadauRightPoly`:
`gaussRadauRightPoly k a b (-u) (-ub) = -gaussRadauRightPoly k a b u ub`. -/
theorem gaussRadauRightPoly_neg (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) (ub : ℝ) :
    gaussRadauRightPoly k a b (-u) (-ub) = -gaussRadauRightPoly k a b u ub := by
  simpa using gaussRadauRightPoly_smul k a b (-1) u ub

/-- Negation compatibility of `gaussRadauRightProj`:
`gaussRadauRightProj k a b (-u) = -gaussRadauRightProj k a b u`. -/
theorem gaussRadauRightProj_neg (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    gaussRadauRightProj k a b (-u) = -gaussRadauRightProj k a b u :=
  gaussRadauRightPoly_neg k a b u (u b)

/-- Additivity of `gaussRadauRightPoly` in `(u, ub)` for functions `u`, `v` interval integrable
on `a..b`. -/
theorem gaussRadauRightPoly_add (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) (ub vb : ℝ) :
    gaussRadauRightPoly k a b (u + v) (ub + vb) =
      gaussRadauRightPoly k a b u ub + gaussRadauRightPoly k a b v vb := by
  rw [gaussRadauRightPoly_def, gaussRadauRightPoly_def, gaussRadauRightPoly_def,
    polyL2Proj_add k a b hu hv, Polynomial.eval_add]
  have hsub : (-1 : ℝ) ^ k * (ub + vb - ((polyL2Proj k a b u).eval b + (polyL2Proj k a b v).eval b))
      = (-1 : ℝ) ^ k * (ub - (polyL2Proj k a b u).eval b) +
          (-1 : ℝ) ^ k * (vb - (polyL2Proj k a b v).eval b) := by ring
  rw [hsub, Polynomial.C_add, add_mul]
  ring

/-- Additivity of `gaussRadauRightProj` for functions `u`, `v` interval integrable on `a..b`. -/
theorem gaussRadauRightProj_add (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) :
    gaussRadauRightProj k a b (u + v) =
      gaussRadauRightProj k a b u + gaussRadauRightProj k a b v :=
  gaussRadauRightPoly_add k a b hu hv (u b) (v b)

/-- Subtraction compatibility of `gaussRadauRightPoly` in `(u, ub)` for functions `u`, `v`
interval integrable on `a..b`. -/
theorem gaussRadauRightPoly_sub (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) (ub vb : ℝ) :
    gaussRadauRightPoly k a b (u - v) (ub - vb) =
      gaussRadauRightPoly k a b u ub - gaussRadauRightPoly k a b v vb := by
  rw [sub_eq_add_neg u v, sub_eq_add_neg ub vb, gaussRadauRightPoly_add k a b hu hv.neg,
    gaussRadauRightPoly_neg, ← sub_eq_add_neg]

/-- Subtraction compatibility of `gaussRadauRightProj` for functions `u`, `v` interval integrable
on `a..b`. -/
theorem gaussRadauRightProj_sub (k : ℕ) (a b : ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hv : IntervalIntegrable v MeasureTheory.volume a b) :
    gaussRadauRightProj k a b (u - v) =
      gaussRadauRightProj k a b u - gaussRadauRightProj k a b v :=
  gaussRadauRightPoly_sub k a b hu hv (u b) (v b)

/-- Cellwise left Gauss–Radau broken polynomial projection on a 1D mesh `x : Fin (N + 1) → ℝ`. -/
@[expose]
noncomputable def brokenGaussRadauLeftProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ)
    (j : Fin N) : ℝ[X] :=
  gaussRadauLeftProj k (x j.castSucc) (x j.succ) u

theorem brokenGaussRadauLeftProj_def {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    brokenGaussRadauLeftProj k x u =
      fun j ↦ gaussRadauLeftProj k (x j.castSucc) (x j.succ) u := rfl

@[simp, grind =]
theorem brokenGaussRadauLeftProj_apply {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ)
    (j : Fin N) :
    brokenGaussRadauLeftProj k x u j = gaussRadauLeftProj k (x j.castSucc) (x j.succ) u := rfl

/-- Cellwise right Gauss–Radau broken polynomial projection on a 1D mesh `x : Fin (N + 1) → ℝ`. -/
@[expose]
noncomputable def brokenGaussRadauRightProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ)
    (j : Fin N) : ℝ[X] :=
  gaussRadauRightProj k (x j.castSucc) (x j.succ) u

theorem brokenGaussRadauRightProj_def {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    brokenGaussRadauRightProj k x u =
      fun j ↦ gaussRadauRightProj k (x j.castSucc) (x j.succ) u := rfl

@[simp, grind =]
theorem brokenGaussRadauRightProj_apply {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ)
    (j : Fin N) :
    brokenGaussRadauRightProj k x u j = gaussRadauRightProj k (x j.castSucc) (x j.succ) u := rfl

/-- `brokenGaussRadauLeftProj k x u` belongs to `IsBrokenPoly k`. -/
theorem isBrokenPoly_brokenGaussRadauLeftProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    IsBrokenPoly k (brokenGaussRadauLeftProj k x u) := fun j ↦
  gaussRadauLeftProj_mem_degreeLE k (x j.castSucc) (x j.succ) u

/-- `brokenGaussRadauRightProj k x u` belongs to `IsBrokenPoly k`. -/
theorem isBrokenPoly_brokenGaussRadauRightProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    IsBrokenPoly k (brokenGaussRadauRightProj k x u) := fun j ↦
  gaussRadauRightProj_mem_degreeLE k (x j.castSucc) (x j.succ) u

/-- On every cell `j`, `brokenGaussRadauLeftProj` interpolates `u` at the left cell endpoint. -/
@[grind =]
theorem cellLeftTrace_brokenGaussRadauLeftProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (u : ℝ → ℝ)
    (j : Fin N) :
    cellLeftTrace x (brokenGaussRadauLeftProj k x u) j = u (x j.castSucc) := by
  simp [cellLeftTrace_apply, brokenGaussRadauLeftProj_apply]

/-- On every cell `j` of an interval mesh `x`, `brokenGaussRadauRightProj` interpolates `u` at the
right cell endpoint. -/
theorem cellRightTrace_brokenGaussRadauRightProj {N : ℕ} (k : ℕ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (u : ℝ → ℝ) (j : Fin N) :
    cellRightTrace x (brokenGaussRadauRightProj k x u) j = u (x j.succ) :=
  eval_right_gaussRadauRightProj k (hx.lt_succ j) u

end GaussRadauProj

/-! ### Uniform `L^∞` stability and optimal `O((b - a)^{k+1})` `C^{k+1}` error bounds -/

section ErrorBounds

/-- Explicit `ℓ¹` coefficient upper bound on `[0, 1]` for `Quadrature.shiftedLegendreReal m`:
`∑_{j=0}^m C(m, j) C(m + j, m) ≥ 1`. -/
@[expose]
def shiftedLegendreBound (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((m + j).choose m : ℝ)

theorem shiftedLegendreBound_def (m : ℕ) :
    shiftedLegendreBound m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((m + j).choose m : ℝ) := rfl

private theorem one_le_shiftedLegendreBound (m : ℕ) : 1 ≤ shiftedLegendreBound m := by
  rw [shiftedLegendreBound_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, Nat.choose_self, mul_one]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem abs_eval_shiftedLegendreReal_le_of_mem_Icc (m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |(Quadrature.shiftedLegendreReal m).eval s| ≤ shiftedLegendreBound m := by
  have hdeg : (Quadrature.shiftedLegendreReal m).natDegree < m + 1 := by
    rw [Quadrature.natDegree_shiftedLegendreReal]; omega
  rw [Polynomial.eval_eq_sum_range' hdeg, shiftedLegendreBound_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg hs.1 j)]
  have hpow : s ^ j ≤ 1 := pow_le_one₀ hs.1 hs.2
  calc (m.choose j : ℝ) * ((m + j).choose m : ℝ) * s ^ j
      ≤ (m.choose j : ℝ) * ((m + j).choose m : ℝ) * 1 := by gcongr
    _ = (m.choose j : ℝ) * ((m + j).choose m : ℝ) := mul_one _

private theorem abs_eval_scaledShiftedLegendre_le (m : ℕ) {a b r : ℝ} (hab : a < b)
    (hr : r ∈ Set.Icc a b) :
    |(scaledShiftedLegendre m a b).eval r| ≤ shiftedLegendreBound m := by
  rw [eval_scaledShiftedLegendre]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine abs_eval_shiftedLegendreReal_le_of_mem_Icc m ⟨?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hba.le) (sub_nonneg.mpr hr.1)
  · rw [← div_eq_inv_mul]
    exact (div_le_one hba).mpr (sub_le_sub_right hr.2 a)

/-- Explicit uniform `L^∞` stability constant for the degree-`k` left and right Gauss–Radau
projections, depending only on the polynomial degree `k`. -/
@[expose]
def gaussRadauConst (k : ℕ) : ℝ :=
  (1 + shiftedLegendreBound k) *
      (∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2) +
    shiftedLegendreBound k

theorem gaussRadauConst_def (k : ℕ) :
    gaussRadauConst k =
      (1 + shiftedLegendreBound k) *
          (∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2) +
        shiftedLegendreBound k := rfl

/-- For every `k : ℕ`, `gaussRadauConst k` is strictly positive (`1 ≤ gaussRadauConst k`). -/
theorem gaussRadauConst_pos (k : ℕ) : 0 < gaussRadauConst k := by
  rw [gaussRadauConst_def]
  have hBk : 1 ≤ shiftedLegendreBound k := one_le_shiftedLegendreBound k
  have hsum : 0 ≤ ∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  have hprod : 0 ≤ (1 + shiftedLegendreBound k) *
      ∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2 :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem abs_eval_polyL2Proj_le (k : ℕ) {a b M : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_bound : ∀ r ∈ Set.Icc a b, |u r| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |(polyL2Proj k a b u).eval r| ≤
      (∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu_bound a (Set.left_mem_Icc.mpr hab.le))
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [polyL2Proj_def, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hBm : 0 ≤ shiftedLegendreBound m := zero_le_one.trans (one_le_shiftedLegendreBound m)
  have hint_bound : |∫ τ in a..b, u τ * (scaledShiftedLegendre m a b).eval τ| ≤
      (b - a) * (M * shiftedLegendreBound m) := by
    have hcont_prod : ContinuousOn (fun τ ↦ |u τ * (scaledShiftedLegendre m a b).eval τ|)
        (Set.Icc a b) :=
      (hu_cont.mul (poly_eval_continuous' _).continuousOn).abs
    calc |∫ τ in a..b, u τ * (scaledShiftedLegendre m a b).eval τ|
        ≤ ∫ τ in a..b, |u τ * (scaledShiftedLegendre m a b).eval τ| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ _τ in a..b, M * shiftedLegendreBound m := by
          refine intervalIntegral.integral_mono_on hab.le
            (hcont_prod.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const fun τ hτ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hu_bound τ hτ) (abs_eval_scaledShiftedLegendre_le m hab hτ)
            (abs_nonneg _) hM0
      _ = (b - a) * (M * shiftedLegendreBound m) := by
          simp [smul_eq_mul]; ring
  have hcoef_pos : 0 ≤ (2 * (m : ℝ) + 1) / (b - a) := div_nonneg (by positivity) hba.le
  rw [abs_mul, abs_mul, abs_of_nonneg hcoef_pos]
  have hcoef_le : ((2 * (m : ℝ) + 1) / (b - a)) *
      |∫ τ in a..b, u τ * (scaledShiftedLegendre m a b).eval τ| ≤
      (2 * (m : ℝ) + 1) * shiftedLegendreBound m * M := by
    calc ((2 * (m : ℝ) + 1) / (b - a)) *
            |∫ τ in a..b, u τ * (scaledShiftedLegendre m a b).eval τ|
        ≤ ((2 * (m : ℝ) + 1) / (b - a)) * ((b - a) * (M * shiftedLegendreBound m)) :=
          mul_le_mul_of_nonneg_left hint_bound hcoef_pos
      _ = (2 * (m : ℝ) + 1) * shiftedLegendreBound m * M := by
          field_simp [hba.ne']
  calc ((2 * (m : ℝ) + 1) / (b - a)) *
          |∫ τ in a..b, u τ * (scaledShiftedLegendre m a b).eval τ| *
          |(scaledShiftedLegendre m a b).eval r|
      ≤ ((2 * (m : ℝ) + 1) * shiftedLegendreBound m * M) * shiftedLegendreBound m :=
        mul_le_mul hcoef_le (abs_eval_scaledShiftedLegendre_le m hab hr) (abs_nonneg _)
          (by positivity)
    _ = (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2 * M := by ring

/-- **Uniform `L^∞([a, b])` stability of `gaussRadauLeftProj`**: if `u` is continuous on `[a, b]`
(`a < b`) and `|u r| ≤ M` on `[a, b]`, then `|(gaussRadauLeftProj k a b u).eval r| ≤
gaussRadauConst k * M` for all `r ∈ [a, b]`. -/
theorem abs_eval_gaussRadauLeftProj_le (k : ℕ) {a b M : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_bound : ∀ r ∈ Set.Icc a b, |u r| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |(gaussRadauLeftProj k a b u).eval r| ≤ gaussRadauConst k * M := by
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu_bound a ha_mem)
  let S : ℝ := ∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hPr : |(polyL2Proj k a b u).eval r| ≤ S * M :=
    abs_eval_polyL2Proj_le k hab hu_cont hu_bound hr
  have hPa : |(polyL2Proj k a b u).eval a| ≤ S * M :=
    abs_eval_polyL2Proj_le k hab hu_cont hu_bound ha_mem
  have hLr : |(scaledShiftedLegendre k a b).eval r| ≤ shiftedLegendreBound k :=
    abs_eval_scaledShiftedLegendre_le k hab hr
  rw [gaussRadauLeftProj_def, gaussRadauLeftPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, gaussRadauConst_def]
  calc |(polyL2Proj k a b u).eval r +
          (u a - (polyL2Proj k a b u).eval a) * (scaledShiftedLegendre k a b).eval r|
      ≤ |(polyL2Proj k a b u).eval r| +
          |(u a - (polyL2Proj k a b u).eval a) * (scaledShiftedLegendre k a b).eval r| :=
        abs_add_le _ _
    _ = |(polyL2Proj k a b u).eval r| +
          |u a - (polyL2Proj k a b u).eval a| * |(scaledShiftedLegendre k a b).eval r| := by
        rw [abs_mul]
    _ ≤ S * M + (M + S * M) * shiftedLegendreBound k := by
        have hdiff : |u a - (polyL2Proj k a b u).eval a| ≤ M + S * M :=
          (abs_sub _ _).trans (add_le_add (hu_bound a ha_mem) hPa)
        exact add_le_add hPr
          (mul_le_mul hdiff hLr (abs_nonneg _) (add_nonneg hM0 (mul_nonneg hS0 hM0)))
    _ = ((1 + shiftedLegendreBound k) * S + shiftedLegendreBound k) * M := by ring

/-- **Uniform `L^∞([a, b])` stability of `gaussRadauRightProj`**: if `u` is continuous on `[a, b]`
(`a < b`) and `|u r| ≤ M` on `[a, b]`, then `|(gaussRadauRightProj k a b u).eval r| ≤
gaussRadauConst k * M` for all `r ∈ [a, b]`. -/
theorem abs_eval_gaussRadauRightProj_le (k : ℕ) {a b M : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_bound : ∀ r ∈ Set.Icc a b, |u r| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |(gaussRadauRightProj k a b u).eval r| ≤ gaussRadauConst k * M := by
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu_bound b hb_mem)
  let S : ℝ := ∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) * shiftedLegendreBound m ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hPr : |(polyL2Proj k a b u).eval r| ≤ S * M :=
    abs_eval_polyL2Proj_le k hab hu_cont hu_bound hr
  have hPb : |(polyL2Proj k a b u).eval b| ≤ S * M :=
    abs_eval_polyL2Proj_le k hab hu_cont hu_bound hb_mem
  have hLr : |(scaledShiftedLegendre k a b).eval r| ≤ shiftedLegendreBound k :=
    abs_eval_scaledShiftedLegendre_le k hab hr
  rw [gaussRadauRightProj_def, gaussRadauRightPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, gaussRadauConst_def]
  calc |(polyL2Proj k a b u).eval r +
          (-1 : ℝ) ^ k * (u b - (polyL2Proj k a b u).eval b) *
            (scaledShiftedLegendre k a b).eval r|
      ≤ |(polyL2Proj k a b u).eval r| +
          |(-1 : ℝ) ^ k * (u b - (polyL2Proj k a b u).eval b) *
            (scaledShiftedLegendre k a b).eval r| := abs_add_le _ _
    _ = |(polyL2Proj k a b u).eval r| +
          |u b - (polyL2Proj k a b u).eval b| * |(scaledShiftedLegendre k a b).eval r| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ S * M + (M + S * M) * shiftedLegendreBound k := by
        have hdiff : |u b - (polyL2Proj k a b u).eval b| ≤ M + S * M :=
          (abs_sub _ _).trans (add_le_add (hu_bound b hb_mem) hPb)
        exact add_le_add hPr
          (mul_le_mul hdiff hLr (abs_nonneg _) (add_nonneg hM0 (mul_nonneg hS0 hM0)))
    _ = ((1 + shiftedLegendreBound k) * S + shiftedLegendreBound k) * M := by ring

private noncomputable def taylorPolyIcc (u : ℝ → ℝ) (k : ℕ) (a b : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j u (Set.Icc a b) a) *
      (Polynomial.X - Polynomial.C a) ^ j

private theorem taylorPolyIcc_mem_degreeLE (u : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    taylorPolyIcc u k a b ∈ Polynomial.degreeLE ℝ k := by
  dsimp only [taylorPolyIcc]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr ?_)
  refine Polynomial.degree_le_of_natDegree_le ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left j hsub).trans (by omega))

private theorem eval_taylorPolyIcc (u : ℝ → ℝ) (k : ℕ) (a b r : ℝ) :
    (taylorPolyIcc u k a b).eval r = taylorWithinEval u k (Set.Icc a b) a r := by
  rw [taylor_within_apply]
  dsimp only [taylorPolyIcc]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]
  ring

private theorem abs_sub_taylorPolyIcc_le (k : ℕ) {a b M : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) u (Set.Icc a b) τ| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |u r - (taylorPolyIcc u k a b).eval r| ≤
      M / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hderiv a (Set.left_mem_Icc.mpr hab.le))
  rw [eval_taylorPolyIcc]
  rcases eq_or_lt_of_le hr.1 with hre | hra
  · rw [← hre, taylorWithinEval_self, sub_self, abs_zero]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    positivity
  · have hu_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    let g : ℝ → ℝ := fun y ↦ taylorWithinEval u k (Set.Icc a b) y r
    let g' : ℝ → ℝ := fun y ↦
      ((k.factorial : ℝ)⁻¹ * (r - y) ^ k) * iteratedDerivWithin (k + 1) u (Set.Icc a b) y
    have hsub_Icc : Set.Icc a r ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hr.2
    have hg_cont : ContinuousOn g (Set.Icc a r) :=
      (continuousOn_taylorWithinEval hu_uniq hu.of_succ).mono hsub_Icc
    have hdiff_k : DifferentiableOn ℝ (iteratedDerivWithin k u (Set.Icc a b)) (Set.Icc a b) :=
      hu.differentiableOn_iteratedDerivWithin (mod_cast k.lt_succ_self) hu_uniq
    have hg_deriv : ∀ y ∈ Set.Ioo a r, HasDerivAt g (g' y) y := fun y hy ↦ by
      have hy_ab : y ∈ Set.Ioo a b := ⟨hy.1, lt_of_lt_of_le hy.2 hr.2⟩
      simpa only [g, g', smul_eq_mul] using
        taylorWithinEval_hasDerivAt_Ioo r hy_ab hu.of_succ
          (hdiff_k.mono Set.Ioo_subset_Icc_self)
    have hg'_cont : ContinuousOn g' (Set.Icc a r) := by
      have hiter_cont : ContinuousOn (iteratedDerivWithin (k + 1) u (Set.Icc a b)) (Set.Icc a b) :=
        hu.continuousOn_iteratedDerivWithin (by norm_cast) hu_uniq
      exact ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow k)).mul
        (hiter_cont.mono hsub_Icc))
    have hftc : (∫ y in a..r, g' y) = u r - taylorWithinEval u k (Set.Icc a b) a r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hra.le hg_cont hg_deriv
        (hg'_cont.intervalIntegrable_of_Icc hra.le)]
      simp [g, taylorWithinEval_self]
    have hpow_int : (∫ y in a..r, (r - y) ^ k) = (r - a) ^ (k + 1) / ((k : ℝ) + 1) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hprim : ∀ y : ℝ,
          HasDerivAt (fun t ↦ -((r - t) ^ (k + 1) / ((k : ℝ) + 1))) ((r - y) ^ k) y :=
        fun y ↦ by
          have hsub_d : HasDerivAt (fun t : ℝ ↦ r - t) (-1) y := by
            simpa using (hasDerivAt_id y).const_sub r
          convert ((hsub_d.pow (k + 1)).div_const ((k : ℝ) + 1)).neg using 1
          push_cast; field_simp [hk1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
        (Continuous.intervalIntegrable (by fun_prop) a r)]
      simp
    rw [← hftc]
    calc |∫ y in a..r, g' y|
        ≤ ∫ y in a..r, |g' y| := intervalIntegral.abs_integral_le_integral_abs hra.le
      _ ≤ ∫ y in a..r, ((k.factorial : ℝ)⁻¹ * M) * (r - y) ^ k := by
          refine intervalIntegral.integral_mono_on hra.le
            (hg'_cont.abs.intervalIntegrable_of_Icc hra.le)
            (Continuous.intervalIntegrable (by fun_prop) a r) fun y hy ↦ ?_
          dsimp only [g']
          have hry : 0 ≤ r - y := sub_nonneg.mpr hy.2
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
            abs_of_nonneg (pow_nonneg hry k)]
          calc (k.factorial : ℝ)⁻¹ * (r - y) ^ k *
                  |iteratedDerivWithin (k + 1) u (Set.Icc a b) y|
              ≤ (k.factorial : ℝ)⁻¹ * (r - y) ^ k * M := by
                gcongr; exact hderiv y (hsub_Icc hy)
            _ = ((k.factorial : ℝ)⁻¹ * M) * (r - y) ^ k := by ring
      _ = ((k.factorial : ℝ)⁻¹ * M) * ((r - a) ^ (k + 1) / ((k : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul, hpow_int]
      _ = M / ((k + 1).factorial : ℝ) * (r - a) ^ (k + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfac, hk1]
      _ ≤ M / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1) := by
          gcongr
          exact hr.2

/-- **Optimal `O((b - a)^{k+1})` uniform error bound for `gaussRadauLeftProj`**: for `1 ≤ k`,
`a < b`, and `u ∈ C^{k+1}([a, b])` with `|u^{(k+1)}(τ)| ≤ M` on `[a, b]`, every `r ∈ [a, b]`
satisfies
`|(gaussRadauLeftProj k a b u).eval r - u r| ≤
  ((1 + gaussRadauConst k) / (k + 1).factorial) * M * (b - a) ^ (k + 1)`. -/
theorem abs_eval_gaussRadauLeftProj_sub_le {k : ℕ} (hk : 1 ≤ k) {a b M : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (k + 1) u (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) u (Set.Icc a b) τ| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |(gaussRadauLeftProj k a b u).eval r - u r| ≤
      ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * (b - a) ^ (k + 1) := by
  let T : ℝ[X] := taylorPolyIcc u k a b
  let e : ℝ → ℝ := u - fun τ ↦ T.eval τ
  let B : ℝ := M / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)
  have hu_cont : ContinuousOn u (Set.Icc a b) := hu.continuousOn
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    hu_cont.sub (poly_eval_continuous' T).continuousOn
  have he_bound : ∀ τ ∈ Set.Icc a b, |e τ| ≤ B := fun τ hτ ↦
    abs_sub_taylorPolyIcc_le k hab hu hderiv hτ
  have hproj_sub : gaussRadauLeftProj k a b e = gaussRadauLeftProj k a b u - T := by
    rw [gaussRadauLeftProj_sub k a b (hu_cont.intervalIntegrable_of_Icc hab.le)
      ((poly_eval_continuous' T).intervalIntegrable a b),
      gaussRadauLeftProj_poly_eq hk hab (taylorPolyIcc_mem_degreeLE u k a b)]
  have hdecomp : (gaussRadauLeftProj k a b u).eval r - u r =
      (gaussRadauLeftProj k a b e).eval r - e r := by
    have hev := congrArg (Polynomial.eval r) hproj_sub
    simp only [Polynomial.eval_sub] at hev
    dsimp only [e, Pi.sub_apply]
    linarith
  rw [hdecomp]
  calc |(gaussRadauLeftProj k a b e).eval r - e r|
      ≤ |(gaussRadauLeftProj k a b e).eval r| + |e r| := abs_sub _ _
    _ ≤ gaussRadauConst k * B + B :=
        add_le_add (abs_eval_gaussRadauLeftProj_le k hab he_cont he_bound hr) (he_bound r hr)
    _ = ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * (b - a) ^ (k + 1) := by
        dsimp only [B]; ring

/-- **Optimal `O((b - a)^{k+1})` uniform error bound for `gaussRadauRightProj`**: for `1 ≤ k`,
`a < b`, and `u ∈ C^{k+1}([a, b])` with `|u^{(k+1)}(τ)| ≤ M` on `[a, b]`, every `r ∈ [a, b]`
satisfies
`|(gaussRadauRightProj k a b u).eval r - u r| ≤
  ((1 + gaussRadauConst k) / (k + 1).factorial) * M * (b - a) ^ (k + 1)`. -/
theorem abs_eval_gaussRadauRightProj_sub_le {k : ℕ} (hk : 1 ≤ k) {a b M : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (k + 1) u (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) u (Set.Icc a b) τ| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc a b) :
    |(gaussRadauRightProj k a b u).eval r - u r| ≤
      ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * (b - a) ^ (k + 1) := by
  let T : ℝ[X] := taylorPolyIcc u k a b
  let e : ℝ → ℝ := u - fun τ ↦ T.eval τ
  let B : ℝ := M / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)
  have hu_cont : ContinuousOn u (Set.Icc a b) := hu.continuousOn
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    hu_cont.sub (poly_eval_continuous' T).continuousOn
  have he_bound : ∀ τ ∈ Set.Icc a b, |e τ| ≤ B := fun τ hτ ↦
    abs_sub_taylorPolyIcc_le k hab hu hderiv hτ
  have hproj_sub : gaussRadauRightProj k a b e = gaussRadauRightProj k a b u - T := by
    rw [gaussRadauRightProj_sub k a b (hu_cont.intervalIntegrable_of_Icc hab.le)
      ((poly_eval_continuous' T).intervalIntegrable a b),
      gaussRadauRightProj_poly_eq hk hab (taylorPolyIcc_mem_degreeLE u k a b)]
  have hdecomp : (gaussRadauRightProj k a b u).eval r - u r =
      (gaussRadauRightProj k a b e).eval r - e r := by
    have hev := congrArg (Polynomial.eval r) hproj_sub
    simp only [Polynomial.eval_sub] at hev
    dsimp only [e, Pi.sub_apply]
    linarith
  rw [hdecomp]
  calc |(gaussRadauRightProj k a b e).eval r - e r|
      ≤ |(gaussRadauRightProj k a b e).eval r| + |e r| := abs_sub _ _
    _ ≤ gaussRadauConst k * B + B :=
        add_le_add (abs_eval_gaussRadauRightProj_le k hab he_cont he_bound hr) (he_bound r hr)
    _ = ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * (b - a) ^ (k + 1) := by
        dsimp only [B]; ring

/-- Cellwise `O((meshStep x j)^{k+1})` approximation bound for `brokenGaussRadauLeftProj` on a 1D
interval mesh `x`. -/
theorem abs_eval_brokenGaussRadauLeftProj_sub_le {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {j : Fin N} {M : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u (meshCell x j))
    (hderiv : ∀ τ ∈ meshCell x j, |iteratedDerivWithin (k + 1) u (meshCell x j) τ| ≤ M)
    {r : ℝ} (hr : r ∈ meshCell x j) :
    |(brokenGaussRadauLeftProj k x u j).eval r - u r| ≤
      ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * meshStep x j ^ (k + 1) :=
  abs_eval_gaussRadauLeftProj_sub_le hk (hx.lt_succ j) hu hderiv hr

/-- Cellwise `O((meshStep x j)^{k+1})` approximation bound for `brokenGaussRadauRightProj` on a 1D
interval mesh `x`. -/
theorem abs_eval_brokenGaussRadauRightProj_sub_le {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {j : Fin N} {M : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u (meshCell x j))
    (hderiv : ∀ τ ∈ meshCell x j, |iteratedDerivWithin (k + 1) u (meshCell x j) τ| ≤ M)
    {r : ℝ} (hr : r ∈ meshCell x j) :
    |(brokenGaussRadauRightProj k x u j).eval r - u r| ≤
      ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * meshStep x j ^ (k + 1) :=
  abs_eval_gaussRadauRightProj_sub_le hk (hx.lt_succ j) hu hderiv hr

end ErrorBounds

/-! ### Explicit `k = 1` projections and degree-`(k + 1)` sharpness witnesses -/

section Sharpness

/-- Explicit closed-form formula for the `P_1` left Gauss–Radau polynomial on `[0, 1]`:
`gaussRadauLeftPoly 1 0 1 u ua = C ua + C (2 * (∫ r in 0..1, u r - ua)) * X`. -/
theorem gaussRadauLeftPoly_one_unit_eq {u : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume 0 1) (ua : ℝ) :
    gaussRadauLeftPoly 1 0 1 u ua =
      Polynomial.C ua + Polynomial.C (2 * ((∫ r in (0 : ℝ)..1, u r) - ua)) * Polynomial.X := by
  let p : ℝ[X] :=
    Polynomial.C ua + Polynomial.C (2 * ((∫ r in (0 : ℝ)..1, u r) - ua)) * Polynomial.X
  have hp_deg : p ∈ Polynomial.degreeLE ℝ 1 := by
    refine Submodule.add_mem _ (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans ?_)) ?_
    · exact WithBot.coe_le_coe.mpr (Nat.zero_le 1)
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le)
  have hp_left : p.eval 0 = ua := by simp [p]
  have hp_ortho : ∀ ψ ∈ Polynomial.degreeLE ℝ (0 : ℕ),
      (∫ r in (0 : ℝ)..1, p.eval r * ψ.eval r) = ∫ r in (0 : ℝ)..1, u r * ψ.eval r := by
    intro ψ hψ
    have hψ_const : ψ = Polynomial.C (ψ.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hψ)))
    rw [hψ_const]
    simp only [Polynomial.eval_C]
    have hlin : (∫ r in (0 : ℝ)..1, p.eval r) = ∫ r in (0 : ℝ)..1, u r := by
      let c₁ : ℝ := 2 * ((∫ r in (0 : ℝ)..1, u r) - ua)
      have hderiv : ∀ r : ℝ,
          HasDerivAt (fun t : ℝ ↦ ua * t + c₁ * (t ^ 2 / 2)) (p.eval r) r := fun r ↦ by
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have h1 : HasDerivAt (fun t : ℝ ↦ ua * t) ua r := by
          simpa using (hasDerivAt_id r).const_mul ua
        have h2 : HasDerivAt (fun t : ℝ ↦ c₁ * (t ^ 2 / 2)) (c₁ * r) r := by
          convert ((hasDerivAt_pow 2 r).div_const 2).const_mul c₁ using 1
          push_cast; ring
        convert h1.add h2 using 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        ((poly_eval_continuous' p).intervalIntegrable 0 1)]
      dsimp only [c₁]; ring
    have hmul_p : (∫ r in (0 : ℝ)..1, p.eval r * ψ.coeff 0) =
        (∫ r in (0 : ℝ)..1, p.eval r) * ψ.coeff 0 := intervalIntegral.integral_mul_const _ _
    have hmul_u : (∫ r in (0 : ℝ)..1, u r * ψ.coeff 0) =
        (∫ r in (0 : ℝ)..1, u r) * ψ.coeff 0 := intervalIntegral.integral_mul_const _ _
    rw [hmul_p, hmul_u, hlin]
  exact (eq_gaussRadauLeftPoly_of_ortho_of_eval_left le_rfl zero_lt_one hu hp_deg hp_left
    hp_ortho).symm

/-- Non-vacuity witness: on `[0, 1]`, the `P_1` left Gauss–Radau projection of `r ↦ r^2` equals
`(2 / 3) X`. -/
theorem gaussRadauLeftProj_one_unit_sq :
    gaussRadauLeftProj 1 0 1 (fun r ↦ r ^ 2) = Polynomial.C (2 / 3 : ℝ) * Polynomial.X := by
  have hint : (∫ r in (0 : ℝ)..1, r ^ 2) = 1 / 3 := by
    have hderiv : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (r ^ 2) r := fun r ↦ by
      convert (hasDerivAt_pow 3 r).div_const 3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  rw [gaussRadauLeftProj_def,
    gaussRadauLeftPoly_one_unit_eq ((continuous_pow 2).intervalIntegrable 0 1), hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_add, sub_zero]
  congr 2
  norm_num

/-- Non-vacuity witness: on `[0, 1]`, the `P_1` right Gauss–Radau projection of `r ↦ r^2` equals
`-1 / 3 + (4 / 3) X`. -/
theorem gaussRadauRightProj_one_unit_sq :
    gaussRadauRightProj 1 0 1 (fun r ↦ r ^ 2) =
      Polynomial.C (-1 / 3 : ℝ) + Polynomial.C (4 / 3 : ℝ) * Polynomial.X := by
  let p : ℝ[X] := Polynomial.C (-1 / 3 : ℝ) + Polynomial.C (4 / 3 : ℝ) * Polynomial.X
  have hp_deg : p ∈ Polynomial.degreeLE ℝ 1 := by
    refine Submodule.add_mem _ (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans ?_)) ?_
    · exact WithBot.coe_le_coe.mpr (Nat.zero_le 1)
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le)
  have hp_right : p.eval 1 = (1 : ℝ) ^ 2 := by simp [p]; norm_num
  have hp_ortho : ∀ ψ ∈ Polynomial.degreeLE ℝ (0 : ℕ),
      (∫ r in (0 : ℝ)..1, p.eval r * ψ.eval r) = ∫ r in (0 : ℝ)..1, r ^ 2 * ψ.eval r := by
    intro ψ hψ
    have hψ_const : ψ = Polynomial.C (ψ.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hψ)))
    rw [hψ_const]
    simp only [Polynomial.eval_C]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    congr 1
    have hp_int : (∫ r in (0 : ℝ)..1, p.eval r) = 1 / 3 := by
      have hderiv : ∀ r : ℝ,
          HasDerivAt (fun t : ℝ ↦ (-1 / 3 : ℝ) * t + (2 / 3 : ℝ) * t ^ 2) (p.eval r) r := fun r ↦ by
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have h1 : HasDerivAt (fun t : ℝ ↦ (-1 / 3 : ℝ) * t) (-1 / 3 : ℝ) r := by
          simpa using (hasDerivAt_id r).const_mul (-1 / 3 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 2) ((4 / 3 : ℝ) * r) r := by
          convert (hasDerivAt_pow 2 r).const_mul (2 / 3 : ℝ) using 1
          push_cast; ring
        convert h1.add h2 using 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        ((poly_eval_continuous' p).intervalIntegrable 0 1)]
      norm_num
    have hsq_int : (∫ r in (0 : ℝ)..1, r ^ 2) = 1 / 3 := by
      have hderiv : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (r ^ 2) r := fun r ↦ by
        convert (hasDerivAt_pow 3 r).div_const 3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        ((continuous_pow 2).intervalIntegrable 0 1)]
      norm_num
    rw [hp_int, hsq_int]
  exact (eq_gaussRadauRightPoly_of_ortho_of_eval_right le_rfl zero_lt_one
    ((continuous_pow 2).intervalIntegrable 0 1) hp_deg hp_right hp_ortho).symm

/-- **Degree-`(k + 1)` polynomial reproduction sharpness for `gaussRadauLeftProj`**: for every
`k : ℕ`, `gaussRadauLeftProj k 0 1 (fun r ↦ r ^ (k + 1)) ≠ Polynomial.X ^ (k + 1)`. -/
theorem gaussRadauLeftProj_pow_succ_ne (k : ℕ) :
    gaussRadauLeftProj k 0 1 (fun r ↦ r ^ (k + 1)) ≠ Polynomial.X ^ (k + 1) := by
  intro hEq
  have hle := natDegree_gaussRadauLeftProj_le k 0 1 (fun r ↦ r ^ (k + 1))
  rw [hEq, Polynomial.natDegree_X_pow] at hle
  omega

/-- **Degree-`(k + 1)` polynomial reproduction sharpness for `gaussRadauRightProj`**: for every
`k : ℕ`, `gaussRadauRightProj k 0 1 (fun r ↦ r ^ (k + 1)) ≠ Polynomial.X ^ (k + 1)`. -/
theorem gaussRadauRightProj_pow_succ_ne (k : ℕ) :
    gaussRadauRightProj k 0 1 (fun r ↦ r ^ (k + 1)) ≠ Polynomial.X ^ (k + 1) := by
  intro hEq
  have hle := natDegree_gaussRadauRightProj_le k 0 1 (fun r ↦ r ^ (k + 1))
  rw [hEq, Polynomial.natDegree_X_pow] at hle
  omega

/-- **Pointwise degree-`(k + 1)` sharpness on `[0, 1]`**: for every `k : ℕ`, there exists a point
`r ∈ [0, 1]` at which `(gaussRadauLeftProj k 0 1 (fun τ ↦ τ ^ (k + 1))).eval r ≠ r ^ (k + 1)`. -/
theorem exists_eval_gaussRadauLeftProj_pow_succ_ne (k : ℕ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (gaussRadauLeftProj k 0 1 (fun τ ↦ τ ^ (k + 1))).eval r ≠ r ^ (k + 1) := by
  by_contra hall
  push Not at hall
  let d : ℝ[X] := gaussRadauLeftProj k 0 1 (fun τ ↦ τ ^ (k + 1)) - Polynomial.X ^ (k + 1)
  have hint0 : (∫ r in (0 : ℝ)..1, d.eval r ^ 2) = 0 := by
    have hcongr : (∫ r in (0 : ℝ)..1, d.eval r ^ 2) = ∫ _r in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hr
        simp [d, hall r hr]
    rw [hcongr, intervalIntegral.integral_zero]
  have hd0 : d = 0 := eq_zero_of_integral_sq_eq_zero zero_lt_one hint0
  exact gaussRadauLeftProj_pow_succ_ne k (sub_eq_zero.mp hd0)

end Sharpness

end NumericalAnalysis.DiscontinuousGalerkin
