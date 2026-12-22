module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.TietzeExtension

/-!
# Multivariate Lower-Set Polynomial Interpolation: Lebesgue Constants and Quasi-Optimality

This module develops the uniform-norm operator theory of multivariate polynomial interpolation on
finite lower-set grids in the cube `[-1, 1]^d`, including continuous evaluation on `[-1, 1]^d`,
univariate prefix Lebesgue functions and constants, the continuous linear box and lower-set
interpolation operators, the staircase operator representation, exact tensor-product Lebesgue
constant factorization, the Dyn–Floater combination Lebesgue bound, existence of best uniform
approximants in `polySpace A`, and Lebesgue quasi-optimality.

## Main declarations

* `LowerGrid.evalOnCube`: continuous evaluation of multivariate polynomials on
  `Fin d → Set.Icc (-1 : ℝ) 1`.
* `LowerGrid.univariateLebesgueFunction` and `LowerGrid.univariateLebesgueConstant`: univariate
  prefix Lebesgue functions and Lebesgue constants `L_i(a)` on `[-1, 1]`, bridged to
  `Lagrange.lebesgueConstant`.
* `LowerGrid.boxInterpOp` and `LowerGrid.lowerInterpOp`: continuous linear box and lower-set
  interpolation operators on `C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)`, with range membership
  `LowerGrid.lowerInterpOp_mem_range_polySpace`, nodal interpolation
  `LowerGrid.lowerInterpOp_apply_node`, Dyn–Floater combination identity
  `LowerGrid.lowerInterpOp_eq_combSum`, and staircase inclusion–exclusion identity
  `LowerGrid.lowerInterpOp_eq_staircaseSum`.
* `LowerGrid.lebesgueConstant`, `LowerGrid.lebesgueConstant_boxFinset`, and
  `LowerGrid.lebesgueConstant_le_combSum`: multivariate Lebesgue constant `Λ(P_A) = ‖I_A‖`, exact
  box factorization `∏ i, L_i(a_i)`, and combination Lebesgue bound.
* `LowerGrid.bestApproxError`, `LowerGrid.exists_bestApprox`, and
  `LowerGrid.norm_sub_lowerInterpOp_le`: best uniform approximation error in `polySpace A`,
  attainment, and Lebesgue quasi-optimality.
-/

public section

open scoped Polynomial

namespace LowerGrid

/-! ### 1. Continuous evaluation on `[-1, 1]^d` and univariate prefix Lebesgue constants -/

/-- Continuity of multivariate polynomial evaluation on `Fin d → Set.Icc (-1 : ℝ) 1`. -/
theorem continuous_eval_mvPolynomial {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → Set.Icc (-1 : ℝ) 1 ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous fun _ : Fin d → Set.Icc (-1 : ℝ) 1 ↦ a)
  | add p q hp hq => simp only [map_add]; fun_prop
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; fun_prop

/-- Continuous evaluation of a multivariate polynomial `q` on the cube `[-1, 1]^d`. -/
def evalOnCube {d : ℕ} (q : MvPolynomial (Fin d) ℝ) : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) q, continuous_eval_mvPolynomial q⟩

/-- Definitional unfolding of `LowerGrid.evalOnCube`. -/
theorem evalOnCube_def {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    evalOnCube q =
      ⟨fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) q, continuous_eval_mvPolynomial q⟩ := by rfl

@[simp, grind =]
theorem evalOnCube_apply {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    evalOnCube q x = MvPolynomial.eval (fun i ↦ (x i : ℝ)) q := by rfl

@[simp]
theorem evalOnCube_zero (d : ℕ) : evalOnCube (0 : MvPolynomial (Fin d) ℝ) = 0 := by ext; simp

@[simp]
theorem evalOnCube_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    evalOnCube (p + q) = evalOnCube p + evalOnCube q := by ext; simp

@[simp]
theorem evalOnCube_smul {d : ℕ} (c : ℝ) (q : MvPolynomial (Fin d) ℝ) :
    evalOnCube (c • q) = c • evalOnCube q := by ext; simp

/-- The univariate Lebesgue function `x ↦ ∑ k : Fin a, |ℓ_k(x)|` for the first `a` nodes of `p`. -/
noncomputable def univariateLebesgueFunction (p : ℕ → ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin a, |(univariateLagrangeBasis p a k).eval x|

/-- Definitional unfolding of `LowerGrid.univariateLebesgueFunction`. -/
theorem univariateLebesgueFunction_def (p : ℕ → ℝ) (a : ℕ) (x : ℝ) :
    univariateLebesgueFunction p a x =
      ∑ k : Fin a, |(univariateLagrangeBasis p a k).eval x| := by rfl

/-- The univariate Lebesgue function is nonnegative everywhere. -/
theorem univariateLebesgueFunction_nonneg (p : ℕ → ℝ) (a : ℕ) (x : ℝ) :
    0 ≤ univariateLebesgueFunction p a x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem continuous_univariateLebesgueFunction (p : ℕ → ℝ) (a : ℕ) :
    Continuous (univariateLebesgueFunction p a) := by
  unfold univariateLebesgueFunction; fun_prop

@[simp, grind =]
theorem univariateLebesgueFunction_zero (p : ℕ → ℝ) (x : ℝ) :
    univariateLebesgueFunction p 0 x = 0 := by simp [univariateLebesgueFunction_def]

@[simp, grind =]
theorem univariateLebesgueFunction_one (p : ℕ → ℝ) (x : ℝ) :
    univariateLebesgueFunction p 1 x = 1 := by
  simp [univariateLebesgueFunction_def, univariateLagrangeBasis_def, Lagrange.basis]

/-- The univariate prefix Lebesgue constant `L(a) = sup_{x ∈ [-1, 1]} ∑_{k < a} |ℓ_k(x)|`. -/
noncomputable def univariateLebesgueConstant (p : ℕ → ℝ) (a : ℕ) : ℝ :=
  sSup (univariateLebesgueFunction p a '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `LowerGrid.univariateLebesgueConstant`. -/
theorem univariateLebesgueConstant_def (p : ℕ → ℝ) (a : ℕ) :
    univariateLebesgueConstant p a =
      sSup (univariateLebesgueFunction p a '' Set.Icc (-1 : ℝ) 1) := by rfl

/-- Pointwise upper bound on the univariate Lebesgue function by `univariateLebesgueConstant`. -/
theorem le_univariateLebesgueConstant (p : ℕ → ℝ) (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    univariateLebesgueFunction p a x ≤ univariateLebesgueConstant p a :=
  le_csSup (isCompact_Icc.image (continuous_univariateLebesgueFunction p a)).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of `univariateLebesgueConstant` on `Set.Icc (-1 : ℝ) 1`. -/
theorem exists_eq_univariateLebesgueConstant (p : ℕ → ℝ) (a : ℕ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      univariateLebesgueFunction p a x = univariateLebesgueConstant p a := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_univariateLebesgueFunction p a).continuousOn
  exact ⟨x, hx, le_antisymm (le_univariateLebesgueConstant p a hx)
    (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

/-- The univariate Lebesgue constant is nonnegative. -/
theorem univariateLebesgueConstant_nonneg (p : ℕ → ℝ) (a : ℕ) :
    0 ≤ univariateLebesgueConstant p a :=
  (univariateLebesgueFunction_nonneg p a 0).trans (le_univariateLebesgueConstant p a (by norm_num))

@[simp, grind =]
theorem univariateLebesgueConstant_zero (p : ℕ → ℝ) : univariateLebesgueConstant p 0 = 0 := by
  obtain ⟨x, _, hx⟩ := exists_eq_univariateLebesgueConstant p 0
  rw [← hx, univariateLebesgueFunction_zero]

@[simp, grind =]
theorem univariateLebesgueConstant_one (p : ℕ → ℝ) : univariateLebesgueConstant p 1 = 1 := by
  obtain ⟨x, _, hx⟩ := exists_eq_univariateLebesgueConstant p 1
  rw [← hx, univariateLebesgueFunction_one]

/-- Bridge between `LowerGrid.univariateLebesgueConstant` and `Lagrange.lebesgueConstant` on
`[-1, 1]`. -/
theorem univariateLebesgueConstant_eq_lagrange (p : ℕ → ℝ) (n : ℕ) :
    univariateLebesgueConstant p (n + 1) =
      Lagrange.lebesgueConstant (-1) 1 (fun j : Fin (n + 1) ↦ p j) := by
  have hval : ∀ t : Set.Icc (-1 : ℝ) 1,
      Lagrange.lebesgueFunction (-1) 1 (fun j : Fin (n + 1) ↦ p j) t =
        univariateLebesgueFunction p (n + 1) t.val := fun _ ↦ by
    simp [Lagrange.lebesgueFunction_apply, univariateLebesgueFunction_def,
      univariateLagrangeBasis_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxeq⟩ := exists_eq_univariateLebesgueConstant p (n + 1)
    rw [← hxeq, Lagrange.lebesgueConstant_def]
    calc univariateLebesgueFunction p (n + 1) x
        = |Lagrange.lebesgueFunction (-1) 1 (fun j : Fin (n + 1) ↦ p j) ⟨x, hx⟩| := by
            rw [hval, abs_of_nonneg (univariateLebesgueFunction_nonneg p (n + 1) x)]
      _ ≤ ‖Lagrange.lebesgueFunction (-1) 1 (fun j : Fin (n + 1) ↦ p j)‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
              (Lagrange.lebesgueFunction (-1) 1 (fun j : Fin (n + 1) ↦ p j)) ⟨x, hx⟩
  · rw [Lagrange.lebesgueConstant_def]
    refine (ContinuousMap.norm_le _ (univariateLebesgueConstant_nonneg p (n + 1))).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, hval, abs_of_nonneg (univariateLebesgueFunction_nonneg p (n + 1) t.val)]
    exact le_univariateLebesgueConstant p (n + 1) t.property

/-- For `a ≥ 1` and an injective node sequence `p`, the univariate Lebesgue constant is at least
`1`. -/
theorem one_le_univariateLebesgueConstant {p : ℕ → ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hp : Function.Injective p) : 1 ≤ univariateLebesgueConstant p a := by
  have hsum : ∑ k : Fin a, (univariateLagrangeBasis p a k).eval 0 = 1 := by
    have hinj : Set.InjOn (fun j : Fin a ↦ p j) ↑(Finset.univ : Finset (Fin a)) :=
      fun _ _ _ _ h ↦ Fin.ext (hp h)
    simp only [univariateLagrangeBasis_def, ← Polynomial.eval_finsetSum,
      Lagrange.sum_basis hinj ⟨⟨0, ha⟩, Finset.mem_univ _⟩, Polynomial.eval_one]
  calc (1 : ℝ)
      = |∑ k : Fin a, (univariateLagrangeBasis p a k).eval 0| := by rw [hsum, abs_one]
    _ ≤ univariateLebesgueFunction p a 0 := Finset.abs_sum_le_sum_abs _ _
    _ ≤ univariateLebesgueConstant p a := le_univariateLebesgueConstant p a (by norm_num)

/-! ### 2. Continuous linear interpolation operators, Lebesgue constants, and quasi-optimality -/

private def clampToCube {d : ℕ} (x : Fin d → ℝ) : Fin d → Set.Icc (-1 : ℝ) 1 :=
  fun i ↦ ⟨max (-1) (min 1 (x i)), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampToCube_of_mem {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) : clampToCube x = fun i ↦ ⟨x i, hx i⟩ := by
  funext i; ext; simp only [clampToCube]
  rw [min_eq_right (hx i).2, max_eq_right (hx i).1]

/-- The continuous linear box interpolation operator `J(a)` on `C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)`.
-/
noncomputable def boxInterpOp {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (a : Fin d → ℕ) :
    C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) :=
  ∑ k : (i : Fin d) → Fin (a i),
    (ContinuousMap.evalCLM ℝ (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩)).smulRight
      (evalOnCube (tensorLagrangeBasis p a k))

/-- Definitional unfolding of `LowerGrid.boxInterpOp`. -/
theorem boxInterpOp_def {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (a : Fin d → ℕ) :
    boxInterpOp p hp_mem a =
      ∑ k : (i : Fin d) → Fin (a i),
        (ContinuousMap.evalCLM ℝ (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩)).smulRight
          (evalOnCube (tensorLagrangeBasis p a k)) := by rfl

private theorem boxInterpOp_eq_evalOnCube {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (a : Fin d → ℕ)
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    boxInterpOp p hp_mem a f =
      evalOnCube (boxInterpPoly p a (fun x ↦ f (clampToCube x))) := by
  ext x
  simp only [boxInterpOp_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul,
    evalOnCube_apply, eval_boxInterpPoly, eval_tensorLagrangeBasis]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [clampToCube_of_mem (fun i ↦ hp_mem i (k i))]

@[simp, grind =]
theorem boxInterpOp_apply {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (a : Fin d → ℕ)
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    boxInterpOp p hp_mem a f x =
      ∑ k : (i : Fin d) → Fin (a i),
        f (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩) *
          ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (x i : ℝ) := by
  rw [boxInterpOp_eq_evalOnCube, evalOnCube_apply, eval_boxInterpPoly]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [clampToCube_of_mem (fun i ↦ hp_mem i (k i))]

/-- The continuous linear lower-set interpolation operator `I_A` on
`C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)`. -/
noncomputable def lowerInterpOp {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ)) :
    C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) :=
  ∑ μ ∈ A, ∑ ε : Fin d → Fin 2,
    if (∀ i, ε i = 1 → 0 < μ i) then
      ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpOp p hp_mem (fun i ↦ μ i + 1 - ε i)
    else 0

/-- Definitional unfolding of `LowerGrid.lowerInterpOp`. -/
theorem lowerInterpOp_def {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ)) :
    lowerInterpOp p hp_mem A =
      ∑ μ ∈ A, ∑ ε : Fin d → Fin 2,
        if (∀ i, ε i = 1 → 0 < μ i) then
          ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpOp p hp_mem (fun i ↦ μ i + 1 - ε i)
        else 0 := by rfl

private theorem lowerInterpOp_eq_evalOnCube {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ))
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    lowerInterpOp p hp_mem A f =
      evalOnCube (lowerInterpPoly p A (fun x ↦ f (clampToCube x))) := by
  ext x
  simp only [lowerInterpOp_def, FunLike.coe_sum, Finset.sum_apply, evalOnCube_apply,
    lowerInterpPoly_def, deltaInterpPoly_def, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp [boxInterpOp_eq_evalOnCube]

/-- For every finite lower set `A`, `lowerInterpOp p hp_mem A f` is the restriction to `[-1, 1]^d`
of a polynomial in `polySpace A`. -/
theorem lowerInterpOp_mem_range_polySpace {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∃ q ∈ polySpace A, lowerInterpOp p hp_mem A f = evalOnCube q :=
  ⟨lowerInterpPoly p A (fun x ↦ f (clampToCube x)), lowerInterpPoly_mem_polySpace p hA _,
    lowerInterpOp_eq_evalOnCube p hp_mem A f⟩

/-- Nodal interpolation at the operator level: for pairwise distinct coordinate nodes in `[-1, 1]`
and a finite lower set `A`, `lowerInterpOp p hp_mem A f` agrees with `f` at every grid point
`fun i ↦ ⟨p i (ν i), hp_mem i (ν i)⟩` with `ν ∈ A`. -/
theorem lowerInterpOp_apply_node {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i))
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) {ν : Fin d → ℕ} (hν : ν ∈ A) :
    lowerInterpOp p hp_mem A f (fun i ↦ ⟨p i (ν i), hp_mem i (ν i)⟩) =
      f (fun i ↦ ⟨p i (ν i), hp_mem i (ν i)⟩) := by
  rw [lowerInterpOp_eq_evalOnCube, evalOnCube_apply, lowerInterpPoly_eval_node hp_inj hA _ hν,
    clampToCube_of_mem (fun i ↦ hp_mem i (ν i))]

/-- On a rectangular box `boxFinset a`, `lowerInterpOp` reduces to `boxInterpOp`. -/
@[simp, grind =]
theorem lowerInterpOp_boxFinset {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (a : Fin d → ℕ) :
    lowerInterpOp p hp_mem (boxFinset a) = boxInterpOp p hp_mem a := by
  ext f x
  rw [lowerInterpOp_eq_evalOnCube, boxInterpOp_eq_evalOnCube, lowerInterpPoly_def,
    sum_boxFinset_deltaInterpPoly]

/-- **Dyn–Floater operator combination formula**: for every lower finset `A`,
`lowerInterpOp p hp_mem A = ∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1)`.
-/
theorem lowerInterpOp_eq_combSum {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A) :
    lowerInterpOp p hp_mem A =
      ∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1) := by
  ext f x
  simp only [lowerInterpOp_eq_evalOnCube, evalOnCube_apply, lowerInterpPoly_eq_combSum p hA,
    map_sum, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [boxInterpOp_eq_evalOnCube, evalOnCube_apply, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]

/-- **Staircase operator identity**: for every finite lower set `A`, `lowerInterpOp p hp_mem A`
equals the inclusion–exclusion sum of `boxInterpOp` over nonempty intersections of maximal boxes of
`A`. -/
theorem lowerInterpOp_eq_staircaseSum {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1)
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A) :
    lowerInterpOp p hp_mem A =
      ∑ F ∈ (maximalElements A).powerset.attach,
        if hF : F.val.Nonempty then
          ((-1 : ℝ) ^ (F.val.card + 1)) •
            boxInterpOp p hp_mem (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) + 1)
        else 0 := by
  ext f x
  simp only [lowerInterpOp_eq_evalOnCube, evalOnCube_apply, lowerInterpPoly_eq_staircaseSum p hA,
    map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  by_cases hF : F.val.Nonempty
  · simp [hF, boxInterpOp_eq_evalOnCube, MvPolynomial.smul_eq_C_mul]
  · simp [hF]

/-- Polynomial reproduction at the operator level: `lowerInterpOp` fixes `evalOnCube q` for every
`q ∈ polySpace A`. -/
theorem lowerInterpOp_evalOnCube {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i))
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ polySpace A) :
    lowerInterpOp p hp_mem A (evalOnCube q) = evalOnCube q := by
  rw [lowerInterpOp_eq_evalOnCube]
  congr 1
  have hpoly : lowerInterpPoly p A (fun x ↦ evalOnCube q (clampToCube x)) =
      lowerInterpPoly p A (fun x ↦ MvPolynomial.eval x q) := by
    rw [lowerInterpPoly_eq_combSum p hA, lowerInterpPoly_eq_combSum p hA]
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg _ ?_
    rw [boxInterpPoly_def, boxInterpPoly_def]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [clampToCube_of_mem (fun i ↦ hp_mem i (k i))]; rfl
  rw [hpoly, lowerInterpPoly_eq_self hp_inj hA hq]

/-- The multivariate Lebesgue constant `Λ(P_A) = ‖I_A‖` induced by the supremum norm on `[-1, 1]^d`.
-/
noncomputable def lebesgueConstant {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ)) : ℝ :=
  ‖lowerInterpOp p hp_mem A‖

/-- Definitional unfolding of `LowerGrid.lebesgueConstant`. -/
theorem lebesgueConstant_def {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ)) :
    lebesgueConstant p hp_mem A = ‖lowerInterpOp p hp_mem A‖ := by rfl

/-- The multivariate Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg {d : ℕ} (p : Fin d → ℕ → ℝ)
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (A : Finset (Fin d → ℕ)) :
    0 ≤ lebesgueConstant p hp_mem A := by
  rw [lebesgueConstant_def]
  exact norm_nonneg (lowerInterpOp p hp_mem A)

/-- **Tensor-product Lebesgue factorization**: the Lebesgue constant of a rectangular box
`boxFinset a` equals the product of the univariate prefix Lebesgue constants `∏ i, L_i(a i)`. -/
theorem lebesgueConstant_boxFinset {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i))
    (a : Fin d → ℕ) :
    lebesgueConstant p hp_mem (boxFinset a) =
      ∏ i : Fin d, univariateLebesgueConstant (p i) (a i) := by
  rw [lebesgueConstant_def, lowerInterpOp_boxFinset]
  have hprod_nonneg : 0 ≤ ∏ i : Fin d, univariateLebesgueConstant (p i) (a i) :=
    Finset.prod_nonneg fun i _ ↦ univariateLebesgueConstant_nonneg (p i) (a i)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hprod_nonneg fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg hprod_nonneg (norm_nonneg f))).mpr fun x ↦ ?_
    calc ‖boxInterpOp p hp_mem a f x‖
        = |∑ k : (i : Fin d) → Fin (a i),
            f (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩) *
              ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (x i : ℝ)| := by
            rw [boxInterpOp_apply, Real.norm_eq_abs]
      _ ≤ ∑ k : (i : Fin d) → Fin (a i),
            |f (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩) *
              ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (x i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : (i : Fin d) → Fin (a i),
            |f (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩)| *
              ∏ i : Fin d, |(univariateLagrangeBasis (p i) (a i) (k i)).eval (x i : ℝ)| := by
            simp_rw [abs_mul, Finset.abs_prod]
      _ ≤ ∑ k : (i : Fin d) → Fin (a i),
            ‖f‖ * ∏ i : Fin d, |(univariateLagrangeBasis (p i) (a i) (k i)).eval (x i : ℝ)| := by
            gcongr with k
            simpa [Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm f (fun i ↦ ⟨p i (k i), hp_mem i (k i)⟩)
      _ = ‖f‖ * ∏ i : Fin d, univariateLebesgueFunction (p i) (a i) (x i : ℝ) := by
            rw [← Finset.mul_sum]; congr 1
            simp_rw [univariateLebesgueFunction_def, Fintype.prod_sum]
      _ ≤ ‖f‖ * ∏ i : Fin d, univariateLebesgueConstant (p i) (a i) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)
            have hle : ∀ s : Finset (Fin d),
                ∏ i ∈ s, univariateLebesgueFunction (p i) (a i) (x i : ℝ) ≤
                  ∏ i ∈ s, univariateLebesgueConstant (p i) (a i) := by
              classical
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert i s hi ih =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi]
                exact mul_le_mul (le_univariateLebesgueConstant (p i) (a i) (x i).property) ih
                  (Finset.prod_nonneg fun j _ ↦
                    univariateLebesgueFunction_nonneg (p j) (a j) (x j : ℝ))
                  (univariateLebesgueConstant_nonneg (p i) (a i))
            exact hle Finset.univ
      _ = (∏ i : Fin d, univariateLebesgueConstant (p i) (a i)) * ‖f‖ := mul_comm _ _
  · by_cases ha : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := ha
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, univariateLebesgueConstant_zero])]
      exact norm_nonneg (boxInterpOp p hp_mem a)
    · choose tStar htStar_mem htStar_eq using
        fun i : Fin d ↦ exists_eq_univariateLebesgueConstant (p i) (a i)
      let xStar : Fin d → Set.Icc (-1 : ℝ) 1 := fun i ↦ ⟨tStar i, htStar_mem i⟩
      let K := (i : Fin d) → Fin (a i)
      let e : K → (Fin d → Set.Icc (-1 : ℝ) 1) := fun k i ↦ ⟨p i (k i), hp_mem i (k i)⟩
      have he_inj : Function.Injective e := fun _ _ h ↦
        funext fun i ↦ Fin.ext (hp_inj i (congrArg Subtype.val (congr_fun h i)))
      let f₀ : C(K, ℝ) :=
        ⟨fun k ↦ if 0 ≤ ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (tStar i)
          then 1 else -1, continuous_of_discreteTopology⟩
      have hf₀ : ∀ k, f₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
        change (if 0 ≤ _ then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
        split_ifs <;> constructor <;> norm_num
      obtain ⟨g, hg_mem, hg_ext⟩ := f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀
        ⟨0, by norm_num⟩ (continuous_of_discreteTopology.isClosedEmbedding he_inj)
      have hg_norm : ‖g‖ ≤ 1 := (ContinuousMap.norm_le g zero_le_one).mpr fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hg_mem y
      calc ∏ i : Fin d, univariateLebesgueConstant (p i) (a i)
          = ∏ i : Fin d, univariateLebesgueFunction (p i) (a i) (tStar i) :=
              Finset.prod_congr rfl fun i _ ↦ (htStar_eq i).symm
        _ = ∑ k : K, |∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (tStar i)| := by
              simp_rw [univariateLebesgueFunction_def, Fintype.prod_sum, Finset.abs_prod]; rfl
        _ = ∑ k : K, g (e k) *
              ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (tStar i) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hgk : g (e k) = f₀ k := congr_fun hg_ext k
              rw [hgk]
              change _ = (if 0 ≤ _ then (1 : ℝ) else -1) * _
              split_ifs with h
              · rw [one_mul, abs_of_nonneg h]
              · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
        _ = boxInterpOp p hp_mem a g xStar := (boxInterpOp_apply p hp_mem a g xStar).symm
        _ ≤ ‖boxInterpOp p hp_mem a g‖ := (le_abs_self _).trans (by
              simpa [Real.norm_eq_abs] using
                ContinuousMap.norm_coe_le_norm (boxInterpOp p hp_mem a g) xStar)
        _ ≤ ‖boxInterpOp p hp_mem a‖ * ‖g‖ := (boxInterpOp p hp_mem a).le_opNorm g
        _ ≤ ‖boxInterpOp p hp_mem a‖ * 1 := by gcongr
        _ = ‖boxInterpOp p hp_mem a‖ := mul_one _

/-- Non-degenerate witness: constant interpolation on the unit box `boxFinset (fun _ ↦ 1)` has
Lebesgue constant `1`. -/
theorem lebesgueConstant_boxFinset_one {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i)) :
    lebesgueConstant p hp_mem (boxFinset (fun _ : Fin d ↦ 1)) = 1 := by
  rw [lebesgueConstant_boxFinset hp_mem hp_inj]; simp

/-- **Combination Lebesgue bound**: for every finite lower set `A` and injective coordinate node
sequences in `[-1, 1]`,
`Λ(P_A) ≤ ∑ ν ∈ A, |c_A(ν)| * ∏ i, L_i(ν i + 1)`. -/
theorem lebesgueConstant_le_combSum {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i))
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A) :
    lebesgueConstant p hp_mem A ≤
      ∑ ν ∈ A, |(combCoeff A ν : ℝ)| * ∏ i : Fin d, univariateLebesgueConstant (p i) (ν i + 1) := by
  rw [lebesgueConstant_def, lowerInterpOp_eq_combSum p hp_mem hA]
  have hB : 0 ≤ ∑ ν ∈ A, |(combCoeff A ν : ℝ)| *
      ∏ i : Fin d, univariateLebesgueConstant (p i) (ν i + 1) :=
    Finset.sum_nonneg fun ν _ ↦ mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ univariateLebesgueConstant_nonneg (p i) (ν i + 1))
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun f ↦ ?_
  calc ‖(∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1)) f‖
      = ‖∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1) f‖ := by simp
    _ ≤ ∑ ν ∈ A, ‖(combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1) f‖ :=
          norm_sum_le A (fun ν ↦ (combCoeff A ν : ℝ) • boxInterpOp p hp_mem (fun i ↦ ν i + 1) f)
    _ = ∑ ν ∈ A, |(combCoeff A ν : ℝ)| * ‖boxInterpOp p hp_mem (fun i ↦ ν i + 1) f‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ ν ∈ A, |(combCoeff A ν : ℝ)| *
          (‖boxInterpOp p hp_mem (fun i ↦ ν i + 1)‖ * ‖f‖) :=
          Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_left
            ((boxInterpOp p hp_mem (fun i ↦ ν i + 1)).le_opNorm f) (abs_nonneg _)
    _ = (∑ ν ∈ A, |(combCoeff A ν : ℝ)| *
          ∏ i : Fin d, univariateLebesgueConstant (p i) (ν i + 1)) * ‖f‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← lowerInterpOp_boxFinset, ← lebesgueConstant_def,
            lebesgueConstant_boxFinset hp_mem hp_inj, mul_assoc]

/-- The best uniform approximation error `inf_{q ∈ Π_A} ‖f - evalOnCube q‖` of
`f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)` in the polynomial space `polySpace A`. -/
noncomputable def bestApproxError {d : ℕ} (A : Finset (Fin d → ℕ))
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  sInf (Set.range fun q : polySpace A ↦ ‖f - evalOnCube q.val‖)

/-- Definitional unfolding of `LowerGrid.bestApproxError`. -/
theorem bestApproxError_def {d : ℕ} (A : Finset (Fin d → ℕ))
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    bestApproxError A f = sInf (Set.range fun q : polySpace A ↦ ‖f - evalOnCube q.val‖) := by rfl

/-- The best uniform approximation error is nonnegative. -/
theorem bestApproxError_nonneg {d : ℕ} (A : Finset (Fin d → ℕ))
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) : 0 ≤ bestApproxError A f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact norm_nonneg _)

/-- Every polynomial `q ∈ polySpace A` bounds `bestApproxError A f` above by
`‖f - evalOnCube q‖`. -/
theorem bestApproxError_le_of_mem_polySpace {d : ℕ} {A : Finset (Fin d → ℕ)}
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ polySpace A) :
    bestApproxError A f ≤ ‖f - evalOnCube q‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨⟨q, hq⟩, rfl⟩

@[simp, grind =]
theorem bestApproxError_zero {d : ℕ} (A : Finset (Fin d → ℕ)) : bestApproxError A 0 = 0 :=
  le_antisymm (by simpa using bestApproxError_le_of_mem_polySpace (A := A) 0 (zero_mem _))
    (bestApproxError_nonneg A 0)

/-- Existence of a best uniform approximant in `polySpace A`. -/
theorem exists_bestApprox {d : ℕ} (A : Finset (Fin d → ℕ))
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∃ q ∈ polySpace A, ‖f - evalOnCube q‖ = bestApproxError A f := by
  let φ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨⟨evalOnCube, evalOnCube_add⟩, fun c q ↦ by simp⟩
  let V : Submodule ℝ C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) := (polySpace A).map φ
  have : Module.Finite ℝ (polySpace A) := Module.Finite.iff_fg.mpr (polySpace_fg A)
  have : Module.Finite ℝ V := Module.Finite.map (polySpace A) φ
  let K : Set V := Metric.closedBall 0 (2 * ‖f‖)
  have hcont : ContinuousOn (fun v : V ↦ ‖f - v.val‖) K := by fun_prop
  obtain ⟨v₀, -, hv₀_min⟩ := (isCompact_closedBall (0 : V) (2 * ‖f‖)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont
  have hv₀_le_norm : ‖f - v₀.val‖ ≤ ‖f‖ := by
    simpa using hv₀_min (Metric.mem_closedBall_self (by positivity) : (0 : V) ∈ K)
  have hv₀_all : ∀ v : V, ‖f - v₀.val‖ ≤ ‖f - v.val‖ := fun v ↦ by
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖f‖ < ‖v.val‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.val‖ - ‖f‖ ≤ ‖f - v.val‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le v.val f
      linarith
  obtain ⟨q, hq, hqv⟩ := Submodule.mem_map.mp v₀.property
  refine ⟨q, hq, le_antisymm ?_ (bestApproxError_le_of_mem_polySpace f hq)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  simpa [φ, ← hqv] using hv₀_all ⟨φ r.val, Submodule.mem_map_of_mem r.property⟩

/-- **Lebesgue quasi-optimality**: for pairwise distinct coordinate nodes in `[-1, 1]` and every
finite lower set `A`,
`‖f - lowerInterpOp p hp_mem A f‖ ≤ (1 + lebesgueConstant p hp_mem A) * bestApproxError A f`. -/
theorem norm_sub_lowerInterpOp_le {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp_mem : ∀ i k, p i k ∈ Set.Icc (-1 : ℝ) 1) (hp_inj : ∀ i, Function.Injective (p i))
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    (f : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖f - lowerInterpOp p hp_mem A f‖ ≤
      (1 + lebesgueConstant p hp_mem A) * bestApproxError A f := by
  obtain ⟨q, hq, hq_err⟩ := exists_bestApprox A f
  set g : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) := evalOnCube q
  set I := lowerInterpOp p hp_mem A
  calc ‖f - I f‖
      = ‖(f - g) - I (f - g)‖ := by
          rw [map_sub, lowerInterpOp_evalOnCube hp_mem hp_inj hA hq, sub_sub_sub_cancel_right]
    _ ≤ ‖f - g‖ + ‖I (f - g)‖ := norm_sub_le _ _
    _ ≤ ‖f - g‖ + ‖I‖ * ‖f - g‖ := by gcongr; exact I.le_opNorm (f - g)
    _ = (1 + lebesgueConstant p hp_mem A) * bestApproxError A f := by
          rw [lebesgueConstant_def, ← hq_err]; ring

end LowerGrid

end
