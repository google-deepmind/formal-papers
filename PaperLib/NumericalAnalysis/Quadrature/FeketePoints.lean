module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fekete Points and the Stieltjes–Schur Theorem on `[0, 1]`

Absolute Vandermonde products, logarithmic Vandermonde energies, the Stieltjes (1885) – Schur
(1918) global optimality and uniqueness theorem identifying the `(M + 1)`-point Fekete nodes on
`[0, 1]` (`1 ≤ M`) with the Gauss–Lobatto–Legendre nodes `Quadrature.gaussLobattoUnitNodes M`,
and explicit closed forms for low-order Gauss–Lobatto–Legendre nodes (`M = 1, 2, 3`).

## Main declarations

* `Quadrature.vandermondeAbsProd`: the absolute Vandermonde determinant
  `|(Matrix.vandermonde x).det|` of an `n`-tuple `x : Fin n → ℝ`, with pairwise-difference product
  formulas, monotonicity simplification, strict positivity characterization
  (`vandermondeAbsProd_pos_iff`), and permutation invariance (`vandermondeAbsProd_comp_perm`).
* `Quadrature.logVandermondeSum`: the logarithmic Vandermonde energy
  `∑ i, ∑ j > i, Real.log |x j - x i|`, linked to `vandermondeAbsProd` on injective tuples by
  `Quadrature.exp_logVandermondeSum` and order-equivalence lemmas.
* `Quadrature.isMaxOn_vandermondeAbsProd_gaussLobattoUnitNodes`,
  `Quadrature.eq_gaussLobattoUnitNodes_of_monotone_isMaxOn_vandermondeAbsProd`: the Stieltjes–Schur
  theorem proving that `gaussLobattoUnitNodes M` (`1 ≤ M`) globally maximizes `vandermondeAbsProd`
  on `[0, 1]^{M + 1}` and is the unique monotone maximizer.
* `Quadrature.isMaxOn_logVandermondeSum_gaussLobattoUnitNodes`,
  `Quadrature.isMaxOn_logVandermondeSum_strictMono_gaussLobattoUnitNodes`,
  `Quadrature.eq_gaussLobattoUnitNodes_of_strictMono_isMaxOn_logVandermondeSum`: logarithmic
  Fekete energy formulations of global optimality and strict-monotone uniqueness on `[0, 1]`.
* `Quadrature.gaussLobattoUnitNodes_one`, `Quadrature.gaussLobattoUnitNodes_two`,
  `Quadrature.gaussLobattoUnitNodes_three`: explicit node evaluations for `M = 1, 2, 3`.

## References

* Michael T. M. Emmerich, *Critical phase transitions in minimum-energy configurations for the
  exponential kernel family $e^{-|x-y|^q}$ on the unit interval*, arXiv:2603.28179 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Quadrature

/-! ### Absolute Vandermonde product and logarithmic Vandermonde energy -/

/-- The absolute Vandermonde determinant `|(Matrix.vandermonde x).det|` of `n` real points
`x : Fin n → ℝ`, equal to `∏ i, ∏ j > i, |x j - x i|`. -/
noncomputable def vandermondeAbsProd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  |(Matrix.vandermonde x).det|

/-- Definitional unfolding of `vandermondeAbsProd`. -/
theorem vandermondeAbsProd_def {n : ℕ} (x : Fin n → ℝ) :
    vandermondeAbsProd x = |(Matrix.vandermonde x).det| := by rfl

/-- Absolute-product representation of `vandermondeAbsProd`. -/
theorem vandermondeAbsProd_eq_abs_prod {n : ℕ} (x : Fin n → ℝ) :
    vandermondeAbsProd x = |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)| := by
  rw [vandermondeAbsProd_def, Matrix.det_vandermonde]

/-- Pairwise-distance product representation of `vandermondeAbsProd`. -/
theorem vandermondeAbsProd_eq_prod_abs {n : ℕ} (x : Fin n → ℝ) :
    vandermondeAbsProd x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
  rw [vandermondeAbsProd_eq_abs_prod, Finset.abs_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.abs_prod _ _

/-- For a monotone tuple `x : Fin n → ℝ`, `vandermondeAbsProd x` equals the unsigned product
`∏ i, ∏ j > i, (x j - x i)`. -/
theorem vandermondeAbsProd_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    vandermondeAbsProd x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [vandermondeAbsProd_eq_prod_abs]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  exact abs_of_nonneg (sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le))

/-- The absolute Vandermonde product is everywhere nonnegative. -/
theorem vandermondeAbsProd_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vandermondeAbsProd x :=
  abs_nonneg _

/-- `vandermondeAbsProd x` is strictly positive if and only if the nodes `x` are pairwise
distinct. -/
theorem vandermondeAbsProd_pos_iff {n : ℕ} {x : Fin n → ℝ} :
    0 < vandermondeAbsProd x ↔ Function.Injective x :=
  abs_pos.trans Matrix.det_vandermonde_ne_zero_iff

/-- `vandermondeAbsProd x` vanishes if and only if `x` is not injective. -/
theorem vandermondeAbsProd_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} :
    vandermondeAbsProd x = 0 ↔ ¬ Function.Injective x := by
  constructor
  · intro h0 hx
    exact (vandermondeAbsProd_pos_iff.mpr hx).ne' h0
  · intro hninj
    exact le_antisymm (not_lt.mp (mt vandermondeAbsProd_pos_iff.mp hninj))
      (vandermondeAbsProd_nonneg x)

/-- Permutation invariance of `vandermondeAbsProd`. -/
theorem vandermondeAbsProd_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    vandermondeAbsProd (x ∘ σ) = vandermondeAbsProd x := by
  have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := rfl
  rw [vandermondeAbsProd_def, vandermondeAbsProd_def, hsub, Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Continuity of `vandermondeAbsProd` on `Fin n → ℝ`. -/
theorem continuous_vandermondeAbsProd {n : ℕ} : Continuous (vandermondeAbsProd (n := n)) := by
  have hfun : (vandermondeAbsProd (n := n)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x j - x i| :=
    funext vandermondeAbsProd_eq_prod_abs
  rw [hfun]
  fun_prop

/-- The logarithmic Vandermonde energy `∑ i, ∑ j > i, Real.log |x j - x i|` of an `n`-tuple
`x : Fin n → ℝ`. Intended for injective tuples: by Mathlib's convention `Real.log 0 = 0`, any
coincident pair `x i = x j` contributes `0` rather than `-∞`. -/
noncomputable def logVandermondeSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x j - x i|

/-- Definitional unfolding of `logVandermondeSum`. -/
theorem logVandermondeSum_def {n : ℕ} (x : Fin n → ℝ) :
    logVandermondeSum x = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x j - x i| := by rfl

/-- For a strictly increasing tuple `x`, `logVandermondeSum x` drops the absolute values inside
`Real.log`. -/
theorem logVandermondeSum_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    logVandermondeSum x = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log (x j - x i) := by
  rw [logVandermondeSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [abs_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))]

/-- For pairwise distinct points `x`, `Real.exp (logVandermondeSum x) = vandermondeAbsProd x`. -/
theorem exp_logVandermondeSum {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    Real.exp (logVandermondeSum x) = vandermondeAbsProd x := by
  rw [logVandermondeSum_def, vandermondeAbsProd_eq_prod_abs, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne')))

/-- Order equivalence of `logVandermondeSum` and `vandermondeAbsProd` on injective tuples. -/
theorem logVandermondeSum_le_iff_vandermondeAbsProd_le {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    logVandermondeSum x ≤ logVandermondeSum y ↔
      vandermondeAbsProd x ≤ vandermondeAbsProd y := by
  rw [← Real.exp_le_exp, exp_logVandermondeSum hx, exp_logVandermondeSum hy]

/-- Strict order equivalence of `logVandermondeSum` and `vandermondeAbsProd` on injective tuples. -/
theorem logVandermondeSum_lt_iff_vandermondeAbsProd_lt {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    logVandermondeSum x < logVandermondeSum y ↔
      vandermondeAbsProd x < vandermondeAbsProd y := by
  rw [← Real.exp_lt_exp, exp_logVandermondeSum hx, exp_logVandermondeSum hy]

/-! ### Polynomial calculus, Sturm–Liouville operator, and Fermat equilibrium helpers -/

private lemma unique_strictMono_roots_of_natDegree {n : ℕ} {p : ℝ[X]}
    (hp0 : p ≠ 0) (hdeg : p.natDegree = n) {ξ η : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ j, p.eval (ξ j) = 0)
    (hη_mono : StrictMono η) (hη_root : ∀ j, p.eval (η j) = 0) :
    η = ξ := by
  classical
  set S : Finset ℝ := p.roots.toFinset
  have hmem : ∀ (f : Fin n → ℝ), (∀ j, p.eval (f j) = 0) → ∀ j, f j ∈ S := fun f hf j ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hf j))
  have hsub : Finset.univ.image ξ ⊆ S := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem ξ hξ_root j
  have hcard_le : S.card ≤ n :=
    (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg.le)
  have hcard_ge : n ≤ S.card := by
    calc n = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ S.card := Finset.card_le_card hsub
  have hcard : S.card = n := le_antisymm hcard_le hcard_ge
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

private lemma lobattoPoly_ne_zero_and_natDegree {M : ℕ} (hM : 1 ≤ M) :
    Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative ≠ 0 ∧
      (Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative).natDegree =
        M + 1 := by
  have hX1_ne : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval (1 / 2 : ℝ)) h0; norm_num at hv
  have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree = 2 := by
    have h1X_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval (0 : ℝ)) h0; norm_num at hv
    have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
        simp; ring]
      exact Polynomial.natDegree_linear (by norm_num)
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1X_ne, Polynomial.natDegree_X, h1X_deg]
  have hderiv_ne : (shiftedLegendreReal M).derivative ≠ 0 := by
    intro h0
    have hlc : (shiftedLegendreReal M).derivative.coeff (M - 1) = 0 := by simp [h0]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hM] at hlc
    have hlead : (shiftedLegendreReal M).coeff M ≠ 0 := by
      have hne0 := Polynomial.leadingCoeff_ne_zero.mpr (shiftedLegendreReal_ne_zero M)
      rwa [Polynomial.leadingCoeff, natDegree_shiftedLegendreReal] at hne0
    have hM_ne : ((M - 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    exact hlead ((mul_eq_zero.mp hlc).resolve_right hM_ne)
  refine ⟨mul_ne_zero hX1_ne hderiv_ne, ?_⟩
  rw [Polynomial.natDegree_mul hX1_ne hderiv_ne, hX1_deg, Polynomial.natDegree_derivative,
    natDegree_shiftedLegendreReal]
  omega

private lemma eq_gaussLobattoUnitNodes_of_strictMono_lobatto_roots {M : ℕ} (hM : 1 ≤ M)
    {ξ : Fin (M + 1) → ℝ} (hmono : StrictMono ξ)
    (hroot : ∀ j,
      (Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative).eval (ξ j) = 0) :
    ξ = gaussLobattoUnitNodes M := by
  obtain ⟨hne, hdeg⟩ := lobattoPoly_ne_zero_and_natDegree hM
  exact unique_strictMono_roots_of_natDegree hne hdeg (strictMono_gaussLobattoUnitNodes hM)
    (eval_lobattoPoly_gaussLobattoUnitNodes hM) hmono hroot

private lemma logVandermondeSum_update {n : ℕ} (x : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    logVandermondeSum (Function.update x r t) =
      (∑ j ∈ Finset.univ.erase r, Real.log |t - x j|) +
        ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, Real.log |x j - x i| := by
  set y : Fin n → ℝ := Function.update x r t
  rw [logVandermondeSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hfirst : ∑ j ∈ Finset.Ioi r, Real.log |y j - y r| =
      ∑ j ∈ Finset.Ioi r, Real.log |t - x j| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := (Finset.mem_Ioi.mp hj).ne'
    simp only [y, Function.update_self, Function.update_of_ne hjr, abs_sub_comm]
  have hrest : ∀ i ∈ Finset.univ.erase r,
      ∑ j ∈ Finset.Ioi i, Real.log |y j - y i| =
        (if i < r then Real.log |t - x i| else 0) +
          ∑ j ∈ (Finset.Ioi i).erase r, Real.log |x j - x i| := by
    intro i hi
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    by_cases hlt : i < r
    · simp only [hlt, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hlt)]
      congr 1
      · simp [y, hir]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
        simp [y, hir, hjr]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hnot : r ∉ Finset.Ioi i := by simp [hlt]
      rw [Finset.erase_eq_of_notMem hnot]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≠ r := fun hEq ↦ hnot (hEq ▸ hj)
      simp [y, hir, hjr]
  rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_add_distrib, ← add_assoc]
  congr 1
  have hfilter : ∑ i ∈ Finset.univ.erase r, (if i < r then Real.log |t - x i| else 0) =
      ∑ i ∈ Finset.Iio r, Real.log |t - x i| := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  rw [hfilter, ← Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    lt_asymm (Finset.mem_Ioi.mp hi1) (Finset.mem_Iio.mp hi2))]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ,
    and_true]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne (Ne.symm h)⟩

private lemma eval_second_deriv_prod_X_sub_C {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (r : Fin n) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (x j))).derivative.derivative.eval (x r) =
      2 * (∏ j ∈ Finset.univ.erase r, (x r - x j)) *
        ∑ k ∈ Finset.univ.erase r, (x r - x k)⁻¹ := by
  set R : ℝ[X] := ∏ j ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (x j))
  have hP : ∏ j : Fin n, (Polynomial.X - Polynomial.C (x j)) =
      (Polynomial.X - Polynomial.C (x r)) * R :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
  have hP2 : ((Polynomial.X - Polynomial.C (x r)) * R).derivative.derivative =
      2 * R.derivative + (Polynomial.X - Polynomial.C (x r)) * R.derivative.derivative := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    ring
  rw [hP, hP2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, mul_assoc]
  congr 1
  dsimp only [R]
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hne : x r - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hk).1.symm)
  have hmul := Finset.mul_prod_erase (Finset.univ.erase r) (fun j ↦ x r - x j) hk
  calc ∏ j ∈ (Finset.univ.erase r).erase k, (x r - x j)
      = ((x r - x k) * ∏ j ∈ (Finset.univ.erase r).erase k, (x r - x j)) * (x r - x k)⁻¹ := by
          rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (∏ j ∈ Finset.univ.erase r, (x r - x j)) * (x r - x k)⁻¹ := by rw [hmul]

private noncomputable def jacobiLobattoOp (u : ℝ[X]) : ℝ[X] :=
  Polynomial.X * (1 - Polynomial.X) * u.derivative.derivative +
    2 * (1 - 2 * Polynomial.X) * u.derivative

private lemma jacobiLobattoOp_add (u v : ℝ[X]) :
    jacobiLobattoOp (u + v) = jacobiLobattoOp u + jacobiLobattoOp v := by
  simp only [jacobiLobattoOp, Polynomial.derivative_add]
  ring

private lemma jacobiLobattoOp_C_mul (c : ℝ) (u : ℝ[X]) :
    jacobiLobattoOp (Polynomial.C c * u) = Polynomial.C c * jacobiLobattoOp u := by
  simp only [jacobiLobattoOp, Polynomial.derivative_C_mul]
  ring

private lemma jacobiLobattoOp_X_pow (d : ℕ) :
    jacobiLobattoOp (Polynomial.X ^ d) =
      -Polynomial.C ((d : ℝ) * ((d : ℝ) + 3)) * Polynomial.X ^ d +
        Polynomial.C ((d : ℝ) * ((d : ℝ) + 1)) * Polynomial.X ^ (d - 1) := by
  rcases d with _ | _ | k
  · simp [jacobiLobattoOp]
  · simp only [jacobiLobattoOp, pow_one, Nat.sub_self, pow_zero, Nat.cast_one,
      Polynomial.derivative_X, Polynomial.derivative_one, mul_zero, zero_add, mul_one,
      map_add, map_mul, map_one, map_ofNat]
    ring
  · have hd1 : (Polynomial.X ^ (k + 2) : ℝ[X]).derivative =
        Polynomial.C ((k : ℝ) + 2) * Polynomial.X ^ (k + 1) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
      simp
    have hd2 : (Polynomial.X ^ (k + 2) : ℝ[X]).derivative.derivative =
        Polynomial.C (((k : ℝ) + 2) * ((k : ℝ) + 1)) * Polynomial.X ^ k := by
      rw [hd1, Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        mul_one]
      simp [mul_assoc]
    change Polynomial.X * (1 - Polynomial.X) * (Polynomial.X ^ (k + 2)).derivative.derivative +
        2 * (1 - 2 * Polynomial.X) * (Polynomial.X ^ (k + 2)).derivative =
      -Polynomial.C (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 3)) * Polynomial.X ^ (k + 2) +
        Polynomial.C (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) * Polynomial.X ^ (k + 1)
    rw [hd2, hd1]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring

private lemma derivative_sq_weight_mul_deriv (u : ℝ[X]) :
    (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 * u.derivative).derivative =
      Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp u := by
  simp only [jacobiLobattoOp, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
    Nat.cast_ofNat, map_ofNat]
  ring

private lemma integral_jacobiLobattoOp_symm (u v : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp u).eval x * v.eval x =
      ∫ x in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp v).eval x * u.eval x := by
  have hibp : ∀ a b : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp a).eval x * b.eval x =
        -∫ x in (0 : ℝ)..1,
          x ^ 2 * (1 - x) ^ 2 * a.derivative.eval x * b.derivative.eval x := by
    intro a b
    let W : ℝ[X] := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 * a.derivative
    have hW_deriv : W.derivative = Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp a :=
      derivative_sq_weight_mul_deriv a
    have hW0 : W.eval 0 = 0 := by simp [W]
    have hW1 : W.eval 1 = 0 := by simp [W]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x ↦ b.eval x) (u' := fun x ↦ b.derivative.eval x)
      (v := fun x ↦ W.eval x) (v' := fun x ↦ W.derivative.eval x)
      (fun x _ ↦ b.hasDerivAt x) (fun x _ ↦ W.hasDerivAt x)
      (b.derivative.continuous.intervalIntegrable _ _)
      (W.derivative.continuous.intervalIntegrable _ _)
    simp only [hW0, hW1, mul_zero, sub_self, zero_sub] at hparts
    rw [← hW_deriv]
    calc ∫ x in (0 : ℝ)..1, W.derivative.eval x * b.eval x
        = ∫ x in (0 : ℝ)..1, b.eval x * W.derivative.eval x := by simp_rw [mul_comm]
      _ = -∫ x in (0 : ℝ)..1, b.derivative.eval x * W.eval x := hparts
      _ = -∫ x in (0 : ℝ)..1,
            x ^ 2 * (1 - x) ^ 2 * a.derivative.eval x * b.derivative.eval x := by
          congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [W, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_X]; ring
  rw [hibp u v, hibp v u]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma natDegree_jacobiLobattoOp_eigen_lt {m : ℕ} (hm : 1 ≤ m) {q : ℝ[X]}
    (hq : q.natDegree ≤ m) :
    (jacobiLobattoOp q + Polynomial.C ((m : ℝ) * ((m : ℝ) + 3)) * q).natDegree < m := by
  let eig : ℝ := (m : ℝ) * ((m : ℝ) + 3)
  have hsum : q = ∑ d ∈ Finset.range (m + 1), Polynomial.C (q.coeff d) * Polynomial.X ^ d :=
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
  have hlin : ∀ s : Finset ℕ,
      jacobiLobattoOp (∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d) +
          Polynomial.C eig * (∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d) =
        ∑ d ∈ s, Polynomial.C (q.coeff d) *
          (jacobiLobattoOp (Polynomial.X ^ d) + Polynomial.C eig * Polynomial.X ^ d) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [jacobiLobattoOp]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, jacobiLobattoOp_add, jacobiLobattoOp_C_mul]
      calc Polynomial.C (q.coeff a) * jacobiLobattoOp (Polynomial.X ^ a) +
              jacobiLobattoOp (∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d) +
              Polynomial.C eig * (Polynomial.C (q.coeff a) * Polynomial.X ^ a +
                ∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d)
          = Polynomial.C (q.coeff a) *
              (jacobiLobattoOp (Polynomial.X ^ a) + Polynomial.C eig * Polynomial.X ^ a) +
              (jacobiLobattoOp (∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d) +
                Polynomial.C eig * ∑ d ∈ s, Polynomial.C (q.coeff d) * Polynomial.X ^ d) := by
            ring
        _ = _ := by rw [ih]
  conv_lhs => rw [hsum]
  rw [hlin]
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hm, fun d hd ↦ ?_⟩
  dsimp only [Function.comp_apply]
  have hd_le : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [jacobiLobattoOp_X_pow]
  rcases eq_or_lt_of_le hd_le with rfl | hd_lt
  · have hcancel : -Polynomial.C ((d : ℝ) * ((d : ℝ) + 3)) * Polynomial.X ^ d +
        Polynomial.C ((d : ℝ) * ((d : ℝ) + 1)) * Polynomial.X ^ (d - 1) +
        Polynomial.C eig * Polynomial.X ^ d =
        Polynomial.C ((d : ℝ) * ((d : ℝ) + 1)) * Polynomial.X ^ (d - 1) := by
      dsimp only [eig]; ring
    rw [hcancel]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
      (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (by omega))
  · have hcomb : -Polynomial.C ((d : ℝ) * ((d : ℝ) + 3)) * Polynomial.X ^ d +
        Polynomial.C ((d : ℝ) * ((d : ℝ) + 1)) * Polynomial.X ^ (d - 1) +
        Polynomial.C eig * Polynomial.X ^ d =
        Polynomial.C (eig - (d : ℝ) * ((d : ℝ) + 3)) * Polynomial.X ^ d +
          Polynomial.C ((d : ℝ) * ((d : ℝ) + 1)) * Polynomial.X ^ (d - 1) := by
      simp only [map_sub]; ring
    rw [hcomb]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) hd_lt)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (by omega))

private lemma integral_weight_eigenpoly_mul_eq_zero {m : ℕ} {q : ℝ[X]}
    (hq : jacobiLobattoOp q = -Polynomial.C ((m : ℝ) * ((m : ℝ) + 3)) * q) :
    ∀ {r : ℝ[X]}, r.natDegree < m →
      ∫ x in (0 : ℝ)..1, (Polynomial.X * (1 - Polynomial.X) * q).eval x * r.eval x = 0 := by
  have hpow : ∀ d < m,
      ∫ x in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * q).eval x * (Polynomial.X ^ d : ℝ[X]).eval x = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      set I : ℝ := ∫ x in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * q).eval x * (Polynomial.X ^ d : ℝ[X]).eval x
      have hlhs : ∫ x in (0 : ℝ)..1,
          (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp q).eval x *
            (Polynomial.X ^ d : ℝ[X]).eval x =
          -((m : ℝ) * ((m : ℝ) + 3)) * I := by
        have hfun : ∀ x : ℝ,
            (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp q).eval x *
              (Polynomial.X ^ d : ℝ[X]).eval x =
              (-((m : ℝ) * ((m : ℝ) + 3))) *
                ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
                  (Polynomial.X ^ d : ℝ[X]).eval x) := fun x ↦ by
          rw [hq]; simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]; ring
        simp_rw [hfun]
        exact intervalIntegral.integral_const_mul _ _
      have hprev : ((d : ℝ) * ((d : ℝ) + 1)) * ∫ x in (0 : ℝ)..1,
          (Polynomial.X * (1 - Polynomial.X) * q).eval x *
            (Polynomial.X ^ (d - 1) : ℝ[X]).eval x = 0 := by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp
        · rw [ih (d - 1) (by omega) (by omega), mul_zero]
      have hrhs : ∫ x in (0 : ℝ)..1,
          (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp (Polynomial.X ^ d)).eval x *
            q.eval x =
          -((d : ℝ) * ((d : ℝ) + 3)) * I := by
        have hfun : ∀ x : ℝ,
            (Polynomial.X * (1 - Polynomial.X) * jacobiLobattoOp (Polynomial.X ^ d)).eval x *
              q.eval x =
              (-((d : ℝ) * ((d : ℝ) + 3))) *
                ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
                  (Polynomial.X ^ d : ℝ[X]).eval x) +
                ((d : ℝ) * ((d : ℝ) + 1)) *
                  ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
                    (Polynomial.X ^ (d - 1) : ℝ[X]).eval x) := fun x ↦ by
          rw [jacobiLobattoOp_X_pow]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
            Polynomial.eval_C]
          ring
        simp_rw [hfun]
        have hint_a : IntervalIntegrable
            (fun x : ℝ ↦ (-((d : ℝ) * ((d : ℝ) + 3))) *
              ((Polynomial.X * (1 - Polynomial.X) * q).eval x * (Polynomial.X ^ d : ℝ[X]).eval x))
            MeasureTheory.volume 0 1 :=
          (((Polynomial.X * (1 - Polynomial.X) * q).continuous.mul
            (Polynomial.X ^ d : ℝ[X]).continuous).const_mul _).intervalIntegrable _ _
        have hint_b : IntervalIntegrable
            (fun x : ℝ ↦ ((d : ℝ) * ((d : ℝ) + 1)) *
              ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
                (Polynomial.X ^ (d - 1) : ℝ[X]).eval x))
            MeasureTheory.volume 0 1 :=
          (((Polynomial.X * (1 - Polynomial.X) * q).continuous.mul
            (Polynomial.X ^ (d - 1) : ℝ[X]).continuous).const_mul _).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hint_a hint_b,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hprev, add_zero]
      have hsymm := integral_jacobiLobattoOp_symm q (Polynomial.X ^ d)
      rw [hlhs, hrhs] at hsymm
      have hlt : (d : ℝ) * ((d : ℝ) + 3) < (m : ℝ) * ((m : ℝ) + 3) := by
        have hdm : (d : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hd
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      nlinarith
  intro r hr
  have hsum_zero : ∀ k ≤ m,
      ∫ x in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * q).eval x *
          (∑ d ∈ Finset.range k, Polynomial.C (r.coeff d) * Polynomial.X ^ d).eval x = 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      have hsplit : ∀ x : ℝ,
          (Polynomial.X * (1 - Polynomial.X) * q).eval x *
            (∑ d ∈ Finset.range (k + 1), Polynomial.C (r.coeff d) * Polynomial.X ^ d).eval x =
          ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
            (∑ d ∈ Finset.range k, Polynomial.C (r.coeff d) * Polynomial.X ^ d).eval x) +
          r.coeff k * ((Polynomial.X * (1 - Polynomial.X) * q).eval x *
            (Polynomial.X ^ k : ℝ[X]).eval x) := fun x ↦ by
        rw [Finset.sum_range_succ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      simp_rw [hsplit]
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ (Polynomial.X * (1 - Polynomial.X) * q).eval x *
            (∑ d ∈ Finset.range k, Polynomial.C (r.coeff d) * Polynomial.X ^ d).eval x)
          MeasureTheory.volume 0 1 :=
        ((Polynomial.X * (1 - Polynomial.X) * q).continuous.mul
          (∑ d ∈ Finset.range k,
            Polynomial.C (r.coeff d) * Polynomial.X ^ d).continuous).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ r.coeff k *
            ((Polynomial.X * (1 - Polynomial.X) * q).eval x * (Polynomial.X ^ k : ℝ[X]).eval x))
          MeasureTheory.volume 0 1 :=
        (((Polynomial.X * (1 - Polynomial.X) * q).continuous.mul
          (Polynomial.X ^ k : ℝ[X]).continuous).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint1 hint2, ihk (Nat.le_of_succ_le hk),
        intervalIntegral.integral_const_mul, hpow k (Nat.lt_of_succ_le hk), mul_zero, add_zero]
  conv_lhs => rw [r.as_sum_range_C_mul_X_pow' hr]
  exact hsum_zero m le_rfl

/-! ### Stieltjes–Schur global optimality and uniqueness on `[0, 1]` -/

private lemma finset_prod_lt_prod_of_pos {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} (hpos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i₀, hi₀, hlt₀⟩ := hlt
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hpos i (Finset.mem_erase.mp hi).2
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hpos i (Finset.mem_erase.mp hi).2).le)
      fun i hi ↦ hle i (Finset.mem_erase.mp hi).2
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt₀ hrest_pos)
    (mul_le_mul_of_nonneg_left hrest_le (lt_trans (hpos i₀ hi₀) hlt₀).le)

private lemma endpoints_of_monotone_isMaxOn_vandermondeAbsProd {M : ℕ} (hM : 1 ≤ M)
    {x : Fin (M + 1) → ℝ} (hx_strict : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn vandermondeAbsProd
      {y : Fin (M + 1) → ℝ | Monotone y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x) :
    x 0 = 0 ∧ x (Fin.last M) = 1 := by
  have h0_lt_last : (0 : Fin (M + 1)) < Fin.last M := Fin.lt_def.mpr (by simp; omega)
  constructor
  · by_contra hx0_ne
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx_mem 0).1 (Ne.symm hx0_ne)
    let y : Fin (M + 1) → ℝ := Function.update x 0 0
    have hy_mono : Monotone y := by
      intro i j hij
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · simp [y, hj0]
        · simp only [y, Function.update_self, Function.update_of_ne hj0]
          exact (hx_mem j).1
      · have hj0 : j ≠ 0 := fun hEq ↦ hi0 (le_antisymm (hEq ▸ hij) (Fin.zero_le i))
        simp only [y, Function.update_of_ne hi0, Function.update_of_ne hj0]
        exact hx_strict.monotone hij
    have hy_mem : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      by_cases hi0 : i = 0
      · simp [y, hi0]
      · simpa [y, hi0] using hx_mem i
    have hlt_prod : vandermondeAbsProd x < vandermondeAbsProd y := by
      rw [vandermondeAbsProd_of_monotone hx_strict.monotone, vandermondeAbsProd_of_monotone hy_mono]
      refine finset_prod_lt_prod_of_pos (fun i _ ↦ Finset.prod_pos fun j hj ↦
          sub_pos.mpr (hx_strict (Finset.mem_Ioi.mp hj))) (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · refine Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr
          (hx_strict.monotone (Finset.mem_Ioi.mp hj).le)) fun j hj ↦ ?_
        have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) (Finset.mem_Ioi.mp hj)).ne'
        by_cases hi0 : i = 0
        · subst hi0; simp only [y, Function.update_self, Function.update_of_ne hj0]; linarith
        · simp [y, hi0, hj0]
      · refine finset_prod_lt_prod_of_pos
            (fun j hj ↦ sub_pos.mpr (hx_strict (Finset.mem_Ioi.mp hj)))
            (fun j hj ↦ ?_) ⟨Fin.last M, Finset.mem_Ioi.mpr h0_lt_last, ?_⟩
        · have hj0 : j ≠ 0 := (Finset.mem_Ioi.mp hj).ne'
          simp only [y, Function.update_self, Function.update_of_ne hj0]; linarith
        · have hlast0 : Fin.last M ≠ 0 := h0_lt_last.ne'
          simp only [y, Function.update_self, Function.update_of_ne hlast0]; linarith
    exact not_lt_of_ge (hmax ⟨hy_mono, hy_mem⟩) hlt_prod
  · by_contra hxM_ne
    have hxM_lt : x (Fin.last M) < 1 := lt_of_le_of_ne (hx_mem (Fin.last M)).2 hxM_ne
    let y : Fin (M + 1) → ℝ := Function.update x (Fin.last M) 1
    have hy_mono : Monotone y := by
      intro i j hij
      by_cases hjM : j = Fin.last M
      · subst hjM
        by_cases hiM : i = Fin.last M
        · simp [y, hiM]
        · simp only [y, Function.update_self, Function.update_of_ne hiM]
          exact (hx_mem i).2
      · have hiM : i ≠ Fin.last M := fun hEq ↦ hjM (le_antisymm (Fin.le_last j) (hEq ▸ hij))
        simp only [y, Function.update_of_ne hiM, Function.update_of_ne hjM]
        exact hx_strict.monotone hij
    have hy_mem : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      by_cases hiM : i = Fin.last M
      · simp [y, hiM]
      · simpa [y, hiM] using hx_mem i
    have hlt_prod : vandermondeAbsProd x < vandermondeAbsProd y := by
      rw [vandermondeAbsProd_of_monotone hx_strict.monotone, vandermondeAbsProd_of_monotone hy_mono]
      refine finset_prod_lt_prod_of_pos (fun i _ ↦ Finset.prod_pos fun j hj ↦
          sub_pos.mpr (hx_strict (Finset.mem_Ioi.mp hj))) (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · refine Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr
          (hx_strict.monotone (Finset.mem_Ioi.mp hj).le)) fun j hj ↦ ?_
        have hiM : i ≠ Fin.last M :=
          (lt_of_lt_of_le (Finset.mem_Ioi.mp hj) (Fin.le_last j)).ne
        by_cases hjM : j = Fin.last M
        · subst hjM; simp only [y, Function.update_self, Function.update_of_ne hiM]; linarith
        · simp [y, hiM, hjM]
      · refine finset_prod_lt_prod_of_pos
            (fun j hj ↦ sub_pos.mpr (hx_strict (Finset.mem_Ioi.mp hj)))
            (fun j hj ↦ ?_) ⟨Fin.last M, Finset.mem_Ioi.mpr h0_lt_last, ?_⟩
        · have h0M : (0 : Fin (M + 1)) ≠ Fin.last M := h0_lt_last.ne
          by_cases hjM : j = Fin.last M
          · subst hjM; simp only [y, Function.update_self, Function.update_of_ne h0M]; linarith
          · simp [y, h0M, hjM]
        · have h0M : (0 : Fin (M + 1)) ≠ Fin.last M := h0_lt_last.ne
          simp only [y, Function.update_self, Function.update_of_ne h0M]; linarith
    exact not_lt_of_ge (hmax ⟨hy_mono, hy_mem⟩) hlt_prod

private lemma interior_stieltjes_equilibrium {M : ℕ} {x : Fin (M + 1) → ℝ}
    (hx_strict : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn vandermondeAbsProd
      {y : Fin (M + 1) → ℝ | Monotone y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x)
    {r : Fin (M + 1)} (hr0 : r ≠ 0) (hrM : r ≠ Fin.last M) :
    ∑ j ∈ Finset.univ.erase r, (x r - x j)⁻¹ = 0 := by
  have hr_pos : 0 < r.val := Fin.pos_of_ne_zero hr0
  have hr_lt : r.val < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (Fin.ext_iff.not.mp hrM)
  let r_prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
  let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
  have hprev_lt : r_prev < r := Fin.lt_def.mpr (by dsimp [r_prev]; omega)
  have hlt_next : r < r_next := Fin.lt_def.mpr (by dsimp [r_next]; omega)
  let g : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.univ.erase r, Real.log |t - x j|
  have hg_max : IsMaxOn g (Set.Ioo (x r_prev) (x r_next)) (x r) := by
    intro t ht
    change g t ≤ g (x r)
    let y : Fin (M + 1) → ℝ := Function.update x r t
    have hy_strict : StrictMono y := by
      intro i j hij
      by_cases hir : i = r
      · subst hir
        have hjr : j ≠ i := hij.ne'
        have hnext_le : r_next ≤ j := Fin.le_def.mpr (by dsimp [r_next]; exact hij)
        simp only [y, Function.update_self, Function.update_of_ne hjr]
        exact lt_of_lt_of_le ht.2 (hx_strict.monotone hnext_le)
      · by_cases hjr : j = r
        · subst hjr
          have hle_prev : i ≤ r_prev := Fin.le_def.mpr (by dsimp [r_prev]; omega)
          simp only [y, Function.update_self, Function.update_of_ne hir]
          exact lt_of_le_of_lt (hx_strict.monotone hle_prev) ht.1
        · simp only [y, Function.update_of_ne hir, Function.update_of_ne hjr]
          exact hx_strict hij
    have hy_mem : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      by_cases hir : i = r
      · subst hir
        simp only [y, Function.update_self]
        exact ⟨le_trans (hx_mem r_prev).1 ht.1.le, le_trans ht.2.le (hx_mem r_next).2⟩
      · simpa [y, hir] using hx_mem i
    have hv_le : vandermondeAbsProd y ≤ vandermondeAbsProd x :=
      hmax ⟨hy_strict.monotone, hy_mem⟩
    have hlog_le : logVandermondeSum (Function.update x r t) ≤ logVandermondeSum x :=
      (logVandermondeSum_le_iff_vandermondeAbsProd_le hy_strict.injective
        hx_strict.injective).mpr hv_le
    have hupd_t := logVandermondeSum_update x r t
    have hupd_r := logVandermondeSum_update x r (x r)
    rw [Function.update_eq_self] at hupd_r
    rw [hupd_t, hupd_r] at hlog_le
    dsimp only [g]
    linarith
  have hloc : IsLocalMax g (x r) :=
    hg_max.isLocalMax (Ioo_mem_nhds (hx_strict hprev_lt) (hx_strict hlt_next))
  have hderiv : HasDerivAt g (∑ j ∈ Finset.univ.erase r, (x r - x j)⁻¹) (x r) := by
    have hg_sum : g = ∑ j ∈ Finset.univ.erase r, fun t : ℝ ↦ Real.log |t - x j| := by
      ext t; simp [g]
    rw [hg_sum]
    refine HasDerivAt.sum fun j hj ↦ ?_
    have hne : x r - x j ≠ 0 :=
      sub_ne_zero.mpr (hx_strict.injective.ne (Finset.mem_erase.mp hj).1.symm)
    have hfun : (fun t : ℝ ↦ Real.log |t - x j|) = fun t : ℝ ↦ Real.log (t - x j) :=
      funext fun t ↦ Real.log_abs _
    rw [hfun]
    have hd := ((hasDerivAt_id (x r)).sub_const (x j)).log hne
    rwa [one_div] at hd
  exact hloc.hasDerivAt_eq_zero hderiv

private lemma eq_monic_derivative_shiftedLegendreReal_of_jacobiLobattoOp {M : ℕ} (hM2 : 1 < M)
    {q : ℝ[X]} (hq_monic : q.Monic) (hq_deg : q.natDegree = M - 1)
    (hTq_eq : jacobiLobattoOp q =
      -Polynomial.C (((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) + 3)) * q) :
    q = Polynomial.C (shiftedLegendreReal M).derivative.leadingCoeff⁻¹ *
        (shiftedLegendreReal M).derivative ∧
      (shiftedLegendreReal M).derivative ≠ 0 := by
  have hM : 1 ≤ M := hM2.le
  set m : ℕ := M - 1 with hm_def
  have hm1 : 1 ≤ m := by omega
  set p₀ : ℝ[X] := (shiftedLegendreReal M).derivative
  have hp₀_deg : p₀.natDegree = m := by
    rw [Polynomial.natDegree_derivative, natDegree_shiftedLegendreReal]
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp₀_deg
    omega
  set p : ℝ[X] := Polynomial.C p₀.leadingCoeff⁻¹ * p₀
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)]
  have hp_deg : p.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)),
      hp₀_deg]
  set r : ℝ[X] := q - p
  have hr_deg : r.natDegree < m := by
    have hle : r.natDegree ≤ m - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le (show m ≤ N by omega) with hEqN | hN_gt
      · subst hEqN
        have hqm : q.coeff m = 1 := by
          rw [← hq_deg, ← Polynomial.leadingCoeff]; exact hq_monic.leadingCoeff
        have hpm : p.coeff m = 1 := by
          rw [← hp_deg, ← Polynomial.leadingCoeff]; exact hp_monic.leadingCoeff
        rw [hqm, hpm, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hN_gt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hN_gt), sub_self]
    omega
  have hr_eq_zero : r = 0 := by
    by_contra hr_ne
    have hint_q : ∫ t in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * q).eval t * r.eval t = 0 :=
      integral_weight_eigenpoly_mul_eq_zero hTq_eq hr_deg
    have hint_p₀ : ∫ t in (0 : ℝ)..1,
        (Polynomial.X * (1 - Polynomial.X) * p₀).eval t * r.eval t = 0 :=
      integral_lobattoPoly_mul_eq_zero hM hr_deg
    have hint_r2 : ∫ t in (0 : ℝ)..1, t * (1 - t) * (r.eval t) ^ 2 = 0 := by
      have hfun : ∀ t : ℝ, t * (1 - t) * (r.eval t) ^ 2 =
          (Polynomial.X * (1 - Polynomial.X) * q).eval t * r.eval t -
            p₀.leadingCoeff⁻¹ *
              ((Polynomial.X * (1 - Polynomial.X) * p₀).eval t * r.eval t) := fun t ↦ by
        simp only [r, p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      simp_rw [hfun]
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ (Polynomial.X * (1 - Polynomial.X) * q).eval t * r.eval t)
          MeasureTheory.volume 0 1 :=
        ((Polynomial.X * (1 - Polynomial.X) * q).continuous.mul
          r.continuous).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ p₀.leadingCoeff⁻¹ *
            ((Polynomial.X * (1 - Polynomial.X) * p₀).eval t * r.eval t))
          MeasureTheory.volume 0 1 :=
        (((Polynomial.X * (1 - Polynomial.X) * p₀).continuous.mul
          r.continuous).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        hint_q, hint_p₀, mul_zero, sub_self]
    have hexists_ne : ∃ c ∈ Set.Ioo (0 : ℝ) 1, r.eval c ≠ 0 := by
      by_contra hall
      push Not at hall
      let pts : Fin (m + 1) → ℝ := fun k ↦ ((k.val : ℝ) + 1) / ((m : ℝ) + 2)
      have hpts_inj : Function.Injective pts := by
        intro k₁ k₂ hk
        dsimp only [pts] at hk
        have hden : ((m : ℝ) + 2) ≠ 0 := by positivity
        have hnum : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := (div_left_inj₀ hden).mp hk
        exact Fin.ext (Nat.cast_injective (add_right_cancel hnum))
      have hpts_Ioo : ∀ k, pts k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
        dsimp only [pts]
        have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hk_lt : (k.val : ℝ) + 1 < (m : ℝ) + 2 := by
          have := k.isLt; exact_mod_cast (by omega : k.val + 1 < m + 2)
        exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr hk_lt⟩
      have hsub_pts : Finset.univ.image pts ⊆ r.roots.toFinset := by
        intro y hy
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hr_ne).mpr (hall (pts k) (hpts_Ioo k)))
      have hm1_le : m + 1 ≤ r.natDegree := by
        calc m + 1 = (Finset.univ.image pts).card := by
              rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ r.roots.toFinset.card := Finset.card_le_card hsub_pts
          _ ≤ r.roots.card := Multiset.toFinset_card_le _
          _ ≤ r.natDegree := Polynomial.card_roots' r
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := hexists_ne
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, t * (1 - t) * (r.eval t) ^ 2 := by
      have hcont : Continuous fun t : ℝ ↦ t * (1 - t) * (r.eval t) ^ 2 :=
        ((continuous_id.mul (continuous_const.sub continuous_id)).mul
          (r.continuous.pow 2))
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const hcont.continuousOn
        (fun t ht ↦ mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) (sq_nonneg _))
        ⟨c, Set.Ioo_subset_Icc_self hc_mem,
          mul_pos (mul_pos hc_mem.1 (sub_pos.mpr hc_mem.2)) (sq_pos_of_ne_zero hc_ne)⟩
    linarith
  exact ⟨sub_eq_zero.mp hr_eq_zero, hp₀_ne⟩

/-- **Stieltjes (1885) – Schur (1918) uniqueness theorem on `[0, 1]`**: for `1 ≤ M`, any monotone
maximizer of `vandermondeAbsProd` on `[0, 1]^{M + 1}` coincides with `gaussLobattoUnitNodes M`. -/
theorem eq_gaussLobattoUnitNodes_of_monotone_isMaxOn_vandermondeAbsProd {M : ℕ} (hM : 1 ≤ M)
    {x : Fin (M + 1) → ℝ} (hx_mono : Monotone x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn vandermondeAbsProd
      {y : Fin (M + 1) → ℝ | Monotone y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x) :
    x = gaussLobattoUnitNodes M := by
  have hgll_mem : gaussLobattoUnitNodes M ∈
      {y : Fin (M + 1) → ℝ | Monotone y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} :=
    ⟨(strictMono_gaussLobattoUnitNodes hM).monotone, gaussLobattoUnitNodes_mem_Icc M⟩
  have hx_pos : 0 < vandermondeAbsProd x :=
    lt_of_lt_of_le (vandermondeAbsProd_pos_iff.mpr (injective_gaussLobattoUnitNodes M))
      (hmax hgll_mem)
  have hx_strict : StrictMono x :=
    hx_mono.strictMono_of_injective (vandermondeAbsProd_pos_iff.mp hx_pos)
  obtain ⟨hx0, hxM⟩ := endpoints_of_monotone_isMaxOn_vandermondeAbsProd hM hx_strict hx_mem hmax
  rcases eq_or_lt_of_le hM with hM1 | hM2
  · subst hM1
    refine eq_gaussLobattoUnitNodes_of_strictMono_lobatto_roots le_rfl hx_strict fun j ↦ ?_
    fin_cases j
    · simp [Fin.zero_eta, hx0]
    · have hx1 : x 1 = 1 := hxM
      simp [Fin.mk_one, hx1]
  · set m : ℕ := M - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    let emb : Fin m ↪ Fin (M + 1) :=
      ⟨fun i ↦ ⟨i.val + 1, by omega⟩,
        fun i₁ i₂ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    have hemb_val : ∀ i : Fin m, (emb i).val = i.val + 1 := fun _ ↦ rfl
    let z : Fin m → ℝ := fun i ↦ x (emb i)
    have hz_strict : StrictMono z := fun i₁ i₂ hlt ↦
      hx_strict (Fin.lt_def.mpr (by rw [hemb_val, hemb_val]; omega))
    let q : ℝ[X] := ∏ i : Fin m, (Polynomial.X - Polynomial.C (z i))
    have hq_monic : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hq_deg : q.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
    have hmap_int :
        Finset.univ.map emb = (Finset.univ.erase (0 : Fin (M + 1))).erase (Fin.last M) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨?_, ?_⟩
        · intro hEq
          have hv := congrArg Fin.val hEq
          rw [hemb_val, Fin.val_last] at hv
          have := i.isLt; omega
        · intro hEq
          have hv := congrArg Fin.val hEq
          rw [hemb_val, Fin.val_zero] at hv; omega
      · rintro ⟨hjM, hj0⟩
        have hj_pos : 0 < j.val := Fin.pos_of_ne_zero hj0
        have hj_lt : j.val < M :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.ext_iff.not.mp hjM)
        exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by rw [hemb_val]; dsimp; omega)⟩
    have h0_ne_last : (0 : Fin (M + 1)) ≠ Fin.last M := by simp [Fin.ext_iff]; omega
    have hlast_mem : Fin.last M ∈ Finset.univ.erase (0 : Fin (M + 1)) :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    have hnodal : ∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (x j)) =
        -(Polynomial.X * (1 - Polynomial.X) * q) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1))),
        ← Finset.mul_prod_erase (Finset.univ.erase 0) _ hlast_mem, ← hmap_int, Finset.prod_map]
      simp only [hx0, hxM, map_zero, map_one, sub_zero]
      change Polynomial.X * ((Polynomial.X - 1) * q) = -(Polynomial.X * (1 - Polynomial.X) * q)
      ring
    have hnodal_deriv2 :
        (∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (x j))).derivative.derivative =
          2 * q - jacobiLobattoOp q := by
      rw [hnodal]
      simp only [jacobiLobattoOp, Polynomial.derivative_neg, Polynomial.derivative_mul,
        Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, Polynomial.derivative_zero]
      ring
    have hTq_roots : ∀ i : Fin m,
        (jacobiLobattoOp q + Polynomial.C ((m : ℝ) * ((m : ℝ) + 3)) * q).eval (z i) = 0 := by
      intro i
      have hqi : q.eval (z i) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hi0 : emb i ≠ 0 := by
        intro hEq; have hv := congrArg Fin.val hEq; rw [hemb_val, Fin.val_zero] at hv; omega
      have hiM : emb i ≠ Fin.last M := by
        intro hEq; have hv := congrArg Fin.val hEq
        rw [hemb_val, Fin.val_last] at hv; have := i.isLt; omega
      have heq0 := interior_stieltjes_equilibrium hx_strict hx_mem hmax hi0 hiM
      have hd2 := eval_second_deriv_prod_X_sub_C hx_strict.injective (emb i)
      rw [heq0, mul_zero] at hd2
      have hsub2 := congrArg (Polynomial.eval (z i)) hnodal_deriv2
      change (∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (x j))).derivative.derivative.eval
        (x (emb i)) = (2 * q - jacobiLobattoOp q).eval (z i) at hsub2
      rw [hd2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, hqi, mul_zero,
        zero_sub] at hsub2
      have hT0 : (jacobiLobattoOp q).eval (z i) = 0 := neg_eq_zero.mp hsub2.symm
      simp [hT0, hqi]
    have hTq_eq : jacobiLobattoOp q = -Polynomial.C ((m : ℝ) * ((m : ℝ) + 3)) * q := by
      let L : ℝ[X] := jacobiLobattoOp q + Polynomial.C ((m : ℝ) * ((m : ℝ) + 3)) * q
      have hL0 : L = 0 := by
        by_contra hL_ne
        have hdeg_lt : L.natDegree < m := natDegree_jacobiLobattoOp_eigen_lt hm1 hq_deg.le
        have hsub_roots : Finset.univ.image z ⊆ L.roots.toFinset := by
          intro y hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL_ne).mpr (hTq_roots i))
        have hm_le : m ≤ L.natDegree := by
          calc m = (Finset.univ.image z).card := by
                rw [Finset.card_image_of_injective _ hz_strict.injective, Finset.card_univ,
                  Fintype.card_fin]
            _ ≤ L.roots.toFinset.card := Finset.card_le_card hsub_roots
            _ ≤ L.roots.card := Multiset.toFinset_card_le _
            _ ≤ L.natDegree := Polynomial.card_roots' L
        omega
      rw [eq_neg_of_add_eq_zero_left hL0, neg_mul]
    obtain ⟨hq_eq_p, hp₀_ne⟩ :=
      eq_monic_derivative_shiftedLegendreReal_of_jacobiLobattoOp hM2 hq_monic hq_deg hTq_eq
    refine eq_gaussLobattoUnitNodes_of_strictMono_lobatto_roots hM hx_strict fun j ↦ ?_
    by_cases hj0 : j = 0
    · simp [hj0, hx0]
    · by_cases hjM : j = Fin.last M
      · simp [hjM, hxM]
      · have hj_mem : j ∈ Finset.univ.map emb := by
          rw [hmap_int]
          exact Finset.mem_erase.mpr ⟨hjM, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj_mem
        have hqi : q.eval (z i) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        rw [hq_eq_p] at hqi
        simp only [Polynomial.eval_mul, Polynomial.eval_C] at hqi
        have hp₀_zero : (shiftedLegendreReal M).derivative.eval (z i) = 0 :=
          (mul_eq_zero.mp hqi).resolve_left
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne))
        rw [Polynomial.eval_mul, hp₀_zero, mul_zero]

/-- **Stieltjes (1885) – Schur (1918) global optimality theorem on `[0, 1]`**: for `1 ≤ M`, the
Gauss–Lobatto–Legendre nodes `gaussLobattoUnitNodes M` globally maximize `vandermondeAbsProd` over
all `(M + 1)`-tuples in `[0, 1]^{M + 1}`. -/
theorem isMaxOn_vandermondeAbsProd_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    IsMaxOn vandermondeAbsProd {x : Fin (M + 1) → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (gaussLobattoUnitNodes M) := by
  let S : Set (Fin (M + 1) → ℝ) :=
    {y : Fin (M + 1) → ℝ | Monotone y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}
  have hS_eq : S = (Set.pi Set.univ fun _ : Fin (M + 1) ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ (i : Fin (M + 1)) (j : Fin (M + 1)) (_ : i ≤ j), {y : Fin (M + 1) → ℝ | y i ≤ y j} := by
    ext y
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter, Monotone]
    exact and_comm
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  have hS_nonempty : S.Nonempty :=
    ⟨gaussLobattoUnitNodes M, (strictMono_gaussLobattoUnitNodes hM).monotone,
      gaussLobattoUnitNodes_mem_Icc M⟩
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty continuous_vandermondeAbsProd.continuousOn
  have hxStar_eq : xStar = gaussLobattoUnitNodes M :=
    eq_gaussLobattoUnitNodes_of_monotone_isMaxOn_vandermondeAbsProd hM hxStar_mem.1 hxStar_mem.2
      hxStar_max
  rw [hxStar_eq] at hxStar_max
  intro y hy
  let ySort : Fin (M + 1) → ℝ := y ∘ Tuple.sort y
  have hySort_mem : ySort ∈ S := ⟨Tuple.monotone_sort y, fun i ↦ hy (Tuple.sort y i)⟩
  calc vandermondeAbsProd y = vandermondeAbsProd ySort :=
        (vandermondeAbsProd_comp_perm y (Tuple.sort y)).symm
    _ ≤ vandermondeAbsProd (gaussLobattoUnitNodes M) := hxStar_max hySort_mem

/-- **Logarithmic Fekete optimality on `[0, 1]`**: for `1 ≤ M`, `gaussLobattoUnitNodes M` globally
maximizes `logVandermondeSum` over all injective `(M + 1)`-tuples in `[0, 1]`. -/
theorem isMaxOn_logVandermondeSum_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    IsMaxOn logVandermondeSum
      {x : Fin (M + 1) → ℝ | Function.Injective x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (gaussLobattoUnitNodes M) := by
  intro x ⟨hx_inj, hx_mem⟩
  exact (logVandermondeSum_le_iff_vandermondeAbsProd_le hx_inj
    (injective_gaussLobattoUnitNodes M)).mpr
    (isMaxOn_vandermondeAbsProd_gaussLobattoUnitNodes hM hx_mem)

/-- **Logarithmic Fekete optimality on strictly increasing tuples in `[0, 1]`** (`1 ≤ M`). -/
theorem isMaxOn_logVandermondeSum_strictMono_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    IsMaxOn logVandermondeSum
      {x : Fin (M + 1) → ℝ | StrictMono x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (gaussLobattoUnitNodes M) := by
  intro x ⟨hx_mono, hx_mem⟩
  exact isMaxOn_logVandermondeSum_gaussLobattoUnitNodes hM ⟨hx_mono.injective, hx_mem⟩

/-- **Logarithmic Fekete uniqueness on `[0, 1]`**: for `1 ≤ M`, any strictly increasing maximizer
of `logVandermondeSum` on `[0, 1]` coincides with `gaussLobattoUnitNodes M`. -/
theorem eq_gaussLobattoUnitNodes_of_strictMono_isMaxOn_logVandermondeSum {M : ℕ} (hM : 1 ≤ M)
    {x : Fin (M + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn logVandermondeSum
      {y : Fin (M + 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x) :
    x = gaussLobattoUnitNodes M := by
  refine eq_gaussLobattoUnitNodes_of_monotone_isMaxOn_vandermondeAbsProd hM hx_mono.monotone
    hx_mem fun y ⟨hy_mono, hy_mem⟩ ↦ ?_
  change vandermondeAbsProd y ≤ vandermondeAbsProd x
  by_cases hy_inj : Function.Injective y
  · have hy_strict : StrictMono y := hy_mono.strictMono_of_injective hy_inj
    exact (logVandermondeSum_le_iff_vandermondeAbsProd_le hy_inj hx_mono.injective).mp
      (hmax ⟨hy_strict, hy_mem⟩)
  · rw [vandermondeAbsProd_eq_zero_iff.mpr hy_inj]
    exact vandermondeAbsProd_nonneg x

/-! ### Explicit low-order Gauss–Lobatto–Legendre node evaluations (`M = 1, 2, 3`) -/

/-- The `2`-point (`M = 1`) Gauss–Lobatto–Legendre nodes on `[0, 1]` are `![0, 1]`. -/
theorem gaussLobattoUnitNodes_one : gaussLobattoUnitNodes 1 = ![0, 1] := by
  ext j
  fin_cases j
  · exact gaussLobattoUnitNodes_zero 1
  · exact gaussLobattoUnitNodes_last le_rfl

/-- The `3`-point (`M = 2`) Gauss–Lobatto–Legendre nodes on `[0, 1]` are `![0, 1 / 2, 1]`. -/
theorem gaussLobattoUnitNodes_two : gaussLobattoUnitNodes 2 = ![0, 1 / 2, 1] := by
  have hderiv : Polynomial.C 2 * (shiftedLegendreReal 2).derivative =
      -12 + 24 * Polynomial.X := by
    have hrod := congrArg Polynomial.derivative (factorial_mul_shiftedLegendreReal_eq 2)
    rw [Polynomial.derivative_C_mul] at hrod
    have hexpand : (Polynomial.X ^ 2 * (1 - Polynomial.X : ℝ[X]) ^ 2) =
        Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
    have hcalc : Polynomial.derivative^[3]
        (Polynomial.X ^ 2 * (1 - Polynomial.X : ℝ[X]) ^ 2) =
        -12 + 24 * Polynomial.X := by
      rw [hexpand]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
        Polynomial.derivative_ofNat, Polynomial.C_eq_natCast]
      norm_num
      ring
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac, ← Function.iterate_succ_apply' Polynomial.derivative 2] at hrod
    exact hrod.trans hcalc
  let ξ : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hmono : StrictMono ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [ξ] at hij ⊢ <;>
      try { exact absurd hij (by decide) } <;> norm_num
  refine (eq_gaussLobattoUnitNodes_of_strictMono_lobatto_roots (by decide) hmono fun j ↦ ?_).symm
  have hp2 : ((shiftedLegendreReal 2).derivative).eval (1 / 2 : ℝ) = 0 := by
    have hev := congrArg (Polynomial.eval (1 / 2 : ℝ)) hderiv
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_X] at hev
    linarith
  fin_cases j
  · simp [ξ]
  · have hξ1 : ξ ⟨1, by decide⟩ = 1 / 2 := rfl
    simp only [hξ1, Polynomial.eval_mul, hp2, mul_zero]
  · simp [ξ]

/-- The `4`-point (`M = 3`) Gauss–Lobatto–Legendre nodes on `[0, 1]` are
`![0, (5 - √5) / 10, (5 + √5) / 10, 1]`. -/
theorem gaussLobattoUnitNodes_three :
    gaussLobattoUnitNodes 3 =
      ![0, (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1] := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hderiv : Polynomial.C 6 * (shiftedLegendreReal 3).derivative =
      -72 * (5 * Polynomial.X ^ 2 - 5 * Polynomial.X + 1) := by
    have hrod := congrArg Polynomial.derivative (factorial_mul_shiftedLegendreReal_eq 3)
    rw [Polynomial.derivative_C_mul] at hrod
    have hexpand : (Polynomial.X ^ 3 * (1 - Polynomial.X : ℝ[X]) ^ 3) =
        Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 -
          Polynomial.X ^ 6 := by ring
    have hcalc : Polynomial.derivative^[4]
        (Polynomial.X ^ 3 * (1 - Polynomial.X : ℝ[X]) ^ 3) =
        -72 * (5 * Polynomial.X ^ 2 - 5 * Polynomial.X + 1) := by
      rw [hexpand]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
        Polynomial.derivative_ofNat, Polynomial.C_eq_natCast]
      norm_num
      ring
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, ← Function.iterate_succ_apply' Polynomial.derivative 3] at hrod
    exact hrod.trans hcalc
  let ξ : Fin 4 → ℝ := ![0, (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1]
  have hmono : StrictMono ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [ξ] at hij ⊢ <;>
      try { exact absurd hij (by decide) } <;> linarith
  refine (eq_gaussLobattoUnitNodes_of_strictMono_lobatto_roots (by decide) hmono fun j ↦ ?_).symm
  have hroot_quad : ∀ t : ℝ, 5 * t ^ 2 - 5 * t + 1 = 0 →
      (shiftedLegendreReal 3).derivative.eval t = 0 := by
    intro t ht
    have hev := congrArg (Polynomial.eval t) hderiv
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ht, mul_zero] at hev
    linarith
  fin_cases j
  · simp [ξ]
  · have hq1 : 5 * ((5 - Real.sqrt 5) / 10) ^ 2 - 5 * ((5 - Real.sqrt 5) / 10) + 1 = 0 := by
      nlinarith [hsq5]
    have hξ1 : ξ ⟨1, by decide⟩ = (5 - Real.sqrt 5) / 10 := rfl
    simp only [hξ1, Polynomial.eval_mul, hroot_quad _ hq1, mul_zero]
  · have hq2 : 5 * ((5 + Real.sqrt 5) / 10) ^ 2 - 5 * ((5 + Real.sqrt 5) / 10) + 1 = 0 := by
      nlinarith [hsq5]
    have hξ2 : ξ ⟨2, by decide⟩ = (5 + Real.sqrt 5) / 10 := rfl
    simp only [hξ2, Polynomial.eval_mul, hroot_quad _ hq2, mul_zero]
  · simp [ξ]

end Quadrature
