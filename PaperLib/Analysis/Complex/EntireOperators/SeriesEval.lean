/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.EntireOperators.Basic
public import PaperLib.Analysis.FockSpace.ExponentialType
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Power Series Evaluation, Zero Factorization, and Primitives on `H(ℂ)`

This module develops Wave 2 of the theory of continuous linear operators on the Fréchet algebra
$H(\mathbb{C}) = \mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of
entire functions endowed with the compact-open topology:

1. **Exponential-type stability of divided differences**:
   `Complex.isExponentialType1_dslope`, showing that `dslope f c` preserves
   `Complex.IsExponentialType1`.
2. **Taylor coefficients at the origin**:
   `TauCeti.HolomorphicFunctions.taylorCoeff`, its algebraic and scaling laws, global Taylor
   series expansion (`hasSum_taylorCoeff_mul_pow`, `tsum_taylorCoeff_mul_pow`), polynomial
   truncation rigidity (`eq_ofPoly_of_taylorCoeff_eq_zero`), and Cauchy sphere estimates
   (`norm_taylorCoeff_le_of_sphere_bound`).
3. **Divided difference at zero and zero-order factorization**:
   `TauCeti.HolomorphicFunctions.dslopeZero`, algebraic factorization
   `ofPoly_X_mul_dslopeZero_add_const`, unconditional coefficient shift
   `taylorCoeff_dslopeZero`, and `exists_factor_X_pow` extracting the maximal power of `X` at
   $0$ while preserving exponential type.
4. **Complex primitives and affine derivative right-inverses**:
   the continuous linear antiderivative operator `antiderivOp` via `Complex.wedgeIntegral`,
   the right-inverse identity `derivOp_comp_antiderivOp`, and the affine derivative
   right-inverse `affineDerivRightInv` satisfying `affineDerivCompDeriv_comp_rightInv`.
5. **Power series operator evaluation**:
   the predicate `HasSeriesOpEval`, uniqueness, algebraic and scaling compatibility,
   commutation with the base operator, nilpotent truncation, and zero-factor reduction
   (`HasSeriesOpEval.factor_X_pow`).

## Main declarations

* `Complex.isExponentialType1_dslope`: divided differences preserve exponential type.
* `TauCeti.HolomorphicFunctions.taylorCoeff`,
  `TauCeti.HolomorphicFunctions.hasSum_taylorCoeff_mul_pow`,
  `TauCeti.HolomorphicFunctions.eq_ofPoly_of_taylorCoeff_eq_zero`,
  `TauCeti.HolomorphicFunctions.norm_taylorCoeff_le_of_sphere_bound`:
  Taylor coefficients, global series convergence, polynomial rigidity, and Cauchy bounds.
* `TauCeti.HolomorphicFunctions.dslopeZero`,
  `TauCeti.HolomorphicFunctions.taylorCoeff_dslopeZero`,
  `TauCeti.HolomorphicFunctions.exists_factor_X_pow`:
  divided difference at $0$ and zero-order factorization in $H(\mathbb{C})$.
* `TauCeti.HolomorphicFunctions.antiderivOp`,
  `TauCeti.HolomorphicFunctions.derivOp_comp_antiderivOp`,
  `TauCeti.HolomorphicFunctions.compAffineOp_inv_comp`,
  `TauCeti.HolomorphicFunctions.affineDerivRightInv`,
  `TauCeti.HolomorphicFunctions.affineDerivCompDeriv_comp_rightInv`:
  complex primitive and affine derivative right-inverse operators on $H(\mathbb{C})$.
* `TauCeti.HolomorphicFunctions.HasSeriesOpEval`,
  `TauCeti.HolomorphicFunctions.HasSeriesOpEval.unique`,
  `TauCeti.HolomorphicFunctions.HasSeriesOpEval.smul_eq`,
  `TauCeti.HolomorphicFunctions.HasSeriesOpEval.comp_self`,
  `TauCeti.HolomorphicFunctions.HasSeriesOpEval.apply_of_pow_eq_zero`,
  `TauCeti.HolomorphicFunctions.HasSeriesOpEval.factor_X_pow`:
  power series operator evaluation and zero-factor reduction.

## References

* Alex Myers, Muhammadyusuf Odinaev, David Walmsley, *Two Families of Hypercyclic
  Non-Convolution Operators*, arXiv:2011.14208 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal Interval NNReal

namespace Complex

/-- Divided difference `dslope f c` preserves the one-variable exponential-type class
`Complex.IsExponentialType1`. -/
theorem isExponentialType1_dslope {f : ℂ → ℂ} (hf : IsExponentialType1 f) (c : ℂ) :
    IsExponentialType1 (dslope f c) := by
  obtain ⟨hdiff, C, hC, a, ha, hbound⟩ := (isExponentialType1_def f).mp hf
  have hdslope : Differentiable ℂ (dslope f c) :=
    differentiableOn_univ.mp
      ((differentiableOn_dslope Filter.univ_mem).mpr hdiff.differentiableOn)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall c 1).exists_bound_of_continuousOn hdslope.continuous.continuousOn
  let C' : ℝ := max (max M 0) (C + ‖f c‖) + 1
  have hC' : 0 < C' := by positivity
  refine (isExponentialType1_def (dslope f c)).mpr ⟨hdslope, C', hC', a, ha, fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (a * ‖z‖) := Real.one_le_exp (mul_nonneg ha.le (norm_nonneg z))
  by_cases hz : z ∈ Metric.closedBall c 1
  · calc
      ‖dslope f c z‖ ≤ M := hM z hz
      _ ≤ C' := by dsimp [C']; linarith [le_max_left M 0, le_max_left (max M 0) (C + ‖f c‖)]
      _ ≤ C' * Real.exp (a * ‖z‖) := le_mul_of_one_le_right hC'.le hexp
  · have hdist : 1 < ‖z - c‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hz
    have hne : z ≠ c := sub_ne_zero.mp (by intro h0; rw [h0, norm_zero] at hdist; linarith)
    have hdiv : ‖dslope f c z‖ = ‖f z - f c‖ / ‖z - c‖ := by
      rw [dslope_of_ne f hne, slope_def_field, norm_div]
    calc
      ‖dslope f c z‖ = ‖f z - f c‖ / ‖z - c‖ := hdiv
      _ ≤ ‖f z - f c‖ / 1 := by gcongr
      _ = ‖f z - f c‖ := div_one _
      _ ≤ ‖f z‖ + ‖f c‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (a * ‖z‖) + ‖f c‖ * Real.exp (a * ‖z‖) := by
        gcongr
        · exact hbound z
        · exact le_mul_of_one_le_right (norm_nonneg _) hexp
      _ = (C + ‖f c‖) * Real.exp (a * ‖z‖) := by ring
      _ ≤ C' * Real.exp (a * ‖z‖) := by
        gcongr
        dsimp [C']
        linarith [le_max_right (max M 0) (C + ‖f c‖)]

end Complex

namespace TauCeti.HolomorphicFunctions

/-! ### Section 1: Taylor Coefficients at the Origin -/

section TaylorCoefficients

/-- The `k`-th Taylor coefficient of an entire function `ψ ∈ H(ℂ)` centered at `0`. -/
noncomputable def taylorCoeff (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k (extend ψ) 0

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.taylorCoeff`. -/
theorem taylorCoeff_def (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff ψ k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (extend ψ) 0 :=
  rfl

/-- The `k`-th Taylor coefficient of `0` is `0`. -/
@[simp, grind =]
theorem taylorCoeff_zero (k : ℕ) :
    taylorCoeff (0 : holomorphicFunctions (⊤ : Opens ℂ)) k = 0 := by
  have h0 : extend (0 : holomorphicFunctions (⊤ : Opens ℂ)) = fun _ ↦ (0 : ℂ) :=
    extend_zero
  rw [taylorCoeff_def, h0, iteratedDeriv_const]
  simp

/-- The `k`-th Taylor coefficient of a constant `algebraMap ℂ H(ℂ) c` is `c` at `k = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem taylorCoeff_algebraMap (c : ℂ) (k : ℕ) :
    taylorCoeff (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c) k =
      if k = 0 then c else 0 := by
  have hc : extend (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c) = fun _ ↦ c :=
    funext (extend_algebraMap c)
  rw [taylorCoeff_def, hc]
  cases k with
  | zero => simp
  | succ k => simp [iteratedDeriv_const]

/-- The `k`-th Taylor coefficient of `1` is `1` at `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem taylorCoeff_one (k : ℕ) :
    taylorCoeff (1 : holomorphicFunctions (⊤ : Opens ℂ)) k = if k = 0 then 1 else 0 := by
  simpa only [map_one] using taylorCoeff_algebraMap 1 k

/-- Taylor coefficients are additive. -/
@[simp, grind =]
theorem taylorCoeff_add (ψ₁ ψ₂ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (ψ₁ + ψ₂) k = taylorCoeff ψ₁ k + taylorCoeff ψ₂ k := by
  have hsum : extend (ψ₁ + ψ₂) = extend ψ₁ + extend ψ₂ := funext (extend_add ψ₁ ψ₂)
  rw [taylorCoeff_def, hsum,
    iteratedDeriv_add (differentiable_extend ψ₁).contDiff.contDiffAt
      (differentiable_extend ψ₂).contDiff.contDiffAt,
    mul_add, ← taylorCoeff_def, ← taylorCoeff_def]

/-- Taylor coefficients commute with negation. -/
@[simp, grind =]
theorem taylorCoeff_neg (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (-ψ) k = -taylorCoeff ψ k := by
  have hneg : extend (-ψ) = -extend ψ := funext (extend_neg ψ)
  rw [taylorCoeff_def, hneg, iteratedDeriv_neg, mul_neg, ← taylorCoeff_def]

/-- Taylor coefficients commute with subtraction. -/
@[simp, grind =]
theorem taylorCoeff_sub (ψ₁ ψ₂ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (ψ₁ - ψ₂) k = taylorCoeff ψ₁ k - taylorCoeff ψ₂ k := by
  rw [sub_eq_add_neg, taylorCoeff_add, taylorCoeff_neg, ← sub_eq_add_neg]

/-- Taylor coefficients are `ℂ`-homogeneous. -/
@[simp, grind =]
theorem taylorCoeff_smul (c : ℂ) (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (c • ψ) k = c * taylorCoeff ψ k := by
  have hsmul : extend (c • ψ) = c • extend ψ := funext (extend_smul c ψ)
  rw [taylorCoeff_def, hsmul, iteratedDeriv_const_smul_field, smul_eq_mul, mul_left_comm,
    ← taylorCoeff_def]

/-- The `k`-th Taylor coefficient of an embedded polynomial `ofPoly p` is `p.coeff k`. -/
@[simp, grind =]
theorem taylorCoeff_ofPoly (p : Polynomial ℂ) (k : ℕ) :
    taylorCoeff (ofPoly p) k = p.coeff k := by
  have hpoly : extend (ofPoly p) = fun z ↦
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    funext z
    rw [extend_ofPoly, Polynomial.eval_eq_sum_range]
  rw [taylorCoeff_def, hpoly, iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hk : k ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_left_comm, inv_mul_cancel₀ hfac, mul_one]
    · intro i _ hik
      simp [Ne.symm hik]
    · intro hnot
      exact (hnot hk).elim
  · have hzero : ∀ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * ((if k = i then i.factorial else 0 : ℕ) : ℂ) = 0 := by
      intro i hi
      have hne : k ≠ i := fun heq ↦ hk (heq ▸ hi)
      simp [hne]
    rw [Finset.sum_eq_zero hzero, mul_zero]
    have hlt : p.natDegree < k :=
      Nat.lt_of_succ_le (by simpa only [Finset.mem_range, not_lt] using hk)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

/-- The `k`-th Taylor coefficient of the embedded monomial `ofPoly (Polynomial.X ^ n)`. -/
theorem taylorCoeff_ofPoly_X_pow (n k : ℕ) :
    taylorCoeff (ofPoly (Polynomial.X ^ n)) k = if k = n then 1 else 0 := by
  rw [taylorCoeff_ofPoly, Polynomial.coeff_X_pow]

/-- The `k`-th Taylor coefficient of `expFun a` is `a ^ k / k!`. -/
@[simp, grind =]
theorem taylorCoeff_expFun (a : ℂ) (k : ℕ) :
    taylorCoeff (expFun a) k = a ^ k / (k.factorial : ℂ) := by
  rw [taylorCoeff_def, ← extend_derivOp_pow, derivOp_pow_expFun, extend_smul, extend_expFun,
    mul_zero, Complex.exp_zero, mul_one, div_eq_inv_mul, mul_comm]

/-- Rescaling the argument by `lam` multiplies the `k`-th Taylor coefficient by `lam ^ k`. -/
@[simp, grind =]
theorem taylorCoeff_ofEntire_scale (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (lam : ℂ)
    (h : Differentiable ℂ (fun z ↦ extend ψ (lam * z))) (k : ℕ) :
    taylorCoeff (ofEntire (fun z ↦ extend ψ (lam * z)) h) k = lam ^ k * taylorCoeff ψ k := by
  rw [taylorCoeff_def]
  have hext : extend (ofEntire (fun z ↦ extend ψ (lam * z)) h) = fun z ↦ extend ψ (lam * z) :=
    funext (extend_ofEntire _ h)
  rw [hext, iteratedDeriv_comp_const_mul (differentiable_extend ψ).contDiff lam]
  dsimp only
  rw [mul_zero, mul_left_comm, ← taylorCoeff_def]

/-- Cauchy product formula for the `k`-th Taylor coefficient of `ψ₁ * ψ₂`. -/
@[simp, grind =]
theorem taylorCoeff_mul (ψ₁ ψ₂ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (ψ₁ * ψ₂) k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff ψ₁ i * taylorCoeff ψ₂ (k - i) := by
  have hmul : extend (ψ₁ * ψ₂) = extend ψ₁ * extend ψ₂ := funext (extend_mul ψ₁ ψ₂)
  rw [taylorCoeff_def, hmul,
    iteratedDeriv_mul (differentiable_extend ψ₁).contDiff.contDiffAt
      (differentiable_extend ψ₂).contDiff.contDiffAt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hinv : (k.choose i : ℂ) * (k.factorial : ℂ)⁻¹ =
      (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ := by
    field_simp
    exact hchoose
  rw [taylorCoeff_def, taylorCoeff_def]
  calc
    (k.factorial : ℂ)⁻¹ *
        ((k.choose i : ℂ) * iteratedDeriv i (extend ψ₁) 0 * iteratedDeriv (k - i) (extend ψ₂) 0)
      = ((k.choose i : ℂ) * (k.factorial : ℂ)⁻¹) *
          iteratedDeriv i (extend ψ₁) 0 * iteratedDeriv (k - i) (extend ψ₂) 0 := by ring
    _ = ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹) *
          iteratedDeriv i (extend ψ₁) 0 * iteratedDeriv (k - i) (extend ψ₂) 0 := by
        rw [hinv]
    _ = ((i.factorial : ℂ)⁻¹ * iteratedDeriv i (extend ψ₁) 0) *
          (((k - i).factorial : ℂ)⁻¹ * iteratedDeriv (k - i) (extend ψ₂) 0) := by ring

/-- Every entire function `ψ ∈ H(ℂ)` is represented by its global Taylor series at `0`. -/
theorem hasSum_taylorCoeff_mul_pow (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    HasSum (fun k ↦ taylorCoeff ψ k * z ^ k) (extend ψ z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_extend ψ) 0 z
  refine h.congr_fun fun k ↦ ?_
  rw [taylorCoeff_def, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- `tsum` form of the global Taylor expansion at `0` in `H(ℂ)`. -/
theorem tsum_taylorCoeff_mul_pow (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    ∑' k : ℕ, taylorCoeff ψ k * z ^ k = extend ψ z :=
  (hasSum_taylorCoeff_mul_pow ψ z).tsum_eq

/-- Value of `taylorCoeff ψ 0`. -/
theorem taylorCoeff_apply_zero (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    taylorCoeff ψ 0 = extend ψ 0 := by
  simp [taylorCoeff_def]

/-- Value of `taylorCoeff ψ 1`. -/
theorem taylorCoeff_apply_one (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    taylorCoeff ψ 1 = deriv (extend ψ) 0 := by
  simp [taylorCoeff_def]

/-- **Polynomial truncation rigidity**: if all Taylor coefficients of `ψ ∈ H(ℂ)` above degree `m`
vanish, then `ψ` is the polynomial `∑ k ∈ Finset.range (m + 1), C (taylorCoeff ψ k) * X ^ k`. -/
theorem eq_ofPoly_of_taylorCoeff_eq_zero {ψ : holomorphicFunctions (⊤ : Opens ℂ)} {m : ℕ}
    (h : ∀ k > m, taylorCoeff ψ k = 0) :
    ψ = ofPoly (∑ k ∈ Finset.range (m + 1), Polynomial.C (taylorCoeff ψ k) * Polynomial.X ^ k) := by
  ext z
  have hs := hasSum_taylorCoeff_mul_pow ψ z
  have hfin : HasSum (fun k ↦ taylorCoeff ψ k * z ^ k)
      (∑ k ∈ Finset.range (m + 1), taylorCoeff ψ k * z ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hgt : m < k := Nat.lt_of_succ_le (by simpa only [Finset.mem_range, not_lt] using hk)
    rw [h k hgt, zero_mul]
  rw [hs.unique hfin]
  simp

/-- **Cauchy sphere estimate** for Taylor coefficients of `ψ ∈ H(ℂ)`. -/
theorem norm_taylorCoeff_le_of_sphere_bound {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {r M : ℝ} (hr : 0 < r) (hM : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖extend ψ w‖ ≤ M) (k : ℕ) :
    ‖taylorCoeff ψ k‖ ≤ M / r ^ k := by
  have hle := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (differentiable_extend ψ).diffContOnCl hM
  rw [taylorCoeff_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc
    (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (extend ψ) 0‖
      ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / r ^ k) := by
        gcongr
    _ = M / r ^ k := by
        field_simp

end TaylorCoefficients

/-! ### Section 2: Divided Difference at Zero and Zero-Order Factorization -/

section ZeroFactorization

/-- The divided difference operator at `0`, sending `ψ ∈ H(ℂ)` to `dslope (extend ψ) 0`. -/
noncomputable def dslopeZero (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    holomorphicFunctions (⊤ : Opens ℂ) :=
  ofEntire (dslope (extend ψ) 0)
    (differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (differentiable_extend ψ).differentiableOn))

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.dslopeZero`. -/
theorem dslopeZero_def (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    dslopeZero ψ =
      ofEntire (dslope (extend ψ) 0)
        (differentiableOn_univ.mp
          ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
            (differentiable_extend ψ).differentiableOn)) :=
  rfl

/-- Evaluation of `extend (dslopeZero ψ)` away from `0`. -/
@[simp, grind =]
theorem extend_dslopeZero_of_ne (ψ : holomorphicFunctions (⊤ : Opens ℂ)) {z : ℂ} (hz : z ≠ 0) :
    extend (dslopeZero ψ) z = (extend ψ z - extend ψ 0) / z := by
  rw [dslopeZero_def, extend_ofEntire, dslope_of_ne (extend ψ) hz, slope_def_field, sub_zero]

/-- Evaluation of `extend (dslopeZero ψ)` at `0`. -/
@[simp, grind =]
theorem extend_dslopeZero_zero (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    extend (dslopeZero ψ) 0 = deriv (extend ψ) 0 := by
  rw [dslopeZero_def, extend_ofEntire, dslope_same]

/-- Algebraic identity `X * dslopeZero ψ + ψ(0) = ψ` in `H(ℂ)`. -/
theorem ofPoly_X_mul_dslopeZero_add_const (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    ofPoly Polynomial.X * dslopeZero ψ +
      algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) (extend ψ 0) = ψ := by
  ext z
  simp only [extend_add, extend_mul, extend_ofPoly, Polynomial.eval_X, extend_algebraMap]
  rw [dslopeZero_def, extend_ofEntire]
  have h := sub_smul_dslope (extend ψ) 0 z
  rw [sub_zero, smul_eq_mul] at h
  rw [h, sub_add_cancel]

/-- When `extend ψ 0 = 0`, `dslopeZero ψ` factors `ψ` by `ofPoly Polynomial.X`. -/
theorem ofPoly_X_mul_dslopeZero_of_apply_zero {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : extend ψ 0 = 0) :
    ofPoly Polynomial.X * dslopeZero ψ = ψ := by
  have h0 := ofPoly_X_mul_dslopeZero_add_const ψ
  rwa [h, map_zero, add_zero] at h0

/-- Unconditional Taylor coefficient shift for `dslopeZero`:
`taylorCoeff (dslopeZero ψ) k = taylorCoeff ψ (k + 1)`. -/
theorem taylorCoeff_dslopeZero (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    taylorCoeff (dslopeZero ψ) k = taylorCoeff ψ (k + 1) := by
  have h := congrArg (fun f ↦ taylorCoeff f (k + 1)) (ofPoly_X_mul_dslopeZero_add_const ψ)
  simp only [taylorCoeff_add, taylorCoeff_algebraMap, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, add_zero, taylorCoeff_mul] at h
  have hX : ∀ i : ℕ, taylorCoeff (ofPoly Polynomial.X) i = if i = 1 then 1 else 0 := fun i ↦ by
    rw [taylorCoeff_ofPoly, Polynomial.coeff_X]
  simp_rw [hX] at h
  rw [Finset.sum_eq_single 1] at h
  · simpa using h
  · intro i _ hi
    simp [hi]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

private lemma taylorCoeff_dslopeZero_iterate (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (m k : ℕ) :
    taylorCoeff (dslopeZero^[m] ψ) k = taylorCoeff ψ (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', taylorCoeff_dslopeZero, ih]
    ring_nf

private lemma ofPoly_X_pow_mul_dslopeZero_iterate {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (m : ℕ) (h : ∀ i < m, taylorCoeff ψ i = 0) :
    ofPoly (Polynomial.X ^ m) * dslopeZero^[m] ψ = ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ i < m, taylorCoeff ψ i = 0 := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have h0 : extend (dslopeZero^[m] ψ) 0 = 0 := by
      rw [← taylorCoeff_apply_zero, taylorCoeff_dslopeZero_iterate, zero_add]
      exact h m (Nat.lt_succ_self m)
    rw [Function.iterate_succ_apply', pow_succ, map_mul, mul_assoc,
      ofPoly_X_mul_dslopeZero_of_apply_zero h0, ih hm]

private lemma isExponentialType1_dslopeZero {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend ψ)) :
    Complex.IsExponentialType1 (extend (dslopeZero ψ)) := by
  have hext : extend (dslopeZero ψ) = dslope (extend ψ) 0 := by
    funext z
    rw [dslopeZero_def, extend_ofEntire]
  rw [hext]
  exact Complex.isExponentialType1_dslope h 0

private lemma isExponentialType1_dslopeZero_iterate {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend ψ)) (m : ℕ) :
    Complex.IsExponentialType1 (extend (dslopeZero^[m] ψ)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isExponentialType1_dslopeZero ih

/-- **Zero-order power factorization** in `H(ℂ)`: every nonzero `ψ ∈ H(ℂ)` factors as
`ofPoly (Polynomial.X ^ ℓ) * ξ` with `extend ξ 0 ≠ 0`, `0 < ℓ` whenever `extend ψ 0 = 0`, and
preservation of `Complex.IsExponentialType1`. -/
theorem exists_factor_X_pow {ψ : holomorphicFunctions (⊤ : Opens ℂ)} (hψ : ψ ≠ 0) :
    ∃ (ℓ : ℕ) (ξ : holomorphicFunctions (⊤ : Opens ℂ)),
      extend ξ 0 ≠ 0 ∧
      ψ = ofPoly (Polynomial.X ^ ℓ) * ξ ∧
      (extend ψ 0 = 0 → 0 < ℓ) ∧
      (Complex.IsExponentialType1 (extend ψ) → Complex.IsExponentialType1 (extend ξ)) := by
  have hex : ∃ k : ℕ, taylorCoeff ψ k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hψ
    ext z
    have hs := (hasSum_taylorCoeff_mul_pow ψ z).congr_fun fun k ↦ by rw [hall k, zero_mul]
    rw [hs.unique hasSum_zero, extend_zero, Pi.zero_apply]
  classical
  let ℓ : ℕ := Nat.find hex
  refine ⟨ℓ, dslopeZero^[ℓ] ψ, ?_, ?_, ?_, ?_⟩
  · rw [← taylorCoeff_apply_zero, taylorCoeff_dslopeZero_iterate, zero_add]
    exact Nat.find_spec hex
  · exact (ofPoly_X_pow_mul_dslopeZero_iterate ℓ fun i hi ↦ not_not.mp (Nat.find_min hex hi)).symm
  · intro hz
    rw [← taylorCoeff_apply_zero] at hz
    have hne0 : ℓ ≠ 0 := by
      intro h0
      have hspec : taylorCoeff ψ ℓ ≠ 0 := Nat.find_spec hex
      rw [h0] at hspec
      exact hspec hz
    exact Nat.pos_of_ne_zero hne0
  · intro hexp
    exact isExponentialType1_dslopeZero_iterate hexp ℓ

end ZeroFactorization

/-! ### Section 3: Complex Primitives and Affine Derivative Right-Inverses -/

section Antiderivative

private lemma hasDerivAt_wedgeIntegral_extend (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    HasDerivAt (fun w ↦ Complex.wedgeIntegral 0 w (extend f)) (extend f z) z := by
  have hf := differentiable_extend f
  have hcons : Complex.IsConservativeOn (extend f) (Metric.ball 0 (‖z‖ + 1)) :=
    hf.differentiableOn.isConservativeOn
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  exact hcons.hasDerivAt_wedgeIntegral hf.continuous.continuousOn hz

/-- Every `f ∈ H(ℂ)` has an entire wedge-integral primitive
`z ↦ Complex.wedgeIntegral 0 z (extend f)`. -/
theorem differentiable_wedgeIntegral_extend (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    Differentiable ℂ (fun z ↦ Complex.wedgeIntegral 0 z (extend f)) :=
  fun z ↦ (hasDerivAt_wedgeIntegral_extend f z).differentiableAt

private lemma norm_wedgeIntegral_extend_le {R M : ℝ} (hR : 0 ≤ R)
    (f : holomorphicFunctions (⊤ : Opens ℂ))
    (hf : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖extend f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖Complex.wedgeIntegral 0 z (extend f)‖ ≤ (2 * R) * M := by
  have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hf 0 (by simpa only [Metric.mem_closedBall, dist_self] using hR))
  have hhoriz :
      ‖∫ x : ℝ in (0 : ℝ)..z.re, extend f ((x : ℂ) + (0 : ℂ).im * Complex.I)‖ ≤ M * R := by
    have hbd : ∀ x ∈ Ι (0 : ℝ) z.re, ‖extend f ((x : ℂ) + (0 : ℂ).im * Complex.I)‖ ≤ M := by
      intro x hx
      have hx' := Set.uIoc_subset_uIcc hx
      have hxabs : |x| ≤ |z.re| := by
        rcases le_total 0 z.re with h0 | h0
        · rw [Set.uIcc_of_le h0] at hx'
          rw [abs_of_nonneg hx'.1, abs_of_nonneg h0]
          exact hx'.2
        · rw [Set.uIcc_of_ge h0] at hx'
          rw [abs_of_nonpos hx'.2, abs_of_nonpos h0]
          linarith [hx'.1]
      have hw : ((x : ℂ) + (0 : ℂ).im * Complex.I) ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.zero_im, Complex.ofReal_zero,
          zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
        exact hxabs.trans ((Complex.abs_re_le_norm z).trans hzR)
      exact hf _ hw
    calc
      ‖∫ x : ℝ in (0 : ℝ)..z.re, extend f ((x : ℂ) + (0 : ℂ).im * Complex.I)‖
        ≤ M * |z.re - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = M * |z.re| := by rw [sub_zero]
      _ ≤ M * R := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans hzR) hM0
  have hvert :
      ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..z.im, extend f (z.re + y * Complex.I)‖ ≤ M * R := by
    have hbd : ∀ y ∈ Ι (0 : ℝ) z.im, ‖extend f ((z.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
      intro y hy
      have hy' := Set.uIoc_subset_uIcc hy
      have hyabs : |y| ≤ |z.im| := by
        rcases le_total 0 z.im with h0 | h0
        · rw [Set.uIcc_of_le h0] at hy'
          rw [abs_of_nonneg hy'.1, abs_of_nonneg h0]
          exact hy'.2
        · rw [Set.uIcc_of_ge h0] at hy'
          rw [abs_of_nonpos hy'.2, abs_of_nonpos h0]
          linarith [hy'.1]
      have hsq : ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖z‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        refine Real.sqrt_le_sqrt ?_
        have hysq : y ^ 2 ≤ z.im ^ 2 := sq_le_sq.mpr hyabs
        linarith
      exact hf _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hsq.trans hzR)
    rw [norm_smul, Complex.norm_I, one_mul]
    calc
      ‖∫ y : ℝ in (0 : ℝ)..z.im, extend f ((z.re : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * |z.im - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = M * |z.im| := by rw [sub_zero]
      _ ≤ M * R := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hzR) hM0
  rw [Complex.wedgeIntegral, Complex.zero_re, Complex.zero_im]
  calc
    ‖(∫ x : ℝ in (0 : ℝ)..z.re, extend f ((x : ℂ) + (0 : ℂ).im * Complex.I)) +
        Complex.I • ∫ y : ℝ in (0 : ℝ)..z.im, extend f ((z.re : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ‖∫ x : ℝ in (0 : ℝ)..z.re, extend f ((x : ℂ) + (0 : ℂ).im * Complex.I)‖ +
          ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..z.im,
            extend f ((z.re : ℂ) + (y : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ M * R + M * R := by simpa only [Complex.zero_im] using add_le_add hhoriz hvert
    _ = (2 * R) * M := by ring

/-- The continuous linear antiderivative operator on `H(ℂ)` sending `f` to its primitive
vanishing at `0`, defined via `Complex.wedgeIntegral`. -/
noncomputable def antiderivOp :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  let L : holomorphicFunctions (⊤ : Opens ℂ) →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
    { toFun := fun f ↦
        ofEntire (fun z ↦ Complex.wedgeIntegral 0 z (extend f))
          (differentiable_wedgeIntegral_extend f)
      map_add' := fun f g ↦ by
        ext z
        simp only [extend_ofEntire, extend_add]
        have hf := (differentiable_extend f).continuous
        have hg := (differentiable_extend g).continuous
        have hf1 : IntervalIntegrable (fun x : ℝ ↦ extend f (x + (0 : ℂ).im * Complex.I))
            MeasureTheory.volume 0 z.re :=
          (hf.comp (by fun_prop)).intervalIntegrable 0 z.re
        have hg1 : IntervalIntegrable (fun x : ℝ ↦ extend g (x + (0 : ℂ).im * Complex.I))
            MeasureTheory.volume 0 z.re :=
          (hg.comp (by fun_prop)).intervalIntegrable 0 z.re
        have hf2 : IntervalIntegrable (fun y : ℝ ↦ extend f (z.re + y * Complex.I))
            MeasureTheory.volume 0 z.im :=
          (hf.comp (by fun_prop)).intervalIntegrable 0 z.im
        have hg2 : IntervalIntegrable (fun y : ℝ ↦ extend g (z.re + y * Complex.I))
            MeasureTheory.volume 0 z.im :=
          (hg.comp (by fun_prop)).intervalIntegrable 0 z.im
        simp only [Complex.wedgeIntegral, Complex.zero_re, Complex.zero_im, extend_add,
          smul_eq_mul]
        rw [show (0 : ℂ).im = 0 from Complex.zero_im] at hf1 hg1
        rw [intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2]
        ring
      map_smul' := fun c f ↦ by
        ext z
        simp only [extend_ofEntire, RingHom.id_apply, extend_smul, Complex.wedgeIntegral,
          Complex.zero_re, Complex.zero_im, smul_eq_mul]
        have h1 : (∫ x : ℝ in (0 : ℝ)..z.re, c * extend f ((x : ℂ) + (0 : ℂ) * Complex.I)) =
            c * ∫ x : ℝ in (0 : ℝ)..z.re, extend f ((x : ℂ) + (0 : ℂ) * Complex.I) := by
          simpa only [smul_eq_mul] using
            intervalIntegral.integral_smul c (fun x : ℝ ↦ extend f ((x : ℂ) + (0 : ℂ) * Complex.I))
        have h2 : (∫ y : ℝ in (0 : ℝ)..z.im, c * extend f (z.re + y * Complex.I)) =
            c * ∫ y : ℝ in (0 : ℝ)..z.im, extend f (z.re + y * Complex.I) := by
          simpa only [smul_eq_mul] using
            intervalIntegral.integral_smul c (fun y : ℝ ↦ extend f (z.re + y * Complex.I))
        simpa only [Complex.ofReal_zero] using
          (congrArg₂ (· + Complex.I * ·) h1 h2).trans (by ring) }
  { toLinearMap := L
    cont := by
      refine continuous_linearMap_of_closedBall_bound L fun R hR ↦ ?_
      refine ⟨R, hR, 2 * R, by linarith, fun M f hf z hz ↦ ?_⟩
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, extend_ofEntire] using
        norm_wedgeIntegral_extend_le hR f hf hz }

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.antiderivOp`. -/
theorem antiderivOp_def (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    antiderivOp f =
      ofEntire (fun z ↦ Complex.wedgeIntegral 0 z (extend f))
        (differentiable_wedgeIntegral_extend f) :=
  rfl

/-- Pointwise evaluation of `antiderivOp f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem antiderivOp_apply (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : (⊤ : Opens ℂ)) :
    (antiderivOp f).val z = Complex.wedgeIntegral 0 z (extend f) := by
  rw [antiderivOp_def, ofEntire_apply]

/-- Evaluating `extend` on `antiderivOp f`. -/
@[simp, grind =]
theorem extend_antiderivOp (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (antiderivOp f) z = Complex.wedgeIntegral 0 z (extend f) := by
  rw [antiderivOp_def, extend_ofEntire]

/-- `antiderivOp` is a continuous right-inverse to `derivOp` on `H(ℂ)`. -/
theorem derivOp_comp_antiderivOp :
    derivOp.comp antiderivOp = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  ext f z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq, extend_derivOp]
  have hext : extend (antiderivOp f) = fun w ↦ Complex.wedgeIntegral 0 w (extend f) :=
    funext (extend_antiderivOp f)
  rw [hext]
  exact (hasDerivAt_wedgeIntegral_extend f z).deriv

/-- Right-inverse law for affine composition operators when `lam ≠ 0`. -/
theorem compAffineOp_inv_comp {lam : ℂ} (hlam : lam ≠ 0) (b : ℂ) :
    (compAffineOp lam b).comp (compAffineOp lam⁻¹ (-lam⁻¹ * b)) =
      ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [compAffineOp_comp, inv_mul_cancel₀ hlam, neg_mul, add_neg_cancel, compAffineOp_one_zero]

/-- Right-inverse operator to `(compAffineOp lam b).comp derivOp` on `H(ℂ)` for `lam ≠ 0`. -/
noncomputable def affineDerivRightInv (lam b : ℂ) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  antiderivOp.comp (compAffineOp lam⁻¹ (-lam⁻¹ * b))

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.affineDerivRightInv`. -/
theorem affineDerivRightInv_def (lam b : ℂ) :
    affineDerivRightInv lam b = antiderivOp.comp (compAffineOp lam⁻¹ (-lam⁻¹ * b)) :=
  rfl

/-- Evaluating `extend` on `affineDerivRightInv lam b f`. -/
@[simp, grind =]
theorem extend_affineDerivRightInv (lam b : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : ℂ) :
    extend (affineDerivRightInv lam b f) z =
      Complex.wedgeIntegral 0 z (extend (compAffineOp lam⁻¹ (-lam⁻¹ * b) f)) := by
  rw [affineDerivRightInv_def, ContinuousLinearMap.comp_apply, extend_antiderivOp]

/-- `affineDerivRightInv lam b` is a continuous right-inverse to `(compAffineOp lam b).comp derivOp`
whenever `lam ≠ 0`. -/
theorem affineDerivCompDeriv_comp_rightInv {lam : ℂ} (hlam : lam ≠ 0) (b : ℂ) :
    ((compAffineOp lam b).comp derivOp).comp (affineDerivRightInv lam b) =
      ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [affineDerivRightInv_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc derivOp antiderivOp, derivOp_comp_antiderivOp,
    ContinuousLinearMap.id_comp, compAffineOp_inv_comp hlam b]

end Antiderivative

/-! ### Section 4: Operator Power Series Evaluation -/

section SeriesEval

/-- `HasSeriesOpEval ψ G L` asserts that `L` is the pointwise compact-open limit of the
Taylor partial sums `∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f` on `H(ℂ)`. -/
def HasSeriesOpEval (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    Prop :=
  ∀ f, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f) atTop (𝓝 (L f))

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.HasSeriesOpEval`. -/
theorem hasSeriesOpEval_def (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval ψ G L =
      ∀ f, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f)
        atTop (𝓝 (L f)) :=
  rfl

/-- Characterization of `TauCeti.HolomorphicFunctions.HasSeriesOpEval`. -/
@[simp, grind =]
theorem hasSeriesOpEval_iff (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval ψ G L ↔
      ∀ f, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f)
        atTop (𝓝 (L f)) :=
  Iff.rfl

/-- Uniqueness of the operator `L` evaluating a power series `ψ` at `G`. -/
theorem HasSeriesOpEval.unique {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L₁ L₂ : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : HasSeriesOpEval ψ G L₁) (h₂ : HasSeriesOpEval ψ G L₂) : L₁ = L₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  exact tendsto_nhds_unique ((hasSeriesOpEval_iff ψ G L₁).mp h₁ f)
    ((hasSeriesOpEval_iff ψ G L₂).mp h₂ f)

/-- Power series evaluation of `0` yields the zero operator. -/
theorem hasSeriesOpEval_zero
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval 0 G 0 := by
  intro f
  simp

/-- Power series evaluation of `1` yields the identity operator. -/
theorem hasSeriesOpEval_one
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval 1 G (ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ))) := by
  intro f
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hN)).elim

/-- Power series evaluation of `ofPoly Polynomial.X` yields `G`. -/
theorem hasSeriesOpEval_ofPoly_X
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval (ofPoly Polynomial.X) G G := by
  intro f
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.sum_eq_single 1]
  · simp [taylorCoeff_ofPoly]
  · intro k _ hk
    simp [taylorCoeff_ofPoly, Polynomial.coeff_X, hk]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Power series evaluation is closed under addition. -/
theorem hasSeriesOpEval_add {ψ₁ ψ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L₁ L₂ : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : HasSeriesOpEval ψ₁ G L₁) (h₂ : HasSeriesOpEval ψ₂ G L₂) :
    HasSeriesOpEval (ψ₁ + ψ₂) G (L₁ + L₂) := by
  intro f
  have hsum := ((hasSeriesOpEval_iff ψ₁ G L₁).mp h₁ f).add ((hasSeriesOpEval_iff ψ₂ G L₂).mp h₂ f)
  refine hsum.congr fun N ↦ ?_
  simp only [taylorCoeff_add, add_smul, Finset.sum_add_distrib]

/-- Power series evaluation is closed under negation. -/
theorem hasSeriesOpEval_neg {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h : HasSeriesOpEval ψ G L) :
    HasSeriesOpEval (-ψ) G (-L) := by
  intro f
  refine ((hasSeriesOpEval_iff ψ G L).mp h f).neg.congr fun N ↦ ?_
  simp only [taylorCoeff_neg, neg_smul, Finset.sum_neg_distrib]

/-- Power series evaluation is closed under subtraction. -/
theorem hasSeriesOpEval_sub {ψ₁ ψ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L₁ L₂ : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : HasSeriesOpEval ψ₁ G L₁) (h₂ : HasSeriesOpEval ψ₂ G L₂) :
    HasSeriesOpEval (ψ₁ - ψ₂) G (L₁ - L₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hasSeriesOpEval_add h₁ (hasSeriesOpEval_neg h₂)

/-- Power series evaluation is closed under scalar multiplication. -/
theorem hasSeriesOpEval_smul (c : ℂ) {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h : HasSeriesOpEval ψ G L) :
    HasSeriesOpEval (c • ψ) G (c • L) := by
  intro f
  refine (((hasSeriesOpEval_iff ψ G L).mp h f).const_smul c).congr fun N ↦ ?_
  simp only [taylorCoeff_smul, mul_smul, Finset.smul_sum]

/-- Power series evaluation of a polynomial `ofPoly p` yields the finite polynomial operator
`∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • G ^ k`. -/
theorem hasSeriesOpEval_ofPoly (p : Polynomial ℂ)
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval (ofPoly p) G (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • G ^ k) := by
  intro f
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (p.natDegree + 1)] with N hN
  simp only [sum_apply, smul_apply, taylorCoeff_ofPoly]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hlt : p.natDegree < k :=
    Nat.lt_of_succ_le (by simpa only [Finset.mem_range, not_lt] using hk)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_smul]

private lemma clm_smul_pow (c : ℂ)
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (k : ℕ) :
    (c • G) ^ k = c ^ k • G ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ContinuousLinearMap.mul_def, ih,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      ← ContinuousLinearMap.mul_def]

/-- Equivalence between evaluating `ψ` at `c • G` and evaluating `z ↦ extend ψ (c * z)` at `G`. -/
theorem hasSeriesOpEval_ofEntire_scale_iff (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (c : ℂ)
    (hd : Differentiable ℂ (fun z ↦ extend ψ (c * z)))
    (G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval (ofEntire (fun z ↦ extend ψ (c * z)) hd) G L ↔
      HasSeriesOpEval ψ (c • G) L := by
  have hterm : ∀ f (k : ℕ),
      taylorCoeff (ofEntire (fun z ↦ extend ψ (c * z)) hd) k • (G ^ k) f =
        taylorCoeff ψ k • ((c • G) ^ k) f := by
    intro f k
    rw [taylorCoeff_ofEntire_scale, clm_smul_pow, smul_apply, smul_smul, mul_comm]
  simp only [hasSeriesOpEval_iff]
  exact forall_congr' fun f ↦ tendsto_congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ hterm f k

/-- Equality of operators evaluating `ψ` at `c • G` and `z ↦ extend ψ (c * z)` at `G`. -/
theorem HasSeriesOpEval.smul_eq {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L₁ L₂ : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    {c : ℂ} {hd : Differentiable ℂ (fun z ↦ extend ψ (c * z))}
    (h₁ : HasSeriesOpEval ψ (c • G) L₁)
    (h₂ : HasSeriesOpEval (ofEntire (fun z ↦ extend ψ (c * z)) hd) G L₂) :
    L₁ = L₂ :=
  h₁.unique ((hasSeriesOpEval_ofEntire_scale_iff ψ c hd G L₂).mp h₂)

/-- An operator `L` given by power series evaluation at `G` commutes with `G`. -/
theorem HasSeriesOpEval.comp_self {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h : HasSeriesOpEval ψ G L) :
    L.comp G = G.comp L := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) (G f))
      atTop (𝓝 (L (G f))) := (hasSeriesOpEval_iff ψ G L).mp h (G f)
  have h2 : Tendsto (fun N : ℕ ↦ G (∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f))
      atTop (𝓝 (G (L f))) := (G.continuous.tendsto (L f)).comp ((hasSeriesOpEval_iff ψ G L).mp h f)
  have heq : (fun N : ℕ ↦ G (∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f)) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) (G f)) := by
    funext N
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
      pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [heq] at h2
  exact tendsto_nhds_unique h1 h2

private lemma pow_apply_eq_zero_of_le
    {G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    {f : holomorphicFunctions (⊤ : Opens ℂ)} {m k : ℕ}
    (hf : (G ^ m) f = 0) (hk : m ≤ k) :
    (G ^ k) f = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hf, map_zero]

/-- If `(G ^ (m + 1)) f = 0`, then any power series evaluation `L` of `ψ` at `G` acts on `f`
by the degree-`m` truncation of `ψ`. -/
theorem HasSeriesOpEval.apply_of_pow_eq_zero {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    {G L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h : HasSeriesOpEval ψ G L) {f : holomorphicFunctions (⊤ : Opens ℂ)} {m : ℕ}
    (hf : (G ^ (m + 1)) f = 0) :
    L f = ∑ k ∈ Finset.range (m + 1), taylorCoeff ψ k • (G ^ k) f := by
  refine tendsto_nhds_unique ((hasSeriesOpEval_iff ψ G L).mp h f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  have hsub :
      ∑ k ∈ Finset.range (m + 1), taylorCoeff ψ k • (G ^ k) f =
        ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) f := by
    refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
    have hle : m + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [pow_apply_eq_zero_of_le hf hle, smul_zero]
  exact hsub

/-- **Zero-factor reduction for power series operator evaluation**: if `J` is a right-inverse of
`G`, `ψ = ofPoly (Polynomial.X ^ ℓ) * ξ`, and `HasSeriesOpEval ψ G L`, then `L.comp (J ^ ℓ)`
evaluates `ξ` at `G` and `L = (L.comp (J ^ ℓ)).comp (G ^ ℓ)`. -/
theorem HasSeriesOpEval.factor_X_pow {ψ ξ : holomorphicFunctions (⊤ : Opens ℂ)} {ℓ : ℕ}
    {G J L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hGJ : G.comp J = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)))
    (hψ : ψ = ofPoly (Polynomial.X ^ ℓ) * ξ) (hL : HasSeriesOpEval ψ G L) :
    HasSeriesOpEval ξ G (L.comp (J ^ ℓ)) ∧ L = (L.comp (J ^ ℓ)).comp (G ^ ℓ) := by
  have hpow_inv : ∀ n : ℕ,
      (G ^ n).comp (J ^ n) = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
    intro n
    induction n with
    | zero =>
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp
    | succ n ih =>
      rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc G J (J ^ n),
        hGJ, ContinuousLinearMap.id_comp, ih]
  have hcoeff_lt : ∀ k < ℓ, taylorCoeff ψ k = 0 := by
    intro k hk
    rw [hψ, taylorCoeff_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i < ℓ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hk
    rw [taylorCoeff_ofPoly_X_pow, ite_eq_right_iff.mpr (fun h ↦ (hik.ne h).elim), zero_mul]
  have hcoeff_add : ∀ m : ℕ, taylorCoeff ψ (m + ℓ) = taylorCoeff ξ m := by
    intro m
    rw [hψ, taylorCoeff_mul, Finset.sum_eq_single ℓ]
    · rw [taylorCoeff_ofPoly_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        one_mul, Nat.add_sub_cancel]
    · intro i _ hi
      rw [taylorCoeff_ofPoly_X_pow, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  refine ⟨?_, ?_⟩
  · intro f
    have hshift : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + ℓ), taylorCoeff ψ k • (G ^ k) ((J ^ ℓ) f))
        atTop (𝓝 (L ((J ^ ℓ) f))) :=
      ((hasSeriesOpEval_iff ψ G L).mp hL ((J ^ ℓ) f)).comp (tendsto_add_atTop_nat ℓ)
    refine hshift.congr fun N ↦ ?_
    rw [add_comm N ℓ, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range ℓ, taylorCoeff ψ k • (G ^ k) ((J ^ ℓ) f) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hcoeff_lt k (Finset.mem_range.mp hk), zero_smul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm ℓ m, hcoeff_add m, pow_add, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (G ^ ℓ) (J ^ ℓ),
      hpow_inv ℓ, ContinuousLinearMap.id_apply]
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    let g : holomorphicFunctions (⊤ : Opens ℂ) := (J ^ ℓ) ((G ^ ℓ) f) - f
    have hGg : (G ^ ℓ) g = 0 := by
      dsimp [g]
      rw [map_sub, ← ContinuousLinearMap.comp_apply (G ^ ℓ) (J ^ ℓ), hpow_inv ℓ,
        ContinuousLinearMap.id_apply, sub_self]
    have hLg : L g = 0 := by
      have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) g)
          atTop (𝓝 (L g)) := (hasSeriesOpEval_iff ψ G L).mp hL g
      have hconst : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeff ψ k • (G ^ k) g) =
          fun _ ↦ 0 := by
        funext N
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases lt_or_ge k ℓ with hk | hk
        · rw [hcoeff_lt k hk, zero_smul]
        · rw [pow_apply_eq_zero_of_le hGg hk, smul_zero]
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hsub : L ((J ^ ℓ) ((G ^ ℓ) f)) - L f = 0 := by
      simpa only [g, map_sub] using hLg
    exact (sub_eq_zero.mp hsub).symm

end SeriesEval

end TauCeti.HolomorphicFunctions
