module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Chebyshev–Lobatto Lagrange Basis and Lebesgue Constant Bounds

This module establishes the closed trigonometric formula for the Chebyshev–Lobatto (Clenshaw–Curtis)
Lagrange cardinal basis on `[-1, 1]`, proves the sharp Rivlin–Ehlich–Zeller upper bound
`Λ_n^{CC} ≤ (2 / π) log n + 1` and matching `O(log n)` lower bound, deduces unbounded growth
`‖clenshawCurtisProjector n‖ → ∞`, and exhibits a Banach–Steinhaus continuous non-convergence
witness.

## Main declarations

* `Polynomial.Chebyshev.mul_eval_basis_clenshawCurtisNode_cos`
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_zero`
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_of_pos`
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_add_one`
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le`
* `Polynomial.Chebyshev.exists_lebesgueConstant_clenshawCurtisNode_le`
* `Polynomial.Chebyshev.exists_norm_clenshawCurtisProjector_le`
* `Polynomial.Chebyshev.log_le_lebesgueConstant_clenshawCurtisNode`
* `Polynomial.Chebyshev.tendsto_norm_clenshawCurtisProjector_atTop`
* `Polynomial.Chebyshev.exists_not_tendsto_clenshawCurtisProjector`

## References

* Daniele Avitabile, *Projection methods for Neural Field equations*, arXiv:2112.03244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

private noncomputable def lobattoWeight {n : ℕ} (j : Fin (n + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1

private lemma lobattoWeight_pos {n : ℕ} (j : Fin (n + 1)) : 0 < lobattoWeight j := by
  unfold lobattoWeight; split_ifs <;> positivity

private lemma lobattoWeight_le_one {n : ℕ} (j : Fin (n + 1)) : lobattoWeight j ≤ 1 := by
  unfold lobattoWeight; split_ifs <;> norm_num

/-- Closed trigonometric identity for the Chebyshev–Lobatto Lagrange basis polynomials:
`(cos θ - x_j) * ℓ_j(cos θ) = -((-1)^j * c_j * sin(n * θ) * sin θ / n)`, where `c_0 = c_n = 1/2`
and `c_j = 1` for `0 < j < n`. -/
theorem mul_eval_basis_clenshawCurtisNode_cos {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) (θ : ℝ) :
    (Real.cos θ - clenshawCurtisNode n j) *
        (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ) =
      -((-1 : ℝ) ^ j.val * (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
        Real.sin ((n : ℝ) * θ) * Real.sin θ / (n : ℝ)) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set P : ℝ[X] := (1 - Polynomial.X ^ 2) * U ℝ ((n : ℤ) - 1)
  have hP_cos : ∀ φ : ℝ, P.eval (Real.cos φ) = Real.sin ((n : ℝ) * φ) * Real.sin φ := fun φ ↦ by
    have hU := U_real_cos (θ := φ) (n := (n : ℤ) - 1)
    rw [show (((n : ℤ) - 1 : ℤ) + 1 : ℝ) * φ = (n : ℝ) * φ by push_cast; ring] at hU
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X,
      show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linear_combination -(Real.sin_sq_add_cos_sq φ)]
    linear_combination Real.sin φ * hU
  have hP_node : ∀ i : Fin (n + 1), P.eval (clenshawCurtisNode n i) = 0 := fun i ↦ by
    rw [clenshawCurtisNode_eq_cos, hP_cos,
      show (n : ℝ) * ((i : ℝ) * Real.pi / (n : ℝ)) = ((i.val : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hnR], Real.sin_int_mul_pi, zero_mul]
  set Q : ℝ[X] := P /ₘ (Polynomial.X - Polynomial.C (clenshawCurtisNode n j))
  have hPQ : (Polynomial.X - Polynomial.C (clenshawCurtisNode n j)) * Q = P :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hP_node j)
  have hP_deg : P.natDegree ≤ n + 1 := Polynomial.natDegree_mul_le.trans <| by
    have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 : (U ℝ ((n : ℤ) - 1)).natDegree ≤ n - 1 := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, natDegree_U_natCast]
    omega
  have hQ_deg : Q.natDegree ≤ n := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (clenshawCurtisNode n j)) hQ0
      rw [hPQ, Polynomial.natDegree_X_sub_C] at hm; omega
  have hP_deriv_cos : ∀ φ : ℝ, -(P.derivative.eval (Real.cos φ)) * Real.sin φ =
      (n : ℝ) * Real.cos ((n : ℝ) * φ) * Real.sin φ +
        Real.sin ((n : ℝ) * φ) * Real.cos φ := fun φ ↦ by
    have hd1 := (P.hasDerivAt (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
    have hsn : HasDerivAt (fun s : ℝ ↦ Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * φ) * (n : ℝ)) φ :=
      (Real.hasDerivAt_sin _).comp φ (by simpa using (hasDerivAt_id φ).const_mul (n : ℝ))
    have hd2 : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s) * Real.sin s)
        ((n : ℝ) * Real.cos ((n : ℝ) * φ) * Real.sin φ +
          Real.sin ((n : ℝ) * φ) * Real.cos φ) φ := by
      convert hsn.mul (Real.hasDerivAt_sin φ) using 1; ring
    linarith [(hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hP_cos s).symm)).unique hd2]
  have hdP : P.derivative = (-2 * Polynomial.X) * U ℝ ((n : ℤ) - 1) +
      (1 - Polynomial.X ^ 2) * (U ℝ ((n : ℤ) - 1)).derivative := by
    dsimp only [P]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]; ring
  have hQ_val : Q.eval (clenshawCurtisNode n j) =
      -((-1 : ℝ) ^ j.val * (n : ℝ) / lobattoWeight j) := by
    have hQP : Q.eval (clenshawCurtisNode n j) = P.derivative.eval (clenshawCurtisNode n j) := by
      rw [show P.derivative = Q + (Polynomial.X - Polynomial.C (clenshawCurtisNode n j)) *
        Q.derivative by rw [← hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]]; simp
    rw [hQP]
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, clenshawCurtisNode_zero, hdP]
      have hU1 : (U ℝ ((n : ℤ) - 1)).eval 1 = (n : ℝ) := by rw [U_eval_one]; push_cast; ring
      simp only [lobattoWeight, Fin.val_zero, true_or, ↓reduceIte, pow_zero, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hU1]; ring
    · by_cases hjn : j.val = n
      · rw [show clenshawCurtisNode n j = -1 by
              rw [clenshawCurtisNode_def, hjn, node_eq_neg_one hn0], hdP]
        have hUn1 : (U ℝ ((n : ℤ) - 1)).eval (-1) = (-1 : ℝ) ^ (n - 1) * (n : ℝ) := by
          rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, U_eval_neg_one,
            Int.cast_negOnePow, zpow_natCast]; push_cast [hn]; ring
        have hp : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
          ring
        simp only [lobattoWeight, hjn, or_true, ↓reduceIte, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hUn1, hp]; ring
      · set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
        have hsin_pos : 0 < Real.sin θj := Real.sin_pos_of_pos_of_lt_pi
          (by have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0); positivity)
          (by rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
              have : (j : ℝ) < (n : ℝ) :=
                Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn)
              nlinarith [Real.pi_pos])
        have hid := hP_deriv_cos θj
        rw [show (n : ℝ) * θj = ((j.val : ℤ) : ℝ) * Real.pi by
              dsimp only [θj]; push_cast; field_simp [hnR],
          Real.sin_int_mul_pi, zero_mul, add_zero, Real.cos_int_mul_pi, zpow_natCast] at hid
        rw [clenshawCurtisNode_eq_cos, mul_right_cancel₀ hsin_pos.ne' (by linarith :
          P.derivative.eval (Real.cos θj) * Real.sin θj =
            -((-1 : ℝ) ^ j.val * (n : ℝ)) * Real.sin θj),
          show lobattoWeight j = 1 by simp [lobattoWeight, hj0, hjn], div_one]
  set s : ℝ := -((-1 : ℝ) ^ j.val * lobattoWeight j / (n : ℝ))
  have hQ_basis : s • Q = Lagrange.basis Finset.univ (clenshawCurtisNode n) j := by
    have hinj := (injective_clenshawCurtisNode n).injOn
      (s := (Finset.univ : Finset (Fin (n + 1))))
    have hd1 : (s • Q).degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_smul_le s Q).trans_lt
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
    have hd2 : (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).degree <
        ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hd1 hd2 fun i _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i), hQ_val]
      dsimp only [s]; field_simp [hnR, (lobattoWeight_pos i).ne']
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
      have hev := congr_arg (Polynomial.eval (clenshawCurtisNode n i)) hPQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hP_node i] at hev
      rw [(mul_eq_zero.mp hev).resolve_left
        (sub_ne_zero.mpr ((injective_clenshawCurtisNode n).ne hij)), mul_zero]
  have hevPQ := congr_arg (Polynomial.eval (Real.cos θ)) hPQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hP_cos] at hevPQ
  rw [← hQ_basis, Polynomial.eval_smul, smul_eq_mul,
    show (Real.cos θ - clenshawCurtisNode n j) * (s * Q.eval (Real.cos θ)) =
      s * ((Real.cos θ - clenshawCurtisNode n j) * Q.eval (Real.cos θ)) by ring, hevPQ]
  dsimp only [s, lobattoWeight]; ring


/-! ### Sharp Rivlin–Ehlich–Zeller Chebyshev–Lobatto Lebesgue constant bound -/

/-- For $n = 0$, the single Chebyshev–Lobatto node $x_0 = 1$ has Lebesgue constant $1$. -/
theorem lebesgueConstant_clenshawCurtisNode_zero :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode 0) = 1 := by
  refine le_antisymm ?_ (Lagrange.one_le_lebesgueConstant (clenshawCurtisNode_mem_Icc 0)
    (injective_clenshawCurtisNode 0))
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.sum_singleton,
    Lagrange.basis_singleton]
  simp

private lemma lebesgueFunction_clenshawCurtisNode_one (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode 1) t = 1 := by
  rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Lagrange.basisDivisor, clenshawCurtisNode_eq_cos, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, div_one, Real.cos_zero, Real.cos_pi,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have ht1 : -1 ≤ t.val := t.property.1; have ht2 : t.val ≤ 1 := t.property.2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

private lemma eval_basis_clenshawCurtisNode_two (k : Fin 3) (x : ℝ) :
    (Lagrange.basis Finset.univ (clenshawCurtisNode 2) k).eval x =
      if k = 0 then x * (x + 1) / 2
      else if k = 1 then 1 - x ^ 2
      else x * (x - 1) / 2 := by
  have hx0 : clenshawCurtisNode 2 0 = 1 := clenshawCurtisNode_zero 2
  have hx1 : clenshawCurtisNode 2 1 = 0 := by
    rw [clenshawCurtisNode_eq_cos]; simp [Real.cos_pi_div_two]
  have hx2 : clenshawCurtisNode 2 2 = -1 := by
    rw [clenshawCurtisNode_eq_cos, show ((2 : Fin 3) : ℝ) * Real.pi / (2 : ℕ) = Real.pi by simp,
      Real.cos_pi]
  let q : ℝ[X] :=
    if k = 0 then Polynomial.C (1 / 2 : ℝ) * (Polynomial.X * (Polynomial.X + 1))
    else if k = 1 then 1 - Polynomial.X ^ 2
    else Polynomial.C (1 / 2 : ℝ) * (Polynomial.X * (Polynomial.X - 1))
  have hdeg : q.degree < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat : q.natDegree ≤ 2 := by fin_cases k <;> dsimp [q] <;> compute_degree!
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hnat) (by decide)
  have hq_eq_basis : q = Lagrange.basis Finset.univ (clenshawCurtisNode 2) k := by
    rw [Lagrange.eq_interpolate (injective_clenshawCurtisNode 2).injOn hdeg]
    dsimp [Lagrange.interpolate]; rw [Finset.sum_eq_single k]
    · have hval : q.eval (clenshawCurtisNode 2 k) = 1 := by
        fin_cases k <;> simp [q, hx0, hx1, hx2] <;> norm_num
      rw [hval, Polynomial.C_1, one_mul]
    · intro i _ hik
      have hval : q.eval (clenshawCurtisNode 2 i) = 0 := by
        fin_cases k <;> fin_cases i <;> simp [q, hx0, hx1, hx2] at hik ⊢
      rw [hval, map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← hq_eq_basis]; fin_cases k <;> simp [q] <;> ring

private lemma lebesgueFunction_clenshawCurtisNode_two (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode 2) t ≤ (2 / Real.pi) * Real.log 2 + 1 := by
  rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  change |(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 0).eval t.val| +
    (|(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 1).eval t.val| +
     |(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 2).eval t.val|) ≤ _
  rw [eval_basis_clenshawCurtisNode_two 0 t.val, eval_basis_clenshawCurtisNode_two 1 t.val,
    eval_basis_clenshawCurtisNode_two 2 t.val]
  simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
  have ht1 : -1 ≤ t.val := t.property.1; have ht2 : t.val ≤ 1 := t.property.2
  have hsum_le : |t.val * (t.val + 1) / 2| + |1 - t.val ^ 2| + |t.val * (t.val - 1) / 2| ≤
      5 / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by linarith : 0 ≤ t.val + 1), abs_of_nonneg (by nlinarith : 0 ≤ 1 - t.val ^ 2),
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonpos (by linarith : t.val - 1 ≤ 0)]
    have habs_sq : |t.val| ^ 2 = t.val ^ 2 := sq_abs t.val
    nlinarith [sq_nonneg (|t.val| - 1 / 2)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at h; exact h
  have hpi : Real.pi < 4 := Real.pi_lt_four; have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hfrac : (1 / 4 : ℝ) ≤ (2 / Real.pi) * Real.log 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]; nlinarith
  linarith

private lemma cot_pi_div_two : Real.cot (Real.pi / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

private lemma cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma cot_pos_of_pos_of_lt_half_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    0 < Real.cot x :=
  Real.cot_eq_cos_div_sin x ▸ div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩)
    (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith))

private lemma sin_pi_mul_le_four_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.sin (δ * Real.pi) ≤ 4 * δ * (1 - δ) := by
  let t : ℝ := δ - 1 / 2
  by_cases hmid : |t| ≤ 3 / 10
  · have hcos : Real.sin (δ * Real.pi) = 1 - 2 * Real.sin (Real.pi * |t| / 2) ^ 2 := by
      rw [show δ * Real.pi = t * Real.pi + Real.pi / 2 by dsimp [t]; ring,
        Real.sin_add_pi_div_two, ← Real.cos_abs (t * Real.pi), abs_mul,
        abs_of_pos Real.pi_pos, mul_comm |t| Real.pi]
      conv_lhs => rw [show Real.pi * |t| = 2 * (Real.pi * |t| / 2) by ring, Real.cos_two_mul]
      rw [← Real.sin_sq_add_cos_sq (Real.pi * |t| / 2)]; ring
    rw [hcos, show 4 * δ * (1 - δ) = 1 - 4 * t ^ 2 by dsimp [t]; ring]
    suffices hsin_sq : 2 * t ^ 2 ≤ Real.sin (Real.pi * |t| / 2) ^ 2 by linarith
    let u : ℝ := Real.pi * |t| / 2
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hu_pos : 0 < u := by have := abs_pos.mpr ht0; dsimp [u]; positivity
      have hu_lt : u < 1 / 2 := by have := Real.pi_lt_d2; dsimp [u]; nlinarith [abs_nonneg t]
      have hcube := Real.sin_gt_sub_cube hu_pos
      have hu_ge : (23 / 16 : ℝ) * |t| ≤ Real.sin u := by
        have h1 : (23 / 24 : ℝ) * u ≤ u - u ^ 3 / 6 := by nlinarith [sq_nonneg u]
        have := Real.pi_gt_three
        have h2 : (23 / 16 : ℝ) * |t| ≤ (23 / 24 : ℝ) * u := by dsimp [u]; nlinarith [abs_nonneg t]
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hu_ge 2
      have hnum : 2 * t ^ 2 ≤ ((23 / 16 : ℝ) * |t|) ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith [sq_nonneg t]
      exact hnum.trans hsq
  · push Not at hmid
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    rcases le_or_gt δ (1 / 2) with hle | hgt
    · have hδ_le : δ ≤ 1 / 5 := by
        dsimp [t] at hmid; rw [abs_of_nonpos (by linarith)] at hmid; linarith
      have hs := Real.sin_le (by positivity : 0 ≤ δ * Real.pi)
      nlinarith
    · have hδ_ge : 4 / 5 ≤ δ := by
        dsimp [t] at hmid; rw [abs_of_pos (by linarith)] at hmid; linarith
      have hs := Real.sin_le (by nlinarith [Real.pi_pos] : 0 ≤ (1 - δ) * Real.pi)
      rw [show Real.sin (δ * Real.pi) = Real.sin ((1 - δ) * Real.pi) by
        rw [show (1 - δ) * Real.pi = Real.pi - δ * Real.pi by ring, Real.sin_pi_sub]]
      nlinarith

private lemma cot_le_inv_sub_third {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi / 2) :
    Real.cot u ≤ 1 / u - u / 3 := by
  have hu2 : u < 1.575 := by nlinarith [Real.pi_lt_d2]
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (lt_of_le_of_lt hupi (half_lt_self Real.pi_pos))
  have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := (Real.sin_gt_sub_cube hu0).le
  have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    have hhalf := Real.sin_gt_sub_cube (by positivity : 0 < u / 2)
    have hsq := pow_le_pow_left₀ (by nlinarith [sq_nonneg u]) hhalf.le 2
    rw [show Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 by
      conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul]
      rw [← Real.sin_sq_add_cos_sq (u / 2)]; ring]
    nlinarith [sq_nonneg (u ^ 3)]
  have hpoly : 3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) ≤ (3 - u ^ 2) * (u - u ^ 3 / 6) := by
    have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu0.le 5
    linarith [show (3 - u ^ 2) * (u - u ^ 3 / 6) -
      3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) = u ^ 5 / 24 by ring]
  have h3u2 : 0 ≤ 3 - u ^ 2 := by nlinarith [sq_nonneg u]
  have hcross : 3 * u * Real.cos u ≤ (3 - u ^ 2) * Real.sin u := by nlinarith
  rw [Real.cot_eq_cos_div_sin, show 1 / u - u / 3 = (3 - u ^ 2) / (3 * u) by field_simp [hu0.ne'],
    div_le_div_iff₀ hsin_pos (by positivity)]; nlinarith [hcross]

private lemma cot_anti_Ioc {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hypi : y ≤ Real.pi / 2) :
    Real.cot y ≤ Real.cot x := by
  have hsinx := Real.sin_pos_of_pos_of_lt_pi hx0
    (lt_of_le_of_lt (hxy.trans hypi) (half_lt_self Real.pi_pos))
  have hsiny := Real.sin_pos_of_pos_of_lt_pi (hx0.trans_le hxy)
    (lt_of_le_of_lt hypi (half_lt_self Real.pi_pos))
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hxy
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hypi hxy
  have hcosy_nonneg := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hypi⟩
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsiny hsinx]; nlinarith

private lemma inv_sub_half_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) - 1 / 2) ≤ Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  set u : ℝ := 1 / (2 * (m : ℝ) - 1) with hu_def
  have hu_pos : 0 < u := by rw [hu_def]; exact one_div_pos.mpr (by linarith)
  have hu_le : u ≤ 1 / 3 := by rw [hu_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp_ub : Real.exp (2 * u) ≤ 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 := by
    have hb := Real.exp_bound (by rw [abs_of_nonneg (by positivity)]; linarith : |2 * u| ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, abs_of_nonneg (by positivity : 0 ≤ 2 * u)] at hb
    linarith [le_of_abs_le hb]
  have hrat : 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 ≤ (m : ℝ) / ((m : ℝ) - 1) := by
    rw [le_div_iff₀ hm1_pos]
    have hu_id : u * (2 * (m : ℝ) - 1) = 1 := by rw [hu_def]; exact one_div_mul_cancel (by linarith)
    have h1 : 2 * u * ((m : ℝ) - 1) = 1 - u := by
      linarith [show 2 * u * ((m : ℝ) - 1) = u * (2 * (m : ℝ) - 1) - u by ring]
    have h2 : 2 * u * (m : ℝ) = 1 + u := by
      linarith [show 2 * u * (m : ℝ) = u * (2 * (m : ℝ) - 1) + u by ring]
    have hpoly : (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (1 - u) ≤ 1 + u := by
      have hu3 : 0 ≤ (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 := by
        nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      linarith [show (1 + u) - (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (1 - u) =
        (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 by ring]
    have hmul : 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) ≤
        2 * u * (m : ℝ) := by
      rw [show 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) =
        (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (2 * u * ((m : ℝ) - 1)) by ring, h1, h2]
      exact hpoly
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlog : 2 * u ≤ Real.log ((m : ℝ) / ((m : ℝ) - 1)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_ub.trans hrat)
  rw [Real.log_div (by linarith) hm1_pos.ne'] at hlog
  linarith [show 1 / ((m : ℝ) - 1 / 2) = 2 * u by rw [hu_def]; field_simp]

private lemma sum_inv_add_half_Icc_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) ≤ Real.log (n : ℝ) - Real.log 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), show (k - 1) + 1 = k by omega]
    have hstep := inv_sub_half_le_log_sub (m := k + 1) (by omega)
    rw [← show (1 : ℝ) / ((k : ℝ) + 1 / 2) = 1 / (((k + 1 : ℕ) : ℝ) - 1 / 2) by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring] at hstep; linarith

private lemma sum_odd_nat_range (n : ℕ) :
    ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma abs_eval_basis_clenshawCurtisNode_eq_cot {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n + 1)) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hne : ∀ i : Fin (n + 1), θ ≠ (i : ℝ) * Real.pi / (n : ℝ)) :
    |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| =
      lobattoWeight k * |Real.sin ((n : ℝ) * θ)| / (2 * (n : ℝ)) *
        |Real.cot ((θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2) +
          Real.cot ((θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2)| := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let θk : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
  have hθk0 : 0 ≤ θk := by dsimp [θk]; positivity
  have hθkpi : θk ≤ Real.pi := by
    dsimp [θk]; rw [div_le_iff₀ hnR]
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
    nlinarith [Real.pi_pos]
  let α : ℝ := (θ - θk) / 2
  let β : ℝ := (θ + θk) / 2
  have hα_ne : α ≠ 0 := fun h0 ↦ hne k (by dsimp [α, θk] at h0 ⊢; linarith)
  have hα_lt : |α| < Real.pi / 2 := by rw [abs_lt]; constructor <;> dsimp [α] <;> linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < Real.pi := by dsimp [β]; linarith
  have hsinα : Real.sin α ≠ 0 := by
    rcases lt_trichotomy α 0 with hneg | heq0 | hpos
    · have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -α)
        (by linarith [abs_lt.mp hα_lt])
      rw [Real.sin_neg] at h1; linarith
    · exact absurd heq0 hα_ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hα_lt])).ne'
  have hsinβ : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt).ne'
  have hcos_diff : Real.cos θ - clenshawCurtisNode n k = -2 * Real.sin α * Real.sin β := by
    rw [clenshawCurtisNode_eq_cos, show θ = β + α by dsimp [α, β]; ring,
      show (k : ℝ) * Real.pi / (n : ℝ) = β - α by dsimp [α, β, θk]; ring,
      Real.cos_add, Real.cos_sub]; ring
  have hsin_θ : Real.sin θ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [show θ = α + β by dsimp [α, β]; ring, Real.sin_add]
  have hmul := mul_eval_basis_clenshawCurtisNode_cos hn k θ
  rw [hcos_diff] at hmul
  have hbasis : (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ) =
      (-1 : ℝ) ^ k.val * lobattoWeight k * Real.sin ((n : ℝ) * θ) / (2 * (n : ℝ)) *
        (Real.cot α + Real.cot β) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      show Real.cos α / Real.sin α + Real.cos β / Real.sin β =
        Real.sin θ / (Real.sin α * Real.sin β) by rw [hsin_θ]; field_simp [hsinα, hsinβ]; ring]
    have hne_prod : -2 * Real.sin α * Real.sin β ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hsinα) hsinβ
    apply mul_left_cancel₀ hne_prod
    rw [hmul]; dsimp only [lobattoWeight]; field_simp [hne_prod, hnR.ne']
  rw [hbasis, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (lobattoWeight_pos k), abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]

private lemma cot_reindex_left {n j : ℕ} (hn : 3 ≤ n) (h2j : 2 * j ≤ n - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.val ≤ j),
      lobattoWeight k *
        (Real.cot (((j - k.val : ℕ) + δ) * Real.pi / (2 * (n : ℝ))) +
         Real.cot (((j + k.val : ℕ) + δ) * Real.pi / (2 * (n : ℝ)))) ≤
      ∑ r ∈ Finset.range n, Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ)))
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 1 / 2 else 1
  have ha_nonneg : ∀ r < n, 0 ≤ a r := fun r hr ↦ by
    refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hrange_eq : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.val ≤ j),
      lobattoWeight k * (a (j - k.val) + a (j + k.val)) =
      ∑ k ∈ Finset.Icc 0 j, w k * (a (j - k) + a (j + k)) :=
    Finset.sum_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
      fun k _ ↦ rfl
  change ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.val ≤ j),
      lobattoWeight k * (a (j - k.val) + a (j + k.val)) ≤ ∑ r ∈ Finset.range n, a r
  rw [hrange_eq]
  by_cases hj0 : j = 0
  · subst hj0; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, add_zero]
    rw [show w 0 = 1 / 2 by simp [w], show (1 / 2 : ℝ) * (a 0 + a 0) = a 0 by ring]
    exact Finset.single_le_sum (fun r hr ↦ ha_nonneg r (Finset.mem_range.mp hr))
      (Finset.mem_range.mpr (by omega))
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le j),
      Finset.sum_insert (by simp), Nat.zero_add,
      show w 0 * (a (j - 0) + a (j + 0)) = a j by
        rw [show w 0 = 1 / 2 by simp [w], Nat.sub_zero, add_zero]; ring]
    have hmid_le : ∑ k ∈ Finset.Icc 1 j, w k * (a (j - k) + a (j + k)) ≤
        (∑ k ∈ Finset.Icc 1 j, a (j - k)) + ∑ k ∈ Finset.Icc 1 j, a (j + k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact mul_le_of_le_one_left
        (add_nonneg (ha_nonneg (j - k) (by omega)) (ha_nonneg (j + k) (by omega))) (hw_le k)
    have hsub_inj : ∑ k ∈ Finset.Icc 1 j, a (j - k) = ∑ r ∈ Finset.Ico 0 j, a r :=
      Finset.sum_bij (fun k _ ↦ j - k)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun r hr ↦ ⟨j - r, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
    have hadd_inj : ∑ k ∈ Finset.Icc 1 j, a (j + k) =
        ∑ r ∈ Finset.Ico (j + 1) (2 * j + 1), a r :=
      Finset.sum_bij (fun k _ ↦ j + k)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - j, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
    have hmerge : (∑ r ∈ Finset.Ico 0 j, a r) + a j +
        (∑ r ∈ Finset.Ico (j + 1) (2 * j + 1), a r) = ∑ r ∈ Finset.range (2 * j + 1), a r := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive a (Nat.zero_le j) (by omega : j ≤ 2 * j + 1),
        ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : j < 2 * j + 1),
        Finset.sum_insert (by simp)]; ring
    have hsub_range : ∑ r ∈ Finset.range (2 * j + 1), a r ≤ ∑ r ∈ Finset.range n, a r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 2 * j + 1 ≤ n))
        fun r hr _ ↦ ha_nonneg r (Finset.mem_range.mp hr)
    linarith

private lemma cot_reindex_right {n j : ℕ} (hn : 3 ≤ n) (h2j : 2 * j ≤ n - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.val ≤ j),
      lobattoWeight k *
        (Real.cot (((k.val - j - 1 : ℕ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) +
         if j + k.val < n then 0 else
           Real.cot (((2 * n - j - k.val - 1 : ℕ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))) ≤
      ∑ r ∈ Finset.range n, Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let b : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 1 / 2 else 1
  have hb_nonneg : ∀ r < n, 0 ≤ b r := fun r hr ↦ by
    refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hrange_eq : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.val ≤ j),
      lobattoWeight k * (b (k.val - j - 1) +
        if j + k.val < n then 0 else b (2 * n - j - k.val - 1)) =
      ∑ k ∈ Finset.Ico (j + 1) (n + 1), w k *
        (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) :=
    Finset.sum_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (Finset.mem_Ico.mp hk).1; dsimp; omega⟩, rfl⟩)
      fun k _ ↦ rfl
  change ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.val ≤ j),
      lobattoWeight k * (b (k.val - j - 1) +
        if j + k.val < n then 0 else b (2 * n - j - k.val - 1)) ≤ ∑ r ∈ Finset.range n, b r
  rw [hrange_eq, Finset.sum_Ico_succ_top (by omega : j + 1 ≤ n),
    show w n * (b (n - j - 1) + if j + n < n then 0 else b (2 * n - j - n - 1)) =
      b (n - j - 1) by
      rw [show w n = 1 / 2 by simp [w], ite_eq_right_iff.mpr (by omega),
        show 2 * n - j - n - 1 = n - j - 1 by omega]; ring]
  have hmid_le : ∑ k ∈ Finset.Ico (j + 1) n,
      w k * (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) ≤
      (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
      ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) := by
    calc ∑ k ∈ Finset.Ico (j + 1) n,
          w k * (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1))
        ≤ ∑ k ∈ Finset.Ico (j + 1) n,
            (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          refine mul_le_of_le_one_left (add_nonneg (hb_nonneg _ (by omega)) ?_) (hw_le k)
          split_ifs with hjk
          · exact le_rfl
          · exact hb_nonneg _ (by omega)
      _ = (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
          ∑ k ∈ Finset.Ico (j + 1) n,
            if j + k < n then 0 else b (2 * n - j - k - 1) := Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
          ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) := by
          congr 1
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left (by omega : j + 1 ≤ n - j))
            fun k hk hnot ↦ by
              simp only [Finset.mem_Ico] at hk hnot; exact ite_eq_left_iff.mpr (by omega)]
          exact Finset.sum_congr rfl fun k hk ↦
            ite_eq_right_iff.mpr fun hlt ↦ by simp only [Finset.mem_Ico] at hk; omega
  have hsub1 : ∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1) =
      ∑ r ∈ Finset.Ico 0 (n - j - 1), b r :=
    Finset.sum_bij (fun k _ ↦ k - j - 1)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨r + j + 1, by simp only [Finset.mem_Ico] at hr ⊢; omega, by omega⟩)
      fun _ _ ↦ rfl
  have hsub2 : ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) =
      ∑ r ∈ Finset.Ico (n - j) n, b r :=
    Finset.sum_bij (fun k _ ↦ 2 * n - j - k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨2 * n - j - r - 1, by simp only [Finset.mem_Ico] at hr ⊢; omega,
        by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
  have hmerge : (∑ r ∈ Finset.Ico 0 (n - j - 1), b r) + b (n - j - 1) +
      (∑ r ∈ Finset.Ico (n - j) n, b r) = ∑ r ∈ Finset.range n, b r := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive b (Nat.zero_le (n - j - 1)) (by omega : n - j - 1 ≤ n),
      ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : n - j - 1 < n),
      Finset.sum_insert (by simp), show n - j - 1 + 1 = n - j by omega]; ring
  linarith

private lemma cot_split_bound {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sin (δ * Real.pi) / (2 * (n : ℝ)) *
      ∑ r ∈ Finset.range n,
        (Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ))) +
         Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))) ≤
      (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let a : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ)))
  let b : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))
  change Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, (a r + b r) ≤ _
  let s : ℝ := Real.sin (δ * Real.pi) / (2 * (n : ℝ))
  have hs_pos : 0 < s := by
    have := Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left hpi hδ1)
    dsimp [s]; positivity
  have hcot_term : ∀ (r : ℕ) (t : ℝ), r < n → 0 < t → t < 1 →
      Real.cot (((r : ℝ) + t) * Real.pi / (2 * (n : ℝ))) ≤
        (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) - ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) := by
    intro r t hr ht0 ht1
    let u : ℝ := ((r : ℝ) + t) * Real.pi / (2 * (n : ℝ))
    have hupi : u ≤ Real.pi / 2 := by
      dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
      nlinarith
    linarith [cot_le_inv_sub_third (by dsimp [u]; positivity : 0 < u) hupi,
      show 1 / u = (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) by dsimp [u]; rw [one_div_div],
      show u / 3 = ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) by dsimp [u]; ring]
  have hab_le : ∀ r ∈ Finset.range n, a r + b r ≤ (2 * (n : ℝ) / Real.pi) *
      (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) -
      (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) := by
    intro r hr; rw [Finset.mem_range] at hr
    have ha_r := hcot_term r δ hr hδ0 hδ1
    have hb_r := hcot_term r (1 - δ) hr h1δ (by linarith)
    have hrew : (2 * (n : ℝ)) / (((r : ℝ) + δ) * Real.pi) +
        (2 * (n : ℝ)) / (((r : ℝ) + (1 - δ)) * Real.pi) =
        (2 * (n : ℝ) / Real.pi) * (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
      field_simp [hnR.ne', hpi.ne', (by positivity : (r : ℝ) + δ ≠ 0),
        (by positivity : (r : ℝ) + (1 - δ) ≠ 0)]
    linarith [show ((r : ℝ) + δ) * Real.pi / (6 * (n : ℝ)) +
      ((r : ℝ) + (1 - δ)) * Real.pi / (6 * (n : ℝ)) =
      (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) by ring]
  set q : ℝ := δ * (1 - δ) with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  have hsum_all : s * ∑ r ∈ Finset.range n, (a r + b r) ≤
      Real.sin (δ * Real.pi) / (Real.pi * q) + (s * (2 * (n : ℝ) / Real.pi) *
        ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
      (Real.pi / 12) * Real.sin (δ * Real.pi) := by
    have h1 : ∑ r ∈ Finset.range n, (a r + b r) ≤
        (∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
          (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
        ∑ r ∈ Finset.range n, (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hab_le
    have h2 : ∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
        (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) =
        (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) + (2 * (n : ℝ) / Real.pi) *
          ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
      rw [← Finset.mul_sum, Finset.range_eq_Ico,
        ← Finset.insert_Ico_add_one_left_eq_Ico hn1, Finset.sum_insert (by simp), Nat.zero_add]
      simp only [Nat.cast_zero, zero_add]; ring
    have hterm0 : s * (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) =
        Real.sin (δ * Real.pi) / (Real.pi * q) := by
      dsimp [s]; rw [hq_def]; field_simp [hnR.ne', hpi.ne', hδ0.ne', h1δ.ne']; ring
    have hneg : s * (Real.pi / (6 * (n : ℝ))) * ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) =
        (Real.pi / 12) * Real.sin (δ * Real.pi) := by
      rw [sum_odd_nat_range]; dsimp [s]; field_simp [hnR.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [h2, ← Finset.mul_sum] at hmul; linarith only [hmul, hterm0, hneg]
  have hico_eq : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
    rw [show n = n - 1 + 1 by omega]; exact Finset.Ico_succ_right_eq_Icc 1 (n - 1)
  have hico_half : ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
      4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    rw [hico_eq, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n - 1),
      Finset.sum_insert (by simp), show ∑ r ∈ Finset.Icc (1 + 1) (n - 1),
        (2 / ((r : ℝ) + 1 / 2)) = 2 * ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hsum2 := sum_inv_add_half_Icc_two_le hn2
    rw [show (2 : ℝ) / (((1 : ℕ) : ℝ) + 1 / 2) = 4 / 3 by norm_num]; linarith only [hsum2]
  have hico_end : ∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) ≤
      9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    by_cases hn3 : n = 3
    · subst hn3
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h3 := inv_sub_half_le_log_sub (by decide : 2 ≤ 3); norm_num at h3 ⊢; linarith
    by_cases hn4 : n = 4
    · subst hn4
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2),
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hlog4 : Real.log 4 - Real.log 2 = Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
      norm_num; linarith [Real.log_two_gt_d9]
    by_cases hn5 : n = 5
    · subst hn5
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3),
        Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h5 := sum_inv_add_half_Icc_two_le (by decide : 2 ≤ 5)
      rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
        Finset.Icc_self, Finset.sum_singleton] at h5
      norm_num at h5 ⊢; linarith
    have hn6 : 6 ≤ n := by omega
    have htel : ∑ r ∈ Finset.Ico 6 n, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
        1 / 5 - 1 / ((n : ℝ) - 1) := by
      revert hn6; generalize n = m; intro hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
    have hn6R : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
    have hinv_pos : 0 < 1 / ((n : ℝ) - 1) := one_div_pos.mpr (by linarith)
    have hhead : ∑ r ∈ Finset.Ico (1 : ℕ) 6, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) = 56 / 15 := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 5), Finset.sum_Ico_succ_top (by omega : 1 ≤ 4),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 3), Finset.sum_Ico_succ_top (by omega : 1 ≤ 2),
        Nat.Ico_succ_singleton, Finset.sum_singleton]; norm_num
    have hpt : ∀ r ∈ Finset.Ico 6 n, 1 / (r : ℝ) + 1 / ((r : ℝ) + 1) ≤
        2 * (1 / ((r : ℝ) + 1 / 2)) + (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hr6 : (6 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr.1
      have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
      have hr_mul_pos : 0 < ((r : ℝ) - 1) * (r : ℝ) := mul_pos (by linarith) (by linarith)
      rw [div_add_div _ _ (by positivity) (by positivity), mul_one_div,
        div_sub_div _ _ hr1_ne (by positivity),
        div_add_div _ _ (by positivity) hr_mul_pos.ne',
        div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hr_mul_pos)]
      nlinarith [sq_nonneg (r : ℝ),
        mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ)) (sq_nonneg (r : ℝ))]
    have hhalf6 : ∑ r ∈ Finset.Ico 6 n, (1 / ((r : ℝ) + 1 / 2)) ≤
        Real.log (n : ℝ) - Real.log 2 - 3776 / 3465 := by
      have h2n := sum_inv_add_half_Icc_two_le hn2
      have h26_le : (2 : ℕ) ≤ 6 := by decide
      rw [← Finset.Ico_succ_right_eq_Icc 2 (n - 1), Order.succ_eq_add_one,
        show n - 1 + 1 = n by omega] at h2n
      rw [← Finset.sum_Ico_consecutive (fun r : ℕ ↦ 1 / ((r : ℝ) + 1 / 2)) h26_le hn6] at h2n
      have h26 : ∑ r ∈ Finset.Ico (2 : ℕ) 6, (1 / ((r : ℝ) + 1 / 2)) = 3776 / 3465 := by
        rw [Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 5),
          Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 4),
          Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 3), Nat.Ico_succ_singleton,
          Finset.sum_singleton]; norm_num
      linarith
    have htail := (Finset.sum_le_sum hpt).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    rw [← Finset.sum_Ico_consecutive (fun r : ℕ ↦ 1 / (r : ℝ) + 1 / ((r : ℝ) + 1))
      (by omega : 1 ≤ 6) hn6, hhead]; linarith
  have hconv : ∀ r ∈ Finset.Ico 1 n, 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) ≤
      (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hr1 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.1
    set A : ℝ := (r : ℝ) * ((r : ℝ) + 1)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have h1 : 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) = (2 * (r : ℝ) + 1) / (A + q) := by
      dsimp [A]; rw [hq_def, div_add_div _ _ (by positivity) (by positivity)]; congr 1 <;> ring
    have h2 : (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) =
        (2 * (r : ℝ) + 1) * ((1 - 4 * q) / A + 4 * q / (A + 1 / 4)) := by
      dsimp [A]; field_simp [hr1.ne', (by positivity : (r : ℝ) + 1 ≠ 0),
        (by positivity : (r : ℝ) + 1 / 2 ≠ 0)]; ring
    rw [h1, h2, div_eq_mul_inv (2 * (r : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_add_div _ _ hA_pos.ne' (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnonneg : 0 ≤ (1 / 4) * q * (1 - 4 * q) := by nlinarith
    linarith only [hnonneg, show ((1 - 4 * q) * (A + 1 / 4) + 4 * q * A) * (A + q) -
      1 * (A * (A + 1 / 4)) = (1 / 4) * q * (1 - 4 * q) by ring]
  have hsum_ico : ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    have h1 : ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
        (1 - 4 * q) * (∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1))) +
          4 * q * ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) :=
      (Finset.sum_le_sum hconv).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    have h2 : (1 - 4 * q) * (∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1))) +
        4 * q * ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
        (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
          4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) := by
      gcongr; linarith only [hq_le]
    linarith only [h1, h2, show (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
      4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) =
      9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2) by ring]
  have hmid_le : s * (2 * (n : ℝ) / Real.pi) *
      ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
      (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) := by
    rw [show s * (2 * (n : ℝ) / Real.pi) = Real.sin (δ * Real.pi) / Real.pi by
      dsimp [s]; field_simp [hnR.ne']]
    have hlog_sub_nonneg : 0 ≤ Real.log (n : ℝ) - Real.log 2 :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hsin_nonneg : 0 ≤ Real.sin (δ * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_left hpi.le hδ1.le)
    have hsin_le1 : Real.sin (δ * Real.pi) ≤ 1 := Real.sin_le_one _
    have h1 := mul_le_mul_of_nonneg_left hsum_ico (div_nonneg hsin_nonneg hpi.le)
    have h2 : (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) ≤
        (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) := by gcongr
    linarith only [h1, h2, show Real.sin (δ * Real.pi) / Real.pi *
        (9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2)) =
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) by ring,
      show (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) =
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) by ring]
  have hsin_ub : Real.sin (δ * Real.pi) *
      (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) ≤
      16 / (3 * Real.pi) - Real.pi / 12 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hbracket_pos :
        0 < 1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12 := by
      have hinv : 4 / Real.pi ≤ 1 / (Real.pi * q) := by
        rw [div_le_div_iff₀ hpi (by positivity)]; nlinarith
      have hnum : Real.pi / 12 < 4 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) hpi]; nlinarith
      have hpos : 0 < (9 / 5 - (28 / 15) * q) / Real.pi :=
        div_pos (by linarith only [hq_le]) hpi
      linarith only [hinv, hnum, hpos]
    have hsin_le4 : Real.sin (δ * Real.pi) ≤ 4 * q := by
      rw [hq_def]; nlinarith [sin_pi_mul_le_four_mul hδ0.le hδ1.le]
    have hdiff_nonneg :
        0 ≤ ((1 / 4 - q) / (15 * Real.pi)) * (80 - 5 * Real.pi ^ 2 - 112 * q) :=
      mul_nonneg (div_nonneg (by linarith only [hq_le]) (by positivity)) (by nlinarith)
    have h1 : Real.sin (δ * Real.pi) *
        (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) ≤
        (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) := by
      gcongr
    have h2 : (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) =
        16 / (3 * Real.pi) - Real.pi / 12 -
          ((1 / 4 - q) / (15 * Real.pi)) * (80 - 5 * Real.pi ^ 2 - 112 * q) := by
      field_simp [hpi.ne', hq_pos.ne']; ring
    linarith only [h1, h2, hdiff_nonneg]
  have hconst_le_one : 16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2 ≤ 1 := by
    have hpi_d2 : 3.14 < Real.pi := Real.pi_gt_d2
    have hlog2_d9 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hle_mul : 12 * Real.pi *
        (16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2) ≤ 12 * Real.pi * 1 := by
      rw [show 12 * Real.pi * (16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2) =
        64 - Real.pi ^ 2 - 24 * Real.log 2 by field_simp [hpi.ne']; ring]; nlinarith
    exact le_of_mul_le_mul_left hle_mul (by positivity)
  linarith only [hsum_all, hmid_le, hsin_ub, hconst_le_one,
    show Real.sin (δ * Real.pi) / (Real.pi * q) +
      (Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2)) - (Real.pi / 12) * Real.sin (δ * Real.pi) =
      (2 / Real.pi) * Real.log (n : ℝ) + (Real.sin (δ * Real.pi) *
        (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) -
        (2 / Real.pi) * Real.log 2) by ring]

private lemma eval_basis_clenshawCurtisNode_rev {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n + 1)) (x : ℝ) :
    (Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k)).eval x =
      (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (-x) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev_node : ∀ i : Fin (n + 1),
      clenshawCurtisNode n (Fin.rev i) = -clenshawCurtisNode n i := fun i ↦ by
    rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos,
      show (Fin.rev i).val = n - i.val by simp [Fin.val_rev],
      show ((n - i.val : ℕ) : ℝ) * Real.pi / (n : ℝ) = Real.pi - (i : ℝ) * Real.pi / (n : ℝ) by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]; field_simp [hnR],
      Real.cos_pi_sub]
  let p : ℝ[X] := (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).comp (-Polynomial.X)
  have hp_deg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat1 := Polynomial.natDegree_comp_le
      (p := Lagrange.basis Finset.univ (clenshawCurtisNode n) k) (q := -Polynomial.X)
    have hnatX : (-Polynomial.X : ℝ[X]).natDegree = 1 := by simp
    have hnat2 : (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).natDegree = n := by
      simpa using
        Lagrange.natDegree_basis (injective_clenshawCurtisNode n).injOn (Finset.mem_univ k)
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (by nlinarith))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hp_eq : p = Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k) := by
    rw [Lagrange.eq_interpolate (injective_clenshawCurtisNode n).injOn hp_deg]
    dsimp [Lagrange.interpolate]; rw [Finset.sum_eq_single (Fin.rev k)]
    · have hval : p.eval (clenshawCurtisNode n (Fin.rev k)) = 1 := by
        simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
          hrev_node, neg_neg]
        exact Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn (Finset.mem_univ k)
      rw [hval, Polynomial.C_1, one_mul]
    · intro i _ hik
      have hne_k : k ≠ Fin.rev i := fun h ↦ hik (by rw [h, Fin.rev_rev])
      have hval : p.eval (clenshawCurtisNode n i) = 0 := by
        simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← hrev_node i]
        exact Lagrange.eval_basis_of_ne hne_k (Finset.mem_univ (Fin.rev i))
      rw [hval, map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  simpa [p] using (congrArg (Polynomial.eval x) hp_eq).symm

private lemma lebesgueFunction_clenshawCurtisNode_cos_le_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
        ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ ≤
      (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hnode : ∃ i : Fin (n + 1), θ = (i : ℝ) * Real.pi / (n : ℝ)
  · obtain ⟨i, rfl⟩ := hnode
    have hle : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
        ⟨clenshawCurtisNode n i, clenshawCurtisNode_mem_Icc n i⟩ ≤ 1 := by
      rw [Lagrange.lebesgueFunction_apply, Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn (Finset.mem_univ i),
          abs_one]
      · intro j _ hji; rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), abs_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcoeff : 0 ≤ (2 / Real.pi) * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn1))
    simpa [clenshawCurtisNode_eq_cos] using hle.trans (by linarith)
  · push Not at hnode
    suffices hhalf : ∀ φ : ℝ, 0 < φ → φ ≤ Real.pi / 2 →
        (∀ i : Fin (n + 1), φ ≠ (i : ℝ) * Real.pi / (n : ℝ)) →
        Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
          ⟨Real.cos φ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ ≤
        (2 / Real.pi) * Real.log (n : ℝ) + 1 by
      rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · refine hhalf θ (lt_of_le_of_ne hθ0 fun h0 ↦ hnode 0 (by simp [← h0])) hle hnode
      · have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne hθpi fun hpi_eq ↦
          hnode (Fin.last n) (by simp [Fin.last, hpi_eq, hnR.ne'])
        have hsym : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
            ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ =
            Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
              ⟨Real.cos (Real.pi - θ), Real.neg_one_le_cos _, Real.cos_le_one _⟩ := by
          rw [Lagrange.lebesgueFunction_apply, Lagrange.lebesgueFunction_apply]
          refine Finset.sum_bij (fun k _ ↦ Fin.rev k) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.rev_injective h)
            (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) fun k _ ↦ ?_
          change |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| =
            |(Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k)).eval
              (Real.cos (Real.pi - θ))|
          rw [eval_basis_clenshawCurtisNode_rev hn1 k (Real.cos (Real.pi - θ)),
            Real.cos_pi_sub, neg_neg]
        rw [hsym]
        refine hhalf (Real.pi - θ) (by linarith) (by linarith) fun i hi ↦ hnode (Fin.rev i) ?_
        rw [show (Fin.rev i).val = n - i.val by simp [Fin.val_rev],
          Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
        have hi' : (i : ℝ) * Real.pi / (n : ℝ) = Real.pi - θ := hi.symm
        field_simp [hnR.ne'] at hi' ⊢; linarith
    intro θ hθ_pos hθ_half hne
    let jNat : ℕ := Nat.floor (θ * (n : ℝ) / Real.pi)
    have hj_le_real : (jNat : ℝ) ≤ θ * (n : ℝ) / Real.pi := Nat.floor_le (by positivity)
    have hlt_succ_real : θ * (n : ℝ) / Real.pi < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2j_le : 2 * jNat ≤ n - 1 := by
      have hj_half : (jNat : ℝ) ≤ (n : ℝ) / 2 :=
        hj_le_real.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_half hnR.le)
          hpi_pos.le).trans_eq (by field_simp [Real.pi_ne_zero]))
      have h2j_le_n : 2 * jNat ≤ n := by
        exact_mod_cast (show ((2 * jNat : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith [hj_half])
      by_cases heq : 2 * jNat = n
      · exfalso
        have hjR : (jNat : ℝ) = (n : ℝ) / 2 := by
          have : ((2 * jNat : ℕ) : ℝ) = (n : ℝ) := Nat.cast_inj.mpr heq; push_cast at this; linarith
        have hθ_eq : θ = Real.pi / 2 := by
          have : (n : ℝ) / 2 ≤ θ * (n : ℝ) / Real.pi := by linarith
          rw [le_div_iff₀ Real.pi_pos] at this; nlinarith [Real.pi_pos]
        exact hne ⟨jNat, by omega⟩ (by dsimp; rw [hθ_eq, hjR]; field_simp [hnR.ne'])
      · omega
    let δ : ℝ := θ * (n : ℝ) / Real.pi - (jNat : ℝ)
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne (by dsimp [δ]; linarith) fun h0 ↦ hne ⟨jNat, by omega⟩ ?_
      have : θ * (n : ℝ) / Real.pi = (jNat : ℝ) := by dsimp [δ] at h0; linarith
      rw [div_eq_iff Real.pi_pos.ne'] at this; field_simp [hnR.ne']; linarith
    have hδ_lt : δ < 1 := by dsimp [δ]; linarith
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt
    have hθ_eq : θ = ((jNat : ℝ) + δ) * Real.pi / (n : ℝ) := by
      dsimp [δ]; field_simp [Real.pi_pos.ne', hnR.ne']; ring
    have hsin_nθ : |Real.sin ((n : ℝ) * θ)| = Real.sin (δ * Real.pi) := by
      rw [show (n : ℝ) * θ = δ * Real.pi + ((jNat : ℤ) : ℝ) * Real.pi by
            rw [hθ_eq]; push_cast; field_simp [hnR.ne']; ring,
        Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (mul_lt_of_lt_one_left Real.pi_pos hδ_lt))]
    let c : ℕ → ℝ → ℝ := fun m t ↦ Real.cot (((m : ℝ) + t) * Real.pi / (2 * (n : ℝ)))
    have hc_arg : ∀ m t, m < n → t < 1 → ((m : ℝ) + t) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
      intro m t hm ht1; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith
    have hc_nonneg : ∀ m t, m < n → 0 < t → t < 1 → 0 ≤ c m t := fun m t hm ht0 ht1 ↦ by
      refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith
    have hterm_bound : ∀ k : Fin (n + 1),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
          Real.sin (δ * Real.pi) / (2 * (n : ℝ)) *
            if k.val ≤ jNat then lobattoWeight k * (c (jNat - k.val) δ + c (jNat + k.val) δ)
            else lobattoWeight k * (c (k.val - jNat - 1) (1 - δ) +
              if jNat + k.val < n then 0 else c (2 * n - jNat - k.val - 1) (1 - δ)) := by
      intro k
      rw [abs_eval_basis_clenshawCurtisNode_eq_cot hn1 k hθ_pos
        (lt_of_le_of_lt hθ_half (half_lt_self hpi_pos)) hne, hsin_nθ]
      have hpref : Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * lobattoWeight k =
          lobattoWeight k * Real.sin (δ * Real.pi) / (2 * (n : ℝ)) := by ring
      have hpref_nonneg : 0 ≤ lobattoWeight k * Real.sin (δ * Real.pi) / (2 * (n : ℝ)) :=
        div_nonneg (mul_nonneg (lobattoWeight_pos k).le
          (Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (mul_lt_of_lt_one_left hpi_pos hδ_lt)).le) (by positivity)
      split_ifs with hkj hjk_lt
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat - k.val : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_sub hkj]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat + k.val : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_add]; field_simp [hnR.ne']; ring
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (lobattoWeight k * (c _ _ + c _ _))
        dsimp [c]; rw [ha, hb, abs_of_nonneg (add_nonneg
          (hc_nonneg _ δ (by omega) hδ_pos hδ_lt) (hc_nonneg _ δ (by omega) hδ_pos hδ_lt)),
          ← mul_assoc, hpref]
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            -((((k.val - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.val - jNat), Nat.cast_sub (by omega : jNat ≤
              k.val),
            Nat.cast_one]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat + k.val : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_add]; field_simp [hnR.ne']; ring
        have hcota := hc_nonneg (k.val - jNat - 1) (1 - δ) (by omega) h1δ (by linarith)
        have hcotb := hc_nonneg (jNat + k.val) δ (by omega) hδ_pos hδ_lt
        have hle_cot : c (jNat + k.val) δ ≤ c (k.val - jNat - 1) (1 - δ) := by
          refine cot_anti_Ioc (by positivity) ?_ (hc_arg _ δ (by omega) hδ_lt)
          have hidx : ((k.val - jNat - 1 : ℕ) : ℝ) + (1 - δ) ≤ ((jNat + k.val : ℕ) : ℝ) + δ := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.val - jNat), Nat.cast_sub (by omega : jNat ≤ k.val),
              Nat.cast_add, Nat.cast_one]; linarith
          gcongr
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (lobattoWeight k * (c _ _ + 0))
        rw [ha, hb, cot_neg]; dsimp [c] at hcota hcotb hle_cot ⊢
        rw [add_zero, ← mul_assoc, hpref]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hpref_nonneg
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            -((((k.val - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.val - jNat), Nat.cast_sub (by omega : jNat ≤
              k.val),
            Nat.cast_one]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 = Real.pi -
            ((((2 * n - jNat - k.val - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ 2 * n - jNat - k.val),
            Nat.cast_sub (by omega : k.val ≤ 2 * n - jNat), Nat.cast_sub (by omega : jNat ≤ 2 * n),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; field_simp [hnR.ne']; ring
        have hcota := hc_nonneg (k.val - jNat - 1) (1 - δ) (by omega) h1δ (by linarith)
        have hcotb := hc_nonneg (2 * n - jNat - k.val - 1) (1 - δ) (by omega) h1δ (by linarith)
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (lobattoWeight k * (c _ _ + c _ _))
        rw [ha, hb, cot_neg, cot_pi_sub]; dsimp [c] at hcota hcotb ⊢
        rw [show ∀ x y : ℝ, -x + -y = -(x + y) from fun _ _ ↦ by ring,
          abs_neg, abs_of_nonneg (add_nonneg hcota hcotb), ← mul_assoc, hpref]
    have hpref_nonneg : 0 ≤ Real.sin (δ * Real.pi) / (2 * (n : ℝ)) :=
      div_nonneg (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_left Real.pi_pos hδ_lt)).le (by positivity)
    rw [Lagrange.lebesgueFunction_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ k.val ≤ jNat)]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.val ≤ jNat),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
        Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, c r δ := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (cot_reindex_left hn h2j_le hδ_pos hδ_lt) hpref_nonneg))
      have h1 := hterm_bound k
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h] at h1
    have hsum2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.val ≤ jNat),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
        Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, c r (1 - δ) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (cot_reindex_right hn h2j_le hδ_pos hδ_lt) hpref_nonneg))
      have h1 := hterm_bound k
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hk).2] at h1
    have htot := add_le_add hsum1 hsum2; rw [← mul_add, ← Finset.sum_add_distrib] at htot
    exact htot.trans (cot_split_bound hn hδ_pos hδ_lt)

/-- **Sharp Rivlin–Ehlich–Zeller bound on the Chebyshev–Lobatto Lebesgue constant**: for every
$n \ge 1$, the Lebesgue constant of the $(n + 1)$ Chebyshev–Lobatto nodes on $[-1, 1]$ satisfies
$$\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log n + 1.$$ -/
theorem lebesgueConstant_clenshawCurtisNode_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤ (2 / Real.pi) * Real.log n + 1 := by
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have : 0 < Real.pi := Real.pi_pos; positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    rw [Lagrange.lebesgueFunction_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [lebesgueFunction_clenshawCurtisNode_one]; simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · exact lebesgueFunction_clenshawCurtisNode_two t
    · rw [show t = ⟨Real.cos (Real.arccos t.val), Real.neg_one_le_cos _, Real.cos_le_one _⟩ from
        Subtype.ext (Real.cos_arccos t.property.1 t.property.2).symm]
      exact lebesgueFunction_clenshawCurtisNode_cos_le_of_three_le hn3
        (Real.arccos_nonneg t.val) (Real.arccos_le_pi t.val)

/-- Unconditional Rivlin–Ehlich–Zeller upper bound
$\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log(n + 1) + 1$ for all $n \in \mathbb{N}$. -/
theorem lebesgueConstant_clenshawCurtisNode_le_add_one (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤
      (2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lebesgueConstant_clenshawCurtisNode_zero]; simp
  · refine (lebesgueConstant_clenshawCurtisNode_le_of_pos hn).trans ?_
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    have hpi_pos : 0 < Real.pi := Real.pi_pos; gcongr


/-- Explicit logarithmic upper bound on the Chebyshev–Lobatto Lebesgue constant:
for every $n \ge 1$, $\Lambda_n^{\mathrm{CC}} \le 2\pi + 6 + 3 \log n$. -/
theorem lebesgueConstant_clenshawCurtisNode_le {n : ℕ} (hn : 1 ≤ n) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤
      2 * Real.pi + 6 + 3 * Real.log n := by
  have h1 := lebesgueConstant_clenshawCurtisNode_le_of_pos hn
  have hpi : 2 / Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  nlinarith [Real.pi_pos]

/-- **Logarithmic upper bound on the Chebyshev–Lobatto Lebesgue constant**:
there exists $C > 0$ such that $\Lambda_n^{\mathrm{CC}} \le C (1 + \log n)$ for all $n \ge 1$. -/
theorem exists_lebesgueConstant_clenshawCurtisNode_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤ C * (1 + Real.log n) := by
  refine ⟨1, one_pos, fun n hn ↦ ?_⟩
  have h1 := lebesgueConstant_clenshawCurtisNode_le_of_pos hn
  have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  nlinarith

/-- **Logarithmic operator-norm bound for Clenshaw–Curtis interpolation**:
there exists $C > 0$ such that $\|L_n^{\mathrm{CC}}\| \le C (1 + \log n)$ for all $n \ge 1$. -/
theorem exists_norm_clenshawCurtisProjector_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖clenshawCurtisProjector n‖ ≤ C * (1 + Real.log n) := by
  obtain ⟨C, hC, hbd⟩ := exists_lebesgueConstant_clenshawCurtisNode_le
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  rw [clenshawCurtisProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (clenshawCurtisNode_mem_Icc n) (injective_clenshawCurtisNode n)]
  exact hbd n hn

/-- **Logarithmic lower bound on the Chebyshev–Lobatto Lebesgue constant**:
for every $n \ge 2$,
$\Lambda_n^{\mathrm{CC}} \ge \frac{1}{2\pi} \log(\lfloor n / 2 \rfloor + 1)$. -/
theorem log_le_lebesgueConstant_clenshawCurtisNode {n : ℕ} (hn : 2 ≤ n) :
    (1 / (2 * Real.pi)) * Real.log ((n / 2 + 1 : ℕ) : ℝ) ≤
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set k : ℕ := n / 2
  set θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / (n : ℝ)
  have hθ_lo : Real.pi / 2 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ two_pos hn_pos]
    have : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * k + 1 by omega)
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ 3 * Real.pi / 4 := by
    dsimp only [θ]; rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h2k : 2 * (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 * k + 1 ≤ n + 1 by omega)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [Real.pi_pos]
  have hsin_nθ : |Real.sin ((n : ℝ) * θ)| = 1 := by
    rw [show (n : ℝ) * θ = Real.pi / 2 + ((k : ℤ) : ℝ) * Real.pi by
          dsimp only [θ]; push_cast; field_simp [hn_pos.ne']; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, abs_mul, abs_one, mul_one,
      abs_zpow, abs_neg, abs_one, one_zpow]
  have hsinθ_ge : (1 / 2 : ℝ) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin (x := Real.pi - θ) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.sin_pi_sub] at hj
    have hq := (show (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4) by field_simp [Real.pi_ne_zero]; ring
      ).trans_le (by gcongr; linarith : 2 / Real.pi * (Real.pi / 4) ≤ 2 / Real.pi * (Real.pi - θ))
    linarith
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hle_const : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n) x₀ ≤
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) := by
    rw [Lagrange.lebesgueConstant_def]
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)) x₀)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 1 ≤ j.val ∧ j.val ≤ k
  have hterm : ∀ j ∈ S, (1 / (2 * Real.pi)) * ((k - j.val + 1 : ℕ) : ℝ)⁻¹ ≤
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
    have hdiff_pos : 0 < θ - θj := by
      have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj.2
      rw [show θ - θj = ((k : ℝ) + 1 / 2 - (j : ℝ)) * Real.pi / (n : ℝ) by dsimp only [θ, θj]; ring]
      exact div_pos (mul_pos (by linarith) Real.pi_pos) hn_pos
    have hdiff_le : θ - θj ≤ ((k - j.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      dsimp only [θ, θj]; rw [Nat.cast_add, Nat.cast_sub hj.2, Nat.cast_one]
      exact (show ((k : ℝ) + 1 / 2) * Real.pi / (n : ℝ) - (j : ℝ) * Real.pi / (n : ℝ) =
        ((k : ℝ) + 1 / 2 - (j : ℝ)) * Real.pi / (n : ℝ) by ring).trans_le (by gcongr; linarith)
    have hcos_ne : Real.cos θ - clenshawCurtisNode n j ≠ 0 := by
      rw [clenshawCurtisNode_eq_cos]
      exact sub_ne_zero.mpr (ne_of_lt (Real.strictAntiOn_cos ⟨by positivity,
        (div_le_iff₀ hn_pos).mpr <| by
          have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)))
    have hdenom : |Real.cos θ - clenshawCurtisNode n j| ≤
        ((k - j.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      rw [clenshawCurtisNode_eq_cos, Real.cos_sub_cos]; simp only [abs_mul, abs_neg, abs_two]
      have h1 : |Real.sin ((θ + θj) / 2)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin ((θ - θj) / 2)| ≤ (θ - θj) / 2 :=
        Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
      exact ((by gcongr : _ ≤ 2 * 1 * ((θ - θj) / 2)).trans_eq (by ring)).trans hdiff_le
    have hid := congr_arg abs (mul_eval_basis_clenshawCurtisNode_cos hn1 j θ)
    have hlob : (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) = 1 := by
      split_ifs with h
      · rcases h with h | h <;> omega
      · rfl
    rw [hlob, abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_one, one_mul, hsin_nθ, one_mul, abs_of_pos hn_pos,
      abs_of_nonneg (show 0 ≤ Real.sin θ by linarith)] at hid
    have hdenom_pos : 0 < |Real.cos θ - clenshawCurtisNode n j| := abs_pos.mpr hcos_ne
    have hm_pos : (0 : ℝ) < ((k - j.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have heval : |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| =
        Real.sin θ / ((n : ℝ) * |Real.cos θ - clenshawCurtisNode n j|) := by
      rw [eq_div_iff (by positivity)]
      have : |Real.cos θ - clenshawCurtisNode n j| *
          |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| * (n : ℝ) =
          Real.sin θ := by rw [hid]; field_simp [hn_pos.ne']
      linarith
    rw [heval]
    exact (show (1 / (2 * Real.pi)) * ((k - j.val + 1 : ℕ) : ℝ)⁻¹ =
      (1 / 2 : ℝ) / ((n : ℝ) * (((k - j.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) by
        field_simp [Real.pi_ne_zero, hn_pos.ne', hm_pos.ne']).trans_le (by gcongr)
  have hharm := log_add_one_le_harmonic k
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
  have hbij : ∑ j ∈ S, ((k - j.val + 1 : ℕ) : ℝ)⁻¹ = ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ :=
    Finset.sum_nbij (fun j : Fin (n + 1) ↦ k - j.val + 1)
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega)
      (fun a ha b hb hab ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by dsimp only at hab; omega))
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨⟨k + 1 - m, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ rfl)
  refine (mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add, Nat.cast_one] using hharm)
    (by positivity)).trans ?_
  rw [← hbij, Finset.mul_sum]
  exact ((Finset.sum_le_sum hterm).trans (by
    rw [Lagrange.lebesgueFunction_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _)
    ).trans hle_const

/-- **Unbounded growth of the Clenshaw–Curtis operator norm**:
$\|L_n^{\mathrm{CC}}\| \to +\infty$ as $n \to \infty$. -/
theorem tendsto_norm_clenshawCurtisProjector_atTop :
    Tendsto (fun n ↦ ‖clenshawCurtisProjector n‖) atTop atTop := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((n / 2 + 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos)
    filter_upwards with n
    rw [div_le_iff₀ two_pos]; exact_mod_cast (show n ≤ (n / 2 + 1) * 2 by omega)
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))
      (Real.tendsto_log_atTop.comp hhalf))
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [clenshawCurtisProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (clenshawCurtisNode_mem_Icc n) (injective_clenshawCurtisNode n)]
  exact log_le_lebesgueConstant_clenshawCurtisNode hn

/-- **Divergence witness via Banach–Steinhaus**: there exists a continuous function
$v \in C([-1, 1], \mathbb{R})$ whose Chebyshev–Lobatto Lagrange interpolants
$L_n^{\mathrm{CC}} v$ do not converge uniformly to $v$. -/
theorem exists_not_tendsto_clenshawCurtisProjector :
    ∃ v : C(Set.Icc (-1 : ℝ) 1, ℝ),
      ¬ Tendsto (fun n ↦ clenshawCurtisProjector n v) atTop (𝓝 v) := by
  by_contra h; push Not at h
  have hbdd : ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ∃ C, ∀ n, ‖clenshawCurtisProjector n v‖ ≤ C := by
    intro v
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h v).norm 1 zero_lt_one
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n < N, ‖clenshawCurtisProjector n v‖ ≤ M := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact ⟨0, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      · exact ⟨(Finset.range N).sup' ⟨0, Finset.mem_range.mpr hNpos⟩
            (fun n ↦ ‖clenshawCurtisProjector n v‖), fun n hn ↦
          Finset.le_sup' (fun k ↦ ‖clenshawCurtisProjector k v‖) (Finset.mem_range.mpr hn)⟩
    refine ⟨max M (‖v‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (hM n hn).trans (le_max_left _ _)
    · have hdist := hN n (Nat.le_of_not_lt hn); rw [Real.dist_eq] at hdist
      exact (show ‖clenshawCurtisProjector n v‖ ≤ ‖v‖ + 1 by
        linarith [(abs_lt.mp hdist).2]).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp tendsto_norm_clenshawCurtisProjector_atTop) (C + 1))
  linarith [hN N le_rfl, hC N]

end Polynomial.Chebyshev

end
