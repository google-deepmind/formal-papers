module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.MarkovStieltjes
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.SoninGronwall
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.WeightUpperBound
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.ZeroWeightBounds
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLobatto

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Uniform Gauss–Jacobi and Gauss–Jacobi–Lobatto Weight Asymptotics

Combines the Posse–Markov–Stieltjes upper bound (`WeightUpperBound`), the Sonin–Gronwall interior
lower bound (`SoninGronwall`), and endpoint derivative estimates (`Basic`) to establish full
uniform two-sided asymptotic bounds for Gauss–Jacobi quadrature weights (`-1 < γ`, `-1 < δ`),
together with their Gauss–Jacobi–Lobatto grid and weight specializations.

## Main declarations

* `PaperLib.Polynomial.exists_pos_gaussJacobiWeight_lower_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiWeight_bounds`: uniform two-sided bounds
  `c * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) x_{n, k} / n ≤ gaussJacobiWeight γ δ n k ≤ C * ...`.
* `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoNode_one_sub_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoNode_one_add_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoNode_interior_succ_sub_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoNode_succ_sub_bounds`: Gauss–Jacobi–Lobatto
  mesh spacing bounds across all `n + 1` subintervals.
* `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_interior_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_bounds`: uniform two-sided asymptotic
  bounds for all `n + 2` Gauss–Jacobi–Lobatto weights.
* `PaperLib.Polynomial.gaussJacobiWeight_eq_div_derivative_sq_legendre_one`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_legendre_one_eq_gaussJacobi`: concrete benchmarks.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., Amer. Math. Soc., 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set Real
open scoped Nat Topology

namespace PaperLib.Polynomial

section GaussJacobiWeightLowerBound

private lemma sin_half_ge_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    θ / π ≤ Real.sin (θ / 2) := by
  have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ π / 2)
  rw [show θ / π = 2 / π * (θ / 2) by ring]
  exact h

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

private lemma jacobiWeight_neg (γ δ x : ℝ) : jacobiWeight γ δ (-x) = jacobiWeight δ γ x := by
  simp only [jacobiWeight_def, sub_neg_eq_add]
  rw [show (1 : ℝ) + (-x) = 1 - x by ring, mul_comm]

private lemma exists_pos_gaussJacobiWeight_lower_boundary {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ N_bd : ℕ, 2 ≤ N_bd ∧ ∃ c_bd > 0,
      ∀ n : ℕ, N_bd ≤ n → ∀ k : Fin n,
        Real.arccos (jacobiZero γ δ n k) ≤ C₀ / (n : ℝ) →
          c_bd * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) ≤
            gaussJacobiWeight γ δ n k := by
  obtain ⟨cθ, hcθ, _, _, hθ_bd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  obtain ⟨_, _, C_e1, hC_e1, hend1⟩ := exists_pos_orthonormalJacobiPoly_eval_one_bounds hγ hδ
  let m₀ : ℝ := max 0 ((δ - γ) / (γ + δ + 3))
  have hm₀_lt : m₀ < 1 := max_lt zero_lt_one (by rw [div_lt_one (by linarith)]; linarith)
  let R₀ : ℝ := C₀ / Real.sqrt (1 - m₀) + 1
  let N_bd : ℕ := max 2 (Nat.ceil R₀ + Nat.ceil (|γ + δ + 1| + 1) + 1)
  have hN_ge : 2 ≤ N_bd := le_max_left _ _
  let A_der : ℝ := (γ + δ + 3) / (2 * (γ + 1))
  have hA_der : 0 < A_der := div_pos (by linarith) (by linarith)
  let c_x : ℝ := 2 * (cθ / π) ^ 2
  let C_x : ℝ := C₀ ^ 2 / 2
  have hc_x : 0 < c_x := by positivity
  have hC_x : 0 < C_x := by positivity
  let K_1p : ℝ := max 1 (2 ^ (δ + 1 / 2))
  let K_1m : ℝ := max (c_x ^ (γ + 1 / 2)) (C_x ^ (γ + 1 / 2))
  let K_w : ℝ := K_1m * K_1p
  have hK_1p : 0 < K_1p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK_1m : 0 < K_1m := lt_of_lt_of_le (Real.rpow_pos_of_pos hc_x _) (le_max_left _ _)
  have hK_w : 0 < K_w := mul_pos hK_1m hK_1p
  let c_bd : ℝ := (C₀ ^ 2 * (A_der * C_e1) ^ 2 * K_w)⁻¹
  refine ⟨N_bd, hN_ge, c_bd, by positivity, fun n hn k hθ_le ↦ ?_⟩
  have hn2 : 2 ≤ n := hN_ge.trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge_R₀ : R₀ ≤ (n : ℝ) := by
    have h1 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil R₀ ≤ n := by
      have hle : Nat.ceil R₀ + Nat.ceil (|γ + δ + 1| + 1) + 1 ≤ N_bd := le_max_right _ _
      omega
    exact h1.trans (by exact_mod_cast h2)
  have hC_half_le : C₀ ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 - m₀ := by
    have h1 : C₀ / Real.sqrt (1 - m₀) ≤ (n : ℝ) := by dsimp only [R₀] at hn_ge_R₀; linarith
    have h2 : C₀ ≤ (n : ℝ) * Real.sqrt (1 - m₀) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hm₀_lt))).mp h1
    have hsq : C₀ ^ 2 ≤ (n : ℝ) ^ 2 * (1 - m₀) := by
      calc C₀ ^ 2 ≤ ((n : ℝ) * Real.sqrt (1 - m₀)) ^ 2 := pow_le_pow_left₀ hC₀.le h2 2
        _ = (n : ℝ) ^ 2 * (1 - m₀) := by rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hm₀_lt).le]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
    nlinarith
  have hN_den_ge : (n : ℝ) ≤ 2 * (n : ℝ) + γ + δ + 1 := by
    have hceil : |γ + δ + 1| ≤ (n : ℝ) := by
      have h1 : |γ + δ + 1| + 1 ≤ (Nat.ceil (|γ + δ + 1| + 1) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (|γ + δ + 1| + 1) ≤ n := by
        have hle : Nat.ceil R₀ + Nat.ceil (|γ + δ + 1| + 1) + 1 ≤ N_bd := le_max_right _ _
        omega
      linarith [show (Nat.ceil (|γ + δ + 1| + 1) : ℝ) ≤ n from by exact_mod_cast hnat]
    linarith [neg_abs_le (γ + δ + 1)]
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  let x : ℝ := jacobiZero γ δ n k
  let θ : ℝ := Real.arccos x
  have hcos_θ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_pi : θ ≤ π := Real.arccos_le_pi _
  have h1mx_hi : 1 - x ≤ C_x / (n : ℝ) ^ 2 := by
    rw [← hcos_θ]
    calc 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_half_sq θ
      _ ≤ (C₀ / (n : ℝ)) ^ 2 / 2 := by gcongr
      _ = C_x / (n : ℝ) ^ 2 := by dsimp only [C_x]; ring
  have h1mx_lo : c_x / (n : ℝ) ^ 2 ≤ 1 - x := by
    have hlo_θ : cθ / (n : ℝ) ≤ θ := ((hθ_bd n hn1).1 k).1
    have hid : 1 - x = 2 * Real.sin (θ / 2) ^ 2 := by
      rw [← hcos_θ]
      have h := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    have hs := sin_half_ge_mul hθ_nn hθ_pi
    rw [hid]
    calc c_x / (n : ℝ) ^ 2 = 2 * ((cθ / (n : ℝ)) / π) ^ 2 := by dsimp only [c_x]; ring
      _ ≤ 2 * (θ / π) ^ 2 := by gcongr
      _ ≤ 2 * Real.sin (θ / 2) ^ 2 := by
          have hnn : 0 ≤ θ / π := div_nonneg hθ_nn Real.pi_pos.le
          gcongr
  have hx_m0 : x ∈ Set.Icc m₀ 1 := by
    have hCx_eq : C_x / (n : ℝ) ^ 2 = C₀ ^ 2 / (2 * (n : ℝ) ^ 2) := by
      dsimp only [C_x]; ring
    have h1 : m₀ ≤ x := by linarith
    exact ⟨h1, hx.2.le⟩
  have hx_nn : 0 ≤ x := (le_max_left _ _).trans hx_m0.1
  have h1px_lo : 1 ≤ 1 + x := by linarith
  have h1px_hi : 1 + x ≤ 2 := by linarith [hx.2]
  have hderiv_P : |(jacobiPoly ℝ γ δ n).derivative.eval x| ≤
      A_der * (n : ℝ) ^ 2 * (jacobiPoly ℝ γ δ n).eval 1 := by
    refine (abs_eval_derivative_jacobiPoly_le_eval_one hγ hδ hn1 hx_m0).trans ?_
    rw [eval_one_derivative_jacobiPoly hγ δ n]
    have hP1 := (eval_one_jacobiPoly_pos hγ δ n).le
    have hlin : (n : ℝ) + γ + δ + 1 ≤ (γ + δ + 3) * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    have hdiv : (n : ℝ) * ((n : ℝ) + γ + δ + 1) / (2 * (γ + 1)) ≤ A_der * (n : ℝ) ^ 2 := by
      calc (n : ℝ) * ((n : ℝ) + γ + δ + 1) / (2 * (γ + 1))
          ≤ (n : ℝ) * ((γ + δ + 3) * (n : ℝ)) / (2 * (γ + 1)) := by gcongr; linarith
        _ = A_der * (n : ℝ) ^ 2 := by dsimp only [A_der]; ring
    exact mul_le_mul_of_nonneg_right hdiv hP1
  have hderiv_p : |(orthonormalJacobiPoly γ δ n).derivative.eval x| ≤
      (A_der * C_e1) * (n : ℝ) ^ (γ + 5 / 2) := by
    have hsq_pos : 0 < Real.sqrt (jacobiNormSq γ δ n) :=
      Real.sqrt_pos.mpr (jacobiNormSq_pos hγ hδ n)
    have hpe : (orthonormalJacobiPoly γ δ n).derivative.eval x =
        (Real.sqrt (jacobiNormSq γ δ n))⁻¹ * (jacobiPoly ℝ γ δ n).derivative.eval x := by
      rw [orthonormalJacobiPoly_def, derivative_C_mul, eval_mul, eval_C]
    have hpe1 : (orthonormalJacobiPoly γ δ n).eval 1 =
        (Real.sqrt (jacobiNormSq γ δ n))⁻¹ * (jacobiPoly ℝ γ δ n).eval 1 := by
      rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
    have hp1_bd := (hend1 n hn1).2
    rw [hpe, abs_mul, abs_of_pos (inv_pos.mpr hsq_pos)]
    calc (Real.sqrt (jacobiNormSq γ δ n))⁻¹ * |(jacobiPoly ℝ γ δ n).derivative.eval x|
        ≤ (Real.sqrt (jacobiNormSq γ δ n))⁻¹ *
            (A_der * (n : ℝ) ^ 2 * (jacobiPoly ℝ γ δ n).eval 1) := by gcongr
      _ = A_der * (n : ℝ) ^ 2 * (orthonormalJacobiPoly γ δ n).eval 1 := by rw [hpe1]; ring
      _ ≤ A_der * (n : ℝ) ^ 2 * (C_e1 * (n : ℝ) ^ (γ + 1 / 2)) := by gcongr
      _ = (A_der * C_e1) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (γ + 1 / 2)) := by
          rw [Real.rpow_two]; ring
      _ = (A_der * C_e1) * (n : ℝ) ^ (γ + 5 / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hden_bd : (1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2 ≤
      C₀ ^ 2 * (A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 3) := by
    have h1mx2 : 1 - x ^ 2 ≤ C₀ ^ 2 / (n : ℝ) ^ 2 := by
      calc 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        _ ≤ (C_x / (n : ℝ) ^ 2) * 2 :=
            mul_le_mul h1mx_hi h1px_hi (by linarith [hx.1]) (by positivity)
        _ = C₀ ^ 2 / (n : ℝ) ^ 2 := by dsimp only [C_x]; ring
    have hdp_sq : ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2 ≤
        (A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 5) := by
      rw [← sq_abs ((orthonormalJacobiPoly γ δ n).derivative.eval x)]
      calc |(orthonormalJacobiPoly γ δ n).derivative.eval x| ^ 2
          ≤ ((A_der * C_e1) * (n : ℝ) ^ (γ + 5 / 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hderiv_p 2
        _ = (A_der * C_e1) ^ 2 * ((n : ℝ) ^ (γ + 5 / 2)) ^ (2 : ℕ) := by ring
        _ = (A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 5) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (γ + 5 / 2)) 2, ← Real.rpow_mul hn_pos.le]
            congr 2; push_cast; ring
    have hpow_comb : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * γ + 5) = (n : ℝ) ^ (2 * γ + 3) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2
        ≤ (C₀ ^ 2 / (n : ℝ) ^ 2) * ((A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 5)) :=
          mul_le_mul h1mx2 hdp_sq (sq_nonneg _) (by positivity)
      _ = C₀ ^ 2 * (A_der * C_e1) ^ 2 * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * γ + 5)) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_two]; ring
      _ = C₀ ^ 2 * (A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 3) := by rw [hpow_comb]
  have hw_formula := gaussJacobiWeight_eq_div_derivative_sq hγ hδ hn1 k
  have hden_pos : 0 < (1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2 := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2 :=
      mul_nonneg (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
    have h0 : (1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2 = 0 :=
      le_antisymm hle hnn
    dsimp only [x] at h0
    rw [h0, div_zero] at hw_formula
    linarith [gaussJacobiWeight_pos hγ hδ n k]
  have hw_lo : (C₀ ^ 2 * (A_der * C_e1) ^ 2)⁻¹ * (n : ℝ) ^ (-(2 * γ + 2)) ≤
      gaussJacobiWeight γ δ n k := by
    have hn_pow_eq : (n : ℝ) / (n : ℝ) ^ (2 * γ + 3) = (n : ℝ) ^ (-(2 * γ + 2)) := by
      calc (n : ℝ) / (n : ℝ) ^ (2 * γ + 3)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 * γ + 3)) := by
            rw [div_eq_mul_inv, Real.rpow_one, ← Real.rpow_neg hn_pos.le]
        _ = (n : ℝ) ^ (-(2 * γ + 2)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (C₀ ^ 2 * (A_der * C_e1) ^ 2)⁻¹ * (n : ℝ) ^ (-(2 * γ + 2))
        = (n : ℝ) / (C₀ ^ 2 * (A_der * C_e1) ^ 2 * (n : ℝ) ^ (2 * γ + 3)) := by
          rw [← hn_pow_eq]; field_simp
      _ ≤ (2 * (n : ℝ) + γ + δ + 1) /
            ((1 - x ^ 2) * ((orthonormalJacobiPoly γ δ n).derivative.eval x) ^ 2) :=
          div_le_div₀ (by linarith) hN_den_ge hden_pos hden_bd
      _ = gaussJacobiWeight γ δ n k := hw_formula.symm
  have hw_x_hi : jacobiWeight (γ + 1 / 2) (δ + 1 / 2) x / (n : ℝ) ≤
      K_w * (n : ℝ) ^ (-(2 * γ + 2)) := by
    have h1px_pow : (1 + x) ^ (δ + 1 / 2) ≤ K_1p := by
      rcases le_total (δ + 1 / 2) 0 with hd | hd
      · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1px_lo hd).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith) h1px_hi hd).trans (le_max_right _ _)
    have h1mx_pow : (1 - x) ^ (γ + 1 / 2) ≤ K_1m * (n : ℝ) ^ (-(2 * γ + 1)) := by
      have hn2p : ((n : ℝ) ^ 2) ^ (-(γ + 1 / 2)) = (n : ℝ) ^ (-(2 * γ + 1)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [← hn2p]
      rcases le_total (γ + 1 / 2) 0 with hg | hg
      · have hle := Real.rpow_le_rpow_of_nonpos (by positivity) h1mx_lo hg
        rw [Real.div_rpow hc_x.le (sq_nonneg _), div_eq_mul_inv (c_x ^ _),
          ← Real.rpow_neg (sq_nonneg _)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hle := Real.rpow_le_rpow (by linarith [hx.2]) h1mx_hi hg
        rw [Real.div_rpow hC_x.le (sq_nonneg _), div_eq_mul_inv (C_x ^ _),
          ← Real.rpow_neg (sq_nonneg _)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hn_pow_div : (n : ℝ) ^ (-(2 * γ + 1)) / (n : ℝ) = (n : ℝ) ^ (-(2 * γ + 2)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [jacobiWeight_def]
    calc (1 - x) ^ (γ + 1 / 2) * (1 + x) ^ (δ + 1 / 2) / (n : ℝ)
        ≤ (K_1m * (n : ℝ) ^ (-(2 * γ + 1))) * K_1p / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul h1mx_pow h1px_pow
            (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity)
      _ = K_w * ((n : ℝ) ^ (-(2 * γ + 1)) / (n : ℝ)) := by dsimp only [K_w]; ring
      _ = K_w * (n : ℝ) ^ (-(2 * γ + 2)) := by rw [hn_pow_div]
  calc c_bd * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) x / (n : ℝ)
      = (C₀ ^ 2 * (A_der * C_e1) ^ 2)⁻¹ * K_w⁻¹ *
          (jacobiWeight (γ + 1 / 2) (δ + 1 / 2) x / (n : ℝ)) := by
        dsimp only [c_bd]; rw [mul_inv, mul_inv]; ring
    _ ≤ (C₀ ^ 2 * (A_der * C_e1) ^ 2)⁻¹ * K_w⁻¹ * (K_w * (n : ℝ) ^ (-(2 * γ + 2))) := by gcongr
    _ = (C₀ ^ 2 * (A_der * C_e1) ^ 2)⁻¹ * (n : ℝ) ^ (-(2 * γ + 2)) := by
        field_simp [hK_w.ne']
    _ ≤ gaussJacobiWeight γ δ n k := hw_lo

/-- **Uniform lower bound for Gauss–Jacobi quadrature weights**: for `-1 < γ` and `-1 < δ`,
there exists `c > 0` independent of `n` and `k` such that
`c * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n ≤ gaussJacobiWeight γ δ n k`
for all `n ≥ 1` and `k : Fin n`. -/
theorem exists_pos_gaussJacobiWeight_lower_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
      c * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) ≤
        gaussJacobiWeight γ δ n k := by
  obtain ⟨C₀, hC₀, N_int, hN_int, c_int, hc_int, hbd_int⟩ :=
    exists_pos_gaussJacobiWeight_lower_interior hγ hδ
  obtain ⟨N_r, _, c_r, hc_r, hbd_r⟩ := exists_pos_gaussJacobiWeight_lower_boundary hγ hδ hC₀
  obtain ⟨N_l, _, c_l, hc_l, hbd_l⟩ := exists_pos_gaussJacobiWeight_lower_boundary hδ hγ hC₀
  let N_tot : ℕ := max N_int (max N_r N_l)
  let c_tot : ℝ := min c_int (min c_r c_l)
  have hc_tot : 0 < c_tot := lt_min hc_int (lt_min hc_r hc_l)
  have hAsym : ∀ n : ℕ, N_tot ≤ n → ∀ k : Fin n,
      c_tot * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) ≤
        gaussJacobiWeight γ δ n k := by
    intro n hn k
    have hn1 : 1 ≤ n := by have : 2 ≤ N_int := hN_int; omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hw_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
      jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
    let θ := Real.arccos (jacobiZero γ δ n k)
    by_cases hlo : θ < C₀ / (n : ℝ)
    · have hle := hbd_r n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) k hlo.le
      have hc_le : c_tot ≤ c_r := (min_le_right _ _).trans (min_le_left _ _)
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le hw_nn) hn_pos.le).trans hle
    · push Not at hlo
      by_cases hhi : π - C₀ / (n : ℝ) < θ
      · have hnode : jacobiZero δ γ n k.rev = -jacobiZero γ δ n k := by
          rw [jacobiZero_eq_neg_jacobiZero_rev hδ hγ n k.rev, Fin.rev_rev]
        have hθ_rev : Real.arccos (jacobiZero δ γ n k.rev) ≤ C₀ / (n : ℝ) := by
          rw [hnode, Real.arccos_neg]; linarith
        have hle := hbd_l n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) k.rev hθ_rev
        rw [← gaussJacobiWeight_eq_rev hγ hδ n k, hnode, jacobiWeight_neg] at hle
        have hc_le : c_tot ≤ c_l := (min_le_right _ _).trans (min_le_right _ _)
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hw_nn) hn_pos.le).trans
          hle
      · push Not at hhi
        have hle := hbd_int n ((le_max_left _ _).trans hn) k ⟨hlo, hhi⟩
        have hc_le : c_tot ≤ c_int := min_le_left _ _
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hw_nn) hn_pos.le).trans
          hle
  let S : Finset (Σ n : ℕ, Fin n) := (Finset.Ico 1 N_tot).sigma fun _ ↦ Finset.univ
  let ratio : (Σ n : ℕ, Fin n) → ℝ := fun p ↦
    gaussJacobiWeight γ δ p.1 p.2 /
      (jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ p.1 p.2) / (p.1 : ℝ))
  have hrat_pos : ∀ p ∈ S, 0 < ratio p := fun p hp ↦ by
    have hp1 : 1 ≤ p.1 := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).1).1
    exact div_pos (gaussJacobiWeight_pos hγ hδ p.1 p.2)
      (div_pos (jacobiWeight_pos _ _ (jacobiZero_mem_Ioo hγ hδ p.1 p.2)) (Nat.cast_pos.mpr hp1))
  by_cases hS : S.Nonempty
  · let c : ℝ := min c_tot (S.inf' hS ratio)
    refine ⟨c, lt_min hc_tot ((Finset.lt_inf'_iff hS).mpr hrat_pos), fun n hn k ↦ ?_⟩
    have hQpos : 0 < jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) :=
      div_pos (jacobiWeight_pos _ _ (jacobiZero_mem_Ioo hγ hδ n k)) (Nat.cast_pos.mpr hn)
    by_cases hlt : n < N_tot
    · have hmem : (⟨n, k⟩ : Σ m : ℕ, Fin m) ∈ S :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩
      have hmin : c ≤ ratio ⟨n, k⟩ := (min_le_right _ _).trans (Finset.inf'_le ratio hmem)
      have hdiv := (le_div_iff₀ hQpos).mp hmin
      simpa only [mul_div_assoc] using hdiv
    · have hge : N_tot ≤ n := by omega
      have hw_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
        jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hw_nn) (Nat.cast_pos.mpr hn).le).trans
        (hAsym n hge k)
  · refine ⟨c_tot, hc_tot, fun n hn k ↦ ?_⟩
    have hge : N_tot ≤ n := by
      by_contra hlt
      push Not at hlt
      exact hS ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩⟩
    exact hAsym n hge k

/-- **Uniform two-sided asymptotic bounds for Gauss–Jacobi quadrature weights**: for `-1 < γ` and
`-1 < δ`, there exist constants `0 < c, C` independent of `n` and `k` such that for all `n ≥ 1`
and `k : Fin n`,
`c * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n ≤ gaussJacobiWeight γ δ n k`
and `gaussJacobiWeight γ δ n k ≤ C * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n`.
-/
theorem exists_pos_gaussJacobiWeight_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
      c * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) ≤
        gaussJacobiWeight γ δ n k ∧
      gaussJacobiWeight γ δ n k ≤
        C * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) := by
  obtain ⟨c, hc, hlo⟩ := exists_pos_gaussJacobiWeight_lower_bounds hγ hδ
  obtain ⟨C, hC, hhi⟩ := exists_pos_gaussJacobiWeight_upper_bounds hγ hδ
  exact ⟨c, hc, C, hC, fun n hn k ↦ ⟨hlo n hn k, hhi n hn k⟩⟩

end GaussJacobiWeightLowerBound

section GaussJacobiLobattoBounds

/-- Uniform `Θ(n⁻²)` bounds on `1 - t_n` for the largest interior Gauss–Jacobi–Lobatto node
`t_n = gaussJacobiLobattoNode α β n ⟨n, _⟩` (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem exists_pos_gaussJacobiLobattoNode_one_sub_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c / (n : ℝ) ^ 2 ≤ 1 - gaussJacobiLobattoNode α β n ⟨n, by omega⟩ ∧
        1 - gaussJacobiLobattoNode α β n ⟨n, by omega⟩ ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_one_sub_jacobiLargestZero_bounds (γ := α + 1)
    (δ := β + 1) (by linarith) (by linarith)
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  have hnode : gaussJacobiLobattoNode α β n ⟨n, by omega⟩ =
      jacobiLargestZero (α + 1) (β + 1) n := by
    rw [gaussJacobiLobattoNode_interior α β (by dsimp; omega) (by dsimp; omega),
      jacobiLargestZero_def]
    simp only [show 0 < n by omega, ↓reduceDIte]
  rw [hnode]
  exact hbd n hn

/-- Uniform `Θ(n⁻²)` bounds on `1 + t_1` for the smallest interior Gauss–Jacobi–Lobatto node
`t_1 = gaussJacobiLobattoNode α β n ⟨1, _⟩` (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem exists_pos_gaussJacobiLobattoNode_one_add_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c / (n : ℝ) ^ 2 ≤ 1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ∧
        1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_one_add_jacobiSmallestZero_bounds (γ := α + 1)
    (δ := β + 1) (by linarith) (by linarith)
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = (⟨0, by omega⟩ : Fin n).castSucc.succ := by
    ext; simp
  have hnode : gaussJacobiLobattoNode α β n ⟨1, by omega⟩ =
      jacobiSmallestZero (α + 1) (β + 1) n := by
    rw [h1, gaussJacobiLobattoNode_castSucc_succ, jacobiSmallestZero_def]
    simp only [show 0 < n by omega, ↓reduceDIte]
  rw [hnode]
  exact hbd n hn

/-- Uniform interior Gauss–Jacobi–Lobatto mesh spacing bounds: for `-1 < α`, `-1 < β`, `n ≥ 2`,
`1 ≤ j`, `j + 2 < n + 2`, and `t ∈ [t_j, t_{j + 1}]`,
`c * √(1 - t^2) / n ≤ t_{j + 1} - t_j ≤ C * √(1 - t^2) / n`. -/
theorem exists_pos_gaussJacobiLobattoNode_interior_succ_sub_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ hj : j + 2 < n + 2,
      ∀ t ∈ Set.Icc (gaussJacobiLobattoNode α β n ⟨j, by omega⟩)
          (gaussJacobiLobattoNode α β n ⟨j + 1, by omega⟩),
        c * Real.sqrt (1 - t ^ 2) / (n : ℝ) ≤
          gaussJacobiLobattoNode α β n ⟨j + 1, by omega⟩ -
            gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ∧
        gaussJacobiLobattoNode α β n ⟨j + 1, by omega⟩ -
          gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ≤
            C * Real.sqrt (1 - t ^ 2) / (n : ℝ) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_jacobiZero_succ_sub_bounds (γ := α + 1) (δ := β + 1)
    (by linarith) (by linarith)
  refine ⟨c, hc, C, hC, fun n hn j hj1 hj2 t ht ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let k : Fin n := ⟨j - 1, by omega⟩
  have hk_lt : k.val + 1 < n := by dsimp [k]; omega
  have h1 : gaussJacobiLobattoNode α β n ⟨j, by omega⟩ =
      jacobiZero (α + 1) (β + 1) n k :=
    gaussJacobiLobattoNode_interior α β (by dsimp; omega) (by dsimp; omega)
  have h2 : gaussJacobiLobattoNode α β n ⟨j + 1, by omega⟩ =
      jacobiZero (α + 1) (β + 1) n ⟨k.val + 1, hk_lt⟩ := by
    rw [gaussJacobiLobattoNode_interior α β (by dsimp; omega) (by dsimp; omega)]
    congr 1; ext; dsimp [k]; omega
  rw [h1, h2] at ht ⊢
  exact hbd n hn1 k hk_lt t ht

/-- Complete Gauss–Jacobi–Lobatto mesh spacing bounds across all `n + 1` intervals `[t_j, t_{j+1}]`
(`-1 < α`, `-1 < β`, `n ≥ 1`): boundary intervals satisfy `Θ(n⁻²)`, and interior intervals satisfy
`t_{j + 1} - t_j ≍ √(1 - t^2) / n` on `[t_j, t_{j + 1}]`. -/
theorem exists_pos_gaussJacobiLobattoNode_succ_sub_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, ∀ hj : j + 1 < n + 2,
      (j = 0 ∨ j = n →
        c / (n : ℝ) ^ 2 ≤
          gaussJacobiLobattoNode α β n ⟨j + 1, hj⟩ -
            gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ∧
        gaussJacobiLobattoNode α β n ⟨j + 1, hj⟩ -
          gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ≤ C / (n : ℝ) ^ 2) ∧
      (1 ≤ j → j < n →
        ∀ t ∈ Set.Icc (gaussJacobiLobattoNode α β n ⟨j, by omega⟩)
            (gaussJacobiLobattoNode α β n ⟨j + 1, hj⟩),
          c * Real.sqrt (1 - t ^ 2) / (n : ℝ) ≤
            gaussJacobiLobattoNode α β n ⟨j + 1, hj⟩ -
              gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ∧
          gaussJacobiLobattoNode α β n ⟨j + 1, hj⟩ -
            gaussJacobiLobattoNode α β n ⟨j, by omega⟩ ≤
              C * Real.sqrt (1 - t ^ 2) / (n : ℝ)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd1⟩ := exists_pos_gaussJacobiLobattoNode_one_sub_bounds hα hβ
  obtain ⟨c₀, hc₀, C₀, hC₀, hbd0⟩ := exists_pos_gaussJacobiLobattoNode_one_add_bounds hα hβ
  obtain ⟨c_i, hc_i, C_i, hC_i, hbd_i⟩ :=
    exists_pos_gaussJacobiLobattoNode_interior_succ_sub_bounds hα hβ
  let c : ℝ := min c_i (min c₀ c₁)
  let C : ℝ := max C_i (max C₀ C₁)
  have hc : 0 < c := lt_min hc_i (lt_min hc₀ hc₁)
  have hC : 0 < C := lt_of_lt_of_le hC_i (le_max_left _ _)
  refine ⟨c, hc, C, hC, fun n hn j hj ↦ ⟨?_, ?_⟩⟩
  · rintro (rfl | hjn)
    · have h0 : gaussJacobiLobattoNode α β n ⟨0, by omega⟩ = -1 :=
        gaussJacobiLobattoNode_zero α β n
      have h1 : (⟨0 + 1, hj⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := rfl
      rw [h0, h1, sub_neg_eq_add, add_comm]
      obtain ⟨hlo, hhi⟩ := hbd0 n hn
      have hc_le : c ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hC_le : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨(div_le_div_of_nonneg_right hc_le (sq_nonneg _)).trans hlo,
        hhi.trans (div_le_div_of_nonneg_right hC_le (sq_nonneg _))⟩
    · subst hjn
      have hlast : (⟨j + 1, hj⟩ : Fin (j + 2)) = Fin.last (j + 1) := by ext; simp
      rw [hlast, gaussJacobiLobattoNode_last]
      obtain ⟨hlo, hhi⟩ := hbd1 j hn
      have hc_le : c ≤ c₁ := (min_le_right _ _).trans (min_le_right _ _)
      have hC_le : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      exact ⟨(div_le_div_of_nonneg_right hc_le (sq_nonneg _)).trans hlo,
        hhi.trans (div_le_div_of_nonneg_right hC_le (sq_nonneg _))⟩
  · intro hj1 hjn t ht
    have hn2 : 2 ≤ n := by omega
    obtain ⟨hlo, hhi⟩ := hbd_i n hn2 j hj1 (by omega) t ht
    have hsq_nn : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨(div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq_nn) hn_nn).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_nn) hn_nn)⟩

/-- Uniform interior Gauss–Jacobi–Lobatto quadrature weight bounds: for `-1 < α`, `-1 < β`,
`n ≥ 1`, and `k : Fin n`, `w_{k+1} ≍ jacobiWeight (α + 1 / 2) (β + 1 / 2) t_{k+1} / n`. -/
theorem exists_pos_gaussJacobiLobattoWeight_interior_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
      c * jacobiWeight (α + 1 / 2) (β + 1 / 2)
          (gaussJacobiLobattoNode α β n k.castSucc.succ) / (n : ℝ) ≤
        gaussJacobiLobattoWeight α β n k.castSucc.succ ∧
      gaussJacobiLobattoWeight α β n k.castSucc.succ ≤
        C * jacobiWeight (α + 1 / 2) (β + 1 / 2)
          (gaussJacobiLobattoNode α β n k.castSucc.succ) / (n : ℝ) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_gaussJacobiWeight_bounds (γ := α + 1) (δ := β + 1)
    (by linarith) (by linarith)
  refine ⟨c, hc, C, hC, fun n hn k ↦ ?_⟩
  rw [gaussJacobiLobattoNode_castSucc_succ,
    gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight hα hβ n k]
  let x : ℝ := jacobiZero (α + 1) (β + 1) n k
  have hx := jacobiZero_mem_Ioo (by linarith : -1 < α + 1) (by linarith : -1 < β + 1) n k
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw_eq : jacobiWeight (α + 1 + 1 / 2) (β + 1 + 1 / 2) x / (1 - x ^ 2) =
      jacobiWeight (α + 1 / 2) (β + 1 / 2) x := by
    have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have he1 : α + 1 + 1 / 2 = (α + 1 / 2) + 1 := by ring
    have he2 : β + 1 + 1 / 2 = (β + 1 / 2) + 1 := by ring
    rw [jacobiWeight_def, jacobiWeight_def, he1, he2, Real.rpow_add h1mx, Real.rpow_add h1px,
      Real.rpow_one, Real.rpow_one, hsq]
    field_simp [h1mx.ne', h1px.ne']
  obtain ⟨hlo, hhi⟩ := hbd n hn k
  constructor
  · calc c * jacobiWeight (α + 1 / 2) (β + 1 / 2) x / (n : ℝ)
        = (c * jacobiWeight (α + 1 + 1 / 2) (β + 1 + 1 / 2) x / (n : ℝ)) / (1 - x ^ 2) := by
          rw [← hw_eq]; ring
      _ ≤ gaussJacobiWeight (α + 1) (β + 1) n k / (1 - x ^ 2) :=
          div_le_div_of_nonneg_right hlo hden.le
  · calc gaussJacobiWeight (α + 1) (β + 1) n k / (1 - x ^ 2)
        ≤ (C * jacobiWeight (α + 1 + 1 / 2) (β + 1 + 1 / 2) x / (n : ℝ)) / (1 - x ^ 2) :=
          div_le_div_of_nonneg_right hhi hden.le
      _ = C * jacobiWeight (α + 1 / 2) (β + 1 / 2) x / (n : ℝ) := by
          rw [← hw_eq]; ring

/-- Unified two-sided asymptotic bounds for all `(n + 2)` Gauss–Jacobi–Lobatto quadrature weights
(`-1 < α`, `-1 < β`): endpoint weights satisfy `w_0 ≍ (n + 1)^{-(2β + 2)}` and
`w_{n + 1} ≍ (n + 1)^{-(2α + 2)}`, and interior weights (`1 ≤ j ≤ n`) satisfy
`w_j ≍ jacobiWeight (α + 1 / 2) (β + 1 / 2) t_j / n`. -/
theorem exists_pos_gaussJacobiLobattoWeight_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0,
      (∀ n : ℕ,
        c * ((n : ℝ) + 1) ^ (-(2 * β + 2)) ≤ gaussJacobiLobattoWeight α β n 0 ∧
        gaussJacobiLobattoWeight α β n 0 ≤ C * ((n : ℝ) + 1) ^ (-(2 * β + 2)) ∧
        c * ((n : ℝ) + 1) ^ (-(2 * α + 2)) ≤
          gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ∧
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤
          C * ((n : ℝ) + 1) ^ (-(2 * α + 2))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
        c * jacobiWeight (α + 1 / 2) (β + 1 / 2)
            (gaussJacobiLobattoNode α β n k.castSucc.succ) / (n : ℝ) ≤
          gaussJacobiLobattoWeight α β n k.castSucc.succ ∧
        gaussJacobiLobattoWeight α β n k.castSucc.succ ≤
          C * jacobiWeight (α + 1 / 2) (β + 1 / 2)
            (gaussJacobiLobattoNode α β n k.castSucc.succ) / (n : ℝ)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, h0⟩ := exists_pos_gaussJacobiLobattoWeight_zero_bounds hα hβ
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := exists_pos_gaussJacobiLobattoWeight_last_bounds hα hβ
  obtain ⟨c_i, hc_i, C_i, hC_i, hi⟩ := exists_pos_gaussJacobiLobattoWeight_interior_bounds hα hβ
  let c : ℝ := min c_i (min c₀ c₁)
  let C : ℝ := max C_i (max C₀ C₁)
  refine ⟨c, lt_min hc_i (lt_min hc₀ hc₁), C, lt_of_lt_of_le hC_i (le_max_left _ _),
    fun n ↦ ?_, fun n hn k ↦ ?_⟩
  · have hpb : 0 ≤ ((n : ℝ) + 1) ^ (-(2 * β + 2)) := Real.rpow_nonneg (by positivity) _
    have hpa : 0 ≤ ((n : ℝ) + 1) ^ (-(2 * α + 2)) := Real.rpow_nonneg (by positivity) _
    have hc0 : c ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hC0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hC1 : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨(mul_le_mul_of_nonneg_right hc0 hpb).trans (h0 n).1,
      (h0 n).2.trans (mul_le_mul_of_nonneg_right hC0 hpb),
      (mul_le_mul_of_nonneg_right hc1 hpa).trans (h1 n).1,
      (h1 n).2.trans (mul_le_mul_of_nonneg_right hC1 hpa)⟩
  · have hw_nn : 0 ≤ jacobiWeight (α + 1 / 2) (β + 1 / 2)
        (gaussJacobiLobattoNode α β n k.castSucc.succ) :=
      jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self
        (gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n k))
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hw_nn)
        hn_nn).trans (hi n hn k).1,
      (hi n hn k).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_nn) hn_nn)⟩

end GaussJacobiLobattoBounds

section Witnesses

/-- Concrete `n = 1`, Legendre `(0, 0)` witness for `gaussJacobiWeight_eq_div_derivative_sq`:
`gaussJacobiWeight 0 0 1 0 = 2` matches `(2 * 1 + 0 + 0 + 1) / ((1 - 0^2) * (p_1'(0))^2)`. -/
theorem gaussJacobiWeight_eq_div_derivative_sq_legendre_one :
    gaussJacobiWeight 0 0 1 0 = 2 ∧
      (2 * (1 : ℝ) + 0 + 0 + 1) / ((1 - jacobiZero 0 0 1 0 ^ 2) *
        ((orthonormalJacobiPoly 0 0 1).derivative.eval (jacobiZero 0 0 1 0)) ^ 2) = 2 := by
  have h1 := gaussJacobiWeight_eq_div_derivative_sq (γ := 0) (δ := 0) (by norm_num) (by norm_num)
    (n := 1) le_rfl (0 : Fin 1)
  have hsum := sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) (n := 1)
    Nat.one_pos
  rw [Fin.sum_univ_one, jacobiNormSq_zero_zero] at hsum
  norm_num at hsum
  rw [Nat.cast_one] at h1
  exact ⟨hsum, h1.symm.trans hsum⟩

/-- Concrete `n = 1`, Legendre `(0, 0)` Gauss–Jacobi–Lobatto interior weight witness:
`gaussJacobiLobattoWeight 0 0 1 1 = 4 / 3` matches `gaussJacobiWeight 1 1 1 0 / (1 - x_0^2)`
where `x_0 = 0` and `gaussJacobiWeight 1 1 1 0 = 4 / 3`. -/
theorem gaussJacobiLobattoWeight_legendre_one_eq_gaussJacobi :
    gaussJacobiLobattoWeight 0 0 1 1 = 4 / 3 ∧
      gaussJacobiWeight 1 1 1 0 / (1 - jacobiZero 1 1 1 0 ^ 2) = 4 / 3 := by
  have heq := gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight (α := 0) (β := 0)
    (by norm_num) (by norm_num) 1 (0 : Fin 1)
  have hw := gaussJacobiLobattoWeight_legendre_one.2.1
  have hidx : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := by ext; simp
  rw [← hidx] at heq
  norm_num at heq
  exact ⟨hw, heq.symm.trans hw⟩

end Witnesses

end PaperLib.Polynomial
